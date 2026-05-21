# Proof design

This doc explains the *mathematical* shape of the proof — what's actually
being proved and why it factors the way it does. Both the Lean+Aeneas and
Verus proofs follow the same structure; the prover-specific machinery is
secondary.

## The thing we're proving

`Adler32::compute(&mut self, bytes: &[u8])` is the chunked vectorized
inner loop of Adler-32. After it runs, we want to know:

```
(self.a, self.b) == adler_spec((old(self).a, old(self).b), bytes)
```

where `adler_spec` is the textbook byte-at-a-time formula:

```
adler_step((a, b), byte) := let a' = (a + byte) % 65521 in (a', (b + a') % 65521)
adler_spec(init, bytes)  := bytes.foldl(adler_step, init)
```

Trivial to state, but `compute` doesn't look anything like this. It runs a
two-level nested loop (outer chunks of 22208 bytes, inner blocks of 4 bytes)
on a `U32X4` SIMD-style accumulator with **deferred** modular reductions —
the mods only happen at the end of each outer chunk, not on every byte. The
chunk size is the largest value for which the accumulator stays in `u32`
without overflow.

## Why factor into two theorems

We don't prove `compute == adler_spec` directly. We factor through a *pure
functional model* of the chunked algorithm:

```
                   compute                                    adler_spec
                   (imperative,                               (byte-at-a-time
                    chunked,                                   formula)
                    deferred mod)
                       │                                            │
                       │  Theorem 1                                  │
                       │  refinement                                 │
                       ▼                                            │
                   compute_pure ──────── Theorem 2 ───────────────► │
                   (pure functional      algebraic identity
                    model of the         (mod-MOD bookkeeping)
                    chunked algorithm)
```

`compute_pure` is the *same shape* as `compute` — same outer/inner loops,
same chunk sizes, same combine block, same trailing scalar loop — but in
pure mathematics: operates on `Seq<nat>`, no overflow concerns, no `&mut`.

This factoring matters because the two theorems have very different
character:

- **Theorem 1** is purely about *imperative state tracking*: at each loop
  iteration, the running `(a, b, a_vec, b_vec)` values must match what
  `compute_pure` would produce. No interesting math. The work is bookkeeping
  — ghost variables, loop invariants, per-step assertions.
- **Theorem 2** is purely about *algebra*: that the chunked structure
  computes the same checksum (mod 65521) as the byte-at-a-time spec. No
  imperative state. The work is modular arithmetic identities, the
  vector→scalar reduction, the per-chunk combine formula.

Both Lean+Aeneas and Verus use exactly this factoring.

## The chunked algorithm

In pseudocode (from `deps/adler/src/algo.rs`):

```rust
let mut a = self.a as u32;          // < MOD on entry
let mut b = self.b as u32;          // < MOD on entry
let mut a_vec = [0u32; 4];          // four parallel sub-accumulators
let mut b_vec = [0u32; 4];

// main: process CHUNK_SIZE = 22208 bytes per outer iteration
for chunk in bytes.chunks_exact(CHUNK_SIZE) {
    for byte_vec in chunk.chunks_exact(4) {
        let val = [byte_vec[0], byte_vec[1], byte_vec[2], byte_vec[3]] as u32x4;
        a_vec += val;                // lane-wise
        b_vec += a_vec;              // lane-wise
    }
    // post-chunk: fold in the contribution of a, then mod-reduce
    b      += CHUNK_SIZE * a;
    a_vec  %= MOD;                   // lane-wise
    b_vec  %= MOD;
    b      %= MOD;
}

// remainder: same inner shape over the leftover < CHUNK_SIZE bytes
for byte_vec in remainder_chunk.chunks_exact(4) {
    ... same as above ...
}
b      += remainder_chunk.len() * a;
a_vec  %= MOD;
b_vec  %= MOD;
b      %= MOD;

// combine: collapse the four lanes back into the scalar (a, b)
b_vec *= 4;
b_vec[1] += MOD - a_vec[1];
b_vec[2] += (MOD - a_vec[2]) * 2;
b_vec[3] += (MOD - a_vec[3]) * 3;
for av in a_vec { a += av; }
for bv in b_vec { b += bv; }

// scalar tail: the up-to-3 leftover bytes (not a multiple of 4)
for byte in trailing_bytes { a += byte; b += a; }

self.a = (a % MOD) as u16;
self.b = (b % MOD) as u16;
```

## The algebraic identity (Theorem 2's heart)

The vectorized accumulators `a_vec[j]` and `b_vec[j]` each receive one out of
every four bytes. If we let `lane(chunks, j)` mean "the bytes at positions
≡ j (mod 4)", then:

- `a_vec[j]` accumulates `sum(lane(chunks, j))`
- `b_vec[j]` accumulates `weighted_sum(lane(chunks, j))` where the weights
  decrease as position increases (this is the closed form for what Adler's
  `b` lane computes)

The byte-at-a-time `b` accumulates `weighted_sum(flat_bytes)` — over the
flat sequence, not the lanes. The bridge between these is the **vector→
scalar identity**:

```
weighted_sum(flat) + 1·sum(lane 1) + 2·sum(lane 2) + 3·sum(lane 3)
  == 4 · (weighted_sum(lane 0) + weighted_sum(lane 1) +
          weighted_sum(lane 2) + weighted_sum(lane 3))
```

This is the **heart of the proof**. Lean calls it `flat_weighted_sum_eq_lanes`;
Verus uses the same name. It's a polynomial identity over the bytes —
one-line tactic in Lean (`nlinarith` with the IH as a key fact), ~120 lines
in Verus (because Verus' `nonlinear_arith` doesn't auto-distribute
`(n+1)·(c0+c1+c2+c3)`).

The post-loop combine step uses this identity. Specifically, after the
chunked computation, `b` is updated by:

```
b += 4·b_vec[0] + (4·b_vec[1] + (MOD - a_vec[1]))
              + (4·b_vec[2] + (MOD - a_vec[2])·2)
              + (4·b_vec[3] + (MOD - a_vec[3])·3)
```

The `(MOD - a_vec[i])·i` adjustments contribute exactly `6·MOD` total, which
vanishes mod MOD. What's left is exactly `weighted_sum(flat_bytes)` — i.e.,
the byte-at-a-time `b`.

This is what makes the chunked code correct.

## The refinement (Theorem 1)

Conceptually trivial: at every program point in `compute`, the imperative
state matches what `compute_pure` would have at the same point. In practice,
it's substantial bookkeeping:

- Each loop carries a **ghost variable** representing the corresponding
  spec-state slice (e.g. `outer_state_at(ci)` = the state after `ci`
  outer-chunk iterations).
- Each loop body's **proof block** advances the ghost variable by calling a
  *step lemma* (e.g. `outer_state_at_step` proves `outer_state_at(k+1) ==
  outer_step(outer_state_at(k), chunks[k])`).
- The **loop invariant** ties the imperative `(a, b, a_vec, b_vec)` to the
  ghost state lane-by-lane.

Where Aeneas does this (in Lean) with its `step` tactic that auto-tracks
post-call symbolic state, Verus does it with explicit `assert` chains. The
mechanics differ; the algebra is identical.

## Composition

`compute` → (Theorem 1) → `compute_pure` → (Theorem 2) → `adler_spec`.

In Verus, this composition is one extra line in `compute`'s proof body:

```rust
proof {
    // ... Theorem 1 closing assertions ...
    compute_pure_eq_spec((a_init, b_init), bytes@);  // <-- Theorem 2
    // adler_spec ensures now follows.
}
```

In Lean it's `compute_correct` at the bottom of `Correctness.lean`.

## Trust base

Both proofs trust:

1. The verifier (Lean kernel + Aeneas's translation; Verus + vstd).
2. The shipped algorithm matches the verified port. (`adler` is verified
   with two patches from `docs/extraction.patch`; the Verus port has
   ~12 mechanical deviations marked `// DEVIATION:` in `verus/src/algo.rs`.
   Both are open to manual audit but neither is mechanically checked.)
3. That `adler_step` matches the actual Adler-32 (verified by hand-tracing
   the test vector `adler32(b"Wikipedia") == 0x11E60398`).
