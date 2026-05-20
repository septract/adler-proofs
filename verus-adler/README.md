# verus-adler

Parallel Verus verification of the Adler-32 implementation in `deps/adler/`,
done as a comparative-difficulty exercise against the Lean+Aeneas proof in
`proofs/Adler/`. Both verify the same algorithm against the same byte-at-a-time
specification.

## Result

`./verify.sh --no-cheating` (or equivalently `verus src/lib.rs --crate-type=lib
--no-cheating`):

```
verification results:: 253 verified, 0 errors
```

The `compute` and `write_slice` methods carry the bottom-line ensures clause

```rust
(final(self).a as nat, final(self).b as nat)
    == adler_spec((old(self).a as nat, old(self).b as nat), bytes@)
```

with **0 errors, 0 sorrys, 0 `external_body` / `assume()`** — `--no-cheating`
clean, so no soundness escape hatches.

## Layout

- `src/lib.rs` — public API: `Adler32` struct, `new()`, `checksum()`,
  `write_slice()`, plus the `wf()` well-formedness predicate.
  Stripped down from `deps/adler/src/lib.rs` (`Hasher`/`BufRead`/`Default`/
  `no_std`/doctest plumbing dropped — none of it touches the algorithm).
- `src/algo.rs` — `Adler32::compute(&mut self, bytes: &[u8])`. Near-line-for-
  line port of `deps/adler/src/algo.rs` with the panic-freedom + Theorem-1
  refinement proof inline. Each surface change marked `// DEVIATION:`.
- `src/spec.rs` — `adler_spec` (byte-at-a-time spec), `compute_pure` (chunked
  pure model), and Theorem 2 (`compute_pure_eq_spec`: `compute_pure ==
  adler_spec`). Also the closed-spec wrappers (`outer_state_at`,
  `inner_state_at`, `trailing_state_at`) used by `algo.rs`.
- `verify.sh` — convenience runner; pass `--no-cheating` for the strict run.

## Running

```bash
./verify.sh                  # default: verify everything
./verify.sh --no-cheating    # also ban assume/admit/external_body
./verify.sh --time            # report timing
```

Requires the official Verus binary on PATH (see top-level project notes for
installation). Single-file invocation works because Verus follows `mod`
declarations from `src/lib.rs`.

## Proof shape

Three layers, each separately verified:

1. **Panic freedom** of `compute` — every `+`/`*`/`%`/`[]` discharges. The
   tight spot is the inner accumulator loop, where `b_vec[j]` reaches
   `MOD + bj·MOD + 255·bj·(bj+1)/2` ≤ 4,294,733,753 against
   `u32::MAX = 4,294,967,295`. Same algebra as Lean's
   `compute_loop0_loop0_safe` in `PanicFreedom.lean`.

2. **Theorem 1 (refinement)** — `compute` matches `compute_pure`. Carried by
   `compute`'s loop invariants in `algo.rs`. Each phase of the function
   tracks a ghost spec-state:
   - Outer chunk loop → `outer_state_at(ci)` advanced by `outer_state_at_step`.
   - Inner-of-outer + remainder loops → `inner_state_at(bj)` over the chunk
     in question, advanced by `inner_state_at_step`.
   - Combine block → per-step `b_vec.0[j]` matches `bv_post*`; two 4-iter
     loops track partial sums to `a4_g`, `b4_g`.
   - Scalar tail loop → `trailing_state_at(i - n_aligned)` advanced by
     `trailing_state_at_step`.
   - Final mod-cast ties to `compute_pure`'s result tuple.

3. **Theorem 2 (algebraic)** — `compute_pure == adler_spec`. The bulk of
   `spec.rs`. Proof chain (each step has a `// (Lean: name.)` cross-reference):
   modular foundation → `weighted_sum` / `lane` lemmas →
   `flat_weighted_sum_eq_lanes` (the vector→scalar identity, the heart) →
   `combine_b_correct` → `inner_combine_from_zero` →
   `inner_combine_trailing_from_zero` → `outer_loop_collapse` →
   `compute_pure_eq_spec_short` → `compute_pure_eq_spec`.

Composing 1+2+3 inside `compute`'s proof body gives the bottom-line
`adler_spec` ensures shown above.

## Verifier attributes

`compute` carries three attributes:

- `#[verifier::rlimit(600)]` — bumps SMT budget. The function's body has both
  the panic-freedom proof and the Theorem-1 ghost-state tracking, so the
  default rlimit isn't enough.
- `#[verifier::spinoff_prover]` — splits each loop into a separate SMT query
  to keep individual queries tractable.
- `#[verifier::loop_isolation(false)]` — lets loop bodies see function-level
  context (ghost-var definitions). With the default `loop_isolation(true)`,
  ghost-var equalities defined before the loop aren't visible inside the body,
  which makes Theorem-1 invariants impossible.

None of these affect soundness; they only configure how Verus discharges the
proof. `--no-cheating` passes cleanly with all three in place.

## Deviations from `deps/adler/src/algo.rs`

Marked inline with `// DEVIATION:` comments. All are *mechanical and
semantically equivalent* — none change what the algorithm computes — but the
proof is technically about this port, not the literal published `adler` crate.

| Original | Verus port | Reason |
|----------|------------|--------|
| `use std::ops::{AddAssign, MulAssign, RemAssign};` + trait impls | inherent methods of the same name | Verus: "does not yet support overloaded op-assignment operator" |
| `a_vec += val` etc. | `a_vec.add_assign(val)` etc. | same |
| `for chunk in chunked_bytes.chunks_exact(CHUNK_SIZE)` | `for ci in 0..n_chunks { let chunk_base = ci * CHUNK_SIZE; ... }` | Verus: `slice::chunks_exact` not in vstd |
| `for byte_vec in chunk.chunks_exact(4)` | `for bj in 0..n_inner_per_chunk { let off = chunk_base + bj * 4; ... }` | same |
| `for s in self.0.iter_mut() { *s ... }` | `for i in 0..4usize { self.0[i] ... }` | Verus: `slice::iter::IterMut` not in vstd |
| `for &av in a_vec.0.iter()` (and similar) | indexed loops, deref inside | Verus: ref patterns + slice `iter()` not supported |
| `U32X4::from(byte_vec: &[u8])` | `U32X4::from_bytes(u8, u8, u8, u8)` | Smoother for Verus: call sites already index |
| `let (bytes, remainder) = bytes.split_at(...)` | `n_aligned`, `chunk_end`, `remainder_chunk_len` index variables | Avoids relying on `split_at` / sub-slice specs |
| (additive only) | `verus! { }`, `requires`/`ensures`, loop `invariant`, `proof { ... }` blocks | Spec annotations — no run-time effect |

## Soundness audit

Audited the codebase for soundness escapes (see this discussion in the project
log). No `external_body`, `assume_specification`, `no_verify`, `trusted`,
`admit()`, `assume()`, or `sorry`. The three verifier attributes on `compute`
affect proof discharge only, not what's trusted. The only trust beyond Verus
itself and vstd is:

- The Adler-32 spec (`adler_step`/`adler_run`) — hand-verified against the
  test vector `adler32_slice(b"Wikipedia") == 0x11E60398`.
- The Verus port of `algo.rs` is faithful to the original (mechanical
  deviations listed above; this is the same trust as the Lean+Aeneas side has
  in Aeneas's translation).

## Comparison with the Lean+Aeneas proof

| | Lean+Aeneas (`proofs/Adler/`) | Verus (this crate) |
|---|---|---|
| Panic freedom (`PanicFreedom.lean`) | ~1080 lines | ~250 lines of annotation in `algo.rs` |
| Algebraic correctness (`Correctness.lean`'s Theorem 2 part) | ~1300 lines | ~2950 lines in `spec.rs` |
| Refinement (`Correctness.lean`'s Theorem 1 part) | ~1800 lines | ~500 lines of annotation in `algo.rs` |

Where Verus is shorter: SMT auto-discharges per-step modular arithmetic that
Lean writes out as tactic chains (panic freedom and refinement both benefit).
Where Verus is longer: the heart algebraic identity
(`flat_weighted_sum_eq_lanes`) — Lean's `nlinarith` handles the inductive step
in one tactic, where Verus needs ~30 lines of paired-distribution
`nonlinear_arith` hints.
