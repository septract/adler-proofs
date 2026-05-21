# Verus vs. Lean+Aeneas: line-by-line comparison

Both proofs cover the same property over the same algorithm. This doc
compares them.

## Size at a glance

|                                | Lean+Aeneas (`lean/Adler/`) | Verus (`verus/`) |
|--------------------------------|-----------------------------|--------------------|
| Specs (definitions only)       | ~150                       | ~280              |
| Panic freedom                  | ~1080 (`PanicFreedom.lean`) | ~280 inline in `algo.rs` |
| Theorem 1 — refinement         | ~1800 in `Correctness.lean` | ~500 inline in `algo.rs` |
| Theorem 2 — algebraic identity | ~1300 in `Correctness.lean` | ~2400 in `spec.rs` |
| Aeneas-generated `Funs.lean` etc. | ~990 (machine-generated)  | n/a               |
| **Total hand-written proof**   | **~4200 lines**            | **~3460 lines**   |

(Aeneas's generated boilerplate excluded from both totals.)

The size ratio is closer than a Verus-vs-Lean comparison usually suggests.
Two effects roughly cancel:

- **Verus is shorter on bookkeeping.** SMT auto-discharges per-step
  modular arithmetic and most overflow checks. Aeneas's `step` tactic
  partially compensates on the Lean side, but it still writes more.
- **Verus is longer on raw algebra.** The vector→scalar identity is a
  one-line `nlinarith` in Lean and ~120 lines of paired-distribution
  `nonlinear_arith` hints in Verus.

## Where each prover shines

### Aeneas advantages

1. **Models the actual shipping Rust code.** Aeneas extracts `algo.rs`
   directly (with two `chunks_exact` / `iter_mut().zip()` workarounds in
   `docs/extraction.patch`). What's verified is the extracted form of the
   crate; the post-extraction Lean is generated, not hand-written.

   Verus, by contrast, verifies a *port* of `algo.rs` with ~12 mechanical
   deviations (operator-overload traits → inherent methods,
   `chunks_exact` → indexed loops, etc.). Semantically equivalent but
   you'd want a manual audit step to claim "the published `adler` crate is
   correct."

2. **`step` macro automates the imperative→pure tracking.** Aeneas's
   `@[step]` annotation on a function's spec lemma teaches its progress
   tactic to walk into that call and propagate the symbolic state
   automatically. In Verus you write the equivalent assertions by hand.

   This is why Theorem 1's refinement is so much longer per-step in Verus
   (despite SMT helping elsewhere): each loop body needs explicit ghost-
   state updates plus a proof block that calls the `_step` unfold lemma.

3. **Tactic combinators compose better.** `omega`, `nlinarith`, `simp`,
   `ring_nf` chained with `<;>` is genuinely faster to write than the
   equivalent Verus `assert by (nonlinear_arith) requires ..., ...,;`
   chains.

### Verus advantages

1. **SMT discharges hundreds of arithmetic obligations for free.** The
   panic-freedom proof in particular is dramatically smaller in Verus.
   Each `+`/`*` overflow check becomes an SMT obligation that the solver
   handles once you give it the bounds; in Lean every such check is at
   least an `omega` call.

2. **Closer to the Rust source surface.** Verus annotations live *inside*
   `verus! { ... }` blocks in the Rust file. You read the algorithm and the
   proof together; you don't context-switch to a separate `.lean` file with
   Aeneas-extracted names like `compute_loop0_loop0`.

3. **Sound by default; cheats are visible.** Verus has `--no-cheating` that
   bans `assume`/`admit`/`external_body`. Aeneas+Lean has `sorry`, but
   `#print axioms` shows what was used. Both can be audited; Verus' all-or-
   nothing flag is more ergonomic.

4. **Faster iteration.** Verus' typical edit→re-verify cycle is seconds
   for the function under change; Lean's incremental builds are tens of
   seconds at minimum. Over thousands of iterations during proof
   development, this matters.

## Specific spots where the proofs diverge

### Iterator handling

`deps/adler/src/algo.rs` uses `chunks_exact(N)` for both outer (CHUNK_SIZE)
and inner (4) chunking, plus `iter_mut()`/`iter()` and `for &byte in ...`
ref patterns.

- **Aeneas** translates `chunks_exact` to a `ChunksExact` iterator type
  with `next()` semantics. The Lean proof has ~80 lines of helper lemmas
  about iterator state (chunks all have length `CHUNK_SIZE`, iterator
  index advances correctly, etc.).
- **Verus** doesn't yet specify `chunks_exact` in vstd, so we replaced it
  with explicit indexed loops (`for ci in 0..n_chunks { let chunk_base =
  ci * CHUNK_SIZE; ... }`). No iterator lemmas needed — but the deviation
  from the original source code is real.

### The vector→scalar identity

```text
weighted_sum(flat) + 1·sum(l1) + 2·sum(l2) + 3·sum(l3) ==
  4·(ws(l0) + ws(l1) + ws(l2) + ws(l3))
```

In Lean, the inductive step closes with a single `nlinarith` line that
takes the IH plus byte-non-negativity as hints. ~30 lines total.

In Verus, the same inductive step takes ~120 lines: factor `(n+1) *
(c0+c1+c2+c3)` in pairs (because `nonlinear_arith` won't auto-distribute
across four variables), expand both sides into matched polynomial
fragments, then assert the final equality.

### Modular arithmetic cancellation

The combine step's `(MOD - av[i]) * i` adjustments contribute exactly
`6·MOD` total, which vanishes mod MOD. The proof needs `(x + 6·MOD) % MOD
== x % MOD` plus standard modular-add rules.

- **Lean** uses `Nat.add_mod`, `Nat.mod_mod`, `Nat.ModEq` reasoning;
  ~40 lines for the full collapse.
- **Verus** uses `vstd::arithmetic::div_mod::{lemma_add_mod_noop,
  lemma_mul_mod_noop_right, lemma_mod_bound}` from vstd; ~80 lines because
  the lemma calls don't compose as fluently as Lean tactics.

### Closed spec wrappers (Verus-specific)

Verus' SMT eagerly unfolds `open spec fn` calls. Inside loop invariants
that name "the spec state after `ci` iterations", that means the full
recursive `outer_loop` definition unfolds at every check — blowing the
rlimit fast.

Verus' answer: define `closed spec fn outer_state_at(...) = outer_loop(...)`
plus zero/step/full unfold lemmas. SMT treats the closed wrapper opaquely;
the unfold lemmas advance the spec state explicitly when needed.

This whole pattern (40 lines of wrappers per loop) doesn't exist on the
Lean side because Lean's elaborator is happier with recursive functions.

### Verifier attributes (Verus-specific)

Verus' `compute` carries three attributes that affect proof discharge:

- `#[verifier::rlimit(600)]` — bump SMT budget.
- `#[verifier::spinoff_prover]` — split each loop into its own SMT query.
- `#[verifier::loop_isolation(false)]` — let loop bodies see function-level
  ghost-var definitions. Without this, Theorem 1 invariants are
  unprovable because the ghost-var equality goes out of scope inside the
  body.

None affect soundness; all are about partitioning the SMT problem. Lean
has no analog because elaboration handles each definition separately by
default.

## Which prover for which kind of project?

These observations are about our specific proof, but the patterns
generalize:

- **Verifying a real-world crate where the source matters (you're going
  to ship the verified code, not a port):** Aeneas/Lean. Extraction
  preserves the source; deviations are limited and patched.
- **Verifying a clean algorithm-first project (proving a known
  spec):** Verus. Closer to Rust syntax, faster iteration, better
  bookkeeping automation.
- **Heavy modular/integer arithmetic:** Lean has the edge — `omega`,
  `nlinarith`, `ring_nf` are mature; Verus' `nonlinear_arith` is more
  manual.
- **Heavy state-machine / pre/post / sequential I/O reasoning:** Verus has
  the edge — vstd's `Tracked`/`Ghost` infrastructure and the
  spinoff_prover machinery scale well.

## The session-level story

This case study took (as Claude's calendar time, with human oversight):

- **Lean+Aeneas:** ~10h agent work + 2h human oversight to reach
  sorry-free.
- **Verus:** roughly comparable agent time; the user observed it in real
  time over several focused sessions.

Both proofs were AI-assisted (Claude); neither was hand-written by a human.
The Verus proof followed the Lean proof closely enough that "use the same
lemma names, port the structure" was the working method, not "re-discover
from scratch."
