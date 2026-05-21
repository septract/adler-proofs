# Adler-32: a two-prover formal-verification case study

Released under [BSD 3-Clause](LICENSE).


End-to-end correctness proof for the
[`adler`](https://crates.io/crates/adler) crate's `Adler32::compute` —
verified twice, once with **Lean + Aeneas** and once with **Verus**, against
the same byte-at-a-time mathematical specification. Both proofs are
sorry-free and pass the strictest available checks.

This repo is a comparative case study of two contemporary approaches to
proving Rust code correct.

## What's proved

For `Adler32::compute(&mut self, bytes: &[u8])` (the chunked, vectorized
Adler-32 inner loop):

1. **Panic freedom** — no `u32` overflow, no out-of-bounds slice access, no
   division-by-zero. Tight: the inner accumulator reaches ~4.29 G against
   `u32::MAX`.
2. **Functional correctness** — the post-state matches the byte-at-a-time
   Adler-32 spec:
   ```
   a := (a + byte) mod 65521
   b := (b + a)    mod 65521
   ```
   applied to each byte in turn, starting from `(self.a, self.b)`.

Both properties are mechanically checked in both provers.

## Layout

```
deps/adler/         the upstream Rust crate, lightly patched for extractability
                    (gitignored; see docs/extraction.md to reconstruct)

lean/               Lean + Aeneas proof
  Adler/            ~5800 lines of Lean, sorry-free
  Adler.lean        crate-level imports
  lakefile.toml     Lake build config

verus/              Verus proof
  src/              ~3700 lines (algo.rs ports adler's algo.rs; spec.rs has the
                    math; lib.rs the public API)
  verify.sh         convenience runner: ./verify.sh [--no-cheating]
  README.md         Verus-side details

docs/
  extraction.md     how to reconstruct the Aeneas extraction from upstream adler
  extraction.patch  the two semantics-preserving edits Aeneas needs (~10 lines)
  proof-design.md   the math: refinement + algebraic identity, shared by both proofs
  comparison.md     Verus vs Lean+Aeneas — line counts, idioms, where each shines
```

## Reproducing

### Verus side

```bash
cd verus
./verify.sh                 # → 253 verified, 0 errors
./verify.sh --no-cheating   # also bans assume/admit/external_body
```

Requires the [official Verus
binary](https://github.com/verus-lang/verus/releases) on `PATH`. We've used
release `0.2026.05.17.e479cce`.

### Lean side

```bash
cd lean
lake update            # one-time: fetches Aeneas + mathlib at the pinned commits
lake build             # → builds Adler.lean and dependencies; takes a few minutes
```

Requires Lean 4 (per `lean/lean-toolchain`) and `elan`. `lake update` resolves
the Aeneas dependency from
[`github.com/AeneasVerif/aeneas`](https://github.com/AeneasVerif/aeneas) at
the commit pinned in `lake-manifest.json`; no manual checkout needed.

The proof files split into Aeneas-generated `Funs.lean`/`Types.lean` (regenerable
from `deps/adler/` per [`docs/extraction.md`](docs/extraction.md)) and
hand-written `PanicFreedom.lean` / `Correctness.lean`.

### Re-extracting from adler source

`deps/adler/` and `out/adler.llbc` are both gitignored. See
[`docs/extraction.md`](docs/extraction.md) for the recipe.

## Result at a glance

|                                | Lean + Aeneas       | Verus              |
|--------------------------------|---------------------|--------------------|
| Panic-freedom proof            | `PanicFreedom.lean` | inline in `algo.rs` |
| Refinement                     | `Correctness.lean` Theorem 1 | inline in `algo.rs` |
| Algebraic spec equivalence     | `Correctness.lean` Theorem 2 | `spec.rs`         |
| Total proof lines              | ~5800               | ~3700              |
| Soundness escapes              | 0 `sorry`           | 0 `external_body` / `assume()`, passes `--no-cheating` |
| Build time (cold cache)        | a few minutes (Lean) | ~30s (Verus)     |

See [`docs/comparison.md`](docs/comparison.md) for the detailed comparison.

## Why Adler-32 (and not something simpler)?

Adler-32 is small but algorithmically non-trivial. The shipping `adler` crate
ships a chunked, vectorized implementation that defers modular reductions
across an unrolled inner loop, with the chunk size chosen so the accumulator
just barely fits in `u32`. Proving correctness requires both:

- **Refinement** (the imperative loops produce what a clean pure model says),
  which exercises both provers' loop-invariant + ghost-state machinery.
- **An algebraic identity** (the chunked vectorized computation equals the
  byte-at-a-time spec, modulo MOD = 65521), which exercises the algebraic
  reasoning end — modular arithmetic, vector-to-scalar combination, weighted
  sums.

The "tight" panic-freedom bound (b_vec ≈ 4.29 G against u32::MAX) means
neither prover gets to be sloppy; the constants `CHUNK_SIZE = 5552·4` and
`MOD = 65521` are load-bearing.
