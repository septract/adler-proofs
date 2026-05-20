# verus-adler

Parallel Verus verification of the Adler-32 implementation in `deps/adler/`.
The Lean/Aeneas proof lives in `proofs/Adler/`; this crate aims to verify the
**same** Rust code with Verus, against the **same** specification, as an
independent confirmation.

The source is intended to be **line-for-line equal** to `deps/adler/src/algo.rs`
unless Verus forces a change. Every deviation is marked with a
`// DEVIATION:` comment in the source and listed in the table below.

## Goals

1. **Panic freedom** of `Adler32::compute` — no `u32` arithmetic overflow.
2. **Functional correctness** of `Adler32::compute` against `adler_spec`
   (byte-at-a-time mod-MOD formula matching `proofs/Adler/Correctness.lean`'s
   `adler32_spec`).

## Layout

- `src/lib.rs` — minimal `Adler32` struct + `new`/`checksum`/`write_slice`.
  Drops `Hasher`, `BufRead`, `no_std` glue, and doctests — these are
  packaging concerns, not algorithm. The original is preserved in
  `deps/adler/src/lib.rs`.
- `src/algo.rs` — line-for-line port of `deps/adler/src/algo.rs`,
  wrapped in `verus! { ... }`. This is the file the user cares about.
- `src/spec.rs` — `spec fn adler_spec` (byte-at-a-time mod-MOD formula).
- `verify.sh` — convenience: invoke `verus src/lib.rs`.

## Running

```bash
./verify.sh           # default: verify everything
verus src/lib.rs      # equivalent direct invocation
```

## Deviations from `deps/adler/src/algo.rs`

Each is marked in source with a `// DEVIATION:` comment.

| Location | Original | Verus port | Reason |
|----------|----------|------------|--------|
| top of file | `use std::ops::{AddAssign, MulAssign, RemAssign};` | dropped | trait impls replaced by inherent methods below |
| `a_vec += val` etc. | trait `+=`, `%=`, `*=` operators | `a_vec.add_assign(val)` etc. (method-call syntax) | Verus: "does not yet support overloaded op-assignment operator" |
| `impl AddAssign<Self> for U32X4` (and `RemAssign`, `MulAssign`) | three trait impls | three inherent methods of the same name on `impl U32X4` | unsupported trait dispatch in `verus!` |
| `for s in self.0.iter_mut() { *s ... }` (in `U32X4` methods) | iterator over `&mut [u32; 4]` | `for i in 0..4usize { self.0[i] ... }` | Verus: `slice::iter::IterMut` not supported |
| `for chunk in chunked_bytes.chunks_exact(CHUNK_SIZE)` | iterator | `for ci in 0..n_chunks { let chunk_base = ci * CHUNK_SIZE; ... }` (indexed into the original `bytes` slice) | Verus: `slice::chunks_exact` not supported (vstd specs are limited) |
| `for byte_vec in chunk.chunks_exact(4)` | inner-iterator | `for bj in 0..n_inner_per_chunk { let off = chunk_base + bj * 4; ... }` | same |
| `let val = U32X4::from(byte_vec);` | from `&[u8]` | `let val = U32X4::from_bytes(bytes[off], bytes[off+1], bytes[off+2], bytes[off+3]);` | call sites now index directly; passing four `u8`s is smoother for Verus |
| `for &av in a_vec.0.iter()` (and `b_vec`, `remainder.iter()`) | ref pattern on slice iter | `for i in 0..4usize` + index, or `for i in n_aligned..bytes.len()` for tail | Verus: ref patterns not supported, plus `iter()` on `[u32; 4]` / `&[u8]` not specified |
| `let (bytes, remainder) = bytes.split_at(...)` and `let (chunked_bytes, remainder_chunk) = bytes.split_at(...)` | binding shadowing + sub-slices | replaced with index variables `n_aligned`, `chunk_end`, `remainder_chunk_len`; loops index into the original `bytes` | avoids relying on `split_at`/sub-slice Verus specs while preserving identical control flow |
| (proof additions, not in original) | — | `verus!` macro wrapper, `requires`/`ensures` clauses on `U32X4` methods, loop `invariant` clauses, `proof { ... assert by(nonlinear_arith) ... }` blocks | spec annotations needed to verify — purely additive, do not alter run-time behavior |

## Status

- [x] Milestone 1: typechecks under Verus (dialect issues resolved)
- [x] Milestone 2: panic freedom for `compute` — **62 verified, 0 errors**.
  Loop invariants and `by(nonlinear_arith)` proof hints in place for the
  outer chunk loop, inner accumulator loop, remainder-chunk loop, post-combine
  4-iter folds, and scalar-tail loop. The 4.29 G upper bound on `b_vec[j]`
  during the chunked inner loop (tightest spot in the whole proof — value is
  4,294,733,753 against u32::MAX = 4,294,967,295) verifies.
- [~] Milestone 3: functional correctness — **architecture in place**.
  - [x] `Adler32::wf()` predicate (`a, b < MOD`).
  - [x] `wf()` preserved by `compute` and `write_slice` (falls out of the
    final `(a % MOD) as u16` cast plus panic freedom).
  - [x] `adler_step`, `adler_run`, `adler_spec` (byte-at-a-time spec).
  - [x] `inner_step`, `inner_loop`, `outer_step`, `outer_loop`,
    `trailing_step`, `trailing_loop`, `combine`, `chunks_of`, `compute_pure`
    — pure functional model mirroring the chunked algorithm.
  - [x] `adler_run_snoc` helper (running spec from a growing prefix).
  - [ ] **Theorem 1 (refinement)**: `compute` matches `compute_pure`.
    Requires ghost-mirroring each phase through invariants. Estimated
    150-250 lines.
  - [ ] **Theorem 2 (algebraic)**: `compute_pure == adler_spec` (under wf).
    Bulk of the work; see `src/spec.rs` for the proof-chain roadmap (analogs
    of Lean's `flat_weighted_sum_eq_lanes`, `combine_b_correct`, etc.).
    Estimated 300-500 lines of Verus, mechanical port from the ~1300-line
    Lean `Correctness.lean`.
