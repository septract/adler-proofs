//! Adler-32 — Verus verification port of `deps/adler`.
//!
//! Parallel to the Lean+Aeneas proof in `proofs/Adler/`. Verifies the same
//! algorithm against the same byte-at-a-time specification, using Verus.
//!
//! - `src/lib.rs` — the public `Adler32` API: `new()`, `checksum()`,
//!   `write_slice()`. Stripped down from `deps/adler/src/lib.rs` — the
//!   `Hasher`/`BufRead`/`Default`/`no_std`/doctest plumbing is dropped
//!   (none of it touches the algorithm).
//! - `src/algo.rs` — `Adler32::compute(&mut self, bytes: &[u8])`, the
//!   chunked vectorized Adler-32 loop. Near-line-for-line port of
//!   `deps/adler/src/algo.rs`; each surface deviation marked `// DEVIATION`.
//!   Carries the panic-freedom + refinement-to-`compute_pure` proof.
//! - `src/spec.rs` — the mathematical specification (`adler_spec`) and the
//!   pure functional model (`compute_pure`), plus the algebraic identity
//!   `compute_pure == adler_spec` (`compute_pure_eq_spec`).
//!
//! End-to-end result on `compute` and `write_slice` (sorry-free, no
//! `external_body` / `assume`, passes `--no-cheating`):
//!
//! ```text
//! (final(self).a as nat, final(self).b as nat)
//!     == adler_spec((old(self).a as nat, old(self).b as nat), bytes@)
//! ```

use vstd::prelude::*;

pub mod algo;
pub mod spec;

use crate::spec::{adler_mod, adler_spec};

verus! {

/// Adler-32 state. Mirrors `deps/adler/src/lib.rs`'s `Adler32`. (DEVIATION:
/// fields are `pub` here rather than private so spec functions can name them.)
#[derive(Copy, Clone)]
pub struct Adler32 {
    pub a: u16,
    pub b: u16,
}

impl Adler32 {
    /// Well-formedness: between calls, both lanes are kept below MOD = 65521.
    /// Established by `new()` and preserved by every `write_slice()` call.
    pub open spec fn wf(self) -> bool {
        (self.a as nat) < adler_mod() && (self.b as nat) < adler_mod()
    }

    /// Construct the initial Adler-32 state `(a=1, b=0)`.
    pub fn new() -> (r: Self)
        ensures r.wf(), r == (Adler32 { a: 1, b: 0 }),
    {
        Adler32 { a: 1, b: 0 }
    }

    /// Pack the state as a `u32` checksum: `(b << 16) | a`.
    pub fn checksum(&self) -> u32 {
        ((self.b as u32) << 16) | (self.a as u32)
    }

    /// Update the state with `bytes`, equivalent to the byte-at-a-time
    /// Adler-32 spec. The full correctness theorem lives here:
    ///
    /// ```text
    /// (final(self).a, final(self).b) == adler_spec((old.a, old.b), bytes@)
    /// ```
    ///
    /// (Composed from Theorem 1, `compute matches compute_pure`, and
    /// Theorem 2, `compute_pure == adler_spec`.)
    pub fn write_slice(&mut self, bytes: &[u8])
        requires old(self).wf(),
        ensures
            final(self).wf(),
            (final(self).a as nat, final(self).b as nat)
                == adler_spec((old(self).a as nat, old(self).b as nat), bytes@),
    {
        self.compute(bytes);
    }
}

} // verus!
