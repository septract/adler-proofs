//! Adler-32 — Verus verification port.
//!
//! This file is a stripped-down `lib.rs` corresponding to
//! `deps/adler/src/lib.rs`. Only the pieces needed to make `Adler32::compute`
//! exist and be callable are kept. See `README.md` for the deviation policy.
//!
//! ## Deviations from the original `deps/adler/src/lib.rs`
//!
//! - Dropped doc comments, `#![doc(...)]`, `#![no_std]` glue.
//! - Dropped the `Hasher` impl, `BufRead`-based `adler32(...)`, `adler32_slice`,
//!   `Default` impl, and `from_checksum`. None of these touch `compute`.
//! - Made `Adler32.a`/`.b` `pub(crate)` instead of private so the spec can
//!   reference them. (Original had them private; the proof needs access.)
//! - `new()` body inlined `{ a: 1, b: 0 }` instead of going through `Default`.

use vstd::prelude::*;

pub mod algo;
pub mod spec;

use crate::spec::{adler_mod, adler_spec, compute_pure};

verus! {

#[derive(Copy, Clone)]
pub struct Adler32 {
    pub a: u16,  // DEVIATION: `pub` rather than private so spec funcs can see them.
    pub b: u16,
}

impl Adler32 {
    /// Well-formedness: `a, b` are kept in `0..MOD` between calls.
    pub open spec fn wf(self) -> bool {
        (self.a as nat) < adler_mod() && (self.b as nat) < adler_mod()
    }

    pub fn new() -> (r: Self)
        ensures r.wf(), r == (Adler32 { a: 1, b: 0 }),
    {
        Adler32 { a: 1, b: 0 }
    }

    pub fn checksum(&self) -> u32 {
        ((self.b as u32) << 16) | (self.a as u32)
    }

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
