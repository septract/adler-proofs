//! Adler-32 specification and proof of correctness for the chunked pure model.
//!
//! ## Three layers
//!
//! 1. **`adler_spec`** — the textbook byte-at-a-time mod-MOD formula. This is
//!    what we ultimately verify against. State is `(a, b): (nat, nat)` and one
//!    step is `a := (a + byte) % 65521; b := (b + a) % 65521`. Matches
//!    `adler32_spec` in `proofs/Adler/Correctness.lean`.
//!
//! 2. **`compute_pure`** — a pure functional model of the *chunked vectorized*
//!    algorithm in `crate::algo::compute`. Same outer/inner loop structure,
//!    same `CHUNK_SIZE = 5552·4`, same deferred-mod reductions, same vector→
//!    scalar combine, same scalar tail. The companion crate `crate::algo`
//!    proves the imperative `compute` matches this (Theorem 1, in `algo.rs`).
//!
//! 3. **`compute_pure_eq_spec`** (Theorem 2) — `compute_pure == adler_spec`
//!    for any `init` with both lanes < MOD. The algebraic content of
//!    correctness; the meaty step is the vector→scalar identity
//!    `flat_weighted_sum_eq_lanes`.
//!
//! ## Closed-spec wrappers for use in `compute`'s loop invariants
//!
//! At the bottom of this file: `outer_state_at`, `inner_state_at`,
//! `trailing_state_at` — *closed* wrappers (SMT doesn't auto-unfold them)
//! around the recursive `outer_loop` / `inner_loop` / `trailing_loop`
//! functions, with zero/step/full unfold lemmas. These exist so that
//! `algo::compute`'s loop invariants can name "the spec state after `k`
//! loop iterations" without busting Verus' SMT resource budget on every
//! invariant check.
//!
//! ## Lean cross-reference
//!
//! Every nontrivial lemma carries a `// (Lean: <name>.)` comment pointing to
//! its analog in `proofs/Adler/Correctness.lean`. The Verus structure
//! parallels the Lean one almost lemma-for-lemma; where my naming diverges
//! (e.g. Verus `trailing_loop` = Lean `imp_loop`), the comment notes it.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{
    lemma_mod_bound, lemma_add_mod_noop, lemma_mod_adds,
    lemma_mul_mod_noop_left, lemma_mul_mod_noop_right, lemma_mul_mod_noop_general,
};
use vstd::seq::{axiom_seq_add_index1, axiom_seq_add_index2};

verus! {

pub open spec fn adler_mod() -> nat { 65521 }

/// One spec step: `(a, b) → ((a + byte) % MOD, ((a + byte) % MOD + b) % MOD)`.
pub open spec fn adler_step(s: (nat, nat), byte: nat) -> (nat, nat) {
    let a = (s.0 + byte) % adler_mod();
    let b = (s.1 + a) % adler_mod();
    (a, b)
}

/// Fold the spec step over a sequence of byte values.
pub open spec fn adler_run(init: (nat, nat), bytes: Seq<nat>) -> (nat, nat)
    decreases bytes.len()
{
    if bytes.len() == 0 {
        init
    } else {
        adler_run(adler_step(init, bytes[0]), bytes.skip(1))
    }
}

/// Convenience: spec for `compute(self, bytes)` — runs `adler_run` from
/// `(self.a, self.b)` over `bytes` viewed as a `Seq<nat>`.
pub open spec fn adler_spec(s: (nat, nat), bytes: Seq<u8>) -> (nat, nat) {
    adler_run(s, bytes.map_values(|b: u8| b as nat))
}

/// `adler_run` on an empty sequence is the identity.
pub proof fn adler_run_empty(init: (nat, nat))
    ensures adler_run(init, Seq::<nat>::empty()) == init,
{
}

/// Step-then-run equals run-then-take-suffix — useful for loop invariants
/// that grow the processed-bytes prefix.
pub proof fn adler_run_snoc(init: (nat, nat), bytes: Seq<nat>, byte: nat)
    ensures adler_run(init, bytes.push(byte))
            == adler_step(adler_run(init, bytes), byte),
    decreases bytes.len(),
{
    let pushed = bytes.push(byte);
    if bytes.len() == 0 {
        assert(pushed =~= seq![byte]);
        assert(pushed.len() == 1);
        assert(pushed[0] == byte);
        assert(pushed.skip(1) =~= Seq::<nat>::empty());
        // adler_run(init, pushed)
        //   = adler_run(adler_step(init, byte), empty)
        //   = adler_step(init, byte)
        // adler_step(adler_run(init, empty), byte) = adler_step(init, byte)
        assert(adler_run(init, bytes) == init);
        assert(adler_run(adler_step(init, byte), Seq::<nat>::empty())
                == adler_step(init, byte));
    } else {
        assert(pushed.len() == bytes.len() + 1);
        assert(pushed[0] == bytes[0]);
        assert(pushed.skip(1) =~= bytes.skip(1).push(byte));
        adler_run_snoc(adler_step(init, bytes[0]), bytes.skip(1), byte);
        // IH: adler_run(adler_step(init, bytes[0]), bytes.skip(1).push(byte))
        //      == adler_step(adler_run(adler_step(init, bytes[0]), bytes.skip(1)), byte)
        // Both sides unfold to that:
        //   LHS: adler_run(init, pushed) = adler_run(adler_step(init, pushed[0]), pushed.skip(1))
        //                                = adler_run(adler_step(init, bytes[0]), bytes.skip(1).push(byte))
        //   RHS: adler_step(adler_run(init, bytes), byte)
        //         = adler_step(adler_run(adler_step(init, bytes[0]), bytes.skip(1)), byte)
    }
}

// ============================================================================
// Pure functional model of `compute` (chunked, vectorized).
//
// Each spec function below mirrors a piece of `algo::compute`'s body — same
// names, same shapes, same arithmetic. `compute_pure` is the top-level model;
// Theorem 1 (in algo.rs) proves the imperative `compute` matches it.
// ============================================================================

/// CHUNK_SIZE constant in spec form.
pub open spec fn chunk_size() -> nat { 5552 * 4 }

/// The 4-byte inner step on (a_vec, b_vec). Mirrors:
///   `a_vec += val; b_vec += a_vec;` from algo.rs.
/// `sub` is a 4-byte chunk (we treat shorter inputs as zero-padded by taking 0).
pub open spec fn inner_step(
    acc: (Seq<nat>, Seq<nat>),
    sub: Seq<nat>,
) -> (Seq<nat>, Seq<nat>) {
    let (av, bv) = acc;
    let av_new = Seq::new(4, |i: int| av[i] + sub[i]);
    let bv_new = Seq::new(4, |i: int| bv[i] + av_new[i]);
    (av_new, bv_new)
}

/// Apply `inner_step` to every 4-byte chunk in `chunk`. `chunk` is assumed
/// to have length divisible by 4 and contain 4-byte sub-chunks.
pub open spec fn inner_loop(
    init: (Seq<nat>, Seq<nat>),
    chunk: Seq<nat>,
) -> (Seq<nat>, Seq<nat>)
    decreases chunk.len()
{
    if chunk.len() < 4 {
        init
    } else {
        inner_loop(inner_step(init, chunk.take(4)), chunk.skip(4))
    }
}

/// Chunks-of-chunks version of `inner_loop` — matches Lean's
/// `chunks.foldl inner_step` form directly. Used in algebraic reasoning.
pub open spec fn inner_loop_chunks(
    init: (Seq<nat>, Seq<nat>),
    chunks: Seq<Seq<nat>>,
) -> (Seq<nat>, Seq<nat>)
    decreases chunks.len()
{
    if chunks.len() == 0 {
        init
    } else {
        inner_loop_chunks(inner_step(init, chunks[0]), chunks.skip(1))
    }
}

/// `inner_loop_chunks` preserves length-4 vectors.
pub proof fn inner_loop_chunks_len4(
    init: (Seq<nat>, Seq<nat>),
    chunks: Seq<Seq<nat>>,
)
    requires init.0.len() == 4, init.1.len() == 4,
    ensures
        inner_loop_chunks(init, chunks).0.len() == 4,
        inner_loop_chunks(init, chunks).1.len() == 4,
    decreases chunks.len(),
{
    if chunks.len() == 0 {
    } else {
        let step = inner_step(init, chunks[0]);
        assert(step.0.len() == 4);
        assert(step.1.len() == 4);
        inner_loop_chunks_len4(step, chunks.skip(1));
    }
}

/// Modular reduction applied lane-wise.
pub open spec fn vec_mod(v: Seq<nat>) -> Seq<nat> {
    Seq::new(4, |i: int| v[i] % adler_mod())
}

/// One outer (CHUNK_SIZE-sized) step: inner loop, then mods.
/// Mirrors the body of the outer `for ci in 0..n_chunks` loop.
pub open spec fn outer_step(
    a: nat,
    state: (nat, Seq<nat>, Seq<nat>),
    chunk: Seq<nat>,
) -> (nat, Seq<nat>, Seq<nat>) {
    let (b, av, bv) = state;
    let (av_p, bv_p) = inner_loop((av, bv), chunk);
    let b_new = (b + chunk_size() * a) % adler_mod();
    (b_new, vec_mod(av_p), vec_mod(bv_p))
}

/// Apply `outer_step` to a sequence of CHUNK_SIZE-sized chunks.
pub open spec fn outer_loop(
    a: nat,
    state: (nat, Seq<nat>, Seq<nat>),
    chunks: Seq<Seq<nat>>,
) -> (nat, Seq<nat>, Seq<nat>)
    decreases chunks.len()
{
    if chunks.len() == 0 {
        state
    } else {
        outer_loop(a, outer_step(a, state, chunks[0]), chunks.skip(1))
    }
}

/// Trailing-byte step (no mod yet — final mod at end).
pub open spec fn trailing_step(s: (nat, nat), byte: nat) -> (nat, nat) {
    let a = s.0 + byte;
    let b = s.1 + a;
    (a, b)
}

/// Fold trailing_step over remainder bytes.
pub open spec fn trailing_loop(s: (nat, nat), bytes: Seq<nat>) -> (nat, nat)
    decreases bytes.len()
{
    if bytes.len() == 0 {
        s
    } else {
        trailing_loop(trailing_step(s, bytes[0]), bytes.skip(1))
    }
}

/// The combine step. Mirrors:
///   b_vec *= 4; b_vec[1] += MOD - a_vec[1]; b_vec[2] += (MOD - a_vec[2])*2;
///   b_vec[3] += (MOD - a_vec[3])*3;
///   for i in 0..4: a += a_vec[i];
///   for i in 0..4: b += b_vec[i];
/// Returns the post-combine (a, b).
pub open spec fn combine(a: nat, b: nat, av: Seq<nat>, bv: Seq<nat>) -> (nat, nat) {
    // `av[i]` and `bv[i]` are assumed already-reduced mod MOD, so `MOD - av[i]`
    // is a true nat. We cast to make Verus' type inference happy.
    let bv0: nat = bv[0] * 4;
    let bv1: nat = bv[1] * 4 + (adler_mod() - av[1]) as nat;
    let bv2: nat = bv[2] * 4 + ((adler_mod() - av[2]) * 2) as nat;
    let bv3: nat = bv[3] * 4 + ((adler_mod() - av[3]) * 3) as nat;
    let a_new: nat = a + av[0] + av[1] + av[2] + av[3];
    let b_new: nat = b + bv0 + bv1 + bv2 + bv3;
    (a_new, b_new)
}

/// Pure model of `compute` — same chunked structure as the Rust algo.rs.
/// Returns the final (a, b) (already mod-reduced).
pub open spec fn compute_pure(init: (nat, nat), bytes: Seq<u8>) -> (nat, nat) {
    let (a, b) = init;
    let raw: Seq<nat> = bytes.map_values(|x: u8| x as nat);
    let trail_len = raw.len() % 4;
    let main_len = (raw.len() - trail_len) as nat;
    let main_bytes = raw.take(main_len as int);
    let remainder = raw.skip(main_len as int);
    let chunk_rem = main_len % chunk_size();
    let chunked_len = (main_len - chunk_rem) as nat;
    let chunked = main_bytes.take(chunked_len as int);
    let rem_chunk = main_bytes.skip(chunked_len as int);
    // Split `chunked` into CHUNK_SIZE-sized chunks.
    let outer_chunks = chunks_of(chunked, chunk_size());
    let av0 = Seq::new(4, |i: int| 0nat);
    let bv0 = Seq::new(4, |i: int| 0nat);
    let (b1, av1, bv1) = outer_loop(a, (b, av0, bv0), outer_chunks);
    // Remainder chunk: inner loop on (av1, bv1) over rem_chunk's 4-byte sub-chunks,
    // then mods, then `b += rem_chunk.len() * a`, then mod again, then combine, then trailing.
    let (av2, bv2) = inner_loop((av1, bv1), rem_chunk);
    let av3 = vec_mod(av2);
    let bv3 = vec_mod(bv2);
    let b2 = (b1 + rem_chunk.len() * a) % adler_mod();
    let (a4, b4) = combine(a, b2, av3, bv3);
    let (a5, b5) = trailing_loop((a4, b4), remainder);
    (a5 % adler_mod(), b5 % adler_mod())
}

/// Split a sequence into chunks of size `n`. Tail-drop any partial chunk.
pub open spec fn chunks_of(s: Seq<nat>, n: nat) -> Seq<Seq<nat>>
    decreases s.len()
{
    if s.len() < n || n == 0 {
        Seq::empty()
    } else {
        seq![s.take(n as int)] + chunks_of(s.skip(n as int), n)
    }
}

// ============================================================================
// Foundation lemmas for compute_pure_eq_spec.
//
// Ported from `proofs/Adler/Correctness.lean`. Each lemma keeps the Lean name
// (or close to it) so the correspondence is easy to track. Where my Verus
// `trailing_loop` plays the role of Lean's `imp_loop`, the Lean name appears
// in a comment.
// ============================================================================

/// `trailing_step` preserves mod-MOD equivalence. (Lean: `trailing_step_mod_eq`.)
pub proof fn trailing_step_mod_eq(s: (nat, nat), sp: (nat, nat), byte: nat)
    requires
        s.0 % adler_mod() == sp.0 % adler_mod(),
        s.1 % adler_mod() == sp.1 % adler_mod(),
    ensures
        trailing_step(s, byte).0 % adler_mod()
            == trailing_step(sp, byte).0 % adler_mod(),
        trailing_step(s, byte).1 % adler_mod()
            == trailing_step(sp, byte).1 % adler_mod(),
{
    // s.0 + byte mod MOD == sp.0 + byte mod MOD given the hypothesis.
    // Use vstd's lemma_mod_add or directly via:
    assert((s.0 + byte) % adler_mod() == (sp.0 + byte) % adler_mod()) by {
        assert((s.0 + byte) % adler_mod() == ((s.0 % adler_mod()) + byte) % adler_mod())
            by (nonlinear_arith);
        assert((sp.0 + byte) % adler_mod() == ((sp.0 % adler_mod()) + byte) % adler_mod())
            by (nonlinear_arith);
    }
    let ta = (s.0 + byte) % adler_mod();
    let tap = (sp.0 + byte) % adler_mod();
    // ta == tap modulo MOD (we proved equality of these two values above).
    // For b: trailing_step.1 = s.1 + (s.0 + byte) = s.1 + new_a.
    // Need: (s.1 + (s.0 + byte)) % MOD == (sp.1 + (sp.0 + byte)) % MOD.
    assert(trailing_step(s, byte).1 == s.1 + (s.0 + byte));
    assert(trailing_step(sp, byte).1 == sp.1 + (sp.0 + byte));
    assert((s.1 + (s.0 + byte)) % adler_mod()
            == (sp.1 + (sp.0 + byte)) % adler_mod()) by {
        // (a + b) % m == ((a%m) + (b%m)) % m
        // Both sides reduce via componentwise mod equivalence on s.1/sp.1 and s.0+byte/sp.0+byte.
        assert((s.1 + (s.0 + byte)) % adler_mod()
                == ((s.1 % adler_mod()) + ((s.0 + byte) % adler_mod())) % adler_mod())
            by (nonlinear_arith);
        assert((sp.1 + (sp.0 + byte)) % adler_mod()
                == ((sp.1 % adler_mod()) + ((sp.0 + byte) % adler_mod())) % adler_mod())
            by (nonlinear_arith);
    }
}

/// `trailing_loop` preserves mod-MOD equivalence. (Lean: `imp_loop_mod_eq`.)
pub proof fn trailing_loop_mod_eq(s: (nat, nat), sp: (nat, nat), bytes: Seq<nat>)
    requires
        s.0 % adler_mod() == sp.0 % adler_mod(),
        s.1 % adler_mod() == sp.1 % adler_mod(),
    ensures
        trailing_loop(s, bytes).0 % adler_mod()
            == trailing_loop(sp, bytes).0 % adler_mod(),
        trailing_loop(s, bytes).1 % adler_mod()
            == trailing_loop(sp, bytes).1 % adler_mod(),
    decreases bytes.len(),
{
    if bytes.len() == 0 {
        // trailing_loop(s, empty) == s
    } else {
        trailing_step_mod_eq(s, sp, bytes[0]);
        trailing_loop_mod_eq(
            trailing_step(s, bytes[0]),
            trailing_step(sp, bytes[0]),
            bytes.skip(1),
        );
    }
}

/// `adler_run` and `trailing_loop` agree mod MOD componentwise (no init
/// precondition). (Lean: `adler32_run_eq_imp_loop_mod`.)
pub proof fn adler_run_eq_trailing_loop_mod(init: (nat, nat), bytes: Seq<nat>)
    ensures
        adler_run(init, bytes).0 % adler_mod()
            == trailing_loop(init, bytes).0 % adler_mod(),
        adler_run(init, bytes).1 % adler_mod()
            == trailing_loop(init, bytes).1 % adler_mod(),
    decreases bytes.len(),
{
    if bytes.len() == 0 {
        // both equal init
    } else {
        // Step values:
        //   adler_step(init, b).0 == (init.0 + b) % MOD
        //   trailing_step(init, b).0 == init.0 + b
        // These agree mod MOD.
        let astep = adler_step(init, bytes[0]);
        let tstep = trailing_step(init, bytes[0]);
        assert(astep.0 % adler_mod() == tstep.0 % adler_mod()) by {
            assert(astep.0 == (init.0 + bytes[0]) % adler_mod());
            assert(tstep.0 == init.0 + bytes[0]);
            assert(((init.0 + bytes[0]) % adler_mod()) % adler_mod()
                    == (init.0 + bytes[0]) % adler_mod()) by (nonlinear_arith);
        }
        assert(astep.1 % adler_mod() == tstep.1 % adler_mod()) by {
            // astep.1 = ((init.1 + astep.0) % MOD); tstep.1 = init.1 + tstep.0.
            assert(astep.1 == (init.1 + astep.0) % adler_mod());
            assert(tstep.1 == init.1 + tstep.0);
            // Need (init.1 + astep.0) mod MOD == (init.1 + tstep.0) mod MOD.
            // astep.0 = (init.0 + bytes[0]) mod MOD; tstep.0 = init.0 + bytes[0].
            assert((init.1 + astep.0) % adler_mod()
                    == ((init.1 % adler_mod()) + (astep.0 % adler_mod())) % adler_mod())
                by (nonlinear_arith);
            assert((init.1 + tstep.0) % adler_mod()
                    == ((init.1 % adler_mod()) + (tstep.0 % adler_mod())) % adler_mod())
                by (nonlinear_arith);
            // (astep.0 % MOD) == (tstep.0 % MOD): shown above
            assert(astep.0 % adler_mod() == tstep.0 % adler_mod());
            // ⇒ same mod.
            assert(((init.1 % adler_mod()) + (astep.0 % adler_mod())) % adler_mod()
                    == ((init.1 % adler_mod()) + (tstep.0 % adler_mod())) % adler_mod());
            // Wrap the outer mod
            assert(((init.1 + astep.0) % adler_mod()) % adler_mod()
                    == (init.1 + astep.0) % adler_mod()) by (nonlinear_arith);
        }
        // IH on bytes.skip(1) from astep
        adler_run_eq_trailing_loop_mod(astep, bytes.skip(1));
        // Combine: adler_run(astep, skip) % MOD = trailing_loop(astep, skip) % MOD (IH)
        //          and trailing_loop(astep, skip) % MOD = trailing_loop(tstep, skip) % MOD
        //          by trailing_loop_mod_eq with astep mod == tstep mod.
        trailing_loop_mod_eq(astep, tstep, bytes.skip(1));
    }
}

/// `adler_run` always returns components < MOD when started reduced.
/// (Lean: `adler32_run_lt_mod`.)
pub proof fn adler_run_lt_mod(init: (nat, nat), bytes: Seq<nat>)
    requires init.0 < adler_mod(), init.1 < adler_mod(),
    ensures
        adler_run(init, bytes).0 < adler_mod(),
        adler_run(init, bytes).1 < adler_mod(),
    decreases bytes.len(),
{
    if bytes.len() == 0 {
    } else {
        let step = adler_step(init, bytes[0]);
        assert(step.0 < adler_mod());  // mod result
        assert(step.1 < adler_mod());
        adler_run_lt_mod(step, bytes.skip(1));
    }
}

/// Specialized: when init is reduced, the outer mod on the LHS drops.
/// (Lean: `adler32_run_eq_imp_loop_mod_of_lt`.)
pub proof fn adler_run_eq_trailing_loop_mod_of_lt(init: (nat, nat), bytes: Seq<nat>)
    requires init.0 < adler_mod(), init.1 < adler_mod(),
    ensures
        adler_run(init, bytes).0 == trailing_loop(init, bytes).0 % adler_mod(),
        adler_run(init, bytes).1 == trailing_loop(init, bytes).1 % adler_mod(),
{
    adler_run_lt_mod(init, bytes);
    adler_run_eq_trailing_loop_mod(init, bytes);
    // Now adler_run result < MOD ⇒ x % MOD == x.
    assert(adler_run(init, bytes).0 % adler_mod() == adler_run(init, bytes).0)
        by (nonlinear_arith)
        requires adler_run(init, bytes).0 < adler_mod(),;
    assert(adler_run(init, bytes).1 % adler_mod() == adler_run(init, bytes).1)
        by (nonlinear_arith)
        requires adler_run(init, bytes).1 < adler_mod(),;
}

// ============================================================================
// `trailing_loop` structural lemmas.
// ============================================================================

/// `trailing_loop` distributes over concat. (Lean: `imp_loop_append`.)
pub proof fn trailing_loop_append(init: (nat, nat), xs: Seq<nat>, ys: Seq<nat>)
    ensures
        trailing_loop(init, xs + ys)
            == trailing_loop(trailing_loop(init, xs), ys),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs + ys =~= ys);
    } else {
        assert((xs + ys)[0] == xs[0]);
        assert((xs + ys).skip(1) =~= xs.skip(1) + ys);
        trailing_loop_append(trailing_step(init, xs[0]), xs.skip(1), ys);
    }
}

/// Closed form: `a` becomes `init.0 + sum(xs)`. (Lean: `imp_loop_fst`.)
pub open spec fn seq_sum(xs: Seq<nat>) -> nat
    decreases xs.len()
{
    if xs.len() == 0 {
        0nat
    } else {
        xs[0] + seq_sum(xs.skip(1))
    }
}

pub proof fn trailing_loop_fst(init: (nat, nat), xs: Seq<nat>)
    ensures trailing_loop(init, xs).0 == init.0 + seq_sum(xs),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(seq_sum(xs) == 0);
    } else {
        let step = trailing_step(init, xs[0]);
        assert(step.0 == init.0 + xs[0]);
        trailing_loop_fst(step, xs.skip(1));
    }
}

/// "Weighted sum": each byte at position k contributes (|xs| − k) · xs[k].
/// I.e., weighted_sum([x0, x1, x2]) = 3·x0 + 2·x1 + 1·x2. (Lean: `weighted_sum`.)
pub open spec fn weighted_sum(xs: Seq<nat>) -> nat
    decreases xs.len()
{
    if xs.len() == 0 {
        0nat
    } else {
        xs.len() * xs[0] + weighted_sum(xs.skip(1))
    }
}

/// Closed form for the second component:
///   b' = b + |xs| · init.0 + weighted_sum(xs). (Lean: `imp_loop_snd`.)
pub proof fn trailing_loop_snd(init: (nat, nat), xs: Seq<nat>)
    ensures
        trailing_loop(init, xs).1
            == init.1 + xs.len() * init.0 + weighted_sum(xs),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(weighted_sum(xs) == 0);
        assert(xs.len() * init.0 == 0) by (nonlinear_arith) requires xs.len() == 0,;
    } else {
        let step = trailing_step(init, xs[0]);
        // step = (init.0 + xs[0], init.1 + init.0 + xs[0])
        trailing_loop_snd(step, xs.skip(1));
        // IH: trailing_loop(step, xs.skip(1)).1 == step.1 + xs.skip(1).len() * step.0 + weighted_sum(xs.skip(1))
        // Goal: trailing_loop(init, xs).1 == init.1 + xs.len() * init.0 + weighted_sum(xs)
        //
        // trailing_loop(init, xs) == trailing_loop(step, xs.skip(1))
        // RHS_IH = (init.1 + init.0 + xs[0]) + (xs.len() - 1) * (init.0 + xs[0]) + weighted_sum(xs.skip(1))
        //        = init.1 + init.0 + xs[0] + (xs.len() - 1) * init.0 + (xs.len() - 1) * xs[0] + ws_skip
        //        = init.1 + xs.len() * init.0 + xs.len() * xs[0] + ws_skip
        //        = init.1 + xs.len() * init.0 + weighted_sum(xs)
        assert(xs.len() >= 1);
        assert(xs.skip(1).len() == xs.len() - 1);
        assert(weighted_sum(xs) == xs.len() * xs[0] + weighted_sum(xs.skip(1)));
        // Algebraic finish — let SMT handle the linear part with one nonlinear hint.
        assert(xs.skip(1).len() * (init.0 + xs[0])
                == (xs.len() - 1) * init.0 + (xs.len() - 1) * xs[0]) by (nonlinear_arith)
            requires xs.skip(1).len() == xs.len() - 1,;
        assert((xs.len() - 1) * init.0 + init.0 == xs.len() * init.0) by (nonlinear_arith)
            requires xs.len() >= 1,;
        assert((xs.len() - 1) * xs[0] + xs[0] == xs.len() * xs[0]) by (nonlinear_arith)
            requires xs.len() >= 1,;
    }
}

/// Single-chunk closed form: trailing_loop on [c0, c1, c2, c3]. Foundation for
/// the vector→scalar identity. (Lean: `imp_loop_four`.)
pub proof fn trailing_loop_four(a: nat, b: nat, c0: nat, c1: nat, c2: nat, c3: nat)
    ensures
        trailing_loop((a, b), seq![c0, c1, c2, c3])
            == (a + c0 + c1 + c2 + c3,
                b + 4 * a + 4 * c0 + 3 * c1 + 2 * c2 + c3),
{
    let xs = seq![c0, c1, c2, c3];
    assert(xs.len() == 4);
    assert(xs[0] == c0);
    assert(xs.skip(1) =~= seq![c1, c2, c3]);
    assert(xs.skip(1)[0] == c1);
    assert(xs.skip(1).skip(1) =~= seq![c2, c3]);
    assert(xs.skip(1).skip(1)[0] == c2);
    assert(xs.skip(1).skip(1).skip(1) =~= seq![c3]);
    assert(xs.skip(1).skip(1).skip(1)[0] == c3);
    assert(xs.skip(1).skip(1).skip(1).skip(1) =~= Seq::<nat>::empty());
    // Use the closed forms directly.
    trailing_loop_fst((a, b), xs);
    trailing_loop_snd((a, b), xs);
    // After: trailing_loop((a,b), xs).0 == a + seq_sum(xs)
    //        trailing_loop((a,b), xs).1 == b + 4 * a + weighted_sum(xs)
    // Need: seq_sum(xs) == c0 + c1 + c2 + c3, weighted_sum(xs) == 4*c0 + 3*c1 + 2*c2 + c3.
    assert(seq_sum(xs) == c0 + c1 + c2 + c3) by {
        let s3 = seq![c3];
        let s23 = seq![c2, c3];
        let s123 = seq![c1, c2, c3];
        assert(s3.skip(1) =~= Seq::<nat>::empty());
        assert(s23.skip(1) =~= s3);
        assert(s123.skip(1) =~= s23);
        assert(xs.skip(1) =~= s123);
        assert(seq_sum(Seq::<nat>::empty()) == 0);
        assert(seq_sum(s3) == c3);
        assert(seq_sum(s23) == c2 + c3);
        assert(seq_sum(s123) == c1 + c2 + c3);
        assert(seq_sum(xs) == c0 + c1 + c2 + c3);
    }
    assert(weighted_sum(xs) == 4 * c0 + 3 * c1 + 2 * c2 + c3) by {
        let s3 = seq![c3];
        let s23 = seq![c2, c3];
        let s123 = seq![c1, c2, c3];
        assert(s3.skip(1) =~= Seq::<nat>::empty());
        assert(s23.skip(1) =~= s3);
        assert(s123.skip(1) =~= s23);
        assert(xs.skip(1) =~= s123);
        assert(weighted_sum(Seq::<nat>::empty()) == 0);
        assert(weighted_sum(s3) == 1 * c3);
        assert(weighted_sum(s23) == 2 * c2 + weighted_sum(s3));
        assert(weighted_sum(s123) == 3 * c1 + weighted_sum(s23));
        assert(weighted_sum(xs) == 4 * c0 + weighted_sum(s123));
    }
    assert(trailing_loop((a, b), xs).0 == a + c0 + c1 + c2 + c3);
    assert(trailing_loop((a, b), xs).1 == b + 4 * a + 4 * c0 + 3 * c1 + 2 * c2 + c3);
}

// ============================================================================
// `lane` and the vector→scalar decomposition.
// ============================================================================

/// Extract lane `i` (0..4) from a sequence of 4-byte chunks. Each chunk is
/// assumed to have length ≥ 4 (caller's responsibility — usually = 4 exactly).
/// (Lean: `lane`.)
pub open spec fn lane(chunks: Seq<Seq<nat>>, i: int) -> Seq<nat> {
    chunks.map_values(|c: Seq<nat>| c[i])
}

/// `lane` preserves length. (Lean: `lane_length`.)
pub proof fn lane_length(chunks: Seq<Seq<nat>>, i: int)
    ensures lane(chunks, i).len() == chunks.len(),
{
}

/// `flatten` of a sequence of 4-element chunks has length 4 · |chunks|.
/// (Lean: `flatten_length_of_all_len4`.)
pub proof fn flatten_length_of_all_len4(chunks: Seq<Seq<nat>>)
    requires forall|c: Seq<nat>| chunks.contains(c) ==> c.len() == 4,
    ensures chunks.flatten().len() == 4 * chunks.len(),
    decreases chunks.len(),
{
    if chunks.len() == 0 {
        assert(chunks.flatten() =~= Seq::<nat>::empty());
    } else {
        assert(chunks.contains(chunks[0]));
        assert(chunks[0].len() == 4);
        assert(forall|c: Seq<nat>| chunks.skip(1).contains(c) ==> chunks.contains(c));
        flatten_length_of_all_len4(chunks.skip(1));
        // Verus' Seq::flatten is defined as: chunks[0] + chunks.drop_first().flatten()
        // Need to relate skip(1) to drop_first. They should be equal.
        assert(chunks.skip(1) =~= chunks.drop_first());
        // chunks.flatten().len() == chunks[0].len() + chunks.skip(1).flatten().len()
        //                        == 4 + 4 * (chunks.len() - 1) == 4 * chunks.len()
        assert(chunks.flatten().len() == 4 + 4 * (chunks.len() - 1)) by (nonlinear_arith)
            requires
                chunks.flatten().len() == chunks[0].len() + chunks.skip(1).flatten().len(),
                chunks[0].len() == 4,
                chunks.skip(1).flatten().len() == 4 * (chunks.len() - 1),
        ;
    }
}

/// Inner_loop on chunks (chunks-version) equals inner_loop on flattened bytes
/// (flat version) when every chunk has length 4.
/// Connects my two forms of inner_loop.
pub proof fn inner_loop_chunks_eq_flat(init: (Seq<nat>, Seq<nat>), chunks: Seq<Seq<nat>>)
    requires forall|c: Seq<nat>| chunks.contains(c) ==> c.len() == 4,
    ensures inner_loop_chunks(init, chunks) == inner_loop(init, chunks.flatten()),
    decreases chunks.len(),
{
    if chunks.len() == 0 {
        assert(chunks.flatten() =~= Seq::<nat>::empty());
    } else {
        assert(chunks.contains(chunks[0]));
        assert(chunks[0].len() == 4);
        assert(forall|c: Seq<nat>| chunks.skip(1).contains(c) ==> chunks.contains(c));
        assert(chunks.skip(1) =~= chunks.drop_first());
        // chunks.flatten() == chunks[0] + chunks.skip(1).flatten()
        let flat = chunks.flatten();
        assert(flat.len() >= 4) by {
            flatten_length_of_all_len4(chunks);
        }
        // Need flat.take(4) == chunks[0] and flat.skip(4) == chunks.skip(1).flatten()
        assert(flat.take(4) =~= chunks[0]);
        assert(flat.skip(4) =~= chunks.skip(1).flatten());
        // Inner step: inner_step(init, flat.take(4)) == inner_step(init, chunks[0])
        // Then by IH on chunks.skip(1):
        inner_loop_chunks_eq_flat(inner_step(init, chunks[0]), chunks.skip(1));
    }
}

/// `weighted_sum` distributes over concat.
/// (Lean: `weighted_sum_append`.)
pub proof fn weighted_sum_append(xs: Seq<nat>, ys: Seq<nat>)
    ensures
        weighted_sum(xs + ys)
            == weighted_sum(xs) + ys.len() * seq_sum(xs) + weighted_sum(ys),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs + ys =~= ys);
        assert(seq_sum(xs) == 0);
        assert(ys.len() * seq_sum(xs) == 0) by (nonlinear_arith) requires seq_sum(xs) == 0,;
    } else {
        let app = xs + ys;
        assert(app.len() == xs.len() + ys.len());
        assert(app[0] == xs[0]);
        assert(app.skip(1) =~= xs.skip(1) + ys);
        weighted_sum_append(xs.skip(1), ys);
        // weighted_sum(app) = app.len() * app[0] + weighted_sum(app.skip(1))
        //                  = (xs.len() + ys.len()) * xs[0] + ws(xs.skip(1) + ys)
        // IH: ws(xs.skip(1) + ys) = ws(xs.skip(1)) + ys.len() * seq_sum(xs.skip(1)) + ws(ys)
        // So: ws(app) = (xs.len() + ys.len()) * xs[0] + ws(xs.skip(1)) + ys.len() * seq_sum(xs.skip(1)) + ws(ys)
        // Target: ws(xs) + ys.len() * seq_sum(xs) + ws(ys)
        //       = xs.len() * xs[0] + ws(xs.skip(1)) + ys.len() * (xs[0] + seq_sum(xs.skip(1))) + ws(ys)
        //       = xs.len() * xs[0] + ws(xs.skip(1)) + ys.len() * xs[0] + ys.len() * seq_sum(xs.skip(1)) + ws(ys)
        //       = (xs.len() + ys.len()) * xs[0] + ws(xs.skip(1)) + ys.len() * seq_sum(xs.skip(1)) + ws(ys)  ✓
        assert(weighted_sum(xs) == xs.len() * xs[0] + weighted_sum(xs.skip(1)));
        assert(seq_sum(xs) == xs[0] + seq_sum(xs.skip(1)));
        assert((xs.len() + ys.len()) * xs[0] == xs.len() * xs[0] + ys.len() * xs[0])
            by (nonlinear_arith);
        assert(ys.len() * (xs[0] + seq_sum(xs.skip(1)))
                == ys.len() * xs[0] + ys.len() * seq_sum(xs.skip(1))) by (nonlinear_arith);
    }
}

/// Closed form for a 4-element list. (Lean: `weighted_sum_quad`.)
pub proof fn weighted_sum_quad(c0: nat, c1: nat, c2: nat, c3: nat)
    ensures weighted_sum(seq![c0, c1, c2, c3]) == 4 * c0 + 3 * c1 + 2 * c2 + c3,
{
    let xs = seq![c0, c1, c2, c3];
    let s3 = seq![c3];
    let s23 = seq![c2, c3];
    let s123 = seq![c1, c2, c3];
    assert(s3.skip(1) =~= Seq::<nat>::empty());
    assert(s23.skip(1) =~= s3);
    assert(s123.skip(1) =~= s23);
    assert(xs.skip(1) =~= s123);
    assert(weighted_sum(Seq::<nat>::empty()) == 0);
    assert(weighted_sum(s3) == 1 * c3);
    assert(weighted_sum(s23) == 2 * c2 + weighted_sum(s3));
    assert(weighted_sum(s123) == 3 * c1 + weighted_sum(s23));
    assert(weighted_sum(xs) == 4 * c0 + weighted_sum(s123));
}

/// Sum of a 4-element list. Helper.
pub proof fn seq_sum_quad(c0: nat, c1: nat, c2: nat, c3: nat)
    ensures seq_sum(seq![c0, c1, c2, c3]) == c0 + c1 + c2 + c3,
{
    let xs = seq![c0, c1, c2, c3];
    let s3 = seq![c3];
    let s23 = seq![c2, c3];
    let s123 = seq![c1, c2, c3];
    assert(s3.skip(1) =~= Seq::<nat>::empty());
    assert(s23.skip(1) =~= s3);
    assert(s123.skip(1) =~= s23);
    assert(xs.skip(1) =~= s123);
    assert(seq_sum(Seq::<nat>::empty()) == 0);
    assert(seq_sum(s3) == c3);
    assert(seq_sum(s23) == c2 + seq_sum(s3));
    assert(seq_sum(s123) == c1 + seq_sum(s23));
    assert(seq_sum(xs) == c0 + seq_sum(s123));
}

/// Helper: lane of (singleton + rest) at index i = c[i] :: lane(rest, i).
pub proof fn lane_cons(c: Seq<nat>, rest: Seq<Seq<nat>>, i: int)
    requires c.len() == 4, 0 <= i < 4,
    ensures lane(seq![c] + rest, i) =~= seq![c[i]] + lane(rest, i),
{
    let chunks = seq![c] + rest;
    assert(chunks.len() == 1 + rest.len());
    assert(chunks[0] == c);
    assert forall|k: int| 0 <= k < rest.len() implies chunks[k + 1] == rest[k] by {
        assert(chunks[k + 1] == rest[k]);
    }
    // lane is map_values
    assert(lane(chunks, i)[0] == c[i]);
    assert forall|k: int| 1 <= k < chunks.len() implies lane(chunks, i)[k] == lane(rest, i)[k - 1] by {
        assert(lane(chunks, i)[k] == chunks[k][i]);
        assert(chunks[k] == rest[k - 1]);
        assert(lane(rest, i)[k - 1] == rest[k - 1][i]);
    }
    let target = seq![c[i]] + lane(rest, i);
    assert(target.len() == 1 + lane(rest, i).len());
    assert(lane(rest, i).len() == rest.len());
}

// ============================================================================
// The vector→scalar identity (heart of Theorem 2).
//
// For a sequence of 4-byte chunks: the weighted_sum of the flat bytes plus
// 1·sum(lane 1) + 2·sum(lane 2) + 3·sum(lane 3) equals 4 times the sum of
// per-lane weighted_sums. This is what makes the chunked computation
// equivalent (mod MOD) to the byte-at-a-time computation.
// ============================================================================

/// The heart of theorem 2: for a sequence of 4-byte chunks,
///   weighted_sum(chunks.flatten) + 1·av(1) + 2·av(2) + 3·av(3)
///   == 4·(bv(0) + bv(1) + bv(2) + bv(3))
/// where av(i) = sum(lane(chunks, i)) and bv(i) = weighted_sum(lane(chunks, i)).
/// (Lean: `flat_weighted_sum_eq_lanes`.)
pub proof fn flat_weighted_sum_eq_lanes(chunks: Seq<Seq<nat>>)
    requires forall|c: Seq<nat>| chunks.contains(c) ==> c.len() == 4,
    ensures
        weighted_sum(chunks.flatten())
            + 1 * seq_sum(lane(chunks, 1))
            + 2 * seq_sum(lane(chunks, 2))
            + 3 * seq_sum(lane(chunks, 3))
            == 4 * (weighted_sum(lane(chunks, 0))
                    + weighted_sum(lane(chunks, 1))
                    + weighted_sum(lane(chunks, 2))
                    + weighted_sum(lane(chunks, 3))),
    decreases chunks.len(),
{
    if chunks.len() == 0 {
        assert(chunks.flatten() =~= Seq::<nat>::empty());
        assert(lane(chunks, 0) =~= Seq::<nat>::empty());
        assert(lane(chunks, 1) =~= Seq::<nat>::empty());
        assert(lane(chunks, 2) =~= Seq::<nat>::empty());
        assert(lane(chunks, 3) =~= Seq::<nat>::empty());
    } else {
        let c = chunks[0];
        let rest = chunks.skip(1);
        assert(chunks.contains(c));
        assert(c.len() == 4);
        assert(forall|c2: Seq<nat>| rest.contains(c2) ==> chunks.contains(c2));
        // Recursive call on rest
        flat_weighted_sum_eq_lanes(rest);
        // chunks =~= seq![c] + rest
        assert(chunks =~= seq![c] + rest);
        // chunks.flatten() = c + rest.flatten()
        assert(chunks.flatten() =~= c + rest.flatten());
        // lane(chunks, i) = c[i] :: lane(rest, i)
        lane_cons(c, rest, 0);
        lane_cons(c, rest, 1);
        lane_cons(c, rest, 2);
        lane_cons(c, rest, 3);
        // weighted_sum(c + rest.flatten()) = ws(c) + rest.flatten().len() * sum(c) + ws(rest.flatten())
        weighted_sum_append(c, rest.flatten());
        // ws(c) closed form
        assert(c =~= seq![c[0], c[1], c[2], c[3]]);
        weighted_sum_quad(c[0], c[1], c[2], c[3]);
        seq_sum_quad(c[0], c[1], c[2], c[3]);
        // rest.flatten().len() = 4 * rest.len()
        flatten_length_of_all_len4(rest);
        // Now lane(seq![c] + rest, i) = seq![c[i]] + lane(rest, i).
        // weighted_sum of cons: ws(seq![x] + ys) = (ys.len() + 1) * x + ws(ys)
        // Need: ws(lane(chunks, i)) = (rest.len() + 1) * c[i] + ws(lane(rest, i)).
        ws_cons_len4(c[0], rest, 0);
        ws_cons_len4(c[1], rest, 1);
        ws_cons_len4(c[2], rest, 2);
        ws_cons_len4(c[3], rest, 3);
        // Same for seq_sum:
        sum_cons_len4(c[0], rest, 0);
        sum_cons_len4(c[1], rest, 1);
        sum_cons_len4(c[2], rest, 2);
        sum_cons_len4(c[3], rest, 3);
        // Explicit equalities for each lane.
        assert(lane(chunks, 0) =~= seq![c[0]] + lane(rest, 0));
        assert(lane(chunks, 1) =~= seq![c[1]] + lane(rest, 1));
        assert(lane(chunks, 2) =~= seq![c[2]] + lane(rest, 2));
        assert(lane(chunks, 3) =~= seq![c[3]] + lane(rest, 3));
        // From ws_cons_len4/sum_cons_len4 + extensionality:
        let n = rest.len() as int;
        let sum_c = (c[0] + c[1] + c[2] + c[3]) as int;
        let ws_0 = weighted_sum(lane(rest, 0)) as int;
        let ws_1 = weighted_sum(lane(rest, 1)) as int;
        let ws_2 = weighted_sum(lane(rest, 2)) as int;
        let ws_3 = weighted_sum(lane(rest, 3)) as int;
        let su_0 = seq_sum(lane(rest, 0)) as int;
        let su_1 = seq_sum(lane(rest, 1)) as int;
        let su_2 = seq_sum(lane(rest, 2)) as int;
        let su_3 = seq_sum(lane(rest, 3)) as int;
        let ws_rf = weighted_sum(rest.flatten()) as int;
        // After ws_cons_len4 and lane_cons + extensionality:
        assert(weighted_sum(lane(chunks, 0)) == (n + 1) * c[0] + ws_0);
        assert(weighted_sum(lane(chunks, 1)) == (n + 1) * c[1] + ws_1);
        assert(weighted_sum(lane(chunks, 2)) == (n + 1) * c[2] + ws_2);
        assert(weighted_sum(lane(chunks, 3)) == (n + 1) * c[3] + ws_3);
        assert(seq_sum(lane(chunks, 1)) == c[1] + su_1);
        assert(seq_sum(lane(chunks, 2)) == c[2] + su_2);
        assert(seq_sum(lane(chunks, 3)) == c[3] + su_3);
        // weighted_sum(chunks.flatten()) = ws(c) + 4n*sum_c + ws_rf  (via append + quad + len)
        assert(rest.flatten().len() == 4 * n);
        assert(seq_sum(c) == sum_c);
        assert(weighted_sum(c) == 4 * c[0] + 3 * c[1] + 2 * c[2] + c[3]);
        assert(chunks.flatten() =~= c + rest.flatten());
        // weighted_sum_append gives: ws(c + rest.flatten()) = ws(c) + rest.flatten().len() * sum(c) + ws(rest.flatten())
        assert(weighted_sum(chunks.flatten())
                == weighted_sum(c) + (rest.flatten().len() as int) * (seq_sum(c) as int)
                   + weighted_sum(rest.flatten()));
        // Substitute the closed forms:
        assert(weighted_sum(chunks.flatten()) as int
                == 4 * c[0] + 3 * c[1] + 2 * c[2] + c[3] + (4 * n) * sum_c + ws_rf);
        // Multiplication distributes:
        assert((4 * n) * sum_c == 4 * n * sum_c) by (nonlinear_arith);
        // Now expand LHS:
        // LHS = (4c0+3c1+2c2+c3) + 4n*sum_c + ws_rf + 1*(c1+su_1) + 2*(c2+su_2) + 3*(c3+su_3)
        //     = 4c0+3c1+2c2+c3 + 4n*sum_c + ws_rf + c1+2c2+3c3 + su_1+2*su_2+3*su_3
        //     = 4c0+4c1+4c2+4c3 + 4n*sum_c + ws_rf + su_1+2*su_2+3*su_3
        //     = 4*sum_c + 4n*sum_c + (ws_rf + su_1+2*su_2+3*su_3)
        //     = 4*(n+1)*sum_c + IH_LHS
        let ih_lhs = ws_rf + su_1 + 2 * su_2 + 3 * su_3;
        let lhs_target = 4 * c[0] + 3 * c[1] + 2 * c[2] + c[3] + 4 * n * sum_c + ws_rf
                        + c[1] + su_1 + 2 * c[2] + 2 * su_2 + 3 * c[3] + 3 * su_3;
        assert(lhs_target == 4 * sum_c + 4 * n * sum_c + ih_lhs);
        assert(4 * sum_c + 4 * n * sum_c == 4 * (n + 1) * sum_c) by (nonlinear_arith);
        assert(lhs_target == 4 * (n + 1) * sum_c + ih_lhs);
        // Now expand RHS:
        // RHS = 4*((n+1)*c0 + ws_0 + (n+1)*c1 + ws_1 + (n+1)*c2 + ws_2 + (n+1)*c3 + ws_3)
        //     = 4*((n+1)*(c0+c1+c2+c3) + (ws_0+ws_1+ws_2+ws_3))
        //     = 4*(n+1)*sum_c + 4*(ws_0+ws_1+ws_2+ws_3)
        //     = 4*(n+1)*sum_c + IH_RHS
        let ih_rhs = 4 * (ws_0 + ws_1 + ws_2 + ws_3);
        assert((n + 1) * c[0] + (n + 1) * c[1] + (n + 1) * c[2] + (n + 1) * c[3]
                == (n + 1) * sum_c)
        by {
            let p01 = (c[0] + c[1]) as int;
            let p23 = (c[2] + c[3]) as int;
            assert((n + 1) * c[0] + (n + 1) * c[1] == (n + 1) * p01) by (nonlinear_arith)
                requires p01 == (c[0] + c[1]) as int,;
            assert((n + 1) * c[2] + (n + 1) * c[3] == (n + 1) * p23) by (nonlinear_arith)
                requires p23 == (c[2] + c[3]) as int,;
            assert((n + 1) * p01 + (n + 1) * p23 == (n + 1) * (p01 + p23))
                by (nonlinear_arith);
            assert(p01 + p23 == sum_c);
        }
        // IH (already established via recursive call):
        //   ws_rf + 1*su_1 + 2*su_2 + 3*su_3 == 4*(ws_0 + ws_1 + ws_2 + ws_3)
        // i.e., ih_lhs == ih_rhs.
        assert(ih_lhs == ih_rhs);
        // Now tie it together. Walk the LHS step by step.
        let lhs = weighted_sum(chunks.flatten()) as int
                + 1 * seq_sum(lane(chunks, 1)) as int
                + 2 * seq_sum(lane(chunks, 2)) as int
                + 3 * seq_sum(lane(chunks, 3)) as int;
        let rhs = 4 * (weighted_sum(lane(chunks, 0)) as int
                       + weighted_sum(lane(chunks, 1)) as int
                       + weighted_sum(lane(chunks, 2)) as int
                       + weighted_sum(lane(chunks, 3)) as int);
        // Substitute known equalities (Verus should pick these up from the asserts above).
        assert(lhs == (4 * c[0] + 3 * c[1] + 2 * c[2] + c[3] + 4 * n * sum_c + ws_rf)
                       + 1 * (c[1] + su_1)
                       + 2 * (c[2] + su_2)
                       + 3 * (c[3] + su_3));
        // Algebra: collapse to 4*(n+1)*sum_c + ih_lhs.
        assert(lhs == 4 * c[0] + 4 * c[1] + 4 * c[2] + 4 * c[3]
                       + 4 * n * sum_c + ws_rf + su_1 + 2 * su_2 + 3 * su_3);
        assert(4 * c[0] + 4 * c[1] + 4 * c[2] + 4 * c[3] == 4 * sum_c);
        assert(lhs == 4 * sum_c + 4 * n * sum_c + ws_rf + su_1 + 2 * su_2 + 3 * su_3);
        assert(4 * sum_c + 4 * n * sum_c == 4 * (n + 1) * sum_c) by (nonlinear_arith);
        assert(lhs == 4 * (n + 1) * sum_c + ih_lhs);
        // RHS:
        assert(rhs == 4 * ((n + 1) * c[0] + ws_0
                           + (n + 1) * c[1] + ws_1
                           + (n + 1) * c[2] + ws_2
                           + (n + 1) * c[3] + ws_3));
        assert(rhs == 4 * ((n + 1) * sum_c) + 4 * (ws_0 + ws_1 + ws_2 + ws_3))
            by (nonlinear_arith)
            requires
                (n + 1) * c[0] + (n + 1) * c[1] + (n + 1) * c[2] + (n + 1) * c[3]
                    == (n + 1) * sum_c,
                rhs == 4 * ((n + 1) * c[0] + ws_0
                           + (n + 1) * c[1] + ws_1
                           + (n + 1) * c[2] + ws_2
                           + (n + 1) * c[3] + ws_3),
        ;
        assert(4 * ((n + 1) * sum_c) == 4 * (n + 1) * sum_c) by (nonlinear_arith);
        assert(rhs == 4 * (n + 1) * sum_c + ih_rhs);
        // lhs == rhs since ih_lhs == ih_rhs.
        assert(lhs == rhs);
    }
}

/// Closed form for inner_loop_chunks starting from zero vectors.
/// (Lean: `inner_loop_zero_init`.)
pub proof fn inner_loop_zero_init(chunks: Seq<Seq<nat>>, i: int)
    requires
        0 <= i < 4,
        forall|c: Seq<nat>| chunks.contains(c) ==> c.len() == 4,
    ensures
        ({ let av0 = Seq::new(4, |k: int| 0nat);
           let bv0 = Seq::new(4, |k: int| 0nat);
           let (av, bv) = inner_loop_chunks((av0, bv0), chunks);
           av[i] == seq_sum(lane(chunks, i))
           && bv[i] == weighted_sum(lane(chunks, i)) }),
{
    let av0 = Seq::new(4, |k: int| 0nat);
    let bv0 = Seq::new(4, |k: int| 0nat);
    assert(av0.len() == 4);
    assert(bv0.len() == 4);
    assert(av0[i] == 0);
    assert(bv0[i] == 0);
    inner_loop_lane_eq(av0, bv0, chunks, i);
    // Now: (av[i], bv[i]) == trailing_loop((0, 0), lane(chunks, i))
    let init: (nat, nat) = (0nat, 0nat);
    trailing_loop_fst(init, lane(chunks, i));
    trailing_loop_snd(init, lane(chunks, i));
    // trailing_loop(init, lane(chunks, i)).0 == 0 + seq_sum(lane(chunks, i))
    // trailing_loop(init, lane(chunks, i)).1 == 0 + lane(chunks, i).len() * 0 + weighted_sum(lane(chunks, i))
    //                                        == weighted_sum(lane(chunks, i))
    assert(lane(chunks, i).len() * 0 == 0) by (nonlinear_arith);
}

// ============================================================================
// Modular collapse of the combine step.
//
// `combine` in compute adds `4·bv[j] + (MOD − av[j])·j` per lane. Modulo MOD,
// the (MOD − av[j])·j adjustments contribute exactly 6·MOD which vanishes —
// so the net effect on b (mod MOD) is just the weighted-sum w. This is what
// makes the chunked algorithm's b coincide with adler_spec's b mod MOD.
// ============================================================================

/// The combination step's effect on b, modulo MOD, equals (b + w) mod MOD,
/// where w = ws(flatten) is the weighted-sum contribution.
/// (Lean: `adjustment_collapses_mod`.)
pub proof fn adjustment_collapses_mod(
    b: nat, av1: nat, av2: nat, av3: nat, sum_bv: nat, w: nat
)
    requires
        av1 <= adler_mod(),
        av2 <= adler_mod(),
        av3 <= adler_mod(),
        4 * sum_bv == w + 1 * av1 + 2 * av2 + 3 * av3,
    ensures
        (b + (4 * sum_bv
            + ((adler_mod() - av1) as nat
                + ((adler_mod() - av2) * 2) as nat
                + ((adler_mod() - av3) * 3) as nat))) % adler_mod()
            == (b + w) % adler_mod(),
{
    let m = adler_mod() as int;
    // The Nat subtractions are exact since av_i ≤ MOD.
    // (MOD - av_i) + i * av_i = i * MOD for i = 1, 2, 3:
    //   (MOD - av1) + av1 == MOD
    //   (MOD - av2) * 2 + 2 * av2 == 2 * MOD
    //   (MOD - av3) * 3 + 3 * av3 == 3 * MOD
    // Sum: ((MOD - av1) + (MOD - av2)*2 + (MOD - av3)*3) + (av1 + 2*av2 + 3*av3) == 6*MOD
    // Therefore LHS:
    //   b + (4 * sum_bv + S) where S = sum of MOD-substitutions
    //   By h_id: 4 * sum_bv = w + (av1 + 2*av2 + 3*av3)
    //   So 4 * sum_bv + S = w + (av1 + 2*av2 + 3*av3) + S = w + 6*MOD
    //   (b + w + 6*MOD) % MOD == (b + w) % MOD ✓
    let s1 = (adler_mod() - av1) as nat;
    let s2 = ((adler_mod() - av2) * 2) as nat;
    let s3 = ((adler_mod() - av3) * 3) as nat;
    // Since av_i ≤ MOD, the (MOD − av_i) value is a non-negative int, and *k stays
    // non-negative, so the `as nat` cast doesn't clamp. Verify positivity first,
    // then the cast equality.
    assert(s1 as int == (adler_mod() as int) - (av1 as int));
    assert(((adler_mod() as int) - (av2 as int)) * 2 >= 0) by (nonlinear_arith)
        requires av2 <= adler_mod(),;
    assert((s2 as int) == ((adler_mod() as int) - (av2 as int)) * 2);
    assert(((adler_mod() as int) - (av3 as int)) * 3 >= 0) by (nonlinear_arith)
        requires av3 <= adler_mod(),;
    assert((s3 as int) == ((adler_mod() as int) - (av3 as int)) * 3);
    // s1 + av1 == MOD
    assert(s1 + av1 == adler_mod());
    // s2 + 2*av2 == 2*MOD
    assert(s2 + 2 * av2 == 2 * adler_mod()) by (nonlinear_arith)
        requires
            (s2 as int) == ((adler_mod() as int) - (av2 as int)) * 2,
            av2 <= adler_mod(),
    ;
    // s3 + 3*av3 == 3*MOD
    assert(s3 + 3 * av3 == 3 * adler_mod()) by (nonlinear_arith)
        requires
            (s3 as int) == ((adler_mod() as int) - (av3 as int)) * 3,
            av3 <= adler_mod(),
    ;
    // S + (av1 + 2*av2 + 3*av3) = 6*MOD
    assert(s1 + s2 + s3 + (av1 + 2 * av2 + 3 * av3) == 6 * adler_mod()) by (nonlinear_arith)
        requires
            s1 + av1 == adler_mod(),
            s2 + 2 * av2 == 2 * adler_mod(),
            s3 + 3 * av3 == 3 * adler_mod(),
    ;
    // From h_id: 4 * sum_bv = w + (av1 + 2*av2 + 3*av3)
    //         ⇒ 4 * sum_bv - (av1 + 2*av2 + 3*av3) == w  (since RHS as integer; w is nat ⇒ both nonneg)
    // So 4 * sum_bv + (s1 + s2 + s3) = (w + (av1+2*av2+3*av3)) + (s1+s2+s3)
    //                                = w + (s1+s2+s3 + av1+2*av2+3*av3)
    //                                = w + 6*MOD
    assert(4 * sum_bv + (s1 + s2 + s3) == w + 6 * adler_mod());
    // Final: (b + w + 6*MOD) % MOD == (b + w) % MOD.
    let lhs = b + (4 * sum_bv + (s1 + s2 + s3));
    let target = (b + w) % adler_mod();
    assert(lhs == b + w + 6 * adler_mod());
    assert((b + w + 6 * adler_mod()) % adler_mod() == (b + w) % adler_mod())
        by (nonlinear_arith);
}

/// `combine`'s effect on b modulo MOD, assuming the (modular) vector identity.
/// (Lean: `combine_b_correct`.)
pub proof fn combine_b_correct(
    a: nat, b: nat, w: nat, av: Seq<nat>, bv: Seq<nat>
)
    requires
        av.len() == 4, bv.len() == 4,
        forall|i: int| 0 <= i < 4 ==> av[i] < adler_mod(),
        (4 * (bv[0] + bv[1] + bv[2] + bv[3])) % adler_mod()
            == (w + 1 * av[1] + 2 * av[2] + 3 * av[3]) % adler_mod(),
    ensures
        combine(a, b, av, bv).1 % adler_mod() == (b + w) % adler_mod(),
{
    let m = adler_mod();
    let s1: nat = (adler_mod() - av[1]) as nat;
    let s2: nat = ((adler_mod() - av[2]) * 2) as nat;
    let s3: nat = ((adler_mod() - av[3]) * 3) as nat;
    let sum_bv: nat = bv[0] + bv[1] + bv[2] + bv[3];
    let result: nat = combine(a, b, av, bv).1;
    // result = b + 4 * sum_bv + (s1 + s2 + s3)  (unfold combine + algebra)
    assert(result == b + 4 * sum_bv + (s1 + s2 + s3)) by (nonlinear_arith)
        requires
            result == b + (bv[0] * 4)
                       + (bv[1] * 4 + s1)
                       + (bv[2] * 4 + s2)
                       + (bv[3] * 4 + s3),
            sum_bv == bv[0] + bv[1] + bv[2] + bv[3],
    ;
    // Algebra: s1 + 2*av[2] etc. Since av[i] < MOD ≤ m, the as-nat casts are identity.
    assert(((m as int) - (av[2] as int)) * 2 >= 0) by (nonlinear_arith)
        requires av[2] < m,;
    assert((s2 as int) == ((m as int) - (av[2] as int)) * 2);
    assert(((m as int) - (av[3] as int)) * 3 >= 0) by (nonlinear_arith)
        requires av[3] < m,;
    assert((s3 as int) == ((m as int) - (av[3] as int)) * 3);
    assert(s1 + av[1] == m);
    assert(s2 + 2 * av[2] == 2 * m) by (nonlinear_arith)
        requires (s2 as int) == ((m as int) - (av[2] as int)) * 2, av[2] < m,;
    assert(s3 + 3 * av[3] == 3 * m) by (nonlinear_arith)
        requires (s3 as int) == ((m as int) - (av[3] as int)) * 3, av[3] < m,;
    let extra: nat = av[1] + 2 * av[2] + 3 * av[3];
    assert(s1 + s2 + s3 + extra == 6 * m) by (nonlinear_arith)
        requires
            s1 + av[1] == m,
            s2 + 2 * av[2] == 2 * m,
            s3 + 3 * av[3] == 3 * m,
            extra == av[1] + 2 * av[2] + 3 * av[3],
    ;
    // result + extra = b + 4*sum_bv + (s1+s2+s3) + extra = b + 4*sum_bv + 6*m
    assert(result + extra == b + 4 * sum_bv + 6 * m);
    // h_id_mod with `1 * av[1] == av[1]`:
    assert(1 * av[1] == av[1]);
    assert((4 * sum_bv) % m == (w + extra) % m);
    // The mod cancellation step. Both sides equal each other in int.
    // result + extra = b + 4*sum_bv + 6*m  (mod m, = b + 4*sum_bv)
    // We want: result % m == (b + w) % m.
    // Equivalently:  result ≡ b + w (mod m)
    //             ⇔ result + extra ≡ b + w + extra (mod m)        [add same to both sides]
    //             ⇔ b + 4*sum_bv + 6*m ≡ b + w + extra (mod m)
    //             ⇔ 4*sum_bv ≡ w + extra (mod m)                  [6m drops, b cancels]
    // The last line is exactly h_id_mod.
    //
    // Verus' modular reasoning: use vstd's div_mod lemmas.
    use vstd::arithmetic::div_mod::*;
    // Step 1: result % m == (b + 4*sum_bv) % m  (since result = (b+4*sum_bv) + (s1+s2+s3), and (s1+s2+s3)+extra = 6m).
    // We can compute result mod m by repeatedly using add_mod_noop.
    //
    // Actually let's go direct: result ≡ b + 4*sum_bv - extra (mod m). But there's no Nat subtraction.
    // Using int arithmetic:
    let r_i: int = result as int;
    let bv_i: int = b as int + 4 * (sum_bv as int);
    let bw_i: int = b as int + w as int;
    let e_i: int = extra as int;
    assert(r_i + e_i == bv_i + 6 * m);
    // (r_i + e_i) % m == bv_i % m
    assert((r_i + e_i) % (m as int) == bv_i % (m as int)) by (nonlinear_arith)
        requires r_i + e_i == bv_i + 6 * m, m > 0,;
    // bv_i % m == (b + w + extra) % m via h_id_mod
    // bv_i = b + 4*sum_bv. We want bv_i % m == (b + w + extra) % m.
    // Equivalent: 4*sum_bv % m == (w + extra) % m  (cancel b mod m on both sides).
    // h_id_mod is exactly this (when extra is unpacked).
    assert(bv_i % (m as int) == ((b + w + extra) as int) % (m as int)) by {
        // (b + 4*sum_bv) % m and (b + w + extra) % m differ only in 4*sum_bv vs w+extra,
        // and 4*sum_bv ≡ w + extra (mod m).
        let s = 4 * (sum_bv as int);
        let t = (w + extra) as int;
        assert(s % (m as int) == t % (m as int));
        lemma_add_mod_noop(b as int, s, m as int);
        lemma_add_mod_noop(b as int, t, m as int);
    }
    // Putting it together:
    assert((r_i + e_i) % (m as int) == ((b + w + extra) as int) % (m as int));
    // Now divide off the +e on both sides.
    // (r_i + e_i) % m == (((r_i % m) + (e_i % m)) % m
    // (b+w+e) % m == (((b+w) % m) + (e % m)) % m
    // So ((r_i % m) + (e_i % m)) % m == (((b+w) % m) + (e_i % m)) % m
    // ⇒ r_i % m == (b+w) % m  (cancel via lemma_add_mod_noop)
    // Use lemma_mod_add_eq from vstd.
    assert(r_i % (m as int) == ((b + w) as int) % (m as int)) by {
        // Cancel via modular addition: if (x + e) ≡ (y + e) (mod m), then x ≡ y (mod m).
        let xm = r_i % (m as int);
        let ym = ((b + w) as int) % (m as int);
        let em = e_i % (m as int);
        // Use lemma_add_mod_noop to break (a + e) % m into ((a%m) + (e%m)) % m.
        lemma_add_mod_noop(r_i, e_i, m as int);
        lemma_add_mod_noop((b + w) as int, e_i, m as int);
        assert((xm + em) % (m as int) == (ym + em) % (m as int));
        // x ≡ y (mod m) cancellation via case split.
        lemma_mod_bound(e_i, m as int);
        lemma_mod_bound(r_i, m as int);
        lemma_mod_bound((b + w) as int, m as int);
        cancel_add_mod_int(xm, ym, em, m as int);
    }
    assert(result as int == r_i);
    assert(((b + w) as int) % (m as int) == ((b + w) % m) as int);
    assert((result as int) % (m as int) == (result % m) as int);
}

/// (x + e) ≡ (y + e) (mod m), x,y,e ∈ [0, m) ⇒ x == y.
proof fn cancel_add_mod_int(x: int, y: int, e: int, m: int)
    requires
        m > 0,
        0 <= x < m, 0 <= y < m, 0 <= e < m,
        (x + e) % m == (y + e) % m,
    ensures x == y,
{
    // x + e < 2m and y + e < 2m, both ≥ 0.
    if x + e < m {
        assert((x + e) % m == x + e) by (nonlinear_arith) requires 0 <= x + e < m,;
        if y + e < m {
            assert((y + e) % m == y + e) by (nonlinear_arith) requires 0 <= y + e < m,;
        } else {
            assert((y + e) % m == y + e - m) by (nonlinear_arith)
                requires m <= y + e < 2 * m,;
            // x + e = y + e - m ⇒ x = y - m. But y < m and x ≥ 0, so x = y - m would need y ≥ m. Contradiction.
            assert(false);
        }
    } else {
        assert((x + e) % m == x + e - m) by (nonlinear_arith)
            requires m <= x + e < 2 * m,;
        if y + e < m {
            assert((y + e) % m == y + e) by (nonlinear_arith) requires 0 <= y + e < m,;
            assert(false);
        } else {
            assert((y + e) % m == y + e - m) by (nonlinear_arith)
                requires m <= y + e < 2 * m,;
        }
    }
}

/// Total byte-sum equals sum of lane sums, for chunks of length-4 elements.
/// (Lean: `flat_sum_eq_lane_sums`.)
pub proof fn flat_sum_eq_lane_sums(chunks: Seq<Seq<nat>>)
    requires forall|c: Seq<nat>| chunks.contains(c) ==> c.len() == 4,
    ensures
        seq_sum(chunks.flatten())
            == seq_sum(lane(chunks, 0))
                + seq_sum(lane(chunks, 1))
                + seq_sum(lane(chunks, 2))
                + seq_sum(lane(chunks, 3)),
    decreases chunks.len(),
{
    if chunks.len() == 0 {
        assert(chunks.flatten() =~= Seq::<nat>::empty());
        assert(lane(chunks, 0) =~= Seq::<nat>::empty());
        assert(lane(chunks, 1) =~= Seq::<nat>::empty());
        assert(lane(chunks, 2) =~= Seq::<nat>::empty());
        assert(lane(chunks, 3) =~= Seq::<nat>::empty());
    } else {
        let c = chunks[0];
        let rest = chunks.skip(1);
        assert(chunks.contains(c));
        assert(c.len() == 4);
        assert(forall|c2: Seq<nat>| rest.contains(c2) ==> chunks.contains(c2));
        flat_sum_eq_lane_sums(rest);
        assert(chunks =~= seq![c] + rest);
        assert(chunks.flatten() =~= c + rest.flatten());
        lane_cons(c, rest, 0);
        lane_cons(c, rest, 1);
        lane_cons(c, rest, 2);
        lane_cons(c, rest, 3);
        // seq_sum of c == c[0] + c[1] + c[2] + c[3]
        assert(c =~= seq![c[0], c[1], c[2], c[3]]);
        seq_sum_quad(c[0], c[1], c[2], c[3]);
        assert(seq_sum(c) == c[0] + c[1] + c[2] + c[3]);
        // seq_sum_append: seq_sum(c + rest.flatten()) == seq_sum(c) + seq_sum(rest.flatten())
        seq_sum_append(c, rest.flatten());
        // sum of cons:
        sum_cons_len4(c[0], rest, 0);
        sum_cons_len4(c[1], rest, 1);
        sum_cons_len4(c[2], rest, 2);
        sum_cons_len4(c[3], rest, 3);
    }
}

/// seq_sum distributes over concat.
pub proof fn seq_sum_append(xs: Seq<nat>, ys: Seq<nat>)
    ensures seq_sum(xs + ys) == seq_sum(xs) + seq_sum(ys),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs + ys =~= ys);
    } else {
        let app = xs + ys;
        assert(app[0] == xs[0]);
        assert(app.skip(1) =~= xs.skip(1) + ys);
        seq_sum_append(xs.skip(1), ys);
    }
}

/// Inner-loop + combine, starting from zero state. Captures the "no outer
/// chunks" case where we process `chunks` through the inner loop, then run
/// the combination block. Result matches trailing_loop on the flattened bytes
/// mod MOD. (Lean: `inner_combine_from_zero`.)
pub proof fn inner_combine_from_zero(
    a: nat, b: nat, chunks: Seq<Seq<nat>>
)
    requires forall|c: Seq<nat>| chunks.contains(c) ==> c.len() == 4,
    ensures
        ({
            let av0 = Seq::new(4, |k: int| 0nat);
            let bv0 = Seq::new(4, |k: int| 0nat);
            let (av, bv) = inner_loop_chunks((av0, bv0), chunks);
            let av_m = vec_mod(av);
            let bv_m = vec_mod(bv);
            let n: nat = (chunks.len() * 4) as nat;
            let b_pre: nat = (b + n * a) % adler_mod();
            let (a_post, b_post) = combine(a, b_pre, av_m, bv_m);
            a_post % adler_mod() == trailing_loop((a, b), chunks.flatten()).0 % adler_mod()
            && b_post % adler_mod() == trailing_loop((a, b), chunks.flatten()).1 % adler_mod()
        }),
{
    let av0 = Seq::new(4, |k: int| 0nat);
    let bv0 = Seq::new(4, |k: int| 0nat);
    assert(av0.len() == 4);
    assert(bv0.len() == 4);
    inner_loop_chunks_len4((av0, bv0), chunks);
    let (av, bv) = inner_loop_chunks((av0, bv0), chunks);
    assert(av.len() == 4);
    assert(bv.len() == 4);
    let av_m = vec_mod(av);
    let bv_m = vec_mod(bv);
    let n: nat = (chunks.len() * 4) as nat;
    let b_pre: nat = (b + n * a) % adler_mod();
    let (a_post, b_post) = combine(a, b_pre, av_m, bv_m);
    let flat = chunks.flatten();
    let m = adler_mod();
    // Foundation facts.
    flatten_length_of_all_len4(chunks);
    assert(flat.len() == 4 * chunks.len());
    assert(n == 4 * chunks.len()) by (nonlinear_arith) requires n == chunks.len() * 4,;
    // Lane closed forms (zero init):
    inner_loop_zero_init(chunks, 0);
    inner_loop_zero_init(chunks, 1);
    inner_loop_zero_init(chunks, 2);
    inner_loop_zero_init(chunks, 3);
    // av[i] == seq_sum(lane(chunks, i)); bv[i] == weighted_sum(lane(chunks, i))
    let av_0 = av[0]; let av_1 = av[1]; let av_2 = av[2]; let av_3 = av[3];
    let bv_0 = bv[0]; let bv_1 = bv[1]; let bv_2 = bv[2]; let bv_3 = bv[3];
    let la_0 = seq_sum(lane(chunks, 0));
    let la_1 = seq_sum(lane(chunks, 1));
    let la_2 = seq_sum(lane(chunks, 2));
    let la_3 = seq_sum(lane(chunks, 3));
    let lw_0 = weighted_sum(lane(chunks, 0));
    let lw_1 = weighted_sum(lane(chunks, 1));
    let lw_2 = weighted_sum(lane(chunks, 2));
    let lw_3 = weighted_sum(lane(chunks, 3));
    assert(av_0 == la_0 && av_1 == la_1 && av_2 == la_2 && av_3 == la_3);
    assert(bv_0 == lw_0 && bv_1 == lw_1 && bv_2 == lw_2 && bv_3 == lw_3);
    // vec_mod definitions: av_m[i] == av[i] % MOD
    assert(av_m[0] == av_0 % m);
    assert(av_m[1] == av_1 % m);
    assert(av_m[2] == av_2 % m);
    assert(av_m[3] == av_3 % m);
    assert(bv_m[0] == bv_0 % m);
    assert(bv_m[1] == bv_1 % m);
    assert(bv_m[2] == bv_2 % m);
    assert(bv_m[3] == bv_3 % m);
    // av_m[i] < MOD (required by combine_b_correct)
    lemma_mod_bound(av_0 as int, m as int);
    lemma_mod_bound(av_1 as int, m as int);
    lemma_mod_bound(av_2 as int, m as int);
    lemma_mod_bound(av_3 as int, m as int);
    lemma_mod_bound(bv_0 as int, m as int);
    lemma_mod_bound(bv_1 as int, m as int);
    lemma_mod_bound(bv_2 as int, m as int);
    lemma_mod_bound(bv_3 as int, m as int);
    assert(forall|i: int| 0 <= i < 4 ==> av_m[i] < m);
    // ----- a-part -----
    // a_post = a + sum_i av_m[i]
    // imp_loop_fst: trailing_loop((a,b), flat).0 = a + seq_sum(flat)
    // We want: a_post % MOD == (a + seq_sum(flat)) % MOD
    // i.e., sum_i av_m[i] ≡ seq_sum(flat) (mod MOD)
    // Now seq_sum(flat) = seq_sum(lane 0) + ... + seq_sum(lane 3) = la_0+la_1+la_2+la_3
    // and av_m[i] ≡ av[i] = la_i (mod MOD). Done.
    trailing_loop_fst((a, b), flat);
    let r_a = trailing_loop((a, b), flat).0 as int;
    assert(r_a == (a + seq_sum(flat)) as int);
    flat_sum_eq_lane_sums(chunks);
    // seq_sum(flat) == la_0 + la_1 + la_2 + la_3
    assert(seq_sum(flat) == la_0 + la_1 + la_2 + la_3);
    // a_post % m == (a + la_0 + la_1 + la_2 + la_3) % m
    sum_mod_chain(a, av_0, av_1, av_2, av_3, m);
    // Now establishes (a + av_m[0]+...+av_m[3]) % m == (a + av_0+...+av_3) % m
    assert(a_post == a + av_m[0] + av_m[1] + av_m[2] + av_m[3]);
    assert(a_post % m == (a + av_0 + av_1 + av_2 + av_3) % m);
    assert((a + av_0 + av_1 + av_2 + av_3) % m
            == (a + la_0 + la_1 + la_2 + la_3) % m);  // because av_i == la_i
    assert(r_a % (m as int) == ((a + la_0 + la_1 + la_2 + la_3) as int) % (m as int))
        by (nonlinear_arith) requires r_a == (a + seq_sum(flat)) as int,
                                       seq_sum(flat) == la_0 + la_1 + la_2 + la_3,;
    assert(a_post % m == trailing_loop((a, b), flat).0 % m);
    // ----- b-part -----
    // imp_loop_snd: trailing_loop((a,b), flat).1 = b + flat.len() * a + weighted_sum(flat)
    trailing_loop_snd((a, b), flat);
    let r_b = trailing_loop((a, b), flat).1;
    assert(r_b == b + flat.len() * a + weighted_sum(flat));
    // flat.len() == n
    assert(flat.len() as int == n as int);
    // weighted_sum(flat) bound via the heart lemma:
    flat_weighted_sum_eq_lanes(chunks);
    // ws(flat) + 1*la_1 + 2*la_2 + 3*la_3 == 4 * (lw_0+lw_1+lw_2+lw_3)
    // i.e., ws(flat) == 4 * (lw_0+lw_1+lw_2+lw_3) - (la_1 + 2*la_2 + 3*la_3)  [as int]
    // We want b_post % m == (b + n*a + ws(flat)) % m.
    // combine_b_correct with w = ws(flat):
    //   needs (4 * (bv_m[0]+...+bv_m[3])) % m == (w + 1*av_m[1] + 2*av_m[2] + 3*av_m[3]) % m
    //   Plug bv_m[i] == bv_i % m, av_m[i] == av_i % m:
    //     LHS = (4 * (bv_0%m + bv_1%m + bv_2%m + bv_3%m)) % m
    //         ≡ (4 * (bv_0+bv_1+bv_2+bv_3)) % m  (modular)
    //         ≡ (4 * (lw_0+lw_1+lw_2+lw_3)) % m   (bv_i == lw_i)
    //     RHS = (ws(flat) + 1*(av_1%m) + 2*(av_2%m) + 3*(av_3%m)) % m
    //         ≡ (ws(flat) + 1*av_1 + 2*av_2 + 3*av_3) % m  (modular)
    //         ≡ (ws(flat) + 1*la_1 + 2*la_2 + 3*la_3) % m   (av_i == la_i)
    //     Equal by the heart lemma (with mod applied).
    let w = weighted_sum(flat);
    // Heart lemma — gives w + la_1 + 2*la_2 + 3*la_3 == 4 * (lw_0 + lw_1 + lw_2 + lw_3).
    assert(w + 1 * la_1 + 2 * la_2 + 3 * la_3 == 4 * (lw_0 + lw_1 + lw_2 + lw_3));
    // Build h_id_mod precondition for combine_b_correct.
    h_id_mod_helper(av_m, bv_m, av, bv, lw_0, lw_1, lw_2, lw_3, la_1, la_2, la_3, w);
    combine_b_correct(a, b_pre, w, av_m, bv_m);
    // b_post % m == (b_pre + w) % m == ((b + n*a) % m + w) % m == (b + n*a + w) % m
    assert(b_pre == (b + n * a) % m);
    lemma_add_mod_noop(b_pre as int, w as int, m as int);
    // ((b + n*a) % m + w) % m == ((b + n*a) + w) % m
    lemma_mod_add_eq_helper(b + n * a, w, m);
    // (b + n*a + w) % m == (b + n*a + ws(flat)) % m
    // r_b = b + flat.len() * a + ws(flat) = b + n*a + w (since flat.len() == n)
    assert(flat.len() == n);
    assert(r_b == b + n * a + w);
    // Conclude
    assert(b_post % m == r_b % m);
}

/// Flat inner_loop preserves length-4 vectors.
pub proof fn inner_loop_len4(init: (Seq<nat>, Seq<nat>), chunk: Seq<nat>)
    requires init.0.len() == 4, init.1.len() == 4,
    ensures inner_loop(init, chunk).0.len() == 4, inner_loop(init, chunk).1.len() == 4,
    decreases chunk.len(),
{
    if chunk.len() < 4 {
    } else {
        let step = inner_step(init, chunk.take(4));
        assert(step.0.len() == 4);
        assert(step.1.len() == 4);
        inner_loop_len4(step, chunk.skip(4));
    }
}

/// Flat `inner_loop` distributes over concat (when xs.len() % 4 == 0).
pub proof fn inner_loop_append(
    init: (Seq<nat>, Seq<nat>), xs: Seq<nat>, ys: Seq<nat>
)
    requires xs.len() % 4 == 0,
    ensures
        inner_loop(init, xs + ys) == inner_loop(inner_loop(init, xs), ys),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs + ys =~= ys);
    } else {
        assert(xs.len() >= 4) by (nonlinear_arith)
            requires xs.len() > 0, xs.len() % 4 == 0,;
        let app = xs + ys;
        assert(app.len() == xs.len() + ys.len());
        // app.take(4) == xs.take(4)
        assert(app.take(4) =~= xs.take(4));
        // app.skip(4) == xs.skip(4) + ys
        assert(app.skip(4) =~= xs.skip(4) + ys);
        // (xs.skip(4)).len() == xs.len() - 4, which is divisible by 4.
        assert(xs.skip(4).len() % 4 == 0) by (nonlinear_arith)
            requires xs.len() >= 4, xs.len() % 4 == 0,;
        inner_loop_append(inner_step(init, xs.take(4)), xs.skip(4), ys);
    }
}

/// Flat `inner_loop` is mod-MOD invariant under componentwise mod-equivalent
/// start states (when xs.len() % 4 == 0).
pub proof fn inner_loop_mod_eq(
    av: Seq<nat>, av_p: Seq<nat>, bv: Seq<nat>, bv_p: Seq<nat>,
    xs: Seq<nat>,
)
    requires
        av.len() == 4, av_p.len() == 4, bv.len() == 4, bv_p.len() == 4,
        forall|i: int| 0 <= i < 4 ==> av[i] % adler_mod() == av_p[i] % adler_mod(),
        forall|i: int| 0 <= i < 4 ==> bv[i] % adler_mod() == bv_p[i] % adler_mod(),
        xs.len() % 4 == 0,
    ensures
        ({
            let (a1, b1) = inner_loop((av, bv), xs);
            let (a2, b2) = inner_loop((av_p, bv_p), xs);
            (forall|i: int| 0 <= i < 4 ==> a1[i] % adler_mod() == a2[i] % adler_mod())
            && (forall|i: int| 0 <= i < 4 ==> b1[i] % adler_mod() == b2[i] % adler_mod())
        }),
    decreases xs.len(),
{
    let m = adler_mod();
    if xs.len() < 4 {
    } else {
        let c = xs.take(4);
        let (av_new, bv_new) = inner_step((av, bv), c);
        let (av_p_new, bv_p_new) = inner_step((av_p, bv_p), c);
        assert forall|i: int| 0 <= i < 4 implies
            av_new[i] % m == av_p_new[i] % m by {
            assert(av_new[i] == av[i] + c[i]);
            assert(av_p_new[i] == av_p[i] + c[i]);
            swap_one_term(c[i] as int, av[i] as int, m as int);
            swap_one_term(c[i] as int, av_p[i] as int, m as int);
        }
        assert forall|i: int| 0 <= i < 4 implies
            bv_new[i] % m == bv_p_new[i] % m by {
            assert(bv_new[i] == bv[i] + av_new[i]);
            assert(bv_p_new[i] == bv_p[i] + av_p_new[i]);
            lemma_add_mod_noop(bv[i] as int, av_new[i] as int, m as int);
            lemma_add_mod_noop(bv_p[i] as int, av_p_new[i] as int, m as int);
        }
        assert(xs.skip(4).len() % 4 == 0) by (nonlinear_arith)
            requires xs.len() >= 4, xs.len() % 4 == 0,;
        inner_loop_mod_eq(av_new, av_p_new, bv_new, bv_p_new, xs.skip(4));
        // Connect: inner_loop((av, bv), xs) == inner_loop((av_new, bv_new), xs.skip(4))
        assert(inner_loop((av, bv), xs) == inner_loop((av_new, bv_new), xs.skip(4)));
        assert(inner_loop((av_p, bv_p), xs) == inner_loop((av_p_new, bv_p_new), xs.skip(4)));
    }
}

// ============================================================================
// Closed-spec wrappers for `algo::compute`'s loop invariants.
//
// `outer_loop`, `inner_loop`, and `trailing_loop` are recursive `open spec`
// functions, so SMT will eagerly try to unfold them inside loop invariants.
// That blows past Verus' rlimit fast (each invariant check would need to
// unfold the full computation up to the current iteration). The wrappers
// below are `closed` — SMT treats them opaquely — and each has explicit
// zero/step/full unfold lemmas. `compute`'s loop invariants use these
// wrappers, and per-iteration proof blocks call the step lemma to advance
// the spec state.
// ============================================================================

/// Closed spec wrapper for `trailing_loop` applied to a prefix.
pub closed spec fn trailing_state_at(
    a4: nat, b4: nat, remainder: Seq<nat>, k: int
) -> (nat, nat) {
    trailing_loop((a4, b4), remainder.take(k))
}

pub proof fn trailing_state_at_zero(a4: nat, b4: nat, remainder: Seq<nat>)
    ensures trailing_state_at(a4, b4, remainder, 0) == (a4, b4),
{
    reveal(trailing_state_at);
    assert(remainder.take(0int) =~= Seq::<nat>::empty());
}

pub proof fn trailing_state_at_step(
    a4: nat, b4: nat, remainder: Seq<nat>, k: int
)
    requires 0 <= k < remainder.len(),
    ensures
        trailing_state_at(a4, b4, remainder, k + 1)
            == trailing_step(trailing_state_at(a4, b4, remainder, k), remainder[k]),
    decreases k,
{
    reveal(trailing_state_at);
    let xs_k = remainder.take(k);
    let xs_k1 = remainder.take(k + 1);
    let s1 = seq![remainder[k]];
    assert(xs_k1 =~= xs_k + s1);
    trailing_loop_append((a4, b4), xs_k, s1);
    let mid = trailing_loop((a4, b4), xs_k);
    // trailing_loop(mid, s1):
    //   s1.len() == 1, so recursion branch:
    //   = trailing_loop(trailing_step(mid, s1[0]), s1.skip(1))
    //   = trailing_loop(trailing_step(mid, remainder[k]), empty)
    //   = trailing_step(mid, remainder[k])
    assert(s1[0] == remainder[k]);
    assert(s1.skip(1) =~= Seq::<nat>::empty());
    assert(trailing_loop(mid, s1)
            == trailing_loop(trailing_step(mid, remainder[k]), Seq::<nat>::empty()));
    assert(trailing_loop(trailing_step(mid, remainder[k]), Seq::<nat>::empty())
            == trailing_step(mid, remainder[k]));
}

/// trailing_state_at full unfold.
pub proof fn trailing_state_at_full(a4: nat, b4: nat, remainder: Seq<nat>)
    ensures trailing_state_at(a4, b4, remainder, remainder.len() as int)
            == trailing_loop((a4, b4), remainder),
{
    reveal(trailing_state_at);
    assert(remainder.take(remainder.len() as int) =~= remainder);
}

/// Closed spec wrapper for `inner_loop` applied to a prefix of a chunk.
/// The argument k says "process the first k 4-byte sub-chunks".
pub closed spec fn inner_state_at(
    av_in: Seq<nat>, bv_in: Seq<nat>, chunk: Seq<nat>, k: nat
) -> (Seq<nat>, Seq<nat>) {
    inner_loop((av_in, bv_in), chunk.take((k * 4) as int))
}

pub proof fn inner_state_at_zero(
    av_in: Seq<nat>, bv_in: Seq<nat>, chunk: Seq<nat>
)
    ensures inner_state_at(av_in, bv_in, chunk, 0nat) == (av_in, bv_in),
{
    reveal(inner_state_at);
    assert(chunk.take(0int) =~= Seq::<nat>::empty());
    assert(0nat * 4 == 0);
}

/// inner_state_at full unfold: at k = chunk.len() / 4, equals inner_loop on full chunk.
pub proof fn inner_state_at_full(
    av_in: Seq<nat>, bv_in: Seq<nat>, chunk: Seq<nat>, k: nat
)
    requires k * 4 == chunk.len(),
    ensures
        inner_state_at(av_in, bv_in, chunk, k)
            == inner_loop((av_in, bv_in), chunk),
{
    reveal(inner_state_at);
    assert(chunk.take((k * 4) as int) =~= chunk);
}

/// Step: inner_state_at(k+1) == inner_step(inner_state_at(k), chunk[k*4..(k+1)*4]).
pub proof fn inner_state_at_step(
    av_in: Seq<nat>, bv_in: Seq<nat>, chunk: Seq<nat>, k: nat
)
    requires
        av_in.len() == 4, bv_in.len() == 4,
        (k + 1) * 4 <= chunk.len(),
    ensures
        inner_state_at(av_in, bv_in, chunk, (k + 1) as nat)
            == inner_step(inner_state_at(av_in, bv_in, chunk, k),
                          chunk.subrange(k as int * 4, (k as int + 1) * 4)),
{
    reveal(inner_state_at);
    // inner_loop on chunk.take((k+1)*4) = inner_loop(inner_loop on chunk.take(k*4), chunk.subrange(k*4, (k+1)*4))
    let prefix = chunk.take((k * 4) as int);
    let nextfour = chunk.subrange(k as int * 4, (k as int + 1) * 4);
    assert(k * 4 <= chunk.len()) by (nonlinear_arith)
        requires (k + 1) * 4 <= chunk.len(),;
    assert(prefix.len() == k * 4);
    assert(prefix.len() % 4 == 0) by (nonlinear_arith) requires prefix.len() == k * 4,;
    assert(k as int * 4 <= (k as int + 1) * 4) by (nonlinear_arith);
    assert((k as int + 1) * 4 <= chunk.len()) by (nonlinear_arith)
        requires (k + 1) * 4 <= chunk.len(),;
    assert(nextfour.len() == (k as int + 1) * 4 - k as int * 4);
    assert(nextfour.len() == 4) by (nonlinear_arith)
        requires nextfour.len() == (k as int + 1) * 4 - k as int * 4,;
    // chunk.take((k+1)*4) == prefix + nextfour
    assert(((k + 1) * 4) as int == k as int * 4 + 4) by (nonlinear_arith);
    assert(chunk.take(((k + 1) * 4) as int) =~= prefix + nextfour);
    // Apply inner_loop_append:
    inner_loop_append((av_in, bv_in), prefix, nextfour);
    // inner_loop(inner_loop((av_in, bv_in), prefix), nextfour)
    //   = inner_loop(inner_state_at(av_in, bv_in, chunk, k), nextfour)
    // inner_loop on a 4-byte chunk = inner_step.
    let mid_state = inner_loop((av_in, bv_in), prefix);
    inner_loop_len4((av_in, bv_in), prefix);
    assert(mid_state.0.len() == 4);
    assert(mid_state.1.len() == 4);
    // inner_loop(mid_state, nextfour) = inner_step(mid_state, nextfour.take(4))
    //   since nextfour.len() == 4: it takes 4, processes them, then iterates on nextfour.skip(4) which is empty.
    assert(nextfour.take(4) =~= nextfour);
    assert(nextfour.skip(4) =~= Seq::<nat>::empty());
    // unfolding inner_loop: nextfour.len() >= 4 so takes recursion branch
    //   inner_loop(mid_state, nextfour)
    //     = inner_loop(inner_step(mid_state, nextfour.take(4)), nextfour.skip(4))
    //     = inner_loop(inner_step(mid_state, nextfour), empty)
    //     = inner_step(mid_state, nextfour)
    let post_step = inner_step(mid_state, nextfour.take(4));
    assert(nextfour.take(4) == nextfour);
    assert(post_step == inner_step(mid_state, nextfour));
    assert(inner_loop(mid_state, nextfour) == inner_loop(post_step, nextfour.skip(4)));
    assert(inner_loop(post_step, Seq::<nat>::empty()) == post_step);
    assert(nextfour.skip(4) == Seq::<nat>::empty());
    assert(inner_loop(post_step, nextfour.skip(4)) == post_step);
    assert(inner_loop(mid_state, nextfour) == post_step);
    assert(inner_loop(mid_state, nextfour) == inner_step(mid_state, nextfour));
}

/// Closed spec wrapper for `outer_loop` applied to a prefix. Closed so SMT
/// doesn't pay for unfolding outer_loop when used in loop invariants.
/// Use `outer_state_at_zero` and `outer_state_at_step` to reason about it.
pub closed spec fn outer_state_at(
    a: nat, b0: nat, av0: Seq<nat>, bv0: Seq<nat>,
    outer_chunks: Seq<Seq<nat>>, k: int
) -> (nat, Seq<nat>, Seq<nat>) {
    outer_loop(a, (b0, av0, bv0), outer_chunks.take(k))
}

pub proof fn outer_state_at_zero(
    a: nat, b0: nat, av0: Seq<nat>, bv0: Seq<nat>,
    outer_chunks: Seq<Seq<nat>>
)
    ensures outer_state_at(a, b0, av0, bv0, outer_chunks, 0) == (b0, av0, bv0),
{
    reveal(outer_state_at);
    assert(outer_chunks.take(0) =~= Seq::<Seq<nat>>::empty());
}

/// outer_state_at full unfold: at k = outer_chunks.len(), equals outer_loop on full chunks.
pub proof fn outer_state_at_full(
    a: nat, b0: nat, av0: Seq<nat>, bv0: Seq<nat>,
    outer_chunks: Seq<Seq<nat>>
)
    ensures outer_state_at(a, b0, av0, bv0, outer_chunks, outer_chunks.len() as int)
            == outer_loop(a, (b0, av0, bv0), outer_chunks),
{
    reveal(outer_state_at);
    assert(outer_chunks.take(outer_chunks.len() as int) =~= outer_chunks);
}

/// Step: outer_state_at(k+1) == outer_step(a, outer_state_at(k), outer_chunks[k]).
pub proof fn outer_state_at_step(
    a: nat, b0: nat, av0: Seq<nat>, bv0: Seq<nat>,
    outer_chunks: Seq<Seq<nat>>, k: int
)
    requires 0 <= k < outer_chunks.len(),
    ensures
        outer_state_at(a, b0, av0, bv0, outer_chunks, k + 1)
            == outer_step(a, outer_state_at(a, b0, av0, bv0, outer_chunks, k),
                          outer_chunks[k]),
    decreases k,
{
    reveal(outer_state_at);
    if k == 0 {
        assert(outer_chunks.take(0) =~= Seq::<Seq<nat>>::empty());
        assert(outer_chunks.take(1) =~= seq![outer_chunks[0]]);
        // outer_loop on [c0] = outer_loop(outer_step(init, c0), empty) = outer_step(init, c0)
        let init = (b0, av0, bv0);
        assert(outer_loop(a, init, seq![outer_chunks[0]])
                == outer_loop(a, outer_step(a, init, outer_chunks[0]),
                              seq![outer_chunks[0]].skip(1)));
        assert(seq![outer_chunks[0]].skip(1) =~= Seq::<Seq<nat>>::empty());
    } else {
        // Inductive: take(k+1) and take(k) both peel off the first chunk.
        // outer_loop(a, init, take(k+1))
        //   = outer_loop(a, outer_step(a, init, take(k+1)[0]), take(k+1).skip(1))
        //   = outer_loop(a, outer_step(a, init, outer_chunks[0]), outer_chunks.skip(1).take(k))
        // Similarly outer_loop(a, init, take(k))
        //   = outer_loop(a, outer_step(a, init, outer_chunks[0]), outer_chunks.skip(1).take(k-1))
        assert(outer_chunks.take(k + 1).len() == k + 1);
        assert(outer_chunks.take(k + 1)[0] == outer_chunks[0]);
        assert(outer_chunks.take(k + 1).skip(1) =~= outer_chunks.skip(1).take(k));
        assert(outer_chunks.take(k).len() == k);
        assert(outer_chunks.take(k)[0] == outer_chunks[0]);
        assert(outer_chunks.take(k).skip(1) =~= outer_chunks.skip(1).take(k - 1));
        let stepped_init = outer_step(a, (b0, av0, bv0), outer_chunks[0]);
        // Recurse on skip(1).
        outer_state_at_step(a, stepped_init.0, stepped_init.1, stepped_init.2,
                            outer_chunks.skip(1), k - 1);
        // outer_state_at for skip(1) at k-1 corresponds to outer_loop on skip(1).take(k-1)
        //                                          == outer_chunks.take(k).skip(1)
        // outer_state_at for skip(1) at k corresponds to outer_loop on skip(1).take(k)
        //                                          == outer_chunks.take(k+1).skip(1)
        // The IH bridges them via outer_step on outer_chunks.skip(1)[k - 1].
        // outer_chunks.skip(1)[k - 1] == outer_chunks[k].  ✓
        assert(outer_chunks.skip(1)[k - 1] == outer_chunks[k]);
    }
}

/// `inner_loop_chunks` distributes over concat. (Lean analog: implicit from foldl_append.)
pub proof fn inner_loop_chunks_append(
    init: (Seq<nat>, Seq<nat>),
    xs: Seq<Seq<nat>>, ys: Seq<Seq<nat>>,
)
    ensures
        inner_loop_chunks(init, xs + ys)
            == inner_loop_chunks(inner_loop_chunks(init, xs), ys),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs + ys =~= ys);
    } else {
        assert((xs + ys)[0] == xs[0]);
        assert((xs + ys).skip(1) =~= xs.skip(1) + ys);
        inner_loop_chunks_append(inner_step(init, xs[0]), xs.skip(1), ys);
    }
}

/// `inner_loop_chunks` is mod-MOD invariant under componentwise mod-equivalent
/// start states. (Lean: `inner_step_foldl_mod_eq`.)
pub proof fn inner_step_foldl_mod_eq(
    av: Seq<nat>, av_p: Seq<nat>, bv: Seq<nat>, bv_p: Seq<nat>,
    chunks: Seq<Seq<nat>>,
)
    requires
        av.len() == 4, av_p.len() == 4, bv.len() == 4, bv_p.len() == 4,
        forall|i: int| 0 <= i < 4 ==> av[i] % adler_mod() == av_p[i] % adler_mod(),
        forall|i: int| 0 <= i < 4 ==> bv[i] % adler_mod() == bv_p[i] % adler_mod(),
    ensures
        ({
            let (a1, b1) = inner_loop_chunks((av, bv), chunks);
            let (a2, b2) = inner_loop_chunks((av_p, bv_p), chunks);
            (forall|i: int| 0 <= i < 4 ==> a1[i] % adler_mod() == a2[i] % adler_mod())
            && (forall|i: int| 0 <= i < 4 ==> b1[i] % adler_mod() == b2[i] % adler_mod())
        }),
    decreases chunks.len(),
{
    let m = adler_mod();
    if chunks.len() == 0 {
    } else {
        let c = chunks[0];
        let (av_new, bv_new) = inner_step((av, bv), c);
        let (av_p_new, bv_p_new) = inner_step((av_p, bv_p), c);
        assert(av_new.len() == 4);
        assert(av_p_new.len() == 4);
        // av_new[i] = av[i] + c[i], av_p_new[i] = av_p[i] + c[i]
        // (av[i] + c[i]) % MOD = (av_p[i] + c[i]) % MOD by the mod-eq on av.
        assert forall|i: int| 0 <= i < 4 implies
            av_new[i] % m == av_p_new[i] % m
        by {
            assert(av_new[i] == av[i] + c[i]);
            assert(av_p_new[i] == av_p[i] + c[i]);
            assert(av[i] % m == av_p[i] % m);
            // Adding the same constant preserves mod-equivalence.
            swap_one_term(c[i] as int, av[i] as int, m as int);
            swap_one_term(c[i] as int, av_p[i] as int, m as int);
            // (c[i] + av[i]) % m == (c[i] + av[i]%m) % m == (c[i] + av_p[i]%m) % m == (c[i] + av_p[i]) % m
        }
        // Similarly for bv_new
        assert forall|i: int| 0 <= i < 4 implies
            bv_new[i] % m == bv_p_new[i] % m
        by {
            assert(bv_new[i] == bv[i] + av_new[i]);
            assert(bv_p_new[i] == bv_p[i] + av_p_new[i]);
            assert(bv[i] % m == bv_p[i] % m);
            assert(av_new[i] % m == av_p_new[i] % m);
            // (bv[i] + av_new[i]) % m  vs (bv_p[i] + av_p_new[i]) % m  -- both ≡ via componentwise
            lemma_add_mod_noop(bv[i] as int, av_new[i] as int, m as int);
            lemma_add_mod_noop(bv_p[i] as int, av_p_new[i] as int, m as int);
        }
        inner_step_foldl_mod_eq(av_new, av_p_new, bv_new, bv_p_new, chunks.skip(1));
        // Connect: inner_loop_chunks((av, bv), chunks)
        //        == inner_loop_chunks(inner_step((av, bv), chunks[0]), chunks.skip(1))
        //        == inner_loop_chunks((av_new, bv_new), chunks.skip(1))
        assert(inner_loop_chunks((av, bv), chunks)
                == inner_loop_chunks((av_new, bv_new), chunks.skip(1)));
        assert(inner_loop_chunks((av_p, bv_p), chunks)
                == inner_loop_chunks((av_p_new, bv_p_new), chunks.skip(1)));
    }
}

/// `outer_loop` preserves length-4 vectors.
pub proof fn outer_loop_len4(a: nat, state: (nat, Seq<nat>, Seq<nat>), chunks: Seq<Seq<nat>>)
    requires state.1.len() == 4, state.2.len() == 4,
    ensures
        outer_loop(a, state, chunks).1.len() == 4,
        outer_loop(a, state, chunks).2.len() == 4,
    decreases chunks.len(),
{
    if chunks.len() == 0 {
    } else {
        let step = outer_step(a, state, chunks[0]);
        inner_loop_len4((state.1, state.2), chunks[0]);
        assert(step.1.len() == 4);
        assert(step.2.len() == 4);
        outer_loop_len4(a, step, chunks.skip(1));
    }
}

/// **Outer-loop collapse.** The outer loop's intermediate mods don't change
/// the cumulative result mod MOD. Equivalent (mod MOD) to running `inner_loop`
/// from the same start state on the concatenated chunks. (Lean: `outer_loop_collapse`.)
pub proof fn outer_loop_collapse(
    a: nat, outer_chunks: Seq<Seq<nat>>,
    b0: nat, av0: Seq<nat>, bv0: Seq<nat>
)
    requires
        av0.len() == 4, bv0.len() == 4,
        forall|c: Seq<nat>| outer_chunks.contains(c) ==> c.len() == chunk_size(),
    ensures
        ({
            let state = outer_loop(a, (b0, av0, bv0), outer_chunks);
            let flat = outer_chunks.flatten();
            let inner_final = inner_loop((av0, bv0), flat);
            state.0 % adler_mod()
                == (b0 + outer_chunks.len() * chunk_size() * a) % adler_mod()
            && (forall|i: int| 0 <= i < 4
                ==> state.1[i] % adler_mod() == inner_final.0[i] % adler_mod())
            && (forall|i: int| 0 <= i < 4
                ==> state.2[i] % adler_mod() == inner_final.1[i] % adler_mod())
        }),
    decreases outer_chunks.len(),
{
    let m = adler_mod();
    let cs = chunk_size();
    if outer_chunks.len() == 0 {
        let flat = outer_chunks.flatten();
        assert(flat =~= Seq::<nat>::empty());
        assert(outer_chunks.len() * cs * a == 0) by (nonlinear_arith)
            requires outer_chunks.len() == 0,;
    } else {
        let c = outer_chunks[0];
        assert(outer_chunks.contains(c));
        assert(c.len() == cs);
        assert(forall|c2: Seq<nat>| outer_chunks.skip(1).contains(c2)
                ==> outer_chunks.contains(c2));
        // After one outer iteration:
        let inner_c = inner_loop((av0, bv0), c);
        inner_loop_len4((av0, bv0), c);
        assert(inner_c.0.len() == 4);
        assert(inner_c.1.len() == 4);
        let av_m = vec_mod(inner_c.0);
        let bv_m = vec_mod(inner_c.1);
        let b_p: nat = (b0 + cs * a) % m;
        let step = outer_step(a, (b0, av0, bv0), c);
        assert(step == (b_p, av_m, bv_m));
        // Apply IH to outer_chunks.skip(1) starting from step.
        outer_loop_collapse(a, outer_chunks.skip(1), b_p, av_m, bv_m);
        // From IH:
        let final_state = outer_loop(a, (b_p, av_m, bv_m), outer_chunks.skip(1));
        let rest_flat = outer_chunks.skip(1).flatten();
        let rest_inner = inner_loop((av_m, bv_m), rest_flat);
        // outer_loop((b0,av0,bv0), c::rest) == outer_loop((b_p, av_m, bv_m), rest)
        assert(outer_loop(a, (b0, av0, bv0), outer_chunks) == final_state);
        // outer_chunks.flatten == c + rest_flat
        assert(outer_chunks =~= seq![c] + outer_chunks.skip(1));
        assert(outer_chunks.flatten() =~= c + rest_flat);
        // c.len() % 4 == 0 (since c.len() == CHUNK_SIZE which is divisible by 4)
        assert(cs == 5552 * 4);
        assert(cs % 4 == 0) by (nonlinear_arith) requires cs == 5552 * 4,;
        assert(c.len() % 4 == 0);
        // inner_loop((av0, bv0), c + rest_flat)
        //   == inner_loop(inner_loop((av0, bv0), c), rest_flat)  [by inner_loop_append]
        //   == inner_loop(inner_c, rest_flat)
        inner_loop_append((av0, bv0), c, rest_flat);
        let flat = outer_chunks.flatten();
        assert(inner_loop((av0, bv0), flat) == inner_loop(inner_c, rest_flat));
        // We need to compare:
        //   final_state.1[i] % m
        // vs:
        //   inner_loop((av0, bv0), flat).0[i] % m == inner_loop(inner_c, rest_flat).0[i] % m
        //
        // IH gives: final_state.1[i] % m == rest_inner.0[i] % m
        // We need: rest_inner.0[i] % m == inner_loop(inner_c, rest_flat).0[i] % m
        // rest_inner = inner_loop((av_m, bv_m), rest_flat). (av_m, bv_m) ≡ inner_c (mod MOD componentwise) by vec_mod definition.
        // rest_flat.len() % 4 == 0 since outer_chunks.skip(1) all chunks have len cs (divisible by 4).
        flatten_length_of_all_len4_cs(outer_chunks.skip(1));
        assert(rest_flat.len() % 4 == 0) by (nonlinear_arith)
            requires
                rest_flat.len() == cs * outer_chunks.skip(1).len(),
                cs == 5552 * 4,
        ;
        // vec_mod definitions:
        assert(forall|i: int| 0 <= i < 4 ==> av_m[i] == inner_c.0[i] % m);
        assert(forall|i: int| 0 <= i < 4 ==> bv_m[i] == inner_c.1[i] % m);
        assert forall|i: int| 0 <= i < 4 implies
            av_m[i] % m == inner_c.0[i] % m by {
            assert(av_m[i] == inner_c.0[i] % m);
            assert((inner_c.0[i] % m) % m == inner_c.0[i] % m) by (nonlinear_arith)
                requires m > 0,;
        }
        assert forall|i: int| 0 <= i < 4 implies
            bv_m[i] % m == inner_c.1[i] % m by {
            assert(bv_m[i] == inner_c.1[i] % m);
            assert((inner_c.1[i] % m) % m == inner_c.1[i] % m) by (nonlinear_arith)
                requires m > 0,;
        }
        // av_m.len() == 4, bv_m.len() == 4
        assert(av_m.len() == 4);
        assert(bv_m.len() == 4);
        inner_loop_mod_eq(av_m, inner_c.0, bv_m, inner_c.1, rest_flat);
        // After: rest_inner.0[i] % m == inner_loop(inner_c, rest_flat).0[i] % m
        assert(forall|i: int|
            0 <= i < 4 ==>
                rest_inner.0[i] % m == inner_loop(inner_c, rest_flat).0[i] % m);
        assert(forall|i: int|
            0 <= i < 4 ==>
                rest_inner.1[i] % m == inner_loop(inner_c, rest_flat).1[i] % m);
        // b-component:
        // final_state.0 % m == (b_p + outer_chunks.skip(1).len() * cs * a) % m  (from IH)
        //                  == ((b0 + cs*a) % m + outer_chunks.skip(1).len() * cs * a) % m
        //                  == (b0 + cs*a + outer_chunks.skip(1).len() * cs * a) % m  (by mod-add cancellation)
        //                  == (b0 + (1 + outer_chunks.skip(1).len()) * cs * a) % m
        //                  == (b0 + outer_chunks.len() * cs * a) % m
        assert(outer_chunks.len() == 1 + outer_chunks.skip(1).len());
        // The b-equality:
        let n: nat = outer_chunks.len();
        let n_rest: nat = outer_chunks.skip(1).len();
        assert(final_state.0 % m == (b_p + n_rest * cs * a) % m);
        // (b_p + n_rest * cs * a) % m == ((b0 + cs*a) % m + n_rest*cs*a) % m == (b0 + cs*a + n_rest*cs*a) % m
        //                              == (b0 + (1+n_rest)*cs*a) % m == (b0 + n*cs*a) % m
        lemma_mod_add_eq_helper(b0 + cs * a, n_rest * cs * a, m);
        // (((b0 + cs*a) % m) + n_rest*cs*a) % m == ((b0 + cs*a) + n_rest*cs*a) % m
        // ⇒ (b_p + n_rest*cs*a) % m == (b0 + cs*a + n_rest*cs*a) % m
        assert((b_p + n_rest * cs * a) % m == (b0 + cs * a + n_rest * cs * a) % m);
        // Algebra: b0 + cs*a + n_rest*cs*a = b0 + (1 + n_rest) * cs * a = b0 + n*cs*a
        assert(cs * a + n_rest * cs * a == (1 + n_rest) * cs * a) by (nonlinear_arith);
        assert((1 + n_rest) == n);
        assert(b0 + cs * a + n_rest * cs * a == b0 + n * cs * a);
    }
}

/// flatten_length specialized to chunks of length chunk_size().
proof fn flatten_length_of_all_len4_cs(chunks: Seq<Seq<nat>>)
    requires forall|c: Seq<nat>| chunks.contains(c) ==> c.len() == chunk_size(),
    ensures chunks.flatten().len() == chunk_size() * chunks.len(),
    decreases chunks.len(),
{
    let cs = chunk_size();
    if chunks.len() == 0 {
        assert(chunks.flatten() =~= Seq::<nat>::empty());
    } else {
        assert(chunks.contains(chunks[0]));
        assert(chunks[0].len() == cs);
        assert(forall|c: Seq<nat>| chunks.skip(1).contains(c) ==> chunks.contains(c));
        flatten_length_of_all_len4_cs(chunks.skip(1));
        let first = chunks[0];
        let rest = chunks.skip(1);
        assert(rest =~= chunks.drop_first());
        assert(chunks.flatten() =~= first + rest.flatten());
        assert(rest.flatten().len() == cs * rest.len());
        assert(chunks.flatten().len() == cs + cs * rest.len()) by (nonlinear_arith)
            requires
                chunks.flatten().len() == first.len() + rest.flatten().len(),
                first.len() == cs,
                rest.flatten().len() == cs * rest.len(),
        ;
        assert(cs + cs * rest.len() == cs * (1 + rest.len())) by (nonlinear_arith);
        assert(chunks.len() == 1 + rest.len());
    }
}

/// outer_loop on empty chunks returns the initial state.
pub proof fn outer_loop_empty(a: nat, state: (nat, Seq<nat>, Seq<nat>))
    ensures outer_loop(a, state, Seq::<Seq<nat>>::empty()) == state,
{
}

/// `chunks_of(s, n)` properties: when n > 0 and s.len() % n == 0, every chunk
/// has length n, and flatten recovers s.
pub proof fn chunks_of_chunks_len(s: Seq<nat>, n: nat)
    requires n > 0,
    ensures forall|c: Seq<nat>| chunks_of(s, n).contains(c) ==> c.len() == n,
    decreases s.len(),
{
    if s.len() < n {
        // chunks_of returns empty
        assert(chunks_of(s, n) =~= Seq::<Seq<nat>>::empty());
    } else {
        // chunks_of returns [s.take(n)] + chunks_of(s.skip(n), n)
        chunks_of_chunks_len(s.skip(n as int), n);
        // s.take(n) has length n (since s.len() >= n)
        assert(s.take(n as int).len() == n);
        let cs = chunks_of(s, n);
        assert(cs =~= seq![s.take(n as int)] + chunks_of(s.skip(n as int), n));
        // Every element is either s.take(n) (length n) or from the recursive call (length n by IH).
        assert forall|c: Seq<nat>| cs.contains(c) implies c.len() == n by {
            if c == s.take(n as int) {
                assert(c.len() == n);
            } else {
                assert(chunks_of(s.skip(n as int), n).contains(c));
                assert(c.len() == n);
            }
        }
    }
}

/// `chunks_of(s, n).len() == s.len() / n` when n > 0 and s.len() % n == 0.
pub proof fn chunks_of_len(s: Seq<nat>, n: nat)
    requires n > 0, s.len() % n == 0,
    ensures chunks_of(s, n).len() == s.len() / n,
    decreases s.len(),
{
    if s.len() < n {
        assert(s.len() == 0) by (nonlinear_arith)
            requires s.len() < n, s.len() % n == 0, n > 0,;
        assert(chunks_of(s, n) =~= Seq::<Seq<nat>>::empty());
        assert(s.len() / n == 0) by (nonlinear_arith)
            requires s.len() == 0, n > 0,;
    } else {
        assert(((s.len() - n) as int) % (n as int) == 0) by (nonlinear_arith)
            requires s.len() >= n, s.len() % n == 0, n > 0,;
        assert(s.skip(n as int).len() % n == 0);
        chunks_of_len(s.skip(n as int), n);
        let rest_len = s.skip(n as int).len();
        let cs = chunks_of(s, n);
        assert(cs =~= seq![s.take(n as int)] + chunks_of(s.skip(n as int), n));
        assert(cs.len() == 1 + (rest_len / n));
        assert(s.len() / n == 1 + rest_len / n) by (nonlinear_arith)
            requires
                rest_len == s.len() - n,
                s.len() % n == 0,
                rest_len % n == 0,
                s.len() >= n,
                n > 0,
        ;
    }
}

/// Indexing into chunks_of. (Lean: implicit via `toChunks_chunks_*`.)
pub proof fn chunks_of_index(s: Seq<nat>, n: nat, i: int)
    requires
        n > 0,
        s.len() % n == 0,
        0 <= i,
        (i + 1) * n <= s.len(),
    ensures chunks_of(s, n)[i] == s.subrange(i * n, (i + 1) * n),
    decreases i,
{
    let mi = n as int;
    if i == 0 {
        assert(s.len() >= n) by (nonlinear_arith) requires (i + 1) * n <= s.len(), i == 0,;
        let cs = chunks_of(s, n);
        let head = seq![s.take(n as int)];
        let rest = chunks_of(s.skip(n as int), n);
        assert(cs =~= head + rest);
        assert(head.len() == 1);
        assert(head[0] == s.take(n as int));
        axiom_seq_add_index1(head, rest, 0);
        assert((head + rest)[0] == head[0]);
        assert(cs[0] == s.take(n as int));
        assert(s.take(n as int) =~= s.subrange(0, n as int));
        assert(s.take(n as int) == s.subrange(0, n as int));
        let i_int: int = i;
        let n_int: int = n as int;
        assert(i_int * n_int == 0) by (nonlinear_arith) requires i_int == 0,;
        assert((i_int + 1) * n_int == n_int) by (nonlinear_arith) requires i_int == 0,;
        assert(s.subrange(i_int * n_int, (i_int + 1) * n_int) =~= s.subrange(0, n as int));
        assert(cs[i_int] == s.subrange(i_int * n_int, (i_int + 1) * n_int));
    } else {
        assert(s.len() >= n) by (nonlinear_arith)
            requires (i + 1) * n <= s.len(), i >= 1, n > 0,;
        // chunks_of(s, n) = [s.take(n)] + chunks_of(s.skip(n), n).
        let cs = chunks_of(s, n);
        let head = seq![s.take(n as int)];
        let rest = chunks_of(s.skip(n as int), n);
        assert(cs =~= head + rest);
        assert(head.len() == 1);
        // s.skip(n).len() % n == 0
        assert(((s.len() - n) as int) % (n as int) == 0) by (nonlinear_arith)
            requires s.len() >= n, s.len() % n == 0, n > 0,;
        assert(s.skip(n as int).len() == s.len() - n);
        assert(s.skip(n as int).len() % n == 0);
        // Recursive structural fact about rest's length.
        chunks_of_len(s.skip(n as int), n);
        assert(rest.len() == s.skip(n as int).len() / n);
        // Need i to be in head.len() .. head.len() + rest.len() = [1, 1 + rest.len()).
        // Establish that i is in range for axiom_seq_add_index2.
        assert(1 <= i < 1 + rest.len()) by {
            // i >= 1 by case.
            // i < 1 + rest.len(): need (i + 1) * n <= s.len() ⇒ i + 1 <= s.len() / n
            // and s.len() / n == 1 + rest.len() (from chunks_of_len above)
            chunks_of_len(s, n);
            assert(s.len() / n == 1 + rest.len()) by (nonlinear_arith)
                requires
                    rest.len() == s.skip(n as int).len() / n,
                    s.skip(n as int).len() == s.len() - n,
                    s.len() % n == 0,
                    s.len() >= n,
                    n > 0,
            ;
            assert(i + 1 <= s.len() / n) by (nonlinear_arith)
                requires (i + 1) * n <= s.len(), n > 0,;
        }
        axiom_seq_add_index2(head, rest, i);
        assert((head + rest)[i] == rest[i - 1]);
        assert(cs[i] == rest[i - 1]);
        // Recurse.
        assert(((s.len() - n) as int) % (n as int) == 0) by (nonlinear_arith)
            requires s.len() >= n, s.len() % n == 0, n > 0,;
        assert(s.skip(n as int).len() % n == 0);
        assert((i - 1 + 1) * n + n == (i + 1) * n) by (nonlinear_arith);
        assert((i - 1 + 1) * n <= s.skip(n as int).len()) by (nonlinear_arith)
            requires
                (i + 1) * n <= s.len(),
                s.skip(n as int).len() == s.len() - n,
                n > 0,
        ;
        chunks_of_index(s.skip(n as int), n, i - 1);
        // rest[i-1] == s.skip(n).subrange((i-1)*n, i*n)
        // Need: s.skip(n).subrange((i-1)*n, i*n) =~= s.subrange(i*n, (i+1)*n)
        assert(i * n - (i - 1) * n == n) by (nonlinear_arith);
        assert forall|k: int| 0 <= k < n implies #[trigger]
            s.skip(n as int).subrange((i - 1) * n, i * n)[k]
                == s.subrange(i * n, (i + 1) * n)[k] by {
            assert((i - 1) * n + n == i * n) by (nonlinear_arith);
        }
        assert(s.skip(n as int).subrange((i - 1) * n, i * n).len()
                == s.subrange(i * n, (i + 1) * n).len()) by {
            assert(i * n - (i - 1) * n == n) by (nonlinear_arith);
            assert((i + 1) * n - i * n == n) by (nonlinear_arith);
        }
        assert(s.skip(n as int).subrange((i - 1) * n, i * n)
                =~= s.subrange(i * n, (i + 1) * n));
        // Chain the equalities: cs[i] == rest[i - 1] (above) ==
        //   s.skip(n).subrange((i-1)*n, i*n)  (by recursive call) ==
        //   s.subrange(i*n, (i+1)*n)  (by extensionality just proven).
        assert(rest[i - 1] == s.skip(n as int).subrange((i - 1) * n, i * n));
        assert(s.skip(n as int).subrange((i - 1) * n, i * n)
                == s.subrange(i * n, (i + 1) * n));
        assert(cs[i] == s.subrange(i * n, (i + 1) * n));
    }
}

/// `chunks_of(s, n).flatten() == s` when n > 0 and s.len() % n == 0.
pub proof fn chunks_of_flatten(s: Seq<nat>, n: nat)
    requires n > 0, s.len() % n == 0,
    ensures chunks_of(s, n).flatten() == s,
    decreases s.len(),
{
    if s.len() < n {
        // s.len() % n == 0 and s.len() < n ⇒ s.len() == 0
        assert(s.len() == 0) by (nonlinear_arith)
            requires s.len() < n, s.len() % n == 0, n > 0,;
        assert(chunks_of(s, n) =~= Seq::<Seq<nat>>::empty());
        assert(s =~= Seq::<nat>::empty());
    } else {
        // s.skip(n).len() = s.len() - n; (s.len() - n) % n == 0 since s.len() % n == 0.
        assert(((s.len() - n) as int) % (n as int) == 0) by (nonlinear_arith)
            requires s.len() >= n, s.len() % n == 0, n > 0,;
        assert(s.skip(n as int).len() % n == 0);
        chunks_of_flatten(s.skip(n as int), n);
        let cs = chunks_of(s, n);
        let first = s.take(n as int);
        let rest = chunks_of(s.skip(n as int), n);
        assert(cs =~= seq![first] + rest);
        assert(cs[0] == first);
        assert(cs.drop_first() =~= rest);
        // Seq::flatten unfolds to cs[0] + cs.drop_first().flatten()
        assert(cs.flatten() =~= first + rest.flatten());
        // rest.flatten() == s.skip(n) by IH
        assert(rest.flatten() == s.skip(n as int));
        // s.take(n) + s.skip(n) == s
        assert(first + s.skip(n as int) =~= s);
    }
}

/// Inner-loop + combine + trailing scalar loop, all from zero state. The full
/// pipeline for inputs that fit in a single rem_chunk pass (no outer-loop
/// iteration). (Lean: `inner_combine_trailing_from_zero`.)
pub proof fn inner_combine_trailing_from_zero(
    a: nat, b: nat, chunks: Seq<Seq<nat>>, trailing: Seq<nat>
)
    requires forall|c: Seq<nat>| chunks.contains(c) ==> c.len() == 4,
    ensures
        ({
            let av0 = Seq::new(4, |k: int| 0nat);
            let bv0 = Seq::new(4, |k: int| 0nat);
            let (av, bv) = inner_loop_chunks((av0, bv0), chunks);
            let av_m = vec_mod(av);
            let bv_m = vec_mod(bv);
            let n: nat = (chunks.len() * 4) as nat;
            let b_pre: nat = (b + n * a) % adler_mod();
            let (a_post, b_post) = combine(a, b_pre, av_m, bv_m);
            let (a_final, b_final) = trailing_loop((a_post, b_post), trailing);
            a_final % adler_mod()
                == trailing_loop((a, b), chunks.flatten() + trailing).0 % adler_mod()
            && b_final % adler_mod()
                == trailing_loop((a, b), chunks.flatten() + trailing).1 % adler_mod()
        }),
{
    let av0 = Seq::new(4, |k: int| 0nat);
    let bv0 = Seq::new(4, |k: int| 0nat);
    inner_loop_chunks_len4((av0, bv0), chunks);
    let (av, bv) = inner_loop_chunks((av0, bv0), chunks);
    let av_m = vec_mod(av);
    let bv_m = vec_mod(bv);
    let n: nat = (chunks.len() * 4) as nat;
    let b_pre: nat = (b + n * a) % adler_mod();
    let (a_post, b_post) = combine(a, b_pre, av_m, bv_m);
    let flat = chunks.flatten();
    inner_combine_from_zero(a, b, chunks);
    let s: (nat, nat) = (a_post, b_post);
    let sp: (nat, nat) = trailing_loop((a, b), flat);
    assert(s.0 % adler_mod() == sp.0 % adler_mod());
    assert(s.1 % adler_mod() == sp.1 % adler_mod());
    trailing_loop_mod_eq(s, sp, trailing);
    trailing_loop_append((a, b), flat, trailing);
}

/// (a + s0 + s1 + s2 + s3) % m == (a + (s0 % m) + (s1 % m) + (s2 % m) + (s3 % m)) % m.
proof fn sum_mod_chain(a: nat, s0: nat, s1: nat, s2: nat, s3: nat, m: nat)
    requires m > 0,
    ensures
        (a + s0 + s1 + s2 + s3) % m == (a + (s0 % m) + (s1 % m) + (s2 % m) + (s3 % m)) % m,
{
    let mi = m as int;
    let a_i = a as int;
    // Replace s0 with s0 % m: (a + s0 + R) % m == (a + (s0%m) + R) % m where R = s1+s2+s3.
    let r = (s1 + s2 + s3) as int;
    swap_one_term(a_i + r, s0 as int, mi);
    // Now we have (a + s0 + s1 + s2 + s3) % m == (a + s1 + s2 + s3 + (s0%m)) % m.
    // Repeat for s1, s2, s3.
    let r1 = (a as int) + (s0 % m) as int + (s2 + s3) as int;
    swap_one_term(r1, s1 as int, mi);
    let r2 = (a as int) + (s0 % m) as int + (s1 % m) as int + (s3 as int);
    swap_one_term(r2, s2 as int, mi);
    let r3 = (a as int) + (s0 % m) as int + (s1 % m) as int + (s2 % m) as int;
    swap_one_term(r3, s3 as int, mi);
}

/// (a + b) % m == (a + (b % m)) % m
proof fn swap_one_term(a: int, b: int, m: int)
    requires m > 0,
    ensures (a + b) % m == (a + (b % m)) % m,
{
    // Trick: write the LHS as ((a % m) + (b % m)) % m via lemma_add_mod_noop,
    // and the RHS the same way.
    lemma_add_mod_noop(a, b, m);
    lemma_add_mod_noop(a, b % m, m);
    lemma_mod_bound(b, m);
    assert((b % m) % m == b % m) by (nonlinear_arith) requires b % m < m, m > 0,;
}

/// (x + y) % m == ((x % m) + y) % m  [direct via lemma_add_mod_noop]
proof fn lemma_mod_add_eq_helper(x: nat, y: nat, m: nat)
    requires m > 0,
    ensures ((x % m) + y) % m == (x + y) % m,
{
    // lemma_add_mod_noop: ((x%m) + (y%m)) % m == (x+y) % m
    lemma_add_mod_noop(x as int, y as int, m as int);
    // Apply same to (x%m, y): (((x%m)%m) + (y%m)) % m == ((x%m) + y) % m
    lemma_add_mod_noop((x % m) as int, y as int, m as int);
    // (x%m) % m == x%m since x%m < m
    lemma_mod_bound(x as int, m as int);
    assert((x % m) % m == x % m) by (nonlinear_arith) requires x % m < m, m > 0,;
}

/// Builds the modular vector identity needed by `combine_b_correct`, given:
/// - av_m, bv_m are vec_mod of av, bv (from inner_loop_chunks from zero)
/// - bv_i == lw_i (from inner_loop_zero_init), av_i == la_i (likewise)
/// - flat_weighted_sum_eq_lanes gives w + la_1 + 2*la_2 + 3*la_3 == 4*(lw_0+...+lw_3)
proof fn h_id_mod_helper(
    av_m: Seq<nat>, bv_m: Seq<nat>, av: Seq<nat>, bv: Seq<nat>,
    lw_0: nat, lw_1: nat, lw_2: nat, lw_3: nat,
    la_1: nat, la_2: nat, la_3: nat, w: nat
)
    requires
        av_m.len() == 4, bv_m.len() == 4, av.len() == 4, bv.len() == 4,
        forall|i: int| 0 <= i < 4 ==> av_m[i] == av[i] % adler_mod(),
        forall|i: int| 0 <= i < 4 ==> bv_m[i] == bv[i] % adler_mod(),
        bv[0] == lw_0, bv[1] == lw_1, bv[2] == lw_2, bv[3] == lw_3,
        av[1] == la_1, av[2] == la_2, av[3] == la_3,
        w + 1 * la_1 + 2 * la_2 + 3 * la_3 == 4 * (lw_0 + lw_1 + lw_2 + lw_3),
    ensures
        (4 * (bv_m[0] + bv_m[1] + bv_m[2] + bv_m[3])) % adler_mod()
            == (w + 1 * av_m[1] + 2 * av_m[2] + 3 * av_m[3]) % adler_mod(),
{
    let m = adler_mod();
    // LHS:
    //   4 * (bv_m[0] + bv_m[1] + bv_m[2] + bv_m[3])
    // = 4 * (lw_0 % m + lw_1 % m + lw_2 % m + lw_3 % m)
    // ≡ 4 * (lw_0 + lw_1 + lw_2 + lw_3) (mod m)
    // = w + 1*la_1 + 2*la_2 + 3*la_3
    // ≡ w + 1*(la_1 % m) + 2*(la_2 % m) + 3*(la_3 % m) (mod m)
    // = w + 1*av_m[1] + 2*av_m[2] + 3*av_m[3]
    // = RHS
    //
    // Use lemma_add_mod_noop chains.
    let lhs_pre = 4 * (lw_0 + lw_1 + lw_2 + lw_3);
    let lhs_act = 4 * (bv_m[0] + bv_m[1] + bv_m[2] + bv_m[3]);
    let rhs_pre = w + 1 * la_1 + 2 * la_2 + 3 * la_3;
    let rhs_act = w + 1 * av_m[1] + 2 * av_m[2] + 3 * av_m[3];
    assert(lhs_pre == rhs_pre);
    // lhs_act ≡ lhs_pre (mod m) by sum_mod_chain.
    sum_mod_chain(0, bv[0], bv[1], bv[2], bv[3], m);
    assert((0 + bv[0] + bv[1] + bv[2] + bv[3]) % m
            == (0 + (bv[0] % m) + (bv[1] % m) + (bv[2] % m) + (bv[3] % m)) % m);
    assert((lw_0 + lw_1 + lw_2 + lw_3) % m
            == (bv_m[0] + bv_m[1] + bv_m[2] + bv_m[3]) % m);
    // Multiply by 4 (preserves mod equivalence — for both sides).
    lemma_mod_mul_eq(lw_0 + lw_1 + lw_2 + lw_3, bv_m[0] + bv_m[1] + bv_m[2] + bv_m[3], 4, m);
    assert(lhs_pre % m == lhs_act % m);
    // rhs_act ≡ rhs_pre (mod m).
    rhs_mod_chain_helper(w, la_1, la_2, la_3, av_m[1], av_m[2], av_m[3], m);
    assert(rhs_pre % m == rhs_act % m);
    // Conclude.
    assert(lhs_act % m == rhs_act % m);
}

/// k * x ≡ k * y (mod m) given x ≡ y (mod m).
proof fn lemma_mod_mul_eq(x: nat, y: nat, k: nat, m: nat)
    requires m > 0, x % m == y % m,
    ensures (k * x) % m == (k * y) % m,
{
    // (k * x) % m == (k * (x % m)) % m  by lemma_mul_mod_noop_right
    lemma_mul_mod_noop_right(k as int, x as int, m as int);
    lemma_mul_mod_noop_right(k as int, y as int, m as int);
}

/// (w + 1 * a1 + 2 * a2 + 3 * a3) % m == (w + 1 * (a1%m) + 2 * (a2%m) + 3 * (a3%m)) % m.
proof fn rhs_mod_chain_helper(w: nat, a1: nat, a2: nat, a3: nat, am1: nat, am2: nat, am3: nat, m: nat)
    requires m > 0, am1 == a1 % m, am2 == a2 % m, am3 == a3 % m,
    ensures
        (w + 1 * a1 + 2 * a2 + 3 * a3) % m == (w + 1 * am1 + 2 * am2 + 3 * am3) % m,
{
    assert(1 * a1 == a1);
    assert(1 * am1 == am1);
    // First, establish (k * a_i) % m == (k * am_i) % m for k = 2, 3.
    lemma_mul_mod_noop_right(2, a2 as int, m as int);
    lemma_mul_mod_noop_right(2, am2 as int, m as int);
    lemma_mod_bound(a2 as int, m as int);
    assert(am2 % m == am2) by (nonlinear_arith) requires am2 < m, m > 0,;
    assert((2 * a2) % m == (2 * am2) % m);
    lemma_mul_mod_noop_right(3, a3 as int, m as int);
    lemma_mul_mod_noop_right(3, am3 as int, m as int);
    lemma_mod_bound(a3 as int, m as int);
    assert(am3 % m == am3) by (nonlinear_arith) requires am3 < m, m > 0,;
    assert((3 * a3) % m == (3 * am3) % m);
    // Apply sum_mod_chain to both sides:
    sum_mod_chain(w, a1, 2 * a2, 3 * a3, 0, m);
    sum_mod_chain(w, am1, 2 * am2, 3 * am3, 0, m);
    // The chain produces equalities of the form:
    //   (w + s0 + s1 + s2 + 0) % m == (w + (s0%m) + (s1%m) + (s2%m) + (0%m)) % m
    // For a-side: s0=a1, s1=2*a2, s2=3*a3, mods: (a1%m, (2*a2)%m, (3*a3)%m, 0).
    // For am-side: s0=am1, s1=2*am2, s2=3*am3, mods: (am1%m, (2*am2)%m, (3*am3)%m, 0).
    // We have: a1%m == am1; am1%m == am1 (since am1 < m); (2*a2)%m == (2*am2)%m; (3*a3)%m == (3*am3)%m.
    assert(a1 % m == am1);
    assert(am1 % m == am1) by (nonlinear_arith) requires am1 < m, m > 0,;
    // So the two RHS of sum_mod_chain are equal:
    //   (w + (a1%m) + (2*a2)%m + (3*a3)%m + 0) % m == (w + (am1%m) + (2*am2)%m + (3*am3)%m + 0) % m
    // Both equal: (w + am1 + (2*am2)%m + (3*am3)%m + 0) % m.
}
proof fn ws_cons_len4(x: nat, rest: Seq<Seq<nat>>, i: int)
    requires
        0 <= i < 4,
        forall|c: Seq<nat>| rest.contains(c) ==> c.len() == 4,
    ensures
        weighted_sum(seq![x] + lane(rest, i))
            == (rest.len() + 1) * x + weighted_sum(lane(rest, i)),
{
    let s = seq![x] + lane(rest, i);
    assert(s.len() == 1 + lane(rest, i).len());
    assert(lane(rest, i).len() == rest.len());
    assert(s.len() == 1 + rest.len());
    assert(s[0] == x);
    assert(s.skip(1) =~= lane(rest, i));
    // weighted_sum(s) = s.len() * s[0] + weighted_sum(s.skip(1))
    //                = (rest.len() + 1) * x + weighted_sum(lane(rest, i))
}

/// Helper: seq_sum of (singleton + lane(rest, i)).
proof fn sum_cons_len4(x: nat, rest: Seq<Seq<nat>>, i: int)
    requires
        0 <= i < 4,
        forall|c: Seq<nat>| rest.contains(c) ==> c.len() == 4,
    ensures
        seq_sum(seq![x] + lane(rest, i))
            == x + seq_sum(lane(rest, i)),
{
    let s = seq![x] + lane(rest, i);
    assert(s[0] == x);
    assert(s.skip(1) =~= lane(rest, i));
}

/// The vector inner loop, viewed lane-by-lane, equals `trailing_loop` on that
/// lane's bytes. The "vector = 4 parallel scalars" decomposition.
/// (Lean: `inner_loop_lane_eq`.)
pub proof fn inner_loop_lane_eq(
    av0: Seq<nat>, bv0: Seq<nat>,
    chunks: Seq<Seq<nat>>,
    i: int,
)
    requires
        av0.len() == 4, bv0.len() == 4,
        0 <= i < 4,
        forall|c: Seq<nat>| chunks.contains(c) ==> c.len() == 4,
    ensures
        ({ let (av, bv) = inner_loop_chunks((av0, bv0), chunks);
           (av[i], bv[i]) == trailing_loop((av0[i], bv0[i]), lane(chunks, i)) }),
    decreases chunks.len(),
{
    if chunks.len() == 0 {
        // inner_loop_chunks returns (av0, bv0); lane(empty, i) == empty.
        assert(lane(chunks, i) =~= Seq::<nat>::empty());
    } else {
        let c = chunks[0];
        assert(chunks.contains(c));
        assert(c.len() == 4);
        // Inner step on c: av_new[j] = av0[j] + c[j], bv_new[j] = bv0[j] + av_new[j]
        let (av1, bv1) = inner_step((av0, bv0), c);
        assert(av1.len() == 4);
        assert(bv1.len() == 4);
        assert(av1[i] == av0[i] + c[i]);
        assert(bv1[i] == bv0[i] + av1[i]);
        // trailing_step on the lane: (av0[i], bv0[i]) → (av0[i] + c[i], bv0[i] + (av0[i] + c[i]))
        // = (av1[i], bv1[i])  ✓
        let lstep = trailing_step((av0[i], bv0[i]), c[i]);
        assert(lstep == (av1[i], bv1[i]));
        // IH on chunks.skip(1) with (av1, bv1)
        assert(forall|c: Seq<nat>| chunks.skip(1).contains(c) ==> chunks.contains(c));
        inner_loop_lane_eq(av1, bv1, chunks.skip(1), i);
        // lane(chunks, i) == c[i] :: lane(chunks.skip(1), i)
        // i.e., lane(chunks, i).take(1) == seq![c[i]], lane(chunks, i).skip(1) == lane(chunks.skip(1), i)
        assert(lane(chunks, i)[0] == c[i]);
        assert(lane(chunks, i).skip(1) =~= lane(chunks.skip(1), i));
        assert(lane(chunks, i).len() == chunks.len());
        // trailing_loop unfolds: trailing_loop(init, lane) when lane.len() > 0
        //   = trailing_loop(trailing_step(init, lane[0]), lane.skip(1))
    }
}

// ============================================================================
// Theorem 2 — `compute_pure == adler_spec`.
//
// The short case (bytes.len() < CHUNK_SIZE) is a clean warm-up showing the
// assembly without the outer-loop machinery; the full case adds outer-loop
// collapse + remainder bridging.
// ============================================================================

/// Theorem 2 (short case): `compute_pure` agrees with `adler_spec` for inputs
/// that fit in a single rem_chunk pass (no outer-loop iteration).
/// (Lean: `compute_pure_eq_spec_short`.)
pub proof fn compute_pure_eq_spec_short(init: (nat, nat), bytes: Seq<u8>)
    requires
        init.0 < adler_mod(),
        init.1 < adler_mod(),
        bytes.len() < chunk_size(),
    ensures compute_pure(init, bytes) == adler_spec(init, bytes),
{
    let m = adler_mod();
    let (a, b) = init;
    let raw: Seq<nat> = bytes.map_values(|x: u8| x as nat);
    let trail_len = raw.len() % 4;
    let main_len = (raw.len() - trail_len) as nat;
    let main_bytes = raw.take(main_len as int);
    let remainder = raw.skip(main_len as int);
    let chunk_rem = main_len % chunk_size();
    let chunked_len = (main_len - chunk_rem) as nat;
    let chunked = main_bytes.take(chunked_len as int);
    let rem_chunk = main_bytes.skip(chunked_len as int);
    // Key fact: main_len < CHUNK_SIZE.
    assert(raw.len() == bytes.len());
    assert(main_len <= raw.len());
    assert(main_len < chunk_size());
    // chunk_rem = main_len % CHUNK_SIZE = main_len  (since main_len < CHUNK_SIZE)
    assert(chunk_rem == main_len) by (nonlinear_arith)
        requires
            chunk_rem == main_len % chunk_size(),
            main_len < chunk_size(),
            chunk_size() > 0,
    ;
    assert(chunked_len == 0);
    assert(chunked =~= Seq::<nat>::empty());
    assert(rem_chunk =~= main_bytes);
    // outer_chunks = chunks_of(empty, CHUNK_SIZE) = empty.
    let outer_chunks = chunks_of(chunked, chunk_size());
    assert(outer_chunks =~= Seq::<Seq<nat>>::empty());
    let av0 = Seq::new(4, |i: int| 0nat);
    let bv0 = Seq::new(4, |i: int| 0nat);
    // outer_loop on empty returns (b, av0, bv0).
    outer_loop_empty(a, (b, av0, bv0));
    let (b1, av1, bv1) = outer_loop(a, (b, av0, bv0), outer_chunks);
    assert(b1 == b && av1 == av0 && bv1 == bv0);
    // inner_loop on rem_chunk == inner_loop on main_bytes (since rem_chunk == main_bytes).
    let (av2, bv2) = inner_loop((av1, bv1), rem_chunk);
    // rem_chunk.len() == main_bytes.len() == main_len.
    assert(rem_chunk.len() == main_bytes.len());
    assert(main_bytes.len() == main_len);
    // main_len % 4 == 0  (raw.len() - raw.len() % 4 is divisible by 4)
    assert(main_len % 4 == 0) by (nonlinear_arith)
        requires
            main_len == raw.len() - raw.len() % 4,;
    // Connect inner_loop (flat) to inner_loop_chunks via chunks_of(rem_chunk, 4).
    let rc_chunks = chunks_of(rem_chunk, 4);
    chunks_of_chunks_len(rem_chunk, 4);
    chunks_of_flatten(rem_chunk, 4);
    assert(rc_chunks.flatten() == rem_chunk);
    inner_loop_chunks_eq_flat((av0, bv0), rc_chunks);
    assert(inner_loop_chunks((av0, bv0), rc_chunks) == inner_loop((av0, bv0), rem_chunk));
    assert(inner_loop_chunks((av0, bv0), rc_chunks) == (av2, bv2));
    // Now apply inner_combine_trailing_from_zero with chunks = rc_chunks, trailing = remainder.
    inner_combine_trailing_from_zero(a, b, rc_chunks, remainder);
    // Conclusion: with n = rc_chunks.len() * 4,
    //   trailing_loop((a4, b4), remainder)   (= (a5, b5))
    //   ≡ trailing_loop((a, b), rc_chunks.flatten() + remainder) (mod MOD)
    // And rc_chunks.flatten() + remainder == rem_chunk + remainder == main_bytes + remainder == raw.
    assert(rem_chunk + remainder =~= raw) by {
        assert(main_bytes + remainder =~= raw);
        assert(rem_chunk =~= main_bytes);
    }
    // n = rc_chunks.len() * 4 == rem_chunk.len() == main_len.
    flatten_length_of_all_len4(rc_chunks);
    let n: nat = (rc_chunks.len() * 4) as nat;
    assert(rc_chunks.flatten().len() == n);
    assert(rem_chunk.len() == n);
    // b2 in compute_pure = (b1 + rem_chunk.len() * a) % MOD = (b + main_len * a) % MOD = b_pre.
    let b2: nat = (b1 + rem_chunk.len() * a) % adler_mod();
    let b_pre: nat = (b + n * a) % adler_mod();
    assert(b1 == b);
    assert(rem_chunk.len() == n);
    assert(b2 == b_pre);
    // compute_pure's combine uses (av3, bv3) = (vec_mod(av2), vec_mod(bv2)) and b2.
    // inner_combine_trailing_from_zero's combine uses the same.
    let av3 = vec_mod(av2);
    let bv3 = vec_mod(bv2);
    let (a4, b4) = combine(a, b2, av3, bv3);
    let (a5, b5) = trailing_loop((a4, b4), remainder);
    let r = trailing_loop((a, b), rc_chunks.flatten() + remainder);
    assert(a5 % adler_mod() == r.0 % adler_mod());
    assert(b5 % adler_mod() == r.1 % adler_mod());
    // r == trailing_loop((a, b), raw).
    assert(rc_chunks.flatten() + remainder =~= raw);
    let tl = trailing_loop((a, b), raw);
    assert(r == tl);
    // adler_run = trailing_loop % MOD given init < MOD.
    adler_run_eq_trailing_loop_mod_of_lt((a, b), raw);
    let ar = adler_run((a, b), raw);
    assert(ar.0 == tl.0 % adler_mod());
    assert(ar.1 == tl.1 % adler_mod());
    // adler_spec((a,b), bytes) == adler_run((a,b), raw).
    assert(adler_spec((a, b), bytes) == ar);
    // compute_pure((a,b), bytes) == (a5 % MOD, b5 % MOD).
    let cp = compute_pure((a, b), bytes);
    assert(cp == (a5 % adler_mod(), b5 % adler_mod()));
    // (a5 % MOD, b5 % MOD) == (tl.0 % MOD, tl.1 % MOD) == ar.
    assert(a5 % adler_mod() == tl.0 % adler_mod());
    assert(b5 % adler_mod() == tl.1 % adler_mod());
    // Need extra: (a5 % MOD) % MOD == a5 % MOD (mod-idempotence)
    assert((a5 % adler_mod()) % adler_mod() == a5 % adler_mod()) by (nonlinear_arith)
        requires adler_mod() > 0,;
    assert((b5 % adler_mod()) % adler_mod() == b5 % adler_mod()) by (nonlinear_arith)
        requires adler_mod() > 0,;
    assert(cp.0 == ar.0);
    assert(cp.1 == ar.1);
}

/// **Theorem 2 (full).** `compute_pure` agrees with `adler_spec`.
/// (Lean: `compute_pure_eq_spec`.)
pub proof fn compute_pure_eq_spec(init: (nat, nat), bytes: Seq<u8>)
    requires init.0 < adler_mod(), init.1 < adler_mod(),
    ensures compute_pure(init, bytes) == adler_spec(init, bytes),
{
    let m = adler_mod();
    let cs = chunk_size();
    let (a, b) = init;
    let raw: Seq<nat> = bytes.map_values(|x: u8| x as nat);
    let trail_len = raw.len() % 4;
    let main_len = (raw.len() - trail_len) as nat;
    let main_bytes = raw.take(main_len as int);
    let remainder = raw.skip(main_len as int);
    let chunk_rem = main_len % cs;
    let chunked_len = (main_len - chunk_rem) as nat;
    let chunked = main_bytes.take(chunked_len as int);
    let rem_chunk = main_bytes.skip(chunked_len as int);
    let outer_chunks = chunks_of(chunked, cs);
    let av0 = Seq::new(4, |i: int| 0nat);
    let bv0 = Seq::new(4, |i: int| 0nat);
    // Divisibility facts.
    assert(main_len % 4 == 0) by (nonlinear_arith)
        requires main_len == raw.len() - raw.len() % 4,;
    assert(cs % 4 == 0) by (nonlinear_arith) requires cs == 5552 * 4,;
    // chunk_rem <= main_len (mod is bounded by dividend)
    lemma_mod_bound(main_len as int, cs as int);
    assert(chunk_rem <= main_len) by (nonlinear_arith)
        requires
            chunk_rem == main_len % cs,
            chunk_rem < cs,
            cs > 0,
    ;
    // chunked_len = main_len - chunk_rem (as nat — non-negative).
    assert(chunked_len + chunk_rem == main_len);
    assert(chunked_len <= main_len);
    assert(chunked_len <= main_bytes.len());
    assert(chunked.len() == chunked_len);
    assert(chunked_len % cs == 0) by (nonlinear_arith)
        requires
            chunked_len + chunk_rem == main_len,
            chunk_rem == main_len % cs,
            cs > 0,
    ;
    // chunked_len % 4 == 0: chunked_len is a multiple of cs (== 5552*4), so divisible by 4.
    assert(chunked_len == (chunked_len / cs) * cs) by (nonlinear_arith)
        requires chunked_len % cs == 0, cs > 0,;
    let k = chunked_len / cs;
    assert(chunked_len == k * cs);
    assert(k * cs == k * 5552 * 4) by (nonlinear_arith) requires cs == 5552 * 4,;
    assert(chunked_len == k * 5552 * 4);
    assert(chunked_len % 4 == 0) by (nonlinear_arith)
        requires chunked_len == k * 5552 * 4,;
    assert(rem_chunk.len() == main_len - chunked_len);
    assert(rem_chunk.len() % 4 == 0) by (nonlinear_arith)
        requires
            rem_chunk.len() == main_len - chunked_len,
            chunked_len % 4 == 0,
            main_len % 4 == 0,
    ;
    assert(main_bytes.len() == main_len);
    // chunks_of(chunked, cs) properties:
    chunks_of_chunks_len(chunked, cs);
    chunks_of_flatten(chunked, cs);
    assert(outer_chunks.flatten() == chunked);
    // Outer loop result.
    outer_loop_len4(a, (b, av0, bv0), outer_chunks);
    let (b1, av1, bv1) = outer_loop(a, (b, av0, bv0), outer_chunks);
    assert(av1.len() == 4 && bv1.len() == 4);
    outer_loop_collapse(a, outer_chunks, b, av0, bv0);
    let inner_outer = inner_loop((av0, bv0), chunked);
    assert(b1 % m == (b + outer_chunks.len() * cs * a) % m);
    assert(forall|i: int| 0 <= i < 4 ==> av1[i] % m == inner_outer.0[i] % m);
    assert(forall|i: int| 0 <= i < 4 ==> bv1[i] % m == inner_outer.1[i] % m);
    // outer_chunks.len() * cs == chunked.len() == chunked_len
    flatten_length_of_all_len4_cs(outer_chunks);
    assert(chunked.len() == cs * outer_chunks.len());
    assert(outer_chunks.len() * cs == chunked_len) by (nonlinear_arith)
        requires chunked.len() == cs * outer_chunks.len(), chunked.len() == chunked_len,;
    // inner_outer has length-4 vectors:
    inner_loop_len4((av0, bv0), chunked);
    assert(inner_outer.0.len() == 4);
    assert(inner_outer.1.len() == 4);
    // inner_loop on rem_chunk starting from (av1, bv1):
    inner_loop_len4((av1, bv1), rem_chunk);
    let (av2, bv2) = inner_loop((av1, bv1), rem_chunk);
    inner_loop_len4(inner_outer, rem_chunk);
    let inner_full = inner_loop(inner_outer, rem_chunk);
    // By inner_loop_mod_eq: (av2, bv2) ≡ inner_full (mod MOD componentwise)
    inner_loop_mod_eq(av1, inner_outer.0, bv1, inner_outer.1, rem_chunk);
    assert(forall|i: int| 0 <= i < 4 ==> av2[i] % m == inner_full.0[i] % m);
    assert(forall|i: int| 0 <= i < 4 ==> bv2[i] % m == inner_full.1[i] % m);
    // inner_full = inner_loop(inner_outer, rem_chunk) = inner_loop((av0, bv0), chunked + rem_chunk)
    //            = inner_loop((av0, bv0), main_bytes)  (since chunked + rem_chunk == main_bytes)
    inner_loop_append((av0, bv0), chunked, rem_chunk);
    assert(chunked + rem_chunk =~= main_bytes) by {
        // main_bytes = chunked + rem_chunk by definition (take chunked_len; skip chunked_len)
        assert(main_bytes.take(chunked_len as int) + main_bytes.skip(chunked_len as int) =~= main_bytes);
    }
    let inner_main = inner_loop((av0, bv0), main_bytes);
    assert(inner_full == inner_main);
    // Now apply inner_combine_trailing_from_zero to chunks_of(main_bytes, 4) with trailing = remainder.
    let main_chunks = chunks_of(main_bytes, 4);
    chunks_of_chunks_len(main_bytes, 4);
    chunks_of_flatten(main_bytes, 4);
    assert(main_chunks.flatten() == main_bytes);
    inner_loop_chunks_eq_flat((av0, bv0), main_chunks);
    let inner_main_chunks = inner_loop_chunks((av0, bv0), main_chunks);
    assert(inner_main_chunks == inner_main);
    inner_combine_trailing_from_zero(a, b, main_chunks, remainder);
    // Result: with n = main_chunks.len() * 4 = main_bytes.len() = main_len,
    //   b_pre = (b + n * a) % m = (b + main_len * a) % m
    //   (a_post, b_post) = combine(a, b_pre, vec_mod(inner_main_chunks.0), vec_mod(inner_main_chunks.1))
    //   (a_final, b_final) = trailing_loop((a_post, b_post), remainder)
    //   (a_final, b_final) ≡ trailing_loop((a, b), main_bytes + remainder) = trailing_loop((a, b), raw)  (mod m)
    flatten_length_of_all_len4(main_chunks);
    let n_lemma: nat = (main_chunks.len() * 4) as nat;
    assert(main_chunks.flatten().len() == n_lemma);
    assert(main_chunks.flatten().len() == main_len);
    assert(n_lemma == main_len);
    let b_pre_lemma: nat = (b + n_lemma * a) % m;
    let av_m_lemma = vec_mod(inner_main_chunks.0);
    let bv_m_lemma = vec_mod(inner_main_chunks.1);
    let (a_post_lem, b_post_lem) = combine(a, b_pre_lemma, av_m_lemma, bv_m_lemma);
    let (a_final_lem, b_final_lem) = trailing_loop((a_post_lem, b_post_lem), remainder);
    // Now compare with compute_pure's actual values.
    let av3 = vec_mod(av2);
    let bv3 = vec_mod(bv2);
    let b2: nat = (b1 + rem_chunk.len() * a) % m;
    let (a4, b4) = combine(a, b2, av3, bv3);
    let (a5, b5) = trailing_loop((a4, b4), remainder);
    // av3, bv3 (from vec_mod(av2/bv2)) ≡ av_m_lemma, bv_m_lemma (vec_mod(inner_main_chunks.{0,1})) mod m.
    assert(forall|i: int| 0 <= i < 4 ==> av3[i] == av2[i] % m);
    assert(forall|i: int| 0 <= i < 4 ==> av_m_lemma[i] == inner_main_chunks.0[i] % m);
    assert(av2[0] % m == inner_full.0[0] % m);
    assert(inner_full.0 == inner_main_chunks.0);
    // Therefore av3[i] % m == av_m_lemma[i] % m, hence av3 vs av_m_lemma differ by 0 mod MOD.
    assert forall|i: int| 0 <= i < 4 implies av3[i] % m == av_m_lemma[i] % m by {
        assert(av3[i] == av2[i] % m);
        assert(av_m_lemma[i] == inner_main_chunks.0[i] % m);
        assert(av2[i] % m == inner_full.0[i] % m);
        assert(inner_full.0[i] == inner_main_chunks.0[i]);
        assert((av2[i] % m) % m == av2[i] % m) by (nonlinear_arith) requires m > 0,;
        assert((inner_main_chunks.0[i] % m) % m == inner_main_chunks.0[i] % m)
            by (nonlinear_arith) requires m > 0,;
    }
    assert forall|i: int| 0 <= i < 4 implies bv3[i] % m == bv_m_lemma[i] % m by {
        assert(bv3[i] == bv2[i] % m);
        assert(bv_m_lemma[i] == inner_main_chunks.1[i] % m);
        assert(bv2[i] % m == inner_full.1[i] % m);
        assert(inner_full.1[i] == inner_main_chunks.1[i]);
        assert((bv2[i] % m) % m == bv2[i] % m) by (nonlinear_arith) requires m > 0,;
        assert((inner_main_chunks.1[i] % m) % m == inner_main_chunks.1[i] % m)
            by (nonlinear_arith) requires m > 0,;
    }
    // b2 ≡ b_pre_lemma (mod m).
    //   b2 = (b1 + rem_chunk.len()*a) % m  with b1 ≡ b + outer.len*cs*a (mod m), outer.len*cs == chunked_len
    //   b_pre_lemma = (b + main_len*a) % m where main_len = chunked_len + rem_chunk.len()
    //   ⇒ b2 ≡ b_pre_lemma (mod m)
    assert(rem_chunk.len() == main_len - chunked_len);
    assert(main_len == chunked_len + rem_chunk.len());
    assert(b1 % m == (b + chunked_len * a) % m) by {
        assert(outer_chunks.len() * cs * a == chunked_len * a) by (nonlinear_arith)
            requires outer_chunks.len() * cs == chunked_len,;
    }
    // b2 = (b1 + rem_chunk.len()*a) % m  ≡  ((b1%m) + rem_chunk.len()*a) % m (by lemma_mod_add_eq_helper)
    //    ≡ ((b + chunked_len*a) % m + rem_chunk.len()*a) % m
    //    ≡ (b + chunked_len*a + rem_chunk.len()*a) % m  (by lemma_mod_add_eq_helper)
    //    == (b + (chunked_len + rem_chunk.len())*a) % m == (b + main_len*a) % m == b_pre_lemma
    assert(b2 == (b1 + rem_chunk.len() * a) % m);
    lemma_mod_add_eq_helper(b1, rem_chunk.len() * a, m);
    assert(((b1 % m) + rem_chunk.len() * a) % m == b2);
    // We have b1 % m == (b + chunked_len*a) % m
    assert(((b + chunked_len * a) % m + rem_chunk.len() * a) % m == b2) by {
        let s1 = b1 % m;
        let s2 = (b + chunked_len * a) % m;
        assert(s1 == s2);
    }
    lemma_mod_add_eq_helper(b + chunked_len * a, rem_chunk.len() * a, m);
    assert((b + chunked_len * a + rem_chunk.len() * a) % m == b2);
    assert(chunked_len * a + rem_chunk.len() * a == (chunked_len + rem_chunk.len()) * a)
        by (nonlinear_arith);
    assert(b + chunked_len * a + rem_chunk.len() * a == b + main_len * a);
    assert(b_pre_lemma == (b + main_len * a) % m);
    assert(b_pre_lemma == (b + n_lemma * a) % m);
    assert(n_lemma == main_len);
    assert(b2 == b_pre_lemma);
    // Now apply combine_b_correct twice to get b4 and b_post_lem both ≡ (b_input + w) (mod m).
    // But more directly: since b2 == b_pre_lemma exactly, and the vec_mod values are componentwise
    // mod-eq, combine.1 % m is determined by inputs mod m.
    //
    // Hmm, the combine function returns specific values, not mod values. We need to relate
    // combine(a, b2, av3, bv3) to combine(a, b_pre_lemma, av_m_lemma, bv_m_lemma).
    //
    // Strategy: apply combine_b_correct on both with the same w (= ws(main_bytes)).
    // - combine(a, b2, av3, bv3).1 % m == (b2 + w) % m
    // - combine(a, b_pre_lemma, av_m_lemma, bv_m_lemma).1 % m == (b_pre_lemma + w) % m
    // - Since b2 == b_pre_lemma, these are equal.
    let w = weighted_sum(main_bytes);
    // Need preconditions for combine_b_correct on (av3, bv3) and on (av_m_lemma, bv_m_lemma).
    // The h_id_mod_helper-style identity: with av_m, bv_m from vec_mod of inner_loop result.
    // For (av3, bv3): apply combine_b_correct via the analog of inner_combine_from_zero.
    inner_combine_from_zero(a, b, main_chunks);
    // This gives combine(a, b_pre_lemma, av_m_lemma, bv_m_lemma).1 % m == trailing_loop((a, b), main_bytes).1 % m
    // = (b + main_bytes.len()*a + weighted_sum(main_bytes)) % m  (by trailing_loop_snd)
    trailing_loop_snd((a, b), main_bytes);
    let tlm = trailing_loop((a, b), main_bytes);
    assert(tlm.1 == b + main_bytes.len() * a + w);
    // The corresponding result for (av3, bv3): use that (av3, bv3) ≡ (av_m_lemma, bv_m_lemma) mod m
    // and that combine ensures depend only on the mod values for the b output (via combine_b_correct).
    //
    // Actually, the cleanest path: prove combine(...).1 % m == (b_input + w) % m for both, then equate.
    // This requires showing the h_id_mod precondition for both.
    //
    // For (av_m_lemma, bv_m_lemma) the precondition holds (proved by inner_combine_from_zero internally).
    // For (av3, bv3): essentially the same — let me just use the existing inner_combine_from_zero
    // structure but for our compute_pure's av3, bv3. Actually since they're mod-equivalent to
    // av_m_lemma, bv_m_lemma, the modular hypothesis holds equally.
    //
    // Easier path: directly invoke combine_b_correct with our av3, bv3.
    // h_id_mod: (4 * sum(bv3)) % m == (w + 1*av3[1] + 2*av3[2] + 3*av3[3]) % m
    // Since (av3, bv3) ≡ (av_m_lemma, bv_m_lemma) mod m, and the latter satisfies the h_id_mod
    // (proved in inner_combine_from_zero's reasoning).
    // av3, bv3 are vec_mod of av2, bv2 — values are already < m.
    assert(forall|i: int| 0 <= i < 4 ==> av3[i] < m) by {
        assert forall|i: int| 0 <= i < 4 implies av3[i] < m by {
            assert(av3[i] == av2[i] % m);
            lemma_mod_bound(av2[i] as int, m as int);
        }
    }
    assert(forall|i: int| 0 <= i < 4 ==> bv3[i] < m) by {
        assert forall|i: int| 0 <= i < 4 implies bv3[i] < m by {
            assert(bv3[i] == bv2[i] % m);
            lemma_mod_bound(bv2[i] as int, m as int);
        }
    }
    // Bridge: av3[i] == inner_main_chunks.0[i] % m (since av3[i] < m and av3[i] % m == inner_main_chunks.0[i] % m).
    assert forall|i: int| 0 <= i < 4 implies av3[i] == inner_main_chunks.0[i] % m by {
        assert(av3[i] < m);
        assert(av3[i] % m == inner_main_chunks.0[i] % m);
        assert(av3[i] % m == av3[i]) by (nonlinear_arith) requires av3[i] < m, m > 0,;
    }
    assert forall|i: int| 0 <= i < 4 implies bv3[i] == inner_main_chunks.1[i] % m by {
        assert(bv3[i] < m);
        assert(bv3[i] % m == inner_main_chunks.1[i] % m);
        assert(bv3[i] % m == bv3[i]) by (nonlinear_arith) requires bv3[i] < m, m > 0,;
    }
    h_id_mod_helper_via_inner_main(main_chunks, av3, bv3, w);
    // h_id_mod precondition for combine_b_correct on (av3, bv3) is now in scope.
    // av3[i] < m needed for combine_b_correct:
    assert forall|i: int| 0 <= i < 4 implies av3[i] < m by {
        assert(av3[i] == av2[i] % m);
        lemma_mod_bound(av2[i] as int, m as int);
    }
    combine_b_correct(a, b2, w, av3, bv3);
    // b4 % m == (b2 + w) % m
    assert(b4 % m == (b2 + w) % m);
    // Similarly for b_post_lem (already established by inner_combine_from_zero).
    assert(b_post_lem % m == (b_pre_lemma + w) % m);
    // Since b2 == b_pre_lemma, b4 % m == b_post_lem % m.
    assert(b4 % m == b_post_lem % m);
    // For a4 (and a_post_lem): combine.0 = a + sum_i av[i].
    let a_sum_3 = a + av3[0] + av3[1] + av3[2] + av3[3];
    let a_sum_lem = a + av_m_lemma[0] + av_m_lemma[1] + av_m_lemma[2] + av_m_lemma[3];
    assert(a4 == a_sum_3);
    assert(a_post_lem == a_sum_lem);
    // a4 % m == a_post_lem % m via componentwise mod-eq.
    sum_mod_chain(a, av3[0], av3[1], av3[2], av3[3], m);
    sum_mod_chain(a, av_m_lemma[0], av_m_lemma[1], av_m_lemma[2], av_m_lemma[3], m);
    // After the two sum_mod_chain calls:
    //   a_sum_3 % m == (a + av3[0]%m + av3[1]%m + av3[2]%m + av3[3]%m) % m
    //   a_sum_lem % m == (a + av_m_lemma[0]%m + ... ) % m
    // av3[i] % m == av_m_lemma[i] % m, so the RHSes are equal.
    assert(a_sum_3 % m == a_sum_lem % m);
    assert(a4 % m == a_post_lem % m);
    // Now trailing_loop((a4, b4), remainder) ≡ trailing_loop((a_post_lem, b_post_lem), remainder) (mod m) via trailing_loop_mod_eq.
    trailing_loop_mod_eq((a4, b4), (a_post_lem, b_post_lem), remainder);
    assert(a5 % m == a_final_lem % m);
    assert(b5 % m == b_final_lem % m);
    // From inner_combine_trailing_from_zero:
    //   a_final_lem % m == trailing_loop((a, b), main_chunks.flatten() + remainder).0 % m
    //                   == trailing_loop((a, b), raw).0 % m  (since main_chunks.flatten() == main_bytes, main_bytes + remainder == raw)
    assert(main_chunks.flatten() == main_bytes);
    assert(main_bytes + remainder =~= raw);
    assert(main_chunks.flatten() + remainder =~= raw);
    let tr = trailing_loop((a, b), raw);
    assert(a_final_lem % m == tr.0 % m);
    assert(b_final_lem % m == tr.1 % m);
    assert(a5 % m == tr.0 % m);
    assert(b5 % m == tr.1 % m);
    // adler_run((a, b), raw) ≡ trailing_loop((a, b), raw) % m
    adler_run_eq_trailing_loop_mod_of_lt((a, b), raw);
    let ar = adler_run((a, b), raw);
    assert(ar.0 == tr.0 % m);
    assert(ar.1 == tr.1 % m);
    // compute_pure result = (a5 % m, b5 % m).
    let cp = compute_pure((a, b), bytes);
    assert(cp == (a5 % m, b5 % m));
    // adler_spec((a, b), bytes) == ar
    assert(adler_spec((a, b), bytes) == ar);
    // Connect:
    assert((a5 % m) % m == a5 % m) by (nonlinear_arith) requires m > 0,;
    assert((b5 % m) % m == b5 % m) by (nonlinear_arith) requires m > 0,;
    assert(cp.0 == ar.0);
    assert(cp.1 == ar.1);
}

/// Helper: h_id_mod precondition for combine_b_correct, given the chunks-version
/// inner loop on main_chunks (chunks_of(main_bytes, 4)).
proof fn h_id_mod_helper_via_inner_main(
    main_chunks: Seq<Seq<nat>>, av3: Seq<nat>, bv3: Seq<nat>, w: nat
)
    requires
        forall|c: Seq<nat>| main_chunks.contains(c) ==> c.len() == 4,
        av3.len() == 4, bv3.len() == 4,
        w == weighted_sum(main_chunks.flatten()),
        ({
            let av0 = Seq::new(4, |i: int| 0nat);
            let bv0 = Seq::new(4, |i: int| 0nat);
            let (av, bv) = inner_loop_chunks((av0, bv0), main_chunks);
            (forall|i: int| 0 <= i < 4 ==> av3[i] == av[i] % adler_mod())
            && (forall|i: int| 0 <= i < 4 ==> bv3[i] == bv[i] % adler_mod())
        }),
    ensures
        (4 * (bv3[0] + bv3[1] + bv3[2] + bv3[3])) % adler_mod()
            == (w + 1 * av3[1] + 2 * av3[2] + 3 * av3[3]) % adler_mod(),
{
    let m = adler_mod();
    let av0 = Seq::new(4, |i: int| 0nat);
    let bv0 = Seq::new(4, |i: int| 0nat);
    inner_loop_chunks_len4((av0, bv0), main_chunks);
    let (av, bv) = inner_loop_chunks((av0, bv0), main_chunks);
    // Existing av/bv ≡ av3/bv3 (mod m). Apply heart lemma + helpers as in inner_combine_from_zero.
    inner_loop_zero_init(main_chunks, 0);
    inner_loop_zero_init(main_chunks, 1);
    inner_loop_zero_init(main_chunks, 2);
    inner_loop_zero_init(main_chunks, 3);
    let la_0 = seq_sum(lane(main_chunks, 0));
    let la_1 = seq_sum(lane(main_chunks, 1));
    let la_2 = seq_sum(lane(main_chunks, 2));
    let la_3 = seq_sum(lane(main_chunks, 3));
    let lw_0 = weighted_sum(lane(main_chunks, 0));
    let lw_1 = weighted_sum(lane(main_chunks, 1));
    let lw_2 = weighted_sum(lane(main_chunks, 2));
    let lw_3 = weighted_sum(lane(main_chunks, 3));
    assert(av[0] == la_0 && av[1] == la_1 && av[2] == la_2 && av[3] == la_3);
    assert(bv[0] == lw_0 && bv[1] == lw_1 && bv[2] == lw_2 && bv[3] == lw_3);
    flat_weighted_sum_eq_lanes(main_chunks);
    assert(w + 1 * la_1 + 2 * la_2 + 3 * la_3 == 4 * (lw_0 + lw_1 + lw_2 + lw_3));
    // Now we have the unmodded identity. Use it to derive the modular identity.
    //   (4 * (bv[0] + bv[1] + bv[2] + bv[3])) % m  == (w + 1*av[1] + 2*av[2] + 3*av[3]) % m
    // since av[i] == la_i, bv[i] == lw_i, the equation above is exact.
    assert((4 * (bv[0] + bv[1] + bv[2] + bv[3])) % m
            == (w + 1 * av[1] + 2 * av[2] + 3 * av[3]) % m) by {
        assert(4 * (bv[0] + bv[1] + bv[2] + bv[3]) == w + 1 * av[1] + 2 * av[2] + 3 * av[3]);
    }
    // Now translate to av3/bv3 via the componentwise mod equality.
    // (4 * (bv3[0] + bv3[1] + bv3[2] + bv3[3])) % m  vs  (4 * (bv[0] + bv[1] + bv[2] + bv[3])) % m
    // Use the same chain as h_id_mod_helper.
    h_id_mod_helper(av3, bv3, av, bv, lw_0, lw_1, lw_2, lw_3, la_1, la_2, la_3, w);
}

// ============================================================================
// End of `spec.rs`.
//
// - Theorem 2 (`compute_pure_eq_spec`) is proved above.
// - Theorem 1 (`compute` matches `compute_pure`) lives in `crate::algo` —
//   it uses the closed-spec wrappers `outer_state_at`, `inner_state_at`,
//   `trailing_state_at` defined above to thread spec state through
//   `compute`'s loops.
// - Composing both in `algo::compute`'s ensures gives the bottom-line
//   `(final(self).a, final(self).b) == adler_spec((old.a, old.b), bytes@)`.
// ============================================================================

} // verus!
