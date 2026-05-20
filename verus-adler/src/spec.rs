//! Adler-32 specification — the byte-at-a-time mod-MOD formula.
//!
//! This mirrors `adler32_spec` in `proofs/Adler/Correctness.lean`:
//! state `(a, b) : Nat × Nat`, step
//! ```text
//!   a := (a + byte) % MOD
//!   b := (b + a)    % MOD
//! ```
//! starting from `(self.a, self.b)`.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_mod_bound, lemma_add_mod_noop, lemma_mod_adds};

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

/// Helper: weighted_sum of (singleton + lane(rest, i)).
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

// TODO Milestone 3: the two theorems below are unproven. We deliberately
// do *not* declare them with `#[verifier::external_body]` (which would silently
// assume them) — instead, they're documented here so the proof scaffolding
// is visible and the gap is clear.
//
// ## Theorem 1 (refinement): `compute` produces what `compute_pure` says.
//
//   `(self.a, self.b) == compute_pure((old(self).a, old(self).b), bytes@)`
//   when `old(self).wf()`.
//
// Strategy: introduce a ghost variable mirroring each phase of `compute_pure`
// (post-outer-loop, post-remainder, post-vec_mod, post-combine, post-trailing),
// and assert equality after each section of `compute`. ~150-250 lines of
// invariants in `compute`, modeled after Lean's `compute_refines_compute_pure`.
//
// ## Theorem 2 (algebraic equivalence): `compute_pure == adler_spec`.
//
//   `compute_pure(init, bytes) == adler_spec(init, bytes)`
//   when `init.0 < adler_mod() && init.1 < adler_mod()`.
//
// This is the algebraic content. Proof chain (each item ≈ 30-80 lines of Verus):
//   1. `adler_run_eq_imp_mod` (Lean line 209+): `adler_run` equals the no-mod
//      imperative loop, reduced mod MOD componentwise.
//   2. `inner_loop_lane_eq` (Lean 300+): vectorized inner loop's lane sums.
//   3. `flat_weighted_sum_eq_lanes` (Lean 393+): the vector→scalar combination
//      identity — the heart of the proof.
//   4. `combine_b_correct` (Lean 499+): the per-lane adjustment formula
//      with the `(MOD - av[i]) * i` terms.
//   5. `outer_loop_collapse` (Lean 846+): chunked outer loop folds to the
//      byte-at-a-time spec modulo MOD.
//   6. `compute_pure_tail_correct` (Lean 749+): remainder + combine + scalar
//      tail.
//   7. Assembly into `compute_pure_eq_spec`.
//
// Each of these has an analog in `proofs/Adler/Correctness.lean` with a
// fully-developed Lean proof; porting to Verus is mechanical-but-voluminous.

} // verus!
