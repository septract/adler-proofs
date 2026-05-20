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
