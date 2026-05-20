//! Near-line-for-line port of `deps/adler/src/algo.rs`, carrying the proof
//! that `Adler32::compute` is panic-free and matches the byte-at-a-time
//! Adler-32 spec from `crate::spec`.
//!
//! The original file is preserved untouched in `deps/adler/src/algo.rs` —
//! diff against it to see precisely what changed. Each surface deviation is
//! marked inline with a `// DEVIATION:` comment. The deviations are
//! mechanical (e.g. operator-overload traits → inherent methods, iterator-
//! based for-loops → indexed for-loops); they're tabulated in the README.
//!
//! ## Proof structure inside `compute`
//!
//! The function body proves two layered correctness properties simultaneously
//! via loop invariants:
//!
//! - **Panic freedom**: every `+`/`*`/`%`/`[]` discharges its overflow / bounds
//!   check. The tight spot is the inner accumulator loop, where `b_vec[j]`
//!   reaches `MOD + bj·MOD + 255·bj·(bj+1)/2` ≤ ~4.29 G against `u32::MAX`.
//! - **Theorem 1 (refinement)**: `(self.a, self.b)` matches
//!   `spec::compute_pure((old.a, old.b), bytes@)` at exit. Tracked via ghost
//!   variables `outer_state_at(ci)` / `inner_state_at(bj)` /
//!   `trailing_state_at(i - n_aligned)` — closed spec wrappers from
//!   `crate::spec` whose zero/step/full unfold lemmas advance the spec state
//!   one loop-body at a time.
//!
//! Composing Theorem 1 with `spec::compute_pure_eq_spec` (Theorem 2) yields
//! the bottom-line `(self.a, self.b) == adler_spec(...)` ensures clause.
//!
//! The function carries three verifier attributes:
//! - `rlimit(600)` — bumps the SMT resource budget.
//! - `spinoff_prover` — splits each loop into its own SMT query.
//! - `loop_isolation(false)` — lets loop bodies see function-level ghost-var
//!   definitions, which is required for the spec invariants.

use crate::Adler32;
use crate::spec::{
    // Constants and base specs that appear in `compute`'s contract and proof.
    adler_mod, adler_spec, chunk_size, chunks_of,
    // Pure model — referenced by Theorem-1 invariants and the final composition.
    compute_pure, compute_pure_eq_spec,
    inner_loop, outer_loop, trailing_loop, combine, vec_mod,
    // Length / structural lemmas on `chunks_of` and `inner_loop`.
    chunks_of_chunks_len, chunks_of_index, chunks_of_len, inner_loop_len4,
    // Closed spec wrappers for ghost-state tracking (with their unfold lemmas).
    outer_state_at, outer_state_at_full, outer_state_at_step, outer_state_at_zero,
    inner_state_at, inner_state_at_full, inner_state_at_step, inner_state_at_zero,
    trailing_state_at, trailing_state_at_full, trailing_state_at_step,
    trailing_state_at_zero,
};
use vstd::arithmetic::div_mod::lemma_mod_bound;
use vstd::prelude::*;

verus! {

impl Adler32 {
    #[verifier::rlimit(600)]
    #[verifier::spinoff_prover]
    #[verifier::loop_isolation(false)]
    pub(crate) fn compute(&mut self, bytes: &[u8])
        requires old(self).wf(),
        ensures
            final(self).wf(),
            // Theorem 1: compute matches compute_pure.
            (final(self).a as nat, final(self).b as nat)
                == compute_pure((old(self).a as nat, old(self).b as nat), bytes@),
            // FULL CORRECTNESS: compute matches the byte-at-a-time adler_spec.
            // Follows from Theorem 1 + Theorem 2 (spec::compute_pure_eq_spec).
            (final(self).a as nat, final(self).b as nat)
                == adler_spec((old(self).a as nat, old(self).b as nat), bytes@),
    {
        // ----- Ghost: spec-side view of the input, matching compute_pure's let-chain -----
        let ghost a_init: nat = self.a as nat;
        let ghost b_init: nat = self.b as nat;
        let ghost raw: Seq<nat> = bytes@.map_values(|x: u8| x as nat);
        let ghost main_len_g: nat = (raw.len() - raw.len() % 4) as nat;
        let ghost chunk_rem_g: nat = main_len_g % chunk_size();
        let ghost chunked_len_g: nat = (main_len_g - chunk_rem_g) as nat;
        let ghost main_bytes_g: Seq<nat> = raw.take(main_len_g as int);
        let ghost remainder_g: Seq<nat> = raw.skip(main_len_g as int);
        let ghost chunked_g: Seq<nat> = main_bytes_g.take(chunked_len_g as int);
        let ghost rem_chunk_g: Seq<nat> = main_bytes_g.skip(chunked_len_g as int);
        let ghost outer_chunks_g: Seq<Seq<nat>> = chunks_of(chunked_g, chunk_size());
        let ghost av0_g: Seq<nat> = Seq::new(4, |i: int| 0nat);
        let ghost bv0_g: Seq<nat> = Seq::new(4, |i: int| 0nat);
        proof {
            // From `wf()`: initial lanes are reduced mod MOD.
            assert(a_init < adler_mod());
            assert(b_init < adler_mod());
            // bytes@ and raw track the same length.
            assert(raw.len() == bytes.len());
        }
        // The basic algorithm is, for every byte:
        //   a = (a + byte) % MOD
        //   b = (b + a) % MOD
        // where MOD = 65521.
        //
        // For efficiency, we can defer the `% MOD` operations as long as neither a nor b overflows:
        // - Between calls to `write`, we ensure that a and b are always in range 0..MOD.
        // - We use 32-bit arithmetic in this function.
        // - Therefore, a and b must not increase by more than 2^32-MOD without performing a `% MOD`
        //   operation.
        //
        // According to Wikipedia, b is calculated as follows for non-incremental checksumming:
        //   b = n×D1 + (n−1)×D2 + (n−2)×D3 + ... + Dn + n*1 (mod 65521)
        // Where n is the number of bytes and Di is the i-th Byte. We need to change this to account
        // for the previous values of a and b, as well as treat every input Byte as being 255:
        //   b_inc = n×255 + (n-1)×255 + ... + 255 + n*65520
        // Or in other words:
        //   b_inc = n*65520 + n(n+1)/2*255
        // The max chunk size is thus the largest value of n so that b_inc <= 2^32-65521.
        //   2^32-65521 = n*65520 + n(n+1)/2*255
        // Plugging this into an equation solver since I can't math gives n = 5552.18..., so 5552.
        //
        // On top of the optimization outlined above, the algorithm can also be parallelized with a
        // bit more work:
        //
        // Note that b is a linear combination of a vector of input bytes (D1, ..., Dn).
        //
        // If we fix some value k<N and rewrite indices 1, ..., N as
        //
        //   1_1, 1_2, ..., 1_k, 2_1, ..., 2_k, ..., (N/k)_k,
        //
        // then we can express a and b in terms of sums of smaller sequences kb and ka:
        //
        //   ka(j) := D1_j + D2_j + ... + D(N/k)_j where j <= k
        //   kb(j) := (N/k)*D1_j + (N/k-1)*D2_j + ... + D(N/k)_j where j <= k
        //
        //  a = ka(1) + ka(2) + ... + ka(k) + 1
        //  b = k*(kb(1) + kb(2) + ... + kb(k)) - 1*ka(2) - ...  - (k-1)*ka(k) + N
        //
        // We use this insight to unroll the main loop and process k=4 bytes at a time.
        // The resulting code is highly amenable to SIMD acceleration, although the immediate speedups
        // stem from increased pipeline parallelism rather than auto-vectorization.
        //
        // This technique is described in-depth (here:)[https://software.intel.com/content/www/us/\
        // en/develop/articles/fast-computation-of-fletcher-checksums.html]

        // =====================================================================
        // Phase A — initialization. Lift the u16 state into u32 accumulators
        // and zero out the U32X4 lanes.
        // =====================================================================
        const MOD: u32 = 65521;
        const CHUNK_SIZE: usize = 5552 * 4;

        let mut a = u32::from(self.a);
        let mut b = u32::from(self.b);
        let mut a_vec = U32X4([0; 4]);
        let mut b_vec = a_vec;

        // DEVIATION: the original uses
        //     let (bytes, remainder) = bytes.split_at(bytes.len() - bytes.len() % 4);
        //     let (chunked_bytes, remainder_chunk) = bytes.split_at(chunk_end);
        //     for chunk in chunked_bytes.chunks_exact(CHUNK_SIZE) { ... }
        //     for byte_vec in chunk.chunks_exact(4) { ... }
        // Verus doesn't yet support `slice::chunks_exact` (the iterator type is
        // not in vstd's specified surface). To match the algorithm exactly we
        // compute the same bounds explicitly and index into the original slice.
        // The control-flow shape (outer chunk loop, inner 4-byte loop, post-
        // chunk modular reduction, trailing remainder chunk, scalar tail) is
        // preserved 1:1.
        let n_aligned = bytes.len() - bytes.len() % 4;          // = original `bytes` after split
        proof {
            assert(CHUNK_SIZE > 0);
            assert(n_aligned % CHUNK_SIZE <= n_aligned) by (nonlinear_arith)
                requires CHUNK_SIZE > 0,;
        }
        let chunk_end = n_aligned - n_aligned % CHUNK_SIZE;     // # bytes in full chunks
        let n_chunks = chunk_end / CHUNK_SIZE;
        let n_inner_per_chunk: usize = CHUNK_SIZE / 4;          // = 5552

        // SPEC (proof addition): the identities below hold by the way the
        // *_end variables are constructed; we surface them so the loops can
        // use them as invariants.
        proof {
            assert(n_aligned <= bytes.len());
            assert(chunk_end <= n_aligned);
            assert(n_aligned % 4 == 0);
            assert(chunk_end % CHUNK_SIZE == 0) by (nonlinear_arith)
                requires chunk_end == n_aligned - n_aligned % CHUNK_SIZE, CHUNK_SIZE > 0;
            assert(n_chunks * CHUNK_SIZE == chunk_end) by (nonlinear_arith)
                requires
                    n_chunks == chunk_end / CHUNK_SIZE,
                    chunk_end % CHUNK_SIZE == 0,
                    CHUNK_SIZE > 0;
            // CHUNK_SIZE and n_inner_per_chunk are concrete after const folding.
            assert(CHUNK_SIZE == 22208usize);
            assert(n_inner_per_chunk == 5552usize);
            assert(CHUNK_SIZE == n_inner_per_chunk * 4) by (nonlinear_arith)
                requires CHUNK_SIZE == 22208, n_inner_per_chunk == 5552;
        }
        proof {
            // At entry: outer_state_at(.., 0) == (b_init, av0_g, bv0_g).
            outer_state_at_zero(a_init, b_init, av0_g, bv0_g, outer_chunks_g);
            assert(av0_g.len() == 4);
            assert(bv0_g.len() == 4);
        }

        // =====================================================================
        // Phase B — outer chunk loop. Each iteration processes CHUNK_SIZE bytes
        // through the inner accumulator + a deferred-mod reduction. The Theorem-1
        // invariant ties (b, a_vec, b_vec) to `outer_state_at(.., ci)`.
        // =====================================================================
        // iterate over CHUNK_SIZE bytes at a time
        for ci in 0..n_chunks
            invariant
                CHUNK_SIZE == 22208usize,
                CHUNK_SIZE == 5552 * 4,
                n_inner_per_chunk == 5552usize,
                CHUNK_SIZE == n_inner_per_chunk * 4,
                n_chunks * CHUNK_SIZE == chunk_end,
                chunk_end <= n_aligned,
                n_aligned <= bytes.len(),
                a <= 65535u32,                     // u16 view from self.a, unchanged here
                b <= 65535u32,                     // u16 view initially; < MOD after `b %= MOD`
                forall|j: int| 0 <= j < 4 ==> #[trigger] a_vec.0[j] < MOD,
                forall|j: int| 0 <= j < 4 ==> #[trigger] b_vec.0[j] < MOD,
                // Theorem 1 invariants.
                a as nat == a_init,
                b as nat == outer_state_at(a_init, b_init, av0_g, bv0_g, outer_chunks_g, ci as int).0,
                outer_state_at(a_init, b_init, av0_g, bv0_g, outer_chunks_g, ci as int).1.len() == 4,
                outer_state_at(a_init, b_init, av0_g, bv0_g, outer_chunks_g, ci as int).2.len() == 4,
                forall|j: int| 0 <= j < 4 ==>
                    #[trigger] a_vec.0[j] as nat
                        == outer_state_at(a_init, b_init, av0_g, bv0_g, outer_chunks_g, ci as int).1[j],
                forall|j: int| 0 <= j < 4 ==>
                    #[trigger] b_vec.0[j] as nat
                        == outer_state_at(a_init, b_init, av0_g, bv0_g, outer_chunks_g, ci as int).2[j],
        {
            // SPEC: ci * CHUNK_SIZE < n_chunks * CHUNK_SIZE = chunk_end ≤ bytes.len().
            // Verus needs nonlinear arith to chain `ci < n_chunks` to `ci * K < n_chunks * K`.
            assert(ci * CHUNK_SIZE <= chunk_end) by (nonlinear_arith)
                requires
                    ci < n_chunks,
                    n_chunks * CHUNK_SIZE == chunk_end,
            ;
            let chunk_base = ci * CHUNK_SIZE;
            assert((n_chunks - ci) * CHUNK_SIZE == n_chunks * CHUNK_SIZE - ci * CHUNK_SIZE) by (nonlinear_arith);
            assert(chunk_base + CHUNK_SIZE <= chunk_end);
            // Ghost: capture the spec inputs for this outer iteration's inner loop.
            let ghost outer_state_ci = outer_state_at(a_init, b_init, av0_g, bv0_g,
                                                       outer_chunks_g, ci as int);
            let ghost av_in_ci: Seq<nat> = outer_state_ci.1;
            let ghost bv_in_ci: Seq<nat> = outer_state_ci.2;
            proof {
                // Establish outer_chunks_g.len() == n_chunks so we can index ci.
                lemma_mod_bound(main_len_g as int, chunk_size() as int);
                assert(chunk_rem_g <= main_len_g) by (nonlinear_arith)
                    requires chunk_rem_g == main_len_g % chunk_size(), chunk_size() > 0,;
                assert(chunked_g.len() == chunked_len_g);
                assert(chunked_len_g % chunk_size() == 0) by (nonlinear_arith)
                    requires
                        chunked_len_g + chunk_rem_g == main_len_g,
                        chunk_rem_g == main_len_g % chunk_size(),
                        chunk_size() > 0,
                ;
                chunks_of_len(chunked_g, chunk_size());
                assert(outer_chunks_g.len() == chunked_g.len() / chunk_size());
                assert(chunked_len_g == (n_chunks as nat) * (CHUNK_SIZE as nat))
                    by (nonlinear_arith)
                    requires
                        chunked_len_g == chunk_end as nat,
                        n_chunks * CHUNK_SIZE == chunk_end,
                ;
                assert(chunked_len_g / chunk_size() == n_chunks as nat) by (nonlinear_arith)
                    requires
                        chunked_len_g == (n_chunks as nat) * (CHUNK_SIZE as nat),
                        chunk_size() == CHUNK_SIZE as nat,
                        CHUNK_SIZE > 0,
                ;
                assert(outer_chunks_g.len() == n_chunks as nat);
                assert((ci as nat) < outer_chunks_g.len());
                // Before the inner loop: inner_state_at(.., 0) == (av_in_ci, bv_in_ci).
                inner_state_at_zero(av_in_ci, bv_in_ci, outer_chunks_g[ci as int]);
                assert(inner_state_at(av_in_ci, bv_in_ci,
                                       outer_chunks_g[ci as int], 0nat)
                       == (av_in_ci, bv_in_ci));
                assert(av_in_ci.len() == 4);
                assert(bv_in_ci.len() == 4);
            }
            for bj in 0..n_inner_per_chunk
                invariant
                    n_inner_per_chunk == 5552usize,
                    CHUNK_SIZE == n_inner_per_chunk * 4,
                    chunk_base + n_inner_per_chunk * 4 <= bytes.len(),
                    a <= 65535u32,
                    forall|j: int| 0 <= j < 4 ==>
                        #[trigger] a_vec.0[j] < MOD + bj * 255,
                    forall|j: int| 0 <= j < 4 ==>
                        #[trigger] b_vec.0[j]
                            < MOD + bj * (MOD as int) + 255 * bj * (bj + 1) / 2,
                    // Theorem 1 inner-loop invariants.
                    av_in_ci.len() == 4, bv_in_ci.len() == 4,
                    inner_state_at(av_in_ci, bv_in_ci, outer_chunks_g[ci as int], bj as nat).0.len() == 4,
                    inner_state_at(av_in_ci, bv_in_ci, outer_chunks_g[ci as int], bj as nat).1.len() == 4,
                    forall|j: int| 0 <= j < 4 ==>
                        #[trigger] a_vec.0[j] as nat
                            == inner_state_at(av_in_ci, bv_in_ci, outer_chunks_g[ci as int], bj as nat).0[j],
                    forall|j: int| 0 <= j < 4 ==>
                        #[trigger] b_vec.0[j] as nat
                            == inner_state_at(av_in_ci, bv_in_ci, outer_chunks_g[ci as int], bj as nat).1[j],
            {
                // Offset arithmetic: bj*4 + 4 ≤ n_inner_per_chunk*4 = CHUNK_SIZE.
                assert(bj * 4 + 4 <= n_inner_per_chunk * 4) by (nonlinear_arith)
                    requires
                        bj < n_inner_per_chunk,
                ;
                let off = chunk_base + bj * 4;
                let val = U32X4::from_bytes(bytes[off], bytes[off + 1],
                                            bytes[off + 2], bytes[off + 3]);
                // Pre-call bound: a_vec[j] + val[j] < MOD + bj*255 + 256 ≤ MOD + 5552*255 + 256.
                // Multiply `bj < 5552` by 255 via nonlinear_arith, then linear seq does the rest.
                assert(bj * 255 < 5552 * 255) by (nonlinear_arith)
                    requires bj < 5552,;
                assert forall|j: int| 0 <= j < 4 implies
                    #[trigger] (a_vec.0[j] as int) + (val.0[j] as int) < 0x1_0000_0000
                by {
                    // a_vec.0[j] < MOD + bj * 255 (from inner loop invariant)
                    // val.0[j] < 256 (from U32X4::from_bytes ensures)
                    // bj * 255 < 5552 * 255 = 1,415,760
                    // ⇒ sum < MOD + 1,415,760 + 256 = 1,481,537 < 2^32
                }
                a_vec.add_assign(val);        // DEVIATION: was `a_vec += val;`
                // Pre-call bound for b_vec.add_assign(a_vec): tight bound.
                //   b_vec[j] + a_vec[j]_new
                // < (MOD + bj*MOD + 255*bj*(bj+1)/2) + (MOD + (bj+1)*255)
                // = MOD*(bj+2) + 255*(bj+1)*(bj+2)/2
                // ≤ MOD*5553 + 255*5552*5553/2 = 4,294,733,753 < 2^32.
                assert(bj * (MOD as int) <= 5551 * (MOD as int)) by (nonlinear_arith)
                    requires bj <= 5551,;
                assert(255 * bj * (bj + 1) / 2 <= 255 * 5551 * 5552 / 2) by (nonlinear_arith)
                    requires bj <= 5551,;
                assert((bj + 1) * 255 <= 5552 * 255) by (nonlinear_arith)
                    requires bj <= 5551,;
                assert forall|j: int| 0 <= j < 4 implies
                    #[trigger] (b_vec.0[j] as int) + (a_vec.0[j] as int) < 0x1_0000_0000
                by {
                    // b_vec.0[j] < MOD + bj*MOD + 255*bj*(bj+1)/2 (inner inv)
                    // a_vec.0[j] < MOD + (bj+1)*255              (post-add_assign)
                    // Sum < 2*MOD + bj*MOD + 255*bj*(bj+1)/2 + (bj+1)*255
                    //     ≤ 2*MOD + 5551*MOD + 255*5551*5552/2 + 5552*255
                    //     = 2*65521 + 363,745,071 + 3,929,442,120 + 1,415,760
                    //     = 4,294,733,793 -- but the tight bound is 4,294,733,753;
                    //     we have a tiny bit of slack from "<".
                }
                b_vec.add_assign(a_vec);      // DEVIATION: was `b_vec += a_vec;`
                // Inductive step: post-iter b_vec[j] < MOD + (bj+1)*MOD + 255*(bj+1)*(bj+2)/2.
                assert((bj + 1) * (MOD as int) == bj * (MOD as int) + (MOD as int))
                    by (nonlinear_arith);
                assert(255 * (bj + 1) * (bj + 2) / 2
                       == 255 * bj * (bj + 1) / 2 + 255 * (bj + 1))
                    by (nonlinear_arith);
                assert forall|j: int| 0 <= j < 4 implies
                    #[trigger] b_vec.0[j] < (MOD as int)
                        + (bj + 1) * (MOD as int)
                        + 255 * (bj + 1) * (bj + 2) / 2
                by {
                    // Algebra above tells us: target == old bound + (MOD + (bj+1)*255)
                    // And post-call b_vec.0[j] < (old b_vec bound) + (new a_vec[j] bound).
                }
                // Theorem 1: advance inner_state_at(..., bj) → inner_state_at(..., bj+1).
                proof {
                    let chunk_g_ci = outer_chunks_g[ci as int];
                    // bj < n_inner_per_chunk = 5552, and (bj+1)*4 <= chunk_g_ci.len() == CHUNK_SIZE = 5552*4.
                    assert(chunk_g_ci.len() == CHUNK_SIZE as nat) by {
                        chunks_of_chunks_len(chunked_g, chunk_size());
                        // outer_chunks_g[ci as int] is in outer_chunks_g
                        assert(outer_chunks_g.contains(chunk_g_ci)) by {
                            // Need: ci as int < outer_chunks_g.len()
                            // (We established this earlier.)
                            assert(outer_chunks_g[ci as int] == chunk_g_ci);
                        }
                        assert(chunk_g_ci.len() == chunk_size());
                        assert(chunk_size() == CHUNK_SIZE as nat);
                    }
                    assert((bj + 1) * 4 <= chunk_g_ci.len()) by (nonlinear_arith)
                        requires
                            bj < n_inner_per_chunk,
                            n_inner_per_chunk == 5552,
                            chunk_g_ci.len() == CHUNK_SIZE as nat,
                            CHUNK_SIZE == 5552 * 4,
                    ;
                    inner_state_at_step(av_in_ci, bv_in_ci, chunk_g_ci, bj as nat);
                    // inner_state_at(.., bj+1) == inner_step(inner_state_at(.., bj), chunk_g_ci.subrange(bj*4, (bj+1)*4))
                    let four = chunk_g_ci.subrange(bj as int * 4, (bj as int + 1) * 4);
                    // four[j] = chunk_g_ci[bj*4 + j] = bytes[chunk_base + bj*4 + j] as nat
                    //         = bytes[off + j] as nat = val.0[j] as nat
                    // First: chunk_g_ci == raw.subrange(ci*CS, (ci+1)*CS)
                    chunks_of_index(chunked_g, chunk_size(), ci as int);
                    assert(chunked_g == raw.take(chunked_len_g as int));
                    // outer_chunks_g[ci] == chunked_g.subrange(ci*CS, (ci+1)*CS)
                    assert(chunk_g_ci == chunked_g.subrange(ci as int * (chunk_size() as int),
                                                             (ci as int + 1) * (chunk_size() as int)));
                    // chunk_g_ci[k] = chunked_g[ci*CS + k] for 0 <= k < CS
                    // chunked_g[i] = raw[i] for 0 <= i < chunked_len_g
                    // raw[i] = bytes[i] as nat
                    // So chunk_g_ci[k] = bytes[ci*CS + k] as nat = bytes[chunk_base + k] as nat
                    // four[j] = chunk_g_ci[bj*4 + j] = bytes[chunk_base + bj*4 + j] as nat = bytes[off + j] as nat
                    assert(off == chunk_base + bj * 4);
                    assert forall|j: int| 0 <= j < 4 implies four[j] == bytes[off + j] as nat by {
                        assert(four[j] == chunk_g_ci[bj as int * 4 + j]);
                        assert(chunk_g_ci[bj as int * 4 + j]
                                == chunked_g[ci as int * (chunk_size() as int) + bj as int * 4 + j]);
                        // chunked_g[i] == raw[i] for valid i
                        assert(chunked_g[ci as int * (chunk_size() as int) + bj as int * 4 + j]
                                == raw[ci as int * (chunk_size() as int) + bj as int * 4 + j]);
                        // raw[i] == bytes[i] as nat
                        assert(raw[ci as int * (chunk_size() as int) + bj as int * 4 + j]
                                == bytes[ci as int * (chunk_size() as int) + bj as int * 4 + j] as nat);
                        // chunk_size() == CHUNK_SIZE; chunk_base == ci * CHUNK_SIZE; off == chunk_base + bj*4
                        assert(ci as int * (chunk_size() as int) == chunk_base as int) by (nonlinear_arith)
                            requires
                                chunk_base == ci * CHUNK_SIZE,
                                chunk_size() == CHUNK_SIZE as nat,
                        ;
                        assert(ci as int * (chunk_size() as int) + bj as int * 4 + j == off as int + j);
                    }
                    assert forall|j: int| 0 <= j < 4 implies val.0[j] as nat == four[j] by {
                        assert(val.0[j] == bytes[off + j] as u32);
                        assert(val.0[j] as nat == bytes[off + j] as nat);
                    }
                    // Now: inner_step(state, four) advances. The body did:
                    //   a_vec.add_assign(val) — a_vec.0[j] = old + val.0[j]
                    //   b_vec.add_assign(a_vec) — b_vec.0[j] = old + new a_vec.0[j]
                    // This matches inner_step on `four`.
                }
            }
            // Post-inner: b += CHUNK_SIZE * a. CHUNK_SIZE = 22208, a ≤ 65535.
            assert(CHUNK_SIZE as u32 as int * a as int <= 22208 * 65535) by (nonlinear_arith)
                requires
                    CHUNK_SIZE == 22208,
                    a <= 65535,
            ;
            // At end of inner loop: a_vec.0[j] as nat == inner_state_at(.., n_inner_per_chunk).0[j].
            // Establish a_vec, b_vec match inner_loop on the full chunk.
            proof {
                let chunk_g_ci = outer_chunks_g[ci as int];
                // chunk_g_ci.take(n_inner_per_chunk * 4) == chunk_g_ci since len matches.
                assert(chunk_g_ci.len() == chunk_size()) by {
                    chunks_of_chunks_len(chunked_g, chunk_size());
                    assert(outer_chunks_g.contains(chunk_g_ci));
                }
                assert(n_inner_per_chunk * 4 == chunk_size()) by (nonlinear_arith)
                    requires
                        n_inner_per_chunk == 5552,
                        chunk_size() == 5552 * 4,
                ;
                assert(chunk_g_ci.take((n_inner_per_chunk * 4) as int) =~= chunk_g_ci);
                inner_state_at_full(av_in_ci, bv_in_ci, chunk_g_ci, n_inner_per_chunk as nat);
                assert(inner_state_at(av_in_ci, bv_in_ci, chunk_g_ci, n_inner_per_chunk as nat)
                       == inner_loop((av_in_ci, bv_in_ci), chunk_g_ci));
            }
            // Snapshot b before the post-inner updates, to track the spec transition.
            let ghost b_before_post: nat = b as nat;
            b += CHUNK_SIZE as u32 * a;
            a_vec.rem_assign(MOD);            // DEVIATION: was `a_vec %= MOD;`
            b_vec.rem_assign(MOD);            // DEVIATION: was `b_vec %= MOD;`
            b %= MOD;
            // Establish spec advance for the b-component.
            proof {
                // Surface the ghost var definitions so the proofs below can use them.
                assert(chunk_rem_g == main_len_g % chunk_size());
                assert(chunked_len_g == (main_len_g - chunk_rem_g) as nat);
                assert(chunked_g == main_bytes_g.take(chunked_len_g as int));
                assert(main_bytes_g.len() == main_len_g);
                lemma_mod_bound(main_len_g as int, chunk_size() as int);
                assert(chunk_rem_g <= main_len_g) by (nonlinear_arith)
                    requires chunk_rem_g == main_len_g % chunk_size(), chunk_size() > 0,;
                assert(chunked_len_g + chunk_rem_g == main_len_g);
                assert(chunked_len_g <= main_len_g);
                assert(chunked_g.len() == chunked_len_g);
                assert(chunked_len_g % chunk_size() == 0) by (nonlinear_arith)
                    requires
                        chunked_len_g + chunk_rem_g == main_len_g,
                        chunk_rem_g == main_len_g % chunk_size(),
                        chunk_size() > 0,
                ;
                chunks_of_len(chunked_g, chunk_size());
                assert(outer_chunks_g.len() == chunked_g.len() / chunk_size());
                assert(chunked_len_g == (n_chunks as nat) * (CHUNK_SIZE as nat))
                    by (nonlinear_arith)
                    requires
                        chunked_len_g == chunk_end as nat,
                        n_chunks * CHUNK_SIZE == chunk_end,
                ;
                assert(chunked_len_g / chunk_size() == n_chunks as nat) by (nonlinear_arith)
                    requires
                        chunked_len_g == (n_chunks as nat) * (CHUNK_SIZE as nat),
                        chunk_size() == CHUNK_SIZE as nat,
                        CHUNK_SIZE > 0,
                ;
                assert(outer_chunks_g.len() == n_chunks as nat);
                assert((ci as nat) < outer_chunks_g.len());
                outer_state_at_step(a_init, b_init, av0_g, bv0_g, outer_chunks_g, ci as int);
                // outer_state_at(.., ci+1).0 == outer_step(a_init, outer_state_at(.., ci), outer_chunks_g[ci]).0
                //                            == (outer_state_at(.., ci).0 + chunk_size() * a_init) % adler_mod()
                //                            == (b_before_post + chunk_size() * a_init) % adler_mod()
                assert(CHUNK_SIZE as u32 as nat == chunk_size());
                assert(a as nat == a_init);
                // The imperative ops: b = (b_before_post + CHUNK_SIZE*a) % MOD
                // The spec: outer_state_at(.., ci+1).0 = (b_before_post + chunk_size()*a_init) % adler_mod()
                // Equal since CHUNK_SIZE as nat == chunk_size() and a as nat == a_init and MOD as nat == adler_mod().
                assert(MOD as nat == adler_mod());
                assert(b as nat == (b_before_post + chunk_size() * a_init) % adler_mod());
            }
        }
        // =====================================================================
        // Phase C — remainder chunk loop + post-rem mod reduction.
        // Processes the < CHUNK_SIZE bytes between chunk_end and n_aligned, in
        // 4-byte sub-chunks. Theorem-1 invariant uses `inner_state_at` over
        // `rem_chunk_g`. After the loop and the post-rem reductions, ghost vars
        // `av3_g`, `bv3_g`, `b2_g` capture the spec's post-Phase-C state.
        // =====================================================================
        // special-case the final chunk because it may be shorter than the rest
        let remainder_chunk_len = n_aligned - chunk_end;        // length of `remainder_chunk`
        let n_inner_remainder = remainder_chunk_len / 4;
        // Ghost: post-outer-loop spec state (used as entry for the remainder inner loop).
        let ghost outer_state_final = outer_state_at(a_init, b_init, av0_g, bv0_g,
                                                       outer_chunks_g, n_chunks as int);
        let ghost av_in_rem: Seq<nat> = outer_state_final.1;
        let ghost bv_in_rem: Seq<nat> = outer_state_final.2;
        // n_inner_remainder < CHUNK_SIZE/4 = 5552, since remainder_chunk_len < CHUNK_SIZE.
        proof {
            assert(remainder_chunk_len < CHUNK_SIZE) by (nonlinear_arith)
                requires
                    chunk_end == n_aligned - n_aligned % CHUNK_SIZE,
                    remainder_chunk_len == n_aligned - chunk_end,
                    CHUNK_SIZE > 0,
            ;
            assert(n_inner_remainder < 5552) by (nonlinear_arith)
                requires
                    n_inner_remainder == remainder_chunk_len / 4,
                    remainder_chunk_len < 22208,
                    CHUNK_SIZE == 22208,
            ;
            assert(n_inner_remainder * 4 <= remainder_chunk_len) by (nonlinear_arith)
                requires n_inner_remainder == remainder_chunk_len / 4,;
            inner_state_at_zero(av_in_rem, bv_in_rem, rem_chunk_g);
        }
        for bj in 0..n_inner_remainder
            invariant
                n_inner_remainder < 5552usize,
                n_inner_remainder * 4 <= remainder_chunk_len,
                chunk_end + remainder_chunk_len <= bytes.len(),
                a <= 65535u32,
                forall|j: int| 0 <= j < 4 ==>
                    #[trigger] a_vec.0[j] < MOD + bj * 255,
                forall|j: int| 0 <= j < 4 ==>
                    #[trigger] b_vec.0[j]
                        < MOD + bj * (MOD as int) + 255 * bj * (bj + 1) / 2,
                // Theorem 1: a unchanged.
                a as nat == a_init,
                // Spec tracking via inner_state_at over rem_chunk_g.
                av_in_rem.len() == 4, bv_in_rem.len() == 4,
                inner_state_at(av_in_rem, bv_in_rem, rem_chunk_g, bj as nat).0.len() == 4,
                inner_state_at(av_in_rem, bv_in_rem, rem_chunk_g, bj as nat).1.len() == 4,
                forall|j: int| 0 <= j < 4 ==>
                    #[trigger] a_vec.0[j] as nat
                        == inner_state_at(av_in_rem, bv_in_rem, rem_chunk_g, bj as nat).0[j],
                forall|j: int| 0 <= j < 4 ==>
                    #[trigger] b_vec.0[j] as nat
                        == inner_state_at(av_in_rem, bv_in_rem, rem_chunk_g, bj as nat).1[j],
        {
            assert(bj * 4 + 4 <= n_inner_remainder * 4) by (nonlinear_arith)
                requires bj < n_inner_remainder,;
            let off = chunk_end + bj * 4;
            let val = U32X4::from_bytes(bytes[off], bytes[off + 1],
                                        bytes[off + 2], bytes[off + 3]);
            assert(bj * 255 < 5552 * 255) by (nonlinear_arith)
                requires bj < 5552,;
            assert forall|j: int| 0 <= j < 4 implies
                #[trigger] (a_vec.0[j] as int) + (val.0[j] as int) < 0x1_0000_0000 by { }
            a_vec.add_assign(val);
            assert(bj * (MOD as int) <= 5551 * (MOD as int)) by (nonlinear_arith)
                requires bj <= 5551,;
            assert(255 * bj * (bj + 1) / 2 <= 255 * 5551 * 5552 / 2) by (nonlinear_arith)
                requires bj <= 5551,;
            assert((bj + 1) * 255 <= 5552 * 255) by (nonlinear_arith)
                requires bj <= 5551,;
            assert forall|j: int| 0 <= j < 4 implies
                #[trigger] (b_vec.0[j] as int) + (a_vec.0[j] as int) < 0x1_0000_0000 by { }
            b_vec.add_assign(a_vec);
            assert((bj + 1) * (MOD as int) == bj * (MOD as int) + (MOD as int))
                by (nonlinear_arith);
            assert(255 * (bj + 1) * (bj + 2) / 2
                   == 255 * bj * (bj + 1) / 2 + 255 * (bj + 1))
                by (nonlinear_arith);
            assert forall|j: int| 0 <= j < 4 implies
                #[trigger] b_vec.0[j] < (MOD as int)
                    + (bj + 1) * (MOD as int)
                    + 255 * (bj + 1) * (bj + 2) / 2
            by { }
            // Theorem 1: advance inner_state_at for the remainder loop.
            proof {
                assert((bj + 1) * 4 <= rem_chunk_g.len()) by (nonlinear_arith)
                    requires
                        bj < n_inner_remainder,
                        n_inner_remainder * 4 <= remainder_chunk_len,
                        rem_chunk_g.len() == remainder_chunk_len as nat,
                ;
                inner_state_at_step(av_in_rem, bv_in_rem, rem_chunk_g, bj as nat);
                let four = rem_chunk_g.subrange(bj as int * 4, (bj as int + 1) * 4);
                // four[j] = rem_chunk_g[bj*4 + j] = main_bytes_g[chunked_len_g + bj*4 + j]
                //         = raw[chunked_len_g + bj*4 + j] = bytes[chunked_len_g + bj*4 + j] as nat
                //         = bytes[chunk_end + bj*4 + j] as nat = bytes[off + j] as nat = val.0[j] as nat
                assert(rem_chunk_g == main_bytes_g.skip(chunked_len_g as int));
                assert(rem_chunk_g.len() == main_bytes_g.len() - chunked_len_g);
                assert(main_bytes_g.len() == main_len_g);
                assert(rem_chunk_g.len() == remainder_chunk_len as nat);
                assert(off == chunk_end + bj * 4);
                assert(chunked_len_g == chunk_end as nat);
                assert forall|j: int| 0 <= j < 4 implies four[j] == bytes[off + j] as nat by {
                    // rem_chunk_g[k] == main_bytes_g[chunked_len_g + k] == raw[chunked_len_g + k]
                    //                == bytes[chunked_len_g + k] as nat
                    assert(four[j] == rem_chunk_g[bj as int * 4 + j]);
                    assert(rem_chunk_g[bj as int * 4 + j]
                            == main_bytes_g[chunked_len_g as int + bj as int * 4 + j]);
                    assert(main_bytes_g == raw.take(main_len_g as int));
                    assert(main_bytes_g[chunked_len_g as int + bj as int * 4 + j]
                            == raw[chunked_len_g as int + bj as int * 4 + j]);
                    assert(raw[chunked_len_g as int + bj as int * 4 + j]
                            == bytes[chunked_len_g as int + bj as int * 4 + j] as nat);
                    assert(chunked_len_g as int + bj as int * 4 + j == off as int + j);
                }
                assert forall|j: int| 0 <= j < 4 implies val.0[j] as nat == four[j] by {
                    assert(val.0[j] == bytes[off + j] as u32);
                }
            }
        }
        // Post-remainder-loop bound: at exit, bj = n_inner_remainder; bounds on
        // a_vec, b_vec are at their largest values pre-mod-reduction.
        // a_vec.0[j] < MOD + n_inner_remainder*255 < MOD + 5552*255 < 2^32  ✓
        // For `b += remainder_chunk_len as u32 * a`: remainder_chunk_len < CHUNK_SIZE
        // = 22208, a ≤ 65535. So remainder_chunk_len * a < 22208 * 65535 < 1.5 G.
        // Plus b < MOD = 65521 → < 2^32.
        assert(remainder_chunk_len < CHUNK_SIZE);
        assert(remainder_chunk_len as int * a as int <= 22207 * 65535) by (nonlinear_arith)
            requires
                remainder_chunk_len < 22208,
                a <= 65535,
        ;
        // At end of remainder loop: a_vec, b_vec match inner_loop on rem_chunk_g.
        let ghost post_rem_state = inner_loop((av_in_rem, bv_in_rem), rem_chunk_g);
        proof {
            // n_inner_remainder * 4 == rem_chunk_g.len()
            assert(rem_chunk_g.len() == remainder_chunk_len as nat);
            // remainder_chunk_len % 4 == 0 (chunked_len_g % 4 == 0, main_len_g % 4 == 0)
            assert(chunked_len_g % 4 == 0) by (nonlinear_arith)
                requires
                    chunked_len_g + chunk_rem_g == main_len_g,
                    chunk_rem_g == main_len_g % chunk_size(),
                    main_len_g % 4 == 0,
                    chunk_size() == 5552 * 4,
                    chunk_size() > 0,
            ;
            // n_aligned % 4 == 0 and chunk_end % 4 == 0 imply remainder_chunk_len % 4 == 0.
            assert(chunk_end % 4 == 0) by (nonlinear_arith)
                requires chunk_end % CHUNK_SIZE == 0, CHUNK_SIZE == 5552 * 4,;
            assert(remainder_chunk_len % 4 == 0) by (nonlinear_arith)
                requires
                    remainder_chunk_len == n_aligned - chunk_end,
                    n_aligned % 4 == 0,
                    chunk_end % 4 == 0,
                    chunk_end <= n_aligned,
            ;
            assert(n_inner_remainder * 4 == remainder_chunk_len) by (nonlinear_arith)
                requires
                    n_inner_remainder == remainder_chunk_len / 4,
                    remainder_chunk_len % 4 == 0,
            ;
            inner_state_at_full(av_in_rem, bv_in_rem, rem_chunk_g, n_inner_remainder as nat);
            assert(inner_state_at(av_in_rem, bv_in_rem, rem_chunk_g, n_inner_remainder as nat)
                   == post_rem_state);
            // So a_vec.0[j] as nat == post_rem_state.0[j], b_vec.0[j] as nat == post_rem_state.1[j].
            inner_loop_len4((av_in_rem, bv_in_rem), rem_chunk_g);
            assert(post_rem_state.0.len() == 4);
            assert(post_rem_state.1.len() == 4);
        }
        // Snapshot b before the post-rem updates for tracking spec.
        let ghost b_before_rem_post: nat = b as nat;
        b += remainder_chunk_len as u32 * a;
        a_vec.rem_assign(MOD);                // DEVIATION
        b_vec.rem_assign(MOD);                // DEVIATION
        b %= MOD;
        // Now: a_vec, b_vec match (vec_mod(post_rem_state.0), vec_mod(post_rem_state.1))
        //        which are the av3, bv3 of compute_pure.
        // And b == (b_before_rem_post + remainder_chunk_len * a_init) % MOD
        //        which is b2 of compute_pure.
        let ghost av3_g: Seq<nat> = vec_mod(post_rem_state.0);
        let ghost bv3_g: Seq<nat> = vec_mod(post_rem_state.1);
        let ghost b2_g: nat = (b_before_rem_post + (remainder_chunk_len as nat) * a_init) % adler_mod();
        proof {
            assert(MOD as nat == adler_mod());
            assert(av3_g.len() == 4);
            assert(bv3_g.len() == 4);
            // rem_assign mod values:
            assert(forall|j: int| 0 <= j < 4 ==> a_vec.0[j] as nat == av3_g[j]);
            assert(forall|j: int| 0 <= j < 4 ==> b_vec.0[j] as nat == bv3_g[j]);
            // b: same chain as outer-body's b proof
            assert(a as nat == a_init);
            assert(b as nat == b2_g);
        }

        // =====================================================================
        // Phase D — combine. b_vec scaled by 4 and adjusted by (MOD − av[i])·i;
        // then the four-lane folds add a_vec and b_vec into the scalars a, b.
        // Theorem-1 invariants on the two 4-iter loops track partial sums; at
        // exit (a, b) match `combine(a_init, b2_g, av3_g, bv3_g) == (a4_g, b4_g)`.
        // =====================================================================
        // Post-state for combine: a ≤ 65535, b < MOD, a_vec.0[j] < MOD, b_vec.0[j] < MOD.
        b_vec.mul_assign(4);                  // DEVIATION: was `b_vec *= 4;`
        // After mul_assign: b_vec.0[j] < 4 * MOD = 262084.
        // Then add MOD - a_vec.0[1] (≤ MOD), etc.: b_vec.0[1] < 5*MOD, b_vec.0[2] < 6*MOD,
        // b_vec.0[3] < 7*MOD. All < 7*65521 = 458,647 < 2^32. ✓
        b_vec.0[1] += MOD - a_vec.0[1];
        b_vec.0[2] += (MOD - a_vec.0[2]) * 2;
        b_vec.0[3] += (MOD - a_vec.0[3]) * 3;
        // After these modifications: b_vec.0[j] matches compute_pure's combine bv_j values.
        // bv0 = 4 * bv3_g[0]
        // bv1 = 4 * bv3_g[1] + (MOD - av3_g[1])
        // bv2 = 4 * bv3_g[2] + (MOD - av3_g[2]) * 2
        // bv3 = 4 * bv3_g[3] + (MOD - av3_g[3]) * 3
        proof {
            assert(av3_g[1] < adler_mod());
            assert(av3_g[2] < adler_mod());
            assert(av3_g[3] < adler_mod());
            // a_vec.0[j] == av3_g[j] (from above invariants); MOD - a_vec.0[1] == MOD - av3_g[1] (nat).
            assert(a_vec.0[1 as int] as nat == av3_g[1]);
            assert(a_vec.0[2 as int] as nat == av3_g[2]);
            assert(a_vec.0[3 as int] as nat == av3_g[3]);
            assert(b_vec.0[0 as int] as nat == 4 * bv3_g[0]);
            assert(b_vec.0[1 as int] as nat == 4 * bv3_g[1] + (adler_mod() - av3_g[1]) as nat);
            assert(b_vec.0[2 as int] as nat == 4 * bv3_g[2] + ((adler_mod() - av3_g[2]) * 2) as nat);
            assert(b_vec.0[3 as int] as nat == 4 * bv3_g[3] + ((adler_mod() - av3_g[3]) * 3) as nat);
        }
        // Now bound a += a_vec.0[i] and b += b_vec.0[i] in the 4-lane folds.
        // DEVIATION: original used `for &av in a_vec.0.iter()`/`b_vec.0.iter()`.
        // Verus doesn't yet specify `[u32; 4]::iter()`, so index by hand.
        // a starts here at a_init (Theorem 1 invariant). Track partial sum.
        let ghost a_at_loop_entry: nat = a as nat;
        proof { assert(a_at_loop_entry == a_init); }
        for i in 0..4usize
            invariant
                a as int <= 65535 + i * (MOD as int),
                forall|j: int| 0 <= j < 4 ==> #[trigger] a_vec.0[j] < MOD,
                // Theorem 1 invariants:
                a_at_loop_entry == a_init,
                forall|j: int| 0 <= j < 4 ==> #[trigger] a_vec.0[j] as nat == av3_g[j],
                a as nat == a_at_loop_entry
                    + (if i >= 1 { av3_g[0] } else { 0nat })
                    + (if i >= 2 { av3_g[1] } else { 0nat })
                    + (if i >= 3 { av3_g[2] } else { 0nat })
                    + (if i >= 4 { av3_g[3] } else { 0nat }),
        {
            assert(a_vec.0[i as int] < MOD);
            assert((i + 1) * (MOD as int) == i * (MOD as int) + (MOD as int))
                by (nonlinear_arith);
            a += a_vec.0[i];
        }
        // After loop: a == a_init + av3_g[0] + av3_g[1] + av3_g[2] + av3_g[3]
        let ghost a4_g: nat = a_init + av3_g[0] + av3_g[1] + av3_g[2] + av3_g[3];
        proof { assert(a as nat == a4_g); }
        // Now a ≤ 65535 + 4*MOD = 327,619.
        // b_vec[0] < 4*MOD; b_vec[1] < 5*MOD; b_vec[2] < 6*MOD; b_vec[3] < 7*MOD.
        // Sum < 4+5+6+7 = 22, so total += 22*MOD. b < MOD (start)
        // so end b < MOD + 22*MOD = 23*MOD = 1,506,983 < 2^32.
        // The b_vec[i] bound at iter i: < (i + 4) * MOD.
        // b starts here at b2_g (Theorem 1 invariant). Track partial sum.
        let ghost b_at_b_loop_entry: nat = b as nat;
        proof { assert(b_at_b_loop_entry == b2_g); }
        let ghost bv_post0: nat = 4 * bv3_g[0];
        let ghost bv_post1: nat = 4 * bv3_g[1] + (adler_mod() - av3_g[1]) as nat;
        let ghost bv_post2: nat = 4 * bv3_g[2] + ((adler_mod() - av3_g[2]) * 2) as nat;
        let ghost bv_post3: nat = 4 * bv3_g[3] + ((adler_mod() - av3_g[3]) * 3) as nat;
        for i in 0..4usize
            invariant
                b as int <= (MOD as int) - 1 + (i * (i + 7)) * (MOD as int) / 2,
                (b_vec.0[0] as int) < 4 * (MOD as int),
                (b_vec.0[1] as int) < 5 * (MOD as int),
                (b_vec.0[2] as int) < 6 * (MOD as int),
                (b_vec.0[3] as int) < 7 * (MOD as int),
                i <= 4,
                // Theorem 1 invariants:
                b_at_b_loop_entry == b2_g,
                b_vec.0[0] as nat == bv_post0,
                b_vec.0[1] as nat == bv_post1,
                b_vec.0[2] as nat == bv_post2,
                b_vec.0[3] as nat == bv_post3,
                b as nat == b_at_b_loop_entry
                    + (if i >= 1 { bv_post0 } else { 0nat })
                    + (if i >= 2 { bv_post1 } else { 0nat })
                    + (if i >= 3 { bv_post2 } else { 0nat })
                    + (if i >= 4 { bv_post3 } else { 0nat }),
        {
            assert(b_vec.0[i as int] as int <= 7 * (MOD as int));
            assert((i * (i + 7)) / 2 <= 15) by (nonlinear_arith) requires i <= 3,;
            assert((b as int) + (b_vec.0[i as int] as int) < 0x1_0000_0000);
            assert(((i + 1) * (i + 8)) * (MOD as int) / 2
                   == (i * (i + 7)) * (MOD as int) / 2 + (i + 4) * (MOD as int))
                by (nonlinear_arith);
            b += b_vec.0[i];
        }
        // After loop: b == b2_g + bv_post0 + bv_post1 + bv_post2 + bv_post3
        //          == combine(a_init, b2_g, av3_g, bv3_g).1
        let ghost b4_g: nat = b2_g + bv_post0 + bv_post1 + bv_post2 + bv_post3;
        proof {
            assert(b as nat == b4_g);
            // Verify (a4_g, b4_g) == combine(a_init, b2_g, av3_g, bv3_g)
            // combine.0 = a + av[0] + av[1] + av[2] + av[3] = a_init + sum(av3_g) = a4_g ✓
            // combine.1 = b + bv0 + bv1 + bv2 + bv3 = b2_g + bv_post* = b4_g ✓
            assert(combine(a_init, b2_g, av3_g, bv3_g) == (a4_g, b4_g));
        }

        // =====================================================================
        // Phase E — scalar tail loop. Runs ≤ 3 iters over the bytes past
        // n_aligned. Theorem-1 invariant uses `trailing_state_at(i - n_aligned)`
        // to track (a, b) against `trailing_loop` on `remainder_g`.
        // =====================================================================
        // iterate over the remaining few bytes in serial.
        // DEVIATION: original used `for &byte in remainder.iter()` (slice iter
        // unsupported in Verus); index instead. `remainder` is the suffix
        // `bytes[n_aligned..]`, of length `bytes.len() - n_aligned < 4`.
        // At entry: a < some bound, b < some bound. With ≤ 3 iters of {+255, +a},
        // a stays < a_in + 3*255, b stays < b_in + 3*a_in + 3*255*3 (sum).
        // Loose: a_in < 350,000; b_in < 1,600,000; after 3 iters, a < 350,765,
        // b < 1,600,000 + 3*350,765 < 2,700,000 ≪ 2^32. ✓
        // n_aligned was bytes.len() - bytes.len() % 4, so bytes.len() - n_aligned < 4.
        assert(bytes.len() - n_aligned < 4);
        // After previous combine: a ≤ 65535 + 4*MOD = 327_619; b ≤ 23*MOD - 1.
        // Tail loop runs ≤ 3 times. Use parameterized bounds keyed on (i - n_aligned).
        const A_BOUND_IN: u32 = 65535 + 4 * 65521;          // 327_619
        const A_BOUND_MAX: u32 = A_BOUND_IN + 3 * 256;      // 328_387
        const B_BOUND_IN: u32 = 23 * 65521 - 1;             // 1_506_982
        assert(a <= A_BOUND_IN);
        // Bridge: b loop above guaranteed b ≤ MOD-1 + (4*(4+7))/2 * MOD = 23*MOD - 1 at i=4.
        assert((4 * (4 + 7)) * (MOD as int) / 2 == 22 * (MOD as int)) by (nonlinear_arith);
        assert((b as int) <= 23 * (MOD as int) - 1);
        assert(b <= B_BOUND_IN);
        proof {
            // remainder_g.len() == bytes.len() - n_aligned.
            assert(remainder_g == raw.skip(main_len_g as int));
            assert(raw.len() == bytes.len());
            assert(remainder_g.len() == bytes.len() - main_len_g);
            assert(main_len_g == n_aligned as nat);
            trailing_state_at_zero(a4_g, b4_g, remainder_g);
        }
        for i in n_aligned..bytes.len()
            invariant
                bytes.len() - n_aligned <= 3,
                n_aligned <= i,
                i <= bytes.len(),
                (a as int) <= (A_BOUND_IN as int) + (i - n_aligned) * 256,
                (b as int) <= (B_BOUND_IN as int) + (i - n_aligned) * (A_BOUND_MAX as int),
                // Theorem 1 invariants:
                main_len_g == n_aligned as nat,
                remainder_g.len() == bytes.len() - n_aligned,
                (a as nat, b as nat)
                    == trailing_state_at(a4_g, b4_g, remainder_g, (i - n_aligned) as int),
        {
            // Inside the body, i < bytes.len(), so i - n_aligned ≤ bytes.len() - n_aligned - 1 ≤ 2.
            assert(i - n_aligned <= 2);
            assert(bytes[i as int] < 256);
            assert((a as int) + (bytes[i as int] as int) < 0x1_0000_0000);
            a += u32::from(bytes[i]);
            // After the += byte: a ≤ A_BOUND_IN + (i - n_aligned + 1)*256 ≤ A_BOUND_MAX.
            assert((a as int) <= (A_BOUND_IN as int) + (i - n_aligned + 1) * 256);
            assert((a as int) <= A_BOUND_MAX as int) by (nonlinear_arith)
                requires
                    (a as int) <= (A_BOUND_IN as int) + (i - n_aligned + 1) * 256,
                    i - n_aligned + 1 <= 3,
                    A_BOUND_MAX as int == A_BOUND_IN as int + 3 * 256,
            ;
            // Overflow check: b ≤ B_BOUND_IN + 2 * A_BOUND_MAX, a ≤ A_BOUND_MAX, sum < 2^32.
            // Need nonlinear arith to upgrade `(i - n_aligned)*X ≤ 2*X` from i-n_aligned ≤ 2.
            assert((i - n_aligned) * (A_BOUND_MAX as int) <= 2 * (A_BOUND_MAX as int))
                by (nonlinear_arith)
                requires
                    i - n_aligned <= 2,
                    A_BOUND_MAX as int >= 0,
            ;
            assert((b as int) + (a as int) < 0x1_0000_0000);
            b += a;
            // Spec advance: trailing_state_at((i - n_aligned) + 1) ==
            //   trailing_step(trailing_state_at(i - n_aligned), remainder_g[i - n_aligned])
            proof {
                trailing_state_at_step(a4_g, b4_g, remainder_g, (i - n_aligned) as int);
                // Need remainder_g[i - n_aligned] == bytes[i] as nat.
                // remainder_g = raw.skip(main_len_g); raw[k] = bytes[k] as nat
                // remainder_g[i - n_aligned] = raw[main_len_g + (i - n_aligned)] = bytes[main_len_g + i - n_aligned] as nat
                // main_len_g == n_aligned. So = bytes[n_aligned + i - n_aligned] as nat = bytes[i] as nat.
                assert(remainder_g[(i - n_aligned) as int] == bytes[i as int] as nat);
                assert((i - n_aligned) + 1 == ((i + 1) - n_aligned));
            }
            // Inductive: post b ≤ B_BOUND_IN + (i - n_aligned + 1) * A_BOUND_MAX.
            assert((i - n_aligned + 1) * (A_BOUND_MAX as int)
                   == (i - n_aligned) * (A_BOUND_MAX as int) + (A_BOUND_MAX as int))
                by (nonlinear_arith);
        }

        // =====================================================================
        // Phase F — final mod-cast + Theorem 1 + Theorem 2 composition.
        // =====================================================================
        proof {
            // At tail-loop exit, i == bytes.len(); the trailing-state ghost
            // covers the full remainder. Tie back to compute_pure.
            trailing_state_at_full(a4_g, b4_g, remainder_g);
            assert((a as nat, b as nat) == trailing_loop((a4_g, b4_g), remainder_g));
        }
        self.a = (a % MOD) as u16;
        self.b = (b % MOD) as u16;
        // Conclude the postcondition: (self.a, self.b) == compute_pure((a_init, b_init), bytes@).
        proof {
            // Re-establish outer_chunks_g.len() == n_chunks for the final connection.
            lemma_mod_bound(main_len_g as int, chunk_size() as int);
            assert(chunk_rem_g <= main_len_g) by (nonlinear_arith)
                requires chunk_rem_g == main_len_g % chunk_size(), chunk_size() > 0,;
            assert(chunked_g.len() == chunked_len_g);
            assert(chunked_len_g % chunk_size() == 0) by (nonlinear_arith)
                requires
                    chunked_len_g + chunk_rem_g == main_len_g,
                    chunk_rem_g == main_len_g % chunk_size(),
                    chunk_size() > 0,
            ;
            chunks_of_len(chunked_g, chunk_size());
            assert(outer_chunks_g.len() == chunked_g.len() / chunk_size());
            assert(chunked_len_g == (n_chunks as nat) * (CHUNK_SIZE as nat)) by (nonlinear_arith)
                requires
                    chunked_len_g == chunk_end as nat,
                    n_chunks * CHUNK_SIZE == chunk_end,
            ;
            assert(chunked_len_g / chunk_size() == n_chunks as nat) by (nonlinear_arith)
                requires
                    chunked_len_g == (n_chunks as nat) * (CHUNK_SIZE as nat),
                    chunk_size() == CHUNK_SIZE as nat,
                    CHUNK_SIZE > 0,
            ;
            assert(outer_chunks_g.len() == n_chunks as nat);
            // outer_state_final == outer_loop(a_init, (b_init, av0_g, bv0_g), outer_chunks_g)
            outer_state_at_full(a_init, b_init, av0_g, bv0_g, outer_chunks_g);
            assert(outer_state_final == outer_loop(a_init, (b_init, av0_g, bv0_g), outer_chunks_g));
            // Connect to compute_pure.
            let cp = compute_pure((a_init, b_init), bytes@);
            let (a5_g, b5_g) = trailing_loop((a4_g, b4_g), remainder_g);
            assert(a as nat == a5_g);
            assert(b as nat == b5_g);
            assert(MOD as nat == adler_mod());
            assert(self.a as nat == (a % MOD) as nat);
            assert(self.b as nat == (b % MOD) as nat);
            assert(cp == (a5_g % adler_mod(), b5_g % adler_mod()));
            // Apply Theorem 2 to derive the adler_spec correspondence.
            compute_pure_eq_spec((a_init, b_init), bytes@);
        }
    }
}

#[derive(Copy, Clone)]
struct U32X4([u32; 4]);

impl U32X4 {
    // DEVIATION: original `fn from(bytes: &[u8]) -> Self` took a &[u8]. Verus
    // can specify this but it's smoother to pass the four bytes directly
    // since the call sites now index `bytes` themselves. Semantics identical.
    fn from_bytes(b0: u8, b1: u8, b2: u8, b3: u8) -> (r: Self)
        ensures
            r.0[0] == b0 as u32,
            r.0[1] == b1 as u32,
            r.0[2] == b2 as u32,
            r.0[3] == b3 as u32,
            forall|j: int| 0 <= j < 4 ==> #[trigger] r.0[j] < 256,
    {
        U32X4([
            u32::from(b0),
            u32::from(b1),
            u32::from(b2),
            u32::from(b3),
        ])
    }

    // DEVIATION: trait impls of {AddAssign, RemAssign, MulAssign} replaced
    // with inherent methods of the same name. Loop bodies converted from
    // `iter_mut()` to indexed `for i in 0..4` (iter_mut unsupported by Verus).
    // SPEC additions (not in original): `requires`/`ensures`. These document
    // the proof obligations on callers that the original Rust code never
    // wrote down explicitly, but which it *relies* on (no overflow).
    fn add_assign(&mut self, other: Self)
        requires
            forall|j: int| 0 <= j < 4 ==> #[trigger] (old(self).0[j] as int) + (other.0[j] as int) < 0x1_0000_0000,
        ensures
            forall|j: int| 0 <= j < 4 ==> #[trigger] final(self).0[j] == old(self).0[j] + other.0[j],
    {
        for i in 0..4usize
            invariant
                forall|j: int| 0 <= j < 4 ==> #[trigger] (old(self).0[j] as int) + (other.0[j] as int) < 0x1_0000_0000,
                forall|j: int| 0 <= j < i ==> #[trigger] self.0[j] == old(self).0[j] + other.0[j],
                forall|j: int| i <= j < 4 ==> #[trigger] self.0[j] == old(self).0[j],
        {
            self.0[i] += other.0[i];
        }
    }

    fn rem_assign(&mut self, quotient: u32)
        requires quotient > 0,
        ensures
            forall|j: int| 0 <= j < 4 ==> #[trigger] final(self).0[j] == old(self).0[j] % quotient,
    {
        for i in 0..4usize
            invariant
                quotient > 0,
                forall|j: int| 0 <= j < i ==> #[trigger] self.0[j] == old(self).0[j] % quotient,
                forall|j: int| i <= j < 4 ==> #[trigger] self.0[j] == old(self).0[j],
        {
            self.0[i] %= quotient;
        }
    }

    fn mul_assign(&mut self, rhs: u32)
        requires
            forall|j: int| 0 <= j < 4 ==> #[trigger] (old(self).0[j] as int) * (rhs as int) < 0x1_0000_0000,
        ensures
            forall|j: int| 0 <= j < 4 ==> #[trigger] final(self).0[j] == old(self).0[j] * rhs,
    {
        for i in 0..4usize
            invariant
                forall|j: int| 0 <= j < 4 ==> #[trigger] (old(self).0[j] as int) * (rhs as int) < 0x1_0000_0000,
                forall|j: int| 0 <= j < i ==> #[trigger] self.0[j] == old(self).0[j] * rhs,
                forall|j: int| i <= j < 4 ==> #[trigger] self.0[j] == old(self).0[j],
        {
            self.0[i] *= rhs;
        }
    }
}

} // verus!
