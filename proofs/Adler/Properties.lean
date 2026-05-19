import Adler.Funs

namespace Adler

open Aeneas Aeneas.Std Result

/-- Reusable bv-only lemma: combining low and high 16-bit halves reconstructs
    the original 32-bit value. Proven once by bv_decide on a clean goal. -/
private theorem bv_split_combine (sbv : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 16 (sbv >>> 16)) <<< 16 |||
      BitVec.setWidth 32 (BitVec.setWidth 16 sbv) = sbv := by
  bv_decide

/-- Roundtrip property: extracting a checksum from a `u32` and packing it back
    yields the original value. Mirrors the algebraic identity
    `((s >> 16) << 16) | (s & 0xFFFF) == s`. -/
theorem from_checksum_checksum (s : Std.U32) :
    (do let a ← Adler32.from_checksum s; Adler32.checksum a) ⦃ s' => s' = s ⦄ := by
  unfold Adler32.from_checksum Adler32.checksum
  simp [lift]
  step*
  -- Lift U32 equality to BitVec equality (UScalar is a single-field structure)
  rw [UScalar.eq_equiv_bv_eq]
  -- Reduce |||, casts, FromU32U16 to plain BitVec ops; substitute bv hypotheses.
  simp only [UScalar.bv_or, UScalar.cast_bv_eq,
             core.convert.num.FromU32U16.from_bv_eq,
             UScalarTy.numBits,
             i1_post2, x_post2]
  -- The residual is exactly the split/combine identity proved above.
  exact bv_split_combine s.bv

#print axioms from_checksum_checksum

/-! ## Easy properties from the extracted definitions -/

/-- The initial Adler-32 state has checksum 1, matching RFC 1950 §8. -/
theorem new_checksum_eq_one :
    (do let s ← Adler32.new; Adler32.checksum s) = ok 1#u32 := by
  unfold Adler32.new Adler32.Insts.CoreDefaultDefault.default Adler32.checksum
  simp [lift]
  rfl

/-- `Default::default` agrees with `new` (definitional). -/
theorem default_eq_new :
    Adler32.Insts.CoreDefaultDefault.default = Adler32.new := by
  rfl

/-- `Clone::clone` on an `Adler32` is the identity. -/
theorem clone_eq_self (self : Adler32) :
    Adler32.Insts.CoreCloneClone.clone self = ok self := by
  rfl

/-- `Hasher::finish` is the `u64`-extension of the public `checksum`. -/
theorem hasher_finish_eq_checksum (self : Adler32) :
    Adler32.Insts.CoreHashHasher.finish self
      = (do let i ← Adler32.checksum self
            ok (core.convert.num.FromU64U32.from i)) := by
  rfl

/-- `Hasher::write` delegates to the public `write_slice` (definitional). -/
theorem hasher_write_eq_write_slice (self : Adler32) (bytes : Slice Std.U8) :
    Adler32.Insts.CoreHashHasher.write self bytes
      = Adler32.write_slice self bytes := by
  rfl

#print axioms new_checksum_eq_one
#print axioms default_eq_new
#print axioms clone_eq_self
#print axioms hasher_finish_eq_checksum
#print axioms hasher_write_eq_write_slice

/-! ## Behavior of the `compute` algorithm

We start with the simplest property of `compute`: feeding it the empty input on
an already-normalized state (`a, b < MOD = 65521`) is the identity. -/

/-! ### Helper specs for the five compute_loop_N functions

We build these bottom-up. Each says "given an empty iter, the loop returns ok
with state unchanged." Aeneas's `partial_fixpoint` lets us unfold the loop and
inspect the recursive call. -/

open algo.Adler32 (compute_loop0 compute_loop0_loop0 compute_loop1
                   compute_loop2 compute_loop3 compute_loop4)

/-- `compute_loop4` on an iter past-end returns the state unchanged. -/
theorem compute_loop4_done (iter : core.slice.iter.Iter Std.U8)
    (h : iter.i ≥ iter.slice.val.length) (a b : Std.U32) :
    compute_loop4 iter a b = ok (a, b) := by
  unfold algo.Adler32.compute_loop4
  simp [core.slice.iter.IteratorSliceIter.next, show ¬ iter.i < iter.slice.val.length from Nat.not_lt.mpr h]

/-- `compute_loop3` on an empty iter returns `b` unchanged. -/
theorem compute_loop3_done (iter : core.slice.iter.Iter Std.U32)
    (h : iter.i ≥ iter.slice.val.length) (b : Std.U32) :
    compute_loop3 iter b = ok b := by
  unfold algo.Adler32.compute_loop3
  simp [core.slice.iter.IteratorSliceIter.next, show ¬ iter.i < iter.slice.val.length from Nat.not_lt.mpr h]

/-- `compute_loop2` on an empty iter returns `a` unchanged. -/
theorem compute_loop2_done (iter : core.slice.iter.Iter Std.U32)
    (h : iter.i ≥ iter.slice.val.length) (a : Std.U32) :
    compute_loop2 iter a = ok a := by
  unfold algo.Adler32.compute_loop2
  simp [core.slice.iter.IteratorSliceIter.next, show ¬ iter.i < iter.slice.val.length from Nat.not_lt.mpr h]

/-- `compute_loop1` on an empty chunks-iter returns its `(a_vec, b_vec)` unchanged. -/
theorem compute_loop1_done (iter : core.slice.iter.ChunksExact Std.U8)
    (h : iter.chunks = []) (a_vec b_vec : algo.U32X4) :
    compute_loop1 iter a_vec b_vec = ok (a_vec, b_vec) := by
  unfold algo.Adler32.compute_loop1
  simp [core.slice.iter.IteratorChunksExact.next, h]

/-- `compute_loop0_loop0` on an empty chunks-iter returns its `(a_vec, b_vec)` unchanged. -/
theorem compute_loop0_loop0_done (iter : core.slice.iter.ChunksExact Std.U8)
    (h : iter.chunks = []) (a_vec b_vec : algo.U32X4) :
    compute_loop0_loop0 iter a_vec b_vec = ok (a_vec, b_vec) := by
  unfold algo.Adler32.compute_loop0_loop0
  simp [core.slice.iter.IteratorChunksExact.next, h]

/-- `compute_loop0` on an empty chunks-iter returns its `(b, a_vec, b_vec)` unchanged. -/
theorem compute_loop0_done (i : Std.Usize) (iter : core.slice.iter.ChunksExact Std.U8)
    (h : iter.chunks = []) (a b : Std.U32) (a_vec b_vec : algo.U32X4) :
    compute_loop0 i iter a b a_vec b_vec = ok (b, a_vec, b_vec) := by
  unfold algo.Adler32.compute_loop0
  simp [core.slice.iter.IteratorChunksExact.next, h]

/-! ### WP-form `@[step]` variants — let `step*` dispatch on empty-iter base cases. -/

@[step]
theorem compute_loop0_spec_empty (i : Std.Usize) (iter : core.slice.iter.ChunksExact Std.U8)
    (h : iter.chunks = []) (a b : Std.U32) (a_vec b_vec : algo.U32X4) :
    compute_loop0 i iter a b a_vec b_vec ⦃ p => p = (b, a_vec, b_vec) ⦄ := by
  rw [compute_loop0_done i iter h a b a_vec b_vec]
  simp [WP.spec_ok]

@[step]
theorem compute_loop0_loop0_spec_empty (iter : core.slice.iter.ChunksExact Std.U8)
    (h : iter.chunks = []) (a_vec b_vec : algo.U32X4) :
    compute_loop0_loop0 iter a_vec b_vec ⦃ p => p = (a_vec, b_vec) ⦄ := by
  rw [compute_loop0_loop0_done iter h a_vec b_vec]
  simp [WP.spec_ok]

@[step]
theorem compute_loop1_spec_empty (iter : core.slice.iter.ChunksExact Std.U8)
    (h : iter.chunks = []) (a_vec b_vec : algo.U32X4) :
    compute_loop1 iter a_vec b_vec ⦃ p => p = (a_vec, b_vec) ⦄ := by
  rw [compute_loop1_done iter h a_vec b_vec]
  simp [WP.spec_ok]

@[step]
theorem compute_loop4_spec_done (iter : core.slice.iter.Iter Std.U8)
    (h : iter.i ≥ iter.slice.val.length) (a b : Std.U32) :
    compute_loop4 iter a b ⦃ p => p = (a, b) ⦄ := by
  rw [compute_loop4_done iter h a b]
  simp [WP.spec_ok]

-- (compute_loop2/3 base-case @[step] specs are NOT useful as @[step] here, because step*
-- would speculatively apply them and produce a False side goal when iter.i < length.
-- We dispatch the iteration via compute_loop2_zero4_iter_spec / compute_loop3_a4_iter_spec below.)

/-- `core.slice.Slice.iter s` produces an iterator at index 0 over `s`. -/
@[step]
theorem slice_iter_spec {T : Type} (s : Slice T) :
    core.slice.Slice.iter s ⦃ iter => iter = ⟨s, 0⟩ ⦄ := by
  unfold core.slice.Slice.iter
  simp [WP.spec_ok]

/-- `compute_loop2` over the all-zero 4-element array from index 0: returns `a` unchanged.
    All four elements are zero, so each iteration adds 0 to the accumulator. -/
@[step]
theorem compute_loop2_zero4_iter_spec (a : Std.U32) :
    compute_loop2 (⟨(Array.repeat 4#usize 0#u32).to_slice, 0⟩ : core.slice.iter.Iter Std.U32) a
      ⦃ r => r = a ⦄ := by
  unfold algo.Adler32.compute_loop2
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Array.to_slice, Array.repeat]
  step
  unfold algo.Adler32.compute_loop2
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Array.to_slice]
  step
  unfold algo.Adler32.compute_loop2
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Array.to_slice]
  step
  unfold algo.Adler32.compute_loop2
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Array.to_slice]
  step
  unfold algo.Adler32.compute_loop2
  simp_all [core.slice.iter.IteratorSliceIter.next, Slice.len, Array.to_slice, WP.spec_ok]
  apply Std.UScalar.eq_of_val_eq; assumption

/-- `compute_loop3` over an array of shape `[0, v1, v2, v3]` from index 0: no panic,
    given the sum doesn't overflow. -/
@[step]
theorem compute_loop3_set3_iter_spec (b v1 v2 v3 : Std.U32)
    (hb : b.val + v1.val + v2.val + v3.val ≤ Std.U32.max) :
    compute_loop3
        (⟨(((((Array.repeat 4#usize 0#u32).set 1#usize v1).set 2#usize v2).set 3#usize v3)).to_slice, 0⟩
          : core.slice.iter.Iter Std.U32) b ⦃ _ => True ⦄ := by
  unfold algo.Adler32.compute_loop3
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Array.to_slice, Array.repeat, Slice.setAtNat]
  step
  unfold algo.Adler32.compute_loop3
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Array.to_slice, Slice.setAtNat]
  step
  unfold algo.Adler32.compute_loop3
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Array.to_slice, Slice.setAtNat]
  step
  unfold algo.Adler32.compute_loop3
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Array.to_slice, Slice.setAtNat]
  step
  unfold algo.Adler32.compute_loop3
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len, Array.to_slice, WP.spec_ok]

/-- `rem_assign` on the 4-element zero array, mod 65521. Each 0 % 65521 = 0. -/
@[step]
theorem rem_assign_zero4_MOD :
    algo.U32X4.Insts.CoreOpsArithRemAssignU32.rem_assign
      (Array.repeat 4#usize 0#u32) 65521#u32 ⦃ r => r = Array.repeat 4#usize 0#u32 ⦄ := by
  unfold algo.U32X4.Insts.CoreOpsArithRemAssignU32.rem_assign
  simp [Array.to_slice_mut, core.slice.Slice.iter_mut, lift]
  unfold algo.U32X4.Insts.CoreOpsArithRemAssignU32.rem_assign_loop
  simp [core.slice.iter.IteratorIterMut.next, Slice.len, Array.to_slice, Array.repeat]
  step
  unfold algo.U32X4.Insts.CoreOpsArithRemAssignU32.rem_assign_loop
  simp [core.slice.iter.IteratorIterMut.next, Slice.len]
  step
  unfold algo.U32X4.Insts.CoreOpsArithRemAssignU32.rem_assign_loop
  simp [core.slice.iter.IteratorIterMut.next, Slice.len]
  step
  unfold algo.U32X4.Insts.CoreOpsArithRemAssignU32.rem_assign_loop
  simp [core.slice.iter.IteratorIterMut.next, Slice.len]
  step
  unfold algo.U32X4.Insts.CoreOpsArithRemAssignU32.rem_assign_loop
  simp_all [core.slice.iter.IteratorIterMut.next, Slice.len, WP.spec_ok, Slice.setAtNat,
            Array.from_slice]
  apply Subtype.ext
  show [_, _, _, _] = [_, _, _, _]
  simp only [List.cons_eq_cons, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Std.UScalar.eq_of_val_eq; assumption)

/-- `mul_assign` on the 4-element zero array, times 4. Each 0 * 4 = 0. -/
@[step]
theorem mul_assign_zero4_4 :
    algo.U32X4.Insts.CoreOpsArithMulAssignU32.mul_assign
      (Array.repeat 4#usize 0#u32) 4#u32 ⦃ r => r = Array.repeat 4#usize 0#u32 ⦄ := by
  unfold algo.U32X4.Insts.CoreOpsArithMulAssignU32.mul_assign
  simp [Array.to_slice_mut, core.slice.Slice.iter_mut, lift]
  unfold algo.U32X4.Insts.CoreOpsArithMulAssignU32.mul_assign_loop
  simp [core.slice.iter.IteratorIterMut.next, Slice.len, Array.to_slice, Array.repeat]
  step
  unfold algo.U32X4.Insts.CoreOpsArithMulAssignU32.mul_assign_loop
  simp [core.slice.iter.IteratorIterMut.next, Slice.len]
  step
  unfold algo.U32X4.Insts.CoreOpsArithMulAssignU32.mul_assign_loop
  simp [core.slice.iter.IteratorIterMut.next, Slice.len]
  step
  unfold algo.U32X4.Insts.CoreOpsArithMulAssignU32.mul_assign_loop
  simp [core.slice.iter.IteratorIterMut.next, Slice.len]
  step
  unfold algo.U32X4.Insts.CoreOpsArithMulAssignU32.mul_assign_loop
  simp_all [core.slice.iter.IteratorIterMut.next, Slice.len, WP.spec_ok, Slice.setAtNat,
            Array.from_slice]
  apply Subtype.ext
  show [_, _, _, _] = [_, _, _, _]
  simp only [List.cons_eq_cons, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Std.UScalar.eq_of_val_eq; assumption)

/-- `chunks_exact` on an empty slice with positive chunk size returns an iterator
    over an empty chunks list and empty remainder. -/
@[step]
theorem chunks_exact_empty {T : Type} (s : Slice T) (chunk_size : Std.Usize)
    (hs : s.val = []) (hn : chunk_size.val > 0) :
    core.slice.Slice.chunks_exact s chunk_size ⦃ iter =>
      iter.chunks = [] ∧ iter.remainder.val = [] ⦄ := by
  unfold core.slice.Slice.chunks_exact
  simp [hs, hn]
  unfold List.toChunksExact
  simp [hn]

/-- `compute` doesn't panic on empty input — no overflow, no out-of-bounds. -/
theorem compute_empty_no_panic (self : Adler32) :
    algo.Adler32.compute self (Slice.new Std.U8) ⦃ _ => True ⦄ := by
  unfold algo.Adler32.compute
  simp [Slice.new, Slice.len, lift,
        algo.Adler32.compute.MOD, algo.Adler32.compute.CHUNK_SIZE]
  repeat (first | step | simp_all | scalar_tac)




#print axioms compute_empty_no_panic

end Adler
