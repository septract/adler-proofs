import Adler.Funs

/-! # Base specs for Adler correctness proofs

Shared definitions and **value-tracking** `@[step]`-tagged specs for proofs
about the Aeneas-extracted `Adler32::compute`. Used by `Adler.Correctness`
to prove `compute_refines_compute_pure` (Theorem 1).

## What's here

* `MOD = 65521`, `CHUNK_SIZE = 22208` — the algorithm constants.
* `U32X4.allLt` — element-wise bound predicate for length-4 `U32` arrays.
* `allLt_to_iter_bound`, `combine_iter_bound` — bridges from per-index
  bounds to the `Array.to_slice` element-bound form expected by
  `compute_loop2/3`'s precondition.
* `List.toChunksExact_{fst_length, chunk_length_eq, snd_length}` — facts
  about Aeneas's `List.toChunksExact` chunker, lifted out of the Aeneas
  `Slice.chunks_exact` postcondition.
* `chunks_exact_spec` — `@[step]`-tagged WP spec for `Slice.chunks_exact`,
  exposing `iter.chunks.length`, `iter.remainder.length`, and the
  per-chunk length equality (the latter is what lets `step` discharge the
  `hcl` precondition of the inner-loop wrappers automatically).
* `U32X4_rem_assign_value_spec` — value-tracking `rem_assign` spec
  (each element of the result equals `v[i] % m`).
* `U32X4_mul_assign_spec`, `U32X4_add_assign_spec`, `U32X4_from_spec`,
  `slice_iter_spec` — value-tracking specs for the other primitives.

## Why a separate `BaseSpecs` sub-namespace

`PanicFreedom.lean` independently declares `slice_iter_spec`, `MOD`,
`CHUNK_SIZE`, `U32X4.allLt`, `U32X4_rem_assign_spec`, etc., but with
**bounds-only** postconditions — strong enough for panic-freedom, not strong
enough for value tracking. The two sets of names would collide at top
level, so this file's contents live under `Adler.BaseSpecs`. Files that need
the value-tracking versions `open BaseSpecs`; files that need only
panic-freedom (`PanicFreedom`) get the bounds-only `Adler.*` versions
directly. The build aggregates both via `Adler.lean`. -/

namespace Adler
namespace BaseSpecs

open Aeneas Aeneas.Std Result

abbrev MOD : Nat := 65521
abbrev CHUNK_SIZE : Nat := 5552 * 4

/-! ## Bounds helpers -/

/-- Element-wise bound predicate (abbrev → unfolds automatically for type matching). -/
abbrev U32X4.allLt (v : algo.U32X4) (b : Nat) : Prop :=
  (v.val[0]!).val < b ∧ (v.val[1]!).val < b ∧ (v.val[2]!).val < b ∧ (v.val[3]!).val < b

theorem U32X4.allLt_repeat_zero (n : Nat) (hn : 0 < n) :
    U32X4.allLt (Array.repeat 4#usize 0#u32) n := by
  simp [U32X4.allLt, Array.repeat]; omega

/-! ## Bridge helpers — bridge per-index bounds to `Array.to_slice` element bounds. -/

theorem allLt_to_iter_bound (v : algo.U32X4) (b : Nat)
    (h0 : (v.val[0]).val < b) (h1 : (v.val[1]).val < b)
    (h2 : (v.val[2]).val < b) (h3 : (v.val[3]).val < b) :
    ((Array.to_slice v).val[0]!).val ≤ b ∧
    ((Array.to_slice v).val[1]!).val ≤ b ∧
    ((Array.to_slice v).val[2]!).val ≤ b ∧
    ((Array.to_slice v).val[3]!).val ≤ b := by
  have hlen : v.val.length = 4 := v.property
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Array.val_to_slice] <;> omega

/-- For the 4-array built by 3 sets on top of `b_vec3` (where `b_vec3[i] = b_vec2[i]*4`)
    plus the +`(MOD - a_vec2[i])*i` adjustments at indices 1, 2, 3, each element ≤ 458643. -/
theorem combine_iter_bound
    (b_vec2 a_vec2 b_vec3 : algo.U32X4) (i14 i19 i24 : Std.U32)
    (hbv0 : (b_vec2.val[0]).val < 65521) (hbv1 : (b_vec2.val[1]).val < 65521)
    (hbv2 : (b_vec2.val[2]).val < 65521) (hbv3 : (b_vec2.val[3]).val < 65521)
    (_hav0 : (a_vec2.val[0]).val < 65521) (hav1 : (a_vec2.val[1]).val < 65521)
    (hav2 : (a_vec2.val[2]).val < 65521) (hav3 : (a_vec2.val[3]).val < 65521)
    (hbv3_0 : (b_vec3.val[0]).val = (b_vec2.val[0]).val * 4)
    (_hbv3_1 : (b_vec3.val[1]).val = (b_vec2.val[1]).val * 4)
    (_hbv3_2 : (b_vec3.val[2]).val = (b_vec2.val[2]).val * 4)
    (_hbv3_3 : (b_vec3.val[3]).val = (b_vec2.val[3]).val * 4)
    (hi14 : i14.val = (b_vec2.val[1]).val * 4 + (65521 - (a_vec2.val[1]).val))
    (hi19 : i19.val = (b_vec2.val[2]).val * 4 + (65521 - (a_vec2.val[2]).val) * 2)
    (hi24 : i24.val = (b_vec2.val[3]).val * 4 + (65521 - (a_vec2.val[3]).val) * 3) :
    ((Array.to_slice (((b_vec3.set 1#usize i14).set 2#usize i19).set 3#usize i24)).val[0]!).val ≤ 458643 ∧
    ((Array.to_slice (((b_vec3.set 1#usize i14).set 2#usize i19).set 3#usize i24)).val[1]!).val ≤ 458643 ∧
    ((Array.to_slice (((b_vec3.set 1#usize i14).set 2#usize i19).set 3#usize i24)).val[2]!).val ≤ 458643 ∧
    ((Array.to_slice (((b_vec3.set 1#usize i14).set 2#usize i19).set 3#usize i24)).val[3]!).val ≤ 458643 := by
  have hlen : b_vec3.val.length = 4 := b_vec3.property
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Array.val_to_slice, Array.set_val_eq]
  · omega
  · omega
  · omega
  · omega

/-! ## Helper specs (general-purpose) -/

/-- `Slice.iter s` produces `⟨s, 0⟩`. -/
@[step]
theorem slice_iter_spec {T : Type} (s : Slice T) :
    core.slice.Slice.iter s ⦃ iter => iter = ⟨s, 0⟩ ⦄ := by
  unfold core.slice.Slice.iter; simp [WP.spec_ok]

theorem List.toChunksExact_fst_length {α : Type} {n : Nat} (hn : 0 < n) (l : List α) :
    (List.toChunksExact n hn l).1.length = l.length / n := by
  unfold List.toChunksExact
  by_cases h : l.length < n
  · simp [h, Nat.div_eq_of_lt h]
  · simp [h]
    have h' : n ≤ l.length := Nat.not_lt.mp h
    have ih := toChunksExact_fst_length hn (l.drop n)
    simp [ih, List.length_drop]
    have hadd := Nat.add_div_right (l.length - n) hn
    rw [Nat.sub_add_cancel h'] at hadd
    omega
termination_by l.length
decreasing_by simp [List.length_drop]; omega

theorem List.toChunksExact_chunk_length_eq {α : Type} {n : Nat} (hn : 0 < n) (l : List α) :
    ∀ c ∈ (List.toChunksExact n hn l).1, c.length = n := by
  unfold List.toChunksExact
  by_cases h : l.length < n
  · simp [h]
  · simp [h]; refine ⟨?_, ?_⟩
    · have h' : n ≤ l.length := Nat.not_lt.mp h
      simp [h']
    · intro c hc
      exact toChunksExact_chunk_length_eq hn _ c hc
termination_by l.length
decreasing_by simp [List.length_drop]; omega

theorem List.toChunksExact_snd_length {α : Type} {n : Nat} (hn : 0 < n) (l : List α) :
    (List.toChunksExact n hn l).2.length = l.length % n := by
  unfold List.toChunksExact
  by_cases h : l.length < n
  · simp [h]; exact (Nat.mod_eq_of_lt h).symm
  · simp [h]
    have h' : n ≤ l.length := Nat.not_lt.mp h
    have ih := toChunksExact_snd_length hn (l.drop n)
    simp [ih, List.length_drop]
    have hmod := Nat.add_mod_right (l.length - n) n
    rw [Nat.sub_add_cancel h'] at hmod
    omega
termination_by l.length
decreasing_by simp [List.length_drop]; omega

/-- Value-tracking spec for `chunks_exact`. The result's `chunks.map (·.val)`
    is exactly `toChunksExact n hn s.val |>.1`, and the remainder is
    `... |>.2`. Plus the usual length and uniform-chunk-length facts. -/
@[step]
theorem chunks_exact_spec {T : Type} (s : Slice T) (chunk_size : Std.Usize)
    (hn : 0 < chunk_size.val) :
    core.slice.Slice.chunks_exact s chunk_size ⦃ iter =>
      iter.chunks.map (·.val) = (List.toChunksExact chunk_size.val hn s.val).1 ∧
      iter.remainder.val = (List.toChunksExact chunk_size.val hn s.val).2 ∧
      iter.chunks.length = s.val.length / chunk_size.val ∧
      iter.remainder.val.length = s.val.length % chunk_size.val ∧
      ∀ c ∈ iter.chunks, c.val.length = chunk_size.val ⦄ := by
  unfold core.slice.Slice.chunks_exact
  simp [hn, WP.spec_ok]
  refine ⟨?_, ?_, ?_⟩
  · have := List.toChunksExact_fst_length hn s.val
    simpa using this
  · exact List.toChunksExact_snd_length hn s.val
  · intro c c' hc' heq
    have := List.toChunksExact_chunk_length_eq hn s.val c' hc'
    simp [← heq, this]

/-- `U32X4.rem_assign` by positive `m`: result is element-wise `original % m`.

    Value-tracking variant of PanicFreedom's bounds-only `U32X4_rem_assign_spec`
    (which only states `allLt v' m.val`). The two share a namespace once both
    files are imported, so this one is renamed to coexist; `Adler.Correctness`
    dispatches it via `step with U32X4_rem_assign_value_spec`. -/
@[step]
theorem U32X4_rem_assign_value_spec (v : algo.U32X4) (m : Std.U32) (hm : 0 < m.val) :
    algo.U32X4.Insts.CoreOpsArithRemAssignU32.rem_assign v m ⦃ v' =>
      (v'.val[0]!).val = (v.val[0]!).val % m.val ∧
      (v'.val[1]!).val = (v.val[1]!).val % m.val ∧
      (v'.val[2]!).val = (v.val[2]!).val % m.val ∧
      (v'.val[3]!).val = (v.val[3]!).val % m.val ⦄ := by
  unfold algo.U32X4.Insts.CoreOpsArithRemAssignU32.rem_assign
  simp [Array.to_slice_mut, core.slice.Slice.iter_mut, lift]
  unfold algo.U32X4.Insts.CoreOpsArithRemAssignU32.rem_assign_loop
  simp [core.slice.iter.IteratorIterMut.next, Slice.len, Array.to_slice]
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
  simp [core.slice.iter.IteratorIterMut.next, Slice.len]
  simp_all [Slice.setAtNat]
  refine ⟨rfl, rfl, rfl⟩

/-- `U32X4.mul_assign` by k: each component = original × k (overflow check on all). -/
@[step]
theorem U32X4_mul_assign_spec (v : algo.U32X4) (k : Std.U32)
    (h0 : (v.val[0]!).val * k.val ≤ Std.U32.max)
    (h1 : (v.val[1]!).val * k.val ≤ Std.U32.max)
    (h2 : (v.val[2]!).val * k.val ≤ Std.U32.max)
    (h3 : (v.val[3]!).val * k.val ≤ Std.U32.max) :
    algo.U32X4.Insts.CoreOpsArithMulAssignU32.mul_assign v k ⦃ v' =>
      (v'.val[0]!).val = (v.val[0]!).val * k.val ∧
      (v'.val[1]!).val = (v.val[1]!).val * k.val ∧
      (v'.val[2]!).val = (v.val[2]!).val * k.val ∧
      (v'.val[3]!).val = (v.val[3]!).val * k.val ⦄ := by
  unfold algo.U32X4.Insts.CoreOpsArithMulAssignU32.mul_assign
  simp [Array.to_slice_mut, core.slice.Slice.iter_mut, lift]
  simp_all
  unfold algo.U32X4.Insts.CoreOpsArithMulAssignU32.mul_assign_loop
  simp [core.slice.iter.IteratorIterMut.next, Slice.len, Array.to_slice]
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
  simp [core.slice.iter.IteratorIterMut.next, Slice.len]
  simp_all [Slice.setAtNat]
  omega

/-- `U32X4.add_assign`: each component is original + w (overflow check on all). -/
@[step]
theorem U32X4_add_assign_spec (v w : algo.U32X4)
    (h0 : (v.val[0]!).val + (w.val[0]!).val ≤ Std.U32.max)
    (h1 : (v.val[1]!).val + (w.val[1]!).val ≤ Std.U32.max)
    (h2 : (v.val[2]!).val + (w.val[2]!).val ≤ Std.U32.max)
    (h3 : (v.val[3]!).val + (w.val[3]!).val ≤ Std.U32.max) :
    algo.U32X4.Insts.CoreOpsArithAddAssignU32X4.add_assign v w ⦃ v' =>
      (v'.val[0]!).val = (v.val[0]!).val + (w.val[0]!).val ∧
      (v'.val[1]!).val = (v.val[1]!).val + (w.val[1]!).val ∧
      (v'.val[2]!).val = (v.val[2]!).val + (w.val[2]!).val ∧
      (v'.val[3]!).val = (v.val[3]!).val + (w.val[3]!).val ⦄ := by
  have h01 : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := by
    show UScalar.add _ _ = _
    simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
          Result.ofOption, UScalar.ofNatCore]
    split_ifs with hb
    · simp [UScalar.val]
    · exfalso; apply hb; simp [UScalar.val]
      cases System.Platform.numBits_eq <;> simp_all
  have h11 : (1#usize + 1#usize : Result Std.Usize) = ok 2#usize := by
    show UScalar.add _ _ = _
    simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
          Result.ofOption, UScalar.ofNatCore]
    split_ifs with hb
    · simp [UScalar.val]
    · exfalso; apply hb; simp [UScalar.val]
      cases System.Platform.numBits_eq <;> simp_all
  have h21 : (2#usize + 1#usize : Result Std.Usize) = ok 3#usize := by
    show UScalar.add _ _ = _
    simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
          Result.ofOption, UScalar.ofNatCore]
    split_ifs with hb
    · simp [UScalar.val]
    · exfalso; apply hb; simp [UScalar.val]
      cases System.Platform.numBits_eq <;> simp_all
  have h31 : (3#usize + 1#usize : Result Std.Usize) = ok 4#usize := by
    show UScalar.add _ _ = _
    simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
          Result.ofOption, UScalar.ofNatCore]
    split_ifs with hb
    · simp [UScalar.val]
    · exfalso; apply hb; simp [UScalar.val]
      cases System.Platform.numBits_eq <;> simp_all
  unfold algo.U32X4.Insts.CoreOpsArithAddAssignU32X4.add_assign
  unfold algo.U32X4.Insts.CoreOpsArithAddAssignU32X4.add_assign_loop
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize.forward_checked,
        show core.cmp.impls.PartialOrdUsize.lt 0#usize 4#usize = true from by decide,
        Usize.checked_add, core.num.checked_add_UScalar, Option.ofResult, h01]
  step
  step
  step
  step
  unfold algo.U32X4.Insts.CoreOpsArithAddAssignU32X4.add_assign_loop
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize.forward_checked,
        show core.cmp.impls.PartialOrdUsize.lt 1#usize 4#usize = true from by decide,
        Usize.checked_add, core.num.checked_add_UScalar, Option.ofResult, h11]
  step
  step
  step
  · simp_all [Std.Array.set]
  step
  unfold algo.U32X4.Insts.CoreOpsArithAddAssignU32X4.add_assign_loop
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize.forward_checked,
        show core.cmp.impls.PartialOrdUsize.lt 2#usize 4#usize = true from by decide,
        Usize.checked_add, core.num.checked_add_UScalar, Option.ofResult, h21]
  step
  step
  step
  · simp_all [Std.Array.set]
  step
  unfold algo.U32X4.Insts.CoreOpsArithAddAssignU32X4.add_assign_loop
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize.forward_checked,
        show core.cmp.impls.PartialOrdUsize.lt 3#usize 4#usize = true from by decide,
        Usize.checked_add, core.num.checked_add_UScalar, Option.ofResult, h31]
  step
  step
  step
  · simp_all [Std.Array.set]
  step
  unfold algo.U32X4.Insts.CoreOpsArithAddAssignU32X4.add_assign_loop
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize.forward_checked,
        show core.cmp.impls.PartialOrdUsize.lt 4#usize 4#usize = false from by decide,
        WP.spec_ok]
  simp_all [Std.Array.set]

/-- For any `b : U8`, the U32 obtained by widening `b.bv` to 32 bits has `.val = b.val`. -/
private theorem u32_of_u8_setWidth_val (b : Std.U8) :
    ((BitVec.setWidth 32 b.bv : BitVec 32)#uscalar : Std.U32).val = b.val := by
  show (BitVec.setWidth 32 b.bv).toNat = b.val
  rw [BitVec.toNat_setWidth]
  have h := b.hBounds
  simp [UScalarTy.numBits] at h
  show b.bv.toNat % 2^32 = b.val
  have h32 : b.val < 2^32 := by show b.bv.toNat < 2^32; omega
  show b.bv.toNat % 2^32 = b.bv.toNat
  omega

/-- `U32X4.from` on a 4-element byte slice produces a U32X4 whose elements are
    the U32 casts of the input bytes (each ≤ 255). -/
@[step]
theorem U32X4_from_spec (bytes : Slice Std.U8) (hlen : bytes.val.length = 4) :
    algo.U32X4.from bytes ⦃ v =>
      (v.val[0]!).val = (bytes.val[0]!).val ∧
      (v.val[1]!).val = (bytes.val[1]!).val ∧
      (v.val[2]!).val = (bytes.val[2]!).val ∧
      (v.val[3]!).val = (bytes.val[3]!).val ⦄ := by
  unfold algo.U32X4.from
  simp [lift, core.convert.num.FromU32U8.from]
  step
  step
  step
  step
  simp_all [Array.make]
  exact ⟨u32_of_u8_setWidth_val _, u32_of_u8_setWidth_val _,
         u32_of_u8_setWidth_val _, u32_of_u8_setWidth_val _⟩

end BaseSpecs
end Adler
