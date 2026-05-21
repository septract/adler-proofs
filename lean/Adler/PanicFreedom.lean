import Adler.Funs

/-! # Panic-freedom of `Adler32::compute` on all valid input slices

Main theorem: **`compute_no_panic`** — `algo.Adler32.compute` returns `ok _`
for every `(self : Adler32, bytes : Slice U8)`. Zero `sorry`s, against the
actual Aeneas-extracted Lean definition (`partial_fixpoint`, not abstracted).

## What the underlying Rust algorithm does

```
fn compute(self, bytes: &[u8]) -> Self {
  let (a, b) = (self.a as u32, self.b as u32);                  -- a,b ≤ U16.max = 65535
  let (full, rem) = bytes.split_at(bytes.len() - bytes.len()%4); -- |full| % 4 = 0
  let (chunked, rem_chunk) =                                    -- chunked: CHUNK_SIZE × n
    full.split_at(full.len() - full.len() % CHUNK_SIZE);        -- rem_chunk < CHUNK_SIZE
  let a_vec = U32X4([0;4]); let b_vec = U32X4([0;4]);

  for chunk in chunked.chunks_exact(CHUNK_SIZE) {            ── compute_loop0       (outer)
    for sub in chunk.chunks_exact(4) {                       ── compute_loop0_loop0 (inner)
      a_vec += U32X4::from(sub);
      b_vec += a_vec;
    }
    b += CHUNK_SIZE * a;  a_vec %= MOD;  b_vec %= MOD;  b %= MOD;
  }

  for sub in rem_chunk.chunks_exact(4) {                     ── compute_loop1
    a_vec += U32X4::from(sub);  b_vec += a_vec;
  }
  b += rem_chunk.len() * a;  a_vec %= MOD;  b_vec %= MOD;  b %= MOD;  b_vec *= 4;
  /* hand-unrolled adjustments to b_vec[1..4] */

  for av in a_vec.iter() { a += av; }                        ── compute_loop2
  for bv in adjust(b_vec).iter() { b += bv; }                ── compute_loop3
  for byte in rem.iter() { a += byte as u32; b += a; }       ── compute_loop4

  a %= MOD; b %= MOD;  Self { a: a as u16, b: b as u16 }
}
```

Constants: `MOD = 65521`, `CHUNK_SIZE = 5552 * 4 = 22208`. Both `a_vec`/`b_vec`
are length-4 `U32` arrays maintained as parallel accumulators that fold back
into `a`/`b` via `compute_loop2`/`compute_loop3`.

## Proof structure

```
                     compute_no_panic              <-- main theorem
                          │
            ┌─────────────┼─────────────┬───────────┬─────────────┐
            ▼             ▼             ▼           ▼             ▼
   compute_loop0_safe  loop1_safe   loop2_safe  loop3_safe   loop4_safe
            │             │             │           │             │
            ▼             ▼             ▼           ▼             ▼
        loop0_safe_aux  loop1_safe_aux  ...        ...         ...      <-- induction
            │
            ▼
   compute_loop0_loop0_safe   (inner loop wrapper, structurally identical
            │                  to compute_loop1_safe — see "Duplication" below)
            ▼
   compute_loop0_loop0_safe_aux

   Element specs used at @[step] dispatch sites:
     * U32X4_from_spec          — chunk of length 4 ⇒ result has elem i = chunk[i].val
     * U32X4_add_assign_spec    — bound-respecting elementwise add
     * U32X4_rem_assign_spec    — result has each elem < m  (for m > 0)
     * U32X4_mul_assign_spec    — elementwise mul, bound-respecting
     * chunks_exact_spec        — exposes chunk count, remainder length, AND
                                  the invariant ∀ c ∈ iter.chunks, c.length = chunk_size
```

Each `_safe_aux` is induction on a `Nat` bound `n` ≥ `iter.chunks.length`. The
zero case discharges the empty-iter base; the succ case unfolds one iteration,
steps through the body, and recurses with `k`.

## Bound analysis (the actual arithmetic)

The non-trivial work is showing the `U32` additions don't overflow. After `n`
iterations of the inner loop, each `a_vec[i]` has grown by at most `n·255`
(sum of byte-sized increments), so the loop invariant is

  `a_vec[i].val + (remaining)·255 ≤ U32.max`.

For `b_vec[i]` we use the triangle-number identity: the `j`-th iteration adds
some `a_vec_j[i] ≤ a_vec_0[i] + j·255`, so summing over `n` iterations,

  `b_vec_n[i] ≤ b_vec_0[i] + n·a_vec_0[i] + 255·n·(n+1)/2`.

The `succ` step of each aux uses the identity
`255·(k+1)·(k+2)/2 = 255·k·(k+1)/2 + 255·(k+1)` to weaken
`hbvec` at `k+1` into the form usable for the recursive call at `k`.

Concrete worst-case bounds for the outer/inner combo:
* `compute_loop0_loop0` (inner): `n = 5552`. `a_vec` reaches ≤ MOD + 5552·255
  ≈ 1.5 M; `b_vec` reaches ≤ MOD + 5552·MOD + 255·5552·5553/2 ≈ 4.3 G.
  The tight `b_vec` bound is `≤ U32.max = 4,294,967,295`.
* `compute_loop1`: `n = 5551` (one fewer iteration possible after the outer
  loop, because `rem_chunk.len() < CHUNK_SIZE` so `≤ 5551` sub-chunks of 4).
* `compute_loop2/3/4`: each bounded by 4 iterations.

## Why the inner/outer loop bodies are duplicated

Aeneas emits `compute_loop1` and `compute_loop0_loop0` as **textually identical
definitions** (modulo the recursive-call name). They are not provably equal in
Lean without partial-fixpoint extensionality, so we have two parallel proofs
(`compute_loop1_safe_aux` ↔ `compute_loop0_loop0_safe_aux`) with identical
bodies. A unified abstraction would need an explicit "loop body" parameter and
a stronger fixpoint principle; the duplication is the pragmatic choice.

## Range-iterator literal addition (the `U32X4_add_assign_spec` quirk)

`add_assign` iterates a `core.ops.range.Range` of `Usize`, which Aeneas
extracts using `Step::forward_checked`. Stepping through it requires the
equations `(k#usize + 1#usize : Result Std.Usize) = ok (k+1)#usize` for
`k ∈ {0,1,2,3}`. These are *not* `rfl` because `UScalar.add` carries a bound
proof obligation that doesn't compute. The fix: `cases System.Platform.numBits_eq`
to split on 32- vs 64-bit `Usize` and discharge with `omega`/`simp_all`.

## Auxiliary structure

The bridge lemmas at the top (`allLt_to_iter_bound`, `combine_iter_bound`) feed
the bound expectations of `compute_loop2_safe`/`compute_loop3_safe` after the
hand-unrolled `b_vec` adjustments; they're called explicitly via `case hv0 =>`
in `compute_no_panic`. The other element specs are `@[step]`-tagged so the
Aeneas `step` tactic dispatches them automatically.

The `chunks_exact_spec` carries three conjuncts: chunk count, remainder length,
and the all-chunks-have-exact-length-chunk_size invariant. The third is what
lets us discharge the `hcl_outer`/`hcl` preconditions of the loop wrappers
automatically: `step` finds the conjunct in scope and routes it.

`compute_loop0_loop0` and `compute_loop1` close their postcondition with
`⦃ _ => True ⦄` because nothing downstream consumes their results' bounds
*as bounds*; we only need panic-freedom. `compute_loop0_safe`, in contrast,
preserves `a_vec, b_vec < MOD` and `b ≤ 65535` because the outer loop iterates
and the next call site needs those invariants. -/

namespace Adler

open Aeneas Aeneas.Std Result
open algo.Adler32 (compute compute_loop0 compute_loop0_loop0 compute_loop1
                   compute_loop2 compute_loop3 compute_loop4)

abbrev MOD : Nat := 65521
abbrev CHUNK_SIZE : Nat := 5552 * 4

/-! ## Bounds helpers — exposed as `@[scalar_tac_simps]` so scalar_tac picks them up. -/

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

/-- `chunks_exact` succeeds for positive chunk size; chunks are exactly `chunk_size` long. -/
@[step]
theorem chunks_exact_spec {T : Type} (s : Slice T) (chunk_size : Std.Usize)
    (hn : 0 < chunk_size.val) :
    core.slice.Slice.chunks_exact s chunk_size ⦃ iter =>
      iter.chunks.length = s.val.length / chunk_size.val ∧
      iter.remainder.val.length = s.val.length % chunk_size.val ∧
      ∀ c ∈ iter.chunks, c.val.length = chunk_size.val ⦄ := by
  unfold core.slice.Slice.chunks_exact
  simp [hn, WP.spec_ok]
  refine ⟨?_, List.toChunksExact_snd_length hn s.val, ?_⟩
  · have := List.toChunksExact_fst_length hn s.val
    simpa using this
  · intro c c' hc' heq
    have := List.toChunksExact_chunk_length_eq hn s.val c' hc'
    simp [← heq, this]

/-- `U32X4.rem_assign` by positive m: result element-wise < m.
    New structure: rem_assign_loop is wrapped in `loop` combinator, body in a separate
    `rem_assign_loop.body`. Each iteration: unfold loop + body, simp the iter.next, step the `%`. -/
@[step]
theorem U32X4_rem_assign_spec (v : algo.U32X4) (m : Std.U32) (hm : 0 < m.val) :
    algo.U32X4.Insts.CoreOpsArithRemAssignU32.rem_assign v m ⦃ v' => U32X4.allLt v' m.val ⦄ := by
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
  simp_all [Slice.setAtNat, Array.from_slice, U32X4.allLt]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Nat.mod_lt _ hm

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

/-- `U32X4.add_assign`: each component is original + w (overflow check on all).
    NOTE: the proof body needs more work — Range iter's `next` has nested
    `Option.ofResult (... + ...)` that requires careful evaluation. -/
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
  -- Range iter's `next` produces `Usize.checked_add k 1` for k∈{0,1,2,3}.
  -- Establish those four equations up front; then unfold add_assign_loop 5 times.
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
  -- Per-iteration step block: dispatches index_usize, U32 add (with hmax via
  -- simp_all over Std.Array.set), and Array.update. The `try`/`done` combinator
  -- only closes the hmax side-condition, leaving the main `a` branch open.
  -- Iteration 0 (i=0): self unchanged so `a[i] = v[i]` directly; step closes hmax.
  unfold algo.U32X4.Insts.CoreOpsArithAddAssignU32X4.add_assign_loop
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize.forward_checked,
        show core.cmp.impls.PartialOrdUsize.lt 0#usize 4#usize = true from by decide,
        Usize.checked_add, core.num.checked_add_UScalar, Option.ofResult, h01]
  step
  step
  step
  step
  -- Iterations 1–3: after each iter's `simp` unfolds the next chunk's body,
  -- the first `step` invokes index_usize on the previously-updated array;
  -- `simp_all` is needed before that step to rewrite `(v.set j _)[i]` back to
  -- `v[i]` (for i ≠ j) so the bound hypothesis matches and `step` discharges hmax.
  -- Iteration 1 (i=1): on the third step (U32 add), `step` produces a `hmax`
  -- subgoal `a[1]! + w[1]! ≤ max` where `a = v.set 0 _`. Discharge it via
  -- `simp_all [Std.Array.set]` (rewrites `a[1]!` to `v[1]!`, matches h1).
  unfold algo.U32X4.Insts.CoreOpsArithAddAssignU32X4.add_assign_loop
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize.forward_checked,
        show core.cmp.impls.PartialOrdUsize.lt 1#usize 4#usize = true from by decide,
        Usize.checked_add, core.num.checked_add_UScalar, Option.ofResult, h11]
  step
  step
  step
  · simp_all [Std.Array.set]
  step
  -- Iteration 2 (i=2):
  unfold algo.U32X4.Insts.CoreOpsArithAddAssignU32X4.add_assign_loop
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize.forward_checked,
        show core.cmp.impls.PartialOrdUsize.lt 2#usize 4#usize = true from by decide,
        Usize.checked_add, core.num.checked_add_UScalar, Option.ofResult, h21]
  step
  step
  step
  · simp_all [Std.Array.set]
  step
  -- Iteration 3 (i=3):
  unfold algo.U32X4.Insts.CoreOpsArithAddAssignU32X4.add_assign_loop
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize.forward_checked,
        show core.cmp.impls.PartialOrdUsize.lt 3#usize 4#usize = true from by decide,
        Usize.checked_add, core.num.checked_add_UScalar, Option.ofResult, h31]
  step
  step
  step
  · simp_all [Std.Array.set]
  step
  -- Iteration 4 (i=4): terminates with `none`.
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

/-! ## compute_loop_N specs — postconditions designed for chaining. -/

/-- Auxiliary for compute_loop4_safe: induction on bound `n`. -/
private theorem compute_loop4_safe_aux (n : Nat) (iter : core.slice.iter.Iter Std.U8)
    (a b : Std.U32) (hlen : iter.slice.val.length - iter.i ≤ n)
    (ha : a.val + n * 255 ≤ Std.U32.max)
    (hb : b.val + n * a.val + 255 * n * (n + 1) / 2 ≤ Std.U32.max) :
    compute_loop4 iter a b ⦃ _ => True ⦄ := by
  induction n generalizing iter a b with
  | zero =>
    have h : iter.i ≥ iter.slice.val.length := by omega
    unfold algo.Adler32.compute_loop4
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len,
          show ¬ iter.i < iter.slice.val.length from Nat.not_lt.mpr h, WP.spec_ok]
  | succ k ih =>
    unfold algo.Adler32.compute_loop4
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len]
    by_cases hlt : iter.i < iter.slice.val.length
    · simp [hlt, lift]
      have hbyte : (iter.slice.val[iter.i]).val ≤ 255 := by
        have := (iter.slice.val[iter.i]).hBounds
        simp [UScalarTy.numBits] at this
        omega
      step
      step
      apply ih
      · simp; omega
      · simp_all; scalar_tac +nonLin
      · have htri : 255 * (k+1) * (k+1+1) / 2 = 255 * k * (k+1) / 2 + 255 * (k+1) := by
          have h1 : 255 * (k+1) * (k+1+1) = 255 * k * (k+1) + 255 * (k+1) * 2 := by ring
          rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
        simp only [show ∀ (x : Std.U8), (core.convert.num.FromU32U8.from x).val = x.val
                   from fun x => by simp] at a1_post
        rw [htri] at hb
        generalize hbv : iter.slice.val[iter.i].val = byte_val at *
        have key : ↑b1 + k * ↑a1 + 255*k*(k+1)/2
                = ↑b + (k+1) * ↑a + (k+1) * byte_val + 255*k*(k+1)/2 := by
          rw [b1_post, a1_post]; ring
        rw [key]
        have h_mul : (k+1) * byte_val ≤ 255 * (k+1) := by
          have := Nat.mul_le_mul_left (k+1) hbyte
          linarith
        omega
    · simp [hlt, WP.spec_ok]

theorem compute_loop4_safe (iter : core.slice.iter.Iter Std.U8) (a b : Std.U32)
    (hlen : iter.slice.val.length - iter.i ≤ 3)
    (ha : a.val + 765 ≤ Std.U32.max)
    (hb : b.val + 3 * a.val + 1530 ≤ Std.U32.max) :
    compute_loop4 iter a b ⦃ _ => True ⦄ := by
  apply compute_loop4_safe_aux 3 iter a b hlen
  · scalar_tac
  · scalar_tac

/-- Tight inductive invariant: bound parametrized by `n` (the iter's remaining iters bound). -/
private theorem compute_loop2_safe_aux (n : Nat) (iter : core.slice.iter.Iter Std.U32)
    (a vmax : Std.U32)
    (hlen : iter.slice.val.length - iter.i ≤ n)
    (hv : ∀ i, iter.i ≤ i → i < iter.slice.val.length → (iter.slice.val[i]!).val ≤ vmax.val)
    (ha : a.val + n * vmax.val ≤ Std.U32.max) :
    compute_loop2 iter a ⦃ a' => a'.val ≤ a.val + n * vmax.val ⦄ := by
  induction n generalizing iter a with
  | zero =>
    have h : iter.i ≥ iter.slice.val.length := by omega
    unfold algo.Adler32.compute_loop2
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len,
          show ¬ iter.i < iter.slice.val.length from Nat.not_lt.mpr h, WP.spec_ok]
  | succ k ih =>
    unfold algo.Adler32.compute_loop2
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len]
    by_cases hlt : iter.i < iter.slice.val.length
    · simp [hlt]
      have h_elem_bang : (iter.slice.val[iter.i]!).val ≤ vmax.val :=
        hv iter.i (le_refl _) hlt
      have h_elem : (iter.slice.val[iter.i]'hlt).val ≤ vmax.val := by
        have heq : iter.slice.val[iter.i]'hlt = iter.slice.val[iter.i]! :=
          (getElem!_pos iter.slice.val iter.i hlt).symm
        rw [heq]; exact h_elem_bang
      step
      have h_a1_le : a1.val ≤ a.val + vmax.val := by
        have ha1 := a1_post; have he := h_elem; omega
      have h_succ_mul : (k + 1) * vmax.val = k * vmax.val + vmax.val := by ring
      have h_a1_bnd : a1.val + k * vmax.val ≤ Std.U32.max := by
        calc a1.val + k * vmax.val
            ≤ (a.val + vmax.val) + k * vmax.val := by omega
          _ = a.val + (k + 1) * vmax.val := by ring
          _ ≤ Std.U32.max := ha
      have ih_app : compute_loop2 { slice := iter.slice, i := iter.i + 1 } a1
                    ⦃ a' => a'.val ≤ a1.val + k * vmax.val ⦄ := by
        apply ih
        · show iter.slice.val.length - (iter.i + 1) ≤ k; omega
        · intro i hi hlt'
          have hi_simp : iter.i + 1 ≤ i := hi
          exact hv i (by omega) hlt'
        · exact h_a1_bnd
      have ⟨a', ha', hpa'⟩ := Aeneas.Std.WP.spec_imp_exists ih_app
      apply Aeneas.Std.WP.exists_imp_spec
      refine ⟨a', ha', ?_⟩
      calc a'.val
          ≤ a1.val + k * vmax.val := hpa'
        _ ≤ (a.val + vmax.val) + k * vmax.val := by omega
        _ = a.val + (k + 1) * vmax.val := by ring
    · simp [hlt, WP.spec_ok]

theorem compute_loop2_safe (iter : core.slice.iter.Iter Std.U32) (a : Std.U32)
    (h_i0 : iter.i = 0)
    (hlen : iter.slice.val.length - iter.i ≤ 4)
    (hv0 : (iter.slice.val[0]!).val ≤ MOD ∧ (iter.slice.val[1]!).val ≤ MOD ∧
           (iter.slice.val[2]!).val ≤ MOD ∧ (iter.slice.val[3]!).val ≤ MOD)
    (ha : a.val + 4 * MOD ≤ Std.U32.max) :
    compute_loop2 iter a ⦃ a' => a'.val ≤ a.val + 4 * MOD ⦄ := by
  have h_vmax : (65521#u32).val = MOD := by rfl
  have h_bnd : a.val + 4 * (65521#u32).val ≤ Std.U32.max := by rw [h_vmax]; exact ha
  apply compute_loop2_safe_aux 4 iter a 65521#u32 hlen ?_ h_bnd
  intro i hi hlt
  rw [h_vmax]
  have hi4 : i < 4 := by omega
  match i, hi4 with
  | 0, _ => exact hv0.1
  | 1, _ => exact hv0.2.1
  | 2, _ => exact hv0.2.2.1
  | 3, _ => exact hv0.2.2.2

/-- Tight inductive invariant for compute_loop3 (same shape as compute_loop2). -/
private theorem compute_loop3_safe_aux (n : Nat) (iter : core.slice.iter.Iter Std.U32)
    (b vmax : Std.U32)
    (hlen : iter.slice.val.length - iter.i ≤ n)
    (hv : ∀ i, iter.i ≤ i → i < iter.slice.val.length → (iter.slice.val[i]!).val ≤ vmax.val)
    (hb : b.val + n * vmax.val ≤ Std.U32.max) :
    compute_loop3 iter b ⦃ b' => b'.val ≤ b.val + n * vmax.val ⦄ := by
  induction n generalizing iter b with
  | zero =>
    have h : iter.i ≥ iter.slice.val.length := by omega
    unfold algo.Adler32.compute_loop3
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len,
          show ¬ iter.i < iter.slice.val.length from Nat.not_lt.mpr h, WP.spec_ok]
  | succ k ih =>
    unfold algo.Adler32.compute_loop3
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len]
    by_cases hlt : iter.i < iter.slice.val.length
    · simp [hlt]
      have h_elem_bang : (iter.slice.val[iter.i]!).val ≤ vmax.val :=
        hv iter.i (le_refl _) hlt
      have h_elem : (iter.slice.val[iter.i]'hlt).val ≤ vmax.val := by
        have heq : iter.slice.val[iter.i]'hlt = iter.slice.val[iter.i]! :=
          (getElem!_pos iter.slice.val iter.i hlt).symm
        rw [heq]; exact h_elem_bang
      step
      have h_b1_le : b1.val ≤ b.val + vmax.val := by
        have hb1 := b1_post; have he := h_elem; omega
      have h_b1_bnd : b1.val + k * vmax.val ≤ Std.U32.max := by
        calc b1.val + k * vmax.val
            ≤ (b.val + vmax.val) + k * vmax.val := by omega
          _ = b.val + (k + 1) * vmax.val := by ring
          _ ≤ Std.U32.max := hb
      have ih_app : compute_loop3 { slice := iter.slice, i := iter.i + 1 } b1
                    ⦃ b' => b'.val ≤ b1.val + k * vmax.val ⦄ := by
        apply ih
        · show iter.slice.val.length - (iter.i + 1) ≤ k; omega
        · intro i hi hlt'
          have hi_simp : iter.i + 1 ≤ i := hi
          exact hv i (by omega) hlt'
        · exact h_b1_bnd
      have ⟨b', hb', hpb'⟩ := Aeneas.Std.WP.spec_imp_exists ih_app
      apply Aeneas.Std.WP.exists_imp_spec
      refine ⟨b', hb', ?_⟩
      calc b'.val
          ≤ b1.val + k * vmax.val := hpb'
        _ ≤ (b.val + vmax.val) + k * vmax.val := by omega
        _ = b.val + (k + 1) * vmax.val := by ring
    · simp [hlt, WP.spec_ok]

theorem compute_loop3_safe (iter : core.slice.iter.Iter Std.U32) (b vmax : Std.U32)
    (h_i0 : iter.i = 0)
    (hlen : iter.slice.val.length - iter.i ≤ 4)
    (hv0 : (iter.slice.val[0]!).val ≤ vmax.val ∧ (iter.slice.val[1]!).val ≤ vmax.val ∧
           (iter.slice.val[2]!).val ≤ vmax.val ∧ (iter.slice.val[3]!).val ≤ vmax.val)
    (hb : b.val + 4 * vmax.val ≤ Std.U32.max) :
    compute_loop3 iter b ⦃ b' => b'.val ≤ b.val + 4 * vmax.val ⦄ := by
  apply compute_loop3_safe_aux 4 iter b vmax hlen ?_ hb
  intro i hi hlt
  have hi4 : i < 4 := by omega
  match i, hi4 with
  | 0, _ => exact hv0.1
  | 1, _ => exact hv0.2.1
  | 2, _ => exact hv0.2.2.1
  | 3, _ => exact hv0.2.2.2

/-- Inductive aux for compute_loop1 with tight bounds.
    Per iteration k remaining: each a_vec[i] grows by ≤ 255; b_vec[i] grows by ≤ a_vec_curr[i]. -/
private theorem compute_loop1_safe_aux (n : Nat)
    (iter : core.slice.iter.ChunksExact Std.U8) (a_vec b_vec : algo.U32X4)
    (hrem : iter.chunks.length ≤ n)
    (hcl : ∀ c ∈ iter.chunks, c.val.length = 4)
    (havec : ∀ i, i < 4 → (a_vec.val[i]!).val + n * 255 ≤ Std.U32.max)
    (hbvec : ∀ i, i < 4 →
      (b_vec.val[i]!).val + n * (a_vec.val[i]!).val + 255 * n * (n + 1) / 2 ≤ Std.U32.max) :
    compute_loop1 iter a_vec b_vec ⦃ _ => True ⦄ := by
  induction n generalizing iter a_vec b_vec with
  | zero =>
    have hempty : iter.chunks = [] := List.length_eq_zero_iff.mp (by omega)
    unfold algo.Adler32.compute_loop1
    simp [core.slice.iter.IteratorChunksExact.next, hempty, WP.spec_ok]
  | succ k ih =>
    unfold algo.Adler32.compute_loop1
    simp [core.slice.iter.IteratorChunksExact.next]
    by_cases hempty : iter.chunks = []
    · rw [hempty]; simp [WP.spec_ok]
    · obtain ⟨chunk, chunks, hchunks⟩ : ∃ chunk chunks, iter.chunks = chunk :: chunks := by
        cases h_eq : iter.chunks
        · exact absurd h_eq hempty
        · exact ⟨_, _, rfl⟩
      have hchunk_len : chunk.val.length = 4 := hcl chunk (by rw [hchunks]; exact List.mem_cons_self)
      have hchunks_len : ∀ c ∈ chunks, c.val.length = 4 := by
        intro c hc; exact hcl c (by rw [hchunks]; exact List.mem_cons_of_mem _ hc)
      rw [hchunks]
      simp
      -- Step the body: U32X4.from chunk, then two add_assigns; bounds discharge each hmax.
      -- Helper for the triangle identity used in all 4 b_vec hmax cases.
      have htri : 255 * (k+1) * (k+1+1) / 2 = 255 * k * (k+1) / 2 + 255 * (k+1) := by
        have h1 : 255 * (k+1) * (k+1+1) = 255 * k * (k+1) + 255 * (k+1) * 2 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
      have h_chunk_bnd : ∀ (j : Nat), (chunk.val[j]!).val < 256 := fun j => by
        have h := (chunk.val[j]!).hBounds
        show (chunk.val[j]!).val < 2 ^ UScalarTy.U8.numBits
        exact h
      have h255_0 := h_chunk_bnd 0
      have h255_1 := h_chunk_bnd 1
      have h255_2 := h_chunk_bnd 2
      have h255_3 := h_chunk_bnd 3
      -- U32X4.from chunk: hlen auto-discharged via hchunk_len.
      step
      -- a_vec += val: hmax side conditions auto-discharged via havec + h255_i + val_postN.
      step
      -- b_vec += a_vec1.
      step
      -- Recurse with ih at k.
      apply ih
      · -- Length constraint: chunks.length ≤ k since chunks = iter.chunks.tail and iter.chunks.length ≤ k+1.
        have : (chunk :: chunks).length ≤ k + 1 := hchunks.symm ▸ hrem
        simp at this; omega
      · -- All remaining chunks have length 4.
        exact hchunks_len
      · -- New havec: a_vec1[i] + k * 255 ≤ U32.max — split on i to use specific bounds.
        intro i hi
        match i, hi with
        | 0, _ =>
          have ha := havec 0 (by omega); rw [a_vec1_post1, val_post1]; omega
        | 1, _ =>
          have ha := havec 1 (by omega); rw [a_vec1_post2, val_post2]; omega
        | 2, _ =>
          have ha := havec 2 (by omega); rw [a_vec1_post3, val_post3]; omega
        | 3, _ =>
          have ha := havec 3 (by omega); rw [a_vec1_post4, val_post4]; omega
      · -- New hbvec — split on i.
        intro i hi
        match i, hi with
        | 0, _ =>
          have hb := hbvec 0 (by omega); rw [htri] at hb
          rw [b_vec1_post1, a_vec1_post1, val_post1]
          have hk : (k + 1) * (chunk.val[0]!).val ≤ (k + 1) * 255 :=
            Nat.mul_le_mul_left _ (by omega)
          have hr : (b_vec.val[0]!).val + ((a_vec.val[0]!).val + (chunk.val[0]!).val) +
                    k * ((a_vec.val[0]!).val + (chunk.val[0]!).val) + 255 * k * (k+1) / 2 =
                    (b_vec.val[0]!).val + (k+1) * (a_vec.val[0]!).val +
                    (k+1) * (chunk.val[0]!).val + 255 * k * (k+1) / 2 := by ring
          rw [hr]; omega
        | 1, _ =>
          have hb := hbvec 1 (by omega); rw [htri] at hb
          rw [b_vec1_post2, a_vec1_post2, val_post2]
          have hk : (k + 1) * (chunk.val[1]!).val ≤ (k + 1) * 255 :=
            Nat.mul_le_mul_left _ (by omega)
          have hr : (b_vec.val[1]!).val + ((a_vec.val[1]!).val + (chunk.val[1]!).val) +
                    k * ((a_vec.val[1]!).val + (chunk.val[1]!).val) + 255 * k * (k+1) / 2 =
                    (b_vec.val[1]!).val + (k+1) * (a_vec.val[1]!).val +
                    (k+1) * (chunk.val[1]!).val + 255 * k * (k+1) / 2 := by ring
          rw [hr]; omega
        | 2, _ =>
          have hb := hbvec 2 (by omega); rw [htri] at hb
          rw [b_vec1_post3, a_vec1_post3, val_post3]
          have hk : (k + 1) * (chunk.val[2]!).val ≤ (k + 1) * 255 :=
            Nat.mul_le_mul_left _ (by omega)
          have hr : (b_vec.val[2]!).val + ((a_vec.val[2]!).val + (chunk.val[2]!).val) +
                    k * ((a_vec.val[2]!).val + (chunk.val[2]!).val) + 255 * k * (k+1) / 2 =
                    (b_vec.val[2]!).val + (k+1) * (a_vec.val[2]!).val +
                    (k+1) * (chunk.val[2]!).val + 255 * k * (k+1) / 2 := by ring
          rw [hr]; omega
        | 3, _ =>
          have hb := hbvec 3 (by omega); rw [htri] at hb
          rw [b_vec1_post4, a_vec1_post4, val_post4]
          have hk : (k + 1) * (chunk.val[3]!).val ≤ (k + 1) * 255 :=
            Nat.mul_le_mul_left _ (by omega)
          have hr : (b_vec.val[3]!).val + ((a_vec.val[3]!).val + (chunk.val[3]!).val) +
                    k * ((a_vec.val[3]!).val + (chunk.val[3]!).val) + 255 * k * (k+1) / 2 =
                    (b_vec.val[3]!).val + (k+1) * (a_vec.val[3]!).val +
                    (k+1) * (chunk.val[3]!).val + 255 * k * (k+1) / 2 := by ring
          rw [hr]; omega

theorem compute_loop1_safe (iter : core.slice.iter.ChunksExact Std.U8)
    (a_vec b_vec : algo.U32X4)
    (hlen : iter.chunks.length ≤ 5551)
    (hcl : ∀ c ∈ iter.chunks, c.val.length = 4)
    (havec : U32X4.allLt a_vec MOD)
    (hbvec : U32X4.allLt b_vec MOD) :
    compute_loop1 iter a_vec b_vec ⦃ _ => True ⦄ := by
  apply compute_loop1_safe_aux 5551 iter a_vec b_vec hlen hcl
  · intro i hi
    have ha : (a_vec.val[i]!).val < MOD := by
      match i, hi with
      | 0, _ => exact havec.1
      | 1, _ => exact havec.2.1
      | 2, _ => exact havec.2.2.1
      | 3, _ => exact havec.2.2.2
    have hmod : MOD = 65521 := rfl
    have hmax : Std.U32.max = 4294967295 := Std.U32.max_eq
    omega
  · intro i hi
    have ha : (a_vec.val[i]!).val < MOD := by
      match i, hi with
      | 0, _ => exact havec.1
      | 1, _ => exact havec.2.1
      | 2, _ => exact havec.2.2.1
      | 3, _ => exact havec.2.2.2
    have hb : (b_vec.val[i]!).val < MOD := by
      match i, hi with
      | 0, _ => exact hbvec.1
      | 1, _ => exact hbvec.2.1
      | 2, _ => exact hbvec.2.2.1
      | 3, _ => exact hbvec.2.2.2
    have hmod : MOD = 65521 := rfl
    have hmax : Std.U32.max = 4294967295 := Std.U32.max_eq
    have hconst : 255 * 5551 * (5551 + 1) / 2 = 3929441880 := by decide
    omega

/-- Inductive aux for `compute_loop0_loop0`. Structurally identical to
    `compute_loop1_safe_aux` (the two Aeneas-generated functions are textually
    identical, differing only in the recursive-call name). -/
private theorem compute_loop0_loop0_safe_aux (n : Nat)
    (iter : core.slice.iter.ChunksExact Std.U8) (a_vec b_vec : algo.U32X4)
    (hrem : iter.chunks.length ≤ n)
    (hcl : ∀ c ∈ iter.chunks, c.val.length = 4)
    (havec : ∀ i, i < 4 → (a_vec.val[i]!).val + n * 255 ≤ Std.U32.max)
    (hbvec : ∀ i, i < 4 →
      (b_vec.val[i]!).val + n * (a_vec.val[i]!).val + 255 * n * (n + 1) / 2 ≤ Std.U32.max) :
    compute_loop0_loop0 iter a_vec b_vec ⦃ _ => True ⦄ := by
  induction n generalizing iter a_vec b_vec with
  | zero =>
    have hempty : iter.chunks = [] := List.length_eq_zero_iff.mp (by omega)
    unfold algo.Adler32.compute_loop0_loop0
    simp [core.slice.iter.IteratorChunksExact.next, hempty, WP.spec_ok]
  | succ k ih =>
    unfold algo.Adler32.compute_loop0_loop0
    simp [core.slice.iter.IteratorChunksExact.next]
    by_cases hempty : iter.chunks = []
    · rw [hempty]; simp [WP.spec_ok]
    · obtain ⟨chunk, chunks, hchunks⟩ : ∃ chunk chunks, iter.chunks = chunk :: chunks := by
        cases h_eq : iter.chunks
        · exact absurd h_eq hempty
        · exact ⟨_, _, rfl⟩
      have hchunk_len : chunk.val.length = 4 := hcl chunk (by rw [hchunks]; exact List.mem_cons_self)
      have hchunks_len : ∀ c ∈ chunks, c.val.length = 4 := by
        intro c hc; exact hcl c (by rw [hchunks]; exact List.mem_cons_of_mem _ hc)
      rw [hchunks]; simp
      have htri : 255 * (k+1) * (k+1+1) / 2 = 255 * k * (k+1) / 2 + 255 * (k+1) := by
        have h1 : 255 * (k+1) * (k+1+1) = 255 * k * (k+1) + 255 * (k+1) * 2 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
      have h_chunk_bnd : ∀ (j : Nat), (chunk.val[j]!).val < 256 := fun j => by
        have h := (chunk.val[j]!).hBounds
        show (chunk.val[j]!).val < 2 ^ UScalarTy.U8.numBits
        exact h
      have h255_0 := h_chunk_bnd 0
      have h255_1 := h_chunk_bnd 1
      have h255_2 := h_chunk_bnd 2
      have h255_3 := h_chunk_bnd 3
      step
      step
      step
      apply ih
      · have : (chunk :: chunks).length ≤ k + 1 := hchunks.symm ▸ hrem
        simp at this; omega
      · exact hchunks_len
      · intro i hi
        match i, hi with
        | 0, _ =>
          have ha := havec 0 (by omega); rw [a_vec1_post1, val_post1]; omega
        | 1, _ =>
          have ha := havec 1 (by omega); rw [a_vec1_post2, val_post2]; omega
        | 2, _ =>
          have ha := havec 2 (by omega); rw [a_vec1_post3, val_post3]; omega
        | 3, _ =>
          have ha := havec 3 (by omega); rw [a_vec1_post4, val_post4]; omega
      · intro i hi
        match i, hi with
        | 0, _ =>
          have hb := hbvec 0 (by omega); rw [htri] at hb
          rw [b_vec1_post1, a_vec1_post1, val_post1]
          have hk : (k + 1) * (chunk.val[0]!).val ≤ (k + 1) * 255 :=
            Nat.mul_le_mul_left _ (by omega)
          have hr : (b_vec.val[0]!).val + ((a_vec.val[0]!).val + (chunk.val[0]!).val) +
                    k * ((a_vec.val[0]!).val + (chunk.val[0]!).val) + 255 * k * (k+1) / 2 =
                    (b_vec.val[0]!).val + (k+1) * (a_vec.val[0]!).val +
                    (k+1) * (chunk.val[0]!).val + 255 * k * (k+1) / 2 := by ring
          rw [hr]; omega
        | 1, _ =>
          have hb := hbvec 1 (by omega); rw [htri] at hb
          rw [b_vec1_post2, a_vec1_post2, val_post2]
          have hk : (k + 1) * (chunk.val[1]!).val ≤ (k + 1) * 255 :=
            Nat.mul_le_mul_left _ (by omega)
          have hr : (b_vec.val[1]!).val + ((a_vec.val[1]!).val + (chunk.val[1]!).val) +
                    k * ((a_vec.val[1]!).val + (chunk.val[1]!).val) + 255 * k * (k+1) / 2 =
                    (b_vec.val[1]!).val + (k+1) * (a_vec.val[1]!).val +
                    (k+1) * (chunk.val[1]!).val + 255 * k * (k+1) / 2 := by ring
          rw [hr]; omega
        | 2, _ =>
          have hb := hbvec 2 (by omega); rw [htri] at hb
          rw [b_vec1_post3, a_vec1_post3, val_post3]
          have hk : (k + 1) * (chunk.val[2]!).val ≤ (k + 1) * 255 :=
            Nat.mul_le_mul_left _ (by omega)
          have hr : (b_vec.val[2]!).val + ((a_vec.val[2]!).val + (chunk.val[2]!).val) +
                    k * ((a_vec.val[2]!).val + (chunk.val[2]!).val) + 255 * k * (k+1) / 2 =
                    (b_vec.val[2]!).val + (k+1) * (a_vec.val[2]!).val +
                    (k+1) * (chunk.val[2]!).val + 255 * k * (k+1) / 2 := by ring
          rw [hr]; omega
        | 3, _ =>
          have hb := hbvec 3 (by omega); rw [htri] at hb
          rw [b_vec1_post4, a_vec1_post4, val_post4]
          have hk : (k + 1) * (chunk.val[3]!).val ≤ (k + 1) * 255 :=
            Nat.mul_le_mul_left _ (by omega)
          have hr : (b_vec.val[3]!).val + ((a_vec.val[3]!).val + (chunk.val[3]!).val) +
                    k * ((a_vec.val[3]!).val + (chunk.val[3]!).val) + 255 * k * (k+1) / 2 =
                    (b_vec.val[3]!).val + (k+1) * (a_vec.val[3]!).val +
                    (k+1) * (chunk.val[3]!).val + 255 * k * (k+1) / 2 := by ring
          rw [hr]; omega

/-- Wrapper for `compute_loop0_loop0` at chunks-of-length-4 with allLt-MOD initial vectors. -/
theorem compute_loop0_loop0_safe (iter : core.slice.iter.ChunksExact Std.U8)
    (a_vec b_vec : algo.U32X4)
    (hlen : iter.chunks.length ≤ 5552)
    (hcl : ∀ c ∈ iter.chunks, c.val.length = 4)
    (havec : U32X4.allLt a_vec MOD)
    (hbvec : U32X4.allLt b_vec MOD) :
    compute_loop0_loop0 iter a_vec b_vec ⦃ _ => True ⦄ := by
  apply compute_loop0_loop0_safe_aux 5552 iter a_vec b_vec hlen hcl
  · intro i hi
    have ha : (a_vec.val[i]!).val < MOD := by
      match i, hi with
      | 0, _ => exact havec.1
      | 1, _ => exact havec.2.1
      | 2, _ => exact havec.2.2.1
      | 3, _ => exact havec.2.2.2
    have hmod : MOD = 65521 := rfl
    have hmax : Std.U32.max = 4294967295 := Std.U32.max_eq
    omega
  · intro i hi
    have ha : (a_vec.val[i]!).val < MOD := by
      match i, hi with
      | 0, _ => exact havec.1
      | 1, _ => exact havec.2.1
      | 2, _ => exact havec.2.2.1
      | 3, _ => exact havec.2.2.2
    have hb : (b_vec.val[i]!).val < MOD := by
      match i, hi with
      | 0, _ => exact hbvec.1
      | 1, _ => exact hbvec.2.1
      | 2, _ => exact hbvec.2.2.1
      | 3, _ => exact hbvec.2.2.2
    have hmod : MOD = 65521 := rfl
    have hmax : Std.U32.max = 4294967295 := Std.U32.max_eq
    have hconst : 255 * 5552 * (5552 + 1) / 2 = 3930857640 := by decide
    omega

/-- Inductive aux for `compute_loop0`: outer loop over CHUNK_SIZE-byte chunks.
    Each iteration calls `compute_loop0_loop0` (inner panic-free via the wrapper),
    then reduces a_vec, b_vec, and b modulo MOD, preserving the invariants. -/
private theorem compute_loop0_safe_aux (n : Nat) (i : Std.Usize)
    (iter : core.slice.iter.ChunksExact Std.U8) (a b : Std.U32)
    (a_vec b_vec : algo.U32X4)
    (hrem : iter.chunks.length ≤ n)
    (hcl_outer : ∀ c ∈ iter.chunks, c.val.length = CHUNK_SIZE)
    (hi : i.val = CHUNK_SIZE)
    (ha : a.val ≤ 65535)
    (hb : b.val ≤ 65535)
    (havec : U32X4.allLt a_vec MOD)
    (hbvec : U32X4.allLt b_vec MOD) :
    compute_loop0 i iter a b a_vec b_vec ⦃ p =>
      p.1.val ≤ 65535 ∧ U32X4.allLt p.2.1 MOD ∧ U32X4.allLt p.2.2 MOD ⦄ := by
  induction n generalizing iter b a_vec b_vec with
  | zero =>
    have hempty : iter.chunks = [] := List.length_eq_zero_iff.mp (by omega)
    unfold algo.Adler32.compute_loop0
    simp only [core.slice.iter.IteratorChunksExact.next, hempty]
    exact ⟨hb, havec, hbvec⟩
  | succ k ih =>
    unfold algo.Adler32.compute_loop0
    simp [core.slice.iter.IteratorChunksExact.next]
    by_cases hempty : iter.chunks = []
    · rw [hempty]
      have hlen : a_vec.val.length = 4 := a_vec.property
      have e0 : a_vec.val[0]! = a_vec.val[0] := getElem!_pos _ _ (by omega)
      have e1 : a_vec.val[1]! = a_vec.val[1] := getElem!_pos _ _ (by omega)
      have e2 : a_vec.val[2]! = a_vec.val[2] := getElem!_pos _ _ (by omega)
      have e3 : a_vec.val[3]! = a_vec.val[3] := getElem!_pos _ _ (by omega)
      obtain ⟨h0, h1, h2, h3⟩ := havec
      rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
      exact ⟨hb, h0, h1, h2, h3, hbvec⟩
    · obtain ⟨chunk, chunks, hchunks⟩ : ∃ chunk chunks, iter.chunks = chunk :: chunks := by
        cases h_eq : iter.chunks
        · exact absurd h_eq hempty
        · exact ⟨_, _, rfl⟩
      have hchunk_len : chunk.val.length = CHUNK_SIZE :=
        hcl_outer chunk (by rw [hchunks]; exact List.mem_cons_self)
      have hchunks_len : ∀ c ∈ chunks, c.val.length = CHUNK_SIZE := by
        intro c hc; exact hcl_outer c (by rw [hchunks]; exact List.mem_cons_of_mem _ hc)
      rw [hchunks]; simp
      -- Precompute: i1.val = i.val = CHUNK_SIZE (the cast doesn't lose info).
      have hCS_lt : (CHUNK_SIZE : Nat) < 2 ^ UScalarTy.U32.numBits := by decide
      have hcast : (UScalar.cast UScalarTy.U32 i).val = CHUNK_SIZE := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
        · exact hi
        · rw [hi]; exact hCS_lt
      have hmax := Std.U32.max_eq
      step              -- chunks_exact chunk 4
      step with compute_loop0_loop0_safe  -- inner-loop call (no postcondition)
      step              -- cast i to U32
      have hMOD_eq : algo.Adler32.compute.MOD.val = MOD := by
        simp [algo.Adler32.compute.MOD, MOD]
      have hMOD_pos : 0 < algo.Adler32.compute.MOD.val := by rw [hMOD_eq]; decide
      have hMOD_ne : algo.Adler32.compute.MOD.val ≠ 0 := by omega
      step              -- i1 * a  (hmax auto-discharged via hcast/hmax in scope)
      step              -- b + i2  (likewise)
      step              -- rem_assign a_vec1 MOD (hm: 0 < MOD — discharged via hMOD_pos)
      step              -- rem_assign b_vec1 MOD
      step              -- b1 % MOD
      -- The goal's postcondition has `U32X4.allLt p.2.1` *expanded* by simp (4
      -- conjuncts using `[0]` rather than `[0]!`). Weaken via spec_imp_exists.
      have ih_app := ih { chunks := chunks, remainder := iter.remainder } b2 a_vec2 b_vec2
      apply Aeneas.Std.WP.exists_imp_spec
      have ⟨p, hp, hpp⟩ := Aeneas.Std.WP.spec_imp_exists (ih_app ?_ ?_ ?_ ?_ ?_)
      refine ⟨p, hp, ?_⟩
      · -- Convert hpp from `U32X4.allLt` form to expanded `[i]` form.
        have hlen21 : p.2.1.val.length = 4 := p.2.1.property
        have e0 : p.2.1.val[0]! = p.2.1.val[0] := getElem!_pos _ _ (by omega)
        have e1 : p.2.1.val[1]! = p.2.1.val[1] := getElem!_pos _ _ (by omega)
        have e2 : p.2.1.val[2]! = p.2.1.val[2] := getElem!_pos _ _ (by omega)
        have e3 : p.2.1.val[3]! = p.2.1.val[3] := getElem!_pos _ _ (by omega)
        obtain ⟨h1, ⟨h21, h22, h23, h24⟩, h3⟩ := hpp
        rw [e0] at h21; rw [e1] at h22; rw [e2] at h23; rw [e3] at h24
        exact ⟨h1, h21, h22, h23, h24, h3⟩
      · have : (chunk :: chunks).length ≤ k + 1 := hchunks.symm ▸ hrem
        simp at this; omega
      · exact hchunks_len
      · -- b2 = b1 % MOD < MOD ≤ 65535.
        rw [b2_post]
        have hmod : algo.Adler32.compute.MOD.val < 65536 := by
          simp [algo.Adler32.compute.MOD]
        have := Nat.mod_lt b1.val hMOD_pos
        omega
      · rw [← hMOD_eq]
        exact ⟨a_vec2_post1, a_vec2_post2, a_vec2_post3, a_vec2_post4⟩
      · rw [← hMOD_eq]
        exact ⟨b_vec2_post1, b_vec2_post2, b_vec2_post3, b_vec2_post4⟩

theorem compute_loop0_safe (i : Std.Usize) (iter : core.slice.iter.ChunksExact Std.U8)
    (a b : Std.U32) (a_vec b_vec : algo.U32X4)
    (hi : i.val = CHUNK_SIZE)
    (ha : a.val ≤ 65535)
    (hb : b.val ≤ 65535)
    (hcl_outer : ∀ c ∈ iter.chunks, c.val.length = CHUNK_SIZE)
    (havec : U32X4.allLt a_vec MOD)
    (hbvec : U32X4.allLt b_vec MOD) :
    compute_loop0 i iter a b a_vec b_vec ⦃ p =>
      p.1.val ≤ 65535 ∧ U32X4.allLt p.2.1 MOD ∧ U32X4.allLt p.2.2 MOD ⦄ := by
  exact compute_loop0_safe_aux iter.chunks.length i iter a b a_vec b_vec
    (le_refl _) hcl_outer hi ha hb havec hbvec

/-! ## Main theorem -/

set_option maxHeartbeats 4000000 in
/-- `compute` doesn't panic on any input slice. -/
theorem compute_no_panic (self : Adler32) (bytes : Slice Std.U8) :
    algo.Adler32.compute self bytes ⦃ _ => True ⦄ := by
  unfold algo.Adler32.compute
  simp [lift, algo.Adler32.compute.MOD, algo.Adler32.compute.CHUNK_SIZE]
  -- Phase 1: prep arithmetic (i2, i3, splits, i6, i7, chunk_end, chunks_exact)
  repeat (first | step | simp_all | scalar_tac +nonLin)
  -- Phase 2: compute_loop0
  step with compute_loop0_safe
  case havec => exact U32X4.allLt_repeat_zero _ (by decide)
  case hbvec => exact U32X4.allLt_repeat_zero _ (by decide)
  -- Phase 3: chunks_exact for remainder_chunk
  repeat (first | step | simp_all | scalar_tac +nonLin)
  -- Pre-establish cast bound BEFORE compute_loop1 so it's in scope for all subsequent
  -- goals (including multiplication overflow side conds).
  have h_rc_lt : remainder_chunk.val.length < 22208 := by simp_all; scalar_tac
  have h_cast_rc : (UScalar.cast UScalarTy.U32 remainder_chunk.len).val < 22208 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    · exact h_rc_lt
    · simp [UScalarTy.numBits]; omega
  -- Phase 4: compute_loop1. havec/hbvec auto-discharged from b1_post2/b1_post3.
  step with compute_loop1_safe
  case hlen => simp_all; scalar_tac +nonLin
  -- Phase 5: i10 = cast * cast, b2 = b1 + i10, rem_assigns, mul_assign, combine + slice_iter
  repeat (first | step | simp_all [U32X4.allLt] | scalar_tac +nonLin)
  -- Phase 6: compute_loop2 (hlen, ha auto-discharge; hv0 via bridge helper)
  step with compute_loop2_safe
  case hv0 =>
    exact allLt_to_iter_bound a_vec2 MOD a_vec2_post1 a_vec2_post2 a_vec2_post3 a_vec2_post4
  -- Phase 7: slice.iter on a4, then compute_loop3
  repeat (first | step | simp_all | scalar_tac +nonLin)
  step with compute_loop3_safe (vmax := 458643#u32)
  case hv0 =>
    exact combine_iter_bound b_vec2 a_vec2 b_vec3 i14 i19 i24
      b_vec2_post1 b_vec2_post2 b_vec2_post3 b_vec2_post4
      a_vec2_post1 a_vec2_post2 a_vec2_post3 a_vec2_post4
      b_vec3_post1 b_vec3_post2 b_vec3_post3 b_vec3_post4
      i14_post i19_post i24_post
  -- Phase 8: slice.iter on remainder, then compute_loop4
  repeat (first | step | simp_all | scalar_tac +nonLin)
  step with compute_loop4_safe
  -- Phase 9: a6 % MOD, b5 % MOD, cast to U16, return ok
  repeat (first | step | simp_all [U32X4.allLt] | scalar_tac +nonLin)

end Adler
