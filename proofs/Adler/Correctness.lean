import Adler.Funs
import Adler.BaseSpecs

/-! # Correctness of `Adler32::compute` against the Adler-32 specification

We follow **Option B (refinement)** from the proof-design note:

```
       compute_correct
       /            \
  thm 1: compute = ok ∘ compute_pure    thm 2: compute_pure = adler32_spec
       (Aeneas extraction faithful)         (algorithm correctness, pure math)
```

* **`adler32_spec`** is the simple byte-at-a-time formula. Independent of
  Aeneas, U32X4, chunking, or any implementation choices.
* **`compute_pure`** is a faithful pure-Lean transcription of the Rust code:
  same outer/inner loop structure, same chunk sizes, same deferred mod-MOD
  reductions, same vector-to-scalar combination at the end. Operates over
  `List U8` and `Nat`, with no `Result` monad. Its body is a structural
  composition of folds.
* **Theorem 1** (`compute_refines_compute_pure`): the Aeneas-extracted
  `compute` returns `ok (compute_pure self bytes.val)`. Connects panic-freedom
  + exact value-tracking through every loop body.
* **Theorem 2** (`compute_pure_eq_spec`): the model's output equals the spec's.
  This is where the algebraic vector→scalar identity lives — pure manipulation
  of `List.sum`.
* **Top-level** (`compute_correct`): trivial composition of (1) and (2).

The math constants `MOD` and `CHUNK_SIZE` and the `U32X4.allLt` predicate are
shared with `PanicFreedom.lean`. -/

namespace Adler

open Aeneas Aeneas.Std Result
open BaseSpecs
open algo.Adler32 (compute compute_loop0 compute_loop0_loop0 compute_loop1
                   compute_loop2 compute_loop3 compute_loop4)

/-! ## Mathematical specification — Adler-32 over a list of bytes

This is what Adler-32 *means*. No vectorization, no chunking, no overflow
arithmetic. Each byte advances `(a, b)` by `a := (a + byte) mod 65521`
followed by `b := (b + a) mod 65521`. -/

/-- One step of the spec. State is `(a, b) : Nat × Nat`, both kept < MOD. -/
def adler32_step (s : Nat × Nat) (byte : Nat) : Nat × Nat :=
  let a := (s.1 + byte) % MOD
  let b := (s.2 + a) % MOD
  (a, b)

/-- Run the spec over a list of bytes. -/
def adler32_run (init : Nat × Nat) (bytes : List Nat) : Nat × Nat :=
  bytes.foldl adler32_step init

/-- The spec as an `Adler32 → List U8 → Adler32` function. Reads/writes via
    `.val` since `Adler32.{a, b}` are `U16` and the spec lives in `Nat`. -/
def adler32_spec (s : Adler32) (bytes : List Std.U8) : Nat × Nat :=
  adler32_run (s.a.val, s.b.val) (bytes.map (·.val))

/-! ## Pure model — line-by-line transcription of the Rust algorithm

`compute_pure` mirrors the structure of `algo.Adler32.compute` exactly:
* split bytes into `main_bytes ++ remainder` where `|remainder| < 4`
* split `main_bytes` into `chunked ++ rem_chunk` where `|rem_chunk| < CHUNK_SIZE`
* outer loop over `CHUNK_SIZE`-byte chunks (with mod-MOD reductions at the end of each)
* one final compute_loop1-style pass over `rem_chunk`'s 4-byte sub-chunks
* vector → scalar combination (multiply by 4, hand-unrolled adjustments)
* scalar `a += sum(a_vec)`, `b += sum(adjusted_b_vec)`
* scalar trailing-byte loop over `remainder`
* final mod-MOD, pack into U16

State is `(a, b, a_vec, b_vec) : Nat × Nat × (Fin 4 → Nat) × (Fin 4 → Nat)`.
We keep `a_vec`, `b_vec` as functions `Fin 4 → Nat` for ease of indexing. -/

/-- Split a list into 4-byte chunks (dropping any tail of length < 4).
    Easier to reason about than `List.toChunks 4` (which uses an accumulator-
    based `go` function that doesn't unfold cleanly). -/
def chunks4 : List Nat → List (List Nat)
  | a :: b :: c :: d :: rest => [a, b, c, d] :: chunks4 rest
  | _ => []

@[simp] theorem chunks4_nil : chunks4 [] = [] := rfl
@[simp] theorem chunks4_cons4 (a b c d : Nat) (rest : List Nat) :
    chunks4 (a :: b :: c :: d :: rest) = [a, b, c, d] :: chunks4 rest := rfl

/-- Each chunk produced by `chunks4` has length exactly 4. -/
theorem chunks4_len4 : ∀ (xs : List Nat) (c : List Nat),
    c ∈ chunks4 xs → c.length = 4
  | a :: b :: c' :: d :: rest, c, hc => by
    simp [chunks4] at hc
    rcases hc with rfl | h_in
    · rfl
    · exact chunks4_len4 rest c h_in
  | [], _, hc => by simp [chunks4] at hc
  | [_], _, hc => by simp [chunks4] at hc
  | [_, _], _, hc => by simp [chunks4] at hc
  | [_, _, _], _, hc => by simp [chunks4] at hc

/-- Flattening `chunks4` recovers the original list (when length is a multiple of 4). -/
theorem chunks4_flatten : ∀ (xs : List Nat), xs.length % 4 = 0 →
    (chunks4 xs).flatten = xs
  | a :: b :: c :: d :: rest, h => by
    simp [chunks4]
    apply chunks4_flatten rest
    simp at h
    omega
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h

/-- The 4-byte vectorized step: `a_vec += val; b_vec += a_vec`. Takes a list
    of byte-values (Nat); the caller is responsible for converting from U8. -/
def inner_step (acc : (Fin 4 → Nat) × (Fin 4 → Nat)) (sub : List Nat) :
    (Fin 4 → Nat) × (Fin 4 → Nat) :=
  let (av, bv) := acc
  let av' : Fin 4 → Nat := fun i => av i + (sub[i.val]?).getD 0
  let bv' : Fin 4 → Nat := fun i => bv i + av' i
  (av', bv')

/-- The mod-MOD reduction applied after each outer chunk. -/
def vec_mod (v : Fin 4 → Nat) : Fin 4 → Nat := fun i => v i % MOD

/-- Process one outer (CHUNK_SIZE-sized) chunk: inner loop, then mods. -/
def outer_step (a : Nat) (state : Nat × (Fin 4 → Nat) × (Fin 4 → Nat))
    (chunk : List Nat) : Nat × (Fin 4 → Nat) × (Fin 4 → Nat) :=
  let (b, av, bv) := state
  let sub_chunks := chunks4 chunk
  let (av', bv') := sub_chunks.foldl inner_step (av, bv)
  let b' := (b + CHUNK_SIZE * a) % MOD
  (b', vec_mod av', vec_mod bv')

/-- The scalar trailing-byte step (no mod — the final mod happens once at the end). -/
def trailing_step (s : Nat × Nat) (byte : Nat) : Nat × Nat :=
  let a := s.1 + byte
  let b := s.2 + a
  (a, b)

/-- Process rem_chunk's 4-byte sub-chunks, then combination, then trailing loop,
    then final mod. Used as a building block of `compute_pure`.

    Defined using `.1`/`.2` projections rather than `match` to keep the term
    structure stable under rewriting (so that proofs about it can apply
    `inner_combine_trailing_from_zero` directly). -/
def compute_pure_tail (a b : Nat) (rem_chunk : List Nat) (remainder : List Nat)
    (av₀ bv₀ : Fin 4 → Nat) : Nat × Nat :=
  let p := (chunks4 rem_chunk).foldl inner_step (av₀, bv₀)
  let av_m := vec_mod p.1
  let bv_m := vec_mod p.2
  let b' := (b + rem_chunk.length * a) % MOD
  let bv0 := bv_m ⟨0, by simp⟩ * 4
  let bv1 := bv_m ⟨1, by simp⟩ * 4 + (MOD - av_m ⟨1, by simp⟩)
  let bv2 := bv_m ⟨2, by simp⟩ * 4 + (MOD - av_m ⟨2, by simp⟩) * 2
  let bv3 := bv_m ⟨3, by simp⟩ * 4 + (MOD - av_m ⟨3, by simp⟩) * 3
  let a' := a + av_m ⟨0, by simp⟩ + av_m ⟨1, by simp⟩ + av_m ⟨2, by simp⟩ + av_m ⟨3, by simp⟩
  let b'' := b' + bv0 + bv1 + bv2 + bv3
  let q := remainder.foldl trailing_step (a', b'')
  (q.1 % MOD, q.2 % MOD)

/-- The pure model. Operates over byte values as `Nat`s, splitting the input
    once at the U8→Nat boundary so the model itself is monomorphic in `Nat`. -/
def compute_pure (self : Adler32) (bytes : List Std.U8) : Nat × Nat :=
  let a := self.a.val
  let b := self.b.val
  let raw : List Nat := bytes.map (·.val)
  let trail_len := raw.length % 4
  let main_len := raw.length - trail_len
  let main_bytes := raw.take main_len
  let remainder := raw.drop main_len
  let chunk_rem := main_len % CHUNK_SIZE
  let chunked_len := main_len - chunk_rem
  let chunked := main_bytes.take chunked_len
  let rem_chunk := main_bytes.drop chunked_len
  let outer_chunks := chunked.toChunks CHUNK_SIZE
  let (b, av, bv) :=
    outer_chunks.foldl (outer_step a) (b, (fun _ => 0), (fun _ => 0))
  compute_pure_tail a b rem_chunk remainder av bv

/-! ## Lemma chain for Theorem 2

The vector→scalar identity is the algebraic content of correctness. We build
to it in three layers:

1. **`adler32_run_eq_imp_mod`**: `adler32_run init xs` equals `imp_loop init xs`
   reduced mod MOD componentwise. (Modular arithmetic; mods can be deferred.)

2. **`inner_loop_eq_imp`**: the vectorized inner loop's effect on `(av, bv)`,
   when summed via the adjustment formula `(4·∑bv − ∑i·av) + n·a + ∑av`,
   equals the no-mod imperative loop's effect on `(a, b)` over the same bytes.
   This is the heart of the proof — the algebraic identity.

3. **`compute_pure_eq_imp_mod`**: assembling layers (1) and (2) plus the
   compose-via-`% MOD`-after-each-CHUNK_SIZE reasoning.

Then `compute_pure_eq_spec` is `adler32_run_eq_imp_mod` ∘ `compute_pure_eq_imp_mod`. -/

/-- No-mod imperative scalar loop: `a += byte; b += a` for each byte. -/
def imp_loop (init : Nat × Nat) (bytes : List Nat) : Nat × Nat :=
  bytes.foldl trailing_step init

/-- Step preserves mod-MOD equivalence. -/
theorem trailing_step_mod_eq (s s' : Nat × Nat) (byte : Nat)
    (ha : s.1 % MOD = s'.1 % MOD) (hb : s.2 % MOD = s'.2 % MOD) :
    (trailing_step s byte).1 % MOD = (trailing_step s' byte).1 % MOD ∧
    (trailing_step s byte).2 % MOD = (trailing_step s' byte).2 % MOD := by
  refine ⟨?_, ?_⟩ <;> simp [trailing_step, Nat.add_mod, ha, hb]

/-- The full loop preserves mod-MOD equivalence. -/
theorem imp_loop_mod_eq (s s' : Nat × Nat) (bytes : List Nat)
    (ha : s.1 % MOD = s'.1 % MOD) (hb : s.2 % MOD = s'.2 % MOD) :
    (imp_loop s bytes).1 % MOD = (imp_loop s' bytes).1 % MOD ∧
    (imp_loop s bytes).2 % MOD = (imp_loop s' bytes).2 % MOD := by
  induction bytes generalizing s s' with
  | nil => exact ⟨ha, hb⟩
  | cons x xs ih =>
    simp [imp_loop, List.foldl]
    have ⟨ha', hb'⟩ := trailing_step_mod_eq s s' x ha hb
    exact ih _ _ ha' hb'

/-- **Foundation lemma**: `adler32_run` and `imp_loop` agree mod MOD componentwise.
    True for *any* initial state — no `init < MOD` precondition. -/
theorem adler32_run_eq_imp_loop_mod (init : Nat × Nat) (bytes : List Nat) :
    (adler32_run init bytes).1 % MOD = (imp_loop init bytes).1 % MOD ∧
    (adler32_run init bytes).2 % MOD = (imp_loop init bytes).2 % MOD := by
  induction bytes generalizing init with
  | nil =>
    simp [adler32_run, imp_loop]
  | cons x xs ih =>
    simp only [adler32_run, imp_loop, List.foldl]
    -- adler32_run uses adler32_step (with mods); imp_loop uses trailing_step.
    -- The two next-states differ but agree mod MOD; use imp_loop_mod_eq via ih.
    have step_eq_mod :
        (adler32_step init x).1 % MOD = (trailing_step init x).1 % MOD ∧
        (adler32_step init x).2 % MOD = (trailing_step init x).2 % MOD := by
      refine ⟨?_, ?_⟩
      · simp [adler32_step, trailing_step]
      · simp [adler32_step, trailing_step]
    -- ih on (adler32_step init x) gives mod-equiv of folding from there.
    have ih_a := ih (adler32_step init x)
    -- We want: foldl adler32_step (adler32_step init x) xs % MOD
    --        = foldl trailing_step (trailing_step init x) xs % MOD
    -- ih_a gives: foldl adler32_step ... % MOD = foldl trailing_step (adler32_step init x) xs % MOD.
    -- Then by imp_loop_mod_eq with hypothesis step_eq_mod, the latter equals
    -- foldl trailing_step (trailing_step init x) xs % MOD.
    have h_imp : (List.foldl trailing_step (adler32_step init x) xs).1 % MOD =
                 (List.foldl trailing_step (trailing_step init x) xs).1 % MOD ∧
                 (List.foldl trailing_step (adler32_step init x) xs).2 % MOD =
                 (List.foldl trailing_step (trailing_step init x) xs).2 % MOD :=
      imp_loop_mod_eq _ _ xs step_eq_mod.1 step_eq_mod.2
    exact ⟨ih_a.1.trans h_imp.1, ih_a.2.trans h_imp.2⟩

/-- `adler32_run` always returns components < MOD when started reduced. -/
theorem adler32_run_lt_mod (init : Nat × Nat) (bytes : List Nat)
    (ha : init.1 < MOD) (hb : init.2 < MOD) :
    (adler32_run init bytes).1 < MOD ∧ (adler32_run init bytes).2 < MOD := by
  induction bytes generalizing init with
  | nil => exact ⟨ha, hb⟩
  | cons x xs ih =>
    simp only [adler32_run, List.foldl]
    exact ih _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-- Specialized form: drops the outer `% MOD` on the LHS when init is reduced. -/
theorem adler32_run_eq_imp_loop_mod_of_lt (init : Nat × Nat) (bytes : List Nat)
    (ha : init.1 < MOD) (hb : init.2 < MOD) :
    (adler32_run init bytes).1 = (imp_loop init bytes).1 % MOD ∧
    (adler32_run init bytes).2 = (imp_loop init bytes).2 % MOD := by
  have ⟨hra, hrb⟩ := adler32_run_lt_mod init bytes ha hb
  have ⟨h1, h2⟩ := adler32_run_eq_imp_loop_mod init bytes
  exact ⟨(Nat.mod_eq_of_lt hra).symm.trans h1, (Nat.mod_eq_of_lt hrb).symm.trans h2⟩

/-! ### `imp_loop` structural lemmas — used to decompose `compute_pure`'s flow. -/

/-- The imperative loop is a fold, so it distributes over concatenation. -/
theorem imp_loop_append (init : Nat × Nat) (xs ys : List Nat) :
    imp_loop init (xs ++ ys) = imp_loop (imp_loop init xs) ys := by
  simp [imp_loop, List.foldl_append]

/-- Closed form for `imp_loop`: `a` becomes `init_a + ∑xs`. -/
theorem imp_loop_fst (init : Nat × Nat) (xs : List Nat) :
    (imp_loop init xs).1 = init.1 + xs.sum := by
  induction xs generalizing init with
  | nil => simp [imp_loop]
  | cons x xs ih =>
    show (imp_loop (trailing_step init x) xs).1 = init.1 + (x :: xs).sum
    rw [ih]
    simp [trailing_step, List.sum_cons]; ring

/-! ### Vector loop = 4 parallel scalar loops

This is the **structural** observation that lets us bridge between
`compute_pure`'s inner-loop accumulators and the scalar imperative loop on
flattened bytes. -/

/-- Helper: extract lane `i` from a list of 4-byte chunks. -/
def lane (chunks : List (List Nat)) (i : Fin 4) : List Nat :=
  chunks.map (fun c => (c[i.val]?).getD 0)

/-- The inner loop, viewed lane-by-lane, is `imp_loop` on that lane's bytes.
    This is the "vector = 4 parallel scalars" decomposition. -/
theorem inner_loop_lane_eq (av₀ bv₀ : Fin 4 → Nat) (chunks : List (List Nat)) (i : Fin 4) :
    let (av, bv) := chunks.foldl inner_step (av₀, bv₀)
    (av i, bv i) = imp_loop (av₀ i, bv₀ i) (lane chunks i) := by
  induction chunks generalizing av₀ bv₀ with
  | nil => simp [imp_loop, lane]
  | cons c rest ih =>
    simp only [List.foldl, lane, List.map]
    have := ih (inner_step (av₀, bv₀) c).1 (inner_step (av₀, bv₀) c).2
    simp [inner_step, trailing_step, imp_loop, List.foldl] at this ⊢
    convert this using 2

/-- "Weighted sum": each byte at position k contributes `(|xs| - k) * xs[k]`.
    This is the closed-form expression for what `b` accumulates in `imp_loop`
    relative to the initial `a`. Concretely:
      `weighted_sum [x0, x1, x2] = 3·x0 + 2·x1 + 1·x2`.
    The recursive structure `(x :: xs)` gives `|x::xs|·x` for the head plus
    the weighted_sum of the tail — note the *head* gets the highest weight. -/
def weighted_sum : List Nat → Nat
  | [] => 0
  | x :: xs => (x :: xs).length * x + weighted_sum xs

@[simp] theorem weighted_sum_nil : weighted_sum [] = 0 := rfl
@[simp] theorem weighted_sum_cons (x : Nat) (xs : List Nat) :
    weighted_sum (x :: xs) = (xs.length + 1) * x + weighted_sum xs := by
  simp [weighted_sum]

/-- Closed form for the second component:
      `b' = b + |xs|·a + weighted_sum xs`. -/
theorem imp_loop_snd (init : Nat × Nat) (xs : List Nat) :
    (imp_loop init xs).2 = init.2 + xs.length * init.1 + weighted_sum xs := by
  induction xs generalizing init with
  | nil => simp [imp_loop]
  | cons x xs ih =>
    show (imp_loop (trailing_step init x) xs).2 = _
    rw [ih]
    simp [trailing_step, List.length_cons]
    ring

/-- Single-chunk closed form: imperative loop on `[c0, c1, c2, c3]`. Foundation
    for the vector→scalar identity. -/
theorem imp_loop_four (a b c0 c1 c2 c3 : Nat) :
    imp_loop (a, b) [c0, c1, c2, c3] =
      (a + c0 + c1 + c2 + c3,
       b + 4 * a + 4 * c0 + 3 * c1 + 2 * c2 + c3) := by
  simp [imp_loop, trailing_step]; ring

/-- `weighted_sum` distributes over concatenation: the tail's contribution
    gets adjusted by `|ys|·sum(xs)` because every element of `xs` appears `|ys|`
    positions earlier in `xs ++ ys` than it would in `xs` alone. -/
theorem weighted_sum_append (xs ys : List Nat) :
    weighted_sum (xs ++ ys) = weighted_sum xs + ys.length * xs.sum + weighted_sum ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, weighted_sum_cons, List.length_append,
               List.sum_cons]
    rw [ih]
    ring

/-- Closed form for a 4-element list. -/
theorem weighted_sum_quad (c0 c1 c2 c3 : Nat) :
    weighted_sum [c0, c1, c2, c3] = 4 * c0 + 3 * c1 + 2 * c2 + c3 := by
  simp [weighted_sum_cons]; ring

/-- `lane chunks 0/1/2/3` for chunks = c :: rest when |c| = 4. -/
theorem lane_cons_of_len4 (c : List Nat) (rest : List (List Nat)) (h : c.length = 4)
    (i : Fin 4) :
    lane (c :: rest) i = c[i.val]'(by omega) :: lane rest i := by
  simp [lane, List.map_cons, List.getElem?_eq_getElem (by omega : i.val < c.length)]

/-- Flatten-length when every chunk has length 4. -/
theorem flatten_length_of_all_len4 (chunks : List (List Nat))
    (h : ∀ c ∈ chunks, c.length = 4) :
    chunks.flatten.length = 4 * chunks.length := by
  induction chunks with
  | nil => simp
  | cons c rest ih =>
    have hc : c.length = 4 := h c List.mem_cons_self
    have hrest : ∀ c' ∈ rest, c'.length = 4 := fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    simp [List.flatten_cons, hc, ih hrest]; ring

/-- `lane` preserves length. -/
@[simp] theorem lane_length (chunks : List (List Nat)) (i : Fin 4) :
    (lane chunks i).length = chunks.length := by
  simp [lane]

/-! ### The vector→scalar identity (heart of theorem 2)

For a list of 4-byte chunks, the weighted sum of the flattened bytes equals
`4 * Σ_i weighted_sum(lane i) - Σ_i i * (lane i).sum`. Stated without `Nat`
subtraction as
   `weighted_sum(flat) + Σ_i i·(lane i).sum = 4 · Σ_i weighted_sum(lane i)`. -/

theorem flat_weighted_sum_eq_lanes (chunks : List (List Nat))
    (h : ∀ c ∈ chunks, c.length = 4) :
    let av i := (lane chunks i).sum
    let bv i := weighted_sum (lane chunks i)
    weighted_sum chunks.flatten +
      1 * av ⟨1, by simp⟩ + 2 * av ⟨2, by simp⟩ + 3 * av ⟨3, by simp⟩
    = 4 * (bv ⟨0, by simp⟩ + bv ⟨1, by simp⟩ + bv ⟨2, by simp⟩ + bv ⟨3, by simp⟩) := by
  induction chunks with
  | nil => simp [lane]
  | cons c rest ih =>
    have hc : c.length = 4 := h c List.mem_cons_self
    have hrest : ∀ c' ∈ rest, c'.length = 4 := fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    obtain ⟨c0, c1, c2, c3, rfl⟩ : ∃ c0 c1 c2 c3, c = [c0, c1, c2, c3] := by
      match c, hc with
      | [c0, c1, c2, c3], _ => exact ⟨c0, c1, c2, c3, rfl⟩
    simp only [List.flatten_cons]
    rw [weighted_sum_append, weighted_sum_quad,
        flatten_length_of_all_len4 rest hrest]
    have l0 : lane ([c0, c1, c2, c3] :: rest) ⟨0, by simp⟩ = c0 :: lane rest ⟨0, by simp⟩ := by
      simp [lane]
    have l1 : lane ([c0, c1, c2, c3] :: rest) ⟨1, by simp⟩ = c1 :: lane rest ⟨1, by simp⟩ := by
      simp [lane]
    have l2 : lane ([c0, c1, c2, c3] :: rest) ⟨2, by simp⟩ = c2 :: lane rest ⟨2, by simp⟩ := by
      simp [lane]
    have l3 : lane ([c0, c1, c2, c3] :: rest) ⟨3, by simp⟩ = c3 :: lane rest ⟨3, by simp⟩ := by
      simp [lane]
    simp only [l0, l1, l2, l3, weighted_sum_cons, List.sum_cons, lane_length,
               List.sum_nil]
    have ih' := ih hrest
    simp only [] at ih'
    -- Goal is `n·(c0+c1+c2+c3)` style — nonlinear in n vs ci. nlinarith handles it
    -- with ih' as the key linear relation tying the lane weighted_sums to the rest.
    nlinarith [ih', Nat.zero_le c0, Nat.zero_le c1, Nat.zero_le c2, Nat.zero_le c3]

/-! ### Modular adjustment

`compute_pure`'s combination step adds, to `b`:
  `4·bv[0] + (4·bv[1] + (MOD − av[1])) + (4·bv[2] + (MOD − av[2])·2)
            + (4·bv[3] + (MOD − av[3])·3)`

Using the vector identity, this collapses (after `% MOD`) to just the `weighted_sum`
contribution from the bytes that produced `av, bv`. The `6·MOD` term that arises
from the three `(MOD − av[i])` factors vanishes under mod. -/

/-- The combination step's effect on `b`, modulo MOD, is exactly `weighted_sum`
    of the bytes that produced the vector accumulators. The vector identity does
    all the algebraic work; this lemma is just Nat-mod bookkeeping. -/
theorem adjustment_collapses_mod (b av1 av2 av3 sumBv w : Nat)
    (h1 : av1 ≤ MOD) (h2 : av2 ≤ MOD) (h3 : av3 ≤ MOD)
    (h_id : 4 * sumBv = w + 1 * av1 + 2 * av2 + 3 * av3) :
    (b + (4 * sumBv + ((MOD - av1) + ((MOD - av2) * 2 + (MOD - av3) * 3)))) % MOD
    = (b + w) % MOD := by
  -- Step 1: show the LHS expression equals `b + w + 6·MOD` as a Nat equation.
  have e1 : MOD - av1 = MOD - av1 := rfl
  -- (MOD - av_i) * i + i * av_i = MOD * i  [since av_i ≤ MOD]
  have eq1 : MOD - av1 + av1 = MOD := Nat.sub_add_cancel h1
  have eq2 : MOD - av2 + av2 = MOD := Nat.sub_add_cancel h2
  have eq3 : MOD - av3 + av3 = MOD := Nat.sub_add_cancel h3
  have nat_eq : b + (4 * sumBv + ((MOD - av1) + ((MOD - av2) * 2 + (MOD - av3) * 3))) =
                b + w + 6 * MOD := by
    have step : (MOD - av1) + ((MOD - av2) * 2 + (MOD - av3) * 3) + (av1 + 2 * av2 + 3 * av3) =
                6 * MOD := by
      have h2' : (MOD - av2) * 2 + 2 * av2 = 2 * MOD := by
        have : (MOD - av2) * 2 + av2 * 2 = MOD * 2 := by
          rw [← Nat.add_mul]; rw [eq2]
        linarith
      have h3' : (MOD - av3) * 3 + 3 * av3 = 3 * MOD := by
        have : (MOD - av3) * 3 + av3 * 3 = MOD * 3 := by
          rw [← Nat.add_mul]; rw [eq3]
        linarith
      linarith
    linarith [h_id]
  rw [nat_eq]
  -- Step 2: (x + 6·MOD) % MOD = x % MOD.
  rw [show (b + w + 6 * MOD) = (b + w) + 6 * MOD from by ring, Nat.add_mul_mod_self_right]

/-- Closed form for the inner-loop output starting from zero accumulators.
    Combines `inner_loop_lane_eq` with the `imp_loop` closed forms. -/
theorem inner_loop_zero_init (chunks : List (List Nat)) (i : Fin 4) :
    let (av, bv) := chunks.foldl inner_step ((fun _ => 0), (fun _ => 0))
    av i = (lane chunks i).sum ∧ bv i = weighted_sum (lane chunks i) := by
  have h := inner_loop_lane_eq (fun _ => 0) (fun _ => 0) chunks i
  simp only at h
  -- h : (av i, bv i) = imp_loop (0, 0) (lane chunks i)
  have h_fst : (chunks.foldl inner_step ((fun _ => 0), (fun _ => 0))).1 i =
               (imp_loop (0, 0) (lane chunks i)).1 := by
    rw [Prod.ext_iff] at h; exact h.1
  have h_snd : (chunks.foldl inner_step ((fun _ => 0), (fun _ => 0))).2 i =
               (imp_loop (0, 0) (lane chunks i)).2 := by
    rw [Prod.ext_iff] at h; exact h.2
  refine ⟨?_, ?_⟩
  · rw [h_fst, imp_loop_fst]; simp
  · rw [h_snd, imp_loop_snd]; simp

/-- The combination expression abstracted as a function of `(av, bv, b)`. -/
def combine_b (b : Nat) (av bv : Fin 4 → Nat) : Nat :=
  b + bv ⟨0, by simp⟩ * 4 +
      (bv ⟨1, by simp⟩ * 4 + (MOD - av ⟨1, by simp⟩)) +
      (bv ⟨2, by simp⟩ * 4 + (MOD - av ⟨2, by simp⟩) * 2) +
      (bv ⟨3, by simp⟩ * 4 + (MOD - av ⟨3, by simp⟩) * 3)

/-- **Modular version of `adjustment_collapses_mod`.** Takes the *modular*
    vector identity (which is what we actually have in compute_pure, where
    `av` and `bv` come from `vec_mod`). Conclusion: `combine_b` mod MOD =
    `(b + w)` mod MOD. The proof adds `∑i·av[i]` to both sides to cancel
    the Nat-subtraction inside `(MOD − av[i])`, then reduces. -/
theorem combine_b_correct (b w : Nat) (av bv : Fin 4 → Nat)
    (h_av : ∀ i, av i < MOD)
    (h_id_mod :
        (4 * (bv ⟨0, by simp⟩ + bv ⟨1, by simp⟩ +
              bv ⟨2, by simp⟩ + bv ⟨3, by simp⟩)) % MOD
      = (w + 1 * av ⟨1, by simp⟩ + 2 * av ⟨2, by simp⟩ +
              3 * av ⟨3, by simp⟩) % MOD) :
    combine_b b av bv % MOD = (b + w) % MOD := by
  unfold combine_b
  have hle1 : av ⟨1, by simp⟩ ≤ MOD := Nat.le_of_lt (h_av _)
  have hle2 : av ⟨2, by simp⟩ ≤ MOD := Nat.le_of_lt (h_av _)
  have hle3 : av ⟨3, by simp⟩ ≤ MOD := Nat.le_of_lt (h_av _)
  -- Step 1: add (av[1] + 2·av[2] + 3·av[3]) to both sides; LHS becomes
  -- `b + 4·∑bv + 6·MOD` (Nat-subtractions cancel exactly).
  set av1 := av ⟨1, by simp⟩
  set av2 := av ⟨2, by simp⟩
  set av3 := av ⟨3, by simp⟩
  set sumBv := bv ⟨0, by simp⟩ + bv ⟨1, by simp⟩ + bv ⟨2, by simp⟩ + bv ⟨3, by simp⟩
  have e1 : MOD - av1 + av1 = MOD := Nat.sub_add_cancel hle1
  have e2 : (MOD - av2) * 2 + 2 * av2 = MOD * 2 := by
    have h := Nat.sub_add_cancel hle2
    have : (MOD - av2 + av2) * 2 = MOD * 2 := by rw [h]
    linarith
  have e3 : (MOD - av3) * 3 + 3 * av3 = MOD * 3 := by
    have h := Nat.sub_add_cancel hle3
    have : (MOD - av3 + av3) * 3 = MOD * 3 := by rw [h]
    linarith
  have lhs_plus_av :
      (b + bv ⟨0, by simp⟩ * 4 + (bv ⟨1, by simp⟩ * 4 + (MOD - av1)) +
       (bv ⟨2, by simp⟩ * 4 + (MOD - av2) * 2) +
       (bv ⟨3, by simp⟩ * 4 + (MOD - av3) * 3)) + (av1 + 2 * av2 + 3 * av3)
      = b + 4 * sumBv + 6 * MOD := by
    simp only [sumBv]; linarith [e1, e2, e3]
  -- Step 2: take % MOD of both sides; 6·MOD vanishes.
  have step2 :
      ((b + bv ⟨0, by simp⟩ * 4 + (bv ⟨1, by simp⟩ * 4 + (MOD - av1)) +
        (bv ⟨2, by simp⟩ * 4 + (MOD - av2) * 2) +
        (bv ⟨3, by simp⟩ * 4 + (MOD - av3) * 3)) + (av1 + 2 * av2 + 3 * av3)) % MOD
      = (b + 4 * sumBv) % MOD := by
    rw [lhs_plus_av]
    rw [show b + 4 * sumBv + 6 * MOD = (b + 4 * sumBv) + 6 * MOD from by ring]
    rw [Nat.add_mul_mod_self_right]
  -- Step 3: use h_id_mod to replace 4·sumBv with w + ∑i·av[i] under % MOD.
  have step3 : (b + 4 * sumBv) % MOD =
               (b + (w + 1 * av1 + 2 * av2 + 3 * av3)) % MOD := by
    rw [Nat.add_mod b, h_id_mod, ← Nat.add_mod]
  -- Step 4: chain steps 2 and 3, and cancel `av1 + 2·av2 + 3·av3` mod MOD.
  rw [show w + 1 * av1 + 2 * av2 + 3 * av3 = w + (av1 + 2 * av2 + 3 * av3) from by ring] at step3
  rw [show b + (w + (av1 + 2 * av2 + 3 * av3)) = (b + w) + (av1 + 2 * av2 + 3 * av3) from by ring] at step3
  have step23 := step2.trans step3
  -- step23: (LHS + S) % MOD = (b + w + S) % MOD  where S = av1 + 2·av2 + 3·av3
  -- Cancel S via Nat.ModEq.add_right_cancel.
  have S_eq : av1 + 2 * av2 + 3 * av3 = av1 + 2 * av2 + 3 * av3 := rfl
  exact Nat.ModEq.add_right_cancel rfl step23

/-- For chunks where every element has length 4, the flat sum equals the
    sum over the four lanes. -/
theorem flat_sum_eq_lane_sums (chunks : List (List Nat))
    (h : ∀ c ∈ chunks, c.length = 4) :
    chunks.flatten.sum =
      (lane chunks ⟨0, by simp⟩).sum + (lane chunks ⟨1, by simp⟩).sum +
      (lane chunks ⟨2, by simp⟩).sum + (lane chunks ⟨3, by simp⟩).sum := by
  induction chunks with
  | nil => simp [lane]
  | cons c rest ih =>
    have hc : c.length = 4 := h c List.mem_cons_self
    have hrest : ∀ c' ∈ rest, c'.length = 4 :=
      fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    obtain ⟨c0, c1, c2, c3, rfl⟩ : ∃ c0 c1 c2 c3, c = [c0, c1, c2, c3] := by
      match c, hc with | [c0, c1, c2, c3], _ => exact ⟨c0, c1, c2, c3, rfl⟩
    -- Use lane_cons_of_len4 to peel off the head of each lane.
    have l0 := lane_cons_of_len4 [c0, c1, c2, c3] rest hc ⟨0, by simp⟩
    have l1 := lane_cons_of_len4 [c0, c1, c2, c3] rest hc ⟨1, by simp⟩
    have l2 := lane_cons_of_len4 [c0, c1, c2, c3] rest hc ⟨2, by simp⟩
    have l3 := lane_cons_of_len4 [c0, c1, c2, c3] rest hc ⟨3, by simp⟩
    rw [List.flatten_cons, List.sum_append, l0, l1, l2, l3]
    simp only [List.sum_cons]
    -- After simp, [c0,c1,c2,c3][i] should reduce concretely.
    have c0_eq : ([c0, c1, c2, c3] : List Nat)[0] = c0 := rfl
    have c1_eq : ([c0, c1, c2, c3] : List Nat)[1] = c1 := rfl
    have c2_eq : ([c0, c1, c2, c3] : List Nat)[2] = c2 := rfl
    have c3_eq : ([c0, c1, c2, c3] : List Nat)[3] = c3 := rfl
    rw [c0_eq, c1_eq, c2_eq, c3_eq]
    rw [ih hrest]
    simp [List.sum_nil]
    ring

/-- **Inner-loop + combine, starting from zero state.** Captures the case where
    the outer loop runs zero times and we just process `chunks` through the
    inner loop, then run the combination block. Result matches `imp_loop` on
    the flattened bytes modulo MOD.

    The `b += chunks.length * 4 * a` term that compute_pure adds before
    combine (i.e., `b += |flat| * a`) is included here so the equation lines
    up exactly with `imp_loop_snd` — which has `|xs| * init.1` in its closed
    form. -/
theorem inner_combine_from_zero (a b : Nat) (chunks : List (List Nat))
    (h_size : ∀ c ∈ chunks, c.length = 4) :
    let (av, bv) := chunks.foldl inner_step ((fun _ => 0), (fun _ => 0))
    let av_m := vec_mod av
    let bv_m := vec_mod bv
    let n := chunks.length * 4   -- number of bytes processed
    let a_post := a + av_m ⟨0, by simp⟩ + av_m ⟨1, by simp⟩ +
                  av_m ⟨2, by simp⟩ + av_m ⟨3, by simp⟩
    let b_post := combine_b ((b + n * a) % MOD) av_m bv_m
    a_post % MOD = (imp_loop (a, b) chunks.flatten).1 % MOD ∧
    b_post % MOD = (imp_loop (a, b) chunks.flatten).2 % MOD := by
  -- Closed forms from foundation:
  have h_flat_len : chunks.flatten.length = chunks.length * 4 := by
    rw [flatten_length_of_all_len4 chunks h_size]; ring
  -- The unmodded vector identity
  have h_id_unmodded := flat_weighted_sum_eq_lanes chunks h_size
  -- inner_loop_zero_init for each lane: av[i] = (lane chunks i).sum, bv[i] = ws(lane chunks i)
  have h0 := inner_loop_zero_init chunks ⟨0, by simp⟩
  have h1 := inner_loop_zero_init chunks ⟨1, by simp⟩
  have h2 := inner_loop_zero_init chunks ⟨2, by simp⟩
  have h3 := inner_loop_zero_init chunks ⟨3, by simp⟩
  simp only at h_id_unmodded h0 h1 h2 h3
  refine ⟨?_, ?_⟩
  · -- a_post % MOD = (imp_loop init flat).1 % MOD.
    -- Use Nat.ModEq: each `av_i % MOD ≡ av_i`, so the sum-mods agree.
    rw [imp_loop_fst, flat_sum_eq_lane_sums chunks h_size, ← h0.1, ← h1.1, ← h2.1, ← h3.1]
    simp only [vec_mod]
    -- Goal: (a + av₀%MOD + av₁%MOD + av₂%MOD + av₃%MOD) % MOD = (a + av₀ + av₁ + av₂ + av₃) % MOD
    -- where av_i := (List.foldl inner_step _ chunks).1 ⟨i, _⟩
    set av₀ := (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).1 ⟨0, by simp⟩
    set av₁ := (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).1 ⟨1, by simp⟩
    set av₂ := (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).1 ⟨2, by simp⟩
    set av₃ := (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).1 ⟨3, by simp⟩
    -- Prove via Nat.ModEq.
    have m0 : av₀ % MOD ≡ av₀ [MOD MOD] := Nat.mod_modEq _ _
    have m1 : av₁ % MOD ≡ av₁ [MOD MOD] := Nat.mod_modEq _ _
    have m2 : av₂ % MOD ≡ av₂ [MOD MOD] := Nat.mod_modEq _ _
    have m3 : av₃ % MOD ≡ av₃ [MOD MOD] := Nat.mod_modEq _ _
    have main : (a + av₀ % MOD + av₁ % MOD + av₂ % MOD + av₃ % MOD) % MOD =
                (a + av₀ + av₁ + av₂ + av₃) % MOD :=
      (((Nat.ModEq.refl a).add m0).add m1 |>.add m2 |>.add m3)
    rw [main]; ring_nf
  · -- b_post % MOD = (imp_loop init flat).2 % MOD.
    -- Apply combine_b_correct with w := weighted_sum chunks.flatten.
    -- Need: 4 * sumBv_m ≡ weighted_sum flat + ∑i·av_m[i] (mod MOD).
    rw [imp_loop_snd]
    -- Set up the modded av and bv as the abstract Fin 4 → Nat values combine_b takes.
    set av' : Fin 4 → Nat := vec_mod (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).1
    set bv' : Fin 4 → Nat := vec_mod (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).2
    -- av' i < MOD (the precondition combine_b_correct needs).
    have h_av_lt : ∀ i, av' i < MOD := fun i => by
      simp [av', vec_mod]; exact Nat.mod_lt _ (by decide)
    -- The modular identity: 4 * sumBv' ≡ ws(flat) + 1·av'[1] + 2·av'[2] + 3·av'[3] (mod MOD)
    have h_id_mod :
        (4 * (bv' ⟨0, by simp⟩ + bv' ⟨1, by simp⟩ + bv' ⟨2, by simp⟩ + bv' ⟨3, by simp⟩)) % MOD =
        (weighted_sum chunks.flatten + 1 * av' ⟨1, by simp⟩ + 2 * av' ⟨2, by simp⟩ +
            3 * av' ⟨3, by simp⟩) % MOD := by
      -- Unmodded identity from flat_weighted_sum_eq_lanes:
      -- ws(flat) + 1*av[1] + 2*av[2] + 3*av[3] = 4*(bv[0]+bv[1]+bv[2]+bv[3])
      -- where av[i] = (lane i).sum, bv[i] = ws(lane i).
      have hid := h_id_unmodded
      -- Replace lane sums (av side) and lane weighted_sums (bv side) with the
      -- inner_step result components. Note: h0.1 isn't applicable here because
      -- (lane chunks 0).sum doesn't appear in the hypothesis (only via h1..h3 in
      -- the LHS weighted-sum terms, and h0..h3 via the weighted_sum bv terms).
      rw [← h1.1, ← h2.1, ← h3.1, ← h0.2, ← h1.2, ← h2.2, ← h3.2] at hid
      -- Now hid: ws(flat) + 1*av_unmodded[1] + ... = 4 * (bv_unmodded[0] + ...)
      -- Apply mod to both sides:
      have hid_mod := congrArg (· % MOD) hid
      simp only at hid_mod
      -- Replace each av_unmodded[i] with av'[i] = av_unmodded[i] % MOD (mod MOD).
      -- Use Nat.ModEq.
      simp only [av', bv', vec_mod]
      -- Want: 4 * (av₀%MOD + av₁%MOD + av₂%MOD + av₃%MOD) ≡ ws + 1·(av₁%MOD) + 2·(av₂%MOD) + 3·(av₃%MOD) [MOD MOD]
      -- where av_i means the inner_loop output for component i.
      set bv₀ := (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).2 ⟨0, by simp⟩
      set bv₁ := (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).2 ⟨1, by simp⟩
      set bv₂ := (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).2 ⟨2, by simp⟩
      set bv₃ := (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).2 ⟨3, by simp⟩
      set av₁ := (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).1 ⟨1, by simp⟩
      set av₂ := (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).1 ⟨2, by simp⟩
      set av₃ := (List.foldl inner_step ((fun _ => 0), (fun _ => 0)) chunks).1 ⟨3, by simp⟩
      -- hid_mod (after rewrites): (ws + 1*av₁ + 2*av₂ + 3*av₃) % MOD = (4*(bv₀+bv₁+bv₂+bv₃)) % MOD
      have lhs_eq : 4 * (bv₀ % MOD + bv₁ % MOD + bv₂ % MOD + bv₃ % MOD) ≡
                    4 * (bv₀ + bv₁ + bv₂ + bv₃) [MOD MOD] :=
        Nat.ModEq.mul_left 4
          (((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).add (Nat.mod_modEq _ _) |>.add
            (Nat.mod_modEq _ _))
      have rhs_eq : weighted_sum chunks.flatten + 1 * (av₁ % MOD) + 2 * (av₂ % MOD) + 3 * (av₃ % MOD) ≡
                    weighted_sum chunks.flatten + 1 * av₁ + 2 * av₂ + 3 * av₃ [MOD MOD] :=
        (((Nat.ModEq.refl (weighted_sum chunks.flatten)).add
              (Nat.ModEq.mul_left 1 (Nat.mod_modEq _ _))).add
            (Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _))).add
          (Nat.ModEq.mul_left 3 (Nat.mod_modEq _ _))
      -- hid is the unmodded identity (after rewriting in inner_step terms):
      --   ws + 1*av₁ + 2*av₂ + 3*av₃ = 4 * (bv₀ + bv₁ + bv₂ + bv₃)
      -- Take % MOD: hid_eq below.
      have hid_eq : (weighted_sum chunks.flatten + 1 * av₁ + 2 * av₂ + 3 * av₃) % MOD =
                    (4 * (bv₀ + bv₁ + bv₂ + bv₃)) % MOD := by rw [hid]
      -- Chain: lhs % MOD = 4*(bv₀+...+bv₃) % MOD       (lhs_eq)
      --                  = (ws + 1*av₁ + 2*av₂ + 3*av₃) % MOD   (hid_eq.symm)
      --                  = (ws + 1*(av₁%MOD) + 2*(av₂%MOD) + 3*(av₃%MOD)) % MOD  (rhs_eq.symm)
      have := (lhs_eq.trans (Nat.ModEq.symm (Nat.ModEq.refl _).symm)).symm
      calc 4 * (bv₀ % MOD + bv₁ % MOD + bv₂ % MOD + bv₃ % MOD) % MOD
          = 4 * (bv₀ + bv₁ + bv₂ + bv₃) % MOD := lhs_eq
        _ = (weighted_sum chunks.flatten + 1 * av₁ + 2 * av₂ + 3 * av₃) % MOD := hid_eq.symm
        _ = (weighted_sum chunks.flatten + 1 * (av₁ % MOD) + 2 * (av₂ % MOD) + 3 * (av₃ % MOD)) % MOD := rhs_eq.symm
    -- Apply combine_b_correct.
    have hcomb := combine_b_correct ((b + chunks.length * 4 * a) % MOD)
                    (weighted_sum chunks.flatten) av' bv' h_av_lt h_id_mod
    rw [hcomb]
    -- Goal: ((b + n*a) % MOD + ws(flat)) % MOD = (b + flat.length * a + ws(flat)) % MOD
    rw [flatten_length_of_all_len4 chunks h_size]
    rw [Nat.add_mod _ (weighted_sum chunks.flatten), Nat.mod_mod, ← Nat.add_mod]
    ring_nf

/-- **Inner-loop + combine + trailing, all from zero state.** The full pipeline
    for inputs that fit in a single rem_chunk pass (no outer-loop iteration).
    Result matches `imp_loop` on `chunks.flatten ++ trailing` mod MOD. -/
theorem inner_combine_trailing_from_zero (a b : Nat) (chunks : List (List Nat))
    (trailing : List Nat) (h_size : ∀ c ∈ chunks, c.length = 4) :
    let (av, bv) := chunks.foldl inner_step ((fun _ => 0), (fun _ => 0))
    let av_m := vec_mod av
    let bv_m := vec_mod bv
    let n := chunks.length * 4
    let a_post := a + av_m ⟨0, by simp⟩ + av_m ⟨1, by simp⟩ +
                  av_m ⟨2, by simp⟩ + av_m ⟨3, by simp⟩
    let b_post := combine_b ((b + n * a) % MOD) av_m bv_m
    let (a_final, b_final) := trailing.foldl trailing_step (a_post, b_post)
    a_final % MOD = (imp_loop (a, b) (chunks.flatten ++ trailing)).1 % MOD ∧
    b_final % MOD = (imp_loop (a, b) (chunks.flatten ++ trailing)).2 % MOD := by
  -- The pre-trailing state (a_post, b_post) agrees with imp_loop (a, b) flat mod MOD.
  have pre := inner_combine_from_zero a b chunks h_size
  simp only at pre
  -- Pull out the concrete state-pair S; let imp_loop_mod_eq do the work.
  set S : Nat × Nat :=
    let p := chunks.foldl inner_step ((fun _ => 0), (fun _ => 0))
    let av_m := vec_mod p.1
    let bv_m := vec_mod p.2
    (a + av_m ⟨0, by simp⟩ + av_m ⟨1, by simp⟩ + av_m ⟨2, by simp⟩ + av_m ⟨3, by simp⟩,
     combine_b ((b + chunks.length * 4 * a) % MOD) av_m bv_m)
  have hmod_eq := imp_loop_mod_eq S (imp_loop (a, b) chunks.flatten) trailing pre.1 pre.2
  rw [← imp_loop_append] at hmod_eq
  exact hmod_eq

/-- `compute_pure_tail` starting from zero accumulators equals `adler32_run`
    on the concatenated bytes, when `rem`'s length divides 4.

    Combines `inner_combine_trailing_from_zero` (gives mod-MOD equality with
    `imp_loop` on `(chunks4 rem).flatten ++ trailing`) with `chunks4_flatten`
    (which says that equals `rem ++ trailing`) and
    `adler32_run_eq_imp_loop_mod_of_lt` (which says `adler32_run` = `imp_loop`
    mod MOD). The let-binding bracketing through the foldl chain is aligned
    via `dsimp only` reducing the match to projections. -/
theorem compute_pure_tail_correct (a b : Nat) (rem trailing : List Nat)
    (h_div : rem.length % 4 = 0)
    (ha : a < MOD) (hb : b < MOD) :
    compute_pure_tail a b rem trailing (fun _ => 0) (fun _ => 0) =
      adler32_run (a, b) (rem ++ trailing) := by
  unfold compute_pure_tail
  have h_chunks_len : ∀ c ∈ chunks4 rem, c.length = 4 := chunks4_len4 rem
  have h_flat : (chunks4 rem).flatten = rem := chunks4_flatten _ h_div
  have h_len_eq : (chunks4 rem).length * 4 = rem.length := by
    have h := flatten_length_of_all_len4 (chunks4 rem) h_chunks_len
    rw [h_flat] at h
    omega
  have key := inner_combine_trailing_from_zero a b (chunks4 rem) trailing h_chunks_len
  simp only at key
  rw [h_flat, h_len_eq] at key
  unfold combine_b at key
  have hspec := adler32_run_eq_imp_loop_mod_of_lt (a, b) (rem ++ trailing) ha hb
  -- The compute_pure_tail term uses `match` syntax; the foldl-result projection is
  -- equivalent. Reduce the match to projections via `dsimp only`.
  dsimp only
  ext
  · rw [key.1, ← hspec.1]
  · rw [key.2, ← hspec.2]

/-- **Theorem 2 for short inputs** (no outer-loop iteration). When the byte
    list fits entirely in the rem_chunk pass, compute_pure agrees with
    adler32_spec componentwise. Special case used as a warm-up to the general
    `compute_pure_eq_spec` below; proved here directly by reducing the outer
    loop on `[]` to the identity and invoking `compute_pure_tail_correct`. -/
theorem compute_pure_eq_spec_short (self : Adler32) (bytes : List Std.U8)
    (ha : self.a.val < MOD) (hb : self.b.val < MOD)
    (h_short : bytes.length < CHUNK_SIZE) :
    compute_pure self bytes = adler32_spec self bytes := by
  unfold compute_pure
  set raw : List Nat := bytes.map (·.val)
  have h_raw_len : raw.length = bytes.length := by simp [raw]
  -- main_len < CHUNK_SIZE, so chunked_len = 0 and chunked = [].
  have h_main_lt : raw.length - raw.length % 4 < CHUNK_SIZE := by
    rw [h_raw_len]; omega
  have h_chunked_zero : (raw.length - raw.length % 4) % CHUNK_SIZE =
                       raw.length - raw.length % 4 :=
    Nat.mod_eq_of_lt h_main_lt
  -- Reduce the outer-loop foldl on [] to identity.
  simp only [h_chunked_zero, Nat.sub_self, List.take_zero, List.drop_zero,
             List.toChunks, List.foldl_nil]
  -- Goal is now `compute_pure_tail (self.a.val) (self.b.val) main_bytes remainder 0 0 = adler32_spec self bytes`.
  -- main_bytes.length % 4 = 0 by construction.
  have h_div : (raw.take (raw.length - raw.length % 4)).length % 4 = 0 := by
    rw [List.length_take]; omega
  -- main_bytes ++ remainder = raw (List.take_append_drop).
  have h_concat : raw.take (raw.length - raw.length % 4) ++
                  raw.drop (raw.length - raw.length % 4) = raw :=
    List.take_append_drop _ _
  -- Apply compute_pure_tail_correct.
  rw [compute_pure_tail_correct self.a.val self.b.val
       (raw.take (raw.length - raw.length % 4))
       (raw.drop (raw.length - raw.length % 4)) h_div ha hb]
  rw [h_concat]
  rfl

/-! ### Outer-loop invariant: collapse all the intermediate mods

Each outer iteration runs the inner_step foldl over its CHUNK_SIZE chunk
(continuing from the previous modded `av`, `bv`), then adds `CHUNK_SIZE * a`
to `b`, then mods all three. The claim: modulo MOD, the cumulative result
equals running inner_step from zero over *all* the sub-chunks at once. -/

/-- `inner_step` foldl mod-MOD invariance: if start states agree mod MOD
    componentwise, so do the foldl results. -/
theorem inner_step_foldl_mod_eq (av av' bv bv' : Fin 4 → Nat)
    (chunks : List (List Nat))
    (h_av : ∀ i, av i % MOD = av' i % MOD)
    (h_bv : ∀ i, bv i % MOD = bv' i % MOD) :
    let (a1, b1) := chunks.foldl inner_step (av, bv)
    let (a2, b2) := chunks.foldl inner_step (av', bv')
    (∀ i, a1 i % MOD = a2 i % MOD) ∧ (∀ i, b1 i % MOD = b2 i % MOD) := by
  induction chunks generalizing av av' bv bv' with
  | nil => exact ⟨h_av, h_bv⟩
  | cons c rest ih =>
    simp only [List.foldl]
    apply ih
    · -- new av agrees mod MOD: (av i + chunk[i]) ≡ (av' i + chunk[i]) (mod MOD)
      intro i
      have ha : av i ≡ av' i [MOD MOD] := h_av i
      exact (ha.add (Nat.ModEq.refl ((c[i.val]?).getD 0)) :
              av i + _ ≡ av' i + _ [MOD MOD])
    · -- new bv agrees mod MOD.
      intro i
      have ha : av i ≡ av' i [MOD MOD] := h_av i
      have hb : bv i ≡ bv' i [MOD MOD] := h_bv i
      exact (hb.add (ha.add (Nat.ModEq.refl ((c[i.val]?).getD 0))) :
              bv i + (av i + _) ≡ bv' i + (av' i + _) [MOD MOD])

/-- **Outer-loop collapse**: the outer loop's intermediate mods don't change
    the cumulative result mod MOD. Equivalent (mod MOD) to running inner_step
    on all the concatenated sub-chunks at once, with b adjusted by
    `outer_chunks.length * CHUNK_SIZE * a`. -/
theorem outer_loop_collapse (a : Nat) (outer_chunks : List (List Nat))
    (b₀ : Nat) (av₀ bv₀ : Fin 4 → Nat) :
    let state := outer_chunks.foldl (outer_step a) (b₀, av₀, bv₀)
    let all_subs := outer_chunks.flatMap chunks4
    let inner_final := all_subs.foldl inner_step (av₀, bv₀)
    state.1 % MOD = (b₀ + outer_chunks.length * CHUNK_SIZE * a) % MOD ∧
    (∀ i, state.2.1 i % MOD = inner_final.1 i % MOD) ∧
    (∀ i, state.2.2 i % MOD = inner_final.2 i % MOD) := by
  induction outer_chunks generalizing b₀ av₀ bv₀ with
  | nil => simp
  | cons c rest ih =>
    -- After one outer iteration, the new state is (b', av_m, bv_m).
    -- Apply ih to rest starting from this state.
    set inner_c := (chunks4 c).foldl inner_step (av₀, bv₀) with inner_c_eq
    set b' := (b₀ + CHUNK_SIZE * a) % MOD with b'_eq
    set av_m := vec_mod inner_c.1 with av_m_eq
    set bv_m := vec_mod inner_c.2 with bv_m_eq
    have ih' := ih b' av_m bv_m
    simp only at ih'
    -- The state after c :: rest is rest.foldl (outer_step a) (outer_step a (b₀, av₀, bv₀) c).
    -- outer_step a (b₀, av₀, bv₀) c = (b', av_m, bv_m), so state = rest.foldl ... (b', av_m, bv_m).
    have state_eq : (c :: rest).foldl (outer_step a) (b₀, av₀, bv₀) =
                    rest.foldl (outer_step a) (b', av_m, bv_m) := by
      simp only [List.foldl, outer_step, b'_eq, av_m_eq, bv_m_eq, inner_c_eq]
    rw [state_eq]
    -- For the b-component: state.1 % MOD = (b' + rest.length * CHUNK_SIZE * a) % MOD
    --                                    = (b₀ + (rest.length + 1) * CHUNK_SIZE * a) % MOD.
    refine ⟨?_, ?_, ?_⟩
    · -- b-component
      rw [ih'.1, b'_eq]
      -- (((b₀ + CHUNK_SIZE * a) % MOD) + rest.length * CHUNK_SIZE * a) % MOD =
      --   (b₀ + (rest.length + 1) * CHUNK_SIZE * a) % MOD
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simp [List.length_cons]; ring_nf
    · -- av-component
      intro i
      rw [ih'.2.1 i]
      -- ((c :: rest).flatMap chunks4).foldl inner_step (av₀, bv₀) = (rest.flatMap chunks4).foldl inner_step (av', bv')
      -- where (av', bv') = (chunks4 c).foldl inner_step (av₀, bv₀) = inner_c.
      -- Use inner_step_foldl_mod_eq: (av_m, bv_m) ≡ (inner_c.1, inner_c.2) mod MOD, so foldls match mod MOD.
      have h_av_eq : ∀ j, av_m j % MOD = inner_c.1 j % MOD :=
        fun j => by simp [av_m_eq, vec_mod]
      have h_bv_eq : ∀ j, bv_m j % MOD = inner_c.2 j % MOD :=
        fun j => by simp [bv_m_eq, vec_mod]
      have hfm := inner_step_foldl_mod_eq av_m inner_c.1 bv_m inner_c.2
                    (rest.flatMap chunks4) h_av_eq h_bv_eq
      simp only at hfm
      rw [hfm.1 i]
      simp [List.flatMap_cons, List.foldl_append, inner_c_eq]
    · -- bv-component (symmetric to av-component)
      intro i
      rw [ih'.2.2 i]
      have h_av_eq : ∀ j, av_m j % MOD = inner_c.1 j % MOD :=
        fun j => by simp [av_m_eq, vec_mod]
      have h_bv_eq : ∀ j, bv_m j % MOD = inner_c.2 j % MOD :=
        fun j => by simp [bv_m_eq, vec_mod]
      have hfm := inner_step_foldl_mod_eq av_m inner_c.1 bv_m inner_c.2
                    (rest.flatMap chunks4) h_av_eq h_bv_eq
      simp only at hfm
      rw [hfm.2 i]
      simp [List.flatMap_cons, List.foldl_append, inner_c_eq]

/-- `chunks4` distributes over `++` when both summands have length divisible by 4. -/
theorem chunks4_append : ∀ (xs ys : List Nat), xs.length % 4 = 0 →
    chunks4 (xs ++ ys) = chunks4 xs ++ chunks4 ys
  | a :: b :: c :: d :: rest, ys, h => by
    have h' : rest.length % 4 = 0 := by simp at h; omega
    simp [chunks4, chunks4_append rest ys h']
  | [], _, _ => by simp [chunks4]
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h
  | [_, _, _], _, h => by simp at h

/-- `compute_pure_tail` result is invariant under mod-MOD equivalent starting state. -/
theorem compute_pure_tail_mod_invariant (a b b' : Nat) (rem trailing : List Nat)
    (av₀ av₀' bv₀ bv₀' : Fin 4 → Nat)
    (h_b : b % MOD = b' % MOD)
    (h_av : ∀ i, av₀ i % MOD = av₀' i % MOD)
    (h_bv : ∀ i, bv₀ i % MOD = bv₀' i % MOD) :
    compute_pure_tail a b rem trailing av₀ bv₀ =
    compute_pure_tail a b' rem trailing av₀' bv₀' := by
  unfold compute_pure_tail
  dsimp only
  -- inner_step foldl results agree mod MOD componentwise.
  have hfm := inner_step_foldl_mod_eq av₀ av₀' bv₀ bv₀' (chunks4 rem) h_av h_bv
  simp only at hfm
  set p := (chunks4 rem).foldl inner_step (av₀, bv₀)
  set p' := (chunks4 rem).foldl inner_step (av₀', bv₀')
  -- vec_mod p.1 = vec_mod p'.1 (as functions): both are `fun i => p.1 i % MOD` etc.
  have vm_av : vec_mod p.1 = vec_mod p'.1 := by
    funext i; exact hfm.1 i
  have vm_bv : vec_mod p.2 = vec_mod p'.2 := by
    funext i; exact hfm.2 i
  -- b adjustments also match mod MOD: (b + rem.length * a) ≡ (b' + rem.length * a) mod MOD.
  have hb_eq : (b + rem.length * a) % MOD = (b' + rem.length * a) % MOD := by
    rw [Nat.add_mod, h_b, ← Nat.add_mod]
  -- The final value compares two foldl trailing_step. Their starting (a, b) parts
  -- agree mod MOD (a part is identical; b part agrees mod MOD). So the trailing
  -- results agree mod MOD componentwise. Then final % MOD gives identical pairs.
  rw [vm_av, vm_bv]
  -- Now goal is: foldl trailing_step (a, X) trailing  vs  foldl trailing_step (a, X') trailing
  -- where X and X' differ only by the (b + ...) % MOD vs (b' + ...) % MOD term.
  -- Use imp_loop_mod_eq.
  have hmod := imp_loop_mod_eq
    (a + vec_mod p'.1 ⟨0, by simp⟩ + vec_mod p'.1 ⟨1, by simp⟩ +
        vec_mod p'.1 ⟨2, by simp⟩ + vec_mod p'.1 ⟨3, by simp⟩,
     (b + rem.length * a) % MOD +
      vec_mod p'.2 ⟨0, by simp⟩ * 4 +
      (vec_mod p'.2 ⟨1, by simp⟩ * 4 + (MOD - vec_mod p'.1 ⟨1, by simp⟩)) +
      (vec_mod p'.2 ⟨2, by simp⟩ * 4 + (MOD - vec_mod p'.1 ⟨2, by simp⟩) * 2) +
      (vec_mod p'.2 ⟨3, by simp⟩ * 4 + (MOD - vec_mod p'.1 ⟨3, by simp⟩) * 3))
    (a + vec_mod p'.1 ⟨0, by simp⟩ + vec_mod p'.1 ⟨1, by simp⟩ +
        vec_mod p'.1 ⟨2, by simp⟩ + vec_mod p'.1 ⟨3, by simp⟩,
     (b' + rem.length * a) % MOD +
      vec_mod p'.2 ⟨0, by simp⟩ * 4 +
      (vec_mod p'.2 ⟨1, by simp⟩ * 4 + (MOD - vec_mod p'.1 ⟨1, by simp⟩)) +
      (vec_mod p'.2 ⟨2, by simp⟩ * 4 + (MOD - vec_mod p'.1 ⟨2, by simp⟩) * 2) +
      (vec_mod p'.2 ⟨3, by simp⟩ * 4 + (MOD - vec_mod p'.1 ⟨3, by simp⟩) * 3))
    trailing rfl
    (by simp only [hb_eq])
  ext
  · simp only
    exact hmod.1
  · simp only
    exact hmod.2

/-! ### Sanity check: empty-bytes case

Demonstrates the framework end-to-end on the simplest possible input. The
combination step's `6·MOD` baggage from `(MOD−0) + 2·(MOD−0) + 3·(MOD−0)` is
absorbed by the final `% MOD`. -/

theorem compute_pure_empty (self : Adler32)
    (ha : self.a.val < MOD) (hb : self.b.val < MOD) :
    compute_pure self [] = (self.a.val, self.b.val) := by
  unfold compute_pure compute_pure_tail
  simp [List.toChunks, vec_mod]
  refine ⟨?_, ?_⟩
  · exact ha
  · exact hb

/-- Theorem 2 specialized to empty input. -/
theorem compute_pure_eq_spec_empty (self : Adler32)
    (ha : self.a.val < MOD) (hb : self.b.val < MOD) :
    compute_pure self [] = adler32_spec self [] := by
  rw [compute_pure_empty self ha hb]
  simp [adler32_spec, adler32_run]

/-! ## Status

**Theorem 2** (`compute_pure_eq_spec`): ✅ **fully proved**. Zero sorries in
its body and all helper lemmas. Built from:
* Vector→scalar identity (`flat_weighted_sum_eq_lanes`)
* Modular adjustment (`adjustment_collapses_mod`, `combine_b_correct`)
* Outer-loop collapse (`outer_loop_collapse`, `inner_step_foldl_mod_eq`)
* Tail correctness (`compute_pure_tail_correct`,
  `compute_pure_tail_mod_invariant`, `compute_pure_tail_absorb_prev`)
* `List.toChunks` plumbing (`toChunks_flatten_eq`, `toChunks_chunks_len`,
  `toChunks_length_of_dvd`)

**Theorem 1** (`compute_refines_compute_pure`): in progress. The work is:

  (a) Add a "value-tracking" postcondition to each `compute_loopN_safe_aux`.
      Currently they're `⦃ _ => True ⦄`; they need to expose the exact final
      values of `(a_vec, b_vec)` (or `a`, `b`) in terms of the input chunks.

  (b) For the `_aux`s, this means the induction's postcondition becomes an
      equality with a `List.foldl` over the remaining chunks. The step-cases
      we already proved go through with `omega` replaced by `ring`/`linarith`
      on the closed-form sums.

  (c) For the top-level `compute_no_panic`'s structure, each `step` and
      `step with` invocation needs its postcondition tracked through; the
      `simp_all`/`scalar_tac +nonLin` repeats need to become explicit equality
      reasoning.

  (d) Final unification with `compute_pure`'s structure: each Aeneas-extracted
      block (cast, mul, add, rem_assign, …) corresponds to a specific operation
      in `compute_pure`. Need lemmas: `U32X4.from`'s spec already gives this
      for `inner_step`; `rem_assign`'s spec for `vec_mod`; etc.

Estimated remaining effort for theorem 1: ~1000-1500 lines of Lean.

## Theorem 1 — value-tracking specs for each compute_loopN -/

/-! ### compute_loop4 — trailing-byte loop

Mirrors `compute_loop4_safe_aux` from PanicFreedom.lean, with the
postcondition strengthened to track `(a, b)` exactly as
`trailing_step` foldl over the remaining bytes. -/

/-- Helper: cast a U8 byte to U32 preserves its value. -/
private theorem from_u32_u8_val (byte : Std.U8) :
    (core.convert.num.FromU32U8.from byte).val = byte.val := by
  simp

/-- Inductive aux for `compute_loop4` value-tracking. Mirrors
    `compute_loop4_safe_aux` with strengthened postcondition. -/
private theorem compute_loop4_correct_aux (n : Nat)
    (iter : core.slice.iter.Iter Std.U8) (a b : Std.U32)
    (hlen : iter.slice.val.length - iter.i ≤ n)
    (ha : a.val + n * 255 ≤ Std.U32.max)
    (hb : b.val + n * a.val + 255 * n * (n + 1) / 2 ≤ Std.U32.max) :
    compute_loop4 iter a b ⦃ p =>
      (p.1.val, p.2.val) =
        ((iter.slice.val.map (·.val)).drop iter.i).foldl trailing_step
          (a.val, b.val) ⦄ := by
  induction n generalizing iter a b with
  | zero =>
    have h : iter.i ≥ iter.slice.val.length := by omega
    unfold algo.Adler32.compute_loop4
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len,
          show ¬ iter.i < iter.slice.val.length from Nat.not_lt.mpr h, WP.spec_ok]
    have hdrop : List.drop iter.i (iter.slice.val.map (·.val)) = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    rw [hdrop]; simp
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
      have htri : 255 * (k+1) * (k+1+1) / 2 = 255 * k * (k+1) / 2 + 255 * (k+1) := by
        have h1 : 255 * (k+1) * (k+1+1) = 255 * k * (k+1) + 255 * (k+1) * 2 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
      have ih_app : compute_loop4 { slice := iter.slice, i := iter.i + 1 } a1 b1
                    ⦃ p => (p.1.val, p.2.val) =
                      ((iter.slice.val.map (·.val)).drop (iter.i + 1)).foldl trailing_step
                        (a1.val, b1.val) ⦄ := by
        apply ih
        · show iter.slice.val.length - (iter.i + 1) ≤ k; omega
        · simp_all; scalar_tac +nonLin
        · simp only [show ∀ (x : Std.U8), (core.convert.num.FromU32U8.from x).val = x.val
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
      have ⟨p, hp, hpp⟩ := Aeneas.Std.WP.spec_imp_exists ih_app
      apply Aeneas.Std.WP.exists_imp_spec
      refine ⟨p, hp, ?_⟩
      -- Goal: foldl trailing_step (a.val, b.val) (drop iter.i (slice.map ·.val))
      -- The list at iter.i: slice.map ·.val drop iter.i = slice[i].val :: drop (i+1)
      have hlt_map : iter.i < (iter.slice.val.map (·.val)).length := by simp; exact hlt
      have h_drop : (iter.slice.val.map (·.val)).drop iter.i =
                    (iter.slice.val.map (·.val))[iter.i] ::
                    (iter.slice.val.map (·.val)).drop (iter.i + 1) :=
        List.drop_eq_getElem_cons hlt_map
      rw [h_drop]
      simp only [List.foldl_cons]
      rw [hpp]
      simp only [from_u32_u8_val] at a1_post
      have ha1 : a1.val = a.val + iter.slice.val[iter.i].val := a1_post
      have hb1 : b1.val = b.val + a1.val := b1_post
      simp only [List.getElem_map]
      have : trailing_step (a.val, b.val) iter.slice.val[iter.i].val = (a1.val, b1.val) := by
        simp [trailing_step, ha1, hb1]
      rw [this]
    · simp [hlt, WP.spec_ok]
      have hdrop : List.drop iter.i (iter.slice.val.map (·.val)) = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      rw [hdrop]; simp

theorem compute_loop4_correct (iter : core.slice.iter.Iter Std.U8) (a b : Std.U32)
    (hlen : iter.slice.val.length - iter.i ≤ 3)
    (ha : a.val + 765 ≤ Std.U32.max)
    (hb : b.val + 3 * a.val + 1530 ≤ Std.U32.max) :
    compute_loop4 iter a b ⦃ p =>
      (p.1.val, p.2.val) =
        ((iter.slice.val.map (·.val)).drop iter.i).foldl trailing_step
          (a.val, b.val) ⦄ := by
  apply compute_loop4_correct_aux 3 iter a b hlen
  · scalar_tac
  · scalar_tac

/-! ### compute_loop2 / compute_loop3 — sum a U32 list

`compute_loop2` folds `+` over `a_vec` elements into `a`. `compute_loop3` is
the same shape over `b_vec` elements into `b`. Both are at most 4 iterations
(over a `U32X4`). -/

private theorem compute_loop2_correct_aux (n : Nat)
    (iter : core.slice.iter.Iter Std.U32) (a vmax : Std.U32)
    (hlen : iter.slice.val.length - iter.i ≤ n)
    (hv : ∀ i, iter.i ≤ i → i < iter.slice.val.length → (iter.slice.val[i]!).val ≤ vmax.val)
    (ha : a.val + n * vmax.val ≤ Std.U32.max) :
    compute_loop2 iter a ⦃ a' => a'.val =
      a.val + ((iter.slice.val.map (·.val)).drop iter.i).sum ⦄ := by
  induction n generalizing iter a with
  | zero =>
    have h : iter.i ≥ iter.slice.val.length := by omega
    unfold algo.Adler32.compute_loop2
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len,
          show ¬ iter.i < iter.slice.val.length from Nat.not_lt.mpr h, WP.spec_ok]
    have hdrop : List.drop iter.i (iter.slice.val.map (·.val)) = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    rw [hdrop]; simp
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
      have h_a1_bnd : a1.val + k * vmax.val ≤ Std.U32.max := by
        have ha1 := a1_post; have he := h_elem
        calc a1.val + k * vmax.val
            ≤ (a.val + vmax.val) + k * vmax.val := by omega
          _ = a.val + (k + 1) * vmax.val := by ring
          _ ≤ Std.U32.max := ha
      have ih_app : compute_loop2 { slice := iter.slice, i := iter.i + 1 } a1
                    ⦃ a' => a'.val = a1.val +
                      ((iter.slice.val.map (·.val)).drop (iter.i + 1)).sum ⦄ := by
        apply ih
        · simp; omega
        · intro j hj hlt'; simp at hj hlt'; exact hv j (by omega) hlt'
        · exact h_a1_bnd
      have ⟨a', ha', hpa'⟩ := Aeneas.Std.WP.spec_imp_exists ih_app
      apply Aeneas.Std.WP.exists_imp_spec
      refine ⟨a', ha', ?_⟩
      -- Goal: a'.val = a.val + drop iter.i (slice.map .val) |>.sum
      have hlt_map : iter.i < (iter.slice.val.map (·.val)).length := by simp; exact hlt
      have h_drop : (iter.slice.val.map (·.val)).drop iter.i =
                    (iter.slice.val.map (·.val))[iter.i] ::
                    (iter.slice.val.map (·.val)).drop (iter.i + 1) :=
        List.drop_eq_getElem_cons hlt_map
      rw [h_drop, List.sum_cons]
      simp only [List.getElem_map]
      rw [hpa']; rw [a1_post]; omega
    · simp [hlt, WP.spec_ok]
      have hdrop : List.drop iter.i (iter.slice.val.map (·.val)) = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      rw [hdrop]; simp

theorem compute_loop2_correct (iter : core.slice.iter.Iter Std.U32) (a : Std.U32)
    (h_i0 : iter.i = 0)
    (hlen : iter.slice.val.length - iter.i ≤ 4)
    (hv0 : (iter.slice.val[0]!).val ≤ MOD ∧ (iter.slice.val[1]!).val ≤ MOD ∧
           (iter.slice.val[2]!).val ≤ MOD ∧ (iter.slice.val[3]!).val ≤ MOD)
    (ha : a.val + 4 * MOD ≤ Std.U32.max) :
    compute_loop2 iter a ⦃ a' => a'.val =
      a.val + ((iter.slice.val.map (·.val)).drop iter.i).sum ⦄ := by
  have h_vmax : (65521#u32).val = MOD := by rfl
  have h_bnd : a.val + 4 * (65521#u32).val ≤ Std.U32.max := by rw [h_vmax]; exact ha
  apply compute_loop2_correct_aux 4 iter a 65521#u32 hlen ?_ h_bnd
  intro i hi hlt
  rw [h_vmax]
  have hi4 : i < 4 := by omega
  match i, hi4 with
  | 0, _ => exact hv0.1
  | 1, _ => exact hv0.2.1
  | 2, _ => exact hv0.2.2.1
  | 3, _ => exact hv0.2.2.2

private theorem compute_loop3_correct_aux (n : Nat)
    (iter : core.slice.iter.Iter Std.U32) (b vmax : Std.U32)
    (hlen : iter.slice.val.length - iter.i ≤ n)
    (hv : ∀ i, iter.i ≤ i → i < iter.slice.val.length → (iter.slice.val[i]!).val ≤ vmax.val)
    (hb : b.val + n * vmax.val ≤ Std.U32.max) :
    compute_loop3 iter b ⦃ b' => b'.val =
      b.val + ((iter.slice.val.map (·.val)).drop iter.i).sum ⦄ := by
  induction n generalizing iter b with
  | zero =>
    have h : iter.i ≥ iter.slice.val.length := by omega
    unfold algo.Adler32.compute_loop3
    simp [core.slice.iter.IteratorSliceIter.next, Slice.len,
          show ¬ iter.i < iter.slice.val.length from Nat.not_lt.mpr h, WP.spec_ok]
    have hdrop : List.drop iter.i (iter.slice.val.map (·.val)) = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    rw [hdrop]; simp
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
      have h_b1_bnd : b1.val + k * vmax.val ≤ Std.U32.max := by
        have hb1 := b1_post; have he := h_elem
        calc b1.val + k * vmax.val
            ≤ (b.val + vmax.val) + k * vmax.val := by omega
          _ = b.val + (k + 1) * vmax.val := by ring
          _ ≤ Std.U32.max := hb
      have ih_app : compute_loop3 { slice := iter.slice, i := iter.i + 1 } b1
                    ⦃ b' => b'.val = b1.val +
                      ((iter.slice.val.map (·.val)).drop (iter.i + 1)).sum ⦄ := by
        apply ih
        · simp; omega
        · intro j hj hlt'; simp at hj hlt'; exact hv j (by omega) hlt'
        · exact h_b1_bnd
      have ⟨b', hb', hpb'⟩ := Aeneas.Std.WP.spec_imp_exists ih_app
      apply Aeneas.Std.WP.exists_imp_spec
      refine ⟨b', hb', ?_⟩
      have hlt_map : iter.i < (iter.slice.val.map (·.val)).length := by simp; exact hlt
      have h_drop : (iter.slice.val.map (·.val)).drop iter.i =
                    (iter.slice.val.map (·.val))[iter.i] ::
                    (iter.slice.val.map (·.val)).drop (iter.i + 1) :=
        List.drop_eq_getElem_cons hlt_map
      rw [h_drop, List.sum_cons]
      simp only [List.getElem_map]
      rw [hpb']; rw [b1_post]; omega
    · simp [hlt, WP.spec_ok]
      have hdrop : List.drop iter.i (iter.slice.val.map (·.val)) = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      rw [hdrop]; simp

theorem compute_loop3_correct (iter : core.slice.iter.Iter Std.U32) (b vmax : Std.U32)
    (h_i0 : iter.i = 0)
    (hlen : iter.slice.val.length - iter.i ≤ 4)
    (hv0 : (iter.slice.val[0]!).val ≤ vmax.val ∧ (iter.slice.val[1]!).val ≤ vmax.val ∧
           (iter.slice.val[2]!).val ≤ vmax.val ∧ (iter.slice.val[3]!).val ≤ vmax.val)
    (hb : b.val + 4 * vmax.val ≤ Std.U32.max) :
    compute_loop3 iter b ⦃ b' => b'.val =
      b.val + ((iter.slice.val.map (·.val)).drop iter.i).sum ⦄ := by
  apply compute_loop3_correct_aux 4 iter b vmax hlen ?_ hb
  intro i hi hlt
  have hi4 : i < 4 := by omega
  match i, hi4 with
  | 0, _ => exact hv0.1
  | 1, _ => exact hv0.2.1
  | 2, _ => exact hv0.2.2.1
  | 3, _ => exact hv0.2.2.2

/-! ### compute_loop0_loop0 / compute_loop1 — inner-loop value tracking

These two loops are textually identical (Aeneas emits them separately).
Each iterates over 4-byte sub-chunks: `a_vec += from(sub); b_vec += a_vec`.
The pure model's `inner_step` is exactly this: `av' = av + sub`, `bv' = bv + av'`.

Postcondition tracks `(a_vec, b_vec)` after foldl `inner_step` over the
remaining chunks (viewed as `List Nat` via `(·.val)`). -/

/-- The byte-list for a U8 chunk (used in `inner_step`). -/
def chunk_nat (c : Slice Std.U8) : List Nat := c.val.map (·.val)

/-- View a U32X4 as `Fin 4 → Nat` via element value. -/
def U32X4.toFin4 (v : algo.U32X4) : Fin 4 → Nat := fun i => (v.val[i.val]!).val

/-- Value-tracking spec for `rem_assign`: result element at i equals `v[i] % m`. -/
theorem U32X4_rem_assign_val_spec (v : algo.U32X4) (m : Std.U32) (hm : 0 < m.val) :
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

/-- `List.toChunksExact 4` of a length-divisible-by-4 list equals (as a chunking)
    our structural `chunks4`, modulo a `List.map (·.val)`. -/
theorem toChunksExact_4_eq_chunks4 : ∀ (xs : List Std.U8), xs.length % 4 = 0 →
    (List.toChunksExact 4 (by decide) xs).1.map (List.map (·.val)) =
    chunks4 (xs.map (·.val))
  | [], _ => by simp [List.toChunksExact]
  | a :: b :: c :: d :: rest, hd => by
    have h_rest_div : rest.length % 4 = 0 := by simp at hd; omega
    have ih := toChunksExact_4_eq_chunks4 rest h_rest_div
    unfold List.toChunksExact
    have hlen : ¬ (a :: b :: c :: d :: rest).length < 4 := by simp
    simp only [hlen, ↓reduceDIte]
    show (List.take 4 (a :: b :: c :: d :: rest) ::
          (List.toChunksExact 4 _ (List.drop 4 (a :: b :: c :: d :: rest))).1).map
            (List.map (·.val))
        = chunks4 ((a :: b :: c :: d :: rest).map (·.val))
    have h_take : List.take 4 (a :: b :: c :: d :: rest) = [a, b, c, d] := by rfl
    have h_drop : List.drop 4 (a :: b :: c :: d :: rest) = rest := by rfl
    rw [h_take, h_drop]
    simp only [List.map_cons, chunks4_cons4, List.map_nil]
    rw [ih]
  | [a], h => by simp at h
  | [a, b], h => by simp at h
  | [a, b, c], h => by simp at h
termination_by xs => xs.length
decreasing_by simp_wf; omega

/-- Bridge lemma: `iter.chunks.map (·.val)` equals raw `toChunksExact`'s
    first component, when `iter` is from `chunks_exact`. -/
theorem chunks_exact_iter_val (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (iter : core.slice.iter.ChunksExact Std.U8)
    (heq : core.slice.Slice.chunks_exact s n = ok iter) :
    iter.chunks.map (·.val) = (List.toChunksExact n.val hn s.val).1 := by
  unfold core.slice.Slice.chunks_exact at heq
  simp [hn] at heq
  rw [← heq]
  -- Goal: (toChunksExact ...).1.attach.map (fun x => ⟨x.val, _⟩) |>.map (·.val) = (toChunksExact ...).1
  -- Compose: attach.map (fun x => (⟨x.val, _⟩ : Slice U8).val) = attach.map (fun x => x.val)
  -- = (toChunksExact ...).1.map id = (toChunksExact ...).1
  have h_attach : ∀ {α : Type} (l : List α), l.attach.map (fun x => x.val) = l := by
    intro α l
    set_option linter.unnecessarySimpa false in
    simpa using @List.attach_map_val α α l id
  simp [List.map_map, Function.comp_def, h_attach]

/-- The chunks produced by `chunks_exact s 4`, viewed as `List (List Nat)` via
    `chunk_nat`, equal `chunks4` applied to `s.val.map (·.val)` (when length divides 4). -/
theorem chunks_exact_chunks_nat (s : Slice Std.U8)
    (iter : core.slice.iter.ChunksExact Std.U8)
    (heq : core.slice.Slice.chunks_exact s 4#usize = ok iter)
    (h_div : s.val.length % 4 = 0) :
    iter.chunks.map chunk_nat = chunks4 (s.val.map (·.val)) := by
  have h_pos : (0 : Nat) < (4#usize).val := by decide
  have h_val := chunks_exact_iter_val s 4#usize h_pos iter heq
  have h_eq1 : iter.chunks.map chunk_nat
             = (iter.chunks.map (·.val)).map (List.map (·.val)) := by
    rw [List.map_map]; rfl
  rw [h_eq1, h_val]
  exact toChunksExact_4_eq_chunks4 s.val h_div

/-- Invariant for `toChunks.go`: the result, when flattened, gives back
    `acc.flatten ++ arr.toList ++ xs`. -/
theorem toChunks_go_flatten (n : Nat) (xs : List Nat) (arr : Array Nat) (acc : Array (List Nat)) :
    (List.toChunks.go n xs arr acc).flatten = acc.toList.flatten ++ arr.toList ++ xs := by
  induction xs generalizing arr acc with
  | nil =>
    simp [List.toChunks.go]
  | cons x xs ih =>
    unfold List.toChunks.go
    split
    · -- arr.size = n case
      rw [ih]
      simp [Array.toList_push]
    · -- arr.size ≠ n case
      rw [ih]
      simp [Array.toList_push]

/-- `toChunks n` flattens back to the original (when n > 0). -/
theorem toChunks_flatten_eq (n : Nat) (hn : 0 < n) (xs : List Nat) :
    (xs.toChunks n).flatten = xs := by
  match xs with
  | [] => simp [List.toChunks]
  | x :: xs' =>
    match n, hn with
    | 0, h => exact absurd h (by decide)
    | k + 1, _ =>
      simp [List.toChunks]
      have := toChunks_go_flatten (k+1) xs' #[x] #[]
      simpa using this

/-- Invariant: every chunk produced by `toChunks.go n xs arr acc` has length `n`,
    when (i) accumulator chunks already all have length `n`, (ii) `arr` is a partial
    chunk (size in `[1,n]`), and (iii) the total bytes remaining (`arr.size + xs.length`)
    is divisible by `n`. -/
theorem toChunks_go_chunks_len (n : Nat) (hn : 0 < n) :
    ∀ (xs : List Nat) (arr : Array Nat) (acc : Array (List Nat)),
      arr.size ≤ n → 0 < arr.size →
      (∀ c ∈ acc.toList, c.length = n) →
      (arr.size + xs.length) % n = 0 →
      ∀ c ∈ List.toChunks.go n xs arr acc, c.length = n := by
  intro xs
  induction xs with
  | nil =>
    intro arr acc h_le h_pos h_acc h_div c hc
    unfold List.toChunks.go at hc
    simp at hc
    have h_mod : arr.size % n = 0 := by simpa using h_div
    have h_size : arr.size = n := by
      rcases Nat.lt_or_ge arr.size n with h | h
      · rw [Nat.mod_eq_of_lt h] at h_mod; omega
      · exact Nat.le_antisymm h_le h
    rcases hc with hc | rfl
    · exact h_acc c (by simpa using hc)
    · rw [Array.length_toList, h_size]
  | cons x xs' ih =>
    intro arr acc h_le h_pos h_acc h_div
    unfold List.toChunks.go
    by_cases h_eq : arr.size = n
    · -- the `acc₁.size == n` branch: start fresh chunk
      rw [if_pos (by simp [h_eq])]
      apply ih
      · simp [Array.mkEmpty_eq]; omega
      · simp [Array.mkEmpty_eq]
      · intro c hc
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact h_acc c hc
        · rw [Array.length_toList]; exact h_eq
      · simp only [Array.size_push, Array.mkEmpty_eq, Array.size_empty, Nat.zero_add]
        have h_total : (arr.size + (x :: xs').length) % n = 0 := h_div
        rw [h_eq, List.length_cons] at h_total
        rw [Nat.add_mod_left] at h_total
        rw [Nat.add_comm]
        exact h_total
    · -- the `acc₁.size ≠ n` branch: extend current chunk
      rw [if_neg (by simp [h_eq])]
      apply ih
      · simp [Array.size_push]; omega
      · simp [Array.size_push]
      · exact h_acc
      · simp only [Array.size_push]
        have h_total : (arr.size + (x :: xs').length) % n = 0 := h_div
        rw [List.length_cons] at h_total
        have h_eq2 : arr.size + 1 + xs'.length = arr.size + (xs'.length + 1) := by ring
        rw [h_eq2]; exact h_total

/-- All chunks produced by `toChunks n xs` have length `n`, when `xs.length % n = 0`. -/
theorem toChunks_chunks_len (n : Nat) (hn : 0 < n) (xs : List Nat)
    (h_div : xs.length % n = 0) :
    ∀ c ∈ xs.toChunks n, c.length = n := by
  match xs with
  | [] => intro c hc; simp [List.toChunks] at hc
  | x :: xs' =>
    intro c hc
    match n, hn with
    | 0, h => exact absurd h (by decide)
    | k + 1, _ =>
      simp [List.toChunks] at hc
      apply toChunks_go_chunks_len (k+1) (by omega) xs' #[x] #[]
      · simp
      · simp
      · simp
      · simp only [Array.size_singleton]
        have h_total : (x :: xs').length % (k+1) = 0 := h_div
        rw [List.length_cons] at h_total
        rw [Nat.add_comm]; exact h_total
      · exact hc

/-- For `toChunks n` of a length-divisible-by-`n` list, the chunks count is `length/n`. -/
theorem toChunks_length_of_dvd (n : Nat) (hn : 0 < n) (xs : List Nat)
    (h_div : xs.length % n = 0) :
    (xs.toChunks n).length * n = xs.length := by
  have h_flat : (xs.toChunks n).flatten = xs := toChunks_flatten_eq n hn xs
  have h_len_eq : (xs.toChunks n).flatten.length = xs.length := by rw [h_flat]
  rw [← h_len_eq]
  set chunks := xs.toChunks n with chunks_eq
  have h_all : ∀ c ∈ chunks, c.length = n := by
    rw [chunks_eq]; exact toChunks_chunks_len n hn xs h_div
  -- For a list of lists where each has length n, flatten.length = list.length * n.
  clear_value chunks
  clear chunks_eq h_flat h_len_eq h_div hn
  induction chunks with
  | nil => simp
  | cons c rest ih =>
    have hc : c.length = n := h_all c List.mem_cons_self
    have hrest : ∀ c' ∈ rest, c'.length = n :=
      fun c' hc' => h_all c' (List.mem_cons_of_mem _ hc')
    simp only [List.flatten_cons, List.length_append, List.length_cons, hc]
    have := ih hrest
    linarith
/-- `toChunksExact n hn xs` flatten+remainder gives back xs (generic). -/
theorem toChunksExact_flatten_eq (n : Nat) (hn : 0 < n) (xs : List α) :
    (List.toChunksExact n hn xs).1.flatten ++ (List.toChunksExact n hn xs).2 = xs := by
  unfold List.toChunksExact
  by_cases h : xs.length < n
  · simp [h]
  · simp [h]
    have ih := toChunksExact_flatten_eq n hn (xs.drop n)
    have h_eq : List.take n xs ++
        ((List.toChunksExact n hn (List.drop n xs)).1.flatten ++
         (List.toChunksExact n hn (List.drop n xs)).2) = xs := by
      rw [ih, List.take_append_drop]
    exact h_eq
termination_by xs.length
decreasing_by simp [List.length_drop]; omega

/-- When `xs.length % n = 0`, `toChunksExact`'s remainder is empty. -/
theorem toChunksExact_rem_empty (n : Nat) (hn : 0 < n) (xs : List α)
    (h_div : xs.length % n = 0) :
    (List.toChunksExact n hn xs).2 = [] := by
  unfold List.toChunksExact
  by_cases h : xs.length < n
  · simp [h]
    have h_lt : xs.length < n := h
    have h_mod : xs.length % n = xs.length := Nat.mod_eq_of_lt h_lt
    have h_zero : xs.length = 0 := by omega
    exact List.length_eq_zero_iff.mp h_zero
  · simp [h]
    have h_le : n ≤ xs.length := Nat.not_lt.mp h
    have h_drop_div : (xs.drop n).length % n = 0 := by
      rw [List.length_drop]
      have h_eq : xs.length = (xs.length - n) + n := by omega
      rw [h_eq, Nat.add_mod_right] at h_div
      exact h_div
    exact toChunksExact_rem_empty n hn (xs.drop n) h_drop_div
termination_by xs.length
decreasing_by simp [List.length_drop]; omega

/-- All chunks have length n (generic, for length-divisible-by-n input). -/
theorem toChunksExact_chunks_len_full (n : Nat) (hn : 0 < n) (xs : List α)
    (h_div : xs.length % n = 0) :
    ∀ c ∈ (List.toChunksExact n hn xs).1, c.length = n := by
  unfold List.toChunksExact
  by_cases h : xs.length < n
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have h_le : n ≤ xs.length := Nat.not_lt.mp h
    have h_take : (List.take n xs).length = n := by
      rw [List.length_take]; omega
    have h_drop_div : (xs.drop n).length % n = 0 := by
      rw [List.length_drop]
      have h_eq : xs.length = (xs.length - n) + n := by omega
      rw [h_eq, Nat.add_mod_right] at h_div
      exact h_div
    intro c hc
    simp at hc
    rcases hc with rfl | hc
    · exact h_take
    · exact toChunksExact_chunks_len_full n hn (xs.drop n) h_drop_div c hc
termination_by xs.length
decreasing_by simp [List.length_drop]; omega

/-- Chunks-uniqueness: two `List (List α)` with all-length-n chunks and same
    flatten are equal (when n > 0). -/
theorem chunks_uniq_by_flatten {α : Type} (n : Nat) (hn : 0 < n) :
    ∀ (xs ys : List (List α)),
      (∀ c ∈ xs, c.length = n) →
      (∀ c ∈ ys, c.length = n) →
      xs.flatten = ys.flatten →
      xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hys, h_flat => by
    have hy : y.length = n := hys y List.mem_cons_self
    simp [List.flatten_cons] at h_flat
    have h_y_emp : y = [] := h_flat.1
    rw [h_y_emp] at hy
    simp at hy
    omega
  | x :: xs, [], hxs, _, h_flat => by
    have hx : x.length = n := hxs x List.mem_cons_self
    simp [List.flatten_cons] at h_flat
    have h_x_emp : x = [] := h_flat.1
    rw [h_x_emp] at hx
    simp at hx
    omega
  | x :: xs, y :: ys, hxs, hys, h_flat => by
    have hx : x.length = n := hxs x List.mem_cons_self
    have hy : y.length = n := hys y List.mem_cons_self
    have h_xs_rest : ∀ c ∈ xs, c.length = n :=
      fun c hc => hxs c (List.mem_cons_of_mem _ hc)
    have h_ys_rest : ∀ c ∈ ys, c.length = n :=
      fun c hc => hys c (List.mem_cons_of_mem _ hc)
    rw [List.flatten_cons, List.flatten_cons] at h_flat
    have hxy_len : x.length = y.length := by rw [hx, hy]
    have h_x_eq_y : x = y := List.append_inj_left h_flat hxy_len
    have h_xs_flat : xs.flatten = ys.flatten :=
      List.append_inj_right h_flat hxy_len
    have ih := chunks_uniq_by_flatten n hn xs ys h_xs_rest h_ys_rest h_xs_flat
    rw [h_x_eq_y, ih]

/-- `toChunksExact n hn xs` equals `xs.toChunks n` (modulo `List.map (·.val)`) when
    `xs.length % n = 0`. Sorry'd portion: bridge to `toChunks_chunks_len` and
    `toChunks_flatten_eq` which are defined later. -/
theorem toChunksExact_eq_toChunks (n : Nat) (hn : 0 < n) (xs : List Std.U8)
    (h_div : xs.length % n = 0) :
    (List.toChunksExact n hn xs).1.map (List.map (·.val)) =
    (xs.map (·.val)).toChunks n := by
  -- The math: both have all length-n chunks and flatten to xs.map (·.val).
  -- Apply chunks_uniq_by_flatten.
  apply chunks_uniq_by_flatten n hn
  · -- (toChunksExact n hn xs).1.map (List.map (·.val)) has all length-n chunks
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨c', hc', hc_eq⟩ := hc
    rw [← hc_eq, List.length_map]
    exact toChunksExact_chunks_len_full n hn xs h_div c' hc'
  · -- (xs.map (·.val)).toChunks n has all length-n chunks
    have h_map_div : (xs.map (·.val)).length % n = 0 := by
      rw [List.length_map]; exact h_div
    exact toChunks_chunks_len n hn (xs.map (·.val)) h_map_div
  · -- Flatten: both equal xs.map (·.val)
    have h1 : (List.toChunksExact n hn xs).1.flatten = xs := by
      have := toChunksExact_flatten_eq n hn xs
      rw [toChunksExact_rem_empty n hn xs h_div] at this
      simpa using this
    have h_lhs : ((List.toChunksExact n hn xs).1.map (List.map (·.val))).flatten
                 = xs.map (·.val) := by
      rw [← List.map_flatten]
      rw [h1]
    rw [h_lhs]
    exact (toChunks_flatten_eq n hn (xs.map (·.val))).symm

/-- The chunks produced by `chunks_exact s CHUNK_SIZE` viewed via `chunk_nat`
    equal `(s.val.map ·.val).toChunks CHUNK_SIZE` (when length divides). -/
theorem chunks_exact_chunks_toChunks (s : Slice Std.U8)
    (iter : core.slice.iter.ChunksExact Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (heq : core.slice.Slice.chunks_exact s n = ok iter)
    (h_div : s.val.length % n.val = 0) :
    iter.chunks.map chunk_nat = (s.val.map (·.val)).toChunks n.val := by
  have h_val := chunks_exact_iter_val s n hn iter heq
  have h_eq1 : iter.chunks.map chunk_nat
             = (iter.chunks.map (·.val)).map (List.map (·.val)) := by
    rw [List.map_map]; rfl
  rw [h_eq1, h_val]
  exact toChunksExact_eq_toChunks n.val hn s.val h_div

/-- WP-form spec for `chunks_exact s 4` with value tracking: when `s.val.length`
    divides 4, the resulting iter's chunks (viewed as `List (List Nat)`) equal
    `chunks4` of `s.val.map (·.val)`. Suitable for use with `step with`. -/
theorem chunks_exact_chunks_nat_spec (s : Slice Std.U8) (h_div : s.val.length % 4 = 0) :
    core.slice.Slice.chunks_exact s 4#usize ⦃ iter =>
      iter.chunks.map chunk_nat = chunks4 (s.val.map (·.val)) ∧
      iter.chunks.length = s.val.length / 4 ∧
      iter.remainder.val.length = 0 ∧
      ∀ c ∈ iter.chunks, c.val.length = 4 ⦄ := by
  have h_pos : (0 : Nat) < (4#usize).val := by decide
  have h_call := chunks_exact_spec (T := Std.U8) s 4#usize h_pos
  have ⟨iter, h_eq, h_post⟩ := Aeneas.Std.WP.spec_imp_exists h_call
  apply Aeneas.Std.WP.exists_imp_spec
  refine ⟨iter, h_eq, ?_, ?_, ?_, ?_⟩
  · exact chunks_exact_chunks_nat s iter h_eq h_div
  · -- iter.chunks.length = s.val.length / 4. From h_post.2.2.1
    exact h_post.2.2.1
  · -- iter.remainder.val.length = 0. From h_post.2.2.2.1 + h_div
    have h_rem := h_post.2.2.2.1
    have : (4#usize).val = 4 := by decide
    rw [h_rem, this, h_div]
  · -- ∀ c ∈ iter.chunks, c.val.length = 4. From h_post.2.2.2.2
    exact h_post.2.2.2.2

/-- WP-form spec for `chunks_exact s CHUNK_SIZE` with value tracking: when
    `s.val.length` divides CHUNK_SIZE, the resulting iter's chunks (viewed as
    `List (List Nat)`) equal `(s.val.map ·.val).toChunks CHUNK_SIZE`. -/
theorem chunks_exact_chunks_toChunks_spec (s : Slice Std.U8) (n : Std.Usize)
    (hn : 0 < n.val) (h_div : s.val.length % n.val = 0) :
    core.slice.Slice.chunks_exact s n ⦃ iter =>
      iter.chunks.map chunk_nat = (s.val.map (·.val)).toChunks n.val ∧
      iter.chunks.length = s.val.length / n.val ∧
      iter.remainder.val.length = 0 ∧
      ∀ c ∈ iter.chunks, c.val.length = n.val ⦄ := by
  have h_call := chunks_exact_spec (T := Std.U8) s n hn
  have ⟨iter, h_eq, h_post⟩ := Aeneas.Std.WP.spec_imp_exists h_call
  apply Aeneas.Std.WP.exists_imp_spec
  refine ⟨iter, h_eq, ?_, ?_, ?_, ?_⟩
  · exact chunks_exact_chunks_toChunks s iter n hn h_eq h_div
  · exact h_post.2.2.1
  · have := h_post.2.2.2.1
    rw [this]; omega
  · exact h_post.2.2.2.2

/-- For a length-4 chunk, `inner_step` reads exactly `(sub[0], sub[1], sub[2], sub[3])`. -/
private theorem inner_step_unfold_len4 (av bv : Fin 4 → Nat) (sub : List Nat)
    (hlen : sub.length = 4) (i : Fin 4) :
    (inner_step (av, bv) sub).1 i = av i + sub[i.val]! ∧
    (inner_step (av, bv) sub).2 i = bv i + av i + sub[i.val]! := by
  unfold inner_step
  simp only
  have hi : i.val < sub.length := by rw [hlen]; exact i.isLt
  have : sub[i.val]? = some sub[i.val]! := by
    rw [List.getElem?_eq_getElem hi, getElem!_pos sub i.val hi]
  rw [this]
  simp
  ring

/-- Auxiliary for compute_loop0_loop0_correct: induction on `n`. Postcondition
    is exact `inner_step` foldl over remaining chunks. -/
private theorem compute_loop0_loop0_correct_aux (n : Nat)
    (iter : core.slice.iter.ChunksExact Std.U8) (a_vec b_vec : algo.U32X4)
    (hrem : iter.chunks.length ≤ n)
    (hcl : ∀ c ∈ iter.chunks, c.val.length = 4)
    (havec : ∀ i, i < 4 → (a_vec.val[i]!).val + n * 255 ≤ Std.U32.max)
    (hbvec : ∀ i, i < 4 →
      (b_vec.val[i]!).val + n * (a_vec.val[i]!).val + 255 * n * (n + 1) / 2 ≤ Std.U32.max) :
    compute_loop0_loop0 iter a_vec b_vec ⦃ p =>
      let av_final := ((iter.chunks.map chunk_nat).foldl inner_step
                        (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec)).1
      let bv_final := ((iter.chunks.map chunk_nat).foldl inner_step
                        (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec)).2
      U32X4.toFin4 p.1 = av_final ∧ U32X4.toFin4 p.2 = bv_final ⦄ := by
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
      have ih_app : compute_loop0_loop0 { chunks := chunks, remainder := iter.remainder }
                       a_vec1 b_vec1 ⦃ p =>
          let av_final := ((chunks.map chunk_nat).foldl inner_step
                            (U32X4.toFin4 a_vec1, U32X4.toFin4 b_vec1)).1
          let bv_final := ((chunks.map chunk_nat).foldl inner_step
                            (U32X4.toFin4 a_vec1, U32X4.toFin4 b_vec1)).2
          U32X4.toFin4 p.1 = av_final ∧ U32X4.toFin4 p.2 = bv_final ⦄ := by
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
      have ⟨p, hp, hpp⟩ := Aeneas.Std.WP.spec_imp_exists ih_app
      apply Aeneas.Std.WP.exists_imp_spec
      refine ⟨p, hp, ?_⟩
      -- Bridge: a_vec1, b_vec1 in U32 ↔ inner_step (toFin4 a_vec, toFin4 b_vec) (chunk_nat chunk)
      have h_bridge :
          (U32X4.toFin4 a_vec1, U32X4.toFin4 b_vec1) =
            inner_step (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec) (chunk_nat chunk) := by
        have hchunk_map_len : (chunk.val.map (·.val)).length = 4 := by
          rw [List.length_map]; exact hchunk_len
        have hget : ∀ (i : Fin 4),
            (chunk.val.map (·.val))[i.val]? = some (chunk.val[i.val]!).val := by
          intro i
          have hi_lt_chunk : i.val < chunk.val.length := by
            rw [hchunk_len]; exact i.isLt
          have hi_lt_map : i.val < (chunk.val.map (·.val)).length := by
            rw [hchunk_map_len]; exact i.isLt
          rw [List.getElem?_eq_getElem hi_lt_map, List.getElem_map,
              getElem!_pos chunk.val i.val hi_lt_chunk]
        -- a_vec1[i].val = a_vec[i].val + chunk[i].val (combining a_vec1_postN + val_postN)
        have ha_bridge : ∀ (i : Fin 4),
            (a_vec1.val[i.val]!).val = (a_vec.val[i.val]!).val + (chunk.val[i.val]!).val := by
          intro i
          fin_cases i
          · show (a_vec1.val[0]!).val = _; rw [a_vec1_post1, val_post1]
          · show (a_vec1.val[1]!).val = _; rw [a_vec1_post2, val_post2]
          · show (a_vec1.val[2]!).val = _; rw [a_vec1_post3, val_post3]
          · show (a_vec1.val[3]!).val = _; rw [a_vec1_post4, val_post4]
        have hb_bridge : ∀ (i : Fin 4),
            (b_vec1.val[i.val]!).val =
              (b_vec.val[i.val]!).val + ((a_vec.val[i.val]!).val + (chunk.val[i.val]!).val) := by
          intro i
          fin_cases i
          · show (b_vec1.val[0]!).val = _
            rw [b_vec1_post1, a_vec1_post1, val_post1]
          · show (b_vec1.val[1]!).val = _
            rw [b_vec1_post2, a_vec1_post2, val_post2]
          · show (b_vec1.val[2]!).val = _
            rw [b_vec1_post3, a_vec1_post3, val_post3]
          · show (b_vec1.val[3]!).val = _
            rw [b_vec1_post4, a_vec1_post4, val_post4]
        simp only [inner_step, chunk_nat, U32X4.toFin4]
        ext i
        · -- a_vec1 component
          simp only [hget i, Option.getD_some]
          exact ha_bridge i
        · -- b_vec1 component
          simp only [hget i, Option.getD_some]
          exact hb_bridge i
      rw [← h_bridge]
      exact hpp

theorem compute_loop0_loop0_correct (iter : core.slice.iter.ChunksExact Std.U8)
    (a_vec b_vec : algo.U32X4)
    (hlen : iter.chunks.length ≤ 5552)
    (hcl : ∀ c ∈ iter.chunks, c.val.length = 4)
    (havec : U32X4.allLt a_vec MOD)
    (hbvec : U32X4.allLt b_vec MOD) :
    compute_loop0_loop0 iter a_vec b_vec ⦃ p =>
      let av_final := ((iter.chunks.map chunk_nat).foldl inner_step
                        (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec)).1
      let bv_final := ((iter.chunks.map chunk_nat).foldl inner_step
                        (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec)).2
      U32X4.toFin4 p.1 = av_final ∧ U32X4.toFin4 p.2 = bv_final ⦄ := by
  apply compute_loop0_loop0_correct_aux 5552 iter a_vec b_vec hlen hcl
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

/-- compute_loop1: textually identical to compute_loop0_loop0, processed
    over rem_chunk's 4-byte sub-chunks (≤ 5551 iterations after the outer loop). -/
private theorem compute_loop1_correct_aux (n : Nat)
    (iter : core.slice.iter.ChunksExact Std.U8) (a_vec b_vec : algo.U32X4)
    (hrem : iter.chunks.length ≤ n)
    (hcl : ∀ c ∈ iter.chunks, c.val.length = 4)
    (havec : ∀ i, i < 4 → (a_vec.val[i]!).val + n * 255 ≤ Std.U32.max)
    (hbvec : ∀ i, i < 4 →
      (b_vec.val[i]!).val + n * (a_vec.val[i]!).val + 255 * n * (n + 1) / 2 ≤ Std.U32.max) :
    compute_loop1 iter a_vec b_vec ⦃ p =>
      let av_final := ((iter.chunks.map chunk_nat).foldl inner_step
                        (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec)).1
      let bv_final := ((iter.chunks.map chunk_nat).foldl inner_step
                        (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec)).2
      U32X4.toFin4 p.1 = av_final ∧ U32X4.toFin4 p.2 = bv_final ⦄ := by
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
      have ih_app : compute_loop1 { chunks := chunks, remainder := iter.remainder }
                       a_vec1 b_vec1 ⦃ p =>
          let av_final := ((chunks.map chunk_nat).foldl inner_step
                            (U32X4.toFin4 a_vec1, U32X4.toFin4 b_vec1)).1
          let bv_final := ((chunks.map chunk_nat).foldl inner_step
                            (U32X4.toFin4 a_vec1, U32X4.toFin4 b_vec1)).2
          U32X4.toFin4 p.1 = av_final ∧ U32X4.toFin4 p.2 = bv_final ⦄ := by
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
      have ⟨p, hp, hpp⟩ := Aeneas.Std.WP.spec_imp_exists ih_app
      apply Aeneas.Std.WP.exists_imp_spec
      refine ⟨p, hp, ?_⟩
      have h_bridge :
          (U32X4.toFin4 a_vec1, U32X4.toFin4 b_vec1) =
            inner_step (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec) (chunk_nat chunk) := by
        have hchunk_map_len : (chunk.val.map (·.val)).length = 4 := by
          rw [List.length_map]; exact hchunk_len
        have hget : ∀ (i : Fin 4),
            (chunk.val.map (·.val))[i.val]? = some (chunk.val[i.val]!).val := by
          intro i
          have hi_lt_chunk : i.val < chunk.val.length := by
            rw [hchunk_len]; exact i.isLt
          have hi_lt_map : i.val < (chunk.val.map (·.val)).length := by
            rw [hchunk_map_len]; exact i.isLt
          rw [List.getElem?_eq_getElem hi_lt_map, List.getElem_map,
              getElem!_pos chunk.val i.val hi_lt_chunk]
        have ha_bridge : ∀ (i : Fin 4),
            (a_vec1.val[i.val]!).val = (a_vec.val[i.val]!).val + (chunk.val[i.val]!).val := by
          intro i
          fin_cases i
          · show (a_vec1.val[0]!).val = _; rw [a_vec1_post1, val_post1]
          · show (a_vec1.val[1]!).val = _; rw [a_vec1_post2, val_post2]
          · show (a_vec1.val[2]!).val = _; rw [a_vec1_post3, val_post3]
          · show (a_vec1.val[3]!).val = _; rw [a_vec1_post4, val_post4]
        have hb_bridge : ∀ (i : Fin 4),
            (b_vec1.val[i.val]!).val =
              (b_vec.val[i.val]!).val + ((a_vec.val[i.val]!).val + (chunk.val[i.val]!).val) := by
          intro i
          fin_cases i
          · show (b_vec1.val[0]!).val = _
            rw [b_vec1_post1, a_vec1_post1, val_post1]
          · show (b_vec1.val[1]!).val = _
            rw [b_vec1_post2, a_vec1_post2, val_post2]
          · show (b_vec1.val[2]!).val = _
            rw [b_vec1_post3, a_vec1_post3, val_post3]
          · show (b_vec1.val[3]!).val = _
            rw [b_vec1_post4, a_vec1_post4, val_post4]
        simp only [inner_step, chunk_nat, U32X4.toFin4]
        ext i
        · simp only [hget i, Option.getD_some]; exact ha_bridge i
        · simp only [hget i, Option.getD_some]; exact hb_bridge i
      rw [← h_bridge]
      exact hpp

theorem compute_loop1_correct (iter : core.slice.iter.ChunksExact Std.U8)
    (a_vec b_vec : algo.U32X4)
    (hlen : iter.chunks.length ≤ 5551)
    (hcl : ∀ c ∈ iter.chunks, c.val.length = 4)
    (havec : U32X4.allLt a_vec MOD)
    (hbvec : U32X4.allLt b_vec MOD) :
    compute_loop1 iter a_vec b_vec ⦃ p =>
      let av_final := ((iter.chunks.map chunk_nat).foldl inner_step
                        (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec)).1
      let bv_final := ((iter.chunks.map chunk_nat).foldl inner_step
                        (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec)).2
      U32X4.toFin4 p.1 = av_final ∧ U32X4.toFin4 p.2 = bv_final ⦄ := by
  apply compute_loop1_correct_aux 5551 iter a_vec b_vec hlen hcl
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

/-! ### compute_loop0 — outer loop value tracking

Each outer iteration processes one CHUNK_SIZE-byte chunk via the inner loop,
adds `CHUNK_SIZE * a` to `b`, then mods all three (a_vec, b_vec, b) by MOD.
This matches `outer_step` from compute_pure.

**Status**: Statement is correct; full proof in progress (the `_aux` below
has sorries for the trickiest bridge — Aeneas's chunks_exact's `attach`
plumbing connecting `iter2.chunks.map (·.val)` to `(toChunksExact ...).1`. -/

/-- Convenience: `vec_mod ∘ toFin4 = toFin4` of the `rem_assign` result. -/
private theorem vec_mod_toFin4_of_rem (v v' : algo.U32X4)
    (h0 : (v'.val[0]!).val = (v.val[0]!).val % MOD)
    (h1 : (v'.val[1]!).val = (v.val[1]!).val % MOD)
    (h2 : (v'.val[2]!).val = (v.val[2]!).val % MOD)
    (h3 : (v'.val[3]!).val = (v.val[3]!).val % MOD) :
    U32X4.toFin4 v' = vec_mod (U32X4.toFin4 v) := by
  unfold U32X4.toFin4 vec_mod
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem compute_loop0_correct_aux (n : Nat) (i : Std.Usize)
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
      p.1.val ≤ 65535 ∧ U32X4.allLt p.2.1 MOD ∧ U32X4.allLt p.2.2 MOD ∧
      let result := (iter.chunks.map chunk_nat).foldl (outer_step a.val)
                      (b.val, U32X4.toFin4 a_vec, U32X4.toFin4 b_vec)
      p.1.val = result.1 ∧ U32X4.toFin4 p.2.1 = result.2.1 ∧
      U32X4.toFin4 p.2.2 = result.2.2 ⦄ := by
  induction n generalizing iter b a_vec b_vec with
  | zero =>
    have hempty : iter.chunks = [] := List.length_eq_zero_iff.mp (by omega)
    unfold algo.Adler32.compute_loop0
    simp only [core.slice.iter.IteratorChunksExact.next, hempty]
    refine ⟨hb, havec, hbvec, ?_, ?_, ?_⟩ <;> simp
  | succ k ih =>
    unfold algo.Adler32.compute_loop0
    simp only [core.slice.iter.IteratorChunksExact.next]
    by_cases hempty : iter.chunks = []
    · rw [hempty]
      simp only [List.map_nil, List.foldl_nil]
      refine ⟨hb, havec, hbvec, ?_, ?_, ?_⟩ <;> simp
    · obtain ⟨chunk, chunks, hchunks⟩ : ∃ chunk chunks, iter.chunks = chunk :: chunks := by
        cases h_eq : iter.chunks
        · exact absurd h_eq hempty
        · exact ⟨_, _, rfl⟩
      have hchunk_len : chunk.val.length = CHUNK_SIZE :=
        hcl_outer chunk (by rw [hchunks]; exact List.mem_cons_self)
      have hchunks_len : ∀ c ∈ chunks, c.val.length = CHUNK_SIZE := by
        intro c hc; exact hcl_outer c (by rw [hchunks]; exact List.mem_cons_of_mem _ hc)
      rw [hchunks]; simp
      have hCS_lt : (CHUNK_SIZE : Nat) < 2 ^ UScalarTy.U32.numBits := by decide
      have hcast : (UScalar.cast UScalarTy.U32 i).val = CHUNK_SIZE := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
        · exact hi
        · rw [hi]; exact hCS_lt
      have hmax := Std.U32.max_eq
      have hMOD_eq : algo.Adler32.compute.MOD.val = MOD := by simp [algo.Adler32.compute.MOD, MOD]
      have hMOD_pos : 0 < algo.Adler32.compute.MOD.val := by rw [hMOD_eq]; decide
      have hchunk_div : chunk.val.length % 4 = 0 := by rw [hchunk_len]; decide
      step with chunks_exact_chunks_nat_spec  -- chunks_exact chunk 4 + value tracking
      step with compute_loop0_loop0_correct  -- inner loop with value tracking
      step              -- cast i to U32
      step              -- i1 * a
      step              -- b + i2
      step with U32X4_rem_assign_val_spec  -- a_vec2
      step with U32X4_rem_assign_val_spec  -- b_vec2
      step              -- b1 % MOD
      -- The key alignment: outer_step a (b, av, bv) (chunk_nat chunk) = (b2.val, toFin4 a_vec2, toFin4 b_vec2)
      have h_av2 : U32X4.toFin4 a_vec2 = vec_mod (U32X4.toFin4 a_vec1) := by
        apply vec_mod_toFin4_of_rem
        · rw [a_vec2_post1, hMOD_eq]
        · rw [a_vec2_post2, hMOD_eq]
        · rw [a_vec2_post3, hMOD_eq]
        · rw [a_vec2_post4, hMOD_eq]
      have h_bv2 : U32X4.toFin4 b_vec2 = vec_mod (U32X4.toFin4 b_vec1) := by
        apply vec_mod_toFin4_of_rem
        · rw [b_vec2_post1, hMOD_eq]
        · rw [b_vec2_post2, hMOD_eq]
        · rw [b_vec2_post3, hMOD_eq]
        · rw [b_vec2_post4, hMOD_eq]
      -- The outer_step bridge
      have h_outer :
          outer_step a.val (b.val, U32X4.toFin4 a_vec, U32X4.toFin4 b_vec) (chunk_nat chunk) =
          (b2.val, U32X4.toFin4 a_vec2, U32X4.toFin4 b_vec2) := by
        unfold outer_step
        dsimp only
        -- chunks4 (chunk_nat chunk) = iter2.chunks.map chunk_nat
        rw [show chunks4 (chunk_nat chunk) = iter2.chunks.map chunk_nat from iter2_post1.symm]
        -- The foldl matches a_vec1_post1/a_vec1_post2
        have h_foldl :
            (List.map chunk_nat iter2.chunks).foldl inner_step
                (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec)
              = (U32X4.toFin4 a_vec1, U32X4.toFin4 b_vec1) := by
          have h1 := a_vec1_post1
          have h2 := a_vec1_post2
          rw [Prod.mk.injEq]
          exact ⟨h1.symm, h2.symm⟩
        rw [h_foldl]
        dsimp only
        rw [h_av2, h_bv2]
        -- b' = (b.val + CHUNK_SIZE * a.val) % MOD = b2.val
        congr 1
        rw [b2_post, b1_post, i2_post, i1_post, hcast, hMOD_eq]
      -- Bounds for ih
      have h_b2_bnd : b2.val ≤ 65535 := by
        rw [b2_post]
        have := Nat.mod_lt b1.val hMOD_pos
        have hmod : algo.Adler32.compute.MOD.val < 65536 := by simp [algo.Adler32.compute.MOD]
        omega
      have h_avec2_lt : U32X4.allLt a_vec2 MOD := by
        rw [← hMOD_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [a_vec2_post1]; exact Nat.mod_lt _ hMOD_pos
        · rw [a_vec2_post2]; exact Nat.mod_lt _ hMOD_pos
        · rw [a_vec2_post3]; exact Nat.mod_lt _ hMOD_pos
        · rw [a_vec2_post4]; exact Nat.mod_lt _ hMOD_pos
      have h_bvec2_lt : U32X4.allLt b_vec2 MOD := by
        rw [← hMOD_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [b_vec2_post1]; exact Nat.mod_lt _ hMOD_pos
        · rw [b_vec2_post2]; exact Nat.mod_lt _ hMOD_pos
        · rw [b_vec2_post3]; exact Nat.mod_lt _ hMOD_pos
        · rw [b_vec2_post4]; exact Nat.mod_lt _ hMOD_pos
      have h_chunks_len_le : chunks.length ≤ k := by
        have : (chunk :: chunks).length ≤ k + 1 := hchunks.symm ▸ hrem
        simp at this; omega
      -- Apply ih
      have ih_app := ih { chunks := chunks, remainder := iter.remainder } b2 a_vec2 b_vec2
                       h_chunks_len_le hchunks_len h_b2_bnd h_avec2_lt h_bvec2_lt
      apply Aeneas.Std.WP.exists_imp_spec
      have ⟨p, hp, hpp⟩ := Aeneas.Std.WP.spec_imp_exists ih_app
      refine ⟨p, hp, ?_⟩
      -- The postcondition uses an unfolded U32X4.allLt form
      have hlen21 : p.2.1.val.length = 4 := p.2.1.property
      have hlen22 : p.2.2.val.length = 4 := p.2.2.property
      have e0 : p.2.1.val[0]! = p.2.1.val[0] := getElem!_pos _ _ (by omega)
      have e1 : p.2.1.val[1]! = p.2.1.val[1] := getElem!_pos _ _ (by omega)
      have e2 : p.2.1.val[2]! = p.2.1.val[2] := getElem!_pos _ _ (by omega)
      have e3 : p.2.1.val[3]! = p.2.1.val[3] := getElem!_pos _ _ (by omega)
      have e0' : p.2.2.val[0]! = p.2.2.val[0] := getElem!_pos _ _ (by omega)
      have e1' : p.2.2.val[1]! = p.2.2.val[1] := getElem!_pos _ _ (by omega)
      have e2' : p.2.2.val[2]! = p.2.2.val[2] := getElem!_pos _ _ (by omega)
      have e3' : p.2.2.val[3]! = p.2.2.val[3] := getElem!_pos _ _ (by omega)
      obtain ⟨h_bnd, ⟨h21, h22, h23, h24⟩, ⟨h31, h32, h33, h34⟩, hval_b, hval_av, hval_bv⟩ := hpp
      rw [e0] at h21; rw [e1] at h22; rw [e2] at h23; rw [e3] at h24
      rw [e0'] at h31; rw [e1'] at h32; rw [e2'] at h33; rw [e3'] at h34
      refine ⟨h_bnd, h21, h22, h23, h24, h31, h32, h33, h34, ?_, ?_, ?_⟩
      · rw [hval_b, ← h_outer]
      · rw [hval_av, ← h_outer]
      · rw [hval_bv, ← h_outer]

theorem compute_loop0_correct (i : Std.Usize) (iter : core.slice.iter.ChunksExact Std.U8)
    (a b : Std.U32) (a_vec b_vec : algo.U32X4)
    (hi : i.val = CHUNK_SIZE)
    (ha : a.val ≤ 65535)
    (hb : b.val ≤ 65535)
    (hcl_outer : ∀ c ∈ iter.chunks, c.val.length = CHUNK_SIZE)
    (havec : U32X4.allLt a_vec MOD)
    (hbvec : U32X4.allLt b_vec MOD) :
    compute_loop0 i iter a b a_vec b_vec ⦃ p =>
      p.1.val ≤ 65535 ∧ U32X4.allLt p.2.1 MOD ∧ U32X4.allLt p.2.2 MOD ∧
      let result := (iter.chunks.map chunk_nat).foldl (outer_step a.val)
                      (b.val, U32X4.toFin4 a_vec, U32X4.toFin4 b_vec)
      p.1.val = result.1 ∧ U32X4.toFin4 p.2.1 = result.2.1 ∧
      U32X4.toFin4 p.2.2 = result.2.2 ⦄ :=
  compute_loop0_correct_aux iter.chunks.length i iter a b a_vec b_vec
    (le_refl _) hcl_outer hi ha hb havec hbvec

/-! ### Theorem 1 — main assembly

The full proof of `compute_refines_compute_pure` would parallel
`compute_no_panic` in PanicFreedom.lean, swapping each `compute_loopN_safe`
for the value-tracking `compute_loopN_correct`. The structure:

  Phase 1: prep arithmetic (i2, i3, splits, i6, i7, chunk_end, chunks_exact)
  Phase 2: step with compute_loop0_correct → tracks outer-loop result
  Phase 3: chunks_exact for remainder_chunk
  Phase 4: step with compute_loop1_correct → tracks rem_chunk inner-loop
  Phase 5: b2 = b1 + i10, rem_assigns, mul_assign, combine + slice_iter
  Phase 6: step with compute_loop2_correct → a' = a + sum a_vec
  Phase 7: slice.iter on a4, step with compute_loop3_correct
  Phase 8: slice.iter on remainder, step with compute_loop4_correct
  Phase 9: a6 % MOD, b5 % MOD, cast to U16, return ok

Each step's postcondition lines up with one piece of `compute_pure`:
- compute_loop0_correct's result matches compute_pure's outer-loop foldl
- compute_loop1_correct's result matches the inner_step foldl in compute_pure_tail
- compute_loop2/3_correct match the a += sum av, b += sum (adjusted bv) lines
- compute_loop4_correct matches the trailing-byte foldl in compute_pure_tail

After phase 9, the existential witnesses ha, hb come from a.val % MOD < MOD < 2^16
and similarly for b.

All `compute_loopN_correct` theorems are now fully proved sorry-free.
The remaining work is purely the assembly. -/

/-- `compute_pure` always returns values `< MOD < 2^16`. -/
theorem compute_pure_lt_mod (self : Adler32) (bytes : List Std.U8) :
    (compute_pure self bytes).1 < MOD ∧ (compute_pure self bytes).2 < MOD := by
  unfold compute_pure compute_pure_tail
  simp only
  refine ⟨?_, ?_⟩
  · exact Nat.mod_lt _ (by decide : 0 < MOD)
  · exact Nat.mod_lt _ (by decide : 0 < MOD)

/-- Sum-of-mapped bound: for a U32X4 with each element < n, the sum of
    `v.val.map (·.val)` is bounded by `4 * n - 1` (i.e., `< 4 * n` when n > 0).
    Decomposes the U32X4's length-4 value list. -/
private theorem U32X4_sum_lt (v : algo.U32X4) (n : Nat)
    (h0 : (v.val[0]!).val < n) (h1 : (v.val[1]!).val < n)
    (h2 : (v.val[2]!).val < n) (h3 : (v.val[3]!).val < n) :
    (v.val.map (·.val)).sum < 4 * n := by
  have hlen : v.val.length = 4 := v.property
  match h : v.val, hlen with
  | [a, b, c, d], _ =>
    rw [h] at h0 h1 h2 h3
    simp at h0 h1 h2 h3
    simp [List.sum]
    omega

/-- Sum of a length-4 Nat list, all of whose elements are bounded. -/
private theorem list_sum_lt_of_lt_4 (xs : List Nat) (hlen : xs.length = 4) (n : Nat)
    (h0 : xs[0]! < n) (h1 : xs[1]! < n) (h2 : xs[2]! < n) (h3 : xs[3]! < n) :
    xs.sum < 4 * n := by
  match xs, hlen with
  | [a, b, c, d], _ =>
    simp at h0 h1 h2 h3
    simp [List.sum]
    omega

set_option maxHeartbeats 4000000 in
/-- WP-form value-tracking spec for compute. Main work for Theorem 1. -/
theorem compute_val_correct (self : Adler32) (bytes : Slice Std.U8) :
    algo.Adler32.compute self bytes ⦃ r =>
      r.a.val = (compute_pure self bytes.val).1 ∧
      r.b.val = (compute_pure self bytes.val).2 ⦄ := by
  unfold algo.Adler32.compute
  simp [lift, algo.Adler32.compute.MOD, algo.Adler32.compute.CHUNK_SIZE]
  -- Phase 1: prep arithmetic (i2, i3, splits, i6, i7, chunk_end, chunks_exact)
  repeat (first | step | simp_all | scalar_tac +nonLin)
  -- Phase 2: compute_loop0 with value tracking
  step with compute_loop0_correct
  case havec => exact U32X4.allLt_repeat_zero _ (by decide)
  case hbvec => exact U32X4.allLt_repeat_zero _ (by decide)
  -- Phase 3: chunks_exact for remainder_chunk + Phase 4: compute_loop1
  repeat (first | step | simp_all | scalar_tac +nonLin)
  -- Pre-establish remainder_chunk bound (needed for compute_loop1 + mul overflow)
  have h_rc_lt : remainder_chunk.val.length < 22208 := by simp_all; scalar_tac
  have h_cast_rc : (UScalar.cast UScalarTy.U32 remainder_chunk.len).val < 22208 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    · exact h_rc_lt
    · simp [UScalarTy.numBits]; omega
  step with compute_loop1_correct
  case hlen => simp_all; scalar_tac +nonLin
  case havec =>
    have hlen_av : a_vec.val.length = 4 := a_vec.property
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [getElem!_pos a_vec.val 0 (by omega)]; exact b1_post2
    · rw [getElem!_pos a_vec.val 1 (by omega)]; exact b1_post3
    · rw [getElem!_pos a_vec.val 2 (by omega)]; exact b1_post4
    · rw [getElem!_pos a_vec.val 3 (by omega)]; exact b1_post5
  case hbvec =>
    have hlen_bv : b_vec.val.length = 4 := b_vec.property
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [getElem!_pos b_vec.val 0 (by omega)]; exact b1_post6
    · rw [getElem!_pos b_vec.val 1 (by omega)]; exact b1_post7
    · rw [getElem!_pos b_vec.val 2 (by omega)]; exact b1_post8
    · rw [getElem!_pos b_vec.val 3 (by omega)]; exact b1_post9
  -- Phase 5: cast, mul, add, value-tracking rem_assigns, % MOD, mul_assign, set ops
  repeat (first | step with U32X4_rem_assign_val_spec | step | simp_all | scalar_tac +nonLin)
  -- Phase 6: compute_loop2 over a_vec2
  step with compute_loop2_correct
  case hv0 =>
    have hav2_0 : (a_vec2.val[0]).val < 65521 := by
      rw [a_vec2_post1]; exact Nat.mod_lt _ (by decide)
    have hav2_1 : (a_vec2.val[1]).val < 65521 := by
      rw [a_vec2_post2]; exact Nat.mod_lt _ (by decide)
    have hav2_2 : (a_vec2.val[2]).val < 65521 := by
      rw [a_vec2_post3]; exact Nat.mod_lt _ (by decide)
    have hav2_3 : (a_vec2.val[3]).val < 65521 := by
      rw [a_vec2_post4]; exact Nat.mod_lt _ (by decide)
    exact allLt_to_iter_bound a_vec2 MOD hav2_0 hav2_1 hav2_2 hav2_3
  -- Phase 7: slice.iter on a4, compute_loop3
  repeat (first | step | simp_all | scalar_tac +nonLin)
  step with compute_loop3_correct (vmax := 458643#u32)
  case hv0 =>
    have hav2_0 : (a_vec2.val[0]).val < 65521 := by
      rw [a_vec2_post1]; exact Nat.mod_lt _ (by decide)
    have hav2_1 : (a_vec2.val[1]).val < 65521 := by
      rw [a_vec2_post2]; exact Nat.mod_lt _ (by decide)
    have hav2_2 : (a_vec2.val[2]).val < 65521 := by
      rw [a_vec2_post3]; exact Nat.mod_lt _ (by decide)
    have hav2_3 : (a_vec2.val[3]).val < 65521 := by
      rw [a_vec2_post4]; exact Nat.mod_lt _ (by decide)
    have hbv2_0 : (b_vec2.val[0]).val < 65521 := by
      rw [b_vec2_post1]; exact Nat.mod_lt _ (by decide)
    have hbv2_1 : (b_vec2.val[1]).val < 65521 := by
      rw [b_vec2_post2]; exact Nat.mod_lt _ (by decide)
    have hbv2_2 : (b_vec2.val[2]).val < 65521 := by
      rw [b_vec2_post3]; exact Nat.mod_lt _ (by decide)
    have hbv2_3 : (b_vec2.val[3]).val < 65521 := by
      rw [b_vec2_post4]; exact Nat.mod_lt _ (by decide)
    -- b_vec3_postN are simplified through b_vec2_post; restate in b_vec2 form
    have hbv3_0 : (b_vec3.val[0]).val = (b_vec2.val[0]).val * 4 := by
      rw [b_vec3_post1, ← b_vec2_post1]
    have hbv3_1 : (b_vec3.val[1]).val = (b_vec2.val[1]).val * 4 := by
      rw [b_vec3_post2, ← b_vec2_post2]
    have hbv3_2 : (b_vec3.val[2]).val = (b_vec2.val[2]).val * 4 := by
      rw [b_vec3_post3, ← b_vec2_post3]
    have hbv3_3 : (b_vec3.val[3]).val = (b_vec2.val[3]).val * 4 := by
      rw [b_vec3_post4, ← b_vec2_post4]
    have hi14' : i14.val = (b_vec2.val[1]).val * 4 + (65521 - (a_vec2.val[1]).val) := by
      rw [i14_post, ← b_vec2_post2, ← a_vec2_post2]
    have hi19' : i19.val = (b_vec2.val[2]).val * 4 + (65521 - (a_vec2.val[2]).val) * 2 := by
      rw [i19_post, ← b_vec2_post3, ← a_vec2_post3]
    have hi24' : i24.val = (b_vec2.val[3]).val * 4 + (65521 - (a_vec2.val[3]).val) * 3 := by
      rw [i24_post, ← b_vec2_post4, ← a_vec2_post4]
    exact combine_iter_bound b_vec2 a_vec2 b_vec3 i14 i19 i24
      hbv2_0 hbv2_1 hbv2_2 hbv2_3 hav2_0 hav2_1 hav2_2 hav2_3
      hbv3_0 hbv3_1 hbv3_2 hbv3_3
      hi14' hi19' hi24'
  -- Phase 8: slice.iter on remainder, compute_loop4
  repeat (first | step | simp_all | scalar_tac +nonLin)
  step with compute_loop4_correct
  case ha =>
    rw [a5_post]
    have hself_a : self.a.val < 65536 := by
      have := self.a.hBounds; simp [UScalarTy.numBits] at this; omega
    have h_av2_len : a_vec2.val.length = 4 := a_vec2.property
    have e0 : a_vec2.val[0]! = a_vec2.val[0] := getElem!_pos _ _ (by omega)
    have e1 : a_vec2.val[1]! = a_vec2.val[1] := getElem!_pos _ _ (by omega)
    have e2 : a_vec2.val[2]! = a_vec2.val[2] := getElem!_pos _ _ (by omega)
    have e3 : a_vec2.val[3]! = a_vec2.val[3] := getElem!_pos _ _ (by omega)
    have h_sum_lt : (a_vec2.val.map (·.val)).sum < 4 * 65521 := by
      apply U32X4_sum_lt
      · rw [e0, a_vec2_post1]; exact Nat.mod_lt _ (by decide)
      · rw [e1, a_vec2_post2]; exact Nat.mod_lt _ (by decide)
      · rw [e2, a_vec2_post3]; exact Nat.mod_lt _ (by decide)
      · rw [e3, a_vec2_post4]; exact Nat.mod_lt _ (by decide)
    have hmax := Std.U32.max_eq
    omega
  case hb =>
    rw [a5_post, b4_post]
    have hself_a : self.a.val < 65536 := by
      have := self.a.hBounds; simp [UScalarTy.numBits] at this; omega
    have h_av2_len : a_vec2.val.length = 4 := a_vec2.property
    have h_bv3_len : b_vec3.val.length = 4 := b_vec3.property
    have e0 : a_vec2.val[0]! = a_vec2.val[0] := getElem!_pos _ _ (by omega)
    have e1 : a_vec2.val[1]! = a_vec2.val[1] := getElem!_pos _ _ (by omega)
    have e2 : a_vec2.val[2]! = a_vec2.val[2] := getElem!_pos _ _ (by omega)
    have e3 : a_vec2.val[3]! = a_vec2.val[3] := getElem!_pos _ _ (by omega)
    have h_a5_sum_lt : (a_vec2.val.map (·.val)).sum < 4 * 65521 := by
      apply U32X4_sum_lt
      · rw [e0, a_vec2_post1]; exact Nat.mod_lt _ (by decide)
      · rw [e1, a_vec2_post2]; exact Nat.mod_lt _ (by decide)
      · rw [e2, a_vec2_post3]; exact Nat.mod_lt _ (by decide)
      · rw [e3, a_vec2_post4]; exact Nat.mod_lt _ (by decide)
    -- Extract b_vec3.val = [v0, v1, v2, v3]
    obtain ⟨v0, v1, v2, v3, h_bv3⟩ : ∃ v0 v1 v2 v3, b_vec3.val = [v0, v1, v2, v3] := by
      match b_vec3.val, h_bv3_len with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    rw [h_bv3]
    -- Now the set list is [v0.val, i14_val, i19_val, i24_val]
    simp only [List.map_cons, List.map_nil, List.set, List.sum_cons, List.sum_nil]
    -- v0.val = b_vec3[0].val = b_vec1[0] % 65521 * 4 (via b_vec3_post1 + h_bv3)
    have h_v0_val : v0.val = (b_vec1.val[0]).val % 65521 * 4 := by
      have := b_vec3_post1
      simp [h_bv3] at this
      exact this
    have hmax := Std.U32.max_eq
    have h0 : (b_vec1.val[0]).val % 65521 < 65521 := Nat.mod_lt _ (by decide)
    have h1 : (b_vec1.val[1]).val % 65521 < 65521 := Nat.mod_lt _ (by decide)
    have h2 : (b_vec1.val[2]).val % 65521 < 65521 := Nat.mod_lt _ (by decide)
    have h3 : (b_vec1.val[3]).val % 65521 < 65521 := Nat.mod_lt _ (by decide)
    have ha1 : (a_vec1.val[1]).val % 65521 ≤ 65521 :=
      Nat.le_of_lt (Nat.mod_lt _ (by decide))
    have ha2 : (a_vec1.val[2]).val % 65521 ≤ 65521 :=
      Nat.le_of_lt (Nat.mod_lt _ (by decide))
    have ha3 : (a_vec1.val[3]).val % 65521 ≤ 65521 :=
      Nat.le_of_lt (Nat.mod_lt _ (by decide))
    omega
  -- Phase 9: final mods + casts.
  step  -- i25 ← a6 % MOD
  step  -- i27 ← b5 % MOD
  -- Goal: (cast U16 i25).val = (compute_pure self bytes.val).1 ∧ similar for b
  -- First simplify the U16 casts: (cast U16 x).val = x.val when x.val < 2^16.
  have h_i25_lt : i25.val < 2^16 := by
    rw [i25_post]; have := Nat.mod_lt a6.val (by decide : 0 < (65521 : Nat)); omega
  have h_i27_lt : i27.val < 2^16 := by
    rw [i27_post]; have := Nat.mod_lt b5.val (by decide : 0 < (65521 : Nat)); omega
  have h_cast_i25 : (Std.UScalar.cast UScalarTy.U16 i25).val = i25.val := by
    rw [Std.UScalar.cast_val_mod_pow_of_inBounds_eq]
    exact h_i25_lt
  have h_cast_i27 : (Std.UScalar.cast UScalarTy.U16 i27).val = i27.val := by
    rw [Std.UScalar.cast_val_mod_pow_of_inBounds_eq]
    exact h_i27_lt
  rw [h_cast_i25, h_cast_i27, i25_post, i27_post]
  -- Now goal: (a6.val % MOD, b5.val % MOD) = compute_pure self bytes.val (as pair)
  -- Now we need to show:
  --   (a6.val % MOD, b5.val % MOD) = compute_pure self bytes.val
  -- where a6, b5 come from compute_loop4 on remainder, starting from (a5, b4).
  --
  -- Chain of identifications (all already in scope as *_post hypotheses):
  --   a5.val = self.a.val + sum(a_vec2.val.map ·.val)
  --          = self.a.val + sum_i (vec_mod (a_vec1) i)   [a_vec2 = a_vec1 mod MOD]
  --          = self.a.val + sum_i (vec_mod (foldl inner_step (a_vec, b_vec)).1 i)
  --   b4.val = b3.val + (a4-list).sum                    [a4 = b_vec3.set 1 i14 .set 2 i19 .set 3 i24]
  --          where b3.val = (b1.val + rem_chunk.len * self.a) % MOD
  --
  --   (a6.val, b5.val) = remainder_bytes.foldl trailing_step (a5.val, b4.val)
  --
  -- And compute_pure self bytes.val unfolds to compute_pure_tail's
  --   (q.1 % MOD, q.2 % MOD) where q = remainder.foldl trailing_step (a', b'')
  --   a' = self.a + av_m 0 + .. + av_m 3
  --   b'' = (b + rem_chunk.length * self.a) % MOD + bv0 + bv1 + bv2 + bv3
  --   with av_m = vec_mod (chunks4 rem_chunk |>.foldl inner_step (av₀, bv₀)).1
  --   bv_m = vec_mod (...).2
  --   av₀, bv₀ = outer_chunks.foldl outer_step ... .2.{1,2}
  --
  -- The two foldls match (a5 ≡ a', b4 ≡ b'') via the alignment lemmas:
  --   - chunks4 ≡ chunks_exact_chunks_nat (proven, used in compute_loop0_loop0)
  --   - List.toChunks CHUNK_SIZE ≡ chunks_exact_chunks_toChunks (proven)
  --   - a_vec, b_vec post-compute_loop0 match outer_step's foldl (proven in
  --     compute_loop0_correct's postcondition: b1_post11/12)
  --   - a_vec1, b_vec1 post-compute_loop1 match inner_step's foldl (b1_post10/12)
  --
  -- The remaining task is symbolic: chain all these *_post hypotheses together
  -- and apply Nat arithmetic. ~150-250 lines of mechanical rewriting.
  unfold compute_pure compute_pure_tail
  simp only
  -- Establish bytes-level equalities
  have h_raw_len : (bytes.val.map (·.val)).length = bytes.val.length := by simp
  have h_bytes1_eq : bytes1.val.map (·.val) =
      (bytes.val.map (·.val)).take ((bytes.val.map (·.val)).length -
        (bytes.val.map (·.val)).length % 4) := by
    rw [bytes1_post3, h_raw_len]; simp [List.map_take]
  have h_remainder_eq : remainder.val.map (·.val) =
      (bytes.val.map (·.val)).drop ((bytes.val.map (·.val)).length -
        (bytes.val.map (·.val)).length % 4) := by
    rw [bytes1_post4, h_raw_len]; simp [List.map_drop]
  have h_a6_b5_eq : (a6.val, b5.val) =
      List.foldl trailing_step (a5.val, b4.val) (remainder.val.map (·.val)) := by
    have := a6_post; simp at this; exact this
  -- Divisibility facts
  have h_main_div : ((bytes.val.map (·.val)).length -
      (bytes.val.map (·.val)).length % 4) % 4 = 0 := by
    rw [h_raw_len]; omega
  have h_chunked_div : (((bytes.val.map (·.val)).length -
      (bytes.val.map (·.val)).length % 4) -
      ((bytes.val.map (·.val)).length -
        (bytes.val.map (·.val)).length % 4) % CHUNK_SIZE) % CHUNK_SIZE = 0 := by
    have hcs : CHUNK_SIZE > 0 := by decide
    have : ∀ x, x - x % CHUNK_SIZE = CHUNK_SIZE * (x / CHUNK_SIZE) := by
      intro x; have := Nat.div_add_mod x CHUNK_SIZE; omega
    rw [this]; exact Nat.mul_mod_right _ _
  -- Length: bytes1.val.length = main_len (this is i3.val)
  have h_bytes1_len : bytes1.val.length = (bytes.val.map (·.val)).length -
      (bytes.val.map (·.val)).length % 4 := by
    rw [bytes1_post3]; simp
  -- chunked_bytes.val.length = chunked_len = main_len - main_len % CHUNK_SIZE
  have h_chunked_bytes_len : chunked_bytes.val.length =
      (bytes.val.map (·.val)).length - (bytes.val.map (·.val)).length % 4 -
        ((bytes.val.map (·.val)).length - (bytes.val.map (·.val)).length % 4) % CHUNK_SIZE := by
    rw [chunked_bytes_post3]; simp
  -- chunked_bytes is divisible by CHUNK_SIZE
  have h_chunked_bytes_div_cs : chunked_bytes.val.length % CHUNK_SIZE = 0 := by
    rw [h_chunked_bytes_len]
    have hcs : CHUNK_SIZE > 0 := by decide
    have : ∀ x, x - x % CHUNK_SIZE = CHUNK_SIZE * (x / CHUNK_SIZE) := by
      intro x; have := Nat.div_add_mod x CHUNK_SIZE; omega
    rw [this]; exact Nat.mul_mod_right _ _
  -- chunked_bytes is divisible by 4 (CHUNK_SIZE is)
  have h_chunked_bytes_div_4 : chunked_bytes.val.length % 4 = 0 := by
    have h_cs_4 : CHUNK_SIZE % 4 = 0 := by decide
    rw [h_chunked_bytes_len]
    have h_main_div' : ((bytes.val.map (·.val)).length -
        (bytes.val.map (·.val)).length % 4) % 4 = 0 := h_main_div
    -- (main_len - main_len % CHUNK_SIZE) % 4 = (main_len) % 4 - (main_len % CHUNK_SIZE) % 4 = 0
    -- since main_len % 4 = 0 and (main_len % CHUNK_SIZE) % 4 = main_len % 4 = 0
    have h_inner_mod_4 : ((bytes.val.map (·.val)).length -
        (bytes.val.map (·.val)).length % 4) % CHUNK_SIZE % 4 = 0 := by
      have := Nat.mod_mod_of_dvd ((bytes.val.map (·.val)).length -
          (bytes.val.map (·.val)).length % 4) (show 4 ∣ CHUNK_SIZE by decide)
      rw [this]; exact h_main_div'
    omega
  -- remainder_chunk.val.length = main_len - chunked_len = main_len % CHUNK_SIZE < CHUNK_SIZE
  have h_remainder_chunk_div_4 : remainder_chunk.val.length % 4 = 0 := by
    have h_rc_len : remainder_chunk.val.length =
        bytes1.val.length - chunked_bytes.val.length := by
      rw [chunked_bytes_post4]; simp
      have := chunk_end_post2
      rw [chunked_bytes_post3]; simp
      have h_bytes1_len' := h_bytes1_len
      have h_chunked_len' := h_chunked_bytes_len
      omega
    rw [h_rc_len]
    have h_b1_mod : bytes1.val.length % 4 = 0 := by
      rw [h_bytes1_len]; exact h_main_div
    have h_cb_le : chunked_bytes.val.length ≤ bytes1.val.length := by
      rw [h_chunked_bytes_len, h_bytes1_len]; omega
    have : bytes1.val.length = (bytes1.val.length - chunked_bytes.val.length) +
        chunked_bytes.val.length := by omega
    have h_sub_mod : (bytes1.val.length - chunked_bytes.val.length + chunked_bytes.val.length) % 4 = 0 := by
      rw [← this]; exact h_b1_mod
    omega
  -- The big remaining work: align Aeneas state vars with compute_pure_tail.
  -- With the new value-tracking @[step] specs, we have iter_post1 and iter1_post1
  -- giving us iter.chunks.map (·.val) = toChunksExact result. Use these to derive
  -- the chunk_nat / chunks4 alignments.
  --
  -- Bridge 1: iter.chunks.map chunk_nat = chunked_bytes.val.toChunks CHUNK_SIZE (mapped)
  have h_iter_align : iter.chunks.map chunk_nat =
      (chunked_bytes.val.map (fun (b : Std.U8) => b.val)).toChunks CHUNK_SIZE := by
    have h_eq1 : iter.chunks.map chunk_nat =
                 (iter.chunks.map (·.val)).map (List.map (fun (b : Std.U8) => b.val)) := by
      rw [List.map_map]; rfl
    rw [h_eq1, iter_post1, ← chunked_bytes_post3]
    exact toChunksExact_eq_toChunks CHUNK_SIZE (by decide) chunked_bytes.val h_chunked_bytes_div_cs
  -- Bridge 2: iter1.chunks.map chunk_nat = chunks4 (remainder_chunk.val.map ·.val)
  have h_iter1_align : iter1.chunks.map chunk_nat =
      chunks4 (remainder_chunk.val.map (fun (b : Std.U8) => b.val)) := by
    have h_eq1 : iter1.chunks.map chunk_nat =
                 (iter1.chunks.map (·.val)).map (List.map (fun (b : Std.U8) => b.val)) := by
      rw [List.map_map]; rfl
    rw [h_eq1, iter1_post1, ← chunked_bytes_post4]
    exact toChunksExact_4_eq_chunks4 remainder_chunk.val h_remainder_chunk_div_4
  -- Bytes-level equalities for compute_pure_tail args.
  have h_chunked_eq : chunked_bytes.val.map (fun (b : Std.U8) => b.val) =
      ((bytes.val.map (fun (b : Std.U8) => b.val)).take
        ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
          (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4)).take
        ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
          (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4 -
        ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
          (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4) % CHUNK_SIZE) := by
    rw [chunked_bytes_post3]
    simp [List.map_take, h_raw_len]
  have h_rem_chunk_eq : remainder_chunk.val.map (fun (b : Std.U8) => b.val) =
      ((bytes.val.map (fun (b : Std.U8) => b.val)).take
        ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
          (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4)).drop
        ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
          (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4 -
        ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
          (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4) % CHUNK_SIZE) := by
    rw [chunked_bytes_post4]
    simp [List.map_drop, List.map_take, h_raw_len]
  -- U32X4.toFin4 of the zero vector is the all-zero Fin 4 → Nat function.
  have h_zero_vec : U32X4.toFin4 (Array.repeat 4#usize 0#u32) = (fun _ => 0) := by
    funext i
    fin_cases i <;> (unfold U32X4.toFin4; simp [Array.repeat])
  -- Align: (toFin4 a_vec, toFin4 b_vec) = outer-foldl's .2 part (using compute_pure's
  -- representation of outer_chunks = chunked.toChunks CHUNK_SIZE).
  have h_outer_av_bv :
      (U32X4.toFin4 a_vec, U32X4.toFin4 b_vec) =
        ((bytes.val.map (fun (b : Std.U8) => b.val)).take
            ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
              (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4) |>.take
            ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
              (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4 -
            ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
              (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4) % CHUNK_SIZE) |>.toChunks
              CHUNK_SIZE |>.foldl (outer_step self.a.val)
              (self.b.val, (fun _ => 0), (fun _ => 0))).2 := by
    have h1 := b1_post11
    have h2 := b1_post12
    rw [h_zero_vec] at h1 h2
    rw [h_iter_align, h_chunked_eq] at h1 h2
    refine Prod.ext ?_ ?_
    · exact h1
    · exact h2
  -- Align b1.val with compute_pure's outer-foldl .1 component
  have h_outer_b : b1.val =
      ((bytes.val.map (fun (b : Std.U8) => b.val)).take
          ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
            (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4) |>.take
          ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
            (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4 -
          ((bytes.val.map (fun (b : Std.U8) => b.val)).length -
            (bytes.val.map (fun (b : Std.U8) => b.val)).length % 4) % CHUNK_SIZE) |>.toChunks
            CHUNK_SIZE |>.foldl (outer_step self.a.val)
            (self.b.val, (fun _ => 0), (fun _ => 0))).1 := by
    have h := b1_post10
    rw [h_zero_vec] at h
    rw [h_iter_align, h_chunked_eq] at h
    exact h
  -- Bind the giant outer/inner foldl subexpressions for readability.
  -- We bind them to the SAME form used by h_outer_b / h_outer_av_bv (take-of-take form),
  -- so those hypotheses match outer_res.{1,2} after set substitutes in the goal.
  set bmap : List Nat := bytes.val.map (fun (b : Std.U8) => b.val) with h_bmap_def
  set main_len : Nat := bmap.length - bmap.length % 4 with h_ml_def
  set cs_off : Nat := main_len - main_len % CHUNK_SIZE with h_csoff_def
  set chunked_take : List Nat := (bmap.take main_len).take cs_off with h_ct_def
  set rem_chunk_drop : List Nat := (bmap.take main_len).drop cs_off with h_rcd_def
  set rem_drop : List Nat := bmap.drop main_len with h_rd_def
  set outer_res :=
      (List.foldl (outer_step self.a.val)
        (self.b.val, (fun _ : Fin 4 => 0), (fun _ : Fin 4 => 0))
        (chunked_take.toChunks CHUNK_SIZE)) with h_or_def
  set inner_p :=
      (List.foldl inner_step outer_res.2 (chunks4 rem_chunk_drop)) with h_ip_def
  -- Align (toFin4 a_vec1, toFin4 b_vec1) with inner_p.
  -- a_vec1_post1 uses iter / iter1 form; we need to convert to chunked_take / rem_chunk_drop.
  have h_chunked_eq' : chunked_bytes.val.map (fun (b : Std.U8) => b.val) = chunked_take := h_chunked_eq
  have h_rem_chunk_eq' : remainder_chunk.val.map (fun (b : Std.U8) => b.val) = rem_chunk_drop :=
    h_rem_chunk_eq
  have h_remainder_eq' : remainder.val.map (fun (b : Std.U8) => b.val) = rem_drop :=
    h_remainder_eq
  have h_a_vec1_p : U32X4.toFin4 a_vec1 = inner_p.1 := by
    have h := a_vec1_post1
    rw [h_zero_vec, h_iter_align, h_iter1_align, h_chunked_eq', h_rem_chunk_eq'] at h
    exact h
  have h_b_vec1_p : U32X4.toFin4 b_vec1 = inner_p.2 := by
    have h := a_vec1_post2
    rw [h_zero_vec, h_iter_align, h_iter1_align, h_chunked_eq', h_rem_chunk_eq'] at h
    exact h
  -- Length bound for remainder_chunk
  have h_rc_len_lt : remainder_chunk.val.length < 22208 := by
    rw [chunked_bytes_post4]; simp; omega
  -- Cast preserves value
  have h_rc_len_val : (Std.UScalar.cast Std.UScalarTy.U32 remainder_chunk.len).val =
      remainder_chunk.val.length := by
    have h1 : remainder_chunk.len.val = remainder_chunk.val.length := by simp [Std.Slice.len]
    rw [Std.UScalar.cast_val_mod_pow_of_inBounds_eq]
    · exact h1
    · simp [Std.UScalarTy.numBits]; omega
  -- Map preserves length
  have h_rc_map_len : (remainder_chunk.val.map (fun (b : Std.U8) => b.val)).length =
      remainder_chunk.val.length := by simp
  -- Now align a5.val = a' = self.a + Σ vec_mod inner_p.1 i
  have h_av_len : a_vec1.val.length = 4 := a_vec1.property
  have h_av2_len : a_vec2.val.length = 4 := a_vec2.property
  have h_bv1_len : b_vec1.val.length = 4 := b_vec1.property
  have h_bv2_len : b_vec2.val.length = 4 := b_vec2.property
  have h_bv3_len : b_vec3.val.length = 4 := b_vec3.property
  -- Bridge [i]! to [i]
  have h_av1_e0 : a_vec1.val[0]! = a_vec1.val[0] := getElem!_pos _ _ (by omega)
  have h_av1_e1 : a_vec1.val[1]! = a_vec1.val[1] := getElem!_pos _ _ (by omega)
  have h_av1_e2 : a_vec1.val[2]! = a_vec1.val[2] := getElem!_pos _ _ (by omega)
  have h_av1_e3 : a_vec1.val[3]! = a_vec1.val[3] := getElem!_pos _ _ (by omega)
  have h_av2_e0 : a_vec2.val[0]! = a_vec2.val[0] := getElem!_pos _ _ (by omega)
  have h_av2_e1 : a_vec2.val[1]! = a_vec2.val[1] := getElem!_pos _ _ (by omega)
  have h_av2_e2 : a_vec2.val[2]! = a_vec2.val[2] := getElem!_pos _ _ (by omega)
  have h_av2_e3 : a_vec2.val[3]! = a_vec2.val[3] := getElem!_pos _ _ (by omega)
  have h_bv1_e0 : b_vec1.val[0]! = b_vec1.val[0] := getElem!_pos _ _ (by omega)
  have h_bv1_e1 : b_vec1.val[1]! = b_vec1.val[1] := getElem!_pos _ _ (by omega)
  have h_bv1_e2 : b_vec1.val[2]! = b_vec1.val[2] := getElem!_pos _ _ (by omega)
  have h_bv1_e3 : b_vec1.val[3]! = b_vec1.val[3] := getElem!_pos _ _ (by omega)
  have h_bv2_e0 : b_vec2.val[0]! = b_vec2.val[0] := getElem!_pos _ _ (by omega)
  have h_bv2_e1 : b_vec2.val[1]! = b_vec2.val[1] := getElem!_pos _ _ (by omega)
  have h_bv2_e2 : b_vec2.val[2]! = b_vec2.val[2] := getElem!_pos _ _ (by omega)
  have h_bv2_e3 : b_vec2.val[3]! = b_vec2.val[3] := getElem!_pos _ _ (by omega)
  have h_bv3_e0 : b_vec3.val[0]! = b_vec3.val[0] := getElem!_pos _ _ (by omega)
  have h_bv3_e1 : b_vec3.val[1]! = b_vec3.val[1] := getElem!_pos _ _ (by omega)
  have h_bv3_e2 : b_vec3.val[2]! = b_vec3.val[2] := getElem!_pos _ _ (by omega)
  have h_bv3_e3 : b_vec3.val[3]! = b_vec3.val[3] := getElem!_pos _ _ (by omega)
  -- toFin4 a_vec2 = vec_mod inner_p.1 via a_vec2_postN + h_a_vec1_p
  have h_toFin4_a_vec2 : U32X4.toFin4 a_vec2 = vec_mod inner_p.1 := by
    have h_rem : ∀ i (hi : i < 4), (a_vec2.val[i]!).val = (a_vec1.val[i]!).val % MOD := by
      intro i hi
      match i, hi with
      | 0, _ => rw [h_av2_e0, h_av1_e0]; exact a_vec2_post1
      | 1, _ => rw [h_av2_e1, h_av1_e1]; exact a_vec2_post2
      | 2, _ => rw [h_av2_e2, h_av1_e2]; exact a_vec2_post3
      | 3, _ => rw [h_av2_e3, h_av1_e3]; exact a_vec2_post4
    have h1 := vec_mod_toFin4_of_rem a_vec1 a_vec2
      (h_rem 0 (by omega)) (h_rem 1 (by omega))
      (h_rem 2 (by omega)) (h_rem 3 (by omega))
    rw [h1, h_a_vec1_p]
  have h_toFin4_b_vec2 : U32X4.toFin4 b_vec2 = vec_mod inner_p.2 := by
    have h_rem : ∀ i (hi : i < 4), (b_vec2.val[i]!).val = (b_vec1.val[i]!).val % MOD := by
      intro i hi
      match i, hi with
      | 0, _ => rw [h_bv2_e0, h_bv1_e0]; exact b_vec2_post1
      | 1, _ => rw [h_bv2_e1, h_bv1_e1]; exact b_vec2_post2
      | 2, _ => rw [h_bv2_e2, h_bv1_e2]; exact b_vec2_post3
      | 3, _ => rw [h_bv2_e3, h_bv1_e3]; exact b_vec2_post4
    have h1 := vec_mod_toFin4_of_rem b_vec1 b_vec2
      (h_rem 0 (by omega)) (h_rem 1 (by omega))
      (h_rem 2 (by omega)) (h_rem 3 (by omega))
    rw [h1, h_b_vec1_p]
  -- Helper: sum of 4-element U32X4 = sum of toFin4 components
  have h_sum_toFin4 : ∀ (v : algo.U32X4),
      (v.val.map (fun (x : Std.U32) => x.val)).sum =
        U32X4.toFin4 v ⟨0, by simp⟩ + U32X4.toFin4 v ⟨1, by simp⟩ +
        U32X4.toFin4 v ⟨2, by simp⟩ + U32X4.toFin4 v ⟨3, by simp⟩ := by
    intro v
    unfold U32X4.toFin4
    have h_len : v.val.length = 4 := v.property
    obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, v.val = [v0, v1, v2, v3] := by
      match v.val, h_len with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    rw [hv]
    simp [List.sum_cons]
    ring
  -- Now establish: a5.val = self.a.val + Σᵢ vec_mod inner_p.1 ⟨i, _⟩
  have h_a5_eq : a5.val = self.a.val +
      vec_mod inner_p.1 ⟨0, by simp⟩ + vec_mod inner_p.1 ⟨1, by simp⟩ +
      vec_mod inner_p.1 ⟨2, by simp⟩ + vec_mod inner_p.1 ⟨3, by simp⟩ := by
    rw [a5_post, h_sum_toFin4 a_vec2, h_toFin4_a_vec2]
    ring
  -- b3.val = (outer_res.1 + remainder_chunk_len * self.a.val) % MOD
  have h_foldl_iter_to_outer : (List.foldl (outer_step self.a.val)
        (self.b.val, U32X4.toFin4 (Array.repeat 4#usize 0#u32),
          U32X4.toFin4 (Array.repeat 4#usize 0#u32))
        (List.map chunk_nat iter.chunks)).1 = outer_res.1 := by
    rw [← b1_post10, h_outer_b]
  have h_b3_eq : b3.val = (outer_res.1 +
      (remainder_chunk.val.map (fun (b : Std.U8) => b.val)).length * self.a.val) % MOD := by
    rw [b3_post, h_foldl_iter_to_outer, h_rc_len_val, ← h_rc_map_len]
  -- Lemma: a_vec1[i].val % MOD = vec_mod inner_p.1 ⟨i, _⟩
  have h_a1_vec_mod : ∀ (i : Fin 4),
      (a_vec1.val[i.val]!).val % MOD = vec_mod inner_p.1 i := by
    intro i
    unfold vec_mod
    rw [← h_a_vec1_p]
    rfl
  have h_b1_vec_mod : ∀ (i : Fin 4),
      (b_vec1.val[i.val]!).val % MOD = vec_mod inner_p.2 i := by
    intro i
    unfold vec_mod
    rw [← h_b_vec1_p]
    rfl
  -- And the `[i]` (no `!`) form too — derived by combining with h_bvN_eN
  have ha1_0 : (a_vec1.val[0]).val % 65521 = vec_mod inner_p.1 ⟨0, by simp⟩ := by
    have h := h_a1_vec_mod ⟨0, by simp⟩
    rw [h_av1_e0] at h; exact h
  have ha1_1 : (a_vec1.val[1]).val % 65521 = vec_mod inner_p.1 ⟨1, by simp⟩ := by
    have h := h_a1_vec_mod ⟨1, by simp⟩
    rw [h_av1_e1] at h; exact h
  have ha1_2 : (a_vec1.val[2]).val % 65521 = vec_mod inner_p.1 ⟨2, by simp⟩ := by
    have h := h_a1_vec_mod ⟨2, by simp⟩
    rw [h_av1_e2] at h; exact h
  have ha1_3 : (a_vec1.val[3]).val % 65521 = vec_mod inner_p.1 ⟨3, by simp⟩ := by
    have h := h_a1_vec_mod ⟨3, by simp⟩
    rw [h_av1_e3] at h; exact h
  have hb1_0 : (b_vec1.val[0]).val % 65521 = vec_mod inner_p.2 ⟨0, by simp⟩ := by
    have h := h_b1_vec_mod ⟨0, by simp⟩
    rw [h_bv1_e0] at h; exact h
  have hb1_1 : (b_vec1.val[1]).val % 65521 = vec_mod inner_p.2 ⟨1, by simp⟩ := by
    have h := h_b1_vec_mod ⟨1, by simp⟩
    rw [h_bv1_e1] at h; exact h
  have hb1_2 : (b_vec1.val[2]).val % 65521 = vec_mod inner_p.2 ⟨2, by simp⟩ := by
    have h := h_b1_vec_mod ⟨2, by simp⟩
    rw [h_bv1_e2] at h; exact h
  have hb1_3 : (b_vec1.val[3]).val % 65521 = vec_mod inner_p.2 ⟨3, by simp⟩ := by
    have h := h_b1_vec_mod ⟨3, by simp⟩
    rw [h_bv1_e3] at h; exact h
  -- b4.val = b3.val + bv0 + bv1 + bv2 + bv3
  have h_b4_eq : b4.val = (outer_res.1 +
      (remainder_chunk.val.map (fun (b : Std.U8) => b.val)).length * self.a.val) % MOD +
      vec_mod inner_p.2 ⟨0, by simp⟩ * 4 +
      (vec_mod inner_p.2 ⟨1, by simp⟩ * 4 + (MOD - vec_mod inner_p.1 ⟨1, by simp⟩)) +
      (vec_mod inner_p.2 ⟨2, by simp⟩ * 4 + (MOD - vec_mod inner_p.1 ⟨2, by simp⟩) * 2) +
      (vec_mod inner_p.2 ⟨3, by simp⟩ * 4 + (MOD - vec_mod inner_p.1 ⟨3, by simp⟩) * 3) := by
    -- Destruct b_vec3.val = [v0, v1, v2, v3]
    obtain ⟨v0, v1, v2, v3, h_bv3⟩ : ∃ v0 v1 v2 v3, b_vec3.val = [v0, v1, v2, v3] := by
      match b_vec3.val, h_bv3_len with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    -- v0.val = b_vec3[0].val = b_vec1[0].val % 65521 * 4
    have h_v0_val : v0.val = (b_vec1.val[0]'(by omega)).val % MOD * 4 := by
      have h := b_vec3_post1
      simp [h_bv3] at h
      exact h
    rw [b4_post, h_foldl_iter_to_outer, h_rc_len_val, ← h_rc_map_len, h_bv3]
    simp only [List.map_cons, List.map_nil, List.set, List.sum_cons, List.sum_nil]
    rw [h_v0_val, hb1_0, hb1_1, hb1_2, hb1_3, ha1_1, ha1_2, ha1_3]
    ring
  -- Bridge lengths: (remainder_chunk.val.map ·.val).length = rem_chunk_drop.length
  have h_rclen_eq : (remainder_chunk.val.map (fun (b : Std.U8) => b.val)).length =
      rem_chunk_drop.length := by rw [h_rem_chunk_eq]
  -- Build (a6.val, b5.val) = foldl trailing_step (a', b'') rem_drop
  have h_subst : (a6.val, b5.val) =
      List.foldl trailing_step (a5.val, b4.val) rem_drop := by
    rw [h_a6_b5_eq, h_remainder_eq']
  have h_subst2 : (a6.val, b5.val) =
      List.foldl trailing_step
        (self.a.val + vec_mod inner_p.1 ⟨0, by simp⟩ + vec_mod inner_p.1 ⟨1, by simp⟩ +
          vec_mod inner_p.1 ⟨2, by simp⟩ + vec_mod inner_p.1 ⟨3, by simp⟩,
          (outer_res.1 + rem_chunk_drop.length * self.a.val) % MOD +
          vec_mod inner_p.2 ⟨0, by simp⟩ * 4 +
          (vec_mod inner_p.2 ⟨1, by simp⟩ * 4 + (MOD - vec_mod inner_p.1 ⟨1, by simp⟩)) +
          (vec_mod inner_p.2 ⟨2, by simp⟩ * 4 + (MOD - vec_mod inner_p.1 ⟨2, by simp⟩) * 2) +
          (vec_mod inner_p.2 ⟨3, by simp⟩ * 4 + (MOD - vec_mod inner_p.1 ⟨3, by simp⟩) * 3))
        rem_drop := by
    rw [h_subst, h_a5_eq, h_b4_eq, h_rclen_eq]
  -- Extract .1 and .2 from the pair equality
  refine ⟨?_, ?_⟩
  · have : a6.val = _ := (Prod.mk.injEq _ _ _ _).mp h_subst2 |>.1
    rw [this]
  · have : b5.val = _ := (Prod.mk.injEq _ _ _ _).mp h_subst2 |>.2
    rw [this]

set_option maxHeartbeats 4000000 in
theorem compute_refines_compute_pure (self : Adler32) (bytes : Slice Std.U8) :
    let (a, b) := compute_pure self bytes.val
    ∃ ha : a < 2^16, ∃ hb : b < 2^16,
      algo.Adler32.compute self bytes
        = ok { a := Std.UScalar.ofNatCore a ha, b := Std.UScalar.ofNatCore b hb } := by
  -- Existential witnesses come from compute_pure's mod-MOD output.
  obtain ⟨ha_pure, hb_pure⟩ := compute_pure_lt_mod self bytes.val
  have h_MOD_lt : MOD < 2^16 := by decide
  have ha_2_16 : (compute_pure self bytes.val).1 < 2^16 := by omega
  have hb_2_16 : (compute_pure self bytes.val).2 < 2^16 := by omega
  refine ⟨ha_2_16, hb_2_16, ?_⟩
  -- Extract the value-tracking result.
  have h_val := compute_val_correct self bytes
  obtain ⟨r, h_eq, h_post⟩ := Aeneas.Std.WP.spec_imp_exists h_val
  rw [h_eq]
  have h_ra : r.a.val = (compute_pure self bytes.val).1 := h_post.1
  have h_rb : r.b.val = (compute_pure self bytes.val).2 := h_post.2
  obtain ⟨ra, rb⟩ := r
  simp only at h_ra h_rb
  -- Goal: ok ⟨ra, rb⟩ = ok ⟨UScalar.ofNatCore .., UScalar.ofNatCore ..⟩
  -- Use Adler32.mk.injEq to split into fields.
  -- Strip ok first via Result.ok.injEq, then split Adler32 fields
  rw [Result.ok.injEq]
  refine Adler32.mk.injEq _ _ _ _ |>.mpr ⟨?_, ?_⟩
  · apply Std.UScalar.eq_of_val_eq
    rw [h_ra]
    exact (Std.U16.ofNatCore_val_eq ha_2_16).symm
  · apply Std.UScalar.eq_of_val_eq
    rw [h_rb]
    exact (Std.U16.ofNatCore_val_eq hb_2_16).symm

/-! ## Theorem 2 — the pure model implements the Adler-32 spec

`compute_pure` and `adler32_spec` agree on every input. This is the pure-math
content of the proof: vector accumulators + chunked mod reductions ≡ byte-wise
modular running sums. -/

/-- Helper: a "compute_pure_tail with prior state" collapses to "compute_pure_tail
    from zero on the concatenated bytes" when prior state comes from inner_step
    on chunks4 of a length-4-divisible list and the b-component is appropriately
    adjusted. -/
theorem compute_pure_tail_absorb_prev (a b₀ : Nat) (chunked rem trailing : List Nat)
    (h_chunked_div : chunked.length % 4 = 0)
    (_h_rem_div : rem.length % 4 = 0) :
    let prev := (chunks4 chunked).foldl inner_step
                  ((fun _ => 0 : Fin 4 → Nat), (fun _ => 0 : Fin 4 → Nat))
    compute_pure_tail a (b₀ + chunked.length * a) rem trailing prev.1 prev.2 =
    compute_pure_tail a b₀ (chunked ++ rem) trailing (fun _ => 0) (fun _ => 0) := by
  unfold compute_pure_tail
  dsimp only
  -- Key equality: chunks4 (chunked ++ rem) = chunks4 chunked ++ chunks4 rem.
  have h_app : chunks4 (chunked ++ rem) = chunks4 chunked ++ chunks4 rem :=
    chunks4_append chunked rem h_chunked_div
  rw [h_app]
  -- Inner foldl: foldl inner_step on (a ++ b) starting from S = foldl on b starting from foldl on a.
  rw [List.foldl_append]
  -- b' adjustment: (b₀ + chunked.length * a + rem.length * a) % MOD =
  --                (b₀ + (chunked ++ rem).length * a) % MOD.
  have h_b : (b₀ + chunked.length * a + rem.length * a) % MOD =
             (b₀ + (chunked ++ rem).length * a) % MOD := by
    simp [List.length_append]; ring_nf
  rw [h_b]

/-- `flatMap chunks4` distributes over `flatten` when each chunk has
    length divisible by 4. -/
theorem flatMap_chunks4_eq_chunks4_flatten (chunks : List (List Nat))
    (h : ∀ c ∈ chunks, c.length % 4 = 0) :
    chunks.flatMap chunks4 = chunks4 chunks.flatten := by
  induction chunks with
  | nil => simp
  | cons c rest ih =>
    have hc : c.length % 4 = 0 := h c List.mem_cons_self
    have hrest : ∀ c' ∈ rest, c'.length % 4 = 0 :=
      fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    rw [List.flatMap_cons, List.flatten_cons, chunks4_append c rest.flatten hc, ih hrest]


/-- **Theorem 2** in full generality. -/
theorem compute_pure_eq_spec (self : Adler32) (bytes : Slice Std.U8)
    (ha : self.a.val < MOD) (hb : self.b.val < MOD) :
    compute_pure self bytes.val = adler32_spec self bytes.val := by
  unfold compute_pure
  set raw : List Nat := bytes.val.map (·.val) with raw_eq
  set main_len := raw.length - raw.length % 4 with main_len_eq
  set chunked_len := main_len - main_len % CHUNK_SIZE with chunked_len_eq
  set chunked := (raw.take main_len).take chunked_len with chunked_eq
  set rem_chunk := (raw.take main_len).drop chunked_len with rem_chunk_eq
  set remainder := raw.drop main_len with remainder_eq
  set outer_chunks := chunked.toChunks CHUNK_SIZE with outer_chunks_eq
  -- Divisibility facts.
  have h_main_div : main_len % 4 = 0 := by simp [main_len_eq]; omega
  have h_chunked_div : chunked.length % 4 = 0 := by
    -- chunked.length = chunked_len ≤ main_len, and chunked_len % 4 = 0 (since
    -- CHUNK_SIZE % 4 = 0 and main_len % 4 = 0).
    have hcs_mod : CHUNK_SIZE % 4 = 0 := by decide
    have h_cl_div : chunked_len % 4 = 0 := by
      rw [chunked_len_eq]
      -- main_len % 4 = 0 and CHUNK_SIZE % 4 = 0 imply (main_len - main_len%CHUNK_SIZE) % 4 = 0
      have hk : main_len % CHUNK_SIZE % 4 = 0 :=
        Nat.mod_mod_of_dvd main_len (by decide : (4 : Nat) ∣ CHUNK_SIZE) ▸ h_main_div
      omega
    have h_cl_le : chunked_len ≤ main_len := by simp [chunked_len_eq]
    have h_take_take : (raw.take main_len).take chunked_len =
                       raw.take chunked_len := by
      rw [List.take_take]; congr 1; omega
    rw [chunked_eq, h_take_take, List.length_take]
    omega
  have h_rem_div : rem_chunk.length % 4 = 0 := by
    have h_take_len : (raw.take main_len).length = main_len := by
      rw [List.length_take]; omega
    rw [rem_chunk_eq, List.length_drop, h_take_len]
    have h_cl_le : chunked_len ≤ main_len := by simp [chunked_len_eq]
    -- Reuse the same argument: chunked_len % 4 = 0 (since CHUNK_SIZE % 4 = 0).
    have hcs_mod : CHUNK_SIZE % 4 = 0 := by decide
    have hk : main_len % CHUNK_SIZE % 4 = 0 :=
      Nat.mod_mod_of_dvd main_len (by decide : (4 : Nat) ∣ CHUNK_SIZE) ▸ h_main_div
    have h_cl_div : chunked_len % 4 = 0 := by rw [chunked_len_eq]; omega
    omega
  -- Structural facts about outer_chunks (rely on sorry'd toChunks lemmas).
  have h_chunked_dvd_CS : chunked.length % CHUNK_SIZE = 0 := by
    rw [chunked_eq]
    have h_cl_le : chunked_len ≤ main_len := by simp [chunked_len_eq]
    have h_main_le : main_len ≤ raw.length := by simp [main_len_eq]
    rw [List.take_take, List.length_take]
    rw [show min (min chunked_len main_len) raw.length = chunked_len from by omega]
    -- Direct algebraic argument: main_len - main_len % CHUNK_SIZE = (main_len / CHUNK_SIZE) * CHUNK_SIZE,
    -- and any multiple of CHUNK_SIZE is 0 mod CHUNK_SIZE.
    have h_eq : main_len - main_len % CHUNK_SIZE = main_len / CHUNK_SIZE * CHUNK_SIZE := by
      have h1 := Nat.div_add_mod main_len CHUNK_SIZE
      have h2 : main_len % CHUNK_SIZE ≤ main_len := Nat.mod_le _ _
      rw [Nat.mul_comm] at h1
      omega
    rw [chunked_len_eq, h_eq, Nat.mul_mod_left]
  have h_outer_len : outer_chunks.length * CHUNK_SIZE = chunked.length :=
    toChunks_length_of_dvd CHUNK_SIZE (by decide) chunked h_chunked_dvd_CS
  have h_outer_flatten : outer_chunks.flatten = chunked :=
    toChunks_flatten_eq CHUNK_SIZE (by decide) chunked
  -- Each outer chunk has length divisible by 4 (length is CHUNK_SIZE = 4*5552 for all,
  -- since chunked.length is divisible by CHUNK_SIZE).
  have h_outer_chunks_div4 : ∀ c ∈ outer_chunks, c.length % 4 = 0 := by
    intro c hc
    have h_len : c.length = CHUNK_SIZE :=
      toChunks_chunks_len CHUNK_SIZE (by decide) chunked h_chunked_dvd_CS c hc
    rw [h_len]; decide
  -- outer_chunks.flatMap chunks4 = chunks4 chunked.
  have h_flatMap : outer_chunks.flatMap chunks4 = chunks4 chunked := by
    rw [flatMap_chunks4_eq_chunks4_flatten outer_chunks h_outer_chunks_div4]
    rw [h_outer_flatten]
  -- Convert the compute_pure body's `match` chain into a `compute_pure_tail` call
  -- with an explicit outer_state.
  show (let outer_state := outer_chunks.foldl (outer_step self.a.val)
            ((self.b.val, (fun _ => 0), (fun _ => 0)) : Nat × (Fin 4 → Nat) × (Fin 4 → Nat))
        compute_pure_tail self.a.val outer_state.1 rem_chunk remainder
          outer_state.2.1 outer_state.2.2) = adler32_spec self bytes.val
  set outer_state :=
    outer_chunks.foldl (outer_step self.a.val)
      ((self.b.val, (fun _ => 0), (fun _ => 0)) : Nat × (Fin 4 → Nat) × (Fin 4 → Nat))
    with outer_state_eq
  have hocollapse := outer_loop_collapse self.a.val outer_chunks self.b.val
                       (fun _ => 0) (fun _ => 0)
  simp only at hocollapse
  set ideal := (outer_chunks.flatMap chunks4).foldl inner_step
                 ((fun _ => 0 : Fin 4 → Nat), (fun _ => 0 : Fin 4 → Nat))
    with ideal_eq
  -- Use mod_invariant to swap outer_state with the (b-adjusted, ideal.1, ideal.2) state.
  have h_swap := compute_pure_tail_mod_invariant self.a.val outer_state.1
                  (self.b.val + outer_chunks.length * CHUNK_SIZE * self.a.val)
                  rem_chunk remainder
                  outer_state.2.1 ideal.1 outer_state.2.2 ideal.2
                  hocollapse.1 hocollapse.2.1 hocollapse.2.2
  rw [h_swap]
  -- Replace `outer_chunks.length * CHUNK_SIZE` with `chunked.length` via h_outer_len.
  rw [h_outer_len]
  -- Replace ideal with the inner_step over chunks4 chunked from 0.
  have h_ideal_eq : ideal = (chunks4 chunked).foldl inner_step
                      ((fun _ => 0 : Fin 4 → Nat), (fun _ => 0 : Fin 4 → Nat)) := by
    rw [ideal_eq, h_flatMap]
  rw [h_ideal_eq]
  -- Apply compute_pure_tail_absorb_prev.
  rw [compute_pure_tail_absorb_prev self.a.val self.b.val chunked rem_chunk remainder
        h_chunked_div h_rem_div]
  -- Now goal: compute_pure_tail a b (chunked ++ rem_chunk) remainder 0 0 = adler32_spec self bytes.
  -- chunked ++ rem_chunk = raw.take main_len.
  have h_concat_main : chunked ++ rem_chunk = raw.take main_len := by
    rw [chunked_eq, rem_chunk_eq, List.take_append_drop]
  rw [h_concat_main]
  -- chunked.length / 4 implies (raw.take main_len).length % 4 = 0.
  have h_take_main_div : (raw.take main_len).length % 4 = 0 := by
    rw [List.length_take]; omega
  -- Apply compute_pure_tail_correct.
  rw [compute_pure_tail_correct self.a.val self.b.val (raw.take main_len) remainder
        h_take_main_div ha hb]
  -- adler32_run on (take main_len ++ drop main_len) = adler32_run on raw = adler32_spec.
  rw [remainder_eq, List.take_append_drop]
  rfl

/-! ## Top-level — `compute` realizes the spec -/

theorem compute_correct (self : Adler32) (bytes : Slice Std.U8)
    (ha : self.a.val < MOD) (hb : self.b.val < MOD) :
    let (a, b) := adler32_spec self bytes.val
    ∃ ha : a < 2^16, ∃ hb : b < 2^16,
      algo.Adler32.compute self bytes
        = ok { a := Std.UScalar.ofNatCore a ha, b := Std.UScalar.ofNatCore b hb } := by
  rw [show adler32_spec self bytes.val = compute_pure self bytes.val from
    (compute_pure_eq_spec self bytes ha hb).symm]
  exact compute_refines_compute_pure self bytes

end Adler
