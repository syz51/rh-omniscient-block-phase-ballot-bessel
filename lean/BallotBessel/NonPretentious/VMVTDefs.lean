/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Vinogradov Mean Value Theorem — Combinatorial Definitions & Finite Fourier Orthogonality

Pure-Mathlib combinatorial foundation for Karatsuba's elementary $p$-adic proof of
Vinogradov's Mean Value Theorem (`B22TT25NonPretentious.VMVTDefs`):
1. `powerSumVec`, `vmvtRepCount`, `vmvtCountSet`, `vmvtCount`, `vmvtDiffCount`;
2. Translation and scaling invariance (`vmvtCountSet_image_add`, `vmvtCountSet_image_mul`),
   monotonicity, trivial upper bound, and Cauchy–Schwarz difference bound
   (`vmvtDiffCount_le_vmvtCount`);
3. Finite Fourier orthogonality on `Fin k → ZMod M` (`finite_fourier_sum_sq`), avoiding
   $k$-dimensional Lebesgue measure theory completely inside the VMVT proof.
-/

namespace BallotBessel.NonPretentious

open Complex Real Finset

/-- Power-sum vector `(∑_i x_i^1, ..., ∑_i x_i^k) : Fin k → ℤ`. -/
def powerSumVec (k : ℕ) {s : ℕ} (x : Fin s → ℤ) : Fin k → ℤ :=
  fun j => ∑ i : Fin s, (x i) ^ ((j : ℕ) + 1)

/-- Number of `s`-tuples in `A^s` with power-sum vector equal to `v`. -/
def vmvtRepCount (s k : ℕ) (A : Finset ℤ) (v : Fin k → ℤ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin s => A)).filter (fun x => powerSumVec k x = v)).card

/-- Number of pairs `(x, y) ∈ A^s × A^s` with equal power-sum vectors of degree `≤ k`. -/
def vmvtCountSet (s k : ℕ) (A : Finset ℤ) : ℕ :=
  (((Fintype.piFinset (fun _ : Fin s => A)) ×ˢ (Fintype.piFinset (fun _ : Fin s => A))).filter
    (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card

/-- Classical Vinogradov mean value count `J_{s, k}(P)` on `{1, ..., P}`. -/
def vmvtCount (s k P : ℕ) : ℕ :=
  vmvtCountSet s k (Finset.Icc (1 : ℤ) (P : ℤ))

/-- Number of pairs `(x, y) ∈ [1, P]^s × [1, P]^s` with `powerSumVec k x - powerSumVec k y = v`. -/
def vmvtDiffCount (s k P : ℕ) (v : Fin k → ℤ) : ℕ :=
  (((Fintype.piFinset (fun _ : Fin s => Finset.Icc (1 : ℤ) (P : ℤ))) ×ˢ
      (Fintype.piFinset (fun _ : Fin s => Finset.Icc (1 : ℤ) (P : ℤ)))).filter
    (fun xy => (fun j => powerSumVec k xy.1 j - powerSumVec k xy.2 j) = v)).card

/-- Explicit finite box containing all difference vectors `powerSumVec k x - powerSumVec k y`
for `x, y ∈ [1, P]^s`. -/
def vmvtDiffBox (s k P : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset (fun j : Fin k =>
    Finset.Icc (-((s : ℤ) * (P : ℤ) ^ ((j : ℕ) + 1))) ((s : ℤ) * (P : ℤ) ^ ((j : ℕ) + 1)))

lemma powerSumVec_mem_Icc_of_mem_Icc {s k P : ℕ}
    {x : Fin s → ℤ} (hx : x ∈ Fintype.piFinset (fun _ : Fin s => Finset.Icc (1 : ℤ) (P : ℤ)))
    (j : Fin k) :
    0 ≤ powerSumVec k x j ∧ powerSumVec k x j ≤ (s : ℤ) * (P : ℤ) ^ ((j : ℕ) + 1) := by
  have hx' : ∀ i : Fin s, 1 ≤ x i ∧ x i ≤ (P : ℤ) := fun i =>
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  constructor
  · refine Finset.sum_nonneg fun i _ => pow_nonneg (by linarith [(hx' i).1]) _
  · calc powerSumVec k x j
        = ∑ i : Fin s, (x i) ^ ((j : ℕ) + 1) := rfl
      _ ≤ ∑ _i : Fin s, (P : ℤ) ^ ((j : ℕ) + 1) :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith [(hx' i).1]) (hx' i).2 _
      _ = (s : ℤ) * (P : ℤ) ^ ((j : ℕ) + 1) := by simp

lemma powerSumVec_sub_mem_vmvtDiffBox {s k P : ℕ}
    {x y : Fin s → ℤ}
    (hx : x ∈ Fintype.piFinset (fun _ : Fin s => Finset.Icc (1 : ℤ) (P : ℤ)))
    (hy : y ∈ Fintype.piFinset (fun _ : Fin s => Finset.Icc (1 : ℤ) (P : ℤ))) :
    (fun j => powerSumVec k x j - powerSumVec k y j) ∈ vmvtDiffBox s k P := by
  rw [vmvtDiffBox, Fintype.mem_piFinset]
  intro j
  have h1 := powerSumVec_mem_Icc_of_mem_Icc hx j
  have h2 := powerSumVec_mem_Icc_of_mem_Icc hy j
  rw [Finset.mem_Icc]
  constructor <;> linarith

/-- Representation-count decomposition of `vmvtCountSet`. -/
lemma vmvtCountSet_eq_sum_sq (s k : ℕ) (A : Finset ℤ) {S : Finset (Fin k → ℤ)}
    (hS : ∀ x ∈ Fintype.piFinset (fun _ : Fin s => A), powerSumVec k x ∈ S) :
    vmvtCountSet s k A = ∑ v ∈ S, (vmvtRepCount s k A v) ^ 2 := by
  set T := Fintype.piFinset (fun _ : Fin s => A)
  have hpart : ((T ×ˢ T).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card =
      ∑ v ∈ S, ((T.filter (fun x => powerSumVec k x = v)) ×ˢ
        (T.filter (fun y => powerSumVec k y = v))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        exact ⟨powerSumVec k x, hS x hx, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
      · rintro ⟨v, _, ⟨hx, hxv⟩, ⟨hy, hyv⟩⟩
        exact ⟨⟨hx, hy⟩, hxv.trans hyv.symm⟩
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  rw [vmvtCountSet, hpart]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.card_product, sq, vmvtRepCount]

/-- Cauchy–Schwarz bound for arbitrary finite `A : Finset ℤ`: every difference count on `A^s`
is at most the diagonal count `vmvtCountSet s k A`. -/
lemma vmvtDiffCountSet_le_vmvtCountSet (s k : ℕ) (A : Finset ℤ) (v : Fin k → ℤ) :
    (((Fintype.piFinset (fun _ : Fin s => A)) ×ˢ (Fintype.piFinset (fun _ : Fin s => A))).filter
      (fun xy => (fun j => powerSumVec k xy.1 j - powerSumVec k xy.2 j) = v)).card ≤
      vmvtCountSet s k A := by
  set T := Fintype.piFinset (fun _ : Fin s => A)
  set S₀ := T.image (powerSumVec k)
  set S := S₀ ∪ S₀.image (fun u j => u j + v j)
  have hS : ∀ x ∈ T, powerSumVec k x ∈ S := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hdiag : vmvtCountSet s k A = ∑ u ∈ S, (vmvtRepCount s k A u) ^ 2 :=
    vmvtCountSet_eq_sum_sq s k A hS
  have hdiff : (((T ×ˢ T).filter (fun xy => (fun j => powerSumVec k xy.1 j - powerSumVec k xy.2 j) = v)).card) =
      ∑ u ∈ S₀, vmvtRepCount s k A (fun j => u j + v j) * vmvtRepCount s k A u := by
    have hpart : ((T ×ˢ T).filter (fun xy => (fun j => powerSumVec k xy.1 j - powerSumVec k xy.2 j) = v)).card =
        ∑ u ∈ S₀, ((T.filter (fun x => powerSumVec k x = fun j => u j + v j)) ×ˢ
          (T.filter (fun y => powerSumVec k y = u))).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨hx, hy⟩, hsub⟩
          refine ⟨powerSumVec k y, Finset.mem_image_of_mem _ hy, ⟨hx, ?_⟩, ⟨hy, rfl⟩⟩
          funext j
          have hj := congrFun hsub j
          linarith
        · rintro ⟨u, _, ⟨hx, hxu⟩, ⟨hy, hyu⟩⟩
          refine ⟨⟨hx, hy⟩, ?_⟩
          funext j
          have h1 := congrFun hxu j
          have h2 := congrFun hyu j
          linarith
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.2.2.symm.trans h2.2.2)
    rw [hpart]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_product, vmvtRepCount, vmvtRepCount]
  have h2 : 2 * ((T ×ˢ T).filter (fun xy => (fun j => powerSumVec k xy.1 j - powerSumVec k xy.2 j) = v)).card ≤
      2 * vmvtCountSet s k A := by
    rw [hdiff, hdiag]
    have hstep1 : 2 * ∑ u ∈ S₀, vmvtRepCount s k A (fun j => u j + v j) * vmvtRepCount s k A u ≤
        ∑ u ∈ S₀, ((vmvtRepCount s k A (fun j => u j + v j)) ^ 2 + (vmvtRepCount s k A u) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hsq : (0 : ℤ) ≤ ((vmvtRepCount s k A (fun j => u j + v j) : ℤ) -
          (vmvtRepCount s k A u : ℤ)) ^ 2 := sq_nonneg _
      exact_mod_cast (by nlinarith : (2 : ℤ) * ((vmvtRepCount s k A (fun j => u j + v j) : ℤ) *
          (vmvtRepCount s k A u : ℤ)) ≤
          (vmvtRepCount s k A (fun j => u j + v j) : ℤ) ^ 2 + (vmvtRepCount s k A u : ℤ) ^ 2)
    have hsum_add : ∑ u ∈ S₀, ((vmvtRepCount s k A (fun j => u j + v j)) ^ 2 + (vmvtRepCount s k A u) ^ 2) =
        (∑ u ∈ S₀, (vmvtRepCount s k A (fun j => u j + v j)) ^ 2) +
        (∑ u ∈ S₀, (vmvtRepCount s k A u) ^ 2) := Finset.sum_add_distrib
    have hshift : ∑ u ∈ S₀, (vmvtRepCount s k A (fun j => u j + v j)) ^ 2 ≤
        ∑ w ∈ S, (vmvtRepCount s k A w) ^ 2 := by
      have hinj : Function.Injective (fun u : Fin k → ℤ => fun j => u j + v j) := by
        intro u₁ u₂ h
        funext j
        have hj := congrFun h j
        linarith
      rw [← Finset.sum_image (f := fun w => (vmvtRepCount s k A w) ^ 2)
        (g := fun u => fun j => u j + v j) (fun a _ b _ h => hinj h)]
      exact Finset.sum_le_sum_of_subset Finset.subset_union_right
    have hbase : ∑ u ∈ S₀, (vmvtRepCount s k A u) ^ 2 ≤ ∑ w ∈ S, (vmvtRepCount s k A w) ^ 2 :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    omega
  omega

/-- Cauchy–Schwarz bound: every difference count `vmvtDiffCount s k P v` is at most
the diagonal count `vmvtCount s k P`. -/
lemma vmvtDiffCount_le_vmvtCount (s k P : ℕ) (v : Fin k → ℤ) :
    vmvtDiffCount s k P v ≤ vmvtCount s k P :=
  vmvtDiffCountSet_le_vmvtCountSet s k (Finset.Icc (1 : ℤ) (P : ℤ)) v

/-- The sum of `vmvtDiffCount s k P v` over `vmvtDiffBox s k P` equals `P ^ (2 * s)`. -/
lemma sum_vmvtDiffCount (s k P : ℕ) :
    ∑ v ∈ vmvtDiffBox s k P, vmvtDiffCount s k P v = P ^ (2 * s) := by
  set A := Finset.Icc (1 : ℤ) (P : ℤ)
  set T := Fintype.piFinset (fun _ : Fin s => A)
  have hbi : ∑ v ∈ vmvtDiffBox s k P, vmvtDiffCount s k P v = (T ×ˢ T).card := by
    unfold vmvtDiffCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨_, _, hxy, _⟩; exact hxy
      · intro ⟨hx, hy⟩
        exact ⟨_, powerSumVec_sub_mem_vmvtDiffBox hx hy, ⟨hx, hy⟩, rfl⟩
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro xy h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hbi, Finset.card_product, Fintype.card_piFinset_const]
  have hAcard : A.card = P := by
    dsimp only [A]
    rw [Int.card_Icc]
    omega
  rw [hAcard, ← pow_add, two_mul]

/-- Power sums of degree `≤ k` are preserved under simultaneous translation by `h : ℤ`. -/
lemma powerSumVec_add_eq_iff {s k : ℕ} {x y : Fin s → ℤ} (h : ℤ) :
    powerSumVec k (fun i => x i + h) = powerSumVec k (fun i => y i + h) ↔
      powerSumVec k x = powerSumVec k y := by
  have hfwd : ∀ (a b : Fin s → ℤ) (c : ℤ),
      powerSumVec k a = powerSumVec k b →
      powerSumVec k (fun i => a i + c) = powerSumVec k (fun i => b i + c) := by
    intro a b c hab
    funext j
    dsimp only [powerSumVec]
    simp_rw [add_pow]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp_rw [mul_assoc, ← Finset.sum_mul]
    congr 1
    rcases m with _ | m'
    · simp
    · have hm' : m' < k := by
        have hle := Finset.mem_range.mp hm
        omega
      have heq := congrFun hab ⟨m', hm'⟩
      simpa [powerSumVec] using heq
  refine ⟨fun heq => ?_, hfwd x y h⟩
  have hback := hfwd (fun i => x i + h) (fun i => y i + h) (-h) heq
  simpa [add_neg_cancel_right] using hback

/-- Translation invariance of `vmvtCountSet`. -/
lemma vmvtCountSet_image_add (s k : ℕ) (A : Finset ℤ) (h : ℤ) :
    vmvtCountSet s k (A.image (· + h)) = vmvtCountSet s k A := by
  unfold vmvtCountSet
  refine Finset.card_bij (fun xy _ => (fun i => xy.1 i - h, fun i => xy.2 i - h)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_image] at hxy ⊢
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · rcases hxy.1.1 i with ⟨a, ha, hai⟩
      rwa [← hai, add_sub_cancel_right]
    · rcases hxy.1.2 i with ⟨a, ha, hai⟩
      rwa [← hai, add_sub_cancel_right]
    · have h1 := (powerSumVec_add_eq_iff (k := k) (-h)).mpr hxy.2
      simpa [sub_eq_add_neg] using h1
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    ext i
    · have := congrFun heq.1 i; linarith
    · have := congrFun heq.2 i; linarith
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_image] at hxy ⊢
    refine ⟨(fun i => x i + h, fun i => y i + h), ⟨⟨fun i => ⟨x i, hxy.1.1 i, rfl⟩,
      fun i => ⟨y i, hxy.1.2 i, rfl⟩⟩, (powerSumVec_add_eq_iff h).mpr hxy.2⟩, ?_⟩
    ext i <;> simp

/-- Power sums of degree `≤ k` are preserved under simultaneous scaling by `d ≠ 0`. -/
lemma powerSumVec_mul_eq_iff {s k : ℕ} {x y : Fin s → ℤ} {d : ℤ} (hd : d ≠ 0) :
    powerSumVec k (fun i => x i * d) = powerSumVec k (fun i => y i * d) ↔
      powerSumVec k x = powerSumVec k y := by
  constructor
  · intro h
    funext j
    have hj := congrFun h j
    dsimp only [powerSumVec] at hj ⊢
    simp_rw [mul_pow, ← Finset.sum_mul] at hj
    exact mul_right_cancel₀ (pow_ne_zero _ hd) hj
  · intro h
    funext j
    have hj := congrFun h j
    dsimp only [powerSumVec] at hj ⊢
    simp_rw [mul_pow, ← Finset.sum_mul]
    rw [hj]

/-- Scaling invariance of `vmvtCountSet` for `d ≠ 0`. -/
lemma vmvtCountSet_image_mul (s k : ℕ) (A : Finset ℤ) {d : ℤ} (hd : d ≠ 0) :
    vmvtCountSet s k (A.image (· * d)) = vmvtCountSet s k A := by
  unfold vmvtCountSet
  refine Finset.card_bij (fun xy _ => (fun i => xy.1 i / d, fun i => xy.2 i / d)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_image] at hxy ⊢
    have hmul1 : (fun i => (x i / d) * d) = x := by
      funext i; rcases hxy.1.1 i with ⟨a, _, ha⟩; rw [← ha, Int.mul_ediv_cancel a hd]
    have hmul2 : (fun i => (y i / d) * d) = y := by
      funext i; rcases hxy.1.2 i with ⟨a, _, ha⟩; rw [← ha, Int.mul_ediv_cancel a hd]
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · rcases hxy.1.1 i with ⟨a, ha, hai⟩; rwa [← hai, Int.mul_ediv_cancel a hd]
    · rcases hxy.1.2 i with ⟨a, ha, hai⟩; rwa [← hai, Int.mul_ediv_cancel a hd]
    · exact (powerSumVec_mul_eq_iff hd).mp (by rw [hmul1, hmul2]; exact hxy.2)
  · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_image] at h1 h2
    simp only [Prod.mk.injEq] at heq
    ext i
    · dsimp only
      rcases h1.1.1 i with ⟨a₁, _, ha₁⟩
      rcases h2.1.1 i with ⟨a₂, _, ha₂⟩
      have hi := congrFun heq.1 i
      rw [← ha₁, ← ha₂, Int.mul_ediv_cancel a₁ hd, Int.mul_ediv_cancel a₂ hd] at hi
      rw [← ha₁, ← ha₂, hi]
    · dsimp only
      rcases h1.1.2 i with ⟨a₁, _, ha₁⟩
      rcases h2.1.2 i with ⟨a₂, _, ha₂⟩
      have hi := congrFun heq.2 i
      rw [← ha₁, ← ha₂, Int.mul_ediv_cancel a₁ hd, Int.mul_ediv_cancel a₂ hd] at hi
      rw [← ha₁, ← ha₂, hi]
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_image] at hxy ⊢
    refine ⟨(fun i => x i * d, fun i => y i * d), ⟨⟨fun i => ⟨x i, hxy.1.1 i, rfl⟩,
      fun i => ⟨y i, hxy.1.2 i, rfl⟩⟩, (powerSumVec_mul_eq_iff hd).mpr hxy.2⟩, ?_⟩
    ext i <;> exact Int.mul_ediv_cancel _ hd

/-- Monotonicity of `vmvtCountSet` in the ambient set `A`. -/
lemma vmvtCountSet_mono (s k : ℕ) {A B : Finset ℤ} (hAB : A ⊆ B) :
    vmvtCountSet s k A ≤ vmvtCountSet s k B := by
  unfold vmvtCountSet
  refine Finset.card_le_card fun xy hxy => ?_
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hxy ⊢
  exact ⟨⟨fun i => hAB (hxy.1.1 i), fun i => hAB (hxy.1.2 i)⟩, hxy.2⟩

/-- Monotonicity of `vmvtCount` in `P`. -/
lemma vmvtCount_mono (s k : ℕ) {P Q : ℕ} (hPQ : P ≤ Q) :
    vmvtCount s k P ≤ vmvtCount s k Q :=
  vmvtCountSet_mono s k (Finset.Icc_subset_Icc_right (by exact_mod_cast hPQ))

/-- Trivial upper bound `vmvtCountSet s k A ≤ A.card ^ (2 * s)`. -/
lemma vmvtCountSet_le_pow (s k : ℕ) (A : Finset ℤ) :
    vmvtCountSet s k A ≤ A.card ^ (2 * s) := by
  unfold vmvtCountSet
  calc ((Fintype.piFinset (fun _ : Fin s => A) ×ˢ Fintype.piFinset (fun _ : Fin s => A)).filter _).card
      ≤ (Fintype.piFinset (fun _ : Fin s => A) ×ˢ Fintype.piFinset (fun _ : Fin s => A)).card :=
        Finset.card_filter_le _ _
    _ = A.card ^ s * A.card ^ s := by rw [Finset.card_product, Fintype.card_piFinset_const]
    _ = A.card ^ (2 * s) := by rw [← pow_add, two_mul]

/-- Trivial upper bound `vmvtCount s k P ≤ P ^ (2 * s)`. -/
lemma vmvtCount_le_pow (s k P : ℕ) : vmvtCount s k P ≤ P ^ (2 * s) := by
  have h := vmvtCountSet_le_pow s k (Finset.Icc (1 : ℤ) (P : ℤ))
  have hc : (Finset.Icc (1 : ℤ) (P : ℤ)).card = P := by rw [Int.card_Icc]; omega
  rwa [hc] at h

/-- Any residue progression `{x ∈ [1, P] | x ≡ a (mod p)}` has `vmvtCountSet ≤ vmvtCount (P / p + 1)`. -/
lemma vmvtCountSet_residue_class_le (s k P p : ℕ) (hp : 0 < p) (a : ZMod p) :
    vmvtCountSet s k ((Finset.Icc (1 : ℤ) (P : ℤ)).filter (fun x => (x : ZMod p) = a)) ≤
      vmvtCount s k (P / p + 1) := by
  set B : Finset ℤ := (Finset.Icc (1 : ℤ) (P : ℤ)).filter (fun x : ℤ => (x : ZMod p) = a)
  set r : ℤ := (a.val : ℤ)
  have hr_ge : 0 ≤ r := Int.natCast_nonneg _
  have hr_lt : r < (p : ℤ) := by
    have : NeZero p := ⟨hp.ne'⟩
    dsimp only [r]
    exact_mod_cast ZMod.val_lt a
  -- Map `B` into `((Icc 1 (P / p + 1)).image (· * p)).image (· + (r - p))`
  have hsub : B ⊆ ((Finset.Icc (1 : ℤ) ((P / p + 1 : ℕ) : ℤ)).image (· * (p : ℤ))).image
      (· + (r - (p : ℤ))) := by
    intro x hx
    simp only [B, Finset.mem_filter, Finset.mem_Icc] at hx
    have : NeZero p := ⟨hp.ne'⟩
    have hdvd : (p : ℤ) ∣ (x - r) := by
      have hcast : ((x - r : ℤ) : ZMod p) = 0 := by
        simp [hx.2, r]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x - r) p).mp hcast
    rcases hdvd with ⟨q, hq⟩
    have hx_eq : x = (q + 1) * (p : ℤ) + (r - (p : ℤ)) := by linarith
    have hq_nonneg : 0 ≤ q := by nlinarith
    have hq_le : q ≤ ((P / p : ℕ) : ℤ) := by
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
      have hqp : (p : ℤ) * q ≤ (P : ℤ) := by linarith
      have hdiv : q ≤ (P : ℤ) / (p : ℤ) := (Int.le_ediv_iff_mul_le hp_pos).mpr (by linarith)
      rwa [← Int.natCast_ediv] at hdiv
    rw [Finset.mem_image]
    refine ⟨(q + 1) * (p : ℤ), Finset.mem_image.mpr ⟨q + 1, Finset.mem_Icc.mpr ⟨by linarith, ?_⟩, rfl⟩,
      hx_eq.symm⟩
    rw [Nat.cast_add, Nat.cast_one]; linarith
  calc vmvtCountSet s k B
      ≤ vmvtCountSet s k (((Finset.Icc (1 : ℤ) ((P / p + 1 : ℕ) : ℤ)).image (· * (p : ℤ))).image
          (· + (r - (p : ℤ)))) := vmvtCountSet_mono s k hsub
    _ = vmvtCountSet s k ((Finset.Icc (1 : ℤ) ((P / p + 1 : ℕ) : ℤ)).image (· * (p : ℤ))) :=
        vmvtCountSet_image_add s k _ _
    _ = vmvtCount s k (P / p + 1) :=
        vmvtCountSet_image_mul s k _ (by exact_mod_cast hp.ne')

/-! ### Finite Fourier Orthogonality on `Fin k → ZMod M` -/

/-- Additive character `a ↦ exp(2π i a / M)` on `ZMod M`. -/
noncomputable def eZMod (M : ℕ) (a : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * I * (a.val : ℂ) / (M : ℂ))

lemma eZMod_add {M : ℕ} [NeZero M] (a b : ZMod M) :
    eZMod M (a + b) = eZMod M a * eZMod M b := by
  unfold eZMod
  rw [← Complex.exp_add]
  have hval : ((a + b).val : ℕ) = (a.val + b.val) % M := ZMod.val_add a b
  have hdiv := Nat.div_add_mod (a.val + b.val) M
  set q := (a.val + b.val) / M
  have hcast : ((a.val : ℂ) + (b.val : ℂ)) = (M : ℂ) * (q : ℂ) + ((a + b).val : ℂ) := by
    rw [hval]; exact_mod_cast hdiv.symm
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hdiff : 2 * ↑Real.pi * I * ((a.val : ℂ) + (b.val : ℂ)) / (M : ℂ) =
      2 * ↑Real.pi * I * ((a + b).val : ℂ) / (M : ℂ) + (q : ℂ) * (2 * ↑Real.pi * I) := by
    rw [hcast]; field_simp [hM]; ring
  rw [show 2 * ↑Real.pi * I * (a.val : ℂ) / (M : ℂ) + 2 * ↑Real.pi * I * (b.val : ℂ) / (M : ℂ) =
      2 * ↑Real.pi * I * ((a.val : ℂ) + (b.val : ℂ)) / (M : ℂ) by ring, hdiff,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma eZMod_zero (M : ℕ) : eZMod M 0 = 1 := by
  unfold eZMod; simp

lemma eZMod_finset_sum {ι : Type*} [DecidableEq ι] {M : ℕ} [NeZero M]
    (t : Finset ι) (g : ι → ZMod M) :
    eZMod M (∑ i ∈ t, g i) = ∏ i ∈ t, eZMod M (g i) := by
  induction t using Finset.induction_on with
  | empty => simp [eZMod_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eZMod_add, ih]

lemma eZMod_neg {M : ℕ} [NeZero M] (a : ZMod M) :
    eZMod M (-a) = starRingEnd ℂ (eZMod M a) := by
  unfold eZMod
  rw [← Complex.exp_conj]
  have hnorm : Complex.exp (2 * ↑Real.pi * I * ((-a).val : ℂ) / (M : ℂ)) *
      Complex.exp (2 * ↑Real.pi * I * (a.val : ℂ) / (M : ℂ)) = 1 := by
    change eZMod M (-a) * eZMod M a = 1
    rw [← eZMod_add, neg_add_cancel, eZMod_zero]
  have hconj : Complex.exp (starRingEnd ℂ (2 * ↑Real.pi * I * (a.val : ℂ) / (M : ℂ))) *
      Complex.exp (2 * ↑Real.pi * I * (a.val : ℂ) / (M : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hsum : starRingEnd ℂ (2 * ↑Real.pi * I * (a.val : ℂ) / (M : ℂ)) +
        2 * ↑Real.pi * I * (a.val : ℂ) / (M : ℂ) = 0 := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    rw [hsum, Complex.exp_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hnorm.trans hconj.symm)

lemma eZMod_natMul {M : ℕ} [NeZero M] (n : ℕ) (a : ZMod M) :
    eZMod M ((n : ZMod M) * a) = (eZMod M a) ^ n := by
  induction n with
  | zero => simp [eZMod_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eZMod_add, ih, pow_succ]

lemma norm_eZMod (M : ℕ) (a : ZMod M) : ‖eZMod M a‖ = 1 := by
  unfold eZMod
  rw [show 2 * ↑Real.pi * I * (a.val : ℂ) / (M : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- 1D finite Fourier orthogonality on `ZMod M`. -/
lemma sum_eZMod_mul_eq_ite {M : ℕ} [NeZero M] (b : ZMod M) :
    ∑ a : ZMod M, eZMod M (a * b) = if b = 0 then (M : ℂ) else 0 := by
  by_cases hb : b = 0
  · subst hb
    simp [eZMod_zero, ZMod.card]
  · simp only [hb, ↓reduceIte]
    have hne1 : eZMod M b ≠ 1 := by
      unfold eZMod
      intro h1
      rw [show 2 * ↑Real.pi * I * (b.val : ℂ) / (M : ℂ) =
          ((b.val : ℂ) / (M : ℂ)) * (2 * ↑Real.pi * I) by ring] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2pi : (2 : ℂ) * ↑Real.pi * I ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hq : (b.val : ℂ) / (M : ℂ) = (n : ℂ) := mul_right_cancel₀ h2pi hn
      have hqR : (b.val : ℝ) / (M : ℝ) = (n : ℝ) := by
        have hre := congrArg Complex.re hq
        rw [← Complex.ofReal_natCast b.val, ← Complex.ofReal_natCast M, ← Complex.ofReal_div,
          ← Complex.ofReal_intCast] at hre
        simpa using hre
      have hpos : 0 < b.val := Nat.pos_of_ne_zero fun h0 => hb ((ZMod.val_eq_zero b).mp h0)
      have hlt : b.val < M := ZMod.val_lt b
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
      have hgt0 : (0 : ℝ) < (n : ℝ) := by rw [← hqR]; positivity
      have hlt1 : (n : ℝ) < 1 := by rw [← hqR, div_lt_one hMpos]; exact_mod_cast hlt
      have hn0 : 0 < n := by exact_mod_cast hgt0
      have hn1 : n < 1 := by exact_mod_cast hlt1
      omega
    have hshift : eZMod M b * (∑ a : ZMod M, eZMod M (a * b)) = ∑ a : ZMod M, eZMod M (a * b) := by
      rw [Finset.mul_sum]
      calc ∑ a : ZMod M, eZMod M b * eZMod M (a * b)
          = ∑ a : ZMod M, eZMod M ((a + 1) * b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [add_mul, one_mul, eZMod_add, mul_comm]
        _ = ∑ a : ZMod M, eZMod M (a * b) :=
            Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ fun _ => rfl
    have hzero : (eZMod M b - 1) * (∑ a : ZMod M, eZMod M (a * b)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1)

/-- `k`-dimensional finite Fourier orthogonality on `Fin k → ZMod M`. -/
lemma sum_vec_eZMod_eq_ite {M k : ℕ} [NeZero M] (v : Fin k → ZMod M) :
    ∑ α : Fin k → ZMod M, ∏ j : Fin k, eZMod M (α j * v j) =
      if v = 0 then (M : ℂ) ^ k else 0 := by
  have hfact : ∑ α : Fin k → ZMod M, ∏ j : Fin k, eZMod M (α j * v j) =
      ∏ j : Fin k, ∑ a : ZMod M, eZMod M (a * v j) :=
    (Fintype.prod_sum (fun j a => eZMod M (a * v j))).symm
  rw [hfact]
  simp_rw [sum_eZMod_mul_eq_ite]
  by_cases hv : v = 0
  · subst hv
    simp
  · simp only [hv, ↓reduceIte]
    have hex : ∃ j : Fin k, v j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- **General finite Fourier Parseval identity** for coincidence counts of `φ : β → Fin k → ℤ`
whenever all pairwise coordinate differences have absolute value `< M`. -/
theorem finite_fourier_sum_sq {β : Type*} [DecidableEq β] {k M : ℕ} [NeZero M]
    (T : Finset β) (φ : β → Fin k → ℤ)
    (hM : ∀ x ∈ T, ∀ y ∈ T, ∀ j : Fin k, |φ x j - φ y j| < (M : ℤ)) :
    (((T ×ˢ T).filter (fun xy => φ xy.1 = φ xy.2)).card : ℝ) =
      (1 / (M : ℝ) ^ k) * ∑ α : Fin k → ZMod M,
        ‖∑ x ∈ T, ∏ j : Fin k, eZMod M (α j * (φ x j : ZMod M))‖ ^ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) k
  suffices hC : (((T ×ˢ T).filter (fun xy => φ xy.1 = φ xy.2)).card : ℂ) * (M : ℂ) ^ k =
      ∑ α : Fin k → ZMod M,
        (((‖∑ x ∈ T, ∏ j : Fin k, eZMod M (α j * (φ x j : ZMod M))‖ ^ 2 : ℝ) : ℂ)) by
    have hR : (((T ×ˢ T).filter (fun xy => φ xy.1 = φ xy.2)).card : ℝ) * (M : ℝ) ^ k =
        ∑ α : Fin k → ZMod M,
          ‖∑ x ∈ T, ∏ j : Fin k, eZMod M (α j * (φ x j : ZMod M))‖ ^ 2 := by
      have hre := congrArg Complex.re hC
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast M, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_sum] at hre
      simpa only [Complex.ofReal_re] using hre
    rw [eq_comm, one_div_mul_eq_div, div_eq_iff hMpos.ne']
    exact hR.symm
  have hexpand : ∀ α : Fin k → ZMod M,
      ((‖∑ x ∈ T, ∏ j : Fin k, eZMod M (α j * (φ x j : ZMod M))‖ ^ 2 : ℝ) : ℂ) =
      ∑ xy ∈ T ×ˢ T, ∏ j : Fin k, eZMod M (α j * ((φ xy.1 j - φ xy.2 j : ℤ) : ZMod M)) := by
    intro α
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← eZMod_neg, ← eZMod_add]
    congr 1; push_cast; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hinner : ∀ xy ∈ T ×ˢ T,
      ∑ α : Fin k → ZMod M, ∏ j : Fin k, eZMod M (α j * ((φ xy.1 j - φ xy.2 j : ℤ) : ZMod M)) =
      if φ xy.1 = φ xy.2 then (M : ℂ) ^ k else 0 := by
    intro ⟨x, y⟩ hxy
    rw [Finset.mem_product] at hxy
    rw [sum_vec_eZMod_eq_ite]
    have hiff : (fun j : Fin k => ((φ x j - φ y j : ℤ) : ZMod M)) = 0 ↔ φ x = φ y := by
      constructor
      · intro h0
        funext j
        have hj : ((φ x j - φ y j : ℤ) : ZMod M) = 0 := congrFun h0 j
        have hdvd : (M : ℤ) ∣ (φ x j - φ y j) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hj
        have hlt := hM x hxy.1 y hxy.2 j
        have hzero : φ x j - φ y j = 0 := by
          rcases hdvd with ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            have habs : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
            have hmul : (M : ℤ) ≤ |(M : ℤ) * q| := by
              rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg M)]
              nlinarith
            rw [← hq] at hmul
            linarith
          rw [hq, hq0, mul_zero]
        linarith
      · intro heq
        funext j
        simp [heq]
    exact if_congr hiff rfl rfl
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]

/-- Real Jensen/Hölder power bound for nonnegative sums:
`(∑ a ∈ s, f a) ^ n ≤ s.card ^ (n - 1) * ∑ a ∈ s, (f a) ^ n` for `1 ≤ n`. -/
lemma real_pow_sum_le_card_mul_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) {n : ℕ} (hn : 1 ≤ n) :
    (∑ a ∈ s, f a) ^ n ≤ (s.card : ℝ) ^ (n - 1) * ∑ a ∈ s, (f a) ^ n := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := s) (f := f) (p := (n : ℝ))
    (by exact_mod_cast hn) hf
  rw [Real.rpow_natCast, show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
    Real.rpow_natCast] at h
  simpa only [Real.rpow_natCast] using h

/-- Hölder / Jensen power bound for complex finite sums:
`‖∑ a ∈ s, f a‖ ^ n ≤ s.card ^ (n - 1) * ∑ a ∈ s, ‖f a‖ ^ n` for `1 ≤ n`. -/
lemma norm_sum_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ a ∈ s, f a‖ ^ n ≤ (s.card : ℝ) ^ (n - 1) * ∑ a ∈ s, ‖f a‖ ^ n :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) n).trans
    (real_pow_sum_le_card_mul_sum_pow s (fun a => ‖f a‖) (fun a _ => norm_nonneg (f a)) hn)

/-- Real Cauchy–Schwarz for nonnegative sums: `(∑ a ∈ s, f a)^2 ≤ s.card * ∑ a ∈ s, (f a)^2`. -/
lemma real_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
  simpa using real_pow_sum_le_card_mul_sum_pow s f hf (by norm_num : 1 ≤ 2)

/-- Elementary product-to-power-sum bound: for `u : Fin m → ℝ` with `u i ≥ 0` and `1 ≤ m`,
`∏ i : Fin m, u i ≤ ∑ i : Fin m, (u i) ^ m`. -/
lemma prod_le_sum_pow {m : ℕ} (hm : 1 ≤ m) {u : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ∏ i : Fin m, u i ≤ ∑ i : Fin m, (u i) ^ m := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ u hne
  have hprod : ∏ i : Fin m, u i ≤ (u i₀) ^ m := by
    have hle_all : ∀ s : Finset (Fin m), ∏ i ∈ s, u i ≤ ∏ _i ∈ s, u i₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hmax a (Finset.mem_univ a)) ih
          (Finset.prod_nonneg fun i _ => hu i) (hu i₀)
    simpa using hle_all Finset.univ
  exact hprod.trans (Finset.single_le_sum (fun i _ => pow_nonneg (hu i) m) (Finset.mem_univ i₀))

/-- Product-of-sums identity over `Fintype.piFinset` on `Fin m`. -/
lemma piFinset_sum_prod_fin {α R : Type*} [DecidableEq α] [CommSemiring R] :
    ∀ {m : ℕ} (B : Fin m → Finset α) (g : Fin m → α → R),
      ∑ u ∈ Fintype.piFinset B, ∏ i : Fin m, g i (u i) =
        ∏ i : Fin m, ∑ z ∈ B i, g i z := by
  intro m
  induction m with
  | zero =>
    intro B g
    have hcard : (Fintype.piFinset B).card = 1 := by simp
    rw [Finset.card_eq_one] at hcard
    rcases hcard with ⟨u₀, hu₀⟩
    rw [hu₀]; simp
  | succ m ih =>
    intro B g
    rw [Fin.prod_univ_succ, ← ih (fun i => B i.succ) (fun i => g i.succ)]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product (s := B 0) (t := Fintype.piFinset (fun i : Fin m => B i.succ))
      (f := fun av => g 0 av.1 * ∏ i : Fin m, g i.succ (av.2 i))]
    refine Finset.sum_bij (fun u _ => (u 0, fun i : Fin m => u i.succ)) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Fintype.mem_piFinset] at hu
      exact Finset.mem_product.mpr ⟨hu 0, Fintype.mem_piFinset.mpr fun i => hu i.succ⟩
    · intro u₁ _ u₂ _ heq
      funext i
      exact Fin.cases (congrArg Prod.fst heq) (fun j => congrFun (congrArg Prod.snd heq) j) i
    · intro ⟨a, v⟩ hav
      rw [Finset.mem_product, Fintype.mem_piFinset] at hav
      refine ⟨Fin.cases a v, Fintype.mem_piFinset.mpr (Fin.cases hav.1 hav.2), ?_⟩
      exact Prod.ext rfl (funext fun _ => rfl)
    · intro u _
      exact Fin.prod_univ_succ (fun i => g i (u i))

/-- Non-vacuity witness for `VMVTDefs`. -/
example : vmvtCount 1 2 3 ≤ 9 := vmvtCount_le_pow 1 2 3

end BallotBessel.NonPretentious
