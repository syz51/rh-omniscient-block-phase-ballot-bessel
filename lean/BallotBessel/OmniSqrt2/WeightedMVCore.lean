/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.SteinhausParitySobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Core Weighted MV Monomial Matching & Disjoint-Shell Independence

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. **`mv_truncExp_sin_monomial_match`:**
   Polynomial-in-`B` MV matching of `(realTruncExp R (primeShellPoly P a t))² * (primeShellSinPoly P b t)^s * (primeShellPoly P c t)^m`
   to its Steinhaus expectation `E_rand P`.
2. **`mv_truncExp_sin_sobolev_bound`:**
   1D tilted truncated-exponential + sine-square Sobolev MV bound for `MidWindowBadEvents` and `WeightedMVGaussian`.
3. **`E_rand_union_mul_eq`:**
   Exact product-measure independence `E_rand (P₁ ∪ P₂) (f · g) = E_rand P₁ f * E_rand P₂ g` for disjoint `P₁, P₂`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
  (steinhausPhaseMeasure steinhausMeasure E_rand)

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma primeShellPoly_eq_trig (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (primeShellPoly P a t : ℂ) =
      ∑ p ∈ P, ((((a p / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ)) *
          Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) +
        (((a p / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ)) *
          Complex.exp (((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
  unfold primeShellPoly; push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.cos, neg_mul]; ring

private lemma steinhausShellPoly_eq_trig (P : Finset ℕ) (a : ℕ → ℝ) (θ : P → ℝ) :
    (steinhausShellPoly P a θ : ℂ) =
      ∑ p : P, ((((a p.1 / (2 * Real.sqrt (p.1 : ℝ)) : ℝ) : ℂ)) *
          Complex.exp ((θ p : ℂ) * Complex.I) +
        (((a p.1 / (2 * Real.sqrt (p.1 : ℝ)) : ℝ) : ℂ)) *
          Complex.exp (((-θ p : ℝ) : ℂ) * Complex.I)) := by
  unfold steinhausShellPoly; push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.cos, neg_mul]; ring

private lemma primeShellSinPoly_eq_trig (P : Finset ℕ) (b : ℕ → ℝ) (t : ℝ) :
    (primeShellSinPoly P b t : ℂ) =
      ∑ p ∈ P, (((((b p / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ) * (-Complex.I))) *
          Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) +
        ((((b p / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
  unfold primeShellSinPoly; push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.sin, neg_mul]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [h2I]
  ring_nf

private lemma steinhausSinPoly_eq_trig (P : Finset ℕ) (b : ℕ → ℝ) (θ : P → ℝ) :
    (steinhausSinPoly P b θ : ℂ) =
      ∑ p : P, (((((b p.1 / (2 * Real.sqrt (p.1 : ℝ)) : ℝ) : ℂ) * (-Complex.I))) *
          Complex.exp ((θ p : ℂ) * Complex.I) +
        ((((b p.1 / (2 * Real.sqrt (p.1 : ℝ)) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((-θ p : ℝ) : ℂ) * Complex.I)) := by
  unfold steinhausSinPoly; push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.sin, neg_mul]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [h2I]
  ring_nf

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]; exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma prod_fin_three_split {α : Type*} [CommMonoid α] (d s m : ℕ) (x y z : α) :
    (∏ j : Fin (d + s + m), if j.val < d then x else if j.val < d + s then y else z) =
      x ^ d * y ^ s * z ^ m := by
  have hcard1 : (Finset.univ.filter (fun j : Fin (d + s + m) => j.val < d)).card = d := by
    have hbij : Finset.univ.filter (fun j : Fin (d + s + m) => j.val < d) =
        Finset.image (fun i : Fin d => (⟨i.val, by omega⟩ : Fin (d + s + m))) Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨j.val, h⟩, rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))]; simp
  have hcard2 : (Finset.univ.filter (fun j : Fin (d + s + m) => ¬(j.val < d) ∧ j.val < d + s)).card = s := by
    have hbij : Finset.univ.filter (fun j : Fin (d + s + m) => ¬(j.val < d) ∧ j.val < d + s) =
        Finset.image (fun i : Fin s => (⟨d + i.val, by omega⟩ : Fin (d + s + m))) Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨j.val - d, by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨i, hi⟩ => by rw [← hi]; dsimp only; exact ⟨by omega, by omega⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]; simp
  have hcard3 : (Finset.univ.filter (fun j : Fin (d + s + m) => ¬(j.val < d) ∧ ¬(j.val < d + s))).card = m := by
    have hbij : Finset.univ.filter (fun j : Fin (d + s + m) => ¬(j.val < d) ∧ ¬(j.val < d + s)) =
        Finset.image (fun i : Fin m => (⟨d + s + i.val, by omega⟩ : Fin (d + s + m))) Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨j.val - (d + s), by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨i, hi⟩ => by rw [← hi]; dsimp only; exact ⟨by omega, by omega⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]; simp
  rw [Finset.prod_ite, Finset.prod_ite]
  simp only [Finset.prod_const, Finset.filter_filter, hcard1, hcard2, hcard3, mul_assoc]

/-- Polynomial bound `∑_{i=0}^R M^i / i! ≤ (R + 1) * (max 1 M)^R` (avoids `exp M` blowup when `M ~ B`). -/
theorem sum_pow_div_fact_le_poly (R : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∑ i ∈ Finset.range (R + 1), M ^ i / (Nat.factorial i : ℝ) ≤
      ((R + 1 : ℕ) : ℝ) * (max 1 M) ^ R := by
  calc ∑ i ∈ Finset.range (R + 1), M ^ i / (Nat.factorial i : ℝ)
      ≤ ∑ _i ∈ Finset.range (R + 1), (max 1 M) ^ R := Finset.sum_le_sum fun i hi => by
        have hiR : i ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hfac : (1 : ℝ) ≤ (Nat.factorial i : ℝ) := by exact_mod_cast Nat.factorial_pos i
        calc M ^ i / (Nat.factorial i : ℝ) ≤ M ^ i := div_le_self (pow_nonneg hM i) hfac
          _ ≤ (max 1 M) ^ i := pow_le_pow_left₀ hM (le_max_right _ _) i
          _ ≤ (max 1 M) ^ R := pow_le_pow_right₀ (le_max_left _ _) hiR
    _ = ((R + 1 : ℕ) : ℝ) * (max 1 M) ^ R := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma integrable_finsetSum_w {ι X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]; exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hrew : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [hrew]; exact (hf k (Finset.mem_insert_self k s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hrew : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [hrew, intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_sum_finset s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hk]

private lemma mv_cos_sin_monomial_match {P : Finset ℕ} {B d s : ℕ} {T : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hB : 1 ≤ B) (hPB : ∀ p ∈ P, p ≤ B) (hT : 0 < T)
    (a b c : ℕ → ℝ) (m : ℕ) :
    |(1 / T) * (∫ t in T..(2 * T),
        (primeShellPoly P a t) ^ d * (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m) -
      E_rand P (fun θ => (steinhausShellPoly P a θ) ^ d * (steinhausSinPoly P b θ) ^ s *
        (steinhausShellPoly P c θ) ^ m)| ≤
      (2 * (B : ℝ) ^ (d + s + m) / T) *
        (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)) ^ d *
        (∑ p ∈ P, |b p| / Real.sqrt (p : ℝ)) ^ s *
        (∑ p ∈ P, |c p| / Real.sqrt (p : ℝ)) ^ m := by
  let α : Fin (d + s + m) → ℕ → ℂ := fun j p =>
    if j.val < d then (((a p / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ))
    else if j.val < d + s then (((b p / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ)) * (-Complex.I)
    else (((c p / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ))
  let β : Fin (d + s + m) → ℕ → ℂ := fun j p =>
    if j.val < d then (((a p / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ))
    else if j.val < d + s then (((b p / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ)) * Complex.I
    else (((c p / (2 * Real.sqrt (p : ℝ)) : ℝ) : ℂ))
  have hmv := mv_trig_prod_match_steinhaus hP hB hPB hT α β
  have hprod_t : ∀ t : ℝ,
      (∏ j : Fin (d + s + m), ∑ p ∈ P, (α j p * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) +
        β j p * Complex.exp (((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I))) =
      (((primeShellPoly P a t) ^ d * (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m : ℝ) : ℂ) := fun t => by
    have hfac : ∀ j : Fin (d + s + m),
        (∑ p ∈ P, (α j p * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) +
          β j p * Complex.exp (((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I))) =
        if j.val < d then (primeShellPoly P a t : ℂ)
        else if j.val < d + s then (primeShellSinPoly P b t : ℂ)
        else (primeShellPoly P c t : ℂ) := fun j => by
      dsimp only [α, β]
      by_cases h1 : j.val < d
      · simp only [h1, ↓reduceIte]; exact (primeShellPoly_eq_trig P a t).symm
      · by_cases h2 : j.val < d + s
        · simp only [h1, h2, ↓reduceIte]; exact (primeShellSinPoly_eq_trig P b t).symm
        · simp only [h1, h2, ↓reduceIte]; exact (primeShellPoly_eq_trig P c t).symm
    simp_rw [hfac]; rw [prod_fin_three_split]; push_cast; rfl
  have hprod_θ : ∀ θ : P → ℝ,
      (∏ j : Fin (d + s + m), ∑ p : P, (α j p.1 * Complex.exp ((θ p : ℂ) * Complex.I) +
        β j p.1 * Complex.exp (((-θ p : ℝ) : ℂ) * Complex.I))) =
      (((steinhausShellPoly P a θ) ^ d * (steinhausSinPoly P b θ) ^ s * (steinhausShellPoly P c θ) ^ m : ℝ) : ℂ) := fun θ => by
    have hfac : ∀ j : Fin (d + s + m),
        (∑ p : P, (α j p.1 * Complex.exp ((θ p : ℂ) * Complex.I) +
          β j p.1 * Complex.exp (((-θ p : ℝ) : ℂ) * Complex.I))) =
        if j.val < d then (steinhausShellPoly P a θ : ℂ)
        else if j.val < d + s then (steinhausSinPoly P b θ : ℂ)
        else (steinhausShellPoly P c θ : ℂ) := fun j => by
      dsimp only [α, β]
      by_cases h1 : j.val < d
      · simp only [h1, ↓reduceIte]; exact (steinhausShellPoly_eq_trig P a θ).symm
      · by_cases h2 : j.val < d + s
        · simp only [h1, h2, ↓reduceIte]; exact (steinhausSinPoly_eq_trig P b θ).symm
        · simp only [h1, h2, ↓reduceIte]; exact (steinhausShellPoly_eq_trig P c θ).symm
    simp_rw [hfac]; rw [prod_fin_three_split]; push_cast; rfl
  simp_rw [hprod_t, hprod_θ] at hmv
  have hInt_θ : (∫ θ, (((steinhausShellPoly P a θ) ^ d * (steinhausSinPoly P b θ) ^ s *
      (steinhausShellPoly P c θ) ^ m : ℝ) : ℂ) ∂(steinhausMeasure P)) =
      (((∫ θ, (steinhausShellPoly P a θ) ^ d * (steinhausSinPoly P b θ) ^ s *
      (steinhausShellPoly P c θ) ^ m ∂(steinhausMeasure P) : ℝ) : ℂ)) :=
    integral_ofReal (f := fun θ => (steinhausShellPoly P a θ) ^ d * (steinhausSinPoly P b θ) ^ s *
      (steinhausShellPoly P c θ) ^ m)
  rw [intervalIntegral.integral_ofReal, hInt_θ] at hmv
  have hnorm_eq : ‖(1 / (T : ℂ)) * (((∫ t in T..(2 * T), (primeShellPoly P a t) ^ d *
        (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m : ℝ) : ℂ)) -
      (((∫ θ, (steinhausShellPoly P a θ) ^ d * (steinhausSinPoly P b θ) ^ s *
        (steinhausShellPoly P c θ) ^ m ∂(steinhausMeasure P) : ℝ) : ℂ))‖ =
      |(1 / T) * (∫ t in T..(2 * T), (primeShellPoly P a t) ^ d * (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m) -
        E_rand P (fun θ => (steinhausShellPoly P a θ) ^ d * (steinhausSinPoly P b θ) ^ s *
          (steinhausShellPoly P c θ) ^ m)| := by
    unfold E_rand
    have hc : (1 / (T : ℂ)) * (((∫ t in T..(2 * T), (primeShellPoly P a t) ^ d *
          (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m : ℝ) : ℂ)) -
        (((∫ θ, (steinhausShellPoly P a θ) ^ d * (steinhausSinPoly P b θ) ^ s *
          (steinhausShellPoly P c θ) ^ m ∂(steinhausMeasure P) : ℝ) : ℂ)) =
        ((((1 / T) * (∫ t in T..(2 * T), (primeShellPoly P a t) ^ d * (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m) -
          ∫ θ, (steinhausShellPoly P a θ) ^ d * (steinhausSinPoly P b θ) ^ s *
            (steinhausShellPoly P c θ) ^ m ∂(steinhausMeasure P)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq] at hmv
  have hrhs_eq : ∏ j : Fin (d + s + m), ∑ p ∈ P, (‖α j p‖ + ‖β j p‖) =
      (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)) ^ d *
      (∑ p ∈ P, |b p| / Real.sqrt (p : ℝ)) ^ s *
      (∑ p ∈ P, |c p| / Real.sqrt (p : ℝ)) ^ m := by
    have hsum_j : ∀ j : Fin (d + s + m), ∑ p ∈ P, (‖α j p‖ + ‖β j p‖) =
        if j.val < d then ∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)
        else if j.val < d + s then ∑ p ∈ P, |b p| / Real.sqrt (p : ℝ)
        else ∑ p ∈ P, |c p| / Real.sqrt (p : ℝ) := fun j => by
      dsimp only [α, β]
      by_cases h1 : j.val < d
      · simp only [h1, ↓reduceIte]; refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (Real.sqrt_nonneg _)]; ring
      · by_cases h2 : j.val < d + s
        · simp only [h1, h2, ↓reduceIte]; refine Finset.sum_congr rfl fun p _ => ?_
          simp only [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Real.sqrt_nonneg _)]; ring
        · simp only [h1, h2, ↓reduceIte]; refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    simp_rw [hsum_j]; exact prod_fin_three_split d s m _ _ _
  rw [hrhs_eq] at hmv
  linarith [show (2 * (B : ℝ) ^ (d + s + m) / T) *
      ((∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)) ^ d *
       (∑ p ∈ P, |b p| / Real.sqrt (p : ℝ)) ^ s *
       (∑ p ∈ P, |c p| / Real.sqrt (p : ℝ)) ^ m) =
      (2 * (B : ℝ) ^ (d + s + m) / T) *
       (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)) ^ d *
       (∑ p ∈ P, |b p| / Real.sqrt (p : ℝ)) ^ s *
       (∑ p ∈ P, |c p| / Real.sqrt (p : ℝ)) ^ m by ring]

set_option maxHeartbeats 400000 in
/-- **Polynomial-in-`B` Weighted Truncated-Exponential Monomial MV Match (`mv_truncExp_sin_monomial_match`):** -/
theorem mv_truncExp_sin_monomial_match {P : Finset ℕ} {B R s m : ℕ} {T : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hB : 1 ≤ B) (hPB : ∀ p ∈ P, p ≤ B) (hT : 0 < T)
    (a b c : ℕ → ℝ) :
    |(1 / T) * (∫ t in T..(2 * T),
        (realTruncExp R (primeShellPoly P a t)) ^ 2 * (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m) -
      E_rand P (fun θ => (realTruncExp R (steinhausShellPoly P a θ)) ^ 2 *
        (steinhausSinPoly P b θ) ^ s * (steinhausShellPoly P c θ) ^ m)| ≤
      (2 * (B : ℝ) ^ (2 * R + s + m) / T) *
        (((R + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ))) ^ R) ^ 2 *
        (∑ p ∈ P, |b p| / Real.sqrt (p : ℝ)) ^ s *
        (∑ p ∈ P, |c p| / Real.sqrt (p : ℝ)) ^ m := by
  set M_A : ℝ := ∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)
  set M_B : ℝ := ∑ p ∈ P, |b p| / Real.sqrt (p : ℝ)
  set M_C : ℝ := ∑ p ∈ P, |c p| / Real.sqrt (p : ℝ)
  have hMA : 0 ≤ M_A := Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hexp_t : ∀ t : ℝ, (realTruncExp R (primeShellPoly P a t)) ^ 2 * (primeShellSinPoly P b t) ^ s *
        (primeShellPoly P c t) ^ m =
      ∑ i ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R + 1),
        (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
          ((primeShellPoly P a t) ^ (i + j) * (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m) := fun t => by
    unfold realTruncExp; rw [sq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_add]; ring
  have hexp_θ : ∀ θ : P → ℝ, (realTruncExp R (steinhausShellPoly P a θ)) ^ 2 * (steinhausSinPoly P b θ) ^ s *
        (steinhausShellPoly P c θ) ^ m =
      ∑ i ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R + 1),
        (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
          ((steinhausShellPoly P a θ) ^ (i + j) * (steinhausSinPoly P b θ) ^ s * (steinhausShellPoly P c θ) ^ m) := fun θ => by
    unfold realTruncExp; rw [sq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_add]; ring
  have hcont_P : ∀ f : ℕ → ℝ, Continuous (primeShellPoly P f) := fun f =>
    continuous_sum_finset P _ fun p _ => continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hcont_S : Continuous (primeShellSinPoly P b) :=
    continuous_sum_finset P _ fun p _ => continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))
  have hcont_SP : ∀ f : ℕ → ℝ, Continuous (steinhausShellPoly P f) := fun f =>
    continuous_sum_finset Finset.univ _ fun p _ => continuous_const.mul (Real.continuous_cos.comp (continuous_apply p))
  have hcont_SS : Continuous (steinhausSinPoly P b) :=
    continuous_sum_finset Finset.univ _ fun p _ => continuous_const.mul (Real.continuous_sin.comp (continuous_apply p))
  have hint_t : ∀ i j : ℕ, IntervalIntegrable (fun t : ℝ =>
      (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
        ((primeShellPoly P a t) ^ (i + j) * (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m))
      volume T (2 * T) := fun i j =>
    (continuous_const.mul ((((hcont_P a).pow (i + j)).mul (hcont_S.pow s)).mul ((hcont_P c).pow m))).intervalIntegrable _ _
  have hint_θ : ∀ i j : ℕ, Integrable (fun θ : P → ℝ =>
      (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
        ((steinhausShellPoly P a θ) ^ (i + j) * (steinhausSinPoly P b θ) ^ s * (steinhausShellPoly P c θ) ^ m))
      (steinhausMeasure P) := fun i j => by
    have hcont : Continuous (fun θ : P → ℝ =>
        (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
          ((steinhausShellPoly P a θ) ^ (i + j) * (steinhausSinPoly P b θ) ^ s * (steinhausShellPoly P c θ) ^ m)) :=
      continuous_const.mul ((((hcont_SP a).pow (i + j)).mul (hcont_SS.pow s)).mul ((hcont_SP c).pow m))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) * (M_A ^ (i + j) * M_B ^ s * M_C ^ m))
      (Filter.Eventually.of_forall fun θ => ?_)
    have hbA : |steinhausShellPoly P a θ| ≤ M_A := (Finset.abs_sum_le_sum_abs _ _).trans (by
      rw [show M_A = ∑ p : P, |a p.1| / Real.sqrt (p.1 : ℝ) from (Finset.sum_coe_sort P _).symm]
      exact Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _))
    have hbB : |steinhausSinPoly P b θ| ≤ M_B := (Finset.abs_sum_le_sum_abs _ _).trans (by
      rw [show M_B = ∑ p : P, |b p.1| / Real.sqrt (p.1 : ℝ) from (Finset.sum_coe_sort P _).symm]
      exact Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_sin_le_one _))
    have hbC : |steinhausShellPoly P c θ| ≤ M_C := (Finset.abs_sum_le_sum_abs _ _).trans (by
      rw [show M_C = ∑ p : P, |c p.1| / Real.sqrt (p.1 : ℝ) from (Finset.sum_coe_sort P _).symm]
      exact Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hbA _)
      (pow_le_pow_left₀ (abs_nonneg _) hbB _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (abs_nonneg _) hbC _) (by positivity) (by positivity)) (by positivity)
  simp_rw [hexp_t, hexp_θ]
  unfold E_rand
  rw [intervalIntegral_sum_finset _ _ (fun i _ => intervalIntegrable_sum_finset _ _ fun j _ => hint_t i j),
    Finset.mul_sum, MeasureTheory.integral_finsetSum _ (fun i _ => integrable_finsetSum_w _ _ fun j _ => hint_θ i j),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hinner : ∀ i ∈ Finset.range (R + 1),
      |(1 / T) * (∫ t in T..(2 * T), ∑ j ∈ Finset.range (R + 1),
          (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
            ((primeShellPoly P a t) ^ (i + j) * (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m)) -
        ∫ θ, ∑ j ∈ Finset.range (R + 1),
          (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
            ((steinhausShellPoly P a θ) ^ (i + j) * (steinhausSinPoly P b θ) ^ s * (steinhausShellPoly P c θ) ^ m)
          ∂(steinhausMeasure P)| ≤
      (2 * (B : ℝ) ^ (2 * R + s + m) / T) * (M_A ^ i / (Nat.factorial i : ℝ)) *
        (∑ j ∈ Finset.range (R + 1), M_A ^ j / (Nat.factorial j : ℝ)) * M_B ^ s * M_C ^ m := fun i hi => by
    have hiR : i ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [intervalIntegral_sum_finset _ _ (fun j _ => hint_t i j), Finset.mul_sum,
      MeasureTheory.integral_finsetSum _ (fun j _ => hint_θ i j), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range (R + 1), _
        ≤ ∑ j ∈ Finset.range (R + 1), (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
            ((2 * (B : ℝ) ^ (2 * R + s + m) / T) * M_A ^ (i + j) * M_B ^ s * M_C ^ m) :=
          Finset.sum_le_sum fun j hj => by
            have hjR : j ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [intervalIntegral.integral_const_mul, integral_const_mul,
              show (1 / T) * ((1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
                (∫ t in T..(2 * T), (primeShellPoly P a t) ^ (i + j) * (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m)) -
                (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
                  (∫ θ, (steinhausShellPoly P a θ) ^ (i + j) * (steinhausSinPoly P b θ) ^ s * (steinhausShellPoly P c θ) ^ m ∂(steinhausMeasure P)) =
                (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
                  ((1 / T) * (∫ t in T..(2 * T), (primeShellPoly P a t) ^ (i + j) * (primeShellSinPoly P b t) ^ s * (primeShellPoly P c t) ^ m) -
                    E_rand P (fun θ => (steinhausShellPoly P a θ) ^ (i + j) * (steinhausSinPoly P b θ) ^ s * (steinhausShellPoly P c θ) ^ m)) by
                unfold E_rand; ring,
              abs_mul, abs_of_nonneg (by positivity)]
            have hm := mv_cos_sin_monomial_match (d := i + j) (s := s) (m := m) hP hB hPB hT a b c
            have hBp : (B : ℝ) ^ (i + j + s + m) ≤ (B : ℝ) ^ (2 * R + s + m) :=
              pow_le_pow_right₀ (by exact_mod_cast hB) (by omega)
            refine mul_le_mul_of_nonneg_left (hm.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBp (by norm_num)) hT.le)
              (pow_nonneg hMA _)) (by positivity)) (by positivity)
      _ = _ := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  calc ∑ i ∈ Finset.range (R + 1), _
      ≤ ∑ i ∈ Finset.range (R + 1), (2 * (B : ℝ) ^ (2 * R + s + m) / T) * (M_A ^ i / (Nat.factorial i : ℝ)) *
          (∑ j ∈ Finset.range (R + 1), M_A ^ j / (Nat.factorial j : ℝ)) * M_B ^ s * M_C ^ m :=
        Finset.sum_le_sum hinner
    _ = (2 * (B : ℝ) ^ (2 * R + s + m) / T) *
          (∑ i ∈ Finset.range (R + 1), M_A ^ i / (Nat.factorial i : ℝ)) ^ 2 * M_B ^ s * M_C ^ m := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    _ ≤ _ := by
        have hpoly := sum_pow_div_fact_le_poly R hMA
        have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hpoly 2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)) (by positivity)

/-- **1D Tilted Truncated-Exponential + Sine-Square MV Bound (`mv_truncExp_sin_sobolev_bound`):** -/
theorem mv_truncExp_sin_sobolev_bound {P : Finset ℕ} {B R : ℕ} {T c0 : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hB : 1 ≤ B) (hPB : ∀ p ∈ P, p ≤ B) (hT : 0 < T) (hc0 : 0 ≤ c0)
    (a b : ℕ → ℝ) :
    (1 / T) * ∫ t in T..(2 * T),
        (realTruncExp R (primeShellPoly P a t)) ^ 2 * (c0 + (primeShellSinPoly P b t) ^ 2) ≤
      (c0 + ∑ p ∈ P, (b p) ^ 2 / (p : ℝ)) * Real.exp (2 * shellVar P a) +
      (2 * (B : ℝ) ^ (2 * R + 2) / T) *
        (((R + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ))) ^ R) ^ 2 *
        (c0 + (∑ p ∈ P, |b p| / Real.sqrt (p : ℝ)) ^ 2) := by
  have hm0 := mv_truncExp_sin_monomial_match (R := R) (s := 0) (m := 0) hP hB hPB hT a b (fun _ => 0)
  have hm2 := mv_truncExp_sin_monomial_match (R := R) (s := 2) (m := 0) hP hB hPB hT a b (fun _ => 0)
  simp only [pow_zero, mul_one, add_zero] at hm0 hm2
  have hA_rand : E_rand P (fun θ => (realTruncExp R (steinhausShellPoly P a θ)) ^ 2) ≤
      Real.exp (2 * shellVar P a) := steinhaus_realTruncExp_sq_le P a R
  have hcont_reP : Continuous (fun t => realTruncExp R (primeShellPoly P a t)) :=
    continuous_sum_finset _ _ fun n _ => ((continuous_sum_finset P _ fun p _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).pow n).div_const _
  have hcont_sinP : Continuous (primeShellSinPoly P b) :=
    continuous_sum_finset P _ fun p _ => continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))
  have hA_int : Integrable (fun θ : P → ℝ => (realTruncExp R (steinhausShellPoly P a θ)) ^ 2) (steinhausMeasure P) := by
    have hcont : Continuous (fun θ : P → ℝ => (realTruncExp R (steinhausShellPoly P a θ)) ^ 2) :=
      (continuous_sum_finset _ _ fun n _ => ((continuous_sum_finset Finset.univ _ fun p _ =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_apply p))).pow n).div_const _).pow 2
    set M_A : ℝ := ∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((∑ n ∈ Finset.range (R + 1), M_A ^ n / (Nat.factorial n : ℝ)) ^ 2)
      (Filter.Eventually.of_forall fun θ => ?_)
    have hbA : |steinhausShellPoly P a θ| ≤ M_A := (Finset.abs_sum_le_sum_abs _ _).trans (by
      rw [show M_A = ∑ p : P, |a p.1| / Real.sqrt (p.1 : ℝ) from (Finset.sum_coe_sort P _).symm]
      exact Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hre : |realTruncExp R (steinhausShellPoly P a θ)| ≤
        ∑ n ∈ Finset.range (R + 1), M_A ^ n / (Nat.factorial n : ℝ) := by
      unfold realTruncExp
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => by
        rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbA n) (Nat.cast_nonneg (α := ℝ) n.factorial))
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have hA_even : ∀ (θ : P → ℝ) (p : P),
      (realTruncExp R (steinhausShellPoly P a (Function.update θ p (2 * Real.pi - θ p)))) ^ 2 =
      (realTruncExp R (steinhausShellPoly P a θ)) ^ 2 := fun θ p => by
    refine congrArg (fun x => (realTruncExp R x) ^ 2) ?_
    unfold steinhausShellPoly
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hqp : q = p
    · subst hqp; rw [Function.update_self, Real.cos_two_pi_sub]
    · rw [Function.update_of_ne hqp]
  have hAsin_rand : E_rand P (fun θ => (realTruncExp R (steinhausShellPoly P a θ)) ^ 2 *
        (steinhausSinPoly P b θ) ^ 2) ≤
      (∑ p ∈ P, (b p) ^ 2 / (p : ℝ)) * Real.exp (2 * shellVar P a) := by
    have hpar := steinhaus_cos_fn_mul_sin_poly_sq_le P (fun p => b p / Real.sqrt (p : ℝ))
      hA_int (fun _ => sq_nonneg _) hA_even
    have hsum_eq : ∑ p ∈ P, (b p / Real.sqrt (p : ℝ)) ^ 2 = ∑ p ∈ P, (b p) ^ 2 / (p : ℝ) :=
      Finset.sum_congr rfl fun p _ => by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    rw [hsum_eq] at hpar
    exact hpar.trans (mul_le_mul_of_nonneg_left hA_rand (Finset.sum_nonneg fun _ _ => by positivity))
  have hsplit : (1 / T) * ∫ t in T..(2 * T),
        (realTruncExp R (primeShellPoly P a t)) ^ 2 * (c0 + (primeShellSinPoly P b t) ^ 2) =
      c0 * ((1 / T) * ∫ t in T..(2 * T), (realTruncExp R (primeShellPoly P a t)) ^ 2) +
      (1 / T) * ∫ t in T..(2 * T), (realTruncExp R (primeShellPoly P a t)) ^ 2 * (primeShellSinPoly P b t) ^ 2 := by
    have h1 : ∀ t : ℝ, (realTruncExp R (primeShellPoly P a t)) ^ 2 * (c0 + (primeShellSinPoly P b t) ^ 2) =
        c0 * (realTruncExp R (primeShellPoly P a t)) ^ 2 +
        (realTruncExp R (primeShellPoly P a t)) ^ 2 * (primeShellSinPoly P b t) ^ 2 := fun t => by ring
    simp_rw [h1]
    have hf1 : IntervalIntegrable (fun t => c0 * (realTruncExp R (primeShellPoly P a t)) ^ 2) volume T (2 * T) :=
      (continuous_const.mul (hcont_reP.pow 2)).intervalIntegrable _ _
    have hf2 : IntervalIntegrable (fun t => (realTruncExp R (primeShellPoly P a t)) ^ 2 * (primeShellSinPoly P b t) ^ 2) volume T (2 * T) :=
      ((hcont_reP.pow 2).mul (hcont_sinP.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hf1 hf2, intervalIntegral.integral_const_mul]; ring
  rw [hsplit]
  have hB2 : (B : ℝ) ^ (2 * R) ≤ (B : ℝ) ^ (2 * R + 2) := pow_le_pow_right₀ (by exact_mod_cast hB) (by omega)
  have h0_le : (1 / T) * ∫ t in T..(2 * T), (realTruncExp R (primeShellPoly P a t)) ^ 2 ≤
      Real.exp (2 * shellVar P a) + (2 * (B : ℝ) ^ (2 * R + 2) / T) *
        (((R + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ))) ^ R) ^ 2 := by
    have hsub := (abs_le.mp hm0).2
    have hmono : (2 * (B : ℝ) ^ (2 * R) / T) *
          (((R + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ))) ^ R) ^ 2 ≤
        (2 * (B : ℝ) ^ (2 * R + 2) / T) *
          (((R + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ))) ^ R) ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB2 (by norm_num)) hT.le) (sq_nonneg _)
    linarith
  have h2_le : (1 / T) * ∫ t in T..(2 * T), (realTruncExp R (primeShellPoly P a t)) ^ 2 * (primeShellSinPoly P b t) ^ 2 ≤
      (∑ p ∈ P, (b p) ^ 2 / (p : ℝ)) * Real.exp (2 * shellVar P a) + (2 * (B : ℝ) ^ (2 * R + 2) / T) *
        (((R + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ))) ^ R) ^ 2 *
        (∑ p ∈ P, |b p| / Real.sqrt (p : ℝ)) ^ 2 := by
    linarith [(abs_le.mp hm2).2]
  have hc0_mul := mul_le_mul_of_nonneg_left h0_le hc0
  linarith

/-- **Product-Measure Independence of Disjoint Prime Shells (`E_rand_union_mul_eq`):**
`E_rand (P₁ ∪ P₂) (fun θ => f (θ|_{P₁}) * g (θ|_{P₂})) = E_rand P₁ f * E_rand P₂ g`. -/
theorem E_rand_union_mul_eq {P₁ P₂ : Finset ℕ} (hdisj : Disjoint P₁ P₂)
    {f : (P₁ → ℝ) → ℝ} {g : (P₂ → ℝ) → ℝ}
    (_hf : Integrable f (steinhausMeasure P₁)) (_hg : Integrable g (steinhausMeasure P₂)) :
    E_rand (P₁ ∪ P₂) (fun θ =>
        f (fun p => θ ⟨p.1, Finset.mem_union_left P₂ p.2⟩) *
        g (fun q => θ ⟨q.1, Finset.mem_union_right P₁ q.2⟩)) =
      E_rand P₁ f * E_rand P₂ g := by
  let e : ((P₁ → ℝ) × (P₂ → ℝ)) ≃ᵐ ((P₁ ∪ P₂ : Finset ℕ) → ℝ) :=
    { toFun := fun uv x => if hx : x.1 ∈ P₁ then uv.1 ⟨x.1, hx⟩
        else uv.2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
      invFun := fun θ => (fun p => θ ⟨p.1, Finset.mem_union_left P₂ p.2⟩,
        fun q => θ ⟨q.1, Finset.mem_union_right P₁ q.2⟩)
      left_inv := fun ⟨u, v⟩ => Prod.ext (funext fun p => by simp [p.2])
        (funext fun q => by have hq : q.1 ∉ P₁ := Finset.disjoint_right.mp hdisj q.2; simp [hq])
      right_inv := fun θ => funext fun x => by by_cases hx : x.1 ∈ P₁ <;> simp [hx]
      measurable_toFun := measurable_pi_iff.mpr fun x => by
        show Measurable (fun uv : (P₁ → ℝ) × (P₂ → ℝ) =>
          if hx : x.1 ∈ P₁ then uv.1 ⟨x.1, hx⟩ else uv.2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)
        by_cases hx : x.1 ∈ P₁
        · simp only [hx, ↓reduceDIte]
          exact (measurable_pi_apply (⟨x.1, hx⟩ : P₁)).comp measurable_fst
        · simp only [hx, ↓reduceDIte]
          exact (measurable_pi_apply (⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ : P₂)).comp measurable_snd
      measurable_invFun := Measurable.prodMk
        (measurable_pi_iff.mpr fun p => measurable_pi_apply (⟨p.1, Finset.mem_union_left P₂ p.2⟩ : (P₁ ∪ P₂ : Finset ℕ)))
        (measurable_pi_iff.mpr fun q => measurable_pi_apply (⟨q.1, Finset.mem_union_right P₁ q.2⟩ : (P₁ ∪ P₂ : Finset ℕ))) }
  have hmp : MeasurePreserving e ((steinhausMeasure P₁).prod (steinhausMeasure P₂)) (steinhausMeasure (P₁ ∪ P₂)) := by
    refine ⟨e.measurable, ?_⟩
    symm; unfold steinhausMeasure
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s =
        (Set.univ.pi (fun p : P₁ => s ⟨p.1, Finset.mem_union_left P₂ p.2⟩)) ×ˢ
        (Set.univ.pi (fun q : P₂ => s ⟨q.1, Finset.mem_union_right P₁ q.2⟩)) := by
      ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro h; refine ⟨fun p => ?_, fun q => ?_⟩
        · simpa [e, p.2] using h ⟨p.1, Finset.mem_union_left P₂ p.2⟩
        · have hq : q.1 ∉ P₁ := Finset.disjoint_right.mp hdisj q.2
          simpa [e, hq] using h ⟨q.1, Finset.mem_union_right P₁ q.2⟩
      · rintro ⟨hu, hv⟩ x
        by_cases hx : x.1 ∈ P₁
        · simpa [e, hx] using hu ⟨x.1, hx⟩
        · simpa [e, hx] using hv ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    have h1 := Finset.prod_union hdisj (f := fun n => if h : n ∈ P₁ ∪ P₂ then steinhausPhaseMeasure (s ⟨n, h⟩) else 1)
    have hl : ∏ n ∈ P₁, (if h : n ∈ P₁ ∪ P₂ then steinhausPhaseMeasure (s ⟨n, h⟩) else 1) =
        ∏ p : P₁, steinhausPhaseMeasure (s ⟨p.1, Finset.mem_union_left P₂ p.2⟩) := by
      rw [← Finset.prod_coe_sort P₁]; exact Finset.prod_congr rfl fun p _ => by simp [Finset.mem_union_left P₂ p.2]
    have hr : ∏ n ∈ P₂, (if h : n ∈ P₁ ∪ P₂ then steinhausPhaseMeasure (s ⟨n, h⟩) else 1) =
        ∏ q : P₂, steinhausPhaseMeasure (s ⟨q.1, Finset.mem_union_right P₁ q.2⟩) := by
      rw [← Finset.prod_coe_sort P₂]; exact Finset.prod_congr rfl fun q _ => by simp [Finset.mem_union_right P₁ q.2]
    have hall : ∏ n ∈ P₁ ∪ P₂, (if h : n ∈ P₁ ∪ P₂ then steinhausPhaseMeasure (s ⟨n, h⟩) else 1) =
        ∏ x : (P₁ ∪ P₂ : Finset ℕ), steinhausPhaseMeasure (s x) := by
      rw [← Finset.prod_coe_sort (P₁ ∪ P₂)]; exact Finset.prod_congr rfl fun x _ => by simp [x.2]
    rw [← hl, ← hr, ← hall]; exact h1.symm
  unfold E_rand
  have hcomp := hmp.integral_comp e.measurableEmbedding
    (fun θ : (P₁ ∪ P₂ : Finset ℕ) → ℝ =>
      f (fun p => θ ⟨p.1, Finset.mem_union_left P₂ p.2⟩) *
      g (fun q => θ ⟨q.1, Finset.mem_union_right P₁ q.2⟩))
  rw [← hcomp]
  have hsimp : (fun uv : (P₁ → ℝ) × (P₂ → ℝ) =>
      f (fun p => e uv ⟨p.1, Finset.mem_union_left P₂ p.2⟩) *
      g (fun q => e uv ⟨q.1, Finset.mem_union_right P₁ q.2⟩)) = fun uv => f uv.1 * g uv.2 := by
    ext ⟨u, v⟩; congr 1
    · congr 1; ext p; simp [e, p.2]
    · congr 1; ext q; have hq : q.1 ∉ P₁ := Finset.disjoint_right.mp hdisj q.2; simp [e, hq]
  rw [hsimp, MeasureTheory.integral_prod_mul]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `WeightedMVCore`: exercises `mv_truncExp_sin_sobolev_bound`
on `P = {2}`, `R = 1`, `c0 = 1`, `T = 10`. -/
example :
    (1 / (10 : ℝ)) * ∫ t in (10 : ℝ)..(2 * 10),
        (realTruncExp 1 (primeShellPoly {2} (fun _ => 1) t)) ^ 2 *
          (1 + (primeShellSinPoly {2} (fun _ => 1) t) ^ 2) ≤
      (1 + ∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) ^ 2 / (p : ℝ)) * Real.exp (2 * shellVar {2} (fun _ => 1)) +
      (2 * ((2 : ℕ) : ℝ) ^ (2 * 1 + 2) / 10) *
        (((1 + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ ({2} : Finset ℕ), |(1 : ℝ)| / Real.sqrt (p : ℝ))) ^ 1) ^ 2 *
        (1 + (∑ p ∈ ({2} : Finset ℕ), |(1 : ℝ)| / Real.sqrt (p : ℝ)) ^ 2) :=
  mv_truncExp_sin_sobolev_bound (fun p hp => by simp at hp; subst hp; decide) (by omega)
    (fun p hp => by simp at hp; omega) (by norm_num) zero_le_one (fun _ => 1) (fun _ => 1)

end BallotBessel.OmniSqrt2
