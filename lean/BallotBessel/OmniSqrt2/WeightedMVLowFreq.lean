/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.WeightedMVFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Weighted `K`-Dimensional MV-to-Gaussian Transfer

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Transfers `(1/T) ∫_T^{2T} A_low(t) * (c0 + (primeShellSinPoly P_all b t)²) * gaussianSmoothed σ g (Z(t)) dt`
directly to `(c0 + V_b) * exp (2 * V_low) * ∫ gaussianSmoothed σ g d(prodGaussMeasure v)`
with polynomial-in-`B` MV mismatch, Steinhaus Bessel `J₀` error, `2q`-th Taylor remainder,
and 1D-product high-frequency Gaussian tail bounds — ZERO `√K` loss!
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
  (steinhausPhaseMeasure steinhausMeasure E_rand)

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma cont_sum_finset_wl {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_sum_finset_c_wl {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_realTruncExp_wl (R : ℕ) : Continuous (realTruncExp R) :=
  cont_sum_finset_wl fun n _ => (continuous_pow n).div_const _

private lemma cont_primeShellPoly_wl (P : Finset ℕ) (a : ℕ → ℝ) :
    Continuous (primeShellPoly P a) :=
  cont_sum_finset_wl fun _ _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))

private lemma cont_primeShellSinPoly_wl (P : Finset ℕ) (a : ℕ → ℝ) :
    Continuous (primeShellSinPoly P a) :=
  cont_sum_finset_wl fun _ _ =>
    continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))

private lemma cont_steinhausShellPoly_wl (P : Finset ℕ) (a : ℕ → ℝ) :
    Continuous (steinhausShellPoly P a) :=
  cont_sum_finset_wl fun p _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_apply p))

private lemma cont_steinhausSinPoly_wl (P : Finset ℕ) (a : ℕ → ℝ) :
    Continuous (steinhausSinPoly P a) :=
  cont_sum_finset_wl fun p _ =>
    continuous_const.mul (Real.continuous_sin.comp (continuous_apply p))

private lemma integrable_sum_finset_c_wl {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]; exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset_c_wl {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_sum_finset_c_wl s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

set_option maxHeartbeats 800000 in
theorem weighted_cf_diff_low_freq_le {K B R_low q : ℕ} {R T c0 : ℝ}
    (hB : 1 ≤ B) (hR : 0 < R) (hT : 0 < T) (hc0 : 0 ≤ c0)
    (S_low : Finset ℕ) (S : Fin K → Finset ℕ)
    (hdisj_low : ∀ r : Fin K, Disjoint S_low (S r))
    (hdisj_S : Pairwise (fun r₁ r₂ : Fin K => Disjoint (S r₁) (S r₂)))
    (hP_all : ∀ p ∈ S_low ∪ Finset.univ.biUnion S, Nat.Prime p ∧ p ≤ B)
    (a_low a b : ℕ → ℝ) {v : Fin K → ℝ≥0}
    (hv_eq : ∀ r : Fin K, (v r : ℝ) = shellVar (S r) a)
    {V_max : ℝ} (hV_max : ∀ r : Fin K, (v r : ℝ) ≤ V_max) (hV_nn : 0 ≤ V_max)
    {ξ : Fin K → ℝ} (hξ : ∑ r : Fin K, (ξ r) ^ 2 ≤ R ^ 2) :
    let P_Z : Finset ℕ := Finset.univ.biUnion S
    let P_all : Finset ℕ := S_low ∪ P_Z
    let a_low_ext : ℕ → ℝ := fun p => if p ∈ S_low then a_low p else 0
    let V_low : ℝ := shellVar S_low a_low
    let V_b : ℝ := ∑ p ∈ P_all, (b p) ^ 2 / (p : ℝ)
    let M_low : ℝ := ∑ p ∈ S_low, |a_low p| / Real.sqrt (p : ℝ)
    let M_b : ℝ := ∑ p ∈ P_all, |b p| / Real.sqrt (p : ℝ)
    let M_Z : ℝ := ∑ r : Fin K, ∑ p ∈ S r, |a p| / Real.sqrt (p : ℝ)
    let W_t : ℝ → ℝ := fun t => (realTruncExp R_low (primeShellPoly S_low a_low t)) ^ 2 *
        (c0 + (primeShellSinPoly P_all b t) ^ 2)
    let W_rand : (P_all → ℝ) → ℝ := fun θ => (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 *
        (c0 + (steinhausSinPoly P_all b θ) ^ 2)
    let Z_t : ℝ → Fin K → ℝ := fun t r => primeShellPoly (S r) a t
    let Z_rand : (P_all → ℝ) → Fin K → ℝ := fun θ r =>
        steinhausShellPoly (S r) a (fun p => θ ⟨p.1, Finset.mem_union_right S_low (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩)⟩)
    ‖((1 / (T : ℂ)) * ∫ t in T..(2 * T),
        (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)) -
      (E_rand P_all fun θ =>
        (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I))‖ ≤
      (2 * (B : ℝ) ^ (2 * R_low + 2 + 2 * q) / T) *
        (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (c0 + M_b ^ 2) *
        (((2 * q + 1 : ℕ) : ℝ) * (max 1 (R * M_Z)) ^ (2 * q)) +
      2 * (c0 + V_b) * Real.exp (2 * V_low) * ((R ^ 2 * V_max / 2) ^ q / (Nat.factorial q : ℝ)) := by
  intro P_Z P_all a_low_ext V_low V_b M_low M_b M_Z W_t W_rand Z_t Z_rand
  set E_mv : ℝ := (2 * (B : ℝ) ^ (2 * R_low + 2 + 2 * q) / T) *
      (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (c0 + M_b ^ 2) *
      (((2 * q + 1 : ℕ) : ℝ) * (max 1 (R * M_Z)) ^ (2 * q))
  set E_tay : ℝ := 2 * (c0 + V_b) * Real.exp (2 * V_low) * ((R ^ 2 * V_max / 2) ^ q / (Nat.factorial q : ℝ))
  have hdisj_low_Z : Disjoint S_low P_Z := Finset.disjoint_right.mpr fun p hp => by
    obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hp
    exact Finset.disjoint_right.mp (hdisj_low r) hpr
  have hP_prime : ∀ p ∈ P_all, Nat.Prime p := fun p hp => (hP_all p hp).1
  have hP_le : ∀ p ∈ P_all, p ≤ B := fun p hp => (hP_all p hp).2
  have hVb_nn : 0 ≤ V_b := Finset.sum_nonneg fun _ _ => by positivity
  have hWt_nn : ∀ t, 0 ≤ W_t t := fun t => mul_nonneg (sq_nonneg _) (add_nonneg hc0 (sq_nonneg _))
  have hWr_nn : ∀ θ, 0 ≤ W_rand θ := fun θ => mul_nonneg (sq_nonneg _) (add_nonneg hc0 (sq_nonneg _))
  have hlow_t_eq : ∀ t : ℝ, primeShellPoly S_low a_low t = primeShellPoly P_all a_low_ext t := fun t => by
    unfold primeShellPoly; dsimp only [P_all]; rw [Finset.sum_union hdisj_low_Z]
    have h1 : ∑ p ∈ S_low, a_low_ext p / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) =
        ∑ p ∈ S_low, a_low p / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) :=
      Finset.sum_congr rfl fun p hp => by dsimp only [a_low_ext]; simp only [hp, ↓reduceIte]
    have h2 : ∑ p ∈ P_Z, a_low_ext p / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        dsimp only [a_low_ext]; simp [Finset.disjoint_right.mp hdisj_low_Z hp]
    rw [h1, h2, add_zero]
  have hMlow_eq : ∑ p ∈ P_all, |a_low_ext p| / Real.sqrt (p : ℝ) = M_low := by
    dsimp only [P_all, M_low]; rw [Finset.sum_union hdisj_low_Z]
    have h1 : ∑ p ∈ S_low, |a_low_ext p| / Real.sqrt (p : ℝ) = ∑ p ∈ S_low, |a_low p| / Real.sqrt (p : ℝ) :=
      Finset.sum_congr rfl fun p hp => by dsimp only [a_low_ext]; simp only [hp, ↓reduceIte]
    have h2 : ∑ p ∈ P_Z, |a_low_ext p| / Real.sqrt (p : ℝ) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        dsimp only [a_low_ext]; simp [Finset.disjoint_right.mp hdisj_low_Z hp]
    rw [h1, h2, add_zero]
  have hA_bound : ∀ θ : P_all → ℝ, (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 ≤
      (∑ n ∈ Finset.range (R_low + 1), M_low ^ n / (Nat.factorial n : ℝ)) ^ 2 := fun θ => by
    have hbA : |steinhausShellPoly P_all a_low_ext θ| ≤ M_low := by
      rw [← hMlow_eq]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [show ∑ p ∈ P_all, |a_low_ext p| / Real.sqrt (p : ℝ) = ∑ p : P_all, |a_low_ext p.1| / Real.sqrt (p.1 : ℝ)
        from (Finset.sum_coe_sort P_all _).symm]
      exact Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _)
    rw [← sq_abs]; unfold realTruncExp
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => by
      rw [abs_div, abs_pow, abs_of_nonneg (a := (Nat.factorial n : ℝ)) (Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbA n) (Nat.cast_nonneg _))) 2
  have hB_bound : ∀ θ : P_all → ℝ, |steinhausSinPoly P_all b θ| ≤ M_b := fun θ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      rw [show M_b = ∑ p : P_all, |b p.1| / Real.sqrt (p.1 : ℝ) from (Finset.sum_coe_sort P_all _).symm]
      exact Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_sin_le_one _))
  let c_ξ : ℕ → ℝ := fun p => ∑ r : Fin K, if p ∈ S r then ξ r * a p else 0
  have hξ_R : ∀ r : Fin K, |ξ r| ≤ R := fun r => by
    have hsq : (ξ r) ^ 2 ≤ R ^ 2 := (Finset.single_le_sum (f := fun j => (ξ j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans hξ
    have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hR.le] at this
  have hc_at : ∀ (r : Fin K) (p : ℕ), p ∈ S r → c_ξ p = ξ r * a p := fun r p hp => by
    dsimp only [c_ξ]; rw [Finset.sum_eq_single r]
    · simp [hp]
    · intro r' _ hr'; simp [Finset.disjoint_left.mp (hdisj_S hr'.symm) hp]
    · simp
  have hc_low : ∀ p ∈ S_low, c_ξ p = 0 := fun p hp =>
    Finset.sum_eq_zero fun r _ => by simp [Finset.disjoint_left.mp (hdisj_low r) hp]
  have hdot_t : ∀ t : ℝ, ∑ r : Fin K, ξ r * Z_t t r = primeShellPoly P_all c_ξ t := fun t => by
    unfold Z_t primeShellPoly; dsimp only [P_all, P_Z]
    rw [Finset.sum_union hdisj_low_Z]
    have h0 : ∑ p ∈ S_low, c_ξ p / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [hc_low p hp]
    rw [h0, zero_add, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj_S hne)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp => by rw [hc_at r p hp]; ring
  have hdot_θ : ∀ θ : P_all → ℝ, ∑ r : Fin K, ξ r * Z_rand θ r = steinhausShellPoly P_all c_ξ θ := fun θ => by
    unfold Z_rand steinhausShellPoly
    rw [show ∑ p : P_all, c_ξ p.1 / Real.sqrt (p.1 : ℝ) * Real.cos (θ p) =
        ∑ p ∈ P_all, if hp : p ∈ P_all then c_ξ p / Real.sqrt (p : ℝ) * Real.cos (θ ⟨p, hp⟩) else 0 by
      rw [← Finset.sum_coe_sort P_all]; exact Finset.sum_congr rfl fun p _ => by simp [p.2]]
    dsimp only [P_all, P_Z]; rw [Finset.sum_union hdisj_low_Z]
    have h0 : ∑ p ∈ S_low, (if hp : p ∈ S_low ∪ Finset.univ.biUnion S then c_ξ p / Real.sqrt (p : ℝ) * Real.cos (θ ⟨p, hp⟩) else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [hc_low p hp]
    rw [h0, zero_add, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj_S hne)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (S r)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hmem : p.1 ∈ S_low ∪ Finset.univ.biUnion S := Finset.mem_union_right S_low (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩)
    simp only [hmem, ↓reduceDIte, hc_at r p.1 p.2]; ring
  have hMC_le : ∑ p ∈ P_all, |c_ξ p| / Real.sqrt (p : ℝ) ≤ R * M_Z := by
    dsimp only [P_all, P_Z, M_Z]; rw [Finset.sum_union hdisj_low_Z,
      Finset.sum_eq_zero (fun p hp => by simp [hc_low p hp]), zero_add,
      Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj_S hne), Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
    rw [hc_at r p hp, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hξ_R r) (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hbC_all : ∀ θ : P_all → ℝ, |steinhausShellPoly P_all c_ξ θ| ≤ R * M_Z := fun θ =>
    ((Finset.abs_sum_le_sum_abs _ _).trans (by
      rw [show ∑ p ∈ P_all, |c_ξ p| / Real.sqrt (p : ℝ) = ∑ p : P_all, |c_ξ p.1| / Real.sqrt (p.1 : ℝ)
        from (Finset.sum_coe_sort P_all _).symm]
      exact Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _))).trans hMC_le
  have hmom_match : ∀ m : ℕ, m ≤ 2 * q →
      |((1 / T) * ∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ m) -
        E_rand P_all (fun θ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ m)| ≤
      (2 * (B : ℝ) ^ (2 * R_low + 2 + 2 * q) / T) *
        (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (c0 + M_b ^ 2) * (R * M_Z) ^ m := fun m hm => by
    have hm0 := mv_truncExp_sin_monomial_match (R := R_low) (s := 0) (m := m) hP_prime hB hP_le hT a_low_ext b c_ξ
    have hm2 := mv_truncExp_sin_monomial_match (R := R_low) (s := 2) (m := m) hP_prime hB hP_le hT a_low_ext b c_ξ
    simp only [pow_zero, mul_one, add_zero] at hm0 hm2
    rw [hMlow_eq] at hm0 hm2
    have hsplit_t : (1 / T) * ∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ m =
        c0 * ((1 / T) * ∫ t in T..(2 * T), (realTruncExp R_low (primeShellPoly P_all a_low_ext t)) ^ 2 *
          (primeShellPoly P_all c_ξ t) ^ m) +
        (1 / T) * ∫ t in T..(2 * T), (realTruncExp R_low (primeShellPoly P_all a_low_ext t)) ^ 2 *
          (primeShellSinPoly P_all b t) ^ 2 * (primeShellPoly P_all c_ξ t) ^ m := by
      have h1 : ∀ t, W_t t * (primeShellPoly P_all c_ξ t) ^ m =
          c0 * ((realTruncExp R_low (primeShellPoly P_all a_low_ext t)) ^ 2 * (primeShellPoly P_all c_ξ t) ^ m) +
          (realTruncExp R_low (primeShellPoly P_all a_low_ext t)) ^ 2 * (primeShellSinPoly P_all b t) ^ 2 *
            (primeShellPoly P_all c_ξ t) ^ m := fun t => by dsimp only [W_t]; rw [hlow_t_eq t]; ring
      simp_rw [h1]
      have hcA : Continuous (fun t => (realTruncExp R_low (primeShellPoly P_all a_low_ext t)) ^ 2) :=
        ((cont_realTruncExp_wl R_low).comp (cont_primeShellPoly_wl P_all a_low_ext)).pow 2
      have hcC : Continuous (fun t => (primeShellPoly P_all c_ξ t) ^ m) :=
        (cont_primeShellPoly_wl P_all c_ξ).pow m
      have hcB : Continuous (fun t => (primeShellSinPoly P_all b t) ^ 2) :=
        (cont_primeShellSinPoly_wl P_all b).pow 2
      rw [intervalIntegral.integral_add
        (f := fun t => c0 * ((realTruncExp R_low (primeShellPoly P_all a_low_ext t)) ^ 2 * (primeShellPoly P_all c_ξ t) ^ m))
        (g := fun t => (realTruncExp R_low (primeShellPoly P_all a_low_ext t)) ^ 2 * (primeShellSinPoly P_all b t) ^ 2 * (primeShellPoly P_all c_ξ t) ^ m)
        ((continuous_const.mul (hcA.mul hcC)).intervalIntegrable _ _)
        (((hcA.mul hcB).mul hcC).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]; ring
    have hsplit_θ : E_rand P_all (fun θ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ m) =
        c0 * E_rand P_all (fun θ => (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 *
          (steinhausShellPoly P_all c_ξ θ) ^ m) +
        E_rand P_all (fun θ => (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 *
          (steinhausSinPoly P_all b θ) ^ 2 * (steinhausShellPoly P_all c_ξ θ) ^ m) := by
      unfold E_rand
      have h1 : ∀ θ, W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ m =
          c0 * ((realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 * (steinhausShellPoly P_all c_ξ θ) ^ m) +
          (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 * (steinhausSinPoly P_all b θ) ^ 2 *
            (steinhausShellPoly P_all c_ξ θ) ^ m := fun θ => by dsimp only [W_rand]; ring
      simp_rw [h1]
      have hint_c : ∀ s : ℕ, Integrable (fun θ : P_all → ℝ =>
          (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 *
            (steinhausSinPoly P_all b θ) ^ s * (steinhausShellPoly P_all c_ξ θ) ^ m) (steinhausMeasure P_all) := fun s =>
        Integrable.of_bound
          (((((cont_realTruncExp_wl R_low).comp (cont_steinhausShellPoly_wl P_all a_low_ext)).pow 2).mul
            ((cont_steinhausSinPoly_wl P_all b).pow s)).mul
            ((cont_steinhausShellPoly_wl P_all c_ξ).pow m)).aestronglyMeasurable
          ((∑ n ∈ Finset.range (R_low + 1), M_low ^ n / (Nat.factorial n : ℝ)) ^ 2 * M_b ^ s * (R * M_Z) ^ m)
          (Filter.Eventually.of_forall fun θ => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow, abs_pow]
            exact mul_le_mul (mul_le_mul (hA_bound θ) (pow_le_pow_left₀ (abs_nonneg _) (hB_bound θ) s) (by positivity) (sq_nonneg _))
              (pow_le_pow_left₀ (abs_nonneg _) (hbC_all θ) m) (by positivity) (by positivity))
      have hint0 : Integrable (fun θ : P_all → ℝ =>
          (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 * (steinhausShellPoly P_all c_ξ θ) ^ m)
          (steinhausMeasure P_all) := by simpa using hint_c 0
      rw [integral_add (hint0.const_mul c0) (hint_c 2), integral_const_mul]
    rw [hsplit_t, hsplit_θ]
    have hsub_sp :
        (c0 * ((1 / T) * ∫ t in T..(2 * T), (realTruncExp R_low (primeShellPoly P_all a_low_ext t)) ^ 2 * (primeShellPoly P_all c_ξ t) ^ m) +
         (1 / T) * ∫ t in T..(2 * T), (realTruncExp R_low (primeShellPoly P_all a_low_ext t)) ^ 2 * (primeShellSinPoly P_all b t) ^ 2 * (primeShellPoly P_all c_ξ t) ^ m) -
        (c0 * E_rand P_all (fun θ => (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 * (steinhausShellPoly P_all c_ξ θ) ^ m) +
         E_rand P_all (fun θ => (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 * (steinhausSinPoly P_all b θ) ^ 2 * (steinhausShellPoly P_all c_ξ θ) ^ m)) =
        c0 * (((1 / T) * ∫ t in T..(2 * T), (realTruncExp R_low (primeShellPoly P_all a_low_ext t)) ^ 2 * (primeShellPoly P_all c_ξ t) ^ m) -
              E_rand P_all (fun θ => (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 * (steinhausShellPoly P_all c_ξ θ) ^ m)) +
        (((1 / T) * ∫ t in T..(2 * T), (realTruncExp R_low (primeShellPoly P_all a_low_ext t)) ^ 2 * (primeShellSinPoly P_all b t) ^ 2 * (primeShellPoly P_all c_ξ t) ^ m) -
         E_rand P_all (fun θ => (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 * (steinhausSinPoly P_all b θ) ^ 2 * (steinhausShellPoly P_all c_ξ θ) ^ m)) := by ring
    rw [hsub_sp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hc0]
    have hB0 : (B : ℝ) ^ (2 * R_low + m) ≤ (B : ℝ) ^ (2 * R_low + 2 + 2 * q) := pow_le_pow_right₀ (by exact_mod_cast hB) (by omega)
    have hB2 : (B : ℝ) ^ (2 * R_low + 2 + m) ≤ (B : ℝ) ^ (2 * R_low + 2 + 2 * q) := pow_le_pow_right₀ (by exact_mod_cast hB) (by omega)
    have hMCm : (∑ p ∈ P_all, |c_ξ p| / Real.sqrt (p : ℝ)) ^ m ≤ (R * M_Z) ^ m :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hMC_le m
    have h' : (2 * (B : ℝ) ^ (2 * R_low + m) / T) * (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 *
          (∑ p ∈ P_all, |c_ξ p| / Real.sqrt (p : ℝ)) ^ m ≤
        (2 * (B : ℝ) ^ (2 * R_low + 2 + 2 * q) / T) * (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (R * M_Z) ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB0 (by norm_num)) hT.le) (sq_nonneg _))
        hMCm (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (hm0.trans h') hc0
    have h2 := hm2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB2 (by norm_num)) hT.le) (sq_nonneg _)) (sq_nonneg _))
      hMCm (by positivity) (by positivity))
    linarith only [h1, h2]
  have hrand_2q : E_rand P_all (fun θ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ (2 * q)) /
        (Nat.factorial (2 * q) : ℝ) ≤ E_tay / 2 := by
    let Z_rand_Z : (P_Z → ℝ) → Fin K → ℝ := fun φ r =>
      steinhausShellPoly (S r) a (fun p => φ ⟨p.1, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩⟩)
    let H2q : (P_Z → ℝ) → ℝ := fun φ => (∑ r : Fin K, ξ r * Z_rand_Z φ r) ^ (2 * q)
    have hH_eq : ∀ θ : P_all → ℝ, (steinhausShellPoly P_all c_ξ θ) ^ (2 * q) =
        H2q (fun q' => θ ⟨q'.1, Finset.mem_union_right S_low q'.2⟩) := fun θ => by rw [← hdot_θ θ]
    simp_rw [hH_eq]
    have hH2q_bd : ∀ φ : P_Z → ℝ, H2q φ ≤ (R * M_Z) ^ (2 * q) := fun φ => by
      dsimp only [H2q]; rw [pow_mul, ← sq_abs, ← pow_mul]
      refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (2 * q)
      dsimp only [M_Z]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [abs_mul]; refine mul_le_mul (hξ_R r) ?_ (abs_nonneg _) hR.le
      unfold Z_rand_Z steinhausShellPoly
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by
        rw [show ∑ p ∈ S r, |a p| / Real.sqrt (p : ℝ) = ∑ p : S r, |a p.1| / Real.sqrt (p.1 : ℝ) from (Finset.sum_coe_sort (S r) _).symm]
        exact Finset.sum_le_sum fun p _ => by
          rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _))
    have hH2q_nn : ∀ φ, 0 ≤ H2q φ := fun φ => by dsimp only [H2q]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
    have hH2q_int : Integrable H2q (steinhausMeasure P_Z) := by
      have hcH : Continuous H2q := (cont_sum_finset_wl fun r _ =>
        continuous_const.mul ((cont_steinhausShellPoly_wl (S r) a).comp
          (continuous_pi fun p => continuous_apply (⟨p.1, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩⟩ : P_Z)))).pow (2 * q)
      exact Integrable.of_bound hcH.aestronglyMeasurable
        ((R * M_Z) ^ (2 * q)) (Filter.Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (hH2q_nn φ)]; exact hH2q_bd φ)
    have hH2q_even : ∀ (φ : P_Z → ℝ) (q' : P_Z), H2q (Function.update φ q' (2 * Real.pi - φ q')) = H2q φ := fun φ q' => by
      dsimp only [H2q]; apply congrArg (· ^ (2 * q))
      refine Finset.sum_congr rfl fun r _ => ?_; apply congrArg (ξ r * ·)
      unfold Z_rand_Z steinhausShellPoly
      refine Finset.sum_congr rfl fun p _ => ?_; dsimp only
      by_cases hp : p.1 = q'.1
      · have heq : (⟨p.1, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩⟩ : P_Z) = q' := Subtype.ext hp
        rw [heq, Function.update_self, Real.cos_two_pi_sub]
      · have hne : (⟨p.1, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩⟩ : P_Z) ≠ q' := fun h => hp (congrArg Subtype.val h)
        rw [Function.update_of_ne hne]
    have h1 := weighted_parity_indep_le (R_low := R_low) hc0 S_low P_Z hdisj_low_Z a_low b hH2q_int hH2q_nn hH2q_even ⟨_, hH2q_bd⟩
    have h2 : E_rand P_Z H2q ≤
        ((Nat.factorial (2 * q) : ℝ) / ((2 : ℝ) ^ q * (Nat.factorial q : ℝ))) * (R ^ 2 * V_max) ^ q := by
      have hrew : ∀ φ : P_Z → ℝ, ∑ r : Fin K, ξ r * Z_rand_Z φ r =
          ∑ p : P_Z, (c_ξ p.1 / Real.sqrt (p.1 : ℝ)) * Real.cos (φ p) := fun φ => by
        unfold Z_rand_Z steinhausShellPoly
        rw [show ∑ p : P_Z, c_ξ p.1 / Real.sqrt (p.1 : ℝ) * Real.cos (φ p) =
            ∑ p ∈ P_Z, if hp : p ∈ P_Z then c_ξ p / Real.sqrt (p : ℝ) * Real.cos (φ ⟨p, hp⟩) else 0 by
          rw [← Finset.sum_coe_sort P_Z]; exact Finset.sum_congr rfl fun p _ => by simp [p.2]]
        dsimp only [P_Z]; rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj_S hne)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_coe_sort (S r)]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hmem : p.1 ∈ Finset.univ.biUnion S := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩
        simp only [hmem, ↓reduceDIte, hc_at r p.1 p.2]; ring
      have hev := steinhaus_even_moment_le_gaussian P_Z (fun p => c_ξ p / Real.sqrt (p : ℝ)) q
      have hvar_le : (1 / 2 : ℝ) * ∑ p ∈ P_Z, (c_ξ p / Real.sqrt (p : ℝ)) ^ 2 ≤ R ^ 2 * V_max := by
        dsimp only [P_Z]; rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj_S hne), Finset.mul_sum]
        have hsum_v : ∑ r : Fin K, (1 / 2 : ℝ) * ∑ p ∈ S r, (c_ξ p / Real.sqrt (p : ℝ)) ^ 2 =
            ∑ r : Fin K, (ξ r) ^ 2 * (v r : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hv_eq r]; unfold shellVar
          have : ∑ p ∈ S r, (c_ξ p / Real.sqrt (p : ℝ)) ^ 2 = (ξ r) ^ 2 * ∑ p ∈ S r, (a p) ^ 2 / (p : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp => ?_
            rw [hc_at r p hp, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
          rw [this]; ring
        rw [hsum_v]
        calc ∑ r : Fin K, (ξ r) ^ 2 * (v r : ℝ)
            ≤ ∑ r : Fin K, (ξ r) ^ 2 * V_max := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hV_max r) (sq_nonneg _)
          _ = (∑ r : Fin K, (ξ r) ^ 2) * V_max := (Finset.sum_mul _ _ _).symm
          _ ≤ R ^ 2 * V_max := mul_le_mul_of_nonneg_right hξ hV_nn
      have hev' : E_rand P_Z H2q ≤ ((Nat.factorial (2 * q) : ℝ) / ((2 : ℝ) ^ q * (Nat.factorial q : ℝ))) *
          ((1 / 2 : ℝ) * ∑ p ∈ P_Z, (c_ξ p / Real.sqrt (p : ℝ)) ^ 2) ^ q := by dsimp only [H2q]; simp_rw [hrew]; exact hev
      exact hev'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hvar_le q) (by positivity))
    have hfac2q : (Nat.factorial (2 * q) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacq : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc E_rand P_all _ / (Nat.factorial (2 * q) : ℝ)
        ≤ ((c0 + V_b) * Real.exp (2 * V_low) *
            (((Nat.factorial (2 * q) : ℝ) / ((2 : ℝ) ^ q * (Nat.factorial q : ℝ))) * (R ^ 2 * V_max) ^ q)) /
            (Nat.factorial (2 * q) : ℝ) := div_le_div_of_nonneg_right h3 (by positivity)
      _ = E_tay / 2 := by dsimp only [E_tay]; rw [div_pow]; field_simp [hfac2q, hfacq]
  set tay_t : ℂ := ∑ m ∈ Finset.range (2 * q), (Complex.I ^ m / (Nat.factorial m : ℂ)) *
      (((1 / T) * ∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ m : ℝ) : ℂ)
  set tay_θ : ℂ := ∑ m ∈ Finset.range (2 * q), (Complex.I ^ m / (Nat.factorial m : ℂ)) *
      ((E_rand P_all (fun θ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ m) : ℝ) : ℂ)
  have hrem_t : ‖((1 / (T : ℂ)) * ∫ t in T..(2 * T),
        (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)) - tay_t‖ ≤
      ((1 / T) * ∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) := by
    have hrew : ((1 / (T : ℂ)) * ∫ t in T..(2 * T),
          (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)) - tay_t =
        (1 / (T : ℂ)) * ∫ t in T..(2 * T), (W_t t : ℂ) *
          (Complex.exp (((primeShellPoly P_all c_ξ t : ℝ) : ℂ) * Complex.I) -
            ∑ m ∈ Finset.range (2 * q), (((primeShellPoly P_all c_ξ t : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)) := by
      simp_rw [hdot_t, mul_sub]
      have hcWt : Continuous W_t :=
        (((cont_realTruncExp_wl R_low).comp (cont_primeShellPoly_wl S_low a_low)).pow 2).mul
          (continuous_const.add ((cont_primeShellSinPoly_wl P_all b).pow 2))
      have hcCt : Continuous (primeShellPoly P_all c_ξ) := cont_primeShellPoly_wl P_all c_ξ
      have hcExp : Continuous (fun t : ℝ => (W_t t : ℂ) * Complex.exp (((primeShellPoly P_all c_ξ t : ℝ) : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp hcWt).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hcCt).mul continuous_const))
      have hcTerm : ∀ m : ℕ, Continuous (fun t : ℝ => (W_t t : ℂ) *
            ((((primeShellPoly P_all c_ξ t : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))) := fun m =>
        (Complex.continuous_ofReal.comp hcWt).mul
          ((((Complex.continuous_ofReal.comp hcCt).mul continuous_const).pow m).div_const _)
      have hcSum : Continuous (fun t : ℝ => (W_t t : ℂ) *
            ∑ m ∈ Finset.range (2 * q), (((primeShellPoly P_all c_ξ t : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)) :=
        (Complex.continuous_ofReal.comp hcWt).mul (cont_sum_finset_c_wl fun m _ =>
          (((Complex.continuous_ofReal.comp hcCt).mul continuous_const).pow m).div_const _)
      rw [intervalIntegral.integral_sub (hcExp.intervalIntegrable _ _) (hcSum.intervalIntegrable _ _), mul_sub]
      congr 1; dsimp only [tay_t]; simp_rw [Finset.mul_sum]
      rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T),
        integral_sum_finset_c_wl (Finset.range (2 * q)) _ fun m _ =>
          (hcTerm m).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self]
      simp_rw [← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : (fun t : ℝ => (W_t t : ℂ) * ((((primeShellPoly P_all c_ξ t : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))) =
          fun t => (Complex.I ^ m / (Nat.factorial m : ℂ)) * (((W_t t * (primeShellPoly P_all c_ξ t) ^ m : ℝ) : ℂ)) := by
        ext t; push_cast; rw [mul_pow]; ring
      rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]; push_cast; ring
    rw [hrew, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hT.le]
    have hle : ‖∫ t in T..(2 * T), (W_t t : ℂ) *
          (Complex.exp (((primeShellPoly P_all c_ξ t : ℝ) : ℂ) * Complex.I) -
            ∑ m ∈ Finset.range (2 * q), (((primeShellPoly P_all c_ξ t : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))‖ ≤
        (∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) := by
      rw [← intervalIntegral.integral_div]; simp_rw [mul_div_assoc]
      have hcWt : Continuous W_t :=
        (((cont_realTruncExp_wl R_low).comp (cont_primeShellPoly_wl S_low a_low)).pow 2).mul
          (continuous_const.add ((cont_primeShellSinPoly_wl P_all b).pow 2))
      have hcCt : Continuous (primeShellPoly P_all c_ξ) := cont_primeShellPoly_wl P_all c_ξ
      have hcRem : Continuous (fun t : ℝ => (W_t t : ℂ) *
          (Complex.exp (((primeShellPoly P_all c_ξ t : ℝ) : ℂ) * Complex.I) -
            ∑ m ∈ Finset.range (2 * q), (((primeShellPoly P_all c_ξ t : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))) :=
        (Complex.continuous_ofReal.comp hcWt).mul
          ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hcCt).mul continuous_const)).sub
            (cont_sum_finset_c_wl fun m _ =>
              (((Complex.continuous_ofReal.comp hcCt).mul continuous_const).pow m).div_const _))
      calc ‖∫ t in T..(2 * T), _‖
          ≤ ∫ t in T..(2 * T), ‖(W_t t : ℂ) * _‖ := intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in T..(2 * T), W_t t * ((primeShellPoly P_all c_ξ t) ^ (2 * q) / (Nat.factorial (2 * q) : ℝ)) :=
            intervalIntegral.integral_mono_on (by linarith)
              (hcRem.norm.intervalIntegrable _ _)
              ((hcWt.mul ((hcCt.pow (2 * q)).div_const _)).intervalIntegrable _ _)
              fun t _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWt_nn t)]
                have ht := norm_cexp_I_sub_taylor_w (2 * q) (primeShellPoly P_all c_ξ t)
                rw [show |primeShellPoly P_all c_ξ t| ^ (2 * q) = (primeShellPoly P_all c_ξ t) ^ (2 * q) by rw [pow_mul, sq_abs, ← pow_mul]] at ht
                exact mul_le_mul_of_nonneg_left ht (hWt_nn t)
    calc (1 / T) * ‖∫ t in T..(2 * T), _‖
        ≤ (1 / T) * ((∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  have hrem_θ : ‖(E_rand P_all fun θ =>
        (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I)) - tay_θ‖ ≤
      E_rand P_all (fun θ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) := by
    have hW_bd : ∀ θ, W_rand θ ≤ (∑ n ∈ Finset.range (R_low + 1), M_low ^ n / (Nat.factorial n : ℝ)) ^ 2 * (c0 + M_b ^ 2) := fun θ => by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hB_bound θ) 2; rw [sq_abs] at hsq
      exact mul_le_mul (hA_bound θ) (by linarith) (add_nonneg hc0 (sq_nonneg _)) (sq_nonneg _)
    have hcWr : Continuous W_rand :=
      (((cont_realTruncExp_wl R_low).comp (cont_steinhausShellPoly_wl P_all a_low_ext)).pow 2).mul
        (continuous_const.add ((cont_steinhausSinPoly_wl P_all b).pow 2))
    have hcCr : Continuous (steinhausShellPoly P_all c_ξ) := cont_steinhausShellPoly_wl P_all c_ξ
    have hint_term : ∀ m : ℕ, Integrable (fun θ : P_all → ℝ =>
        (W_rand θ : ℂ) * ((((steinhausShellPoly P_all c_ξ θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)))
        (steinhausMeasure P_all) := fun m =>
      Integrable.of_bound
        ((Complex.continuous_ofReal.comp hcWr).mul
          ((((Complex.continuous_ofReal.comp hcCr).mul continuous_const).pow m).div_const _)).aestronglyMeasurable
        (((∑ n ∈ Finset.range (R_low + 1), M_low ^ n / (Nat.factorial n : ℝ)) ^ 2 * (c0 + M_b ^ 2)) *
          ((R * M_Z) ^ m / (Nat.factorial m : ℝ))) (Filter.Eventually.of_forall fun θ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWr_nn θ), norm_div, norm_pow, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_natCast]
          exact mul_le_mul (hW_bd θ) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbC_all θ) m) (Nat.cast_nonneg _))
            (by positivity) (by positivity))
    have hint_exp : Integrable (fun θ : P_all → ℝ =>
        (W_rand θ : ℂ) * Complex.exp (((steinhausShellPoly P_all c_ξ θ : ℝ) : ℂ) * Complex.I))
        (steinhausMeasure P_all) :=
      Integrable.of_bound
        ((Complex.continuous_ofReal.comp hcWr).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hcCr).mul continuous_const))).aestronglyMeasurable
        ((∑ n ∈ Finset.range (R_low + 1), M_low ^ n / (Nat.factorial n : ℝ)) ^ 2 * (c0 + M_b ^ 2))
        (Filter.Eventually.of_forall fun θ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWr_nn θ), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hW_bd θ)
    have hint_sum : Integrable (fun θ : P_all → ℝ =>
        ∑ m ∈ Finset.range (2 * q), (W_rand θ : ℂ) *
          ((((steinhausShellPoly P_all c_ξ θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)))
        (steinhausMeasure P_all) := by
      induction Finset.range (2 * q) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hrew : (fun θ : P_all → ℝ => ∑ m ∈ insert a s, (W_rand θ : ℂ) *
              ((((steinhausShellPoly P_all c_ξ θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))) =
            fun θ => (W_rand θ : ℂ) *
              ((((steinhausShellPoly P_all c_ξ θ : ℝ) : ℂ) * Complex.I) ^ a / (Nat.factorial a : ℂ)) +
              ∑ m ∈ s, (W_rand θ : ℂ) *
              ((((steinhausShellPoly P_all c_ξ θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)) := by
          ext θ; exact Finset.sum_insert ha
        rw [hrew]; exact (hint_term a).add ih
    have hrew : (E_rand P_all fun θ =>
          (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I)) - tay_θ =
        E_rand P_all fun θ => (W_rand θ : ℂ) *
          (Complex.exp (((steinhausShellPoly P_all c_ξ θ : ℝ) : ℂ) * Complex.I) -
            ∑ m ∈ Finset.range (2 * q), (((steinhausShellPoly P_all c_ξ θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)) := by
      unfold E_rand; simp_rw [hdot_θ, mul_sub, Finset.mul_sum]
      rw [integral_sub hint_exp hint_sum]; congr 1
      rw [integral_sum_finset_c_wl (Finset.range (2 * q)) _ fun m _ => hint_term m]
      dsimp only [tay_θ]; refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : (fun θ : P_all → ℝ => (W_rand θ : ℂ) * ((((steinhausShellPoly P_all c_ξ θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))) =
          fun θ => (Complex.I ^ m / (Nat.factorial m : ℂ)) * (((W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ m : ℝ) : ℂ)) := by
        ext θ; push_cast; rw [mul_pow]; ring
      have hint_rm : Integrable (fun θ : P_all → ℝ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ m) (steinhausMeasure P_all) :=
        Integrable.of_bound (hcWr.mul (hcCr.pow m)).aestronglyMeasurable
          (((∑ n ∈ Finset.range (R_low + 1), M_low ^ n / (Nat.factorial n : ℝ)) ^ 2 * (c0 + M_b ^ 2)) * (R * M_Z) ^ m)
          (Filter.Eventually.of_forall fun θ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWr_nn θ), abs_pow]
            exact mul_le_mul (hW_bd θ) (pow_le_pow_left₀ (abs_nonneg _) (hbC_all θ) m) (by positivity) (by positivity))
      have hcomm := Complex.ofRealCLM.integral_comp_comm hint_rm
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [h1, integral_const_mul, hcomm]; rfl
    rw [hrew]; unfold E_rand
    have hint_2q : Integrable (fun θ : P_all → ℝ =>
        W_rand θ * ((steinhausShellPoly P_all c_ξ θ) ^ (2 * q) / (Nat.factorial (2 * q) : ℝ)))
        (steinhausMeasure P_all) :=
      (hint_term (2 * q)).norm.congr (Filter.Eventually.of_forall fun θ => by
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWr_nn θ), norm_div, norm_pow, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_natCast,
          show |steinhausShellPoly P_all c_ξ θ| ^ (2 * q) = (steinhausShellPoly P_all c_ξ θ) ^ (2 * q) by rw [pow_mul, sq_abs, ← pow_mul]])
    refine ((norm_integral_le_integral_norm _).trans (integral_mono
      ((hint_exp.sub hint_sum).norm.congr (Filter.Eventually.of_forall fun θ => by dsimp only [Pi.sub_apply]; rw [← Finset.mul_sum, ← mul_sub]))
      hint_2q fun θ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWr_nn θ)]
        have ht := norm_cexp_I_sub_taylor_w (2 * q) (steinhausShellPoly P_all c_ξ θ)
        rw [show |steinhausShellPoly P_all c_ξ θ| ^ (2 * q) = (steinhausShellPoly P_all c_ξ θ) ^ (2 * q) by rw [pow_mul, sq_abs, ← pow_mul]] at ht
        exact mul_le_mul_of_nonneg_left ht (hWr_nn θ))).trans_eq ?_
    simp_rw [← mul_div_assoc, integral_div]
  have htay_diff : ‖tay_t - tay_θ‖ +
      |((1 / T) * ∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ (2 * q)) -
        E_rand P_all (fun θ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ (2 * q))| / (Nat.factorial (2 * q) : ℝ) ≤ E_mv := by
    have h1 : ‖tay_t - tay_θ‖ ≤ ∑ m ∈ Finset.range (2 * q),
        |((1 / T) * ∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ m) -
          E_rand P_all (fun θ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ m)| / (Nat.factorial m : ℝ) := by
      dsimp only [tay_t, tay_θ]; rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [← mul_sub, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_div_mul_eq_div]
    have hsum_all : ∑ m ∈ Finset.range (2 * q + 1),
          |((1 / T) * ∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ m) -
            E_rand P_all (fun θ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ m)| / (Nat.factorial m : ℝ) ≤ E_mv := by
      calc ∑ m ∈ Finset.range (2 * q + 1), _
          ≤ ∑ m ∈ Finset.range (2 * q + 1),
              ((2 * (B : ℝ) ^ (2 * R_low + 2 + 2 * q) / T) *
                (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (c0 + M_b ^ 2)) *
                ((R * M_Z) ^ m / (Nat.factorial m : ℝ)) := Finset.sum_le_sum fun m hm => by
              rw [← mul_div_assoc]
              exact div_le_div_of_nonneg_right (hmom_match m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) (Nat.cast_nonneg _)
        _ = ((2 * (B : ℝ) ^ (2 * R_low + 2 + 2 * q) / T) *
                (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (c0 + M_b ^ 2)) *
              ∑ m ∈ Finset.range (2 * q + 1), (R * M_Z) ^ m / (Nat.factorial m : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ E_mv := mul_le_mul_of_nonneg_left (sum_pow_div_fact_le_poly (2 * q) (by positivity)) (by positivity)
    rw [Finset.sum_range_succ] at hsum_all; linarith
  have htri : ‖((1 / (T : ℂ)) * ∫ t in T..(2 * T), (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)) -
        (E_rand P_all fun θ => (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I))‖ ≤
      ‖((1 / (T : ℂ)) * ∫ t in T..(2 * T), (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)) - tay_t‖ +
      ‖tay_t - tay_θ‖ +
      ‖(E_rand P_all fun θ => (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I)) - tay_θ‖ := by
    set A := (1 / (T : ℂ)) * ∫ t in T..(2 * T), (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)
    set C := E_rand P_all fun θ => (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I)
    rw [show A - C = (A - tay_t) + (tay_t - tay_θ) - (C - tay_θ) by ring]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hdiff_2q : ((1 / T) * ∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) ≤
      E_rand P_all (fun θ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) +
      |((1 / T) * ∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ (2 * q)) -
        E_rand P_all (fun θ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ (2 * q))| / (Nat.factorial (2 * q) : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [le_abs_self (((1 / T) * ∫ t in T..(2 * T), W_t t * (primeShellPoly P_all c_ξ t) ^ (2 * q)) -
        E_rand P_all (fun θ => W_rand θ * (steinhausShellPoly P_all c_ξ θ) ^ (2 * q)))]) (Nat.cast_nonneg _)
  linarith


end

/-- Concrete non-vacuity witness for `WeightedMVLowFreq`: exercises `weighted_cf_diff_low_freq_le`
at `K = 0`, `S_low = ∅`, `B = 1`, `R_low = 0`, `q = 1`, `R = 1`, `T = 10`, `c0 = 1`. -/
example :
    ‖((1 / (10 : ℂ)) * ∫ t in (10 : ℝ)..(2 * 10),
        (((realTruncExp 0 (primeShellPoly ∅ (fun _ => 0) t)) ^ 2 *
          (1 + (primeShellSinPoly (∅ ∪ (Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset ℕ))) (fun _ => 0) t) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((∑ r : Fin 0, (Fin.elim0 r : ℝ) * primeShellPoly (Fin.elim0 r) (fun _ => 0) t : ℝ) : ℂ) * Complex.I)) -
      (E_rand (∅ ∪ Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset ℕ)) fun θ =>
        (((realTruncExp 0 (steinhausShellPoly _ (fun p => if p ∈ (∅ : Finset ℕ) then (0 : ℝ) else 0) θ)) ^ 2 *
          (1 + (steinhausSinPoly _ (fun _ => 0) θ) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((∑ r : Fin 0, (Fin.elim0 r : ℝ) *
            steinhausShellPoly (Fin.elim0 r) (fun _ => 0) (fun p => θ ⟨p.1, Finset.mem_union_right ∅ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩)⟩) : ℝ) : ℂ) * Complex.I))‖ ≤
      (2 * ((1 : ℕ) : ℝ) ^ (2 * 0 + 2 + 2 * 1) / 10) *
        (((0 + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ (∅ : Finset ℕ), |(0 : ℝ)| / Real.sqrt (p : ℝ))) ^ 0) ^ 2 *
        (1 + (∑ p ∈ (∅ ∪ Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset ℕ)), |(0 : ℝ)| / Real.sqrt (p : ℝ)) ^ 2) *
        (((2 * 1 + 1 : ℕ) : ℝ) * (max 1 ((1 : ℝ) * ∑ r : Fin 0, ∑ p ∈ (Fin.elim0 r : Finset ℕ), |(0 : ℝ)| / Real.sqrt (p : ℝ))) ^ (2 * 1)) +
      2 * (1 + ∑ p ∈ (∅ ∪ Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset ℕ)), (0 : ℝ) ^ 2 / (p : ℝ)) *
        Real.exp (2 * shellVar ∅ (fun _ => 0)) *
        (((1 : ℝ) ^ 2 * (0 : ℝ) / 2) ^ 1 / (Nat.factorial 1 : ℝ)) :=
  weighted_cf_diff_low_freq_le (K := 0) (B := 1) (R_low := 0) (q := 1) (R := 1) (T := 10) (c0 := 1)
    le_rfl zero_lt_one (by norm_num) zero_le_one ∅ Fin.elim0 (fun r => Fin.elim0 r)
    (fun r₁ => Fin.elim0 r₁) (fun _ hp => by simp at hp) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (v := Fin.elim0) (fun r => Fin.elim0 r) (V_max := 0) (fun r => Fin.elim0 r) le_rfl
    (ξ := Fin.elim0) (by simp)

end BallotBessel.OmniSqrt2
