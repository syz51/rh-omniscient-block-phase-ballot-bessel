/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.WeightedMVLowFreq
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

private lemma cont_sum_finset_wg {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_realTruncExp_wg (R : ℕ) : Continuous (realTruncExp R) :=
  cont_sum_finset_wg fun n _ => (continuous_pow n).div_const _

private lemma cont_primeShellPoly_wg (P : Finset ℕ) (a : ℕ → ℝ) :
    Continuous (primeShellPoly P a) :=
  cont_sum_finset_wg fun _ _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))

private lemma cont_primeShellSinPoly_wg (P : Finset ℕ) (a : ℕ → ℝ) :
    Continuous (primeShellSinPoly P a) :=
  cont_sum_finset_wg fun _ _ =>
    continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))

private lemma cont_steinhausShellPoly_wg (P : Finset ℕ) (a : ℕ → ℝ) :
    Continuous (steinhausShellPoly P a) :=
  cont_sum_finset_wg fun p _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_apply p))

private lemma cont_steinhausSinPoly_wg (P : Finset ℕ) (a : ℕ → ℝ) :
    Continuous (steinhausSinPoly P a) :=
  cont_sum_finset_wg fun p _ =>
    continuous_const.mul (Real.continuous_sin.comp (continuous_apply p))

private lemma cont_gauss_c_wg {K : ℕ} (c : ℝ) :
    Continuous (fun ξ : Fin K → ℝ => ((Real.exp (-(c * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp <| Real.continuous_exp.comp <|
    (continuous_const.mul (cont_sum_finset_wg fun r _ => (continuous_apply r).pow 2)).neg

set_option maxHeartbeats 1200000 in
/-- **Weighted `K`-Dimensional MV-to-Gaussian Transfer (`mv_weighted_gaussian_smoothed_transfer`):** -/
theorem mv_weighted_gaussian_smoothed_transfer {K B R_low q : ℕ} {σ R T c0 : ℝ}
    (hB : 1 ≤ B) (_hq : 1 ≤ q) (hσ : 0 < σ) (hR : 0 < R) (hT : 0 < T) (hc0 : 0 ≤ c0)
    (S_low : Finset ℕ) (S : Fin K → Finset ℕ)
    (hdisj_low : ∀ r : Fin K, Disjoint S_low (S r))
    (hdisj_S : Pairwise (fun r₁ r₂ : Fin K => Disjoint (S r₁) (S r₂)))
    (hP_all : ∀ p ∈ S_low ∪ Finset.univ.biUnion S, Nat.Prime p ∧ p ≤ B)
    (a_low a b : ℕ → ℝ) {v : Fin K → ℝ≥0}
    (hv_eq : ∀ r : Fin K, (v r : ℝ) = shellVar (S r) a)
    {V_max : ℝ} (hV_max : ∀ r : Fin K, (v r : ℝ) ≤ V_max) (hV_nn : 0 ≤ V_max)
    {g : (Fin K → ℝ) → ℝ} (hg_nn : ∀ u, 0 ≤ g u) (hg_int : Integrable g volume) :
    let P_Z : Finset ℕ := Finset.univ.biUnion S
    let P_all : Finset ℕ := S_low ∪ P_Z
    let V_low : ℝ := shellVar S_low a_low
    let V_b : ℝ := ∑ p ∈ P_all, (b p) ^ 2 / (p : ℝ)
    let M_low : ℝ := ∑ p ∈ S_low, |a_low p| / Real.sqrt (p : ℝ)
    let M_b : ℝ := ∑ p ∈ P_all, |b p| / Real.sqrt (p : ℝ)
    let M_Z : ℝ := ∑ r : Fin K, ∑ p ∈ S r, |a p| / Real.sqrt (p : ℝ)
    let E_mv : ℝ := (2 * (B : ℝ) ^ (2 * R_low + 2 + 2 * q) / T) *
        (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (c0 + M_b ^ 2) *
        (((2 * q + 1 : ℕ) : ℝ) * (max 1 (R * M_Z)) ^ (2 * q))
    let E_tay : ℝ := 2 * (c0 + V_b) * Real.exp (2 * V_low) *
        ((R ^ 2 * V_max / 2) ^ q / (Nat.factorial q : ℝ))
    let E_bess : ℝ := R ^ 4 * ∑ r : Fin K, ∑ p ∈ S r, (a p) ^ 4 / ((p : ℝ) ^ 2)
    let E_hf : ℝ := (2 * (c0 + V_b) * Real.exp (2 * V_low) + E_mv) *
        Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K
    (1 / T) * ∫ t in T..(2 * T),
        (realTruncExp R_low (primeShellPoly S_low a_low t)) ^ 2 *
          (c0 + (primeShellSinPoly P_all b t) ^ 2) *
          gaussianSmoothed σ g (fun r => primeShellPoly (S r) a t) ≤
      (c0 + V_b) * Real.exp (2 * V_low) *
        (∫ z : Fin K → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v)) +
      ((∫ u : Fin K → ℝ, g u) / (2 * Real.pi) ^ K) *
        ((Real.sqrt (2 * Real.pi) / σ) ^ K *
            (E_mv + E_tay + (c0 + V_b) * Real.exp (2 * V_low) * E_bess) +
          (E_hf + (c0 + V_b) * Real.exp (2 * V_low) * 2 * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K)) := by
  intro P_Z P_all V_low V_b M_low M_b M_Z E_mv E_tay E_bess E_hf
  have hdisj_low_Z : Disjoint S_low P_Z := Finset.disjoint_left.mpr fun p hp hpZ => by
    obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hpZ
    exact Finset.disjoint_left.mp (hdisj_low r) hp hpr
  have hP_prime : ∀ p ∈ P_all, Nat.Prime p := fun p hp => (hP_all p hp).1
  have hP_le : ∀ p ∈ P_all, p ≤ B := fun p hp => (hP_all p hp).2
  set L1 : ℝ := ∫ u : Fin K → ℝ, g u
  have hL1_nn : 0 ≤ L1 := integral_nonneg hg_nn
  have hVb_nn : 0 ≤ V_b := Finset.sum_nonneg fun _ _ => by positivity
  let a_low_ext : ℕ → ℝ := fun p => if p ∈ S_low then a_low p else 0
  have hlow_t_eq : ∀ t : ℝ, primeShellPoly S_low a_low t = primeShellPoly P_all a_low_ext t := fun t => by
    unfold primeShellPoly; dsimp only [P_all]; rw [Finset.sum_union hdisj_low_Z]
    have h1 : ∑ p ∈ S_low, a_low_ext p / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) =
        ∑ p ∈ S_low, a_low p / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) :=
      Finset.sum_congr rfl fun p hp => by simp [a_low_ext, hp]
    have h2 : ∑ p ∈ P_Z, a_low_ext p / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [a_low_ext, Finset.disjoint_right.mp hdisj_low_Z hp]
    rw [h1, h2, add_zero]
  have hMlow_eq : ∑ p ∈ P_all, |a_low_ext p| / Real.sqrt (p : ℝ) = M_low := by
    dsimp only [P_all, M_low]; rw [Finset.sum_union hdisj_low_Z]
    have h1 : ∑ p ∈ S_low, |a_low_ext p| / Real.sqrt (p : ℝ) = ∑ p ∈ S_low, |a_low p| / Real.sqrt (p : ℝ) :=
      Finset.sum_congr rfl fun p hp => by simp [a_low_ext, hp]
    have h2 : ∑ p ∈ P_Z, |a_low_ext p| / Real.sqrt (p : ℝ) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [a_low_ext, Finset.disjoint_right.mp hdisj_low_Z hp]
    rw [h1, h2, add_zero]
  have hVlow_eq : shellVar P_all a_low_ext = V_low := by
    dsimp only [P_all, V_low]; unfold shellVar; rw [Finset.sum_union hdisj_low_Z]
    have h1 : ∑ p ∈ S_low, (a_low_ext p) ^ 2 / (p : ℝ) = ∑ p ∈ S_low, (a_low p) ^ 2 / (p : ℝ) :=
      Finset.sum_congr rfl fun p hp => by simp [a_low_ext, hp]
    have h2 : ∑ p ∈ P_Z, (a_low_ext p) ^ 2 / (p : ℝ) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [a_low_ext, Finset.disjoint_right.mp hdisj_low_Z hp]
    rw [h1, h2, add_zero]
  let W_t : ℝ → ℝ := fun t => (realTruncExp R_low (primeShellPoly S_low a_low t)) ^ 2 *
      (c0 + (primeShellSinPoly P_all b t) ^ 2)
  let W_rand : (P_all → ℝ) → ℝ := fun θ => (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 *
      (c0 + (steinhausSinPoly P_all b θ) ^ 2)
  let Z_t : ℝ → Fin K → ℝ := fun t r => primeShellPoly (S r) a t
  let Z_rand_Z : (P_Z → ℝ) → Fin K → ℝ := fun φ r =>
    steinhausShellPoly (S r) a (fun p => φ ⟨p.1, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩⟩)
  let Z_rand : (P_all → ℝ) → Fin K → ℝ := fun θ =>
    Z_rand_Z (fun q => θ ⟨q.1, Finset.mem_union_right S_low q.2⟩)
  have hWt_nn : ∀ t, 0 ≤ W_t t := fun t => mul_nonneg (sq_nonneg _) (add_nonneg hc0 (sq_nonneg _))
  have hWr_nn : ∀ θ, 0 ≤ W_rand θ := fun θ => mul_nonneg (sq_nonneg _) (add_nonneg hc0 (sq_nonneg _))
  have hWr_bd : E_rand P_all W_rand ≤ (c0 + V_b) * Real.exp (2 * V_low) := by
    have h := weighted_parity_indep_le (R_low := R_low) hc0 S_low P_Z hdisj_low_Z a_low b
      (H := fun _ => (1 : ℝ)) (integrable_const 1) (fun _ => zero_le_one) (fun _ _ => rfl) ⟨1, fun _ => le_rfl⟩
    have h1 : E_rand P_Z (fun _ => (1 : ℝ)) = 1 := by unfold E_rand; simp
    simpa [h1] using h
  have hWt_bd : (1 / T) * ∫ t in T..(2 * T), W_t t ≤ (c0 + V_b) * Real.exp (2 * V_low) + E_mv := by
    have h1 := mv_truncExp_sin_sobolev_bound (R := R_low) hP_prime hB hP_le hT hc0 a_low_ext b
    simp_rw [← hlow_t_eq] at h1; rw [hVlow_eq, hMlow_eq] at h1
    refine h1.trans (add_le_add le_rfl ?_)
    dsimp only [E_mv]
    have hB2q : (B : ℝ) ^ (2 * R_low + 2) ≤ (B : ℝ) ^ (2 * R_low + 2 + 2 * q) := pow_le_pow_right₀ (by exact_mod_cast hB) (by omega)
    have hfac1 : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) * (max 1 (R * M_Z)) ^ (2 * q) := by
      have h1' : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * q + 1 by omega)
      have h2' : (1 : ℝ) ≤ (max 1 (R * M_Z)) ^ (2 * q) := one_le_pow₀ (le_max_left _ _)
      nlinarith
    calc (2 * (B : ℝ) ^ (2 * R_low + 2) / T) * (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (c0 + M_b ^ 2)
        ≤ (2 * (B : ℝ) ^ (2 * R_low + 2 + 2 * q) / T) * (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (c0 + M_b ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB2q (by norm_num)) hT.le) (sq_nonneg _)) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hfac1
  obtain ⟨hsmooth_bd, hsmooth_cont⟩ := gaussianSmoothed_bound_and_measurable hσ hg_nn hg_int
  have hsmooth_nn : ∀ x, 0 ≤ gaussianSmoothed σ g x := fun x => integral_nonneg fun _ => hg_nn _
  have hrand_main : E_rand P_all (fun θ => W_rand θ * gaussianSmoothed σ g (Z_rand θ)) ≤
      (c0 + V_b) * Real.exp (2 * V_low) *
        ((∫ z : Fin K → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v)) +
          (L1 / (2 * Real.pi) ^ K) *
            ((Real.sqrt (2 * Real.pi) / σ) ^ K * E_bess +
              2 * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K)) := by
    have hcZZ : Continuous Z_rand_Z := continuous_pi fun r =>
      (cont_steinhausShellPoly_wg (S r) a).comp
        (continuous_pi fun p => continuous_apply (⟨p.1, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩⟩ : P_Z))
    have hH_int : Integrable (fun φ : P_Z → ℝ => gaussianSmoothed σ g (Z_rand_Z φ)) (steinhausMeasure P_Z) :=
      Integrable.of_bound
        (hsmooth_cont.measurable.comp hcZZ.measurable).aestronglyMeasurable
        (L1 / (Real.sqrt (2 * Real.pi) * σ) ^ K)
        (Filter.Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (hsmooth_nn _)]; exact hsmooth_bd _)
    have hH_even : ∀ (φ : P_Z → ℝ) (q' : P_Z),
        gaussianSmoothed σ g (Z_rand_Z (Function.update φ q' (2 * Real.pi - φ q'))) =
        gaussianSmoothed σ g (Z_rand_Z φ) := fun φ q' => by
      apply congrArg (gaussianSmoothed σ g); ext r; unfold Z_rand_Z steinhausShellPoly
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only
      by_cases hp : p.1 = q'.1
      · have heq : (⟨p.1, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩⟩ : P_Z) = q' := Subtype.ext hp
        rw [heq, Function.update_self, Real.cos_two_pi_sub]
      · have hne : (⟨p.1, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩⟩ : P_Z) ≠ q' := fun h => hp (congrArg Subtype.val h)
        rw [Function.update_of_ne hne]
    have h1 := weighted_parity_indep_le (R_low := R_low) hc0 S_low P_Z hdisj_low_Z a_low b
      hH_int (fun _ => hsmooth_nn _) hH_even ⟨_, fun _ => hsmooth_bd _⟩
    have h2 := steinhaus_smoothed_le_gauss hσ hR S hdisj_S a hv_eq hg_nn hg_int
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  set ghat : (Fin K → ℝ) → ℂ := fun ξ =>
    ∫ u : Fin K → ℝ, ((g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I)))
  have hghat_bd : ∀ ξ, ‖ghat ξ‖ ≤ L1 := fun ξ => by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nn u),
      show -(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I) = ((-(∑ r : Fin K, ξ r * u r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hghat_meas : AEStronglyMeasurable ghat volume := by
    have hjoint : AEStronglyMeasurable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
        (g p.2 : ℂ) * Complex.exp (-(((∑ r : Fin K, p.1 r * p.2 r : ℝ) : ℂ) * Complex.I)))
        (volume.prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_int.aestronglyMeasurable.comp_snd).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (cont_sum_finset_wg fun r _ => ((continuous_apply r).comp continuous_fst).mul
              ((continuous_apply r).comp continuous_snd))).mul continuous_const).neg).aestronglyMeasurable
    exact hjoint.integral_prod_right'
  have hg1 := gauss_prod_integral_w (K := K) (c := σ ^ 2 / 2) (by positivity)
  set ΔW : (Fin K → ℝ) → ℂ := fun ξ =>
    ((1 / (T : ℂ)) * ∫ t in T..(2 * T),
      (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)) -
    (E_rand P_all fun θ =>
      (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I))
  have hΔW_lo : ∀ ξ : Fin K → ℝ, ∑ r : Fin K, (ξ r) ^ 2 ≤ R ^ 2 → ‖ΔW ξ‖ ≤ E_mv + E_tay := fun ξ hξ =>
    weighted_cf_diff_low_freq_le hB hR hT hc0 S_low S hdisj_low hdisj_S hP_all a_low a b hv_eq hV_max hV_nn hξ
  have hΔW_hi : ∀ ξ : Fin K → ℝ, ‖ΔW ξ‖ ≤ 2 * (c0 + V_b) * Real.exp (2 * V_low) + E_mv := fun ξ => by
    have hA : ‖((1 / (T : ℂ)) * ∫ t in T..(2 * T),
        (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I))‖ ≤
        (c0 + V_b) * Real.exp (2 * V_low) + E_mv := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hT.le]
      have h1 : ‖∫ t in T..(2 * T), (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)‖ ≤
          ∫ t in T..(2 * T), W_t t := by
        refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWt_nn t), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hWt_bd
    have hB : ‖E_rand P_all fun θ =>
        (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I)‖ ≤
        (c0 + V_b) * Real.exp (2 * V_low) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have h1 : (∫ θ : P_all → ℝ, ‖(W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I)‖
            ∂(steinhausMeasure P_all)) = E_rand P_all W_rand := by
        unfold E_rand; refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
        dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWr_nn θ), Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h1]; exact hWr_bd
    have hsub := norm_sub_le
      (((1 / (T : ℂ)) * ∫ t in T..(2 * T), (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)))
      (E_rand P_all fun θ => (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I))
    dsimp only [ΔW]; linarith only [hsub, hA, hB]
  have hcWt : Continuous W_t :=
    (((cont_realTruncExp_wg R_low).comp (cont_primeShellPoly_wg S_low a_low)).pow 2).mul
      (continuous_const.add ((cont_primeShellSinPoly_wg P_all b).pow 2))
  have hcWr : Continuous W_rand :=
    (((cont_realTruncExp_wg R_low).comp (cont_steinhausShellPoly_wg P_all a_low_ext)).pow 2).mul
      (continuous_const.add ((cont_steinhausSinPoly_wg P_all b).pow 2))
  have hcZt : ∀ r : Fin K, Continuous (fun t : ℝ => Z_t t r) := fun r =>
    cont_primeShellPoly_wg (S r) a
  have hcZr : ∀ r : Fin K, Continuous (fun θ : P_all → ℝ => Z_rand θ r) := fun r =>
    (cont_steinhausShellPoly_wg (S r) a).comp
      (continuous_pi fun p => continuous_apply (⟨p.1, Finset.mem_union_right S_low (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩)⟩ : P_all))
  have hT_fub : Integrable (fun p : ℝ × (Fin K → ℝ) =>
      (W_t p.1 : ℂ) * Complex.exp (((∑ r : Fin K, p.2 r * Z_t p.1 r : ℝ) : ℂ) * Complex.I) *
        ghat p.2 * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)) : ℝ) : ℂ))
      ((volume.restrict (Set.Ioc T (2 * T))).prod volume) := by
    have hW_int : IntegrableOn (fun t => W_t t * L1) (Set.Ioc T (2 * T)) volume :=
      (hcWt.mul continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine (hW_int.mul_prod hg1.1).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hc1 : Continuous (fun p : ℝ × (Fin K → ℝ) =>
          (W_t p.1 : ℂ) * Complex.exp (((∑ r : Fin K, p.2 r * Z_t p.1 r : ℝ) : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp (hcWt.comp continuous_fst)).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (cont_sum_finset_wg fun r _ => ((continuous_apply r).comp continuous_snd).mul
                ((hcZt r).comp continuous_fst))).mul continuous_const))
      exact (hc1.aestronglyMeasurable.mul hghat_meas.comp_snd).mul
        ((cont_gauss_c_wg (K := K) (σ ^ 2 / 2)).comp continuous_snd).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWt_nn p.1),
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hghat_bd p.2) (hWt_nn p.1)) (Real.exp_pos _).le
  have hR_fub : Integrable (fun p : (P_all → ℝ) × (Fin K → ℝ) =>
      (W_rand p.1 : ℂ) * Complex.exp (((∑ r : Fin K, p.2 r * Z_rand p.1 r : ℝ) : ℂ) * Complex.I) *
        ghat p.2 * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)) : ℝ) : ℂ))
      ((steinhausMeasure P_all).prod volume) := by
    have hW_bd_c : ∃ Cw : ℝ, ∀ θ, W_rand θ ≤ Cw := by
      refine ⟨(∑ n ∈ Finset.range (R_low + 1), M_low ^ n / (Nat.factorial n : ℝ)) ^ 2 * (c0 + M_b ^ 2), fun θ => ?_⟩
      have hbA : |steinhausShellPoly P_all a_low_ext θ| ≤ M_low := by
        rw [← hMlow_eq]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [show ∑ p ∈ P_all, |a_low_ext p| / Real.sqrt (p : ℝ) = ∑ p : P_all, |a_low_ext p.1| / Real.sqrt (p.1 : ℝ) from (Finset.sum_coe_sort P_all _).symm]
        exact Finset.sum_le_sum fun p _ => by
          rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _)
      have hA : (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 ≤
          (∑ n ∈ Finset.range (R_low + 1), M_low ^ n / (Nat.factorial n : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => by
          rw [abs_div, abs_pow, abs_of_nonneg (a := (Nat.factorial n : ℝ)) (Nat.cast_nonneg _)]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbA n) (Nat.cast_nonneg _))) 2
      have hB : |steinhausSinPoly P_all b θ| ≤ M_b := (Finset.abs_sum_le_sum_abs _ _).trans (by
        rw [show M_b = ∑ p : P_all, |b p.1| / Real.sqrt (p.1 : ℝ) from (Finset.sum_coe_sort P_all _).symm]
        exact Finset.sum_le_sum fun p _ => by
          rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_sin_le_one _))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hB 2; rw [sq_abs] at hsq
      exact mul_le_mul hA (by linarith) (add_nonneg hc0 (sq_nonneg _)) (sq_nonneg _)
    obtain ⟨Cw, hCw⟩ := hW_bd_c
    have hW_int : Integrable (fun θ : P_all → ℝ => W_rand θ * L1) (steinhausMeasure P_all) :=
      Integrable.of_bound (hcWr.mul continuous_const).aestronglyMeasurable
        (Cw * L1) (Filter.Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hWr_nn θ) hL1_nn)]
          exact mul_le_mul_of_nonneg_right (hCw θ) hL1_nn)
    refine (hW_int.mul_prod hg1.1).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hc1 : Continuous (fun p : (P_all → ℝ) × (Fin K → ℝ) =>
          (W_rand p.1 : ℂ) * Complex.exp (((∑ r : Fin K, p.2 r * Z_rand p.1 r : ℝ) : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp (hcWr.comp continuous_fst)).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (cont_sum_finset_wg fun r _ => ((continuous_apply r).comp continuous_snd).mul
                ((hcZr r).comp continuous_fst))).mul continuous_const))
      exact (hc1.aestronglyMeasurable.mul hghat_meas.comp_snd).mul
        ((cont_gauss_c_wg (K := K) (σ ^ 2 / 2)).comp continuous_snd).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWr_nn p.1),
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hghat_bd p.2) (hWr_nn p.1)) (Real.exp_pos _).le
  have hdiff_eq : ((1 / T) * ∫ t in T..(2 * T), W_t t * gaussianSmoothed σ g (Z_t t)) -
        E_rand P_all (fun θ => W_rand θ * gaussianSmoothed σ g (Z_rand θ)) =
      Complex.re ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
        ΔW ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by
    have hT_eq : (1 / T) * ∫ t in T..(2 * T), W_t t * gaussianSmoothed σ g (Z_t t) =
        Complex.re ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
          ((1 / (T : ℂ)) * ∫ t in T..(2 * T), (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)) *
            ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hpt : ∀ t, W_t t * gaussianSmoothed σ g (Z_t t) =
          Complex.re ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
            (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I) *
              ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := fun t => by
        rw [gaussianSmoothed_fourier_eq hσ hg_int (Z_t t), ← Complex.re_ofReal_mul]
        apply congrArg Complex.re
        rw [show (W_t t : ℂ) * ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ, _) =
            ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ((W_t t : ℂ) * ∫ ξ, _)) by ring, ← integral_const_mul]
        apply congrArg (((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ·))
        exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
      simp_rw [hpt]
      have hT_int : Integrable (fun t : ℝ => (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
          (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I) *
            ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ))
          (volume.restrict (Set.Ioc T (2 * T))) := hT_fub.integral_prod_left.const_mul _
      rw [show (∫ t in Set.Ioc T (2 * T), Complex.re ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
            (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I) *
              ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ))) =
          ∫ t in Set.Ioc T (2 * T), Complex.reCLM ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
            (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I) *
              ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) from rfl,
        Complex.reCLM.integral_comp_comm hT_int]
      change (1 / T) * Complex.re _ = _
      rw [← Complex.re_ofReal_mul]; apply congrArg Complex.re
      rw [integral_const_mul, mul_left_comm ((1 / T : ℝ) : ℂ)]
      apply congrArg (((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ·))
      rw [Complex.ofReal_div, Complex.ofReal_one, MeasureTheory.integral_integral_swap
          (f := fun t ξ => (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I) *
            ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) hT_fub, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [integral_mul_const, integral_mul_const, intervalIntegral.integral_of_le (by linarith)]; ring
    have hR_eq : E_rand P_all (fun θ => W_rand θ * gaussianSmoothed σ g (Z_rand θ)) =
        Complex.re ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
          (E_rand P_all fun θ => (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I)) *
            ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by
      unfold E_rand
      have hpt : ∀ θ, W_rand θ * gaussianSmoothed σ g (Z_rand θ) =
          Complex.re ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
            (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I) *
              ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := fun θ => by
        rw [gaussianSmoothed_fourier_eq hσ hg_int (Z_rand θ), ← Complex.re_ofReal_mul]
        apply congrArg Complex.re
        rw [show (W_rand θ : ℂ) * ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ, _) =
            ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ((W_rand θ : ℂ) * ∫ ξ, _)) by ring, ← integral_const_mul]
        apply congrArg (((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ·))
        exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
      simp_rw [hpt]
      have hR_int : Integrable (fun θ : P_all → ℝ => (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
          (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I) *
            ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ))
          (steinhausMeasure P_all) := hR_fub.integral_prod_left.const_mul _
      rw [show (∫ θ : P_all → ℝ, Complex.re ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
            (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I) *
              ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) ∂(steinhausMeasure P_all)) =
          ∫ θ : P_all → ℝ, Complex.reCLM ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
            (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I) *
              ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) ∂(steinhausMeasure P_all) from rfl,
        Complex.reCLM.integral_comp_comm hR_int]
      change Complex.re _ = _; apply congrArg Complex.re
      rw [integral_const_mul]; apply congrArg (((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ·))
      rw [MeasureTheory.integral_integral_swap hR_fub]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [integral_mul_const, integral_mul_const]
    rw [hT_eq, hR_eq, ← Complex.sub_re, ← mul_sub]
    apply congrArg Complex.re; apply congrArg (((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ·))
    have h1 : Integrable (fun ξ : Fin K → ℝ =>
        ((1 / (T : ℂ)) * ∫ t in T..(2 * T), (W_t t : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) volume := by
      refine (hT_fub.integral_prod_right.const_mul (1 / (T : ℂ))).congr (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [integral_mul_const, integral_mul_const, intervalIntegral.integral_of_le (by linarith)]; ring
    have h2 : Integrable (fun ξ : Fin K → ℝ =>
        (E_rand P_all fun θ => (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I)) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) volume := by
      refine hR_fub.integral_prod_right.congr (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only [E_rand]; rw [integral_mul_const, integral_mul_const]
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only [ΔW]; ring)
  have hΔW_meas : AEStronglyMeasurable ΔW volume := by
    have h1j : Continuous (fun p : (Fin K → ℝ) × ℝ =>
        (W_t p.2 : ℂ) * Complex.exp (((∑ r : Fin K, p.1 r * Z_t p.2 r : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp (hcWt.comp continuous_snd)).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (cont_sum_finset_wg fun r _ => ((continuous_apply r).comp continuous_fst).mul
              ((hcZt r).comp continuous_snd))).mul continuous_const))
    have h1 : AEStronglyMeasurable (fun ξ : Fin K → ℝ =>
        (1 / (T : ℂ)) * ∫ t in Set.Ioc T (2 * T), (W_t t : ℂ) *
          Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)) volume :=
      aestronglyMeasurable_const.mul h1j.aestronglyMeasurable.integral_prod_right'
    have h2j : Continuous (fun p : (Fin K → ℝ) × (P_all → ℝ) =>
        (W_rand p.2 : ℂ) * Complex.exp (((∑ r : Fin K, p.1 r * Z_rand p.2 r : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp (hcWr.comp continuous_snd)).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (cont_sum_finset_wg fun r _ => ((continuous_apply r).comp continuous_fst).mul
              ((hcZr r).comp continuous_snd))).mul continuous_const))
    have h2 : AEStronglyMeasurable (fun ξ : Fin K → ℝ =>
        E_rand P_all fun θ => (W_rand θ : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * Z_rand θ r : ℝ) : ℂ) * Complex.I)) volume :=
      h2j.aestronglyMeasurable.integral_prod_right'
    have h1' : (fun ξ : Fin K → ℝ => (1 / (T : ℂ)) * ∫ t in T..(2 * T), (W_t t : ℂ) *
          Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I)) =
        fun ξ => (1 / (T : ℂ)) * ∫ t in Set.Ioc T (2 * T), (W_t t : ℂ) *
          Complex.exp (((∑ r : Fin K, ξ r * Z_t t r : ℝ) : ℂ) * Complex.I) := by
      ext ξ; rw [intervalIntegral.integral_of_le (by linarith)]
    exact (h1' ▸ h1).sub h2
  have hmv_diff := fourier_tail_integral_le_w (R := R) hσ hL1_nn (by positivity) (by positivity)
    hΔW_meas hghat_meas hghat_bd hΔW_lo hΔW_hi
  have hstep3 : ((1 / T) * ∫ t in T..(2 * T), W_t t * gaussianSmoothed σ g (Z_t t)) -
        E_rand P_all (fun θ => W_rand θ * gaussianSmoothed σ g (Z_rand θ)) ≤
      (L1 / (2 * Real.pi) ^ K) * ((Real.sqrt (2 * Real.pi) / σ) ^ K * (E_mv + E_tay) + E_hf) := by
    rw [hdiff_eq]; exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hmv_diff)
  linarith only [hstep3, hrand_main]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `WeightedMVGaussian`: exercises `mv_weighted_gaussian_smoothed_transfer`
at `K = 1, S_low = {2}, S 0 = {3}, B = 3, R_low = 1, q = 1, σ = 1, R = 1, T = 10, c0 = 1`. -/
example :
    ∃ C : ℝ, (1 / (10 : ℝ)) * ∫ t in (10 : ℝ)..(2 * 10),
        (realTruncExp 1 (primeShellPoly {2} (fun _ => 1) t)) ^ 2 *
          (1 + (primeShellSinPoly ({2} ∪ Finset.univ.biUnion (fun _ : Fin 1 => ({3} : Finset ℕ))) (fun _ => 1) t) ^ 2) *
          gaussianSmoothed 1 (fun u : Fin 1 → ℝ => Real.exp (-(u 0) ^ 2)) (fun _ => primeShellPoly {3} (fun _ => 1) t) ≤ C := by
  have hg_int : Integrable (fun u : Fin 1 → ℝ => Real.exp (-(u 0) ^ 2)) volume := by
    have heq : (fun u : Fin 1 → ℝ => Real.exp (-(u 0) ^ 2)) = fun u => ∏ i : Fin 1, Real.exp (-(1 : ℝ) * (u i) ^ 2) := by
      ext u; simp
    rw [heq]
    exact Integrable.fintype_prod (f := fun (_ : Fin 1) (t : ℝ) => Real.exp (-(1 : ℝ) * t ^ 2))
      (fun _ => integrable_exp_neg_mul_sq one_pos)
  exact ⟨_, mv_weighted_gaussian_smoothed_transfer (K := 1) (B := 3) (R_low := 1) (q := 1)
    (σ := 1) (R := 1) (T := 10) (c0 := 1) (by omega) le_rfl one_pos one_pos (by norm_num) zero_le_one
    {2} (fun _ => {3}) (fun _ => by decide) (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> exact ⟨by decide, by omega⟩)
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (v := fun _ => ⟨shellVar {3} (fun _ => 1), by unfold shellVar; positivity⟩)
    (fun _ => rfl) (V_max := shellVar {3} (fun _ => 1)) (fun _ => le_rfl)
    (by unfold shellVar; positivity) (fun _ => (Real.exp_pos _).le) hg_int⟩

end BallotBessel.OmniSqrt2
