/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MVCharFunCompare
import BallotBessel.ProbEngine.GaussianWalkCore
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Multivariate Gaussian-Smoothed MV Transfer

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
Fourier-inversion & convolution transfer from disjoint prime shells `Z_t` to `stdWalkMeasure K`:
1. `gaussianSmoothed_fourier_eq`: exact `K`-dim Fourier representation of `gaussianSmoothed σ g`;
2. `integral_gaussianSmoothed_eq_stdWalkMeasure`: exact Gaussian convolution recovery of `stdWalkMeasure K`;
3. `mv_gaussian_smoothed_transfer`: quantitative MV-to-Gaussian expectation transfer.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Complex Real Finset MeasureTheory Set Filter ProbabilityTheory
open MultiscaleBulk.Bulk
open BallotBessel.ProbEngine (halfGauss stdWalkMeasure)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-- Product Gaussian measure `N(0, diag(v))` on `Fin K → ℝ`. -/
def prodGaussMeasure {K : ℕ} (v : Fin K → ℝ≥0) : Measure (Fin K → ℝ) :=
  Measure.pi fun r : Fin K => gaussianReal 0 (v r)

/-- Isotropic Gaussian smoothing `g_σ(x) = E_η[g (x + η)]` (`η ~ N(0, σ² I_K)`). -/
def gaussianSmoothed {K : ℕ} (σ : ℝ) (g : (Fin K → ℝ) → ℝ) (x : Fin K → ℝ) : ℝ :=
  ∫ η : Fin K → ℝ, g (x + η) ∂(prodGaussMeasure fun _ : Fin K => ⟨σ ^ 2, sq_nonneg σ⟩)

private lemma prodGaussMeasure_const_eq_withDensity {K : ℕ} {v0 : ℝ≥0} (hv0 : v0 ≠ 0) :
    prodGaussMeasure (fun _ : Fin K => v0) =
      (volume : Measure (Fin K → ℝ)).withDensity (fun η : Fin K → ℝ =>
        ∏ r : Fin K, gaussianPDF 0 v0 (η r)) := by
  unfold prodGaussMeasure
  refine Measure.pi_eq (μ := fun _ : Fin K => gaussianReal 0 v0)
    (μ' := (volume : Measure (Fin K → ℝ)).withDensity (fun η : Fin K → ℝ =>
      ∏ r : Fin K, gaussianPDF 0 v0 (η r))) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun η : Fin K → ℝ => ∏ r : Fin K, gaussianPDF 0 v0 (η r)) =
      fun η : Fin K → ℝ => ∏ r : Fin K, (s r).indicator (gaussianPDF 0 v0) (η r) := by
    ext η
    by_cases hη : η ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hη]
      exact Finset.prod_congr rfl fun r _ => (Set.indicator_of_mem (hη r (Set.mem_univ r)) _).symm
    · rw [Set.indicator_of_notMem hη]
      simp only [Set.mem_univ_pi, not_forall] at hη
      rcases hη with ⟨r₀, hr₀⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ r₀) (Set.indicator_of_notMem hr₀ _)
  rw [hind]
  have hpi : ∫⁻ η : Fin K → ℝ, ∏ r : Fin K, (s r).indicator (gaussianPDF 0 v0) (η r) ∂volume =
      ∏ r : Fin K, ∫⁻ t : ℝ, (s r).indicator (gaussianPDF 0 v0) t ∂volume := by
    let f : Fin K → ℝ → ℝ := fun r t => (s r).indicator (gaussianPDFReal 0 v0) t
    have hf_nn : ∀ r t, 0 ≤ f r t := fun r t =>
      Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 v0 _) t
    have hf_int : ∀ r, Integrable (f r) volume := fun r =>
      (integrable_gaussianPDFReal 0 v0).indicator (hs r)
    have hpt1 : ∀ η : Fin K → ℝ, ∏ r : Fin K, (s r).indicator (gaussianPDF 0 v0) (η r) =
        ENNReal.ofReal (∏ r : Fin K, f r (η r)) := fun η => by
      rw [ENNReal.ofReal_prod_of_nonneg fun r _ => hf_nn r (η r)]
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hr : η r ∈ s r
      · simp [f, hr, gaussianPDF]
      · simp [f, hr]
    have hpt2 : ∀ r : Fin K, ∀ t : ℝ, (s r).indicator (gaussianPDF 0 v0) t = ENNReal.ofReal (f r t) := fun r t => by
      by_cases hr : t ∈ s r <;> simp [f, hr, gaussianPDF]
    simp_rw [hpt1, hpt2]
    have hvol : (volume : Measure (Fin K → ℝ)) = Measure.pi (fun _ : Fin K => (volume : Measure ℝ)) := rfl
    rw [hvol, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf_int)
        (Filter.Eventually.of_forall fun η => Finset.prod_nonneg fun r _ => hf_nn r (η r)),
      MeasureTheory.integral_fintype_prod_eq_prod f,
      ENNReal.ofReal_prod_of_nonneg fun r _ => integral_nonneg (hf_nn r)]
    refine Finset.prod_congr rfl fun r _ => ?_
    exact ofReal_integral_eq_lintegral_ofReal (hf_int r) (Filter.Eventually.of_forall (hf_nn r))
  rw [hpi]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [lintegral_indicator (hs r), gaussianReal_of_var_ne_zero 0 hv0, withDensity_apply _ (hs r)]

/-- **Exact `K`-Dim Fourier Representation of `gaussianSmoothed` (`gaussianSmoothed_fourier_eq`):**
For any `σ > 0` and integrable `g : (Fin K → ℝ) → ℝ`:
`gaussianSmoothed σ g x = ((2π)^{-K} ∫_ξ exp(i ⟨ξ, x⟩) (∫_u g(u) exp(-i ⟨ξ, u⟩) du) exp(-σ² ‖ξ‖₂² / 2) dξ).re`. -/
theorem gaussianSmoothed_fourier_eq {K : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : (Fin K → ℝ) → ℝ} (hg_int : Integrable g volume) (x : Fin K → ℝ) :
    gaussianSmoothed σ g x =
      (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        Complex.exp (((∑ r : Fin K, ξ r * x r : ℝ) : ℂ) * Complex.I) *
          (∫ u : Fin K → ℝ, ((g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I)))) *
          ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)).re := by
  set v0 : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v0 ≠ 0 := by
    intro h0; have : σ ^ 2 = 0 := congrArg NNReal.toReal h0; nlinarith
  -- Rewrite `gaussianSmoothed` as Lebesgue convolution `∫ u, g u * ∏_r N_σ(u_r - x_r) du`
  have hconv : gaussianSmoothed σ g x =
      ∫ u : Fin K → ℝ, g u * ∏ r : Fin K, ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(u r - x r) ^ 2 / (2 * σ ^ 2))) := by
    unfold gaussianSmoothed
    have hm : Measurable (fun η : Fin K → ℝ => ∏ r : Fin K, gaussianPDF 0 v0 (η r)) :=
      Finset.measurable_prod _ fun r _ => (measurable_gaussianPDF 0 v0).comp (measurable_pi_apply r)
    rw [prodGaussMeasure_const_eq_withDensity hv_ne, integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun η => ENNReal.prod_lt_top fun r _ => gaussianPDF_lt_top)]
    have hrew : ∫ η : Fin K → ℝ, (∏ r : Fin K, gaussianPDF 0 v0 (η r)).toReal • g (x + η) =
        ∫ u : Fin K → ℝ, (∏ r : Fin K, gaussianPDF 0 v0 (u r - x r)).toReal • g u := by
      rw [← MeasureTheory.integral_add_left_eq_self
        (fun η : Fin K → ℝ => (∏ r : Fin K, gaussianPDF 0 v0 (η r)).toReal • g (x + η)) (-x)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp [sub_eq_add_neg, add_comm]
    rw [hrew]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm, ENNReal.toReal_prod]
    congr 1; refine Finset.prod_congr rfl fun r _ => ?_
    rw [toReal_gaussianPDF, gaussianPDFReal_def]; simp only [sub_zero]; rfl
  -- Pointwise kernel Fourier identity for each `u`
  have hker : ∀ u : Fin K → ℝ,
      ((∏ r : Fin K, ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(u r - x r) ^ 2 / (2 * σ ^ 2))) : ℝ) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        Complex.exp (((∑ r : Fin K, ξ r * (x r - u r) : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := fun u => by
    have h1d : ∀ r : Fin K,
        (((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(u r - x r) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ ξ : ℝ,
          Complex.exp (((ξ * (x r - u r) : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-(σ ^ 2 * ξ ^ 2 / 2)) : ℝ) : ℂ) := fun r => by
      have h1 := integral_cexp_quadratic (b := -((σ ^ 2 / 2 : ℝ) : ℂ))
        (by simp only [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]; positivity)
        (((x r - u r : ℝ) : ℂ) * Complex.I) 0
      have hint_eq : ∫ ξ : ℝ, Complex.exp (((ξ * (x r - u r) : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-(σ ^ 2 * ξ ^ 2 / 2)) : ℝ) : ℂ) =
          ∫ ξ : ℝ, Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2 +
            (((x r - u r : ℝ) : ℂ) * Complex.I) * (ξ : ℂ) + 0) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hint_eq, h1]
      have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      have harg : (0 : ℂ) - (((x r - u r : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * -((σ ^ 2 / 2 : ℝ) : ℂ)) =
          ((-(u r - x r) ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) := by
        push_cast; rw [mul_pow, Complex.I_sq]; field_simp [hσc]; ring
      have hpi : (Real.pi : ℂ) / -(-((σ ^ 2 / 2 : ℝ) : ℂ)) = ((2 * Real.pi / σ ^ 2 : ℝ) : ℂ) := by
        push_cast; field_simp [hσc]
      rw [harg, hpi, ← Complex.ofReal_exp, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity)]
      have hfac : ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ : ℝ) =
          (1 / (2 * Real.pi)) * (2 * Real.pi / σ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
        have hrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
        field_simp [Real.pi_pos.ne', hσ.ne', hrt.ne']; nlinarith only [hsq]
      rw [hfac]; push_cast; ring
    rw [Complex.ofReal_prod]
    simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    · push_cast; rfl
    · rw [← MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun (r : Fin K) (ξ : ℝ) =>
          Complex.exp (((ξ * (x r - u r) : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-(σ ^ 2 * ξ ^ 2 / 2)) : ℝ) : ℂ))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod, ← Real.exp_sum]
      congr 1
      · congr 1; rw [Complex.ofReal_sum, Finset.sum_mul]
      · congr 2; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
  -- Apply Fubini to swap `∫ u` and `∫ ξ`
  have hfub_int : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
      (g p.1 : ℂ) * Complex.exp (((∑ r : Fin K, p.2 r * (x r - p.1 r) : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)) : ℝ) : ℂ)) (volume.prod volume) := by
    have hgauss_int : Integrable (fun ξ : Fin K → ℝ => Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2))) volume := by
      have heq : (fun ξ : Fin K → ℝ => Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2))) =
          fun ξ => ∏ r : Fin K, Real.exp (-(σ ^ 2 / 2) * (ξ r) ^ 2) := by
        ext ξ; rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      rw [heq]
      exact Integrable.fintype_prod (f := fun (_ : Fin K) (t : ℝ) => Real.exp (-(σ ^ 2 / 2) * t ^ 2))
        (fun _ => integrable_exp_neg_mul_sq (by positivity))
    have hprod_int : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
        ‖g p.1‖ * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2))) (volume.prod volume) :=
      hg_int.norm.mul_prod hgauss_int
    refine hprod_int.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hg_int.aestronglyMeasurable.comp_fst)).mul
        (by fun_prop : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
          Complex.exp (((∑ r : Fin K, p.2 r * (x r - p.1 r) : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable).mul
        (by fun_prop : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
          ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)) : ℝ) : ℂ)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcmplx : ((gaussianSmoothed σ g x : ℝ) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        Complex.exp (((∑ r : Fin K, ξ r * x r : ℝ) : ℂ) * Complex.I) *
          (∫ u : Fin K → ℝ, ((g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I)))) *
          ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by
    have hint_conv : Integrable (fun u : Fin K → ℝ => g u * ∏ r : Fin K,
        ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(u r - x r) ^ 2 / (2 * σ ^ 2)))) volume := by
      refine (hg_int.norm.const_mul ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ K)).mono'
        (hg_int.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => ?_)
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (Finset.sum_nonpos fun r _ => by
        have : 0 ≤ (u r - x r) ^ 2 / (2 * σ ^ 2) := by positivity
        rw [neg_div]; linarith))
    have hcc := Complex.ofRealCLM.integral_comp_comm hint_conv
    simp only [Complex.ofRealCLM_apply] at hcc
    rw [hconv, ← hcc]
    have hstep1 : ∫ u : Fin K → ℝ, ((g u * ∏ r : Fin K, ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (-(u r - x r) ^ 2 / (2 * σ ^ 2))) : ℝ) : ℂ) =
        (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ u : Fin K → ℝ, ∫ ξ : Fin K → ℝ,
          (g u : ℂ) * Complex.exp (((∑ r : Fin K, ξ r * (x r - u r) : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [Complex.ofReal_mul, hker u, ← mul_assoc, mul_comm ((g u : ℂ)), mul_assoc, ← integral_const_mul]
      apply congrArg ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ·)
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only; ring)
    rw [hstep1, integral_integral_swap hfub_int]
    apply congrArg ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ·)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [integral_mul_const]
    apply congrArg (· * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ))
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have hexp_split : Complex.exp (((∑ r : Fin K, ξ r * (x r - u r) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((∑ r : Fin K, ξ r * x r : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1
      have hsum : ∑ r : Fin K, ξ r * (x r - u r) = (∑ r : Fin K, ξ r * x r) - ∑ r : Fin K, ξ r * u r := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsum]; push_cast; ring
    rw [hexp_split]; ring
  have hre := congrArg Complex.re hcmplx
  simpa using hre

private lemma charfun_prodGaussMeasure {K : ℕ} {v : Fin K → ℝ≥0} (hv : ∀ r : Fin K, v r ≠ 0)
    (ξ : Fin K → ℝ) :
    ∫ z : Fin K → ℝ, Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I)
      ∂(prodGaussMeasure v) =
      ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ) := by
  unfold prodGaussMeasure
  have hsplit : ∀ z : Fin K → ℝ,
      Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) =
        ∏ r : Fin K, Complex.exp (((ξ r * z r : ℝ) : ℂ) * Complex.I) := fun z => by
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hsplit]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (r : Fin K) (t : ℝ) => Complex.exp (((ξ r * t : ℝ) : ℂ) * Complex.I))]
  have h1d : ∀ r : Fin K,
      ∫ t : ℝ, Complex.exp (((ξ r * t : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 (v r)) =
        ((Real.exp (-((1 / 2 : ℝ) * (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ) := fun r => by
    have hvr_pos : (0 : ℝ) < (v r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv r))
    rw [gaussianReal_of_var_ne_zero 0 (hv r),
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 (v r))
        (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    have hrew : (fun t : ℝ => (gaussianPDF 0 (v r) t).toReal • Complex.exp (((ξ r * t : ℝ) : ℂ) * Complex.I)) =
        fun t : ℝ => (((Real.sqrt (2 * Real.pi * (v r : ℝ)))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-((1 / (2 * (v r : ℝ)) : ℝ) : ℂ) * (t : ℂ) ^ 2 +
            (((ξ r : ℝ) : ℂ) * Complex.I) * (t : ℂ) + 0) := by
      ext t
      rw [toReal_gaussianPDF, gaussianPDFReal_def, Complex.real_smul]; dsimp only
      rw [sub_zero, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hrew, integral_const_mul, integral_cexp_quadratic (by simp only [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]; positivity)]
    have hvc : ((v r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvr_pos.ne'
    have harg : (0 : ℂ) - (((ξ r : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * -((1 / (2 * (v r : ℝ)) : ℝ) : ℂ)) =
        ((-((1 / 2 : ℝ) * (v r : ℝ) * (ξ r) ^ 2) : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, Complex.I_sq]; field_simp [hvc]; ring
    have hpi : (Real.pi : ℂ) / -(-((1 / (2 * (v r : ℝ)) : ℝ) : ℂ)) = ((2 * Real.pi * (v r : ℝ) : ℝ) : ℂ) := by
      push_cast; field_simp [hvc]
    rw [harg, hpi, ← Complex.ofReal_exp, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.sqrt_eq_rpow, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', Complex.ofReal_one, one_mul]
  simp_rw [h1d, ← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- **Exact Gaussian Convolution Recovery of `stdWalkMeasure K`:**
When `v r + σ² = 1 / 2` (`0 < v r`, `0 < σ`), averaging `gaussianSmoothed σ g` against
`prodGaussMeasure v` equals `∫ u, g u ∂(stdWalkMeasure K)` identically. -/
theorem integral_gaussianSmoothed_eq_stdWalkMeasure {K : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {v : Fin K → ℝ≥0} (hv0 : ∀ r : Fin K, v r ≠ 0) (hv : ∀ r : Fin K, (v r : ℝ) + σ ^ 2 = 1 / 2)
    {g : (Fin K → ℝ) → ℝ} (hg_int : Integrable g volume) :
    ∫ z : Fin K → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v) =
      ∫ u : Fin K → ℝ, g u ∂(stdWalkMeasure K) := by
  have : IsProbabilityMeasure (prodGaussMeasure v) := by unfold prodGaussMeasure; infer_instance
  have hL1 : ∀ ξ : Fin K → ℝ,
      ‖∫ u : Fin K → ℝ, ((g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I)))‖ ≤
        ∫ u : Fin K → ℝ, ‖g u‖ := fun ξ => by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, show -(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I) =
        ((-(∑ r : Fin K, ξ r * u r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hgauss_int : Integrable (fun ξ : Fin K → ℝ => Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2))) volume := by
    have heq : (fun ξ : Fin K → ℝ => Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2))) =
        fun ξ => ∏ r : Fin K, Real.exp (-(σ ^ 2 / 2) * (ξ r) ^ 2) := by
      ext ξ; rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [heq]
    exact Integrable.fintype_prod (f := fun (_ : Fin K) (t : ℝ) => Real.exp (-(σ ^ 2 / 2) * t ^ 2))
      (fun _ => integrable_exp_neg_mul_sq (by positivity))
  set ghat : (Fin K → ℝ) → ℂ := fun ξ =>
    ∫ u : Fin K → ℝ, ((g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I)))
  have hghat_meas : AEStronglyMeasurable ghat volume := by
    have hprod_meas : AEStronglyMeasurable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
        (g p.2 : ℂ) * Complex.exp (-(((∑ r : Fin K, p.1 r * p.2 r : ℝ) : ℂ) * Complex.I))) (volume.prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hg_int.aestronglyMeasurable.comp_snd)).mul
        (by fun_prop : Continuous _).aestronglyMeasurable
    exact hprod_meas.integral_prod_right'
  have hfub : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
      Complex.exp (((∑ r : Fin K, p.2 r * p.1 r : ℝ) : ℂ) * Complex.I) *
        ghat p.2 * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)) : ℝ) : ℂ))
      ((prodGaussMeasure v).prod volume) := by
    have hdom : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
        (∫ u : Fin K → ℝ, ‖g u‖) * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)))
        ((prodGaussMeasure v).prod volume) :=
      (integrable_const (∫ u : Fin K → ℝ, ‖g u‖)).mul_prod hgauss_int
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact ((by fun_prop : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
          Complex.exp (((∑ r : Fin K, p.2 r * p.1 r : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable.mul
        hghat_meas.comp_snd).mul (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hL1 p.2) (Real.exp_pos _).le
  -- Evaluate LHS via `gaussianSmoothed_fourier_eq` + Fubini + `charfun_prodGaussMeasure`
  have hlhs : ∫ z : Fin K → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v) =
      (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        ghat ξ * ((Real.exp (-((1 / 4 : ℝ) * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)).re := by
    simp_rw [gaussianSmoothed_fourier_eq hσ hg_int]
    have hint_c : Integrable (fun z : Fin K → ℝ =>
        (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
          Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) *
            ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)))
        (prodGaussMeasure v) := hfub.integral_prod_left.const_mul _
    have hre_comm := Complex.reCLM.integral_comp_comm hint_c
    simp only [Complex.reCLM_apply] at hre_comm
    refine hre_comm.trans ?_
    apply congrArg Complex.re
    rw [integral_const_mul, integral_integral_swap hfub]
    apply congrArg ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ·)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hrew : (fun z : Fin K → ℝ => Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) =
        fun z => Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) *
          (ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by
      ext z; ring
    dsimp only
    rw [hrew, integral_mul_const, charfun_prodGaussMeasure hv0 ξ, ← mul_assoc, mul_comm _ (ghat ξ), mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    have hsum : (1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2 + σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2 =
        (1 / 4 : ℝ) * ∑ r : Fin K, (ξ r) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by nlinarith [hv r]
    linarith
  -- Evaluate RHS via `gaussianSmoothed_fourier_eq` at `x = 0`, `σ_tot = 1 / √2`
  have hrhs : ∫ u : Fin K → ℝ, g u ∂(stdWalkMeasure K) =
      (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        ghat ξ * ((Real.exp (-((1 / 4 : ℝ) * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)).re := by
    have hσ2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hstd : gaussianSmoothed (1 / Real.sqrt 2) g 0 = ∫ u : Fin K → ℝ, g u ∂(stdWalkMeasure K) := by
      unfold gaussianSmoothed prodGaussMeasure stdWalkMeasure BallotBessel.ProbEngine.walkMeasure
      have hnn : (⟨(1 / Real.sqrt 2 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = (1 / 2 : ℝ≥0) := by ext; exact hσ2
      simp_rw [zero_add, hnn]
    rw [← hstd, gaussianSmoothed_fourier_eq (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hg_int 0]
    apply congrArg Complex.re
    apply congrArg ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ·)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [ghat]
    have h0 : ∑ r : Fin K, ξ r * (0 : Fin K → ℝ) r = 0 := by simp
    rw [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, hσ2]
    congr 2; congr 1; ring
  rw [hlhs, hrhs]

/-- **Multivariate MV-to-Gaussian Expectation Transfer (`mv_gaussian_smoothed_transfer`):**
Transfers the continuous `[T, 2T]` expectation of `gaussianSmoothed σ g` evaluated on disjoint prime
shells `Z_t r = primeShellPoly (S r) a t` directly to `prodGaussMeasure v` (and hence
`stdWalkMeasure K` when `v r + σ² = 1/2`), with explicit low-frequency (`‖ξ‖₂ ≤ R`) and
1D-product high-frequency (`‖ξ‖₂ > R`) error bounds. -/
theorem mv_gaussian_smoothed_transfer {K : ℕ} {σ R T E_cf : ℝ} (hσ : 0 < σ) (_hR : 0 < R)
    (hT : 0 < T) (hE_nn : 0 ≤ E_cf)
    (S : Fin K → Finset ℕ) (a : ℕ → ℝ) {v : Fin K → ℝ≥0}
    (hv0 : ∀ r : Fin K, v r ≠ 0)
    (hcf_bd : ∀ ξ : Fin K → ℝ, ∑ r : Fin K, (ξ r) ^ 2 ≤ R ^ 2 →
      ‖((1 / (T : ℂ)) * ∫ t in T..(2 * T),
          Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I)) -
        ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ)‖ ≤ E_cf)
    {g : (Fin K → ℝ) → ℝ} (hg_nn : ∀ u, 0 ≤ g u) (hg_int : Integrable g volume) :
    |((1 / T) * ∫ t in T..(2 * T), gaussianSmoothed σ g (fun r => primeShellPoly (S r) a t)) -
      ∫ z : Fin K → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v)| ≤
    ((∫ u : Fin K → ℝ, g u) / (2 * Real.pi) ^ K) *
      ((Real.sqrt (2 * Real.pi) / σ) ^ K * E_cf +
        2 * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K) := by
  have : IsProbabilityMeasure (prodGaussMeasure v) := by unfold prodGaussMeasure; infer_instance
  set L1 : ℝ := ∫ u : Fin K → ℝ, g u
  have hL1_nn : 0 ≤ L1 := integral_nonneg hg_nn
  set ghat : (Fin K → ℝ) → ℂ := fun ξ =>
    ∫ u : Fin K → ℝ, ((g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I)))
  have hghat_bd : ∀ ξ : Fin K → ℝ, ‖ghat ξ‖ ≤ L1 := fun ξ => by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nn u),
      show -(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I) =
        ((-(∑ r : Fin K, ξ r * u r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hghat_meas : AEStronglyMeasurable ghat volume := by
    have hprod_meas : AEStronglyMeasurable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
        (g p.2 : ℂ) * Complex.exp (-(((∑ r : Fin K, p.1 r * p.2 r : ℝ) : ℂ) * Complex.I))) (volume.prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hg_int.aestronglyMeasurable.comp_snd)).mul
        (by fun_prop : Continuous _).aestronglyMeasurable
    exact hprod_meas.integral_prod_right'
  have hgauss_int : ∀ c : ℝ, 0 < c →
      Integrable (fun ξ : Fin K → ℝ => Real.exp (-(c * ∑ r : Fin K, (ξ r) ^ 2))) volume ∧
      ∫ ξ : Fin K → ℝ, Real.exp (-(c * ∑ r : Fin K, (ξ r) ^ 2)) = (Real.sqrt (Real.pi / c)) ^ K := fun c hc => by
    have heq : (fun ξ : Fin K → ℝ => Real.exp (-(c * ∑ r : Fin K, (ξ r) ^ 2))) =
        fun ξ => ∏ r : Fin K, Real.exp (-c * (ξ r) ^ 2) := by
      ext ξ; rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [heq]
    refine ⟨Integrable.fintype_prod (f := fun (_ : Fin K) (t : ℝ) => Real.exp (-c * t ^ 2))
        (fun _ => integrable_exp_neg_mul_sq hc), ?_⟩
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (_ : Fin K) (t : ℝ) => Real.exp (-c * t ^ 2))]
    simp_rw [integral_gaussian c, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcont_Z : ∀ r : Fin K, Continuous (fun t : ℝ => primeShellPoly (S r) a t) := fun r => by
    unfold primeShellPoly; fun_prop
  set Δcf : (Fin K → ℝ) → ℂ := fun ξ =>
    ((1 / (T : ℂ)) * ∫ t in T..(2 * T),
      Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I)) -
    ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ)
  -- Express LHS difference via Fubini as `Re((2π)^{-K} ∫_ξ Δcf ξ * ghat ξ * exp(-σ² ‖ξ‖² / 2) dξ)`
  have hT_fub : Integrable (fun p : ℝ × (Fin K → ℝ) =>
      Complex.exp (((∑ r : Fin K, p.2 r * primeShellPoly (S r) a p.1 : ℝ) : ℂ) * Complex.I) *
        ghat p.2 * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)) : ℝ) : ℂ))
      ((volume.restrict (Set.Ioc T (2 * T))).prod volume) := by
    have hdom : Integrable (fun p : ℝ × (Fin K → ℝ) =>
        L1 * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)))
        ((volume.restrict (Set.Ioc T (2 * T))).prod volume) :=
      (integrableOn_const (by simp : volume (Set.Ioc T (2 * T)) ≠ ⊤)).mul_prod (hgauss_int (σ ^ 2 / 2) (by positivity)).1
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hc1 : Continuous (fun p : ℝ × (Fin K → ℝ) =>
          Complex.exp (((∑ r : Fin K, p.2 r * primeShellPoly (S r) a p.1 : ℝ) : ℂ) * Complex.I)) := by
        unfold primeShellPoly; fun_prop
      exact (hc1.aestronglyMeasurable.mul hghat_meas.comp_snd).mul (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hghat_bd p.2) (Real.exp_pos _).le
  have hG_fub : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
      Complex.exp (((∑ r : Fin K, p.2 r * p.1 r : ℝ) : ℂ) * Complex.I) *
        ghat p.2 * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)) : ℝ) : ℂ))
      ((prodGaussMeasure v).prod volume) := by
    have hdom : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
        L1 * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)))
        ((prodGaussMeasure v).prod volume) :=
      (integrable_const L1).mul_prod (hgauss_int (σ ^ 2 / 2) (by positivity)).1
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact ((by fun_prop : Continuous _).aestronglyMeasurable.mul hghat_meas.comp_snd).mul
        (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hghat_bd p.2) (Real.exp_pos _).le
  have hterm_T : ((1 / T) * ∫ t in T..(2 * T), gaussianSmoothed σ g (fun r => primeShellPoly (S r) a t)) =
      (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        ((1 / (T : ℂ)) * ∫ t in T..(2 * T),
          Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I)) *
        ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)).re := by
    simp_rw [gaussianSmoothed_fourier_eq hσ hg_int, intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
    have hint_t : Integrable (fun t : ℝ => (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)))
        (volume.restrict (Set.Ioc T (2 * T))) := hT_fub.integral_prod_left.const_mul _
    have hre_t := Complex.reCLM.integral_comp_comm hint_t
    simp only [Complex.reCLM_apply] at hre_t
    have hstep_t : (1 / T) * ∫ t in Set.Ioc T (2 * T),
          ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
            Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I) *
              ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ))).re =
        (1 / T) * (∫ t in Set.Ioc T (2 * T),
          (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
            Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I) *
              ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ))).re :=
      congrArg ((1 / T) * ·) hre_t
    refine hstep_t.trans ?_
    have hmul_re : ∀ z : ℂ, (1 / T) * z.re = (((1 / (T : ℂ)) * z)).re := fun z => by
      have : (1 / (T : ℂ)) = ((1 / T : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [hmul_re, integral_const_mul, integral_integral_swap hT_fub, ← mul_assoc,
      mul_comm (1 / (T : ℂ)), mul_assoc, ← integral_const_mul]
    congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hrew : (fun t : ℝ => Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) =
        fun t => Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I) *
          (ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by ext t; ring
    dsimp only
    rw [hrew, integral_mul_const]; ring
  have hterm_G : ∫ z : Fin K → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v) =
      (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ) *
        ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)).re := by
    simp_rw [gaussianSmoothed_fourier_eq hσ hg_int]
    have hint_g : Integrable (fun z : Fin K → ℝ => (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)))
        (prodGaussMeasure v) := hG_fub.integral_prod_left.const_mul _
    have hre_g := Complex.reCLM.integral_comp_comm hint_g
    simp only [Complex.reCLM_apply] at hre_g
    refine hre_g.trans ?_
    apply congrArg Complex.re
    rw [integral_const_mul, integral_integral_swap hG_fub]
    apply congrArg ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ·)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hrew : (fun z : Fin K → ℝ => Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) =
        fun z => Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) *
          (ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by ext z; ring
    dsimp only
    rw [hrew, integral_mul_const, charfun_prodGaussMeasure hv0 ξ]; ring
  have hΔ_bd_all : ∀ ξ : Fin K → ℝ, ‖Δcf ξ‖ ≤ 2 := fun ξ => by
    dsimp only [Δcf]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(1 / (T : ℂ)) * ∫ t in T..(2 * T),
        Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hT.le]
      calc (1 / T) * ‖∫ t in T..(2 * T), _‖
          ≤ (1 / T) * ∫ t in T..(2 * T), ‖Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I)‖ :=
            mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by linarith)) (by positivity)
        _ = (1 / T) * ∫ _t in T..(2 * T), (1 : ℝ) := by
            congr 1; refine intervalIntegral.integral_congr fun t _ => Complex.norm_exp_ofReal_mul_I _
        _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, show 2 * T - T = T by ring, one_div_mul_cancel hT.ne']
    have h2 : ‖((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have : 0 ≤ ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2 := Finset.sum_nonneg fun r _ => by positivity
      linarith
    linarith
  have hint_T_xi : Integrable (fun ξ : Fin K → ℝ =>
      ((1 / (T : ℂ)) * ∫ t in T..(2 * T),
        Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I)) *
      ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) volume := by
    have hsw := hT_fub.integral_prod_right.const_mul (1 / (T : ℂ))
    refine hsw.congr (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
    have hrew : (fun t : ℝ => Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) =
        fun t => Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I) *
          (ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by ext t; ring
    rw [hrew, integral_mul_const]; ring
  have hint_G_xi : Integrable (fun ξ : Fin K → ℝ =>
      ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ) *
      ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) volume := by
    have hsw := hG_fub.integral_prod_right
    refine hsw.congr (Filter.Eventually.of_forall fun ξ => ?_)
    have hrew : (fun z : Fin K → ℝ => Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) =
        fun z => Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) *
          (ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by ext z; ring
    dsimp only; rw [hrew, integral_mul_const, charfun_prodGaussMeasure hv0 ξ]; ring
  have hint_diff : Integrable (fun ξ : Fin K → ℝ =>
      Δcf ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) volume :=
    (hint_T_xi.sub hint_G_xi).congr (Filter.Eventually.of_forall fun ξ => by dsimp only [Δcf, Pi.sub_apply]; ring)
  have hpt_bound : ∀ ξ : Fin K → ℝ,
      ‖Δcf ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖ ≤
      L1 * E_cf * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) +
      (2 * L1 * Real.exp (-(σ ^ 2 * R ^ 2 / 4))) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2)) := fun ξ => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hlow : ∑ r : Fin K, (ξ r) ^ 2 ≤ R ^ 2
    · have h1 := hcf_bd ξ hlow
      have hle : ‖Δcf ξ‖ * ‖ghat ξ‖ * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) ≤
          L1 * E_cf * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) := by
        rw [mul_comm L1 E_cf]
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1 (hghat_bd ξ) (norm_nonneg _) hE_nn) (Real.exp_pos _).le
      linarith [show (0 : ℝ) ≤ (2 * L1 * Real.exp (-(σ ^ 2 * R ^ 2 / 4))) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2)) by positivity]
    · push Not at hlow
      have hexp : Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) ≤
          Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg σ]
      have hle : ‖Δcf ξ‖ * ‖ghat ξ‖ * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) ≤
          (2 * L1 * Real.exp (-(σ ^ 2 * R ^ 2 / 4))) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2)) := by
        calc ‖Δcf ξ‖ * ‖ghat ξ‖ * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2))
            ≤ (2 * L1) * (Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2))) :=
              mul_le_mul (mul_le_mul (hΔ_bd_all ξ) (hghat_bd ξ) (norm_nonneg _) (by norm_num)) hexp (Real.exp_pos _).le (by positivity)
          _ = _ := by ring
      linarith [show (0 : ℝ) ≤ L1 * E_cf * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) by positivity]
  rw [hterm_T, hterm_G, ← Complex.sub_re]
  have hsub_c : (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        ((1 / (T : ℂ)) * ∫ t in T..(2 * T),
          Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I)) *
        ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) -
      (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ) *
        ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) =
      (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
        Δcf ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by
    rw [← mul_sub]; congr 1
    rw [← integral_sub hint_T_xi hint_G_xi]; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only [Δcf]; ring)
  rw [hsub_c]
  have hpi1 : Real.sqrt (Real.pi / (σ ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / σ := by
    rw [show Real.pi / (σ ^ 2 / 2) = (2 * Real.pi) / σ ^ 2 by ring, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
  have hpi2 : Real.sqrt (Real.pi / (σ ^ 2 / 4)) = 2 * Real.sqrt Real.pi / σ := by
    rw [show Real.pi / (σ ^ 2 / 4) = (4 * Real.pi) / σ ^ 2 by ring, Real.sqrt_div (by positivity),
      Real.sqrt_sq hσ.le, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  calc |((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
          Δcf ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ))).re|
      ≤ ‖(((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ∫ ξ : Fin K → ℝ,
          Δcf ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ))‖ :=
        Complex.abs_re_le_norm _
    _ = (1 / (2 * Real.pi)) ^ K * ‖∫ ξ : Fin K → ℝ,
          Δcf ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / (2 * Real.pi)) ^ K * ∫ ξ : Fin K → ℝ,
          (L1 * E_cf * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) +
            (2 * L1 * Real.exp (-(σ ^ 2 * R ^ 2 / 4))) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
          (integral_mono hint_diff.norm
            (((hgauss_int (σ ^ 2 / 2) (by positivity)).1.const_mul _).add
              ((hgauss_int (σ ^ 2 / 4) (by positivity)).1.const_mul _)) hpt_bound)) (by positivity)
    _ = (1 / (2 * Real.pi)) ^ K *
          (L1 * E_cf * (Real.sqrt (2 * Real.pi) / σ) ^ K +
            (2 * L1 * Real.exp (-(σ ^ 2 * R ^ 2 / 4))) * (2 * Real.sqrt Real.pi / σ) ^ K) := by
        rw [integral_add ((hgauss_int (σ ^ 2 / 2) (by positivity)).1.const_mul _)
              ((hgauss_int (σ ^ 2 / 4) (by positivity)).1.const_mul _),
          integral_const_mul, integral_const_mul,
          (hgauss_int (σ ^ 2 / 2) (by positivity)).2, (hgauss_int (σ ^ 2 / 4) (by positivity)).2,
          hpi1, hpi2]
    _ = (L1 / (2 * Real.pi) ^ K) *
          ((Real.sqrt (2 * Real.pi) / σ) ^ K * E_cf +
            2 * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K) := by
        rw [one_div_pow]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `MVGaussianTransfer`: exercises `gaussianSmoothed_fourier_eq`
and `integral_gaussianSmoothed_eq_stdWalkMeasure` on `K = 1`, `σ = 1/2`, `v = 1/4`, `g = exp(-u²)`. -/
example :
    ∫ z : Fin 1 → ℝ, gaussianSmoothed (1 / 2) (fun u => Real.exp (-(u 0) ^ 2)) z
        ∂(prodGaussMeasure (fun _ : Fin 1 => (1 / 4 : ℝ≥0))) =
      ∫ u : Fin 1 → ℝ, Real.exp (-(u 0) ^ 2) ∂(stdWalkMeasure 1) := by
  refine integral_gaussianSmoothed_eq_stdWalkMeasure (by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) ?_
  have heq : (fun u : Fin 1 → ℝ => Real.exp (-(u 0) ^ 2)) = fun u => ∏ i : Fin 1, Real.exp (-(1 : ℝ) * (u i) ^ 2) := by
    ext u; simp
  rw [heq]
  exact Integrable.fintype_prod (f := fun (_ : Fin 1) (t : ℝ) => Real.exp (-(1 : ℝ) * t ^ 2))
    (fun _ => integrable_exp_neg_mul_sq one_pos)

end BallotBessel.OmniSqrt2
