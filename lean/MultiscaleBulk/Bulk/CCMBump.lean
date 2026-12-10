/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import FormalMath.Zeta23.ExplicitFormula.Part1
import FormalMath.Zeta23.Poisson.PaperFT
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Paper B2-5 Multi-Scale Bulk — Smooth Autocorrelation Bump & Probability Density (`CCMBump`)

Constructs the fixed compactly supported `C_c²([-1, 1])` autocorrelation `ccmPhi` and its
nonnegative Fourier probability density `K_bump` (`Bucket B = 0`, zero `sorry`, standard axioms):
1. `ccmBump0`, `ccmPsi0` (`supp ⊆ [-1/2, 1/2]`), `ccmPhiRaw = weilTest ccmPsi0 ccmPsi0`,
   `ccmNormC = ∫ (ccmBump0 t)² dt > 0`, and `ccmPhi = ccmNormC⁻¹ • ccmPhiRaw` (`ccmPhi 0 = 1`,
   `‖ccmPhi u‖ ≤ 1`, `supp ⊆ [-1, 1]`).
2. `K_bump r = (2π)⁻¹ ccmNormC⁻¹ ‖paperFT ccmPsi0 r‖² ≥ 0` with `∫ K_bump = 1`
   (`integral_K_bump`), `K_bump r ≤ C_K_bump / (1 + r²)²`, and `O((1 + u²)⁻¹)` tail bounds
   (`integral_K_bump_Ioi_le`, `integral_K_bump_Iio_le`).
-/

set_option autoImplicit false

open scoped BigOperators Classical FourierTransform
open Complex Real Finset MeasureTheory Set Filter Topology

namespace MultiscaleBulk.Bulk

noncomputable section

/-! ## 1. Smooth Bump `ψ₀` and Normalized Autocorrelation `Φ` -/

/-- Fixed smooth bump supported in `(-1/2, 1/2)`, equal to `1` on `[-1/4, 1/4]`. -/
def ccmBump0 : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Complexified smooth bump `ψ₀(u) = (ccmBump0 u : ℂ)` supported in `[-1/2, 1/2]`. -/
def ccmPsi0 (u : ℝ) : ℂ := ((ccmBump0 u : ℝ) : ℂ)

lemma contDiff_ccmPsi0 : ContDiff ℝ 2 ccmPsi0 :=
  Complex.ofRealCLM.contDiff.comp (ccmBump0.contDiff.of_le (WithTop.coe_le_coe.mpr le_top))

lemma ccmPsi0_eq_zero_of_ge {u : ℝ} (hu : 1 / 2 ≤ |u|) : ccmPsi0 u = 0 := by
  unfold ccmPsi0
  have hnot : u ∉ Metric.ball (0 : ℝ) (1 / 2) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  have h0 : ccmBump0 u = 0 := by
    by_contra hne
    have hmem : u ∈ Function.support ccmBump0 := hne
    rw [ccmBump0.support_eq] at hmem
    exact hnot hmem
  simp [h0]

lemma tsupport_ccmPsi0_subset : tsupport ccmPsi0 ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
  Zeta23.tsupport_subset_of_support_subset_abs fun u hu => by
    by_contra h; push Not at h; exact hu (ccmPsi0_eq_zero_of_ge h.le)

lemma hasCompactSupport_ccmPsi0 : HasCompactSupport ccmPsi0 :=
  Zeta23.hasCompactSupport_of_support_subset_abs fun u hu => by
    by_contra h; push Not at h; exact hu (ccmPsi0_eq_zero_of_ge h.le)

/-- Raw autocorrelation `Φ_raw = weilTest ψ₀ ψ₀` (`supp ⊆ [-1, 1]`, `C_c²`). -/
def ccmPhiRaw : ℝ → ℂ := Zeta23.EF.weilTest ccmPsi0 ccmPsi0

lemma contDiff_ccmPhiRaw : ContDiff ℝ 2 ccmPhiRaw :=
  Zeta23.EF.weilTest_contDiff contDiff_ccmPsi0 contDiff_ccmPsi0.continuous hasCompactSupport_ccmPsi0

lemma hasCompactSupport_ccmPhiRaw : HasCompactSupport ccmPhiRaw :=
  Zeta23.EF.weilTest_hasCompactSupport hasCompactSupport_ccmPsi0 hasCompactSupport_ccmPsi0

lemma tsupport_ccmPhiRaw_subset : tsupport ccmPhiRaw ⊆ Set.Icc (-1) 1 :=
  Zeta23.EF.tsupport_weilTest_subset (L := 1)
    (by simpa using tsupport_ccmPsi0_subset) (by simpa using tsupport_ccmPsi0_subset)

/-- Normalization constant `cΦ = (Φ_raw 0).re = ∫ (ccmBump0 t)² dt > 0`. -/
def ccmNormC : ℝ := (ccmPhiRaw 0).re

lemma ccmPhiRaw_apply (u : ℝ) :
    ccmPhiRaw u = ((∫ t : ℝ, ccmBump0 t * ccmBump0 (t - u) : ℝ) : ℂ) := by
  unfold ccmPhiRaw Zeta23.EF.weilTest Zeta23.EF.tilde
  change ∫ t : ℝ, ccmPsi0 t * (starRingEnd ℂ) (ccmPsi0 (-(u - t))) = _
  have heq : (fun t : ℝ => ccmPsi0 t * (starRingEnd ℂ) (ccmPsi0 (-(u - t)))) =
      fun t : ℝ => (((ccmBump0 t * ccmBump0 (t - u) : ℝ)) : ℂ) := by
    ext t
    simp only [ccmPsi0, neg_sub, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [heq]
  exact integral_ofReal

lemma ccmPhiRaw_zero_eq : ccmPhiRaw 0 = ((∫ t : ℝ, (ccmBump0 t) ^ 2 : ℝ) : ℂ) := by
  rw [ccmPhiRaw_apply]
  congr 2; ext t; simp [sq]

lemma integrable_ccmBump0_sq : Integrable (fun t : ℝ => (ccmBump0 t) ^ 2) := by
  have hcs : HasCompactSupport (fun t : ℝ => (ccmBump0 t) ^ 2) := by
    have hsq : (fun t : ℝ => (ccmBump0 t) ^ 2) = (ccmBump0 : ℝ → ℝ) * (ccmBump0 : ℝ → ℝ) :=
      funext fun t => sq (ccmBump0 t)
    rw [hsq]
    exact ccmBump0.hasCompactSupport.mul_right
  exact (ccmBump0.continuous.pow 2).integrable_of_hasCompactSupport hcs

lemma ccmNormC_eq_integral : ccmNormC = ∫ t : ℝ, (ccmBump0 t) ^ 2 := by
  unfold ccmNormC; rw [ccmPhiRaw_zero_eq, Complex.ofReal_re]

lemma ccmNormC_pos : 0 < ccmNormC := by
  rw [ccmNormC_eq_integral]
  have hsub : ∫ _ in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), (1 : ℝ) ≤
      ∫ t in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), (ccmBump0 t) ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
      integrable_ccmBump0_sq.integrableOn measurableSet_Icc fun t ht => ?_
    have hmem : t ∈ Metric.closedBall (0 : ℝ) (1 / 4) := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ht
    rw [ccmBump0.one_of_mem_closedBall hmem]; norm_num
  have hmono : ∫ t in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), (ccmBump0 t) ^ 2 ≤
      ∫ t : ℝ, (ccmBump0 t) ^ 2 :=
    MeasureTheory.setIntegral_le_integral integrable_ccmBump0_sq (ae_of_all _ fun t => sq_nonneg _)
  have hval : ∫ _ in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), (1 : ℝ) = 1 / 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]
    norm_num
  linarith

/-- Normalized autocorrelation `Φ(u) = cΦ⁻¹ * Φ_raw(u)` (`Φ 0 = 1`, `‖Φ u‖ ≤ 1`, `supp ⊆ [-1, 1]`). -/
def ccmPhi (u : ℝ) : ℂ := ((1 / ccmNormC : ℝ) : ℂ) * ccmPhiRaw u

lemma contDiff_ccmPhi : ContDiff ℝ 2 ccmPhi :=
  contDiff_const.mul contDiff_ccmPhiRaw

lemma hasCompactSupport_ccmPhi : HasCompactSupport ccmPhi :=
  hasCompactSupport_ccmPhiRaw.mul_left

lemma ccmPhi_eq_zero_of_abs_gt {u : ℝ} (hu : 1 < |u|) : ccmPhi u = 0 := by
  have hnot : u ∉ tsupport ccmPhiRaw := fun h => by
    have := tsupport_ccmPhiRaw_subset h
    rw [Set.mem_Icc] at this; linarith [abs_le.mpr this]
  unfold ccmPhi
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

lemma ccmPhi_zero : ccmPhi 0 = 1 := by
  unfold ccmPhi
  rw [ccmPhiRaw_zero_eq, ← ccmNormC_eq_integral, ← Complex.ofReal_mul]
  simp [one_div, inv_mul_cancel₀ ccmNormC_pos.ne']

/-- Uniform `L^∞` bound `‖ccmPhi u‖ ≤ 1` via AM–GM `a b ≤ (a² + b²) / 2`. -/
lemma norm_ccmPhi_le_one (u : ℝ) : ‖ccmPhi u‖ ≤ 1 := by
  unfold ccmPhi
  rw [ccmPhiRaw_apply, ← Complex.ofReal_mul, Complex.norm_real]
  have hnn : 0 ≤ ∫ t : ℝ, ccmBump0 t * ccmBump0 (t - u) :=
    integral_nonneg fun t => mul_nonneg (ccmBump0.nonneg) (ccmBump0.nonneg)
  have hint_prod : Integrable (fun t : ℝ => ccmBump0 t * ccmBump0 (t - u)) :=
    (ccmBump0.continuous.mul (ccmBump0.continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      ccmBump0.hasCompactSupport.mul_right
  have hint_shift : Integrable (fun t : ℝ => (ccmBump0 (t - u)) ^ 2) :=
    integrable_ccmBump0_sq.comp_sub_right u
  have hle : ∫ t : ℝ, ccmBump0 t * ccmBump0 (t - u) ≤ ccmNormC := by
    have h1 : ∫ t : ℝ, ccmBump0 t * ccmBump0 (t - u) ≤
        ∫ t : ℝ, ((ccmBump0 t) ^ 2 + (ccmBump0 (t - u)) ^ 2) / 2 :=
      integral_mono hint_prod ((integrable_ccmBump0_sq.add hint_shift).div_const 2) fun t => by
        nlinarith [sq_nonneg (ccmBump0 t - ccmBump0 (t - u))]
    have h2 : ∫ t : ℝ, ((ccmBump0 t) ^ 2 + (ccmBump0 (t - u)) ^ 2) / 2 = ccmNormC := by
      rw [integral_div, integral_add integrable_ccmBump0_sq hint_shift,
          MeasureTheory.integral_sub_right_eq_self (fun t => (ccmBump0 t) ^ 2) u, ← ccmNormC_eq_integral]
      ring
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr ccmNormC_pos.le) hnn), one_div,
      ← div_eq_inv_mul, div_le_one ccmNormC_pos]
  exact hle

/-! ## 2. Nonnegative Probability Density `K_bump` & Tail Bounds -/

/-- Nonnegative probability density `K_bump(r) = (2π)⁻¹ cΦ⁻¹ ‖paperFT ψ₀ r‖²`. -/
def K_bump (r : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ((1 / ccmNormC) * ‖Zeta23.paperFT ccmPsi0 (r : ℂ)‖ ^ 2)

lemma K_bump_nonneg (r : ℝ) : 0 ≤ K_bump r := by
  unfold K_bump; have := ccmNormC_pos; positivity

lemma continuous_paperFT_ccmPsi0 : Continuous (fun r : ℝ => Zeta23.paperFT ccmPsi0 (r : ℂ)) := by
  have heq : (fun r : ℝ => Zeta23.paperFT ccmPsi0 (r : ℂ)) =
      fun r => 𝓕 ccmPsi0 (-r / (2 * Real.pi)) := by
    ext r; exact Zeta23.EF.paperFT_ofReal_eq_fourier ccmPsi0 r
  rw [heq]
  have hc : Continuous (𝓕 ccmPsi0) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner
      (contDiff_ccmPsi0.continuous.integrable_of_hasCompactSupport hasCompactSupport_ccmPsi0)
  exact hc.comp (continuous_neg.div_const _)

lemma continuous_K_bump : Continuous K_bump := by
  unfold K_bump
  exact continuous_const.mul (continuous_const.mul (continuous_paperFT_ccmPsi0.norm.pow 2))

lemma paperFT_ccmPhi_eq (r : ℝ) :
    Zeta23.paperFT ccmPhi (r : ℂ) = ((2 * Real.pi * K_bump r : ℝ) : ℂ) := by
  unfold ccmPhi K_bump
  have h1 : Zeta23.paperFT (fun u => ((1 / ccmNormC : ℝ) : ℂ) * ccmPhiRaw u) (r : ℂ) =
      ((1 / ccmNormC : ℝ) : ℂ) * Zeta23.paperFT ccmPhiRaw (r : ℂ) := by
    unfold Zeta23.paperFT
    rw [← Zeta23.EF.cintegral_const_mul]
    congr 1; ext u; ring
  rw [h1]
  unfold ccmPhiRaw
  rw [Zeta23.EF.paperFT_weilTest contDiff_ccmPsi0.continuous contDiff_ccmPsi0.continuous
    hasCompactSupport_ccmPsi0 hasCompactSupport_ccmPsi0, Complex.conj_ofReal,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  field_simp [Real.pi_pos.ne']

/-- Explicit `O((1 + r²)⁻²)` decay constant for `K_bump`. -/
def C_K_bump : ℝ :=
  (1 / (2 * Real.pi)) * (1 / ccmNormC) *
    ((∫ u : ℝ, ‖ccmPsi0 u‖) + (∫ u : ℝ, ‖deriv (deriv ccmPsi0) u‖)) ^ 2 + 1

lemma C_K_bump_pos : 0 < C_K_bump := by
  unfold C_K_bump; have := ccmNormC_pos; positivity

lemma K_bump_le (r : ℝ) : K_bump r ≤ C_K_bump / (1 + r ^ 2) ^ 2 := by
  set M₀ : ℝ := ∫ u : ℝ, ‖ccmPsi0 u‖
  set M₂ : ℝ := ∫ u : ℝ, ‖deriv (deriv ccmPsi0) u‖
  have hbd0 : ‖Zeta23.paperFT ccmPsi0 (r : ℂ)‖ ≤ M₀ := by
    have h := Zeta23.norm_paperFT_le
      (contDiff_ccmPsi0.continuous.integrable_of_hasCompactSupport hasCompactSupport_ccmPsi0)
      (Λ := 1 / 2) (fun u hu => by by_contra hc; push Not at hc; exact hu (ccmPsi0_eq_zero_of_ge hc.le))
      (r : ℂ)
    simpa [M₀] using h
  have hbd2 : ‖Zeta23.paperFT ccmPsi0 (r : ℂ)‖ * r ^ 2 ≤ M₂ := by
    have h := Zeta23.norm_paperFT_mul_sq_le contDiff_ccmPsi0 (Λ := 1 / 2)
      (fun u hu => by by_contra hc; push Not at hc; exact hu (ccmPsi0_eq_zero_of_ge hc.le))
      (r : ℂ)
    simpa [M₂, Complex.norm_real] using h
  have hdiv : ‖Zeta23.paperFT ccmPsi0 (r : ℂ)‖ ≤ (M₀ + M₂) / (1 + r ^ 2) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hsq : ‖Zeta23.paperFT ccmPsi0 (r : ℂ)‖ ^ 2 ≤ (M₀ + M₂) ^ 2 / (1 + r ^ 2) ^ 2 := by
    calc ‖Zeta23.paperFT ccmPsi0 (r : ℂ)‖ ^ 2
        ≤ ((M₀ + M₂) / (1 + r ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiv 2
      _ = (M₀ + M₂) ^ 2 / (1 + r ^ 2) ^ 2 := div_pow _ _ 2
  have hc_pos : 0 < 1 / (2 * Real.pi) * (1 / ccmNormC) := by
    have := ccmNormC_pos; positivity
  unfold K_bump C_K_bump
  have h1 := mul_le_mul_of_nonneg_left hsq hc_pos.le
  have h2 : ((1 / (2 * Real.pi)) * (1 / ccmNormC) * (M₀ + M₂) ^ 2) / (1 + r ^ 2) ^ 2 ≤
      ((1 / (2 * Real.pi)) * (1 / ccmNormC) * (M₀ + M₂) ^ 2 + 1) / (1 + r ^ 2) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc (1 / (2 * Real.pi)) * ((1 / ccmNormC) * ‖Zeta23.paperFT ccmPsi0 (r : ℂ)‖ ^ 2)
      = (1 / (2 * Real.pi)) * (1 / ccmNormC) * ‖Zeta23.paperFT ccmPsi0 (r : ℂ)‖ ^ 2 := by ring
    _ ≤ (1 / (2 * Real.pi)) * (1 / ccmNormC) * ((M₀ + M₂) ^ 2 / (1 + r ^ 2) ^ 2) := h1
    _ = ((1 / (2 * Real.pi)) * (1 / ccmNormC) * (M₀ + M₂) ^ 2) / (1 + r ^ 2) ^ 2 := by ring
    _ ≤ ((1 / (2 * Real.pi)) * (1 / ccmNormC) * (M₀ + M₂) ^ 2 + 1) / (1 + r ^ 2) ^ 2 := h2

lemma K_bump_le_inv_one_add_sq (r : ℝ) : K_bump r ≤ C_K_bump / (1 + r ^ 2) := by
  have hge : 1 + r ^ 2 ≤ (1 + r ^ 2) ^ 2 := by nlinarith [sq_nonneg r]
  exact (K_bump_le r).trans (div_le_div_of_nonneg_left C_K_bump_pos.le (by positivity) hge)

lemma integrable_K_bump : Integrable K_bump := by
  have hint_inv : Integrable (fun r : ℝ => C_K_bump / (1 + r ^ 2)) := by
    simpa [div_eq_mul_inv] using (integrable_inv_one_add_sq).const_mul C_K_bump
  refine hint_inv.mono' continuous_K_bump.aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (K_bump_nonneg r)]
  exact K_bump_le_inv_one_add_sq r

/-- Probability normalization `∫ r : ℝ, K_bump r = 1`, via Fourier inversion at `u = 0`. -/
lemma integral_K_bump : ∫ r : ℝ, K_bump r = 1 := by
  have hFk : Integrable (𝓕 ccmPhi) := by
    have heq : 𝓕 ccmPhi = fun ξ => Zeta23.paperFT ccmPhi ((-(2 * Real.pi) * ξ : ℝ) : ℂ) := by
      ext ξ
      have h := Zeta23.EF.paperFT_ofReal_eq_fourier ccmPhi (-(2 * Real.pi) * ξ)
      have harg : -(-(2 * Real.pi) * ξ) / (2 * Real.pi) = ξ := by
        field_simp [Real.pi_pos.ne']
      rw [harg] at h
      exact h.symm
    rw [heq]
    have hK_c : Integrable (fun r : ℝ => ((2 * Real.pi * K_bump r : ℝ) : ℂ)) :=
      (integrable_K_bump.const_mul (2 * Real.pi)).ofReal
    have hK_eq : Integrable (fun r : ℝ => Zeta23.paperFT ccmPhi (r : ℂ)) :=
      hK_c.congr (ae_of_all _ fun r => (paperFT_ccmPhi_eq r).symm)
    exact hK_eq.comp_mul_left' (neg_ne_zero.mpr (by positivity))
  have hinv := Zeta23.EF.paper_inversion contDiff_ccmPhi.continuous
    (contDiff_ccmPhi.continuous.integrable_of_hasCompactSupport hasCompactSupport_ccmPhi) hFk 0
  rw [ccmPhi_zero] at hinv
  have hre := congrArg Complex.re hinv
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.one_re] at hre
  have hsimp : ((1 / (2 * (Real.pi : ℂ))) * ∫ r : ℝ, Zeta23.paperFT ccmPhi (r : ℂ)).re =
      ∫ r : ℝ, K_bump r := by
    simp_rw [paperFT_ccmPhi_eq]
    have hof : (∫ r : ℝ, ((2 * Real.pi * K_bump r : ℝ) : ℂ)) =
        ((∫ r : ℝ, 2 * Real.pi * K_bump r : ℝ) : ℂ) := integral_ofReal
    rw [hof, show (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, Complex.ofReal_re, integral_const_mul]
    field_simp [Real.pi_pos.ne']
  rw [hsimp] at hre
  exact hre.symm

/-- Helper: splitting `∫ f = ∫_{Iic a} f + ∫_{Ioi a} f`. -/
lemma integral_eq_Iic_add_Ioi {f : ℝ → ℝ} (hf : Integrable f) (a : ℝ) :
    ∫ x : ℝ, f x = (∫ x in Set.Iic a, f x) + ∫ x in Set.Ioi a, f x := by
  rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]

lemma integral_Ioi_zero_inv_one_add_sq :
    ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2)⁻¹ = Real.pi / 2 := by
  simp [Real.arctan_zero]

lemma integral_Iio_zero_inv_one_add_sq :
    ∫ w in Set.Iio (0 : ℝ), (1 + w ^ 2)⁻¹ = Real.pi / 2 := by
  have hfull := integral_univ_inv_one_add_sq
  have hsplit := integral_eq_Iic_add_Ioi integrable_inv_one_add_sq 0
  rw [integral_Iic_eq_integral_Iio, integral_Ioi_zero_inv_one_add_sq] at hsplit
  linarith

/-- Right tail bound: for `u ≥ 0`, `∫ w in Ioi u, K_bump w ≤ (π C_K_bump / 2) / (1 + u²)`. -/
lemma integral_K_bump_Ioi_le {u : ℝ} (hu : 0 ≤ u) :
    ∫ w in Set.Ioi u, K_bump w ≤ (Real.pi * C_K_bump / 2) / (1 + u ^ 2) := by
  have hdom : IntegrableOn (fun w : ℝ => (C_K_bump / (1 + u ^ 2)) * (1 + w ^ 2)⁻¹) (Set.Ioi u) :=
    (integrable_inv_one_add_sq.const_mul (C_K_bump / (1 + u ^ 2))).integrableOn
  have hle : ∫ w in Set.Ioi u, K_bump w ≤
      ∫ w in Set.Ioi u, (C_K_bump / (1 + u ^ 2)) * (1 + w ^ 2)⁻¹ := by
    refine setIntegral_mono_on integrable_K_bump.integrableOn hdom measurableSet_Ioi fun w hw => ?_
    have hw_gt : u < w := Set.mem_Ioi.mp hw
    have hsq : 1 + u ^ 2 ≤ 1 + w ^ 2 := by nlinarith
    calc K_bump w ≤ C_K_bump / (1 + w ^ 2) ^ 2 := K_bump_le w
      _ = (C_K_bump / (1 + w ^ 2)) * (1 + w ^ 2)⁻¹ := by field_simp
      _ ≤ (C_K_bump / (1 + u ^ 2)) * (1 + w ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left C_K_bump_pos.le (by positivity) hsq) (by positivity)
  have hint_pos : ∫ w in Set.Ioi u, (1 + w ^ 2)⁻¹ ≤ Real.pi / 2 := by
    have h1 : ∫ w in Set.Ioi u, (1 + w ^ 2)⁻¹ ≤ ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2)⁻¹ :=
      setIntegral_mono_set integrable_inv_one_add_sq.integrableOn
        (ae_of_all _ fun _ => by positivity) (Eventually.of_forall (Set.Ioi_subset_Ioi hu))
    linarith [integral_Ioi_zero_inv_one_add_sq]
  calc ∫ w in Set.Ioi u, K_bump w
      ≤ ∫ w in Set.Ioi u, (C_K_bump / (1 + u ^ 2)) * (1 + w ^ 2)⁻¹ := hle
    _ = (C_K_bump / (1 + u ^ 2)) * ∫ w in Set.Ioi u, (1 + w ^ 2)⁻¹ := integral_const_mul _ _
    _ ≤ (C_K_bump / (1 + u ^ 2)) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left hint_pos (div_nonneg C_K_bump_pos.le (by positivity))
    _ = (Real.pi * C_K_bump / 2) / (1 + u ^ 2) := by ring

/-- Left tail bound: for `u ≥ 0`, `∫ w in Iio (-u), K_bump w ≤ (π C_K_bump / 2) / (1 + u²)`. -/
lemma integral_K_bump_Iio_le {u : ℝ} (hu : 0 ≤ u) :
    ∫ w in Set.Iio (-u), K_bump w ≤ (Real.pi * C_K_bump / 2) / (1 + u ^ 2) := by
  have hdom : IntegrableOn (fun w : ℝ => (C_K_bump / (1 + u ^ 2)) * (1 + w ^ 2)⁻¹) (Set.Iio (-u)) :=
    (integrable_inv_one_add_sq.const_mul (C_K_bump / (1 + u ^ 2))).integrableOn
  have hle : ∫ w in Set.Iio (-u), K_bump w ≤
      ∫ w in Set.Iio (-u), (C_K_bump / (1 + u ^ 2)) * (1 + w ^ 2)⁻¹ := by
    refine setIntegral_mono_on integrable_K_bump.integrableOn hdom measurableSet_Iio fun w hw => ?_
    have hw_lt : w < -u := Set.mem_Iio.mp hw
    have hsq : 1 + u ^ 2 ≤ 1 + w ^ 2 := by nlinarith
    calc K_bump w ≤ C_K_bump / (1 + w ^ 2) ^ 2 := K_bump_le w
      _ = (C_K_bump / (1 + w ^ 2)) * (1 + w ^ 2)⁻¹ := by field_simp
      _ ≤ (C_K_bump / (1 + u ^ 2)) * (1 + w ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left C_K_bump_pos.le (by positivity) hsq) (by positivity)
  have hint_neg : ∫ w in Set.Iio (-u), (1 + w ^ 2)⁻¹ ≤ Real.pi / 2 := by
    have h1 : ∫ w in Set.Iio (-u), (1 + w ^ 2)⁻¹ ≤ ∫ w in Set.Iio (0 : ℝ), (1 + w ^ 2)⁻¹ :=
      setIntegral_mono_set integrable_inv_one_add_sq.integrableOn
        (ae_of_all _ fun _ => by positivity) (Eventually.of_forall (Set.Iio_subset_Iio (by linarith)))
    linarith [integral_Iio_zero_inv_one_add_sq]
  calc ∫ w in Set.Iio (-u), K_bump w
      ≤ ∫ w in Set.Iio (-u), (C_K_bump / (1 + u ^ 2)) * (1 + w ^ 2)⁻¹ := hle
    _ = (C_K_bump / (1 + u ^ 2)) * ∫ w in Set.Iio (-u), (1 + w ^ 2)⁻¹ := integral_const_mul _ _
    _ ≤ (C_K_bump / (1 + u ^ 2)) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left hint_neg (div_nonneg C_K_bump_pos.le (by positivity))
    _ = (Real.pi * C_K_bump / 2) / (1 + u ^ 2) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `ccmPhi 0 = 1`, `‖ccmPhi 0‖ ≤ 1`, and `∫ K_bump = 1`. -/
example : ccmPhi 0 = 1 ∧ ‖ccmPhi 0‖ ≤ 1 ∧ ∫ r : ℝ, K_bump r = 1 :=
  ⟨ccmPhi_zero, norm_ccmPhi_le_one 0, integral_K_bump⟩

end MultiscaleBulk.Bulk
