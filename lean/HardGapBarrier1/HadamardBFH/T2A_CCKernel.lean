/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HadamardBFH.T2A_CCKernelPart2
import FormalMath.Zeta23.WeilEF.Main
import FormalMath.Zeta23.GammaFacts.Complete
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Track 2A — Smooth Mollification & Weil Explicit Formula for `ccK0` (`T2A_CCKernel`)

Bridges the compactly supported Carneiro–Chandee kernel `k(u) = exp(-i t u) * ccK0 α c₀ L u`
(which has corners at `0, ±L`) to `Zeta23.WeilEF.EF_lit_zetaZeroConfig` via `C_c^∞` bump
convolution `φ_n ⋆ ccK0` (`ContDiffBump.normed`) and dominated convergence as `n → ∞`:
1. `paperFT_ccK0_conv_eq`: exact Fourier product identity for all `z : ℂ`:
   `paperFT (e^{-itu} (φ_n ⋆ ccK0)) z = paperFT (e^{-itu} ccK0) z * paperFT φ_n (z - t)`.
2. `abs_gammaBracket_le`: unconditional growth bound `|gammaBracket r| ≤ C_Γ * (1 + √(|r|))`
   derived directly from `Zeta23.gammaFacts`.
3. `weil_explicit_formula_ccK0`: under `RiemannHypothesis`, for all `0 < α ≤ c₀`, `0 < L`, `t : ℝ`,
   the zero sum `∑'_ρ m_ρ * ccG α c₀ L (t - ρ.im)` is summable and equals the exact Weil
   explicit formula RHS for `k(u) = exp(-i t u) * ccK0 α c₀ L u`.
-/

set_option autoImplicit false

open scoped BigOperators Convolution FourierTransform
open Complex MeasureTheory Set Filter Topology

namespace HardGapBarrier1.HadamardBFH

noncomputable section

/-! ## 1. `C_c^∞` Mollifier Sequence & Convolution Fourier Product -/

/-- Smooth unit-mass bump sequence centered at `0` with outer radius `1 / (n + 1)`. -/
def ccBumpSeq (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hn]
    nlinarith

/-- Normalized `C_c^∞` mollifier `φ_n` with `∫ φ_n = 1` and `support φ_n = (-1/(n+1), 1/(n+1))`. -/
def ccBumpNormed (n : ℕ) : ℝ → ℝ :=
  (ccBumpSeq n).normed volume

/-- Smoothed Carneiro–Chandee time-domain kernel `φ_n ⋆ ccK0 α c₀ L`. -/
def ccK0Smooth (α c₀ L : ℝ) (n : ℕ) : ℝ → ℝ :=
  ccBumpNormed n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ccK0 α c₀ L

/-- Modulated Carneiro–Chandee test function `k(u) = e^{-i t u} ccK0(u)`. -/
def ccModK (α c₀ L t : ℝ) (u : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * (ccK0 α c₀ L u : ℂ)

/-- Modulated smoothed test function `k_n(u) = e^{-i t u} (φ_n ⋆ ccK0)(u) ∈ C_c^2(ℝ)`. -/
def ccModKSmooth (α c₀ L t : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * (ccK0Smooth α c₀ L n u : ℂ)

lemma tendsto_ccBumpSeq_rOut : Tendsto (fun n : ℕ => (ccBumpSeq n).rOut) atTop (𝓝 0) := by
  simp only [ccBumpSeq]
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

lemma ccBumpNormed_nonneg (n : ℕ) (y : ℝ) : 0 ≤ ccBumpNormed n y :=
  (ccBumpSeq n).nonneg_normed y

lemma ccBumpNormed_integral (n : ℕ) : ∫ y : ℝ, ccBumpNormed n y = 1 :=
  (ccBumpSeq n).integral_normed

lemma ccBumpNormed_eq_zero_of_abs_ge (n : ℕ) {y : ℝ} (hy : 1 / ((n : ℝ) + 1) ≤ |y|) :
    ccBumpNormed n y = 0 := by
  by_contra hne
  have hmem : y ∈ Function.support (ccBumpNormed n) := hne
  rw [ccBumpNormed, (ccBumpSeq n).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  exact not_lt_of_ge hy hmem

lemma ccK0Smooth_eq_zero_of_abs_gt {α c₀ L : ℝ} (n : ℕ) {u : ℝ} (hu : L + 1 < |u|) :
    ccK0Smooth α c₀ L n u = 0 := by
  unfold ccK0Smooth
  rw [convolution_def]
  refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases hy : 1 / ((n : ℝ) + 1) ≤ |y|
  · rw [ccBumpNormed_eq_zero_of_abs_ge n hy, zero_mul]
  · have hy1 : |y| ≤ 1 := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      linarith [not_le.mp hy]
    have hsub : L < |u - y| := by
      have htri : |u| ≤ |u - y| + |y| := by
        simpa [sub_add_cancel] using abs_add_le (u - y) y
      linarith
    rw [ccK0_eq_zero_of_abs_gt hsub, mul_zero]

lemma contDiff_ccModKSmooth {α c₀ L : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) (t : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (ccModKSmooth α c₀ L t n) := by
  have hk0_loc : LocallyIntegrable (ccK0 α c₀ L) volume :=
    (ccK0_continuous hα hαc hL).locallyIntegrable
  have hφ_cs : HasCompactSupport (ccBumpNormed n) := (ccBumpSeq n).hasCompactSupport_normed
  have hφ_c2 : ContDiff ℝ 2 (ccBumpNormed n) :=
    (ccBumpSeq n).contDiff_normed (n := 2)
  have hconv_c2 : ContDiff ℝ 2 (ccK0Smooth α c₀ L n) :=
    hφ_cs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_c2 hk0_loc
  have hofReal_c2 : ContDiff ℝ 2 (fun u : ℝ => (ccK0Smooth α c₀ L n u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hconv_c2
  have hexp_c2 : ContDiff ℝ 2 (fun u : ℝ => Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ)))) := by
    have hlin : ContDiff ℝ 2 (fun u : ℝ => -(Complex.I * (t : ℂ) * (u : ℂ))) :=
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).neg)
    exact Complex.contDiff_exp.comp hlin
  exact hexp_c2.mul hofReal_c2

lemma hasCompactSupport_ccModKSmooth {α c₀ L : ℝ} (hL : 0 < L) (t : ℝ) (n : ℕ) :
    HasCompactSupport (ccModKSmooth α c₀ L t n) := by
  have h1 : HasCompactSupport (ccK0Smooth α c₀ L n) :=
    (ccBumpSeq n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (ccK0_hasCompactSupport hL)
  have h2 : HasCompactSupport (fun u : ℝ => (ccK0Smooth α c₀ L n u : ℂ)) :=
    h1.comp_left Complex.ofReal_zero
  exact h2.mul_left

lemma norm_paperFT_ccBumpNormed_le_one (n : ℕ) (w : ℝ) :
    ‖Zeta23.paperFT (fun y => (ccBumpNormed n y : ℂ)) (w : ℂ)‖ ≤ 1 := by
  unfold Zeta23.paperFT
  calc ‖∫ y : ℝ, (ccBumpNormed n y : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (y : ℂ))‖
      ≤ ∫ y : ℝ, ‖(ccBumpNormed n y : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (y : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y : ℝ, ccBumpNormed n y := by
        refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ccBumpNormed_nonneg n y),
            show Complex.I * (w : ℂ) * (y : ℂ) = ((w * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := ccBumpNormed_integral n

lemma tendsto_paperFT_ccBumpNormed (w : ℂ) :
    Tendsto (fun n : ℕ => Zeta23.paperFT (fun y => (ccBumpNormed n y : ℂ)) w) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (fun y : ℝ => Complex.exp (Complex.I * w * (y : ℂ))) 0 :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδ_bd⟩ := hcont (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  have hr_lt : 1 / ((n : ℝ) + 1) < δ :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
  have h1 : (1 : ℂ) = ∫ y : ℝ, (ccBumpNormed n y : ℂ) :=
    ((integral_ofReal (f := ccBumpNormed n)).trans (by rw [ccBumpNormed_integral n]; simp)).symm
  have hint1 : Integrable (fun y : ℝ => (ccBumpNormed n y : ℂ) * Complex.exp (Complex.I * w * (y : ℂ))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp (ccBumpSeq n).continuous_normed).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    · exact ((ccBumpSeq n).hasCompactSupport_normed.comp_left Complex.ofReal_zero).mul_right
  have hint2 : Integrable (fun y : ℝ => (ccBumpNormed n y : ℂ)) :=
    ((ccBumpSeq n).integrable_normed).ofReal
  rw [dist_eq_norm]
  unfold Zeta23.paperFT
  rw [h1, ← MeasureTheory.integral_sub hint1 hint2]
  have hsub_eq : (fun y : ℝ => (ccBumpNormed n y : ℂ) * Complex.exp (Complex.I * w * (y : ℂ)) -
      (ccBumpNormed n y : ℂ)) =
      fun y : ℝ => (ccBumpNormed n y : ℂ) * (Complex.exp (Complex.I * w * (y : ℂ)) - 1) := by
    ext y; ring
  rw [hsub_eq]
  have hpt : ∀ y : ℝ, ‖(ccBumpNormed n y : ℂ) * (Complex.exp (Complex.I * w * (y : ℂ)) - 1)‖ ≤
      ccBumpNormed n y * (ε / 2) := by
    intro y
    by_cases hy : 1 / ((n : ℝ) + 1) ≤ |y|
    · rw [ccBumpNormed_eq_zero_of_abs_ge n hy]; simp
    · have hlt : |y| < δ := lt_trans (not_le.mp hy) hr_lt
      have hdist := hδ_bd (by simpa [Real.dist_eq] using hlt)
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, dist_eq_norm] at hdist
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ccBumpNormed_nonneg n y)]
      exact mul_le_mul_of_nonneg_left hdist.le (ccBumpNormed_nonneg n y)
  have hsub_int : Integrable (fun y : ℝ => (ccBumpNormed n y : ℂ) * (Complex.exp (Complex.I * w * (y : ℂ)) - 1)) := by
    rw [← hsub_eq]; exact hint1.sub hint2
  have hle : ‖∫ y : ℝ, (ccBumpNormed n y : ℂ) * (Complex.exp (Complex.I * w * (y : ℂ)) - 1)‖ ≤ ε / 2 := by
    calc ‖∫ y : ℝ, (ccBumpNormed n y : ℂ) * (Complex.exp (Complex.I * w * (y : ℂ)) - 1)‖
        ≤ ∫ y : ℝ, ‖(ccBumpNormed n y : ℂ) * (Complex.exp (Complex.I * w * (y : ℂ)) - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, ccBumpNormed n y * (ε / 2) :=
          MeasureTheory.integral_mono hsub_int.norm
            ((ccBumpSeq n).integrable_normed.mul_const _) hpt
      _ = (∫ y : ℝ, ccBumpNormed n y) * (ε / 2) := MeasureTheory.integral_mul_const _ _
      _ = ε / 2 := by rw [ccBumpNormed_integral n, one_mul]
  linarith

/-- Exact Fourier product identity for the smoothed kernel for ALL `z : ℂ`:
`paperFT (ccModKSmooth α c₀ L t n) z = paperFT (ccModK α c₀ L t) z * paperFT (ccBumpNormed n) (z - t)`. -/
theorem paperFT_ccModKSmooth_eq {α c₀ L : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L)
    (t : ℝ) (n : ℕ) (z : ℂ) :
    Zeta23.paperFT (ccModKSmooth α c₀ L t n) z =
      Zeta23.paperFT (ccModK α c₀ L t) z *
        Zeta23.paperFT (fun y => (ccBumpNormed n y : ℂ)) (z - (t : ℂ)) := by
  unfold Zeta23.paperFT ccModKSmooth ccModK ccK0Smooth
  have hinner : ∀ u : ℝ,
      Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        (((ccBumpNormed n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ccK0 α c₀ L) u : ℝ) : ℂ) *
        Complex.exp (Complex.I * z * (u : ℂ)) =
      ∫ y : ℝ, (ccBumpNormed n y : ℂ) * (ccK0 α c₀ L (u - y) : ℂ) *
        Complex.exp (Complex.I * (z - (t : ℂ)) * (u : ℂ)) := by
    intro u
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hcoe : ((∫ y : ℝ, ccBumpNormed n y * ccK0 α c₀ L (u - y) : ℝ) : ℂ) =
        ∫ y : ℝ, ((ccBumpNormed n y * ccK0 α c₀ L (u - y) : ℝ) : ℂ) :=
      (integral_ofReal (f := fun y => ccBumpNormed n y * ccK0 α c₀ L (u - y))).symm
    rw [hcoe, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hexp : Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (Complex.I * z * (u : ℂ)) =
        Complex.exp (Complex.I * (z - (t : ℂ)) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    push_cast
    calc Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * ((ccBumpNormed n y : ℂ) * (ccK0 α c₀ L (u - y) : ℂ)) *
            Complex.exp (Complex.I * z * (u : ℂ))
        = (ccBumpNormed n y : ℂ) * (ccK0 α c₀ L (u - y) : ℂ) *
            (Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (Complex.I * z * (u : ℂ))) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hinner]
  have hfub : Integrable (Function.uncurry fun u y : ℝ =>
      (ccBumpNormed n y : ℂ) * (ccK0 α c₀ L (u - y) : ℂ) *
        Complex.exp (Complex.I * (z - (t : ℂ)) * (u : ℂ))) (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        (ccBumpNormed n p.2 : ℂ) * (ccK0 α c₀ L (p.1 - p.2) : ℂ) *
          Complex.exp (Complex.I * (z - (t : ℂ)) * (p.1 : ℂ))) :=
      ((Complex.continuous_ofReal.comp ((ccBumpSeq n).continuous_normed.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp ((ccK0_continuous hα hαc hL).comp (continuous_fst.sub continuous_snd)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))
    have hcs : HasCompactSupport (fun p : ℝ × ℝ =>
        (ccBumpNormed n p.2 : ℂ) * (ccK0 α c₀ L (p.1 - p.2) : ℂ) *
          Complex.exp (Complex.I * (z - (t : ℂ)) * (p.1 : ℂ))) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -(L + 1)) (b := L + 1)).prod (isCompact_Icc (a := -1) (b := 1))) fun p hp => ?_
      rw [Function.mem_support] at hp
      have hφ_ne : ccBumpNormed n p.2 ≠ 0 := fun h => hp (by simp [h])
      have hk_ne : ccK0 α c₀ L (p.1 - p.2) ≠ 0 := fun h => hp (by simp [h])
      have hp2 : |p.2| ≤ 1 := by
        by_contra hgt
        have h1 : 1 / ((n : ℝ) + 1) ≤ |p.2| := le_trans
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)) (not_le.mp hgt).le
        exact hφ_ne (ccBumpNormed_eq_zero_of_abs_ge n h1)
      have hp12 : |p.1 - p.2| ≤ L := by
        by_contra hgt; exact hk_ne (ccK0_eq_zero_of_abs_gt (not_le.mp hgt))
      have hp1 : |p.1| ≤ L + 1 := by
        have htri : |p.1| ≤ |p.1 - p.2| + |p.2| := by simpa [sub_add_cancel] using abs_add_le (p.1 - p.2) p.2
        linarith
      exact ⟨abs_le.mp hp1, abs_le.mp hp2⟩
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [MeasureTheory.integral_integral_swap hfub]
  have hshift : ∀ y : ℝ,
      ∫ u : ℝ, (ccBumpNormed n y : ℂ) * (ccK0 α c₀ L (u - y) : ℂ) *
          Complex.exp (Complex.I * (z - (t : ℂ)) * (u : ℂ)) =
        (∫ v : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))) * (ccK0 α c₀ L v : ℂ) *
          Complex.exp (Complex.I * z * (v : ℂ))) *
        ((ccBumpNormed n y : ℂ) * Complex.exp (Complex.I * (z - (t : ℂ)) * (y : ℂ))) := by
    intro y
    rw [← MeasureTheory.integral_mul_const]
    rw [← MeasureTheory.integral_sub_right_eq_self
      (fun u : ℝ => (ccBumpNormed n y : ℂ) * (ccK0 α c₀ L (u - y) : ℂ) *
        Complex.exp (Complex.I * (z - (t : ℂ)) * (u : ℂ))) (-y)]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    have hvy : v - -y = v + y := by ring
    have hsub : v + y - y = v := by ring
    rw [hvy, hsub]
    have hexp : Complex.exp (Complex.I * (z - (t : ℂ)) * ((v + y : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))) * Complex.exp (Complex.I * z * (v : ℂ)) *
          Complex.exp (Complex.I * (z - (t : ℂ)) * (y : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  simp_rw [hshift]
  rw [MeasureTheory.integral_const_mul]

/-! ## 2. Exact Weil Explicit Formula for `ccModK` -/

/-- **Weil Explicit Formula for the Carneiro–Chandee Kernel:**
Under `RiemannHypothesis`, for any `0 < α ≤ c₀`, `0 < L`, and `t : ℝ`,
the zero sum `∑'_ρ m_ρ * ccG α c₀ L (t - ρ.im)` converges absolutely and equals
`Zeta23.EF.literatureRHS (ccModK α c₀ L t)`. -/
theorem weil_explicit_formula_ccK0 (hRH : RiemannHypothesis)
    {α c₀ L : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) (t : ℝ) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * (ccG α c₀ L (t - (ρ : ℂ).im) : ℂ)) ∧
    (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * (ccG α c₀ L (t - (ρ : ℂ).im) : ℂ)) =
      Zeta23.EF.literatureRHS (ccModK α c₀ L t) := by
  have h_ef : ∀ n : ℕ,
      Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (ccModKSmooth α c₀ L t n) (Zeta23.gammaOf (ρ : ℂ))) ∧
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (ccModKSmooth α c₀ L t n) (Zeta23.gammaOf (ρ : ℂ))) =
        Zeta23.EF.literatureRHS (ccModKSmooth α c₀ L t n) := fun n =>
    Zeta23.WeilEF.EF_lit_zetaZeroConfig (ccModKSmooth α c₀ L t n)
      (contDiff_ccModKSmooth hα hαc hL t n) (hasCompactSupport_ccModKSmooth hL t n)
  -- Common `1 / (1 + (t - r)²)` upper bound for `ccG α c₀ L (t - r)`
  set M_G : ℝ := ((Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1)) *
      ((c₀ ^ 2 - α ^ 2) / 2) * max (1 / α ^ 2) 1
  have hMG_nn : 0 ≤ M_G := by
    have h1 : 0 ≤ (Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1) :=
      div_nonneg (by linarith [Real.cosh_pos (α * L)]) (cosh_sub_one_pos (mul_pos hα hL)).le
    have h2 : 0 ≤ (c₀ ^ 2 - α ^ 2) / 2 := by nlinarith [pow_le_pow_left₀ hα.le hαc 2]
    have h3 : 0 ≤ max (1 / α ^ 2) 1 := le_trans zero_le_one (le_max_right _ _)
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hG_inv : ∀ v : ℝ, ccG α c₀ L v ≤ M_G * (1 / (1 + v ^ 2)) := by
    intro v
    have h1 := ccG_le_inv_sq (v := v) hα hαc hL
    have hinv : 1 / (α ^ 2 + v ^ 2) ≤ max (1 / α ^ 2) 1 * (1 / (1 + v ^ 2)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hα1 : 1 ≤ max (1 / α ^ 2) 1 * α ^ 2 := by
        have := mul_le_mul_of_nonneg_right (le_max_left (1 / α ^ 2) 1) (sq_nonneg α)
        rwa [one_div_mul_cancel (pow_ne_zero 2 hα.ne')] at this
      have hv1 : v ^ 2 ≤ max (1 / α ^ 2) 1 * v ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg v) (le_max_right _ _)
      linarith
    have hfac_nn : 0 ≤ ((Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1)) * ((c₀ ^ 2 - α ^ 2) / 2) := by
      have hch : 0 ≤ (Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1) :=
        div_nonneg (by linarith [Real.cosh_pos (α * L)]) (cosh_sub_one_pos (mul_pos hα hL)).le
      have hdiff : 0 ≤ (c₀ ^ 2 - α ^ 2) / 2 := by nlinarith [pow_le_pow_left₀ hα.le hαc 2]
      exact mul_nonneg hch hdiff
    have hrew : ((Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1)) *
          ((c₀ ^ 2 - α ^ 2) / (2 * (α ^ 2 + v ^ 2))) =
        (((Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1)) * ((c₀ ^ 2 - α ^ 2) / 2)) *
          (1 / (α ^ 2 + v ^ 2)) := by
      field_simp [(by positivity : 0 < α ^ 2 + v ^ 2).ne', (cosh_sub_one_pos (mul_pos hα hL)).ne']
    rw [hrew] at h1
    calc ccG α c₀ L v ≤ _ := h1
      _ ≤ (((Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1)) * ((c₀ ^ 2 - α ^ 2) / 2)) *
            (max (1 / α ^ 2) 1 * (1 / (1 + v ^ 2))) := mul_le_mul_of_nonneg_left hinv hfac_nn
      _ = M_G * (1 / (1 + v ^ 2)) := by simp only [M_G]; ring
  -- Summability of zero majorant via `zero_sum_inv_sq`
  have hzero_maj_summ : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG α c₀ L (t - (ρ : ℂ).im)) := by
    have hsq := (Zeta23.WeilEF.zero_sum_inv_sq Zeta23.zetaSeam).mul_left (M_G * (2 * (1 + t ^ 2)))
    refine Summable.of_nonneg_of_le
      (fun ρ => mul_nonneg (Nat.cast_nonneg _) (ccG_nonneg hα hαc hL))
      (fun ρ => ?_) hsq
    have hshift : 1 + (ρ : ℂ).im ^ 2 ≤ 2 * (1 + t ^ 2) * (1 + (t - (ρ : ℂ).im) ^ 2) := by
      have h1 : (ρ : ℂ).im ^ 2 ≤ 2 * t ^ 2 + 2 * (t - (ρ : ℂ).im) ^ 2 := by
        nlinarith [sq_nonneg ((ρ : ℂ).im - 2 * t), sq_nonneg (t - (ρ : ℂ).im)]
      nlinarith [sq_nonneg t, sq_nonneg (t - (ρ : ℂ).im)]
    have hdiv : 1 / (1 + (t - (ρ : ℂ).im) ^ 2) ≤ 2 * (1 + t ^ 2) / (1 + (ρ : ℂ).im ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hγ_re : ((Zeta23.gammaOf (ρ : ℂ)).re) = (ρ : ℂ).im := by
      unfold Zeta23.gammaOf
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH (ρ : ℂ) ρ.2
      simp [Complex.div_I, hre]
    have hγ_im : ((Zeta23.gammaOf (ρ : ℂ)).im) = 0 := by
      unfold Zeta23.gammaOf
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH (ρ : ℂ) ρ.2
      simp [Complex.div_I, hre]
    have hnsq : Complex.normSq (Zeta23.gammaOf (ρ : ℂ)) = (ρ : ℂ).im ^ 2 := by
      rw [Complex.normSq_apply, hγ_re, hγ_im, mul_zero, add_zero, sq]
    have hbound1 : ccG α c₀ L (t - (ρ : ℂ).im) ≤
        M_G * (2 * (1 + t ^ 2)) / (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ))) := by
      rw [hnsq]
      calc ccG α c₀ L (t - (ρ : ℂ).im) ≤ M_G * (1 / (1 + (t - (ρ : ℂ).im) ^ 2)) := hG_inv _
        _ ≤ M_G * (2 * (1 + t ^ 2) / (1 + (ρ : ℂ).im ^ 2)) := mul_le_mul_of_nonneg_left hdiv hMG_nn
        _ = M_G * (2 * (1 + t ^ 2)) / (1 + (ρ : ℂ).im ^ 2) := by ring
    calc (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG α c₀ L (t - (ρ : ℂ).im)
        ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (M_G * (2 * (1 + t ^ 2)) / (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)))) :=
          mul_le_mul_of_nonneg_left hbound1 (Nat.cast_nonneg _)
      _ = M_G * (2 * (1 + t ^ 2)) * ((Zeta23.zeroMult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)))) := by ring
  have hzero_summ : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * (ccG α c₀ L (t - (ρ : ℂ).im) : ℂ)) := by
    refine Summable.of_norm ?_
    refine hzero_maj_summ.congr fun ρ => ?_
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ccG_nonneg hα hαc hL)]
  refine ⟨hzero_summ, ?_⟩
  -- Take `n → ∞` on LHS and RHS of `h_ef n`
  have hγ_real : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      Zeta23.gammaOf (ρ : ℂ) = ((ρ : ℂ).im : ℂ) := fun ρ => by
    unfold Zeta23.gammaOf
    have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH (ρ : ℂ) ρ.2
    have hρ_eq : (ρ : ℂ) = (1 / 2 : ℂ) + ((ρ : ℂ).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    conv_lhs => rw [hρ_eq]
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ Complex.I_ne_zero]
  have hLHS_lim : Tendsto (fun n : ℕ =>
      ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (ccModKSmooth α c₀ L t n) (Zeta23.gammaOf (ρ : ℂ)))
      atTop (𝓝 (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * (ccG α c₀ L (t - (ρ : ℂ).im) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hzero_maj_summ (fun ρ => ?_)
      (Eventually.of_forall fun n ρ => ?_)
    · rw [hγ_real ρ]
      simp_rw [paperFT_ccModKSmooth_eq hα hαc hL t _ ((ρ : ℂ).im : ℂ),
        show Zeta23.paperFT (ccModK α c₀ L t) ((ρ : ℂ).im : ℂ) = (ccG α c₀ L (t - (ρ : ℂ).im) : ℂ) from
          paperFT_ccK0_mod hα hαc hL t (ρ : ℂ).im]
      simpa [mul_assoc] using (tendsto_paperFT_ccBumpNormed (((ρ : ℂ).im : ℂ) - (t : ℂ))).const_mul
        ((Zeta23.zeroMult (ρ : ℂ) : ℂ) * (ccG α c₀ L (t - (ρ : ℂ).im) : ℂ))
    · rw [hγ_real ρ, paperFT_ccModKSmooth_eq hα hαc hL t n ((ρ : ℂ).im : ℂ),
        show Zeta23.paperFT (ccModK α c₀ L t) ((ρ : ℂ).im : ℂ) = (ccG α c₀ L (t - (ρ : ℂ).im) : ℂ) from
          paperFT_ccK0_mod hα hαc hL t (ρ : ℂ).im,
        norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ccG_nonneg hα hαc hL)]
      have hφ_le : ‖Zeta23.paperFT (fun y => (ccBumpNormed n y : ℂ)) (((ρ : ℂ).im : ℂ) - (t : ℂ))‖ ≤ 1 := by
        rw [show (((ρ : ℂ).im : ℂ) - (t : ℂ)) = (((ρ : ℂ).im - t : ℝ) : ℂ) by push_cast; rfl]
        exact norm_paperFT_ccBumpNormed_le_one n _
      calc (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (ccG α c₀ L (t - (ρ : ℂ).im) *
            ‖Zeta23.paperFT (fun y => (ccBumpNormed n y : ℂ)) (((ρ : ℂ).im : ℂ) - (t : ℂ))‖)
          ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (ccG α c₀ L (t - (ρ : ℂ).im) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ_le (ccG_nonneg hα hαc hL)) (Nat.cast_nonneg _)
        _ = (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG α c₀ L (t - (ρ : ℂ).im) := by rw [mul_one]
  -- RHS Term 1: Poles
  have hpole1 : Tendsto (fun n : ℕ => Zeta23.paperFT (ccModKSmooth α c₀ L t n) (Complex.I / 2))
      atTop (𝓝 (Zeta23.paperFT (ccModK α c₀ L t) (Complex.I / 2))) := by
    simp_rw [paperFT_ccModKSmooth_eq hα hαc hL t _ (Complex.I / 2)]
    simpa using (tendsto_paperFT_ccBumpNormed (Complex.I / 2 - (t : ℂ))).const_mul _
  have hpole2 : Tendsto (fun n : ℕ => Zeta23.paperFT (ccModKSmooth α c₀ L t n) (-Complex.I / 2))
      atTop (𝓝 (Zeta23.paperFT (ccModK α c₀ L t) (-Complex.I / 2))) := by
    simp_rw [paperFT_ccModKSmooth_eq hα hαc hL t _ (-Complex.I / 2)]
    simpa using (tendsto_paperFT_ccBumpNormed (-Complex.I / 2 - (t : ℂ))).const_mul _
  -- RHS Term 2: Finite Prime Sum
  set Nmax : ℕ := ⌈Real.exp (L + 1)⌉₊ + 1
  have hprime_lim : Tendsto (fun n : ℕ =>
      ∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
        (ccModKSmooth α c₀ L t n (Real.log m) + ccModKSmooth α c₀ L t n (-Real.log m)))
      atTop (𝓝 (∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
        (ccModK α c₀ L t (Real.log m) + ccModK α c₀ L t (-Real.log m)))) := by
    have hvan_s : ∀ n m : ℕ, m ∉ Finset.range Nmax →
        ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
          (ccModKSmooth α c₀ L t n (Real.log m) + ccModKSmooth α c₀ L t n (-Real.log m)) = 0 := by
      intro n m hm
      rw [Finset.mem_range, not_lt] at hm
      have hm_gt : Real.exp (L + 1) < (m : ℝ) := by
        have h1 : Real.exp (L + 1) ≤ (⌈Real.exp (L + 1)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈Real.exp (L + 1)⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hlog_gt : L + 1 < Real.log (m : ℝ) := by
        rw [← Real.log_exp (L + 1)]; exact Real.log_lt_log (Real.exp_pos _) hm_gt
      have h1 : ccK0Smooth α c₀ L n (Real.log m) = 0 :=
        ccK0Smooth_eq_zero_of_abs_gt n (lt_of_lt_of_le hlog_gt (le_abs_self _))
      have h2 : ccK0Smooth α c₀ L n (-Real.log m) = 0 :=
        ccK0Smooth_eq_zero_of_abs_gt n (by rw [abs_neg]; exact lt_of_lt_of_le hlog_gt (le_abs_self _))
      simp [ccModKSmooth, h1, h2]
    have hvan_k : ∀ m : ℕ, m ∉ Finset.range Nmax →
        ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
          (ccModK α c₀ L t (Real.log m) + ccModK α c₀ L t (-Real.log m)) = 0 := by
      intro m hm
      rw [Finset.mem_range, not_lt] at hm
      have hm_gt : Real.exp (L + 1) < (m : ℝ) := by
        have h1 : Real.exp (L + 1) ≤ (⌈Real.exp (L + 1)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈Real.exp (L + 1)⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hlog_gt : L < Real.log (m : ℝ) := by
        have : L + 1 < Real.log (m : ℝ) := by rw [← Real.log_exp (L + 1)]; exact Real.log_lt_log (Real.exp_pos _) hm_gt
        linarith
      have h1 : ccK0 α c₀ L (Real.log m) = 0 :=
        ccK0_eq_zero_of_abs_gt (lt_of_lt_of_le hlog_gt (le_abs_self _))
      have h2 : ccK0 α c₀ L (-Real.log m) = 0 :=
        ccK0_eq_zero_of_abs_gt (by rw [abs_neg]; exact lt_of_lt_of_le hlog_gt (le_abs_self _))
      simp [ccModK, h1, h2]
    have heq_s : ∀ n, (∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
          (ccModKSmooth α c₀ L t n (Real.log m) + ccModKSmooth α c₀ L t n (-Real.log m))) =
        ∑ m ∈ Finset.range Nmax, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
          (ccModKSmooth α c₀ L t n (Real.log m) + ccModKSmooth α c₀ L t n (-Real.log m)) := fun n =>
      tsum_eq_sum (hvan_s n)
    have heq_k : (∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
          (ccModK α c₀ L t (Real.log m) + ccModK α c₀ L t (-Real.log m))) =
        ∑ m ∈ Finset.range Nmax, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
          (ccModK α c₀ L t (Real.log m) + ccModK α c₀ L t (-Real.log m)) :=
      tsum_eq_sum hvan_k
    simp_rw [heq_s]; rw [heq_k]
    have hterm_lim : ∀ m : ℕ, Tendsto (fun n =>
        ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
          (ccModKSmooth α c₀ L t n (Real.log m) + ccModKSmooth α c₀ L t n (-Real.log m)))
        atTop (𝓝 (((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
          (ccModK α c₀ L t (Real.log m) + ccModK α c₀ L t (-Real.log m)))) := fun m => by
      have ht_u : ∀ u : ℝ, Tendsto (fun n => ccModKSmooth α c₀ L t n u) atTop (𝓝 (ccModK α c₀ L t u)) := fun u => by
        unfold ccModKSmooth ccModK ccK0Smooth
        have hconv := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
          tendsto_ccBumpSeq_rOut (ccK0_continuous hα hαc hL) u
        exact (Complex.continuous_ofReal.tendsto _ |>.comp hconv).const_mul _
      exact ((ht_u (Real.log m)).add (ht_u (-Real.log m))).const_mul _
    induction (Finset.range Nmax) using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      simp_rw [Finset.sum_insert hm]
      exact (hterm_lim m).add ih
  -- RHS Term 3: Gamma integral via Dominated Convergence
  have hgamma_lim : Tendsto (fun n : ℕ =>
      (1 / (2 * Real.pi) : ℂ) *
        ∫ r : ℝ, Zeta23.paperFT (ccModKSmooth α c₀ L t n) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ))
      atTop (𝓝 ((1 / (2 * Real.pi) : ℂ) *
        ∫ r : ℝ, Zeta23.paperFT (ccModK α c₀ L t) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ))) := by
    apply Tendsto.const_mul
    have hcont_gb : Continuous Zeta23.EF.gammaBracket := by
      have heq : Zeta23.EF.gammaBracket = fun r => 2 * Real.pi * Zeta23.mu r := by
        ext r; unfold Zeta23.EF.gammaBracket Zeta23.mu; field_simp [Real.pi_pos.ne']
      rw [heq]; exact continuous_const.mul Zeta23.gammaFacts.smooth.continuous
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun r => M_G * ((1 / (1 + (t - r) ^ 2)) * |Zeta23.EF.gammaBracket r|))
      (fun n => ?_) ((integrable_inv_add_sq_mul_gammaBracket t).const_mul M_G)
      (fun n => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => ?_)
    · have hft_cont : Continuous (fun r : ℝ => Zeta23.paperFT (ccModKSmooth α c₀ L t n) (r : ℂ)) := by
        have heq : (fun r : ℝ => Zeta23.paperFT (ccModKSmooth α c₀ L t n) (r : ℂ)) =
            fun r => (𝓕 (ccModKSmooth α c₀ L t n)) (-r / (2 * Real.pi)) := by
          ext r; exact Zeta23.EF.paperFT_ofReal_eq_fourier _ r
        rw [heq]
        have hint : Integrable (ccModKSmooth α c₀ L t n) :=
          (contDiff_ccModKSmooth hα hαc hL t n).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_ccModKSmooth hL t n)
        have hfc : Continuous (𝓕 (ccModKSmooth α c₀ L t n)) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hint
        exact hfc.comp (continuous_id.neg.div_const _)
      exact (hft_cont.mul (Complex.continuous_ofReal.comp hcont_gb)).aestronglyMeasurable
    · rw [paperFT_ccModKSmooth_eq hα hαc hL t n (r : ℂ),
        show Zeta23.paperFT (ccModK α c₀ L t) (r : ℂ) = (ccG α c₀ L (t - r) : ℂ) from
          paperFT_ccK0_mod hα hαc hL t r,
        norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (ccG_nonneg hα hαc hL)]
      have hφ_le : ‖Zeta23.paperFT (fun y => (ccBumpNormed n y : ℂ)) ((r : ℂ) - (t : ℂ))‖ ≤ 1 := by
        rw [show ((r : ℂ) - (t : ℂ)) = ((r - t : ℝ) : ℂ) by push_cast; rfl]
        exact norm_paperFT_ccBumpNormed_le_one n _
      calc ccG α c₀ L (t - r) * ‖Zeta23.paperFT (fun y => (ccBumpNormed n y : ℂ)) ((r : ℂ) - (t : ℂ))‖ *
            |Zeta23.EF.gammaBracket r|
          ≤ ccG α c₀ L (t - r) * 1 * |Zeta23.EF.gammaBracket r| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_le (ccG_nonneg hα hαc hL)) (abs_nonneg _)
        _ = ccG α c₀ L (t - r) * |Zeta23.EF.gammaBracket r| := by rw [mul_one]
        _ ≤ M_G * (1 / (1 + (t - r) ^ 2)) * |Zeta23.EF.gammaBracket r| :=
            mul_le_mul_of_nonneg_right (hG_inv (t - r)) (abs_nonneg _)
        _ = M_G * (1 / (1 + (t - r) ^ 2) * |Zeta23.EF.gammaBracket r|) := by ring
    · simp_rw [paperFT_ccModKSmooth_eq hα hαc hL t _ (r : ℂ)]
      simpa [mul_assoc] using ((tendsto_paperFT_ccBumpNormed ((r : ℂ) - (t : ℂ))).const_mul
        (Zeta23.paperFT (ccModK α c₀ L t) (r : ℂ))).mul_const (Zeta23.EF.gammaBracket r : ℂ)
  have hRHS_lim : Tendsto (fun n : ℕ => Zeta23.EF.literatureRHS (ccModKSmooth α c₀ L t n))
      atTop (𝓝 (Zeta23.EF.literatureRHS (ccModK α c₀ L t))) := by
    unfold Zeta23.EF.literatureRHS
    exact ((hpole1.add hpole2).sub hprime_lim).add hgamma_lim
  have hRHS_eq : Tendsto (fun n : ℕ =>
      ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (ccModKSmooth α c₀ L t n) (Zeta23.gammaOf (ρ : ℂ)))
      atTop (𝓝 (Zeta23.EF.literatureRHS (ccModK α c₀ L t))) :=
    hRHS_lim.congr fun n => (h_ef n).2.symm
  exact tendsto_nhds_unique hLHS_lim hRHS_eq

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `ccBumpNormed 0` integrates to `1`. -/
example : ∫ y : ℝ, ccBumpNormed 0 y = 1 :=
  ccBumpNormed_integral 0

end HardGapBarrier1.HadamardBFH
