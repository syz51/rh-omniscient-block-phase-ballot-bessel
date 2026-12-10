/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import FormalMath.Zeta23.XiPrime.Hardy.ZFunction
import FormalMath.Zeta23.GammaFacts.StirlingVert
import HardGapBarrier1.HadamardBFH.T2A_HadamardShiftPart2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pure-AH Cauchy-Pompeiu — Branch-Free Riemann–Siegel Phase `ϑ`, `N̄`, & Stirling `χ` Bounds

Pure-Mathlib analytic foundations for the discharge of `the sharp-cutoff Cauchy-Pompeiu bound`:
1. Exact branch-free Riemann–Siegel theta `rsTheta t = ∫_0^t Re(Γℝ'/Γℝ)(1/2 + i y) dy` and
   `Nbar t = rsTheta t / π + 1`, with proved identity
   `Complex.exp (4 * π * I * Nbar t) * chiFE (1/2 + i t)^2 = 1` for ALL `t : ℝ`.
2. Exact derivative `HasDerivAt Nbar ((gG t).re / π) t` and Stirling asymptotic
   `|(gG t).re / π - log(t / (2π)) / (2π)| ≤ 10 / (π t²)` for `t ≥ 1`.
3. Uniform Stirling upper & lower bounds on `‖chiFE (1/2 + α + i u)‖` for ALL `α ∈ [-1/4, 3/4]`
   and `u ≥ 12` (using `Gammaℝ w = (2π / w) * Gammaℝ (w + 2)` on `α ∈ [1/2, 3/4]`).
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate
open Complex MeasureTheory Real Set Filter Topology
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1.HadamardBFH

namespace BallotBessel.ShellBase

noncomputable section

/-! ## 1. Branch-Free Riemann–Siegel Theta `rsTheta` and `Nbar` -/

/-- Branch-free Riemann–Siegel theta function
`ϑ(t) = ∫_0^t Re((Γℝ'/Γℝ)(1/2 + i y)) dy`. -/
def rsTheta (t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..t, (gG y).re

/-- Smooth main zero-counting phase `N̄(t) = ϑ(t) / π + 1`. -/
def Nbar (t : ℝ) : ℝ :=
  rsTheta t / Real.pi + 1

lemma continuous_gG_re : Continuous (fun y : ℝ => (gG y).re) := by
  have hcont_gG : Continuous gG := by
    rw [continuous_iff_continuousAt]
    intro y
    have hre : 0 < (sline y).re := by simp [sline]
    have hΓan := Zeta23.WeilEF.analyticAt_Gammaℝ hre
    have hld : ContinuousAt (logDeriv Complex.Gammaℝ) (sline y) := by
      have : logDeriv Complex.Gammaℝ = fun s => deriv Complex.Gammaℝ s / Complex.Gammaℝ s := by
        ext s; exact logDeriv_apply _ s
      rw [this]
      exact hΓan.deriv.continuousAt.div hΓan.continuousAt (Gfun_ne_zero y)
    have hline : Continuous sline :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact hld.comp (f := sline) hline.continuousAt
  exact Complex.continuous_re.comp hcont_gG

lemma hasDerivAt_rsTheta (t : ℝ) : HasDerivAt rsTheta (gG t).re t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_gG_re.intervalIntegrable 0 t)
    (continuous_gG_re.stronglyMeasurableAtFilter volume (𝓝 t)) continuous_gG_re.continuousAt

lemma continuous_rsTheta : Continuous rsTheta :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_rsTheta t).continuousAt

lemma hasDerivAt_Nbar (t : ℝ) : HasDerivAt Nbar ((gG t).re / Real.pi) t :=
  ((hasDerivAt_rsTheta t).div_const Real.pi).add_const 1

lemma continuous_Nbar : Continuous Nbar :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Nbar t).continuousAt

lemma rsTheta_zero : rsTheta 0 = 0 := by
  unfold rsTheta; exact intervalIntegral.integral_same

lemma ephase_zero : ephase 0 = 1 := by
  unfold ephase Gfun sline
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  set r : ℝ := Real.pi ^ (-(1 / 2 : ℝ) / 2) * Real.Gamma ((1 / 2 : ℝ) / 2)
  have hreal : Complex.Gammaℝ (1 / 2 : ℂ) = (r : ℂ) := by
    rw [Complex.Gammaℝ_def]
    have hpi : ((Real.pi : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) / 2) =
        (((Real.pi : ℝ) ^ (-(1 / 2 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
    have hgam : Complex.Gamma ((1 / 2 : ℂ) / 2) = ((Real.Gamma ((1 / 2 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) / 2 = (((1 / 2 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.Gamma_ofReal]
    rw [hpi, hgam]; simp [r]
  have hpos : 0 < r :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by norm_num))
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_self (Complex.ofReal_ne_zero.mpr hpos.ne')]

/-- Exact branch-free phase identity: `exp (i ϑ(t)) = ephase t` for ALL `t : ℝ`. -/
theorem exp_I_rsTheta_eq_ephase (t : ℝ) :
    Complex.exp ((rsTheta t : ℂ) * Complex.I) = ephase t := by
  let h : ℝ → ℂ := fun y => Complex.exp (-((rsTheta y : ℂ) * Complex.I)) * ephase y
  have hderiv : ∀ y : ℝ, HasDerivAt h 0 y := by
    intro y
    have h1 : HasDerivAt (fun x : ℝ => -((rsTheta x : ℂ) * Complex.I))
        (-(((gG y).re : ℂ) * Complex.I)) y :=
      (((hasDerivAt_rsTheta y).ofReal_comp).mul_const Complex.I).neg
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-((rsTheta x : ℂ) * Complex.I)))
        (Complex.exp (-((rsTheta y : ℂ) * Complex.I)) * (-(((gG y).re : ℂ) * Complex.I))) y :=
      h1.cexp
    have h3 := h2.mul (hasDerivAt_ephase y)
    refine h3.congr_deriv ?_
    ring
  have hconst : h t = h 0 := is_const_of_deriv_eq_zero (fun y => (hderiv y).differentiableAt)
    (fun y => (hderiv y).deriv) t 0
  have h0 : h 0 = 1 := by simp [h, rsTheta_zero, ephase_zero]
  have ht : Complex.exp (-((rsTheta t : ℂ) * Complex.I)) * ephase t = 1 := hconst.trans h0
  calc Complex.exp ((rsTheta t : ℂ) * Complex.I)
      = Complex.exp ((rsTheta t : ℂ) * Complex.I) *
          (Complex.exp (-((rsTheta t : ℂ) * Complex.I)) * ephase t) := by rw [ht, mul_one]
    _ = (Complex.exp ((rsTheta t : ℂ) * Complex.I) *
          Complex.exp (-((rsTheta t : ℂ) * Complex.I))) * ephase t := by ring
    _ = ephase t := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Exact critical-line functional-equation phase cancellation:
`exp (4 π i N̄(t)) * χ(1/2 + i t)² = 1` for ALL `t : ℝ`. -/
theorem exp_four_pi_I_Nbar_mul_chiFE_sq (t : ℝ) :
    Complex.exp (4 * (Real.pi : ℂ) * Complex.I * (Nbar t : ℂ)) * chiFE (sline t) ^ 2 = 1 := by
  have harg : 4 * (Real.pi : ℂ) * Complex.I * (Nbar t : ℂ) =
      4 * ((rsTheta t : ℂ) * Complex.I) + 2 * (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold Nbar; push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]; ring
  rw [harg, Complex.exp_add,
      show (2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by norm_num,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one,
      show (4 : ℂ) * ((rsTheta t : ℂ) * Complex.I) = ((4 : ℕ) : ℂ) * ((rsTheta t : ℂ) * Complex.I) by norm_num,
      Complex.exp_nat_mul, exp_I_rsTheta_eq_ephase t]
  calc ephase t ^ 4 * chiFE (sline t) ^ 2
      = (ephase t ^ 2 * chiFE (sline t)) ^ 2 := by ring
    _ = 1 := by rw [ephase_sq t, one_pow]

/-- If `2 * (N̄(γ) - θ) = k` for some integer `k : ℤ`, then `exp(4 π i θ) * χ(1/2 + i γ)² = 1`. -/
theorem exp_four_pi_I_mul_chiFE_sq_of_half_int {γ θ : ℝ} {k : ℤ}
    (hk : 2 * (Nbar γ - θ) = (k : ℝ)) :
    Complex.exp (4 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) * chiFE (sline γ) ^ 2 = 1 := by
  have hθ : (θ : ℂ) = (Nbar γ : ℂ) - ((k : ℂ) / 2) := by
    have : θ = Nbar γ - (k : ℝ) / 2 := by linarith
    rw [this]; push_cast; ring
  have harg : 4 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      4 * (Real.pi : ℂ) * Complex.I * (Nbar γ : ℂ) + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hθ]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact exp_four_pi_I_Nbar_mul_chiFE_sq γ

/-! ## 2. Stirling Derivative Bounds for `N̄` and `Γℝ` on `0 < σ ≤ 2` -/

/-- Pointwise Stirling bound on `Re(logDeriv Γℝ (σ + i t))` for ALL `0 < σ ≤ 2` and `t ≥ 1`. -/
lemma re_logDeriv_Gammaℝ_stirling {σ t : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) (ht : 1 ≤ t) :
    |(logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
      (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi))| ≤ 10 / t ^ 2 := by
  have hre_pos : 0 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simp [hσ0]
  rw [Zeta23.RvM.logDeriv_Gammaℝ hre_pos]
  have ha0 : 0 < σ / 2 := by linarith
  have ha1 : σ / 2 ≤ 1 := by linarith
  have ht2 : 1 / 2 ≤ |t / 2| := by rw [abs_of_pos (by linarith)]; linarith
  have hst := Zeta23.StirlingVert.re_digamma_stirling' ha0 ha1 ht2
  have harg : (((σ : ℂ) + (t : ℂ) * Complex.I) / 2) =
      (((σ / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) := by push_cast; ring
  have hre_eq : (-(Real.log Real.pi : ℂ) / 2 +
      (1 / 2 : ℂ) * Complex.digamma (((σ : ℂ) + (t : ℂ) * Complex.I) / 2)).re =
      -(Real.log Real.pi) / 2 + (1 / 2 : ℝ) *
        (Complex.digamma (((σ / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ))).re := by
    rw [harg]; simp [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re]
  have hlog_eq : Real.log (t / (2 * Real.pi)) = Real.log |t / 2| - Real.log Real.pi := by
    rw [abs_of_pos (by linarith), Real.log_div (by linarith) (by positivity),
        Real.log_div (by linarith) two_ne_zero, Real.log_mul two_ne_zero Real.pi_pos.ne']
    ring
  rw [hre_eq, hlog_eq]
  have hdiff : -(Real.log Real.pi) / 2 + (1 / 2 : ℝ) *
        (Complex.digamma (((σ / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ))).re -
      (1 / 2 : ℝ) * (Real.log |t / 2| - Real.log Real.pi) =
      (1 / 2 : ℝ) * ((Complex.digamma (((σ / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ))).re -
        Real.log |t / 2|) := by ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * abs ((Complex.digamma (((σ / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ))).re -
          Real.log |t / 2|)
      ≤ (1 / 2 : ℝ) * (5 / (t / 2) ^ 2) := by gcongr
    _ = 10 / t ^ 2 := by field_simp; ring

/-- Exact Stirling derivative bound for `N̄(t)`:
`|(gG t).re / π - log(t / (2π)) / (2π)| ≤ 10 / (π t²)` for all `t ≥ 1`. -/
theorem deriv_Nbar_stirling {t : ℝ} (ht : 1 ≤ t) :
    |(gG t).re / Real.pi - Real.log (t / (2 * Real.pi)) / (2 * Real.pi)| ≤
      10 / (Real.pi * t ^ 2) := by
  have h := re_logDeriv_Gammaℝ_stirling (σ := 1 / 2) (by norm_num) (by norm_num) ht
  have hgG : gG t = logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    unfold gG sline; push_cast; rfl
  rw [hgG]
  have hrew : (logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re / Real.pi -
      Real.log (t / (2 * Real.pi)) / (2 * Real.pi) =
      ((logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re -
        (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi))) / Real.pi := by ring
  rw [hrew, abs_div, abs_of_pos Real.pi_pos]
  calc _ ≤ (10 / t ^ 2) / Real.pi := div_le_div_of_nonneg_right h Real.pi_pos.le
    _ = 10 / (Real.pi * t ^ 2) := by ring

/-- Extended Stirling ratio bound for `Γℝ` on `0 < σ₁ ≤ σ₂ ≤ 2` and `t ≥ 1`. -/
theorem log_norm_Gammaℝ_ratio_bound_pos {σ₁ σ₂ t : ℝ} (h1 : 0 < σ₁) (h12 : σ₁ ≤ σ₂)
    (h2 : σ₂ ≤ 2) (ht : 1 ≤ t) :
    |Real.log (‖Complex.Gammaℝ ((σ₂ : ℂ) + (t : ℂ) * Complex.I)‖ /
               ‖Complex.Gammaℝ ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖) -
      ((σ₂ - σ₁) / 2) * Real.log (t / (2 * Real.pi))| ≤ 10 * (σ₂ - σ₁) / t ^ 2 := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · have hne : Complex.Gammaℝ ((σ₁ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp [h1])
    rw [div_self (norm_ne_zero_iff.mpr hne), Real.log_one]; simp
  have hre_pos : ∀ σ ∈ Set.Icc σ₁ σ₂, 0 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := fun σ hσ => by
    simp; linarith [hσ.1]
  have hne : ∀ σ ∈ Set.Icc σ₁ σ₂, Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    fun σ hσ => Complex.Gammaℝ_ne_zero_of_re_pos (hre_pos σ hσ)
  have hcont : ContinuousOn (fun σ : ℝ => (logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I)).re)
      (Set.uIcc σ₁ σ₂) := by
    rw [Set.uIcc_of_le hlt.le]
    intro σ hσ
    have hΓan := Zeta23.WeilEF.analyticAt_Gammaℝ (hre_pos σ hσ)
    have hld : ContinuousAt (logDeriv Complex.Gammaℝ) ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      have : logDeriv Complex.Gammaℝ = fun s => deriv Complex.Gammaℝ s / Complex.Gammaℝ s := by
        ext s; exact logDeriv_apply _ s
      rw [this]
      exact hΓan.deriv.continuousAt.div hΓan.continuousAt (hne σ hσ)
    have hline : Continuous (fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    exact (Complex.continuous_re.continuousAt.comp
      (hld.comp (f := fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) hline.continuousAt)).continuousWithinAt
  have hftc : ∫ σ in σ₁..σ₂, (logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      Real.log (‖Complex.Gammaℝ ((σ₂ : ℂ) + (t : ℂ) * Complex.I)‖ /
                ‖Complex.Gammaℝ ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun σ : ℝ => Real.log ‖Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      (fun σ hσ => by
        rw [Set.uIcc_of_le hlt.le] at hσ
        exact hasDerivAt_log_norm_hor (Zeta23.WeilEF.differentiableAt_Gammaℝ (hre_pos σ hσ))
          (hne σ hσ))
      hcont.intervalIntegrable
    rw [h0, Real.log_div (norm_ne_zero_iff.mpr (hne σ₂ ⟨hlt.le, le_rfl⟩))
        (norm_ne_zero_iff.mpr (hne σ₁ ⟨le_rfl, hlt.le⟩))]
  have hconst : ((σ₂ - σ₁) / 2) * Real.log (t / (2 * Real.pi)) =
      ∫ _σ in σ₁..σ₂, (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← hftc, hconst, ← intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 10 / t ^ 2)
    (a := σ₁) (b := σ₂)
    (f := fun σ : ℝ => (logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
      (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)))
    (fun σ hσ => by
      rw [Set.uIoc_of_le hlt.le] at hσ
      simpa only [Real.norm_eq_abs] using re_logDeriv_Gammaℝ_stirling (by linarith [hσ.1]) (by linarith [hσ.2]) ht)
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)] at hnorm
  calc |∫ σ in σ₁..σ₂, ((logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
          (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)))|
      ≤ 10 / t ^ 2 * (σ₂ - σ₁) := hnorm
    _ = 10 * (σ₂ - σ₁) / t ^ 2 := by ring

/-! ## 3. Uniform Stirling Bounds on `‖χ(1/2 + α + i u)‖` (`α ∈ [-1/4, 3/4]`, `u ≥ 12`) -/

/-- Functional recurrence `Gammaℝ (w + 2) = (w / (2π)) * Gammaℝ w` for `w.im ≠ 0`. -/
lemma Gammaℝ_add_two {w : ℂ} (hw : w.im ≠ 0) :
    Complex.Gammaℝ (w + 2) = (w / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ w := by
  have hw2 : w / 2 ≠ 0 := by
    intro h; apply hw
    have : w = 0 := by linear_combination 2 * h
    simp [this]
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def,
      show (w + 2) / 2 = w / 2 + 1 by ring, Complex.Gamma_add_one _ hw2,
      show -(w + 2) / 2 = (-w / 2) + (-1 : ℂ) by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      Complex.cpow_neg_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Symmetry `‖Gammaℝ (conj s)‖ = ‖Gammaℝ s‖`. -/
lemma norm_Gammaℝ_conj (s : ℂ) :
    ‖Complex.Gammaℝ (conj s)‖ = ‖Complex.Gammaℝ s‖ := by
  rw [Zeta23.RvM.Gammaℝ_conj s, Complex.norm_conj]

/-- **Uniform Stirling Norm Bounds on `χ(1/2 + α + i u)`:**
For ALL `α ∈ [-1/4, 3/4]` and ALL `u ≥ 12`,
`exp (-4) * (u / (2π)) ^ (-α) ≤ ‖χ(1/2 + α + i u)‖ ≤ exp 4 * (u / (2π)) ^ (-α)`. -/
theorem norm_chiFE_bounds {α u : ℝ} (hα1 : -(1 / 4 : ℝ) ≤ α) (hα2 : α ≤ 3 / 4) (hu : 12 ≤ u) :
    Real.exp (-4) * (u / (2 * Real.pi)) ^ (-α) ≤
      ‖chiFE (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ∧
    ‖chiFE (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      Real.exp 4 * (u / (2 * Real.pi)) ^ (-α) := by
  set s : ℂ := ((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I
  have hu_pos : 0 < u := by linarith
  have hu2pi : 0 < u / (2 * Real.pi) := by positivity
  have hsim : s.im ≠ 0 := by simp [s]; linarith
  have hchi : ‖chiFE s‖ = ‖Complex.Gammaℝ (1 - s)‖ / ‖Complex.Gammaℝ s‖ := by
    rw [chiFE_def, norm_div]
  have h1s_eq : 1 - s = conj (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [s]; ring
    · simp [s]
  have hs_re : 0 < s.re := by simp [s]; linarith
  have hGs_pos : 0 < ‖Complex.Gammaℝ s‖ := norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos hs_re)
  by_cases hα_half : α < 1 / 2
  · have h1s_re : 0 < (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I).re := by simp; linarith
    have hG1s_eq : ‖Complex.Gammaℝ (1 - s)‖ =
        ‖Complex.Gammaℝ (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
      rw [h1s_eq, norm_Gammaℝ_conj]
    have hG1s_pos : 0 < ‖Complex.Gammaℝ (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos h1s_re)
    have hlog_bd : |Real.log ‖chiFE s‖ - (-α) * Real.log (u / (2 * Real.pi))| ≤ 4 := by
      rw [hchi, hG1s_eq]
      by_cases hα0 : 0 ≤ α
      · have h := log_norm_Gammaℝ_ratio_bound_pos (σ₁ := 1 / 2 - α) (σ₂ := 1 / 2 + α) (t := u)
          (by linarith) (by linarith) (by linarith) (by linarith)
        have hinv : Real.log (‖Complex.Gammaℝ (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
            ‖Complex.Gammaℝ s‖) =
            -Real.log (‖Complex.Gammaℝ s‖ /
              ‖Complex.Gammaℝ (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) := by
          rw [Real.log_div hG1s_pos.ne' hGs_pos.ne', Real.log_div hGs_pos.ne' hG1s_pos.ne']; ring
        have hsub : ((1 / 2 + α) - (1 / 2 - α)) / 2 = α := by ring
        rw [hsub] at h
        rw [hinv, show -Real.log (‖Complex.Gammaℝ s‖ /
              ‖Complex.Gammaℝ (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) -
            -α * Real.log (u / (2 * Real.pi)) =
            -(Real.log (‖Complex.Gammaℝ s‖ /
              ‖Complex.Gammaℝ (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) -
              α * Real.log (u / (2 * Real.pi))) by ring, abs_neg]
        have herr : 10 * ((1 / 2 + α) - (1 / 2 - α)) / u ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos hu_pos)]; nlinarith
        exact h.trans herr
      · push Not at hα0
        have h := log_norm_Gammaℝ_ratio_bound_pos (σ₁ := 1 / 2 + α) (σ₂ := 1 / 2 - α) (t := u)
          (by linarith) (by linarith) (by linarith) (by linarith)
        have hsub : ((1 / 2 - α) - (1 / 2 + α)) / 2 = -α := by ring
        rw [hsub] at h
        have herr : 10 * ((1 / 2 - α) - (1 / 2 + α)) / u ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos hu_pos)]; nlinarith
        exact h.trans herr
    have hchi_pos : 0 < ‖chiFE s‖ := norm_pos_iff.mpr (chiFE_ne_zero hsim)
    have hrpow : (u / (2 * Real.pi)) ^ (-α) = Real.exp ((-α) * Real.log (u / (2 * Real.pi))) := by
      rw [Real.rpow_def_of_pos hu2pi]; congr 1; ring
    rw [hrpow, ← Real.exp_add, ← Real.exp_add]
    have hab := abs_le.mp hlog_bd
    constructor
    · rw [← Real.exp_log hchi_pos]; exact Real.exp_le_exp.mpr (by linarith)
    · rw [← Real.exp_log hchi_pos]; exact Real.exp_le_exp.mpr (by linarith)
  · -- Case `1 / 2 ≤ α ≤ 3 / 4`: shift `1 - s` by `+2` using `Gammaℝ_add_two`!
    push Not at hα_half
    have h1s_im : (1 - s).im ≠ 0 := by simp [s]; linarith
    have h1s_ne : 1 - s ≠ 0 := fun h => h1s_im (by rw [h]; simp)
    have hshift : Complex.Gammaℝ (1 - s) = (2 * (Real.pi : ℂ) / (1 - s)) * Complex.Gammaℝ (1 - s + 2) := by
      have h := Gammaℝ_add_two h1s_im
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [h]; field_simp [h1s_ne, hpi]
    have h3s_eq : 1 - s + 2 = conj (((5 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
      rw [map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
      apply Complex.ext
      · simp [s]; ring
      · simp [s]
    have h3s_re : 0 < (((5 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I).re := by simp; linarith
    have hG3s_eq : ‖Complex.Gammaℝ (1 - s + 2)‖ =
        ‖Complex.Gammaℝ (((5 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
      rw [h3s_eq, norm_Gammaℝ_conj]
    have hG3s_pos : 0 < ‖Complex.Gammaℝ (((5 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos h3s_re)
    have hchi_fac : ‖chiFE s‖ = (2 * Real.pi / ‖1 - s‖) *
        (‖Complex.Gammaℝ (((5 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / ‖Complex.Gammaℝ s‖) := by
      rw [hchi, hshift, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, hG3s_eq, mul_div_assoc]
    -- Bound `‖1 - s‖ ∈ [u, 2 u]`
    have hnorm_lo : u ≤ ‖1 - s‖ := by
      have h1 := Complex.abs_im_le_norm (1 - s)
      have h2 : (1 - s).im = -u := by simp [s]
      rw [h2, abs_neg, abs_of_pos hu_pos] at h1; exact h1
    have hnorm_hi : ‖1 - s‖ ≤ 2 * u := by
      have hsq : ‖1 - s‖ ^ 2 ≤ (2 * u) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hr : (1 - s).re = 1 / 2 - α := by simp [s]; ring
        have hi : (1 - s).im = -u := by simp [s]
        rw [hr, hi]; nlinarith
      nlinarith [norm_nonneg (1 - s)]
    -- Apply `log_norm_Gammaℝ_ratio_bound_pos` to `σ₁ = 1/2 + α ∈ [1, 5/4]`, `σ₂ = 5/2 - α ∈ [7/4, 2]`
    have hst := log_norm_Gammaℝ_ratio_bound_pos (σ₁ := 1 / 2 + α) (σ₂ := 5 / 2 - α) (t := u)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hsub : ((5 / 2 - α) - (1 / 2 + α)) / 2 = 1 - α := by ring
    rw [hsub] at hst
    have herr : 10 * ((5 / 2 - α) - (1 / 2 + α)) / u ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (sq_pos_of_pos hu_pos)]; nlinarith
    have hst1 := abs_le.mp (hst.trans herr)
    have hrat_pos : 0 < ‖Complex.Gammaℝ (((5 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
        ‖Complex.Gammaℝ s‖ := div_pos hG3s_pos hGs_pos
    have hpow_split : (u / (2 * Real.pi)) ^ (-α) =
        (2 * Real.pi / u) * (u / (2 * Real.pi)) ^ (1 - α) := by
      rw [show (2 * Real.pi / u) = (u / (2 * Real.pi)) ^ (-1 : ℝ) by
            rw [Real.rpow_neg_one, inv_div],
          ← Real.rpow_add hu2pi]
      congr 1; ring
    have hrat_lo : Real.exp (-1) * (u / (2 * Real.pi)) ^ (1 - α) ≤
        ‖Complex.Gammaℝ (((5 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / ‖Complex.Gammaℝ s‖ := by
      rw [Real.rpow_def_of_pos hu2pi, ← Real.exp_add, ← Real.exp_log hrat_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hrat_hi : ‖Complex.Gammaℝ (((5 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / ‖Complex.Gammaℝ s‖ ≤
        Real.exp 1 * (u / (2 * Real.pi)) ^ (1 - α) := by
      rw [Real.rpow_def_of_pos hu2pi, ← Real.exp_add, ← Real.exp_log hrat_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpre_lo : (1 / 2 : ℝ) * (2 * Real.pi / u) ≤ 2 * Real.pi / ‖1 - s‖ := by
      have : (1 / 2 : ℝ) * (2 * Real.pi / u) = 2 * Real.pi / (2 * u) := by ring
      rw [this]; exact div_le_div_of_nonneg_left (by positivity) (norm_pos_iff.mpr h1s_ne) hnorm_hi
    have hpre_hi : 2 * Real.pi / ‖1 - s‖ ≤ 2 * Real.pi / u :=
      div_le_div_of_nonneg_left (by positivity) hu_pos hnorm_lo
    have he4_lo : Real.exp (-4) ≤ (1 / 2 : ℝ) * Real.exp (-1) := by
      have h1 : (2 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      have h2 : Real.exp (-4) = Real.exp (-3) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      rw [h2, Real.exp_neg]
      exact mul_le_mul_of_nonneg_right (by rw [one_div]; exact inv_anti₀ (by norm_num) h1) (Real.exp_pos _).le
    have he4_hi : Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
    rw [hchi_fac, hpow_split]
    constructor
    · calc Real.exp (-4) * ((2 * Real.pi / u) * (u / (2 * Real.pi)) ^ (1 - α))
          ≤ ((1 / 2 : ℝ) * Real.exp (-1)) * ((2 * Real.pi / u) * (u / (2 * Real.pi)) ^ (1 - α)) :=
            mul_le_mul_of_nonneg_right he4_lo (by positivity)
        _ = ((1 / 2 : ℝ) * (2 * Real.pi / u)) * (Real.exp (-1) * (u / (2 * Real.pi)) ^ (1 - α)) := by ring
        _ ≤ (2 * Real.pi / ‖1 - s‖) *
              (‖Complex.Gammaℝ (((5 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / ‖Complex.Gammaℝ s‖) :=
            mul_le_mul hpre_lo hrat_lo (by positivity) (by positivity)
    · calc (2 * Real.pi / ‖1 - s‖) *
            (‖Complex.Gammaℝ (((5 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / ‖Complex.Gammaℝ s‖)
          ≤ (2 * Real.pi / u) * (Real.exp 1 * (u / (2 * Real.pi)) ^ (1 - α)) :=
            mul_le_mul hpre_hi hrat_hi hrat_pos.le (by positivity)
        _ = Real.exp 1 * ((2 * Real.pi / u) * (u / (2 * Real.pi)) ^ (1 - α)) := by ring
        _ ≤ Real.exp 4 * ((2 * Real.pi / u) * (u / (2 * Real.pi)) ^ (1 - α)) :=
            mul_le_mul_of_nonneg_right he4_hi (by positivity)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `Nbar 0 = 1`, exact phase identity at `t = 0`, and Stirling `χ` bounds at
`α = 1/4`, `u = 12`. -/
example :
    Nbar 0 = 1 ∧
    Complex.exp (4 * (Real.pi : ℂ) * Complex.I * (Nbar 0 : ℂ)) * chiFE (sline 0) ^ 2 = 1 ∧
    ‖chiFE (((1 / 2 + 1 / 4 : ℝ) : ℂ) + (12 : ℂ) * Complex.I)‖ ≤
      Real.exp 4 * (12 / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) :=
  ⟨by simp [Nbar, rsTheta_zero],
   exp_four_pi_I_Nbar_mul_chiFE_sq 0,
   (norm_chiFE_bounds (by norm_num) (by norm_num) le_rfl).2⟩

end BallotBessel.ShellBase
