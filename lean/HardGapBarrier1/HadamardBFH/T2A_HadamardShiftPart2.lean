/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HadamardBFH.T2A_HadamardShiftPart1
import FormalMath.Zeta23.GammaFacts.StirlingVert

/-!
# Track 2A — Stirling Subtraction & Hadamard–Stirling Ratio (`T2A_HadamardShiftPart2`)

Pure-Mathlib archimedean factor bounds for `T2A_HadamardShift` and `T2A_BFHLemma21`:
1. `log_norm_Gammaℝ_ratio_bound`: exact Stirling bound for `log (‖Γℝ(σ₂+it)‖ / ‖Γℝ(σ₁+it)‖)`
   on `1/2 ≤ σ₁ < σ₂ ≤ 2, t ≥ 1` via `Zeta23.StirlingVert.re_digamma_stirling'`.
2. `log_norm_poly_ratio_bounds`: polynomial factor `s(s-1)/2` ratio bounds on `[1/2, 2]`.
3. `hadamard_zeta_ratio_stirling`: combined Hadamard–Stirling identity for `riemannZeta`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Filter Topology

namespace HardGapBarrier1.HadamardBFH

noncomputable section

/-- Exact Stirling bound for `log (‖Γℝ(σ₂ + it)‖ / ‖Γℝ(σ₁ + it)‖)` on `1/2 ≤ σ₁ < σ₂ ≤ 2, t ≥ 1`. -/
theorem log_norm_Gammaℝ_ratio_bound {σ₁ σ₂ t : ℝ} (h1 : 1 / 2 ≤ σ₁) (h12 : σ₁ < σ₂)
    (h2 : σ₂ ≤ 2) (ht : 1 ≤ t) :
    |Real.log (‖Complex.Gammaℝ ((σ₂ : ℂ) + (t : ℂ) * Complex.I)‖ /
               ‖Complex.Gammaℝ ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖) -
      ((σ₂ - σ₁) / 2) * Real.log (t / (2 * Real.pi))| ≤ 10 * (σ₂ - σ₁) / t ^ 2 := by
  have hre_pos : ∀ σ ∈ Set.Icc σ₁ σ₂, 0 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
    intro σ hσ; simp; linarith [hσ.1]
  have hne : ∀ σ ∈ Set.Icc σ₁ σ₂, Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    fun σ hσ => Complex.Gammaℝ_ne_zero_of_re_pos (hre_pos σ hσ)
  have hpoint : ∀ σ ∈ Set.Icc σ₁ σ₂,
      |(logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
        (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi))| ≤ 10 / t ^ 2 := by
    intro σ hσ
    rw [Zeta23.RvM.logDeriv_Gammaℝ (hre_pos σ hσ)]
    have ha0 : 0 < σ / 2 := by linarith [hσ.1]
    have ha1 : σ / 2 ≤ 1 := by linarith [hσ.2]
    have ht2 : 1 / 2 ≤ |t / 2| := by rw [abs_of_pos (by linarith)]; linarith
    have hst := Zeta23.StirlingVert.re_digamma_stirling' ha0 ha1 ht2
    have harg : (((σ : ℂ) + (t : ℂ) * Complex.I) / 2) =
        (((σ / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) := by push_cast; ring
    have hre_eq : (-(Real.log Real.pi : ℂ) / 2 +
        (1 / 2 : ℂ) * Complex.digamma (((σ : ℂ) + (t : ℂ) * Complex.I) / 2)).re =
        -(Real.log Real.pi) / 2 + (1 / 2 : ℝ) *
          (Complex.digamma (((σ / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ))).re := by
      rw [harg]
      simp [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re]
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
            Real.log (abs (t / 2)))
        ≤ (1 / 2 : ℝ) * (5 / (t / 2) ^ 2) := by gcongr
      _ = 10 / t ^ 2 := by field_simp; ring
  have hcont : ContinuousOn (fun σ : ℝ => (logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I)).re)
      (Set.uIcc σ₁ σ₂) := by
    rw [Set.uIcc_of_le h12.le]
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
        rw [Set.uIcc_of_le h12.le] at hσ
        exact hasDerivAt_log_norm_hor (Zeta23.WeilEF.differentiableAt_Gammaℝ (hre_pos σ hσ))
          (hne σ hσ))
      hcont.intervalIntegrable
    rw [h0, Real.log_div (norm_ne_zero_iff.mpr (hne σ₂ ⟨h12.le, le_rfl⟩))
        (norm_ne_zero_iff.mpr (hne σ₁ ⟨le_rfl, h12.le⟩))]
  have hconst : ((σ₂ - σ₁) / 2) * Real.log (t / (2 * Real.pi)) =
      ∫ _σ in σ₁..σ₂, (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← hftc, hconst, ← intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 10 / t ^ 2)
    (a := σ₁) (b := σ₂)
    (f := fun σ : ℝ => (logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
      (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)))
    (fun σ hσ => by
      rw [Set.uIoc_of_le h12.le] at hσ
      simpa only [Real.norm_eq_abs] using hpoint σ ⟨hσ.1.le, hσ.2⟩)
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h12)] at hnorm
  calc |∫ σ in σ₁..σ₂, ((logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
          (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)))|
      ≤ 10 / t ^ 2 * (σ₂ - σ₁) := hnorm
    _ = 10 * (σ₂ - σ₁) / t ^ 2 := by ring

/-- Bounds on the polynomial factor `s(s - 1)/2` for `1/2 ≤ σ₁ < σ₂ ≤ 2, t ≥ 1`. -/
theorem log_norm_poly_ratio_bounds {σ₁ σ₂ t : ℝ} (h1 : 1 / 2 ≤ σ₁) (h12 : σ₁ < σ₂)
    (h2 : σ₂ ≤ 2) (ht : 1 ≤ t) :
    -(σ₂ - σ₁) / t ^ 2 ≤
      Real.log (‖(((σ₂ : ℂ) + (t : ℂ) * Complex.I) * (((σ₂ : ℂ) + (t : ℂ) * Complex.I) - 1) / 2)‖ /
                ‖(((σ₁ : ℂ) + (t : ℂ) * Complex.I) * (((σ₁ : ℂ) + (t : ℂ) * Complex.I) - 1) / 2)‖) ∧
    Real.log (‖(((σ₂ : ℂ) + (t : ℂ) * Complex.I) * (((σ₂ : ℂ) + (t : ℂ) * Complex.I) - 1) / 2)‖ /
              ‖(((σ₁ : ℂ) + (t : ℂ) * Complex.I) * (((σ₁ : ℂ) + (t : ℂ) * Complex.I) - 1) / 2)‖) ≤
      3 * (σ₂ - σ₁) / t ^ 2 := by
  let P : ℂ → ℂ := fun s => s * (s - 1) / 2
  have hP_ne : ∀ σ ∈ Set.Icc σ₁ σ₂, P ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro σ _
    have hne0 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hne1 : (σ : ℂ) + (t : ℂ) * Complex.I - 1 ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    exact div_ne_zero (mul_ne_zero hne0 hne1) two_ne_zero
  have hP_ld : ∀ σ ∈ Set.Icc σ₁ σ₂,
      (logDeriv P ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
        σ / (σ ^ 2 + t ^ 2) + (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) := by
    intro σ _
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
    have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
    have hd : HasDerivAt P ((2 * s - 1) / 2) s := by
      have h' : HasDerivAt P ((1 * (s - 1) + s * 1) / 2) s :=
        ((hasDerivAt_id s).fun_mul ((hasDerivAt_id s).sub_const 1)).div_const (2 : ℂ)
      exact h'.congr_deriv (by ring)
    have hld : logDeriv P s = 1 / s + 1 / (s - 1) := by
      rw [logDeriv_apply, hd.deriv]
      dsimp only [P]
      have hdiv_ne : s * (s - 1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs0 hs1) two_ne_zero
      field_simp [hs0, hs1, hdiv_ne]
      ring
    rw [hld, Complex.add_re, one_div, one_div, Complex.inv_re, Complex.inv_re,
        Complex.normSq_apply, Complex.normSq_apply]
    simp [s]; ring
  have hcont : ContinuousOn (fun σ : ℝ => (logDeriv P ((σ : ℂ) + (t : ℂ) * Complex.I)).re)
      (Set.uIcc σ₁ σ₂) := by
    rw [Set.uIcc_of_le h12.le]
    have hc1 : Continuous (fun σ : ℝ => σ ^ 2 + t ^ 2) := (continuous_id.pow 2).add continuous_const
    have hc2 : Continuous (fun σ : ℝ => σ - 1) := continuous_id.sub continuous_const
    have hc3 : Continuous (fun σ : ℝ => (σ - 1) ^ 2 + t ^ 2) := (hc2.pow 2).add continuous_const
    refine ContinuousOn.congr ?_ hP_ld
    refine (continuous_id.continuousOn.div hc1.continuousOn fun σ _ => by
        show σ ^ 2 + t ^ 2 ≠ 0
        have : 0 < t ^ 2 := by positivity
        exact ne_of_gt (by linarith [sq_nonneg σ])).add
      (hc2.continuousOn.div hc3.continuousOn fun σ _ => by
        show (σ - 1) ^ 2 + t ^ 2 ≠ 0
        have : 0 < t ^ 2 := by positivity
        exact ne_of_gt (by linarith [sq_nonneg (σ - 1)]))
  have hftc : ∫ σ in σ₁..σ₂, (logDeriv P ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      Real.log (‖P ((σ₂ : ℂ) + (t : ℂ) * Complex.I)‖ / ‖P ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun σ : ℝ => Real.log ‖P ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      (fun σ hσ => by
        rw [Set.uIcc_of_le h12.le] at hσ
        exact hasDerivAt_log_norm_hor (by fun_prop) (hP_ne σ hσ))
      hcont.intervalIntegrable
    rw [h0, Real.log_div (norm_ne_zero_iff.mpr (hP_ne σ₂ ⟨h12.le, le_rfl⟩))
        (norm_ne_zero_iff.mpr (hP_ne σ₁ ⟨le_rfl, h12.le⟩))]
  change _ ≤ Real.log (‖P _‖ / ‖P _‖) ∧ Real.log (‖P _‖ / ‖P _‖) ≤ _
  rw [← hftc]
  constructor
  · have hlo : ∀ σ ∈ Set.Icc σ₁ σ₂, -(1 / t ^ 2) ≤ (logDeriv P ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
      intro σ hσ; rw [hP_ld σ hσ]
      have ht2 : 0 < t ^ 2 := by positivity
      have h1' : 0 ≤ σ / (σ ^ 2 + t ^ 2) := div_nonneg (by linarith [hσ.1]) (by positivity)
      have h2' : -(1 / t ^ 2) ≤ (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) := by
        rw [← neg_div, div_le_div_iff₀ ht2 (by linarith [sq_nonneg (σ - 1)])]
        nlinarith [hσ.1, hσ.2, sq_nonneg (σ - 1)]
      linarith
    have hint := intervalIntegral.integral_mono_on h12.le (intervalIntegrable_const (μ := volume))
      hcont.intervalIntegrable hlo
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hint
    linarith [show (σ₂ - σ₁) * -(1 / t ^ 2) = -(σ₂ - σ₁) / t ^ 2 by ring]
  · have hhi : ∀ σ ∈ Set.Icc σ₁ σ₂, (logDeriv P ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤ 3 / t ^ 2 := by
      intro σ hσ; rw [hP_ld σ hσ]
      have ht2 : 0 < t ^ 2 := by positivity
      have h1' : σ / (σ ^ 2 + t ^ 2) ≤ 2 / t ^ 2 := by
        rw [div_le_div_iff₀ (by linarith [sq_nonneg σ]) ht2]
        nlinarith [hσ.1, hσ.2, sq_nonneg σ]
      have h2' : (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) ≤ 1 / t ^ 2 := by
        rw [div_le_div_iff₀ (by linarith [sq_nonneg (σ - 1)]) ht2]
        nlinarith [hσ.1, hσ.2, sq_nonneg (σ - 1)]
      have hadd : 2 / t ^ 2 + 1 / t ^ 2 = 3 / t ^ 2 := by ring
      linarith
    have hint := intervalIntegral.integral_mono_on h12.le hcont.intervalIntegrable
      (intervalIntegrable_const (μ := volume)) hhi
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hint
    linarith [show (σ₂ - σ₁) * (3 / t ^ 2) = 3 * (σ₂ - σ₁) / t ^ 2 by ring]

/-- **Combined Hadamard–Stirling identity for `riemannZeta`** on `0 ≤ α, 0 < δ, α + δ ≤ 3/2, t ≥ 1`:
`|log (‖ζ(1/2+α+δ+it)‖ / ‖ζ(1/2+α+it)‖) - (∑'_ρ m_ρ (1/2) log(((α+δ)^2+(t-γ)^2)/(α^2+(t-γ)^2)) - (δ/2) log(t/(2π)))| ≤ 13 δ / t²`. -/
theorem hadamard_zeta_ratio_stirling (hRH : RiemannHypothesis) {t α δ : ℝ}
    (ht : 1 ≤ t) (hα : 0 ≤ α) (hδ : 0 < δ) (hsum : α + δ ≤ 3 / 2)
    (hne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
          (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)))) ∧
    |Real.log (‖riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
               ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) -
      ((∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
            ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
              (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)))) -
        (δ / 2) * Real.log (t / (2 * Real.pi)))| ≤ 13 * δ / t ^ 2 := by
  set s₁ : ℂ := ((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set s₂ : ℂ := ((1 / 2 + α + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs₁0 : s₁ ≠ 0 := fun h => by have := congrArg Complex.im h; simp [s₁] at this; linarith
  have hs₁1 : s₁ ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s₁] at this; linarith
  have hs₂0 : s₂ ≠ 0 := fun h => by have := congrArg Complex.im h; simp [s₂] at this; linarith
  have hs₂1 : s₂ ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s₂] at this; linarith
  have hΓ₁ : Complex.Gammaℝ s₁ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s₁]; linarith)
  have hΓ₂ : Complex.Gammaℝ s₂ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s₂]; linarith)
  have hP₁ : s₁ * (s₁ - 1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs₁0 (sub_ne_zero.mpr hs₁1)) two_ne_zero
  have hP₂ : s₂ * (s₂ - 1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs₂0 (sub_ne_zero.mpr hs₂1)) two_ne_zero
  have hxi_fac : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → 0 < s.re →
      Zeta23.XiPrime.xi s = (s * (s - 1) / 2) * Complex.Gammaℝ s * riemannZeta s := by
    intro s h0 h1 hre
    rw [Zeta23.XiPrime.xi_eq_weilXi, Zeta23.WeilEF.xi_eq s h0 h1,
        (Zeta23.WeilEF.completedZeta_eventuallyEq_mul hre).eq_of_nhds]
    ring
  have hxi₁_eq : Zeta23.XiPrime.xi s₁ = (s₁ * (s₁ - 1) / 2) * Complex.Gammaℝ s₁ * riemannZeta s₁ :=
    hxi_fac s₁ hs₁0 hs₁1 (by simp [s₁]; linarith)
  have hxi₂_eq : Zeta23.XiPrime.xi s₂ = (s₂ * (s₂ - 1) / 2) * Complex.Gammaℝ s₂ * riemannZeta s₂ :=
    hxi_fac s₂ hs₂0 hs₂1 (by simp [s₂]; linarith)
  have hxi₁_ne : Zeta23.XiPrime.xi s₁ ≠ 0 := by
    rw [hxi₁_eq]; exact mul_ne_zero (mul_ne_zero hP₁ hΓ₁) hne
  have hxi₂_ne : Zeta23.XiPrime.xi s₂ ≠ 0 := xi_ne_zero_of_re_gt_half hRH (by simp [s₂]; linarith)
  have hζ₂_ne : riemannZeta s₂ ≠ 0 := fun h0 => hxi₂_ne (by rw [hxi₂_eq, h0, mul_zero])
  obtain ⟨hsumm, hhad⟩ := hadamard_xi_ratio_eq_tsum hRH hα hδ hxi₁_ne
  refine ⟨hsumm, ?_⟩
  have hlog_split : Real.log (‖Zeta23.XiPrime.xi s₂‖ / ‖Zeta23.XiPrime.xi s₁‖) =
      Real.log (‖s₂ * (s₂ - 1) / 2‖ / ‖s₁ * (s₁ - 1) / 2‖) +
      Real.log (‖Complex.Gammaℝ s₂‖ / ‖Complex.Gammaℝ s₁‖) +
      Real.log (‖riemannZeta s₂‖ / ‖riemannZeta s₁‖) := by
    rw [hxi₁_eq, hxi₂_eq, norm_mul, norm_mul, norm_mul, norm_mul]
    have hp1 : 0 < ‖s₁ * (s₁ - 1) / 2‖ := norm_pos_iff.mpr hP₁
    have hp2 : 0 < ‖s₂ * (s₂ - 1) / 2‖ := norm_pos_iff.mpr hP₂
    have hg1 : 0 < ‖Complex.Gammaℝ s₁‖ := norm_pos_iff.mpr hΓ₁
    have hg2 : 0 < ‖Complex.Gammaℝ s₂‖ := norm_pos_iff.mpr hΓ₂
    have hz1 : 0 < ‖riemannZeta s₁‖ := norm_pos_iff.mpr hne
    have hz2 : 0 < ‖riemannZeta s₂‖ := norm_pos_iff.mpr hζ₂_ne
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hz2.ne', Real.log_mul hp2.ne' hg2.ne',
        Real.log_mul (by positivity) hz1.ne', Real.log_mul hp1.ne' hg1.ne',
        Real.log_div hp2.ne' hp1.ne', Real.log_div hg2.ne' hg1.ne', Real.log_div hz2.ne' hz1.ne']
    ring
  have hΓ := log_norm_Gammaℝ_ratio_bound (σ₁ := 1 / 2 + α) (σ₂ := 1 / 2 + α + δ)
    (by linarith) (by linarith) (by linarith) ht
  have hP := log_norm_poly_ratio_bounds (σ₁ := 1 / 2 + α) (σ₂ := 1 / 2 + α + δ)
    (by linarith) (by linarith) (by linarith) ht
  have hsub : (1 / 2 + α + δ) - (1 / 2 + α) = δ := by ring
  rw [hsub] at hΓ hP
  have hΓ' := abs_le.mp hΓ
  have h10 : 10 * δ / t ^ 2 = 10 * (δ / t ^ 2) := by ring
  have h3 : 3 * δ / t ^ 2 = 3 * (δ / t ^ 2) := by ring
  have h13 : 13 * δ / t ^ 2 = 13 * (δ / t ^ 2) := by ring
  have hneg : -δ / t ^ 2 = -(δ / t ^ 2) := neg_div _ _
  have hd_nn : 0 ≤ δ / t ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: Stirling Gamma ratio bound at `σ₁ = 1/2, σ₂ = 1, t = 10`. -/
example :
    |Real.log (‖Complex.Gammaℝ ((1 : ℂ) + (10 : ℂ) * Complex.I)‖ /
               ‖Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + (10 : ℂ) * Complex.I)‖) -
      ((1 - 1 / 2) / 2) * Real.log (10 / (2 * Real.pi))| ≤ 10 * (1 - 1 / 2) / 10 ^ 2 := by
  simpa using log_norm_Gammaℝ_ratio_bound (σ₁ := 1 / 2) (σ₂ := 1) (t := 10)
    le_rfl (by norm_num) (by norm_num) (by norm_num)

end HardGapBarrier1.HadamardBFH
