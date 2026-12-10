/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs
import FormalMath.Zeta23.XiPrime.ExplicitFormula.ZeroFree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Track 2A — Hadamard Ratio Identity for `ξ` & Simple-Zero Limit (`T2A_HadamardShiftPart1`)

Pure-Mathlib proofs of:
1. `hasDerivAt_log_norm_hor`: horizontal derivative of `σ ↦ log ‖f (σ + i t)‖` equals `(logDeriv f).re`.
2. `hadamard_xi_ratio_eq_tsum`: exact Hadamard ratio identity for `Zeta23.XiPrime.xi` under
   `RiemannHypothesis`, integrating `Zeta23.XiPrime.ZeroFree.re_logDeriv_xi_eq_tsum` over
   `[1/2 + α, 1/2 + α + δ]`.
3. `hadamard_xi_simple_zero_le`: simple-zero `α → 0⁺` upper bound for
   `log (‖ξ(ρ₀ + δ)‖ / (δ ‖ξ'(ρ₀)‖))`.
4. `deriv_xi_at_zero`: product-rule link `ξ'(ρ₀) = (ρ₀(ρ₀-1)/2 · Γℝ(ρ₀)) · ζ'(ρ₀)`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Filter Topology

namespace HardGapBarrier1.HadamardBFH

noncomputable section

/-! ## 1. Log-Norm Derivative & Exact Hadamard Ratio Identity for `ξ` -/

/-- Derivative of `σ ↦ log ‖f (σ + i t)‖` equals `(logDeriv f (σ + i t)).re` wherever `f` is
complex-differentiable and nonvanishing. -/
theorem hasDerivAt_log_norm_hor {f : ℂ → ℂ} {σ t : ℝ}
    (hf : DifferentiableAt ℂ f ((σ : ℂ) + (t : ℂ) * Complex.I))
    (hne : f ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.log ‖f ((x : ℂ) + (t : ℂ) * Complex.I)‖)
      (logDeriv f ((σ : ℂ) + (t : ℂ) * Complex.I)).re σ := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs_def
  have hg : HasDerivAt (fun x : ℝ => f ((x : ℂ) + (t : ℂ) * Complex.I)) (deriv f s) σ := by
    have h1 : HasDerivAt (fun z : ℂ => z + (t : ℂ) * Complex.I) 1 (σ : ℂ) :=
      (hasDerivAt_id (σ : ℂ)).add_const _
    have h2 : HasDerivAt (fun z : ℂ => f (z + (t : ℂ) * Complex.I)) (deriv f s) (σ : ℂ) := by
      simpa [Function.comp_def, hs_def, mul_one] using hf.hasDerivAt.comp (σ : ℂ) h1
    exact h2.comp_ofReal
  have hre : HasDerivAt (fun x : ℝ => (f ((x : ℂ) + (t : ℂ) * Complex.I)).re) (deriv f s).re σ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ hg
  have him : HasDerivAt (fun x : ℝ => (f ((x : ℂ) + (t : ℂ) * Complex.I)).im) (deriv f s).im σ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ hg
  have hns : HasDerivAt (fun x : ℝ => Complex.normSq (f ((x : ℂ) + (t : ℂ) * Complex.I)))
      (2 * (f s).re * (deriv f s).re + 2 * (f s).im * (deriv f s).im) σ := by
    have hsum := (hre.pow 2).add (him.pow 2)
    have hfun : (fun x : ℝ => Complex.normSq (f ((x : ℂ) + (t : ℂ) * Complex.I))) =
        (fun x : ℝ => (f ((x : ℂ) + (t : ℂ) * Complex.I)).re ^ 2 +
          (f ((x : ℂ) + (t : ℂ) * Complex.I)).im ^ 2) := by
      ext x; rw [Complex.normSq_apply]; ring
    rw [hfun]
    convert hsum using 1
    simp only [hs_def]; ring
  have hns_pos : 0 < Complex.normSq (f s) := Complex.normSq_pos.mpr hne
  have hlog : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (Complex.normSq (f ((x : ℂ) + (t : ℂ) * Complex.I))))
      ((1 / 2 : ℝ) * ((2 * (f s).re * (deriv f s).re + 2 * (f s).im * (deriv f s).im) /
        Complex.normSq (f s))) σ :=
    (hns.log hns_pos.ne').const_mul (1 / 2 : ℝ)
  have hfun_eq : (fun x : ℝ => Real.log ‖f ((x : ℂ) + (t : ℂ) * Complex.I)‖) =
      (fun x : ℝ => (1 / 2 : ℝ) * Real.log (Complex.normSq (f ((x : ℂ) + (t : ℂ) * Complex.I)))) := by
    ext x
    rw [← Complex.sq_norm, Real.log_pow]
    push_cast; ring
  have hval : (1 / 2 : ℝ) * ((2 * (f s).re * (deriv f s).re + 2 * (f s).im * (deriv f s).im) /
      Complex.normSq (f s)) = (logDeriv f s).re := by
    rw [logDeriv_apply, Complex.div_re]; ring
  rw [hfun_eq, ← hval]
  exact hlog

/-- Under `RiemannHypothesis`, `Zeta23.XiPrime.xi s ≠ 0` whenever `1 / 2 < s.re`. -/
theorem xi_ne_zero_of_re_gt_half (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    Zeta23.XiPrime.xi s ≠ 0 := by
  intro h0
  have hnt : Zeta23.IsNontrivialZero s := (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff s).mp h0
  have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH s hnt
  linarith

/-- Elementary FTC integral for one zero contribution:
`∫ σ in (1/2+α)..(1/2+α+δ), (σ - 1/2) / ((σ - 1/2)^2 + d^2) = (1/2) log(((α+δ)^2+d^2)/(α^2+d^2))`. -/
lemma integral_poisson_sigma {α δ d : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ) (hpos : 0 < α ^ 2 + d ^ 2) :
    ∫ σ in (1 / 2 + α)..(1 / 2 + α + δ), (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + d ^ 2) =
      (1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + d ^ 2) / (α ^ 2 + d ^ 2)) := by
  have hden_pos : ∀ σ ∈ Set.uIcc (1 / 2 + α) (1 / 2 + α + δ), 0 < (σ - 1 / 2) ^ 2 + d ^ 2 := by
    intro σ hσ
    rw [Set.uIcc_of_le (by linarith)] at hσ
    have h1 : α ^ 2 ≤ (σ - 1 / 2) ^ 2 := by nlinarith [hσ.1]
    linarith
  have hd : ∀ σ ∈ Set.uIcc (1 / 2 + α) (1 / 2 + α + δ),
      HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((x - 1 / 2) ^ 2 + d ^ 2))
        ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + d ^ 2)) σ := by
    intro σ hσ
    have h1 : HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 2 + d ^ 2) (2 * (σ - 1 / 2)) σ := by
      have ha : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 σ := (hasDerivAt_id σ).sub_const _
      simpa using (ha.pow 2).add_const (d ^ 2)
    have h2 := (h1.log (hden_pos σ hσ).ne').const_mul (1 / 2 : ℝ)
    convert h2 using 1; ring
  have hnum_cont : Continuous (fun σ : ℝ => σ - 1 / 2) := continuous_id.sub continuous_const
  have hden_cont : Continuous (fun σ : ℝ => (σ - 1 / 2) ^ 2 + d ^ 2) :=
    (hnum_cont.pow 2).add continuous_const
  have hcont : ContinuousOn (fun σ : ℝ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + d ^ 2))
      (Set.uIcc (1 / 2 + α) (1 / 2 + α + δ)) :=
    hnum_cont.continuousOn.div hden_cont.continuousOn fun σ hσ => (hden_pos σ hσ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have hpos2 : 0 < (α + δ) ^ 2 + d ^ 2 := by nlinarith
  rw [show (1 / 2 + α + δ - 1 / 2 : ℝ) = α + δ by ring,
      show (1 / 2 + α - 1 / 2 : ℝ) = α by ring,
      Real.log_div hpos2.ne' hpos.ne']
  ring

/-- **Exact Hadamard Ratio Identity for `ξ` under RH:**
For `α ≥ 0`, `δ > 0`, and `ξ(1/2 + α + i t) ≠ 0`,
`log (‖ξ(1/2 + α + δ + i t)‖ / ‖ξ(1/2 + α + i t)‖) = (1/2) ∑'_ρ m_ρ log(((α+δ)^2 + (t-γ)^2) / (α^2 + (t-γ)^2))`. -/
theorem hadamard_xi_ratio_eq_tsum (hRH : RiemannHypothesis) {t α δ : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ)
    (hne : Zeta23.XiPrime.xi (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
          (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)))) ∧
    Real.log (‖Zeta23.XiPrime.xi (((1 / 2 + α + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
              ‖Zeta23.XiPrime.xi (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) =
      ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
            (α ^ 2 + (t - (ρ : ℂ).im) ^ 2))) := by
  set a : ℝ := 1 / 2 + α with ha_def
  set b : ℝ := 1 / 2 + α + δ with hb_def
  have hab : a ≤ b := by linarith
  have hxi_ne : ∀ σ ∈ Set.Icc a b, Zeta23.XiPrime.xi ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with rfl | hgt
    · exact hne
    · exact xi_ne_zero_of_re_gt_half hRH (by simp; linarith)
  have hcont_ld : ContinuousOn (fun σ : ℝ => (logDeriv Zeta23.XiPrime.xi ((σ : ℂ) + (t : ℂ) * Complex.I)).re)
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro σ hσ
    have hxi_an : AnalyticAt ℂ Zeta23.XiPrime.xi ((σ : ℂ) + (t : ℂ) * Complex.I) :=
      Zeta23.XiPrime.xi_differentiable.analyticAt _
    have hld_cont : ContinuousAt (logDeriv Zeta23.XiPrime.xi) ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      have : logDeriv Zeta23.XiPrime.xi = fun s => deriv Zeta23.XiPrime.xi s / Zeta23.XiPrime.xi s := by
        ext s; exact logDeriv_apply _ s
      rw [this]
      exact hxi_an.deriv.continuousAt.div hxi_an.continuousAt (hxi_ne σ hσ)
    have hline : Continuous (fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    exact (Complex.continuous_re.continuousAt.comp
      (hld_cont.comp (f := fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) hline.continuousAt)).continuousWithinAt
  have hftc : ∫ σ in a..b, (logDeriv Zeta23.XiPrime.xi ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      Real.log (‖Zeta23.XiPrime.xi ((b : ℂ) + (t : ℂ) * Complex.I)‖ /
                ‖Zeta23.XiPrime.xi ((a : ℂ) + (t : ℂ) * Complex.I)‖) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun σ : ℝ => Real.log ‖Zeta23.XiPrime.xi ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      (fun σ hσ => by
        rw [Set.uIcc_of_le hab] at hσ
        exact hasDerivAt_log_norm_hor (Zeta23.XiPrime.xi_differentiable _) (hxi_ne σ hσ))
      hcont_ld.intervalIntegrable
    rw [h1, Real.log_div (norm_ne_zero_iff.mpr (hxi_ne b ⟨hab, le_rfl⟩))
        (norm_ne_zero_iff.mpr (hxi_ne a ⟨le_rfl, hab⟩))]
  obtain ⟨c, hc, hdist⟩ := Zeta23.XiPrime.ZeroFree.exists_normSq_sub_ge hne
  have hrho_re : ∀ ρ : Zeta23.zetaZeroConfig.carrier, (ρ : ℂ).re = 1 / 2 :=
    fun ρ => riemannHypothesis_imp_nontrivialZero_re_half hRH ρ ρ.2
  have hden_ge : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      c * (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ))) ≤ α ^ 2 + (t - (ρ : ℂ).im) ^ 2 := by
    intro ρ
    have h := hdist (ρ : ℂ) ρ.2
    have hns : Complex.normSq (((a : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) =
        α ^ 2 + (t - (ρ : ℂ).im) ^ 2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      simp [ha_def, hrho_re ρ]; ring
    rwa [← hns]
  have hden_pos : ∀ ρ : Zeta23.zetaZeroConfig.carrier, 0 < α ^ 2 + (t - (ρ : ℂ).im) ^ 2 := by
    intro ρ
    have hN : 0 < 1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)) := by
      linarith [Complex.normSq_nonneg (Zeta23.gammaOf (ρ : ℂ))]
    exact lt_of_lt_of_le (mul_pos hc hN) (hden_ge ρ)
  have hterm_le : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
          (α ^ 2 + (t - (ρ : ℂ).im) ^ 2))) ≤
      (δ * (2 * α + δ) / (2 * c)) *
        ((Zeta23.zeroMult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)))) := by
    intro ρ
    have hp := hden_pos ρ
    have hN : 0 < 1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)) := by
      linarith [Complex.normSq_nonneg (Zeta23.gammaOf (ρ : ℂ))]
    have hratio : ((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2) =
        1 + δ * (2 * α + δ) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
      field_simp [hp.ne']; ring
    have hlog_le : Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)) ≤
        δ * (2 * α + δ) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
      rw [hratio]
      have h1 := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < 1 + δ * (2 * α + δ) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2))
      linarith
    have hinv_le : 1 / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2) ≤
        1 / (c * (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)))) :=
      one_div_le_one_div_of_le (mul_pos hc hN) (hden_ge ρ)
    have h1 : (1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
          (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)) ≤
        δ * (2 * α + δ) / (2 * c * (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)))) := by
      calc (1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
              (α ^ 2 + (t - (ρ : ℂ).im) ^ 2))
          ≤ (1 / 2 : ℝ) * (δ * (2 * α + δ) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)) := by linarith
        _ = (δ * (2 * α + δ) / 2) * (1 / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)) := by ring
        _ ≤ (δ * (2 * α + δ) / 2) * (1 / (c * (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ))))) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = δ * (2 * α + δ) / (2 * c * (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)))) := by
              field_simp [hc.ne', hN.ne']
    calc (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
            (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)))
        ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
            (δ * (2 * α + δ) / (2 * c * (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ))))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (δ * (2 * α + δ) / (2 * c)) *
            ((Zeta23.zeroMult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)))) := by
          field_simp [hc.ne', hN.ne']
  have hterm_nn : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      0 ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
          (α ^ 2 + (t - (ρ : ℂ).im) ^ 2))) := by
    intro ρ
    have hp := hden_pos ρ
    have hge1 : 1 ≤ ((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) / (α ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
      rw [one_le_div hp]; nlinarith
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg hge1))
  have hsumm_out : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
          (α ^ 2 + (t - (ρ : ℂ).im) ^ 2)))) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le
      ((Zeta23.WeilEF.zero_sum_inv_sq Zeta23.zetaSeam).mul_left _)
  refine ⟨hsumm_out, ?_⟩
  let F : Zeta23.zetaZeroConfig.carrier → ℝ → ℝ := fun ρ σ =>
    (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - (ρ : ℂ).im) ^ 2))
  have hF_nn : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ∀ σ ∈ Set.Ioc a b, 0 ≤ F ρ σ := by
    intro ρ σ hσ; dsimp only [F]
    have h1 : 0 ≤ σ - 1 / 2 := by linarith [hσ.1]
    have h2 : 0 ≤ (σ - 1 / 2) ^ 2 + (t - (ρ : ℂ).im) ^ 2 := by positivity
    positivity
  have hF_int_eq : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ∫ σ in Set.Ioc a b, F ρ σ =
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
            (α ^ 2 + (t - (ρ : ℂ).im) ^ 2))) := by
    intro ρ
    rw [← intervalIntegral.integral_of_le hab]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_poisson_sigma hα hδ (hden_pos ρ)]
  have hF_int_norm : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ∫ σ in Set.Ioc a b, ‖F ρ σ‖ =
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - (ρ : ℂ).im) ^ 2) /
            (α ^ 2 + (t - (ρ : ℂ).im) ^ 2))) := by
    intro ρ
    rw [← hF_int_eq ρ]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn ρ σ hσ)]
  have hF_integrable : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      Integrable (F ρ) (volume.restrict (Set.Ioc a b)) := by
    intro ρ
    have hnum_c : Continuous (fun σ : ℝ => σ - 1 / 2) := continuous_id.sub continuous_const
    have hden_c : Continuous (fun σ : ℝ => (σ - 1 / 2) ^ 2 + (t - (ρ : ℂ).im) ^ 2) :=
      (hnum_c.pow 2).add continuous_const
    have hcont : ContinuousOn (F ρ) (Set.Icc a b) := by
      refine ContinuousOn.mul continuousOn_const (hnum_c.continuousOn.div hden_c.continuousOn ?_)
      intro σ hσ
      have h1 : α ^ 2 ≤ (σ - 1 / 2) ^ 2 := by rw [ha_def] at hσ; nlinarith [hσ.1]
      show (σ - 1 / 2) ^ 2 + (t - (ρ : ℂ).im) ^ 2 ≠ 0
      exact ne_of_gt (by linarith [hden_pos ρ])
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have htsum_eq : ∀ σ ∈ Set.Ioc a b,
      (logDeriv Zeta23.XiPrime.xi ((σ : ℂ) + (t : ℂ) * Complex.I)).re = ∑' ρ, F ρ σ := by
    intro σ hσ
    rw [Zeta23.XiPrime.ZeroFree.re_logDeriv_xi_eq_tsum (hxi_ne σ (Set.Ioc_subset_Icc_self hσ))]
    refine tsum_congr fun ρ => ?_
    dsimp only [F]
    have hns : Complex.normSq (((σ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) =
        (σ - 1 / 2) ^ 2 + (t - (ρ : ℂ).im) ^ 2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      simp [hrho_re ρ]; ring
    simp [hrho_re ρ, hns]
  have : Countable Zeta23.zetaZeroConfig.carrier := by
    have hcov : (Zeta23.zetaZeroConfig.carrier : Set ℂ) ⊆
        ⋃ n : ℤ, Zeta23.zetaZeroConfig.window (n : ℝ) ((n : ℝ) + 1) := by
      intro ρ hρ
      refine Set.mem_iUnion.mpr ⟨⌈ρ.im⌉ - 1, hρ, ?_, ?_⟩
      · push_cast; linarith [Int.ceil_lt_add_one ρ.im]
      · push_cast; linarith [Int.le_ceil ρ.im]
    have hfin : (⋃ n : ℤ, Zeta23.zetaZeroConfig.window (n : ℝ) ((n : ℝ) + 1)).Countable :=
      Set.countable_iUnion fun n => (Zeta23.zetaZeroConfig.window_finite _ _).countable
    exact (hfin.mono hcov).to_subtype
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc a b)) hF_integrable (by simpa only [hF_int_norm] using hsumm_out)
  rw [← hftc, intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc htsum_eq,
      ← hswap]
  exact tsum_congr hF_int_eq

/-! ## 2. Simple-Zero `α → 0⁺` Limit of the Hadamard Ratio Identity -/

/-- Uniform distance lower bound away from a critical-line zero `ρ₀ = 1/2 + i γ₀`. -/
lemma exists_sq_sub_im_ge_of_ne (hRH : RiemannHypothesis) (γ₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ →
      ρ ≠ (1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I →
      c * (1 + Complex.normSq (Zeta23.gammaOf ρ)) ≤ (γ₀ - ρ.im) ^ 2 := by
  classical
  set ρ₀ : ℂ := (1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I with hρ₀_def
  have hfin := Zeta23.zetaSeam.finite_window (γ₀ - 1) (γ₀ + 1)
  set F : Finset ℂ := hfin.toFinset.erase ρ₀ with hF_def
  have hmemF : ∀ ρ : ℂ, ρ ∈ F ↔
      Zeta23.IsNontrivialZero ρ ∧ γ₀ - 1 < ρ.im ∧ ρ.im ≤ γ₀ + 1 ∧ ρ ≠ ρ₀ := by
    intro ρ
    simp only [hF_def, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ ρ ∈ F, d ≤ (γ₀ - ρ.im) ^ 2 := by
    by_cases hne : F.Nonempty
    · refine ⟨F.inf' hne (fun ρ => (γ₀ - ρ.im) ^ 2), ?_, fun ρ hρ => Finset.inf'_le _ hρ⟩
      obtain ⟨ρ₁, hρ₁, heq⟩ := Finset.exists_mem_eq_inf' hne (fun ρ => (γ₀ - ρ.im) ^ 2)
      rw [heq]
      have h1 := (hmemF ρ₁).mp hρ₁
      apply sq_pos_of_ne_zero
      intro him_eq
      have hre1 := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ₁ h1.1
      apply h1.2.2.2
      apply Complex.ext
      · simp [hρ₀_def, hre1]
      · simp [hρ₀_def]; linarith
    · exact ⟨1, one_pos, fun ρ hρ => (hne ⟨ρ, hρ⟩).elim⟩
  refine ⟨min (d / (5 / 4 + (|γ₀| + 1) ^ 2)) (1 / (13 / 4 + 2 * γ₀ ^ 2)),
    lt_min (by positivity) (by positivity), fun ρ hρ hne => ?_⟩
  have hN : Complex.normSq (Zeta23.gammaOf ρ) = ρ.im ^ 2 + (1 / 2 - ρ.re) ^ 2 := by
    rw [Complex.normSq_apply, Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im]; ring
  have hNle : Complex.normSq (Zeta23.gammaOf ρ) ≤ ρ.im ^ 2 + 1 / 4 := by
    rw [hN]; nlinarith [hρ.2.1, hρ.2.2]
  by_cases hwin : γ₀ - 1 < ρ.im ∧ ρ.im ≤ γ₀ + 1
  · have hρF : ρ ∈ F := (hmemF ρ).mpr ⟨hρ, hwin.1, hwin.2, hne⟩
    have h1 : 1 + Complex.normSq (Zeta23.gammaOf ρ) ≤ 5 / 4 + (|γ₀| + 1) ^ 2 := by
      have habs : |ρ.im| ≤ |γ₀| + 1 :=
        abs_le.mpr ⟨by linarith [hwin.1, neg_abs_le γ₀], by linarith [hwin.2, le_abs_self γ₀]⟩
      have : ρ.im ^ 2 ≤ (|γ₀| + 1) ^ 2 := by
        calc ρ.im ^ 2 = |ρ.im| ^ 2 := (sq_abs _).symm
          _ ≤ (|γ₀| + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
    calc min (d / (5 / 4 + (|γ₀| + 1) ^ 2)) (1 / (13 / 4 + 2 * γ₀ ^ 2)) *
          (1 + Complex.normSq (Zeta23.gammaOf ρ))
        ≤ (d / (5 / 4 + (|γ₀| + 1) ^ 2)) * (5 / 4 + (|γ₀| + 1) ^ 2) :=
          mul_le_mul (min_le_left _ _) h1 (by linarith [Complex.normSq_nonneg (Zeta23.gammaOf ρ)])
            (by positivity)
      _ = d := by field_simp
      _ ≤ (γ₀ - ρ.im) ^ 2 := hd ρ hρF
  · have hfar : 1 ≤ (γ₀ - ρ.im) ^ 2 := by
      rcases not_and_or.mp hwin with h | h <;> (push Not at h; nlinarith)
    have h1 : 1 + Complex.normSq (Zeta23.gammaOf ρ) ≤ (13 / 4 + 2 * γ₀ ^ 2) * (γ₀ - ρ.im) ^ 2 := by
      have : ρ.im ^ 2 ≤ 2 * (ρ.im - γ₀) ^ 2 + 2 * γ₀ ^ 2 := by nlinarith [sq_nonneg (ρ.im - 2 * γ₀)]
      nlinarith
    calc min (d / (5 / 4 + (|γ₀| + 1) ^ 2)) (1 / (13 / 4 + 2 * γ₀ ^ 2)) *
          (1 + Complex.normSq (Zeta23.gammaOf ρ))
        ≤ (1 / (13 / 4 + 2 * γ₀ ^ 2)) * ((13 / 4 + 2 * γ₀ ^ 2) * (γ₀ - ρ.im) ^ 2) :=
          mul_le_mul (min_le_right _ _) h1 (by linarith [Complex.normSq_nonneg (Zeta23.gammaOf ρ)])
            (by positivity)
      _ = (γ₀ - ρ.im) ^ 2 := by field_simp

/-- Simple-zero `α → 0⁺` Hadamard upper bound at a simple zero `ρ₀ = 1/2 + i γ₀`. -/
theorem hadamard_xi_simple_zero_le (hRH : RiemannHypothesis) {γ₀ δ : ℝ} (hδ : 0 < δ)
    (hρ₀ : Zeta23.IsNontrivialZero ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I))
    (hmult : Zeta23.zeroMult ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I) = 1)
    (hderiv : deriv Zeta23.XiPrime.xi ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I) ≠ 0) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      if (ρ : ℂ) = (1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log (1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2))) ∧
    Real.log (‖Zeta23.XiPrime.xi (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ /
              (δ * ‖deriv Zeta23.XiPrime.xi ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I)‖)) ≤
      ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        if (ρ : ℂ) = (1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I then (0 : ℝ)
        else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          ((1 / 2 : ℝ) * Real.log (1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2)) := by
  classical
  set ρ₀ : ℂ := (1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I with hρ₀_def
  set ρ₀_sub : Zeta23.zetaZeroConfig.carrier := ⟨ρ₀, hρ₀⟩
  obtain ⟨c, hc, hdist⟩ := exists_sq_sub_im_ge_of_ne hRH γ₀
  let G : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ) = ρ₀ then 0
    else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      ((1 / 2 : ℝ) * Real.log (1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2))
  have hG_nn : ∀ ρ, 0 ≤ G ρ := by
    intro ρ; dsimp only [G]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num)
          (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg δ) (sq_nonneg (γ₀ - (ρ : ℂ).im))])))
  have hG_summ : Summable G := by
    refine Summable.of_nonneg_of_le hG_nn (fun ρ => ?_)
      ((Zeta23.WeilEF.zero_sum_inv_sq Zeta23.zetaSeam).mul_left (δ ^ 2 / (2 * c)))
    have hN : 0 < 1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)) := by
      linarith [Complex.normSq_nonneg (Zeta23.gammaOf (ρ : ℂ))]
    dsimp only [G]
    split_ifs with heq
    · positivity
    · have hsq : c * (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ))) ≤ (γ₀ - (ρ : ℂ).im) ^ 2 :=
        hdist (ρ : ℂ) ρ.2 heq
      have hsq_pos : 0 < (γ₀ - (ρ : ℂ).im) ^ 2 := lt_of_lt_of_le (mul_pos hc hN) hsq
      have hlog : Real.log (1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2) ≤ δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2 := by
        have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2)
        linarith
      have hinv : δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2 ≤
          δ ^ 2 / (c * (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)))) :=
        div_le_div_of_nonneg_left (sq_nonneg δ) (mul_pos hc hN) hsq
      calc (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2))
          ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
              ((1 / 2 : ℝ) * (δ ^ 2 / (c * (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)))))) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            linarith
        _ = (δ ^ 2 / (2 * c)) *
              ((Zeta23.zeroMult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)))) := by
            field_simp [hc.ne', hN.ne']
  refine ⟨hG_summ, ?_⟩
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < δ →
      Real.log (‖Zeta23.XiPrime.xi (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ /
                (δ * ‖(Zeta23.XiPrime.xi (((1 / 2 + ε : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I) -
                  Zeta23.XiPrime.xi ρ₀) / (ε : ℂ)‖)) ≤ ∑' ρ, G ρ := by
    intro ε hε0 hεδ
    have hxi_ρ₀ : Zeta23.XiPrime.xi ρ₀ = 0 := (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff ρ₀).mpr hρ₀
    have hne_ε : Zeta23.XiPrime.xi (((1 / 2 + ε : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I) ≠ 0 :=
      xi_ne_zero_of_re_gt_half hRH (by simp; linarith)
    have hne_δ : Zeta23.XiPrime.xi (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I) ≠ 0 :=
      xi_ne_zero_of_re_gt_half hRH (by simp; linarith)
    obtain ⟨hsumm_ε, heq_ε⟩ := hadamard_xi_ratio_eq_tsum hRH (t := γ₀) (α := ε) (δ := δ - ε)
      hε0.le (by linarith) hne_ε
    have hadd : (1 / 2 + ε + (δ - ε) : ℝ) = 1 / 2 + δ := by ring
    have hadd2 : ε + (δ - ε) = δ := by ring
    rw [hadd] at heq_ε
    simp only [hadd2] at hsumm_ε heq_ε
    have hpeel := hsumm_ε.tsum_eq_add_tsum_ite ρ₀_sub
    have hρ₀_term : (Zeta23.zeroMult (ρ₀_sub : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log ((δ ^ 2 + (γ₀ - (ρ₀_sub : ℂ).im) ^ 2) /
          (ε ^ 2 + (γ₀ - (ρ₀_sub : ℂ).im) ^ 2))) = Real.log (δ / ε) := by
      have him : (ρ₀_sub : ℂ).im = γ₀ := by simp [ρ₀_sub, hρ₀_def]
      have hm : (Zeta23.zeroMult (ρ₀_sub : ℂ) : ℝ) = 1 := by exact_mod_cast hmult
      rw [hm, one_mul, him, sub_self, zero_pow two_ne_zero, add_zero, add_zero, ← div_pow,
          Real.log_pow]
      push_cast; ring
    have hrest_le : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        if ρ = ρ₀_sub then (0 : ℝ)
        else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          ((1 / 2 : ℝ) * Real.log ((δ ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) /
            (ε ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2)))) ≤ ∑' ρ, G ρ := by
      have hsumm_rest : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
          if ρ = ρ₀_sub then (0 : ℝ)
          else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
            ((1 / 2 : ℝ) * Real.log ((δ ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) /
              (ε ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2)))) := by
        refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hsumm_ε
        · split_ifs
          · exact le_rfl
          · have hge1 : 1 ≤ (δ ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) / (ε ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) := by
              rw [one_le_div (by positivity)]; nlinarith
            exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg hge1))
        · split_ifs
          · have hge1 : 1 ≤ (δ ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) / (ε ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) := by
              rw [one_le_div (by positivity)]; nlinarith
            exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg hge1))
          · exact le_rfl
      refine hsumm_rest.tsum_le_tsum (fun ρ => ?_) hG_summ
      dsimp only [G]
      by_cases h : ρ = ρ₀_sub
      · subst h; simp [ρ₀_sub]
      · have hcoe : (ρ : ℂ) ≠ ρ₀ := fun hc' => h (Subtype.ext hc')
        simp only [h, hcoe, ite_false]
        have hsq_pos : 0 < (γ₀ - (ρ : ℂ).im) ^ 2 := by
          have hN : 0 < 1 + Complex.normSq (Zeta23.gammaOf (ρ : ℂ)) := by
            linarith [Complex.normSq_nonneg (Zeta23.gammaOf (ρ : ℂ))]
          exact lt_of_lt_of_le (mul_pos hc hN) (hdist (ρ : ℂ) ρ.2 hcoe)
        have hdiv : (δ ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) / (ε ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) ≤
            1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2 := by
          have h1 : 1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2 =
              (δ ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) / (γ₀ - (ρ : ℂ).im) ^ 2 := by
            rw [add_div, div_self hsq_pos.ne', add_comm]
          rw [h1]
          exact div_le_div_of_nonneg_left (by positivity) hsq_pos (by linarith [sq_nonneg ε])
        have hlog_le : Real.log ((δ ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) / (ε ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2)) ≤
            Real.log (1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2) :=
          Real.log_le_log (by positivity) hdiv
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith
    have hratio_eq : Real.log (‖Zeta23.XiPrime.xi (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ /
          (δ * ‖(Zeta23.XiPrime.xi (((1 / 2 + ε : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I) -
            Zeta23.XiPrime.xi ρ₀) / (ε : ℂ)‖)) =
        Real.log (‖Zeta23.XiPrime.xi (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ /
          ‖Zeta23.XiPrime.xi (((1 / 2 + ε : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖) - Real.log (δ / ε) := by
      rw [hxi_ρ₀, sub_zero, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      have hn1 : 0 < ‖Zeta23.XiPrime.xi (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ :=
        norm_pos_iff.mpr hne_δ
      have hn2 : 0 < ‖Zeta23.XiPrime.xi (((1 / 2 + ε : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ :=
        norm_pos_iff.mpr hne_ε
      rw [Real.log_div hn1.ne' (by positivity), Real.log_div hn1.ne' hn2.ne',
          Real.log_div hδ.ne' hε0.ne', Real.log_mul hδ.ne' (by positivity),
          Real.log_div hn2.ne' hε0.ne']
      ring
    rw [hratio_eq, heq_ε, hpeel, hρ₀_term]
    linarith
  have hslope : Tendsto (fun ε : ℝ =>
      ‖(Zeta23.XiPrime.xi (((1 / 2 + ε : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I) -
        Zeta23.XiPrime.xi ρ₀) / (ε : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv Zeta23.XiPrime.xi ρ₀‖) := by
    have hd : HasDerivAt (fun x : ℝ => Zeta23.XiPrime.xi (((1 / 2 + x : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I))
        (deriv Zeta23.XiPrime.xi ρ₀) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => ((1 / 2 : ℂ) + z) + (γ₀ : ℂ) * Complex.I) 1 (0 : ℂ) := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_add (1 / 2 : ℂ)).add_const ((γ₀ : ℂ) * Complex.I)
      have hval0 : ((1 / 2 : ℂ) + (0 : ℂ)) + (γ₀ : ℂ) * Complex.I = ρ₀ := by
        rw [add_zero, hρ₀_def]
      have h2 : HasDerivAt (fun z : ℂ => Zeta23.XiPrime.xi (((1 / 2 : ℂ) + z) + (γ₀ : ℂ) * Complex.I))
          (deriv Zeta23.XiPrime.xi ρ₀ * 1) (0 : ℂ) := by
        have hxi_d : HasDerivAt Zeta23.XiPrime.xi (deriv Zeta23.XiPrime.xi ρ₀)
            (((1 / 2 : ℂ) + (0 : ℂ)) + (γ₀ : ℂ) * Complex.I) := by
          rw [hval0]; exact (Zeta23.XiPrime.xi_differentiable ρ₀).hasDerivAt
        exact hxi_d.comp (0 : ℂ) h1
      have h3 : HasDerivAt (fun x : ℝ => Zeta23.XiPrime.xi (((1 / 2 : ℂ) + (x : ℂ)) + (γ₀ : ℂ) * Complex.I))
          (deriv Zeta23.XiPrime.xi ρ₀) 0 := by
        simpa [Function.comp_def, mul_one] using h2.comp_ofReal
      refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have hcast : ((1 / 2 + x : ℝ) : ℂ) = (1 / 2 : ℂ) + (x : ℂ) := by push_cast; ring
      rw [hcast]
    have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono (0 : ℝ) fun x (hx : 0 < x) => ne_of_gt hx
    have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left hmono
    have htn := continuous_norm.continuousAt.tendsto.comp ht
    refine htn.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp only [Function.comp_apply, slope_def_module, sub_zero, hρ₀_def]
    have hcast : ((1 / 2 + (0 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [hcast, Complex.real_smul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
    ring
  have hne_δ : Zeta23.XiPrime.xi (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I) ≠ 0 :=
    xi_ne_zero_of_re_gt_half hRH (by simp; linarith)
  have hlim_log : Tendsto (fun ε : ℝ =>
      Real.log (‖Zeta23.XiPrime.xi (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ /
                (δ * ‖(Zeta23.XiPrime.xi (((1 / 2 + ε : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I) -
                  Zeta23.XiPrime.xi ρ₀) / (ε : ℂ)‖)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log (‖Zeta23.XiPrime.xi (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ /
                    (δ * ‖deriv Zeta23.XiPrime.xi ρ₀‖)))) := by
    have hden_ne : δ * ‖deriv Zeta23.XiPrime.xi ρ₀‖ ≠ 0 :=
      mul_ne_zero hδ.ne' (norm_ne_zero_iff.mpr hderiv)
    have hq_ne : ‖Zeta23.XiPrime.xi (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ /
        (δ * ‖deriv Zeta23.XiPrime.xi ρ₀‖) ≠ 0 :=
      div_ne_zero (norm_ne_zero_iff.mpr hne_δ) hden_ne
    exact (Real.continuousAt_log hq_ne).tendsto.comp
      (tendsto_const_nhds.div (tendsto_const_nhds.mul hslope) hden_ne)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Real.log (‖Zeta23.XiPrime.xi (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ /
                (δ * ‖(Zeta23.XiPrime.xi (((1 / 2 + ε : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I) -
                  Zeta23.XiPrime.xi ρ₀) / (ε : ℂ)‖)) ≤ ∑' ρ, G ρ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hε0 hεδ
    exact hbound_eps ε hε0 hεδ
  exact le_of_tendsto hlim_log hev

/-- At any nontrivial zero `ρ₀` of `riemannZeta`, `deriv ξ ρ₀ = (ρ₀(ρ₀-1)/2 · Γℝ(ρ₀)) · deriv ζ ρ₀`. -/
theorem deriv_xi_at_zero {ρ₀ : ℂ} (hρ₀ : Zeta23.IsNontrivialZero ρ₀) :
    deriv Zeta23.XiPrime.xi ρ₀ =
      (ρ₀ * (ρ₀ - 1) / 2 * Complex.Gammaℝ ρ₀) * deriv riemannZeta ρ₀ := by
  have h0 : ρ₀ ≠ 0 := fun h => by have := hρ₀.2.1; simp [h] at this
  have h1 : ρ₀ ≠ 1 := fun h => by have := hρ₀.2.2; simp [h] at this
  have hev1 := Zeta23.XiPrime.ZeroFree.xi_eventuallyEq h0 h1
  have hev2 := Zeta23.WeilEF.completedZeta_eventuallyEq_mul hρ₀.2.1
  have hev : Zeta23.XiPrime.xi =ᶠ[𝓝 ρ₀]
      fun s => (s * (s - 1) / 2 * Complex.Gammaℝ s) * riemannZeta s := by
    filter_upwards [hev1, hev2] with s hs1 hs2
    rw [hs1, hs2]; ring
  rw [hev.deriv_eq]
  have hd1 : DifferentiableAt ℂ (fun s : ℂ => s * (s - 1) / 2 * Complex.Gammaℝ s) ρ₀ :=
    (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).div_const 2).mul
      (Zeta23.WeilEF.differentiableAt_Gammaℝ hρ₀.2.1))
  have hd2 : DifferentiableAt ℂ riemannZeta ρ₀ := differentiableAt_riemannZeta h1
  rw [deriv_fun_mul hd1 hd2, hρ₀.1, mul_zero, zero_add]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: under `RiemannHypothesis`, `ξ(1 + 14i) ≠ 0` and `hadamard_xi_ratio_eq_tsum`
instantiates cleanly on `[1, 3/2]` at height `t = 14`. -/
example (hRH : RiemannHypothesis) :
    Zeta23.XiPrime.xi ((1 : ℂ) + (14 : ℂ) * Complex.I) ≠ 0 :=
  xi_ne_zero_of_re_gt_half hRH (by simp; norm_num)

end HardGapBarrier1.HadamardBFH
