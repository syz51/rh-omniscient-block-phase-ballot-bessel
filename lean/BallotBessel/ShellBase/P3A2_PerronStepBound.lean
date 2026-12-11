/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P3A_KernelAndMoebius
import HardGapBarrier1.SubHorizonRS2.T2B_MellinBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Pure-Mathlib Formalization — Part 3A2: Effective Truncated Perron Step Bounds

Proves (100% pure-Mathlib, zero `sorry`, zero unformalized analytic assumptions):
1. `truncated_perron_step_bound` (`a > 0`, `y > 0`, `y ≠ 1`, `H₁, H₂ > 0`) via
   `Zeta23.EF.paper_inversion`, 1D integration by parts, and `b → +∞`:
   `‖(1 / (2π)) ∫_{-H₁}^{H₂} y^{a + i v} / (a + i v) dv - 1_{1 < y}‖ ≤ y^a / (π |log y|) * (1 / H₁ + 1 / H₂)`.
2. `truncated_perron_crude_bound` (also valid at `y = 1`):
   `‖(1 / (2π)) ∫_{-H₁}^{H₂} y^{a + i v} / (a + i v) dv‖ ≤ y^a * (1 + log (1 + (H₁ + H₂) / a))`.
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators FourierTransform Topology
open Real Complex MeasureTheory Set Filter
open HardGapBarrier1.SubHorizonRS2

noncomputable section

private def pTwoSided (a b : ℝ) (u : ℝ) : ℂ :=
  if 0 ≤ u then Complex.exp ((-(a : ℂ)) * (u : ℂ)) else Complex.exp ((b : ℂ) * (u : ℂ))

private lemma inv_fourier_pTwoSided {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    (1 / (2 * Real.pi) : ℂ) *
      ∫ v : ℝ, (1 / ((a : ℂ) + Complex.I * (v : ℂ)) + 1 / ((b : ℂ) - Complex.I * (v : ℂ))) *
        Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) = pTwoSided a b u := by
  have hcont : Continuous (pTwoSided a b) := by
    unfold pTwoSided
    refine Continuous.if_le
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      continuous_const continuous_id fun x hx => by simp [← hx]
  have hint : Integrable (pTwoSided a b) := by
    have h1 : IntegrableOn (pTwoSided a b) (Iic 0) :=
      (integrableOn_exp_mul_complex_Iic (a := (b : ℂ)) (by simp [hb]) 0).congr_fun
        (fun x hx => by
          rcases eq_or_lt_of_le (mem_Iic.mp hx) with rfl | hlt
          · simp [pTwoSided]
          · simp [pTwoSided, not_le.mpr hlt]) measurableSet_Iic
    have h2 : IntegrableOn (pTwoSided a b) (Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi (a := -(a : ℂ)) (by simp [ha]) 0).congr_fun
        (fun x hx => by simp [pTwoSided, (mem_Ioi.mp hx).le]) measurableSet_Ioi
    simpa [Iic_union_Ioi, integrableOn_univ] using h1.union h2
  have hft : ∀ r : ℝ, Zeta23.paperFT (pTwoSided a b) (r : ℂ) =
      1 / ((a : ℂ) - Complex.I * (r : ℂ)) + 1 / ((b : ℂ) + Complex.I * (r : ℂ)) := fun r => by
    unfold Zeta23.paperFT
    have eIic : EqOn (fun x : ℝ => pTwoSided a b x * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)))
        (fun x => Complex.exp (((b : ℂ) + Complex.I * (r : ℂ)) * (x : ℂ))) (Iic 0) := fun x hx => by
      dsimp only
      rcases eq_or_lt_of_le (mem_Iic.mp hx) with rfl | hlt
      · simp [pTwoSided]
      · simp only [pTwoSided, not_le.mpr hlt, ↓reduceIte, ← Complex.exp_add]; congr 1; ring
    have eIoi : EqOn (fun x : ℝ => pTwoSided a b x * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)))
        (fun x => Complex.exp ((-(a : ℂ) + Complex.I * (r : ℂ)) * (x : ℂ))) (Ioi 0) := fun x hx => by
      dsimp only; simp only [pTwoSided, (mem_Ioi.mp hx).le, ↓reduceIte, ← Complex.exp_add]; congr 1; ring
    have h1 := (integrableOn_exp_mul_complex_Iic (a := (b : ℂ) + Complex.I * (r : ℂ)) (by simp [hb]) 0).congr_fun
      eIic.symm measurableSet_Iic
    have h2 := (integrableOn_exp_mul_complex_Ioi (a := -(a : ℂ) + Complex.I * (r : ℂ)) (by simp [ha]) 0).congr_fun
      eIoi.symm measurableSet_Ioi
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) h1 h2,
        setIntegral_congr_fun measurableSet_Iic eIic, setIntegral_congr_fun measurableSet_Ioi eIoi,
        integral_exp_mul_complex_Iic (by simp [hb]) 0, integral_exp_mul_complex_Ioi (by simp [ha]) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hne : (a : ℂ) - Complex.I * (r : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hne' : -(a : ℂ) + Complex.I * (r : ℂ) ≠ 0 := fun h => hne (by linear_combination -h)
    have hne2 : (b : ℂ) + Complex.I * (r : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    field_simp [hne, hne', hne2]; ring
  have hft_int : Integrable (𝓕 (pTwoSided a b)) := by
    have h1 : Integrable (fun r : ℝ => Zeta23.paperFT (pTwoSided a b) (r : ℂ)) :=
      (integrable_inv_prod_linear ha hb).congr (Eventually.of_forall fun r => (hft r).symm)
    have h2 : 𝓕 (pTwoSided a b) = fun ξ : ℝ => Zeta23.paperFT (pTwoSided a b) (((-2 * Real.pi) * ξ : ℝ) : ℂ) := by
      ext ξ; rw [Zeta23.EF.paperFT_ofReal_eq_fourier,
        show -(-2 * Real.pi * ξ) / (2 * Real.pi) = ξ by field_simp [Real.pi_ne_zero]]
    rw [h2]; exact h1.comp_mul_left' (by linarith [Real.pi_pos] : (-2 * Real.pi : ℝ) ≠ 0)
  have hinv := Zeta23.EF.paper_inversion hcont hint hft_int u
  rw [hinv]; apply congrArg ((1 / (2 * (Real.pi : ℂ))) * ·)
  rw [← MeasureTheory.integral_neg_eq_self
    (f := fun v : ℝ => Zeta23.paperFT (pTwoSided a b) (v : ℂ) * Complex.exp (-Complex.I * (v : ℂ) * (u : ℂ)))]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only; rw [hft (-v), Complex.ofReal_neg]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

/-- Integration-by-parts bound on `∫_A^B e^{i v u} / (c + σ i v) dv` for `c > 0`, `σ ∈ {±1}`, `u ≠ 0`. -/
private lemma norm_integral_exp_div_linear_le {c u A B : ℝ} (hc : 0 < c) (hu : u ≠ 0) (hAB : A ≤ B)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ‖∫ v in A..B, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((c : ℂ) + (sgn : ℂ) * Complex.I * (v : ℂ))‖ ≤
      (1 / |u|) * (1 / ‖(c : ℂ) + (sgn : ℂ) * Complex.I * (B : ℂ)‖ +
        1 / ‖(c : ℂ) + (sgn : ℂ) * Complex.I * (A : ℂ)‖ +
        ∫ v in A..B, 1 / (c ^ 2 + v ^ 2)) := by
  have hne : ∀ v : ℝ, (c : ℂ) + (sgn : ℂ) * Complex.I * (v : ℂ) ≠ 0 := fun v h => by
    have := congrArg Complex.re h
    rcases hsgn with rfl | rfl <;> simp at this <;> linarith
  have hnorm_sq : ∀ v : ℝ, ‖(c : ℂ) + (sgn : ℂ) * Complex.I * (v : ℂ)‖ ^ 2 = c ^ 2 + v ^ 2 := fun v => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rcases hsgn with rfl | rfl <;> simp <;> ring
  let g : ℝ → ℂ := fun v => ((c : ℂ) + (sgn : ℂ) * Complex.I * (v : ℂ))⁻¹
  let g' : ℝ → ℂ := fun v => -((sgn : ℂ) * Complex.I) / ((c : ℂ) + (sgn : ℂ) * Complex.I * (v : ℂ)) ^ 2
  let F : ℝ → ℂ := fun v => Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / (Complex.I * (u : ℂ))
  let F' : ℝ → ℂ := fun v => Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))
  have hiu : Complex.I * (u : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hu)
  have hg : ∀ v : ℝ, HasDerivAt g (g' v) v := fun v => by
    have h1 : HasDerivAt (fun x : ℝ => (c : ℂ) + (sgn : ℂ) * Complex.I * (x : ℂ)) ((sgn : ℂ) * Complex.I) v := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul ((sgn : ℂ) * Complex.I)).const_add (c : ℂ)
    exact h1.inv (hne v)
  have hF : ∀ v : ℝ, HasDerivAt F (F' v) v := fun v => by
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) * (u : ℂ)) (Complex.I * (u : ℂ)) v := by
      have h0 : HasDerivAt (fun x : ℝ => (Complex.I * (u : ℂ)) * (x : ℂ)) (Complex.I * (u : ℂ)) v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (Complex.I * (u : ℂ))
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun x => by ring)
    have h2 := ((Complex.hasDerivAt_exp _).comp v h1).div_const (Complex.I * (u : ℂ))
    rwa [mul_div_cancel_right₀ _ hiu] at h2
  have hg'_int : IntervalIntegrable g' volume A B := by
    have hc' : Continuous (fun v : ℝ => -((sgn : ℂ) * Complex.I) / ((c : ℂ) + (sgn : ℂ) * Complex.I * (v : ℂ)) ^ 2) := by
      fun_prop (disch := intro v; exact pow_ne_zero 2 (hne v))
    exact hc'.intervalIntegrable A B
  have hF'_int : IntervalIntegrable F' volume A B :=
    (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).intervalIntegrable A B
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g) (u' := g') (v := F) (v' := F') (fun v _ => hg v) (fun v _ => hF v) hg'_int hF'_int
  have hrew : ∫ v in A..B, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) /
      ((c : ℂ) + (sgn : ℂ) * Complex.I * (v : ℂ)) = ∫ v in A..B, g v * F' v := by
    refine intervalIntegral.integral_congr fun v _ => ?_; dsimp only [g, F']; rw [div_eq_inv_mul]
  rw [hrew, hibp]
  have hnorm_F : ∀ v : ℝ, ‖F v‖ = 1 / |u| := fun v => by
    dsimp only [F]
    rw [norm_div, Complex.norm_exp, show (Complex.I * (v : ℂ) * (u : ℂ)).re = 0 by simp, Real.exp_zero,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_sgn : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  have hnorm_g' : ∀ v : ℝ, ‖g' v‖ = 1 / (c ^ 2 + v ^ 2) := fun v => by
    dsimp only [g']; rw [norm_div, norm_neg, norm_mul, hnorm_sgn, Complex.norm_I, one_mul, norm_pow, hnorm_sq]
  have hbdy : ‖g B * F B - g A * F A‖ ≤
      (1 / |u|) * (1 / ‖(c : ℂ) + (sgn : ℂ) * Complex.I * (B : ℂ)‖ +
        1 / ‖(c : ℂ) + (sgn : ℂ) * Complex.I * (A : ℂ)‖) := by
    calc ‖g B * F B - g A * F A‖ ≤ ‖g B * F B‖ + ‖g A * F A‖ := norm_sub_le _ _
      _ = ‖g B‖ * (1 / |u|) + ‖g A‖ * (1 / |u|) := by rw [norm_mul, norm_mul, hnorm_F, hnorm_F]
      _ = (1 / |u|) * (1 / ‖(c : ℂ) + (sgn : ℂ) * Complex.I * (B : ℂ)‖ +
            1 / ‖(c : ℂ) + (sgn : ℂ) * Complex.I * (A : ℂ)‖) := by
          dsimp only [g]; rw [norm_inv, norm_inv, inv_eq_one_div, inv_eq_one_div]; ring
  have hint_bd : ‖∫ v in A..B, g' v * F v‖ ≤ (1 / |u|) * ∫ v in A..B, 1 / (c ^ 2 + v ^ 2) := by
    calc ‖∫ v in A..B, g' v * F v‖
        ≤ ∫ v in A..B, ‖g' v * F v‖ := intervalIntegral.norm_integral_le_integral_norm hAB
      _ = ∫ v in A..B, (1 / |u|) * (1 / (c ^ 2 + v ^ 2)) := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          rw [norm_mul, hnorm_g', hnorm_F, mul_comm]
      _ = (1 / |u|) * ∫ v in A..B, 1 / (c ^ 2 + v ^ 2) := intervalIntegral.integral_const_mul _ _
  calc ‖g B * F B - g A * F A - ∫ v in A..B, g' v * F v‖
      ≤ ‖g B * F B - g A * F A‖ + ‖∫ v in A..B, g' v * F v‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

private lemma integral_inv_sq_add_le_inv_sub {a H M : ℝ} (hH : 0 < H) (hHM : H ≤ M) :
    ∫ v in H..M, 1 / (a ^ 2 + v ^ 2) ≤ 1 / H - 1 / M := by
  have hc1 : ContinuousOn (fun v : ℝ => 1 / (a ^ 2 + v ^ 2)) (Set.uIcc H M) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2)) fun v hv => by
      rw [Set.uIcc_of_le hHM] at hv; exact (by nlinarith [hv.1, sq_nonneg a] : 0 < a ^ 2 + v ^ 2).ne'
  have hc2 : ContinuousOn (fun v : ℝ => 1 / v ^ 2) (Set.uIcc H M) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun v hv => by
      rw [Set.uIcc_of_le hHM] at hv; exact pow_ne_zero 2 (by linarith [hv.1])
  have hle := intervalIntegral.integral_mono_on hHM
    (hc1.intervalIntegrable (μ := volume)) (hc2.intervalIntegrable (μ := volume))
    fun v hv => div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (by linarith [hv.1]))
      (by linarith [sq_nonneg a])
  have hftc : ∫ v in H..M, 1 / v ^ 2 = 1 / H - 1 / M := by
    have hd : ∀ v ∈ Set.uIcc H M, HasDerivAt (fun x : ℝ => -(1 / x)) (1 / v ^ 2) v := fun v hv => by
      rw [Set.uIcc_of_le hHM] at hv
      have h1 := (hasDerivAt_inv (by linarith [hv.1] : v ≠ 0)).neg
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [one_div])).congr_deriv (by simp [one_div])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc2.intervalIntegrable]; ring
  linarith

private lemma integral_inv_b_sq_add_le {b A B : ℝ} (hb : 0 < b) (h0A : 0 ≤ A ∨ B ≤ 0) :
    ∫ v in A..B, 1 / (b ^ 2 + v ^ 2) ≤ (Real.pi / 2) / b := by
  have hd : ∀ v : ℝ, HasDerivAt (fun x : ℝ => (1 / b) * Real.arctan (x / b)) (1 / (b ^ 2 + v ^ 2)) v := fun v => by
    have h1 := ((Real.hasDerivAt_arctan (v / b)).comp v ((hasDerivAt_id v).div_const b)).const_mul (1 / b)
    refine h1.congr_deriv ?_
    have hd1 : b ^ 2 + v ^ 2 ≠ 0 := (by positivity : 0 < b ^ 2 + v ^ 2).ne'
    have hd2 : 1 + (v / b) ^ 2 ≠ 0 := (by positivity : 0 < 1 + (v / b) ^ 2).ne'
    field_simp [hb.ne', hd1, hd2]
  have hc : Continuous (fun v : ℝ => 1 / (b ^ 2 + v ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun v => (by positivity : 0 < b ^ 2 + v ^ 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc.intervalIntegrable _ _)]
  have hdiff_le : Real.arctan (B / b) - Real.arctan (A / b) ≤ Real.pi / 2 := by
    rcases h0A with hA | hB
    · linarith [(Real.arctan_lt_pi_div_two (B / b)).le, Real.arctan_nonneg.mpr (div_nonneg hA hb.le)]
    · have hB0 : Real.arctan (B / b) ≤ 0 := by
        have := Real.arctan_nonneg.mpr (div_nonneg (neg_nonneg.mpr hB) hb.le)
        rw [neg_div, Real.arctan_neg] at this; linarith
      linarith [(Real.neg_pi_div_two_lt_arctan (A / b)).le]
  calc (1 / b) * Real.arctan (B / b) - (1 / b) * Real.arctan (A / b)
      = (1 / b) * (Real.arctan (B / b) - Real.arctan (A / b)) := by ring
    _ ≤ (1 / b) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ = (Real.pi / 2) / b := by ring

set_option maxHeartbeats 600000 in
/-- **Effective Truncated Perron Step Bound** (`a > 0`, `y > 0`, `y ≠ 1`, `H₁, H₂ > 0`). -/
theorem truncated_perron_step_bound {a y H₁ H₂ : ℝ} (ha : 0 < a) (hy : 0 < y) (hy1 : y ≠ 1)
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) :
    ‖(1 / (2 * Real.pi) : ℂ) *
        (∫ v in (-H₁)..H₂, (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I) / ((a : ℂ) + (v : ℂ) * Complex.I)) -
      (if 1 < y then (1 : ℂ) else 0)‖ ≤
      y ^ a / (Real.pi * |Real.log y|) * (1 / H₁ + 1 / H₂) := by
  set u : ℝ := Real.log y
  have hu : u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have hu_pos_iff : 0 ≤ u ↔ 1 < y :=
    ⟨fun h => lt_of_le_of_ne ((Real.log_nonneg_iff hy).mp h) hy1.symm, fun h => Real.log_nonneg h.le⟩
  have hfac : (1 / (2 * Real.pi) : ℂ) *
      (∫ v in (-H₁)..H₂, (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I) / ((a : ℂ) + (v : ℂ) * Complex.I)) -
      (if 1 < y then (1 : ℂ) else 0) =
      ((y ^ a : ℝ) : ℂ) *
        ((1 / (2 * Real.pi) : ℂ) *
          (∫ v in (-H₁)..H₂, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((a : ℂ) + Complex.I * (v : ℂ))) -
          (if 0 ≤ u then Complex.exp (-(a : ℂ) * (u : ℂ)) else 0)) := by
    rw [mul_sub, ← mul_assoc, mul_comm ((y ^ a : ℝ) : ℂ) (1 / (2 * Real.pi) : ℂ), mul_assoc]
    congr 1
    · apply congrArg ((1 / (2 * Real.pi) : ℂ) * ·)
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => ?_
      have hcpow : (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I) =
          ((y ^ a : ℝ) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
            ← Complex.ofReal_log hy.le, Real.rpow_def_of_pos hy, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; dsimp only [u]; push_cast; ring
      rw [hcpow, mul_div_assoc]; congr 2; ring
    · by_cases h1 : 1 < y
      · have h0 : 0 ≤ u := hu_pos_iff.mpr h1
        simp only [h1, h0, ↓reduceIte, Real.rpow_def_of_pos hy, Complex.ofReal_exp, ← Complex.exp_add]
        rw [show ((u * a : ℝ) : ℂ) + -(a : ℂ) * (u : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
      · have h0 : ¬(0 ≤ u) := fun h => h1 (hu_pos_iff.mp h)
        simp [h1, h0]
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy a)]
  suffices hcore : ‖(1 / (2 * Real.pi) : ℂ) *
      (∫ v in (-H₁)..H₂, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((a : ℂ) + Complex.I * (v : ℂ))) -
      (if 0 ≤ u then Complex.exp (-(a : ℂ) * (u : ℂ)) else 0)‖ ≤
      (1 / (Real.pi * |u|)) * (1 / H₁ + 1 / H₂) by
    calc y ^ a * _ ≤ y ^ a * ((1 / (Real.pi * |u|)) * (1 / H₁ + 1 / H₂)) :=
          mul_le_mul_of_nonneg_left hcore (Real.rpow_pos_of_pos hy a).le
      _ = y ^ a / (Real.pi * |u|) * (1 / H₁ + 1 / H₂) := by ring
  have hfor_b : ∀ b : ℝ, 1 ≤ b →
      ‖(1 / (2 * Real.pi) : ℂ) *
        (∫ v in (-H₁)..H₂, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((a : ℂ) + Complex.I * (v : ℂ))) -
        (if 0 ≤ u then Complex.exp (-(a : ℂ) * (u : ℂ)) else 0)‖ ≤
      (1 / (Real.pi * |u|)) * (1 / H₁ + 1 / H₂) +
        (if 0 ≤ u then 0 else Real.exp (b * u)) +
        (H₁ + H₂) / (2 * Real.pi * b) +
        (4 + Real.pi) / (2 * Real.pi * |u| * b) := by
    intro b hb1
    have hb : 0 < b := by linarith
    set f : ℝ → ℂ := fun v =>
      (1 / ((a : ℂ) + Complex.I * (v : ℂ)) + 1 / ((b : ℂ) - Complex.I * (v : ℂ))) *
        Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))
    have hcA : Continuous (fun v : ℝ => Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((a : ℂ) + Complex.I * (v : ℂ))) :=
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
        fun v h => by have := congrArg Complex.re h; simp at this; linarith
    have hcB : Continuous (fun v : ℝ => Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((b : ℂ) - Complex.I * (v : ℂ))) :=
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div
        (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
        fun v h => by have := congrArg Complex.re h; simp at this; linarith
    have hf_int : Integrable f := by
      have h1 := integrable_inv_prod_linear ha hb
      have h2 : Integrable (fun v : ℝ =>
          1 / ((a : ℂ) + Complex.I * (v : ℂ)) + 1 / ((b : ℂ) - Complex.I * (v : ℂ))) := by
        refine (h1.comp_neg).congr (Eventually.of_forall fun v => ?_)
        dsimp only; rw [Complex.ofReal_neg]; congr 1 <;> congr 1 <;> ring
      refine h2.norm.mono' ?_ (Eventually.of_forall fun v => ?_)
      · exact ((hcA.add hcB).congr fun v => by dsimp only [f, Pi.add_apply]; ring).aestronglyMeasurable
      · dsimp only [f]
        rw [norm_mul, Complex.norm_exp, show (Complex.I * (v : ℂ) * (u : ℂ)).re = 0 by simp,
            Real.exp_zero, mul_one]
    have hinv := inv_fourier_pTwoSided ha hb u
    have hsplit_R : ∫ v : ℝ, f v =
        (∫ v in Iic (-H₁), f v) + (∫ v in (-H₁)..H₂, f v) + (∫ v in Ioi H₂, f v) := by
      have h1 := intervalIntegral.integral_Iic_add_Ioi (b := H₂) hf_int.integrableOn hf_int.integrableOn
      have h2 : ∫ v in Iic H₂, f v = (∫ v in Iic (-H₁), f v) + ∫ v in Ioc (-H₁) H₂, f v := by
        rw [← setIntegral_union (disjoint_left.mpr fun x h1 h2 => not_lt.mpr (mem_Iic.mp h1) (mem_Ioc.mp h2).1)
            measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
            Iic_union_Ioc_eq_Iic (by linarith)]
      rw [← h1, h2, ← intervalIntegral.integral_of_le (by linarith : -H₁ ≤ H₂)]
    have hmid : ∫ v in (-H₁)..H₂, f v =
        (∫ v in (-H₁)..H₂, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((a : ℂ) + Complex.I * (v : ℂ))) +
        (∫ v in (-H₁)..H₂, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((b : ℂ) - Complex.I * (v : ℂ))) := by
      rw [← intervalIntegral.integral_add (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun v _ => ?_; dsimp only [f]; ring
    have hid : (1 / (2 * Real.pi) : ℂ) *
        (∫ v in (-H₁)..H₂, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((a : ℂ) + Complex.I * (v : ℂ))) -
        (if 0 ≤ u then Complex.exp (-(a : ℂ) * (u : ℂ)) else 0) =
        (if 0 ≤ u then (0 : ℂ) else Complex.exp ((b : ℂ) * (u : ℂ))) -
        (1 / (2 * Real.pi) : ℂ) *
          (∫ v in (-H₁)..H₂, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((b : ℂ) - Complex.I * (v : ℂ))) -
        (1 / (2 * Real.pi) : ℂ) * (∫ v in Iic (-H₁), f v) -
        (1 / (2 * Real.pi) : ℂ) * (∫ v in Ioi H₂, f v) := by
      rw [hsplit_R, hmid] at hinv
      have hp : pTwoSided a b u =
          (if 0 ≤ u then Complex.exp (-(a : ℂ) * (u : ℂ)) else 0) +
          (if 0 ≤ u then 0 else Complex.exp ((b : ℂ) * (u : ℂ))) := by
        unfold pTwoSided; split_ifs <;> simp
      rw [hp] at hinv; linear_combination hinv
    rw [hid]
    have hnorm_p0 : ‖if 0 ≤ u then (0 : ℂ) else Complex.exp ((b : ℂ) * (u : ℂ))‖ =
        if 0 ≤ u then 0 else Real.exp (b * u) := by
      split_ifs <;> simp [Complex.norm_exp]
    have h2pi_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos]
    have hreB : ∀ v : ℝ, b ≤ ‖(b : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (v : ℂ)‖ := fun v => by
      have hre : ((b : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (v : ℂ)).re = b := by simp
      calc b = |((b : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (v : ℂ)).re| := by rw [hre, abs_of_pos hb]
        _ ≤ _ := Complex.abs_re_le_norm _
    have himA : ∀ v : ℝ, |v| ≤ ‖(a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (v : ℂ)‖ := fun v => by
      have him : ((a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (v : ℂ)).im = v := by simp
      calc |v| = |((a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (v : ℂ)).im| := by rw [him]
        _ ≤ _ := Complex.abs_im_le_norm _
    have hnorm_midB : ‖(1 / (2 * Real.pi) : ℂ) *
        (∫ v in (-H₁)..H₂, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((b : ℂ) - Complex.I * (v : ℂ)))‖ ≤
        (H₁ + H₂) / (2 * Real.pi * b) := by
      rw [norm_mul, h2pi_norm]
      have hbd : ‖∫ v in (-H₁)..H₂, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((b : ℂ) - Complex.I * (v : ℂ))‖ ≤
          (1 / b) * |H₂ - (-H₁)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun v _ => ?_
        rw [norm_div, Complex.norm_exp, show (Complex.I * (v : ℂ) * (u : ℂ)).re = 0 by simp, Real.exp_zero]
        have hre : b ≤ ‖(b : ℂ) - Complex.I * (v : ℂ)‖ := by
          have := hreB v; rwa [show (b : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (v : ℂ) = (b : ℂ) - Complex.I * (v : ℂ) by push_cast; ring] at this
        exact div_le_div_of_nonneg_left zero_le_one hb hre
      rw [abs_of_pos (by linarith : 0 < H₂ - (-H₁))] at hbd
      calc (1 / (2 * Real.pi)) * _ ≤ (1 / (2 * Real.pi)) * ((1 / b) * (H₂ - -H₁)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (H₁ + H₂) / (2 * Real.pi * b) := by ring
    have hf_split_int : ∀ X Y : ℝ, ∫ v in X..Y, f v =
        (∫ v in X..Y, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (v : ℂ))) +
        (∫ v in X..Y, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((b : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (v : ℂ))) := fun X Y => by
      have h1 : IntervalIntegrable (fun v : ℝ => Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) /
          ((a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (v : ℂ))) volume X Y :=
        (hcA.congr fun v => by push_cast; ring_nf).intervalIntegrable X Y
      have h2 : IntervalIntegrable (fun v : ℝ => Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) /
          ((b : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (v : ℂ))) volume X Y :=
        (hcB.congr fun v => by push_cast; ring_nf).intervalIntegrable X Y
      rw [← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_congr fun v _ => ?_
      dsimp only [f]; push_cast
      have hrew1 : (a : ℂ) + 1 * Complex.I * (v : ℂ) = (a : ℂ) + Complex.I * (v : ℂ) := by ring
      have hrew2 : (b : ℂ) + -1 * Complex.I * (v : ℂ) = (b : ℂ) - Complex.I * (v : ℂ) := by ring
      rw [hrew1, hrew2]; ring
    have htail_right : ‖∫ v in Ioi H₂, f v‖ ≤ 2 / (|u| * H₂) + (2 + Real.pi / 2) / (|u| * b) := by
      have htend : Tendsto (fun M : ℝ => ‖∫ v in H₂..M, f v‖) atTop (𝓝 ‖∫ v in Ioi H₂, f v‖) :=
        (intervalIntegral_tendsto_integral_Ioi H₂ hf_int.integrableOn tendsto_id).norm
      refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨H₂, fun M hM => ?_⟩)
      rw [hf_split_int]
      have hA := norm_integral_exp_div_linear_le ha hu hM 1 (Or.inl rfl)
      have hB := norm_integral_exp_div_linear_le hb hu hM (-1) (Or.inr rfl)
      have hA_clean : 1 / ‖(a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (M : ℂ)‖ +
          1 / ‖(a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (H₂ : ℂ)‖ + ∫ v in H₂..M, 1 / (a ^ 2 + v ^ 2) ≤ 2 / H₂ := by
        have d1 : 1 / ‖(a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (M : ℂ)‖ ≤ 1 / M :=
          div_le_div_of_nonneg_left zero_le_one (lt_of_lt_of_le hH₂ hM)
            (by simpa [abs_of_pos (lt_of_lt_of_le hH₂ hM)] using himA M)
        have d2 : 1 / ‖(a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * (H₂ : ℂ)‖ ≤ 1 / H₂ :=
          div_le_div_of_nonneg_left zero_le_one hH₂ (by simpa [abs_of_pos hH₂] using himA H₂)
        linarith [d1, d2, integral_inv_sq_add_le_inv_sub (a := a) hH₂ hM,
          show (1 : ℝ) / H₂ + 1 / H₂ = 2 / H₂ by ring]
      have hB_clean : 1 / ‖(b : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (M : ℂ)‖ +
          1 / ‖(b : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (H₂ : ℂ)‖ + ∫ v in H₂..M, 1 / (b ^ 2 + v ^ 2) ≤
          (2 + Real.pi / 2) / b := by
        have d1 := div_le_div_of_nonneg_left zero_le_one hb (hreB M)
        have d2 := div_le_div_of_nonneg_left zero_le_one hb (hreB H₂)
        have d3 := integral_inv_b_sq_add_le hb (A := H₂) (B := M) (Or.inl hH₂.le)
        linarith [show 1 / b + 1 / b + (Real.pi / 2) / b = (2 + Real.pi / 2) / b by ring]
      have htot := (norm_add_le _ _).trans (add_le_add hA hB)
      have hu_pos : 0 < |u| := abs_pos.mpr hu
      have h1' := mul_le_mul_of_nonneg_left hA_clean (by positivity : (0 : ℝ) ≤ 1 / |u|)
      have h2' := mul_le_mul_of_nonneg_left hB_clean (by positivity : (0 : ℝ) ≤ 1 / |u|)
      have hstep : (1 / |u|) * (2 / H₂) + (1 / |u|) * ((2 + Real.pi / 2) / b) =
          2 / (|u| * H₂) + (2 + Real.pi / 2) / (|u| * b) := by ring
      linarith
    have htail_left : ‖∫ v in Iic (-H₁), f v‖ ≤ 2 / (|u| * H₁) + (2 + Real.pi / 2) / (|u| * b) := by
      have htend : Tendsto (fun M : ℝ => ‖∫ v in (-M)..(-H₁), f v‖) atTop (𝓝 ‖∫ v in Iic (-H₁), f v‖) :=
        (intervalIntegral_tendsto_integral_Iic (-H₁) hf_int.integrableOn tendsto_neg_atTop_atBot).norm
      refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨H₁, fun M hM => ?_⟩)
      rw [hf_split_int]
      have hA := norm_integral_exp_div_linear_le ha hu (by linarith : -M ≤ -H₁) 1 (Or.inl rfl)
      have hB := norm_integral_exp_div_linear_le hb hu (by linarith : -M ≤ -H₁) (-1) (Or.inr rfl)
      have hA_clean : 1 / ‖(a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * ((-H₁ : ℝ) : ℂ)‖ +
          1 / ‖(a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * ((-M : ℝ) : ℂ)‖ + ∫ v in (-M)..(-H₁), 1 / (a ^ 2 + v ^ 2) ≤ 2 / H₁ := by
        have d1 : 1 / ‖(a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * ((-M : ℝ) : ℂ)‖ ≤ 1 / M :=
          div_le_div_of_nonneg_left zero_le_one (lt_of_lt_of_le hH₁ hM)
            (by simpa [abs_neg, abs_of_pos (lt_of_lt_of_le hH₁ hM)] using himA (-M))
        have d2 : 1 / ‖(a : ℂ) + ((1 : ℝ) : ℂ) * Complex.I * ((-H₁ : ℝ) : ℂ)‖ ≤ 1 / H₁ :=
          div_le_div_of_nonneg_left zero_le_one hH₁ (by simpa [abs_neg, abs_of_pos hH₁] using himA (-H₁))
        have hneg : ∫ v in (-M)..(-H₁), 1 / (a ^ 2 + v ^ 2) = ∫ v in H₁..M, 1 / (a ^ 2 + v ^ 2) := by
          have h := intervalIntegral.integral_comp_neg (f := fun v : ℝ => 1 / (a ^ 2 + v ^ 2)) (a := H₁) (b := M)
          simpa [neg_sq] using h.symm
        rw [hneg]
        linarith [d1, d2, integral_inv_sq_add_le_inv_sub (a := a) hH₁ hM,
          show (1 : ℝ) / H₁ + 1 / H₁ = 2 / H₁ by ring]
      have hB_clean : 1 / ‖(b : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * ((-H₁ : ℝ) : ℂ)‖ +
          1 / ‖(b : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * ((-M : ℝ) : ℂ)‖ + ∫ v in (-M)..(-H₁), 1 / (b ^ 2 + v ^ 2) ≤
          (2 + Real.pi / 2) / b := by
        have d1 := div_le_div_of_nonneg_left zero_le_one hb (hreB (-H₁))
        have d2 := div_le_div_of_nonneg_left zero_le_one hb (hreB (-M))
        have d3 := integral_inv_b_sq_add_le hb (A := -M) (B := -H₁) (Or.inr (by linarith))
        linarith [show 1 / b + 1 / b + (Real.pi / 2) / b = (2 + Real.pi / 2) / b by ring]
      have htot := (norm_add_le _ _).trans (add_le_add hA hB)
      have hu_pos : 0 < |u| := abs_pos.mpr hu
      have h1' := mul_le_mul_of_nonneg_left hA_clean (by positivity : (0 : ℝ) ≤ 1 / |u|)
      have h2' := mul_le_mul_of_nonneg_left hB_clean (by positivity : (0 : ℝ) ≤ 1 / |u|)
      have hstep : (1 / |u|) * (2 / H₁) + (1 / |u|) * ((2 + Real.pi / 2) / b) =
          2 / (|u| * H₁) + (2 + Real.pi / 2) / (|u| * b) := by ring
      linarith
    set T0 : ℂ := if 0 ≤ u then 0 else Complex.exp ((b : ℂ) * (u : ℂ))
    set T1 : ℂ := (1 / (2 * Real.pi) : ℂ) *
      (∫ v in (-H₁)..H₂, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) / ((b : ℂ) - Complex.I * (v : ℂ)))
    set T2 : ℂ := (1 / (2 * Real.pi) : ℂ) * (∫ v in Iic (-H₁), f v)
    set T3 : ℂ := (1 / (2 * Real.pi) : ℂ) * (∫ v in Ioi H₂, f v)
    have htri : ‖T0 - T1 - T2 - T3‖ ≤ ‖T0‖ + ‖T1‖ + ‖T2‖ + ‖T3‖ := by
      have h1 := norm_sub_le (T0 - T1 - T2) T3
      have h2 := norm_sub_le (T0 - T1) T2
      have h3 := norm_sub_le T0 T1
      linarith
    have hT2 : ‖T2‖ = (1 / (2 * Real.pi)) * ‖∫ v in Iic (-H₁), f v‖ := by dsimp only [T2]; rw [norm_mul, h2pi_norm]
    have hT3 : ‖T3‖ = (1 / (2 * Real.pi)) * ‖∫ v in Ioi H₂, f v‖ := by dsimp only [T3]; rw [norm_mul, h2pi_norm]
    have hL' := mul_le_mul_of_nonneg_left htail_left (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    have hR' := mul_le_mul_of_nonneg_left htail_right (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    have halg : (1 / (2 * Real.pi)) * (2 / (|u| * H₁) + (2 + Real.pi / 2) / (|u| * b)) +
        (1 / (2 * Real.pi)) * (2 / (|u| * H₂) + (2 + Real.pi / 2) / (|u| * b)) =
        (1 / (Real.pi * |u|)) * (1 / H₁ + 1 / H₂) + (4 + Real.pi) / (2 * Real.pi * |u| * b) := by
      have hu0 : |u| ≠ 0 := (abs_pos.mpr hu).ne'
      field_simp [Real.pi_ne_zero, hu0, hH₁.ne', hH₂.ne', hb.ne']; ring
    dsimp only [T0, T1] at htri hT2 hT3
    linarith
  have htend_rhs : Tendsto (fun b : ℝ => (1 / (Real.pi * |u|)) * (1 / H₁ + 1 / H₂) +
      (if 0 ≤ u then 0 else Real.exp (b * u)) +
      (H₁ + H₂) / (2 * Real.pi * b) + (4 + Real.pi) / (2 * Real.pi * |u| * b))
      atTop (𝓝 ((1 / (Real.pi * |u|)) * (1 / H₁ + 1 / H₂))) := by
    have ht1 : Tendsto (fun b : ℝ => if 0 ≤ u then (0 : ℝ) else Real.exp (b * u)) atTop (𝓝 0) := by
      by_cases hu0 : 0 ≤ u
      · simp [hu0]
      · simp only [hu0, ↓reduceIte]
        exact Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.atTop_mul_const_of_neg (not_le.mp hu0) tendsto_id)
    have ht2 : Tendsto (fun b : ℝ => (H₁ + H₂) / (2 * Real.pi * b)) atTop (𝓝 0) := by
      have : (fun b : ℝ => (H₁ + H₂) / (2 * Real.pi * b)) = fun b => ((H₁ + H₂) / (2 * Real.pi)) * b⁻¹ := by
        ext b; ring
      rw [this]; simpa using (tendsto_inv_atTop_zero.const_mul ((H₁ + H₂) / (2 * Real.pi)))
    have ht3 : Tendsto (fun b : ℝ => (4 + Real.pi) / (2 * Real.pi * |u| * b)) atTop (𝓝 0) := by
      have : (fun b : ℝ => (4 + Real.pi) / (2 * Real.pi * |u| * b)) =
          fun b => ((4 + Real.pi) / (2 * Real.pi * |u|)) * b⁻¹ := by ext b; ring
      rw [this]; simpa using (tendsto_inv_atTop_zero.const_mul ((4 + Real.pi) / (2 * Real.pi * |u|)))
    simpa using (((tendsto_const_nhds.add ht1).add ht2).add ht3)
  exact ge_of_tendsto htend_rhs (Filter.eventually_atTop.mpr ⟨1, hfor_b⟩)

/-- Crude Perron bound (also valid at `y = 1`):
`‖(1 / (2π)) ∫_{-H₁}^{H₂} y^{a + i v} / (a + i v) dv‖ ≤ y^a * (1 + log (1 + (H₁ + H₂) / a))`. -/
theorem truncated_perron_crude_bound {a y H₁ H₂ : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) :
    ‖(1 / (2 * Real.pi) : ℂ) *
      ∫ v in (-H₁)..H₂, (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I) / ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      y ^ a * (1 + Real.log (1 + (H₁ + H₂) / a)) := by
  set H : ℝ := H₁ + H₂
  have hH_pos : 0 < H := by dsimp only [H]; linarith
  have h2pi_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
  rw [norm_mul, h2pi_norm]
  have hint_bd : ‖∫ v in (-H₁)..H₂, (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I) / ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      y ^ a * ∫ v in (-H)..H, (a + |v|)⁻¹ * 2 := by
    have hnorm : ‖∫ v in (-H₁)..H₂, (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I) / ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        ∫ v in (-H₁)..H₂, ‖(y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I) / ((a : ℂ) + (v : ℂ) * Complex.I)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have hpt : ∀ v : ℝ, ‖(y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I) / ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        y ^ a * ((a + |v|)⁻¹ * 2) := fun v => by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, show ((a : ℂ) + (v : ℂ) * Complex.I).re = a by simp]
      have hden : (a + |v|) / 2 ≤ ‖(a : ℂ) + (v : ℂ) * Complex.I‖ := by
        have h1 : a ≤ ‖(a : ℂ) + (v : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((a : ℂ) + (v : ℂ) * Complex.I)
          simp [abs_of_pos ha] at this; exact this
        have h2 : |v| ≤ ‖(a : ℂ) + (v : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((a : ℂ) + (v : ℂ) * Complex.I)
          simp at this; exact this
        linarith
      calc y ^ a / ‖(a : ℂ) + (v : ℂ) * Complex.I‖
          ≤ y ^ a / ((a + |v|) / 2) :=
            div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hy a).le (by positivity) hden
        _ = y ^ a * ((a + |v|)⁻¹ * 2) := by field_simp [(by positivity : a + |v| ≠ 0)]
    have hc_lhs : Continuous (fun v : ℝ => ‖(y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I) / ((a : ℂ) + (v : ℂ) * Complex.I)‖) := by
      have h1 : Continuous (fun v : ℝ => (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)) := by
        have hrew : (fun v : ℝ => (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)) =
            fun v : ℝ => Complex.exp (((Real.log y : ℝ) : ℂ) * ((a : ℂ) + (v : ℂ) * Complex.I)) := by
          ext v; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le]
        rw [hrew]; fun_prop
      exact (h1.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun v h => by have := congrArg Complex.re h; simp at this; linarith).norm
    have hc_rhs : Continuous (fun v : ℝ => (a + |v|)⁻¹ * 2) :=
      ((continuous_const.add continuous_abs).inv₀ fun v => (by positivity : 0 < a + |v|).ne').mul continuous_const
    have h1 := hnorm.trans (intervalIntegral.integral_mono_on (by linarith)
      (hc_lhs.intervalIntegrable _ _) ((hc_rhs.const_mul (y ^ a)).intervalIntegrable _ _) (fun v _ => hpt v))
    rw [intervalIntegral.integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hy a).le)
    rw [intervalIntegral.integral_of_le (by linarith : -H₁ ≤ H₂),
        intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
    exact MeasureTheory.setIntegral_mono_set hc_rhs.integrableOn_Ioc
      (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall (Set.Ioc_subset_Ioc (by linarith) (by linarith)))
  have heval : ∫ v in (-H)..H, (a + |v|)⁻¹ * 2 = 4 * Real.log (1 + H / a) := by
    have hc : Continuous (fun v : ℝ => (a + |v|)⁻¹ * 2) :=
      ((continuous_const.add continuous_abs).inv₀ fun v => (by positivity : 0 < a + |v|).ne').mul continuous_const
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-H) 0)
        (hc.intervalIntegrable 0 H)]
    have hpos_int : ∫ v in (0 : ℝ)..H, (a + |v|)⁻¹ * 2 = 2 * Real.log (1 + H / a) := by
      have hcon : ∫ v in (0 : ℝ)..H, (a + |v|)⁻¹ * 2 = ∫ v in (0 : ℝ)..H, (a + v)⁻¹ * 2 := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le hH_pos.le] at hv; rw [abs_of_nonneg hv.1]
      rw [hcon]
      have hd : ∀ v ∈ Set.uIcc (0 : ℝ) H, HasDerivAt (fun x : ℝ => 2 * Real.log (a + x)) ((a + v)⁻¹ * 2) v := by
        intro v hv; rw [Set.uIcc_of_le hH_pos.le] at hv
        have h1 := ((hasDerivAt_id v).const_add a).log (by linarith [hv.1] : a + v ≠ 0)
        exact (h1.const_mul 2).congr_deriv (by simp [div_eq_mul_inv, mul_comm])
      have hc' : ContinuousOn (fun v : ℝ => (a + v)⁻¹ * 2) (Set.uIcc 0 H) :=
        ((continuousOn_const.add continuousOn_id).inv₀ fun v hv => by
          rw [Set.uIcc_of_le hH_pos.le] at hv; exact (by linarith [hv.1] : a + v ≠ 0)).mul continuousOn_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc'.intervalIntegrable]
      rw [add_zero, ← mul_sub, ← Real.log_div (by positivity) ha.ne',
          show (a + H) / a = 1 + H / a by field_simp [ha.ne']]
    have hneg_int : ∫ v in (-H)..(0 : ℝ), (a + |v|)⁻¹ * 2 = ∫ v in (0 : ℝ)..H, (a + |v|)⁻¹ * 2 := by
      have h := intervalIntegral.integral_comp_neg (f := fun v : ℝ => (a + |v|)⁻¹ * 2) (a := -H) (b := 0)
      simpa [neg_zero, neg_neg, abs_neg] using h
    rw [hneg_int, hpos_int]; ring
  rw [heval] at hint_bd
  have hlog_nn : 0 ≤ Real.log (1 + H / a) := Real.log_nonneg (by linarith [div_pos hH_pos ha])
  calc (1 / (2 * Real.pi)) * _ ≤ (1 / (2 * Real.pi)) * (y ^ a * (4 * Real.log (1 + H / a))) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = y ^ a * ((2 / Real.pi) * Real.log (1 + H / a)) := by ring
    _ ≤ y ^ a * (1 + Real.log (1 + H / a)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hy a).le
        have h2pi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
        nlinarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `truncated_perron_step_bound` instantiates at `a = 3/4`, `y = 2`, `H₁ = H₂ = 10`. -/
example :
    ‖(1 / (2 * Real.pi) : ℂ) *
      (∫ v in (-10 : ℝ)..10, (2 : ℂ) ^ ((3 / 4 : ℂ) + (v : ℂ) * Complex.I) / ((3 / 4 : ℂ) + (v : ℂ) * Complex.I)) - 1‖ ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) / (Real.pi * |Real.log 2|) * (1 / 10 + 1 / 10) := by
  simpa using truncated_perron_step_bound (a := 3 / 4) (y := 2) (H₁ := 10) (H₂ := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end BallotBessel.ShellBase
