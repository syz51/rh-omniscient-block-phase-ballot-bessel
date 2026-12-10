/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.Defs
import HardGapBarrier1.HadamardBFH.T2A_HadamardShiftPart2

/-!
# Paper B2-5 Multi-Scale Bulk — Hadamard Factorization `(*)` & Shift Bridges (`HadamardBridge`)

Reuses `HardGapBarrier1.HadamardBFH.{T2A_HadamardShiftPart1, T2A_HadamardShiftPart2}` directly
to prove under `RiemannHypothesis` (100% pure Mathlib, zero `sorry`, standard axioms only):
1. `IsSimpleZero.deriv_ne_zero`: `zeroMult ρ₀ = 1 → deriv riemannZeta ρ₀ ≠ 0`.
2. `hadamard_star_pointwise_log`: exact logarithmic Hadamard `(*)` upper bound at a simple zero
   `ρ₀ = 1/2 + i γ₀` (`γ₀ ∈ [T, 2T]`):
   `log (‖ζ(1/2 + α₀ + i γ₀)‖ / (α₀ ‖ζ'(ρ₀)‖)) ≤ (1/2) logC1 T ρ₀ - π + 11 α₀ / γ₀²`.
3. `hadamard_star_pointwise_B2` & `J_neg_subset_le_M_hor_B2`: for ALL `k > 0`, `C₀ ≥ 1`,
   `T ≥ 1000`, and ANY subset `S ⊆ B_2 T C₀`:
   `J_neg_subset k T S ≤ (2π exp(1 - π))^{2k} * C₀^k * L_T^{-2k} * M_hor_subset k T (alpha0 T) S`.
4. `hadamard_shift_ratio_exact` & `W_delta_shift_le_H_shift`: exact Hadamard–Stirling shift
   identity and upper bound
   `W_delta (alpha0 T) γ₀ ≤ W_delta ((1 + b) * alpha0 T) γ₀ + H_shift T b ρ₀ + 13 b α₀ / γ₀²`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open MicroWindow.SeamC

namespace MultiscaleBulk.Bulk

noncomputable section

/-! ## 1. Simple-Zero Nonvanishing Derivative & Scale Helpers -/

/-- A simple nontrivial zero of `riemannZeta` has `deriv riemannZeta ρ₀ ≠ 0`. -/
lemma IsSimpleZero.deriv_ne_zero {ρ₀ : ℂ} (hsimp : IsSimpleZero ρ₀) :
    deriv riemannZeta ρ₀ ≠ 0 := by
  have hne1 : ρ₀ ≠ 1 := fun h => by
    have := hsimp.1.2.2; rw [h] at this; norm_num at this
  have hA : AnalyticAt ℂ riemannZeta ρ₀ := Zeta23.WeilEF.analyticAt_riemannZeta hne1
  have hord1 : analyticOrderAt riemannZeta ρ₀ = 1 := by
    have htoNat : (analyticOrderAt riemannZeta ρ₀).toNat = 1 := hsimp.2
    cases h : analyticOrderAt riemannZeta ρ₀ with
    | top => simp [h] at htoNat
    | coe n =>
      simp only [h, ENat.toNat_natCast] at htoNat
      subst htoNat; rfl
  have hkey := hA.analyticOrderAt_deriv_add_one
  have hd0 : analyticOrderAt (deriv riemannZeta) ρ₀ = 0 := by
    by_contra hne0
    have h1 : (1 : ℕ∞) ≤ analyticOrderAt (deriv riemannZeta) ρ₀ :=
      Order.one_le_iff_ne_zero.mpr hne0
    have h2 : (2 : ℕ∞) ≤ analyticOrderAt (deriv riemannZeta) ρ₀ + 1 := by
      simpa [one_add_one_eq_two] using add_le_add h1 (le_rfl : (1 : ℕ∞) ≤ 1)
    have h3 : analyticOrderAt riemannZeta ρ₀ = analyticOrderAt (deriv riemannZeta) ρ₀ + 1 := by
      have hne_zero : riemannZeta ρ₀ = 0 := hsimp.1.1
      simpa [hne_zero] using hkey.symm
    rw [hord1] at h3
    rw [← h3] at h2
    exact absurd h2 (by decide)
  exact (AnalyticAt.analyticOrderAt_eq_zero hA.deriv).mp hd0

/-- Under `RiemannHypothesis`, every nontrivial zero `ρ₀` equals `1/2 + i * ρ₀.im`. -/
lemma eq_half_add_im_I_of_RH (hRH : RiemannHypothesis) {ρ₀ : ℂ} (hnt : Zeta23.IsNontrivialZero ρ₀) :
    ρ₀ = (1 / 2 : ℂ) + (ρ₀.im : ℂ) * Complex.I := by
  have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ₀ hnt
  apply Complex.ext
  · simp [hre]
  · simp

/-- Under `RiemannHypothesis`, `riemannZeta (1/2 + α + i t) ≠ 0` for `α > 0` and `t ≠ 0`. -/
lemma riemannZeta_ne_zero_of_re_gt_half_RH (hRH : RiemannHypothesis) {α t : ℝ}
    (hα : 0 < α) (_ht : t ≠ 0) :
    riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h0
  by_cases hre1 : 1 / 2 + α < 1
  · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      ⟨h0, by simp; linarith, by simp; linarith⟩
    have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
    simp at hre; linarith
  · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))

/-- For `T ≥ 1000`, `5 ≤ L_T T` (so `alpha0 T ≤ 2π / 5 < 3/2`). -/
lemma five_le_L_T {T : ℝ} (hT : 1000 ≤ T) : 5 ≤ L_T T := by
  unfold L_T
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he5_lt : Real.exp 5 < 150 := by
    rw [he5]
    have hnn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he1 hnn (by norm_num)
    linarith [show (2.72 : ℝ) ^ 5 < 150 by norm_num]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have he5_pos : 0 < Real.exp 5 := Real.exp_pos 5
  nlinarith

lemma alpha0_le_three_halves {T : ℝ} (hT : 1000 ≤ T) : alpha0 T ≤ 3 / 2 := by
  have h5 : 5 ≤ L_T T := five_le_L_T hT
  have hLT : 0 < L_T T := by linarith
  unfold alpha0
  rw [div_le_iff₀ hLT]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have he5_pos : 0 < Real.exp 5 := Real.exp_pos 5
  nlinarith

/-! ## 2. Genuine Hadamard Factorization `(*)` Bridge on `B_2(C_0)` -/

/-- **Logarithmic Hadamard `(*)` Upper Bound at a Simple Zero:**
Under `RiemannHypothesis`, for `T ≥ 1000` and any simple zero `ρ₀` with `T ≤ ρ₀.im`,
`log (‖ζ(1/2 + α₀ + i ρ₀.im)‖ / (α₀ ‖ζ'(ρ₀)‖)) ≤ (1/2) logC1 T ρ₀ - π + 11 α₀ / ρ₀.im²`,
and the repulsion sum `logC1 T ρ₀` is summable. -/
theorem hadamard_star_pointwise_log (hRH : RiemannHypothesis) {T : ℝ} (hT : 1000 ≤ T)
    {ρ₀ : ℂ} (hsimp : IsSimpleZero ρ₀) (hγ_ge : T ≤ ρ₀.im) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      if (ρ : ℂ) = ρ₀ then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        Real.log (1 + (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2)) ∧
    Real.log (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖ /
              (alpha0 T * ‖deriv riemannZeta ρ₀‖)) ≤
      (1 / 2 : ℝ) * logC1 T ρ₀ - Real.pi + 11 * alpha0 T / ρ₀.im ^ 2 := by
  set γ₀ : ℝ := ρ₀.im
  set α : ℝ := alpha0 T
  set s₂ : ℂ := ((1 / 2 + α : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hα : 0 < α := alpha0_pos hT_pi
  have hα_le : α ≤ 3 / 2 := alpha0_le_three_halves hT
  have hγ_ge1 : (1 : ℝ) ≤ γ₀ := by linarith
  have hρ₀_eq : ρ₀ = (1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I := eq_half_add_im_I_of_RH hRH hsimp.1
  have hρ₀0 : ρ₀ ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp [hρ₀_eq] at this; linarith
  have hρ₀1 : ρ₀ ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp [hρ₀_eq] at this; linarith
  have hs₂0 : s₂ ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp [s₂] at this; linarith
  have hs₂1 : s₂ ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp [s₂] at this; linarith
  have hΓ₁ : Complex.Gammaℝ ρ₀ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hρ₀_eq]; simp)
  have hΓ₂ : Complex.Gammaℝ s₂ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s₂]; linarith)
  have hP₁ : ρ₀ * (ρ₀ - 1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero hρ₀0 (sub_ne_zero.mpr hρ₀1)) two_ne_zero
  have hP₂ : s₂ * (s₂ - 1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs₂0 (sub_ne_zero.mpr hs₂1)) two_ne_zero
  have hζ'_ne : deriv riemannZeta ρ₀ ≠ 0 := hsimp.deriv_ne_zero
  have hxi'_eq := deriv_xi_at_zero hsimp.1
  have hxi'_ne : deriv Zeta23.XiPrime.xi ρ₀ ≠ 0 := by
    rw [hxi'_eq]; exact mul_ne_zero (mul_ne_zero hP₁ hΓ₁) hζ'_ne
  have hxi₂_eq : Zeta23.XiPrime.xi s₂ = (s₂ * (s₂ - 1) / 2) * Complex.Gammaℝ s₂ * riemannZeta s₂ := by
    rw [Zeta23.XiPrime.xi_eq_weilXi, Zeta23.WeilEF.xi_eq s₂ hs₂0 hs₂1,
        (Zeta23.WeilEF.completedZeta_eventuallyEq_mul (by simp [s₂]; linarith)).eq_of_nhds]
    ring
  have hxi₂_ne : Zeta23.XiPrime.xi s₂ ≠ 0 := xi_ne_zero_of_re_gt_half hRH (by simp [s₂]; linarith)
  have hζ₂_ne : riemannZeta s₂ ≠ 0 := fun h0 => hxi₂_ne (by rw [hxi₂_eq, h0, mul_zero])
  have hρ₀_nt' : Zeta23.IsNontrivialZero ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I) := hρ₀_eq ▸ hsimp.1
  have hmult' : Zeta23.zeroMult ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I) = 1 := hρ₀_eq ▸ hsimp.2
  have hxi'_ne' : deriv Zeta23.XiPrime.xi ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I) ≠ 0 := hρ₀_eq ▸ hxi'_ne
  obtain ⟨hsumm_half, hxi_le⟩ := hadamard_xi_simple_zero_le hRH hα hρ₀_nt' hmult' hxi'_ne'
  have hsumm_C1 : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      if (ρ : ℂ) = ρ₀ then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Real.log (1 + α ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2)) := by
    refine (hsumm_half.mul_left 2).congr fun ρ => ?_
    rw [hρ₀_eq]
    split_ifs <;> ring
  refine ⟨hsumm_C1, ?_⟩
  have hhalf_eq : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      if (ρ : ℂ) = (1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log (1 + α ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2))) = (1 / 2 : ℝ) * logC1 T ρ₀ := by
    unfold logC1
    rw [← tsum_mul_left]
    refine tsum_congr fun ρ => ?_
    rw [← hρ₀_eq]
    split_ifs <;> ring
  rw [hhalf_eq, ← hρ₀_eq] at hxi_le
  have hlog_link : Real.log (‖riemannZeta s₂‖ / (α * ‖deriv riemannZeta ρ₀‖)) =
      Real.log (‖Zeta23.XiPrime.xi s₂‖ / (α * ‖deriv Zeta23.XiPrime.xi ρ₀‖)) -
      Real.log (‖s₂ * (s₂ - 1) / 2‖ / ‖ρ₀ * (ρ₀ - 1) / 2‖) -
      Real.log (‖Complex.Gammaℝ s₂‖ / ‖Complex.Gammaℝ ρ₀‖) := by
    rw [hxi₂_eq, hxi'_eq, norm_mul, norm_mul, norm_mul, norm_mul]
    have hp1 : 0 < ‖ρ₀ * (ρ₀ - 1) / 2‖ := norm_pos_iff.mpr hP₁
    have hp2 : 0 < ‖s₂ * (s₂ - 1) / 2‖ := norm_pos_iff.mpr hP₂
    have hg1 : 0 < ‖Complex.Gammaℝ ρ₀‖ := norm_pos_iff.mpr hΓ₁
    have hg2 : 0 < ‖Complex.Gammaℝ s₂‖ := norm_pos_iff.mpr hΓ₂
    have hz2 : 0 < ‖riemannZeta s₂‖ := norm_pos_iff.mpr hζ₂_ne
    have hdz : 0 < ‖deriv riemannZeta ρ₀‖ := norm_pos_iff.mpr hζ'_ne
    rw [Real.log_div hz2.ne' (by positivity), Real.log_mul hα.ne' hdz.ne',
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hz2.ne', Real.log_mul hp2.ne' hg2.ne',
        Real.log_mul hα.ne' (by positivity), Real.log_mul (by positivity) hdz.ne',
        Real.log_mul hp1.ne' hg1.ne',
        Real.log_div hp2.ne' hp1.ne', Real.log_div hg2.ne' hg1.ne']
    ring
  have hΓ := log_norm_Gammaℝ_ratio_bound (σ₁ := 1 / 2) (σ₂ := 1 / 2 + α) (t := γ₀)
    le_rfl (by linarith) (by linarith) hγ_ge1
  have hP := log_norm_poly_ratio_bounds (σ₁ := 1 / 2) (σ₂ := 1 / 2 + α) (t := γ₀)
    le_rfl (by linarith) (by linarith) hγ_ge1
  have hsub_α : (1 / 2 + α) - (1 / 2 : ℝ) = α := by ring
  rw [hsub_α] at hΓ hP
  have hP_lo : -(α / γ₀ ^ 2) ≤ Real.log (‖s₂ * (s₂ - 1) / 2‖ / ‖ρ₀ * (ρ₀ - 1) / 2‖) := by
    have hp1 := hP.1
    have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [neg_div] at hp1
    simpa only [hρ₀_eq, s₂, hcast] using hp1
  have hΓ_lo : (α / 2) * Real.log (γ₀ / (2 * Real.pi)) - 10 * α / γ₀ ^ 2 ≤
      Real.log (‖Complex.Gammaℝ s₂‖ / ‖Complex.Gammaℝ ρ₀‖) := by
    have hg1 := (abs_le.mp hΓ).1
    have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [hcast] at hg1
    have hg1' : -(10 * α / γ₀ ^ 2) ≤
        Real.log (‖Complex.Gammaℝ s₂‖ / ‖Complex.Gammaℝ ρ₀‖) - (α / 2) * Real.log (γ₀ / (2 * Real.pi)) := by
      simpa only [hρ₀_eq, s₂, hcast] using hg1
    linarith
  have hlog_ge : L_T T ≤ Real.log (γ₀ / (2 * Real.pi)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hγ_ge (by positivity))
  have hpi_le : Real.pi ≤ (α / 2) * Real.log (γ₀ / (2 * Real.pi)) := by
    have h1 : (α / 2) * L_T T = Real.pi := by
      have := alpha0_mul_L_T hT_pi; linarith
    have h2 : (α / 2) * L_T T ≤ (α / 2) * Real.log (γ₀ / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    linarith
  have hxi_le' : Real.log (‖Zeta23.XiPrime.xi s₂‖ / (α * ‖deriv Zeta23.XiPrime.xi ρ₀‖)) ≤
      (1 / 2 : ℝ) * logC1 T ρ₀ := hxi_le
  have h11 : 10 * α / γ₀ ^ 2 + α / γ₀ ^ 2 = 11 * α / γ₀ ^ 2 := by ring
  linarith [hxi_le', hlog_link, hP_lo, hΓ_lo, hpi_le, h11]

/-- **Pointwise Hadamard `(*)` Power Bound on `B_2(C_0)`:**
Under `RiemannHypothesis`, for any `k > 0`, `C₀ ≥ 1`, `T ≥ 1000`, and `ρ₀ ∈ B_2 T C₀` with
`T ≤ ρ₀.im`:
`‖ζ'(ρ₀)‖^{-2k} ≤ (2π exp(1 - π))^{2k} * C₀^k * L_T^{-2k} * ‖ζ(1/2 + α₀ + i ρ₀.im)‖^{-2k}`. -/
theorem hadamard_star_pointwise_B2 (hRH : RiemannHypothesis) {k C₀ T : ℝ}
    (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hT : 1000 ≤ T)
    {ρ₀ : ℂ} (hB2 : ρ₀ ∈ B_2 T C₀) (hγ_ge : T ≤ ρ₀.im) :
    ‖deriv riemannZeta ρ₀‖ ^ (-(2 * k)) ≤
      (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) *
        ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) := by
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T T := L_T_pos hT_pi
  have hα : 0 < alpha0 T := alpha0_pos hT_pi
  have hα_le : alpha0 T ≤ 3 / 2 := alpha0_le_three_halves hT
  have hC₀_pos : 0 < C₀ := by linarith
  have hζ'_pos : 0 < ‖deriv riemannZeta ρ₀‖ := norm_pos_iff.mpr hB2.1.deriv_ne_zero
  have hζ₂_pos : 0 < ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα (by linarith))
  have hlog_star := (hadamard_star_pointwise_log hRH hT hB2.1 hγ_ge).2
  have hlogC : logC1 T ρ₀ ≤ Real.log C₀ := (C1_le_iff_logC1_le hC₀_pos).mp hB2.2
  have herr : 11 * alpha0 T / ρ₀.im ^ 2 ≤ 1 := by
    have hγsq : (1000 : ℝ) ≤ ρ₀.im ^ 2 := by nlinarith
    rw [div_le_one (by positivity)]; nlinarith
  have hlog_ratio : Real.log (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖ /
      (alpha0 T * ‖deriv riemannZeta ρ₀‖)) ≤ (1 / 2 : ℝ) * Real.log C₀ + (1 - Real.pi) := by
    linarith
  have hexp_ratio : ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖ /
      (alpha0 T * ‖deriv riemannZeta ρ₀‖) ≤ Real.sqrt C₀ * Real.exp (1 - Real.pi) := by
    have h1 := Real.exp_le_exp.mpr hlog_ratio
    rw [Real.exp_log (div_pos hζ₂_pos (mul_pos hα hζ'_pos)), Real.exp_add] at h1
    have hsqrt : Real.exp ((1 / 2 : ℝ) * Real.log C₀) = Real.sqrt C₀ := by
      rw [mul_comm, ← Real.rpow_def_of_pos hC₀_pos, Real.sqrt_eq_rpow]
    rwa [hsqrt] at h1
  have hinv_le : ‖deriv riemannZeta ρ₀‖⁻¹ ≤
      (2 * Real.pi * Real.exp (1 - Real.pi)) * Real.sqrt C₀ * (L_T T)⁻¹ *
        ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖⁻¹ := by
    have hmul := (div_le_iff₀ (mul_pos hα hζ'_pos)).mp hexp_ratio
    have h2 : ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖ /
        ‖deriv riemannZeta ρ₀‖ ≤ alpha0 T * (Real.sqrt C₀ * Real.exp (1 - Real.pi)) := by
      rw [div_le_iff₀ hζ'_pos]
      calc ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖
          ≤ Real.sqrt C₀ * Real.exp (1 - Real.pi) * (alpha0 T * ‖deriv riemannZeta ρ₀‖) := hmul
        _ = alpha0 T * (Real.sqrt C₀ * Real.exp (1 - Real.pi)) * ‖deriv riemannZeta ρ₀‖ := by ring
    have h3 : ‖deriv riemannZeta ρ₀‖⁻¹ ≤
        alpha0 T * (Real.sqrt C₀ * Real.exp (1 - Real.pi)) *
          ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hζ₂_pos, mul_comm]
      rwa [div_eq_mul_inv] at h2
    calc ‖deriv riemannZeta ρ₀‖⁻¹
        ≤ alpha0 T * (Real.sqrt C₀ * Real.exp (1 - Real.pi)) *
            ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖⁻¹ := h3
      _ = (2 * Real.pi * Real.exp (1 - Real.pi)) * Real.sqrt C₀ * (L_T T)⁻¹ *
            ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖⁻¹ := by
          unfold alpha0; rw [div_eq_mul_inv]; ring
  have hpow := Real.rpow_le_rpow (inv_nonneg.mpr hζ'_pos.le) hinv_le (by positivity : 0 ≤ 2 * k)
  rw [Real.inv_rpow hζ'_pos.le, ← Real.rpow_neg hζ'_pos.le] at hpow
  have hrhs : ((2 * Real.pi * Real.exp (1 - Real.pi)) * Real.sqrt C₀ * (L_T T)⁻¹ *
      ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖⁻¹) ^ (2 * k) =
      (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) *
        ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) := by
    rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hζ₂_pos.le),
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hLT.le),
        Real.mul_rpow (by positivity) (Real.sqrt_nonneg C₀),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hC₀_pos.le,
        show (1 / 2 : ℝ) * (2 * k) = k by ring,
        Real.inv_rpow hLT.le, ← Real.rpow_neg hLT.le,
        Real.inv_rpow hζ₂_pos.le, ← Real.rpow_neg hζ₂_pos.le]
  linarith

/-- **Master Subset-Parameterized Hadamard `(*)` Moment Bridge on `B_2(C_0)`:**
Under `RiemannHypothesis`, for ALL `k > 0`, `C₀ ≥ 1`, `T ≥ 1000`, and ANY subset `S ⊆ B_2 T C₀`:
`J_neg_subset k T S ≤ (2π exp(1 - π))^{2k} * C₀^k * L_T^{-2k} * M_hor_subset k T (alpha0 T) S`. -/
theorem J_neg_subset_le_M_hor_B2 (hRH : RiemannHypothesis) {k C₀ T : ℝ}
    (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hT : 1000 ≤ T) {S : Set ℂ} (hS : S ⊆ B_2 T C₀) :
    J_neg_subset k T S ≤
      (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) *
        M_hor_subset k T (alpha0 T) S := by
  unfold J_neg_subset M_hor_subset
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  obtain ⟨hZ, hmem⟩ := Finset.mem_filter.mp hρ
  have hγ_ge : T ≤ ρ.im := (mem_zerosFinset_iff.mp hZ).2.1.le
  have hpt := hadamard_star_pointwise_B2 hRH hk hC₀ hT (hS hmem) hγ_ge
  have hm := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg (Zeta23.zeroMult ρ))
  linarith

/-! ## 3. Exact Shifted Hadamard–Stirling Ratio & `W_delta` Transfer -/

/-- **Exact Shifted Hadamard–Stirling Ratio Identity (`s₀ → s₁`):**
Under `RiemannHypothesis`, for `T ≥ 1000`, `γ₀ ∈ [T, 2T]`, `ρ₀` with `ρ₀.im = γ₀`, `b > 0`,
and `(1 + b) * alpha0 T ≤ 3/2`:
`|log (‖ζ(s₁)‖ / ‖ζ(s₀)‖) - (H_shift T b ρ₀ - (π b / L_T) log (γ₀ / T))| ≤ 13 b α₀ / γ₀²`. -/
theorem hadamard_shift_ratio_exact (hRH : RiemannHypothesis) {T b : ℝ} (hT : 1000 ≤ T)
    (hb : 0 < b) (hsum : (1 + b) * alpha0 T ≤ 3 / 2)
    {ρ₀ : ℂ} (hγ1 : T ≤ ρ₀.im) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log ((((1 + b) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) /
          ((alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2)))) ∧
    |Real.log (‖riemannZeta (((1 / 2 + (1 + b) * alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖ /
               ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖) -
      (H_shift T b ρ₀ - (Real.pi * b / L_T T) * Real.log (ρ₀.im / T))| ≤
      13 * (b * alpha0 T) / ρ₀.im ^ 2 := by
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T T := L_T_pos hT_pi
  have hα : 0 < alpha0 T := alpha0_pos hT_pi
  have hδ : 0 < b * alpha0 T := mul_pos hb hα
  have hadd : alpha0 T + b * alpha0 T = (1 + b) * alpha0 T := by ring
  have hζ₀_ne : riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half_RH hRH hα (by linarith)
  obtain ⟨hsumm, hst⟩ := hadamard_zeta_ratio_stirling hRH (t := ρ₀.im) (α := alpha0 T)
    (δ := b * alpha0 T) (by linarith) hα.le hδ (by linarith) hζ₀_ne
  simp only [hadd] at hsumm hst
  refine ⟨hsumm, ?_⟩
  have hlog_split : Real.log (ρ₀.im / (2 * Real.pi)) = L_T T + Real.log (ρ₀.im / T) := by
    unfold L_T
    have hTpos : 0 < T := by linarith
    have hγpos : 0 < ρ₀.im := by linarith
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [hTpos.ne', Real.pi_pos.ne']
  have hmain : (b * alpha0 T / 2) * Real.log (ρ₀.im / (2 * Real.pi)) =
      Real.pi * b + (Real.pi * b / L_T T) * Real.log (ρ₀.im / T) := by
    rw [hlog_split]
    unfold alpha0
    field_simp [hLT.ne']
  have hrew : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log ((((1 + b) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) /
          ((alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2)))) -
      (b * alpha0 T / 2) * Real.log (ρ₀.im / (2 * Real.pi)) =
      H_shift T b ρ₀ - (Real.pi * b / L_T T) * Real.log (ρ₀.im / T) := by
    rw [hmain]; unfold H_shift; ring
  have hcast : (1 / 2 + alpha0 T + b * alpha0 T : ℝ) = 1 / 2 + (1 + b) * alpha0 T := by ring
  rw [hcast, hrew] at hst
  exact hst

/-- **Exact `W_delta` Vertical Shift Bound via `H_shift`:**
Under `RiemannHypothesis`, for `T ≥ 1000`, `T ≤ ρ₀.im`, `b > 0`, and `(1 + b) * alpha0 T ≤ 3/2`:
`W_delta (alpha0 T) ρ₀.im ≤ W_delta ((1 + b) * alpha0 T) ρ₀.im + H_shift T b ρ₀ + 13 b α₀ / ρ₀.im²`. -/
theorem W_delta_shift_le_H_shift (hRH : RiemannHypothesis) {T b : ℝ} (hT : 1000 ≤ T)
    (hb : 0 < b) (hsum : (1 + b) * alpha0 T ≤ 3 / 2)
    {ρ₀ : ℂ} (hγ1 : T ≤ ρ₀.im) :
    W_delta (alpha0 T) ρ₀.im ≤
      W_delta ((1 + b) * alpha0 T) ρ₀.im + H_shift T b ρ₀ + 13 * (b * alpha0 T) / ρ₀.im ^ 2 := by
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T T := L_T_pos hT_pi
  have hα : 0 < alpha0 T := alpha0_pos hT_pi
  have hζ₀ : 0 < ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα (by linarith))
  have hζ₁ : 0 < ‖riemannZeta (((1 / 2 + (1 + b) * alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH (by positivity) (by linarith))
  have hst := (abs_le.mp (hadamard_shift_ratio_exact hRH hT hb hsum hγ1).2).2
  have hlog_nn : 0 ≤ (Real.pi * b / L_T T) * Real.log (ρ₀.im / T) := by
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    exact (one_le_div (by linarith)).mpr hγ1
  have hdiff : W_delta (alpha0 T) ρ₀.im - W_delta ((1 + b) * alpha0 T) ρ₀.im =
      Real.log (‖riemannZeta (((1 / 2 + (1 + b) * alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖ /
                ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖) := by
    rw [W_delta_eq_neg_log, W_delta_eq_neg_log, Real.log_div hζ₁.ne' hζ₀.ne']
    ring
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `five_le_L_T`, `alpha0_le_three_halves`, and `J_neg_subset_le_M_hor_B2`
instantiate cleanly at `T = 1000, k = 1, C₀ = 2`. -/
example (hRH : RiemannHypothesis) :
    5 ≤ L_T 1000 ∧ alpha0 1000 ≤ 3 / 2 ∧
    J_neg_subset 1 1000 (B_2 1000 2) ≤
      (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * (1 : ℝ)) * (2 : ℝ) ^ (1 : ℝ) *
        (L_T 1000) ^ (-(2 * (1 : ℝ))) * M_hor_subset 1 1000 (alpha0 1000) (B_2 1000 2) :=
  ⟨five_le_L_T le_rfl, alpha0_le_three_halves le_rfl,
   J_neg_subset_le_M_hor_B2 hRH one_pos (by norm_num) le_rfl subset_rfl⟩

end MultiscaleBulk.Bulk
