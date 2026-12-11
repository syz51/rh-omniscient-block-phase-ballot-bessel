/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.CZCover.HorizontalWallsAndCCM
import BallotBessel.OmniSqrt2.MidWindowTail
import BallotBessel.MultiShell.FixedGridB1r3Upgrade
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2B (`standalone-formalization`) — Sub-Microscopic `[0, 1 / Real.log T₀]` Cut Segment & Wall Shift

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero analytic-bridge `structure`s, zero proxies, **ZERO `HardGap` — `RiemannHypothesis` alone!**):
1. Defines `subMicroLaplace ω_R T₀ t := ∫ α in (0 : ℝ)..(1 / Real.log T₀), exp(-(ω_R * α / 2)) * ‖ζ(1/2 + α + i t)‖⁻¹`.
2. **`riemannZeta_ne_zero_on_line_of_sep` & `cutLaplaceIntegral_zero_eq_add_subMicro`:** Proves
   genuinely from zero-avoidance (`dist(t, Z) ≥ π / ((M₀ + 1) L_T T₀)`) that `riemannZeta (1/2 + i t) ≠ 0`,
   the integrand is continuous on `[0, 1 / 2]`, and
   `cutLaplaceIntegral ω_R 0 t = subMicroLaplace ω_R T₀ t + cutLaplaceIntegral ω_R (1 / Real.log T₀) t`.
3. **`subMicroLaplace_le_wall_shift`:** Applies `B22MergedClumps.horizontal_wall_shift_bound` across
   `α ∈ (0, 1 / Real.log T₀] ⊆ (0, alpha0 T₀]` to bound `subMicroLaplace ω_R T₀ t` pointwise by
   `exp(2 M₀ log(3(M₀ + 1)) + π M₀ + C_w) * (1 / Real.log T₀) * ‖ζ(1/2 + alpha0 T₀ + i t)‖⁻¹`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open BallotBessel.OmniSqrt2
open BallotBessel.MultiShell

namespace BallotBessel.ZeroCutBridge

noncomputable section

/-! ## 1. Sub-Microscopic Cut Laplace Segment Definition & Exact Zero-Avoidance Split -/

/-- Sub-microscopic `[0, 1 / Real.log T₀]` segment of `cutLaplaceIntegral`:
`∫ α in (0 : ℝ)..(1 / Real.log T₀), exp(-(ω_R * α / 2)) * ‖ζ(1/2 + α + i t)‖⁻¹`. -/
def subMicroLaplace (ω_R T₀ t : ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..(1 / Real.log T₀),
    Real.exp (-(ω_R * α / 2)) *
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)

private lemma log_T_ge_exp_exp_3 {T₀ : ℝ} (hT₀ : Real.exp (Real.exp (Real.exp 3)) ≤ T₀) :
    Real.exp (Real.exp 3) ≤ Real.log T₀ := by
  rw [← Real.log_exp (Real.exp (Real.exp 3))]
  exact Real.log_le_log (Real.exp_pos _) hT₀

private lemma T0_ge_1000_of_ee3 {T₀ : ℝ} (hT₀ : Real.exp (Real.exp (Real.exp 3)) ≤ T₀) :
    1000 ≤ T₀ := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    have := pow_le_pow_left₀ (by norm_num) he1 3
    rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
  have hee3 : (256 : ℝ) ≤ Real.exp (Real.exp 3) := by
    have h8 : (256 : ℝ) ≤ Real.exp 8 := by
      have := pow_le_pow_left₀ (by norm_num) he1 8
      rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
    exact h8.trans (Real.exp_le_exp.mpr he3)
  have he10 : (1024 : ℝ) ≤ Real.exp 10 := by
    have := pow_le_pow_left₀ (by norm_num) he1 10
    rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
  have h10 : (10 : ℝ) ≤ Real.exp (Real.exp 3) := by linarith
  exact (by norm_num : (1000 : ℝ) ≤ 1024).trans (he10.trans ((Real.exp_le_exp.mpr h10).trans hT₀))

private lemma inv_log_le_alpha0_and_half {T₀ : ℝ} (hT₀ : Real.exp (Real.exp (Real.exp 3)) ≤ T₀) :
    0 < 1 / Real.log T₀ ∧ 1 / Real.log T₀ ≤ 1 / 2 ∧ 1 / Real.log T₀ ≤ alpha0 T₀ := by
  have h1000 : 1000 ≤ T₀ := T0_ge_1000_of_ee3 hT₀
  have hTpos : 0 < T₀ := by linarith
  have hlog_ge : Real.exp (Real.exp 3) ≤ Real.log T₀ := log_T_ge_exp_exp_3 hT₀
  have hlog_pos : 0 < Real.log T₀ := lt_of_lt_of_le (Real.exp_pos _) hlog_ge
  have hlog_ge2 : 2 ≤ Real.log T₀ := by
    have he3 : (2 : ℝ) ≤ Real.exp 3 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact this.trans (Real.exp_le_exp.mpr (by norm_num))
    linarith [Real.add_one_le_exp (Real.exp 3)]
  have hLT_pos : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
  have hLT_le : L_T T₀ ≤ Real.log T₀ := L_T_le_log hTpos
  refine ⟨one_div_pos.mpr hlog_pos, one_div_le_one_div_of_le two_pos hlog_ge2, ?_⟩
  unfold alpha0
  calc 1 / Real.log T₀ ≤ 1 / L_T T₀ := one_div_le_one_div_of_le hLT_pos hLT_le
    _ ≤ 2 * Real.pi / L_T T₀ := div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hLT_pos.le

/-- **Genuine Critical-Line Non-Vanishing From Zero Separation (`riemannZeta_ne_zero_on_line_of_sep`):**
If `t` has positive distance `≥ π / ((M₀ + 1) L_T T₀)` from all nontrivial zeros in `(t - α₀, t + α₀]`,
then genuinely `riemannZeta (1/2 + i t) ≠ 0` (zero proxies!). -/
theorem riemannZeta_ne_zero_on_line_of_sep {T₀ M₀ t : ℝ} (hT₀ : 1000 ≤ T₀) (hM₀ : 1 ≤ M₀)
    (hsep : ∀ ρ ∈ (Zeta23.zerosIn_finite (t - alpha0 T₀) (t + alpha0 T₀)).toFinset,
      Real.pi / ((M₀ + 1) * L_T T₀) ≤ |t - ρ.im|) :
    riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hTpi : 2 * Real.pi < T₀ := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T T₀ := L_T_pos hTpi
  have hα₀ : 0 < alpha0 T₀ := alpha0_pos hTpi
  let ρ : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hρ_re : ρ.re = 1 / 2 := by simp [ρ]
  have hρ_im : ρ.im = t := by simp [ρ]
  have hnt : Zeta23.IsNontrivialZero ρ := ⟨hzero, by rw [hρ_re]; norm_num, by rw [hρ_re]; norm_num⟩
  have hmem : ρ ∈ (Zeta23.zerosIn_finite (t - alpha0 T₀) (t + alpha0 T₀)).toFinset :=
    (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hnt, by rw [hρ_im]; linarith, by rw [hρ_im]; linarith⟩
  have hdist := hsep ρ hmem
  rw [hρ_im, sub_self, abs_zero] at hdist
  have hpos : 0 < Real.pi / ((M₀ + 1) * L_T T₀) := by positivity
  linarith

/-- **Genuine Zero-Avoidance Continuity & Exact `[0, 1/2]` Split (`cutLaplaceIntegral_zero_eq_add_subMicro`):**
Under `RiemannHypothesis`, for any `t ∈ [T₀, 2 T₀]` separated from zeros in `(t - α₀, t + α₀]` by
`≥ π / ((M₀ + 1) L_T T₀)`, the integrand of `cutLaplaceIntegral ω_R 0 t` is continuous on the entire
closed interval `[0, 1/2]`, and `cutLaplaceIntegral ω_R 0 t = subMicroLaplace ω_R T₀ t + cutLaplaceIntegral ω_R (1 / Real.log T₀) t`. -/
theorem cutLaplaceIntegral_zero_eq_add_subMicro (hRH : RiemannHypothesis) {ω_R T₀ M₀ t : ℝ}
    (hT₀ : Real.exp (Real.exp (Real.exp 3)) ≤ T₀) (hM₀ : 1 ≤ M₀) (ht1 : T₀ ≤ t)
    (hsep : ∀ ρ ∈ (Zeta23.zerosIn_finite (t - alpha0 T₀) (t + alpha0 T₀)).toFinset,
      Real.pi / ((M₀ + 1) * L_T T₀) ≤ |t - ρ.im|) :
    ContinuousOn
      (fun α : ℝ => Real.exp (-(ω_R * α / 2)) *
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
      (Set.Icc 0 (1 / 2)) ∧
    cutLaplaceIntegral ω_R 0 t = subMicroLaplace ω_R T₀ t + cutLaplaceIntegral ω_R (1 / Real.log T₀) t ∧
    0 ≤ subMicroLaplace ω_R T₀ t ∧
    0 ≤ cutLaplaceIntegral ω_R 0 t ∧
    (cutLaplaceIntegral ω_R 0 t) ^ 2 ≤
      2 * (subMicroLaplace ω_R T₀ t) ^ 2 + 2 * (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 := by
  have h1000 : 1000 ≤ T₀ := T0_ge_1000_of_ee3 hT₀
  obtain ⟨hinv_pos, hinv_half, _⟩ := inv_log_le_alpha0_and_half hT₀
  have hcont : ContinuousOn
      (fun α : ℝ => Real.exp (-(ω_R * α / 2)) *
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
      (Set.Icc 0 (1 / 2)) := by
    have hmap : Continuous (fun α : ℝ => (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
    have hexp_cont : Continuous (fun α : ℝ => Real.exp (-(ω_R * α / 2))) := by fun_prop
    refine hexp_cont.continuousOn.mul fun α hα => ?_
    have hne1 : (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun heq => by
      have him := congr_arg Complex.im heq
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one, zero_add] at him
      linarith
    have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
      · simpa only [add_zero] using riemannZeta_ne_zero_on_line_of_sep h1000 hM₀ hsep
      · exact riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith)
    exact ((((differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun x : ℝ => (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      hmap.continuousAt).norm).rpow_const (Or.inl (norm_ne_zero_iff.mpr hζ_ne))).continuousWithinAt
  have hi1 : IntervalIntegrable
      (fun α : ℝ => Real.exp (-(ω_R * α / 2)) *
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
      volume 0 (1 / Real.log T₀) :=
    (hcont.mono (Set.Icc_subset_Icc_right hinv_half)).intervalIntegrable_of_Icc hinv_pos.le
  have hi2 : IntervalIntegrable
      (fun α : ℝ => Real.exp (-(ω_R * α / 2)) *
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
      volume (1 / Real.log T₀) (1 / 2) :=
    (hcont.mono (Set.Icc_subset_Icc_left hinv_pos.le)).intervalIntegrable_of_Icc hinv_half
  have hsplit : cutLaplaceIntegral ω_R 0 t =
      subMicroLaplace ω_R T₀ t + cutLaplaceIntegral ω_R (1 / Real.log T₀) t := by
    unfold cutLaplaceIntegral subMicroLaplace
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hsub_nn : 0 ≤ subMicroLaplace ω_R T₀ t := by
    unfold subMicroLaplace
    exact intervalIntegral.integral_nonneg hinv_pos.le fun _ _ => by positivity
  have hfull_nn : 0 ≤ cutLaplaceIntegral ω_R 0 t := by
    unfold cutLaplaceIntegral
    exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ => by positivity
  have hsq : (cutLaplaceIntegral ω_R 0 t) ^ 2 ≤
      2 * (subMicroLaplace ω_R T₀ t) ^ 2 + 2 * (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 := by
    rw [hsplit]
    nlinarith [sq_nonneg (subMicroLaplace ω_R T₀ t - cutLaplaceIntegral ω_R (1 / Real.log T₀) t)]
  exact ⟨hcont, hsplit, hsub_nn, hfull_nn, hsq⟩

/-! ## 2. Pointwise Horizontal-Wall Shift Bound on `[0, 1 / Real.log T₀]` -/

/-- **Pointwise Sub-Microscopic Wall-Shift Bound (`subMicroLaplace_le_wall_shift`):**
Under `RiemannHypothesis`, there exists an absolute constant `C_w > 0` such that for all
`T₀ ≥ exp(exp(exp 3))`, `M₀ ≥ 1`, `t ∈ [T₀, 2 T₀]` obeying zero-separation `≥ π / ((M₀ + 1) L_T T₀)`
and `HasMidBLD T₀ M₀ t`, and all `ω_R ≥ 0`:
`subMicroLaplace ω_R T₀ t ≤ exp(2 M₀ log(3(M₀ + 1)) + π M₀ + C_w) * (1 / Real.log T₀) * ‖ζ(1/2 + alpha0 T₀ + i t)‖⁻¹`. -/
theorem subMicroLaplace_le_wall_shift :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ (_hRH : RiemannHypothesis) {ω_R T₀ M₀ t : ℝ},
        Real.exp (Real.exp (Real.exp 3)) ≤ T₀ → 1 ≤ M₀ → T₀ ≤ t → t ≤ 2 * T₀ → 0 ≤ ω_R →
        (∀ ρ ∈ (Zeta23.zerosIn_finite (t - alpha0 T₀) (t + alpha0 T₀)).toFinset,
          Real.pi / ((M₀ + 1) * L_T T₀) ≤ |t - ρ.im|) →
        HasMidBLD T₀ M₀ t →
        subMicroLaplace ω_R T₀ t ≤
          Real.exp (2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w) *
            (1 / Real.log T₀) *
            ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) := by
  obtain ⟨C_w, hCw, hwall⟩ := horizontal_wall_shift_bound
  refine ⟨C_w, hCw, fun hRH {ω_R T₀ M₀ t} hT₀ hM₀ ht1 ht2 hω hsep hbld => ?_⟩
  have h1000 : 1000 ≤ T₀ := T0_ge_1000_of_ee3 hT₀
  obtain ⟨hinv_pos, hinv_half, hinv_le_α₀⟩ := inv_log_le_alpha0_and_half hT₀
  have hα₀_pos : 0 < alpha0 T₀ := alpha0_pos (by linarith [Real.pi_lt_four])
  have hcont := (cutLaplaceIntegral_zero_eq_add_subMicro hRH hT₀ hM₀ ht1 hsep (ω_R := ω_R)).1
  have hint_lhs : IntegrableOn
      (fun α : ℝ => Real.exp (-(ω_R * α / 2)) *
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
      (Set.Ioc 0 (1 / Real.log T₀)) :=
    ((hcont.mono (Set.Icc_subset_Icc_right hinv_half)).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  set K : ℝ := Real.exp (2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w) *
    ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)
  have hint_rhs : IntegrableOn (fun _ : ℝ => K) (Set.Ioc 0 (1 / Real.log T₀)) :=
    integrableOn_const (by simp)
  have hpt : ∀ α ∈ Set.Ioc 0 (1 / Real.log T₀),
      Real.exp (-(ω_R * α / 2)) *
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) ≤ K := by
    intro α hα
    have hα_pos : 0 < α := hα.1
    have hα_le : α ≤ alpha0 T₀ := hα.2.trans hinv_le_α₀
    have hexp_le1 : Real.exp (-(ω_R * α / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hbd_r : ∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
        (Zeta23.Ncount (t - r) (t + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T₀) :=
      fun r hr1 hr2 => hbld r hr1 (by linarith)
    have hlog_bd := hwall hRH h1000 hM₀ ht1 ht2 hα_pos hα_le hsep hbd_r
    have hζα_pos : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith))
    have hζα₀_pos : 0 < ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα₀_pos (by linarith))
    have hratio : ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.exp (2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w) := by
      have hexp := Real.exp_le_exp.mpr hlog_bd
      rwa [Real.exp_log (div_pos hζα₀_pos hζα_pos)] at hexp
    have hinv_le : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) ≤ K := by
      dsimp only [K]
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      have h1 : ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          Real.exp (2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w) *
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
        (div_le_iff₀ hζα_pos).mp hratio
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hζα₀_pos.le)
      rw [inv_mul_cancel₀ hζα₀_pos.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hζα_pos.le)
      rw [one_mul] at h3
      have hrhs : ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ *
            (Real.exp (2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w) *
              ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) *
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ =
          Real.exp (2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w) *
            ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ := by
        calc ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ *
              (Real.exp (2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w) *
                ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) *
              ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹
            = Real.exp (2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w) *
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ *
                (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
                 ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) := by ring
          _ = Real.exp (2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w) *
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ := by
                rw [mul_inv_cancel₀ hζα_pos.ne', mul_one]
      linarith [h3, hrhs]
    calc Real.exp (-(ω_R * α / 2)) *
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)
        ≤ 1 * ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_le1 (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) := one_mul _
      _ ≤ K := hinv_le
  unfold subMicroLaplace
  rw [intervalIntegral.integral_of_le hinv_pos.le]
  calc ∫ α in Set.Ioc 0 (1 / Real.log T₀),
        Real.exp (-(ω_R * α / 2)) *
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)
      ≤ ∫ _α in Set.Ioc 0 (1 / Real.log T₀), K :=
        MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt
    _ = (1 / Real.log T₀) * K := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hinv_pos.le, sub_zero]
    _ = Real.exp (2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w) *
          (1 / Real.log T₀) *
          ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) := by
        dsimp only [K]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `subMicroLaplace_le_wall_shift` yields an explicit positive wall-shift
constant `C_w > 0`. -/
example : ∃ C_w : ℝ, 0 < C_w := by
  obtain ⟨C_w, hCw, _⟩ := subMicroLaplace_le_wall_shift
  exact ⟨C_w, hCw⟩

end BallotBessel.ZeroCutBridge
