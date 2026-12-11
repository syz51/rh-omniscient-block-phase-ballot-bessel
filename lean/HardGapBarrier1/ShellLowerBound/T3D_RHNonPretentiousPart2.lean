/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib
import FormalMath.Zeta23.FromPNTPlus.StrongPNTPrefix
import FormalMath.Zeta23.RvM.ZetaGrowth
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart1

set_option autoImplicit false

/-!
# Track 3D — RH Littlewood `|log ζ|` and `|ζ'/ζ|` Bounds (`T3D_RHNonPretentiousPart2`)

Pure-Mathlib proof (assuming only `RiemannHypothesis`, zero `sorry`, zero custom axioms) of:
1. `rh_zeta_logderiv_bound`: under `RiemannHypothesis`,
   `‖ζ'/ζ(σ + τ * I)‖ ≤ 4000 * Real.log (15 * (|τ| + 2))` for `3/4 ≤ σ ≤ 2`, `4 ≤ |τ|`
   (reused directly in MR16 Lemma 11),
2. `rh_log_zeta_littlewood`: under `RiemannHypothesis`,
   `|Real.log ‖riemannZeta (σ + τ * I)‖| ≤ 7000 * Real.log (Real.log (Real.log (|τ| + 16))) + 50000`
   for `1 ≤ σ ≤ 2`, `4 ≤ |τ|`.
-/

namespace HardGapBarrier1.ShellLowerBound

open Complex Real Filter Topology

/-- Under `RiemannHypothesis`, `ζ(s) ≠ 0` whenever `Re s > 1/2` and `s ≠ 1`. -/
lemma rh_zeta_ne_zero_of_half_lt_re (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro h0
  have hntriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re ≤ 0 := by simp; linarith
    linarith
  have := hRH s h0 hntriv hs1
  linarith

/-- Under `RiemannHypothesis`, on the disk centered at `3/2 + τ * I` (`|τ| ≥ 4`), construct the
analytic logarithm `J` of `ζ(s_c + w) / ζ(s_c)` with Borel–Carathéodory bounds on `J` and `deriv J`,
and exact identification `J w = zetaLogSeries (s_c + w) - zetaLogSeries s_c` on `ball 0 (1/2)`. -/
lemma rh_disk_log_package (hRH : RiemannHypothesis) {τ : ℝ} (hτ : 4 ≤ |τ|) :
    let s_c : ℂ := (3 / 2 : ℝ) + (τ : ℂ) * I
    ∃ J : ℂ → ℂ,
      AnalyticOnNhd ℂ J (Metric.ball 0 (9 / 10)) ∧
      J 0 = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (9 / 10),
        Real.log ‖riemannZeta (s_c + w)‖ - Real.log ‖riemannZeta s_c‖ = (J w).re) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
        J w = zetaLogSeries (s_c + w) - zetaLogSeries s_c) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) (3 / 4),
        ‖J w‖ ≤ 10 * Real.log (15 * (|τ| + 2))) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) (3 / 4),
        ‖deriv riemannZeta (s_c + w) / riemannZeta (s_c + w)‖ ≤
          4000 * Real.log (15 * (|τ| + 2))) := by
  intro s_c
  set B : ℂ → ℂ := fun w => riemannZeta (s_c + w)
  have hre_ge : ∀ w ∈ Metric.closedBall (0 : ℂ) (9 / 10), (3 / 5 : ℝ) ≤ (s_c + w).re := by
    intro w hw
    have hw_norm : ‖w‖ ≤ 9 / 10 := by simpa [Metric.mem_closedBall] using hw
    have hw_re : |w.re| ≤ 9 / 10 := (Complex.abs_re_le_norm w).trans hw_norm
    simp only [s_c, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
    linarith [(abs_le.mp hw_re).1]
  have him_ge : ∀ w ∈ Metric.closedBall (0 : ℂ) (9 / 10), 1 ≤ |(s_c + w).im| ∧ |(s_c + w).im| ≤ |τ| + 1 := by
    intro w hw
    have hw_norm : ‖w‖ ≤ 9 / 10 := by simpa [Metric.mem_closedBall] using hw
    have hw_im : |w.im| ≤ 9 / 10 := (Complex.abs_im_le_norm w).trans hw_norm
    have him : (s_c + w).im = τ + w.im := by simp [s_c]
    rw [him]
    constructor
    · have h1 := abs_sub_abs_le_abs_add τ w.im
      linarith
    · exact (abs_add_le τ w.im).trans (by linarith)
  have hne1 : ∀ w ∈ Metric.closedBall (0 : ℂ) (9 / 10), s_c + w ≠ 1 := by
    intro w hw h1
    have := (him_ge w hw).1
    rw [h1] at this; norm_num at this
  have hB_ana : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) (9 / 10)) := by
    have htr : AnalyticOnNhd ℂ (fun w : ℂ => s_c + w) (Metric.closedBall 0 (9 / 10)) :=
      analyticOnNhd_const.add analyticOnNhd_id
    have hζ : AnalyticOnNhd ℂ riemannZeta ((fun w : ℂ => s_c + w) '' Metric.closedBall 0 (9 / 10)) :=
      Zeta23.RvM.analyticOnNhd_riemannZeta (by
        rintro ⟨w, hw, h1⟩; exact hne1 w hw h1)
    exact hζ.comp htr (Set.mapsTo_image _ _)
  have hB_nz : ∀ w ∈ Metric.closedBall (0 : ℂ) (9 / 10), B w ≠ 0 := fun w hw =>
    rh_zeta_ne_zero_of_half_lt_re hRH (by linarith [hre_ge w hw]) (hne1 w hw)
  obtain ⟨J, hJ_ana, hJ0, hJ_deriv, hJ_re⟩ :=
    LogOfAnalyticFunction (r := 4 / 5) (R := 9 / 10) (by norm_num) (by norm_num) hB_ana hB_nz
  have hsc_bnd := zeta_bounds_three_halves τ
  set M : ℝ := Real.log (15 * (|τ| + 2))
  have hM_pos : 0 < M := Real.log_pos (by linarith)
  have hJ_re_le : ∀ w ∈ Metric.ball (0 : ℂ) (9 / 10), (J w).re ≤ M := by
    intro w hw
    have hw_cl : w ∈ Metric.closedBall (0 : ℂ) (9 / 10) := Metric.ball_subset_closedBall hw
    rw [← hJ_re w hw]
    have hlin := Zeta23.RvM.riemannZeta_linear_growth
      (δ := 3 / 5) (by norm_num) (hre_ge w hw_cl) (him_ge w hw_cl).1
    have hnorm_le : ‖B w‖ ≤ 5 * (|τ| + 2) := by
      dsimp only [B]
      calc ‖riemannZeta (s_c + w)‖ ≤ (5 / 2 + (3 / 5 : ℝ)⁻¹) * |(s_c + w).im| := hlin
        _ ≤ 5 * (|τ| + 1) := by nlinarith [(him_ge w hw_cl).2]
        _ ≤ 5 * (|τ| + 2) := by linarith
    have hBw_pos : 0 < ‖B w‖ := norm_pos_iff.mpr (hB_nz w hw_cl)
    have hlog1 : Real.log ‖B w‖ ≤ Real.log (5 * (|τ| + 2)) := Real.log_le_log hBw_pos hnorm_le
    have hlog0 : Real.log (1 / 3 : ℝ) ≤ Real.log ‖B 0‖ := by
      apply Real.log_le_log (by norm_num)
      have hB0 : B 0 = riemannZeta s_c := by simp [B]
      rw [hB0]; exact hsc_bnd.2.1
    have hsub : Real.log (5 * (|τ| + 2)) - Real.log (1 / 3 : ℝ) = M := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      dsimp only [M]; congr 1; ring
    linarith
  have hJ_eq_L : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), J w = zetaLogSeries (s_c + w) - zetaLogSeries s_c := by
    set g : ℂ → ℂ := fun w => zetaLogSeries (s_c + w) - zetaLogSeries s_c
    have hJ_d : DifferentiableOn ℂ J (Metric.ball 0 (1 / 2)) :=
      (hJ_ana.mono (Metric.ball_subset_ball (by norm_num))).differentiableOn
    have hg_d : DifferentiableOn ℂ g (Metric.ball 0 (1 / 2)) := by
      have hmaps : Set.MapsTo (fun w : ℂ => s_c + w) (Metric.ball 0 (1 / 2)) {s : ℂ | 1 < s.re} := by
        intro w hw
        have hw_re : |w.re| < 1 / 2 := (Complex.abs_re_le_norm w).trans_lt (by simpa [Metric.mem_ball] using hw)
        show 1 < (s_c + w).re
        simp only [s_c, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        linarith [(abs_lt.mp hw_re).1]
      exact (differentiableOn_zetaLogSeries.comp ((differentiable_const s_c).add differentiable_id).differentiableOn hmaps).sub_const _
    have hexp : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), Complex.exp (J w) = Complex.exp (g w) := by
      set H : ℂ → ℂ := fun w => Complex.exp (J w) / B w
      have hH_deriv : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), HasDerivAt H 0 w := by
        intro w hw
        have hw45 : w ∈ Metric.closedBall (0 : ℂ) (4 / 5) := by
          rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hw; linarith
        have hw910 : w ∈ Metric.ball (0 : ℂ) (9 / 10) := Metric.ball_subset_ball (by norm_num) hw
        have hJd : HasDerivAt J (deriv B w / B w) w := by
          rw [← hJ_deriv w hw45]
          exact (hJ_ana w hw910).differentiableAt.hasDerivAt
        have hBd : HasDerivAt B (deriv B w) w :=
          (hB_ana w (Metric.ball_subset_closedBall hw910)).differentiableAt.hasDerivAt
        have hBnz : B w ≠ 0 := hB_nz w (Metric.ball_subset_closedBall hw910)
        have hnum : HasDerivAt H
            ((Complex.exp (J w) * (deriv B w / B w) * B w - Complex.exp (J w) * deriv B w) / B w ^ 2) w :=
          ((Complex.hasDerivAt_exp (J w)).comp w hJd).div hBd hBnz
        have hzero : (Complex.exp (J w) * (deriv B w / B w) * B w - Complex.exp (J w) * deriv B w) / B w ^ 2 = 0 := by
          rw [mul_assoc, div_mul_cancel₀ _ hBnz, sub_self, zero_div]
        rwa [hzero] at hnum
      have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 (1 / 2)) :=
        fun w hw => (hH_deriv w hw).differentiableAt.differentiableWithinAt
      have hH_const : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), H w = H 0 := fun w hw =>
        Convex.is_const_of_fderivWithin_eq_zero (convex_ball 0 (1 / 2)) hH_diff (fun z hz => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, (hH_deriv z hz).hasFDerivAt.fderiv]
          exact ContinuousLinearMap.toSpanSingleton_zero ℂ) hw (Metric.mem_ball_self (by norm_num))
      intro w hw
      have hhc := hH_const w hw
      have hw_re : 1 < (s_c + w).re := by
        have hr : |w.re| < 1 / 2 := (Complex.abs_re_le_norm w).trans_lt (by simpa [Metric.mem_ball] using hw)
        simp only [s_c, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        linarith [(abs_lt.mp hr).1]
      have hsc_re : 1 < s_c.re := by simp [s_c]; norm_num
      have hBnz : B w ≠ 0 := hB_nz w (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hw))
      have hJE : Complex.exp (J w) = B w / B 0 := by
        dsimp only [H] at hhc
        rw [hJ0, Complex.exp_zero] at hhc
        rw [div_eq_iff hBnz] at hhc
        rw [hhc]; ring
      rw [hJE]
      dsimp only [B, g]
      rw [Complex.exp_sub, exp_zetaLogSeries hw_re, exp_zetaLogSeries hsc_re, add_zero]
    exact eq_on_ball_of_exp_eq (by norm_num) hJ_d hg_d hexp (by simp [hJ0])
  refine ⟨J, hJ_ana, hJ0, fun w hw => by simpa [B] using hJ_re w hw, hJ_eq_L, ?_, ?_⟩
  · intro w hw
    have hbc := borelCaratheodory' (M := M) (r := 3 / 4) (R := 9 / 10)
      hM_pos (by norm_num) (by norm_num) hJ_ana.analyticOn hJ0 hJ_re_le hw
    calc ‖J w‖ ≤ (2 * M * (3 / 4)) / (9 / 10 - 3 / 4) := hbc
      _ = 10 * M := by ring
  · intro w hw
    have hw45 : w ∈ Metric.closedBall (0 : ℂ) (4 / 5) :=
      Metric.closedBall_subset_closedBall (by norm_num) hw
    have hbc := BorelCaratheodoryDeriv (M := M) (r := 3 / 4) (R := 9 / 10)
      hM_pos (by norm_num) (by norm_num) hJ_ana.analyticOn hJ0 hJ_re_le hw
    have hderB : deriv B w = deriv riemannZeta (s_c + w) := by
      have h1 : HasDerivAt (fun z => s_c + z) 1 w := (hasDerivAt_id w).const_add s_c
      have h2 : HasDerivAt riemannZeta (deriv riemannZeta (s_c + w)) (s_c + w) :=
        (differentiableAt_riemannZeta (hne1 w (Metric.closedBall_subset_closedBall (by norm_num) hw))).hasDerivAt
      have hcomp := h2.comp w h1
      change deriv (riemannZeta ∘ fun z => s_c + z) w = deriv riemannZeta (s_c + w)
      simpa using hcomp.deriv
    rw [← hderB, ← hJ_deriv w hw45]
    calc ‖deriv J w‖ ≤ 16 * M * (9 / 10) ^ 2 / (9 / 10 - 3 / 4) ^ 3 := hbc
      _ = 3840 * M := by ring
      _ ≤ 4000 * M := by linarith

/-- **RH logarithmic derivative bound on `Re s ≥ 3/4`, `|Im s| ≥ 4`** (reused in MR16 Lemma 11). -/
theorem rh_zeta_logderiv_bound (hRH : RiemannHypothesis) {σ τ : ℝ}
    (hσ1 : 3 / 4 ≤ σ) (hσ2 : σ ≤ 2) (hτ : 4 ≤ |τ|) :
    ‖deriv riemannZeta ((σ : ℂ) + (τ : ℂ) * I) / riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      4000 * Real.log (15 * (|τ| + 2)) := by
  obtain ⟨_, _, _, _, _, _, hder⟩ := rh_disk_log_package hRH hτ
  set w : ℂ := ((σ - 3 / 2 : ℝ) : ℂ)
  have hw : w ∈ Metric.closedBall (0 : ℂ) (3 / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsum : ((3 / 2 : ℝ) + (τ : ℂ) * I) + w = (σ : ℂ) + (τ : ℂ) * I := by
    dsimp only [w]; push_cast; ring
  have h := hder w hw
  rwa [hsum] at h

/-- **Littlewood's RH `|log ‖ζ(σ + iτ)‖|` bound** for `σ ∈ [1, 2]` and `|τ| ≥ 4`. -/
theorem rh_log_zeta_littlewood (hRH : RiemannHypothesis) {σ τ : ℝ}
    (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2) (hτ : 4 ≤ |τ|) :
    |Real.log ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖| ≤
      7000 * Real.log (Real.log (Real.log (|τ| + 16))) + 50000 := by
  set s_c : ℂ := (3 / 2 : ℝ) + (τ : ℂ) * I
  obtain ⟨J, hJ_ana, _, hJ_re, hJ_eqL, hJ_bc, _⟩ := rh_disk_log_package hRH hτ
  set w₀ : ℂ := ((σ - 3 / 2 : ℝ) : ℂ)
  have hw₀_norm : ‖w₀‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hw₀_sum : s_c + w₀ = (σ : ℂ) + (τ : ℂ) * I := by dsimp only [s_c, w₀]; push_cast; ring
  have hsc_bnd := zeta_bounds_three_halves τ
  have hlog_sc : |Real.log ‖riemannZeta s_c‖| ≤ Real.log 3 := by
    rw [abs_le]
    have hpos : 0 < ‖riemannZeta s_c‖ := lt_of_lt_of_le (by norm_num) hsc_bnd.2.1
    constructor
    · have := Real.log_le_log (by norm_num) hsc_bnd.2.1
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at this; exact this
    · exact Real.log_le_log hpos hsc_bnd.2.2
  set L1 : ℝ := Real.log (|τ| + 16)
  have hL1_gt2 : 2 < L1 := by
    have he2 : Real.exp 2 < |τ| + 16 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  set L2 : ℝ := Real.log L1
  have hL2_gt : 1 / 2 < L2 := by
    have h1 : Real.log 2 < L2 := Real.log_lt_log (by norm_num) hL1_gt2
    linarith [Real.log_two_gt_d9]
  have hL2_pos : 0 < L2 := by linarith
  set L3 : ℝ := Real.log L2
  set δ : ℝ := 1 / (12 * L2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 6 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set r₁ : ℝ := 1 / 2 - δ
  have hr₁_def : r₁ = 1 / 2 - δ := rfl
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₁_ge : 1 / 3 ≤ r₁ := by linarith
  have hr₁_lt : r₁ < 1 / 2 := by linarith
  set M₁ : ℝ := Real.log (24 * L2) + Real.log 3
  have hM₁_ge1 : 1 ≤ M₁ := by
    dsimp only [M₁]
    have h24 : Real.exp 1 ≤ 24 * L2 := by linarith [Real.exp_one_lt_d9]
    have hlog24 : 1 ≤ Real.log (24 * L2) := by
      have := Real.log_le_log (Real.exp_pos 1) h24; rwa [Real.log_exp] at this
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  have hM₁_pos : 0 < M₁ := by linarith
  have hJ_inner : ∀ w : ℂ, ‖w‖ ≤ r₁ → ‖J w‖ ≤ M₁ := by
    intro w hw
    have hw_half : w ∈ Metric.ball (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    rw [hJ_eqL w hw_half]
    have hre_ge : 1 + δ ≤ (s_c + w).re := by
      have hw_re : |w.re| ≤ r₁ := (Complex.abs_re_le_norm w).trans hw
      simp only [s_c, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      linarith [(abs_le.mp hw_re).1]
    have hre_le : (s_c + w).re ≤ 2 := by
      have hw_re : |w.re| ≤ r₁ := (Complex.abs_re_le_norm w).trans hw
      simp only [s_c, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      linarith [(abs_le.mp hw_re).2]
    have hL_w := norm_zetaLogSeries_le (s := s_c + w) (by linarith)
    have hlog_w : Real.log (s_c + w).re - Real.log ((s_c + w).re - 1) ≤ Real.log (24 * L2) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      apply Real.log_le_log (div_pos (by linarith) (by linarith))
      calc (s_c + w).re / ((s_c + w).re - 1)
          ≤ 2 / δ := div_le_div₀ (by norm_num) hre_le hδ_pos (by linarith)
        _ = 24 * L2 := by dsimp only [δ]; field_simp [hL2_pos.ne']; ring
    calc ‖zetaLogSeries (s_c + w) - zetaLogSeries s_c‖
        ≤ ‖zetaLogSeries (s_c + w)‖ + ‖zetaLogSeries s_c‖ := norm_sub_le _ _
      _ ≤ Real.log (24 * L2) + Real.log 3 := add_le_add (hL_w.trans hlog_w) hsc_bnd.1
  set M₃ : ℝ := max M₁ (10 * Real.log (15 * (|τ| + 2)))
  have hJ_w₀ : ‖J w₀‖ ≤ 7000 * M₁ := by
    by_cases hle : ‖w₀‖ ≤ r₁
    · exact (hJ_inner w₀ hle).trans (by linarith)
    · push Not at hle
      have h3c := hadamard_three_circles_annulus (f := J) (r₁ := r₁) (r₂ := 1 / 2) (r₃ := 3 / 4)
        (R := 9 / 10) (M₁ := M₁) (M₃ := M₃) hr₁_pos hr₁_lt (by norm_num) (by norm_num)
        hM₁_pos (le_max_left _ _) hJ_ana (fun w hw => hJ_inner w hw.le)
        (fun w hw => (hJ_bc w (by simpa [Metric.mem_closedBall] using hw.le)).trans (le_max_right _ _))
        w₀ hle.le hw₀_norm
      have hrat31_le : (3 / 4 : ℝ) / r₁ ≤ 9 / 4 := by
        rw [div_le_iff₀ hr₁_pos]; linarith
      set θ : ℝ := Real.log ((1 / 2 : ℝ) / r₁) / Real.log ((3 / 4 : ℝ) / r₁)
      have hθ_le : θ ≤ 1 / L2 := by
        have hnum : Real.log ((1 / 2 : ℝ) / r₁) ≤ 4 * δ := by
          have h1 : (1 / 2 : ℝ) / r₁ ≤ 1 + 4 * δ := by
            rw [div_le_iff₀ hr₁_pos, hr₁_def]; nlinarith
          exact (Real.log_le_log (by positivity) h1).trans
            (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 4 * δ)])
        have hden : (1 / 3 : ℝ) ≤ Real.log ((3 / 4 : ℝ) / r₁) := by
          have h1 : (3 / 2 : ℝ) ≤ (3 / 4 : ℝ) / r₁ := by rw [le_div_iff₀ hr₁_pos]; linarith
          have h2 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
            have hinv : Real.log (2 / 3 : ℝ) ≤ -1 / 3 := by
              linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
            have heq : Real.log (3 / 2 : ℝ) = -Real.log (2 / 3 : ℝ) := by
              rw [show (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
            linarith
          exact h2.trans (Real.log_le_log (by norm_num) h1)
        have hdiv : θ ≤ (4 * δ) / (1 / 3 : ℝ) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
        have hsimp : (4 * δ) / (1 / 3 : ℝ) = 1 / L2 := by
          dsimp only [δ]; field_simp [hL2_gt.ne']; ring
        linarith
      have hM3_le : M₃ ≤ 30 * L1 := by
        have hL2_le_L1 : L2 ≤ L1 := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L1)]
        have hM1_le_30 : M₁ ≤ 30 * L1 := by
          dsimp only [M₁]
          have h1 : Real.log (24 * L2) ≤ 24 * L2 := by
            linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 24 * L2)]
          have h2 : Real.log 3 ≤ 3 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
          linarith
        have h10_le_30 : 10 * Real.log (15 * (|τ| + 2)) ≤ 30 * L1 := by
          have hsq : 15 * (|τ| + 2) ≤ (|τ| + 16) ^ 2 := by nlinarith
          have hlog_sq : Real.log (15 * (|τ| + 2)) ≤ 2 * L1 := by
            have := Real.log_le_log (by positivity) hsq
            rwa [Real.log_pow, Nat.cast_ofNat] at this
          linarith
        exact max_le hM1_le_30 h10_le_30
      have hMrat_ge1 : 1 ≤ M₃ / M₁ := (one_le_div hM₁_pos).mpr (le_max_left _ _)
      have hMrat_le : M₃ / M₁ ≤ 30 * L1 := by
        calc M₃ / M₁ ≤ M₃ / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hM₁_ge1
          _ = M₃ := div_one _
          _ ≤ 30 * L1 := hM3_le
      have hpow_le : (M₃ / M₁) ^ θ ≤ 3000 := by
        have h1 : (M₃ / M₁) ^ θ ≤ (30 * L1) ^ (1 / L2) := by
          calc (M₃ / M₁) ^ θ ≤ (M₃ / M₁) ^ (1 / L2) :=
                Real.rpow_le_rpow_of_exponent_le hMrat_ge1 hθ_le
            _ ≤ (30 * L1) ^ (1 / L2) :=
                Real.rpow_le_rpow (by positivity) hMrat_le (by positivity)
        have h2 : (30 * L1) ^ (1 / L2) ≤ 3000 := by
          rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by norm_num) (by linarith)]
          have hlog30_nn : 0 ≤ Real.log 30 := Real.log_nonneg (by norm_num)
          have hexp_le : (Real.log 30 + L2) * (1 / L2) ≤ 2 * Real.log 30 + 1 := by
            rw [add_mul, mul_one_div_cancel hL2_pos.ne']
            have hinv : 1 / L2 ≤ 2 := by rw [div_le_iff₀ hL2_pos]; linarith
            nlinarith
          have h30_sq : Real.exp (2 * Real.log 30 + 1) = 900 * Real.exp 1 := by
            rw [Real.exp_add, show 2 * Real.log 30 = Real.log (30 ^ 2) by rw [Real.log_pow]; norm_num,
              Real.exp_log (by norm_num)]
            norm_num
          calc Real.exp ((Real.log 30 + L2) * (1 / L2))
              ≤ Real.exp (2 * Real.log 30 + 1) := Real.exp_le_exp.mpr hexp_le
            _ = 900 * Real.exp 1 := h30_sq
            _ ≤ 3000 := by linarith [Real.exp_one_lt_d9]
        exact h1.trans h2
      have hnn : 0 ≤ (M₃ / M₁) ^ θ := Real.rpow_nonneg (by positivity) _
      calc ‖J w₀‖ ≤ (3 / 4 / r₁) * M₁ * (M₃ / M₁) ^ θ := h3c
        _ ≤ (9 / 4 * M₁) * 3000 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hrat31_le hM₁_pos.le) hpow_le hnn (by positivity)
        _ ≤ 7000 * M₁ := by linarith
  have hlog_w₀ : |Real.log ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖| ≤ 7000 * M₁ + Real.log 3 := by
    have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) (9 / 10) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hre_eq := hJ_re w₀ hw₀_ball
    rw [hw₀_sum] at hre_eq
    have h1 : |Real.log ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ - Real.log ‖riemannZeta s_c‖| ≤ 7000 * M₁ := by
      rw [hre_eq]; exact (Complex.abs_re_le_norm _).trans hJ_w₀
    linarith [abs_sub_abs_le_abs_sub (Real.log ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖) (Real.log ‖riemannZeta s_c‖)]
  have hM1_le : M₁ ≤ L3 + 6 := by
    dsimp only [M₁, L3]
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h24 : Real.log 24 ≤ 4 := by
      have : (24 : ℝ) ≤ Real.exp 4 := by
        have h1 := Real.exp_one_gt_d9
        have h2' : (7 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
      exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp _)
    have h3 : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.exp_one_gt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp _)
    linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp _)
  linarith [hlog_w₀, hM1_le, hlog3]

/-- Non-vacuity witness for `T3D_RHNonPretentiousPart2`. -/
example (hRH : RiemannHypothesis) :
    |Real.log ‖riemannZeta ((1 : ℂ) + (4 : ℂ) * I)‖| ≤
      7000 * Real.log (Real.log (Real.log (|(4 : ℝ)| + 16))) + 50000 :=
  rh_log_zeta_littlewood hRH le_rfl (by norm_num) (by norm_num)

end HardGapBarrier1.ShellLowerBound
