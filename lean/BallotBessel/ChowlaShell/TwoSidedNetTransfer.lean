/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TwoSidedShellL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Cauchy-Schwarz & Off-Net Lipschitz Transfer (`TwoSidedNetTransfer`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) off-net
transfer for 2-sided Plancherel shell covariance:
1. `fejer_weighted_cs`: elementary weighted Cauchy-Schwarz on `[T₀, 2 T₀]` against `fejerWindow`.
2. `two_sided_off_net_transfer`: transfers an on-net bound at `(ω₁', ω₂')` to any `(ω₁, ω₂)` with
   `|ω₁ - ω₁'| ≤ δ` and `|ω₂ - ω₂'| ≤ δ` via `shellPolyWeight_l2_bounds` and `shellInnerProd_lipschitz`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-- Elementary weighted Cauchy-Schwarz for continuous `f, g : ℝ → ℂ` against `fejerWindowShifted (t / T₀)`. -/
lemma fejer_weighted_cs {T₀ : ℝ} (hT : 0 < T₀) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    ‖((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
        (fejerWindowShifted (t / T₀) : ℂ) * f t * starRingEnd ℂ (g t)‖ ≤
      Real.sqrt ((1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) * ‖f t‖ ^ 2) *
      Real.sqrt ((1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) * ‖g t‖ ^ 2) := by
  have hsmul : ∀ t : ℝ, (fejerWindowShifted (t / T₀) : ℂ) * f t * starRingEnd ℂ (g t) =
      fejerWindowShifted (t / T₀) • (f t * starRingEnd ℂ (g t)) := fun t => by
    rw [Complex.real_smul, mul_assoc]
  simp_rw [hsmul]
  rw [integral_fejerWindowShifted_mul hT (F := fun t => f t * starRingEnd ℂ (g t))
      (hf.mul (Complex.continuous_conj.comp hg)),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hT)]
  have hT_le : T₀ ≤ 2 * T₀ := by linarith
  have hw_cont : Continuous (fun t : ℝ => fejerWindow ((t - T₀) / T₀)) :=
    continuous_fejerWindow.comp (by fun_prop)
  have hnorm_int : ‖∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) • (f t * starRingEnd ℂ (g t))‖ ≤
      ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) * (‖f t‖ * ‖g t‖) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hT_le).trans_eq ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (fejerWindow_nonneg _), norm_mul, Complex.norm_conj]
  set I_A : ℝ := (1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) * ‖f t‖ ^ 2
  set I_B : ℝ := (1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) * ‖g t‖ ^ 2
  set I_AB : ℝ := (1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) * (‖f t‖ * ‖g t‖)
  have hIA_nn : 0 ≤ I_A := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT_le fun t _ => mul_nonneg (fejerWindow_nonneg _) (sq_nonneg _))
  have hIB_nn : 0 ≤ I_B := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT_le fun t _ => mul_nonneg (fejerWindow_nonneg _) (sq_nonneg _))
  have hIAB_nn : 0 ≤ I_AB := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT_le fun t _ =>
      mul_nonneg (fejerWindow_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hamgm : ∀ s : ℝ, 0 < s → I_AB ≤ (s / 2) * I_A + (1 / (2 * s)) * I_B := fun s hs => by
    have hci1 : IntervalIntegrable (fun t => fejerWindow ((t - T₀) / T₀) * (‖f t‖ * ‖g t‖)) volume T₀ (2 * T₀) :=
      (hw_cont.mul (hf.norm.mul hg.norm)).intervalIntegrable _ _
    have hciA : IntervalIntegrable (fun t => (s / 2) * (fejerWindow ((t - T₀) / T₀) * ‖f t‖ ^ 2)) volume T₀ (2 * T₀) :=
      (continuous_const.mul (hw_cont.mul (hf.norm.pow 2))).intervalIntegrable _ _
    have hciB : IntervalIntegrable (fun t => (1 / (2 * s)) * (fejerWindow ((t - T₀) / T₀) * ‖g t‖ ^ 2)) volume T₀ (2 * T₀) :=
      (continuous_const.mul (hw_cont.mul (hg.norm.pow 2))).intervalIntegrable _ _
    have hpt : ∀ t ∈ Set.Icc T₀ (2 * T₀),
        fejerWindow ((t - T₀) / T₀) * (‖f t‖ * ‖g t‖) ≤
          (s / 2) * (fejerWindow ((t - T₀) / T₀) * ‖f t‖ ^ 2) +
          (1 / (2 * s)) * (fejerWindow ((t - T₀) / T₀) * ‖g t‖ ^ 2) := fun t _ => by
      have hw := fejerWindow_nonneg ((t - T₀) / T₀)
      have hsq : 0 ≤ (s * ‖f t‖ - ‖g t‖) ^ 2 := sq_nonneg _
      have hdiv : ‖f t‖ * ‖g t‖ ≤ (s / 2) * ‖f t‖ ^ 2 + (1 / (2 * s)) * ‖g t‖ ^ 2 := by
        have h1 : 0 ≤ (s * ‖f t‖ - ‖g t‖) ^ 2 / (2 * s) := div_nonneg hsq (by positivity)
        have h2 : (s / 2) * ‖f t‖ ^ 2 + (1 / (2 * s)) * ‖g t‖ ^ 2 - ‖f t‖ * ‖g t‖ =
            (s * ‖f t‖ - ‖g t‖) ^ 2 / (2 * s) := by field_simp [hs.ne']; ring
        linarith
      nlinarith
    have hint := intervalIntegral.integral_mono_on hT_le hci1 (hciA.add hciB) hpt
    rw [intervalIntegral.integral_add hciA hciB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (show 0 ≤ 1 / T₀ by positivity)
    dsimp only [I_AB, I_A, I_B]; linarith
  have hcs : I_AB ≤ Real.sqrt I_A * Real.sqrt I_B := by
    by_cases hA0 : I_A = 0
    · rw [hA0, Real.sqrt_zero, zero_mul]
      by_contra hgt; push Not at hgt
      have h1 := hamgm ((I_B + 1) / I_AB) (div_pos (by linarith) hgt)
      rw [hA0, mul_zero, zero_add] at h1
      have h2 : 1 / (2 * ((I_B + 1) / I_AB)) * I_B = (I_B / (2 * (I_B + 1))) * I_AB := by
        field_simp [hgt.ne', (show (0 : ℝ) < I_B + 1 by linarith).ne']
      rw [h2] at h1
      have h3 : I_B / (2 * (I_B + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
      nlinarith
    · by_cases hB0 : I_B = 0
      · rw [hB0, Real.sqrt_zero, mul_zero]
        by_contra hgt; push Not at hgt
        have h1 := hamgm (I_AB / (I_A + 1)) (div_pos hgt (by linarith))
        rw [hB0, mul_zero, add_zero] at h1
        have h2 : I_AB / (I_A + 1) / 2 * I_A = (I_A / (2 * (I_A + 1))) * I_AB := by
          field_simp [(show (0 : ℝ) < I_A + 1 by linarith).ne']
        rw [h2] at h1
        have h3 : I_A / (2 * (I_A + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith
      · have hA_pos : 0 < I_A := lt_of_le_of_ne hIA_nn (Ne.symm hA0)
        have hB_pos : 0 < I_B := lt_of_le_of_ne hIB_nn (Ne.symm hB0)
        have hsA : 0 < Real.sqrt I_A := Real.sqrt_pos.mpr hA_pos
        have hsB : 0 < Real.sqrt I_B := Real.sqrt_pos.mpr hB_pos
        have h1 := hamgm (Real.sqrt I_B / Real.sqrt I_A) (div_pos hsB hsA)
        have heq : (Real.sqrt I_B / Real.sqrt I_A) / 2 * I_A +
            1 / (2 * (Real.sqrt I_B / Real.sqrt I_A)) * I_B = Real.sqrt I_A * Real.sqrt I_B := by
          have hsqA : Real.sqrt I_A ^ 2 = I_A := Real.sq_sqrt hIA_nn
          have hsqB : Real.sqrt I_B ^ 2 = I_B := Real.sq_sqrt hIB_nn
          field_simp [hsA.ne', hsB.ne']; nlinarith
        linarith
  exact (mul_le_mul_of_nonneg_left hnorm_int (by positivity)).trans hcs

set_option maxHeartbeats 600000 in
/-- Off-net transfer for 2-sided Plancherel shell covariance from `(ω₁', ω₂')` to `(ω₁, ω₂)`
with `|ω₁ - ω₁'| ≤ δ` and `|ω₂ - ω₂'| ≤ δ`. -/
theorem two_sided_off_net_transfer {a b M_V L_V T₀ ω₁ ω₂ ω₁' ω₂' δ Ω_max : ℝ}
    (ha : 0 < a) (hab : a < b) (hMV : 0 ≤ M_V) (hLV : 0 ≤ L_V) (hT : 0 < T₀)
    (hω1_lo : 0 ≤ ω₁) (hω2_lo : 0 ≤ ω₂) (hω1'_lo : 0 ≤ ω₁') (hω2'_lo : 0 ≤ ω₂')
    (hω1_hi : ω₁ ≤ Ω_max) (hω2_hi : ω₂ ≤ Ω_max) (hω1'_hi : ω₁' ≤ Ω_max) (hω2'_hi : ω₂' ≤ Ω_max)
    (hδ1 : |ω₁ - ω₁'| ≤ δ) (hδ2 : |ω₂ - ω₂'| ≤ δ) (hδ_le1 : δ ≤ 1)
    (hX_ge : 8 ≤ a * (T₀ / (2 * Real.pi)))
    {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc a b))
    (hV_bd : ∀ x ∈ Set.Icc a b, |V x| ≤ M_V)
    (hV_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |V x - V y| ≤ L_V * |x - y|) :
    let cov : ℝ → ℝ → ℂ := fun u v =>
      ((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
        (fejerWindowShifted (t / T₀) : ℂ) *
          shellPolyWeight a b V u T₀ t * starRingEnd ℂ (shellPolyWeight a b V v T₀ t)
    let C_lip : ℝ := 2 * (2 * M_V ^ 2 + 2 * M_V * L_V * b * Real.log (b / a))
    let C_l2 : ℝ := 2 * Real.sqrt (M_V ^ 2 * (Real.log (b / a) + 2)) *
      Real.sqrt (6 * M_V ^ 2 + 4 * L_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2))
    ‖cov ω₁ ω₂ - (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁ ω₂ : ℝ) : ℂ)‖ ≤
      ‖cov ω₁' ω₂' - (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁' ω₂' : ℝ) : ℂ)‖ +
      C_lip * δ +
      C_l2 * (3 + 30 * b * Real.exp Ω_max) * Real.sqrt (δ + 4 * Real.pi / (a * T₀)) := by
  intro cov C_lip C_l2
  have hb_pos : 0 < b := lt_trans ha hab
  have hX_min : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 8 ≤ a * (Real.exp (min u v) * T₀ / (2 * Real.pi)) :=
    fun u v hu hv => hX_ge.trans (by
      have h1 : (1 : ℝ) ≤ Real.exp (min u v) := Real.one_le_exp (le_min hu hv)
      calc a * (T₀ / (2 * Real.pi)) = a * (1 * T₀ / (2 * Real.pi)) := by ring
        _ ≤ a * (Real.exp (min u v) * T₀ / (2 * Real.pi)) := by gcongr)
  have hE_le : ∀ u v : ℝ, u ≤ Ω_max → v ≤ Ω_max → Real.exp (max u v) ≤ Real.exp Ω_max :=
    fun u v hu hv => Real.exp_le_exp.mpr (max_le hu hv)
  -- Split `cov ω₁ ω₂ - cov ω₁' ω₂' = (cov ω₁ ω₂ - cov ω₁' ω₂) + (cov ω₁' ω₂ - cov ω₁' ω₂')`
  have hcov_diff : ‖cov ω₁ ω₂ - cov ω₁' ω₂'‖ ≤
      C_l2 * (3 + 30 * b * Real.exp Ω_max) * Real.sqrt (δ + 4 * Real.pi / (a * T₀)) := by
    have hsplit_c : cov ω₁ ω₂ - cov ω₁' ω₂' =
        (((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ, (fejerWindowShifted (t / T₀) : ℂ) *
          (shellPolyWeight a b V ω₁ T₀ t - shellPolyWeight a b V ω₁' T₀ t) *
          starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t)) +
        (((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ, (fejerWindowShifted (t / T₀) : ℂ) *
          shellPolyWeight a b V ω₁' T₀ t *
          starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t - shellPolyWeight a b V ω₂' T₀ t)) := by
      have hint_cov : ∀ u v : ℝ, Integrable (fun t : ℝ =>
          (fejerWindowShifted (t / T₀) : ℂ) *
            shellPolyWeight a b V u T₀ t * starRingEnd ℂ (shellPolyWeight a b V v T₀ t)) volume := fun u v => by
        have hsupp : Function.support (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) *
            shellPolyWeight a b V u T₀ t * starRingEnd ℂ (shellPolyWeight a b V v T₀ t)) ⊆ Set.Icc T₀ (2 * T₀) := by
          intro t ht; by_contra hnot
          have hnot12 : t / T₀ ∉ Set.Icc (1 : ℝ) 2 := by
            simp only [Set.mem_Icc, not_and_or, not_le] at hnot ⊢
            rcases hnot with h1 | h2
            · left; exact (div_lt_one hT).mpr h1
            · right; exact (lt_div_iff₀ hT).mpr (by linarith)
          exact ht (by simp [fejerWindowShifted_eq_zero_of_not_mem hnot12])
        have hcont : Continuous (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) *
            shellPolyWeight a b V u T₀ t * starRingEnd ℂ (shellPolyWeight a b V v T₀ t)) :=
          ((Complex.continuous_ofReal.comp (continuous_fejerWindow.comp (by fun_prop))).mul
            (continuous_shellPolyWeight a b V u T₀)).mul
            (Complex.continuous_conj.comp (continuous_shellPolyWeight a b V v T₀))
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
      have h1 : (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) *
            (shellPolyWeight a b V ω₁ T₀ t - shellPolyWeight a b V ω₁' T₀ t) *
            starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t)) =
          fun t => (fejerWindowShifted (t / T₀) : ℂ) *
            shellPolyWeight a b V ω₁ T₀ t * starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t) -
          (fejerWindowShifted (t / T₀) : ℂ) *
            shellPolyWeight a b V ω₁' T₀ t * starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t) := by ext t; ring
      have h2 : (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) *
            shellPolyWeight a b V ω₁' T₀ t *
            starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t - shellPolyWeight a b V ω₂' T₀ t)) =
          fun t => (fejerWindowShifted (t / T₀) : ℂ) *
            shellPolyWeight a b V ω₁' T₀ t * starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t) -
          (fejerWindowShifted (t / T₀) : ℂ) *
            shellPolyWeight a b V ω₁' T₀ t * starRingEnd ℂ (shellPolyWeight a b V ω₂' T₀ t) := by
        ext t; rw [map_sub]; ring
      rw [h1, h2, MeasureTheory.integral_sub (hint_cov ω₁ ω₂) (hint_cov ω₁' ω₂),
        MeasureTheory.integral_sub (hint_cov ω₁' ω₂) (hint_cov ω₁' ω₂')]
      dsimp only [cov]; rw [mul_sub, mul_sub]; abel
    rw [hsplit_c]
    have hcs1 := fejer_weighted_cs hT
      ((continuous_shellPolyWeight a b V ω₁ T₀).sub (continuous_shellPolyWeight a b V ω₁' T₀))
      (continuous_shellPolyWeight a b V ω₂ T₀)
    have hcs2 := fejer_weighted_cs hT
      (continuous_shellPolyWeight a b V ω₁' T₀)
      ((continuous_shellPolyWeight a b V ω₂ T₀).sub (continuous_shellPolyWeight a b V ω₂' T₀))
    have hl2_1 := shellPolyWeight_l2_bounds ha hab hMV hLV hT hω1_lo hω1'_lo hδ1 hδ_le1
      (hX_min ω₁ ω₁' hω1_lo hω1'_lo) hV_bd hV_lip
    have hl2_2 := shellPolyWeight_l2_bounds ha hab hMV hLV hT hω2_lo hω2'_lo hδ2 hδ_le1
      (hX_min ω₂ ω₂' hω2_lo hω2'_lo) hV_bd hV_lip
    have hl2_1' := shellPolyWeight_l2_bounds ha hab hMV hLV hT hω1'_lo hω1'_lo (by simpa using (abs_nonneg _).trans hδ1)
      hδ_le1 (hX_min ω₁' ω₁' hω1'_lo hω1'_lo) hV_bd hV_lip
    have hlog_nn : 0 ≤ Real.log (b / a) + 2 := by linarith [Real.log_pos ((one_lt_div ha).mpr hab)]
    set F : ℝ := 3 + 30 * b * Real.exp Ω_max
    set A₁ : ℝ := M_V ^ 2 * (Real.log (b / a) + 2)
    set A₂ : ℝ := 6 * M_V ^ 2 + 4 * L_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2)
    set S_δ : ℝ := δ + 4 * Real.pi / (a * T₀)
    have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans hδ1
    have hF_pos : 0 < F := by positivity
    have hA1_nn : 0 ≤ A₁ := by positivity
    have hA2_nn : 0 ≤ A₂ := by positivity
    have hSδ_nn : 0 ≤ S_δ := by positivity
    have hE1 : 3 + 30 * b * Real.exp (max ω₁ ω₁') ≤ F := by
      dsimp only [F]; gcongr; exact max_le hω1_hi hω1'_hi
    have hE2 : 3 + 30 * b * Real.exp (max ω₂ ω₂') ≤ F := by
      dsimp only [F]; gcongr; exact max_le hω2_hi hω2'_hi
    have hE1' : 3 + 30 * b * Real.exp (max ω₁' ω₁') ≤ F := by
      dsimp only [F]; gcongr; exact max_le hω1'_hi hω1'_hi
    have hterm1 : Real.sqrt ((1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) *
            ‖shellPolyWeight a b V ω₁ T₀ t - shellPolyWeight a b V ω₁' T₀ t‖ ^ 2) *
          Real.sqrt ((1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) *
            ‖shellPolyWeight a b V ω₂ T₀ t‖ ^ 2) ≤
        Real.sqrt A₁ * Real.sqrt A₂ * F * Real.sqrt S_δ := by
      have ha_le : (1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) *
          ‖shellPolyWeight a b V ω₁ T₀ t - shellPolyWeight a b V ω₁' T₀ t‖ ^ 2 ≤ F * (A₂ * S_δ) :=
        hl2_1.2.trans (mul_le_mul_of_nonneg_right hE1 (by positivity))
      have hb_le : (1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) *
          ‖shellPolyWeight a b V ω₂ T₀ t‖ ^ 2 ≤ F * A₁ :=
        hl2_2.1.trans (mul_le_mul_of_nonneg_right hE2 hA1_nn)
      calc _ ≤ Real.sqrt (F * (A₂ * S_δ)) * Real.sqrt (F * A₁) :=
            mul_le_mul (Real.sqrt_le_sqrt ha_le) (Real.sqrt_le_sqrt hb_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (Real.sqrt F * (Real.sqrt A₂ * Real.sqrt S_δ)) * (Real.sqrt F * Real.sqrt A₁) := by
            rw [Real.sqrt_mul hF_pos.le, Real.sqrt_mul hA2_nn, Real.sqrt_mul hF_pos.le]
        _ = Real.sqrt A₁ * Real.sqrt A₂ * (Real.sqrt F * Real.sqrt F) * Real.sqrt S_δ := by ring
        _ = Real.sqrt A₁ * Real.sqrt A₂ * F * Real.sqrt S_δ := by rw [Real.mul_self_sqrt hF_pos.le]
    have hterm2 : Real.sqrt ((1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) *
            ‖shellPolyWeight a b V ω₁' T₀ t‖ ^ 2) *
          Real.sqrt ((1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) *
            ‖shellPolyWeight a b V ω₂ T₀ t - shellPolyWeight a b V ω₂' T₀ t‖ ^ 2) ≤
        Real.sqrt A₁ * Real.sqrt A₂ * F * Real.sqrt S_δ := by
      have ha_le : (1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) *
          ‖shellPolyWeight a b V ω₁' T₀ t‖ ^ 2 ≤ F * A₁ :=
        hl2_1'.1.trans (mul_le_mul_of_nonneg_right hE1' hA1_nn)
      have hb_le : (1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) *
          ‖shellPolyWeight a b V ω₂ T₀ t - shellPolyWeight a b V ω₂' T₀ t‖ ^ 2 ≤ F * (A₂ * S_δ) :=
        hl2_2.2.trans (mul_le_mul_of_nonneg_right hE2 (by positivity))
      calc _ ≤ Real.sqrt (F * A₁) * Real.sqrt (F * (A₂ * S_δ)) :=
            mul_le_mul (Real.sqrt_le_sqrt ha_le) (Real.sqrt_le_sqrt hb_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (Real.sqrt F * Real.sqrt A₁) * (Real.sqrt F * (Real.sqrt A₂ * Real.sqrt S_δ)) := by
            rw [Real.sqrt_mul hF_pos.le, Real.sqrt_mul hF_pos.le, Real.sqrt_mul hA2_nn]
        _ = Real.sqrt A₁ * Real.sqrt A₂ * (Real.sqrt F * Real.sqrt F) * Real.sqrt S_δ := by ring
        _ = Real.sqrt A₁ * Real.sqrt A₂ * F * Real.sqrt S_δ := by rw [Real.mul_self_sqrt hF_pos.le]
    dsimp only [Pi.sub_apply] at hcs1 hcs2
    refine (norm_add_le _ _).trans ?_
    calc ‖((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ, (fejerWindowShifted (t / T₀) : ℂ) *
            (shellPolyWeight a b V ω₁ T₀ t - shellPolyWeight a b V ω₁' T₀ t) *
            starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t)‖ +
          ‖((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ, (fejerWindowShifted (t / T₀) : ℂ) *
            shellPolyWeight a b V ω₁' T₀ t *
            starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t - shellPolyWeight a b V ω₂' T₀ t)‖
        ≤ _ + _ := add_le_add hcs1 hcs2
      _ ≤ Real.sqrt A₁ * Real.sqrt A₂ * F * Real.sqrt S_δ +
          Real.sqrt A₁ * Real.sqrt A₂ * F * Real.sqrt S_δ := add_le_add hterm1 hterm2
      _ = C_l2 * (3 + 30 * b * Real.exp Ω_max) * Real.sqrt (δ + 4 * Real.pi / (a * T₀)) := by
          dsimp only [C_l2, A₁, A₂, F, S_δ]; ring
  have hinner_diff : ‖(((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁ ω₂ : ℝ) : ℂ) -
      (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁' ω₂' : ℝ) : ℂ)‖ ≤ C_lip * δ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos (by positivity)]
    have h6pi : (6 / Real.pi ^ 2 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have hlip := shellInnerProd_lipschitz ha hab hMV hLV hV_cont hV_bd hV_lip
      (ω₁ := ω₁) (ω₂ := ω₂) (ω₁' := ω₁') (ω₂' := ω₂')
    have hlog_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
    calc (6 / Real.pi ^ 2) * |shellInnerProd a b V ω₁ ω₂ - shellInnerProd a b V ω₁' ω₂'|
        ≤ 1 * ((2 * M_V ^ 2 + 2 * M_V * L_V * b * Real.log (b / a)) * (|ω₁ - ω₁'| + |ω₂ - ω₂'|)) :=
          mul_le_mul h6pi hlip (abs_nonneg _) (by norm_num)
      _ ≤ (2 * M_V ^ 2 + 2 * M_V * L_V * b * Real.log (b / a)) * (2 * δ) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C_lip * δ := by dsimp only [C_lip]; ring
  have hrew : cov ω₁ ω₂ - (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁ ω₂ : ℝ) : ℂ) =
      (cov ω₁' ω₂' - (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁' ω₂' : ℝ) : ℂ)) +
      (cov ω₁ ω₂ - cov ω₁' ω₂') -
      ((((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁ ω₂ : ℝ) : ℂ) -
       (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁' ω₂' : ℝ) : ℂ)) := by abel
  rw [hrew]
  calc _ ≤ ‖(cov ω₁' ω₂' - (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁' ω₂' : ℝ) : ℂ)) +
            (cov ω₁ ω₂ - cov ω₁' ω₂')‖ +
          ‖(((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁ ω₂ : ℝ) : ℂ) -
            (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁' ω₂' : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖cov ω₁' ω₂' - (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁' ω₂' : ℝ) : ℂ)‖ +
          ‖cov ω₁ ω₂ - cov ω₁' ω₂'‖ +
          ‖(((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁ ω₂ : ℝ) : ℂ) -
            (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁' ω₂' : ℝ) : ℂ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `fejer_weighted_cs` at `T₀ = 1`, `f = g = 1`. -/
example :
    ‖((1 / (1 : ℝ) : ℝ) : ℂ) * ∫ t : ℝ, (fejerWindowShifted (t / 1) : ℂ) * (1 : ℂ) * starRingEnd ℂ (1 : ℂ)‖ ≤
      Real.sqrt ((1 / (1 : ℝ)) * ∫ t in (1 : ℝ)..(2 * 1), fejerWindow ((t - 1) / 1) * ‖(1 : ℂ)‖ ^ 2) *
      Real.sqrt ((1 / (1 : ℝ)) * ∫ t in (1 : ℝ)..(2 * 1), fejerWindow ((t - 1) / 1) * ‖(1 : ℂ)‖ ^ 2) :=
  fejer_weighted_cs zero_lt_one (f := fun _ => (1 : ℂ)) (g := fun _ => (1 : ℂ)) continuous_const continuous_const

end BallotBessel.ChowlaShell
