/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.BottomSliverTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Pillar 2B: RH-Only Bottom-Sliver Fourth-Moment Ceiling

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s,
zero `HardGap` hypotheses!) layer-cake integration of `BottomSliverTail.bottom_sliver_pointwise_and_tail`
yielding the uniform 4th-moment ceiling `rh_only_bottom_sliver_fourth_moment` on
`σ ∈ [(1/2) (L₂ T₀)⁻², 3/2]`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open MicroWindow.SeamC (W_delta E_cont P_cont)
open HardGapBarrier1.SubharmonicDisk
  (riemannZeta_ne_zero_of_re_gt_half continuousOn_zeta_inv_rpow_rectC)

namespace BallotBessel.OmniSqrt2

noncomputable section
private lemma E_cont_exp_four_W_le :
    ∃ C_e T_e : ℝ, 0 < C_e ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_e ∧
      (RiemannHypothesis → ∀ {T σ : ℝ}, T_e ≤ T →
        (1 / 4 : ℝ) * (L_2 T) ^ (-2 : ℝ) ≤ σ → σ ≤ 3 / 2 →
        E_cont T (fun t => Real.exp (4 * W_delta σ t)) ≤
          C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 T)) := by
  obtain ⟨C_t, T_t, hCt, hTt_e3, hpt_tail⟩ := bottom_sliver_pointwise_and_tail
  refine ⟨Real.exp 4 + C_t * Real.exp 8 * 2, T_t, by positivity, hTt_e3,
    fun hRH {T σ} hT hσ_lo hσ_hi => ?_⟩
  obtain ⟨hceil, htail⟩ := hpt_tail hRH hT hσ_lo hσ_hi
  have hTe3 : Real.exp (Real.exp (Real.exp 3)) ≤ T := hTt_e3.trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe3
  have hL3_ge3 : 3 ≤ L_3 T := by
    unfold L_3 L_2
    have h1 : Real.exp (Real.exp 3) ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hTe3
    have h2 : Real.exp 3 ≤ Real.log (Real.log T) := by
      rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) h1
    rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) h2
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by
    have hL2_pos : 0 < L_2 T := by
      unfold L_2; have h1 : Real.exp (Real.exp 3) ≤ Real.log T := by
        rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hTe3
      have h2 : Real.exp 3 ≤ Real.log (Real.log T) := by
        rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) h1
      exact lt_of_lt_of_le (Real.exp_pos 3) h2
    positivity) hσ_lo
  set V₀ : ℝ := (10 : ℝ) ^ 5 * L_3 T
  set N : ℕ := ⌈4 * Real.log T⌉₊
  have hV0_ge1 : 1 ≤ V₀ := by dsimp only [V₀]; linarith
  have hpt_decomp : ∀ t ∈ Set.Icc T (2 * T),
      Real.exp (4 * W_delta σ t) ≤
        Real.exp (4 * (V₀ + 1)) +
        ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
          Set.indicator {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t := fun t ht => by
    by_cases hle : W_delta σ t ≤ V₀ + 1
    · have h1 : Real.exp (4 * W_delta σ t) ≤ Real.exp (4 * (V₀ + 1)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : 0 ≤ ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
          Set.indicator {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t :=
        Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      linarith
    · push Not at hle
      set k₀ : ℕ := ⌊W_delta σ t - V₀⌋₊
      have hk0_ge1 : 1 ≤ k₀ := Nat.le_floor (by push_cast; linarith)
      have hk0_le : V₀ + (k₀ : ℝ) ≤ W_delta σ t := by
        have := Nat.floor_le (show 0 ≤ W_delta σ t - V₀ by linarith); linarith
      have hk0_lt : W_delta σ t < V₀ + (k₀ : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (W_delta σ t - V₀); linarith
      set k₁ : ℕ := k₀ - 1
      have hk1_cast : (k₁ : ℝ) = (k₀ : ℝ) - 1 := Nat.cast_sub hk0_ge1
      have hk1_mem : k₁ ∈ Finset.range N := by
        rw [Finset.mem_range]
        have hlt : (k₁ : ℝ) < (N : ℝ) := by
          have h1 : (k₀ : ℝ) ≤ W_delta σ t - V₀ := Nat.floor_le (by linarith)
          have h2 : 4 * Real.log T ≤ (N : ℝ) := Nat.le_ceil _
          linarith [hceil t ht]
        exact_mod_cast hlt
      have hterm_ge : Real.exp (4 * W_delta σ t) ≤
          Real.exp (4 * (V₀ + (k₁ : ℝ) + 2)) *
            Set.indicator {u : ℝ | V₀ + (k₁ : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t := by
        rw [Set.indicator_of_mem (show V₀ + (k₁ : ℝ) < W_delta σ t by linarith), mul_one]
        exact Real.exp_le_exp.mpr (by linarith)
      have hsum_ge : Real.exp (4 * (V₀ + (k₁ : ℝ) + 2)) *
            Set.indicator {u : ℝ | V₀ + (k₁ : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t ≤
          ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
            Set.indicator {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t :=
        Finset.single_le_sum
          (f := fun k : ℕ => Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
            Set.indicator {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t)
          (fun k _ => mul_nonneg (Real.exp_pos _).le
            (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hk1_mem
      linarith [Real.exp_pos (4 * (V₀ + 1))]
  have hcont_W : ContinuousOn (fun t : ℝ => W_delta σ t) (Set.Icc T (2 * T)) := by
    have hne : ∀ t ∈ Set.Icc T (2 * T), (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun t ht heq => by
      have him := congrArg Complex.im heq
      simp at him
      linarith [ht.1, hT_pos]
    have hcont_z : ContinuousOn (fun t : ℝ => ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        (Set.Icc T (2 * T)) :=
      ContinuousOn.norm fun t ht =>
        (differentiableAt_riemannZeta (hne t ht)).continuousAt.comp_continuousWithinAt
          (f := fun u : ℝ => (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I))
          (by fun_prop : Continuous fun u : ℝ => (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)).continuousWithinAt
    have hne0 : ∀ t ∈ Set.Icc T (2 * T), ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≠ 0 :=
      fun t ht => norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_re_gt_half hRH (by simp; linarith) (hne t ht))
    have hlog : ContinuousOn (fun t : ℝ => -Real.log ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        (Set.Icc T (2 * T)) := (hcont_z.log hne0).neg
    exact hlog.congr fun t _ => by unfold W_delta; rw [Real.log_inv]
  have hint_lhs : IntegrableOn (fun t : ℝ => Real.exp (4 * W_delta σ t)) (Set.Icc T (2 * T)) volume :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont_W)).integrableOn_Icc
  have hmeas_set : ∀ k : ℕ, MeasurableSet ({u : ℝ | V₀ + (k : ℝ) < W_delta σ u} ∩ Set.Icc T (2 * T)) := fun k => by
    have hopen : IsOpen ((fun t : Set.Icc T (2 * T) => W_delta σ t.1) ⁻¹' Set.Ioi (V₀ + (k : ℝ))) :=
      isOpen_Ioi.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_W)
    rcases isOpen_induced_iff.mp hopen with ⟨U, hUopen, hUeq⟩
    have heq : {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} ∩ Set.Icc T (2 * T) = U ∩ Set.Icc T (2 * T) := by
      ext u; constructor
      · rintro ⟨hu1, hu2⟩
        have hmem : (⟨u, hu2⟩ : Set.Icc T (2 * T)) ∈ Subtype.val ⁻¹' U := by
          rw [hUeq]; exact hu1
        exact ⟨hmem, hu2⟩
      · rintro ⟨hu1, hu2⟩
        have hmem : (⟨u, hu2⟩ : Set.Icc T (2 * T)) ∈ (fun t : Set.Icc T (2 * T) => W_delta σ t.1) ⁻¹' Set.Ioi (V₀ + (k : ℝ)) := by
          rw [← hUeq]; exact hu1
        exact ⟨hmem, hu2⟩
    rw [heq]; exact hUopen.measurableSet.inter measurableSet_Icc
  have hint_term : ∀ k ∈ Finset.range N,
      IntegrableOn (fun t : ℝ => Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
        Set.indicator {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t) (Set.Icc T (2 * T)) volume := fun k _ => by
    have heq : Set.EqOn (fun t : ℝ => Set.indicator {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t)
        (fun t : ℝ => Set.indicator ({u : ℝ | V₀ + (k : ℝ) < W_delta σ u} ∩ Set.Icc T (2 * T)) (fun _ => (1 : ℝ)) t)
        (Set.Icc T (2 * T)) := fun t ht => by
      by_cases h : V₀ + (k : ℝ) < W_delta σ t
      · simp [Set.indicator_of_mem, h, ht]
      · simp [Set.indicator_of_notMem, h]
    have hi : IntegrableOn (fun t : ℝ => Set.indicator {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t)
        (Set.Icc T (2 * T)) volume :=
      ((integrableOn_const (by exact measure_Icc_lt_top.ne : volume (Set.Icc T (2 * T)) ≠ ⊤)).indicator
        (hmeas_set k)).congr_fun heq.symm measurableSet_Icc
    exact hi.const_mul _
  have hint_rhs : IntegrableOn (fun t : ℝ => Real.exp (4 * (V₀ + 1)) +
      ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
        Set.indicator {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t) (Set.Icc T (2 * T)) volume :=
    (integrableOn_const measure_Icc_lt_top.ne).add (MeasureTheory.integrable_finsetSum _ hint_term)
  have hE_le : E_cont T (fun t => Real.exp (4 * W_delta σ t)) ≤
      Real.exp (4 * (V₀ + 1)) +
      ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
        P_cont T {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} := by
    unfold E_cont
    have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hpt_decomp
    rw [integral_add (integrableOn_const measure_Icc_lt_top.ne) (MeasureTheory.integrable_finsetSum _ hint_term),
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith), show 2 * T - T = T by ring,
      MeasureTheory.integral_finsetSum _ hint_term] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / T)
    rw [mul_add, ← mul_assoc, one_div_mul_cancel hT_pos.ne', one_mul, Finset.mul_sum] at hmul
    refine hmul.trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_))
    rw [integral_const_mul]
    have hind : ∫ t in Set.Icc T (2 * T), Set.indicator {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t =
        (volume {t : ℝ | t ∈ Set.Icc T (2 * T) ∧ t ∈ {u : ℝ | V₀ + (k : ℝ) < W_delta σ u}}).toReal := by
      have heq : Set.EqOn (fun t : ℝ => Set.indicator {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} (fun _ => (1 : ℝ)) t)
          (fun t : ℝ => Set.indicator ({u : ℝ | V₀ + (k : ℝ) < W_delta σ u} ∩ Set.Icc T (2 * T)) (fun _ => (1 : ℝ)) t)
          (Set.Icc T (2 * T)) := fun t ht => by
        by_cases h : V₀ + (k : ℝ) < W_delta σ t <;> simp [h, ht]
      rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_indicator (hmeas_set k),
        Set.inter_eq_self_of_subset_right Set.inter_subset_right, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real]
      congr 2; ext t; simp [and_comm]
    rw [hind]; unfold P_cont; ring_nf; exact le_rfl
  have hsum_bd : ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) *
        P_cont T {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} ≤
      C_t * Real.exp 8 * 2 * Real.exp (4 * V₀) := by
    have hterm_bd : ∀ k ∈ Finset.range N,
        Real.exp (4 * (V₀ + (k : ℝ) + 2)) * P_cont T {u : ℝ | V₀ + (k : ℝ) < W_delta σ u} ≤
          C_t * Real.exp 8 * Real.exp (4 * V₀) * (Real.exp (-6)) ^ k := fun k _ => by
      by_cases hle : V₀ + (k : ℝ) ≤ 4 * Real.log T
      · have hp := htail (V₀ + (k : ℝ)) (by linarith) hle
        calc Real.exp (4 * (V₀ + (k : ℝ) + 2)) * P_cont T {u : ℝ | V₀ + (k : ℝ) < W_delta σ u}
            ≤ Real.exp (4 * (V₀ + (k : ℝ) + 2)) * (C_t * Real.exp (-10 * (V₀ + (k : ℝ)))) :=
              mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
          _ = C_t * Real.exp 8 * Real.exp (-6 * V₀) * (Real.exp (-6)) ^ k := by
              rw [← Real.exp_nat_mul]
              have hrew : Real.exp (4 * (V₀ + (k : ℝ) + 2)) * Real.exp (-10 * (V₀ + (k : ℝ))) =
                  Real.exp 8 * Real.exp (-6 * V₀) * Real.exp ((k : ℝ) * -6) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
              rw [show Real.exp (4 * (V₀ + (k : ℝ) + 2)) * (C_t * Real.exp (-10 * (V₀ + (k : ℝ)))) =
                C_t * (Real.exp (4 * (V₀ + (k : ℝ) + 2)) * Real.exp (-10 * (V₀ + (k : ℝ)))) by ring, hrew]
              ring
          _ ≤ C_t * Real.exp 8 * Real.exp (4 * V₀) * (Real.exp (-6)) ^ k := by
              have : Real.exp (-6 * V₀) ≤ Real.exp (4 * V₀) := Real.exp_le_exp.mpr (by linarith)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)
      · push Not at hle
        have hemp : {t : ℝ | t ∈ Set.Icc T (2 * T) ∧ t ∈ {u : ℝ | V₀ + (k : ℝ) < W_delta σ u}} = ∅ := by
          ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hu2 hu1; linarith [hceil u hu2]
        unfold P_cont; rw [hemp, measure_empty, ENNReal.toReal_zero, mul_zero, mul_zero]; positivity
    have hgeom : ∑ k ∈ Finset.range N, (Real.exp (-6)) ^ k ≤ 2 := by
      have hr_lt : Real.exp (-6) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos 6) (by norm_num)]
        linarith [Real.add_one_le_exp 6]
      calc ∑ k ∈ Finset.range N, (Real.exp (-6)) ^ k
          ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (Real.exp_pos _).le hr_lt k
        _ = (1 - (1 / 2 : ℝ) ^ N) / (1 - 1 / 2) := by rw [geom_sum_eq (by norm_num) N]; ring
        _ ≤ 1 / (1 - 1 / 2) := div_le_div_of_nonneg_right (by linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) N]) (by norm_num)
        _ = 2 := by norm_num
    calc ∑ k ∈ Finset.range N, Real.exp (4 * (V₀ + (k : ℝ) + 2)) * P_cont T {u : ℝ | V₀ + (k : ℝ) < W_delta σ u}
        ≤ ∑ k ∈ Finset.range N, (C_t * Real.exp 8 * Real.exp (4 * V₀)) * (Real.exp (-6)) ^ k :=
          Finset.sum_le_sum hterm_bd
      _ = (C_t * Real.exp 8 * Real.exp (4 * V₀)) * ∑ k ∈ Finset.range N, (Real.exp (-6)) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_t * Real.exp 8 * Real.exp (4 * V₀)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = C_t * Real.exp 8 * 2 * Real.exp (4 * V₀) := by ring
  have hterm1 : Real.exp (4 * (V₀ + 1)) = Real.exp 4 * Real.exp (4 * V₀) := by
    rw [← Real.exp_add]; congr 1; ring
  calc E_cont T (fun t => Real.exp (4 * W_delta σ t))
      ≤ Real.exp (4 * (V₀ + 1)) + C_t * Real.exp 8 * 2 * Real.exp (4 * V₀) := by linarith
    _ = (Real.exp 4 + C_t * Real.exp 8 * 2) * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 T) := by
        rw [hterm1]; dsimp only [V₀]; ring

/-! ## 2. RH-Only Bottom-Sliver Fourth-Moment Ceiling & Zero-Hard-Gap Bound -/

/-- **RH-Only Bottom-Sliver 4th-Moment Ceiling (`rh_only_bottom_sliver_fourth_moment`):**
Under **`RiemannHypothesis` alone (zero `HardGap`!)**, there exist `C_bot > 0` and
`T_bot ≥ exp(exp(exp 3))` such that for ALL `T₀ ≥ T_bot` and ALL `σ ∈ [(1/2) (L₂ T₀)⁻², 3/2]`:
`(1 / T₀) * ∫ u in (T₀ - 1)..(2 * T₀ + 1), ‖ζ(1/2 + σ + i u)‖⁻⁴ ≤ C_bot * exp(4 * 10^5 * L₃ T₀)`. -/
theorem rh_only_bottom_sliver_fourth_moment :
    ∃ C_bot T_bot : ℝ, 0 < C_bot ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_bot ∧
      (RiemannHypothesis → ∀ {T₀ σ : ℝ}, T_bot ≤ T₀ →
        (1 / 2 : ℝ) * (L_2 T₀) ^ (-2 : ℝ) ≤ σ → σ ≤ 3 / 2 →
        (1 / T₀) * ∫ u in (T₀ - 1)..(2 * T₀ + 1),
          ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) ≤
          C_bot * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 T₀)) := by
  obtain ⟨C_e, T_e, hCe, hTe_e3, hEc⟩ := E_cont_exp_four_W_le
  have hT_big : ∀ᶠ T₀ : ℝ in atTop,
      2 * T_e ≤ T₀ ∧ 10 ≤ T₀ ∧
      L_2 T₀ ≤ Real.sqrt 2 * L_2 (T₀ / 2) ∧
      L_3 (2 * T₀) ≤ L_3 T₀ + 1 := by
    have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    filter_upwards [Filter.eventually_ge_atTop (max (2 * T_e) (Real.exp (Real.exp 4)))] with T₀ hT₀
    have hT_ge : Real.exp (Real.exp 4) ≤ T₀ := le_trans (le_max_right _ _) hT₀
    have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos _) hT_ge
    have hlogT0 : Real.exp 4 ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp 4)]; exact Real.log_le_log (Real.exp_pos _) hT_ge
    have hlogT0_pos : 0 < Real.log T₀ := lt_of_lt_of_le (Real.exp_pos 4) hlogT0
    have hlog2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog_half : Real.log T₀ / 2 ≤ Real.log (T₀ / 2) := by
      rw [Real.log_div hT_pos.ne' two_ne_zero]
      have : (2 : ℝ) ≤ Real.log T₀ := by linarith [Real.add_one_le_exp 4]
      linarith
    have hL2_half : L_2 T₀ - 1 ≤ L_2 (T₀ / 2) := by
      unfold L_2
      have h1 := Real.log_le_log (by positivity : 0 < Real.log T₀ / 2) hlog_half
      rw [Real.log_div hlogT0_pos.ne' two_ne_zero] at h1; linarith
    have hL2_ge4 : 4 ≤ L_2 T₀ := by
      unfold L_2; rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hlogT0
    have hT0_ge10 : 10 ≤ T₀ := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he4 : (16 : ℝ) ≤ Real.exp 4 := by
        calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [Real.add_one_le_exp (Real.exp 4)]
    have hL2_2T : L_2 (2 * T₀) ≤ 2 * L_2 T₀ := by
      unfold L_2
      have h1 : Real.log (2 * T₀) ≤ 2 * Real.log T₀ := by
        rw [Real.log_mul two_ne_zero hT_pos.ne']; linarith [Real.add_one_le_exp 4]
      have hlog2T_pos : 0 < Real.log (2 * T₀) := Real.log_pos (by linarith)
      have h2 := Real.log_le_log hlog2T_pos h1
      rw [Real.log_mul two_ne_zero hlogT0_pos.ne'] at h2
      have hL2_eq : L_2 T₀ = Real.log (Real.log T₀) := rfl
      linarith
    have hL2_2T_pos : 0 < L_2 (2 * T₀) := by
      have hmono : L_2 T₀ ≤ L_2 (2 * T₀) := by
        unfold L_2; exact Real.log_le_log hlogT0_pos (Real.log_le_log hT_pos (by linarith))
      linarith
    have hL3_2T : L_3 (2 * T₀) ≤ L_3 T₀ + 1 := by
      unfold L_3
      have h1 := Real.log_le_log hL2_2T_pos hL2_2T
      rw [Real.log_mul two_ne_zero (by linarith)] at h1; linarith
    have hL2_rt : L_2 T₀ ≤ Real.sqrt 2 * L_2 (T₀ / 2) := by
      have hrt : (1.4 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      nlinarith
    refine ⟨le_trans (le_max_left _ _) hT₀, hT0_ge10, hL2_rt, hL3_2T⟩
  obtain ⟨T_bot, hT_bot⟩ := Filter.eventually_atTop.mp hT_big
  refine ⟨4 * C_e * Real.exp (4 * (10 : ℝ) ^ 5), max T_bot (Real.exp (Real.exp (Real.exp 3))),
    by positivity, le_max_right _ _, fun hRH {T₀ σ} hT₀ hσ_lo hσ_hi => ?_⟩
  obtain ⟨h2Te, h10, hL2_rt, hL3_2T⟩ := hT_bot T₀ (le_trans (le_max_left _ _) hT₀)
  have hT₀_pos : 0 < T₀ := by linarith
  have hL2_pos_T : 0 < L_2 T₀ := by
    unfold L_2
    have h1 : Real.exp (Real.exp 3) ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp (Real.exp 3))]
      exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hT₀)
    have h2 : Real.exp 3 ≤ Real.log (Real.log T₀) := by
      rw [← Real.log_exp (Real.exp 3)]
      exact Real.log_le_log (Real.exp_pos _) h1
    exact lt_of_lt_of_le (Real.exp_pos 3) h2
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  -- Pointwise identity `‖ζ(1/2 + σ + i u)‖⁻⁴ = exp(4 W_delta σ u)` for `u > 0`
  have hpt_eq : ∀ u : ℝ, 0 < u →
      ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) =
        Real.exp (4 * W_delta σ u) := fun u hu => by
    have hne1 : (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 1 := fun heq => by
      have him := congrArg Complex.im heq
      simp at him
      linarith
    have hpos : 0 < ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half hRH (by simp; linarith) hne1)
    unfold W_delta
    rw [Real.rpow_def_of_pos hpos, Real.log_inv]; congr 1; ring
  have hint_eq : ∫ u in (T₀ - 1)..(2 * T₀ + 1),
      ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) =
      ∫ u in (T₀ - 1)..(2 * T₀ + 1), Real.exp (4 * W_delta σ u) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact hpt_eq u (by linarith [hu.1])
  rw [hint_eq]
  have hcont_f : ContinuousOn (fun u : ℝ => Real.exp (4 * W_delta σ u)) (Set.Icc (T₀ / 2) (4 * T₀)) := by
    have heq : Set.EqOn (fun u : ℝ => Real.exp (4 * W_delta σ u))
        (fun u : ℝ => ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))
        (Set.Icc (T₀ / 2) (4 * T₀)) := fun u hu => by
      dsimp only
      rw [← hpt_eq u (by linarith [hu.1])]
      norm_num
    have hc := continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + σ) (b := 1 / 2 + σ)
      (u₁ := T₀ / 2) (u₂ := 4 * T₀) (p := 2) (by linarith) (by positivity)
    have hcomp : ContinuousOn (fun u : ℝ => ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))
        (Set.Icc (T₀ / 2) (4 * T₀)) :=
      hc.comp (by fun_prop : Continuous fun u : ℝ => (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)).continuousOn
        (fun u hu => ⟨⟨by simp, by simp⟩, ⟨by simp [hu.1], by simp [hu.2]⟩⟩)
    exact hcomp.congr heq
  have hsub_int : ∫ u in (T₀ - 1)..(2 * T₀ + 1), Real.exp (4 * W_delta σ u) ≤
      (∫ u in Set.Icc (T₀ / 2) (2 * (T₀ / 2)), Real.exp (4 * W_delta σ u)) +
      (∫ u in Set.Icc T₀ (2 * T₀), Real.exp (4 * W_delta σ u)) +
      (∫ u in Set.Icc (2 * T₀) (2 * (2 * T₀)), Real.exp (4 * W_delta σ u)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have h1 : ∫ u in Set.Ioc (T₀ - 1) (2 * T₀ + 1), Real.exp (4 * W_delta σ u) ≤
        ∫ u in Set.Ioc (T₀ / 2) (4 * T₀), Real.exp (4 * W_delta σ u) :=
      setIntegral_mono_set (hcont_f.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc (by linarith) (by linarith)))
    have hsplit : ∫ u in Set.Ioc (T₀ / 2) (4 * T₀), Real.exp (4 * W_delta σ u) =
        (∫ u in Set.Ioc (T₀ / 2) T₀, Real.exp (4 * W_delta σ u)) +
        (∫ u in Set.Ioc T₀ (2 * T₀), Real.exp (4 * W_delta σ u)) +
        (∫ u in Set.Ioc (2 * T₀) (4 * T₀), Real.exp (4 * W_delta σ u)) := by
      have hi1 : IntervalIntegrable (fun u : ℝ => Real.exp (4 * W_delta σ u)) volume (T₀ / 2) T₀ :=
        (hcont_f.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
      have hi2 : IntervalIntegrable (fun u : ℝ => Real.exp (4 * W_delta σ u)) volume T₀ (2 * T₀) :=
        (hcont_f.mono (Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc (by linarith)
      have hi3 : IntervalIntegrable (fun u : ℝ => Real.exp (4 * W_delta σ u)) volume (2 * T₀) (4 * T₀) :=
        (hcont_f.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
      rw [← intervalIntegral.integral_of_le (by linarith : T₀ / 2 ≤ 4 * T₀),
        ← intervalIntegral.integral_of_le (by linarith : T₀ / 2 ≤ T₀),
        ← intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀),
        ← intervalIntegral.integral_of_le (by linarith : 2 * T₀ ≤ 4 * T₀),
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
    rw [show 2 * (T₀ / 2) = T₀ by ring, show 2 * (2 * T₀) = 4 * T₀ by ring]
    simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    linarith
  have hσ_for : ∀ S : ℝ, T₀ / 2 ≤ S → (1 / 4 : ℝ) * (L_2 S) ^ (-2 : ℝ) ≤ σ := fun S hS => by
    have hL2_mono : L_2 (T₀ / 2) ≤ L_2 S := by
      unfold L_2
      have hT_half_gt1 : 1 < T₀ / 2 := by linarith
      have hlog_pos : 0 < Real.log (T₀ / 2) := Real.log_pos hT_half_gt1
      exact Real.log_le_log hlog_pos (Real.log_le_log (by positivity) hS)
    have hL2_pos_h : 0 < L_2 (T₀ / 2) := by
      have hTe_h : Real.exp (Real.exp (Real.exp 3)) ≤ T₀ / 2 := hTe_e3.trans (by linarith)
      unfold L_2
      have h1 : Real.exp (Real.exp 3) ≤ Real.log (T₀ / 2) := by
        rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hTe_h
      exact lt_of_lt_of_le (Real.exp_pos 3) (by rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) h1)
    have hL2_pos_S : 0 < L_2 S := lt_of_lt_of_le hL2_pos_h hL2_mono
    have h1 : (1 / 4 : ℝ) * (L_2 S) ^ (-2 : ℝ) ≤ (1 / 2 : ℝ) * (L_2 T₀) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hL2_pos_S.le, Real.rpow_neg hL2_pos_T.le, Real.rpow_two, Real.rpow_two]
      have hsq : (L_2 T₀) ^ 2 ≤ 2 * (L_2 S) ^ 2 := by
        calc (L_2 T₀) ^ 2 ≤ (Real.sqrt 2 * L_2 (T₀ / 2)) ^ 2 :=
              pow_le_pow_left₀ hL2_pos_T.le hL2_rt 2
          _ = 2 * (L_2 (T₀ / 2)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
          _ ≤ 2 * (L_2 S) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL2_pos_h.le hL2_mono 2) (by norm_num)
      rw [show (1 / 4 : ℝ) * ((L_2 S) ^ 2)⁻¹ = 1 / (4 * (L_2 S) ^ 2) by ring,
        show (1 / 2 : ℝ) * ((L_2 T₀) ^ 2)⁻¹ = 1 / (2 * (L_2 T₀) ^ 2) by ring]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact h1.trans hσ_lo
  have hL3_mono : ∀ {a b : ℝ}, T_e ≤ a → a ≤ b → L_3 a ≤ L_3 b := fun {a b} ha hab => by
    have ha3 : Real.exp (Real.exp (Real.exp 3)) ≤ a := hTe_e3.trans ha
    have h1 : Real.exp (Real.exp 3) ≤ Real.log a := by
      rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) ha3
    have h2 : Real.exp 3 ≤ L_2 a := by
      unfold L_2; rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) h1
    unfold L_3
    exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 3) h2)
      (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) h1) (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) ha3) hab))
  have hE1 := hEc hRH (T := T₀ / 2) (by linarith) (hσ_for (T₀ / 2) le_rfl) hσ_hi
  have hE2 := hEc hRH (T := T₀) (by linarith) (hσ_for T₀ (by linarith)) hσ_hi
  have hE3 := hEc hRH (T := 2 * T₀) (by linarith) (hσ_for (2 * T₀) (by linarith)) hσ_hi
  unfold E_cont at hE1 hE2 hE3
  have hI1 : ∫ u in Set.Icc (T₀ / 2) (2 * (T₀ / 2)), Real.exp (4 * W_delta σ u) ≤
      (T₀ / 2) * (C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) := by
    have h1 := (mul_le_mul_of_nonneg_left hE1 (by positivity : (0 : ℝ) ≤ T₀ / 2))
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [hL3_mono (by linarith : T_e ≤ T₀ / 2) (by linarith : T₀ / 2 ≤ 2 * T₀)])) hCe.le) (by positivity))
  have hI2 : ∫ u in Set.Icc T₀ (2 * T₀), Real.exp (4 * W_delta σ u) ≤
      T₀ * (C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) := by
    have h1 := (mul_le_mul_of_nonneg_left hE2 hT₀_pos.le)
    rw [← mul_assoc, mul_one_div_cancel hT₀_pos.ne', one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [hL3_mono (by linarith : T_e ≤ T₀) (by linarith : T₀ ≤ 2 * T₀)])) hCe.le) hT₀_pos.le)
  have hI3 : ∫ u in Set.Icc (2 * T₀) (2 * (2 * T₀)), Real.exp (4 * W_delta σ u) ≤
      (2 * T₀) * (C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) := by
    have h1 := (mul_le_mul_of_nonneg_left hE3 (by positivity : (0 : ℝ) ≤ 2 * T₀))
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h1; exact h1
  have hsum_all : (1 / T₀) * ∫ u in (T₀ - 1)..(2 * T₀ + 1), Real.exp (4 * W_delta σ u) ≤
      4 * C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀)) := by
    have htot : ∫ u in (T₀ - 1)..(2 * T₀ + 1), Real.exp (4 * W_delta σ u) ≤
        T₀ * (4 * C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) := by
      have h35 : (T₀ / 2 + T₀ + 2 * T₀) * (C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) ≤
          T₀ * (4 * C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) := by
        rw [show T₀ * (4 * C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) =
            (4 * T₀) * (C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ∫ u in (T₀ - 1)..(2 * T₀ + 1), Real.exp (4 * W_delta σ u)
          ≤ ((∫ u in Set.Icc (T₀ / 2) (2 * (T₀ / 2)), Real.exp (4 * W_delta σ u)) +
              (∫ u in Set.Icc T₀ (2 * T₀), Real.exp (4 * W_delta σ u))) +
              (∫ u in Set.Icc (2 * T₀) (2 * (2 * T₀)), Real.exp (4 * W_delta σ u)) := hsub_int
        _ ≤ (T₀ / 2) * (C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) +
              T₀ * (C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) +
              (2 * T₀) * (C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) :=
            add_le_add (add_le_add hI1 hI2) hI3
        _ = (T₀ / 2 + T₀ + 2 * T₀) * (C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) := by ring
        _ ≤ T₀ * (4 * C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀))) := h35
    have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / T₀)
    rwa [← mul_assoc, one_div_mul_cancel hT₀_pos.ne', one_mul] at hmul
  have hexp_shift : Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀)) ≤
      Real.exp (4 * (10 : ℝ) ^ 5) * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 T₀) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc (1 / T₀) * ∫ u in (T₀ - 1)..(2 * T₀ + 1), Real.exp (4 * W_delta σ u)
      ≤ 4 * C_e * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 (2 * T₀)) := hsum_all
    _ ≤ 4 * C_e * (Real.exp (4 * (10 : ℝ) ^ 5) * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 T₀)) :=
        mul_le_mul_of_nonneg_left hexp_shift (by positivity)
    _ = 4 * C_e * Real.exp (4 * (10 : ℝ) ^ 5) * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 T₀) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `BottomSliverMoment`: exercises
`rh_only_bottom_sliver_fourth_moment` under `RiemannHypothesis` alone. -/
example : ∃ C_bot T_bot : ℝ, 0 < C_bot ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_bot := by
  obtain ⟨C_bot, T_bot, hC, hT, _⟩ := rh_only_bottom_sliver_fourth_moment
  exact ⟨C_bot, T_bot, hC, hT⟩

end BallotBessel.OmniSqrt2
