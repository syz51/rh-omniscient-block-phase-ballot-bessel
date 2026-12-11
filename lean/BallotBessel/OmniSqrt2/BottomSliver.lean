/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.BottomSliverMoment
import HardGapBarrier1.SubharmonicDisk.T3C_OverlapAndHolder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Pillar 2: Zero-Hard-Gap Bottom Sliver `[0, 2 L₃]` Bound

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s,
zero `HardGap` hypotheses!) formalization of `bottom_sliver_zero_hardgap_bound`: wires
`BottomSliverMoment.rh_only_bottom_sliver_fourth_moment` and
`T3C_OverlapAndHolder.disk_union_holder_bound_rect` at `p = 2` with Cauchy–Schwarz on
`s ∈ [0, 2 L₃]` to prove `(1 / T₀) ∑_{t ∈ B} (omniLaplaceBot T₀ t)² < ε` past
`Δ_M ≥ exp(c_b √(L₂ T₀ * L₄ T₀))` under `RiemannHypothesis` alone.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1.SubharmonicDisk
  (diskUnion disk_union_holder_bound_rect volume_real_diskUnion_eq_and_le
   continuousOn_zeta_inv_rpow_rectC)

namespace BallotBessel.OmniSqrt2

noncomputable section
/-- **Pillar 2 Headline — Zero-Hard-Gap Bottom Sliver `[0, 2 L₃]` Bound (`bottom_sliver_zero_hardgap_bound`):**
Under **`RiemannHypothesis` alone (ZERO `HardGap`!)**, for EVERY `c_b > 0` (in particular
`c_b = 2 √2`) and EVERY `ε > 0`, there exists `T_ε ≥ exp(exp(exp 3))` such that for all `T₀ ≥ T_ε`,
all `Δ_M ≥ exp(c_b * √(L_2 T₀ * L_4 T₀))`, and EVERY `Δ_M`-separated finite set `B ⊆ [T₀, 2 T₀]`:
`(1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t)² < ε`. -/
theorem bottom_sliver_zero_hardgap_bound {c_b ε : ℝ} (hcb : 0 < c_b) (hε : 0 < ε) :
    ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      (RiemannHypothesis → ∀ {T₀ Δ_M : ℝ} {B : Finset ℝ},
        T_ε ≤ T₀ → Real.exp (c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) ≤ Δ_M →
        (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
        (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
        (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t) ^ 2 < ε) := by
  obtain ⟨C_bot, T_bot, hCbot, hTbot_e3, h4th⟩ := rh_only_bottom_sliver_fourth_moment
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hL4_top : Tendsto L_4 atTop atTop := Real.tendsto_log_atTop.comp hL3_top
  have htend_decay : Tendsto (fun T₀ : ℝ =>
      8 * Real.sqrt C_bot * Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀)))
      atTop (𝓝 0) := by
    have hrat : Tendsto (fun T₀ : ℝ => L_3 T₀ / Real.sqrt (L_2 T₀)) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp hL2_top
      refine h.congr' ?_
      filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop 1)] with T hT
      simp only [Function.comp_apply, L_3, Real.sqrt_eq_rpow]
    have hexp_neg : Tendsto (fun T₀ : ℝ =>
        2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) atTop atBot := by
      have hdom : Tendsto (fun T₀ : ℝ => -((1 / 4 : ℝ) * c_b * Real.sqrt (L_2 T₀))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((Real.tendsto_sqrt_atTop.comp hL2_top).const_mul_atTop (by positivity))
      refine Filter.tendsto_atBot_mono' atTop ?_ hdom
      filter_upwards [(tendsto_order.mp hrat).2 (c_b / (8 * (10 : ℝ) ^ 5)) (by positivity),
        hL4_top.eventually (Filter.eventually_ge_atTop 1),
        hL2_top.eventually (Filter.eventually_ge_atTop 1)] with T₀ h1 hL4 hL2
      have hrt_le : Real.sqrt (L_2 T₀) ≤ Real.sqrt (L_2 T₀ * L_4 T₀) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h1' := (div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith : 0 < L_2 T₀))).mp h1
      have h2 : 2 * (10 : ℝ) ^ 5 * L_3 T₀ ≤ (1 / 4 : ℝ) * c_b * Real.sqrt (L_2 T₀) := by linarith
      nlinarith
    simpa using (Real.tendsto_exp_atBot.comp hexp_neg).const_mul (8 * Real.sqrt C_bot)
  have hev_dom : ∀ᶠ T₀ : ℝ in atTop,
      Real.exp (c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) ≤ T₀ ∧
      1 ≤ Real.exp (c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) := by
    have hsub : Tendsto (fun T₀ : ℝ => c_b * Real.sqrt (L_2 T₀ * L_4 T₀) / Real.log T₀) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
      have h2 : Tendsto (fun T₀ : ℝ => c_b * (L_2 T₀ / (Real.log T₀) ^ (1 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero, L_2] using h1.const_mul c_b
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with T hT
        have hlog_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 1)
          (by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hT)
        positivity
      · filter_upwards [hL4_top.eventually (Filter.eventually_ge_atTop 1),
          hL2_top.eventually (Filter.eventually_ge_atTop 1),
          Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with T₀ hL4 hL2 hTe
        have hlog_pos : 0 < Real.log T₀ := lt_of_lt_of_le (Real.exp_pos 1)
          (by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hTe)
        have hL3_le : L_3 T₀ ≤ L_2 T₀ := Real.log_le_self (by linarith)
        have hL4_le : L_4 T₀ ≤ L_2 T₀ := (Real.log_le_self (by unfold L_3; exact Real.log_nonneg hL2)).trans hL3_le
        have hrt : Real.sqrt (L_2 T₀ * L_4 T₀) ≤ L_2 T₀ := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        rw [Real.rpow_one, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrt hlog_pos.le) hcb.le
    filter_upwards [(tendsto_order.mp hsub).2 1 zero_lt_one,
      Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with T₀ h1 hTe
    have hlog_pos : 0 < Real.log T₀ := lt_of_lt_of_le (Real.exp_pos 1) (by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hTe)
    have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos _) hTe
    refine ⟨?_, Real.one_le_exp (by positivity)⟩
    conv_rhs => rw [← Real.exp_log hT_pos]
    exact Real.exp_le_exp.mpr ((div_lt_one hlog_pos).mp h1).le
  obtain ⟨T_ε, hT_ε⟩ := Filter.eventually_atTop.mp
    (((Filter.eventually_ge_atTop (max T_bot 10)).and hev_dom).and ((tendsto_order.mp htend_decay).2 ε hε))
  refine ⟨max T_ε (Real.exp (Real.exp (Real.exp 3))), le_max_right _ _,
    fun hRH {T₀ Δ_M B} hT₀ hΔ_lb hB hsep => ?_⟩
  obtain ⟨⟨hTbot10, ⟨hexp_le_T0, hexp_ge1⟩⟩, hdec_lt⟩ := hT_ε T₀ (le_trans (le_max_left _ _) hT₀)
  have hTbot_le : T_bot ≤ T₀ := le_trans (le_max_left _ _) hTbot10
  have hT₀_ge10 : 10 ≤ T₀ := le_trans (le_max_right _ _) hTbot10
  have hT₀_pos : 0 < T₀ := by linarith
  have hΔ_ge1 : 1 ≤ Δ_M := hexp_ge1.trans hΔ_lb
  have hΔ_pos : 0 < Δ_M := by linarith
  set a : ℝ := Real.exp (-(2 * L_3 T₀))
  have hL2_pos : 0 < L_2 T₀ := by
    unfold L_2
    have h1 : Real.exp (Real.exp 3) ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp (Real.exp 3))]
      exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hT₀)
    have h2 : Real.exp 3 ≤ Real.log (Real.log T₀) := by
      rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) h1
    exact lt_of_lt_of_le (Real.exp_pos 3) h2
  have ha_eq : a = (L_2 T₀) ^ (-2 : ℝ) := by
    dsimp only [a]; rw [← Real.exp_log hL2_pos, ← Real.exp_mul]; unfold L_3; congr 1; ring
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_le1 : a ≤ 1 := by
    dsimp only [a]; refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ L_3 T₀ := Real.log_nonneg (by
      have h1 : Real.exp (Real.exp 3) ≤ Real.log T₀ := by
        rw [← Real.log_exp (Real.exp (Real.exp 3))]
        exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hT₀)
      have h2 : Real.exp 3 ≤ L_2 T₀ := by unfold L_2; rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) h1
      linarith [Real.add_one_le_exp 3])
    linarith
  -- Step 1: Pointwise Cauchy–Schwarz on `omniLaplaceBot T₀ t`
  have hcs : ∀ t ∈ B, (omniLaplaceBot T₀ t) ^ 2 ≤
      ∫ α in a..1, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := fun t ht => by
    have hL3_nn : 0 ≤ L_3 T₀ := Real.log_nonneg (by
      have h1 : Real.exp (Real.exp 3) ≤ Real.log T₀ := by
        rw [← Real.log_exp (Real.exp (Real.exp 3))]
        exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hT₀)
      have h2 : Real.exp 3 ≤ L_2 T₀ := by unfold L_2; rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) h1
      linarith [Real.add_one_le_exp 3])
    unfold omniLaplaceBot
    rw [omniLaplaceSeg_eq_alpha_integral hRH le_rfl (by linarith) (by linarith [(hB t ht).1]), neg_zero, Real.exp_zero,
      show Real.exp (-(2 * L_3 T₀)) = a from rfl]
    have hcont1 : ContinuousOn (fun α : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
        (Set.Icc a 1) := by
      have hc := continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + a) (b := 1 / 2 + 1)
        (u₁ := t) (u₂ := t) (p := 1 / 2) (by linarith) (by linarith [(hB t ht).1])
      have hcomp : ContinuousOn (fun α : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * (1 / 2 : ℝ))))
          (Set.Icc a 1) :=
        hc.comp (by fun_prop : Continuous fun α : ℝ => (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)).continuousOn
          (fun α ⟨hα1, hα2⟩ => ⟨⟨by simp [hα1], by simp [hα2]⟩, ⟨by simp, by simp⟩⟩)
      exact hcomp.congr fun α _ => by norm_num
    have hsq_eq : ∀ α : ℝ, (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)) ^ 2 =
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := fun α => by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    set f : ℝ → ℝ := fun α => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)
    have hf_int : IntervalIntegrable f volume a 1 := hcont1.intervalIntegrable_of_Icc ha_le1
    have hf2_int : IntervalIntegrable (fun α => f α ^ 2) volume a 1 :=
      (hcont1.pow 2).intervalIntegrable_of_Icc ha_le1
    have hcs_int : (∫ α in a..1, f α) ^ 2 ≤ (1 - a) * ∫ α in a..1, f α ^ 2 := by
      rcases eq_or_lt_of_le ha_le1 with ha1 | ha_lt1
      · rw [ha1]; simp
      · set c : ℝ := (∫ α in a..1, f α) / (1 - a)
        have h1a : 0 < 1 - a := by linarith
        have hq : 0 ≤ ∫ α in a..1, (f α - c) ^ 2 :=
          intervalIntegral.integral_nonneg ha_le1 fun _ _ => sq_nonneg _
        have hexp : ∫ α in a..1, (f α - c) ^ 2 =
            (∫ α in a..1, f α ^ 2) - 2 * c * (∫ α in a..1, f α) + c ^ 2 * (1 - a) := by
          have hrew : (fun α => (f α - c) ^ 2) = fun α => (f α ^ 2 - (2 * c) * f α) + c ^ 2 := by ext α; ring
          rw [hrew, intervalIntegral.integral_add (hf2_int.sub (hf_int.const_mul (2 * c))) intervalIntegrable_const,
            intervalIntegral.integral_sub hf2_int (hf_int.const_mul (2 * c)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
          ring
        rw [hexp] at hq
        have hc_mul : c * (1 - a) = ∫ α in a..1, f α := div_mul_cancel₀ _ h1a.ne'
        have hmul := mul_le_mul_of_nonneg_right hq h1a.le
        have halg : ((∫ α in a..1, f α ^ 2) - 2 * c * (∫ α in a..1, f α) + c ^ 2 * (1 - a)) * (1 - a) =
            (1 - a) * (∫ α in a..1, f α ^ 2) - (∫ α in a..1, f α) ^ 2 := by
          nlinarith [hc_mul]
        linarith
    have hcs_int' : (∫ α in a..1, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)) ^ 2 ≤
        (1 - a) * ∫ α in a..1, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
      simpa only [f, hsq_eq] using hcs_int
    have h1ma : 1 - a ≤ 1 := by linarith
    have hint_nn : 0 ≤ ∫ α in a..1, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) :=
      intervalIntegral.integral_nonneg ha_le1 fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    have hfinal : (1 - a) * ∫ α in a..1, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
        1 * ∫ α in a..1, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_right h1ma hint_nn
    have hcomb := hcs_int'.trans hfinal
    rwa [one_mul] at hcomb
  -- Step 2: Pointwise-in-`α` bound on `(1 / T₀) ∑_{t ∈ B} ‖ζ(1/2 + α + i t)‖⁻²` via `disk_union_holder_bound_rect` at `p = 2`
  have hα_bd : ∀ α ∈ Set.Icc a 1,
      (1 / T₀) * ∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
        4 * Real.sqrt C_bot * α ^ (-(1 / 2 : ℝ)) *
          Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) := fun α hα => by
    have hα_pos : 0 < α := lt_of_lt_of_le ha_pos hα.1
    have hdisk := disk_union_holder_bound_rect hRH (T₀ := T₀) (Δ_M := Δ_M) (α := α)
      (u₁ := T₀ - 1) (u₂ := 2 * T₀ + 1) (p := 2) hT₀_pos hΔ_pos hα_pos (hα.2.trans hΔ_ge1)
      (by linarith) (by linarith) (by norm_num)
      (fun t ht => by linarith [(hB t ht).1])
      (fun t ht => ⟨by linarith [(hB t ht).1, hα.2], by linarith [(hB t ht).2, hα.2]⟩) hsep
    have hvol := (volume_real_diskUnion_eq_and_le hT₀_pos.le hα_pos hΔ_pos (hα.2.trans hΔ_ge1) hB hsep).2
    have hvol_div : volume.real (diskUnion B α) / T₀ ≤
        (Real.pi * α ^ 2 / 2) * Real.exp (-(c_b * Real.sqrt (L_2 T₀ * L_4 T₀))) := by
      have h1 : (T₀ / Δ_M + 1) / T₀ = 1 / Δ_M + 1 / T₀ := by field_simp [hT₀_pos.ne', hΔ_pos.ne']
      have h2 : 1 / Δ_M + 1 / T₀ ≤ 2 * Real.exp (-(c_b * Real.sqrt (L_2 T₀ * L_4 T₀))) := by
        rw [Real.exp_neg, show 2 * (Real.exp (c_b * Real.sqrt (L_2 T₀ * L_4 T₀)))⁻¹ =
          1 / Real.exp (c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) + 1 / Real.exp (c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) by ring]
        exact add_le_add (one_div_le_one_div_of_le (Real.exp_pos _) hΔ_lb)
          (one_div_le_one_div_of_le (Real.exp_pos _) hexp_le_T0)
      calc volume.real (diskUnion B α) / T₀
          ≤ (Real.pi * α ^ 2 / 4) * ((T₀ / Δ_M + 1) / T₀) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hvol hT₀_pos.le
        _ ≤ (Real.pi * α ^ 2 / 4) * (2 * Real.exp (-(c_b * Real.sqrt (L_2 T₀ * L_4 T₀)))) := by
            rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (Real.pi * α ^ 2 / 2) * Real.exp (-(c_b * Real.sqrt (L_2 T₀ * L_4 T₀))) := by ring
    have hinner : ∫ σ in (α / 2)..(3 * α / 2),
          ((1 / T₀) * ∫ u in (T₀ - 1)..(2 * T₀ + 1),
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ)))) ≤
        α * (C_bot * Real.exp (4 * (10 : ℝ) ^ 5 * L_3 T₀)) := by
      have hint_in : IntervalIntegrable (fun σ : ℝ => (1 / T₀) * ∫ u in (T₀ - 1)..(2 * T₀ + 1),
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))
          volume (α / 2) (3 * α / 2) := by
        have hc := continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + α / 2) (b := 1 / 2 + 3 * α / 2)
          (u₁ := T₀ - 1) (u₂ := 2 * T₀ + 1) (p := 2) (by linarith) (by linarith)
        have hcont2 : ContinuousOn (fun p : ℝ × ℝ =>
            ‖riemannZeta (((1 / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))
            (Set.Icc (α / 2) (3 * α / 2) ×ˢ Set.Icc (T₀ - 1) (2 * T₀ + 1)) :=
          hc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (((1 / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)).continuousOn
            (fun p hp => ⟨⟨by simp [hp.1.1], by simp [hp.1.2]⟩, ⟨by simp [hp.2.1], by simp [hp.2.2]⟩⟩)
        have hint_rect : Integrable (fun p : ℝ × ℝ =>
            ‖riemannZeta (((1 / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))
            ((volume.restrict (Set.Icc (α / 2) (3 * α / 2))).prod (volume.restrict (Set.Icc (T₀ - 1) (2 * T₀ + 1)))) := by
          rw [Measure.prod_restrict]
          exact hcont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        have hint_σ : IntegrableOn (fun σ : ℝ => (1 / T₀) * ∫ u in Set.Icc (T₀ - 1) (2 * T₀ + 1),
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))
            (Set.Icc (α / 2) (3 * α / 2)) volume :=
          hint_rect.integral_prod_left.const_mul (1 / T₀)
        have heq_f : (fun σ : ℝ => (1 / T₀) * ∫ u in (T₀ - 1)..(2 * T₀ + 1),
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ)))) =
            (fun σ : ℝ => (1 / T₀) * ∫ u in Set.Icc (T₀ - 1) (2 * T₀ + 1),
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ)))) := by
          ext σ; rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [heq_f]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
          (hint_σ.mono_set Set.Ioc_subset_Icc_self)
      have hle_c := intervalIntegral.integral_mono_on (by linarith : α / 2 ≤ 3 * α / 2)
        hint_in intervalIntegrable_const fun σ hσ => by
          have hσ_lo' : (1 / 2 : ℝ) * (L_2 T₀) ^ (-2 : ℝ) ≤ σ := by rw [← ha_eq]; linarith [hσ.1, hα.1]
          have h4 := h4th hRH hTbot_le hσ_lo' (by linarith [hσ.2, hα.2])
          simpa only [show -(2 * (2 : ℝ)) = (-4 : ℝ) by norm_num] using h4
      rw [intervalIntegral.integral_const, smul_eq_mul, show 3 * α / 2 - α / 2 = α by ring] at hle_c
      exact hle_c
    refine hdisk.trans ?_
    have hexp1 : (1 - 1 / (2 : ℝ)) = 1 / 2 := by norm_num
    rw [hexp1]
    have hpow1 : (volume.real (diskUnion B α) / T₀) ^ (1 / 2 : ℝ) ≤
        Real.sqrt (Real.pi / 2) * α * Real.exp (-((1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀))) := by
      refine (Real.rpow_le_rpow (by positivity) hvol_div (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
        show Real.pi * α ^ 2 / 2 = (Real.pi / 2) * α ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hα_pos.le,
        Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
      congr 1; congr 1; ring
    have hpow2 : (∫ σ in (α / 2)..(3 * α / 2),
          ((1 / T₀) * ∫ u in (T₀ - 1)..(2 * T₀ + 1),
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))) ^ (1 / 2 : ℝ) ≤
        Real.sqrt α * Real.sqrt C_bot * Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀) := by
      have hint_nn : 0 ≤ ∫ σ in (α / 2)..(3 * α / 2),
          ((1 / T₀) * ∫ u in (T₀ - 1)..(2 * T₀ + 1),
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ)))) :=
        intervalIntegral.integral_nonneg (by linarith) fun σ _ =>
          mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      refine (Real.rpow_le_rpow hint_nn hinner (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hα_pos.le, Real.sqrt_mul hCbot.le,
        Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul, ← mul_assoc]
      congr 1; congr 1; ring
    have hconst : (4 / (Real.pi * α ^ 2)) * (Real.sqrt (Real.pi / 2) * α) * Real.sqrt α ≤
        4 * α ^ (-(1 / 2 : ℝ)) := by
      have hpi : Real.sqrt (Real.pi / 2) / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos, Real.sqrt_le_left Real.pi_pos.le]
        nlinarith only [Real.pi_gt_three]
      have halg : (4 / (Real.pi * α ^ 2)) * (Real.sqrt (Real.pi / 2) * α) * Real.sqrt α =
          4 * (Real.sqrt (Real.pi / 2) / Real.pi) * α ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hα_pos.le, ← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
        field_simp [Real.pi_pos.ne', hα_pos.ne', (Real.sqrt_pos.mpr hα_pos).ne']
        nlinarith only [hsq]
      rw [halg, show 4 * α ^ (-(1 / 2 : ℝ)) = 4 * 1 * α ^ (-(1 / 2 : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by norm_num))
        (Real.rpow_nonneg hα_pos.le _)
    have hpow2_nn : 0 ≤ (∫ σ in (α / 2)..(3 * α / 2),
          ((1 / T₀) * ∫ u in (T₀ - 1)..(2 * T₀ + 1),
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) _
    calc (4 / (Real.pi * α ^ 2)) * (volume.real (diskUnion B α) / T₀) ^ (1 / 2 : ℝ) *
            (∫ σ in (α / 2)..(3 * α / 2), _) ^ (1 / 2 : ℝ)
        ≤ (4 / (Real.pi * α ^ 2)) * (Real.sqrt (Real.pi / 2) * α * Real.exp (-((1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀)))) *
            (Real.sqrt α * Real.sqrt C_bot * Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hpow2 hpow2_nn (by positivity)
      _ = ((4 / (Real.pi * α ^ 2)) * (Real.sqrt (Real.pi / 2) * α) * Real.sqrt α) * Real.sqrt C_bot *
            Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ 4 * α ^ (-(1 / 2 : ℝ)) * Real.sqrt C_bot *
            Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      _ = 4 * Real.sqrt C_bot * α ^ (-(1 / 2 : ℝ)) *
            Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) := by ring
  -- Step 3: Integrate over `α ∈ [a, 1]` using `∫_a^1 α^{-1/2} dα ≤ 2`
  have hcont_sum : ∀ t ∈ B, ContinuousOn (fun α : ℝ =>
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) (Set.Icc a 1) := fun t ht => by
    have hc := continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + a) (b := 1 / 2 + 1)
      (u₁ := t) (u₂ := t) (p := 1) (by linarith) (by linarith [(hB t ht).1])
    exact (hc.comp (by fun_prop : Continuous fun α : ℝ => (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)).continuousOn
      (fun α hα => ⟨⟨by simp [hα.1], by simp [hα.2]⟩, ⟨by simp, by simp⟩⟩)).congr fun α _ => by norm_num
  have hint_rpow : ∫ α in a..1, α ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    have h1 := integral_rpow (a := a) (b := 1) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
    rw [h1, Real.one_rpow]
    have hnn : 0 ≤ a ^ (-(1 / 2 : ℝ) + 1) := Real.rpow_nonneg ha_pos.le _
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hnn ⊢
    linarith
  have htot : (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t) ^ 2 ≤
      8 * Real.sqrt C_bot * Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) := by
    have hsum_int : ∫ α in a..1, ∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) =
        ∑ t ∈ B, ∫ α in a..1, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
      simp_rw [intervalIntegral.integral_of_le ha_le1]
      exact MeasureTheory.integral_finsetSum B fun t ht =>
        (hcont_sum t ht).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hcont_tot : ContinuousOn (fun α : ℝ => ∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
        (Set.Icc a 1) := by
      have h : ∀ S : Finset ℝ, (∀ t ∈ S, ContinuousOn (fun α : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) (Set.Icc a 1)) →
          ContinuousOn (fun α : ℝ => ∑ t ∈ S, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) (Set.Icc a 1) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert x s hxs ih =>
          simp_rw [Finset.sum_insert hxs]
          exact (hS x (Finset.mem_insert_self x s)).add (ih fun y hy => hS y (Finset.mem_insert_of_mem hy))
      exact h B hcont_sum
    calc (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t) ^ 2
        ≤ (1 / T₀) * ∑ t ∈ B, ∫ α in a..1, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcs) (by positivity)
      _ = ∫ α in a..1, ((1 / T₀) * ∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) := by
          rw [← hsum_int, ← intervalIntegral.integral_const_mul]
      _ ≤ ∫ α in a..1, (4 * Real.sqrt C_bot * α ^ (-(1 / 2 : ℝ)) *
            Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀))) := by
          refine intervalIntegral.integral_mono_on ha_le1
            ((continuousOn_const.mul hcont_tot).intervalIntegrable_of_Icc ha_le1)
            ?_ (fun α hα => hα_bd α hα)
          have hr : ContinuousOn (fun α : ℝ => α ^ (-(1 / 2 : ℝ))) (Set.Icc a 1) :=
            continuousOn_id.rpow_const fun α hα => Or.inl (lt_of_lt_of_le ha_pos hα.1).ne'
          exact ((continuousOn_const.mul hr).mul continuousOn_const).intervalIntegrable_of_Icc ha_le1
      _ = (4 * Real.sqrt C_bot * Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀))) *
            ∫ α in a..1, α ^ (-(1 / 2 : ℝ)) := by
          have hrew : (fun α : ℝ => 4 * Real.sqrt C_bot * α ^ (-(1 / 2 : ℝ)) *
              Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀))) =
            fun α : ℝ => (4 * Real.sqrt C_bot * Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀))) *
              α ^ (-(1 / 2 : ℝ)) := by ext α; ring
          rw [hrew, intervalIntegral.integral_const_mul]
      _ ≤ (4 * Real.sqrt C_bot * Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀))) * 2 :=
          mul_le_mul_of_nonneg_left hint_rpow (by positivity)
      _ = 8 * Real.sqrt C_bot * Real.exp (2 * (10 : ℝ) ^ 5 * L_3 T₀ - (1 / 2 : ℝ) * c_b * Real.sqrt (L_2 T₀ * L_4 T₀)) := by ring
  exact lt_of_le_of_lt htot hdec_lt

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `BottomSliver`: exercises `bottom_sliver_zero_hardgap_bound`
at `c_b = 2 * √2` and `ε = 1 / 6` under `RiemannHypothesis` alone (zero `HardGap`). -/
example :
    ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      (RiemannHypothesis → ∀ {T₀ Δ_M : ℝ} {B : Finset ℝ},
        T_ε ≤ T₀ → Real.exp (2 * Real.sqrt 2 * Real.sqrt (L_2 T₀ * L_4 T₀)) ≤ Δ_M →
        (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
        (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
        (1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t) ^ 2 < 1 / 6) :=
  bottom_sliver_zero_hardgap_bound (by positivity) (by norm_num)

end BallotBessel.OmniSqrt2
