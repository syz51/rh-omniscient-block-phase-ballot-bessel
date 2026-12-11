/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MidWindowBadLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Global Vanishing of the Bad-Residual & High-Prime-Square Sliver

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero `HardGap`):
Combines `MidWindowBadSplit.omniLaplaceMidBad_sq_le_sum_integral`,
`MidWindowExtremeCrush.fixed_sigma_extreme_set_crush`, and `MidWindowBadLocal`
to prove `mid_window_bad_R_and_Q_vanish`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open BallotBessel.CZCover (topSliverM0)

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma integrable_sum_finset_bv {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by ext x; exact Finset.sum_insert ha
    rw [hrew]; exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset_bv {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a t)) (integrable_sum_finset_bv t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

set_option maxHeartbeats 1600000 in

/-- **RH-Only Vanishing of the Bad-Residual & High-Prime-Square Sliver (`mid_window_bad_R_and_Q_vanish`):**
Under `RiemannHypothesis` alone (zero `HardGap`), on `B' = B \ midExtremeBadSet T₀ B` for every
`1`-separated `B ⊆ [T₀, 2 T₀]` obeying `HasMidBLD T₀ (topSliverM0 T₀) t`,
`(1 / T₀) ∑_{t ∈ B'} (omniLaplaceMidBad T₀ t)² ≤ exp (-L₃ T₀)`. -/
theorem mid_window_bad_R_and_Q_vanish :
    ∃ T_bad : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_bad ∧
      (RiemannHypothesis → ∀ {T₀ : ℝ} {B : Finset ℝ},
        T_bad ≤ T₀ →
        (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
        (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        (∀ t ∈ B, HasMidBLD T₀ (topSliverM0 T₀) t) →
        (1 / T₀) * ∑ t ∈ B \ midExtremeBadSet T₀ B, (omniLaplaceMidBad T₀ t) ^ 2 ≤
          Real.exp (-(L_3 T₀))) := by
  obtain ⟨C_mv, hCmv, hsob⟩ := sobolev_dirichlet_poly_card_tail
  obtain ⟨C_fx, T_fx, hCfx, _, hcrush⟩ := fixed_sigma_extreme_set_crush
  obtain ⟨C_U, T_bfh, hCU, _, hbfh⟩ := bfh_window_rh_only_majorant
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hL3_div_L2 : Tendsto (fun T : ℝ => L_3 T / L_2 T) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp hL2_top
    refine h.congr' ?_
    filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop 1)] with T hT
    simp only [Function.comp_apply, L_3, Real.rpow_one]
  have hpref_t : Tendsto (fun T₀ : ℝ =>
      2 * (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) *
        Real.exp (-100 * (L_2 T₀) ^ 2 + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ =>
        (10 ^ 12 * (1 + C_mv)) * Real.exp (10 * x - 100 * x ^ 2)) atTop (𝓝 0) := by
      have hx : Tendsto (fun x : ℝ => 10 * x - 100 * x ^ 2) atTop atBot := by
        refine Filter.tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp tendsto_id)
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        show 10 * x - 100 * x ^ 2 ≤ -x; nlinarith only [hx]
      simpa using (Real.tendsto_exp_atBot.comp hx).const_mul (10 ^ 12 * (1 + C_mv))
    refine squeeze_zero' ?_ ?_ (h1.comp hL2_top)
    · filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ)] with T₀ hT
      have hlog_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith only [hT])
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ),
        hL2_top.eventually (Filter.eventually_ge_atTop 100)] with T₀ hT hL2
      have hlogT : Real.log T₀ = Real.exp (L_2 T₀) := by unfold L_2; exact (Real.exp_log (Real.log_pos (by linarith only [hT]))).symm
      have hpoly : 2 * (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) * Real.exp 1 ≤
          (10 ^ 12 * (1 + C_mv)) * Real.exp (10 * L_2 T₀) := by
        have hp9 : (200 * (L_2 T₀) ^ 2) ^ 2 + 1 ≤ 10 ^ 6 * Real.exp (9 * L_2 T₀) := by
          have he : (L_2 T₀) ^ 4 ≤ Real.exp (9 * L_2 T₀) := by
            have h1 := Real.add_one_le_exp (L_2 T₀)
            have h4 : (L_2 T₀) ^ 4 ≤ (Real.exp (L_2 T₀)) ^ 4 := pow_le_pow_left₀ (by linarith only [hL2]) (by linarith only [h1]) 4
            rw [← Real.exp_nat_mul] at h4
            exact h4.trans (Real.exp_le_exp.mpr (by push_cast; linarith only [hL2]))
          have hL4_pos : 1 ≤ (L_2 T₀) ^ 4 := one_le_pow₀ (by linarith only [hL2])
          nlinarith only [he, hL4_pos]
        have hmul : Real.exp (9 * L_2 T₀) * Real.exp (L_2 T₀) = Real.exp (10 * L_2 T₀) := by
          rw [← Real.exp_add]; congr 1; ring
        have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        have h1C : 0 ≤ 1 + C_mv := by linarith only [hCmv]
        have heL2 : 0 ≤ Real.exp (L_2 T₀) := (Real.exp_pos _).le
        have he10 : 0 ≤ Real.exp (10 * L_2 T₀) := (Real.exp_pos _).le
        have hstep1 : ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * Real.exp (L_2 T₀) ≤ 10 ^ 6 * Real.exp (10 * L_2 T₀) := by
          calc ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * Real.exp (L_2 T₀)
              ≤ (10 ^ 6 * Real.exp (9 * L_2 T₀)) * Real.exp (L_2 T₀) := mul_le_mul_of_nonneg_right hp9 heL2
            _ = 10 ^ 6 * (Real.exp (9 * L_2 T₀) * Real.exp (L_2 T₀)) := by ring
            _ = 10 ^ 6 * Real.exp (10 * L_2 T₀) := by rw [hmul]
        rw [hlogT]
        calc 2 * (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.exp (L_2 T₀))) * Real.exp 1
            = (128 * Real.exp 1 * (1 + C_mv)) * (((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * Real.exp (L_2 T₀)) := by ring
          _ ≤ (10 ^ 6 * (1 + C_mv)) * (10 ^ 6 * Real.exp (10 * L_2 T₀)) :=
              mul_le_mul (by nlinarith only [he1, h1C]) hstep1 (by positivity) (by positivity)
          _ = (10 ^ 12 * (1 + C_mv)) * Real.exp (10 * L_2 T₀) := by ring
      have hadd : Real.exp (-100 * (L_2 T₀) ^ 2 + 1) = Real.exp 1 * Real.exp (-100 * (L_2 T₀) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hcomb : Real.exp (10 * L_2 T₀) * Real.exp (-100 * (L_2 T₀) ^ 2) = Real.exp (10 * L_2 T₀ - 100 * (L_2 T₀) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [Function.comp_apply]
      rw [hadd, ← mul_assoc]
      calc _ ≤ ((10 ^ 12 * (1 + C_mv)) * Real.exp (10 * L_2 T₀)) * Real.exp (-100 * (L_2 T₀) ^ 2) :=
            mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
        _ = (10 ^ 12 * (1 + C_mv)) * (Real.exp (10 * L_2 T₀) * Real.exp (-100 * (L_2 T₀) ^ 2)) := by ring
        _ = _ := by rw [hcomb]
  have hmain_t : Tendsto (fun T₀ : ℝ =>
      16 * (2 + 10 * L_2 T₀ + 40000 * (1 + Real.sqrt (L_3 T₀) / 200) ^ 2) *
        Real.exp (-5000 * L_3 T₀ + 2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U) +
          24 + 4000 * (1 + Real.sqrt (L_3 T₀) / 200) + 40000 + L_3 T₀)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ =>
        (10 ^ 6 * Real.exp (2 * C_U + 45000)) * Real.exp (-4000 * u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-4000 : ℝ) < 0))).const_mul _
    refine squeeze_zero' ?_ ?_ (h1.comp hL3_top)
    · filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with T₀ hL2
      have : 0 ≤ L_2 T₀ := by linarith only [hL2]
      positivity
    · filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop (10 ^ 8 : ℝ)),
        hL3_top.eventually (Filter.eventually_ge_atTop (100 : ℝ))] with T₀ hL2 hL3
      have hL2_eq : L_2 T₀ = Real.exp (L_3 T₀) := by unfold L_3; exact (Real.exp_log (by linarith only [hL2])).symm
      have hsq_le : Real.sqrt (L_3 T₀) ≤ L_3 T₀ := by rw [Real.sqrt_le_left (by linarith only [hL3])]; nlinarith only [hL3]
      have hpref_le : 16 * (2 + 10 * L_2 T₀ + 40000 * (1 + Real.sqrt (L_3 T₀) / 200) ^ 2) ≤ 10 ^ 6 * Real.exp (2 * L_3 T₀) := by
        have he2 : (L_3 T₀) ^ 2 ≤ Real.exp (2 * L_3 T₀) := by
          have h1 := Real.add_one_le_exp (L_3 T₀)
          have h2 := pow_le_pow_left₀ (by linarith only [hL3]) (by linarith only [h1] : L_3 T₀ ≤ Real.exp (L_3 T₀)) 2
          rw [← Real.exp_nat_mul] at h2; simpa using h2
        have he12 : Real.exp (L_3 T₀) ≤ Real.exp (2 * L_3 T₀) := Real.exp_le_exp.mpr (by linarith only [hL3])
        rw [hL2_eq]; nlinarith only [he2, he12, hsq_le, hL3, Real.sqrt_nonneg (L_3 T₀)]
      dsimp only [Function.comp_apply]
      calc _ ≤ (10 ^ 6 * Real.exp (2 * L_3 T₀)) * Real.exp (2 * C_U + 45000 - 4500 * L_3 T₀) :=
            mul_le_mul hpref_le (Real.exp_le_exp.mpr (by nlinarith only [hsq_le, hL3])) (Real.exp_pos _).le (by positivity)
        _ = (10 ^ 6 * Real.exp (2 * C_U + 45000)) * Real.exp (2 * L_3 T₀ - 4500 * L_3 T₀) := by
            rw [show 2 * C_U + 45000 - 4500 * L_3 T₀ = (2 * C_U + 45000) + (-4500 * L_3 T₀) by ring, Real.exp_add (2 * C_U + 45000),
              show 2 * L_3 T₀ - 4500 * L_3 T₀ = 2 * L_3 T₀ + (-4500 * L_3 T₀) by ring, Real.exp_add (2 * L_3 T₀)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hL3])) (by positivity)
  have hmv_t : Tendsto (fun T₀ : ℝ =>
      16 * Real.exp (2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U) + 5000 * L_3 T₀) *
        (2 * Real.exp (Real.log T₀ / 2) / (T₀ - 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T₀ : ℝ => (64 * Real.exp (2 * C_U + 500)) * Real.exp (-Real.log T₀ / 4)) atTop (𝓝 0) := by
      have hx : Tendsto (fun T₀ : ℝ => -Real.log T₀ / 4) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop).atBot_div_const (by norm_num : (0 : ℝ) < 4)
      simpa using (Real.tendsto_exp_atBot.comp hx).const_mul _
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ)] with T₀ hT
      have : 0 < T₀ - 1 := by linarith only [hT]
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ),
        hL2_top.eventually (Filter.eventually_ge_atTop (10 ^ 8 : ℝ)),
        hL3_top.eventually (Filter.eventually_ge_atTop (100 : ℝ))] with T₀ hT hL2 hL3
      have hlog_ge : 25000 * L_3 T₀ ≤ Real.log T₀ / 4 := by
        have h1 : L_3 T₀ ≤ L_2 T₀ := by unfold L_3; linarith only [Real.log_le_sub_one_of_pos (by linarith only [hL2] : 0 < L_2 T₀)]
        have h2 : (L_2 T₀) ^ 2 ≤ Real.exp (L_2 T₀) := by
          have hb := Real.add_one_le_exp (L_2 T₀ / 3)
          have h3p := pow_le_pow_left₀ (by linarith only [hL2]) (by linarith only [hb] : L_2 T₀ / 3 ≤ Real.exp (L_2 T₀ / 3)) 3
          rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (L_2 T₀ / 3) = L_2 T₀ by ring] at h3p
          have hcube : (L_2 T₀ / 3) ^ 3 = (L_2 T₀ / 27) * (L_2 T₀) ^ 2 := by ring
          rw [hcube] at h3p; nlinarith only [h3p, hL2, sq_nonneg (L_2 T₀)]
        have hlog_eq : Real.log T₀ = Real.exp (L_2 T₀) := by unfold L_2; exact (Real.exp_log (Real.log_pos (by linarith only [hT]))).symm
        rw [hlog_eq]; nlinarith only [h1, h2, hL2]
      have hdiv : 2 * Real.exp (Real.log T₀ / 2) / (T₀ - 1) ≤ 4 * Real.exp (-Real.log T₀ / 2) := by
        have hT_eq : T₀ = Real.exp (Real.log T₀) := (Real.exp_log (by linarith only [hT])).symm
        calc 2 * Real.exp (Real.log T₀ / 2) / (T₀ - 1)
            ≤ 2 * Real.exp (Real.log T₀ / 2) / (T₀ / 2) := div_le_div_of_nonneg_left (by positivity) (by linarith only [hT]) (by linarith only [hT])
          _ = 4 * (Real.exp (Real.log T₀ / 2) / Real.exp (Real.log T₀)) := by rw [← hT_eq]; ring
          _ = 4 * Real.exp (-Real.log T₀ / 2) := by rw [← Real.exp_sub]; congr 2; ring
      calc _ ≤ 16 * Real.exp (2 * C_U + 500 + 6000 * L_3 T₀) * (4 * Real.exp (-Real.log T₀ / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hL3])) (by norm_num)) hdiv
              (div_nonneg (by positivity) (by linarith only [hT])) (by positivity)
        _ = (64 * Real.exp (2 * C_U + 500)) * Real.exp (6000 * L_3 T₀ - Real.log T₀ / 2) := by
            rw [Real.exp_add (2 * C_U + 500), show 6000 * L_3 T₀ - Real.log T₀ / 2 = 6000 * L_3 T₀ + (-Real.log T₀ / 2) by ring, Real.exp_add (6000 * L_3 T₀)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hlog_ge, hL3])) (by positivity)
  have hev : ∀ᶠ T₀ : ℝ in atTop,
      max (max T_fx T_bfh) (max 10000 (Real.exp (Real.exp (Real.exp 3)))) ≤ T₀ ∧
      10 ^ 8 ≤ L_2 T₀ ∧ 2000 ≤ L_3 T₀ ∧ 200 * L_3 T₀ ≤ L_2 T₀ ∧
      10 ≤ midK0 T₀ ∧ 10 ^ 7 ≤ midK T₀ ∧
      (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000 ∧
      (9 / 10 : ℝ) * L_2 T₀ ≤ (midK T₀ : ℝ) ∧ (midK T₀ : ℝ) ≤ L_2 T₀ ∧
      Real.exp 4 ≤ bfhSqCut T₀ ∧
      4 * (200 * (L_2 T₀) ^ 2) * (100 / bfhSqCut T₀) ≤ 1 / 3 ∧
      2 * (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) *
        Real.exp (-200 * (L_2 T₀) ^ 2 + 1) ≤ Real.exp (-100 * (L_2 T₀) ^ 2) ∧
      10 * (300 + 100 * (Real.sqrt (L_3 T₀) / 200)) * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) ≤
        (⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊ : ℝ) ∧
      16 * (2 + 10 * L_2 T₀ + 40000 * (1 + Real.sqrt (L_3 T₀) / 200) ^ 2) *
        Real.exp (-10000 * L_3 T₀ + 2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U) +
          24 + 4000 * (1 + Real.sqrt (L_3 T₀) / 200) + 40000 + L_3 T₀) ≤
        (1 / 2 : ℝ) * Real.exp (-5000 * L_3 T₀) ∧
      16 * Real.exp (2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U)) *
        (2 * Real.exp (Real.log T₀ / 2) / (T₀ - 1)) ≤ (1 / 2 : ℝ) * Real.exp (-5000 * L_3 T₀) ∧
      (L_2 T₀) ^ 2 * (C_fx * Real.exp (-40 * (L_2 T₀) ^ 2) + Real.exp (-5000 * L_3 T₀)) ≤
        Real.exp (-(L_3 T₀)) := by
    filter_upwards [Filter.eventually_ge_atTop (max (max T_fx T_bfh) (max 10000 (Real.exp (Real.exp (Real.exp 3))))),
      hL2_top.eventually (Filter.eventually_ge_atTop (max (10 ^ 8) (C_fx + 10))), hL3_top.eventually (Filter.eventually_ge_atTop 2000),
      hL3_div_L2.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 200)), hpref_t.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1)),
      hmain_t.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)), hmv_t.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
      with T₀ hT hL2m hL3 hratio hpr hmn hmv
    have hL2 : 10 ^ 8 ≤ L_2 T₀ := le_trans (le_max_left _ _) hL2m
    have hCfx_le : C_fx ≤ L_2 T₀ := by linarith only [le_max_right (10 ^ 8 : ℝ) (C_fx + 10), hL2m]
    have hL2_pos : 0 < L_2 T₀ := by linarith only [hL2]
    have h200L3 : 200 * L_3 T₀ ≤ L_2 T₀ := by
      rw [Real.dist_eq, sub_zero] at hratio
      have h1 := (abs_lt.mp hratio).2
      have h2 := (div_le_iff₀ hL2_pos).mp h1.le; linarith only [h2]
    have hT10k : 10000 ≤ T₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
    have hL2_eq : L_2 T₀ = Real.exp (L_3 T₀) := by unfold L_3; exact (Real.exp_log hL2_pos).symm
    have hk0_ge : 10 ≤ midK0 T₀ := Nat.le_floor (by push_cast; linarith only [hL3])
    have hk0_le : (midK0 T₀ : ℝ) ≤ 2 * L_3 T₀ := Nat.floor_le (by linarith only [hL3])
    have hk0_gt : 2 * L_3 T₀ - 1 ≤ (midK0 T₀ : ℝ) := by unfold midK0; linarith only [Nat.lt_floor_add_one (2 * L_3 T₀)]
    have hk1_ge : L2Prime T₀ ≤ (midK1 T₀ : ℝ) := Nat.le_ceil _
    have hk1_lt : (midK1 T₀ : ℝ) ≤ L2Prime T₀ + 1 := (Nat.ceil_lt_add_one (by unfold L2Prime; linarith only [h200L3, hL3])).le
    have hk01 : midK0 T₀ ≤ midK1 T₀ := by exact_mod_cast (by unfold L2Prime at hk1_ge; linarith only [hk0_le, hk1_ge, h200L3, hL3] : (midK0 T₀ : ℝ) ≤ (midK1 T₀ : ℝ))
    have hK_cast : (midK T₀ : ℝ) = (midK1 T₀ : ℝ) - (midK0 T₀ : ℝ) := by unfold midK; exact Nat.cast_sub hk01
    have hK_real_ge : (9 / 10 : ℝ) * L_2 T₀ ≤ (midK T₀ : ℝ) := by unfold L2Prime at hk1_ge; linarith only [hK_cast, hk1_ge, hk0_le, h200L3]
    have hK_real_le : (midK T₀ : ℝ) ≤ L_2 T₀ := by unfold L2Prime at hk1_lt; linarith only [hK_cast, hk1_lt, hk0_gt, hL3]
    have hK_ge7 : 10 ^ 7 ≤ midK T₀ := by exact_mod_cast (by linarith only [hK_real_ge, hL2] : (10 ^ 7 : ℝ) ≤ (midK T₀ : ℝ))
    have hK_ek0 : (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000 := by
      have h1 : Real.exp (L_3 T₀) * Real.exp (L_3 T₀ - 1) = Real.exp (2 * L_3 T₀ - 1) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : 1000 ≤ Real.exp (L_3 T₀ - 1) := by
        have ha := Real.add_one_le_exp ((L_3 T₀ - 1) / 2)
        have hsq := pow_le_pow_left₀ (by linarith only [hL3]) (by linarith only [ha] : (L_3 T₀ - 1) / 2 ≤ Real.exp ((L_3 T₀ - 1) / 2)) 2
        rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((L_3 T₀ - 1) / 2) = L_3 T₀ - 1 by ring] at hsq; nlinarith only [hsq, hL3]
      have h3 : Real.exp (2 * L_3 T₀ - 1) ≤ Real.exp (midK0 T₀ : ℝ) := Real.exp_le_exp.mpr hk0_gt
      rw [← hL2_eq] at h1; nlinarith only [h1, h2, h3, hK_real_le, hL2]
    have hsq_e4 : Real.exp 4 ≤ bfhSqCut T₀ := by
      unfold bfhSqCut
      have h1 : Real.exp 4 ≤ (10 ^ 8 : ℝ) := by
        have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 4
        rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith only [h2]
      exact h1.trans (hL2.trans (le_self_pow₀ (by linarith only [hL2]) (by omega)))
    have hq_sm' : 4 * (200 * (L_2 T₀) ^ 2) * (100 / bfhSqCut T₀) ≤ 1 / 3 := by
      unfold bfhSqCut
      have h8 : (10 ^ 8 : ℝ) ^ 8 ≤ (L_2 T₀) ^ 8 := pow_le_pow_left₀ (by positivity) hL2 8
      have h10 : (L_2 T₀) ^ 10 = (L_2 T₀) ^ 2 * (L_2 T₀) ^ 8 := by ring
      rw [h10, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [h8, pow_pos hL2_pos 2]
    have hpref_ok : 2 * (32 * (1 + C_mv) * ((200 * (L_2 T₀) ^ 2) ^ 2 + 1) * (2 * Real.log T₀)) *
        Real.exp (-200 * (L_2 T₀) ^ 2 + 1) ≤ Real.exp (-100 * (L_2 T₀) ^ 2) := by
      rw [Real.dist_eq, sub_zero] at hpr
      have h1 := (abs_lt.mp hpr).2
      have hsplit : Real.exp (-200 * (L_2 T₀) ^ 2 + 1) = Real.exp (-100 * (L_2 T₀) ^ 2 + 1) * Real.exp (-100 * (L_2 T₀) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]; nlinarith only [h1, Real.exp_pos (-100 * (L_2 T₀) ^ 2)]
    have hRdeg_ok : 10 * (300 + 100 * (Real.sqrt (L_3 T₀) / 200)) * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) ≤
        (⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊ : ℝ) := by
      have hK_pos : (0 : ℝ) < (midK T₀ : ℝ) := by linarith only [hK_real_ge, hL2]
      have hsq_K : Real.sqrt (L_3 T₀) ≤ (midK T₀ : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow (by linarith only [hL3]) (by linarith only [h200L3, hK_real_ge]) (by norm_num)
      have hK_half_ge : (1000 : ℝ) ≤ (midK T₀ : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hK_pos.le]; linarith only [hK_real_ge, hL2]
      have hmul : (midK T₀ : ℝ) ^ (1 / 2 : ℝ) * (midK T₀ : ℝ) ^ (3 / 2 : ℝ) = (midK T₀ : ℝ) ^ 2 := by
        rw [← Real.rpow_add hK_pos]; norm_num
      have hfl : 2000 * (midK T₀ : ℝ) ^ 2 - 1 ≤ (⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊ : ℝ) := by
        linarith only [Nat.lt_floor_add_one (2000 * (midK T₀ : ℝ) ^ 2)]
      have hstep : 10 * (300 + 100 * (Real.sqrt (L_3 T₀) / 200)) ≤ 1000 * (midK T₀ : ℝ) ^ (1 / 2 : ℝ) := by
        linarith only [hsq_K, hK_half_ge]
      have hstep2 := mul_le_mul_of_nonneg_right hstep (Real.rpow_pos_of_pos hK_pos (3 / 2 : ℝ)).le
      rw [mul_assoc (1000 : ℝ), hmul] at hstep2
      have hKsq : (1 : ℝ) ≤ (midK T₀ : ℝ) ^ 2 := by nlinarith only [hK_real_ge, hL2]
      linarith only [hstep2, hfl, hKsq]
    have hmn_ok : 16 * (2 + 10 * L_2 T₀ + 40000 * (1 + Real.sqrt (L_3 T₀) / 200) ^ 2) *
        Real.exp (-10000 * L_3 T₀ + 2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U) +
          24 + 4000 * (1 + Real.sqrt (L_3 T₀) / 200) + 40000 + L_3 T₀) ≤
        (1 / 2 : ℝ) * Real.exp (-5000 * L_3 T₀) := by
      rw [Real.dist_eq, sub_zero] at hmn
      have h1 := (abs_lt.mp hmn).2
      have hsp : Real.exp (-10000 * L_3 T₀ + 2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U) +
          24 + 4000 * (1 + Real.sqrt (L_3 T₀) / 200) + 40000 + L_3 T₀) =
          Real.exp (-5000 * L_3 T₀ + 2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U) +
          24 + 4000 * (1 + Real.sqrt (L_3 T₀) / 200) + 40000 + L_3 T₀) * Real.exp (-5000 * L_3 T₀) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsp, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1.le (Real.exp_pos _).le
    have hmv_ok : 16 * Real.exp (2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U)) *
        (2 * Real.exp (Real.log T₀ / 2) / (T₀ - 1)) ≤ (1 / 2 : ℝ) * Real.exp (-5000 * L_3 T₀) := by
      rw [Real.dist_eq, sub_zero] at hmv
      have h1 := (abs_lt.mp hmv).2
      have hsp : Real.exp (2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U) + 5000 * L_3 T₀) =
          Real.exp (2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U)) * Real.exp (5000 * L_3 T₀) := Real.exp_add _ _
      rw [hsp] at h1
      have hmul := mul_le_mul_of_nonneg_right h1.le (Real.exp_pos (-5000 * L_3 T₀)).le
      have hcan : Real.exp (5000 * L_3 T₀) * Real.exp (-5000 * L_3 T₀) = 1 := by
        rw [← Real.exp_add, show 5000 * L_3 T₀ + -5000 * L_3 T₀ = 0 by ring, Real.exp_zero]
      have hrew : 16 * (Real.exp (2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U)) * Real.exp (5000 * L_3 T₀)) *
          (2 * Real.exp (Real.log T₀ / 2) / (T₀ - 1)) * Real.exp (-5000 * L_3 T₀) =
          16 * Real.exp (2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U)) * (2 * Real.exp (Real.log T₀ / 2) / (T₀ - 1)) *
            (Real.exp (5000 * L_3 T₀) * Real.exp (-5000 * L_3 T₀)) := by ring
      rw [hrew, hcan, mul_one] at hmul; exact hmul
    have htot_ok : (L_2 T₀) ^ 2 * (C_fx * Real.exp (-40 * (L_2 T₀) ^ 2) + Real.exp (-5000 * L_3 T₀)) ≤
        Real.exp (-(L_3 T₀)) := by
      have hL2_sq : (L_2 T₀) ^ 2 = Real.exp (2 * L_3 T₀) := by rw [hL2_eq, ← Real.exp_nat_mul]; simp
      have ht1 : (L_2 T₀) ^ 2 * (C_fx * Real.exp (-40 * (L_2 T₀) ^ 2)) ≤ (1 / 2 : ℝ) * Real.exp (-(L_3 T₀)) := by
        have h1 : (L_2 T₀) ^ 3 ≤ Real.exp (3 * L_2 T₀) := by
          have ha := Real.add_one_le_exp (L_2 T₀)
          have h3 := pow_le_pow_left₀ (by linarith only [hL2]) (by linarith only [ha] : L_2 T₀ ≤ Real.exp (L_2 T₀)) 3
          rw [← Real.exp_nat_mul] at h3; simpa using h3
        calc (L_2 T₀) ^ 2 * (C_fx * Real.exp (-40 * (L_2 T₀) ^ 2))
            ≤ (L_2 T₀) ^ 3 * Real.exp (-40 * (L_2 T₀) ^ 2) := by
              have hC : (L_2 T₀) ^ 2 * C_fx ≤ (L_2 T₀) ^ 3 := by nlinarith only [hCfx_le, sq_nonneg (L_2 T₀)]
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
          _ ≤ Real.exp (3 * L_2 T₀) * Real.exp (-40 * (L_2 T₀) ^ 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (3 * L_2 T₀ - 40 * (L_2 T₀) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-1 - L_3 T₀) := Real.exp_le_exp.mpr (by nlinarith only [hL2, h200L3])
          _ ≤ (1 / 2 : ℝ) * Real.exp (-(L_3 T₀)) := by
              rw [show -1 - L_3 T₀ = (-1 : ℝ) + (-(L_3 T₀)) by ring, Real.exp_add]
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9])
      have ht2 : (L_2 T₀) ^ 2 * Real.exp (-5000 * L_3 T₀) ≤ (1 / 2 : ℝ) * Real.exp (-(L_3 T₀)) := by
        rw [hL2_sq, ← Real.exp_add]
        calc Real.exp (2 * L_3 T₀ + -5000 * L_3 T₀) ≤ Real.exp (-1 + -(L_3 T₀)) := Real.exp_le_exp.mpr (by linarith only [hL3])
          _ = Real.exp (-1) * Real.exp (-(L_3 T₀)) := Real.exp_add _ _
          _ ≤ (1 / 2 : ℝ) * Real.exp (-(L_3 T₀)) := mul_le_mul_of_nonneg_right (by
              rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9])) (Real.exp_pos _).le
      linarith only [ht1, ht2]
    exact ⟨hT, hL2, hL3, h200L3, hk0_ge, hK_ge7, hK_ek0, hK_real_ge, hK_real_le, hsq_e4,
      hq_sm', hpref_ok, hRdeg_ok, hmn_ok, hmv_ok, htot_ok⟩
  obtain ⟨T_ev, hTev⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max T_ev (Real.exp (Real.exp (Real.exp 3))), le_max_right _ _, fun hRH {T₀ B} hT₀ hB hsep hbld => ?_⟩
  obtain ⟨hTmax, hL2, hL3, h200L3, hk0, hK, hK_ek0, hK_lo, hK_hi, hsq_e4,
    hq_sm, hpref_ok, hRdeg_ok, hmn_ok, hmv_ok, htot_ok⟩ := hTev T₀ (le_trans (le_max_left _ _) hT₀)
  have hT_fx : T_fx ≤ T₀ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hTmax)
  have hT_bfh : T_bfh ≤ T₀ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hTmax)
  have hT10k : 10000 ≤ T₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hTmax)
  have hT₀_pos : 0 < T₀ := by linarith
  have hL2_pos : 0 < L_2 T₀ := by linarith
  have hlogT_eq : Real.log T₀ = Real.exp (L_2 T₀) := by unfold L_2; exact (Real.exp_log (Real.log_pos (by linarith))).symm
  have hL2_eq : L_2 T₀ = Real.exp (L_3 T₀) := by unfold L_3; exact (Real.exp_log hL2_pos).symm
  have h2L3_le : 2 * L_3 T₀ ≤ L2Prime T₀ := by unfold L2Prime; linarith
  set B' : Finset ℝ := B \ midExtremeBadSet T₀ B
  have hB'_subB : B' ⊆ B := Finset.sdiff_subset
  have hB'_sub : ∀ t ∈ B', T₀ ≤ t ∧ t ≤ 2 * T₀ := fun t ht => hB t (hB'_subB ht)
  have hB'_sep : ∀ t₁ ∈ B', ∀ t₂ ∈ B', t₁ ≠ t₂ → 1 ≤ |t₁ - t₂| := fun t₁ h1 t₂ h2 hne =>
    hsep t₁ (hB'_subB h1) t₂ (hB'_subB h2) hne
  have hB'_bld : ∀ t ∈ B', HasMidBLD T₀ (topSliverM0 T₀) t := fun t ht => hbld t (hB'_subB ht)
  -- Step 1: Cauchy–Schwarz over `j < K` and `I_j` via `omniLaplaceMidBad_sq_le_sum_integral`, then swap `∑_{t ∈ B'}` and `∫_{I_j}`
  have hsplit_t : ∀ t ∈ B',
      (∀ j ∈ Finset.range (midK T₀),
        IntegrableOn (fun s => (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
          then Real.exp (zetaField s t - s) else 0) ^ 2)
          (Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ))) volume) ∧
      (omniLaplaceMidBad T₀ t) ^ 2 ≤
        (midK T₀ : ℝ) * ∑ j ∈ Finset.range (midK T₀),
          ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
            (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
              then Real.exp (zetaField s t - s) else 0) ^ 2 := fun t ht =>
    omniLaplaceMidBad_sq_le_sum_integral hRH (by linarith) h2L3_le (by linarith [(hB'_sub t ht).1])
  -- Step 2: Uniform pointwise bound at EVERY fixed `(j, s)` (`j < K`, `s ∈ I_j`)
  have hpt_js : ∀ j ∈ Finset.range (midK T₀),
      ∀ s ∈ Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
      (1 / T₀) * ∑ t ∈ B', (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
          then Real.exp (zetaField s t - s) else 0) ^ 2 ≤
        C_fx * Real.exp (-40 * (L_2 T₀) ^ 2) + Real.exp (-5000 * L_3 T₀) := fun j hj s hs => by
    have hj_lt : j < midK T₀ := Finset.mem_range.mp hj
    have hs_2L3 : 2 * L_3 T₀ ≤ s := (le_max_left _ _).trans hs.1
    have hs_lo : ((midK0 T₀ + j : ℕ) : ℝ) ≤ s := (le_max_right _ _).trans hs.1
    have hs_L2p : s ≤ L2Prime T₀ := hs.2.trans (min_le_left _ _)
    have hs_hi : s ≤ ((midK0 T₀ + j + 1 : ℕ) : ℝ) := hs.2.trans (min_le_right _ _)
    have hs_gap : 2 ≤ L_2 T₀ - s + 1 := by unfold L2Prime at hs_L2p; linarith
    have hlogcut_le : bfhLogCutoff T₀ s ≤ Real.log T₀ / (L_2 T₀) ^ 9 := by
      unfold bfhLogCutoff
      have he_L2p : Real.exp s ≤ Real.log T₀ / (L_2 T₀) ^ 11 := by
        calc Real.exp s ≤ Real.exp (L2Prime T₀) := Real.exp_le_exp.mpr hs_L2p
          _ = Real.exp (L_2 T₀) / Real.exp (11 * L_3 T₀) := by unfold L2Prime; rw [Real.exp_sub]
          _ = Real.log T₀ / (L_2 T₀) ^ 11 := by
              rw [hlogT_eq, show 11 * L_3 T₀ = ((11 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul, ← hL2_eq]
      have h1 : 2 * (L_2 T₀ - s + 1) ≤ (L_2 T₀) ^ 2 := by nlinarith only [hs_2L3, hL2, hL3]
      calc 2 * Real.exp s * (L_2 T₀ - s + 1) = Real.exp s * (2 * (L_2 T₀ - s + 1)) := by ring
        _ ≤ (Real.log T₀ / (L_2 T₀) ^ 11) * (L_2 T₀) ^ 2 :=
            mul_le_mul he_L2p h1 (by linarith only [hs_gap]) (div_nonneg (Real.log_nonneg (by linarith only [hT10k])) (by positivity))
        _ = Real.log T₀ / (L_2 T₀) ^ 9 := by field_simp [hL2_pos.ne']
    have hlogcut_10 : bfhLogCutoff T₀ s ≤ Real.log T₀ / (10 ^ 6 * (L_2 T₀) ^ 2) := by
      refine hlogcut_le.trans (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith only [hT10k])) (by positivity) ?_)
      have h7 : (10 ^ 6 : ℝ) ≤ (L_2 T₀) ^ 7 := by
        have h1 : (10 ^ 6 : ℝ) ≤ L_2 T₀ := by linarith only [hL2]
        exact h1.trans (le_self_pow₀ (by linarith only [hL2]) (by omega))
      nlinarith only [h7, pow_pos hL2_pos 2]
    have hcut_sq : bfhSqCut T₀ ≤ Real.sqrt (bfhCutoff T₀ s) := by
      unfold bfhSqCut bfhCutoff; rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      rw [hL2_eq, ← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have h1 : ((10 : ℕ) : ℝ) * L_3 T₀ ≤ Real.exp s := by
        calc ((10 : ℕ) : ℝ) * L_3 T₀ ≤ Real.exp (2 * L_3 T₀) := by
              have ha := Real.add_one_le_exp (L_3 T₀)
              have h2 := pow_le_pow_left₀ (by linarith only [hL3]) (by linarith only [ha] : L_3 T₀ ≤ Real.exp (L_3 T₀)) 2
              rw [← Real.exp_nat_mul] at h2; push_cast at h2 ⊢; nlinarith only [h2, hL3]
          _ ≤ Real.exp s := Real.exp_le_exp.mpr hs_2L3
      unfold bfhLogCutoff; push_cast at h1 ⊢; nlinarith only [h1, hs_gap, hL3]
    have hlam1 : 1 ≤ Real.exp (-s) * Real.log (bfhCutoff T₀ s) := by
      unfold bfhCutoff; rw [Real.log_exp]; unfold bfhLogCutoff
      rw [show Real.exp (-s) * (2 * Real.exp s * (L_2 T₀ - s + 1)) = (Real.exp (-s) * Real.exp s) * (2 * (L_2 T₀ - s + 1)) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; linarith
    have hx_ge : Real.exp (Real.exp (((midK0 T₀ + j : ℕ) : ℝ))) ≤ bfhCutoff T₀ s := by
      unfold bfhCutoff bfhLogCutoff; apply Real.exp_le_exp.mpr
      have h1 : Real.exp (((midK0 T₀ + j : ℕ) : ℝ)) ≤ Real.exp s := Real.exp_le_exp.mpr hs_lo
      nlinarith [Real.exp_pos s]
    have hBcut_le : (⌊bfhCutoff T₀ s⌋₊ : ℝ) ≤ bfhCutoff T₀ s := Nat.floor_le (by unfold bfhCutoff; positivity)
    have hlog_Bcut_le : Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ) ≤ bfhLogCutoff T₀ s := by
      by_cases h0 : ⌊bfhCutoff T₀ s⌋₊ = 0
      · rw [h0, Nat.cast_zero, Real.log_zero]; unfold bfhLogCutoff; positivity
      · calc Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ) ≤ Real.log (bfhCutoff T₀ s) :=
              Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) hBcut_le
          _ = bfhLogCutoff T₀ s := Real.log_exp _
    have hBT_cut : ((⌊bfhCutoff T₀ s⌋₊ ^ (2 * ⌊200 * (L_2 T₀) ^ 2⌋₊) : ℕ) : ℝ) ≤ T₀ - 1 := by
      rw [Nat.cast_pow]
      calc (⌊bfhCutoff T₀ s⌋₊ : ℝ) ^ (2 * ⌊200 * (L_2 T₀) ^ 2⌋₊)
          ≤ (bfhCutoff T₀ s) ^ (2 * ⌊200 * (L_2 T₀) ^ 2⌋₊) := pow_le_pow_left₀ (Nat.cast_nonneg _) hBcut_le _
        _ = Real.exp (((2 * ⌊200 * (L_2 T₀) ^ 2⌋₊ : ℕ) : ℝ) * bfhLogCutoff T₀ s) := by unfold bfhCutoff; rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (Real.log (T₀ - 1)) := Real.exp_le_exp.mpr ?_
        _ = T₀ - 1 := Real.exp_log (by linarith)
      have hq_le : ((2 * ⌊200 * (L_2 T₀) ^ 2⌋₊ : ℕ) : ℝ) ≤ 400 * (L_2 T₀) ^ 2 := by
        rw [Nat.cast_mul, Nat.cast_ofNat]; linarith [Nat.floor_le (by positivity : 0 ≤ 200 * (L_2 T₀) ^ 2)]
      have hlog_half : Real.log T₀ / 2 ≤ Real.log (T₀ - 1) := by
        have h1 := Real.log_le_log (by linarith only [hT10k]) (show T₀ / 2 ≤ T₀ - 1 by linarith only [hT10k])
        rw [Real.log_div hT₀_pos.ne' two_ne_zero] at h1
        have hlog_big : 100 ≤ Real.log T₀ := by rw [hlogT_eq]; linarith only [Real.add_one_le_exp (L_2 T₀), hL2]
        linarith only [h1, hlog_big, Real.log_two_lt_d9]
      calc ((2 * ⌊200 * (L_2 T₀) ^ 2⌋₊ : ℕ) : ℝ) * bfhLogCutoff T₀ s
          ≤ (400 * (L_2 T₀) ^ 2) * (Real.log T₀ / (10 ^ 6 * (L_2 T₀) ^ 2)) :=
            mul_le_mul hq_le hlogcut_10 (by unfold bfhLogCutoff; positivity) (by positivity)
        _ = 400 / 10 ^ 6 * Real.log T₀ := by field_simp [hL2_pos.ne']
        _ ≤ Real.log T₀ / 2 := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T₀)]
        _ ≤ Real.log (T₀ - 1) := hlog_half
    have hlog_cut_le : Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ) ≤ Real.log T₀ :=
      hlog_Bcut_le.trans (hlogcut_10.trans (div_le_self (Real.log_nonneg (by linarith)) (by nlinarith)))
    -- Split `B'` into `B_ext_s` and `B_R_s`
    set B_ext_s : Finset ℝ := B'.filter fun t =>
      100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |bfhPrimeRes T₀ s j t| ∨ 1 < |bfhSqHighCut T₀ s t|
    set B_R_s : Finset ℝ := (B' \ B_ext_s).filter fun t => midResCut T₀ < bfhPrimeRes T₀ s j t
    have hcard_ext : (B_ext_s.card : ℝ) / T₀ ≤ Real.exp (-100 * (L_2 T₀) ^ 2) :=
      bad_event_s_extreme_card_le hCmv hsob (by linarith) hL2 hk0 hK hK_ek0 hK_lo hj_lt hs_lo hs_hi
        hs_gap hsq_e4 hcut_sq hlam1 hBT_cut hlog_cut_le hq_sm hpref_ok hB'_sub hB'_sep
    have hcrush_ext : (1 / T₀) * ∑ t ∈ B_ext_s, Real.exp (2 * zetaField s t - 2 * s) ≤
        C_fx * Real.exp (-40 * (L_2 T₀) ^ 2) :=
      hcrush hRH hT_fx hs_2L3 hs_L2p (fun t ht => hB'_sub t (Finset.mem_filter.mp ht).1)
        (fun t₁ h1 t₂ h2 hne => hB'_sep t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne)
        (fun t ht => hB'_bld t (Finset.mem_filter.mp ht).1) hcard_ext
    -- Bound the MV error term for `bad_event_s_res_tilt_le` by `exp (log T₀ / 2)`
    have hmv_s : 16 * Real.exp (2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U)) *
        (2 * ((⌊bfhCutoff T₀ s⌋₊ : ℝ) ^ (2 * ⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊ + 2)) / (T₀ - 1)) *
        (((⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊ + 1 : ℕ) : ℝ) *
          (max 1 ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ))) ^ ⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊) ^ 2 *
        (2 + ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ) * Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ)) ^ 2) ≤
        (1 / 2 : ℝ) * Real.exp (-5000 * L_3 T₀) := by
      set R_d : ℕ := ⌊2000 * (midK T₀ : ℝ) ^ 2⌋₊
      have hRd_le : (R_d : ℝ) ≤ 2000 * (L_2 T₀) ^ 2 := (Nat.floor_le (by positivity)).trans (by nlinarith)
      have h10_exp : 10 + Real.sqrt (L_3 T₀) ≤ Real.exp (L_3 T₀) := by
        have hsq : Real.sqrt (L_3 T₀) ≤ L_3 T₀ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
        rw [← hL2_eq]; linarith
      have hBcut_ge1 : (1 : ℝ) ≤ (⌊bfhCutoff T₀ s⌋₊ : ℝ) := by
        have hx4 : 4 ≤ bfhCutoff T₀ s := by
          have hC4 : (4 : ℝ) ≤ bfhSqCut T₀ := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hsq_e4
          have h2 := pow_le_pow_left₀ (by norm_num) (hC4.trans hcut_sq) 2
          rw [Real.sq_sqrt (by unfold bfhCutoff; positivity)] at h2; linarith
        exact_mod_cast (Nat.le_floor (by linarith : (1 : ℝ) ≤ bfhCutoff T₀ s))
      have hmax_le : max 1 ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ)) ≤
          Real.exp (L_3 T₀ + bfhLogCutoff T₀ s) := by
        rw [Real.exp_add]; refine max_le (by have := Real.one_le_exp (by linarith : 0 ≤ L_3 T₀); have := Real.one_le_exp (by unfold bfhLogCutoff; positivity : 0 ≤ bfhLogCutoff T₀ s); nlinarith) ?_
        exact mul_le_mul h10_exp hBcut_le (by linarith) (Real.exp_pos _).le
      have hfac1 : (⌊bfhCutoff T₀ s⌋₊ : ℝ) ^ (2 * R_d + 2) ≤
          Real.exp (((2 * R_d + 2 : ℕ) : ℝ) * bfhLogCutoff T₀ s) := by
        rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hBcut_le _
      have hfac2 : (((R_d + 1 : ℕ) : ℝ) * (max 1 ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ))) ^ R_d) ^ 2 ≤
          Real.exp (2 * (L_3 T₀ * 2 + 100) + (2 * (R_d : ℝ)) * (L_3 T₀ + bfhLogCutoff T₀ s)) := by
          have hRd1 : ((R_d + 1 : ℕ) : ℝ) ≤ Real.exp (2 * L_3 T₀ + 100) := by
            have hL2_sq : (L_2 T₀) ^ 2 = Real.exp (2 * L_3 T₀) := by rw [hL2_eq, ← Real.exp_nat_mul]; simp
            have h1 : ((R_d + 1 : ℕ) : ℝ) ≤ 2001 * (L_2 T₀) ^ 2 := by push_cast; nlinarith only [hRd_le, hL2]
            have he100 : (2001 : ℝ) ≤ Real.exp 100 := by
              have h := Real.add_one_le_exp (50 : ℝ)
              have h2 := pow_le_pow_left₀ (by norm_num) (by linarith only [h] : (50 : ℝ) ≤ Real.exp 50) 2
              rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith only [h2]
            rw [hL2_sq] at h1; rw [Real.exp_add]; nlinarith only [h1, he100, Real.exp_pos (2 * L_3 T₀)]
          have hpow : (max 1 ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ))) ^ R_d ≤
              Real.exp ((R_d : ℝ) * (L_3 T₀ + bfhLogCutoff T₀ s)) := by
            rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hmax_le R_d
          have hprod := mul_le_mul hRd1 hpow (by positivity) (Real.exp_pos _).le
          rw [← Real.exp_add] at hprod
          calc _ ≤ (Real.exp ((2 * L_3 T₀ + 100) + (R_d : ℝ) * (L_3 T₀ + bfhLogCutoff T₀ s))) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hprod 2
            _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hfac3 : 2 + ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ) * Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ)) ^ 2 ≤
          Real.exp (4 * L_3 T₀ + 4 * bfhLogCutoff T₀ s) := by
        have hlog_le_e : Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ) ≤ Real.exp (bfhLogCutoff T₀ s) :=
          hlog_Bcut_le.trans (by linarith only [Real.add_one_le_exp (bfhLogCutoff T₀ s)])
        have hprod : (10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ) * Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ) ≤
            Real.exp (L_3 T₀ + 2 * bfhLogCutoff T₀ s) := by
          have h1 : Real.exp (L_3 T₀) * Real.exp (bfhLogCutoff T₀ s) * Real.exp (bfhLogCutoff T₀ s) =
              Real.exp (L_3 T₀ + 2 * bfhLogCutoff T₀ s) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [← h1]
          exact mul_le_mul (mul_le_mul h10_exp hBcut_le (by linarith only [hBcut_ge1]) (Real.exp_pos _).le) hlog_le_e
            (Real.log_nonneg hBcut_ge1) (by positivity)
        have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) (by linarith only [hBcut_ge1])) (Real.log_nonneg hBcut_ge1)) hprod 2
        rw [← Real.exp_nat_mul] at hsq
        have h2e : 2 + Real.exp (2 * (L_3 T₀ + 2 * bfhLogCutoff T₀ s)) ≤ Real.exp (4 * L_3 T₀ + 4 * bfhLogCutoff T₀ s) := by
          have h1 : (3 : ℝ) ≤ Real.exp (2 * L_3 T₀) := by linarith only [Real.add_one_le_exp (2 * L_3 T₀), hL3]
          have hsp : Real.exp (4 * L_3 T₀ + 4 * bfhLogCutoff T₀ s) =
              Real.exp (2 * L_3 T₀) * Real.exp (2 * (L_3 T₀ + 2 * bfhLogCutoff T₀ s)) := by
            rw [← Real.exp_add]; congr 1; ring
          have hL3n : 0 ≤ L_3 T₀ := by linarith only [hL3]
          have hgn : 0 ≤ L_2 T₀ - s + 1 := by linarith only [hs_gap]
          have hge1 : 1 ≤ Real.exp (2 * (L_3 T₀ + 2 * bfhLogCutoff T₀ s)) :=
            Real.one_le_exp (by unfold bfhLogCutoff; positivity)
          rw [hsp]; nlinarith only [h1, hge1]
        push_cast at hsq; linarith only [hsq, h2e]
      have htot_exp : ((2 * R_d + 2 : ℕ) : ℝ) * bfhLogCutoff T₀ s +
          (2 * (L_3 T₀ * 2 + 100) + (2 * (R_d : ℝ)) * (L_3 T₀ + bfhLogCutoff T₀ s)) +
          (4 * L_3 T₀ + 4 * bfhLogCutoff T₀ s) ≤ Real.log T₀ / 2 := by
        have h2 : ((2 * R_d + 2 : ℕ) : ℝ) * bfhLogCutoff T₀ s + (2 * (R_d : ℝ)) * bfhLogCutoff T₀ s + 4 * bfhLogCutoff T₀ s ≤
            Real.log T₀ / 4 := by
          have hc : (((2 * R_d + 2 : ℕ) : ℝ) + 2 * (R_d : ℝ) + 4) ≤ 10000 * (L_2 T₀) ^ 2 := by push_cast; nlinarith only [hRd_le, hL2]
          have hmul := mul_le_mul hc hlogcut_10 (by unfold bfhLogCutoff; positivity) (by positivity)
          have hrew : (10000 * (L_2 T₀) ^ 2) * (Real.log T₀ / (10 ^ 6 * (L_2 T₀) ^ 2)) = (10000 / 10 ^ 6) * Real.log T₀ := by
            field_simp [hL2_pos.ne']
          linarith only [hmul, hrew, Real.log_nonneg (by linarith only [hT10k] : (1 : ℝ) ≤ T₀)]
        have h3 : (2 * (L_3 T₀ * 2 + 100) + (2 * (R_d : ℝ)) * L_3 T₀) + 4 * L_3 T₀ ≤ Real.log T₀ / 4 := by
          have hL2_3 : (L_2 T₀) ^ 3 ≤ Real.exp (L_2 T₀) / 10 ^ 6 := by
            have h5' := Real.add_one_le_exp (L_2 T₀ / 5)
            have h5 := pow_le_pow_left₀ (by linarith only [hL2]) (by linarith only [h5'] : L_2 T₀ / 5 ≤ Real.exp (L_2 T₀ / 5)) 5
            rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (L_2 T₀ / 5) = L_2 T₀ by ring] at h5
            have hL2_sq : (10 ^ 16 : ℝ) ≤ (L_2 T₀) ^ 2 := by nlinarith only [hL2]
            have hpow5 : (L_2 T₀ / 5) ^ 5 = ((L_2 T₀) ^ 2 / 3125) * (L_2 T₀) ^ 3 := by ring
            rw [hpow5] at h5; nlinarith only [h5, hL2_sq, pow_pos hL2_pos 3]
          rw [hlogT_eq]; nlinarith only [hL2_3, hRd_le, h200L3, hL3, hL2, pow_pos hL2_pos 2]
        linarith only [h2, h3]
      have hprod_le : ((⌊bfhCutoff T₀ s⌋₊ : ℝ) ^ (2 * R_d + 2)) *
          (((R_d + 1 : ℕ) : ℝ) * (max 1 ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ))) ^ R_d) ^ 2 *
          (2 + ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ) * Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ)) ^ 2) ≤
          Real.exp (Real.log T₀ / 2) := by
        calc _ ≤ Real.exp (((2 * R_d + 2 : ℕ) : ℝ) * bfhLogCutoff T₀ s) *
              Real.exp (2 * (L_3 T₀ * 2 + 100) + (2 * (R_d : ℝ)) * (L_3 T₀ + bfhLogCutoff T₀ s)) *
              Real.exp (4 * L_3 T₀ + 4 * bfhLogCutoff T₀ s) :=
              mul_le_mul (mul_le_mul hfac1 hfac2 (by positivity) (Real.exp_pos _).le) hfac3 (by positivity) (by positivity)
          _ = Real.exp (((2 * R_d + 2 : ℕ) : ℝ) * bfhLogCutoff T₀ s +
              (2 * (L_3 T₀ * 2 + 100) + (2 * (R_d : ℝ)) * (L_3 T₀ + bfhLogCutoff T₀ s)) +
              (4 * L_3 T₀ + 4 * bfhLogCutoff T₀ s)) := by rw [← Real.exp_add, ← Real.exp_add]
          _ ≤ Real.exp (Real.log T₀ / 2) := Real.exp_le_exp.mpr htot_exp
      have hrew : 16 * Real.exp (2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U)) *
          (2 * ((⌊bfhCutoff T₀ s⌋₊ : ℝ) ^ (2 * R_d + 2)) / (T₀ - 1)) *
          (((R_d + 1 : ℕ) : ℝ) * (max 1 ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ))) ^ R_d) ^ 2 *
          (2 + ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ) * Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ)) ^ 2) =
          16 * Real.exp (2 * (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U)) *
            (2 * (((⌊bfhCutoff T₀ s⌋₊ : ℝ) ^ (2 * R_d + 2)) *
              (((R_d + 1 : ℕ) : ℝ) * (max 1 ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ))) ^ R_d) ^ 2 *
              (2 + ((10 + Real.sqrt (L_3 T₀)) * (⌊bfhCutoff T₀ s⌋₊ : ℝ) * Real.log (⌊bfhCutoff T₀ s⌋₊ : ℝ)) ^ 2)) / (T₀ - 1)) := by ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (by norm_num)) (by linarith only [hT10k])) (by positivity)).trans hmv_ok
    have hB_R_pt : ∀ t ∈ B_R_s,
        zetaField s t ≤ lowPrimePoly T₀ t + midWalkSum T₀ j t + bfhPrimeRes T₀ s j t + (7 * ((1 / 100 : ℝ) * L_3 T₀ + 24) + 1 + C_U) ∧
        |lowPrimePoly T₀ t| ≤ 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) ∧ |midWalkSum T₀ j t| ≤ 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) ∧
        |bfhPrimeRes T₀ s j t| ≤ 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) ∧ midResCut T₀ < bfhPrimeRes T₀ s j t := fun t ht => by
      obtain ⟨ht_sdiff, hgt_res⟩ := Finset.mem_filter.mp ht; obtain ⟨ht_B', ht_not_exts⟩ := Finset.mem_sdiff.mp ht_sdiff
      obtain ⟨ht_B, ht_not_ext⟩ := Finset.mem_sdiff.mp ht_B'
      have hnot1 : ¬(100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |bfhPrimeRes T₀ s j t| ∨ 1 < |bfhSqHighCut T₀ s t|) :=
        fun h => ht_not_exts (Finset.mem_filter.mpr ⟨ht_B', h⟩)
      have hres_le : |bfhPrimeRes T₀ s j t| ≤ 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) := not_lt.mp (fun h => hnot1 (Or.inl h))
      have hQ_le : |bfhSqHighCut T₀ s t| ≤ 1 := not_lt.mp (fun h => hnot1 (Or.inr h))
      have hnot2 : ¬((∃ r : Fin (midK T₀), 100 * (midK T₀ : ℝ) < |midWalkStep T₀ r t|) ∨
          (∃ j' ∈ Finset.range (midK T₀ + 1), 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |midWalkSum T₀ j' t|) ∨
          100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) < |lowPrimePoly T₀ t|) := fun h => by
        simp only [midExtremeBadSet, Finset.mem_filter] at ht_not_ext; exact ht_not_ext ⟨ht_B, h⟩
      have hlo_le : |lowPrimePoly T₀ t| ≤ 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) := not_lt.mp (fun h => hnot2 (Or.inr (Or.inr h)))
      have hwk_le : |midWalkSum T₀ j t| ≤ 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) :=
        not_lt.mp (fun h => hnot2 (Or.inr (Or.inl ⟨j, Finset.mem_range.mpr (by omega), h⟩)))
      have hbfh_t := hbfh hRH hT_bfh (hB t ht_B).1 (hB t ht_B).2 (by linarith only [hs_2L3, hL3]) hs_L2p
      have hpx_eq := bfh_P_x_re_eq_walk_add_res hk0 hK hK_ek0 hj_lt.le hx_ge t
      obtain ⟨hQ_eq, hQ_lo, _⟩ := bfh_Q_sq_cut_split_and_bounds (by linarith only [hL3] : 0 < L_3 T₀) hsq_e4 hcut_sq hlam1 t
      have hQ_lo_u : bfhSqLowCut T₀ s t ≤ 7 * ((1 / 100 : ℝ) * L_3 T₀ + 23) := by
        have h1 := (abs_le.mp hQ_lo).2
        have hL4_le : L_4 T₀ + 4 ≤ (1 / 100 : ℝ) * L_3 T₀ := by
          unfold L_4
          have h8 : Real.log (L_3 T₀) = Real.log (L_3 T₀ / 200) + Real.log 200 := by
            rw [← Real.log_mul (by linarith only [hL3]) (by norm_num)]; congr 1; ring
          have h9 : Real.log (L_3 T₀ / 200) ≤ L_3 T₀ / 200 - 1 := Real.log_le_sub_one_of_pos (by linarith only [hL3])
          have h10 : Real.log 200 ≤ 6 := by
            have h6 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) 6
            rw [← Real.exp_nat_mul] at h6
            exact (Real.log_le_log (by norm_num) (by norm_num at h6; linarith only [h6])).trans_eq (Real.log_exp 6)
          linarith only [h8, h9, h10, hL3]
        linarith only [h1, hL4_le]
      have hQ_hi_u := (abs_le.mp hQ_le).2
      have hL2_inv : (L_2 T₀) ^ (-11 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL2]) (by norm_num)
      have hre_add : (MicroWindow.SeamC.P_x (bfhCutoff T₀ s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          MicroWindow.SeamC.Q_sq_x (bfhCutoff T₀ s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
          (MicroWindow.SeamC.P_x (bfhCutoff T₀ s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
          (MicroWindow.SeamC.Q_sq_x (bfhCutoff T₀ s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := Complex.add_re _ _
      exact ⟨by linarith only [hbfh_t, hre_add, hpx_eq, hQ_eq, hQ_lo_u, hQ_hi_u, hL2_inv], hlo_le, hwk_le, hres_le, hgt_res⟩
    have htilt_R : (1 / T₀) * ∑ t ∈ B_R_s, Real.exp (2 * zetaField s t - 2 * s) ≤ Real.exp (-5000 * L_3 T₀) :=
      bad_event_s_res_tilt_le hCU (by linarith) hL2 (by linarith) hk0 hK hK_ek0 hK_hi hj_lt hs_lo hs_hi
        hs_gap (by linarith) hx_ge hsq_e4 hcut_sq hlam1 hRdeg_ok hmn_ok hmv_s
        (fun t ht => hB'_sub t (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1)
        (fun t₁ h1 t₂ h2 hne => hB'_sep t₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1
          t₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1 hne)
        hB_R_pt
    have hsum_cov : ∑ t ∈ B', (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
          then Real.exp (zetaField s t - s) else 0) ^ 2 ≤
        ∑ t ∈ B_ext_s, Real.exp (2 * zetaField s t - 2 * s) +
        ∑ t ∈ B_R_s, Real.exp (2 * zetaField s t - 2 * s) := by
      have hdisj : Disjoint B_ext_s B_R_s := Finset.disjoint_left.mpr fun t ht1 ht2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht2).1).2 ht1
      rw [← Finset.sum_union hdisj]
      have hsub_u : B_ext_s ∪ B_R_s ⊆ B' := Finset.union_subset (Finset.filter_subset _ _)
        ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      calc ∑ t ∈ B', (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
              then Real.exp (zetaField s t - s) else 0) ^ 2
          ≤ ∑ t ∈ B', (if t ∈ B_ext_s ∪ B_R_s then Real.exp (2 * zetaField s t - 2 * s) else 0) :=
            Finset.sum_le_sum fun t ht => by
              split_ifs with h1 h2 h2
              · rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (zetaField s t - s) = 2 * zetaField s t - 2 * s by push_cast; ring]
              · exfalso; apply h2
                rcases h1 with hR | hQ
                · by_cases he : t ∈ B_ext_s
                  · exact Finset.mem_union_left _ he
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht, he⟩, hR⟩)
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, Or.inr (lt_of_lt_of_le hQ (le_abs_self _))⟩)
              · norm_num; exact (Real.exp_pos _).le
              · norm_num
        _ = ∑ t ∈ B_ext_s ∪ B_R_s, Real.exp (2 * zetaField s t - 2 * s) := by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext t; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub_u h, h⟩⟩
    have hmul := mul_le_mul_of_nonneg_left hsum_cov (by positivity : (0 : ℝ) ≤ 1 / T₀)
    rw [mul_add] at hmul; linarith
  -- Step 3: Integrate over `I_j` (`volume.real I_j ≤ 1`) and sum over `j < K ≤ L_2 T₀`
  have hsum_j_bd : ∀ j ∈ Finset.range (midK T₀),
      ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
        ((1 / T₀) * ∑ t ∈ B', (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
            then Real.exp (zetaField s t - s) else 0) ^ 2) ≤
        C_fx * Real.exp (-40 * (L_2 T₀) ^ 2) + Real.exp (-5000 * L_3 T₀) := fun j hj => by
    set a_j : ℝ := max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)
    set b_j : ℝ := min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)
    have hvol : volume.real (Set.Icc a_j b_j) ≤ 1 := by
      by_cases hab : a_j ≤ b_j
      · rw [Real.volume_real_Icc_of_le hab]
        have h1 : ((midK0 T₀ + j : ℕ) : ℝ) ≤ a_j := le_max_right _ _
        have h2 : b_j ≤ ((midK0 T₀ + j + 1 : ℕ) : ℝ) := min_le_right _ _
        push_cast at h1 h2; linarith
      · rw [Set.Icc_eq_empty hab, measureReal_empty]; norm_num
    have hint_B' : IntegrableOn (fun s => (1 / T₀) * ∑ t ∈ B', (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
        then Real.exp (zetaField s t - s) else 0) ^ 2) (Set.Icc a_j b_j) volume :=
      (integrable_sum_finset_bv B' _ fun t ht => (hsplit_t t ht).1 j hj).const_mul _
    calc ∫ s in Set.Icc a_j b_j, _
        ≤ ∫ _s in Set.Icc a_j b_j, (C_fx * Real.exp (-40 * (L_2 T₀) ^ 2) + Real.exp (-5000 * L_3 T₀)) :=
          setIntegral_mono_on hint_B' (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (hpt_js j hj)
      _ = volume.real (Set.Icc a_j b_j) * (C_fx * Real.exp (-40 * (L_2 T₀) ^ 2) + Real.exp (-5000 * L_3 T₀)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (C_fx * Real.exp (-40 * (L_2 T₀) ^ 2) + Real.exp (-5000 * L_3 T₀)) :=
          mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = _ := one_mul _
  calc (1 / T₀) * ∑ t ∈ B', (omniLaplaceMidBad T₀ t) ^ 2
      ≤ (1 / T₀) * ∑ t ∈ B', ((midK T₀ : ℝ) * ∑ j ∈ Finset.range (midK T₀),
          ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
            (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
              then Real.exp (zetaField s t - s) else 0) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => (hsplit_t t ht).2) (by positivity)
    _ = (midK T₀ : ℝ) * ∑ j ∈ Finset.range (midK T₀),
          ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
            ((1 / T₀) * ∑ t ∈ B', (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
              then Real.exp (zetaField s t - s) else 0) ^ 2) := by
        rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
        rw [integral_const_mul, integral_sum_finset_bv B' _ fun t ht => (hsplit_t t ht).1 j hj]
    _ ≤ (midK T₀ : ℝ) * ∑ _j ∈ Finset.range (midK T₀),
          (C_fx * Real.exp (-40 * (L_2 T₀) ^ 2) + Real.exp (-5000 * L_3 T₀)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsum_j_bd) (Nat.cast_nonneg _)
    _ = (midK T₀ : ℝ) ^ 2 * (C_fx * Real.exp (-40 * (L_2 T₀) ^ 2) + Real.exp (-5000 * L_3 T₀)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (L_2 T₀) ^ 2 * (C_fx * Real.exp (-40 * (L_2 T₀) ^ 2) + Real.exp (-5000 * L_3 T₀)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_hi 2) (by positivity)
    _ ≤ Real.exp (-(L_3 T₀)) := htot_ok

end

/-- Concrete non-vacuity witness for `MidWindowBadVanish`: exercises `mid_window_bad_R_and_Q_vanish`
existence under `RiemannHypothesis` alone (zero `HardGap`). -/
example : ∃ T_bad : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_bad :=
  let ⟨T_bad, hT, _⟩ := mid_window_bad_R_and_Q_vanish; ⟨T_bad, hT⟩

end BallotBessel.OmniSqrt2
