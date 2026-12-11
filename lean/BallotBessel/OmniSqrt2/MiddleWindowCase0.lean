/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MiddleWindowGoodMaj
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Middle Window Case 0 (`M_K < y₀`) Closure

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero `HardGap`):
proves `mid_window_case0_vanish`: for every `c > √2` and `ε > 0`, letting `a = (c + √2) / 4`,
`y₀ = a √(L₂ L₃)`, on `B_c0 = {t ∈ B \ midExtremeBadSet T₀ B | walkMax 1 Z_t K < y₀}` for any
`Δ_M`-separated `B ⊆ [T₀, 2 T₀]` (`Δ_M ≥ exp(c √(L₂ L₃))`),
`(1 / T₀) ∑_{t ∈ B_c0} (omniLaplaceMidGood T₀ t)² < ε`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open BallotBessel.ProbEngine (driftedWalk walkMax walkSum)
open MicroWindow.SeamC (primeSet primeSet_prime)

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma separated_card_div_le {T₀ Δ_M : ℝ} {S : Finset ℝ}
    (hT₀ : 0 < T₀) (hΔ : 0 < Δ_M) (hΔ_le : Δ_M ≤ T₀)
    (hS : ∀ t ∈ S, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) :
    (S.card : ℝ) / T₀ ≤ 2 / Δ_M := by
  have hdisj : Set.PairwiseDisjoint (S : Set ℝ) (fun t => Set.Ico t (t + Δ_M)) := by
    intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x h1 h2
    have hsep' := hsep t₁ ht₁ t₂ ht₂ hne
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_of_nonpos (by linarith)] at hsep'; linarith [h1.2, h2.1]
    · rw [abs_of_nonneg (by linarith)] at hsep'; linarith [h2.2, h1.1]
  have hsub : (⋃ t ∈ S, Set.Ico t (t + Δ_M)) ⊆ Set.Ico T₀ (2 * T₀ + Δ_M) := by
    intro x hx; obtain ⟨t, ht, hI⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨(hS t ht).1.trans hI.1, lt_of_lt_of_le hI.2 (by linarith [(hS t ht).2])⟩
  have hvol_le : ∑ t ∈ S, volume (Set.Ico t (t + Δ_M)) ≤ volume (Set.Ico T₀ (2 * T₀ + Δ_M)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)]
    exact measure_mono hsub
  simp only [Real.volume_Ico, show ∀ t : ℝ, t + Δ_M - t = Δ_M by intro t; ring,
    show 2 * T₀ + Δ_M - T₀ = T₀ + Δ_M by ring] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_le
  have hreal : (S.card : ℝ) * Δ_M ≤ T₀ + Δ_M :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  rw [div_le_div_iff₀ hT₀ hΔ]; nlinarith

private lemma tendsto_L3_div_sqrt_L2L3 :
    Tendsto (fun T : ℝ => L_3 T / Real.sqrt (L_2 T * L_3 T)) atTop (𝓝 0) := by
  have hL2 : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x => by simp
  have h2 : Tendsto (fun T : ℝ => Real.sqrt (L_3 T / L_2 T)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (h1.comp hL2)
    simpa [Function.comp_def, L_3] using this
  refine h2.congr' ?_
  filter_upwards [hL2.eventually (Filter.eventually_ge_atTop (Real.exp 1))] with T hT
  have hL2p : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hL3p : 0 < L_3 T := by
    unfold L_3; exact lt_of_lt_of_le zero_lt_one (by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hT)
  rw [Real.sqrt_div hL3p.le, Real.sqrt_mul hL2p.le, div_eq_div_iff (Real.sqrt_pos.mpr hL2p).ne' (by positivity)]
  rw [mul_comm (Real.sqrt (L_2 T)) (Real.sqrt (L_3 T)), ← mul_assoc, Real.mul_self_sqrt hL3p.le]

set_option maxHeartbeats 1600000 in
/-- **Case 0 (`walkMax < y₀`) RH-Only Vanishing (`mid_window_case0_vanish`):**
Under `RiemannHypothesis` alone (zero `HardGap`), for every `c > √2` and `ε > 0`, letting
`a = (c + √2) / 4` and `y₀ = a √(L₂ L₃)`, for all `T₀ ≥ T_c0`, all `Δ_M ≥ exp(c √(L₂ L₃))`,
and any `Δ_M`-separated `B ⊆ [T₀, 2 T₀]`, setting `B' = B \ midExtremeBadSet T₀ B` and
`B_c0 = B'.filter (fun t => walkMax 1 (fun r => midWalkStep T₀ r t) (midK T₀) < y₀)`:
`(1 / T₀) ∑_{t ∈ B_c0} (omniLaplaceMidGood T₀ t)² < ε`. -/
theorem mid_window_case0_vanish {c ε : ℝ} (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    ∃ T_c0 : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_c0 ∧
      (RiemannHypothesis → ∀ {T₀ Δ_M : ℝ} {B : Finset ℝ},
        T_c0 ≤ T₀ → Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
        (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
        (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
        let a : ℝ := (c + Real.sqrt 2) / 4
        let y₀ : ℝ := a * Real.sqrt (L_2 T₀ * L_3 T₀)
        let B' : Finset ℝ := B \ midExtremeBadSet T₀ B
        let B_c0 : Finset ℝ := B'.filter fun t => walkMax 1 (fun r => midWalkStep T₀ r t) (midK T₀) < y₀
        (1 / T₀) * ∑ t ∈ B_c0, (omniLaplaceMidGood T₀ t) ^ 2 < ε) := by
  obtain ⟨C_U, T_bfh, hCU, _, hbfh⟩ := bfh_window_rh_only_majorant
  set a : ℝ := (c + Real.sqrt 2) / 4
  have h2a_lt_c : 2 * a < c := by dsimp only [a]; linarith
  have ha_pos : 0 < a := by
    have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    dsimp only [a]; linarith
  set ε₀ : ℝ := (c - 2 * a) / 4
  have hε0_pos : 0 < ε₀ := by dsimp only [ε₀]; linarith
  set lam : ℝ := (2 * a + 10) / ε₀ + 2
  have hlam_gt2 : 2 < lam := by dsimp only [lam]; linarith [div_pos (by linarith : 0 < 2 * a + 10) hε0_pos]
  have hlam_eps : (lam - 2) * ε₀ = 2 * a + 10 := by dsimp only [lam]; field_simp [hε0_pos.ne']; ring
  set C_0b : ℝ := 4 * (2 + 7 * (lam / 2) ^ 2)
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hL4_top : Tendsto L_4 atTop atTop := Real.tendsto_log_atTop.comp hL3_top
  have hL3_div_L2 : Tendsto (fun T : ℝ => L_3 T / L_2 T) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL2_top |>.congr fun T => by simp [L_3]
  have hrt_top : Tendsto (fun T : ℝ => Real.sqrt (L_2 T * L_3 T)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.atTop_mul_atTop₀ hL2_top hL3_top)
  have hc_pos : 0 < c := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hc
  have hsub_log : Tendsto (fun T : ℝ => c * Real.sqrt (L_2 T * L_3 T) / Real.log T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => c * x / Real.exp x) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul c |>.congr fun x => by
        rw [pow_one, Real.exp_neg, div_eq_mul_inv]
    refine squeeze_zero' ?_ ?_ (h1.comp hL2_top)
    · filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ)] with T hT
      have hlogp : 0 < Real.log T := Real.log_pos (by linarith); positivity
    · filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ),
        hL2_top.eventually (Filter.eventually_ge_atTop 100),
        hL3_top.eventually (Filter.eventually_ge_atTop 10)] with T hT hL2 hL3
      have hlogT : Real.log T = Real.exp (L_2 T) := by unfold L_2; exact (Real.exp_log (Real.log_pos (by linarith))).symm
      have hL3_le : L_3 T ≤ L_2 T := Real.log_le_self (by linarith)
      have hrt_le : Real.sqrt (L_2 T * L_3 T) ≤ L_2 T := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      simp only [Function.comp_apply, ← hlogT]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrt_le (by linarith)) (Real.log_pos (by linarith)).le
  -- Asymptotic decay of Subcase 0a, Subcase 0b main, and Subcase 0b MV error
  have hdec_0a : Tendsto (fun T₀ : ℝ =>
      2 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) - 2 * ε₀ * Real.sqrt (L_2 T₀ * L_3 T₀)))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun T₀ : ℝ => 2 * Real.exp (-ε₀ * Real.sqrt (L_2 T₀ * L_3 T₀))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hrt_top.const_mul_atTop hε0_pos))).const_mul 2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hdom
    filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop 100),
      hL3_top.eventually (Filter.eventually_ge_atTop (max 100 (C_U + 500))),
      (tendsto_order.mp tendsto_L3_div_sqrt_L2L3).2 (ε₀ / 3000000) (by positivity)] with T₀ hL2 hL3 hrat
    have hL3_ge : 100 ≤ L_3 T₀ := le_trans (le_max_left _ _) hL3
    have hL3_CU : C_U + 500 ≤ L_3 T₀ := le_trans (le_max_right _ _) hL3
    have hrt_pos : 0 < Real.sqrt (L_2 T₀ * L_3 T₀) := Real.sqrt_pos.mpr (by nlinarith)
    have hL3_lt := (div_lt_iff₀ hrt_pos).mp hrat
    have hL4_le : L_4 T₀ ≤ L_3 T₀ := Real.log_le_self (by linarith)
    have hres_le : midResCut T₀ ≤ 1000000 * L_3 T₀ := by
      unfold midResCut; have : Real.sqrt (L_3 T₀) ≤ L_3 T₀ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      linarith
    have hsq_le : (L_2 T₀ + 1) ^ 2 ≤ Real.exp (3 * L_3 T₀) := by
      have h1 : L_2 T₀ + 1 ≤ 2 * L_2 T₀ := by linarith
      have h2 : (2 * L_2 T₀) ^ 2 = 4 * Real.exp (2 * L_3 T₀) := by
        rw [show 2 * L_3 T₀ = ((2 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul]; unfold L_3; rw [Real.exp_log (by linarith)]; ring
      have h4 : (4 : ℝ) ≤ Real.exp (L_3 T₀) := by linarith [Real.add_one_le_exp (L_3 T₀)]
      calc (L_2 T₀ + 1) ^ 2 ≤ (2 * L_2 T₀) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
        _ = 4 * Real.exp (2 * L_3 T₀) := h2
        _ ≤ Real.exp (L_3 T₀) * Real.exp (2 * L_3 T₀) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ = Real.exp (3 * L_3 T₀) := by rw [← Real.exp_add]; congr 1; ring
    calc 2 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) - 2 * ε₀ * Real.sqrt (L_2 T₀ * L_3 T₀))
        ≤ 2 * Real.exp (3 * L_3 T₀) * Real.exp (2 * (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) - 2 * ε₀ * Real.sqrt (L_2 T₀ * L_3 T₀)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) (Real.exp_pos _).le
      _ = 2 * Real.exp (3 * L_3 T₀ + 2 * (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) - 2 * ε₀ * Real.sqrt (L_2 T₀ * L_3 T₀)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (-ε₀ * Real.sqrt (L_2 T₀ * L_3 T₀)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hdec_0b : Tendsto (fun T₀ : ℝ =>
      4 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) - 10 * Real.sqrt (L_2 T₀ * L_3 T₀)) *
        (C_0b * Real.exp ((lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2) + 1)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun T₀ : ℝ => (4 * (C_0b + 1)) * Real.exp (-Real.sqrt (L_2 T₀ * L_3 T₀))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hrt_top)).const_mul (4 * (C_0b + 1))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hdom
    set A_lam : ℝ := lam ^ 2 / 2 + 15 * lam ^ 2 + 3000000
    have hAlam_pos : 0 < A_lam := by dsimp only [A_lam]; positivity
    filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop 100),
      hL3_top.eventually (Filter.eventually_ge_atTop (max 100 (C_U + 500))),
      (tendsto_order.mp tendsto_L3_div_sqrt_L2L3).2 (1 / A_lam) (by positivity)] with T₀ hL2 hL3 hrat
    have hL3_ge : 100 ≤ L_3 T₀ := le_trans (le_max_left _ _) hL3
    have hL3_CU : C_U + 500 ≤ L_3 T₀ := le_trans (le_max_right _ _) hL3
    have hrt_pos : 0 < Real.sqrt (L_2 T₀ * L_3 T₀) := Real.sqrt_pos.mpr (by nlinarith)
    have hL3_lt := (div_lt_iff₀ hrt_pos).mp hrat
    have hL4_le : L_4 T₀ ≤ L_3 T₀ := Real.log_le_self (by linarith)
    have hres_le : midResCut T₀ ≤ 1000000 * L_3 T₀ := by
      unfold midResCut; have : Real.sqrt (L_3 T₀) ≤ L_3 T₀ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      linarith
    have hsq_le : (L_2 T₀ + 1) ^ 2 ≤ Real.exp (3 * L_3 T₀) := by
      have h1 : L_2 T₀ + 1 ≤ 2 * L_2 T₀ := by linarith
      have h2 : (2 * L_2 T₀) ^ 2 = 4 * Real.exp (2 * L_3 T₀) := by
        rw [show 2 * L_3 T₀ = ((2 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul]; unfold L_3; rw [Real.exp_log (by linarith)]; ring
      have h4 : (4 : ℝ) ≤ Real.exp (L_3 T₀) := by linarith [Real.add_one_le_exp (L_3 T₀)]
      calc (L_2 T₀ + 1) ^ 2 ≤ (2 * L_2 T₀) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
        _ = 4 * Real.exp (2 * L_3 T₀) := h2
        _ ≤ Real.exp (L_3 T₀) * Real.exp (2 * L_3 T₀) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ = Real.exp (3 * L_3 T₀) := by rw [← Real.exp_add]; congr 1; ring
    have he_ge1 : (1 : ℝ) ≤ Real.exp ((lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2) := Real.one_le_exp (by positivity)
    have hbr_le : C_0b * Real.exp ((lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2) + 1 ≤
        (C_0b + 1) * Real.exp ((lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2) := by nlinarith
    have h1_le : (lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2 + 3 * L_3 T₀ + 2 * (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) ≤
        A_lam * L_3 T₀ := by dsimp only [A_lam]; nlinarith
    have h2_le : A_lam * L_3 T₀ ≤ Real.sqrt (L_2 T₀ * L_3 T₀) := by
      have := mul_le_mul_of_nonneg_left hL3_lt.le hAlam_pos.le
      rwa [show A_lam * (1 / A_lam * Real.sqrt (L_2 T₀ * L_3 T₀)) = Real.sqrt (L_2 T₀ * L_3 T₀) by field_simp [hAlam_pos.ne']] at this
    calc 4 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) - 10 * Real.sqrt (L_2 T₀ * L_3 T₀)) *
            (C_0b * Real.exp ((lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2) + 1)
        ≤ 4 * Real.exp (3 * L_3 T₀) * Real.exp (2 * (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) - 10 * Real.sqrt (L_2 T₀ * L_3 T₀)) *
            ((C_0b + 1) * Real.exp ((lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) (Real.exp_pos _).le)
            hbr_le (by positivity) (by positivity)
      _ = (4 * (C_0b + 1)) * Real.exp (3 * L_3 T₀ + (2 * (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) - 10 * Real.sqrt (L_2 T₀ * L_3 T₀)) +
            ((lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2)) := by
          conv_rhs => rw [Real.exp_add, Real.exp_add]
          ring
      _ ≤ (4 * (C_0b + 1)) * Real.exp (-Real.sqrt (L_2 T₀ * L_3 T₀)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hev : ∀ᶠ T₀ : ℝ in atTop,
      max T_bfh 10000 ≤ T₀ ∧ (10 : ℝ) ^ 8 ≤ L_2 T₀ ∧ 100 ≤ L_3 T₀ ∧ L_3 T₀ ≤ L_2 T₀ / 100 ∧
      10 ≤ midK0 T₀ ∧ 10 ^ 7 ≤ midK T₀ ∧ (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000 ∧
      (midK T₀ : ℝ) ≤ L_2 T₀ ∧
      Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ T₀ ∧ 1 ≤ Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ∧
      (10000 * (lam + 2) ^ 2 * (L_2 T₀) ^ 4 + 200 ≤ Real.log (T₀ - 1)) ∧
      2 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) - 2 * ε₀ * Real.sqrt (L_2 T₀ * L_3 T₀)) < ε / 2 ∧
      4 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) - 10 * Real.sqrt (L_2 T₀ * L_3 T₀)) *
        (C_0b * Real.exp ((lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2) + 1) < ε / 2 := by
    have hpoly_log : ∀ᶠ T₀ : ℝ in atTop, 10000 * (lam + 2) ^ 2 * (L_2 T₀) ^ 4 + 200 ≤ Real.log (T₀ - 1) := by
      have h1 : Tendsto (fun x : ℝ => (10000 * (lam + 2) ^ 2 * x ^ 4 + 200) / Real.exp x) atTop (𝓝 0) := by
        have h4 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul (10000 * (lam + 2) ^ 2)
        have h0 := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 200
        have hsum : Tendsto (fun x : ℝ => (10000 * (lam + 2) ^ 2) * (x ^ 4 * Real.exp (-x)) + 200 * Real.exp (-x)) atTop (𝓝 0) := by
          simpa using h4.add h0
        exact hsum.congr fun x => by rw [Real.exp_neg, add_div, div_eq_mul_inv, div_eq_mul_inv]; ring
      filter_upwards [(tendsto_order.mp (h1.comp hL2_top)).2 (1 / 2) (by norm_num),
        Filter.eventually_ge_atTop (10000 : ℝ)] with T₀ hlt hT
      have hlogT : Real.log T₀ = Real.exp (L_2 T₀) := by unfold L_2; exact (Real.exp_log (Real.log_pos (by linarith))).symm
      have hlt' := (div_lt_iff₀ (Real.exp_pos (L_2 T₀))).mp hlt
      have hlogT1 : Real.log T₀ / 2 ≤ Real.log (T₀ - 1) := by
        have h := Real.log_le_log (by positivity) (show T₀ / 2 ≤ T₀ - 1 by linarith)
        rw [Real.log_div (by linarith) two_ne_zero] at h
        have h4 : 4 ≤ Real.log T₀ := by
          have : Real.exp 4 ≤ T₀ := by
            have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
              _ ≤ T₀ := by linarith
          rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) this
        linarith [Real.log_two_lt_d9]
      rw [← hlogT] at hlt'; linarith
    filter_upwards [Filter.eventually_ge_atTop (max T_bfh 10000),
      hL2_top.eventually (Filter.eventually_ge_atTop ((10 : ℝ) ^ 8)),
      hL3_top.eventually (Filter.eventually_ge_atTop 100),
      (tendsto_order.mp hL3_div_L2).2 (1 / 200) (by norm_num),
      (tendsto_order.mp hsub_log).2 1 zero_lt_one,
      hpoly_log,
      (tendsto_order.mp hdec_0a).2 (ε / 2) (by positivity),
      (tendsto_order.mp hdec_0b).2 (ε / 2) (by positivity)] with T₀ hT hL2 hL3 hrat hsub hpl h0a h0b
    have hT10k : 10000 ≤ T₀ := le_trans (le_max_right _ _) hT
    have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
    have hL3_le : L_3 T₀ ≤ L_2 T₀ / 200 := by linarith [(div_lt_iff₀ (by linarith : 0 < L_2 T₀)).mp hrat]
    have hk0_ge : 10 ≤ midK0 T₀ := Nat.le_floor (by norm_cast; linarith)
    have hk0_le : (midK0 T₀ : ℝ) ≤ 2 * L_3 T₀ := Nat.floor_le (by linarith)
    have hk0_gt : 2 * L_3 T₀ - 1 < (midK0 T₀ : ℝ) := Nat.sub_one_lt_floor _
    have hk1_ge : L2Prime T₀ ≤ (midK1 T₀ : ℝ) := Nat.le_ceil _
    have hk1_lt : (midK1 T₀ : ℝ) < L2Prime T₀ + 1 := Nat.ceil_lt_add_one (by unfold L2Prime; linarith)
    have hk0_le_k1 : midK0 T₀ ≤ midK1 T₀ := by exact_mod_cast (by unfold L2Prime at hk1_ge; linarith : (midK0 T₀ : ℝ) ≤ (midK1 T₀ : ℝ))
    have hK_eq : (midK T₀ : ℝ) = (midK1 T₀ : ℝ) - (midK0 T₀ : ℝ) := by unfold midK; exact Nat.cast_sub hk0_le_k1
    have hK_hi : (midK T₀ : ℝ) ≤ L_2 T₀ := by unfold L2Prime at hk1_lt; linarith
    have hK_ge : 10 ^ 7 ≤ midK T₀ := by
      have : ((10 ^ 7 : ℕ) : ℝ) ≤ (midK T₀ : ℝ) := by push_cast; unfold L2Prime at hk1_ge; linarith
      exact_mod_cast this
    have hK_ek0 : (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000 := by
      have h1 : Real.exp (2 * L_3 T₀ - 1) ≤ Real.exp (midK0 T₀ : ℝ) := Real.exp_le_exp.mpr hk0_gt.le
      have h2 : Real.exp (2 * L_3 T₀ - 1) = (L_2 T₀) ^ 2 / Real.exp 1 := by
        rw [Real.exp_sub, show 2 * L_3 T₀ = ((2 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul]
        unfold L_3; rw [Real.exp_log (by linarith)]
      have h3 : 1000 * L_2 T₀ ≤ (L_2 T₀) ^ 2 / Real.exp 1 := by rw [le_div_iff₀ (Real.exp_pos 1)]; nlinarith [Real.exp_one_lt_d9]
      linarith
    have hexp_le_T0 : Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ T₀ := by
      conv_rhs => rw [← Real.exp_log (by linarith : 0 < T₀)]
      exact Real.exp_le_exp.mpr ((div_lt_one hlogT_pos).mp hsub).le
    exact ⟨hT, hL2, hL3, by linarith, hk0_ge, hK_ge, hK_ek0, hK_hi, hexp_le_T0, Real.one_le_exp (by positivity), hpl, h0a, h0b⟩
  obtain ⟨T_raw, hTraw⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max T_raw (Real.exp (Real.exp (Real.exp 3))), le_max_right _ _,
    fun hRH {T₀ Δ_M B} hT₀ hΔ_lb hB hsep => ?_⟩
  intro a' y₀ B' B_c0
  have ha_eq : a' = a := rfl
  obtain ⟨hTbfh10k, hL2, hL3, hL3_le, hk0_ge, hK_ge, hK_ek0, hK_hi, hexp_le_T0, hexp_ge1, hpl, h0a, h0b⟩ :=
    hTraw T₀ (le_trans (le_max_left _ _) hT₀)
  have hTbfh : T_bfh ≤ T₀ := le_trans (le_max_left _ _) hTbfh10k
  have hT10k : 10000 ≤ T₀ := le_trans (le_max_right _ _) hTbfh10k
  have hT₀_pos : 0 < T₀ := by linarith
  have hΔ_ge1 : 1 ≤ Δ_M := hexp_ge1.trans hΔ_lb
  have hsep1 : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂| := fun t₁ h1 t₂ h2 hne => hΔ_ge1.trans (hsep t₁ h1 t₂ h2 hne)
  set C_rem : ℝ := midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2
  set V₀ : ℝ := ε₀ * Real.sqrt (L_2 T₀ * L_3 T₀)
  have hgood_bd : ∀ t ∈ B_c0,
      omniLaplaceMidGood T₀ t ≤
        Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) * (((midK T₀ : ℝ) + 1) * Real.exp y₀) := fun t ht => by
    have ht_B' : t ∈ B' := (Finset.mem_filter.mp ht).1
    have ht_B : t ∈ B := (Finset.mem_sdiff.mp ht_B').1
    have hM_lt : walkMax 1 (fun r => midWalkStep T₀ r t) (midK T₀) < y₀ := (Finset.mem_filter.mp ht).2
    have h1 := omniLaplaceMidGood_le_walk_sum hRH (fun {s} hs0 hs1 => hbfh hRH hTbfh (hB t ht_B).1 (hB t ht_B).2 hs0 hs1)
      hL2 hL3 hL3_le hk0_ge hK_ge hK_ek0
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ j ∈ Finset.range (midK T₀ + 1), Real.exp (driftedWalk 1 (fun r => midWalkStep T₀ r t) j)
        ≤ ∑ _j ∈ Finset.range (midK T₀ + 1), Real.exp y₀ := Finset.sum_le_sum fun j hj => by
          apply Real.exp_le_exp.mpr
          have hle : driftedWalk 1 (fun r => midWalkStep T₀ r t) j ≤ walkMax 1 (fun r => midWalkStep T₀ r t) (midK T₀) :=
            Finset.le_sup' (fun j => driftedWalk 1 (fun r => midWalkStep T₀ r t) j) hj
          linarith
      _ = ((midK T₀ : ℝ) + 1) * Real.exp y₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  -- Split `B_c0` into `B_0a` (`lowPrimePoly ≤ V₀`) and `B_0b` (`V₀ < lowPrimePoly`)
  set B_0a : Finset ℝ := B_c0.filter fun t => lowPrimePoly T₀ t ≤ V₀
  set B_0b : Finset ℝ := B_c0.filter fun t => V₀ < lowPrimePoly T₀ t
  have hsplit_c0 : ∑ t ∈ B_c0, (omniLaplaceMidGood T₀ t) ^ 2 =
      (∑ t ∈ B_0a, (omniLaplaceMidGood T₀ t) ^ 2) + ∑ t ∈ B_0b, (omniLaplaceMidGood T₀ t) ^ 2 := by
    have hu : B_c0 = B_0a ∪ B_0b := by
      ext t; simp only [B_0a, B_0b, Finset.mem_union, Finset.mem_filter]; constructor
      · intro h; rcases le_or_gt (lowPrimePoly T₀ t) V₀ with hle | hgt; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd : Disjoint B_0a B_0b := Finset.disjoint_left.mpr fun t h1 h2 => by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    conv_lhs => rw [hu]
    exact Finset.sum_union hd
  -- Subcase 0a: deterministic `Δ_M`-separation bound
  have hbound_0a : (1 / T₀) * ∑ t ∈ B_0a, (omniLaplaceMidGood T₀ t) ^ 2 < ε / 2 := by
    have hcard_0a : (B_0a.card : ℝ) / T₀ ≤ 2 / Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) := by
      have hsubB : B_0a ⊆ B := ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans Finset.sdiff_subset
      exact separated_card_div_le hT₀_pos (Real.exp_pos _) hexp_le_T0 (fun t ht => hB t (hsubB ht))
        (fun t₁ h1 t₂ h2 hne => hΔ_lb.trans (hsep t₁ (hsubB h1) t₂ (hsubB h2) hne))
    have hpt_0a : ∀ t ∈ B_0a, (omniLaplaceMidGood T₀ t) ^ 2 ≤
        (L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem + 2 * V₀ + 2 * y₀) := fun t ht => by
      have ht_c0 : t ∈ B_c0 := (Finset.mem_filter.mp ht).1
      have hlo : lowPrimePoly T₀ t ≤ V₀ := (Finset.mem_filter.mp ht).2
      have hnn : 0 ≤ omniLaplaceMidGood T₀ t := by
        unfold omniLaplaceMidGood
        exact Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_Icc fun _ _ => by split_ifs <;> positivity
      have h1 := hgood_bd t ht_c0
      have h2 : Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) * (((midK T₀ : ℝ) + 1) * Real.exp y₀) ≤
          (L_2 T₀ + 1) * Real.exp (C_rem + V₀ + y₀) := by
        rw [show Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) * (((midK T₀ : ℝ) + 1) * Real.exp y₀) =
          ((midK T₀ : ℝ) + 1) * Real.exp (C_rem + (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) + y₀) by
          conv_rhs => rw [Real.exp_add, Real.exp_add]
          ring]
        exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (midK0 T₀)]))
          (Real.exp_pos _).le (by linarith)
      calc (omniLaplaceMidGood T₀ t) ^ 2
          ≤ ((L_2 T₀ + 1) * Real.exp (C_rem + V₀ + y₀)) ^ 2 := pow_le_pow_left₀ hnn (h1.trans h2) 2
        _ = (L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem + 2 * V₀ + 2 * y₀) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hexp_eq : 2 * C_rem + 2 * V₀ + 2 * y₀ - c * Real.sqrt (L_2 T₀ * L_3 T₀) =
        2 * C_rem - 2 * ε₀ * Real.sqrt (L_2 T₀ * L_3 T₀) := by
      dsimp only [V₀, y₀, a', a, ε₀]; ring
    calc (1 / T₀) * ∑ t ∈ B_0a, (omniLaplaceMidGood T₀ t) ^ 2
        ≤ (1 / T₀) * ∑ _t ∈ B_0a, ((L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem + 2 * V₀ + 2 * y₀)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_0a) (by positivity)
      _ = ((B_0a.card : ℝ) / T₀) * ((L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem + 2 * V₀ + 2 * y₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 / Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀))) * ((L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem + 2 * V₀ + 2 * y₀)) :=
          mul_le_mul_of_nonneg_right hcard_0a (by positivity)
      _ = 2 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem - 2 * ε₀ * Real.sqrt (L_2 T₀ * L_3 T₀)) := by
          rw [← hexp_eq, Real.exp_sub]; ring
      _ < ε / 2 := h0a
  -- Subcase 0b: exponential tilt on `lowPrimePoly > V₀` via `mid_window_sobolev_realTruncExp_bound`
  have hbound_0b : (1 / T₀) * ∑ t ∈ B_0b, (omniLaplaceMidGood T₀ t) ^ 2 < ε / 2 := by
    set R_deg : ℕ := ⌊(lam / 2 + 1) * 1000 * (midK T₀ : ℝ) ^ 2⌋₊
    set B_lo : ℕ := ⌊Real.exp (Real.exp (midK0 T₀ : ℝ))⌋₊
    set δ : ℝ := Real.exp (-(midK0 T₀ : ℝ))
    have hK_pos : (0 : ℝ) < (midK T₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_gt : (lam / 2 + 1) * 1000 * (midK T₀ : ℝ) ^ 2 - 1 < (R_deg : ℝ) := Nat.sub_one_lt_floor _
    have hR_le : (R_deg : ℝ) ≤ (lam / 2 + 1) * 1000 * (midK T₀ : ℝ) ^ 2 := Nat.floor_le (by positivity)
    have hR_ge2 : 2 ≤ R_deg := Nat.le_floor (by
      have hK7 : (10 ^ 7 : ℝ) ≤ (midK T₀ : ℝ) := by exact_mod_cast hK_ge
      nlinarith)
    have hBlo_ge1 : 1 ≤ B_lo := Nat.le_floor (by
      have h1 : (1 : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
      exact_mod_cast (by linarith [Real.add_one_le_exp (Real.exp (midK0 T₀ : ℝ))] : (1 : ℝ) ≤ Real.exp (Real.exp (midK0 T₀ : ℝ))))
    have hpt_0b : ∀ t ∈ B_0b, (omniLaplaceMidGood T₀ t) ^ 2 ≤
        (4 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem - 10 * Real.sqrt (L_2 T₀ * L_3 T₀))) *
          (Real.exp (-2 * (midK0 T₀ : ℝ)) *
            (realTruncExp R_deg (primeShellPoly (lowPrimes T₀) (fun _ => -(lam / 2)) t)) ^ 2) := fun t ht => by
      have ht_c0 : t ∈ B_c0 := (Finset.mem_filter.mp ht).1
      have hlo_gt : V₀ < lowPrimePoly T₀ t := (Finset.mem_filter.mp ht).2
      have ht_notext : t ∉ midExtremeBadSet T₀ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht_c0).1).2
      have ht_B : t ∈ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht_c0).1).1
      have hPlow_bd : |lowPrimePoly T₀ t| ≤ 100 * ((midK T₀ : ℝ) ^ (3 / 2 : ℝ)) := by
        by_contra hgt; push Not at hgt
        unfold midExtremeBadSet at ht_notext
        simp only [Finset.mem_filter, not_and, not_or] at ht_notext
        exact absurd hgt (ht_notext ht_B).2.2
      have hP_scaled : primeShellPoly (lowPrimes T₀) (fun _ => -(lam / 2)) t = (lam / 2) * lowPrimePoly T₀ t := by
        unfold lowPrimePoly primeShellPoly; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      have hx_le_R : |(lam / 2) * lowPrimePoly T₀ t| ≤ (R_deg : ℝ) / 10 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < lam / 2)]
        have hK32 : (midK T₀ : ℝ) ^ (3 / 2 : ℝ) ≤ (midK T₀ : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast (midK T₀ : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ midK T₀ by omega)) (by norm_num)
        have hK7 : (10 ^ 7 : ℝ) ≤ (midK T₀ : ℝ) := by exact_mod_cast hK_ge
        nlinarith
      have htrunc := exp_two_le_four_realTruncExp_sq hR_ge2 hx_le_R
      have hnn : 0 ≤ omniLaplaceMidGood T₀ t := by
        unfold omniLaplaceMidGood
        exact Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_Icc fun _ _ => by split_ifs <;> positivity
      have h1 := pow_le_pow_left₀ hnn (hgood_bd t ht_c0) 2
      have h2 : (Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) * (((midK T₀ : ℝ) + 1) * Real.exp y₀)) ^ 2 =
          ((midK T₀ : ℝ) + 1) ^ 2 * Real.exp (2 * C_rem + 2 * y₀ - (lam - 2) * lowPrimePoly T₀ t) *
            Real.exp (-2 * (midK0 T₀ : ℝ)) * Real.exp (2 * ((lam / 2) * lowPrimePoly T₀ t)) := by
        have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, hcast]
        have hcomb : Real.exp (2 * C_rem) * Real.exp (2 * (lowPrimePoly T₀ t - (midK0 T₀ : ℝ))) * Real.exp (2 * y₀) =
            Real.exp (2 * C_rem + 2 * y₀ - (lam - 2) * lowPrimePoly T₀ t) *
              Real.exp (-2 * (midK0 T₀ : ℝ)) * Real.exp (2 * ((lam / 2) * lowPrimePoly T₀ t)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (2 * C_rem) * Real.exp (2 * (lowPrimePoly T₀ t - (midK0 T₀ : ℝ))) * (((midK T₀ : ℝ) + 1) ^ 2 * Real.exp (2 * y₀))
            = ((midK T₀ : ℝ) + 1) ^ 2 * (Real.exp (2 * C_rem) * Real.exp (2 * (lowPrimePoly T₀ t - (midK0 T₀ : ℝ))) * Real.exp (2 * y₀)) := by ring
          _ = _ := by rw [hcomb]; ring
      have hcomb_y : 2 * y₀ - (lam - 2) * lowPrimePoly T₀ t ≤ -10 * Real.sqrt (L_2 T₀ * L_3 T₀) := by
        have h1' : (lam - 2) * V₀ ≤ (lam - 2) * lowPrimePoly T₀ t := mul_le_mul_of_nonneg_left hlo_gt.le (by linarith)
        have h2' : 2 * y₀ - (lam - 2) * V₀ = -10 * Real.sqrt (L_2 T₀ * L_3 T₀) := by
          dsimp only [y₀, a', V₀]; rw [show (lam - 2) * (ε₀ * Real.sqrt (L_2 T₀ * L_3 T₀)) = ((lam - 2) * ε₀) * Real.sqrt (L_2 T₀ * L_3 T₀) by ring, hlam_eps]; ring
        linarith
      refine h1.trans ?_
      rw [h2, hP_scaled]
      calc ((midK T₀ : ℝ) + 1) ^ 2 * Real.exp (2 * C_rem + 2 * y₀ - (lam - 2) * lowPrimePoly T₀ t) *
              Real.exp (-2 * (midK0 T₀ : ℝ)) * Real.exp (2 * ((lam / 2) * lowPrimePoly T₀ t))
          ≤ (L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem - 10 * Real.sqrt (L_2 T₀ * L_3 T₀)) *
              Real.exp (-2 * (midK0 T₀ : ℝ)) * (4 * (realTruncExp R_deg ((lam / 2) * lowPrimePoly T₀ t)) ^ 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul
              (pow_le_pow_left₀ (by linarith) (by linarith) 2) (Real.exp_le_exp.mpr (by linarith))
              (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le) htrunc (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have hsub_0b : B_0b ⊆ B := ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans Finset.sdiff_subset
    have hsob := mid_window_sobolev_realTruncExp_bound
      (P := lowPrimes T₀) (B := B_lo) (R_deg := R_deg) (T₀ := T₀) (δ := δ)
      (fun p hp => primeSet_prime _ p hp) hBlo_ge1 (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      (by omega) (by linarith) (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))
      (fun _ => -(lam / 2))
      (fun t ht => hB t (hsub_0b ht))
      (fun t₁ h1 t₂ h2 hne => hsep1 t₁ (hsub_0b h1) t₂ (hsub_0b h2) hne)
    dsimp only at hsob
    -- Bound the main Sobolev term and MV error term after multiplying by `exp(-2 k₀)`
    have hmain_le : Real.exp (-2 * (midK0 T₀ : ℝ)) *
        ((4 / δ) * (2 + δ ^ 2 * ∑ p ∈ lowPrimes T₀, (-(lam / 2) * Real.log (p : ℝ)) ^ 2 / (p : ℝ)) *
          Real.exp (2 * shellVar (lowPrimes T₀) (fun _ => -(lam / 2)))) ≤
        C_0b * Real.exp ((lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2) := by
      have hgal : δ ^ 2 * ∑ p ∈ lowPrimes T₀, (-(lam / 2) * Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 7 * (lam / 2) ^ 2 := by
        unfold lowPrimes
        have hrew : δ ^ 2 * ∑ p ∈ primeSet (Real.exp (Real.exp (midK0 T₀ : ℝ))), (-(lam / 2) * Real.log (p : ℝ)) ^ 2 / (p : ℝ) =
            (lam / 2) ^ 2 * (Real.exp (-2 * (midK0 T₀ : ℝ)) * ∑ p ∈ primeSet (Real.exp (Real.exp (midK0 T₀ : ℝ))), (Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by
          dsimp only [δ]; rw [← Real.exp_nat_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by push_cast; ring
        rw [hrew]
        exact (mul_le_mul_of_nonneg_left (gallagher_short_interval_sobolev_bound.2 (midK0 T₀) (by omega)) (by positivity)).trans_eq (mul_comm _ _)
      have hvar_le : 2 * shellVar (lowPrimes T₀) (fun _ => -(lam / 2)) ≤ (lam ^ 2 / 2) * L_3 T₀ + 15 * lam ^ 2 := by
        unfold shellVar lowPrimes
        have hsum_eq : ∑ p ∈ primeSet (Real.exp (Real.exp (midK0 T₀ : ℝ))), (-(lam / 2)) ^ 2 / (p : ℝ) =
            (lam / 2) ^ 2 * ∑ p ∈ primeSet (Real.exp (Real.exp (midK0 T₀ : ℝ))), (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
        have hmert := sum_inv_prime_le_log_log_add (y := Real.exp (Real.exp (midK0 T₀ : ℝ))) (by
          apply Real.exp_le_exp.mpr; have hk0_r : (10 : ℝ) ≤ (midK0 T₀ : ℝ) := by exact_mod_cast hk0_ge
          linarith [Real.add_one_le_exp (midK0 T₀ : ℝ)])
        rw [Real.log_exp, Real.log_exp] at hmert
        have hk0_le : (midK0 T₀ : ℝ) ≤ 2 * L_3 T₀ := Nat.floor_le (by linarith)
        rw [hsum_eq]; nlinarith [sq_nonneg lam]
      have hδ_inv : Real.exp (-2 * (midK0 T₀ : ℝ)) * (4 / δ) ≤ 4 := by
        dsimp only [δ]; rw [div_eq_mul_inv, Real.exp_neg, inv_inv, ← mul_assoc, mul_comm _ 4, mul_assoc, ← Real.exp_add]
        have : Real.exp (-2 * (midK0 T₀ : ℝ) + (midK0 T₀ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (midK0 T₀)])
        linarith
      calc Real.exp (-2 * (midK0 T₀ : ℝ)) * ((4 / δ) * (2 + δ ^ 2 * ∑ p ∈ lowPrimes T₀, (-(lam / 2) * Real.log (p : ℝ)) ^ 2 / (p : ℝ)) *
              Real.exp (2 * shellVar (lowPrimes T₀) (fun _ => -(lam / 2))))
          = (Real.exp (-2 * (midK0 T₀ : ℝ)) * (4 / δ)) *
              (2 + δ ^ 2 * ∑ p ∈ lowPrimes T₀, (-(lam / 2) * Real.log (p : ℝ)) ^ 2 / (p : ℝ)) *
              Real.exp (2 * shellVar (lowPrimes T₀) (fun _ => -(lam / 2))) := by ring
        _ ≤ 4 * (2 + 7 * (lam / 2) ^ 2) * Real.exp ((lam ^ 2 / 2) * L_3 T₀ + 15 * lam ^ 2) :=
            mul_le_mul (mul_le_mul hδ_inv (by linarith) (by positivity) (by norm_num))
              (Real.exp_le_exp.mpr hvar_le) (Real.exp_pos _).le (by positivity)
        _ ≤ C_0b * Real.exp ((lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2) := by
            dsimp only [C_0b]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    have herr_le : Real.exp (-2 * (midK0 T₀ : ℝ)) *
        ((4 / δ) * (2 * (B_lo : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1)) *
          (((R_deg + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ lowPrimes T₀, |-(lam / 2)| / Real.sqrt (p : ℝ))) ^ R_deg) ^ 2 *
          (2 + (∑ p ∈ lowPrimes T₀, |δ * -(lam / 2) * Real.log (p : ℝ)| / Real.sqrt (p : ℝ)) ^ 2)) ≤ 1 := by
      have hBlo_le : (B_lo : ℝ) ≤ Real.exp ((L_2 T₀) ^ 2) := by
        have h1 : (B_lo : ℝ) ≤ Real.exp (Real.exp (midK0 T₀ : ℝ)) := Nat.floor_le (Real.exp_pos _).le
        have h2 : Real.exp (midK0 T₀ : ℝ) ≤ (L_2 T₀) ^ 2 := by
          have hk0_le : (midK0 T₀ : ℝ) ≤ 2 * L_3 T₀ := Nat.floor_le (by linarith)
          calc Real.exp (midK0 T₀ : ℝ) ≤ Real.exp (2 * L_3 T₀) := Real.exp_le_exp.mpr hk0_le
            _ = (L_2 T₀) ^ 2 := by rw [show 2 * L_3 T₀ = ((2 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul]; unfold L_3; rw [Real.exp_log (by linarith)]
        exact h1.trans (Real.exp_le_exp.mpr h2)
      have hcard_lo : ((lowPrimes T₀).card : ℝ) ≤ (B_lo : ℝ) := by
        have hsub : lowPrimes T₀ ⊆ Finset.Icc 1 B_lo := fun p hp =>
          Finset.mem_Icc.mpr ⟨(primeSet_prime _ p hp).one_le, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (by simp)
      have hMa_le : max 1 (∑ p ∈ lowPrimes T₀, |-(lam / 2)| / Real.sqrt (p : ℝ)) ≤ (lam + 1) * Real.exp ((L_2 T₀) ^ 2) := by
        have h1 : ∑ p ∈ lowPrimes T₀, |-(lam / 2)| / Real.sqrt (p : ℝ) ≤ (lam / 2) * (B_lo : ℝ) := by
          calc ∑ p ∈ lowPrimes T₀, |-(lam / 2)| / Real.sqrt (p : ℝ)
              ≤ ∑ _p ∈ lowPrimes T₀, (lam / 2) := Finset.sum_le_sum fun p hp => by
                rw [abs_neg, abs_of_pos (by linarith : 0 < lam / 2)]
                have hp1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (primeSet_prime _ p hp).one_le)
                exact div_le_self (by linarith) hp1
            _ = ((lowPrimes T₀).card : ℝ) * (lam / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (lam / 2) * (B_lo : ℝ) := by nlinarith only [hcard_lo, hlam_gt2]
        exact max_le (by nlinarith only [Real.one_le_exp (sq_nonneg (L_2 T₀)), hlam_gt2]) (by nlinarith only [h1, hBlo_le, hlam_gt2])
      have hMd_le : ∑ p ∈ lowPrimes T₀, |δ * -(lam / 2) * Real.log (p : ℝ)| / Real.sqrt (p : ℝ) ≤
          (lam / 2) * (L_2 T₀) ^ 2 * Real.exp ((L_2 T₀) ^ 2) := by
        calc ∑ p ∈ lowPrimes T₀, |δ * -(lam / 2) * Real.log (p : ℝ)| / Real.sqrt (p : ℝ)
            ≤ ∑ _p ∈ lowPrimes T₀, (lam / 2) * (L_2 T₀) ^ 2 := Finset.sum_le_sum fun p hp => by
              have hpr := primeSet_prime _ p hp
              have hp1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hpr.one_le)
              have hlp : Real.log (p : ℝ) ≤ (L_2 T₀) ^ 2 := by
                have hp_le : (p : ℝ) ≤ (B_lo : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
                calc Real.log (p : ℝ) ≤ Real.log (Real.exp ((L_2 T₀) ^ 2)) :=
                      Real.log_le_log (Nat.cast_pos.mpr hpr.pos) (hp_le.trans hBlo_le)
                  _ = (L_2 T₀) ^ 2 := Real.log_exp _
              have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
              have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith only [hlam_gt2] : 0 < lam / 2),
                abs_of_nonneg hlp0]
              exact (div_le_self (by positivity) hp1).trans
                (mul_le_mul (mul_le_of_le_one_left (by linarith only [hlam_gt2]) hδ1) hlp hlp0 (by linarith only [hlam_gt2]))
          _ = ((lowPrimes T₀).card : ℝ) * ((lam / 2) * (L_2 T₀) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Real.exp ((L_2 T₀) ^ 2) * ((lam / 2) * (L_2 T₀) ^ 2) :=
              mul_le_mul_of_nonneg_right (hcard_lo.trans hBlo_le) (by positivity)
          _ = (lam / 2) * (L_2 T₀) ^ 2 * Real.exp ((L_2 T₀) ^ 2) := by ring
      have hδ_inv : Real.exp (-2 * (midK0 T₀ : ℝ)) * (4 / δ) ≤ 4 := by
        dsimp only [δ]; rw [div_eq_mul_inv, Real.exp_neg, inv_inv, ← mul_assoc, mul_comm _ 4, mul_assoc, ← Real.exp_add]
        have : Real.exp (-2 * (midK0 T₀ : ℝ) + (midK0 T₀ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (midK0 T₀)])
        linarith
      -- Bound every factor by `exp(...)` and compare total exponent with `log (T₀ - 1)` via `hpl`
      have hpow_B : (B_lo : ℝ) ^ (2 * R_deg + 2) ≤ Real.exp (((2 * R_deg + 2 : ℕ) : ℝ) * (L_2 T₀) ^ 2) := by
        calc (B_lo : ℝ) ^ (2 * R_deg + 2) ≤ (Real.exp ((L_2 T₀) ^ 2)) ^ (2 * R_deg + 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) hBlo_le _
          _ = _ := by rw [← Real.exp_nat_mul]
      have hfac_R : (((R_deg + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ lowPrimes T₀, |-(lam / 2)| / Real.sqrt (p : ℝ))) ^ R_deg) ^ 2 ≤
          Real.exp (2 * ((R_deg : ℝ) + 1) + 2 * (R_deg : ℝ) * (lam + 1 + (L_2 T₀) ^ 2)) := by
        have hR1 : ((R_deg + 1 : ℕ) : ℝ) ≤ Real.exp ((R_deg : ℝ) + 1) := by push_cast; linarith [Real.add_one_le_exp ((R_deg : ℝ) + 1)]
        have hM1 : (lam + 1) * Real.exp ((L_2 T₀) ^ 2) ≤ Real.exp (lam + 1 + (L_2 T₀) ^ 2) := by
          rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (lam + 1)]) (Real.exp_pos _).le
        have hMp : (max 1 (∑ p ∈ lowPrimes T₀, |-(lam / 2)| / Real.sqrt (p : ℝ))) ^ R_deg ≤
            Real.exp ((R_deg : ℝ) * (lam + 1 + (L_2 T₀) ^ 2)) := by
          calc _ ≤ (Real.exp (lam + 1 + (L_2 T₀) ^ 2)) ^ R_deg := pow_le_pow_left₀ (by positivity) (hMa_le.trans hM1) _
            _ = _ := by rw [← Real.exp_nat_mul]
        calc _ ≤ (Real.exp ((R_deg : ℝ) + 1) * Real.exp ((R_deg : ℝ) * (lam + 1 + (L_2 T₀) ^ 2))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul hR1 hMp (by positivity) (Real.exp_pos _).le) 2
          _ = Real.exp (2 * ((R_deg : ℝ) + 1) + 2 * (R_deg : ℝ) * (lam + 1 + (L_2 T₀) ^ 2)) := by
              rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hfac_d : 2 + (∑ p ∈ lowPrimes T₀, |δ * -(lam / 2) * Real.log (p : ℝ)| / Real.sqrt (p : ℝ)) ^ 2 ≤
          Real.exp (2 * lam + 4 * (L_2 T₀) ^ 2 + 10) := by
        have h1 : (lam / 2) * (L_2 T₀) ^ 2 ≤ Real.exp (lam + (L_2 T₀) ^ 2) := by
          rw [Real.exp_add]
          exact mul_le_mul (by linarith [Real.add_one_le_exp lam]) (by linarith [Real.add_one_le_exp ((L_2 T₀) ^ 2)]) (sq_nonneg _) (Real.exp_pos _).le
        have h2 : ((lam / 2) * (L_2 T₀) ^ 2 * Real.exp ((L_2 T₀) ^ 2)) ^ 2 ≤ Real.exp (2 * lam + 4 * (L_2 T₀) ^ 2) := by
          calc _ ≤ (Real.exp (lam + (L_2 T₀) ^ 2) * Real.exp ((L_2 T₀) ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) 2
            _ = Real.exp (2 * lam + 4 * (L_2 T₀) ^ 2) := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        have h3 : (2 : ℝ) + Real.exp (2 * lam + 4 * (L_2 T₀) ^ 2) ≤ Real.exp 10 * Real.exp (2 * lam + 4 * (L_2 T₀) ^ 2) := by
          have he10 : (3 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
          have he1 : (1 : ℝ) ≤ Real.exp (2 * lam + 4 * (L_2 T₀) ^ 2) := Real.one_le_exp (by positivity)
          nlinarith
        have h4 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMd_le 2
        rw [← Real.exp_add] at h3
        have h3' : 2 + Real.exp (2 * lam + 4 * (L_2 T₀) ^ 2) ≤ Real.exp (2 * lam + 4 * (L_2 T₀) ^ 2 + 10) := by
          convert h3 using 2; ring
        linarith
      have hexp_tot : 10 + ((2 * R_deg + 2 : ℕ) : ℝ) * (L_2 T₀) ^ 2 +
          (2 * ((R_deg : ℝ) + 1) + 2 * (R_deg : ℝ) * (lam + 1 + (L_2 T₀) ^ 2)) +
          (2 * lam + 4 * (L_2 T₀) ^ 2 + 10) ≤ Real.log (T₀ - 1) := by
        have hR_L2 : (R_deg : ℝ) ≤ (lam / 2 + 1) * 1000 * (L_2 T₀) ^ 2 :=
          hR_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_hi 2) (by positivity))
        have hL2_sq : (10 : ℝ) ^ 16 ≤ (L_2 T₀) ^ 2 := by nlinarith only [hL2]
        have hL2_4 : (L_2 T₀) ^ 2 ≤ (L_2 T₀) ^ 4 := by
          have : (L_2 T₀) ^ 4 = (L_2 T₀) ^ 2 * (L_2 T₀) ^ 2 := by ring
          nlinarith only [hL2_sq, this]
        have hR_L2_4 : (R_deg : ℝ) * (L_2 T₀) ^ 2 ≤ (lam / 2 + 1) * 1000 * (L_2 T₀) ^ 4 := by
          have := mul_le_mul_of_nonneg_right hR_L2 (sq_nonneg (L_2 T₀))
          rwa [show (lam / 2 + 1) * 1000 * (L_2 T₀) ^ 2 * (L_2 T₀) ^ 2 = (lam / 2 + 1) * 1000 * (L_2 T₀) ^ 4 by ring] at this
        have hR_lam : (R_deg : ℝ) * (lam + 1) ≤ (lam + 2) ^ 2 * 1000 * (L_2 T₀) ^ 4 := by
          have h1 := mul_le_mul_of_nonneg_right hR_L2 (by linarith only [hlam_gt2] : 0 ≤ lam + 1)
          have h3 : (lam / 2 + 1) * (lam + 1) ≤ (lam + 2) ^ 2 := by nlinarith only [hlam_gt2]
          have h4 := mul_le_mul h3 hL2_4 (sq_nonneg _) (by positivity)
          nlinarith only [h1, h4]
        have hR_1 : (R_deg : ℝ) ≤ (lam + 2) ^ 2 * 1000 * (L_2 T₀) ^ 4 := by
          have h1 : (lam / 2 + 1) ≤ (lam + 2) ^ 2 := by nlinarith only [hlam_gt2]
          have h4 := mul_le_mul h1 hL2_4 (sq_nonneg _) (by positivity)
          nlinarith only [hR_L2, h4]
        have hlam_L24 : lam ≤ (lam + 2) ^ 2 * (L_2 T₀) ^ 4 := by nlinarith only [hlam_gt2, hL2_sq, hL2_4]
        have hL2_sq_le : (L_2 T₀) ^ 2 ≤ (lam + 2) ^ 2 * (L_2 T₀) ^ 4 :=
          hL2_4.trans (le_mul_of_one_le_left (by positivity) (by nlinarith only [hlam_gt2]))
        push_cast
        have hsum_bd : 10 + (2 * (R_deg : ℝ) + 2) * (L_2 T₀) ^ 2 +
            (2 * ((R_deg : ℝ) + 1) + 2 * (R_deg : ℝ) * (lam + 1 + (L_2 T₀) ^ 2)) +
            (2 * lam + 4 * (L_2 T₀) ^ 2 + 10) ≤ 10000 * (lam + 2) ^ 2 * (L_2 T₀) ^ 4 + 200 := by
          have hlam2 : lam / 2 + 1 ≤ (lam + 2) ^ 2 := by nlinarith only [hlam_gt2]
          have hL4_pos : 0 ≤ (L_2 T₀) ^ 4 := by positivity
          have hR_L2_4' : (R_deg : ℝ) * (L_2 T₀) ^ 2 ≤ (lam + 2) ^ 2 * 1000 * (L_2 T₀) ^ 4 :=
            hR_L2_4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam2 (by norm_num)) hL4_pos)
          linarith only [hR_L2_4', hR_lam, hR_1, hlam_L24, hL2_sq_le]
        exact hsum_bd.trans hpl
      have h8_le : (8 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      calc Real.exp (-2 * (midK0 T₀ : ℝ)) *
              ((4 / δ) * (2 * (B_lo : ℝ) ^ (2 * R_deg + 2) / (T₀ - 1)) *
                (((R_deg + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ lowPrimes T₀, |-(lam / 2)| / Real.sqrt (p : ℝ))) ^ R_deg) ^ 2 *
                (2 + (∑ p ∈ lowPrimes T₀, |δ * -(lam / 2) * Real.log (p : ℝ)| / Real.sqrt (p : ℝ)) ^ 2))
          = (Real.exp (-2 * (midK0 T₀ : ℝ)) * (4 / δ) * 2) *
              ((B_lo : ℝ) ^ (2 * R_deg + 2) *
                (((R_deg + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ lowPrimes T₀, |-(lam / 2)| / Real.sqrt (p : ℝ))) ^ R_deg) ^ 2 *
                (2 + (∑ p ∈ lowPrimes T₀, |δ * -(lam / 2) * Real.log (p : ℝ)| / Real.sqrt (p : ℝ)) ^ 2)) / (T₀ - 1) := by ring
        _ ≤ Real.exp 10 *
              (Real.exp (((2 * R_deg + 2 : ℕ) : ℝ) * (L_2 T₀) ^ 2) *
                Real.exp (2 * ((R_deg : ℝ) + 1) + 2 * (R_deg : ℝ) * (lam + 1 + (L_2 T₀) ^ 2)) *
                Real.exp (2 * lam + 4 * (L_2 T₀) ^ 2 + 10)) / (T₀ - 1) := by
            refine div_le_div_of_nonneg_right (mul_le_mul (by linarith)
              (mul_le_mul (mul_le_mul hpow_B hfac_R (by positivity) (Real.exp_pos _).le) hfac_d (by positivity) (by positivity))
              (by positivity) (Real.exp_pos _).le) (by linarith)
        _ = Real.exp (10 + ((2 * R_deg + 2 : ℕ) : ℝ) * (L_2 T₀) ^ 2 +
              (2 * ((R_deg : ℝ) + 1) + 2 * (R_deg : ℝ) * (lam + 1 + (L_2 T₀) ^ 2)) +
              (2 * lam + 4 * (L_2 T₀) ^ 2 + 10)) / (T₀ - 1) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp (Real.log (T₀ - 1)) / (T₀ - 1) :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp_tot) (by linarith)
        _ = 1 := by rw [Real.exp_log (by linarith), div_self (by linarith)]
    calc (1 / T₀) * ∑ t ∈ B_0b, (omniLaplaceMidGood T₀ t) ^ 2
        ≤ (4 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem - 10 * Real.sqrt (L_2 T₀ * L_3 T₀))) *
            (Real.exp (-2 * (midK0 T₀ : ℝ)) * ((1 / T₀) * ∑ t ∈ B_0b, (realTruncExp R_deg (primeShellPoly (lowPrimes T₀) (fun _ => -(lam / 2)) t)) ^ 2)) := by
          rw [show (4 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem - 10 * Real.sqrt (L_2 T₀ * L_3 T₀))) *
              (Real.exp (-2 * (midK0 T₀ : ℝ)) * ((1 / T₀) * ∑ t ∈ B_0b, (realTruncExp R_deg (primeShellPoly (lowPrimes T₀) (fun _ => -(lam / 2)) t)) ^ 2)) =
            (1 / T₀) * ∑ t ∈ B_0b, ((4 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem - 10 * Real.sqrt (L_2 T₀ * L_3 T₀))) *
              (Real.exp (-2 * (midK0 T₀ : ℝ)) * (realTruncExp R_deg (primeShellPoly (lowPrimes T₀) (fun _ => -(lam / 2)) t)) ^ 2)) by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_0b) (by positivity)
      _ ≤ (4 * (L_2 T₀ + 1) ^ 2 * Real.exp (2 * C_rem - 10 * Real.sqrt (L_2 T₀ * L_3 T₀))) *
            (C_0b * Real.exp ((lam ^ 2 / 2 + 2) * L_3 T₀ + 15 * lam ^ 2) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc Real.exp (-2 * (midK0 T₀ : ℝ)) * ((1 / T₀) * ∑ t ∈ B_0b, (realTruncExp R_deg (primeShellPoly (lowPrimes T₀) (fun _ => -(lam / 2)) t)) ^ 2)
              ≤ Real.exp (-2 * (midK0 T₀ : ℝ)) * _ := mul_le_mul_of_nonneg_left hsob (Real.exp_pos _).le
            _ = _ + _ := mul_add _ _ _
            _ ≤ _ := add_le_add hmain_le herr_le
      _ < ε / 2 := h0b
  rw [hsplit_c0, mul_add]; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `MiddleWindowCase0`: exercises `mid_window_case0_vanish` at `c = 3/2, ε = 1/6`. -/
example : ∃ T_c0 : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_c0 := by
  have hc : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨T_c0, hT, _⟩ := mid_window_case0_vanish hc (by norm_num : (0 : ℝ) < 1 / 6)
  exact ⟨T_c0, hT⟩

end BallotBessel.OmniSqrt2
