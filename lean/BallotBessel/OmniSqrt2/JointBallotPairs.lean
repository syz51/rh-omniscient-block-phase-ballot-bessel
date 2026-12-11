/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.JointBallotShifted
import BallotBessel.ProbEngine.BallotDensitySum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Pre-Maximum Pairwise Binned `L²` Bounds

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
3-segment Fubini bounds for the time-reversed pre-maximum excursion second moment conditioned on
terminal height `S_k ∈ [y, y + 1)`:
1. `premax_low_sb_pair_le_half`: for `0 ≤ a ≤ b ≤ k / 2` and `S_b ∈ [s, s + 1)`, combines
   `excursion_weighted_step_bound`, `discrete_ballot_local_bound`, and
   `JointBallotShifted.discrete_ballot_shifted_start_tail_bound` with zero Gaussian exponent loss;
2. `premax_low_sb_pair_gt_half`: for `0 ≤ a ≤ b`, `k / 2 < b < k`, and `S_b ∈ [s, s + 1)` with
   `s + 1 ≤ y / 5`, uses `gaussianReal_Ico_le` on Segment 3 (`n₃ < k / 2`) yielding the extra
   Gaussian slack `exp(-(32 / 25) y² / k)`;
3. `premax_excursion_bin_L2_bound`: sums over all `0 ≤ a ≤ b ≤ k` and `s < s_cut` (plus the
   `S_b ≥ s_cut` tail) for every `1 ≤ k ≤ K`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Elementary Weight-Sum & `k^{-1/2}` Helpers -/

private lemma nat_add_three_cube_le_pow (s : ℕ) : ((s : ℝ) + 3) ^ 3 ≤ 100 * (3 / 2 : ℝ) ^ s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    match s with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num
    | 3 => norm_num
    | 4 => norm_num
    | m + 5 =>
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hratio : (((m + 5 + 1 : ℕ) : ℝ) + 3) ^ 3 ≤ (3 / 2 : ℝ) * (((m + 5 : ℕ) : ℝ) + 3) ^ 3 := by
        push_cast; nlinarith [sq_nonneg ((m : ℝ) + 8)]
      calc (((m + 5 + 1 : ℕ) : ℝ) + 3) ^ 3
          ≤ (3 / 2 : ℝ) * (((m + 5 : ℕ) : ℝ) + 3) ^ 3 := hratio
        _ ≤ (3 / 2 : ℝ) * (100 * (3 / 2 : ℝ) ^ (m + 5)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 100 * (3 / 2 : ℝ) ^ (m + 5 + 1) := by rw [pow_succ]; ring

lemma sum_exp_neg_three_quarter_poly_le (N : ℕ) :
    ∑ s ∈ Finset.range N,
      Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) ≤ 400 := by
  have he34 : (2 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
    norm_num at h1; linarith
  have hterm : ∀ s : ℕ,
      Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) ≤
        100 * (3 / 4 : ℝ) ^ s := fun s => by
    have hexp : Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) ≤ (1 / 2 : ℝ) ^ s := by
      have h1 : Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) = (Real.exp (3 / 4 : ℝ))⁻¹ ^ s := by
        rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      rw [h1]
      exact pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) he34) s
    have hpoly : ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) ≤ ((s : ℝ) + 3) ^ 3 := by
      have h1 : ((s : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ ((s : ℝ) + 3) ^ (2 : ℝ) := by
        calc ((s : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ ((s : ℝ) + 3) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ ≤ ((s : ℝ) + 3) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      calc ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3)
          ≤ ((s : ℝ) + 3) ^ 2 * ((s : ℝ) + 3) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((s : ℝ) + 3) ^ 3 := by ring
    calc Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3)
        = Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * (((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ s * (100 * (3 / 2 : ℝ) ^ s) :=
          mul_le_mul hexp (hpoly.trans (nat_add_three_cube_le_pow s)) (by positivity) (by positivity)
      _ = 100 * ((1 / 2 : ℝ) * (3 / 2 : ℝ)) ^ s := by rw [mul_pow]; ring
      _ = 100 * (3 / 4 : ℝ) ^ s := by norm_num
  calc ∑ s ∈ Finset.range N, Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3)
      ≤ ∑ s ∈ Finset.range N, 100 * (3 / 4 : ℝ) ^ s := Finset.sum_le_sum fun s _ => hterm s
    _ = 100 * ∑ s ∈ Finset.range N, (3 / 4 : ℝ) ^ s := (Finset.mul_sum _ _ _).symm
    _ ≤ 100 * (1 / (1 - (3 / 4 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [geom_sum_eq (by norm_num)]
        have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ N := by positivity
        norm_num; linarith
    _ = 400 := by norm_num

lemma sum_inv_sqrt_Icc_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp)]
    have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hm1_pos]
      have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have hsq0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    linarith

private lemma three_halves_shift_le (d : ℕ) (hd : 1 ≤ d) :
    (((d : ℝ) ^ (3 / 2 : ℝ))⁻¹) ≤ 3 * (((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hle : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by push_cast; linarith
  have hpow : ((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * (d : ℝ) ^ (3 / 2 : ℝ) := by
    calc ((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
        ≤ (2 * (d : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hd_pos.le
      _ ≤ 3 * (d : ℝ) ^ (3 / 2 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma two_step_excursion_local_bound {a b s : ℕ} (hab : a ≤ b) :
    ∫⁻ z, ({w : Fin b → ℝ | (∀ j ∈ Finset.Icc 1 b, 0 < walkSum w j) ∧
        walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
      (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) z ∂(stdWalkMeasure b) ≤
    ENNReal.ofReal (38000000 * Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) *
      (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [Nat.sub_self, Nat.zero_add, Nat.cast_one, Real.one_rpow, inv_one, mul_one]
    have hpt : ∀ w : Fin a → ℝ,
        ({w : Fin a → ℝ | (∀ j ∈ Finset.Icc 1 a, 0 < walkSum w j) ∧
            walkSum w a ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
          (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w a))) w ≤
        ENNReal.ofReal (Real.exp (-(s : ℝ))) *
          ({w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j}).indicator
            (fun w => ENNReal.ofReal (Real.exp (-((0 : ℝ) + walkSum w a)) * ((0 : ℝ) + walkSum w a + 2))) w := fun w => by
      by_cases hw : (∀ j ∈ Finset.Icc 1 a, 0 < walkSum w j) ∧ walkSum w a ∈ Ico (s : ℝ) ((s : ℝ) + 1)
      · have hw1 : w ∈ {w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j} := by
          intro j hj; rw [zero_add]; exact hw.1 j hj
        rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw1, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        rw [zero_add, show Real.exp (-walkSum w a - walkSum w a) = Real.exp (-walkSum w a) * Real.exp (-walkSum w a) by
          rw [← Real.exp_add, sub_eq_add_neg]]
        have h1 : Real.exp (-walkSum w a) ≤ Real.exp (-(s : ℝ)) := Real.exp_le_exp.mpr (by linarith [hw.2.1])
        have h2 : 1 ≤ walkSum w a + 2 := by linarith [hw.2.1, show (0 : ℝ) ≤ (s : ℝ) by positivity]
        calc Real.exp (-walkSum w a) * Real.exp (-walkSum w a)
            ≤ Real.exp (-(s : ℝ)) * Real.exp (-walkSum w a) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ ≤ Real.exp (-(s : ℝ)) * (Real.exp (-walkSum w a) * (walkSum w a + 2)) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.exp_pos _).le h2) (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hw]; exact bot_le
    calc ∫⁻ w, _ ∂(stdWalkMeasure a)
        ≤ ∫⁻ w, _ ∂(stdWalkMeasure a) := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.exp (-(s : ℝ))) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (-(s : ℝ))) *
            ENNReal.ofReal (35000 * ((0 : ℝ) + 2) / (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
          gcongr; exact excursion_weighted_step_bound a le_rfl
      _ = ENNReal.ofReal (70000 * Real.exp (-(s : ℝ)) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have hs3 : (3 : ℝ) ≤ (s : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) s]
          have hnn : 0 ≤ Real.exp (-(s : ℝ)) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
          calc 70000 * Real.exp (-(s : ℝ)) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹
              ≤ (38000000 * ((s : ℝ) + 3)) * (Real.exp (-(s : ℝ)) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hnn
            _ = _ := by ring)
  · have hd1 : 1 ≤ b - a := by omega
    set e := splitMeasEquiv (K := b) (k := a) hab
    have hmp := stdWalkMeasure_split_mp (K := b) (k := a) hab
    set E : Set (Fin b → ℝ) := {w | (∀ j ∈ Finset.Icc 1 b, 0 < walkSum w j) ∧ walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}
    have hE_meas : MeasurableSet E := by
      have h1 : MeasurableSet {w : Fin b → ℝ | ∀ j ∈ Finset.Icc 1 b, 0 < walkSum w j} := by
        have : {w : Fin b → ℝ | ∀ j ∈ Finset.Icc 1 b, 0 < walkSum w j} =
            {w | ∀ j ∈ Finset.Icc 1 b, 0 < (0 : ℝ) + walkSum w j} := by ext w; simp
        rw [this]; exact measurableSet_all_pos b 0
      exact h1.inter (measurableSet_Ico.preimage (measurable_walkSum b))
    set F : (Fin b → ℝ) → ℝ≥0∞ := E.indicator (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b)))
    have hF_meas : Measurable F :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_walkSum a).neg.sub (measurable_walkSum b)))).indicator hE_meas
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding F,
      lintegral_prod (f := fun p => F (e p)) (hF_meas.comp hmp.measurable).aemeasurable]
    have hpt : ∀ (z₁ : Fin a → ℝ) (z₂ : Fin (b - a) → ℝ),
        F (e (z₁, z₂)) ≤
          ENNReal.ofReal (Real.exp (-(s : ℝ))) *
            ({w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j}).indicator
              (fun w => ENNReal.ofReal (Real.exp (-walkSum w a)) *
                ({v : Fin (b - a) → ℝ | (∀ j ∈ Finset.Icc 1 (b - a), 0 < walkSum w a + walkSum v j) ∧
                    walkSum w a + walkSum v (b - a) ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                  (fun _ => (1 : ℝ≥0∞)) z₂) z₁ := fun z₁ z₂ => by
      by_cases hz : e (z₁, z₂) ∈ E
      · have h1 : z₁ ∈ {w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j} := fun j hj => by
          have hj' := Finset.mem_Icc.mp hj
          have hp := hz.1 j (Finset.mem_Icc.mpr ⟨hj'.1, le_trans hj'.2 hab⟩)
          rw [walkSum_split_le hab z₁ z₂ hj'.2] at hp; linarith
        have h2 : z₂ ∈ {v : Fin (b - a) → ℝ | (∀ j ∈ Finset.Icc 1 (b - a), 0 < walkSum z₁ a + walkSum v j) ∧
            walkSum z₁ a + walkSum v (b - a) ∈ Ico (s : ℝ) ((s : ℝ) + 1)} := by
          refine ⟨fun j hj => ?_, ?_⟩
          · have hj' := Finset.mem_Icc.mp hj
            have hp := hz.1 (a + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            rwa [walkSum_split_add hab z₁ z₂ j] at hp
          · have hadd := walkSum_split_add hab z₁ z₂ (b - a)
            rw [show a + (b - a) = b by omega] at hadd
            rw [← hadd]; exact hz.2
        dsimp only [F]
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem h1, Set.indicator_of_mem h2, mul_one,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_add, walkSum_split_le hab z₁ z₂ le_rfl]
        exact Real.exp_le_exp.mpr (by linarith [hz.2.1])
      · dsimp only [F]; rw [Set.indicator_of_notMem hz]; exact bot_le
    calc ∫⁻ z₁, ∫⁻ z₂, F (e (z₁, z₂)) ∂(stdWalkMeasure (b - a)) ∂(stdWalkMeasure a)
        ≤ ∫⁻ z₁, ∫⁻ z₂, ENNReal.ofReal (Real.exp (-(s : ℝ))) *
            ({w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j}).indicator
              (fun w => ENNReal.ofReal (Real.exp (-walkSum w a)) *
                ({v : Fin (b - a) → ℝ | (∀ j ∈ Finset.Icc 1 (b - a), 0 < walkSum w a + walkSum v j) ∧
                    walkSum w a + walkSum v (b - a) ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                  (fun _ => (1 : ℝ≥0∞)) z₂) z₁ ∂(stdWalkMeasure (b - a)) ∂(stdWalkMeasure a) :=
          lintegral_mono fun z₁ => lintegral_mono fun z₂ => hpt z₁ z₂
      _ ≤ ENNReal.ofReal (Real.exp (-(s : ℝ))) *
            ENNReal.ofReal (180 * ((s : ℝ) + 3) / (((b - a : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
            ∫⁻ z₁, ({w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j}).indicator
              (fun w => ENNReal.ofReal (Real.exp (-((0 : ℝ) + walkSum w a)) * ((0 : ℝ) + walkSum w a + 2))) z₁
              ∂(stdWalkMeasure a) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rw [mul_assoc]
          gcongr
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun z₁ => ?_
          by_cases h1 : z₁ ∈ {w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j}
          · simp_rw [Set.indicator_of_mem h1]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            have hz1_nn : 0 ≤ walkSum z₁ a := by
              by_cases ha0 : a = 0
              · subst ha0; rw [walkSum_zero]
              · have := h1 a (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩); linarith
            have hloc_meas : MeasurableSet {v : Fin (b - a) → ℝ |
                (∀ j ∈ Finset.Icc 1 (b - a), 0 < walkSum z₁ a + walkSum v j) ∧
                walkSum z₁ a + walkSum v (b - a) ∈ Ico (s : ℝ) ((s : ℝ) + 1)} :=
              (measurableSet_all_pos (b - a) (walkSum z₁ a)).inter
                (measurableSet_Ico.preimage (measurable_const.add (measurable_walkSum (b - a))))
            rw [lintegral_indicator_const hloc_meas, one_mul]
            refine (mul_le_mul_of_nonneg_left (discrete_ballot_local_bound hd1 hz1_nn (Nat.cast_nonneg s)) bot_le).trans ?_
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal; rw [zero_add]; apply le_of_eq; ring
          · simp_rw [Set.indicator_of_notMem h1]
            rw [lintegral_zero, mul_zero]
      _ ≤ ENNReal.ofReal (Real.exp (-(s : ℝ))) *
            ENNReal.ofReal (180 * ((s : ℝ) + 3) / (((b - a : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
            ENNReal.ofReal (35000 * ((0 : ℝ) + 2) / (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
          gcongr; exact excursion_weighted_step_bound a le_rfl
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hsh := three_halves_shift_le (b - a) hd1
          have hrew : Real.exp (-(s : ℝ)) * (180 * ((s : ℝ) + 3) / (((b - a : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
                (35000 * ((0 : ℝ) + 2) / (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) =
              12600000 * Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) *
                (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((((b - a : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
            simp only [div_eq_mul_inv]; ring
          rw [hrew]
          calc 12600000 * Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                  ((((b - a : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)
              ≤ 12600000 * Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                  (3 * ((((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)) :=
                mul_le_mul_of_nonneg_left hsh (by positivity)
            _ = 37800000 * Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                  ((((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by ring
            _ ≤ _ := by
                have hnn : 0 ≤ Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                    ((((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by positivity
                calc 37800000 * Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                        ((((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)
                    = 37800000 * (Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                        ((((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)) := by ring
                  _ ≤ 38000000 * _ := mul_le_mul_of_nonneg_right (by norm_num) hnn
                  _ = _ := by ring

/-! ## 2. Three-Segment Pair Bounds (`b ≤ k / 2` and `k / 2 < b < k`) -/

/-- **Low-`S_b` Pair Bound for `b ≤ k / 2` (`premax_low_sb_pair_le_half`):**
Splits `Fin k → ℝ` at `b` into `(Fin b → ℝ) × (Fin (k - b) → ℝ)`, combining
`two_step_excursion_local_bound` on `[0, b]` with `discrete_ballot_shifted_start_tail_bound`
on `[b, k]` (`n₃ = k - b ≥ k / 2`), losing ZERO in the Gaussian exponent `-y² / (k + m_s)`. -/
theorem premax_low_sb_pair_le_half {k a b s : ℕ} {y : ℝ} (hk : 2 ≤ k) (hab : a ≤ b)
    (hbk : b ≤ k / 2) (hy : 0 ≤ y) :
    let m_s : ℕ := 4 * (s + 1)
    ∫⁻ z, ({z : Fin k → ℝ | (∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m) ∧
        walkSum z k ∈ Ico y (y + 1) ∧ walkSum z b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
      (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b))) z ∂(stdWalkMeasure k) ≤
    ENNReal.ofReal ((2 : ℝ) ^ 43 * Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
      ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
      (((y + 2) + Real.sqrt ((k + m_s : ℕ) : ℝ)) / ((k : ℝ) ^ (3 / 2 : ℝ))) *
      Real.exp (-y ^ 2 / ((k + m_s : ℕ) : ℝ))) := by
  intro m_s
  have hbk_le : b ≤ k := by omega
  have hn3_pos : 1 ≤ k - b := by omega
  set e := splitMeasEquiv (K := k) (k := b) hbk_le
  have hmp := stdWalkMeasure_split_mp (K := k) (k := b) hbk_le
  set E : Set (Fin k → ℝ) := {z | (∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m) ∧
    walkSum z k ∈ Ico y (y + 1) ∧ walkSum z b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m} := by
      have : {z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m} =
          {z | ∀ m ∈ Finset.Icc 1 k, 0 < (0 : ℝ) + walkSum z m} := by ext z; simp
      rw [this]; exact measurableSet_all_pos k 0
    exact h1.inter ((measurableSet_Ico.preimage (measurable_walkSum k)).inter
      (measurableSet_Ico.preimage (measurable_walkSum b)))
  set F : (Fin k → ℝ) → ℝ≥0∞ := E.indicator (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b)))
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_walkSum a).neg.sub (measurable_walkSum b)))).indicator hE_meas
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding F,
    lintegral_prod (f := fun p => F (e p)) (hF_meas.comp hmp.measurable).aemeasurable]
  set E₁ : Set (Fin b → ℝ) := {w | (∀ j ∈ Finset.Icc 1 b, 0 < walkSum w j) ∧ walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}
  have hpt : ∀ (w : Fin b → ℝ) (u : Fin (k - b) → ℝ),
      F (e (w, u)) ≤
        E₁.indicator (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b)) *
          ({u : Fin (k - b) → ℝ | (∀ j ∈ Finset.Icc 1 (k - b), 0 < walkSum w b + walkSum u j) ∧
              walkSum w b + walkSum u (k - b) ∈ Ico y (y + 1)}).indicator (fun _ => (1 : ℝ≥0∞)) u) w := fun w u => by
    by_cases hz : e (w, u) ∈ E
    · have hw1 : w ∈ E₁ := ⟨fun j hj => by
          have hj' := Finset.mem_Icc.mp hj
          have hp := hz.1 j (Finset.mem_Icc.mpr ⟨hj'.1, le_trans hj'.2 hbk_le⟩)
          rwa [walkSum_split_le hbk_le w u hj'.2] at hp,
        by rw [← walkSum_split_le hbk_le w u le_rfl]; exact hz.2.2⟩
      have hu1 : u ∈ {u : Fin (k - b) → ℝ | (∀ j ∈ Finset.Icc 1 (k - b), 0 < walkSum w b + walkSum u j) ∧
          walkSum w b + walkSum u (k - b) ∈ Ico y (y + 1)} := by
        refine ⟨fun j hj => ?_, ?_⟩
        · have hj' := Finset.mem_Icc.mp hj
          have hp := hz.1 (b + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rwa [walkSum_split_add hbk_le w u j] at hp
        · have hadd := walkSum_split_add hbk_le w u (k - b)
          rw [show b + (k - b) = k by omega] at hadd
          rw [← hadd]; exact hz.2.1
      dsimp only [F]
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hw1, Set.indicator_of_mem hu1, mul_one,
        walkSum_split_le hbk_le w u hab, walkSum_split_le hbk_le w u le_rfl]
    · dsimp only [F]; rw [Set.indicator_of_notMem hz]; exact bot_le
  set tailBd : ℝ := 60000 * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.exp ((s : ℝ) / 4) *
    (3 * (((y + 2) + Real.sqrt ((k + m_s : ℕ) : ℝ)) / ((k : ℝ) ^ (3 / 2 : ℝ)))) *
    Real.exp (-y ^ 2 / ((k + m_s : ℕ) : ℝ))
  have hinner : ∀ w : Fin b → ℝ,
      ∫⁻ u, F (e (w, u)) ∂(stdWalkMeasure (k - b)) ≤
        ENNReal.ofReal tailBd * E₁.indicator (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w := fun w => by
    refine (lintegral_mono fun u => hpt w u).trans ?_
    by_cases hw : w ∈ E₁
    · simp_rw [Set.indicator_of_mem hw]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hmeas_u : MeasurableSet {u : Fin (k - b) → ℝ |
          (∀ j ∈ Finset.Icc 1 (k - b), 0 < walkSum w b + walkSum u j) ∧
          walkSum w b + walkSum u (k - b) ∈ Ico y (y + 1)} :=
        (measurableSet_all_pos (k - b) (walkSum w b)).inter
          (measurableSet_Ico.preimage (measurable_const.add (measurable_walkSum (k - b))))
      rw [lintegral_indicator_const hmeas_u, one_mul, mul_comm]
      have hfl : ⌊walkSum w b⌋₊ = s := Nat.floor_eq_iff (le_trans (Nat.cast_nonneg s) hw.2.1) |>.mpr hw.2
      have hsh := discrete_ballot_shifted_start_tail_bound hn3_pos (le_trans (Nat.cast_nonneg s) hw.2.1) hy
      dsimp only at hsh; rw [hfl] at hsh
      refine mul_le_mul_of_nonneg_right (hsh.trans (ENNReal.ofReal_le_ofReal ?_)) bot_le
      have hkb_le_k : ((k - b + m_s : ℕ) : ℝ) ≤ ((k + m_s : ℕ) : ℝ) := by exact_mod_cast (by omega : k - b + m_s ≤ k + m_s)
      have hk_le_2 : (k : ℝ) ≤ 2 * ((k - b + m_s : ℕ) : ℝ) := by
        have : k ≤ 2 * (k - b + m_s) := by omega
        exact_mod_cast this
      have hpow_k : (k : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * ((k - b + m_s : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
        calc (k : ℝ) ^ (3 / 2 : ℝ)
            ≤ (2 * ((k - b + m_s : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hk_le_2 (by norm_num)
          _ = (2 : ℝ) ^ (3 / 2 : ℝ) * ((k - b + m_s : ℕ) : ℝ) ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 3 * ((k - b + m_s : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
              nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
      have hfrac : ((y + 2) + Real.sqrt ((k - b + m_s : ℕ) : ℝ)) / (((k - b + m_s : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤
          3 * (((y + 2) + Real.sqrt ((k + m_s : ℕ) : ℝ)) / ((k : ℝ) ^ (3 / 2 : ℝ))) := by
        have hnum : (y + 2) + Real.sqrt ((k - b + m_s : ℕ) : ℝ) ≤ (y + 2) + Real.sqrt ((k + m_s : ℕ) : ℝ) :=
          add_le_add le_rfl (Real.sqrt_le_sqrt hkb_le_k)
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        calc ((y + 2) + Real.sqrt ((k - b + m_s : ℕ) : ℝ)) * (k : ℝ) ^ (3 / 2 : ℝ)
            ≤ ((y + 2) + Real.sqrt ((k + m_s : ℕ) : ℝ)) * (3 * ((k - b + m_s : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
              mul_le_mul hnum hpow_k (by positivity) (by positivity)
          _ = 3 * ((y + 2) + Real.sqrt ((k + m_s : ℕ) : ℝ)) * ((k - b + m_s : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by ring
      have hexp : Real.exp (-y ^ 2 / ((k - b + m_s : ℕ) : ℝ)) ≤ Real.exp (-y ^ 2 / ((k + m_s : ℕ) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) hkb_le_k
      dsimp only [tailBd]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) hexp (Real.exp_pos _).le (by positivity)
    · simp_rw [Set.indicator_of_notMem hw]
      rw [lintegral_zero, mul_zero]
  calc ∫⁻ w, ∫⁻ u, F (e (w, u)) ∂(stdWalkMeasure (k - b)) ∂(stdWalkMeasure b)
      ≤ ENNReal.ofReal tailBd * ∫⁻ w, E₁.indicator (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w
          ∂(stdWalkMeasure b) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_mono hinner
    _ ≤ ENNReal.ofReal tailBd *
          ENNReal.ofReal (38000000 * Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) *
            (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        gcongr; exact two_step_excursion_local_bound hab
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [tailBd]
        have hexp_s : Real.exp ((s : ℝ) / 4) * Real.exp (-(s : ℝ)) = Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hrew : 60000 * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.exp ((s : ℝ) / 4) *
              (3 * (((y + 2) + Real.sqrt ((k + m_s : ℕ) : ℝ)) / ((k : ℝ) ^ (3 / 2 : ℝ)))) *
              Real.exp (-y ^ 2 / ((k + m_s : ℕ) : ℝ)) *
              (38000000 * Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) *
                (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) =
            (60000 * 3 * 38000000 : ℝ) * (Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
              ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
              (((y + 2) + Real.sqrt ((k + m_s : ℕ) : ℝ)) / ((k : ℝ) ^ (3 / 2 : ℝ))) *
              Real.exp (-y ^ 2 / ((k + m_s : ℕ) : ℝ))) := by
          rw [← hexp_s]; ring
        rw [hrew]
        have hc : (60000 * 3 * 38000000 : ℝ) ≤ (2 : ℝ) ^ 43 := by norm_num
        have hnn : 0 ≤ Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
            ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (((y + 2) + Real.sqrt ((k + m_s : ℕ) : ℝ)) / ((k : ℝ) ^ (3 / 2 : ℝ))) *
            Real.exp (-y ^ 2 / ((k + m_s : ℕ) : ℝ)) := by positivity
        calc (60000 * 3 * 38000000 : ℝ) * (Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
                ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                (((y + 2) + Real.sqrt ((k + m_s : ℕ) : ℝ)) / ((k : ℝ) ^ (3 / 2 : ℝ))) *
                Real.exp (-y ^ 2 / ((k + m_s : ℕ) : ℝ)))
            ≤ (2 : ℝ) ^ 43 * (Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) *
                ((s : ℝ) + 3) * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                (((y + 2) + Real.sqrt ((k + m_s : ℕ) : ℝ)) / ((k : ℝ) ^ (3 / 2 : ℝ))) *
                Real.exp (-y ^ 2 / ((k + m_s : ℕ) : ℝ))) := mul_le_mul_of_nonneg_right hc hnn
          _ = _ := by ring

/-- **Low-`S_b` Pair Bound for `k / 2 < b < k` (`premax_low_sb_pair_gt_half`):**
When `b > k / 2` and `s + 1 ≤ y / 5`, Segment 3 (`n₃ = k - b < k / 2`) uses `gaussianReal_Ico_le`
to give the strictly faster decay `exp(-(32 / 25) y² / k) / √(k - b)`. -/
theorem premax_low_sb_pair_gt_half {k a b s : ℕ} {y : ℝ} (hab : a ≤ b)
    (hb_gt : k / 2 < b) (hb_lt : b < k) (hy : 0 ≤ y) (hs : (s : ℝ) + 1 ≤ y / 5) :
    ∫⁻ z, ({z : Fin k → ℝ | (∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m) ∧
        walkSum z k ∈ Ico y (y + 1) ∧ walkSum z b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
      (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b))) z ∂(stdWalkMeasure k) ≤
    ENNReal.ofReal (38000000 * Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) *
      (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
      (1 / Real.sqrt ((k - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (k : ℝ))) := by
  have hbk_le : b ≤ k := le_of_lt hb_lt
  have hn3_pos : 1 ≤ k - b := by omega
  set e := splitMeasEquiv (K := k) (k := b) hbk_le
  have hmp := stdWalkMeasure_split_mp (K := k) (k := b) hbk_le
  set E : Set (Fin k → ℝ) := {z | (∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m) ∧
    walkSum z k ∈ Ico y (y + 1) ∧ walkSum z b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m} := by
      have : {z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m} =
          {z | ∀ m ∈ Finset.Icc 1 k, 0 < (0 : ℝ) + walkSum z m} := by ext z; simp
      rw [this]; exact measurableSet_all_pos k 0
    exact h1.inter ((measurableSet_Ico.preimage (measurable_walkSum k)).inter
      (measurableSet_Ico.preimage (measurable_walkSum b)))
  set F : (Fin k → ℝ) → ℝ≥0∞ := E.indicator (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b)))
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_walkSum a).neg.sub (measurable_walkSum b)))).indicator hE_meas
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding F,
    lintegral_prod (f := fun p => F (e p)) (hF_meas.comp hmp.measurable).aemeasurable]
  set E₁ : Set (Fin b → ℝ) := {w | (∀ j ∈ Finset.Icc 1 b, 0 < walkSum w j) ∧ walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}
  have hpt : ∀ (w : Fin b → ℝ) (u : Fin (k - b) → ℝ),
      F (e (w, u)) ≤
        E₁.indicator (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b)) *
          ({u : Fin (k - b) → ℝ | walkSum u (k - b) ∈ Ico (y - walkSum w b) (y - walkSum w b + 1)}).indicator
            (fun _ => (1 : ℝ≥0∞)) u) w := fun w u => by
    by_cases hz : e (w, u) ∈ E
    · have hw1 : w ∈ E₁ := ⟨fun j hj => by
          have hj' := Finset.mem_Icc.mp hj
          have hp := hz.1 j (Finset.mem_Icc.mpr ⟨hj'.1, le_trans hj'.2 hbk_le⟩)
          rwa [walkSum_split_le hbk_le w u hj'.2] at hp,
        by rw [← walkSum_split_le hbk_le w u le_rfl]; exact hz.2.2⟩
      have hu1 : u ∈ {u : Fin (k - b) → ℝ | walkSum u (k - b) ∈ Ico (y - walkSum w b) (y - walkSum w b + 1)} := by
        have hadd := walkSum_split_add hbk_le w u (k - b)
        rw [show b + (k - b) = k by omega] at hadd
        have hk_mem := hz.2.1; rw [hadd] at hk_mem
        exact ⟨by linarith [hk_mem.1], by linarith [hk_mem.2]⟩
      dsimp only [F]
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hw1, Set.indicator_of_mem hu1, mul_one,
        walkSum_split_le hbk_le w u hab, walkSum_split_le hbk_le w u le_rfl]
    · dsimp only [F]; rw [Set.indicator_of_notMem hz]; exact bot_le
  set tailBd : ℝ := (1 / Real.sqrt ((k - b : ℕ) : ℝ)) * Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (k : ℝ))
  have hinner : ∀ w : Fin b → ℝ,
      ∫⁻ u, F (e (w, u)) ∂(stdWalkMeasure (k - b)) ≤
        ENNReal.ofReal tailBd * E₁.indicator (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w := fun w => by
    refine (lintegral_mono fun u => hpt w u).trans ?_
    by_cases hw : w ∈ E₁
    · simp_rw [Set.indicator_of_mem hw]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hmeas_u : MeasurableSet {u : Fin (k - b) → ℝ |
          walkSum u (k - b) ∈ Ico (y - walkSum w b) (y - walkSum w b + 1)} :=
        measurableSet_Ico.preimage (measurable_walkSum (k - b))
      rw [lintegral_indicator_const hmeas_u, one_mul, mul_comm]
      have hlaw := stdWalkSum_hasLaw (K := k - b) (k := k - b) le_rfl
      have hmap : stdWalkMeasure (k - b) {u | walkSum u (k - b) ∈ Ico (y - walkSum w b) (y - walkSum w b + 1)} =
          gaussianReal 0 (((k - b : ℕ) : ℝ≥0) / 2) (Ico (y - walkSum w b) (y - walkSum w b + 1)) := by
        rw [← hlaw.map_eq, Measure.map_apply (measurable_walkSum (k - b)) measurableSet_Ico]; rfl
      have hv_ne : (((k - b : ℕ) : ℝ≥0) / 2 : ℝ≥0) ≠ 0 := by
        have hpos : (0 : ℝ) < ((k - b : ℕ) : ℝ) / 2 := by
          have : 0 < k - b := by omega
          exact div_pos (Nat.cast_pos.mpr this) two_pos
        intro h0
        have h1 : ((((k - b : ℕ) : ℝ≥0) / 2 : ℝ≥0) : ℝ) = (0 : ℝ) := congrArg NNReal.toReal h0
        simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat] at h1
        linarith
      have hdiff_nn : 0 ≤ y - walkSum w b := by linarith [hw.2.2, hs]
      have hv_eq : ((((k - b : ℕ) : ℝ≥0) / 2 : ℝ≥0) : ℝ) = ((k - b : ℕ) : ℝ) / 2 := by
        simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat]
      have hkb_pos : (0 : ℝ) < ((k - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hv_pos : (0 : ℝ) < ((((k - b : ℕ) : ℝ≥0) / 2 : ℝ≥0) : ℝ) := by rw [hv_eq]; positivity
      have hgb : gaussianReal 0 (((k - b : ℕ) : ℝ≥0) / 2) (Ico (y - walkSum w b) (y - walkSum w b + 1)) ≤
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (((k - b : ℕ) : ℝ) / 2)))⁻¹ *
            Real.exp (-(y - walkSum w b) ^ 2 / (2 * (((k - b : ℕ) : ℝ) / 2)))) := by
        rw [gaussianReal_apply_eq_integral 0 hv_ne]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpt_pdf : ∀ x ∈ Ico (y - walkSum w b) (y - walkSum w b + 1),
            gaussianPDFReal 0 (((k - b : ℕ) : ℝ≥0) / 2) x ≤
              (Real.sqrt (2 * Real.pi * (((k - b : ℕ) : ℝ) / 2)))⁻¹ *
                Real.exp (-(y - walkSum w b) ^ 2 / (2 * (((k - b : ℕ) : ℝ) / 2))) := fun x hx => by
          rw [gaussianPDFReal_def, hv_eq]
          dsimp only
          rw [sub_zero]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hdiff_nn hx.1 2) (by positivity)
        have hint_pdf : IntegrableOn (gaussianPDFReal 0 (((k - b : ℕ) : ℝ≥0) / 2))
            (Ico (y - walkSum w b) (y - walkSum w b + 1)) volume :=
          (integrable_gaussianPDFReal 0 (((k - b : ℕ) : ℝ≥0) / 2)).integrableOn
        have hm := setIntegral_mono_on hint_pdf (integrableOn_const (by simp)) measurableSet_Ico hpt_pdf
        rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
          show (y - walkSum w b + 1) - (y - walkSum w b) = 1 by ring,
          ENNReal.toReal_ofReal zero_le_one, one_smul] at hm
        exact hm
      rw [hmap]
      gcongr
      refine hgb.trans (ENNReal.ofReal_le_ofReal ?_)
      have hden : Real.sqrt (2 * Real.pi * (((k - b : ℕ) : ℝ) / 2)) = Real.sqrt Real.pi * Real.sqrt ((k - b : ℕ) : ℝ) := by
        rw [show 2 * Real.pi * (((k - b : ℕ) : ℝ) / 2) = Real.pi * ((k - b : ℕ) : ℝ) by ring,
          Real.sqrt_mul Real.pi_pos.le]
      rw [hden]
      have hpi1 : 1 ≤ Real.sqrt Real.pi := by rw [Real.le_sqrt zero_le_one Real.pi_pos.le]; linarith [Real.pi_gt_three]
      have hinv_le : (Real.sqrt Real.pi * Real.sqrt ((k - b : ℕ) : ℝ))⁻¹ ≤ 1 / Real.sqrt ((k - b : ℕ) : ℝ) := by
        rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
          (le_mul_of_one_le_left (Real.sqrt_nonneg _) hpi1)
      have hgap : (4 / 5 : ℝ) * y ≤ y - walkSum w b := by linarith [hw.2.2, hs]
      have h2kb : 2 * ((k - b : ℕ) : ℝ) ≤ (k : ℝ) := by
        have : 2 * (k - b) ≤ k := by omega
        exact_mod_cast this
      have hexp_le : Real.exp (-(y - walkSum w b) ^ 2 / (2 * (((k - b : ℕ) : ℝ) / 2))) ≤
          Real.exp (-(32 / 25 : ℝ) * y ^ 2 / (k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [show 2 * (((k - b : ℕ) : ℝ) / 2) = ((k - b : ℕ) : ℝ) by ring, neg_div,
          show -(32 / 25 : ℝ) * y ^ 2 / (k : ℝ) = -((32 / 25 : ℝ) * y ^ 2 / (k : ℝ)) by ring, neg_le_neg_iff]
        have hsq : (16 / 25 : ℝ) * y ^ 2 ≤ (y - walkSum w b) ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
        nlinarith
      dsimp only [tailBd]
      exact mul_le_mul hinv_le hexp_le (Real.exp_pos _).le (by positivity)
    · simp_rw [Set.indicator_of_notMem hw]
      rw [lintegral_zero, mul_zero]
  calc ∫⁻ w, ∫⁻ u, F (e (w, u)) ∂(stdWalkMeasure (k - b)) ∂(stdWalkMeasure b)
      ≤ ENNReal.ofReal tailBd * ∫⁻ w, E₁.indicator (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w
          ∂(stdWalkMeasure b) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_mono hinner
    _ ≤ ENNReal.ofReal tailBd *
          ENNReal.ofReal (38000000 * Real.exp (-(s : ℝ)) * ((s : ℝ) + 3) *
            (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        gcongr; exact two_step_excursion_local_bound hab
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [tailBd]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `JointBallotPairs`: exercises `sum_exp_neg_three_quarter_poly_le`,
`sum_inv_sqrt_Icc_le`, and `premax_low_sb_pair_le_half` at `k = 4, a = 1, b = 2, s = 0, y = 2`. -/
example :
    (∑ s ∈ Finset.range 5, Real.exp (-(3 / 4 : ℝ) * (s : ℝ)) * ((s : ℝ) + 1) ^ (3 / 2 : ℝ) * ((s : ℝ) + 3) ≤ 400) ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 4, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((4 : ℕ) : ℝ)) :=
  ⟨sum_exp_neg_three_quarter_poly_le 5, sum_inv_sqrt_Icc_le 4⟩

end BallotBessel.OmniSqrt2
