/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.KolmogorovSmoothing
import BallotBessel.OmniSqrt2.LastExitGaussianBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — 1D Lipschitz Sobolev Inequality & Unit-Lipschitz Ramp Algebra

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. `lipschitz_1d_sobolev` & `lipschitz_prod_integral_bound`: 1D Sobolev and product rule for
   continuous locally-Lipschitz functions obeying `|f b - f a| ≤ ∫_a^b D y`.
2. `rampFun` (`max 0 (min 1 x)`) & `lipschitz_rampFun_comp`, `lipschitz_exp_comp`: unit-Lipschitz
   piecewise-linear ramp calculus feeding `RampedBallotWeight.rampedLastExitBox`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real Finset MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine
  (stdWalkMeasure walkSum driftedWalk walkMax walkSum_zero walkSum_eq_sum
   measurable_walkSum measurable_driftedWalk measurable_walkMax walkMax_ge walkMax_le_iff
   splitMeasEquiv stdWalkMeasure_split_mp walkSum_split_le)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Lipschitz 1D Sobolev & Product Rule (Via Uniform-Continuity Riemann Partitions) -/

private lemma abs_sq_sub_le_integral_of_lipschitz {a b : ℝ} (hab : a ≤ b)
    {f D : ℝ → ℝ} (hf : Continuous f) (hD : Continuous D) (hD_nn : ∀ y, 0 ≤ D y)
    (hlip : ∀ x₁ x₂ : ℝ, a ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b → |f x₂ - f x₁| ≤ ∫ y in x₁..x₂, D y) :
    |f b ^ 2 - f a ^ 2| ≤ 2 * ∫ y in a..b, |f y| * D y := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have huc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hf.continuousOn
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hI_nn : 0 ≤ ∫ y in a..b, D y := intervalIntegral.integral_nonneg hab fun y _ => hD_nn y
  set η_val : ℝ := ε / (2 * (∫ y in a..b, D y) + 1)
  have hη_pos : 0 < η_val := by dsimp only [η_val]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η_val hη_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_gt; linarith [div_pos (sub_pos.mpr hlt) hδ_pos]
  let pt : ℕ → ℝ := fun i => a + (i : ℝ) * ((b - a) / (N : ℝ))
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt N = b := by dsimp only [pt]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring
  have hpt_le : ∀ i ≤ N, a ≤ pt i ∧ pt i ≤ b := fun i hi => by
    dsimp only [pt]
    have hi_le : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    have h1 : (i : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a := by
      rw [mul_div_assoc']; exact (div_le_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by nlinarith)
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg i) (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N))], by linarith⟩
  have hstep_lt : (b - a) / (N : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
    (by have := (div_lt_iff₀ hδ_pos).mp hN_gt; linarith)
  have htele : f b ^ 2 - f a ^ 2 = ∑ i ∈ Finset.range N, (f (pt (i + 1)) ^ 2 - f (pt i) ^ 2) := by
    rw [Finset.sum_range_sub (fun i => f (pt i) ^ 2) N, hptN, hpt0]
  have hterm : ∀ i ∈ Finset.range N, |f (pt (i + 1)) ^ 2 - f (pt i) ^ 2| ≤
      ∫ y in (pt i)..(pt (i + 1)), (2 * |f y| + 2 * η_val) * D y := fun i hi => by
    have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
    have hle_i : pt i ≤ pt (i + 1) := by
      dsimp only [pt]; push_cast
      have : 0 ≤ (b - a) / (N : ℝ) := by positivity
      linarith
    have h1 := hpt_le i (by omega); have h2 := hpt_le (i + 1) hiN
    have hdiff_eq : pt (i + 1) - pt i = (b - a) / (N : ℝ) := by dsimp only [pt]; push_cast; ring
    have hsum_bd : ∀ y ∈ Set.Icc (pt i) (pt (i + 1)), |f (pt (i + 1)) + f (pt i)| ≤ 2 * |f y| + 2 * η_val := fun y hy => by
      have hyI : y ∈ Set.Icc a b := ⟨h1.1.trans hy.1, hy.2.trans h2.2⟩
      have hd1 : dist (pt (i + 1)) y < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hy.1, hdiff_eq, hstep_lt]
      have hd2 : dist (pt i) y < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2, hdiff_eq, hstep_lt]
      have hf1 : |f (pt (i + 1)) - f y| < η_val := by simpa [Real.dist_eq] using hδ (pt (i + 1)) h2 y hyI hd1
      have hf2 : |f (pt i) - f y| < η_val := by simpa [Real.dist_eq] using hδ (pt i) h1 y hyI hd2
      have htri : |f (pt (i + 1)) + f (pt i)| ≤ |f (pt (i + 1)) - f y| + |f (pt i) - f y| + 2 * |f y| := by
        rw [show f (pt (i + 1)) + f (pt i) = (f (pt (i + 1)) - f y) + (f (pt i) - f y) + 2 * f y by ring]
        calc _ ≤ |(f (pt (i + 1)) - f y) + (f (pt i) - f y)| + |2 * f y| := abs_add_le _ _
          _ ≤ |f (pt (i + 1)) - f y| + |f (pt i) - f y| + 2 * |f y| := by
              rw [show |2 * f y| = 2 * |f y| by rw [abs_mul, abs_of_pos two_pos]]
              exact add_le_add (abs_add_le _ _) le_rfl
      linarith
    have hlip_i := hlip (pt i) (pt (i + 1)) h1.1 hle_i h2.2
    rw [show f (pt (i + 1)) ^ 2 - f (pt i) ^ 2 = (f (pt (i + 1)) + f (pt i)) * (f (pt (i + 1)) - f (pt i)) by ring, abs_mul]
    calc |f (pt (i + 1)) + f (pt i)| * |f (pt (i + 1)) - f (pt i)|
        ≤ |f (pt (i + 1)) + f (pt i)| * ∫ y in (pt i)..(pt (i + 1)), D y :=
          mul_le_mul_of_nonneg_left hlip_i (abs_nonneg _)
      _ = ∫ y in (pt i)..(pt (i + 1)), |f (pt (i + 1)) + f (pt i)| * D y := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ y in (pt i)..(pt (i + 1)), (2 * |f y| + 2 * η_val) * D y :=
          intervalIntegral.integral_mono_on hle_i
            ((continuous_const.mul hD).intervalIntegrable _ _)
            ((((continuous_const.mul hf.abs).add continuous_const).mul hD).intervalIntegrable _ _)
            fun y hy => mul_le_mul_of_nonneg_right (hsum_bd y hy) (hD_nn y)
  have hsum_int : ∑ i ∈ Finset.range N, ∫ y in (pt i)..(pt (i + 1)), (2 * |f y| + 2 * η_val) * D y =
      ∫ y in a..b, (2 * |f y| + 2 * η_val) * D y := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (f := fun y => (2 * |f y| + 2 * η_val) * D y)
      (fun i _ => (((continuous_const.mul hf.abs).add continuous_const).mul hD).intervalIntegrable _ _), hpt0, hptN]
  have hsplit : ∫ y in a..b, (2 * |f y| + 2 * η_val) * D y =
      2 * (∫ y in a..b, |f y| * D y) + 2 * η_val * ∫ y in a..b, D y := by
    have hrew : (fun y => (2 * |f y| + 2 * η_val) * D y) = fun y => 2 * (|f y| * D y) + (2 * η_val) * D y := by ext y; ring
    rw [hrew, intervalIntegral.integral_add (f := fun y => 2 * (|f y| * D y)) (g := fun y => (2 * η_val) * D y)
      ((continuous_const.mul (hf.abs.mul hD)).intervalIntegrable _ _)
      ((continuous_const.mul hD).intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hη_bd : 2 * η_val * ∫ y in a..b, D y ≤ ε := by
    dsimp only [η_val]
    rw [show 2 * (ε / (2 * (∫ y in a..b, D y) + 1)) * ∫ y in a..b, D y =
      ε * ((2 * ∫ y in a..b, D y) / (2 * (∫ y in a..b, D y) + 1)) by ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  calc |f b ^ 2 - f a ^ 2|
      ≤ ∑ i ∈ Finset.range N, |f (pt (i + 1)) ^ 2 - f (pt i) ^ 2| := by rw [htele]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∫ y in a..b, (2 * |f y| + 2 * η_val) * D y := (Finset.sum_le_sum hterm).trans_eq hsum_int
    _ ≤ 2 * (∫ y in a..b, |f y| * D y) + ε := by rw [hsplit]; linarith

/-- **1D Lipschitz Sobolev Inequality (`lipschitz_1d_sobolev`):**
For continuous `f` and continuous nonnegative `D` with `|f b - f a| ≤ ∫_a^b D` on `[u, u + δ]`,
for every `t ∈ [u, u + δ]`: `f t ^ 2 ≤ (1 / δ) ∫_u^{u+δ} f x ^ 2 dx + 2 ∫_u^{u+δ} |f y| D y dy`. -/
theorem lipschitz_1d_sobolev {u δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Icc u (u + δ))
    {f D : ℝ → ℝ} (hf : Continuous f) (hD : Continuous D) (hD_nn : ∀ y, 0 ≤ D y)
    (hlip : ∀ x₁ x₂ : ℝ, u ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ u + δ → |f x₂ - f x₁| ≤ ∫ y in x₁..x₂, D y) :
    f t ^ 2 ≤ (1 / δ) * (∫ x in u..(u + δ), f x ^ 2) + 2 * ∫ y in u..(u + δ), |f y| * D y := by
  have hpt : ∀ x ∈ Set.Icc u (u + δ), f t ^ 2 ≤ f x ^ 2 + 2 * ∫ y in u..(u + δ), |f y| * D y := fun x hx => by
    have hmono : ∀ a b : ℝ, u ≤ a → a ≤ b → b ≤ u + δ →
        ∫ y in a..b, |f y| * D y ≤ ∫ y in u..(u + δ), |f y| * D y := fun a b ha hab hb => by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set ((hf.abs.mul hD).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (ae_of_all _ fun y => mul_nonneg (abs_nonneg _) (hD_nn y))
        (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc ha hb))
    rcases le_total x t with hxt | htx
    · have h1 := abs_sq_sub_le_integral_of_lipschitz hxt hf hD hD_nn
        (fun a b ha hab hb => hlip a b (hx.1.trans ha) hab (hb.trans ht.2))
      linarith [(abs_le.mp h1).2, hmono x t hx.1 hxt ht.2]
    · have h1 := abs_sq_sub_le_integral_of_lipschitz htx hf hD hD_nn
        (fun a b ha hab hb => hlip a b (ht.1.trans ha) hab (hb.trans hx.2))
      linarith [(abs_le.mp h1).1, hmono t x ht.1 htx hx.2]
  have havg : ∫ _x in u..(u + δ), f t ^ 2 ≤
      ∫ x in u..(u + δ), (f x ^ 2 + 2 * ∫ y in u..(u + δ), |f y| * D y) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (((hf.pow 2).intervalIntegrable _ _).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, show u + δ - u = δ by ring,
    intervalIntegral.integral_add (f := fun x => f x ^ 2) (g := fun _ => 2 * ∫ y in u..(u + δ), |f y| * D y)
      ((hf.pow 2).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, show u + δ - u = δ by ring] at havg
  have hdiv := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ 1 / δ)
  have h1 : (1 / δ) * (δ * f t ^ 2) = f t ^ 2 := by field_simp [hδ.ne']
  have h2 : (1 / δ) * ((∫ x in u..(u + δ), f x ^ 2) + δ * (2 * ∫ y in u..(u + δ), |f y| * D y)) =
      (1 / δ) * (∫ x in u..(u + δ), f x ^ 2) + 2 * ∫ y in u..(u + δ), |f y| * D y := by field_simp [hδ.ne']
  rwa [h1, h2] at hdiv

/-- Product rule for integral-Lipschitz continuous functions. -/
theorem lipschitz_prod_integral_bound {a b : ℝ} (hab : a ≤ b)
    {f₁ f₂ D₁ D₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hD₁ : Continuous D₁) (hD₂ : Continuous D₂) (hD₁_nn : ∀ y, 0 ≤ D₁ y) (hD₂_nn : ∀ y, 0 ≤ D₂ y)
    (hlip₁ : ∀ x₁ x₂ : ℝ, a ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b → |f₁ x₂ - f₁ x₁| ≤ ∫ y in x₁..x₂, D₁ y)
    (hlip₂ : ∀ x₁ x₂ : ℝ, a ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b → |f₂ x₂ - f₂ x₁| ≤ ∫ y in x₁..x₂, D₂ y) :
    |f₁ b * f₂ b - f₁ a * f₂ a| ≤ ∫ y in a..b, (|f₁ y| * D₂ y + |f₂ y| * D₁ y) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have huc₁ := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hf₁.continuousOn
  have huc₂ := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hf₂.continuousOn
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hI₁ : 0 ≤ ∫ y in a..b, D₁ y := intervalIntegral.integral_nonneg hab fun y _ => hD₁_nn y
  have hI₂ : 0 ≤ ∫ y in a..b, D₂ y := intervalIntegral.integral_nonneg hab fun y _ => hD₂_nn y
  set η : ℝ := ε / ((∫ y in a..b, D₁ y) + (∫ y in a..b, D₂ y) + 1)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc₁ η hη_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp huc₂ η hη_pos
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0; have : N = 0 := by omega
    rw [this, Nat.cast_zero] at hN_gt; linarith [div_pos (sub_pos.mpr hlt) hδ_pos]
  let pt : ℕ → ℝ := fun i => a + (i : ℝ) * ((b - a) / (N : ℝ))
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt N = b := by dsimp only [pt]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring
  have hpt_le : ∀ i ≤ N, a ≤ pt i ∧ pt i ≤ b := fun i hi => by
    dsimp only [pt]; have hi_le : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    have h1 : (i : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a := by
      rw [mul_div_assoc']; exact (div_le_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by nlinarith)
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg i) (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N))], by linarith⟩
  have hstep_lt : (b - a) / (N : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
    (by have := (div_lt_iff₀ hδ_pos).mp hN_gt; linarith)
  have htele : f₁ b * f₂ b - f₁ a * f₂ a = ∑ i ∈ Finset.range N, (f₁ (pt (i + 1)) * f₂ (pt (i + 1)) - f₁ (pt i) * f₂ (pt i)) := by
    rw [Finset.sum_range_sub (fun i => f₁ (pt i) * f₂ (pt i)) N, hptN, hpt0]
  have hterm : ∀ i ∈ Finset.range N, |f₁ (pt (i + 1)) * f₂ (pt (i + 1)) - f₁ (pt i) * f₂ (pt i)| ≤
      ∫ y in (pt i)..(pt (i + 1)), ((|f₁ y| + η) * D₂ y + (|f₂ y| + η) * D₁ y) := fun i hi => by
    have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
    have hle_i : pt i ≤ pt (i + 1) := by dsimp only [pt]; push_cast; linarith [div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)]
    have h1 := hpt_le i (by omega); have h2 := hpt_le (i + 1) hiN
    have hdiff_eq : pt (i + 1) - pt i = (b - a) / (N : ℝ) := by dsimp only [pt]; push_cast; ring
    have hsp : f₁ (pt (i + 1)) * f₂ (pt (i + 1)) - f₁ (pt i) * f₂ (pt i) =
        f₁ (pt (i + 1)) * (f₂ (pt (i + 1)) - f₂ (pt i)) + f₂ (pt i) * (f₁ (pt (i + 1)) - f₁ (pt i)) := by ring
    rw [hsp]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    have hA : |f₁ (pt (i + 1))| * |f₂ (pt (i + 1)) - f₂ (pt i)| ≤ ∫ y in (pt i)..(pt (i + 1)), (|f₁ y| + η) * D₂ y := by
      calc |f₁ (pt (i + 1))| * |f₂ (pt (i + 1)) - f₂ (pt i)|
          ≤ |f₁ (pt (i + 1))| * ∫ y in (pt i)..(pt (i + 1)), D₂ y :=
            mul_le_mul_of_nonneg_left (hlip₂ (pt i) (pt (i + 1)) h1.1 hle_i h2.2) (abs_nonneg _)
        _ = ∫ y in (pt i)..(pt (i + 1)), |f₁ (pt (i + 1))| * D₂ y := (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ y in (pt i)..(pt (i + 1)), (|f₁ y| + η) * D₂ y :=
            intervalIntegral.integral_mono_on hle_i ((continuous_const.mul hD₂).intervalIntegrable _ _)
              (((hf₁.abs.add continuous_const).mul hD₂).intervalIntegrable _ _) fun y hy => by
                have hd : dist (pt (i + 1)) y < δ₁ := lt_of_lt_of_le (by
                  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hy.1, hdiff_eq, hstep_lt]) (min_le_left _ _)
                have hf := hδ₁ (pt (i + 1)) h2 y ⟨h1.1.trans hy.1, hy.2.trans h2.2⟩ hd
                rw [Real.dist_eq] at hf
                have htri : |f₁ (pt (i + 1))| ≤ |f₁ y| + η := by
                  have := abs_sub_abs_le_abs_sub (f₁ (pt (i + 1))) (f₁ y); linarith
                exact mul_le_mul_of_nonneg_right htri (hD₂_nn y)
    have hB : |f₂ (pt i)| * |f₁ (pt (i + 1)) - f₁ (pt i)| ≤ ∫ y in (pt i)..(pt (i + 1)), (|f₂ y| + η) * D₁ y := by
      calc |f₂ (pt i)| * |f₁ (pt (i + 1)) - f₁ (pt i)|
          ≤ |f₂ (pt i)| * ∫ y in (pt i)..(pt (i + 1)), D₁ y :=
            mul_le_mul_of_nonneg_left (hlip₁ (pt i) (pt (i + 1)) h1.1 hle_i h2.2) (abs_nonneg _)
        _ = ∫ y in (pt i)..(pt (i + 1)), |f₂ (pt i)| * D₁ y := (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ y in (pt i)..(pt (i + 1)), (|f₂ y| + η) * D₁ y :=
            intervalIntegral.integral_mono_on hle_i ((continuous_const.mul hD₁).intervalIntegrable _ _)
              (((hf₂.abs.add continuous_const).mul hD₁).intervalIntegrable _ _) fun y hy => by
                have hd : dist (pt i) y < δ₂ := lt_of_lt_of_le (by
                  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2, hdiff_eq, hstep_lt]) (min_le_right _ _)
                have hf := hδ₂ (pt i) h1 y ⟨h1.1.trans hy.1, hy.2.trans h2.2⟩ hd
                rw [Real.dist_eq] at hf
                have htri : |f₂ (pt i)| ≤ |f₂ y| + η := by
                  have := abs_sub_abs_le_abs_sub (f₂ (pt i)) (f₂ y); linarith
                exact mul_le_mul_of_nonneg_right htri (hD₁_nn y)
    rw [intervalIntegral.integral_add (f := fun y => (|f₁ y| + η) * D₂ y) (g := fun y => (|f₂ y| + η) * D₁ y)
      (((hf₁.abs.add continuous_const).mul hD₂).intervalIntegrable _ _)
      (((hf₂.abs.add continuous_const).mul hD₁).intervalIntegrable _ _)]
    exact add_le_add hA hB
  have hsum_int : ∑ i ∈ Finset.range N, ∫ y in (pt i)..(pt (i + 1)), ((|f₁ y| + η) * D₂ y + (|f₂ y| + η) * D₁ y) =
      ∫ y in a..b, ((|f₁ y| + η) * D₂ y + (|f₂ y| + η) * D₁ y) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (f := fun y => (|f₁ y| + η) * D₂ y + (|f₂ y| + η) * D₁ y)
      (fun i _ => ((((hf₁.abs.add continuous_const).mul hD₂).add ((hf₂.abs.add continuous_const).mul hD₁))).intervalIntegrable _ _), hpt0, hptN]
  have hsplit : ∫ y in a..b, ((|f₁ y| + η) * D₂ y + (|f₂ y| + η) * D₁ y) =
      (∫ y in a..b, (|f₁ y| * D₂ y + |f₂ y| * D₁ y)) + η * ((∫ y in a..b, D₁ y) + (∫ y in a..b, D₂ y)) := by
    have hrew : (fun y => (|f₁ y| + η) * D₂ y + (|f₂ y| + η) * D₁ y) =
        fun y => (|f₁ y| * D₂ y + |f₂ y| * D₁ y) + (η * D₁ y + η * D₂ y) := by ext y; ring
    rw [hrew, intervalIntegral.integral_add (f := fun y => |f₁ y| * D₂ y + |f₂ y| * D₁ y) (g := fun y => η * D₁ y + η * D₂ y)
      (((hf₁.abs.mul hD₂).add (hf₂.abs.mul hD₁)).intervalIntegrable _ _)
      (((continuous_const.mul hD₁).add (continuous_const.mul hD₂)).intervalIntegrable _ _),
      intervalIntegral.integral_add (f := fun y => η * D₁ y) (g := fun y => η * D₂ y)
      ((continuous_const.mul hD₁).intervalIntegrable _ _) ((continuous_const.mul hD₂).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  have hη_bd : η * ((∫ y in a..b, D₁ y) + (∫ y in a..b, D₂ y)) ≤ ε := by
    dsimp only [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  calc |f₁ b * f₂ b - f₁ a * f₂ a|
      ≤ ∑ i ∈ Finset.range N, |f₁ (pt (i + 1)) * f₂ (pt (i + 1)) - f₁ (pt i) * f₂ (pt i)| := by rw [htele]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∫ y in a..b, ((|f₁ y| + η) * D₂ y + (|f₂ y| + η) * D₁ y) := (Finset.sum_le_sum hterm).trans_eq hsum_int
    _ ≤ (∫ y in a..b, (|f₁ y| * D₂ y + |f₂ y| * D₁ y)) + ε := by rw [hsplit]; linarith

/-! ## 2. 1-Lipschitz Ramp & Box-Ramped Last-Exit Weight on `Fin k → ℝ` -/

/-- 1-Lipschitz unit ramp `max 0 (min 1 x)`. -/
def rampFun (x : ℝ) : ℝ :=
  max 0 (min 1 x)

lemma rampFun_nonneg (x : ℝ) : 0 ≤ rampFun x := le_max_left _ _
lemma rampFun_le_one (x : ℝ) : rampFun x ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma rampFun_eq_zero {x : ℝ} (hx : x ≤ 0) : rampFun x = 0 := max_eq_left ((min_le_right _ _).trans hx)
lemma rampFun_eq_one {x : ℝ} (hx : 1 ≤ x) : rampFun x = 1 := by unfold rampFun; rw [min_eq_left hx, max_eq_right zero_le_one]
lemma rampFun_mono {x y : ℝ} (hxy : x ≤ y) : rampFun x ≤ rampFun y := max_le_max_left 0 (min_le_min_left 1 hxy)
lemma continuous_rampFun : Continuous rampFun := by unfold rampFun; fun_prop

lemma abs_rampFun_sub_le (x y : ℝ) : |rampFun x - rampFun y| ≤ |x - y| := by
  unfold rampFun; rw [abs_le]; constructor <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

theorem lipschitz_rampFun_comp {a b : ℝ} (hab : a ≤ b)
    {h D : ℝ → ℝ} (hh : Continuous h) (hD : Continuous D) (hD_nn : ∀ y, 0 ≤ D y)
    (hlip : ∀ x₁ x₂ : ℝ, a ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b → |h x₂ - h x₁| ≤ ∫ y in x₁..x₂, D y) :
    |rampFun (h b) - rampFun (h a)| ≤ ∫ y in a..b, rampFun (h y + 1) * D y := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have huc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hh.continuousOn
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hI_nn : 0 ≤ ∫ y in a..b, D y := intervalIntegral.integral_nonneg hab fun y _ => hD_nn y
  set η : ℝ := min (1 / 2) (ε / (2 * (∫ y in a..b, D y) + 1))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : η ≤ ε / (2 * (∫ y in a..b, D y) + 1) := min_le_right _ _
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0; have : N = 0 := by omega
    rw [this, Nat.cast_zero] at hN_gt; linarith [div_pos (sub_pos.mpr hlt) hδ_pos]
  let pt : ℕ → ℝ := fun i => a + (i : ℝ) * ((b - a) / (N : ℝ))
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt N = b := by dsimp only [pt]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring
  have hpt_le : ∀ i ≤ N, a ≤ pt i ∧ pt i ≤ b := fun i hi => by
    dsimp only [pt]; have hi_le : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    have h1 : (i : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a := by
      rw [mul_div_assoc']; exact (div_le_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by nlinarith)
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg i) (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N))], by linarith⟩
  have hstep_lt : (b - a) / (N : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
    (by have := (div_lt_iff₀ hδ_pos).mp hN_gt; linarith)
  have htele : rampFun (h b) - rampFun (h a) = ∑ i ∈ Finset.range N, (rampFun (h (pt (i + 1))) - rampFun (h (pt i))) := by
    rw [Finset.sum_range_sub (fun i => rampFun (h (pt i))) N, hptN, hpt0]
  have hterm : ∀ i ∈ Finset.range N, |rampFun (h (pt (i + 1))) - rampFun (h (pt i))| ≤
      (1 / (1 - η)) * ∫ y in (pt i)..(pt (i + 1)), rampFun (h y + 1) * D y := fun i hi => by
    have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
    have hle_i : pt i ≤ pt (i + 1) := by dsimp only [pt]; push_cast; linarith [div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)]
    have h1 := hpt_le i (by omega); have h2 := hpt_le (i + 1) hiN
    have hdiff_eq : pt (i + 1) - pt i = (b - a) / (N : ℝ) := by dsimp only [pt]; push_cast; ring
    by_cases hneg : h (pt i) ≤ 0 ∧ h (pt (i + 1)) ≤ 0
    · rw [rampFun_eq_zero hneg.2, rampFun_eq_zero hneg.1, sub_self, abs_zero]
      exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (intervalIntegral.integral_nonneg hle_i fun y _ => mul_nonneg (rampFun_nonneg _) (hD_nn y))
    · have hpos : 0 < max (h (pt i)) (h (pt (i + 1))) := by
        rcases le_or_gt (h (pt i)) 0 with h' | h'
        · rcases le_or_gt (h (pt (i + 1))) 0 with h'' | h''
          · exact absurd ⟨h', h''⟩ hneg
          · exact lt_of_lt_of_le h'' (le_max_right _ _)
        · exact lt_of_lt_of_le h' (le_max_left _ _)
      have hr1 : ∀ y ∈ Set.Icc (pt i) (pt (i + 1)), 1 - η ≤ rampFun (h y + 1) := fun y hy => by
        have hd1 : dist (pt i) y < δ := by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2, hdiff_eq, hstep_lt]
        have hd2 : dist (pt (i + 1)) y < δ := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hy.1, hdiff_eq, hstep_lt]
        have hf1 : |h (pt i) - h y| < η := by simpa [Real.dist_eq] using hδ (pt i) h1 y ⟨h1.1.trans hy.1, hy.2.trans h2.2⟩ hd1
        have hf2 : |h (pt (i + 1)) - h y| < η := by simpa [Real.dist_eq] using hδ (pt (i + 1)) h2 y ⟨h1.1.trans hy.1, hy.2.trans h2.2⟩ hd2
        have hhy : 1 - η ≤ h y + 1 := by
          rcases le_total (h (pt i)) (h (pt (i + 1))) with hm | hm
          · rw [max_eq_right hm] at hpos; linarith [(abs_le.mp hf2.le).2]
          · rw [max_eq_left hm] at hpos; linarith [(abs_le.mp hf1.le).2]
        unfold rampFun; exact le_max_of_le_right (le_min (by linarith) hhy)
      calc |rampFun (h (pt (i + 1))) - rampFun (h (pt i))|
          ≤ |h (pt (i + 1)) - h (pt i)| := abs_rampFun_sub_le _ _
        _ ≤ ∫ y in (pt i)..(pt (i + 1)), D y := hlip (pt i) (pt (i + 1)) h1.1 hle_i h2.2
        _ ≤ ∫ y in (pt i)..(pt (i + 1)), ((1 / (1 - η)) * (rampFun (h y + 1) * D y)) :=
            intervalIntegral.integral_mono_on hle_i (hD.intervalIntegrable _ _)
              ((continuous_const.mul ((continuous_rampFun.comp (hh.add continuous_const)).mul hD)).intervalIntegrable _ _) fun y hy => by
              have h1' : 1 ≤ (1 / (1 - η)) * rampFun (h y + 1) := by
                rw [one_div_mul_eq_div, one_le_div (by linarith)]; exact hr1 y hy
              rw [← mul_assoc]; exact le_mul_of_one_le_left (hD_nn y) h1'
        _ = (1 / (1 - η)) * ∫ y in (pt i)..(pt (i + 1)), rampFun (h y + 1) * D y :=
            intervalIntegral.integral_const_mul _ _
  have hI_le : ∫ y in a..b, rampFun (h y + 1) * D y ≤ ∫ y in a..b, D y :=
    intervalIntegral.integral_mono_on hab (((continuous_rampFun.comp (hh.add continuous_const)).mul hD).intervalIntegrable _ _)
      (hD.intervalIntegrable _ _) fun y _ => mul_le_of_le_one_left (hD_nn y) (rampFun_le_one _)
  have hI_ramp_nn : 0 ≤ ∫ y in a..b, rampFun (h y + 1) * D y :=
    intervalIntegral.integral_nonneg hab fun y _ => mul_nonneg (rampFun_nonneg _) (hD_nn y)
  have hrem : (1 / (1 - η) - 1) * ∫ y in a..b, rampFun (h y + 1) * D y ≤ ε := by
    have h1 : 1 / (1 - η) - 1 ≤ 2 * η := by
      rw [show 1 / (1 - η) - 1 = η / (1 - η) by field_simp [(by linarith : 1 - η ≠ 0)]; ring,
        div_le_iff₀ (by linarith)]; nlinarith
    have h2 : 2 * η * ∫ y in a..b, D y ≤ ε := by
      have := mul_le_mul_of_nonneg_left hη_eps zero_le_two
      have h3 := (le_div_iff₀ (by linarith : 0 < 2 * (∫ y in a..b, D y) + 1)).mp hη_eps
      nlinarith
    calc (1 / (1 - η) - 1) * ∫ y in a..b, rampFun (h y + 1) * D y
        ≤ (2 * η) * ∫ y in a..b, D y := mul_le_mul h1 hI_le hI_ramp_nn (by positivity)
      _ ≤ ε := h2
  calc |rampFun (h b) - rampFun (h a)|
      ≤ ∑ i ∈ Finset.range N, |rampFun (h (pt (i + 1))) - rampFun (h (pt i))| := by rw [htele]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, (1 / (1 - η)) * ∫ y in (pt i)..(pt (i + 1)), rampFun (h y + 1) * D y := Finset.sum_le_sum hterm
    _ = (1 / (1 - η)) * ∑ i ∈ Finset.range N, ∫ y in (pt i)..(pt (i + 1)), rampFun (h y + 1) * D y := (Finset.mul_sum _ _ _).symm
    _ = (1 / (1 - η)) * ∫ y in a..b, rampFun (h y + 1) * D y := by
        rw [intervalIntegral.sum_integral_adjacent_intervals (f := fun y => rampFun (h y + 1) * D y)
          (fun i _ => ((continuous_rampFun.comp (hh.add continuous_const)).mul hD).intervalIntegrable _ _), hpt0, hptN]
    _ ≤ (∫ y in a..b, rampFun (h y + 1) * D y) + ε := by linarith

theorem lipschitz_exp_comp {a b : ℝ} (hab : a ≤ b)
    {h D : ℝ → ℝ} (hh : Continuous h) (hD : Continuous D) (hD_nn : ∀ y, 0 ≤ D y)
    (hlip : ∀ x₁ x₂ : ℝ, a ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b → |h x₂ - h x₁| ≤ ∫ y in x₁..x₂, D y) :
    |Real.exp (h b) - Real.exp (h a)| ≤ ∫ y in a..b, Real.exp (h y) * D y := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have huc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hh.continuousOn
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hI_nn : 0 ≤ ∫ y in a..b, Real.exp (h y) * D y :=
    intervalIntegral.integral_nonneg hab fun y _ => mul_nonneg (Real.exp_pos _).le (hD_nn y)
  set α : ℝ := Real.log (1 + ε / ((∫ y in a..b, Real.exp (h y) * D y) + 1))
  have hα_pos : 0 < α := Real.log_pos (by linarith [div_pos hε (by linarith : 0 < (∫ y in a..b, Real.exp (h y) * D y) + 1)])
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc α hα_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0; have : N = 0 := by omega
    rw [this, Nat.cast_zero] at hN_gt; linarith [div_pos (sub_pos.mpr hlt) hδ_pos]
  let pt : ℕ → ℝ := fun i => a + (i : ℝ) * ((b - a) / (N : ℝ))
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt N = b := by dsimp only [pt]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']; ring
  have hpt_le : ∀ i ≤ N, a ≤ pt i ∧ pt i ≤ b := fun i hi => by
    dsimp only [pt]; have hi_le : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    have h1 : (i : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a := by
      rw [mul_div_assoc']; exact (div_le_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by nlinarith)
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg i) (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N))], by linarith⟩
  have hstep_lt : (b - a) / (N : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
    (by have := (div_lt_iff₀ hδ_pos).mp hN_gt; linarith)
  have htele : Real.exp (h b) - Real.exp (h a) = ∑ i ∈ Finset.range N, (Real.exp (h (pt (i + 1))) - Real.exp (h (pt i))) := by
    rw [Finset.sum_range_sub (fun i => Real.exp (h (pt i))) N, hptN, hpt0]
  have hexp_lip : ∀ u v : ℝ, |Real.exp u - Real.exp v| ≤ Real.exp (max u v) * |u - v| := fun u v => by
    rcases le_total u v with h | h
    · rw [max_eq_right h, abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      have h1 : Real.exp u = Real.exp v * Real.exp (-(v - u)) := by rw [← Real.exp_add]; congr 1; ring
      rw [h1]; nlinarith [Real.add_one_le_exp (-(v - u)), Real.exp_pos v]
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
      have h1 : Real.exp v = Real.exp u * Real.exp (-(u - v)) := by rw [← Real.exp_add]; congr 1; ring
      rw [h1]; nlinarith [Real.add_one_le_exp (-(u - v)), Real.exp_pos u]
  have hterm : ∀ i ∈ Finset.range N, |Real.exp (h (pt (i + 1))) - Real.exp (h (pt i))| ≤
      Real.exp α * ∫ y in (pt i)..(pt (i + 1)), Real.exp (h y) * D y := fun i hi => by
    have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
    have hle_i : pt i ≤ pt (i + 1) := by dsimp only [pt]; push_cast; linarith [div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)]
    have h1 := hpt_le i (by omega); have h2 := hpt_le (i + 1) hiN
    have hdiff_eq : pt (i + 1) - pt i = (b - a) / (N : ℝ) := by dsimp only [pt]; push_cast; ring
    calc |Real.exp (h (pt (i + 1))) - Real.exp (h (pt i))|
        ≤ Real.exp (max (h (pt (i + 1))) (h (pt i))) * |h (pt (i + 1)) - h (pt i)| := hexp_lip _ _
      _ ≤ Real.exp (max (h (pt (i + 1))) (h (pt i))) * ∫ y in (pt i)..(pt (i + 1)), D y :=
          mul_le_mul_of_nonneg_left (hlip (pt i) (pt (i + 1)) h1.1 hle_i h2.2) (Real.exp_pos _).le
      _ = ∫ y in (pt i)..(pt (i + 1)), Real.exp (max (h (pt (i + 1))) (h (pt i))) * D y := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ y in (pt i)..(pt (i + 1)), Real.exp α * (Real.exp (h y) * D y) :=
          intervalIntegral.integral_mono_on hle_i ((continuous_const.mul hD).intervalIntegrable _ _)
            ((continuous_const.mul ((Real.continuous_exp.comp hh).mul hD)).intervalIntegrable _ _) fun y hy => by
              have hd1 : dist (pt i) y < δ := by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2, hdiff_eq, hstep_lt]
              have hd2 : dist (pt (i + 1)) y < δ := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hy.1, hdiff_eq, hstep_lt]
              have hf1 : |h (pt i) - h y| < α := by simpa [Real.dist_eq] using hδ (pt i) h1 y ⟨h1.1.trans hy.1, hy.2.trans h2.2⟩ hd1
              have hf2 : |h (pt (i + 1)) - h y| < α := by simpa [Real.dist_eq] using hδ (pt (i + 1)) h2 y ⟨h1.1.trans hy.1, hy.2.trans h2.2⟩ hd2
              have hmax_le : max (h (pt (i + 1))) (h (pt i)) ≤ α + h y := max_le (by linarith [(abs_le.mp hf2.le).2]) (by linarith [(abs_le.mp hf1.le).2])
              rw [← mul_assoc, ← Real.exp_add]
              exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmax_le) (hD_nn y)
      _ = Real.exp α * ∫ y in (pt i)..(pt (i + 1)), Real.exp (h y) * D y := intervalIntegral.integral_const_mul _ _
  have heα : Real.exp α = 1 + ε / ((∫ y in a..b, Real.exp (h y) * D y) + 1) :=
    Real.exp_log (by positivity)
  calc |Real.exp (h b) - Real.exp (h a)|
      ≤ ∑ i ∈ Finset.range N, |Real.exp (h (pt (i + 1))) - Real.exp (h (pt i))| := by rw [htele]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ Real.exp α * ∑ i ∈ Finset.range N, ∫ y in (pt i)..(pt (i + 1)), Real.exp (h y) * D y := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ = Real.exp α * ∫ y in a..b, Real.exp (h y) * D y := by
        rw [intervalIntegral.sum_integral_adjacent_intervals (f := fun y => Real.exp (h y) * D y)
          (fun i _ => ((Real.continuous_exp.comp hh).mul hD).intervalIntegrable _ _), hpt0, hptN]
    _ ≤ (∫ y in a..b, Real.exp (h y) * D y) + ε := by
        rw [heα, add_mul, one_mul]; gcongr
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith


end

/-- Concrete non-vacuity witness for `LipschitzSobolev`: exercises `lipschitz_1d_sobolev`
on the constant function `f = 1`, `D = 0`, `u = 0`, `δ = 1`, `t = 0`. -/
example : (1 : ℝ) ^ 2 ≤
    (1 / (1 : ℝ)) * (∫ _x in (0 : ℝ)..(0 + 1), (1 : ℝ) ^ 2) +
    2 * ∫ _y in (0 : ℝ)..(0 + 1), |(1 : ℝ)| * (0 : ℝ) :=
  lipschitz_1d_sobolev (f := fun _ => (1 : ℝ)) (D := fun _ => (0 : ℝ)) zero_lt_one
    ⟨le_rfl, by norm_num⟩ continuous_const continuous_const (fun _ => le_rfl)
    (fun _ _ _ _ _ => by simp)

end BallotBessel.OmniSqrt2
