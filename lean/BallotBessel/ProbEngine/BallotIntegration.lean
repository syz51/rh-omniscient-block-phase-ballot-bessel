/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import MultiscaleBulk.Obstructions.GaussianTailAndMills

set_option autoImplicit false

/-!
# Sharp `√2 √(L₂ L₃)` Ballot Integration & Four-Tier `B1-r3` Threshold (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) formalization of Pillar 4 of `785` Thm. 2B:

1. Exact upper and lower bounds for the ballot tail energy integral
   `∫_{y₀}^∞ (√L₂ / y) exp(-2 y - y² / L₂) * exp(2 y) dy` at `y₀ = a √(L₂ L₃)` (`L₃ = log L₂`),
   giving `≪ (1 / L₃) L₂^{1/2 - a²}`;
2. Exact sharp phase transition: `L₂^{1/2 - a²} → 0 ↔ a > 1 / √2`, with polynomial decay to `0`
   for `a > 1 / √2` and divergence to `+∞` for `0 < a < 1 / √2`;
3. Discrete-bin summation bound `discrete_ballot_bin_sum_bound` ready for `785-2B2`;
4. Full bulk+tail `√2 √(L₂ L₃)` closure `b1r3_sqrt2_energy_closure` for every `c > √2`, and the
   exact 4-tier constant ladder `4 → 2√2 → 2 → √2` (`b1r3_four_tier_ladder`).
-/

namespace BallotBessel.ProbEngine

open MeasureTheory Set Filter
open scoped Real Topology

/-- Ballot tail energy integral `∫_{y₀}^∞ (√L₂ / y) exp(-2 y - y² / L₂) * exp(2 y) dy`. -/
noncomputable def ballotTailIntegral (L₂ y₀ : ℝ) : ℝ :=
  ∫ y in Ioi y₀, (Real.sqrt L₂ / y) * Real.exp (-2 * y - y ^ 2 / L₂) * Real.exp (2 * y)

lemma ballotTail_integrand_eq (L₂ y : ℝ) :
    (Real.sqrt L₂ / y) * Real.exp (-2 * y - y ^ 2 / L₂) * Real.exp (2 * y) =
      (Real.sqrt L₂ / y) * Real.exp (-y ^ 2 / L₂) := by
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma ballotTailIntegral_eq (L₂ y₀ : ℝ) :
    ballotTailIntegral L₂ y₀ = ∫ y in Ioi y₀, (Real.sqrt L₂ / y) * Real.exp (-y ^ 2 / L₂) := by
  unfold ballotTailIntegral
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ballotTail_integrand_eq L₂ y

/-- Exact FTC evaluation `∫_{y₀}^∞ y * exp(-y² / L₂) dy = (L₂ / 2) * exp(-y₀² / L₂)`. -/
lemma integral_mul_exp_neg_sq_div {L₂ y₀ : ℝ} (hL₂ : 0 < L₂) :
    ∫ y in Ioi y₀, y * Real.exp (-y ^ 2 / L₂) = (L₂ / 2) * Real.exp (-y₀ ^ 2 / L₂) := by
  have hderiv : ∀ y ∈ Ici y₀,
      HasDerivAt (fun t : ℝ => -(L₂ / 2) * Real.exp (-t ^ 2 / L₂))
        (y * Real.exp (-y ^ 2 / L₂)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / L₂) (-2 * y / L₂) y := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      convert (hp.neg).div_const L₂ using 1; ring
    convert h1.exp.const_mul (-(L₂ / 2)) using 1
    field_simp [hL₂.ne']
  have htend : Tendsto (fun t : ℝ => -(L₂ / 2) * Real.exp (-t ^ 2 / L₂)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ => -t ^ 2 / L₂) atTop atBot := by
      have h1 := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hL₂
      simpa [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp h1
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(L₂ / 2))
  have hint : IntegrableOn (fun y : ℝ => y * Real.exp (-y ^ 2 / L₂)) (Ioi y₀) := by
    have hdom := MultiscaleBulk.Obstructions.integrable_abs_mul_exp_neg_mul_sq
      (show (0 : ℝ) < 1 / L₂ by positivity)
    refine hdom.integrableOn.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have heq : -y ^ 2 / L₂ = -(1 / L₂) * y ^ 2 := by ring
    rw [heq]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  linarith

lemma integrableOn_ballotTail {L₂ y₀ : ℝ} (hL₂ : 0 < L₂) (hy₀ : 0 < y₀) :
    IntegrableOn (fun y : ℝ => (Real.sqrt L₂ / y) * Real.exp (-y ^ 2 / L₂)) (Ioi y₀) := by
  have hdom : IntegrableOn (fun y : ℝ => (Real.sqrt L₂ / y₀) * Real.exp (-(1 / L₂) * y ^ 2)) (Ioi y₀) :=
    ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / L₂ by positivity)).const_mul _).integrableOn
  refine hdom.mono' ?_ ?_
  · exact ((continuousOn_const.div continuousOn_id fun y hy => ne_of_gt (lt_trans hy₀ hy)).mul
      (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := lt_trans hy₀ hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have heq : -y ^ 2 / L₂ = -(1 / L₂) * y ^ 2 := by ring
    rw [heq]
    have hle : y₀ ≤ y := le_of_lt (mem_Ioi.mp hy)
    gcongr

/-- Elementary upper bound: for `L₂ > 0`, `y₀ > 0`,
`ballotTailIntegral L₂ y₀ ≤ (L₂^(3/2) / (2 y₀²)) * exp(-y₀² / L₂)`. -/
theorem ballotTailIntegral_le_raw {L₂ y₀ : ℝ} (hL₂ : 0 < L₂) (hy₀ : 0 < y₀) :
    ballotTailIntegral L₂ y₀ ≤ (Real.sqrt L₂ * L₂ / (2 * y₀ ^ 2)) * Real.exp (-y₀ ^ 2 / L₂) := by
  rw [ballotTailIntegral_eq]
  have hdom : IntegrableOn (fun y : ℝ => (Real.sqrt L₂ / y₀ ^ 2) * (y * Real.exp (-y ^ 2 / L₂))) (Ioi y₀) := by
    have h1 := (MultiscaleBulk.Obstructions.integrable_abs_mul_exp_neg_mul_sq
      (show (0 : ℝ) < 1 / L₂ by positivity)).const_mul (Real.sqrt L₂ / y₀ ^ 2)
    refine h1.integrableOn.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have heq : -y ^ 2 / L₂ = -(1 / L₂) * y ^ 2 := by ring
    rw [heq]
  have hmono : ∫ y in Ioi y₀, (Real.sqrt L₂ / y) * Real.exp (-y ^ 2 / L₂) ≤
      ∫ y in Ioi y₀, (Real.sqrt L₂ / y₀ ^ 2) * (y * Real.exp (-y ^ 2 / L₂)) := by
    refine setIntegral_mono_on (integrableOn_ballotTail hL₂ hy₀) hdom measurableSet_Ioi fun y hy => ?_
    have hy_pos : 0 < y := lt_trans hy₀ hy
    have hinv : Real.sqrt L₂ / y ≤ (Real.sqrt L₂ / y₀ ^ 2) * y := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hy_pos (by positivity)]
      have hsq : y₀ ^ 2 ≤ y ^ 2 := by nlinarith [le_of_lt (mem_Ioi.mp hy)]
      nlinarith [Real.sqrt_nonneg L₂]
    calc (Real.sqrt L₂ / y) * Real.exp (-y ^ 2 / L₂)
        ≤ ((Real.sqrt L₂ / y₀ ^ 2) * y) * Real.exp (-y ^ 2 / L₂) :=
          mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
      _ = (Real.sqrt L₂ / y₀ ^ 2) * (y * Real.exp (-y ^ 2 / L₂)) := by ring
  refine le_trans hmono ?_
  rw [integral_const_mul, integral_mul_exp_neg_sq_div hL₂]
  apply le_of_eq; ring

/-- **Sharp Upper Bound at `y₀ = a √(L₂ L₃)` (`L₃ = log L₂`):**
For `L₂ > 1` and `a > 0`,
`ballotTailIntegral L₂ (a √(L₂ log L₂)) ≤ (1 / (2 a²)) * (1 / log L₂) * L₂^(1/2 - a²)`. -/
theorem ballotTailIntegral_upper {L₂ a : ℝ} (hL₂ : 1 < L₂) (ha : 0 < a) :
    ballotTailIntegral L₂ (a * Real.sqrt (L₂ * Real.log L₂)) ≤
      (1 / (2 * a ^ 2)) * (1 / Real.log L₂) * L₂ ^ ((1 / 2 : ℝ) - a ^ 2) := by
  have hL₂_pos : 0 < L₂ := lt_trans zero_lt_one hL₂
  have hL₃_pos : 0 < Real.log L₂ := Real.log_pos hL₂
  have hy₀_pos : 0 < a * Real.sqrt (L₂ * Real.log L₂) :=
    mul_pos ha (Real.sqrt_pos.mpr (mul_pos hL₂_pos hL₃_pos))
  refine le_trans (ballotTailIntegral_le_raw hL₂_pos hy₀_pos) (le_of_eq ?_)
  have hy₀_sq : (a * Real.sqrt (L₂ * Real.log L₂)) ^ 2 = a ^ 2 * (L₂ * Real.log L₂) := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hL₂_pos hL₃_pos).le]
  rw [hy₀_sq]
  have hexp_eq : Real.exp (-(a ^ 2 * (L₂ * Real.log L₂)) / L₂) = L₂ ^ (-a ^ 2) := by
    rw [Real.rpow_def_of_pos hL₂_pos]
    congr 1; field_simp [hL₂_pos.ne']
  rw [hexp_eq]
  have hsqrt_rpow : Real.sqrt L₂ = L₂ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow L₂
  have hrpow_mul : L₂ ^ (1 / 2 : ℝ) * L₂ ^ (-a ^ 2) = L₂ ^ ((1 / 2 : ℝ) - a ^ 2) := by
    rw [← Real.rpow_add hL₂_pos, sub_eq_add_neg]
  calc Real.sqrt L₂ * L₂ / (2 * (a ^ 2 * (L₂ * Real.log L₂))) * L₂ ^ (-a ^ 2)
      = (1 / (2 * a ^ 2)) * (1 / Real.log L₂) * (Real.sqrt L₂ * L₂ ^ (-a ^ 2)) := by
          field_simp [hL₂_pos.ne', hL₃_pos.ne', ha.ne']
    _ = (1 / (2 * a ^ 2)) * (1 / Real.log L₂) * L₂ ^ ((1 / 2 : ℝ) - a ^ 2) := by
          rw [hsqrt_rpow, hrpow_mul]

/-- **Matching Lower Bound at `y₀ = a √(L₂ L₃)`:**
For `L₂ > 1`, `a > 0`, and `1 ≤ a² log L₂`,
`((1 - e⁻¹) / (4 a²)) * (1 / log L₂) * L₂^(1/2 - a²) ≤ ballotTailIntegral L₂ (a √(L₂ log L₂))`. -/
theorem ballotTailIntegral_lower {L₂ a : ℝ} (hL₂ : 1 < L₂) (ha : 0 < a)
    (hreg : 1 ≤ a ^ 2 * Real.log L₂) :
    ((1 - Real.exp (-1)) / (4 * a ^ 2)) * (1 / Real.log L₂) * L₂ ^ ((1 / 2 : ℝ) - a ^ 2) ≤
      ballotTailIntegral L₂ (a * Real.sqrt (L₂ * Real.log L₂)) := by
  have hL₂_pos : 0 < L₂ := lt_trans zero_lt_one hL₂
  have hL₃_pos : 0 < Real.log L₂ := Real.log_pos hL₂
  set y₀ : ℝ := a * Real.sqrt (L₂ * Real.log L₂)
  have hy₀_pos : 0 < y₀ := mul_pos ha (Real.sqrt_pos.mpr (mul_pos hL₂_pos hL₃_pos))
  set y₁ : ℝ := Real.sqrt (y₀ ^ 2 + L₂)
  have hy₀_lt_y₁ : y₀ < y₁ := by
    rw [Real.lt_sqrt hy₀_pos.le]; linarith
  rw [ballotTailIntegral_eq]
  have hsub : Ioc y₀ y₁ ⊆ Ioi y₀ := fun y hy => hy.1
  have hstep1 : ∫ y in Ioc y₀ y₁, (Real.sqrt L₂ / y) * Real.exp (-y ^ 2 / L₂) ≤
      ∫ y in Ioi y₀, (Real.sqrt L₂ / y) * Real.exp (-y ^ 2 / L₂) :=
    setIntegral_mono_set (integrableOn_ballotTail hL₂_pos hy₀_pos)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => by
        have : 0 < y := lt_trans hy₀_pos hy; positivity)
      (Eventually.of_forall hsub)
  have hy₁_sq : y₁ ^ 2 = y₀ ^ 2 + L₂ := Real.sq_sqrt (by positivity)
  have hlow_pt : ∀ y ∈ Ioc y₀ y₁,
      (Real.sqrt L₂ / (y₀ ^ 2 + L₂)) * (y * Real.exp (-y ^ 2 / L₂)) ≤
        (Real.sqrt L₂ / y) * Real.exp (-y ^ 2 / L₂) := by
    intro y hy
    have hy_pos : 0 < y := lt_trans hy₀_pos hy.1
    have hysq : y ^ 2 ≤ y₀ ^ 2 + L₂ := by
      have h1 := mul_self_le_mul_self hy_pos.le hy.2
      rw [← sq, ← sq, hy₁_sq] at h1; exact h1
    have hcoeff : (Real.sqrt L₂ / (y₀ ^ 2 + L₂)) * y ≤ Real.sqrt L₂ / y := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hy_pos]
      nlinarith [Real.sqrt_nonneg L₂]
    calc (Real.sqrt L₂ / (y₀ ^ 2 + L₂)) * (y * Real.exp (-y ^ 2 / L₂))
        = ((Real.sqrt L₂ / (y₀ ^ 2 + L₂)) * y) * Real.exp (-y ^ 2 / L₂) := by ring
      _ ≤ (Real.sqrt L₂ / y) * Real.exp (-y ^ 2 / L₂) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  have hint_sub : IntegrableOn (fun y : ℝ => (Real.sqrt L₂ / (y₀ ^ 2 + L₂)) *
      (y * Real.exp (-y ^ 2 / L₂))) (Ioc y₀ y₁) :=
    (show Continuous (fun y : ℝ => (Real.sqrt L₂ / (y₀ ^ 2 + L₂)) * (y * Real.exp (-y ^ 2 / L₂))) by
      fun_prop).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hstep2 : ∫ y in Ioc y₀ y₁, (Real.sqrt L₂ / (y₀ ^ 2 + L₂)) * (y * Real.exp (-y ^ 2 / L₂)) ≤
      ∫ y in Ioc y₀ y₁, (Real.sqrt L₂ / y) * Real.exp (-y ^ 2 / L₂) :=
    setIntegral_mono_on hint_sub ((integrableOn_ballotTail hL₂_pos hy₀_pos).mono_set hsub)
      measurableSet_Ioc hlow_pt
  have hftc_sub : ∫ y in Ioc y₀ y₁, y * Real.exp (-y ^ 2 / L₂) =
      (L₂ / 2) * (1 - Real.exp (-1)) * Real.exp (-y₀ ^ 2 / L₂) := by
    rw [← intervalIntegral.integral_of_le hy₀_lt_y₁.le]
    have hderiv : ∀ y ∈ uIcc y₀ y₁,
        HasDerivAt (fun t : ℝ => -(L₂ / 2) * Real.exp (-t ^ 2 / L₂))
          (y * Real.exp (-y ^ 2 / L₂)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / L₂) (-2 * y / L₂) y := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        convert (hp.neg).div_const L₂ using 1; ring
      convert h1.exp.const_mul (-(L₂ / 2)) using 1
      field_simp [hL₂_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _), hy₁_sq]
    have hexp_split : Real.exp (-(y₀ ^ 2 + L₂) / L₂) = Real.exp (-1) * Real.exp (-y₀ ^ 2 / L₂) := by
      rw [← Real.exp_add]; congr 1; field_simp [hL₂_pos.ne']; ring
    rw [hexp_split]; ring
  have hval : ∫ y in Ioc y₀ y₁, (Real.sqrt L₂ / (y₀ ^ 2 + L₂)) * (y * Real.exp (-y ^ 2 / L₂)) =
      (Real.sqrt L₂ * L₂ * (1 - Real.exp (-1)) / (2 * (y₀ ^ 2 + L₂))) * Real.exp (-y₀ ^ 2 / L₂) := by
    rw [integral_const_mul, hftc_sub]
    field_simp [(show (0 : ℝ) < y₀ ^ 2 + L₂ by positivity).ne']
  refine le_trans ?_ (le_trans hstep2 hstep1)
  rw [hval]
  have hy₀_sq : y₀ ^ 2 = a ^ 2 * (L₂ * Real.log L₂) := by
    dsimp [y₀]; rw [mul_pow, Real.sq_sqrt (mul_pos hL₂_pos hL₃_pos).le]
  have hden : y₀ ^ 2 + L₂ ≤ 2 * (a ^ 2 * (L₂ * Real.log L₂)) := by
    rw [hy₀_sq]; nlinarith
  have h1e : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hexp_eq : Real.exp (-y₀ ^ 2 / L₂) = L₂ ^ (-a ^ 2) := by
    rw [hy₀_sq, Real.rpow_def_of_pos hL₂_pos]; congr 1; field_simp [hL₂_pos.ne']
  have hsqrt_rpow : Real.sqrt L₂ = L₂ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow L₂
  have hrpow_mul : L₂ ^ (1 / 2 : ℝ) * L₂ ^ (-a ^ 2) = L₂ ^ ((1 / 2 : ℝ) - a ^ 2) := by
    rw [← Real.rpow_add hL₂_pos, sub_eq_add_neg]
  rw [hexp_eq]
  have hcoeff_le : ((1 - Real.exp (-1)) / (4 * a ^ 2)) * (1 / Real.log L₂) * Real.sqrt L₂ ≤
      Real.sqrt L₂ * L₂ * (1 - Real.exp (-1)) / (2 * (y₀ ^ 2 + L₂)) := by
    have hstep : Real.sqrt L₂ * L₂ * (1 - Real.exp (-1)) / (2 * (2 * (a ^ 2 * (L₂ * Real.log L₂)))) ≤
        Real.sqrt L₂ * L₂ * (1 - Real.exp (-1)) / (2 * (y₀ ^ 2 + L₂)) := by
      gcongr
    refine le_trans (le_of_eq ?_) hstep
    field_simp [hL₂_pos.ne', hL₃_pos.ne', ha.ne']; ring
  calc ((1 - Real.exp (-1)) / (4 * a ^ 2)) * (1 / Real.log L₂) * L₂ ^ ((1 / 2 : ℝ) - a ^ 2)
      = (((1 - Real.exp (-1)) / (4 * a ^ 2)) * (1 / Real.log L₂) * Real.sqrt L₂) * L₂ ^ (-a ^ 2) := by
          rw [← hrpow_mul, ← hsqrt_rpow]; ring
    _ ≤ (Real.sqrt L₂ * L₂ * (1 - Real.exp (-1)) / (2 * (y₀ ^ 2 + L₂))) * L₂ ^ (-a ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_pos_of_pos hL₂_pos _).le

/-- **Sharp `a > 1 / √2` Threshold Characterization:**
`L₂^(1/2 - a²) → 0` as `L₂ → ∞` if and only if `a > 1 / √2` (for `a > 0`). -/
theorem ballot_rpow_tendsto_zero_iff {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L₂ : ℝ => L₂ ^ ((1 / 2 : ℝ) - a ^ 2)) atTop (𝓝 0) ↔ 1 / Real.sqrt 2 < a := by
  have hiff_sq : 1 / Real.sqrt 2 < a ↔ (1 / 2 : ℝ) < a ^ 2 := by
    constructor
    · intro h
      have h1 : (1 / Real.sqrt 2) ^ 2 < a ^ 2 :=
        sq_lt_sq' (by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]) h
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1; exact h1
    · intro h
      by_contra hle; push Not at hle
      have h1 : a ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 :=
        sq_le_sq' (by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]) hle
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
  rw [hiff_sq]
  constructor
  · intro ht
    by_contra hle; push Not at hle
    have hge1 : ∀ᶠ L₂ : ℝ in atTop, (1 : ℝ) ≤ L₂ ^ ((1 / 2 : ℝ) - a ^ 2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with L₂ hL₂
      exact Real.one_le_rpow hL₂ (by linarith)
    have hlim_ge : (1 : ℝ) ≤ 0 := ge_of_tendsto ht hge1
    linarith
  · intro hgt
    exact tendsto_rpow_neg_atTop (show (0 : ℝ) < a ^ 2 - 1 / 2 by linarith) |>.congr (fun L₂ => by
      congr 1; ring)

/-- For every `a > 1 / √2`, `ballotTailIntegral L₂ (a √(L₂ log L₂)) → 0` as `L₂ → ∞`. -/
theorem ballotTailIntegral_tendsto_zero_of_gt {a : ℝ} (ha : 1 / Real.sqrt 2 < a) :
    Tendsto (fun L₂ : ℝ => ballotTailIntegral L₂ (a * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0) := by
  have ha_pos : 0 < a := lt_trans (by positivity) ha
  have hrpow : Tendsto (fun L₂ : ℝ => L₂ ^ ((1 / 2 : ℝ) - a ^ 2)) atTop (𝓝 0) :=
    (ballot_rpow_tendsto_zero_iff ha_pos).mpr ha
  have hlog_inv : Tendsto (fun L₂ : ℝ => 1 / Real.log L₂) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hupper_lim : Tendsto (fun L₂ : ℝ =>
      (1 / (2 * a ^ 2)) * (1 / Real.log L₂) * L₂ ^ ((1 / 2 : ℝ) - a ^ 2)) atTop (𝓝 0) := by
    have := ((hlog_inv.const_mul (1 / (2 * a ^ 2))).mul hrpow)
    simpa using this
  refine squeeze_zero' ?_ ?_ hupper_lim
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L₂ hL₂
    rw [ballotTailIntegral_eq]
    have hL₂_pos : 0 < L₂ := lt_trans zero_lt_one hL₂
    have hy₀_pos : 0 < a * Real.sqrt (L₂ * Real.log L₂) :=
      mul_pos ha_pos (Real.sqrt_pos.mpr (mul_pos hL₂_pos (Real.log_pos hL₂)))
    exact setIntegral_nonneg measurableSet_Ioi fun y hy => by
      have : 0 < y := lt_trans hy₀_pos hy; positivity
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L₂ hL₂
    exact ballotTailIntegral_upper hL₂ ha_pos

/-- For every `0 < a < 1 / √2`, `ballotTailIntegral L₂ (a √(L₂ log L₂)) → +∞` as `L₂ → ∞`. -/
theorem ballotTailIntegral_tendsto_atTop_of_lt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / Real.sqrt 2) :
    Tendsto (fun L₂ : ℝ => ballotTailIntegral L₂ (a * Real.sqrt (L₂ * Real.log L₂))) atTop atTop := by
  have hpos_exp : 0 < (1 / 2 : ℝ) - a ^ 2 := by
    have h1 : a ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
      sq_lt_sq' (by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]) ha1
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
  have hconst_pos : 0 < (1 - Real.exp (-1)) / (4 * a ^ 2) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    positivity
  have hquot : Tendsto (fun L₂ : ℝ => Real.log L₂ / L₂ ^ ((1 / 2 : ℝ) - a ^ 2)) atTop (𝓝 0) :=
    isLittleO_log_rpow_atTop hpos_exp |>.tendsto_div_nhds_zero
  have hinv_top : Tendsto (fun L₂ : ℝ => L₂ ^ ((1 / 2 : ℝ) - a ^ 2) / Real.log L₂) atTop atTop := by
    have hpos_ev : ∀ᶠ L₂ : ℝ in atTop, 0 < Real.log L₂ / L₂ ^ ((1 / 2 : ℝ) - a ^ 2) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with L₂ hL₂
      exact div_pos (Real.log_pos hL₂) (Real.rpow_pos_of_pos (lt_trans zero_lt_one hL₂) _)
    have h1 := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hquot hpos_ev)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L₂ _
    simp [inv_div]
  have hlb_top : Tendsto (fun L₂ : ℝ =>
      ((1 - Real.exp (-1)) / (4 * a ^ 2)) * (1 / Real.log L₂) * L₂ ^ ((1 / 2 : ℝ) - a ^ 2)) atTop atTop := by
    refine (hinv_top.const_mul_atTop hconst_pos).congr fun L₂ => by ring
  refine tendsto_atTop_mono' atTop ?_ hlb_top
  filter_upwards [eventually_gt_atTop (max 1 (Real.exp (1 / a ^ 2)))] with L₂ hL₂
  have hL₂_gt1 : 1 < L₂ := lt_of_le_of_lt (le_max_left _ _) hL₂
  have hL₂_exp : Real.exp (1 / a ^ 2) < L₂ := lt_of_le_of_lt (le_max_right _ _) hL₂
  have hreg : 1 ≤ a ^ 2 * Real.log L₂ := by
    have hlog_gt : 1 / a ^ 2 < Real.log L₂ := by
      rw [← Real.log_exp (1 / a ^ 2)]
      exact Real.log_lt_log (Real.exp_pos _) hL₂_exp
    have h2 : a ^ 2 * (1 / a ^ 2) < a ^ 2 * Real.log L₂ :=
      mul_lt_mul_of_pos_left hlog_gt (by positivity)
    have h1 : a ^ 2 * (1 / a ^ 2) = 1 := by field_simp [ha0.ne']
    linarith
  exact ballotTailIntegral_lower hL₂_gt1 ha0 hreg

/-- **Discrete-Bin Ballot Summation Bound (for `785-2B2` transfer):**
For `K > 0` and integer threshold `N₀ ≥ 1`, summing over integer bins `n = N₀ + m`:
`∑_{m=0}^∞ (√K / n) exp(-2 n - n² / K) * exp(2 (n + 1)) ≤ e² * ((√K / N₀) exp(-N₀² / K) + ballotTailIntegral K N₀)`. -/
theorem discrete_ballot_bin_sum_bound {K : ℝ} (hK : 0 < K) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    Summable (fun m : ℕ =>
      (Real.sqrt K / ((N₀ + m : ℕ) : ℝ)) *
        Real.exp (-2 * ((N₀ + m : ℕ) : ℝ) - ((N₀ + m : ℕ) : ℝ) ^ 2 / K) *
        Real.exp (2 * (((N₀ + m : ℕ) : ℝ) + 1)))
    ∧ (∑' m : ℕ,
        (Real.sqrt K / ((N₀ + m : ℕ) : ℝ)) *
          Real.exp (-2 * ((N₀ + m : ℕ) : ℝ) - ((N₀ + m : ℕ) : ℝ) ^ 2 / K) *
          Real.exp (2 * (((N₀ + m : ℕ) : ℝ) + 1))) ≤
      Real.exp 2 * ((Real.sqrt K / (N₀ : ℝ)) * Real.exp (-(N₀ : ℝ) ^ 2 / K) +
        ballotTailIntegral K (N₀ : ℝ)) := by
  set f : ℝ → ℝ := fun y => (Real.sqrt K / y) * Real.exp (-y ^ 2 / K)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_eq : ∀ m : ℕ,
      (Real.sqrt K / ((N₀ + m : ℕ) : ℝ)) *
        Real.exp (-2 * ((N₀ + m : ℕ) : ℝ) - ((N₀ + m : ℕ) : ℝ) ^ 2 / K) *
        Real.exp (2 * (((N₀ + m : ℕ) : ℝ) + 1)) =
      Real.exp 2 * f ((N₀ + m : ℕ) : ℝ) := by
    intro m; dsimp [f]
    have hexp : Real.exp (-2 * ((N₀ + m : ℕ) : ℝ) - ((N₀ + m : ℕ) : ℝ) ^ 2 / K) *
        Real.exp (2 * (((N₀ + m : ℕ) : ℝ) + 1)) =
        Real.exp 2 * Real.exp (-((N₀ + m : ℕ) : ℝ) ^ 2 / K) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (Real.sqrt K / ((N₀ + m : ℕ) : ℝ)) *
          Real.exp (-2 * ((N₀ + m : ℕ) : ℝ) - ((N₀ + m : ℕ) : ℝ) ^ 2 / K) *
          Real.exp (2 * (((N₀ + m : ℕ) : ℝ) + 1))
        = (Real.sqrt K / ((N₀ + m : ℕ) : ℝ)) *
          (Real.exp (-2 * ((N₀ + m : ℕ) : ℝ) - ((N₀ + m : ℕ) : ℝ) ^ 2 / K) *
            Real.exp (2 * (((N₀ + m : ℕ) : ℝ) + 1))) := by ring
      _ = Real.exp 2 * ((Real.sqrt K / ((N₀ + m : ℕ) : ℝ)) *
          Real.exp (-((N₀ + m : ℕ) : ℝ) ^ 2 / K)) := by rw [hexp]; ring
  have hf_anti : AntitoneOn f (Ioi 0) := by
    intro x hx y hy hxy
    dsimp [f]
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have h1 : Real.sqrt K / y ≤ Real.sqrt K / x := by gcongr
    have h2 : Real.exp (-y ^ 2 / K) ≤ Real.exp (-x ^ 2 / K) := by
      apply Real.exp_le_exp.mpr
      have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
      rw [neg_div, neg_div, neg_le_neg_iff]; gcongr
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have hstep : ∀ k : ℕ, f ((N₀ + k + 1 : ℕ) : ℝ) ≤
      ∫ y in Ioc (((N₀ + k : ℕ) : ℝ)) (((N₀ + k + 1 : ℕ) : ℝ)), f y := by
    intro k
    have hle : ∀ y ∈ Ioc (((N₀ + k : ℕ) : ℝ)) (((N₀ + k + 1 : ℕ) : ℝ)),
        f ((N₀ + k + 1 : ℕ) : ℝ) ≤ f y := by
      intro y hy
      have hpos1 : (0 : ℝ) < ((N₀ + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N₀ + k)
      have hpos2 : (0 : ℝ) < ((N₀ + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N₀ + k + 1)
      have hy0 : (0 : ℝ) < y := lt_trans hpos1 hy.1
      exact hf_anti hy0 hpos2 hy.2
    have hint : IntegrableOn f (Ioc (((N₀ + k : ℕ) : ℝ)) (((N₀ + k + 1 : ℕ) : ℝ))) :=
      (integrableOn_ballotTail hK hN₀_pos).mono_set (fun y hy =>
        lt_of_le_of_lt (by exact_mod_cast (Nat.le_add_right N₀ k) : (N₀ : ℝ) ≤ ((N₀ + k : ℕ) : ℝ)) hy.1)
    have hm := setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Ioc hle
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by push_cast; linarith)] at hm
    have hlen : (((N₀ + k + 1 : ℕ) : ℝ) - ((N₀ + k : ℕ) : ℝ)) = 1 := by push_cast; ring
    rw [hlen, one_smul] at hm
    exact hm
  have hpart : ∀ M : ℕ, ∑ m ∈ Finset.range (M + 1), f ((N₀ + m : ℕ) : ℝ) ≤
      f (N₀ : ℝ) + ballotTailIntegral K (N₀ : ℝ) := by
    intro M
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    refine add_le_add le_rfl ?_
    have hsum_int : ∑ k ∈ Finset.range M, f ((N₀ + (k + 1) : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range M, ∫ y in Ioc (((N₀ + k : ℕ) : ℝ)) (((N₀ + k + 1 : ℕ) : ℝ)), f y :=
      Finset.sum_le_sum fun k _ => by
        have heq : N₀ + (k + 1) = N₀ + k + 1 := by omega
        rw [heq]; exact hstep k
    have htele : ∑ k ∈ Finset.range M, ∫ y in Ioc (((N₀ + k : ℕ) : ℝ)) (((N₀ + k + 1 : ℕ) : ℝ)), f y =
        ∫ y in Ioc (N₀ : ℝ) (((N₀ + M : ℕ) : ℝ)), f y := by
      clear hsum_int
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have hunion : Ioc (N₀ : ℝ) (((N₀ + M : ℕ) : ℝ)) ∪
            Ioc (((N₀ + M : ℕ) : ℝ)) (((N₀ + M + 1 : ℕ) : ℝ)) =
            Ioc (N₀ : ℝ) (((N₀ + (M + 1) : ℕ) : ℝ)) := by
          have h1 : (N₀ : ℝ) ≤ ((N₀ + M : ℕ) : ℝ) := by push_cast; linarith
          have h2 : ((N₀ + M : ℕ) : ℝ) ≤ ((N₀ + M + 1 : ℕ) : ℝ) := by push_cast; linarith
          have h3 : ((N₀ + M + 1 : ℕ) : ℝ) = ((N₀ + (M + 1) : ℕ) : ℝ) := by push_cast; ring
          rw [h3]; exact Set.Ioc_union_Ioc_eq_Ioc h1 (by linarith)
        have hdisj : Disjoint (Ioc (N₀ : ℝ) (((N₀ + M : ℕ) : ℝ)))
            (Ioc (((N₀ + M : ℕ) : ℝ)) (((N₀ + M + 1 : ℕ) : ℝ))) :=
          Set.Ioc_disjoint_Ioc_of_le le_rfl
        have hint1 : IntegrableOn f (Ioc (N₀ : ℝ) (((N₀ + M : ℕ) : ℝ))) :=
          (integrableOn_ballotTail hK hN₀_pos).mono_set (fun _ hy => hy.1)
        have hint2 : IntegrableOn f (Ioc (((N₀ + M : ℕ) : ℝ)) (((N₀ + M + 1 : ℕ) : ℝ))) :=
          (integrableOn_ballotTail hK hN₀_pos).mono_set (fun y hy =>
            lt_of_le_of_lt (by exact_mod_cast (Nat.le_add_right N₀ M) : (N₀ : ℝ) ≤ ((N₀ + M : ℕ) : ℝ)) hy.1)
        rw [← setIntegral_union hdisj measurableSet_Ioc hint1 hint2, hunion]
    refine le_trans hsum_int ?_
    rw [htele, ballotTailIntegral_eq]
    exact setIntegral_mono_set (integrableOn_ballotTail hK hN₀_pos)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => by
        dsimp [f]; have : 0 < y := lt_trans hN₀_pos hy; positivity)
      (Eventually.of_forall fun _ hy => hy.1)
  have hsumm_f : Summable (fun m : ℕ => f ((N₀ + m : ℕ) : ℝ)) := by
    refine summable_of_sum_range_le (fun m => by dsimp [f]; positivity) (c := f (N₀ : ℝ) + ballotTailIntegral K (N₀ : ℝ)) fun M => ?_
    rcases M with _ | M
    · simp only [Finset.sum_range_zero]
      rw [ballotTailIntegral_eq]
      have h1 : 0 ≤ f (N₀ : ℝ) := by dsimp [f]; positivity
      have h2 : 0 ≤ ∫ y in Ioi (N₀ : ℝ), f y := setIntegral_nonneg measurableSet_Ioi fun y hy => by
        dsimp [f]; have : 0 < y := lt_trans hN₀_pos hy; positivity
      linarith
    · exact hpart M
  have htsum_f : ∑' m : ℕ, f ((N₀ + m : ℕ) : ℝ) ≤ f (N₀ : ℝ) + ballotTailIntegral K (N₀ : ℝ) := by
    refine hsumm_f.tsum_le_of_sum_range_le fun M => ?_
    rcases M with _ | M
    · simp only [Finset.sum_range_zero]
      rw [ballotTailIntegral_eq]
      have h1 : 0 ≤ f (N₀ : ℝ) := by dsimp [f]; positivity
      have h2 : 0 ≤ ∫ y in Ioi (N₀ : ℝ), f y := setIntegral_nonneg measurableSet_Ioi fun y hy => by
        dsimp [f]; have : 0 < y := lt_trans hN₀_pos hy; positivity
      linarith
    · exact hpart M
  simp_rw [hf_eq]
  exact ⟨hsumm_f.mul_left _, by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left htsum_f (Real.exp_pos _).le⟩

/-- **Sharp `√2 √(L₂ L₃)` Omniscient `B1-r3` Closure:**
For ANY `c > √2` and constants `C_bulk, C_tail ≥ 0`, choosing the split level
`a = (c + √2) / 4 ∈ (1 / √2, c / 2)` makes BOTH the bulk `{M ≤ y₀}` contribution
`C_bulk exp(-c √(L₂ L₃)) exp(2 y₀)` AND the tail `{M > y₀}` ballot integral vanish as `L₂ → ∞`. -/
theorem b1r3_sqrt2_energy_closure {c : ℝ} (hc : Real.sqrt 2 < c) (C_bulk C_tail : ℝ) :
    let a : ℝ := (c + Real.sqrt 2) / 4
    1 / Real.sqrt 2 < a
    ∧ 2 * a < c
    ∧ Tendsto (fun L₂ : ℝ =>
        C_bulk * Real.exp (-c * Real.sqrt (L₂ * Real.log L₂)) *
          Real.exp (2 * (a * Real.sqrt (L₂ * Real.log L₂)))) atTop (𝓝 0)
    ∧ Tendsto (fun L₂ : ℝ =>
        C_tail * ballotTailIntegral L₂ (a * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0) := by
  intro a
  have h1rt2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have ha_gt : 1 / Real.sqrt 2 < a := by dsimp [a]; linarith
  have h2a_lt : 2 * a < c := by dsimp [a]; linarith
  have hbulk : Tendsto (fun L₂ : ℝ =>
      C_bulk * Real.exp (-c * Real.sqrt (L₂ * Real.log L₂)) *
        Real.exp (2 * (a * Real.sqrt (L₂ * Real.log L₂)))) atTop (𝓝 0) := by
    have heq : (fun L₂ : ℝ =>
        C_bulk * Real.exp (-c * Real.sqrt (L₂ * Real.log L₂)) *
          Real.exp (2 * (a * Real.sqrt (L₂ * Real.log L₂)))) =
        fun L₂ => C_bulk * Real.exp (-(c - 2 * a) * Real.sqrt (L₂ * Real.log L₂)) := by
      ext L₂; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq]
    have hprod : Tendsto (fun L₂ : ℝ => L₂ * Real.log L₂) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
    have hrt : Tendsto (fun L₂ : ℝ => Real.sqrt (L₂ * Real.log L₂)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b => ⟨max 0 b ^ 2, fun x hx =>
        le_trans (le_max_right 0 b) (Real.le_sqrt_of_sq_le hx)⟩).comp hprod
    have harg : Tendsto (fun L₂ : ℝ => -(c - 2 * a) * Real.sqrt (L₂ * Real.log L₂)) atTop atBot := by
      have hpos : 0 < c - 2 * a := by linarith
      refine (tendsto_neg_atTop_atBot.comp (hrt.const_mul_atTop hpos)).congr fun L₂ => ?_
      simp; ring
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul C_bulk
  have htail : Tendsto (fun L₂ : ℝ =>
      C_tail * ballotTailIntegral L₂ (a * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0) := by
    simpa using (ballotTailIntegral_tendsto_zero_of_gt ha_gt).const_mul C_tail
  exact ⟨ha_gt, h2a_lt, hbulk, htail⟩

/-- **Exact 4-Tier `B1-r3` Constant Ladder (`LP11–LP15`):**
`4 → 2√2 → 2 → √2` with exact squared values `(16, 8, 4, 2)`, consecutive squared ratios `2`,
total squared ratio `8`, exact `50%` cut vs `2√2`, and `> 64%` cut vs `4`. -/
theorem b1r3_four_tier_ladder :
    (4 : ℝ) ^ 2 = 16
    ∧ (2 * Real.sqrt 2) ^ 2 = 8
    ∧ (2 : ℝ) ^ 2 = 4
    ∧ (Real.sqrt 2) ^ 2 = 2
    ∧ 1 - Real.sqrt 2 / (2 * Real.sqrt 2) = 1 / 2
    ∧ (64 / 100 : ℝ) < 1 - Real.sqrt 2 / 4 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_lt : Real.sqrt 2 < 144 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by norm_num, by rw [mul_pow, hsq2]; norm_num, by norm_num, hsq2, ?_, ?_⟩
  · field_simp [hrt2_pos.ne']; ring
  · linarith

/-- Concrete non-vacuity witness for `BallotIntegration`: at `c = 3/2 > √2`, both bulk and tail
energy vanish, and the 4-tier ladder holds with `ballotTailIntegral` upper bound at `a = 1, L₂ = e²`. -/
example :
    (1 / Real.sqrt 2 < ((3 / 2 : ℝ) + Real.sqrt 2) / 4)
    ∧ ballotTailIntegral (Real.exp 2) (1 * Real.sqrt (Real.exp 2 * Real.log (Real.exp 2))) ≤
        (1 / 4 : ℝ) * (Real.exp 2) ^ (-(1 / 2 : ℝ))
    ∧ (Real.sqrt 2) ^ 2 = 2 := by
  have hrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcl := b1r3_sqrt2_energy_closure hrt2_lt 1 1
  have hup := ballotTailIntegral_upper (L₂ := Real.exp 2) (a := 1)
    (by have := Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 2 by norm_num); exact this) zero_lt_one
  rw [Real.log_exp] at hup
  have heq : (1 / (2 * (1 : ℝ) ^ 2)) * (1 / 2) * (Real.exp 2) ^ ((1 / 2 : ℝ) - 1 ^ 2) =
      (1 / 4 : ℝ) * (Real.exp 2) ^ (-(1 / 2 : ℝ)) := by norm_num
  rw [heq] at hup
  exact ⟨hcl.1, by simpa [Real.log_exp] using hup, b1r3_four_tier_ladder.2.2.2.1⟩

end BallotBessel.ProbEngine
