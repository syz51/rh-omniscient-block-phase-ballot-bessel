/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Barrier 1 Hard-Gap Closure — Golden-Ratio Unitarity & Global Weight Bounds (`T1_GoldenUnitarity`)

100% Mathlib-only proofs of the Tier-1 Carneiro–Chandee optimization and weight-unitarity theorems:
1. Unconstrained minimizer `lambda_star δ_gap = log ((1 + δ_gap) / (1 - δ_gap))`, strict convexity
   and strict global minimality of `C2 · δ_gap` on `(0, ∞)`.
2. Explicit rational bound `C2 (Real.log 3) (1 / 2) < 1` (`(3/2) log 3 - log 2 < 1`).
3. Exact golden-ratio unitarity threshold `lambda_unit = 2 log φ`, `δ_crit = 1 / √5`,
   `w'(0^+) = log(e^{-lambda_unit} / (1 - e^{-lambda_unit})^2) = 0`,
   `lambda_star δ_gap = lambda_unit ↔ δ_gap = δ_crit`, and the exact closed-form identity
   `C2 lambda_unit δ_gap = Real.log Real.goldenRatio / δ_gap`.
4. Pure-analytic global weight-unitarity (zero interval arithmetic):
   `Real.exp (A * u) * w_lambda (A + Real.log 3) u ≤ 1` for all `A ≥ 0`, `u ∈ (0, 1]`,
   and the upper branch `Real.exp (A * u) * w_lambda (A + lambda_unit) u ≤ 1` for all
   `A ≥ Real.log 3 - lambda_unit`, `u ∈ (0, 1]`.
-/

set_option autoImplicit false

open scoped BigOperators
open Filter Set

namespace HardGapBarrier1

noncomputable section

/-! ## 1. Unconstrained Minimizer `lambda_star` and Strict Convexity of `C2` -/

/-- Unconstrained minimizer `λ_*(δ_gap) = log((1 + δ_gap) / (1 - δ_gap))` of `C2 · δ_gap`. -/
def lambda_star (δ_gap : ℝ) : ℝ :=
  Real.log ((1 + δ_gap) / (1 - δ_gap))

lemma lambda_star_pos {δ_gap : ℝ} (h0 : 0 < δ_gap) (h1 : δ_gap < 1) :
    0 < lambda_star δ_gap := by
  unfold lambda_star
  apply Real.log_pos
  rw [one_lt_div (by linarith)]
  linarith

lemma exp_neg_lt_one {lam : ℝ} (hlam : 0 < lam) : Real.exp (-lam) < 1 := by
  rw [Real.exp_lt_one_iff]
  linarith

lemma one_sub_exp_neg_pos {lam : ℝ} (hlam : 0 < lam) : 0 < 1 - Real.exp (-lam) :=
  sub_pos.mpr (exp_neg_lt_one hlam)

lemma hasDerivAt_C2 {lam : ℝ} (δ_gap : ℝ) (hlam : 0 < lam) :
    HasDerivAt (fun x => C2 x δ_gap) (κ δ_gap - (Real.exp lam - 1)⁻¹) lam := by
  have hpos : 0 < 1 - Real.exp (-lam) := one_sub_exp_neg_pos hlam
  have h1 : HasDerivAt (fun x => κ δ_gap * x) (κ δ_gap) lam := by
    simpa using (hasDerivAt_id lam).const_mul (κ δ_gap)
  have h2 : HasDerivAt (fun x => 1 - Real.exp (-x)) (Real.exp (-lam)) lam := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) lam := (hasDerivAt_id lam).neg
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-lam) * (-1)) lam :=
      hneg.exp
    simpa using hexp.const_sub (1 : ℝ)
  have h3 : HasDerivAt (fun x => Real.log (1 - Real.exp (-x)))
      (Real.exp (-lam) / (1 - Real.exp (-lam))) lam :=
    h2.log hpos.ne'
  have hEq : (fun x => C2 x δ_gap) =ᶠ[nhds lam]
      (fun x => κ δ_gap * x - Real.log (1 - Real.exp (-x))) := by
    filter_upwards [eventually_gt_nhds hlam] with x _
    unfold C2
    rw [one_div, Real.log_inv]
    ring
  have hsub : HasDerivAt (fun x => κ δ_gap * x - Real.log (1 - Real.exp (-x)))
      (κ δ_gap - Real.exp (-lam) / (1 - Real.exp (-lam))) lam := h1.sub h3
  have halg : Real.exp (-lam) / (1 - Real.exp (-lam)) = (Real.exp lam - 1)⁻¹ := by
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
    have hne : Real.exp lam - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hlam).ne'
    field_simp [hexp_pos.ne', hne]
  rw [halg] at hsub
  exact hsub.congr_of_eventuallyEq hEq

lemma deriv_C2_eq {lam : ℝ} (δ_gap : ℝ) (hlam : 0 < lam) :
    deriv (fun x => C2 x δ_gap) lam = κ δ_gap - (Real.exp lam - 1)⁻¹ :=
  (hasDerivAt_C2 δ_gap hlam).deriv

/-- First-order criticality: `deriv (fun lam => C2 lam δ_gap) (lambda_star δ_gap) = 0`. -/
theorem deriv_C2_at_lambda_star {δ_gap : ℝ} (h0 : 0 < δ_gap) (h1 : δ_gap < 1) :
    deriv (fun lam => C2 lam δ_gap) (lambda_star δ_gap) = 0 := by
  have hpos := lambda_star_pos h0 h1
  rw [deriv_C2_eq δ_gap hpos, lambda_star, Real.exp_log (div_pos (by linarith) (by linarith))]
  unfold κ
  have h1m : 1 - δ_gap ≠ 0 := by linarith
  have hd : δ_gap ≠ 0 := h0.ne'
  field_simp [h1m, hd]
  ring

lemma hasDerivAt_deriv_C2 {lam : ℝ} (δ_gap : ℝ) (hlam : 0 < lam) :
    HasDerivAt (deriv (fun x => C2 x δ_gap)) (Real.exp lam / (Real.exp lam - 1) ^ 2) lam := by
  have hEq : deriv (fun x => C2 x δ_gap) =ᶠ[nhds lam]
      (fun x => κ δ_gap - (Real.exp x - 1)⁻¹) := by
    filter_upwards [eventually_gt_nhds hlam] with x hx
    exact deriv_C2_eq δ_gap hx
  have hne : Real.exp lam - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hlam).ne'
  have hsub : HasDerivAt (fun x => Real.exp x - 1) (Real.exp lam) lam :=
    (Real.hasDerivAt_exp lam).sub_const (1 : ℝ)
  have hinv : HasDerivAt (fun x => (Real.exp x - 1)⁻¹)
      (-(Real.exp lam) / (Real.exp lam - 1) ^ 2) lam := hsub.inv hne
  have htot : HasDerivAt (fun x => κ δ_gap - (Real.exp x - 1)⁻¹)
      (Real.exp lam / (Real.exp lam - 1) ^ 2) lam := by
    convert hinv.const_sub (κ δ_gap) using 1
    ring
  exact htot.congr_of_eventuallyEq hEq

/-- `C2 · δ_gap` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_C2 (δ_gap : ℝ) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun lam => C2 lam δ_gap) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi (0 : ℝ))
  · intro x hx
    exact (hasDerivAt_C2 δ_gap hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    change 0 < deriv (deriv (fun lam => C2 lam δ_gap)) x
    rw [(hasDerivAt_deriv_C2 δ_gap hx).deriv]
    have hpos : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
    positivity

/-- `lambda_star δ_gap` is the unique strict global minimizer of `C2 · δ_gap` on `(0, ∞)`. -/
theorem C2_lambda_star_lt {δ_gap lam : ℝ} (h0 : 0 < δ_gap) (h1 : δ_gap < 1)
    (hlam : 0 < lam) (hne : lam ≠ lambda_star δ_gap) :
    C2 (lambda_star δ_gap) δ_gap < C2 lam δ_gap := by
  have hls := lambda_star_pos h0 h1
  have hcont : ContinuousOn (fun x => C2 x δ_gap) (Set.Ioi 0) :=
    fun x hx => (hasDerivAt_C2 δ_gap hx).continuousAt.continuousWithinAt
  have hderiv_mono : StrictMonoOn (deriv (fun x => C2 x δ_gap)) (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro x hx
      exact (hasDerivAt_deriv_C2 δ_gap hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_deriv_C2 δ_gap hx).deriv]
      have hpos : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
      positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn (fun x => C2 x δ_gap) (Set.Ioc 0 (lambda_star δ_gap)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioc 0 (lambda_star δ_gap))
      · exact hcont.mono Set.Ioc_subset_Ioi_self
      · intro x hx
        rw [interior_Ioc] at hx
        rw [← deriv_C2_at_lambda_star h0 h1]
        exact hderiv_mono hx.1 hls hx.2
    exact hanti ⟨hlam, hlt.le⟩ ⟨hls, le_rfl⟩ hlt
  · have hmono : StrictMonoOn (fun x => C2 x δ_gap) (Set.Ici (lambda_star δ_gap)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici (lambda_star δ_gap))
      · exact hcont.mono (fun x hx => lt_of_lt_of_le hls hx)
      · intro x hx
        rw [interior_Ici] at hx
        rw [← deriv_C2_at_lambda_star h0 h1]
        exact hderiv_mono hls (lt_trans hls hx) hx
    exact hmono (Set.mem_Ici.mpr le_rfl) hgt.le hgt

theorem C2_lambda_star_le {δ_gap lam : ℝ} (h0 : 0 < δ_gap) (h1 : δ_gap < 1) (hlam : 0 < lam) :
    C2 (lambda_star δ_gap) δ_gap ≤ C2 lam δ_gap := by
  by_cases h : lam = lambda_star δ_gap
  · subst h; exact le_rfl
  · exact (C2_lambda_star_lt h0 h1 hlam h).le

/-! ## 2. Exact Value & Strict Bound at `λ = log 3, δ_gap = 1 / 2` -/

lemma C2_log3_half_eq : C2 (Real.log 3) (1 / 2) = (3 / 2) * Real.log 3 - Real.log 2 := by
  unfold C2 κ
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hfrac : (1 : ℝ) / (1 - (3 : ℝ)⁻¹) = 3 / 2 := by norm_num
  rw [hfrac, Real.log_div (by norm_num) (by norm_num)]
  ring

/-- `C2 (Real.log 3) (1 / 2) = (3/2) log 3 - log 2 < 1` (since `27 / 4 = 6.75 < 2.7^2 < e^2`). -/
theorem C2_log3_half_lt_one : C2 (Real.log 3) (1 / 2) < 1 := by
  rw [C2_log3_half_eq]
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (27 / 4 : ℝ) < Real.exp 2 := by
    have hsq : (2.7 : ℝ) * 2.7 < Real.exp 1 * Real.exp 1 :=
      mul_lt_mul'' he1 he1 (by norm_num) (by norm_num)
    rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at hsq
    linarith
  have hlog : Real.log (27 / 4) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact he2
  have hlog_eq : Real.log (27 / 4) = 3 * Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h27 : (27 : ℝ) = 3 ^ (3 : ℕ) := by norm_num
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h27, h4, Real.log_pow, Real.log_pow]
    push_cast
    ring
  linarith

/-! ## 3. Exact Golden-Ratio Unitarity Threshold `lambda_unit = 2 log φ` -/

/-- Exact golden-ratio weight-unitarity threshold `lambda_unit = 2 log φ`. -/
def lambda_unit : ℝ :=
  2 * Real.log Real.goldenRatio

/-- Exact critical gap density `δ_crit = 1 / √5` where `λ_*(δ_crit) = 2 log φ`. -/
def δ_crit : ℝ :=
  1 / Real.sqrt 5

lemma lambda_unit_pos : 0 < lambda_unit := by
  unfold lambda_unit
  have hφ : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have := Real.log_pos hφ
  linarith

lemma exp_neg_lambda_unit : Real.exp (-lambda_unit) = 1 / Real.goldenRatio ^ 2 := by
  unfold lambda_unit
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  rw [Real.exp_neg, show (2 : ℝ) * Real.log Real.goldenRatio =
      Real.log (Real.goldenRatio ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
    Real.exp_log (pow_pos hφ 2), one_div]

lemma one_sub_exp_neg_lambda_unit : 1 - Real.exp (-lambda_unit) = 1 / Real.goldenRatio := by
  rw [exp_neg_lambda_unit]
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h1 : (1 : ℝ) - 1 / Real.goldenRatio ^ 2 = (Real.goldenRatio ^ 2 - 1) / Real.goldenRatio ^ 2 := by
    rw [sub_div, div_self (pow_ne_zero 2 hφ)]
  rw [h1, show Real.goldenRatio ^ 2 - 1 = Real.goldenRatio by linarith, sq,
    div_mul_eq_div_div, div_self hφ]

/-- Vanishing right-derivative of `w_λ` at `u = 0^+` at the golden-ratio threshold:
`log(e^{-lambda_unit} / (1 - e^{-lambda_unit})²) = 0`. -/
theorem w_deriv_zero_at_lambda_unit :
    Real.log (Real.exp (-lambda_unit) / (1 - Real.exp (-lambda_unit)) ^ 2) = 0 := by
  rw [one_sub_exp_neg_lambda_unit, exp_neg_lambda_unit]
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  have h1 : (1 / Real.goldenRatio ^ 2) / (1 / Real.goldenRatio) ^ 2 = 1 := by
    rw [one_div_pow, div_self (one_div_ne_zero (pow_ne_zero 2 hφ))]
  rw [h1, Real.log_one]

/-- Exact crossing identity: `λ_*(δ_gap) = lambda_unit ↔ δ_gap = 1 / √5`. -/
theorem lambda_star_eq_lambda_unit_iff_delta_crit {δ_gap : ℝ} (h0 : 0 < δ_gap) (h1 : δ_gap < 1) :
    lambda_star δ_gap = lambda_unit ↔ δ_gap = δ_crit := by
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ2 : Real.exp lambda_unit = Real.goldenRatio ^ 2 := by
    unfold lambda_unit
    rw [show (2 : ℝ) * Real.log Real.goldenRatio =
        Real.log (Real.goldenRatio ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hφpos 2)]
  have hdiv_pos : 0 < (1 + δ_gap) / (1 - δ_gap) := div_pos (by linarith) (by linarith)
  have hiff : lambda_star δ_gap = lambda_unit ↔ (1 + δ_gap) / (1 - δ_gap) = Real.goldenRatio ^ 2 := by
    constructor
    · intro h
      have := congrArg Real.exp h
      rw [lambda_star, Real.exp_log hdiv_pos, hφ2] at this
      exact this
    · intro h
      apply Real.exp_injective
      rw [lambda_star, Real.exp_log hdiv_pos, hφ2, h]
  rw [hiff, div_eq_iff (by linarith : 1 - δ_gap ≠ 0)]
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hφdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  have hlin : (1 + Real.goldenRatio ^ 2) * δ_gap = Real.goldenRatio ^ 2 - 1 ↔
      1 + δ_gap = Real.goldenRatio ^ 2 * (1 - δ_gap) := by
    constructor <;> intro h <;> linarith
  rw [← hlin, hsq]
  have hfac : 1 + (Real.goldenRatio + 1) = Real.sqrt 5 * Real.goldenRatio := by
    rw [hφdef]
    nlinarith [hsqrt5_sq]
  rw [hfac, show Real.goldenRatio + 1 - 1 = Real.goldenRatio by ring]
  unfold δ_crit
  constructor
  · intro h
    have hmul : Real.sqrt 5 * δ_gap = 1 := by
      have : Real.sqrt 5 * Real.goldenRatio * δ_gap = Real.goldenRatio := h
      have : Real.goldenRatio * (Real.sqrt 5 * δ_gap) = Real.goldenRatio * 1 := by linarith
      exact mul_left_cancel₀ hφpos.ne' this
    rw [eq_div_iff hsqrt5_pos.ne']
    linarith
  · intro h
    rw [h]
    field_simp [hsqrt5_pos.ne']

/-- Exact closed-form constant at the golden-ratio threshold:
`C₂(2 log φ; δ_gap) = log φ / δ_gap` for every `δ_gap > 0`. -/
theorem C2_at_lambda_unit {δ_gap : ℝ} (hδ : 0 < δ_gap) :
    C2 lambda_unit δ_gap = Real.log Real.goldenRatio / δ_gap := by
  unfold C2 κ
  rw [one_sub_exp_neg_lambda_unit, one_div_one_div, lambda_unit]
  field_simp [hδ.ne']
  ring

/-! ## 4. Pure-Analytic Global Weight-Unitarity (`λ = log 3` & Upper Golden Branch) -/

lemma w_lambda_term_nonneg {lam u : ℝ} (hlam : 0 < lam) (hu0 : 0 < u) (hu1 : u ≤ 1) (j : ℕ) :
    0 ≤ w_lambda_term lam u j := by
  unfold w_lambda_term
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hexp1 : 0 < Real.exp (-(lam * (j : ℝ))) := Real.exp_pos _
  have hden1 : 0 < u + (j : ℝ) := by positivity
  have hden2 : 0 < (j : ℝ) + 2 - u := by linarith
  have hle_den : u + (j : ℝ) ≤ (j : ℝ) + 2 - u := by linarith
  have hexp2 : Real.exp (-(2 * lam * (1 - u))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hfrac : Real.exp (-(2 * lam * (1 - u))) / ((j : ℝ) + 2 - u) ≤ 1 / (u + (j : ℝ)) := by
    calc
      Real.exp (-(2 * lam * (1 - u))) / ((j : ℝ) + 2 - u)
          ≤ 1 / ((j : ℝ) + 2 - u) := div_le_div_of_nonneg_right hexp2 hden2.le
      _ ≤ 1 / (u + (j : ℝ)) := one_div_le_one_div_of_le hden1 hle_den
  exact mul_nonneg (mul_nonneg hj1.le hexp1.le) (sub_nonneg.mpr hfrac)

lemma w_lambda_term_le_pos_part {lam u : ℝ} (hu1 : u ≤ 1) (j : ℕ) :
    w_lambda_term lam u j ≤ ((j : ℝ) + 1) / (u + (j : ℝ)) * Real.exp (-lam) ^ j := by
  unfold w_lambda_term
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hexp1 : 0 < Real.exp (-(lam * (j : ℝ))) := Real.exp_pos _
  have hden2 : 0 < (j : ℝ) + 2 - u := by linarith
  have hsub : 1 / (u + (j : ℝ)) - Real.exp (-(2 * lam * (1 - u))) / ((j : ℝ) + 2 - u) ≤
      1 / (u + (j : ℝ)) := by
    have : 0 ≤ Real.exp (-(2 * lam * (1 - u))) / ((j : ℝ) + 2 - u) :=
      div_nonneg (Real.exp_pos _).le hden2.le
    linarith
  have hpow : Real.exp (-(lam * (j : ℝ))) = Real.exp (-lam) ^ j := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hpow]
  calc
    ((j : ℝ) + 1) * Real.exp (-(lam * (j : ℝ))) *
        (1 / (u + (j : ℝ)) - Real.exp (-(2 * lam * (1 - u))) / ((j : ℝ) + 2 - u))
        ≤ ((j : ℝ) + 1) * Real.exp (-(lam * (j : ℝ))) * (1 / (u + (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hsub (mul_nonneg hj1.le hexp1.le)
    _ = ((j : ℝ) + 1) / (u + (j : ℝ)) * Real.exp (-(lam * (j : ℝ))) := by ring

lemma summable_w_lambda_term {lam u : ℝ} (hlam : 0 < lam) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Summable (w_lambda_term lam u) := by
  set q : ℝ := Real.exp (-lam)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := exp_neg_lt_one hlam
  have hdom : Summable (fun j : ℕ => (max (1 / u) 2) * q ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  refine Summable.of_nonneg_of_le (w_lambda_term_nonneg hlam hu0 hu1) ?_ hdom
  intro j
  refine le_trans (w_lambda_term_le_pos_part hu1 j) ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 j)
  cases j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, add_zero]
    exact le_max_left _ _
  | succ k =>
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnum : ((k.succ : ℝ) + 1) / (u + (k.succ : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith
    exact le_trans hnum (le_max_right _ _)

/-- Nonnegativity of the Carneiro–Chandee weight `w_λ(u) ≥ 0` on `λ > 0, u ∈ (0, 1]`. -/
theorem w_lambda_nonneg {lam u : ℝ} (hlam : 0 < lam) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ w_lambda lam u := by
  unfold w_lambda
  have hsum : 0 ≤ ∑' j : ℕ, w_lambda_term lam u j :=
    tsum_nonneg (w_lambda_term_nonneg hlam hu0 hu1)
  positivity

/-- Core pure-analytic tail bound for `lam ≥ log 3`:
`u * ∑' j, w_lambda_term lam u j ≤ 1 + (1/2 + log(3/2)) * u`. -/
lemma u_mul_tsum_w_lambda_term_le {lam u : ℝ} (hlam3 : Real.log 3 ≤ lam)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u * (∑' j : ℕ, w_lambda_term lam u j) ≤ 1 + (1 / 2 + Real.log (3 / 2)) * u := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlam : 0 < lam := lt_of_lt_of_le hlog3_pos hlam3
  set q : ℝ := Real.exp (-lam)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq3 : q ≤ 1 / 3 := by
    calc
      q = Real.exp (-lam) := rfl
      _ ≤ Real.exp (-Real.log 3) := Real.exp_le_exp.mpr (neg_le_neg hlam3)
      _ = 1 / 3 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), one_div]
  have hsumm := summable_w_lambda_term hlam hu0 hu1
  rw [hsumm.tsum_eq_zero_add]
  have h0 : w_lambda_term lam u 0 ≤ 1 / u := by
    simpa using w_lambda_term_le_pos_part (lam := lam) hu1 0
  have hgeo : HasSum (fun k : ℕ => (1 / 3 : ℝ) ^ (k + 1)) (1 / 2) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1)).mul_left (1 / 3 : ℝ)
    convert h using 1
    · ext k; rw [pow_succ']
    · norm_num
  have hlogsum : HasSum (fun k : ℕ => (1 / 3 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) (Real.log (3 / 2)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 3 : ℝ)) (by norm_num)
    have hval : -Real.log (1 - (1 / 3 : ℝ)) = Real.log (3 / 2) := by
      rw [show (1 - (1 / 3 : ℝ)) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    rwa [hval] at h
  have hdom : HasSum (fun k : ℕ => (1 / 3 : ℝ) ^ (k + 1) + (1 / 3 : ℝ) ^ (k + 1) / ((k : ℝ) + 1))
      (1 / 2 + Real.log (3 / 2)) := hgeo.add hlogsum
  have htail : ∑' k : ℕ, w_lambda_term lam u (k + 1) ≤ 1 / 2 + Real.log (3 / 2) := by
    rw [← hdom.tsum_eq]
    refine Summable.tsum_le_tsum ?_ (hsumm.comp_injective Nat.succ_injective) hdom.summable
    intro k
    refine le_trans (w_lambda_term_le_pos_part hu1 (k + 1)) ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hqpow : q ^ (k + 1) ≤ (1 / 3 : ℝ) ^ (k + 1) := pow_le_pow_left₀ hq0 hq3 (k + 1)
    have hrat : (((k + 1 : ℕ) : ℝ) + 1) / (u + ((k + 1 : ℕ) : ℝ)) ≤ 1 + 1 / ((k : ℝ) + 1) := by
      have hden : (k : ℝ) + 1 ≤ u + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc
        (((k + 1 : ℕ) : ℝ) + 1) / (u + ((k + 1 : ℕ) : ℝ))
            ≤ (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) :=
              div_le_div_of_nonneg_left (by positivity) hk1 hden
        _ = 1 + 1 / ((k : ℝ) + 1) := by push_cast; field_simp [hk1.ne']
    calc
      (((k + 1 : ℕ) : ℝ) + 1) / (u + ((k + 1 : ℕ) : ℝ)) * q ^ (k + 1)
          ≤ (1 + 1 / ((k : ℝ) + 1)) * (1 / 3 : ℝ) ^ (k + 1) :=
            mul_le_mul hrat hqpow (pow_nonneg hq0 _) (by positivity)
      _ = (1 / 3 : ℝ) ^ (k + 1) + (1 / 3 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by ring
  have hsum_le : w_lambda_term lam u 0 + ∑' k : ℕ, w_lambda_term lam u (k + 1) ≤
      1 / u + (1 / 2 + Real.log (3 / 2)) := add_le_add h0 htail
  calc
    u * (w_lambda_term lam u 0 + ∑' k : ℕ, w_lambda_term lam u (k + 1))
        ≤ u * (1 / u + (1 / 2 + Real.log (3 / 2))) :=
          mul_le_mul_of_nonneg_left hsum_le hu0.le
    _ = 1 + (1 / 2 + Real.log (3 / 2)) * u := by field_simp [hu0.ne']

/-- Unified pure-analytic global weight-unitarity lemma: for any anchor `lam₀ ≥ 1/2 + log(3/2)`
and any shift `A` with `A + lam₀ ≥ log 3`, `e^{A u} w_{A + lam₀}(u) ≤ 1` for all `u ∈ (0, 1]`. -/
theorem exp_mul_w_lambda_le_one_of_ge_log3 {lam₀ A u : ℝ}
    (hanchor : 1 / 2 + Real.log (3 / 2) ≤ lam₀) (hsum3 : Real.log 3 ≤ A + lam₀)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.exp (A * u) * w_lambda (A + lam₀) u ≤ 1 := by
  unfold w_lambda
  have hmul : Real.exp (A * u) * (u * Real.exp (-((A + lam₀) * u)) *
      ∑' j : ℕ, w_lambda_term (A + lam₀) u j) =
      Real.exp (-(lam₀ * u)) * (u * ∑' j : ℕ, w_lambda_term (A + lam₀) u j) := by
    have hexp : Real.exp (A * u) * Real.exp (-((A + lam₀) * u)) = Real.exp (-(lam₀ * u)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (A * u) * (u * Real.exp (-((A + lam₀) * u)) *
          ∑' j : ℕ, w_lambda_term (A + lam₀) u j)
          = (Real.exp (A * u) * Real.exp (-((A + lam₀) * u))) *
              (u * ∑' j : ℕ, w_lambda_term (A + lam₀) u j) := by ring
      _ = Real.exp (-(lam₀ * u)) * (u * ∑' j : ℕ, w_lambda_term (A + lam₀) u j) := by rw [hexp]
  rw [hmul]
  have h1 := u_mul_tsum_w_lambda_term_le hsum3 hu0 hu1
  have h2 : 1 + (1 / 2 + Real.log (3 / 2)) * u ≤ Real.exp ((1 / 2 + Real.log (3 / 2)) * u) := by
    linarith [Real.add_one_le_exp ((1 / 2 + Real.log (3 / 2)) * u)]
  calc
    Real.exp (-(lam₀ * u)) * (u * ∑' j : ℕ, w_lambda_term (A + lam₀) u j)
        ≤ Real.exp (-(lam₀ * u)) * Real.exp ((1 / 2 + Real.log (3 / 2)) * u) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.exp_pos _).le
    _ = Real.exp ((1 / 2 + Real.log (3 / 2) - lam₀) * u) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith

/-- **Pure-Analytic Global Weight-Unitarity at `λ = log 3` (ZERO interval arithmetic):**
For every `A ≥ 0` and `u ∈ (0, 1]`, `e^{A u} w_{A + log 3}(u) ≤ 1`.
This closes Harper's `k²` prime-sum variance globally for ALL `δ_gap ∈ (0, 1/2]`. -/
theorem global_weight_unitarity_log3 {A u : ℝ} (hA : 0 ≤ A) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.exp (A * u) * w_lambda (A + Real.log 3) u ≤ 1 := by
  apply exp_mul_w_lambda_le_one_of_ge_log3 _ (by linarith) hu0 hu1
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9]

/-- Pure-analytic anchor inequality `1/2 + log(3/2) < 2 log φ = lambda_unit`. -/
lemma half_add_log_three_halves_lt_lambda_unit :
    1 / 2 + Real.log (3 / 2) < lambda_unit := by
  unfold lambda_unit
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsqrt5 : (21 / 10 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hφ2_gt : (3 / 2 : ℝ) * (17 / 10) < Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio_sq, show Real.goldenRatio = (1 + Real.sqrt 5) / 2 from rfl]
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
    have he1 : Real.exp 1 < (17 / 10 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (17 / 10 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      exact he1
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hprod : Real.exp (1 / 2 : ℝ) * (3 / 2) < Real.goldenRatio ^ 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog : Real.log (Real.exp (1 / 2 : ℝ) * (3 / 2)) < Real.log (Real.goldenRatio ^ (2 : ℕ)) :=
    Real.log_lt_log (by positivity) hprod
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Pure-Analytic Upper Branch of Golden-Ratio Weight-Unitarity:**
For all `A ≥ log 3 - 2 log φ` and `u ∈ (0, 1]`, `e^{A u} w_{A + 2 log φ}(u) ≤ 1`.
(The remaining compact interval `A ∈ [0, log 3 - 2 log φ]` is tracked in `DEPARTURES.md` Bucket B
for Track 2A `standalone-formalization`.) -/
theorem global_weight_unitarity_golden_upper {A u : ℝ}
    (hA : Real.log 3 - lambda_unit ≤ A) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.exp (A * u) * w_lambda (A + lambda_unit) u ≤ 1 :=
  exp_mul_w_lambda_le_one_of_ge_log3 half_add_log_three_halves_lt_lambda_unit.le
    (by linarith) hu0 hu1

end

/-! ## 5. Concrete Non-Vacuity Witnesses -/

/-- Concrete witness: `C2 (log 3) (1/2) < 1`, exact golden-ratio identity at `δ_gap = 1/4`,
and global weight-unitarity at `λ = log 3` (`A = 0, u = 1/2`). -/
example :
    C2 (Real.log 3) (1 / 2) < 1 ∧
    C2 lambda_unit (1 / 4) = 4 * Real.log Real.goldenRatio ∧
    w_lambda (Real.log 3) (1 / 2) ≤ 1 := by
  refine ⟨C2_log3_half_lt_one, ?_, ?_⟩
  · rw [C2_at_lambda_unit (by norm_num)]
    ring
  · have h := global_weight_unitarity_log3 (A := 0) (u := 1 / 2) le_rfl (by norm_num) (by norm_num)
    simpa using h

end HardGapBarrier1
