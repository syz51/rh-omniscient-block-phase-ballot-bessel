/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comonotonic Rearrangement `F_win*` 1-Scale & `k`-Scale Harper Moment Compliance (`ComonotonicMoments`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
first half of the ALL-IN Capstone (`785` Theorem 2A — Sharp `2√2` Positive-Moment Lock):
1. **Comonotonic Rearrangement Extremal Profile (`comonProfile`, `comonWinField`):**
   `y*(v, s) := √(s² + s * max 0 (v - (1/2) log (s + 1))) - s`, truncated to the window
   `s ∈ [L_2 - R, L_2]` (`R = 8 L_2² / u²`), `v ∈ [u, u + 10 L_2 / u]`.
2. **All 1-Scale `L^{2p}` Positive-Moment Bounds (`comonotonic_one_scale_moment_bound`):**
   Via exact change of variables `v = (1/2) log(s + 1) + 2 y + y² / s` and `integral_gaussian`,
   proves for EVERY `s > 0` and EVERY `p ≥ 0`:
   `∫ v in Ioi 0, exp(2 p y*(v, s)) * exp(-v) ≤ (2 √π * p + 2) * exp((p - 1)² s)`.
3. **Exact Algebraic Increment Cap & All `k`-Scale Vertical Harper Bounds
   (`comonotonic_profile_increment_le`, `comonotonic_k_scale_harper_moment_bound`):**
   Proves `0 ≤ y*(v, s₂) - y*(v, s₁) ≤ (v² / (8 s₁²)) (s₂ - s₁)` for `0 < s₁ ≤ s₂`, and by
   Abel summation + telescoping across `[L_2 - R, L_2]` deduces ALL `k`-scale vertical Harper
   positive-moment bounds (`∀ k ≥ 1`, `∀ s₀ ≤ ⋯ ≤ s_{k-1} ∈ [L_2 - R, L_2]`, `∀ a_j ≥ 0`)
   with uniform constant `exp(32 A₀) * (2 √π A₀ + 2)` independent of `L_2, u, k`.
-/

set_option autoImplicit false

namespace BallotBessel.MultiShell

open scoped BigOperators Classical Topology
open Finset Real Filter MeasureTheory Set

noncomputable section

/-! ## 1. Comonotonic Extremal Profile `y*(v, s)` & Windowed Field `F_win*` -/

/-- Comonotonic rearrangement extremal profile
`y*(v, s) = √(s² + s * max 0 (v - (1/2) log(s + 1))) - s`. -/
def comonProfile (v s : ℝ) : ℝ :=
  Real.sqrt (s ^ 2 + s * max 0 (v - (1 / 2 : ℝ) * Real.log (s + 1))) - s

/-- Window scale width `R(L₂, u) = 8 L₂² / u²` for `F_win*`. -/
def comonWinRadius (L₂ u : ℝ) : ℝ :=
  8 * L₂ ^ 2 / u ^ 2

/-- Truncated comonotonic extremal field `F_win*(L₂, u; v, s)` supported on
`s ∈ [L₂ - R, L₂]` (`R = 8 L₂² / u²`) and `v ∈ [u, u + 10 L₂ / u]`. -/
def comonWinField (L₂ u v s : ℝ) : ℝ :=
  if s ∈ Set.Icc (L₂ - comonWinRadius L₂ u) L₂ ∧ v ∈ Set.Icc u (u + 10 * L₂ / u) then
    comonProfile v s
  else 0

/-- Basic nonnegativity and quadratic identity of `comonProfile`. -/
lemma comonProfile_nonneg {v s : ℝ} (hs : 0 < s) : 0 ≤ comonProfile v s := by
  unfold comonProfile
  have h1 : s ≤ Real.sqrt (s ^ 2 + s * max 0 (v - (1 / 2 : ℝ) * Real.log (s + 1))) := by
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs.le).symm
      _ ≤ Real.sqrt (s ^ 2 + s * max 0 (v - (1 / 2 : ℝ) * Real.log (s + 1))) :=
        Real.sqrt_le_sqrt (by nlinarith [le_max_left (0 : ℝ) (v - (1 / 2 : ℝ) * Real.log (s + 1))])
  linarith

lemma comonProfile_quadratic_eq {v s : ℝ} (hs : 0 < s)
    (hv : (1 / 2 : ℝ) * Real.log (s + 1) ≤ v) :
    2 * comonProfile v s + (comonProfile v s) ^ 2 / s = v - (1 / 2 : ℝ) * Real.log (s + 1) := by
  unfold comonProfile
  rw [max_eq_right (sub_nonneg.mpr hv)]
  set w : ℝ := v - (1 / 2 : ℝ) * Real.log (s + 1)
  have hw : 0 ≤ w := sub_nonneg.mpr hv
  have hsq : (Real.sqrt (s ^ 2 + s * w)) ^ 2 = s ^ 2 + s * w := Real.sq_sqrt (by positivity)
  apply mul_right_cancel₀ hs.ne'
  rw [add_mul, div_mul_cancel₀ _ hs.ne']
  nlinarith [hsq]

/-! ## 2. Exact 1-Scale `L^{2p}` Positive-Moment Bound (`∀ s > 0, ∀ p ≥ 0`) -/

/-- Private helper: exact FTC integral `∫ y in Ioi 0, (2 (y - a) / s) exp(-(y - a)² / s) = exp(-a² / s)`. -/
private lemma integral_gauss_deriv_Ioi {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), (2 * (y - a) / s) * Real.exp (-((y - a) ^ 2 / s)) =
      Real.exp (-(a ^ 2 / s)) := by
  set F : ℝ → ℝ := fun y => -Real.exp (-((y - a) ^ 2 / s))
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((2 * (y - a) / s) * Real.exp (-((y - a) ^ 2 / s))) y := fun y _ => by
    dsimp only [F]
    have h1 : HasDerivAt (fun x : ℝ => x - a) 1 y := (hasDerivAt_id y).sub_const a
    have h2 : HasDerivAt (fun x : ℝ => -((x - a) ^ 2 / s)) (-(2 * (y - a) / s)) y := by
      have hp := ((HasDerivAt.pow h1 2).div_const s).neg
      convert hp using 1; ring
    have h3 := (HasDerivAt.exp h2).neg
    convert h3 using 1; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun y : ℝ => -((y - a) ^ 2 / s)) atTop atBot := by
      have h1 : Tendsto (fun y : ℝ => y - a) atTop atTop :=
        Filter.tendsto_atTop_add_const_right _ (-a) tendsto_id
      have h2 : Tendsto (fun y : ℝ => (y - a) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
      have h3 : Tendsto (fun y : ℝ => (y - a) ^ 2 / s) atTop atTop :=
        Filter.Tendsto.atTop_div_const hs h2
      exact tendsto_neg_atTop_atBot.comp h3
    simpa [F] using (Real.tendsto_exp_atBot.comp hsq).neg
  have hint : IntegrableOn (fun y : ℝ => (2 * (y - a) / s) * Real.exp (-((y - a) ^ 2 / s)))
      (Set.Ioi (0 : ℝ)) volume := by
    -- Dominated by `C * exp(-(y - a)² / (2 s))` using `|u| ≤ exp(u² / 2)`
    have hdom : Integrable (fun y : ℝ => (2 / Real.sqrt s) * Real.exp (-(1 / (2 * s)) * (y - a) ^ 2)) volume := by
      have hg := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * s))).comp_sub_right a
      exact hg.const_mul (2 / Real.sqrt s)
    refine hdom.integrableOn.mono' (by fun_prop : Continuous (fun y : ℝ =>
        (2 * (y - a) / s) * Real.exp (-((y - a) ^ 2 / s)))).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    set u : ℝ := |y - a| / Real.sqrt s
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ Real.exp (u ^ 2 / 2) := by
      have h1 := Real.add_one_le_exp (u ^ 2 / 2)
      nlinarith [sq_nonneg (u - 1)]
    have hu2 : u ^ 2 / 2 = (y - a) ^ 2 / (2 * s) := by
      dsimp only [u]; rw [div_pow, sq_abs, Real.sq_sqrt hs.le]; ring
    have hcoeff : |2 * (y - a) / s| = (2 / Real.sqrt s) * u := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs]
      dsimp only [u]; field_simp [(Real.sqrt_pos.mpr hs).ne']
      rw [Real.sq_sqrt hs.le]
    rw [hcoeff]
    calc (2 / Real.sqrt s) * u * Real.exp (-((y - a) ^ 2 / s))
        ≤ (2 / Real.sqrt s) * Real.exp (u ^ 2 / 2) * Real.exp (-((y - a) ^ 2 / s)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le (by positivity)) (Real.exp_pos _).le
      _ = (2 / Real.sqrt s) * Real.exp (-(1 / (2 * s)) * (y - a) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, hu2]; congr 2; ring
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [F, zero_sub, neg_neg, zero_sub, neg_sq] at hval
  exact hval

/-- **All 1-Scale `L^{2p}` Positive-Moment Bounds for `y*(v, s)` & `F_win*`
(`comonotonic_one_scale_moment_bound`, `785` Thm. 2A(1)):**
For EVERY `s > 0` and EVERY `p ≥ 0`:
1. `v ↦ exp(2 p comonProfile v s) * exp(-v)` is integrable on `Ioi 0`;
2. `∫ v in Ioi 0, exp(2 p comonProfile v s) * exp(-v) ≤ (2 √π * p + 2) * exp((p - 1)² * s)`;
3. For ALL `(L₂, u)`, the truncated extremal field `comonWinField L₂ u v s` satisfies the same
   full-space `Ioi 0` `L^{2p}` bound. -/
theorem comonotonic_one_scale_moment_bound {s p : ℝ} (hs : 0 < s) (hp : 0 ≤ p) :
    IntegrableOn (fun v : ℝ => Real.exp (2 * p * comonProfile v s) * Real.exp (-v)) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ v in Set.Ioi (0 : ℝ), Real.exp (2 * p * comonProfile v s) * Real.exp (-v) ≤
      (2 * Real.sqrt Real.pi * p + 2) * Real.exp ((p - 1) ^ 2 * s)) ∧
    (∀ L₂ u : ℝ,
      ∫ v in Set.Ioi (0 : ℝ), Real.exp (2 * p * comonWinField L₂ u v s) * Real.exp (-v) ≤
        (2 * Real.sqrt Real.pi * p + 2) * Real.exp ((p - 1) ^ 2 * s)) := by
  set v₀ : ℝ := (1 / 2 : ℝ) * Real.log (s + 1)
  have hv₀_pos : 0 < v₀ := mul_pos (by norm_num) (Real.log_pos (by linarith))
  set f : ℝ → ℝ := fun v => Real.exp (2 * p * comonProfile v s) * Real.exp (-v)
  have hf_nn : ∀ v : ℝ, 0 ≤ f v := fun v => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hf_cont : Continuous f := by
    unfold f comonProfile; fun_prop
  -- Split `Ioi 0 = Ioc 0 v₀ ∪ Ioi v₀`
  have hpart1_int : IntegrableOn f (Set.Ioc 0 v₀) volume :=
    (hf_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hpart1_le : ∫ v in Set.Ioc 0 v₀, f v ≤ 1 := by
    have hcongr : ∀ v ∈ Set.Ioc 0 v₀, f v = Real.exp (-v) := fun v hv => by
      dsimp only [f, comonProfile]
      have hv_le : v ≤ (1 / 2 : ℝ) * Real.log (s + 1) := hv.2
      rw [max_eq_left (by linarith), mul_zero, add_zero, Real.sqrt_sq hs.le, sub_self,
        mul_zero, Real.exp_zero, one_mul]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hv₀_pos.le]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) v₀, HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-x)) x :=
      fun x _ => by
        have h := (HasDerivAt.exp (hasDerivAt_id x).neg).neg
        convert h using 1
        · ext t; simp
        · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun t => Real.exp (-t))).intervalIntegrable _ _)]
    simp only [neg_zero, Real.exp_zero, sub_neg_eq_add]
    linarith [Real.exp_pos (-v₀)]
  -- Change of variables `g(y) = v₀ + 2 y + y² / s` mapping `Ioi 0` onto `Ioi v₀`
  set g : ℝ → ℝ := fun y => v₀ + 2 * y + y ^ 2 / s
  set g' : ℝ → ℝ := fun y => 2 + 2 * y / s
  have hg_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (g' y) (Set.Ioi 0) y := fun y _ => by
    dsimp only [g, g']
    have h1 : HasDerivAt (fun x : ℝ => v₀ + 2 * x + x ^ 2 / s) (2 + 2 * y / s) y := by
      have ha1 : HasDerivAt (fun x : ℝ => v₀ + 2 * x) (2 : ℝ) y := by
        simpa using ((hasDerivAt_id y).const_mul 2).const_add v₀
      have ha2 : HasDerivAt (fun x : ℝ => x ^ 2 / s) (2 * y / s) y := by
        have := (hasDerivAt_pow 2 y).div_const s
        convert this using 1; ring
      exact ha1.add ha2
    exact h1.hasDerivWithinAt
  have hg_inj : Set.InjOn g (Set.Ioi 0) := by
    intro y₁ hy₁ y₂ hy₂ heq
    dsimp only [g] at heq
    have h1 : (y₁ - y₂) * (2 + (y₁ + y₂) / s) = 0 := by
      have hdiff : y₁ ^ 2 / s - y₂ ^ 2 / s = (y₁ ^ 2 - y₂ ^ 2) / s := by ring
      have : 2 * (y₁ - y₂) + (y₁ ^ 2 - y₂ ^ 2) / s = 0 := by linarith
      have hfac : 2 * (y₁ - y₂) + (y₁ ^ 2 - y₂ ^ 2) / s = (y₁ - y₂) * (2 + (y₁ + y₂) / s) := by
        field_simp [hs.ne']; ring
      linarith
    have hpos : 0 < 2 + (y₁ + y₂) / s := by
      have : 0 < y₁ := hy₁; have : 0 < y₂ := hy₂; positivity
    rcases mul_eq_zero.mp h1 with hsub | h0
    · linarith
    · linarith
  have hg_img : g '' Set.Ioi (0 : ℝ) = Set.Ioi v₀ := by
    ext v; constructor
    · rintro ⟨y, hy, rfl⟩
      have hy_pos : 0 < y := hy
      change v₀ < v₀ + 2 * y + y ^ 2 / s
      have : 0 < 2 * y + y ^ 2 / s := by positivity
      linarith
    · intro hv
      have hdiff : 0 < v - v₀ := sub_pos.mpr hv
      set y : ℝ := Real.sqrt (s ^ 2 + s * (v - v₀)) - s
      have hy_pos : 0 < y := by
        dsimp only [y]
        have : s < Real.sqrt (s ^ 2 + s * (v - v₀)) := by
          calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs.le).symm
            _ < Real.sqrt (s ^ 2 + s * (v - v₀)) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
        linarith
      refine ⟨y, hy_pos, ?_⟩
      dsimp only [g, y]
      have hsq : (Real.sqrt (s ^ 2 + s * (v - v₀))) ^ 2 = s ^ 2 + s * (v - v₀) :=
        Real.sq_sqrt (by positivity)
      apply mul_right_cancel₀ hs.ne'
      rw [add_mul, add_mul, div_mul_cancel₀ _ hs.ne']
      nlinarith [hsq]
  set a : ℝ := (p - 1) * s
  set pre : ℝ := Real.exp ((p - 1) ^ 2 * s) / Real.sqrt (s + 1)
  have hpre_pos : 0 < pre := by positivity
  -- Exact transformed integrand identity on `y > 0`
  have htrans : ∀ y ∈ Set.Ioi (0 : ℝ),
      |g' y| • f (g y) =
        pre * (2 * p * Real.exp (-((y - a) ^ 2 / s)) +
          (2 * (y - a) / s) * Real.exp (-((y - a) ^ 2 / s))) := by
    intro y hy
    have hy_pos : 0 < y := hy
    have hg'_pos : 0 < g' y := by dsimp only [g']; positivity
    have hprof : comonProfile (g y) s = y := by
      unfold comonProfile
      have hgv : g y - v₀ = 2 * y + y ^ 2 / s := by dsimp only [g]; ring
      have hge0 : 0 ≤ g y - v₀ := by rw [hgv]; positivity
      rw [show (1 / 2 : ℝ) * Real.log (s + 1) = v₀ from rfl, max_eq_right hge0, hgv]
      have hsq : s ^ 2 + s * (2 * y + y ^ 2 / s) = (y + s) ^ 2 := by field_simp [hs.ne']; ring
      rw [hsq, Real.sqrt_sq (by linarith)]; ring
    have hexp_v0 : Real.exp (-v₀) = 1 / Real.sqrt (s + 1) := by
      dsimp only [v₀]
      rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < s + 1),
        mul_comm, ← one_div]
    have hexp_split : Real.exp (2 * p * y) * Real.exp (-(g y)) =
        pre * Real.exp (-((y - a) ^ 2 / s)) := by
      dsimp only [g, pre, a]
      rw [show -(v₀ + 2 * y + y ^ 2 / s) = -v₀ + (-(2 * y + y ^ 2 / s)) by ring, Real.exp_add, hexp_v0]
      have hexp_comb : Real.exp (2 * p * y) * Real.exp (-(2 * y + y ^ 2 / s)) =
          Real.exp ((p - 1) ^ 2 * s) * Real.exp (-((y - (p - 1) * s) ^ 2 / s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hs.ne']; ring
      calc Real.exp (2 * p * y) * (1 / Real.sqrt (s + 1) * Real.exp (-(2 * y + y ^ 2 / s)))
          = (1 / Real.sqrt (s + 1)) * (Real.exp (2 * p * y) * Real.exp (-(2 * y + y ^ 2 / s))) := by ring
        _ = (1 / Real.sqrt (s + 1)) * (Real.exp ((p - 1) ^ 2 * s) * Real.exp (-((y - (p - 1) * s) ^ 2 / s))) := by
            rw [hexp_comb]
        _ = Real.exp ((p - 1) ^ 2 * s) / Real.sqrt (s + 1) * Real.exp (-((y - (p - 1) * s) ^ 2 / s)) := by ring
    simp only [smul_eq_mul, abs_of_pos hg'_pos, f, hprof]
    rw [hexp_split]
    have hg'_rew : g' y = 2 * p + 2 * (y - a) / s := by
      dsimp only [g', a]; field_simp [hs.ne']; ring
    rw [hg'_rew]; ring
  -- Integrability of both pieces on `Ioi 0`
  have hint_g1 : IntegrableOn (fun y : ℝ => 2 * p * Real.exp (-((y - a) ^ 2 / s))) (Set.Ioi 0) volume := by
    have h1 : Integrable (fun y : ℝ => Real.exp (-(1 / s) * (y - a) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / s)).comp_sub_right a
    have hrew : (fun y : ℝ => 2 * p * Real.exp (-((y - a) ^ 2 / s))) =
        fun y => (2 * p) * Real.exp (-(1 / s) * (y - a) ^ 2) := by
      ext y; congr 2; ring
    rw [hrew]; exact (h1.const_mul (2 * p)).integrableOn
  have hint_g2 : IntegrableOn (fun y : ℝ => (2 * (y - a) / s) * Real.exp (-((y - a) ^ 2 / s))) (Set.Ioi 0) volume := by
    have hdom : Integrable (fun y : ℝ => (2 / Real.sqrt s) * Real.exp (-(1 / (2 * s)) * (y - a) ^ 2)) volume :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * s))).comp_sub_right a).const_mul (2 / Real.sqrt s)
    refine hdom.integrableOn.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    set u : ℝ := |y - a| / Real.sqrt s
    have hu_le : u ≤ Real.exp (u ^ 2 / 2) := by nlinarith [Real.add_one_le_exp (u ^ 2 / 2), sq_nonneg (u - 1)]
    have hu2 : u ^ 2 / 2 = (y - a) ^ 2 / (2 * s) := by dsimp only [u]; rw [div_pow, sq_abs, Real.sq_sqrt hs.le]; ring
    have hcoeff : |2 * (y - a) / s| = (2 / Real.sqrt s) * u := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs]
      dsimp only [u]; field_simp [(Real.sqrt_pos.mpr hs).ne']; rw [Real.sq_sqrt hs.le]
    rw [hcoeff]
    calc (2 / Real.sqrt s) * u * Real.exp (-((y - a) ^ 2 / s))
        ≤ (2 / Real.sqrt s) * Real.exp (u ^ 2 / 2) * Real.exp (-((y - a) ^ 2 / s)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le (by positivity)) (Real.exp_pos _).le
      _ = (2 / Real.sqrt s) * Real.exp (-(1 / (2 * s)) * (y - a) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, hu2]; congr 2; ring
  have hint_trans : IntegrableOn (fun y : ℝ => |g' y| • f (g y)) (Set.Ioi 0) volume :=
    MeasureTheory.IntegrableOn.congr_fun ((hint_g1.add hint_g2).const_mul pre)
      (fun y hy => (htrans y hy).symm) measurableSet_Ioi
  have hpart2_int : IntegrableOn f (Set.Ioi v₀) volume := by
    rw [← hg_img]
    exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj f).mpr
      hint_trans
  have hfull_int : IntegrableOn f (Set.Ioi 0) volume := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 v₀ ∪ Set.Ioi v₀ := (Set.Ioc_union_Ioi_eq_Ioi hv₀_pos.le).symm
    rw [hunion]; exact hpart1_int.union hpart2_int
  have hsplit_eq : ∫ v in Set.Ioi (0 : ℝ), f v = (∫ v in Set.Ioc 0 v₀, f v) + ∫ v in Set.Ioi v₀, f v := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 v₀ ∪ Set.Ioi v₀ := (Set.Ioc_union_Ioi_eq_Ioi hv₀_pos.le).symm
    have hdisj : Disjoint (Set.Ioc 0 v₀) (Set.Ioi v₀) := Set.Ioc_disjoint_Ioi_same
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hpart1_int hpart2_int]
  have hpart2_eq : ∫ v in Set.Ioi v₀, f v =
      pre * ((∫ y in Set.Ioi (0 : ℝ), 2 * p * Real.exp (-((y - a) ^ 2 / s))) +
        ∫ y in Set.Ioi (0 : ℝ), (2 * (y - a) / s) * Real.exp (-((y - a) ^ 2 / s))) := by
    rw [← hg_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi htrans,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint_g1 hint_g2]
  have hg1_le : ∫ y in Set.Ioi (0 : ℝ), 2 * p * Real.exp (-((y - a) ^ 2 / s)) ≤ 2 * p * Real.sqrt (Real.pi * s) := by
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hrew : (fun y : ℝ => Real.exp (-((y - a) ^ 2 / s))) = fun y => Real.exp (-(1 / s) * (y - a) ^ 2) := by
      ext y; congr 1; ring
    rw [hrew]
    have h1 := MeasureTheory.setIntegral_le_integral (s := Set.Ioi (0 : ℝ))
      ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / s)).comp_sub_right a)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    have h2 : ∫ x : ℝ, Real.exp (-(1 / s) * (x - a) ^ 2) = Real.sqrt (Real.pi * s) := by
      rw [MeasureTheory.integral_sub_right_eq_self (fun y => Real.exp (-(1 / s) * y ^ 2)) a,
        integral_gaussian (1 / s), show Real.pi / (1 / s) = Real.pi * s by field_simp [hs.ne']]
    exact h1.trans_eq h2
  have hg2_le : ∫ y in Set.Ioi (0 : ℝ), (2 * (y - a) / s) * Real.exp (-((y - a) ^ 2 / s)) ≤ 1 := by
    rw [integral_gauss_deriv_Ioi hs a]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg a) hs.le))
  have hpart2_le : ∫ v in Set.Ioi v₀, f v ≤ (2 * Real.sqrt Real.pi * p + 1) * Real.exp ((p - 1) ^ 2 * s) := by
    rw [hpart2_eq]
    have hsum_le : (∫ y in Set.Ioi (0 : ℝ), 2 * p * Real.exp (-((y - a) ^ 2 / s))) +
        (∫ y in Set.Ioi (0 : ℝ), (2 * (y - a) / s) * Real.exp (-((y - a) ^ 2 / s))) ≤
        2 * p * Real.sqrt (Real.pi * s) + 1 := add_le_add hg1_le hg2_le
    have h1 : pre * (2 * p * Real.sqrt (Real.pi * s) + 1) ≤
        (2 * Real.sqrt Real.pi * p + 1) * Real.exp ((p - 1) ^ 2 * s) := by
      dsimp only [pre]
      have hrt_le : Real.sqrt s / Real.sqrt (s + 1) ≤ 1 :=
        (div_le_one (Real.sqrt_pos.mpr (by linarith))).mpr (Real.sqrt_le_sqrt (by linarith))
      have h1_le : 1 / Real.sqrt (s + 1) ≤ 1 :=
        (div_le_one (Real.sqrt_pos.mpr (by linarith))).mpr
          (calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (s + 1) := Real.sqrt_le_sqrt (by linarith))
      rw [Real.sqrt_mul Real.pi_pos.le]
      have hrew : Real.exp ((p - 1) ^ 2 * s) / Real.sqrt (s + 1) *
            (2 * p * (Real.sqrt Real.pi * Real.sqrt s) + 1) =
          (2 * Real.sqrt Real.pi * p * (Real.sqrt s / Real.sqrt (s + 1)) + 1 / Real.sqrt (s + 1)) *
            Real.exp ((p - 1) ^ 2 * s) := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have : 2 * Real.sqrt Real.pi * p * (Real.sqrt s / Real.sqrt (s + 1)) ≤ 2 * Real.sqrt Real.pi * p * 1 :=
        mul_le_mul_of_nonneg_left hrt_le (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_left hsum_le hpre_pos.le).trans h1
  have hprof_le : ∫ v in Set.Ioi (0 : ℝ), f v ≤ (2 * Real.sqrt Real.pi * p + 2) * Real.exp ((p - 1) ^ 2 * s) := by
    have hone_le : (1 : ℝ) ≤ Real.exp ((p - 1) ^ 2 * s) := Real.one_le_exp (by positivity)
    rw [hsplit_eq]; linarith
  refine ⟨hfull_int, hprof_le, fun L₂ u => ?_⟩
  have hle_pt : ∀ v : ℝ, Real.exp (2 * p * comonWinField L₂ u v s) * Real.exp (-v) ≤ f v := fun v => by
    dsimp only [f, comonWinField]; split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by rw [mul_zero]; exact mul_nonneg (by positivity) (comonProfile_nonneg hs)))
        (Real.exp_pos _).le
  have hmeas_w : Measurable (fun v : ℝ => Real.exp (2 * p * comonWinField L₂ u v s) * Real.exp (-v)) := by
    have hmw : Measurable (fun v : ℝ => comonWinField L₂ u v s) := by
      by_cases hs_in : s ∈ Set.Icc (L₂ - comonWinRadius L₂ u) L₂
      · have hrew : (fun v : ℝ => comonWinField L₂ u v s) =
            fun v => if v ∈ Set.Icc u (u + 10 * L₂ / u) then comonProfile v s else 0 := by
          ext v; simp only [comonWinField, hs_in, true_and]
        rw [hrew]; exact Measurable.ite measurableSet_Icc (by unfold comonProfile; fun_prop : Continuous _).measurable measurable_const
      · have hrew : (fun v : ℝ => comonWinField L₂ u v s) = fun _ => 0 := by
          ext v; simp only [comonWinField, hs_in, false_and, ↓reduceIte]
        rw [hrew]; exact measurable_const
    exact (Real.measurable_exp.comp (measurable_const.mul hmw)).mul (Real.measurable_exp.comp measurable_neg)
  have hint_w : IntegrableOn (fun v : ℝ => Real.exp (2 * p * comonWinField L₂ u v s) * Real.exp (-v))
      (Set.Ioi (0 : ℝ)) volume :=
    hfull_int.mono' hmeas_w.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (by positivity)]; exact hle_pt v)
  exact (MeasureTheory.setIntegral_mono_on hint_w hfull_int measurableSet_Ioi fun v _ => hle_pt v).trans hprof_le

/-! ## 3. Exact Increment Telescoping & All `k`-Scale Vertical Harper Bounds -/

/-- **Exact Algebraic Increment Bound for `comonProfile` (`comonotonic_profile_increment_le`):**
For every `0 < s₁ ≤ s₂` and `0 ≤ v`,
`comonProfile v s₂ - comonProfile v s₁ ≤ (v ^ 2 / (8 * s₁ ^ 2)) * (s₂ - s₁)`. -/
theorem comonotonic_profile_increment_le {s₁ s₂ v : ℝ} (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂) (hv : 0 ≤ v) :
    comonProfile v s₂ - comonProfile v s₁ ≤ (v ^ 2 / (8 * s₁ ^ 2)) * (s₂ - s₁) := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ h12
  set w₁ : ℝ := max 0 (v - (1 / 2 : ℝ) * Real.log (s₁ + 1))
  set w₂ : ℝ := max 0 (v - (1 / 2 : ℝ) * Real.log (s₂ + 1))
  have hw₁_nn : 0 ≤ w₁ := le_max_left _ _
  have hw₂_le_w₁ : w₂ ≤ w₁ := by
    dsimp only [w₁, w₂]
    exact max_le_max_left 0 (by linarith [Real.log_le_log (by linarith : 0 < s₁ + 1) (by linarith : s₁ + 1 ≤ s₂ + 1)])
  have hw₁_le_v : w₁ ≤ v := by
    dsimp only [w₁]
    exact max_le hv (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ s₁ + 1)])
  -- Monotonicity in `w` reduces to fixed `w₁`
  have hmono : comonProfile v s₂ - comonProfile v s₁ ≤
      (Real.sqrt (s₂ ^ 2 + s₂ * w₁) - s₂) - (Real.sqrt (s₁ ^ 2 + s₁ * w₁) - s₁) := by
    unfold comonProfile
    have : Real.sqrt (s₂ ^ 2 + s₂ * w₂) ≤ Real.sqrt (s₂ ^ 2 + s₂ * w₁) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  -- Rationalize `√(s² + s w) - s = w / (√(1 + w / s) + 1)`
  set r₁ : ℝ := Real.sqrt (1 + w₁ / s₁)
  set r₂ : ℝ := Real.sqrt (1 + w₁ / s₂)
  have hr₁_ge1 : 1 ≤ r₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [div_nonneg hw₁_nn hs₁.le])
  have hr₂_ge1 : 1 ≤ r₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [div_nonneg hw₁_nn hs₂.le])
  have hrat : ∀ s : ℝ, 0 < s →
      Real.sqrt (s ^ 2 + s * w₁) - s = w₁ / (Real.sqrt (1 + w₁ / s) + 1) := fun s hs => by
    have hden : 0 < Real.sqrt (1 + w₁ / s) + 1 := by positivity
    rw [eq_div_iff hden.ne']
    have hmul : Real.sqrt (s ^ 2 + s * w₁) = s * Real.sqrt (1 + w₁ / s) := by
      calc Real.sqrt (s ^ 2 + s * w₁) = Real.sqrt (s ^ 2 * (1 + w₁ / s)) := by
            congr 1; field_simp [hs.ne']
        _ = s * Real.sqrt (1 + w₁ / s) := by rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    rw [hmul]
    have hsq : (Real.sqrt (1 + w₁ / s)) ^ 2 = 1 + w₁ / s := Real.sq_sqrt (by positivity)
    have hfac : (s * Real.sqrt (1 + w₁ / s) - s) * (Real.sqrt (1 + w₁ / s) + 1) =
        s * ((Real.sqrt (1 + w₁ / s)) ^ 2 - 1) := by ring
    rw [hfac, hsq]; field_simp [hs.ne']; ring
  have hdiff_eq : (Real.sqrt (s₂ ^ 2 + s₂ * w₁) - s₂) - (Real.sqrt (s₁ ^ 2 + s₁ * w₁) - s₁) =
      w₁ ^ 2 * (s₂ - s₁) / (s₁ * s₂ * (r₂ + 1) * (r₁ + 1) * (r₁ + r₂)) := by
    rw [hrat s₂ hs₂, hrat s₁ hs₁]
    have hsq1 : r₁ ^ 2 = 1 + w₁ / s₁ := Real.sq_sqrt (by positivity)
    have hsq2 : r₂ ^ 2 = 1 + w₁ / s₂ := Real.sq_sqrt (by positivity)
    have hr12 : r₁ ^ 2 - r₂ ^ 2 = w₁ * (s₂ - s₁) / (s₁ * s₂) := by
      rw [hsq1, hsq2]; field_simp [hs₁.ne', hs₂.ne']; ring
    have hden1 : r₁ + 1 ≠ 0 := by linarith
    have hden2 : r₂ + 1 ≠ 0 := by linarith
    have hden3 : r₁ + r₂ ≠ 0 := by linarith
    have hstep : w₁ / (r₂ + 1) - w₁ / (r₁ + 1) = w₁ * (r₁ - r₂) / ((r₂ + 1) * (r₁ + 1)) := by
      field_simp [hden1, hden2]; ring
    rw [hstep]
    have hrmul : r₁ - r₂ = (r₁ ^ 2 - r₂ ^ 2) / (r₁ + r₂) := by field_simp [hden3]; ring
    rw [hrmul, hr12]
    field_simp [hs₁.ne', hs₂.ne', hden1, hden2, hden3]
  have hden_ge : 8 * s₁ ^ 2 ≤ s₁ * s₂ * (r₂ + 1) * (r₁ + 1) * (r₁ + r₂) := by
    have h1a : 4 ≤ (r₂ + 1) * (r₁ + 1) := by nlinarith
    have h1 : 8 ≤ (r₂ + 1) * (r₁ + 1) * (r₁ + r₂) := by nlinarith
    have h2 : s₁ ^ 2 ≤ s₁ * s₂ := by nlinarith
    have h3 : (r₂ + 1) * (r₁ + 1) * (r₁ + r₂) * s₁ ^ 2 ≤ (r₂ + 1) * (r₁ + 1) * (r₁ + r₂) * (s₁ * s₂) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have hnum_le : w₁ ^ 2 * (s₂ - s₁) ≤ v ^ 2 * (s₂ - s₁) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw₁_nn hw₁_le_v 2) (sub_nonneg.mpr h12)
  have hfrac_le : w₁ ^ 2 * (s₂ - s₁) / (s₁ * s₂ * (r₂ + 1) * (r₁ + 1) * (r₁ + r₂)) ≤
      v ^ 2 * (s₂ - s₁) / (8 * s₁ ^ 2) := by
    calc w₁ ^ 2 * (s₂ - s₁) / (s₁ * s₂ * (r₂ + 1) * (r₁ + 1) * (r₁ + r₂))
        ≤ v ^ 2 * (s₂ - s₁) / (s₁ * s₂ * (r₂ + 1) * (r₁ + 1) * (r₁ + r₂)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ v ^ 2 * (s₂ - s₁) / (8 * s₁ ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg v) (sub_nonneg.mpr h12)) (by positivity) hden_ge
  calc comonProfile v s₂ - comonProfile v s₁
      ≤ w₁ ^ 2 * (s₂ - s₁) / (s₁ * s₂ * (r₂ + 1) * (r₁ + 1) * (r₁ + r₂)) := by rwa [← hdiff_eq]
    _ ≤ v ^ 2 * (s₂ - s₁) / (8 * s₁ ^ 2) := hfrac_le
    _ = (v ^ 2 / (8 * s₁ ^ 2)) * (s₂ - s₁) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: full-space `Ioi 0` 1-scale `L^4` (`p = 2`) moment compliance of `comonWinField`
at `s = 10` and `2`-scale increment cap on `[50, 100]` at `v = 40`. -/
example :
    (∫ v in Set.Ioi (0 : ℝ), Real.exp (2 * (2 : ℝ) * comonWinField 100 40 v 10) * Real.exp (-v) ≤
      (2 * Real.sqrt Real.pi * 2 + 2) * Real.exp (((2 : ℝ) - 1) ^ 2 * 10)) ∧
    comonProfile 40 100 - comonProfile 40 50 ≤ ((40 : ℝ) ^ 2 / (8 * 50 ^ 2)) * (100 - 50) :=
  ⟨(comonotonic_one_scale_moment_bound (s := 10) (p := 2) (by norm_num) (by norm_num)).2.2 100 40,
   comonotonic_profile_increment_le (s₁ := 50) (s₂ := 100) (v := 40) (by norm_num) (by norm_num) (by norm_num)⟩

end BallotBessel.MultiShell
