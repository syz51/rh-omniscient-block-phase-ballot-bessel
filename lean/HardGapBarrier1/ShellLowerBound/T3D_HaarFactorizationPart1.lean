/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Track 3D — Fejér Window, Fourier Decay & Squarefree Harmonic Floor (`T3D_HaarFactorizationPart1`)

Pure-Mathlib analytic foundations for the `11C` shell Haar factorization:
1. Elementary Fejér / triangle window `fejerWindow` on `[0, 1]` with unit mass, bound `≤ 2`,
   exact Fourier transform `fejerHat`, `16 / ξ²` decay, and `1`-Lipschitz continuity.
2. Logarithmic harmonic bounds `sum_Ioc_inv_ge_log`, `sum_Ioc_inv_le_log_any`.
3. Squarefree diagonal lower bound `logDiagSum_ge`:
   `∑_{N₁ < n ≤ N₂} μ(n)² / n ≥ (3 / 10) * log (N₂ / N₁) - 2` via elementary square-divisor
   sieving (`∑_{d ≥ 2} d⁻² ≤ 97 / 144`).
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Finset

namespace HardGapBarrier1.ShellLowerBound

noncomputable section

/-! ## Section 1: Fejér Window and Exact Fourier Transform -/

/-- Elementary nonnegative Fejér / triangle window on `[0, 1]` with unit integral and maximum `2`. -/
def fejerWindow (y : ℝ) : ℝ :=
  max 0 (2 - 4 * |y - 1 / 2|)

lemma fejerWindow_nonneg (y : ℝ) : 0 ≤ fejerWindow y :=
  le_max_left _ _

lemma fejerWindow_le_two (y : ℝ) : fejerWindow y ≤ 2 := by
  unfold fejerWindow
  exact max_le (by norm_num) (by linarith [abs_nonneg (y - 1 / 2)])

lemma fejerWindow_eq_four_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    fejerWindow y = 4 * y := by
  unfold fejerWindow
  have habs : |y - 1 / 2| = 1 / 2 - y := by
    rw [abs_of_nonpos (by linarith)]; ring
  rw [habs]
  have h : 2 - 4 * (1 / 2 - y) = 4 * y := by ring
  rw [h, max_eq_right (by linarith)]

lemma fejerWindow_eq_four_sub {y : ℝ} (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    fejerWindow y = 4 - 4 * y := by
  unfold fejerWindow
  have habs : |y - 1 / 2| = y - 1 / 2 := abs_of_nonneg (by linarith)
  rw [habs]
  have h : 2 - 4 * (y - 1 / 2) = 4 - 4 * y := by ring
  rw [h, max_eq_right (by linarith)]

lemma continuous_fejerWindow : Continuous fejerWindow := by
  unfold fejerWindow
  fun_prop

lemma integral_fejerWindow : ∫ y in (0 : ℝ)..1, fejerWindow y = 1 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable fejerWindow volume a b := fun a b =>
    continuous_fejerWindow.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)]
  have h1 : ∫ y in (0 : ℝ)..(1 / 2), fejerWindow y = ∫ y in (0 : ℝ)..(1 / 2), (4 * y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hy
    exact fejerWindow_eq_four_mul hy.1 hy.2
  have h2 : ∫ y in (1 / 2 : ℝ)..1, fejerWindow y = ∫ y in (1 / 2 : ℝ)..1, (4 - 4 * y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hy
    exact fejerWindow_eq_four_sub hy.1 hy.2
  rw [h1, h2]
  have i1 : ∫ y in (0 : ℝ)..(1 / 2), (4 * y) = 1 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  have i2 : ∫ y in (1 / 2 : ℝ)..1, (4 - 4 * y) = 1 / 2 := by
    have h4y : IntervalIntegrable (fun y : ℝ => 4 * y) volume (1 / 2) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const h4y,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  linarith

/-- Fourier transform `∫_0^1 fejerWindow(y) e^{i ξ y} dy`. -/
def fejerHat (ξ : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))

lemma fejerHat_zero : fejerHat 0 = 1 := by
  unfold fejerHat
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal, integral_fejerWindow]
  simp

lemma norm_fejerHat_le_one (ξ : ℝ) : ‖fejerHat ξ‖ ≤ 1 := by
  unfold fejerHat
  have hle : ‖∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))‖ ≤
      ∫ y in (0 : ℝ)..1, ‖(fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  refine hle.trans ?_
  have hcongr : ∫ y in (0 : ℝ)..1, ‖(fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))‖ =
      ∫ y in (0 : ℝ)..1, fejerWindow y := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerWindow_nonneg y)]
    have hexp : ‖Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))‖ = 1 := by
      have harg : Complex.I * (ξ : ℂ) * (y : ℂ) = ((ξ * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  rw [hcongr, integral_fejerWindow]

lemma norm_fejerHat_sub_le (ξ₁ ξ₂ : ℝ) : ‖fejerHat ξ₁ - fejerHat ξ₂‖ ≤ |ξ₁ - ξ₂| := by
  unfold fejerHat
  have hc : ∀ ξ : ℝ, IntervalIntegrable
      (fun y : ℝ => (fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) volume 0 1 := by
    intro ξ
    have : Continuous (fun y : ℝ => (fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) := by
      exact (Complex.continuous_ofReal.comp continuous_fejerWindow).mul (by fun_prop)
    exact this.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub (hc ξ₁) (hc ξ₂)]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  have hpt : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖(fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ) * (y : ℂ)) -
        (fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ) * (y : ℂ))‖ ≤
        |ξ₁ - ξ₂| * fejerWindow y := by
    intro y hy
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerWindow_nonneg y)]
    have hdiff : ‖Complex.exp (Complex.I * (ξ₁ : ℂ) * (y : ℂ)) -
        Complex.exp (Complex.I * (ξ₂ : ℂ) * (y : ℂ))‖ ≤ |ξ₁ - ξ₂| * y := by
      have ha : Complex.I * (ξ₁ : ℂ) * (y : ℂ) = ((ξ₁ * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hb : Complex.I * (ξ₂ : ℂ) * (y : ℂ) = ((ξ₂ * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [ha, hb]
      have hftc : Complex.exp (((ξ₁ * y : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((ξ₂ * y : ℝ) : ℂ) * Complex.I) =
          ∫ t in (ξ₂ * y)..(ξ₁ * y), Complex.I * Complex.exp ((t : ℂ) * Complex.I) := by
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
          (fun t _ => by
            have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) t :=
              (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
            simpa [one_mul, mul_comm] using h1.cexp)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
      have h1 : ‖Complex.exp (((ξ₁ * y : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((ξ₂ * y : ℝ) : ℂ) * Complex.I)‖ ≤ |ξ₁ * y - ξ₂ * y| := by
        rw [hftc]
        have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
          (f := fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I))
          (a := ξ₂ * y) (b := ξ₁ * y) (fun t _ => by
            rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul])
        rw [one_mul] at hbnd
        exact hbnd
      have h2 : |ξ₁ * y - ξ₂ * y| = |ξ₁ - ξ₂| * y := by
        rw [← sub_mul, abs_mul, abs_of_nonneg hy.1]
      linarith
    have hle : |ξ₁ - ξ₂| * y ≤ |ξ₁ - ξ₂| := by
      nlinarith [abs_nonneg (ξ₁ - ξ₂), hy.2]
    calc fejerWindow y * ‖Complex.exp (Complex.I * (ξ₁ : ℂ) * (y : ℂ)) -
            Complex.exp (Complex.I * (ξ₂ : ℂ) * (y : ℂ))‖
        ≤ fejerWindow y * (|ξ₁ - ξ₂| * y) :=
          mul_le_mul_of_nonneg_left hdiff (fejerWindow_nonneg y)
      _ ≤ fejerWindow y * |ξ₁ - ξ₂| :=
          mul_le_mul_of_nonneg_left hle (fejerWindow_nonneg y)
      _ = |ξ₁ - ξ₂| * fejerWindow y := mul_comm _ _
  have hint_lhs : IntervalIntegrable
      (fun y : ℝ => ‖(fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ) * (y : ℂ)) -
        (fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ) * (y : ℂ))‖) volume 0 1 := by
    have hcont : Continuous (fun y : ℝ => ‖(fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ) * (y : ℂ)) -
        (fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ) * (y : ℂ))‖) :=
      (((Complex.continuous_ofReal.comp continuous_fejerWindow).mul (by fun_prop)).sub
        ((Complex.continuous_ofReal.comp continuous_fejerWindow).mul (by fun_prop))).norm
    exact hcont.intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable (fun y : ℝ => |ξ₁ - ξ₂| * fejerWindow y) volume 0 1 :=
    (continuous_fejerWindow.intervalIntegrable 0 1).const_mul _
  calc ∫ y in (0 : ℝ)..1, ‖(fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ₁ : ℂ) * (y : ℂ)) -
          (fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ₂ : ℂ) * (y : ℂ))‖
      ≤ ∫ y in (0 : ℝ)..1, |ξ₁ - ξ₂| * fejerWindow y :=
        intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs hpt
    _ = |ξ₁ - ξ₂| * ∫ y in (0 : ℝ)..1, fejerWindow y := intervalIntegral.integral_const_mul _ _
    _ = |ξ₁ - ξ₂| := by rw [integral_fejerWindow, mul_one]

lemma continuous_fejerHat : Continuous fejerHat := by
  rw [Metric.continuous_iff]
  intro ξ ε hε
  refine ⟨ε, hε, fun ξ' hξ' => ?_⟩
  rw [Complex.dist_eq]
  exact lt_of_le_of_lt (norm_fejerHat_sub_le ξ' ξ) (by simpa [Real.dist_eq] using hξ')

/-- Helper antiderivative: `(d/dy) [ (y / c - 1 / c²) e^{c y} ] = y e^{c y}` for `c ≠ 0`. -/
private lemma hasDerivAt_mul_exp {c : ℂ} (hc : c ≠ 0) (y : ℝ) :
    HasDerivAt (fun t : ℝ => ((t : ℂ) / c - 1 / c ^ 2) * Complex.exp (c * (t : ℂ)))
      ((y : ℂ) * Complex.exp (c * (y : ℂ))) y := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) / c - 1 / c ^ 2) (1 / c) y := by
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    simpa using (hof.div_const c).sub_const (1 / c ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
      (Complex.exp (c * (y : ℂ)) * c) y := by
    have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) y :=
      (Complex.ofRealCLM.hasDerivAt).const_mul c
    simpa [mul_one] using hlin.cexp
  convert h1.mul h2 using 1
  field_simp [hc]
  ring

/-- Helper antiderivative: `(d/dy) [ (1 / c) e^{c y} ] = e^{c y}` for `c ≠ 0`. -/
private lemma hasDerivAt_exp_div {c : ℂ} (hc : c ≠ 0) (y : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
      (Complex.exp (c * (y : ℂ))) y := by
  have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) y :=
    (Complex.ofRealCLM.hasDerivAt).const_mul c
  have h2 := (hlin.cexp).div_const c
  convert h2 using 1
  field_simp [hc]

/-- Exact closed form of `fejerHat ξ` for `ξ ≠ 0`:
`fejerHat ξ = -(4 / ξ²) (e^{i ξ} - 2 e^{i ξ / 2} + 1) = (4 / ξ²) (1 - e^{i ξ / 2})²`. -/
lemma fejerHat_eq_sq_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    fejerHat ξ = (-4 / (ξ : ℂ) ^ 2) * (Complex.exp (Complex.I * (ξ : ℂ) / 2) - 1) ^ 2 := by
  unfold fejerHat
  set c : ℂ := Complex.I * (ξ : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun y : ℝ => (fejerWindow y : ℂ) * Complex.exp (c * (y : ℂ))) volume a b := fun a b =>
    ((Complex.continuous_ofReal.comp continuous_fejerWindow).mul (by fun_prop)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)]
  have hL : ∫ y in (0 : ℝ)..(1 / 2), (fejerWindow y : ℂ) * Complex.exp (c * (y : ℂ)) =
      4 * ∫ y in (0 : ℝ)..(1 / 2), (y : ℂ) * Complex.exp (c * (y : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hy
    rw [fejerWindow_eq_four_mul hy.1 hy.2]
    push_cast; ring
  have hR : ∫ y in (1 / 2 : ℝ)..1, (fejerWindow y : ℂ) * Complex.exp (c * (y : ℂ)) =
      4 * (∫ y in (1 / 2 : ℝ)..1, Complex.exp (c * (y : ℂ))) -
      4 * (∫ y in (1 / 2 : ℝ)..1, (y : ℂ) * Complex.exp (c * (y : ℂ))) := by
    have i1 : IntervalIntegrable (fun y : ℝ => (4 : ℂ) * Complex.exp (c * (y : ℂ))) volume (1 / 2) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun y : ℝ => (4 : ℂ) * ((y : ℂ) * Complex.exp (c * (y : ℂ)))) volume (1 / 2) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hy
    rw [fejerWindow_eq_four_sub hy.1 hy.2]
    push_cast; ring
  rw [hL, hR]
  have int_y0 : ∫ y in (0 : ℝ)..(1 / 2), (y : ℂ) * Complex.exp (c * (y : ℂ)) =
      (((1 / 2 : ℝ) : ℂ) / c - 1 / c ^ 2) * Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) -
      (((0 : ℝ) : ℂ) / c - 1 / c ^ 2) * Complex.exp (c * ((0 : ℝ) : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_mul_exp hc y)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have int_y1 : ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) * Complex.exp (c * (y : ℂ)) =
      (((1 : ℝ) : ℂ) / c - 1 / c ^ 2) * Complex.exp (c * ((1 : ℝ) : ℂ)) -
      (((1 / 2 : ℝ) : ℂ) / c - 1 / c ^ 2) * Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_mul_exp hc y)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have int_e1 : ∫ y in (1 / 2 : ℝ)..1, Complex.exp (c * (y : ℂ)) =
      Complex.exp (c * ((1 : ℝ) : ℂ)) / c - Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) / c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_exp_div hc y)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [int_y0, int_y1, int_e1]
  have hcsq : c ^ 2 = -((ξ : ℂ) ^ 2) := by
    dsimp only [c]; rw [mul_pow, Complex.I_sq]; ring
  have hexp_sq : Complex.exp (c * ((1 : ℝ) : ℂ)) = Complex.exp (c / 2) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hhalf : c * ((1 / 2 : ℝ) : ℂ) = c / 2 := by push_cast; ring
  have hzero : c * ((0 : ℝ) : ℂ) = 0 := by simp
  rw [hexp_sq, hhalf, hzero, Complex.exp_zero]
  have hxi : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  push_cast
  have halg : 4 * ((1 / 2 / c - 1 / c ^ 2) * Complex.exp (c / 2) - (0 / c - 1 / c ^ 2) * 1) +
      (4 * (Complex.exp (c / 2) ^ 2 / c - Complex.exp (c / 2) / c) -
        4 * ((1 / c - 1 / c ^ 2) * Complex.exp (c / 2) ^ 2 -
          (1 / 2 / c - 1 / c ^ 2) * Complex.exp (c / 2))) =
      (4 / c ^ 2) * (Complex.exp (c / 2) - 1) ^ 2 := by
    field_simp [hc]; ring
  rw [halg, hcsq]
  field_simp [hxi]

/-- Symmetry `fejerHat (-ξ) = star (fejerHat ξ)`. -/
lemma fejerHat_neg (ξ : ℝ) : fejerHat (-ξ) = starRingEnd ℂ (fejerHat ξ) := by
  unfold fejerHat
  rw [show starRingEnd ℂ (∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) =
      ∫ y in (0 : ℝ)..1, starRingEnd ℂ ((fejerWindow y : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) from
    (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (((Complex.continuous_ofReal.comp continuous_fejerWindow).mul (by fun_prop)).intervalIntegrable 0 1)).symm]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring_nf

/-- Elementary telescoping bound `∑_{R < r ≤ M} 1 / r² ≤ 1 / R` for `1 ≤ R`. -/
lemma sum_Ioc_inv_sq_le {R M : ℕ} (hR : 1 ≤ R) :
    ∑ r ∈ Finset.Ioc R M, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / (R : ℝ) := by
  by_cases hRM : R ≤ M
  · suffices h : ∑ r ∈ Finset.Ioc R M, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / (R : ℝ) - 1 / (M : ℝ) by
      linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hRm : R ≤ m
      · rw [Finset.sum_Ioc_succ_top hRm]
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; have h1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          rw [div_sub_div _ _ hm0.ne' h1.ne', div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos hm0 h1)]
          nlinarith
        linarith [ih hRm]
      · rw [show m + 1 = R by omega]; simp
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- Quadratic Fourier decay `‖fejerHat ξ‖ ≤ 16 / ξ²` for every `ξ ≠ 0`. -/
lemma norm_fejerHat_le_inv_sq {ξ : ℝ} (hξ : ξ ≠ 0) : ‖fejerHat ξ‖ ≤ 16 / ξ ^ 2 := by
  rw [fejerHat_eq_sq_of_ne_zero hξ, norm_mul, norm_pow, norm_div, norm_neg, norm_pow,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hunit : ‖Complex.exp (Complex.I * (ξ : ℂ) / 2)‖ = 1 := by
    rw [show Complex.I * (ξ : ℂ) / 2 = ((ξ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have htri : ‖Complex.exp (Complex.I * (ξ : ℂ) / 2) - 1‖ ≤ 2 := by
    linarith [norm_sub_le (Complex.exp (Complex.I * (ξ : ℂ) / 2)) 1, norm_one (α := ℂ)]
  have hsq : ‖Complex.exp (Complex.I * (ξ : ℂ) / 2) - 1‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (Complex.exp (Complex.I * (ξ : ℂ) / 2) - 1)]
  calc (4 / ξ ^ 2) * ‖Complex.exp (Complex.I * (ξ : ℂ) / 2) - 1‖ ^ 2
      ≤ (4 / ξ ^ 2) * 4 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 16 / ξ ^ 2 := by ring

/-! ## Section 2: Harmonic Sum Bounds and Squarefree Diagonal Lower Bound -/

/-- Upper bound `∑_{a < n ≤ b} 1 / n ≤ log (b / a) + 1` valid for all `0 < a ≤ b`. -/
lemma sum_Ioc_inv_le_log_any {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1 : ℝ) / (n : ℝ) ≤ Real.log (b / a) + 1 := by
  by_cases hb1 : b < 1
  · rw [Nat.floor_eq_zero.mpr hb1, Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    linarith [Real.log_nonneg ((one_le_div ha).mpr hab)]
  · push Not at hb1
    have htele : ∀ m k : ℕ, 1 ≤ m → m ≤ k →
        ∑ n ∈ Finset.Ioc m k, (1 : ℝ) / (n : ℝ) ≤ Real.log (k : ℝ) - Real.log (m : ℝ) := by
      intro m k hm hmk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hmk' : m ≤ k
        · rw [Finset.sum_Ioc_succ_top hmk']
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hexp : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((k + 1 : ℕ) : ℝ))) := by
            rw [show (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - 1 / ((k + 1 : ℕ) : ℝ) by
              push_cast; field_simp [hk1.ne']; ring]
            linarith [Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))]
          have hlog := Real.log_le_log (div_pos hk0 hk1) hexp
          rw [Real.log_div hk0.ne' hk1.ne', Real.log_exp] at hlog
          linarith [ih hmk']
        · rw [show m = k + 1 by omega]; simp
    by_cases ha1 : a < 1
    · have hfb1 : 1 ≤ ⌊b⌋₊ := Nat.le_floor (by exact_mod_cast hb1)
      rw [Nat.floor_eq_zero.mpr ha1,
        show Finset.Ioc 0 ⌊b⌋₊ = insert 1 (Finset.Ioc 1 ⌊b⌋₊) by ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have ht := htele 1 ⌊b⌋₊ le_rfl hfb1
      have hlog_fb : Real.log (⌊b⌋₊ : ℝ) ≤ Real.log b :=
        Real.log_le_log (by exact_mod_cast hfb1) (Nat.floor_le (by linarith))
      have hlog_ba : Real.log b ≤ Real.log (b / a) := by
        rw [Real.log_div (by linarith) ha.ne']; linarith [Real.log_nonpos ha.le ha1.le]
      simp only [Nat.cast_one, div_one, Real.log_one, sub_zero] at ht ⊢; linarith
    · push Not at ha1
      have hfa1 : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha1)
      by_cases heq : ⌊a⌋₊ = ⌊b⌋₊
      · rw [heq, Finset.Ioc_self, Finset.sum_empty]; linarith [Real.log_nonneg ((one_le_div ha).mpr hab)]
      · have hlt : ⌊a⌋₊ < ⌊b⌋₊ := lt_of_le_of_ne (Nat.floor_mono hab) heq
        rw [show Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = insert (⌊a⌋₊ + 1) (Finset.Ioc (⌊a⌋₊ + 1) ⌊b⌋₊) by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
        have ht := htele (⌊a⌋₊ + 1) ⌊b⌋₊ (by omega) hlt
        have hfirst : (1 : ℝ) / ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ ⌊a⌋₊ + 1)
        have hlog_hi : Real.log (⌊b⌋₊ : ℝ) ≤ Real.log b :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊b⌋₊)) (Nat.floor_le (by linarith))
        have hlog_lo : Real.log a ≤ Real.log ((⌊a⌋₊ + 1 : ℕ) : ℝ) :=
          Real.log_le_log ha (by push_cast; exact (Nat.lt_floor_add_one a).le)
        rw [Real.log_div (by linarith) ha.ne']; linarith

/-- Lower bound `log (b / a) - 1 ≤ ∑_{a < n ≤ b} 1 / n` for all `1 ≤ a ≤ b`. -/
lemma sum_Ioc_inv_ge_log {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (b / a) - 1 ≤ ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1 : ℝ) / (n : ℝ) := by
  have hlog_le_inv : ∀ n : ℕ, 1 ≤ n →
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiv : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
      push_cast; field_simp [hn0.ne']
    have hle : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      rw [hdiv]; linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    have hlog := Real.log_le_log (div_pos (by positivity) hn0) hle
    rw [Real.log_div (by positivity) hn0.ne', Real.log_exp] at hlog
    exact hlog
  have htele : ∀ m k : ℕ, 1 ≤ m → m ≤ k →
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.Ioc m k, (1 : ℝ) / (n : ℝ) := by
    intro m k hm hmk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hmk' : m ≤ k
      · rw [Finset.sum_Ioc_succ_top hmk']
        linarith [ih hmk', hlog_le_inv (k + 1) (by omega)]
      · have heq : m = k + 1 := by omega
        subst heq; simp
  have hfa1 : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha)
  have hfab : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have ht := htele ⌊a⌋₊ ⌊b⌋₊ hfa1 hfab
  have hlog_b : Real.log b ≤ Real.log ((⌊b⌋₊ + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log (by linarith)
    push_cast; exact (Nat.lt_floor_add_one b).le
  have hlog_a : Real.log ((⌊a⌋₊ + 1 : ℕ) : ℝ) - Real.log a ≤ 1 := by
    have hfa_le : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le (by linarith)
    have hstep : Real.log ((⌊a⌋₊ + 1 : ℕ) : ℝ) - Real.log (⌊a⌋₊ : ℝ) ≤ 1 / (⌊a⌋₊ : ℝ) :=
      hlog_le_inv ⌊a⌋₊ hfa1
    have hinv1 : (1 : ℝ) / (⌊a⌋₊ : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hfa1)]; exact_mod_cast hfa1
    have hlog_fa : Real.log (⌊a⌋₊ : ℝ) ≤ Real.log a :=
      Real.log_le_log (by exact_mod_cast hfa1) hfa_le
    linarith
  rw [Real.log_div (by linarith) (by linarith)]
  linarith

/-- Elementary upper bound `∑_{d=2}^M 1 / d² ≤ 97 / 144` via telescoping past `d = 4`. -/
lemma sum_inv_sq_from_two_le (M : ℕ) :
    ∑ d ∈ Finset.Icc 2 M, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 97 / 144 := by
  rcases le_or_gt M 4 with hM4 | hM4
  · calc ∑ d ∈ Finset.Icc 2 M, (1 : ℝ) / (d : ℝ) ^ 2
        ≤ ∑ d ∈ Finset.Icc (2 : ℕ) 4, (1 : ℝ) / (d : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hM4) fun _ _ _ => by positivity
      _ ≤ 97 / 144 := by rw [show Finset.Icc (2 : ℕ) 4 = {2, 3, 4} by decide]; norm_num
  · have hsplit : Finset.Icc 2 M = Finset.Icc 2 4 ∪ Finset.Ioc 4 M := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 2 4) (Finset.Ioc 4 M) :=
      Finset.disjoint_left.mpr fun d h1 h2 => by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : ∑ d ∈ Finset.Icc (2 : ℕ) 4, (1 : ℝ) / (d : ℝ) ^ 2 = 61 / 144 := by
      rw [show Finset.Icc (2 : ℕ) 4 = {2, 3, 4} by decide]; norm_num
    have htail : ∑ d ∈ Finset.Ioc 4 M, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 4 := by
      simpa using sum_Ioc_inv_sq_le (R := 4) (M := M) (by norm_num)
    linarith

/-- Logarithmic squarefree diagonal sum `∑_{N₁ < n ≤ N₂} μ(n)² / n`. -/
def logDiagSum (N₁ N₂ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊, ((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)

/-- **Squarefree Harmonic Lower Bound:** for all `1 ≤ N₁ ≤ N₂`,
`(3 / 10) * log (N₂ / N₁) - 2 ≤ ∑_{N₁ < n ≤ N₂} μ(n)² / n`. -/
theorem logDiagSum_ge {N₁ N₂ : ℝ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    (3 / 10 : ℝ) * Real.log (N₂ / N₁) - 2 ≤ logDiagSum N₁ N₂ := by
  unfold logDiagSum
  set M : ℕ := ⌊N₂⌋₊
  have hpt : ∀ n ∈ Finset.Ioc ⌊N₁⌋₊ M,
      (1 : ℝ) / (n : ℝ) - ∑ d ∈ Finset.Icc 2 M, (if d ^ 2 ∣ n then (1 : ℝ) / (n : ℝ) else 0) ≤
        ((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ) := by
    intro n hn
    have hn_pos : 0 < n := by
      have := (Finset.mem_Ioc.mp hn).1
      have : 1 ≤ ⌊N₁⌋₊ := Nat.le_floor (by exact_mod_cast hN₁)
      omega
    have hn_le : n ≤ M := (Finset.mem_Ioc.mp hn).2
    by_cases hsf : Squarefree n
    · have hmu : (ArithmeticFunction.moebius n : ℝ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [hmu]
      have hnn : 0 ≤ ∑ d ∈ Finset.Icc 2 M, (if d ^ 2 ∣ n then (1 : ℝ) / (n : ℝ) else 0) :=
        Finset.sum_nonneg fun d _ => by split_ifs <;> positivity
      linarith
    · rw [Squarefree] at hsf
      push Not at hsf
      obtain ⟨d, hd_mul, hd_nu⟩ := hsf
      have hd_ge2 : 2 ≤ d := by
        by_contra hlt
        interval_cases d
        · simp at hd_mul; omega
        · exact hd_nu isUnit_one
      have hd_sq : d ^ 2 ∣ n := by rwa [sq]
      have hd_le : d ≤ M := by
        have h1 : d ≤ d ^ 2 := by nlinarith
        exact le_trans h1 (le_trans (Nat.le_of_dvd hn_pos hd_sq) hn_le)
      have hd_mem : d ∈ Finset.Icc 2 M := Finset.mem_Icc.mpr ⟨hd_ge2, hd_le⟩
      have hge : (1 : ℝ) / (n : ℝ) ≤
          ∑ k ∈ Finset.Icc 2 M, (if k ^ 2 ∣ n then (1 : ℝ) / (n : ℝ) else 0) := by
        have hsingle := Finset.single_le_sum
          (f := fun k => if k ^ 2 ∣ n then (1 : ℝ) / (n : ℝ) else 0)
          (fun k _ => by split_ifs <;> positivity) hd_mem
        simpa [hd_sq] using hsingle
      have hrhs_nn : 0 ≤ ((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ) := by positivity
      linarith
  have hsum_ge := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at hsum_ge
  have hbad : ∀ d ∈ Finset.Icc 2 M,
      ∑ n ∈ Finset.Ioc ⌊N₁⌋₊ M, (if d ^ 2 ∣ n then (1 : ℝ) / (n : ℝ) else 0) ≤
        ((1 : ℝ) / (d : ℝ) ^ 2) * (Real.log (N₂ / N₁) + 1) := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    rw [← Finset.sum_filter]
    have hbij : ∑ n ∈ (Finset.Ioc ⌊N₁⌋₊ M).filter (fun n => d ^ 2 ∣ n), (1 : ℝ) / (n : ℝ) ≤
        ∑ m ∈ Finset.Ioc ⌊N₁ / (d : ℝ) ^ 2⌋₊ ⌊N₂ / (d : ℝ) ^ 2⌋₊,
          ((1 : ℝ) / (d : ℝ) ^ 2) * ((1 : ℝ) / (m : ℝ)) := by
      have himg : ((Finset.Ioc ⌊N₁⌋₊ M).filter (fun n => d ^ 2 ∣ n)).image (fun n => n / d ^ 2) ⊆
          Finset.Ioc ⌊N₁ / (d : ℝ) ^ 2⌋₊ ⌊N₂ / (d : ℝ) ^ 2⌋₊ := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        rcases Finset.mem_filter.mp hn with ⟨hnI, hdvd⟩
        rcases Finset.mem_Ioc.mp hnI with ⟨hn1, hn2⟩
        rw [Finset.mem_Ioc]
        have hmul : d ^ 2 * (n / d ^ 2) = n := Nat.mul_div_cancel' hdvd
        have hn1_real : N₁ < (n : ℝ) := (Nat.floor_lt (by linarith)).mp hn1
        have hn2_real : (n : ℝ) ≤ N₂ := le_trans (by exact_mod_cast hn2) (Nat.floor_le (by linarith))
        have hcast : (d : ℝ) ^ 2 * ((n / d ^ 2 : ℕ) : ℝ) = (n : ℝ) := by
          have h1 : ((d ^ 2 * (n / d ^ 2) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
          simpa [Nat.cast_mul, Nat.cast_pow] using h1
        constructor
        · rw [Nat.floor_lt (div_nonneg (by linarith) hd2_pos.le)]
          rw [div_lt_iff₀ hd2_pos]
          linarith
        · rw [Nat.le_floor_iff (div_nonneg (by linarith) hd2_pos.le)]
          rw [le_div_iff₀ hd2_pos]
          linarith
      have hinj : Set.InjOn (fun n => n / d ^ 2)
          (((Finset.Ioc ⌊N₁⌋₊ M).filter (fun n => d ^ 2 ∣ n)) : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ hdiv
        dsimp only at hdiv
        have h1 : d ^ 2 ∣ n₁ := (Finset.mem_filter.mp hn₁).2
        have h2 : d ^ 2 ∣ n₂ := (Finset.mem_filter.mp hn₂).2
        calc n₁ = d ^ 2 * (n₁ / d ^ 2) := (Nat.mul_div_cancel' h1).symm
          _ = d ^ 2 * (n₂ / d ^ 2) := by rw [hdiv]
          _ = n₂ := Nat.mul_div_cancel' h2
      have hrew : ∑ n ∈ (Finset.Ioc ⌊N₁⌋₊ M).filter (fun n => d ^ 2 ∣ n), (1 : ℝ) / (n : ℝ) =
          ∑ m ∈ ((Finset.Ioc ⌊N₁⌋₊ M).filter (fun n => d ^ 2 ∣ n)).image (fun n : ℕ => n / d ^ 2),
            ((1 : ℝ) / (d : ℝ) ^ 2) * ((1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hdvd : d ^ 2 ∣ n := (Finset.mem_filter.mp hn).2
        have hmul : (n : ℝ) = (d : ℝ) ^ 2 * ((n / d ^ 2 : ℕ) : ℝ) := by
          have h1 : (n : ℝ) = ((d ^ 2 * (n / d ^ 2) : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
          simpa [Nat.cast_mul, Nat.cast_pow] using h1
        rw [hmul]; ring
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
    refine hbij.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hlog_eq : (N₂ / (d : ℝ) ^ 2) / (N₁ / (d : ℝ) ^ 2) = N₂ / N₁ := by
      field_simp [hd2_pos.ne']
    have hinv := sum_Ioc_inv_le_log_any (a := N₁ / (d : ℝ) ^ 2) (b := N₂ / (d : ℝ) ^ 2)
      (div_pos (by linarith) hd2_pos) (div_le_div_of_nonneg_right hN hd2_pos.le)
    rwa [hlog_eq] at hinv
  have hbad_sum : ∑ d ∈ Finset.Icc 2 M,
      ∑ n ∈ Finset.Ioc ⌊N₁⌋₊ M, (if d ^ 2 ∣ n then (1 : ℝ) / (n : ℝ) else 0) ≤
      (97 / 144 : ℝ) * (Real.log (N₂ / N₁) + 1) := by
    calc ∑ d ∈ Finset.Icc 2 M,
          ∑ n ∈ Finset.Ioc ⌊N₁⌋₊ M, (if d ^ 2 ∣ n then (1 : ℝ) / (n : ℝ) else 0)
        ≤ ∑ d ∈ Finset.Icc 2 M, ((1 : ℝ) / (d : ℝ) ^ 2) * (Real.log (N₂ / N₁) + 1) :=
          Finset.sum_le_sum hbad
      _ = (∑ d ∈ Finset.Icc 2 M, (1 : ℝ) / (d : ℝ) ^ 2) * (Real.log (N₂ / N₁) + 1) := by
          rw [← Finset.sum_mul]
      _ ≤ (97 / 144 : ℝ) * (Real.log (N₂ / N₁) + 1) := by
          have hlog_nn : 0 ≤ Real.log (N₂ / N₁) := Real.log_nonneg ((one_le_div (by linarith)).mpr hN)
          exact mul_le_mul_of_nonneg_right (sum_inv_sq_from_two_le M) (by linarith)
  have hmain := sum_Ioc_inv_ge_log hN₁ hN
  have hlog_nn : 0 ≤ Real.log (N₂ / N₁) := Real.log_nonneg ((one_le_div (by linarith)).mpr hN)
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `fejerWindow`, `fejerHat`, and `logDiagSum_ge` instantiate cleanly. -/
example :
    (∫ y in (0 : ℝ)..1, fejerWindow y) = 1 ∧
    ‖fejerHat 4‖ ≤ 1 ∧
    (3 / 10 : ℝ) * Real.log (100 / 10) - 2 ≤ logDiagSum 10 100 :=
  ⟨integral_fejerWindow, norm_fejerHat_le_one 4, logDiagSum_ge (by norm_num) (by norm_num)⟩

end HardGapBarrier1.ShellLowerBound
