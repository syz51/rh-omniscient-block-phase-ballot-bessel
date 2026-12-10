/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import FormalMath.Zeta23.WeilEF.GoodHeights
import FormalMath.Zeta23.WeilEF.VerticalLinePart1
import FormalMath.Zeta23.RvM.CountByIntegral
import FormalMath.Zeta23.ZetaReflect
import FormalMath.Zeta23.FromPNTPlus.ResidueCalcPart1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Track 3A — Landau–Gonek Part 2A: Exponential Weight & Single-Pole Rectangular Detour

Pure-Mathlib contour-geometry helpers for `T3A_GonekPart2B_Horiz`:
1. `xPow x s := exp (s * log x)`, `gonekC x := 1 + 1 / (2 + log x) ∈ (1, 3 / 2)`, and log-log floors.
2. `pole_horiz_integral_le`: universal unit-height rectangular-detour bound for a single simple pole.
3. `close_zeros_reflect_eq`: reflection bijection `ρ ↦ 1 - ρ` between partial-fraction zeros near
   `1/2 + i T` and `1/2 - i T`.
4. `horiz_regular_part_bound`: `O(log (T + 3))` bound for the regular part of `Λ'/Λ` on `[1/2, c]`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set

namespace HardGapBarrier1.LandauGonek

noncomputable section

/-! ## 1. Weight `xPow`, Abscissa `gonekC`, and Log-Log Floor -/

/-- Entire complex exponential weight `x^s := exp(s * log x)` for real `x > 0`. -/
def xPow (x : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s * ((Real.log x : ℝ) : ℂ))

lemma xPow_eq_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) : xPow x s = (x : ℂ) ^ s := by
  unfold xPow
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

lemma differentiable_xPow (x : ℝ) : Differentiable ℂ (xPow x) := fun _ =>
  (differentiableAt_id.mul_const _).cexp

lemma norm_xPow {x : ℝ} (hx : 0 < x) (s : ℂ) : ‖xPow x s‖ = x ^ s.re := by
  unfold xPow
  rw [Complex.norm_exp, Real.rpow_def_of_pos hx]
  congr 1
  simp [Complex.mul_re, mul_comm]

lemma xPow_add (x : ℝ) (s t : ℂ) : xPow x (s + t) = xPow x s * xPow x t := by
  unfold xPow
  rw [add_mul, Complex.exp_add]

/-- Choice of abscissa `c(x) = 1 + 1 / (2 + log x) ∈ (1, 3/2)` for all `x > 1`. -/
def gonekC (x : ℝ) : ℝ :=
  1 + 1 / (2 + Real.log x)

lemma gonekC_gt_one {x : ℝ} (hx : 1 < x) : 1 < gonekC x := by
  unfold gonekC
  have hlog : 0 < Real.log x := Real.log_pos hx
  linarith [show (0 : ℝ) < 1 / (2 + Real.log x) by positivity]

lemma gonekC_lt_three_halves {x : ℝ} (hx : 1 < x) : gonekC x < 3 / 2 := by
  unfold gonekC
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hlt : 1 / (2 + Real.log x) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  linarith

lemma rpow_gonekC_le {x : ℝ} (hx : 1 < x) : x ^ gonekC x ≤ Real.exp 1 * x := by
  have hxpos : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [gonekC, Real.rpow_add hxpos, Real.rpow_one, Real.rpow_def_of_pos hxpos]
  have hfrac : Real.log x * (1 / (2 + Real.log x)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hexp : Real.exp (Real.log x * (1 / (2 + Real.log x))) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hfrac
  nlinarith

lemma rpow_one_sub_gonekC_le {x : ℝ} (hx : 1 < x) : x ^ (1 - gonekC x) ≤ 1 := by
  have hc := gonekC_gt_one hx
  exact Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)

/-- Universal lower bound `1 / 15 ≤ log (log (3 * x))` for all `x ≥ 1`. -/
lemma one_div_fifteen_le_log_log_three_mul {x : ℝ} (hx : 1 ≤ x) :
    (1 / 15 : ℝ) ≤ Real.log (Real.log (3 * x)) := by
  have he := Real.exp_one_lt_d9
  have he12 : Real.exp (1 / 12 : ℝ) ≤ 109 / 100 := by
    have hpow : Real.exp (1 / 12 : ℝ) ^ 12 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h12 : Real.exp 1 ≤ (109 / 100 : ℝ) ^ 12 := by norm_num; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by norm_num) (hpow.le.trans h12)
  have h13_12 : Real.exp (13 / 12 : ℝ) ≤ 3 := by
    have hadd : Real.exp (13 / 12 : ℝ) = Real.exp 1 * Real.exp (1 / 12 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hadd]
    nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 12 : ℝ)]
  have hlog3 : (13 / 12 : ℝ) ≤ Real.log (3 * x) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have he15 : Real.exp (1 / 15 : ℝ) ≤ 13 / 12 := by
    have hpow : Real.exp (1 / 15 : ℝ) ^ 15 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h15 : Real.exp 1 ≤ (13 / 12 : ℝ) ^ 15 := by norm_num; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 15 ≠ 0) (by norm_num) (hpow.le.trans h15)
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact he15.trans hlog3

lemma log_two_div_gonekC_sub_one_le {x : ℝ} (hx : 1 < x) :
    Real.log (2 / (gonekC x - 1)) ≤ 40 * Real.log (Real.log (3 * x)) := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hden : 2 / (gonekC x - 1) = 2 * (2 + Real.log x) := by
    unfold gonekC; field_simp; ring
  rw [hden]
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have h3x : 2 * (2 + Real.log x) ≤ 6 * Real.log (3 * x) := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have hlog3x_pos : 0 < Real.log (3 * x) := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have hlog6 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hll := one_div_fifteen_le_log_log_three_mul hx.le
  calc Real.log (2 * (2 + Real.log x))
      ≤ Real.log (6 * Real.log (3 * x)) := Real.log_le_log (by positivity) h3x
    _ = Real.log 6 + Real.log (Real.log (3 * x)) := Real.log_mul (by norm_num) hlog3x_pos.ne'
    _ ≤ 40 * Real.log (Real.log (3 * x)) := by linarith

/-! ## 2. Universal Single-Pole Rectangular-Detour Lemma -/

private lemma integral_inv_add_le_log {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ u in (0 : ℝ)..1, (δ + u)⁻¹ ≤ Real.log (2 / δ) := by
  have hcont : ContinuousOn (fun u : ℝ => (δ + u)⁻¹) (Set.uIcc 0 1) := by
    apply ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    exact ne_of_gt (by dsimp; linarith [hu.1])
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.log (δ + t)) (δ + u)⁻¹ u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hpos : 0 < δ + u := by linarith [hu.1]
    have h1 := ((hasDerivAt_id u).const_add δ).log hpos.ne'
    simpa [one_div] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    add_zero, ← Real.log_div (by linarith) hδ.ne']
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)

/-- **Universal single-pole horizontal integral bound via unit-height rectangular detour:**
for any entire `w` bounded by `M ≥ 0` on `[a, b] × [T - 1, T + 1]`, and any pole `ρ` with
`ρ.im ≠ T` and edge clearances `δ_a, δ_b ∈ (0, 1]` satisfying `δ_a ≤ max |ρ.re - a| |ρ.im - T|`
and `δ_b ≤ max |ρ.re - b| |ρ.im - T|`:
`‖∫ σ in a..b, w (σ + T * I) / (σ + T * I - ρ)‖ ≤ M * ((b - a) + 2 log(2/δ_a) + 2 log(2/δ_b))`. -/
theorem pole_horiz_integral_le {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    {a b T M δa δb : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hδa0 : 0 < δa) (hδa1 : δa ≤ 1) (hδb0 : 0 < δb) (hδb1 : δb ≤ 1)
    (hwM : ∀ σ t : ℝ, a ≤ σ → σ ≤ b → |t - T| ≤ 1 → ‖w ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M)
    {ρ : ℂ} (hρim : ρ.im ≠ T)
    (hca : δa ≤ max |ρ.re - a| |ρ.im - T|)
    (hcb : δb ≤ max |ρ.re - b| |ρ.im - T|) :
    ‖∫ σ in a..b, w ((σ : ℂ) + (T : ℂ) * I) / ((σ : ℂ) + (T : ℂ) * I - ρ)‖ ≤
      M * ((b - a) + 2 * Real.log (2 / δa) + 2 * Real.log (2 / δb)) := by
  let f : ℂ → ℂ := fun s => w s / (s - ρ)
  have hvert : ∀ (σ₀ δ : ℝ) (sgn : ℝ),
      a ≤ σ₀ → σ₀ ≤ b → 0 < δ → δ ≤ 1 → δ ≤ max |ρ.re - σ₀| |ρ.im - T| →
      (sgn = 1 ∧ ρ.im < T ∨ sgn = -1 ∧ T < ρ.im) →
      ‖∫ u in (0 : ℝ)..1, f ((σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I)‖ ≤
        M * (2 * Real.log (2 / δ)) := by
    intro σ₀ δ sgn hσa hσb hδ0 hδ1 hc hsgn
    have hnorm : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖f ((σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I)‖ ≤ 2 * M * (δ + u)⁻¹ := by
      intro u hu
      rw [Set.uIoc_of_le (by norm_num)] at hu
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2
      have habs_t : |(T + sgn * u) - T| ≤ 1 := by
        rcases hsgn with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [abs_of_nonneg hu0, hu1]
      have hw_le : ‖w ((σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I)‖ ≤ M :=
        hwM σ₀ (T + sgn * u) hσa hσb habs_t
      have hden_ge : (δ + u) / 2 ≤ ‖(σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I - ρ‖ := by
        set A := |ρ.re - σ₀|
        set h := |ρ.im - T|
        have hre : |((σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I - ρ).re| = A := by
          simp [A, abs_sub_comm]
        have him : |((σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I - ρ).im| = h + u := by
          simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          rcases hsgn with ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩
          · rw [abs_of_nonneg (by linarith), show h = T - ρ.im from by
              simp only [h]; rw [abs_sub_comm, abs_of_pos (by linarith)]]
            ring
          · rw [abs_of_nonpos (by linarith), show h = ρ.im - T from by
              simp only [h]; rw [abs_of_pos (by linarith)]]
            ring
        have hre_le := Complex.abs_re_le_norm ((σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I - ρ)
        have him_le := Complex.abs_im_le_norm ((σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I - ρ)
        rw [hre] at hre_le; rw [him] at him_le
        rcases le_max_iff.mp hc with hA | hh
        · linarith [hre_le, him_le, abs_nonneg (ρ.im - T)]
        · linarith [him_le]
      have hden_pos : 0 < (δ + u) / 2 := by positivity
      calc ‖f ((σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I)‖
          = ‖w ((σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I)‖ /
              ‖(σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I - ρ‖ := norm_div _ _
        _ ≤ M / ((δ + u) / 2) := div_le_div₀ hM hw_le hden_pos hden_ge
        _ = 2 * M * (δ + u)⁻¹ := by field_simp
    have hint_g : IntervalIntegrable (fun u : ℝ => 2 * M * (δ + u)⁻¹) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
      intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu; exact ne_of_gt (by dsimp; linarith [hu.1])
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
      (Filter.Eventually.of_forall hnorm) hint_g
    calc ‖∫ u in (0 : ℝ)..1, f ((σ₀ : ℂ) + ((T + sgn * u : ℝ) : ℂ) * I)‖
        ≤ ∫ u in (0 : ℝ)..1, 2 * M * (δ + u)⁻¹ := hnorm_int
      _ = 2 * M * ∫ u in (0 : ℝ)..1, (δ + u)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * M * Real.log (2 / δ) :=
          mul_le_mul_of_nonneg_left (integral_inv_add_le_log hδ0 hδ1) (by positivity)
      _ = M * (2 * Real.log (2 / δ)) := by ring
  rcases lt_or_gt_of_ne hρim with hlt | hgt
  · have hdiff : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc T (T + 1)) := by
      intro s hs
      rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : T ≤ T + 1)] at hs
      have hne : s - ρ ≠ 0 := fun h => by
        have := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.zero_im] at this
        linarith [hs.2.1]
      exact ((hw s).div (differentiableAt_id.sub_const ρ) hne).differentiableWithinAt
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((a : ℂ) + (T : ℂ) * I) ((b : ℂ) + ((T + 1 : ℝ) : ℂ) * I) (by simpa using hdiff)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, smul_eq_mul] at hC
    have heq : (∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * I)) =
        (∫ σ in a..b, f ((σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I))
        - I * (∫ t in T..(T + 1), f ((b : ℂ) + (t : ℂ) * I))
        + I * (∫ t in T..(T + 1), f ((a : ℂ) + (t : ℂ) * I)) := by
      push_cast at hC ⊢; linear_combination hC
    rw [heq]
    have htop : ‖∫ σ in a..b, f ((σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I)‖ ≤ M * (b - a) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
        (f := fun σ : ℝ => f ((σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I)) fun σ hσ => by
          rw [Set.uIoc_of_le hab] at hσ
          have hw_le := hwM σ (T + 1) hσ.1.le hσ.2 (by simp)
          have hden : (1 : ℝ) ≤ ‖(σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I - ρ‖ := by
            have := Complex.abs_im_le_norm ((σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I - ρ)
            simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
              zero_add] at this
            rw [abs_of_pos (by linarith)] at this; linarith
          calc ‖f ((σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I)‖
              = ‖w ((σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I)‖ / ‖(σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I - ρ‖ :=
                norm_div _ _
            _ ≤ M / 1 := div_le_div₀ hM hw_le zero_lt_one hden
            _ = M := div_one M
      rwa [abs_of_nonneg (by linarith)] at hle
    have hshift : ∀ σ₀ : ℝ,
        ∫ t in T..(T + 1), f ((σ₀ : ℂ) + (t : ℂ) * I) =
          ∫ u in (0 : ℝ)..1, f ((σ₀ : ℂ) + ((T + 1 * u : ℝ) : ℂ) * I) := fun σ₀ => by
      have h := intervalIntegral.integral_comp_add_left
        (fun t : ℝ => f ((σ₀ : ℂ) + (t : ℂ) * I)) T (a := 0) (b := 1)
      simpa [add_zero, one_mul] using h.symm
    have hR := hvert b δb 1 hab le_rfl hδb0 hδb1 hcb (Or.inl ⟨rfl, hlt⟩)
    have hL := hvert a δa 1 le_rfl hab hδa0 hδa1 hca (Or.inl ⟨rfl, hlt⟩)
    rw [← hshift b] at hR; rw [← hshift a] at hL
    calc ‖(∫ σ in a..b, f ((σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I))
          - I * (∫ t in T..(T + 1), f ((b : ℂ) + (t : ℂ) * I))
          + I * (∫ t in T..(T + 1), f ((a : ℂ) + (t : ℂ) * I))‖
        ≤ ‖∫ σ in a..b, f ((σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I)‖
          + ‖I * ∫ t in T..(T + 1), f ((b : ℂ) + (t : ℂ) * I)‖
          + ‖I * ∫ t in T..(T + 1), f ((a : ℂ) + (t : ℂ) * I)‖ := by
          have s1 := norm_add_le
            ((∫ σ in a..b, f ((σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I)) -
              I * ∫ t in T..(T + 1), f ((b : ℂ) + (t : ℂ) * I))
            (I * ∫ t in T..(T + 1), f ((a : ℂ) + (t : ℂ) * I))
          have s2 := norm_sub_le (∫ σ in a..b, f ((σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I))
            (I * ∫ t in T..(T + 1), f ((b : ℂ) + (t : ℂ) * I))
          linarith
      _ = ‖∫ σ in a..b, f ((σ : ℂ) + ((T + 1 : ℝ) : ℂ) * I)‖
          + ‖∫ t in T..(T + 1), f ((b : ℂ) + (t : ℂ) * I)‖
          + ‖∫ t in T..(T + 1), f ((a : ℂ) + (t : ℂ) * I)‖ := by
          simp only [norm_mul, Complex.norm_I, one_mul]
      _ ≤ M * (b - a) + M * (2 * Real.log (2 / δb)) + M * (2 * Real.log (2 / δa)) := by linarith
      _ = M * ((b - a) + 2 * Real.log (2 / δa) + 2 * Real.log (2 / δb)) := by ring
  · have hdiff : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc (T - 1) T) := by
      intro s hs
      rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : T - 1 ≤ T)] at hs
      have hne : s - ρ ≠ 0 := fun h => by
        have := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.zero_im] at this
        linarith [hs.2.2]
      exact ((hw s).div (differentiableAt_id.sub_const ρ) hne).differentiableWithinAt
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((a : ℂ) + ((T - 1 : ℝ) : ℂ) * I) ((b : ℂ) + (T : ℂ) * I) (by simpa using hdiff)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, smul_eq_mul] at hC
    have heq : (∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * I)) =
        (∫ σ in a..b, f ((σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I))
        + I * (∫ t in (T - 1)..T, f ((b : ℂ) + (t : ℂ) * I))
        - I * (∫ t in (T - 1)..T, f ((a : ℂ) + (t : ℂ) * I)) := by
      push_cast at hC ⊢; linear_combination -hC
    rw [heq]
    have hbot : ‖∫ σ in a..b, f ((σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I)‖ ≤ M * (b - a) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
        (f := fun σ : ℝ => f ((σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I)) fun σ hσ => by
          rw [Set.uIoc_of_le hab] at hσ
          have hw_le := hwM σ (T - 1) hσ.1.le hσ.2 (by simp)
          have hden : (1 : ℝ) ≤ ‖(σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I - ρ‖ := by
            have := Complex.abs_im_le_norm ((σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I - ρ)
            simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
              zero_add] at this
            rw [abs_of_neg (by linarith)] at this; linarith
          calc ‖f ((σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I)‖
              = ‖w ((σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I)‖ / ‖(σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I - ρ‖ :=
                norm_div _ _
            _ ≤ M / 1 := div_le_div₀ hM hw_le zero_lt_one hden
            _ = M := div_one M
      rwa [abs_of_nonneg (by linarith)] at hle
    have hshift : ∀ σ₀ : ℝ,
        ∫ t in (T - 1)..T, f ((σ₀ : ℂ) + (t : ℂ) * I) =
          ∫ u in (0 : ℝ)..1, f ((σ₀ : ℂ) + ((T + (-1) * u : ℝ) : ℂ) * I) := fun σ₀ => by
      have h := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ => f ((σ₀ : ℂ) + (t : ℂ) * I)) T (a := 0) (b := 1)
      have h2 : (∫ u in (0 : ℝ)..1, f ((σ₀ : ℂ) + ((T + (-1) * u : ℝ) : ℂ) * I)) =
          ∫ u in (0 : ℝ)..1, f ((σ₀ : ℂ) + ((T - u : ℝ) : ℂ) * I) :=
        intervalIntegral.integral_congr fun u _ => by congr 2; push_cast; ring
      rw [h2, h, sub_zero]
    have hR := hvert b δb (-1) hab le_rfl hδb0 hδb1 hcb (Or.inr ⟨rfl, hgt⟩)
    have hL := hvert a δa (-1) le_rfl hab hδa0 hδa1 hca (Or.inr ⟨rfl, hgt⟩)
    rw [← hshift b] at hR; rw [← hshift a] at hL
    calc ‖(∫ σ in a..b, f ((σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I))
          + I * (∫ t in (T - 1)..T, f ((b : ℂ) + (t : ℂ) * I))
          - I * (∫ t in (T - 1)..T, f ((a : ℂ) + (t : ℂ) * I))‖
        ≤ ‖∫ σ in a..b, f ((σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I)‖
          + ‖I * ∫ t in (T - 1)..T, f ((b : ℂ) + (t : ℂ) * I)‖
          + ‖I * ∫ t in (T - 1)..T, f ((a : ℂ) + (t : ℂ) * I)‖ := by
          have s1 := norm_sub_le
            ((∫ σ in a..b, f ((σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I)) +
              I * ∫ t in (T - 1)..T, f ((b : ℂ) + (t : ℂ) * I))
            (I * ∫ t in (T - 1)..T, f ((a : ℂ) + (t : ℂ) * I))
          have s2 := norm_add_le (∫ σ in a..b, f ((σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I))
            (I * ∫ t in (T - 1)..T, f ((b : ℂ) + (t : ℂ) * I))
          linarith
      _ = ‖∫ σ in a..b, f ((σ : ℂ) + ((T - 1 : ℝ) : ℂ) * I)‖
          + ‖∫ t in (T - 1)..T, f ((b : ℂ) + (t : ℂ) * I)‖
          + ‖∫ t in (T - 1)..T, f ((a : ℂ) + (t : ℂ) * I)‖ := by
          simp only [norm_mul, Complex.norm_I, one_mul]
      _ ≤ M * (b - a) + M * (2 * Real.log (2 / δb)) + M * (2 * Real.log (2 / δa)) := by linarith
      _ = M * ((b - a) + 2 * Real.log (2 / δa) + 2 * Real.log (2 / δb)) := by ring

/-! ## 3. Reflection Bijection for Close Zeros & Regular-Part Bound -/

/-- Predicates for zeros close to `1/2 + i y`. -/
def isCloseZero (y : ℝ) (ρ : ℂ) : Prop :=
  |ρ.re - 1 / 2| ≤ 1 / 20 ∧ |ρ.im - y| ≤ 1 / 10

lemma close_zeros_reflect_eq {T : ℝ} {Zp Zm : Finset ℂ}
    (hZp_set : (Zp : Set ℂ) = {ρ ∈ Metric.closedBall (2 + (T : ℂ) * I) (22 / 25 * (91 / 50)) | riemannZeta ρ = 0})
    (hZm_set : (Zm : Set ℂ) = {ρ ∈ Metric.closedBall (2 + ((-T : ℝ) : ℂ) * I) (22 / 25 * (91 / 50)) | riemannZeta ρ = 0}) :
    Zm.filter (isCloseZero (-T)) = (Zp.filter (isCloseZero T)).image (fun ρ => 1 - ρ) := by
  have h1sub_zero : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → riemannZeta (1 - ρ) = 0 := fun ρ hnt => by
    have hne1 : ρ ≠ 1 := hnt.not_trivial.2
    have hne_nat : ∀ n : ℕ, ρ ≠ -n := fun n h => by
      have := hnt.2.1; rw [h] at this; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [riemannZeta_one_sub hne_nat hne1, hnt.1, mul_zero]
  have hball_refl : ∀ (y : ℝ) (ρ : ℂ), |ρ.re - 1 / 2| ≤ 1 / 20 → |ρ.im - y| ≤ 1 / 10 →
      1 - ρ ∈ Metric.closedBall (2 + ((-y : ℝ) : ℂ) * I) (22 / 25 * (91 / 50)) := by
    intro y ρ hre him
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hre' : ((1 - ρ) - (2 + ((-y : ℝ) : ℂ) * I)).re = -(1 + ρ.re) := by simp; ring
    have him' : ((1 - ρ) - (2 + ((-y : ℝ) : ℂ) * I)).im = y - ρ.im := by simp; ring
    have h1 : |((1 - ρ) - (2 + ((-y : ℝ) : ℂ) * I)).re| ≤ 31 / 20 := by
      rw [hre', abs_neg]; rw [abs_le] at hre; rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : |((1 - ρ) - (2 + ((-y : ℝ) : ℂ) * I)).im| ≤ 1 / 10 := by
      rw [him', abs_sub_comm]; exact him
    have hsq : ‖(1 - ρ) - (2 + ((-y : ℝ) : ℂ) * I)‖ ^ 2 ≤ (22 / 25 * (91 / 50)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hr2 : ((1 - ρ) - (2 + ((-y : ℝ) : ℂ) * I)).re ^ 2 ≤ (31 / 20 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hi2 : ((1 - ρ) - (2 + ((-y : ℝ) : ℂ) * I)).im ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq
  ext w
  constructor
  · intro hw
    obtain ⟨hwZm, hre, him⟩ := Finset.mem_filter.mp hw
    have hm : w ∈ (Zm : Set ℂ) := hwZm
    rw [hZm_set] at hm
    have hnt := Zeta23.WeilEF.isNontrivialZero_of_mem_closedBall (by norm_num) hm.1 hm.2
    have hball := hball_refl (-T) w hre him
    rw [neg_neg] at hball
    have hmemZp : 1 - w ∈ Zp := by
      rw [← Finset.mem_coe, hZp_set]; exact ⟨hball, h1sub_zero w hnt⟩
    have hmemSp : 1 - w ∈ Zp.filter (isCloseZero T) := by
      refine Finset.mem_filter.mpr ⟨hmemZp, ?_, ?_⟩
      · simp only [Complex.sub_re, Complex.one_re]
        rw [show 1 - w.re - 1 / 2 = -(w.re - 1 / 2) by ring, abs_neg]; exact hre
      · simp only [Complex.sub_im, Complex.one_im]
        rw [show 0 - w.im - T = -(w.im - -T) by ring, abs_neg]; exact him
    exact Finset.mem_image.mpr ⟨1 - w, hmemSp, by ring⟩
  · intro hw
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hρZp, hre, him⟩ := Finset.mem_filter.mp hρ
    have hm : ρ ∈ (Zp : Set ℂ) := hρZp
    rw [hZp_set] at hm
    have hnt := Zeta23.WeilEF.isNontrivialZero_of_mem_closedBall (by norm_num) hm.1 hm.2
    have hmemZm : 1 - ρ ∈ Zm := by
      rw [← Finset.mem_coe, hZm_set]; exact ⟨hball_refl T ρ hre him, h1sub_zero ρ hnt⟩
    refine Finset.mem_filter.mpr ⟨hmemZm, ?_, ?_⟩
    · simp only [Complex.sub_re, Complex.one_re]
      rw [show 1 - ρ.re - 1 / 2 = -(ρ.re - 1 / 2) by ring, abs_neg]; exact hre
    · simp only [Complex.sub_im, Complex.one_im]
      rw [show 0 - ρ.im - -T = -(ρ.im - T) by ring, abs_neg]; exact him

/-- Pointwise regular-part bound for `Λ'/Λ(u + i y) - ∑_{ρ ∈ Z} m_ρ / (u + i y - ρ)`
on `u ∈ [1/2, c]` when `y = ±T`, `T ≥ 7`. -/
lemma horiz_regular_part_bound {T c Cpf Cψ : ℝ} (hT : 7 ≤ T) (hc2 : c < 3 / 2)
    (hCψ : 0 < Cψ)
    (hψ : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 1 → ‖Complex.digamma s‖ ≤ Cψ * Real.log (2 + |s.im|))
    (hzf : ∀ s : ℂ, (s.im = T ∨ s.im = -T) → 1 / 2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0)
    {y : ℝ} {Z : Finset ℂ} (hy : y = T ∨ y = -T)
    (hpf_y : ∀ s ∈ Metric.closedBall (2 + (y : ℂ) * I) (3 / 2), riemannZeta s ≠ 0 →
      ‖logDeriv riemannZeta s - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖ ≤
        Cpf * Real.log (T + 3))
    {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ c) :
    ‖logDeriv completedRiemannZeta ((u : ℂ) + (y : ℂ) * I) -
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + (y : ℂ) * I - ρ)‖ ≤
      (Real.log Real.pi / 2 + Cψ + Cpf) * Real.log (T + 3) := by
  have hlogπ : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hlogT1 : (1 : ℝ) ≤ Real.log (T + 3) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  set s : ℂ := (u : ℂ) + (y : ℂ) * I
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.im h
    simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.one_im] at this
    rcases hy with rfl | rfl <;> linarith
  have hζ : riemannZeta s ≠ 0 :=
    hzf s (by rcases hy with rfl | rfl <;> simp [s]) (by simp [s]; linarith) (by simp [s]; linarith)
  have hre0 : 0 < s.re := by simp [s]; linarith
  rw [Zeta23.WeilEF.logDeriv_completedZeta s hs1 hζ hre0, Zeta23.WeilEF.logDeriv_Gammaℝ hre0]
  have hball : s ∈ Metric.closedBall (2 + (y : ℂ) * I) (3 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : s - (2 + (y : ℂ) * I) = ((u - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [s]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hpf_s := hpf_y s hball hζ
  have hψs := hψ (s / 2) (by simp [s]; linarith) (by simp [s]; linarith)
  have hlog2 : Real.log (2 + |(s / 2).im|) ≤ Real.log (T + 3) := by
    have him : |(s / 2).im| = T / 2 := by
      have : (s / 2).im = y / 2 := by simp [s]
      rw [this, abs_div, abs_two]
      rcases hy with hEq | hEq <;> rw [hEq] <;> simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)]
    rw [him]
    exact Real.log_le_log (by positivity) (by linarith)
  have hrearr : -((Real.log Real.pi : ℝ) : ℂ) / 2 + 1 / 2 * Complex.digamma (s / 2) +
      logDeriv riemannZeta s -
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ) =
      (-((Real.log Real.pi : ℝ) : ℂ) / 2) + (1 / 2 * Complex.digamma (s / 2)) +
      (logDeriv riemannZeta s -
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)) := by ring
  rw [hrearr]
  have htri := norm_add_le
    (-((Real.log Real.pi : ℝ) : ℂ) / 2 + 1 / 2 * Complex.digamma (s / 2))
    (logDeriv riemannZeta s - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ))
  have htri2 := norm_add_le (-((Real.log Real.pi : ℝ) : ℂ) / 2) (1 / 2 * Complex.digamma (s / 2))
  have hnormπ : ‖-((Real.log Real.pi : ℝ) : ℂ) / 2‖ = Real.log Real.pi / 2 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogπ]; norm_num
  have hnormψ : ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ ≤ Cψ * Real.log (T + 3) := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h1 := hψs.trans (mul_le_mul_of_nonneg_left hlog2 hCψ.le)
    nlinarith [norm_nonneg (Complex.digamma (s / 2))]
  have hπ_le : Real.log Real.pi / 2 ≤ Real.log Real.pi / 2 * Real.log (T + 3) := by nlinarith
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `1 < gonekC 2 < 3 / 2`, `xPow 2 1 = 2`, and `1 / 15 ≤ log (log 6)`. -/
example :
    1 < gonekC 2 ∧ gonekC 2 < 3 / 2 ∧ xPow 2 1 = 2 ∧
    (1 / 15 : ℝ) ≤ Real.log (Real.log (3 * 2)) := by
  refine ⟨gonekC_gt_one (by norm_num), gonekC_lt_three_halves (by norm_num), ?_,
    one_div_fifteen_le_log_log_three_mul (by norm_num)⟩
  rw [xPow_eq_cpow (by norm_num), Complex.cpow_one]
  norm_num

end HardGapBarrier1.LandauGonek
