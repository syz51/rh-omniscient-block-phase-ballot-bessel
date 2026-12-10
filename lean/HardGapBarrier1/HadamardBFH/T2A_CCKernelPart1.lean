/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs
import HardGapBarrier1.T1_GoldenUnitarity
import FormalMath.Zeta23.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Track 2A — Carneiro–Chandee Majorant Kernel & Weight Series Link (`T2A_CCKernelPart1`)

Constructs the exact Carneiro–Chandee / `BFH` (`2610.27591v1` Lem. 2.1) Poisson majorant and its
compactly supported time-domain kernel on `[-L, L]` in 100% pure Mathlib:
1. `ccPoissonMajorant a L v = (a / (a² + v²)) * ((cosh(aL) - cos(vL)) / (cosh(aL) - 1))`
   and its atom kernel `ccKernelAtom a L u = 1_{|u| ≤ L} * sinh(a(L - |u|)) / (2 (cosh(aL) - 1))`.
2. `paperFT_ccKernelAtom`: exact Fourier transform `paperFT (ccKernelAtom a L) v = ccPoissonMajorant a L v`.
3. Integrated kernel `ccG α c₀ L v = ∫ a in α..c₀, ccPoissonMajorant a L v` and
   `ccK0 α c₀ L u = ∫ a in α..c₀, ccKernelAtom a L u`.
4. Majorization `(1/2) log ((c₀² + v²) / (α² + v²)) ≤ ccG α c₀ L v`, `O(1/(1+v²))` decay,
   exact `u = 0` evaluation `ccK0 α c₀ L 0 = (c₀ - α)/2 + (1/L) log((1 - e^{-c₀ L}) / (1 - e^{-α L}))`,
   exact series link `2 * ccK0 α c₀ L u = (1/u) w_{α L}(u/L) - (1/u) w_{c₀ L}(u/L)` for `0 < u ≤ L`,
   and modulated Fourier transform `paperFT (e^{-itu} ccK0) r = ccG α c₀ L (t - r)`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Filter Topology

namespace HardGapBarrier1.HadamardBFH

noncomputable section

/-! ## 1. Atom Poisson Majorant & Time-Domain Kernel -/

/-- The Carneiro–Chandee Poisson majorant atom at parameter `a > 0`, length `L > 0`. -/
def ccPoissonMajorant (a L v : ℝ) : ℝ :=
  (a / (a ^ 2 + v ^ 2)) * ((Real.cosh (a * L) - Real.cos (v * L)) / (Real.cosh (a * L) - 1))

/-- Compactly supported even time-domain partner of `ccPoissonMajorant` on `[-L, L]`. -/
def ccKernelAtom (a L u : ℝ) : ℝ :=
  if |u| ≤ L then Real.sinh (a * (L - |u|)) / (2 * (Real.cosh (a * L) - 1)) else 0

lemma cosh_sub_one_pos {x : ℝ} (hx : 0 < x) : 0 < Real.cosh x - 1 := by
  rw [Real.cosh_eq]
  have hne : Real.exp (x / 2) - Real.exp (-(x / 2)) ≠ 0 := by
    have hlt : Real.exp (-(x / 2)) < Real.exp (x / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hsq : 0 < (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_pos_of_ne_zero hne
  have hid : (Real.exp x + Real.exp (-x)) / 2 - 1 =
      (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 / 2 := by
    have h1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  linarith

lemma ccPoissonMajorant_ge {a L v : ℝ} (ha : 0 < a) (hL : 0 < L) :
    a / (a ^ 2 + v ^ 2) ≤ ccPoissonMajorant a L v := by
  unfold ccPoissonMajorant
  have hden : 0 < Real.cosh (a * L) - 1 := cosh_sub_one_pos (mul_pos ha hL)
  have hfac : 1 ≤ (Real.cosh (a * L) - Real.cos (v * L)) / (Real.cosh (a * L) - 1) := by
    rw [one_le_div hden]; linarith [Real.cos_le_one (v * L)]
  exact le_mul_of_one_le_right (div_nonneg ha.le (by positivity)) hfac

lemma ccPoissonMajorant_le {a L v : ℝ} (ha : 0 < a) (hL : 0 < L) :
    ccPoissonMajorant a L v ≤
      (a / (a ^ 2 + v ^ 2)) * ((Real.cosh (a * L) + 1) / (Real.cosh (a * L) - 1)) := by
  unfold ccPoissonMajorant
  have hden : 0 < Real.cosh (a * L) - 1 := cosh_sub_one_pos (mul_pos ha hL)
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg ha.le (by positivity))
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (v * L)]) hden.le

lemma ccPoissonMajorant_nonneg {a L v : ℝ} (ha : 0 < a) (hL : 0 < L) :
    0 ≤ ccPoissonMajorant a L v :=
  le_trans (div_nonneg ha.le (by positivity)) (ccPoissonMajorant_ge ha hL)

lemma ccPoissonMajorant_even (a L v : ℝ) :
    ccPoissonMajorant a L (-v) = ccPoissonMajorant a L v := by
  unfold ccPoissonMajorant; simp [neg_mul, Real.cos_neg]

lemma ccKernelAtom_nonneg {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (u : ℝ) :
    0 ≤ ccKernelAtom a L u := by
  unfold ccKernelAtom
  split_ifs with h
  · have hden : 0 < 2 * (Real.cosh (a * L) - 1) := by linarith [cosh_sub_one_pos (mul_pos ha hL)]
    have hsh : 0 ≤ Real.sinh (a * (L - |u|)) := by
      rw [Real.sinh_eq]
      have : Real.exp (-(a * (L - |u|))) ≤ Real.exp (a * (L - |u|)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    exact div_nonneg hsh hden.le
  · exact le_rfl

lemma ccKernelAtom_even (a L u : ℝ) : ccKernelAtom a L (-u) = ccKernelAtom a L u := by
  unfold ccKernelAtom; simp [abs_neg]

lemma ccKernelAtom_eq_zero_of_abs_gt {a L u : ℝ} (hu : L < |u|) :
    ccKernelAtom a L u = 0 := by
  unfold ccKernelAtom; simp only [not_le.mpr hu, ite_false]

private lemma sinh_mono_le {x y : ℝ} (hxy : x ≤ y) : Real.sinh x ≤ Real.sinh y := by
  rw [Real.sinh_eq, Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr hxy, Real.exp_le_exp.mpr (show -y ≤ -x by linarith)]

private lemma cosh_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Real.cosh x ≤ Real.cosh y := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp x - Real.exp (-y) ≥ 0 := sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have h2 : Real.exp y - Real.exp x ≥ 0 := sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)
  have h3 : Real.exp (-x) - Real.exp (-y) = Real.exp (-x - y) * (Real.exp y - Real.exp x) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; congr 1 <;> congr 1 <;> ring
  have h4 : Real.exp (-x - y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 : Real.exp (-x) - Real.exp (-y) ≤ Real.exp y - Real.exp x := by
    rw [h3]; exact mul_le_of_le_one_left h2 h4
  linarith

lemma ccKernelAtom_le_zero {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (u : ℝ) :
    ccKernelAtom a L u ≤ ccKernelAtom a L 0 := by
  unfold ccKernelAtom
  have hden : 0 < 2 * (Real.cosh (a * L) - 1) := by linarith [cosh_sub_one_pos (mul_pos ha hL)]
  simp only [abs_zero, hL.le, ite_true, sub_zero]
  split_ifs with hu
  · exact div_le_div_of_nonneg_right (sinh_mono_le (by nlinarith [abs_nonneg u])) hden.le
  · have hsh : 0 ≤ Real.sinh (a * L) := by
      rw [Real.sinh_eq]
      have := Real.exp_le_exp.mpr (show -(a * L) ≤ a * L by nlinarith)
      linarith
    exact div_nonneg hsh hden.le

lemma ccKernelAtom_eq_exp_form {a L u : ℝ} (ha : 0 < a) (hL : 0 < L) (hu : |u| ≤ L) :
    ccKernelAtom a L u =
      (Real.exp (-(a * |u|)) - Real.exp (a * |u| - 2 * a * L)) /
        (2 * (1 - Real.exp (-(a * L))) ^ 2) := by
  unfold ccKernelAtom
  simp only [hu, ite_true, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < 1 - Real.exp (-(a * L)) := one_sub_exp_neg_pos (mul_pos ha hL)
  have h2 : 0 < Real.cosh (a * L) - 1 := cosh_sub_one_pos (mul_pos ha hL)
  rw [Real.cosh_eq] at h2
  have hepos : 0 < Real.exp (a * L) := Real.exp_pos _
  have hden_eq : (Real.exp (a * L) + Real.exp (-(a * L))) / 2 - 1 =
      Real.exp (a * L) * (1 - Real.exp (-(a * L))) ^ 2 / 2 := by
    have hmul : Real.exp (a * L) * Real.exp (-(a * L)) = 1 := by rw [← Real.exp_add]; simp
    have hmul2 : Real.exp (a * L) * Real.exp (-(a * L)) ^ 2 = Real.exp (-(a * L)) := by
      rw [sq, ← mul_assoc, hmul, one_mul]
    nlinarith
  have hnum_eq : (Real.exp (a * (L - |u|)) - Real.exp (-(a * (L - |u|)))) / 2 =
      Real.exp (a * L) * (Real.exp (-(a * |u|)) - Real.exp (a * |u| - 2 * a * L)) / 2 := by
    have ha1 : Real.exp (a * L) * Real.exp (-(a * |u|)) = Real.exp (a * (L - |u|)) := by
      rw [← Real.exp_add]; congr 1; ring
    have ha2 : Real.exp (a * L) * Real.exp (a * |u| - 2 * a * L) = Real.exp (-(a * (L - |u|))) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  rw [hden_eq, hnum_eq]
  field_simp [hepos.ne', h1.ne']

lemma ccKernelAtom_zero_eq {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    ccKernelAtom a L 0 = 1 / 2 + Real.exp (-(a * L)) / (1 - Real.exp (-(a * L))) := by
  rw [ccKernelAtom_eq_exp_form ha hL (by simp [hL.le])]
  simp only [abs_zero, mul_zero, neg_zero, Real.exp_zero, zero_sub]
  have h1 : 0 < 1 - Real.exp (-(a * L)) := one_sub_exp_neg_pos (mul_pos ha hL)
  have hsq : Real.exp (-(2 * a * L)) = Real.exp (-(a * L)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq]
  field_simp [h1.ne']; ring

lemma continuous_ccKernelAtom_joint {α c₀ L : ℝ} (hα : 0 < α) (hL : 0 < L) :
    ContinuousOn (fun p : ℝ × ℝ => ccKernelAtom p.1 L p.2) (Set.Icc α c₀ ×ˢ Set.univ) := by
  have heq : Set.EqOn (fun p : ℝ × ℝ => ccKernelAtom p.1 L p.2)
      (fun p : ℝ × ℝ => Real.sinh (p.1 * max 0 (L - |p.2|)) / (2 * (Real.cosh (p.1 * L) - 1)))
      (Set.Icc α c₀ ×ˢ Set.univ) := by
    intro p _
    dsimp only; unfold ccKernelAtom
    by_cases hu : |p.2| ≤ L
    · simp only [hu, ite_true, max_eq_right (sub_nonneg.mpr hu)]
    · simp only [hu, ite_false, max_eq_left (by linarith [not_le.mp hu] : L - |p.2| ≤ 0),
        mul_zero, Real.sinh_zero, zero_div]
  refine ContinuousOn.congr ?_ heq
  have hsub : Continuous (fun p : ℝ × ℝ => L - |p.2|) :=
    continuous_const.sub (continuous_abs.comp continuous_snd)
  have hmax : Continuous (fun p : ℝ × ℝ => max (0 : ℝ) (L - |p.2|)) :=
    continuous_const.max hsub
  have hnum : Continuous (fun p : ℝ × ℝ => Real.sinh (p.1 * max 0 (L - |p.2|))) :=
    Real.continuous_sinh.comp (continuous_fst.mul hmax)
  have hden : Continuous (fun p : ℝ × ℝ => 2 * (Real.cosh (p.1 * L) - 1)) :=
    continuous_const.mul ((Real.continuous_cosh.comp (continuous_fst.mul continuous_const)).sub continuous_const)
  exact hnum.continuousOn.div hden.continuousOn fun p hp =>
    (mul_pos two_pos (cosh_sub_one_pos (mul_pos (lt_of_lt_of_le hα hp.1.1) hL))).ne'

private lemma hasDerivAt_real_sinh (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have hfun : Real.sinh = fun y => (Real.exp y - Real.exp (-y)) / 2 := funext Real.sinh_eq
  rw [hfun, Real.cosh_eq]
  have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := by simpa using (hasDerivAt_id x).fun_neg
  have h1 := ((Real.hasDerivAt_exp x).fun_sub (hneg.exp)).div_const 2
  convert h1 using 1; ring

private lemma hasDerivAt_real_cosh (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have hfun : Real.cosh = fun y => (Real.exp y + Real.exp (-y)) / 2 := funext Real.cosh_eq
  rw [hfun, Real.sinh_eq]
  have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := by simpa using (hasDerivAt_id x).fun_neg
  have h1 := ((Real.hasDerivAt_exp x).fun_add (hneg.exp)).div_const 2
  convert h1 using 1; ring

/-- Exact elementary integral `∫_0^L sinh(a(L - u)) cos(v u) du = a (cosh(aL) - cos(vL)) / (a² + v²)`. -/
lemma integral_sinh_mul_cos {a L v : ℝ} (ha : 0 < a) :
    ∫ u in (0 : ℝ)..L, Real.sinh (a * (L - u)) * Real.cos (v * u) =
      a * (Real.cosh (a * L) - Real.cos (v * L)) / (a ^ 2 + v ^ 2) := by
  let F : ℝ → ℝ := fun u =>
    (-a * Real.cosh (a * (L - u)) * Real.cos (v * u) +
      v * Real.sinh (a * (L - u)) * Real.sin (v * u)) / (a ^ 2 + v ^ 2)
  have hden : (a ^ 2 + v ^ 2 : ℝ) ≠ 0 := (by positivity : 0 < a ^ 2 + v ^ 2).ne'
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt F (Real.sinh (a * (L - u)) * Real.cos (v * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun x => a * (L - x)) (-a) u := by
      have := ((hasDerivAt_id u).const_sub L).const_mul a
      simpa using this
    have hch : HasDerivAt (fun x => Real.cosh (a * (L - x))) (Real.sinh (a * (L - u)) * (-a)) u :=
      (hasDerivAt_real_cosh _).comp u hlin
    have hsh : HasDerivAt (fun x => Real.sinh (a * (L - x))) (Real.cosh (a * (L - u)) * (-a)) u :=
      (hasDerivAt_real_sinh _).comp u hlin
    have hvu : HasDerivAt (fun x => v * x) v u := by simpa using (hasDerivAt_id u).const_mul v
    have hcos : HasDerivAt (fun x => Real.cos (v * x)) (-Real.sin (v * u) * v) u :=
      (Real.hasDerivAt_cos _).comp u hvu
    have hsin : HasDerivAt (fun x => Real.sin (v * x)) (Real.cos (v * u) * v) u :=
      (Real.hasDerivAt_sin _).comp u hvu
    have h1 := (hch.const_mul (-a)).mul hcos
    have h2 := (hsh.const_mul v).mul hsin
    have htot := (h1.add h2).div_const (a ^ 2 + v ^ 2)
    convert htot using 1
    field_simp [hden]; ring
  have hint : IntervalIntegrable (fun u => Real.sinh (a * (L - u)) * Real.cos (v * u)) volume 0 L :=
    ((Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, mul_zero, Real.cosh_zero, Real.sinh_zero, Real.sin_zero, Real.cos_zero,
    sub_zero, mul_one, zero_mul, add_zero]
  ring

/-- Exact Fourier transform of `ccKernelAtom a L`: `paperFT (ccKernelAtom a L) v = ccPoissonMajorant a L v`. -/
theorem paperFT_ccKernelAtom {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (v : ℝ) :
    Zeta23.paperFT (fun u => (ccKernelAtom a L u : ℂ)) (v : ℂ) = (ccPoissonMajorant a L v : ℂ) := by
  unfold Zeta23.paperFT
  have hsupp : ∀ u, u ∉ Set.Icc (-L) L →
      (ccKernelAtom a L u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) = 0 := by
    intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    have habs : L < |u| := by rcases hu with h | h <;> [exact lt_of_lt_of_le (by linarith) (neg_le_abs u); exact lt_of_lt_of_le h (le_abs_self u)]
    rw [ccKernelAtom_eq_zero_of_abs_gt habs]; simp
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  have hre_im : ∀ u : ℝ,
      (ccKernelAtom a L u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) =
        ((ccKernelAtom a L u * Real.cos (v * u) : ℝ) : ℂ) +
        ((ccKernelAtom a L u * Real.sin (v * u) : ℝ) : ℂ) * Complex.I := by
    intro u
    rw [show Complex.I * (v : ℂ) * (u : ℂ) = ((v * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  simp_rw [hre_im]
  have hcont_k : Continuous (ccKernelAtom a L) := by
    have h := (continuous_ccKernelAtom_joint (α := a) (c₀ := a) ha hL).comp_continuous
      (f := fun u : ℝ => (a, u)) (continuous_const.prodMk continuous_id)
      (fun u => ⟨⟨le_rfl, le_rfl⟩, Set.mem_univ u⟩)
    exact h
  have hint_c : IntervalIntegrable (fun u => ((ccKernelAtom a L u * Real.cos (v * u) : ℝ) : ℂ)) volume (-L) L :=
    (Complex.continuous_ofReal.comp
      (hcont_k.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint_s : IntervalIntegrable (fun u => ((ccKernelAtom a L u * Real.sin (v * u) : ℝ) : ℂ) * Complex.I) volume (-L) L :=
    ((Complex.continuous_ofReal.comp
      (hcont_k.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint_c hint_s, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hodd : ∫ u in (-L)..L, ccKernelAtom a L u * Real.sin (v * u) = 0 := by
    have hneg : ∫ u in (-L)..L, ccKernelAtom a L (-u) * Real.sin (v * (-u)) =
        ∫ u in (-L)..L, ccKernelAtom a L u * Real.sin (v * u) := by
      simpa [neg_neg] using intervalIntegral.integral_comp_neg (fun u => ccKernelAtom a L u * Real.sin (v * u)) (a := -L) (b := L)
    have hflip : ∫ u in (-L)..L, ccKernelAtom a L (-u) * Real.sin (v * (-u)) =
        -(∫ u in (-L)..L, ccKernelAtom a L u * Real.sin (v * u)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [ccKernelAtom_even, mul_neg, Real.sin_neg]; ring
    linarith
  have heven : ∫ u in (-L)..L, ccKernelAtom a L u * Real.cos (v * u) =
      2 * ∫ u in (0 : ℝ)..L, ccKernelAtom a L u * Real.cos (v * u) := by
    have hint_r : IntervalIntegrable (fun u => ccKernelAtom a L u * Real.cos (v * u)) volume (-L) 0 :=
      (hcont_k.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hint_r2 : IntervalIntegrable (fun u => ccKernelAtom a L u * Real.cos (v * u)) volume 0 L :=
      (hcont_k.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_r hint_r2]
    have hleft : ∫ u in (-L)..(0 : ℝ), ccKernelAtom a L u * Real.cos (v * u) =
        ∫ u in (0 : ℝ)..L, ccKernelAtom a L u * Real.cos (v * u) := by
      have h := intervalIntegral.integral_comp_neg (fun u => ccKernelAtom a L u * Real.cos (v * u)) (a := -L) (b := 0)
      simp only [neg_zero, neg_neg] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [ccKernelAtom_even, mul_neg, Real.cos_neg]
    linarith
  rw [hodd, Complex.ofReal_zero, zero_mul, add_zero, heven]
  congr 1
  have hcongr : ∫ u in (0 : ℝ)..L, ccKernelAtom a L u * Real.cos (v * u) =
      (1 / (2 * (Real.cosh (a * L) - 1))) * ∫ u in (0 : ℝ)..L, Real.sinh (a * (L - u)) * Real.cos (v * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hL.le] at hu
    unfold ccKernelAtom
    simp only [abs_of_nonneg hu.1, hu.2, ite_true]; ring
  rw [hcongr, integral_sinh_mul_cos ha]
  unfold ccPoissonMajorant
  have hden : Real.cosh (a * L) - 1 ≠ 0 := (cosh_sub_one_pos (mul_pos ha hL)).ne'
  field_simp [hden]

/-! ## 2. Integrated Carneiro–Chandee Kernel `ccG` & `ccK0` -/

/-- Integrated Carneiro–Chandee frequency majorant `G(α, c₀, L, v) = ∫_α^{c₀} M(a, L, v) da`. -/
def ccG (α c₀ L v : ℝ) : ℝ :=
  ∫ a in α..c₀, ccPoissonMajorant a L v

/-- Integrated Carneiro–Chandee time-domain kernel `k₀(α, c₀, L, u) = ∫_α^{c₀} k_atom(a, L, u) da`. -/
def ccK0 (α c₀ L u : ℝ) : ℝ :=
  ∫ a in α..c₀, ccKernelAtom a L u

lemma continuousOn_ccPoissonMajorant {α c₀ L : ℝ} (hα : 0 < α) (hL : 0 < L) :
    ContinuousOn (fun p : ℝ × ℝ => ccPoissonMajorant p.1 L p.2) (Set.Icc α c₀ ×ˢ Set.univ) := by
  unfold ccPoissonMajorant
  have h1 : ContinuousOn (fun p : ℝ × ℝ => p.1 / (p.1 ^ 2 + p.2 ^ 2)) (Set.Icc α c₀ ×ˢ Set.univ) :=
    continuous_fst.continuousOn.div
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn
      fun p hp => (by nlinarith [lt_of_lt_of_le hα hp.1.1, sq_nonneg p.2] : 0 < p.1 ^ 2 + p.2 ^ 2).ne'
  have h2 : ContinuousOn (fun p : ℝ × ℝ => (Real.cosh (p.1 * L) - Real.cos (p.2 * L)) /
      (Real.cosh (p.1 * L) - 1)) (Set.Icc α c₀ ×ˢ Set.univ) :=
    ((Real.continuous_cosh.comp (continuous_fst.mul continuous_const)).sub
      (Real.continuous_cos.comp (continuous_snd.mul continuous_const))).continuousOn.div
      ((Real.continuous_cosh.comp (continuous_fst.mul continuous_const)).sub continuous_const).continuousOn
      fun p hp => (cosh_sub_one_pos (mul_pos (lt_of_lt_of_le hα hp.1.1) hL)).ne'
  exact h1.mul h2

lemma continuousOn_ccPoissonMajorant_a {α c₀ L : ℝ} (hα : 0 < α) (hL : 0 < L) (v : ℝ) :
    ContinuousOn (fun a : ℝ => ccPoissonMajorant a L v) (Set.Icc α c₀) := by
  unfold ccPoissonMajorant
  have h1 : ContinuousOn (fun a : ℝ => a / (a ^ 2 + v ^ 2)) (Set.Icc α c₀) :=
    continuous_id.continuousOn.div ((continuous_id.pow 2).add continuous_const).continuousOn
      fun a ha => (by nlinarith [lt_of_lt_of_le hα ha.1, sq_nonneg v] : 0 < a ^ 2 + v ^ 2).ne'
  have h2 : ContinuousOn (fun a : ℝ => (Real.cosh (a * L) - Real.cos (v * L)) /
      (Real.cosh (a * L) - 1)) (Set.Icc α c₀) :=
    ((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousOn.div
      ((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousOn
      fun a ha => (cosh_sub_one_pos (mul_pos (lt_of_lt_of_le hα ha.1) hL)).ne'
  exact h1.mul h2

lemma continuousOn_ccKernelAtom_a {α c₀ L : ℝ} (hα : 0 < α) (hL : 0 < L) (u : ℝ) :
    ContinuousOn (fun a : ℝ => ccKernelAtom a L u) (Set.Icc α c₀) :=
  (continuous_ccKernelAtom_joint (c₀ := c₀) hα hL).comp
    (f := fun a : ℝ => (a, u)) (continuous_id.prodMk continuous_const).continuousOn
    fun _ ha => ⟨ha, Set.mem_univ u⟩

lemma ccG_ge_log_ratio {α c₀ L v : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) :
    (1 / 2 : ℝ) * Real.log ((c₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2)) ≤ ccG α c₀ L v := by
  have hc₀ : 0 < c₀ := lt_of_lt_of_le hα hαc
  have hftc : ∫ a in α..c₀, a / (a ^ 2 + v ^ 2) =
      (1 / 2 : ℝ) * Real.log ((c₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2)) := by
    have hderiv : ∀ a ∈ Set.uIcc α c₀,
        HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (x ^ 2 + v ^ 2)) (a / (a ^ 2 + v ^ 2)) a := by
      intro a ha
      rw [Set.uIcc_of_le hαc] at ha
      have ha_pos : 0 < a := lt_of_lt_of_le hα ha.1
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + v ^ 2) (2 * a) a := by
        simpa using ((hasDerivAt_pow 2 a).add_const (v ^ 2))
      have hlog := (hsq.log (by positivity)).const_mul (1 / 2 : ℝ)
      convert hlog using 1; ring
    have hint : IntervalIntegrable (fun a => a / (a ^ 2 + v ^ 2)) volume α c₀ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hαc]
      exact continuous_id.continuousOn.div
        ((continuous_id.pow 2).add continuous_const).continuousOn
        fun a ha => (by nlinarith [lt_of_lt_of_le hα ha.1, sq_nonneg v] : 0 < a ^ 2 + v ^ 2).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
  rw [← hftc]
  refine intervalIntegral.integral_mono_on hαc ?_ ?_ (fun a ha =>
    ccPoissonMajorant_ge (lt_of_lt_of_le hα ha.1) hL)
  · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hαc]
    exact continuous_id.continuousOn.div ((continuous_id.pow 2).add continuous_const).continuousOn
      fun a ha => (by nlinarith [lt_of_lt_of_le hα ha.1, sq_nonneg v] : 0 < a ^ 2 + v ^ 2).ne'
  · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hαc]
    exact continuousOn_ccPoissonMajorant_a hα hL v

lemma ccG_nonneg {α c₀ L v : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) :
    0 ≤ ccG α c₀ L v := by
  refine le_trans ?_ (ccG_ge_log_ratio hα hαc hL)
  refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
  rw [one_le_div (by positivity)]
  nlinarith [pow_le_pow_left₀ hα.le hαc 2]

lemma ccG_even (α c₀ L v : ℝ) : ccG α c₀ L (-v) = ccG α c₀ L v := by
  unfold ccG; refine intervalIntegral.integral_congr fun _ _ => ccPoissonMajorant_even _ L v

lemma ccG_le_factor_mul_log {α c₀ L v : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) :
    ccG α c₀ L v ≤
      ((Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1)) *
        ((1 / 2 : ℝ) * Real.log ((c₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2))) := by
  have hc₀ : 0 < c₀ := lt_of_lt_of_le hα hαc
  have hfactor_mono : ∀ a ∈ Set.Icc α c₀,
      (Real.cosh (a * L) + 1) / (Real.cosh (a * L) - 1) ≤
        (Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1) := by
    intro a ha
    have hch1 : Real.cosh (α * L) ≤ Real.cosh (a * L) :=
      cosh_mono_nonneg (mul_pos hα hL).le (mul_le_mul_of_nonneg_right ha.1 hL.le)
    have hd1 : 0 < Real.cosh (α * L) - 1 := cosh_sub_one_pos (mul_pos hα hL)
    have hd2 : 0 < Real.cosh (a * L) - 1 := cosh_sub_one_pos (mul_pos (lt_of_lt_of_le hα ha.1) hL)
    rw [div_le_div_iff₀ hd2 hd1]; nlinarith
  have hftc : ∫ a in α..c₀, a / (a ^ 2 + v ^ 2) =
      (1 / 2 : ℝ) * Real.log ((c₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2)) := by
    have hderiv : ∀ a ∈ Set.uIcc α c₀,
        HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (x ^ 2 + v ^ 2)) (a / (a ^ 2 + v ^ 2)) a := by
      intro a ha
      rw [Set.uIcc_of_le hαc] at ha
      have ha_pos : 0 < a := lt_of_lt_of_le hα ha.1
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + v ^ 2) (2 * a) a := by
        simpa using ((hasDerivAt_pow 2 a).add_const (v ^ 2))
      convert (hsq.log (by positivity)).const_mul (1 / 2 : ℝ) using 1; ring
    have hint : IntervalIntegrable (fun a => a / (a ^ 2 + v ^ 2)) volume α c₀ := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hαc]
      exact continuous_id.continuousOn.div ((continuous_id.pow 2).add continuous_const).continuousOn
        fun a ha => (by nlinarith [lt_of_lt_of_le hα ha.1, sq_nonneg v] : 0 < a ^ 2 + v ^ 2).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hαc ?_ ?_ (fun a ha => ?_)
  · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hαc]
    exact continuousOn_ccPoissonMajorant_a hα hL v
  · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hαc]
    exact continuous_const.continuousOn.mul (continuous_id.continuousOn.div
      ((continuous_id.pow 2).add continuous_const).continuousOn
      fun a ha => (by nlinarith [lt_of_lt_of_le hα ha.1, sq_nonneg v] : 0 < a ^ 2 + v ^ 2).ne')
  · calc ccPoissonMajorant a L v
        ≤ (a / (a ^ 2 + v ^ 2)) * ((Real.cosh (a * L) + 1) / (Real.cosh (a * L) - 1)) :=
          ccPoissonMajorant_le (lt_of_lt_of_le hα ha.1) hL
      _ ≤ (a / (a ^ 2 + v ^ 2)) * ((Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1)) :=
          mul_le_mul_of_nonneg_left (hfactor_mono a ha) (div_nonneg (le_trans hα.le ha.1) (by positivity))
      _ = _ := mul_comm _ _

lemma ccG_le_inv_sq {α c₀ L v : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) :
    ccG α c₀ L v ≤
      ((Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1)) *
        ((c₀ ^ 2 - α ^ 2) / (2 * (α ^ 2 + v ^ 2))) := by
  have hc₀ : 0 < c₀ := lt_of_lt_of_le hα hαc
  have h1 := ccG_le_factor_mul_log (v := v) hα hαc hL
  have hfac_nn : 0 ≤ (Real.cosh (α * L) + 1) / (Real.cosh (α * L) - 1) :=
    div_nonneg (by linarith [Real.cosh_pos (α * L)]) (cosh_sub_one_pos (mul_pos hα hL)).le
  have hden_pos : 0 < α ^ 2 + v ^ 2 := by positivity
  have hlog_le : (1 / 2 : ℝ) * Real.log ((c₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2)) ≤
      (c₀ ^ 2 - α ^ 2) / (2 * (α ^ 2 + v ^ 2)) := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < c₀ ^ 2 + v ^ 2) hden_pos)
    have halg : (c₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2) - 1 = (c₀ ^ 2 - α ^ 2) / (α ^ 2 + v ^ 2) := by
      field_simp [hden_pos.ne']; ring
    rw [halg] at hsub
    have hhalf : (1 / 2 : ℝ) * ((c₀ ^ 2 - α ^ 2) / (α ^ 2 + v ^ 2)) =
        (c₀ ^ 2 - α ^ 2) / (2 * (α ^ 2 + v ^ 2)) := by field_simp [hden_pos.ne']
    linarith
  exact le_trans h1 (mul_le_mul_of_nonneg_left hlog_le hfac_nn)

lemma ccK0_nonneg {α c₀ L : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) (u : ℝ) :
    0 ≤ ccK0 α c₀ L u :=
  intervalIntegral.integral_nonneg hαc fun _ ha => ccKernelAtom_nonneg (lt_of_lt_of_le hα ha.1) hL u

lemma ccK0_even (α c₀ L u : ℝ) : ccK0 α c₀ L (-u) = ccK0 α c₀ L u := by
  unfold ccK0; refine intervalIntegral.integral_congr fun _ _ => ccKernelAtom_even _ L u

lemma ccK0_eq_zero_of_abs_gt {α c₀ L u : ℝ} (hu : L < |u|) : ccK0 α c₀ L u = 0 := by
  unfold ccK0
  rw [intervalIntegral.integral_congr fun _ _ => ccKernelAtom_eq_zero_of_abs_gt hu]
  simp

lemma ccK0_le_zero {α c₀ L : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) (u : ℝ) :
    ccK0 α c₀ L u ≤ ccK0 α c₀ L 0 := by
  refine intervalIntegral.integral_mono_on hαc ?_ ?_ (fun a ha =>
    ccKernelAtom_le_zero (lt_of_lt_of_le hα ha.1) hL u)
  · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hαc]
    exact continuousOn_ccKernelAtom_a hα hL u
  · apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hαc]
    exact continuousOn_ccKernelAtom_a hα hL 0

lemma ccK0_continuous {α c₀ L : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) :
    Continuous (ccK0 α c₀ L) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  have hcont := continuous_ccKernelAtom_joint (α := α) (c₀ := c₀) hα hL
  have hcomp : IsCompact (Set.Icc α c₀ ×ˢ Set.Icc (u₀ - 1) (u₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (hcont.mono (Set.prod_mono Subset.rfl (Set.subset_univ _)))
  unfold ccK0
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun u a => ccKernelAtom a L u) (bound := fun _ => M) (a := α) (b := c₀) (x₀ := u₀)
    (Eventually.of_forall fun u =>
      ((continuousOn_ccKernelAtom_a (c₀ := c₀) hα hL u).aestronglyMeasurable measurableSet_Icc).mono_set
        (by rw [Set.uIoc_of_le hαc]; exact Set.Ioc_subset_Icc_self))
    (by
      filter_upwards [Icc_mem_nhds (by linarith : u₀ - 1 < u₀) (by linarith : u₀ < u₀ + 1)] with u hu
      exact ae_of_all _ fun a ha => by
        rw [Set.uIoc_of_le hαc] at ha; exact hM (a, u) ⟨⟨ha.1.le, ha.2⟩, hu⟩)
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun a ha => by
      rw [Set.uIoc_of_le hαc] at ha
      have ha_pos : 0 < a := lt_of_lt_of_le hα ha.1.le
      have hcont_u : Continuous (fun u => ccKernelAtom a L u) :=
        (continuous_ccKernelAtom_joint (α := a) (c₀ := a) ha_pos hL).comp_continuous
          (continuous_const.prodMk continuous_id) (fun u => ⟨⟨le_rfl, le_rfl⟩, Set.mem_univ u⟩)
      exact hcont_u.continuousAt)

lemma ccK0_hasCompactSupport {α c₀ L : ℝ} (_hL : 0 < L) :
    HasCompactSupport (ccK0 α c₀ L) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L)) fun u hu => ?_
  rw [Function.mem_support] at hu
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  have habs : L < |u| := by
    rcases hnot with h | h
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
    · exact lt_of_lt_of_le h (le_abs_self u)
  exact hu (ccK0_eq_zero_of_abs_gt habs)

/-- Exact value of `ccK0` at `u = 0`:
`ccK0 α c₀ L 0 = (c₀ - α) / 2 + (1 / L) * log ((1 - exp (-c₀ * L)) / (1 - exp (-α * L)))`. -/
theorem ccK0_zero {α c₀ L : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) :
    ccK0 α c₀ L 0 =
      (c₀ - α) / 2 + (1 / L) * Real.log ((1 - Real.exp (-(c₀ * L))) / (1 - Real.exp (-(α * L)))) := by
  unfold ccK0
  have hcongr : ∫ a in α..c₀, ccKernelAtom a L 0 =
      ∫ a in α..c₀, (1 / 2 + Real.exp (-(a * L)) / (1 - Real.exp (-(a * L)))) := by
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [Set.uIcc_of_le hαc] at ha
    exact ccKernelAtom_zero_eq (lt_of_lt_of_le hα ha.1) hL
  rw [hcongr]
  have hderiv : ∀ a ∈ Set.uIcc α c₀,
      HasDerivAt (fun x : ℝ => x / 2 + (1 / L) * Real.log (1 - Real.exp (-(x * L))))
        (1 / 2 + Real.exp (-(a * L)) / (1 - Real.exp (-(a * L)))) a := by
    intro a ha
    rw [Set.uIcc_of_le hαc] at ha
    have ha_pos : 0 < a := lt_of_lt_of_le hα ha.1
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) a := by simpa using (hasDerivAt_id a).div_const 2
    have hlin : HasDerivAt (fun x : ℝ => -(x * L)) (-L) a := by
      simpa using ((hasDerivAt_id a).mul_const L).fun_neg
    have hsub : HasDerivAt (fun x : ℝ => 1 - Real.exp (-(x * L))) (Real.exp (-(a * L)) * L) a := by
      have := (hlin.exp).const_sub (1 : ℝ); convert this using 1; ring
    have hlog := (hsub.log (one_sub_exp_neg_pos (mul_pos ha_pos hL)).ne').const_mul (1 / L)
    convert h1.add hlog using 1
    field_simp [hL.ne']
  have hint : IntervalIntegrable (fun a => 1 / 2 + Real.exp (-(a * L)) / (1 - Real.exp (-(a * L)))) volume α c₀ := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hαc]
    exact continuous_const.continuousOn.add
      ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).continuousOn.div
        (continuous_const.sub (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)).continuousOn
        fun a ha => (one_sub_exp_neg_pos (mul_pos (lt_of_lt_of_le hα ha.1) hL)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hdiv := Real.log_div (one_sub_exp_neg_pos (mul_pos (lt_of_lt_of_le hα hαc) hL)).ne'
    (one_sub_exp_neg_pos (mul_pos hα hL)).ne'
  rw [hdiv]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `ccPoissonMajorant` majorizes `1 / (1 + v²)` at `a = 1, L = 1, v = 0`. -/
example : (1 : ℝ) / (1 ^ 2 + 0 ^ 2) ≤ ccPoissonMajorant 1 1 0 :=
  ccPoissonMajorant_ge one_pos one_pos

end HardGapBarrier1.HadamardBFH
