/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Short-Interval Parseval (Part 1: Gaussian Kernel & Tail Bounds)

Defines the 1D Gaussian kernel `gaussKer`, Gaussian-smoothed boxcar `boxGaussKer`, and sharp
boxcar `boxInd`, and proves their integrability, second-moment tail bounds (`boxGaussKer_bounds`),
and exact convolution–Fourier identity (`integral_gaussKer_mul_eq_fourier`).
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- Normalized 1D Gaussian kernel `φ_σ(y) = (1 / σ) * exp(-π * (y / σ)^2)`. -/
noncomputable def gaussKer (σ y : ℝ) : ℝ :=
  (1 / σ) * Real.exp (-Real.pi * (y / σ) ^ 2)

/-- Gaussian-smoothed boxcar kernel `W_{δ,σ}(y) = (1 / δ) * ∫_{0}^{δ} φ_σ(y - s) ds`. -/
noncomputable def boxGaussKer (δ σ y : ℝ) : ℝ :=
  (1 / δ) * ∫ s in Set.Icc (0 : ℝ) δ, gaussKer σ (y - s)

/-- Sharp boxcar `(1 / δ) * 1_{(0, δ]}(y)`. -/
noncomputable def boxInd (δ y : ℝ) : ℝ :=
  if 0 < y ∧ y ≤ δ then 1 / δ else 0

lemma continuous_gaussKer (σ : ℝ) : Continuous (gaussKer σ) :=
  show Continuous (fun y : ℝ => (1 / σ) * Real.exp (-Real.pi * (y / σ) ^ 2)) by fun_prop

lemma gaussKer_nonneg {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : 0 ≤ gaussKer σ y := by
  unfold gaussKer; positivity

lemma gaussKer_even (σ y : ℝ) : gaussKer σ (-y) = gaussKer σ y := by
  unfold gaussKer; rw [neg_div, neg_sq]

lemma gaussKer_eq_rexp (σ y : ℝ) :
    gaussKer σ y = (1 / σ) * Real.exp (-(Real.pi / σ ^ 2) * y ^ 2) := by
  unfold gaussKer; congr 2; ring

lemma integrable_gaussKer {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussKer σ) := by
  have hfun : gaussKer σ = fun y => (1 / σ) * Real.exp (-(Real.pi / σ ^ 2) * y ^ 2) :=
    funext (gaussKer_eq_rexp σ)
  rw [hfun]
  exact (integrable_exp_neg_mul_sq (show 0 < Real.pi / σ ^ 2 by positivity)).const_mul _

lemma integral_gaussKer {σ : ℝ} (hσ : 0 < σ) : ∫ y : ℝ, gaussKer σ y = 1 := by
  have hfun : gaussKer σ = fun y => (1 / σ) * Real.exp (-(Real.pi / σ ^ 2) * y ^ 2) :=
    funext (gaussKer_eq_rexp σ)
  rw [hfun, integral_const_mul, integral_gaussian (Real.pi / σ ^ 2)]
  have h1 : Real.pi / (Real.pi / σ ^ 2) = σ ^ 2 := by field_simp [Real.pi_ne_zero, hσ.ne']
  rw [h1, Real.sqrt_sq hσ.le, one_div_mul_cancel hσ.ne']

lemma sq_mul_gaussKer_dom {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    y ^ 2 * gaussKer σ y ≤ (2 * σ / Real.pi) * Real.exp (-(Real.pi / (2 * σ ^ 2)) * y ^ 2) := by
  unfold gaussKer
  have hx : (Real.pi / 2) * (y / σ) ^ 2 ≤ Real.exp ((Real.pi / 2) * (y / σ) ^ 2) := by
    linarith [Real.add_one_le_exp ((Real.pi / 2) * (y / σ) ^ 2)]
  have hmul := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-Real.pi * (y / σ) ^ 2)).le
  rw [← Real.exp_add] at hmul
  have hexp : (Real.pi / 2) * (y / σ) ^ 2 + -Real.pi * (y / σ) ^ 2 = -(Real.pi / (2 * σ ^ 2)) * y ^ 2 := by
    field_simp [hσ.ne']; ring
  rw [hexp] at hmul
  have hrew : y ^ 2 * ((1 / σ) * Real.exp (-Real.pi * (y / σ) ^ 2)) =
      (2 * σ / Real.pi) * ((Real.pi / 2) * (y / σ) ^ 2 * Real.exp (-Real.pi * (y / σ) ^ 2)) := by
    field_simp [Real.pi_ne_zero, hσ.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hmul (by positivity)

lemma integrable_sq_mul_gaussKer {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ => y ^ 2 * gaussKer σ y) := by
  have hint_rhs : Integrable (fun y : ℝ => (2 * σ / Real.pi) * Real.exp (-(Real.pi / (2 * σ ^ 2)) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (show 0 < Real.pi / (2 * σ ^ 2) by positivity)).const_mul _
  refine Integrable.mono' hint_rhs
    (((continuous_pow 2).mul (continuous_gaussKer σ)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg y) (gaussKer_nonneg hσ y))]
  exact sq_mul_gaussKer_dom hσ y

lemma integral_sq_mul_gaussKer_le {σ : ℝ} (hσ : 0 < σ) :
    ∫ y : ℝ, y ^ 2 * gaussKer σ y ≤ σ ^ 2 := by
  have hint_rhs : Integrable (fun y : ℝ => (2 * σ / Real.pi) * Real.exp (-(Real.pi / (2 * σ ^ 2)) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (show 0 < Real.pi / (2 * σ ^ 2) by positivity)).const_mul _
  calc ∫ y : ℝ, y ^ 2 * gaussKer σ y
      ≤ ∫ y : ℝ, (2 * σ / Real.pi) * Real.exp (-(Real.pi / (2 * σ ^ 2)) * y ^ 2) :=
        integral_mono (integrable_sq_mul_gaussKer hσ) hint_rhs (sq_mul_gaussKer_dom hσ)
    _ = (2 * σ / Real.pi) * Real.sqrt (Real.pi / (Real.pi / (2 * σ ^ 2))) := by
        rw [integral_const_mul, integral_gaussian]
    _ = (2 * Real.sqrt 2 / Real.pi) * σ ^ 2 := by
        have h1 : Real.pi / (Real.pi / (2 * σ ^ 2)) = 2 * σ ^ 2 := by field_simp [Real.pi_ne_zero, hσ.ne']
        rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]; ring
    _ ≤ σ ^ 2 := by
        have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hpi : 3 < Real.pi := Real.pi_gt_three
        have hrat : 2 * Real.sqrt 2 / Real.pi ≤ 1 := by
          rw [div_le_one Real.pi_pos]; linarith
        nlinarith [sq_nonneg σ]

lemma integral_gaussKer_Ici_le {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ∫ y in Set.Ici r, gaussKer σ y ≤ σ ^ 2 / r ^ 2 := by
  have hle : ∫ y in Set.Ici r, gaussKer σ y ≤ (1 / r ^ 2) * ∫ y in Set.Ici r, y ^ 2 * gaussKer σ y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_gaussKer hσ).integrableOn
      ((integrable_sq_mul_gaussKer hσ).const_mul _).integrableOn measurableSet_Ici fun y hy => ?_
    have hy_ge : r ≤ y := hy
    have hsq : r ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hr.le hy_ge 2
    have h1 : 1 ≤ (1 / r ^ 2) * y ^ 2 := by rw [one_div, inv_mul_eq_div, one_le_div (sq_pos_of_pos hr)]; exact hsq
    calc gaussKer σ y = 1 * gaussKer σ y := (one_mul _).symm
      _ ≤ ((1 / r ^ 2) * y ^ 2) * gaussKer σ y := mul_le_mul_of_nonneg_right h1 (gaussKer_nonneg hσ y)
      _ = (1 / r ^ 2) * (y ^ 2 * gaussKer σ y) := by ring
  have hsub : ∫ y in Set.Ici r, y ^ 2 * gaussKer σ y ≤ ∫ y : ℝ, y ^ 2 * gaussKer σ y :=
    setIntegral_le_integral (integrable_sq_mul_gaussKer hσ)
      (Filter.Eventually.of_forall fun y => mul_nonneg (sq_nonneg y) (gaussKer_nonneg hσ y))
  calc ∫ y in Set.Ici r, gaussKer σ y
      ≤ (1 / r ^ 2) * ∫ y in Set.Ici r, y ^ 2 * gaussKer σ y := hle
    _ ≤ (1 / r ^ 2) * σ ^ 2 := mul_le_mul_of_nonneg_left (hsub.trans (integral_sq_mul_gaussKer_le hσ)) (by positivity)
    _ = σ ^ 2 / r ^ 2 := by ring

lemma integral_gaussKer_Iic_le {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ∫ y in Set.Iic (-r), gaussKer σ y ≤ σ ^ 2 / r ^ 2 := by
  have hle : ∫ y in Set.Iic (-r), gaussKer σ y ≤ (1 / r ^ 2) * ∫ y in Set.Iic (-r), y ^ 2 * gaussKer σ y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_gaussKer hσ).integrableOn
      ((integrable_sq_mul_gaussKer hσ).const_mul _).integrableOn measurableSet_Iic fun y hy => ?_
    have hy_le : y ≤ -r := hy
    have hsq : r ^ 2 ≤ y ^ 2 := by nlinarith
    have h1 : 1 ≤ (1 / r ^ 2) * y ^ 2 := by rw [one_div, inv_mul_eq_div, one_le_div (sq_pos_of_pos hr)]; exact hsq
    calc gaussKer σ y = 1 * gaussKer σ y := (one_mul _).symm
      _ ≤ ((1 / r ^ 2) * y ^ 2) * gaussKer σ y := mul_le_mul_of_nonneg_right h1 (gaussKer_nonneg hσ y)
      _ = (1 / r ^ 2) * (y ^ 2 * gaussKer σ y) := by ring
  have hsub : ∫ y in Set.Iic (-r), y ^ 2 * gaussKer σ y ≤ ∫ y : ℝ, y ^ 2 * gaussKer σ y :=
    setIntegral_le_integral (integrable_sq_mul_gaussKer hσ)
      (Filter.Eventually.of_forall fun y => mul_nonneg (sq_nonneg y) (gaussKer_nonneg hσ y))
  calc ∫ y in Set.Iic (-r), gaussKer σ y
      ≤ (1 / r ^ 2) * ∫ y in Set.Iic (-r), y ^ 2 * gaussKer σ y := hle
    _ ≤ (1 / r ^ 2) * σ ^ 2 := mul_le_mul_of_nonneg_left (hsub.trans (integral_sq_mul_gaussKer_le hσ)) (by positivity)
    _ = σ ^ 2 / r ^ 2 := by ring

/-- Pointwise bounds on `boxGaussKer δ σ y` and its error from the sharp boxcar `boxInd δ y`. -/
lemma boxGaussKer_bounds {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (y : ℝ) :
    0 ≤ boxGaussKer δ σ y ∧ boxGaussKer δ σ y ≤ 1 / δ ∧
    |boxInd δ y - boxGaussKer δ σ y| ≤ 1 / δ ∧
    (y < 0 → |boxInd δ y - boxGaussKer δ σ y| ≤ (1 / δ) * (σ ^ 2 / y ^ 2)) ∧
    (δ < y → |boxInd δ y - boxGaussKer δ σ y| ≤ (1 / δ) * (σ ^ 2 / (y - δ) ^ 2)) ∧
    (0 < y → y < δ → |boxInd δ y - boxGaussKer δ σ y| ≤ (1 / δ) * (σ ^ 2 / y ^ 2 + σ ^ 2 / (y - δ) ^ 2)) := by
  have hchg : ∫ s in Set.Icc (0 : ℝ) δ, gaussKer σ (y - s) = ∫ u in Set.Icc (y - δ) y, gaussKer σ u := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hδ.le, ← intervalIntegral.integral_of_le (by linarith : y - δ ≤ y)]
    exact (intervalIntegral.integral_comp_sub_left (gaussKer σ) y (a := 0) (b := δ)).trans (by simp)
  have hbox_eq : boxGaussKer δ σ y = (1 / δ) * ∫ u in Set.Icc (y - δ) y, gaussKer σ u := by
    unfold boxGaussKer; rw [hchg]
  have hint_nn : 0 ≤ ∫ u in Set.Icc (y - δ) y, gaussKer σ u :=
    setIntegral_nonneg measurableSet_Icc fun u _ => gaussKer_nonneg hσ u
  have hint_le1 : ∫ u in Set.Icc (y - δ) y, gaussKer σ u ≤ 1 := by
    rw [← integral_gaussKer hσ]
    exact setIntegral_le_integral (integrable_gaussKer hσ) (Filter.Eventually.of_forall (gaussKer_nonneg hσ))
  have hnn : 0 ≤ boxGaussKer δ σ y := by rw [hbox_eq]; positivity
  have hle : boxGaussKer δ σ y ≤ 1 / δ := by rw [hbox_eq]; nlinarith [one_div_pos.mpr hδ]
  have habs_le : |boxInd δ y - boxGaussKer δ σ y| ≤ 1 / δ := by
    unfold boxInd; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  refine ⟨hnn, hle, habs_le, ?_, ?_, ?_⟩
  · intro hy
    have hind : boxInd δ y = 0 := by unfold boxInd; exact ite_eq_right_iff.mpr fun h => by linarith [h.1]
    rw [hind, zero_sub, abs_neg, abs_of_nonneg hnn, hbox_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : Set.Icc (y - δ) y ⊆ Set.Iic (-(-y)) := by
      intro u hu; simp only [Set.mem_Icc, Set.mem_Iic, neg_neg] at hu ⊢; exact hu.2
    have h1 := setIntegral_mono_set (integrable_gaussKer hσ).integrableOn
      (MeasureTheory.ae_of_all _ (gaussKer_nonneg hσ)) (MeasureTheory.ae_of_all _ hsub)
    have h2 := integral_gaussKer_Iic_le hσ (show 0 < -y by linarith)
    simpa [neg_sq] using h1.trans h2
  · intro hy
    have hind : boxInd δ y = 0 := by unfold boxInd; exact ite_eq_right_iff.mpr fun h => by linarith [h.2]
    rw [hind, zero_sub, abs_neg, abs_of_nonneg hnn, hbox_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : Set.Icc (y - δ) y ⊆ Set.Ici (y - δ) := fun u hu => hu.1
    have h1 := setIntegral_mono_set (integrable_gaussKer hσ).integrableOn
      (MeasureTheory.ae_of_all _ (gaussKer_nonneg hσ)) (MeasureTheory.ae_of_all _ hsub)
    exact h1.trans (integral_gaussKer_Ici_le hσ (by linarith))
  · intro hy0 hyδ
    have hind : boxInd δ y = 1 / δ := by unfold boxInd; exact ite_eq_left_iff.mpr fun h => (h ⟨hy0, hyδ.le⟩).elim
    rw [hind, abs_of_nonneg (by linarith), hbox_eq]
    have h1 : 1 / δ - (1 / δ) * ∫ u in Set.Icc (y - δ) y, gaussKer σ u =
        (1 / δ) * (1 - ∫ u in Set.Icc (y - δ) y, gaussKer σ u) := by ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcompl : 1 - ∫ u in Set.Icc (y - δ) y, gaussKer σ u = ∫ u in (Set.Icc (y - δ) y)ᶜ, gaussKer σ u := by
      have hadd := integral_add_compl (s := Set.Icc (y - δ) y) measurableSet_Icc (integrable_gaussKer hσ)
      rw [integral_gaussKer hσ] at hadd; linarith
    rw [hcompl]
    have hcov : (Set.Icc (y - δ) y)ᶜ ⊆ Set.Iic (-(δ - y)) ∪ Set.Ici y := by
      intro u hu
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu
      rcases hu with hlt | hgt
      · exact Or.inl (by simp only [Set.mem_Iic]; linarith)
      · exact Or.inr (by simp only [Set.mem_Ici]; linarith)
    have hmono := setIntegral_mono_set (integrable_gaussKer hσ).integrableOn
      (MeasureTheory.ae_of_all _ (gaussKer_nonneg hσ)) (MeasureTheory.ae_of_all _ hcov)
    have hdisj : Disjoint (Set.Iic (-(δ - y))) (Set.Ici y) :=
      Set.disjoint_left.mpr fun u h1 h2 => by simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2; linarith
    have hunion := setIntegral_union hdisj measurableSet_Ici
      (integrable_gaussKer hσ).integrableOn (integrable_gaussKer hσ).integrableOn
    have hleft := integral_gaussKer_Iic_le hσ (show 0 < δ - y by linarith)
    have hright := integral_gaussKer_Ici_le hσ hy0
    have hsq_eq : (δ - y) ^ 2 = (y - δ) ^ 2 := by ring
    rw [hsq_eq] at hleft
    linarith [hmono, hunion]

/-- Exact Gaussian convolution–Fourier identity:
`∫ v : ℝ, gaussKer σ (v - a) * gaussKer σ (v - b) =
  ∫ ξ : ℝ, (Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) * cexp (2 * Real.pi * I * (b - a) * ξ)`. -/
lemma integral_gaussKer_mul_eq_fourier {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    ((∫ v : ℝ, gaussKer σ (v - a) * gaussKer σ (v - b) : ℝ) : ℂ) =
      ∫ ξ : ℝ, (Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((b - a : ℝ) : ℂ) * (ξ : ℂ)) := by
  have hlhs : ∫ v : ℝ, gaussKer σ (v - a) * gaussKer σ (v - b) =
      (1 / (Real.sqrt 2 * σ)) * Real.exp (-Real.pi / (2 * σ ^ 2) * (a - b) ^ 2) := by
    have hpt : ∀ v : ℝ, gaussKer σ (v - a) * gaussKer σ (v - b) =
        ((1 / σ ^ 2) * Real.exp (-Real.pi / (2 * σ ^ 2) * (a - b) ^ 2)) *
          Real.exp (-(2 * Real.pi / σ ^ 2) * (v - (a + b) / 2) ^ 2) := fun v => by
      unfold gaussKer
      rw [show (1 / σ) * Real.exp (-Real.pi * ((v - a) / σ) ^ 2) * ((1 / σ) * Real.exp (-Real.pi * ((v - b) / σ) ^ 2)) =
          (1 / σ ^ 2) * (Real.exp (-Real.pi * ((v - a) / σ) ^ 2) * Real.exp (-Real.pi * ((v - b) / σ) ^ 2)) by ring,
        ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; field_simp [hσ.ne']; ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_sub_right_eq_self (fun v : ℝ => Real.exp (-(2 * Real.pi / σ ^ 2) * v ^ 2)) ((a + b) / 2),
      integral_gaussian]
    have hsqrt : Real.sqrt (Real.pi / (2 * Real.pi / σ ^ 2)) = σ / Real.sqrt 2 := by
      have h1 : Real.pi / (2 * Real.pi / σ ^ 2) = σ ^ 2 / 2 := by field_simp [Real.pi_ne_zero, hσ.ne']
      rw [h1, Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le]
    rw [hsqrt]; field_simp [hσ.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hrhs : ∫ ξ : ℝ, (Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((b - a : ℝ) : ℂ) * (ξ : ℂ)) =
      (((1 / (Real.sqrt 2 * σ)) * Real.exp (-Real.pi / (2 * σ ^ 2) * (a - b) ^ 2) : ℝ) : ℂ) := by
    have hfg := congrFun (fourier_gaussian_pi (b := ((2 * σ ^ 2 : ℝ) : ℂ))
      (by simp only [Complex.ofReal_re]; positivity)) (a - b)
    rw [Real.fourier_real_eq_integral_exp_smul] at hfg
    have hintegrand : ∀ ξ : ℝ,
        Complex.exp (↑(-2 * Real.pi * ξ * (a - b)) * I) •
          Complex.exp (-↑Real.pi * ((2 * σ ^ 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2) =
        (Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * I * ((b - a : ℝ) : ℂ) * (ξ : ℂ)) := fun ξ => by
      rw [smul_eq_mul, mul_comm, Complex.ofReal_exp]; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    simp_rw [hintegrand] at hfg
    rw [hfg]
    have hpow : (((2 * σ ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt 2 * σ : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2)]
      congr 1
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]
    have hpow' : (((2 * σ ^ 2 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) = ((Real.sqrt 2 * σ : ℝ) : ℂ) := hpow
    rw [hpow']
    conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; field_simp [hσ.ne']
  rw [hlhs, hrhs]

/-- Non-vacuity witness for `T3D_MR_ParsevalPart1`. -/
example : ∫ y : ℝ, gaussKer 1 y = 1 :=
  integral_gaussKer zero_lt_one

end HardGapBarrier1.ShellLowerBound
