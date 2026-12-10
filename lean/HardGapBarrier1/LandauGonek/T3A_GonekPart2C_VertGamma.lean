/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_GonekPart1D_PrimePowers
import HardGapBarrier1.LandauGonek.T3A_GonekPart2A_Detour
import FormalMath.Zeta23.WeilEF.GammaRBracket
import FormalMath.Zeta23.GammaFacts.StirlingVert
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Track 3A — Landau–Gonek Part 2C: Vertical Contour Integrals

Unconditional pure-Mathlib bounds on the right (`Re s = c`) and left (`Re s = 1 - c`)
vertical sides of the Landau–Gonek rectangle `[1 - c, c] × [T₁, T₂]`, where
`c = gonekC x = 1 + 1 / (2 + log x)`:
1. Oscillatory integral bounds (`integral_cexp_I_mul_le`, `integral_cexp_I_mul_log_le`).
2. Stirling asymptotics for `logDeriv Gammaℝ (c ± i t)` via `Zeta23.StirlingVert.digamma_stirling`
   and vertical `Γℝ` bounds (`vertical_gamma_right_bound`, `vertical_gamma_left_bound`).
3. Uniform Dirichlet-series swap for `ζ'/ζ` on `Re s = c`, yielding `vertical_zeta_left_bound`
   and `vertical_zeta_right_bound` (extracting `-(T₂ - T₁) / (2π) * Λ_ℝ(x)` plus the near-prime
   and tail error terms).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter

namespace HardGapBarrier1.LandauGonek

noncomputable section

/-! ## 1. Oscillatory Integral Bounds -/

lemma norm_cexp_I_mul_real (y : ℝ) : ‖Complex.exp (I * (y : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

lemma integral_cexp_I_mul_le {a b ω : ℝ} (hab : a ≤ b) (hω : ω ≠ 0) :
    ‖∫ t in a..b, Complex.exp (I * ((t : ℂ) * (ω : ℂ)))‖ ≤ min (b - a) (2 / |ω|) := by
  apply le_min
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t : ℝ => Complex.exp (I * ((t : ℂ) * (ω : ℂ)))) (C := 1) fun t _ => by
        rw [show ((t : ℂ) * (ω : ℂ)) = ((t * ω : ℝ) : ℂ) by push_cast; rfl, norm_cexp_I_mul_real]
    rw [one_mul, abs_of_nonneg (by linarith)] at h
    exact h
  · have hIω : I * (ω : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun u : ℝ => Complex.exp (I * ((u : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))
          (Complex.exp (I * ((t : ℂ) * (ω : ℂ)))) t := fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => I * ((u : ℂ) * (ω : ℂ))) (I * (ω : ℂ)) t := by
        have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * (ω : ℂ)) (ω : ℂ) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (ω : ℂ)
        simpa [mul_assoc] using hlin.const_mul I
      have h2 := h1.cexp.div_const (I * (ω : ℂ))
      simpa [mul_div_cancel_right₀ _ hIω] using h2
    have hcont : Continuous (fun t : ℝ => Complex.exp (I * ((t : ℂ) * (ω : ℂ)))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hnorm : ‖I * (ω : ℂ)‖ = |ω| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Complex.exp (I * ((b : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)) -
            Complex.exp (I * ((a : ℂ) * (ω : ℂ))) / (I * (ω : ℂ))‖
        ≤ ‖Complex.exp (I * ((b : ℂ) * (ω : ℂ))) / (I * (ω : ℂ))‖ +
            ‖Complex.exp (I * ((a : ℂ) * (ω : ℂ))) / (I * (ω : ℂ))‖ := norm_sub_le _ _
      _ = 1 / |ω| + 1 / |ω| := by
          rw [norm_div, norm_div, hnorm,
            show ((b : ℂ) * (ω : ℂ)) = ((b * ω : ℝ) : ℂ) by push_cast; rfl,
            show ((a : ℂ) * (ω : ℂ)) = ((a * ω : ℝ) : ℂ) by push_cast; rfl,
            norm_cexp_I_mul_real, norm_cexp_I_mul_real]
      _ = 2 / |ω| := by ring

lemma integral_cexp_I_mul_log_le {a b ω : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hω : 0 < ω) :
    ‖∫ t in a..b, Complex.exp (I * ((t : ℂ) * (ω : ℂ))) * (Real.log t : ℂ)‖ ≤
      3 * Real.log b * min (b - a) (1 / ω) := by
  have hb : 1 ≤ b := ha.trans hab
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb
  have hlog_le : ∀ t ∈ Set.Icc a b, 0 ≤ Real.log t ∧ Real.log t ≤ Real.log b := fun t ht =>
    ⟨Real.log_nonneg (ha.trans ht.1), Real.log_le_log (by linarith [ht.1]) ht.2⟩
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t : ℝ => Complex.exp (I * ((t : ℂ) * (ω : ℂ))) * (Real.log t : ℂ))
      (C := Real.log b) fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        rw [norm_mul, show ((t : ℂ) * (ω : ℂ)) = ((t * ω : ℝ) : ℂ) by push_cast; rfl,
          norm_cexp_I_mul_real, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hlog_le t ⟨ht.1.le, ht.2⟩).1]
        exact (hlog_le t ⟨ht.1.le, ht.2⟩).2
    rw [abs_of_nonneg (by linarith)] at h
    nlinarith [hlogb]
  · -- Integration by parts: u(t) = log t, v(t) = exp(I*t*ω) / (I*ω)
    have hIω : I * (ω : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne')
    have hnorm : ‖I * (ω : ℂ)‖ = ω := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω]
    have hu : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t⁻¹ : ℝ) : ℂ) t := fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      exact (Real.hasDerivAt_log (by linarith [ht.1])).ofReal_comp
    have hv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => Complex.exp (I * ((x : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))
          (Complex.exp (I * ((t : ℂ) * (ω : ℂ)))) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => I * ((x : ℂ) * (ω : ℂ))) (I * (ω : ℂ)) t := by
        simpa [mul_assoc] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (ω : ℂ)).const_mul I
      simpa [mul_div_cancel_right₀ _ hIω] using h1.cexp.div_const (I * (ω : ℂ))
    have hu'_int : IntervalIntegrable (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact Complex.continuous_ofReal.continuousOn.comp
        (continuousOn_id.inv₀ fun t ht => show t ≠ 0 from ne_of_gt (by linarith [ht.1])) (Set.mapsTo_univ _ _)
    have hv'_int : IntervalIntegrable (fun t : ℝ => Complex.exp (I * ((t : ℂ) * (ω : ℂ)))) volume a b :=
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (I * ((t : ℂ) * (ω : ℂ)))).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hcomm : (∫ t in a..b, Complex.exp (I * ((t : ℂ) * (ω : ℂ))) * (Real.log t : ℂ)) =
        ∫ t in a..b, (Real.log t : ℂ) * Complex.exp (I * ((t : ℂ) * (ω : ℂ))) :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [hcomm, hibp]
    have hrem : ‖∫ t in a..b, ((t⁻¹ : ℝ) : ℂ) *
        (Complex.exp (I * ((t : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))‖ ≤ Real.log b / ω := by
      have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab (f := fun t : ℝ =>
        ((t⁻¹ : ℝ) : ℂ) * (Complex.exp (I * ((t : ℂ) * (ω : ℂ))) / (I * (ω : ℂ))))
      have hpt : ∫ t in a..b, ‖((t⁻¹ : ℝ) : ℂ) *
          (Complex.exp (I * ((t : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))‖ =
          ∫ t in a..b, (t⁻¹ : ℝ) * (1 / ω) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hab] at ht
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (by linarith [ht.1])),
          show ((t : ℂ) * (ω : ℂ)) = ((t * ω : ℝ) : ℂ) by push_cast; rfl, norm_cexp_I_mul_real, hnorm]
      have hinv : ∫ t in a..b, (t⁻¹ : ℝ) = Real.log (b / a) := by
        rw [integral_inv_of_pos (by linarith) (by linarith)]
      rw [hpt, intervalIntegral.integral_mul_const, hinv] at hle
      calc _ ≤ Real.log (b / a) * (1 / ω) := hle
        _ ≤ Real.log b * (1 / ω) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact Real.log_le_log (by positivity) (div_le_self (by linarith) ha)
        _ = Real.log b / ω := by ring
    have hbd1 : ‖(Real.log b : ℂ) * (Complex.exp (I * ((b : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))‖ ≤
        Real.log b / ω := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogb,
        show ((b : ℂ) * (ω : ℂ)) = ((b * ω : ℝ) : ℂ) by push_cast; rfl, norm_cexp_I_mul_real, hnorm]
      ring_nf; exact le_rfl
    have hbd2 : ‖(Real.log a : ℂ) * (Complex.exp (I * ((a : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))‖ ≤
        Real.log b / ω := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ha),
        show ((a : ℂ) * (ω : ℂ)) = ((a * ω : ℝ) : ℂ) by push_cast; rfl, norm_cexp_I_mul_real, hnorm]
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hab) hω.le
    calc ‖(Real.log b : ℂ) * (Complex.exp (I * ((b : ℂ) * (ω : ℂ))) / (I * (ω : ℂ))) -
            (Real.log a : ℂ) * (Complex.exp (I * ((a : ℂ) * (ω : ℂ))) / (I * (ω : ℂ))) -
            ∫ t in a..b, ((t⁻¹ : ℝ) : ℂ) *
              (Complex.exp (I * ((t : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))‖
        ≤ ‖(Real.log b : ℂ) * (Complex.exp (I * ((b : ℂ) * (ω : ℂ))) / (I * (ω : ℂ))) -
            (Real.log a : ℂ) * (Complex.exp (I * ((a : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))‖ +
          ‖∫ t in a..b, ((t⁻¹ : ℝ) : ℂ) *
              (Complex.exp (I * ((t : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))‖ := norm_sub_le _ _
      _ ≤ ‖(Real.log b : ℂ) * (Complex.exp (I * ((b : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))‖ +
          ‖(Real.log a : ℂ) * (Complex.exp (I * ((a : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))‖ +
          ‖∫ t in a..b, ((t⁻¹ : ℝ) : ℂ) *
              (Complex.exp (I * ((t : ℂ) * (ω : ℂ))) / (I * (ω : ℂ)))‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ Real.log b / ω + Real.log b / ω + Real.log b / ω := by linarith
      _ = 3 * Real.log b * (1 / ω) := by ring

/-! ## 2. Vertical `Γℝ'/Γℝ` Bounds via Stirling -/

lemma arg_add_I_mul_sub_pi_div_two_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Complex.arg ((a : ℂ) + (b : ℂ) * I) - Real.pi / 2| ≤ 2 * (a / b) := by
  set u : ℂ := (a : ℂ) + (b : ℂ) * I
  have hu_re : u.re = a := by simp [u]
  have hu_im : u.im = b := by simp [u]
  have hu_ne : u ≠ 0 := fun h => by rw [h] at hu_re; simp at hu_re; linarith
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have harg_nonneg : 0 ≤ Complex.arg u := Complex.arg_nonneg_iff.mpr (by rw [hu_im]; linarith)
  have harg_le : Complex.arg u ≤ Real.pi / 2 := by
    by_contra hgt
    push Not at hgt
    have hle_pi : Complex.arg u ≤ Real.pi := Complex.arg_le_pi u
    have hcos_neg : Real.cos (Complex.arg u) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
    rw [Complex.cos_arg hu_ne, hu_re] at hcos_neg
    have : 0 < a / ‖u‖ := div_pos ha hnorm_pos
    linarith
  set θ : ℝ := Real.pi / 2 - Complex.arg u
  have hθ0 : 0 ≤ θ := by simp only [θ]; linarith
  have hθ1 : θ ≤ Real.pi / 2 := by simp only [θ]; linarith
  have hsin : Real.sin θ = a / ‖u‖ := by
    rw [show θ = Real.pi / 2 - Complex.arg u from rfl, Real.sin_pi_div_two_sub,
      Complex.cos_arg hu_ne, hu_re]
  have hjordan : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ0 hθ1
  have hbnorm : b ≤ ‖u‖ := by
    have := Complex.abs_im_le_norm u; rw [hu_im, abs_of_pos hb] at this; exact this
  have hsin_le : Real.sin θ ≤ a / b := by
    rw [hsin]; exact div_le_div_of_nonneg_left ha.le hb hbnorm
  have hθ_le : θ ≤ (Real.pi / 2) * (a / b) := by
    have hπ : 0 < Real.pi := Real.pi_pos
    have h1 : θ ≤ (Real.pi / 2) * Real.sin θ := by
      have := mul_le_mul_of_nonneg_left hjordan (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      field_simp at this ⊢; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hsin_le (by positivity))
  have hπ4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  rw [abs_sub_comm, abs_of_nonneg hθ0]
  exact hθ_le.trans (mul_le_mul_of_nonneg_right hπ4 (by positivity))

lemma logDeriv_Gammaℝ_vert_approx {σ t : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) (ht : 7 ≤ t) :
    let K : ℂ := -((Real.log Real.pi : ℝ) : ℂ) / 2 - ((Real.log 2 : ℝ) : ℂ) / 2
    ‖logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * I) -
      ((1 / 2 : ℂ) * (Real.log t : ℂ) + K + (Real.pi / 4 : ℂ) * I)‖ ≤ 10 / t ∧
    ‖logDeriv Complex.Gammaℝ ((σ : ℂ) - (t : ℂ) * I) -
      ((1 / 2 : ℂ) * (Real.log t : ℂ) + K - (Real.pi / 4 : ℂ) * I)‖ ≤ 10 / t := by
  intro K
  set w : ℂ := ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hw_re : w.re = σ / 2 := by simp [w]
  have hw_im : w.im = t / 2 := by simp [w]
  have hw_re_pos : 0 < w.re := by rw [hw_re]; linarith
  have hw_im_ge : 1 / 2 ≤ |w.im| := by rw [hw_im, abs_of_pos (by linarith)]; linarith
  have hst := Zeta23.StirlingVert.digamma_stirling hw_re_pos hw_im_ge
  rw [hw_im] at hst
  have hwnorm_ge : t / 2 ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w; rw [hw_im, abs_of_pos (by linarith)] at this; exact this
  have hinv : ‖(1 / 2 : ℂ) / w‖ ≤ 1 / t := by
    rw [norm_div, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    calc (1 / 2 : ℝ) / ‖w‖ ≤ (1 / 2) / (t / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hwnorm_ge
      _ = 1 / t := by field_simp
  have hlog_re : |(Complex.log w).re - (Real.log t - Real.log 2)| ≤ 2 / t ^ 2 := by
    rw [Complex.log_re, show ‖w‖ = Real.sqrt ((σ / 2) ^ 2 + (t / 2) ^ 2) by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hw_re, hw_im],
      Real.log_sqrt (by positivity), ← Real.log_div (by linarith) two_ne_zero]
    have heq : (σ / 2) ^ 2 + (t / 2) ^ 2 = (t / 2) ^ 2 * (1 + (σ / t) ^ 2) := by field_simp; ring
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have hdiff : (2 * Real.log (t / 2) + Real.log (1 + (σ / t) ^ 2)) / 2 - Real.log (t / 2) =
        Real.log (1 + (σ / t) ^ 2) / 2 := by ring
    rw [hdiff, abs_of_nonneg (div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg (σ / t)])) (by norm_num))]
    have hln := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (σ / t) ^ 2)
    have hσsq : (σ / t) ^ 2 ≤ 4 / t ^ 2 := by rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : (4 / t ^ 2) / 2 = 2 / t ^ 2 := by ring
    linarith
  have hlog_im : |(Complex.log w).im - Real.pi / 2| ≤ 2 * σ / t := by
    rw [Complex.log_im]
    have := arg_add_I_mul_sub_pi_div_two_le (a := σ / 2) (b := t / 2) (by linarith) (by linarith)
    convert this using 1; field_simp
  have hlog_diff : ‖Complex.log w - ((Real.log t - Real.log 2 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I‖ ≤
      2 / t ^ 2 + 2 * σ / t := by
    set d : ℂ := Complex.log w - ((Real.log t - Real.log 2 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I
    have hdre : d.re = (Complex.log w).re - (Real.log t - Real.log 2) := by
      simp only [d, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero]
    have hdim : d.im = (Complex.log w).im - Real.pi / 2 := by
      simp only [d, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, sub_zero]
    calc ‖d‖ ≤ |d.re| + |d.im| := Complex.norm_le_abs_re_add_abs_im d
      _ ≤ 2 / t ^ 2 + 2 * σ / t := by rw [hdre, hdim]; linarith
  have hdig : ‖Complex.digamma w - (((Real.log t - Real.log 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)‖ ≤
      20 / t := by
    have hsplit : Complex.digamma w - (((Real.log t - Real.log 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) =
        (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) - (1 / 2 : ℂ) / w +
          (Complex.log w - ((Real.log t - Real.log 2 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I) := by ring
    rw [hsplit]
    have htri : ‖(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) - (1 / 2 : ℂ) / w +
          (Complex.log w - ((Real.log t - Real.log 2 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I)‖ ≤
        ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ + ‖(1 / 2 : ℂ) / w‖ +
          ‖Complex.log w - ((Real.log t - Real.log 2 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h12 : 3 / (t / 2) ^ 2 + 1 / t + (2 / t ^ 2 + 2 * σ / t) ≤ 20 / t := by
      have hsq : 1 / t ^ 2 ≤ 1 / (7 * t) := by
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      have h3 : 3 / (t / 2) ^ 2 = 12 * (1 / t ^ 2) := by field_simp; ring
      have h2 : 2 / t ^ 2 = 2 * (1 / t ^ 2) := by ring
      have hσt : 2 * σ / t ≤ 4 / t := div_le_div_of_nonneg_right (by linarith) (by linarith)
      rw [h3, h2]
      have h7 : 14 * (1 / t ^ 2) ≤ 2 / t := by
        calc 14 * (1 / t ^ 2) ≤ 14 * (1 / (7 * t)) := by nlinarith
          _ = 2 / t := by field_simp; ring
      have hsum20 : 2 / t + 1 / t + 4 / t ≤ 20 / t := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
      linarith
    linarith
  have hdig_conj : Complex.digamma (starRingEnd ℂ w) = starRingEnd ℂ (Complex.digamma w) := by
    apply Zeta23.WeilEF.digamma_conj
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp [hw_im] at this
    linarith
  have hplus : logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * I) -
      ((1 / 2 : ℂ) * (Real.log t : ℂ) + K + (Real.pi / 4 : ℂ) * I) =
      (1 / 2 : ℂ) * (Complex.digamma w - (((Real.log t - Real.log 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)) := by
    rw [Zeta23.WeilEF.logDeriv_Gammaℝ (by simp [hσ0])]
    have hdiv : ((σ : ℂ) + (t : ℂ) * I) / 2 = w := by simp [w]; ring
    rw [hdiv]; simp only [K, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hminus : logDeriv Complex.Gammaℝ ((σ : ℂ) - (t : ℂ) * I) -
      ((1 / 2 : ℂ) * (Real.log t : ℂ) + K - (Real.pi / 4 : ℂ) * I) =
      (1 / 2 : ℂ) * starRingEnd ℂ (Complex.digamma w - (((Real.log t - Real.log 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)) := by
    rw [Zeta23.WeilEF.logDeriv_Gammaℝ (by simp [hσ0])]
    have hdiv : ((σ : ℂ) - (t : ℂ) * I) / 2 = starRingEnd ℂ w := by
      simp only [w, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [hdiv, hdig_conj]
    simp only [map_sub, map_add, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, K,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  constructor
  · rw [hplus, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    calc (1 / 2 : ℝ) * ‖Complex.digamma w - (((Real.log t - Real.log 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)‖
        ≤ (1 / 2 : ℝ) * (20 / t) := mul_le_mul_of_nonneg_left hdig (by norm_num)
      _ = 10 / t := by ring
  · rw [hminus, norm_mul, Complex.norm_conj, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    calc (1 / 2 : ℝ) * ‖Complex.digamma w - (((Real.log t - Real.log 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)‖
        ≤ (1 / 2 : ℝ) * (20 / t) := mul_le_mul_of_nonneg_left hdig (by norm_num)
      _ = 10 / t := by ring

lemma gamma_vert_int_helper {x σ T₁ T₂ : ℝ} (hx : 1 < x) (hT₁ : 7 ≤ T₁) (hT : T₁ ≤ T₂)
    (hT3 : T₂ ≤ 3 * T₁) (hxσ : x ^ σ ≤ Real.exp 1 * x)
    (g : ℝ → ℂ) (hg_cont : ContinuousOn g (Set.Icc T₁ T₂))
    (K₀ : ℂ) (hK₀ : ‖K₀‖ ≤ 3)
    (happrox : ∀ t ∈ Set.Icc T₁ T₂, ‖g t - ((1 / 2 : ℂ) * (Real.log t : ℂ) + K₀)‖ ≤ 10 / t) :
    ‖∫ t in T₁..T₂, xPow x ((σ : ℂ) + (t : ℂ) * I) * g t‖ ≤
      150 * (x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x)) := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlogT₂ : 1 ≤ Real.log T₂ := by
    have : Real.exp 1 ≤ T₂ := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T₂ := Real.log_le_log (Real.exp_pos 1) this
  have hfac : ∀ t : ℝ, xPow x ((σ : ℂ) + (t : ℂ) * I) =
      ((x ^ σ : ℝ) : ℂ) * Complex.exp (I * ((t : ℂ) * ((Real.log x : ℝ) : ℂ))) := fun t => by
    unfold xPow
    rw [Real.rpow_def_of_pos hxpos, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  set E : ℝ → ℂ := fun t => g t - ((1 / 2 : ℂ) * (Real.log t : ℂ) + K₀)
  have hsplit : (∫ t in T₁..T₂, xPow x ((σ : ℂ) + (t : ℂ) * I) * g t) =
      ((x ^ σ : ℝ) : ℂ) * (1 / 2 : ℂ) * (∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ))) * (Real.log t : ℂ)) +
      ((x ^ σ : ℝ) : ℂ) * K₀ * (∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ)))) +
      ∫ t in T₁..T₂, xPow x ((σ : ℂ) + (t : ℂ) * I) * E t := by
    have hint1 : IntervalIntegrable (fun t : ℝ => ((x ^ σ : ℝ) : ℂ) * (1 / 2 : ℂ) *
        (Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ))) * (Real.log t : ℂ))) volume T₁ T₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hT]
      exact continuousOn_const.mul ((by fun_prop : Continuous fun t : ℝ => Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ)))).continuousOn.mul
        (Complex.continuous_ofReal.continuousOn.comp (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])) (Set.mapsTo_univ _ _)))
    have hint2 : IntervalIntegrable (fun t : ℝ => ((x ^ σ : ℝ) : ℂ) * K₀ *
        Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ)))) volume T₁ T₂ :=
      (by fun_prop : Continuous fun t : ℝ => ((x ^ σ : ℝ) : ℂ) * K₀ * Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ)))).intervalIntegrable _ _
    have hintE : IntervalIntegrable (fun t : ℝ => xPow x ((σ : ℂ) + (t : ℂ) * I) * E t) volume T₁ T₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hT]
      refine ((differentiable_xPow x).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn.mul ?_
      exact hg_cont.sub ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
        (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])) (Set.mapsTo_univ _ _))).add continuousOn_const)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_add (hint1.add hint2) hintE]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hfac t]; simp only [E]; ring
  rw [hsplit]
  have h1 := integral_cexp_I_mul_log_le (a := T₁) (b := T₂) (ω := Real.log x) (by linarith) hT hlogx
  have h2 := integral_cexp_I_mul_le (a := T₁) (b := T₂) (ω := Real.log x) hT hlogx.ne'
  rw [abs_of_pos hlogx] at h2
  have h2' : min (T₂ - T₁) (2 / Real.log x) ≤ 2 * min (T₂ - T₁) (1 / Real.log x) := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact min_le_min (by linarith) (by ring_nf; exact le_rfl)
  have h3 : ‖∫ t in T₁..T₂, xPow x ((σ : ℂ) + (t : ℂ) * I) * E t‖ ≤ 15 * (Real.exp 1 * x) := by
    have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hT
      (f := fun t : ℝ => xPow x ((σ : ℂ) + (t : ℂ) * I) * E t)
    have hdom : ∫ t in T₁..T₂, ‖xPow x ((σ : ℂ) + (t : ℂ) * I) * E t‖ ≤
        ∫ t in T₁..T₂, (Real.exp 1 * x) * (10 * t⁻¹) := by
      refine intervalIntegral.integral_mono_on hT ?_ ?_ fun t ht => ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hT]
        exact (((differentiable_xPow x).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn.mul
          (hg_cont.sub ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
            (Real.continuousOn_log.mono fun s hs => ne_of_gt (by linarith [hs.1])) (Set.mapsTo_univ _ _))).add continuousOn_const))).norm
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hT]
        exact continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.inv₀ fun s hs => show s ≠ 0 from ne_of_gt (by linarith [hs.1])))
      · rw [norm_mul, norm_xPow hxpos]
        have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
        rw [hre]
        calc x ^ σ * ‖E t‖ ≤ (Real.exp 1 * x) * (10 / t) :=
              mul_le_mul hxσ (happrox t ht) (norm_nonneg _) (by positivity)
          _ = (Real.exp 1 * x) * (10 * t⁻¹) := by ring
    have hinv : ∫ t in T₁..T₂, (Real.exp 1 * x) * (10 * t⁻¹) =
        (Real.exp 1 * x) * 10 * Real.log (T₂ / T₁) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by linarith) (by linarith)]; ring
    have hlog3 : Real.log (T₂ / T₁) ≤ 3 / 2 := by
      have hdiv : T₂ / T₁ ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have h3e : (3 : ℝ) ≤ Real.exp (3 / 2) := by
        have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq : Real.exp 1 * Real.exp 1 * Real.exp 1 = Real.exp (3 / 2) * Real.exp (3 / 2) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (3 / 2)]
      calc Real.log (T₂ / T₁) ≤ Real.log 3 := Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv
        _ ≤ Real.log (Real.exp (3 / 2)) := Real.log_le_log (by norm_num) h3e
        _ = 3 / 2 := Real.log_exp _
    calc _ ≤ (Real.exp 1 * x) * 10 * Real.log (T₂ / T₁) := hle.trans (hdom.trans_eq hinv)
      _ ≤ (Real.exp 1 * x) * 10 * (3 / 2) := by gcongr
      _ = 15 * (Real.exp 1 * x) := by ring
  -- Combine: x * min(T₂-T₁, 1/log x) ≤ 2 * (x + min(T₂-T₁, 1/log x))
  have hxmin : x * min (T₂ - T₁) (1 / Real.log x) ≤ 2 * (x + min (T₂ - T₁) (1 / Real.log x)) := by
    by_cases hx2 : x ≤ 2
    · have hm : 0 ≤ min (T₂ - T₁) (1 / Real.log x) := le_min (by linarith) (by positivity)
      nlinarith
    · push Not at hx2
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hmin2 : min (T₂ - T₁) (1 / Real.log x) ≤ 2 := by
        calc min (T₂ - T₁) (1 / Real.log x) ≤ 1 / Real.log x := min_le_right _ _
          _ ≤ 1 / Real.log 2 := one_div_le_one_div_of_le (by linarith) (Real.log_le_log (by norm_num) hx2.le)
          _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hlog2
          _ = 2 := by norm_num
      have hm : 0 ≤ min (T₂ - T₁) (1 / Real.log x) := le_min (by linarith) (by positivity)
      nlinarith
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hnorm_xσ : ‖((x ^ σ : ℝ) : ℂ)‖ ≤ Real.exp 1 * x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hxpos _)]; exact hxσ
  have htri : ‖((x ^ σ : ℝ) : ℂ) * (1 / 2 : ℂ) * (∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ))) * (Real.log t : ℂ)) +
      ((x ^ σ : ℝ) : ℂ) * K₀ * (∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ)))) +
      ∫ t in T₁..T₂, xPow x ((σ : ℂ) + (t : ℂ) * I) * E t‖ ≤
      ‖((x ^ σ : ℝ) : ℂ) * (1 / 2 : ℂ) * (∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ))) * (Real.log t : ℂ))‖ +
      ‖((x ^ σ : ℝ) : ℂ) * K₀ * (∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ))))‖ +
      ‖∫ t in T₁..T₂, xPow x ((σ : ℂ) + (t : ℂ) * I) * E t‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have ht1 : ‖((x ^ σ : ℝ) : ℂ) * (1 / 2 : ℂ) *
      ∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ))) * (Real.log t : ℂ)‖ ≤
      (3 / 2) * Real.exp 1 * x * Real.log T₂ * min (T₂ - T₁) (1 / Real.log x) := by
    rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hnorm_xσ (by norm_num : (0 : ℝ) ≤ 1 / 2))
      h1 (norm_nonneg _) (by positivity)
    linarith
  have ht2 : ‖((x ^ σ : ℝ) : ℂ) * K₀ *
      ∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * (Real.log x : ℂ)))‖ ≤
      6 * Real.exp 1 * x * Real.log T₂ * min (T₂ - T₁) (1 / Real.log x) := by
    rw [norm_mul, norm_mul]
    have hmul := mul_le_mul (mul_le_mul hnorm_xσ hK₀ (norm_nonneg _) (by positivity)) (h2.trans h2') (norm_nonneg _) (by positivity)
    have hpos : 0 ≤ Real.exp 1 * x * min (T₂ - T₁) (1 / Real.log x) := by
      have : 0 ≤ min (T₂ - T₁) (1 / Real.log x) := le_min (by linarith) (by positivity)
      positivity
    nlinarith
  have hpos_m : 0 ≤ min (T₂ - T₁) (1 / Real.log x) := le_min (by linarith) (by positivity)
  have hsum : (15 / 2 : ℝ) * Real.exp 1 * Real.log T₂ * (x * min (T₂ - T₁) (1 / Real.log x)) +
      15 * Real.exp 1 * x ≤ 150 * (x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x)) := by
    have hA : (15 / 2 : ℝ) * Real.exp 1 ≤ 25 := by linarith
    have hB : 15 * Real.exp 1 * x ≤ 45 * (x * Real.log T₂) := by nlinarith
    have hC : (15 / 2 : ℝ) * Real.exp 1 * Real.log T₂ * (x * min (T₂ - T₁) (1 / Real.log x)) ≤
        50 * (x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x)) := by
      have h1' := mul_le_mul_of_nonneg_left hxmin (by positivity : (0 : ℝ) ≤ (15 / 2) * Real.exp 1 * Real.log T₂)
      have h2' : (15 / 2 : ℝ) * Real.exp 1 * Real.log T₂ * (2 * (x + min (T₂ - T₁) (1 / Real.log x))) ≤
          50 * (x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x)) := by
        have h15 : (15 : ℝ) * Real.exp 1 ≤ 50 := by linarith
        have hm := mul_le_mul_of_nonneg_right h15
          (by positivity : 0 ≤ x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x))
        linarith
      exact h1'.trans h2'
    nlinarith
  linarith

theorem vertical_gamma_bounds {x T₁ T₂ : ℝ} (hx : 1 < x) (hT₁ : 7 ≤ T₁) (hT : T₁ ≤ T₂)
    (hT3 : T₂ ≤ 3 * T₁) :
    let c := gonekC x
    ‖∫ t in T₁..T₂, xPow x ((c : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((c : ℂ) + (t : ℂ) * I)‖ ≤
      150 * (x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x)) ∧
    ‖∫ t in T₁..T₂, xPow x ((1 - c : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((c : ℂ) - (t : ℂ) * I)‖ ≤
      150 * (x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x)) := by
  intro c
  have hc1 : 1 < c := gonekC_gt_one hx
  have hc2 : c < 3 / 2 := gonekC_lt_three_halves hx
  have hxc : x ^ c ≤ Real.exp 1 * x := rpow_gonekC_le hx
  have hx1c : x ^ (1 - c) ≤ Real.exp 1 * x := by
    have h1 : x ^ (1 - c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
    nlinarith [Real.exp_one_gt_d9]
  set K : ℂ := -((Real.log Real.pi : ℝ) : ℂ) / 2 - ((Real.log 2 : ℝ) : ℂ) / 2
  have hK_norm : ‖K‖ ≤ 2 := by
    have hπ1 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hπ2 : Real.log Real.pi ≤ 2 := by
      have : Real.pi ≤ Real.exp 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.pi_lt_four]
      exact (Real.log_le_log Real.pi_pos this).trans (by rw [Real.log_exp])
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have htri := norm_sub_le (-((Real.log Real.pi : ℝ) : ℂ) / 2) (((Real.log 2 : ℝ) : ℂ) / 2)
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hπ1,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)),
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at htri
    linarith
  have hpi4 : ‖(Real.pi / 4 : ℂ) * I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [Real.pi_lt_four]
  have hcont_G : ∀ s : ℂ, 0 < s.re → ContinuousAt (logDeriv Complex.Gammaℝ) s := fun s hs => by
    have han := Zeta23.WeilEF.analyticAt_Gammaℝ hs
    have hne := Complex.Gammaℝ_ne_zero_of_re_pos hs
    have hld : ContinuousAt (fun z => deriv Complex.Gammaℝ z / Complex.Gammaℝ z) s :=
      han.deriv.continuousAt.div han.continuousAt hne
    exact hld.congr (Filter.Eventually.of_forall fun z => by simp [logDeriv_apply])
  have hcont_p : ContinuousOn (fun t : ℝ => logDeriv Complex.Gammaℝ ((c : ℂ) + (t : ℂ) * I)) (Set.Icc T₁ T₂) :=
    fun t _ => ((hcont_G _ (by simp; linarith)).comp_of_eq
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt) rfl).continuousWithinAt
  have hcont_m : ContinuousOn (fun t : ℝ => logDeriv Complex.Gammaℝ ((c : ℂ) - (t : ℂ) * I)) (Set.Icc T₁ T₂) :=
    fun t _ => ((hcont_G _ (by simp; linarith)).comp_of_eq
      ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt) rfl).continuousWithinAt
  constructor
  · exact gamma_vert_int_helper hx hT₁ hT hT3 hxc
      (fun t : ℝ => logDeriv Complex.Gammaℝ ((c : ℂ) + (t : ℂ) * I)) hcont_p
      (K + (Real.pi / 4 : ℂ) * I) ((norm_add_le _ _).trans (by linarith)) fun t ht => by
        have h := (logDeriv_Gammaℝ_vert_approx (σ := c) (t := t) (by linarith) (by linarith) (by linarith [ht.1])).1
        have hrew : (1 / 2 : ℂ) * (Real.log t : ℂ) + (K + (Real.pi / 4 : ℂ) * I) =
            (1 / 2 : ℂ) * (Real.log t : ℂ) + K + (Real.pi / 4 : ℂ) * I := by ring
        rw [hrew]; exact h
  · have hcast : (∫ t in T₁..T₂, xPow x ((1 - c : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((c : ℂ) - (t : ℂ) * I)) =
        ∫ t in T₁..T₂, xPow x (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((c : ℂ) - (t : ℂ) * I) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [hcast]
    exact gamma_vert_int_helper hx hT₁ hT hT3 hx1c
      (fun t : ℝ => logDeriv Complex.Gammaℝ ((c : ℂ) - (t : ℂ) * I)) hcont_m
      (K - (Real.pi / 4 : ℂ) * I) ((norm_sub_le _ _).trans (by linarith)) fun t ht => by
        have h := (logDeriv_Gammaℝ_vert_approx (σ := c) (t := t) (by linarith) (by linarith) (by linarith [ht.1])).2
        have hrew : (1 / 2 : ℂ) * (Real.log t : ℂ) + (K - (Real.pi / 4 : ℂ) * I) =
            (1 / 2 : ℂ) * (Real.log t : ℂ) + K - (Real.pi / 4 : ℂ) * I := by ring
        rw [hrew]; exact h


lemma abs_log_div_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| / max a b ≤ |Real.log (a / b)| := by
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (by linarith), max_eq_left hba,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hb).mpr hba))]
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    rw [Real.log_div ha.ne' hb.ne', div_le_iff₀ ha]
    have hmul := mul_le_mul_of_nonneg_left h ha.le
    field_simp at hmul; linarith
  · rw [abs_sub_comm, abs_of_nonneg (by linarith), max_eq_right hab,
      ← neg_neg (Real.log (a / b)), abs_neg, ← Real.log_inv, inv_div,
      abs_of_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab))]
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h
    rw [Real.log_div hb.ne' ha.ne', div_le_iff₀ hb]
    have hmul := mul_le_mul_of_nonneg_left h hb.le
    field_simp at hmul; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `vertical_gamma_bounds` instantiated at `x = 2`, `T₁ = 10`, `T₂ = 20`. -/
example :
    ‖∫ t in (10 : ℝ)..(20 : ℝ),
      xPow 2 ((gonekC 2 : ℂ) + (t : ℂ) * I) *
        logDeriv Complex.Gammaℝ ((gonekC 2 : ℂ) + (t : ℂ) * I)‖ ≤
      150 * (2 * Real.log 20 + Real.log 20 * min (20 - 10) (1 / Real.log 2)) :=
  (vertical_gamma_bounds (x := 2) (T₁ := 10) (T₂ := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

end HardGapBarrier1.LandauGonek
