/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_GonekPart2C_VertGamma
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Track 3A — Landau–Gonek Part 2D: Vertical `ζ'/ζ` Dirichlet-Series Bounds

Uniform Dirichlet-series term-by-term integration for `x^s · (ζ'/ζ)(s)` on the vertical lines
`Re s = c` and `Re s = 1 - c` (`c = gonekC x`), extracting `-(T₂ - T₁) / (2π) · Λ_ℝ(x)` plus
the near-prime, closest-prime-power, and far-tail error bounds.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter

namespace HardGapBarrier1.LandauGonek

noncomputable section

/-! ## 3. Vertical `ζ'/ζ` Dirichlet-Series Swap & Bounds -/

lemma hasSum_xPow_mul_logDeriv_zeta {x σ t : ℝ} (hc : 1 < σ) (sign : ℝ) (_hsign : sign = 1 ∨ sign = -1) :
    let s : ℂ := (σ : ℂ) + ((sign * t : ℝ) : ℂ) * I
    HasSum (fun n : ℕ => -(xPow x ((if sign = 1 then σ else 1 - σ : ℝ) + (t : ℂ) * I) *
        LSeries.term (fun k : ℕ => (Λ k : ℂ)) s n))
      (xPow x ((if sign = 1 then σ else 1 - σ : ℝ) + (t : ℂ) * I) * logDeriv riemannZeta s) := by
  intro s
  have hsre : 1 < s.re := by simp [s, hc]
  have hsum : LSeriesSummable (fun k : ℕ => (Λ k : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hsre
  have heq : LSeries (fun k : ℕ => (Λ k : ℂ)) s = -logDeriv riemannZeta s := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hsre, logDeriv_apply, neg_div]
  have hhas : HasSum (LSeries.term (fun k : ℕ => (Λ k : ℂ)) s) (-logDeriv riemannZeta s) := by
    rw [← heq]; exact hsum.hasSum
  have hmul := (hhas.mul_left (xPow x ((if sign = 1 then σ else 1 - σ : ℝ) + (t : ℂ) * I))).neg
  simpa [mul_neg] using hmul

lemma vertical_zeta_swap {x σ T₁ T₂ : ℝ} (hx : 1 < x) (hσ1 : 1 < σ) (hσ2 : σ ≤ 3 / 2)
    (hT : T₁ ≤ T₂) (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
    let α : ℝ := if sign = 1 then σ else 1 - σ
    let F : ℕ → ℝ → ℂ := fun n t => -(xPow x ((α : ℂ) + (t : ℂ) * I) *
        LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((σ : ℂ) + ((sign * t : ℝ) : ℂ) * I) n)
    HasSum (fun n : ℕ => ∫ t in T₁..T₂, F n t)
      (∫ t in T₁..T₂, xPow x ((α : ℂ) + (t : ℂ) * I) *
        logDeriv riemannZeta ((σ : ℂ) + ((sign * t : ℝ) : ℂ) * I)) := by
  intro α F
  have hxpos : 0 < x := by linarith
  have hvol : (volume.restrict (Set.Ioc T₁ T₂)).real Set.univ = T₂ - T₁ := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
  have hF_norm : ∀ n : ℕ, ∀ t : ℝ, ‖F n t‖ = x ^ α * (Λ n / (n : ℝ) ^ σ) := fun n t => by
    simp only [F, norm_neg, norm_mul, norm_xPow hxpos, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      congr 2; simp
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioc T₁ T₂)) := fun n => by
    have hcont : Continuous (F n) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [F, LSeries.term]; exact continuous_const
      · simp only [F, LSeries.term_of_ne_zero hn0]
        have h1 : Continuous (fun t : ℝ => xPow x ((α : ℂ) + (t : ℂ) * I)) :=
          (differentiable_xPow x).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        have h2 : Continuous (fun t : ℝ => (n : ℂ) ^ ((σ : ℂ) + ((sign * t : ℝ) : ℂ) * I)) := by
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
          have heq : (fun t : ℝ => (n : ℂ) ^ ((σ : ℂ) + ((sign * t : ℝ) : ℂ) * I)) =
              fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * ((σ : ℂ) + ((sign * t : ℝ) : ℂ) * I)) := by
            funext t; rw [Complex.cpow_def_of_ne_zero hn_ne]
          rw [heq]; fun_prop
        refine (h1.mul (continuous_const.div h2 fun t => ?_)).neg
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0)]; exact Complex.exp_ne_zero _
    exact hcont.integrableOn_Ioc
  have hsumm : Summable (fun n : ℕ => ∫ t in Set.Ioc T₁ T₂, ‖F n t‖) := by
    have heq : (fun n : ℕ => ∫ t in Set.Ioc T₁ T₂, ‖F n t‖) =
        fun n : ℕ => ((T₂ - T₁) * x ^ α) * (Λ n / (n : ℝ) ^ σ) := by
      funext n
      simp_rw [hF_norm n]
      rw [MeasureTheory.integral_const, hvol, smul_eq_mul]; ring
    rw [heq]
    exact (summable_vonMangoldt_div_rpow hσ1).mul_left _
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsumm
  have hpt : (fun t : ℝ => ∑' n : ℕ, F n t) =
      fun t : ℝ => xPow x ((α : ℂ) + (t : ℂ) * I) *
        logDeriv riemannZeta ((σ : ℂ) + ((sign * t : ℝ) : ℂ) * I) := by
    funext t
    exact (hasSum_xPow_mul_logDeriv_zeta (x := x) hσ1 sign hsign).tsum_eq
  rw [hpt] at hswap
  simpa [intervalIntegral.integral_of_le hT] using hswap

theorem vertical_zeta_left_bound {x T₁ T₂ : ℝ} (hx : 1 < x) (hT : T₁ ≤ T₂) :
    let c := gonekC x
    ‖∫ t in T₁..T₂, xPow x ((1 - c : ℂ) + (t : ℂ) * I) *
        logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I)‖ ≤
      200 * (2 + Real.log x) := by
  intro c
  have hxpos : 0 < x := by linarith
  have hc1 : 1 < c := gonekC_gt_one hx
  have hc2 : c < 3 / 2 := gonekC_lt_three_halves hx
  have hx1c : x ^ (1 - c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
  have hswap := vertical_zeta_swap hx hc1 hc2.le hT (-1) (Or.inr rfl)
  have h1c_eq : ((if (-1 : ℝ) = 1 then c else 1 - c : ℝ) : ℂ) = (1 - c : ℂ) := by
    rw [ite_eq_right_iff.mpr (fun h => by norm_num at h), Complex.ofReal_sub, Complex.ofReal_one]
  have hsub_eq : ∀ t : ℝ, (c : ℂ) + (((-1 : ℝ) * t : ℝ) : ℂ) * I = (c : ℂ) - (t : ℂ) * I := fun t => by
    push_cast; ring
  have hf1 : (fun n : ℕ => ∫ t in T₁..T₂, -(xPow x (((if (-1 : ℝ) = 1 then c else 1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
        LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((c : ℂ) + (((-1 : ℝ) * t : ℝ) : ℂ) * I) n)) =
      fun n : ℕ => ∫ t in T₁..T₂, -(xPow x ((1 - c : ℂ) + (t : ℂ) * I) *
        LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((c : ℂ) - (t : ℂ) * I) n) := by
    funext n; refine intervalIntegral.integral_congr fun t _ => ?_; rw [h1c_eq, hsub_eq t]
  have hf2 : (∫ t in T₁..T₂, xPow x (((if (-1 : ℝ) = 1 then c else 1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
        logDeriv riemannZeta ((c : ℂ) + (((-1 : ℝ) * t : ℝ) : ℂ) * I)) =
      (∫ t in T₁..T₂, xPow x ((1 - c : ℂ) + (t : ℂ) * I) *
        logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_; rw [h1c_eq, hsub_eq t]
  have hswap' : HasSum (fun n : ℕ => ∫ t in T₁..T₂, -(xPow x ((1 - c : ℂ) + (t : ℂ) * I) *
        LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((c : ℂ) - (t : ℂ) * I) n))
      (∫ t in T₁..T₂, xPow x ((1 - c : ℂ) + (t : ℂ) * I) *
        logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I)) := by
    dsimp only at hswap
    rwa [hf1, hf2] at hswap
  set F : ℕ → ℝ → ℂ := fun n t => -(xPow x ((1 - c : ℂ) + (t : ℂ) * I) *
      LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((c : ℂ) - (t : ℂ) * I) n)
  have hterm : ∀ n : ℕ, ‖∫ t in T₁..T₂, F n t‖ ≤ 3 * (Λ n / (n : ℝ) ^ c) := fun n => by
    by_cases hn2 : n < 2
    · have hΛ0 : Λ n = 0 := by interval_cases n <;> simp
      have hF0 : ∀ t : ℝ, F n t = 0 := fun t => by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [F, LSeries.term]
        · simp [F, LSeries.term_of_ne_zero hn0, hΛ0]
      simp [hF0, hΛ0]
    · push Not at hn2
      have hn0 : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hrew : ∀ t : ℝ, F n t =
          -(((x ^ (1 - c) * (Λ n / (n : ℝ) ^ c) : ℝ) : ℂ) *
            Complex.exp (I * ((t : ℂ) * ((Real.log (x * n) : ℝ) : ℂ)))) := fun t => by
        simp only [F, LSeries.term_of_ne_zero hn0, xPow]
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0),
          Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hnpos,
          Real.log_mul hxpos.ne' hnpos.ne']
        push_cast
        rw [div_eq_mul_inv, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
        congr 1
        have hL : Complex.exp ((1 - (c : ℂ) + (t : ℂ) * I) * (Real.log x : ℂ)) *
            ((Λ n : ℂ) * Complex.exp (-(Complex.log (n : ℂ) * ((c : ℂ) - (t : ℂ) * I)))) =
            (Λ n : ℂ) * Complex.exp ((1 - (c : ℂ) + (t : ℂ) * I) * (Real.log x : ℂ) +
              -(Complex.log (n : ℂ) * ((c : ℂ) - (t : ℂ) * I))) := by
          rw [mul_left_comm, ← Complex.exp_add]
        have hR : Complex.exp ((Real.log x : ℂ) * (1 - (c : ℂ))) *
            ((Λ n : ℂ) * Complex.exp (-(Complex.log (n : ℂ) * (c : ℂ)))) *
            Complex.exp (I * ((t : ℂ) * ((Real.log x : ℂ) + Complex.log (n : ℂ)))) =
            (Λ n : ℂ) * Complex.exp ((Real.log x : ℂ) * (1 - (c : ℂ)) +
              -(Complex.log (n : ℂ) * (c : ℂ)) +
              I * ((t : ℂ) * ((Real.log x : ℂ) + Complex.log (n : ℂ)))) := by
          rw [mul_left_comm (Complex.exp _) (Λ n : ℂ), mul_assoc (Λ n : ℂ),
            ← Complex.exp_add, ← Complex.exp_add]
        rw [hL, hR]; congr 2; ring
      have hωpos : Real.log 2 ≤ Real.log (x * n) :=
        Real.log_le_log (by norm_num) (by nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2])
      have hω0 : 0 < Real.log (x * n) := lt_of_lt_of_le (Real.log_pos one_lt_two) hωpos
      calc ‖∫ t in T₁..T₂, F n t‖
          = ‖-(((x ^ (1 - c) * (Λ n / (n : ℝ) ^ c) : ℝ) : ℂ) *
              ∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * ((Real.log (x * n) : ℝ) : ℂ))))‖ := by
            simp_rw [hrew]; rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
        _ = x ^ (1 - c) * (Λ n / (n : ℝ) ^ c) *
              ‖∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * ((Real.log (x * n) : ℝ) : ℂ)))‖ := by
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hxpos.le _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnpos.le _)))]
        _ ≤ 1 * (Λ n / (n : ℝ) ^ c) * (2 / Real.log (x * n)) := by
            have hosc := (integral_cexp_I_mul_le hT hω0.ne').trans (min_le_right _ _)
            rw [abs_of_pos hω0] at hosc
            exact mul_le_mul (mul_le_mul_of_nonneg_right hx1c (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnpos.le _)))
              hosc (norm_nonneg _) (by positivity)
        _ ≤ 3 * (Λ n / (n : ℝ) ^ c) := by
            have h23 : 2 / Real.log (x * n) ≤ 3 := by
              rw [div_le_iff₀ hω0]
              have := Real.log_two_gt_d9
              linarith
            have hnn : 0 ≤ Λ n / (n : ℝ) ^ c := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnpos.le _)
            nlinarith
  have hnorm_sum : Summable (fun n : ℕ => ‖∫ t in T₁..T₂, F n t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm ((summable_vonMangoldt_div_rpow hc1).mul_left 3)
  calc ‖∫ t in T₁..T₂, xPow x ((1 - c : ℂ) + (t : ℂ) * I) * logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I)‖
      = ‖∑' n : ℕ, ∫ t in T₁..T₂, F n t‖ := by rw [hswap'.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖∫ t in T₁..T₂, F n t‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, 3 * (Λ n / (n : ℝ) ^ c) := hnorm_sum.tsum_le_tsum hterm ((summable_vonMangoldt_div_rpow hc1).mul_left 3)
    _ = 3 * ∑' n : ℕ, Λ n / (n : ℝ) ^ c := tsum_mul_left
    _ ≤ 3 * (50 / (c - 1)) := mul_le_mul_of_nonneg_left (sum_vonMangoldt_rpow_le hc1 hc2.le) (by norm_num)
    _ = 150 * (2 + Real.log x) := by
        have hsub : c - 1 = 1 / (2 + Real.log x) := by simp [c, gonekC]
        rw [hsub]; field_simp; ring
    _ ≤ 200 * (2 + Real.log x) := by nlinarith [Real.log_pos hx]

theorem vertical_zeta_right_bound {x T₁ T₂ : ℝ} (hx : 1 < x) (hT : T₁ ≤ T₂) :
    let c := gonekC x
    ‖(1 / (2 * Real.pi : ℂ)) * (∫ t in T₁..T₂, xPow x ((c : ℂ) + (t : ℂ) * I) *
        logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) +
      (((T₂ - T₁ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ)‖ ≤
      20000 * (x * Real.log (2 * x) * Real.log (Real.log (3 * x)) + x * (2 + Real.log x) +
        Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x)) := by
  intro c
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hc1 : 1 < c := gonekC_gt_one hx
  have hc2 : c < 3 / 2 := gonekC_lt_three_halves hx
  have hxc : x ^ c ≤ Real.exp 1 * x := rpow_gonekC_le hx
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hswap := vertical_zeta_swap hx hc1 hc2.le hT 1 (Or.inl rfl)
  simp only [↓reduceIte, one_mul] at hswap
  set F : ℕ → ℝ → ℂ := fun n t => -(xPow x ((c : ℂ) + (t : ℂ) * I) *
      LSeries.term (fun k : ℕ => (Λ k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n)
  set I_n : ℕ → ℂ := fun n => ∫ t in T₁..T₂, F n t
  set G_n : ℕ → ℂ := fun n => if (n : ℝ) = x then 0 else I_n n
  -- Exact value when (n : ℝ) = x
  have hdiag : ∀ n : ℕ, (n : ℝ) = x → I_n n = -((T₂ - T₁ : ℝ) : ℂ) * (Λ n : ℂ) := fun n hnx => by
    have hn0 : n ≠ 0 := by intro h; subst h; simp at hnx; linarith
    have hFconst : ∀ t : ℝ, F n t = -(Λ n : ℂ) := fun t => by
      have hlogn : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
      simp only [F, LSeries.term_of_ne_zero hn0, xPow]
      rw [← hnx, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0), hlogn,
        mul_div_left_comm, mul_comm ((c : ℂ) + (t : ℂ) * I), div_self (Complex.exp_ne_zero _), mul_one]
    simp only [I_n, hFconst, intervalIntegral.integral_const, Complex.real_smul]
    ring
  -- For (n : ℝ) ≠ x, exact oscillatory bound
  have hoff : ∀ n : ℕ, (n : ℝ) ≠ x →
      ‖I_n n‖ ≤ (x / (n : ℝ)) ^ c * Λ n * min (T₂ - T₁) (2 / |Real.log (x / (n : ℝ))|) := fun n hnx => by
    by_cases hn2 : n < 2
    · have hΛ0 : Λ n = 0 := by interval_cases n <;> simp
      have hF0 : ∀ t : ℝ, F n t = 0 := fun t => by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [F, LSeries.term]
        · simp [F, LSeries.term_of_ne_zero hn0, hΛ0]
      simp [I_n, hF0, hΛ0]
    · push Not at hn2
      have hn0 : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hωne : Real.log (x / (n : ℝ)) ≠ 0 := by
        rw [Real.log_div hxpos.ne' hnpos.ne', sub_ne_zero]
        exact fun h => hnx (Real.log_injOn_pos hnpos hxpos h.symm)
      have hrew : ∀ t : ℝ, F n t =
          -((((x / (n : ℝ)) ^ c * Λ n : ℝ) : ℂ) *
            Complex.exp (I * ((t : ℂ) * ((Real.log (x / (n : ℝ)) : ℝ) : ℂ)))) := fun t => by
        simp only [F, LSeries.term_of_ne_zero hn0, xPow]
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0),
          Real.rpow_def_of_pos (div_pos hxpos hnpos), Real.log_div hxpos.ne' hnpos.ne']
        push_cast
        rw [div_eq_mul_inv, ← Complex.exp_neg]
        congr 1
        have hL : Complex.exp (((c : ℂ) + (t : ℂ) * I) * (Real.log x : ℂ)) *
            ((Λ n : ℂ) * Complex.exp (-(Complex.log (n : ℂ) * ((c : ℂ) + (t : ℂ) * I)))) =
            (Λ n : ℂ) * Complex.exp (((c : ℂ) + (t : ℂ) * I) * (Real.log x : ℂ) +
              -(Complex.log (n : ℂ) * ((c : ℂ) + (t : ℂ) * I))) := by
          rw [mul_left_comm, ← Complex.exp_add]
        have hR : Complex.exp (((Real.log x : ℂ) - Complex.log (n : ℂ)) * (c : ℂ)) * (Λ n : ℂ) *
            Complex.exp (I * ((t : ℂ) * ((Real.log x : ℂ) - Complex.log (n : ℂ)))) =
            (Λ n : ℂ) * Complex.exp (((Real.log x : ℂ) - Complex.log (n : ℂ)) * (c : ℂ) +
              I * ((t : ℂ) * ((Real.log x : ℂ) - Complex.log (n : ℂ)))) := by
          rw [mul_comm (Complex.exp _) (Λ n : ℂ), mul_assoc (Λ n : ℂ), ← Complex.exp_add]
        rw [hL, hR]; congr 2; ring
      calc ‖I_n n‖ = ‖-((((x / (n : ℝ)) ^ c * Λ n : ℝ) : ℂ) *
              ∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * ((Real.log (x / (n : ℝ)) : ℝ) : ℂ))))‖ := by
            simp_rw [I_n, hrew]; rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
        _ = (x / (n : ℝ)) ^ c * Λ n *
              ‖∫ t in T₁..T₂, Complex.exp (I * ((t : ℂ) * ((Real.log (x / (n : ℝ)) : ℝ) : ℂ)))‖ := by
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos hxpos hnpos).le _) ArithmeticFunction.vonMangoldt_nonneg)]
        _ ≤ (x / (n : ℝ)) ^ c * Λ n * min (T₂ - T₁) (2 / |Real.log (x / (n : ℝ))|) :=
            mul_le_mul_of_nonneg_left (integral_cexp_I_mul_le hT hωne)
              (mul_nonneg (Real.rpow_nonneg (div_pos hxpos hnpos).le _) ArithmeticFunction.vonMangoldt_nonneg)
  -- Separate diagonal from ∑' I_n
  have hsumG : HasSum G_n ((∫ t in T₁..T₂, xPow x ((c : ℂ) + (t : ℂ) * I) *
      logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) + ((T₂ - T₁ : ℝ) : ℂ) * (vonMangoldtReal x : ℂ)) := by
    by_cases hfl : (Nat.floor x : ℝ) = x
    · set k := Nat.floor x
      have hsingle : HasSum (fun n : ℕ => if n = k then -I_n k else 0) (-I_n k) := hasSum_ite_eq k _
      have hadd := hswap.add hsingle
      have hfun : (fun n : ℕ => I_n n + if n = k then -I_n k else 0) = G_n := by
        funext n
        by_cases hnk : n = k
        · subst hnk; simp [G_n, hfl]
        · have hne : (n : ℝ) ≠ x := by rw [← hfl]; exact Nat.cast_injective.ne hnk
          simp [G_n, hnk, hne]
      rw [hfun, hdiag k hfl, neg_mul, neg_neg] at hadd
      have hvm : vonMangoldtReal x = Λ k := by simp [vonMangoldtReal, hfl, k]
      simpa [hvm] using hadd
    · have hfun : I_n = G_n := by
        funext n
        have hne : (n : ℝ) ≠ x := fun h => hfl (by rw [← h, Nat.floor_natCast])
        simp [G_n, hne]
      have hvm : vonMangoldtReal x = 0 := by simp [vonMangoldtReal, hfl]
      simpa [hfun, hvm] using hswap
  -- Show ‖∑' G_n‖ ≤ 100000 * (...) and then divide by 2π > 6 to get ≤ 20000 * (...)
  have hnorm_G_sum : Summable (fun n : ℕ => ‖G_n n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_vonMangoldt_div_rpow hc1).mul_left ((T₂ - T₁) * x ^ c))
    by_cases hnx : (n : ℝ) = x
    · simp only [G_n, hnx, ↓reduceIte, norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith : 0 ≤ T₂ - T₁) (Real.rpow_nonneg hxpos.le c))
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hxpos.le c))
    · simp only [G_n, hnx, ↓reduceIte]
      have h1 := (hoff n hnx).trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (mul_nonneg (Real.rpow_nonneg (div_nonneg hxpos.le (Nat.cast_nonneg n)) _) ArithmeticFunction.vonMangoldt_nonneg))
      rw [Real.div_rpow hxpos.le (Nat.cast_nonneg n)] at h1
      linarith [show x ^ c / (n : ℝ) ^ c * Λ n * (T₂ - T₁) = (T₂ - T₁) * x ^ c * (Λ n / (n : ℝ) ^ c) by ring]
  have htsum_bound : ∑' n : ℕ, ‖G_n n‖ ≤
      100000 * (x * Real.log (2 * x) * Real.log (Real.log (3 * x)) + x * (2 + Real.log x) +
        Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x)) := by
    have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
    have hll_pos : 0 < Real.log (Real.log (3 * x)) := log_log_three_mul_pos (by linarith)
    have hmin_nn : 0 ≤ min (T₂ - T₁) (x / distNearestPrimePow x) :=
      le_min (by linarith) (div_nonneg hxpos.le (distNearestPrimePow_pos x).le)
    by_cases hx32 : x < 3 / 2
    · have hpt : ∀ n : ℕ, ‖G_n n‖ ≤ 8 * x ^ c * (Λ n / (n : ℝ) ^ c) := fun n => by
        by_cases hn2 : n < 2
        · have hΛ0 : Λ n = 0 := by interval_cases n <;> simp
          by_cases hnx : (n : ℝ) = x
          · simp [G_n, hnx, hΛ0]
          · have := hoff n hnx; simp [G_n, hnx, hΛ0] at this ⊢; exact this
        · push Not at hn2
          have hnx : (n : ℝ) ≠ x := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            linarith
          simp only [G_n, hnx, ↓reduceIte]
          have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
          have hlog43 : (1 / 4 : ℝ) ≤ |Real.log (x / (n : ℝ))| := by
            have h1 : (4 / 3 : ℝ) ≤ (n : ℝ) / x := by
              rw [le_div_iff₀ hxpos]
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
              linarith
            have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
            rw [show Real.log (3 / 4) = -Real.log (4 / 3) by rw [← Real.log_inv]; norm_num] at h2
            have h3 : Real.log (4 / 3) ≤ Real.log ((n : ℝ) / x) := Real.log_le_log (by norm_num) h1
            rw [← neg_neg (Real.log (x / (n : ℝ))), abs_neg, ← Real.log_inv, inv_div,
              abs_of_nonneg (by linarith)]
            linarith
          have h28 : 2 / |Real.log (x / (n : ℝ))| ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
          calc ‖I_n n‖ ≤ (x / (n : ℝ)) ^ c * Λ n * (2 / |Real.log (x / (n : ℝ))|) :=
                (hoff n hnx).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
            _ ≤ (x / (n : ℝ)) ^ c * Λ n * 8 := mul_le_mul_of_nonneg_left h28 (by positivity)
            _ = 8 * x ^ c * (Λ n / (n : ℝ) ^ c) := by rw [Real.div_rpow hxpos.le hnpos.le]; ring
      calc ∑' n : ℕ, ‖G_n n‖ ≤ ∑' n : ℕ, 8 * x ^ c * (Λ n / (n : ℝ) ^ c) :=
            hnorm_G_sum.tsum_le_tsum hpt ((summable_vonMangoldt_div_rpow hc1).mul_left _)
        _ = 8 * x ^ c * ∑' n : ℕ, Λ n / (n : ℝ) ^ c := tsum_mul_left
        _ ≤ 8 * (Real.exp 1 * x) * (50 / (c - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hxc (by norm_num)) (sum_vonMangoldt_rpow_le hc1 hc2.le)
              (tsum_nonneg fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              (by positivity)
        _ = 400 * Real.exp 1 * x * (2 + Real.log x) := by
            have hsub : c - 1 = 1 / (2 + Real.log x) := by simp [c, gonekC]
            rw [hsub]; field_simp; ring
        _ ≤ 100000 * (x * Real.log (2 * x) * Real.log (Real.log (3 * x)) + x * (2 + Real.log x) +
              Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x)) := by
            have h1 : 0 ≤ x * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by positivity
            have h2 : 0 ≤ Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x) := by positivity
            have h3 : 0 ≤ x * (2 + Real.log x) := by positivity
            have h400 : 400 * Real.exp 1 ≤ 1200 := by linarith
            have hmul : 400 * Real.exp 1 * x * (2 + Real.log x) ≤ 1200 * (x * (2 + Real.log x)) := by
              have := mul_le_mul_of_nonneg_right h400 h3
              linarith
            linarith
    · push Not at hx32
      set B : Finset ℕ := (Finset.Icc (Nat.floor (x / 2)) (Nat.ceil (2 * x))).filter
        (fun n : ℕ => x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
      have hsplit_sum : ∑' n : ℕ, ‖G_n n‖ =
          (∑ n ∈ B, ‖G_n n‖) + ∑' n : ℕ, (if n ∈ B then 0 else ‖G_n n‖) := by
        have h1 : HasSum (fun n : ℕ => if n ∈ B then ‖G_n n‖ else 0) (∑ n ∈ B, ‖G_n n‖) := by
          simpa using hasSum_sum_of_ne_finset_zero (s := B)
            (f := fun n : ℕ => if n ∈ B then ‖G_n n‖ else 0)
            (fun n hn => ite_eq_right_iff.mpr fun h => absurd h hn)
        have h2 : Summable (fun n : ℕ => if n ∈ B then 0 else ‖G_n n‖) :=
          Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [norm_nonneg])
            (fun n => by split_ifs <;> simp [norm_nonneg]) hnorm_G_sum
        have hadd := h1.add h2.hasSum
        have hfun : (fun n : ℕ => (if n ∈ B then ‖G_n n‖ else 0) + (if n ∈ B then 0 else ‖G_n n‖)) =
            fun n : ℕ => ‖G_n n‖ := by funext n; split_ifs <;> ring
        rw [hfun] at hadd
        exact hadd.tsum_eq
      have hfar : ∑' n : ℕ, (if n ∈ B then 0 else ‖G_n n‖) ≤ 150 * Real.exp 1 * x * (2 + Real.log x) := by
        have hpt : ∀ n : ℕ, (if n ∈ B then 0 else ‖G_n n‖) ≤ 3 * x ^ c * (Λ n / (n : ℝ) ^ c) := fun n => by
          split_ifs with hnB
          · exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hxpos.le _))
              (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
          · by_cases hn2 : n < 2
            · have hΛ0 : Λ n = 0 := by interval_cases n <;> simp
              by_cases hnx : (n : ℝ) = x
              · simp [G_n, hnx, hΛ0]
              · have := hoff n hnx; simp [G_n, hnx, hΛ0] at this ⊢; exact this
            · push Not at hn2
              have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
              have hout : (n : ℝ) < x / 2 ∨ 2 * x < (n : ℝ) := by
                by_contra h
                push Not at h
                apply hnB
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h⟩
                · exact Nat.floor_le_of_le h.1
                · exact_mod_cast h.2.trans (Nat.le_ceil (2 * x))
              have hnx : (n : ℝ) ≠ x := by rcases hout with h | h <;> linarith
              simp only [G_n, hnx, ↓reduceIte]
              have hlog2 : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
                rcases hout with h | h
                · have h2 : 2 ≤ x / (n : ℝ) := (le_div_iff₀ hnpos).mpr (by linarith)
                  rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
                  exact Real.log_le_log (by norm_num) h2
                · have h2 : 2 ≤ (n : ℝ) / x := (le_div_iff₀ hxpos).mpr (by linarith)
                  rw [← neg_neg (Real.log (x / (n : ℝ))), abs_neg, ← Real.log_inv, inv_div,
                    abs_of_nonneg (Real.log_nonneg (by linarith))]
                  exact Real.log_le_log (by norm_num) h2
              have h23 : 2 / |Real.log (x / (n : ℝ))| ≤ 3 := by
                rw [div_le_iff₀ (lt_of_lt_of_le (Real.log_pos one_lt_two) hlog2)]
                linarith [Real.log_two_gt_d9]
              calc ‖I_n n‖ ≤ (x / (n : ℝ)) ^ c * Λ n * (2 / |Real.log (x / (n : ℝ))|) :=
                    (hoff n hnx).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
                _ ≤ (x / (n : ℝ)) ^ c * Λ n * 3 := mul_le_mul_of_nonneg_left h23 (by positivity)
                _ = 3 * x ^ c * (Λ n / (n : ℝ) ^ c) := by rw [Real.div_rpow hxpos.le hnpos.le]; ring
        have hsum_far : Summable (fun n : ℕ => if n ∈ B then 0 else ‖G_n n‖) :=
          Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [norm_nonneg])
            (fun n => by split_ifs <;> simp [norm_nonneg]) hnorm_G_sum
        calc ∑' n : ℕ, (if n ∈ B then 0 else ‖G_n n‖)
            ≤ ∑' n : ℕ, 3 * x ^ c * (Λ n / (n : ℝ) ^ c) :=
              hsum_far.tsum_le_tsum hpt ((summable_vonMangoldt_div_rpow hc1).mul_left _)
          _ = 3 * x ^ c * ∑' n : ℕ, Λ n / (n : ℝ) ^ c := tsum_mul_left
          _ ≤ 3 * (Real.exp 1 * x) * (50 / (c - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hxc (by norm_num)) (sum_vonMangoldt_rpow_le hc1 hc2.le)
                (tsum_nonneg fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
                (by positivity)
          _ = 150 * Real.exp 1 * x * (2 + Real.log x) := by
              have hsub : c - 1 = 1 / (2 + Real.log x) := by simp [c, gonekC]
              rw [hsub]; field_simp; ring
      rw [hsplit_sum, ← Finset.sum_filter_add_sum_filter_not B (fun n : ℕ => (1 : ℝ) ≤ |x - (n : ℝ)|)]
      have hB_elem : ∀ n ∈ B, (n : ℝ) ≠ x →
          ‖I_n n‖ ≤ 3 * Λ n * min (T₂ - T₁) (4 * x / |x - (n : ℝ)|) := fun n hn hnx => by
        obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
        have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
        have hxn2 : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hnpos).mpr (by linarith)
        have hrpow3 : (x / (n : ℝ)) ^ c ≤ 3 := by
          have h1 : (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
            (Real.rpow_le_rpow (by positivity) hxn2 (by linarith)).trans
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2.le)
          have h2 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
        have hdist_pos : 0 < |x - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hnx))
        have hmax : max x (n : ℝ) ≤ 2 * x := max_le (by linarith) hhi
        have hlog_ge : |x - (n : ℝ)| / (2 * x) ≤ |Real.log (x / (n : ℝ))| :=
          (div_le_div_of_nonneg_left hdist_pos.le (lt_max_of_lt_left hxpos) hmax).trans
            (abs_log_div_ge hxpos hnpos)
        have hinv_le : 2 / |Real.log (x / (n : ℝ))| ≤ 4 * x / |x - (n : ℝ)| := by
          calc 2 / |Real.log (x / (n : ℝ))| ≤ 2 / (|x - (n : ℝ)| / (2 * x)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
            _ = 4 * x / |x - (n : ℝ)| := by field_simp; ring
        calc ‖I_n n‖ ≤ (x / (n : ℝ)) ^ c * Λ n * min (T₂ - T₁) (2 / |Real.log (x / (n : ℝ))|) := hoff n hnx
          _ ≤ 3 * Λ n * min (T₂ - T₁) (4 * x / |x - (n : ℝ)|) := by
              have hm1 : 0 ≤ min (T₂ - T₁) (2 / |Real.log (x / (n : ℝ))|) :=
                le_min (by linarith) (div_nonneg (by norm_num) (abs_nonneg _))
              exact mul_le_mul (mul_le_mul_of_nonneg_right hrpow3 ArithmeticFunction.vonMangoldt_nonneg)
                (min_le_min le_rfl hinv_le) hm1 (by positivity)
      have hB1 : ∑ n ∈ B.filter (fun n : ℕ => (1 : ℝ) ≤ |x - (n : ℝ)|), ‖G_n n‖ ≤
          86400 * x * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
        have hsub : B.filter (fun n : ℕ => (1 : ℝ) ≤ |x - (n : ℝ)|) ⊆
            (Finset.Icc (Nat.floor (x / 2)) (Nat.ceil (2 * x))).filter (fun n : ℕ => (1 : ℝ) ≤ |x - (n : ℝ)|) :=
          fun n hn => by
            obtain ⟨hnB, h1⟩ := Finset.mem_filter.mp hn
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnB).1, h1⟩
        calc ∑ n ∈ B.filter (fun n : ℕ => (1 : ℝ) ≤ |x - (n : ℝ)|), ‖G_n n‖
            ≤ ∑ n ∈ B.filter (fun n : ℕ => (1 : ℝ) ≤ |x - (n : ℝ)|), 12 * x * (Λ n / |x - (n : ℝ)|) := by
              refine Finset.sum_le_sum fun n hn => ?_
              obtain ⟨hnB, h1⟩ := Finset.mem_filter.mp hn
              have hnx : (n : ℝ) ≠ x := fun h => by rw [h, sub_self, abs_zero] at h1; linarith
              simp only [G_n, hnx, ↓reduceIte]
              calc ‖I_n n‖ ≤ 3 * Λ n * min (T₂ - T₁) (4 * x / |x - (n : ℝ)|) := hB_elem n hnB hnx
                _ ≤ 3 * Λ n * (4 * x / |x - (n : ℝ)|) :=
                    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
                _ = 12 * x * (Λ n / |x - (n : ℝ)|) := by ring
          _ = 12 * x * ∑ n ∈ B.filter (fun n : ℕ => (1 : ℝ) ≤ |x - (n : ℝ)|), Λ n / |x - (n : ℝ)| := by
              rw [Finset.mul_sum]
          _ ≤ 12 * x * ∑ n ∈ (Finset.Icc (Nat.floor (x / 2)) (Nat.ceil (2 * x))).filter
                (fun n : ℕ => (1 : ℝ) ≤ |x - (n : ℝ)|), Λ n / |x - (n : ℝ)| := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                div_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _)
          _ ≤ 12 * x * (7200 * Real.log (2 * x) * Real.log (Real.log (3 * x))) :=
              mul_le_mul_of_nonneg_left (sum_vonMangoldt_div_dist_near hx32) (by positivity)
          _ = 86400 * x * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by ring
      have hB0 : ∑ n ∈ B.filter (fun n : ℕ => ¬((1 : ℝ) ≤ |x - (n : ℝ)|)), ‖G_n n‖ ≤
          72 * Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x) := by
        set B0 := B.filter (fun n : ℕ => ¬((1 : ℝ) ≤ |x - (n : ℝ)|))
        have hsub0 : B0 ⊆ {Nat.floor x, Nat.floor x + 1} := fun n hn => by
          have hlt : |x - (n : ℝ)| < 1 := not_le.mp (Finset.mem_filter.mp hn).2
          rw [abs_lt] at hlt
          have hfl1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hxpos.le
          have hfl2 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
          have hlo : Nat.floor x ≤ n := by
            by_contra hlt'; push Not at hlt'
            have : (n : ℝ) + 1 ≤ (Nat.floor x : ℝ) := by exact_mod_cast hlt'
            linarith
          have hhi : n ≤ Nat.floor x + 1 := by
            by_contra hgt'; push Not at hgt'
            have : (Nat.floor x : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hgt'
            linarith
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hcard0 : B0.card ≤ 2 := (Finset.card_le_card hsub0).trans (Finset.card_le_two)
        have hlog2x3 : Real.log (2 * x) ≤ 3 * Real.log x := by
          have hx2 : 2 ≤ x ^ (2 : ℕ) := by nlinarith
          have hx3 : 2 * x ≤ x ^ (3 : ℕ) := by
            calc 2 * x ≤ x ^ (2 : ℕ) * x := mul_le_mul_of_nonneg_right hx2 hxpos.le
              _ = x ^ (3 : ℕ) := by ring
          calc Real.log (2 * x) ≤ Real.log (x ^ (3 : ℕ)) := Real.log_le_log (by positivity) hx3
            _ = 3 * Real.log x := by rw [Real.log_pow]; push_cast; ring
        have hterm0 : ∀ n ∈ B0, ‖G_n n‖ ≤ 36 * Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x) := fun n hn => by
          have hnB := (Finset.mem_filter.mp hn).1
          by_cases hnx : (n : ℝ) = x
          · simp only [G_n, hnx, ↓reduceIte, norm_zero]; positivity
          · simp only [G_n, hnx, ↓reduceIte]
            by_cases hpp : IsPrimePow n
            · have hΛle : Λ n ≤ 3 * Real.log x := by
                have hn2x := (Finset.mem_filter.mp hnB).2.2
                have hnpos : (0 : ℝ) < (n : ℝ) := by linarith [(Finset.mem_filter.mp hnB).2.1]
                exact ArithmeticFunction.vonMangoldt_le_log.trans
                  ((Real.log_le_log hnpos hn2x).trans hlog2x3)
              have hdist : distNearestPrimePow x ≤ |x - (n : ℝ)| := distNearestPrimePow_le hpp hnx
              have hinv : 4 * x / |x - (n : ℝ)| ≤ 4 * (x / distNearestPrimePow x) := by
                rw [mul_div_assoc]
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left hxpos.le (distNearestPrimePow_pos x) hdist) (by norm_num)
              have hmin4 : min (T₂ - T₁) (4 * x / |x - (n : ℝ)|) ≤
                  4 * min (T₂ - T₁) (x / distNearestPrimePow x) := by
                rw [mul_min_of_nonneg _ _ (by norm_num)]
                exact min_le_min (by linarith) hinv
              calc ‖I_n n‖ ≤ 3 * Λ n * min (T₂ - T₁) (4 * x / |x - (n : ℝ)|) := hB_elem n hnB hnx
                _ ≤ 3 * (3 * Real.log x) * (4 * min (T₂ - T₁) (x / distNearestPrimePow x)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hΛle (by norm_num)) hmin4
                      (le_min (by linarith) (by positivity)) (by positivity)
                _ = 36 * Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x) := by ring
            · have hΛ0 : Λ n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
              have h0 := hB_elem n hnB hnx; rw [hΛ0] at h0; simp at h0
              rw [h0, norm_zero]; exact mul_nonneg (mul_nonneg (by norm_num) hlogx_pos.le) hmin_nn
        calc ∑ n ∈ B0, ‖G_n n‖ ≤ ∑ _n ∈ B0, 36 * Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x) :=
              Finset.sum_le_sum hterm0
          _ = (B0.card : ℝ) * (36 * Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (36 * Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard0) (by positivity)
          _ = 72 * Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x) := by ring
      have h1 : 0 ≤ x * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by positivity
      have h2 : 0 ≤ x * (2 + Real.log x) := by positivity
      have h3 : 0 ≤ Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x) := by positivity
      nlinarith [hB1, hB0, hfar]
  -- Finish by factoring out 1 / (2 * π) with 2 * π ≥ 6
  have hrew : (1 / (2 * Real.pi : ℂ)) * (∫ t in T₁..T₂, xPow x ((c : ℂ) + (t : ℂ) * I) *
        logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) +
      (((T₂ - T₁ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * (∑' n : ℕ, G_n n) := by
    rw [hsumG.tsum_eq]; push_cast; ring
  rw [hrew, norm_mul, norm_div, norm_one,
    show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpi6 : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have hnorm_le : ‖∑' n : ℕ, G_n n‖ ≤ ∑' n : ℕ, ‖G_n n‖ := norm_tsum_le_tsum_norm hnorm_G_sum
  have hcomb : ‖∑' n : ℕ, G_n n‖ ≤
      100000 * (x * Real.log (2 * x) * Real.log (Real.log (3 * x)) + x * (2 + Real.log x) +
        Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x)) := hnorm_le.trans htsum_bound
  have hmul := mul_le_mul hpi6 hcomb (norm_nonneg _) (by positivity)
  have hrhs_nn : 0 ≤ x * Real.log (2 * x) * Real.log (Real.log (3 * x)) + x * (2 + Real.log x) +
      Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x) := by
    have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
    have hll_pos : 0 < Real.log (Real.log (3 * x)) := log_log_three_mul_pos (by linarith)
    have hmin_nn : 0 ≤ min (T₂ - T₁) (x / distNearestPrimePow x) :=
      le_min (by linarith) (div_nonneg hxpos.le (distNearestPrimePow_pos x).le)
    positivity
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `vertical_zeta_left_bound` instantiated at `x = 2`, `T₁ = 10`, `T₂ = 20`. -/
example :
    ‖∫ t in (10 : ℝ)..(20 : ℝ),
      xPow 2 ((1 - gonekC 2 : ℂ) + (t : ℂ) * I) *
        logDeriv riemannZeta ((gonekC 2 : ℂ) - (t : ℂ) * I)‖ ≤
      200 * (2 + Real.log 2) :=
  vertical_zeta_left_bound (by norm_num) (by norm_num)

end HardGapBarrier1.LandauGonek
