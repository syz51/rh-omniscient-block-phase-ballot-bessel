/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.SteinhausEvenMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Steinhaus-to-Gaussian Bessel `J₀` Characteristic Function Bound

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
formalization of the 1D and multivariate Steinhaus-to-Gaussian characteristic function comparison:
1. **`steinhausCosCF_sub_exp_le`:** Exact Bessel-`J₀` bound `|J₀(x) - exp(-x²/4)| ≤ x⁴` (`∀ x : ℝ`).
2. **`steinhaus_cf_vs_gaussian`:** Multivariate product characteristic function comparison
   `‖E_rand P (fun θ => exp(i ∑ c_p cos θ_p)) - exp(-(1/4) ∑ c_p²)‖ ≤ ∑_{p ∈ P} c_p⁴`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
  (steinhausPhaseMeasure steinhausMeasure E_rand)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-- Exact Steinhaus cosine characteristic function `J₀(x) = (1/(2π)) ∫_0^{2π} cos(x cos θ) dθ`. -/
def steinhausCosCF (x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ)

private lemma integral_steinhausPhase_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ θ : ℝ, f θ ∂steinhausPhaseMeasure =
      (1 / (2 * Real.pi)) • ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  unfold steinhausPhaseMeasure
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]

private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hrew : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hrew]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_prod]
      have hp1 : ∏ i ∈ s, ‖f i‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact (mul_le_mul_of_nonneg_left hp1 (norm_nonneg (f a - g a))).trans (by rw [mul_one])
    · rw [norm_mul]
      have hga : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self a s)
      have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      calc ‖g a‖ * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖
          ≤ 1 * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ := mul_le_mul_of_nonneg_right hga (norm_nonneg _)
        _ = ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ := one_mul _
        _ ≤ ∑ i ∈ s, ‖f i - g i‖ := hih

/-- **Exact 1D Steinhaus-to-Gaussian Characteristic Function Bound (`|J₀(x) - e^{-x²/4}| ≤ x⁴`):** -/
theorem steinhausCosCF_sub_exp_le (x : ℝ) :
    |steinhausCosCF x - Real.exp (-(x ^ 2 / 4))| ≤ x ^ 4 := by
  by_cases hx : 2 ≤ |x|
  · have hcf_le : |steinhausCosCF x| ≤ 1 := by
      unfold steinhausCosCF
      have h1 : |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ)| ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
        calc |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ)|
            ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (x * Real.cos θ)| :=
              intervalIntegral.abs_integral_le_integral_abs (by positivity)
          _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by positivity)
                ((by fun_prop : Continuous (fun θ : ℝ => |Real.cos (x * Real.cos θ)|)).intervalIntegrable _ _)
                intervalIntegrable_const fun θ _ => Real.abs_cos_le_one _
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
      rwa [one_div_mul_cancel (by positivity : (2 * Real.pi) ≠ 0)] at h2
    have hexp_le : |Real.exp (-(x ^ 2 / 4))| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hx4 : (2 : ℝ) ≤ x ^ 4 := by
      have h2 : (4 : ℝ) ≤ x ^ 2 := by nlinarith [sq_abs x]
      nlinarith
    calc |steinhausCosCF x - Real.exp (-(x ^ 2 / 4))|
        ≤ |steinhausCosCF x| + |Real.exp (-(x ^ 2 / 4))| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hcf_le hexp_le
      _ ≤ x ^ 4 := by linarith
  · push Not at hx
    have hcos_tay : ∀ u : ℝ, |Real.cos u - (1 - u ^ 2 / 2)| ≤ u ^ 4 / 24 := by
      intro u
      have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) ∧
          Real.cos t - (1 - t ^ 2 / 2) ≤ t ^ 4 / 24 := by
        intro t ht
        have hc1 : ∀ r : ℝ, 0 ≤ r → 1 - r ^ 2 / 2 ≤ Real.cos r := fun r hr => by
          have hderiv : ∀ v ∈ Set.Icc (0 : ℝ) r,
              HasDerivAt (fun w : ℝ => Real.cos w - (1 - w ^ 2 / 2)) (v - Real.sin v) v := fun v _ => by
            convert (Real.hasDerivAt_cos v).sub ((hasDerivAt_const v 1).sub
              ((hasDerivAt_pow 2 v).div_const 2)) using 1; ring
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
            (fun v hv => (hderiv v hv).continuousAt.continuousWithinAt)
            (fun v hv => (hderiv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
            (fun v hv => by rw [(hderiv v (interior_subset hv)).deriv]; linarith [Real.sin_le (interior_subset hv).1])
          have h0 := hmono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
          simp at h0; linarith
        have hsin1 : ∀ s : ℝ, 0 ≤ s → s - s ^ 3 / 6 ≤ Real.sin s := fun s hs => by
          have hderiv : ∀ v ∈ Set.Icc (0 : ℝ) s,
              HasDerivAt (fun w : ℝ => Real.sin w - (w - w ^ 3 / 6)) (Real.cos v - (1 - v ^ 2 / 2)) v := fun v _ => by
            have hp3 : HasDerivAt (fun w : ℝ => w ^ 3) (3 * v ^ 2) v := by
              simpa [Nat.cast_ofNat] using hasDerivAt_pow 3 v
            have hsub : HasDerivAt (fun w : ℝ => Real.sin w - (w - w ^ 3 / 6)) (Real.cos v - (1 - 3 * v ^ 2 / 6)) v :=
              (Real.hasDerivAt_sin v).sub ((hasDerivAt_id v).sub (hp3.div_const 6))
            exact hsub.congr_deriv (by ring)
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
            (fun v hv => (hderiv v hv).continuousAt.continuousWithinAt)
            (fun v hv => (hderiv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
            (fun v hv => by rw [(hderiv v (interior_subset hv)).deriv]; linarith [hc1 v (interior_subset hv).1])
          have h0 := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
          simp at h0; linarith
        refine ⟨by linarith [hc1 t ht], ?_⟩
        have hderiv : ∀ v ∈ Set.Icc (0 : ℝ) t,
            HasDerivAt (fun w : ℝ => w ^ 4 / 24 - (Real.cos w - (1 - w ^ 2 / 2)))
              (Real.sin v - (v - v ^ 3 / 6)) v := fun v _ => by
          convert ((hasDerivAt_pow 4 v).div_const 24).sub
            ((Real.hasDerivAt_cos v).sub ((hasDerivAt_const v 1).sub ((hasDerivAt_pow 2 v).div_const 2))) using 1
          ring
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun v hv => (hderiv v hv).continuousAt.continuousWithinAt)
          (fun v hv => (hderiv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
          (fun v hv => by rw [(hderiv v (interior_subset hv)).deriv]; linarith [hsin1 v (interior_subset hv).1])
        have h0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        simp at h0; linarith
      have habs := h1 |u| (abs_nonneg u)
      have hu4 : |u| ^ 4 = u ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [Real.cos_abs, sq_abs, hu4] at habs
      rw [abs_of_nonneg habs.1]; exact habs.2
    have hcos_sq_int : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 = 1 / 2 := by
      have h := steinhaus_cos_pow_integral 2
      rw [integral_steinhausPhase_eq_interval, smul_eq_mul] at h
      rw [h]; norm_num
    have hcf_lin : |steinhausCosCF x - (1 - x ^ 2 / 4)| ≤ x ^ 4 / 24 := by
      have h1 : 1 - x ^ 2 / 4 =
          (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - (x * Real.cos θ) ^ 2 / 2) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        have hrew : (fun θ : ℝ => (x * Real.cos θ) ^ 2 / 2) = fun θ : ℝ => (x ^ 2 / 2) * (Real.cos θ) ^ 2 := by
          ext θ; ring
        rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
          sub_zero, mul_one, mul_sub, one_div_mul_cancel (by positivity : 2 * Real.pi ≠ 0)]
        have hmul : (1 / (2 * Real.pi)) * ((x ^ 2 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2) =
            (x ^ 2 / 2) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2) := by ring
        rw [hmul, hcos_sq_int]; ring
      rw [h1]; unfold steinhausCosCF
      rw [← mul_sub, ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
      have hint_bd : |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (x * Real.cos θ) - (1 - (x * Real.cos θ) ^ 2 / 2))| ≤
          (2 * Real.pi) * (x ^ 4 / 24) := by
        calc |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (x * Real.cos θ) - (1 - (x * Real.cos θ) ^ 2 / 2))|
            ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (x * Real.cos θ) - (1 - (x * Real.cos θ) ^ 2 / 2)| :=
              intervalIntegral.abs_integral_le_integral_abs (by positivity)
          _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (x ^ 4 / 24) :=
              intervalIntegral.integral_mono_on (by positivity)
                ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const fun θ _ => by
                  refine (hcos_tay (x * Real.cos θ)).trans ?_
                  rw [mul_pow]
                  have hc4 : (Real.cos θ) ^ 4 ≤ 1 := by
                    have h := Real.cos_sq_le_one θ
                    nlinarith [sq_nonneg (Real.cos θ)]
                  have hx4_nn : 0 ≤ x ^ 4 := by positivity
                  nlinarith
          _ = (2 * Real.pi) * (x ^ 4 / 24) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have h2 := mul_le_mul_of_nonneg_left hint_bd (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
      have h3 : (1 / (2 * Real.pi)) * ((2 * Real.pi) * (x ^ 4 / 24)) = x ^ 4 / 24 := by
        field_simp [Real.pi_pos.ne']
      linarith
    have hexp_lin : |Real.exp (-(x ^ 2 / 4)) - (1 - x ^ 2 / 4)| ≤ x ^ 4 / 32 := by
      set y : ℝ := x ^ 2 / 4
      have hy_nn : 0 ≤ y := by positivity
      have hlo : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
      have hhi : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
        have hderiv : ∀ v ∈ Set.Icc (0 : ℝ) y,
            HasDerivAt (fun w : ℝ => (1 - w + w ^ 2 / 2) - Real.exp (-w))
              (Real.exp (-v) - (1 - v)) v := fun v _ => by
          have ha : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := by
            simpa [sub_eq_add_neg] using (hasDerivAt_id v).neg.const_add (1 : ℝ)
          have h1 : HasDerivAt (fun w : ℝ => 1 - w + w ^ 2 / 2) (-1 + v) v := by
            convert ha.add ((hasDerivAt_pow 2 v).div_const 2) using 1; ring
          have h2 : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-v)) v := by
            have he : HasDerivAt (fun w : ℝ => Real.exp (-w)) (Real.exp (-v) * (-1)) v :=
              (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)
            simpa [mul_neg_one] using he
          convert h1.sub h2 using 1; ring
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
          (fun v hv => (hderiv v hv).continuousAt.continuousWithinAt)
          (fun v hv => (hderiv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
          (fun v hv => by rw [(hderiv v (interior_subset hv)).deriv]; linarith [Real.add_one_le_exp (-v)])
        have h0 := hmono ⟨le_rfl, hy_nn⟩ ⟨hy_nn, le_rfl⟩ hy_nn
        simp at h0; linarith
      rw [abs_of_nonneg (by linarith)]
      have hy2 : y ^ 2 / 2 = x ^ 4 / 32 := by dsimp only [y]; ring
      linarith
    have htri : |steinhausCosCF x - Real.exp (-(x ^ 2 / 4))| ≤
        |steinhausCosCF x - (1 - x ^ 2 / 4)| + |Real.exp (-(x ^ 2 / 4)) - (1 - x ^ 2 / 4)| := by
      have hsub : steinhausCosCF x - Real.exp (-(x ^ 2 / 4)) =
          (steinhausCosCF x - (1 - x ^ 2 / 4)) - (Real.exp (-(x ^ 2 / 4)) - (1 - x ^ 2 / 4)) := by ring
      rw [hsub]; exact abs_sub _ _
    have hx4_nn : 0 ≤ x ^ 4 := by positivity
    linarith

/-- **Multivariate Steinhaus-to-Gaussian Characteristic Function Comparison (`steinhaus_cf_vs_gaussian`):**
For ANY finite prime set `P` and ANY real coefficients `c : ℕ → ℝ`:
`‖E_rand P (fun θ => exp(i ∑ c_p cos θ_p)) - exp(-(1/4) ∑ c_p²)‖ ≤ ∑_{p ∈ P} c_p⁴`. -/
theorem steinhaus_cf_vs_gaussian (P : Finset ℕ) (c : ℕ → ℝ) :
    ‖E_rand P (fun θ => Complex.exp (((∑ p : P, c p.1 * Real.cos (θ p) : ℝ) : ℂ) * Complex.I)) -
      ((Real.exp (-((1 / 4 : ℝ) * ∑ p ∈ P, (c p) ^ 2)) : ℝ) : ℂ)‖ ≤
      ∑ p ∈ P, (c p) ^ 4 := by
  have hstein_prod : E_rand P (fun θ => Complex.exp (((∑ p : P, c p.1 * Real.cos (θ p) : ℝ) : ℂ) * Complex.I)) =
      ∏ p : P, ((steinhausCosCF (c p.1) : ℝ) : ℂ) := by
    unfold E_rand steinhausMeasure
    have hsplit : ∀ θ : P → ℝ,
        Complex.exp (((∑ p : P, c p.1 * Real.cos (θ p) : ℝ) : ℂ) * Complex.I) =
          ∏ p : P, Complex.exp (((c p.1 * Real.cos (θ p) : ℝ) : ℂ) * Complex.I) := fun θ => by
      rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simp_rw [hsplit]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (p : P) (x : ℝ) => Complex.exp (((c p.1 * Real.cos x : ℝ) : ℂ) * Complex.I))]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [integral_steinhausPhase_eq_interval, Complex.real_smul]
    have hsin0 : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (c p.1 * Real.cos x) = 0 := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := Real.pi) (c := 2 * Real.pi)
        ((by fun_prop : Continuous fun x : ℝ => Real.sin (c p.1 * Real.cos x)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ => Real.sin (c p.1 * Real.cos x)).intervalIntegrable _ _)
      have hshift : ∫ x in Real.pi..(2 * Real.pi), Real.sin (c p.1 * Real.cos x) =
          -∫ x in (0 : ℝ)..Real.pi, Real.sin (c p.1 * Real.cos x) := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (f := fun x : ℝ => Real.sin (c p.1 * Real.cos x)) (a := (0 : ℝ)) (b := Real.pi) Real.pi
        rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
        rw [← hcomp, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [Real.cos_add_pi, mul_neg, Real.sin_neg]
      linarith
    have heuler : ∀ x : ℝ, Complex.exp (((c p.1 * Real.cos x : ℝ) : ℂ) * Complex.I) =
        ((Real.cos (c p.1 * Real.cos x) : ℝ) : ℂ) + ((Real.sin (c p.1 * Real.cos x) : ℝ) : ℂ) * Complex.I := by
      intro x; rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    simp_rw [heuler]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, hsin0, Complex.ofReal_zero, zero_mul, add_zero]
    unfold steinhausCosCF; push_cast; ring
  have hgauss_prod : ((Real.exp (-((1 / 4 : ℝ) * ∑ p ∈ P, (c p) ^ 2)) : ℝ) : ℂ) =
      ∏ p : P, ((Real.exp (-((c p.1) ^ 2 / 4)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.sum_attach P (fun p => (c p) ^ 2)]
    congr 2; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hstein_prod, hgauss_prod]
  refine (norm_prod_sub_prod_le Finset.univ _ _ (fun p _ => ?_) (fun p _ => ?_)).trans ?_
  · rw [Complex.norm_real, Real.norm_eq_abs]; unfold steinhausCosCF
    have h1 : |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (c p.1 * Real.cos θ)| ≤ 2 * Real.pi := by
      calc |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (c p.1 * Real.cos θ)|
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (c p.1 * Real.cos θ)| :=
            intervalIntegral.abs_integral_le_integral_abs (by positivity)
        _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by positivity)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
              fun θ _ => Real.abs_cos_le_one _
        _ = 2 * Real.pi := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    rwa [one_div_mul_cancel (by positivity : (2 * Real.pi) ≠ 0)] at h2
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (c p.1)])
  · rw [← Finset.sum_attach P (fun p => (c p) ^ 4)]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact steinhausCosCF_sub_exp_le (c p.1)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `SteinhausCFCompare`: exercises `steinhausCosCF_sub_exp_le`
at `x = 1/2` and `steinhaus_cf_vs_gaussian` on `P = {2, 3}`. -/
example :
    |steinhausCosCF (1 / 2) - Real.exp (-((1 / 2 : ℝ) ^ 2 / 4))| ≤ (1 / 2 : ℝ) ^ 4 ∧
    ‖E_rand ({2, 3} : Finset ℕ) (fun θ => Complex.exp (((∑ p : ({2, 3} : Finset ℕ), (1 / 2 : ℝ) * Real.cos (θ p) : ℝ) : ℂ) * Complex.I)) -
      ((Real.exp (-((1 / 4 : ℝ) * ∑ _p ∈ ({2, 3} : Finset ℕ), (1 / 2 : ℝ) ^ 2)) : ℝ) : ℂ)‖ ≤
      ∑ _p ∈ ({2, 3} : Finset ℕ), (1 / 2 : ℝ) ^ 4 :=
  ⟨steinhausCosCF_sub_exp_le (1 / 2), steinhaus_cf_vs_gaussian {2, 3} (fun _ => 1 / 2)⟩

end BallotBessel.OmniSqrt2
