/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.ShellLowerBound.T3D_HaarFactorizationPart1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Track 3D — `11C` Shell Definitions, Expansion & Haar Substitution (`T3D_HaarFactorizationPart2`)

Defines `shellPoly`, `shellEnergySmooth`, `shellEnergyUnweighted`, `haarAvgShellEnergy`,
`offDiagWeight`, `logChowlaSum`, and `pairKernel`, and proves:
1. `shellEnergySmooth_le_two_mul_unweighted`,
2. `norm_offDiagWeight_le`,
3. `shellEnergySmooth_expand` (exact diagonal + shifted off-diagonal expansion),
4. `haar_integral_subst` (`∫_{C/b}^C h(T₀) / T₀ dT₀ = ∫_1^b h(C / u) / u du`),
5. `log_one_add_bounds`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Finset

namespace HardGapBarrier1.ShellLowerBound

noncomputable section

/-- The `11C` dyadic shell Möbius Dirichlet polynomial
`Σ_shell(X₁, X₂, t) = ∑_{X₁ < n ≤ X₂} μ(n) n^{-1/2 - i t}`. -/
def shellPoly (X₁ X₂ t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊X₁⌋₊ ⌊X₂⌋₊,
    (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (n : ℂ) ^ (-(Complex.I * (t : ℂ)))

/-- Fejér-windowed `11C` shell energy at scale `T₀` with shell parameter `c₀`. -/
def shellEnergySmooth (c₀ T₀ : ℝ) : ℝ :=
  ∫ t in T₀..(2 * T₀),
    (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
      ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2

/-- Unweighted dyadic `11C` shell energy `(1 / T₀) ∫_{T₀}^{2 T₀} ‖Σ_shell‖² dt`. -/
def shellEnergyUnweighted (c₀ T₀ : ℝ) : ℝ :=
  (1 / T₀) * ∫ t in T₀..(2 * T₀),
    ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2

/-- Haar-averaged smooth `11C` shell energy over `T₀ ∈ [X / ω, X]`. -/
def haarAvgShellEnergy (c₀ X ω : ℝ) : ℝ :=
  (1 / Real.log ω) * ∫ T₀ in (X / ω)..X, shellEnergySmooth c₀ T₀ / T₀

/-- Off-diagonal Haar kernel weight `w_r(c₀) = ∫_1^2 e^{i 2π r / (c₀ u)} fejerHat(2π r / (c₀ u)) du / u`. -/
def offDiagWeight (c₀ : ℝ) (r : ℕ) : ℂ :=
  ∫ u in (1 : ℝ)..2,
    Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ)) *
      fejerHat (2 * Real.pi * (r : ℝ) / (c₀ * u)) / (u : ℂ)

/-- Logarithmic two-point Chowla sum `∑_{N₁ < n ≤ N₂} μ(n) μ(n + r) / n`. -/
def logChowlaSum (N₁ N₂ : ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊,
    ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)) / (n : ℝ)

/-- Pair Fourier kernel `e^{i T₀ log(m/n)} fejerHat(T₀ log(m/n))`. -/
def pairKernel (T₀ : ℝ) (n m : ℕ) : ℂ :=
  Complex.exp (Complex.I * (T₀ : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) *
    fejerHat (T₀ * Real.log ((m : ℝ) / (n : ℝ)))

lemma continuous_shellPoly (X₁ X₂ : ℝ) : Continuous (shellPoly X₁ X₂) := by
  unfold shellPoly
  have hgen : ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
      Continuous (fun t : ℝ => ∑ n ∈ s, (ArithmeticFunction.moebius n : ℂ) *
        (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simpa using continuous_const
    | insert n s hns ih =>
      intro hm
      have hfn : (fun t : ℝ => ∑ m ∈ insert n s, (ArithmeticFunction.moebius m : ℂ) *
          (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (m : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
          fun t : ℝ => (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (n : ℂ) ^ (-(Complex.I * (t : ℂ))) + ∑ m ∈ s, (ArithmeticFunction.moebius m : ℂ) *
              (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (m : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
        funext t; exact Finset.sum_insert hns
      rw [hfn]
      have hn1 : 1 ≤ n := hm n (Finset.mem_insert_self n s)
      have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hterm : Continuous (fun t : ℝ => (ArithmeticFunction.moebius n : ℂ) *
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
        have : (fun t : ℝ => (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
            fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * (-(Complex.I * (t : ℂ)))) := by
          funext t; exact Complex.cpow_def_of_ne_zero hne _
        exact continuous_const.mul (this ▸ by fun_prop)
      exact hterm.add (ih fun m hm' => hm m (Finset.mem_insert_of_mem hm'))
  exact hgen (Finset.Ioc ⌊X₁⌋₊ ⌊X₂⌋₊) fun n hn => by have := (Finset.mem_Ioc.mp hn).1; omega

lemma shellEnergySmooth_le_two_mul_unweighted {c₀ T₀ : ℝ} (hT : 0 < T₀) :
    shellEnergySmooth c₀ T₀ ≤ 2 * shellEnergyUnweighted c₀ T₀ := by
  unfold shellEnergySmooth shellEnergyUnweighted
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hc1 : Continuous (fun t : ℝ => (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
      ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2) :=
    (continuous_const.mul (continuous_fejerWindow.comp (by fun_prop))).mul
      ((continuous_shellPoly _ _).norm.pow 2)
  have hc2 : Continuous (fun t : ℝ => 2 * ((1 / T₀) *
      ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2)) :=
    continuous_const.mul (continuous_const.mul ((continuous_shellPoly _ _).norm.pow 2))
  refine intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _) fun t _ => ?_
  have hw := fejerWindow_le_two ((t - T₀) / T₀)
  have hsq : 0 ≤ ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2 :=
    sq_nonneg _
  have hinv : 0 ≤ 1 / T₀ := by positivity
  nlinarith [mul_nonneg hinv hsq]

lemma norm_offDiagWeight_le {c₀ : ℝ} (hc₀ : 0 < c₀) (r : ℕ) :
    ‖offDiagWeight c₀ r‖ ≤ Real.log 2 := by
  unfold offDiagWeight
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  have hcont : ContinuousOn (fun u : ℝ => ‖Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ)) *
      fejerHat (2 * Real.pi * (r : ℝ) / (c₀ * u)) / (u : ℂ)‖) (Set.Icc 1 2) := by
    have hdiv : ContinuousOn (fun u : ℝ => 2 * Real.pi * (r : ℝ) / (c₀ * u)) (Set.Icc 1 2) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun u hu => ne_of_gt (mul_pos hc₀ (lt_of_lt_of_le zero_lt_one hu.1)))
    have h1 : ContinuousOn (fun u : ℝ => Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ)))
        (Set.Icc 1 2) :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hdiv))
    have h2 : ContinuousOn (fun u : ℝ => fejerHat (2 * Real.pi * (r : ℝ) / (c₀ * u))) (Set.Icc 1 2) :=
      continuous_fejerHat.comp_continuousOn hdiv
    exact ((h1.mul h2).div Complex.continuous_ofReal.continuousOn
      (fun u hu => Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)))).norm
  have hinv_int : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u) volume 1 2 :=
    (continuousOn_const.div continuousOn_id (fun u (hu : u ∈ Set.Icc (1 : ℝ) 2) =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1))).intervalIntegrable_of_Icc (by norm_num)
  have hmono : ∫ u in (1 : ℝ)..2, ‖Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ)) *
      fejerHat (2 * Real.pi * (r : ℝ) / (c₀ * u)) / (u : ℂ)‖ ≤ ∫ u in (1 : ℝ)..2, (1 : ℝ) / u := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hcont.intervalIntegrable_of_Icc (by norm_num)) hinv_int fun u hu => ?_
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.1])]
    have hexp : ‖Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ) =
        ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
    exact div_le_div_of_nonneg_right (norm_fejerHat_le_one _) (by linarith [hu.1])
  refine hmono.trans ?_
  have hint : ∫ u in (1 : ℝ)..2, (1 : ℝ) / u = Real.log 2 := by simp [one_div]
  exact hint.le

private lemma cpow_pair_eq_exp {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (t : ℝ) :
    (n : ℂ) ^ (-(Complex.I * (t : ℂ))) * starRingEnd ℂ ((m : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
      Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hnc, Complex.cpow_def_of_ne_zero hmc, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn0.le, ← Complex.ofReal_log hm0.le, Real.log_div hm0.ne' hn0.ne']
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

private lemma fejer_osc_integral {T₀ : ℝ} (hT : 0 < T₀) (ξ : ℝ) :
    ∫ t in T₀..(2 * T₀), (1 / T₀ : ℂ) * (fejerWindow ((t - T₀) / T₀) : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) =
      Complex.exp (Complex.I * (T₀ : ℂ) * (ξ : ℂ)) * fejerHat (T₀ * ξ) := by
  have hcomp := intervalIntegral.integral_comp_mul_add (f := fun t : ℝ =>
    (fejerWindow ((t - T₀) / T₀) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)))
    (a := (0 : ℝ)) (b := 1) hT.ne' T₀
  have h1 : T₀ * 0 + T₀ = T₀ := by ring
  have h2 : T₀ * 1 + T₀ = 2 * T₀ := by ring
  rw [h1, h2] at hcomp
  have hrew : ∫ t in T₀..(2 * T₀), (1 / T₀ : ℂ) * (fejerWindow ((t - T₀) / T₀) : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) =
      (T₀ : ℂ)⁻¹ * ∫ t in T₀..(2 * T₀),
        (fejerWindow ((t - T₀) / T₀) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by simp [one_div, mul_assoc]
  rw [hrew]
  have hsmul : ((T₀ : ℂ)⁻¹) * (∫ t in T₀..(2 * T₀),
      (fejerWindow ((t - T₀) / T₀) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ))) =
      ∫ x in (0 : ℝ)..1, (fejerWindow ((T₀ * x + T₀ - T₀) / T₀) : ℂ) *
        Complex.exp (Complex.I * ((T₀ * x + T₀ : ℝ) : ℂ) * (ξ : ℂ)) := by
    simpa [Complex.real_smul] using hcomp.symm
  rw [hsmul]
  unfold fejerHat
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hy : (T₀ * y + T₀ - T₀) / T₀ = y := by field_simp [hT.ne']; ring
  rw [hy]
  have hexp : Complex.exp (Complex.I * ((T₀ * y + T₀ : ℝ) : ℂ) * (ξ : ℂ)) =
      Complex.exp (Complex.I * (T₀ : ℂ) * (ξ : ℂ)) *
        Complex.exp (Complex.I * ((T₀ * ξ : ℝ) : ℂ) * (y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

lemma pairKernel_symm_re {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (T₀ : ℝ) :
    (pairKernel T₀ m n).re = (pairKernel T₀ n m).re := by
  unfold pairKernel
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog : Real.log ((n : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / (n : ℝ)) := by
    rw [Real.log_div hn0.ne' hm0.ne', Real.log_div hm0.ne' hn0.ne']; ring
  rw [hlog, mul_neg, fejerHat_neg]
  have hconj : Complex.exp (Complex.I * (T₀ : ℂ) * ((-Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
      starRingEnd ℂ (Complex.exp (Complex.I * (T₀ : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]; ring
  rw [hconj, ← map_mul, Complex.conj_re]

lemma pairKernel_diag {n : ℕ} (hn : 1 ≤ n) (T₀ : ℝ) : pairKernel T₀ n n = 1 := by
  unfold pairKernel
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [div_self hn0, fejerHat_zero]

/-- Finite-sum integrability for `IntervalIntegrable`. -/
lemma intervalIntegrable_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have heq : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      funext t; exact Finset.sum_insert his
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Finite-sum linearity of `intervalIntegral` for any `Finset`. -/
lemma intervalIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    have hi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b :=
      intervalIntegrable_finset_sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add hi hs, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Exact diagonal + shift expansion of `shellEnergySmooth c₀ T₀`. -/
theorem shellEnergySmooth_expand {c₀ T₀ : ℝ} (hT : 0 < T₀) {M : ℕ}
    (hM : ⌊2 * (c₀ * T₀ / (2 * Real.pi))⌋₊ ≤ M) :
    let I := Finset.Ioc ⌊c₀ * T₀ / (2 * Real.pi)⌋₊ ⌊2 * (c₀ * T₀ / (2 * Real.pi))⌋₊
    shellEnergySmooth c₀ T₀ =
      (∑ n ∈ I, ((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) +
      2 * ∑ r ∈ Finset.Icc 1 M, ∑ n ∈ I,
        if n + r ∈ I then
          ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
            Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T₀ n (n + r)).re
        else 0 := by
  intro I
  unfold shellEnergySmooth
  have hsq : ∀ t : ℝ, (‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2 : ℝ) =
      (∑ n ∈ I, ∑ m ∈ I,
        (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ))).re := by
    intro t
    have hns : (‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2 : ℝ) =
        (shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t *
          starRingEnd ℂ (shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t)).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hns]; congr 1; unfold shellPoly; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    rw [map_mul, map_mul, Complex.conj_ofReal, map_intCast]
    calc (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) *
          ((ArithmeticFunction.moebius m : ℂ) * (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            starRingEnd ℂ ((m : ℂ) ^ (-(Complex.I * (t : ℂ)))))
        = ((ArithmeticFunction.moebius n : ℂ) * (ArithmeticFunction.moebius m : ℂ) *
            ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
            ((n : ℂ) ^ (-(Complex.I * (t : ℂ))) * starRingEnd ℂ ((m : ℂ) ^ (-(Complex.I * (t : ℂ))))) := by ring
      _ = _ := by rw [cpow_pair_eq_exp hn1 hm1 t]; push_cast; ring
  have hre_int : ∫ t in T₀..(2 * T₀), (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
      ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2 =
      (∑ n ∈ I, ∑ m ∈ I,
        ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) *
          (pairKernel T₀ n m).re) := by
    have hcongr : ∀ t : ℝ, (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
        ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2 =
        ∑ n ∈ I, ∑ m ∈ I,
          ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
            ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) *
            ((1 / T₀ : ℂ) * (fejerWindow ((t - T₀) / T₀) : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ))).re := by
      intro t; rw [hsq t, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show ((1 / T₀ : ℂ) * (fejerWindow ((t - T₀) / T₀) : ℂ)) =
          (((1 / T₀) * fejerWindow ((t - T₀) / T₀) : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring
    simp_rw [hcongr]
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_const_mul]; congr 1
        have hc : IntervalIntegrable (fun t : ℝ => (1 / T₀ : ℂ) * (fejerWindow ((t - T₀) / T₀) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ))) volume T₀ (2 * T₀) :=
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fejerWindow.comp (by fun_prop)))).mul
            (by fun_prop)).intervalIntegrable _ _
        have hre := Complex.reCLM.intervalIntegral_comp_comm hc
        simp only [Complex.reCLM_apply] at hre
        rw [hre]
        exact congrArg Complex.re (fejer_osc_integral hT (Real.log ((m : ℝ) / (n : ℝ))))
      · intro m _
        exact (continuous_const.mul (Complex.continuous_re.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fejerWindow.comp (by fun_prop)))).mul
            (by fun_prop)))).intervalIntegrable _ _
    · intro n _
      exact intervalIntegrable_finset_sum fun m _ =>
        (continuous_const.mul (Complex.continuous_re.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fejerWindow.comp (by fun_prop)))).mul
            (by fun_prop)))).intervalIntegrable _ _
  rw [hre_int]
  have hprod : ∀ n ∈ I, ∀ m ∈ I,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((n : ℝ) * (m : ℝ)) := by
    intro n hn m hm
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by have := (Finset.mem_Ioc.mp hm).1; omega)
    rw [Real.rpow_neg hn0.le, Real.rpow_neg hm0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hn0.le]; field_simp
  let term : ℕ → ℕ → ℝ := fun n m =>
    ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius m : ℝ) /
      Real.sqrt ((n : ℝ) * (m : ℝ))) * (pairKernel T₀ n m).re
  have hterm_eq : ∑ n ∈ I, ∑ m ∈ I,
      ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) * (pairKernel T₀ n m).re =
      ∑ n ∈ I, ∑ m ∈ I, term n m :=
    Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => by
      dsimp only [term]; rw [hprod n hn m hm]; ring
  rw [hterm_eq]
  have hsplit_inner : ∀ n ∈ I, ∑ m ∈ I, term n m =
      term n n + (∑ m ∈ I.filter (fun m => n < m), term n m) +
        (∑ m ∈ I.filter (fun m => m < n), term n m) := by
    intro n hn
    have hpart : I = ({n} ∪ I.filter (fun m => n < m)) ∪ I.filter (fun m => m < n) := by
      ext m; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · intro hm; rcases lt_trichotomy m n with h | rfl | h
        · exact Or.inr ⟨hm, h⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨hm, h⟩)
      · rintro ((rfl | ⟨hm, _⟩) | ⟨hm, _⟩) <;> assumption
    have hd1 : Disjoint ({n} : Finset ℕ) (I.filter (fun m => n < m)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_filter]; omega
    have hd2 : Disjoint ({n} ∪ I.filter (fun m => n < m)) (I.filter (fun m => m < n)) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 => by
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hm1 hm2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdiag : ∑ n ∈ I, term n n = ∑ n ∈ I, ((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ) :=
    Finset.sum_congr rfl fun n hn => by
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      dsimp only [term]
      rw [pairKernel_diag hn1 T₀, Complex.one_re, mul_one,
        Real.sqrt_mul_self (by exact_mod_cast (show 0 ≤ n by omega)), sq]
  have hsymm : ∑ n ∈ I, ∑ m ∈ I.filter (fun m => m < n), term n m =
      ∑ n ∈ I, ∑ m ∈ I.filter (fun m => n < m), term n m := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    split_ifs
    · dsimp only [term]; rw [pairKernel_symm_re hn1 hm1 T₀]; ring_nf
    · rfl
  have hshift : ∑ n ∈ I, ∑ m ∈ I.filter (fun m => n < m), term n m =
      ∑ r ∈ Finset.Icc 1 M, ∑ n ∈ I, if n + r ∈ I then term n (n + r) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ => m - n) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hlt⟩
      have hm_le : m ≤ M := le_trans (Finset.mem_Ioc.mp hmI).2 hM
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rwa [Nat.add_sub_cancel' hlt.le]
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (Finset.mem_filter.mp hm₁).2; have h2 := (Finset.mem_filter.mp hm₂).2; omega
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrM, hnrI⟩
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrM).1
      exact ⟨n + r, Finset.mem_filter.mpr ⟨hnrI, by omega⟩, by omega⟩
    · intro m hm; rw [Nat.add_sub_cancel' (Finset.mem_filter.mp hm).2.le]
  rw [hdiag, hsymm, hshift]; ring

/-- Exact real Haar substitution `∫_{C/b}^C h(T₀) / T₀ dT₀ = ∫_1^b h(C / u) / u du`. -/
lemma haar_integral_subst_real {C b : ℝ} (hC : 0 < C) (hb : 1 ≤ b) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (C / b) C)) :
    ∫ T₀ in (C / b)..C, h T₀ / T₀ = ∫ u in (1 : ℝ)..b, h (C / u) / u := by
  have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) b, HasDerivAt (fun x : ℝ => C / x) (-(C / u ^ 2)) u := by
    intro u hu; rw [Set.uIcc_of_le hb] at hu
    have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)
    have h2 := (hasDerivAt_inv hu0).const_mul C
    convert h2 using 1 <;> [funext x; skip] <;> field_simp [hu0]
  have hcont_f' : ContinuousOn (fun x : ℝ => -(C / x ^ 2)) (Set.uIcc (1 : ℝ) b) := by
    rw [Set.uIcc_of_le hb]
    exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun x (hx : x ∈ Set.Icc (1 : ℝ) b) => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)))).neg
  have hcont_g : ContinuousOn (fun T₀ : ℝ => h T₀ / T₀) ((fun x : ℝ => C / x) '' Set.uIcc (1 : ℝ) b) := by
    refine ContinuousOn.mono (hh.div continuousOn_id (fun T₀ (hT₀ : T₀ ∈ Set.Icc (C / b) C) =>
        ne_of_gt (lt_of_lt_of_le (div_pos hC (by linarith)) hT₀.1))) ?_
    rintro _ ⟨u, hu, rfl⟩; rw [Set.uIcc_of_le hb] at hu
    exact ⟨div_le_div_of_nonneg_left hC.le (by linarith [hu.1]) hu.2, div_le_self hC.le hu.1⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' (f := fun x : ℝ => C / x)
    (f' := fun x : ℝ => -(C / x ^ 2)) (g := fun T₀ : ℝ => h T₀ / T₀)
    (a := (1 : ℝ)) (b := b) hderiv hcont_f' hcont_g
  rw [div_one, intervalIntegral.integral_symm (C / b) C] at hsub
  have hneg : ∫ u in (1 : ℝ)..b, ((fun T₀ => h T₀ / T₀) ∘ fun x => C / x) u * (-(C / u ^ 2)) =
      -(∫ u in (1 : ℝ)..b, h (C / u) / u) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hb] at hu
    have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)
    simp only [Function.comp_apply]
    field_simp [hu0, hC.ne']
  rw [hneg] at hsub
  exact neg_inj.mp hsub.symm

/-- Exact complex Haar substitution `∫_{C/b}^C h(T₀) / T₀ dT₀ = ∫_1^b h(C / u) / u du`. -/
lemma haar_integral_subst {C b : ℝ} (hC : 0 < C) (hb : 1 ≤ b) {h : ℝ → ℂ}
    (hh : ContinuousOn h (Set.Icc (C / b) C)) :
    ∫ T₀ in (C / b)..C, h T₀ / (T₀ : ℂ) = ∫ u in (1 : ℝ)..b, h (C / u) / (u : ℂ) := by
  have hci1 : IntervalIntegrable (fun T₀ : ℝ => h T₀ / (T₀ : ℂ)) volume (C / b) C :=
    (hh.div Complex.continuous_ofReal.continuousOn (fun T₀ (hT₀ : T₀ ∈ Set.Icc (C / b) C) =>
      Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (div_pos hC (by linarith)) hT₀.1)))).intervalIntegrable_of_Icc
      (div_le_self hC.le hb)
  have hci2 : IntervalIntegrable (fun u : ℝ => h (C / u) / (u : ℂ)) volume 1 b := by
    have hcu : ContinuousOn (fun u : ℝ => C / u) (Set.Icc 1 b) :=
      continuousOn_const.div continuousOn_id (fun u (hu : u ∈ Set.Icc (1 : ℝ) b) =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1))
    have hmaps : Set.MapsTo (fun u : ℝ => C / u) (Set.Icc 1 b) (Set.Icc (C / b) C) := fun u hu =>
      ⟨div_le_div_of_nonneg_left hC.le (by linarith [hu.1]) hu.2, div_le_self hC.le hu.1⟩
    exact ((hh.comp hcu hmaps).div Complex.continuous_ofReal.continuousOn
      (fun u (hu : u ∈ Set.Icc (1 : ℝ) b) =>
        Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)))).intervalIntegrable_of_Icc hb
  apply Complex.ext
  · have h1 := Complex.reCLM.intervalIntegral_comp_comm hci1
    have h2 := Complex.reCLM.intervalIntegral_comp_comm hci2
    simp only [Complex.reCLM_apply] at h1 h2
    rw [← h1, ← h2]
    simpa [Complex.div_ofReal_re] using
      haar_integral_subst_real hC hb (Complex.continuous_re.comp_continuousOn hh)
  · have h1 := Complex.imCLM.intervalIntegral_comp_comm hci1
    have h2 := Complex.imCLM.intervalIntegral_comp_comm hci2
    simp only [Complex.imCLM_apply] at h1 h2
    rw [← h1, ← h2]
    simpa [Complex.div_ofReal_im] using
      haar_integral_subst_real hC hb (Complex.continuous_im.comp_continuousOn hh)

/-- Elementary log inequalities: `x / 2 ≤ log(1 + x)` and `|x - log(1 + x)| ≤ x²` on `[0, 1]`. -/
lemma log_one_add_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) ∧ |x - Real.log (1 + x)| ≤ x ^ 2 := by
  have h1x : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1x]
  have hlo : x / (1 + x) ≤ Real.log (1 + x) := by
    have hexp : 1 / (1 + x) ≤ Real.exp (-(x / (1 + x))) := by
      rw [show (1 : ℝ) / (1 + x) = 1 - x / (1 + x) by field_simp [h1x.ne']; ring]
      linarith [Real.add_one_le_exp (-(x / (1 + x)))]
    have hlog := Real.log_le_log (one_div_pos.mpr h1x) hexp
    rw [one_div, Real.log_inv, Real.log_exp] at hlog; linarith
  refine ⟨le_trans (div_le_div_of_nonneg_left hx0 h1x (by linarith)) hlo, ?_⟩
  rw [abs_of_nonneg (by linarith)]
  have hdiff : x - x / (1 + x) = x ^ 2 / (1 + x) := by field_simp [h1x.ne']; ring
  linarith [div_le_self (sq_nonneg x) (by linarith : (1 : ℝ) ≤ 1 + x)]

end

/-- Concrete witness: `shellEnergySmooth_le_two_mul_unweighted` and `norm_offDiagWeight_le`. -/
example : shellEnergySmooth 4 100 ≤ 2 * shellEnergyUnweighted 4 100 ∧ ‖offDiagWeight 4 1‖ ≤ Real.log 2 :=
  ⟨shellEnergySmooth_le_two_mul_unweighted (by norm_num), norm_offDiagWeight_le (by norm_num) 1⟩

end HardGapBarrier1.ShellLowerBound
