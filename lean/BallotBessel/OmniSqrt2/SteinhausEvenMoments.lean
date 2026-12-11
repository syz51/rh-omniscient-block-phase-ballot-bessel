/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import MicroWindow.SeamC.BFHVarianceAndMoments
import BallotBessel.ProbEngine.GaussianWalkCore
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Steinhaus-to-Gaussian Even Moment Domination

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
formalization of exact term-by-term Steinhaus-to-Gaussian even moment domination:
1. **`steinhaus_cos_pow_integral`:** Exact Steinhaus phase moment `E[cos(θ)^m]`.
2. **`steinhaus_even_moment_le_gaussian`:** For ANY finite set `P : Finset ℕ`, ANY real
   coefficients `c : ℕ → ℝ`, and ANY `q : ℕ`:
   `E_rand P (fun θ => (∑ p : P, c p.1 * cos (θ p)) ^ (2 * q)) ≤ ((2q)! / (2^q q!)) * ((1/2) ∑ c_p²)^q`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal
open Complex Real Finset MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine (halfGauss)
open MicroWindow.SeamC
  (steinhausPhaseMeasure steinhausMeasure E_rand integral_steinhausPhase_exp_int)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Private Steinhaus & Gaussian Moment Helpers -/

private lemma integral_finset_sum_meas {ι X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hsum_int : Integrable (fun x => ∑ j ∈ s, f j x) μ :=
      MeasureTheory.integrable_finsetSum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert his]
    rw [MeasureTheory.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Exact Steinhaus phase moment `E[cos(θ)^m] = C(m, m/2) / 2^m` (even `m`) or `0` (odd `m`). -/
theorem steinhaus_cos_pow_integral (m : ℕ) :
    ∫ θ : ℝ, (Real.cos θ) ^ m ∂steinhausPhaseMeasure =
      if Even m then ((Nat.choose m (m / 2) : ℕ) : ℝ) / (2 : ℝ) ^ m else 0 := by
  have hcos : ∀ θ : ℝ, ((Real.cos θ : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I)) := by
    intro θ
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    push_cast; ring
  have hpow : ∀ θ : ℝ, (((Real.cos θ) ^ m : ℝ) : ℂ) =
      ((1 / (2 : ℝ) ^ m : ℝ) : ℂ) * ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose m k : ℕ) : ℂ) *
          Complex.exp (((((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    intro θ
    rw [Complex.ofReal_pow, hcos θ, mul_pow, add_pow]
    have h2 : (1 / 2 : ℂ) ^ m = ((1 / (2 : ℝ) ^ m : ℝ) : ℂ) := by
      rw [one_div, inv_pow, one_div]; push_cast; rfl
    rw [h2]; congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have harg : (k : ℂ) * ((θ : ℂ) * Complex.I) + ((m - k : ℕ) : ℂ) * ((-(θ : ℝ) : ℂ) * Complex.I) =
        ((((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      rw [Nat.cast_sub hkm]; push_cast; ring
    rw [harg]; ring
  have hint_term : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun θ : ℝ => ((Nat.choose m k : ℕ) : ℂ) *
        Complex.exp (((((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I))
        steinhausPhaseMeasure := fun k _ => by
    have hcont : Continuous (fun θ : ℝ => ((Nat.choose m k : ℕ) : ℂ) *
        Complex.exp (((((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by fun_prop
    refine (integrable_const (Nat.choose m k : ℝ)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => ?_)
    rw [norm_mul, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hC_int : ∫ θ : ℝ, (((Real.cos θ) ^ m : ℝ) : ℂ) ∂steinhausPhaseMeasure =
      ((1 / (2 : ℝ) ^ m : ℝ) : ℂ) * ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose m k : ℕ) : ℂ) * (if (2 * (k : ℤ) - (m : ℤ) : ℤ) = 0 then (1 : ℂ) else 0) := by
    simp_rw [hpow]
    rw [MeasureTheory.integral_const_mul, integral_finset_sum_meas _ _ hint_term]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_const_mul, integral_steinhausPhase_exp_int]
  have hint_cos : Integrable (fun θ : ℝ => (Real.cos θ) ^ m) steinhausPhaseMeasure :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
  have hre := congrArg Complex.re hC_int
  have hcomm : Complex.re (∫ θ : ℝ, (((Real.cos θ) ^ m : ℝ) : ℂ) ∂steinhausPhaseMeasure) =
      ∫ θ : ℝ, (Real.cos θ) ^ m ∂steinhausPhaseMeasure := by
    have h := Complex.ofRealCLM.integral_comp_comm hint_cos
    simp only [Complex.ofRealCLM_apply] at h; rw [h, Complex.ofReal_re]
  rw [hcomm] at hre; rw [hre]
  by_cases hev : Even m
  · simp only [hev, ↓reduceIte]
    obtain ⟨r, rfl⟩ := hev
    have hr_mem : r ∈ Finset.range (r + r + 1) := Finset.mem_range.mpr (by omega)
    have hsum_eq : ∑ k ∈ Finset.range (r + r + 1),
        ((Nat.choose (r + r) k : ℕ) : ℂ) *
          (if (2 * (k : ℤ) - ((r + r : ℕ) : ℤ) : ℤ) = 0 then (1 : ℂ) else 0) =
        ((Nat.choose (r + r) r : ℕ) : ℂ) := by
      rw [Finset.sum_eq_single r]
      · have h0 : (2 * (r : ℤ) - ((r + r : ℕ) : ℤ) : ℤ) = 0 := by omega
        simp only [h0, ↓reduceIte, mul_one]
      · intro k _ hkr
        have hne : (2 * (k : ℤ) - ((r + r : ℕ) : ℤ) : ℤ) ≠ 0 := by omega
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hr; exact absurd hr_mem hr
    rw [hsum_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re,
      show (r + r) / 2 = r by omega]
    ring
  · simp only [hev, ↓reduceIte]
    have hsum0 : ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose m k : ℕ) : ℂ) * (if (2 * (k : ℤ) - (m : ℤ) : ℤ) = 0 then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : (2 * (k : ℤ) - (m : ℤ) : ℤ) ≠ 0 := by
        intro h0; apply hev; refine ⟨k, by omega⟩
      simp only [hne, ↓reduceIte, mul_zero]
    rw [hsum0, mul_zero, Complex.zero_re]

private lemma choose_two_mul_div_le (r : ℕ) :
    ((Nat.choose (2 * r) r : ℕ) : ℝ) / (2 : ℝ) ^ (2 * r) ≤
      (Nat.factorial (2 * r) : ℝ) / ((2 : ℝ) ^ r * (Nat.factorial r : ℝ)) * (1 / 2 : ℝ) ^ r := by
  have hch : (Nat.choose (2 * r) r : ℝ) * (Nat.factorial r : ℝ) * (Nat.factorial r : ℝ) =
      (Nat.factorial (2 * r) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
    rw [show 2 * r - r = r by omega] at hnat
    exact_mod_cast hnat
  have hfr_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hfr_ge1 : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have h1 : ((Nat.choose (2 * r) r : ℕ) : ℝ) =
      (Nat.factorial (2 * r) : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial r : ℝ)) := by
    field_simp [hfr_pos.ne']; linarith
  rw [h1]
  have hpow : (2 : ℝ) ^ (2 * r) = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by rw [two_mul, pow_add]
  rw [hpow, one_div, inv_pow]
  have hrew : (Nat.factorial (2 * r) : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial r : ℝ)) /
      ((2 : ℝ) ^ r * (2 : ℝ) ^ r) =
      ((Nat.factorial (2 * r) : ℝ) / ((2 : ℝ) ^ r * (Nat.factorial r : ℝ)) * ((2 : ℝ) ^ r)⁻¹) /
        (Nat.factorial r : ℝ) := by
    field_simp [hfr_pos.ne', (pow_pos (show (0 : ℝ) < 2 by norm_num) r).ne']
  rw [hrew]
  exact div_le_self (by positivity) hfr_ge1

private lemma integrable_pow_mul_exp_neg_sq (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-x ^ 2)) volume := by
  have hdom : Integrable (fun x : ℝ => ((Nat.factorial n : ℝ) * (2 : ℝ) ^ n) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hdom.mono' (by fun_prop : Continuous (fun x : ℝ => x ^ n * Real.exp (-x ^ 2))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-x ^ 2) = Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow_le : |x| ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ (Nat.factorial n : ℝ) * (2 : ℝ) ^ n := by
    by_cases hx1 : |x| ≤ 1
    · have h1 : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) hx1
      have h2 : Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h3 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) * (2 : ℝ) ^ n :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ (by norm_num))
      nlinarith [pow_nonneg (abs_nonneg x) n, Real.exp_pos (-(1 / 2 : ℝ) * x ^ 2)]
    · push Not at hx1
      have hsq : |x| ^ n ≤ (x ^ 2) ^ n := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by nlinarith) n
      have hsum := Real.pow_div_factorial_le_exp ((1 / 2 : ℝ) * x ^ 2) (by positivity) n
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have h1 : ((1 / 2 : ℝ) * x ^ 2) ^ n ≤ Real.exp ((1 / 2 : ℝ) * x ^ 2) * (Nat.factorial n : ℝ) :=
        (div_le_iff₀ hfac_pos).mp hsum
      rw [mul_pow, one_div, inv_pow] at h1
      have h2 : (x ^ 2) ^ n ≤ (Nat.factorial n : ℝ) * (2 : ℝ) ^ n * Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
        have hlhs : (2 : ℝ) ^ n * (((2 : ℝ) ^ n)⁻¹ * (x ^ 2) ^ n) = (x ^ 2) ^ n := by
          field_simp [(pow_pos (show (0 : ℝ) < 2 by norm_num) n).ne']
        linarith
      have h3 := mul_le_mul_of_nonneg_right (hsq.trans h2) (Real.exp_pos (-(1 / 2 : ℝ) * x ^ 2)).le
      have hcancel : Real.exp ((1 / 2 : ℝ) * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h4 : (Nat.factorial n : ℝ) * (2 : ℝ) ^ n * Real.exp ((1 / 2 : ℝ) * x ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * x ^ 2) = (Nat.factorial n : ℝ) * (2 : ℝ) ^ n := by
        rw [mul_assoc, hcancel, mul_one]
      linarith
  rw [hexp_split, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le

private lemma halfGauss_pdf_eq (x : ℝ) :
    gaussianPDFReal 0 (1 / 2 : ℝ≥0) x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
  unfold gaussianPDFReal
  have hv : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hv]; congr 1
  · congr 1; congr 1; ring
  · congr 1; ring

private lemma halfGauss_moment_eq (m : ℕ) :
    ∫ x : ℝ, x ^ m ∂halfGauss =
      if Even m then (Nat.factorial m : ℝ) / ((2 : ℝ) ^ (m / 2) * (Nat.factorial (m / 2) : ℝ)) * (1 / 2 : ℝ) ^ (m / 2)
      else 0 := by
  have hint_eq : ∫ x : ℝ, x ^ m ∂halfGauss =
      (Real.sqrt Real.pi)⁻¹ * ∫ x : ℝ, x ^ m * Real.exp (-x ^ 2) := by
    unfold halfGauss
    rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
    simp_rw [smul_eq_mul, halfGauss_pdf_eq]
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [hint_eq]
  by_cases hev : Even m
  · simp only [hev, ↓reduceIte]
    obtain ⟨r, rfl⟩ := hev
    rw [show r + r = 2 * r by omega, show 2 * r / 2 = r by omega]
    have hbase : ∀ k : ℕ, ∫ x : ℝ, x ^ (2 * k) * Real.exp (-x ^ 2) =
        (Nat.factorial (2 * k) : ℝ) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ)) * Real.sqrt Real.pi := by
      intro k
      induction k with
      | zero => simpa using integral_gaussian (1 : ℝ)
      | succ k ih =>
        have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -((1 / 2 : ℝ) * t ^ (2 * k + 1) * Real.exp (-t ^ 2)))
            (x ^ (2 * (k + 1)) * Real.exp (-x ^ 2) - ((2 * k + 1 : ℝ) / 2) * (x ^ (2 * k) * Real.exp (-x ^ 2))) x := by
          intro x
          have h1 : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
            simpa using hasDerivAt_pow (2 * k + 1) x
          have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) ((-2 * x) * Real.exp (-x ^ 2)) x := by
            have hp : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * x) x := by
              convert (hasDerivAt_pow 2 x).neg using 1; ring
            simpa [mul_comm] using hp.exp
          have h3 := (h1.const_mul (1 / 2 : ℝ)).mul h2
          convert h3.neg using 1
          push_cast; rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_succ, pow_succ]; ring
        have htend_top : Tendsto (fun t : ℝ => -((1 / 2 : ℝ) * t ^ (2 * k + 1) * Real.exp (-t ^ 2))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => t ^ (2 * k + 1) * Real.exp (-t)) atTop (𝓝 0) :=
            Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k + 1)
          have hsq : Tendsto (fun t : ℝ => t ^ (2 * k + 1) * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
            refine squeeze_zero' ?_ ?_ h1
            · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht; positivity
            · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
          simpa using (hsq.const_mul (-(1 / 2 : ℝ))).congr fun t => by ring
        have htend_bot : Tendsto (fun t : ℝ => -((1 / 2 : ℝ) * t ^ (2 * k + 1) * Real.exp (-t ^ 2))) atBot (𝓝 0) := by
          have hcomp := htend_top.comp tendsto_neg_atBot_atTop
          have hneg : Tendsto (fun t : ℝ => -(-((1 / 2 : ℝ) * (-t) ^ (2 * k + 1) * Real.exp (-(-t) ^ 2))))
              atBot (𝓝 (-0)) := hcomp.neg
          rw [neg_zero] at hneg
          refine hneg.congr fun t => ?_
          rw [Odd.neg_pow ⟨k, rfl⟩, neg_sq]; ring
        have hint_diff : Integrable (fun x : ℝ =>
            x ^ (2 * (k + 1)) * Real.exp (-x ^ 2) - ((2 * k + 1 : ℝ) / 2) * (x ^ (2 * k) * Real.exp (-x ^ 2))) volume :=
          (integrable_pow_mul_exp_neg_sq (2 * (k + 1))).sub ((integrable_pow_mul_exp_neg_sq (2 * k)).const_mul _)
        have hzero := integral_of_hasDerivAt_of_tendsto hderiv hint_diff htend_bot htend_top
        rw [sub_self, integral_sub (integrable_pow_mul_exp_neg_sq _) ((integrable_pow_mul_exp_neg_sq _).const_mul _),
          integral_const_mul] at hzero
        have hrec : ∫ x : ℝ, x ^ (2 * (k + 1)) * Real.exp (-x ^ 2) =
            ((2 * k + 1 : ℝ) / 2) * ∫ x : ℝ, x ^ (2 * k) * Real.exp (-x ^ 2) := by linarith
        rw [hrec, ih]
        have hfac2 : (Nat.factorial (2 * (k + 1)) : ℝ) =
            (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hfack : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfac2, hfack, pow_succ]
        have hp1 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
        have hp2 : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hp3 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        field_simp [hp1.ne', hp2.ne', hp3.ne']; ring
    rw [hbase r]
    have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    rw [h4, one_div, inv_pow]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2r : (2 : ℝ) ^ r ≠ 0 := (pow_pos (show (0 : ℝ) < 2 by norm_num) r).ne'
    have hfr : (Nat.factorial r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos r)).ne'
    field_simp [hpi, h2r, hfr]
  · simp only [hev, ↓reduceIte]
    obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hev
    have hodd : ∫ x : ℝ, x ^ (2 * r + 1) * Real.exp (-x ^ 2) = 0 := by
      have h1 := integral_neg_eq_self (fun x : ℝ => x ^ (2 * r + 1) * Real.exp (-x ^ 2)) volume
      have h2 : (fun x : ℝ => (-x) ^ (2 * r + 1) * Real.exp (-(-x) ^ 2)) =
          fun x : ℝ => -(x ^ (2 * r + 1) * Real.exp (-x ^ 2)) := by
        ext x; rw [Odd.neg_pow ⟨r, rfl⟩, neg_sq]; ring
      rw [h2, integral_neg] at h1; linarith
    rw [hodd, mul_zero]

private lemma gaussian_sum_even_moment (P : Finset ℕ) (c : ℕ → ℝ) (q : ℕ) :
    ∫ x : P → ℝ, (∑ p : P, c p.1 * x p) ^ (2 * q) ∂(Measure.pi fun _ : P => halfGauss) =
      (Nat.factorial (2 * q) : ℝ) / ((2 : ℝ) ^ q * (Nat.factorial q : ℝ)) *
        ((1 / 2 : ℝ) * ∑ p ∈ P, (c p) ^ 2) ^ q := by
  let μ : Measure (P → ℝ) := Measure.pi fun _ : P => halfGauss
  have hlaw : HasLaw (fun x : P → ℝ => ∑ p : P, c p.1 * x p)
      (gaussianReal 0 (⟨(1 / 2 : ℝ) * ∑ p ∈ P, (c p) ^ 2, by positivity⟩ : ℝ≥0)) μ := by
    have hsum : ∀ s : Finset P,
        HasLaw (fun x : P → ℝ => ∑ p ∈ s, c p.1 * x p)
          (gaussianReal 0 (⟨(1 / 2 : ℝ) * ∑ p ∈ s, (c p.1) ^ 2, by positivity⟩ : ℝ≥0)) μ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨aemeasurable_const, ?_⟩
        simp only [Finset.sum_empty, mul_zero]
        have h0 : (⟨(0 : ℝ), by positivity⟩ : ℝ≥0) = (0 : ℝ≥0) := by ext; rfl
        rw [h0, gaussianReal_zero_var 0, Measure.map_const, measure_univ, one_smul]
      | @insert p₀ s hp₀ ih =>
        have hcoord : HasLaw (fun x : P → ℝ => c p₀.1 * x p₀)
            (gaussianReal 0 (⟨(1 / 2 : ℝ) * (c p₀.1) ^ 2, by positivity⟩ : ℝ≥0)) μ := by
          have hx_map : μ.map (fun x : P → ℝ => x p₀) = gaussianReal 0 (1 / 2 : ℝ≥0) :=
            (MeasureTheory.measurePreserving_eval (fun _ : P => halfGauss) p₀).map_eq
          refine ⟨(measurable_const.mul (measurable_pi_apply p₀)).aemeasurable, ?_⟩
          have hcomp : (fun x : P → ℝ => c p₀.1 * x p₀) = (fun y : ℝ => c p₀.1 * y) ∘ (fun x : P → ℝ => x p₀) := rfl
          rw [hcomp, ← Measure.map_map (measurable_const_mul (c p₀.1)) (measurable_pi_apply p₀), hx_map,
            gaussianReal_map_const_mul]
          congr 1
          · simp
          · apply Subtype.ext; simp; ring
        have hindep : IndepFun (fun x : P → ℝ => c p₀.1 * x p₀) (fun x : P → ℝ => ∑ p ∈ s, c p.1 * x p) μ := by
          have hiInd : iIndepFun (fun (p : P) (x : P → ℝ) => x p) μ :=
            iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
          have hdisj : Disjoint ({p₀} : Finset P) s := Finset.disjoint_singleton_left.mpr hp₀
          have hbl := hiInd.indepFun_finset {p₀} s hdisj (fun p => measurable_pi_apply p)
          have h1 : (fun x : P → ℝ => c p₀.1 * x p₀) =
              (fun f : ({p₀} : Finset P) → ℝ => c p₀.1 * f ⟨p₀, Finset.mem_singleton_self p₀⟩) ∘
                (fun x (p : ({p₀} : Finset P)) => x p.1) := by ext x; rfl
          have h2 : (fun x : P → ℝ => ∑ p ∈ s, c p.1 * x p) =
              (fun f : s → ℝ => ∑ p : s, c p.1.1 * f p) ∘ (fun x (p : s) => x p.1) := by
            ext x; simp only [Function.comp_apply]; rw [← Finset.sum_attach s]; rfl
          rw [h1, h2]
          exact hbl.comp (measurable_const.mul (measurable_pi_apply _))
            (Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_pi_apply p))
        have hadd := gaussianReal_add_gaussianReal_of_indepFun hindep hcoord ih
        have hfn : (fun x : P → ℝ => ∑ p ∈ insert p₀ s, c p.1 * x p) =
            (fun x : P → ℝ => c p₀.1 * x p₀) + (fun x : P → ℝ => ∑ p ∈ s, c p.1 * x p) := by
          ext x; exact Finset.sum_insert hp₀
        rw [hfn]
        refine ⟨hcoord.aemeasurable.add ih.aemeasurable, ?_⟩
        rw [hadd]; congr 1
        · simp
        · apply Subtype.ext
          change (1 / 2 : ℝ) * (c p₀.1) ^ 2 + (1 / 2 : ℝ) * ∑ p ∈ s, (c p.1) ^ 2 =
            (1 / 2 : ℝ) * ∑ p ∈ insert p₀ s, (c p.1) ^ 2
          rw [Finset.sum_insert hp₀]; ring
    have hU := hsum Finset.univ
    refine ⟨hU.aemeasurable, ?_⟩
    rw [hU.map_eq]; congr 1; apply Subtype.ext; simp [Finset.sum_attach P (fun p => (c p) ^ 2)]
  set v : ℝ := (1 / 2 : ℝ) * ∑ p ∈ P, (c p) ^ 2
  have hv_nn : 0 ≤ v := by positivity
  have hmap_eq : ∫ x : P → ℝ, (∑ p : P, c p.1 * x p) ^ (2 * q) ∂μ =
      ∫ y : ℝ, y ^ (2 * q) ∂(gaussianReal 0 ⟨v, hv_nn⟩) := by
    rw [← hlaw.map_eq, MeasureTheory.integral_map hlaw.aemeasurable
      (by fun_prop : Continuous (fun y : ℝ => y ^ (2 * q))).aestronglyMeasurable]
  rw [hmap_eq]
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have hzv : (⟨v, hv_nn⟩ : ℝ≥0) = 0 := Subtype.ext hv0.symm
    have hg0 : gaussianReal (0 : ℝ) ⟨v, hv_nn⟩ = Measure.dirac 0 := by rw [hzv]; exact gaussianReal_zero_var 0
    rw [hg0, integral_dirac, ← hv0]
    cases q <;> simp
  · have hscale : HasLaw (fun y : ℝ => Real.sqrt (2 * v) * y) (gaussianReal 0 ⟨v, hv_nn⟩) halfGauss := by
      refine ⟨(measurable_const_mul (Real.sqrt (2 * v))).aemeasurable, ?_⟩
      unfold halfGauss
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · apply Subtype.ext
        change (Real.sqrt (2 * v)) ^ 2 * (1 / 2 : ℝ) = v
        rw [Real.sq_sqrt (by positivity)]; ring
    rw [← hscale.map_eq, MeasureTheory.integral_map hscale.aemeasurable
      (by fun_prop : Continuous (fun y : ℝ => y ^ (2 * q))).aestronglyMeasurable]
    simp_rw [mul_pow, MeasureTheory.integral_const_mul]
    rw [halfGauss_moment_eq (2 * q)]
    simp only [even_two_mul q, ↓reduceIte, show 2 * q / 2 = q by omega]
    have hrt : (Real.sqrt (2 * v)) ^ (2 * q) = (2 * v) ^ q := by
      rw [pow_mul, Real.sq_sqrt (by positivity)]
    rw [hrt, mul_pow]
    have h2q : (2 : ℝ) ^ q ≠ 0 := (pow_pos (show (0 : ℝ) < 2 by norm_num) q).ne'
    have hfq : (Nat.factorial q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos q)).ne'
    field_simp [h2q, hfq]
    rw [← mul_pow]; norm_num

/-! ## 2. Headline: Exact Steinhaus-to-Gaussian Even Moment Domination -/

/-- **Exact Steinhaus-to-Gaussian Even Moment Domination (`steinhaus_even_moment_le_gaussian`):**
For ANY finite set `P : Finset ℕ`, ANY real coefficients `c : ℕ → ℝ`, and ANY `q : ℕ`:
`E_rand P (fun θ => (∑ p : P, c p.1 * cos (θ p)) ^ (2 * q)) ≤ ((2q)! / (2^q q!)) * ((1/2) ∑_{p ∈ P} c(p)²)^q`. -/
theorem steinhaus_even_moment_le_gaussian (P : Finset ℕ) (c : ℕ → ℝ) (q : ℕ) :
    E_rand P (fun θ => (∑ p : P, c p.1 * Real.cos (θ p)) ^ (2 * q)) ≤
      (Nat.factorial (2 * q) : ℝ) / ((2 : ℝ) ^ q * (Nat.factorial q : ℝ)) *
        ((1 / 2 : ℝ) * ∑ p ∈ P, (c p) ^ 2) ^ q := by
  rw [← gaussian_sum_even_moment P c q]
  let cnt : (Fin (2 * q) → P) → P → ℕ := fun g p => (Finset.univ.filter (fun i : Fin (2 * q) => g i = p)).card
  have hprod_factor : ∀ (g : Fin (2 * q) → P) (f : P → ℝ),
      ∏ i : Fin (2 * q), f (g i) = ∏ p : P, (f p) ^ cnt g p := fun g f => by
    have hfib := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := g) (f := fun i => f (g i)) (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * q) => g i = p), f (g i) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin (2 * q) => g i = p), f p :=
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.prod_const]
  have hstein_exp : E_rand P (fun θ => (∑ p : P, c p.1 * Real.cos (θ p)) ^ (2 * q)) =
      ∑ g : Fin (2 * q) → P,
        (∏ p : P, (c p.1) ^ cnt g p) *
          ∏ p : P, ∫ x : ℝ, (Real.cos x) ^ cnt g p ∂steinhausPhaseMeasure := by
    unfold E_rand steinhausMeasure
    have hrew_θ : ∀ θ : P → ℝ, (∑ p : P, c p.1 * Real.cos (θ p)) ^ (2 * q) =
        ∑ g : Fin (2 * q) → P, (∏ p : P, (c p.1) ^ cnt g p) * ∏ p : P, (Real.cos (θ p)) ^ cnt g p := fun θ => by
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hprod_factor g (fun p => c p.1 * Real.cos (θ p))]
      simp_rw [mul_pow]; exact Finset.prod_mul_distrib
    simp_rw [hrew_θ]
    have hint_g : ∀ g : Fin (2 * q) → P,
        Integrable (fun θ : P → ℝ => (∏ p : P, (c p.1) ^ cnt g p) * ∏ p : P, (Real.cos (θ p)) ^ cnt g p)
          (Measure.pi fun _ : P => steinhausPhaseMeasure) := fun g => by
      have hcont : Continuous (fun θ : P → ℝ => (∏ p : P, (c p.1) ^ cnt g p) * ∏ p : P, (Real.cos (θ p)) ^ cnt g p) := by
        fun_prop
      refine (integrable_const |∏ p : P, (c p.1) ^ cnt g p|).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |∏ p : P, (Real.cos (θ p)) ^ cnt g p| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans (by rw [mul_one])
    rw [integral_finset_sum_meas Finset.univ _ fun g _ => hint_g g]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun (p : P) (x : ℝ) => (Real.cos x) ^ cnt g p)]
  have hgauss_exp : ∫ x : P → ℝ, (∑ p : P, c p.1 * x p) ^ (2 * q) ∂(Measure.pi fun _ : P => halfGauss) =
      ∑ g : Fin (2 * q) → P,
        (∏ p : P, (c p.1) ^ cnt g p) *
          ∏ p : P, ∫ y : ℝ, y ^ cnt g p ∂halfGauss := by
    have hrew_x : ∀ x : P → ℝ, (∑ p : P, c p.1 * x p) ^ (2 * q) =
        ∑ g : Fin (2 * q) → P, (∏ p : P, (c p.1) ^ cnt g p) * ∏ p : P, (x p) ^ cnt g p := fun x => by
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hprod_factor g (fun p => c p.1 * x p)]
      simp_rw [mul_pow]; exact Finset.prod_mul_distrib
    simp_rw [hrew_x]
    have hint_g : ∀ g : Fin (2 * q) → P,
        Integrable (fun x : P → ℝ => (∏ p : P, (c p.1) ^ cnt g p) * ∏ p : P, (x p) ^ cnt g p)
          (Measure.pi fun _ : P => halfGauss) := fun g => by
      have hprod_int : Integrable (fun x : P → ℝ => ∏ p : P, (x p) ^ cnt g p)
          (Measure.pi fun _ : P => halfGauss) := by
        refine Integrable.fintype_prod (f := fun (p : P) (y : ℝ) => y ^ cnt g p) fun p => ?_
        unfold halfGauss
        rw [gaussianReal_of_var_ne_zero 0 (by norm_num)]
        rw [MeasureTheory.integrable_withDensity_iff (measurable_gaussianPDF 0 (1 / 2 : ℝ≥0))
          (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
        refine (integrable_pow_mul_exp_neg_sq (cnt g p)).const_mul (Real.sqrt Real.pi)⁻¹ |>.congr
          (Filter.Eventually.of_forall fun y => ?_)
        dsimp only; rw [toReal_gaussianPDF, halfGauss_pdf_eq]; ring
      exact hprod_int.const_mul _
    rw [integral_finset_sum_meas Finset.univ _ fun g _ => hint_g g]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun (p : P) (y : ℝ) => y ^ cnt g p)]
  rw [hstein_exp, hgauss_exp]
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hall : ∀ p : P, Even (cnt g p)
  · have hc_nn : 0 ≤ ∏ p : P, (c p.1) ^ cnt g p :=
      Finset.prod_nonneg fun p _ => (hall p).pow_nonneg (c p.1)
    have hprod_le : ∏ p : P, ∫ x : ℝ, (Real.cos x) ^ cnt g p ∂steinhausPhaseMeasure ≤
        ∏ p : P, ∫ y : ℝ, y ^ cnt g p ∂halfGauss := by
      have hind : ∀ s : Finset P,
          ∏ p ∈ s, ∫ x : ℝ, (Real.cos x) ^ cnt g p ∂steinhausPhaseMeasure ≤
          ∏ p ∈ s, ∫ y : ℝ, y ^ cnt g p ∂halfGauss := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert p s hps ih =>
          rw [Finset.prod_insert hps, Finset.prod_insert hps]
          refine mul_le_mul ?_ ih (Finset.prod_nonneg fun q _ => ?_) ?_
          · rw [steinhaus_cos_pow_integral, halfGauss_moment_eq]
            simp only [hall p, ↓reduceIte]
            obtain ⟨r, hr⟩ := hall p
            rw [show cnt g p = 2 * r by omega, show 2 * r / 2 = r by omega]
            exact choose_two_mul_div_le r
          · rw [steinhaus_cos_pow_integral]; simp only [hall q, ↓reduceIte]; positivity
          · rw [halfGauss_moment_eq]; simp only [hall p, ↓reduceIte]; positivity
      exact hind Finset.univ
    exact mul_le_mul_of_nonneg_left hprod_le hc_nn
  · push Not at hall
    obtain ⟨p₀, hp₀⟩ := hall
    have h1 : ∏ p : P, ∫ x : ℝ, (Real.cos x) ^ cnt g p ∂steinhausPhaseMeasure = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p₀) (by rw [steinhaus_cos_pow_integral]; simp [hp₀])
    have h2 : ∏ p : P, ∫ y : ℝ, y ^ cnt g p ∂halfGauss = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p₀) (by rw [halfGauss_moment_eq]; simp [hp₀])
    rw [h1, h2, mul_zero]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `SteinhausEvenMoments`: exercises
`steinhaus_even_moment_le_gaussian` on `P = {2, 3}`, `q = 1`. -/
example :
    E_rand ({2, 3} : Finset ℕ) (fun θ => (∑ p : ({2, 3} : Finset ℕ), (1 : ℝ) * Real.cos (θ p)) ^ (2 * 1)) ≤
      (Nat.factorial (2 * 1) : ℝ) / ((2 : ℝ) ^ 1 * (Nat.factorial 1 : ℝ)) *
        ((1 / 2 : ℝ) * ∑ _p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) ^ 2) ^ 1 :=
  steinhaus_even_moment_le_gaussian {2, 3} (fun _ => 1) 1

end BallotBessel.OmniSqrt2
