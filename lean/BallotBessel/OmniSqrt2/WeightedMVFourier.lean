/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MVGaussianTransfer
import BallotBessel.OmniSqrt2.SteinhausCFCompare
import BallotBessel.OmniSqrt2.WeightedMVCore
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Weighted MV Fourier & Parity-Independence Helpers

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. `norm_cexp_I_sub_taylor_w`: Complex exponential Taylor remainder `‖e^{ix} - ∑_{m<N} (ix)^m/m!‖ ≤ |x|^N/N!`.
2. `gauss_prod_integral_w` & `fourier_tail_integral_le_w`: `K`-dimensional Fourier truncation + Gaussian tail bound.
3. `steinhaus_smoothed_le_gauss`: Steinhaus-to-Gaussian smoothed comparison with Bessel `J₀` error.
4. `weighted_parity_indep_le`: Cosine/sine parity + disjoint-block independence decoupler.
5. `gaussianSmoothed_bound_and_measurable`: Uniform `L¹/(√(2π)σ)^K` bound & measurability of `gaussianSmoothed`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
  (steinhausPhaseMeasure steinhausMeasure E_rand)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-- Taylor remainder for `e^{ix}`: `‖e^{ix} - ∑_{m<N} (ix)^m / m!‖ ≤ |x|^N / N!`. -/
theorem norm_cexp_I_sub_taylor_w (N : ℕ) :
    ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range N, ((x : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)‖ ≤
      |x| ^ N / (Nat.factorial N : ℝ) := by
  induction N with
  | zero => intro x; simp [Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
    intro x
    set R : ℕ → ℝ → ℂ := fun k t =>
      Complex.exp ((t : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range k, ((t : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)
    have hderiv : ∀ t : ℝ, HasDerivAt (R (n + 1)) (Complex.I * R n t) t := fun t => by
      dsimp only [R]
      have h1 : HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
        have hl : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I t := by
          simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
        simpa [mul_comm] using hl.cexp
      have h2 : HasDerivAt (fun u : ℝ => ∑ m ∈ Finset.range (n + 1),
            ((u : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))
          (Complex.I * ∑ m ∈ Finset.range n, ((t : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)) t := by
        have hfun_eq : (fun u : ℝ => ∑ m ∈ Finset.range (n + 1),
            ((u : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)) =
          fun u : ℝ => (1 : ℂ) + ∑ m ∈ Finset.range n,
            ((u : ℂ) * Complex.I) ^ (m + 1) / (Nat.factorial (m + 1) : ℂ) := by
          ext u; rw [Finset.sum_range_succ']
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
        rw [hfun_eq]
        have hsum : HasDerivAt (fun u : ℝ => ∑ m ∈ Finset.range n,
              ((u : ℂ) * Complex.I) ^ (m + 1) / (Nat.factorial (m + 1) : ℂ))
            (∑ m ∈ Finset.range n, Complex.I * (((t : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))) t := by
          refine HasDerivAt.fun_sum fun m _ => ?_
          have hl : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I t := by
            simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
          have hd := (hl.pow (m + 1)).div_const (Nat.factorial (m + 1) : ℂ)
          refine hd.congr_deriv ?_
          have hfac : (Nat.factorial (m + 1) : ℂ) = ((m + 1 : ℕ) : ℂ) * (Nat.factorial m : ℂ) := by
            exact_mod_cast Nat.factorial_succ m
          have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          rw [Nat.add_sub_cancel, hfac]; field_simp [hm1]
        simpa [Finset.mul_sum] using hsum.const_add (1 : ℂ)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hR0 : R (n + 1) 0 = 0 := by dsimp only [R]; rw [Finset.sum_range_succ']; simp
    have hcont : Continuous (fun t : ℝ => Complex.I * R n t) := by dsimp only [R]; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun t _ => hderiv t) (hcont.intervalIntegrable 0 x)
    rw [hR0, sub_zero] at hftc
    change ‖R (n + 1) x‖ ≤ |x| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)
    rw [← hftc]
    have hpow_int : ∀ y : ℝ, ∫ t in (0 : ℝ)..y, t ^ n / (Nat.factorial n : ℝ) =
        y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := fun y => by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_div]
      congr 1; exact_mod_cast (Nat.factorial_succ n).symm
    rcases le_total 0 x with hx | hx
    · calc ‖∫ t in (0 : ℝ)..x, Complex.I * R n t‖
          ≤ ∫ t in (0 : ℝ)..x, ‖Complex.I * R n t‖ := intervalIntegral.norm_integral_le_integral_norm hx
        _ ≤ ∫ t in (0 : ℝ)..x, t ^ n / (Nat.factorial n : ℝ) :=
            intervalIntegral.integral_mono_on hx (hcont.norm.intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht => by
                rw [norm_mul, Complex.norm_I, one_mul]; simpa [abs_of_nonneg ht.1] using ih t
        _ = |x| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by rw [abs_of_nonneg hx]; exact hpow_int x
    · rw [intervalIntegral.integral_symm x 0, norm_neg]
      calc ‖∫ t in x..(0 : ℝ), Complex.I * R n t‖
          ≤ ∫ t in x..(0 : ℝ), ‖Complex.I * R n t‖ := intervalIntegral.norm_integral_le_integral_norm hx
        _ ≤ ∫ t in x..(0 : ℝ), (-t) ^ n / (Nat.factorial n : ℝ) :=
            intervalIntegral.integral_mono_on hx (hcont.norm.intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht => by
                rw [norm_mul, Complex.norm_I, one_mul]; simpa [abs_of_nonpos ht.2] using ih t
        _ = ∫ t in (0 : ℝ)..(-x), t ^ n / (Nat.factorial n : ℝ) := by
            have hsub := intervalIntegral.integral_comp_neg (f := fun u : ℝ => u ^ n / (Nat.factorial n : ℝ)) (a := x) (b := 0)
            simpa using hsub
        _ = |x| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by rw [abs_of_nonpos hx]; exact hpow_int (-x)

/-- `K`-dimensional isotropic Gaussian integral `∫ exp(-c ‖ξ‖²) dξ = (√(π/c))^K`. -/
theorem gauss_prod_integral_w {K : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : Fin K → ℝ => Real.exp (-(c * ∑ r : Fin K, (ξ r) ^ 2))) volume ∧
    ∫ ξ : Fin K → ℝ, Real.exp (-(c * ∑ r : Fin K, (ξ r) ^ 2)) = (Real.sqrt (Real.pi / c)) ^ K := by
  have heq : (fun ξ : Fin K → ℝ => Real.exp (-(c * ∑ r : Fin K, (ξ r) ^ 2))) =
      fun ξ => ∏ r : Fin K, Real.exp (-c * (ξ r) ^ 2) := by
    ext ξ; rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun r _ => by ring
  rw [heq]
  refine ⟨Integrable.fintype_prod (f := fun (_ : Fin K) (t : ℝ) => Real.exp (-c * t ^ 2))
      (fun _ => integrable_exp_neg_mul_sq hc), ?_⟩
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (_ : Fin K) (t : ℝ) => Real.exp (-c * t ^ 2))]
  simp_rw [integral_gaussian c, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `K`-dimensional Fourier truncation bound with low-frequency bound `E_lo` on `‖ξ‖ ≤ R` and
global bound `M_hi` yielding an exponential Gaussian tail `exp (-σ² R² / 4)`. -/
theorem fourier_tail_integral_le_w {K : ℕ} {σ R L1 E_lo M_hi : ℝ}
    (hσ : 0 < σ) (hL1 : 0 ≤ L1) (hE : 0 ≤ E_lo) (hM : 0 ≤ M_hi)
    {Δ : (Fin K → ℝ) → ℂ} {ghat : (Fin K → ℝ) → ℂ}
    (hΔ_meas : AEStronglyMeasurable Δ volume) (hg_meas : AEStronglyMeasurable ghat volume)
    (hghat : ∀ ξ, ‖ghat ξ‖ ≤ L1)
    (hΔ_lo : ∀ ξ, ∑ r : Fin K, (ξ r) ^ 2 ≤ R ^ 2 → ‖Δ ξ‖ ≤ E_lo)
    (hΔ_hi : ∀ ξ, ‖Δ ξ‖ ≤ M_hi) :
    ‖(((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) *
        ∫ ξ : Fin K → ℝ, Δ ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖ ≤
      (L1 / (2 * Real.pi) ^ K) *
        ((Real.sqrt (2 * Real.pi) / σ) ^ K * E_lo +
          M_hi * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K) := by
  have hg1 := gauss_prod_integral_w (K := K) (c := σ ^ 2 / 2) (by positivity)
  have hg2 := gauss_prod_integral_w (K := K) (c := σ ^ 2 / 4) (by positivity)
  have hint_lhs : Integrable (fun ξ : Fin K → ℝ =>
      Δ ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) volume := by
    refine (hg1.1.const_mul (M_hi * L1)).mono'
      ((hΔ_meas.mul hg_meas).mul (by fun_prop : Continuous _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hΔ_hi ξ) (hghat ξ) (norm_nonneg _) hM) (Real.exp_pos _).le
  have hdom : Integrable (fun ξ : Fin K → ℝ =>
      L1 * E_lo * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) +
      L1 * M_hi * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2))) volume :=
    (hg1.1.const_mul _).add (hg2.1.const_mul _)
  have hpt : ∀ ξ : Fin K → ℝ,
      ‖Δ ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖ ≤
      L1 * E_lo * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) +
      L1 * M_hi * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2)) := fun ξ => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hle : ∑ r : Fin K, (ξ r) ^ 2 ≤ R ^ 2
    · have h1 : ‖Δ ξ‖ * ‖ghat ξ‖ * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) ≤
          L1 * E_lo * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) := by
        rw [mul_comm L1 E_lo]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hΔ_lo ξ hle) (hghat ξ) (norm_nonneg _) hE) (Real.exp_pos _).le
      have h2 : 0 ≤ L1 * M_hi * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2)) := by positivity
      linarith
    · push Not at hle
      have hexp : Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) ≤
          Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_pos_of_pos hσ])
      have h1 : ‖Δ ξ‖ * ‖ghat ξ‖ * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) ≤
          L1 * M_hi * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2)) := by
        calc ‖Δ ξ‖ * ‖ghat ξ‖ * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2))
            ≤ (M_hi * L1) * (Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2))) :=
              mul_le_mul (mul_le_mul (hΔ_hi ξ) (hghat ξ) (norm_nonneg _) hM) hexp (Real.exp_pos _).le (by positivity)
          _ = _ := by ring
      have h2 : 0 ≤ L1 * E_lo * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) := by positivity
      linarith
  have hint_bd : ‖∫ ξ : Fin K → ℝ, Δ ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖ ≤
      L1 * ((Real.sqrt (2 * Real.pi) / σ) ^ K * E_lo +
        M_hi * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K) := by
    calc ‖∫ ξ : Fin K → ℝ, Δ ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖
        ≤ ∫ ξ : Fin K → ℝ, ‖Δ ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : Fin K → ℝ, (L1 * E_lo * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) +
            L1 * M_hi * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * Real.exp (-(σ ^ 2 / 4 * ∑ r : Fin K, (ξ r) ^ 2))) :=
            integral_mono hint_lhs.norm hdom hpt
      _ = L1 * E_lo * (Real.sqrt (Real.pi / (σ ^ 2 / 2))) ^ K +
            L1 * M_hi * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (Real.sqrt (Real.pi / (σ ^ 2 / 4))) ^ K := by
            rw [integral_add (hg1.1.const_mul _) (hg2.1.const_mul _), integral_const_mul, integral_const_mul, hg1.2, hg2.2]
      _ = L1 * ((Real.sqrt (2 * Real.pi) / σ) ^ K * E_lo +
            M_hi * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K) := by
            have hs1 : Real.sqrt (Real.pi / (σ ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / σ := by
              rw [show Real.pi / (σ ^ 2 / 2) = (2 * Real.pi) / σ ^ 2 by ring, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
            have hs2 : Real.sqrt (Real.pi / (σ ^ 2 / 4)) = 2 * Real.sqrt Real.pi / σ := by
              rw [show Real.pi / (σ ^ 2 / 4) = (4 * Real.pi) / σ ^ 2 by ring, Real.sqrt_div (by positivity),
                Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
                Real.sqrt_sq hσ.le]
            rw [hs1, hs2]; ring
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 / (2 * Real.pi)) ^ K * ‖∫ ξ : Fin K → ℝ, Δ ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖
      ≤ (1 / (2 * Real.pi)) ^ K * (L1 * ((Real.sqrt (2 * Real.pi) / σ) ^ K * E_lo +
          M_hi * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = (L1 / (2 * Real.pi) ^ K) * ((Real.sqrt (2 * Real.pi) / σ) ^ K * E_lo +
          M_hi * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K) := by
        rw [one_div_pow]; ring

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]; exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_univ {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {f : ι → X → ℝ} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun x => ∑ i : ι, f i x) :=
  continuous_sum_finset Finset.univ fun i _ => hf i

private lemma aesm_ghat_w {K : ℕ} {g : (Fin K → ℝ) → ℝ} (hg_int : Integrable g volume) :
    AEStronglyMeasurable (fun ξ : Fin K → ℝ =>
      ∫ u : Fin K → ℝ, ((g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I)))) volume := by
  have hdot : Continuous (fun p : (Fin K → ℝ) × (Fin K → ℝ) => ∑ r : Fin K, p.1 r * p.2 r) :=
    continuous_sum_univ fun r : Fin K => ((continuous_apply r).comp continuous_fst).mul ((continuous_apply r).comp continuous_snd)
  have hexp : Continuous (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
      Complex.exp (-(((∑ r : Fin K, p.1 r * p.2 r : ℝ) : ℂ) * Complex.I))) :=
    Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp hdot).mul continuous_const).neg)
  have h1 : AEStronglyMeasurable (fun p : (Fin K → ℝ) × (Fin K → ℝ) => (g p.2 : ℂ)) (volume.prod volume) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hg_int.aestronglyMeasurable.comp_snd
  exact (h1.mul hexp.aestronglyMeasurable).integral_prod_right'

private lemma continuous_gauss_c_w {K : ℕ} (σ : ℝ) :
    Continuous (fun ξ : Fin K → ℝ => ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by
  have hsq : Continuous (fun ξ : Fin K → ℝ => ∑ r : Fin K, (ξ r) ^ 2) :=
    continuous_sum_univ fun r : Fin K => (continuous_apply r).pow 2
  exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_const.mul hsq).neg))

set_option maxHeartbeats 1600000 in
/-- Steinhaus-to-Gaussian smoothed comparison on `K` disjoint prime shells with explicit Bessel `J₀` error. -/
theorem steinhaus_smoothed_le_gauss {K : ℕ} {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (S : Fin K → Finset ℕ) (hdisj_S : Pairwise (fun r₁ r₂ : Fin K => Disjoint (S r₁) (S r₂)))
    (a : ℕ → ℝ) {v : Fin K → ℝ≥0} (hv_eq : ∀ r : Fin K, (v r : ℝ) = shellVar (S r) a)
    {g : (Fin K → ℝ) → ℝ} (hg_nn : ∀ u, 0 ≤ g u) (hg_int : Integrable g volume) :
    let P_Z : Finset ℕ := Finset.univ.biUnion S
    let Z_rand_Z : (P_Z → ℝ) → Fin K → ℝ := fun φ r =>
      steinhausShellPoly (S r) a (fun p => φ ⟨p.1, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩⟩)
    E_rand P_Z (fun φ => gaussianSmoothed σ g (Z_rand_Z φ)) ≤
      (∫ z : Fin K → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v)) +
      ((∫ u : Fin K → ℝ, g u) / (2 * Real.pi) ^ K) *
        ((Real.sqrt (2 * Real.pi) / σ) ^ K * (R ^ 4 * ∑ r : Fin K, ∑ p ∈ S r, (a p) ^ 4 / ((p : ℝ) ^ 2)) +
          2 * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K) := by
  intro P_Z Z_rand_Z
  have : IsProbabilityMeasure (prodGaussMeasure v) := by unfold prodGaussMeasure; infer_instance
  set L1 : ℝ := ∫ u : Fin K → ℝ, g u
  have hL1_nn : 0 ≤ L1 := integral_nonneg hg_nn
  set ghat : (Fin K → ℝ) → ℂ := fun ξ =>
    ∫ u : Fin K → ℝ, ((g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I)))
  have hghat_bd : ∀ ξ, ‖ghat ξ‖ ≤ L1 := fun ξ => by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nn u),
      show -(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I) = ((-(∑ r : Fin K, ξ r * u r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hghat_meas : AEStronglyMeasurable ghat volume := aesm_ghat_w hg_int
  have hg1 := gauss_prod_integral_w (K := K) (c := σ ^ 2 / 2) (by positivity)
  have hgauss_c : Continuous (fun ξ : Fin K → ℝ => ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) :=
    continuous_gauss_c_w σ
  set Δcf : (Fin K → ℝ) → ℂ := fun ξ =>
    (E_rand P_Z fun φ => Complex.exp (((∑ r : Fin K, ξ r * Z_rand_Z φ r : ℝ) : ℂ) * Complex.I)) -
    ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ)
  have hZ_cont : ∀ r : Fin K, Continuous (fun φ : P_Z → ℝ => Z_rand_Z φ r) := fun r =>
    continuous_sum_univ fun p : S r => continuous_const.mul (Real.continuous_cos.comp (continuous_apply _))
  have hR_fub : Integrable (fun p : (P_Z → ℝ) × (Fin K → ℝ) =>
      Complex.exp (((∑ r : Fin K, p.2 r * Z_rand_Z p.1 r : ℝ) : ℂ) * Complex.I) *
        ghat p.2 * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)) : ℝ) : ℂ))
      ((steinhausMeasure P_Z).prod volume) := by
    refine ((integrable_const L1).mul_prod hg1.1).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hc1 : Continuous (fun p : (P_Z → ℝ) × (Fin K → ℝ) =>
          Complex.exp (((∑ r : Fin K, p.2 r * Z_rand_Z p.1 r : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_sum_univ fun r : Fin K =>
          ((continuous_apply r).comp continuous_snd).mul ((hZ_cont r).comp continuous_fst))).mul continuous_const)
      exact (hc1.aestronglyMeasurable.mul hghat_meas.comp_snd).mul (hgauss_c.comp continuous_snd).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hghat_bd p.2) (Real.exp_pos _).le
  have hG_fub : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
      Complex.exp (((∑ r : Fin K, p.2 r * p.1 r : ℝ) : ℂ) * Complex.I) *
        ghat p.2 * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (p.2 r) ^ 2)) : ℝ) : ℂ))
      ((prodGaussMeasure v).prod volume) := by
    refine ((integrable_const L1).mul_prod hg1.1).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hc1 : Continuous (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
          Complex.exp (((∑ r : Fin K, p.2 r * p.1 r : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_sum_univ fun r : Fin K =>
          ((continuous_apply r).comp continuous_snd).mul ((continuous_apply r).comp continuous_fst))).mul continuous_const)
      exact (hc1.aestronglyMeasurable.mul hghat_meas.comp_snd).mul (hgauss_c.comp continuous_snd).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hghat_bd p.2) (Real.exp_pos _).le
  have hgauss_cf : ∀ ξ : Fin K → ℝ,
      ∫ z : Fin K → ℝ, Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) ∂(prodGaussMeasure v) =
        ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ) := fun ξ => by
    unfold prodGaussMeasure
    have hsplit : ∀ z : Fin K → ℝ,
        Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) =
          ∏ r : Fin K, Complex.exp (((ξ r * z r : ℝ) : ℂ) * Complex.I) := fun z => by
      rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simp_rw [hsplit]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (r : Fin K) (t : ℝ) => Complex.exp (((ξ r * t : ℝ) : ℂ) * Complex.I))]
    have h1d : ∀ r : Fin K,
        ∫ t : ℝ, Complex.exp (((ξ r * t : ℝ) : ℂ) * Complex.I) ∂(ProbabilityTheory.gaussianReal 0 (v r)) =
          ((Real.exp (-((v r : ℝ) * (ξ r) ^ 2 / 2)) : ℝ) : ℂ) := fun r => by
      have hcf := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := v r) (ξ r)
      rw [MeasureTheory.charFun_apply_real] at hcf
      have heq : (fun t : ℝ => Complex.exp (((ξ r * t : ℝ) : ℂ) * Complex.I)) =
          fun t : ℝ => Complex.exp ((ξ r : ℂ) * (t : ℂ) * Complex.I) := by ext t; push_cast; rfl
      rw [heq]; convert hcf using 1
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp_rw [h1d]; rw [← Complex.ofReal_prod, ← Real.exp_sum]; congr 2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hlhs_eq : E_rand P_Z (fun φ => gaussianSmoothed σ g (Z_rand_Z φ)) =
      Complex.re ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
        (E_rand P_Z fun φ => Complex.exp (((∑ r : Fin K, ξ r * Z_rand_Z φ r : ℝ) : ℂ) * Complex.I)) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by
    unfold E_rand
    have hpt : ∀ φ, gaussianSmoothed σ g (Z_rand_Z φ) = Complex.reCLM ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
        Complex.exp (((∑ r : Fin K, ξ r * Z_rand_Z φ r : ℝ) : ℂ) * Complex.I) * ghat ξ *
          ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := fun φ => gaussianSmoothed_fourier_eq hσ hg_int (Z_rand_Z φ)
    have hR_int : Integrable (fun φ : P_Z → ℝ => (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
        Complex.exp (((∑ r : Fin K, ξ r * Z_rand_Z φ r : ℝ) : ℂ) * Complex.I) * ghat ξ *
          ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) (steinhausMeasure P_Z) :=
      hR_fub.integral_prod_left.const_mul (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ))
    simp_rw [hpt]; rw [Complex.reCLM.integral_comp_comm hR_int]; apply congrArg Complex.re
    rw [integral_const_mul]; congr 1; rw [MeasureTheory.integral_integral_swap hR_fub]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only; rw [integral_mul_const, integral_mul_const])
  have hrhs_eq : (∫ z : Fin K → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v)) =
      Complex.re ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
        ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by
    have hpt : ∀ z, gaussianSmoothed σ g z = Complex.reCLM ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
        Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) * ghat ξ *
          ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := fun z => gaussianSmoothed_fourier_eq hσ hg_int z
    have hG_int : Integrable (fun z : Fin K → ℝ => (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
        Complex.exp (((∑ r : Fin K, ξ r * z r : ℝ) : ℂ) * Complex.I) * ghat ξ *
          ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) (prodGaussMeasure v) :=
      hG_fub.integral_prod_left.const_mul (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ))
    simp_rw [hpt]; rw [Complex.reCLM.integral_comp_comm hG_int]; apply congrArg Complex.re
    rw [integral_const_mul]; apply congrArg (((1 / (2 * Real.pi) : ℝ) ^ K : ℂ) * ·)
    rw [MeasureTheory.integral_integral_swap hG_fub]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only; rw [integral_mul_const, integral_mul_const, hgauss_cf ξ])
  have hdiff_eq : E_rand P_Z (fun φ => gaussianSmoothed σ g (Z_rand_Z φ)) -
        (∫ z : Fin K → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v)) =
      Complex.re ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) * ∫ ξ : Fin K → ℝ,
        Δcf ξ * ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := by
    rw [hlhs_eq, hrhs_eq, ← Complex.sub_re, ← mul_sub]
    apply congrArg Complex.re; congr 1
    have h1 : Integrable (fun ξ : Fin K → ℝ =>
        (E_rand P_Z fun φ => Complex.exp (((∑ r : Fin K, ξ r * Z_rand_Z φ r : ℝ) : ℂ) * Complex.I)) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) volume := by
      refine hR_fub.integral_prod_right.congr (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only [E_rand]; rw [integral_mul_const, integral_mul_const]
    have h2 : Integrable (fun ξ : Fin K → ℝ =>
        ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ) *
          ghat ξ * ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) volume := by
      refine hG_fub.integral_prod_right.congr (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [integral_mul_const, integral_mul_const, hgauss_cf ξ]
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only [Δcf]; ring)
  have hΔ_lo : ∀ ξ : Fin K → ℝ, ∑ r : Fin K, (ξ r) ^ 2 ≤ R ^ 2 →
      ‖Δcf ξ‖ ≤ R ^ 4 * ∑ r : Fin K, ∑ p ∈ S r, (a p) ^ 4 / ((p : ℝ) ^ 2) := fun ξ hξ => by
    let c : ℕ → ℝ := fun p => ∑ r : Fin K, if p ∈ S r then ξ r * a p / Real.sqrt (p : ℝ) else 0
    have hξ_R : ∀ r : Fin K, |ξ r| ≤ R := fun r => by
      have hsq : (ξ r) ^ 2 ≤ R ^ 2 := (Finset.single_le_sum (f := fun j => (ξ j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans hξ
      have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hR.le] at this
    have hc_at : ∀ (r : Fin K) (p : ℕ), p ∈ S r → c p = ξ r * a p / Real.sqrt (p : ℝ) := fun r p hp => by
      dsimp only [c]; rw [Finset.sum_eq_single r]
      · simp [hp]
      · intro r' _ hr'; simp [Finset.disjoint_left.mp (hdisj_S hr'.symm) hp]
      · simp
    have hsum_eq : ∀ φ : P_Z → ℝ, ∑ r : Fin K, ξ r * Z_rand_Z φ r = ∑ p : P_Z, c p.1 * Real.cos (φ p) := fun φ => by
      unfold Z_rand_Z steinhausShellPoly
      have h1 : ∑ p : P_Z, c p.1 * Real.cos (φ p) =
          ∑ p ∈ P_Z, if hp : p ∈ P_Z then c p * Real.cos (φ ⟨p, hp⟩) else 0 := by
        rw [← Finset.sum_coe_sort P_Z]; exact Finset.sum_congr rfl fun p _ => by simp [p.2]
      rw [h1]; dsimp only [P_Z]; rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj_S hne)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (S r)]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hmem : p.1 ∈ Finset.univ.biUnion S := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, p.2⟩
      simp only [hmem, ↓reduceDIte, hc_at r p.1 p.2]; ring
    have hvar_eq : (1 / 4 : ℝ) * ∑ p ∈ P_Z, (c p) ^ 2 = (1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2 := by
      dsimp only [P_Z]; rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj_S hne), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hv_eq r]; unfold shellVar
      have h1 : ∑ p ∈ S r, (c p) ^ 2 = (ξ r) ^ 2 * ∑ p ∈ S r, (a p) ^ 2 / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp => ?_
        rw [hc_at r p hp, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
      rw [h1]; ring
    have h4_le : ∑ p ∈ P_Z, (c p) ^ 4 ≤ R ^ 4 * ∑ r : Fin K, ∑ p ∈ S r, (a p) ^ 4 / ((p : ℝ) ^ 2) := by
      dsimp only [P_Z]; rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj_S hne), Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
      rw [hc_at r p hp, div_pow, mul_pow, show (Real.sqrt (p : ℝ)) ^ 4 = (p : ℝ) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]]
      have hξ4 : (ξ r) ^ 4 ≤ R ^ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hξ_R r) 4
        rwa [show |ξ r| ^ 4 = (ξ r) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] at h
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hξ4 (by positivity)
    have hcf := steinhaus_cf_vs_gaussian P_Z c
    dsimp only [Δcf]; simp_rw [hsum_eq]; rw [← hvar_eq]
    exact hcf.trans h4_le
  have hΔ_hi : ∀ ξ : Fin K → ℝ, ‖Δcf ξ‖ ≤ 2 := fun ξ => by
    have h1 : ‖E_rand P_Z fun φ => Complex.exp (((∑ r : Fin K, ξ r * Z_rand_Z φ r : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simp_rw [Complex.norm_exp_ofReal_mul_I]; simp
    have h2 : ‖((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by
        have : 0 ≤ ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2 := Finset.sum_nonneg fun _ _ => mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
        linarith)
    exact (norm_sub_le _ _).trans (by linarith)
  have hΔ_meas : AEStronglyMeasurable Δcf volume := by
    have h1 : AEStronglyMeasurable (fun ξ : Fin K → ℝ =>
        E_rand P_Z fun φ => Complex.exp (((∑ r : Fin K, ξ r * Z_rand_Z φ r : ℝ) : ℂ) * Complex.I)) volume := by
      have hc : Continuous (fun p : (Fin K → ℝ) × (P_Z → ℝ) =>
          Complex.exp (((∑ r : Fin K, p.1 r * Z_rand_Z p.2 r : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_sum_univ fun r : Fin K =>
          ((continuous_apply r).comp continuous_fst).mul ((hZ_cont r).comp continuous_snd))).mul continuous_const)
      exact hc.aestronglyMeasurable.integral_prod_right'
    have h2 : Continuous (fun ξ : Fin K → ℝ => ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, (v r : ℝ) * (ξ r) ^ 2)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_sum_univ fun r : Fin K => continuous_const.mul ((continuous_apply r).pow 2))).neg))
    exact h1.sub h2.aestronglyMeasurable
  have hbd := fourier_tail_integral_le_w (R := R) hσ hL1_nn (by positivity) (by norm_num)
    hΔ_meas hghat_meas hghat_bd hΔ_lo hΔ_hi
  have habs : E_rand P_Z (fun φ => gaussianSmoothed σ g (Z_rand_Z φ)) -
        (∫ z : Fin K → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v)) ≤
      (L1 / (2 * Real.pi) ^ K) * ((Real.sqrt (2 * Real.pi) / σ) ^ K * (R ^ 4 * ∑ r : Fin K, ∑ p ∈ S r, (a p) ^ 4 / ((p : ℝ) ^ 2)) +
        2 * Real.exp (-(σ ^ 2 * R ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ K) := by
    rw [hdiff_eq]; exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hbd)
  linarith

set_option maxHeartbeats 800000 in
/-- Parity + disjoint-block independence bound: decouples `(realTruncExp R_low P_low)² * (c0 + (sinPoly b)²)`
from any bounded nonnegative even function `H` on the disjoint block `P_Z`. -/
theorem weighted_parity_indep_le {R_low : ℕ} {c0 : ℝ} (hc0 : 0 ≤ c0)
    (S_low P_Z : Finset ℕ) (hdisj : Disjoint S_low P_Z) (a_low b : ℕ → ℝ)
    {H : (P_Z → ℝ) → ℝ} (hH_int : Integrable H (steinhausMeasure P_Z)) (hH_nn : ∀ φ, 0 ≤ H φ)
    (hH_even : ∀ (φ : P_Z → ℝ) (q : P_Z), H (Function.update φ q (2 * Real.pi - φ q)) = H φ)
    (hH_bd : ∃ C_H : ℝ, ∀ φ, H φ ≤ C_H) :
    let P_all : Finset ℕ := S_low ∪ P_Z
    let a_low_ext : ℕ → ℝ := fun p => if p ∈ S_low then a_low p else 0
    E_rand P_all (fun θ =>
        (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 *
          (c0 + (steinhausSinPoly P_all b θ) ^ 2) *
          H (fun q => θ ⟨q.1, Finset.mem_union_right S_low q.2⟩)) ≤
      (c0 + ∑ p ∈ P_all, (b p) ^ 2 / (p : ℝ)) * Real.exp (2 * shellVar S_low a_low) * E_rand P_Z H := by
  intro P_all a_low_ext
  obtain ⟨C_H, hCH⟩ := hH_bd
  set M_low : ℝ := ∑ p ∈ S_low, |a_low p| / Real.sqrt (p : ℝ)
  set M_b : ℝ := ∑ p ∈ P_all, |b p| / Real.sqrt (p : ℝ)
  have hlow_θ_eq : ∀ θ : P_all → ℝ,
      steinhausShellPoly S_low a_low (fun p => θ ⟨p.1, Finset.mem_union_left P_Z p.2⟩) =
      steinhausShellPoly P_all a_low_ext θ := fun θ => by
    unfold steinhausShellPoly
    rw [show ∑ p : P_all, a_low_ext p.1 / Real.sqrt (p.1 : ℝ) * Real.cos (θ p) =
        ∑ p ∈ P_all, if hp : p ∈ P_all then a_low_ext p / Real.sqrt (p : ℝ) * Real.cos (θ ⟨p, hp⟩) else 0 by
      rw [← Finset.sum_coe_sort P_all]; exact Finset.sum_congr rfl fun p _ => by simp [p.2]]
    dsimp only [P_all]; rw [Finset.sum_union hdisj]
    have h1 : ∑ p ∈ S_low, (if hp : p ∈ S_low ∪ P_Z then a_low_ext p / Real.sqrt (p : ℝ) * Real.cos (θ ⟨p, hp⟩) else 0) =
        ∑ p : S_low, a_low p.1 / Real.sqrt (p.1 : ℝ) * Real.cos (θ ⟨p.1, Finset.mem_union_left P_Z p.2⟩) := by
      rw [← Finset.sum_coe_sort S_low]; exact Finset.sum_congr rfl fun p _ => by simp [a_low_ext, p.2, Finset.mem_union_left P_Z p.2]
    have h2 : ∑ p ∈ P_Z, (if hp : p ∈ S_low ∪ P_Z then a_low_ext p / Real.sqrt (p : ℝ) * Real.cos (θ ⟨p, hp⟩) else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [a_low_ext, Finset.disjoint_right.mp hdisj hp]
    rw [h1, h2, add_zero]
  have hA_low_bd : ∀ u : S_low → ℝ, (realTruncExp R_low (steinhausShellPoly S_low a_low u)) ^ 2 ≤
      (∑ n ∈ Finset.range (R_low + 1), M_low ^ n / (Nat.factorial n : ℝ)) ^ 2 := fun u => by
    have hb : |steinhausShellPoly S_low a_low u| ≤ M_low := (Finset.abs_sum_le_sum_abs _ _).trans (by
      rw [show M_low = ∑ p : S_low, |a_low p.1| / Real.sqrt (p.1 : ℝ) from (Finset.sum_coe_sort S_low _).symm]
      exact Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _))
    rw [← sq_abs]; unfold realTruncExp
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => by
      rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb n) (Nat.cast_nonneg (α := ℝ) n.factorial))) 2
  have hB_bound : ∀ θ : P_all → ℝ, |steinhausSinPoly P_all b θ| ≤ M_b := fun θ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      rw [show M_b = ∑ p : P_all, |b p.1| / Real.sqrt (p.1 : ℝ) from (Finset.sum_coe_sort P_all _).symm]
      exact Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.abs_sin_le_one _))
  let F : (P_all → ℝ) → ℝ := fun θ =>
    (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 *
      H (fun q => θ ⟨q.1, Finset.mem_union_right S_low q.2⟩)
  have hA_low_int : Integrable (fun u : S_low → ℝ => (realTruncExp R_low (steinhausShellPoly S_low a_low u)) ^ 2)
      (steinhausMeasure S_low) := by
    have hcont : Continuous (fun u : S_low → ℝ => (realTruncExp R_low (steinhausShellPoly S_low a_low u)) ^ 2) :=
      (continuous_sum_finset (Finset.range (R_low + 1)) fun n _ => ((continuous_sum_univ fun p : S_low =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_apply p))).pow n).div_const _).pow 2
    exact Integrable.of_bound hcont.aestronglyMeasurable
      ((∑ n ∈ Finset.range (R_low + 1), M_low ^ n / (Nat.factorial n : ℝ)) ^ 2)
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hA_low_bd u)
  have hF_meas : AEStronglyMeasurable F (steinhausMeasure P_all) := by
    have hproj : MeasurePreserving (fun θ : P_all → ℝ => fun q : P_Z => θ ⟨q.1, Finset.mem_union_right S_low q.2⟩)
        (steinhausMeasure P_all) (steinhausMeasure P_Z) := by
      have hm : Measurable (fun θ : P_all → ℝ => fun q : P_Z => θ ⟨q.1, Finset.mem_union_right S_low q.2⟩) :=
        measurable_pi_iff.mpr fun q => measurable_pi_apply _
      refine ⟨hm, ?_⟩; symm; unfold steinhausMeasure
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
      have hpre : (fun θ : P_all → ℝ => fun q : P_Z => θ ⟨q.1, Finset.mem_union_right S_low q.2⟩) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun x : P_all => if hx : x.1 ∈ P_Z then s ⟨x.1, hx⟩ else Set.univ) := by
        ext θ; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro h x; by_cases hx : x.1 ∈ P_Z
          · simpa [hx] using h ⟨x.1, hx⟩
          · simp [hx]
        · intro h q; simpa [q.2] using h ⟨q.1, Finset.mem_union_right S_low q.2⟩
      rw [hpre, Measure.pi_pi]
      have h1 := Finset.prod_union hdisj (f := fun n =>
        if h : n ∈ P_all then steinhausPhaseMeasure (if hx : n ∈ P_Z then s ⟨n, hx⟩ else Set.univ) else 1)
      have hl : ∏ n ∈ S_low, (if h : n ∈ P_all then steinhausPhaseMeasure (if hx : n ∈ P_Z then s ⟨n, hx⟩ else Set.univ) else 1) = 1 :=
        Finset.prod_eq_one fun n hn => by simp [P_all, Finset.disjoint_left.mp hdisj hn]
      have hr : ∏ n ∈ P_Z, (if h : n ∈ P_all then steinhausPhaseMeasure (if hx : n ∈ P_Z then s ⟨n, hx⟩ else Set.univ) else 1) =
          ∏ q : P_Z, steinhausPhaseMeasure (s q) := by
        rw [← Finset.prod_coe_sort P_Z]
        exact Finset.prod_congr rfl fun q _ => by simp [P_all, q.2]
      have hall : ∏ n ∈ P_all, (if h : n ∈ P_all then steinhausPhaseMeasure (if hx : n ∈ P_Z then s ⟨n, hx⟩ else Set.univ) else 1) =
          ∏ x : P_all, steinhausPhaseMeasure (if hx : x.1 ∈ P_Z then s ⟨x.1, hx⟩ else Set.univ) := by
        rw [← Finset.prod_coe_sort P_all]; exact Finset.prod_congr rfl fun x _ => by simp [x.2]
      rw [← hall, h1, hl, one_mul, hr]
    have hcontA : Continuous (fun θ : P_all → ℝ => (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2) :=
      (continuous_sum_finset (Finset.range (R_low + 1)) fun n _ => ((continuous_sum_univ fun p : P_all =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_apply p))).pow n).div_const _).pow 2
    exact hcontA.aestronglyMeasurable.mul
      (hH_int.aestronglyMeasurable.comp_measurePreserving hproj)
  have hF_int : Integrable F (steinhausMeasure P_all) :=
    Integrable.of_bound hF_meas
      ((∑ n ∈ Finset.range (R_low + 1), M_low ^ n / (Nat.factorial n : ℝ)) ^ 2 * max 0 C_H)
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hH_nn _))]
        exact mul_le_mul (by rw [← hlow_θ_eq θ]; exact hA_low_bd _) ((hCH _).trans (le_max_right _ _)) (hH_nn _) (sq_nonneg _))
  have hF_even : ∀ (θ : P_all → ℝ) (p : P_all), F (Function.update θ p (2 * Real.pi - θ p)) = F θ := fun θ p => by
    dsimp only [F]
    refine congrArg₂ (· * ·) (congrArg (fun x => (realTruncExp R_low x) ^ 2) ?_) ?_
    · unfold steinhausShellPoly
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hqp : q = p
      · subst hqp; rw [Function.update_self, Real.cos_two_pi_sub]
      · rw [Function.update_of_ne hqp]
    · by_cases hpZ : p.1 ∈ P_Z
      · have heq : (fun q : P_Z => Function.update θ p (2 * Real.pi - θ p) ⟨q.1, Finset.mem_union_right S_low q.2⟩) =
            Function.update (fun q : P_Z => θ ⟨q.1, Finset.mem_union_right S_low q.2⟩) ⟨p.1, hpZ⟩ (2 * Real.pi - θ p) := by
          ext q; by_cases hq : q.1 = p.1
          · have h1 : (⟨q.1, Finset.mem_union_right S_low q.2⟩ : P_all) = p := Subtype.ext hq
            have h2 : q = ⟨p.1, hpZ⟩ := Subtype.ext hq
            rw [h1, h2, Function.update_self, Function.update_self]
          · have h1 : (⟨q.1, Finset.mem_union_right S_low q.2⟩ : P_all) ≠ p := fun h => hq (congrArg Subtype.val h)
            have h2 : q ≠ ⟨p.1, hpZ⟩ := fun h => hq (congrArg Subtype.val h)
            rw [Function.update_of_ne h1, Function.update_of_ne h2]
        rw [heq]; exact hH_even _ ⟨p.1, hpZ⟩
      · congr 1; ext q
        have hne : (⟨q.1, Finset.mem_union_right S_low q.2⟩ : P_all) ≠ p := fun h => hpZ (by rw [← congrArg Subtype.val h]; exact q.2)
        rw [Function.update_of_ne hne]
  have hpar := steinhaus_cos_fn_mul_sin_poly_sq_le P_all (fun p => b p / Real.sqrt (p : ℝ))
    hF_int (fun _ => mul_nonneg (sq_nonneg _) (hH_nn _)) hF_even
  have hVb_eq : ∑ p ∈ P_all, (b p / Real.sqrt (p : ℝ)) ^ 2 = ∑ p ∈ P_all, (b p) ^ 2 / (p : ℝ) :=
    Finset.sum_congr rfl fun p _ => by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [hVb_eq] at hpar
  have hF_indep : E_rand P_all F =
      E_rand S_low (fun u => (realTruncExp R_low (steinhausShellPoly S_low a_low u)) ^ 2) * E_rand P_Z H := by
    have hrew : E_rand P_all F = E_rand (S_low ∪ P_Z) (fun θ => (realTruncExp R_low (steinhausShellPoly S_low a_low
        (fun p => θ ⟨p.1, Finset.mem_union_left P_Z p.2⟩))) ^ 2 *
        H (fun q => θ ⟨q.1, Finset.mem_union_right S_low q.2⟩)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun θ => by dsimp only [F]; rw [hlow_θ_eq θ])
    rw [hrew]
    exact E_rand_union_mul_eq (P₁ := S_low) (P₂ := P_Z)
      (f := fun u => (realTruncExp R_low (steinhausShellPoly S_low a_low u)) ^ 2) (g := H)
      hdisj hA_low_int hH_int
  have hsplit : E_rand P_all (fun θ =>
        (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 *
          (c0 + (steinhausSinPoly P_all b θ) ^ 2) *
          H (fun q => θ ⟨q.1, Finset.mem_union_right S_low q.2⟩)) =
      c0 * E_rand P_all F + E_rand P_all (fun θ => F θ * (steinhausSinPoly P_all b θ) ^ 2) := by
    unfold E_rand
    have h1 : ∀ θ, (realTruncExp R_low (steinhausShellPoly P_all a_low_ext θ)) ^ 2 *
          (c0 + (steinhausSinPoly P_all b θ) ^ 2) * H (fun q => θ ⟨q.1, Finset.mem_union_right S_low q.2⟩) =
        c0 * F θ + F θ * (steinhausSinPoly P_all b θ) ^ 2 := fun θ => by dsimp only [F]; ring
    simp_rw [h1]
    have hint2 : Integrable (fun θ => F θ * (steinhausSinPoly P_all b θ) ^ 2) (steinhausMeasure P_all) := by
      have hsin_c : Continuous (fun θ : P_all → ℝ => (steinhausSinPoly P_all b θ) ^ 2) :=
        (continuous_sum_univ fun p : P_all => continuous_const.mul (Real.continuous_sin.comp (continuous_apply p))).pow 2
      refine (hF_int.const_mul (M_b ^ 2)).mono' (hF_meas.mul hsin_c.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hH_nn _)) (sq_nonneg _)), mul_comm (M_b ^ 2)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hB_bound θ) 2; rw [sq_abs] at hsq
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg _) (hH_nn _))
    rw [integral_add (hF_int.const_mul c0) hint2, integral_const_mul]
  rw [hsplit]
  have hA_le := steinhaus_realTruncExp_sq_le S_low a_low R_low
  have hEH_nn : 0 ≤ E_rand P_Z H := integral_nonneg hH_nn
  have hVb_nn : 0 ≤ ∑ p ∈ P_all, (b p) ^ 2 / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hEF_le : E_rand P_all F ≤ Real.exp (2 * shellVar S_low a_low) * E_rand P_Z H := by
    rw [hF_indep]; exact mul_le_mul_of_nonneg_right hA_le hEH_nn
  have hpar' : E_rand P_all (fun θ => F θ * (steinhausSinPoly P_all b θ) ^ 2) ≤
      (∑ p ∈ P_all, (b p) ^ 2 / (p : ℝ)) * E_rand P_all F := hpar
  nlinarith

set_option maxHeartbeats 800000 in
/-- Uniform pointwise upper bound and continuity/measurability for `gaussianSmoothed σ g`. -/
theorem gaussianSmoothed_bound_and_measurable {K : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : (Fin K → ℝ) → ℝ} (hg_nn : ∀ u, 0 ≤ g u) (hg_int : Integrable g volume) :
    (∀ x : Fin K → ℝ, gaussianSmoothed σ g x ≤ (∫ u : Fin K → ℝ, g u) / (Real.sqrt (2 * Real.pi) * σ) ^ K) ∧
    Continuous (gaussianSmoothed σ g) := by
  set L1 : ℝ := ∫ u : Fin K → ℝ, g u
  have hg1 := gauss_prod_integral_w (K := K) (c := σ ^ 2 / 2) (by positivity)
  have hgh : ∀ ξ : Fin K → ℝ, ‖(∫ u, ((g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I))))‖ ≤ L1 := fun ξ => by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nn u),
      show -(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I) = ((-(∑ r : Fin K, ξ r * u r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hgm : AEStronglyMeasurable (fun ξ : Fin K → ℝ =>
      ∫ u, (g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I))) volume := aesm_ghat_w hg_int
  have hgauss_c : Continuous (fun ξ : Fin K → ℝ => ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) :=
    continuous_gauss_c_w σ
  have hcexp_x : ∀ x : Fin K → ℝ, Continuous (fun ξ : Fin K → ℝ =>
      Complex.exp (((∑ r : Fin K, ξ r * x r : ℝ) : ℂ) * Complex.I)) := fun x =>
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_sum_univ fun r : Fin K =>
      (continuous_apply r).mul continuous_const)).mul continuous_const)
  refine ⟨fun x => ?_, ?_⟩
  · rw [gaussianSmoothed_fourier_eq hσ hg_int x]
    refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hint_n : ‖∫ ξ : Fin K → ℝ, Complex.exp (((∑ r : Fin K, ξ r * x r : ℝ) : ℂ) * Complex.I) *
          (∫ u, (g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I))) *
          ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖ ≤ L1 * (Real.sqrt (2 * Real.pi) / σ) ^ K := by
      calc ‖∫ ξ : Fin K → ℝ, Complex.exp (((∑ r : Fin K, ξ r * x r : ℝ) : ℂ) * Complex.I) *
              (∫ u, (g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I))) *
              ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖
          ≤ ∫ ξ : Fin K → ℝ, ‖Complex.exp (((∑ r : Fin K, ξ r * x r : ℝ) : ℂ) * Complex.I) *
              (∫ u, (g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I))) *
              ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ξ : Fin K → ℝ, L1 * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) := by
              refine integral_mono ?_ (hg1.1.const_mul L1) (fun ξ => ?_)
              · refine ((hg1.1.const_mul L1).mono' (((hcexp_x x).aestronglyMeasurable.mul hgm).mul hgauss_c.aestronglyMeasurable)
                  (Filter.Eventually.of_forall fun ξ => by
                    dsimp only [Pi.mul_apply]; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
                      Real.norm_of_nonneg (Real.exp_pos _).le]; exact mul_le_mul_of_nonneg_right (hgh ξ) (Real.exp_pos _).le)).norm
              · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
                exact mul_le_mul_of_nonneg_right (hgh ξ) (Real.exp_pos _).le
        _ = L1 * (Real.sqrt (2 * Real.pi) / σ) ^ K := by
              rw [integral_const_mul, hg1.2]; congr 2
              rw [show Real.pi / (σ ^ 2 / 2) = (2 * Real.pi) / σ ^ 2 by ring, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
    calc (1 / (2 * Real.pi)) ^ K * ‖∫ ξ : Fin K → ℝ, Complex.exp (((∑ r : Fin K, ξ r * x r : ℝ) : ℂ) * Complex.I) *
            (∫ u, (g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I))) *
            ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)‖
        ≤ (1 / (2 * Real.pi)) ^ K * (L1 * (Real.sqrt (2 * Real.pi) / σ) ^ K) := mul_le_mul_of_nonneg_left hint_n (by positivity)
      _ = L1 / (Real.sqrt (2 * Real.pi) * σ) ^ K := by
          rw [← mul_assoc, mul_comm ((1 / (2 * Real.pi)) ^ K) L1, mul_assoc, ← mul_pow,
            show L1 / (Real.sqrt (2 * Real.pi) * σ) ^ K = L1 * ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ K by rw [div_eq_mul_inv, inv_pow]]
          congr 2; have hrt : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
          field_simp [hσ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']; linarith
  · have heq : gaussianSmoothed σ g = fun x => Complex.re ((((1 / (2 * Real.pi) : ℝ) ^ K : ℂ)) *
        ∫ ξ : Fin K → ℝ, Complex.exp (((∑ r : Fin K, ξ r * x r : ℝ) : ℂ) * Complex.I) *
          (∫ u, (g u : ℂ) * Complex.exp (-(((∑ r : Fin K, ξ r * u r : ℝ) : ℂ) * Complex.I))) *
          ((Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)) : ℝ) : ℂ)) := funext fun x => gaussianSmoothed_fourier_eq hσ hg_int x
    rw [heq]; refine Complex.continuous_re.comp (continuous_const.mul ?_)
    refine continuous_of_dominated (bound := fun ξ => L1 * Real.exp (-(σ ^ 2 / 2 * ∑ r : Fin K, (ξ r) ^ 2)))
      (fun x => ((hcexp_x x).aestronglyMeasurable.mul hgm).mul hgauss_c.aestronglyMeasurable)
      (fun _ => Filter.Eventually.of_forall fun ξ => by
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hgh ξ) (Real.exp_pos _).le) (hg1.1.const_mul L1)
      (Filter.Eventually.of_forall fun ξ => by
        have hc : Continuous (fun x : Fin K → ℝ => Complex.exp (((∑ r : Fin K, ξ r * x r : ℝ) : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_sum_univ fun r : Fin K =>
            continuous_const.mul (continuous_apply r))).mul continuous_const)
        exact (hc.mul continuous_const).mul continuous_const)
end

/-- Concrete non-vacuity witness for `WeightedMVFourier`: exercises `norm_cexp_I_sub_taylor_w` at `N = 2, x = 1`. -/
example : ‖Complex.exp ((1 : ℂ) * Complex.I) -
    ∑ m ∈ Finset.range 2, ((1 : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)‖ ≤ 1 / 2 := by
  simpa using norm_cexp_I_sub_taylor_w 2 1

end BallotBessel.OmniSqrt2
