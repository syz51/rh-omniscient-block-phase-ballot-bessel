/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.GallagherMVMoments
import BallotBessel.OmniSqrt2.SteinhausEvenMoments
import BallotBessel.OmniSqrt2.SteinhausCFCompare
import BallotBessel.ProbEngine.GaussianWalkCore
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Multivariate MV-to-Gaussian Characteristic Function Comparison

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Proves `mv_shell_charfun_vs_gaussian`, a quantitative multivariate characteristic-function comparison
between the continuous `[T, 2T]` prime-shell process `Z_t r = primeShellPoly (S r) a t` across
disjoint prime shells `S : Fin K → Finset ℕ` and the product Gaussian `∏_r N(0, shellVar (S r) a)`,
matching moments up to degree `2 q` via `mv_poly_moment_match_steinhaus`, bounding the `2 q`-th
Taylor tail via `steinhaus_even_moment_le_gaussian`, and bridging Steinhaus to Gaussian via
`steinhaus_cf_vs_gaussian` (feeding `MVGaussianTransfer.mv_gaussian_smoothed_transfer`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Complex Real Finset MeasureTheory Set Filter ProbabilityTheory
open MultiscaleBulk.Bulk
open BallotBessel.ProbEngine (halfGauss stdWalkMeasure)
open MicroWindow.SeamC (steinhausPhaseMeasure steinhausMeasure E_rand)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Exact 1D Complex Exponential Taylor Remainder -/

private lemma norm_cexp_I_sub_taylor_le (N : ℕ) :
    ∀ x : ℝ,
      ‖Complex.exp ((x : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range N, ((x : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)‖ ≤
      |x| ^ N / (Nat.factorial N : ℝ) := by
  induction N with
  | zero =>
    intro x
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, Complex.norm_exp_ofReal_mul_I, le_rfl]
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
            (∑ m ∈ Finset.range n,
              Complex.I * (((t : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))) t := by
          refine HasDerivAt.fun_sum fun m _ => ?_
          have hl : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I t := by
            simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
          have hp := hl.pow (m + 1)
          have hd := hp.div_const (Nat.factorial (m + 1) : ℂ)
          refine hd.congr_deriv ?_
          have hfac : (Nat.factorial (m + 1) : ℂ) = ((m + 1 : ℕ) : ℂ) * (Nat.factorial m : ℂ) := by
            exact_mod_cast Nat.factorial_succ m
          have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          rw [Nat.add_sub_cancel, hfac]; field_simp [hm1]
        simpa [Finset.mul_sum] using hsum.const_add (1 : ℂ)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hR0 : R (n + 1) 0 = 0 := by
      dsimp only [R]; rw [Finset.sum_range_succ']; simp
    have hcont : Continuous (fun t : ℝ => Complex.I * R n t) := by
      dsimp only [R]; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun t _ => hderiv t) (hcont.intervalIntegrable 0 x)
    rw [hR0, sub_zero] at hftc
    change ‖R (n + 1) x‖ ≤ |x| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)
    rw [← hftc]
    have hpow_int : ∀ y : ℝ, ∫ t in (0 : ℝ)..y, t ^ n / (Nat.factorial n : ℝ) =
        y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := fun y => by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
        div_div]
      congr 1; exact_mod_cast (Nat.factorial_succ n).symm
    rcases le_total 0 x with hx | hx
    · calc ‖∫ t in (0 : ℝ)..x, Complex.I * R n t‖
          ≤ ∫ t in (0 : ℝ)..x, ‖Complex.I * R n t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx
        _ ≤ ∫ t in (0 : ℝ)..x, t ^ n / (Nat.factorial n : ℝ) := by
            refine intervalIntegral.integral_mono_on hx (hcont.norm.intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht => ?_
            rw [norm_mul, Complex.norm_I, one_mul]
            simpa [abs_of_nonneg ht.1] using ih t
        _ = |x| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by rw [abs_of_nonneg hx]; exact hpow_int x
    · rw [intervalIntegral.integral_symm x 0, norm_neg]
      calc ‖∫ t in x..(0 : ℝ), Complex.I * R n t‖
          ≤ ∫ t in x..(0 : ℝ), ‖Complex.I * R n t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx
        _ ≤ ∫ t in x..(0 : ℝ), (-t) ^ n / (Nat.factorial n : ℝ) := by
            refine intervalIntegral.integral_mono_on hx (hcont.norm.intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht => ?_
            rw [norm_mul, Complex.norm_I, one_mul]
            simpa [abs_of_nonpos ht.2] using ih t
        _ = ∫ t in (0 : ℝ)..(-x), t ^ n / (Nat.factorial n : ℝ) := by
            have hsub := intervalIntegral.integral_comp_neg (f := fun u : ℝ => u ^ n / (Nat.factorial n : ℝ))
              (a := x) (b := 0)
            simpa using hsub
        _ = |x| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by rw [abs_of_nonpos hx]; exact hpow_int (-x)

/-! ## 2. Multivariate Characteristic-Function Comparison (MV + Steinhaus + CF) -/

/-- **Multivariate Prime-Shell Characteristic Function vs. Product Gaussian (`mv_shell_charfun_vs_gaussian`):**
Combines `mv_poly_moment_match_steinhaus` (exact diagonal matching up to degree `2 q`),
`steinhaus_even_moment_le_gaussian` (sub-Gaussian `2 q`-th Taylor tail), and `steinhaus_cf_vs_gaussian`
(Steinhaus-to-Gaussian CF gap) across disjoint prime shells `S : Fin K → Finset ℕ`. -/
theorem mv_shell_charfun_vs_gaussian {K B q : ℕ} (hB : 1 ≤ B) (_hq : 1 ≤ q)
    (S : Fin K → Finset ℕ) (hS_pr : ∀ r : Fin K, ∀ p ∈ S r, Nat.Prime p)
    (hS_le : ∀ r : Fin K, ∀ p ∈ S r, p ≤ B)
    (hS_disj : Pairwise fun r₁ r₂ : Fin K => Disjoint (S r₁) (S r₂))
    (a : ℕ → ℝ) {T : ℝ} (hT : 0 < T) (ξ : Fin K → ℝ) :
    ‖((1 / (T : ℂ)) * ∫ t in T..(2 * T),
        Complex.exp (((∑ r : Fin K, ξ r * primeShellPoly (S r) a t : ℝ) : ℂ) * Complex.I)) -
      ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin K, shellVar (S r) a * (ξ r) ^ 2)) : ℝ) : ℂ)‖ ≤
    (2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) *
      Real.exp (∑ r : Fin K, |ξ r| * ∑ p ∈ S r, |a p| / Real.sqrt (p : ℝ)) +
    (2 / (Nat.factorial q : ℝ)) *
      ((1 / 2 : ℝ) * ∑ r : Fin K, shellVar (S r) a * (ξ r) ^ 2) ^ q +
    ∑ r : Fin K, (ξ r) ^ 4 * ∑ p ∈ S r, (a p) ^ 4 / ((p : ℝ) ^ 2) := by
  set P : Finset ℕ := Finset.univ.biUnion S
  have hP_pr : ∀ p ∈ P, Nat.Prime p := by
    intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨r, _, hpr⟩; exact hS_pr r p hpr
  have hP_le : ∀ p ∈ P, p ≤ B := by
    intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨r, _, hpr⟩; exact hS_le r p hpr
  let w : ℕ → ℝ := fun p => if h : ∃ r : Fin K, p ∈ S r then ξ (Classical.choose h) * a p else 0
  have hw_on : ∀ r : Fin K, ∀ p ∈ S r, w p = ξ r * a p := fun r p hpr => by
    have hex : ∃ r' : Fin K, p ∈ S r' := ⟨r, hpr⟩
    dsimp only [w]; simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (hS_disj hne) (Classical.choose_spec hex) hpr
    rw [hch]
  have hpoly_eq : ∀ t : ℝ, ∑ r : Fin K, ξ r * primeShellPoly (S r) a t = primeShellPoly P w t := fun t => by
    unfold primeShellPoly
    rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hS_disj hne)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hpr => ?_
    rw [hw_on r p hpr]; ring
  have hvar_eq : (1 / 4 : ℝ) * ∑ p ∈ P, (w p / Real.sqrt (p : ℝ)) ^ 2 =
      (1 / 2 : ℝ) * ∑ r : Fin K, shellVar (S r) a * (ξ r) ^ 2 := by
    unfold shellVar
    rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hS_disj hne)]
    have hinner : ∀ r : Fin K, ∑ p ∈ S r, (w p / Real.sqrt (p : ℝ)) ^ 2 =
        (ξ r) ^ 2 * ∑ p ∈ S r, (a p) ^ 2 / (p : ℝ) := fun r => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hpr => ?_
      rw [hw_on r p hpr, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
    simp_rw [hinner]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hL1_eq : ∑ p ∈ P, |w p| / Real.sqrt (p : ℝ) =
      ∑ r : Fin K, |ξ r| * ∑ p ∈ S r, |a p| / Real.sqrt (p : ℝ) := by
    rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hS_disj hne)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hpr => ?_
    rw [hw_on r p hpr, abs_mul, mul_div_assoc]
  have hL4_eq : ∑ p ∈ P, (w p / Real.sqrt (p : ℝ)) ^ 4 =
      ∑ r : Fin K, (ξ r) ^ 4 * ∑ p ∈ S r, (a p) ^ 4 / ((p : ℝ) ^ 2) := by
    rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hS_disj hne)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hpr => ?_
    rw [hw_on r p hpr, div_pow, mul_pow]
    have hp4 : (Real.sqrt (p : ℝ)) ^ 4 = (p : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
    rw [hp4]; ring
  set L₁ : ℝ := ∑ p ∈ P, |w p| / Real.sqrt (p : ℝ)
  set V : ℝ := (1 / 2 : ℝ) * ∑ r : Fin K, shellVar (S r) a * (ξ r) ^ 2
  have hV_nn : 0 ≤ V := mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ =>
    mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)) (sq_nonneg _))
  have hL1_nn : 0 ≤ L₁ := Finset.sum_nonneg fun _ _ => by positivity
  simp_rw [hpoly_eq]
  -- Triangle split via Steinhaus CF `E_rand P (exp (i steinhausShellPoly P w θ))`
  set cf_t : ℂ := (1 / (T : ℂ)) * ∫ t in T..(2 * T), Complex.exp (((primeShellPoly P w t : ℝ) : ℂ) * Complex.I)
  set cf_s : ℂ := E_rand P (fun θ => Complex.exp (((steinhausShellPoly P w θ : ℝ) : ℂ) * Complex.I))
  set cf_g : ℂ := ((Real.exp (-V) : ℝ) : ℂ)
  have hcf_sg : ‖cf_s - cf_g‖ ≤ ∑ p ∈ P, (w p / Real.sqrt (p : ℝ)) ^ 4 := by
    have h := steinhaus_cf_vs_gaussian P (fun p => w p / Real.sqrt (p : ℝ))
    have heq1 : (fun θ : P → ℝ => Complex.exp (((∑ p : P, (w p.1 / Real.sqrt (p.1 : ℝ)) * Real.cos (θ p) : ℝ) : ℂ) * Complex.I)) =
        fun θ => Complex.exp (((steinhausShellPoly P w θ : ℝ) : ℂ) * Complex.I) := rfl
    rw [heq1, hvar_eq] at h; exact h
  -- Compare `cf_t` and `cf_s` via degree-`2 q` Taylor expansion + `mv_poly_moment_match_steinhaus`
  set tay_t : ℂ := ∑ m ∈ Finset.range (2 * q),
    (Complex.I ^ m / (Nat.factorial m : ℂ)) *
      (((1 / T) * ∫ t in T..(2 * T), (primeShellPoly P w t) ^ m : ℝ) : ℂ)
  set tay_s : ℂ := ∑ m ∈ Finset.range (2 * q),
    (Complex.I ^ m / (Nat.factorial m : ℂ)) *
      ((E_rand P (fun θ => (steinhausShellPoly P w θ) ^ m) : ℝ) : ℂ)
  have hcont_p : Continuous (fun t : ℝ => primeShellPoly P w t) := by unfold primeShellPoly; fun_prop
  have htay_t_bd : ‖cf_t - tay_t‖ ≤
      ((1 / T) * ∫ t in T..(2 * T), (primeShellPoly P w t) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) := by
    have hrew : cf_t - tay_t = (1 / (T : ℂ)) * ∫ t in T..(2 * T),
        (Complex.exp (((primeShellPoly P w t : ℝ) : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range (2 * q), (((primeShellPoly P w t : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)) := by
      have hsum_int : ∫ t in T..(2 * T),
            ∑ m ∈ Finset.range (2 * q), (((primeShellPoly P w t : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ) =
          ∑ m ∈ Finset.range (2 * q), (Complex.I ^ m / (Nat.factorial m : ℂ)) *
            (((∫ t in T..(2 * T), (primeShellPoly P w t) ^ m : ℝ) : ℂ)) := by
        rw [intervalIntegral.integral_finsetSum]
        swap
        · intro m _; exact (by fun_prop : Continuous fun t : ℝ => (((primeShellPoly P w t : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)).intervalIntegrable _ _
        refine Finset.sum_congr rfl fun m _ => ?_
        have hrew_m : (fun t : ℝ => (((primeShellPoly P w t : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)) =
            fun t : ℝ => (Complex.I ^ m / (Nat.factorial m : ℂ)) * (((primeShellPoly P w t) ^ m : ℝ) : ℂ) := by
          ext t; rw [mul_pow, Complex.ofReal_pow]; ring
        rw [hrew_m, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), hsum_int, mul_sub]
      dsimp only [cf_t, tay_t]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      push_cast; ring
    rw [hrew, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hT.le]
    calc (1 / T) * ‖∫ t in T..(2 * T), _‖
        ≤ (1 / T) * ∫ t in T..(2 * T), ‖Complex.exp (((primeShellPoly P w t : ℝ) : ℂ) * Complex.I) -
            ∑ m ∈ Finset.range (2 * q), (((primeShellPoly P w t : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by linarith)) (by positivity)
      _ ≤ (1 / T) * ∫ t in T..(2 * T), (primeShellPoly P w t) ^ (2 * q) / (Nat.factorial (2 * q) : ℝ) := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
            ((by fun_prop : Continuous _).norm.intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_) (by positivity)
          have h := norm_cexp_I_sub_taylor_le (2 * q) (primeShellPoly P w t)
          rwa [pow_mul, sq_abs, ← pow_mul] at h
      _ = ((1 / T) * ∫ t in T..(2 * T), (primeShellPoly P w t) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) := by
          rw [intervalIntegral.integral_div]; ring
  have htay_s_bd : ‖cf_s - tay_s‖ ≤
      E_rand P (fun θ => (steinhausShellPoly P w θ) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) := by
    have hcont_s : Continuous (fun θ : P → ℝ => steinhausShellPoly P w θ) := by unfold steinhausShellPoly; fun_prop
    have hint_m : ∀ m : ℕ, Integrable (fun θ : P → ℝ => (((steinhausShellPoly P w θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))
        (steinhausMeasure P) := fun m => by
      have hc : Continuous (fun θ : P → ℝ => (((steinhausShellPoly P w θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)) := by fun_prop
      have hbd : ∀ θ : P → ℝ, ‖(((steinhausShellPoly P w θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)‖ ≤
          L₁ ^ m / (Nat.factorial m : ℝ) := fun θ => by
        rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          Complex.norm_natCast]
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ m) (Nat.cast_nonneg _)
        unfold steinhausShellPoly
        calc |∑ p : P, (w p.1 / Real.sqrt (p.1 : ℝ)) * Real.cos (θ p)|
            ≤ ∑ p : P, |(w p.1 / Real.sqrt (p.1 : ℝ)) * Real.cos (θ p)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p : P, |w p.1| / Real.sqrt (p.1 : ℝ) := Finset.sum_le_sum fun p _ => by
              rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
          _ = L₁ := Finset.sum_attach P (fun p => |w p| / Real.sqrt (p : ℝ))
      exact (integrable_const (L₁ ^ m / (Nat.factorial m : ℝ))).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
    have hint_exp : Integrable (fun θ : P → ℝ => Complex.exp (((steinhausShellPoly P w θ : ℝ) : ℂ) * Complex.I))
        (steinhausMeasure P) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => by rw [Complex.norm_exp_ofReal_mul_I])
    have hrew : cf_s - tay_s = E_rand P (fun θ =>
        Complex.exp (((steinhausShellPoly P w θ : ℝ) : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range (2 * q), (((steinhausShellPoly P w θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)) := by
      unfold E_rand at *
      rw [integral_sub hint_exp (MeasureTheory.integrable_finsetSum _ fun m _ => hint_m m),
        MeasureTheory.integral_finsetSum _ fun m _ => hint_m m]
      dsimp only [cf_s, tay_s]; unfold E_rand; congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have hrew_m : (fun θ : P → ℝ => (((steinhausShellPoly P w θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)) =
          fun θ : P → ℝ => (Complex.I ^ m / (Nat.factorial m : ℂ)) * (((steinhausShellPoly P w θ) ^ m : ℝ) : ℂ) := by
        ext θ; rw [mul_pow, Complex.ofReal_pow]; ring
      rw [hrew_m, integral_const_mul]; congr 1
      have hint_rm : Integrable (fun θ : P → ℝ => (steinhausShellPoly P w θ) ^ m) (steinhausMeasure P) :=
        (integrable_const (L₁ ^ m)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun θ => by
            rw [Real.norm_eq_abs, abs_pow]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
            unfold steinhausShellPoly
            calc |∑ p : P, (w p.1 / Real.sqrt (p.1 : ℝ)) * Real.cos (θ p)|
                ≤ ∑ p : P, |w p.1| / Real.sqrt (p.1 : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun p _ => by
                    rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
                    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
              _ = L₁ := Finset.sum_attach P (fun p => |w p| / Real.sqrt (p : ℝ)))
      exact (Complex.ofRealCLM.integral_comp_comm hint_rm).symm
    rw [hrew]
    unfold E_rand
    have hint_2q : Integrable (fun θ : P → ℝ => (steinhausShellPoly P w θ) ^ (2 * q) / (Nat.factorial (2 * q) : ℝ))
        (steinhausMeasure P) := by
      have hc : Continuous (fun θ : P → ℝ => (steinhausShellPoly P w θ) ^ (2 * q) / (Nat.factorial (2 * q) : ℝ)) := by fun_prop
      exact (integrable_const (L₁ ^ (2 * q) / (Nat.factorial (2 * q) : ℝ))).mono' hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (a := (Nat.factorial (2 * q) : ℝ)) (Nat.cast_nonneg _)]
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (Nat.cast_nonneg _)
          unfold steinhausShellPoly
          calc |∑ p : P, (w p.1 / Real.sqrt (p.1 : ℝ)) * Real.cos (θ p)|
              ≤ ∑ p : P, |w p.1| / Real.sqrt (p.1 : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun p _ => by
                  rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
                  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
            _ = L₁ := Finset.sum_attach P (fun p => |w p| / Real.sqrt (p : ℝ)))
    calc ‖∫ θ, _ ∂(steinhausMeasure P)‖
        ≤ ∫ θ, ‖Complex.exp (((steinhausShellPoly P w θ : ℝ) : ℂ) * Complex.I) -
            ∑ m ∈ Finset.range (2 * q), (((steinhausShellPoly P w θ : ℝ) : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)‖
          ∂(steinhausMeasure P) := norm_integral_le_integral_norm _
      _ ≤ ∫ θ, (steinhausShellPoly P w θ) ^ (2 * q) / (Nat.factorial (2 * q) : ℝ) ∂(steinhausMeasure P) := by
          refine integral_mono ((hint_exp.sub (MeasureTheory.integrable_finsetSum _ fun m _ => hint_m m)).norm)
            hint_2q fun θ => ?_
          have h := norm_cexp_I_sub_taylor_le (2 * q) (steinhausShellPoly P w θ)
          rwa [pow_mul, sq_abs, ← pow_mul] at h
      _ = (∫ θ, (steinhausShellPoly P w θ) ^ (2 * q) ∂(steinhausMeasure P)) / (Nat.factorial (2 * q) : ℝ) :=
          integral_div _ _
  have hmv_m : ∀ m ≤ 2 * q,
      |((1 / T) * ∫ t in T..(2 * T), (primeShellPoly P w t) ^ m) -
        E_rand P (fun θ => (steinhausShellPoly P w θ) ^ m)| ≤
      (2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) * L₁ ^ m := fun m hm => by
    have h1 := mv_poly_moment_match_steinhaus hP_pr hB hP_le w m hT
    have hBm : ((B ^ m : ℕ) : ℝ) ≤ ((B ^ (2 * q) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right hB hm
    exact h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBm (by norm_num)) hT.le) (pow_nonneg hL1_nn m))
  have htay_diff : ‖tay_t - tay_s‖ ≤
      (2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) * ∑ m ∈ Finset.range (2 * q), L₁ ^ m / (Nat.factorial m : ℝ) := by
    dsimp only [tay_t, tay_s]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, one_div_mul_eq_div]
    calc |((1 / T) * ∫ t in T..(2 * T), (primeShellPoly P w t) ^ m) -
            E_rand P (fun θ => (steinhausShellPoly P w θ) ^ m)| / (Nat.factorial m : ℝ)
        ≤ ((2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) * L₁ ^ m) / (Nat.factorial m : ℝ) :=
          div_le_div_of_nonneg_right (hmv_m m (le_of_lt (Finset.mem_range.mp hm))) (Nat.cast_nonneg _)
      _ = (2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) * (L₁ ^ m / (Nat.factorial m : ℝ)) := by ring
  have h2q_t_le : ((1 / T) * ∫ t in T..(2 * T), (primeShellPoly P w t) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) ≤
      E_rand P (fun θ => (steinhausShellPoly P w θ) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) +
      (2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) * (L₁ ^ (2 * q) / (Nat.factorial (2 * q) : ℝ)) := by
    have h1 := (abs_le.mp (hmv_m (2 * q) le_rfl)).2
    have h2 : (1 / T) * ∫ t in T..(2 * T), (primeShellPoly P w t) ^ (2 * q) ≤
        E_rand P (fun θ => (steinhausShellPoly P w θ) ^ (2 * q)) +
          (2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) * L₁ ^ (2 * q) := by linarith
    calc ((1 / T) * ∫ t in T..(2 * T), (primeShellPoly P w t) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ)
        ≤ (E_rand P (fun θ => (steinhausShellPoly P w θ) ^ (2 * q)) +
            (2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) * L₁ ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) :=
          div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = _ := by ring
  have hsum_exp : (∑ m ∈ Finset.range (2 * q), L₁ ^ m / (Nat.factorial m : ℝ)) +
        L₁ ^ (2 * q) / (Nat.factorial (2 * q) : ℝ) ≤ Real.exp L₁ := by
    rw [← Finset.sum_range_succ]
    exact Real.sum_le_exp_of_nonneg hL1_nn (2 * q + 1)
  have hstein_2q : E_rand P (fun θ => (steinhausShellPoly P w θ) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) ≤
      (1 / (Nat.factorial q : ℝ)) * V ^ q := by
    have h := steinhaus_even_moment_le_gaussian P (fun p => w p / Real.sqrt (p : ℝ)) q
    have h2q_pos : (0 : ℝ) < (Nat.factorial (2 * q) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hq_pos : (0 : ℝ) < (Nat.factorial q : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hvar2 : (1 / 2 : ℝ) * ∑ p ∈ P, (w p / Real.sqrt (p : ℝ)) ^ 2 = 2 * V := by linarith [hvar_eq]
    change E_rand P (fun θ => (∑ p : P, (w p.1 / Real.sqrt (p.1 : ℝ)) * Real.cos (θ p)) ^ (2 * q)) /
        (Nat.factorial (2 * q) : ℝ) ≤ _
    calc E_rand P (fun θ => (∑ p : P, (w p.1 / Real.sqrt (p.1 : ℝ)) * Real.cos (θ p)) ^ (2 * q)) /
            (Nat.factorial (2 * q) : ℝ)
        ≤ ((Nat.factorial (2 * q) : ℝ) / ((2 : ℝ) ^ q * (Nat.factorial q : ℝ)) *
            ((1 / 2 : ℝ) * ∑ p ∈ P, (w p / Real.sqrt (p : ℝ)) ^ 2) ^ q) / (Nat.factorial (2 * q) : ℝ) :=
          div_le_div_of_nonneg_right h h2q_pos.le
      _ = (1 / (Nat.factorial q : ℝ)) * V ^ q := by
          rw [hvar2, mul_pow]; field_simp [h2q_pos.ne', hq_pos.ne']
  have htri : ‖cf_t - cf_g‖ ≤ ‖cf_t - tay_t‖ + ‖tay_t - tay_s‖ + ‖cf_s - tay_s‖ + ‖cf_s - cf_g‖ := by
    have h1 : cf_t - cf_g = (cf_t - tay_t) + (tay_t - tay_s) + (-(cf_s - tay_s)) + (cf_s - cf_g) := by ring
    rw [h1]
    calc ‖(cf_t - tay_t) + (tay_t - tay_s) + -(cf_s - tay_s) + (cf_s - cf_g)‖
        ≤ ‖(cf_t - tay_t) + (tay_t - tay_s) + -(cf_s - tay_s)‖ + ‖cf_s - cf_g‖ := norm_add_le _ _
      _ ≤ ‖(cf_t - tay_t) + (tay_t - tay_s)‖ + ‖-(cf_s - tay_s)‖ + ‖cf_s - cf_g‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖cf_t - tay_t‖ + ‖tay_t - tay_s‖ + ‖cf_s - tay_s‖ + ‖cf_s - cf_g‖ := by
          rw [norm_neg]; exact add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
  calc ‖cf_t - cf_g‖
      ≤ ‖cf_t - tay_t‖ + ‖tay_t - tay_s‖ + ‖cf_s - tay_s‖ + ‖cf_s - cf_g‖ := htri
    _ ≤ (E_rand P (fun θ => (steinhausShellPoly P w θ) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) +
          (2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) * (L₁ ^ (2 * q) / (Nat.factorial (2 * q) : ℝ))) +
        (2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) * (∑ m ∈ Finset.range (2 * q), L₁ ^ m / (Nat.factorial m : ℝ)) +
        E_rand P (fun θ => (steinhausShellPoly P w θ) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ) +
        ∑ p ∈ P, (w p / Real.sqrt (p : ℝ)) ^ 4 := by
        linarith [htay_t_bd, h2q_t_le, htay_diff, htay_s_bd, hcf_sg]
    _ = (2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) *
          ((∑ m ∈ Finset.range (2 * q), L₁ ^ m / (Nat.factorial m : ℝ)) +
            L₁ ^ (2 * q) / (Nat.factorial (2 * q) : ℝ)) +
        2 * (E_rand P (fun θ => (steinhausShellPoly P w θ) ^ (2 * q)) / (Nat.factorial (2 * q) : ℝ)) +
        ∑ p ∈ P, (w p / Real.sqrt (p : ℝ)) ^ 4 := by ring
    _ ≤ (2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) * Real.exp L₁ +
        2 * ((1 / (Nat.factorial q : ℝ)) * V ^ q) +
        ∑ p ∈ P, (w p / Real.sqrt (p : ℝ)) ^ 4 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsum_exp (by positivity))
          (mul_le_mul_of_nonneg_left hstein_2q (by norm_num))) le_rfl
    _ = _ := by rw [← hL1_eq, ← hL4_eq]; ring


end


/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `MVGaussianTransfer`: exercises `mv_shell_charfun_vs_gaussian`
on `K = 1`, `S 0 = {2, 3}`, `q = 1`, `T = 10`, `ξ = ![1]`. -/
example :
    let S : Fin 1 → Finset ℕ := fun _ => {2, 3}
    ‖((1 / ((10 : ℝ) : ℂ)) * ∫ t in (10 : ℝ)..(2 * 10),
        Complex.exp (((∑ r : Fin 1, (1 : ℝ) * primeShellPoly (S r) (fun _ => 1) t : ℝ) : ℂ) * Complex.I)) -
      ((Real.exp (-((1 / 2 : ℝ) * ∑ r : Fin 1, shellVar (S r) (fun _ => 1) * (1 : ℝ) ^ 2)) : ℝ) : ℂ)‖ ≤
    (2 * ((3 ^ (2 * 1) : ℕ) : ℝ) / 10) *
      Real.exp (∑ r : Fin 1, |(1 : ℝ)| * ∑ p ∈ S r, |(1 : ℝ)| / Real.sqrt (p : ℝ)) +
    (2 / (Nat.factorial 1 : ℝ)) *
      ((1 / 2 : ℝ) * ∑ r : Fin 1, shellVar (S r) (fun _ => 1) * (1 : ℝ) ^ 2) ^ 1 +
    ∑ r : Fin 1, (1 : ℝ) ^ 4 * ∑ p ∈ S r, (1 : ℝ) ^ 4 / ((p : ℝ) ^ 2) := by
  intro S
  refine mv_shell_charfun_vs_gaussian (K := 1) (B := 3) (q := 1) (by norm_num) le_rfl
    S ?_ ?_ (fun r₁ r₂ hne => absurd (Subsingleton.elim r₁ r₂) hne) (fun _ => 1) (by norm_num) (fun _ => 1)
  · intro _ p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> decide
  · intro _ p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> decide

end BallotBessel.OmniSqrt2
