/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Barrier 1 Hard-Gap Closure — Euler Infinite Product & Lattice Monotonicity (`T1_EulerLattice`)

100% Mathlib-only proofs of the Euler infinite-product identities and lattice ceilings for
Hard-Gap Hadamard shifts:
1. Exact complex modulus identity `‖sin(π(θ + i a))‖² = sin²(π θ) + sinh²(π a)`.
2. Exact Euler infinite-product identities via `Complex.tendsto_euler_sin_prod`:
   - `∏_{n=-N}^N (b² + (n + θ)²) / (a² + (n + θ)²) → 1 + (sinh²(π b) - sinh²(π a)) / (sin²(π θ) + sinh²(π a))`
   - `∏_{n=-N}^N (1 + a² / (n + θ)²) → 1 + sinh²(π a) / sin²(π θ)` (plus finite-product monotonicity)
3. Strict antitone monotonicity in `sin²(π θ')`.
4. Worst-case `θ' = 1 / 4` (`E_gap`):
   - `(1 / 2) log(1 + sinh²(π a) / (1 / 2)) = (1 / 2) log(cosh(2 π a))`
   - `(1 / 2) log(cosh(Λ / δ_gap)) - Λ / 2 ≤ κ δ_gap * Λ`
5. Worst-case `θ' = 0` (`α L ≥ c > 0`):
   - `log(sinh((α + δ) L) / sinh(α L)) - δ L / 2 ≤ δ L / 2 + log(1 / (1 - exp(-2 c)))`
6. Simple-zero limit (`Λ > 0, δ_gap > 0`):
   - `log(sinh(Λ / (2 δ_gap))) - Λ / 2 < κ δ_gap * Λ - log 2`
   - At `δ_gap = 1 / 2`: `log(sinh Λ) - Λ / 2 < Λ / 2 - log 2`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex Filter Set

namespace HardGapBarrier1

noncomputable section

/-! ## 1. Complex Sine Modulus Identity & Finite Product Factorization -/

/-- Exact modulus squared of `Complex.sin (π * (θ + i a))`:
`‖sin(π(θ + i a))‖² = sin²(π θ) + sinh²(π a)`. -/
theorem norm_sq_sin_pi_add_mul_I (θ a : ℝ) :
    ‖Complex.sin ((Real.pi : ℂ) * ((θ : ℂ) + (a : ℂ) * Complex.I))‖ ^ 2 =
      Real.sin (Real.pi * θ) ^ 2 + Real.sinh (Real.pi * a) ^ 2 := by
  have harg : (Real.pi : ℂ) * ((θ : ℂ) + (a : ℂ) * Complex.I) =
      ((Real.pi * θ : ℝ) : ℂ) + ((Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hcosh : Real.cosh (Real.pi * a) ^ 2 = 1 + Real.sinh (Real.pi * a) ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq (Real.pi * a)
    linarith
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
  nlinarith

/-- Symmetric `n = -N..N` finite lattice product of `(b² + (n + θ)²) / (a² + (n + θ)²)`. -/
def eulerShiftedProd (θ a b : ℝ) (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2)

/-- Symmetric `n = -N..N` finite lattice product of `1 + a² / (n + θ)²`. -/
def eulerUnitProd (θ a : ℝ) (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + a ^ 2 / ((n : ℝ) + θ) ^ 2)

lemma eulerShiftedProd_succ (θ a b : ℝ) (N : ℕ) :
    eulerShiftedProd θ a b (N + 1) =
      eulerShiftedProd θ a b N *
        (((b ^ 2 + ((((N : ℕ) + 1 : ℕ) : ℝ) + θ) ^ 2) /
          (a ^ 2 + ((((N : ℕ) + 1 : ℕ) : ℝ) + θ) ^ 2)) *
         ((b ^ 2 + (-((((N : ℕ) + 1 : ℕ) : ℝ)) + θ) ^ 2) /
          (a ^ 2 + (-((((N : ℕ) + 1 : ℕ) : ℝ)) + θ) ^ 2))) := by
  unfold eulerShiftedProd
  set f : ℤ → ℝ := fun n => (b ^ 2 + ((n : ℝ) + θ) ^ 2) / (a ^ 2 + ((n : ℝ) + θ) ^ 2)
  have h1 : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert ((N + 1 : ℕ) : ℤ)
        (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : ((N + 1 : ℕ) : ℤ) ∉
      insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot2 : (-((N + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  rw [h1, Finset.prod_insert hnot1, Finset.prod_insert hnot2]
  simp only [f, Int.cast_neg, Int.cast_natCast]
  ring

lemma norm_sq_euler_factor (θ c : ℝ) (j : ℕ) :
    ‖(1 : ℂ) - ((θ : ℂ) + (c : ℂ) * Complex.I) ^ 2 / (((j : ℂ) + 1) ^ 2)‖ ^ 2 =
      ((c ^ 2 + (((j + 1 : ℕ) : ℝ) + θ) ^ 2) * (c ^ 2 + (-(((j + 1 : ℕ) : ℝ)) + θ) ^ 2)) /
        (((j + 1 : ℕ) : ℝ) ^ 4) := by
  set m : ℝ := ((j + 1 : ℕ) : ℝ)
  have hm : (0 : ℝ) < m := by positivity
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcast : ((j : ℂ) + 1) = (m : ℂ) := by simp [m]
  rw [hcast]
  have hfac : (1 : ℂ) - ((θ : ℂ) + (c : ℂ) * Complex.I) ^ 2 / ((m : ℂ) ^ 2) =
      ((((m + θ : ℝ) : ℂ) + (c : ℂ) * Complex.I) *
       (((m - θ : ℝ) : ℂ) + ((-c : ℝ) : ℂ) * Complex.I)) / ((m : ℂ) ^ 2) := by
    push_cast
    field_simp [hmC]
    ring
  rw [hfac, norm_div, div_pow, norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hm, ← pow_mul, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]
  congr 1
  ring

lemma norm_sq_euler_partial (θ c : ℝ) (N : ℕ) :
    ‖(Real.pi : ℂ) * ((θ : ℂ) + (c : ℂ) * Complex.I) *
      ∏ j ∈ Finset.range N,
        ((1 : ℂ) - ((θ : ℂ) + (c : ℂ) * Complex.I) ^ 2 / (((j : ℂ) + 1) ^ 2))‖ ^ 2 =
      Real.pi ^ 2 * (c ^ 2 + θ ^ 2) *
        ∏ j ∈ Finset.range N,
          (((c ^ 2 + (((j + 1 : ℕ) : ℝ) + θ) ^ 2) *
            (c ^ 2 + (-(((j + 1 : ℕ) : ℝ)) + θ) ^ 2)) / (((j + 1 : ℕ) : ℝ) ^ 4)) := by
  rw [norm_mul, mul_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I,
    norm_prod, ← Finset.prod_pow]
  have hprod : ∏ j ∈ Finset.range N,
      ‖(1 : ℂ) - ((θ : ℂ) + (c : ℂ) * Complex.I) ^ 2 / (((j : ℂ) + 1) ^ 2)‖ ^ 2 =
      ∏ j ∈ Finset.range N,
        (((c ^ 2 + (((j + 1 : ℕ) : ℝ) + θ) ^ 2) *
          (c ^ 2 + (-(((j + 1 : ℕ) : ℝ)) + θ) ^ 2)) / (((j + 1 : ℕ) : ℝ) ^ 4)) := by
    refine Finset.prod_congr rfl fun j _ => norm_sq_euler_factor θ c j
  rw [hprod]
  ring

lemma add_sq_pos_of_sin_or_ne {θ a : ℝ} (h : Real.sin (Real.pi * θ) ≠ 0 ∨ a ≠ 0) (n : ℤ) :
    0 < a ^ 2 + ((n : ℝ) + θ) ^ 2 := by
  rcases h with hsin | ha
  · have hnt : (n : ℝ) + θ ≠ 0 := by
      intro hzero
      have hθ : θ = -(n : ℝ) := by linarith
      rw [hθ, mul_neg, Real.sin_neg, neg_ne_zero] at hsin
      exact hsin (by simpa [mul_comm] using Real.sin_int_mul_pi n)
    have : 0 < ((n : ℝ) + θ) ^ 2 := sq_pos_of_ne_zero hnt
    linarith [sq_nonneg a]
  · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    linarith [sq_nonneg ((n : ℝ) + θ)]

lemma eulerShiftedProd_eq_ratio {θ a b : ℝ} (h : Real.sin (Real.pi * θ) ≠ 0 ∨ a ≠ 0) (N : ℕ) :
    eulerShiftedProd θ a b N =
      ‖(Real.pi : ℂ) * ((θ : ℂ) + (b : ℂ) * Complex.I) *
        ∏ j ∈ Finset.range N,
          ((1 : ℂ) - ((θ : ℂ) + (b : ℂ) * Complex.I) ^ 2 / (((j : ℂ) + 1) ^ 2))‖ ^ 2 /
      ‖(Real.pi : ℂ) * ((θ : ℂ) + (a : ℂ) * Complex.I) *
        ∏ j ∈ Finset.range N,
          ((1 : ℂ) - ((θ : ℂ) + (a : ℂ) * Complex.I) ^ 2 / (((j : ℂ) + 1) ^ 2))‖ ^ 2 := by
  rw [norm_sq_euler_partial θ b N, norm_sq_euler_partial θ a N]
  induction N with
  | zero =>
    unfold eulerShiftedProd
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.prod_singleton, Int.cast_zero,
      zero_add, Finset.range_zero, Finset.prod_empty, mul_one]
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
    have hden : a ^ 2 + θ ^ 2 ≠ 0 := by
      have := add_sq_pos_of_sin_or_ne h 0
      simpa using this.ne'
    field_simp [hpi, hden]
  | succ N ih =>
    rw [eulerShiftedProd_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    have hm4 : (((N + 1 : ℕ) : ℝ) ^ 4) ≠ 0 := by positivity
    have hpos1 : a ^ 2 + (((N + 1 : ℕ) : ℝ) + θ) ^ 2 ≠ 0 := by
      have := add_sq_pos_of_sin_or_ne h ((N + 1 : ℕ) : ℤ)
      simpa using this.ne'
    have hpos2 : a ^ 2 + (-(((N + 1 : ℕ) : ℝ)) + θ) ^ 2 ≠ 0 := by
      have := add_sq_pos_of_sin_or_ne h (-((N + 1 : ℕ) : ℤ))
      simpa using this.ne'
    have hden_prev : Real.pi ^ 2 * (a ^ 2 + θ ^ 2) *
        ∏ j ∈ Finset.range N,
          (((a ^ 2 + (((j + 1 : ℕ) : ℝ) + θ) ^ 2) *
            (a ^ 2 + (-(((j + 1 : ℕ) : ℝ)) + θ) ^ 2)) / (((j + 1 : ℕ) : ℝ) ^ 4)) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero (pow_ne_zero 2 Real.pi_pos.ne')
        have := add_sq_pos_of_sin_or_ne h 0
        simpa using this.ne'
      · apply Finset.prod_ne_zero_iff.mpr
        intro j _
        have hp1 := add_sq_pos_of_sin_or_ne h ((j + 1 : ℕ) : ℤ)
        have hp2 := add_sq_pos_of_sin_or_ne h (-((j + 1 : ℕ) : ℤ))
        have h4 : (0 : ℝ) < (((j + 1 : ℕ) : ℝ) ^ 4) := by positivity
        simp only [Int.cast_natCast, Int.cast_neg] at hp1 hp2
        exact div_ne_zero (mul_ne_zero hp1.ne' hp2.ne') h4.ne'
    field_simp [hm4, hpos1, hpos2, hden_prev]

/-! ## 2. Exact Euler Infinite Product Limits & Finite-Product Monotonicity -/

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sinh_strictMono_real {x y : ℝ} (hxy : x < y) : Real.sinh x < Real.sinh y := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  have h2 : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have : 0 < Real.sinh (-x) := sinh_pos_of_pos (by linarith)
    rw [Real.sinh_neg] at this
    linarith
  · exact (sinh_pos_of_pos hgt).ne'

/-- Exact shifted Euler infinite product identity:
`∏_{n=-N}^N (b² + (n + θ)²) / (a² + (n + θ)²) → 1 + (sinh²(π b) - sinh²(π a)) / (sin²(π θ) + sinh²(π a))`. -/
theorem tendsto_euler_shifted_prod {θ a b : ℝ} (h : Real.sin (Real.pi * θ) ≠ 0 ∨ a ≠ 0) :
    Tendsto (eulerShiftedProd θ a b) atTop
      (nhds (1 + (Real.sinh (Real.pi * b) ^ 2 - Real.sinh (Real.pi * a) ^ 2) /
        (Real.sin (Real.pi * θ) ^ 2 + Real.sinh (Real.pi * a) ^ 2))) := by
  have hden_pos : 0 < Real.sin (Real.pi * θ) ^ 2 + Real.sinh (Real.pi * a) ^ 2 := by
    rcases h with hsin | ha
    · have : 0 < Real.sin (Real.pi * θ) ^ 2 := sq_pos_of_ne_zero hsin
      linarith [sq_nonneg (Real.sinh (Real.pi * a))]
    · have hpa : Real.pi * a ≠ 0 := mul_ne_zero Real.pi_pos.ne' ha
      have hsh : Real.sinh (Real.pi * a) ≠ 0 := sinh_ne_zero_of_ne_zero hpa
      have : 0 < Real.sinh (Real.pi * a) ^ 2 := sq_pos_of_ne_zero hsh
      linarith [sq_nonneg (Real.sin (Real.pi * θ))]
  have hnum : Tendsto (fun N : ℕ =>
      ‖(Real.pi : ℂ) * ((θ : ℂ) + (b : ℂ) * Complex.I) *
        ∏ j ∈ Finset.range N,
          ((1 : ℂ) - ((θ : ℂ) + (b : ℂ) * Complex.I) ^ 2 / (((j : ℂ) + 1) ^ 2))‖ ^ 2)
      atTop (nhds (Real.sin (Real.pi * θ) ^ 2 + Real.sinh (Real.pi * b) ^ 2)) := by
    rw [← norm_sq_sin_pi_add_mul_I θ b]
    exact ((continuous_norm.pow 2).tendsto _).comp
      (Complex.tendsto_euler_sin_prod ((θ : ℂ) + (b : ℂ) * Complex.I))
  have hden : Tendsto (fun N : ℕ =>
      ‖(Real.pi : ℂ) * ((θ : ℂ) + (a : ℂ) * Complex.I) *
        ∏ j ∈ Finset.range N,
          ((1 : ℂ) - ((θ : ℂ) + (a : ℂ) * Complex.I) ^ 2 / (((j : ℂ) + 1) ^ 2))‖ ^ 2)
      atTop (nhds (Real.sin (Real.pi * θ) ^ 2 + Real.sinh (Real.pi * a) ^ 2)) := by
    rw [← norm_sq_sin_pi_add_mul_I θ a]
    exact ((continuous_norm.pow 2).tendsto _).comp
      (Complex.tendsto_euler_sin_prod ((θ : ℂ) + (a : ℂ) * Complex.I))
  have hdiv := hnum.div hden hden_pos.ne'
  have hlim_eq : (Real.sin (Real.pi * θ) ^ 2 + Real.sinh (Real.pi * b) ^ 2) /
      (Real.sin (Real.pi * θ) ^ 2 + Real.sinh (Real.pi * a) ^ 2) =
      1 + (Real.sinh (Real.pi * b) ^ 2 - Real.sinh (Real.pi * a) ^ 2) /
        (Real.sin (Real.pi * θ) ^ 2 + Real.sinh (Real.pi * a) ^ 2) := by
    field_simp [hden_pos.ne']
    ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr fun N => (eulerShiftedProd_eq_ratio h N).symm

/-- Exact Euler infinite product identity:
`∏_{n=-N}^N (1 + a² / (n + θ)²) → 1 + sinh²(π a) / sin²(π θ)` whenever `sin(π θ) ≠ 0`. -/
theorem tendsto_euler_unit_prod {θ : ℝ} (hθ : Real.sin (Real.pi * θ) ≠ 0) (a : ℝ) :
    Tendsto (eulerUnitProd θ a) atTop
      (nhds (1 + Real.sinh (Real.pi * a) ^ 2 / Real.sin (Real.pi * θ) ^ 2)) := by
  have h := tendsto_euler_shifted_prod (θ := θ) (a := 0) (b := a) (Or.inl hθ)
  have hlim : 1 + (Real.sinh (Real.pi * a) ^ 2 - Real.sinh (Real.pi * 0) ^ 2) /
      (Real.sin (Real.pi * θ) ^ 2 + Real.sinh (Real.pi * 0) ^ 2) =
      1 + Real.sinh (Real.pi * a) ^ 2 / Real.sin (Real.pi * θ) ^ 2 := by
    simp
  rw [hlim] at h
  refine h.congr fun N => ?_
  unfold eulerShiftedProd eulerUnitProd
  refine Finset.prod_congr rfl fun n _ => ?_
  have hden : ((n : ℝ) + θ) ^ 2 ≠ 0 := by
    have hp := add_sq_pos_of_sin_or_ne (a := 0) (Or.inl hθ) n
    simpa using hp.ne'
  rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, add_div, div_self hden, add_comm]

/-- Finite-product monotonicity of `eulerUnitProd θ a`: every symmetric partial product is
monotone in `N` and bounded above by `1 + sinh²(π a) / sin²(π θ)`. -/
theorem eulerUnitProd_mono (θ a : ℝ) : Monotone (eulerUnitProd θ a) := by
  apply monotone_nat_of_le_succ
  intro N
  unfold eulerUnitProd
  have h1 : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert ((N + 1 : ℕ) : ℤ)
        (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : ((N + 1 : ℕ) : ℤ) ∉
      insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot2 : (-((N + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  rw [h1, Finset.prod_insert hnot1, Finset.prod_insert hnot2]
  have hf1 : (1 : ℝ) ≤ 1 + a ^ 2 / (((N + 1 : ℕ) : ℝ) + θ) ^ 2 := by
    linarith [div_nonneg (sq_nonneg a) (sq_nonneg (((N + 1 : ℕ) : ℝ) + θ))]
  have hf2 : (1 : ℝ) ≤ 1 + a ^ 2 / (-((N + 1 : ℕ) : ℝ) + θ) ^ 2 := by
    linarith [div_nonneg (sq_nonneg a) (sq_nonneg (-((N + 1 : ℕ) : ℝ) + θ))]
  have hp_nonneg : 0 ≤ ∏ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + a ^ 2 / ((n : ℝ) + θ) ^ 2) := by
    apply Finset.prod_nonneg
    intro n _
    linarith [div_nonneg (sq_nonneg a) (sq_nonneg ((n : ℝ) + θ))]
  simp only [Int.cast_neg, Int.cast_natCast]
  calc
    ∏ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + a ^ 2 / ((n : ℝ) + θ) ^ 2)
        ≤ (1 + a ^ 2 / (-((N + 1 : ℕ) : ℝ) + θ) ^ 2) *
            ∏ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + a ^ 2 / ((n : ℝ) + θ) ^ 2) :=
          le_mul_of_one_le_left hp_nonneg hf2
    _ ≤ (1 + a ^ 2 / (((N + 1 : ℕ) : ℝ) + θ) ^ 2) *
          ((1 + a ^ 2 / (-((N + 1 : ℕ) : ℝ) + θ) ^ 2) *
            ∏ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + a ^ 2 / ((n : ℝ) + θ) ^ 2)) :=
          le_mul_of_one_le_left (mul_nonneg (by linarith) hp_nonneg) hf1

theorem eulerUnitProd_le_limit {θ : ℝ} (hθ : Real.sin (Real.pi * θ) ≠ 0) (a : ℝ) (N : ℕ) :
    eulerUnitProd θ a N ≤ 1 + Real.sinh (Real.pi * a) ^ 2 / Real.sin (Real.pi * θ) ^ 2 :=
  ge_of_tendsto (tendsto_euler_unit_prod hθ a)
    (eventually_atTop.mpr ⟨N, fun _ hNM => eulerUnitProd_mono θ a hNM⟩)

/-! ## 3. Strict Antitone Monotonicity in `sin²(π θ')` -/

/-- The Euler lattice ratio `1 + (sinh²(π b) - sinh²(π a)) / (s₂ + sinh²(π a))` as a function
of `s₂ = sin²(π θ')`. -/
def eulerRatio (a b s₂ : ℝ) : ℝ :=
  1 + (Real.sinh (Real.pi * b) ^ 2 - Real.sinh (Real.pi * a) ^ 2) /
    (s₂ + Real.sinh (Real.pi * a) ^ 2)

/-- Strict antitone monotonicity of the Euler lattice ratio in `sin²(π θ')`:
for `0 ≤ a < b`, increasing `s₂ = sin²(π θ')` strictly decreases `eulerRatio a b s₂`. -/
theorem eulerRatio_strictAnti {a b s₂₁ s₂₂ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hden1 : 0 < s₂₁ + Real.sinh (Real.pi * a) ^ 2) (hs : s₂₁ < s₂₂) :
    eulerRatio a b s₂₂ < eulerRatio a b s₂₁ := by
  unfold eulerRatio
  have hsh_lt : Real.sinh (Real.pi * a) < Real.sinh (Real.pi * b) :=
    sinh_strictMono_real (mul_lt_mul_of_pos_left hab Real.pi_pos)
  have hsh_nonneg : 0 ≤ Real.sinh (Real.pi * a) :=
    sinh_nonneg_of_nonneg (mul_nonneg Real.pi_pos.le ha)
  have hnum_pos : 0 < Real.sinh (Real.pi * b) ^ 2 - Real.sinh (Real.pi * a) ^ 2 := by
    nlinarith
  have hden_lt : s₂₁ + Real.sinh (Real.pi * a) ^ 2 < s₂₂ + Real.sinh (Real.pi * a) ^ 2 := by
    linarith
  linarith [div_lt_div_of_pos_left hnum_pos hden1 hden_lt]

/-! ## 4. Worst-Case `θ' = 1/4` (`E_gap`), `θ' = 0` (`α ≥ c / log T₀`), and Simple-Zero Limits -/

/-- Quarter-gap (`θ' = 1/4`, `sin²(π / 4) = 1/2`) exact hyperbolic cosine identity:
`(1/2) log(1 + sinh²(π a) / (1/2)) = (1/2) log(cosh(2 π a))`. -/
theorem euler_quarter_gap_identity (a : ℝ) :
    (1 / 2 : ℝ) * Real.log (1 + Real.sinh (Real.pi * a) ^ 2 / (1 / 2 : ℝ)) =
      (1 / 2 : ℝ) * Real.log (Real.cosh (2 * Real.pi * a)) := by
  congr 2
  have h2 : 2 * Real.pi * a = 2 * (Real.pi * a) := by ring
  rw [h2, Real.cosh_two_mul]
  have hsq := Real.cosh_sq_sub_sinh_sq (Real.pi * a)
  linarith

/-- Quarter-gap (`E_gap`) linear-slope ceiling for arbitrary `δ_gap > 0` and `Λ ≥ 0`:
`(1/2) log(cosh(Λ / δ_gap)) - Λ / 2 ≤ κ δ_gap * Λ`. -/
theorem euler_quarter_gap_slope_bound {Λ δ_gap : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ_gap) :
    (1 / 2 : ℝ) * Real.log (Real.cosh (Λ / δ_gap)) - Λ / 2 ≤ κ δ_gap * Λ := by
  set x : ℝ := Λ / δ_gap
  have hx : 0 ≤ x := div_nonneg hΛ hδ.le
  have hcosh_le : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hlog_le : Real.log (Real.cosh x) ≤ x := by
    calc
      Real.log (Real.cosh x) ≤ Real.log (Real.exp x) :=
        Real.log_le_log (Real.cosh_pos x) hcosh_le
      _ = x := Real.log_exp x
  have hcalc : (1 / 2 : ℝ) * x - Λ / 2 = κ δ_gap * Λ := by
    unfold κ
    simp only [x]
    field_simp [hδ.ne']
  linarith

/-- Worst-case `θ' = 0` bound on `[T₀, 2 T₀]` for `α L ≥ c > 0` and `δ L ≥ 0`:
`log(sinh((α + δ) L) / sinh(α L)) - δ L / 2 ≤ δ L / 2 + log(1 / (1 - exp(-2 c)))`. -/
theorem euler_theta_zero_bound {α δ L c : ℝ} (hc : 0 < c) (hαL : c ≤ α * L) (hδL : 0 ≤ δ * L) :
    Real.log (Real.sinh ((α + δ) * L) / Real.sinh (α * L)) - δ * L / 2 ≤
      δ * L / 2 + Real.log (1 / (1 - Real.exp (-(2 * c)))) := by
  have hαL_pos : 0 < α * L := lt_of_lt_of_le hc hαL
  have hsh_α_pos : 0 < Real.sinh (α * L) := sinh_pos_of_pos hαL_pos
  have hsh_αδ_pos : 0 < Real.sinh ((α + δ) * L) :=
    sinh_pos_of_pos (by nlinarith)
  have h1m_pos : 0 < 1 - Real.exp (-(2 * c)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hnum_le : Real.sinh ((α + δ) * L) ≤ Real.exp ((α + δ) * L) / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-((α + δ) * L))]
  have hden_ge : Real.exp (α * L) * (1 - Real.exp (-(2 * c))) / 2 ≤ Real.sinh (α * L) := by
    rw [Real.sinh_eq]
    have he_le : Real.exp (-(α * L)) ≤ Real.exp (α * L) * Real.exp (-(2 * c)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hratio : Real.sinh ((α + δ) * L) / Real.sinh (α * L) ≤
      Real.exp (δ * L) * (1 / (1 - Real.exp (-(2 * c)))) := by
    have hden_pos' : 0 < Real.exp (α * L) * (1 - Real.exp (-(2 * c))) / 2 := by positivity
    calc
      Real.sinh ((α + δ) * L) / Real.sinh (α * L)
          ≤ (Real.exp ((α + δ) * L) / 2) / (Real.exp (α * L) * (1 - Real.exp (-(2 * c))) / 2) :=
            div_le_div₀ (by positivity) hnum_le hden_pos' hden_ge
      _ = Real.exp (δ * L) * (1 / (1 - Real.exp (-(2 * c)))) := by
            have hsplit : Real.exp ((α + δ) * L) = Real.exp (α * L) * Real.exp (δ * L) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hsplit]
            field_simp [(Real.exp_pos (α * L)).ne', h1m_pos.ne']
  have hlog : Real.log (Real.sinh ((α + δ) * L) / Real.sinh (α * L)) ≤
      δ * L + Real.log (1 / (1 - Real.exp (-(2 * c)))) := by
    calc
      Real.log (Real.sinh ((α + δ) * L) / Real.sinh (α * L))
          ≤ Real.log (Real.exp (δ * L) * (1 / (1 - Real.exp (-(2 * c))))) :=
            Real.log_le_log (div_pos hsh_αδ_pos hsh_α_pos) hratio
      _ = Real.log (Real.exp (δ * L)) + Real.log (1 / (1 - Real.exp (-(2 * c)))) :=
            Real.log_mul (Real.exp_pos _).ne' (one_div_ne_zero h1m_pos.ne')
      _ = δ * L + Real.log (1 / (1 - Real.exp (-(2 * c)))) := by rw [Real.log_exp]
  linarith

/-- General-`δ_gap` worst-case `θ' = 0` bound (substituting `L ↦ L / (2 δ_gap)`):
for `0 < δ_gap`, `0 < c`, `c ≤ α * (L / (2 δ_gap))`, and `0 ≤ δ * L`,
`log(sinh((α + δ) L / (2 δ_gap)) / sinh(α L / (2 δ_gap))) - δ L / 2
  ≤ κ δ_gap * (δ L) + log(1 / (1 - exp(-2 c)))`. -/
theorem euler_theta_zero_bound_general_delta {α δ L c δ_gap : ℝ}
    (hδgap : 0 < δ_gap) (hc : 0 < c)
    (hαL : c ≤ α * (L / (2 * δ_gap))) (hδL : 0 ≤ δ * L) :
    Real.log (Real.sinh ((α + δ) * (L / (2 * δ_gap))) / Real.sinh (α * (L / (2 * δ_gap)))) -
      δ * L / 2 ≤
      κ δ_gap * (δ * L) + Real.log (1 / (1 - Real.exp (-(2 * c)))) := by
  have hδL' : 0 ≤ δ * (L / (2 * δ_gap)) := by
    have : δ * (L / (2 * δ_gap)) = (δ * L) / (2 * δ_gap) := by ring
    rw [this]
    exact div_nonneg hδL (by positivity)
  have hbase := euler_theta_zero_bound hc hαL hδL'
  have halg : δ * (L / (2 * δ_gap)) - δ * L / 2 = κ δ_gap * (δ * L) := by
    unfold κ
    field_simp [hδgap.ne']
  linarith

/-- Simple-zero limit bound for arbitrary `δ_gap > 0` and `Λ > 0`:
`log(sinh(Λ / (2 δ_gap))) - Λ / 2 < κ δ_gap * Λ - log 2`. -/
theorem euler_simple_zero_limit_lt {Λ δ_gap : ℝ} (hΛ : 0 < Λ) (hδ : 0 < δ_gap) :
    Real.log (Real.sinh (Λ / (2 * δ_gap))) - Λ / 2 < κ δ_gap * Λ - Real.log 2 := by
  set x : ℝ := Λ / (2 * δ_gap)
  have hx : 0 < x := div_pos hΛ (by positivity)
  have hsh_pos : 0 < Real.sinh x := sinh_pos_of_pos hx
  have hsh_lt : Real.sinh x < Real.exp x / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-x)]
  have hlog : Real.log (Real.sinh x) < x - Real.log 2 := by
    calc
      Real.log (Real.sinh x) < Real.log (Real.exp x / 2) :=
        Real.log_lt_log hsh_pos hsh_lt
      _ = x - Real.log 2 := by
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  have hcalc : x - Λ / 2 = κ δ_gap * Λ := by
    unfold κ
    simp only [x]
    field_simp [hδ.ne']
  linarith

/-- Specialization of `euler_simple_zero_limit_lt` to `δ_gap = 1 / 2`:
`log(sinh Λ) - Λ / 2 < Λ / 2 - log 2` for all `Λ > 0`. -/
theorem euler_simple_zero_limit_half_lt {Λ : ℝ} (hΛ : 0 < Λ) :
    Real.log (Real.sinh Λ) - Λ / 2 < Λ / 2 - Real.log 2 := by
  have h := euler_simple_zero_limit_lt hΛ (by norm_num : (0 : ℝ) < 1 / 2)
  have h1 : Λ / (2 * (1 / 2 : ℝ)) = Λ := by ring
  have h2 : κ (1 / 2) * Λ = Λ / 2 := by unfold κ; ring
  rwa [h1, h2] at h

end

/-! ## 5. Concrete Non-Vacuity Witnesses -/

/-- Concrete witness: quarter-gap ceiling at `Λ = 5, δ_gap = 1/2`, simple-zero bound at `Λ = 1`,
and strict antitone monotonicity of `eulerRatio` on `s₂ = 1/2 < 1`. -/
example :
    (1 / 2 : ℝ) * Real.log (Real.cosh 10) - 5 / 2 ≤ 5 / 2 ∧
    Real.log (Real.sinh 1) - 1 / 2 < 1 / 2 - Real.log 2 ∧
    eulerRatio 0 1 1 < eulerRatio 0 1 (1 / 2) := by
  refine ⟨?_, euler_simple_zero_limit_half_lt (by norm_num), ?_⟩
  · have h := euler_quarter_gap_slope_bound (Λ := 5) (δ_gap := 1 / 2) (by norm_num) (by norm_num)
    have h1 : (5 : ℝ) / (1 / 2 : ℝ) = 10 := by norm_num
    have h2 : κ (1 / 2) * 5 = 5 / 2 := by unfold κ; norm_num
    rwa [h1, h2] at h
  · exact eulerRatio_strictAnti le_rfl (by norm_num) (by norm_num) (by norm_num)

end HardGapBarrier1
