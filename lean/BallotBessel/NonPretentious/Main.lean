/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.NonPretentious.RegimeBounds
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentious

/-!
# Uniform Non-Pretentiousness of the Möbius Function (`TT25` Theorem 3.1(ii) Input)

This file assembles the end-to-end pure-Mathlib proof of the uniform non-pretentiousness of `μ`
(needed for Tao–Teräväinen `arXiv:2512.01739` Theorem 3.1(ii) / MRT15 Eq. (1.12)) **completely
unconditionally** (zero `RiemannHypothesis` assumption, zero `sorry`, zero proxies, `Bucket B = 0`):

1. `pretentiousDistSq_ge_log_L_inv` & `pretentiousDistSq_ge_primitive`: reduction of
   `D(μ, χ n^{it}; X)^2` to `log log X + log ‖(χ*)⁻¹.LFunction (1 + 1/log X + it)‖` for the
   associated primitive character `χ* = χ.primitiveCharacter` of conductor `q* ∣ q`.
2. Combination with the three-regime uniform bounds in `RegimeBounds` (`log_L_regime1`–`log_L_regime3`).
3. Headline exports:
   - `tt25_mu_uniform_nonpretentious_explicit` & `tt25_mu_uniform_nonpretentious`: unconditional
     `(1/4) * log log X - C₀ ≤ D(μ, χ n^{it}; X)^2` (explicit exponent `1/4` and existential `c₀ > 0`
     wrapper), uniformly for `1 ≤ q ≤ (log X)^{1/125}`, all `χ mod q`, all `|t| ≤ X^2`.
   - `muUniformM`, `tt25_mu_uniform_exp_neg_M_explicit`, & `tt25_mu_uniform_exp_neg_M`:
     `exp(-M(μ; X^2, (log X)^{1/125})) ≤ C₁ (log X)^{-1/4}` (and existential `c₀ > 0` corollary).
   - `b22_tt25_nonpretentious_master_bundle` & `b22_tt25_nonpretentious_witness`: ready for direct
     import by `TT25-B` (`standalone-formalization`).
-/

set_option autoImplicit false

open scoped BigOperators
open Complex Real
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.NonPretentious

/-! ### Part 1: Reduction of `pretentiousDistSq` to primitive `L(1 + 1/log X + it, (χ*)⁻¹)` -/

/-- Bridge from `pretentiousDistSq μ (χ n^{it}) X` to `log log X + log ‖(χ⁻¹).LFunction (1 + 1/log X + it)‖`. -/
lemma pretentiousDistSq_ge_log_L_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hX : 4 ≤ X) (t : ℝ) :
    Real.log (Real.log X) +
      Real.log ‖(χ⁻¹).LFunction (((1 + 1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * I)‖ - 42 ≤
      pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
        (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X := by
  set P := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  have hsplit : pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
      (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X =
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ P, ((χ⁻¹) p * (p : ℂ) ^ (-(t : ℂ) * I)).re / (p : ℝ)) := by
    unfold pretentiousDistSq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hμp : (ArithmeticFunction.moebius p : ℂ) = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime hpr]; norm_num
    have hconj_cpow : starRingEnd ℂ ((p : ℂ) ^ ((t : ℂ) * I)) = (p : ℂ) ^ (-(t : ℂ) * I) := by
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
      rw [Complex.cpow_def_of_ne_zero hpC, Complex.cpow_def_of_ne_zero hpC, ← Complex.exp_conj]
      congr 1
      rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hp_pos.le, Complex.conj_ofReal]
      ring
    have hterm : (ArithmeticFunction.moebius p : ℂ) *
        starRingEnd ℂ (χ p * (p : ℂ) ^ ((t : ℂ) * I)) =
        -((χ⁻¹) p * (p : ℂ) ^ (-(t : ℂ) * I)) := by
      rw [hμp, map_mul, dirichletChar_conj_eq_inv χ p, hconj_cpow]; ring
    rw [hterm, Complex.neg_re, sub_neg_eq_add, add_div]
  rw [hsplit]
  have hmert := (abs_le.mp (mertens_second_approx hX)).1
  have hchi := (abs_le.mp (prime_sum_chi_eq_log_L χ⁻¹ hX t)).1
  linarith

/-- Primitive reduction: replacing `χ mod q` by `χ* = χ.primitiveCharacter mod q*` loses at most
`2 * (Real.log (Real.log ((q : ℝ) + 4)) + 22)`. -/
lemma pretentiousDistSq_ge_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X t : ℝ) :
    pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
        (fun n => χ.primitiveCharacter n * (n : ℂ) ^ ((t : ℂ) * I)) X -
      2 * (Real.log (Real.log ((q : ℝ) + 4)) + 22) ≤
      pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
        (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X := by
  set P := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  have hdiff_le : pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
        (fun n => χ.primitiveCharacter n * (n : ℂ) ^ ((t : ℂ) * I)) X -
      pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
        (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X ≤
      2 * ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ) := by
    unfold pretentiousDistSq
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hpt : ∀ p ∈ P,
        (1 - ((ArithmeticFunction.moebius p : ℂ) *
            starRingEnd ℂ (χ.primitiveCharacter p * (p : ℂ) ^ ((t : ℂ) * I))).re) / (p : ℝ) -
        (1 - ((ArithmeticFunction.moebius p : ℂ) *
            starRingEnd ℂ (χ p * (p : ℂ) ^ ((t : ℂ) * I))).re) / (p : ℝ) ≤
        if p ∈ q.primeFactors then 2 * ((1 : ℝ) / (p : ℝ)) else 0 := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      by_cases hdvd : p ∣ q
      · have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdvd, NeZero.ne q⟩
        simp only [hmem, ↓reduceIte]
        have hμ1 : ‖(ArithmeticFunction.moebius p : ℂ)‖ ≤ 1 := by
          rw [ArithmeticFunction.moebius_apply_prime hpr]; simp
        have hcp1 : ‖(p : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]; simp
        have hre_le : ∀ (ψ_val : ℂ), ‖ψ_val‖ ≤ 1 →
            |((ArithmeticFunction.moebius p : ℂ) * starRingEnd ℂ (ψ_val * (p : ℂ) ^ ((t : ℂ) * I))).re| ≤ 1 := by
          intro v hv
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_conj, norm_mul, hcp1, mul_one]
          calc ‖(ArithmeticFunction.moebius p : ℂ)‖ * ‖v‖ ≤ 1 * 1 :=
                mul_le_mul hμ1 hv (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have h1 := abs_le.mp (hre_le (χ.primitiveCharacter p) (χ.primitiveCharacter.norm_le_one _))
        have h2 := abs_le.mp (hre_le (χ p) (χ.norm_le_one _))
        rw [← sub_div]
        have hnum : (1 - ((ArithmeticFunction.moebius p : ℂ) *
            starRingEnd ℂ (χ.primitiveCharacter p * (p : ℂ) ^ ((t : ℂ) * I))).re) -
            (1 - ((ArithmeticFunction.moebius p : ℂ) *
            starRingEnd ℂ (χ p * (p : ℂ) ^ ((t : ℂ) * I))).re) ≤ 2 := by linarith
        calc _ ≤ 2 / (p : ℝ) := div_le_div_of_nonneg_right hnum hp_pos.le
          _ = 2 * (1 / (p : ℝ)) := by ring
      · have hmem : p ∉ q.primeFactors := fun h => hdvd (Nat.mem_primeFactors.mp h).2.1
        simp only [hmem, ↓reduceIte]
        have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (hpr.coprime_iff_not_dvd.mpr hdvd)
        have hχeq : χ.primitiveCharacter (p : ZMod χ.conductor) = χ (p : ZMod q) := by
          simpa using DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcop
        rw [hχeq, sub_self]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p _ _ => by positivity)
  have hsub : q.primeFactors ⊆ (Finset.Icc 1 ⌊(q : ℝ) + 4⌋₊).filter Nat.Prime := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, hq0⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, ?_⟩, hpr⟩
    have hpq : p ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdvd
    exact Nat.le_floor (by exact_mod_cast (show p ≤ q + 4 by omega))
  have hmert_q : ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log ((q : ℝ) + 4)) + 22 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      hsub (fun p _ _ => by positivity)
    have h2 := (abs_le.mp (mertens_second_approx (X := (q : ℝ) + 4) (by linarith [Nat.cast_nonneg (α := ℝ) q]))).2
    linarith
  linarith

/-! ### Part 2: Headline Theorems (`tt25_mu_uniform_nonpretentious`, `muUniformM`, Master Bundle) -/

/-- **Explicit-Exponent Headline Theorem (`tt25_mu_uniform_nonpretentious_explicit`):**
Unconditionally from pure Mathlib (zero `RiemannHypothesis` assumption!), there exist absolute
constants `C₀ > 0`, `X₀ ≥ 16` such that for all `X ≥ X₀`, all `1 ≤ q ≤ (Real.log X)^{1/125}`,
all `χ : DirichletCharacter ℂ q`, and all `|t| ≤ X^2`:
`(1 / 4) * Real.log (Real.log X) - C₀ ≤ pretentiousDistSq μ (χ n^{it}) X`. -/
theorem tt25_mu_uniform_nonpretentious_explicit :
    ∃ C₀ X₀ : ℝ, 0 < C₀ ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
            (1 / 4 : ℝ) * Real.log (Real.log X) - C₀ ≤
              pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
                (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X := by
  obtain ⟨C₁, hC₁, hreg1⟩ := log_L_regime1
  obtain ⟨C₂, hC₂, hreg2⟩ := log_L_regime2
  obtain ⟨C₃, hC₃, hreg3⟩ := log_L_regime3
  set X₀ : ℝ := Real.exp ((101 : ℝ) ^ 5)
  have hX₀_ge16 : 16 ≤ X₀ := by
    have h1 : (16 : ℝ) ≤ Real.exp 4 := by linarith only [exp_four_ge]
    exact h1.trans (Real.exp_le_exp.mpr (by norm_num))
  set C₀ : ℝ := max C₁ (max C₂ C₃) + 2 * Real.log 100 + 100
  refine ⟨C₀, X₀, by
    have : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
    have : 1 ≤ max C₁ (max C₂ C₃) := hC₁.trans (le_max_left _ _)
    dsimp only [C₀]; linarith, hX₀_ge16, fun X hX q hq1 hq_le χ t ht => ?_⟩
  have : NeZero q := ⟨by omega⟩
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have hX_100 : Real.exp 100 ≤ X := (Real.exp_le_exp.mpr (by norm_num)).trans hX
  have hX_ge4 : 4 ≤ X := by linarith
  have hlogX_ge : (101 : ℝ) ^ 5 ≤ Real.log X := by
    simpa [X₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hprim_red := pretentiousDistSq_ge_primitive χ X t
  have hbridge := pretentiousDistSq_ge_log_L_inv χ.primitiveCharacter hX_ge4 t
  set ψ : DirichletCharacter ℂ χ.conductor := (χ.primitiveCharacter)⁻¹
  have hψ_prim : ψ.IsPrimitive := isPrimitive_inv χ.primitiveCharacter_isPrimitive
  have hqstar_le : (χ.conductor : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) := by
    have hle : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    exact (by exact_mod_cast hle : (χ.conductor : ℝ) ≤ (q : ℝ)).trans hq_le
  have hq_loss : 2 * Real.log (Real.log ((q : ℝ) + 4)) ≤
      (1 / 50 : ℝ) * Real.log (Real.log X) + 2 * Real.log 100 + 2 := by
    have hq4_le : (q : ℝ) + 4 ≤ 2 * Real.log X := by
      have h1 : (Real.log X) ^ (1 / 125 : ℝ) ≤ Real.log X := by
        nth_rw 2 [← Real.rpow_one (Real.log X)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hlogq4_pos : 0 < Real.log ((q : ℝ) + 4) := Real.log_pos (by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      linarith)
    have hlogq4_le : Real.log ((q : ℝ) + 4) ≤ Real.log (Real.log X) + 1 := by
      have h := Real.log_le_log (by positivity) hq4_le
      rw [Real.log_mul (by norm_num) hlogX_pos.ne'] at h
      have h2 : Real.log 2 ≤ 1 := by
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1)
      linarith
    have hlin := log_le_mul_add (ε := 1 / 100) (y := Real.log ((q : ℝ) + 4)) (by norm_num) hlogq4_pos
    rw [show (1 : ℝ) / (1 / 100 : ℝ) = 100 by norm_num] at hlin
    linarith
  have hL_low : -(7 / 10 : ℝ) * Real.log (Real.log X) - max C₁ (max C₂ C₃) ≤
      Real.log ‖ψ.LFunction (((1 + 1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
    have hllX_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
    by_cases ht1 : |t| ≤ 6
    · have h := hreg1 X hX_100 χ.conductor ψ hψ_prim hqstar_le t ht1
      linarith [le_max_left C₁ (max C₂ C₃)]
    · push Not at ht1
      by_cases ht2 : |t| ≤ Real.exp ((Real.log X) ^ (1 / 5 : ℝ))
      · have h := hreg2 X hX_100 χ.conductor ψ hqstar_le t ht1 ht2
        linarith [(le_max_left C₂ C₃).trans (le_max_right C₁ _)]
      · push Not at ht2
        have h := hreg3 X hX χ.conductor ψ hqstar_le t ht2 ht
        linarith [(le_max_right C₂ C₃).trans (le_max_right C₁ _)]
  have hllX_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
  dsimp only [C₀]
  linarith

/-- **Headline Theorem (`tt25_mu_uniform_nonpretentious`):**
Existential `c₀ > 0` packaging of `tt25_mu_uniform_nonpretentious_explicit` (with `c₀ = 1 / 4`). -/
theorem tt25_mu_uniform_nonpretentious :
    ∃ c₀ C₀ X₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
            c₀ * Real.log (Real.log X) - C₀ ≤
              pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
                (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X := by
  obtain ⟨C₀, X₀, hC₀, hX₀, hmain⟩ := tt25_mu_uniform_nonpretentious_explicit
  exact ⟨1 / 4, C₀, X₀, by norm_num, hC₀, hX₀, hmain⟩

/-- Uniform minimal squared pretentious distance `M(μ; T, Q)` (MRT15 Eq. (1.12) / TT25 Eq. (3.3)). -/
noncomputable def muUniformM (X T Q : ℝ) : ℝ :=
  sInf { d : ℝ | ∃ (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ Q ∧
    ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
      d = pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
        (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X }

/-- Helper converting a uniform `pretentiousDistSq` lower bound into `exp(-muUniformM)` decay. -/
private lemma exp_neg_muUniformM_of_lower {c₀ C₀ X : ℝ} (hX16 : 16 ≤ X)
    (hmain : ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
        c₀ * Real.log (Real.log X) - C₀ ≤
          pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
            (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X) :
    Real.exp (-muUniformM X (X ^ 2) ((Real.log X) ^ (1 / 125 : ℝ))) ≤
      Real.exp C₀ * (Real.log X) ^ (-c₀) := by
  have hlogX_gt1 : 1 < Real.log X := by
    have h16 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h16 hX16)
  have hlogX_pos : 0 < Real.log X := by linarith
  have hne : { d : ℝ | ∃ (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 ∧
        d = pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
          (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X }.Nonempty := by
    refine ⟨_, 1, le_refl 1, ?_, (1 : DirichletCharacter ℂ 1), 0, by positivity, rfl⟩
    simpa using Real.one_le_rpow hlogX_gt1.le (by norm_num : (0 : ℝ) ≤ 1 / 125)
  have hinf : c₀ * Real.log (Real.log X) - C₀ ≤ muUniformM X (X ^ 2) ((Real.log X) ^ (1 / 125 : ℝ)) := by
    refine le_csInf hne ?_
    rintro d ⟨q, hq1, hq_le, χ, t, ht, rfl⟩
    exact hmain q hq1 hq_le χ t ht
  calc Real.exp (-muUniformM X (X ^ 2) ((Real.log X) ^ (1 / 125 : ℝ)))
      ≤ Real.exp (C₀ + (-c₀) * Real.log (Real.log X)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp C₀ * (Real.log X) ^ (-c₀) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hlogX_pos, mul_comm (-c₀)]

/-- **Explicit-Exponent Power-Saving Decay Corollary (`tt25_mu_uniform_exp_neg_M_explicit`):**
`Real.exp (-muUniformM X (X ^ 2) ((Real.log X) ^ (1 / 125 : ℝ))) ≤ C₁ * (Real.log X) ^ (-(1 / 4 : ℝ))`. -/
theorem tt25_mu_uniform_exp_neg_M_explicit :
    ∃ C₁ X₀ : ℝ, 0 < C₁ ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        Real.exp (-muUniformM X (X ^ 2) ((Real.log X) ^ (1 / 125 : ℝ))) ≤
          C₁ * (Real.log X) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C₀, X₀, _, hX₀, hmain⟩ := tt25_mu_uniform_nonpretentious_explicit
  exact ⟨Real.exp C₀, X₀, Real.exp_pos C₀, hX₀, fun X hX =>
    exp_neg_muUniformM_of_lower (hX₀.trans hX) (hmain X hX)⟩

/-- **Master Bundle (`b22_tt25_nonpretentious_master_bundle`):**
Ready for direct import by `TT25-B` (`standalone-formalization`): provides shared absolute constants
`c₀ > 0`, `C₀ > 0`, `C₁ > 0`, `X₀ ≥ 16` simultaneously certifying both the pointwise uniform
pretentious distance lower bound and the `exp(-M(μ; X^2, (log X)^{1/125}))` power-saving decay. -/
theorem b22_tt25_nonpretentious_master_bundle :
    ∃ c₀ C₀ C₁ X₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < C₁ ∧ 16 ≤ X₀ ∧
      (∀ X : ℝ, X₀ ≤ X →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
            c₀ * Real.log (Real.log X) - C₀ ≤
              pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
                (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X) ∧
      (∀ X : ℝ, X₀ ≤ X →
        Real.exp (-muUniformM X (X ^ 2) ((Real.log X) ^ (1 / 125 : ℝ))) ≤
          C₁ * (Real.log X) ^ (-c₀)) := by
  obtain ⟨c₀, C₀, X₀, hc₀, hC₀, hX₀, hmain⟩ := tt25_mu_uniform_nonpretentious
  exact ⟨c₀, C₀, Real.exp C₀, X₀, hc₀, hC₀, Real.exp_pos C₀, hX₀, hmain, fun X hX =>
    exp_neg_muUniformM_of_lower (hX₀.trans hX) (hmain X hX)⟩

/-- **Power-Saving Decay Corollary (`tt25_mu_uniform_exp_neg_M`):**
Existential `c₀ > 0` corollary derived directly from `b22_tt25_nonpretentious_master_bundle`. -/
theorem tt25_mu_uniform_exp_neg_M :
    ∃ c₀ C₁ X₀ : ℝ, 0 < c₀ ∧ 0 < C₁ ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        Real.exp (-muUniformM X (X ^ 2) ((Real.log X) ^ (1 / 125 : ℝ))) ≤
          C₁ * (Real.log X) ^ (-c₀) := by
  obtain ⟨c₀, _, C₁, X₀, hc₀, _, hC₁, hX₀, _, hexp⟩ := b22_tt25_nonpretentious_master_bundle
  exact ⟨c₀, C₁, X₀, hc₀, hC₁, hX₀, hexp⟩

/-- Concrete non-vacuity witness for `Main`. -/
theorem b22_tt25_nonpretentious_witness :
    ∃ c₀ C₀ C₁ X₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < C₁ ∧ 16 ≤ X₀ ∧
      Real.exp (-muUniformM X₀ (X₀ ^ 2) ((Real.log X₀) ^ (1 / 125 : ℝ))) ≤
        C₁ * (Real.log X₀) ^ (-c₀) := by
  obtain ⟨c₀, C₀, C₁, X₀, hc₀, hC₀, hC₁, hX₀, _, hexp⟩ := b22_tt25_nonpretentious_master_bundle
  exact ⟨c₀, C₀, C₁, X₀, hc₀, hC₀, hC₁, hX₀, hexp X₀ le_rfl⟩

/-- Concrete `example` witness certifying non-vacuity of `b22_tt25_nonpretentious_master_bundle`. -/
example :
    ∃ c₀ C₀ C₁ X₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < C₁ ∧ 16 ≤ X₀ ∧
      Real.exp (-muUniformM X₀ (X₀ ^ 2) ((Real.log X₀) ^ (1 / 125 : ℝ))) ≤
        C₁ * (Real.log X₀) ^ (-c₀) :=
  b22_tt25_nonpretentious_witness

end BallotBessel.NonPretentious
