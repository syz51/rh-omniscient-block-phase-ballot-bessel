/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart1
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart2
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart4

set_option autoImplicit false

/-!
# Track 3D — RH Non-Pretentiousness of `μ` and `μ · χ` (`T3D_RHNonPretentious`)

Pure-Mathlib proof (assuming ONLY `RiemannHypothesis`, zero `sorry`, zero custom axioms) of:
1. `rh_mu_nonpretentious`: for every `A > 0`,
   `inf_{|t| ≤ X^A} D(μ, n^{it}; X)² ≥ (1/2) log log X - C_A`,
2. `rh_mu_chi_nonpretentious`: for every `q ≥ 1`, `χ : DirichletCharacter ℂ q`, and `A > 0`,
   `inf_{|t| ≤ X^A} D(μ, χ n^{it}; X)² ≥ c_q log log X - C_{q, A}` with `c_q > 0`.

Completely bypasses GRH, Granville–Soundararajan, Vinogradov–Korobov, and Siegel zeros.
-/

namespace HardGapBarrier1.ShellLowerBound

open Complex Real

/-- Elementary cosine bound `1 - cos u ≤ u ^ 2 / 2` for all `u : ℝ`. -/
lemma one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    have hpy := Real.sin_sq_add_cos_sq (u / 2)
    linarith
  have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

/-- Conjugation of `(p : ℂ) ^ ((t : ℂ) * I)` for `p ≠ 0`. -/
lemma conj_natCast_cpow_mul_I {p : ℕ} (hp : p ≠ 0) (t : ℝ) :
    starRingEnd ℂ ((p : ℂ) ^ ((t : ℂ) * I)) = (p : ℂ) ^ (-(t : ℂ) * I) := by
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp),
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp),
    ← Complex.exp_conj]
  congr 1
  simp only [map_mul, hlog, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Real part of `(p : ℂ) ^ (-(t : ℂ) * I)` equals `Real.cos (t * Real.log p)` for `p ≠ 0`. -/
lemma re_natCast_cpow_neg_mul_I {p : ℕ} (hp : p ≠ 0) (t : ℝ) :
    ((p : ℂ) ^ (-(t : ℂ) * I)).re = Real.cos (t * Real.log (p : ℝ)) := by
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp), hlog,
    show (Real.log (p : ℝ) : ℂ) * (-(t : ℂ) * I) = ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Triple-log domination: `7000 * log log log (|τ| + 16) + 50000 ≤ (1/10) * log log X + C₁`
uniformly for `X ≥ 16` and `4 ≤ |τ| ≤ C₀ * X ^ A`. -/
lemma triple_log_le_tenth_log_log {C₀ A : ℝ} (hC₀ : 0 < C₀) (hA : 0 < A) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ X : ℝ, 16 ≤ X → ∀ τ : ℝ, 4 ≤ |τ| → |τ| ≤ C₀ * X ^ A →
      7000 * Real.log (Real.log (Real.log (|τ| + 16))) + 50000 ≤
        (1 / 10 : ℝ) * Real.log (Real.log X) + C₁ := by
  set K : ℝ := max 2 (Real.log (C₀ + 16) + A)
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  set C₁ : ℝ := 50000 + 7000 * Real.log 70000 + (1 / 10 : ℝ) * Real.log K + 1
  refine ⟨C₁, by
    have : 0 ≤ Real.log 70000 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
    dsimp only [C₁]; linarith, fun X hX τ hτ4 hτX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX)
    rwa [Real.log_exp] at this
  have hL1_pos : 0 < Real.log (|τ| + 16) := Real.log_pos (by linarith)
  have hL1_gt2 : 2 < Real.log (|τ| + 16) := by
    have h20 : Real.exp 2 < |τ| + 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) h20
    rwa [Real.log_exp] at this
  have hL2_pos : 0 < Real.log (Real.log (|τ| + 16)) := Real.log_pos (by linarith)
  have hL1_le : Real.log (|τ| + 16) ≤ K * Real.log X := by
    have h1 : |τ| + 16 ≤ (C₀ + 16) * X ^ A := by
      have hXA : 1 ≤ X ^ A := Real.one_le_rpow (by linarith) hA.le
      nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hX_pos A).ne', Real.log_rpow hX_pos] at h2
    have hK_ge : Real.log (C₀ + 16) + A ≤ K := le_max_right _ _
    have hC0_nn : 0 ≤ Real.log (C₀ + 16) := Real.log_nonneg (by linarith)
    nlinarith
  have hL2_le : Real.log (Real.log (|τ| + 16)) ≤ Real.log K + Real.log (Real.log X) := by
    have := Real.log_le_log hL1_pos hL1_le
    rwa [Real.log_mul hK_pos.ne' (by linarith : Real.log X ≠ 0)] at this
  -- `7000 * log u ≤ (1/10) * u + 7000 * log 70000` for `u > 0`
  have hlog_lin : ∀ u : ℝ, 0 < u → 7000 * Real.log u ≤ (1 / 10 : ℝ) * u + 7000 * Real.log 70000 := by
    intro u hu
    have h1 := Real.log_le_sub_one_of_pos (show 0 < u / 70000 by positivity)
    rw [Real.log_div hu.ne' (by norm_num)] at h1
    linarith
  have hstep := hlog_lin (Real.log (Real.log (|τ| + 16))) hL2_pos
  dsimp only [C₁]; linarith

/-- Small-`t` pretentious distance bound: for `16 ≤ X` and `|t| ≤ (log X)^(-9/10)`,
`D(1, n^{it}; X)² ≤ (1/5) * log log X + 100`. -/
lemma pretentiousDistSq_one_small_t {X t : ℝ} (hX : 16 ≤ X)
    (ht : |t| ≤ (Real.log X) ^ (-(9 / 10 : ℝ))) :
    pretentiousDistSq (fun _ => (1 : ℂ)) (fun n => (n : ℂ) ^ ((t : ℂ) * I)) X ≤
      (1 / 5 : ℝ) * Real.log (Real.log X) + 100 := by
  have hX_pos : 0 < X := by linarith
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX)
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  have hloglogX_pos : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
  have hrew : pretentiousDistSq (fun _ => (1 : ℂ)) (fun n => (n : ℂ) ^ ((t : ℂ) * I)) X =
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) := by
    unfold pretentiousDistSq
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    rw [one_mul, conj_natCast_cpow_mul_I hpr.ne_zero t, re_natCast_cpow_neg_mul_I hpr.ne_zero t]
  rw [hrew]
  -- Helper: for any `Y ≥ 1` with `|t| * Real.log Y ≤ 1`,
  -- `∑_{p ≤ Y} (1 - cos(t log p)) / p ≤ 10`.
  have hsmall_block : ∀ Y : ℝ, 1 ≤ Y → |t| * Real.log Y ≤ 1 →
      ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
        (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) ≤ 10 := by
    intro Y hY1 hYt
    have hpt : ∀ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
        (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) ≤
        (|t| / 2) * (ArithmeticFunction.vonMangoldt p / (p : ℝ)) := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_le : (p : ℝ) ≤ Y := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (by linarith))
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log Y := Real.log_le_log hp_pos hp_le
      have htlp : |t| * Real.log (p : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hlogp_le (abs_nonneg t)).trans hYt
      have h1 := one_sub_cos_le_half_sq (t * Real.log (p : ℝ))
      have hsq : (t * Real.log (p : ℝ)) ^ 2 / 2 ≤ (|t| / 2) * Real.log (p : ℝ) := by
        rw [mul_pow, ← sq_abs t]
        have : |t| ^ 2 * Real.log (p : ℝ) ^ 2 = |t| * Real.log (p : ℝ) * (|t| * Real.log (p : ℝ)) := by ring
        rw [this]
        nlinarith [mul_nonneg (abs_nonneg t) hlogp_nn]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      calc (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ)
          ≤ ((|t| / 2) * Real.log (p : ℝ)) / (p : ℝ) := div_le_div_of_nonneg_right (h1.trans hsq) hp_pos.le
        _ = (|t| / 2) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    have hsub : (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime ⊆ Finset.Ioc 0 ⌊Y⌋₊ := fun p hp =>
      Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))).trans ?_
    rw [← Finset.mul_sum]
    have hm := (abs_le.mp (Mertens.sum_mangoldt_div_eq_log hY1)).2
    have hlog4 : Real.log 4 ≤ 2 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_gt_d9]
      exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp _)
    have ht_le1 : |t| ≤ 1 := ht.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
    calc (|t| / 2) * ∑ d ∈ Finset.Ioc 0 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ)
        ≤ (|t| / 2) * (Real.log Y + Real.log 4 + 4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = (|t| * Real.log Y) / 2 + (|t| / 2) * (Real.log 4 + 4) := by ring
      _ ≤ 1 / 2 + (1 / 2) * (2 + 4) := by nlinarith [abs_nonneg t]
      _ ≤ 10 := by norm_num
  by_cases htiny : |t| * Real.log X ≤ 1
  · exact (hsmall_block X (by linarith) htiny).trans (by linarith)
  · push Not at htiny
    have ht_pos : 0 < |t| := by
      by_contra h0; push Not at h0
      have : |t| = 0 := le_antisymm h0 (abs_nonneg t)
      rw [this, zero_mul] at htiny; linarith
    set Y : ℝ := Real.exp (1 / |t|)
    have hlogY : Real.log Y = 1 / |t| := Real.log_exp _
    have hY_le_X : Y ≤ X := by
      have h1 : 1 / |t| < Real.log X := (div_lt_iff₀ ht_pos).mpr (by linarith)
      calc Y = Real.exp (1 / |t|) := rfl
        _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr h1.le
        _ = X := Real.exp_log hX_pos
    have hlogY_ge : (Real.log X) ^ (9 / 10 : ℝ) ≤ Real.log Y := by
      rw [hlogY, le_div_iff₀ ht_pos]
      have hmul := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hlogX_pos.le (9 / 10 : ℝ))
      rw [← Real.rpow_add hlogX_pos, neg_add_cancel, Real.rpow_zero] at hmul
      linarith
    have hY_ge4 : 4 ≤ Y := by
      have hpow_ge : (1.5 : ℝ) ≤ (Real.log X) ^ (9 / 10 : ℝ) := by
        -- `Real.log X > 2`, and `2^(9/10) ≥ 1.5` because `2^9 = 512 > 1.5^10 = 57.66`!
        have h1 : (1.5 : ℝ) ^ (10 : ℕ) ≤ 2 ^ (9 : ℕ) := by norm_num
        have h2 : (1.5 : ℝ) ≤ (2 : ℝ) ^ (9 / 10 : ℝ) := by
          have hpow10 : ((1.5 : ℝ) ^ (10 : ℝ)) ≤ ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num), show (9 / 10 : ℝ) * 10 = 9 by norm_num]
            exact_mod_cast h1
          exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity)
            (by simpa [Real.rpow_natCast] using hpow10)
        exact h2.trans (Real.rpow_le_rpow (by norm_num) hlogX_gt2.le (by norm_num))
      have h4_le : (4 : ℝ) ≤ Real.exp 1.5 := by
        have h3 : (16 : ℝ) ≤ Real.exp 3 := by
          rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
          nlinarith [Real.exp_one_gt_d9]
        nlinarith [Real.exp_pos 1.5, show Real.exp 1.5 * Real.exp 1.5 = Real.exp 3 by rw [← Real.exp_add]; norm_num]
      exact h4_le.trans (Real.exp_le_exp.mpr (hpow_ge.trans (by rwa [← hlogY])))
    have hfl_le : ⌊Y⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hY_le_X
    set P_Y : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime
    set P_X : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
    have hsub_PY : P_Y ⊆ P_X := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hfl_le⟩, hp.2⟩
    rw [← Finset.sum_sdiff hsub_PY]
    have hpart1 : ∑ p ∈ P_Y, (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) ≤ 10 :=
      hsmall_block Y (by linarith) (by rw [hlogY]; field_simp [ht_pos.ne']; exact le_rfl)
    have hpart2 : ∑ p ∈ P_X \ P_Y, (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) ≤
        (1 / 5 : ℝ) * Real.log (Real.log X) + 90 := by
      have h1 : ∑ p ∈ P_X \ P_Y, (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) ≤
          2 * ((∑ p ∈ P_X, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ P_Y, (1 : ℝ) / (p : ℝ)) := by
        rw [← Finset.sum_sdiff hsub_PY, add_sub_cancel_right, Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hcos : -1 ≤ Real.cos (t * Real.log (p : ℝ)) := Real.neg_one_le_cos _
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        rw [show 2 * ((1 : ℝ) / (p : ℝ)) = 2 / (p : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hp_nn
      have hmX := (abs_le.mp (mertens_second_approx (by linarith : 4 ≤ X))).2
      have hmY := (abs_le.mp (mertens_second_approx hY_ge4)).1
      have hloglogY : (9 / 10 : ℝ) * Real.log (Real.log X) ≤ Real.log (Real.log Y) := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hlogX_pos (9 / 10 : ℝ)) hlogY_ge
        rwa [Real.log_rpow hlogX_pos] at this
      linarith
    linarith

/-- Positive lower bound on `‖L(σ, χ)‖` for `σ ∈ (1, 2]` (uniform in `σ`, depending only on `χ`). -/
lemma LFunction_real_strip_lower_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ c_χ : ℝ, 0 < c_χ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      c_χ ≤ ‖DirichletCharacter.LFunction χ (σ : ℂ)‖ := by
  by_cases hχ : χ = 1
  · subst hχ
    refine ⟨(1 / 2 : ℝ) ^ q.primeFactors.card, by positivity, fun σ hσ1 _ => ?_⟩
    have hre : 1 < ((σ : ℂ)).re := by simpa using hσ1
    rw [DirichletCharacter.LFunction_eq_LSeries 1 hre]
    have hchg := DirichletCharacter.LSeries_changeLevel (M := 1) (N := q) (one_dvd q) (1 : DirichletCharacter ℂ 1) hre
    have h1eq : DirichletCharacter.changeLevel (one_dvd q) (1 : DirichletCharacter ℂ 1) = (1 : DirichletCharacter ℂ q) :=
      map_one _
    rw [h1eq, DirichletCharacter.LSeries_modOne_eq, LSeries_one_eq_riemannZeta hre] at hchg
    rw [hchg, norm_mul, norm_prod]
    have hprod_ge : (1 / 2 : ℝ) ^ q.primeFactors.card ≤
        ∏ p ∈ q.primeFactors, ‖(1 : ℂ) - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-(σ : ℂ))‖ := by
      have hconst : (1 / 2 : ℝ) ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, (1 / 2 : ℝ) :=
        (Finset.prod_const (1 / 2 : ℝ)).symm
      rw [hconst]
      gcongr with p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have h1p : (1 : DirichletCharacter ℂ 1) p = 1 :=
        MulChar.one_apply (isUnit_of_subsingleton _)
      rw [h1p, one_mul]
      have hnorm_p : ‖(p : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 / 2 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hpr.pos)]
        simp only [neg_re, ofReal_re]
        rw [Real.rpow_neg (Nat.cast_nonneg p), inv_eq_one_div]
        have hpow : (2 : ℝ) ≤ (p : ℝ) ^ σ :=
          hp2.trans (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hσ1.le)
        exact one_div_le_one_div_of_le (by norm_num) hpow
      have hrev := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(σ : ℂ)))
      simp only [norm_one] at hrev
      linarith
    have hzeta_ge1 : 1 ≤ ‖riemannZeta (σ : ℂ)‖ := by
      have h1 := RiemannJensen.one_lt_re_riemannZeta hσ1
      exact h1.le.trans (Complex.re_le_norm _)
    calc (1 / 2 : ℝ) ^ q.primeFactors.card
        = 1 * (1 / 2 : ℝ) ^ q.primeFactors.card := (one_mul _).symm
      _ ≤ ‖riemannZeta (σ : ℂ)‖ * ∏ p ∈ q.primeFactors,
            ‖(1 : ℂ) - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-(σ : ℂ))‖ :=
          mul_le_mul hzeta_ge1 hprod_ge (by positivity) (norm_nonneg _)
  · have hcont : ContinuousOn (fun σ : ℝ => ‖DirichletCharacter.LFunction χ (σ : ℂ)‖) (Set.Icc 1 2) :=
      continuous_norm.comp_continuousOn
        (fun σ _ => ((DirichletCharacter.differentiableAt_LFunction χ (σ : ℂ) (Or.inr hχ)).continuousAt.comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt)
    obtain ⟨σ₀, hσ₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(1 : ℝ), by norm_num⟩ hcont
    have hnz : DirichletCharacter.LFunction χ (σ₀ : ℂ) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simpa using hσ₀.1)
    refine ⟨‖DirichletCharacter.LFunction χ (σ₀ : ℂ)‖, norm_pos_iff.mpr hnz, fun σ hσ1 hσ2 =>
      hmin ⟨hσ1.le, hσ2⟩⟩

/-- **Headline RH non-pretentiousness of `μ` (`rh_mu_nonpretentious`):**
Under `RiemannHypothesis`, for every `A > 0` there exists `C > 0` such that
`D(μ, n^{it}; X)² ≥ (1/2) * log log X - C` for all `X ≥ 16` and `|t| ≤ X^A`. -/
theorem rh_mu_nonpretentious (hRH : RiemannHypothesis) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X → ∀ t : ℝ, |t| ≤ X ^ A →
      (1 / 2 : ℝ) * Real.log (Real.log X) - C ≤
        pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
          (fun n => (n : ℂ) ^ ((t : ℂ) * I)) X := by
  obtain ⟨c_lo, _, hc_lo, _, hcomp⟩ := zeta_compact_strip_bounds
  obtain ⟨C₁, hC₁, htri⟩ := triple_log_le_tenth_log_log (C₀ := 1) (A := A) zero_lt_one hA
  set C : ℝ := 50 + max (-Real.log c_lo) C₁
  refine ⟨C, by dsimp only [C]; linarith [le_max_right (-Real.log c_lo) C₁], fun X hX t ht => ?_⟩
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX)
    rwa [Real.log_exp] at this
  have hloglogX_pos : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
  set σ : ℝ := 1 + 1 / Real.log X
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr (by linarith : 0 < Real.log X)]
  have hσ2 : σ ≤ 2 := by
    dsimp only [σ]; have : 1 / Real.log X ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
  have hrew : pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
      (fun n => (n : ℂ) ^ ((t : ℂ) * I)) X =
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)) := by
    unfold pretentiousDistSq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hμ : (ArithmeticFunction.moebius p : ℂ) = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime hpr]; norm_num
    dsimp only
    rw [hμ, conj_natCast_cpow_mul_I hpr.ne_zero t, neg_one_mul, Complex.neg_re, sub_neg_eq_add,
      re_natCast_cpow_neg_mul_I hpr.ne_zero t]; ring
  rw [hrew]
  have hm := (abs_le.mp (mertens_second_approx (by linarith : 4 ≤ X))).1
  have hcos := (abs_le.mp (prime_sum_cos_eq_log_zeta (by linarith : 4 ≤ X) t)).1
  have hzeta_lo : -(1 / 10 : ℝ) * Real.log (Real.log X) - max (-Real.log c_lo) C₁ ≤
      Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ := by
    by_cases ht4 : |t| ≤ 4
    · have hlo := (hcomp σ t hσ1 hσ2 ht4).1
      have hlog_lo : Real.log c_lo ≤ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ :=
        Real.log_le_log hc_lo hlo
      linarith [le_max_left (-Real.log c_lo) C₁]
    · push Not at ht4
      have hlit := (abs_le.mp (rh_log_zeta_littlewood hRH hσ1.le hσ2 ht4.le)).1
      have htri' := htri X hX t ht4.le (by simpa using ht)
      linarith [le_max_right (-Real.log c_lo) C₁]
  dsimp only [C]; linarith

/-- For any Dirichlet character `χ (mod q)` and `n : ℕ`, `starRingEnd ℂ (χ n) = (χ⁻¹) n`. -/
lemma dirichletChar_conj_eq_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    starRingEnd ℂ (χ n) = (χ⁻¹) n := by
  by_cases hu : IsUnit (n : ZMod q)
  · rcases hu with ⟨u, hu⟩
    have hnorm : ‖χ n‖ = 1 := by
      have hpow : (χ n) ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      have h1 : ‖χ n‖ ^ Fintype.card (ZMod q)ˣ = 1 := by rw [← norm_pow, hpow, norm_one]
      have hne : Fintype.card (ZMod q)ˣ ≠ 0 := Fintype.card_ne_zero
      exact (pow_left_inj₀ (norm_nonneg (χ n)) zero_le_one hne).mp (by simpa using h1)
    have hinv : (χ⁻¹) n = (χ n)⁻¹ := by
      have hmul : (χ⁻¹) (n : ZMod q) * χ (n : ZMod q) = 1 := by
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (hu ▸ u.isUnit)]
      exact eq_inv_of_mul_eq_one_left hmul
    have hns : Complex.normSq (χ n) = 1 := by rw [← Complex.sq_norm, hnorm, one_pow]
    rw [hinv, Complex.inv_def, hns]; simp
  · rw [MulChar.map_nonunit χ hu, MulChar.map_nonunit χ⁻¹ hu, map_zero]

/-- **Headline RH non-pretentiousness of `μ · χ` (`rh_mu_chi_nonpretentious`):**
Under `RiemannHypothesis`, for EVERY `q ≥ 1`, `χ : DirichletCharacter ℂ q`, and `A > 0`,
there exist `c > 0` and `C > 0` such that
`D(μ, χ n^{it}; X)² ≥ c * log log X - C` for all `X ≥ 16` and `|t| ≤ X^A`. -/
theorem rh_mu_chi_nonpretentious (hRH : RiemannHypothesis) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {A : ℝ} (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X : ℝ, 16 ≤ X → ∀ t : ℝ, |t| ≤ X ^ A →
      c * Real.log (Real.log X) - C ≤
        pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
          (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X := by
  set m : ℕ := Fintype.card (ZMod q)ˣ
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  set χ' : DirichletCharacter ℂ q := χ⁻¹
  obtain ⟨c_χ, hc_χ, hL_lo⟩ := LFunction_real_strip_lower_bound χ'
  obtain ⟨_, c_hi, _, hc_hi, hcomp⟩ := zeta_compact_strip_bounds
  obtain ⟨C₁, hC₁, htri⟩ := triple_log_le_tenth_log_log (C₀ := 2 * (m : ℝ)) (A := A) (by positivity) hA
  set c : ℝ := 1 / (40 * (m : ℝ) ^ 2)
  set C : ℝ := 200 + max (-Real.log c_χ) (max (Real.log c_hi) C₁) + 2 * (q.primeFactors.card : ℝ)
  refine ⟨c, C, by positivity, by
    have h0 : 0 ≤ max (-Real.log c_χ) (max (Real.log c_hi) C₁) :=
      le_trans (le_trans hC₁.le (le_max_right _ _)) (le_max_right _ _)
    dsimp only [C]; positivity, fun X hX t ht => ?_⟩
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX)
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  have hloglogX_pos : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
  set σ : ℝ := 1 + 1 / Real.log X
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX_pos]
  have hσ2 : σ ≤ 2 := by
    dsimp only [σ]; have : 1 / Real.log X ≤ 1 := (div_le_one hlogX_pos).mpr (by linarith); linarith
  set P : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  have hrew : pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
      (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * I)) X =
      ∑ p ∈ P, (1 + (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) := by
    unfold pretentiousDistSq
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hμ : (ArithmeticFunction.moebius p : ℂ) = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime hpr]; norm_num
    dsimp only
    rw [hμ, map_mul, dirichletChar_conj_eq_inv χ p, conj_natCast_cpow_mul_I hpr.ne_zero t,
      neg_one_mul, Complex.neg_re, sub_neg_eq_add]
  rw [hrew]
  have hm : -22 ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X) :=
    (abs_le.mp (mertens_second_approx (by linarith : 4 ≤ X))).1
  by_cases hsmall : |t| ≤ (Real.log X) ^ (-(9 / 10 : ℝ))
  · -- Case 1: small `|t|`; use pointwise `one_add_re_le_two_mul_add` + `L(σ, χ')` lower bound
    have hsum_tri : ∑ p ∈ P, (1 + (χ' p).re) / (p : ℝ) ≤
        2 * (∑ p ∈ P, (1 + (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)) +
        2 * pretentiousDistSq (fun _ => (1 : ℂ)) (fun n => (n : ℂ) ^ ((t : ℂ) * I)) X := by
      unfold pretentiousDistSq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hc : χ' p = 0 ∨ ‖χ' p‖ = 1 := by
        by_cases hu : IsUnit (p : ZMod q)
        · right
          rcases hu with ⟨u, hu⟩
          have hpow : (χ' p) ^ m = 1 := by
            rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
          have h1 : ‖χ' p‖ ^ m = 1 := by rw [← norm_pow, hpow, norm_one]
          exact pow_left_inj₀ (norm_nonneg _) zero_le_one hm_pos.ne' |>.mp (by simpa using h1)
        · left; exact MulChar.map_nonunit χ' hu
      have hw : ‖(p : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hpr.pos)]
        simp
      have hpt := one_add_re_le_two_mul_add hc hw
      rw [one_mul, conj_natCast_cpow_mul_I hpr.ne_zero t]
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      rw [show 2 * ((1 + (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)) +
          2 * ((1 - ((p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)) =
          (2 * (1 + (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re) + 2 * (1 - ((p : ℂ) ^ (-(t : ℂ) * I)).re)) / (p : ℝ) by ring]
      exact div_le_div_of_nonneg_right hpt hp_nn
    have hchi0 := (abs_le.mp (prime_sum_chi_eq_log_L χ' (by linarith : 4 ≤ X) 0)).1
    have hchi0_simp : ∑ p ∈ P, (χ' p * (p : ℂ) ^ (-((0 : ℝ) : ℂ) * I)).re / (p : ℝ) =
        ∑ p ∈ P, (χ' p).re / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp
    rw [hchi0_simp] at hchi0
    have hL_ge : Real.log c_χ ≤ Real.log ‖DirichletCharacter.LFunction χ' ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)‖ := by
      simpa using Real.log_le_log hc_χ (hL_lo σ hσ1 hσ2)
    have hsum_split : ∑ p ∈ P, (1 + (χ' p).re) / (p : ℝ) =
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P, (χ' p).re / (p : ℝ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => by ring
    have hsm := pretentiousDistSq_one_small_t hX hsmall
    have hc_le : c ≤ 3 / 10 := by
      dsimp only [c]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hmax1 : -Real.log c_χ ≤ max (-Real.log c_χ) (max (Real.log c_hi) C₁) := le_max_left _ _
    have hmax_nn : 0 ≤ max (-Real.log c_χ) (max (Real.log c_hi) C₁) :=
      le_trans (le_trans hC₁.le (le_max_right _ _)) (le_max_right _ _)
    have hL_ge' : Real.log c_χ ≤ Real.log ‖DirichletCharacter.LFunction χ' (((1 + 1 / Real.log X : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)‖ := hL_ge
    dsimp only [C]
    nlinarith
  · -- Case 2: `|t| > (log X)^(-9/10)`; raise `(-χ'(p) p^{-it})` to the `2m`-th power!
    push Not at hsmall
    set τ : ℝ := 2 * (m : ℝ) * t
    have hτ_gt : (Real.log X) ^ (-(9 / 10 : ℝ)) < |τ| := by
      dsimp only [τ]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
      nlinarith [abs_nonneg t]
    have hτ_le : |τ| ≤ (2 * (m : ℝ)) * X ^ A := by
      dsimp only [τ]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
      nlinarith
    have hpow_sum : (∑ p ∈ P, (1 - Real.cos (τ * Real.log (p : ℝ))) / (p : ℝ)) - 2 * (q.primeFactors.card : ℝ) ≤
        4 * (m : ℝ) ^ 2 * ∑ p ∈ P, (1 + (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) := by
      have hsub_le : ∑ p ∈ P, (1 - Real.cos (τ * Real.log (p : ℝ))) / (p : ℝ) ≤
          (∑ p ∈ P, 4 * (m : ℝ) ^ 2 * ((1 + (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ))) +
          ∑ p ∈ P.filter (fun p => p ∣ q), (2 : ℝ) := by
        rw [Finset.sum_filter (s := P), ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        by_cases hdvd : p ∣ q
        · simp only [hdvd, ↓reduceIte]
          have h1 : (1 - Real.cos (τ * Real.log (p : ℝ))) / (p : ℝ) ≤ 2 := by
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.pos
            calc (1 - Real.cos (τ * Real.log (p : ℝ))) / (p : ℝ)
                ≤ 2 / (p : ℝ) := div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (τ * Real.log (p : ℝ))]) hp_pos.le
              _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hp1
              _ = 2 := div_one 2
          have h2 : 0 ≤ 4 * (m : ℝ) ^ 2 * ((1 + (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)) := by
            have hre_le : ‖χ' p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ≤ 1 := by
              rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
              simpa using χ'.norm_le_one p
            have hre1 : -1 ≤ (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re := by
              linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hre_le)).1]
            exact mul_nonneg (by positivity) (div_nonneg (by linarith) hp_pos.le)
          linarith
        · simp only [hdvd, ↓reduceIte, add_zero]
          have hcop : Nat.Coprime p q := hpr.coprime_iff_not_dvd.mpr hdvd
          have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
          rcases hu with ⟨u, hu⟩
          have hχ_pow : (χ' p) ^ m = 1 := by
            rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
          have hχ_norm : ‖χ' p‖ = 1 := by
            have h1 : ‖χ' p‖ ^ m = 1 := by rw [← norm_pow, hχ_pow, norm_one]
            exact pow_left_inj₀ (norm_nonneg _) zero_le_one hm_pos.ne' |>.mp (by simpa using h1)
          set z : ℂ := -(χ' p * (p : ℂ) ^ (-(t : ℂ) * I))
          have hz_norm : ‖z‖ = 1 := by
            dsimp only [z]
            rw [norm_neg, norm_mul, hχ_norm, one_mul, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
            simp
          have hz_pow : z ^ (2 * m) = Complex.exp ((-(τ * Real.log (p : ℝ)) : ℝ) * I) := by
            dsimp only [z]
            rw [neg_pow, pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul,
              mul_pow, pow_mul' (χ' p) 2 m, hχ_pow, one_pow, one_mul]
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpr.ne_zero),
              ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p),
              ← Complex.exp_nat_mul]
            congr 1; dsimp only [τ]; push_cast; ring
          have hpt := one_sub_re_pow_le hz_norm (2 * m)
          rw [hz_pow, Complex.exp_ofReal_mul_I_re, Real.cos_neg] at hpt
          have hz_re : 1 - z.re = 1 + (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re := by
            dsimp only [z]; rw [Complex.neg_re]; ring
          rw [hz_re] at hpt
          rw [show 4 * (m : ℝ) ^ 2 * ((1 + (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)) =
            (((2 * m : ℕ) : ℝ) ^ 2 * (1 + (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re)) / (p : ℝ) by push_cast; ring]
          exact div_le_div_of_nonneg_right hpt hp_pos.le
      have hcard_le : ∑ _p ∈ P.filter (fun p => p ∣ q), (2 : ℝ) ≤ 2 * (q.primeFactors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hsub : P.filter (fun p => p ∣ q) ⊆ q.primeFactors := fun p hp => by
          rw [Finset.mem_filter] at hp
          exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp.1).2, hp.2, NeZero.ne q⟩
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) (by norm_num)
      rw [← Finset.mul_sum] at hsub_le
      linarith
    have hcos := (abs_le.mp (prime_sum_cos_eq_log_zeta (by linarith : 4 ≤ X) τ)).2
    have hzeta_hi : Real.log ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        (9 / 10 : ℝ) * Real.log (Real.log X) + max (Real.log c_hi) C₁ := by
      by_cases hτ4 : |τ| ≤ 4
      · have hhi := (hcomp σ τ hσ1 hσ2 hτ4).2
        have hden_ge : |τ| ≤ ‖((σ - 1 : ℝ) : ℂ) + (τ : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm (((σ - 1 : ℝ) : ℂ) + (τ : ℂ) * I)
          simpa using this
        have hτ_pos : 0 < |τ| := lt_trans (Real.rpow_pos_of_pos hlogX_pos _) hτ_gt
        have hzeta_le : ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ c_hi / |τ| :=
          hhi.trans (div_le_div_of_nonneg_left hc_hi.le hτ_pos hden_ge)
        have hnorm_pos : 0 < ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ :=
          norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
        have hlog1 := Real.log_le_log hnorm_pos hzeta_le
        rw [Real.log_div hc_hi.ne' hτ_pos.ne'] at hlog1
        have hlogτ : -(9 / 10 : ℝ) * Real.log (Real.log X) ≤ Real.log |τ| := by
          have := Real.log_le_log (Real.rpow_pos_of_pos hlogX_pos _) hτ_gt.le
          rwa [Real.log_rpow hlogX_pos] at this
        linarith [le_max_left (Real.log c_hi) C₁]
      · push Not at hτ4
        have hlit := (abs_le.mp (rh_log_zeta_littlewood hRH hσ1.le hσ2 hτ4.le)).2
        have htri' := htri X hX τ hτ4.le hτ_le
        linarith [le_max_right (Real.log c_hi) C₁]
    have hsplit_cos : ∑ p ∈ P, (1 - Real.cos (τ * Real.log (p : ℝ))) / (p : ℝ) =
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ P, Real.cos (τ * Real.log (p : ℝ)) / (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsplit_cos] at hpow_sum
    have h4m2_ge1 : 1 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
    have hmax2 : max (Real.log c_hi) C₁ ≤ max (-Real.log c_χ) (max (Real.log c_hi) C₁) := le_max_right _ _
    have hnum_ge : (1 / 10 : ℝ) * Real.log (Real.log X) - (42 + max (Real.log c_hi) C₁ + 2 * (q.primeFactors.card : ℝ)) ≤
        4 * (m : ℝ) ^ 2 * ∑ p ∈ P, (1 + (χ' p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum_ge (by positivity : 0 ≤ 4 * (m : ℝ) ^ 2)
    rw [mul_div_cancel_left₀ _ (by positivity : (4 * (m : ℝ) ^ 2) ≠ 0)] at hdiv
    have hrew_l : ((1 / 10 : ℝ) * Real.log (Real.log X) - (42 + max (Real.log c_hi) C₁ + 2 * (q.primeFactors.card : ℝ))) /
        (4 * (m : ℝ) ^ 2) =
        c * Real.log (Real.log X) - (42 + max (Real.log c_hi) C₁ + 2 * (q.primeFactors.card : ℝ)) / (4 * (m : ℝ) ^ 2) := by
      dsimp only [c]; ring
    rw [hrew_l] at hdiv
    have hC_ge : (42 + max (Real.log c_hi) C₁ + 2 * (q.primeFactors.card : ℝ)) / (4 * (m : ℝ) ^ 2) ≤ C := by
      have hnn : 0 ≤ 42 + max (Real.log c_hi) C₁ + 2 * (q.primeFactors.card : ℝ) := by
        have : 0 ≤ max (Real.log c_hi) C₁ := le_trans hC₁.le (le_max_right _ _)
        positivity
      calc _ ≤ (42 + max (Real.log c_hi) C₁ + 2 * (q.primeFactors.card : ℝ)) / 1 :=
            div_le_div_of_nonneg_left hnn zero_lt_one h4m2_ge1
        _ = 42 + max (Real.log c_hi) C₁ + 2 * (q.primeFactors.card : ℝ) := div_one _
        _ ≤ C := by dsimp only [C]; linarith
    linarith

/-- Non-vacuity witness for `T3D_RHNonPretentious`. -/
example (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X → ∀ t : ℝ, |t| ≤ X ^ (1 : ℝ) →
      (1 / 2 : ℝ) * Real.log (Real.log X) - C ≤
        pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
          (fun n => (n : ℂ) ^ ((t : ℂ) * I)) X :=
  rh_mu_nonpretentious hRH zero_lt_one

end HardGapBarrier1.ShellLowerBound
