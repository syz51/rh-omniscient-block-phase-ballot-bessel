/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.BFHExplicitWindow
import MicroWindow.SeamC.BFHMomentsDiscAndReal
import HardGapBarrier1.SubharmonicDisk.T3C_OverlapAndHolder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Pillar 2A: RH-Only Bottom-Sliver Two-Regime Tail

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero `HardGap`) two-regime
Soundararajan-cutoff moment argument proving `W_delta σ t ≤ 4 log T` and
`P_cont T {W_delta σ > V} ≤ C_t exp(-10 V)` for `V ∈ [10^5 L₃, 4 log T]` on `σ ∈ [(1/4) L₂⁻², 3/2]`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1 (w_lambda)
open MicroWindow.SeamC
  (W_delta P_x Q_sq_x S_x Z_lam Z_lam_nonneg Z_lam_anti Z_lam_le_log_one_add_inv
   c_prime c_primeSq primeSet primeSet_prime E_cont P_cont markov_cont
   W_delta_le_prime_sq_uniform bfh_lemma23_general_variance bfh_lemma25_cont_moment
   b_delta abs_b_delta_prime_add_one_le w_lambda_le_uniform
   b_delta_prime_mul_rpow b_delta_prime_sq_mul_rpow g_lambda_mul_exp_neg g_lambda_bounds)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Private Helpers: Variance Ceiling, Pointwise Littlewood Ceiling & Two-Regime Tail -/

private lemma sum_inv_sq_primeSet_le_two (x : ℝ) :
    ∑ p ∈ primeSet x, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 := by
  have hsub : primeSet x ⊆ Finset.Icc 2 (max 2 ⌊x⌋₊) := fun p hp =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
      le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 (le_max_right _ _)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have hstrong : ∀ M : ℕ, 2 ≤ M →
      ∑ n ∈ Finset.Icc 2 M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 - 1 / (M : ℝ) := fun M hM => by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ihm =>
      rw [show Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ihm, show m + 1 - 1 = m by omega]; ring
  refine (Finset.sum_le_sum fun n hn => ?_).trans (by
    rw [hstrong _ (le_max_left 2 _)]; linarith [show (0 : ℝ) ≤ 1 / ((max 2 ⌊x⌋₊ : ℕ) : ℝ) by positivity])
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
  have hsub1 : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
    field_simp [hn_pos.ne', hnm1_pos.ne']; ring
  rw [hcast, hsub1]
  exact one_div_le_one_div_of_le (mul_pos hnm1_pos hn_pos) (by nlinarith)

private lemma one_div_fifty_le_exp_neg_three : (1 / 50 : ℝ) ≤ Real.exp (-3) := by
  rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by norm_num) (Real.exp_pos 3)]
  have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
    _ ≤ 50 := by norm_num

private lemma Z_lam_le_small_of_ge_six {u : ℝ} (hu : 6 ≤ u) : Z_lam u ≤ 1 / 100 := by
  unfold Z_lam
  have he6 : Real.exp (-6) ≤ 1 / 400 := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos 6) (by norm_num)]
    calc (400 : ℝ) ≤ (2.718 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  have heu : Real.exp (-u) ≤ 1 / 400 := (Real.exp_le_exp.mpr (by linarith)).trans he6
  have hden : 0 < 1 - Real.exp (-u) := by linarith
  have h1 : 1 / (1 - Real.exp (-u)) ≤ 1 + 1 / 100 := (div_le_iff₀ hden).mpr (by linarith)
  exact (Real.log_le_log (one_div_pos.mpr hden) h1).trans
    ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))

private lemma bottom_sliver_variance_bound_general {x σ L₃ Zmax : ℝ}
    (hx : Real.exp 6 ≤ x) (hσ_lo : (1 / 4 : ℝ) * Real.exp (-(2 * L₃)) ≤ σ) (_hσ_hi : σ ≤ 3 / 2)
    (hL₃ : 2 ≤ L₃) (hZmax_nn : 0 ≤ Zmax) (hZ_le : Z_lam (σ * Real.log x) ≤ Zmax) :
    (∑ p ∈ primeSet x, ‖c_prime x σ p‖ ^ 2 / (p : ℝ)) +
      (∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x σ p‖ ^ 2 / ((p : ℝ) ^ 2)) ≤
      2 * L₃ + 100 + 80 * (11 + 2 * Zmax) ^ 2 := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  have hlogx_ge6 : 6 ≤ Real.log x := by
    rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hx
  have hsq_var : ∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x σ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤
      2 * (11 + 2 * Zmax) ^ 2 := by
    have hterm : ∀ p ∈ primeSet (Real.sqrt x),
        ‖c_primeSq x σ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ (11 + 2 * Zmax) ^ 2 * (1 / ((p : ℝ) ^ 2)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_le : (p : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
      have hp2_le : (p : ℝ) ^ 2 ≤ x := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2
        rwa [Real.sq_sqrt (le_trans (Real.exp_pos 6).le hx)] at this
      have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log x :=
        div_pos (by exact mul_pos two_pos (Real.log_pos (by exact_mod_cast hpr.one_lt))) (by linarith)
      have hu1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
        rw [div_le_one (by linarith)]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have h1 := Real.log_le_log (pow_pos hp_pos 2) hp2_le
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hσlog_pos : 0 < σ * Real.log x := mul_pos hσ_pos (by linarith)
      have hw_nn : 0 ≤ w_lambda (σ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) := by
        rw [← g_lambda_mul_exp_neg]
        exact mul_nonneg (g_lambda_bounds hσlog_pos hu0 hu1).1 (Real.exp_pos _).le
      have hw_le : w_lambda (σ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) ≤ 11 + Zmax := by
        have h1 := w_lambda_le_uniform hσlog_pos hu0 hu1
        have h2 : 2 * (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 := by
          nlinarith [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
        have hZ0 := Z_lam_nonneg hσlog_pos
        nlinarith
      have hnorm : ‖c_primeSq x σ p‖ ≤ 11 + 2 * Zmax := by
        unfold c_primeSq
        rw [b_delta_prime_sq_mul_rpow hpr hp2_le, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hw_nn]
        linarith
      rw [show (11 + 2 * Zmax) ^ 2 * (1 / ((p : ℝ) ^ 2)) = (11 + 2 * Zmax) ^ 2 / ((p : ℝ) ^ 2) by ring]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
    calc ∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x σ p‖ ^ 2 / ((p : ℝ) ^ 2)
        ≤ ∑ p ∈ primeSet (Real.sqrt x), (11 + 2 * Zmax) ^ 2 * (1 / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hterm
      _ = (11 + 2 * Zmax) ^ 2 * ∑ p ∈ primeSet (Real.sqrt x), 1 / ((p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ (11 + 2 * Zmax) ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_primeSet_le_two _) (by positivity)
      _ = 2 * (11 + 2 * Zmax) ^ 2 := by ring
  have hp_var : ∑ p ∈ primeSet x, ‖c_prime x σ p‖ ^ 2 / (p : ℝ) ≤
      2 * L₃ + 100 + 78 * (11 + 2 * Zmax) ^ 2 := by
    by_cases hσh : σ ≤ 1 / 2
    · have hb := bfh_lemma23_general_variance hx le_rfl hσ_pos hσh
      have hlog_min : Real.log (min (Real.log x) (1 / σ)) ≤ 2 * L₃ + 2 := by
        have h1 : min (Real.log x) (1 / σ) ≤ 4 * Real.exp (2 * L₃) := by
          refine (min_le_right _ _).trans ?_
          rw [div_le_iff₀ hσ_pos]
          have hmul := mul_le_mul_of_nonneg_right hσ_lo (show (0 : ℝ) ≤ 4 * Real.exp (2 * L₃) by positivity)
          have hcancel : (1 / 4 : ℝ) * Real.exp (-(2 * L₃)) * (4 * Real.exp (2 * L₃)) = 1 := by
            rw [show (1 / 4 : ℝ) * Real.exp (-(2 * L₃)) * (4 * Real.exp (2 * L₃)) =
              Real.exp (-(2 * L₃)) * Real.exp (2 * L₃) by ring, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
          linarith
        calc Real.log (min (Real.log x) (1 / σ))
            ≤ Real.log (4 * Real.exp (2 * L₃)) := Real.log_le_log (lt_min (by linarith) (one_div_pos.mpr hσ_pos)) h1
          _ = Real.log 4 + 2 * L₃ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
          _ ≤ 2 * L₃ + 2 := by
              have h4 : Real.log 4 ≤ 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
              linarith
      have hZ0 := Z_lam_nonneg (by positivity : 0 < σ * Real.log x)
      have hsq : (10 + 2 * Z_lam (σ * Real.log x)) ^ 2 ≤ (11 + 2 * Zmax) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
    · push Not at hσh
      have hterm : ∀ p ∈ primeSet x,
          ‖c_prime x σ p‖ ^ 2 / (p : ℝ) ≤ (11 + 2 * Zmax) ^ 2 * (1 / ((p : ℝ) ^ 2)) := fun p hp => by
        have hpr := primeSet_prime _ p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hpx : (p : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith [Real.exp_pos 6]))
        have hb := (abs_b_delta_prime_add_one_le hpr hpx hσ_pos).1
        have hlu : Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr (Real.log_le_log hp_pos hpx)
        have hlu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (by linarith)
        have hZ0 := Z_lam_nonneg (by positivity : 0 < σ * Real.log x)
        have habs_b : |b_delta p x σ| ≤ 11 + 2 * Zmax := by
          have h1 := (abs_le.mp hb).1; have h2 := (abs_le.mp hb).2
          rw [abs_le]; constructor <;> nlinarith
        have hp_pow : ((p : ℝ) ^ (-σ)) ^ 2 ≤ 1 / (p : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_le) (by push_cast; linarith)
        unfold c_prime
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), mul_pow]
        have hbsq : |b_delta p x σ| ^ 2 ≤ (11 + 2 * Zmax) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_b 2
        calc |b_delta p x σ| ^ 2 * ((p : ℝ) ^ (-σ)) ^ 2 / (p : ℝ)
            ≤ (11 + 2 * Zmax) ^ 2 * (1 / (p : ℝ)) / (p : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul hbsq hp_pow (sq_nonneg _) (by positivity)) hp_pos.le
          _ = (11 + 2 * Zmax) ^ 2 * (1 / ((p : ℝ) ^ 2)) := by ring
      calc ∑ p ∈ primeSet x, ‖c_prime x σ p‖ ^ 2 / (p : ℝ)
          ≤ ∑ p ∈ primeSet x, (11 + 2 * Zmax) ^ 2 * (1 / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hterm
        _ = (11 + 2 * Zmax) ^ 2 * ∑ p ∈ primeSet x, 1 / ((p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ (11 + 2 * Zmax) ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_primeSet_le_two _) (by positivity)
        _ ≤ 2 * L₃ + 100 + 78 * (11 + 2 * Zmax) ^ 2 := by nlinarith
  linarith

private lemma abs_S_x_le_of_Z_lam {x σ t Zmax : ℝ} (hx : 2 ≤ x) (hσ : 0 < σ)
    (hZmax_nn : 0 ≤ Zmax) (hZ_le : Z_lam (σ * Real.log x) ≤ Zmax) :
    |S_x x σ t| ≤ (18 + 2 * Zmax) * x := by
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hZ0 := Z_lam_nonneg (mul_pos hσ hlogx)
  have hP : ‖P_x x σ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (11 + Zmax) * x := by
    unfold P_x; refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ primeSet x,
        ‖c_prime x σ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 11 + Zmax := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (by linarith))
      have hu0 : 0 < Real.log (p : ℝ) / Real.log x := div_pos (Real.log_pos (by exact_mod_cast hpr.one_lt)) hlogx
      have hu1 : Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one hlogx).mpr (Real.log_le_log (by exact_mod_cast hpr.pos) hpx)
      have hw_nn : 0 ≤ w_lambda (σ * Real.log x) (Real.log (p : ℝ) / Real.log x) := by
        rw [← g_lambda_mul_exp_neg]; exact mul_nonneg (g_lambda_bounds (mul_pos hσ hlogx) hu0 hu1).1 (Real.exp_pos _).le
      have hw_le : w_lambda (σ * Real.log x) (Real.log (p : ℝ) / Real.log x) ≤ 11 + Zmax := by
        have h1 := w_lambda_le_uniform (mul_pos hσ hlogx) hu0 hu1
        nlinarith [sq_nonneg (Real.log (p : ℝ) / Real.log x - 1 / 2)]
      have hcp : ‖c_prime x σ p‖ ≤ 11 + Zmax := by
        unfold c_prime; rw [b_delta_prime_mul_rpow hpr hpx, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg hw_nn]; exact hw_le
      have hnp : ‖(p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hpr.pos]
        simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by norm_num)
      rw [norm_mul]; nlinarith [norm_nonneg (c_prime x σ p)]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((primeSet x).card : ℝ) ≤ x := by
      have hsub : primeSet x ⊆ Finset.Icc 1 ⌊x⌋₊ := fun p hp =>
        Finset.mem_Icc.mpr ⟨(primeSet_prime _ p hp).one_le, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
      have hle : ((primeSet x).card : ℝ) ≤ ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      exact hle.trans (by simpa using Nat.floor_le (by linarith : (0 : ℝ) ≤ x))
    nlinarith
  have hQ : ‖Q_sq_x x σ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (6 + Zmax) * x := by
    unfold Q_sq_x; refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ primeSet (Real.sqrt x),
        ‖c_primeSq x σ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 6 + Zmax := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_le : (p : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
      have hp2_le : (p : ℝ) ^ 2 ≤ x := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2; rwa [Real.sq_sqrt (by linarith)] at this
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log x :=
        div_pos (mul_pos two_pos (Real.log_pos (by exact_mod_cast hpr.one_lt))) hlogx
      have hu1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
        rw [div_le_one hlogx]
        have h1 := Real.log_le_log (pow_pos hp_pos 2) hp2_le
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hw_nn : 0 ≤ w_lambda (σ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) := by
        rw [← g_lambda_mul_exp_neg]; exact mul_nonneg (g_lambda_bounds (mul_pos hσ hlogx) hu0 hu1).1 (Real.exp_pos _).le
      have hw_le : w_lambda (σ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) ≤ 11 + Zmax := by
        have h1 := w_lambda_le_uniform (mul_pos hσ hlogx) hu0 hu1
        have h2 : 2 * (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 := by
          nlinarith [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
        nlinarith
      have hcp : ‖c_primeSq x σ p‖ ≤ 6 + Zmax := by
        unfold c_primeSq; rw [b_delta_prime_sq_mul_rpow hpr hp2_le, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hw_nn]; linarith
      have hnp : ‖((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pow_pos hpr.pos)]
        simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_pow 2 p hpr.pos) (by norm_num)
      rw [norm_mul]; nlinarith [norm_nonneg (c_primeSq x σ p)]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((primeSet (Real.sqrt x)).card : ℝ) ≤ x := by
      have hsub : primeSet (Real.sqrt x) ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ := fun p hp =>
        Finset.mem_Icc.mpr ⟨(primeSet_prime _ p hp).one_le, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
      have hrt : Real.sqrt x ≤ x := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hle : ((primeSet (Real.sqrt x)).card : ℝ) ≤ ((Finset.Icc 1 ⌊Real.sqrt x⌋₊).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      exact hle.trans (le_trans (by simpa using Nat.floor_le (by positivity : (0 : ℝ) ≤ Real.sqrt x)) hrt)
    nlinarith
  unfold S_x
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by linarith))

private lemma factorial_le_pow_self (q : ℕ) : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by
  exact_mod_cast Nat.factorial_le_pow q

private lemma bottom_sliver_markov_core {C_U C_mv T σ V x Zmax VarMax : ℝ} {q : ℕ}
    (hRH : RiemannHypothesis) (hCmv : 0 < C_mv)
    (hW : ∀ {t x δ : ℝ}, RiemannHypothesis → 12 ≤ t → 2 ≤ x → x ≤ t → 1 / t ≤ δ → δ ≤ 3 / 2 →
      W_delta δ t ≤ (P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
        (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) + C_U)
    (h25 : ∀ {P₁ P₂ : Finset ℕ}, (∀ p ∈ P₁, Nat.Prime p) → (∀ p ∈ P₂, Nat.Prime p) →
      ∀ {B q : ℕ}, 1 ≤ B → (∀ p ∈ P₁, p ≤ B) → (∀ p ∈ P₂, p ≤ B) →
      ∀ (c₁ c₂ : ℕ → ℂ) {T : ℝ}, 0 < T → ((B ^ (2 * q) : ℕ) : ℝ) ≤ T →
      E_cont T (fun t => |((∑ p ∈ P₁, c₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
        (∑ p ∈ P₂, c₂ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))).re| ^ (2 * q)) ≤
        2 * (1 + C_mv) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) *
          ((∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + (∑ p ∈ P₂, ‖c₂ p‖ ^ 2 / ((p : ℝ) ^ 2))) ^ q)
    (hT_ge12 : 12 ≤ T) (hT_pos : 0 < T) (hlogT_pos : 0 < Real.log T) (hσ_pos : 0 < σ) (hσ_hi : σ ≤ 3 / 2)
    (hV_pos : 0 < V) (hinv_le_σ : ∀ t ∈ Set.Icc T (2 * T), 1 / t ≤ σ)
    (hlogt_le_T : ∀ t ∈ Set.Icc T (2 * T), Real.log (t / (2 * Real.pi)) ≤ Real.log T)
    (hx_e6 : Real.exp 6 ≤ x) (hxT : x ≤ T) (hVmax : 0 ≤ VarMax) (hZx : Z_lam (σ * Real.log x) ≤ Zmax)
    (hrem : (Real.log T / Real.log x + 6) * Zmax + C_U ≤ V / 2)
    (hvar : (∑ p ∈ primeSet x, ‖c_prime x σ p‖ ^ 2 / (p : ℝ)) +
      (∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x σ p‖ ^ 2 / ((p : ℝ) ^ 2)) ≤ VarMax)
    (hx2q : x ^ (2 * q) ≤ T) (hdec : (16 * (q : ℝ) * VarMax / V ^ 2) ^ q ≤ Real.exp (-10 * V)) :
    P_cont T {t : ℝ | V < W_delta σ t} ≤ 2 * (1 + C_mv) * Real.exp (-10 * V) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 6) hx_e6
  have hx2 : 2 ≤ x := ((by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 6))).trans hx_e6
  have hsub : {t : ℝ | V < W_delta σ t} ∩ Set.Icc T (2 * T) ⊆ {t : ℝ | V / 2 ≤ |S_x x σ t|} ∩ Set.Icc T (2 * T) :=
    fun t ⟨hVt, ht⟩ => by
    refine ⟨?_, ht⟩
    have hbfh := hW hRH (le_trans hT_ge12 ht.1) hx2 (hxT.trans ht.1) (hinv_le_σ t ht) hσ_hi
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 6)
      (by rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hx_e6)
    have hrm : (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (σ * Real.log x) + C_U ≤ V / 2 :=
      (add_le_add (mul_le_mul (add_le_add (div_le_div_of_nonneg_right (hlogt_le_T t ht) hlogx_pos.le) (le_refl (6 : ℝ)))
        hZx (Z_lam_nonneg (mul_pos hσ_pos hlogx_pos)) (by positivity)) (le_refl C_U)).trans hrem
    have hS_ge : V / 2 ≤ S_x x σ t := by have hVt' : V < W_delta σ t := hVt; unfold S_x; linarith
    exact hS_ge.trans (le_abs_self _)
  have hP_mono : P_cont T {t : ℝ | V < W_delta σ t} ≤ P_cont T {t : ℝ | (V / 2) ^ (2 * q) ≤ |S_x x σ t| ^ (2 * q)} := by
    unfold P_cont
    have hsub2 : {t ∈ Set.Icc T (2 * T) | t ∈ {t : ℝ | V < W_delta σ t}} ⊆
        {t ∈ Set.Icc T (2 * T) | t ∈ {t : ℝ | (V / 2) ^ (2 * q) ≤ |S_x x σ t| ^ (2 * q)}} := fun t ht =>
      ⟨ht.1, pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ V / 2) (hsub ⟨ht.2, ht.1⟩).1 (2 * q)⟩
    have hfin : volume {t ∈ Set.Icc T (2 * T) | t ∈ {t : ℝ | (V / 2) ^ (2 * q) ≤ |S_x x σ t| ^ (2 * q)}} ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := volume)).ne (measure_mono (fun _ h => h.1))
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (measure_mono hsub2)) (by positivity)
  have hcont_S : Continuous (fun t : ℝ => |S_x x σ t| ^ (2 * q)) := by
    have hcTerm : ∀ (a : ℂ) (m : ℕ), 1 ≤ m → Continuous (fun t : ℝ => a * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :=
      fun a m hm => by
      have heq : (fun t : ℝ => a * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
          fun t : ℝ => a * Complex.exp (Complex.log (m : ℂ) * (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
        ext t; rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
      rw [heq]; fun_prop
    have hcSum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ), (∀ p ∈ s, Continuous (f p)) → Continuous (fun t => ∑ p ∈ s, f p t) :=
      fun s f hf => by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        rw [show (fun t => ∑ p ∈ insert a s, f p t) = fun t => f a t + ∑ p ∈ s, f p t by ext t; exact Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self _ _)).add (ih fun p hp => hf p (Finset.mem_insert_of_mem hp))
    exact ((Complex.continuous_re.comp ((hcSum _ _ fun p hp => hcTerm _ p (primeSet_prime _ p hp).pos).add
      (hcSum _ _ fun p hp => hcTerm _ (p ^ 2) (Nat.pow_pos (primeSet_prime _ p hp).pos)))).abs).pow _
  have hmk := markov_cont hT_pos (fun t _ => by positivity : ∀ t ∈ Set.Icc T (2 * T), 0 ≤ |S_x x σ t| ^ (2 * q))
    hcont_S.continuousOn.integrableOn_Icc (measurableSet_Icc.inter (measurableSet_le measurable_const hcont_S.measurable))
    (show 0 < (V / 2) ^ (2 * q) by positivity) (fun _ _ ht => ht)
  set B : ℕ := max 1 ⌊x⌋₊
  have hB_le : (B : ℝ) ≤ x := by exact_mod_cast max_le (by linarith : (1 : ℝ) ≤ x) (Nat.floor_le hx_pos.le)
  have hPB2 : ∀ p ∈ primeSet (Real.sqrt x), p ≤ B := fun p hp =>
    le_trans ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans
      (Nat.floor_mono (by rw [Real.sqrt_le_left hx_pos.le]; nlinarith))) (le_max_right _ _)
  have hBT : ((B ^ (2 * q) : ℕ) : ℝ) ≤ T := by
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le _).trans hx2q
  have hmom := h25 (primeSet_prime x) (primeSet_prime (Real.sqrt x)) (le_max_left _ _)
    (fun p hp => le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 (le_max_right _ _))
    hPB2 (c_prime x σ) (c_primeSq x σ) hT_pos hBT
  refine hP_mono.trans (hmk.trans ?_)
  have hS_eq : E_cont T (fun t => |S_x x σ t| ^ (2 * q)) =
      E_cont T (fun t => |((∑ p ∈ primeSet x, c_prime x σ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
        (∑ p ∈ primeSet (Real.sqrt x), c_primeSq x σ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))).re| ^ (2 * q)) := rfl
  rw [hS_eq]
  have hvar_nn : 0 ≤ (∑ p ∈ primeSet x, ‖c_prime x σ p‖ ^ 2 / (p : ℝ)) +
      (∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x σ p‖ ^ 2 / ((p : ℝ) ^ 2)) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  calc E_cont T _ / (V / 2) ^ (2 * q)
      ≤ (2 * (1 + C_mv) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * VarMax ^ q) / (V / 2) ^ (2 * q) := by
        refine div_le_div_of_nonneg_right (hmom.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvar_nn hvar q) (by positivity)
    _ ≤ 2 * (1 + C_mv) * (16 * (q : ℝ) * VarMax / V ^ 2) ^ q := by
        have hden : (V / 2) ^ (2 * q) = (V ^ 2 / 4) ^ q := by rw [pow_mul, div_pow]; norm_num
        rw [hden]
        have hrew : (2 * (1 + C_mv) * (4 : ℝ) ^ q * (q : ℝ) ^ q * VarMax ^ q) / (V ^ 2 / 4) ^ q =
            2 * (1 + C_mv) * (16 * (q : ℝ) * VarMax / V ^ 2) ^ q := by
          rw [div_pow, div_pow, mul_pow, mul_pow, show (16 : ℝ) ^ q = (4 : ℝ) ^ q * (4 : ℝ) ^ q by rw [← mul_pow]; norm_num]
          field_simp [(pow_pos hV_pos (2 * q)).ne', (pow_pos (show (0 : ℝ) < 4 by norm_num) q).ne']
        rw [← hrew]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (factorial_le_pow_self q) (by positivity)) (by positivity)) (by positivity)
    _ ≤ 2 * (1 + C_mv) * Real.exp (-10 * V) := mul_le_mul_of_nonneg_left hdec (by positivity)

private lemma bottom_sliver_regime2 {C_U C_mv T σ V : ℝ}
    (hT_pos : 0 < T) (hlogT_pos : 0 < Real.log T) (hL2_pos : 0 < L_2 T) (hL2_ge : Real.exp 3 ≤ L_2 T)
    (hL3_ge : 10000 ≤ L_3 T) (hCU_le : C_U + 100 ≤ L_3 T) (h10kL3 : 10000 * L_3 T ≤ L_2 T)
    (hexp_dom : 300000 * (L_2 T) ^ 2 * L_3 T ≤ Real.exp (L_2 T / 2)) (hlogT_eq_exp : Real.log T = Real.exp (L_2 T))
    (hσ_lo : (1 / 4 : ℝ) * (L_2 T) ^ (-2 : ℝ) ≤ σ) (hσ_lo_exp : (1 / 4 : ℝ) * Real.exp (-(2 * L_3 T)) ≤ σ) (hσ_hi : σ ≤ 3 / 2)
    (hV_lo : (10 : ℝ) ^ 5 * L_3 T ≤ V) (hV_hi : V ≤ 4 * Real.log T) (hV_pos : 0 < V)
    (hreg : Real.log T / (480 * (L_2 T) ^ 2) < V)
    (hmarkov_core : ∀ (x Zmax VarMax : ℝ) (q : ℕ), Real.exp 6 ≤ x → x ≤ T → 0 ≤ VarMax →
      Z_lam (σ * Real.log x) ≤ Zmax → (Real.log T / Real.log x + 6) * Zmax + C_U ≤ V / 2 →
      (∑ p ∈ primeSet x, ‖c_prime x σ p‖ ^ 2 / (p : ℝ)) +
        (∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x σ p‖ ^ 2 / ((p : ℝ) ^ 2)) ≤ VarMax →
      x ^ (2 * q) ≤ T → (16 * (q : ℝ) * VarMax / V ^ 2) ^ q ≤ Real.exp (-10 * V) →
      P_cont T {t : ℝ | V < W_delta σ t} ≤ 2 * (1 + C_mv) * Real.exp (-10 * V)) :
    P_cont T {t : ℝ | V < W_delta σ t} ≤ 2 * (1 + C_mv) * Real.exp (-10 * V) := by
  set x : ℝ := Real.exp (32 * L_3 T * Real.log T / V)
  set q : ℕ := ⌊V / (128 * L_3 T)⌋₊
  have hL3_pos : 0 < L_3 T := by linarith only [hL3_ge]
  have hlogx : Real.log x = 32 * L_3 T * Real.log T / V := Real.log_exp _
  have hlogx_ge : 8 * L_3 T ≤ Real.log x := by rw [hlogx, le_div_iff₀ hV_pos]; nlinarith only [hV_hi, hL3_ge]
  have hx_e6 : Real.exp 6 ≤ x := Real.exp_le_exp.mpr (by rw [← hlogx]; linarith only [hlogx_ge, hL3_ge])
  have hxT : x ≤ T :=
    calc x = Real.exp (32 * L_3 T * Real.log T / V) := rfl
      _ ≤ Real.exp (Real.log T) := Real.exp_le_exp.mpr (by rw [div_le_iff₀ hV_pos]; nlinarith only [hV_lo, hlogT_pos, hL3_ge])
      _ = T := Real.exp_log hT_pos
  have hZx : Z_lam (σ * Real.log x) ≤ 2 * L_3 T := by
    have hlam : 2 * L_3 T / (L_2 T) ^ 2 ≤ σ * Real.log x := by
      have h1 := mul_le_mul hσ_lo hlogx_ge (by positivity) (lt_of_lt_of_le (by positivity) hσ_lo).le
      have h2 : (1 / 4 : ℝ) * (L_2 T) ^ (-2 : ℝ) * (8 * L_3 T) = 2 * L_3 T / (L_2 T) ^ 2 := by
        rw [Real.rpow_neg hL2_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hL2_pos.ne']; ring
      linarith only [h1, h2]
    have h1 := (Z_lam_anti (by positivity) hlam).trans (Z_lam_le_log_one_add_inv (by positivity))
    have hinv : 1 + 1 / (2 * L_3 T / (L_2 T) ^ 2) ≤ (L_2 T) ^ 2 := by
      rw [one_div_div]
      have h2 : (L_2 T) ^ 2 / (2 * L_3 T) ≤ (L_2 T) ^ 2 / 2 :=
        div_le_div_of_nonneg_left (sq_nonneg (L_2 T)) two_pos (by linarith only [hL3_ge])
      have hL2_ge2 : (2 : ℝ) ≤ L_2 T := by linarith only [hL2_ge, Real.add_one_le_exp 3]
      nlinarith only [h2, hL2_ge2]
    refine h1.trans ((Real.log_le_log (by positivity) hinv).trans ?_)
    rw [Real.log_pow, Nat.cast_ofNat]; rfl
  have hrem : (Real.log T / Real.log x + 6) * (2 * L_3 T) + C_U ≤ V / 2 := by
    have hrat : Real.log T / Real.log x = V / (32 * L_3 T) := by
      rw [hlogx]; field_simp [hlogT_pos.ne', hV_pos.ne', (show (0 : ℝ) < L_3 T by linarith only [hL3_ge]).ne']
    rw [hrat]
    have hmul : (V / (32 * L_3 T) + 6) * (2 * L_3 T) = V / 16 + 12 * L_3 T := by
      field_simp [(show (0 : ℝ) < L_3 T by linarith only [hL3_ge]).ne']; ring
    linarith only [hmul, hV_lo, hCU_le, hL3_ge]
  have hvar : (∑ p ∈ primeSet x, ‖c_prime x σ p‖ ^ 2 / (p : ℝ)) +
      (∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x σ p‖ ^ 2 / ((p : ℝ) ^ 2)) ≤ 2100 * (L_3 T) ^ 2 := by
    have h1 := bottom_sliver_variance_bound_general hx_e6 hσ_lo_exp hσ_hi (by linarith only [hL3_ge]) (by positivity) hZx
    nlinarith only [h1, hL3_ge]
  have hV_div_ge : 2 ≤ V / (128 * L_3 T) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hV_lo, hL3_ge])
  have hq_ge : V / (256 * L_3 T) ≤ (q : ℝ) := by
    have hrew : V / (128 * L_3 T) = 2 * (V / (256 * L_3 T)) := by ring
    linarith only [hV_div_ge, hrew, Nat.sub_one_lt_floor (V / (128 * L_3 T))]
  have hq_le : (q : ℝ) ≤ V / (128 * L_3 T) := Nat.floor_le (by positivity)
  have hx2q : x ^ (2 * q) ≤ T := by
    calc x ^ (2 * q) = Real.exp (((2 * q : ℕ) : ℝ) * (32 * L_3 T * Real.log T / V)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log T) := Real.exp_le_exp.mpr (by
          push_cast
          have h1 := mul_le_mul_of_nonneg_right (show 2 * (q : ℝ) ≤ 2 * (V / (128 * L_3 T)) by linarith only [hq_le])
            (by positivity : 0 ≤ 32 * L_3 T * Real.log T / V)
          have h2 : 2 * (V / (128 * L_3 T)) * (32 * L_3 T * Real.log T / V) = (1 / 2 : ℝ) * Real.log T := by
            field_simp [hV_pos.ne', (show (0 : ℝ) < L_3 T by linarith only [hL3_ge]).ne']; ring
          linarith only [h1, h2, hlogT_pos])
      _ = T := Real.exp_log hT_pos
  have hdec : (16 * (q : ℝ) * (2100 * (L_3 T) ^ 2) / V ^ 2) ^ q ≤ Real.exp (-10 * V) := by
    have hbase : 16 * (q : ℝ) * (2100 * (L_3 T) ^ 2) / V ^ 2 ≤ Real.exp (-(L_2 T / 2)) := by
      have h1 : 16 * (q : ℝ) * (2100 * (L_3 T) ^ 2) / V ^ 2 ≤
          16 * (V / (128 * L_3 T)) * (2100 * (L_3 T) ^ 2) / V ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hq_le]) (by positivity)) (sq_nonneg _)
      have h2 : 16 * (V / (128 * L_3 T)) * (2100 * (L_3 T) ^ 2) / V ^ 2 = 262.5 * L_3 T / V := by
        field_simp [hV_pos.ne', (show (0 : ℝ) < L_3 T by linarith only [hL3_ge]).ne']; ring
      have h3 : 262.5 * L_3 T / V ≤ Real.exp (-(L_2 T / 2)) := by
        rw [div_le_iff₀ hV_pos, Real.exp_neg]
        have hV_gt : Real.exp (L_2 T) / (480 * (L_2 T) ^ 2) < V := by rwa [← hlogT_eq_exp]
        have h4 : 262.5 * L_3 T * Real.exp (L_2 T / 2) ≤ Real.exp (L_2 T) / (480 * (L_2 T) ^ 2) := by
          rw [le_div_iff₀ (by positivity), show Real.exp (L_2 T) = Real.exp (L_2 T / 2) * Real.exp (L_2 T / 2) by
            rw [← Real.exp_add]; congr 1; ring]
          nlinarith only [hexp_dom, Real.exp_pos (L_2 T / 2), hL2_pos, hL3_ge]
        have h5 : 262.5 * L_3 T ≤ (Real.exp (L_2 T / 2))⁻¹ * V := by
          rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]; linarith only [h4, hV_gt]
        linarith only [h5]
      linarith only [h1, h2, h3]
    calc (16 * (q : ℝ) * (2100 * (L_3 T) ^ 2) / V ^ 2) ^ q
        ≤ (Real.exp (-(L_2 T / 2))) ^ q := pow_le_pow_left₀ (by positivity) hbase q
      _ = Real.exp (-((L_2 T / 2) * (q : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-10 * V) := Real.exp_le_exp.mpr (by
          have h10 : 10 ≤ L_2 T / (512 * L_3 T) := (le_div_iff₀ (by positivity)).mpr (by linarith only [h10kL3, hL3_ge])
          have hprod : 10 * V ≤ (L_2 T / 2) * (V / (256 * L_3 T)) := by
            rw [show (L_2 T / 2) * (V / (256 * L_3 T)) = V * (L_2 T / (512 * L_3 T)) by ring]
            nlinarith only [h10, hV_pos]
          nlinarith only [hprod, hq_ge, hL2_pos])
  exact hmarkov_core x (2 * L_3 T) (2100 * (L_3 T) ^ 2) q hx_e6 hxT (by positivity) hZx hrem hvar hx2q hdec

theorem bottom_sliver_pointwise_and_tail :
    ∃ C_t T_t : ℝ, 0 < C_t ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_t ∧
      ∀ (_ : RiemannHypothesis) {T σ : ℝ}, T_t ≤ T →
        (1 / 4 : ℝ) * (L_2 T) ^ (-2 : ℝ) ≤ σ → σ ≤ 3 / 2 →
        (∀ t ∈ Set.Icc T (2 * T), W_delta σ t ≤ 4 * Real.log T) ∧
        (∀ V : ℝ, (10 : ℝ) ^ 5 * L_3 T ≤ V → V ≤ 4 * Real.log T →
          P_cont T {t : ℝ | V < W_delta σ t} ≤ C_t * Real.exp (-10 * V)) := by
  obtain ⟨C_U, _, hW⟩ := W_delta_le_prime_sq_uniform
  obtain ⟨C_mv, hCmv, h25⟩ := bfh_lemma25_cont_moment
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hev1 : ∀ᶠ T : ℝ in atTop, Real.exp (Real.exp (Real.exp 3)) ≤ T ∧ max 10000 (C_U + 100) ≤ L_3 T :=
    (Filter.eventually_ge_atTop _).and ((Real.tendsto_log_atTop.comp hL2_top).eventually (Filter.eventually_ge_atTop _))
  have hev2 : ∀ᶠ T : ℝ in atTop,
      (18 + 4 * L_3 T) * Real.sqrt (Real.log T) ≤ Real.log T ∧
      300000 * (L_2 T) ^ 2 * L_3 T ≤ Real.exp (L_2 T / 2) ∧
      10000 * L_3 T ≤ L_2 T := by
    have h1 : Tendsto (fun T : ℝ => (18 + 4 * L_3 T) / Real.sqrt (Real.log T)) atTop (𝓝 0) := by
      have ha : Tendsto (fun u : ℝ => (18 + 4 * Real.log (Real.log u)) / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        have hlo_22 : Tendsto (fun u : ℝ => 22 * (Real.log u / u ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
          simpa only [mul_zero] using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.const_mul 22
        refine squeeze_zero' (by
            filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with u hu
            have hlu : Real.exp 1 ≤ Real.log u := by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hu
            have hllu : 0 ≤ Real.log (Real.log u) := Real.log_nonneg (by linarith [Real.add_one_le_exp 1])
            exact div_nonneg (by linarith) (Real.rpow_pos_of_pos (lt_of_lt_of_le (Real.exp_pos _) hu) _).le)
          ?_ hlo_22
        filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with u hu
        have hlu : Real.exp 1 ≤ Real.log u := by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hu
        have hllu : 1 ≤ Real.log (Real.log u) := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hlu
        have hle : Real.log (Real.log u) ≤ Real.log u := Real.log_le_self (by linarith [Real.exp_pos 1])
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos (lt_of_lt_of_le (Real.exp_pos _) hu) _).le
      refine (ha.comp Real.tendsto_log_atTop).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with T _
      simp only [Function.comp_apply, L_3, L_2, Real.sqrt_eq_rpow]
    have h2 : Tendsto (fun T : ℝ => L_3 T / L_2 T) atTop (𝓝 0) := by
      refine ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp hL2_top).congr' ?_
      filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop 1)] with T _
      simp only [Function.comp_apply, L_3, Real.rpow_one]
    have h3 : Tendsto (fun T : ℝ => 300000 * (L_2 T) ^ 3 * Real.exp (-(L_2 T / 2))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℝ => (300000 * 8 : ℝ) * ((L_2 T / 2) ^ 3 * Real.exp (-(L_2 T / 2))))
          atTop (𝓝 ((300000 * 8 : ℝ) * 0)) :=
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
          (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hL2_top)).const_mul (300000 * 8)
      rw [mul_zero] at h0; exact h0.congr fun T => by ring
    filter_upwards [(tendsto_order.mp h1).2 1 zero_lt_one,
      (tendsto_order.mp h2).2 (1 / 10000) (by norm_num),
      (tendsto_order.mp h3).2 1 zero_lt_one,
      hL2_top.eventually (Filter.eventually_ge_atTop (100 : ℝ)),
      Filter.eventually_ge_atTop (Real.exp (Real.exp 3))] with T h1T h2T h3T hL2T hTe3
    have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 3) (by rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) hTe3)
    have hL2_pos : 0 < L_2 T := by linarith
    have hL3_le_L2 : L_3 T ≤ L_2 T := Real.log_le_self hL2_pos.le
    refine ⟨?_, ?_, ?_⟩
    · have hsq := mul_le_mul_of_nonneg_right ((div_lt_one (Real.sqrt_pos.mpr hlogT_pos)).mp h1T).le (Real.sqrt_nonneg (Real.log T))
      rwa [Real.mul_self_sqrt hlogT_pos.le] at hsq
    · have hlt : 300000 * (L_2 T) ^ 2 * L_3 T * Real.exp (-(L_2 T / 2)) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le).trans h3T.le
      have hmul := mul_le_mul_of_nonneg_right hlt (Real.exp_pos (L_2 T / 2)).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
    · have := (div_lt_iff₀ hL2_pos).mp h2T; linarith
  obtain ⟨T_t, hTt⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨2 * (1 + C_mv), T_t, by positivity, (hTt T_t le_rfl).1.1,
    fun hRH {T σ} hT hσ_lo hσ_hi => ?_⟩
  obtain ⟨⟨hTe3, hL3_big⟩, ⟨hsqrt_le, hexp_dom, h10kL3⟩⟩ := hTt T hT
  have hlogT_ge : Real.exp (Real.exp 3) ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hTe3
  have hL2_ge : Real.exp 3 ≤ L_2 T := by
    unfold L_2; rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hL3_ge : 10000 ≤ L_3 T := le_trans (le_max_left _ _) hL3_big
  have hCU_le : C_U + 100 ≤ L_3 T := le_trans (le_max_right _ _) hL3_big
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos 3) hL2_ge
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe3
  have hL2_eq_exp : L_2 T = Real.exp (L_3 T) := (Real.exp_log hL2_pos).symm
  have hlogT_eq_exp : Real.log T = Real.exp (L_2 T) := (Real.exp_log hlogT_pos).symm
  have hσ_lo_exp : (1 / 4 : ℝ) * Real.exp (-(2 * L_3 T)) ≤ σ := by
    have h1 : Real.exp (-(2 * L_3 T)) = (L_2 T) ^ (-2 : ℝ) := by rw [hL2_eq_exp, ← Real.exp_mul]; congr 1; ring
    linarith
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo_exp
  have hT_ge12 : 12 ≤ T := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h12 : (12 : ℝ) ≤ Real.exp (Real.exp 3) :=
      calc (12 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (Real.exp 3) := Real.exp_le_exp.mpr (by linarith)
    exact le_trans (le_trans h12 (by linarith [Real.add_one_le_exp (Real.exp (Real.exp 3))])) hTe3
  have hlogt_le_T : ∀ t ∈ Set.Icc T (2 * T), Real.log (t / (2 * Real.pi)) ≤ Real.log T := fun t ht => by
    refine Real.log_le_log (div_pos (lt_of_lt_of_le hT_pos ht.1) (by positivity)) ?_
    rw [div_le_iff₀ (by positivity)]
    calc t ≤ 2 * T := ht.2
      _ = T * 2 := by ring
      _ ≤ T * (2 * Real.pi) := mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) hT_pos.le
  have hinv_le_σ : ∀ t ∈ Set.Icc T (2 * T), 1 / t ≤ σ := fun t ht => by
    have h1 : 1 / t ≤ 1 / T := one_div_le_one_div_of_le hT_pos ht.1
    have h2 : 4 * (L_2 T) ^ 2 ≤ T := by
      have h2a : 4 * (L_2 T) ^ 2 ≤ Real.exp (L_2 T) := by
        have h := Real.exp_le_exp.mpr (show L_2 T / 2 ≤ L_2 T by linarith)
        nlinarith [hexp_dom, hL3_ge]
      have h2b : Real.log T ≤ T := (Real.log_le_self hT_pos.le)
      linarith [hlogT_eq_exp]
    have h3 : 1 / T ≤ (1 / 4 : ℝ) * (L_2 T) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hL2_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (1 / 4 : ℝ) * ((L_2 T) ^ 2)⁻¹ = 1 / (4 * (L_2 T) ^ 2) by ring]
      exact one_div_le_one_div_of_le (by positivity) h2
    exact le_trans h1 (le_trans h3 hσ_lo)
  constructor
  · -- Part 1: Pointwise ceiling `W_delta σ t ≤ 4 * log T` using `x = √(log T)`
    intro t ht
    set x0 : ℝ := Real.sqrt (Real.log T)
    have hx0_ge2 : 2 ≤ x0 := by
      rw [Real.le_sqrt (by norm_num) hlogT_pos.le]
      have : (4 : ℝ) ≤ Real.exp (Real.exp 3) := by linarith [Real.add_one_le_exp (Real.exp 3), Real.add_one_le_exp 3]
      linarith
    have hx0_le_t : x0 ≤ t := by
      have h1 : x0 ≤ Real.log T := by
        rw [Real.sqrt_le_left hlogT_pos.le]
        have hlt1 : 1 ≤ Real.log T := by linarith [Real.add_one_le_exp (Real.exp 3), Real.exp_pos 3]
        nlinarith
      exact h1.trans ((Real.log_le_self hT_pos.le).trans ht.1)
    have hlogx0 : Real.log x0 = (1 / 2 : ℝ) * L_2 T := by
      dsimp only [x0]; rw [Real.log_sqrt hlogT_pos.le]; unfold L_2; ring
    have hZ0 : Z_lam (σ * Real.log x0) ≤ 2 * L_3 T := by
      have hlam : (1 / 8 : ℝ) * (L_2 T) ^ (-1 : ℝ) ≤ σ * Real.log x0 := by
        rw [hlogx0, Real.rpow_neg_one]
        have hmul := mul_le_mul_of_nonneg_right hσ_lo (show 0 ≤ (1 / 2 : ℝ) * L_2 T by positivity)
        have hrew : (1 / 4 : ℝ) * (L_2 T) ^ (-2 : ℝ) * ((1 / 2 : ℝ) * L_2 T) = (1 / 8 : ℝ) * (L_2 T)⁻¹ := by
          rw [Real.rpow_neg hL2_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hL2_pos.ne']; ring
        linarith
      have h1 := (Z_lam_anti (by positivity) hlam).trans (Z_lam_le_log_one_add_inv (by positivity))
      have hinv : 1 + 1 / ((1 / 8 : ℝ) * (L_2 T) ^ (-1 : ℝ)) = 1 + 8 * L_2 T := by
        rw [Real.rpow_neg_one]; field_simp [hL2_pos.ne']
      rw [hinv] at h1
      have h2 : 1 + 8 * L_2 T ≤ (L_2 T) ^ 2 := by nlinarith
      refine h1.trans ((Real.log_le_log (by positivity) h2).trans ?_)
      rw [Real.log_pow, Nat.cast_ofNat]; rfl
    have hbfh := hW hRH (le_trans hT_ge12 ht.1) hx0_ge2 hx0_le_t (hinv_le_σ t ht) hσ_hi
    have hS0 := abs_S_x_le_of_Z_lam hx0_ge2 hσ_pos (by positivity) hZ0 (t := t)
    have hre_le : (P_x x0 σ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        Q_sq_x x0 σ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ Real.log T :=
      (le_abs_self _).trans (hS0.trans (by linarith))
    have hlogt_le : Real.log (t / (2 * Real.pi)) ≤ Real.log T := hlogt_le_T t ht
    have hrem : (Real.log (t / (2 * Real.pi)) / Real.log x0 + 6) * Z_lam (σ * Real.log x0) ≤ 2 * Real.log T := by
      have h1 : Real.log (t / (2 * Real.pi)) / Real.log x0 ≤ 2 * Real.log T / L_2 T := by
        rw [hlogx0, div_le_div_iff₀ (by positivity) hL2_pos]; nlinarith
      have h2 := mul_le_mul (add_le_add h1 (le_refl (6 : ℝ))) hZ0 (Z_lam_nonneg (mul_pos hσ_pos (by rw [hlogx0]; positivity))) (by positivity)
      have h3 : (2 * Real.log T / L_2 T) * (2 * L_3 T) ≤ Real.log T := by
        rw [show (2 * Real.log T / L_2 T) * (2 * L_3 T) = Real.log T * (4 * L_3 T / L_2 T) by ring]
        exact (mul_le_mul_of_nonneg_left ((div_le_one hL2_pos).mpr (by linarith)) hlogT_pos.le).trans (by rw [mul_one])
      have hL2_le_logT : L_2 T ≤ Real.log T := Real.log_le_self hlogT_pos.le
      have h4 : 12 * L_3 T ≤ Real.log T := by linarith
      have hexp : (2 * Real.log T / L_2 T + 6) * (2 * L_3 T) = (2 * Real.log T / L_2 T) * (2 * L_3 T) + 12 * L_3 T := by ring
      linarith
    have hCU_logT : C_U ≤ Real.log T := by have : L_2 T ≤ Real.log T := Real.log_le_self hlogT_pos.le; linarith
    linarith
  · -- Part 2: Two-regime tail probability `P_cont T {W_σ > V} ≤ 2 (1 + C_mv) exp(-10 V)`
    intro V hV_lo hV_hi
    have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
    have hmarkov_core := fun (x Zmax VarMax : ℝ) (q : ℕ) hx_e6 hxT hVmax hZx hrem hvar hx2q hdec =>
      bottom_sliver_markov_core (x := x) (Zmax := Zmax) (VarMax := VarMax) (q := q)
        hRH hCmv hW h25 hT_ge12 hT_pos hlogT_pos hσ_pos hσ_hi hV_pos
        hinv_le_σ hlogt_le_T hx_e6 hxT hVmax hZx hrem hvar hx2q hdec
    -- Split into Regime 1 (`V ≤ log T / (480 L₂²)`) and Regime 2 (`V > log T / (480 L₂²)`)
    by_cases hreg : V ≤ Real.log T / (480 * (L_2 T) ^ 2)
    · -- REGIME 1: `x = exp(log T / (20 V))`, `Zmax = 1/100`, `q = ⌊8 V⌋`
      set x : ℝ := Real.exp (Real.log T / (20 * V))
      set q : ℕ := ⌊8 * V⌋₊
      have hlogx : Real.log x = Real.log T / (20 * V) := Real.log_exp _
      have hlogx_ge : 24 * (L_2 T) ^ 2 ≤ Real.log x := by
        rw [hlogx, le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 480 * (L_2 T) ^ 2)).mp hreg
        linarith
      have hx_e6 : Real.exp 6 ≤ x := Real.exp_le_exp.mpr (by rw [← hlogx]; nlinarith [hlogx_ge, hL2_ge])
      have hxT : x ≤ T :=
        calc x = Real.exp (Real.log T / (20 * V)) := rfl
          _ ≤ Real.exp (Real.log T) := Real.exp_le_exp.mpr (by rw [div_le_iff₀ (by positivity)]; nlinarith [hV_lo, hlogT_pos])
          _ = T := Real.exp_log hT_pos
      have hσlog : 6 ≤ σ * Real.log x := by
        have h1 := mul_le_mul hσ_lo hlogx_ge (by positivity) (by positivity)
        have h2 : (1 / 4 : ℝ) * (L_2 T) ^ (-2 : ℝ) * (24 * (L_2 T) ^ 2) = 6 := by
          rw [Real.rpow_neg hL2_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hL2_pos.ne']; ring
        linarith
      have hZx : Z_lam (σ * Real.log x) ≤ 1 / 100 := Z_lam_le_small_of_ge_six hσlog
      have hrem : (Real.log T / Real.log x + 6) * (1 / 100 : ℝ) + C_U ≤ V / 2 := by
        have hrat : Real.log T / Real.log x = 20 * V := by
          rw [hlogx]; field_simp [hlogT_pos.ne', hV_pos.ne']
        rw [hrat]; linarith
      have hvar : (∑ p ∈ primeSet x, ‖c_prime x σ p‖ ^ 2 / (p : ℝ)) +
          (∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x σ p‖ ^ 2 / ((p : ℝ) ^ 2)) ≤ 14 * L_3 T := by
        have h1 := bottom_sliver_variance_bound_general hx_e6 hσ_lo_exp hσ_hi (by linarith) (by norm_num) hZx
        norm_num at h1; linarith
      have hq_ge : 7 * V ≤ (q : ℝ) := by linarith [Nat.sub_one_lt_floor (8 * V)]
      have hq1 : 1 ≤ q := by exact_mod_cast (show (1 : ℝ) ≤ (q : ℝ) by linarith)
      have hq_le : (q : ℝ) ≤ 8 * V := Nat.floor_le (by positivity)
      have hx2q : x ^ (2 * q) ≤ T := by
        calc x ^ (2 * q) = Real.exp (((2 * q : ℕ) : ℝ) * (Real.log T / (20 * V))) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (Real.log T) := Real.exp_le_exp.mpr (by
              push_cast
              have h1 := mul_le_mul_of_nonneg_right (show 2 * (q : ℝ) ≤ 2 * (8 * V) by linarith) (by positivity : 0 ≤ Real.log T / (20 * V))
              have h2 : 2 * (8 * V) * (Real.log T / (20 * V)) = (4 / 5 : ℝ) * Real.log T := by field_simp [hV_pos.ne']; ring
              linarith)
          _ = T := Real.exp_log hT_pos
      have hdec : (16 * (q : ℝ) * (14 * L_3 T) / V ^ 2) ^ q ≤ Real.exp (-10 * V) := by
        have hbase : 16 * (q : ℝ) * (14 * L_3 T) / V ^ 2 ≤ Real.exp (-3) := by
          have h1 : 16 * (q : ℝ) * (14 * L_3 T) / V ^ 2 ≤ 16 * (8 * V) * (14 * L_3 T) / V ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (sq_nonneg _)
          have h2 : 16 * (8 * V) * (14 * L_3 T) / V ^ 2 = 1792 * L_3 T / V := by field_simp [hV_pos.ne']; ring
          have h3 : 1792 * L_3 T / V ≤ 1 / 50 := (div_le_iff₀ hV_pos).mpr (by linarith)
          linarith [one_div_fifty_le_exp_neg_three]
        calc (16 * (q : ℝ) * (14 * L_3 T) / V ^ 2) ^ q
            ≤ (Real.exp (-3)) ^ q := pow_le_pow_left₀ (by positivity) hbase q
          _ = Real.exp (-(3 * (q : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-10 * V) := Real.exp_le_exp.mpr (by linarith)
      exact hmarkov_core x (1 / 100) (14 * L_3 T) q hx_e6 hxT (by positivity) hZx hrem hvar hx2q hdec
    · exact bottom_sliver_regime2 hT_pos hlogT_pos hL2_pos hL2_ge hL3_ge hCU_le h10kL3 hexp_dom
        hlogT_eq_exp hσ_lo hσ_lo_exp hσ_hi hV_lo hV_hi hV_pos (lt_of_not_ge hreg) hmarkov_core

end

/-! ## Concrete Non-Vacuity Witness -/
example : ∃ C_t T_t : ℝ, 0 < C_t ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_t :=
  let ⟨C_t, T_t, hC, hT, _⟩ := bottom_sliver_pointwise_and_tail; ⟨C_t, T_t, hC, hT⟩
end BallotBessel.OmniSqrt2
