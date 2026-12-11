/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.BFHExplicitWindow
import BallotBessel.OmniSqrt2.MertensShellBounds
import BallotBessel.OmniSqrt2.TopSliverMicroPolishA
import MicroWindow.SeamC.BFHMomentsDiscAndReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — RH-Only `BLD(M₀)` Mid-Window Pointwise Ceiling & Tail
-/
set_option autoImplicit false
open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open HardGapBarrier1 (w_lambda)
open MicroWindow.SeamC
  (W_delta P_x Q_sq_x S_x Z_lam Z_lam_nonneg Z_lam_anti Z_lam_le_one_of_ge_one Z_lam_le_log_one_add_inv
   c_prime c_primeSq primeSet primeSet_prime E_cont P_cont b_delta markov_cont
   W_delta_le_prime_sq_uniform bfh_lemma25_cont_moment
   abs_b_delta_prime_add_one_le w_lambda_le_uniform
   b_delta_prime_sq_mul_rpow g_lambda_mul_exp_neg g_lambda_bounds)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-- Scale-invariant `BLD(M₀)` zero-density bound outside the CZ clumps `U_CZ(M₀)`. -/
def HasMidBLD (T M₀ u : ℝ) : Prop :=
  ∀ R : ℝ, alpha0 T ≤ R → R ≤ 3 * T →
    (Zeta23.Ncount (u - R) (u + R) : ℝ) ≤ 2 * M₀ * (R / alpha0 T)

/-- Transfers `HasMidBLD T M₀ t` to every `u ∈ [t - α/2, t + α/2]` for `roof_ibp_hadamard_bound` at `2 M₀`. -/
theorem bld_disk_Ncount_transfer {T M₀ α σ t u : ℝ}
    (hT : 10000 ≤ T) (hM₀ : 1 ≤ M₀) (hα_lo : 4 * alpha0 T ≤ α) (hα_hi : α ≤ 1)
    (hσ_lo : α / 2 ≤ σ) (_hσ_hi : σ ≤ 3 * α / 2) (hut : |u - t| ≤ α / 2)
    (hbld : HasMidBLD T M₀ t) :
    ∀ x : ℝ, 0 < x → x ≤ (2 * (T + 1) + 1) / σ →
      (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤ 4 * (2 * M₀) * (σ / alpha0 (T - 1)) * max 1 x := by
  have hα₀_T : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
  have hα₀_T1 : 0 < alpha0 (T - 1) := alpha0_pos (by linarith [Real.pi_lt_four])
  have hα_ratio : alpha0 (T - 1) ≤ 2 * alpha0 T := by
    unfold alpha0 L_T
    have hLT1 : 0 < Real.log ((T - 1) / (2 * Real.pi)) :=
      Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
    have hLT : 0 < Real.log (T / (2 * Real.pi)) :=
      Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
    rw [show 2 * (2 * Real.pi / Real.log (T / (2 * Real.pi))) = 4 * Real.pi / Real.log (T / (2 * Real.pi)) by ring,
      div_le_div_iff₀ hLT1 hLT]
    have h1 : Real.log (T / (2 * Real.pi)) - Real.log ((T - 1) / (2 * Real.pi)) = Real.log (T / (T - 1)) := by
      rw [← Real.log_div (div_pos (by linarith) (by positivity)).ne' (div_pos (by linarith) (by positivity)).ne']
      congr 1; field_simp [Real.pi_pos.ne', (by linarith : T - 1 ≠ 0)]
    have h2 : Real.log (T / (T - 1)) ≤ 1 := by
      have : T / (T - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      exact (Real.log_le_log (div_pos (by linarith) (by linarith)) this).trans (by linarith [Real.log_two_lt_d9])
    have h3 : 2 ≤ Real.log ((T - 1) / (2 * Real.pi)) := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log ((T - 1) / (2 * Real.pi)) := Real.log_le_log (Real.exp_pos 2) ((le_div_iff₀ (by positivity)).mpr (by
            have he2 : Real.exp 2 ≤ 9 := by
              rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
              nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
            nlinarith [Real.pi_lt_four, Real.exp_pos 2]))
    nlinarith [Real.pi_pos]
  have hσ_pos : 0 < σ := by linarith
  intro x hx0 hx_hi
  set R : ℝ := max σ (x * σ) + α / 2
  have hR_lo : alpha0 T ≤ R := by dsimp only [R]; linarith [le_max_left σ (x * σ)]
  have hR_hi : R ≤ 3 * T := by
    have hxσ : x * σ ≤ 2 * (T + 1) + 1 := (le_div_iff₀ hσ_pos).mp hx_hi
    have hmax : max σ (x * σ) ≤ 2 * (T + 1) + 1 := max_le (by linarith) hxσ
    dsimp only [R]; linarith
  have hR_le : R ≤ 2 * σ * max 1 x := by
    have hm : max σ (x * σ) = σ * max 1 x := by
      rcases le_total 1 x with h1 | h1
      · rw [max_eq_right h1, max_eq_right (by nlinarith)]; ring
      · rw [max_eq_left h1, max_eq_left (by nlinarith)]; ring
    have hge : 1 ≤ max 1 x := le_max_left _ _
    dsimp only [R]; rw [hm]; nlinarith
  have hsub : (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤ (Zeta23.Ncount (t - R) (t + R) : ℝ) := by
    exact_mod_cast Zeta23.Ncount_mono
      (by have := (abs_le.mp hut).1; dsimp only [R]; linarith [le_max_right σ (x * σ)])
      (by have := (abs_le.mp hut).2; dsimp only [R]; linarith [le_max_right σ (x * σ)])
  have hinv_le : 1 / alpha0 T ≤ 2 / alpha0 (T - 1) := by
    rw [div_le_div_iff₀ hα₀_T hα₀_T1]; linarith
  calc (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ)
      ≤ 2 * M₀ * (R / alpha0 T) := hsub.trans (hbld R hR_lo hR_hi)
    _ = 2 * M₀ * R * (1 / alpha0 T) := by ring
    _ ≤ 2 * M₀ * (2 * σ * max 1 x) * (2 / alpha0 (T - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by positivity)) hinv_le (by positivity) (by positivity)
    _ = 4 * (2 * M₀) * (σ / alpha0 (T - 1)) * max 1 x := by ring

private lemma mid_variance_bound_of_Z_le_one {x δ : ℝ} (hx : Real.exp 6 ≤ x)
    (hδ_pos : 0 < δ) (hZ1 : Z_lam (δ * Real.log x) ≤ 1) :
    (∑ p ∈ primeSet x, ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) +
      (∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ≤
      169 * Real.log (Real.log x) + 4500 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 6) hx
  have hlogx6 : 6 ≤ Real.log x := by rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hx
  have hZ0 : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos (by linarith))
  have hcp_le : ∀ p ∈ primeSet x, ‖c_prime x δ p‖ ≤ 13 := fun p hp => by
    have hpr := primeSet_prime _ p hp
    have hp_le : (p : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le hx_pos.le)
    have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have hu1 : Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr (Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le)
    have hb2 := (abs_b_delta_prime_add_one_le hpr hp_le hδ_pos).2
    have hpow : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
    have hpow_nn : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    unfold c_prime; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nn]
    have hprod : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ 2 := by
      nlinarith [div_nonneg hlp_nn (by linarith : (0 : ℝ) ≤ Real.log x)]
    calc |b_delta p x δ| * (p : ℝ) ^ (-δ) ≤ 13 * 1 := mul_le_mul (by nlinarith) hpow hpow_nn (by norm_num)
      _ = 13 := mul_one 13
  have hsq_le : ∀ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x δ p‖ ≤ 7 := fun p hp => by
    have hpr := primeSet_prime _ p hp
    have hp_le : (p : ℝ) ≤ Real.sqrt x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le (Real.sqrt_nonneg x))
    have hp2_le : (p : ℝ) ^ 2 ≤ x := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2; rwa [Real.sq_sqrt hx_pos.le] at this
    have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log x :=
      div_pos (mul_pos two_pos (Real.log_pos (by exact_mod_cast hpr.one_lt))) (by linarith)
    have hu1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
      rw [div_le_one (by linarith)]
      have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hpr.pos) 2) hp2_le; rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlam_pos : 0 < δ * Real.log x := mul_pos hδ_pos (by linarith)
    have hw_nn : 0 ≤ w_lambda (δ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) := by
      rw [← g_lambda_mul_exp_neg]
      exact mul_nonneg (g_lambda_bounds hlam_pos hu0 hu1).1 (Real.exp_pos _).le
    have hw_bd := w_lambda_le_uniform hlam_pos hu0 hu1
    have hprod : 2 * (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 2 := by nlinarith
    unfold c_primeSq
    rw [b_delta_prime_sq_mul_rpow hpr hp2_le, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hw_nn]; nlinarith
  have h1 : ∑ p ∈ primeSet x, ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ 169 * (Real.log (Real.log x) + 24) := by
    calc ∑ p ∈ primeSet x, ‖c_prime x δ p‖ ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ primeSet x, 169 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum fun p hp => by
          have hsq : ‖c_prime x δ p‖ ^ 2 ≤ 169 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hcp_le p hp) 2; norm_num at this; exact this
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg p)
      _ = 169 * ∑ p ∈ primeSet x, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 169 * (Real.log (Real.log x) + 24) := mul_le_mul_of_nonneg_left
          (sum_inv_prime_le_log_log_add ((Real.exp_le_exp.mpr (by norm_num : (4 : ℝ) ≤ 6)).trans hx)) (by norm_num)
  have h2 : ∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 98 := by
    have hinv2 : ∑ p ∈ primeSet (Real.sqrt x), (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 := by
      have hsub : primeSet (Real.sqrt x) ⊆ insert 2 (Finset.Ioc 2 (max 2 ⌊Real.sqrt x⌋₊)) := fun p hp => by
        obtain ⟨hIcc, _⟩ := Finset.mem_filter.mp hp; obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp hIcc
        by_cases hp2 : p = 2
        · subst hp2; exact Finset.mem_insert_self 2 _
        · exact Finset.mem_insert_of_mem (Finset.mem_Ioc.mpr ⟨by omega, hle.trans (le_max_right _ _)⟩)
      calc ∑ p ∈ primeSet (Real.sqrt x), (1 : ℝ) / ((p : ℝ) ^ 2)
          ≤ ∑ n ∈ insert 2 (Finset.Ioc 2 (max 2 ⌊Real.sqrt x⌋₊)), (1 : ℝ) / ((n : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (1 : ℝ) / ((2 : ℝ) ^ 2) + ∑ n ∈ Finset.Ioc 2 (max 2 ⌊Real.sqrt x⌋₊), (1 : ℝ) / ((n : ℝ) ^ 2) :=
            Finset.sum_insert (by simp)
        _ ≤ 1 / 4 + 1 / 2 := add_le_add (by norm_num) (sum_inv_sq_Ioc_le (by omega))
        _ ≤ 2 := by norm_num
    calc ∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2)
        ≤ ∑ p ∈ primeSet (Real.sqrt x), 49 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := Finset.sum_le_sum fun p hp => by
          have hsq : ‖c_primeSq x δ p‖ ^ 2 ≤ 49 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hsq_le p hp) 2; norm_num at this; exact this
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = 49 * ∑ p ∈ primeSet (Real.sqrt x), (1 : ℝ) / ((p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 98 := by linarith
  linarith

set_option maxHeartbeats 800000 in
private lemma bld_mid_pointwise_ceil {C_U T σ u : ℝ} (hRH : RiemannHypothesis)
    (hW : ∀ {t x δ : ℝ}, RiemannHypothesis → 12 ≤ t → 2 ≤ x → x ≤ t → 1 / t ≤ δ → δ ≤ 3 / 2 →
      W_delta δ t ≤ (P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
        (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) + C_U)
    (hT10k : 10000 ≤ T) (hL2_1000 : 1000 ≤ L_2 T) (hCU : C_U + 100 ≤ (L_2 T) ^ 2)
    (hL2sq_log : (L_2 T) ^ 2 ≤ Real.log T / 100) (he11 : 8 * Real.pi ≤ (1 / 4 : ℝ) * Real.exp (11 * L_3 T))
    (hL23_log : 1000 * (L_2 T) ^ 3 ≤ Real.log T)
    (hσ_lo : (1 / 4 : ℝ) * Real.exp (-L2Prime T) ≤ σ) (hσ_hi : σ ≤ 1)
    (hu1 : T - 1 ≤ u) (hu2 : u ≤ 2 * T + 1) :
    W_delta σ u ≤ 4 * Real.log T := by
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have he_eq : Real.exp (-L2Prime T) = Real.exp (11 * L_3 T) / Real.log T := by
    unfold L2Prime; rw [show -(L_2 T - 11 * L_3 T) = 11 * L_3 T - L_2 T by ring, Real.exp_sub]
    congr 1; unfold L_2; exact Real.exp_log hlogT_pos
  have h2_div_le : 2 / Real.log T ≤ σ := by
    rw [he_eq] at hσ_lo
    have h1 : 2 / Real.log T ≤ (1 / 4 : ℝ) * (Real.exp (11 * L_3 T) / Real.log T) := by
      rw [show (1 / 4 : ℝ) * (Real.exp (11 * L_3 T) / Real.log T) = ((1 / 4 : ℝ) * Real.exp (11 * L_3 T)) / Real.log T by ring]
      exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hlogT_pos.le
    linarith
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) h2_div_le
  set x0 : ℝ := Real.sqrt (Real.log T)
  have hx0_ge2 : 2 ≤ x0 := by rw [Real.le_sqrt (by norm_num) hlogT_pos.le]; nlinarith
  have hx0_le_u : x0 ≤ u := by
    have hlogT2 : 2 ≤ Real.log T := by nlinarith
    have h1 : x0 ≤ Real.log T := by rw [Real.sqrt_le_left hlogT_pos.le]; nlinarith
    have h2 : Real.log T ≤ T - 1 := by
      have hlt := Real.log_le_sub_one_of_pos (show 0 < T / 2 by positivity)
      rw [Real.log_div hT_pos.ne' two_ne_zero] at hlt; linarith [Real.log_two_lt_d9]
    linarith
  have hlogx0 : Real.log x0 = (1 / 2 : ℝ) * L_2 T := by
    dsimp only [x0]; rw [Real.log_sqrt hlogT_pos.le]; unfold L_2; ring
  have hZ0 : Z_lam (σ * Real.log x0) ≤ L_2 T := by
    have hlam2 : 2 / Real.log T ≤ σ * Real.log x0 := by
      rw [hlogx0]; nlinarith [div_pos one_pos hlogT_pos]
    have ha := (Z_lam_anti (by positivity) hlam2).trans (Z_lam_le_log_one_add_inv (by positivity))
    rw [one_div_div] at ha
    exact ha.trans (Real.log_le_log (by positivity) (by nlinarith))
  have h1u_le : 1 / u ≤ σ := by
    have h1 : Real.log T ≤ u := by linarith [Real.log_le_sub_one_of_pos hT_pos]
    have h2 : 1 / u ≤ 1 / Real.log T := one_div_le_one_div_of_le hlogT_pos h1
    have h3 : 1 / Real.log T ≤ 2 / Real.log T := div_le_div_of_nonneg_right (by norm_num) hlogT_pos.le
    linarith
  have hbfh := hW hRH (by linarith) hx0_ge2 hx0_le_u h1u_le (by linarith)
  have hP_bd : ‖P_x x0 σ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ (11 + 2 * L_2 T) * x0 := by
    unfold P_x; refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ primeSet x0, ‖c_prime x0 σ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖
        ≤ ∑ _p ∈ primeSet x0, (11 + 2 * L_2 T) := Finset.sum_le_sum fun p hp => by
          have hpr := primeSet_prime _ p hp
          have hp_le : (p : ℝ) ≤ x0 := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le (by linarith))
          have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
          have hu1 : Real.log (p : ℝ) / Real.log x0 ≤ 1 := (div_le_one (by rw [hlogx0]; positivity)).mpr (Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le)
          have hb2 := (abs_b_delta_prime_add_one_le hpr hp_le hσ_pos).2
          have hprod : 2 * (Real.log (p : ℝ) / Real.log x0) * (1 - Real.log (p : ℝ) / Real.log x0) ≤ 2 := by
            nlinarith [div_nonneg hlp_nn (by rw [hlogx0]; positivity : 0 ≤ Real.log x0)]
          have hZ0_nn : 0 ≤ Z_lam (σ * Real.log x0) := Z_lam_nonneg (by rw [hlogx0]; positivity)
          have hpow : (p : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpr.pos,
            show (-(((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) by simp,
            c_prime, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
          have hprp : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by norm_num)
          exact (mul_le_of_le_one_right (by positivity) hprp).trans ((mul_le_of_le_one_right (abs_nonneg _) hpow).trans (by nlinarith))
      _ = ((primeSet x0).card : ℝ) * (11 + 2 * L_2 T) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x0 * (11 + 2 * L_2 T) := by
          have hc : (primeSet x0).card ≤ ⌊x0⌋₊ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))) (by positivity)
      _ = (11 + 2 * L_2 T) * x0 := by ring
  have hQ_bd : ‖Q_sq_x x0 σ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ (11 + 2 * L_2 T) * x0 := by
    unfold Q_sq_x; refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ primeSet (Real.sqrt x0), ‖c_primeSq x0 σ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖
        ≤ ∑ _p ∈ primeSet (Real.sqrt x0), (11 + 2 * L_2 T) := Finset.sum_le_sum fun p hp => by
          have hpr := primeSet_prime _ p hp
          have hp_le : (p : ℝ) ≤ Real.sqrt x0 := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le (Real.sqrt_nonneg _))
          have hp2_le : (p : ℝ) ^ 2 ≤ x0 := by have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2; rwa [Real.sq_sqrt (by linarith)] at this
          have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log x0 := div_pos (mul_pos two_pos (Real.log_pos (by exact_mod_cast hpr.one_lt))) (by rw [hlogx0]; positivity)
          have hu1 : 2 * Real.log (p : ℝ) / Real.log x0 ≤ 1 := by
            rw [div_le_one (by rw [hlogx0]; positivity)]
            have h := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hpr.pos) 2) hp2_le; rwa [Real.log_pow, Nat.cast_ofNat] at h
          have hlam_pos : 0 < σ * Real.log x0 := by rw [hlogx0]; positivity
          have hw_nn : 0 ≤ w_lambda (σ * Real.log x0) (2 * Real.log (p : ℝ) / Real.log x0) := by
            rw [← g_lambda_mul_exp_neg]; exact mul_nonneg (g_lambda_bounds hlam_pos hu0 hu1).1 (Real.exp_pos _).le
          have hw_bd := w_lambda_le_uniform hlam_pos hu0 hu1
          have hprod : 2 * (2 * Real.log (p : ℝ) / Real.log x0) * (1 - 2 * Real.log (p : ℝ) / Real.log x0) ≤ 2 := by nlinarith
          have hZ0_nn : 0 ≤ Z_lam (σ * Real.log x0) := Z_lam_nonneg (by rw [hlogx0]; positivity)
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (pow_pos hpr.pos 2),
            show (-(((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) by simp,
            c_primeSq, b_delta_prime_sq_mul_rpow hpr hp2_le, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hw_nn]
          have hprp : ((p ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_pow 2 p hpr.pos) (by norm_num)
          exact (mul_le_of_le_one_right (by positivity) hprp).trans (by nlinarith)
      _ = ((primeSet (Real.sqrt x0)).card : ℝ) * (11 + 2 * L_2 T) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x0 * (11 + 2 * L_2 T) := by
          have hc : (primeSet (Real.sqrt x0)).card ≤ ⌊Real.sqrt x0⌋₊ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
          have hrt : Real.sqrt x0 ≤ x0 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
          exact mul_le_mul_of_nonneg_right (((Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg _))).trans hrt) (by positivity)
      _ = (11 + 2 * L_2 T) * x0 := by ring
  have hS0 : (P_x x0 σ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) +
      Q_sq_x x0 σ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)).re ≤ Real.log T := by
    have hsq : (2 * (11 + 2 * L_2 T)) ^ 2 ≤ Real.log T := by
      have h1 : (2 * (11 + 2 * L_2 T)) ^ 2 ≤ 100 * (L_2 T) ^ 2 := by nlinarith [hL2_1000]
      linarith
    have h1 : 2 * (11 + 2 * L_2 T) ≤ x0 := (Real.le_sqrt (by positivity) hlogT_pos.le).mpr hsq
    have h2 : x0 * x0 = Real.log T := Real.mul_self_sqrt hlogT_pos.le
    have h3 : (P_x x0 σ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) +
          Q_sq_x x0 σ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)).re ≤
        ‖P_x x0 σ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ +
        ‖Q_sq_x x0 σ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_add_le _ _))
    have h4 : (2 * (11 + 2 * L_2 T)) * x0 ≤ x0 * x0 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    linarith [h3, hP_bd, hQ_bd, h4, h2]
  have hlogt_le : Real.log (u / (2 * Real.pi)) ≤ Real.log T :=
    Real.log_le_log (div_pos (by linarith) (by positivity))
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three]))
  have hrem : (Real.log (u / (2 * Real.pi)) / Real.log x0 + 6) * Z_lam (σ * Real.log x0) ≤ 2 * Real.log T + 6 * L_2 T := by
    have h1 : Real.log (u / (2 * Real.pi)) / Real.log x0 ≤ 2 * Real.log T / L_2 T := by
      rw [hlogx0, div_le_div_iff₀ (by positivity) (by linarith)]
      have hpos : 0 ≤ L_2 T := by linarith
      have := mul_le_mul_of_nonneg_right hlogt_le hpos; linarith
    have h2 := mul_le_mul (add_le_add h1 (le_refl (6 : ℝ))) hZ0 (Z_lam_nonneg (show 0 < σ * Real.log x0 by rw [hlogx0]; positivity)) (by positivity)
    have h3 : (2 * Real.log T / L_2 T + 6) * L_2 T = 2 * Real.log T + 6 * L_2 T := by field_simp [(by linarith : L_2 T ≠ 0)]
    linarith
  have h6L2 : 6 * L_2 T + C_U ≤ Real.log T := by
    have : 6 * L_2 T ≤ (L_2 T) ^ 2 := by nlinarith [hL2_1000]
    linarith
  linarith [hbfh, hS0, hrem, h6L2]

private lemma bld_mid_tail_decay {q : ℕ} {V C_bld M0 L2 L3 : ℝ}
    (hCbld : 10 ≤ C_bld) (hM0 : 1 ≤ M0) (hL2 : 1000 ≤ L2) (hL3 : 100 ≤ L3)
    (hL3_exp : Real.exp L3 = L2) (hM0_eq : M0 = L3 ^ (1 / 5 : ℝ))
    (h45 : 20000 * C_bld ≤ L3 ^ (4 / 5 : ℝ)) (hV_lo : L2 ^ 2 ≤ V)
    (hq_ge : V / (800 * C_bld * M0) ≤ (q : ℝ)) (hq_le : (q : ℝ) ≤ V / (400 * C_bld * M0)) :
    (16 * (q : ℝ) * (200 * L2) / V ^ 2) ^ q ≤ Real.exp (-10 * V) := by
  have hV_pos : 0 < V := by nlinarith
  have hC0 : C_bld ≠ 0 := by linarith
  have hM0_ne : M0 ≠ 0 := by linarith
  have hbase : 16 * (q : ℝ) * (200 * L2) / V ^ 2 ≤ 1 / L2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hV_pos) (by linarith)]
    have h1 : 16 * (q : ℝ) * (200 * L2) ≤ 8 * L2 * V / (C_bld * M0) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 16))
        (show 0 ≤ 200 * L2 by linarith)
      have hrew : 16 * (V / (400 * C_bld * M0)) * (200 * L2) = 8 * L2 * V / (C_bld * M0) := by
        field_simp [hC0, hM0_ne]; ring
      linarith
    have hcm : 8 ≤ C_bld * M0 := by nlinarith
    have h2 : 8 * L2 * V / (C_bld * M0) ≤ L2 * V := by
      rw [div_le_iff₀ (by linarith)]
      have hpos : 0 ≤ L2 * V := mul_nonneg (by linarith) hV_pos.le
      nlinarith
    have h3 : L2 * V * L2 ≤ V ^ 2 := by nlinarith
    nlinarith
  have hinv_eq : 1 / L2 = Real.exp (-L3) := by rw [Real.exp_neg, one_div, hL3_exp]
  calc (16 * (q : ℝ) * (200 * L2) / V ^ 2) ^ q
      ≤ (Real.exp (-L3)) ^ q := by rw [← hinv_eq]; exact pow_le_pow_left₀ (by positivity) hbase q
    _ = Real.exp (-((q : ℝ) * L3)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-10 * V) := Real.exp_le_exp.mpr (by
        have hL3_eq : L3 / M0 = L3 ^ (4 / 5 : ℝ) := by
          rw [hM0_eq]; conv_lhs => arg 1; rw [← Real.rpow_one L3]
          rw [← Real.rpow_sub (by linarith : 0 < L3)]; norm_num
        have h1 : (V / (800 * C_bld)) * (L3 / M0) ≤ (q : ℝ) * L3 := by
          have := mul_le_mul_of_nonneg_right hq_ge (by linarith : 0 ≤ L3)
          have hrew : V / (800 * C_bld * M0) * L3 = (V / (800 * C_bld)) * (L3 / M0) := by field_simp [hC0, hM0_ne]
          linarith
        rw [hL3_eq] at h1
        have h3 : 10 ≤ L3 ^ (4 / 5 : ℝ) / (800 * C_bld) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        have h2 : 10 * V ≤ (V / (800 * C_bld)) * L3 ^ (4 / 5 : ℝ) := by
          rw [show (V / (800 * C_bld)) * L3 ^ (4 / 5 : ℝ) = V * (L3 ^ (4 / 5 : ℝ) / (800 * C_bld)) by ring]
          nlinarith
        linarith)

set_option maxHeartbeats 1200000 in
/-- **RH-Only `BLD(M₀)` Mid-Window Pointwise Ceiling & Single-Regime Tail (`bld_mid_pointwise_and_tail`):**
Under **`RiemannHypothesis` alone (ZERO `HardGap`!)**, at `M₀ = topSliverM0 T = (L₃ T)^{1/5}` and
`σ ∈ [(1/4) exp (-L2Prime T), 1]`, on any measurable `U ⊆ [T - 1, 2 T + 1]` whose points satisfy
`roof_ibp_hadamard_bound`'s `Ncount` bound at `2 M₀`:
1. `W_delta σ u ≤ 4 log T` for all `u ∈ U`;
2. `volume.real (U ∩ {W_delta σ > V}) / T ≤ C_t exp (-10 V)` for all `V ∈ [(L₂ T)², 4 log T]`. -/
theorem bld_mid_pointwise_and_tail :
    ∃ C_t T_t : ℝ, 0 < C_t ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_t ∧
      (RiemannHypothesis → ∀ {T σ : ℝ} {U : Set ℝ}, T_t ≤ T →
        (1 / 4 : ℝ) * Real.exp (-L2Prime T) ≤ σ → σ ≤ 1 →
        U ⊆ Set.Icc (T - 1) (2 * T + 1) →
        (∀ u ∈ U, ∀ x : ℝ, 0 < x → x ≤ (2 * (T + 1) + 1) / σ →
          (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤
            4 * (2 * topSliverM0 T) * (σ / alpha0 (T - 1)) * max 1 x) →
        (∀ u ∈ U, W_delta σ u ≤ 4 * Real.log T) ∧
        (∀ V : ℝ, (L_2 T) ^ 2 ≤ V → V ≤ 4 * Real.log T →
          volume.real (U ∩ {u : ℝ | V < W_delta σ u}) / T ≤ C_t * Real.exp (-10 * V))) := by
  obtain ⟨C_rf, hCrf, hroof⟩ := roof_ibp_hadamard_bound
  obtain ⟨C_U, hCU, hW⟩ := W_delta_le_prime_sq_uniform
  obtain ⟨C_mv, hCmv, h25⟩ := bfh_lemma25_cont_moment
  set C_bld : ℝ := 4 * C_roof + 10
  have hCbld : 10 ≤ C_bld := by dsimp only [C_bld]; unfold C_roof; linarith [Real.pi_gt_three]
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hL3_45 : Tendsto (fun T : ℝ => (L_3 T) ^ (4 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp hL3_top
  have hM0_top : Tendsto topSliverM0 atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hL3_top
  have hL2_3 : Tendsto (fun T : ℝ => (L_2 T) ^ 3 / Real.log T) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
    have h3 := (h.mul h).mul h; simp only [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 2)] with T hT
    have hlt : 0 < Real.log T := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
      (by rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hT)
    simp only [Function.comp_apply, L_2, div_mul_div_comm]
    rw [show Real.log (Real.log T) * Real.log (Real.log T) * Real.log (Real.log T) = (Real.log (Real.log T)) ^ 3 by ring,
      ← Real.rpow_add hlt, ← Real.rpow_add hlt, show (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hev : ∀ᶠ T : ℝ in atTop,
      10000 ≤ T ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T ∧
      1000 ≤ L_2 T ∧ 100 ≤ L_3 T ∧ 1 ≤ topSliverM0 T ∧
      20000 * C_bld ≤ (L_3 T) ^ (4 / 5 : ℝ) ∧
      4 * (C_rf + C_U + 100) ≤ (L_2 T) ^ 2 ∧
      1000 * C_bld * topSliverM0 T ≤ (L_2 T) ^ 2 ∧
      (L_2 T) ^ 2 ≤ Real.log T / 100 ∧
      8 * Real.pi ≤ (1 / 4 : ℝ) * Real.exp (11 * L_3 T) ∧
      1000 * (L_2 T) ^ 3 ≤ Real.log T := by
    filter_upwards [Filter.eventually_ge_atTop (max 10000 (Real.exp (Real.exp (Real.exp 3)))),
      hL2_top.eventually (Filter.eventually_ge_atTop (max 1000 (C_rf + C_U + 1000 * C_bld + 100))),
      hL3_top.eventually (Filter.eventually_ge_atTop 100),
      hM0_top.eventually (Filter.eventually_ge_atTop 1),
      hL3_45.eventually (Filter.eventually_ge_atTop (20000 * C_bld)),
      (tendsto_order.mp hL2_3).2 (1 / 1000) (by norm_num)] with T hT hL2 hL3 hM0 h45 hd3
    have hlogT : 0 < Real.log T := Real.log_pos (by linarith [le_max_left 10000 (Real.exp (Real.exp (Real.exp 3)))])
    have hM0_le : topSliverM0 T ≤ L_3 T := by
      unfold topSliverM0
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 5 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
    have hL3_le : L_3 T ≤ L_2 T := Real.log_le_self (by linarith [le_max_left 1000 (C_rf + C_U + 1000 * C_bld + 100)])
    have hL2_big := le_trans (le_max_right 1000 (C_rf + C_U + 1000 * C_bld + 100)) hL2
    have hL2_1000 := le_trans (le_max_left 1000 (C_rf + C_U + 1000 * C_bld + 100)) hL2
    have he11 : 8 * Real.pi ≤ (1 / 4 : ℝ) * Real.exp (11 * L_3 T) := by
      linarith [Real.add_one_le_exp (11 * L_3 T), Real.pi_lt_four]
    have h3 : 1000 * (L_2 T) ^ 3 ≤ Real.log T := by linarith [(div_lt_iff₀ hlogT).mp hd3]
    refine ⟨le_trans (le_max_left _ _) hT, le_trans (le_max_right _ _) hT, hL2_1000, hL3, hM0, h45,
      by nlinarith, by nlinarith, by nlinarith, he11, h3⟩
  obtain ⟨T_t, hTt⟩ := Filter.eventually_atTop.mp hev
  refine ⟨8 * (1 + C_mv), max T_t (Real.exp (Real.exp (Real.exp 3))), by positivity, le_max_right _ _,
    fun hRH {T σ U} hT hσ_lo hσ_hi hU_sub hNcnt => ?_⟩
  obtain ⟨hT10k, _, hL2_1000, hL3_100, hM0_1, h45, hCrf_le, hM0_sq, hL2sq_log, he11, hL23_log⟩ :=
    hTt T (le_trans (le_max_left _ _) hT)
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hT1_ge : 1000 ≤ T - 1 := by linarith
  have hLT1_pos : 0 < L_T (T - 1) := L_T_pos (by linarith [Real.pi_lt_four])
  have hLT1_le : L_T (T - 1) ≤ Real.log T := by
    unfold L_T
    exact Real.log_le_log (div_pos (by linarith) (by positivity))
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three]))
  have hLT1_ge : Real.log T / 2 ≤ L_T (T - 1) := by
    unfold L_T
    rw [Real.log_div (by linarith) (by positivity)]
    have h2 := Real.log_le_log (by positivity) (show T / 2 ≤ T - 1 by linarith)
    rw [Real.log_div hT_pos.ne' two_ne_zero] at h2
    have hl2p : Real.log (2 * Real.pi) ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi), Real.pi_lt_four]
    linarith [Real.log_two_lt_d9]
  have hα₀_pos : 0 < alpha0 (T - 1) := alpha0_pos (by linarith [Real.pi_lt_four])
  have hα₀_le_σ : alpha0 (T - 1) ≤ σ := by
    have he_eq : Real.exp (-L2Prime T) = Real.exp (11 * L_3 T) / Real.log T := by
      unfold L2Prime; rw [show -(L_2 T - 11 * L_3 T) = 11 * L_3 T - L_2 T by ring, Real.exp_sub]
      congr 1; unfold L_2; exact Real.exp_log hlogT_pos
    have h1 : alpha0 (T - 1) ≤ (4 * Real.pi) / Real.log T := by
      unfold alpha0; rw [div_le_div_iff₀ hLT1_pos hlogT_pos]; nlinarith [Real.pi_pos, hLT1_ge]
    have h2 : (4 * Real.pi) / Real.log T ≤ (1 / 4 : ℝ) * (Real.exp (11 * L_3 T) / Real.log T) := by
      rw [show (1 / 4 : ℝ) * (Real.exp (11 * L_3 T) / Real.log T) = ((1 / 4 : ℝ) * Real.exp (11 * L_3 T)) / Real.log T by ring]
      exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hlogT_pos.le
    rw [he_eq] at hσ_lo; linarith
  have hσ_pos : 0 < σ := lt_of_lt_of_le hα₀_pos hα₀_le_σ
  refine ⟨fun u hu => bld_mid_pointwise_ceil hRH hW hT10k hL2_1000 (by linarith) hL2sq_log he11 hL23_log hσ_lo hσ_hi (hU_sub hu).1 (hU_sub hu).2,
    fun V hV_lo hV_hi => ?_⟩
  have hV_pos : 0 < V := by nlinarith
  set β : ℝ := 100 * C_bld * topSliverM0 T / V
  set x : ℝ := Real.exp (β * Real.log T)
  set δ_sh : ℝ := 1 / (β * L_T (T - 1))
  set σ1 : ℝ := σ + δ_sh
  set q : ℕ := ⌊V / (400 * C_bld * topSliverM0 T)⌋₊
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_le : β ≤ 1 / 10 := by dsimp only [β]; rw [div_le_iff₀ hV_pos]; nlinarith
  have hlogx : Real.log x = β * Real.log T := Real.log_exp _
  have hlogx_ge : 25 * C_bld * topSliverM0 T ≤ Real.log x := by
    rw [hlogx]; dsimp only [β]
    rw [show 100 * C_bld * topSliverM0 T / V * Real.log T = (100 * C_bld * topSliverM0 T) * (Real.log T / V) by ring]
    have h1 : 1 / 4 ≤ Real.log T / V := (le_div_iff₀ hV_pos).mpr (by linarith)
    have h0 : 0 ≤ C_bld * topSliverM0 T := by positivity
    nlinarith
  have h25_le : 25 ≤ 25 * C_bld * topSliverM0 T := by
    have hcm : 10 ≤ C_bld * topSliverM0 T := by
      simpa using mul_le_mul hCbld hM0_1 zero_le_one (by linarith only [hCbld])
    linarith only [hcm]
  have hx_e6 : Real.exp 6 ≤ x := Real.exp_le_exp.mpr (by rw [← hlogx]; linarith)
  have hx_le_T1 : x ≤ T - 1 := by
    have hlt := Real.log_le_log (by positivity) (show T / 2 ≤ T - 1 by linarith)
    rw [Real.log_div hT_pos.ne' two_ne_zero] at hlt
    have hblt : β * Real.log T ≤ (1 / 10 : ℝ) * Real.log T := mul_le_mul_of_nonneg_right hβ_le hlogT_pos.le
    have hlogT10 : 10 ≤ Real.log T := by
      have h1 : (1000 : ℝ) ^ 2 ≤ (L_2 T) ^ 2 := by nlinarith [hL2_1000]
      linarith
    calc x = Real.exp (β * Real.log T) := rfl
      _ ≤ Real.exp (Real.log (T - 1)) := Real.exp_le_exp.mpr (by linarith [Real.log_two_lt_d9])
      _ = T - 1 := Real.exp_log (by linarith)
  have hδ_pos : 0 < δ_sh := by dsimp only [δ_sh]; positivity
  have hδ_le : δ_sh ≤ 1 / 2 := by
    dsimp only [δ_sh]; rw [div_le_iff₀ (by positivity)]
    have h1 : β * (Real.log T / 2) ≤ β * L_T (T - 1) := mul_le_mul_of_nonneg_left hLT1_ge hβ_pos.le
    linarith [hlogx_ge, hlogx]
  have hσ1_le : σ1 ≤ 3 / 2 := by dsimp only [σ1]; linarith
  have hlam_ge1 : 1 ≤ σ1 * Real.log x := by
    have h1 : δ_sh * Real.log x = Real.log T / L_T (T - 1) := by dsimp only [δ_sh]; rw [hlogx]; field_simp [hβ_pos.ne', hLT1_pos.ne']
    have h2 : 1 ≤ Real.log T / L_T (T - 1) := (one_le_div hLT1_pos).mpr hLT1_le
    have h3 : 0 ≤ σ * Real.log x := mul_nonneg hσ_pos.le (by linarith)
    calc (1 : ℝ) ≤ δ_sh * Real.log x := h1 ▸ h2
      _ ≤ σ * Real.log x + δ_sh * Real.log x := le_add_of_nonneg_left h3
      _ = σ1 * Real.log x := by dsimp only [σ1]; ring
  have hZ1 : Z_lam (σ1 * Real.log x) ≤ 1 := Z_lam_le_one_of_ge_one hlam_ge1
  have hpt_S : ∀ T' : ℝ, T - 1 ≤ T' → T' ≤ T + 1 → ∀ u ∈ U, T' ≤ u → u ≤ 2 * T' →
      V < W_delta σ u → V / 2 ≤ |S_x x σ1 u| := fun T' hT'1 hT'2 u hu hu1 hu2 hVu => by
    have hT'_ge : 1000 ≤ T' := by linarith
    have hLT'_pos : 0 < L_T T' := L_T_pos (by linarith [Real.pi_lt_four])
    have hα₀'_pos : 0 < alpha0 T' := alpha0_pos (by linarith [Real.pi_lt_four])
    have hα₀'_le : alpha0 T' ≤ alpha0 (T - 1) := by
      unfold alpha0 L_T
      exact div_le_div_of_nonneg_left (by positivity) hLT1_pos
        (Real.log_le_log (div_pos (by linarith) (by positivity)) (div_le_div_of_nonneg_right hT'1 (by positivity)))
    have hα₀'_le_σ : alpha0 T' ≤ σ := hα₀'_le.trans hα₀_le_σ
    have hroof_u := (hroof hT'_ge (by linarith : 1 ≤ 2 * topSliverM0 T) ((one_le_div hα₀'_pos).mpr hα₀'_le_σ)
      (div_pos hδ_pos hα₀'_pos) hu1 hu2
      (by rw [show (σ / alpha0 T' + δ_sh / alpha0 T') * alpha0 T' = σ1 by
            dsimp only [σ1]; field_simp [hα₀'_pos.ne']]; exact hσ1_le)
      (by intro z hz0 hz_hi
          rw [show σ / alpha0 T' * alpha0 T' = σ by field_simp [hα₀'_pos.ne']] at hz_hi ⊢
          have hz_hi2 : z ≤ (2 * (T + 1) + 1) / σ := hz_hi.trans (div_le_div_of_nonneg_right (by linarith) hσ_pos.le)
          have hnc := hNcnt u hu z hz0 hz_hi2
          have hdiv_le : σ / alpha0 (T - 1) ≤ σ / alpha0 T' := div_le_div_of_nonneg_left hσ_pos.le hα₀'_pos hα₀'_le
          exact hnc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) (by positivity)))).2 hRH
    rw [show σ / alpha0 T' * alpha0 T' = σ by field_simp [hα₀'_pos.ne'],
      show (σ / alpha0 T' + δ_sh / alpha0 T') * alpha0 T' = σ1 by dsimp only [σ1]; field_simp [hα₀'_pos.ne']] at hroof_u
    have hζ0 : 0 < ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hσ_pos (by linarith only [hu1, hT'_ge]))
    have hζ1 : 0 < ‖riemannZeta (((1 / 2 + σ1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH (add_pos hσ_pos hδ_pos) (by linarith only [hu1, hT'_ge]))
    have hdiff : W_delta σ u - W_delta σ1 u =
        Real.log (‖riemannZeta (((1 / 2 + σ1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) := by
      unfold W_delta; rw [Real.log_inv, Real.log_inv, Real.log_div hζ1.ne' hζ0.ne']; ring
    have hshift_W : W_delta σ u - W_delta σ1 u ≤ (4 * C_roof * topSliverM0 T) * (δ_sh / alpha0 T') + C_rf + 1 := by
      have hpi_neg : 0 ≤ Real.pi * (δ_sh / alpha0 T') := mul_nonneg Real.pi_pos.le (div_pos hδ_pos hα₀'_pos).le
      rw [hdiff]
      have hr : (2 * C_roof * (2 * topSliverM0 T) - Real.pi) * (δ_sh / alpha0 T') =
          (4 * C_roof * topSliverM0 T) * (δ_sh / alpha0 T') - Real.pi * (δ_sh / alpha0 T') := by ring
      linarith
    have h1u_le : 1 / u ≤ σ1 := by
      have h1 : Real.log T ≤ u := by linarith [Real.log_le_sub_one_of_pos hT_pos]
      have h2 : 1 / u ≤ 1 / Real.log T := one_div_le_one_div_of_le hlogT_pos h1
      have h3 : 1 / Real.log T ≤ δ_sh := by
        dsimp only [δ_sh]
        have hbl : β * L_T (T - 1) ≤ Real.log T := by
          calc β * L_T (T - 1) ≤ (1 / 10 : ℝ) * Real.log T := mul_le_mul hβ_le hLT1_le hLT1_pos.le (by norm_num)
            _ ≤ Real.log T := by linarith
        exact one_div_le_one_div_of_le (by positivity) hbl
      dsimp only [σ1]; linarith
    have hbfh_u := hW hRH (by linarith) (by linarith [Real.add_one_le_exp (6 : ℝ), hx_e6])
      (hx_le_T1.trans (by linarith)) h1u_le hσ1_le
    have hlogt_le : Real.log (u / (2 * Real.pi)) ≤ Real.log T :=
      Real.log_le_log (div_pos (by linarith) (by positivity))
        ((div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three]))
    have hrem1 : (Real.log (u / (2 * Real.pi)) / Real.log x + 6) * Z_lam (σ1 * Real.log x) ≤ 1 / β + 6 := by
      have h1 : Real.log (u / (2 * Real.pi)) / Real.log x ≤ 1 / β := by
        rw [hlogx, div_le_div_iff₀ (mul_pos hβ_pos hlogT_pos) hβ_pos]
        exact (mul_le_mul_of_nonneg_right hlogt_le hβ_pos.le).trans_eq (by ring)
      have h16 : Real.log (u / (2 * Real.pi)) / Real.log x + 6 ≤ 1 / β + 6 := by linarith only [h1]
      exact (mul_le_mul h16 hZ1 (Z_lam_nonneg (lt_of_lt_of_le zero_lt_one hlam_ge1)) (by positivity)).trans (by rw [mul_one])
    have hLT'_le : L_T T' ≤ 2 * L_T (T - 1) := by
      have hlt_le : L_T T' ≤ Real.log T := by
        unfold L_T; exact Real.log_le_log (div_pos (by linarith only [hT'_ge]) (by positivity))
          ((div_le_iff₀ (by positivity)).mpr (by nlinarith only [Real.pi_gt_three, hT'2, hT10k]))
      linarith only [hlt_le, hLT1_ge]
    have hsh_b : δ_sh / alpha0 T' ≤ 1 / β := by
      dsimp only [δ_sh]; unfold alpha0
      rw [div_div_div_eq, div_le_div_iff₀ (mul_pos (mul_pos hβ_pos hLT1_pos) (by positivity)) hβ_pos]
      have h1 : L_T T' ≤ 2 * Real.pi * L_T (T - 1) := by nlinarith only [Real.pi_gt_three, hLT1_pos, hLT'_le]
      have h2 := mul_le_mul_of_nonneg_right h1 hβ_pos.le
      linarith only [h2]
    have htot_rem : (4 * C_roof * topSliverM0 T) * (δ_sh / alpha0 T') + (1 / β + 6) + C_rf + C_U + 1 ≤ V / 2 := by
      have hCr_nn : 0 ≤ C_roof := by unfold C_roof; positivity
      have h1 : (4 * C_roof * topSliverM0 T) * (δ_sh / alpha0 T') ≤ (4 * C_roof * topSliverM0 T) / β := by
        rw [div_eq_mul_one_div (4 * C_roof * topSliverM0 T) β]; exact mul_le_mul_of_nonneg_left hsh_b (by positivity)
      have h2 : (4 * C_roof * topSliverM0 T + 1) / β ≤ V / 4 := by
        dsimp only [β]; rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]; dsimp only [C_bld]
        have h4cr : 4 * C_roof * topSliverM0 T + 1 ≤ 25 * (4 * C_roof + 10) * topSliverM0 T := by nlinarith only [hM0_1, hCr_nn]
        have hV4 := mul_le_mul_of_nonneg_right h4cr (show 0 ≤ V / 4 by linarith only [hV_pos])
        linarith only [hV4]
      have h3 : (4 * C_roof * topSliverM0 T) / β + 1 / β = (4 * C_roof * topSliverM0 T + 1) / β := by ring
      have h4 : C_rf + C_U + 7 ≤ V / 4 := by linarith only [hCrf_le, hV_lo]
      linarith only [h1, h2, h3, h4]
    have hS_ge : V / 2 ≤ S_x x σ1 u := by unfold S_x; linarith only [hVu, hshift_W, hbfh_u, hrem1, htot_rem]
    exact hS_ge.trans (le_abs_self _)
  have hq_ge : V / (800 * C_bld * topSliverM0 T) ≤ (q : ℝ) := by
    have h1 : V / (400 * C_bld * topSliverM0 T) - 1 < (q : ℝ) := Nat.sub_one_lt_floor _
    have hcm0 : 0 ≤ C_bld * topSliverM0 T := mul_nonneg (by linarith only [hCbld]) (by linarith only [hM0_1])
    have h2 : 2 ≤ V / (400 * C_bld * topSliverM0 T) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hM0_sq, hV_lo, hcm0])
    have hhalf : V / (800 * C_bld * topSliverM0 T) = V / (400 * C_bld * topSliverM0 T) / 2 := by
      field_simp [(by linarith only [hCbld] : C_bld ≠ 0), (by linarith only [hM0_1] : topSliverM0 T ≠ 0)]; ring
    linarith only [h1, h2, hhalf]
  have hq_le : (q : ℝ) ≤ V / (400 * C_bld * topSliverM0 T) := Nat.floor_le (by positivity)
  have hvar : (∑ p ∈ primeSet x, ‖c_prime x σ1 p‖ ^ 2 / (p : ℝ)) +
      (∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x σ1 p‖ ^ 2 / ((p : ℝ) ^ 2)) ≤ 200 * L_2 T := by
    have h1 := mid_variance_bound_of_Z_le_one hx_e6 (add_pos hσ_pos hδ_pos) hZ1
    have hllx : Real.log (Real.log x) ≤ L_2 T := Real.log_le_log (by linarith only [hlogx_ge, h25_le])
      (by rw [hlogx]; have := mul_le_mul_of_nonneg_right hβ_le hlogT_pos.le; linarith only [this, hlogT_pos])
    linarith only [h1, hllx, hL2_1000]
  have hdec : (16 * (q : ℝ) * (200 * L_2 T) / V ^ 2) ^ q ≤ Real.exp (-10 * V) :=
    bld_mid_tail_decay hCbld hM0_1 hL2_1000 hL3_100 (Real.exp_log (by linarith)) rfl h45 hV_lo hq_ge hq_le
  have hcont_S : Continuous (fun u : ℝ => |S_x x σ1 u| ^ (2 * q)) := by
    have hcTerm : ∀ (a : ℂ) (m : ℕ), 1 ≤ m → Continuous (fun u : ℝ => a * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) :=
      fun a m hm => by
      have heq : (fun u : ℝ => a * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) =
          fun u : ℝ => a * Complex.exp (Complex.log (m : ℂ) * (-(((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) := by
        ext u; rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
      rw [heq]; fun_prop
    have hcSum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ), (∀ p ∈ s, Continuous (f p)) → Continuous (fun u => ∑ p ∈ s, f p u) :=
      fun s f hf => by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        rw [show (fun u => ∑ p ∈ insert a s, f p u) = fun u => f a u + ∑ p ∈ s, f p u by ext u; exact Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self _ _)).add (ih fun p hp => hf p (Finset.mem_insert_of_mem hp))
    exact ((Complex.continuous_re.comp ((hcSum _ _ fun p hp => hcTerm _ p (primeSet_prime _ p hp).pos).add
      (hcSum _ _ fun p hp => hcTerm _ (p ^ 2) (Nat.pow_pos (primeSet_prime _ p hp).pos)))).abs).pow _
  have hwin : ∀ T' : ℝ, T - 1 ≤ T' → T' ≤ T + 1 →
      volume.real {u ∈ Set.Icc T' (2 * T') | (V / 2) ^ (2 * q) ≤ |S_x x σ1 u| ^ (2 * q)} / T ≤
        4 * (1 + C_mv) * Real.exp (-10 * V) := fun T' hT'1 hT'2 => by
    have hT'pos : 0 < T' := by linarith
    set B : ℕ := max 1 ⌊x⌋₊
    have hB_le : (B : ℝ) ≤ x := by
      dsimp only [B]; push_cast
      exact max_le (by linarith only [Real.add_one_le_exp (6 : ℝ), hx_e6])
        (Nat.floor_le (by linarith only [Real.exp_pos 6, hx_e6]))
    have hx2q : x ^ (2 * q) ≤ T' := by
      have h1 : ((2 * q : ℕ) : ℝ) * (β * Real.log T) ≤ Real.log T / 2 := by
        push_cast
        have h2 : 2 * (q : ℝ) * β ≤ 1 / 2 := by
          dsimp only [β]
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 2)) hβ_pos.le
          have h3 : 2 * (V / (400 * C_bld * topSliverM0 T)) * (100 * C_bld * topSliverM0 T / V) = 1 / 2 := by
            field_simp [hV_pos.ne', (by positivity : C_bld ≠ 0), (by positivity : topSliverM0 T ≠ 0)]; ring
          linarith
        have hm := mul_le_mul_of_nonneg_right h2 hlogT_pos.le; linarith only [hm]
      have h2 : Real.log T / 2 ≤ Real.log T' := by
        have := Real.log_le_log (by positivity) (show T / 2 ≤ T' by linarith)
        rw [Real.log_div hT_pos.ne' two_ne_zero] at this; linarith [Real.log_two_lt_d9]
      calc x ^ (2 * q) = Real.exp (((2 * q : ℕ) : ℝ) * (β * Real.log T)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (Real.log T') := Real.exp_le_exp.mpr (by linarith)
        _ = T' := Real.exp_log hT'pos
    have hBT : ((B ^ (2 * q) : ℕ) : ℝ) ≤ T' := by rw [Nat.cast_pow]; exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le _).trans hx2q
    have hPB2 : ∀ p ∈ primeSet (Real.sqrt x), p ≤ B := fun p hp =>
      le_trans ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans
        (Nat.floor_mono (by rw [Real.sqrt_le_left (by linarith [Real.exp_pos 6])]; nlinarith [Real.add_one_le_exp (6 : ℝ), hx_e6]))) (le_max_right _ _)
    have hmom := h25 (primeSet_prime x) (primeSet_prime (Real.sqrt x)) (le_max_left _ _)
      (fun p hp => le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 (le_max_right _ _))
      hPB2 (c_prime x σ1) (c_primeSq x σ1) hT'pos hBT
    have hE_meas : MeasurableSet {u : ℝ | u ∈ Set.Icc T' (2 * T') ∧ u ∈ {u | (V / 2) ^ (2 * q) ≤ |S_x x σ1 u| ^ (2 * q)}} := by
      have h1 : MeasurableSet (Set.Icc T' (2 * T')) := measurableSet_Icc
      have h2 : MeasurableSet {u : ℝ | (V / 2) ^ (2 * q) ≤ |S_x x σ1 u| ^ (2 * q)} :=
        measurableSet_le measurable_const hcont_S.measurable
      exact h1.inter h2
    have hmk := markov_cont hT'pos (fun u _ => by positivity : ∀ u ∈ Set.Icc T' (2 * T'), 0 ≤ |S_x x σ1 u| ^ (2 * q))
      hcont_S.continuousOn.integrableOn_Icc (E := {u | (V / 2) ^ (2 * q) ≤ |S_x x σ1 u| ^ (2 * q)})
      hE_meas (show 0 < (V / 2) ^ (2 * q) by positivity) (fun _ _ hu => hu)
    have hP_eq : P_cont T' {u | (V / 2) ^ (2 * q) ≤ |S_x x σ1 u| ^ (2 * q)} =
        volume.real {u ∈ Set.Icc T' (2 * T') | (V / 2) ^ (2 * q) ≤ |S_x x σ1 u| ^ (2 * q)} / T' := by
      unfold P_cont; rw [one_div_mul_eq_div]; rfl
    have hdiv_le : volume.real {u ∈ Set.Icc T' (2 * T') | (V / 2) ^ (2 * q) ≤ |S_x x σ1 u| ^ (2 * q)} / T ≤
        2 * P_cont T' {u | (V / 2) ^ (2 * q) ≤ |S_x x σ1 u| ^ (2 * q)} := by
      rw [hP_eq, show volume.real _ / T = (T' / T) * (volume.real _ / T') by field_simp [hT_pos.ne', hT'pos.ne']]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hT_pos).mpr (by linarith)) (by positivity)
    have hvar_nn : 0 ≤ (∑ p ∈ primeSet x, ‖c_prime x σ1 p‖ ^ 2 / (p : ℝ)) +
        (∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x σ1 p‖ ^ 2 / ((p : ℝ) ^ 2)) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
    have hfac_q : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
    have hE_bd : E_cont T' (fun u => |S_x x σ1 u| ^ (2 * q)) / (V / 2) ^ (2 * q) ≤ 2 * (1 + C_mv) * Real.exp (-10 * V) := by
      calc E_cont T' (fun u => |S_x x σ1 u| ^ (2 * q)) / (V / 2) ^ (2 * q)
          ≤ (2 * (1 + C_mv) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (200 * L_2 T) ^ q) / (V / 2) ^ (2 * q) :=
            div_le_div_of_nonneg_right (hmom.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvar_nn hvar q) (by positivity))) (by positivity)
        _ ≤ 2 * (1 + C_mv) * (16 * (q : ℝ) * (200 * L_2 T) / V ^ 2) ^ q := by
            have hden : (V / 2) ^ (2 * q) = (V ^ 2 / 4) ^ q := by rw [pow_mul, div_pow]; norm_num
            rw [hden]
            have hrew : (2 * (1 + C_mv) * (4 : ℝ) ^ q * (q : ℝ) ^ q * (200 * L_2 T) ^ q) / (V ^ 2 / 4) ^ q =
                2 * (1 + C_mv) * (16 * (q : ℝ) * (200 * L_2 T) / V ^ 2) ^ q := by
              rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, show (16 : ℝ) ^ q = (4 : ℝ) ^ q * (4 : ℝ) ^ q by rw [← mul_pow]; norm_num]
              field_simp [(pow_pos (sq_pos_of_pos hV_pos) q).ne', (pow_pos (show (0 : ℝ) < 4 by norm_num) q).ne']; ring
            rw [← hrew]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_q (by positivity)) (by positivity)) (by positivity)
        _ ≤ 2 * (1 + C_mv) * Real.exp (-10 * V) := mul_le_mul_of_nonneg_left hdec (by positivity)
    calc volume.real _ / T ≤ 2 * P_cont T' _ := hdiv_le
      _ ≤ 2 * (E_cont T' (fun u => |S_x x σ1 u| ^ (2 * q)) / (V / 2) ^ (2 * q)) := mul_le_mul_of_nonneg_left hmk (by norm_num)
      _ ≤ 4 * (1 + C_mv) * Real.exp (-10 * V) := by linarith
  set A1 : Set ℝ := {u ∈ Set.Icc (T - 1) (2 * (T - 1)) | (V / 2) ^ (2 * q) ≤ |S_x x σ1 u| ^ (2 * q)}
  set A2 : Set ℝ := {u ∈ Set.Icc (T + 1) (2 * (T + 1)) | (V / 2) ^ (2 * q) ≤ |S_x x σ1 u| ^ (2 * q)}
  have hcov : U ∩ {u : ℝ | V < W_delta σ u} ⊆ A1 ∪ A2 := fun u ⟨huU, hVu⟩ => by
    have huI := hU_sub huU
    by_cases hle : u ≤ 2 * (T - 1)
    · exact Or.inl ⟨⟨huI.1, hle⟩, pow_le_pow_left₀ (by positivity) (hpt_S (T - 1) le_rfl (by linarith) u huU huI.1 hle hVu) (2 * q)⟩
    · exact Or.inr ⟨⟨by linarith, by linarith [huI.2]⟩, pow_le_pow_left₀ (by positivity) (hpt_S (T + 1) (by linarith) le_rfl u huU (by linarith) (by linarith [huI.2]) hVu) (2 * q)⟩
  have hfin1 : volume A1 ≠ ⊤ := ne_top_of_le_ne_top (measure_Icc_lt_top (μ := volume)).ne (measure_mono fun _ h => h.1)
  have hfin2 : volume A2 ≠ ⊤ := ne_top_of_le_ne_top (measure_Icc_lt_top (μ := volume)).ne (measure_mono fun _ h => h.1)
  have hvol_le : volume.real (U ∩ {u : ℝ | V < W_delta σ u}) ≤ volume.real A1 + volume.real A2 := by
    calc volume.real (U ∩ {u : ℝ | V < W_delta σ u})
        ≤ volume.real (A1 ∪ A2) := ENNReal.toReal_mono (lt_top_iff_ne_top.mp (lt_of_le_of_lt (measure_union_le A1 A2)
            (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin1, lt_top_iff_ne_top.mpr hfin2⟩))) (measure_mono hcov)
      _ ≤ volume.real A1 + volume.real A2 := measureReal_union_le A1 A2
  calc volume.real (U ∩ {u : ℝ | V < W_delta σ u}) / T
      ≤ volume.real A1 / T + volume.real A2 / T := by rw [← add_div]; exact div_le_div_of_nonneg_right hvol_le hT_pos.le
    _ ≤ 8 * (1 + C_mv) * Real.exp (-10 * V) := by linarith [hwin (T - 1) le_rfl (by linarith), hwin (T + 1) (by linarith) le_rfl]

end

/-- Concrete non-vacuity witness for `MidWindowTail`. -/
example : ∃ C_t T_t : ℝ, 0 < C_t ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_t :=
  let ⟨C_t, T_t, hC, hT, _⟩ := bld_mid_pointwise_and_tail; ⟨C_t, T_t, hC, hT⟩
end BallotBessel.OmniSqrt2
