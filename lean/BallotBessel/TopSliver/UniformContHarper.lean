/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.SigmaHarperEvalMaster
import BallotBessel.CZCover.TopSliverCZExcision
import BallotBessel.OmniSqrt2.MidWindowTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — Uniform Growing-`C₁` Continuous-Abscissa Harper Moment (`UniformContHarper`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Proves `uniform_growing_cont_moment_bound`, generalizing the uniform growing-`C₁` Harper
moment bound (`B22MergedClumps.UniformGrowingHarper`) from single abscissa `alpha0 T` to
arbitrary continuous abscissa `σ ∈ [1 / (2 * Real.log T), 1 / 2]` on any measurable
`U ⊆ Set.Icc (T - 1) (2 * T + 1)` obeying the zero-density transfer bound at parameter `C₁`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Filter MeasureTheory Set
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambda
open BallotBessel.CZCover
open BallotBessel.OmniSqrt2
open MultiscaleBulk.OptHarper
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC (Z_lam Z_lam_nonneg P_x Q_sq_x primeSet c_prime W_delta)

namespace BallotBessel.TopSliver

noncomputable section

/-! ## 1. Uniform Growing-`C₁` Continuous-Abscissa Harper Moment Engine -/

private lemma sqStart_mono_bridge {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
    sqStart a ≤ sqStart b := by
  unfold sqStart
  refine max_le_max le_rfl (Nat.mul_le_mul_left 8 (Nat.ceil_mono ?_))
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) (Real.log_pos one_lt_two).le

set_option maxHeartbeats 800000 in
/-- Uniform growing-`(M₀, k)` continuous-abscissa Harper moment bound for `1 / 2 ≤ k ≤ K_max`,
`16 ≤ 40 * C_roof * M₀ ≤ L_2 T / 4`, and `σ ∈ [1 / (2 * Real.log T), 1 / 2]`. -/
theorem uniform_growing_cont_moment_bound (hRH : RiemannHypothesis) {K_max : ℝ}
    (hKm : (1 / 2 : ℝ) ≤ K_max) :
    ∃ K₀_c A_c T₀ : ℝ, 0 < K₀_c ∧ 0 < A_c ∧ 10000 ≤ T₀ ∧
      ∀ {T k M₀ σ : ℝ} {U : Set ℝ},
        T₀ ≤ T → 1 / 2 ≤ k → k ≤ K_max →
        1 ≤ M₀ → 16 ≤ 40 * C_roof * M₀ → 40 * C_roof * M₀ ≤ L_2 T / 4 →
        1 / (2 * Real.log T) ≤ σ → σ ≤ 1 / 2 →
        MeasurableSet U → U ⊆ Set.Icc (T - 1) (2 * T + 1) →
        (∀ u ∈ U, ∀ x : ℝ, 0 < x → x ≤ (2 * T + 3) / σ →
          (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤ (80 * M₀ * (σ / alpha0 T)) * max 1 x) →
        ∫ u in U, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
          K₀_c * Real.exp (A_c * (40 * C_roof * M₀) ^ (2 * k) * (Real.log (40 * C_roof * M₀)) ^ 8) *
            T * σ ^ (-(k ^ 2)) := by
  obtain ⟨C_mv, hCmv, hInt_raw⟩ := sig_harper_cont_integral_bound
  obtain ⟨C_P, hCP, hBFH_raw⟩ := bfh_general_sigma_on_bld
  have hKm0 : 0 < K_max := by linarith
  set S_sq : ℝ := (sqStart (3 * K_max) : ℝ)
  set K₀_c : ℝ := 15 * C_mv * Real.exp (2 * K_max * (S_sq + 80) + 2)
  set A_c : ℝ := 2 * K_max * (110592 * (2 * K_max + 1)) ^ 2 * Real.exp (3 * K_max + 8) +
    2 * K_max * (6 + C_P) + 4388 * K_max ^ 2
  have hK0_pos : 0 < K₀_c := by positivity
  have hAc_pos : 0 < A_c := by positivity
  set N_big : ℕ := Nat.ceil (96 * K_max + 70) + 5
  set D_β : ℝ := max ((110592 * (2 * K_max + 1)) ^ 2 * Real.exp (3 * K_max + 8)) (2 * Real.exp 16)
  have hDβ_pos : 0 < D_β := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set C_L3_15 : ℝ := (41 * (K_max ^ 2 + K_max + 10) * 12 ^ 3) ^ 5
  set C_Elen : ℝ := (384 * (2 * K_max + 1) * 48) ^ 2
  set C_logT_b : ℝ := max (384 : ℝ) (2560 * (20 * (K_max ^ 2 + K_max + 10) * 12 + 3))
  set C_keff : ℝ := 2 * ((24 * K_max) * (Real.log 4 + 4) + 100 * (24 * K_max) ^ 2 * Real.exp (11 * K_max))
  obtain ⟨T₀, hT₀_ge, hT₀⟩ := uniform_growing_harper_log_tower_threshold (T_bfm := 10000) hKm hCP
  have hT₀_10000 : 10000 ≤ T₀ := le_trans (le_max_left 10000 1000) hT₀_ge
  refine ⟨K₀_c, A_c, T₀, hK0_pos, hAc_pos, hT₀_10000,
    fun {T k M₀ σ U} hT hk_lo hk_hi hM₀ hC₁_lo hC₁_hi hσ_lo hσ_half hU_meas hU_sub hcnt => ?_⟩
  set C₁ : ℝ := 40 * C_roof * M₀
  obtain ⟨hL2_big_all, hL3_15, hL3_4, hL2_Nbig, hLT_ratio, hlogT_12⟩ := hT₀ T hT
  have hT10000 : 10000 ≤ T := le_trans hT₀_10000 hT
  have hT1000 : 1000 ≤ T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hLT_le : L_T T ≤ Real.log T := L_T_le_log hTpos
  have hL2_4096 : 4096 ≤ L_2 T := le_trans (le_max_left _ _) hL2_big_all
  have hL2_pos : 0 < L_2 T := by linarith
  have hL2_ge1 : (1 : ℝ) ≤ L_2 T := by linarith
  have hlogT_pos : 0 < Real.log T := by linarith
  have hL3_ge1 : (1 : ℝ) ≤ L_3 T := by
    unfold L_3; rw [Real.le_log_iff_exp_le hL2_pos]; linarith [Real.exp_one_lt_d9]
  have hL3_le_L2 : L_3 T ≤ L_2 T := by
    unfold L_3; linarith [Real.log_le_sub_one_of_pos hL2_pos]
  have hk0 : 0 < k := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  obtain ⟨⟨hlam_ge, hlam1, hC2_ge1, hC2_le_log, hZ_le⟩,
          ⟨hMw1, hMw_le, hSvar0, hSvar_le⟩,
          ⟨hr1, hr2, hε0, hε4, hA1, hβK0, hβK_eps, hβK_r⟩,
          hβK_inv, ⟨hA_step, hElen1, _, _⟩, _⟩ :=
    opt_lam_harper_param_pack hCP hk_lo hk_hi hC₁_lo
  set lam : ℝ := lamOpt C₁
  set C₂ : ℝ := C2Opt C₁
  set C_const : ℝ := 6 * Z_lam lam + C_P
  set M_w : ℝ := 11 + Z_lam lam
  set S_var' : ℝ := 68 + 30 * (10 + 2 * Z_lam lam) ^ 2
  set r : ℝ := 1 + 1 / (4 * C₂)
  set ε : ℝ := 1 / (4 * C₂)
  set A_step : ℝ := 9 * Real.sqrt C₂ * Real.exp (k * C₂ + (3 / 2) * k + 4)
  set β_K : ℝ := (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) ^ 2
  have hlam0 : 0 < lam := lamOpt_pos hC₁0
  have hCconst : 0 ≤ C_const := add_nonneg (mul_nonneg (by norm_num) (Z_lam_nonneg hlam0)) hCP.le
  have hSvar'0 : 0 ≤ S_var' := by dsimp only [S_var']; positivity
  have hSvar'_le_C2 : S_var' ≤ 4388 * C₂ ^ 2 := by
    have h1 : S_var' = 64 + 30 * (10 + 2 * Z_lam lam) ^ 2 + 4 := by dsimp only [S_var']; ring
    have h2 : (1 : ℝ) ≤ C₂ ^ 2 := one_le_pow₀ hC2_ge1
    nlinarith only [h1, hSvar_le, h2]
  have hC2_le_L3 : C₂ ≤ L_3 T := hC2_le_log.trans (Real.log_le_log hC₁0 (by linarith))
  have hMw_L3 : M_w ≤ 12 * L_3 T := hMw_le.trans (by linarith)
  have hr_sub : r - 1 = 1 / (4 * C₂) := by dsimp only [r]; ring
  have hβK1 : β_K ≤ 1 := hβK_eps.trans (by linarith)
  have hβK_half : β_K ≤ 1 / 2 := hβK_eps.trans (by linarith)
  set c_β : ℝ := Real.exp (-(96 * k * C₂ + 64 * C₂ + 16))
  have hc0 : 0 < c_β := Real.exp_pos _
  have hc_small : c_β ≤ Real.exp (-(32 * k * C₂ + 16)) := Real.exp_le_exp.mpr (by nlinarith only [hk0, hC2_ge1])
  have hc1 : c_β ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hk0, hC2_ge1])
  set K : ℕ := genK β_K r c_β T
  set β0 : ℝ := genBeta β_K r K 0
  have hβ0_pos : 0 < β0 := genBeta_pos hβK0 hr1 K 0
  have hβ0_cβ : β0 ≤ c_β / (L_2 T) ^ 2 := genBeta_zero_le hβK0 hr1 hc0 (by linarith)
  have hβ0_invL2 : β0 ≤ 1 / (L_2 T) ^ 2 := hβ0_cβ.trans (div_le_div_of_nonneg_right hc1 (sq_nonneg _))
  have hβ0_ge : min β_K (c_β / (r * (L_2 T) ^ 2)) ≤ β0 := genBeta_zero_ge_min hβK0 hr1 hc0 (by linarith)
  have hlogT_rpow_le : (Real.log T) ^ (1 / 4 : ℝ) ≤ Real.log T := by
    calc (Real.log T) ^ (1 / 4 : ℝ) ≤ (Real.log T) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = Real.log T := Real.rpow_one _
  have hM_max_pos : 0 < max 1 (max D_β (max C_logT_b C_keff)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL2_N_LT : max 1 (max D_β (max C_logT_b C_keff)) * (L_2 T) ^ (N_big + 4) ≤ L_T T := by
    have h1 := hL2_Nbig.trans (mul_le_mul_of_nonneg_left hlogT_rpow_le (by positivity))
    have h2 : (3 * max 1 (max D_β (max C_logT_b C_keff))) * (L_2 T) ^ (N_big + 4) ≤ Real.log T := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * max 1 (max D_β (max C_logT_b C_keff)))
      have hrew : (3 * max 1 (max D_β (max C_logT_b C_keff))) *
          (1 / (3 * max 1 (max D_β (max C_logT_b C_keff))) * Real.log T) = Real.log T := by
        field_simp [hM_max_pos.ne']
      linarith
    linarith
  have hβK_ge_L2sq : (L_2 T) ^ 2 / L_T T ≤ β_K := by
    have hinv_le : β_K⁻¹ ≤ D_β * (L_2 T) ^ N_big := by
      rw [hβK_inv]
      have h1 : (110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8) ≤ D_β :=
        (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)).trans (le_max_left _ _)
      have h2 : Real.exp (2 * k * C₂) ≤ (L_2 T) ^ (Nat.ceil (2 * K_max)) := by
        have ha : Real.exp (2 * k * C₂) ≤ C₁ ^ (2 * k) := by
          rw [Real.rpow_def_of_pos hC₁0, mul_comm (Real.log C₁)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC2_le_log (by positivity))
        have hb : C₁ ^ (2 * k) ≤ (L_2 T) ^ (2 * k) := Real.rpow_le_rpow hC₁0.le (by linarith) (by positivity)
        have hc : (L_2 T) ^ (2 * k) ≤ (L_2 T) ^ ((Nat.ceil (2 * K_max) : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL2_ge1 ((by linarith : 2 * k ≤ 2 * K_max).trans (Nat.le_ceil _))
        rw [Real.rpow_natCast] at hc; exact ha.trans (hb.trans hc)
      have h3 : C₂ ^ 5 * Real.exp (2 * k * C₂) ≤ (L_2 T) ^ N_big := by
        have hC5 : C₂ ^ 5 ≤ (L_2 T) ^ 5 := pow_le_pow_left₀ (by linarith) (hC2_le_L3.trans hL3_le_L2) 5
        have hprod := mul_le_mul hC5 h2 (Real.exp_pos _).le (by positivity)
        rw [← pow_add] at hprod
        have hexp : 5 + Nat.ceil (2 * K_max) ≤ N_big := by
          dsimp only [N_big]; have := Nat.ceil_mono (show 2 * K_max ≤ 96 * K_max + 70 by linarith); omega
        exact hprod.trans (pow_le_pow_right₀ hL2_ge1 hexp)
      rw [show Real.exp (2 * k * C₂ + 3 * k + 8) = Real.exp (2 * k * C₂) * Real.exp (3 * k + 8) by
        rw [← Real.exp_add]; congr 1; ring]
      calc (110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5 * (Real.exp (2 * k * C₂) * Real.exp (3 * k + 8))
          = ((110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8)) * (C₂ ^ 5 * Real.exp (2 * k * C₂)) := by ring
        _ ≤ D_β * (L_2 T) ^ N_big := mul_le_mul h1 h3 (by positivity) hDβ_pos.le
    rw [div_le_iff₀ hLT]
    have hD : D_β ≤ max 1 (max D_β (max C_logT_b C_keff)) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hL2_pow : (L_2 T) ^ 2 * (D_β * (L_2 T) ^ N_big) ≤ L_T T := by
      calc (L_2 T) ^ 2 * (D_β * (L_2 T) ^ N_big) = D_β * (L_2 T) ^ (N_big + 2) := by ring
        _ ≤ max 1 (max D_β (max C_logT_b C_keff)) * (L_2 T) ^ (N_big + 4) :=
            mul_le_mul hD (pow_le_pow_right₀ hL2_ge1 (by omega)) (by positivity) hM_max_pos.le
        _ ≤ L_T T := hL2_N_LT
    have h2 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)).trans hL2_pow) hβK0.le
    rw [mul_assoc, inv_mul_cancel₀ hβK0.ne', mul_one] at h2; linarith only [h2]
  have hcβ_ge_L2sq : (L_2 T) ^ 2 / L_T T ≤ c_β / (r * (L_2 T) ^ 2) := by
    rw [div_le_div_iff₀ hLT (mul_pos (by linarith) (sq_pos_of_pos hL2_pos))]
    have hcinv : c_β⁻¹ ≤ Real.exp 16 * (L_2 T) ^ (Nat.ceil (96 * K_max + 64)) := by
      dsimp only [c_β]; rw [← Real.exp_neg, neg_neg, show 96 * k * C₂ + 64 * C₂ + 16 = 16 + (96 * k + 64) * C₂ by ring, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 16).le
      have ha : Real.exp ((96 * k + 64) * C₂) ≤ C₁ ^ (96 * k + 64) := by
        rw [Real.rpow_def_of_pos hC₁0, mul_comm (Real.log C₁)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC2_le_log (by positivity))
      have hb : C₁ ^ (96 * k + 64) ≤ (L_2 T) ^ (96 * k + 64) := Real.rpow_le_rpow hC₁0.le (by linarith) (by positivity)
      have hc : (L_2 T) ^ (96 * k + 64) ≤ (L_2 T) ^ ((Nat.ceil (96 * K_max + 64) : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL2_ge1 ((by linarith : 96 * k + 64 ≤ 96 * K_max + 64).trans (Nat.le_ceil _))
      rw [Real.rpow_natCast] at hc; exact ha.trans (hb.trans hc)
    have hD : 2 * Real.exp 16 ≤ max 1 (max D_β (max C_logT_b C_keff)) :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hexp : 4 + Nat.ceil (96 * K_max + 64) ≤ N_big + 4 := by
      dsimp only [N_big]; have := Nat.ceil_mono (show 96 * K_max + 64 ≤ 96 * K_max + 70 by linarith); omega
    have h1 : (L_2 T) ^ 2 * (r * (L_2 T) ^ 2) * c_β⁻¹ ≤ L_T T :=
      calc (L_2 T) ^ 2 * (r * (L_2 T) ^ 2) * c_β⁻¹
          ≤ (L_2 T) ^ 2 * (2 * (L_2 T) ^ 2) * (Real.exp 16 * (L_2 T) ^ (Nat.ceil (96 * K_max + 64))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)) (sq_nonneg _))
              hcinv (inv_nonneg.mpr hc0.le) (by positivity)
        _ = (2 * Real.exp 16) * (L_2 T) ^ (4 + Nat.ceil (96 * K_max + 64)) := by ring
        _ ≤ max 1 (max D_β (max C_logT_b C_keff)) * (L_2 T) ^ (N_big + 4) :=
            mul_le_mul hD (pow_le_pow_right₀ hL2_ge1 hexp) (by positivity) hM_max_pos.le
        _ ≤ L_T T := hL2_N_LT
    have h2 := mul_le_mul_of_nonneg_right h1 hc0.le
    rw [mul_assoc, inv_mul_cancel₀ hc0.ne', mul_one] at h2; linarith
  have hβ0_lb_sq : (L_2 T) ^ 2 / L_T T ≤ β0 := (le_min hβK_ge_L2sq hcβ_ge_L2sq).trans hβ0_ge
  have hβmin_le : genBetaMin lam T ≤ β0 :=
    (div_le_div_of_nonneg_right (by nlinarith only [hlam1, hL2_4096] : lam * L_2 T ≤ (L_2 T) ^ 2) hLT.le).trans hβ0_lb_sq
  have hlog_x0_lb : (L_2 T) ^ 2 ≤ Real.log (genCutoff β_K r K T 0) := by
    rw [genCutoff, Real.log_rpow hTpos]
    calc (L_2 T) ^ 2 = ((L_2 T) ^ 2 / L_T T) * L_T T := (div_mul_cancel₀ _ hLT.ne').symm
      _ ≤ β0 * L_T T := mul_le_mul_of_nonneg_right hβ0_lb_sq hLT.le
      _ ≤ β0 * Real.log T := mul_le_mul_of_nonneg_left hLT_le hβ0_pos.le
  have hL2_a : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T := by
    refine max_le (by linarith) ?_
    have h1 : 41 * (k ^ 2 + k + 10) * M_w ^ 3 ≤ 41 * (K_max ^ 2 + K_max + 10) * (12 * L_3 T) ^ 3 :=
      mul_le_mul (by nlinarith only [hk0, hk_hi]) (pow_le_pow_left₀ (by linarith only [hMw1]) hMw_L3 3) (by positivity) (by positivity)
    calc (41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5
        ≤ (41 * (K_max ^ 2 + K_max + 10) * (12 * L_3 T) ^ 3) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
      _ = C_L3_15 * (L_3 T) ^ 15 := by dsimp only [C_L3_15]; ring
      _ ≤ max 1 C_L3_15 * ((1 / max 1 C_L3_15) * L_2 T) := mul_le_mul (le_max_right _ _) hL3_15 (by positivity) (by positivity)
      _ = L_2 T := by field_simp [(lt_of_lt_of_le zero_lt_one (le_max_left 1 C_L3_15)).ne']
  have h4388_le_CE : (4388 : ℝ) ≤ C_Elen := by dsimp only [C_Elen]; nlinarith only [hKm]
  have hSvar'_le_L2 : S_var' ≤ L_2 T := by
    have h1 : S_var' ≤ 4388 * (L_3 T) ^ 4 :=
      hSvar'_le_C2.trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by linarith) hC2_le_L3 2).trans (pow_le_pow_right₀ hL3_ge1 (by norm_num))) (by norm_num))
    have h2 : max 4384 C_Elen * ((1 / max 4384 C_Elen) * L_2 T) = L_2 T := by
      field_simp [(lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4384) (le_max_left 4384 C_Elen)).ne']
    exact h1.trans ((mul_le_mul (h4388_le_CE.trans (le_max_right _ _)) hL3_4 (by positivity) (by positivity)).trans_eq h2)
  have hx_min_e4 : Real.exp 4 ≤ T ^ genBetaMin lam T := by
    rw [Real.rpow_def_of_pos hTpos]; apply Real.exp_le_exp.mpr
    have h4 : 4 ≤ lam * L_2 T := by
      have h1 := mul_le_mul_of_nonneg_right hlam_ge hL2_pos.le
      have h2 : 4 * Real.pi ≤ (Real.pi / C₁) * L_2 T := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hC₁0]; nlinarith only [Real.pi_pos, hC₁_hi]
      linarith [Real.pi_gt_three]
    have h5 : lam * L_2 T ≤ (lam * L_2 T / L_T T) * Real.log T := by
      calc lam * L_2 T = (lam * L_2 T / L_T T) * L_T T := (div_mul_cancel₀ _ hLT.ne').symm
        _ ≤ (lam * L_2 T / L_T T) * Real.log T := mul_le_mul_of_nonneg_left hLT_le (by positivity)
    change 4 ≤ Real.log T * genBetaMin lam T; unfold genBetaMin; linarith
  have hlog_x0_pos : 0 < Real.log (genCutoff β_K r K T 0) := lt_of_lt_of_le (sq_pos_of_pos hL2_pos) hlog_x0_lb
  have hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1 := by
    rw [div_le_iff₀ hlog_x0_pos, hr_sub]
    have h2 := mul_le_mul_of_nonneg_left hlog_x0_lb (by positivity : 0 ≤ 1 / (4 * C₂))
    have h3 : 32 ≤ (1 / (4 * C₂)) * (L_2 T) ^ 2 := by rw [one_div_mul_eq_div, le_div_iff₀ (by linarith only [hC2_ge1])]; nlinarith only [hC2_le_L3, hL3_le_L2, hL2_4096]
    linarith only [h2, h3]
  have hlog_2L2 : Real.log (2 * (L_2 T) ^ 2) ≤ 3 * L_2 T := by
    rw [Real.log_mul two_ne_zero (sq_pos_of_pos hL2_pos).ne', Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos two_pos, Real.log_le_sub_one_of_pos hL2_pos, hL2_ge1]
  have hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0 := by
    have hgc_pos : 0 < genCutoff β_K r K T 0 := Real.rpow_pos_of_pos hTpos _
    rw [← Real.exp_log (by positivity : 0 < 2 * (L_2 T) ^ 2), ← Real.exp_log hgc_pos]
    apply Real.exp_le_exp.mpr; nlinarith only [hlog_2L2, hlog_x0_lb, hL2_4096]
  have h4384_L3 : 4384 * L_3 T ≤ L_2 T := by
    have hL3_1 : L_3 T ≤ (L_3 T) ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ hL3_ge1 (show 1 ≤ 4 by norm_num)
    have h2 := mul_le_mul (le_max_left (4384 : ℝ) C_Elen) (hL3_1.trans hL3_4) (by positivity) (by positivity)
    have h3 : max 4384 C_Elen * ((1 / max 4384 C_Elen) * L_2 T) = L_2 T := by
      field_simp [(lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4384) (le_max_left 4384 C_Elen)).ne']
    exact h2.trans_eq h3
  have hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hlog_x0_pos]
    have h6Z : 6 * (10 + 2 * Z_lam lam) ≤ L_2 T := by linarith only [hZ_le, hC2_le_L3, hL2_4096, h4384_L3]
    have hZnn : 0 ≤ 10 + 2 * Z_lam lam := by linarith only [Z_lam_nonneg hlam0]
    calc 2 * Real.log (2 * (L_2 T) ^ 2) * (10 + 2 * Z_lam lam)
        ≤ 2 * (3 * L_2 T) * (10 + 2 * Z_lam lam) := mul_le_mul_of_nonneg_right (by linarith only [hlog_2L2]) hZnn
      _ = (6 * (10 + 2 * Z_lam lam)) * L_2 T := by ring
      _ ≤ (L_2 T) ^ 2 := by nlinarith only [h6Z, hL2_pos]
      _ ≤ Real.log (genCutoff β_K r K T 0) := hlog_x0_lb
  have hm0_le : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 := by
    have h2 : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ ((2 ^ sqStart (3 * K_max) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (sqStart_mono_bridge (by linarith only [hk_hi]) (by positivity))
    have h3 : ((2 ^ sqStart (3 * K_max) : ℕ) : ℝ) ≤ L_2 T :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL2_big_all)
    nlinarith only [h2, h3, hL2_4096]
  have hV0_ge_4L2sq : 4 * (L_2 T) ^ 2 ≤ genV0 C₂ β_K r K := by
    unfold genV0
    have h1 := div_le_div_of_nonneg_left (by linarith only [hC2_ge1] : 0 ≤ 4 * C₂) hβ0_pos hβ0_invL2
    rw [show 4 * C₂ / (1 / (L_2 T) ^ 2) = 4 * C₂ * (L_2 T) ^ 2 by field_simp [(sq_pos_of_pos hL2_pos).ne']] at h1
    nlinarith only [h1, hC2_ge1, hL2_pos]
  have hCconst_le : 16 * (C_const + 1) ≤ genV0 C₂ β_K r K := by
    have hCP_le : 64 * (C_P + 2) ≤ L_2 T :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL2_big_all))
    have hCc : C_const = 6 * Z_lam lam + C_P := rfl
    nlinarith only [hV0_ge_4L2sq, hCP_le, hCc, hZ_le, hC2_le_L3, hL3_le_L2, hL2_4096]
  have hV0_64 : 64 * C₂ ≤ genV0 C₂ β_K r K := by
    unfold genV0; rw [le_div_iff₀ hβ0_pos]
    have h1 : β0 ≤ 1 / 16 := hβ0_invL2.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [hL2_4096]))
    nlinarith only [h1, hC2_ge1]
  have hVmax_big : 3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂ / genBetaMin lam T := by
    have hCP_le : 64 * (C_P + 2) ≤ L_2 T :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL2_big_all))
    have h1 : (3 * M_w + C_const) * L_2 T ≤ (2 / 3 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) := by
      have hCc : C_const = 6 * Z_lam lam + C_P := rfl
      have h3M : 3 * M_w + C_const ≤ 43 * L_2 T := by linarith only [hMw_L3, hZ_le, hC2_le_L3, hL3_le_L2, hCP_le, hCc, hL2_4096]
      have hdiv : 1 / (3 * max 1 (max D_β (max C_logT_b C_keff))) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [le_max_left (1 : ℝ) (max D_β (max C_logT_b C_keff))]
      have hstep := (pow_le_pow_right₀ hL2_ge1 (show 3 ≤ N_big + 4 by omega)).trans
        (hL2_Nbig.trans (mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hlogT_pos.le _)))
      have h43 : 43 * (L_2 T) ^ 2 ≤ (L_2 T) ^ 3 := by rw [pow_succ']; nlinarith only [hL2_4096, sq_nonneg (L_2 T)]
      nlinarith only [h3M, h43, hstep, hL2_pos]
    have hlog34_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hlogT_12]) (by norm_num)
    have hprod : (Real.log T) ^ (3 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) = Real.log T := by
      rw [← Real.rpow_add hlogT_pos]; norm_num
    unfold genBetaMin; rw [div_div_eq_mul_div, le_div_iff₀ (mul_pos hlam0 hL2_pos)]
    calc (3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const) * (lam * L_2 T)
        ≤ ((3 * M_w + C_const) * (Real.log T) ^ (3 / 4 : ℝ)) * L_2 T :=
          mul_le_mul (by nlinarith only [hCconst, hlog34_ge1]) (by nlinarith only [hlam1, hL2_pos]) (by positivity) (by positivity)
      _ = (Real.log T) ^ (3 / 4 : ℝ) * ((3 * M_w + C_const) * L_2 T) := by ring
      _ ≤ (Real.log T) ^ (3 / 4 : ℝ) * ((2 / 3 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hlogT_pos.le _)
      _ = (2 / 3 : ℝ) * ((Real.log T) ^ (3 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ)) := by ring
      _ = (2 / 3 : ℝ) * Real.log T := by rw [hprod]
      _ ≤ C₂ * L_T T := by nlinarith only [hLT_ratio, hC2_ge1, hLT]
  have hElen0 : 48 * (2 * k + 1) * M_w * β0 ^ (1 / 4 : ℝ) ≤ ε / 8 := by
    have hβ0_4 : β0 ^ (1 / 4 : ℝ) ≤ (Real.sqrt (L_2 T))⁻¹ := by
      have h1 : β0 ^ (1 / 4 : ℝ) ≤ ((L_2 T) ^ 2)⁻¹ ^ (1 / 4 : ℝ) := by
        rw [← one_div]; exact Real.rpow_le_rpow hβ0_pos.le hβ0_invL2 (by norm_num)
      have h2 : ((L_2 T) ^ 2)⁻¹ ^ (1 / 4 : ℝ) = (Real.sqrt (L_2 T))⁻¹ := by
        rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (L_2 T) 2, ← Real.rpow_mul hL2_pos.le, Real.sqrt_eq_rpow]
        norm_num
      exact h1.trans_eq h2
    have hL2_E : (384 * (2 * k + 1) * M_w / ε) ^ 2 ≤ L_2 T := by
      have h1 : 384 * (2 * k + 1) * M_w / ε ≤ 384 * (2 * K_max + 1) * 48 * (L_3 T) ^ 2 := by
        dsimp only [ε]; rw [one_div, div_inv_eq_mul]
        have h1a : 2 * k + 1 ≤ 2 * K_max + 1 := by linarith only [hk_hi]
        have h1b : M_w * (4 * C₂) ≤ 48 * (L_3 T) ^ 2 := by nlinarith only [hMw_L3, hC2_le_L3, hMw1, hC2_ge1, hL3_ge1]
        have h1c : (2 * k + 1) * (M_w * (4 * C₂)) ≤ (2 * K_max + 1) * (48 * (L_3 T) ^ 2) :=
          mul_le_mul h1a h1b (by positivity) (by linarith only [hKm0])
        linarith only [h1c]
      calc (384 * (2 * k + 1) * M_w / ε) ^ 2
          ≤ (384 * (2 * K_max + 1) * 48 * (L_3 T) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = C_Elen * (L_3 T) ^ 4 := by dsimp only [C_Elen]; ring
        _ ≤ max 4384 C_Elen * ((1 / max 4384 C_Elen) * L_2 T) := mul_le_mul (le_max_right _ _) hL3_4 (by positivity) (by positivity)
        _ = L_2 T := by field_simp [(lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4384) (le_max_left 4384 C_Elen)).ne']
    have hsq := (Real.le_sqrt (by positivity) hL2_pos.le).mpr hL2_E
    have hinv : (Real.sqrt (L_2 T))⁻¹ ≤ ε / (384 * (2 * k + 1) * M_w) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hL2_pos) (by positivity)]
      linarith [(div_le_iff₀ hε0).mp hsq]
    have hmul := mul_le_mul_of_nonneg_left (hβ0_4.trans hinv) (by positivity : 0 ≤ 48 * (2 * k + 1) * M_w)
    have hrew : 48 * (2 * k + 1) * M_w * (ε / (384 * (2 * k + 1) * M_w)) = ε / 8 := by
      field_simp [(by linarith : 2 * k + 1 ≠ 0), (by linarith : M_w ≠ 0)]; ring
    linarith
  have hSmallLen : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T := by
    have h384 : (384 : ℝ) ≤ max 1 (max D_β (max C_logT_b C_keff)) :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h1 : 384 * (L_2 T) ^ 5 ≤ Real.log T :=
      ((mul_le_mul h384 (pow_le_pow_right₀ hL2_ge1 (by omega)) (by positivity) hM_max_pos.le).trans hL2_N_LT).trans hLT_le
    have h2 : (16 * C₂) * (8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2)) ≤ 384 * (L_2 T) ^ 5 := by
      have hC2_L2 : C₂ ≤ L_2 T := hC2_le_L3.trans hL3_le_L2
      have hprod1 : (16 * C₂) * (8 * (L_2 T) ^ 2) ≤ 128 * (L_2 T) ^ 3 := by nlinarith only [hC2_L2, hL2_pos]
      have hprod2 : ((16 * C₂) * (8 * (L_2 T) ^ 2)) * Real.log (2 * (L_2 T) ^ 2) ≤ (128 * (L_2 T) ^ 3) * (3 * L_2 T) :=
        mul_le_mul hprod1 hlog_2L2 (Real.log_nonneg (by nlinarith only [hL2_ge1])) (by positivity)
      have h4le5 : (L_2 T) ^ 4 ≤ (L_2 T) ^ 5 := pow_le_pow_right₀ hL2_ge1 (by norm_num)
      linarith only [hprod2, h4le5, show (128 * (L_2 T) ^ 3) * (3 * L_2 T) = 384 * (L_2 T) ^ 4 by ring,
        show (16 * C₂) * (8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2)) =
          ((16 * C₂) * (8 * (L_2 T) ^ 2)) * Real.log (2 * (L_2 T) ^ 2) by ring]
    rw [show (ε / 4) * Real.log T = (1 / (16 * C₂)) * Real.log T by dsimp only [ε]; ring,
        one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T := by
    have h2560 : 2560 * (20 * (K_max ^ 2 + K_max + 10) * 12 + 3) ≤ max 1 (max D_β (max C_logT_b C_keff)) :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h1 : 2560 * (20 * (K_max ^ 2 + K_max + 10) * 12 + 3) * (L_2 T) ^ 3 ≤ Real.log T :=
      ((mul_le_mul h2560 (pow_le_pow_right₀ hL2_ge1 (by omega)) (by positivity) hM_max_pos.le).trans hL2_N_LT).trans hLT_le
    have hbr : 20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2 ≤
        (20 * (K_max ^ 2 + K_max + 10) * 12 + 3) * (L_2 T) ^ 2 := by
      have hprod : 20 * (k ^ 2 + k + 10) * M_w * L_2 T ≤ 20 * (K_max ^ 2 + K_max + 10) * 12 * (L_2 T) ^ 2 := by
        calc 20 * (k ^ 2 + k + 10) * M_w * L_2 T
            ≤ 20 * (K_max ^ 2 + K_max + 10) * (12 * L_2 T) * L_2 T :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith only [hk0, hk_hi]) (hMw_L3.trans (by linarith only [hL3_le_L2])) (by positivity) (by positivity)) hL2_pos.le
          _ = _ := by ring
      nlinarith only [hprod, hL2_4096]
    have h2 : (4 * C₂) * (640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2)) ≤
        2560 * (20 * (K_max ^ 2 + K_max + 10) * 12 + 3) * (L_2 T) ^ 3 :=
      (mul_le_mul (show 4 * C₂ ≤ 4 * L_2 T by linarith only [hC2_le_L3, hL3_le_L2])
        (mul_le_mul_of_nonneg_left hbr (by norm_num)) (by positivity) (by positivity)).trans_eq (by ring)
    dsimp only [ε]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hK_exp : ((K + 1 : ℕ) : ℝ) ≤ Real.exp (4 / β0) := by
    have hlogr_ge : 1 / (8 * C₂) ≤ Real.log r := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < r))
      rw [Real.log_inv] at h1
      have h2 : 1 - r⁻¹ = (r - 1) / r := by field_simp [(by linarith : r ≠ 0)]
      have h3 : (r - 1) / 2 ≤ (r - 1) / r := div_le_div_of_nonneg_left (by linarith) (by linarith) hr2
      rw [hr_sub] at h2 h3; linarith [show 1 / (4 * C₂) / 2 = 1 / (8 * C₂) by ring]
    have hlogr_pos : 0 < Real.log r := lt_of_lt_of_le (by positivity) hlogr_ge
    have hL2_r : 1 / Real.log r + 2 ≤ L_2 T := by
      have h1 : 1 / Real.log r ≤ 8 * C₂ := by
        rw [div_le_iff₀ hlogr_pos]
        have := mul_le_mul_of_nonneg_right hlogr_ge (by linarith : 0 ≤ 8 * C₂)
        rw [one_div_mul_cancel (by linarith : 8 * C₂ ≠ 0)] at this; linarith
      linarith [hC2_le_L3, hL2_4096, h4384_L3]
    have hK_le := genK_le_max_bound hβK0 hβK1 hr1 hc0 (hc1.trans (by nlinarith only [hL2_4096])) (by linarith only [hT1000])
    set X : ℝ := (L_2 T) ^ 2 / c_β
    have hX_ge_L2 : L_2 T ≤ X := by dsimp only [X]; rw [le_div_iff₀ hc0]; nlinarith only [hc1, hL2_4096]
    have hX_pos : 0 < X := lt_of_lt_of_le hL2_pos hX_ge_L2
    have h4β0 : 4 * X ≤ 4 / β0 := by
      dsimp only [X]
      have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hβ0_pos hβ0_cβ
      rwa [show 4 / (c_β / (L_2 T) ^ 2) = 4 * ((L_2 T) ^ 2 / c_β) by field_simp [hc0.ne', (sq_pos_of_pos hL2_pos).ne']] at h1
    have h1 : ((K + 1 : ℕ) : ℝ) ≤ X / Real.log r + 2 := by
      push_cast; linarith only [hK_le, div_le_div_of_nonneg_right (show Real.log X ≤ X by linarith only [Real.log_le_sub_one_of_pos hX_pos]) hlogr_pos.le]
    have h2 : X / Real.log r + 2 ≤ 4 * X ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (show 1 / Real.log r ≤ X by linarith only [hL2_r, hX_ge_L2]) hX_pos.le
      rw [mul_one_div, ← sq] at hmul; nlinarith only [hmul, hX_ge_L2, hL2_4096]
    have h3 : 4 * X ^ 2 ≤ Real.exp (4 * X) := by
      have hsq := pow_le_pow_left₀ (by linarith) (show 2 * X ≤ Real.exp (2 * X) by linarith [Real.add_one_le_exp (2 * X)]) 2
      rw [← Real.exp_nat_mul] at hsq
      rwa [show (2 * X) ^ 2 = 4 * X ^ 2 by ring, show ((2 : ℕ) : ℝ) * (2 * X) = 4 * X by push_cast; ring] at hsq
    exact h1.trans (h2.trans (h3.trans (Real.exp_le_exp.mpr h4β0)))
  have hreg4_small : 8 * M_w ^ 2 * L_2 T / (C₂ * genV0 C₂ β_K r K) ≤ Real.exp (-(96 * k * C₂ + 64 * C₂)) := by
    have hV0_cβ : 4 * C₂ * (L_2 T) ^ 2 / c_β ≤ genV0 C₂ β_K r K := by
      unfold genV0
      have h1 := div_le_div_of_nonneg_left (by linarith : 0 ≤ 4 * C₂) hβ0_pos hβ0_cβ
      rwa [show 4 * C₂ / (c_β / (L_2 T) ^ 2) = 4 * C₂ * (L_2 T) ^ 2 / c_β by field_simp [hc0.ne', (sq_pos_of_pos hL2_pos).ne']] at h1
    have hden : 4 * C₂ ^ 2 * (L_2 T) ^ 2 / c_β ≤ C₂ * genV0 C₂ β_K r K := by
      have h1 := mul_le_mul_of_nonneg_left hV0_cβ (by linarith : 0 ≤ C₂)
      rwa [show C₂ * (4 * C₂ * (L_2 T) ^ 2 / c_β) = 4 * C₂ ^ 2 * (L_2 T) ^ 2 / c_β by ring] at h1
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * M_w ^ 2 * L_2 T) (by positivity) hden
    have hrew : 8 * M_w ^ 2 * L_2 T / (4 * C₂ ^ 2 * (L_2 T) ^ 2 / c_β) =
        (2 * M_w ^ 2 / (C₂ ^ 2 * L_2 T)) * c_β := by
      field_simp [(by linarith : C₂ ≠ 0), hL2_pos.ne', hc0.ne']; ring
    have hfac : 2 * M_w ^ 2 / (C₂ ^ 2 * L_2 T) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hM2 : M_w ^ 2 ≤ 144 * C₂ ^ 2 := by nlinarith only [hMw_le, hMw1, hC2_ge1]
      nlinarith only [hM2, hL2_4096, sq_nonneg C₂]
    have hce : c_β ≤ Real.exp (-(96 * k * C₂ + 64 * C₂)) := Real.exp_le_exp.mpr (by linarith)
    calc 8 * M_w ^ 2 * L_2 T / (C₂ * genV0 C₂ β_K r K)
        ≤ (2 * M_w ^ 2 / (C₂ ^ 2 * L_2 T)) * c_β := by rwa [hrew] at hdiv
      _ ≤ 1 * c_β := mul_le_mul_of_nonneg_right hfac hc0.le
      _ ≤ Real.exp (-(96 * k * C₂ + 64 * C₂)) := by linarith only [hce]
  have hMw_fn : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w :=
    fun _ _ hle hu0 hu1 => abs_w_lambda_le_uniform hlam0 hle hu0 hu1
  have hSvar_all : ∀ i ≤ K, ∑ p ∈ primeSet (genCutoff β_K r K T i),
      ‖c_prime (genCutoff β_K r K T i) (sigmaShiftDelta T lam σ (genBeta β_K r K i)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (1 / σ) + S_var' := fun i _ => by
    have hβi_pos : 0 < genBeta β_K r K i := genBeta_pos hβK0 hr1 K i
    have hxi2 : 2 ≤ genCutoff β_K r K T i := by
      have h1 : 2 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      exact h1.trans (hx_min_e4.trans (Real.rpow_le_rpow_of_exponent_le hT1
        (hβmin_le.trans (genBeta_mono hβK0 hr1 K (Nat.zero_le i)))))
    exact prime_sum_c_prime_sigma_sq_le hT1000 hlam0 hσ_pos hσ_half hβi_pos hxi2
  have hBFH_U : ∀ u ∈ U, ∀ β : ℝ, genBetaMin lam T ≤ β → β ≤ β_K →
      W_delta σ u ≤
        (P_x (T ^ β) (sigmaShiftDelta T lam σ β) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) +
         Q_sq_x (T ^ β) (sigmaShiftDelta T lam σ β) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)).re +
          C₂ / β + C_const := fun u hu β hβ_lo hβ_hi => by
    have hu_Icc := Set.mem_Icc.mp (hU_sub hu)
    have hβ_pos : 0 < β := lt_of_lt_of_le (genBetaMin_pos hlam0 hT1000) hβ_lo
    have hx2 : 2 ≤ T ^ β :=
      (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans
        (hx_min_e4.trans (Real.rpow_le_rpow_of_exponent_le hT1 hβ_lo))
    have hδ1 : lam / (β * Real.log T) ≤ 1 := by
      have h1 : lam / (genBetaMin lam T * Real.log T) ≤ 1 := by
        unfold genBetaMin
        have hrew : lam / (lam * L_2 T / L_T T * Real.log T) = L_T T / (L_2 T * Real.log T) := by
          field_simp [hlam0.ne', hL2_pos.ne', hLT.ne', hlogT_pos.ne']
        rw [hrew, div_le_one (mul_pos hL2_pos hlogT_pos)]
        nlinarith only [hLT_le, hL2_ge1, hlogT_pos]
      exact (div_le_div_of_nonneg_left hlam0.le (mul_pos (genBetaMin_pos hlam0 hT1000) hlogT_pos)
        (mul_le_mul_of_nonneg_right hβ_lo hlogT_pos.le)).trans h1
    have hbfh := hBFH_raw hRH hT10000 hM₀ hσ_lo hσ_half hu_Icc.1 hu_Icc.2 (hcnt u hu)
      hlam0 hβ_pos (hβ_hi.trans hβK_half) hx2 hδ1
    exact hbfh
  have hInt := hInt_raw hRH hU_meas hU_sub hk0 (by linarith only [hC2_ge1]) le_rfl hC2_ge1 hCconst
    hβK0 hβK1 hr1 hr2 hA1 hMw1 hlam0 hlam1 hσ_lo hσ_half hε0 hε4 hSvar'0 hβK_eps hβK_r hA_step
    hc0 hc_small hT1000 hL2_a hSvar'_le_L2 hLT_ratio hβ0_cβ hβmin_le hx_min_e4 hlog_x0 hx0_sp
    hsmall_sp hm0_le hCconst_le hV0_64 hVmax_big hElen0 hElen1 hSmallLen hlogT_big hK_exp
    hreg4_small hMw_fn hSvar_all hBFH_U
  -- Compress constant & exponent
  have hCk_le : 15 * C_mv * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) ≤ K₀_c := by
    dsimp only [K₀_c, S_sq]
    have hsq_le : (sqStart (3 * k) : ℝ) ≤ (sqStart (3 * K_max) : ℝ) := by
      exact_mod_cast sqStart_mono_bridge (by linarith only [hk_hi]) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hk0, hk_hi, hsq_le])) (by positivity)
  have hexp_Ac : Real.exp (2 * k * (C₂ / β_K + C_const) + k ^ 2 * S_var') ≤
      Real.exp (A_c * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) := by
    have hlogC1_ge1 : (1 : ℝ) ≤ Real.log C₁ := le_trans hC2_ge1 hC2_le_log
    have hlogC1_nn : 0 ≤ Real.log C₁ := by linarith only [hlogC1_ge1]
    have hC1_2k_ge1 : (1 : ℝ) ≤ C₁ ^ (2 * k) := Real.one_le_rpow (by linarith only [hC₁_lo]) (by linarith only [hk0])
    have hexp_2kC2 : Real.exp (2 * k * C₂) ≤ C₁ ^ (2 * k) := by
      rw [Real.rpow_def_of_pos hC₁0, mul_comm (Real.log C₁)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC2_le_log (by linarith only [hk0]))
    have hC2_6 : C₂ ^ 6 ≤ (Real.log C₁) ^ 8 :=
      (pow_le_pow_left₀ (by linarith only [hC2_ge1]) hC2_le_log 6).trans (pow_le_pow_right₀ hlogC1_ge1 (by norm_num))
    have hC2_2 : C₂ ^ 2 ≤ (Real.log C₁) ^ 8 :=
      (pow_le_pow_left₀ (by linarith only [hC2_ge1]) hC2_le_log 2).trans (pow_le_pow_right₀ hlogC1_ge1 (by norm_num))
    apply Real.exp_le_exp.mpr
    have h1 : 2 * k * (C₂ / β_K) ≤ 2 * K_max * (110592 * (2 * K_max + 1)) ^ 2 * Real.exp (3 * K_max + 8) *
        C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by
      rw [div_eq_mul_inv, hβK_inv,
        show Real.exp (2 * k * C₂ + 3 * k + 8) = Real.exp (2 * k * C₂) * Real.exp (3 * k + 8) by
          rw [← Real.exp_add]; congr 1; ring]
      have ha : 2 * k * (110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8) ≤
          2 * K_max * (110592 * (2 * K_max + 1)) ^ 2 * Real.exp (3 * K_max + 8) :=
        mul_le_mul (mul_le_mul (by linarith only [hk_hi]) (pow_le_pow_left₀ (by positivity) (by linarith only [hk_hi]) 2)
          (by positivity) (by positivity)) (Real.exp_le_exp.mpr (by linarith only [hk_hi])) (Real.exp_pos _).le (by positivity)
      have hb : Real.exp (2 * k * C₂) * C₂ ^ 6 ≤ C₁ ^ (2 * k) * (Real.log C₁) ^ 8 :=
        mul_le_mul hexp_2kC2 hC2_6 (pow_nonneg (by linarith only [hC2_ge1]) 6) (by positivity)
      calc 2 * k * (C₂ * ((110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5 * (Real.exp (2 * k * C₂) * Real.exp (3 * k + 8))))
          = (2 * k * (110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8)) * (Real.exp (2 * k * C₂) * C₂ ^ 6) := by ring
        _ ≤ (2 * K_max * (110592 * (2 * K_max + 1)) ^ 2 * Real.exp (3 * K_max + 8)) *
              (C₁ ^ (2 * k) * (Real.log C₁) ^ 8) := mul_le_mul ha hb (by positivity) (by positivity)
        _ = _ := by ring
    have h2 : 2 * k * C_const ≤ 2 * K_max * (6 + C_P) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by
      have hCc : C_const ≤ (6 + C_P) * C₂ := by dsimp only [C_const]; nlinarith only [hZ_le, hC2_ge1, hCP]
      have hC2_8 : C₂ ≤ (Real.log C₁) ^ 8 := hC2_le_log.trans (by simpa using pow_le_pow_right₀ hlogC1_ge1 (show 1 ≤ 8 by norm_num))
      have hprod : 2 * k * C_const ≤ 2 * K_max * (6 + C_P) * (Real.log C₁) ^ 8 := by
        calc 2 * k * C_const ≤ 2 * K_max * ((6 + C_P) * C₂) :=
              mul_le_mul (by linarith only [hk_hi]) hCc hCconst (by positivity)
          _ ≤ 2 * K_max * ((6 + C_P) * (Real.log C₁) ^ 8) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC2_8 (by positivity)) (by positivity)
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_right hC1_2k_ge1 (show 0 ≤ 2 * K_max * (6 + C_P) * (Real.log C₁) ^ 8 by positivity)
      linarith only [hprod, this, show C₁ ^ (2 * k) * (2 * K_max * (6 + C_P) * (Real.log C₁) ^ 8) =
        2 * K_max * (6 + C_P) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 by ring]
    have h3 : k ^ 2 * S_var' ≤ 4388 * K_max ^ 2 * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by
      have hprod : k ^ 2 * S_var' ≤ 4388 * K_max ^ 2 * (Real.log C₁) ^ 8 := by
        calc k ^ 2 * S_var' ≤ K_max ^ 2 * (4388 * C₂ ^ 2) :=
              mul_le_mul (pow_le_pow_left₀ hk0.le hk_hi 2) hSvar'_le_C2 hSvar'0 (by positivity)
          _ ≤ K_max ^ 2 * (4388 * (Real.log C₁) ^ 8) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC2_2 (by norm_num)) (sq_nonneg _)
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_right hC1_2k_ge1 (show 0 ≤ 4388 * K_max ^ 2 * (Real.log C₁) ^ 8 by positivity)
      linarith only [hprod, this, show C₁ ^ (2 * k) * (4388 * K_max ^ 2 * (Real.log C₁) ^ 8) =
        4388 * K_max ^ 2 * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 by ring]
    dsimp only [A_c]; linarith only [h1, h2, h3]
  have hprod_le : (15 * C_mv * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2)) *
        Real.exp (2 * k * (C₂ / β_K + C_const) + k ^ 2 * S_var') ≤
      K₀_c * Real.exp (A_c * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) :=
    mul_le_mul hCk_le hexp_Ac (Real.exp_pos _).le hK0_pos.le
  calc ∫ u in U, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k))
      ≤ (15 * C_mv * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
          Real.exp (2 * k * (C₂ / β_K + C_const) + k ^ 2 * S_var')) * T * σ ^ (-(k ^ 2)) := hInt
    _ ≤ (K₀_c * Real.exp (A_c * C₁ ^ (2 * k) * (Real.log C₁) ^ 8)) * T * σ ^ (-(k ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_le hTpos.le) (Real.rpow_nonneg hσ_pos.le _)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: under `RiemannHypothesis`, `uniform_growing_cont_moment_bound` gives positive constants at `K_max = 3/2`. -/
example (hRH : RiemannHypothesis) : ∃ K₀ A T₀ : ℝ, 0 < K₀ ∧ 0 < A ∧ 10000 ≤ T₀ := by
  obtain ⟨K₀, A, T₀, hK, hA, hT, _⟩ := uniform_growing_cont_moment_bound hRH (K_max := 3 / 2) (by norm_num)
  exact ⟨K₀, A, T₀, hK, hA, hT⟩

end BallotBessel.TopSliver
