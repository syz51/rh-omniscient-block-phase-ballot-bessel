/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperEval
import HardGapBarrier1.HadamardBFH.T2A_GoldenCompact

/-!
# Paper B2-5 Wave 2A — Uniform `B_Whit` / `B_L` Harper Discharge Wrapper (`GenHarperDischarge`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) reusable asymptotic
discharge wrapper for `GenHarperEval.{gen_harper_M_hor_subset_bound, gen_harper_J_neg_subset_bound}`:
1. Golden-ratio weight & variance helpers (`lamUnit_eq_lambda_unit`, `lamUnit_le_one`,
   `abs_w_lambda_le_one_of_ge_lamUnit`, `prime_sum_c_prime_sq_le_of_M_w_one`,
   `prime_sum_c_prime_sq_le_of_uniform`).
2. `gen_harper_discharge_uniform_B_Whit`: discharges ALL `T`-dependent and `K`-dependent
   hypotheses of `gen_harper_M_hor_subset_bound` and `gen_harper_J_neg_subset_bound` on
   `B_Whit T C₀ C₁ B_star` **uniformly over all** `β_K ∈ [(L_2 T)² / L_T T, β_hi]` and
   `B_star ≥ 1` with `B_star ≤ lam / (2π β_K)` from a single `B_star`-independent threshold `T₀`.

Feeds `OptLambdaHarperBulk`, `WhitneyJumpHarper`, Wave 3 (`B25Main`), and Paper B2-2 Unified
(`standalone-formalization`) directly.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptHarper
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC
  (c_prime P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg W_delta b_delta_prime_mul_rpow)

namespace MultiscaleBulk.OptLambda

noncomputable section

/-! ## 1. Golden-Ratio `lamUnit` Identification, Weight Bound & Prime-Sum Variance -/

/-- Exact equality `B25MultiscaleBulk.lamUnit = HardGapBarrier1.lambda_unit = 2 log φ`. -/
lemma lamUnit_eq_lambda_unit : lamUnit = lambda_unit := by
  unfold lamUnit lambda_unit MultiscaleBulk.BulkCore.goldenRatio Real.goldenRatio
  rfl

/-- Elementary bound `lamUnit = 2 log φ ≤ 1` (since `φ² = (3 + √5)/2 < 2.65 < e`). -/
lemma lamUnit_le_one : lamUnit ≤ 1 := by
  rw [lamUnit_eq_lambda_unit]; unfold lambda_unit
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsq : Real.goldenRatio ^ 2 < Real.exp 1 := by
    have h5 : Real.sqrt 5 < 2.3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hφ2 : Real.goldenRatio ^ 2 = (3 + Real.sqrt 5) / 2 := by
      rw [Real.goldenRatio_sq]; unfold Real.goldenRatio; ring
    have he := Real.exp_one_gt_d9
    linarith only [h5, hφ2, he]
  have hlog := Real.log_le_log (pow_pos hφ_pos 2) hsq.le
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  exact hlog

/-- For `lam_eff ≥ lamUnit = 2 log φ` and `u ∈ (0, 1]`, `|w_lambda lam_eff u| ≤ 1`. -/
lemma abs_w_lambda_le_one_of_ge_lamUnit {lam_eff u : ℝ} (hle : lamUnit ≤ lam_eff)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |w_lambda lam_eff u| ≤ 1 := by
  have hle' : lambda_unit ≤ lam_eff := by rwa [← lamUnit_eq_lambda_unit]
  have hnn := w_lambda_nonneg (lt_of_lt_of_le lamUnit_pos hle) hu0 hu1
  have hhi := w_lambda_le_one_of_ge_lambda_unit hle' hu0 hu1
  rw [abs_le]; exact ⟨by linarith only [hnn], hhi⟩

/-- Prime-sum variance bound with `S_var = 64` whenever `|w_lambda lam_eff u| ≤ 1` for `lam_eff ≥ lam`. -/
lemma prime_sum_c_prime_sq_le_of_M_w_one {T lam β : ℝ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hβ : 0 < β) (hx2 : 2 ≤ T ^ β)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ 1) :
    ∑ p ∈ primeSet (T ^ β), ‖c_prime (T ^ β) (shiftDelta T lam β) p‖ ^ 2 / (p : ℝ) ≤
      Real.log (Real.log (T ^ β)) + 64 := by
  have hterm : ∀ p ∈ primeSet (T ^ β),
      ‖c_prime (T ^ β) (shiftDelta T lam β) p‖ ^ 2 / (p : ℝ) ≤ (1 : ℝ) / (p : ℝ) := fun p hp => by
    have hpr := primeSet_prime _ p hp
    have hpx : (p : ℝ) ≤ T ^ β :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊T ^ β⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith only [hx2]))
    have hc := norm_c_prime_le hT hlam hβ hx2 hpr hpx hMw
    have hsq : ‖c_prime (T ^ β) (shiftDelta T lam β) p‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hc 2; simpa using this
    exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)
  have hmert := sum_inv_prime_le hx2
  change ∑ p ∈ primeSet (T ^ β), (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (T ^ β)) + 64 at hmert
  exact (Finset.sum_le_sum hterm).trans hmert

/-- General-`lam > 0` prime-sum variance bound with `S_var = 64 + 30 * (10 + 2 * Z_lam lam) ^ 2`. -/
lemma prime_sum_c_prime_sq_le_of_uniform {T lam β : ℝ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) :
    ∑ p ∈ primeSet (T ^ β), ‖c_prime (T ^ β) (shiftDelta T lam β) p‖ ^ 2 / (p : ℝ) ≤
      Real.log (Real.log (T ^ β)) + (64 + 30 * (10 + 2 * Z_lam lam) ^ 2) := by
  have heq : ∑ p ∈ primeSet (T ^ β), ‖c_prime (T ^ β) (shiftDelta T lam β) p‖ ^ 2 / (p : ℝ) =
      ∑ p ∈ primeSet (T ^ β),
        (w_lambda (shiftDelta T lam β * Real.log (T ^ β))
          (Real.log (p : ℝ) / Real.log (T ^ β))) ^ 2 / (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := primeSet_prime _ p hp
    have hpx : (p : ℝ) ≤ T ^ β :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊T ^ β⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith only [hx2]))
    unfold c_prime
    rw [b_delta_prime_mul_rpow hpr hpx, Complex.norm_real, Real.norm_eq_abs, abs_neg, sq_abs]
  rw [heq]
  have h := prime_sum_w_lambda_sq_le_uniform hlam (lam_le_shiftDelta_mul_log hT hlam hβ) hx2
  linarith only [h]

/-! ## 2. Uniform `B_Whit` / `B_L` Discharge Wrapper -/

/-- Helper: `log (2 * L²) ≤ 3 * L` for all `L ≥ 1`. -/
private lemma log_two_mul_sq_le {L : ℝ} (hL : 1 ≤ L) :
    Real.log (2 * L ^ 2) ≤ 3 * L := by
  have hLpos : 0 < L := by linarith only [hL]
  rw [Real.log_mul (by norm_num) (pow_pos hLpos 2).ne', Real.log_pow]
  push_cast
  have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  linarith only [h1, h2, hL]

/-- **Master Uniform `B_Whit` / `B_L` Discharge Theorem (`gen_harper_discharge_uniform_B_Whit`):**
Discharges EVERY `T`-dependent and `K`-dependent hypothesis of `gen_harper_M_hor_subset_bound`
and `gen_harper_J_neg_subset_bound` on `B_Whit T C₀ C₁ B_star` with a threshold `T₀` strictly
independent of `B_star` and `β_K ∈ [(L_2 T)² / L_T T, β_hi]`. -/
theorem gen_harper_discharge_uniform_B_Whit :
    ∃ C_bfm C_P T_bfm : ℝ, 0 < C_bfm ∧ 0 < C_P ∧ 1000 ≤ T_bfm ∧
      ∀ {k C₀ C₁ C₂_grid r A_step M_w lam ε S_var β_hi : ℝ},
        RiemannHypothesis →
        0 < k → 1 ≤ C₀ → 0 ≤ C₁ →
        C2OptLam C₁ lam ≤ C₂_grid → 1 ≤ C₂_grid →
        0 < β_hi → β_hi ≤ 1 → 1 < r → r ≤ 2 → 1 ≤ A_step → 1 ≤ M_w →
        0 < lam → lam ≤ 1 → 0 < ε → ε ≤ 1 / 4 → 0 ≤ S_var →
        β_hi ≤ ε / 16 → β_hi ≤ (r - 1) ^ 2 / 4 →
        2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-2 * (k * C₂_grid * r + 2) / (1 - 2 * ε)) →
        96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_hi ≤ ε / 8 →
        4 * k * M_w * β_hi ≤ 1 →
        (∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) →
        (∀ {T β : ℝ}, 1000 ≤ T → 0 < β → 2 ≤ T ^ β →
          ∑ p ∈ primeSet (T ^ β), ‖c_prime (T ^ β) (shiftDelta T lam β) p‖ ^ 2 / (p : ℝ) ≤
            Real.log (Real.log (T ^ β)) + S_var) →
        ∃ T₀ : ℝ, T_bfm ≤ T₀ ∧
          ∀ T : ℝ, T₀ ≤ T → ∀ B_star β_K : ℝ,
            1 ≤ B_star → (L_2 T) ^ 2 / L_T T ≤ β_K → β_K ≤ β_hi →
            B_star ≤ lam / (2 * Real.pi * β_K) →
            M_hor_subset k T (alpha0 T) (B_Whit T C₀ C₁ B_star) ≤
              15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
                Real.exp (2 * k * (C2OptLam C₁ lam / β_K + (6 * Z_lam lam + C_P)) + k ^ 2 * S_var) *
                (2 * β_K) ^ (k ^ 2) * T * (L_T T) ^ (1 + k ^ 2) ∧
            J_neg_subset k T (B_Whit T C₀ C₁ B_star) ≤
              (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
                (15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
                  Real.exp (2 * k * (C2OptLam C₁ lam / β_K + (6 * Z_lam lam + C_P)) + k ^ 2 * S_var) *
                  (2 * β_K) ^ (k ^ 2)) * T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨C_bfm1, T_bfm1, hCbfm1, hTbfm1, hM_raw⟩ := gen_harper_M_hor_subset_bound
  obtain ⟨C_bfm2, T_bfm2, hCbfm2, hTbfm2, hJ_raw⟩ := gen_harper_J_neg_subset_bound
  obtain ⟨C_P, hCP, hBFH_raw⟩ := bfh_general_lambda_prime_sq_on_B_Whit
  set C_bfm := max C_bfm1 C_bfm2
  set T_bfm := max T_bfm1 T_bfm2
  have hCbfm : 0 < C_bfm := lt_of_lt_of_le hCbfm1 (le_max_left _ _)
  have hTbfm : 1000 ≤ T_bfm := le_trans hTbfm1 (le_max_left _ _)
  refine ⟨C_bfm, C_P, T_bfm, hCbfm, hCP, hTbfm, ?_⟩
  intro k C₀ C₁ C₂_grid r A_step M_w lam ε S_var β_hi hRH
    hk hC₀ hC₁ hC2_le hC2 hβhi0 hβhi1 hr1 hr2 hA1 hMw1 hlam0 hlam1 hε0 hε4 hSvar0
    hβ_hi hβ_small hA_step hElen1 hkeff_prod hMw hSvar_fn
  set C_const : ℝ := 6 * Z_lam lam + C_P
  set c_β : ℝ := Real.exp (-(32 * k * C₂_grid + 16))
  have hCconst : 0 ≤ C_const := add_nonneg (mul_nonneg (by norm_num) (Z_lam_nonneg hlam0)) hCP.le
  have hc0 : 0 < c_β := Real.exp_pos _
  have hc1 : c_β ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hk, hC2])
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  -- Assemble all `L_2 T`, `log T`, and `(L_2 T)^4 / (log T)^{1/4}` thresholds (independent of `B_star`, `β_K`)
  set M_L2_a : ℝ := max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5)
  set M_L2_b : ℝ := max S_var (max (4 / lam) (max (32 / (r - 1)) (6 * (10 + 2 * Z_lam lam))))
  set M_L2_c : ℝ := max ((2 ^ sqStart (3 * k) : ℕ) : ℝ)
    (max (4 * (C_const + 1)) (max ((384 * (2 * k + 1) * M_w / ε) ^ 2)
      (max (1 / Real.log r + 2) (2 * M_w ^ 2 * Real.exp (96 * k * C₂_grid + 64 * C₂_grid)))))
  set M_L2 : ℝ := max M_L2_a (max M_L2_b M_L2_c)
  set M_log : ℝ := max 12 (2 * ((2 * k * M_w) * (Real.log 4 + 4) + 100 * (2 * k * M_w) ^ 2 * Real.exp (k * M_w)))
  set c_pos1 : ℝ := min (c_β / (3 * r)) (1 / (6 * M_w + 2 * C_const + 1))
  set c_pos2 : ℝ := min (ε / 96) (ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3)))
  set c_pos : ℝ := min 1 (min c_pos1 c_pos2)
  have hcpos : 0 < c_pos := by
    dsimp only [c_pos, c_pos1, c_pos2]
    refine lt_min zero_lt_one (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_))
    · exact div_pos hc0 (by linarith only [hr1])
    · exact div_pos zero_lt_one (by linarith only [hMw1, hCconst])
    · exact div_pos hε0 (by norm_num)
    · exact div_pos hε0 (mul_pos (by norm_num) (by nlinarith only [hk, hMw1]))
  obtain ⟨T₀, hT₀_ge, hT₀⟩ := exists_large_T_for_harper T_bfm M_L2 M_log c_pos hcpos
  refine ⟨T₀, le_trans (le_max_right _ _) hT₀_ge, fun T hT B_star β_K hB1 hβK_lo hβK_hi hB_le => ?_⟩
  obtain ⟨hL2_M, hlog_M, hL_ratio, hL2_pow4⟩ := hT₀ T hT
  have hT_bfm : T_bfm ≤ T := le_trans (le_trans (le_max_right _ _) hT₀_ge) hT
  have hT1000 : 1000 ≤ T := le_trans hTbfm hT_bfm
  have hT1 : (1 : ℝ) ≤ T := by linarith only [hT1000]
  have hTpos : 0 < T := by linarith only [hT1000]
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hLT_le : L_T T ≤ Real.log T := L_T_le_log hTpos
  have hL2_a : M_L2_a ≤ L_2 T := le_trans (le_max_left _ _) hL2_M
  have hL2_b : M_L2_b ≤ L_2 T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_M
  have hL2_c : M_L2_c ≤ L_2 T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2_M
  have hL2_1024 : 1024 ≤ L_2 T := le_trans (le_max_left _ _) hL2_a
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_1024]
  have hL2_ge1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_1024]
  have hlogT_12 : 12 ≤ Real.log T := le_trans (le_max_left _ _) hlog_M
  have hlogT_pos : 0 < Real.log T := by linarith only [hlogT_12]
  have hlogT_rpow_le : (Real.log T) ^ (1 / 4 : ℝ) ≤ Real.log T := by
    calc (Real.log T) ^ (1 / 4 : ℝ) ≤ (Real.log T) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogT_12]) (by norm_num)
      _ = Real.log T := Real.rpow_one _
  have hβK0 : 0 < β_K := lt_of_lt_of_le (div_pos (sq_pos_of_pos hL2_pos) hLT) hβK_lo
  have hβK1 : β_K ≤ 1 := hβK_hi.trans hβhi1
  set K := genK β_K r c_β T
  set β0 := genBeta β_K r K 0
  have hβ0_pos : 0 < β0 := genBeta_pos hβK0 hr1 K 0
  have hβ0_cβ : β0 ≤ c_β / (L_2 T) ^ 2 := genBeta_zero_le hβK0 hr1 hc0 (by linarith only [hT1000])
  have hβ0_invL2 : β0 ≤ 1 / (L_2 T) ^ 2 := hβ0_cβ.trans (div_le_div_of_nonneg_right hc1 (sq_nonneg _))
  have hβ0_ge : min β_K (c_β / (r * (L_2 T) ^ 2)) ≤ β0 :=
    genBeta_zero_ge_min hβK0 hr1 hc0 (by linarith only [hT1000])
  -- Key lower bound: `genBetaMin lam T ≤ β0` and `(L_2 T)² ≤ β0 * log T`
  have hcpos_cβ : c_pos ≤ c_β / (3 * r) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hL2_4_cβ : (L_2 T) ^ 4 ≤ (c_β / (2 * r)) * L_T T := by
    have h1 : (L_2 T) ^ 4 ≤ (c_β / (3 * r)) * Real.log T :=
      hL2_pow4.trans (mul_le_mul hcpos_cβ hlogT_rpow_le (Real.rpow_nonneg hlogT_pos.le _)
        (div_nonneg hc0.le (by linarith only [hr1])))
    have h2 : (c_β / (3 * r)) * Real.log T ≤ (c_β / (2 * r)) * L_T T := by
      have hrew : (c_β / (3 * r)) * Real.log T = (c_β / (2 * r)) * ((2 / 3 : ℝ) * Real.log T) := by
        field_simp [(show r ≠ 0 by linarith only [hr1])]
      rw [hrew]; exact mul_le_mul_of_nonneg_left hL_ratio (div_nonneg hc0.le (by linarith only [hr1]))
    exact h1.trans h2
  have hL2_sq_le_cβ_LT : (L_2 T) ^ 2 / L_T T ≤ c_β / (r * (L_2 T) ^ 2) := by
    rw [div_le_div_iff₀ hLT (mul_pos (by linarith only [hr1]) (sq_pos_of_pos hL2_pos))]
    have h1 : (L_2 T) ^ 2 * (r * (L_2 T) ^ 2) = r * (L_2 T) ^ 4 := by ring
    have h2 : r * ((c_β / (2 * r)) * L_T T) = (c_β / 2) * L_T T := by
      field_simp [(show r ≠ 0 by linarith only [hr1])]
    have h3 : r * (L_2 T) ^ 4 ≤ (c_β / 2) * L_T T := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left hL2_4_cβ (by linarith only [hr1])
    rw [h1]; nlinarith only [h3, hc0, hLT]
  have hβ0_lb_sq : (L_2 T) ^ 2 / L_T T ≤ β0 :=
    (le_min hβK_lo hL2_sq_le_cβ_LT).trans hβ0_ge
  have hβmin_le : genBetaMin lam T ≤ β0 := by
    refine le_trans ?_ hβ0_lb_sq
    unfold genBetaMin
    exact div_le_div_of_nonneg_right (by nlinarith only [hlam1, hL2_1024]) hLT.le
  have hlog_x0_lb : (L_2 T) ^ 2 ≤ Real.log (genCutoff β_K r K T 0) := by
    rw [genCutoff, Real.log_rpow hTpos]
    calc (L_2 T) ^ 2 = ((L_2 T) ^ 2 / L_T T) * L_T T := (div_mul_cancel₀ _ hLT.ne').symm
      _ ≤ β0 * L_T T := mul_le_mul_of_nonneg_right hβ0_lb_sq hLT.le
      _ ≤ β0 * Real.log T := mul_le_mul_of_nonneg_left hLT_le hβ0_pos.le
  -- Discharge each remaining hypothesis of `gen_harper_{M_hor,J_neg}_subset_bound`
  have hSvar_le : S_var ≤ L_2 T := le_trans (le_max_left _ _) hL2_b
  have hx_min_e4 : Real.exp 4 ≤ T ^ genBetaMin lam T := by
    have h4lam : 4 / lam ≤ L_2 T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_b
    rw [Real.rpow_def_of_pos hTpos]
    apply Real.exp_le_exp.mpr
    have h1 : 4 ≤ lam * L_2 T := (div_le_iff₀' hlam0).mp h4lam
    have h2 : lam * L_2 T ≤ (lam * L_2 T / L_T T) * Real.log T :=
      calc lam * L_2 T = (lam * L_2 T / L_T T) * L_T T := (div_mul_cancel₀ _ hLT.ne').symm
        _ ≤ (lam * L_2 T / L_T T) * Real.log T :=
            mul_le_mul_of_nonneg_left hLT_le (div_nonneg (mul_nonneg hlam0.le hL2_pos.le) hLT.le)
    change 4 ≤ Real.log T * genBetaMin lam T
    unfold genBetaMin; linarith only [h1, h2]
  have hlog_x0_pos : 0 < Real.log (genCutoff β_K r K T 0) := lt_of_lt_of_le (sq_pos_of_pos hL2_pos) hlog_x0_lb
  have hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1 := by
    have h32r : 32 / (r - 1) ≤ L_2 T :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hL2_b)
    have h1 : 32 ≤ (r - 1) * L_2 T := (div_le_iff₀' (show 0 < r - 1 by linarith only [hr1])).mp h32r
    rw [div_le_iff₀ hlog_x0_pos]
    have hL2_le_sq : L_2 T ≤ (L_2 T) ^ 2 := by nlinarith only [hL2_ge1]
    have h2 : (r - 1) * L_2 T ≤ (r - 1) * Real.log (genCutoff β_K r K T 0) :=
      mul_le_mul_of_nonneg_left (hL2_le_sq.trans hlog_x0_lb) (by linarith only [hr1])
    linarith only [h1, h2]
  have hlog_2L2 : Real.log (2 * (L_2 T) ^ 2) ≤ 3 * L_2 T := log_two_mul_sq_le hL2_ge1
  have hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0 := by
    have hx0_pos : 0 < genCutoff β_K r K T 0 := Real.rpow_pos_of_pos hTpos _
    rw [← Real.exp_log (mul_pos zero_lt_two (sq_pos_of_pos hL2_pos)), ← Real.exp_log hx0_pos]
    apply Real.exp_le_exp.mpr
    have : 3 * L_2 T ≤ (L_2 T) ^ 2 := by nlinarith only [hL2_1024]
    linarith only [hlog_2L2, this, hlog_x0_lb]
  have hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1 := by
    have h6Z : 6 * (10 + 2 * Z_lam lam) ≤ L_2 T :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hL2_b)
    have hZnn : 0 ≤ 10 + 2 * Z_lam lam := by linarith [Z_lam_nonneg hlam0]
    rw [div_mul_eq_mul_div, div_le_one hlog_x0_pos]
    calc 2 * Real.log (2 * (L_2 T) ^ 2) * (10 + 2 * Z_lam lam)
        ≤ 2 * (3 * L_2 T) * (10 + 2 * Z_lam lam) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_2L2 zero_le_two) hZnn
      _ = (6 * (10 + 2 * Z_lam lam)) * L_2 T := by ring
      _ ≤ (L_2 T) * L_2 T := mul_le_mul_of_nonneg_right h6Z hL2_pos.le
      _ = (L_2 T) ^ 2 := (sq _).symm
      _ ≤ Real.log (genCutoff β_K r K T 0) := hlog_x0_lb
  have hm0_le : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 := by
    have h1 : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ L_2 T := le_trans (le_max_left _ _) hL2_c
    nlinarith only [h1, hL2_1024]
  have hV0_ge_4L2sq : 4 * (L_2 T) ^ 2 ≤ genV0 C₂_grid β_K r K := by
    unfold genV0
    have h1 : 4 * C₂_grid / (1 / (L_2 T) ^ 2) ≤ 4 * C₂_grid / β0 :=
      div_le_div_of_nonneg_left (by linarith only [hC2]) hβ0_pos hβ0_invL2
    have h2 : 4 * C₂_grid / (1 / (L_2 T) ^ 2) = 4 * C₂_grid * (L_2 T) ^ 2 := by
      field_simp [(sq_pos_of_pos hL2_pos).ne']
    rw [h2] at h1
    nlinarith only [h1, hC2, sq_nonneg (L_2 T)]
  have hCconst_le : 16 * (C_const + 1) ≤ genV0 C₂_grid β_K r K := by
    have h1 : 4 * (C_const + 1) ≤ L_2 T :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL2_c)
    have h2 : 4 * L_2 T ≤ 4 * (L_2 T) ^ 2 := by nlinarith only [hL2_1024]
    linarith only [h1, h2, hV0_ge_4L2sq]
  have hV0_64 : 64 * C₂_grid ≤ genV0 C₂_grid β_K r K := by
    unfold genV0
    rw [le_div_iff₀ hβ0_pos]
    have h1 : β0 ≤ 1 / 16 := hβ0_invL2.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [hL2_1024]))
    nlinarith only [h1, hC2]
  have hVmax_big : 3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂_grid / genBetaMin lam T := by
    have hcpos_V : c_pos ≤ 1 / (6 * M_w + 2 * C_const + 1) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hL2_le4 : L_2 T ≤ (L_2 T) ^ 4 := by
      simpa using pow_le_pow_right₀ hL2_ge1 (show 1 ≤ 4 by norm_num)
    have hL2_rpow : L_2 T ≤ (1 / (6 * M_w + 2 * C_const + 1)) * (Real.log T) ^ (1 / 4 : ℝ) :=
      hL2_le4.trans (hL2_pow4.trans (mul_le_mul_of_nonneg_right hcpos_V (Real.rpow_nonneg hlogT_pos.le _)))
    have h1 : (6 * M_w + 2 * C_const + 1) * L_2 T ≤ (Real.log T) ^ (1 / 4 : ℝ) := by
      have hpos : 0 < 6 * M_w + 2 * C_const + 1 := by linarith only [hMw1, hCconst]
      rwa [one_div, inv_mul_eq_div, le_div_iff₀' hpos] at hL2_rpow
    have hlog34_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith only [hlogT_12]) (by norm_num)
    have hmul : (3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const) * (lam * L_2 T) ≤
        C₂_grid * L_T T := by
      have hA : 3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤
          (3 * M_w + C_const) * (Real.log T) ^ (3 / 4 : ℝ) := by nlinarith only [hCconst, hlog34_ge1]
      have hB : lam * L_2 T ≤ L_2 T := by nlinarith only [hlam1, hL2_pos]
      have hC : (3 * M_w + C_const) * L_2 T ≤ (2 / 3 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) := by
        nlinarith only [h1, hMw1, hCconst, hL2_pos]
      have hprod : (Real.log T) ^ (3 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) = Real.log T := by
        rw [← Real.rpow_add hlogT_pos]; norm_num
      calc (3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const) * (lam * L_2 T)
          ≤ ((3 * M_w + C_const) * (Real.log T) ^ (3 / 4 : ℝ)) * L_2 T :=
            mul_le_mul hA hB (mul_nonneg hlam0.le hL2_pos.le)
              (mul_nonneg (by linarith only [hMw1, hCconst]) (Real.rpow_nonneg hlogT_pos.le _))
        _ = (Real.log T) ^ (3 / 4 : ℝ) * ((3 * M_w + C_const) * L_2 T) := by ring
        _ ≤ (Real.log T) ^ (3 / 4 : ℝ) * ((2 / 3 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hlogT_pos.le _)
        _ = (2 / 3 : ℝ) * ((Real.log T) ^ (3 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ)) := by ring
        _ = (2 / 3 : ℝ) * Real.log T := by rw [hprod]
        _ ≤ L_T T := hL_ratio
        _ ≤ C₂_grid * L_T T := by nlinarith only [hC2, hLT]
    unfold genBetaMin
    rw [div_div_eq_mul_div, le_div_iff₀ (mul_pos hlam0 hL2_pos)]
    exact hmul
  have hElen0 : 48 * (2 * k + 1) * M_w * β0 ^ (1 / 4 : ℝ) ≤ ε / 8 := by
    have hL2_E : (384 * (2 * k + 1) * M_w / ε) ^ 2 ≤ L_2 T :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL2_c))
    have hβ0_4 : β0 ^ (1 / 4 : ℝ) ≤ (Real.sqrt (L_2 T))⁻¹ := by
      have h1 : β0 ^ (1 / 4 : ℝ) ≤ ((L_2 T) ^ 2)⁻¹ ^ (1 / 4 : ℝ) := by
        rw [← one_div]; exact Real.rpow_le_rpow hβ0_pos.le hβ0_invL2 (by norm_num)
      have h2 : ((L_2 T) ^ 2)⁻¹ ^ (1 / 4 : ℝ) = (Real.sqrt (L_2 T))⁻¹ := by
        rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (L_2 T) 2, ← Real.rpow_mul hL2_pos.le,
          Real.sqrt_eq_rpow]
        norm_num
      exact h1.trans_eq h2
    have hsq_le : 384 * (2 * k + 1) * M_w / ε ≤ Real.sqrt (L_2 T) := by
      rw [Real.le_sqrt (by positivity) hL2_pos.le]; exact hL2_E
    have hinv_le : (Real.sqrt (L_2 T))⁻¹ ≤ ε / (384 * (2 * k + 1) * M_w) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hL2_pos) (by positivity)]
      have := (div_le_iff₀ hε0).mp hsq_le; linarith only [this]
    have hcomb := hβ0_4.trans hinv_le
    have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 48 * (2 * k + 1) * M_w by positivity)
    have hrew : 48 * (2 * k + 1) * M_w * (ε / (384 * (2 * k + 1) * M_w)) = ε / 8 := by
      field_simp [(show 2 * k + 1 ≠ 0 by linarith only [hk]), (show M_w ≠ 0 by linarith only [hMw1])]; ring
    linarith only [hmul, hrew]
  have hElen1_K : 96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hβK_hi) (by positivity)).trans hElen1
  have hSmallLen : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T := by
    have hcpos_s : c_pos ≤ ε / 96 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ 24 * (L_2 T) ^ 4 := by
      have : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ 8 * (L_2 T) ^ 2 * (3 * L_2 T) :=
        mul_le_mul_of_nonneg_left hlog_2L2 (by positivity)
      have h34 : (L_2 T) ^ 3 ≤ (L_2 T) ^ 4 := pow_le_pow_right₀ hL2_ge1 (by norm_num)
      linarith only [this, h34]
    have h2 : (L_2 T) ^ 4 ≤ (ε / 96) * Real.log T :=
      hL2_pow4.trans (mul_le_mul hcpos_s hlogT_rpow_le (Real.rpow_nonneg hlogT_pos.le _) (by positivity))
    linarith only [h1, h2]
  have hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T := by
    have hcpos_b : c_pos ≤ ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hL2_le4 : L_2 T ≤ (L_2 T) ^ 4 := by
      simpa using pow_le_pow_right₀ hL2_ge1 (show 1 ≤ 4 by norm_num)
    have h1 : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤
        (640 * (20 * (k ^ 2 + k + 10) * M_w + 3)) * (L_2 T) ^ 4 := by
      have hpos : 0 ≤ 20 * (k ^ 2 + k + 10) * M_w + 3 := by nlinarith only [hk, hMw1]
      nlinarith only [hL2_ge1, hL2_le4, hpos]
    have h2 : (L_2 T) ^ 4 ≤ (ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3))) * Real.log T :=
      hL2_pow4.trans (mul_le_mul hcpos_b hlogT_rpow_le (Real.rpow_nonneg hlogT_pos.le _)
        (div_nonneg hε0.le (by nlinarith only [hk, hMw1])))
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 640 * (20 * (k ^ 2 + k + 10) * M_w + 3) by nlinarith only [hk, hMw1])
    have hrew : 640 * (20 * (k ^ 2 + k + 10) * M_w + 3) *
        (ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3)) * Real.log T) = ε * Real.log T := by
      field_simp [(show (640 * (20 * (k ^ 2 + k + 10) * M_w + 3) : ℝ) ≠ 0 by nlinarith only [hk, hMw1])]
    linarith only [h1, hmul, hrew]
  have hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T := by
    have hterm_nn : 0 ≤ 20 * (k ^ 2 + k + 10) * M_w * L_2 T := by positivity
    have h1 : 2 * L_2 T + 4 ≤ (1 / 2) * (640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2)) := by
      linarith only [hterm_nn, hL2_pos]
    linarith only [h1, hlogT_big]
  have hkeff_logT : (2 * k * M_w) * (Real.log 4 + 4) + 100 * (2 * k * M_w) ^ 2 * Real.exp (k * M_w) ≤
      (1 / 2) * Real.log T := by
    have h1 : 2 * ((2 * k * M_w) * (Real.log 4 + 4) + 100 * (2 * k * M_w) ^ 2 * Real.exp (k * M_w)) ≤ Real.log T :=
      le_trans (le_max_right _ _) hlog_M
    linarith only [h1]
  have hK_exp : ((K + 1 : ℕ) : ℝ) ≤ Real.exp (4 / β0) := by
    have hL2_r : 1 / Real.log r + 2 ≤ L_2 T :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL2_c)))
    have hK_le := genK_le_max_bound hβK0 hβK1 hr1 hc0 (hc1.trans (by nlinarith only [hL2_1024])) (by linarith only [hT1000])
    set X : ℝ := (L_2 T) ^ 2 / c_β
    have hX_ge_L2 : L_2 T ≤ X := by
      dsimp only [X]; rw [le_div_iff₀ hc0]
      nlinarith only [hc1, hL2_1024]
    have hX_pos : 0 < X := lt_of_lt_of_le hL2_pos hX_ge_L2
    have h4β0 : 4 * X ≤ 4 / β0 := by
      dsimp only [X]
      have h1 : 4 / (c_β / (L_2 T) ^ 2) ≤ 4 / β0 := div_le_div_of_nonneg_left (by norm_num) hβ0_pos hβ0_cβ
      have h2 : 4 / (c_β / (L_2 T) ^ 2) = 4 * ((L_2 T) ^ 2 / c_β) := by field_simp [hc0.ne', (sq_pos_of_pos hL2_pos).ne']
      linarith only [h1, h2]
    have hlogX : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hX_pos]
    have h1 : ((K + 1 : ℕ) : ℝ) ≤ X / Real.log r + 2 := by
      push_cast
      have hdiv := div_le_div_of_nonneg_right hlogX hlogr_pos.le
      linarith only [hK_le, hdiv]
    have h2 : X / Real.log r + 2 ≤ 4 * X ^ 2 := by
      have hinv : 1 / Real.log r ≤ X := by linarith only [hL2_r, hX_ge_L2]
      have hmul : X * (1 / Real.log r) ≤ X * X := mul_le_mul_of_nonneg_left hinv hX_pos.le
      rw [mul_one_div, ← sq] at hmul
      nlinarith only [hmul, hX_ge_L2, hL2_1024]
    have h3 : 4 * X ^ 2 ≤ Real.exp (4 * X) := by
      have he : 2 * X ≤ Real.exp (2 * X) := by linarith [Real.add_one_le_exp (2 * X)]
      have hsq := pow_le_pow_left₀ (by linarith only [hX_pos]) he 2
      rw [← Real.exp_nat_mul] at hsq
      have hsq1 : (2 * X) ^ 2 = 4 * X ^ 2 := by ring
      have hsq2 : ((2 : ℕ) : ℝ) * (2 * X) = 4 * X := by push_cast; ring
      rw [hsq1, hsq2] at hsq; exact hsq
    exact h1.trans (h2.trans (h3.trans (Real.exp_le_exp.mpr h4β0)))
  have hreg4_small : 8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) ≤
      Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) := by
    have hL2_reg : 2 * M_w ^ 2 * Real.exp (96 * k * C₂_grid + 64 * C₂_grid) ≤ L_2 T :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL2_c)))
    have hden : 4 * (L_2 T) ^ 2 ≤ C₂_grid * genV0 C₂_grid β_K r K := by
      nlinarith only [hC2, hV0_ge_4L2sq, sq_nonneg (L_2 T)]
    calc 8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K)
        ≤ 8 * M_w ^ 2 * L_2 T / (4 * (L_2 T) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 2 * M_w ^ 2 / L_2 T := by field_simp [hL2_pos.ne']; ring
      _ ≤ Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) := by
          rw [div_le_iff₀ hL2_pos, Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
          linarith only [hL2_reg]
  have hSvar_all : ∀ i ≤ K, ∑ p ∈ primeSet (genCutoff β_K r K T i),
      ‖c_prime (genCutoff β_K r K T i) (shiftDelta T lam (genBeta β_K r K i)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (Real.log (genCutoff β_K r K T i)) + S_var := fun i _ => by
    have hβi_pos : 0 < genBeta β_K r K i := genBeta_pos hβK0 hr1 K i
    have hxi_ge2 : 2 ≤ genCutoff β_K r K T i := by
      have h1 : Real.exp 4 ≤ T ^ genBetaMin lam T := hx_min_e4
      have h2 : T ^ genBetaMin lam T ≤ T ^ genBeta β_K r K i :=
        Real.rpow_le_rpow_of_exponent_le hT1 (hβmin_le.trans (genBeta_mono hβK0 hr1 K (Nat.zero_le i)))
      have h3 : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      exact h3.trans (h1.trans h2)
    exact hSvar_fn hT1000 hβi_pos hxi_ge2
  have hBFH_S : ∀ ρ ∈ zerosFinset T, ρ ∈ B_Whit T C₀ C₁ B_star →
      ∀ β : ℝ, genBetaMin lam T ≤ β → β ≤ β_K →
        W_delta (alpha0 T) ρ.im ≤
          (P_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) +
           Q_sq_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)).re +
            C2OptLam C₁ lam / β + C_const := fun ρ hZ hWhit β hβ_lo hβ_hi' => by
    obtain ⟨_, hγ1, hγ2⟩ := mem_zerosFinset_iff.mp hZ
    have hβ_pos : 0 < β := lt_of_lt_of_le (genBetaMin_pos hlam0 hT1000) hβ_lo
    have hβ_le1 : β ≤ 1 := hβ_hi'.trans hβK1
    have hx2 : 2 ≤ T ^ β := by
      have h1 : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      exact h1.trans (hx_min_e4.trans (Real.rpow_le_rpow_of_exponent_le hT1 hβ_lo))
    have hb_lo : B_star ≤ lam / (2 * Real.pi * β) :=
      hB_le.trans (div_le_div_of_nonneg_left hlam0.le (by positivity)
        (mul_le_mul_of_nonneg_left hβ_hi' (by positivity)))
    have hb_hi : lam / (2 * Real.pi * β) ≤ b_max T := by
      rw [← div_genBetaMin_eq_b_max hlam0 hT1000]
      exact div_le_div_of_nonneg_left hlam0.le (mul_pos (by positivity) (genBetaMin_pos hlam0 hT1000))
        (mul_le_mul_of_nonneg_left hβ_lo (by positivity))
    have hδ_le : (1 + lam / (2 * Real.pi * β)) * alpha0 T ≤ 3 / 2 := by
      have hα_pos : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
      have h1 : (1 + lam / (2 * Real.pi * β)) * alpha0 T ≤ (1 + b_max T) * alpha0 T :=
        mul_le_mul_of_nonneg_right (by linarith only [hb_hi]) hα_pos.le
      have h2 : b_max T * alpha0 T = 1 / L_2 T := by
        unfold b_max alpha0; field_simp [Real.pi_pos.ne', hLT.ne', hL2_pos.ne']
      have h3 : alpha0 T ≤ 1 := by
        unfold alpha0; rw [div_le_one hLT]
        linarith only [hL_ratio, hlogT_12, Real.pi_lt_four]
      have h4 : 1 / L_2 T ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith only [hL2_1024])
      linarith only [h1, h2, h3, h4]
    have hpt := hBFH_raw hRH hT1000 hC₀ hC₁ hB1 hWhit hγ1.le hγ2 hlam0 hβ_pos hβ_le1 hx2 hb_lo hb_hi hδ_le
    dsimp only at hpt
    change W_delta (alpha0 T) ρ.im ≤
      (P_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) +
       Q_sq_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)).re +
        C2OptLam C₁ lam / β + (6 * Z_lam lam + C_P)
    unfold shiftDelta; linarith only [hpt]
  have hC2bfh0 : 0 ≤ C2OptLam C₁ lam := by
    rw [C2OptLam_eq_Z_lam C₁ hlam0]
    exact add_nonneg (mul_nonneg (div_nonneg hC₁ (by positivity)) hlam0.le) (Z_lam_nonneg hlam0)
  have hM_out := hM_raw hRH hk hC2bfh0 hC2_le hC2 hCconst hβK0 hβK1 hr1 hr2 hA1 hMw1 hlam0 hlam1 hε0 hε4 hSvar0
    (hβK_hi.trans hβ_hi) (hβK_hi.trans hβ_small) hA_step hc0 le_rfl (le_trans (le_max_left _ _) hT_bfm)
    hL2_a hSvar_le hL_ratio hβ0_cβ hβmin_le hx_min_e4 hlog_x0 hx0_sp hsmall_sp hm0_le hCconst_le hV0_64
    hVmax_big hElen0 hElen1_K hSmallLen hlogT_big hXlen_T ((mul_le_mul_of_nonneg_left hβK_hi (by positivity)).trans hkeff_prod)
    hkeff_logT hK_exp hreg4_small hMw hSvar_all hBFH_S
  have hJ_out := hJ_raw hRH hk hC₀ (B_Whit_subset_B_2 T C₀ C₁ B_star) hC2bfh0 hC2_le hC2 hCconst hβK0 hβK1
    hr1 hr2 hA1 hMw1 hlam0 hlam1 hε0 hε4 hSvar0 (hβK_hi.trans hβ_hi) (hβK_hi.trans hβ_small) hA_step hc0 le_rfl
    (le_trans (le_max_right _ _) hT_bfm) hL2_a hSvar_le hL_ratio hβ0_cβ hβmin_le hx_min_e4 hlog_x0 hx0_sp hsmall_sp
    hm0_le hCconst_le hV0_64 hVmax_big hElen0 hElen1_K hSmallLen hlogT_big hXlen_T
    ((mul_le_mul_of_nonneg_left hβK_hi (by positivity)).trans hkeff_prod) hkeff_logT hK_exp hreg4_small hMw hSvar_all hBFH_S
  refine ⟨?_, ?_⟩
  · exact hM_out.trans (by
      have hfac_nn : 0 ≤ 15 * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
          Real.exp (2 * k * (C2OptLam C₁ lam / β_K + C_const) + k ^ 2 * S_var) *
          (2 * β_K) ^ (k ^ 2) * T * (L_T T) ^ (1 + k ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_right (le_max_left C_bfm1 C_bfm2) hfac_nn
      linarith only [this])
  · exact hJ_out.trans (by
      have hfac_nn : 0 ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
          (15 * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
            Real.exp (2 * k * (C2OptLam C₁ lam / β_K + C_const) + k ^ 2 * S_var) *
            (2 * β_K) ^ (k ^ 2)) * T * (L_T T) ^ ((k - 1) ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_right (le_max_right C_bfm1 C_bfm2) hfac_nn
      linarith only [this])

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `lamUnit = lambda_unit ≤ 1` and `|w_lambda lamUnit (1/2)| ≤ 1`. -/
example : lamUnit = lambda_unit ∧ lamUnit ≤ 1 ∧ |w_lambda lamUnit (1 / 2)| ≤ 1 :=
  ⟨lamUnit_eq_lambda_unit, lamUnit_le_one,
   abs_w_lambda_le_one_of_ge_lamUnit le_rfl (by norm_num) (by norm_num)⟩

end MultiscaleBulk.OptLambda
