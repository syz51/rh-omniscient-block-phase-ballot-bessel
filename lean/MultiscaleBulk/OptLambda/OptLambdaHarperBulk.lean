/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperDischarge
import MultiscaleBulk.Bulk.CCMAndWindowEmbed

/-!
# Paper B2-5 Wave 2A — Fixed-`C₁` & Optimal-`λ` Multi-Scale Bulk Closures (`OptLambdaHarperBulk`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) closures of `companion-result`
Theorem 1(2) and `companion-result` Theorem 1(3) on the multi-scale linear-shift bulk `B_L(C₀, C₁)` and
shrinking local-`BLD` window bulk `B_W(M₀, C₀, C_H / L_2)`:

1. **Theorem 1(a) (`companion-result` Thm. 1(2)) — Fixed-`C₁` Bulk Closure (`λ = lamUnit = 2 log φ`):**
   - `f146_M_hor_B_L_bound`: for ALL `k > 0`, `C₀ ≥ 1`, `C₁ ≥ 0`,
     `M_hor_subset k T (alpha0 T) (B_L T C₀ C₁) ≤ K_Har * T * (L_T T) ^ (1 + k ^ 2)`.
   - `f146_J_neg_B_L_bound`: for ALL `k > 0`, `C₀ ≥ 1`, `C₁ ≥ 0`,
     `J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)`.
   - `f146_J_neg_B_L_k1_O_T`: `O(T)` corollary at `k = 1`.
   - `f146_J_neg_B_W_bound`: shrinking-window `B_W(M₀, C₀, C_H / L_2)` closure via
     `B25MultiscaleBulk.J_neg_B_W_le_J_neg_B_L`.
2. **Theorem 1(b) (`companion-result` Thm. 1(3)) — Optimal-`λ` Polynomial-Wall Closure (`λ = lamOpt C₁`):**
   For ALL `k ≥ 1/2`, `C₀ ≥ 1`, with constants strictly independent of `C₁`:
   - `f153_opt_lambda_poly_tail2_bound_gt_one` (`C₁ > 1`, explicit `K₀, A_Har`),
   - `f153_opt_lambda_poly_tail2_bound` (`C₁ ≥ 2`, pure `exp(A_Har * C₁^{2k} (log C₁)^8)`),
   - `f153_opt_lambda_poly_tail2_bound_nonneg` (`C₁ ≥ 0`, shifted `(C₁ + 2)^{2k} (log(C₁ + 2))^8`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset
open MultiscaleBulk.Bulk
open MultiscaleBulk.BulkCore
open MultiscaleBulk.OptHarper
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC (Z_lam Z_lam_nonneg)

namespace MultiscaleBulk.OptLambda

noncomputable section

/-! ## 1. Monotonicity & Fixed-`β` Helpers on `B_L` -/

/-- Monotonicity of `B_L T C₀ C₁` in `C₁`. -/
lemma B_L_mono_C1 {T C₀ C₁ C₁' : ℝ} (h : C₁ ≤ C₁') : B_L T C₀ C₁ ⊆ B_L T C₀ C₁' :=
  fun _ ⟨hB2, hH⟩ => ⟨hB2, fun b hb1 hbm => (hH b hb1 hbm).trans h⟩

/-- Monotonicity of `J_neg_subset k T (B_L T C₀ C₁)` in `C₁`. -/
lemma J_neg_B_L_mono_C1 {k T C₀ C₁ C₁' : ℝ} (h : C₁ ≤ C₁') :
    J_neg_subset k T (B_L T C₀ C₁) ≤ J_neg_subset k T (B_L T C₀ C₁') :=
  J_neg_subset_mono k T (B_L_mono_C1 h)

/-- Asymptotic threshold ensuring `(L_2 T)² / L_T T ≤ β_hi` for all `T ≥ T₁`. -/
private lemma exists_T_L2sq_div_LT_le {β_hi : ℝ} (hβ : 0 < β_hi) :
    ∃ T₁ : ℝ, 1000 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T → (L_2 T) ^ 2 / L_T T ≤ β_hi := by
  obtain ⟨T₁, hT₁, h⟩ := exists_large_T_for_harper 1000 1 12 ((2 / 3) * β_hi) (by positivity)
  refine ⟨T₁, le_trans (le_max_left _ _) hT₁, fun T hT => ?_⟩
  obtain ⟨hL2, hlog, hratio, hpow4⟩ := h T hT
  have hT1000 : 1000 ≤ T := le_trans (le_trans (le_max_left _ _) hT₁) hT
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hlog_pos : 0 < Real.log T := by linarith only [hlog]
  have hL2_24 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 4 := pow_le_pow_right₀ hL2 (by norm_num)
  have hlog_rpow : (Real.log T) ^ (1 / 4 : ℝ) ≤ Real.log T := by
    calc (Real.log T) ^ (1 / 4 : ℝ) ≤ (Real.log T) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog]) (by norm_num)
      _ = Real.log T := Real.rpow_one _
  have h1 : (L_2 T) ^ 2 ≤ (2 / 3) * β_hi * Real.log T :=
    hL2_24.trans (hpow4.trans (mul_le_mul_of_nonneg_left hlog_rpow (by positivity)))
  rw [div_le_iff₀ hLT]
  nlinarith only [h1, hratio, hβ]

/-! ## 2. Theorem 1(a) (`companion-result` Thm. 1(2)) — Fixed-`C₁` Bulk Closure (`λ = lamUnit`) -/

/-- **Theorem 1(a) Combined (`companion-result` Thm. 1(2) on `B_L(C₀, C₁)`):**
Under `RiemannHypothesis`, for ALL `k > 0`, `C₀ ≥ 1`, `C₁ ≥ 0`, there exist `K_Har > 0`
(depending only on `k, C₁`) and `T₀ ≥ 1000` such that for all `T ≥ T₀`, BOTH
`M_hor_subset k T (alpha0 T) (B_L T C₀ C₁) ≤ K_Har * T * (L_T T) ^ (1 + k ^ 2)` and
`J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)`. -/
theorem f146_M_hor_and_J_neg_B_L_bound {k C₀ C₁ : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        M_hor_subset k T (alpha0 T) (B_L T C₀ C₁) ≤ K_Har * T * (L_T T) ^ (1 + k ^ 2) ∧
        J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨C_bfm, C_P, T_bfm, hCbfm, hCP, hTbfm, hdis⟩ := gen_harper_discharge_uniform_B_Whit
  set C₂_grid : ℝ := max 1 (C2Lin C₁)
  have hC2 : 1 ≤ C₂_grid := le_max_left _ _
  have hC2_le : C2OptLam C₁ lamUnit ≤ C₂_grid := by
    rw [C2OptLam_golden_eq_C2Lin]; exact le_max_right _ _
  set A_step : ℝ := Real.sqrt 2 * Real.exp (2 * (2 * k * C₂_grid + 2))
  have hA1 : 1 ≤ A_step :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by norm_num))
      (Real.one_le_exp (by nlinarith only [hk, hC2]))
  have hA_step : 2 * (1 : ℝ) ^ 2 * ((2 : ℝ) - 1) / A_step ^ 2 ≤
      Real.exp (-2 * (k * C₂_grid * 2 + 2) / (1 - 2 * (1 / 4 : ℝ))) := by
    dsimp only [A_step]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul]
    have hexp_eq : -2 * (k * C₂_grid * 2 + 2) / (1 - 2 * (1 / 4 : ℝ)) =
        -(((2 : ℕ) : ℝ) * (2 * (2 * k * C₂_grid + 2))) := by push_cast; ring
    rw [hexp_eq, Real.exp_neg]
    have hpos : 0 < Real.exp (((2 : ℕ) : ℝ) * (2 * (2 * k * C₂_grid + 2))) := Real.exp_pos _
    field_simp [hpos.ne']; norm_num
  set β_hi : ℝ := min (1 / 64) (min (lamUnit / (2 * Real.pi))
    (min (1 / (4 * k)) ((1 / (3072 * (2 * k + 1) * A_step)) ^ 2)))
  have hβhi0 : 0 < β_hi := by
    dsimp only [β_hi]
    refine lt_min (by norm_num) (lt_min (div_pos lamUnit_pos (by positivity))
      (lt_min (div_pos zero_lt_one (by linarith only [hk])) (sq_pos_of_pos (by positivity))))
  have hβhi_64 : β_hi ≤ 1 / 64 := min_le_left _ _
  have hβhi_lam : β_hi ≤ lamUnit / (2 * Real.pi) := (min_le_right _ _).trans (min_le_left _ _)
  have hβhi_k : β_hi ≤ 1 / (4 * k) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβhi_E : β_hi ≤ (1 / (3072 * (2 * k + 1) * A_step)) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hElen1 : 96 * (2 * k + 1) * A_step / ((2 : ℝ) - 1) * Real.sqrt β_hi ≤ (1 / 4 : ℝ) / 8 := by
    have hsq : Real.sqrt β_hi ≤ 1 / (3072 * (2 * k + 1) * A_step) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hβhi_E
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 96 * (2 * k + 1) * A_step / ((2 : ℝ) - 1) by positivity)
    have hrew : 96 * (2 * k + 1) * A_step / ((2 : ℝ) - 1) * (1 / (3072 * (2 * k + 1) * A_step)) = (1 / 4 : ℝ) / 8 := by
      field_simp [(show 2 * k + 1 ≠ 0 by linarith only [hk]), (show A_step ≠ 0 by linarith only [hA1])]; ring
    linarith only [hmul, hrew]
  have hkeff : 4 * k * 1 * β_hi ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hβhi_k (show 0 ≤ 4 * k by positivity)
    have hrew : 4 * k * (1 / (4 * k)) = 1 := by field_simp [hk.ne']
    linarith only [hmul, hrew]
  have hB1_le : 1 ≤ lamUnit / (2 * Real.pi * β_hi) := by
    rw [one_le_div (by positivity)]
    have := (le_div_iff₀ (show 0 < 2 * Real.pi by positivity)).mp hβhi_lam
    linarith only [this]
  obtain ⟨T₀, hT₀, hbound⟩ := hdis hRH hk hC₀ hC₁ hC2_le hC2 hβhi0 (by linarith only [hβhi_64])
    one_lt_two le_rfl hA1 le_rfl lamUnit_pos lamUnit_le_one (by norm_num) le_rfl (by norm_num)
    (by linarith only [hβhi_64]) (by linarith only [hβhi_64]) hA_step hElen1 hkeff
    (fun _ _ hle hu0 hu1 => abs_w_lambda_le_one_of_ge_lamUnit hle hu0 hu1)
    (fun hT hβ hx2 => prime_sum_c_prime_sq_le_of_M_w_one hT lamUnit_pos hβ hx2
      (fun _ _ hle hu0 hu1 => abs_w_lambda_le_one_of_ge_lamUnit hle hu0 hu1))
  obtain ⟨T₁, hT₁, hL2_le⟩ := exists_T_L2sq_div_LT_le hβhi0
  set K_raw : ℝ := 15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
    Real.exp (2 * k * (C2OptLam C₁ lamUnit / β_hi + (6 * Z_lam lamUnit + C_P)) + k ^ 2 * 64) *
    (2 * β_hi) ^ (k ^ 2)
  set K_Har : ℝ := max 1 ((2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k)) * K_raw
  have hKraw_pos : 0 < K_raw := by positivity
  have hKHar_pos : 0 < K_Har := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hKraw_pos
  refine ⟨K_Har, max T₀ T₁, hKHar_pos, le_trans hTbfm (le_trans hT₀ (le_max_left _ _)), fun T hT => ?_⟩
  obtain ⟨hM, hJ⟩ := hbound T (le_trans (le_max_left _ _) hT) 1 β_hi le_rfl
    (hL2_le T (le_trans (le_max_right _ _) hT)) le_rfl hB1_le
  have hT1000 : 1000 ≤ T := le_trans (le_trans hTbfm hT₀) (le_trans (le_max_left _ _) hT)
  have hTpos : 0 < T := by linarith only [hT1000]
  have hLT : 0 < L_T T := L_T_pos (by linarith [hT1000, Real.pi_lt_four])
  rw [B_Whit_one_eq_B_L] at hM hJ
  refine ⟨?_, ?_⟩
  · have hle : K_raw ≤ K_Har := le_mul_of_one_le_left hKraw_pos.le (le_max_left _ _)
    exact hM.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hTpos.le)
      (Real.rpow_nonneg hLT.le _))
  · have hle : (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * K_raw ≤ K_Har :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hKraw_pos.le
    calc J_neg_subset k T (B_L T C₀ C₁)
        ≤ C₀ ^ k * ((2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * K_raw) * T * (L_T T) ^ ((k - 1) ^ 2) := by
          linarith only [hJ]
      _ ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by linarith only [hC₀]) _)) hTpos.le)
            (Real.rpow_nonneg hLT.le _)

/-- **Theorem 1(a) Horizontal Moment (`companion-result` Thm. 1(2) on `B_L(C₀, C₁)`):**
`M_hor_subset k T (alpha0 T) (B_L T C₀ C₁) ≤ K_Har * T * (L_T T) ^ (1 + k ^ 2)` for all `k > 0`. -/
theorem f146_M_hor_B_L_bound {k C₀ C₁ : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        M_hor_subset k T (alpha0 T) (B_L T C₀ C₁) ≤ K_Har * T * (L_T T) ^ (1 + k ^ 2) := by
  obtain ⟨K_Har, T₀, hK, hT₀, h⟩ := f146_M_hor_and_J_neg_B_L_bound hRH hk hC₀ hC₁
  exact ⟨K_Har, T₀, hK, hT₀, fun T hT => (h T hT).1⟩

/-- **Theorem 1(a) Negative Moment (`companion-result` Thm. 1(2) on `B_L(C₀, C₁)`):**
`J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)` for all `k > 0`. -/
theorem f146_J_neg_B_L_bound {k C₀ C₁ : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨K_Har, T₀, hK, hT₀, h⟩ := f146_M_hor_and_J_neg_B_L_bound hRH hk hC₀ hC₁
  exact ⟨K_Har, T₀, hK, hT₀, fun T hT => (h T hT).2⟩

/-- **`O(T)` Corollary at `k = 1` (`companion-result` Thm. 1(2) at `k = 1`):**
`J_neg_subset 1 T (B_L T C₀ C₁) ≤ C₀ * K_Har * T`. -/
theorem f146_J_neg_B_L_k1_O_T {C₀ C₁ : ℝ} (hRH : RiemannHypothesis)
    (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        J_neg_subset 1 T (B_L T C₀ C₁) ≤ C₀ * K_Har * T := by
  obtain ⟨K_Har, T₀, hK, hT₀, h⟩ := f146_J_neg_B_L_bound (k := 1) hRH zero_lt_one hC₀ hC₁
  refine ⟨K_Har, T₀, hK, hT₀, fun T hT => ?_⟩
  have h1 := h T hT
  have h0 : ((1 : ℝ) - 1) ^ 2 = 0 := by norm_num
  rw [h0, Real.rpow_zero, mul_one, Real.rpow_one] at h1
  exact h1

/-- **Shrinking-Window Bulk Closure (`companion-result` Thm. 1(2) + Thm. 2(2) on `B_W(M₀, C₀, C_H / L_2)`):**
Composes `B25MultiscaleBulk.J_neg_B_W_le_J_neg_B_L` with `f146_J_neg_B_L_bound`. -/
theorem f146_J_neg_B_W_bound {k M₀ C₀ C_H : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hM₀ : 1 ≤ M₀) (hC₀ : 1 ≤ C₀) (hCH : 0 < C_H) :
    ∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        J_neg_subset k T (B_W T M₀ C₀ (C_H / L_2 T)) ≤
          C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨T_W, C₁', hTW, hC₁', hemb⟩ := J_neg_B_W_le_J_neg_B_L hM₀ hCH
  obtain ⟨K_Har, T₀, hK, hT₀, hBL⟩ := f146_J_neg_B_L_bound hRH hk hC₀ hC₁'.le
  exact ⟨K_Har, max T_W T₀, hK, le_trans hTW (le_max_left _ _), fun T hT =>
    (hemb hRH (le_trans (le_max_left _ _) hT)).trans (hBL T (le_trans (le_max_right _ _) hT))⟩

/-! ## 3. Theorem 1(b) (`companion-result` Thm. 1(3)) — Optimal-`λ` Polynomial-Wall Closure -/

/-- Auxiliary: for `C₁ ≥ 16`, `lamOpt C₁` lies in `[π / C₁, 1]` and `C2Opt C₁ ∈ [1, log C₁]`. -/
private lemma opt_lambda_C2_bounds {C₁ : ℝ} (hC₁ : 16 ≤ C₁) :
    Real.pi / C₁ ≤ lamOpt C₁ ∧ lamOpt C₁ ≤ 1 ∧ 1 ≤ C2Opt C₁ ∧ C2Opt C₁ ≤ Real.log C₁ := by
  have hC₁0 : 0 < C₁ := by linarith only [hC₁]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hx_pos : 0 < 2 * Real.pi / C₁ := div_pos hpi hC₁0
  have hx_le1 : 2 * Real.pi / C₁ ≤ 1 := (div_le_one hC₁0).mpr (by linarith [Real.pi_lt_four])
  have hlam_le1 : lamOpt C₁ ≤ 1 := by
    unfold lamOpt
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * Real.pi / C₁ by linarith only [hx_pos])
    linarith only [this, hx_le1]
  have hlam_ge : Real.pi / C₁ ≤ lamOpt C₁ := by
    unfold lamOpt
    have hinv_pos : 0 < (1 + 2 * Real.pi / C₁)⁻¹ := inv_pos.mpr (by linarith only [hx_pos])
    have hlog := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog
    have h1 : 1 - (1 + 2 * Real.pi / C₁)⁻¹ = (2 * Real.pi / C₁) / (1 + 2 * Real.pi / C₁) := by
      field_simp [(show 1 + 2 * Real.pi / C₁ ≠ 0 by linarith only [hx_pos])]; ring
    have h2 : Real.pi / C₁ ≤ (2 * Real.pi / C₁) / (1 + 2 * Real.pi / C₁) := by
      rw [le_div_iff₀ (by linarith only [hx_pos])]
      have : (Real.pi / C₁) * (1 + 2 * Real.pi / C₁) ≤ (Real.pi / C₁) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hx_le1]) (by positivity)
      have hrew : (Real.pi / C₁) * 2 = 2 * Real.pi / C₁ := by ring
      linarith only [this, hrew]
    linarith only [hlog, h1, h2]
  obtain ⟨hC2_lo, hC2_hi⟩ := c2_opt_log_compression_bounds hC₁0
  have hC2_ge1 : 1 ≤ C2Opt C₁ := by
    have he3 : Real.exp 1 < 1 + C₁ / (2 * Real.pi) := by
      have h1 : (3 : ℝ) ≤ 1 + C₁ / (2 * Real.pi) := by
        have : (2 : ℝ) ≤ C₁ / (2 * Real.pi) := (le_div_iff₀ hpi).mpr (by linarith [Real.pi_lt_four])
        linarith only [this]
      linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_lt_log (Real.exp_pos 1) he3
    rw [Real.log_exp] at hlog
    linarith only [hC2_lo, hlog]
  have hC2_le_log : C2Opt C₁ ≤ Real.log C₁ := by
    have hprod : Real.exp 1 * (1 + C₁ / (2 * Real.pi)) ≤ C₁ := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hdiv : C₁ / (2 * Real.pi) ≤ C₁ / 6 :=
        div_le_div_of_nonneg_left hC₁0.le (by norm_num) (by linarith [Real.pi_gt_three])
      have h1 : Real.exp 1 * (1 + C₁ / (2 * Real.pi)) ≤ 2.72 * (1 + C₁ / 6) :=
        mul_le_mul he.le (by linarith only [hdiv]) (by positivity) (by norm_num)
      linarith only [h1, hC₁]
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos 1) (by positivity)) hprod
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at hlog
    linarith only [hC2_hi, hlog]
  exact ⟨hlam_ge, hlam_le1, hC2_ge1, hC2_le_log⟩

/-- Core optimal-`λ` regime (`C₁ ≥ 16`): `K₀_raw` and `A_big` are strictly independent of `C₁` and `C₀`. -/
private theorem f153_opt_lambda_large_C1 {k C₀ : ℝ} (hRH : RiemannHypothesis)
    (hk : (1 / 2 : ℝ) ≤ k) (hC₀ : 1 ≤ C₀) :
    ∃ K₀_raw A_big : ℝ, 0 < K₀_raw ∧ 0 < A_big ∧
      ∀ C₁ : ℝ, 16 ≤ C₁ →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset k T (B_L T C₀ C₁) ≤
            K₀_raw * C₀ ^ k * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) *
              T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨C_bfm, C_P, T_bfm, hCbfm, hCP, hTbfm, hdis⟩ := gen_harper_discharge_uniform_B_Whit
  have hk0 : 0 < k := by linarith only [hk]
  set K₀_raw : ℝ := (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) *
    (15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2))
  set A_big : ℝ := 2 * k * (110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8) +
    2 * k * (6 + C_P) + 4384 * k ^ 2
  have hK0_pos : 0 < K₀_raw := by positivity
  have hAbig_pos : 0 < A_big := by positivity
  refine ⟨K₀_raw, A_big, hK0_pos, hAbig_pos, fun C₁ hC₁ => ?_⟩
  have hC₁0 : 0 < C₁ := by linarith only [hC₁]
  obtain ⟨hlam_ge, hlam1, hC2_ge1, hC2_le_log⟩ := opt_lambda_C2_bounds hC₁
  set lam : ℝ := lamOpt C₁
  set C₂ : ℝ := C2Opt C₁
  have hlam0 : 0 < lam := lamOpt_pos hC₁0
  have hZ_le : Z_lam lam ≤ C₂ := by
    have h := C2OptLam_eq_Z_lam C₁ hlam0
    have hnn : 0 ≤ C₁ / (2 * Real.pi) * lam := by positivity
    change C₂ = C₁ / (2 * Real.pi) * lam + Z_lam lam at h
    linarith only [h, hnn]
  have hZ_nn : 0 ≤ Z_lam lam := Z_lam_nonneg hlam0
  set M_w : ℝ := 11 + Z_lam lam
  have hMw1 : 1 ≤ M_w := by dsimp only [M_w]; linarith only [hZ_nn]
  have hMw_le : M_w ≤ 12 * C₂ := by dsimp only [M_w]; linarith only [hZ_le, hC2_ge1]
  set S_var : ℝ := 64 + 30 * (10 + 2 * Z_lam lam) ^ 2
  have hSvar0 : 0 ≤ S_var := by dsimp only [S_var]; positivity
  have hSvar_le : S_var ≤ 4384 * C₂ ^ 2 := by
    dsimp only [S_var]
    have h1 : 10 + 2 * Z_lam lam ≤ 12 * C₂ := by linarith only [hZ_le, hC2_ge1]
    have h2 : (10 + 2 * Z_lam lam) ^ 2 ≤ (12 * C₂) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hZ_nn]) h1 2
    nlinarith only [h2, hC2_ge1]
  set r : ℝ := 1 + 1 / (4 * C₂)
  set ε : ℝ := 1 / (4 * C₂)
  have hr_sub : r - 1 = 1 / (4 * C₂) := by dsimp only [r]; ring
  have hε0 : 0 < ε := div_pos zero_lt_one (by linarith only [hC2_ge1])
  have hε4 : ε ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hC2_ge1])
  have hr1 : 1 < r := by linarith only [hr_sub, hε0]
  have hr2 : r ≤ 2 := by linarith only [hr_sub, hε4]
  set A_step : ℝ := 9 * Real.sqrt C₂ * Real.exp (k * C₂ + (3 / 2) * k + 4)
  have hA1 : 1 ≤ A_step := by
    dsimp only [A_step]
    have h1 : (1 : ℝ) ≤ 9 * Real.sqrt C₂ := by nlinarith [Real.one_le_sqrt.mpr hC2_ge1]
    have h2 : (1 : ℝ) ≤ Real.exp (k * C₂ + (3 / 2) * k + 4) := Real.one_le_exp (by nlinarith only [hk0, hC2_ge1])
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hA_step : 2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤
      Real.exp (-2 * (k * C₂ * r + 2) / (1 - 2 * ε)) := by
    have hnum : 2 * M_w ^ 2 * (r - 1) ≤ 72 * C₂ := by
      rw [hr_sub]
      have hM2 : M_w ^ 2 ≤ (12 * C₂) ^ 2 := pow_le_pow_left₀ (by linarith only [hMw1]) hMw_le 2
      have h1 : 2 * M_w ^ 2 * (1 / (4 * C₂)) ≤ 2 * (12 * C₂) ^ 2 * (1 / (4 * C₂)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hM2]) (by positivity)
      have h2 : 2 * (12 * C₂) ^ 2 * (1 / (4 * C₂)) = 72 * C₂ := by
        field_simp [(show C₂ ≠ 0 by linarith only [hC2_ge1])]; ring
      linarith only [h1, h2]
    have hA2 : A_step ^ 2 = 81 * C₂ * Real.exp (2 * k * C₂ + 3 * k + 8) := by
      dsimp only [A_step]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hC2_ge1]), ← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (k * C₂ + (3 / 2) * k + 4) = 2 * k * C₂ + 3 * k + 8 := by push_cast; ring
      rw [this]; ring
    have hexp_le : (k * C₂ * r + 2) / (1 - 2 * ε) ≤ k * C₂ + (3 / 2) * k + 4 := by
      have hden_pos : 0 < 1 - 2 * ε := by linarith only [hε4]
      rw [div_le_iff₀ hden_pos]
      have h1 : k * C₂ * r = k * C₂ + k / 4 := by
        dsimp only [r]; field_simp [(show C₂ ≠ 0 by linarith only [hC2_ge1])]
      have h2 : 2 * ε * (k * C₂) = k / 2 := by
        dsimp only [ε]; field_simp [(show C₂ ≠ 0 by linarith only [hC2_ge1])]; ring
      have h3 : (1 - 2 * ε) * (k * C₂ + (3 / 2) * k + 4) =
          k * C₂ + k + 4 - (3 / 2) * k * (2 * ε) - 4 * (2 * ε) := by
        linarith only [h2]
      have h4 : (3 / 2) * k * (2 * ε) ≤ (3 / 4) * k := by nlinarith only [hε4, hk0]
      have h5 : 4 * (2 * ε) ≤ 2 := by linarith only [hε4]
      linarith only [h1, h3, h4, h5]
    have hdiv_le : 2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-(2 * k * C₂ + 3 * k + 8)) := by
      rw [hA2]
      calc 2 * M_w ^ 2 * (r - 1) / (81 * C₂ * Real.exp (2 * k * C₂ + 3 * k + 8))
          ≤ (72 * C₂) / (81 * C₂ * Real.exp (2 * k * C₂ + 3 * k + 8)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (81 * C₂) / (81 * C₂ * Real.exp (2 * k * C₂ + 3 * k + 8)) :=
            div_le_div_of_nonneg_right (by linarith only [hC2_ge1]) (by positivity)
        _ = (Real.exp (2 * k * C₂ + 3 * k + 8))⁻¹ := by
            field_simp [(show C₂ ≠ 0 by linarith only [hC2_ge1]), (Real.exp_pos _).ne']
        _ = Real.exp (-(2 * k * C₂ + 3 * k + 8)) := (Real.exp_neg _).symm
    exact hdiv_le.trans (Real.exp_le_exp.mpr (by
      have hrew : -2 * (k * C₂ * r + 2) / (1 - 2 * ε) = -2 * ((k * C₂ * r + 2) / (1 - 2 * ε)) := by ring
      rw [hrew]; linarith only [hexp_le]))
  set β_hi : ℝ := (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) ^ 2
  have hβhi0 : 0 < β_hi := sq_pos_of_pos (div_pos (mul_pos hε0 (by linarith only [hr1])) (by positivity))
  have hβhi_inv : β_hi⁻¹ = (110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5 * Real.exp (2 * k * C₂ + 3 * k + 8) := by
    dsimp only [β_hi, A_step]
    rw [hr_sub]; dsimp only [ε]
    rw [← inv_pow, inv_div, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by linarith only [hC2_ge1]), ← Real.exp_nat_mul]
    have he2 : ((2 : ℕ) : ℝ) * (k * C₂ + (3 / 2) * k + 4) = 2 * k * C₂ + 3 * k + 8 := by push_cast; ring
    rw [he2]
    field_simp [(show C₂ ≠ 0 by linarith only [hC2_ge1])]
    ring
  have hβhi_le_sq : β_hi ≤ 1 / (64 * C₂ ^ 2) := by
    have h1 : 64 * C₂ ^ 2 ≤ β_hi⁻¹ := by
      rw [hβhi_inv]
      have hC2_25 : C₂ ^ 2 ≤ C₂ ^ 5 := pow_le_pow_right₀ hC2_ge1 (by norm_num)
      have hK_big : (64 : ℝ) ≤ (110592 * (2 * k + 1)) ^ 2 := by nlinarith only [hk0]
      have he_ge1 : 1 ≤ Real.exp (2 * k * C₂ + 3 * k + 8) := Real.one_le_exp (by nlinarith only [hk0, hC2_ge1])
      calc 64 * C₂ ^ 2 ≤ (110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5 :=
            mul_le_mul hK_big hC2_25 (sq_nonneg _) (by positivity)
        _ ≤ (110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5 * Real.exp (2 * k * C₂ + 3 * k + 8) :=
            le_mul_of_one_le_right (by positivity) he_ge1
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hβhi0.le
    rw [mul_inv_cancel₀ hβhi0.ne'] at this; linarith only [this]
  have hβhi_eps : β_hi ≤ ε / 16 := by
    have h1 : 1 / (64 * C₂ ^ 2) ≤ 1 / (64 * C₂) :=
      div_le_div_of_nonneg_left zero_le_one (by linarith only [hC2_ge1]) (by nlinarith only [hC2_ge1])
    have h2 : ε / 16 = 1 / (64 * C₂) := by dsimp only [ε]; ring
    linarith only [hβhi_le_sq, h1, h2]
  have hβhi_r : β_hi ≤ (r - 1) ^ 2 / 4 := by
    have h1 : (r - 1) ^ 2 / 4 = 1 / (64 * C₂ ^ 2) := by rw [hr_sub]; ring
    linarith only [hβhi_le_sq, h1]
  have hβhi1 : β_hi ≤ 1 / 2 := hβhi_eps.trans (by linarith only [hε4])
  have hElen1 : 96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_hi ≤ ε / 8 := by
    have hsq : Real.sqrt β_hi = ε * (r - 1) / (768 * (2 * k + 1) * A_step) :=
      Real.sqrt_sq (div_nonneg (mul_nonneg hε0.le (by linarith only [hr1])) (by positivity))
    rw [hsq]
    field_simp [(show r - 1 ≠ 0 by linarith only [hr1]), (show 2 * k + 1 ≠ 0 by linarith only [hk0]),
      (show A_step ≠ 0 by linarith only [hA1])]
    ring_nf; linarith only [hε0]
  have hkeff : 4 * k * M_w * β_hi ≤ 1 := by
    have h1 : 4 * k * M_w ≤ β_hi⁻¹ := by
      rw [hβhi_inv]
      have hC2_15 : C₂ ≤ C₂ ^ 5 := by simpa using pow_le_pow_right₀ hC2_ge1 (show 1 ≤ 5 by norm_num)
      have hK_big : 48 * k ≤ (110592 * (2 * k + 1)) ^ 2 := by nlinarith only [hk0]
      have he_ge1 : 1 ≤ Real.exp (2 * k * C₂ + 3 * k + 8) := Real.one_le_exp (by nlinarith only [hk0, hC2_ge1])
      calc 4 * k * M_w ≤ (48 * k) * C₂ := by nlinarith only [hk0, hMw_le]
        _ ≤ (110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5 := mul_le_mul hK_big hC2_15 (by linarith only [hC2_ge1]) (by positivity)
        _ ≤ (110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5 * Real.exp (2 * k * C₂ + 3 * k + 8) :=
            le_mul_of_one_le_right (by positivity) he_ge1
    have := mul_le_mul_of_nonneg_right h1 hβhi0.le
    rw [inv_mul_cancel₀ hβhi0.ne'] at this; exact this
  have hB1_le : 1 ≤ lam / (2 * Real.pi * β_hi) := by
    rw [one_le_div (by positivity)]
    have h2pi_lam : 2 * Real.pi / lam ≤ 2 * C₁ := by
      rw [div_le_iff₀ hlam0]
      have hmul := mul_le_mul_of_nonneg_left hlam_ge (show 0 ≤ 2 * C₁ by positivity)
      have hrew : 2 * C₁ * (Real.pi / C₁) = 2 * Real.pi := by field_simp [hC₁0.ne']
      linarith only [hmul, hrew]
    have hC1_exp : C₁ / (2 * Real.pi) ≤ Real.exp (2 * k * C₂) := by
      have hlo := (c2_opt_log_compression_bounds hC₁0).1
      have h1 : 1 + C₁ / (2 * Real.pi) ≤ Real.exp C₂ := by
        rw [← Real.exp_log (show 0 < 1 + C₁ / (2 * Real.pi) by positivity)]
        exact Real.exp_le_exp.mpr hlo.le
      have h2 : Real.exp C₂ ≤ Real.exp (2 * k * C₂) := Real.exp_le_exp.mpr (by nlinarith only [hk, hC2_ge1])
      linarith only [h1, h2]
    have h2pi_le_inv : 2 * Real.pi / lam ≤ β_hi⁻¹ := by
      rw [hβhi_inv]
      have hC2_5 : (1 : ℝ) ≤ C₂ ^ 5 := one_le_pow₀ hC2_ge1
      have hK_big : 4 * Real.pi ≤ (110592 * (2 * k + 1)) ^ 2 := by nlinarith only [hk0, Real.pi_lt_four]
      have hexp_s : Real.exp (2 * k * C₂) ≤ Real.exp (2 * k * C₂ + 3 * k + 8) :=
        Real.exp_le_exp.mpr (by linarith only [hk0])
      calc 2 * Real.pi / lam ≤ 2 * C₁ := h2pi_lam
        _ = (4 * Real.pi) * (C₁ / (2 * Real.pi)) := by field_simp [Real.pi_pos.ne']; ring
        _ ≤ ((110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5) * Real.exp (2 * k * C₂ + 3 * k + 8) :=
            mul_le_mul (by nlinarith only [hK_big, hC2_5]) (hC1_exp.trans hexp_s) (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right h2pi_le_inv (mul_pos hlam0 hβhi0).le
    have hl : 2 * Real.pi / lam * (lam * β_hi) = 2 * Real.pi * β_hi := by field_simp [hlam0.ne']
    have hr : β_hi⁻¹ * (lam * β_hi) = lam := by field_simp [hβhi0.ne']
    linarith only [hmul, hl, hr]
  obtain ⟨T₀, hT₀, hbound⟩ := hdis hRH hk0 hC₀ hC₁0.le le_rfl hC2_ge1 hβhi0 (by linarith only [hβhi1])
    hr1 hr2 hA1 hMw1 hlam0 hlam1 hε0 hε4 hSvar0 hβhi_eps hβhi_r hA_step hElen1 hkeff
    (fun _ _ hle hu0 hu1 => abs_w_lambda_le_uniform hlam0 hle hu0 hu1)
    (fun hT hβ hx2 => prime_sum_c_prime_sq_le_of_uniform hT hlam0 hβ hx2)
  obtain ⟨T₁, hT₁, hL2_le⟩ := exists_T_L2sq_div_LT_le hβhi0
  refine ⟨max T₀ T₁, le_trans hTbfm (le_trans hT₀ (le_max_left _ _)), fun T hT => ?_⟩
  have hJ := (hbound T (le_trans (le_max_left _ _) hT) 1 β_hi le_rfl
    (hL2_le T (le_trans (le_max_right _ _) hT)) le_rfl hB1_le).2
  rw [B_Whit_one_eq_B_L] at hJ
  have hT1000 : 1000 ≤ T := le_trans (le_trans hTbfm hT₀) (le_trans (le_max_left _ _) hT)
  have hTpos : 0 < T := by linarith only [hT1000]
  have hLT : 0 < L_T T := L_T_pos (by linarith [hT1000, Real.pi_lt_four])
  have h2β_le1 : (2 * β_hi) ^ (k ^ 2) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by linarith only [hβhi1]) (sq_nonneg k)
  -- Bound the entire exponent by `A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 8`
  have hlogC1_ge1 : (1 : ℝ) ≤ Real.log C₁ := le_trans hC2_ge1 hC2_le_log
  have hC1_2k_ge1 : (1 : ℝ) ≤ C₁ ^ (2 * k) := Real.one_le_rpow (by linarith only [hC₁]) (by positivity)
  have hexp_2kC2 : Real.exp (2 * k * C₂) ≤ C₁ ^ (2 * k) := by
    rw [Real.rpow_def_of_pos hC₁0, mul_comm (Real.log C₁)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC2_le_log (by positivity))
  have hC2_6 : C₂ ^ 6 ≤ (Real.log C₁) ^ 8 :=
    (pow_le_pow_left₀ (by linarith only [hC2_ge1]) hC2_le_log 6).trans (pow_le_pow_right₀ hlogC1_ge1 (by norm_num))
  have hC2_2 : C₂ ^ 2 ≤ (Real.log C₁) ^ 8 :=
    (pow_le_pow_left₀ (by linarith only [hC2_ge1]) hC2_le_log 2).trans (pow_le_pow_right₀ hlogC1_ge1 (by norm_num))
  have hlog8_ge1 : (1 : ℝ) ≤ (Real.log C₁) ^ 8 := one_le_pow₀ hlogC1_ge1
  have hterm1 : 2 * k * (C₂ / β_hi) ≤
      2 * k * (110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by
    have heq : 2 * k * (C₂ / β_hi) =
        (2 * k * (110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8)) * (Real.exp (2 * k * C₂) * C₂ ^ 6) := by
      have hexp_sp : Real.exp (2 * k * C₂ + 3 * k + 8) = Real.exp (2 * k * C₂) * Real.exp (3 * k + 8) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [div_eq_mul_inv, hβhi_inv, hexp_sp]; ring
    rw [heq]
    calc (2 * k * (110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8)) * (Real.exp (2 * k * C₂) * C₂ ^ 6)
        ≤ (2 * k * (110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8)) * (C₁ ^ (2 * k) * (Real.log C₁) ^ 8) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hexp_2kC2 hC2_6 (pow_nonneg (by linarith only [hC2_ge1]) 6) (by positivity)) (by positivity)
      _ = _ := by ring
  have hterm2 : 2 * k * (6 * Z_lam lam + C_P) ≤ 2 * k * (6 + C_P) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by
    have h1 : 6 * Z_lam lam + C_P ≤ (6 + C_P) * (Real.log C₁) ^ 8 := by
      have : C₂ ≤ (Real.log C₁) ^ 8 := hC2_le_log.trans (by simpa using pow_le_pow_right₀ hlogC1_ge1 (show 1 ≤ 8 by norm_num))
      nlinarith only [hZ_le, this, hlog8_ge1, hCP]
    have h2 : 2 * k * ((6 + C_P) * (Real.log C₁) ^ 8) ≤ 2 * k * (6 + C_P) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by
      have hnn : 0 ≤ 2 * k * (6 + C_P) * (Real.log C₁) ^ 8 := by positivity
      calc 2 * k * ((6 + C_P) * (Real.log C₁) ^ 8) = (2 * k * (6 + C_P) * (Real.log C₁) ^ 8) * 1 := by ring
        _ ≤ (2 * k * (6 + C_P) * (Real.log C₁) ^ 8) * C₁ ^ (2 * k) := mul_le_mul_of_nonneg_left hC1_2k_ge1 hnn
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  have hterm3 : k ^ 2 * S_var ≤ 4384 * k ^ 2 * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by
    have h1 : k ^ 2 * S_var ≤ 4384 * k ^ 2 * (Real.log C₁) ^ 8 := by
      nlinarith only [hSvar_le, hC2_2, sq_nonneg k]
    have hnn : 0 ≤ 4384 * k ^ 2 * (Real.log C₁) ^ 8 := by positivity
    calc k ^ 2 * S_var ≤ (4384 * k ^ 2 * (Real.log C₁) ^ 8) * 1 := by linarith only [h1]
      _ ≤ (4384 * k ^ 2 * (Real.log C₁) ^ 8) * C₁ ^ (2 * k) := mul_le_mul_of_nonneg_left hC1_2k_ge1 hnn
      _ = _ := by ring
  have hexp_tot : Real.exp (2 * k * (C₂ / β_hi + (6 * Z_lam lam + C_P)) + k ^ 2 * S_var) ≤
      Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) := by
    apply Real.exp_le_exp.mpr
    have hsum : A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 =
        2 * k * (110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 +
        2 * k * (6 + C_P) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 +
        4384 * k ^ 2 * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by dsimp only [A_big]; ring
    linarith only [hterm1, hterm2, hterm3, hsum]
  have hJ_rew : (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
        (15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
          Real.exp (2 * k * (C₂ / β_hi + (6 * Z_lam lam + C_P)) + k ^ 2 * S_var) *
          (2 * β_hi) ^ (k ^ 2)) * T * (L_T T) ^ ((k - 1) ^ 2) =
      (K₀_raw * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2)) *
        (Real.exp (2 * k * (C₂ / β_hi + (6 * Z_lam lam + C_P)) + k ^ 2 * S_var) * (2 * β_hi) ^ (k ^ 2)) := by
    dsimp only [K₀_raw]; ring
  have hprod_le : Real.exp (2 * k * (C₂ / β_hi + (6 * Z_lam lam + C_P)) + k ^ 2 * S_var) * (2 * β_hi) ^ (k ^ 2) ≤
      Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) :=
    (mul_le_of_le_one_right (Real.exp_pos _).le h2β_le1).trans hexp_tot
  have hpre_nn : 0 ≤ K₀_raw * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) := by positivity
  calc J_neg_subset k T (B_L T C₀ C₁)
      ≤ _ := hJ
    _ = (K₀_raw * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2)) *
          (Real.exp (2 * k * (C₂ / β_hi + (6 * Z_lam lam + C_P)) + k ^ 2 * S_var) * (2 * β_hi) ^ (k ^ 2)) := hJ_rew
    _ ≤ (K₀_raw * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2)) *
          Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) :=
        mul_le_mul_of_nonneg_left hprod_le hpre_nn
    _ = K₀_raw * C₀ ^ k * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) * T * (L_T T) ^ ((k - 1) ^ 2) := by ring

/-- **Theorem 1(b), Form 1 (`companion-result` Thm. 1(3), all `C₁ > 1` with `K₀, A_Har` outside `C₁`):**
For ALL `k ≥ 1/2` and `C₀ ≥ 1`, there exist `K₀, A_Har > 0` (independent of `C₁`) such that for
EVERY `C₁ > 1`, `J_neg_subset k T (B_L T C₀ C₁) ≤ K₀ * C₀ ^ k * exp(A_Har * C₁^{2k} (log C₁)^8) * T * (L_T T)^{(k-1)²}`. -/
theorem f153_opt_lambda_poly_tail2_bound_gt_one {k C₀ : ℝ} (hRH : RiemannHypothesis)
    (hk : (1 / 2 : ℝ) ≤ k) (hC₀ : 1 ≤ C₀) :
    ∃ K₀ A_Har : ℝ, 0 < K₀ ∧ 0 < A_Har ∧
      ∀ C₁ : ℝ, 1 < C₁ →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset k T (B_L T C₀ C₁) ≤
            K₀ * C₀ ^ k * Real.exp (A_Har * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) *
              T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨K₀_raw, A_big, hK0, hAbig, hlarge⟩ := f153_opt_lambda_large_C1 hRH hk hC₀
  set K₀ : ℝ := K₀_raw * Real.exp (A_big * (16 : ℝ) ^ (2 * k) * (Real.log 16) ^ 8)
  have hK0_pos : 0 < K₀ := mul_pos hK0 (Real.exp_pos _)
  have hKraw_le : K₀_raw ≤ K₀ :=
    le_mul_of_one_le_right hK0.le (Real.one_le_exp (by positivity))
  refine ⟨K₀, A_big, hK0_pos, hAbig, fun C₁ hC₁ => ?_⟩
  by_cases h16 : 16 ≤ C₁
  · obtain ⟨T₀, hT₀, hbd⟩ := hlarge C₁ h16
    refine ⟨T₀, hT₀, fun T hT => (hbd T hT).trans ?_⟩
    have hTpos : 0 < T := by linarith only [hT₀, hT]
    have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have hfac_nn : 0 ≤ C₀ ^ k * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) * T * (L_T T) ^ ((k - 1) ^ 2) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right hKraw_le hfac_nn
    linarith only [hmul]
  · push Not at h16
    obtain ⟨T₀, hT₀, hbd16⟩ := hlarge 16 le_rfl
    refine ⟨T₀, hT₀, fun T hT => (J_neg_B_L_mono_C1 h16.le).trans ((hbd16 T hT).trans ?_)⟩
    have hTpos : 0 < T := by linarith only [hT₀, hT]
    have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have he1 : 1 ≤ Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hAbig.le (Real.rpow_nonneg (by linarith only [hC₁]) _))
        (pow_nonneg (Real.log_nonneg hC₁.le) 8))
    have hpre_nn : 0 ≤ K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) := by positivity
    have hmul := le_mul_of_one_le_right hpre_nn he1
    have hrew : K₀_raw * C₀ ^ k * Real.exp (A_big * (16 : ℝ) ^ (2 * k) * (Real.log 16) ^ 8) * T * (L_T T) ^ ((k - 1) ^ 2) =
        K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) := by dsimp only [K₀]; ring
    linarith only [hmul, hrew]

/-- **Theorem 1(b), Form 2 (`companion-result` Thm. 1(3), all `C₁ ≥ 2` with pure `exp(A_Har * C₁^{2k} (log C₁)^8)`):**
Absorbs `K₀` into `A_Har` using `C₁^{2k} (log C₁)^8 ≥ 2 (log 2)^8 > 0` for all `C₁ ≥ 2`. -/
theorem f153_opt_lambda_poly_tail2_bound {k C₀ : ℝ} (hRH : RiemannHypothesis)
    (hk : (1 / 2 : ℝ) ≤ k) (hC₀ : 1 ≤ C₀) :
    ∃ A_Har : ℝ, 0 < A_Har ∧
      ∀ C₁ : ℝ, 2 ≤ C₁ →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset k T (B_L T C₀ C₁) ≤
            C₀ ^ k * Real.exp (A_Har * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) *
              T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨K₀, A₀, hK₀, hA₀, hgt1⟩ := f153_opt_lambda_poly_tail2_bound_gt_one hRH hk hC₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set δ₂ : ℝ := 2 * (Real.log 2) ^ 8
  have hδ₂ : 0 < δ₂ := mul_pos zero_lt_two (pow_pos hlog2_pos 8)
  set A_Har : ℝ := A₀ + max 0 (Real.log K₀) / δ₂
  have hAHar : 0 < A_Har := by dsimp only [A_Har]; linarith [div_nonneg (le_max_left 0 (Real.log K₀)) hδ₂.le]
  refine ⟨A_Har, hAHar, fun C₁ hC₁ => ?_⟩
  obtain ⟨T₀, hT₀, hbd⟩ := hgt1 C₁ (by linarith only [hC₁])
  refine ⟨T₀, hT₀, fun T hT => (hbd T hT).trans ?_⟩
  have hTpos : 0 < T := by linarith only [hT₀, hT]
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hC1_2k : (2 : ℝ) ≤ C₁ ^ (2 * k) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (2 * k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hk])
      _ ≤ C₁ ^ (2 * k) := Real.rpow_le_rpow (by norm_num) hC₁ (by linarith only [hk])
  have hlog8 : (Real.log 2) ^ 8 ≤ (Real.log C₁) ^ 8 :=
    pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log zero_lt_two hC₁) 8
  have hprod_ge : δ₂ ≤ C₁ ^ (2 * k) * (Real.log C₁) ^ 8 :=
    mul_le_mul hC1_2k hlog8 (pow_nonneg hlog2_pos.le 8) (by positivity)
  have hK0_exp : K₀ ≤ Real.exp ((max 0 (Real.log K₀) / δ₂) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) := by
    calc K₀ = Real.exp (Real.log K₀) := (Real.exp_log hK₀).symm
      _ ≤ Real.exp ((max 0 (Real.log K₀) / δ₂) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) := by
          apply Real.exp_le_exp.mpr
          calc Real.log K₀ ≤ max 0 (Real.log K₀) := le_max_right _ _
            _ = (max 0 (Real.log K₀) / δ₂) * δ₂ := (div_mul_cancel₀ _ hδ₂.ne').symm
            _ ≤ (max 0 (Real.log K₀) / δ₂) * (C₁ ^ (2 * k) * (Real.log C₁) ^ 8) :=
                mul_le_mul_of_nonneg_left hprod_ge (div_nonneg (le_max_left _ _) hδ₂.le)
            _ = _ := by ring
  have hcomb : K₀ * Real.exp (A₀ * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) ≤
      Real.exp (A_Har * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) := by
    calc K₀ * Real.exp (A₀ * C₁ ^ (2 * k) * (Real.log C₁) ^ 8)
        ≤ Real.exp ((max 0 (Real.log K₀) / δ₂) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) *
            Real.exp (A₀ * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) :=
          mul_le_mul_of_nonneg_right hK0_exp (Real.exp_pos _).le
      _ = Real.exp (A_Har * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) := by
          rw [← Real.exp_add]; congr 1; dsimp only [A_Har]; ring
  have hfac_nn : 0 ≤ C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcomb hfac_nn
  linarith only [hmul]

/-- **Theorem 1(b), Form 3 (`companion-result` Thm. 1(3), all `C₁ ≥ 0` with `(C₁ + 2)^{2k} (log(C₁ + 2))^8`):**
Direct `C₁ ≥ 0` lift via `B_L T C₀ C₁ ⊆ B_L T C₀ (C₁ + 2)` and Form 2. -/
theorem f153_opt_lambda_poly_tail2_bound_nonneg {k C₀ : ℝ} (hRH : RiemannHypothesis)
    (hk : (1 / 2 : ℝ) ≤ k) (hC₀ : 1 ≤ C₀) :
    ∃ A_Har : ℝ, 0 < A_Har ∧
      ∀ C₁ : ℝ, 0 ≤ C₁ →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset k T (B_L T C₀ C₁) ≤
            C₀ ^ k * Real.exp (A_Har * (C₁ + 2) ^ (2 * k) * (Real.log (C₁ + 2)) ^ 8) *
              T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨A_Har, hAHar, h2⟩ := f153_opt_lambda_poly_tail2_bound hRH hk hC₀
  refine ⟨A_Har, hAHar, fun C₁ hC₁ => ?_⟩
  obtain ⟨T₀, hT₀, hbd⟩ := h2 (C₁ + 2) (by linarith only [hC₁])
  exact ⟨T₀, hT₀, fun T hT => (J_neg_B_L_mono_C1 (by linarith : C₁ ≤ C₁ + 2)).trans (hbd T hT)⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `B_L T C₀ C₁` monotonicity in `C₁` and `f153_opt_lambda_poly_tail2_bound`
instantiation at `k = 1, C₀ = 200` under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    J_neg_subset 1 1000 (B_L 1000 200 2) ≤ J_neg_subset 1 1000 (B_L 1000 200 10) ∧
    (∃ A_Har : ℝ, 0 < A_Har ∧
      ∀ C₁ : ℝ, 2 ≤ C₁ →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset 1 T (B_L T 200 C₁) ≤
            (200 : ℝ) ^ (1 : ℝ) * Real.exp (A_Har * C₁ ^ (2 * (1 : ℝ)) * (Real.log C₁) ^ 8) *
              T * (L_T T) ^ (((1 : ℝ) - 1) ^ 2)) :=
  ⟨J_neg_B_L_mono_C1 (by norm_num),
   f153_opt_lambda_poly_tail2_bound (k := 1) (C₀ := 200) hRH (by norm_num) (by norm_num)⟩

end MultiscaleBulk.OptLambda
