/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperDischarge

/-!
# Paper B2-5 Wave 2A — Stopped Harper on `B_Whit` / Linear Whitney-Jump Wall (`WhitneyJumpHarper`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) formalization of
`companion-result` Theorem 2 (Stopped Harper at `β_K = λ_unit / (2π B_*)` on `B_Whit(C₀, C₁^base, B_*)`):

1. `C2Lin_div_beta_whit_eq`: exact golden-ratio cancellation identity
   `C2OptLam C₁_base lamUnit / (lamUnit / (2π B_*)) = (C₁_base + π) * B_*`.
2. `f153_whitney_jump_linear_bound_uniform_T0`: stronger `T₀`-uniform-outside-`B_*` theorem
   holding for ALL `k > 0`, `C₀ ≥ 1`, `C₁_base ≥ 0` with `c₀ = lamUnit / (2π) > 0`, `B_crit > 0`,
   `K₀ > 0`, `T₀ ≥ 1000` (all strictly independent of `B_*`):
   for all `T ≥ T₀` and all `B_* ∈ [B_crit, c₀ L_T(T) / L_2(T)²]`,
   `J_neg_subset k T (B_Whit T C₀ C₁_base B_*) ≤ K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_* ^ (-(k ^ 2)) * exp (2 k (C₁_base + π) B_*)`.
3. `f153_whitney_jump_M_hor_bound_uniform_T0`: matching `T₀`-uniform horizontal shifted moment bound
   on `M_hor_subset k T (alpha0 T) (B_Whit T C₀ C₁_base B_*)`.
4. `f153_whitney_jump_linear_bound`: per-`B_*` asymptotic corollary matching `companion-result` Thm. 2.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset
open MultiscaleBulk.Bulk
open MultiscaleBulk.BulkCore
open MultiscaleBulk.OptHarper
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC (Z_lam)

namespace MultiscaleBulk.OptLambda

noncomputable section

/-! ## 1. Exact Stopped-Shift Cancellation Identities -/

/-- Exact golden-ratio cancellation at `β_K = lamUnit / (2π B_*)`:
`C2OptLam C₁_base lamUnit / (lamUnit / (2π B_*)) = (C₁_base + π) * B_*`. -/
lemma C2Lin_div_beta_whit_eq (C₁_base B_star : ℝ) :
    C2OptLam C₁_base lamUnit / (lamUnit / (2 * Real.pi * B_star)) =
      (C₁_base + Real.pi) * B_star := by
  rw [C2OptLam_golden_eq_C2Lin]
  unfold C2Lin lamUnit
  have hlog_ne : Real.log MultiscaleBulk.BulkCore.goldenRatio ≠ 0 :=
    MultiscaleBulk.BulkCore.log_goldenRatio_pos.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  by_cases hB : B_star = 0
  · simp [hB]
  · field_simp [hlog_ne, hpi_ne, hB]
    ring

/-- Exact `B_*^{-(k²)}` scaling of `(2 * β_K)^{k²}` at `β_K = lamUnit / (2π B_*)`. -/
lemma two_mul_beta_whit_rpow_eq {k B_star : ℝ} (hB : 0 < B_star) :
    (2 * (lamUnit / (2 * Real.pi * B_star))) ^ (k ^ 2) =
      (lamUnit / Real.pi) ^ (k ^ 2) * B_star ^ (-(k ^ 2)) := by
  have h1 : 2 * (lamUnit / (2 * Real.pi * B_star)) = (lamUnit / Real.pi) * B_star⁻¹ := by
    field_simp [Real.pi_pos.ne', hB.ne']
  rw [h1, Real.mul_rpow (div_nonneg lamUnit_pos.le Real.pi_pos.le) (inv_nonneg.mpr hB.le),
    Real.inv_rpow hB.le, ← Real.rpow_neg hB.le]

/-! ## 2. Master `T₀`-Uniform Stopped Harper Theorems on `B_Whit` -/

/-- **Combined `T₀`-Uniform Stopped Harper on `B_Whit(C₀, C₁^base, B_*)` (`companion-result` Thm. 2):**
Under `RiemannHypothesis`, for ALL `k > 0`, `C₀ ≥ 1`, `C₁_base ≥ 0`, there exist `c₀ > 0`,
`B_crit ≥ 1`, `K₀ > 0`, and `T₀ ≥ 1000` (all strictly independent of `B_*`) such that for ALL
`T ≥ T₀` and ALL `B_*` with `B_crit ≤ B_* ≤ c₀ * L_T T / (L_2 T)²`, BOTH the horizontal moment
`M_hor_subset` and the negative moment `J_neg_subset` satisfy the exact linear Whitney-jump bound
with factor `B_* ^ (-(k ^ 2)) * exp (2 k (C₁_base + π) B_*)`. -/
theorem f153_whitney_jump_combined_uniform_T0 {k C₀ C₁_base : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁_base) :
    ∃ c₀ B_crit K₀ T₀ : ℝ, 0 < c₀ ∧ 1 ≤ B_crit ∧ 0 < K₀ ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ B_star : ℝ, B_crit ≤ B_star →
        B_star ≤ c₀ * L_T T / (L_2 T) ^ 2 →
        M_hor_subset k T (alpha0 T) (B_Whit T C₀ C₁_base B_star) ≤
          K₀ * T * (L_T T) ^ (1 + k ^ 2) * B_star ^ (-(k ^ 2)) *
            Real.exp (2 * k * (C₁_base + Real.pi) * B_star) ∧
        J_neg_subset k T (B_Whit T C₀ C₁_base B_star) ≤
          K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_star ^ (-(k ^ 2)) *
            Real.exp (2 * k * (C₁_base + Real.pi) * B_star) := by
  obtain ⟨C_bfm, C_P, T_bfm, hCbfm, hCP, hTbfm, hdis⟩ := gen_harper_discharge_uniform_B_Whit
  set C₂_grid : ℝ := max 1 (C2Lin C₁_base)
  have hC2 : 1 ≤ C₂_grid := le_max_left _ _
  have hC2_le : C2OptLam C₁_base lamUnit ≤ C₂_grid := by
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
  obtain ⟨T₀, hT₀, hbound⟩ := hdis hRH hk hC₀ hC₁ hC2_le hC2 hβhi0 (by linarith only [hβhi_64])
    one_lt_two le_rfl hA1 le_rfl lamUnit_pos lamUnit_le_one (by norm_num) le_rfl (by norm_num)
    (by linarith only [hβhi_64]) (by linarith only [hβhi_64]) hA_step hElen1 hkeff
    (fun _ _ hle hu0 hu1 => abs_w_lambda_le_one_of_ge_lamUnit hle hu0 hu1)
    (fun hT hβ hx2 => prime_sum_c_prime_sq_le_of_M_w_one hT lamUnit_pos hβ hx2
      (fun _ _ hle hu0 hu1 => abs_w_lambda_le_one_of_ge_lamUnit hle hu0 hu1))
  set c₀ : ℝ := lamUnit / (2 * Real.pi)
  set B_crit : ℝ := lamUnit / (2 * Real.pi * β_hi)
  have hc₀_pos : 0 < c₀ := div_pos lamUnit_pos (by positivity)
  have hBcrit_ge1 : 1 ≤ B_crit := by
    dsimp only [B_crit]
    rw [one_le_div (by positivity)]
    have := (le_div_iff₀ (show 0 < 2 * Real.pi by positivity)).mp hβhi_lam
    linarith only [this]
  set K_base : ℝ := 15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
    Real.exp (2 * k * (6 * Z_lam lamUnit + C_P) + k ^ 2 * 64) * (lamUnit / Real.pi) ^ (k ^ 2)
  set K₀ : ℝ := max 1 ((2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k)) * K_base
  have hKbase_pos : 0 < K_base := by
    have hlam0 := lamUnit_pos
    positivity
  have hK₀_pos : 0 < K₀ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hKbase_pos
  refine ⟨c₀, B_crit, K₀, T₀, hc₀_pos, hBcrit_ge1, hK₀_pos, le_trans hTbfm hT₀,
    fun T hT B_star hB_ge hB_le => ?_⟩
  have hT1000 : 1000 ≤ T := le_trans (le_trans hTbfm hT₀) hT
  have hTpos : 0 < T := by linarith only [hT1000]
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2 : 0 < L_2 T := L_2_pos (by linarith only [hT1000])
  have hB1 : 1 ≤ B_star := le_trans hBcrit_ge1 hB_ge
  have hBpos : 0 < B_star := by linarith only [hB1]
  set β_K : ℝ := lamUnit / (2 * Real.pi * B_star)
  have hβK_lo : (L_2 T) ^ 2 / L_T T ≤ β_K := by
    dsimp only [β_K]
    rw [div_le_div_iff₀ hLT (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hB_le (sq_pos_of_pos hL2).le
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hL2).ne'] at hmul
    have hrew : 2 * Real.pi * (c₀ * L_T T) = lamUnit * L_T T := by
      dsimp only [c₀]; field_simp [Real.pi_pos.ne']
    have h2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [h2, hrew]
  have hβK_hi : β_K ≤ β_hi := by
    dsimp only [β_K]
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hB_ge (show 0 ≤ 2 * Real.pi * β_hi by positivity)
    have hrew : B_crit * (2 * Real.pi * β_hi) = lamUnit := by
      dsimp only [B_crit]; field_simp [Real.pi_pos.ne', hβhi0.ne']
    linarith only [hmul, hrew]
  have hB_eq : lamUnit / (2 * Real.pi * β_K) = B_star := by
    dsimp only [β_K]; field_simp [lamUnit_pos.ne', Real.pi_pos.ne', hBpos.ne']
  obtain ⟨hM, hJ⟩ := hbound T hT B_star β_K hB1 hβK_lo hβK_hi hB_eq.ge
  -- Rewrite `exp(...) * (2 * β_K)^{k²}` using exact cancellation identities
  have hexp_split : Real.exp (2 * k * (C2OptLam C₁_base lamUnit / β_K + (6 * Z_lam lamUnit + C_P)) + k ^ 2 * 64) =
      Real.exp (2 * k * (6 * Z_lam lamUnit + C_P) + k ^ 2 * 64) *
        Real.exp (2 * k * (C₁_base + Real.pi) * B_star) := by
    rw [← Real.exp_add]; congr 1
    dsimp only [β_K]; rw [C2Lin_div_beta_whit_eq C₁_base B_star]; ring
  have hrpow_eq : (2 * β_K) ^ (k ^ 2) = (lamUnit / Real.pi) ^ (k ^ 2) * B_star ^ (-(k ^ 2)) :=
    two_mul_beta_whit_rpow_eq hBpos
  rw [hexp_split, hrpow_eq] at hM hJ
  refine ⟨?_, ?_⟩
  · have hK_le : K_base ≤ K₀ := le_mul_of_one_le_left hKbase_pos.le (le_max_left _ _)
    have hrew : 15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
          (Real.exp (2 * k * (6 * Z_lam lamUnit + C_P) + k ^ 2 * 64) *
            Real.exp (2 * k * (C₁_base + Real.pi) * B_star)) *
          ((lamUnit / Real.pi) ^ (k ^ 2) * B_star ^ (-(k ^ 2))) * T * (L_T T) ^ (1 + k ^ 2) =
        K_base * (T * (L_T T) ^ (1 + k ^ 2) * B_star ^ (-(k ^ 2)) *
          Real.exp (2 * k * (C₁_base + Real.pi) * B_star)) := by
      dsimp only [K_base]; ring
    rw [hrew] at hM
    have hfac_nn : 0 ≤ T * (L_T T) ^ (1 + k ^ 2) * B_star ^ (-(k ^ 2)) *
        Real.exp (2 * k * (C₁_base + Real.pi) * B_star) := by positivity
    exact hM.trans ((mul_le_mul_of_nonneg_right hK_le hfac_nn).trans_eq (by ring))
  · have hK_le : (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * K_base ≤ K₀ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hKbase_pos.le
    have hrew : (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
          (15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
            (Real.exp (2 * k * (6 * Z_lam lamUnit + C_P) + k ^ 2 * 64) *
              Real.exp (2 * k * (C₁_base + Real.pi) * B_star)) *
            ((lamUnit / Real.pi) ^ (k ^ 2) * B_star ^ (-(k ^ 2)))) * T * (L_T T) ^ ((k - 1) ^ 2) =
        ((2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * K_base) *
          (C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_star ^ (-(k ^ 2)) *
            Real.exp (2 * k * (C₁_base + Real.pi) * B_star)) := by
      dsimp only [K_base]; ring
    rw [hrew] at hJ
    have hfac_nn : 0 ≤ C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_star ^ (-(k ^ 2)) *
        Real.exp (2 * k * (C₁_base + Real.pi) * B_star) := by positivity
    exact hJ.trans ((mul_le_mul_of_nonneg_right hK_le hfac_nn).trans_eq (by ring))

/-- **Headline `T₀`-Uniform Stopped Harper on `B_Whit` (`companion-result` Thm. 2, Negative Moment):**
Stronger `T₀`-uniform-outside-`B_*` version: `∃ c₀ B_crit K₀ T₀`, for ALL `T ≥ T₀` and ALL
`B_* ∈ [B_crit, c₀ L_T(T) / L_2(T)²]`,
`J_neg_subset k T (B_Whit T C₀ C₁_base B_*) ≤ K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_* ^ (-(k ^ 2)) * exp (2 k (C₁_base + π) B_*)`. -/
theorem f153_whitney_jump_linear_bound_uniform_T0 {k C₀ C₁_base : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁_base) :
    ∃ c₀ B_crit K₀ T₀ : ℝ, 0 < c₀ ∧ 0 < B_crit ∧ 0 < K₀ ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ B_star : ℝ, B_crit ≤ B_star →
        B_star ≤ c₀ * L_T T / (L_2 T) ^ 2 →
        J_neg_subset k T (B_Whit T C₀ C₁_base B_star) ≤
          K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_star ^ (-(k ^ 2)) *
            Real.exp (2 * k * (C₁_base + Real.pi) * B_star) := by
  obtain ⟨c₀, B_crit, K₀, T₀, hc₀, hB1, hK₀, hT₀, h⟩ :=
    f153_whitney_jump_combined_uniform_T0 hRH hk hC₀ hC₁
  exact ⟨c₀, B_crit, K₀, T₀, hc₀, by linarith only [hB1], hK₀, hT₀,
    fun T hT B_star hB1' hB2' => (h T hT B_star hB1' hB2').2⟩

/-- **Headline `T₀`-Uniform Stopped Harper on `B_Whit` (Horizontal Moment):**
`M_hor_subset k T (alpha0 T) (B_Whit T C₀ C₁_base B_*) ≤ K₀ * T * (L_T T) ^ (1 + k ^ 2) * B_* ^ (-(k ^ 2)) * exp (2 k (C₁_base + π) B_*)`. -/
theorem f153_whitney_jump_M_hor_bound_uniform_T0 {k C₀ C₁_base : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁_base) :
    ∃ c₀ B_crit K₀ T₀ : ℝ, 0 < c₀ ∧ 0 < B_crit ∧ 0 < K₀ ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ B_star : ℝ, B_crit ≤ B_star →
        B_star ≤ c₀ * L_T T / (L_2 T) ^ 2 →
        M_hor_subset k T (alpha0 T) (B_Whit T C₀ C₁_base B_star) ≤
          K₀ * T * (L_T T) ^ (1 + k ^ 2) * B_star ^ (-(k ^ 2)) *
            Real.exp (2 * k * (C₁_base + Real.pi) * B_star) := by
  obtain ⟨c₀, B_crit, K₀, T₀, hc₀, hB1, hK₀, hT₀, h⟩ :=
    f153_whitney_jump_combined_uniform_T0 hRH hk hC₀ hC₁
  exact ⟨c₀, B_crit, K₀, T₀, hc₀, by linarith only [hB1], hK₀, hT₀,
    fun T hT B_star hB1' hB2' => (h T hT B_star hB1' hB2').1⟩

/-- **Per-`B_*` Stopped Harper Corollary (`companion-result` Thm. 2):**
Immediate corollary of `f153_whitney_jump_linear_bound_uniform_T0` with `∀ B_* ≥ B_crit, ∃ T₀ ≥ 1000`. -/
theorem f153_whitney_jump_linear_bound {k C₀ C₁_base : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁_base) :
    ∃ c₀ B_crit K₀ : ℝ, 0 < c₀ ∧ 0 < B_crit ∧ 0 < K₀ ∧
      ∀ B_star : ℝ, B_crit ≤ B_star →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          B_star ≤ c₀ * L_T T / (L_2 T) ^ 2 →
          J_neg_subset k T (B_Whit T C₀ C₁_base B_star) ≤
            K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_star ^ (-(k ^ 2)) *
              Real.exp (2 * k * (C₁_base + Real.pi) * B_star) := by
  obtain ⟨c₀, B_crit, K₀, T₀, hc₀, hB, hK₀, hT₀, h⟩ :=
    f153_whitney_jump_linear_bound_uniform_T0 hRH hk hC₀ hC₁
  exact ⟨c₀, B_crit, K₀, hc₀, hB, hK₀, fun B_star hB' =>
    ⟨T₀, hT₀, fun T hT hB_hi => h T hT B_star hB' hB_hi⟩⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: exact cancellation `C2Lin 10 / β_K = (10 + π) * B_*` at `B_* = 5`,
exact `B_*^{-k²}` power at `k = 1`, and `f153_whitney_jump_linear_bound_uniform_T0` at `k = 1`. -/
example (hRH : RiemannHypothesis) :
    C2OptLam 10 lamUnit / (lamUnit / (2 * Real.pi * 5)) = (10 + Real.pi) * 5 ∧
    (2 * (lamUnit / (2 * Real.pi * 5))) ^ ((1 : ℝ) ^ 2) =
      (lamUnit / Real.pi) ^ ((1 : ℝ) ^ 2) * (5 : ℝ) ^ (-((1 : ℝ) ^ 2)) ∧
    (∃ c₀ B_crit K₀ T₀ : ℝ, 0 < c₀ ∧ 0 < B_crit ∧ 0 < K₀ ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ B_star : ℝ, B_crit ≤ B_star →
        B_star ≤ c₀ * L_T T / (L_2 T) ^ 2 →
        J_neg_subset 1 T (B_Whit T 200 10 B_star) ≤
          K₀ * (200 : ℝ) ^ (1 : ℝ) * T * (L_T T) ^ (((1 : ℝ) - 1) ^ 2) * B_star ^ (-((1 : ℝ) ^ 2)) *
            Real.exp (2 * 1 * (10 + Real.pi) * B_star)) :=
  ⟨C2Lin_div_beta_whit_eq 10 5,
   two_mul_beta_whit_rpow_eq (by norm_num),
   f153_whitney_jump_linear_bound_uniform_T0 (k := 1) (C₀ := 200) (C₁_base := 10)
     hRH zero_lt_one (by norm_num) (by norm_num)⟩

end MultiscaleBulk.OptLambda
