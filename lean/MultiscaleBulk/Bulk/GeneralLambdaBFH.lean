/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.HadamardBridge
import MicroWindow.SeamC.BFHLemma21Uniform
import MultiscaleBulk.BulkCore.CoreInequalities
import MultiscaleBulk.OptHarper.OptimalLambdaAndVariance

/-!
# Paper B2-5 Multi-Scale Bulk — General-`λ` `BFH` Lemma 2.1 Shift Bridges (`GeneralLambdaBFH`)

Combines `HadamardBridge.W_delta_shift_le_H_shift` with `F141SeamC.BFHLemma21Uniform`
(zero `lam_min` floor!) to prove the general-`λ` `BFH` Lemma 2.1 majorant on `B_L(C₀, C₁)`
and the stopped-shift Whitney-jump bulk `B_Whit(C₀, C₁^base, B_*)` under `RiemannHypothesis`:
1. `C2OptLam_eq_Z_lam` & `C2OptLam_golden_eq_C2Lin`: exact algebraic identities connecting
   `F153M2Tail2Harper.C2OptLam C₁ λ`, `F141SeamC.Z_lam λ`, and `MultiscaleBulk.BulkCore.C2Lin C₁`
   at `λ_unit = 2 log φ`.
2. `bfh_general_lambda_on_B_Whit` & `bfh_general_lambda_prime_sq_on_B_Whit`:
   for ANY `λ > 0`, `B_* ≥ 1`, and `ρ₀ ∈ B_Whit T C₀ C₁ B_*`, shifting `s₀ → s₁ = s₀ + 2π b / L_T`
   with `b = λ / (2π β) ∈ [B_*, b_max(T)]` gives
   `W_delta (alpha0 T) ρ₀.im ≤ -ccPrimeSum (T ^ β) (δ₁ * log (T ^ β)) ρ₀.im + C2OptLam C₁ λ / β + C`
   and its prime + prime-square split `(P_x + Q_sq_x).re + C2OptLam C₁ λ / β + 6 Z_lam λ + C'`.
3. Clean specializations:
   - `bfh_general_lambda_on_B_L`: full `B_L(C₀, C₁)` (`B_* = 1`);
   - `bfh_unit_golden_on_B_L`: unit golden-ratio `λ_unit = 2 log φ → C2Lin C₁`;
   - `bfh_opt_lambda_on_B_L`: optimal `λ_*(C₁) = log(1 + 2π / C₁) → C2Opt C₁`;
   - `bfh_unit_golden_on_B_Whit`: stopped-shift Whitney-jump `B_Whit` at `λ_unit = 2 log φ`
     (feeding `W2A` directly).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open MicroWindow.SeamC
open MultiscaleBulk.BulkCore
open MultiscaleBulk.OptHarper

namespace MultiscaleBulk.Bulk

noncomputable section

/-! ## 1. Exact Shift-Cost Identifications (`Z_lam`, `C2Lin`, `C2Opt`) -/

/-- Exact identification `C2OptLam C₁ λ = (C₁ / (2π)) λ + Z_lam λ` for `λ > 0`. -/
lemma C2OptLam_eq_Z_lam (C₁ : ℝ) {lam : ℝ} (_hlam : 0 < lam) :
    C2OptLam C₁ lam = (C₁ / (2 * Real.pi)) * lam + Z_lam lam := by
  unfold C2OptLam Z_lam
  rw [one_div, Real.log_inv]
  ring

/-- Unit golden-ratio parameter `λ_unit = 2 log φ`. -/
def lamUnit : ℝ := 2 * Real.log MultiscaleBulk.BulkCore.goldenRatio

lemma lamUnit_pos : 0 < lamUnit := by
  unfold lamUnit; linarith [log_goldenRatio_pos]

/-- Exact golden-ratio specialization: `C2OptLam C₁ (2 log φ) = C2Lin C₁ = (1 + C₁ / π) log φ`. -/
theorem C2OptLam_golden_eq_C2Lin (C₁ : ℝ) :
    C2OptLam C₁ lamUnit = C2Lin C₁ := by
  unfold C2OptLam lamUnit C2Lin
  have hφ_pos : 0 < MultiscaleBulk.BulkCore.goldenRatio :=
    lt_trans zero_lt_one MultiscaleBulk.BulkCore.one_lt_goldenRatio
  have hφ_sq : MultiscaleBulk.BulkCore.goldenRatio ^ 2 = MultiscaleBulk.BulkCore.goldenRatio + 1 := by
    unfold MultiscaleBulk.BulkCore.goldenRatio
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hexp : Real.exp (-(2 * Real.log MultiscaleBulk.BulkCore.goldenRatio)) =
      MultiscaleBulk.BulkCore.goldenRatio⁻¹ ^ 2 := by
    rw [Real.exp_neg, show (2 : ℝ) * Real.log MultiscaleBulk.BulkCore.goldenRatio =
        Real.log MultiscaleBulk.BulkCore.goldenRatio * 2 by ring, Real.exp_mul, Real.exp_log hφ_pos]
    norm_cast
    rw [inv_pow]
  have h1m : 1 - Real.exp (-(2 * Real.log MultiscaleBulk.BulkCore.goldenRatio)) =
      MultiscaleBulk.BulkCore.goldenRatio⁻¹ := by
    rw [hexp]
    have hφ2_ne : MultiscaleBulk.BulkCore.goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 hφ_pos.ne'
    have hφ_ne : MultiscaleBulk.BulkCore.goldenRatio ≠ 0 := hφ_pos.ne'
    field_simp [hφ2_ne, hφ_ne]
    nlinarith [hφ_sq]
  rw [h1m, Real.log_inv]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-! ## 2. General-`λ` `BFH` Lemma 2.1 Majorants on `B_Whit` and `B_L` -/

/-- Auxiliary: for `T ≥ 1000`, `1 / T ≤ alpha0 T`. -/
lemma inv_T_le_alpha0 {T : ℝ} (hT : 1000 ≤ T) : 1 / T ≤ alpha0 T := by
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T T := L_T_pos hT_pi
  have hTpos : 0 < T := by linarith
  unfold alpha0
  rw [div_le_div_iff₀ hTpos hLT]
  have hlog : L_T T ≤ T := (L_T_le_log hTpos).trans (by linarith [Real.log_le_sub_one_of_pos hTpos])
  nlinarith [Real.pi_gt_three]

/-- **Master General-`λ` `BFH` Lemma 2.1 Majorant on `B_Whit(C₀, C₁, B_*)` (Raw `ccPrimeSum` Form):**
Under `RiemannHypothesis`, there exists a universal constant `C_M > 0` such that for ALL
`T ≥ 1000`, `C₀ ≥ 1`, `C₁ ≥ 0`, `B_* ≥ 1`, `ρ₀ ∈ B_Whit T C₀ C₁ B_*` with `T ≤ ρ₀.im ≤ 2 T`,
ANY `λ > 0` and `β ∈ (0, 1]` with `x := T ^ β ≥ 2`, `b := λ / (2π β) ∈ [B_*, b_max(T)]`, and
`δ₁ := (1 + b) * alpha0 T ≤ 3/2`:
`W_delta (alpha0 T) ρ₀.im ≤ -ccPrimeSum x (δ₁ * log x) ρ₀.im + C2OptLam C₁ λ / β + C_M`. -/
theorem bfh_general_lambda_on_B_Whit :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ {T C₀ C₁ B_star lam β : ℝ} {ρ₀ : ℂ}, RiemannHypothesis →
        1000 ≤ T → 1 ≤ C₀ → 0 ≤ C₁ → 1 ≤ B_star →
        ρ₀ ∈ B_Whit T C₀ C₁ B_star → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
        0 < lam → 0 < β → β ≤ 1 → 2 ≤ T ^ β →
        B_star ≤ lam / (2 * Real.pi * β) → lam / (2 * Real.pi * β) ≤ b_max T →
        (1 + lam / (2 * Real.pi * β)) * alpha0 T ≤ 3 / 2 →
        let b : ℝ := lam / (2 * Real.pi * β)
        let δ₁ : ℝ := (1 + b) * alpha0 T
        W_delta (alpha0 T) ρ₀.im ≤
          -ccPrimeSum (T ^ β) (δ₁ * Real.log (T ^ β)) ρ₀.im +
            C2OptLam C₁ lam / β + C_M := by
  obtain ⟨C_BFH, hC_BFH, hbfh⟩ := bfh_lemma21_uniform
  refine ⟨C_BFH + 20, by positivity,
    fun {T C₀ C₁ B_star lam β ρ₀} hRH hT _hC₀ _hC₁ hB1 hWhit hγ1 hγ2 hlam hβ hβ1 hx2 hb_lo hb_hi hδ_le => ?_⟩
  set b : ℝ := lam / (2 * Real.pi * β)
  set δ₁ : ℝ := (1 + b) * alpha0 T
  set x : ℝ := T ^ β
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hTpos : 0 < T := by linarith
  have hLT : 0 < L_T T := L_T_pos hT_pi
  have hα : 0 < alpha0 T := alpha0_pos hT_pi
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_trans hB1 hb_lo)
  have hshift := W_delta_shift_le_H_shift hRH hT hb_pos hδ_le hγ1
  have hH_le : H_shift T b ρ₀ ≤ C₁ * b := by
    have hdiv := hWhit.2 b hb_lo hb_hi
    exact (div_le_iff₀ hb_pos).mp hdiv
  have herr_le : 13 * (b * alpha0 T) / ρ₀.im ^ 2 ≤ 20 := by
    have hba : b * alpha0 T ≤ 3 / 2 := by nlinarith
    have hγsq : (1 : ℝ) ≤ ρ₀.im ^ 2 := by nlinarith
    have : 13 * (b * alpha0 T) / ρ₀.im ^ 2 ≤ 13 * (3 / 2) / 1 :=
      div_le_div₀ (by positivity) (by linarith) one_pos hγsq
    linarith
  have hx_le_γ : x ≤ ρ₀.im := by
    have h1 : T ^ β ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
    rw [Real.rpow_one] at h1
    linarith
  have hδ₁_lb : 1 / ρ₀.im ≤ δ₁ := by
    have h1 : 1 / ρ₀.im ≤ 1 / T := one_div_le_one_div_of_le hTpos hγ1
    have h2 : 1 / T ≤ alpha0 T := inv_T_le_alpha0 hT
    have h3 : alpha0 T ≤ δ₁ := by dsimp only [δ₁]; nlinarith
    linarith
  have hbfh_pt := hbfh hRH (t := ρ₀.im) (x := x) (β := δ₁) (by linarith) hx2 hx_le_γ hδ₁_lb hδ_le
  have hlogx : Real.log x = β * Real.log T := Real.log_rpow hTpos β
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := by rw [hlogx]; positivity
  -- Show `lam ≤ δ₁ * log x`, so `Z_lam (δ₁ * log x) ≤ Z_lam lam`
  have hlam_le : lam ≤ δ₁ * Real.log x := by
    rw [hlogx]
    have hLT_le : L_T T ≤ Real.log T := L_T_le_log hTpos
    have h1 : b * alpha0 T * (β * L_T T) = lam := by
      dsimp only [b]; unfold alpha0
      field_simp [hLT.ne', Real.pi_pos.ne', hβ.ne']
    have h2 : b * alpha0 T * (β * L_T T) ≤ b * alpha0 T * (β * Real.log T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLT_le hβ.le) (by positivity)
    have h3 : b * alpha0 T * (β * Real.log T) ≤ δ₁ * (β * Real.log T) :=
      mul_le_mul_of_nonneg_right (by dsimp only [δ₁]; nlinarith) (by positivity)
    linarith
  have hZ_le : Z_lam (δ₁ * Real.log x) ≤ Z_lam lam := Z_lam_anti hlam hlam_le
  -- Show `log (ρ₀.im / (2π)) / log x ≤ 1 / β`
  have hratio_le : Real.log (ρ₀.im / (2 * Real.pi)) / Real.log x ≤ 1 / β := by
    rw [hlogx]
    have hγ_lt_T : ρ₀.im / (2 * Real.pi) ≤ T := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hlog_le : Real.log (ρ₀.im / (2 * Real.pi)) ≤ Real.log T :=
      Real.log_le_log (div_pos (by linarith) (by positivity)) hγ_lt_T
    calc Real.log (ρ₀.im / (2 * Real.pi)) / (β * Real.log T)
        ≤ Real.log T / (β * Real.log T) := div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = 1 / β := by field_simp [hlogT_pos.ne', hβ.ne']
  have hZ_term : (Real.log (ρ₀.im / (2 * Real.pi)) / Real.log x) * Z_lam (δ₁ * Real.log x) ≤
      (1 / β) * Z_lam lam := by
    have hlog_nn : 0 ≤ Real.log (ρ₀.im / (2 * Real.pi)) / Real.log x :=
      div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))) hlogx_pos.le
    calc (Real.log (ρ₀.im / (2 * Real.pi)) / Real.log x) * Z_lam (δ₁ * Real.log x)
        ≤ (Real.log (ρ₀.im / (2 * Real.pi)) / Real.log x) * Z_lam lam :=
          mul_le_mul_of_nonneg_left hZ_le hlog_nn
      _ ≤ (1 / β) * Z_lam lam :=
          mul_le_mul_of_nonneg_right hratio_le (Z_lam_nonneg hlam)
  have hC2_comb : C₁ * b + (1 / β) * Z_lam lam = C2OptLam C₁ lam / β := by
    rw [C2OptLam_eq_Z_lam C₁ hlam]
    dsimp only [b]
    field_simp [hβ.ne', Real.pi_pos.ne']
  linarith

/-- **Master General-`λ` `BFH` Lemma 2.1 Prime+Square-Prime Majorant on `B_Whit(C₀, C₁, B_*)`:**
Splits `-ccPrimeSum` into `(P_x + Q_sq_x).re + 6 Z_lam λ + 66` via `neg_ccPrimeSum_le_uniform`. -/
theorem bfh_general_lambda_prime_sq_on_B_Whit :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ {T C₀ C₁ B_star lam β : ℝ} {ρ₀ : ℂ}, RiemannHypothesis →
        1000 ≤ T → 1 ≤ C₀ → 0 ≤ C₁ → 1 ≤ B_star →
        ρ₀ ∈ B_Whit T C₀ C₁ B_star → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
        0 < lam → 0 < β → β ≤ 1 → 2 ≤ T ^ β →
        B_star ≤ lam / (2 * Real.pi * β) → lam / (2 * Real.pi * β) ≤ b_max T →
        (1 + lam / (2 * Real.pi * β)) * alpha0 T ≤ 3 / 2 →
        let b : ℝ := lam / (2 * Real.pi * β)
        let δ₁ : ℝ := (1 + b) * alpha0 T
        W_delta (alpha0 T) ρ₀.im ≤
          (P_x (T ^ β) δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I) +
            Q_sq_x (T ^ β) δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)).re +
            C2OptLam C₁ lam / β + 6 * Z_lam lam + C_P := by
  obtain ⟨C_M, hC_M, hM⟩ := bfh_general_lambda_on_B_Whit
  refine ⟨C_M + 66, by positivity,
    fun {T C₀ C₁ B_star lam β ρ₀} hRH hT hC₀ hC₁ hB1 hWhit hγ1 hγ2 hlam hβ hβ1 hx2 hb_lo hb_hi hδ_le => ?_⟩
  set b : ℝ := lam / (2 * Real.pi * β)
  set δ₁ : ℝ := (1 + b) * alpha0 T
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hTpos : 0 < T := by linarith
  have hLT : 0 < L_T T := L_T_pos hT_pi
  have hα : 0 < alpha0 T := alpha0_pos hT_pi
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_trans hB1 hb_lo)
  have hδ₁_pos : 0 < δ₁ := by positivity
  have h1 := hM hRH hT hC₀ hC₁ hB1 hWhit hγ1 hγ2 hlam hβ hβ1 hx2 hb_lo hb_hi hδ_le
  have h2 := neg_ccPrimeSum_le_uniform hx2 hδ₁_pos ρ₀.im
  have hlam_le : lam ≤ δ₁ * Real.log (T ^ β) := by
    rw [Real.log_rpow hTpos β]
    have hLT_le : L_T T ≤ Real.log T := L_T_le_log hTpos
    have h1' : b * alpha0 T * (β * L_T T) = lam := by
      dsimp only [b]; unfold alpha0
      field_simp [hLT.ne', Real.pi_pos.ne', hβ.ne']
    have h2' : b * alpha0 T * (β * L_T T) ≤ b * alpha0 T * (β * Real.log T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLT_le hβ.le) (by positivity)
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have h3' : b * alpha0 T * (β * Real.log T) ≤ δ₁ * (β * Real.log T) :=
      mul_le_mul_of_nonneg_right (by dsimp only [δ₁]; nlinarith) (mul_nonneg hβ.le hlogT_nn)
    linarith
  have hZ_le : Z_lam (δ₁ * Real.log (T ^ β)) ≤ Z_lam lam := Z_lam_anti hlam hlam_le
  linarith

/-! ## 3. Specializations to `B_L`, Unit Golden `λ_unit`, Optimal `λ_*`, and `B_Whit` -/

/-- **General-`λ` `BFH` Majorant on `B_L(C₀, C₁)` (`B_* = 1`):**
Direct specialization of `bfh_general_lambda_on_B_Whit` to `B_L T C₀ C₁`. -/
theorem bfh_general_lambda_on_B_L :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ {T C₀ C₁ lam β : ℝ} {ρ₀ : ℂ}, RiemannHypothesis →
        1000 ≤ T → 1 ≤ C₀ → 0 ≤ C₁ →
        ρ₀ ∈ B_L T C₀ C₁ → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
        0 < lam → 0 < β → β ≤ 1 → 2 ≤ T ^ β →
        1 ≤ lam / (2 * Real.pi * β) → lam / (2 * Real.pi * β) ≤ b_max T →
        (1 + lam / (2 * Real.pi * β)) * alpha0 T ≤ 3 / 2 →
        let b : ℝ := lam / (2 * Real.pi * β)
        let δ₁ : ℝ := (1 + b) * alpha0 T
        W_delta (alpha0 T) ρ₀.im ≤
          -ccPrimeSum (T ^ β) (δ₁ * Real.log (T ^ β)) ρ₀.im +
            C2OptLam C₁ lam / β + C_M := by
  obtain ⟨C_M, hC_M, hM⟩ := bfh_general_lambda_on_B_Whit
  exact ⟨C_M, hC_M, fun hRH hT hC₀ hC₁ hBL => hM hRH hT hC₀ hC₁ le_rfl hBL⟩

/-- **Unit Golden-Ratio Specialization on `B_L(C₀, C₁)` (`λ_unit = 2 log φ → C2Lin C₁`):**
Recovers `companion-result` Thm. 1(2) with exact constant `C2Lin C₁ = (1 + C₁ / π) log φ`. -/
theorem bfh_unit_golden_on_B_L :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ {T C₀ C₁ β : ℝ} {ρ₀ : ℂ}, RiemannHypothesis →
        1000 ≤ T → 1 ≤ C₀ → 0 ≤ C₁ →
        ρ₀ ∈ B_L T C₀ C₁ → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
        0 < β → β ≤ 1 → 2 ≤ T ^ β →
        1 ≤ lamUnit / (2 * Real.pi * β) → lamUnit / (2 * Real.pi * β) ≤ b_max T →
        (1 + lamUnit / (2 * Real.pi * β)) * alpha0 T ≤ 3 / 2 →
        let b : ℝ := lamUnit / (2 * Real.pi * β)
        let δ₁ : ℝ := (1 + b) * alpha0 T
        W_delta (alpha0 T) ρ₀.im ≤
          -ccPrimeSum (T ^ β) (δ₁ * Real.log (T ^ β)) ρ₀.im +
            C2Lin C₁ / β + C_M := by
  obtain ⟨C_M, hC_M, hM⟩ := bfh_general_lambda_on_B_L
  refine ⟨C_M, hC_M, fun {T C₀ C₁ β ρ₀} hRH hT hC₀ hC₁ hBL hγ1 hγ2 hβ hβ1 hx2 hb_lo hb_hi hδ_le => ?_⟩
  have h := hM hRH hT hC₀ hC₁ hBL hγ1 hγ2 lamUnit_pos hβ hβ1 hx2 hb_lo hb_hi hδ_le
  rwa [C2OptLam_golden_eq_C2Lin C₁] at h

/-- **Optimal-`λ` Specialization on `B_L(C₀, C₁)` (`λ_*(C₁) = log(1 + 2π / C₁) → C2Opt C₁`):**
Feeds `companion-result` Thm. 1 (`W2A` `B25OptLambdaHarper`) directly with logarithmic `C2Opt C₁ < 1 + log(1 + C₁/(2π))`. -/
theorem bfh_opt_lambda_on_B_L :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ {T C₀ C₁ β : ℝ} {ρ₀ : ℂ}, RiemannHypothesis →
        1000 ≤ T → 1 ≤ C₀ → 0 < C₁ →
        ρ₀ ∈ B_L T C₀ C₁ → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
        0 < β → β ≤ 1 → 2 ≤ T ^ β →
        1 ≤ lamOpt C₁ / (2 * Real.pi * β) → lamOpt C₁ / (2 * Real.pi * β) ≤ b_max T →
        (1 + lamOpt C₁ / (2 * Real.pi * β)) * alpha0 T ≤ 3 / 2 →
        let b : ℝ := lamOpt C₁ / (2 * Real.pi * β)
        let δ₁ : ℝ := (1 + b) * alpha0 T
        W_delta (alpha0 T) ρ₀.im ≤
          -ccPrimeSum (T ^ β) (δ₁ * Real.log (T ^ β)) ρ₀.im +
            C2Opt C₁ / β + C_M := by
  obtain ⟨C_M, hC_M, hM⟩ := bfh_general_lambda_on_B_L
  exact ⟨C_M, hC_M, fun {T C₀ C₁ β ρ₀} hRH hT hC₀ hC₁ hBL hγ1 hγ2 hβ hβ1 hx2 hb_lo hb_hi hδ_le =>
    hM hRH hT hC₀ hC₁.le hBL hγ1 hγ2 (lamOpt_pos hC₁) hβ hβ1 hx2 hb_lo hb_hi hδ_le⟩

/-- **Stopped-Shift Whitney-Jump Specialization (`B_Whit(C₀, C₁^base, B_*)` at `λ_unit`):**
Feeds `companion-result` Thm. 2 (`W2A` Whitney-Jump Harper) directly with `O(1)` constant `C2Lin C₁_base`. -/
theorem bfh_unit_golden_on_B_Whit :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ {T C₀ C₁_base B_star β : ℝ} {ρ₀ : ℂ}, RiemannHypothesis →
        1000 ≤ T → 1 ≤ C₀ → 0 ≤ C₁_base → 1 ≤ B_star →
        ρ₀ ∈ B_Whit T C₀ C₁_base B_star → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
        0 < β → β ≤ 1 → 2 ≤ T ^ β →
        B_star ≤ lamUnit / (2 * Real.pi * β) → lamUnit / (2 * Real.pi * β) ≤ b_max T →
        (1 + lamUnit / (2 * Real.pi * β)) * alpha0 T ≤ 3 / 2 →
        let b : ℝ := lamUnit / (2 * Real.pi * β)
        let δ₁ : ℝ := (1 + b) * alpha0 T
        W_delta (alpha0 T) ρ₀.im ≤
          -ccPrimeSum (T ^ β) (δ₁ * Real.log (T ^ β)) ρ₀.im +
            C2Lin C₁_base / β + C_M := by
  obtain ⟨C_M, hC_M, hM⟩ := bfh_general_lambda_on_B_Whit
  refine ⟨C_M, hC_M,
    fun {T C₀ C₁_base B_star β ρ₀} hRH hT hC₀ hC₁ hB1 hWhit hγ1 hγ2 hβ hβ1 hx2 hb_lo hb_hi hδ_le => ?_⟩
  have h := hM hRH hT hC₀ hC₁ hB1 hWhit hγ1 hγ2 lamUnit_pos hβ hβ1 hx2 hb_lo hb_hi hδ_le
  rwa [C2OptLam_golden_eq_C2Lin C₁_base] at h

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: exact golden-ratio specialization `C2OptLam 10 (2 log φ) = C2Lin 10`
and optimality `C2Opt 10 ≤ C2Lin 10`. -/
example :
    C2OptLam 10 lamUnit = C2Lin 10 ∧ C2Opt 10 ≤ C2Lin 10 := by
  refine ⟨C2OptLam_golden_eq_C2Lin 10, ?_⟩
  rw [← C2OptLam_golden_eq_C2Lin 10]
  exact c2_opt_lam_global_min (by norm_num) lamUnit_pos

end MultiscaleBulk.Bulk
