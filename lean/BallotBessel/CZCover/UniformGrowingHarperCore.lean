/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.OptLambdaHarperBulk
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (`785` Thm. 1B) — Core Parameter & Threshold Pack for Uniform Growing-`(C₁, k)` Harper

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Supporting shard for `UniformGrowingHarper.lean` proving:
1. `opt_lam_harper_param_pack`: all `T`-independent optimal-`λ` Harper parameter inequalities and
   exact exponent compression `exp(2 k (C₂ / β_K + C_const) + k² S_var) (2 β_K)^{k²} ≤ exp(A_u C₁^{2k} (log C₁)^8)`
   for every `1/2 ≤ k ≤ K_max` and `16 ≤ C₁`;
2. `uniform_growing_harper_log_tower_threshold`: existence of a `K_max`-only threshold `T₀ ≥ 1000`
   satisfying the six uniform log-tower inequalities simultaneously for all `T ≥ T₀`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Filter Topology
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambda
open MultiscaleBulk.OptHarper
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC (Z_lam Z_lam_nonneg)

namespace BallotBessel.CZCover

noncomputable section

private lemma tendsto_L2_core : Tendsto L_2 atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma eventually_log_pow_le_rpow_core {N : ℕ} {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ N ≤ c * x ^ α := by
  have hpow1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 N one_ne_zero
  have hsim : (fun y : ℝ => (Real.log y) ^ N / y) = fun y : ℝ => (Real.log y) ^ N / (1 * y + 0) := by
    ext y; ring
  rw [← hsim] at hpow1
  have hsub := hpow1.comp (tendsto_rpow_atTop hα)
  have hconst : Tendsto (fun x : ℝ => (α ^ N)⁻¹ * ((Real.log (x ^ α)) ^ N / (x ^ α)))
      atTop (𝓝 ((α ^ N)⁻¹ * 0)) := tendsto_const_nhds.mul hsub
  rw [mul_zero] at hconst
  have ht : Tendsto (fun x : ℝ => (Real.log x) ^ N / x ^ α) atTop (𝓝 0) := by
    refine hconst.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_rpow hx, mul_pow]
    field_simp [pow_ne_zero N hα.ne']
  filter_upwards [(tendsto_order.mp ht).2 c hc, Filter.eventually_gt_atTop (0 : ℝ)] with x hlt hx
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hx α)).mp hlt.le

private lemma opt_lam_C2_props_core {C₁ : ℝ} (hC₁ : 16 ≤ C₁) :
    Real.pi / C₁ ≤ lamOpt C₁ ∧ lamOpt C₁ ≤ 1 ∧ 1 ≤ C2Opt C₁ ∧ C2Opt C₁ ≤ Real.log C₁ := by
  have hC₁0 : 0 < C₁ := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hx_pos : 0 < 2 * Real.pi / C₁ := div_pos hpi hC₁0
  have hx_le1 : 2 * Real.pi / C₁ ≤ 1 := (div_le_one hC₁0).mpr (by linarith [Real.pi_lt_four])
  have hlam_le1 : lamOpt C₁ ≤ 1 := by
    unfold lamOpt
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * Real.pi / C₁ by linarith)]
  have hlam_ge : Real.pi / C₁ ≤ lamOpt C₁ := by
    unfold lamOpt
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 + 2 * Real.pi / C₁ by linarith))
    rw [Real.log_inv] at hlog
    have h1 : 1 - (1 + 2 * Real.pi / C₁)⁻¹ = (2 * Real.pi / C₁) / (1 + 2 * Real.pi / C₁) := by
      field_simp [(by linarith : 1 + 2 * Real.pi / C₁ ≠ 0)]; ring
    have h2 : Real.pi / C₁ ≤ (2 * Real.pi / C₁) / (1 + 2 * Real.pi / C₁) := by
      rw [le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * Real.pi / C₁ ≤ 2) (by positivity : 0 ≤ Real.pi / C₁)
      linarith [show (Real.pi / C₁) * 2 = 2 * Real.pi / C₁ by ring]
    linarith
  obtain ⟨hC2_lo, hC2_hi⟩ := c2_opt_log_compression_bounds hC₁0
  have hC2_ge1 : 1 ≤ C2Opt C₁ := by
    have he3 : Real.exp 1 < 1 + C₁ / (2 * Real.pi) := by
      have : (2 : ℝ) ≤ C₁ / (2 * Real.pi) := (le_div_iff₀ hpi).mpr (by linarith [Real.pi_lt_four])
      linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_lt_log (Real.exp_pos 1) he3
    rw [Real.log_exp] at hlog; linarith
  have hC2_le_log : C2Opt C₁ ≤ Real.log C₁ := by
    have hprod : Real.exp 1 * (1 + C₁ / (2 * Real.pi)) ≤ C₁ := by
      have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have hdiv : C₁ / (2 * Real.pi) ≤ C₁ / 6 :=
        div_le_div_of_nonneg_left hC₁0.le (by norm_num) (by linarith [Real.pi_gt_three])
      have h1 := mul_le_mul he.le (by linarith : 1 + C₁ / (2 * Real.pi) ≤ 1 + C₁ / 6) (by positivity) (by norm_num)
      linarith
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos 1) (by positivity)) hprod
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at hlog
    linarith
  exact ⟨hlam_ge, hlam_le1, hC2_ge1, hC2_le_log⟩

set_option maxHeartbeats 400000 in
/-- **Optimal-`λ` Harper Parameter & Exponent Compression Pack (`1/2 ≤ k ≤ K_max`, `16 ≤ C₁`):**
Discharges all `T`-independent optimal-`λ` grid inequalities and compresses the resulting Harper
exponent into `A_u * C₁^{2k} * (log C₁)^8` uniformly over `k ∈ [1/2, K_max]` and `C₁ ≥ 16`. -/
theorem opt_lam_harper_param_pack {K_max C_P k C₁ : ℝ}
    (hCP : 0 < C_P) (hk_lo : (1 / 2 : ℝ) ≤ k) (hk_hi : k ≤ K_max) (hC₁ : 16 ≤ C₁) :
    let lam : ℝ := lamOpt C₁
    let C₂ : ℝ := C2Opt C₁
    let M_w : ℝ := 11 + Z_lam lam
    let S_var : ℝ := 64 + 30 * (10 + 2 * Z_lam lam) ^ 2
    let r : ℝ := 1 + 1 / (4 * C₂)
    let ε : ℝ := 1 / (4 * C₂)
    let A_step : ℝ := 9 * Real.sqrt C₂ * Real.exp (k * C₂ + (3 / 2) * k + 4)
    let β_K : ℝ := (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) ^ 2
    let A_u : ℝ := 2 * K_max * (110592 * (2 * K_max + 1)) ^ 2 * Real.exp (3 * K_max + 8) +
      2 * K_max * (6 + C_P) + 4384 * K_max ^ 2
    (Real.pi / C₁ ≤ lam ∧ lam ≤ 1 ∧ 1 ≤ C₂ ∧ C₂ ≤ Real.log C₁ ∧ Z_lam lam ≤ C₂) ∧
    (1 ≤ M_w ∧ M_w ≤ 12 * C₂ ∧ 0 ≤ S_var ∧ S_var ≤ 4384 * C₂ ^ 2) ∧
    (1 < r ∧ r ≤ 2 ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ 1 ≤ A_step ∧ 0 < β_K ∧ β_K ≤ ε / 16 ∧ β_K ≤ (r - 1) ^ 2 / 4) ∧
    (β_K⁻¹ = (110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5 * Real.exp (2 * k * C₂ + 3 * k + 8)) ∧
    (2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-2 * (k * C₂ * r + 2) / (1 - 2 * ε)) ∧
     96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8 ∧
     4 * k * M_w * β_K ≤ 1 ∧
     1 ≤ lam / (2 * Real.pi * β_K)) ∧
    Real.exp (2 * k * (C₂ / β_K + (6 * Z_lam lam + C_P)) + k ^ 2 * S_var) * (2 * β_K) ^ (k ^ 2) ≤
      Real.exp (A_u * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) := by
  intro lam C₂ M_w S_var r ε A_step β_K A_u
  have hk0 : 0 < k := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  obtain ⟨hlam_ge, hlam1, hC2_ge1, hC2_le_log⟩ := opt_lam_C2_props_core hC₁
  have hlam0 : 0 < lam := lamOpt_pos hC₁0
  have hZ_nn : 0 ≤ Z_lam lam := Z_lam_nonneg hlam0
  have hZ_le : Z_lam lam ≤ C₂ := by
    have h := C2OptLam_eq_Z_lam C₁ hlam0
    have hnn : 0 ≤ C₁ / (2 * Real.pi) * lam := by positivity
    change C₂ = C₁ / (2 * Real.pi) * lam + Z_lam lam at h; linarith
  have hMw1 : 1 ≤ M_w := by dsimp only [M_w]; linarith
  have hMw_le : M_w ≤ 12 * C₂ := by dsimp only [M_w]; linarith
  have hSvar0 : 0 ≤ S_var := by dsimp only [S_var]; positivity
  have hSvar_le : S_var ≤ 4384 * C₂ ^ 2 := by
    have h1 : (10 + 2 * Z_lam lam) ^ 2 ≤ (12 * C₂) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    dsimp only [S_var]; nlinarith
  have hr_sub : r - 1 = 1 / (4 * C₂) := by dsimp only [r]; ring
  have hε0 : 0 < ε := div_pos zero_lt_one (by linarith)
  have hε4 : ε ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hr1 : 1 < r := by linarith
  have hr2 : r ≤ 2 := by linarith
  have hA1 : 1 ≤ A_step := one_le_mul_of_one_le_of_one_le
    (by nlinarith [Real.one_le_sqrt.mpr hC2_ge1]) (Real.one_le_exp (by nlinarith))
  have hβK0 : 0 < β_K := sq_pos_of_pos (div_pos (mul_pos hε0 (by linarith)) (by positivity))
  have hβK_inv : β_K⁻¹ = (110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5 * Real.exp (2 * k * C₂ + 3 * k + 8) := by
    dsimp only [β_K, A_step]; rw [hr_sub]; dsimp only [ε]
    rw [← inv_pow, inv_div, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]
    have he2 : ((2 : ℕ) : ℝ) * (k * C₂ + (3 / 2) * k + 4) = 2 * k * C₂ + 3 * k + 8 := by push_cast; ring
    rw [he2]; field_simp [(by linarith : C₂ ≠ 0)]; ring
  have hβK_le_sq : β_K ≤ 1 / (64 * C₂ ^ 2) := by
    have h1 : 64 * C₂ ^ 2 ≤ β_K⁻¹ := by
      rw [hβK_inv]
      have hC2_25 : C₂ ^ 2 ≤ C₂ ^ 5 := pow_le_pow_right₀ hC2_ge1 (by norm_num)
      have hK_big : (64 : ℝ) ≤ (110592 * (2 * k + 1)) ^ 2 := by nlinarith
      have he1 : 1 ≤ Real.exp (2 * k * C₂ + 3 * k + 8) := Real.one_le_exp (by nlinarith)
      exact (mul_le_mul hK_big hC2_25 (sq_nonneg _) (by positivity)).trans (le_mul_of_one_le_right (by positivity) he1)
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hβK0.le; rw [mul_inv_cancel₀ hβK0.ne'] at this; linarith
  have hβK_eps : β_K ≤ ε / 16 := hβK_le_sq.trans (by
    have h1 := div_le_div_of_nonneg_left zero_le_one (by linarith : 0 < 64 * C₂) (by nlinarith : 64 * C₂ ≤ 64 * C₂ ^ 2)
    linarith [show ε / 16 = 1 / (64 * C₂) by dsimp only [ε]; ring])
  have hβK_r : β_K ≤ (r - 1) ^ 2 / 4 := hβK_le_sq.trans (by rw [hr_sub]; linarith [show (1 / (4 * C₂)) ^ 2 / 4 = 1 / (64 * C₂ ^ 2) by ring])
  have hA_step : 2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-2 * (k * C₂ * r + 2) / (1 - 2 * ε)) := by
    have hnum : 2 * M_w ^ 2 * (r - 1) ≤ 72 * C₂ := by
      rw [hr_sub]
      have hM2 : M_w ^ 2 ≤ (12 * C₂) ^ 2 := pow_le_pow_left₀ (by linarith) hMw_le 2
      have h1 : 2 * M_w ^ 2 * (1 / (4 * C₂)) ≤ 2 * (12 * C₂) ^ 2 * (1 / (4 * C₂)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : 2 * (12 * C₂) ^ 2 * (1 / (4 * C₂)) = 72 * C₂ := by field_simp [(by linarith : C₂ ≠ 0)]; ring
      linarith
    have hA2 : A_step ^ 2 = 81 * C₂ * Real.exp (2 * k * C₂ + 3 * k + 8) := by
      dsimp only [A_step]; rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (k * C₂ + (3 / 2) * k + 4) = 2 * k * C₂ + 3 * k + 8 := by push_cast; ring
      rw [this]; ring
    have hexp_le : (k * C₂ * r + 2) / (1 - 2 * ε) ≤ k * C₂ + (3 / 2) * k + 4 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : k * C₂ * r = k * C₂ + k / 4 := by dsimp only [r]; field_simp [(by linarith : C₂ ≠ 0)]
      have h2 : 2 * ε * (k * C₂) = k / 2 := by dsimp only [ε]; field_simp [(by linarith : C₂ ≠ 0)]; ring
      have h3 : (1 - 2 * ε) * (k * C₂ + (3 / 2) * k + 4) =
          k * C₂ + k + 4 - (3 / 2) * k * (2 * ε) - 4 * (2 * ε) := by linarith [h2]
      nlinarith [h1, h3, hε4, hk0]
    have hdiv_le : 2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-(2 * k * C₂ + 3 * k + 8)) := by
      rw [hA2]
      calc 2 * M_w ^ 2 * (r - 1) / (81 * C₂ * Real.exp (2 * k * C₂ + 3 * k + 8))
          ≤ (81 * C₂) / (81 * C₂ * Real.exp (2 * k * C₂ + 3 * k + 8)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = Real.exp (-(2 * k * C₂ + 3 * k + 8)) := by
            rw [Real.exp_neg]; field_simp [(by linarith : C₂ ≠ 0), (Real.exp_pos _).ne']
    exact hdiv_le.trans (Real.exp_le_exp.mpr (by
      rw [show -2 * (k * C₂ * r + 2) / (1 - 2 * ε) = -2 * ((k * C₂ * r + 2) / (1 - 2 * ε)) by ring]; linarith))
  have hElen1 : 96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8 := by
    have hsq : Real.sqrt β_K = ε * (r - 1) / (768 * (2 * k + 1) * A_step) :=
      Real.sqrt_sq (div_nonneg (mul_nonneg hε0.le (by linarith)) (by positivity))
    rw [hsq]; field_simp [(by linarith : r - 1 ≠ 0), (by linarith : 2 * k + 1 ≠ 0), (by linarith : A_step ≠ 0)]
    ring_nf; linarith
  have hkeff_prod : 4 * k * M_w * β_K ≤ 1 := by
    have h1 : 4 * k * M_w ≤ β_K⁻¹ := by
      rw [hβK_inv]
      have hC2_15 : C₂ ≤ C₂ ^ 5 := by simpa using pow_le_pow_right₀ hC2_ge1 (show 1 ≤ 5 by norm_num)
      have hK_big : 48 * k ≤ (110592 * (2 * k + 1)) ^ 2 := by nlinarith only [hk0]
      have he1 : 1 ≤ Real.exp (2 * k * C₂ + 3 * k + 8) := Real.one_le_exp (by nlinarith only [hk0, hC2_ge1])
      calc 4 * k * M_w ≤ (48 * k) * C₂ := by nlinarith only [hMw_le, hk0]
        _ ≤ (110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5 := mul_le_mul hK_big hC2_15 (by linarith only [hC2_ge1]) (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) he1
    have hmul := mul_le_mul_of_nonneg_right h1 hβK0.le
    rwa [inv_mul_cancel₀ hβK0.ne'] at hmul
  have hB1_le : 1 ≤ lam / (2 * Real.pi * β_K) := by
    rw [one_le_div (by positivity)]
    have h2pi_lam : 2 * Real.pi / lam ≤ 2 * C₁ := by
      rw [div_le_iff₀ hlam0]
      have hmul := mul_le_mul_of_nonneg_left hlam_ge (by positivity : 0 ≤ 2 * C₁)
      have hrew : 2 * C₁ * (Real.pi / C₁) = 2 * Real.pi := by field_simp [hC₁0.ne']
      linarith only [hmul, hrew]
    have hC1_exp : C₁ / (2 * Real.pi) ≤ Real.exp (2 * k * C₂) := by
      have hlo := (c2_opt_log_compression_bounds hC₁0).1
      have h1 : 1 + C₁ / (2 * Real.pi) ≤ Real.exp C₂ := by
        rw [← Real.exp_log (by positivity : 0 < 1 + C₁ / (2 * Real.pi))]; exact Real.exp_le_exp.mpr hlo.le
      exact (by linarith only [h1] : C₁ / (2 * Real.pi) ≤ Real.exp C₂).trans (Real.exp_le_exp.mpr (by nlinarith only [hk_lo, hC2_ge1]))
    have h2pi_inv : 2 * Real.pi / lam ≤ β_K⁻¹ := by
      rw [hβK_inv]
      have hC2_5 : (1 : ℝ) ≤ C₂ ^ 5 := one_le_pow₀ hC2_ge1
      have hK_big : 4 * Real.pi ≤ (110592 * (2 * k + 1)) ^ 2 := by nlinarith only [hk0, Real.pi_lt_four]
      have hrew2 : (4 * Real.pi) * (C₁ / (2 * Real.pi)) = 2 * C₁ := by field_simp [Real.pi_pos.ne']; ring
      calc 2 * Real.pi / lam ≤ (4 * Real.pi) * (C₁ / (2 * Real.pi)) := by linarith only [h2pi_lam, hrew2]
        _ ≤ ((110592 * (2 * k + 1)) ^ 2 * C₂ ^ 5) * Real.exp (2 * k * C₂ + 3 * k + 8) :=
            mul_le_mul (by nlinarith only [hK_big, hC2_5]) (hC1_exp.trans (Real.exp_le_exp.mpr (by linarith only [hk0]))) (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right h2pi_inv (mul_pos hlam0 hβK0).le
    rw [show 2 * Real.pi / lam * (lam * β_K) = 2 * Real.pi * β_K by field_simp [hlam0.ne'],
        show β_K⁻¹ * (lam * β_K) = lam by field_simp [hβK0.ne']] at hmul
    exact hmul
  have hexp_Au : Real.exp (2 * k * (C₂ / β_K + (6 * Z_lam lam + C_P)) + k ^ 2 * S_var) * (2 * β_K) ^ (k ^ 2) ≤
      Real.exp (A_u * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) := by
    have hlogC1_ge1 : (1 : ℝ) ≤ Real.log C₁ := le_trans hC2_ge1 hC2_le_log
    have hlogC1_nn : 0 ≤ Real.log C₁ := by linarith only [hlogC1_ge1]
    have hC1_2k_ge1 : (1 : ℝ) ≤ C₁ ^ (2 * k) := Real.one_le_rpow (by linarith only [hC₁]) (by linarith only [hk0])
    have hC1_2k_nn : 0 ≤ C₁ ^ (2 * k) := by linarith only [hC1_2k_ge1]
    have hexp_2kC2 : Real.exp (2 * k * C₂) ≤ C₁ ^ (2 * k) := by
      rw [Real.rpow_def_of_pos hC₁0, mul_comm (Real.log C₁)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC2_le_log (by linarith only [hk0]))
    have hC2_6 : C₂ ^ 6 ≤ (Real.log C₁) ^ 8 :=
      (pow_le_pow_left₀ (by linarith only [hC2_ge1]) hC2_le_log 6).trans (pow_le_pow_right₀ hlogC1_ge1 (by norm_num))
    have hC2_2 : C₂ ^ 2 ≤ (Real.log C₁) ^ 8 :=
      (pow_le_pow_left₀ (by linarith only [hC2_ge1]) hC2_le_log 2).trans (pow_le_pow_right₀ hlogC1_ge1 (by norm_num))
    have h2β : (2 * β_K) ^ (k ^ 2) ≤ 1 :=
      Real.rpow_le_one (mul_nonneg zero_le_two hβK0.le) (by linarith only [hβK_eps, hε4]) (sq_nonneg k)
    refine (mul_le_of_le_one_right (Real.exp_pos _).le h2β).trans (Real.exp_le_exp.mpr ?_)
    have h1 : 2 * k * (C₂ / β_K) ≤ 2 * K_max * (110592 * (2 * K_max + 1)) ^ 2 * Real.exp (3 * K_max + 8) *
        C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by
      have heq : 2 * k * (C₂ / β_K) =
          (2 * k * (110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8)) * (Real.exp (2 * k * C₂) * C₂ ^ 6) := by
        rw [div_eq_mul_inv, hβK_inv, show Real.exp (2 * k * C₂ + 3 * k + 8) = Real.exp (2 * k * C₂) * Real.exp (3 * k + 8) by
          rw [← Real.exp_add]; congr 1; ring]; ring
      rw [heq]
      have hpre1 : 2 * k * (110592 * (2 * k + 1)) ^ 2 ≤ 2 * K_max * (110592 * (2 * K_max + 1)) ^ 2 :=
        mul_le_mul (by linarith only [hk_hi])
          (pow_le_pow_left₀ (by linarith only [hk0]) (by linarith only [hk_hi]) 2)
          (sq_nonneg _) (by linarith only [hk0, hk_hi])
      have hpre : 2 * k * (110592 * (2 * k + 1)) ^ 2 * Real.exp (3 * k + 8) ≤
          2 * K_max * (110592 * (2 * K_max + 1)) ^ 2 * Real.exp (3 * K_max + 8) :=
        mul_le_mul hpre1 (Real.exp_le_exp.mpr (by linarith only [hk_hi])) (Real.exp_pos _).le
          (mul_nonneg (by linarith only [hk0, hk_hi]) (sq_nonneg _))
      have htail : Real.exp (2 * k * C₂) * C₂ ^ 6 ≤ C₁ ^ (2 * k) * (Real.log C₁) ^ 8 :=
        mul_le_mul hexp_2kC2 hC2_6 (pow_nonneg (by linarith only [hC2_ge1]) 6) hC1_2k_nn
      calc _ ≤ (2 * K_max * (110592 * (2 * K_max + 1)) ^ 2 * Real.exp (3 * K_max + 8)) * (C₁ ^ (2 * k) * (Real.log C₁) ^ 8) :=
            mul_le_mul hpre htail (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith only [hC2_ge1]) 6))
              (mul_nonneg (mul_nonneg (by linarith only [hk0, hk_hi]) (sq_nonneg _)) (Real.exp_pos _).le)
        _ = _ := by ring
    have h2 : 2 * k * (6 * Z_lam lam + C_P) ≤ 2 * K_max * (6 + C_P) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by
      have hlog8 : (1 : ℝ) ≤ (Real.log C₁) ^ 8 := one_le_pow₀ hlogC1_ge1
      have hC2_8 : C₂ ≤ (Real.log C₁) ^ 8 := hC2_le_log.trans (by simpa using pow_le_pow_right₀ hlogC1_ge1 (show 1 ≤ 8 by norm_num))
      have ha : 2 * k * (6 * Z_lam lam + C_P) ≤ 2 * K_max * (6 + C_P) * (Real.log C₁) ^ 8 := by
        have h6 : 6 * Z_lam lam + C_P ≤ (6 + C_P) * (Real.log C₁) ^ 8 := by nlinarith only [hZ_le, hC2_8, hlog8, hCP]
        have h2k : 2 * k ≤ 2 * K_max := by linarith only [hk_hi]
        exact (mul_le_mul h2k h6 (by linarith only [hZ_nn, hCP]) (by linarith only [hk0, hk_hi])).trans_eq (by ring)
      have hnn : 0 ≤ 2 * K_max * (6 + C_P) * (Real.log C₁) ^ 8 :=
        mul_nonneg (mul_nonneg (by linarith only [hk0, hk_hi]) (by linarith only [hCP])) (by linarith only [hlog8])
      have hmul := mul_le_mul_of_nonneg_left hC1_2k_ge1 hnn
      linarith only [ha, hmul]
    have h3 : k ^ 2 * S_var ≤ 4384 * K_max ^ 2 * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by
      have hk2 : k ^ 2 ≤ K_max ^ 2 := pow_le_pow_left₀ hk0.le hk_hi 2
      have hS8 : S_var ≤ 4384 * (Real.log C₁) ^ 8 := by linarith only [hSvar_le, hC2_2]
      have ha : k ^ 2 * S_var ≤ 4384 * K_max ^ 2 * (Real.log C₁) ^ 8 :=
        (mul_le_mul hk2 hS8 hSvar0 (sq_nonneg K_max)).trans_eq (by ring)
      have hnn : 0 ≤ 4384 * K_max ^ 2 * (Real.log C₁) ^ 8 :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg K_max)) (pow_nonneg hlogC1_nn 8)
      have hmul := mul_le_mul_of_nonneg_left hC1_2k_ge1 hnn
      linarith only [ha, hmul]
    have hAu_eq : A_u * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 =
        2 * K_max * (110592 * (2 * K_max + 1)) ^ 2 * Real.exp (3 * K_max + 8) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 +
        2 * K_max * (6 + C_P) * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 +
        4384 * K_max ^ 2 * C₁ ^ (2 * k) * (Real.log C₁) ^ 8 := by dsimp only [A_u]; ring
    linarith only [h1, h2, h3, hAu_eq]
  exact ⟨⟨hlam_ge, hlam1, hC2_ge1, hC2_le_log, hZ_le⟩,
         ⟨hMw1, hMw_le, hSvar0, hSvar_le⟩,
         ⟨hr1, hr2, hε0, hε4, hA1, hβK0, hβK_eps, hβK_r⟩,
         hβK_inv, ⟨hA_step, hElen1, hkeff_prod, hB1_le⟩, hexp_Au⟩

/-- **Uniform `K_max`-Only Log-Tower Threshold:**
Provides a single threshold `T₀ ≥ max T_bfm 1000` (depending ONLY on `K_max, C_P, T_bfm`)
discharging all asymptotic log-tower bounds for `UniformGrowingHarper`. -/
theorem uniform_growing_harper_log_tower_threshold {K_max C_P T_bfm : ℝ}
    (_hKm : (1 / 2 : ℝ) ≤ K_max) (_hCP : 0 < C_P) :
    let N_big : ℕ := Nat.ceil (96 * K_max + 70) + 5
    let D_β : ℝ := max ((110592 * (2 * K_max + 1)) ^ 2 * Real.exp (3 * K_max + 8)) (2 * Real.exp 16)
    let C_L3_15 : ℝ := (41 * (K_max ^ 2 + K_max + 10) * 12 ^ 3) ^ 5
    let C_Elen : ℝ := (384 * (2 * K_max + 1) * 48) ^ 2
    let C_logT_b : ℝ := max (384 : ℝ) (2560 * (20 * (K_max ^ 2 + K_max + 10) * 12 + 3))
    let C_keff : ℝ := 2 * ((24 * K_max) * (Real.log 4 + 4) + 100 * (24 * K_max) ^ 2 * Real.exp (11 * K_max))
    ∃ T₀ : ℝ, max T_bfm 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        max 4096 (max ((2 ^ sqStart (3 * K_max) : ℕ) : ℝ) (max (64 * (C_P + 2)) (2 * Real.exp 16))) ≤ L_2 T ∧
        (L_3 T) ^ 15 ≤ (1 / max 1 C_L3_15) * L_2 T ∧
        (L_3 T) ^ 4 ≤ (1 / max 4384 C_Elen) * L_2 T ∧
        (L_2 T) ^ (N_big + 4) ≤ (1 / (3 * max 1 (max D_β (max C_logT_b C_keff)))) * (Real.log T) ^ (1 / 4 : ℝ) ∧
        (2 / 3 : ℝ) * Real.log T ≤ L_T T ∧
        12 ≤ Real.log T := by
  intro N_big D_β C_L3_15 C_Elen C_logT_b C_keff
  have hL2_big : ∀ᶠ T in atTop, max 4096 (max ((2 ^ sqStart (3 * K_max) : ℕ) : ℝ)
      (max (64 * (C_P + 2)) (2 * Real.exp 16))) ≤ L_2 T :=
    tendsto_L2_core.eventually (Filter.eventually_ge_atTop _)
  have hL3_15 : ∀ᶠ T in atTop, (L_3 T) ^ 15 ≤ (1 / max 1 C_L3_15) * L_2 T := by
    have h := eventually_log_pow_le_rpow_core (N := 15) (α := 1) (c := 1 / max 1 C_L3_15)
      zero_lt_one (by positivity)
    filter_upwards [tendsto_L2_core.eventually h] with T hT
    simpa [L_3, Real.rpow_one] using hT
  have hL3_4 : ∀ᶠ T in atTop, (L_3 T) ^ 4 ≤ (1 / max 4384 C_Elen) * L_2 T := by
    have h := eventually_log_pow_le_rpow_core (N := 4) (α := 1) (c := 1 / max 4384 C_Elen)
      zero_lt_one (by positivity)
    filter_upwards [tendsto_L2_core.eventually h] with T hT
    simpa [L_3, Real.rpow_one] using hT
  have hL2_Nbig : ∀ᶠ T in atTop, (L_2 T) ^ (N_big + 4) ≤
      (1 / (3 * max 1 (max D_β (max C_logT_b C_keff)))) * (Real.log T) ^ (1 / 4 : ℝ) := by
    have h := eventually_log_pow_le_rpow_core (N := N_big + 4) (α := 1 / 4)
      (c := 1 / (3 * max 1 (max D_β (max C_logT_b C_keff)))) (by norm_num) (by positivity)
    filter_upwards [Real.tendsto_log_atTop.eventually h] with T hT
    simpa [L_2] using hT
  have hLT_ratio : ∀ᶠ T in atTop, (2 / 3 : ℝ) * Real.log T ≤ L_T T ∧ 12 ≤ Real.log T := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp (max 12 (3 * Real.log (2 * Real.pi))))] with T hT
    have hlog : max 12 (3 * Real.log (2 * Real.pi)) ≤ Real.log T := by
      rw [← Real.log_exp (max 12 (3 * Real.log (2 * Real.pi)))]
      exact Real.log_le_log (Real.exp_pos _) hT
    have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
    refine ⟨?_, le_trans (le_max_left _ _) hlog⟩
    unfold L_T; rw [Real.log_div hTpos.ne' (by positivity)]
    linarith [le_max_right (12 : ℝ) (3 * Real.log (2 * Real.pi))]
  have hev := (Filter.eventually_ge_atTop (max T_bfm 1000)).and
    (hL2_big.and (hL3_15.and (hL3_4.and (hL2_Nbig.and hLT_ratio))))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  exact ⟨T₀, (hT₀ T₀ le_rfl).1, fun T hT => by
    obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := hT₀ T hT
    exact ⟨h1, h2, h3, h4, h5, h6⟩⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `opt_lam_harper_param_pack` at `K_max = 2, C_P = 1, k = 1, C₁ = 16`. -/
example :
    Real.pi / 16 ≤ lamOpt 16 ∧ lamOpt 16 ≤ 1 ∧ 1 ≤ C2Opt 16 ∧ C2Opt 16 ≤ Real.log 16 := by
  have h := (opt_lam_harper_param_pack (K_max := 2) (C_P := 1) (k := 1) (C₁ := 16)
    one_pos (by norm_num) (by norm_num) le_rfl).1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end BallotBessel.CZCover
