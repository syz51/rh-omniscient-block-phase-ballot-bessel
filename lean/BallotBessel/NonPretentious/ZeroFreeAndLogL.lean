/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.NonPretentious.LogDerivAndZFR
import FormalMath.Zeta23.FromPNTPlus.StrongPNTPrefix

/-!
# Classical & Vinogradov–Korobov Zero-Free Regions and `log ‖L‖` Lower Bound

This file instantiates `zfr_from_disk_growth` and `richert_disk_ratio_bound` to prove:
1. `classical_LFunction_zfr`: classical zero-free region of width `c_cl / log((q + 2)(|t| + 2))`
   for all `q ≥ 1`, all `χ : DirichletCharacter ℂ q`, and all `|t| ≥ 5`.
2. `vk_LFunction_zfr`: full Vinogradov–Korobov zero-free region of width
   `c_vk / ((log(|t| + 2))^{2/3} (log log(|t| + 2))^{1/3})` for all `|t| ≥ exp 100`, all `q ≥ 1`
   with `q ≤ (log(|t| + 2))^{1/25}`, and all `χ : DirichletCharacter ℂ q`.
3. `log_L_lower_from_zfr`: unified Borel–Carathéodory + MVT lower bound on
   `Real.log ‖χ.LFunction ((1 + δ : ℝ) + t * I)‖` with exact coefficient `1` on `log(2 / η)` and
   logarithmic dependence on the upper bound `U`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex Real

namespace BallotBessel.NonPretentious

/-- **Classical Zero-Free Region for ALL `L(s, χ)` on `|t| ≥ 5`:**
There exists an absolute constant `c_cl ∈ (0, 1/4]` such that for all `q ≥ 1`, all `χ`, all `|t| ≥ 5`,
and all `σ ≥ 1 - c_cl / Real.log (((q : ℝ) + 2) * (|t| + 2))`: `χ.LFunction (σ + t * I) ≠ 0`. -/
theorem classical_LFunction_zfr :
    ∃ c_cl : ℝ, 0 < c_cl ∧ c_cl ≤ 1 / 4 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {σ t : ℝ},
        5 ≤ |t| →
        1 - c_cl / Real.log (((q : ℝ) + 2) * (|t| + 2)) ≤ σ →
        χ.LFunction ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
  obtain ⟨C_ζ, hCζ, hzeta⟩ := neg_re_logDeriv_zeta_le
  set M_err : ℝ := 250000000 + 6 * C_ζ
  have hMerr_ge : 250000000 ≤ M_err := by dsimp only [M_err]; linarith
  have hMerr_pos : 0 < M_err := by linarith
  set c_cl : ℝ := 3 / (52 * M_err) * (1 / 4) / 40000
  have hc_pos : 0 < c_cl := by dsimp only [c_cl]; positivity
  have hc_le : c_cl ≤ 1 / 4 := by
    dsimp only [c_cl]
    have h1 : 3 / (52 * M_err) ≤ 3 / (52 * 250000000) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  refine ⟨c_cl, hc_pos, hc_le, fun q _ χ σ t ht hσ hzero => ?_⟩
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  set R : ℝ := 1 / 4
  have hR_pos : 0 < R := by dsimp only [R]; norm_num
  have hR_le : R ≤ 1 / 4 := le_refl _
  set B : ℝ := (4 / R) * 100 * Real.exp 80 * (q : ℝ) *
    (3 * (|t| + 2)) ^ (10000 * R ^ (3 / 2 : ℝ)) * Real.log (3 * (|t| + 2))
  have hlog3t : 2 ≤ Real.log (3 * (|t| + 2)) := by
    have he2 : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (by linarith only [ht, he2] : Real.exp 2 ≤ 3 * (|t| + 2))
  have hB2 : 2 ≤ B := by
    have h1 : (1 : ℝ) ≤ Real.exp 80 := Real.one_le_exp (by norm_num)
    set P_t : ℝ := (3 * (|t| + 2)) ^ (10000 * R ^ (3 / 2 : ℝ))
    have h2 : (1 : ℝ) ≤ P_t := Real.one_le_rpow (by linarith) (by positivity)
    have h4R : (4 / R) * 100 = 1600 := by dsimp only [R]; norm_num
    have hprod1 : 1 ≤ Real.exp 80 * (q : ℝ) := by nlinarith only [h1, hqR]
    have hprod2 : 1 ≤ (Real.exp 80 * (q : ℝ)) * P_t := by nlinarith only [hprod1, h2]
    have hprod3 : 2 ≤ (Real.exp 80 * (q : ℝ) * P_t) * Real.log (3 * (|t| + 2)) := by
      nlinarith only [hprod2, hlog3t]
    have hBrew : B = ((4 / R) * 100) * (Real.exp 80 * (q : ℝ) * P_t * Real.log (3 * (|t| + 2))) := by
      dsimp only [B, P_t]; ring
    rw [hBrew, h4R]; linarith only [hprod3]
  have h2t_abs : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hzfr := zfr_from_disk_growth χ hCζ hzeta hR_pos hR_le hB2 ht
    (fun w hw => richert_disk_ratio_bound χ hR_pos hR_le ht le_rfl (by linarith) hw)
    (fun w hw => richert_disk_ratio_bound (χ ^ 2) hR_pos hR_le ht (by linarith) (by linarith) hw)
    hzero
  have hlogB_le : Real.log B ≤ 20000 * Real.log (((q : ℝ) + 2) * (|t| + 2)) := by
    have hR32 : R ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) (by dsimp only [R]; norm_num) (by norm_num)
    have hlogL_pos : 0 < Real.log (3 * (|t| + 2)) := by linarith
    have hlog_eq : Real.log B =
        Real.log ((4 / R) * 100 * Real.exp 80) + Real.log (q : ℝ) +
        (10000 * R ^ (3 / 2 : ℝ)) * Real.log (3 * (|t| + 2)) + Real.log (Real.log (3 * (|t| + 2))) := by
      dsimp only [B]
      rw [Real.log_mul (by positivity) hlogL_pos.ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by linarith)]
    have hc1 : Real.log ((4 / R) * 100 * Real.exp 80) ≤ 88 := by
      have h1600 : (4 / R) * 100 ≤ Real.exp 8 := by dsimp only [R]; linarith only [exp_eight_ge]
      have hprod : (4 / R) * 100 * Real.exp 80 ≤ Real.exp 88 := by
        calc (4 / R) * 100 * Real.exp 80 ≤ Real.exp 8 * Real.exp 80 :=
              mul_le_mul_of_nonneg_right h1600 (Real.exp_pos _).le
          _ = Real.exp 88 := by rw [← Real.exp_add]; norm_num
      simpa [Real.log_exp] using Real.log_le_log (by positivity) hprod
    have hlog_ll : Real.log (Real.log (3 * (|t| + 2))) ≤ Real.log (3 * (|t| + 2)) :=
      (Real.log_le_sub_one_of_pos hlogL_pos).trans (by linarith)
    have hlog3 : Real.log (3 * (|t| + 2)) ≤ Real.log (((q : ℝ) + 2) * (|t| + 2)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have hlogq : Real.log (q : ℝ) ≤ Real.log (((q : ℝ) + 2) * (|t| + 2)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have hlogqt_ge2 : 2 ≤ Real.log (((q : ℝ) + 2) * (|t| + 2)) := hlog3t.trans hlog3
    rw [hlog_eq]
    have hpow_le : (10000 * R ^ (3 / 2 : ℝ)) * Real.log (3 * (|t| + 2)) ≤
        10000 * Real.log (3 * (|t| + 2)) := by nlinarith only [hR32, hlogL_pos]
    linarith only [hc1, hlogq, hpow_le, hlog_ll, hlog3, hlogqt_ge2]
  have hlogqt_pos : 0 < Real.log (((q : ℝ) + 2) * (|t| + 2)) := by
    have : 2 ≤ Real.log (((q : ℝ) + 2) * (|t| + 2)) :=
      hlog3t.trans (Real.log_le_log (by linarith) (by nlinarith))
    linarith
  have hstrict : c_cl / Real.log (((q : ℝ) + 2) * (|t| + 2)) <
      3 / (52 * M_err) * R / Real.log B := by
    have h1 : 3 / (52 * M_err) * R / (20000 * Real.log (((q : ℝ) + 2) * (|t| + 2))) ≤
        3 / (52 * M_err) * R / Real.log B :=
      div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by linarith : 1 < B)) hlogB_le
    have h2 : c_cl / Real.log (((q : ℝ) + 2) * (|t| + 2)) <
        3 / (52 * M_err) * R / (20000 * Real.log (((q : ℝ) + 2) * (|t| + 2))) := by
      have hp : 0 < 3 / (52 * M_err) * R / Real.log (((q : ℝ) + 2) * (|t| + 2)) := by positivity
      have heq1 : c_cl / Real.log (((q : ℝ) + 2) * (|t| + 2)) =
          (3 / (52 * M_err) * R / Real.log (((q : ℝ) + 2) * (|t| + 2))) / 40000 := by
        dsimp only [c_cl, R]; ring
      have heq2 : 3 / (52 * M_err) * R / (20000 * Real.log (((q : ℝ) + 2) * (|t| + 2))) =
          (3 / (52 * M_err) * R / Real.log (((q : ℝ) + 2) * (|t| + 2))) / 20000 := by
        ring
      rw [heq1, heq2]; linarith only [hp]
    exact h2.trans_le h1
  linarith only [hσ, hzfr, hstrict]

/-- **Vinogradov–Korobov Zero-Free Region (`vk_LFunction_zfr`):**
There exists an absolute constant `c_vk ∈ (0, 1/4]` such that for all `|t| ≥ Real.exp 100`,
all `q ≥ 1` with `(q : ℝ) ≤ (Real.log (|t| + 2)) ^ (1 / 25 : ℝ)`, all `χ : DirichletCharacter ℂ q`,
and all `σ ≥ 1 - c_vk / ((Real.log (|t| + 2)) ^ (2 / 3 : ℝ) * (Real.log (Real.log (|t| + 2))) ^ (1 / 3 : ℝ))`:
`χ.LFunction ((σ : ℂ) + (t : ℂ) * I) ≠ 0`. -/
theorem vk_LFunction_zfr :
    ∃ c_vk : ℝ, 0 < c_vk ∧ c_vk ≤ 1 / 4 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {σ t : ℝ},
        Real.exp 100 ≤ |t| →
        (q : ℝ) ≤ (Real.log (|t| + 2)) ^ (1 / 25 : ℝ) →
        1 - c_vk / ((Real.log (|t| + 2)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (|t| + 2))) ^ (1 / 3 : ℝ)) ≤ σ →
        χ.LFunction ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
  obtain ⟨C_ζ, hCζ, hzeta⟩ := neg_re_logDeriv_zeta_le
  set M_err : ℝ := 250000000 + 6 * C_ζ
  have hMerr_ge : 250000000 ≤ M_err := by dsimp only [M_err]; linarith
  have hMerr_pos : 0 < M_err := by linarith
  set c_vk : ℝ := 3 / (52 * M_err) * (1 / 1000) / 100
  have hc_pos : 0 < c_vk := by dsimp only [c_vk]; positivity
  have hc_le : c_vk ≤ 1 / 4 := by
    dsimp only [c_vk]
    have h1 : 3 / (52 * M_err) ≤ 3 / (52 * 250000000) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  refine ⟨c_vk, hc_pos, hc_le, fun q _ χ σ t ht hq hσ hzero => ?_⟩
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have ht5 : 5 ≤ |t| := by
    have h100 : (5 : ℝ) ≤ Real.exp 100 :=
      (by linarith only [exp_three_ge] : (5 : ℝ) ≤ Real.exp 3).trans (Real.exp_le_exp.mpr (by norm_num))
    linarith
  set L : ℝ := Real.log (|t| + 2)
  set LL : ℝ := Real.log L
  have hL_ge : 100 ≤ L := by
    have h1 : Real.exp 100 ≤ |t| + 2 := by linarith
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 100) h1
  have hL_pos : 0 < L := by linarith
  have hLL_ge : 4 ≤ LL := by
    have h1 : Real.exp 4 ≤ L := by
      have hexp4_le : Real.exp 4 ≤ 100 := by
        rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
        have he2 : Real.exp 2 ≤ 9 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
        nlinarith [Real.exp_pos 2]
      linarith
    simpa [LL, Real.log_exp] using Real.log_le_log (Real.exp_pos 4) h1
  have hLL_pos : 0 < LL := by linarith
  have hLL_lt_L : LL ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
  set R : ℝ := (1 / 1000 : ℝ) * (LL / L) ^ (2 / 3 : ℝ)
  have hR_pos : 0 < R := by positivity
  have hR_le : R ≤ 1 / 4 := by
    have h1 : (LL / L) ^ (2 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hL_pos).mpr hLL_lt_L) (by norm_num)
    dsimp only [R]; linarith
  set B : ℝ := (4 / R) * 100 * Real.exp 80 * (q : ℝ) *
    (3 * (|t| + 2)) ^ (10000 * R ^ (3 / 2 : ℝ)) * Real.log (3 * (|t| + 2))
  have hlog3t_eq : Real.log (3 * (|t| + 2)) = Real.log 3 + L :=
    Real.log_mul (by norm_num) (by linarith)
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) (by linarith only [exp_two_ge] : (3 : ℝ) ≤ Real.exp 2)
  have hlog3t_le : Real.log (3 * (|t| + 2)) ≤ 2 * L := by linarith
  have hlog3t_ge1 : 1 ≤ Real.log (3 * (|t| + 2)) := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  have hB2 : 2 ≤ B := by
    have h1 : (1 : ℝ) ≤ 4 / R := (one_le_div hR_pos).mpr (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp 80 := Real.one_le_exp (by norm_num)
    have h3 : (1 : ℝ) ≤ (3 * (|t| + 2)) ^ (10000 * R ^ (3 / 2 : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hp1 : 100 ≤ (4 / R) * 100 := by linarith
    have hp2 : 100 ≤ (4 / R) * 100 * Real.exp 80 := by nlinarith only [hp1, h2]
    have hp3 : 100 ≤ (4 / R) * 100 * Real.exp 80 * (q : ℝ) := by nlinarith only [hp2, hqR]
    have hp4 : 100 ≤ (4 / R) * 100 * Real.exp 80 * (q : ℝ) *
        (3 * (|t| + 2)) ^ (10000 * R ^ (3 / 2 : ℝ)) := by nlinarith only [hp3, h3]
    dsimp only [B]; nlinarith only [hp4, hlog3t_ge1]
  have h2t_abs : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hzfr := zfr_from_disk_growth χ hCζ hzeta hR_pos hR_le hB2 ht5
    (fun w hw => richert_disk_ratio_bound χ hR_pos hR_le ht5 le_rfl (by linarith) hw)
    (fun w hw => richert_disk_ratio_bound (χ ^ 2) hR_pos hR_le ht5 (by linarith) (by linarith) hw)
    hzero
  -- Bound `Real.log B ≤ 40 * LL`:
  have hlogB_le : Real.log B ≤ 40 * LL := by
    have hlog_eq : Real.log B =
        Real.log (4 / R) + Real.log (100 * Real.exp 80) + Real.log (q : ℝ) +
        (10000 * R ^ (3 / 2 : ℝ)) * Real.log (3 * (|t| + 2)) + Real.log (Real.log (3 * (|t| + 2))) := by
      dsimp only [B]
      rw [Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by linarith)]
      rw [show Real.log (100 * Real.exp 80) = Real.log 100 + Real.log (Real.exp 80) from
        Real.log_mul (by norm_num) (Real.exp_pos _).ne']
      ring
    have h1 : Real.log (4 / R) ≤ 10 + LL := by
      have h4R : 4 / R = 4000 * (L / LL) ^ (2 / 3 : ℝ) := by
        dsimp only [R]
        rw [div_mul_eq_div_div, div_eq_mul_inv (4 / (1 / 1000 : ℝ)),
          ← Real.inv_rpow (by positivity), inv_div]
        ring
      rw [h4R, Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity),
        Real.log_div hL_pos.ne' hLL_pos.ne']
      have h4000 : Real.log 4000 ≤ 10 := by
        simpa [Real.log_exp] using Real.log_le_log (by norm_num)
          (by linarith only [exp_ten_ge] : (4000 : ℝ) ≤ Real.exp 10)
      have hlogLL : 0 ≤ Real.log LL := Real.log_nonneg (by linarith)
      linarith
    have h2 : Real.log (100 * Real.exp 80) ≤ 88 := by
      have h100 : (100 : ℝ) ≤ Real.exp 8 := by linarith only [exp_eight_ge]
      have hprod : 100 * Real.exp 80 ≤ Real.exp 88 := by
        calc 100 * Real.exp 80 ≤ Real.exp 8 * Real.exp 80 :=
              mul_le_mul_of_nonneg_right h100 (Real.exp_pos _).le
          _ = Real.exp 88 := by rw [← Real.exp_add]; norm_num
      simpa [Real.log_exp] using Real.log_le_log (by positivity) hprod
    have h3 : Real.log (q : ℝ) ≤ LL := by
      have h := Real.log_le_log (by linarith) hq
      rw [Real.log_rpow hL_pos] at h
      linarith
    have h4 : (10000 * R ^ (3 / 2 : ℝ)) * Real.log (3 * (|t| + 2)) ≤ 2 * LL := by
      have hR32 : R ^ (3 / 2 : ℝ) ≤ (1 / 10000) * (LL / L) := by
        dsimp only [R]
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
          show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsq : ((1 / 1000 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((1 / 1000 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
            show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) (3 / 2 : ℝ)]
      calc (10000 * R ^ (3 / 2 : ℝ)) * Real.log (3 * (|t| + 2))
          ≤ (10000 * ((1 / 10000) * (LL / L))) * (2 * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR32 (by norm_num)) hlog3t_le (by positivity) (by positivity)
        _ = 2 * LL := by field_simp [hL_pos.ne']
    have h5 : Real.log (Real.log (3 * (|t| + 2))) ≤ 2 * LL := by
      have h := Real.log_le_log (by linarith) hlog3t_le
      rw [Real.log_mul (by norm_num) hL_pos.ne'] at h
      have hlog2 : Real.log 2 ≤ 1 := by
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1)
      linarith
    rw [hlog_eq]; linarith
  have hpow_comb : (LL / L) ^ (2 / 3 : ℝ) / LL = 1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by
    rw [Real.div_rpow hLL_pos.le hL_pos.le, div_div]
    have hLL_split : L ^ (2 / 3 : ℝ) * LL = LL ^ (2 / 3 : ℝ) * (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by
      calc L ^ (2 / 3 : ℝ) * LL = L ^ (2 / 3 : ℝ) * LL ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (2 / 3 : ℝ) * (LL ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by
            rw [← Real.rpow_add hLL_pos]; norm_num
        _ = LL ^ (2 / 3 : ℝ) * (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by ring
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul]
    exact hLL_split.symm
  have hstrict : c_vk / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) <
      3 / (52 * M_err) * R / Real.log B := by
    have h1 : 3 / (52 * M_err) * R / (40 * LL) ≤
        3 / (52 * M_err) * R / Real.log B :=
      div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by linarith : 1 < B)) hlogB_le
    have h2 : 3 / (52 * M_err) * R / (40 * LL) =
        (3 / (52 * M_err) * (1 / 1000) / 40) / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by
      dsimp only [R]
      calc 3 / (52 * M_err) * ((1 / 1000 : ℝ) * (LL / L) ^ (2 / 3 : ℝ)) / (40 * LL)
          = (3 / (52 * M_err) * (1 / 1000) / 40) * ((LL / L) ^ (2 / 3 : ℝ) / LL) := by ring
        _ = (3 / (52 * M_err) * (1 / 1000) / 40) * (1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))) := by
            rw [hpow_comb]
        _ = _ := by ring
    have h3 : c_vk < 3 / (52 * M_err) * (1 / 1000) / 40 := by
      dsimp only [c_vk]
      have hp : 0 < 3 / (52 * M_err) * (1 / 1000 : ℝ) := by positivity
      linarith
    exact (div_lt_div_of_pos_right h3 (by positivity)).trans_le (h2 ▸ h1)
  linarith only [hσ, hzfr, hstrict]

/-! ### Part 3: Borel–Carathéodory + MVT Lower Bound for `log ‖L(1 + δ + it, χ)‖` -/

/-- **Unified `log ‖L(1 + δ + it, χ)‖` lower bound from a zero-free disk (`log_L_lower_from_zfr`):**
Given `0 < η ≤ 1/4`, `0 < δ ≤ 1`, `1 ≤ U`, `|t| ≥ 5`, and a zero-free disk
`closedBall ((1 + η/4) + t*I) (3*η/4)` on which `‖χ.LFunction w‖ ≤ Real.exp U`, we obtain:
`-(Real.log (2 / η) + Real.log (576 * (U + Real.log (8 / η))) + 1) ≤ Real.log ‖χ.LFunction ((1 + δ) + t * I)‖`.
Crucially, the coefficient on `log(2 / η)` is **1** and the dependence on `U` is **logarithmic**! -/
theorem log_L_lower_from_zfr {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {η δ U t : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hU : 1 ≤ U) (ht : 5 ≤ |t|)
    (hnz : ∀ w ∈ Metric.closedBall (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I) (3 * η / 4), χ.LFunction w ≠ 0)
    (hub : ∀ w ∈ Metric.closedBall (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I) (3 * η / 4),
      ‖χ.LFunction w‖ ≤ Real.exp U) :
    -(Real.log (2 / η) + Real.log (576 * (U + Real.log (8 / η))) + 1) ≤
      Real.log ‖χ.LFunction (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  set M : ℝ := U + Real.log (8 / η)
  have h8η : Real.exp 1 ≤ 8 / η := by
    have h32 : (32 : ℝ) ≤ 8 / η := (le_div_iff₀ hη_pos).mpr (by linarith)
    linarith [Real.exp_one_lt_d9]
  have hlog8η : 1 ≤ Real.log (8 / η) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h8η
  have hM_ge2 : 2 ≤ M := by dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  set η₁ : ℝ := η / (576 * M)
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₁_le : η₁ ≤ η / 4 := by
    dsimp only [η₁]
    exact div_le_div_of_nonneg_left hη_pos.le (by norm_num) (by linarith)
  have hlog2η₁ : Real.log (2 / η₁) = Real.log (2 / η) + Real.log (576 * M) := by
    have hrew : 2 / η₁ = (2 / η) * (576 * M) := by dsimp only [η₁]; field_simp [hη_pos.ne', hM_pos.ne']
    rw [hrew, Real.log_mul (by positivity) (by positivity)]
  by_cases hbig : η₁ ≤ δ
  · have hlow := norm_LFunction_ge_of_one_lt_re χ hδ_pos hδ_le (t := t)
    have hlow' : η₁ / 2 ≤ ‖χ.LFunction (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ := by linarith
    have hlog := Real.log_le_log (by positivity) hlow'
    rw [show η₁ / 2 = (2 / η₁)⁻¹ by field_simp [hη₁_pos.ne'], Real.log_inv, hlog2η₁] at hlog
    linarith
  · push Not at hbig
    set s₀ : ℂ := ((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I
    set B_fn : ℂ → ℂ := fun z => χ.LFunction (s₀ + z)
    have hB_an : AnalyticOnNhd ℂ B_fn (Metric.closedBall (0 : ℂ) (3 * η / 4)) := by
      intro z hz
      have hz_ne1 : s₀ + z ≠ 1 := by
        intro h1
        have hzn : ‖z‖ ≤ 3 * η / 4 := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
        have him : |t| ≤ ‖z‖ := by
          have : z.im = -t := by
            have := congrArg Complex.im h1; simp [s₀] at this; linarith
          simpa [this, abs_neg] using Complex.abs_im_le_norm z
        linarith
      have hdon : DifferentiableOn ℂ χ.LFunction {(1 : ℂ)}ᶜ := fun w hw =>
        (χ.differentiableAt_LFunction w (Or.inl (Set.mem_compl_singleton_iff.mp hw))).differentiableWithinAt
      have hLa : AnalyticAt ℂ χ.LFunction (s₀ + z) :=
        hdon.analyticOnNhd isOpen_ne (s₀ + z) (Set.mem_compl_singleton_iff.mpr hz_ne1)
      exact hLa.comp (analyticAt_const.add analyticAt_id)
    have hB_nz : ∀ z ∈ Metric.closedBall (0 : ℂ) (3 * η / 4), B_fn z ≠ 0 := fun z hz =>
      hnz (s₀ + z) (by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz)
    obtain ⟨J, hJ_an, hJ0, _, hJ_re⟩ :=
      LogOfAnalyticFunction (r := η / 2) (R := 3 * η / 4) (by linarith) (by linarith) hB_an hB_nz
    have hs₀_low : η / 8 ≤ ‖B_fn 0‖ := by
      have h := norm_LFunction_ge_of_one_lt_re χ (δ := η / 4) (t := t) (by linarith) (by linarith)
      simpa [B_fn, s₀] using (by linarith : η / 8 ≤ (η / 4) / 2).trans h
    have hJ_re_le : ∀ z ∈ Metric.ball (0 : ℂ) (3 * η / 4), (J z).re ≤ M := by
      intro z hz
      rw [← hJ_re z hz]
      have hz_cl : s₀ + z ∈ Metric.closedBall s₀ (3 * η / 4) := by
        simpa [Metric.mem_closedBall, Complex.dist_eq] using Metric.ball_subset_closedBall hz
      have h1 : Real.log ‖B_fn z‖ ≤ U := by
        have hpos : 0 < ‖B_fn z‖ := norm_pos_iff.mpr (hB_nz z (Metric.ball_subset_closedBall hz))
        simpa [Real.log_exp] using Real.log_le_log hpos (hub (s₀ + z) hz_cl)
      have h2 : -Real.log ‖B_fn 0‖ ≤ Real.log (8 / η) := by
        have h := Real.log_le_log (by positivity) hs₀_low
        rw [show η / 8 = (8 / η)⁻¹ by field_simp [hη_pos.ne'], Real.log_inv] at h
        linarith
      dsimp only [M]; linarith
    have hJ_deriv_bnd : ∀ z ∈ Metric.closedBall (0 : ℂ) (η / 2), ‖deriv J z‖ ≤ 576 * M / η := by
      intro z hz
      have hbc := BorelCaratheodoryDeriv hM_pos (by linarith : 0 < η / 2) (by linarith : η / 2 < 3 * η / 4)
        hJ_an.analyticOn hJ0 hJ_re_le hz
      have heq : 16 * M * (3 * η / 4) ^ 2 / (3 * η / 4 - η / 2) ^ 3 = 576 * M / η := by
        field_simp [hη_pos.ne']; ring
      rwa [heq] at hbc
    let g : ℝ → ℂ := fun u => J (((u - η / 4 : ℝ) : ℂ))
    have hg_diff : ∀ u ∈ Set.Icc δ η₁,
        HasDerivAt g (deriv J (((u - η / 4 : ℝ) : ℂ))) u := by
      intro u hu
      have hball : (((u - η / 4 : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) (3 * η / 4) := by
        rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith [hu.2])]
        linarith [hu.1]
      have hJd : HasDerivAt J (deriv J (((u - η / 4 : ℝ) : ℂ))) (((u - η / 4 : ℝ) : ℂ)) :=
        (hJ_an _ hball).differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => x - η / 4) 1 u := by
        simpa using (hasDerivAt_id u).sub_const (η / 4)
      simpa [g, Function.comp_def] using hJd.comp_ofReal.scomp u hlin
    have hg_bound : ∀ u ∈ Set.Icc δ η₁, ‖deriv g u‖ ≤ 576 * M / η := by
      intro u hu
      rw [(hg_diff u hu).deriv]
      refine hJ_deriv_bnd _ ?_
      rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [hu.2])]
      linarith [hu.1]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hg_diff u hu).differentiableAt) hg_bound (convex_Icc δ η₁)
      ⟨hbig.le, le_refl η₁⟩ ⟨le_refl δ, hbig.le⟩
    have hdiff_le1 : ‖g δ - g η₁‖ ≤ 1 := by
      calc ‖g δ - g η₁‖ ≤ (576 * M / η) * ‖δ - η₁‖ := hmvt
        _ = (576 * M / η) * (η₁ - δ) := by rw [Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
        _ ≤ (576 * M / η) * η₁ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 := by dsimp only [η₁]; field_simp [hη_pos.ne', hM_pos.ne']
    have hre_diff : |(g δ).re - (g η₁).re| ≤ 1 := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hdiff_le1
    have hball_δ : (((δ - η / 4 : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) (3 * η / 4) := by
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      linarith
    have hball_η₁ : (((η₁ - η / 4 : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) (3 * η / 4) := by
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      linarith
    have hre_δ := hJ_re _ hball_δ
    have hre_η₁ := hJ_re _ hball_η₁
    have hBδ : B_fn (((δ - η / 4 : ℝ) : ℂ)) = χ.LFunction (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) := by
      dsimp only [B_fn, s₀]; congr 1; push_cast; ring
    have hBη₁ : B_fn (((η₁ - η / 4 : ℝ) : ℂ)) = χ.LFunction (((1 + η₁ : ℝ) : ℂ) + (t : ℂ) * I) := by
      dsimp only [B_fn, s₀]; congr 1; push_cast; ring
    rw [hBδ] at hre_δ
    rw [hBη₁] at hre_η₁
    have hlow_η₁ : -Real.log (2 / η₁) ≤ Real.log ‖χ.LFunction (((1 + η₁ : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
      have h := norm_LFunction_ge_of_one_lt_re χ hη₁_pos (by linarith) (t := t)
      have hlog := Real.log_le_log (by positivity) h
      rwa [show η₁ / 2 = (2 / η₁)⁻¹ by field_simp [hη₁_pos.ne'], Real.log_inv] at hlog
    dsimp only [g] at hre_diff
    rw [← hre_δ, ← hre_η₁] at hre_diff
    rw [hlog2η₁] at hlow_η₁
    linarith [(abs_le.mp hre_diff).1]

/-- Non-vacuity witness for `ZeroFreeAndLogL`. -/
example : ∃ c_cl : ℝ, 0 < c_cl ∧ c_cl ≤ 1 / 4 ∧
    (1 : DirichletCharacter ℂ 1).LFunction ((1 : ℂ) + (10 : ℂ) * I) ≠ 0 := by
  obtain ⟨c_cl, hpos, hle, hz⟩ := classical_LFunction_zfr
  exact ⟨c_cl, hpos, hle, hz 1 1 (σ := 1) (t := 10) (by norm_num) (by
    have hpos_log : 0 < Real.log (((1 : ℝ) + 2) * (|(10 : ℝ)| + 2)) :=
      Real.log_pos (by norm_num)
    have : 0 ≤ c_cl / Real.log (((1 : ℝ) + 2) * (|(10 : ℝ)| + 2)) := by positivity
    linarith)⟩

end BallotBessel.NonPretentious
