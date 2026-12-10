/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TwoSidedNetMarkov
import BallotBessel.ChowlaShell.TwoSidedNetTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous 2-Sided `TT25` Plancherel Shell Covariance (`TwoSidedShellCovariance`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) simultaneous
2-sided Plancherel shell covariance theorem (`Verified Spec #16224`):
- `tt25_two_sided_shell_covariance`: for any `0 < a < b` and `M_V`-bounded `L_V`-Lipschitz
  continuous `V` on `[a, b]`, there exist `β, c', C' > 0` and `X₀ ≥ 16` such that for all
  `X ≥ X₀`, there is ONE measurable exceptional set `E ⊆ [√X, X]` of logarithmic density
  `≤ C' (log X)^{-c'}` outside which simultaneously for ALL `ω₁, ω₂ ∈ [2, β log log X]`:
  `‖(1/T₀) ∫_ℝ W(t/T₀) D_sh(t; ω₁) conj(D_sh(t; ω₂)) dt - (6/π²) shellInnerProd a b V ω₁ ω₂‖ ≤ C' (log T₀)^{-c'}`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
open HardGapBarrier1.ShellLowerBound

noncomputable section

set_option maxHeartbeats 800000 in
/-- **Simultaneous 2-Sided `TT25` Plancherel Shell Covariance (`tt25_two_sided_shell_covariance`):**
Unconditionally (`Bucket B = 0`, zero `RiemannHypothesis`), for any `0 < a < b` and `M_V`-bounded
`L_V`-Lipschitz continuous `V` on `[a, b]`, there exist `β > 0`, `c' > 0`, `C' > 0`, `X₀ ≥ 16`
such that for all `X ≥ X₀`, there is ONE measurable exceptional set `E ⊆ [√X, X]` with logarithmic
density `(1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c')` outside which
simultaneously for ALL `ω₁, ω₂ ∈ [2, β * Real.log (Real.log X)]`:
`‖(1/T₀) ∫_ℝ W(t/T₀) D_sh(t; ω₁) conj(D_sh(t; ω₂)) dt - (6/π²) shellInnerProd a b V ω₁ ω₂‖ ≤ C' * (Real.log T₀) ^ (-c')`. -/
theorem tt25_two_sided_shell_covariance {a b M_V L_V : ℝ}
    (ha : 0 < a) (hab : a < b) (hMV : 0 ≤ M_V) (hLV : 0 ≤ L_V)
    {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc a b))
    (hV_bd : ∀ x ∈ Set.Icc a b, |V x| ≤ M_V)
    (hV_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |V x - V y| ≤ L_V * |x - y|) :
    ∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {ω₁ ω₂ : ℝ},
              ω₁ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
              ω₂ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
                ‖(((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
                    (fejerWindowShifted (t / T₀) : ℂ) *
                      shellPolyWeight a b V ω₁ T₀ t *
                      starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t)) -
                  (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁ ω₂ : ℝ) : ℂ)‖ ≤
                  C' * (Real.log T₀) ^ (-c') := by
  have hb_pos : 0 < b := lt_trans ha hab
  obtain ⟨c_ch, C_ch, X₀_ch, hc_ch, hC_ch, hX₀_ch, hAvg_ch⟩ := tt25_log_avg_mu_chowla
  set c₁ : ℝ := min c_ch (1 / 2)
  have hc1_pos : 0 < c₁ := lt_min hc_ch (by norm_num)
  have hc1_le_c : c₁ ≤ c_ch := min_le_left _ _
  have hc1_le_half : c₁ ≤ 1 / 2 := min_le_right _ _
  set β : ℝ := c₁ / 40
  set c' : ℝ := c₁ / 40
  have hβ_pos : 0 < β := by positivity
  have hc'_pos : 0 < c' := by positivity
  have hlogba_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  set K_log : ℝ := |Real.log (a / (2 * Real.pi))| + |Real.log (b / (2 * Real.pi))| + 6
  set C_abel_avg : ℝ := 4 * C_ch + 32 * K_log + 36
  set K_diag : ℝ := 24 * (M_V ^ 2 + 2 * M_V * L_V * b * (b / a)) * (b / a) ^ 2
  set K_tail : ℝ := 4 * M_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2)
  set K_bnd : ℝ := 8 * M_V ^ 2 * (2 * Real.pi / a)
  set K_small : ℝ := 2 * (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2
  set C_lip : ℝ := 2 * (2 * M_V ^ 2 + 2 * M_V * L_V * b * Real.log (b / a))
  set C_l2 : ℝ := 2 * Real.sqrt (M_V ^ 2 * (Real.log (b / a) + 2)) *
    Real.sqrt (6 * M_V ^ 2 + 4 * L_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2))
  set C' : ℝ := max (16 * C_abel_avg) (K_diag + K_tail + K_bnd + K_small + C_lip + 2 * C_l2 * (3 + 30 * b) + 1)
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set L₀ : ℝ := max (Real.exp (2 / β))
    (max (Real.exp (10 / c₁))
      (max (1000 * (2 * Real.pi / a + b / (2 * Real.pi) + 1) + 100) 100))
  set X₀ : ℝ := max X₀_ch (Real.exp L₀)
  have hL0_ge100 : 100 ≤ L₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hX0_ge16 : 16 ≤ X₀ := hX₀_ch.trans (le_max_left _ _)
  refine ⟨β, c', C', X₀, hβ_pos, hc'_pos, hC'_pos, hX0_ge16, ?_⟩
  intro X hX
  have hX_ch : X₀_ch ≤ X := (le_max_left _ _).trans hX
  have hX_exp : Real.exp L₀ ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_exp
  have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  set L : ℝ := Real.log X
  have hL_ge_L0 : L₀ ≤ L := by simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX_exp
  have hL_ge100 : 100 ≤ L := hL0_ge100.trans hL_ge_L0
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_ge_exp : Real.exp (2 / β) ≤ L := (le_max_left _ _).trans hL_ge_L0
  have hL_ge_exp10 : Real.exp (10 / c₁) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge_L0
  have hL_ge_ab : 1000 * (2 * Real.pi / a + b / (2 * Real.pi) + 1) + 100 ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge_L0
  have hsqX_ge : L ^ 4 / 384 ≤ Real.sqrt X := by
    have h1 := pow4_div_exp_le (L / 2) (by linarith)
    have hexp_sq : Real.exp (L / 2) = Real.sqrt X := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_log hX_pos, ← Real.exp_mul]; congr 1; ring
    rw [hexp_sq] at h1; linarith [show (L / 2) ^ 4 / 24 = L ^ 4 / 384 by ring]
  have hlogL_le_sq : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
    have h2 : Real.log (Real.sqrt L) = Real.log L / 2 := by rw [Real.log_sqrt hL_pos.le]
    linarith
  have hinv_sqL_le : 1 / Real.sqrt L ≤ L ^ (-c₁) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hL_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
  have hinv_L_le : 1 / L ≤ L ^ (-c₁) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
  -- Net & truncation parameters
  set Ω_max : ℝ := β * Real.log L
  have hΩ_ge2 : 2 ≤ Ω_max := by
    have hlog := Real.log_le_log (Real.exp_pos _) hL_ge_exp
    rw [Real.log_exp] at hlog
    dsimp only [Ω_max]; rw [← div_le_iff₀' hβ_pos]; exact hlog
  have hexp_Ω : Real.exp Ω_max = L ^ β := by
    dsimp only [Ω_max]; rw [Real.rpow_def_of_pos hL_pos, mul_comm]
  set δ : ℝ := L ^ (-c₁ / 10)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hL_pos _
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL_ge1 (by linarith)
  set N_net : ℕ := ⌊Ω_max / δ⌋₊ + 1
  have hN_net_le : (N_net : ℝ) ≤ 4 * L ^ (c₁ / 9) := by
    have hlog90 : Real.log L ≤ (90 / c₁) * L ^ (c₁ / 90) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (c₁ / 90))
      rw [Real.log_rpow hL_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 90 / c₁ by positivity)
      have h3 : (90 / c₁) * (c₁ / 90 * Real.log L) = Real.log L := by field_simp [hc1_pos.ne']
      linarith [show (90 / c₁) * (L ^ (c₁ / 90) - 1) ≤ (90 / c₁) * L ^ (c₁ / 90) by
        nlinarith [show (0 : ℝ) < 90 / c₁ by positivity]]
    have hΩ_le : Ω_max ≤ (9 / 4) * L ^ (c₁ / 90) := by
      dsimp only [Ω_max, β]
      calc (c₁ / 40) * Real.log L ≤ (c₁ / 40) * ((90 / c₁) * L ^ (c₁ / 90)) :=
            mul_le_mul_of_nonneg_left hlog90 (by positivity)
        _ = (9 / 4) * L ^ (c₁ / 90) := by field_simp [hc1_pos.ne']; ring
    have hdiv_δ : Ω_max / δ ≤ (9 / 4) * L ^ (c₁ / 9) := by
      dsimp only [δ]
      calc Ω_max / L ^ (-c₁ / 10) = Ω_max * L ^ (c₁ / 10) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, show -(-c₁ / 10) = c₁ / 10 by ring]
        _ ≤ ((9 / 4) * L ^ (c₁ / 90)) * L ^ (c₁ / 10) :=
            mul_le_mul_of_nonneg_right hΩ_le (by positivity)
        _ = (9 / 4) * (L ^ (c₁ / 90) * L ^ (c₁ / 10)) := by ring
        _ = (9 / 4) * L ^ (c₁ / 9) := by rw [← Real.rpow_add hL_pos]; congr 2; ring
    have hfl : (N_net : ℝ) ≤ Ω_max / δ + 1 := by
      push_cast [N_net]; linarith [Nat.floor_le (show 0 ≤ Ω_max / δ by positivity)]
    have h1_le : (1 : ℝ) ≤ L ^ (c₁ / 9) := Real.one_le_rpow hL_ge1 (by positivity)
    linarith
  set R_cut : ℕ := ⌊L ^ (c₁ / 10)⌋₊
  have hLc10_ge2 : 2 ≤ L ^ (c₁ / 10) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hL_ge_exp10
    rw [Real.log_exp] at hlog
    have h1 : 1 ≤ (c₁ / 10) * Real.log L := by
      have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ c₁ / 10 by positivity)
      have h2 : (c₁ / 10) * (10 / c₁) = 1 := by field_simp [hc1_pos.ne']
      linarith
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      _ ≤ Real.exp ((c₁ / 10) * Real.log L) := Real.exp_le_exp.mpr h1
      _ = L ^ (c₁ / 10) := by rw [Real.rpow_def_of_pos hL_pos, mul_comm]
  have hR_ge1 : 1 ≤ R_cut := Nat.le_floor (by linarith)
  have hR_le : (R_cut : ℝ) ≤ L ^ (c₁ / 10) := Nat.floor_le (by positivity)
  have hR_ge_half : L ^ (c₁ / 10) / 2 ≤ (R_cut : ℝ) := by linarith [Nat.lt_floor_add_one (L ^ (c₁ / 10))]
  set k : ℕ := ⌊2 * Real.log L / Real.log 2⌋₊ + 1
  have h2k_ge : L ^ 2 ≤ (2 : ℝ) ^ k := by
    have hlt := Nat.lt_floor_add_one (2 * Real.log L / Real.log 2)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 2 * Real.log L ≤ (k : ℝ) * Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_right hlt.le hlog2_pos.le
      rw [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul; push_cast [k]; exact hmul
    calc L ^ 2 = Real.exp (2 * Real.log L) := by
          rw [show (2 : ℝ) * Real.log L = Real.log L * (2 : ℕ) by push_cast; ring,
            ← Real.rpow_def_of_pos hL_pos, Real.rpow_natCast]
      _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = (2 : ℝ) ^ k := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  have h2k_le : (2 : ℝ) ^ k ≤ 2 * L ^ 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
    have h1 : (⌊2 * Real.log L / Real.log 2⌋₊ : ℝ) * Real.log 2 ≤ 2 * Real.log L := by
      have hmul := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ 2 * Real.log L / Real.log 2)) hlog2_pos.le
      rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
    have h2 : (2 : ℝ) ^ (⌊2 * Real.log L / Real.log 2⌋₊) ≤ L ^ 2 := by
      calc (2 : ℝ) ^ (⌊2 * Real.log L / Real.log 2⌋₊)
          = Real.exp ((⌊2 * Real.log L / Real.log 2⌋₊ : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast (2 : ℝ) _, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        _ ≤ Real.exp (2 * Real.log L) := Real.exp_le_exp.mpr h1
        _ = L ^ 2 := by
            rw [show (2 : ℝ) * Real.log L = Real.log L * (2 : ℕ) by push_cast; ring,
              ← Real.rpow_def_of_pos hL_pos, Real.rpow_natCast]
    dsimp only [k]; rw [pow_succ]; linarith
  -- Algebraic domination bounds relating `(a, b)` and `√X`
  have ha_L : 2 * Real.pi / a ≤ L / 1000 := by
    have hnn : 0 ≤ b / (2 * Real.pi) + 1 := by positivity
    linarith only [hL_ge_ab, hnn]
  have hb_L : b / (2 * Real.pi) ≤ L / 1000 := by
    have hnn : 0 ≤ 2 * Real.pi / a + 1 := by positivity
    linarith only [hL_ge_ab, hnn]
  have hL3_le_L4 : L ^ 3 / 500 ≤ L ^ 4 / 384 := by
    have h1 : L ^ 4 / 384 = (L / 384) * L ^ 3 := by ring
    have h2 : (1 / 500 : ℝ) ≤ L / 384 := by linarith only [hL_ge100]
    have h3 : (0 : ℝ) ≤ L ^ 3 := by positivity
    nlinarith only [h1, h2, h3]
  have h2k_sqX : (2 : ℝ) ^ k ≤ (a / (2 * Real.pi)) * Real.sqrt X := by
    rw [show (a / (2 * Real.pi)) * Real.sqrt X = Real.sqrt X / (2 * Real.pi / a) by
      field_simp [ha.ne', Real.pi_ne_zero], le_div_iff₀ (by positivity)]
    have h1 : 2 * L ^ 2 * (2 * Real.pi / a) ≤ 2 * L ^ 2 * (L / 1000) := mul_le_mul_of_nonneg_left ha_L (by positivity)
    have h2 : 2 * L ^ 2 * (L / 1000) = L ^ 3 / 500 := by ring
    exact (mul_le_mul_of_nonneg_right h2k_le (by positivity)).trans ((h1.trans (h2 ▸ hL3_le_L4)).trans hsqX_ge)
  have hcB_sqX : (b / (2 * Real.pi)) * L ^ β ≤ Real.sqrt X := by
    have hLβ : L ^ β ≤ L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL_ge1 (show β ≤ 1 by dsimp only [β]; linarith only [hc1_le_half])
    have h1 : (b / (2 * Real.pi)) * L ^ β ≤ (L / 1000) * L := mul_le_mul hb_L hLβ (by positivity) (by positivity)
    have h2 : (L / 1000) * L ≤ L ^ 3 / 500 := by
      have hsq : 0 ≤ L ^ 2 := sq_nonneg L
      have heq1 : (L / 1000) * L = L ^ 2 / 1000 := by ring
      have heq2 : L ^ 3 / 500 = (L / 500) * L ^ 2 := by ring
      nlinarith only [hL_ge100, hsq, heq1, heq2]
    exact ((h1.trans h2).trans hL3_le_L4).trans hsqX_ge
  have hcA_inv_sqX : 2 * Real.pi / a ≤ Real.sqrt X := by
    have h1 : L / 1000 ≤ L ^ 3 / 500 := by
      have hsq : 10000 ≤ L ^ 2 := by nlinarith only [hL_ge100]
      have heq : L ^ 3 / 500 = (L ^ 2 / 500) * L := by ring
      nlinarith only [hL_ge100, hsq, heq]
    exact ((ha_L.trans h1).trans hL3_le_L4).trans hsqX_ge
  have hX_ge8 : 8 ≤ a * (Real.sqrt X / (2 * Real.pi)) := by
    rw [show a * (Real.sqrt X / (2 * Real.pi)) = Real.sqrt X / (2 * Real.pi / a) by
      field_simp [ha.ne', Real.pi_ne_zero], le_div_iff₀ (by positivity)]
    have h1 : 8 * (L / 1000) ≤ L ^ 3 / 500 := by
      have hsq : 10000 ≤ L ^ 2 := by nlinarith only [hL_ge100]
      have heq : L ^ 3 / 500 = (L ^ 2 / 500) * L := by ring
      nlinarith only [hL_ge100, hsq, heq]
    exact (((mul_le_mul_of_nonneg_left ha_L (by norm_num)).trans h1).trans hL3_le_L4).trans hsqX_ge
  have hinv_a_sqX : 4 * Real.pi / (a * Real.sqrt X) ≤ δ := by
    have h1 : 4 * Real.pi / (a * Real.sqrt X) = 2 * (2 * Real.pi / a) / Real.sqrt X := by ring
    rw [h1]
    have h2 : 2 * (2 * Real.pi / a) / Real.sqrt X ≤ (2 * (L / 1000)) / (L ^ 4 / 384) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha_L (by norm_num)) (by positivity) hsqX_ge
    have h3 : (2 * (L / 1000)) / (L ^ 4 / 384) ≤ 1 / L := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have hsq : 10000 ≤ L ^ 2 := by nlinarith only [hL_ge100]
      have heq1 : 2 * (L / 1000) * L = L ^ 2 / 500 := by ring
      have heq2 : 1 * (L ^ 4 / 384) = (L ^ 2 / 384) * L ^ 2 := by ring
      nlinarith only [hsq, heq1, heq2]
    have h4 : 1 / L ≤ δ := by
      dsimp only [δ]; rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith only [hc1_le_half])
    exact (h2.trans h3).trans h4
  have hdiag_sq : 1 / Real.sqrt (a * Real.sqrt X / (2 * Real.pi)) ≤ L ^ (-c') := by
    have hge_L2 : L ^ 2 ≤ a * Real.sqrt X / (2 * Real.pi) := by
      rw [show a * Real.sqrt X / (2 * Real.pi) = Real.sqrt X / (2 * Real.pi / a) by
        field_simp [ha.ne', Real.pi_ne_zero], le_div_iff₀ (by positivity)]
      have h1 : L ^ 2 * (L / 1000) ≤ L ^ 3 / 500 := by
        have h3 : 0 ≤ L ^ 3 := by positivity
        have heq : L ^ 2 * (L / 1000) = L ^ 3 / 1000 := by ring
        linarith only [h3, heq]
      exact (((mul_le_mul_of_nonneg_left ha_L (sq_nonneg _)).trans h1).trans hL3_le_L4).trans hsqX_ge
    have hsq_ge : L ≤ Real.sqrt (a * Real.sqrt X / (2 * Real.pi)) := by
      simpa [Real.sqrt_sq hL_pos.le] using Real.sqrt_le_sqrt hge_L2
    exact (one_div_le_one_div_of_le hL_pos hsq_ge).trans
      (by rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by dsimp only [c']; linarith only [hc1_le_half]))
  have hbnd_sq : (R_cut : ℝ) ^ 2 / Real.sqrt X ≤ L ^ (-c') := by
    have hR2 : (R_cut : ℝ) ^ 2 ≤ L := by
      calc (R_cut : ℝ) ^ 2 ≤ (L ^ (c₁ / 10)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2
        _ = L ^ (c₁ / 5) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL_pos.le]; congr 1; ring
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith only [hc1_le_half])
        _ = L := Real.rpow_one L
    have h1 : (R_cut : ℝ) ^ 2 / Real.sqrt X ≤ L / (L ^ 4 / 384) :=
      div_le_div₀ (by positivity) hR2 (by positivity) hsqX_ge
    have h2 : L / (L ^ 4 / 384) ≤ 1 / L := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have hsq : 10000 ≤ L ^ 2 := by nlinarith only [hL_ge100]
      have heq : 1 * (L ^ 4 / 384) = (L ^ 2 / 384) * L ^ 2 := by ring
      nlinarith only [hsq, heq]
    exact (h1.trans h2).trans
      (by rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by dsimp only [c']; linarith only [hc1_le_half]))
  -- Construct net grid and invoke `two_sided_net_markov_set`
  let ω_grid : ℕ → ℝ := fun j => min (2 + (j : ℝ) * δ) Ω_max
  have hω_mem : ∀ j : ℕ, ω_grid j ∈ Set.Icc (2 : ℝ) Ω_max := fun j =>
    ⟨le_min (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hδ_pos.le]) hΩ_ge2, min_le_right _ _⟩
  let cA_p : ℕ → ℕ → ℝ := fun j₁ j₂ => max (a * Real.exp (ω_grid j₁)) (a * Real.exp (ω_grid j₂)) / (2 * Real.pi)
  let cB_p : ℕ → ℕ → ℝ := fun j₁ j₂ => min (b * Real.exp (ω_grid j₁)) (b * Real.exp (ω_grid j₂)) / (2 * Real.pi)
  have hcA_lo_any : ∀ j₁ j₂ : ℕ, a / (2 * Real.pi) ≤ cA_p j₁ j₂ := fun j₁ j₂ => by
    dsimp only [cA_p]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have he1 := Real.one_le_exp (show 0 ≤ ω_grid j₁ by linarith [(hω_mem j₁).1])
    exact (by nlinarith : a ≤ a * Real.exp (ω_grid j₁)).trans (le_max_left _ _)
  have hcA_ge_hyp : ∀ j₁ ∈ Finset.range N_net, ∀ j₂ ∈ Finset.range N_net,
      cA_p j₁ j₂ < cB_p j₁ j₂ → 0 < cA_p j₁ j₂ ∧ 1 ≤ cA_p j₁ j₂ * Real.sqrt X := fun j₁ _ j₂ _ _ => by
    have hlo := hcA_lo_any j₁ j₂
    refine ⟨lt_of_lt_of_le (by positivity) hlo, ?_⟩
    have h8 : 8 ≤ cA_p j₁ j₂ * Real.sqrt X := hX_ge8.trans (by
      calc a * (Real.sqrt X / (2 * Real.pi)) = (a / (2 * Real.pi)) * Real.sqrt X := by ring
        _ ≤ cA_p j₁ j₂ * Real.sqrt X := mul_le_mul_of_nonneg_right hlo hsq_pos.le)
    linarith
  have habel_avg : ∀ j₁ ∈ Finset.range N_net, ∀ j₂ ∈ Finset.range N_net,
      cA_p j₁ j₂ < cB_p j₁ j₂ → ∀ h ∈ Finset.Icc 1 R_cut,
      (1 / Real.log X) * ∫ T₀ in Set.Icc (Real.sqrt X) X, abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ / T₀ ≤
        C_abel_avg * L ^ (-c₁) := fun j₁ _ j₂ _ hlt h hh => by
    have hω1 := hω_mem j₁; have hω2 := hω_mem j₂
    have hcA_lo := hcA_lo_any j₁ j₂
    have hcA_pos : 0 < cA_p j₁ j₂ := lt_of_lt_of_le (by positivity) hcA_lo
    have hcB_hi : cB_p j₁ j₂ ≤ (b / (2 * Real.pi)) * L ^ β := by
      dsimp only [cB_p]
      have h1 : min (b * Real.exp (ω_grid j₁)) (b * Real.exp (ω_grid j₂)) ≤ b * Real.exp Ω_max :=
        (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hω1.2) (lt_trans ha hab).le)
      rw [hexp_Ω] at h1
      calc _ ≤ b * L ^ β / (2 * Real.pi) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (b / (2 * Real.pi)) * L ^ β := by ring
    have hcA_hi : cA_p j₁ j₂ ≤ (a / (2 * Real.pi)) * Real.exp Ω_max := by
      dsimp only [cA_p]
      have h1 : max (a * Real.exp (ω_grid j₁)) (a * Real.exp (ω_grid j₂)) ≤ a * Real.exp Ω_max :=
        max_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hω1.2) ha.le)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hω2.2) ha.le)
      calc _ ≤ a * Real.exp Ω_max / (2 * Real.pi) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (a / (2 * Real.pi)) * Real.exp Ω_max := by ring
    have hcB_lo : b / (2 * Real.pi) ≤ cB_p j₁ j₂ := by
      dsimp only [cB_p]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact le_min (by nlinarith [Real.one_le_exp (show 0 ≤ ω_grid j₁ by linarith [hω1.1]), lt_trans ha hab])
        (by nlinarith [Real.one_le_exp (show 0 ≤ ω_grid j₂ by linarith [hω2.1]), lt_trans ha hab])
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh_c : (h : ℝ) ≤ L ^ c_ch :=
      ((by exact_mod_cast (Finset.mem_Icc.mp hh).2 : (h : ℝ) ≤ (R_cut : ℝ)).trans hR_le).trans
        (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith))
    have hAvg_h : (1 / Real.log X) * ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u ≤ C_ch * L ^ (-c₁) :=
      (hAvg_ch hX_ch hh1 hh_c).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith only [hc1_le_c])) hC_ch.le)
    have h2Ω_le : 2 * Ω_max ≤ Real.sqrt L := by
      dsimp only [Ω_max, β]; nlinarith only [hlogL_le_sq, hc1_le_half, Real.log_nonneg hL_ge1]
    have hcB_hi' : cB_p j₁ j₂ ≤ (b / (2 * Real.pi)) * Real.exp Ω_max := by rwa [hexp_Ω]
    have hcB_sqX' : (b / (2 * Real.pi)) * Real.exp Ω_max ≤ Real.sqrt X := by rwa [hexp_Ω]
    exact two_sided_net_abel_avg_step ha hb_pos (hX0_ge16.trans hX) rfl hL_ge100
      h2Ω_le rfl rfl hinv_sqL_le hinv_L_le hsqX_ge ha_L h2k_ge h2k_sqX hcA_inv_sqX hcB_sqX'
      hcA_lo hcA_hi hcB_lo hcB_hi' hlt hAvg_h
  obtain ⟨E, hE_meas, hE_sub, hE_dens0, hE_pt⟩ :=
    two_sided_net_markov_set (hX0_ge16.trans hX) (Real.rpow_pos_of_pos hL_pos (-c₁ / 6))
      (by dsimp only [C_abel_avg, K_log]; positivity) cA_p cB_p hcA_ge_hyp habel_avg
  have hE_dens : (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * L ^ (-c') :=
    hE_dens0.trans (two_sided_dens_step hL_ge1 hc1_pos
      (by dsimp only [C_abel_avg, K_log]; positivity) hC'_pos rfl (le_max_left _ _) hN_net_le hR_le)
  refine ⟨E, hE_meas, hE_sub, hE_dens, ?_⟩
  intro T₀ hT₀ ω₁ ω₂ hω1 hω2
  have hT_pos : 0 < T₀ := lt_of_lt_of_le hsq_pos hT₀.1.1
  set j₁ : ℕ := ⌊(ω₁ - 2) / δ⌋₊
  set j₂ : ℕ := ⌊(ω₂ - 2) / δ⌋₊
  have hj1_lt : j₁ < N_net := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hω1.2]) hδ_pos.le))
  have hj2_lt : j₂ < N_net := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hω2.2]) hδ_pos.le))
  have hdist1 : |ω₁ - ω_grid j₁| ≤ δ := by
    have hle : 2 + (j₁ : ℝ) * δ ≤ ω₁ := by
      have h0 : 0 ≤ (ω₁ - 2) / δ := div_nonneg (by linarith only [hω1.1]) hδ_pos.le
      have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le h0) hδ_pos.le
      rw [div_mul_cancel₀ _ hδ_pos.ne'] at h1; dsimp only [j₁]; linarith only [h1]
    have hgt : ω₁ - δ < 2 + (j₁ : ℝ) * δ := by
      have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((ω₁ - 2) / δ)) hδ_pos
      rw [div_mul_cancel₀ _ hδ_pos.ne'] at h1; dsimp only [j₁]; linarith only [h1]
    rw [show ω_grid j₁ = 2 + (j₁ : ℝ) * δ from min_eq_left (hle.trans hω1.2), abs_of_nonneg (by linarith only [hle])]
    linarith only [hgt]
  have hdist2 : |ω₂ - ω_grid j₂| ≤ δ := by
    have hle : 2 + (j₂ : ℝ) * δ ≤ ω₂ := by
      have h0 : 0 ≤ (ω₂ - 2) / δ := div_nonneg (by linarith only [hω2.1]) hδ_pos.le
      have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le h0) hδ_pos.le
      rw [div_mul_cancel₀ _ hδ_pos.ne'] at h1; dsimp only [j₂]; linarith only [h1]
    have hgt : ω₂ - δ < 2 + (j₂ : ℝ) * δ := by
      have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((ω₂ - 2) / δ)) hδ_pos
      rw [div_mul_cancel₀ _ hδ_pos.ne'] at h1; dsimp only [j₂]; linarith only [h1]
    rw [show ω_grid j₂ = 2 + (j₂ : ℝ) * δ from min_eq_left (hle.trans hω2.2), abs_of_nonneg (by linarith only [hle])]
    linarith only [hgt]
  have hX_T8 : 8 ≤ a * (T₀ / (2 * Real.pi)) :=
    hX_ge8.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hT₀.1.1 (by positivity)) ha.le)
  have hX_min_T : 8 ≤ a * (Real.exp (min (ω_grid j₁) (ω_grid j₂)) * T₀ / (2 * Real.pi)) :=
    hX_T8.trans (by
      have h1 := Real.one_le_exp (le_min (show 0 ≤ ω_grid j₁ by linarith [(hω_mem j₁).1])
        (show 0 ≤ ω_grid j₂ by linarith [(hω_mem j₂).1]))
      calc a * (T₀ / (2 * Real.pi)) = a * (1 * T₀ / (2 * Real.pi)) := by ring
        _ ≤ a * (Real.exp (min (ω_grid j₁) (ω_grid j₂)) * T₀ / (2 * Real.pi)) := by gcongr)
  have hoff := two_sided_off_net_transfer ha hab hMV hLV hT_pos
    (by linarith [hω1.1]) (by linarith [hω2.1])
    (by linarith [(hω_mem j₁).1]) (by linarith [(hω_mem j₂).1])
    hω1.2 hω2.2 (hω_mem j₁).2 (hω_mem j₂).2 hdist1 hdist2 hδ_le1 hX_T8 hV_cont hV_bd hV_lip
  have hfix := two_sided_fixed_pair_bound ha hab hMV hLV hT_pos
    (by linarith [(hω_mem j₁).1]) (by linarith [(hω_mem j₂).1]) hR_ge1 hX_min_T hV_cont hV_bd hV_lip
  have ht4 : (if cA_p j₁ j₂ < cB_p j₁ j₂ then
        K_small * ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ else 0) ≤
      K_small * L ^ (-c') := by
    split_ifs with hlt
    · exact mul_le_mul_of_nonneg_left
        ((hE_pt hT₀ j₁ (Finset.mem_range.mpr hj1_lt) j₂ (Finset.mem_range.mpr hj2_lt) hlt).trans
          (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by dsimp only [c']; linarith only [hc1_pos])))
        (by dsimp only [K_small]; positivity)
    · dsimp only [K_small]; positivity
  exact two_sided_pointwise_combine ha hab hX_pos rfl hL_ge100 hc1_pos rfl rfl rfl
    hT₀.1.1 hT₀.1.2 (hω_mem j₁).2 (hω_mem j₂).2 hexp_Ω hR_ge_half hdiag_sq hbnd_sq hinv_a_sqX
    (by dsimp only [K_diag]; positivity) rfl (by dsimp only [K_bnd]; positivity)
    (by dsimp only [C_lip]; positivity) (by dsimp only [C_l2]; positivity)
    (le_max_right _ _) hC'_pos hoff hfix ht4

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `tt25_two_sided_shell_covariance` instantiates at `a = 1, b = 2, V = 1`. -/
example :
    ∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {ω₁ ω₂ : ℝ},
              ω₁ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
              ω₂ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
                ‖(((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
                    (fejerWindowShifted (t / T₀) : ℂ) *
                      shellPolyWeight 1 2 (fun _ => 1) ω₁ T₀ t *
                      starRingEnd ℂ (shellPolyWeight 1 2 (fun _ => 1) ω₂ T₀ t)) -
                  (((6 / Real.pi ^ 2) * shellInnerProd 1 2 (fun _ => 1) ω₁ ω₂ : ℝ) : ℂ)‖ ≤
                  C' * (Real.log T₀) ^ (-c') :=
  tt25_two_sided_shell_covariance (a := 1) (b := 2) (M_V := 1) (L_V := 0) (V := fun _ => 1)
    zero_lt_one (by norm_num) zero_le_one le_rfl continuousOn_const
    (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)

end BallotBessel.ChowlaShell
