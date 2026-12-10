/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart4A

/-!
# Track 3B — Analytic Harper Length, Diagonal & Chebyshev Decay Bounds (`T3B_PrimeMomentsPart4B`)

Proves all deterministic analytic parameter bounds for Harper's dyadic blocks:
1. `harperBeta_pos`, `harperBeta_ratio`, `harperBeta_le_max`, `harperBeta_last_gt`.
2. `harper_multiExpLen_le` (`≤ T₀^{1/100}`) and `harper_homLen_le` (`≤ T₀^{1/20}`).
3. `harper_truncExp_prod_err` (`∏_{i ≤ ℓ} exp(2 exp(-R_i / 2)) ≤ exp 2`).
4. `harper_block_diag_single_le` (`∑_{p ∈ B_j} ‖c_p‖² / p ≤ 10`) and
   `harper_chebyshev_decay_le` (`exp(40 c_mul k C_sl / β_j) * ((c_mul m_j) * 10 / A_j²)^{c_mul m_j} ≤ exp(-10 / β_j)`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

lemma harperBeta_pos {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀) (i : ℕ) :
    0 < harperBeta T₀ i := by
  have hll : 1 < Real.log (Real.log T₀) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by
      rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT)
  unfold harperBeta; positivity

lemma harperBeta_ratio {T₀ : ℝ} {i ℓ : ℕ} (hi : i ≤ ℓ) :
    harperBeta T₀ i = harperBeta T₀ ℓ * ((1 / 20 : ℝ) ^ (ℓ - i)) := by
  unfold harperBeta
  have hpow : (20 : ℝ) ^ i * (20 : ℝ) ^ (ℓ - i) = (20 : ℝ) ^ ℓ := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, mul_comm ((Real.log (Real.log T₀)) ^ 2),
    ← div_div]
  congr 1
  rw [eq_div_iff (by positivity : (20 : ℝ) ^ (ℓ - i) ≠ 0)]
  exact hpow

lemma sum_inv_two_pow_sub_le (ℓ : ℕ) :
    ∑ i ∈ Finset.range (ℓ + 1), (1 / 2 : ℝ) ^ (ℓ - i) ≤ 2 := by
  have hbij : ∑ i ∈ Finset.range (ℓ + 1), (1 / 2 : ℝ) ^ (ℓ - i) =
      ∑ d ∈ Finset.range (ℓ + 1), (1 / 2 : ℝ) ^ d := by
    refine Finset.sum_bij (fun i _ => ℓ - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro d hd; rw [Finset.mem_range] at hd; exact ⟨ℓ - d, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h1 : ((1 / 2 : ℝ) ^ (ℓ + 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (ℓ + 1)) := by ring
  rw [h1]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ (ℓ + 1) := by positivity
  linarith

lemma harperBeta_le_max {β_max T₀ : ℝ} (hβ : 0 < β_max) (hT : Real.exp (Real.exp 1) < T₀)
    (h1 : 1 ≤ β_max * (Real.log (Real.log T₀)) ^ 2) {i : ℕ} (hi : i < harperI β_max T₀) :
    harperBeta T₀ i ≤ β_max := by
  unfold harperI at hi
  set u := Real.log (β_max * (Real.log (Real.log T₀)) ^ 2) / Real.log 20
  have hu0 : 0 ≤ u := div_nonneg (Real.log_nonneg h1) (Real.log_pos (by norm_num)).le
  have hi_le : (i : ℝ) ≤ u := by
    have : i ≤ Nat.floor u := by omega
    exact le_trans (by exact_mod_cast this) (Nat.floor_le hu0)
  have hll_pos : 0 < Real.log (Real.log T₀) := by
    have : 1 < Real.log (Real.log T₀) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by
        rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT)
    linarith
  have hpow : (20 : ℝ) ^ i ≤ β_max * (Real.log (Real.log T₀)) ^ 2 := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    have : Real.log 20 * (i : ℝ) ≤ Real.log (β_max * (Real.log (Real.log T₀)) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hi_le (Real.log_pos (by norm_num : (1 : ℝ) < 20)).le
      have hne : Real.log 20 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rwa [show Real.log 20 * u = Real.log (β_max * (Real.log (Real.log T₀)) ^ 2) by
        dsimp only [u]; field_simp [hne]] at hmul
    calc Real.exp (Real.log 20 * (i : ℝ))
        ≤ Real.exp (Real.log (β_max * (Real.log (Real.log T₀)) ^ 2)) := Real.exp_le_exp.mpr this
      _ = β_max * (Real.log (Real.log T₀)) ^ 2 := Real.exp_log (by positivity)
  unfold harperBeta
  exact (div_le_iff₀ (sq_pos_of_pos hll_pos)).mpr hpow

lemma harperBeta_last_gt {β_max T₀ : ℝ} (hβ : 0 < β_max) (hT : Real.exp (Real.exp 1) < T₀)
    (_h1 : 1 ≤ β_max * (Real.log (Real.log T₀)) ^ 2) :
    β_max / 20 < harperBeta T₀ (harperI β_max T₀ - 1) := by
  have hll_pos : 0 < Real.log (Real.log T₀) := by
    have : 1 < Real.log (Real.log T₀) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by
        rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT)
    linarith
  set u := Real.log (β_max * (Real.log (Real.log T₀)) ^ 2) / Real.log 20 with hu_def
  have heq : harperI β_max T₀ - 1 = Nat.floor u := by unfold harperI; rw [← hu_def]; omega
  rw [heq]; unfold harperBeta
  have hlt : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
  have hpow : β_max * (Real.log (Real.log T₀)) ^ 2 < (20 : ℝ) ^ (Nat.floor u + 1) := by
    have hpos_lhs : 0 < β_max * (Real.log (Real.log T₀)) ^ 2 := by positivity
    calc β_max * (Real.log (Real.log T₀)) ^ 2
        = Real.exp (Real.log (β_max * (Real.log (Real.log T₀)) ^ 2)) := (Real.exp_log hpos_lhs).symm
      _ < Real.exp (Real.log 20 * ((Nat.floor u : ℝ) + 1)) := by
          apply Real.exp_lt_exp.mpr
          have hmul := mul_lt_mul_of_pos_left hlt (Real.log_pos (by norm_num : (1 : ℝ) < 20))
          have hne : Real.log 20 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have hrew : Real.log 20 * u = Real.log (β_max * (Real.log (Real.log T₀)) ^ 2) := by
            rw [hu_def]; field_simp [hne]
          linarith
      _ = (20 : ℝ) ^ (Nat.floor u + 1) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Nat.cast_add, Nat.cast_one]
  rw [pow_succ (20 : ℝ)] at hpow
  rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hll_pos)]
  linarith

/-- Total exponential-block length bound: `∏_{i ≤ ℓ} ⌊x_i⌋^{R_i} ≤ T₀^{1/100}`. -/
theorem harper_multiExpLen_le {k C_sl T₀ : ℝ} (hk : 0 < k) (hT : Real.exp (Real.exp 1) < T₀)
    (h1 : 1 ≤ harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2)
    {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀) :
    (multiExpLen (fun i => ⌊harperCutoff T₀ i⌋₊ ^ harperR k T₀ i) (ℓ + 1) : ℝ) ≤
      T₀ ^ (1 / 100 : ℝ) := by
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT_gt1 : 1 < T₀ := lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT
  have hlen_le : ∀ m : ℕ, (multiExpLen (fun i => ⌊harperCutoff T₀ i⌋₊ ^ harperR k T₀ i) m : ℝ) ≤
      T₀ ^ (∑ i ∈ Finset.range m, harperBeta T₀ i * (harperR k T₀ i : ℝ)) := by
    intro m; induction m with
    | zero => simp [multiExpLen]
    | succ m ih =>
      unfold multiExpLen
      rw [Nat.cast_mul, Finset.sum_range_succ, Real.rpow_add hT_pos]
      have hfac : ((⌊harperCutoff T₀ m⌋₊ ^ harperR k T₀ m : ℕ) : ℝ) ≤
          T₀ ^ (harperBeta T₀ m * (harperR k T₀ m : ℝ)) := by
        rw [Nat.cast_pow, Real.rpow_mul hT_pos.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hT_pos.le _)) _
      exact mul_le_mul ih hfac (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
  refine (hlen_le (ℓ + 1)).trans (Real.rpow_le_rpow_of_exponent_le hT_gt1.le ?_)
  have hβ_max_pos : 0 < harperBetaMax k C_sl := harperBetaMax_pos hk
  have hterm : ∀ i ∈ Finset.range (ℓ + 1),
      harperBeta T₀ i * (harperR k T₀ i : ℝ) ≤
        24 * (k + 1) * (harperBetaMax k C_sl) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (ℓ - i)) := by
    intro i hi
    have hi_le : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hβi_pos : 0 < harperBeta T₀ i := harperBeta_pos hT i
    have hβi_le : harperBeta T₀ i ≤ harperBetaMax k C_sl :=
      harperBeta_le_max hβ_max_pos hT h1 (lt_of_le_of_lt hi_le hℓ)
    have hβi_le1 : harperBeta T₀ i ≤ 1 := hβi_le.trans (by linarith [harperBetaMax_le_small (C_sl := C_sl) hk])
    have hR_le : (harperR k T₀ i : ℝ) ≤ 24 * (k + 1) * harperA T₀ i := by
      unfold harperR
      have hceil : (Nat.ceil (20 * (k + 1) * harperA T₀ i) : ℝ) ≤ 20 * (k + 1) * harperA T₀ i + 1 :=
        (Nat.ceil_lt_add_one (by unfold harperA; positivity)).le
      have hA_ge1 : 1 ≤ harperA T₀ i := by
        unfold harperA
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hβi_pos hβi_le1 (by norm_num)
      push_cast; nlinarith
    have hprod_A : harperBeta T₀ i * harperA T₀ i = (harperBeta T₀ i) ^ (1 / 4 : ℝ) := by
      unfold harperA
      calc harperBeta T₀ i * (harperBeta T₀ i) ^ (-(3 / 4 : ℝ))
          = (harperBeta T₀ i) ^ (1 : ℝ) * (harperBeta T₀ i) ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = (harperBeta T₀ i) ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add hβi_pos _ _).symm
        _ = (harperBeta T₀ i) ^ (1 / 4 : ℝ) := by norm_num
    have hβℓ_le : harperBeta T₀ ℓ ≤ harperBetaMax k C_sl :=
      harperBeta_le_max hβ_max_pos hT h1 hℓ
    have hquarter : (harperBeta T₀ i) ^ (1 / 4 : ℝ) ≤
        (harperBetaMax k C_sl) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (ℓ - i)) := by
      rw [harperBeta_ratio hi_le, Real.mul_rpow (harperBeta_pos hT ℓ).le (by positivity)]
      refine mul_le_mul (Real.rpow_le_rpow (harperBeta_pos hT ℓ).le hβℓ_le (by norm_num)) ?_
        (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hβ_max_pos.le _)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_comm ((ℓ - i : ℕ) : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
      refine pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) ?_ (ℓ - i)
      have h16 : (1 / 20 : ℝ) ≤ (1 / 2 : ℝ) ^ 4 := by norm_num
      calc (1 / 20 : ℝ) ^ (1 / 4 : ℝ) ≤ ((1 / 2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h16 (by norm_num)
        _ = 1 / 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc harperBeta T₀ i * (harperR k T₀ i : ℝ)
        ≤ harperBeta T₀ i * (24 * (k + 1) * harperA T₀ i) := mul_le_mul_of_nonneg_left hR_le hβi_pos.le
      _ = 24 * (k + 1) * (harperBeta T₀ i * harperA T₀ i) := by ring
      _ = 24 * (k + 1) * (harperBeta T₀ i) ^ (1 / 4 : ℝ) := by rw [hprod_A]
      _ ≤ 24 * (k + 1) * ((harperBetaMax k C_sl) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (ℓ - i))) :=
          mul_le_mul_of_nonneg_left hquarter (by positivity)
      _ = 24 * (k + 1) * (harperBetaMax k C_sl) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (ℓ - i)) := by ring
  have hbm_q : (harperBetaMax k C_sl) ^ (1 / 4 : ℝ) ≤ 1 / (4800 * (2 * k + 1)) := by
    calc (harperBetaMax k C_sl) ^ (1 / 4 : ℝ)
        ≤ ((1 / (4800 * (2 * k + 1))) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hβ_max_pos.le harperBetaMax_le_pow (by norm_num)
      _ = 1 / (4800 * (2 * k + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc ∑ i ∈ Finset.range (ℓ + 1), harperBeta T₀ i * (harperR k T₀ i : ℝ)
      ≤ ∑ i ∈ Finset.range (ℓ + 1),
          24 * (k + 1) * (harperBetaMax k C_sl) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (ℓ - i)) :=
        Finset.sum_le_sum hterm
    _ = 24 * (k + 1) * (harperBetaMax k C_sl) ^ (1 / 4 : ℝ) *
          ∑ i ∈ Finset.range (ℓ + 1), (1 / 2 : ℝ) ^ (ℓ - i) := (Finset.mul_sum _ _ _).symm
    _ ≤ 24 * (k + 1) * (1 / (4800 * (2 * k + 1))) * 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hbm_q (by positivity)) (sum_inv_two_pow_sub_le ℓ)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ 1 / 100 := by
        have hden : 0 < 4800 * (2 * k + 1) := by positivity
        rw [show 24 * (k + 1) * (1 / (4800 * (2 * k + 1))) * 2 = (48 * (k + 1)) / (4800 * (2 * k + 1)) by ring,
          div_le_iff₀ hden]
        linarith

/-- Homogeneous block power length bound: `⌊x_j⌋^{2 m_j} ≤ T₀^{1/20}`. -/
lemma harper_homLen_le {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀) (j : ℕ) :
    ((⌊harperCutoff T₀ j⌋₊ ^ (2 * harperM T₀ j) : ℕ) : ℝ) ≤ T₀ ^ (1 / 20 : ℝ) := by
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT_gt1 : 1 < T₀ := lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT
  have hβ_pos : 0 < harperBeta T₀ j := harperBeta_pos hT j
  rw [Nat.cast_pow]
  calc (⌊harperCutoff T₀ j⌋₊ : ℝ) ^ (2 * harperM T₀ j)
      ≤ (harperCutoff T₀ j) ^ (2 * harperM T₀ j) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hT_pos.le _)) _
    _ = T₀ ^ (harperBeta T₀ j * ((2 * harperM T₀ j : ℕ) : ℝ)) := by
        unfold harperCutoff; rw [Real.rpow_mul hT_pos.le, Real.rpow_natCast]
    _ ≤ T₀ ^ (1 / 20 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le hT_gt1.le ?_
        have hm : (harperM T₀ j : ℝ) ≤ 1 / (40 * harperBeta T₀ j) := Nat.floor_le (by positivity)
        push_cast
        have h1 : harperBeta T₀ j * (2 * (harperM T₀ j : ℝ)) ≤
            harperBeta T₀ j * (2 * (1 / (40 * harperBeta T₀ j))) :=
          mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
        have h2 : harperBeta T₀ j * (2 * (1 / (40 * harperBeta T₀ j))) = 1 / 20 := by
          field_simp [hβ_pos.ne']; ring
        linarith

/-- Total truncation-error product bound: `∏_{i ≤ ℓ} exp(2 exp(-R_i / 2)) ≤ exp 2`. -/
lemma harper_truncExp_prod_err {k C_sl T₀ : ℝ} (hk : 0 < k) (hT : Real.exp (Real.exp 1) < T₀)
    (h1 : 1 ≤ harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2)
    {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀) :
    ∏ i ∈ Finset.range (ℓ + 1), Real.exp (2 * Real.exp (-(harperR k T₀ i : ℝ) / 2)) ≤ Real.exp 2 := by
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hβ_max_pos : 0 < harperBetaMax k C_sl := harperBetaMax_pos hk
  have hterm : ∀ i ∈ Finset.range (ℓ + 1),
      2 * Real.exp (-(harperR k T₀ i : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (ℓ - i) := by
    intro i hi
    have hi_le : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hβi_pos : 0 < harperBeta T₀ i := harperBeta_pos hT i
    have hβi_le : harperBeta T₀ i ≤ (1 : ℝ) / 10 ^ 10 * ((1 / 20 : ℝ) ^ (ℓ - i)) := by
      rw [harperBeta_ratio hi_le]
      exact mul_le_mul_of_nonneg_right
        ((harperBeta_le_max hβ_max_pos hT h1 hℓ).trans (harperBetaMax_le_small hk)) (by positivity)
    have hAi_ge : 9 + ((ℓ - i : ℕ) : ℝ) ≤ harperA T₀ i := by
      unfold harperA
      have h10 : harperBeta T₀ i ≤ ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (ℓ - i)) ^ (4 : ℕ) := by
        refine hβi_le.trans ?_
        rw [mul_pow, ← pow_mul, mul_comm (ℓ - i) 4, pow_mul]
        exact mul_le_mul (by norm_num)
          (pow_le_pow_left₀ (by positivity) (by norm_num : (1 / 20 : ℝ) ≤ (1 / 2 : ℝ) ^ 4) (ℓ - i))
          (by positivity) (by norm_num)
      have hinv : (10 : ℝ) * (2 : ℝ) ^ (ℓ - i) ≤ (harperBeta T₀ i) ^ (-(1 / 4 : ℝ)) := by
        have hpos_b : 0 < (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (ℓ - i) := by positivity
        have h4 : (harperBeta T₀ i) ^ (1 / 4 : ℝ) ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (ℓ - i) := by
          calc (harperBeta T₀ i) ^ (1 / 4 : ℝ)
              ≤ (((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (ℓ - i)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow hβi_pos.le h10 (by norm_num)
            _ = (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (ℓ - i) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_b.le]; norm_num
        rw [Real.rpow_neg hβi_pos.le, le_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos hβi_pos _)]
        calc (harperBeta T₀ i) ^ (1 / 4 : ℝ) ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (ℓ - i) := h4
          _ = ((10 : ℝ) * (2 : ℝ) ^ (ℓ - i))⁻¹ := by
              rw [mul_inv, one_div, one_div, inv_pow]
      have h34 : (harperBeta T₀ i) ^ (-(1 / 4 : ℝ)) ≤ (harperBeta T₀ i) ^ (-(3 / 4 : ℝ)) := by
        have hle1 : harperBeta T₀ i ≤ 1 := by
          have : (1 / 20 : ℝ) ^ (ℓ - i) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          nlinarith [hβi_le]
        rw [Real.rpow_neg hβi_pos.le, Real.rpow_neg hβi_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hβi_pos _)
          (Real.rpow_le_rpow_of_exponent_ge hβi_pos hle1 (by norm_num))
      have h2pow : ((ℓ - i : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ - i) := by
        have : (ℓ - i : ℕ) ≤ 2 ^ (ℓ - i) := Nat.lt_two_pow_self.le
        exact_mod_cast this
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ - i) := one_le_pow₀ (by norm_num)
      linarith
    have hR_ge : 4 + 2 * ((ℓ - i : ℕ) : ℝ) ≤ (harperR k T₀ i : ℝ) / 2 := by
      unfold harperR
      have hceil : 20 * (k + 1) * harperA T₀ i ≤ (Nat.ceil (20 * (k + 1) * harperA T₀ i) : ℝ) :=
        Nat.le_ceil _
      push_cast; nlinarith
    calc 2 * Real.exp (-(harperR k T₀ i : ℝ) / 2)
        ≤ 2 * Real.exp (-(4 + 2 * ((ℓ - i : ℕ) : ℝ))) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = (2 * Real.exp (-4)) * (Real.exp (-2)) ^ (ℓ - i) := by
          rw [show -(4 + 2 * ((ℓ - i : ℕ) : ℝ)) = -4 + ((ℓ - i : ℕ) : ℝ) * (-2) by ring,
            Real.exp_add, Real.exp_nat_mul]
          ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ (ℓ - i) := by
          have he4 : 2 * Real.exp (-4) ≤ 1 := by
            rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 4)]
            have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            calc (2 : ℝ) ≤ Real.exp 1 := this
              _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
              _ = 1 * Real.exp 4 := (one_mul _).symm
          have he2 : Real.exp (-2) ≤ 1 / 2 := by
            rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 2) (by norm_num)]
            calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
          exact mul_le_mul he4 (pow_le_pow_left₀ (Real.exp_pos _).le he2 _) (by positivity) (by norm_num)
      _ = (1 / 2 : ℝ) ^ (ℓ - i) := one_mul _
  exact (Finset.sum_le_sum hterm).trans (sum_inv_two_pow_sub_le ℓ)

/-- Single-block diagonal bound for `j ≥ 1`: `∑_{p ∈ B_j} ‖c_p‖² / p ≤ 10` when `exp 8 ≤ x_0`. -/
lemma harper_block_diag_single_le {T₀ α : ℝ} (hT : Real.exp (Real.exp 1) < T₀)
    (hx0 : Real.exp 8 ≤ harperCutoff T₀ 0) (hα : 0 ≤ α) {j ℓ : ℕ} (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) :
    ∑ p ∈ harperBlock T₀ j, ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ ^ 2 / (p : ℝ) ≤ 10 := by
  cases j with
  | zero => omega
  | succ j' =>
    have hx_j' : Real.exp 8 ≤ harperCutoff T₀ j' :=
      hx0.trans (harperCutoff_mono hT (Nat.zero_le j'))
    have hx_j : harperCutoff T₀ j' ≤ harperCutoff T₀ (j' + 1) :=
      harperCutoff_mono hT (Nat.le_succ j')
    have hx_ℓ_ge2 : 2 ≤ harperCutoff T₀ ℓ := by
      have h1 : Real.exp 8 ≤ harperCutoff T₀ ℓ := hx0.trans (harperCutoff_mono hT (Nat.zero_le ℓ))
      have h2 : (2 : ℝ) ≤ Real.exp 8 := by
        calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          _ ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hterm : ∀ p ∈ harperBlock T₀ (j' + 1),
        ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ ^ 2 / (p : ℝ) ≤ (1 : ℝ) / (p : ℝ) := fun p hp => by
      have hp_pr := harperBlock_prime T₀ (j' + 1) p hp
      have hp_le : p ≤ ⌊harperCutoff T₀ ℓ⌋₊ :=
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans
          (Nat.floor_mono (harperCutoff_mono hT hjℓ))
      have hc1 : ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ ≤ 1 :=
        norm_ccPrimeCoeff_le_one hx_ℓ_ge2 hα hp_pr.two_le hp_le
      have hc2 : ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ ^ 2 ≤ 1 := by
        have : 0 ≤ ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ := norm_nonneg _
        nlinarith
      exact div_le_div_of_nonneg_right hc2 (Nat.cast_nonneg p)
    have hsum := (Finset.sum_le_sum hterm).trans
      (sum_inv_prime_Ioc_le (le_trans (Real.exp_le_exp.mpr (by norm_num)) hx_j') hx_j)
    have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
    have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT)
    have hll_pos : 0 < Real.log (Real.log T₀) := by
      have : 1 < Real.log (Real.log T₀) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (by
          rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT)
      linarith
    have hlog_ratio : Real.log (harperCutoff T₀ (j' + 1)) / Real.log (harperCutoff T₀ j') = 20 := by
      unfold harperCutoff harperBeta
      rw [Real.log_rpow hT_pos, Real.log_rpow hT_pos, pow_succ]
      have hll : Real.log (Real.log T₀) ≠ 0 := hll_pos.ne'
      have h20 : (20 : ℝ) ^ j' ≠ 0 := by positivity
      field_simp [hlogT_pos.ne', hll, h20]
    have hlog_ge8 : 8 ≤ Real.log (harperCutoff T₀ j') := by
      rw [← Real.log_exp 8]; exact Real.log_le_log (Real.exp_pos 8) hx_j'
    have h32 : 32 / Real.log (harperCutoff T₀ j') ≤ 4 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hlog20 : Real.log 20 ≤ 4 := by
      have : (20 : ℝ) ≤ Real.exp 4 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (20 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [← Real.log_exp 4]; exact Real.log_le_log (by norm_num) this
    rw [hlog_ratio] at hsum
    linarith

/-- Chebyshev decay for block `j`: `exp(40 c_mul k C_sl / β_j) * ((c_mul m_j) * 10 / A_j^2)^{c_mul m_j} ≤ exp(-10 / β_j)`. -/
lemma harper_chebyshev_decay_le {k C_sl T₀ : ℝ} (hk : 0 < k) (hCsl : 1 ≤ C_sl)
    (hT : Real.exp (Real.exp 1) < T₀)
    (h1 : 1 ≤ harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2)
    {j : ℕ} (hj : j < harperI (harperBetaMax k C_sl) T₀) {c_mul : ℕ} (hc1 : 1 ≤ c_mul) (hc2 : c_mul ≤ 2) :
    Real.exp (40 * (c_mul : ℝ) * k * C_sl / harperBeta T₀ j) *
      (((c_mul * harperM T₀ j : ℕ) : ℝ) * 10 / (harperA T₀ j) ^ 2) ^ (c_mul * harperM T₀ j) ≤
      Real.exp (-10 / harperBeta T₀ j) := by
  have hβ_pos : 0 < harperBeta T₀ j := harperBeta_pos hT j
  have hβ_le : harperBeta T₀ j ≤ harperBetaMax k C_sl :=
    harperBeta_le_max (harperBetaMax_pos hk) hT h1 hj
  have hβ_small : harperBeta T₀ j ≤ (1 : ℝ) / 10 ^ 10 :=
    hβ_le.trans (harperBetaMax_le_small hk)
  have hm_ge : 1 / (80 * harperBeta T₀ j) ≤ (harperM T₀ j : ℝ) := by
    unfold harperM
    have hlt := Nat.lt_floor_add_one (1 / (40 * harperBeta T₀ j))
    have hbig : (2 : ℝ) ≤ 1 / (40 * harperBeta T₀ j) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hhalf : 1 / (80 * harperBeta T₀ j) = (1 / 2) * (1 / (40 * harperBeta T₀ j)) := by ring
    linarith
  have hm_le : (harperM T₀ j : ℝ) ≤ 1 / (40 * harperBeta T₀ j) := Nat.floor_le (by positivity)
  have hA2 : (harperA T₀ j) ^ 2 = (harperBeta T₀ j) ^ (-(3 / 2 : ℝ)) := by
    unfold harperA; rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]; norm_num
  have hbase_le : (((c_mul * harperM T₀ j : ℕ) : ℝ) * 10 / (harperA T₀ j) ^ 2) ≤
      (harperBeta T₀ j) ^ (1 / 2 : ℝ) := by
    rw [hA2, Nat.cast_mul]
    have hcm : (c_mul : ℝ) ≤ 2 := by exact_mod_cast hc2
    have hnum : (c_mul : ℝ) * (harperM T₀ j : ℝ) * 10 ≤ 1 / (2 * harperBeta T₀ j) := by
      have : (c_mul : ℝ) * (harperM T₀ j : ℝ) ≤ 2 * (1 / (40 * harperBeta T₀ j)) :=
        mul_le_mul hcm hm_le (Nat.cast_nonneg _) (by norm_num)
      have hrew : 2 * (1 / (40 * harperBeta T₀ j)) * 10 = 1 / (2 * harperBeta T₀ j) := by
        field_simp [hβ_pos.ne']; ring
      linarith
    have hdiv : (1 / (2 * harperBeta T₀ j)) / (harperBeta T₀ j) ^ (-(3 / 2 : ℝ)) =
        (1 / 2) * (harperBeta T₀ j) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg hβ_pos.le, div_inv_eq_mul]
      calc 1 / (2 * harperBeta T₀ j) * (harperBeta T₀ j) ^ (3 / 2 : ℝ)
          = (1 / 2) * ((harperBeta T₀ j) ^ (-1 : ℝ) * (harperBeta T₀ j) ^ (3 / 2 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = (1 / 2) * (harperBeta T₀ j) ^ ((-1 : ℝ) + 3 / 2) := by rw [← Real.rpow_add hβ_pos]
        _ = (1 / 2) * (harperBeta T₀ j) ^ (1 / 2 : ℝ) := by norm_num
    calc (c_mul : ℝ) * (harperM T₀ j : ℝ) * 10 / (harperBeta T₀ j) ^ (-(3 / 2 : ℝ))
        ≤ (1 / (2 * harperBeta T₀ j)) / (harperBeta T₀ j) ^ (-(3 / 2 : ℝ)) :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hβ_pos.le _)
      _ = (1 / 2) * (harperBeta T₀ j) ^ (1 / 2 : ℝ) := hdiv
      _ ≤ (harperBeta T₀ j) ^ (1 / 2 : ℝ) := by nlinarith [Real.rpow_pos_of_pos hβ_pos (1 / 2)]
  have hlog_neg : Real.log (harperBeta T₀ j) ≤ -(12800 * k * C_sl + 64000) := by
    have hle := hβ_le.trans harperBetaMax_le_exp
    calc Real.log (harperBeta T₀ j)
        ≤ Real.log (Real.exp (-(12800 * k * C_sl + 64000))) := Real.log_le_log hβ_pos hle
      _ = -(12800 * k * C_sl + 64000) := Real.log_exp _
  have hpow_le : (((c_mul * harperM T₀ j : ℕ) : ℝ) * 10 / (harperA T₀ j) ^ 2) ^ (c_mul * harperM T₀ j) ≤
      Real.exp ((c_mul : ℝ) * (harperM T₀ j : ℝ) * ((1 / 2 : ℝ) * Real.log (harperBeta T₀ j))) := by
    refine (pow_le_pow_left₀ (by positivity) hbase_le _).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le, Real.rpow_def_of_pos hβ_pos, Nat.cast_mul]
    congr 1; ring
  refine (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hcm1 : (1 : ℝ) ≤ (c_mul : ℝ) := by exact_mod_cast hc1
  have hdec : (c_mul : ℝ) * (harperM T₀ j : ℝ) * ((1 / 2 : ℝ) * Real.log (harperBeta T₀ j)) ≤
      (c_mul : ℝ) * (1 / (80 * harperBeta T₀ j)) * ((1 / 2 : ℝ) * (-(12800 * k * C_sl + 64000))) := by
    have h1' : (1 / 2 : ℝ) * Real.log (harperBeta T₀ j) ≤ (1 / 2 : ℝ) * (-(12800 * k * C_sl + 64000)) := by linarith
    have h2' : (c_mul : ℝ) * (1 / (80 * harperBeta T₀ j)) ≤ (c_mul : ℝ) * (harperM T₀ j : ℝ) :=
      mul_le_mul_of_nonneg_left hm_ge (by positivity)
    have hneg : (1 / 2 : ℝ) * (-(12800 * k * C_sl + 64000)) ≤ 0 := by nlinarith
    calc (c_mul : ℝ) * (harperM T₀ j : ℝ) * ((1 / 2 : ℝ) * Real.log (harperBeta T₀ j))
        ≤ (c_mul : ℝ) * (harperM T₀ j : ℝ) * ((1 / 2 : ℝ) * (-(12800 * k * C_sl + 64000))) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
      _ ≤ (c_mul : ℝ) * (1 / (80 * harperBeta T₀ j)) * ((1 / 2 : ℝ) * (-(12800 * k * C_sl + 64000))) :=
          mul_le_mul_of_nonpos_right h2' hneg
  have halg : (c_mul : ℝ) * (1 / (80 * harperBeta T₀ j)) * ((1 / 2 : ℝ) * (-(12800 * k * C_sl + 64000))) =
      -((80 * (c_mul : ℝ) * k * C_sl + 400 * (c_mul : ℝ)) / harperBeta T₀ j) := by
    field_simp [hβ_pos.ne']; ring
  rw [halg] at hdec
  have hcomb : 40 * (c_mul : ℝ) * k * C_sl / harperBeta T₀ j +
      -((80 * (c_mul : ℝ) * k * C_sl + 400 * (c_mul : ℝ)) / harperBeta T₀ j) ≤ -10 / harperBeta T₀ j := by
    rw [show 40 * (c_mul : ℝ) * k * C_sl / harperBeta T₀ j +
        -((80 * (c_mul : ℝ) * k * C_sl + 400 * (c_mul : ℝ)) / harperBeta T₀ j) =
        (-(40 * (c_mul : ℝ) * k * C_sl + 400 * (c_mul : ℝ))) / harperBeta T₀ j by ring]
    have hpos_kc : 0 ≤ 40 * (c_mul : ℝ) * k * C_sl := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hβ_pos.le
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_inv_two_pow_sub_le` and `harperBeta_ratio` instantiate cleanly. -/
example : ∑ i ∈ Finset.range 4, (1 / 2 : ℝ) ^ (3 - i) ≤ 2 :=
  sum_inv_two_pow_sub_le 3

end HardGapBarrier1.HarperComb
