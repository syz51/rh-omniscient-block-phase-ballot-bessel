/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart2A

/-!
# Track 3B — Length, Smoothness, Recursion & Diagonal Bridges (`T3B_HarperDecompPart2B`)

Provides all reusable Dirichlet-polynomial length, smoothness, prime-power recursion, disjointness,
and diagonal bridges for Harper's multi-block exponentials, prime-square shells, and bad blocks:
1. `harper_multiExpLen_2k_le` (`≤ T₀^{1/100}`), `harperExpTotalLen_ge2`, `harper_sqLarge_hm_hi`,
   `harper_diag_blocks_le`.
2. `multiExpCoeff_congr_lt` and unified sub-block bridges (`harper_subblock_multiExp_smooth_T`,
   `harper_subblock_multiExp_rec`, `harper_subblock_multiExp_diag_le`,
   `harper_subblock_multiExp_trunc`).
3. Prime-square & bad-block bridges (`harper_sqShell_trunc`, `harper_badBlock_trunc`,
   `sqHomCoeff_smooth`, `blockHomCoeff_smooth`, `harper_sqShell_smooth_T`,
   `harperBlockAbove_disjoint_sqShell`, `harper_prev_disjoint_block`,
   `harper_sqShell_disjoint_block`, `harper_badBlock_len_le`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Length, Shell-Index & Prime-Diagonal Bridges -/

/-- `harperExpTotalLen (2 * k) T₀ ℓ ≤ T₀^{1/100}` (matching `harperBetaMax k C_sl`). -/
lemma harper_multiExpLen_2k_le {k C_sl C_maj T₀ : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀) :
    (harperExpTotalLen (2 * k) T₀ ℓ : ℝ) ≤ T₀ ^ (1 / 100 : ℝ) := by
  have hT := hL.hT_ee1
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT_gt1 : 1 < T₀ := lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT
  have hlen_le : ∀ m : ℕ, (multiExpLen (harperExpBlockLen (2 * k) T₀) m : ℝ) ≤
      T₀ ^ (∑ i ∈ Finset.range m, harperBeta T₀ i * (harperR (2 * k) T₀ i : ℝ)) := by
    intro m; induction m with
    | zero => simp [multiExpLen]
    | succ m ih =>
      unfold multiExpLen
      rw [Nat.cast_mul, Finset.sum_range_succ, Real.rpow_add hT_pos]
      have hfac : (harperExpBlockLen (2 * k) T₀ m : ℝ) ≤
          T₀ ^ (harperBeta T₀ m * (harperR (2 * k) T₀ m : ℝ)) := by
        unfold harperExpBlockLen
        rw [Nat.cast_pow, Real.rpow_mul hT_pos.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hT_pos.le _)) _
      exact mul_le_mul ih hfac (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
  unfold harperExpTotalLen
  refine (hlen_le (ℓ + 1)).trans (Real.rpow_le_rpow_of_exponent_le hT_gt1.le ?_)
  have hβ_max_pos : 0 < harperBetaMax k C_sl := harperBetaMax_pos hk
  have hterm : ∀ i ∈ Finset.range (ℓ + 1),
      harperBeta T₀ i * (harperR (2 * k) T₀ i : ℝ) ≤
        24 * (2 * k + 1) * (harperBetaMax k C_sl) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (ℓ - i)) := by
    intro i hi
    have hi_le : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hβi_pos : 0 < harperBeta T₀ i := harperBeta_pos hT i
    have hβi_le : harperBeta T₀ i ≤ harperBetaMax k C_sl :=
      harperBeta_le_max hβ_max_pos hT hL.hbm_ll (lt_of_le_of_lt hi_le hℓ)
    have hβi_le1 : harperBeta T₀ i ≤ 1 := hβi_le.trans (by linarith [harperBetaMax_le_small (C_sl := C_sl) hk])
    have hR_le : (harperR (2 * k) T₀ i : ℝ) ≤ 24 * (2 * k + 1) * harperA T₀ i := by
      unfold harperR
      have hceil := (Nat.ceil_lt_add_one (by unfold harperA; positivity : 0 ≤ 20 * (2 * k + 1) * harperA T₀ i)).le
      have hA_ge1 : 1 ≤ harperA T₀ i :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hβi_pos hβi_le1 (by norm_num)
      push_cast; nlinarith
    have hprod_A : harperBeta T₀ i * harperA T₀ i = (harperBeta T₀ i) ^ (1 / 4 : ℝ) := by
      unfold harperA
      calc harperBeta T₀ i * (harperBeta T₀ i) ^ (-(3 / 4 : ℝ))
          = (harperBeta T₀ i) ^ (1 : ℝ) * (harperBeta T₀ i) ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = (harperBeta T₀ i) ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add hβi_pos _ _).symm
        _ = (harperBeta T₀ i) ^ (1 / 4 : ℝ) := by norm_num
    have hβℓ_le := harperBeta_le_max hβ_max_pos hT hL.hbm_ll hℓ
    have hquarter : (harperBeta T₀ i) ^ (1 / 4 : ℝ) ≤
        (harperBetaMax k C_sl) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (ℓ - i)) := by
      rw [harperBeta_ratio hi_le, Real.mul_rpow (harperBeta_pos hT ℓ).le (by positivity)]
      refine mul_le_mul (Real.rpow_le_rpow (harperBeta_pos hT ℓ).le hβℓ_le (by norm_num)) ?_
        (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hβ_max_pos.le _)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_comm ((ℓ - i : ℕ) : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
      refine pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) ?_ (ℓ - i)
      calc (1 / 20 : ℝ) ^ (1 / 4 : ℝ) ≤ ((1 / 2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
        _ = 1 / 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc harperBeta T₀ i * (harperR (2 * k) T₀ i : ℝ)
        ≤ harperBeta T₀ i * (24 * (2 * k + 1) * harperA T₀ i) := mul_le_mul_of_nonneg_left hR_le hβi_pos.le
      _ = 24 * (2 * k + 1) * (harperBeta T₀ i * harperA T₀ i) := by ring
      _ = 24 * (2 * k + 1) * (harperBeta T₀ i) ^ (1 / 4 : ℝ) := by rw [hprod_A]
      _ ≤ 24 * (2 * k + 1) * ((harperBetaMax k C_sl) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (ℓ - i))) :=
          mul_le_mul_of_nonneg_left hquarter (by positivity)
      _ = _ := by ring
  have hbm_q : (harperBetaMax k C_sl) ^ (1 / 4 : ℝ) ≤ 1 / (4800 * (2 * k + 1)) := by
    calc (harperBetaMax k C_sl) ^ (1 / 4 : ℝ)
        ≤ ((1 / (4800 * (2 * k + 1))) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hβ_max_pos.le harperBetaMax_le_pow (by norm_num)
      _ = 1 / (4800 * (2 * k + 1)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc ∑ i ∈ Finset.range (ℓ + 1), harperBeta T₀ i * (harperR (2 * k) T₀ i : ℝ)
      ≤ ∑ i ∈ Finset.range (ℓ + 1),
          24 * (2 * k + 1) * (harperBetaMax k C_sl) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (ℓ - i)) :=
        Finset.sum_le_sum hterm
    _ = 24 * (2 * k + 1) * (harperBetaMax k C_sl) ^ (1 / 4 : ℝ) *
          ∑ i ∈ Finset.range (ℓ + 1), (1 / 2 : ℝ) ^ (ℓ - i) := (Finset.mul_sum _ _ _).symm
    _ ≤ 24 * (2 * k + 1) * (1 / (4800 * (2 * k + 1))) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbm_q (by positivity)) (sum_inv_two_pow_sub_le ℓ)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 1 / 100 := by
        have hne : 2 * k + 1 ≠ 0 := by positivity
        field_simp [hne]; ring

lemma harperExpTotalLen_ge2 {k C_sl C_maj T₀ : ℝ} (hL : HarperLargeT k C_sl C_maj T₀)
    (k' : ℝ) (ℓ : ℕ) : 2 ≤ harperExpTotalLen k' T₀ ℓ := by
  have h1 : ∀ i, 1 ≤ harperExpBlockLen k' T₀ i := fun i => by
    unfold harperExpBlockLen
    exact Nat.one_le_pow _ _ (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 i]))
  have h0 : 2 ≤ harperExpBlockLen k' T₀ 0 := by
    unfold harperExpBlockLen
    have hfl : 2 ≤ ⌊harperCutoff T₀ 0⌋₊ := Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 0])
    have hR : 1 ≤ harperR k' T₀ 0 := by unfold harperR; omega
    exact le_trans hfl (Nat.le_self_pow (by omega) _)
  have hgen : ∀ m : ℕ, 2 ≤ multiExpLen (harperExpBlockLen k' T₀) (m + 1) := by
    intro m; induction m with
    | zero => simpa [multiExpLen] using h0
    | succ m ih =>
      unfold multiExpLen
      have hpos := h1 (m + 1)
      nlinarith
  exact hgen ℓ

/-- Every shell index `m ≤ sqMax (harperCutoff T₀ ℓ)` satisfies `(m + 1) log 2 ≤ (1/1000) log T₀`. -/
lemma harper_sqLarge_hm_hi {k C_sl C_maj T₀ : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) {ℓ m : ℕ}
    (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀) (hm : m ≤ sqMax (harperCutoff T₀ ℓ)) :
    ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ (1 / 1000 : ℝ) * Real.log T₀ := by
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hL.hT_ee1
  have hx2 : 2 ≤ harperCutoff T₀ ℓ := hL.hcutoff_ge2 ℓ
  have hfl1 : 1 ≤ ⌊Real.sqrt (harperCutoff T₀ ℓ)⌋₊ := by
    have : (1 : ℝ) ≤ Real.sqrt (harperCutoff T₀ ℓ) := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    exact Nat.le_floor (by simpa using this)
  have h2m_le : (2 : ℝ) ^ m ≤ Real.sqrt (harperCutoff T₀ ℓ) := by
    have h1 : 2 ^ m ≤ 2 ^ sqMax (harperCutoff T₀ ℓ) := Nat.pow_le_pow_right (by norm_num) hm
    have h2 : 2 ^ sqMax (harperCutoff T₀ ℓ) ≤ ⌊Real.sqrt (harperCutoff T₀ ℓ)⌋₊ :=
      Nat.pow_log_le_self 2 (by omega)
    calc (2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊Real.sqrt (harperCutoff T₀ ℓ)⌋₊ : ℝ) := by exact_mod_cast (h1.trans h2)
      _ ≤ Real.sqrt (harperCutoff T₀ ℓ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hmlog : (m : ℝ) * Real.log 2 ≤ (1 / 2 : ℝ) * harperBeta T₀ ℓ * Real.log T₀ := by
    have hlog := Real.log_le_log (by positivity) h2m_le
    rw [Real.log_pow, Real.log_sqrt (by linarith), harperCutoff, Real.log_rpow hT_pos] at hlog
    linarith
  have hβ_le : harperBeta T₀ ℓ ≤ (1 : ℝ) / 10 ^ 10 :=
    (harperBeta_le_max (harperBetaMax_pos hk) hL.hT_ee1 hL.hbm_ll hℓ).trans (harperBetaMax_le_small hk)
  have hlogT_ge : 1600 ≤ Real.log T₀ := by
    have h1 := hL.hll3_logT
    have h2 : (8 : ℝ) ≤ (Real.log (Real.log T₀)) ^ 3 := by
      have hll := hL.hll_ge2
      have hsq : (4 : ℝ) ≤ (Real.log (Real.log T₀)) ^ 2 := by nlinarith
      have hcb : (Real.log (Real.log T₀)) ^ 3 = (Real.log (Real.log T₀)) ^ 2 * Real.log (Real.log T₀) := by ring
      nlinarith
    linarith
  have hl2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hlogT_pos : 0 ≤ Real.log T₀ := by linarith
  have hβ_mul : (1 / 2 : ℝ) * harperBeta T₀ ℓ * Real.log T₀ ≤ (1 / 2000 : ℝ) * Real.log T₀ := by
    nlinarith
  push_cast
  linarith

/-- Total prime diagonal bound across blocks `0..ℓ` (for `B i ⊆ harperBlock T₀ i`):
`∑ i ∈ range (ℓ + 1), ∑ p ∈ B i, ‖c_p‖² / p ≤ log (logScale T₀ α) + 90`. -/
lemma harper_diag_blocks_le {k C_sl C_maj T₀ α : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀)
    {B : ℕ → Finset ℕ} (hB : ∀ i, B i ⊆ harperBlock T₀ i) :
    ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ B i,
        ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ ^ 2 / (p : ℝ) ≤
      Real.log (logScale T₀ α) + 90 := by
  have hx2 := hL.hcutoff_ge2 ℓ
  have hxT := hL.hcutoff_le_T hk hℓ
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hL.hT_ee1.le
  have hstep1 : ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ B i,
      ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ ^ 2 / (p : ℝ) ≤
      ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ harperBlock T₀ i,
        ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ ^ 2 / (p : ℝ) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (hB i) fun _ _ _ => by positivity
  have hdisj : Set.PairwiseDisjoint (Finset.range (ℓ + 1) : Set ℕ) (harperBlock T₀) :=
    fun i _ j _ hne => harperBlock_disjoint hL.hT_ee1 i j hne
  rw [← Finset.sum_biUnion hdisj, harperBlock_biUnion_eq hL.hT_ee1 ℓ] at hstep1
  refine hstep1.trans ((Finset.sum_le_sum fun p hp => ?_).trans
    (sum_inv_prime_rpow_le_logScale hT_e2 hx2 hxT hα0 hα_half))
  have hp_mem := Finset.mem_filter.mp hp
  have hp_Icc := Finset.mem_Icc.mp hp_mem.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
  have hc := norm_ccPrimeCoeff_le hx2 hα0 hp_Icc.1 hp_Icc.2
  have hc2 : ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ ^ 2 ≤ (p : ℝ) ^ (-(2 * α)) := by
    calc ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ ^ 2
        ≤ ((p : ℝ) ^ (-α)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ = (p : ℝ) ^ (-(2 * α)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; ring
  calc ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ ^ 2 / (p : ℝ)
      ≤ (p : ℝ) ^ (-(2 * α)) / (p : ℝ) := div_le_div_of_nonneg_right hc2 hp_pos.le
    _ = (p : ℝ) ^ (-(1 + 2 * α)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; congr 1; ring

/-! ## 2. Sub-Block Multi-Exponential, Prime-Square & Bad-Block Bridges -/

/-- `multiExpCoeff` at stage `m` depends only on blocks `B i` for `i < m`. -/
lemma multiExpCoeff_congr_lt {B₁ B₂ : ℕ → Finset ℕ} (k : ℝ) (R : ℕ → ℕ) (c : ℕ → ℂ) :
    ∀ m : ℕ, (∀ i < m, B₁ i = B₂ i) → multiExpCoeff B₁ k R c m = multiExpCoeff B₂ k R c m
  | 0, _ => rfl
  | m + 1, h => by
    unfold multiExpCoeff
    rw [multiExpCoeff_congr_lt k R c m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

/-- Smoothness (`T₀`-smooth) for any sub-block `multiExpCoeff` up to `ℓ`. -/
lemma harper_subblock_multiExp_smooth_T {k C_sl C_maj T₀ α k' : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀)
    {B : ℕ → Finset ℕ} (hB : ∀ i, B i ⊆ harperBlock T₀ i) :
    ∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) →
      multiExpCoeff B k' (harperR k' T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1) n = 0 := by
  rintro n ⟨p, hp, hpn, hpT⟩
  refine multiExpCoeff_smooth B k' (harperR k' T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1) n fun hsm => ?_
  have hmem := hsm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := hsm.1; omega⟩)
  obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hmem
  have hp_in : p ∈ (Finset.range (ℓ + 1)).biUnion (harperBlock T₀) :=
    Finset.mem_biUnion.mpr ⟨i, hi, hB i hpi⟩
  rw [harperBlock_biUnion_eq hL.hT_ee1 ℓ] at hp_in
  have hple : (p : ℝ) ≤ harperCutoff T₀ ℓ :=
    (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_in).1).2 : (p : ℝ) ≤ _).trans
      (Nat.floor_le (by linarith [hL.hcutoff_ge2 ℓ]))
  linarith [hL.hcutoff_le_T hk hℓ]

/-- `2k`-prime-power recursion for any sub-block `multiExpCoeff` (`0 ≤ k' ≤ 2 k`) up to `ℓ`. -/
lemma harper_subblock_multiExp_rec {k C_sl C_maj T₀ α k' : ℝ}
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hk'0 : 0 ≤ k') (hk'2 : k' ≤ 2 * k)
    (ℓ : ℕ) {B : ℕ → Finset ℕ} (hB : ∀ i, B i ⊆ harperBlock T₀ i) :
    ∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n →
      multiExpCoeff B k' (harperR k' T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1) n ≠ 0 →
      ‖multiExpCoeff B k' (harperR k' T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1) (p ^ r * n)‖ ≤
        (2 * k) ^ r / (Nat.factorial r : ℝ) *
          ‖multiExpCoeff B k' (harperR k' T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1) n‖ := by
  let B' : ℕ → Finset ℕ := fun i => if i < ℓ + 1 then B i else ∅
  have hcongr : multiExpCoeff B k' (harperR k' T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1) =
      multiExpCoeff B' k' (harperR k' T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1) :=
    multiExpCoeff_congr_lt k' (harperR k' T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1)
      fun i hi => by dsimp only [B']; simp only [hi, ↓reduceIte]
  rw [hcongr]
  have hdisj : ∀ i j, i ≠ j → Disjoint (B' i) (B' j) := fun i j hne => by
    by_cases hi : i < ℓ + 1 <;> by_cases hj : j < ℓ + 1 <;> simp only [B', hi, hj, ↓reduceIte]
    · exact Disjoint.mono (hB i) (hB j) (harperBlock_disjoint hL.hT_ee1 i j hne)
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  have hc : ∀ i, ∀ q ∈ B' i, ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α q‖ ≤ 1 := fun i q hq => by
    dsimp only [B'] at hq
    split_ifs at hq with hi
    · have hq_hb : q ∈ harperBlock T₀ i := hB i hq
      have hq_pr := harperBlock_prime T₀ i q hq_hb
      have hq_in : q ∈ (Finset.range (ℓ + 1)).biUnion (harperBlock T₀) :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hq_hb⟩
      rw [harperBlock_biUnion_eq hL.hT_ee1 ℓ] at hq_in
      exact norm_ccPrimeCoeff_le_one (hL.hcutoff_ge2 ℓ) hα0 hq_pr.two_le
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_in).1).2
    · exact absurd hq (Finset.notMem_empty q)
  intro p r n hp hr hn han
  refine (multiExpCoeff_prime_pow_rec hdisj hk'0 (harperR k' T₀) hc (ℓ + 1) p r n hp hr hn han).trans ?_
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ hk'0 hk'2 r) (by positivity))
    (norm_nonneg _)

/-- Diagonal bound for any sub-block `multiExpCoeff` up to `ℓ`. -/
lemma harper_subblock_multiExp_diag_le {k C_sl C_maj T₀ α k' : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀)
    {B : ℕ → Finset ℕ} (hB : ∀ i, B i ⊆ harperBlock T₀ i) :
    dirichletPolyDiag (harperExpTotalLen k' T₀ ℓ)
        (multiExpCoeff B k' (harperR k' T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1)) ≤
      Real.exp (k' ^ 2 * (Real.log (logScale T₀ α) + 90)) := by
  have hP : ∀ i, ∀ p ∈ B i, Nat.Prime p := fun i p hp => harperBlock_prime T₀ i p (hB i hp)
  have hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j) :=
    fun i j hne => Disjoint.mono (hB i) (hB j) (harperBlock_disjoint hL.hT_ee1 i j hne)
  refine (dirichletPolyDiag_multiExp_le hP hdisj k' (ccPrimeCoeff (harperCutoff T₀ ℓ) α)
    (harper_expBlock_len_ok hL k' hB) (ℓ + 1)).trans ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (harper_diag_blocks_le hk hL hα0 hα_half hℓ hB) (sq_nonneg k'))

/-- Truncation bound for any sub-block `multiExpCoeff` up to `ℓ`. -/
lemma harper_subblock_multiExp_trunc {k C_sl C_maj T₀ : ℝ} (hL : HarperLargeT k C_sl C_maj T₀)
    (k' α : ℝ) (ℓ : ℕ) {B : ℕ → Finset ℕ} (hB : ∀ i, B i ⊆ harperBlock T₀ i) :
    ∀ n : ℕ, harperExpTotalLen k' T₀ ℓ < n →
      multiExpCoeff B k' (harperR k' T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1) n = 0 :=
  multiExpCoeff_trunc k' (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (harper_expBlock_len_ok hL k' hB) (ℓ + 1)

/-- Truncation bound for `sqHomCoeff (sqShell x m) r c` at `(2^(2(m+1)))^r`. -/
lemma harper_sqShell_trunc (x : ℝ) (m r : ℕ) (c : ℕ → ℂ) :
    ∀ n : ℕ, (2 ^ (2 * (m + 1))) ^ r < n → sqHomCoeff (sqShell x m) r c n = 0 := by
  intro n hgt; unfold sqHomCoeff
  have hnot : ¬∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn (sqShell x m) q ∧ q.primeFactorsList.length = r := by
    rintro ⟨q, rfl, hsm, hlen⟩
    have hbd : ∀ p ∈ sqShell x m, p ≤ 2 ^ (m + 1) := fun p hp =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _)
    have hq_le : q ≤ (2 ^ (m + 1)) ^ r :=
      smooth_len_le_pow hbd (Nat.one_le_pow _ _ (by norm_num)) hsm hlen.le
    have hq2 : q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r := by
      calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r) ^ 2 := Nat.pow_le_pow_left hq_le 2
        _ = (2 ^ (2 * (m + 1))) ^ r := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    omega
  simp [hnot]

/-- Truncation bound for `blockHomCoeff (harperBlock T₀ j) m c` at `⌊x_j⌋^m`. -/
lemma harper_badBlock_trunc {T₀ : ℝ} (j : ℕ) (hx2 : 2 ≤ harperCutoff T₀ j) (m : ℕ) (c : ℕ → ℂ) :
    ∀ n : ℕ, ⌊harperCutoff T₀ j⌋₊ ^ m < n → blockHomCoeff (harperBlock T₀ j) m c n = 0 := by
  intro n hgt; unfold blockHomCoeff
  have hnot : ¬(isSmoothOn (harperBlock T₀ j) n ∧ n.primeFactorsList.length = m) := by
    rintro ⟨hsm, hlen⟩
    have hbd : ∀ p ∈ harperBlock T₀ j, p ≤ ⌊harperCutoff T₀ j⌋₊ := fun p hp => by
      cases j with
      | zero => exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      | succ j' => exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have h1 : 1 ≤ ⌊harperCutoff T₀ j⌋₊ := Nat.le_floor (by norm_num; linarith)
    have := smooth_len_le_pow hbd h1 hsm hlen.le
    omega
  simp [hnot]

/-- `sqHomCoeff` vanishes off `isSmoothOn P`. -/
lemma sqHomCoeff_smooth (P : Finset ℕ) (r : ℕ) (c : ℕ → ℂ) :
    ∀ n : ℕ, ¬isSmoothOn P n → sqHomCoeff P r c n = 0 := by
  intro n hnot; unfold sqHomCoeff
  have h : ¬∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = r := by
    rintro ⟨q, rfl, hsm, _⟩
    rw [sq] at hnot
    exact hnot (by simpa [Finset.union_idempotent] using isSmoothOn_mul hsm hsm)
  simp [h]

/-- `blockHomCoeff` vanishes off `isSmoothOn P`. -/
lemma blockHomCoeff_smooth (P : Finset ℕ) (m : ℕ) (c : ℕ → ℂ) :
    ∀ n : ℕ, ¬isSmoothOn P n → blockHomCoeff P m c n = 0 := by
  intro n hnot; unfold blockHomCoeff; simp [hnot]

/-- Smoothness (`T₀`-smooth) for `sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m)`. -/
lemma harper_sqShell_smooth_T {k C_sl C_maj T₀ : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀)
    (m r : ℕ) (c : ℕ → ℂ) :
    ∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) →
      sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) r c n = 0 := by
  rintro n ⟨p, hp, hpn, hpT⟩
  refine sqHomCoeff_smooth _ _ _ n fun hsm => ?_
  have hp_mem := hsm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := hsm.1; omega⟩)
  have hp_le_sq : p ≤ ⌊Real.sqrt (harperCutoff T₀ ℓ)⌋₊ :=
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).2.trans (min_le_right _ _)
  have hx2 := hL.hcutoff_ge2 ℓ
  have hsqrt_le : Real.sqrt (harperCutoff T₀ ℓ) ≤ harperCutoff T₀ ℓ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (harperCutoff T₀ ℓ) := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ harperCutoff T₀ ℓ)]
  have hp_le : (p : ℝ) ≤ harperCutoff T₀ ℓ :=
    ((by exact_mod_cast hp_le_sq : (p : ℝ) ≤ _).trans (Nat.floor_le (Real.sqrt_nonneg _))).trans hsqrt_le
  linarith [hL.hcutoff_le_T hk hℓ]

/-- Disjointness between `harperBlockAbove T₀ (2^(m+1))` (blocks `0..ℓ`) and `sqShell x m`. -/
lemma harperBlockAbove_disjoint_sqShell (T₀ x : ℝ) (ℓ m : ℕ) :
    Disjoint ((Finset.range (ℓ + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1)))) (sqShell x m) := by
  rw [Finset.disjoint_biUnion_left]
  intro i _
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hgt : 2 ^ (m + 1) < p := (Finset.mem_filter.mp hp1).2
  have hle : p ≤ 2 ^ (m + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).2.trans (min_le_left _ _)
  omega

/-- Disjointness between blocks `0..(j-1)` and `harperBlock T₀ j`. -/
lemma harper_prev_disjoint_block {k C_sl C_maj T₀ : ℝ} (hL : HarperLargeT k C_sl C_maj T₀)
    {j : ℕ} (_hj1 : 1 ≤ j) :
    Disjoint ((Finset.range j).biUnion (harperBlock T₀)) (harperBlock T₀ j) := by
  rw [Finset.disjoint_biUnion_left]
  intro i hi
  exact harperBlock_disjoint hL.hT_ee1 i j (by have := Finset.mem_range.mp hi; omega)

/-- Disjointness between `sqShell x m` (`m ≤ sqSplitIdx T₀`) and `harperBlock T₀ j` (`j ≥ 1`). -/
lemma harper_sqShell_disjoint_block {k C_sl C_maj T₀ : ℝ} (hL : HarperLargeT k C_sl C_maj T₀)
    {j m : ℕ} (hj1 : 1 ≤ j) (hm : m ≤ sqSplitIdx T₀) (x : ℝ) :
    Disjoint (sqShell x m) (harperBlock T₀ j) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hle : p ≤ 2 ^ (m + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2.trans (min_le_left _ _)
  have h2m : (2 : ℝ) ^ m ≤ (Real.log (Real.log T₀)) ^ 2 := pow_two_le_ll_sq_of_le_split hL hm
  have hgt_r : (2 : ℝ) ^ (m + 1) ≤ harperCutoff T₀ 0 := by
    rw [pow_succ]; linarith [hL.hsq_lt_x0, sq_nonneg (Real.log (Real.log T₀))]
  have hgt : 2 ^ (m + 1) < p := by
    cases j with
    | zero => omega
    | succ j' =>
      have hp_gt : ⌊harperCutoff T₀ j'⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      have hcut : harperCutoff T₀ 0 ≤ harperCutoff T₀ j' := harperCutoff_mono hL.hT_ee1 (Nat.zero_le j')
      have hfl : 2 ^ (m + 1) ≤ ⌊harperCutoff T₀ j'⌋₊ := Nat.le_floor (by push_cast; linarith)
      omega
  omega

/-- Length helper: `⌊x_j⌋^{harperM T₀ j} ≤ T₀^{1/20}`. -/
lemma harper_badBlock_len_le {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀)
    (j : ℕ) (hx2 : 2 ≤ harperCutoff T₀ j) :
    ((⌊harperCutoff T₀ j⌋₊ ^ harperM T₀ j : ℕ) : ℝ) ≤ T₀ ^ (1 / 20 : ℝ) := by
  have h1 : 1 ≤ ⌊harperCutoff T₀ j⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hpow : ⌊harperCutoff T₀ j⌋₊ ^ harperM T₀ j ≤ ⌊harperCutoff T₀ j⌋₊ ^ (2 * harperM T₀ j) :=
    Nat.pow_le_pow_right h1 (by omega)
  exact (by exact_mod_cast hpow : ((⌊harperCutoff T₀ j⌋₊ ^ harperM T₀ j : ℕ) : ℝ) ≤ _).trans
    (harper_homLen_le hT j)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `multiExpCoeff_congr_lt` instantiates on empty/arbitrary block families. -/
example : multiExpCoeff (fun _ => ∅) 1 (fun _ => 1) (fun _ => 1) 0 =
    multiExpCoeff (fun _ => {2}) 1 (fun _ => 1) (fun _ => 1) 0 :=
  multiExpCoeff_congr_lt 1 (fun _ => 1) (fun _ => 1) 0 fun _ hi => absurd hi (Nat.not_lt_zero _)

end HardGapBarrier1.HarperComb
