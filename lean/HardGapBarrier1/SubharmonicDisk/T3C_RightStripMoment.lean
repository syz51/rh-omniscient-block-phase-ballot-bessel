/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.SubharmonicDisk.T3C_RightStripAux
import HardGapBarrier1.SubharmonicDisk.T3C_RightStripNearAndBdy
import Foundations.LibANTGL1.DirichletPolyMeanValue

/-!
# Track 3C — Unconditional Dyadic Right-Strip `I_{-p}` Ceiling (`T3C_RightStripMoment`)

100% pure-Mathlib bounds on the right strip `σ ∈ [1/2, 3/4]` (i.e. `Re s ∈ [1, 5/4]`):
1. `I_neg_two_right_far_one`: unconditional dyadic `dirichlet_poly_t_mean_value` bound
   `I_neg 2 σ T₀ ≤ C_far` on `σ ∈ (1/2 + 1 / log T₀, 3/4]` via `L(μ * μ, s) = ζ(s)⁻²`.
2. `I_neg_rpow_right_strip_le`: unified bound
   `I_neg p σ T₀ ≤ 1 + max (exp 6 * I_neg 2 (1 / 2) T₀) C_far`
   for all `σ ∈ [1/2, 3/4]` and `p ∈ [1, 2]`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real LSeries.notation
open Complex MeasureTheory Real Set Foundations

namespace HardGapBarrier1.SubharmonicDisk

noncomputable section

/-- Dyadic block coefficient `L²` bound on `2^j N₀ < n ≤ 2^(j+1) N₀`. -/
private lemma sum_dyadic_moebiusSqCoeff_sq_le {T₀ η : ℝ} {N₀ : ℕ}
    (hT₀_pos : 0 < T₀) (hlogT_ge : 400 ≤ Real.log T₀) (hη_lo : 1 / Real.log T₀ < η)
    (hN₀_pos : 1 ≤ N₀) (hN₀_le_2T₀ : (N₀ : ℝ) ≤ 2 * T₀) (j : ℕ) :
    let Mj : ℕ := 2 ^ j * N₀
    let r : ℝ := Real.exp (-(2 * Real.log 2 / Real.log T₀))
    ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1) * N₀),
      ‖(if Mj < n then moebiusSqCoeff η n else 0)‖ ^ 2 ≤
      16 * ((j : ℝ) + 1) ^ 3 * (Real.log T₀) ^ 3 * r ^ j / (Mj : ℝ) := by
  intro Mj r
  have hlogT_pos : 0 < Real.log T₀ := by linarith
  have hη_pos : 0 < η := lt_trans (by positivity) hη_lo
  have hlen_pos : 1 ≤ 2 ^ (j + 1) * N₀ := Nat.mul_pos Nat.one_le_two_pow hN₀_pos
  have hMj_pos : (0 : ℝ) < (Mj : ℝ) := by exact_mod_cast Nat.mul_pos Nat.one_le_two_pow hN₀_pos
  have hterm_b : ∀ n ∈ Finset.Icc 1 (2 ^ (j + 1) * N₀),
      ‖(if Mj < n then moebiusSqCoeff η n else 0)‖ ^ 2 ≤
        ((Nat.divisors n).card : ℝ) ^ 2 / ((Mj : ℝ) ^ (1 + η)) ^ 2 := by
    intro n hn
    split_ifs with hgt
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hMj_le : (Mj : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt.le
      have hpow_le : (Mj : ℝ) ^ (1 + η) ≤ (n : ℝ) ^ (1 + η) :=
        Real.rpow_le_rpow hMj_pos.le hMj_le (by linarith)
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (Nat.divisors n).card)
        (Real.rpow_pos_of_pos hMj_pos _) hpow_le
      have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_moebiusSqCoeff_le hη_pos hn1).trans hdiv) 2
      rwa [div_pow] at hsq
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
  have hsum1 : ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1) * N₀),
      ‖(if Mj < n then moebiusSqCoeff η n else 0)‖ ^ 2 ≤
      ((2 ^ (j + 1) * N₀ : ℕ) : ℝ) * (1 + Real.log ((2 ^ (j + 1) * N₀ : ℕ) : ℝ)) ^ 3 /
        ((Mj : ℝ) ^ (1 + η)) ^ 2 := by
    calc ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1) * N₀), ‖(if Mj < n then moebiusSqCoeff η n else 0)‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1) * N₀),
            ((Nat.divisors n).card : ℝ) ^ 2 / ((Mj : ℝ) ^ (1 + η)) ^ 2 :=
          Finset.sum_le_sum hterm_b
      _ = (∑ n ∈ Finset.Icc 1 (2 ^ (j + 1) * N₀), ((Nat.divisors n).card : ℝ) ^ 2) /
            ((Mj : ℝ) ^ (1 + η)) ^ 2 := (Finset.sum_div _ _ _).symm
      _ ≤ ((2 ^ (j + 1) * N₀ : ℕ) : ℝ) * (1 + Real.log ((2 ^ (j + 1) * N₀ : ℕ) : ℝ)) ^ 3 /
            ((Mj : ℝ) ^ (1 + η)) ^ 2 :=
          div_le_div_of_nonneg_right (sum_divisors_card_sq_le hlen_pos) (by positivity)
  have hlog_bd : 1 + Real.log ((2 ^ (j + 1) * N₀ : ℕ) : ℝ) ≤ 2 * ((j : ℝ) + 1) * Real.log T₀ := by
    have hle_prod : ((2 ^ (j + 1) * N₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 2) * T₀ := by
      push_cast; rw [pow_succ (2 : ℝ) (j + 1)]
      nlinarith [hN₀_le_2T₀, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j + 1)]
    have hlog1 := Real.log_le_log (by positivity) hle_prod
    rw [Real.log_mul (by positivity) hT₀_pos.ne', Real.log_pow] at hlog1
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hj2 : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
    rw [hj2] at hlog1
    nlinarith
  have hpow_den : ((Mj : ℝ) ^ (1 + η)) ^ 2 = (Mj : ℝ) ^ 2 * (Mj : ℝ) ^ (2 * η) := by
    rw [← Real.rpow_natCast ((Mj : ℝ) ^ (1 + η)) 2, ← Real.rpow_mul hMj_pos.le,
        show (1 + η) * (2 : ℕ) = (2 : ℝ) + 2 * η by push_cast; ring,
        Real.rpow_add hMj_pos, Real.rpow_two]
  have hrj : ((Mj : ℝ) ^ (2 * η))⁻¹ ≤ r ^ j := by
    have hMj_ge : ((2 : ℝ) ^ j) ≤ (Mj : ℝ) := by
      dsimp only [Mj]; push_cast
      have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_pos
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
    have h1 : ((2 : ℝ) ^ j) ^ (2 * η) ≤ (Mj : ℝ) ^ (2 * η) :=
      Real.rpow_le_rpow (by positivity) hMj_ge (by positivity)
    have h2 : r ^ j = (((2 : ℝ) ^ j) ^ (2 / Real.log T₀))⁻¹ := by
      dsimp only [r]
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by positivity), Real.log_pow, ← Real.exp_neg]
      congr 1; ring
    have hexp_le : 2 / Real.log T₀ ≤ 2 * η := by
      have : 2 / Real.log T₀ = 2 * (1 / Real.log T₀) := by ring
      linarith
    have h3 : ((2 : ℝ) ^ j) ^ (2 / Real.log T₀) ≤ ((2 : ℝ) ^ j) ^ (2 * η) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hexp_le
    rw [h2]
    exact inv_anti₀ (by positivity) (h3.trans h1)
  have h2Mj : ((2 ^ (j + 1) * N₀ : ℕ) : ℝ) = 2 * (Mj : ℝ) := by
    dsimp only [Mj]; push_cast; rw [pow_succ]; ring
  rw [hpow_den, h2Mj] at hsum1
  have hlog_nn : 0 ≤ 1 + Real.log ((2 ^ (j + 1) * N₀ : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((2 ^ (j + 1) * N₀ : ℕ) : ℝ) := by exact_mod_cast hlen_pos
    linarith [Real.log_nonneg h1]
  rw [h2Mj] at hlog_bd hlog_nn
  have hcube := pow_le_pow_left₀ hlog_nn hlog_bd 3
  have h8 : (2 * ((j : ℝ) + 1) * Real.log T₀) ^ 3 = 8 * ((j : ℝ) + 1) ^ 3 * (Real.log T₀) ^ 3 := by ring
  rw [h8] at hcube
  calc ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1) * N₀), ‖(if Mj < n then moebiusSqCoeff η n else 0)‖ ^ 2
      ≤ 2 * (Mj : ℝ) * (1 + Real.log (2 * (Mj : ℝ))) ^ 3 /
          ((Mj : ℝ) ^ 2 * (Mj : ℝ) ^ (2 * η)) := hsum1
    _ ≤ 2 * (Mj : ℝ) * (8 * ((j : ℝ) + 1) ^ 3 * (Real.log T₀) ^ 3) /
          ((Mj : ℝ) ^ 2 * (Mj : ℝ) ^ (2 * η)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by positivity)) (by positivity)
    _ = (16 * ((j : ℝ) + 1) ^ 3 * (Real.log T₀) ^ 3 / (Mj : ℝ)) * ((Mj : ℝ) ^ (2 * η))⁻¹ := by
        have hpos2 : (Mj : ℝ) ^ (2 * η) ≠ 0 := (Real.rpow_pos_of_pos hMj_pos _).ne'
        field_simp [hMj_pos.ne', hpos2]; ring
    _ ≤ (16 * ((j : ℝ) + 1) ^ 3 * (Real.log T₀) ^ 3 / (Mj : ℝ)) * r ^ j :=
        mul_le_mul_of_nonneg_left hrj (by positivity)
    _ = 16 * ((j : ℝ) + 1) ^ 3 * (Real.log T₀) ^ 3 * r ^ j / (Mj : ℝ) := by ring

/-- Uniform convergence step: if every dyadic partial sum `S_init + ∑_{j<K} S_blk j` has
`L²([T₀, 2 T₀])` norm squared `≤ B`, then `∫_{T₀}^{2 T₀} ‖ζ(1/2 + σ + i u)‖⁻⁴ du ≤ B`. -/
private lemma integral_inv_zeta_pow4_le_of_partial_sums {T₀ σ B : ℝ} {N₀ : ℕ}
    (hT₀_pos : 0 < T₀) (hσ_gt : 1 / 2 < σ) (hN₀_pos : 1 ≤ N₀)
    (hpart : ∀ K : ℕ,
      let η : ℝ := σ - 1 / 2
      let a : ℕ → ℂ := moebiusSqCoeff η
      let b : ℕ → ℕ → ℂ := fun j n => if 2 ^ j * N₀ < n then a n else 0
      ∫ u in Set.Icc T₀ (2 * T₀),
        ‖LibANTGL1.dirichletPoly N₀ a u +
          ∑ j ∈ Finset.range K, LibANTGL1.dirichletPoly (2 ^ (j + 1) * N₀) (b j) u‖ ^ 2 ≤ B) :
    ∫ u in Set.Icc T₀ (2 * T₀),
      ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))) ≤ B := by
  set η : ℝ := σ - 1 / 2
  have hη_pos : 0 < η := sub_pos.mpr hσ_gt
  let a : ℕ → ℂ := moebiusSqCoeff η
  let b : ℕ → ℕ → ℂ := fun j n => if 2 ^ j * N₀ < n then a n else 0
  let S_init : ℝ → ℂ := LibANTGL1.dirichletPoly N₀ a
  let S_blk : ℕ → ℝ → ℂ := fun j => LibANTGL1.dirichletPoly (2 ^ (j + 1) * N₀) (b j)
  have hsumm_norm : Summable (fun n : ℕ => ‖a n‖) := by
    have hs0 := (inv_zeta_sq_eq_LSeries_moebius_sq (s := ((1 + η : ℝ) : ℂ)) (by simp; linarith)).1
    refine hs0.norm.congr fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [a, moebiusSqCoeff, LSeries.term_zero]
    · have h := LSeries_term_moebiusSq_eq (σ := σ) (η := η) (u := 0) rfl (by omega : 1 ≤ n)
      have hs_eq : ((1 / 2 + σ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = ((1 + η : ℝ) : ℂ) := by
        dsimp only [η]; push_cast; ring
      rw [hs_eq] at h
      rw [h, norm_mul, show ‖(n : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ)))‖ = 1 by simp, mul_one]
  set M_sum : ℝ := ∑' n : ℕ, ‖a n‖
  have hM_nn : 0 ≤ M_sum := tsum_nonneg fun _ => norm_nonneg _
  apply le_of_forall_pos_le_add
  intro ε hε
  set eps0 : ℝ := ε / (T₀ * (2 * M_sum + 1))
  have heps0_pos : 0 < eps0 := div_pos hε (by positivity)
  have htend : Filter.Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (2 ^ K * N₀ + 1), ‖a n‖)
      Filter.atTop (nhds M_sum) := by
    have hmono : Filter.Tendsto (fun K : ℕ => 2 ^ K * N₀ + 1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro m; refine ⟨m, fun K hK => ?_⟩
      have : K ≤ 2 ^ K * N₀ := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ hN₀_pos)
      omega
    exact hsumm_norm.hasSum.tendsto_sum_nat.comp hmono
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend eps0 heps0_pos
  have htail_lt : M_sum - ∑ n ∈ Finset.range (2 ^ K * N₀ + 1), ‖a n‖ < eps0 := by
    have hdist := hK K le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hpt_err : ∀ u ∈ Set.Icc T₀ (2 * T₀),
      ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))) ≤
        ‖S_init u + ∑ j ∈ Finset.range K, S_blk j u‖ ^ 2 + ε / T₀ := by
    intro u _
    set s : ℂ := ((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I
    have hs_re : 1 < s.re := by simp [s]; linarith
    obtain ⟨hsumm_s, hL_eq, _⟩ := inv_zeta_sq_eq_LSeries_moebius_sq hs_re
    have hnorm4 : ‖riemannZeta s‖ ^ (-(2 * (2 : ℝ))) = ‖((riemannZeta s)⁻¹) ^ 2‖ ^ 2 := by
      rw [norm_pow, norm_inv, ← pow_mul, inv_pow, show -(2 * (2 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
    have hpart_eq : S_init u + ∑ j ∈ Finset.range K, S_blk j u =
        ∑ n ∈ Finset.range (2 ^ K * N₀ + 1), LSeries.term ↗(moebiusC * moebiusC) s n := by
      have hsum_Icc : ∀ K' : ℕ, S_init u + ∑ j ∈ Finset.range K', S_blk j u =
          ∑ n ∈ Finset.Icc 1 (2 ^ K' * N₀), a n * (n : ℂ) ^ (-(Complex.I * (u : ℂ))) := by
        intro K'
        induction K' with
        | zero => simp [S_init, LibANTGL1.dirichletPoly]
        | succ k ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ih]
          have hblk_eq : S_blk k u =
              ∑ n ∈ Finset.Ioc (2 ^ k * N₀) (2 ^ (k + 1) * N₀),
                a n * (n : ℂ) ^ (-(Complex.I * (u : ℂ))) := by
            unfold S_blk LibANTGL1.dirichletPoly
            dsimp only [b]; simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
            congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
            have : 1 ≤ 2 ^ k * N₀ := Nat.mul_pos Nat.one_le_two_pow hN₀_pos; omega
          rw [hblk_eq]
          have hdisj : Disjoint (Finset.Icc 1 (2 ^ k * N₀)) (Finset.Ioc (2 ^ k * N₀) (2 ^ (k + 1) * N₀)) := by
            rw [Finset.disjoint_left]; intro n h1 h2
            rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
          rw [← Finset.sum_union hdisj]
          congr 1; ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
          have : 2 ^ k * N₀ ≤ 2 ^ (k + 1) * N₀ := by
            rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := k), hN₀_pos]
          omega
      rw [hsum_Icc K]
      have hrange : Finset.range (2 ^ K * N₀ + 1) = insert 0 (Finset.Icc 1 (2 ^ K * N₀)) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      refine Finset.sum_congr rfl fun n hn =>
        (LSeries_term_moebiusSq_eq (σ := σ) (η := η) (u := u) rfl (Finset.mem_Icc.mp hn).1).symm
    have hterm_norm : ∀ n : ℕ, ‖LSeries.term ↗(moebiusC * moebiusC) s n‖ = ‖a n‖ := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp [a, moebiusSqCoeff, LSeries.term_zero]
      · rw [LSeries_term_moebiusSq_eq (σ := σ) (η := η) (u := u) rfl (by omega : 1 ≤ n), norm_mul]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp [a]
    set P_K : ℂ := S_init u + ∑ j ∈ Finset.range K, S_blk j u
    have hdiff_le : ‖((riemannZeta s)⁻¹) ^ 2 - P_K‖ ≤ eps0 := by
      rw [hL_eq, LSeries, hpart_eq]
      have hsub : (∑' n : ℕ, LSeries.term ↗(moebiusC * moebiusC) s n) -
          ∑ n ∈ Finset.range (2 ^ K * N₀ + 1), LSeries.term ↗(moebiusC * moebiusC) s n =
          ∑' n : ℕ, LSeries.term ↗(moebiusC * moebiusC) s (n + (2 ^ K * N₀ + 1)) :=
        (eq_sub_of_add_eq' (hsumm_s.sum_add_tsum_nat_add (2 ^ K * N₀ + 1))).symm
      rw [hsub]
      have htsum_le : ‖∑' n : ℕ, LSeries.term ↗(moebiusC * moebiusC) s (n + (2 ^ K * N₀ + 1))‖ ≤
          ∑' n : ℕ, ‖LSeries.term ↗(moebiusC * moebiusC) s (n + (2 ^ K * N₀ + 1))‖ :=
        norm_tsum_le_tsum_norm ((hsumm_s.norm).comp_injective (add_left_injective (2 ^ K * N₀ + 1)))
      have htail_eq : ∑' n : ℕ, ‖LSeries.term ↗(moebiusC * moebiusC) s (n + (2 ^ K * N₀ + 1))‖ =
          M_sum - ∑ n ∈ Finset.range (2 ^ K * N₀ + 1), ‖a n‖ := by
        simp_rw [hterm_norm]
        exact eq_sub_of_add_eq' (hsumm_norm.sum_add_tsum_nat_add (2 ^ K * N₀ + 1))
      rw [htail_eq] at htsum_le
      exact htsum_le.trans htail_lt.le
    have hZ_le : ‖((riemannZeta s)⁻¹) ^ 2‖ ≤ M_sum := by
      rw [hL_eq, LSeries]
      calc ‖∑' n, LSeries.term ↗(moebiusC * moebiusC) s n‖
          ≤ ∑' n, ‖LSeries.term ↗(moebiusC * moebiusC) s n‖ := norm_tsum_le_tsum_norm hsumm_s.norm
        _ = M_sum := by simp_rw [hterm_norm]; rfl
    have hP_le : ‖P_K‖ ≤ M_sum := by
      rw [show P_K = ∑ n ∈ Finset.range (2 ^ K * N₀ + 1), LSeries.term ↗(moebiusC * moebiusC) s n from hpart_eq]
      calc ‖∑ n ∈ Finset.range (2 ^ K * N₀ + 1), LSeries.term ↗(moebiusC * moebiusC) s n‖
          ≤ ∑ n ∈ Finset.range (2 ^ K * N₀ + 1), ‖LSeries.term ↗(moebiusC * moebiusC) s n‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range (2 ^ K * N₀ + 1), ‖a n‖ := by simp_rw [hterm_norm]
        _ ≤ M_sum := hsumm_norm.sum_le_tsum _ fun _ _ => norm_nonneg _
    have hsq_diff : ‖((riemannZeta s)⁻¹) ^ 2‖ ^ 2 - ‖P_K‖ ^ 2 ≤ ε / T₀ := by
      have h1 : ‖((riemannZeta s)⁻¹) ^ 2‖ - ‖P_K‖ ≤ eps0 := (norm_sub_norm_le _ _).trans hdiff_le
      have h2 : ‖((riemannZeta s)⁻¹) ^ 2‖ + ‖P_K‖ ≤ 2 * M_sum + 1 := by linarith
      have h3 : (‖((riemannZeta s)⁻¹) ^ 2‖ - ‖P_K‖) * (‖((riemannZeta s)⁻¹) ^ 2‖ + ‖P_K‖) ≤
          eps0 * (2 * M_sum + 1) := by
        by_cases hneg : ‖((riemannZeta s)⁻¹) ^ 2‖ - ‖P_K‖ ≤ 0
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)) (by positivity)
        · exact mul_le_mul h1 h2 (by positivity) heps0_pos.le
      have heps_val : eps0 * (2 * M_sum + 1) = ε / T₀ := by
        dsimp only [eps0]; field_simp [hT₀_pos.ne', (by positivity : (2 * M_sum + 1) ≠ 0)]
      nlinarith
    rw [hnorm4]; linarith
  have hcont_z : ContinuousOn
      (fun u : ℝ => ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))
      (Set.Icc T₀ (2 * T₀)) := by
    intro u hu
    have hs : ((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith [hu.1]
    have hne : riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    have hline : Continuous (fun x : ℝ => ((1 / 2 + σ : ℝ) : ℂ) + (x : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ((((differentiableAt_riemannZeta hs).continuousAt.comp
      (f := fun x : ℝ => ((1 / 2 + σ : ℝ) : ℂ) + (x : ℂ) * Complex.I) hline.continuousAt).norm).rpow_const
      (Or.inl (norm_ne_zero_iff.mpr hne))).continuousWithinAt
  have hcont_sum : Continuous (fun u => ∑ j ∈ Finset.range K, S_blk j u) := by
    have : ∀ K' : ℕ, Continuous (fun u => ∑ j ∈ Finset.range K', S_blk j u) := fun K' => by
      induction K' with
      | zero => simpa using continuous_const
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (LibANTGL1.continuous_dirichletPoly _ _)
    exact this K
  have hint_P : IntegrableOn (fun u => ‖S_init u + ∑ j ∈ Finset.range K, S_blk j u‖ ^ 2)
      (Set.Icc T₀ (2 * T₀)) :=
    (((LibANTGL1.continuous_dirichletPoly N₀ a).add hcont_sum).norm.pow 2).integrableOn_Icc
  have hint_c : IntegrableOn (fun _ : ℝ => ε / T₀) (Set.Icc T₀ (2 * T₀)) :=
    continuousOn_const.integrableOn_Icc
  have hmono := MeasureTheory.setIntegral_mono_on hcont_z.integrableOn_Icc
    (hint_P.add hint_c) measurableSet_Icc hpt_err
  dsimp only [Pi.add_apply] at hmono
  rw [MeasureTheory.integral_add hint_P hint_c, MeasureTheory.setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hmono
  have hconst_eq : (2 * T₀ - T₀) * (ε / T₀) = ε := by field_simp [hT₀_pos.ne']; ring
  rw [hconst_eq] at hmono
  linarith [hpart K]

/-- Unconditional dyadic `dirichlet_poly_t_mean_value` ceiling on `1/2 + 1 / log T₀ < σ ≤ 3/4`:
there exist `C_far > 0` and `T_far > exp(exp 1)` such that for ALL `T₀ ≥ T_far` and
`1/2 + 1 / log T₀ < σ ≤ 3/4`, `I_neg 2 σ T₀ ≤ C_far`. -/
theorem I_neg_two_right_far_one :
    ∃ C_far T_far : ℝ, 0 < C_far ∧ Real.exp (Real.exp 1) < T_far ∧
      ∀ {T₀ σ : ℝ}, T_far ≤ T₀ → 1 / 2 + 1 / Real.log T₀ < σ → σ ≤ 3 / 4 →
        I_neg 2 σ T₀ ≤ C_far := by
  obtain ⟨C_mv, hC_mv, hmv⟩ := LibANTGL1.dirichlet_poly_t_mean_value
  set C_init : ℝ := 2 * (1 + C_mv * 4 * Real.pi) * (2 ^ 14)
  set C_tail : ℝ := 4 * (1 + C_mv * 8 * Real.pi) * (2 ^ 25)
  set T_far : ℝ := Real.exp 400
  have hT_far_gt : Real.exp (Real.exp 1) < T_far :=
    Real.exp_lt_exp.mpr (by linarith [Real.exp_one_lt_d9])
  refine ⟨C_init + C_tail, T_far, by positivity, hT_far_gt, fun {T₀ σ} hT₀ hσ_lo _hσ_hi => ?_⟩
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos _) hT₀
  have hlogT_ge : (400 : ℝ) ≤ Real.log T₀ := by
    rw [← Real.log_exp 400]; exact Real.log_le_log (Real.exp_pos _) hT₀
  have hlogT_pos : 0 < Real.log T₀ := by linarith
  have hlog9_le_T₀ : (Real.log T₀) ^ 9 ≤ T₀ :=
    (pow_nine_le_exp_of_ge_400 hlogT_ge).trans_eq (Real.exp_log hT₀_pos)
  set η : ℝ := σ - 1 / 2
  have hη_lo : 1 / Real.log T₀ < η := by dsimp only [η]; linarith
  have hη_pos : 0 < η := lt_trans (by positivity) hη_lo
  set N₀ : ℕ := ⌈T₀⌉₊
  have hN₀_ge_T₀ : T₀ ≤ (N₀ : ℝ) := Nat.le_ceil T₀
  have hN₀_le_2T₀ : (N₀ : ℝ) ≤ 2 * T₀ := by
    have hlt : (N₀ : ℝ) < T₀ + 1 := Nat.ceil_lt_add_one hT₀_pos.le
    have hT1 : (1 : ℝ) ≤ T₀ := le_trans (Real.one_le_exp (by norm_num)) hT₀
    linarith
  have hN₀_pos : 1 ≤ N₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hT₀_pos).ne'
  let a : ℕ → ℂ := moebiusSqCoeff η
  let b : ℕ → ℕ → ℂ := fun j n => if 2 ^ j * N₀ < n then a n else 0
  let S_init : ℝ → ℂ := LibANTGL1.dirichletPoly N₀ a
  let S_blk : ℕ → ℝ → ℂ := fun j => LibANTGL1.dirichletPoly (2 ^ (j + 1) * N₀) (b j)
  have hinit_L2 : ∫ u in Set.Icc T₀ (2 * T₀), ‖S_init u‖ ^ 2 ≤ C_init / 2 * T₀ := by
    obtain ⟨θ, hθ, hint⟩ := hmv N₀ hN₀_pos a T₀ (2 * T₀) (by linarith)
    have hcoeff : (2 * T₀ - T₀) + θ * (2 * Real.pi * (N₀ : ℝ)) ≤ (1 + C_mv * 4 * Real.pi) * T₀ := by
      have hθle : θ ≤ C_mv := (abs_le.mp hθ).2
      have h1 : θ * (2 * Real.pi * (N₀ : ℝ)) ≤ C_mv * (2 * Real.pi * (2 * T₀)) :=
        (mul_le_mul_of_nonneg_right hθle (by positivity)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN₀_le_2T₀ (by positivity)) hC_mv.le)
      linarith
    rw [hint]
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N₀, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul := mul_le_mul hcoeff (sum_init_moebiusSqCoeff_sq_le hη_pos N₀) hsum_nn (by positivity)
    dsimp only [C_init]; linarith
  set r : ℝ := Real.exp (-(2 * Real.log 2 / Real.log T₀))
  have hr0 : 0 < r := Real.exp_pos _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_lt_zero]; positivity)
  have h1mr_ge : 1 / (2 * Real.log T₀) ≤ 1 - r := by
    have hx_le1 : 2 * Real.log 2 / Real.log T₀ ≤ 1 := by
      rw [div_le_one hlogT_pos]; linarith [Real.log_two_lt_d9]
    have hhalf := half_mul_le_one_sub_exp_neg (by positivity) hx_le1
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : 1 / (2 * Real.log T₀) ≤ (2 * Real.log 2 / Real.log T₀) / 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact h1.trans hhalf
  have hblk_L2 : ∀ j : ℕ, ∫ u in Set.Icc T₀ (2 * T₀), ‖S_blk j u‖ ^ 2 ≤
      16 * (1 + C_mv * 8 * Real.pi) * ((j : ℝ) + 1) ^ 3 * (Real.log T₀) ^ 3 * r ^ j := by
    intro j
    have hlen_pos : 1 ≤ 2 ^ (j + 1) * N₀ := Nat.mul_pos Nat.one_le_two_pow hN₀_pos
    obtain ⟨θ, hθ, hint⟩ := hmv (2 ^ (j + 1) * N₀) hlen_pos (b j) T₀ (2 * T₀) (by linarith)
    have hcoeff : (2 * T₀ - T₀) + θ * (2 * Real.pi * ((2 ^ (j + 1) * N₀ : ℕ) : ℝ)) ≤
        (1 + C_mv * 8 * Real.pi) * ((2 ^ j : ℕ) : ℝ) * T₀ := by
      have hθle : θ ≤ C_mv := (abs_le.mp hθ).2
      have h2j_ge1 : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow (n := j)
      have h1 : θ * (2 * Real.pi * ((2 ^ (j + 1) * N₀ : ℕ) : ℝ)) ≤
          C_mv * 8 * Real.pi * ((2 ^ j : ℕ) : ℝ) * T₀ := by
        have ha1 : θ * (2 * Real.pi * ((2 ^ (j + 1) * N₀ : ℕ) : ℝ)) ≤
            C_mv * (2 * Real.pi * (((2 ^ (j + 1) : ℕ) : ℝ) * (2 * T₀))) :=
          (mul_le_mul_of_nonneg_right hθle (by positivity)).trans (by
            rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hN₀_le_2T₀ (by positivity)) (by positivity)) hC_mv.le)
        have ha2 : C_mv * (2 * Real.pi * (((2 ^ (j + 1) : ℕ) : ℝ) * (2 * T₀))) =
            C_mv * 8 * Real.pi * ((2 ^ j : ℕ) : ℝ) * T₀ := by push_cast; rw [pow_succ]; ring
        linarith
      nlinarith
    rw [hint]
    have hsum_b := sum_dyadic_moebiusSqCoeff_sq_le hT₀_pos hlogT_ge hη_lo hN₀_pos hN₀_le_2T₀ j
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1) * N₀), ‖b j n‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul := mul_le_mul hcoeff hsum_b hsum_nn (by positivity)
    have hTN : T₀ / (N₀ : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hN₀_pos)).mpr hN₀_ge_T₀
    have hrew : (1 + C_mv * 8 * Real.pi) * ((2 ^ j : ℕ) : ℝ) * T₀ *
        (16 * ((j : ℝ) + 1) ^ 3 * (Real.log T₀) ^ 3 * r ^ j / ((2 ^ j * N₀ : ℕ) : ℝ)) =
        (16 * (1 + C_mv * 8 * Real.pi) * ((j : ℝ) + 1) ^ 3 * (Real.log T₀) ^ 3 * r ^ j) *
          (T₀ / (N₀ : ℝ)) := by
      push_cast
      have h2j_ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      have hN₀_ne : (N₀ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN₀_pos)
      field_simp [h2j_ne, hN₀_ne]
    rw [hrew] at hmul
    nlinarith [show (0 : ℝ) ≤ 16 * (1 + C_mv * 8 * Real.pi) * ((j : ℝ) + 1) ^ 3 *
      (Real.log T₀) ^ 3 * r ^ j by positivity]
  have hpart_L2 : ∀ K : ℕ,
      ∫ u in Set.Icc T₀ (2 * T₀), ‖S_init u + ∑ j ∈ Finset.range K, S_blk j u‖ ^ 2 ≤
        (C_init + C_tail) * T₀ := by
    intro K
    have hpt_K : ∀ u ∈ Set.Icc T₀ (2 * T₀),
        ‖S_init u + ∑ j ∈ Finset.range K, S_blk j u‖ ^ 2 ≤
          2 * ‖S_init u‖ ^ 2 + 4 * ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ 2 * ‖S_blk j u‖ ^ 2 := by
      intro u _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (S_init u) (∑ j ∈ Finset.range K, S_blk j u)) 2
      have h1 : ‖S_init u + ∑ j ∈ Finset.range K, S_blk j u‖ ^ 2 ≤
          2 * ‖S_init u‖ ^ 2 + 2 * ‖∑ j ∈ Finset.range K, S_blk j u‖ ^ 2 := by
        nlinarith [sq_nonneg (‖S_init u‖ - ‖∑ j ∈ Finset.range K, S_blk j u‖)]
      linarith [weighted_finset_sum_norm_sq_le K (fun j => S_blk j u)]
    have hcont_sum : Continuous (fun u => ∑ j ∈ Finset.range K, S_blk j u) := by
      have : ∀ K' : ℕ, Continuous (fun u => ∑ j ∈ Finset.range K', S_blk j u) := fun K' => by
        induction K' with
        | zero => simpa using continuous_const
        | succ k ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (LibANTGL1.continuous_dirichletPoly _ _)
      exact this K
    have hint_lhs : IntegrableOn (fun u => ‖S_init u + ∑ j ∈ Finset.range K, S_blk j u‖ ^ 2)
        (Set.Icc T₀ (2 * T₀)) :=
      (((LibANTGL1.continuous_dirichletPoly N₀ a).add hcont_sum).norm.pow 2).integrableOn_Icc
    have hint_init : IntegrableOn (fun u => ‖S_init u‖ ^ 2) (Set.Icc T₀ (2 * T₀)) :=
      ((LibANTGL1.continuous_dirichletPoly N₀ a).norm.pow 2).integrableOn_Icc
    have hint_blk : ∀ j ∈ Finset.range K,
        IntegrableOn (fun u => ((j : ℝ) + 1) ^ 2 * ‖S_blk j u‖ ^ 2) (Set.Icc T₀ (2 * T₀)) :=
      fun j _ => (continuous_const.mul ((LibANTGL1.continuous_dirichletPoly _ _).norm.pow 2)).integrableOn_Icc
    have hint_rhs : IntegrableOn
        (fun u => 2 * ‖S_init u‖ ^ 2 + 4 * ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ 2 * ‖S_blk j u‖ ^ 2)
        (Set.Icc T₀ (2 * T₀)) :=
      (hint_init.const_mul 2).add ((MeasureTheory.integrable_finsetSum _ hint_blk).const_mul 4)
    have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hpt_K
    rw [MeasureTheory.integral_add (hint_init.const_mul 2)
          ((MeasureTheory.integrable_finsetSum _ hint_blk).const_mul 4),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ hint_blk] at hmono
    have htail_sum : ∑ j ∈ Finset.range K,
        ∫ u in Set.Icc T₀ (2 * T₀), ((j : ℝ) + 1) ^ 2 * ‖S_blk j u‖ ^ 2 ≤ C_tail / 4 * T₀ := by
      have hgeom5 := sum_pow_mul_geom_le hr0 hr1 5 K
      have h1mr6 : (2 : ℝ) ^ 15 / (1 - r) ^ 6 ≤ (2 : ℝ) ^ 21 * (Real.log T₀) ^ 6 := by
        have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 15)
          (by positivity : 0 < (1 / (2 * Real.log T₀)) ^ 6) (pow_le_pow_left₀ (by positivity) h1mr_ge 6)
        have hrew : (2 : ℝ) ^ 15 / (1 / (2 * Real.log T₀)) ^ 6 = (2 : ℝ) ^ 21 * (Real.log T₀) ^ 6 := by
          rw [div_pow, one_pow, mul_pow, div_div_eq_mul_div, div_one]; ring
        rwa [hrew] at hdiv
      calc ∑ j ∈ Finset.range K, ∫ u in Set.Icc T₀ (2 * T₀), ((j : ℝ) + 1) ^ 2 * ‖S_blk j u‖ ^ 2
          = ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ 2 * ∫ u in Set.Icc T₀ (2 * T₀), ‖S_blk j u‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => MeasureTheory.integral_const_mul _ _
        _ ≤ ∑ j ∈ Finset.range K,
              ((j : ℝ) + 1) ^ 2 * (16 * (1 + C_mv * 8 * Real.pi) * ((j : ℝ) + 1) ^ 3 *
                (Real.log T₀) ^ 3 * r ^ j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hblk_L2 j) (by positivity)
        _ = 16 * (1 + C_mv * 8 * Real.pi) * (Real.log T₀) ^ 3 *
              ∑ j ∈ Finset.range K, ((j : ℝ) + 1) ^ 5 * r ^ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 16 * (1 + C_mv * 8 * Real.pi) * (Real.log T₀) ^ 3 * ((2 : ℝ) ^ 21 * (Real.log T₀) ^ 6) :=
            mul_le_mul_of_nonneg_left (hgeom5.trans h1mr6) (by positivity)
        _ = (1 + C_mv * 8 * Real.pi) * (2 : ℝ) ^ 25 * (Real.log T₀) ^ 9 := by ring
        _ ≤ (1 + C_mv * 8 * Real.pi) * (2 : ℝ) ^ 25 * T₀ :=
            mul_le_mul_of_nonneg_left hlog9_le_T₀ (by positivity)
        _ = C_tail / 4 * T₀ := by dsimp only [C_tail]; ring
    linarith [hmono, hinit_L2, htail_sum]
  have hfinal_int := integral_inv_zeta_pow4_le_of_partial_sums hT₀_pos
    (by linarith [hσ_lo, show (0 : ℝ) < 1 / Real.log T₀ by positivity]) hN₀_pos hpart_L2
  unfold I_neg
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hmul := mul_le_mul_of_nonneg_left hfinal_int (by positivity : 0 ≤ 1 / T₀)
  have hsimp : 1 / T₀ * ((C_init + C_tail) * T₀) = C_init + C_tail := by field_simp [hT₀_pos.ne']
  linarith

/-- **Unified Right-Strip `I_neg p` Ceiling (`1/2 ≤ σ ≤ 3/4`, `1 ≤ p ≤ 2`):**
Combines `I_neg_two_right_near_one`, `I_neg_two_right_far_one`, and `x ^ p ≤ 1 + x ^ 2`
to bound `I_neg p σ T₀` uniformly across all `σ ∈ [1/2, 3/4]` and `p ∈ [1, 2]`. -/
theorem I_neg_rpow_right_strip_le :
    ∃ C_far T_far : ℝ, 0 < C_far ∧ Real.exp (Real.exp 1) < T_far ∧
      ∀ {T₀ σ p : ℝ}, T_far ≤ T₀ → RiemannHypothesis →
        1 / 2 ≤ σ → σ ≤ 3 / 4 → 1 ≤ p → p ≤ 2 →
        I_neg p σ T₀ ≤ 1 + max (Real.exp 6 * I_neg 2 (1 / 2) T₀) C_far := by
  obtain ⟨C_far, T_far, hC_far, hT_far, hfar⟩ := I_neg_two_right_far_one
  refine ⟨C_far, max T_far 12, hC_far, lt_of_lt_of_le hT_far (le_max_left _ _),
    fun {T₀ σ p} hT₀ hRH hσ_lo hσ_hi _hp1 hp2 => ?_⟩
  have hT_ge_far : T_far ≤ T₀ := le_trans (le_max_left _ _) hT₀
  have hT_ge_12 : 12 ≤ T₀ := le_trans (le_max_right _ _) hT₀
  have hT₀_pos : 0 < T₀ := by linarith
  have hI2 : I_neg 2 σ T₀ ≤ max (Real.exp 6 * I_neg 2 (1 / 2) T₀) C_far := by
    by_cases hnear : σ ≤ 1 / 2 + 1 / Real.log T₀
    · exact (I_neg_two_right_near_one hRH hT_ge_12 hσ_lo hnear).trans (le_max_left _ _)
    · exact (hfar hT_ge_far (not_le.mp hnear) hσ_hi).trans (le_max_right _ _)
  have hpt : ∀ u ∈ Set.Icc T₀ (2 * T₀),
      ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)) ≤
        1 + ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))) := by
    intro u _
    set x : ℝ := ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ)
    have hx_nn : 0 ≤ x := Real.rpow_nonneg (norm_nonneg _) _
    have hxp : ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)) = x ^ p := by
      simp only [x, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    have hx2 : ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))) = x ^ (2 : ℝ) := by
      simp only [x, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    rw [hxp, hx2]
    by_cases hx1 : x ≤ 1
    · have : x ^ p ≤ 1 := Real.rpow_le_one hx_nn hx1 (by linarith)
      linarith [Real.rpow_nonneg hx_nn (2 : ℝ)]
    · have : x ^ p ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hp2
      linarith
  have hcont : ∀ q : ℝ,
      ContinuousOn (fun u : ℝ => ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * q)))
        (Set.Icc T₀ (2 * T₀)) := by
    intro q u hu
    have hs : ((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith [hu.1]
    have hne : riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    have hline : Continuous (fun x : ℝ => ((1 / 2 + σ : ℝ) : ℂ) + (x : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ((((differentiableAt_riemannZeta hs).continuousAt.comp
      (f := fun x : ℝ => ((1 / 2 + σ : ℝ) : ℂ) + (x : ℂ) * Complex.I) hline.continuousAt).norm).rpow_const
      (Or.inl (norm_ne_zero_iff.mpr hne))).continuousWithinAt
  have hIp_le : I_neg p σ T₀ ≤ 1 + I_neg 2 σ T₀ := by
    unfold I_neg
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      ((hcont p).intervalIntegrable_of_Icc (by linarith))
      ((intervalIntegrable_const (μ := volume)).add ((hcont 2).intervalIntegrable_of_Icc (by linarith))) hpt
    rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
          ((hcont 2).intervalIntegrable_of_Icc (by linarith)),
        intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / T₀)
    have hT_canc : (1 / T₀) * (2 * T₀ - T₀) = 1 := by field_simp [hT₀_pos.ne']; ring
    linarith
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `I_neg_two_right_far_one` instantiates unconditionally. -/
example :
    ∃ C_far T_far : ℝ, 0 < C_far ∧ Real.exp (Real.exp 1) < T_far ∧
      ∀ {T₀ σ : ℝ}, T_far ≤ T₀ → 1 / 2 + 1 / Real.log T₀ < σ → σ ≤ 3 / 4 →
        I_neg 2 σ T₀ ≤ C_far :=
  I_neg_two_right_far_one

end HardGapBarrier1.SubharmonicDisk
