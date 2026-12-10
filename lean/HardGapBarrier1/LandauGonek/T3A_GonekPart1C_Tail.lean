/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_GonekPart1B_LargeSieve
import FormalMath.Zeta23.Chebyshev

/-!
# Track 3A — Landau–Gonek Part 1C: Dirichlet-Series Tail & Dyadic Prime Near-Sum

Proves unconditionally from `T3A_GonekPart1B_LargeSieve` (`large_sieve_primes_short_interval`)
and `Zeta23.Cheb.sum_vonMangoldt_le`:
1. Log-log helper inequalities for `x ≥ 3 / 2`.
2. `sum_vonMangoldt_rpow_le`: for `1 < c ≤ 3 / 2`, `∑' n, Λ n / n ^ c ≤ 50 / (c - 1)`.
3. `sum_prime_div_dist_near`: prime contribution to `∑_{n ∈ [⌊x/2⌋, ⌈2x⌉], 1 ≤ |x - n|} Λ(n) / |x - n|`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Real Finset

namespace HardGapBarrier1.LandauGonek

noncomputable section

/-! ## 1. Elementary Log & Log-Log Helpers -/

lemma log_log_three_mul_pos {x : ℝ} (hx : 1 ≤ x) : 0 < Real.log (Real.log (3 * x)) := by
  have h3x : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
  have hlog : (1 : ℝ) < Real.log (3 * x) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h3x
  exact Real.log_pos hlog

lemma log_log_three_mul_ge_const {x : ℝ} (hx : 3 / 2 ≤ x) :
    (1 / 3 : ℝ) ≤ Real.log (Real.log (3 * x)) := by
  have h1 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hcube : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hle : Real.exp (1 / 3 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := by
      rw [hcube]
      have he := Real.exp_one_lt_d9
      norm_num at he ⊢; linarith
    nlinarith [Real.exp_pos (1 / 3 : ℝ), sq_nonneg (Real.exp (1 / 3 : ℝ) - 3 / 2)]
  have h2 : Real.exp (3 / 2 : ℝ) ≤ 9 / 2 := by
    have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he3 : Real.exp 3 ≤ (9 / 2 : ℝ) ^ 2 := by
      have he := Real.exp_one_lt_d9
      have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [h3]; nlinarith [Real.exp_pos 1]
    nlinarith [Real.exp_pos (3 / 2 : ℝ), hsq, he3]
  have hlog3x : (3 / 2 : ℝ) ≤ Real.log (3 * x) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact h1.trans hlog3x

lemma log_two_mul_add_one_le {x : ℝ} (hx : 3 / 2 ≤ x) :
    Real.log (2 * x + 1) ≤ (8 / 5 : ℝ) * Real.log (2 * x) := by
  have h3 : (3 : ℝ) ≤ 2 * x := by linarith
  have h2x_pos : (0 : ℝ) < 2 * x := by linarith
  have h1 : 2 * x + 1 ≤ (2 * x) ^ (8 / 5 : ℝ) := by
    have hpow5 : (2 * x + 1) ^ 5 ≤ ((2 * x) ^ (8 / 5 : ℝ)) ^ 5 := by
      have hr : ((2 * x) ^ (8 / 5 : ℝ)) ^ 5 = (2 * x) ^ 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2x_pos.le]; norm_num
      rw [hr]
      have h13 : 2 * x + 1 ≤ (4 / 3 : ℝ) * (2 * x) := by linarith
      have h5 : (2 * x + 1) ^ 5 ≤ ((4 / 3 : ℝ) * (2 * x)) ^ 5 :=
        pow_le_pow_left₀ (by linarith) h13 5
      have h3p : (4 / 3 : ℝ) ^ 5 ≤ (2 * x) ^ 3 := by
        have : (3 : ℝ) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
        norm_num at this ⊢; linarith
      calc (2 * x + 1) ^ 5 ≤ (4 / 3 : ℝ) ^ 5 * (2 * x) ^ 5 := by rw [← mul_pow]; exact h5
        _ ≤ (2 * x) ^ 3 * (2 * x) ^ 5 := by gcongr
        _ = (2 * x) ^ 8 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow5
  have hlog := Real.log_le_log (by linarith) h1
  rwa [Real.log_rpow h2x_pos] at hlog

lemma harmonic_natLog_le {x : ℝ} (hx : 3 / 2 ≤ x) :
    (harmonic (Nat.log 2 (Nat.ceil (2 * x) + 2) + 1) : ℝ) ≤
      10 * Real.log (Real.log (3 * x)) := by
  set J : ℕ := Nat.log 2 (Nat.ceil (2 * x) + 2) + 1
  have hJpos : 1 ≤ J := by omega
  have hharm := harmonic_le_one_add_log hJpos
  have hJ_le : (J : ℝ) ≤ 6 * Real.log (3 * x) := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 (Nat.ceil (2 * x) + 2)) ≤ (Nat.ceil (2 * x) + 2 : ℕ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hceil : (Nat.ceil (2 * x) : ℝ) ≤ 2 * x + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_pow : (Nat.log 2 (Nat.ceil (2 * x) + 2) : ℝ) * Real.log 2 ≤ Real.log (2 * x + 3) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by push_cast at h2pow; linarith)
    have h2x3 : 2 * x + 3 ≤ (3 * x) ^ 2 := by nlinarith
    have hlog2x3 : Real.log (2 * x + 3) ≤ 2 * Real.log (3 * x) := by
      have h := Real.log_le_log (by linarith) h2x3
      rw [Real.log_pow] at h; push_cast at h; exact h
    have hlog3x_ge : (1 : ℝ) ≤ Real.log (3 * x) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have hnat_le : (Nat.log 2 (Nat.ceil (2 * x) + 2) : ℝ) ≤ 4 * Real.log (3 * x) := by nlinarith
    push_cast [J]; linarith
  have hll : (1 / 3 : ℝ) ≤ Real.log (Real.log (3 * x)) := log_log_three_mul_ge_const hx
  have hlogJ : Real.log (J : ℝ) ≤ Real.log 6 + Real.log (Real.log (3 * x)) := by
    have hlog3x_pos : 0 < Real.log (3 * x) := Real.log_pos (by linarith)
    calc Real.log (J : ℝ) ≤ Real.log (6 * Real.log (3 * x)) := Real.log_le_log (by positivity) hJ_le
      _ = Real.log 6 + Real.log (Real.log (3 * x)) := Real.log_mul (by norm_num) hlog3x_pos.ne'
  have hlog6 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  linarith

/-! ## 2. Dirichlet Series Tail `∑' Λ(n) / n^c ≤ 50 / (c - 1)` -/

lemma summable_vonMangoldt_div_rpow {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => Λ n / (n : ℝ) ^ c) := by
  have hL := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc)
  refine hL.norm.congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.norm_term_eq, ite_eq_right_iff.mpr (fun h => absurd h hn.ne'),
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.ofReal_re]

/-- Dyadic geometric-series bound on `-ζ'/ζ(c) = ∑' Λ(n) / n^c` for `1 < c ≤ 3 / 2`. -/
theorem sum_vonMangoldt_rpow_le {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    ∑' n : ℕ, Λ n / (n : ℝ) ^ c ≤ 50 / (c - 1) := by
  have hsum := summable_vonMangoldt_div_rpow hc1
  have hnn : ∀ n : ℕ, 0 ≤ Λ n / (n : ℝ) ^ c := fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) c)
  have hcheb : ∀ y : ℝ, 0 ≤ y → ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, Λ n ≤ 6 * y := by
    intro y hy
    have h1 := Zeta23.Cheb.sum_vonMangoldt_le hy
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    nlinarith
  have hpart : ∀ K : ℕ, ∑ n ∈ Finset.range (2 ^ K), Λ n / (n : ℝ) ^ c ≤ 50 / (c - 1) := by
    intro K
    have hblock : ∀ k : ℕ,
        ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), Λ n / (n : ℝ) ^ c ≤
          12 * ((2 : ℝ) ^ (-(c - 1))) ^ k := by
      intro k
      have h2kpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hle_sum : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), Λ n / (n : ℝ) ^ c ≤
          ((2 : ℝ) ^ k) ^ (-c) * ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), Λ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
        rw [Real.rpow_neg h2kpos.le, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_pos_of_pos h2kpos c) (Real.rpow_le_rpow h2kpos.le hn1 (by linarith))
      have hsub : Finset.Ico (2 ^ k) (2 ^ (k + 1)) ⊆ Finset.Ioc 0 ⌊((2 : ℝ) ^ (k + 1))⌋₊ := by
        intro n hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
        rw [Finset.mem_Ioc]
        have hpos : 0 < 2 ^ k := by positivity
        have hfl : ⌊((2 : ℝ) ^ (k + 1))⌋₊ = 2 ^ (k + 1) := by
          have : ((2 : ℝ) ^ (k + 1)) = ((2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; rfl
          rw [this, Nat.floor_natCast]
        omega
      have hpsi : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), Λ n ≤ 6 * (2 : ℝ) ^ (k + 1) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          ArithmeticFunction.vonMangoldt_nonneg).trans (hcheb _ (by positivity))
      have hpow_eq : ((2 : ℝ) ^ k) ^ (-c) * (6 * (2 : ℝ) ^ (k + 1)) =
          12 * ((2 : ℝ) ^ (-(c - 1))) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_natCast ((2 : ℝ) ^ (-(c - 1))) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h21 : (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ ((k : ℕ) : ℝ) := by
          push_cast; rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
        rw [h21]
        have hmul : (2 : ℝ) ^ ((k : ℝ) * (-c)) * (2 : ℝ) ^ (k : ℝ) =
            (2 : ℝ) ^ (-(c - 1) * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        calc (2 : ℝ) ^ ((k : ℝ) * (-c)) * (6 * (2 * (2 : ℝ) ^ (k : ℝ)))
            = 12 * ((2 : ℝ) ^ ((k : ℝ) * (-c)) * (2 : ℝ) ^ (k : ℝ)) := by ring
          _ = 12 * (2 : ℝ) ^ (-(c - 1) * (k : ℝ)) := by rw [hmul]
      calc ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), Λ n / (n : ℝ) ^ c
          ≤ ((2 : ℝ) ^ k) ^ (-c) * (6 * (2 : ℝ) ^ (k + 1)) :=
            hle_sum.trans (mul_le_mul_of_nonneg_left hpsi (Real.rpow_nonneg h2kpos.le _))
        _ = 12 * ((2 : ℝ) ^ (-(c - 1))) ^ k := hpow_eq
    have htel : ∑ n ∈ Finset.range (2 ^ K), Λ n / (n : ℝ) ^ c =
        ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), Λ n / (n : ℝ) ^ c := by
      induction K with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hsplit : Finset.range (2 ^ (m + 1)) =
            Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
          ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hdisj : Disjoint (Finset.range (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) := by
          rw [Finset.disjoint_left]
          intro n hn1 hn2; rw [Finset.mem_range] at hn1; rw [Finset.mem_Ico] at hn2; omega
        rw [hsplit, Finset.sum_union hdisj]
    rw [htel]
    set r : ℝ := (2 : ℝ) ^ (-(c - 1))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hr_lt : r < 1 := by
      rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have h1sub : (1 / 4 : ℝ) * (c - 1) ≤ 1 - r := by
      set u : ℝ := (c - 1) * Real.log 2
      have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 := by nlinarith
      have hr_exp : r = Real.exp (-u) := by
        dsimp only [r]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; simp only [u]; ring
      have hinv : Real.exp (-u) ≤ 1 / (1 + u) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
      have hdiff : u / 2 ≤ 1 - Real.exp (-u) := by
        have h1 : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp; ring
        have h2 : u / 2 ≤ u / (1 + u) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
        linarith
      rw [hr_exp]; nlinarith
    have hc_ne : c - 1 ≠ 0 := by linarith
    calc ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), Λ n / (n : ℝ) ^ c
        ≤ ∑ k ∈ Finset.range K, 12 * r ^ k := Finset.sum_le_sum fun k _ => hblock k
      _ = 12 * ∑ k ∈ Finset.range K, r ^ k := by rw [← Finset.mul_sum]
      _ = 12 * ((1 - r ^ K) / (1 - r)) := by
            rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      _ ≤ 12 * (1 / (1 - r)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le K]) (by linarith)
      _ ≤ 12 * (1 / ((1 / 4 : ℝ) * (c - 1))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact one_div_le_one_div_of_le (by positivity) h1sub
      _ = 48 / (c - 1) := by field_simp [hc_ne]; ring
      _ ≤ 50 / (c - 1) := div_le_div_of_nonneg_right (by norm_num) (by linarith)
  refine hsum.tsum_le_of_sum_range_le fun N => ?_
  calc ∑ n ∈ Finset.range N, Λ n / (n : ℝ) ^ c
      ≤ ∑ n ∈ Finset.range (2 ^ N), Λ n / (n : ℝ) ^ c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.lt_two_pow_self.le))
          fun n _ _ => hnn n
    _ ≤ 50 / (c - 1) := hpart N

/-! ## 3. Dyadic Near-Distance Prime Sum -/

/-- Prime contribution to the near-distance sum via dyadic shells + `large_sieve_primes_short_interval`. -/
theorem sum_prime_div_dist_near {x : ℝ} (hx : 3 / 2 ≤ x) :
    ∑ n ∈ (Finset.Icc (Nat.floor (x / 2)) (Nat.ceil (2 * x))).filter
        (fun n : ℕ => Nat.Prime n ∧ (1 : ℝ) ≤ |x - (n : ℝ)|),
      Λ n / |x - (n : ℝ)| ≤ 7000 * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
  have hxpos : 0 < x := by linarith
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hll_ge : (1 / 3 : ℝ) ≤ Real.log (Real.log (3 * x)) := log_log_three_mul_ge_const hx
  set S : Finset ℕ := (Finset.Icc (Nat.floor (x / 2)) (Nat.ceil (2 * x))).filter
    (fun n : ℕ => Nat.Prime n ∧ (1 : ℝ) ≤ |x - (n : ℝ)|)
  set J : ℕ := Nat.log 2 (Nat.ceil (2 * x) + 2) + 1
  have hmaps : ∀ n ∈ S, Nat.log 2 (Nat.floor |x - (n : ℝ)|) ∈ Finset.range (J + 1) := by
    intro n hn
    rw [Finset.mem_range]
    obtain ⟨hnI, _, _⟩ := Finset.mem_filter.mp hn
    have hn_le : (n : ℝ) ≤ (Nat.ceil (2 * x) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).2
    have habs : |x - (n : ℝ)| ≤ (Nat.ceil (2 * x) : ℝ) + 1 := by
      rw [abs_le]
      have hxle : x ≤ (Nat.ceil (2 * x) : ℝ) := le_trans (by linarith) (Nat.le_ceil (2 * x))
      constructor <;> linarith
    have hfl : Nat.floor |x - (n : ℝ)| ≤ Nat.ceil (2 * x) + 2 := by
      have : (Nat.floor |x - (n : ℝ)| : ℝ) ≤ ((Nat.ceil (2 * x) + 2 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.floor_le (abs_nonneg (x - (n : ℝ)))]
      exact_mod_cast this
    have hlogle := Nat.log_mono_right (b := 2) hfl
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hshell0 : ∑ n ∈ S.filter (fun n : ℕ => Nat.log 2 (Nat.floor |x - (n : ℝ)|) = 0),
      Λ n / |x - (n : ℝ)| ≤ 8 * Real.log (2 * x) := by
    set F0 : Finset ℕ := S.filter (fun n : ℕ => Nat.log 2 (Nat.floor |x - (n : ℝ)|) = 0)
    have hF0_sub : F0 ⊆ Finset.Icc (Nat.floor x - 2) (Nat.floor x + 2) := by
      intro n hn
      obtain ⟨hnS, hj0⟩ := Finset.mem_filter.mp hn
      have hfl_lt2 : Nat.floor |x - (n : ℝ)| < 2 := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.floor |x - (n : ℝ)|)
        rw [hj0] at this; simpa using this
      have habs_lt2 : |x - (n : ℝ)| < 2 := by
        have hfl1 : (Nat.floor |x - (n : ℝ)| : ℝ) ≤ 1 := by
          exact_mod_cast (show Nat.floor |x - (n : ℝ)| ≤ 1 by omega)
        linarith [Nat.lt_floor_add_one |x - (n : ℝ)|]
      rw [abs_lt] at habs_lt2
      rw [Finset.mem_Icc]
      have hfx1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hxpos.le
      have hfx2 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
      constructor
      · by_cases hfx : 2 ≤ Nat.floor x
        · have : ((Nat.floor x - 2 : ℕ) : ℝ) < (n : ℝ) := by
            rw [Nat.cast_sub hfx]; push_cast; linarith
          exact_mod_cast this.le
        · omega
      · have : (n : ℝ) < ((Nat.floor x + 3 : ℕ) : ℝ) := by push_cast; linarith
        have hlt : n < Nat.floor x + 3 := by exact_mod_cast this
        omega
    have hcard0 : F0.card ≤ 5 := (Finset.card_le_card hF0_sub).trans (by simp; omega)
    have hterm : ∀ n ∈ F0, Λ n / |x - (n : ℝ)| ≤ Real.log (2 * x + 1) := by
      intro n hn
      obtain ⟨hnI, _, hge1⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      have hnle : (n : ℝ) ≤ 2 * x + 1 := by
        have h1 : (n : ℝ) ≤ (Nat.ceil (2 * x) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).2
        linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * x)]
      have hΛ : Λ n ≤ Real.log (2 * x + 1) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · simp; exact Real.log_nonneg (by linarith)
        · exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) hnle)
      exact (div_le_self ArithmeticFunction.vonMangoldt_nonneg hge1).trans hΛ
    calc ∑ n ∈ F0, Λ n / |x - (n : ℝ)|
        ≤ (F0.card : ℝ) * Real.log (2 * x + 1) := by
          calc ∑ n ∈ F0, Λ n / |x - (n : ℝ)| ≤ ∑ _ ∈ F0, Real.log (2 * x + 1) :=
                Finset.sum_le_sum hterm
            _ = _ := by simp
      _ ≤ 5 * ((8 / 5 : ℝ) * Real.log (2 * x)) := by
            have : (F0.card : ℝ) ≤ 5 := by exact_mod_cast hcard0
            exact mul_le_mul this (log_two_mul_add_one_le hx) (Real.log_nonneg (by linarith)) (by norm_num)
      _ = 8 * Real.log (2 * x) := by ring
  have hshell_ge1 : ∀ j ∈ Finset.Icc 1 J,
      ∑ n ∈ S.filter (fun n : ℕ => Nat.log 2 (Nat.floor |x - (n : ℝ)|) = j),
        Λ n / |x - (n : ℝ)| ≤ 620 * Real.log (2 * x) / (j : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    set Fj : Finset ℕ := S.filter (fun n : ℕ => Nat.log 2 (Nat.floor |x - (n : ℝ)|) = j)
    set L : ℕ := 2 ^ j + 1
    have hL2 : 2 ≤ L := by
      have : 2 ≤ 2 ^ j := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hj1)
      omega
    set Mr : ℕ := Nat.floor (x + (2 : ℝ) ^ j)
    set Ml : ℕ := Nat.floor (max 0 (x - (2 : ℝ) ^ (j + 1)))
    have hFj_sub : Fj ⊆ ((Finset.Ico Mr (Mr + L)).filter Nat.Prime) ∪
        ((Finset.Ico Ml (Ml + L)).filter Nat.Prime) := by
      intro n hn
      obtain ⟨hnS, hlogj⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, hnp, hge1⟩ := Finset.mem_filter.mp hnS
      have hfl_pos : Nat.floor |x - (n : ℝ)| ≠ 0 := (Nat.floor_pos.mpr hge1).ne'
      have habs_lo : (2 : ℝ) ^ j ≤ |x - (n : ℝ)| := by
        have h1 : ((2 ^ j : ℕ) : ℝ) ≤ (Nat.floor |x - (n : ℝ)| : ℝ) := by
          exact_mod_cast (hlogj ▸ Nat.pow_log_le_self 2 hfl_pos)
        push_cast at h1; exact h1.trans (Nat.floor_le (abs_nonneg _))
      have habs_hi : |x - (n : ℝ)| < (2 : ℝ) ^ (j + 1) := by
        have hhi_fl : Nat.floor |x - (n : ℝ)| < 2 ^ (j + 1) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.floor |x - (n : ℝ)|)
          rwa [hlogj] at this
        have h1 : (Nat.floor |x - (n : ℝ)| : ℝ) + 1 ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
          exact_mod_cast hhi_fl
        push_cast at h1; linarith [Nat.lt_floor_add_one |x - (n : ℝ)|]
      rcases le_or_gt x (n : ℝ) with hxn | hnx
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)] at habs_lo habs_hi
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hnp⟩)
        · exact Nat.floor_le_of_le (by linarith)
        · have hMr : x + (2 : ℝ) ^ j < (Mr : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j + (2 : ℝ) ^ j := by rw [pow_succ]; ring
          have hn_lt : (n : ℝ) < ((Mr + L : ℕ) : ℝ) := by push_cast [L]; linarith
          exact_mod_cast hn_lt
      · rw [abs_of_pos (by linarith)] at habs_lo habs_hi
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hnp⟩)
        · exact Nat.floor_le_of_le (max_le (Nat.cast_nonneg n) (by linarith))
        · have hMl : x - (2 : ℝ) ^ (j + 1) < (Ml : ℝ) + 1 :=
            lt_of_le_of_lt (le_max_right _ _) (Nat.lt_floor_add_one _)
          have h2 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j + (2 : ℝ) ^ j := by rw [pow_succ]; ring
          have hn_lt : (n : ℝ) < ((Ml + L : ℕ) : ℝ) := by push_cast [L]; linarith
          exact_mod_cast hn_lt
    have hcard_j : (Fj.card : ℝ) ≤ 128 * (L : ℝ) / Real.log (L : ℝ) := by
      have h1 : Fj.card ≤ ((Finset.Ico Mr (Mr + L)).filter Nat.Prime).card +
          ((Finset.Ico Ml (Ml + L)).filter Nat.Prime).card :=
        (Finset.card_le_card hFj_sub).trans (Finset.card_union_le _ _)
      have h1R : (Fj.card : ℝ) ≤ (((Finset.Ico Mr (Mr + L)).filter Nat.Prime).card : ℝ) +
          (((Finset.Ico Ml (Ml + L)).filter Nat.Prime).card : ℝ) := by exact_mod_cast h1
      have hls1 := large_sieve_primes_short_interval Mr L hL2
      have hls2 := large_sieve_primes_short_interval Ml L hL2
      calc (Fj.card : ℝ)
          ≤ 64 * (L : ℝ) / Real.log (L : ℝ) + 64 * (L : ℝ) / Real.log (L : ℝ) := by linarith
        _ = 128 * (L : ℝ) / Real.log (L : ℝ) := by ring
    have hterm_j : ∀ n ∈ Fj, Λ n / |x - (n : ℝ)| ≤ (8 / 5 : ℝ) * Real.log (2 * x) / (2 : ℝ) ^ j := by
      intro n hn
      obtain ⟨hnS, hlogj⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnI, _, hge1⟩ := Finset.mem_filter.mp hnS
      have hfl_pos : Nat.floor |x - (n : ℝ)| ≠ 0 := (Nat.floor_pos.mpr hge1).ne'
      have habs_lo : (2 : ℝ) ^ j ≤ |x - (n : ℝ)| := by
        have h1 : ((2 ^ j : ℕ) : ℝ) ≤ (Nat.floor |x - (n : ℝ)| : ℝ) := by
          exact_mod_cast (hlogj ▸ Nat.pow_log_le_self 2 hfl_pos)
        push_cast at h1; exact h1.trans (Nat.floor_le (abs_nonneg _))
      have hnle : (n : ℝ) ≤ 2 * x + 1 := by
        have h1 : (n : ℝ) ≤ (Nat.ceil (2 * x) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).2
        linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * x)]
      have hΛ : Λ n ≤ (8 / 5 : ℝ) * Real.log (2 * x) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · simp; positivity
        · exact (ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by positivity) hnle)).trans (log_two_mul_add_one_le hx)
      exact div_le_div₀ (by positivity) hΛ (by positivity) habs_lo
    have hL_le : (L : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ j := by
      have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast (le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hj1))
      push_cast [L]; linarith
    have hlogL_ge : (1 / 2 : ℝ) * (j : ℝ) ≤ Real.log (L : ℝ) := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2j_le : (2 : ℝ) ^ j ≤ (L : ℝ) := by push_cast [L]; linarith
      calc (1 / 2 : ℝ) * (j : ℝ) ≤ (j : ℝ) * Real.log 2 := by nlinarith
        _ = Real.log ((2 : ℝ) ^ j) := by rw [Real.log_pow]
        _ ≤ Real.log (L : ℝ) := Real.log_le_log (by positivity) h2j_le
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    calc ∑ n ∈ Fj, Λ n / |x - (n : ℝ)|
        ≤ (Fj.card : ℝ) * ((8 / 5 : ℝ) * Real.log (2 * x) / (2 : ℝ) ^ j) := by
          calc ∑ n ∈ Fj, Λ n / |x - (n : ℝ)|
              ≤ ∑ _ ∈ Fj, ((8 / 5 : ℝ) * Real.log (2 * x) / (2 : ℝ) ^ j) :=
                Finset.sum_le_sum hterm_j
            _ = _ := by simp
      _ ≤ (128 * (L : ℝ) / Real.log (L : ℝ)) * ((8 / 5 : ℝ) * Real.log (2 * x) / (2 : ℝ) ^ j) := by
            gcongr
      _ ≤ (128 * ((3 / 2 : ℝ) * (2 : ℝ) ^ j) / ((1 / 2 : ℝ) * (j : ℝ))) *
            ((8 / 5 : ℝ) * Real.log (2 * x) / (2 : ℝ) ^ j) := by
            gcongr
      _ = (3072 / 5 : ℝ) * Real.log (2 * x) / (j : ℝ) := by
            have h2jne : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [h2jne, hjpos.ne']; ring
      _ ≤ 620 * Real.log (2 * x) / (j : ℝ) := by gcongr; norm_num
  have hsplit : Finset.range (J + 1) = insert 0 (Finset.Icc 1 J) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hge1_sum : ∑ j ∈ Finset.Icc 1 J,
      ∑ n ∈ S.filter (fun n : ℕ => Nat.log 2 (Nat.floor |x - (n : ℝ)|) = j),
        Λ n / |x - (n : ℝ)| ≤ 620 * Real.log (2 * x) * (harmonic J : ℝ) := by
    calc ∑ j ∈ Finset.Icc 1 J,
          ∑ n ∈ S.filter (fun n : ℕ => Nat.log 2 (Nat.floor |x - (n : ℝ)|) = j),
            Λ n / |x - (n : ℝ)|
        ≤ ∑ j ∈ Finset.Icc 1 J, 620 * Real.log (2 * x) / (j : ℝ) := Finset.sum_le_sum hshell_ge1
      _ = 620 * Real.log (2 * x) * ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 620 * Real.log (2 * x) * (harmonic J : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast
          congr 1; exact Finset.sum_congr rfl fun j _ => by simp [one_div]
  have hharmJ := harmonic_natLog_le hx
  calc (∑ n ∈ S.filter (fun n : ℕ => Nat.log 2 (Nat.floor |x - (n : ℝ)|) = 0), Λ n / |x - (n : ℝ)|) +
        (∑ j ∈ Finset.Icc 1 J,
          ∑ n ∈ S.filter (fun n : ℕ => Nat.log 2 (Nat.floor |x - (n : ℝ)|) = j),
            Λ n / |x - (n : ℝ)|)
      ≤ 8 * Real.log (2 * x) + 620 * Real.log (2 * x) * (harmonic J : ℝ) :=
        add_le_add hshell0 hge1_sum
    _ ≤ 24 * Real.log (2 * x) * Real.log (Real.log (3 * x)) +
          620 * Real.log (2 * x) * (10 * Real.log (Real.log (3 * x))) := by
        have h1 : 8 * Real.log (2 * x) ≤ 24 * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by
          nlinarith [hll_ge, hlog2x_pos]
        have h2 : 620 * Real.log (2 * x) * (harmonic J : ℝ) ≤
            620 * Real.log (2 * x) * (10 * Real.log (Real.log (3 * x))) :=
          mul_le_mul_of_nonneg_left hharmJ (by positivity)
        linarith
    _ ≤ 7000 * Real.log (2 * x) * Real.log (Real.log (3 * x)) := by nlinarith [hlog2x_pos, hll_ge]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_vonMangoldt_rpow_le` at `c = 5 / 4` and `sum_prime_div_dist_near`
at `x = 2`. -/
example :
    (∑' n : ℕ, Λ n / (n : ℝ) ^ (5 / 4 : ℝ)) ≤ 50 / (5 / 4 - 1 : ℝ) ∧
    (∑ n ∈ (Finset.Icc (Nat.floor ((2 : ℝ) / 2)) (Nat.ceil (2 * (2 : ℝ)))).filter
        (fun n : ℕ => Nat.Prime n ∧ (1 : ℝ) ≤ |(2 : ℝ) - (n : ℝ)|),
      Λ n / |(2 : ℝ) - (n : ℝ)|) ≤ 7000 * Real.log (2 * 2) * Real.log (Real.log (3 * 2)) :=
  ⟨sum_vonMangoldt_rpow_le (by norm_num) (by norm_num),
   sum_prime_div_dist_near (by norm_num)⟩

end HardGapBarrier1.LandauGonek
