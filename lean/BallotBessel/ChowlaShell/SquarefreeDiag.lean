/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.HaarAbelBridge
import BallotBessel.ShellBase.P3A_KernelAndMoebius
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squarefree Summatory Asymptotic `∑_{n ≤ N} μ(n)² = (6 / π²) N + O(√N)` (`SquarefreeDiag`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional):
1. `tsum_moebius_div_sq`: `∑' d : ℕ, (μ d : ℝ) / d² = 6 / π²`.
2. `moebius_sq_eq_sum_sq_dvd`: `μ(n)² = ∑_{d² ∣ n} μ(d)`.
3. `tsum_inv_sq_tail_le`: `∑_{d > K} 1 / d² ≤ 2 / (K + 1)`.
4. `sum_moebius_sq_asymptotic`: `|∑_{n ∈ Icc 1 N} μ(n)² - (6 / π²) * N| ≤ 4 * √N`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open BallotBessel.ShellBase

noncomputable section

/-! ## Part 1: `∑ μ(d) / d² = 6 / π²` & `∑_{n ≤ N} μ(n)² = (6 / π²) N + O(√N)` -/

/-- Exact real reciprocal zeta series at `s = 2`: `∑' d : ℕ, (μ d : ℝ) / d² = 6 / π²`. -/
theorem tsum_moebius_div_sq :
    (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have hhs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hinv := inv_riemannZeta_eq_tsum_moebius hhs
  rw [riemannZeta_two] at hinv
  have hlhs : ((Real.pi : ℂ) ^ 2 / 6)⁻¹ = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [inv_div]
  have hterm : ∀ d : ℕ, ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(2 : ℂ))).re =
      (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := fun d => by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · have hcp : (d : ℂ) ^ (-(2 : ℂ)) = (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        push_cast; simp [one_div]
      rw [hcp]
      have hmul : (ArithmeticFunction.moebius d : ℂ) * ((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) =
          (((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hmul, Complex.ofReal_re]
  have hre := congrArg Complex.re hinv
  rw [hlhs, Complex.ofReal_re, Complex.re_tsum (summable_moebius_cpow hhs)] at hre
  simpa only [hterm] using hre.symm

/-- Elementary identity: `μ(n)² = ∑_{d ∈ Icc 1 n, d² ∣ n} μ(d)` for every `n ≥ 1`. -/
lemma moebius_sq_eq_sum_sq_dvd {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.moebius n : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 n, if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  -- Let `b` be the largest square root divisor: `b = ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)`
  set b : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hb_pos : 0 < b := Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hfac_b : ∀ p : ℕ, b.factorization p = n.factorization p / 2 := fun p => by
    dsimp only [b]
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    have hsum_app : ∀ (s : Finset ℕ) (g : ℕ → ℕ →₀ ℕ), (∑ x ∈ s, g x) p = ∑ x ∈ s, g x p := fun s g => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [hsum_app]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ n.primeFactors
    · have hite : ∀ q ∈ n.primeFactors, (n.factorization q / 2) * q.factorization p =
          if q = p then n.factorization p / 2 else 0 := fun q hq => by
        by_cases hqp : q = p
        · subst hqp; simp only [↓reduceIte, (Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
        · simp only [hqp, ↓reduceIte, (Nat.prime_of_mem_primeFactors hq).factorization,
            Finsupp.single_eq_of_ne (Ne.symm hqp), mul_zero]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' n.primeFactors p]; simp [hp]
    · have h0 : n.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_contra hnot; push Not at hnot
        exact hp (Nat.mem_primeFactors.mpr ⟨hnot.1, hnot.2.1, hnot.2.2⟩)
      rw [h0, Nat.zero_div]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne (Ne.symm hqp), mul_zero]
  have hdvd_iff : ∀ d : ℕ, 1 ≤ d → (d ^ 2 ∣ n ↔ d ∣ b) := fun d hd => by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) (by omega),
      ← Nat.factorization_le_iff_dvd (by omega) hb_pos.ne']
    simp only [Finsupp.le_def, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hfac_b]
    constructor
    · intro h p; have hp := h p; omega
    · intro h p; have hp := h p; omega
  have hset : (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n) = b.divisors := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd2⟩; exact ⟨(hdvd_iff d hd1).mp hd2, hb_pos.ne'⟩
    · rintro ⟨hdb, _⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdb hb_pos
      have hd2 : d ^ 2 ∣ n := (hdvd_iff d hd1).mpr hdb
      have hd_le : d ≤ n := (Nat.le_self_pow (by norm_num : 2 ≠ 0) d).trans (Nat.le_of_dvd (by omega) hd2)
      exact ⟨⟨hd1, hd_le⟩, hd2⟩
  rw [← Finset.sum_filter, hset]
  have hsum_z : ∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℤ) = if b = 1 then 1 else 0 := by
    have h1 := ArithmeticFunction.moebius_mul_coe_zeta
    have h2 := congrArg (fun f : ArithmeticFunction ℤ => f b) h1
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h2
    have hrew : ∑ x ∈ b.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 *
          ((if x.2 = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) = ∑ d ∈ b.divisors, ArithmeticFunction.moebius d := by
      rw [Nat.sum_divisorsAntidiagonal (fun d e => ArithmeticFunction.moebius d * ((if e = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hne : b / d ≠ 0 := by
        have hdd := Nat.dvd_of_mem_divisors hd
        have hd_le := Nat.le_of_dvd hb_pos hdd
        exact Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_dvd_of_pos hdd hb_pos).ne', hd_le⟩
      simp [hne]
    rw [hrew] at h2; exact h2
  have hsum_r : ∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ) = if b = 1 then 1 else 0 := by
    have := congrArg (Int.cast (R := ℝ)) hsum_z
    push_cast at this; simpa using this
  rw [hsum_r]
  have hsqf_iff : Squarefree n ↔ b = 1 := by
    rw [Nat.squarefree_iff_factorization_le_one (by omega)]
    constructor
    · intro hle
      exact Nat.eq_of_factorization_eq hb_pos.ne' one_ne_zero fun p => by
        rw [hfac_b p, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]; have := hle p; omega
    · intro hb1 p; have := hfac_b p; rw [hb1, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply] at this; omega
  by_cases hsq : Squarefree n
  · simp only [hsqf_iff.mp hsq, ↓reduceIte, ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  · simp only [mt hsqf_iff.mpr hsq, ↓reduceIte, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num

/-- Tail of `∑ 1 / d²` beyond `K`: `∑' d, (if K < d then 1 / d² else 0) ≤ 2 / max K 1` (for `K ≥ 1`, `≤ 2 / K`). -/
lemma tsum_inv_sq_tail_le (K : ℕ) :
    (∑' d : ℕ, if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) ≤ 2 / ((K : ℝ) + 1) := by
  have hsumm : Summable (fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 2) := by
    simp only [one_div]; exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have hsumm_ind : Summable (fun d : ℕ => if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs; exact le_rfl; positivity) hsumm
  -- Compare with telescoping sum `∑_{d = K+1}^∞ 2 / (d * (d + 1)) = 2 / (K + 1)`
  have htele : ∀ M : ℕ, ∑ d ∈ Finset.Icc (K + 1) (K + M), (1 : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) =
      1 / ((K : ℝ) + 1) - 1 / (((K + M : ℕ) : ℝ) + 1) := by
    intro M; induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc (K + 1) (K + (m + 1)) = insert (K + m + 1) (Finset.Icc (K + 1) (K + m)) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      have h1 : (0 : ℝ) < ((K + m : ℕ) : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < ((K + (m + 1) : ℕ) : ℝ) + 1 := by positivity
      push_cast; field_simp; ring
  refine Real.tsum_le_of_sum_range_le (fun d => by split_ifs <;> positivity) fun N => ?_
  have hsub : (Finset.range N).filter (fun d => K < d) ⊆ Finset.Icc (K + 1) (K + N) := fun d hd => by
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
    have h2 := (Finset.mem_filter.mp hd).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_filter]
  calc ∑ d ∈ (Finset.range N).filter (fun d => K < d), (1 : ℝ) / (d : ℝ) ^ 2
      ≤ ∑ d ∈ Finset.Icc (K + 1) (K + N), (1 : ℝ) / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ d ∈ Finset.Icc (K + 1) (K + N), 2 * ((1 : ℝ) / ((d : ℝ) * ((d : ℝ) + 1))) :=
        Finset.sum_le_sum fun d hd => by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by have := (Finset.mem_Icc.mp hd).1; omega)
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
    _ = 2 * (1 / ((K : ℝ) + 1) - 1 / (((K + N : ℕ) : ℝ) + 1)) := by rw [← Finset.mul_sum, htele N]
    _ ≤ 2 / ((K : ℝ) + 1) := by
        have : 0 ≤ 1 / (((K + N : ℕ) : ℝ) + 1) := by positivity
        linarith [show 2 * (1 / ((K : ℝ) + 1)) = 2 / ((K : ℝ) + 1) by ring]

/-- **Squarefree Summatory Asymptotic (`sum_moebius_sq_asymptotic`):**
For every `N : ℕ`, `|∑_{n ∈ Icc 1 N} μ(n)² - (6 / π²) * N| ≤ 4 * √N`. -/
theorem sum_moebius_sq_asymptotic (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) ^ 2 - (6 / Real.pi ^ 2) * (N : ℝ)| ≤
      4 * Real.sqrt (N : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  set K : ℕ := Nat.sqrt N
  have hK_le : (K : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_pow, sq]
    exact_mod_cast Nat.sqrt_le N
  have hK1_gt : Real.sqrt (N : ℝ) < (K : ℝ) + 1 := by
    have hlt : N < (K + 1) * (K + 1) := Nat.lt_succ_sqrt N
    have hr : (N : ℝ) < ((K : ℝ) + 1) ^ 2 := by exact_mod_cast (by simpa [sq] using hlt)
    exact (Real.sqrt_lt' (by positivity)).mpr hr
  -- Swap `∑_{n=1}^N μ(n)² = ∑_{d=1}^K μ(d) * ⌊N / d²⌋`
  have hswap : ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 K,
          if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [moebius_sq_eq_sum_sq_dvd (Finset.mem_Icc.mp hn).1]
      have hn_le_N : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hK_le_N : K ≤ N := Nat.sqrt_le_self N
      have hsub_n : ∑ d ∈ Finset.Icc 1 n, (if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) =
          ∑ d ∈ Finset.Icc 1 N, (if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hn_le_N) fun d hd hnot => ?_
        rw [Finset.mem_Icc] at hd hnot
        have hd_gt : n < d := by omega
        have hndvd : ¬ (d ^ 2 ∣ n) := fun hdvd => by
          have h1' := Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hdvd
          have h2' := Nat.le_self_pow (by norm_num : 2 ≠ 0) d
          omega
        simp [hndvd]
      have hsub_K : ∑ d ∈ Finset.Icc 1 K, (if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) =
          ∑ d ∈ Finset.Icc 1 N, (if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hK_le_N) fun d hd hnot => ?_
        rw [Finset.mem_Icc] at hd hnot
        have hd_gt : K < d := by omega
        have hgtN : N < d ^ 2 := by
          have h1' : (K + 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h2' := Nat.lt_succ_sqrt N
          nlinarith
        have hndvd : ¬ (d ^ 2 ∣ n) := fun hdvd => by
          have := Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hdvd; omega
        simp [hndvd]
      rw [hsub_n, hsub_K]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd2_pos : 0 < d ^ 2 := pow_pos (by omega) 2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    -- Cardinality of `{n ∈ Icc 1 N | d² ∣ n}` is `N / d²`
    have hcard : ((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n)).card = N / d ^ 2 := by
      have himg : (Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n) =
          (Finset.Icc 1 (N / d ^ 2)).image (fun q => d ^ 2 * q) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hn1, hnN⟩, ⟨q, rfl⟩⟩
          refine ⟨q, ⟨?_, ?_⟩, rfl⟩
          · by_contra h0; push Not at h0; have hq0 : q = 0 := by omega
            subst hq0; simp at hn1
          · exact (Nat.le_div_iff_mul_le hd2_pos).mpr (by rw [mul_comm]; exact hnN)
        · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
          refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right _ _⟩
          have := (Nat.le_div_iff_mul_le hd2_pos).mp hqle; rw [mul_comm] at this; exact this
      rw [himg, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hd2_pos h),
        Nat.card_Icc]
      exact Nat.add_sub_cancel _ 1
    exact_mod_cast hcard
  -- Compare `∑_{d=1}^K μ(d) (N / d²)` with `N * ∑_{d=1}^K μ(d) / d²` (error `≤ K ≤ √N`)
  have hfl_err : |∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) -
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2| ≤ Real.sqrt (N : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 K, _| ≤ ∑ d ∈ Finset.Icc 1 K, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 K, (1 : ℝ) := Finset.sum_le_sum fun d hd => by
          have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by
            have : 1 ≤ d := (Finset.mem_Icc.mp hd).1; positivity
          have hrew : (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) -
              (N : ℝ) * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) =
              (ArithmeticFunction.moebius d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2) := by ring
          rw [hrew, abs_mul]
          have hfrac : |((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
            have h1 : ((N / d ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
              rw [le_div_iff₀ hd2_pos]; exact_mod_cast Nat.div_mul_le_self N (d ^ 2)
            have h2 : (N : ℝ) / (d : ℝ) ^ 2 - 1 < ((N / d ^ 2 : ℕ) : ℝ) := by
              rw [sub_lt_iff_lt_add, div_lt_iff₀ hd2_pos]
              have hlt : N < (N / d ^ 2 + 1) * d ^ 2 := by
                have := Nat.lt_mul_div_succ N (pow_pos (Finset.mem_Icc.mp hd).1 2); rwa [mul_comm] at this
              exact_mod_cast hlt
            rw [abs_le]; constructor <;> linarith
          nlinarith [abs_moebius_real_le_one d, abs_nonneg (ArithmeticFunction.moebius d : ℝ),
            abs_nonneg (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2)]
      _ = (K : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul, mul_one]
      _ ≤ Real.sqrt (N : ℝ) := hK_le
  -- Compare `∑_{d=1}^K μ(d)/d²` with `6 / π² = ∑' d, μ(d)/d²` (tail `≤ 2 / (K + 1) ≤ 2 / √N`)
  have htail_err : |(N : ℝ) * ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
      (6 / Real.pi ^ 2) * (N : ℝ)| ≤ 2 * Real.sqrt (N : ℝ) := by
    rw [← tsum_moebius_div_sq, mul_comm (∑' d : ℕ, _), ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    have hsumm : Summable (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) := by
      refine Summable.of_norm_bounded (g := fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 2)
        (by simp only [one_div]; exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)) fun d => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (a := (d : ℝ) ^ 2) (sq_nonneg (d : ℝ))]
      exact div_le_div_of_nonneg_right (abs_moebius_real_le_one d) (sq_nonneg _)
    have hsplit_tsum : (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) -
        ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
        ∑' d : ℕ, if K < d then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0 := by
      have h0 : (∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) =
          ∑ d ∈ Finset.range (K + 1), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := by
        have hrg : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
          ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrg, Finset.sum_insert (by simp)]; simp
      rw [h0]
      have hsum_add : (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) =
          (∑ d ∈ Finset.range (K + 1), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) +
          ∑' d : ℕ, if K < d then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0 := by
        have h1 : (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) =
            fun d => (if d < K + 1 then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0) +
              (if K < d then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0) := by
          ext d; by_cases hd : d < K + 1
          · have hnot : ¬(K < d) := by omega
            simp only [hd, hnot, ↓reduceIte, add_zero]
          · have hgt : K < d := by omega
            simp only [hd, hgt, ↓reduceIte, zero_add]
        have hs1 : Summable (fun d : ℕ => if d < K + 1 then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0) :=
          summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun d hd => by
            have hnd : ¬(d < K + 1) := by simpa using hd
            simp [hnd]
        have hs2 : Summable (fun d : ℕ => if K < d then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0) :=
          Summable.of_norm_bounded (g := fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 2)
            (by simp only [one_div]; exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)) fun d => by
            split_ifs
            · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (a := (d : ℝ) ^ 2) (sq_nonneg (d : ℝ))]
              exact div_le_div_of_nonneg_right (abs_moebius_real_le_one d) (sq_nonneg _)
            · rw [norm_zero]; positivity
        have hts1 : (∑' d : ℕ, if d < K + 1 then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0) =
            ∑ d ∈ Finset.range (K + 1), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := by
          rw [tsum_eq_sum (s := Finset.range (K + 1)) fun d hd => by
            have hnd : ¬(d < K + 1) := by simpa using hd
            simp [hnd]]
          refine Finset.sum_congr rfl fun d hd => by
            have hlt : d < K + 1 := Finset.mem_range.mp hd
            simp [hlt]
        calc (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
            = ∑' d : ℕ, ((if d < K + 1 then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0) +
                (if K < d then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0)) := by rw [h1]
          _ = (∑' d : ℕ, if d < K + 1 then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0) +
              (∑' d : ℕ, if K < d then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0) := hs1.tsum_add hs2
          _ = (∑ d ∈ Finset.range (K + 1), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) +
              (∑' d : ℕ, if K < d then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0) := by rw [hts1]
      linarith
    have hdiff_le : |∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2| ≤ 2 / ((K : ℝ) + 1) := by
      rw [abs_sub_comm, hsplit_tsum]
      have hinv2 : Summable (fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 2) := by
        simp only [one_div]; exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      have hs_tail : Summable (fun d : ℕ => if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) :=
        Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
          (fun d => by split_ifs; exact le_rfl; positivity) hinv2
      have hs_mu : Summable (fun d : ℕ => ‖if K < d then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => by
          split_ifs
          · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (a := (d : ℝ) ^ 2) (sq_nonneg (d : ℝ))]
            exact div_le_div_of_nonneg_right (abs_moebius_real_le_one d) (sq_nonneg _)
          · simp) hs_tail
      calc |∑' d : ℕ, if K < d then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0|
          ≤ ∑' d : ℕ, ‖if K < d then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 else 0‖ :=
            norm_tsum_le_tsum_norm hs_mu
        _ ≤ ∑' d : ℕ, if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0 :=
            hs_mu.tsum_le_tsum (fun d => by
              split_ifs
              · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (a := (d : ℝ) ^ 2) (sq_nonneg (d : ℝ))]
                exact div_le_div_of_nonneg_right (abs_moebius_real_le_one d) (sq_nonneg _)
              · simp) hs_tail
        _ ≤ 2 / ((K : ℝ) + 1) := tsum_inv_sq_tail_le K
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    calc (N : ℝ) * |_ - _| ≤ (N : ℝ) * (2 / ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hdiff_le hN_pos.le
      _ ≤ (N : ℝ) * (2 / Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hsq_pos hK1_gt.le) hN_pos.le
      _ = 2 * Real.sqrt (N : ℝ) := by
          field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hN_pos.le]
  rw [hswap]
  have htri := abs_add_le
    (∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) -
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
    ((N : ℝ) * ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
      (6 / Real.pi ^ 2) * (N : ℝ))
  have heq : (∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) -
        (N : ℝ) * ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) +
      ((N : ℝ) * ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        (6 / Real.pi ^ 2) * (N : ℝ)) =
      ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) -
        (6 / Real.pi ^ 2) * (N : ℝ) := by ring
  rw [heq] at htri
  linarith [Real.sqrt_nonneg (N : ℝ)]


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `sum_moebius_sq_asymptotic` at `N = 1`. -/
example :
    |∑ n ∈ Finset.Icc 1 1, (ArithmeticFunction.moebius n : ℝ) ^ 2 - (6 / Real.pi ^ 2) * (1 : ℝ)| ≤
      4 * Real.sqrt (1 : ℝ) :=
  sum_moebius_sq_asymptotic 1

end BallotBessel.ChowlaShell
