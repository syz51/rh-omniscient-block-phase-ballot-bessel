/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.ShellBFHDecomp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — BFH Prime-Residual Variance, Derivative Variance & Covariance

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Proves `bfh_res_variance_and_cov_bounds`: uniformly across `[2 L_3, L_2']`, for
`s ∈ [midK0 + j, midK0 + j + 1]` (`j < midK T`), the prime residual `bfhResCoeff T s j` obeys
`O(1)` variance (`≤ 20000`), `O(1)` `e^{-s}`-scaled derivative variance (`≤ 20000`), and `O(1)`
covariance with `bfhWalkCoeff T j` (`≤ 2000`), plus the `e^{-s}`-scaled derivative variance bound
`≤ 500 / L_2 T` for `bfhSqHigh`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter
open MultiscaleBulk.Bulk
open MicroWindow.SeamC
  (b_delta c_primeSq Z_lam Z_lam_le_one_of_ge_one Z_lam_nonneg
   primeSet primeIoc primeSet_prime primeIoc_prime abs_b_delta_prime_add_one_le
   sum_log_div_prime_le)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Private Zone-Partition & Pointwise Coefficient Helpers -/

private lemma primeSet_Y0_eq_low_union_shells {T : ℝ} {j : ℕ}
    (hj : j < midK T) :
    primeSet (Real.exp (Real.exp (((midK0 T + j : ℕ) : ℝ)))) =
      lowPrimes T ∪ (Finset.univ.filter (fun r : Fin (midK T) => r.1 < j)).biUnion (shellP T) := by
  set Y0 : ℝ := Real.exp (Real.exp (((midK0 T + j : ℕ) : ℝ)))
  ext p; simp only [Finset.mem_union]
  constructor
  · intro hp
    by_cases hlo : p ∈ lowPrimes T
    · exact Or.inl hlo
    · right
      have hpr := primeSet_prime _ p hp
      have hp_gt : ⌊Real.exp (Real.exp (midK0 T : ℝ))⌋₊ < p := by
        by_contra hle; push Not at hle
        exact hlo (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hle⟩, hpr⟩)
      have hp_le : p ≤ ⌊Y0⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hp_gt_R : Real.exp (Real.exp (midK0 T : ℝ)) < (p : ℝ) := by
        have h1 : ((⌊Real.exp (Real.exp (midK0 T : ℝ))⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt
        push_cast at h1; linarith [Nat.lt_floor_add_one (Real.exp (Real.exp (midK0 T : ℝ)))]
      have hp_le_R : (p : ℝ) ≤ Y0 := (Nat.cast_le.mpr hp_le).trans (Nat.floor_le (Real.exp_pos _).le)
      have hlp_gt : Real.exp (midK0 T : ℝ) < Real.log (p : ℝ) := by
        have h := Real.log_lt_log (Real.exp_pos _) hp_gt_R; rwa [Real.log_exp] at h
      have hllp_gt : (midK0 T : ℝ) < Real.log (Real.log (p : ℝ)) := by
        have h := Real.log_lt_log (Real.exp_pos _) hlp_gt; rwa [Real.log_exp] at h
      have hllp_le : Real.log (Real.log (p : ℝ)) ≤ ((midK0 T + j : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le_R; rw [Real.log_exp] at h1
        have h2 := Real.log_le_log (lt_trans (Real.exp_pos _) hlp_gt) h1; rwa [Real.log_exp] at h2
      set c : ℕ := ⌈Real.log (Real.log (p : ℝ))⌉₊
      have hc_gt : midK0 T < c := by exact_mod_cast lt_of_lt_of_le hllp_gt (Nat.le_ceil _)
      have hc_le : c ≤ midK0 T + j := Nat.ceil_le.mpr hllp_le
      set r_nat : ℕ := c - 1 - midK0 T
      have hr_lt : r_nat < j := by omega
      refine Finset.mem_biUnion.mpr ⟨⟨r_nat, lt_trans hr_lt hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩⟩
      · have hlt_ll : (((midK0 T + r_nat : ℕ) : ℝ)) < Real.log (Real.log (p : ℝ)) := by
          by_contra hge; push Not at hge; have : c ≤ midK0 T + r_nat := Nat.ceil_le.mpr hge; omega
        exact (Nat.floor_lt (Real.exp_pos _).le).mpr (by
          rw [← Real.exp_log (Nat.cast_pos.mpr hpr.pos), ← Real.exp_log (lt_trans (Real.exp_pos _) hlp_gt)]
          exact Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr hlt_ll))
      · have hle_ll : Real.log (Real.log (p : ℝ)) ≤ (((midK0 T + r_nat + 1 : ℕ) : ℝ)) := by
          rw [show midK0 T + r_nat + 1 = c by omega]; exact Nat.le_ceil _
        exact Nat.le_floor (by
          rw [← Real.exp_log (Nat.cast_pos.mpr hpr.pos), ← Real.exp_log (lt_trans (Real.exp_pos _) hlp_gt)]
          exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hle_ll))
  · rintro (hlo | hsh)
    · obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hlo
      have hfl : ⌊Real.exp (Real.exp (midK0 T : ℝ))⌋₊ ≤ ⌊Y0⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_add_right (midK0 T) j)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, (Finset.mem_Icc.mp hIcc).2.trans hfl⟩, hpr⟩
    · obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hsh
      have hrj : r.1 < j := (Finset.mem_filter.mp hr).2
      have hpr_prime := primeIoc_prime _ _ p hpr
      have hfl : ⌊Real.exp (Real.exp (((midK0 T + r.1 + 1 : ℕ) : ℝ)))⌋₊ ≤ ⌊Y0⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : midK0 T + r.1 + 1 ≤ midK0 T + j))))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr_prime.two_le, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpr).1).2.trans hfl⟩, hpr_prime⟩

private lemma shell_inv_sum_le_two {T : ℝ} (hk0 : 10 ≤ midK0 T) (r : Fin (midK T)) :
    ∑ p ∈ shellP T r, (1 : ℝ) / (p : ℝ) ≤ 2 := by
  have h1 := shell_inv_prime_sum_approx (k := midK0 T + r.1) (by omega)
  have h2 : 100 * Real.exp (-((midK0 T + r.1 : ℕ) : ℝ)) ≤ 1 := by
    have hge10 : (10 : ℝ) ≤ ((midK0 T + r.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ midK0 T + r.1)
    have he10 : (100 : ℝ) ≤ Real.exp 10 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h5 : (3 : ℝ) ^ 5 ≤ (Real.exp 2) ^ 5 := pow_le_pow_left₀ (by norm_num) h3 5
      rw [← Real.exp_nat_mul] at h5; norm_num at h5; linarith
    have he : 100 ≤ Real.exp ((midK0 T + r.1 : ℕ) : ℝ) := he10.trans (Real.exp_le_exp.mpr hge10)
    rw [Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have h3 := (abs_le.mp (h1.trans h2)).2
  have heq : shellP T r = primeIoc (Real.exp (Real.exp (((midK0 T + r.1 : ℕ) : ℝ))))
      (Real.exp (Real.exp (((midK0 T + r.1 + 1 : ℕ) : ℝ)))) := rfl
  rw [heq]; linarith

private lemma bfhPrimeCoeff_bounds_eu {T s : ℝ} (hL2_gap : 2 ≤ L_2 T - s + 1)
    {p : ℕ} (hp : p ∈ primeSet (Real.exp (Real.exp s))) :
    |bfhPrimeCoeff T s p + 1| ≤ 4 * (Real.log (p : ℝ) / Real.exp s) ∧ |bfhPrimeCoeff T s p| ≤ 13 := by
  set x : ℝ := bfhCutoff T s
  set u : ℝ := Real.exp s
  have hu_pos : 0 < u := Real.exp_pos s
  have hlogx_eq : Real.log x = 2 * u * (L_2 T - s + 1) := by unfold x bfhCutoff bfhLogCutoff; rw [Real.log_exp]
  have hlogx_ge : 4 * u ≤ Real.log x := by rw [hlogx_eq]; nlinarith
  have hlam_ge1 : 1 ≤ Real.exp (-s) * Real.log x := by
    rw [hlogx_eq, show Real.exp (-s) * (2 * u * (L_2 T - s + 1)) = 2 * (Real.exp (-s) * Real.exp s) * (L_2 T - s + 1) by
      dsimp only [u]; ring, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; linarith
  have hZ1 : Z_lam (Real.exp (-s) * Real.log x) ≤ 1 := Z_lam_le_one_of_ge_one hlam_ge1
  have hpr := primeSet_prime _ p hp
  have hp_le_eu : (p : ℝ) ≤ Real.exp u :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le (Real.exp_pos _).le)
  have hx_ge_eu : Real.exp u ≤ x := by unfold x bfhCutoff; exact Real.exp_le_exp.mpr (by unfold bfhLogCutoff; dsimp only [u]; nlinarith)
  have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
  have hlp_le_u : Real.log (p : ℝ) ≤ u := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le_eu; rwa [Real.log_exp] at h
  have hb := abs_b_delta_prime_add_one_le hpr (hp_le_eu.trans hx_ge_eu) (Real.exp_pos (-s))
  have hZ0 : 0 ≤ Z_lam (Real.exp (-s) * Real.log x) := Z_lam_nonneg (by linarith)
  have hb1 : |b_delta p x (Real.exp (-s)) + 1| ≤ 3 * (Real.log (p : ℝ) / u) := by
    have h1 : (Real.log (p : ℝ) / Real.log x) * (10 + 2 * Z_lam (Real.exp (-s) * Real.log x)) ≤
        (Real.log (p : ℝ) / (4 * u)) * 12 :=
      mul_le_mul (div_le_div_of_nonneg_left hlp_nn (by positivity) hlogx_ge) (by linarith) (by linarith) (by positivity)
    exact hb.1.trans (by linarith [show (Real.log (p : ℝ) / (4 * u)) * 12 = 3 * (Real.log (p : ℝ) / u) by ring])
  have hp_rpow : (p : ℝ) ^ (-Real.exp (-s)) = Real.exp (-(Real.log (p : ℝ) / u)) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hpr.pos), Real.exp_neg]; congr 1; dsimp only [u]; ring
  have h1m : 0 ≤ 1 - (p : ℝ) ^ (-Real.exp (-s)) ∧ 1 - (p : ℝ) ^ (-Real.exp (-s)) ≤ Real.log (p : ℝ) / u := by
    rw [hp_rpow]
    have h1 : Real.exp (-(Real.log (p : ℝ) / u)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 := Real.add_one_le_exp (-(Real.log (p : ℝ) / u))
    constructor <;> linarith
  have hpow_le1 : (p : ℝ) ^ (-Real.exp (-s)) ≤ 1 := by linarith
  have hpow_nn : 0 ≤ (p : ℝ) ^ (-Real.exp (-s)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have herr : |bfhPrimeCoeff T s p + 1| ≤ 4 * (Real.log (p : ℝ) / u) := by
    rw [show bfhPrimeCoeff T s p + 1 = (b_delta p x (Real.exp (-s)) + 1) * (p : ℝ) ^ (-Real.exp (-s)) + (1 - (p : ℝ) ^ (-Real.exp (-s))) by
      unfold bfhPrimeCoeff; ring]
    calc |(b_delta p x (Real.exp (-s)) + 1) * (p : ℝ) ^ (-Real.exp (-s)) + (1 - (p : ℝ) ^ (-Real.exp (-s)))|
        ≤ |(b_delta p x (Real.exp (-s)) + 1) * (p : ℝ) ^ (-Real.exp (-s))| + |1 - (p : ℝ) ^ (-Real.exp (-s))| := abs_add_le _ _
      _ = |b_delta p x (Real.exp (-s)) + 1| * (p : ℝ) ^ (-Real.exp (-s)) + (1 - (p : ℝ) ^ (-Real.exp (-s))) := by
          rw [abs_mul, abs_of_nonneg hpow_nn, abs_of_nonneg h1m.1]
      _ ≤ 3 * (Real.log (p : ℝ) / u) * 1 + Real.log (p : ℝ) / u :=
          add_le_add (mul_le_mul hb1 hpow_le1 hpow_nn (by positivity)) h1m.2
      _ = 4 * (Real.log (p : ℝ) / u) := by ring
  refine ⟨herr, ?_⟩
  have hdiv1 : Real.log (p : ℝ) / u ≤ 1 := (div_le_one hu_pos).mpr hlp_le_u
  have herr4 : |bfhPrimeCoeff T s p + 1| ≤ 4 := herr.trans (by linarith)
  have h1 := (abs_le.mp herr4).1; have h2 := (abs_le.mp herr4).2
  rw [abs_le]; constructor <;> linarith

private lemma bfhPrimeCoeff_tail_bound {T s : ℝ} (hL2_gap : 2 ≤ L_2 T - s + 1)
    {p : ℕ} (hp : p ∈ primeIoc (Real.exp (Real.exp s)) (bfhCutoff T s)) :
    |bfhPrimeCoeff T s p| ≤ 13 * Real.exp (-(Real.log (p : ℝ) / Real.exp s)) := by
  set x : ℝ := bfhCutoff T s
  set u : ℝ := Real.exp s
  have hu_pos : 0 < u := Real.exp_pos s
  have hlogx_eq : Real.log x = 2 * u * (L_2 T - s + 1) := by unfold x bfhCutoff bfhLogCutoff; rw [Real.log_exp]
  have hlogx_pos : 0 < Real.log x := by rw [hlogx_eq]; positivity
  have hlam_ge1 : 1 ≤ Real.exp (-s) * Real.log x := by
    rw [hlogx_eq, show Real.exp (-s) * (2 * u * (L_2 T - s + 1)) = 2 * (Real.exp (-s) * Real.exp s) * (L_2 T - s + 1) by
      dsimp only [u]; ring, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; linarith
  have hZ1 : Z_lam (Real.exp (-s) * Real.log x) ≤ 1 := Z_lam_le_one_of_ge_one hlam_ge1
  have hZ0 : 0 ≤ Z_lam (Real.exp (-s) * Real.log x) := Z_lam_nonneg (by linarith)
  have hpr := primeIoc_prime _ _ p hp
  have hp_le_x : (p : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le (by unfold x bfhCutoff; positivity))
  have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
  have hu1 : Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one hlogx_pos).mpr (Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le_x)
  have hb2 := (abs_b_delta_prime_add_one_le hpr hp_le_x (Real.exp_pos (-s))).2
  have hb_le13 : |b_delta p x (Real.exp (-s))| ≤ 13 := by
    have hprod : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ 2 := by
      nlinarith [div_nonneg hlp_nn hlogx_pos.le]
    nlinarith
  have hp_rpow : (p : ℝ) ^ (-Real.exp (-s)) = Real.exp (-(Real.log (p : ℝ) / u)) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hpr.pos), Real.exp_neg]; congr 1; dsimp only [u]; ring
  unfold bfhPrimeCoeff; rw [hp_rpow, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right hb_le13 (Real.exp_pos _).le

private lemma primeSet_split_two {A B : ℝ} (hAB : A ≤ B) :
    primeSet B = primeSet A ∪ primeIoc A B ∧ Disjoint (primeSet A) (primeIoc A B) := by
  have hfl : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hAB
  refine ⟨?_, Finset.disjoint_left.mpr fun p h1 h2 => by
    have ha := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega⟩
  ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h2, hle⟩, hpr⟩; by_cases h : p ≤ ⌊A⌋₊
    · exact Or.inl ⟨⟨h2, h⟩, hpr⟩
    · exact Or.inr ⟨⟨by omega, hle⟩, hpr⟩
  · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨_, hle⟩, hpr⟩)
    · exact ⟨⟨h2, hle.trans hfl⟩, hpr⟩
    · exact ⟨⟨hpr.two_le, hle⟩, hpr⟩

/-! ## 2. Main Residual Variance, Derivative Variance & Covariance Theorem -/

/-- **BFH Prime-Residual Variance, Derivative Variance & Covariance (`bfh_res_variance_and_cov_bounds`):**
Uniformly across `[2 L_3, L_2']`, for `s ∈ [midK0 + j, midK0 + j + 1]` (`j < midK T`), the
prime residual `bfhResCoeff T s j` obeys `O(1)` variance (`≤ 20000`), `O(1)` `e^{-s}`-scaled
derivative variance (`≤ 20000`), and `O(1)` covariance with `bfhWalkCoeff T j` (`≤ 2000`). -/
theorem bfh_res_variance_and_cov_bounds {T s : ℝ} {j : ℕ}
    (hk0 : 10 ≤ midK0 T) (hK : 10 ^ 7 ≤ midK T)
    (hK_ek0 : (midK T : ℝ) ≤ Real.exp (midK0 T : ℝ) / 1000)
    (hj : j < midK T)
    (hs_lo : ((midK0 T + j : ℕ) : ℝ) ≤ s) (hs_hi : s ≤ ((midK0 T + j + 1 : ℕ) : ℝ))
    (hL2_gap : 2 ≤ L_2 T - s + 1) :
    (∑ p ∈ primeSet (bfhCutoff T s), (bfhResCoeff T s j p) ^ 2 / (p : ℝ) ≤ 20000) ∧
    (Real.exp (-2 * s) *
      ∑ p ∈ primeSet (bfhCutoff T s), (bfhResCoeff T s j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 20000) ∧
    (|∑ p ∈ primeSet (bfhCutoff T s), bfhWalkCoeff T j p * bfhResCoeff T s j p / (p : ℝ)| ≤ 2000) := by
  obtain ⟨hdisj, hdisj_low, hsh_mem, _⟩ := shellP_properties hk0 hK hK_ek0
  set x : ℝ := bfhCutoff T s
  set u : ℝ := Real.exp s
  set Y0 : ℝ := Real.exp (Real.exp (((midK0 T + j : ℕ) : ℝ)))
  have hu_ge : 2 ≤ u := by
    have hs10 : (10 : ℝ) ≤ s := le_trans (by exact_mod_cast (by omega : 10 ≤ midK0 T + j)) hs_lo
    exact (by linarith [Real.add_one_le_exp (10 : ℝ)] : (2 : ℝ) ≤ Real.exp 10).trans (Real.exp_le_exp.mpr hs10)
  have hu_pos : 0 < u := by linarith
  have hx_ge_eu : Real.exp u ≤ x := by
    unfold x bfhCutoff; apply Real.exp_le_exp.mpr; unfold bfhLogCutoff; dsimp only [u]; nlinarith
  have hY0_le_eu : Y0 ≤ Real.exp u := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hs_lo)
  obtain ⟨hpart1, hdisj1⟩ := primeSet_split_two hx_ge_eu
  obtain ⟨hpart0, hdisj0⟩ := primeSet_split_two hY0_le_eu
  set Rj : Finset (Fin (midK T)) := Finset.univ.filter (fun r : Fin (midK T) => r.1 < j)
  set Sh : Finset ℕ := Rj.biUnion (shellP T)
  have hY0_split : primeSet Y0 = lowPrimes T ∪ Sh := primeSet_Y0_eq_low_union_shells hj
  have hdisj_lo_sh : Disjoint (lowPrimes T) Sh :=
    Finset.disjoint_right.mpr fun p hp => by
      obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hp
      exact Finset.disjoint_right.mp (hdisj_low r) hpr
  have hwalk_zero_gt : ∀ p, ⌊Y0⌋₊ < p → bfhWalkCoeff T j p = 0 := fun p hgt => by
    have hnot : p ∉ primeSet Y0 := fun hp => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2; omega
    rw [hY0_split, Finset.mem_union] at hnot
    have h1 : p ∉ lowPrimes T := fun h => hnot (Or.inl h)
    have h2 : ¬∃ r : Fin (midK T), r.1 < j ∧ p ∈ shellP T r := fun ⟨r, hrj, hpr⟩ =>
      hnot (Or.inr (Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrj⟩, hpr⟩))
    unfold bfhWalkCoeff; simp only [h1, h2, ↓reduceIte]
  have hsum_log_u : ∑ p ∈ primeSet (Real.exp u), (Real.log (p : ℝ) / u) / (p : ℝ) ≤ 4 := by
    have h1 := sum_log_div_prime_le (x := Real.exp u)
      ((by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans (Real.exp_le_exp.mpr hu_ge))
    rw [Real.log_exp] at h1
    have hrew : ∑ p ∈ primeSet (Real.exp u), (Real.log (p : ℝ) / u) / (p : ℝ) =
        (∑ p ∈ primeSet (Real.exp u), Real.log (p : ℝ) / (p : ℝ)) / u := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, div_le_iff₀ hu_pos]; linarith
  have hSh_sum_inv : ∑ p ∈ Sh, (1 : ℝ) / (p : ℝ) ≤ 2 * (midK T : ℝ) := by
    rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj hne)]
    have hcard : (Rj.card : ℝ) ≤ (midK T : ℝ) := by
      have : Rj.card ≤ Fintype.card (Fin (midK T)) := Finset.card_le_univ Rj
      rw [Fintype.card_fin] at this; exact_mod_cast this
    calc ∑ r ∈ Rj, ∑ p ∈ shellP T r, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _r ∈ Rj, (2 : ℝ) := Finset.sum_le_sum fun r _ => shell_inv_sum_le_two hk0 r
      _ = (Rj.card : ℝ) * 2 := by simp
      _ ≤ 2 * (midK T : ℝ) := by linarith
  have hZ2_inv : ∑ p ∈ primeIoc Y0 (Real.exp u), (1 : ℝ) / (p : ℝ) ≤ 2 := by
    have hsub : primeIoc Y0 (Real.exp u) ⊆ shellP T ⟨j, hj⟩ := fun p hp => by
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
      have hfl : ⌊Real.exp u⌋₊ ≤ ⌊Real.exp (Real.exp (((midK0 T + j + 1 : ℕ) : ℝ)))⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hs_hi))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hIoc).1, (Finset.mem_Ioc.mp hIoc).2.trans hfl⟩, hpr⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (shell_inv_sum_le_two hk0 ⟨j, hj⟩)
  have hK7 : (10 ^ 7 : ℝ) ≤ (midK T : ℝ) := by exact_mod_cast hK
  have hsub_lo : lowPrimes T ⊆ primeSet (Real.exp u) := by
    rw [hpart0, hY0_split]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hsub_sh : Sh ⊆ primeSet (Real.exp u) := by
    rw [hpart0, hY0_split]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hsub_z2 : primeIoc Y0 (Real.exp u) ⊆ primeSet (Real.exp u) := by
    rw [hpart0]; exact Finset.subset_union_right
  have hlog_div_le1 : ∀ p ∈ primeSet (Real.exp u), 0 ≤ Real.log (p : ℝ) / u ∧ Real.log (p : ℝ) / u ≤ 1 := fun p hp => by
    have hpr := primeSet_prime _ p hp
    have hp_le := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le (Real.exp_pos _).le)
    refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hu_pos.le, (div_le_one hu_pos).mpr ?_⟩
    have h := Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le; rwa [Real.log_exp] at h
  have hsum_log_sub : ∀ {S : Finset ℕ}, S ⊆ primeSet (Real.exp u) →
      ∑ p ∈ S, (Real.log (p : ℝ) / u) / (p : ℝ) ≤ 4 := fun hS =>
    (Finset.sum_le_sum_of_subset_of_nonneg hS fun p hp _ =>
      div_nonneg (hlog_div_le1 p hp).1 (Nat.cast_nonneg p)).trans hsum_log_u
  have hvar_eu : ∑ p ∈ primeSet (Real.exp u), (bfhResCoeff T s j p) ^ 2 / (p : ℝ) ≤ 600 := by
    rw [hpart0, Finset.sum_union hdisj0, hY0_split, Finset.sum_union hdisj_lo_sh]
    have hlo_b : ∑ p ∈ lowPrimes T, (bfhResCoeff T s j p) ^ 2 / (p : ℝ) ≤ 64 := by
      calc ∑ p ∈ lowPrimes T, (bfhResCoeff T s j p) ^ 2 / (p : ℝ)
          ≤ ∑ p ∈ lowPrimes T, 16 * ((Real.log (p : ℝ) / u) / (p : ℝ)) := Finset.sum_le_sum fun p hp => by
            have hpeu := hsub_lo hp; have herr := (bfhPrimeCoeff_bounds_eu hL2_gap hpeu).1
            have hres : bfhResCoeff T s j p = bfhPrimeCoeff T s p + 1 := by
              unfold bfhResCoeff bfhWalkCoeff; simp only [hp, ↓reduceIte]; ring
            have hsq : (bfhResCoeff T s j p) ^ 2 ≤ 16 * (Real.log (p : ℝ) / u) := by
              rw [hres, ← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) herr 2
              have ⟨h0, h1⟩ := hlog_div_le1 p hpeu; nlinarith
            rw [show 16 * ((Real.log (p : ℝ) / u) / (p : ℝ)) = (16 * (Real.log (p : ℝ) / u)) / (p : ℝ) by ring]
            exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg p)
        _ = 16 * ∑ p ∈ lowPrimes T, (Real.log (p : ℝ) / u) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 64 := by linarith [hsum_log_sub hsub_lo]
    have hSh_b : ∑ p ∈ Sh, (bfhResCoeff T s j p) ^ 2 / (p : ℝ) ≤ 129 := by
      have hK_tiny : 2 * (400 / (midK T : ℝ)) ^ 2 * (2 * (midK T : ℝ)) ≤ 1 := by
        have hpos : (0 : ℝ) < (midK T : ℝ) := by linarith
        rw [show 2 * (400 / (midK T : ℝ)) ^ 2 * (2 * (midK T : ℝ)) = 640000 / (midK T : ℝ) by field_simp [hpos.ne']; ring,
          div_le_one hpos]; linarith
      calc ∑ p ∈ Sh, (bfhResCoeff T s j p) ^ 2 / (p : ℝ)
          ≤ ∑ p ∈ Sh, (32 * ((Real.log (p : ℝ) / u) / (p : ℝ)) + 2 * (400 / (midK T : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ))) :=
            Finset.sum_le_sum fun p hp => by
              have hpeu := hsub_sh hp
              obtain ⟨r, hr, hpr_r⟩ := Finset.mem_biUnion.mp hp
              have hnot_lo : p ∉ lowPrimes T := Finset.disjoint_right.mp (hdisj_low r) hpr_r
              have hex : ∃ r' : Fin (midK T), r'.1 < j ∧ p ∈ shellP T r' := ⟨r, (Finset.mem_filter.mp hr).2, hpr_r⟩
              have hw : |bfhWalkCoeff T j p + 1| ≤ 400 / (midK T : ℝ) := by
                unfold bfhWalkCoeff; simp only [hnot_lo, hex, ↓reduceIte]; exact (hsh_mem r p hpr_r).2.2
              have herr := (bfhPrimeCoeff_bounds_eu hL2_gap hpeu).1
              have ⟨h0, h1⟩ := hlog_div_le1 p hpeu
              have hsq : (bfhResCoeff T s j p) ^ 2 ≤ 32 * (Real.log (p : ℝ) / u) + 2 * (400 / (midK T : ℝ)) ^ 2 := by
                have hrew : bfhResCoeff T s j p = (bfhPrimeCoeff T s p + 1) - (bfhWalkCoeff T j p + 1) := by unfold bfhResCoeff; ring
                have ha : (bfhPrimeCoeff T s p + 1) ^ 2 ≤ 16 * (Real.log (p : ℝ) / u) := by
                  rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) herr 2; nlinarith
                have hb : (bfhWalkCoeff T j p + 1) ^ 2 ≤ (400 / (midK T : ℝ)) ^ 2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
                rw [hrew]; nlinarith [sq_nonneg ((bfhPrimeCoeff T s p + 1) + (bfhWalkCoeff T j p + 1))]
              rw [show 32 * ((Real.log (p : ℝ) / u) / (p : ℝ)) + 2 * (400 / (midK T : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ)) =
                (32 * (Real.log (p : ℝ) / u) + 2 * (400 / (midK T : ℝ)) ^ 2) / (p : ℝ) by ring]
              exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg p)
        _ = 32 * (∑ p ∈ Sh, (Real.log (p : ℝ) / u) / (p : ℝ)) +
            2 * (400 / (midK T : ℝ)) ^ 2 * ∑ p ∈ Sh, (1 : ℝ) / (p : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 32 * 4 + 1 := add_le_add (by linarith [hsum_log_sub hsub_sh])
              ((mul_le_mul_of_nonneg_left hSh_sum_inv (by positivity)).trans hK_tiny)
        _ = 129 := by norm_num
    have hZ2_b : ∑ p ∈ primeIoc Y0 (Real.exp u), (bfhResCoeff T s j p) ^ 2 / (p : ℝ) ≤ 338 := by
      calc ∑ p ∈ primeIoc Y0 (Real.exp u), (bfhResCoeff T s j p) ^ 2 / (p : ℝ)
          ≤ ∑ p ∈ primeIoc Y0 (Real.exp u), 169 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum fun p hp => by
            have hw0 : bfhWalkCoeff T j p = 0 := hwalk_zero_gt p (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have h13 := (bfhPrimeCoeff_bounds_eu hL2_gap (hsub_z2 hp)).2
            have hsq : (bfhResCoeff T s j p) ^ 2 ≤ 169 := by
              unfold bfhResCoeff; rw [hw0, sub_zero, ← sq_abs]
              have := pow_le_pow_left₀ (abs_nonneg _) h13 2; rw [sq_abs] at this ⊢; norm_num at this; exact this
            rw [mul_one_div]; exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg p)
        _ = 169 * ∑ p ∈ primeIoc Y0 (Real.exp u), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 338 := by linarith
    linarith
  have htail_sq : ∀ p ∈ primeIoc (Real.exp u) x,
      (bfhResCoeff T s j p) ^ 2 ≤ 169 * Real.exp (-2 * (Real.log (p : ℝ) / u)) := fun p hp => by
    have hgt : ⌊Y0⌋₊ < p := lt_of_le_of_lt (Nat.floor_mono hY0_le_eu) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hw0 : bfhWalkCoeff T j p = 0 := hwalk_zero_gt p hgt
    have h13 := bfhPrimeCoeff_tail_bound hL2_gap hp
    unfold bfhResCoeff; rw [hw0, sub_zero, ← sq_abs]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) h13 2
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at h1; norm_num at h1
    rw [show -(2 * (Real.log (p : ℝ) / Real.exp s)) = -2 * (Real.log (p : ℝ) / u) by dsimp only [u]; ring] at h1
    rw [sq_abs]; exact h1
  have htail_b := sum_inv_prime_tail_exp_le hu_ge hx_ge_eu
  have hvar_tail : ∑ p ∈ primeIoc (Real.exp u) x, (bfhResCoeff T s j p) ^ 2 / (p : ℝ) ≤ 169 * 28 := by
    calc ∑ p ∈ primeIoc (Real.exp u) x, (bfhResCoeff T s j p) ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ primeIoc (Real.exp u) x, 169 * (Real.exp (-2 * (Real.log (p : ℝ) / u)) / (p : ℝ)) :=
          Finset.sum_le_sum fun p hp => by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (htail_sq p hp) (Nat.cast_nonneg p)
      _ = 169 * ∑ p ∈ primeIoc (Real.exp u) x, Real.exp (-2 * (Real.log (p : ℝ) / u)) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 169 * 28 := mul_le_mul_of_nonneg_left htail_b.1 (by norm_num)
  have hderiv_tail : ∑ p ∈ primeIoc (Real.exp u) x,
      (bfhResCoeff T s j p) ^ 2 * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ) ≤ 169 * 28 := by
    calc ∑ p ∈ primeIoc (Real.exp u) x, (bfhResCoeff T s j p) ^ 2 * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ primeIoc (Real.exp u) x, 169 * (Real.exp (-2 * (Real.log (p : ℝ) / u)) * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ)) :=
          Finset.sum_le_sum fun p hp => by
            rw [show 169 * (Real.exp (-2 * (Real.log (p : ℝ) / u)) * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ)) =
              (169 * Real.exp (-2 * (Real.log (p : ℝ) / u))) * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ) by ring]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (htail_sq p hp) (sq_nonneg _)) (Nat.cast_nonneg p)
      _ = 169 * ∑ p ∈ primeIoc (Real.exp u) x, Real.exp (-2 * (Real.log (p : ℝ) / u)) * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 169 * 28 := mul_le_mul_of_nonneg_left htail_b.2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hpart1, Finset.sum_union hdisj1]; linarith
  · have hrew : Real.exp (-2 * s) * ∑ p ∈ primeSet x, (bfhResCoeff T s j p) ^ 2 * (Real.log (p : ℝ)) ^ 2 / (p : ℝ) =
        ∑ p ∈ primeSet x, (bfhResCoeff T s j p) ^ 2 * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      have heu : Real.exp (-2 * s) = (u ^ 2)⁻¹ := by
        dsimp only [u]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      rw [heu, div_pow]; ring
    rw [hrew, hpart1, Finset.sum_union hdisj1]
    have hderiv_eu : ∑ p ∈ primeSet (Real.exp u), (bfhResCoeff T s j p) ^ 2 * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ) ≤ 600 :=
      (Finset.sum_le_sum fun p hp => by
        have ⟨h0, h1⟩ := hlog_div_le1 p hp
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)) (Nat.cast_nonneg p)).trans hvar_eu
    linarith
  · rw [hpart1, Finset.sum_union hdisj1, hpart0, Finset.sum_union hdisj0]
    have hcov_z2 : ∑ p ∈ primeIoc Y0 (Real.exp u), bfhWalkCoeff T j p * bfhResCoeff T s j p / (p : ℝ) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hwalk_zero_gt p (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1, zero_mul, zero_div]
    have hcov_z3 : ∑ p ∈ primeIoc (Real.exp u) x, bfhWalkCoeff T j p * bfhResCoeff T s j p / (p : ℝ) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        rw [hwalk_zero_gt p (lt_of_le_of_lt (Nat.floor_mono hY0_le_eu) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1), zero_mul, zero_div]
    rw [hcov_z2, hcov_z3, add_zero, add_zero, hY0_split, Finset.sum_union hdisj_lo_sh]
    refine (abs_add_le _ _).trans ?_
    have hcov_lo : |∑ p ∈ lowPrimes T, bfhWalkCoeff T j p * bfhResCoeff T s j p / (p : ℝ)| ≤ 16 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ lowPrimes T, |bfhWalkCoeff T j p * bfhResCoeff T s j p / (p : ℝ)|
          ≤ ∑ p ∈ lowPrimes T, 4 * ((Real.log (p : ℝ) / u) / (p : ℝ)) := Finset.sum_le_sum fun p hp => by
            have h1 : bfhWalkCoeff T j p = -1 := by unfold bfhWalkCoeff; simp only [hp, ↓reduceIte]
            have h2 : bfhResCoeff T s j p = bfhPrimeCoeff T s p + 1 := by unfold bfhResCoeff; rw [h1]; ring
            rw [h1, h2, abs_div, abs_mul, abs_neg, abs_one, one_mul,
              show |(p : ℝ)| = (p : ℝ) from abs_of_nonneg (Nat.cast_nonneg p),
              show 4 * ((Real.log (p : ℝ) / u) / (p : ℝ)) = (4 * (Real.log (p : ℝ) / u)) / (p : ℝ) by ring]
            exact div_le_div_of_nonneg_right (bfhPrimeCoeff_bounds_eu hL2_gap (hsub_lo hp)).1 (Nat.cast_nonneg p)
        _ = 4 * ∑ p ∈ lowPrimes T, (Real.log (p : ℝ) / u) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 16 := by linarith [hsum_log_sub hsub_lo]
    have hcov_sh : |∑ p ∈ Sh, bfhWalkCoeff T j p * bfhResCoeff T s j p / (p : ℝ)| ≤ 1632 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ Sh, |bfhWalkCoeff T j p * bfhResCoeff T s j p / (p : ℝ)|
          ≤ ∑ p ∈ Sh, (8 * ((Real.log (p : ℝ) / u) / (p : ℝ)) + 800 / (midK T : ℝ) * ((1 : ℝ) / (p : ℝ))) :=
            Finset.sum_le_sum fun p hp => by
              obtain ⟨r, hr, hpr_r⟩ := Finset.mem_biUnion.mp hp
              have hnot_lo : p ∉ lowPrimes T := Finset.disjoint_right.mp (hdisj_low r) hpr_r
              have hex : ∃ r' : Fin (midK T), r'.1 < j ∧ p ∈ shellP T r' := ⟨r, (Finset.mem_filter.mp hr).2, hpr_r⟩
              have hw : |bfhWalkCoeff T j p + 1| ≤ 400 / (midK T : ℝ) := by
                unfold bfhWalkCoeff; simp only [hnot_lo, hex, ↓reduceIte]; exact (hsh_mem r p hpr_r).2.2
              have hw2 : |bfhWalkCoeff T j p| ≤ 2 := by
                have h400 : 400 / (midK T : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                have h1 := (abs_le.mp (hw.trans h400)).1; have h2 := (abs_le.mp (hw.trans h400)).2
                rw [abs_le]; constructor <;> linarith
              have hres_bd : |bfhResCoeff T s j p| ≤ 4 * (Real.log (p : ℝ) / u) + 400 / (midK T : ℝ) := by
                rw [show bfhResCoeff T s j p = (bfhPrimeCoeff T s p + 1) - (bfhWalkCoeff T j p + 1) by unfold bfhResCoeff; ring]
                exact (abs_sub _ _).trans (add_le_add (bfhPrimeCoeff_bounds_eu hL2_gap (hsub_sh hp)).1 hw)
              rw [abs_div, abs_mul, show |(p : ℝ)| = (p : ℝ) from abs_of_nonneg (Nat.cast_nonneg p),
                show 8 * ((Real.log (p : ℝ) / u) / (p : ℝ)) + 800 / (midK T : ℝ) * ((1 : ℝ) / (p : ℝ)) =
                  (2 * (4 * (Real.log (p : ℝ) / u) + 400 / (midK T : ℝ))) / (p : ℝ) by ring]
              exact div_le_div_of_nonneg_right (mul_le_mul hw2 hres_bd (abs_nonneg _) (by norm_num)) (Nat.cast_nonneg p)
        _ = 8 * (∑ p ∈ Sh, (Real.log (p : ℝ) / u) / (p : ℝ)) + 800 / (midK T : ℝ) * ∑ p ∈ Sh, (1 : ℝ) / (p : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 8 * 4 + 800 / (midK T : ℝ) * (2 * (midK T : ℝ)) :=
              add_le_add (by linarith [hsum_log_sub hsub_sh]) (mul_le_mul_of_nonneg_left hSh_sum_inv (by positivity))
        _ = 1632 := by
              have hpos : (0 : ℝ) < (midK T : ℝ) := by linarith
              field_simp [hpos.ne']; ring
    linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `ShellBFHResidual`: exercises `bfh_res_variance_and_cov_bounds`. -/
example (T s : ℝ) (j : ℕ) (hk0 : 10 ≤ midK0 T) (hK : 10 ^ 7 ≤ midK T)
    (hK_ek0 : (midK T : ℝ) ≤ Real.exp (midK0 T : ℝ) / 1000) (hj : j < midK T)
    (hs_lo : ((midK0 T + j : ℕ) : ℝ) ≤ s) (hs_hi : s ≤ ((midK0 T + j + 1 : ℕ) : ℝ))
    (hL2_gap : 2 ≤ L_2 T - s + 1) :
    ∑ p ∈ primeSet (bfhCutoff T s), (bfhResCoeff T s j p) ^ 2 / (p : ℝ) ≤ 20000 ∧
    |∑ p ∈ primeSet (bfhCutoff T s), bfhWalkCoeff T j p * bfhResCoeff T s j p / (p : ℝ)| ≤ 2000 := by
  have h := bfh_res_variance_and_cov_bounds hk0 hK hK_ek0 hj hs_lo hs_hi hL2_gap
  exact ⟨h.1, h.2.2⟩

end BallotBessel.OmniSqrt2
