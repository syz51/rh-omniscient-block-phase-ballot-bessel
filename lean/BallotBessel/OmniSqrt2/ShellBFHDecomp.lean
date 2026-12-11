/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.ShellMertensMatch
import MicroWindow.SeamC.BFHVarianceAndMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — BFH Prime & Prime-Square Decomposition

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. `bfh_P_x_re_eq_walk_add_res`: exact decomposition
   `(P_x (bfhCutoff T s) (exp (-s)) (1/2 + i t)).re = lowPrimePoly T t + midWalkSum T j t + bfhPrimeRes T s j t`.
2. `bfh_Q_sq_re_split_and_bounds`: exact split `(Q_sq_x ...).re = bfhSqLow T s t + bfhSqHigh T s t`
   with deterministic bound `|bfhSqLow T s t| ≤ 7 * (L_4 T + 24)` and tail square variance `≤ 100 / L_2 T`.
3. `sum_inv_prime_tail_exp_le`: Mertens tail-slab bound for `primeIoc (exp u) x`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical Topology
open Complex Real Finset Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1 (w_lambda)
open MicroWindow.SeamC
  (P_x Q_sq_x b_delta c_prime c_primeSq Z_lam Z_lam_le_one_of_ge_one Z_lam_nonneg
   primeSet primeIoc primeSet_prime primeIoc_prime abs_b_delta_prime_add_one_le
   b_delta_prime_sq_mul_rpow w_lambda_le_uniform g_lambda_bounds g_lambda_mul_exp_neg)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Walk, Low-Prime, Residual & Prime-Square Definitions -/

/-- Low-prime sum `P_low(T, t) = -∑_{p ≤ exp(exp k₀)} cos(t log p) / √p`. -/
def lowPrimePoly (T t : ℝ) : ℝ :=
  primeShellPoly (lowPrimes T) (fun _ => -1) t

/-- Variance-matched prime-shell step `Z_r(T, t) = primeShellPoly (shellP T r) (shellWeight T) t`. -/
def midWalkStep (T : ℝ) (r : Fin (midK T)) (t : ℝ) : ℝ :=
  primeShellPoly (shellP T r) (shellWeight T) t

/-- Partial walk `W_j(T, t) = ∑_{r < j} Z_r(T, t)` (`0 ≤ j ≤ midK T`). -/
def midWalkSum (T : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑ r : Fin (midK T), if r.1 < j then midWalkStep T r t else 0

/-- Raw real BFH prime coefficient `b_δ(p; x_s) p^{-e^{-s}}`. -/
def bfhPrimeCoeff (T s : ℝ) (p : ℕ) : ℝ :=
  b_delta p (bfhCutoff T s) (Real.exp (-s)) * (p : ℝ) ^ (-Real.exp (-s))

/-- Walk-approximant coefficient (`-1` on `lowPrimes`, `shellWeight` on `shellP r` for `r < j`, `0` else). -/
def bfhWalkCoeff (T : ℝ) (j : ℕ) (p : ℕ) : ℝ :=
  if p ∈ lowPrimes T then -1
  else if ∃ r : Fin (midK T), r.1 < j ∧ p ∈ shellP T r then shellWeight T p
  else 0

/-- Prime-residual coefficient `c_res(p) = bfhPrimeCoeff T s p - bfhWalkCoeff T j p`. -/
def bfhResCoeff (T s : ℝ) (j : ℕ) (p : ℕ) : ℝ :=
  bfhPrimeCoeff T s p - bfhWalkCoeff T j p

/-- Prime residual `R_{s, j}(T, t) = primeShellPoly (primeSet (bfhCutoff T s)) (bfhResCoeff T s j) t`. -/
def bfhPrimeRes (T s : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  primeShellPoly (primeSet (bfhCutoff T s)) (bfhResCoeff T s j) t

/-- Low prime-square sum `Q_low(T, s, t)` over `p ≤ L_2 T`. -/
def bfhSqLow (T s t : ℝ) : ℝ :=
  (∑ p ∈ primeSet (L_2 T),
    c_primeSq (bfhCutoff T s) (Real.exp (-s)) p *
      ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re

/-- High prime-square sum `Q_high(T, s, t)` over `L_2 T < p ≤ √(bfhCutoff T s)`. -/
def bfhSqHigh (T s t : ℝ) : ℝ :=
  (∑ p ∈ primeIoc (L_2 T) (Real.sqrt (bfhCutoff T s)),
    c_primeSq (bfhCutoff T s) (Real.exp (-s)) p *
      ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re

/-! ## 2. Private Algebraic & Tail-Slab Bound -/

private lemma re_cpow_neg_half_add_it {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ((p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re =
      Real.cos (t * Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hp_pos.le,
    show ((Real.log (p : ℝ) : ℂ) * -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      ((-((1 / 2 : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) + ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have h1 : Real.exp (-((1 / 2 : ℝ) * Real.log (p : ℝ))) = (Real.sqrt (p : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos]; congr 1; ring
  rw [h1]; ring

/-- Exponentially weighted tail prime-reciprocal bounds on `primeIoc (exp u) x` for `u ≥ 2`. -/
theorem sum_inv_prime_tail_exp_le {u x : ℝ} (hu : 2 ≤ u) (hx : Real.exp u ≤ x) :
    ∑ p ∈ primeIoc (Real.exp u) x, Real.exp (-2 * (Real.log (p : ℝ) / u)) / (p : ℝ) ≤ 28 ∧
    ∑ p ∈ primeIoc (Real.exp u) x,
      Real.exp (-2 * (Real.log (p : ℝ) / u)) * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ) ≤ 28 := by
  have hu_pos : 0 < u := by linarith
  set M : ℕ := ⌈Real.log x / u⌉₊ + 1
  have hsub : primeIoc (Real.exp u) x ⊆
      (Finset.Ico 1 M).biUnion (fun m => primeIoc (Real.exp ((m : ℝ) * u)) (Real.exp (((m + 1 : ℕ) : ℝ) * u))) := by
    intro p hp
    have hpr := primeIoc_prime _ _ p hp
    have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp_gt : Real.exp u < (p : ℝ) := by
      have h1 : ((⌊Real.exp u⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
      push_cast at h1; linarith [Nat.lt_floor_add_one (Real.exp u)]
    have hp_le : (p : ℝ) ≤ x := (Nat.cast_le.mpr hle).trans (Nat.floor_le (le_trans (Real.exp_pos u).le hx))
    have hlp_gt : u < Real.log (p : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos u) hp_gt; rwa [Real.log_exp] at h
    have hlp_le : Real.log (p : ℝ) ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le
    set c : ℕ := ⌈Real.log (p : ℝ) / u⌉₊
    have hc_ge2 : 2 ≤ c := by
      have h1 : (1 : ℝ) < Real.log (p : ℝ) / u := (one_lt_div hu_pos).mpr hlp_gt
      have h2 : (1 : ℝ) < (c : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
      have h3 : 1 < c := by exact_mod_cast h2
      omega
    set m : ℕ := c - 1
    have hm1 : 1 ≤ m := by omega
    have hcm : m + 1 = c := by omega
    have hmM : m < M := by
      have hc_le : c ≤ ⌈Real.log x / u⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right hlp_le hu_pos.le)
      omega
    have hm_lt : (m : ℝ) < Real.log (p : ℝ) / u := by
      by_contra hge; push Not at hge
      have hceil_le : c ≤ m := Nat.ceil_le.mpr hge; omega
    have hle_m1 : Real.log (p : ℝ) / u ≤ ((m + 1 : ℕ) : ℝ) := by rw [hcm]; exact Nat.le_ceil _
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm1, hmM⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩⟩
    · exact (Nat.floor_lt (Real.exp_pos _).le).mpr (by
        rw [← Real.exp_log (Nat.cast_pos.mpr hpr.pos)]
        exact Real.exp_lt_exp.mpr ((lt_div_iff₀ hu_pos).mp hm_lt))
    · exact Nat.le_floor (by
        rw [← Real.exp_log (Nat.cast_pos.mpr hpr.pos)]
        exact Real.exp_le_exp.mpr ((div_le_iff₀ hu_pos).mp hle_m1))
  have hslab_inv : ∀ m : ℕ, 1 ≤ m →
      ∑ p ∈ primeIoc (Real.exp ((m : ℝ) * u)) (Real.exp (((m + 1 : ℕ) : ℝ) * u)), (1 : ℝ) / (p : ℝ) ≤
        7 / (m : ℝ) := fun m hm => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    set S := primeIoc (Real.exp ((m : ℝ) * u)) (Real.exp (((m + 1 : ℕ) : ℝ) * u))
    have hlog_bd : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ u + 12 := by
      have hm1_e := Zeta23.Cheb.mertensFirst (x := Real.exp (((m + 1 : ℕ) : ℝ) * u)) (Real.one_le_exp (by positivity))
      have hm0_e := Zeta23.Cheb.mertensFirst (x := Real.exp ((m : ℝ) * u)) (Real.one_le_exp (by positivity))
      rw [Real.log_exp] at hm1_e hm0_e
      have hlog4 : Real.log 4 + 4 ≤ 6 := by
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
        linarith [Real.log_two_lt_d9]
      have hfl : ⌊Real.exp ((m : ℝ) * u)⌋₊ ≤ ⌊Real.exp (((m + 1 : ℕ) : ℝ) * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by push_cast; nlinarith))
      have hpart : Finset.Ioc 0 ⌊Real.exp (((m + 1 : ℕ) : ℝ) * u)⌋₊ =
          Finset.Ioc 0 ⌊Real.exp ((m : ℝ) * u)⌋₊ ∪
            Finset.Ioc ⌊Real.exp ((m : ℝ) * u)⌋₊ ⌊Real.exp (((m + 1 : ℕ) : ℝ) * u)⌋₊ := by
        ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Ioc 0 ⌊Real.exp ((m : ℝ) * u)⌋₊)
          (Finset.Ioc ⌊Real.exp ((m : ℝ) * u)⌋₊ ⌊Real.exp (((m + 1 : ℕ) : ℝ) * u)⌋₊) :=
        Finset.disjoint_left.mpr fun n h1 h2 => by simp only [Finset.mem_Ioc] at h1 h2; omega
      have hdiff : ∑ n ∈ Finset.Ioc ⌊Real.exp ((m : ℝ) * u)⌋₊ ⌊Real.exp (((m + 1 : ℕ) : ℝ) * u)⌋₊, Λ n / (n : ℝ) ≤ u + 12 := by
        have hu1 := Finset.sum_union hdisj (f := fun n : ℕ => Λ n / (n : ℝ))
        rw [← hpart] at hu1
        have h1 := (abs_le.mp (hm1_e.trans hlog4)).2
        have h2 := (abs_le.mp (hm0_e.trans hlog4)).1
        have hm1_sub : ((m + 1 : ℕ) : ℝ) * u - (m : ℝ) * u = u := by push_cast; ring
        linarith
      calc ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)
          = ∑ p ∈ S, Λ p / (p : ℝ) := Finset.sum_congr rfl fun p hp => by
            rw [ArithmeticFunction.vonMangoldt_apply_prime (primeIoc_prime _ _ p hp)]
        _ ≤ ∑ n ∈ Finset.Ioc ⌊Real.exp ((m : ℝ) * u)⌋₊ ⌊Real.exp (((m + 1 : ℕ) : ℝ) * u)⌋₊, Λ n / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
        _ ≤ u + 12 := hdiff
    have hmul_le : ((m : ℝ) * u) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ u + 12 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun p hp => ?_).trans hlog_bd
      have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp_gt : Real.exp ((m : ℝ) * u) < (p : ℝ) := by
        have h1 : ((⌊Real.exp ((m : ℝ) * u)⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
        push_cast at h1; linarith [Nat.lt_floor_add_one (Real.exp ((m : ℝ) * u))]
      have hlp : (m : ℝ) * u ≤ Real.log (p : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hp_gt.le; rwa [Real.log_exp] at h
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hlp (Nat.cast_nonneg p)
    rw [le_div_iff₀ hm_pos]
    have hmul_eq : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) * (m : ℝ) * u = ((m : ℝ) * u) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by ring
    have hle : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) * (m : ℝ) * u ≤ 7 * u := by linarith
    exact le_of_mul_le_mul_right hle hu_pos
  have hexp_dec : ∀ m : ℕ, 1 ≤ m → ((m : ℝ) + 1) ^ 2 / (m : ℝ) * Real.exp (-2 * (m : ℝ)) ≤ 4 * (1 / 2 : ℝ) ^ m := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hquad : ((m : ℝ) + 1) ^ 2 / (m : ℝ) ≤ 4 * (m : ℝ) := by
      rw [div_le_iff₀ hm_pos]; have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith [sq_nonneg ((m : ℝ) - 1)]
    have he4 : Real.exp (-2 * (m : ℝ)) ≤ (1 / 4 : ℝ) ^ m := by
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h1 : Real.exp (-2) ≤ 1 / 4 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he2
      calc Real.exp (-2 * (m : ℝ)) = (Real.exp (-2)) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h1 m
    have hm_pow_all : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (1 / 4 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; rw [pow_succ, pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]
    have hm_pow := hm_pow_all m hm
    calc ((m : ℝ) + 1) ^ 2 / (m : ℝ) * Real.exp (-2 * (m : ℝ))
        ≤ (4 * (m : ℝ)) * (1 / 4 : ℝ) ^ m := mul_le_mul hquad he4 (Real.exp_pos _).le (by positivity)
      _ = 4 * ((m : ℝ) * (1 / 4 : ℝ) ^ m) := by ring
      _ ≤ 4 * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hm_pow (by norm_num)
  have hgeom_sum : ∑ m ∈ Finset.Ico 1 M, (1 / 2 : ℝ) ^ m ≤ 1 := by
    have hM_pos : 0 < M := Nat.succ_pos _
    have hpart : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m = 1 + ∑ m ∈ Finset.Ico 1 M, (1 / 2 : ℝ) ^ m := by
      have h1 : Finset.range M = insert 0 (Finset.Ico 1 M) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp)]; norm_num
    have htot : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ M := by
      rw [geom_sum_eq (by norm_num)]; ring
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]
  have hslab_disj : Set.PairwiseDisjoint (Finset.Ico 1 M : Set ℕ)
      (fun m => primeIoc (Real.exp ((m : ℝ) * u)) (Real.exp (((m + 1 : ℕ) : ℝ) * u))) := by
    intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
      have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      have hfl : ⌊Real.exp (((m₁ + 1 : ℕ) : ℝ) * u)⌋₊ ≤ ⌊Real.exp ((m₂ : ℝ) * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m₁ + 1 ≤ m₂)) hu_pos.le))
      omega
    · have ha := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).2
      have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).1
      have hfl : ⌊Real.exp (((m₂ + 1 : ℕ) : ℝ) * u)⌋₊ ≤ ⌊Real.exp ((m₁ : ℝ) * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m₂ + 1 ≤ m₁)) hu_pos.le))
      omega
  have h2nd : ∑ p ∈ primeIoc (Real.exp u) x,
      Real.exp (-2 * (Real.log (p : ℝ) / u)) * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ) ≤ 28 := by
    calc ∑ p ∈ primeIoc (Real.exp u) x, Real.exp (-2 * (Real.log (p : ℝ) / u)) * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ico 1 M).biUnion (fun m => primeIoc (Real.exp ((m : ℝ) * u)) (Real.exp (((m + 1 : ℕ) : ℝ) * u))),
            Real.exp (-2 * (Real.log (p : ℝ) / u)) * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ m ∈ Finset.Ico 1 M, ∑ p ∈ primeIoc (Real.exp ((m : ℝ) * u)) (Real.exp (((m + 1 : ℕ) : ℝ) * u)),
            Real.exp (-2 * (Real.log (p : ℝ) / u)) * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ) :=
          Finset.sum_biUnion hslab_disj
      _ ≤ ∑ m ∈ Finset.Ico 1 M, 28 * (1 / 2 : ℝ) ^ m := Finset.sum_le_sum fun m hm => by
          have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
          have hterm : ∀ p ∈ primeIoc (Real.exp ((m : ℝ) * u)) (Real.exp (((m + 1 : ℕ) : ℝ) * u)),
              Real.exp (-2 * (Real.log (p : ℝ) / u)) * (Real.log (p : ℝ) / u) ^ 2 / (p : ℝ) ≤
                (Real.exp (-2 * (m : ℝ)) * ((m : ℝ) + 1) ^ 2) * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
            have hpr := primeIoc_prime _ _ p hp
            have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have hle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
            have hp_gt : Real.exp ((m : ℝ) * u) < (p : ℝ) := by
              have h1 : ((⌊Real.exp ((m : ℝ) * u)⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
              push_cast at h1; linarith [Nat.lt_floor_add_one (Real.exp ((m : ℝ) * u))]
            have hp_le : (p : ℝ) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * u) :=
              (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.exp_pos _).le)
            have hlo : (m : ℝ) ≤ Real.log (p : ℝ) / u := (le_div_iff₀ hu_pos).mpr (by
              have h := Real.log_le_log (Real.exp_pos _) hp_gt.le; rwa [Real.log_exp] at h)
            have hhi : Real.log (p : ℝ) / u ≤ (m : ℝ) + 1 := (div_le_iff₀ hu_pos).mpr (by
              have h := Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le; rw [Real.log_exp] at h; push_cast at h; exact h)
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right
              (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (pow_le_pow_left₀ (by linarith) hhi 2)
                (sq_nonneg _) (Real.exp_pos _).le) (Nat.cast_nonneg p)
          calc ∑ p ∈ primeIoc (Real.exp ((m : ℝ) * u)) (Real.exp (((m + 1 : ℕ) : ℝ) * u)), _
              ≤ ∑ p ∈ primeIoc (Real.exp ((m : ℝ) * u)) (Real.exp (((m + 1 : ℕ) : ℝ) * u)),
                  (Real.exp (-2 * (m : ℝ)) * ((m : ℝ) + 1) ^ 2) * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
            _ = (Real.exp (-2 * (m : ℝ)) * ((m : ℝ) + 1) ^ 2) *
                  ∑ p ∈ primeIoc (Real.exp ((m : ℝ) * u)) (Real.exp (((m + 1 : ℕ) : ℝ) * u)), (1 : ℝ) / (p : ℝ) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (Real.exp (-2 * (m : ℝ)) * ((m : ℝ) + 1) ^ 2) * (7 / (m : ℝ)) :=
                mul_le_mul_of_nonneg_left (hslab_inv m hm1) (by positivity)
            _ = 7 * (((m : ℝ) + 1) ^ 2 / (m : ℝ) * Real.exp (-2 * (m : ℝ))) := by ring
            _ ≤ 7 * (4 * (1 / 2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left (hexp_dec m hm1) (by norm_num)
            _ = 28 * (1 / 2 : ℝ) ^ m := by ring
      _ = 28 * ∑ m ∈ Finset.Ico 1 M, (1 / 2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 28 := by linarith
  refine ⟨?_, h2nd⟩
  refine (Finset.sum_le_sum fun p hp => ?_).trans h2nd
  have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hp_gt : Real.exp u < (p : ℝ) := by
    have h1 : ((⌊Real.exp u⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
    push_cast at h1; linarith [Nat.lt_floor_add_one (Real.exp u)]
  have h1 : 1 ≤ Real.log (p : ℝ) / u := (one_le_div hu_pos).mpr (by
    have h := Real.log_le_log (Real.exp_pos u) hp_gt.le; rwa [Real.log_exp] at h)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith)) (Nat.cast_nonneg p)

/-! ## 3. Exact Prime Decomposition & Prime-Square Split -/

/-- **Exact BFH Prime Decomposition (`bfh_P_x_re_eq_walk_add_res`):**
`(P_x (bfhCutoff T s) (exp (-s)) (1/2 + i t)).re = lowPrimePoly T t + midWalkSum T j t + bfhPrimeRes T s j t`. -/
theorem bfh_P_x_re_eq_walk_add_res {T s : ℝ} {j : ℕ}
    (hk0 : 10 ≤ midK0 T) (hK : 10 ^ 7 ≤ midK T)
    (hK_ek0 : (midK T : ℝ) ≤ Real.exp (midK0 T : ℝ) / 1000)
    (_hj : j ≤ midK T)
    (hx_ge : Real.exp (Real.exp (((midK0 T + j : ℕ) : ℝ))) ≤ bfhCutoff T s) (t : ℝ) :
    (P_x (bfhCutoff T s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
      lowPrimePoly T t + midWalkSum T j t + bfhPrimeRes T s j t := by
  obtain ⟨hdisj, hdisj_low, _, _⟩ := shellP_properties hk0 hK hK_ek0
  have hPx_eq : (P_x (bfhCutoff T s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
      primeShellPoly (primeSet (bfhCutoff T s)) (bfhPrimeCoeff T s) t := by
    unfold P_x c_prime primeShellPoly bfhPrimeCoeff
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Complex.re_ofReal_mul, re_cpow_neg_half_add_it (primeSet_prime _ p hp).pos t]; ring
  have hwalk_eq : lowPrimePoly T t + midWalkSum T j t =
      primeShellPoly (primeSet (bfhCutoff T s)) (bfhWalkCoeff T j) t := by
    set Rj : Finset (Fin (midK T)) := Finset.univ.filter (fun r : Fin (midK T) => r.1 < j)
    set Uj : Finset ℕ := lowPrimes T ∪ Rj.biUnion (shellP T)
    have hUj_sub : Uj ⊆ primeSet (bfhCutoff T s) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hlo | hsh
      · obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hlo
        have hfl : ⌊Real.exp (Real.exp (midK0 T : ℝ))⌋₊ ≤ ⌊bfhCutoff T s⌋₊ :=
          Nat.floor_mono ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_add_right (midK0 T) j))).trans hx_ge)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, (Finset.mem_Icc.mp hIcc).2.trans hfl⟩, hpr⟩
      · obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hsh
        have hrj : r.1 < j := (Finset.mem_filter.mp hr).2
        have hpr_prime := primeIoc_prime _ _ p hpr
        have hfl : ⌊Real.exp (Real.exp (((midK0 T + r.1 + 1 : ℕ) : ℝ)))⌋₊ ≤ ⌊bfhCutoff T s⌋₊ :=
          Nat.floor_mono ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : midK0 T + r.1 + 1 ≤ midK0 T + j)))).trans hx_ge)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr_prime.two_le, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpr).1).2.trans hfl⟩, hpr_prime⟩
    have hzero_out : ∀ p ∈ primeSet (bfhCutoff T s), p ∉ Uj → bfhWalkCoeff T j p = 0 := fun p _ hp => by
      unfold bfhWalkCoeff
      have h1 : p ∉ lowPrimes T := fun h => hp (Finset.mem_union_left _ h)
      have h2 : ¬∃ r : Fin (midK T), r.1 < j ∧ p ∈ shellP T r := fun ⟨r, hrj, hpr⟩ =>
        hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrj⟩, hpr⟩))
      simp only [h1, h2, ↓reduceIte]
    have hsum_Uj : primeShellPoly (primeSet (bfhCutoff T s)) (bfhWalkCoeff T j) t =
        primeShellPoly Uj (bfhWalkCoeff T j) t := by
      unfold primeShellPoly; symm
      exact Finset.sum_subset hUj_sub fun p hp hnot => by rw [hzero_out p hp hnot, zero_div, zero_mul]
    rw [hsum_Uj]
    have hdisj_U : Disjoint (lowPrimes T) (Rj.biUnion (shellP T)) :=
      Finset.disjoint_right.mpr fun p hp => by
        obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hp
        exact Finset.disjoint_right.mp (hdisj_low r) hpr
    unfold primeShellPoly lowPrimePoly midWalkSum midWalkStep
    rw [Finset.sum_union hdisj_U]; congr 1
    · refine Finset.sum_congr rfl fun p hp => by unfold bfhWalkCoeff; simp only [hp, ↓reduceIte]
    · rw [← Finset.sum_filter, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj hne)]
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun p hpr => ?_
      have hnot_lo : p ∉ lowPrimes T := Finset.disjoint_right.mp (hdisj_low r) hpr
      have hex : ∃ r' : Fin (midK T), r'.1 < j ∧ p ∈ shellP T r' := ⟨r, (Finset.mem_filter.mp hr).2, hpr⟩
      unfold bfhWalkCoeff; simp only [hnot_lo, hex, ↓reduceIte]
  rw [hPx_eq, hwalk_eq]; unfold bfhPrimeRes primeShellPoly bfhResCoeff
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **BFH Prime-Square Split & Bounds (`bfh_Q_sq_re_split_and_bounds`):**
Exact split `(Q_sq_x ...).re = bfhSqLow T s t + bfhSqHigh T s t`, `|bfhSqLow T s t| ≤ 7 * (L_4 T + 24)`,
and tail prime-square variance `≤ 100 / L_2 T`. -/
theorem bfh_Q_sq_re_split_and_bounds {T s : ℝ}
    (hL2_e4 : Real.exp 4 ≤ L_2 T) (hL2_sq : L_2 T ≤ Real.sqrt (bfhCutoff T s))
    (hlam1 : 1 ≤ Real.exp (-s) * Real.log (bfhCutoff T s)) (t : ℝ) :
    (Q_sq_x (bfhCutoff T s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
      bfhSqLow T s t + bfhSqHigh T s t ∧
    |bfhSqLow T s t| ≤ 7 * (L_4 T + 24) ∧
    ∑ p ∈ primeIoc (L_2 T) (Real.sqrt (bfhCutoff T s)),
      ‖c_primeSq (bfhCutoff T s) (Real.exp (-s)) p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 100 / L_2 T := by
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos 4) hL2_e4
  have hL2_ge4 : 4 ≤ L_2 T := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hL2_e4
  set x : ℝ := bfhCutoff T s
  have hx_ge : 4 ≤ x := by
    have h2 : (4 : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (by norm_num) (hL2_ge4.trans hL2_sq) 2
    rw [Real.sq_sqrt (by unfold x bfhCutoff; positivity)] at h2; linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hc_bd : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ Real.sqrt x →
      ‖c_primeSq x (Real.exp (-s)) p‖ ≤ 7 := fun p hpr hp_le => by
    have hp2_le : (p : ℝ) ^ 2 ≤ x := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log x :=
      div_pos (mul_pos two_pos (Real.log_pos (by exact_mod_cast hpr.one_lt))) hlogx_pos
    have hu1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
      rw [div_le_one hlogx_pos]
      have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hpr.pos) 2) hp2_le
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlam_pos : 0 < Real.exp (-s) * Real.log x := by linarith
    have hw_nn : 0 ≤ w_lambda (Real.exp (-s) * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) := by
      rw [← g_lambda_mul_exp_neg]
      exact mul_nonneg (g_lambda_bounds hlam_pos hu0 hu1).1 (Real.exp_pos _).le
    have hw_le : w_lambda (Real.exp (-s) * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) ≤ 13 := by
      have h1 := w_lambda_le_uniform hlam_pos hu0 hu1
      have hZ1 := Z_lam_le_one_of_ge_one hlam1
      have hZ0 := Z_lam_nonneg hlam_pos
      have hprod : 2 * (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 2 := by nlinarith
      nlinarith
    unfold c_primeSq
    rw [b_delta_prime_sq_mul_rpow hpr hp2_le, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hw_nn]; linarith
  have hpart : primeSet (Real.sqrt x) = primeSet (L_2 T) ∪ primeIoc (L_2 T) (Real.sqrt x) := by
    have hfl : ⌊L_2 T⌋₊ ≤ ⌊Real.sqrt x⌋₊ := Nat.floor_mono hL2_sq
    ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h2, hle⟩, hpr⟩; by_cases h : p ≤ ⌊L_2 T⌋₊
      · exact Or.inl ⟨⟨h2, h⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, hle⟩, hpr⟩
    · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨_, hle⟩, hpr⟩)
      · exact ⟨⟨h2, hle.trans hfl⟩, hpr⟩
      · exact ⟨⟨hpr.two_le, hle⟩, hpr⟩
  have hdisj : Disjoint (primeSet (L_2 T)) (primeIoc (L_2 T) (Real.sqrt x)) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have ha := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold Q_sq_x bfhSqLow bfhSqHigh; rw [hpart, Finset.sum_union hdisj, Complex.add_re]
  · unfold bfhSqLow
    calc |(∑ p ∈ primeSet (L_2 T), c_primeSq x (Real.exp (-s)) p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re|
        ≤ ‖∑ p ∈ primeSet (L_2 T), c_primeSq x (Real.exp (-s)) p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑ p ∈ primeSet (L_2 T), ‖c_primeSq x (Real.exp (-s)) p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ primeSet (L_2 T), 7 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum fun p hp => by
          have hpr := primeSet_prime _ p hp
          have hp_le : (p : ℝ) ≤ Real.sqrt x :=
            ((Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le hL2_pos.le)).trans hL2_sq
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (pow_pos hpr.pos 2)]
          have hre : (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
          rw [hre, Nat.cast_pow, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg p), inv_eq_one_div]
          exact mul_le_mul_of_nonneg_right (hc_bd p hpr hp_le) (by positivity)
      _ = 7 * ∑ p ∈ primeSet (L_2 T), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 7 * (L_4 T + 24) := mul_le_mul_of_nonneg_left (sum_inv_prime_le_log_log_add hL2_e4) (by norm_num)
  · have hfl_ge2 : 2 ≤ ⌊L_2 T⌋₊ := Nat.le_floor (by norm_cast; linarith)
    have hL2_le_2fl : L_2 T ≤ 2 * (⌊L_2 T⌋₊ : ℝ) := by
      have h1 : L_2 T < (⌊L_2 T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (2 : ℝ) ≤ (⌊L_2 T⌋₊ : ℝ) := by exact_mod_cast hfl_ge2
      linarith
    calc ∑ p ∈ primeIoc (L_2 T) (Real.sqrt x), ‖c_primeSq x (Real.exp (-s)) p‖ ^ 2 / ((p : ℝ) ^ 2)
        ≤ ∑ p ∈ primeIoc (L_2 T) (Real.sqrt x), 49 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := Finset.sum_le_sum fun p hp => by
          have hpr := primeIoc_prime _ _ p hp
          have hp_le : (p : ℝ) ≤ Real.sqrt x :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le (Real.sqrt_nonneg _))
          have hsq : ‖c_primeSq x (Real.exp (-s)) p‖ ^ 2 ≤ 49 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hc_bd p hpr hp_le) 2; norm_num at this; exact this
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = 49 * ∑ p ∈ primeIoc (L_2 T) (Real.sqrt x), (1 : ℝ) / ((p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 49 * ∑ n ∈ Finset.Ioc ⌊L_2 T⌋₊ ⌊Real.sqrt x⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 49 * (1 / (⌊L_2 T⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le (by omega)) (by norm_num)
      _ ≤ 100 / L_2 T := by
          rw [show 49 * (1 / (⌊L_2 T⌋₊ : ℝ)) = 49 / (⌊L_2 T⌋₊ : ℝ) by ring,
            div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hL2_pos]; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `ShellBFHDecomp`: exercises `sum_inv_prime_tail_exp_le`
at `u = 2`, `x = exp 4`. -/
example :
    ∑ p ∈ primeIoc (Real.exp 2) (Real.exp 4), Real.exp (-2 * (Real.log (p : ℝ) / 2)) / (p : ℝ) ≤ 28 :=
  (sum_inv_prime_tail_exp_le (u := 2) (x := Real.exp 4) le_rfl (Real.exp_le_exp.mpr (by norm_num))).1

end BallotBessel.OmniSqrt2
