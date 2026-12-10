/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HardGapBarrier1.ShellLowerBound.T3D_LargeSieve2Class
import HardGapBarrier1.ShellLowerBound.T3D_PrimeFourthMoment
import HardGapBarrier1.ShellLowerBound.T3D_TotientSecondMoment
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Prime-Pair Sieve & Fourth-Moment Totient Bounds (`LinearSievePairs`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) arithmetic foundation for
Pilatte (`arXiv:2310.19357`) Appendix C `Lemma C.2`:
1. `sigma1_div_self_le_div_totient`: `∑_{d ∣ m} 1 / d ≤ m / φ(m)` for every `m ≥ 1`.
2. `sum_div_totient_pow_four_le` & `sum_sigma1_div_totient_sq_le`:
   `∑_{m=1}^M ((∑_{d ∣ m} 1 / d) * (m / φ(m)))² ≤ ∑_{m=1}^M (m / φ(m))⁴ ≤ exp 64 * M`.
3. `div_totient_dvd_le` & `div_totient_mul_le`: monotonicity & submultiplicativity of `n / φ(n)`.
4. `linear_prime_pair_count_le`: two-class additive large-sieve upper bound on prime pairs
   `(p₁, p₂)` solving `n₁ p₁ - n₂ p₂ = r` with `n₁ p₁ ∈ (U / 2, U]` and `p₁, p₂ > Q`, proved
   directly from `T3D_LargeSieve2Class.large_sieve_squarefree_avoid` and
   `T3D_PrimeFourthMoment.lower_bound_L_two_class`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-! ## Part 1: Divisor-Sum & Fourth-Moment Totient Bounds -/

/-- Partial geometric sum `∑ e ∈ Finset.range N, r^e ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
private lemma sum_range_geom_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ e ∈ Finset.range N, r ^ e ≤ 1 / (1 - r) := by
  have hgeom := geom_sum_mul r N
  have hsub_pos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hsub_pos]
  have hpow_nn : 0 ≤ r ^ N := pow_nonneg hr0 N
  linarith [show (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N by linarith]

/-- Elementary divisor-sum bound: `σ₁(m) / m = ∑_{d ∣ m} 1 / d ≤ m / φ(m)` for all `m ≥ 1`. -/
theorem sigma1_div_self_le_div_totient {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) ≤ (m : ℝ) / (m.totient : ℝ) := by
  rw [PaperLib.SmoothNumbers.Nat.div_totient_eq_prod_primeFactors hm.ne']
  let B := Fintype.piFinset (fun p : m.primeFactors => Finset.range (m.factorization p.1 + 1))
  let ψ : ℕ → (m.primeFactors → ℕ) := fun d p => d.factorization p.1
  have hψ_maps : ∀ d ∈ m.divisors, ψ d ∈ B := fun d hd => by
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hd_ne : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hm)
    refine Fintype.mem_piFinset.mpr fun p => Finset.mem_range.mpr ?_
    exact Nat.lt_succ_of_le ((Nat.factorization_le_iff_dvd hd_ne hm.ne').mpr hdvd p.1)
  have hψ_inj : Set.InjOn ψ (m.divisors : Set ℕ) := by
    intro d₁ h1 d₂ h2 heq
    obtain ⟨hd1, _⟩ := Nat.mem_divisors.mp (Finset.mem_coe.mp h1)
    obtain ⟨hd2, _⟩ := Nat.mem_divisors.mp (Finset.mem_coe.mp h2)
    have h1_ne : d₁ ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd1 hm)
    have h2_ne : d₂ ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd2 hm)
    refine Nat.eq_of_factorization_eq h1_ne h2_ne fun p => ?_
    by_cases hpm : p ∈ m.primeFactors
    · exact congrFun heq ⟨p, hpm⟩
    · have hm0 : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Nat.support_factorization m ▸ hpm)
      have h10 : d₁.factorization p ≤ m.factorization p :=
        (Nat.factorization_le_iff_dvd h1_ne hm.ne').mpr hd1 p
      have h20 : d₂.factorization p ≤ m.factorization p :=
        (Nat.factorization_le_iff_dvd h2_ne hm.ne').mpr hd2 p
      omega
  have hterm : ∀ d ∈ m.divisors,
      (1 : ℝ) / (d : ℝ) = ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (ψ d p) := fun d hd => by
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hd_ne : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hm)
    have hd_sub : d.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hdvd hm.ne'
    have hd_fac : (d : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (d.factorization p) := by
      have h1 := Nat.prod_factorization_pow_eq_self hd_ne
      rw [Finsupp.prod, Nat.support_factorization] at h1
      have h2 : ∏ p ∈ m.primeFactors, p ^ (d.factorization p) =
          ∏ p ∈ d.primeFactors, p ^ (d.factorization p) := by
        symm; refine Finset.prod_subset hd_sub fun p _ hnot => ?_
        have : d.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (Nat.support_factorization d ▸ hnot)
        rw [this, pow_zero]
      calc (d : ℝ) = ((∏ p ∈ m.primeFactors, p ^ (d.factorization p) : ℕ) : ℝ) := by
              exact_mod_cast (h2.trans h1).symm
        _ = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (d.factorization p) := by
              rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ => Nat.cast_pow _ _
    rw [hd_fac, ← Finset.prod_coe_sort, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [one_div, inv_pow]
  calc ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ)
      = ∑ d ∈ m.divisors, ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (ψ d p) :=
        Finset.sum_congr rfl hterm
    _ = ∑ e ∈ m.divisors.image ψ, ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) :=
        (Finset.sum_image (f := fun e : m.primeFactors → ℕ =>
          ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p)) hψ_inj).symm
    _ ≤ ∑ e ∈ B, ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he; exact hψ_maps d hd)
          fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    _ = ∏ p : m.primeFactors, ∑ e ∈ Finset.range (m.factorization p.1 + 1),
          ((1 : ℝ) / (p.1 : ℝ)) ^ e := by
        dsimp only [B]
        exact (Finset.prod_univ_sum
          (t := fun p : m.primeFactors => Finset.range (m.factorization p.1 + 1))
          (f := fun (p : m.primeFactors) (e : ℕ) => ((1 : ℝ) / (p.1 : ℝ)) ^ e)).symm
    _ ≤ ∏ p : m.primeFactors, (p.1 : ℝ) / ((p.1 : ℝ) - 1) := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
        have hpr := Nat.prime_of_mem_primeFactors p.2
        have hp_gt1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hpr.one_lt
        have hlt1 : (1 : ℝ) / (p.1 : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp_gt1
        refine (sum_range_geom_le' (by positivity) hlt1 _).trans_eq ?_
        field_simp [(by linarith : (p.1 : ℝ) ≠ 0), (by linarith : (p.1 : ℝ) - 1 ≠ 0)]
    _ = ∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
        Finset.prod_coe_sort m.primeFactors (fun p => (p : ℝ) / ((p : ℝ) - 1))

/-- Elementary fourth-power prime inequality: `(p / (p - 1))⁴ ≤ 1 + 32 / p` for all `p ≥ 2`. -/
private lemma prime_ratio_pow_four_le {p : ℝ} (hp : 2 ≤ p) :
    (p / (p - 1)) ^ 4 ≤ 1 + 32 / p := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  rw [div_pow, one_add_div hp_pos.ne', div_le_div_iff₀ (pow_pos hp1_pos 4) hp_pos]
  set t : ℝ := p - 2
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hpoly : (p + 32) * (p - 1) ^ 4 - p ^ 5 =
      28 * t ^ 4 + 102 * t ^ 3 + 128 * t ^ 2 + 57 * t + 2 := by
    dsimp only [t]; ring
  have hnn : 0 ≤ 28 * t ^ 4 + 102 * t ^ 3 + 128 * t ^ 2 + 57 * t + 2 := by positivity
  linarith

/-- Fourth moment of `m / φ(m)` on `Icc 1 M`: `∑_{m=1}^M (m / φ(m))⁴ ≤ exp 64 * M`. -/
theorem sum_div_totient_pow_four_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) / (m.totient : ℝ)) ^ 4 ≤ Real.exp 64 * (M : ℝ) := by
  have hstep1 : ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) / (m.totient : ℝ)) ^ 4 ≤
      ∑ m ∈ Finset.Icc 1 M, ∑ a ∈ m.divisors.filter Squarefree, (32 : ℝ) ^ a.primeFactors.card / (a : ℝ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_ne : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [PaperLib.SmoothNumbers.Nat.div_totient_eq_prod_primeFactors hm_ne, ← Finset.prod_pow]
    calc ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 4
        ≤ ∏ p ∈ m.primeFactors, (1 + 32 / (p : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact prime_ratio_pow_four_le hp2
      _ = ∑ a ∈ m.divisors.filter Squarefree, (32 : ℝ) ^ a.primeFactors.card / (a : ℝ) :=
          PaperLib.SmoothNumbers.Nat.prod_primeFactors_one_add_div_eq_sum_filter_squarefree 32 hm_ne
  have hswap : ∑ m ∈ Finset.Icc 1 M, ∑ a ∈ m.divisors.filter Squarefree, (32 : ℝ) ^ a.primeFactors.card / (a : ℝ) ≤
      (M : ℝ) * ∑ a ∈ (Finset.Icc 1 M).filter Squarefree, (32 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2 := by
    have hrew : ∀ m ∈ Finset.Icc 1 M,
        ∑ a ∈ m.divisors.filter Squarefree, (32 : ℝ) ^ a.primeFactors.card / (a : ℝ) =
          ∑ a ∈ (Finset.Icc 1 M).filter Squarefree,
            if a ∣ m then (32 : ℝ) ^ a.primeFactors.card / (a : ℝ) else 0 := fun m hm => by
      have hmI := Finset.mem_Icc.mp hm
      have hsub : m.divisors.filter Squarefree ⊆ (Finset.Icc 1 M).filter Squarefree := fun a ha => by
        have ⟨hd, hsq⟩ := Finset.mem_filter.mp ha
        have ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hdvd (by omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, (Nat.le_of_dvd (by omega) hdvd).trans hmI.2⟩, hsq⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun a ha => by
          have hdvd : a ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
          simp [hdvd]
      · intro a ha hnot
        have hndvd : ¬ a ∣ m := fun hdvd => hnot (Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, (Finset.mem_filter.mp ha).2⟩)
        simp [hndvd]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha_pos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 1 M).filter (fun m => a ∣ m)).card ≤ M / a := by
      have hinj : Set.InjOn (fun m => m / a) (((Finset.Icc 1 M).filter (fun m => a ∣ m) : Finset ℕ) : Set ℕ) := by
        intro m₁ h1 m₂ h2 hdiv
        dsimp only at hdiv
        rw [← Nat.div_mul_cancel (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2,
          ← Nat.div_mul_cancel (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2, hdiv]
      have hsub : ((Finset.Icc 1 M).filter (fun m => a ∣ m)).image (fun m => m / a) ⊆ Finset.Icc 1 (M / a) := fun k hk => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Finset.mem_filter.mp hm).2) ha_pos,
          Nat.div_le_div_right hI.2⟩
      calc _ = (((Finset.Icc 1 M).filter (fun m => a ∣ m)).image (fun m => m / a)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (M / a)).card := Finset.card_le_card hsub
        _ = M / a := by simp
    have hle_r : (((Finset.Icc 1 M).filter (fun m => a ∣ m)).card : ℝ) ≤ (M : ℝ) / (a : ℝ) :=
      (Nat.cast_le.mpr hcard).trans ((le_div_iff₀ (Nat.cast_pos.mpr ha_pos)).mpr (by exact_mod_cast Nat.div_mul_le_self M a))
    calc (((Finset.Icc 1 M).filter (fun m => a ∣ m)).card : ℝ) * ((32 : ℝ) ^ a.primeFactors.card / (a : ℝ))
        ≤ ((M : ℝ) / (a : ℝ)) * ((32 : ℝ) ^ a.primeFactors.card / (a : ℝ)) :=
          mul_le_mul_of_nonneg_right hle_r (by positivity)
      _ = (M : ℝ) * ((32 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2) := by ring
  have heuler : ∑ a ∈ (Finset.Icc 1 M).filter Squarefree, (32 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2 ≤
      Real.exp 64 := by
    let P := (Finset.Icc 1 M).filter Nat.Prime
    have hsub : ((Finset.Icc 1 M).filter Squarefree).image Nat.primeFactors ⊆ P.powerset := fun s hs => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      refine Finset.mem_powerset.mpr fun p hp => Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
          (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans haI.2⟩,
         Nat.prime_of_mem_primeFactors hp⟩
    have hinj : Set.InjOn Nat.primeFactors (((Finset.Icc 1 M).filter Squarefree : Finset ℕ) : Set ℕ) := by
      intro a₁ h1 a₂ h2 heq
      rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2, heq]
    have hterm : ∀ a ∈ (Finset.Icc 1 M).filter Squarefree,
        (32 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2 = ∏ p ∈ a.primeFactors, ((32 : ℝ) / (p : ℝ) ^ 2) := fun a ha => by
      have hprod := Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow, ← Nat.cast_prod, hprod]
    have hinv_sq : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
      have hP_sub : P ⊆ Finset.Ioc 0 M := fun p hp => by
        have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩
      calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ n ∈ Finset.Ioc 0 M, (1 : ℝ) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => by positivity
        _ ≤ 2 := sum_Ioc_zero_inv_sq_le_two M
    calc ∑ a ∈ (Finset.Icc 1 M).filter Squarefree, (32 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2
        = ∑ a ∈ (Finset.Icc 1 M).filter Squarefree, ∏ p ∈ a.primeFactors, ((32 : ℝ) / (p : ℝ) ^ 2) :=
          Finset.sum_congr rfl hterm
      _ = ∑ s ∈ ((Finset.Icc 1 M).filter Squarefree).image Nat.primeFactors, ∏ p ∈ s, ((32 : ℝ) / (p : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun s : Finset ℕ => ∏ p ∈ s, ((32 : ℝ) / (p : ℝ) ^ 2)) hinj).symm
      _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, ((32 : ℝ) / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ p ∈ P, (1 + (32 : ℝ) / (p : ℝ) ^ 2) := (Finset.prod_one_add _).symm
      _ ≤ ∏ p ∈ P, Real.exp ((32 : ℝ) / (p : ℝ) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
            linarith [Real.add_one_le_exp ((32 : ℝ) / (p : ℝ) ^ 2)]
      _ = Real.exp (32 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) := by
          rw [← Real.exp_sum, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Real.exp 64 := Real.exp_le_exp.mpr (by linarith)
  calc ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) / (m.totient : ℝ)) ^ 4
      ≤ (M : ℝ) * ∑ a ∈ (Finset.Icc 1 M).filter Squarefree, (32 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2 :=
        hstep1.trans hswap
    _ ≤ (M : ℝ) * Real.exp 64 := mul_le_mul_of_nonneg_left heuler (Nat.cast_nonneg M)
    _ = Real.exp 64 * (M : ℝ) := by ring

/-- Second moment of `σ₁(m) / φ(m) = (∑_{d ∣ m} 1 / d) * (m / φ(m))` on `Icc 1 M`. -/
theorem sum_sigma1_div_totient_sq_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M,
        ((∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ)) * ((m : ℝ) / (m.totient : ℝ))) ^ 2 ≤
      Real.exp 64 * (M : ℝ) := by
  refine (Finset.sum_le_sum fun m hm => ?_).trans (sum_div_totient_pow_four_le M)
  have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
  have hsig := sigma1_div_self_le_div_totient hm_pos
  have hnn1 : 0 ≤ ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hnn2 : 0 ≤ (m : ℝ) / (m.totient : ℝ) := by positivity
  calc ((∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ)) * ((m : ℝ) / (m.totient : ℝ))) ^ 2
      ≤ (((m : ℝ) / (m.totient : ℝ)) * ((m : ℝ) / (m.totient : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hnn1 hnn2) (mul_le_mul_of_nonneg_right hsig hnn2) 2
    _ = ((m : ℝ) / (m.totient : ℝ)) ^ 4 := by ring

/-- Helper: finite product of reals `≥ 1` is `≥ 1`. -/
private lemma one_le_prod_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Divisibility monotonicity of `n / φ(n)`: if `a ∣ b` and `b ≠ 0`, then `a / φ(a) ≤ b / φ(b)`. -/
lemma div_totient_dvd_le {a b : ℕ} (hdvd : a ∣ b) (hb : b ≠ 0) :
    (a : ℝ) / (a.totient : ℝ) ≤ (b : ℝ) / (b.totient : ℝ) := by
  have ha : a ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hb))
  rw [PaperLib.SmoothNumbers.Nat.div_totient_eq_prod_primeFactors ha,
    PaperLib.SmoothNumbers.Nat.div_totient_eq_prod_primeFactors hb]
  have hsub : a.primeFactors ⊆ b.primeFactors := Nat.primeFactors_mono hdvd hb
  rw [← Finset.prod_sdiff hsub]
  have h1 : 1 ≤ ∏ p ∈ b.primeFactors \ a.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
    one_le_prod_real fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
        by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
      rw [one_le_div (by linarith)]; linarith
  have ha_nn : 0 ≤ ∏ p ∈ a.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by linarith) (by linarith)
  exact le_mul_of_one_le_left ha_nn h1

/-- Submultiplicativity of `n / φ(n)`: `(a * b) / φ(a * b) ≤ (a / φ(a)) * (b / φ(b))`. -/
lemma div_totient_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a * b : ℕ) : ℝ) / ((a * b).totient : ℝ) ≤
      ((a : ℝ) / (a.totient : ℝ)) * ((b : ℝ) / (b.totient : ℝ)) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [PaperLib.SmoothNumbers.Nat.div_totient_eq_prod_primeFactors hab,
    PaperLib.SmoothNumbers.Nat.div_totient_eq_prod_primeFactors ha,
    PaperLib.SmoothNumbers.Nat.div_totient_eq_prod_primeFactors hb,
    Nat.primeFactors_mul ha hb]
  have hprod_ge1 : (1 : ℝ) ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
    one_le_prod_real fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
        by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le
      rw [one_le_div (by linarith)]; linarith
  have hmul_eq := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors)
    (f := fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))
  have hun_nn : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        rcases Finset.mem_union.mp hp with h | h <;>
          exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
      exact div_nonneg (by linarith) (by linarith)
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
          (∏ p ∈ a.primeFactors ∩ b.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) :=
        le_mul_of_one_le_right hun_nn hprod_ge1
    _ = _ := hmul_eq

/-! ## Part 2: Two-Class Linear Prime-Pair Sieve (`linear_prime_pair_count_le`) -/

/-- Existence and uniqueness of a linear congruence solution `a * s + c ≡ 0 [ZMOD q]` in `range q`
when `q` is prime and `¬ q ∣ a`. -/
private lemma card_linear_congr_mod_prime {q a : ℕ} (hq : q.Prime) (hndvd : ¬ q ∣ a) (c : ℤ) :
    ((Finset.range q).filter (fun s : ℕ => (q : ℤ) ∣ ((a : ℤ) * (s : ℤ) + c))).card = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have ha_ne : (a : ZMod q) ≠ 0 := by
    intro h; exact hndvd ((ZMod.natCast_eq_zero_iff a q).mp h)
  let s₀ : ℕ := (-(c : ZMod q) * (a : ZMod q)⁻¹).val
  have hs₀_lt : s₀ < q := ZMod.val_lt _
  have hiff : ∀ s ∈ Finset.range q,
      (q : ℤ) ∣ ((a : ℤ) * (s : ℤ) + c) ↔ s = s₀ := fun s hs => by
    have hs_lt : s < q := Finset.mem_range.mp hs
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    constructor
    · intro h0
      have h1 : (s : ZMod q) = -(c : ZMod q) * (a : ZMod q)⁻¹ := by
        have hmul : (a : ZMod q) * (s : ZMod q) = -(c : ZMod q) := eq_neg_of_add_eq_zero_left h0
        calc (s : ZMod q) = (a : ZMod q)⁻¹ * ((a : ZMod q) * (s : ZMod q)) := by
                rw [← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul]
          _ = (a : ZMod q)⁻¹ * (-(c : ZMod q)) := by rw [hmul]
          _ = -(c : ZMod q) * (a : ZMod q)⁻¹ := mul_comm _ _
      have hv := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt hs_lt] at hv
    · rintro rfl
      have hcast : (s₀ : ZMod q) = -(c : ZMod q) * (a : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
      rw [hcast, mul_comm (-(c : ZMod q)), ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul, neg_add_cancel]
  have hfilt : (Finset.range q).filter (fun s : ℕ => (q : ℤ) ∣ ((a : ℤ) * (s : ℤ) + c)) = {s₀} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨hs, h⟩; exact (hiff s hs).mp h
    · rintro rfl; exact ⟨Finset.mem_range.mpr hs₀_lt, (hiff s₀ (Finset.mem_range.mpr hs₀_lt)).mpr rfl⟩
  rw [hfilt, Finset.card_singleton]

/-- Exact forbidden-class cardinality for `n₂ * s + c₁ ≡ 0` or `n₁ * s + c₂ ≡ 0 (mod q)` when
`n₁ * c₁ - n₂ * c₂ = r` and `n₁, n₂, r` are pairwise coprime. -/
private lemma card_bad_linear_pair {n₁ n₂ r q : ℕ} {c₁ c₂ : ℤ}
    (hq : q.Prime) (hcop12 : Nat.Coprime n₁ n₂) (hcop1r : Nat.Coprime n₁ r)
    (hcop2r : Nat.Coprime n₂ r) (hrel : (n₁ : ℤ) * c₁ - (n₂ : ℤ) * c₂ = (r : ℤ)) :
    ((Finset.range q).filter (fun s : ℕ =>
        (q : ℤ) ∣ ((n₂ : ℤ) * (s : ℤ) + c₁) ∨ (q : ℤ) ∣ ((n₁ : ℤ) * (s : ℤ) + c₂))).card =
      omega2 (n₁ * n₂ * r) q := by
  let S₁ := (Finset.range q).filter (fun s : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) * (s : ℤ) + c₁))
  let S₂ := (Finset.range q).filter (fun s : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) * (s : ℤ) + c₂))
  have hun : (Finset.range q).filter (fun s : ℕ =>
        (q : ℤ) ∣ ((n₂ : ℤ) * (s : ℤ) + c₁) ∨ (q : ℤ) ∣ ((n₁ : ℤ) * (s : ℤ) + c₂)) = S₁ ∪ S₂ := by
    ext s; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_union]; tauto
  rw [hun]; unfold omega2
  have hq_mul : q ∣ n₁ * n₂ * r ↔ q ∣ n₁ ∨ q ∣ n₂ ∨ q ∣ r := by
    rw [hq.dvd_mul, hq.dvd_mul]; tauto
  by_cases hq1 : q ∣ n₁
  · have hq_m : q ∣ n₁ * n₂ * r := hq_mul.mpr (Or.inl hq1)
    simp only [hq_m, ↓reduceIte]
    have hnd2 : ¬ q ∣ n₂ := fun h => hq.not_dvd_one (hcop12.gcd_eq_one ▸ Nat.dvd_gcd hq1 h)
    have hndr : ¬ q ∣ r := fun h => hq.not_dvd_one (hcop1r.gcd_eq_one ▸ Nat.dvd_gcd hq1 h)
    have hS2_empty : S₂ = ∅ := by
      ext s; simp only [S₂, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hdvd
      have hq1z : (q : ℤ) ∣ (n₁ : ℤ) := Int.natCast_dvd_natCast.mpr hq1
      have hqc2 : (q : ℤ) ∣ c₂ := by
        have h1 : (q : ℤ) ∣ (n₁ : ℤ) * (s : ℤ) := dvd_mul_of_dvd_left hq1z _
        simpa using dvd_sub hdvd h1
      have hqr : (q : ℤ) ∣ (r : ℤ) := by
        rw [← hrel]; exact dvd_sub (dvd_mul_of_dvd_left hq1z c₁) (dvd_mul_of_dvd_right hqc2 (n₂ : ℤ))
      exact hndr (Int.natCast_dvd_natCast.mp hqr)
    rw [hS2_empty, Finset.union_empty]
    exact card_linear_congr_mod_prime hq hnd2 c₁
  · by_cases hq2 : q ∣ n₂
    · have hq_m : q ∣ n₁ * n₂ * r := hq_mul.mpr (Or.inr (Or.inl hq2))
      simp only [hq_m, ↓reduceIte]
      have hndr : ¬ q ∣ r := fun h => hq.not_dvd_one (hcop2r.gcd_eq_one ▸ Nat.dvd_gcd hq2 h)
      have hS1_empty : S₁ = ∅ := by
        ext s; simp only [S₁, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hdvd
        have hq2z : (q : ℤ) ∣ (n₂ : ℤ) := Int.natCast_dvd_natCast.mpr hq2
        have hqc1 : (q : ℤ) ∣ c₁ := by
          have h1 : (q : ℤ) ∣ (n₂ : ℤ) * (s : ℤ) := dvd_mul_of_dvd_left hq2z _
          simpa using dvd_sub hdvd h1
        have hqr : (q : ℤ) ∣ (r : ℤ) := by
          rw [← hrel]; exact dvd_sub (dvd_mul_of_dvd_right hqc1 (n₁ : ℤ)) (dvd_mul_of_dvd_left hq2z c₂)
        exact hndr (Int.natCast_dvd_natCast.mp hqr)
      rw [hS1_empty, Finset.empty_union]
      exact card_linear_congr_mod_prime hq hq1 c₂
    · have h1 : S₁.card = 1 := card_linear_congr_mod_prime hq hq2 c₁
      have h2 : S₂.card = 1 := card_linear_congr_mod_prime hq hq1 c₂
      by_cases hqr : q ∣ r
      · have hq_m : q ∣ n₁ * n₂ * r := hq_mul.mpr (Or.inr (Or.inr hqr))
        simp only [hq_m, ↓reduceIte]
        have heq : S₁ = S₂ := by
          ext s; simp only [S₁, S₂, Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          have hqrz : (q : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr hqr
          have hid : (n₁ : ℤ) * ((n₂ : ℤ) * (s : ℤ) + c₁) - (n₂ : ℤ) * ((n₁ : ℤ) * (s : ℤ) + c₂) = (r : ℤ) := by
            linarith [hrel]
          have hq1_cop : IsCoprime (q : ℤ) (n₁ : ℤ) := (hq.coprime_iff_not_dvd.mpr hq1).isCoprime
          have hq2_cop : IsCoprime (q : ℤ) (n₂ : ℤ) := (hq.coprime_iff_not_dvd.mpr hq2).isCoprime
          constructor
          · intro h
            have hmul : (q : ℤ) ∣ (n₂ : ℤ) * ((n₁ : ℤ) * (s : ℤ) + c₂) := by
              have hsub := dvd_sub (dvd_mul_of_dvd_right h (n₁ : ℤ)) hqrz
              rwa [show (n₁ : ℤ) * ((n₂ : ℤ) * (s : ℤ) + c₁) - (r : ℤ) =
                (n₂ : ℤ) * ((n₁ : ℤ) * (s : ℤ) + c₂) by linarith] at hsub
            exact hq2_cop.dvd_of_dvd_mul_left hmul
          · intro h
            have hmul : (q : ℤ) ∣ (n₁ : ℤ) * ((n₂ : ℤ) * (s : ℤ) + c₁) := by
              have hadd := dvd_add (dvd_mul_of_dvd_right h (n₂ : ℤ)) hqrz
              rwa [show (n₂ : ℤ) * ((n₁ : ℤ) * (s : ℤ) + c₂) + (r : ℤ) =
                (n₁ : ℤ) * ((n₂ : ℤ) * (s : ℤ) + c₁) by linarith] at hadd
            exact hq1_cop.dvd_of_dvd_mul_left hmul
        rw [heq, Finset.union_idempotent, h2]
      · have hq_m : ¬ q ∣ n₁ * n₂ * r := by rw [hq_mul]; tauto
        simp only [hq_m, ↓reduceIte]
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun s hs1 hs2 => by
          have hd1 := (Finset.mem_filter.mp hs1).2
          have hd2 := (Finset.mem_filter.mp hs2).2
          have hqr' : (q : ℤ) ∣ (r : ℤ) := by
            have hid : (n₁ : ℤ) * ((n₂ : ℤ) * (s : ℤ) + c₁) -
                (n₂ : ℤ) * ((n₁ : ℤ) * (s : ℤ) + c₂) = (r : ℤ) := by linarith [hrel]
            rw [← hid]
            exact dvd_sub (dvd_mul_of_dvd_right hd1 (n₁ : ℤ)) (dvd_mul_of_dvd_right hd2 (n₂ : ℤ))
          exact hqr (Int.natCast_dvd_natCast.mp hqr')
        rw [Finset.card_union_of_disjoint hdisj, h1, h2]

set_option maxHeartbeats 600000 in
/-- **Linear Prime-Pair Sieve (`linear_prime_pair_count_le`):**
For pairwise coprime `n₁, n₂, r ≥ 1`, sieve level `Q ≥ 2`, and `U > 0`, any finite set `S` of prime
pairs `(p₁, p₂)` with `Q < p₁`, `Q < p₂`, `n₁ * p₁ = n₂ * p₂ + r`, and `n₁ * p₁ ∈ (U / 2, U]` obeys:
`S.card ≤ 4 * (U / (n₁ n₂) + 2 + Q² H_{Q²}) / (log Q)² * (n₁/φ(n₁)) * (n₂/φ(n₂)) * (r/φ(r))`. -/
theorem linear_prime_pair_count_le {n₁ n₂ r Q : ℕ} {U : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hQ : 2 ≤ Q) (hU : 0 < U)
    (hcop12 : Nat.Coprime n₁ n₂) (hcop1r : Nat.Coprime n₁ r) (hcop2r : Nat.Coprime n₂ r)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1.Prime ∧ p.2.Prime ∧ Q < p.1 ∧ Q < p.2 ∧
      n₁ * p.1 = n₂ * p.2 + r ∧ U / 2 < ((n₁ * p.1 : ℕ) : ℝ) ∧ ((n₁ * p.1 : ℕ) : ℝ) ≤ U) :
    (S.card : ℝ) ≤
      (4 * (U / ((n₁ : ℝ) * (n₂ : ℝ)) + 2 + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ))) /
        (Real.log (Q : ℝ)) ^ 2 *
        ((n₁ : ℝ) / (n₁.totient : ℝ)) * ((n₂ : ℝ) / (n₂.totient : ℝ)) * ((r : ℝ) / (r.totient : ℝ)) := by
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hhar_nn : (0 : ℝ) ≤ (harmonic (Q ^ 2) : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ harmonic (Q ^ 2) by unfold harmonic; positivity)
  rcases S.eq_empty_or_nonempty with rfl | ⟨⟨p₁₀, p₂₀⟩, hp₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  -- Extract parity `Even (n₁ * n₂ * r)` from witness `(p₁₀, p₂₀) ∈ S`
  have hspec₀ := hS (p₁₀, p₂₀) hp₀
  have hp₁₀_odd : p₁₀ % 2 = 1 :=
    Nat.Prime.eq_two_or_odd hspec₀.1 |>.resolve_left (by omega)
  have hp₂₀_odd : p₂₀ % 2 = 1 :=
    Nat.Prime.eq_two_or_odd hspec₀.2.1 |>.resolve_left (by omega)
  set m' : ℕ := n₁ * n₂ * r
  have hm'_pos : 0 < m' := Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hr
  have hm'_even : Even m' := by
    rw [even_iff_two_dvd]
    have hmod := congrArg (· % 2) hspec₀.2.2.2.2.1
    have hL : (n₁ * p₁₀) % 2 = n₁ % 2 := by
      rw [Nat.mul_mod, hp₁₀_odd, mul_one, Nat.mod_mod]
    have hR : (n₂ * p₂₀ + r) % 2 = (n₂ % 2 + r % 2) % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, hp₂₀_odd, mul_one, Nat.mod_mod]
    rw [hL, hR] at hmod
    by_cases h1 : n₁ % 2 = 0
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h1) n₂) r
    · by_cases h2 : n₂ % 2 = 0
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h2) n₁) r
      · have hr0 : r % 2 = 0 := by omega
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hr0) (n₁ * n₂)
  -- Affine parameterization `p₁ = n₂ * (x - 1) + a₀`, `p₂ = n₁ * (x - 1) + b₀` with `x = p₁ / n₂ + 1`
  set a₀ : ℕ := p₁₀ % n₂
  have ha₀_lt : a₀ < n₂ := Nat.mod_lt p₁₀ hn₂
  have ha₀_eq : ∀ p ∈ S, p.1 % n₂ = a₀ := fun p hp => by
    have hsp := hS p hp
    have hmod1 : n₁ * p.1 ≡ n₁ * p₁₀ [MOD n₂] := by
      rw [hsp.2.2.2.2.1, hspec₀.2.2.2.2.1, Nat.ModEq, Nat.mul_add_mod, Nat.mul_add_mod]
    have hmod2 : p.1 ≡ p₁₀ [MOD n₂] := Nat.ModEq.cancel_left_of_coprime hcop12.symm hmod1
    exact hmod2
  have hdvd_n₂ : (n₂ : ℤ) ∣ ((n₁ : ℤ) * (a₀ : ℤ) - (r : ℤ)) := by
    have hdiv := Nat.div_add_mod p₁₀ n₂
    have heq : (n₁ : ℤ) * (a₀ : ℤ) - (r : ℤ) = (n₂ : ℤ) * ((p₂₀ : ℤ) - (n₁ : ℤ) * ((p₁₀ / n₂ : ℕ) : ℤ)) := by
      have h1 : (n₁ : ℤ) * (p₁₀ : ℤ) = (n₂ : ℤ) * (p₂₀ : ℤ) + (r : ℤ) := by exact_mod_cast hspec₀.2.2.2.2.1
      have h2 : (n₂ : ℤ) * ((p₁₀ / n₂ : ℕ) : ℤ) + (a₀ : ℤ) = (p₁₀ : ℤ) := by exact_mod_cast hdiv
      linear_combination h1 + (n₁ : ℤ) * h2
    exact ⟨(p₂₀ : ℤ) - (n₁ : ℤ) * ((p₁₀ / n₂ : ℕ) : ℤ), heq⟩
  obtain ⟨b₀, hb₀⟩ := hdvd_n₂
  let c₁ : ℤ := (a₀ : ℤ) - (n₂ : ℤ)
  let c₂ : ℤ := b₀ - (n₁ : ℤ)
  have hrel : (n₁ : ℤ) * c₁ - (n₂ : ℤ) * c₂ = (r : ℤ) := by
    dsimp only [c₁, c₂]; linarith [hb₀]
  have hparam : ∀ p ∈ S,
      let x : ℕ := p.1 / n₂ + 1
      (p.1 : ℤ) = (n₂ : ℤ) * (x : ℤ) + c₁ ∧ (p.2 : ℤ) = (n₁ : ℤ) * (x : ℤ) + c₂ := fun p hp => by
    have hsp := hS p hp
    have h1 : (p.1 : ℤ) = (n₂ : ℤ) * ((p.1 / n₂ + 1 : ℕ) : ℤ) + c₁ := by
      have hdm : n₂ * (p.1 / n₂) + a₀ = p.1 := by rw [← ha₀_eq p hp]; exact Nat.div_add_mod p.1 n₂
      have hdmz : (n₂ : ℤ) * ((p.1 / n₂ : ℕ) : ℤ) + (a₀ : ℤ) = (p.1 : ℤ) := by exact_mod_cast hdm
      dsimp only [c₁]; push_cast; linarith
    have h2 : (p.2 : ℤ) = (n₁ : ℤ) * ((p.1 / n₂ + 1 : ℕ) : ℤ) + c₂ := by
      have heqz : (n₁ : ℤ) * (p.1 : ℤ) = (n₂ : ℤ) * (p.2 : ℤ) + (r : ℤ) := by exact_mod_cast hsp.2.2.2.2.1
      have hmul : (n₂ : ℤ) * (p.2 : ℤ) = (n₂ : ℤ) * ((n₁ : ℤ) * ((p.1 / n₂ + 1 : ℕ) : ℤ) + c₂) := by
        linear_combination -heqz + (n₁ : ℤ) * h1 + hrel
      exact mul_left_cancel₀ (by exact_mod_cast (show n₂ ≠ 0 by omega)) hmul
    exact ⟨h1, h2⟩
  -- Define `A := S.image (fun p => p.1 / n₂ + 1) ⊆ Finset.Ioc M₀ (M₀ + N₀)`
  let φ_map : ℕ × ℕ → ℕ := fun p => p.1 / n₂ + 1
  have hφ_inj : Set.InjOn φ_map (S : Set (ℕ × ℕ)) := by
    intro p₁ h1 p₂ h2 heq
    have hp1 := hparam p₁ (Finset.mem_coe.mp h1)
    have hp2 := hparam p₂ (Finset.mem_coe.mp h2)
    dsimp only [φ_map] at heq
    have ha : (p₁.1 : ℤ) = (p₂.1 : ℤ) := by rw [hp1.1, hp2.1, heq]
    have hb : (p₁.2 : ℤ) = (p₂.2 : ℤ) := by rw [hp1.2, hp2.2, heq]
    exact Prod.ext (by exact_mod_cast ha) (by exact_mod_cast hb)
  let A : Finset ℕ := S.image φ_map
  have hA_card : A.card = S.card := Finset.card_image_of_injOn hφ_inj
  set M₀ : ℕ := ⌊U / (2 * (n₁ : ℝ) * (n₂ : ℝ))⌋₊
  set hi : ℕ := ⌊U / ((n₁ : ℝ) * (n₂ : ℝ))⌋₊ + 1
  have hM₀_le : M₀ ≤ hi :=
    (Nat.floor_mono (div_le_div_of_nonneg_left hU.le (by positivity) (by nlinarith))).trans (Nat.le_succ _)
  set N₀ : ℕ := hi - M₀
  have hA_sub : A ⊆ Finset.Ioc M₀ (M₀ + N₀) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hsp := hS p hp
    have hdm : n₂ * (p.1 / n₂) + a₀ = p.1 := by rw [← ha₀_eq p hp]; exact Nat.div_add_mod p.1 n₂
    have hlt_p : p.1 < n₂ * (p.1 / n₂ + 1) := by nlinarith [ha₀_lt, hdm]
    have hle_p : n₂ * (p.1 / n₂) ≤ p.1 := Nat.mul_div_le p.1 n₂
    have hlo_real : U / (2 * (n₁ : ℝ) * (n₂ : ℝ)) < ((p.1 / n₂ + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : U / 2 < (n₁ : ℝ) * (p.1 : ℝ) := by exact_mod_cast hsp.2.2.2.2.2.1
      have h2 : (p.1 : ℝ) < (n₂ : ℝ) * ((p.1 / n₂ + 1 : ℕ) : ℝ) := by exact_mod_cast hlt_p
      have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
      nlinarith
    have hhi_real : ((p.1 / n₂ : ℕ) : ℝ) ≤ U / ((n₁ : ℝ) * (n₂ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (n₁ : ℝ) * (p.1 : ℝ) ≤ U := by exact_mod_cast hsp.2.2.2.2.2.2
      have h2 : (n₂ : ℝ) * ((p.1 / n₂ : ℕ) : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hle_p
      have hn1_nn : (0 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_nonneg n₁
      nlinarith
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · exact (Nat.floor_lt (by positivity)).mpr hlo_real
    · rw [show M₀ + N₀ = hi by omega]
      exact Nat.add_le_add_right (Nat.le_floor hhi_real) 1
  -- Apply `large_sieve_squarefree_avoid` + `lower_bound_L_two_class`
  let bad : ℕ → Finset ℕ := fun q =>
    (Finset.range q).filter (fun s : ℕ =>
      (q : ℤ) ∣ ((n₂ : ℤ) * (s : ℤ) + c₁) ∨ (q : ℤ) ∣ ((n₁ : ℤ) * (s : ℤ) + c₂))
  have hbad_card : ∀ q, q.Prime → (bad q).card = (bad2 m' q).card := fun q hq => by
    rw [card_bad_linear_pair hq hcop12 hcop1r hcop2r hrel, (bad2_props hm'_even hq).2.1]
  have havoid : ∀ q, q.Prime → q ≤ Q → ∀ x ∈ A, x % q ∉ bad q := by
    intro q hq hqQ x hx hmem
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hsp := hS p hp
    have hpar := hparam p hp
    have hd := (Finset.mem_filter.mp hmem).2
    have hxq : (q : ℤ) ∣ ((φ_map p : ℤ) - ((φ_map p % q : ℕ) : ℤ)) := by
      refine ⟨((φ_map p / q : ℕ) : ℤ), ?_⟩
      have hdm : q * (φ_map p / q) + φ_map p % q = φ_map p := Nat.div_add_mod _ _
      have hdmz : (q : ℤ) * ((φ_map p / q : ℕ) : ℤ) + ((φ_map p % q : ℕ) : ℤ) = (φ_map p : ℤ) := by
        exact_mod_cast hdm
      linarith
    rcases hd with h1 | h2
    · have hqp1 : (q : ℤ) ∣ (p.1 : ℤ) := by
        rw [hpar.1, show (n₂ : ℤ) * (φ_map p : ℤ) + c₁ =
          (n₂ : ℤ) * ((φ_map p % q : ℕ) : ℤ) + c₁ + (n₂ : ℤ) * ((φ_map p : ℤ) - ((φ_map p % q : ℕ) : ℤ)) by ring]
        exact dvd_add h1 (dvd_mul_of_dvd_right hxq _)
      have hqp1' : q ∣ p.1 := Int.natCast_dvd_natCast.mp hqp1
      have hle := (Nat.prime_dvd_prime_iff_eq hq hsp.1).mp hqp1'
      omega
    · have hqp2 : (q : ℤ) ∣ (p.2 : ℤ) := by
        rw [hpar.2, show (n₁ : ℤ) * (φ_map p : ℤ) + c₂ =
          (n₁ : ℤ) * ((φ_map p % q : ℕ) : ℤ) + c₂ + (n₁ : ℤ) * ((φ_map p : ℤ) - ((φ_map p % q : ℕ) : ℤ)) by ring]
        exact dvd_add h2 (dvd_mul_of_dvd_right hxq _)
      have hqp2' : q ∣ p.2 := Int.natCast_dvd_natCast.mp hqp2
      have hle := (Nat.prime_dvd_prime_iff_eq hq hsp.2.1).mp hqp2'
      omega
  have hls := large_sieve_squarefree_avoid M₀ N₀ Q (by omega) A hA_sub bad
    (fun q _ _ => Finset.filter_subset _ _)
    (fun q hq _ => by rw [hbad_card q hq]; exact (bad2_props hm'_even hq).2.2)
    havoid
  have hL_eq : ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ d.primeFactors, ((bad p).card : ℝ) / ((p - (bad p).card : ℕ) : ℝ) =
      ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ d.primeFactors, ((bad2 m' p).card : ℝ) / ((p - (bad2 m' p).card : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun d _ => Finset.prod_congr rfl fun p hp => by
      rw [hbad_card p (Nat.prime_of_mem_primeFactors hp)]
  have hL_lo := lower_bound_L_two_class hm'_even hm'_pos (by omega : 1 ≤ Q)
  rw [hL_eq, hA_card] at hls
  have hN₀_le : (N₀ : ℝ) ≤ U / ((n₁ : ℝ) * (n₂ : ℝ)) + 2 := by
    have h1 : (N₀ : ℝ) = (hi : ℝ) - (M₀ : ℝ) := Nat.cast_sub hM₀_le
    have h2 : (hi : ℝ) ≤ U / ((n₁ : ℝ) * (n₂ : ℝ)) + 1 := by
      dsimp only [hi]; push_cast; linarith [Nat.floor_le (show 0 ≤ U / ((n₁ : ℝ) * (n₂ : ℝ)) by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) M₀]
  have hcomb : (1 / 4 : ℝ) * ((m'.totient : ℝ) / (m' : ℝ)) * (Real.log (Q : ℝ)) ^ 2 * (S.card : ℝ) ≤
      U / ((n₁ : ℝ) * (n₂ : ℝ)) + 2 + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) := by
    calc _ ≤ (∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
            ∏ p ∈ d.primeFactors, ((bad2 m' p).card : ℝ) / ((p - (bad2 m' p).card : ℕ) : ℝ)) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hL_lo (Nat.cast_nonneg _)
      _ ≤ (N₀ : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) := hls
      _ ≤ U / ((n₁ : ℝ) * (n₂ : ℝ)) + 2 + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) := by linarith
  have htot_pos : (0 : ℝ) < (m'.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm'_pos)
  have hm'_rpos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
  have hS_le_m' : (S.card : ℝ) ≤
      (4 * (U / ((n₁ : ℝ) * (n₂ : ℝ)) + 2 + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ))) /
        (Real.log (Q : ℝ)) ^ 2 * ((m' : ℝ) / (m'.totient : ℝ)) := by
    have hden_pos : 0 < (1 / 4 : ℝ) * ((m'.totient : ℝ) / (m' : ℝ)) * (Real.log (Q : ℝ)) ^ 2 := by positivity
    have hdiv : (S.card : ℝ) ≤
        (U / ((n₁ : ℝ) * (n₂ : ℝ)) + 2 + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)) /
          ((1 / 4 : ℝ) * ((m'.totient : ℝ) / (m' : ℝ)) * (Real.log (Q : ℝ)) ^ 2) :=
      (le_div_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hcomb)
    refine hdiv.trans_eq ?_
    field_simp [hm'_rpos.ne', htot_pos.ne', hlogQ_pos.ne']
  have hsubmult : (m' : ℝ) / (m'.totient : ℝ) ≤
      ((n₁ : ℝ) / (n₁.totient : ℝ)) * ((n₂ : ℝ) / (n₂.totient : ℝ)) * ((r : ℝ) / (r.totient : ℝ)) := by
    have h1 := div_totient_mul_le (show n₁ * n₂ ≠ 0 by positivity) (show r ≠ 0 by omega)
    have h2 := div_totient_mul_le (show n₁ ≠ 0 by omega) (show n₂ ≠ 0 by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  calc (S.card : ℝ) ≤
        (4 * (U / ((n₁ : ℝ) * (n₂ : ℝ)) + 2 + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ))) /
          (Real.log (Q : ℝ)) ^ 2 * ((m' : ℝ) / (m'.totient : ℝ)) := hS_le_m'
    _ ≤ (4 * (U / ((n₁ : ℝ) * (n₂ : ℝ)) + 2 + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ))) /
          (Real.log (Q : ℝ)) ^ 2 *
          (((n₁ : ℝ) / (n₁.totient : ℝ)) * ((n₂ : ℝ) / (n₂.totient : ℝ)) * ((r : ℝ) / (r.totient : ℝ))) :=
        mul_le_mul_of_nonneg_left hsubmult (by positivity)
    _ = _ := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `sigma1_div_self_le_div_totient` at `m = 6` and `sum_sigma1_div_totient_sq_le`
at `M = 1`. -/
example :
    (∑ d ∈ (6 : ℕ).divisors, (1 : ℝ) / (d : ℝ) ≤ (6 : ℝ) / ((6 : ℕ).totient : ℝ)) ∧
    (∑ m ∈ Finset.Icc (1 : ℕ) 1,
      ((∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ)) * ((m : ℝ) / (m.totient : ℝ))) ^ 2 ≤
        Real.exp 64 * (1 : ℝ)) :=
  ⟨sigma1_div_self_le_div_totient (by norm_num), sum_sigma1_div_totient_sq_le 1⟩

end BallotBessel.ChowlaShell
