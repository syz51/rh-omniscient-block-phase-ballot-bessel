/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart4
import BallotBessel.ShortExpSum.SiftedLSeries
import BallotBessel.ShortExpSum.UncondHalasz

/-!
# Exact Cofactor Ramaré–Halász Bound (`CofactorHalasz`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
unconditional bound on the Ramaré-weighted sifted Möbius sum
`∑ m ∈ Ioc ⌊M₁⌋₊ ⌊M₂⌋₊, (siftedChi E χ m / ((ω_{S_*}(m) + 1 : ℕ) : ℂ)) * m^{-iu}`
via exact pointwise `S_*`-smooth/rough factorization + Rankin's trick (`σ = 1 / log Q_*`) +
`halasz_sifted_mu_chi_Ioc_uncond` (ZERO `D`-truncation loss!).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

private lemma nat_prime_dvd_finset_prod_cof {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd (Nat.le_of_dvd one_pos hdvd) (not_le_of_gt hp.one_lt)
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a t, h⟩
    · obtain ⟨i, hi, hpi⟩ := ih h; exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- Squarefree `S`-smooth integers in `Icc 1 N`. -/
noncomputable def smoothSqFinset (S : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun r => Squarefree r ∧ ∀ p : ℕ, p.Prime → p ∣ r → p ∈ S)

/-- Exact pointwise cofactor factorization (zero `D`-truncation!):
for disjoint prime sets `E` and `S` and any `1 ≤ m ≤ N`,
`siftedChi E χ m / (ω_S(m) + 1) * m^{-iu}` equals the sum over `r ∈ smoothSqFinset S N` dividing `m` of
`(μ(r) χ(r) r^{-iu} / (ω_S(r) + 1)) * (siftedChi (E ∪ S) χ (m / r) * (m / r)^{-iu})`. -/
lemma siftedChi_div_omega_eq_smoothSq_sum {E S : Finset ℕ}
    (hE : ∀ p ∈ E, p.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hdisj : Disjoint E S) {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ)
    {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (siftedChi E χ m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(u : ℂ) * I) =
      ∑ r ∈ (smoothSqFinset S N).filter (· ∣ m),
        ((ArithmeticFunction.moebius r : ℂ) * χ r / (((S.filter (· ∣ r)).card + 1 : ℕ) : ℂ) * (r : ℂ) ^ (-(u : ℂ) * I)) *
          (siftedChi (E ∪ S) χ (m / r) * ((m / r : ℕ) : ℂ) ^ (-(u : ℂ) * I)) := by
  have hm_ne : m ≠ 0 := by omega
  let r₀ : ℕ := ∏ p ∈ m.factorization.support.filter (· ∈ S), p ^ (m.factorization p)
  let k₀ : ℕ := ∏ p ∈ m.factorization.support.filter (· ∉ S), p ^ (m.factorization p)
  have hrk : r₀ * k₀ = m := by
    dsimp only [r₀, k₀]
    rw [Finset.prod_filter_mul_prod_filter_not]
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hm_ne
  have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hrk; omega
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hrk; omega
  have hr₀_dvd : r₀ ∣ m := ⟨k₀, hrk.symm⟩
  have hr₀_le : r₀ ≤ N := (Nat.le_of_dvd (by omega) hr₀_dvd).trans hmN
  have hr₀_pr : ∀ p : ℕ, p.Prime → p ∣ r₀ → p ∈ S := fun p hp hpr => by
    obtain ⟨q', hq', hpdq⟩ := nat_prime_dvd_finset_prod_cof hp hpr
    have hq'r : q'.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq').1
    have hpq : p = q' := (Nat.prime_dvd_prime_iff_eq hp hq'r).mp (hp.dvd_of_dvd_pow hpdq)
    exact hpq ▸ (Finset.mem_filter.mp hq').2
  have hk₀_rough : ∀ p ∈ S, ¬ p ∣ k₀ := fun p hp hpk => by
    have hpr : p.Prime := hS p hp
    obtain ⟨q', hq', hpdq⟩ := nat_prime_dvd_finset_prod_cof hpr hpk
    have hq'r : q'.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq').1
    have hpq : p = q' := (Nat.prime_dvd_prime_iff_eq hpr hq'r).mp (hpr.dvd_of_dvd_pow hpdq)
    exact (Finset.mem_filter.mp hq').2 (hpq ▸ hp)
  have hcop_rk : Nat.Coprime r₀ k₀ := Nat.coprime_iff_gcd_eq_one.mpr <| by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact hk₀_rough p (hr₀_pr p hp (hpd.trans (Nat.gcd_dvd_left r₀ k₀))) (hpd.trans (Nat.gcd_dvd_right r₀ k₀))
  have huniq : ∀ r ∈ (smoothSqFinset S N).filter (· ∣ m), r ≠ r₀ → siftedChi (E ∪ S) χ (m / r) = 0 := by
    intro r hr hne
    rcases Finset.mem_filter.mp hr with ⟨hrS, hrm⟩
    rcases (Finset.mem_filter.mp hrS).2 with ⟨_, hr_pr⟩
    have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).1
    have hr_dvd_r₀ : r ∣ r₀ := by
      have hcop_rk' : Nat.Coprime r k₀ := Nat.coprime_iff_gcd_eq_one.mpr <| by
        by_contra h1
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
        exact hk₀_rough p (hr_pr p hp (hpd.trans (Nat.gcd_dvd_left r k₀))) (hpd.trans (Nat.gcd_dvd_right r k₀))
      rw [← hrk] at hrm
      exact hcop_rk'.dvd_of_dvd_mul_right hrm
    have hr_lt_r₀ : r < r₀ := lt_of_le_of_ne (Nat.le_of_dvd hr₀_pos hr_dvd_r₀) hne
    rcases hr_dvd_r₀ with ⟨t, ht⟩
    have ht_gt1 : 1 < t := by
      by_contra hle; have ht0 : t = 0 ∨ t = 1 := by omega
      rcases ht0 with rfl | rfl <;> simp at ht <;> omega
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
    have hpS : p ∈ S := hr₀_pr p hp (hpt.trans ⟨r, by rw [mul_comm, ht]⟩)
    have hp_dvd_div : p ∣ m / r := by
      have hm_eq : m / r = t * k₀ := by
        have : r * (t * k₀) = m := by rw [← mul_assoc, ← ht, hrk]
        rw [← this, Nat.mul_div_cancel_left _ hr_pos]
      rw [hm_eq]; exact hpt.trans (dvd_mul_right t k₀)
    simp only [siftedChi, siftedMoebius]
    have hnot : ¬ ∀ q ∈ E ∪ S, ¬ q ∣ m / r := fun h => h p (Finset.mem_union_right E hpS) hp_dvd_div
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
  by_cases hr₀_sq : Squarefree r₀
  · have hr₀_mem : r₀ ∈ (smoothSqFinset S N).filter (· ∣ m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr₀_pos, hr₀_le⟩, hr₀_sq, hr₀_pr⟩, hr₀_dvd⟩
    rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hr₀_mem), Finset.sum_singleton]
    · have hdiv_eq : m / r₀ = k₀ := by rw [← hrk, Nat.mul_div_cancel_left k₀ hr₀_pos]
      rw [hdiv_eq]
      have hω_eq : S.filter (· ∣ m) = S.filter (· ∣ r₀) := by
        ext p; simp only [Finset.mem_filter, and_congr_right_iff]; intro hpS
        constructor
        · intro hpm; rw [← hrk] at hpm
          rcases (hS p hpS).dvd_mul.mp hpm with h1 | h2
          · exact h1
          · exact absurd h2 (hk₀_rough p hpS)
        · exact fun hpr => hpr.trans hr₀_dvd
      rw [hω_eq]
      have hpow : (r₀ : ℂ) ^ (-(u : ℂ) * I) * (k₀ : ℂ) ^ (-(u : ℂ) * I) = (m : ℂ) ^ (-(u : ℂ) * I) := by
        have h1 : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀_pos
        have h2 : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀_pos
        have h3 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h2.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h3.ne'),
          ← Complex.ofReal_log h1.le, ← Complex.ofReal_log h2.le, ← Complex.ofReal_log h3.le,
          ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Real.log_mul h1.ne' h2.ne',
          ← Nat.cast_mul, hrk]
      have hχm : χ r₀ * χ k₀ = χ m := by rw [← map_mul, ← Nat.cast_mul, hrk]
      have hμm : (ArithmeticFunction.moebius r₀ : ℂ) * (ArithmeticFunction.moebius k₀ : ℂ) =
          (ArithmeticFunction.moebius m : ℂ) := by
        rw [← Int.cast_mul, ← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rk, hrk]
      have hsift_iff : (∀ p ∈ E, ¬ p ∣ m) ↔ (∀ p ∈ E ∪ S, ¬ p ∣ k₀) := by
        constructor
        · intro h p hp
          rcases Finset.mem_union.mp hp with hpE | hpS
          · exact fun hpk => h p hpE (hpk.trans ⟨r₀, by rw [mul_comm, hrk]⟩)
          · exact hk₀_rough p hpS
        · intro h p hpE hpm
          rw [← hrk] at hpm
          rcases (hE p hpE).dvd_mul.mp hpm with hpr₀ | hpk₀
          · exact Finset.disjoint_left.mp hdisj hpE (hr₀_pr p (hE p hpE) hpr₀)
          · exact h p (Finset.mem_union_left S hpE) hpk₀
      simp only [siftedChi, siftedMoebius, hsift_iff]
      split_ifs
      · calc ((ArithmeticFunction.moebius m : ℂ) * χ m / (((S.filter (· ∣ r₀)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(u : ℂ) * I)
            = (((ArithmeticFunction.moebius r₀ : ℂ) * (ArithmeticFunction.moebius k₀ : ℂ)) * (χ r₀ * χ k₀) /
                (((S.filter (· ∣ r₀)).card + 1 : ℕ) : ℂ)) * ((r₀ : ℂ) ^ (-(u : ℂ) * I) * (k₀ : ℂ) ^ (-(u : ℂ) * I)) := by
              rw [hμm, hχm, hpow]
          _ = _ := by ring
      · simp
    · intro r hr hnot
      have hne : r ≠ r₀ := fun h => hnot (Finset.mem_singleton.mpr h)
      rw [huniq r hr hne, zero_mul, mul_zero]
  · have hnsq_m : ¬ Squarefree m := fun hsq => hr₀_sq (hsq.squarefree_of_dvd hr₀_dvd)
    have hlhs : siftedChi E χ m = 0 := by
      simp [siftedChi, siftedMoebius, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq_m]
    rw [hlhs, zero_div, zero_mul]
    symm
    refine Finset.sum_eq_zero fun r hr => ?_
    have hne : r ≠ r₀ := fun h => hr₀_sq (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.1)
    rw [huniq r hr hne, zero_mul, mul_zero]

/-- Multiplicative Euler-product upper bound on `∑ r ∈ smoothSqFinset S N, (r : ℝ) ^ (-σ)`. -/
private lemma sum_smoothSq_rpow_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (N : ℕ) (σ : ℝ) :
    ∑ r ∈ smoothSqFinset S N, (r : ℝ) ^ (-σ) ≤ Real.exp (∑ p ∈ S, (p : ℝ) ^ (-σ)) := by
  have hsub : smoothSqFinset S N ⊆ S.powerset.image (fun A => ∏ p ∈ A, p) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrI, hr_sq, hr_pr⟩
    have hr_pos : 0 < r := (Finset.mem_Icc.mp hrI).1
    have hpf_sub : r.primeFactors ⊆ S := fun p hp =>
      hr_pr p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    refine Finset.mem_image.mpr ⟨r.primeFactors, Finset.mem_powerset.mpr hpf_sub, ?_⟩
    have hprod := Nat.prod_factorization_pow_eq_self hr_pos.ne'
    have heq : ∏ p ∈ r.primeFactors, p = r.factorization.prod (· ^ ·) := by
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hv1 : r.factorization p = 1 := by
        have hpos_v : 0 < r.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hr_pos.ne' hdvd
        have hle1 : r.factorization p ≤ 1 := by
          by_contra hgt
          have hp2 : p ^ 2 ∣ r := (hpr.pow_dvd_iff_le_factorization hr_pos.ne').mpr (by omega)
          rw [sq] at hp2
          exact hpr.ne_one (Nat.isUnit_iff.mp (hr_sq p hp2))
        omega
      rw [hv1, pow_one]
    rw [heq, hprod]
  have hhinj : Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (S.powerset : Set (Finset ℕ)) := by
    intro A hA B hB heq; dsimp only at heq
    have hpf : ∀ U ∈ S.powerset, (∏ p ∈ U, p).primeFactors = U := fun U hU => by
      have hUpr : ∀ p ∈ U, p.Prime := fun p hp => hS p (Finset.mem_powerset.mp hU hp)
      ext p; rw [Nat.mem_primeFactors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hUpr q hq).ne_zero)]
      exact ⟨fun ⟨hp, hdvd⟩ => by
        obtain ⟨q, hqU, hpq⟩ := nat_prime_dvd_finset_prod_cof hp hdvd
        exact (Nat.prime_dvd_prime_iff_eq hp (hUpr q hqU)).mp hpq ▸ hqU,
        fun hpU => ⟨hUpr p hpU, Finset.dvd_prod_of_mem id hpU⟩⟩
    rw [← hpf A hA, ← hpf B hB, heq]
  have hrpow_prod : ∀ A : Finset ℕ, ((∏ p ∈ A, p : ℕ) : ℝ) ^ (-σ) = ∏ p ∈ A, (p : ℝ) ^ (-σ) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg _), ih]
  calc ∑ r ∈ smoothSqFinset S N, (r : ℝ) ^ (-σ)
      ≤ ∑ r ∈ S.powerset.image (fun A => ∏ p ∈ A, p), (r : ℝ) ^ (-σ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = ∑ A ∈ S.powerset, ((∏ p ∈ A, p : ℕ) : ℝ) ^ (-σ) :=
        Finset.sum_image (fun A hA B hB h => hhinj hA hB h)
    _ = ∑ A ∈ S.powerset, ∏ p ∈ A, (p : ℝ) ^ (-σ) := Finset.sum_congr rfl fun A _ => hrpow_prod A
    _ = ∏ p ∈ S, (1 + (p : ℝ) ^ (-σ)) := (Finset.prod_one_add _).symm
    _ ≤ ∏ p ∈ S, Real.exp ((p : ℝ) ^ (-σ)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp ((p : ℝ) ^ (-σ))])
    _ = Real.exp (∑ p ∈ S, (p : ℝ) ^ (-σ)) := (Real.exp_sum _ _).symm

/-- Mertens upper bound on `∑_{p ∈ [P, Q]} 1 / p ≤ log(log Q / log P) + 45` for `5 ≤ P ≤ Q`. -/
private lemma sum_primes_Icc_inv_le {P Q : ℕ} (hP : 5 ≤ P) (hPQ : P ≤ Q) :
    ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45 := by
  have hP1 : 4 ≤ P - 1 := by omega
  have hQ4 : 4 ≤ Q := by omega
  have hmQ := (abs_le.mp (mertens_second_approx (X := (Q : ℝ)) (by exact_mod_cast hQ4))).2
  have hmP := (abs_le.mp (mertens_second_approx (X := ((P - 1 : ℕ) : ℝ)) (by exact_mod_cast hP1))).1
  rw [Nat.floor_natCast] at hmQ hmP
  have hdisj : Disjoint ((Finset.Icc 1 (P - 1)).filter Nat.Prime) ((Finset.Icc P Q).filter Nat.Prime) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hun : (Finset.Icc 1 (P - 1)).filter Nat.Prime ∪ (Finset.Icc P Q).filter Nat.Prime =
      (Finset.Icc 1 Q).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h : p ≤ P - 1
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have hsum_eq : ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      ∑ p ∈ (Finset.Icc 1 (P - 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have := Finset.sum_union hdisj (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    rw [hun] at this; linarith
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlogPm1_pos : 0 < Real.log ((P - 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P - 1))
  have hlog_comp : Real.log (Real.log (P : ℝ)) ≤ Real.log (Real.log ((P - 1 : ℕ) : ℝ)) + 1 := by
    have hP_le : (P : ℝ) ≤ ((P - 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
      have : P ≤ (P - 1) ^ 2 := by
        have hsub : P = (P - 1) + 1 := by omega
        nlinarith
      exact_mod_cast this
    have h1 : Real.log (P : ℝ) ≤ 2 * Real.log ((P - 1 : ℕ) : ℝ) := by
      have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < P)) hP_le
      rwa [Real.log_pow] at h
    have h2 : Real.log (Real.log (P : ℝ)) ≤ Real.log 2 + Real.log (Real.log ((P - 1 : ℕ) : ℝ)) := by
      rw [← Real.log_mul (by norm_num) hlogPm1_pos.ne']
      exact Real.log_le_log hlogP_pos h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [hsum_eq, Real.log_div hlogQ_pos.ne' hlogP_pos.ne']
  linarith

/-- **Headline Unconditional Cofactor Ramaré–Halász Bound (`cofactor_ramare_halasz_uncond`):**
Completely unconditional (zero RH, zero `D`-truncation!), uniform over all `1 ≤ q ≤ (log (M^{3/4}))^{1/125}`,
all `χ mod q`, all `|u| ≤ M^{3/2} / 2`, all `5 ≤ P_* ≤ Q_* ≤ M^{3/4}`, all prime sets `E` disjoint from
`S_* = (Icc P_* Q_*).filter Nat.Prime` with `∀ p ∈ E, p ≤ ⌊M^{3/4}⌋₊`, and all `M ≤ M₁ ≤ M₂ ≤ 2 * M`:
`‖∑ m ∈ Ioc ⌊M₁⌋₊ ⌊M₂⌋₊, (siftedChi E χ m / ((ω_{S_*}(m) + 1 : ℕ) : ℂ)) * m^{-iu}‖`
`≤ C_cof * M * ((log Q_* / log P_*) * (log M)^{-1/256} + (log Q_* / log P_*)^3 * exp(-(log M) / (4 * log Q_*)))`. -/
theorem cofactor_ramare_halasz_uncond :
    ∃ C_cof M₀ : ℝ, 0 < C_cof ∧ 256 ≤ M₀ ∧
      ∀ M : ℝ, M₀ ≤ M →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log (M ^ (3 / 4 : ℝ))) ^ (1 / 125 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ q) (u : ℝ), |u| ≤ M ^ (3 / 2 : ℝ) / 2 →
            ∀ (P Q : ℕ), 5 ≤ P → P ≤ Q → (Q : ℝ) ≤ M ^ (3 / 4 : ℝ) →
              ∀ (E : Finset ℕ), (∀ p ∈ E, p.Prime) → (∀ p ∈ E, p ≤ ⌊M ^ (3 / 4 : ℝ)⌋₊) →
                Disjoint E ((Finset.Icc P Q).filter Nat.Prime) →
                ∀ M₁ M₂ : ℝ, M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
                  let S := (Finset.Icc P Q).filter Nat.Prime
                  ‖∑ m ∈ Finset.Ioc ⌊M₁⌋₊ ⌊M₂⌋₊,
                      (siftedChi E χ m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(u : ℂ) * I)‖ ≤
                    C_cof * M *
                      ((Real.log (Q : ℝ) / Real.log (P : ℝ)) * (Real.log M) ^ (-(1 / 256 : ℝ)) +
                        (Real.log (Q : ℝ) / Real.log (P : ℝ)) ^ 3 * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ)))) := by
  obtain ⟨C_H, X₀, hC_H, hX₀, hHal⟩ := halasz_sifted_mu_chi_Ioc_uncond
  set M₀ : ℝ := max 256 (X₀ ^ 2)
  set C_cof : ℝ := 2 * C_H * Real.exp 45 + 4 * Real.exp 135
  refine ⟨C_cof, M₀, by positivity, le_max_left _ _, fun M hM q _ hq_le χ u hu P Q hP hPQ hQM E hE_pr hE_le hdisj M₁ M₂ hMM₁ hM₁₂ hM₂2M => ?_⟩
  intro S
  have hM256 : 256 ≤ M := (le_max_left _ _).trans hM
  have hM_pos : 0 < M := by linarith
  have hX₀_le : X₀ ≤ M ^ (3 / 4 : ℝ) := by
    have h1 : X₀ ^ 2 ≤ M := (le_max_right _ _).trans hM
    have h2 : X₀ ≤ M ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast X₀ 2, ← Real.rpow_mul (by linarith : 0 ≤ X₀),
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hrat_ge1 : 1 ≤ Real.log (Q : ℝ) / Real.log (P : ℝ) :=
    (one_le_div hlogP_pos).mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < P)) (by exact_mod_cast hPQ))
  set N : ℕ := ⌊M₂⌋₊
  set Sm : Finset ℕ := smoothSqFinset S N
  -- Swap sums using exact pointwise factorization
  have hswap : ∑ m ∈ Finset.Ioc ⌊M₁⌋₊ ⌊M₂⌋₊,
        (siftedChi E χ m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(u : ℂ) * I) =
      ∑ r ∈ Sm, ((ArithmeticFunction.moebius r : ℂ) * χ r / (((S.filter (· ∣ r)).card + 1 : ℕ) : ℂ) * (r : ℂ) ^ (-(u : ℂ) * I)) *
        ∑ k ∈ Finset.Ioc (⌊M₁⌋₊ / r) (⌊M₂⌋₊ / r), siftedChi (E ∪ S) χ k * (k : ℂ) ^ (-(u : ℂ) * I) := by
    have hpt : ∀ m ∈ Finset.Ioc ⌊M₁⌋₊ ⌊M₂⌋₊,
        (siftedChi E χ m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(u : ℂ) * I) =
        ∑ r ∈ Sm, if r ∣ m then
          ((ArithmeticFunction.moebius r : ℂ) * χ r / (((S.filter (· ∣ r)).card + 1 : ℕ) : ℂ) * (r : ℂ) ^ (-(u : ℂ) * I)) *
            (siftedChi (E ∪ S) χ (m / r) * ((m / r : ℕ) : ℂ) ^ (-(u : ℂ) * I)) else 0 := fun m hm => by
      have hmI := Finset.mem_Ioc.mp hm
      have hm1 : 1 ≤ m := by omega
      rw [siftedChi_div_omega_eq_smoothSq_sum hE_pr hS_pr hdisj χ u hm1 hmI.2, Finset.sum_filter]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m / r)
      (fun m hm => by
        rcases Finset.mem_filter.mp hm with ⟨hmI, hrm⟩
        rcases Finset.mem_Ioc.mp hmI with ⟨h1, h2⟩
        rcases hrm with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k hr_pos, Finset.mem_Ioc]
        exact ⟨(Nat.div_lt_iff_lt_mul hr_pos).mpr (by rw [mul_comm]; exact h1),
          (Nat.le_div_iff_mul_le hr_pos).mpr (by rw [mul_comm]; exact h2)⟩)
      (fun m₁ h1 m₂ h2 heq => by
        have hd1 := (Finset.mem_filter.mp h1).2
        have hd2 := (Finset.mem_filter.mp h2).2
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq])
      (fun k hk => by
        rcases Finset.mem_Ioc.mp hk with ⟨h1, h2⟩
        refine ⟨r * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right r k⟩,
          Nat.mul_div_cancel_left k hr_pos⟩
        · have := (Nat.div_lt_iff_lt_mul hr_pos).mp h1; rw [mul_comm] at this; exact this
        · have := (Nat.le_div_iff_mul_le hr_pos).mp h2; rw [mul_comm] at this; exact this)
      (fun _ _ => rfl)
  rw [hswap]
  -- Split `Sm` into `Sm_lo` (`r ≤ M^{1/4}`) and `Sm_hi` (`r > M^{1/4}`)
  set R_cut : ℝ := M ^ (1 / 4 : ℝ)
  set Sm_lo : Finset ℕ := Sm.filter (fun r : ℕ => (r : ℝ) ≤ R_cut)
  set Sm_hi : Finset ℕ := Sm.filter (fun r : ℕ => ¬ (r : ℝ) ≤ R_cut)
  rw [← Finset.sum_filter_add_sum_filter_not Sm (fun r : ℕ => (r : ℝ) ≤ R_cut)]
  have hcoeff_le1 : ∀ r : ℕ, 1 ≤ r →
      ‖(ArithmeticFunction.moebius r : ℂ) * χ r / (((S.filter (· ∣ r)).card + 1 : ℕ) : ℂ) * (r : ℂ) ^ (-(u : ℂ) * I)‖ ≤ 1 := fun r hr => by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < r)]
    have hre : (-(u : ℂ) * I).re = 0 := by simp
    have hμ : ‖(ArithmeticFunction.moebius r : ℂ)‖ ≤ 1 := by
      by_cases hsf : Squarefree r
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
    have hden : (1 : ℝ) ≤ ‖(((S.filter (· ∣ r)).card + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos _
    rw [hre, Real.rpow_zero, mul_one]
    exact (div_le_one_of_le₀ ((mul_le_mul hμ (norm_dirichletChar_le_one χ r) (norm_nonneg _) zero_le_one).trans
      (by norm_num : (1 : ℝ) * 1 ≤ 1) |>.trans hden) (by positivity))
  -- Part A: Small `r ≤ M^{1/4}` via `halasz_sifted_mu_chi_Ioc_uncond`
  have hlo_bd : ‖∑ r ∈ Sm_lo, ((ArithmeticFunction.moebius r : ℂ) * χ r / (((S.filter (· ∣ r)).card + 1 : ℕ) : ℂ) * (r : ℂ) ^ (-(u : ℂ) * I)) *
        ∑ k ∈ Finset.Ioc (⌊M₁⌋₊ / r) (⌊M₂⌋₊ / r), siftedChi (E ∪ S) χ k * (k : ℂ) ^ (-(u : ℂ) * I)‖ ≤
      2 * C_H * Real.exp 45 * M * (Real.log (Q : ℝ) / Real.log (P : ℝ)) * (Real.log M) ^ (-(1 / 256 : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ r ∈ Sm_lo,
        ‖((ArithmeticFunction.moebius r : ℂ) * χ r / (((S.filter (· ∣ r)).card + 1 : ℕ) : ℂ) * (r : ℂ) ^ (-(u : ℂ) * I)) *
          ∑ k ∈ Finset.Ioc (⌊M₁⌋₊ / r) (⌊M₂⌋₊ / r), siftedChi (E ∪ S) χ k * (k : ℂ) ^ (-(u : ℂ) * I)‖ ≤
        (2 * C_H * M * (Real.log M) ^ (-(1 / 256 : ℝ))) * (r : ℝ) ^ (-(1 : ℝ)) := fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨hrSm, hr_le⟩
      have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrSm).1).1
      have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hcoeff_le1 r hr_pos)).trans ?_
      set Xr : ℝ := M / (r : ℝ)
      have hXr_ge : M ^ (3 / 4 : ℝ) ≤ Xr := by
        dsimp only [Xr]; rw [le_div_iff₀ hrR_pos]
        calc M ^ (3 / 4 : ℝ) * (r : ℝ) ≤ M ^ (3 / 4 : ℝ) * M ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hr_le (by positivity)
          _ = M := by rw [← Real.rpow_add hM_pos]; norm_num
      have hXr_X₀ : X₀ ≤ Xr := hX₀_le.trans hXr_ge
      have hq_Xr : (q : ℝ) ≤ (Real.log Xr) ^ (1 / 125 : ℝ) :=
        hq_le.trans (Real.rpow_le_rpow (Real.log_nonneg (Real.one_le_rpow (by linarith) (by norm_num)))
          (Real.log_le_log (by positivity) hXr_ge) (by norm_num))
      have hu_Xr : |u| ≤ Xr ^ 2 / 2 := by
        have hsq : M ^ (3 / 2 : ℝ) ≤ Xr ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) hXr_ge 2
          rwa [← Real.rpow_natCast (M ^ _), ← Real.rpow_mul hM_pos.le,
            show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 3 / 2 by norm_num] at h
        linarith
      have hES_sub : E ∪ S ⊆ (Finset.Icc 1 ⌊Xr⌋₊).filter Nat.Prime := fun p hp => by
        have hfl_mono : ⌊M ^ (3 / 4 : ℝ)⌋₊ ≤ ⌊Xr⌋₊ := Nat.floor_mono hXr_ge
        rcases Finset.mem_union.mp hp with hpE | hpS
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hE_pr p hpE).one_le, (hE_le p hpE).trans hfl_mono⟩, hE_pr p hpE⟩
        · have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1
          have hp_le_fl : p ≤ ⌊M ^ (3 / 4 : ℝ)⌋₊ := Nat.le_floor ((by exact_mod_cast hpI.2 : (p : ℝ) ≤ (Q : ℝ)).trans hQM)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le_fl.trans hfl_mono⟩, hS_pr p hpS⟩
      have hdiv_eq : ∀ Z : ℝ, 0 ≤ Z → ⌊Z⌋₊ / r = ⌊Z / (r : ℝ)⌋₊ := fun Z hZ => by
        symm; rw [Nat.floor_eq_iff (div_nonneg hZ hrR_pos.le)]
        refine ⟨(le_div_iff₀ hrR_pos).mpr ((by exact_mod_cast Nat.div_mul_le_self ⌊Z⌋₊ r : ((⌊Z⌋₊ / r : ℕ) : ℝ) * (r : ℝ) ≤ (⌊Z⌋₊ : ℝ)).trans (Nat.floor_le hZ)),
          (div_lt_iff₀ hrR_pos).mpr ?_⟩
        have hlt : ⌊Z⌋₊ + 1 ≤ (⌊Z⌋₊ / r + 1) * r := by
          have := Nat.div_add_mod ⌊Z⌋₊ r; have := Nat.mod_lt ⌊Z⌋₊ hr_pos
          have : (⌊Z⌋₊ / r + 1) * r = r * (⌊Z⌋₊ / r) + r := by ring
          omega
        have hcast : (⌊Z⌋₊ : ℝ) + 1 ≤ (((⌊Z⌋₊ / r : ℕ) : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hlt
        linarith [Nat.lt_floor_add_one Z]
      have hdiv1 : ⌊M₁⌋₊ / r = ⌊M₁ / (r : ℝ)⌋₊ := hdiv_eq M₁ (by linarith)
      have hdiv2 : ⌊M₂⌋₊ / r = ⌊M₂ / (r : ℝ)⌋₊ := hdiv_eq M₂ (by linarith)
      rw [hdiv1, hdiv2]
      have hH := hHal Xr hXr_X₀ q hq_Xr χ u hu_Xr (E ∪ S) hES_sub (M₁ / (r : ℝ)) (M₂ / (r : ℝ))
        (div_le_div_of_nonneg_right hMM₁ hrR_pos.le)
        (div_le_div_of_nonneg_right hM₁₂ hrR_pos.le)
        (by rw [show 2 * Xr = (2 * M) / (r : ℝ) by dsimp only [Xr]; ring]; exact div_le_div_of_nonneg_right hM₂2M hrR_pos.le)
      have hlogXr : (3 / 4 : ℝ) * Real.log M ≤ Real.log Xr := by
        have := Real.log_le_log (by positivity) hXr_ge
        rwa [Real.log_rpow hM_pos] at this
      have hpow_cmp : (Real.log Xr) ^ (-(1 / 256 : ℝ)) ≤ 2 * (Real.log M) ^ (-(1 / 256 : ℝ)) := by
        have hpos_lr : 0 < Real.log Xr := by linarith
        rw [Real.rpow_neg hpos_lr.le, Real.rpow_neg hlogM_pos.le]
        have h1 : ((3 / 4 : ℝ) * Real.log M) ^ (1 / 256 : ℝ) ≤ (Real.log Xr) ^ (1 / 256 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hlogXr (by norm_num)
        have h34 : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ (1 / 256 : ℝ) := by
          have : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (3 / 4 : ℝ) ^ (1 / 256 : ℝ) := by
            calc (1 / 2 : ℝ) ^ (1 : ℝ) = 1 / 2 := Real.rpow_one _
              _ ≤ 3 / 4 := by norm_num
              _ = (3 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (3 / 4 : ℝ) ^ (1 / 256 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          simpa using this
        have h2 : (1 / 2 : ℝ) * (Real.log M) ^ (1 / 256 : ℝ) ≤ (Real.log Xr) ^ (1 / 256 : ℝ) := by
          calc _ ≤ (3 / 4 : ℝ) ^ (1 / 256 : ℝ) * (Real.log M) ^ (1 / 256 : ℝ) :=
                mul_le_mul_of_nonneg_right h34 (by positivity)
            _ = ((3 / 4 : ℝ) * Real.log M) ^ (1 / 256 : ℝ) := (Real.mul_rpow (by norm_num) hlogM_pos.le).symm
            _ ≤ _ := h1
        have h3 := inv_anti₀ (by positivity) h2
        rw [mul_inv, show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num] at h3
        exact h3
      calc _ ≤ C_H * (M / (r : ℝ)) * (Real.log Xr) ^ (-(1 / 256 : ℝ)) := hH
        _ ≤ C_H * (M / (r : ℝ)) * (2 * (Real.log M) ^ (-(1 / 256 : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
        _ = (2 * C_H * M * (Real.log M) ^ (-(1 / 256 : ℝ))) * (r : ℝ) ^ (-(1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
    have hsum_r : ∑ r ∈ Sm_lo, (r : ℝ) ^ (-(1 : ℝ)) ≤ Real.exp 45 * (Real.log (Q : ℝ) / Real.log (P : ℝ)) := by
      calc ∑ r ∈ Sm_lo, (r : ℝ) ^ (-(1 : ℝ))
          ≤ ∑ r ∈ Sm, (r : ℝ) ^ (-(1 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Sm) fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
        _ ≤ Real.exp (∑ p ∈ S, (p : ℝ) ^ (-(1 : ℝ))) := sum_smoothSq_rpow_le hS_pr N 1
        _ = Real.exp (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := by congr 1; refine Finset.sum_congr rfl fun p _ => by rw [Real.rpow_neg_one, one_div]
        _ ≤ Real.exp (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45) := Real.exp_le_exp.mpr (sum_primes_Icc_inv_le hP hPQ)
        _ = Real.exp 45 * (Real.log (Q : ℝ) / Real.log (P : ℝ)) := by
            rw [Real.exp_add, Real.exp_log (div_pos hlogQ_pos hlogP_pos)]; ring
    calc _ ≤ ∑ r ∈ Sm_lo, (2 * C_H * M * (Real.log M) ^ (-(1 / 256 : ℝ))) * (r : ℝ) ^ (-(1 : ℝ)) := Finset.sum_le_sum hpt
      _ = (2 * C_H * M * (Real.log M) ^ (-(1 / 256 : ℝ))) * ∑ r ∈ Sm_lo, (r : ℝ) ^ (-(1 : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C_H * M * (Real.log M) ^ (-(1 / 256 : ℝ))) * (Real.exp 45 * (Real.log (Q : ℝ) / Real.log (P : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = 2 * C_H * Real.exp 45 * M * (Real.log (Q : ℝ) / Real.log (P : ℝ)) * (Real.log M) ^ (-(1 / 256 : ℝ)) := by ring
  -- Part B: Large `r > M^{1/4}` via Rankin's trick with `σ_R = 1 / log Q`
  have hhi_bd : ‖∑ r ∈ Sm_hi, ((ArithmeticFunction.moebius r : ℂ) * χ r / (((S.filter (· ∣ r)).card + 1 : ℕ) : ℂ) * (r : ℂ) ^ (-(u : ℂ) * I)) *
        ∑ k ∈ Finset.Ioc (⌊M₁⌋₊ / r) (⌊M₂⌋₊ / r), siftedChi (E ∪ S) χ k * (k : ℂ) ^ (-(u : ℂ) * I)‖ ≤
      4 * Real.exp 135 * M * (Real.log (Q : ℝ) / Real.log (P : ℝ)) ^ 3 * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ))) := by
    set σR : ℝ := 1 / Real.log (Q : ℝ)
    have hσR_pos : 0 < σR := one_div_pos.mpr hlogQ_pos
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ r ∈ Sm_hi,
        ‖((ArithmeticFunction.moebius r : ℂ) * χ r / (((S.filter (· ∣ r)).card + 1 : ℕ) : ℂ) * (r : ℂ) ^ (-(u : ℂ) * I)) *
          ∑ k ∈ Finset.Ioc (⌊M₁⌋₊ / r) (⌊M₂⌋₊ / r), siftedChi (E ∪ S) χ k * (k : ℂ) ^ (-(u : ℂ) * I)‖ ≤
        (4 * M * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ)))) * (r : ℝ) ^ (-(1 - σR)) := fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨hrSm, hr_gt⟩
      push Not at hr_gt
      have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hrSm).1
      have hr_pos : 0 < r := hrI.1
      have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hcoeff_le1 r hr_pos)).trans ?_
      have hcard : ‖∑ k ∈ Finset.Ioc (⌊M₁⌋₊ / r) (⌊M₂⌋₊ / r), siftedChi (E ∪ S) χ k * (k : ℂ) ^ (-(u : ℂ) * I)‖ ≤ 4 * M / (r : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ k ∈ Finset.Ioc (⌊M₁⌋₊ / r) (⌊M₂⌋₊ / r), ‖siftedChi (E ∪ S) χ k * (k : ℂ) ^ (-(u : ℂ) * I)‖ ≤ 1 := fun k hk => by
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1)]
          have hre : (-(u : ℂ) * I).re = 0 := by simp
          rw [hre, Real.rpow_zero, mul_one]; exact norm_siftedChi_le_one (E ∪ S) χ k
        calc _ ≤ ∑ _k ∈ Finset.Ioc (⌊M₁⌋₊ / r) (⌊M₂⌋₊ / r), (1 : ℝ) := Finset.sum_le_sum h1
          _ = (((⌊M₂⌋₊ / r - ⌊M₁⌋₊ / r : ℕ) : ℝ)) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          _ ≤ ((⌊M₂⌋₊ / r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
          _ ≤ (⌊M₂⌋₊ : ℝ) / (r : ℝ) := (le_div_iff₀ hrR_pos).mpr (by exact_mod_cast Nat.div_mul_le_self ⌊M₂⌋₊ r)
          _ ≤ (2 * M) / (r : ℝ) := div_le_div_of_nonneg_right ((Nat.floor_le (by linarith)).trans hM₂2M) hrR_pos.le
          _ ≤ 4 * M / (r : ℝ) := div_le_div_of_nonneg_right (by linarith) hrR_pos.le
      have hrank : (1 : ℝ) / (r : ℝ) ≤ Real.exp (-Real.log M / (4 * Real.log (Q : ℝ))) * (r : ℝ) ^ (-(1 - σR)) := by
        have h1 : (r : ℝ) ^ (-σR) ≤ R_cut ^ (-σR) := by
          rw [Real.rpow_neg hrR_pos.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hr_gt.le hσR_pos.le)
        have hRcut : R_cut ^ (-σR) = Real.exp (-Real.log M / (4 * Real.log (Q : ℝ))) := by
          dsimp only [R_cut, σR]
          rw [← Real.rpow_mul hM_pos.le, Real.rpow_def_of_pos hM_pos]; congr 1; ring
        have hsp : (1 : ℝ) / (r : ℝ) = (r : ℝ) ^ (-σR) * (r : ℝ) ^ (-(1 - σR)) := by
          rw [← Real.rpow_add hrR_pos, show -σR + -(1 - σR) = -1 by ring, Real.rpow_neg_one, one_div]
        rw [hsp, ← hRcut]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hrR_pos.le _)
      calc _ ≤ 4 * M * ((1 : ℝ) / (r : ℝ)) := by rw [show 4 * M * (1 / (r : ℝ)) = 4 * M / (r : ℝ) by ring]; exact hcard
        _ ≤ 4 * M * (Real.exp (-Real.log M / (4 * Real.log (Q : ℝ))) * (r : ℝ) ^ (-(1 - σR))) :=
            mul_le_mul_of_nonneg_left hrank (by positivity)
        _ = _ := by ring
    have hsum_hi : ∑ r ∈ Sm_hi, (r : ℝ) ^ (-(1 - σR)) ≤ Real.exp 135 * (Real.log (Q : ℝ) / Real.log (P : ℝ)) ^ 3 := by
      have hp_bd : ∀ p ∈ S, (p : ℝ) ^ (-(1 - σR)) ≤ 3 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
        have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have hpow : (p : ℝ) ^ σR ≤ 3 := by
          have h1 : (p : ℝ) ^ σR ≤ (Q : ℝ) ^ σR := Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hpI.2) hσR_pos.le
          have h2 : (Q : ℝ) ^ σR = Real.exp 1 := by
            dsimp only [σR]; rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < Q))]
            congr 1; field_simp [hlogQ_pos.ne']
          linarith [Real.exp_one_lt_d9]
        have hsp : (p : ℝ) ^ (-(1 - σR)) = (p : ℝ) ^ σR * ((1 : ℝ) / (p : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; congr 1; ring
        rw [hsp]; exact mul_le_mul_of_nonneg_right hpow (by positivity)
      calc ∑ r ∈ Sm_hi, (r : ℝ) ^ (-(1 - σR))
          ≤ ∑ r ∈ Sm, (r : ℝ) ^ (-(1 - σR)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Sm) fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
        _ ≤ Real.exp (∑ p ∈ S, (p : ℝ) ^ (-(1 - σR))) := sum_smoothSq_rpow_le hS_pr N (1 - σR)
        _ ≤ Real.exp (3 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
            apply Real.exp_le_exp.mpr; rw [Finset.mul_sum]; exact Finset.sum_le_sum hp_bd
        _ ≤ Real.exp (3 * (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) + 45)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_primes_Icc_inv_le hP hPQ) (by norm_num))
        _ = Real.exp 135 * Real.exp ((3 : ℕ) * Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ))) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
        _ = Real.exp 135 * (Real.log (Q : ℝ) / Real.log (P : ℝ)) ^ 3 := by
            rw [Real.exp_nat_mul, Real.exp_log (div_pos hlogQ_pos hlogP_pos)]
    calc _ ≤ ∑ r ∈ Sm_hi, (4 * M * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ)))) * (r : ℝ) ^ (-(1 - σR)) :=
          Finset.sum_le_sum hpt
      _ = (4 * M * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ)))) * ∑ r ∈ Sm_hi, (r : ℝ) ^ (-(1 - σR)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * M * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ)))) * (Real.exp 135 * (Real.log (Q : ℝ) / Real.log (P : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left hsum_hi (by positivity)
      _ = 4 * Real.exp 135 * M * (Real.log (Q : ℝ) / Real.log (P : ℝ)) ^ 3 * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ))) := by ring
  refine (norm_add_le _ _).trans ?_
  have h1 : 0 ≤ M * ((Real.log (Q : ℝ) / Real.log (P : ℝ)) * (Real.log M) ^ (-(1 / 256 : ℝ))) := by positivity
  have h2 : 0 ≤ M * ((Real.log (Q : ℝ) / Real.log (P : ℝ)) ^ 3 * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ)))) := by positivity
  have hc1 : 2 * C_H * Real.exp 45 ≤ C_cof := by dsimp only [C_cof]; linarith [Real.exp_pos 135]
  have hc2 : 4 * Real.exp 135 ≤ C_cof := by dsimp only [C_cof]; linarith [mul_pos hC_H (Real.exp_pos 45)]
  have hb1 : 2 * C_H * Real.exp 45 * M * (Real.log (Q : ℝ) / Real.log (P : ℝ)) * (Real.log M) ^ (-(1 / 256 : ℝ)) ≤
      C_cof * (M * ((Real.log (Q : ℝ) / Real.log (P : ℝ)) * (Real.log M) ^ (-(1 / 256 : ℝ)))) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc1 h1
  have hb2 : 4 * Real.exp 135 * M * (Real.log (Q : ℝ) / Real.log (P : ℝ)) ^ 3 * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ))) ≤
      C_cof * (M * ((Real.log (Q : ℝ) / Real.log (P : ℝ)) ^ 3 * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ))))) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc2 h2
  linarith [hlo_bd, hhi_bd, hb1, hb2]

/-- Concrete non-vacuity witness for `CofactorHalasz`. -/
example :
    ∃ C_cof M₀ : ℝ, 0 < C_cof ∧ 256 ≤ M₀ ∧
      let S := (Finset.Icc 5 7).filter Nat.Prime
      ‖∑ m ∈ Finset.Ioc ⌊M₀⌋₊ ⌊2 * M₀⌋₊,
          (siftedChi ∅ (1 : DirichletCharacter ℂ 1) m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(0 : ℂ) * I)‖ ≤
        C_cof * M₀ * ((Real.log (7 : ℝ) / Real.log (5 : ℝ)) * (Real.log M₀) ^ (-(1 / 256 : ℝ)) +
          (Real.log (7 : ℝ) / Real.log (5 : ℝ)) ^ 3 * Real.exp (-Real.log M₀ / (4 * Real.log (7 : ℝ)))) := by
  obtain ⟨C_cof, M₀, hC, hM₀, hmain⟩ := cofactor_ramare_halasz_uncond
  refine ⟨C_cof, M₀, hC, hM₀, hmain M₀ le_rfl 1 ?_ 1 0 (by positivity) 5 7 le_rfl (by omega) ?_ ∅
    (by simp) (by simp) (Finset.disjoint_empty_left _) M₀ (2 * M₀) le_rfl (by linarith) le_rfl⟩
  · have hM34 : (16 : ℝ) ≤ M₀ ^ (3 / 4 : ℝ) := by
      have h1 : (256 : ℝ) ^ (3 / 4 : ℝ) = 64 := by
        rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith [Real.rpow_le_rpow (by norm_num) hM₀ (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hlog1 : 1 ≤ Real.log (M₀ ^ (3 / 4 : ℝ)) := by
      have he : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he.trans hM34)
    simpa using Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 1 / 125)
  · have h1 : (256 : ℝ) ^ (3 / 4 : ℝ) = 64 := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith [Real.rpow_le_rpow (by norm_num) hM₀ (by norm_num : (0 : ℝ) ≤ 3 / 4)]

end BallotBessel.ShortExpSum
