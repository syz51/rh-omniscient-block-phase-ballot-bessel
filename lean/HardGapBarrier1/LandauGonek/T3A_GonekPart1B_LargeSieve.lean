/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_GonekPart1A_Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Track 3A — Landau–Gonek Part 1B: Squarefree Totient Sum & Large-Sieve Brun–Titchmarsh

Proves unconditionally from `rational_additive_large_sieve_Ico` and `T3A_GonekPart1A_Defs`:
1. `sum_inv_totient_sqfree_ge_harmonic`: `harmonic Q ≤ ∑_{q ≤ Q, sqfree} 1 / φ(q)`.
2. `large_sieve_primes_short_interval`: `#{p prime ∈ [M, M + L)} ≤ 64 * L / log L` for all `L ≥ 2`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset OpenAI.PrimeGaps Foundations.LibANTGL1

namespace HardGapBarrier1.LandauGonek

noncomputable section

/-! ## 1. Squarefree Radical & Totient Lower Bound -/

/-- The squarefree radical `rad(n) = ∏_{p | n} p`. -/
def radical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

lemma radical_pos {n : ℕ} : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma radical_le {n : ℕ} (hn : 1 ≤ n) : radical n ≤ n :=
  Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)

private lemma prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) {s : Finset ℕ}
    (hdvd : p ∣ ∏ q ∈ s, q) : ∃ q ∈ s, p ∣ q := by
  induction s using Finset.induction_on with
  | empty =>
    simp at hdvd
    exact absurd hdvd hp.ne_one
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨q, hq, hpq⟩ := ih hps
      exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

lemma radical_squarefree (n : ℕ) : Squarefree (radical n) := by
  unfold radical
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp' : Nat.Prime p := Nat.prime_iff.mpr hp.prime
  have hmem : p ∣ ∏ q ∈ n.primeFactors, q := dvd_trans (dvd_mul_right p p) hpp
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp' hmem
  have hqp : p = q :=
    ((Nat.prime_of_mem_primeFactors hq).dvd_iff_eq hp'.ne_one).mp hpq |>.symm
  subst hqp
  rw [← Finset.mul_prod_erase _ _ hq] at hpp
  have hdvd_erase : p ∣ ∏ x ∈ n.primeFactors.erase p, x :=
    (mul_dvd_mul_iff_left hp'.ne_zero).mp hpp
  obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod hp' hdvd_erase
  have hne : r ≠ p := (Finset.mem_erase.mp hr).1
  have hrp : p = r :=
    ((Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2).dvd_iff_eq hp'.ne_one).mp hpr |>.symm
  exact hne hrp.symm

lemma primeFactors_radical (n : ℕ) : (radical n).primeFactors = n.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    unfold radical at hdvd
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
    have hqp : p = q := ((Nat.prime_of_mem_primeFactors hq).dvd_iff_eq hp.ne_one).mp hpq |>.symm
    subst hqp
    exact Nat.mem_primeFactors.mp hq
  · rintro ⟨hp, hdn, hn0⟩
    refine ⟨hp, ?_, radical_pos.ne'⟩
    unfold radical
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hdn, hn0⟩)

/-- Totient of a product of distinct primes equals the product of `p - 1`. -/
lemma totient_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    Nat.totient (∏ p ∈ P, p) = ∏ p ∈ P, (p - 1) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
      have hqp : p = q := ((hs q hq).dvd_iff_eq hp.ne_one).mp hpq |>.symm
      exact hps (hqp ▸ hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs]

/-- For any squarefree `q ≥ 1`, `∑_{n ≤ Q, rad n = q} 1/n ≤ 1 / φ(q)`. -/
lemma sum_inv_radical_eq_le (Q q : ℕ) (hsq : Squarefree q) :
    ∑ n ∈ (Finset.Icc 1 Q).filter (fun n => radical n = q), (1 : ℝ) / (n : ℝ) ≤
      (1 : ℝ) / (Nat.totient q : ℝ) := by
  set P := q.primeFactors
  have hq_prod : ∏ p ∈ P, p = q := Nat.prod_primeFactors_of_squarefree hsq
  have htot : (Nat.totient q : ℝ) = ∏ p ∈ P, ((p : ℝ) - 1) := by
    have h1 : Nat.totient q = ∏ p ∈ P, (p - 1) := by
      rw [← hq_prod]
      exact totient_prod_primes P fun p hp => Nat.prime_of_mem_primeFactors hp
    rw [h1, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  set E : Finset (P → ℕ) := Fintype.piFinset (fun _ : P => Finset.Icc 1 Q)
  let φ : ℕ → (P → ℕ) := fun n p => n.factorization p.1
  have hmaps : ∀ n ∈ (Finset.Icc 1 Q).filter (fun n => radical n = q), φ n ∈ E := by
    intro n hn
    obtain ⟨hnI, hrad⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnQ⟩ := Finset.mem_Icc.mp hnI
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_Icc]
    have hpP : p.1 ∈ n.primeFactors := by
      rw [← primeFactors_radical n, hrad]; exact p.2
    have hpos : 1 ≤ n.factorization p.1 :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hle : n.factorization p.1 ≤ Q := by
      have hp2 : 2 ≤ p.1 := (Nat.prime_of_mem_primeFactors p.2).two_le
      have hdvd : p.1 ^ (n.factorization p.1) ∣ n := Nat.ordProj_dvd n p.1
      have hpow : p.1 ^ (n.factorization p.1) ≤ n := Nat.le_of_dvd (by omega) hdvd
      have h2pow : n.factorization p.1 < 2 ^ (n.factorization p.1) := Nat.lt_two_pow_self
      have hmono : 2 ^ (n.factorization p.1) ≤ p.1 ^ (n.factorization p.1) :=
        Nat.pow_le_pow_left hp2 _
      omega
    exact ⟨hpos, hle⟩
  have hinj : ∀ n₁ ∈ (Finset.Icc 1 Q).filter (fun n => radical n = q),
      ∀ n₂ ∈ (Finset.Icc 1 Q).filter (fun n => radical n = q), φ n₁ = φ n₂ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ heq
    obtain ⟨hn₁I, hrad₁⟩ := Finset.mem_filter.mp hn₁
    obtain ⟨hn₂I, hrad₂⟩ := Finset.mem_filter.mp hn₂
    have hn₁0 : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp hn₁I).1; omega
    have hn₂0 : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp hn₂I).1; omega
    apply Nat.eq_of_factorization_eq hn₁0 hn₂0
    intro p
    by_cases hp : p ∈ P
    · exact congrFun heq ⟨p, hp⟩
    · have h1 : p ∉ n₁.factorization.support := by
        rw [Nat.support_factorization, ← primeFactors_radical n₁, hrad₁]; exact hp
      have h2 : p ∉ n₂.factorization.support := by
        rw [Nat.support_factorization, ← primeFactors_radical n₂, hrad₂]; exact hp
      rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
  have hval : ∀ n ∈ (Finset.Icc 1 Q).filter (fun n => radical n = q),
      (1 : ℝ) / (n : ℝ) = ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p) := by
    intro n hn
    obtain ⟨hnI, hrad⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
    have hfac : n = ∏ p ∈ P, p ^ (n.factorization p) := by
      have hpf : n.primeFactors = P := by rw [← primeFactors_radical n, hrad]
      have h0 : n.factorization.prod (fun p k => p ^ k) = n :=
        Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization, hpf] at h0
      exact h0.symm
    have hfacR : (n : ℝ) = ∏ p : P, (p.1 : ℝ) ^ (φ n p) := by
      rw [Finset.prod_coe_sort P (fun p => (p : ℝ) ^ (n.factorization p))]
      exact_mod_cast hfac
    rw [hfacR, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [one_div, inv_pow]
  have hsum_le : ∑ n ∈ (Finset.Icc 1 Q).filter (fun n => radical n = q), (1 : ℝ) / (n : ℝ) ≤
      ∑ e ∈ E, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) := by
    calc ∑ n ∈ (Finset.Icc 1 Q).filter (fun n => radical n = q), (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ (Finset.Icc 1 Q).filter (fun n => radical n = q),
            ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p) := Finset.sum_congr rfl hval
      _ = ∑ e ∈ ((Finset.Icc 1 Q).filter (fun n => radical n = q)).image φ,
            ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) := by
          symm
          exact Finset.sum_image fun x hx y hy hxy => hinj x hx y hy hxy
      _ ≤ ∑ e ∈ E, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro e he
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
          exact hmaps n hn
  have hprod : ∑ e ∈ E, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) =
      ∏ p : P, ∑ k ∈ Finset.Icc 1 Q, ((1 : ℝ) / (p.1 : ℝ)) ^ k := by
    rw [Finset.prod_univ_sum]
  rw [htot, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_coe_sort P]
  refine hsum_le.trans ?_
  rw [hprod]
  refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) (fun p _ => ?_)
  have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors p.2).two_le
  have hppos : (0 : ℝ) < (p.1 : ℝ) := by linarith
  have hsubpos : (0 : ℝ) < (p.1 : ℝ) - 1 := by linarith
  have hrew : ∑ k ∈ Finset.Icc 1 Q, ((1 : ℝ) / (p.1 : ℝ)) ^ k =
      ((1 : ℝ) / (p.1 : ℝ)) * ∑ j ∈ Finset.range Q, ((1 : ℝ) / (p.1 : ℝ)) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
  rw [hrew]
  have hr_lt : (1 : ℝ) / (p.1 : ℝ) < 1 := by rw [div_lt_one hppos]; linarith
  have hge : ∑ j ∈ Finset.range Q, ((1 : ℝ) / (p.1 : ℝ)) ^ j =
      (1 - ((1 : ℝ) / (p.1 : ℝ)) ^ Q) / (1 - (1 : ℝ) / (p.1 : ℝ)) := by
    rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hge]
  have hnum : 1 - ((1 : ℝ) / (p.1 : ℝ)) ^ Q ≤ 1 := by
    have : 0 ≤ ((1 : ℝ) / (p.1 : ℝ)) ^ Q := by positivity
    linarith
  have hden_pos : 0 < 1 - (1 : ℝ) / (p.1 : ℝ) := by linarith
  calc ((1 : ℝ) / (p.1 : ℝ)) * ((1 - ((1 : ℝ) / (p.1 : ℝ)) ^ Q) / (1 - (1 : ℝ) / (p.1 : ℝ)))
      ≤ ((1 : ℝ) / (p.1 : ℝ)) * (1 / (1 - (1 : ℝ) / (p.1 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hnum hden_pos.le
    _ = ((p.1 : ℝ) - 1)⁻¹ := by
        field_simp [hppos.ne', hsubpos.ne']

/-- **`harmonic Q ≤ ∑_{q ≤ Q, sqfree} 1 / φ(q)`.** -/
theorem sum_inv_totient_sqfree_ge_harmonic (Q : ℕ) :
    (harmonic Q : ℝ) ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / (Nat.totient q : ℝ) := by
  have hharm : (harmonic Q : ℝ) = ∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / (n : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine Finset.sum_congr rfl fun n _ => by simp [one_div]
  rw [hharm]
  have hmaps : ∀ n ∈ Finset.Icc 1 Q, radical n ∈ (Finset.Icc 1 Q).filter Squarefree := by
    intro n hn
    obtain ⟨hn1, hnQ⟩ := Finset.mem_Icc.mp hn
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨radical_pos, le_trans (radical_le hn1) hnQ⟩, radical_squarefree n⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun q hq => sum_inv_radical_eq_le Q q (Finset.mem_filter.mp hq).2

/-! ## 2. Harmonic Bounds & Large-Sieve Brun–Titchmarsh -/

lemma log_add_one_le_harmonic (Q : ℕ) : Real.log ((Q : ℝ) + 1) ≤ (harmonic Q : ℝ) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ))
    have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (1 : ℝ) / (k : ℝ) := by
      push_cast; field_simp [hkpos.ne']; ring
    linarith
  have htel : Real.log ((Q : ℝ) + 1) =
      ∑ k ∈ Finset.Icc 1 Q, Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    induction Q with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ← ih]
      rw [Real.log_div (by positivity) (by positivity)]
      push_cast; ring
  rw [htel, harmonic_eq_sum_Icc]
  push_cast
  refine Finset.sum_le_sum fun k hk => ?_
  simpa [one_div] using hstep k (Finset.mem_Icc.mp hk).1

lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [harmonic_succ]
      push_cast
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hstep : ((m : ℝ) + 1)⁻¹ ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1))
        have hdiv : Real.log ((m : ℝ) / ((m : ℝ) + 1)) = -Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [hdiv] at h
        have hsub : 1 - (m : ℝ) / ((m : ℝ) + 1) = ((m : ℝ) + 1)⁻¹ := by
          field_simp; ring
        linarith
      have hlogm : Real.log (((m : ℝ) + 1) / (m : ℝ)) = Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) :=
        Real.log_div (by positivity) hmpos.ne'
      linarith [ih hm]

lemma rat_den_nat_div {a q : ℕ} (hq : q ≠ 0) (hcop : Nat.Coprime a q) :
    ((a : ℚ) / (q : ℚ)).den = q := by
  have h1 : (a : ℚ) / (q : ℚ) = Rat.divInt (a : ℤ) (q : ℤ) := by
    rw [Rat.divInt_eq_div]; simp
  rw [h1]
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hcop' : (a : ℤ).natAbs.Coprime (q : ℤ).natAbs := by simpa using hcop
  simpa [Rat.divInt_eq_div] using Rat.den_div_eq_of_coprime hqpos hcop'

/-- **Large-Sieve Brun–Titchmarsh bound:** for all `M : ℕ` and `L ≥ 2`, the number of primes
in `[M, M + L)` is `≤ 64 * L / log L`. Proved unconditionally from `rational_additive_large_sieve_Ico`. -/
theorem large_sieve_primes_short_interval (M L : ℕ) (hL : 2 ≤ L) :
    (((Finset.Ico M (M + L)).filter Nat.Prime).card : ℝ) ≤
      64 * (L : ℝ) / Real.log (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hlogLpos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  by_cases hsmall : L < 64
  · have hcard : ((Finset.Ico M (M + L)).filter Nat.Prime).card ≤ L :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hlog64 : Real.log (L : ℝ) ≤ 64 := by
      have h1 : (L : ℝ) ≤ 64 := by exact_mod_cast hsmall.le
      linarith [Real.log_le_sub_one_of_pos hLpos]
    rw [le_div_iff₀ hlogLpos]
    have hcardR : (((Finset.Ico M (M + L)).filter Nat.Prime).card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast hcard
    nlinarith
  · have hL64 : 64 ≤ L := by omega
    set Q : ℕ := Nat.floor ((L : ℝ) ^ (1 / 3 : ℝ)) with hQdef
    have hL64R : (64 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL64
    have h4cube : (4 : ℝ) ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (4 : ℝ) ^ (3 : ℝ) ≤ (L : ℝ) := by norm_num; linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul (by positivity)] at h2
      norm_num at h2
      exact h2
    have hQ4 : 4 ≤ Q := Nat.le_floor h4cube
    have hQpos : 0 < Q := by omega
    have hQ_le : (Q : ℝ) ≤ (L : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hQ_lt : (L : ℝ) ^ (1 / 3 : ℝ) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
    set S : Finset ℕ := (Finset.Ico M (M + L)).filter (fun p => Nat.Prime p ∧ Q < p)
    have hsplit : ((Finset.Ico M (M + L)).filter Nat.Prime).card ≤ Q + S.card := by
      have hsub : (Finset.Ico M (M + L)).filter Nat.Prime ⊆ (Finset.Icc 1 Q) ∪ S := by
        intro p hp
        obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
        by_cases hle : p ≤ Q
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hpp.one_le, hle⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpI, hpp, by omega⟩)
      calc ((Finset.Ico M (M + L)).filter Nat.Prime).card
          ≤ ((Finset.Icc 1 Q) ∪ S).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 Q).card + S.card := Finset.card_union_le _ _
        _ = Q + S.card := by simp
    set sqQ : Finset ℕ := (Finset.Icc 1 Q).filter Squarefree
    let ratOf : (Σ _ : ℕ, ℕ) → ℚ := fun p => (p.2 : ℚ) / (p.1 : ℚ)
    set pairs : Finset (Σ _ : ℕ, ℕ) := sqQ.sigma coprimeResidues
    set rats : Finset ℚ := pairs.image ratOf
    have hrat_inj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, ratOf p₁ = ratOf p₂ → p₁ = p₂ := by
      rintro ⟨q₁, a₁⟩ hp₁ ⟨q₂, a₂⟩ hp₂ heq
      rw [Finset.mem_sigma] at hp₁ hp₂
      dsimp only at hp₁ hp₂
      have hq₁ : q₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁.1).1).1; omega
      have hq₂ : q₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂.1).1).1; omega
      have h1 : (ratOf ⟨q₁, a₁⟩).den = q₁ := rat_den_nat_div hq₁ (Finset.mem_filter.mp hp₁.2).2
      have h2 : (ratOf ⟨q₂, a₂⟩).den = q₂ := rat_den_nat_div hq₂ (Finset.mem_filter.mp hp₂.2).2
      have hqeq : q₁ = q₂ := by rw [← h1, heq, h2]
      subst hqeq
      have haeq : (a₁ : ℚ) = (a₂ : ℚ) := by
        have hqne : (q₁ : ℚ) ≠ 0 := by positivity
        exact (div_left_inj₀ hqne).mp heq
      have : a₁ = a₂ := by exact_mod_cast haeq
      subst this; rfl
    have hrats_spec : ∀ r ∈ rats, 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q := by
      intro r hr
      obtain ⟨⟨q, a⟩, hp, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_sigma] at hp
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1
      obtain ⟨ha_lt, hcop⟩ := Finset.mem_filter.mp hp.2
      rw [Finset.mem_range] at ha_lt
      have hqposQ : (0 : ℚ) < (q : ℚ) := by positivity
      refine ⟨by positivity, (div_lt_one hqposQ).mpr (by exact_mod_cast ha_lt), ?_⟩
      rw [rat_den_nat_div (by omega) hcop]
      exact hqQ
    let indS : ℕ → ℂ := fun n => if n ∈ S then 1 else 0
    have hLS := rational_additive_large_sieve_Ico rats hQpos hrats_spec M L indS
    have hnormSq : ∑ n ∈ Finset.Ico M (M + L), ‖indS n‖ ^ 2 = (S.card : ℝ) := by
      have hsubS : S ⊆ Finset.Ico M (M + L) := Finset.filter_subset _ _
      calc ∑ n ∈ Finset.Ico M (M + L), ‖indS n‖ ^ 2
          = ∑ n ∈ Finset.Ico M (M + L), if n ∈ S then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun n _ => ?_
              simp only [indS]; split_ifs <;> simp
        _ = (S.card : ℝ) := by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsubS]; simp
    have hLHS_lower : (S.card : ℝ) ^ 2 *
        (∑ q ∈ sqQ, (1 : ℝ) / (Nat.totient q : ℝ)) ≤
        ∑ r ∈ rats, ‖∑ n ∈ Finset.Ico M (M + L), indS n * bvExp ((n : ℝ) * (r : ℝ))‖ ^ 2 := by
      rw [Finset.sum_image (fun x hx y hy hxy => hrat_inj x hx y hy hxy)]
      dsimp only [pairs]
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hqI, hsq⟩ := Finset.mem_filter.mp hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hqQ : q ≤ Q := (Finset.mem_Icc.mp hqI).2
      have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hsum_eq : ∑ a ∈ coprimeResidues q,
          ∑ n ∈ Finset.Ico M (M + L), indS n * bvExp ((n : ℝ) * ((ratOf ⟨q, a⟩ : ℚ) : ℝ)) =
          (ArithmeticFunction.moebius q : ℂ) * (S.card : ℂ) := by
        rw [Finset.sum_comm]
        have hsubS : S ⊆ Finset.Ico M (M + L) := Finset.filter_subset _ _
        have h0 : ∀ n ∈ Finset.Ico M (M + L),
            ∑ a ∈ coprimeResidues q, indS n * bvExp ((n : ℝ) * ((ratOf ⟨q, a⟩ : ℚ) : ℝ)) =
              if n ∈ S then (ArithmeticFunction.moebius q : ℂ) else 0 := by
          intro n _
          by_cases hnS : n ∈ S
          · rw [ite_eq_left_iff.mpr fun h => absurd hnS h]
            have hnp : Nat.Prime n := (Finset.mem_filter.mp hnS).2.1
            have hnQ : Q < n := (Finset.mem_filter.mp hnS).2.2
            have hcop : Nat.Coprime n q := by
              rw [hnp.coprime_iff_not_dvd]
              intro hdvd
              have := Nat.le_of_dvd (by omega) hdvd
              omega
            have hrew : ∀ a ∈ coprimeResidues q,
                indS n * bvExp ((n : ℝ) * ((ratOf ⟨q, a⟩ : ℚ) : ℝ)) =
                  bvExp ((n : ℝ) * ((a : ℝ) / (q : ℝ))) := fun a _ => by
              simp [indS, hnS, ratOf]
            rw [Finset.sum_congr rfl hrew, ramanujanSum_mul_coprime q n hq1 hcop]
          · simp [indS, hnS]
        rw [Finset.sum_congr rfl h0, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsubS,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hmu_norm : ‖(ArithmeticFunction.moebius q : ℂ)‖ = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      have hCS : (S.card : ℝ) ^ 2 ≤ (Nat.totient q : ℝ) *
          ∑ a ∈ coprimeResidues q,
            ‖∑ n ∈ Finset.Ico M (M + L),
              indS n * bvExp ((n : ℝ) * ((ratOf ⟨q, a⟩ : ℚ) : ℝ))‖ ^ 2 := by
        have h1 : (S.card : ℝ) ≤ ∑ a ∈ coprimeResidues q,
            ‖∑ n ∈ Finset.Ico M (M + L),
              indS n * bvExp ((n : ℝ) * ((ratOf ⟨q, a⟩ : ℚ) : ℝ))‖ := by
          have hnrm : ‖(ArithmeticFunction.moebius q : ℂ) * (S.card : ℂ)‖ = (S.card : ℝ) := by
            rw [norm_mul, hmu_norm, one_mul, Complex.norm_natCast]
          rw [← hnrm, ← hsum_eq]
          exact norm_sum_le _ _
        have hsq1 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (coprimeResidues q) (fun _ => (1 : ℝ))
          (fun a => ‖∑ n ∈ Finset.Ico M (M + L),
            indS n * bvExp ((n : ℝ) * ((ratOf ⟨q, a⟩ : ℚ) : ℝ))‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_coprimeResidues] at hcs
        exact hsq1.trans hcs
      rw [mul_one_div, div_le_iff₀ htot_pos, mul_comm]
      exact hCS
    have hS_bound : (S.card : ℝ) ≤ 48 * (L : ℝ) / Real.log (L : ℝ) := by
      by_cases hS0 : S.card = 0
      · rw [hS0, Nat.cast_zero]; positivity
      have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hS0)
      have hcomb : (S.card : ℝ) ^ 2 * (harmonic Q : ℝ) ≤
          ((L : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)) * (S.card : ℝ) :=
        calc (S.card : ℝ) ^ 2 * (harmonic Q : ℝ)
            ≤ (S.card : ℝ) ^ 2 * (∑ q ∈ sqQ, (1 : ℝ) / (Nat.totient q : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_totient_sqfree_ge_harmonic Q) (sq_nonneg _)
          _ ≤ ∑ r ∈ rats, ‖∑ n ∈ Finset.Ico M (M + L), indS n * bvExp ((n : ℝ) * (r : ℝ))‖ ^ 2 :=
              hLHS_lower
          _ ≤ ((L : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)) * (S.card : ℝ) := by
              rw [← hnormSq]; exact hLS
      have hcancel : (S.card : ℝ) * (harmonic Q : ℝ) ≤
          (L : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) := by
        nlinarith [hcomb, hSpos]
      have hharm_lo : (1 / 3 : ℝ) * Real.log (L : ℝ) ≤ (harmonic Q : ℝ) := by
        have h2 : (1 / 3 : ℝ) * Real.log (L : ℝ) ≤ Real.log ((Q : ℝ) + 1) := by
          have : Real.log ((L : ℝ) ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * Real.log (L : ℝ) :=
            Real.log_rpow hLpos (1 / 3 : ℝ) |> fun h => by linarith
          rw [← this]
          exact Real.log_le_log (by positivity) hQ_lt.le
        exact h2.trans (log_add_one_le_harmonic Q)
      have hharm_hi : (harmonic (Q ^ 2) : ℝ) ≤ 1 + 2 * Real.log (Q : ℝ) := by
        have h := harmonic_le_one_add_log (show 1 ≤ Q ^ 2 by nlinarith)
        push_cast at h
        rw [Real.log_pow] at h
        push_cast at h
        exact h
      have hQ2_term : (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) ≤ 3 * (L : ℝ) := by
        have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
        have hQ4R : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ4
        have hlogQ : Real.log (Q : ℝ) ≤ (Q : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos hQposR) (by linarith)
        have h1 : (harmonic (Q ^ 2) : ℝ) ≤ 3 * (Q : ℝ) := by linarith
        have hQ3 : (Q : ℝ) ^ 3 ≤ (L : ℝ) := by
          have h := pow_le_pow_left₀ (by positivity) hQ_le 3
          have hr : ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (L : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
            norm_num
          linarith
        calc (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)
            ≤ (Q : ℝ) ^ 2 * (3 * (Q : ℝ)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = 3 * (Q : ℝ) ^ 3 := by ring
          _ ≤ 3 * (L : ℝ) := by linarith
      rw [le_div_iff₀ hlogLpos]
      have h1 : (S.card : ℝ) * ((1 / 3 : ℝ) * Real.log (L : ℝ)) ≤ 4 * (L : ℝ) := by
        calc (S.card : ℝ) * ((1 / 3 : ℝ) * Real.log (L : ℝ))
            ≤ (S.card : ℝ) * (harmonic Q : ℝ) :=
              mul_le_mul_of_nonneg_left hharm_lo (Nat.cast_nonneg _)
          _ ≤ (L : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) := hcancel
          _ ≤ 4 * (L : ℝ) := by linarith
      linarith
    have hQ_bound : (Q : ℝ) ≤ 16 * (L : ℝ) / Real.log (L : ℝ) := by
      rw [le_div_iff₀ hlogLpos]
      have hlog_le : Real.log (L : ℝ) ≤ 3 * (L : ℝ) ^ (1 / 3 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (L : ℝ) ^ (1 / 3 : ℝ))
        rw [Real.log_rpow hLpos] at h
        linarith
      have hQ_rpow : (Q : ℝ) * (3 * (L : ℝ) ^ (1 / 3 : ℝ)) ≤ 3 * (L : ℝ) := by
        have hge1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by linarith
        have hcube : (L : ℝ) ^ (1 / 3 : ℝ) * ((L : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ)) =
            (L : ℝ) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
        nlinarith [hQ_le, hge1, hcube]
      calc (Q : ℝ) * Real.log (L : ℝ)
          ≤ (Q : ℝ) * (3 * (L : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
        _ ≤ 3 * (L : ℝ) := hQ_rpow
        _ ≤ 16 * (L : ℝ) := by linarith
    have hsplitR : (((Finset.Ico M (M + L)).filter Nat.Prime).card : ℝ) ≤ (Q : ℝ) + (S.card : ℝ) := by
      exact_mod_cast hsplit
    calc (((Finset.Ico M (M + L)).filter Nat.Prime).card : ℝ)
        ≤ (Q : ℝ) + (S.card : ℝ) := hsplitR
      _ ≤ 16 * (L : ℝ) / Real.log (L : ℝ) + 48 * (L : ℝ) / Real.log (L : ℝ) :=
          add_le_add hQ_bound hS_bound
      _ = 64 * (L : ℝ) / Real.log (L : ℝ) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `large_sieve_primes_short_interval` instantiates on `[10, 20)` and
`sum_inv_totient_sqfree_ge_harmonic` on `Q = 6`. -/
example :
    (harmonic 6 : ℝ) ≤ ∑ q ∈ (Finset.Icc 1 6).filter Squarefree, (1 : ℝ) / (Nat.totient q : ℝ) ∧
    (((Finset.Ico 10 20).filter Nat.Prime).card : ℝ) ≤ 64 * 10 / Real.log 10 :=
  ⟨sum_inv_totient_sqfree_ge_harmonic 6,
   by simpa using large_sieve_primes_short_interval 10 10 (by omega)⟩

end HardGapBarrier1.LandauGonek
