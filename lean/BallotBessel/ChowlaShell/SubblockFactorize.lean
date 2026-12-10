/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.CircleMethodParseval
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Subblock Pair Factorization (`SubblockFactorize`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) structural factorization of
difference pairs `(d₁, d₂) ∈ D_I × D_I` with `d₁ = d₂ + m` (`m ≥ 1`) and `gcd(d₁, d₂) = b`:
1. `subblock_mul_prime_unique`: uniqueness of `n * p = n' * p'` for `n, n' ∈ D_S`, `p, p' ∈ P_{i_max}`.
2. `primeFamily_pair_factorize`: abstract `PrimeFamily` decomposition `d₁ = b * (n₁ * p₁)`,
   `d₂ = b * (n₂ * p₂)` with `n₁, n₂ ∈ D_{I_rem \ {i_max}}`, `p₁, p₂ ∈ P_{i_max}`, pairwise
   coprimality of `(n₁, n₂, m / b)`, and `n₁ * p₁ = n₂ * p₂ + m / b`.
3. `subblock_pair_factorize`: Pilatte-family specialization adding `n₁ < p₁^{1/10}`, `n₂ < p₂^{1/10}`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real
open BallotBessel.PilatteWalks

noncomputable section

/-- Uniqueness of factorization `n * p = n' * p'` for `n, n' ∈ D_S` and `p, p' ∈ P_{i_max}` when
`i_max ∉ S`. -/
lemma subblock_mul_prime_unique {J : ℕ} {P : Fin J → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {S : Finset (Fin J)} {i_max : Fin J} (hi : i_max ∉ S)
    {n n' p p' : ℕ} (_hn : n ∈ subblockProducts P S) (hn' : n' ∈ subblockProducts P S)
    (hp : p ∈ P i_max) (hp' : p' ∈ P i_max) (heq : n * p = n' * p') :
    n = n' ∧ p = p' := by
  have hp_pr := (hP.1 i_max p hp).1
  have hp'_pr := (hP.1 i_max p' hp').1
  have hpdvd : p ∣ n' * p' := heq ▸ dvd_mul_left p n
  rcases hp_pr.dvd_mul.mp hpdvd with hpn' | hpp'
  · exfalso
    obtain ⟨f', hf', rfl⟩ := mem_subblockProducts_iff.mp hn'
    obtain ⟨j, _, hpj⟩ := natPrime_dvd_finset_prod hp_pr hpn'
    have hpeq := (Nat.prime_dvd_prime_iff_eq hp_pr (hP.1 j.1 _ (hf' j)).1).mp hpj
    have hne : i_max ≠ j.1 := fun h => hi (h ▸ j.2)
    exact Finset.disjoint_left.mp (hP.2.1 i_max j.1 hne) hp (hpeq ▸ hf' j)
  · have hpp : p = p' := (Nat.prime_dvd_prime_iff_eq hp_pr hp'_pr).mp hpp'
    exact ⟨Nat.eq_of_mul_eq_mul_right hp_pr.pos (hpp ▸ heq), hpp⟩

/-- Abstract `PrimeFamily` factorization of `(d₁, d₂) ∈ D_I × D_I` with `d₁ = d₂ + m` and `gcd = b`. -/
lemma primeFamily_pair_factorize {J m b d₁ d₂ : ℕ} {P : Fin J → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {I : Finset (Fin J)} (hm1 : 1 ≤ m)
    (hd1_sub : d₁ ∈ subblockProducts P I) (hd2_sub : d₂ ∈ subblockProducts P I)
    (heq_m : d₁ = d₂ + m) (hgcd : Nat.gcd d₁ d₂ = b) :
    let I_b : Finset (Fin J) := I.filter (fun j => ∃ p ∈ P j, p ∣ b)
    let I_rem : Finset (Fin J) := I \ I_b
    ∃ hne : I_rem.Nonempty,
      let i_max : Fin J := I_rem.max' hne
      ∃ f1 : I → ℕ, (∀ j : I, f1 j ∈ P j.1) ∧ (∏ j : I, f1 j = d₁) ∧
      ∃ f2 : I → ℕ, (∀ j : I, f2 j ∈ P j.1) ∧ (∏ j : I, f2 j = d₂) ∧
      let S := I_rem.erase i_max
      let n₁ := ∏ j : S, f1 ⟨j.1, ((Finset.erase_subset _ _).trans Finset.sdiff_subset) j.2⟩
      let n₂ := ∏ j : S, f2 ⟨j.1, ((Finset.erase_subset _ _).trans Finset.sdiff_subset) j.2⟩
      let p₁ := f1 ⟨i_max, (Finset.mem_sdiff.mp (Finset.max'_mem I_rem hne)).1⟩
      let p₂ := f2 ⟨i_max, (Finset.mem_sdiff.mp (Finset.max'_mem I_rem hne)).1⟩
      d₁ = b * (n₁ * p₁) ∧ d₂ = b * (n₂ * p₂) ∧
      Nat.Coprime n₁ n₂ ∧ Nat.Coprime n₁ (m / b) ∧ Nat.Coprime n₂ (m / b) ∧
      n₁ * p₁ = n₂ * p₂ + m / b := by
  intro I_b I_rem
  have hb_dvd : b ∣ m := by
    have h1 : b ∣ d₁ := hgcd ▸ Nat.gcd_dvd_left d₁ d₂
    have h2 : b ∣ d₂ := hgcd ▸ Nat.gcd_dvd_right d₁ d₂
    have h3 := Nat.dvd_sub h1 h2
    rw [heq_m, Nat.add_sub_cancel_left] at h3; exact h3
  have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb_dvd (by omega)
  obtain ⟨f1, hf1, hpr1⟩ := mem_subblockProducts_iff.mp hd1_sub
  obtain ⟨f2, hf2, hpr2⟩ := mem_subblockProducts_iff.mp hd2_sub
  have huniq_P : ∀ (f : I → ℕ), (∀ j : I, f j ∈ P j.1) → ∀ (j : I) (q : ℕ), q ∈ P j.1 →
      q ∣ ∏ k : I, f k → q = f j := fun f hf j q hq hdvd => by
    have hq_pr := (hP.1 j.1 q hq).1
    obtain ⟨k, _, hqk⟩ := natPrime_dvd_finset_prod hq_pr hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq hq_pr (hP.1 k.1 _ (hf k)).1).mp hqk
    have hjk : j = k := Subtype.ext (by
      by_contra hne; exact Finset.disjoint_left.mp (hP.2.1 j.1 k.1 hne) hq (heq ▸ hf k))
    subst hjk; exact heq
  have hIb_iff : ∀ j : I, j.1 ∈ I_b ↔ f1 j = f2 j := fun j => by
    constructor
    · intro hjb
      obtain ⟨q, hqP, hqb⟩ := (Finset.mem_filter.mp hjb).2
      have h1 := huniq_P f1 hf1 j q hqP (hpr1 ▸ hqb.trans (hgcd ▸ Nat.gcd_dvd_left d₁ d₂))
      have h2 := huniq_P f2 hf2 j q hqP (hpr2 ▸ hqb.trans (hgcd ▸ Nat.gcd_dvd_right d₁ d₂))
      exact h1.symm.trans h2
    · intro heq
      refine Finset.mem_filter.mpr ⟨j.2, f1 j, hf1 j, ?_⟩
      rw [← hgcd]
      exact Nat.dvd_gcd (hpr1 ▸ Finset.dvd_prod_of_mem f1 (Finset.mem_univ j))
        (hpr2 ▸ heq ▸ Finset.dvd_prod_of_mem f2 (Finset.mem_univ j))
  have hIrem_ne : I_rem.Nonempty := by
    by_contra hemp_r
    rw [Finset.not_nonempty_iff_eq_empty] at hemp_r
    have hsub : I ⊆ I_b := Finset.sdiff_eq_empty_iff_subset.mp hemp_r
    have : d₁ = d₂ := by
      rw [← hpr1, ← hpr2]; exact Finset.prod_congr rfl fun j _ => (hIb_iff j).mp (hsub j.2)
    omega
  refine ⟨hIrem_ne, f1, hf1, hpr1, f2, hf2, hpr2, ?_⟩
  set i_max : Fin J := I_rem.max' hIrem_ne
  have himax_mem : i_max ∈ I_rem := Finset.max'_mem I_rem hIrem_ne
  have himax_I : i_max ∈ I := (Finset.mem_sdiff.mp himax_mem).1
  set S := I_rem.erase i_max
  have hS_sub : S ⊆ I := (Finset.erase_subset _ _).trans Finset.sdiff_subset
  set n₁ := ∏ j : S, f1 ⟨j.1, hS_sub j.2⟩
  set n₂ := ∏ j : S, f2 ⟨j.1, hS_sub j.2⟩
  set p₁ := f1 ⟨i_max, himax_I⟩
  set p₂ := f2 ⟨i_max, himax_I⟩
  have hb_eq : b = ∏ j : I_b, f1 ⟨j.1, (Finset.mem_filter.mp j.2).1⟩ := by
    have hsqf : Squarefree d₁ := by
      rw [← hpr1, Nat.squarefree_iff_prime_squarefree]
      intro q hq hq2
      obtain ⟨j, _, hqj⟩ := natPrime_dvd_finset_prod hq (dvd_trans (dvd_mul_left q q) hq2)
      have hqeq : q = f1 j := (Nat.prime_dvd_prime_iff_eq hq (hP.1 j.1 _ (hf1 j)).1).mp hqj
      subst hqeq
      have hsp := (Finset.mul_prod_erase Finset.univ f1 (Finset.mem_univ j)).symm
      rw [hsp] at hq2
      obtain ⟨k, hk, hqk⟩ := natPrime_dvd_finset_prod hq ((mul_dvd_mul_iff_left hq.ne_zero).mp hq2)
      have hkeq := (Nat.prime_dvd_prime_iff_eq hq (hP.1 k.1 _ (hf1 k)).1).mp hqk
      have hjk : j = k := Subtype.ext (by
        by_contra hne; exact Finset.disjoint_left.mp (hP.2.1 j.1 k.1 hne) (hf1 j) (hkeq ▸ hf1 k))
      exact (Finset.mem_erase.mp hk).1 hjk.symm
    have hb_sqf : Squarefree b := hsqf.squarefree_of_dvd (hgcd ▸ Nat.gcd_dvd_left d₁ d₂)
    have hb_pf : b.primeFactors = Finset.univ.image (fun j : I_b => f1 ⟨j.1, (Finset.mem_filter.mp j.2).1⟩) := by
      ext q; simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hq, hqb, _⟩
        have hqd1 : q ∣ ∏ k : I, f1 k := hpr1 ▸ hqb.trans (hgcd ▸ Nat.gcd_dvd_left d₁ d₂)
        obtain ⟨j, _, hqj⟩ := natPrime_dvd_finset_prod hq hqd1
        have hqeq : q = f1 j := (Nat.prime_dvd_prime_iff_eq hq (hP.1 j.1 _ (hf1 j)).1).mp hqj
        have hj_b : j.1 ∈ I_b := Finset.mem_filter.mpr ⟨j.2, q, hqeq ▸ hf1 j, hqb⟩
        exact ⟨⟨j.1, hj_b⟩, hqeq.symm⟩
      · rintro ⟨⟨j, hj_b⟩, rfl⟩
        have hjI : j ∈ I := (Finset.mem_filter.mp hj_b).1
        have hdvd_g : f1 ⟨j, hjI⟩ ∣ Nat.gcd d₁ d₂ :=
          Nat.dvd_gcd (hpr1 ▸ Finset.dvd_prod_of_mem f1 (Finset.mem_univ (⟨j, hjI⟩ : I)))
            (hpr2 ▸ (hIb_iff ⟨j, hjI⟩).mp hj_b ▸ Finset.dvd_prod_of_mem f2 (Finset.mem_univ (⟨j, hjI⟩ : I)))
        exact ⟨(hP.1 j _ (hf1 ⟨j, hjI⟩)).1, hgcd ▸ hdvd_g, hb_pos.ne'⟩
    have hinj_b : Set.InjOn (fun j : I_b => f1 ⟨j.1, (Finset.mem_filter.mp j.2).1⟩) (Finset.univ : Finset I_b) := by
      intro j1 _ j2 _ heq; apply Subtype.ext; by_contra hne
      dsimp only at heq
      have h1 : f1 ⟨j1.1, (Finset.mem_filter.mp j1.2).1⟩ ∈ P j1.1 := hf1 _
      have h2 : f1 ⟨j2.1, (Finset.mem_filter.mp j2.2).1⟩ ∈ P j2.1 := hf1 _
      rw [← heq] at h2
      exact Finset.disjoint_left.mp (hP.2.1 j1.1 j2.1 hne) h1 h2
    calc b = ∏ q ∈ b.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hb_sqf).symm
      _ = ∏ q ∈ Finset.univ.image (fun j : I_b => f1 ⟨j.1, (Finset.mem_filter.mp j.2).1⟩), q := by rw [hb_pf]
      _ = ∏ j : I_b, f1 ⟨j.1, (Finset.mem_filter.mp j.2).1⟩ := Finset.prod_image hinj_b
  have hsplit_prod : ∀ (f : I → ℕ),
      (∏ j : I, f j) = (∏ j : I_b, f ⟨j.1, (Finset.mem_filter.mp j.2).1⟩) *
        ((∏ j : S, f ⟨j.1, hS_sub j.2⟩) * f ⟨i_max, himax_I⟩) := fun f => by
    let F : Fin J → ℕ := fun j => if hj : j ∈ I then f ⟨j, hj⟩ else 1
    have hI_eq : ∏ j : I, f j = ∏ j ∈ I, F j := by
      rw [← Finset.prod_attach I F]; exact Finset.prod_congr rfl fun j _ => by simp [F, j.2]
    have hIb_eq : ∏ j : I_b, f ⟨j.1, (Finset.mem_filter.mp j.2).1⟩ = ∏ j ∈ I_b, F j := by
      rw [← Finset.prod_attach I_b F]
      exact Finset.prod_congr rfl fun j _ => by simp [F, (Finset.mem_filter.mp j.2).1]
    have hS_eq : ∏ j : S, f ⟨j.1, hS_sub j.2⟩ = ∏ j ∈ S, F j := by
      rw [← Finset.prod_attach S F]
      exact Finset.prod_congr rfl fun j _ => by simp [F, hS_sub j.2]
    rw [hI_eq, hIb_eq, hS_eq, show f ⟨i_max, himax_I⟩ = F i_max by simp [F, himax_I]]
    have hun : I_b ∪ I_rem = I := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    rw [← hun, Finset.prod_union Finset.disjoint_sdiff, ← Finset.prod_erase_mul I_rem F himax_mem]
  have hd1_eq : d₁ = b * (n₁ * p₁) := by
    calc d₁ = ∏ j : I, f1 j := hpr1.symm
      _ = (∏ j : I_b, f1 ⟨j.1, (Finset.mem_filter.mp j.2).1⟩) * (n₁ * p₁) := hsplit_prod f1
      _ = b * (n₁ * p₁) := by rw [← hb_eq]
  have hd2_eq : d₂ = b * (n₂ * p₂) := by
    have hIb_eq2 : (∏ j : I_b, f2 ⟨j.1, (Finset.mem_filter.mp j.2).1⟩) =
        ∏ j : I_b, f1 ⟨j.1, (Finset.mem_filter.mp j.2).1⟩ :=
      Finset.prod_congr rfl fun j _ => ((hIb_iff ⟨j.1, (Finset.mem_filter.mp j.2).1⟩).mp j.2).symm
    calc d₂ = ∏ j : I, f2 j := hpr2.symm
      _ = (∏ j : I_b, f2 ⟨j.1, (Finset.mem_filter.mp j.2).1⟩) * (n₂ * p₂) := hsplit_prod f2
      _ = b * (n₂ * p₂) := by rw [hIb_eq2, ← hb_eq]
  have hcop_e : Nat.Coprime (n₁ * p₁) (n₂ * p₂) := by
    have h1 : b * Nat.gcd (n₁ * p₁) (n₂ * p₂) = b := by
      rw [← Nat.gcd_mul_left, ← hd1_eq, ← hd2_eq, hgcd]
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hb_pos (by linarith))
  have hlin : n₁ * p₁ = n₂ * p₂ + m / b := by
    have h1 : b * (n₁ * p₁) = b * (n₂ * p₂ + m / b) := by
      rw [mul_add, Nat.mul_div_cancel' hb_dvd, ← hd1_eq, ← hd2_eq]; exact heq_m
    exact Nat.eq_of_mul_eq_mul_left hb_pos h1
  have hcop12 : Nat.Coprime n₁ n₂ := (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hcop_e).1).1
  have hcop1r : Nat.Coprime n₁ (m / b) := by
    have hc := (Nat.coprime_mul_iff_left.mp hcop_e).1
    rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hq1 : q ∣ n₁ := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqr : q ∣ m / b := hqd.trans (Nat.gcd_dvd_right _ _)
    have hq2 : q ∣ n₂ * p₂ := by
      have hsub := Nat.dvd_sub (dvd_mul_of_dvd_left hq1 p₁) hqr
      rwa [hlin, Nat.add_sub_cancel_right] at hsub
    exact hq.not_dvd_one (hc ▸ Nat.dvd_gcd hq1 hq2)
  have hcop2r : Nat.Coprime n₂ (m / b) := by
    have hc := (Nat.coprime_mul_iff_right.mp hcop_e).1
    rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hq2 : q ∣ n₂ := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqr : q ∣ m / b := hqd.trans (Nat.gcd_dvd_right _ _)
    have hq1 : q ∣ n₁ * p₁ := by rw [hlin]; exact dvd_add (dvd_mul_of_dvd_left hq2 p₂) hqr
    exact hq.not_dvd_one (hc ▸ Nat.dvd_gcd hq1 hq2)
  exact ⟨hd1_eq, hd2_eq, hcop12, hcop1r, hcop2r, hlin⟩

/-- Factorization of a pair `(d₁, d₂) ∈ D_I × D_I` with `d₁ = d₂ + m` (`m ≥ 1`) and `gcd d₁ d₂ = b`. -/
theorem subblock_pair_factorize {ε₁ : ℝ} {H J m b d₁ d₂ : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    {I : Finset (Fin J)} (hm1 : 1 ≤ m)
    (hd1_sub : d₁ ∈ subblockProducts (fun j : Fin J => pilattePrimeSet ε₁ H J j.1) I)
    (hd2_sub : d₂ ∈ subblockProducts (fun j : Fin J => pilattePrimeSet ε₁ H J j.1) I)
    (heq_m : d₁ = d₂ + m) (hgcd : Nat.gcd d₁ d₂ = b) :
    let P : Fin J → Finset ℕ := fun j => pilattePrimeSet ε₁ H J j.1
    let I_b : Finset (Fin J) := I.filter (fun j => ∃ p ∈ P j, p ∣ b)
    let I_rem : Finset (Fin J) := I \ I_b
    ∃ hne : I_rem.Nonempty,
      let i_max : Fin J := I_rem.max' hne
      ∃ n₁ ∈ subblockProducts P (I_rem.erase i_max),
      ∃ n₂ ∈ subblockProducts P (I_rem.erase i_max),
      ∃ p₁ ∈ P i_max, ∃ p₂ ∈ P i_max,
        d₁ = b * (n₁ * p₁) ∧ d₂ = b * (n₂ * p₂) ∧
        Nat.Coprime n₁ n₂ ∧ Nat.Coprime n₁ (m / b) ∧ Nat.Coprime n₂ (m / b) ∧
        n₁ * p₁ = n₂ * p₂ + m / b ∧
        ((n₁ : ℝ) < (p₁ : ℝ) ^ (1 / 10 : ℝ)) ∧ ((n₂ : ℝ) < (p₂ : ℝ) ^ (1 / 10 : ℝ)) := by
  have hH200 : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε₁)))).trans hH
  have hP0 : PrimeFamily (fun j : Fin J => pilattePrimeSet ε₁ H J j.1)
      (pilatteH0 ε₁ H) (H : ℝ) (pilatteVMax ε₁ H J) :=
    pilatte_subselection_primeFamily hε (by linarith) hH200 hJ0 hJ id strictMono_id
  obtain ⟨_, hPj_ne⟩ := pilatte_VMax_ge_one_and_nonempty hε hε_le hH hJ0 hJ
  have haux : ∀ (P : Fin J → Finset ℕ) (hP_eq : ∀ j : Fin J, P j = pilattePrimeSet ε₁ H J j.1)
      (hP : PrimeFamily P (pilatteH0 ε₁ H) (H : ℝ) (pilatteVMax ε₁ H J))
      (hd1 : d₁ ∈ subblockProducts P I) (hd2 : d₂ ∈ subblockProducts P I),
      let I_b : Finset (Fin J) := I.filter (fun j => ∃ p ∈ P j, p ∣ b)
      let I_rem : Finset (Fin J) := I \ I_b
      ∃ hne : I_rem.Nonempty,
        let i_max : Fin J := I_rem.max' hne
        ∃ n₁ ∈ subblockProducts P (I_rem.erase i_max),
        ∃ n₂ ∈ subblockProducts P (I_rem.erase i_max),
        ∃ p₁ ∈ P i_max, ∃ p₂ ∈ P i_max,
          d₁ = b * (n₁ * p₁) ∧ d₂ = b * (n₂ * p₂) ∧
          Nat.Coprime n₁ n₂ ∧ Nat.Coprime n₁ (m / b) ∧ Nat.Coprime n₂ (m / b) ∧
          n₁ * p₁ = n₂ * p₂ + m / b ∧
          ((n₁ : ℝ) < (p₁ : ℝ) ^ (1 / 10 : ℝ)) ∧ ((n₂ : ℝ) < (p₂ : ℝ) ^ (1 / 10 : ℝ)) := by
    intro P hP_eq hP hd1 hd2 I_b I_rem
    obtain ⟨hne, f1, hf1, _, f2, hf2, _, hd1_eq, hd2_eq, hcop12, hcop1r, hcop2r, hlin⟩ :=
      primeFamily_pair_factorize (P := P) hP hm1 hd1 hd2 heq_m hgcd
    have himax_mem : I_rem.max' hne ∈ I_rem := Finset.max'_mem I_rem hne
    have himax_I : I_rem.max' hne ∈ I := (Finset.mem_sdiff.mp himax_mem).1
    have hS_sub : I_rem.erase (I_rem.max' hne) ⊆ I := (Finset.erase_subset _ _).trans Finset.sdiff_subset
    have h23b : ∀ (f : I → ℕ), (∀ j : I, f j ∈ P j.1) →
        ((∏ j : I_rem.erase (I_rem.max' hne), f ⟨j.1, hS_sub j.2⟩ : ℕ) : ℝ) <
          (f ⟨I_rem.max' hne, himax_I⟩ : ℝ) ^ (1 / 10 : ℝ) := fun f hf => by
      let F : Fin J → ℕ := fun j => if hj : j ∈ I then f ⟨j, hj⟩ else Classical.choose (hPj_ne j)
      have hF : ∀ j : Fin J, F j ∈ pilattePrimeSet ε₁ H J j.1 := fun j => by
        dsimp only [F]; split_ifs with hj
        · rw [← hP_eq j]; exact hf ⟨j, hj⟩
        · exact Classical.choose_spec (hPj_ne j)
      have hb23 := (pilatte_lemma_2_3_b hε (by linarith) hH200 hJ0 hJ F hF).2 (I_rem.max' hne)
      have hFi : F (I_rem.max' hne) = f ⟨I_rem.max' hne, himax_I⟩ := by simp [F, himax_I]
      rw [hFi] at hb23
      have hS_lt : I_rem.erase (I_rem.max' hne) ⊆ Finset.univ.filter (fun j : Fin J => j.1 < (I_rem.max' hne).1) :=
        fun j hj => by
          have hne' : j ≠ I_rem.max' hne := (Finset.mem_erase.mp hj).1
          have hle : j ≤ I_rem.max' hne := Finset.le_max' I_rem j (Finset.mem_erase.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Fin.lt_def.mp (lt_of_le_of_ne hle hne')⟩
      have hprod_le : ((∏ j : I_rem.erase (I_rem.max' hne), f ⟨j.1, hS_sub j.2⟩ : ℕ) : ℝ) ≤
          ∏ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < (I_rem.max' hne).1), (F j : ℝ) := by
        have hrew : ((∏ j : I_rem.erase (I_rem.max' hne), f ⟨j.1, hS_sub j.2⟩ : ℕ) : ℝ) =
            ∏ j ∈ I_rem.erase (I_rem.max' hne), (F j : ℝ) := by
          rw [Nat.cast_prod, ← Finset.prod_attach (I_rem.erase (I_rem.max' hne)) (fun j => (F j : ℝ))]
          exact Finset.prod_congr rfl fun j _ => by simp [F, hS_sub j.2]
        rw [hrew, ← Finset.prod_sdiff hS_lt]
        have hge1 : ∀ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < (I_rem.max' hne).1) \
            I_rem.erase (I_rem.max' hne), (1 : ℝ) ≤ (F j : ℝ) := fun j _ => by
          have hjP : F j ∈ P j := by rw [hP_eq j]; exact hF j
          exact_mod_cast (hP.1 j (F j) hjP).1.one_lt.le
        have h1 : 1 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin J => j.1 < (I_rem.max' hne).1) \
            I_rem.erase (I_rem.max' hne), (F j : ℝ) := by
          generalize Finset.univ.filter (fun j : Fin J => j.1 < (I_rem.max' hne).1) \
            I_rem.erase (I_rem.max' hne) = T at hge1 ⊢
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have ha1 := hge1 a (Finset.mem_insert_self a s)
            have hs1 := ih fun j hj => hge1 j (Finset.mem_insert_of_mem hj)
            nlinarith
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) h1
      exact lt_of_le_of_lt hprod_le hb23
    exact ⟨hne,
      ∏ j : I_rem.erase (I_rem.max' hne), f1 ⟨j.1, hS_sub j.2⟩,
        mem_subblockProducts_iff.mpr ⟨fun j => f1 ⟨j.1, hS_sub j.2⟩, fun j => hf1 _, rfl⟩,
      ∏ j : I_rem.erase (I_rem.max' hne), f2 ⟨j.1, hS_sub j.2⟩,
        mem_subblockProducts_iff.mpr ⟨fun j => f2 ⟨j.1, hS_sub j.2⟩, fun j => hf2 _, rfl⟩,
      f1 ⟨I_rem.max' hne, himax_I⟩, hf1 _,
      f2 ⟨I_rem.max' hne, himax_I⟩, hf2 _,
      hd1_eq, hd2_eq, hcop12, hcop1r, hcop2r, hlin, h23b f1 hf1, h23b f2 hf2⟩
  exact haux (fun j : Fin J => pilattePrimeSet ε₁ H J j.1) (fun _ => rfl) hP0 hd1_sub hd2_sub

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `subblock_mul_prime_unique` on `P 0 = {3}`, `P 1 = {5}`. -/
example :
    (3 : ℕ) = 3 ∧ (5 : ℕ) = 5 := by
  let P : Fin 2 → Finset ℕ := fun j => if j.1 = 0 then {3} else {5}
  have hP : PrimeFamily P 2 7 1 := by
    refine ⟨fun j p hp => ?_, fun j₁ j₂ hne => ?_, fun j => ?_⟩
    · fin_cases j <;> simp only [P, Finset.mem_singleton, ↓reduceIte, one_ne_zero] at hp <;>
        subst hp <;> exact ⟨by decide, by norm_num, by norm_num⟩
    · fin_cases j₁ <;> fin_cases j₂ <;> simp_all [P]
    · fin_cases j <;> simp [P] <;> norm_num
  have h3 : 3 ∈ subblockProducts P ({0} : Finset (Fin 2)) :=
    mem_subblockProducts_iff.mpr ⟨fun _ => 3, fun j => by
      have : j.1 = 0 := Finset.mem_singleton.mp j.2; simp [P, this], by simp⟩
  exact subblock_mul_prime_unique hP (i_max := 1) (by decide) h3 h3 (by simp [P]) (by simp [P]) rfl

end BallotBessel.ChowlaShell
