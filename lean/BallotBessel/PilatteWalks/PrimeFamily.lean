/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-Product Families & Unique Factorization (`TT25` §3.1, Pilatte §2.1 & §8.1)

Pure-Mathlib (`Bucket B = 0`) foundation for general disjoint prime-block families
`P : Fin J' → Finset ℕ` inside `(H₀, H)` with reciprocal sum `≤ V`, covering both Pilatte's
full blocks `P₁, ..., P_J` and any Tao–Teräväinen sub-selection `1 ≤ i₁ < ··· < i_{J'} ≤ J`:

- `PrimeFamily P H₀ H V`: disjoint prime sets in `(H₀, H)` with `∑_{p ∈ P j} 1/p ≤ V`.
- `primeProducts P` (`D`), `signedPrimeProducts P` (`±D`), `primeUnion P` (`⋃_j P_j`).
- `dPrime P d j`, `dSign d`, unique prime-factorization of `d ∈ ±D`, `Squarefree d.natAbs`,
  and `card_signedPrimeProducts_le`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Finset

namespace BallotBessel.PilatteWalks

/-- Disjoint prime-product family (`J'` pairwise disjoint finite sets of primes in `(H₀, H)`
with reciprocal sum `≤ V`), covering Pilatte's full `P₁, ..., P_J` and any Tao–Teräväinen
sub-selection `P_{i₁}, ..., P_{i_{J'}}` (`1 ≤ i₁ < ··· < i_{J'} ≤ J`). -/
def PrimeFamily {J' : ℕ} (P : Fin J' → Finset ℕ) (H₀ H V : ℝ) : Prop :=
  (∀ j, ∀ p ∈ P j, p.Prime ∧ H₀ < (p : ℝ) ∧ (p : ℝ) < H) ∧
  (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
  (∀ j, ∑ p ∈ P j, (1 : ℝ) / (p : ℝ) ≤ V)

/-- The set `D` of prime products `∏_{j : Fin J'} p_j` with `p_j ∈ P j`. -/
def primeProducts {J' : ℕ} (P : Fin J' → Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset P).image fun f => ∏ j : Fin J', f j

/-- The signed set `±D ⊂ ℤ` of elements `±d` with `d ∈ D`. -/
def signedPrimeProducts {J' : ℕ} (P : Fin J' → Finset ℕ) : Finset ℤ :=
  (primeProducts P).image (fun d : ℕ => (d : ℤ)) ∪
    (primeProducts P).image (fun d : ℕ => -(d : ℤ))

/-- Union of all prime blocks `⋃_j P_j`. -/
def primeUnion {J' : ℕ} (P : Fin J' → Finset ℕ) : Finset ℕ :=
  Finset.univ.biUnion P

lemma mem_primeProducts_iff {J' : ℕ} {P : Fin J' → Finset ℕ} {d : ℕ} :
    d ∈ primeProducts P ↔ ∃ f : Fin J' → ℕ, (∀ j, f j ∈ P j) ∧ ∏ j, f j = d := by
  simp [primeProducts, Fintype.mem_piFinset]

lemma pos_of_mem_primeProducts {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : ℕ} (hd : d ∈ primeProducts P) : 0 < d := by
  obtain ⟨f, hf, rfl⟩ := mem_primeProducts_iff.mp hd
  exact Finset.prod_pos fun j _ => (hP.1 j (f j) (hf j)).1.pos

lemma mem_signedPrimeProducts_iff {J' : ℕ} {P : Fin J' → Finset ℕ} {d : ℤ} :
    d ∈ signedPrimeProducts P ↔ d.natAbs ∈ primeProducts P := by
  constructor
  · intro hd
    simp only [signedPrimeProducts, mem_union, mem_image] at hd
    rcases hd with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ <;> simpa using hm
  · intro hd
    simp only [signedPrimeProducts, mem_union, mem_image]
    rcases Int.natAbs_eq d with hpos | hneg
    · left; exact ⟨d.natAbs, hd, hpos.symm⟩
    · right; exact ⟨d.natAbs, hd, hneg.symm⟩

lemma ne_zero_of_mem_signedPrimeProducts {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : ℤ} (hd : d ∈ signedPrimeProducts P) : d ≠ 0 := by
  have hpos := pos_of_mem_primeProducts hP (mem_signedPrimeProducts_iff.mp hd)
  exact Int.natAbs_ne_zero.mp hpos.ne'

lemma neg_mem_signedPrimeProducts {J' : ℕ} {P : Fin J' → Finset ℕ} {d : ℤ}
    (hd : d ∈ signedPrimeProducts P) : -d ∈ signedPrimeProducts P := by
  rw [mem_signedPrimeProducts_iff, Int.natAbs_neg]
  exact mem_signedPrimeProducts_iff.mp hd

/-- Unique prime in `P j` dividing `d.natAbs`, or `1` outside `±D`. -/
noncomputable def dPrime {J' : ℕ} (P : Fin J' → Finset ℕ) (d : ℤ) (j : Fin J') : ℕ :=
  if h : ∃ p ∈ P j, p ∣ d.natAbs then Classical.choose h else 1

/-- Sign `±1` of an integer `d` (`1` if `0 ≤ d`, `-1` if `d < 0`). -/
def dSign (d : ℤ) : ℤ := if 0 ≤ d then 1 else -1

lemma dSign_mul_natAbs (d : ℤ) : dSign d * (d.natAbs : ℤ) = d := by
  unfold dSign
  split_ifs with h
  · rw [one_mul, Int.natAbs_of_nonneg h]
  · push Not at h; rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos h.le, neg_neg]

lemma dSign_mem_pair (d : ℤ) : dSign d = 1 ∨ dSign d = -1 := by
  unfold dSign; split_ifs <;> simp

lemma natPrime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hdvd; exact False.elim (hp.ne_one hdvd)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, mem_insert_self a s, h⟩
    · obtain ⟨i, hi, hid⟩ := ih h
      exact ⟨i, mem_insert_of_mem hi, hid⟩

/-- For `d ∈ ±D`, there is a unique prime `p ∈ P j` dividing `d.natAbs`, namely `dPrime P d j`. -/
lemma prime_dvd_natAbs_unique {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : ℤ} (hd : d ∈ signedPrimeProducts P) (j : Fin J') :
    dPrime P d j ∈ P j ∧ dPrime P d j ∣ d.natAbs ∧
      ∀ p ∈ P j, p ∣ d.natAbs → p = dPrime P d j := by
  obtain ⟨f, hf, hprod⟩ := mem_primeProducts_iff.mp (mem_signedPrimeProducts_iff.mp hd)
  have hex : ∃ p ∈ P j, p ∣ d.natAbs :=
    ⟨f j, hf j, hprod ▸ Finset.dvd_prod_of_mem f (mem_univ j)⟩
  have huniq : ∀ p ∈ P j, p ∣ d.natAbs → p = f j := by
    intro p hp hdvd
    rw [← hprod] at hdvd
    have hp_prime := (hP.1 j p hp).1
    obtain ⟨k, _, hpk⟩ := natPrime_dvd_finset_prod hp_prime hdvd
    have hfk_prime := (hP.1 k (f k) (hf k)).1
    have hpeq : p = f k := (Nat.prime_dvd_prime_iff_eq hp_prime hfk_prime).mp hpk
    have hjk : j = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (hP.2.1 j k hne) hp (hpeq ▸ hf k)
    subst hjk; exact hpeq
  have hdef : dPrime P d j = f j := by
    simp only [dPrime, hex, ↓reduceDIte]
    exact huniq _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
  rw [hdef]
  exact ⟨hf j, hprod ▸ Finset.dvd_prod_of_mem f (mem_univ j), huniq⟩

lemma prod_dPrime_eq_natAbs {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : ℤ} (hd : d ∈ signedPrimeProducts P) :
    (∏ j : Fin J', dPrime P d j) = d.natAbs := by
  obtain ⟨f, hf, hprod⟩ := mem_primeProducts_iff.mp (mem_signedPrimeProducts_iff.mp hd)
  rw [← hprod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hfj_dvd : f j ∣ d.natAbs := hprod ▸ Finset.dvd_prod_of_mem f (mem_univ j)
  exact ((prime_dvd_natAbs_unique hP hd j).2.2 (f j) (hf j) hfj_dvd).symm

lemma dPrime_neg {J' : ℕ} (P : Fin J' → Finset ℕ) (d : ℤ) (j : Fin J') :
    dPrime P (-d) j = dPrime P d j := by simp [dPrime]

lemma dPrime_prime {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : ℤ} (hd : d ∈ signedPrimeProducts P) (j : Fin J') :
    (dPrime P d j).Prime :=
  (hP.1 j _ (prime_dvd_natAbs_unique hP hd j).1).1

lemma dPrime_inj_j {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : ℤ} (hd : d ∈ signedPrimeProducts P)
    {j₁ j₂ : Fin J'} (heq : dPrime P d j₁ = dPrime P d j₂) : j₁ = j₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hP.2.1 j₁ j₂ hne)
    (prime_dvd_natAbs_unique hP hd j₁).1 (heq ▸ (prime_dvd_natAbs_unique hP hd j₂).1)

lemma dPrime_mem_primeUnion {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : ℤ} (hd : d ∈ signedPrimeProducts P) (j : Fin J') :
    dPrime P d j ∈ primeUnion P :=
  mem_biUnion.mpr ⟨j, mem_univ j, (prime_dvd_natAbs_unique hP hd j).1⟩

lemma prime_dvd_signed_iff {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : ℤ} (hd : d ∈ signedPrimeProducts P) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ d ↔ ∃ j : Fin J', dPrime P d j = p := by
  rw [Int.natCast_dvd]
  constructor
  · intro hdvd
    rw [← prod_dPrime_eq_natAbs hP hd] at hdvd
    obtain ⟨j, _, hjp⟩ := natPrime_dvd_finset_prod hp hdvd
    exact ⟨j, ((Nat.prime_dvd_prime_iff_eq hp (dPrime_prime hP hd j)).mp hjp).symm⟩
  · rintro ⟨j, rfl⟩
    exact (prime_dvd_natAbs_unique hP hd j).2.1

lemma primeFactors_natAbs_eq_image_dPrime {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : ℤ} (hd : d ∈ signedPrimeProducts P) :
    d.natAbs.primeFactors = Finset.univ.image (fun j : Fin J' => dPrime P d j) := by
  have hd_ne : d.natAbs ≠ 0 := (pos_of_mem_primeProducts hP (mem_signedPrimeProducts_iff.mp hd)).ne'
  ext p
  simp only [Nat.mem_primeFactors, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    rw [← prod_dPrime_eq_natAbs hP hd] at hdvd
    obtain ⟨j, _, hjp⟩ := natPrime_dvd_finset_prod hp hdvd
    exact ⟨j, ((Nat.prime_dvd_prime_iff_eq hp (dPrime_prime hP hd j)).mp hjp).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨dPrime_prime hP hd j, (prime_dvd_natAbs_unique hP hd j).2.1, hd_ne⟩

lemma squarefree_natAbs_of_mem_signed {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : ℤ} (hd : d ∈ signedPrimeProducts P) :
    Squarefree d.natAbs := by
  rw [← prod_dPrime_eq_natAbs hP hd, Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have h1 : p ∣ ∏ j : Fin J', dPrime P d j := dvd_trans (dvd_mul_left p p) hsq
  obtain ⟨j₀, _, hj₀⟩ := natPrime_dvd_finset_prod hp h1
  have hpeq : p = dPrime P d j₀ := (Nat.prime_dvd_prime_iff_eq hp (dPrime_prime hP hd j₀)).mp hj₀
  subst hpeq
  have hsplit : (∏ j : Fin J', dPrime P d j) =
      dPrime P d j₀ * ∏ j ∈ Finset.univ.erase j₀, dPrime P d j :=
    (Finset.mul_prod_erase Finset.univ _ (mem_univ j₀)).symm
  rw [hsplit] at hsq
  have hrem : dPrime P d j₀ ∣ ∏ j ∈ Finset.univ.erase j₀, dPrime P d j :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp hsq
  obtain ⟨j₁, hj₁_mem, hj₁⟩ := natPrime_dvd_finset_prod hp hrem
  have hjeq := dPrime_inj_j hP hd
    ((Nat.prime_dvd_prime_iff_eq hp (dPrime_prime hP hd j₁)).mp hj₁)
  exact (mem_erase.mp hj₁_mem).1 hjeq.symm

lemma card_signedPrimeProducts_le {J' : ℕ} (P : Fin J' → Finset ℕ) :
    (signedPrimeProducts P).card ≤ 2 * (primeProducts P).card := by
  unfold signedPrimeProducts
  calc ((primeProducts P).image (fun d : ℕ => (d : ℤ)) ∪
          (primeProducts P).image (fun d : ℕ => -(d : ℤ))).card
      ≤ ((primeProducts P).image (fun d : ℕ => (d : ℤ))).card +
          ((primeProducts P).image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
    _ ≤ (primeProducts P).card + (primeProducts P).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (primeProducts P).card := by ring

lemma signed_eq_of_dSign_and_dPrime {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d₁ d₂ : ℤ}
    (hd₁ : d₁ ∈ signedPrimeProducts P) (hd₂ : d₂ ∈ signedPrimeProducts P)
    (hs : dSign d₁ = dSign d₂) (hp : ∀ j, dPrime P d₁ j = dPrime P d₂ j) : d₁ = d₂ := by
  rw [← dSign_mul_natAbs d₁, ← dSign_mul_natAbs d₂, hs,
      ← prod_dPrime_eq_natAbs hP hd₁, ← prod_dPrime_eq_natAbs hP hd₂]
  congr 2; exact Finset.prod_congr rfl fun j _ => hp j

/-- Concrete non-vacuity witness for `PrimeFamily`, `primeProducts`, and `dPrime`. -/
example :
    PrimeFamily (J' := 2) (fun j => if j.1 = 0 then ({3, 5} : Finset ℕ) else {7, 11}) 2 13 1 ∧
      21 ∈ primeProducts (J' := 2) (fun j => if j.1 = 0 then ({3, 5} : Finset ℕ) else {7, 11}) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro j p hp
      fin_cases j <;> simp only [mem_insert, mem_singleton, ↓reduceIte, one_ne_zero] at hp
      · rcases hp with rfl | rfl
        · exact ⟨by decide, by norm_num, by norm_num⟩
        · exact ⟨by decide, by norm_num, by norm_num⟩
      · rcases hp with rfl | rfl
        · exact ⟨by decide, by norm_num, by norm_num⟩
        · exact ⟨by decide, by norm_num, by norm_num⟩
    · intro j₁ j₂ hne; fin_cases j₁ <;> fin_cases j₂ <;> simp_all
    · intro j; fin_cases j <;> simp <;> norm_num
  · rw [mem_primeProducts_iff]
    refine ⟨fun j => if j.1 = 0 then 3 else 7, fun j => by fin_cases j <;> simp, by
      simp [Fin.prod_univ_two]⟩

end BallotBessel.PilatteWalks
