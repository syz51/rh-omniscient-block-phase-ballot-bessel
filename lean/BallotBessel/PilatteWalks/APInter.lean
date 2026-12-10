/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.CanonAP
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Linarith

/-!
# Finite Canonical Arithmetic Progression Intersections (`APInter`)

Provides total optional-AP operations and finite intersections:
- `optAPMem`, `optAPSub`, `optAPInter`, `optAPMod`,
- `natPrime_dvd_lcm_iff`, `natPrime_dvd_finset_lcm`,
- `interAPFinset`, `interAPFinset_eq_some_spec`, `interAPFinset_eq_none_iff`,
  `optAPMem_interAPFinset_iff`, `interAPFinset_empty`, `interAPFinset_insert`,
- `ap_eq_of_superset_mod_eq`, `optAPInter_mem_iff`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-- Membership in an optional canonical AP (`none` = `∅`, `some P` = `P`). -/
def optAPMem : Option (ℕ × ℕ) → ℤ → Prop
  | none, _ => False
  | some P, n => apMem P n

instance (R : Option (ℕ × ℕ)) (n : ℤ) : Decidable (optAPMem R n) := by
  cases R with
  | none => exact isFalse id
  | some P => exact inferInstanceAs (Decidable (apMem P n))

/-- Set containment on optional APs: `R₁ ⊆ R₂`. -/
def optAPSub (R₁ R₂ : Option (ℕ × ℕ)) : Prop :=
  ∀ n : ℤ, optAPMem R₁ n → optAPMem R₂ n

/-- Exact intersection of two optional canonical APs. -/
def optAPInter : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none, _ => none
  | _, none => none
  | some P₁, some P₂ => apInter P₁ P₂

/-- Modulus of an optional AP (`0` for `none`). -/
def optAPMod : Option (ℕ × ℕ) → ℕ
  | none => 0
  | some P => P.2

lemma natPrime_dvd_lcm_iff {a b p : ℕ} (hp : Nat.Prime p) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    have hmul : p ∣ a * b := dvd_trans h ⟨Nat.gcd a b, by linarith [Nat.gcd_mul_lcm a b]⟩
    exact hp.dvd_mul.mp hmul
  · rintro (h | h)
    · exact dvd_trans h (Nat.dvd_lcm_left a b)
    · exact dvd_trans h (Nat.dvd_lcm_right a b)

lemma natPrime_dvd_finset_lcm {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ} {p : ℕ}
    (hp : Nat.Prime p) (h : p ∣ s.lcm f) : ∃ a ∈ s, p ∣ f a := by
  induction s using Finset.induction_on with
  | empty => simp at h; exact False.elim (hp.ne_one h)
  | insert a s ha ih =>
    rw [Finset.lcm_insert] at h
    rcases (natPrime_dvd_lcm_iff hp).mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨b, hbs, hpb⟩ := ih h2; exact ⟨b, Finset.mem_insert_of_mem hbs, hpb⟩

/-- Finite intersection `⋂_{P ∈ S} P` as an `Option (ℕ × ℕ)` (`some apUniv` for `S = ∅`). -/
def interAPFinset (S : Finset (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  letI := Classical.propDecidable
  if h : ∃ Q : ℕ × ℕ, IsCanonAP Q ∧ ∀ n : ℤ, apMem Q n ↔ ∀ P ∈ S, apMem P n
  then some (Classical.choose h)
  else none

private lemma exists_canonAP_of_inter_nonempty {S : Finset (ℕ × ℕ)}
    (hS : ∀ P ∈ S, IsCanonAP P) :
    (∀ n : ℤ, ¬ ∀ P ∈ S, apMem P n) ∨
    ∃ Q : ℕ × ℕ, IsCanonAP Q ∧ Q.2 = S.lcm Prod.snd ∧
      ((∀ P ∈ S, Squarefree P.2) → Squarefree Q.2) ∧
      ∀ n : ℤ, apMem Q n ↔ ∀ P ∈ S, apMem P n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    right
    exact ⟨apUniv, isCanonAP_apUniv, by simp [apUniv], fun _ => by simp [apUniv],
      fun n => by simp [apMem_apUniv]⟩
  | insert P S hP_not ih =>
    have hP : IsCanonAP P := hS P (Finset.mem_insert_self P S)
    have hS' : ∀ R ∈ S, IsCanonAP R := fun R hR => hS R (Finset.mem_insert_of_mem hR)
    rcases ih hS' with hempty | ⟨Q₀, hQ₀, hQ₀_lcm, hQ₀_sf, hQ₀_iff⟩
    · left; intro n hall; exact hempty n fun R hR => hall R (Finset.mem_insert_of_mem hR)
    · cases hI : apInter P Q₀ with
      | none =>
        left; intro n hall
        exact (apInter_eq_none_iff hP hQ₀).mp hI n
          ⟨hall P (Finset.mem_insert_self P S),
           (hQ₀_iff n).mpr fun R hR => hall R (Finset.mem_insert_of_mem hR)⟩
      | some Q =>
        right
        obtain ⟨hQ_can, hQ_mod, hQ_iff⟩ := apInter_eq_some_spec hP hQ₀ hI
        refine ⟨Q, hQ_can, ?_, ?_, fun n => ?_⟩
        · rw [hQ_mod, hQ₀_lcm, Finset.lcm_insert]; rfl
        · intro hsf
          exact apInter_squarefree hP hQ₀ (hsf P (Finset.mem_insert_self P S))
            (hQ₀_sf fun R hR => hsf R (Finset.mem_insert_of_mem hR)) hI
        · rw [hQ_iff, hQ₀_iff]; simp [Finset.mem_insert]

lemma interAPFinset_eq_some_spec {S : Finset (ℕ × ℕ)} (hS : ∀ P ∈ S, IsCanonAP P)
    {Q : ℕ × ℕ} (hQ : interAPFinset S = some Q) :
    IsCanonAP Q ∧ Q.2 = S.lcm Prod.snd ∧
      ((∀ P ∈ S, Squarefree P.2) → Squarefree Q.2) ∧
      ∀ n : ℤ, apMem Q n ↔ ∀ P ∈ S, apMem P n := by
  unfold interAPFinset at hQ
  split_ifs at hQ with hex
  · injection hQ with hQ_eq; subst hQ_eq
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    rcases exists_canonAP_of_inter_nonempty hS with hempty | ⟨Q', hQ'1, hQ'2, hQ'3, hQ'4⟩
    · exfalso; exact hempty (Classical.choose hex).1 ((h2 _).mp (apMem_self h1))
    · have heq : Classical.choose hex = Q' := ap_ext h1 hQ'1 fun n => (h2 n).trans (hQ'4 n).symm
      rw [heq]; exact ⟨hQ'1, hQ'2, hQ'3, hQ'4⟩

lemma interAPFinset_eq_none_iff {S : Finset (ℕ × ℕ)} (hS : ∀ P ∈ S, IsCanonAP P) :
    interAPFinset S = none ↔ ∀ n : ℤ, ¬ ∀ P ∈ S, apMem P n := by
  unfold interAPFinset
  split_ifs with hex
  · simp only [false_iff]
    intro hall
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    exact hall (Classical.choose hex).1 ((h2 _).mp (apMem_self h1))
  · simp only [true_iff]
    rcases exists_canonAP_of_inter_nonempty hS with hempty | ⟨Q', hQ'1, _, _, hQ'4⟩
    · exact hempty
    · exact False.elim (hex ⟨Q', hQ'1, hQ'4⟩)

lemma optAPMem_interAPFinset_iff {S : Finset (ℕ × ℕ)} (hS : ∀ P ∈ S, IsCanonAP P) (n : ℤ) :
    optAPMem (interAPFinset S) n ↔ ∀ P ∈ S, apMem P n := by
  cases h : interAPFinset S with
  | none =>
    simp only [optAPMem, false_iff]
    exact (interAPFinset_eq_none_iff hS).mp h n
  | some Q =>
    exact (interAPFinset_eq_some_spec hS h).2.2.2 n

lemma interAPFinset_empty : interAPFinset ∅ = some apUniv := by
  cases h : interAPFinset ∅ with
  | none => exfalso; exact (interAPFinset_eq_none_iff (by simp)).mp h 0 (by simp)
  | some Q =>
    obtain ⟨hQ, _, _, hmem⟩ := interAPFinset_eq_some_spec (by simp) h
    congr 1; exact ap_ext hQ isCanonAP_apUniv fun n => by simp [hmem, apMem_apUniv]

lemma interAPFinset_insert {P : ℕ × ℕ} {S : Finset (ℕ × ℕ)}
    (hP : IsCanonAP P) (hS : ∀ R ∈ S, IsCanonAP R) :
    interAPFinset (insert P S) = optAPInter (interAPFinset S) (some P) := by
  have hPS : ∀ R ∈ insert P S, IsCanonAP R := fun R hR => by
    rcases Finset.mem_insert.mp hR with rfl | hR'
    · exact hP
    · exact hS R hR'
  cases hI : interAPFinset S with
  | none =>
    simp only [optAPInter]
    rw [interAPFinset_eq_none_iff hPS]
    intro n hn; exact (interAPFinset_eq_none_iff hS).mp hI n fun R hR => hn R (Finset.mem_insert_of_mem hR)
  | some Q₀ =>
    obtain ⟨hQ0, _, _, hm0⟩ := interAPFinset_eq_some_spec hS hI
    simp only [optAPInter]
    cases hA : apInter Q₀ P with
    | none =>
      rw [interAPFinset_eq_none_iff hPS]
      intro n hn
      exact (apInter_eq_none_iff hQ0 hP).mp hA n
        ⟨(hm0 n).mpr fun R hR => hn R (Finset.mem_insert_of_mem hR), hn P (Finset.mem_insert_self P S)⟩
    | some Q =>
      obtain ⟨hQ, _, hmQ⟩ := apInter_eq_some_spec hQ0 hP hA
      cases hB : interAPFinset (insert P S) with
      | none =>
        exfalso
        have h1 := (hmQ Q.1).mp (apMem_self hQ)
        exact (interAPFinset_eq_none_iff hPS).mp hB Q.1 fun R hR => by
          rcases Finset.mem_insert.mp hR with rfl | hR'
          · exact h1.2
          · exact (hm0 Q.1).mp h1.1 R hR'
      | some Q' =>
        obtain ⟨hQ', _, _, hmQ'⟩ := interAPFinset_eq_some_spec hPS hB
        congr 1; apply ap_ext hQ' hQ; intro n
        rw [hmQ', hmQ, hm0]; simp [Finset.mem_insert, and_comm]

lemma ap_eq_of_superset_mod_eq {Q P₁ P₂ : ℕ × ℕ} (hQ : IsCanonAP Q) (h1 : IsCanonAP P₁)
    (h2 : IsCanonAP P₂) (hs1 : ∀ n, apMem Q n → apMem P₁ n) (hs2 : ∀ n, apMem Q n → apMem P₂ n)
    (hmod : P₁.2 = P₂.2) : P₁ = P₂ := by
  have h1' := (ap_subset_iff hQ h1).mp hs1
  have h2' := (ap_subset_iff hQ h2).mp hs2
  exact Prod.ext (by rw [← h1'.2, ← h2'.2, hmod]) hmod

lemma optAPInter_mem_iff {R₁ R₂ : Option (ℕ × ℕ)}
    (h1 : ∀ Q, R₁ = some Q → IsCanonAP Q) (h2 : ∀ Q, R₂ = some Q → IsCanonAP Q) (n : ℤ) :
    optAPMem (optAPInter R₁ R₂) n ↔ optAPMem R₁ n ∧ optAPMem R₂ n := by
  cases R₁ with
  | none => simp [optAPInter, optAPMem]
  | some Q₁ =>
    cases R₂ with
    | none => simp [optAPInter, optAPMem]
    | some Q₂ =>
      simp only [optAPInter, optAPMem]
      cases hI : apInter Q₁ Q₂ with
      | none =>
        simp only [false_iff]
        exact (apInter_eq_none_iff (h1 Q₁ rfl) (h2 Q₂ rfl)).mp hI n
      | some Q =>
        exact (apInter_eq_some_spec (h1 Q₁ rfl) (h2 Q₂ rfl) hI).2.2 n

/-- Concrete non-vacuity witness for `interAPFinset`:
`interAPFinset {(1, 3), (2, 5)} = some (7, 15)`. -/
example : interAPFinset ({(1, 3), (2, 5)} : Finset (ℕ × ℕ)) = some (7, 15) := by
  have hS : ∀ P ∈ ({(1, 3), (2, 5)} : Finset (ℕ × ℕ)), IsCanonAP P := by
    intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hne : interAPFinset ({(1, 3), (2, 5)} : Finset (ℕ × ℕ)) ≠ none := by
    rw [ne_eq, interAPFinset_eq_none_iff hS]; push Not
    refine ⟨7, fun P hP => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> decide
  obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hQcan, _, _, hQmem⟩ := interAPFinset_eq_some_spec hS hQ
  have hQeq : Q = (7, 15) := by
    apply ap_ext hQcan ⟨by decide, by decide⟩; intro n
    rw [hQmem]; simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rw [apMem_iff_dvd ⟨by decide, by decide⟩, apMem_iff_dvd ⟨by decide, by decide⟩,
        apMem_iff_dvd ⟨by decide, by decide⟩]
    dsimp only; omega
  rw [hQ, hQeq]

end

end BallotBessel.PilatteWalks
