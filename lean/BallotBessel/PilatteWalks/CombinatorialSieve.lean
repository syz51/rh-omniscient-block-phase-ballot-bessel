/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.APInter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte Appendix B: Combinatorial Sieve for Composite Moduli

This file formalizes Pilatte Appendix B:
- **Lemma B.1** (`pilatte_lemma_B_1_empty`, `pilatte_lemma_B_1_mem`): truncated inclusion-exclusion.
- **Lemma B.2** (`pilatte_lemma_B_2`): Helfgott–Radziwiłł sign-cancellation bound `≤ 2^|Ω|`.
- **Proposition B.3** (`sieveCoeff`, `abs_sieveCoeff_le`, `sieveBoundary`, `pilatte_prop_B_3`):
  combinatorial sieve for squarefree composite moduli with `|c_Q| ≤ 2^{ω(q_Q)}` and exact
  remainder bound `≤ ∑_{some R ∈ ∂X} 3^{ω(q_R)} 1_{n ∈ R}`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-! ### 1. Pilatte Lemma B.1 -/

/-- **Pilatte Lemma B.1 (Part 1):** When `x` belongs to no `P ∈ Y`, the truncated inclusion-exclusion
sum equals `1`. -/
theorem pilatte_lemma_B_1_empty {α β : Type*} [DecidableEq α] (Y : Finset α)
    (𝒳 : Finset (Finset α)) (h𝒳_ne : 𝒳.Nonempty) (h𝒳_down : ∀ S ∈ 𝒳, ∀ S' ⊆ S, S' ∈ 𝒳)
    (mem : α → β → Prop) [∀ a b, Decidable (mem a b)] (x : β)
    (hnone : ∀ P ∈ Y, ¬ mem P x) (h𝒳_sub : 𝒳 ⊆ Y.powerset) :
    ∑ S ∈ 𝒳, ((-1 : ℝ) ^ S.card) * (if ∀ P ∈ S, mem P x then 1 else 0) = 1 := by
  obtain ⟨S₀, hS₀⟩ := h𝒳_ne
  have hemp : (∅ : Finset α) ∈ 𝒳 := h𝒳_down S₀ hS₀ ∅ (Finset.empty_subset _)
  rw [Finset.sum_eq_single (∅ : Finset α)]
  · simp
  · intro S hS hSne
    obtain ⟨P, hPS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
    have hPY : P ∈ Y := Finset.mem_powerset.mp (h𝒳_sub hS) hPS
    have hnot : ¬ ∀ Q ∈ S, mem Q x := fun h => hnone P hPY (h P hPS)
    rw [ite_eq_right hnot, mul_zero]
  · intro h; exact False.elim (h hemp)

/-- **Pilatte Lemma B.1 (Part 2):** When `x ∈ P₀` for some `P₀ ∈ Y`, the truncated sum plus the
boundary sum through `P₀` equals `0`. -/
theorem pilatte_lemma_B_1_mem {α β : Type*} [DecidableEq α] (Y : Finset α)
    (𝒳 : Finset (Finset α)) (h𝒳_sub : 𝒳 ⊆ Y.powerset)
    (h𝒳_down : ∀ S ∈ 𝒳, ∀ S' ⊆ S, S' ∈ 𝒳)
    (mem : α → β → Prop) [∀ a b, Decidable (mem a b)] (x : β)
    {P₀ : α} (hP₀Y : P₀ ∈ Y) (hP₀x : mem P₀ x) :
    (∑ S ∈ 𝒳, ((-1 : ℝ) ^ S.card) * (if ∀ P ∈ S, mem P x then 1 else 0)) +
    (∑ S ∈ Y.powerset.filter (fun S => P₀ ∈ S ∧ S ∉ 𝒳 ∧ S.erase P₀ ∈ 𝒳),
      ((-1 : ℝ) ^ S.card) * (if ∀ P ∈ S, mem P x then 1 else 0)) = 0 := by
  let f : Finset α → ℝ := fun S => ((-1 : ℝ) ^ S.card) * (if ∀ P ∈ S, mem P x then 1 else 0)
  have hfull : ∑ S ∈ Y.powerset, f S = 0 := by
    let Y' := Y.erase P₀
    have hpart : Y.powerset = Y'.powerset ∪ Y'.powerset.image (insert P₀) := by
      ext S; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image, Y']
      constructor
      · intro hSY
        by_cases hP₀ : P₀ ∈ S
        · right
          refine ⟨S.erase P₀, fun a ha => Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp ha).1, hSY (Finset.mem_erase.mp ha).2⟩, Finset.insert_erase hP₀⟩
        · left; intro a ha; exact Finset.mem_erase.mpr ⟨fun h => hP₀ (h ▸ ha), hSY ha⟩
      · rintro (h | ⟨T, hT, rfl⟩)
        · exact fun a ha => (Finset.mem_erase.mp (h ha)).2
        · intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact hP₀Y
          · exact (Finset.mem_erase.mp (hT ha')).2
    have hdisj : Disjoint Y'.powerset (Y'.powerset.image (insert P₀)) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h2
      exact (Finset.mem_erase.mp (Finset.mem_powerset.mp h1 (Finset.mem_insert_self P₀ T))).1 rfl
    have hinj : Set.InjOn (insert P₀) (Y'.powerset : Set (Finset α)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have hn1 : P₀ ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
      have hn2 : P₀ ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
      have := congrArg (fun S => S.erase P₀) heq
      simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro T hT
    have hnT : P₀ ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
    have hiff : (∀ P ∈ insert P₀ T, mem P x) ↔ (∀ P ∈ T, mem P x) := by simp [Finset.mem_insert, hP₀x]
    dsimp only [f]; rw [Finset.card_insert_of_notMem hnT, pow_succ, if_congr hiff rfl rfl]; ring
  let A := Y.powerset.filter (fun S => S ∉ 𝒳 ∧ P₀ ∉ S)
  let B := Y.powerset.filter (fun S => P₀ ∈ S ∧ S ∉ 𝒳 ∧ S.erase P₀ ∈ 𝒳)
  let C := Y.powerset.filter (fun S => P₀ ∈ S ∧ S ∉ 𝒳 ∧ S.erase P₀ ∉ 𝒳)
  have hsplit : ∑ S ∈ Y.powerset, f S =
      (∑ S ∈ 𝒳, f S) + (∑ S ∈ B, f S) + ((∑ S ∈ A, f S) + (∑ S ∈ C, f S)) := by
    have h1 : Y.powerset = (𝒳 ∪ B) ∪ (A ∪ C) := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter, A, B, C]
      constructor
      · intro hS
        by_cases hX : S ∈ 𝒳
        · exact Or.inl (Or.inl hX)
        · by_cases hP : P₀ ∈ S
          · by_cases he : S.erase P₀ ∈ 𝒳
            · exact Or.inl (Or.inr ⟨hS, hP, hX, he⟩)
            · exact Or.inr (Or.inr ⟨hS, hP, hX, he⟩)
          · exact Or.inr (Or.inl ⟨hS, hX, hP⟩)
      · rintro ((h | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
        · exact h𝒳_sub h
        · exact h
        · exact h
        · exact h
    have hd1 : Disjoint 𝒳 B := Finset.disjoint_left.mpr fun S h1 h2 => (Finset.mem_filter.mp h2).2.2.1 h1
    have hd2 : Disjoint A C := Finset.disjoint_left.mpr fun S h1 h2 =>
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
    have hd3 : Disjoint (𝒳 ∪ B) (A ∪ C) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rcases Finset.mem_union.mp h1 with hX | hB <;> rcases Finset.mem_union.mp h2 with hA | hC
      · exact (Finset.mem_filter.mp hA).2.1 hX
      · exact (Finset.mem_filter.mp hC).2.2.1 hX
      · exact (Finset.mem_filter.mp hA).2.2 (Finset.mem_filter.mp hB).2.1
      · exact (Finset.mem_filter.mp hC).2.2.2 (Finset.mem_filter.mp hB).2.2.2
    rw [h1, Finset.sum_union hd3, Finset.sum_union hd1, Finset.sum_union hd2]
  have hAC : ∑ S ∈ C, f S = -(∑ S ∈ A, f S) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun S => S.erase P₀) ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSY, _, _, heX⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha =>
        Finset.mem_powerset.mp hSY (Finset.mem_erase.mp ha).2, heX, Finset.notMem_erase P₀ S⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hP1 := (Finset.mem_filter.mp hS₁).2.1
      have hP2 := (Finset.mem_filter.mp hS₂).2.1
      have := congrArg (insert P₀) heq
      rwa [Finset.insert_erase hP1, Finset.insert_erase hP2] at this
    · intro T hT
      obtain ⟨hTY, hTX, hnP⟩ := Finset.mem_filter.mp hT
      refine ⟨insert P₀ T, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self P₀ T,
        fun hins => hTX (h𝒳_down _ hins T (Finset.subset_insert P₀ T)),
        by rwa [Finset.erase_insert hnP]⟩), Finset.erase_insert hnP⟩
      exact Finset.mem_powerset.mpr fun a ha => by
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hP₀Y
        · exact Finset.mem_powerset.mp hTY ha'
    · intro S hS
      have hP := (Finset.mem_filter.mp hS).2.1
      have hcard : S.card = (S.erase P₀).card + 1 := (Finset.card_erase_add_one hP).symm
      have hiff : (∀ P ∈ S, mem P x) ↔ (∀ P ∈ S.erase P₀, mem P x) := by
        constructor
        · intro h P hP'; exact h P (Finset.mem_erase.mp hP').2
        · intro h P hPS; by_cases heq : P = P₀
          · exact heq ▸ hP₀x
          · exact h P (Finset.mem_erase.mpr ⟨heq, hPS⟩)
      dsimp only [f]; rw [hcard, pow_succ, if_congr hiff rfl rfl]; ring
  linarith

/-! ### 2. Pilatte Lemma B.2 -/

private lemma alternating_powerset_sum {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [ite_eq_right (Finset.insert_ne_empty a s), Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro t ht
        have hna : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        rw [Finset.card_insert_of_notMem hna, pow_succ]; ring
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
        have h2 : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
        have := congrArg (fun u => u.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))

private lemma alternating_interval_sum {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B) :
    (-1 : ℝ) ^ A.card * ∑ W ∈ B.powerset.filter (fun W => A ⊆ W), (-1 : ℝ) ^ W.card =
      if A = B then 1 else 0 := by
  have hbij : ∑ W ∈ B.powerset.filter (fun W => A ⊆ W), (-1 : ℝ) ^ W.card =
      ∑ T ∈ (B \ A).powerset, (-1 : ℝ) ^ (A.card + T.card) := by
    refine Finset.sum_nbij (fun W => W \ A) ?_ ?_ ?_ ?_
    · intro W hW; rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1) Subset.rfl
    · intro W₁ hW₁ W₂ hW₂ heq
      dsimp only at heq
      have h1 := (Finset.mem_filter.mp hW₁).2
      have h2 := (Finset.mem_filter.mp hW₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro T hT
      have hT' := Finset.mem_powerset.mp hT
      refine ⟨A ∪ T, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset hAB (hT'.trans Finset.sdiff_subset)),
         Finset.subset_union_left⟩), ?_⟩
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hna⟩ => h.resolve_left hna,
             fun hx => ⟨Or.inr hx, (Finset.mem_sdiff.mp (hT' hx)).2⟩⟩
    · intro W hW
      have hsub := (Finset.mem_filter.mp hW).2
      have hcard : W.card = A.card + (W \ A).card := by
        rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
      rw [hcard]
  rw [hbij]
  have hfac : (-1 : ℝ) ^ A.card * ∑ T ∈ (B \ A).powerset, (-1 : ℝ) ^ (A.card + T.card) =
      ∑ T ∈ (B \ A).powerset, (-1 : ℝ) ^ T.card := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro T _
    rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hfac, alternating_powerset_sum]
  have hiff : B \ A = ∅ ↔ A = B := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm hAB h, fun h => h ▸ Subset.rfl⟩
  rw [if_congr hiff rfl rfl]

/-- **Pilatte Lemma B.2 (Helfgott–Radziwiłł):** For any collection `𝒜` of subsets of a finite set `Ω`,
`|∑_{B ⊆ 𝒜, ⋃ B = Ω} (-1)^|B|| ≤ 2^|Ω|`. -/
theorem pilatte_lemma_B_2 {α : Type*} [DecidableEq α] (Ω : Finset α)
    (𝒜 : Finset (Finset α)) (h𝒜 : ∀ A ∈ 𝒜, A ⊆ Ω) :
    |∑ B ∈ 𝒜.powerset.filter (fun B => B.biUnion id = Ω), (-1 : ℝ) ^ B.card| ≤
      (2 : ℝ) ^ Ω.card := by
  have hrew : ∑ B ∈ 𝒜.powerset.filter (fun B => B.biUnion id = Ω), (-1 : ℝ) ^ B.card =
      (-1 : ℝ) ^ Ω.card * ∑ W ∈ Ω.powerset, (-1 : ℝ) ^ W.card *
        ∑ B ∈ (𝒜.filter (fun A => A ⊆ W)).powerset, (-1 : ℝ) ^ B.card := by
    have hinner : ∀ B ∈ 𝒜.powerset,
        (if B.biUnion id = Ω then (1 : ℝ) else 0) =
          (-1 : ℝ) ^ Ω.card * ∑ W ∈ Ω.powerset, if B.biUnion id ⊆ W then (-1 : ℝ) ^ W.card else 0 := by
      intro B hB
      have hsub : B.biUnion id ⊆ Ω := Finset.biUnion_subset.mpr fun A hA =>
        h𝒜 A (Finset.mem_powerset.mp hB hA)
      rw [← Finset.sum_filter]
      have h := alternating_interval_sum hsub
      by_cases heq : B.biUnion id = Ω
      · rw [ite_eq_left heq] at h ⊢
        have hc : (B.biUnion id).card = Ω.card := congrArg Finset.card heq
        rw [← hc]; exact h.symm
      · rw [ite_eq_right heq] at h ⊢
        have h0 : ∑ W ∈ Ω.powerset.filter (fun W => B.biUnion id ⊆ W), (-1 : ℝ) ^ W.card = 0 := by
          rcases mul_eq_zero.mp h with hpow | hsum
          · exfalso; exact (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) hpow
          · exact hsum
        rw [h0, mul_zero]
    calc ∑ B ∈ 𝒜.powerset.filter (fun B => B.biUnion id = Ω), (-1 : ℝ) ^ B.card
        = ∑ B ∈ 𝒜.powerset, (-1 : ℝ) ^ B.card * (if B.biUnion id = Ω then 1 else 0) := by
            rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro B _; split_ifs <;> simp
      _ = ∑ B ∈ 𝒜.powerset, (-1 : ℝ) ^ B.card *
            ((-1 : ℝ) ^ Ω.card * ∑ W ∈ Ω.powerset, if B.biUnion id ⊆ W then (-1 : ℝ) ^ W.card else 0) :=
            Finset.sum_congr rfl fun B hB => by rw [hinner B hB]
      _ = (-1 : ℝ) ^ Ω.card * ∑ B ∈ 𝒜.powerset, ∑ W ∈ Ω.powerset,
            (-1 : ℝ) ^ W.card * (if B.biUnion id ⊆ W then (-1 : ℝ) ^ B.card else 0) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _
            rw [mul_left_comm, Finset.mul_sum]; congr 1
            apply Finset.sum_congr rfl; intro W _; split_ifs <;> ring
      _ = (-1 : ℝ) ^ Ω.card * ∑ W ∈ Ω.powerset, (-1 : ℝ) ^ W.card *
            ∑ B ∈ (𝒜.filter (fun A => A ⊆ W)).powerset, (-1 : ℝ) ^ B.card := by
            rw [Finset.sum_comm]; congr 1; apply Finset.sum_congr rfl; intro W _
            rw [← Finset.mul_sum]; congr 1
            have hfilt : 𝒜.powerset.filter (fun B => B.biUnion id ⊆ W) =
                (𝒜.filter (fun A => A ⊆ W)).powerset := by
              ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.biUnion_subset, id_eq]
              exact ⟨fun ⟨h1, h2⟩ A hA => Finset.mem_filter.mpr ⟨h1 hA, h2 A hA⟩,
                     fun h => ⟨fun A hA => (Finset.mem_filter.mp (h hA)).1,
                               fun A hA => (Finset.mem_filter.mp (h hA)).2⟩⟩
            rw [← hfilt, Finset.sum_filter]
  rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc |∑ W ∈ Ω.powerset, (-1 : ℝ) ^ W.card *
          ∑ B ∈ (𝒜.filter (fun A => A ⊆ W)).powerset, (-1 : ℝ) ^ B.card|
      ≤ ∑ W ∈ Ω.powerset, |(-1 : ℝ) ^ W.card *
          ∑ B ∈ (𝒜.filter (fun A => A ⊆ W)).powerset, (-1 : ℝ) ^ B.card| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _W ∈ Ω.powerset, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro W _
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, alternating_powerset_sum]
          split_ifs <;> norm_num
    _ = (2 : ℝ) ^ Ω.card := by simp [Finset.card_powerset]

/-! ### 3. Pilatte Proposition B.3 -/

/-- Coefficient `c_Q = ∑_{S ⊆ Y, ∩S = some Q} (-1)^|S|` in Pilatte Proposition B.3. -/
def sieveCoeff (Y : Finset (ℕ × ℕ)) (Q : ℕ × ℕ) : ℝ :=
  ∑ S ∈ Y.powerset.filter (fun S => interAPFinset S = some Q), (-1 : ℝ) ^ S.card

/-- **Pilatte Proposition B.3 (Coefficient bound):** For squarefree canonical `Y`,
`|sieveCoeff Y Q| ≤ 2^{ω(Q.2)}`. -/
theorem abs_sieveCoeff_le {Y : Finset (ℕ × ℕ)} (hY : ∀ P ∈ Y, IsCanonAP P ∧ Squarefree P.2)
    (Q : ℕ × ℕ) :
    |sieveCoeff Y Q| ≤ (2 : ℝ) ^ Q.2.primeFactors.card := by
  classical
  unfold sieveCoeff
  by_cases hex : (Y.powerset.filter (fun S => interAPFinset S = some Q)).Nonempty
  · obtain ⟨S₀, hS₀⟩ := hex
    have hS₀_can : ∀ P ∈ S₀, IsCanonAP P := fun P hP => (hY P (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₀).1 hP)).1
    have hS₀_sf : ∀ P ∈ S₀, Squarefree P.2 := fun P hP => (hY P (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₀).1 hP)).2
    obtain ⟨hQ_can, _, hQ_sf_fn, _⟩ := interAPFinset_eq_some_spec hS₀_can (Finset.mem_filter.mp hS₀).2
    have hQ_sf : Squarefree Q.2 := hQ_sf_fn hS₀_sf
    let YQ := Y.filter (fun P => ∀ n : ℤ, apMem Q n → apMem P n)
    let φ : (ℕ × ℕ) → Finset ℕ := fun P => P.2.primeFactors
    have hφ_sub : ∀ P ∈ YQ, φ P ⊆ Q.2.primeFactors := by
      intro P hP p hp
      have hdvd : P.2 ∣ Q.2 := ((ap_subset_iff hQ_can (hY P (Finset.mem_filter.mp hP).1).1).mp
        (Finset.mem_filter.mp hP).2).1
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, dvd_trans hp.2.1 hdvd, hQ_sf.ne_zero⟩
    have hφ_inj : Set.InjOn φ (YQ : Set (ℕ × ℕ)) := by
      intro P₁ hP₁ P₂ hP₂ heq
      dsimp only [φ] at heq
      have h1 := hY P₁ (Finset.mem_filter.mp hP₁).1
      have h2 := hY P₂ (Finset.mem_filter.mp hP₂).1
      have hmod : P₁.2 = P₂.2 := by
        rw [← Nat.prod_primeFactors_of_squarefree h1.2, ← Nat.prod_primeFactors_of_squarefree h2.2, heq]
      exact ap_eq_of_superset_mod_eq hQ_can h1.1 h2.1 (Finset.mem_filter.mp hP₁).2
        (Finset.mem_filter.mp hP₂).2 hmod
    let 𝒜 := YQ.image φ
    have h𝒜_sub : ∀ A ∈ 𝒜, A ⊆ Q.2.primeFactors := by
      intro A hA; obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hA; exact hφ_sub P hP
    have hsum_eq : ∑ S ∈ Y.powerset.filter (fun S => interAPFinset S = some Q), (-1 : ℝ) ^ S.card =
        ∑ B ∈ 𝒜.powerset.filter (fun B => B.biUnion id = Q.2.primeFactors), (-1 : ℝ) ^ B.card := by
      refine Finset.sum_nbij (fun S => S.image φ) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSY, hIQ⟩ := Finset.mem_filter.mp hS
        have hSY' := Finset.mem_powerset.mp hSY
        have hS_can : ∀ P ∈ S, IsCanonAP P := fun P hP => (hY P (hSY' hP)).1
        obtain ⟨_, hQ_lcm, _, hQ_mem⟩ := interAPFinset_eq_some_spec hS_can hIQ
        have hSYQ : S ⊆ YQ := fun P hP => Finset.mem_filter.mpr ⟨hSY' hP, fun n hn => (hQ_mem n).mp hn P hP⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.image_subset_image hSYQ), ?_⟩
        ext p; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
        constructor
        · rintro ⟨_, ⟨P, hPS, rfl⟩, hp⟩; exact hφ_sub P (hSYQ hPS) hp
        · intro hp
          have ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
          rw [hQ_lcm] at hp_dvd
          obtain ⟨P, hPS, hpP⟩ := natPrime_dvd_finset_lcm hp_pr hp_dvd
          exact ⟨φ P, ⟨P, hPS, rfl⟩, Nat.mem_primeFactors.mpr ⟨hp_pr, hpP, (hY P (hSY' hPS)).2.ne_zero⟩⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        dsimp only at heq
        have h1 : S₁ ⊆ YQ := fun P hP => Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1 hP, fun n hn =>
            ((interAPFinset_eq_some_spec (fun R hR => (hY R (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1 hR)).1)
              (Finset.mem_filter.mp hS₁).2).2.2.2 n).mp hn P hP⟩
        have h2 : S₂ ⊆ YQ := fun P hP => Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1 hP, fun n hn =>
            ((interAPFinset_eq_some_spec (fun R hR => (hY R (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1 hR)).1)
              (Finset.mem_filter.mp hS₂).2).2.2.2 n).mp hn P hP⟩
        ext P; constructor <;> intro hP
        · have : φ P ∈ S₂.image φ := heq ▸ Finset.mem_image_of_mem φ hP
          obtain ⟨P', hP', hpeq⟩ := Finset.mem_image.mp this
          rwa [hφ_inj (h1 hP) (h2 hP') hpeq.symm]
        · have : φ P ∈ S₁.image φ := heq.symm ▸ Finset.mem_image_of_mem φ hP
          obtain ⟨P', hP', hpeq⟩ := Finset.mem_image.mp this
          rwa [hφ_inj (h2 hP) (h1 hP') hpeq.symm]
      · intro B hB
        obtain ⟨hB𝒜, hB_eq⟩ := Finset.mem_filter.mp hB
        let S := YQ.filter (fun P => φ P ∈ B)
        have hS_im : S.image φ = B := by
          ext A; simp only [Finset.mem_image, Finset.mem_filter, S]
          constructor
          · rintro ⟨P, ⟨_, hPB⟩, rfl⟩; exact hPB
          · intro hAB
            obtain ⟨P, hPYQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hB𝒜 hAB)
            exact ⟨P, ⟨hPYQ, hAB⟩, rfl⟩
        have hSY : S ⊆ Y := fun P hP => (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
        have hS_can : ∀ P ∈ S, IsCanonAP P := fun P hP => (hY P (hSY hP)).1
        have hIQ : interAPFinset S = some Q := by
          have hne : interAPFinset S ≠ none := by
            rw [ne_eq, interAPFinset_eq_none_iff hS_can]; push Not
            exact ⟨Q.1, fun P hP => (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2 Q.1 (apMem_self hQ_can)⟩
          obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.mp hne
          obtain ⟨hR_can, hR_lcm, hR_sf_fn, hR_mem⟩ := interAPFinset_eq_some_spec hS_can hR
          have hR_sf : Squarefree R.2 := hR_sf_fn fun P hP => (hY P (hSY hP)).2
          have hQ_sub_R : ∀ n, apMem Q n → apMem R n := fun n hn =>
            (hR_mem n).mpr fun P hP => (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2 n hn
          have hR_dvd_Q : R.2 ∣ Q.2 := ((ap_subset_iff hQ_can hR_can).mp hQ_sub_R).1
          have hQ_dvd_R : Q.2 ∣ R.2 := by
            rw [← Nat.prod_primeFactors_of_squarefree hQ_sf, ← Nat.prod_primeFactors_of_squarefree hR_sf]
            apply Finset.prod_dvd_prod_of_subset _ _ id
            intro p hp
            rw [← hB_eq, Finset.mem_biUnion] at hp
            obtain ⟨A, hAB, hpA⟩ := hp
            obtain ⟨P, hPS, rfl⟩ := Finset.mem_image.mp (hS_im.symm ▸ hAB)
            have hpP := Nat.mem_primeFactors.mp hpA
            exact Nat.mem_primeFactors.mpr ⟨hpP.1, dvd_trans hpP.2.1 (hR_lcm ▸ Finset.dvd_lcm hPS), hR_sf.ne_zero⟩
          have hRQ : R = Q := ap_eq_of_superset_mod_eq hQ_can hR_can hQ_can hQ_sub_R (fun _ h => h)
            (Nat.dvd_antisymm hR_dvd_Q hQ_dvd_R)
          rw [hR, hRQ]
        exact ⟨S, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSY, hIQ⟩), hS_im⟩
      · intro S hS
        have hSYQ : S ⊆ YQ := fun P hP => Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hP, fun n hn =>
            ((interAPFinset_eq_some_spec (fun R hR => (hY R (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hR)).1)
              (Finset.mem_filter.mp hS).2).2.2.2 n).mp hn P hP⟩
        rw [Finset.card_image_of_injOn (hφ_inj.mono hSYQ)]
    rw [hsum_eq]
    exact pilatte_lemma_B_2 Q.2.primeFactors 𝒜 h𝒜_sub
  · rw [Finset.not_nonempty_iff_eq_empty.mp hex, Finset.sum_empty, abs_zero]
    positivity

/-- Boundary `∂X` of an upward-closed collection `X ⊆ Y^∩` (Pilatte Prop. B.3). -/
def sieveBoundary (Y : Finset (ℕ × ℕ)) (X : Finset (Option (ℕ × ℕ))) : Finset (Option (ℕ × ℕ)) :=
  (Y.powerset.image interAPFinset).filter fun R =>
    R ∉ X ∧ ∃ P ∈ X, ∃ P' ∈ Y, R = optAPInter P (some P')

private lemma sum_pow_two_powerset {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ A ∈ s.powerset, (2 : ℝ) ^ A.card = (3 : ℝ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h2 : ∑ t ∈ s.powerset, (2 : ℝ) ^ (insert p t).card =
            2 * ∑ t ∈ s.powerset, (2 : ℝ) ^ t.card := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t ht
          have hnp : p ∉ t := fun h => hp (Finset.mem_powerset.mp ht h)
          rw [Finset.card_insert_of_notMem hnp, pow_succ]; ring
        rw [h2, ih, Finset.card_insert_of_notMem hp, pow_succ]; ring
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : p ∉ t₁ := fun h => hp (Finset.mem_powerset.mp ht₁ h)
        have h2 : p ∉ t₂ := fun h => hp (Finset.mem_powerset.mp ht₂ h)
        have := congrArg (fun u => u.erase p) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
      exact hp (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self p u))

/-- **Pilatte Proposition B.3 (Combinatorial Sieve):** For any finite squarefree canonical `Y`
and nonempty upward-closed `X ⊆ Y^∩`, for all `n : ℤ`:
`|(1_{∀ P ∈ Y, ¬ apMem P n}) - ∑_{some Q ∈ X} c_Q 1_{apMem Q n}| ≤ ∑_{some R ∈ ∂X} 3^{ω(R.2)} 1_{apMem R n}`. -/
theorem pilatte_prop_B_3 {Y : Finset (ℕ × ℕ)} (hY : ∀ P ∈ Y, IsCanonAP P ∧ Squarefree P.2)
    (X : Finset (Option (ℕ × ℕ)))
    (hX_sub : X ⊆ Y.powerset.image interAPFinset) (hX_ne : X.Nonempty)
    (hX_up : ∀ R ∈ X, ∀ R' ∈ Y.powerset.image interAPFinset, optAPSub R R' → R' ∈ X)
    (n : ℤ) :
    |(if ∀ P ∈ Y, ¬ apMem P n then (1 : ℝ) else 0) -
      (∑ R ∈ X, match R with
        | none => 0
        | some Q => sieveCoeff Y Q * (if apMem Q n then 1 else 0))| ≤
    ∑ R ∈ sieveBoundary Y X, match R with
      | none => 0
      | some Q => (3 : ℝ) ^ Q.2.primeFactors.card * (if apMem Q n then 1 else 0) := by
  classical
  let 𝒳 := Y.powerset.filter (fun S => interAPFinset S ∈ X)
  have h𝒳_sub : 𝒳 ⊆ Y.powerset := Finset.filter_subset _ _
  have huniv_mem : some apUniv ∈ X := by
    obtain ⟨R₀, hR₀⟩ := hX_ne
    have hu_in : some apUniv ∈ Y.powerset.image interAPFinset :=
      Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset Y, interAPFinset_empty⟩
    exact hX_up R₀ hR₀ (some apUniv) hu_in fun m _ => apMem_apUniv m
  have h𝒳_ne : 𝒳.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset Y, by rwa [interAPFinset_empty]⟩⟩
  have h𝒳_down : ∀ S ∈ 𝒳, ∀ S' ⊆ S, S' ∈ 𝒳 := by
    intro S hS S' hS'
    have hSY := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hS'Y : S' ⊆ Y := hS'.trans hSY
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'Y, ?_⟩
    apply hX_up (interAPFinset S) (Finset.mem_filter.mp hS).2 (interAPFinset S')
      (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hS'Y))
    intro m hm
    rw [optAPMem_interAPFinset_iff (fun P hP => (hY P (hS'Y hP)).1)]
    rw [optAPMem_interAPFinset_iff (fun P hP => (hY P (hSY hP)).1)] at hm
    exact fun P hP => hm P (hS' hP)
  have hmain_eq : ∑ S ∈ 𝒳, ((-1 : ℝ) ^ S.card) * (if ∀ P ∈ S, apMem P n then 1 else 0) =
      ∑ R ∈ X, match R with | none => 0 | some Q => sieveCoeff Y Q * (if apMem Q n then 1 else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := interAPFinset) (t := X)
      (fun S hS => (Finset.mem_filter.mp hS).2)]
    apply Finset.sum_congr rfl; intro R hR
    cases R with
    | none =>
      dsimp only
      apply Finset.sum_eq_zero; intro S hS
      have hSY := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
      have hnot := (interAPFinset_eq_none_iff fun P hP => (hY P (hSY hP)).1).mp (Finset.mem_filter.mp hS).2 n
      rw [ite_eq_right hnot, mul_zero]
    | some Q =>
      dsimp only
      have hfilt : 𝒳.filter (fun S => interAPFinset S = some Q) =
          Y.powerset.filter (fun S => interAPFinset S = some Q) := by
        ext S; simp only [Finset.mem_filter, 𝒳]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hR⟩, h2⟩⟩
      rw [hfilt]; unfold sieveCoeff; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro S hS
      have hSY := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hiff : (∀ P ∈ S, apMem P n) ↔ apMem Q n := by
        rw [← optAPMem_interAPFinset_iff (fun P hP => (hY P (hSY hP)).1), (Finset.mem_filter.mp hS).2]; rfl
      rw [if_congr hiff rfl rfl]
  by_cases hnone : ∀ P ∈ Y, ¬ apMem P n
  · rw [ite_eq_left hnone, ← hmain_eq, pilatte_lemma_B_1_empty Y 𝒳 h𝒳_ne h𝒳_down apMem n hnone h𝒳_sub,
      sub_self, abs_zero]
    apply Finset.sum_nonneg; intro R _; cases R <;> positivity
  · rw [ite_eq_right hnone]; push Not at hnone
    obtain ⟨P₀, hP₀Y, hP₀n⟩ := hnone
    have hb1 := pilatte_lemma_B_1_mem Y 𝒳 h𝒳_sub h𝒳_down apMem n hP₀Y hP₀n
    rw [hmain_eq] at hb1
    have hdiff : (0 : ℝ) - (∑ R ∈ X, match R with
        | none => 0 | some Q => sieveCoeff Y Q * (if apMem Q n then 1 else 0)) =
        ∑ S ∈ Y.powerset.filter (fun S => P₀ ∈ S ∧ S ∉ 𝒳 ∧ S.erase P₀ ∈ 𝒳),
          ((-1 : ℝ) ^ S.card) * (if ∀ P ∈ S, apMem P n then 1 else 0) := by linarith
    rw [hdiff]
    let B := Y.powerset.filter (fun S => P₀ ∈ S ∧ S ∉ 𝒳 ∧ S.erase P₀ ∈ 𝒳)
    have hB_map : ∀ S ∈ B, interAPFinset S ∈ sieveBoundary Y X := by
      intro S hS
      obtain ⟨hSY, hP₀S, hSnX, hSeX⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hSY,
        fun hmem => hSnX (Finset.mem_filter.mpr ⟨hSY, hmem⟩),
        interAPFinset (S.erase P₀), (Finset.mem_filter.mp hSeX).2, P₀, hP₀Y, ?_⟩
      conv_lhs => rw [← Finset.insert_erase hP₀S]
      exact interAPFinset_insert (hY P₀ hP₀Y).1
        (fun P hP => (hY P (Finset.mem_powerset.mp hSY (Finset.mem_erase.mp hP).2)).1)
    rw [← Finset.sum_fiberwise_of_maps_to hB_map]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun R hR => ?_)
    cases R with
    | none =>
      dsimp only
      have h0 : ∑ S ∈ B.filter (fun S => interAPFinset S = none),
          ((-1 : ℝ) ^ S.card) * (if ∀ P ∈ S, apMem P n then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro S hS
        have hSY := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
        have hnot := (interAPFinset_eq_none_iff fun P hP => (hY P (hSY hP)).1).mp
          (Finset.mem_filter.mp hS).2 n
        rw [ite_eq_right hnot, mul_zero]
      rw [h0, abs_zero]
    | some Q =>
      dsimp only
      by_cases hQn : apMem Q n
      · rw [ite_eq_left hQn, mul_one]
        have hQ_sf_and_can : IsCanonAP Q ∧ Squarefree Q.2 := by
          obtain ⟨S₀, hS₀Y, hS₀Q⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR).1
          have h1 := interAPFinset_eq_some_spec (fun P hP => (hY P (Finset.mem_powerset.mp hS₀Y hP)).1) hS₀Q
          exact ⟨h1.1, h1.2.2.1 fun P hP => (hY P (Finset.mem_powerset.mp hS₀Y hP)).2⟩
        let BQ := B.filter (fun S => interAPFinset S = some Q)
        have hBQ_ind : ∑ S ∈ BQ, ((-1 : ℝ) ^ S.card) * (if ∀ P ∈ S, apMem P n then 1 else 0) =
            ∑ S ∈ BQ, (-1 : ℝ) ^ S.card := by
          apply Finset.sum_congr rfl; intro S hS
          have hSY := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
          have hall : ∀ P ∈ S, apMem P n := by
            rw [← optAPMem_interAPFinset_iff (fun P hP => (hY P (hSY hP)).1), (Finset.mem_filter.mp hS).2]
            exact hQn
          rw [ite_eq_left hall, mul_one]
        rw [hBQ_ind]
        let XQ := X.filter (fun P => optAPInter P (some P₀) = some Q)
        have hBQ_map : ∀ S ∈ BQ, interAPFinset (S.erase P₀) ∈ XQ := by
          intro S hS
          obtain ⟨hSB, hSQ⟩ := Finset.mem_filter.mp hS
          obtain ⟨hSY, hP₀S, _, hSeX⟩ := Finset.mem_filter.mp hSB
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSeX).2, ?_⟩
          rw [← interAPFinset_insert (hY P₀ hP₀Y).1
            (fun P hP => (hY P (Finset.mem_powerset.mp hSY (Finset.mem_erase.mp hP).2)).1),
            Finset.insert_erase hP₀S, hSQ]
        rw [← Finset.sum_fiberwise_of_maps_to hBQ_map]
        have hfib : ∀ P ∈ XQ, |∑ S ∈ BQ.filter (fun S => interAPFinset (S.erase P₀) = P), (-1 : ℝ) ^ S.card| ≤
            match P with | none => 0 | some Pa => (2 : ℝ) ^ Pa.2.primeFactors.card := by
          intro P hP
          cases P with
          | none => have h0 := (Finset.mem_filter.mp hP).2; simp [optAPInter] at h0
          | some Pa =>
            have hsum_neg : ∑ S ∈ BQ.filter (fun S => interAPFinset (S.erase P₀) = some Pa), (-1 : ℝ) ^ S.card =
                -(sieveCoeff Y Pa) := by
              unfold sieveCoeff; rw [← Finset.sum_neg_distrib]
              refine Finset.sum_nbij (fun S => S.erase P₀) ?_ ?_ ?_ ?_
              · intro S hS
                obtain ⟨hSBQ, hSePa⟩ := Finset.mem_filter.mp hS
                have hSY := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSBQ).1).1
                exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha => hSY (Finset.mem_erase.mp ha).2, hSePa⟩
              · intro S₁ hS₁ S₂ hS₂ heq
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).1).2.1
                have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).1).2.1
                have := congrArg (insert P₀) heq
                rwa [Finset.insert_erase h1, Finset.insert_erase h2] at this
              · intro T hT
                obtain ⟨hTY, hTPa⟩ := Finset.mem_filter.mp hT
                have hPaX : some Pa ∈ X := (Finset.mem_filter.mp hP).1
                have hPaP₀ : optAPInter (some Pa) (some P₀) = some Q := (Finset.mem_filter.mp hP).2
                have hP₀_notT : P₀ ∉ T := by
                  intro hmem
                  have hIns := interAPFinset_insert (hY P₀ hP₀Y).1 (fun R hR => (hY R (Finset.mem_powerset.mp hTY hR)).1)
                  rw [Finset.insert_eq_of_mem hmem, hTPa, hPaP₀] at hIns
                  exact (Finset.mem_filter.mp hR).2.1 (hIns ▸ hPaX)
                have hinsY : insert P₀ T ∈ Y.powerset := Finset.mem_powerset.mpr fun a ha => by
                  rcases Finset.mem_insert.mp ha with rfl | ha'
                  · exact hP₀Y
                  · exact Finset.mem_powerset.mp hTY ha'
                have hinsQ : interAPFinset (insert P₀ T) = some Q := by
                  rw [interAPFinset_insert (hY P₀ hP₀Y).1 (fun R hR => (hY R (Finset.mem_powerset.mp hTY hR)).1),
                    hTPa, hPaP₀]
                refine ⟨insert P₀ T, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨hinsY, Finset.mem_insert_self P₀ T,
                    fun hX => (Finset.mem_filter.mp hR).2.1 (hinsQ ▸ (Finset.mem_filter.mp hX).2),
                    by rw [Finset.erase_insert hP₀_notT]; exact Finset.mem_filter.mpr ⟨hTY, hTPa ▸ hPaX⟩⟩,
                   hinsQ⟩, by rw [Finset.erase_insert hP₀_notT]; exact hTPa⟩), Finset.erase_insert hP₀_notT⟩
              · intro S hS
                have hP₀S := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).2.1
                rw [← Finset.card_erase_add_one hP₀S, pow_succ]; ring
            rw [hsum_neg, abs_neg]; exact abs_sieveCoeff_le hY Pa
        have hstep1 := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hfib)
        let ψ : Option (ℕ × ℕ) → Finset ℕ := fun P => match P with | none => ∅ | some Pa => Pa.2.primeFactors
        have hXQ_some : ∀ P ∈ XQ, ∃ Pa, P = some Pa ∧ IsCanonAP Pa ∧ Squarefree Pa.2 ∧
            ∀ m : ℤ, apMem Q m → apMem Pa m := by
          intro P hP
          cases P with
          | none => have h0 := (Finset.mem_filter.mp hP).2; simp [optAPInter] at h0
          | some Pa =>
            obtain ⟨S', hS'Y, hS'Pa⟩ := Finset.mem_image.mp (hX_sub (Finset.mem_filter.mp hP).1)
            have hspec := interAPFinset_eq_some_spec (fun A hA => (hY A (Finset.mem_powerset.mp hS'Y hA)).1) hS'Pa
            have hsub : ∀ m, apMem Q m → apMem Pa m := fun m hm =>
              ((apInter_eq_some_spec hspec.1 (hY P₀ hP₀Y).1 (Finset.mem_filter.mp hP).2).2.2 m |>.mp hm).1
            exact ⟨Pa, rfl, hspec.1, hspec.2.2.1 fun A hA => (hY A (Finset.mem_powerset.mp hS'Y hA)).2, hsub⟩
        have hψ_inj : Set.InjOn ψ (XQ : Set (Option (ℕ × ℕ))) := by
          intro P₁ hP₁ P₂ hP₂ heq
          obtain ⟨Pa₁, rfl, hcan1, hsf1, hsub1⟩ := hXQ_some P₁ hP₁
          obtain ⟨Pa₂, rfl, hcan2, hsf2, hsub2⟩ := hXQ_some P₂ hP₂
          dsimp only [ψ] at heq
          have hmod : Pa₁.2 = Pa₂.2 := by
            rw [← Nat.prod_primeFactors_of_squarefree hsf1, ← Nat.prod_primeFactors_of_squarefree hsf2, heq]
          congr 1; exact ap_eq_of_superset_mod_eq hQ_sf_and_can.1 hcan1 hcan2 hsub1 hsub2 hmod
        have hψ_sub : XQ.image ψ ⊆ Q.2.primeFactors.powerset := by
          intro A hA
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨Pa, rfl, hcan, _, hsub⟩ := hXQ_some P hP
          rw [Finset.mem_powerset]; intro p hp
          have hdvd := ((ap_subset_iff hQ_sf_and_can.1 hcan).mp hsub).1
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, dvd_trans hp.2.1 hdvd, hQ_sf_and_can.2.ne_zero⟩
        have hstep2 : ∑ P ∈ XQ, (match P with | none => (0 : ℝ) | some Pa => (2 : ℝ) ^ Pa.2.primeFactors.card) ≤
            ∑ A ∈ Q.2.primeFactors.powerset, (2 : ℝ) ^ A.card := by
          calc ∑ P ∈ XQ, (match P with | none => (0 : ℝ) | some Pa => (2 : ℝ) ^ Pa.2.primeFactors.card)
              = ∑ P ∈ XQ, (2 : ℝ) ^ (ψ P).card := by
                  apply Finset.sum_congr rfl; intro P hP
                  obtain ⟨Pa, rfl, _, _, _⟩ := hXQ_some P hP; rfl
            _ = ∑ A ∈ XQ.image ψ, (2 : ℝ) ^ A.card :=
                  (Finset.sum_image (f := fun A : Finset ℕ => (2 : ℝ) ^ A.card) hψ_inj).symm
            _ ≤ ∑ A ∈ Q.2.primeFactors.powerset, (2 : ℝ) ^ A.card :=
                  Finset.sum_le_sum_of_subset_of_nonneg hψ_sub fun _ _ _ => by positivity
        exact le_trans hstep1 (le_trans hstep2 (le_of_eq (sum_pow_two_powerset Q.2.primeFactors)))
      · rw [ite_eq_right hQn, mul_zero]
        have h0 : ∑ S ∈ B.filter (fun S => interAPFinset S = some Q),
            ((-1 : ℝ) ^ S.card) * (if ∀ P ∈ S, apMem P n then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro S hS
          have hSY := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
          have hnot : ¬ ∀ P ∈ S, apMem P n := by
            rw [← optAPMem_interAPFinset_iff (fun P hP => (hY P (hSY hP)).1), (Finset.mem_filter.mp hS).2]
            exact hQn
          rw [ite_eq_right hnot, mul_zero]
        rw [h0, abs_zero]

/-- Concrete non-vacuity witness for `pilatte_lemma_B_2`:
for `Ω = {3, 5}` and `𝒜 = {{3}, {5}}`, `|∑_{B ⊆ 𝒜, ⋃ B = Ω} (-1)^|B|| = 1 ≤ 2^2 = 4`. -/
example :
    |∑ B ∈ (({({3} : Finset ℕ), {5}} : Finset (Finset ℕ))).powerset.filter
        (fun B => B.biUnion id = ({3, 5} : Finset ℕ)), (-1 : ℝ) ^ B.card| ≤
      (2 : ℝ) ^ ({3, 5} : Finset ℕ).card :=
  pilatte_lemma_B_2 {3, 5} {{3}, {5}} (by decide)

end

end BallotBessel.PilatteWalks
