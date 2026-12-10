/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §§10.1–10.2: Predictable Words, Key-Position Rigidity (`Lemma 10.6`), & Counting (`Lemma 10.7`)

This file formalizes Pilatte §§10.1–10.2:
- `IsReducedWord`, `wordPos`, `wordNeigh`, `HasVarNeigh`, `IsTPredictable`, `WordEquiv`, `canonWord`
  (Definitions 10.2–10.5),
- `keyLetters`, `keyPosSet`,
- **Pilatte Lemma 10.6** (`pilatte_lemma_10_6`): equality of `keyPosSet` implies `WordEquiv`,
- **Pilatte Lemma 10.7** (`pilatte_lemma_10_7`): at most `n ^ (t * (2 + t + 2 * t^2))` equivalence
  classes of reduced `t`-predictable words of length `n`,
- Word compression `compressList`, `compressWord`, `runChangeBits`, and exact equivalence recovery
  (`wordEquiv_of_compress_and_bits`).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-! ### 1. Pilatte Definitions 10.2–10.5 -/

/-- **Pilatte Definition 10.2:** A word `w : Fin n → α` is reduced (`w ∈ W_n`) if no two
consecutive letters are equal. -/
def IsReducedWord {α : Type*} {n : ℕ} (w : Fin n → α) : Prop :=
  ∀ (i : Fin n) (hi : i.1 + 1 < n), w ⟨i.1 + 1, hi⟩ ≠ w i

/-- **Pilatte Definition 10.2 (`Pos(a; w)`):** Set of all positions of letter `a` in `w`. -/
def wordPos {α : Type*} [DecidableEq α] {n : ℕ} (w : Fin n → α) (a : α) : Finset (Fin n) :=
  Finset.univ.filter fun i => w i = a

/-- Set of letters immediately adjacent to position `i` in `w`. -/
def wordNeigh {α : Type*} [DecidableEq α] {n : ℕ} (w : Fin n → α) (i : Fin n) : Finset α :=
  (Finset.univ.filter fun j : Fin n => j.1 + 1 = i.1 ∨ i.1 + 1 = j.1).image w

/-- **Pilatte Definition 10.3:** Letter `a` has variable neighbours in `w` if two occurrences of
`a` have distinct neighbour sets. -/
def HasVarNeigh {α : Type*} [DecidableEq α] {n : ℕ} (w : Fin n → α) (a : α) : Prop :=
  ∃ i₁ i₂ : Fin n, w i₁ = a ∧ w i₂ = a ∧ wordNeigh w i₁ ≠ wordNeigh w i₂

/-- **Pilatte Definition 10.4 (`t`-predictable word):** Every letter appears `≤ t` times, and at
most `t` distinct letters have variable neighbours. -/
def IsTPredictable {α : Type*} [DecidableEq α] {n : ℕ} (t : ℕ) (w : Fin n → α) : Prop :=
  open Classical in
  (∀ a : α, (wordPos w a).card ≤ t) ∧
  ((Finset.univ.image w).filter (HasVarNeigh w)).card ≤ t

/-- **Pilatte Definition 10.5 (Word equivalence):** `w₁` and `w₂` have the same letter-equality
partition (equivalently, differ by a letter-relabelling bijection on their alphabets). -/
def WordEquiv {α β : Type*} {n : ℕ} (w₁ : Fin n → α) (w₂ : Fin n → β) : Prop :=
  ∀ i j : Fin n, w₁ i = w₁ j ↔ w₂ i = w₂ j

/-- Canonical first-appearance labelling of `w : Fin n → α` in `Fin n → Fin n`. -/
def canonWord {α : Type*} [DecidableEq α] {n : ℕ} (w : Fin n → α) : Fin n → Fin n := fun i =>
  (wordPos w (w i)).min' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma canonWord_eq_iff_apply_eq {γ : Type*} [DecidableEq γ] {n : ℕ}
    (w : Fin n → γ) (a b : Fin n) :
    canonWord w a = canonWord w b ↔ w a = w b := by
  constructor
  · intro h
    have ha : canonWord w a ∈ wordPos w (w a) := Finset.min'_mem _ _
    have hb : canonWord w b ∈ wordPos w (w b) := Finset.min'_mem _ _
    have h1 : w (canonWord w a) = w a := (Finset.mem_filter.mp ha).2
    have h2 : w (canonWord w b) = w b := (Finset.mem_filter.mp hb).2
    rw [← h1, h, h2]
  · intro h; unfold canonWord; simp only [h]

lemma canonWord_eq_iff_wordEquiv {α β : Type*} [DecidableEq α] [DecidableEq β] {n : ℕ}
    (w₁ : Fin n → α) (w₂ : Fin n → β) :
    canonWord w₁ = canonWord w₂ ↔ WordEquiv w₁ w₂ := by
  constructor
  · intro heq i j
    rw [← canonWord_eq_iff_apply_eq w₁ i j, ← canonWord_eq_iff_apply_eq w₂ i j, heq]
  · intro heq; funext i; unfold canonWord
    have hpos : wordPos w₁ (w₁ i) = wordPos w₂ (w₂ i) := by
      ext j; simp only [wordPos, Finset.mem_filter, Finset.mem_univ, true_and]; exact heq j i
    simp only [hpos]

/-! ### 2. Pilatte Lemma 10.6 -/

/-- Key letter set `L_w` of Pilatte Lemma 10.6 (for `n ≥ 2`): `{w 0, w 1}`, letters with variable
neighbours, and letters appearing adjacent to a letter with variable neighbours. -/
def keyLetters {α : Type*} [DecidableEq α] {n : ℕ} (hn : 2 ≤ n) (w : Fin n → α) : Finset α :=
  open Classical in
  ({w ⟨0, by omega⟩, w ⟨1, by omega⟩} : Finset α) ∪
  ((Finset.univ.image w).filter (HasVarNeigh w)) ∪
  (Finset.univ.filter fun i : Fin n =>
    ∃ j : Fin n, (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) ∧ HasVarNeigh w (w j)).image w

/-- Position-set signature `{Pos(a; w) : a ∈ L_w}` of Pilatte Lemma 10.6. -/
def keyPosSet {α : Type*} [DecidableEq α] {n : ℕ} (hn : 2 ≤ n) (w : Fin n → α) :
    Finset (Finset (Fin n)) :=
  (keyLetters hn w).image (wordPos w)

/-- **Pilatte Lemma 10.6:** For `n ≥ 2` and reduced words `w₁, w₂ : Fin n → α`, if
`keyPosSet hn w₁ = keyPosSet hn w₂`, then `w₁` and `w₂` are equivalent (`WordEquiv w₁ w₂`). -/
theorem pilatte_lemma_10_6 {α : Type*} [DecidableEq α] {n : ℕ} (hn : 2 ≤ n)
    {w₁ w₂ : Fin n → α} (hr1 : IsReducedWord w₁) (hr2 : IsReducedWord w₂)
    (hkey : keyPosSet hn w₁ = keyPosSet hn w₂) :
    WordEquiv w₁ w₂ := by
  classical
  suffices hall : ∀ k : Fin n, wordPos w₁ (w₁ k) = wordPos w₂ (w₂ k) by
    intro i j
    have hi := hall i
    have h1 : j ∈ wordPos w₁ (w₁ i) ↔ w₁ j = w₁ i := by simp [wordPos]
    have h2 : j ∈ wordPos w₂ (w₂ i) ↔ w₂ j = w₂ i := by simp [wordPos]
    have hiff : w₁ j = w₁ i ↔ w₂ j = w₂ i := by rw [← h1, hi, h2]
    exact ⟨fun h => (hiff.mp h.symm).symm, fun h => (hiff.mpr h.symm).symm⟩
  -- Strong induction on `k.1`
  intro ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let k : Fin n := ⟨m, hm⟩
    by_contra hne
    have hnot1 : w₁ k ∉ keyLetters hn w₁ := by
      intro hmem
      have hpos_in : wordPos w₁ (w₁ k) ∈ keyPosSet hn w₂ :=
        hkey ▸ Finset.mem_image_of_mem (wordPos w₁) hmem
      obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hpos_in
      have hk_in : k ∈ wordPos w₂ a := ha_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
      have hwk : w₂ k = a := (Finset.mem_filter.mp hk_in).2
      exact hne (ha_eq.symm.trans (by rw [hwk]))
    have hnot2 : w₂ k ∉ keyLetters hn w₂ := by
      intro hmem
      have hpos_in : wordPos w₂ (w₂ k) ∈ keyPosSet hn w₁ :=
        hkey.symm ▸ Finset.mem_image_of_mem (wordPos w₂) hmem
      obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hpos_in
      have hk_in : k ∈ wordPos w₁ a := ha_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
      have hwk : w₁ k = a := (Finset.mem_filter.mp hk_in).2
      exact hne ((by rw [hwk] : wordPos w₁ (w₁ k) = wordPos w₁ a).trans ha_eq)
    have hm2 : 2 ≤ m := by
      by_contra hlt; push Not at hlt
      apply hnot1; unfold keyLetters
      apply Finset.mem_union_left; apply Finset.mem_union_left
      have h01 : m = 0 ∨ m = 1 := by omega
      rcases h01 with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    let k₁ : Fin n := ⟨m - 1, by omega⟩
    let k₂ : Fin n := ⟨m - 2, by omega⟩
    have hpos1 : wordPos w₁ (w₁ k₁) = wordPos w₂ (w₂ k₁) := ih (m - 1) (by omega) (by omega)
    have hpos2 : wordPos w₁ (w₁ k₂) = wordPos w₂ (w₂ k₂) := ih (m - 2) (by omega) (by omega)
    have hne1_k2 : w₁ k ≠ w₁ k₂ := by
      intro heq
      have hk_in : k ∈ wordPos w₂ (w₂ k₂) := hpos2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩
      have hw2_eq : w₂ k = w₂ k₂ := (Finset.mem_filter.mp hk_in).2
      exact hne (by rw [heq, hw2_eq, hpos2])
    have hne2_k2 : w₂ k ≠ w₂ k₂ := by
      intro heq
      have hk_in : k ∈ wordPos w₁ (w₁ k₂) := hpos2.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩
      have hw1_eq : w₁ k = w₁ k₂ := (Finset.mem_filter.mp hk_in).2
      exact hne1_k2 hw1_eq
    -- Helper: exact description of `wordPos w (w k)` from `k₁, k₂` when `w k ∉ keyLetters hn w`
    have hdesc : ∀ (w : Fin n → α), IsReducedWord w → w k ∉ keyLetters hn w → w k ≠ w k₂ →
        wordPos w (w k) = Finset.univ.filter fun l : Fin n =>
          (∃ r ∈ wordPos w (w k₁), r.1 + 1 = l.1 ∨ l.1 + 1 = r.1) ∧ l ∉ wordPos w (w k₂) := by
      intro w hred hnot hnek2
      have hconst_k : ¬ HasVarNeigh w (w k) := fun hv => hnot (by
        unfold keyLetters
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem w (Finset.mem_univ k), hv⟩)))
      have hconst_k1 : ¬ HasVarNeigh w (w k₁) := fun hv => hnot (by
        unfold keyLetters
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨k₁, Or.inl (by dsimp [k₁, k]; omega), hv⟩⟩, rfl⟩))
      have hneigh_k1 : wordNeigh w k₁ = {w k₂, w k} := by
        ext a; simp only [wordNeigh, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨j, h1 | h2, rfl⟩
          · left; congr 1; exact Fin.ext (by dsimp [k₁, k₂] at h1 ⊢; omega)
          · right; congr 1; exact Fin.ext (by dsimp [k₁, k] at h2 ⊢; omega)
        · rintro (rfl | rfl)
          · exact ⟨k₂, Or.inl (by dsimp [k₁, k₂]; omega), rfl⟩
          · exact ⟨k, Or.inr (by dsimp [k₁, k]; omega), rfl⟩
      ext l; simp only [wordPos, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hwl
        refine ⟨?_, fun hl2 => hnek2 (hwl.symm.trans hl2)⟩
        have hneq : wordNeigh w l = wordNeigh w k := by
          by_contra hne_n; exact hconst_k ⟨l, k, hwl, rfl, hne_n⟩
        have hk1_in : w k₁ ∈ wordNeigh w k :=
          Finset.mem_image.mpr ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by dsimp [k₁, k]; omega)⟩, rfl⟩
        rw [← hneq] at hk1_in
        obtain ⟨r, hr_adj, hwr⟩ := Finset.mem_image.mp hk1_in
        exact ⟨r, hwr, (Finset.mem_filter.mp hr_adj).2⟩
      · rintro ⟨⟨r, hwr, hadj⟩, hl2⟩
        have hneq : wordNeigh w r = wordNeigh w k₁ := by
          by_contra hne_n; exact hconst_k1 ⟨r, k₁, hwr, rfl, hne_n⟩
        have hl_in : w l ∈ wordNeigh w r :=
          Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, rfl⟩
        rw [hneq, hneigh_k1] at hl_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl_in
        exact hl_in.resolve_left hl2
    have h1 := hdesc w₁ hr1 hnot1 hne1_k2
    have h2 := hdesc w₂ hr2 hnot2 hne2_k2
    rw [hpos1, hpos2] at h1
    exact hne (h1.trans h2.symm)

/-! ### 3. Pilatte Lemma 10.7 -/

/-- **Pilatte Lemma 10.7:** For `n ≥ 1`, `t ≥ 1`, and any finite set `W_pred` of reduced
`t`-predictable words of length `n`, the number of equivalence classes `(W_pred.image canonWord).card`
is at most `n ^ (t * (2 + t + 2 * t ^ 2))`. -/
theorem pilatte_lemma_10_7 {α : Type*} [DecidableEq α] {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (W_pred : Finset (Fin n → α))
    (hred : ∀ w ∈ W_pred, IsReducedWord w)
    (hpred : ∀ w ∈ W_pred, IsTPredictable t w) :
    (W_pred.image canonWord).card ≤ n ^ (t * (2 + t + 2 * t ^ 2)) := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    have hle1 : (W_pred.image canonWord).card ≤ 1 := by
      calc (W_pred.image canonWord).card ≤ Fintype.card (Fin 1 → Fin 1) := Finset.card_le_univ _
        _ = 1 := by simp
    simpa using hle1
  · have hn2 : 2 ≤ n := by omega
    let M := 2 + t + 2 * t ^ 2
    have hM_pos : 0 < M := by omega
    -- Every `w ∈ W_pred` has `|keyLetters hn2 w| ≤ M`
    have hkey_card : ∀ w ∈ W_pred, (keyLetters hn2 w).card ≤ M := by
      intro w hw
      obtain ⟨hmult, hvar⟩ := hpred w hw
      let V := (Finset.univ.image w).filter (HasVarNeigh w)
      have hV_le : V.card ≤ t := hvar
      let Adj := Finset.univ.filter fun i : Fin n =>
        ∃ j : Fin n, (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) ∧ HasVarNeigh w (w j)
      have hAdj_le : Adj.card ≤ 2 * t ^ 2 := by
        let Vpos := Finset.univ.filter fun j : Fin n => HasVarNeigh w (w j)
        have hVpos_le : Vpos.card ≤ t * t := by
          have hsub : Vpos ⊆ V.biUnion (wordPos w) := by
            intro j hj
            have hv := (Finset.mem_filter.mp hj).2
            exact Finset.mem_biUnion.mpr ⟨w j, Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem w (Finset.mem_univ j), hv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
          calc Vpos.card ≤ (V.biUnion (wordPos w)).card := Finset.card_le_card hsub
            _ ≤ ∑ a ∈ V, (wordPos w a).card := Finset.card_biUnion_le
            _ ≤ ∑ _a ∈ V, t := Finset.sum_le_sum fun a _ => hmult a
            _ = V.card * t := by simp
            _ ≤ t * t := Nat.mul_le_mul_right t hV_le
        have hAdj_sub : Adj ⊆ Vpos.biUnion (fun j => Finset.univ.filter fun i : Fin n =>
            j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := by
          intro i hi
          obtain ⟨j, hadj, hv⟩ := (Finset.mem_filter.mp hi).2
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩⟩
        have hnb2 : ∀ j : Fin n, (Finset.univ.filter fun i : Fin n => j.1 + 1 = i.1 ∨ i.1 + 1 = j.1).card ≤ 2 := by
          intro j
          let S2 : Finset (Fin n) :=
            (if h : j.1 + 1 < n then {⟨j.1 + 1, h⟩} else ∅) ∪
            (if h : 0 < j.1 then {⟨j.1 - 1, by have := j.2; omega⟩} else ∅)
          have hsub2 : (Finset.univ.filter fun i : Fin n => j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) ⊆ S2 := by
            intro i hi; rcases (Finset.mem_filter.mp hi).2 with h1 | h2
            · apply Finset.mem_union_left
              have hlt : j.1 + 1 < n := by have := i.2; omega
              rw [dite_eq_left hlt, Finset.mem_singleton]; exact Fin.ext h1.symm
            · apply Finset.mem_union_right
              have hpos : 0 < j.1 := by omega
              rw [dite_eq_left hpos, Finset.mem_singleton]; exact Fin.ext (by dsimp; omega)
          calc (Finset.univ.filter fun i : Fin n => j.1 + 1 = i.1 ∨ i.1 + 1 = j.1).card
              ≤ S2.card := Finset.card_le_card hsub2
            _ ≤ (if h : j.1 + 1 < n then ({⟨j.1 + 1, h⟩} : Finset (Fin n)) else ∅).card +
                (if h : 0 < j.1 then ({⟨j.1 - 1, by have := j.2; omega⟩} : Finset (Fin n)) else ∅).card :=
                  Finset.card_union_le _ _
            _ ≤ 1 + 1 := by
                  have ha : (if h : j.1 + 1 < n then ({⟨j.1 + 1, h⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
                    split_ifs <;> simp
                  have hb : (if h : 0 < j.1 then ({⟨j.1 - 1, by have := j.2; omega⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
                    split_ifs <;> simp
                  omega
            _ = 2 := rfl
        calc Adj.card ≤ (Vpos.biUnion fun j => Finset.univ.filter fun i : Fin n =>
                j.1 + 1 = i.1 ∨ i.1 + 1 = j.1).card := Finset.card_le_card hAdj_sub
          _ ≤ ∑ j ∈ Vpos, (Finset.univ.filter fun i : Fin n => j.1 + 1 = i.1 ∨ i.1 + 1 = j.1).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ Vpos, 2 := Finset.sum_le_sum fun j _ => hnb2 j
          _ = Vpos.card * 2 := by simp
          _ ≤ (t * t) * 2 := Nat.mul_le_mul_right 2 hVpos_le
          _ = 2 * t ^ 2 := by ring
      unfold keyLetters
      have h01 : ({w ⟨0, by omega⟩, w ⟨1, by omega⟩} : Finset α).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      calc (({w ⟨0, by omega⟩, w ⟨1, by omega⟩} ∪ V) ∪ Adj.image w).card
          ≤ ({w ⟨0, by omega⟩, w ⟨1, by omega⟩} ∪ V).card + (Adj.image w).card := Finset.card_union_le _ _
        _ ≤ ({w ⟨0, by omega⟩, w ⟨1, by omega⟩} : Finset α).card + V.card + Adj.card := by
              have h1 := Finset.card_union_le ({w ⟨0, by omega⟩, w ⟨1, by omega⟩} : Finset α) V
              have h2 := Finset.card_image_le (s := Adj) (f := w)
              omega
        _ ≤ 2 + t + 2 * t ^ 2 := by omega
    -- Every `keyPosSet hn2 w` is the image of some `F : Fin M → Fin t → Fin n`
    let decode : (Fin M → Fin t → Fin n) → Finset (Finset (Fin n)) := fun F =>
      Finset.univ.image fun m => Finset.univ.image (F m)
    have hsurj : W_pred.image (keyPosSet hn2) ⊆ Finset.univ.image decode := by
      intro K hK
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hK
      have hKne : (keyPosSet hn2 w).Nonempty := by
        refine ⟨wordPos w (w ⟨0, by omega⟩), Finset.mem_image_of_mem _ ?_⟩
        unfold keyLetters; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      have hKcard : (keyPosSet hn2 w).card ≤ M := le_trans Finset.card_image_le (hkey_card w hw)
      -- Parametrize `keyPosSet hn2 w` by `Fin M`
      let eK : Fin (keyPosSet hn2 w).card ≃ {S // S ∈ keyPosSet hn2 w} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
      let S_of : Fin M → Finset (Fin n) := fun m =>
        if h : m.1 < (keyPosSet hn2 w).card then (eK ⟨m.1, h⟩).1 else hKne.choose
      have hS_in : ∀ m : Fin M, S_of m ∈ keyPosSet hn2 w := fun m => by
        dsimp only [S_of]; split_ifs with h
        · exact (eK ⟨m.1, h⟩).2
        · exact hKne.choose_spec
      have hS_ne_le : ∀ S ∈ keyPosSet hn2 w, S.Nonempty ∧ S.card ≤ t := by
        intro S hS; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hS
        refine ⟨?_, (hpred w hw).1 a⟩
        -- Every `a ∈ keyLetters hn2 w` appears in `w`
        unfold keyLetters at ha
        rcases Finset.mem_union.mp ha with ha1 | ha2
        · rcases Finset.mem_union.mp ha1 with ha01 | haV
          · rcases Finset.mem_insert.mp ha01 with rfl | ha1'
            · exact ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            · rw [Finset.mem_singleton.mp ha1']
              exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp haV).1
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha2
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      let F : Fin M → Fin t → Fin n := fun m r =>
        let S := S_of m
        have hS := hS_ne_le S (hS_in m)
        let eS : Fin S.card ≃ {x // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
        if h : r.1 < S.card then (eS ⟨r.1, h⟩).1 else hS.1.choose
      refine Finset.mem_image.mpr ⟨F, Finset.mem_univ F, ?_⟩
      ext S; simp only [decode, Finset.mem_image, Finset.mem_univ, true_and]
      have himF : ∀ m : Fin M, Finset.univ.image (F m) = S_of m := by
        intro m
        have hS := hS_ne_le (S_of m) (hS_in m)
        let eS : Fin (S_of m).card ≃ {x // x ∈ S_of m} := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩; dsimp only [F]; split_ifs with h
          · exact (eS ⟨r.1, h⟩).2
          · exact hS.1.choose_spec
        · intro hx
          let idx := eS.symm ⟨x, hx⟩
          have hlt : idx.1 < t := lt_of_lt_of_le idx.2 hS.2
          refine ⟨⟨idx.1, hlt⟩, ?_⟩
          dsimp only [F]; rw [dite_eq_left idx.2]
          exact congrArg Subtype.val (eS.apply_symm_apply ⟨x, hx⟩)
      constructor
      · rintro ⟨m, rfl⟩; rw [himF m]; exact hS_in m
      · intro hS
        let idx := eK.symm ⟨S, hS⟩
        have hlt : idx.1 < M := lt_of_lt_of_le idx.2 hKcard
        refine ⟨⟨idx.1, hlt⟩, ?_⟩
        rw [himF ⟨idx.1, hlt⟩]; dsimp only [S_of]; rw [dite_eq_left idx.2]; simp [idx]
    -- `keyPosSet hn2` determines `canonWord` on `W_pred` by Lemma 10.6
    have hcard_le_key : (W_pred.image canonWord).card ≤ (W_pred.image (keyPosSet hn2)).card := by
      have hex : ∀ c ∈ W_pred.image canonWord, ∃ w ∈ W_pred, canonWord w = c :=
        fun c hc => Finset.mem_image.mp hc
      let f : (Fin n → Fin n) → Finset (Finset (Fin n)) := fun c =>
        if h : c ∈ W_pred.image canonWord then keyPosSet hn2 (Classical.choose (hex c h)) else ∅
      have hf_inj : Set.InjOn f ((W_pred.image canonWord) : Set (Fin n → Fin n)) := by
        intro c₁ hc₁ c₂ hc₂ heq
        have h1 := Classical.choose_spec (hex c₁ (Finset.mem_coe.mp hc₁))
        have h2 := Classical.choose_spec (hex c₂ (Finset.mem_coe.mp hc₂))
        have hkey_eq : keyPosSet hn2 (Classical.choose (hex c₁ (Finset.mem_coe.mp hc₁))) =
            keyPosSet hn2 (Classical.choose (hex c₂ (Finset.mem_coe.mp hc₂))) := by
          dsimp only [f] at heq
          rwa [dite_eq_left (Finset.mem_coe.mp hc₁), dite_eq_left (Finset.mem_coe.mp hc₂)] at heq
        have hweq := pilatte_lemma_10_6 hn2 (hred _ h1.1) (hred _ h2.1) hkey_eq
        rw [← h1.2, ← h2.2]; exact (canonWord_eq_iff_wordEquiv _ _).mpr hweq
      have hf_sub : (W_pred.image canonWord).image f ⊆ W_pred.image (keyPosSet hn2) := by
        intro K hK; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
        dsimp only [f]; rw [dite_eq_left hc]
        exact Finset.mem_image_of_mem _ (Classical.choose_spec (hex c hc)).1
      calc (W_pred.image canonWord).card
          = ((W_pred.image canonWord).image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ (W_pred.image (keyPosSet hn2)).card := Finset.card_le_card hf_sub
    calc (W_pred.image canonWord).card
        ≤ (W_pred.image (keyPosSet hn2)).card := hcard_le_key
      _ ≤ (Finset.univ.image decode).card := Finset.card_le_card hsurj
      _ ≤ (Finset.univ : Finset (Fin M → Fin t → Fin n)).card := Finset.card_image_le
      _ = n ^ (t * M) := by simp [Fintype.card_pi, pow_mul]

/-! ### 4. Word compression (`compressWord`) and bitmask recovery -/

/-- Run-change bitmask of `v : Fin m → α`: `true` at `0` and at every index `i > 0` where
`v i ≠ v (i - 1)`. -/
def runChangeBits {α : Type*} [DecidableEq α] {m : ℕ} (v : Fin m → α) : Fin m → Bool := fun i =>
  if h : i.1 = 0 then true else decide (v i ≠ v ⟨i.1 - 1, by have := i.2; omega⟩)

/-- Indices where a new constant run starts in `v : Fin m → α`. -/
def runStarts {α : Type*} [DecidableEq α] {m : ℕ} (v : Fin m → α) : Finset (Fin m) :=
  Finset.univ.filter fun i => runChangeBits v i = true

/-- Compressed word `(k, w)` of `v : Fin m → α` obtained by reading `v` at its run-start indices
in increasing order (Pilatte Definition 10.8). -/
def compressWord {α : Type*} [DecidableEq α] {m : ℕ} (v : Fin m → α) : Σ k : ℕ, Fin k → α :=
  ⟨(runStarts v).card, fun r => v ((runStarts v).orderEmbOfFin rfl r)⟩

lemma compressWord_len_le {α : Type*} [DecidableEq α] {m : ℕ} (v : Fin m → α) :
    (compressWord v).1 ≤ m := by
  simpa [compressWord] using Finset.card_le_univ (runStarts v)

private lemma eq_of_no_runStart_between {α : Type*} [DecidableEq α] {m : ℕ} (v : Fin m → α)
    {a b : Fin m} (hab : a ≤ b)
    (hno : ∀ j : Fin m, a < j → j ≤ b → j ∉ runStarts v) :
    v b = v a := by
  rcases b with ⟨b, hb⟩
  induction b with
  | zero =>
    have ha0 : a = ⟨0, hb⟩ := Fin.ext (Nat.eq_zero_of_le_zero hab)
    rw [ha0]
  | succ b ih =>
    by_cases hlt : a.1 = b + 1
    · have haeq : a = ⟨b + 1, hb⟩ := Fin.ext hlt
      rw [haeq]
    · have hab' : a ≤ ⟨b, by omega⟩ := by show a.1 ≤ b; have : a.1 ≤ b + 1 := hab; omega
      have hprev : v ⟨b, by omega⟩ = v a := ih (by omega) hab' fun j hja hjb =>
        hno j hja (le_trans hjb (show b ≤ b + 1 by omega))
      have hnot_in : (⟨b + 1, hb⟩ : Fin m) ∉ runStarts v :=
        hno ⟨b + 1, hb⟩ (show a.1 < b + 1 by have : a.1 ≤ b + 1 := hab; omega) le_rfl
      have hne_true : runChangeBits v ⟨b + 1, hb⟩ ≠ true := fun ht =>
        hnot_in (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      unfold runChangeBits at hne_true
      have hnz : b + 1 ≠ 0 := Nat.succ_ne_zero b
      rw [dite_eq_right hnz] at hne_true
      have hveq : v ⟨b + 1, hb⟩ = v ⟨b, by omega⟩ := by
        by_contra hne
        exact hne_true (decide_eq_true (by simpa using hne))
      exact hveq.trans hprev

lemma compressWord_isReduced {α : Type*} [DecidableEq α] {m : ℕ} (v : Fin m → α) :
    IsReducedWord (compressWord v).2 := by
  intro r hr
  dsimp only [compressWord]
  set emb := (runStarts v).orderEmbOfFin rfl
  set a : Fin m := emb r
  set b : Fin m := emb ⟨r.1 + 1, hr⟩
  have hab : a < b := emb.strictMono (show r < ⟨r.1 + 1, hr⟩ from Nat.lt_succ_self r.1)
  have hb_in : b ∈ runStarts v := Finset.orderEmbOfFin_mem (runStarts v) rfl ⟨r.1 + 1, hr⟩
  have hb_pos : b.1 ≠ 0 := by have : a.1 < b.1 := hab; omega
  let b1 : Fin m := ⟨b.1 - 1, by have := b.2; omega⟩
  have hab1 : a ≤ b1 := by show a.1 ≤ b.1 - 1; have : a.1 < b.1 := hab; omega
  have hno : ∀ j : Fin m, a < j → j ≤ b1 → j ∉ runStarts v := by
    intro j hja hjb hj_in
    obtain ⟨s, hs⟩ : ∃ s : Fin (runStarts v).card, emb s = j := by
      have hmem : j ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact hj_in
      exact hmem
    have hrs : r < s := emb.lt_iff_lt.mp (by rw [hs]; exact hja)
    have hsb : s < ⟨r.1 + 1, hr⟩ := emb.lt_iff_lt.mp (by
      rw [hs]; exact lt_of_le_of_lt hjb (show b.1 - 1 < b.1 by omega))
    have h1 : r.1 < s.1 := hrs
    have h2 : s.1 < r.1 + 1 := hsb
    omega
  have hvb1 : v b1 = v a := eq_of_no_runStart_between v hab1 hno
  have hbit : runChangeBits v b = true := (Finset.mem_filter.mp hb_in).2
  unfold runChangeBits at hbit
  rw [dite_eq_right hb_pos] at hbit
  have hne : v b ≠ v b1 := of_decide_eq_true hbit
  rwa [hvb1] at hne

private lemma val_eq_runStart_max {γ : Type*} [DecidableEq γ] {m : ℕ}
    (v : Fin m → γ) (i : Fin m)
    (hSne : ((runStarts v).filter (fun s => s ≤ i)).Nonempty) :
    v i = v (((runStarts v).filter (fun s => s ≤ i)).max' hSne) := by
  set S := (runStarts v).filter (fun s => s ≤ i)
  set a := S.max' hSne
  have ha_le : a ≤ i := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  apply eq_of_no_runStart_between v ha_le
  intro j hja hji hj_in
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hj_in, hji⟩
  have hle := Finset.le_max' S j hjS
  exact not_lt.mpr hle hja

/-- Exact recovery of `WordEquiv v₁ v₂` from `runChangeBits v₁ = runChangeBits v₂` and
equivalence of compressed words `(compressWord v₁).2` and `(compressWord v₂).2`. -/
theorem wordEquiv_of_compress_and_bits {α β : Type*} [DecidableEq α] [DecidableEq β] {m : ℕ}
    {v₁ : Fin m → α} {v₂ : Fin m → β}
    (hbits : runChangeBits v₁ = runChangeBits v₂)
    (hlen : (compressWord v₁).1 = (compressWord v₂).1)
    (heq : WordEquiv (compressWord v₁).2 (fun i => (compressWord v₂).2 ⟨i.1, hlen ▸ i.2⟩)) :
    WordEquiv v₁ v₂ := by
  have hrs_eq : runStarts v₁ = runStarts v₂ := by unfold runStarts; rw [hbits]
  have hex_r : ∀ (i : Fin m), ∃ r : Fin (compressWord v₁).1,
      v₁ i = (compressWord v₁).2 r ∧ v₂ i = (compressWord v₂).2 ⟨r.1, hlen ▸ r.2⟩ := by
    intro i
    have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
    let S₁ := (runStarts v₁).filter (fun s => s ≤ i)
    have hS₁ne : S₁.Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [runChangeBits]⟩, Nat.zero_le _⟩⟩
    set a := S₁.max' hS₁ne
    have ha_in1 : a ∈ runStarts v₁ := (Finset.mem_filter.mp (Finset.max'_mem S₁ hS₁ne)).1
    have hmem_rng : a ∈ Set.range ((runStarts v₁).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact ha_in1
    obtain ⟨r, hr⟩ := hmem_rng
    refine ⟨r, ?_, ?_⟩
    · dsimp only [compressWord]; rw [hr]; exact val_eq_runStart_max v₁ i hS₁ne
    · have hS₂ne : ((runStarts v₂).filter (fun s => s ≤ i)).Nonempty := by
        rw [← hrs_eq]; exact hS₁ne
      have h2 := val_eq_runStart_max v₂ i hS₂ne
      have hmax_eq : ((runStarts v₂).filter (fun s => s ≤ i)).max' hS₂ne = a := by
        have hS2 : (runStarts v₂).filter (fun s => s ≤ i) = S₁ := by simp [S₁, hrs_eq]
        congr 1
      have hcard_eq : (runStarts v₁).card = (runStarts v₂).card := hlen
      have hemb_eq : (runStarts v₂).orderEmbOfFin rfl ⟨r.1, hcard_eq ▸ r.2⟩ = a := by
        have h1 : ∀ (T₁ T₂ : Finset (Fin m)) (hT : T₁ = T₂) (k : Fin T₁.card)
            (hk : k.1 < T₂.card), T₂.orderEmbOfFin rfl ⟨k.1, hk⟩ = T₁.orderEmbOfFin rfl k := by
          intro T₁ T₂ hT k hk; subst hT; rfl
        rw [h1 (runStarts v₁) (runStarts v₂) hrs_eq r (hcard_eq ▸ r.2), hr]
      dsimp only [compressWord]
      rw [hemb_eq, ← hmax_eq]; exact h2
  intro i j
  obtain ⟨ri, hri1, hri2⟩ := hex_r i
  obtain ⟨rj, hrj1, hrj2⟩ := hex_r j
  rw [hri1, hrj1, hri2, hrj2]
  exact heq ri rj

/-- Concrete non-vacuity witness for `pilatte_lemma_10_6` and `pilatte_lemma_10_7`:
the alternating reduced 2-predictable word `![0, 1, 0, 1]` satisfies the Lemma 10.7 bound. -/
example :
    let w : Fin 4 → ℕ := ![0, 1, 0, 1]
    IsReducedWord w ∧ IsTPredictable 2 w ∧
    (({w} : Finset (Fin 4 → ℕ)).image canonWord).card ≤ 4 ^ (2 * (2 + 2 + 2 * 2 ^ 2)) := by
  classical
  have hr : IsReducedWord (![0, 1, 0, 1] : Fin 4 → ℕ) := by
    intro i hi; fin_cases i
    · dsimp; decide
    · dsimp; decide
    · dsimp; decide
    · exact False.elim (by simp at hi)
  have hp : IsTPredictable 2 (![0, 1, 0, 1] : Fin 4 → ℕ) := by
    refine ⟨fun a => ?_, ?_⟩
    · by_cases h0 : a = 0
      · subst h0; have : wordPos (![0, 1, 0, 1] : Fin 4 → ℕ) 0 = {0, 2} := by decide
        rw [this]; decide
      · by_cases h1 : a = 1
        · subst h1; have : wordPos (![0, 1, 0, 1] : Fin 4 → ℕ) 1 = {1, 3} := by decide
          rw [this]; decide
        · have : wordPos (![0, 1, 0, 1] : Fin 4 → ℕ) a = ∅ := by
            ext i; simp only [wordPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            fin_cases i <;> simp [Ne.symm h0, Ne.symm h1]
          rw [this]; decide
    · calc ((Finset.univ.image (![0, 1, 0, 1] : Fin 4 → ℕ)).filter (HasVarNeigh ![0, 1, 0, 1])).card
          ≤ (Finset.univ.image (![0, 1, 0, 1] : Fin 4 → ℕ)).card := Finset.card_filter_le _ _
        _ = 2 := by decide
  exact ⟨hr, hp, pilatte_lemma_10_7 (by decide) (by decide) {![0, 1, 0, 1]}
    (fun w hw => by simp at hw; subst hw; exact hr)
    (fun w hw => by simp at hw; subst hw; exact hp)⟩

end

end BallotBessel.PilatteWalks
