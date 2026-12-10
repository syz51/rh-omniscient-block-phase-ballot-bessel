/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.PredictableWords
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pilatte §12.1 (Part 1): Separated Repetitions, Pair Trichotomy & Segment Splitting

This module formalizes the first half of Pilatte (`arXiv:2310.19357`) §12.1:
- `HasSeparatedReps` (Definition 12.2): `m` separated repetitions `k_0 < l_0 < k_1 < l_1 < ...`;
- `pilatte_lemma_12_3` (+ `pilatte_lemma_12_3_anti`): separated repetitions vs injective substring;
- `chain_or_antichain` (elementary Mirsky induction) & `pilatte_lemma_12_9` (pair-order trichotomy);
- `segImg`, `pilatte_lemma_12_4`, and `pilatte_lemma_12_6` (distinct letter-set anchor segments).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open Finset BallotBessel.PilatteWalks

noncomputable section

/-! ### 1. Separated Repetitions (Definition 12.2) and Lemma 12.3 -/

/-- **Pilatte Definition 12.2:** Word `w : Fin n → α` contains `m` separated repetitions:
`k 0 < l 0 < k 1 < l 1 < ... < k (m-1) < l (m-1)` with `w (k i) = w (l i)`. -/
def HasSeparatedReps {α : Type*} {n : ℕ} (w : Fin n → α) (m : ℕ) : Prop :=
  ∃ (k l : Fin m → Fin n),
    (∀ i, k i < l i) ∧
    (∀ (i : Fin m) (hi : i.1 + 1 < m), l i < k ⟨i.1 + 1, hi⟩) ∧
    (∀ i, w (k i) = w (l i))

lemma hasSeparatedReps_mono {α : Type*} {n m₁ m₂ : ℕ} {w : Fin n → α}
    (hle : m₁ ≤ m₂) (h : HasSeparatedReps w m₂) : HasSeparatedReps w m₁ := by
  obtain ⟨k, l, hkl, hsep, hweq⟩ := h
  refine ⟨fun i => k ⟨i.1, lt_of_lt_of_le i.2 hle⟩, fun i => l ⟨i.1, lt_of_lt_of_le i.2 hle⟩,
    fun i => hkl _, fun i hi => hsep ⟨i.1, lt_of_lt_of_le i.2 hle⟩ (lt_of_lt_of_le hi hle),
    fun i => hweq _⟩

lemma hasSeparatedReps_of_wordPos_gt {α : Type*} [DecidableEq α] {n t : ℕ}
    {w : Fin n → α} {a : α} (ht : t < (wordPos w a).card) :
    HasSeparatedReps w ((t + 1) / 2) := by
  let S := wordPos w a
  let emb := S.orderEmbOfFin rfl
  have hS_gt : t < S.card := ht
  have hm : 2 * ((t + 1) / 2) ≤ S.card := by omega
  refine ⟨fun i => emb ⟨2 * i.1, by omega⟩, fun i => emb ⟨2 * i.1 + 1, by omega⟩,
    fun i => emb.strictMono (by show 2 * i.1 < 2 * i.1 + 1; omega),
    fun i hi => emb.strictMono (by show 2 * i.1 + 1 < 2 * (i.1 + 1); omega),
    fun i => ?_⟩
  have h1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl ⟨2 * i.1, by omega⟩)).2
  have h2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl ⟨2 * i.1 + 1, by omega⟩)).2
  exact h1.trans h2.symm

private lemma blk_hi_lt {r q m : ℕ} (hq : 1 ≤ q) (hr : r < q) (hm : q * q ≤ m) :
    r * q + q - 1 < m := by
  have h1 : (r + 1) * q ≤ q * q := Nat.mul_le_mul_right q hr
  have h2 : r * q + q = (r + 1) * q := by ring
  omega

/-- **Pilatte Lemma 12.3:** Given strictly increasing positions `k : Fin m → Fin n` with `q * q ≤ m`,
either `w` has `q` separated repetitions, or there is a contiguous `q`-block `[r*q, r*q + q - 1]`
on whose span `[k(r*q), k(r*q + q - 1)]` the word `w` is injective. -/
theorem pilatte_lemma_12_3 {α : Type*} {n m q : ℕ} (w : Fin n → α)
    (k : Fin m → Fin n) (hk : StrictMono k) (hq : 1 ≤ q) (hm : q * q ≤ m) :
    HasSeparatedReps w q ∨
    ∃ (r : ℕ) (hr : r * q + q ≤ m),
      ∀ a b : Fin n,
        k ⟨r * q, by omega⟩ ≤ a → a ≤ k ⟨r * q + q - 1, by omega⟩ →
        k ⟨r * q, by omega⟩ ≤ b → b ≤ k ⟨r * q + q - 1, by omega⟩ →
        w a = w b → a = b := by
  classical
  by_cases hall : ∀ r : Fin q, ∃ a b : Fin n,
      k ⟨r.1 * q, by have := r.2; nlinarith⟩ ≤ a ∧ a < b ∧
      b ≤ k ⟨r.1 * q + q - 1, blk_hi_lt hq r.2 hm⟩ ∧ w a = w b
  · left
    choose fa fb hspec using hall
    refine ⟨fa, fb, fun r => (hspec r).2.1, fun r hr => ?_, fun r => (hspec r).2.2.2⟩
    have h1 := (hspec r).2.2.1
    have h2 := (hspec ⟨r.1 + 1, hr⟩).1
    have hlt : k ⟨r.1 * q + q - 1, blk_hi_lt hq r.2 hm⟩ <
        k ⟨(r.1 + 1) * q, by nlinarith⟩ := hk (by
      show r.1 * q + q - 1 < (r.1 + 1) * q
      have : (r.1 + 1) * q = r.1 * q + q := by ring
      omega)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)
  · right
    push Not at hall
    obtain ⟨r, hr_inj⟩ := hall
    have hr_bd : r.1 * q + q ≤ m := by have := r.2; nlinarith
    refine ⟨r.1, hr_bd, fun a b ha1 ha2 hb1 hb2 hweq => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hr_inj a b ha1 hlt hb2 hweq
    · exact hr_inj b a hb1 hgt ha2 hweq.symm

/-- Reversed-order variant of **Pilatte Lemma 12.3** for strictly decreasing `k : Fin m → Fin n`. -/
theorem pilatte_lemma_12_3_anti {α : Type*} {n m q : ℕ} (w : Fin n → α)
    (k : Fin m → Fin n) (hk : StrictAnti k) (hq : 1 ≤ q) (hm : q * q ≤ m) :
    HasSeparatedReps w q ∨
    ∃ (r : ℕ) (hr : r * q + q ≤ m),
      ∀ a b : Fin n,
        k ⟨r * q + q - 1, by omega⟩ ≤ a → a ≤ k ⟨r * q, by omega⟩ →
        k ⟨r * q + q - 1, by omega⟩ ≤ b → b ≤ k ⟨r * q, by omega⟩ →
        w a = w b → a = b := by
  classical
  by_cases hall : ∀ t : Fin q, ∃ a b : Fin n,
      k ⟨t.1 * q + q - 1, blk_hi_lt hq t.2 hm⟩ ≤ a ∧ a < b ∧
      b ≤ k ⟨t.1 * q, by have := t.2; nlinarith⟩ ∧ w a = w b
  · left
    choose fa fb hspec using hall
    refine ⟨fun i => fa ⟨q - 1 - i.1, by omega⟩, fun i => fb ⟨q - 1 - i.1, by omega⟩,
      fun i => (hspec ⟨q - 1 - i.1, by omega⟩).2.1, fun i hi => ?_,
      fun i => (hspec ⟨q - 1 - i.1, by omega⟩).2.2.2⟩
    have h1 := (hspec ⟨q - 1 - i.1, by omega⟩).2.2.1
    have h2 := (hspec ⟨q - 1 - (i.1 + 1), by omega⟩).1
    have hlt : k ⟨(q - 1 - i.1) * q, lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : q - 1 - i.1 < q) (by omega)) hm⟩ <
        k ⟨(q - 1 - (i.1 + 1)) * q + q - 1, blk_hi_lt hq (by omega) hm⟩ :=
      hk (by
        show (q - 1 - (i.1 + 1)) * q + q - 1 < (q - 1 - i.1) * q
        have hq1 : q - 1 - i.1 = (q - 1 - (i.1 + 1)) + 1 := by omega
        have hq2 : ((q - 1 - (i.1 + 1)) + 1) * q = (q - 1 - (i.1 + 1)) * q + q := by ring
        rw [hq1, hq2]; omega)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)
  · right
    push Not at hall
    obtain ⟨t, ht_inj⟩ := hall
    refine ⟨t.1, by have := t.2; nlinarith, fun a b ha1 ha2 hb1 hb2 hweq => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ht_inj a b ha1 hlt hb2 hweq
    · exact ht_inj b a hb1 hgt ha2 hweq.symm

/-! ### 2. Mirsky Chain/Antichain Lemma and Pilatte Lemma 12.9 -/

/-- Elementary Mirsky chain-or-antichain theorem on any finite strict partial order `(S, lt)`:
if `a * b < S.card`, then `S` contains a `lt`-chain of size `a + 1` or a `lt`-antichain of size `> b`. -/
lemma chain_or_antichain {α : Type*} [DecidableEq α]
    (lt : α → α → Prop)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (a b : ℕ) :
    ∀ S : Finset α, a * b < S.card →
      (∃ c : Fin (a + 1) → α, (∀ i, c i ∈ S) ∧ (∀ i j : Fin (a + 1), i < j → lt (c i) (c j))) ∨
      (∃ A : Finset α, A ⊆ S ∧ b < A.card ∧ ∀ x ∈ A, ∀ y ∈ A, ¬ lt x y) := by
  classical
  induction a with
  | zero =>
    intro S hS
    simp only [zero_mul] at hS
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hS
    left
    exact ⟨fun _ => x, fun _ => hx, fun i j hij => by fin_cases i; fin_cases j; simp at hij⟩
  | succ a ih =>
    intro S hS
    let M := S.filter fun x => ∀ y ∈ S, ¬ lt x y
    by_cases hM : b < M.card
    · right
      exact ⟨M, Finset.filter_subset _ _, hM, fun x hx y hy =>
        (Finset.mem_filter.mp hx).2 y (Finset.filter_subset _ _ hy)⟩
    · push Not at hM
      have hsub : M ⊆ S := Finset.filter_subset _ _
      have hcard_sdiff : a * b < (S \ M).card := by
        rw [Finset.card_sdiff_of_subset hsub]
        have : (a + 1) * b = a * b + b := by ring
        omega
      rcases ih (S \ M) hcard_sdiff with ⟨c, hc_mem, hc_lt⟩ | ⟨A, hA_sub, hA_card, hA_anti⟩
      · left
        have hlast_sdiff : c (Fin.last a) ∈ S \ M := hc_mem (Fin.last a)
        have hlast_S : c (Fin.last a) ∈ S := (Finset.mem_sdiff.mp hlast_sdiff).1
        have hlast_notM : c (Fin.last a) ∉ M := (Finset.mem_sdiff.mp hlast_sdiff).2
        simp only [M, Finset.mem_filter, hlast_S, true_and, not_forall, not_not] at hlast_notM
        obtain ⟨z, hz_S, hlt_z⟩ := hlast_notM
        let c' : Fin (a + 2) → α := fun i =>
          if h : i.1 < a + 1 then c ⟨i.1, h⟩ else z
        refine ⟨c', fun i => ?_, fun i j hij => ?_⟩
        · dsimp only [c']; split_ifs with h
          · exact (Finset.mem_sdiff.mp (hc_mem ⟨i.1, h⟩)).1
          · exact hz_S
        · dsimp only [c']
          have hij' : i.1 < j.1 := hij
          have hi : i.1 < a + 1 := by have := j.2; omega
          rw [dite_eq_left hi]
          by_cases hj : j.1 < a + 1
          · rw [dite_eq_left hj]; exact hc_lt ⟨i.1, hi⟩ ⟨j.1, hj⟩ (by exact hij')
          · rw [dite_eq_right hj]
            by_cases hil : i.1 = a
            · have heq : (⟨i.1, hi⟩ : Fin (a + 1)) = Fin.last a := Fin.ext hil
              rw [heq]; exact hlt_z
            · exact htrans _ _ _ (hc_lt ⟨i.1, hi⟩ (Fin.last a) (by show i.1 < a; omega)) hlt_z
      · right
        exact ⟨A, hA_sub.trans Finset.sdiff_subset, hA_card, hA_anti⟩

/-- **Pilatte Lemma 12.9:** Given a finite set `S` of pairs `(a, b) : ℕ × ℕ` with `a < b` and
pairwise disjoint endpoint pairs `{a, b}`, if `r ^ 3 < S.card` then `S` contains `r + 1` pairs in
one of the three canonical configurations (separated, nested-crossing, or nested-concentric). -/
theorem pilatte_lemma_12_9 {r : ℕ} (S : Finset (ℕ × ℕ))
    (hord : ∀ p ∈ S, p.1 < p.2)
    (hdisj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (hcard : r ^ 3 < S.card) :
    (∃ f : Fin (r + 1) → ℕ × ℕ, (∀ i, f i ∈ S) ∧
      ∀ (i : Fin (r + 1)) (hi : i.1 + 1 < r + 1), (f i).2 < (f ⟨i.1 + 1, hi⟩).1) ∨
    (∃ f : Fin (r + 1) → ℕ × ℕ, (∀ i, f i ∈ S) ∧
      StrictMono (fun i => (f i).1) ∧ StrictMono (fun i => (f i).2) ∧
      (f ⟨r, by omega⟩).1 < (f ⟨0, by omega⟩).2) ∨
    (∃ f : Fin (r + 1) → ℕ × ℕ, (∀ i, f i ∈ S) ∧
      StrictMono (fun i => (f i).1) ∧ StrictAnti (fun i => (f i).2) ∧
      (f ⟨r, by omega⟩).1 < (f ⟨r, by omega⟩).2) := by
  classical
  let lt1 : ℕ × ℕ → ℕ × ℕ → Prop := fun p q => p.1 < p.2 ∧ q.1 < q.2 ∧ p.2 < q.1
  have h1_trans : ∀ x y z, lt1 x y → lt1 y z → lt1 x z := fun _ _ _ h1 h2 =>
    ⟨h1.1, h2.2.1, lt_trans h1.2.2 (lt_trans h2.1 h2.2.2)⟩
  have hcard1 : r * (r * r) < S.card := by
    have : r * (r * r) = r ^ 3 := by ring
    omega
  rcases chain_or_antichain lt1 h1_trans r (r * r) S hcard1 with ⟨c, hcS, hclt⟩ | ⟨A, hAS, hAcard, hAanti⟩
  · left
    exact ⟨c, hcS, fun i hi => (hclt i ⟨i.1 + 1, hi⟩ (by show i.1 < i.1 + 1; omega)).2.2⟩
  · let lt2 : ℕ × ℕ → ℕ × ℕ → Prop := fun p q => p.1 < q.1 ∧ q.2 < p.2
    have h2_trans : ∀ x y z, lt2 x y → lt2 y z → lt2 x z := fun _ _ _ h1 h2 =>
      ⟨lt_trans h1.1 h2.1, lt_trans h2.2 h1.2⟩
    rcases chain_or_antichain lt2 h2_trans r r A hAcard with ⟨c, hcA, hclt⟩ | ⟨B, hBA, hBcard, hBanti⟩
    · right; right
      refine ⟨c, fun i => hAS (hcA i), fun i j hij => (hclt i j hij).1,
        fun i j hij => (hclt i j hij).2, hord _ (hAS (hcA _))⟩
    · right; left
      have hBS : B ⊆ S := hBA.trans hAS
      have hB_ge : r + 1 ≤ B.card := hBcard
      let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
      let raw : Fin B.card → ℕ × ℕ := fun i => (eB i).1
      let σ : Equiv.Perm (Fin B.card) := Tuple.sort (fun i => (raw i).1)
      let f : Fin (r + 1) → ℕ × ℕ := fun i => raw (σ ⟨i.1, lt_of_lt_of_le i.2 hB_ge⟩)
      have hfB : ∀ i, f i ∈ B := fun i => (eB (σ ⟨i.1, lt_of_lt_of_le i.2 hB_ge⟩)).2
      have hfS : ∀ i, f i ∈ S := fun i => hBS (hfB i)
      have hf_inj : Function.Injective f := fun i j heq => by
        have h1 : eB (σ ⟨i.1, lt_of_lt_of_le i.2 hB_ge⟩) = eB (σ ⟨j.1, lt_of_lt_of_le j.2 hB_ge⟩) :=
          Subtype.ext heq
        have h2 := σ.injective (eB.injective h1)
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      have h1_mono : StrictMono (fun i => (f i).1) := by
        intro i j hij
        have hle : (f i).1 ≤ (f j).1 :=
          Tuple.monotone_sort (fun k => (raw k).1)
            (show (⟨i.1, lt_of_lt_of_le i.2 hB_ge⟩ : Fin B.card) ≤ ⟨j.1, lt_of_lt_of_le j.2 hB_ge⟩ from hij.le)
        have hne : (f i).1 ≠ (f j).1 := (hdisj _ (hfS i) _ (hfS j) (fun h => hij.ne (hf_inj h))).1
        exact lt_of_le_of_ne hle hne
      have h2_mono : StrictMono (fun i => (f i).2) := by
        intro i j hij
        have h1lt := h1_mono hij
        have hnotlt2 : ¬ lt2 (f i) (f j) := hBanti _ (hfB i) _ (hfB j)
        have hne : (f i).2 ≠ (f j).2 := (hdisj _ (hfS i) _ (hfS j) (fun h => hij.ne (hf_inj h))).2.2.2
        have hge : (f i).2 ≤ (f j).2 := by
          by_contra hgt; push Not at hgt; exact hnotlt2 ⟨h1lt, hgt⟩
        exact lt_of_le_of_ne hge hne
      have hcross : (f ⟨r, by omega⟩).1 < (f ⟨0, by omega⟩).2 := by
        have hnotlt1 : ¬ lt1 (f ⟨0, by omega⟩) (f ⟨r, by omega⟩) :=
          hAanti _ (hBA (hfB _)) _ (hBA (hfB _))
        have hle : (f ⟨r, by omega⟩).1 ≤ (f ⟨0, by omega⟩).2 := by
          by_contra hgt; push Not at hgt
          exact hnotlt1 ⟨hord _ (hfS _), hord _ (hfS _), hgt⟩
        by_cases hr0 : r = 0
        · subst hr0; exact hord _ (hfS _)
        · have hne : (f ⟨0, by omega⟩).2 ≠ (f ⟨r, by omega⟩).1 :=
            (hdisj _ (hfS _) _ (hfS _) (fun h => by
              have := congrArg Fin.val (hf_inj h); dsimp at this; omega)).2.2.1
          exact lt_of_le_of_ne hle hne.symm
      exact ⟨f, hfS, h1_mono, h2_mono, hcross⟩

/-! ### 3. Distinct Letter-Set Segments (Lemmas 12.4 & 12.6) -/

/-- Set of letters appearing in `w` on the closed discrete index interval `[a, b]`. -/
def segImg {α : Type*} [DecidableEq α] {n : ℕ} (w : Fin n → α) (a b : Fin n) : Finset α :=
  (Finset.univ.filter fun i : Fin n => a ≤ i ∧ i ≤ b).image w

/-- **Pilatte Lemma 12.4 (index form):** Given two injective subsegments `w₁[a₁..b₁]` and `w₂[a₂..b₂]`
sharing endpoints `w₁ a₁ = w₂ a₂`, `w₁ b₁ = w₂ b₂`, and an interior letter `w₁ i₁ = w₂ i₂` whose
neighbours in `w₁` and `w₂` differ, there exist `c₁ ∈ (a₁, b₁]`, `c₂ ∈ (a₂, b₂]` with
`w₁ c₁ = w₂ c₂` and `segImg w₁ a₁ c₁ ≠ segImg w₂ a₂ c₂`. -/
theorem pilatte_lemma_12_4 {α : Type*} [DecidableEq α] {n₁ n₂ : ℕ}
    (w₁ : Fin n₁ → α) (w₂ : Fin n₂ → α)
    {a₁ b₁ i₁ : Fin n₁} {a₂ b₂ i₂ : Fin n₂}
    (ha₁ : a₁ < i₁) (hb₁ : i₁ < b₁) (ha₂ : a₂ < i₂) (hb₂ : i₂ < b₂)
    (hinj₁ : ∀ x y : Fin n₁, a₁ ≤ x → x ≤ b₁ → a₁ ≤ y → y ≤ b₁ → w₁ x = w₁ y → x = y)
    (hinj₂ : ∀ x y : Fin n₂, a₂ ≤ x → x ≤ b₂ → a₂ ≤ y → y ≤ b₂ → w₂ x = w₂ y → x = y)
    (hA : w₁ a₁ = w₂ a₂) (hB : w₁ i₁ = w₂ i₂) (hC : w₁ b₁ = w₂ b₂)
    (hvar : wordNeigh w₁ i₁ ≠ wordNeigh w₂ i₂) :
    ∃ (c₁ : Fin n₁) (c₂ : Fin n₂),
      a₁ < c₁ ∧ c₁ ≤ b₁ ∧ a₂ < c₂ ∧ c₂ ≤ b₂ ∧ w₁ c₁ = w₂ c₂ ∧
      segImg w₁ a₁ c₁ ≠ segImg w₂ a₂ c₂ := by
  by_cases hdiff : segImg w₁ a₁ b₁ ≠ segImg w₂ a₂ b₂
  · exact ⟨b₁, b₂, lt_trans ha₁ hb₁, le_rfl, lt_trans ha₂ hb₂, le_rfl, hC, hdiff⟩
  · push Not at hdiff
    have hcard₁ : (segImg w₁ a₁ b₁).card = b₁.1 - a₁.1 + 1 := by
      unfold segImg
      rw [Finset.card_image_of_injOn (fun x hx y hy hxy =>
        hinj₁ x y (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2
          (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2 hxy)]
      have hbij : (Finset.univ.filter fun i : Fin n₁ => a₁ ≤ i ∧ i ≤ b₁).card =
          (Finset.Icc a₁.1 b₁.1).card := by
        refine Finset.card_nbij Fin.val (fun i hi => by
          have := (Finset.mem_filter.mp hi).2; exact Finset.mem_Icc.mpr ⟨this.1, this.2⟩)
          (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_)
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
        exact ⟨⟨k, lt_of_le_of_lt h2 b₁.2⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩), rfl⟩
      rw [hbij, Nat.card_Icc]; have : a₁.1 < b₁.1 := lt_trans ha₁ hb₁; omega
    have hcard₂ : (segImg w₂ a₂ b₂).card = b₂.1 - a₂.1 + 1 := by
      unfold segImg
      rw [Finset.card_image_of_injOn (fun x hx y hy hxy =>
        hinj₂ x y (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2
          (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2 hxy)]
      have hbij : (Finset.univ.filter fun i : Fin n₂ => a₂ ≤ i ∧ i ≤ b₂).card =
          (Finset.Icc a₂.1 b₂.1).card := by
        refine Finset.card_nbij Fin.val (fun i hi => by
          have := (Finset.mem_filter.mp hi).2; exact Finset.mem_Icc.mpr ⟨this.1, this.2⟩)
          (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_)
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
        exact ⟨⟨k, lt_of_le_of_lt h2 b₂.2⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩), rfl⟩
      rw [hbij, Nat.card_Icc]; have : a₂.1 < b₂.1 := lt_trans ha₂ hb₂; omega
    have hlen : b₁.1 - a₁.1 = b₂.1 - a₂.1 := by
      have := congrArg Finset.card hdiff; rw [hcard₁, hcard₂] at this; omega
    set L := b₁.1 - a₁.1
    let D := (Finset.range (L + 1)).filter fun d =>
      ∃ (h1 : a₁.1 + d < n₁) (h2 : a₂.1 + d < n₂), w₁ ⟨a₁.1 + d, h1⟩ ≠ w₂ ⟨a₂.1 + d, h2⟩
    have hDne : D.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall_eq : ∀ d ≤ L, ∀ (h1 : a₁.1 + d < n₁) (h2 : a₂.1 + d < n₂),
          w₁ ⟨a₁.1 + d, h1⟩ = w₂ ⟨a₂.1 + d, h2⟩ := by
        intro d hd h1 h2
        by_contra hne
        have hmem : d ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1, h2, hne⟩
        rw [hempty] at hmem; exact Finset.notMem_empty d hmem
      have hia₁ : a₁.1 < i₁.1 := ha₁
      have hib₁ : i₁.1 < b₁.1 := hb₁
      have hia₂ : a₂.1 < i₂.1 := ha₂
      have hib₂ : i₂.1 < b₂.1 := hb₂
      have hdi1_le : i₁.1 - a₁.1 ≤ L := by omega
      have h2eq : w₂ ⟨a₂.1 + (i₁.1 - a₁.1), by have := b₂.2; omega⟩ = w₂ i₂ := by
        have h1 := hall_eq (i₁.1 - a₁.1) hdi1_le (by have := i₁.2; omega) (by have := b₂.2; omega)
        have hi1_eq : (⟨a₁.1 + (i₁.1 - a₁.1), by have := i₁.2; omega⟩ : Fin n₁) = i₁ := Fin.ext (by dsimp; omega)
        rw [hi1_eq, hB] at h1; exact h1.symm
      have hoff_eq : a₂.1 + (i₁.1 - a₁.1) = i₂.1 := by
        have := hinj₂ ⟨a₂.1 + (i₁.1 - a₁.1), by have := b₂.2; omega⟩ i₂
          (by show a₂.1 ≤ a₂.1 + (i₁.1 - a₁.1); omega)
          (by show a₂.1 + (i₁.1 - a₁.1) ≤ b₂.1; omega) hia₂.le hib₂.le h2eq
        exact congrArg Fin.val this
      apply hvar
      have hwn : ∀ {n : ℕ} (w : Fin n → α) (a i b : Fin n) (_ : a < i) (hib : i < b),
          wordNeigh w i = {w ⟨i.1 - 1, by have := i.2; omega⟩, w ⟨i.1 + 1, lt_of_le_of_lt hib b.2⟩} := by
        intro n w a i b hai hib
        have h1 : a.1 < i.1 := hai; have h2 : i.1 < b.1 := hib
        ext x; simp only [wordNeigh, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨j, hj1 | hj2, rfl⟩
          · left; congr 1; exact Fin.ext (by dsimp; omega)
          · right; congr 1; exact Fin.ext (by dsimp; omega)
        · rintro (rfl | rfl)
          · exact ⟨⟨i.1 - 1, by have := i.2; omega⟩, Or.inl (by dsimp; omega), rfl⟩
          · exact ⟨⟨i.1 + 1, lt_of_le_of_lt hib b.2⟩, Or.inr rfl, rfl⟩
      rw [hwn w₁ a₁ i₁ b₁ ha₁ hb₁, hwn w₂ a₂ i₂ b₂ ha₂ hb₂]
      have hL1 : w₁ ⟨i₁.1 - 1, by have := i₁.2; omega⟩ = w₂ ⟨i₂.1 - 1, by have := i₂.2; omega⟩ := by
        have h := hall_eq (i₁.1 - 1 - a₁.1) (by omega) (by have := i₁.2; omega) (by have := i₂.2; omega)
        have e1 : (⟨a₁.1 + (i₁.1 - 1 - a₁.1), by have := i₁.2; omega⟩ : Fin n₁) = ⟨i₁.1 - 1, by have := i₁.2; omega⟩ :=
          Fin.ext (by dsimp; omega)
        have e2 : (⟨a₂.1 + (i₁.1 - 1 - a₁.1), by have := i₂.2; omega⟩ : Fin n₂) = ⟨i₂.1 - 1, by have := i₂.2; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [e1, e2] at h
      have hR1 : w₁ ⟨i₁.1 + 1, by have := b₁.2; omega⟩ = w₂ ⟨i₂.1 + 1, by have := b₂.2; omega⟩ := by
        have h := hall_eq (i₁.1 + 1 - a₁.1) (by omega) (by have := b₁.2; omega) (by have := b₂.2; omega)
        have e1 : (⟨a₁.1 + (i₁.1 + 1 - a₁.1), by have := b₁.2; omega⟩ : Fin n₁) = ⟨i₁.1 + 1, by have := b₁.2; omega⟩ :=
          Fin.ext (by dsimp; omega)
        have e2 : (⟨a₂.1 + (i₁.1 + 1 - a₁.1), by have := b₂.2; omega⟩ : Fin n₂) = ⟨i₂.1 + 1, by have := b₂.2; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [e1, e2] at h
      rw [hL1, hR1]
    set k := D.min' hDne
    have hk_mem := Finset.mem_filter.mp (Finset.min'_mem D hDne)
    have hk_le : k ≤ L := by have := Finset.mem_range.mp hk_mem.1; omega
    obtain ⟨hk1, hk2, hkne⟩ := hk_mem.2
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      have h1 : (⟨a₁.1 + k, hk1⟩ : Fin n₁) = a₁ := Fin.ext (by dsimp; omega)
      have h2 : (⟨a₂.1 + k, hk2⟩ : Fin n₂) = a₂ := Fin.ext (by dsimp; omega)
      rw [h1, h2] at hkne; exact hkne hA
    have hmin : ∀ d < k, ∀ (h1 : a₁.1 + d < n₁) (h2 : a₂.1 + d < n₂),
        w₁ ⟨a₁.1 + d, h1⟩ = w₂ ⟨a₂.1 + d, h2⟩ := by
      intro d hdk h1 h2
      by_contra hne
      have hdD : d ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1, h2, hne⟩
      have := Finset.min'_le D d hdD; omega
    let c₂ : Fin n₂ := ⟨a₂.1 + k, hk2⟩
    have hc₂_mem : w₂ c₂ ∈ segImg w₁ a₁ b₁ := by
      rw [hdiff]; unfold segImg
      exact Finset.mem_image.mpr ⟨c₂, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by show a₂.1 ≤ a₂.1 + k; omega, by show a₂.1 + k ≤ b₂.1; omega⟩, rfl⟩
    obtain ⟨c₁, hc₁_filt, hc₁_eq⟩ := Finset.mem_image.mp hc₂_mem
    obtain ⟨_, ha₁c₁, hc₁b₁⟩ := Finset.mem_filter.mp hc₁_filt
    have hc₁_gt : a₁.1 + k < c₁.1 := by
      by_contra hle; push Not at hle
      have hc1_ge : a₁.1 ≤ c₁.1 := ha₁c₁
      by_cases heqk : c₁.1 = a₁.1 + k
      · have hceq : c₁ = ⟨a₁.1 + k, hk1⟩ := Fin.ext heqk
        rw [hceq] at hc₁_eq; exact hkne hc₁_eq
      · have hd_lt : c₁.1 - a₁.1 < k := by omega
        have heq := hmin (c₁.1 - a₁.1) hd_lt (by have := c₁.2; omega) (by have := c₂.2; omega)
        have h1 : (⟨a₁.1 + (c₁.1 - a₁.1), by have := c₁.2; omega⟩ : Fin n₁) = c₁ := Fin.ext (by dsimp; omega)
        rw [h1, hc₁_eq] at heq
        have h2 := hinj₂ ⟨a₂.1 + (c₁.1 - a₁.1), by have := c₂.2; omega⟩ c₂
          (by show a₂.1 ≤ a₂.1 + (c₁.1 - a₁.1); omega)
          (by show a₂.1 + (c₁.1 - a₁.1) ≤ b₂.1; omega)
          (by show a₂.1 ≤ a₂.1 + k; omega) (by show a₂.1 + k ≤ b₂.1; omega) heq.symm
        have hv := congrArg Fin.val h2; dsimp [c₂] at hv; omega
    refine ⟨c₁, c₂, by show a₁.1 < c₁.1; omega, hc₁b₁, by show a₂.1 < a₂.1 + k; omega,
      by show a₂.1 + k ≤ b₂.1; omega, hc₁_eq, ?_⟩
    intro hseg_eq
    have hX_in1 : w₁ ⟨a₁.1 + k, hk1⟩ ∈ segImg w₁ a₁ c₁ :=
      Finset.mem_image.mpr ⟨⟨a₁.1 + k, hk1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by show a₁.1 ≤ a₁.1 + k; omega, by show a₁.1 + k ≤ c₁.1; omega⟩, rfl⟩
    rw [hseg_eq] at hX_in1
    obtain ⟨u, hu_filt, hu_eq⟩ := Finset.mem_image.mp hX_in1
    obtain ⟨_, ha₂u, huc₂⟩ := Finset.mem_filter.mp hu_filt
    have hua : a₂.1 ≤ u.1 := ha₂u
    have hub : u.1 ≤ a₂.1 + k := huc₂
    by_cases huk : u.1 = a₂.1 + k
    · have hueq : u = c₂ := Fin.ext huk
      rw [hueq] at hu_eq; exact hkne hu_eq.symm
    · have hd_lt : u.1 - a₂.1 < k := by omega
      have heq := hmin (u.1 - a₂.1) hd_lt (by have := c₁.2; omega) (by have := u.2; omega)
      have h2 : (⟨a₂.1 + (u.1 - a₂.1), by have := u.2; omega⟩ : Fin n₂) = u := Fin.ext (by dsimp; omega)
      rw [h2, hu_eq] at heq
      have h1 := hinj₁ ⟨a₁.1 + (u.1 - a₂.1), by have := c₁.2; omega⟩ ⟨a₁.1 + k, hk1⟩
        (by show a₁.1 ≤ a₁.1 + (u.1 - a₂.1); omega) (by show a₁.1 + (u.1 - a₂.1) ≤ b₁.1; have : c₁.1 ≤ b₁.1 := hc₁b₁; omega)
        (by show a₁.1 ≤ a₁.1 + k; omega) (by show a₁.1 + k ≤ b₁.1; have : c₁.1 ≤ b₁.1 := hc₁b₁; omega) heq
      have hv := congrArg Fin.val h1; dsimp at hv; omega

/-- **Pilatte Lemma 12.6 (index form):** From `2*m + 1` shared letters with variable neighbours at
all interior positions, construct `m + 1` shared anchor positions `q₁, q₂` whose consecutive segments
have distinct letter sets. -/
theorem pilatte_lemma_12_6 {α : Type*} [DecidableEq α] {n₁ n₂ m : ℕ}
    (w₁ : Fin n₁ → α) (w₂ : Fin n₂ → α)
    (p₁ : Fin (2 * m + 1) → Fin n₁) (p₂ : Fin (2 * m + 1) → Fin n₂)
    (hp₁ : StrictMono p₁) (hp₂ : StrictMono p₂)
    (hinj₁ : ∀ x y : Fin n₁, p₁ 0 ≤ x → x ≤ p₁ (Fin.last (2 * m)) →
      p₁ 0 ≤ y → y ≤ p₁ (Fin.last (2 * m)) → w₁ x = w₁ y → x = y)
    (hinj₂ : ∀ x y : Fin n₂, p₂ 0 ≤ x → x ≤ p₂ (Fin.last (2 * m)) →
      p₂ 0 ≤ y → y ≤ p₂ (Fin.last (2 * m)) → w₂ x = w₂ y → x = y)
    (hmatch : ∀ k : Fin (2 * m + 1), w₁ (p₁ k) = w₂ (p₂ k))
    (hvar : ∀ k : Fin (2 * m + 1), 0 < k.1 → k.1 < 2 * m → wordNeigh w₁ (p₁ k) ≠ wordNeigh w₂ (p₂ k)) :
    ∃ (q₁ : Fin (m + 1) → Fin n₁) (q₂ : Fin (m + 1) → Fin n₂),
      q₁ 0 = p₁ 0 ∧ q₂ 0 = p₂ 0 ∧
      q₁ (Fin.last m) ≤ p₁ (Fin.last (2 * m)) ∧ q₂ (Fin.last m) ≤ p₂ (Fin.last (2 * m)) ∧
      StrictMono q₁ ∧ StrictMono q₂ ∧
      (∀ j : Fin (m + 1), w₁ (q₁ j) = w₂ (q₂ j)) ∧
      (∀ j : Fin m, segImg w₁ (q₁ j.castSucc) (q₁ j.succ) ≠ segImg w₂ (q₂ j.castSucc) (q₂ j.succ)) := by
  have hind : ∀ r (hr : r ≤ m),
      ∃ (q₁ : Fin (r + 1) → Fin n₁) (q₂ : Fin (r + 1) → Fin n₂),
        q₁ 0 = p₁ 0 ∧ q₂ 0 = p₂ 0 ∧
        q₁ (Fin.last r) ≤ p₁ ⟨2 * r, by omega⟩ ∧ q₂ (Fin.last r) ≤ p₂ ⟨2 * r, by omega⟩ ∧
        StrictMono q₁ ∧ StrictMono q₂ ∧
        (∀ j : Fin (r + 1), w₁ (q₁ j) = w₂ (q₂ j)) ∧
        (∀ j : Fin r, segImg w₁ (q₁ j.castSucc) (q₁ j.succ) ≠ segImg w₂ (q₂ j.castSucc) (q₂ j.succ)) := by
    intro r; induction r with
    | zero =>
      intro _
      refine ⟨fun _ => p₁ 0, fun _ => p₂ 0, rfl, rfl, le_rfl, le_rfl,
        fun i j hij => by fin_cases i; fin_cases j; simp at hij,
        fun i j hij => by fin_cases i; fin_cases j; simp at hij,
        fun _ => hmatch 0, fun j => Fin.elim0 j⟩
    | succ r ih =>
      intro hr
      obtain ⟨q₁, q₂, h01, h02, hlast1, hlast2, hm1, hm2, hwm, hseg⟩ := ih (by omega)
      have ha₁ : q₁ (Fin.last r) < p₁ ⟨2 * r + 1, by omega⟩ :=
        lt_of_le_of_lt hlast1 (hp₁ (by show 2 * r < 2 * r + 1; omega))
      have hb₁ : p₁ ⟨2 * r + 1, by omega⟩ < p₁ ⟨2 * r + 2, by omega⟩ :=
        hp₁ (by show 2 * r + 1 < 2 * r + 2; omega)
      have ha₂ : q₂ (Fin.last r) < p₂ ⟨2 * r + 1, by omega⟩ :=
        lt_of_le_of_lt hlast2 (hp₂ (by show 2 * r < 2 * r + 1; omega))
      have hb₂ : p₂ ⟨2 * r + 1, by omega⟩ < p₂ ⟨2 * r + 2, by omega⟩ :=
        hp₂ (by show 2 * r + 1 < 2 * r + 2; omega)
      have hq1_ge0 : p₁ 0 ≤ q₁ (Fin.last r) := by rw [← h01]; exact hm1.monotone (Fin.zero_le _)
      have hq2_ge0 : p₂ 0 ≤ q₂ (Fin.last r) := by rw [← h02]; exact hm2.monotone (Fin.zero_le _)
      have hp1_le : p₁ ⟨2 * r + 2, by omega⟩ ≤ p₁ (Fin.last (2 * m)) :=
        hp₁.monotone (by show 2 * r + 2 ≤ 2 * m; omega)
      have hp2_le : p₂ ⟨2 * r + 2, by omega⟩ ≤ p₂ (Fin.last (2 * m)) :=
        hp₂.monotone (by show 2 * r + 2 ≤ 2 * m; omega)
      obtain ⟨c₁, c₂, hc1a, hc1b, hc2a, hc2b, hwc, hsc⟩ := pilatte_lemma_12_4 w₁ w₂ ha₁ hb₁ ha₂ hb₂
        (fun x y hx1 hx2 hy1 hy2 => hinj₁ x y (le_trans hq1_ge0 hx1) (le_trans hx2 hp1_le)
          (le_trans hq1_ge0 hy1) (le_trans hy2 hp1_le))
        (fun x y hx1 hx2 hy1 hy2 => hinj₂ x y (le_trans hq2_ge0 hx1) (le_trans hx2 hp2_le)
          (le_trans hq2_ge0 hy1) (le_trans hy2 hp2_le))
        (hwm (Fin.last r)) (hmatch ⟨2 * r + 1, by omega⟩) (hmatch ⟨2 * r + 2, by omega⟩)
        (hvar ⟨2 * r + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
      let q₁' : Fin (r + 2) → Fin n₁ := fun j => if h : j.1 < r + 1 then q₁ ⟨j.1, h⟩ else c₁
      let q₂' : Fin (r + 2) → Fin n₂ := fun j => if h : j.1 < r + 1 then q₂ ⟨j.1, h⟩ else c₂
      refine ⟨q₁', q₂', by simp [q₁', h01], by simp [q₂', h02],
        by simp only [q₁', Fin.val_last, lt_self_iff_false, ↓reduceDIte]; exact hc1b,
        by simp only [q₂', Fin.val_last, lt_self_iff_false, ↓reduceDIte]; exact hc2b,
        fun i j hij => ?_, fun i j hij => ?_, fun j => ?_, fun j => ?_⟩
      · dsimp only [q₁']
        have hij' : i.1 < j.1 := hij
        have hi : i.1 < r + 1 := by have := j.2; omega
        rw [dite_eq_left hi]
        by_cases hj : j.1 < r + 1
        · rw [dite_eq_left hj]; exact hm1 (by exact hij')
        · rw [dite_eq_right hj]; exact lt_of_le_of_lt (hm1.monotone (show (⟨i.1, hi⟩ : Fin (r + 1)) ≤ Fin.last r by
            show i.1 ≤ r; omega)) hc1a
      · dsimp only [q₂']
        have hij' : i.1 < j.1 := hij
        have hi : i.1 < r + 1 := by have := j.2; omega
        rw [dite_eq_left hi]
        by_cases hj : j.1 < r + 1
        · rw [dite_eq_left hj]; exact hm2 (by exact hij')
        · rw [dite_eq_right hj]; exact lt_of_le_of_lt (hm2.monotone (show (⟨i.1, hi⟩ : Fin (r + 1)) ≤ Fin.last r by
            show i.1 ≤ r; omega)) hc2a
      · dsimp only [q₁', q₂']; split_ifs with h
        · exact hwm ⟨j.1, h⟩
        · exact hwc
      · dsimp only [q₁', q₂']
        have hj1 : j.castSucc.1 < r + 1 := j.2
        rw [dite_eq_left hj1, dite_eq_left hj1]
        by_cases hj2 : j.succ.1 < r + 1
        · rw [dite_eq_left hj2, dite_eq_left hj2]
          have hlt : j.1 < r := by simp at hj2; omega
          exact hseg ⟨j.1, hlt⟩
        · rw [dite_eq_right hj2, dite_eq_right hj2]
          have hjeq : (⟨j.castSucc.1, hj1⟩ : Fin (r + 1)) = Fin.last r := by
            apply Fin.ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hj2 ⊢
            have := j.2; omega
          rw [hjeq]; exact hsc
  exact hind m le_rfl

/-- Concrete non-vacuity witness for `HasSeparatedReps` and `pilatte_lemma_12_9`. -/
example :
    HasSeparatedReps (![0, 1, 0, 1, 0, 1] : Fin 6 → ℕ) 2 ∧
    let S : Finset (ℕ × ℕ) := {(0, 1), (2, 3)}
    (∃ f : Fin 2 → ℕ × ℕ, (∀ i, f i ∈ S) ∧
      ∀ (i : Fin 2) (hi : i.1 + 1 < 2), (f i).2 < (f ⟨i.1 + 1, hi⟩).1) ∨
    (∃ f : Fin 2 → ℕ × ℕ, (∀ i, f i ∈ S) ∧
      StrictMono (fun i => (f i).1) ∧ StrictMono (fun i => (f i).2) ∧
      (f ⟨1, by omega⟩).1 < (f ⟨0, by omega⟩).2) ∨
    (∃ f : Fin 2 → ℕ × ℕ, (∀ i, f i ∈ S) ∧
      StrictMono (fun i => (f i).1) ∧ StrictAnti (fun i => (f i).2) ∧
      (f ⟨1, by omega⟩).1 < (f ⟨1, by omega⟩).2) := by
  refine ⟨⟨![0, 3], ![2, 5], fun i => by fin_cases i <;> decide,
      fun i hi => by fin_cases i; exact (by decide : (2 : Fin 6) < 3); exact False.elim (by simp at hi),
      fun i => by fin_cases i <;> decide⟩,
    pilatte_lemma_12_9 (r := 1) {(0, 1), (2, 3)} (by decide) (by decide) (by decide)⟩

end

end BallotBessel.PilatteTrace
