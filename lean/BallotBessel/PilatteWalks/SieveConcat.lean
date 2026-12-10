/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.ConcatSeqs
import BallotBessel.PilatteWalks.TriangularSystems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sieve Concatenation (`sieveConcat`) and Block Interval Lifting

Shared concatenation infrastructure for Pilatte Lemma 13.6 (`SieveTriangular`) and
Pilatte Lemma 9.4(4) (`SieveRemainder`):
- `sieveBlkLen`, `sieveConcatLen`, `sieveBlkSeq`, `sieveConcat`:
  `v = d ++ d^[0] ++ ... ++ d^[T-1] ++ (-d^[0]) ++ ... ++ (-d^[T-1])`,
- `sieveConcatLen_eq`, `sieveConcat_mem`, `dStarSet_sieveConcat`,
- `zeroIdx`, `posIdx`, `negIdx`, `sieveConcat_zeroIdx`, `sieveConcat_posIdx`, `sieveConcat_negIdx`,
- `isUnionOfIntervals_add`, `liftZeroSet`, `liftPosSet`, `liftNegSet`, their interval-union,
  disjointness, and sum/filtered-sum identities.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-- Block lengths `(2*K, ℓ 0, ..., ℓ (T-1), ℓ 0, ..., ℓ (T-1))` for `sieveConcat`. -/
def sieveBlkLen (K : ℕ) {T : ℕ} (ℓ : Fin T → ℕ) : Fin (1 + 2 * T) → ℕ := fun b =>
  if h0 : b.1 = 0 then 2 * K
  else if h1 : b.1 < 1 + T then ℓ ⟨b.1 - 1, by omega⟩
  else ℓ ⟨b.1 - 1 - T, by have := b.2; omega⟩

/-- Total length of `sieveConcat`: equals `2 * K + 2 * ∑ t, ℓ t`. -/
abbrev sieveConcatLen (K : ℕ) {T : ℕ} (ℓ : Fin T → ℕ) : ℕ :=
  ∑ b : Fin (1 + 2 * T), sieveBlkLen K ℓ b

/-- Block sequences `(d, dseq 0, ..., dseq (T-1), -dseq 0, ..., -dseq (T-1))`. -/
def sieveBlkSeq {K T : ℕ} (d : Fin (2 * K) → ℤ) (ℓ : Fin T → ℕ)
    (dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ) :
    ∀ b : Fin (1 + 2 * T), Fin (sieveBlkLen K ℓ b) → ℤ := fun b i =>
  if h0 : b.1 = 0 then
    d ⟨i.1, by have hi := i.2; simp only [sieveBlkLen, dite_eq_left h0] at hi; exact hi⟩
  else if h1 : b.1 < 1 + T then
    dseq ⟨b.1 - 1, by omega⟩
      ⟨i.1, by have hi := i.2; simp only [sieveBlkLen, dite_eq_right h0, dite_eq_left h1] at hi; exact hi⟩
  else
    -dseq ⟨b.1 - 1 - T, by have := b.2; omega⟩
      ⟨i.1, by have hi := i.2; simp only [sieveBlkLen, dite_eq_right h0, dite_eq_right h1] at hi; exact hi⟩

/-- Concatenation `v = d ++ d^[0] ++ ... ++ d^[T-1] ++ (-d^[0]) ++ ... ++ (-d^[T-1])`. -/
def sieveConcat {K T : ℕ} (d : Fin (2 * K) → ℤ) (ℓ : Fin T → ℕ)
    (dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ) : Fin (sieveConcatLen K ℓ) → ℤ :=
  concatFinSeqs (sieveBlkLen K ℓ) (sieveBlkSeq d ℓ dseq)

def blkZero (T : ℕ) : Fin (1 + 2 * T) := ⟨0, by omega⟩
def blkPos {T : ℕ} (t : Fin T) : Fin (1 + 2 * T) := ⟨1 + t.1, by have := t.2; omega⟩
def blkNeg {T : ℕ} (t : Fin T) : Fin (1 + 2 * T) := ⟨1 + T + t.1, by have := t.2; omega⟩

lemma sieveBlkLen_zero (K : ℕ) {T : ℕ} (ℓ : Fin T → ℕ) :
    sieveBlkLen K ℓ (blkZero T) = 2 * K := by simp [sieveBlkLen, blkZero]

lemma sieveBlkLen_pos (K : ℕ) {T : ℕ} (ℓ : Fin T → ℕ) (t : Fin T) :
    sieveBlkLen K ℓ (blkPos t) = ℓ t := by
  unfold sieveBlkLen blkPos; dsimp only
  rw [dite_eq_right (by omega), dite_eq_left (by have := t.2; omega)]
  congr 1; exact Fin.ext (by dsimp; omega)

lemma sieveBlkLen_neg (K : ℕ) {T : ℕ} (ℓ : Fin T → ℕ) (t : Fin T) :
    sieveBlkLen K ℓ (blkNeg t) = ℓ t := by
  unfold sieveBlkLen blkNeg; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  congr 1; exact Fin.ext (by dsimp; omega)

lemma sieveConcatLen_eq (K : ℕ) {T : ℕ} (ℓ : Fin T → ℕ) :
    sieveConcatLen K ℓ = 2 * K + 2 * ∑ t : Fin T, ℓ t := by
  unfold sieveConcatLen
  have hpart : (Finset.univ : Finset (Fin (1 + 2 * T))) =
      {blkZero T} ∪ ((Finset.univ : Finset (Fin T)).image blkPos ∪ (Finset.univ : Finset (Fin T)).image blkNeg) := by
    ext b; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      true_and, true_iff, blkZero, blkPos, blkNeg, Fin.ext_iff]
    by_cases h0 : b.1 = 0
    · exact Or.inl h0
    · by_cases h1 : b.1 < 1 + T
      · exact Or.inr (Or.inl ⟨⟨b.1 - 1, by omega⟩, by dsimp; omega⟩)
      · exact Or.inr (Or.inr ⟨⟨b.1 - 1 - T, by have := b.2; omega⟩, by dsimp; omega⟩)
  have hd1 : Disjoint ({blkZero T} : Finset (Fin (1 + 2 * T)))
      ((Finset.univ : Finset (Fin T)).image blkPos ∪ (Finset.univ : Finset (Fin T)).image blkNeg) := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    rw [Finset.mem_singleton.mp hb1] at hb2
    rcases Finset.mem_union.mp hb2 with h | h <;>
      (obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; have := congrArg Fin.val ht; dsimp [blkZero, blkPos, blkNeg] at this; omega)
  have hd2 : Disjoint ((Finset.univ : Finset (Fin T)).image blkPos) ((Finset.univ : Finset (Fin T)).image blkNeg) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨t₂, _, ht⟩ := Finset.mem_image.mp h2
    have := congrArg Fin.val ht; dsimp [blkPos, blkNeg] at this; have := t₁.2; omega
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  have hpos_inj : Set.InjOn (blkPos (T := T)) ((Finset.univ : Finset (Fin T)) : Set (Fin T)) := fun a _ b _ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [blkPos] at this; omega)
  have hneg_inj : Set.InjOn (blkNeg (T := T)) ((Finset.univ : Finset (Fin T)) : Set (Fin T)) := fun a _ b _ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [blkNeg] at this; omega)
  rw [Finset.sum_image hpos_inj, Finset.sum_image hneg_inj, sieveBlkLen_zero,
    Finset.sum_congr rfl fun t _ => sieveBlkLen_pos K ℓ t,
    Finset.sum_congr rfl fun t _ => sieveBlkLen_neg K ℓ t]; ring

lemma sieveConcat_mem {J' K T : ℕ} {P : Fin J' → Finset ℕ}
    {d : Fin (2 * K) → ℤ} (hd : ∀ i, d i ∈ signedPrimeProducts P)
    {ℓ : Fin T → ℕ} {dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ}
    (hdseq : ∀ t i, dseq t i ∈ signedPrimeProducts P) (i : Fin (sieveConcatLen K ℓ)) :
    sieveConcat d ℓ dseq i ∈ signedPrimeProducts P := by
  apply concatFinSeqs_mem; intro b k; unfold sieveBlkSeq
  by_cases h0 : b.1 = 0
  · rw [dite_eq_left h0]; exact hd _
  · rw [dite_eq_right h0]
    by_cases h1 : b.1 < 1 + T
    · rw [dite_eq_left h1]; exact hdseq _ _
    · rw [dite_eq_right h1]; exact neg_mem_signedPrimeProducts (hdseq _ _)

lemma dStarSet_sieveConcat {J' K T : ℕ} (P : Fin J' → Finset ℕ)
    (d : Fin (2 * K) → ℤ) (ℓ : Fin T → ℕ) (dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ) :
    dStarSet P (sieveConcat d ℓ dseq) =
      dStarSet P d ∪ Finset.univ.biUnion fun t => dStarSet P (dseq t) := by
  unfold sieveConcat; rw [dStarSet_concatFinSeqs]
  ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨b, hb⟩; obtain ⟨⟨k, j⟩, _, rfl⟩ := Finset.mem_image.mp hb
    unfold sieveBlkSeq
    by_cases h0 : b.1 = 0
    · rw [dite_eq_left h0]; left; exact dPrime_mem_dStarSet P d _ j
    · rw [dite_eq_right h0]
      by_cases h1 : b.1 < 1 + T
      · rw [dite_eq_left h1]; right; exact ⟨⟨b.1 - 1, by omega⟩, dPrime_mem_dStarSet P _ _ j⟩
      · rw [dite_eq_right h1, dPrime_neg]; right; exact ⟨⟨b.1 - 1 - T, by have := b.2; omega⟩, dPrime_mem_dStarSet P _ _ j⟩
  · rintro (hp | ⟨t, hpt⟩)
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨blkZero T, Finset.mem_image.mpr ⟨(⟨i.1, by rw [sieveBlkLen_zero]; exact i.2⟩, j), Finset.mem_univ _, ?_⟩⟩
      simp [sieveBlkSeq, blkZero]
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hpt
      refine ⟨blkPos t, Finset.mem_image.mpr ⟨(⟨i.1, by rw [sieveBlkLen_pos]; exact i.2⟩, j), Finset.mem_univ _, ?_⟩⟩
      unfold sieveBlkSeq
      rw [dite_eq_right (show (blkPos t).1 ≠ 0 by simp [blkPos]),
          dite_eq_left (show (blkPos t).1 < 1 + T by simp [blkPos])]
      have hteq : (⟨(blkPos t).1 - 1, by simp [blkPos]⟩ : Fin T) = t := Fin.ext (by simp [blkPos])
      have haux : ∀ (s : Fin T) (h : s = t) (k : Fin (ℓ s)), k.1 = i.1 → dseq s k = dseq t i := by
        intro s h k hk; subst h; congr 1; exact Fin.ext hk
      rw [haux _ hteq _ rfl]

/-- Index embeddings into `Fin (sieveConcatLen K ℓ)` for the `0`, `+t`, and `-t` blocks. -/
def zeroIdx {K T : ℕ} (ℓ : Fin T → ℕ) (i : Fin (2 * K)) : Fin (sieveConcatLen K ℓ) :=
  ⟨lenOffset (sieveBlkLen K ℓ) (blkZero T) + i.1, by
    have h := lenOffset_add_le (sieveBlkLen K ℓ) (blkZero T)
    rw [sieveBlkLen_zero] at h; have := i.2; change _ < ∑ s, sieveBlkLen K ℓ s; omega⟩

def posIdx {K T : ℕ} (ℓ : Fin T → ℕ) (t : Fin T) (i : Fin (ℓ t)) : Fin (sieveConcatLen K ℓ) :=
  ⟨lenOffset (sieveBlkLen K ℓ) (blkPos t) + i.1, by
    have h := lenOffset_add_le (sieveBlkLen K ℓ) (blkPos t)
    rw [sieveBlkLen_pos] at h; have := i.2; change _ < ∑ s, sieveBlkLen K ℓ s; omega⟩

def negIdx {K T : ℕ} (ℓ : Fin T → ℕ) (t : Fin T) (i : Fin (ℓ t)) : Fin (sieveConcatLen K ℓ) :=
  ⟨lenOffset (sieveBlkLen K ℓ) (blkNeg t) + i.1, by
    have h := lenOffset_add_le (sieveBlkLen K ℓ) (blkNeg t)
    rw [sieveBlkLen_neg] at h; have := i.2; change _ < ∑ s, sieveBlkLen K ℓ s; omega⟩

lemma sieveConcat_zeroIdx {K T : ℕ} (d : Fin (2 * K) → ℤ) (ℓ : Fin T → ℕ)
    (dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ) (i : Fin (2 * K)) :
    sieveConcat d ℓ dseq (zeroIdx ℓ i) = d i := by
  have hfl := congrFun (flatSlice_concatFinSeqs (sieveBlkLen K ℓ) (sieveBlkSeq d ℓ dseq) (blkZero T))
    ⟨i.1, by rw [sieveBlkLen_zero]; exact i.2⟩
  dsimp only [flatSlice, sieveBlkSeq] at hfl
  rw [dite_eq_left (show (blkZero T).1 = 0 from rfl)] at hfl; exact hfl

lemma sieveConcat_posIdx {K T : ℕ} (d : Fin (2 * K) → ℤ) (ℓ : Fin T → ℕ)
    (dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ) (t : Fin T) (i : Fin (ℓ t)) :
    sieveConcat d ℓ dseq (posIdx ℓ t i) = dseq t i := by
  have hfl := congrFun (flatSlice_concatFinSeqs (sieveBlkLen K ℓ) (sieveBlkSeq d ℓ dseq) (blkPos t))
    ⟨i.1, by rw [sieveBlkLen_pos]; exact i.2⟩
  dsimp only [flatSlice, sieveBlkSeq] at hfl
  rw [dite_eq_right (show (blkPos t).1 ≠ 0 by simp [blkPos]),
      dite_eq_left (show (blkPos t).1 < 1 + T by simp [blkPos])] at hfl
  have hteq : (⟨(blkPos t).1 - 1, by simp [blkPos]⟩ : Fin T) = t := Fin.ext (by simp [blkPos])
  have haux : ∀ (s : Fin T) (h : s = t) (k : Fin (ℓ s)), k.1 = i.1 → dseq s k = dseq t i := by
    intro s h k hk; subst h; congr 1; exact Fin.ext hk
  exact hfl.trans (haux _ hteq _ rfl)

lemma sieveConcat_negIdx {K T : ℕ} (d : Fin (2 * K) → ℤ) (ℓ : Fin T → ℕ)
    (dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ) (t : Fin T) (i : Fin (ℓ t)) :
    sieveConcat d ℓ dseq (negIdx ℓ t i) = -dseq t i := by
  have hfl := congrFun (flatSlice_concatFinSeqs (sieveBlkLen K ℓ) (sieveBlkSeq d ℓ dseq) (blkNeg t))
    ⟨i.1, by rw [sieveBlkLen_neg]; exact i.2⟩
  dsimp only [flatSlice, sieveBlkSeq] at hfl
  rw [dite_eq_right (show (blkNeg t).1 ≠ 0 by simp [blkNeg]),
      dite_eq_right (show ¬ (blkNeg t).1 < 1 + T by simp [blkNeg])] at hfl
  have hteq : (⟨(blkNeg t).1 - 1 - T, by dsimp [blkNeg]; have := t.2; omega⟩ : Fin T) = t :=
    Fin.ext (by dsimp [blkNeg]; omega)
  have haux : ∀ (s : Fin T) (h : s = t) (k : Fin (ℓ s)), k.1 = i.1 → -dseq s k = -dseq t i := by
    intro s h k hk; subst h; congr 1; congr 1; exact Fin.ext hk
  exact hfl.trans (haux _ hteq _ rfl)

lemma isUnionOfIntervals_add {R m₁ m₂ : ℕ} {I₁ I₂ : Finset (Fin R)}
    (h1 : IsUnionOfIntervals m₁ I₁) (h2 : IsUnionOfIntervals m₂ I₂) :
    IsUnionOfIntervals (m₁ + m₂) (I₁ ∪ I₂) := by
  obtain ⟨ab₁, rfl⟩ := h1
  obtain ⟨ab₂, rfl⟩ := h2
  let ab : Fin (m₁ + m₂) → Fin (R + 1) × Fin (R + 1) := fun r =>
    if h : r.1 < m₁ then ab₁ ⟨r.1, h⟩ else ab₂ ⟨r.1 - m₁, by have := r.2; omega⟩
  refine ⟨ab, ?_⟩
  ext i; simp only [Finset.mem_union, intervalUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · refine ⟨⟨r.1, by have := r.2; omega⟩, ?_⟩; dsimp only [ab]; rw [dite_eq_left r.2]; exact hr
    · refine ⟨⟨m₁ + r.1, by have := r.2; omega⟩, ?_⟩; dsimp only [ab]; rw [dite_eq_right (by omega)]
      have hsub : (⟨m₁ + r.1 - m₁, by have := r.2; omega⟩ : Fin m₂) = r := Fin.ext (by dsimp; omega)
      rw [hsub]; exact hr
  · rintro ⟨r, hr⟩
    by_cases h : r.1 < m₁
    · dsimp only [ab] at hr; rw [dite_eq_left h] at hr; exact Or.inl ⟨⟨r.1, h⟩, hr⟩
    · dsimp only [ab] at hr; rw [dite_eq_right h] at hr; exact Or.inr ⟨⟨r.1 - m₁, by have := r.2; omega⟩, hr⟩

/-- Lift a subset of a block into `Fin (sieveConcatLen K ℓ)`. -/
def liftZeroSet {K T : ℕ} (ℓ : Fin T → ℕ) (I : Finset (Fin (2 * K))) :
    Finset (Fin (sieveConcatLen K ℓ)) := I.image (zeroIdx ℓ)

def liftPosSet {K T : ℕ} (ℓ : Fin T → ℕ) (t : Fin T) (I : Finset (Fin (ℓ t))) :
    Finset (Fin (sieveConcatLen K ℓ)) := I.image (posIdx ℓ t)

def liftNegSet {K T : ℕ} (ℓ : Fin T → ℕ) (t : Fin T) (I : Finset (Fin (ℓ t))) :
    Finset (Fin (sieveConcatLen K ℓ)) := I.image (negIdx ℓ t)

lemma lift_isUnionOfIntervals {R N m : ℕ} {off : ℕ} (f : Fin R → Fin N)
    (hf : ∀ i : Fin R, (f i).1 = off + i.1) (hoff : off + R ≤ N)
    {I : Finset (Fin R)} (hI : IsUnionOfIntervals m I) :
    IsUnionOfIntervals m (I.image f) := by
  obtain ⟨ab, rfl⟩ := hI
  let ab' : Fin m → Fin (N + 1) × Fin (N + 1) := fun r =>
    (⟨off + (ab r).1.1, by have := (ab r).1.2; omega⟩,
     ⟨off + (ab r).2.1, by have := (ab r).2.2; omega⟩)
  refine ⟨ab', ?_⟩
  ext x; simp only [intervalUnion, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
    Fin.ext_iff, ab']
  constructor
  · rintro ⟨i, ⟨r, ha, hb⟩, hx⟩
    rw [← hx, hf i]; exact ⟨r, by omega, by omega⟩
  · rintro ⟨r, ha, hb⟩
    have hlt : x.1 - off < R := by have := (ab r).2.2; omega
    refine ⟨⟨x.1 - off, hlt⟩, ⟨r, by dsimp; omega, by dsimp; omega⟩, ?_⟩
    rw [hf]; dsimp; omega

lemma lift_disjoint_of_blk_lt {K T : ℕ} (ℓ : Fin T → ℕ) {b₁ b₂ : Fin (1 + 2 * T)} (h : b₁ < b₂)
    {S₁ S₂ : Finset (Fin (sieveConcatLen K ℓ))}
    (h1 : ∀ x ∈ S₁, lenOffset (sieveBlkLen K ℓ) b₁ ≤ x.1 ∧ x.1 < lenOffset (sieveBlkLen K ℓ) b₁ + sieveBlkLen K ℓ b₁)
    (h2 : ∀ x ∈ S₂, lenOffset (sieveBlkLen K ℓ) b₂ ≤ x.1 ∧ x.1 < lenOffset (sieveBlkLen K ℓ) b₂ + sieveBlkLen K ℓ b₂) :
    Disjoint S₁ S₂ := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  have := lenOffset_mono (sieveBlkLen K ℓ) h
  have := h1 x hx1; have := h2 x hx2; omega

lemma lift_sum_and_filter {R N : ℕ} (f : Fin R → Fin N) (hf_inj : Function.Injective f)
    (u : Fin R → ℤ) (v : Fin N → ℤ) (huv : ∀ i, v (f i) = u i)
    (I : Finset (Fin R)) (p : ℕ) :
    (∑ x ∈ I.image f, v x = ∑ i ∈ I, u i) ∧
    (∑ x ∈ (I.image f).filter (fun x => p ∣ (v x).natAbs), v x =
      ∑ i ∈ I.filter (fun i => p ∣ (u i).natAbs), u i) := by
  constructor
  · rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    exact Finset.sum_congr rfl fun i _ => huv i
  · have hfilt : (I.image f).filter (fun x => p ∣ (v x).natAbs) =
        (I.filter (fun i => p ∣ (u i).natAbs)).image f := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hvp⟩; exact ⟨i, ⟨hi, by rwa [huv i] at hvp⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hup⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, by rwa [huv i]⟩
    rw [hfilt, Finset.sum_image (fun a _ b _ h => hf_inj h)]
    exact Finset.sum_congr rfl fun i _ => huv i

lemma zeroIdx_inj {K T : ℕ} (ℓ : Fin T → ℕ) : Function.Injective (zeroIdx (K := K) ℓ) := by
  intro a b h; have := congrArg Fin.val h; dsimp [zeroIdx] at this; exact Fin.ext (by omega)

lemma posIdx_inj {K T : ℕ} (ℓ : Fin T → ℕ) (t : Fin T) : Function.Injective (posIdx (K := K) ℓ t) := by
  intro a b h; have := congrArg Fin.val h; dsimp [posIdx] at this; exact Fin.ext (by omega)

lemma negIdx_inj {K T : ℕ} (ℓ : Fin T → ℕ) (t : Fin T) : Function.Injective (negIdx (K := K) ℓ t) := by
  intro a b h; have := congrArg Fin.val h; dsimp [negIdx] at this; exact Fin.ext (by omega)

/-- Concrete non-vacuity witness for `sieveConcatLen_eq`:
for `K = 1, T = 1, ℓ = ![3]`, `sieveConcatLen 1 ![3] = 2*1 + 2*3 = 8`. -/
example : sieveConcatLen 1 (![3] : Fin 1 → ℕ) = 8 := by
  rw [sieveConcatLen_eq]; decide

end

end BallotBessel.PilatteWalks
