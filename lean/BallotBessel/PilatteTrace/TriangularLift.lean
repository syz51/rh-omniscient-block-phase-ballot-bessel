/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.SingleLitUnlit
import BallotBessel.PilatteWalks.TriangularSystems
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized Triangular Systems, `concatNeg`, Clean Subintervals, & Index-Embedding Lifts

This utility module supports Pilatte §12.2–12.3 (`TriangularUnpredictable`, `TriangularPattern2`,
`UnpredictableWalks`):
- `SatisfiesTriangularSystemWith`: `mInt`-interval generalization of `SatisfiesTriangularSystem`;
- `concatNeg`: concatenation `d ++ (-d) : Fin (2 * R) → ℤ` with injectivity and `dStarSet` invariance;
- `exists_clean_subinterval`: pigeonhole extraction of a contiguous run avoiding a bad index set `B`;
- `lift_tri_along_emb`: lifting a `SatisfiesTriangularSystemWith` system from `concatNeg (d ∘ f)`
  to `concatNeg d` whenever every discrete interval pulls forward under `f` to `≤ mult` intervals
  (giving `mult = 1` for `subIdx1`, `subIdx2`, `rev` and `mult = 2` for `subIdx3`, so
  `lift_concatNeg_along` yields `2 * (2 + 2) = 8 ≤ 10` intervals).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open scoped BigOperators
open Finset BallotBessel.PilatteWalks

noncomputable section

/-! ### 1. Parameterized Triangular Systems -/

/-- Triangular system of `T` constraints with shift `κ ∈ [-B, B]` where each constraint index set
`I t` is a union of at most `mInt` discrete intervals. -/
def SatisfiesTriangularSystemWith {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ)
    (mInt T B : ℕ) : Prop :=
  ∃ (κ : ℤ) (I : Fin T → Finset (Fin R)) (i₀ : Fin T → Fin R) (j₀ : Fin T → Fin J')
    (pt : Fin T → ℕ),
    -(B : ℤ) ≤ κ ∧ κ ≤ (B : ℤ) ∧
    (∀ t : Fin T, IsUnionOfIntervals mInt (I t)) ∧
    (∀ t : Fin T, ConstraintHolds P d (I t) (i₀ t) (j₀ t) κ) ∧
    (∀ t : Fin T, Nat.Prime (pt t)) ∧
    (∀ t : Fin T, PrimeInvolved P d (I t) (i₀ t) (j₀ t) (pt t)) ∧
    (∀ s t : Fin T, s < t → PrimeAbsent P d (I s) (i₀ s) (j₀ s) (pt t))

lemma satisfiesTriangularSystem_of_with {J' R mInt T B : ℕ} {P : Fin J' → Finset ℕ}
    {d : Fin R → ℤ} (hm : mInt ≤ 10) (h : SatisfiesTriangularSystemWith P d mInt T B) :
    SatisfiesTriangularSystem P d T B := by
  obtain ⟨κ, I, i₀, j₀, pt, hlo, hhi, hI, hC, hpr, hinv, habs⟩ := h
  exact ⟨κ, I, i₀, j₀, pt, hlo, hhi, fun t => isUnionOfIntervals_mono hm (hI t), hC, hpr, hinv, habs⟩

lemma satisfiesTriangularSystemWith_mono {J' R m₁ m₂ T₁ T₂ B₁ B₂ : ℕ} {P : Fin J' → Finset ℕ}
    {d : Fin R → ℤ} (hm : m₁ ≤ m₂) (hT : T₁ ≤ T₂) (hB : B₁ ≤ B₂)
    (h : SatisfiesTriangularSystemWith P d m₁ T₂ B₁) :
    SatisfiesTriangularSystemWith P d m₂ T₁ B₂ := by
  obtain ⟨κ, I, i₀, j₀, pt, hlo, hhi, hI, hC, hpr, hinv, habs⟩ := h
  let emb : Fin T₁ → Fin T₂ := fun t => ⟨t.1, lt_of_lt_of_le t.2 hT⟩
  refine ⟨κ, fun t => I (emb t), fun t => i₀ (emb t), fun t => j₀ (emb t), fun t => pt (emb t),
    by omega, by omega, fun t => isUnionOfIntervals_mono hm (hI (emb t)),
    fun t => hC (emb t), fun t => hpr (emb t), fun t => hinv (emb t),
    fun s t hst => habs (emb s) (emb t) (by exact hst)⟩

lemma satisfiesTriangularSystemWith_zero {J' R mInt B : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ) :
    SatisfiesTriangularSystemWith P d mInt 0 B :=
  ⟨0, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
   by omega, by omega, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
   fun t => Fin.elim0 t, fun s => Fin.elim0 s⟩

/-! ### 2. `concatNeg` and Clean Contiguous Subintervals -/

/-- Concatenation `d ++ (-d) : Fin (2 * R) → ℤ`. -/
def concatNeg {R : ℕ} (d : Fin R → ℤ) : Fin (2 * R) → ℤ := fun i =>
  if h : i.1 < R then d ⟨i.1, h⟩ else -d ⟨i.1 - R, by have := i.2; omega⟩

lemma concatNeg_mem {J' R : ℕ} {P : Fin J' → Finset ℕ} {d : Fin R → ℤ}
    (hd : ∀ i, d i ∈ signedPrimeProducts P) :
    ∀ i, concatNeg d i ∈ signedPrimeProducts P := by
  intro i; unfold concatNeg; split_ifs with h
  · exact hd _
  · exact neg_mem_signedPrimeProducts (hd _)

lemma concatNeg_inj {R : ℕ} : Function.Injective (@concatNeg R) := by
  intro d₁ d₂ heq; funext i
  have h := congrFun heq ⟨i.1, by have := i.2; omega⟩
  simpa [concatNeg, i.2] using h

lemma dStarSet_concatNeg {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ) :
    dStarSet P (concatNeg d) = dStarSet P d := by
  ext p; simp only [dStarSet, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, rfl⟩
    unfold concatNeg; split_ifs with h
    · exact ⟨⟨i.1, h⟩, j, rfl⟩
    · exact ⟨⟨i.1 - R, by have := i.2; omega⟩, j, (dPrime_neg P _ j).symm⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨⟨i.1, by have := i.2; omega⟩, j, by simp [concatNeg, i.2]⟩

lemma lift_tri_to_concatNeg {J' R mInt T B : ℕ} {P : Fin J' → Finset ℕ} {d : Fin R → ℤ}
    (h : SatisfiesTriangularSystemWith P d mInt T B) :
    SatisfiesTriangularSystemWith P (concatNeg d) mInt T B := by
  obtain ⟨κ, I, i₀, j₀, pt, hlo, hhi, hI, hC, hpr, hinv, habs⟩ := h
  let emb : Fin R → Fin (2 * R) := fun i => ⟨i.1, by have := i.2; omega⟩
  have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hval : ∀ i : Fin R, concatNeg d (emb i) = d i := fun i => by simp [concatNeg, emb, i.2]
  refine ⟨κ, fun t => (I t).image emb, fun t => emb (i₀ t), j₀, pt, hlo, hhi, ?_, ?_, hpr, ?_, ?_⟩
  · intro t; obtain ⟨ab, hab⟩ := hI t
    refine ⟨fun k => (⟨(ab k).1.1, by have := (ab k).1.2; omega⟩,
      ⟨(ab k).2.1, by have := (ab k).2.2; omega⟩), ?_⟩
    ext x; simp only [hab, intervalUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨k, h1, h2⟩, rfl⟩; exact ⟨k, h1, h2⟩
    · rintro ⟨k, h1, h2⟩
      have hxR : x.1 < R := lt_of_lt_of_le h2 (Nat.le_of_lt_succ (ab k).2.2)
      exact ⟨⟨x.1, hxR⟩, ⟨k, h1, h2⟩, Fin.ext rfl⟩
  · intro t; unfold ConstraintHolds
    rw [hval, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
    simpa [ConstraintHolds, hval] using hC t
  · intro t; unfold PrimeInvolved
    rw [hval]
    have hfilt : ((I t).image emb).filter (fun x => pt t ∣ (concatNeg d x).natAbs) =
        ((I t).filter (fun i => pt t ∣ (d i).natAbs)).image emb := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hdvd⟩; exact ⟨i, ⟨hi, by rwa [hval] at hdvd⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hdvd⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, by rwa [hval]⟩
    rw [hfilt, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
    simpa [PrimeInvolved, hval] using hinv t
  · intro s t hst
    obtain ⟨hne, hno⟩ := habs s t hst
    refine ⟨by rwa [hval], fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [hval]; exact hno i hi

/-- Pigeonhole extraction of a contiguous subinterval `[a, a + len)` in `Fin m` disjoint from a bad
set `B : Finset (Fin m)` whenever `(B.card + 1) * len + B.card ≤ m`. -/
lemma exists_clean_subinterval {m : ℕ} (B : Finset (Fin m)) (len : ℕ)
    (h : (B.card + 1) * len + B.card ≤ m) :
    ∃ (a : ℕ) (ha : a + len ≤ m), ∀ t : Fin len, (⟨a + t.1, by omega⟩ : Fin m) ∉ B := by
  classical
  have hgen : ∀ k : ℕ, ∀ {m : ℕ} (B : Finset (Fin m)), B.card ≤ k →
      (B.card + 1) * len + B.card ≤ m →
      ∃ (a : ℕ) (ha : a + len ≤ m), ∀ t : Fin len, (⟨a + t.1, by omega⟩ : Fin m) ∉ B := by
    intro k; induction k with
    | zero =>
      intro m B hk hm
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      have hlen0 : 0 + len ≤ m := by rw [Nat.eq_zero_of_le_zero hk] at hm; nlinarith
      exact ⟨0, hlen0, fun t ht => Finset.notMem_empty _ (hB0 ▸ ht)⟩
    | succ k ih =>
      intro m B hk hm
      by_cases hBne : B.Nonempty
      · set b := B.min' hBne
        by_cases hlen : len ≤ b.1
        · refine ⟨0, by have := b.2; omega, fun t ht => ?_⟩
          have h1 : b.1 ≤ 0 + t.1 := Finset.min'_le B ⟨0 + t.1, by have := b.2; omega⟩ ht
          have h2 : t.1 < len := t.2; omega
        · push Not at hlen
          set sh := b.1 + 1
          let B' : Finset (Fin (m - sh)) :=
            Finset.univ.filter fun j : Fin (m - sh) => (⟨sh + j.1, by have := j.2; omega⟩ : Fin m) ∈ B
          have hB'_card : B'.card ≤ B.card - 1 := by
            have hsub : B'.image (fun j : Fin (m - sh) => (⟨sh + j.1, by have := j.2; omega⟩ : Fin m)) ⊆ B.erase b := by
              intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
              refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hj).2⟩
              intro heq; have := congrArg Fin.val heq; dsimp [sh] at this; omega
            have hinj : Set.InjOn (fun j : Fin (m - sh) => (⟨sh + j.1, by have := j.2; omega⟩ : Fin m)) ↑B' :=
              fun a _ c _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
            calc B'.card = (B'.image _).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ (B.erase b).card := Finset.card_le_card hsub
              _ = B.card - 1 := Finset.card_erase_of_mem (Finset.min'_mem B hBne)
          have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hBne
          have hm' : (B'.card + 1) * len + B'.card ≤ m - sh := by
            have h1 : (B'.card + 1) * len ≤ B.card * len := Nat.mul_le_mul_right len (by omega)
            have h2 : (B.card + 1) * len = B.card * len + len := by ring
            have hsh : sh ≤ len := by dsimp [sh]; omega
            omega
          obtain ⟨a', ha'1, ha'2⟩ := ih B' (by omega) hm'
          refine ⟨sh + a', by omega, fun t ht => ?_⟩
          apply ha'2 t
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          convert ht using 1; exact Fin.ext (by dsimp; omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at hBne
        have hlen0 : 0 + len ≤ m := by rw [hBne, Finset.card_empty] at hm; nlinarith
        exact ⟨0, hlen0, fun t ht => Finset.notMem_empty _ (hBne ▸ ht)⟩
  exact hgen B.card B le_rfl h

/-! ### 3. Interval-Preserving Lifting Along Index Embeddings -/

lemma isUnionOfIntervals_union {R m₁ m₂ : ℕ} {I₁ I₂ : Finset (Fin R)}
    (h₁ : IsUnionOfIntervals m₁ I₁) (h₂ : IsUnionOfIntervals m₂ I₂) :
    IsUnionOfIntervals (m₁ + m₂) (I₁ ∪ I₂) := by
  obtain ⟨ab₁, rfl⟩ := h₁; obtain ⟨ab₂, rfl⟩ := h₂
  refine ⟨fun k : Fin (m₁ + m₂) => if h : k.1 < m₁ then ab₁ ⟨k.1, h⟩ else ab₂ ⟨k.1 - m₁, by omega⟩, ?_⟩
  ext i; simp only [intervalUnion, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨k, h1, h2⟩ | ⟨k, h1, h2⟩)
    · refine ⟨⟨k.1, by omega⟩, ?_⟩; rw [dite_eq_left k.2]; exact ⟨h1, h2⟩
    · refine ⟨⟨m₁ + k.1, by omega⟩, ?_⟩
      rw [dite_eq_right (by omega : ¬ m₁ + k.1 < m₁)]
      have hkeq : (⟨m₁ + k.1 - m₁, by omega⟩ : Fin m₂) = k := Fin.ext (by dsimp; omega)
      rw [hkeq]; exact ⟨h1, h2⟩
  · rintro ⟨k, h1, h2⟩
    by_cases hk : k.1 < m₁
    · rw [dite_eq_left hk] at h1 h2; exact Or.inl ⟨⟨k.1, hk⟩, h1, h2⟩
    · rw [dite_eq_right hk] at h1 h2; exact Or.inr ⟨⟨k.1 - m₁, by omega⟩, h1, h2⟩

lemma isUnionOfIntervals_biUnion_fin {R m mult : ℕ} {f : Fin m → Finset (Fin R)}
    (hf : ∀ k : Fin m, IsUnionOfIntervals mult (f k)) :
    IsUnionOfIntervals (m * mult) (Finset.univ.biUnion f) := by
  induction m with
  | zero =>
    refine ⟨fun k => Fin.elim0 (⟨k.1, by simpa using k.2⟩ : Fin 0), ?_⟩
    ext i; simp [intervalUnion]
  | succ m ih =>
    have hsplit : (Finset.univ : Finset (Fin (m + 1))).biUnion f =
        f (Fin.last m) ∪ (Finset.univ : Finset (Fin m)).biUnion (fun k => f k.castSucc) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hkl : k.1 < m
        · exact Or.inr ⟨⟨k.1, hkl⟩, by have : (⟨k.1, hkl⟩ : Fin m).castSucc = k := Fin.ext rfl; rwa [this]⟩
        · exact Or.inl (by have : k = Fin.last m := Fin.ext (by have := k.2; rw [Fin.val_last]; omega); rwa [← this])
      · rintro (h | ⟨k, hk⟩)
        · exact ⟨Fin.last m, h⟩
        · exact ⟨k.castSucc, hk⟩
    rw [hsplit]
    have h1 := isUnionOfIntervals_union (hf (Fin.last m)) (ih fun k => hf k.castSucc)
    have hmul : mult + m * mult = (m + 1) * mult := by ring
    rwa [hmul] at h1

/-- Lift a `SatisfiesTriangularSystemWith` system along an arbitrary injective index map
`g : Fin R₁ → Fin R₂` that preserves values (`d₂ ∘ g = d₁`) and maps every single discrete interval
to a union of at most `mult` discrete intervals. -/
theorem lift_tri_along_emb {J' R₁ R₂ mInt mult T B : ℕ} {P : Fin J' → Finset ℕ}
    {d₁ : Fin R₁ → ℤ} {d₂ : Fin R₂ → ℤ}
    (g : Fin R₁ → Fin R₂) (hg_inj : Function.Injective g) (hval : ∀ i, d₂ (g i) = d₁ i)
    (hint : ∀ a b : ℕ, b ≤ R₁ →
      IsUnionOfIntervals mult ((Finset.univ.filter fun i : Fin R₁ => a ≤ i.1 ∧ i.1 < b).image g))
    (h : SatisfiesTriangularSystemWith P d₁ mInt T B) :
    SatisfiesTriangularSystemWith P d₂ (mInt * mult) T B := by
  obtain ⟨κ, I, i₀, j₀, pt, hlo, hhi, hI, hC, hpr, hinv, habs⟩ := h
  refine ⟨κ, fun t => (I t).image g, fun t => g (i₀ t), j₀, pt, hlo, hhi, ?_, ?_, hpr, ?_, ?_⟩
  · intro t
    obtain ⟨ab, hab⟩ := hI t
    have himg : (I t).image g = Finset.univ.biUnion fun k : Fin mInt =>
        (Finset.univ.filter fun i : Fin R₁ => (ab k).1.1 ≤ i.1 ∧ i.1 < (ab k).2.1).image g := by
      ext x; simp only [hab, intervalUnion, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨k, h1, h2⟩, rfl⟩; exact ⟨k, i, ⟨h1, h2⟩, rfl⟩
      · rintro ⟨k, i, ⟨h1, h2⟩, rfl⟩; exact ⟨i, ⟨k, h1, h2⟩, rfl⟩
    dsimp only; rw [himg]
    exact isUnionOfIntervals_biUnion_fin fun k => hint (ab k).1.1 (ab k).2.1 (Nat.le_of_lt_succ (ab k).2.2)
  · intro t; unfold ConstraintHolds
    rw [hval, Finset.sum_image (fun a _ b _ h => hg_inj h)]
    simpa [ConstraintHolds, hval] using hC t
  · intro t; unfold PrimeInvolved
    rw [hval]
    have hfilt : ((I t).image g).filter (fun x => pt t ∣ (d₂ x).natAbs) =
        ((I t).filter (fun i => pt t ∣ (d₁ i).natAbs)).image g := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hdvd⟩; exact ⟨i, ⟨hi, by rwa [hval] at hdvd⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hdvd⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, by rwa [hval]⟩
    rw [hfilt, Finset.sum_image (fun a _ b _ h => hg_inj h)]
    simpa [PrimeInvolved, hval] using hinv t
  · intro s t hst
    obtain ⟨hne, hno⟩ := habs s t hst
    refine ⟨by rwa [hval], fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [hval]; exact hno i hi

/-! ### 4. Signed Intervals on `concatNeg d` -/

/-- Discrete half-open interval `[a, b)` embedded into the `+d` half (`pos = true`) or `-d` half
(`pos = false`) of `concatNeg d : Fin (2 * R) → ℤ`. -/
def signedInterval {R : ℕ} (pos : Bool) (a b : ℕ) : Finset (Fin (2 * R)) :=
  Finset.univ.filter fun u : Fin (2 * R) =>
    if pos then a ≤ u.1 ∧ u.1 < b else R + a ≤ u.1 ∧ u.1 < R + b

lemma isUnionOfIntervals_signedInterval {R : ℕ} (pos : Bool) (a b : ℕ) (hb : b ≤ R) :
    IsUnionOfIntervals 1 (signedInterval (R := R) pos a b) := by
  cases pos
  · exact isUnionOfIntervals_one_interval (R + a) (R + b) (by omega)
  · exact isUnionOfIntervals_one_interval a b (by omega)

lemma signedInterval_disjoint {R : ℕ} (pos₁ pos₂ : Bool) {a₁ b₁ a₂ b₂ : ℕ}
    (hb₁ : b₁ ≤ R) (hb₂ : b₂ ≤ R) (hdisj : b₁ ≤ a₂ ∨ b₂ ≤ a₁) :
    Disjoint (signedInterval (R := R) pos₁ a₁ b₁) (signedInterval (R := R) pos₂ a₂ b₂) := by
  rw [Finset.disjoint_left]; intro u h1 h2
  simp only [signedInterval, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  cases pos₁ <;> cases pos₂ <;> simp at h1 h2 <;> omega

lemma sum_signedInterval {R : ℕ} (d : Fin R → ℤ) (pos : Bool) {a b : ℕ} (hb : b ≤ R) :
    ∑ u ∈ signedInterval (R := R) pos a b, concatNeg d u =
      (if pos then (1 : ℤ) else -1) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin R => a ≤ k.1 ∧ k.1 < b), d k := by
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_nbij (fun k : Fin R => (⟨R + k.1, by have := k.2; omega⟩ : Fin (2 * R))) ?_ ?_ ?_ ?_
    · intro k hk; simp only [signedInterval, Bool.false_eq_true, ↓reduceIte,
        Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
    · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro u hu; simp only [signedInterval, Bool.false_eq_true, ↓reduceIte, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨u.1 - R, by have := u.2; omega⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩),
        Fin.ext (by dsimp; omega)⟩
    · intro k _
      unfold concatNeg; rw [dite_eq_right (by dsimp; omega)]
      congr 2; exact Fin.ext (by dsimp; omega)
  · simp only [↓reduceIte, one_mul]
    symm
    refine Finset.sum_nbij (fun k : Fin R => (⟨k.1, by have := k.2; omega⟩ : Fin (2 * R))) ?_ ?_ ?_ ?_
    · intro k hk; simp only [signedInterval, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro u hu; simp only [signedInterval, ↓reduceIte, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨u.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩), Fin.ext rfl⟩
    · intro k _; unfold concatNeg; rw [dite_eq_left k.2]

lemma sum_signedInterval_filter_dvd {R : ℕ} (d : Fin R → ℤ) (pos : Bool) {a b : ℕ} (hb : b ≤ R) (q : ℕ) :
    ∑ u ∈ (signedInterval (R := R) pos a b).filter (fun u => q ∣ (concatNeg d u).natAbs), concatNeg d u =
      (if pos then (1 : ℤ) else -1) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin R => a ≤ k.1 ∧ k.1 < b ∧ q ∣ (d k).natAbs), d k := by
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_nbij (fun k : Fin R => (⟨R + k.1, by have := k.2; omega⟩ : Fin (2 * R))) ?_ ?_ ?_ ?_
    · intro k hk; simp only [signedInterval, Bool.false_eq_true, ↓reduceIte,
        Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      unfold concatNeg; rw [dite_eq_right (by dsimp; omega), Int.natAbs_neg]
      have hkeq : (⟨R + k.1 - R, by have := k.2; omega⟩ : Fin R) = k := Fin.ext (by dsimp; omega)
      rw [hkeq]; exact hk.2.2
    · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro u hu; simp only [signedInterval, Bool.false_eq_true, ↓reduceIte, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hval : concatNeg d u = -d ⟨u.1 - R, by have := u.2; omega⟩ := by
        unfold concatNeg; rw [dite_eq_right (by omega)]
      rw [hval, Int.natAbs_neg] at hu
      exact ⟨⟨u.1 - R, by have := u.2; omega⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hu.2⟩),
        Fin.ext (by dsimp; omega)⟩
    · intro k _
      unfold concatNeg; rw [dite_eq_right (by dsimp; omega)]
      congr 2; exact Fin.ext (by dsimp; omega)
  · simp only [↓reduceIte, one_mul]
    symm
    refine Finset.sum_nbij (fun k : Fin R => (⟨k.1, by have := k.2; omega⟩ : Fin (2 * R))) ?_ ?_ ?_ ?_
    · intro k hk; simp only [signedInterval, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨⟨hk.1, hk.2.1⟩, ?_⟩
      unfold concatNeg; rw [dite_eq_left k.2]; exact hk.2.2
    · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro u hu; simp only [signedInterval, ↓reduceIte, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hval : concatNeg d u = d ⟨u.1, by omega⟩ := by unfold concatNeg; rw [dite_eq_left (by omega)]
      rw [hval] at hu
      exact ⟨⟨u.1, by omega⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1.1, hu.1.2, hu.2⟩), Fin.ext rfl⟩
    · intro k _; unfold concatNeg; rw [dite_eq_left k.2]

lemma not_dvd_of_signedInterval {R : ℕ} {d : Fin R → ℤ} {pos : Bool} {a b : ℕ} (hb : b ≤ R) {q : ℕ}
    (h : ∀ k : Fin R, a ≤ k.1 → k.1 < b → ¬ (q ∣ (d k).natAbs)) :
    ∀ u ∈ signedInterval (R := R) pos a b, ¬ (q ∣ (concatNeg d u).natAbs) := by
  intro u hu
  simp only [signedInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte] at hu
    unfold concatNeg; rw [dite_eq_right (by omega), Int.natAbs_neg]
    exact h ⟨u.1 - R, by have := u.2; omega⟩ (by dsimp; omega) (by dsimp; omega)
  · simp only [↓reduceIte] at hu
    unfold concatNeg; rw [dite_eq_left (by omega)]
    exact h ⟨u.1, by omega⟩ hu.1 hu.2

/-- Concrete non-vacuity witness for `exists_clean_subinterval` and `concatNeg`:
avoiding `{1}` in `Fin 5` yields a clean subinterval of length `2`. -/
example :
    (∃ (a : ℕ) (ha : a + 2 ≤ 5), ∀ t : Fin 2, (⟨a + t.1, by omega⟩ : Fin 5) ∉ ({1} : Finset (Fin 5))) ∧
    concatNeg (![(3 : ℤ), 5]) ⟨2, by decide⟩ = -3 :=
  ⟨exists_clean_subinterval ({1} : Finset (Fin 5)) 2 (by decide), by decide⟩

end

end BallotBessel.PilatteTrace
