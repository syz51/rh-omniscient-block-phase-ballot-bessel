/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteTrace.TriangularPattern2
import BallotBessel.PilatteWalks.PredictableWalks
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pilatte §12.3 (Part 1): Sub-Tuple Lifting & Pattern (2) Unlit Avoidance

This module provides the lifting infrastructure for Pilatte (`arXiv:2310.19357`) §12.3:
- `inRedRSL_rev`, `inRedRSL_sub1`, `inRedRSL_sub2`, `inRedRSL_sub3`: verifying `InRedRSL` on
  each walk sub-tuple `d^(1)`, `d^(2)`, `d^(3)` and their reverses;
- `liftConcatEmb`, `lift_concatNeg_along`, `interval_image_rev`, `interval_image_sub1/2/3`:
  lifting any `2`-interval triangular system from `concatNeg (d ∘ f)` to `concatNeg d`;
- `runStart_mem_span`: mapping compressed-word spans back to uncompressed run-start spans;
- `tri_of_unp_pat2_inc`: avoiding `≤ U_max` unlit indices in an increasing Pattern (2) layout and
  invoking `pilatte_lemma_12_16_unified`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open scoped BigOperators
open Finset BallotBessel.PilatteWalks

noncomputable section

/-! ### 1. `InRedRSL` for Sub-Tuples and Reverses -/

lemma inRedRSL_rev {J' R : ℕ} {P : Fin J' → Finset ℕ} {L : ℕ}
    {S Lset : Finset (Fin R × Fin J')} {u : Fin R → ℤ} (hu : InRedRSL P L S Lset u) :
    InRedRSL P L (pullLset Fin.rev S) (pullLset Fin.rev Lset) (u ∘ Fin.rev) := by
  refine ⟨fun i => hu.1 i.rev, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi heq
    have h1 := hu.2.1 ⟨R - 1 - (i.1 + 1), by omega⟩ (by dsimp; omega)
    apply h1
    have hA : (⟨R - 1 - (i.1 + 1) + 1, by omega⟩ : Fin R) = i.rev := Fin.ext (by simp [Fin.val_rev]; omega)
    have hB : (⟨R - 1 - (i.1 + 1), by omega⟩ : Fin R) = (⟨i.1 + 1, hi⟩ : Fin R).rev := Fin.ext (by simp [Fin.val_rev]; omega)
    rw [hA, hB]; dsimp [Function.comp] at heq; linarith
  · intro k₁ len hb hL
    have hL' : ∀ (t : Fin len) (j : Fin J'), (⟨R - k₁ - len + t.1, by omega⟩, j) ∈ Lset := by
      intro t j
      have hm := (Finset.mem_filter.mp (hL ⟨len - 1 - t.1, by omega⟩ j)).2
      convert hm using 2; exact Fin.ext (by simp [Fin.val_rev]; have := t.2; omega)
    have hadm := hu.2.2.1 (R - k₁ - len) len (by omega) hL'
    have hfwd : fwdSlice (u ∘ Fin.rev) k₁ len hb = revSlice u (R - k₁ - len) len (by omega) := by
      funext t; dsimp [fwdSlice, revSlice, Function.comp]; congr 1; exact Fin.ext (by simp [Fin.val_rev]; have := t.2; omega)
    have hrev : revSlice (u ∘ Fin.rev) k₁ len hb = fwdSlice u (R - k₁ - len) len (by omega) := by
      funext t; dsimp [fwdSlice, revSlice, Function.comp]; congr 1; exact Fin.ext (by simp [Fin.val_rev]; have := t.2; omega)
    rw [hfwd, hrev]; exact ⟨hadm.2, hadm.1⟩
  · rw [Finset.disjoint_left]; intro ij h1 h2
    exact Finset.disjoint_left.mp hu.2.2.2.1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  · intro ij hij ij' heq
    have h := hu.2.2.2.2.1 (ij.1.rev, ij.2) (Finset.mem_filter.mp hij).2 (ij'.1.rev, ij'.2) heq
    exact Prod.ext (Fin.rev_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · intro i i' j hi hi' hlt heq
    have hlit := hu.2.2.2.2.2 i'.rev i.rev j (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp hi).2
      (Fin.rev_lt_rev.mpr hlt) heq.symm
    change dPrime P (u i.rev) j = dPrime P (u i'.rev) j at heq
    rw [← heq] at hlit
    have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin R => i.1 < k.1 ∧ k.1 < i'.1), (u ∘ Fin.rev) k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin R => i'.rev.1 < k.1 ∧ k.1 < i.rev.1), u k := by
      refine Finset.sum_nbij Fin.rev ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hk ⊢
        have := i.2; have := i'.2; have := k.2; omega
      · intro _ _ _ _ h; exact Fin.rev_injective h
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hk
        refine ⟨k.rev, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), Fin.rev_rev k⟩
        simp only [Fin.val_rev]; have := i.2; have := i'.2; have := k.2; omega
      · intro _ _; rfl
    rwa [hsum]

private lemma inRedRSL_of_sub {J' K R : ℕ} {P : Fin J' → Finset ℕ} {L : ℕ}
    {S Lset : Finset (Fin (2 * K) × Fin J')} {r : ℕ} {d : Fin (2 * K) → ℤ}
    (hdisj : Disjoint S Lset) (hd : InDSLr P L K S Lset r d)
    {f : Fin R → Fin (2 * K)} (hf_mono : StrictMono f)
    (hred : IsReducedSeq (d ∘ f)) (hadm : IsLAdmissible P L (pullLset f Lset) (d ∘ f))
    (hsum_eq : ∀ (i i' : Fin R), i < i' →
      ∑ k ∈ Finset.univ.filter (fun k : Fin R => i.1 < k.1 ∧ k.1 < i'.1), (d ∘ f) k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * K) => (f i).1 < k.1 ∧ k.1 < (f i').1), d k) :
    InRedRSL P L (pullLset f S) (pullLset f Lset) (d ∘ f) := by
  refine ⟨fun i => hd.1 (f i), hred, hadm, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro ij h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  · intro ij hij ij' heq
    have hS : (f ij.1, ij.2) ∈ singleIndices P d := hd.2.1.symm ▸ (Finset.mem_filter.mp hij).2
    have h := (Finset.mem_filter.mp hS).2 (f ij'.1, ij'.2) heq
    exact Prod.ext (hf_mono.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · intro i i' j hi hi' hlt heq
    rw [hsum_eq i i' hlt]
    exact hd.2.2.1 (f i) (f i') j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2 (hf_mono hlt) heq

lemma inRedRSL_sub1 {J' K : ℕ} {P : Fin J' → Finset ℕ} {L : ℕ}
    {S Lset : Finset (Fin (2 * K) × Fin J')} {r : ℕ} {d : Fin (2 * K) → ℤ}
    (hdisj : Disjoint S Lset) (hd : InDSLr P L K S Lset r d) :
    InRedRSL P L (pullLset (subIdx1 K) S) (pullLset (subIdx1 K) Lset) (d ∘ subIdx1 K) :=
  inRedRSL_of_sub hdisj hd (fun _ _ h => h) hd.2.2.2.2.1.1 hd.2.2.2.2.1.2 fun i i' _ => by
    refine Finset.sum_nbij (subIdx1 K) ?_
      (fun _ _ _ _ h => Fin.ext (by simpa [subIdx1] using congrArg Fin.val h)) ?_ (fun _ _ => rfl)
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.1, lt_trans hk.2 i'.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), Fin.ext rfl⟩

lemma inRedRSL_sub2 {J' K : ℕ} {P : Fin J' → Finset ℕ} {L : ℕ}
    {S Lset : Finset (Fin (2 * K) × Fin J')} {r : ℕ} {d : Fin (2 * K) → ℤ}
    (hdisj : Disjoint S Lset) (hd : InDSLr P L K S Lset r d) :
    InRedRSL P L (pullLset (subIdx2 K) S) (pullLset (subIdx2 K) Lset) (d ∘ subIdx2 K) :=
  inRedRSL_of_sub hdisj hd (fun a b h => Nat.add_lt_add_left h K) hd.2.2.2.2.2.1.1 hd.2.2.2.2.2.1.2 fun i i' _ => by
    refine Finset.sum_nbij (subIdx2 K) ?_
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [subIdx2] at this; omega)) ?_ (fun _ _ => rfl)
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; dsimp [subIdx2]; omega
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      dsimp [subIdx2] at hk
      exact ⟨⟨k.1 - K, by have := i'.2; omega⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩), Fin.ext (by dsimp [subIdx2]; omega)⟩

lemma subIdx3_strictMono (K r : ℕ) (hr : r ≤ K) : StrictMono (subIdx3 K r hr) := by
  intro a b hab
  have hab' : a.1 < b.1 := hab
  unfold subIdx3; split_ifs <;> simp only [Fin.lt_def] <;> omega

lemma inRedRSL_sub3 {J' K : ℕ} {P : Fin J' → Finset ℕ} {L : ℕ}
    {S Lset : Finset (Fin (2 * K) × Fin J')} {r : ℕ} {d : Fin (2 * K) → ℤ}
    (hdisj : Disjoint S Lset) (hd : InDSLr P L K S Lset r d) (hr : r ≤ K) :
    InRedRSL P L (pullLset (subIdx3 K r hr) S) (pullLset (subIdx3 K r hr) Lset) (d ∘ subIdx3 K r hr) := by
  refine inRedRSL_of_sub hdisj hd (subIdx3_strictMono K r hr) (hd.2.2.2.2.2.2 hr).1 (hd.2.2.2.2.2.2 hr).2 fun i i' hlt => ?_
  obtain ⟨_, _, hfold⟩ := hd.2.2.2.1
  have hfold_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * K) => K - r ≤ k.1 ∧ k.1 < K + r), d k = 0 := by
    have h1 := partialSum_sub_eq_sum d (a := ⟨K - r, by omega⟩) (b := ⟨K + r, by omega⟩) (show K - r ≤ K + r by omega)
    have h2 := partialSum_fold_eq hr hfold
    linarith
  have himg : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * (K - r)) => i.1 < k.1 ∧ k.1 < i'.1), (d ∘ subIdx3 K r hr) k =
      ∑ k ∈ (Finset.univ.filter fun k : Fin (2 * K) => (subIdx3 K r hr i).1 < k.1 ∧ k.1 < (subIdx3 K r hr i').1) \
        (Finset.univ.filter fun k : Fin (2 * K) => K - r ≤ k.1 ∧ k.1 < K + r), d k := by
    refine Finset.sum_nbij (subIdx3 K r hr) ?_ (fun _ _ _ _ h => (subIdx3_strictMono K r hr).injective h) ?_ (fun _ _ => rfl)
    · intro k hk; obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        subIdx3_strictMono K r hr hk1, subIdx3_strictMono K r hr hk2⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, subIdx3]; split_ifs <;> dsimp <;> omega
    · intro t ht
      obtain ⟨ht_in, ht_not⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp ht)
      obtain ⟨_, ht1, ht2⟩ := Finset.mem_filter.mp ht_in
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht_not
      by_cases htl : t.1 < K - r
      · refine ⟨⟨t.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩),
          by simp [subIdx3, htl]⟩
        · unfold subIdx3 at ht1; split_ifs at ht1 <;> dsimp at ht1 ⊢ <;> omega
        · unfold subIdx3 at ht2; split_ifs at ht2 <;> dsimp at ht2 ⊢ <;> omega
      · have ht_ge : K + r ≤ t.1 := by omega
        refine ⟨⟨K - r + (t.1 - (K + r)), by have := t.2; omega⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩),
          by unfold subIdx3; rw [dite_eq_right (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)⟩
        · unfold subIdx3 at ht1; split_ifs at ht1 <;> dsimp at ht1 ⊢ <;> omega
        · unfold subIdx3 at ht2; split_ifs at ht2 <;> dsimp at ht2 ⊢ <;> omega
  rw [himg]
  by_cases hcross : i.1 < K - r ∧ K - r ≤ i'.1
  · have hsub_fold : (Finset.univ.filter fun k : Fin (2 * K) => K - r ≤ k.1 ∧ k.1 < K + r) ⊆
        Finset.univ.filter fun k : Fin (2 * K) => (subIdx3 K r hr i).1 < k.1 ∧ k.1 < (subIdx3 K r hr i').1 := by
      intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      unfold subIdx3; rw [dite_eq_left hcross.1, dite_eq_right (by omega)]; dsimp; omega
    have hsplit := Finset.sum_sdiff hsub_fold (f := d)
    linarith
  · have hdisj_fold : Disjoint (Finset.univ.filter fun k : Fin (2 * K) => (subIdx3 K r hr i).1 < k.1 ∧ k.1 < (subIdx3 K r hr i').1)
        (Finset.univ.filter fun k : Fin (2 * K) => K - r ≤ k.1 ∧ k.1 < K + r) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      unfold subIdx3 at h1; split_ifs at h1 <;> dsimp at h1 <;> omega
    rw [Finset.sdiff_eq_self_of_disjoint hdisj_fold]

/-! ### 2. Lifting Triangular Systems from `concatNeg (d ∘ f)` to `concatNeg d` -/

/-- Lift an index map `f : Fin R₁ → Fin R₂` to `concatNeg` (`Fin (2*R₁) → Fin (2*R₂)`). -/
def liftConcatEmb {R₁ R₂ : ℕ} (f : Fin R₁ → Fin R₂) : Fin (2 * R₁) → Fin (2 * R₂) := fun i =>
  if h : i.1 < R₁ then ⟨(f ⟨i.1, h⟩).1, by have := (f ⟨i.1, h⟩).2; omega⟩
  else ⟨R₂ + (f ⟨i.1 - R₁, by have := i.2; omega⟩).1, by have := (f ⟨i.1 - R₁, by have := i.2; omega⟩).2; omega⟩

lemma lift_concatNeg_along {J' R₁ R₂ mInt mult T B : ℕ} {P : Fin J' → Finset ℕ}
    {d : Fin R₂ → ℤ} {f : Fin R₁ → Fin R₂} (hf_inj : Function.Injective f)
    (hf_int : ∀ a b : ℕ, b ≤ R₁ →
      IsUnionOfIntervals mult ((Finset.univ.filter fun i : Fin R₁ => a ≤ i.1 ∧ i.1 < b).image f))
    (h : SatisfiesTriangularSystemWith P (concatNeg (d ∘ f)) mInt T B) :
    SatisfiesTriangularSystemWith P (concatNeg d) (mInt * (mult + mult)) T B := by
  refine lift_tri_along_emb (liftConcatEmb f) ?_ ?_ ?_ h
  · intro i₁ i₂ heq
    unfold liftConcatEmb at heq
    split_ifs at heq with h1 h2 h2
    · have hv : f ⟨i₁.1, h1⟩ = f ⟨i₂.1, h2⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
      exact Fin.ext (by have := congrArg Fin.val (hf_inj hv); exact this)
    · have hv := congrArg Fin.val heq; dsimp at hv; have := (f ⟨i₁.1, h1⟩).2; omega
    · have hv := congrArg Fin.val heq; dsimp at hv; have := (f ⟨i₂.1, h2⟩).2; omega
    · have hv : f ⟨i₁.1 - R₁, by have := i₁.2; omega⟩ = f ⟨i₂.1 - R₁, by have := i₂.2; omega⟩ :=
        Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      have := congrArg Fin.val (hf_inj hv); dsimp at this; exact Fin.ext (by omega)
  · intro i; unfold liftConcatEmb concatNeg
    split_ifs with h1 h2 h3
    · rfl
    · exact False.elim (h2 (f ⟨i.1, h1⟩).2)
    · dsimp at h3; omega
    · congr 2; exact Fin.ext (by dsimp; omega)
  · intro a b hb
    have hsplit : ((Finset.univ.filter fun i : Fin (2 * R₁) => a ≤ i.1 ∧ i.1 < b).image (liftConcatEmb f)) =
        ((Finset.univ.filter fun i : Fin R₁ => a ≤ i.1 ∧ i.1 < min b R₁).image f).image
          (fun x : Fin R₂ => (⟨x.1, by have := x.2; omega⟩ : Fin (2 * R₂))) ∪
        ((Finset.univ.filter fun i : Fin R₁ => a - R₁ ≤ i.1 ∧ i.1 < b - R₁).image f).image
          (fun x : Fin R₂ => (⟨R₂ + x.1, by have := x.2; omega⟩ : Fin (2 * R₂))) := by
      ext y; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
        unfold liftConcatEmb; split_ifs with hlt
        · left; exact ⟨f ⟨i.1, hlt⟩, ⟨⟨i.1, hlt⟩, ⟨hi1, lt_min hi2 hlt⟩, rfl⟩, rfl⟩
        · right; exact ⟨f ⟨i.1 - R₁, by have := i.2; omega⟩,
            ⟨⟨i.1 - R₁, by have := i.2; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩, rfl⟩
      · rintro (⟨x, ⟨i, ⟨hi1, hi2⟩, rfl⟩, rfl⟩ | ⟨x, ⟨i, ⟨hi1, hi2⟩, rfl⟩, rfl⟩)
        · exact ⟨⟨i.1, by have := i.2; omega⟩, ⟨hi1, lt_of_lt_of_le hi2 (min_le_left _ _)⟩,
            by unfold liftConcatEmb; rw [dite_eq_left i.2]⟩
        · refine ⟨⟨R₁ + i.1, by have := i.2; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
          unfold liftConcatEmb; rw [dite_eq_right (by dsimp; omega)]
          exact Fin.ext (by dsimp; congr 1; exact congrArg Fin.val (congrArg f (Fin.ext (Nat.add_sub_cancel_left R₁ i.1))))
    rw [hsplit]
    have hshift0 : ∀ (I : Finset (Fin R₂)), IsUnionOfIntervals mult I →
        IsUnionOfIntervals mult (I.image fun x : Fin R₂ => (⟨x.1, by have := x.2; omega⟩ : Fin (2 * R₂))) := by
      intro I ⟨ab, hab⟩
      refine ⟨fun k => (⟨(ab k).1.1, by have := (ab k).1.2; omega⟩, ⟨(ab k).2.1, by have := (ab k).2.2; omega⟩), ?_⟩
      ext y; simp only [hab, intervalUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨k, h1, h2⟩, rfl⟩; exact ⟨k, h1, h2⟩
      · rintro ⟨k, h1, h2⟩
        exact ⟨⟨y.1, lt_of_lt_of_le h2 (Nat.le_of_lt_succ (ab k).2.2)⟩, ⟨k, h1, h2⟩, Fin.ext rfl⟩
    have hshiftR : ∀ (I : Finset (Fin R₂)), IsUnionOfIntervals mult I →
        IsUnionOfIntervals mult (I.image fun x : Fin R₂ => (⟨R₂ + x.1, by have := x.2; omega⟩ : Fin (2 * R₂))) := by
      intro I ⟨ab, hab⟩
      refine ⟨fun k => (⟨R₂ + (ab k).1.1, by have := (ab k).1.2; omega⟩,
        ⟨R₂ + (ab k).2.1, by have := (ab k).2.2; omega⟩), ?_⟩
      ext y; simp only [hab, intervalUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨k, h1, h2⟩, rfl⟩; exact ⟨k, by dsimp; omega, by dsimp; omega⟩
      · rintro ⟨k, h1, h2⟩
        have hlt : y.1 - R₂ < R₂ := by have := (ab k).2.2; omega
        exact ⟨⟨y.1 - R₂, hlt⟩, ⟨k, by dsimp; omega, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
    exact isUnionOfIntervals_union (hshift0 _ (hf_int a (min b R₁) (min_le_right _ _)))
      (hshiftR _ (hf_int (a - R₁) (b - R₁) (by omega)))

lemma interval_image_rev {R₁ R₂ mult : ℕ} {f : Fin R₁ → Fin R₂}
    (hf : ∀ a b : ℕ, b ≤ R₁ →
      IsUnionOfIntervals mult ((Finset.univ.filter fun i : Fin R₁ => a ≤ i.1 ∧ i.1 < b).image f))
    (a b : ℕ) (hb : b ≤ R₁) :
    IsUnionOfIntervals mult ((Finset.univ.filter fun i : Fin R₁ => a ≤ i.1 ∧ i.1 < b).image (f ∘ Fin.rev)) := by
  have heq : ((Finset.univ.filter fun i : Fin R₁ => a ≤ i.1 ∧ i.1 < b).image (f ∘ Fin.rev)) =
      (Finset.univ.filter fun i : Fin R₁ => R₁ - b ≤ i.1 ∧ i.1 < R₁ - a).image f := by
    ext y; simp only [Function.comp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨i.rev, ⟨by simp [Fin.val_rev]; omega, by simp [Fin.val_rev]; omega⟩, rfl⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact ⟨i.rev, ⟨by simp [Fin.val_rev]; have := i.2; omega, by simp [Fin.val_rev]; have := i.2; omega⟩, by simp⟩
  rw [heq]; exact hf (R₁ - b) (R₁ - a) (by omega)

lemma interval_image_sub1 (K a b : ℕ) (hb : b ≤ K) :
    IsUnionOfIntervals 2 ((Finset.univ.filter fun i : Fin K => a ≤ i.1 ∧ i.1 < b).image (subIdx1 K)) := by
  have heq : ((Finset.univ.filter fun i : Fin K => a ≤ i.1 ∧ i.1 < b).image (subIdx1 K)) =
      Finset.univ.filter fun x : Fin (2 * K) => a ≤ x.1 ∧ x.1 < b := by
    ext x; simp only [subIdx1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, h, rfl⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨x.1, lt_of_lt_of_le h2 hb⟩, ⟨h1, h2⟩, Fin.ext rfl⟩
  rw [heq]; exact isUnionOfIntervals_mono (by decide : 1 ≤ 2) (isUnionOfIntervals_one_interval a b (by omega))

lemma interval_image_sub2 (K a b : ℕ) (hb : b ≤ K) :
    IsUnionOfIntervals 2 ((Finset.univ.filter fun i : Fin K => a ≤ i.1 ∧ i.1 < b).image (subIdx2 K)) := by
  have heq : ((Finset.univ.filter fun i : Fin K => a ≤ i.1 ∧ i.1 < b).image (subIdx2 K)) =
      Finset.univ.filter fun x : Fin (2 * K) => K + a ≤ x.1 ∧ x.1 < K + b := by
    ext x; simp only [subIdx2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, h, rfl⟩; dsimp; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨x.1 - K, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
  rw [heq]; exact isUnionOfIntervals_mono (by decide : 1 ≤ 2) (isUnionOfIntervals_one_interval (K + a) (K + b) (by omega))

lemma interval_image_sub3 (K r : ℕ) (hr : r ≤ K) (a b : ℕ) (hb : b ≤ 2 * (K - r)) :
    IsUnionOfIntervals 2 ((Finset.univ.filter fun i : Fin (2 * (K - r)) => a ≤ i.1 ∧ i.1 < b).image (subIdx3 K r hr)) := by
  have heq : ((Finset.univ.filter fun i : Fin (2 * (K - r)) => a ≤ i.1 ∧ i.1 < b).image (subIdx3 K r hr)) =
      (Finset.univ.filter fun x : Fin (2 * K) => a ≤ x.1 ∧ x.1 < min b (K - r)) ∪
      (Finset.univ.filter fun x : Fin (2 * K) => K + r + (a - (K - r)) ≤ x.1 ∧ x.1 < K + r + (b - (K - r))) := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      unfold subIdx3; split_ifs with hlt
      · left; dsimp; omega
      · right; dsimp; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have h2' : x.1 < b ∧ x.1 < K - r := lt_min_iff.mp h2
        exact ⟨⟨x.1, by omega⟩, ⟨h1, h2'.1⟩, by unfold subIdx3; rw [dite_eq_left h2'.2]⟩
      · have := x.2
        refine ⟨⟨K - r + (x.1 - (K + r)), by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
        unfold subIdx3; rw [dite_eq_right (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
  rw [heq]
  exact isUnionOfIntervals_union (isUnionOfIntervals_one_interval a (min b (K - r)) (by omega))
    (isUnionOfIntervals_one_interval (K + r + (a - (K - r))) (K + r + (b - (K - r))) (by omega))

/-! ### 3. Run-Start Span Mapping & Unlit-Avoiding Pattern (2) Bridge -/

lemma runStart_mem_span {α : Type*} [DecidableEq α] {R : ℕ} (v : Fin R → α)
    {a b : Fin (compressWord v).1} (_hab : a ≤ b) {k : Fin R}
    (hk1 : (runStarts v).orderEmbOfFin rfl a ≤ k) (hk2 : k ≤ (runStarts v).orderEmbOfFin rfl b) :
    ∃ r : Fin (compressWord v).1, a ≤ r ∧ r ≤ b ∧ v k = (compressWord v).2 r := by
  let emb := (runStarts v).orderEmbOfFin rfl
  let S := (runStarts v).filter fun s => s ≤ k
  have ha_in : emb a ∈ S := Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem (runStarts v) rfl a, hk1⟩
  have hSne : S.Nonempty := ⟨emb a, ha_in⟩
  set s := S.max' hSne
  have hs_in : s ∈ runStarts v := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1
  have hs_le_k : s ≤ k := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have ha_le_s : emb a ≤ s := Finset.le_max' S (emb a) ha_in
  have hvk : v k = v s := by
    have hno : ∀ j : Fin R, s < j → j ≤ k → j ∉ runStarts v := fun j h1 h2 hj =>
      not_lt.mpr (Finset.le_max' S j (Finset.mem_filter.mpr ⟨hj, h2⟩)) h1
    have hind : ∀ (m : ℕ) (hm : m < R), s ≤ ⟨m, hm⟩ →
        (∀ j : Fin R, s < j → j ≤ ⟨m, hm⟩ → j ∉ runStarts v) → v ⟨m, hm⟩ = v s := by
      intro m
      induction m with
      | zero =>
        intro hm hle _
        have hs0 : s = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hle)
        rw [hs0]
      | succ m ih =>
        intro hm hle hno'
        by_cases heq : s.1 = m + 1
        · rw [show s = ⟨m + 1, hm⟩ from Fin.ext heq]
        · have hle' : s ≤ ⟨m, by omega⟩ := by show s.1 ≤ m; have : s.1 ≤ m + 1 := hle; omega
          have hprev := ih (by omega) hle' (fun j h1 h2 => hno' j h1 (le_trans h2 (by show m ≤ m + 1; omega)))
          have hnot : (⟨m + 1, hm⟩ : Fin R) ∉ runStarts v :=
            hno' ⟨m + 1, hm⟩ (by show s.1 < m + 1; have : s.1 ≤ m + 1 := hle; omega) le_rfl
          have hbit : runChangeBits v ⟨m + 1, hm⟩ ≠ true := fun ht => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
          unfold runChangeBits at hbit; rw [dite_eq_right (Nat.succ_ne_zero m)] at hbit
          have hveq : v ⟨m + 1, hm⟩ = v ⟨m, by omega⟩ := by by_contra hne; exact hbit (decide_eq_true (by simpa using hne))
          exact hveq.trans hprev
    exact hind k.1 k.2 hs_le_k hno
  have hrng : s ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hs_in
  obtain ⟨r, hr⟩ := hrng
  refine ⟨r, emb.le_iff_le.mp (hr.symm ▸ ha_le_s), emb.le_iff_le.mp (hr.symm ▸ le_trans hs_le_k hk2), ?_⟩
  rw [hvk, ← hr]; rfl

/-- Avoiding `≤ U_max` unlit indices in an increasing Pattern (2) configuration and applying
`pilatte_lemma_12_16_unified`. -/
lemma tri_of_unp_pat2_inc {J' R : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hRH₀ : (R : ℝ) < H₀)
    {H_max L U_max m₀ m₁ s_tri : ℕ} {j : Fin J'}
    {S' L' U' : Finset (Fin R × Fin J')} {u' : Fin R → ℤ}
    (hHm' : ∀ i : Fin R, (u' i).natAbs ≤ H_max) (hu' : InRedRSL P L S' L' u')
    (hpt' : ∀ ij : Fin R × Fin J', ij ∈ S' ∨ ij ∈ L' ∨ ij ∈ U') (hU' : U'.card ≤ U_max)
    (hs : 1 ≤ s_tri) (hRL : 4 * R ≤ s_tri * L) (hm1 : 20 * s_tri ^ 2 ≤ m₁)
    (hm0 : (2 * U_max + 1) * (m₁ + 2) + 2 * U_max ≤ m₀)
    (x : Fin (m₀ + 1) → Fin R) (z : Fin m₀ → Fin R) (y : Fin (m₀ + 1) → Fin R)
    (hxz : ∀ i : Fin m₀, x i.castSucc < z i ∧ z i < x i.succ)
    (hy : StrictMono y ∨ StrictAnti y)
    (hdisj : (∀ a b, x a < y b) ∨ (∀ a b, y b < x a))
    (hm : ∀ i : Fin (m₀ + 1), dPrime P (u' (x i)) j = dPrime P (u' (y i)) j)
    (hqi : ∀ (i : Fin m₀) (k : Fin R),
      (x 0 ≤ k ∧ k ≤ x i.castSucc ∨ min (y 0) (y i.succ) ≤ k ∧ k ≤ max (y 0) (y i.succ)) →
      ¬ (dPrime P (u' (z i)) j ∣ (u' k).natAbs))
    (hpi : ∀ (i : Fin m₀) (k : Fin R), x 0 ≤ k → k ≤ z i →
      ¬ (dPrime P (u' (x i.succ)) j ∣ (u' k).natAbs)) :
    SatisfiesTriangularSystemWith P (concatNeg u') 2 (s_tri / 4) (R * H_max) := by
  classical
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i => lt_trans (hxz i).1 (hxz i).2
  let Bx := Finset.univ.filter fun i : Fin m₀ => ∃ a ∈ U', x i.castSucc ≤ a.1 ∧ a.1 < x i.succ
  let By := Finset.univ.filter fun i : Fin m₀ =>
    ∃ a ∈ U', min (y i.castSucc) (y i.succ) ≤ a.1 ∧ a.1 < max (y i.castSucc) (y i.succ)
  have hBx_le : Bx.card ≤ U_max := by
    have hex : ∀ i ∈ Bx, ∃ a ∈ U', x i.castSucc ≤ a.1 ∧ a.1 < x i.succ := fun i hi => (Finset.mem_filter.mp hi).2
    let pk : Fin m₀ → Fin R × Fin J' := fun i => if h : i ∈ Bx then Classical.choose (hex i h) else (x 0, j)
    have hinj : Set.InjOn pk ↑Bx := by
      intro i₁ h1 i₂ h2 heq
      have h1' : i₁ ∈ Bx := Finset.mem_coe.mp h1
      have h2' : i₂ ∈ Bx := Finset.mem_coe.mp h2
      have ha : Classical.choose (hex i₁ h1') = Classical.choose (hex i₂ h2') := by
        dsimp only [pk] at heq; rwa [dite_eq_left h1', dite_eq_left h2'] at heq
      have s1 := (Classical.choose_spec (hex i₁ h1')).2; rw [ha] at s1
      have s2 := (Classical.choose_spec (hex i₂ h2')).2
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt.mpr (le_trans (hx_mono.monotone (show i₁.succ ≤ i₂.castSucc from hlt)) s2.1) s1.2
      · exact not_lt.mpr (le_trans (hx_mono.monotone (show i₂.succ ≤ i₁.castSucc from hgt)) s1.1) s2.2
    have hsub : Bx.image pk ⊆ U' := fun a ha => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; dsimp only [pk]; rw [dite_eq_left hi]
      exact (Classical.choose_spec (hex i hi)).1
    exact le_trans (Finset.card_image_of_injOn hinj ▸ Finset.card_le_card hsub) hU'
  have hBy_le : By.card ≤ U_max := by
    have hex : ∀ i ∈ By, ∃ a ∈ U', min (y i.castSucc) (y i.succ) ≤ a.1 ∧ a.1 < max (y i.castSucc) (y i.succ) :=
      fun i hi => (Finset.mem_filter.mp hi).2
    let pk : Fin m₀ → Fin R × Fin J' := fun i => if h : i ∈ By then Classical.choose (hex i h) else (y 0, j)
    have hinj : Set.InjOn pk ↑By := by
      intro i₁ h1 i₂ h2 heq
      have h1' : i₁ ∈ By := Finset.mem_coe.mp h1
      have h2' : i₂ ∈ By := Finset.mem_coe.mp h2
      have ha : Classical.choose (hex i₁ h1') = Classical.choose (hex i₂ h2') := by
        dsimp only [pk] at heq; rwa [dite_eq_left h1', dite_eq_left h2'] at heq
      have s1 := (Classical.choose_spec (hex i₁ h1')).2; rw [ha] at s1
      have s2 := (Classical.choose_spec (hex i₂ h2')).2
      set c := (Classical.choose (hex i₂ h2')).1
      change min (y i₁.castSucc) (y i₁.succ) ≤ c ∧ c < max (y i₁.castSucc) (y i₁.succ) at s1
      change min (y i₂.castSucc) (y i₂.succ) ≤ c ∧ c < max (y i₂.castSucc) (y i₂.succ) at s2
      by_contra hne; rcases hy with hym | hya
      · rw [min_eq_left (hym (show i₁.castSucc < i₁.succ from Fin.castSucc_lt_succ)).le,
            max_eq_right (hym (show i₁.castSucc < i₁.succ from Fin.castSucc_lt_succ)).le] at s1
        rw [min_eq_left (hym (show i₂.castSucc < i₂.succ from Fin.castSucc_lt_succ)).le,
            max_eq_right (hym (show i₂.castSucc < i₂.succ from Fin.castSucc_lt_succ)).le] at s2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact not_lt.mpr (le_trans (hym.monotone (show i₁.succ ≤ i₂.castSucc from hlt)) s2.1) s1.2
        · exact not_lt.mpr (le_trans (hym.monotone (show i₂.succ ≤ i₁.castSucc from hgt)) s1.1) s2.2
      · rw [min_eq_right (hya (show i₁.castSucc < i₁.succ from Fin.castSucc_lt_succ)).le,
            max_eq_left (hya (show i₁.castSucc < i₁.succ from Fin.castSucc_lt_succ)).le] at s1
        rw [min_eq_right (hya (show i₂.castSucc < i₂.succ from Fin.castSucc_lt_succ)).le,
            max_eq_left (hya (show i₂.castSucc < i₂.succ from Fin.castSucc_lt_succ)).le] at s2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact not_lt.mpr (le_trans (hya.antitone (show i₁.succ ≤ i₂.castSucc from hlt)) s1.1) s2.2
        · exact not_lt.mpr (le_trans (hya.antitone (show i₂.succ ≤ i₁.castSucc from hgt)) s2.1) s1.2
    have hsub : By.image pk ⊆ U' := fun a ha => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; dsimp only [pk]; rw [dite_eq_left hi]
      exact (Classical.choose_spec (hex i hi)).1
    exact le_trans (Finset.card_image_of_injOn hinj ▸ Finset.card_le_card hsub) hU'
  let Bxy := Bx ∪ By
  have hBxy_le : Bxy.card ≤ 2 * U_max := le_trans (Finset.card_union_le _ _) (by omega)
  have hcond : (Bxy.card + 1) * (m₁ + 2) + Bxy.card ≤ m₀ := by nlinarith
  obtain ⟨a₀, ha₀, hclean⟩ := exists_clean_subinterval Bxy (m₁ + 2) hcond
  let x' : Fin (m₁ + 1) → Fin R := fun k => x ⟨a₀ + 1 + k.1, by have := k.2; omega⟩
  let z' : Fin m₁ → Fin R := fun i => z ⟨a₀ + 1 + i.1, by have := i.2; omega⟩
  let y' : Fin (m₁ + 1) → Fin R := fun k => y ⟨a₀ + 1 + k.1, by have := k.2; omega⟩
  refine pilatte_lemma_12_16_unified hP hRH₀ hHm' hu' hs hm1 hRL x' z' y'
    (fun i => hxz ⟨a₀ + 1 + i.1, by have := i.2; omega⟩)
    (hy.imp (fun h a b hab => h (by show a₀ + 1 + a.1 < a₀ + 1 + b.1; exact Nat.add_lt_add_left hab _))
      (fun h a b hab => h (by show a₀ + 1 + a.1 < a₀ + 1 + b.1; exact Nat.add_lt_add_left hab _)))
    (hdisj.imp (fun h a b => h _ _) (fun h a b => h _ _))
    (fun i => hm _)
    (fun i k hk => hqi ⟨a₀ + 1 + i.1, by have := i.2; omega⟩ k (by
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨le_trans (hx_mono.monotone (Fin.zero_le _)) h1, h2⟩
      · right; rcases hy with hym | hya
        · rw [min_eq_left (hym.monotone (by show a₀ + 1 + 0 ≤ a₀ + 1 + i.succ.1; omega))] at h1
          rw [max_eq_right (hym.monotone (by show a₀ + 1 + 0 ≤ a₀ + 1 + i.succ.1; omega))] at h2
          rw [min_eq_left (hym.monotone (Fin.zero_le _)), max_eq_right (hym.monotone (Fin.zero_le _))]
          exact ⟨le_trans (hym.monotone (Fin.zero_le _)) h1, h2⟩
        · rw [min_eq_right (hya.antitone (by show a₀ + 1 + 0 ≤ a₀ + 1 + i.succ.1; omega))] at h1
          rw [max_eq_left (hya.antitone (by show a₀ + 1 + 0 ≤ a₀ + 1 + i.succ.1; omega))] at h2
          rw [min_eq_right (hya.antitone (Fin.zero_le _)), max_eq_left (hya.antitone (Fin.zero_le _))]
          exact ⟨h1, le_trans h2 (hya.antitone (Fin.zero_le _))⟩))
    (fun i k h1 h2 => hpi ⟨a₀ + 1 + i.1, by have := i.2; omega⟩ k
      (le_trans (hx_mono.monotone (Fin.zero_le _)) h1) h2)
    (fun k j' hk => by
      rcases hpt' (k, j') with hS | hL | hU
      · exact Or.inl hS
      · exact Or.inr hL
      · exfalso
        rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
        · let Sx := Finset.univ.filter fun t : Fin (m₁ + 1) => x' t ≤ k
          have hne : Sx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
          set tm := Sx.max' hne
          have hle : x' tm ≤ k := (Finset.mem_filter.mp (Finset.max'_mem Sx hne)).2
          have hlt : k < x ⟨a₀ + 1 + tm.1 + 1, by have := tm.2; omega⟩ := by
            by_cases hlast : tm.1 < m₁
            · by_contra hge; push Not at hge
              have := Finset.le_max' Sx ⟨tm.1 + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
              have : tm.1 + 1 ≤ tm.1 := this; omega
            · have htm : tm.1 = m₁ := by have := tm.2; omega
              exact lt_of_le_of_lt hk2 (hx_mono (by simp only [Fin.lt_def, Fin.val_last]; omega))
          apply hclean ⟨1 + tm.1, by have := tm.2; omega⟩
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (k, j'), hU, ?_, ?_⟩)
          · convert hle using 2; exact Fin.ext (by dsimp; omega)
          · convert hlt using 2; exact Fin.ext (by dsimp; omega)
        · rcases hy with hym | hya
          · rw [min_eq_left (hym.monotone (by show a₀ + 1 + 0 ≤ a₀ + 1 + m₁; omega))] at hk1
            rw [max_eq_right (hym.monotone (by show a₀ + 1 + 0 ≤ a₀ + 1 + m₁; omega))] at hk2
            let Sy := Finset.univ.filter fun t : Fin (m₁ + 1) => y' t ≤ k
            have hne : Sy.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
            set tm := Sy.max' hne
            have hle : y' tm ≤ k := (Finset.mem_filter.mp (Finset.max'_mem Sy hne)).2
            have hlt : k < y ⟨a₀ + 1 + tm.1 + 1, by have := tm.2; omega⟩ := by
              by_cases hlast : tm.1 < m₁
              · by_contra hge; push Not at hge
                have := Finset.le_max' Sy ⟨tm.1 + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
                have : tm.1 + 1 ≤ tm.1 := this; omega
              · have htm : tm.1 = m₁ := by have := tm.2; omega
                exact lt_of_le_of_lt hk2 (hym (by simp only [Fin.lt_def, Fin.val_last]; omega))
            apply hclean ⟨1 + tm.1, by have := tm.2; omega⟩
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (k, j'), hU, ?_, ?_⟩)
            · rw [min_eq_left (hym Fin.castSucc_lt_succ).le]; convert hle using 2; exact Fin.ext (by dsimp; omega)
            · rw [max_eq_right (hym Fin.castSucc_lt_succ).le]; convert hlt using 2; exact Fin.ext (by dsimp; omega)
          · rw [min_eq_right (hya.antitone (by show a₀ + 1 + 0 ≤ a₀ + 1 + m₁; omega))] at hk1
            rw [max_eq_left (hya.antitone (by show a₀ + 1 + 0 ≤ a₀ + 1 + m₁; omega))] at hk2
            let Sy := Finset.univ.filter fun t : Fin (m₁ + 1) => y' t ≤ k
            have hne : Sy.Nonempty := ⟨Fin.last m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
            set tm := Sy.min' hne
            have hle : y' tm ≤ k := (Finset.mem_filter.mp (Finset.min'_mem Sy hne)).2
            have hlt : k < y ⟨a₀ + tm.1, by have := tm.2; omega⟩ := by
              by_cases h0 : 0 < tm.1
              · by_contra hge; push Not at hge
                have := Finset.min'_le Sy ⟨tm.1 - 1, by have := tm.2; omega⟩
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hge using 2; exact Fin.ext (by dsimp; omega)⟩)
                have : tm.1 ≤ tm.1 - 1 := this; omega
              · have htm : tm.1 = 0 := by omega
                exact lt_of_le_of_lt hk2 (hya (by simp only [Fin.lt_def, Fin.val_zero]; omega))
            apply hclean ⟨tm.1, by have := tm.2; omega⟩
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (k, j'), hU, ?_, ?_⟩)
            · rw [min_eq_right (hya Fin.castSucc_lt_succ).le]; convert hle using 2; exact Fin.ext (by dsimp; omega)
            · rw [max_eq_left (hya Fin.castSucc_lt_succ).le]; convert hlt using 2; exact Fin.ext rfl)

/-- Concrete non-vacuity witness for `liftConcatEmb` and `subIdx3_strictMono`. -/
example : StrictMono (subIdx3 3 1 (by decide)) ∧ liftConcatEmb (subIdx1 2) ⟨3, by decide⟩ = ⟨5, by decide⟩ :=
  ⟨subIdx3_strictMono 3 1 (by decide), by decide⟩

end

end BallotBessel.PilatteTrace
