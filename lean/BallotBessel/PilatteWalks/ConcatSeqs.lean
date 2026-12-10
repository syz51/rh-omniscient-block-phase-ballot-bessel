/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.PrimeColoringAndBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequence Concatenation (`concatFinSeqs`) and Excluded-Prime Template Counting

Shared infrastructure used by both Pilatte Lemma 13.5 (`SieveTemplateCount`) and
Pilatte Lemma 13.6 / Lemma 9.4(4) (`SieveRemainder`):
- `flatSlice`, `lenOffset`, `lenOffset_add_le`, `lenOffset_mono`, `exists_slot_of_lt_sum`,
- `concatFinSeqs`, `flatSlice_concatFinSeqs`, `concatFinSeqs_mem`, `dStarSet_concatFinSeqs`,
- `sum_prod_inv_sdiff_le`: template-counting bound for `∑_{u ∈ U_set} ∏_{p ∈ dStarSet P u \ P'} 1/p`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-- Slice a flattened tuple `u : Fin M → ℤ` using offset `off` and length `len`. -/
def flatSlice {M : ℕ} (u : Fin M → ℤ) (off len : ℕ) (h : off + len ≤ M) : Fin len → ℤ :=
  fun i => u ⟨off + i.1, by have := i.2; omega⟩

/-- Prefix sum of lengths `∑_{s < t} ℓ s` for `ℓ : Fin T → ℕ`. -/
def lenOffset {T : ℕ} (ℓ : Fin T → ℕ) (t : Fin T) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.1 < t.1), ℓ s

lemma lenOffset_add_le {T : ℕ} (ℓ : Fin T → ℕ) (t : Fin T) :
    lenOffset ℓ t + ℓ t ≤ ∑ s : Fin T, ℓ s := by
  unfold lenOffset
  have hnot : t ∉ Finset.univ.filter (fun s : Fin T => s.1 < t.1) := by simp
  rw [add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

lemma lenOffset_mono {T : ℕ} (ℓ : Fin T → ℕ) {s t : Fin T} (hst : s < t) :
    lenOffset ℓ s + ℓ s ≤ lenOffset ℓ t := by
  unfold lenOffset
  have hnot : s ∉ Finset.univ.filter (fun u : Fin T => u.1 < s.1) := by simp
  rw [add_comm, ← Finset.sum_insert hnot]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with rfl | hlt
    · exact hst
    · exact lt_trans hlt hst
  · intro _ _ _; exact Nat.zero_le _

/-- Concatenate `T` sequences `dseq t : Fin (ℓ t) → ℤ` into a single sequence on `Fin (∑ t, ℓ t)`. -/
def concatFinSeqs {T : ℕ} (ℓ : Fin T → ℕ) (dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ) :
    Fin (∑ t : Fin T, ℓ t) → ℤ := fun i =>
  if h : ∃ t : Fin T, lenOffset ℓ t ≤ i.1 ∧ i.1 < lenOffset ℓ t + ℓ t then
    let t := Classical.choose h
    have ht1 : lenOffset ℓ t ≤ i.1 := (Classical.choose_spec h).1
    have ht2 : i.1 < lenOffset ℓ t + ℓ t := (Classical.choose_spec h).2
    dseq t ⟨i.1 - lenOffset ℓ t, by omega⟩
  else 0

lemma exists_slot_of_lt_sum {T : ℕ} (ℓ : Fin T → ℕ) (i : Fin (∑ t : Fin T, ℓ t)) :
    ∃ t : Fin T, lenOffset ℓ t ≤ i.1 ∧ i.1 < lenOffset ℓ t + ℓ t := by
  let S := Finset.univ.filter (fun t : Fin T => i.1 < lenOffset ℓ t + ℓ t)
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ t : Fin T, lenOffset ℓ t + ℓ t ≤ i.1 := by
      intro t; by_contra hlt; push Not at hlt
      have : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hsum_le : ∑ t : Fin T, ℓ t ≤ i.1 := by
      cases T with
      | zero => simp at i; exact Fin.elim0 i
      | succ T' =>
        have hlast := hall ⟨T', Nat.lt_succ_self T'⟩
        have heq : lenOffset ℓ ⟨T', Nat.lt_succ_self T'⟩ + ℓ ⟨T', Nat.lt_succ_self T'⟩ =
            ∑ t : Fin (T' + 1), ℓ t := by
          unfold lenOffset
          have hnot : (⟨T', Nat.lt_succ_self T'⟩ : Fin (T' + 1)) ∉
              Finset.univ.filter (fun s : Fin (T' + 1) => s.1 < T') := by simp
          rw [add_comm, ← Finset.sum_insert hnot]
          congr 1; ext s; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.ext_iff, iff_true]; have := s.2; omega
        omega
    exact absurd hsum_le (not_le.mpr i.2)
  set t₀ := S.min' hSne
  have ht₀_lt : i.1 < lenOffset ℓ t₀ + ℓ t₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have ht₀_le : lenOffset ℓ t₀ ≤ i.1 := by
    by_cases h0 : t₀.1 = 0
    · have hoff0 : lenOffset ℓ t₀ = 0 := by
        unfold lenOffset; apply Finset.sum_eq_zero; intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs; omega
      omega
    · set prev : Fin T := ⟨t₀.1 - 1, by have := t₀.2; omega⟩
      have hprev_not : prev ∉ S := fun hp => by
        have hle := Finset.min'_le S prev hp
        change prev.1 ≥ t₀.1 at hle
        dsimp [prev] at hle; omega
      have hprev_le : lenOffset ℓ prev + ℓ prev ≤ i.1 := by
        by_contra hlt; push Not at hlt
        exact hprev_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have heq : lenOffset ℓ prev + ℓ prev = lenOffset ℓ t₀ := by
        unfold lenOffset
        have hnot : prev ∉ Finset.univ.filter (fun s : Fin T => s.1 < prev.1) := by simp
        rw [add_comm, ← Finset.sum_insert hnot]
        congr 1; ext s; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff, prev]; omega
      omega
  exact ⟨t₀, ht₀_le, ht₀_lt⟩

lemma flatSlice_concatFinSeqs {T : ℕ} (ℓ : Fin T → ℕ) (dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ)
    (t : Fin T) :
    flatSlice (concatFinSeqs ℓ dseq) (lenOffset ℓ t) (ℓ t) (lenOffset_add_le ℓ t) = dseq t := by
  funext j
  unfold flatSlice concatFinSeqs
  have hjlt : j.1 < ℓ t := j.2
  have hex : ∃ s : Fin T, lenOffset ℓ s ≤ lenOffset ℓ t + j.1 ∧
      lenOffset ℓ t + j.1 < lenOffset ℓ s + ℓ s := ⟨t, Nat.le_add_right _ _, by omega⟩
  rw [dite_eq_left hex]
  have hs1 : lenOffset ℓ (Classical.choose hex) ≤ lenOffset ℓ t + j.1 := (Classical.choose_spec hex).1
  have hs2 : lenOffset ℓ t + j.1 < lenOffset ℓ (Classical.choose hex) + ℓ (Classical.choose hex) :=
    (Classical.choose_spec hex).2
  have hst : Classical.choose hex = t := by
    rcases lt_trichotomy (Classical.choose hex) t with hlt | heq | hgt
    · have := lenOffset_mono ℓ hlt; omega
    · exact heq
    · have := lenOffset_mono ℓ hgt; omega
  have hd_eq : ∀ (s : Fin T) (h : s = t) (k : ℕ) (hk : k < ℓ s), k = j.1 → dseq s ⟨k, hk⟩ = dseq t j := by
    intro s h k hk hkj; subst h; congr 1; exact Fin.ext hkj
  exact hd_eq (Classical.choose hex) hst _ _ (by dsimp; rw [hst]; omega)

lemma concatFinSeqs_mem {J' T : ℕ} {P : Fin J' → Finset ℕ}
    (ℓ : Fin T → ℕ) (dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ)
    (hd : ∀ t i, dseq t i ∈ signedPrimeProducts P) (i : Fin (∑ t : Fin T, ℓ t)) :
    concatFinSeqs ℓ dseq i ∈ signedPrimeProducts P := by
  unfold concatFinSeqs
  have hex := exists_slot_of_lt_sum ℓ i
  rw [dite_eq_left hex]
  exact hd _ _

lemma dStarSet_concatFinSeqs {J' T : ℕ} (P : Fin J' → Finset ℕ)
    (ℓ : Fin T → ℕ) (dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ) :
    dStarSet P (concatFinSeqs ℓ dseq) = Finset.univ.biUnion fun t => dStarSet P (dseq t) := by
  ext p; simp only [dStarSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, Prod.exists]
  constructor
  · rintro ⟨i, j, rfl⟩
    have hex := exists_slot_of_lt_sum ℓ i
    have ht1 : lenOffset ℓ (Classical.choose hex) ≤ i.1 := (Classical.choose_spec hex).1
    have ht2 : i.1 < lenOffset ℓ (Classical.choose hex) + ℓ (Classical.choose hex) :=
      (Classical.choose_spec hex).2
    refine ⟨Classical.choose hex, ⟨i.1 - lenOffset ℓ (Classical.choose hex), by omega⟩, j, ?_⟩
    unfold concatFinSeqs; rw [dite_eq_left hex]
  · rintro ⟨t, k, j, rfl⟩
    refine ⟨⟨lenOffset ℓ t + k.1, by have := lenOffset_add_le ℓ t; have := k.2; omega⟩, j, ?_⟩
    have hfl := congrFun (flatSlice_concatFinSeqs ℓ dseq t) k
    dsimp only [flatSlice] at hfl
    rw [hfl]

private lemma dSign_eq_of_decide_nonneg {x y : ℤ} (h : decide (0 ≤ x) = decide (0 ≤ y)) :
    dSign x = dSign y := by
  unfold dSign
  have hiff : 0 ≤ x ↔ 0 ≤ y := by simpa using h
  split_ifs with hx hy hy
  · rfl
  · exact False.elim (hy (hiff.mp hx))
  · exact False.elim (hx (hiff.mpr hy))
  · rfl

/-- Template counting bound for a fixed length `M`:
for any finite set `U_set ⊆ (±D)^M` and any finite prime set `P'`,
`∑ u ∈ U_set, ∏ p ∈ dStarSet P u \ P', 1/p ≤ 2^M * (M * J' + 1)^{M * J'} * 2^{M * J'} * (P'.card + 1)^{M * J'} * (max 1 V)^{M * J'}`. -/
theorem sum_prod_inv_sdiff_le {J' M : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (P' : Finset ℕ)
    (U_set : Finset (Fin M → ℤ)) (hU : ∀ u ∈ U_set, ∀ i, u i ∈ signedPrimeProducts P) :
    ∑ u ∈ U_set, ∏ p ∈ dStarSet P u \ P', (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ M * ((M * J' + 1 : ℕ) : ℝ) ^ (M * J') * (2 : ℝ) ^ (M * J') *
        ((P'.card + 1 : ℕ) : ℝ) ^ (M * J') * (max 1 V) ^ (M * J') := by
  classical
  have hmax1 : 1 ≤ max 1 V := le_max_left 1 V
  by_cases hMJ : M * J' = 0
  · have hcard : U_set.card ≤ 2 ^ M := by
      have hinj : Set.InjOn (fun (u : Fin M → ℤ) => fun i : Fin M => decide (0 ≤ u i))
          (U_set : Set (Fin M → ℤ)) := by
        intro u₁ hu₁ u₂ hu₂ heq
        funext i
        apply signed_eq_of_dSign_and_dPrime hP (hU u₁ hu₁ i) (hU u₂ hu₂ i)
          (dSign_eq_of_decide_nonneg (congrFun heq i))
        intro j; exfalso; have := i.2; have := j.2; nlinarith
      calc U_set.card = (U_set.image (fun u i => decide (0 ≤ u i))).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin M → Bool) := Finset.card_le_univ _
        _ = 2 ^ M := by simp
    have hstar0 : ∀ u ∈ U_set, dStarSet P u = ∅ := by
      intro u _; ext p; simp only [dStarSet, Finset.mem_image, Finset.notMem_empty, iff_false, not_exists]
      intro ⟨i, j⟩ _; have := i.2; have := j.2; nlinarith
    calc ∑ u ∈ U_set, ∏ p ∈ dStarSet P u \ P', (1 / (p : ℝ))
        = ∑ _u ∈ U_set, (1 : ℝ) := Finset.sum_congr rfl fun u hu => by rw [hstar0 u hu]; simp
      _ = (U_set.card : ℝ) := by simp
      _ ≤ (2 : ℝ) ^ M := by exact_mod_cast hcard
      _ = (2 : ℝ) ^ M * ((M * J' + 1 : ℕ) : ℝ) ^ (M * J') * (2 : ℝ) ^ (M * J') *
            ((P'.card + 1 : ℕ) : ℝ) ^ (M * J') * (max 1 V) ^ (M * J') := by simp [hMJ]
  · let C := Fin (M * J')
    let Tpl := (Fin M → Bool) × (Fin M × Fin J' → C) × Finset C × (C → Option {p : ℕ // p ∈ P'})
    let tplOf : (Fin M → ℤ) → Tpl := fun u =>
      let col := primeColoring P u
      let used := Finset.univ.image col
      let E := used.filter (fun c => colorPrime P col u c ∈ P')
      let phi : C → Option {p : ℕ // p ∈ P'} := fun c =>
        if h : colorPrime P col u c ∈ P' then some ⟨colorPrime P col u c, h⟩ else none
      (fun i => decide (0 ≤ u i), col, E, phi)
    rw [← Finset.sum_fiberwise_of_maps_to (g := tplOf) (t := U_set.image tplOf)
      (fun u hu => Finset.mem_image_of_mem tplOf hu)]
    have hfib : ∀ tpl ∈ U_set.image tplOf,
        ∑ u ∈ U_set.filter (fun u => tplOf u = tpl), ∏ p ∈ dStarSet P u \ P', (1 / (p : ℝ)) ≤
          (max 1 V) ^ (M * J') := by
      intro ⟨σ, col, E, phi⟩ _
      let fib := U_set.filter (fun u => tplOf u = (σ, col, E, phi))
      let used := Finset.univ.image col
      let E' := used \ E
      let blkSet : C → Finset ℕ := fun c =>
        if hc : c ∈ E' then P (colorBlock col c (Finset.mem_sdiff.mp hc).1) else {0}
      let gOf : (Fin M → ℤ) → (C → ℕ) := fun u c =>
        if c ∈ E' then colorPrime P col u c else 0
      have hg_mem : ∀ u ∈ fib, gOf u ∈ Fintype.piFinset blkSet := by
        intro u hu
        have hu_U := (Finset.mem_filter.mp hu).1
        rw [Fintype.mem_piFinset]; intro c; dsimp only [gOf, blkSet]
        split_ifs with hcE'
        · have hc_used := (Finset.mem_sdiff.mp hcE').1
          unfold colorPrime colorBlock
          rw [dite_eq_left hc_used]
          exact (prime_dvd_natAbs_unique hP (hU u hu_U _) _).1
        · exact Finset.mem_singleton_self 0
      have hg_inj : Set.InjOn gOf (fib : Set (Fin M → ℤ)) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hu₁_U := (Finset.mem_filter.mp hu₁).1
        have hu₂_U := (Finset.mem_filter.mp hu₂).1
        have h1_eq := (Finset.mem_filter.mp hu₁).2
        have h2_eq := (Finset.mem_filter.mp hu₂).2
        have hσ1 : (fun i => decide (0 ≤ u₁ i)) = σ := congrArg Prod.fst h1_eq
        have hσ2 : (fun i => decide (0 ≤ u₂ i)) = σ := congrArg Prod.fst h2_eq
        have hcol1 : primeColoring P u₁ = col := congrArg (fun x => x.2.1) h1_eq
        have hcol2 : primeColoring P u₂ = col := congrArg (fun x => x.2.1) h2_eq
        have hE1 : used.filter (fun c => colorPrime P col u₁ c ∈ P') = E := by
          have := congrArg (fun x => x.2.2.1) h1_eq; dsimp only [tplOf] at this; rwa [hcol1] at this
        have hphi1 : (fun c => if h : colorPrime P col u₁ c ∈ P' then some ⟨colorPrime P col u₁ c, h⟩ else none) = phi := by
          have := congrArg (fun x => x.2.2.2) h1_eq; dsimp only [tplOf] at this; rwa [hcol1] at this
        have hphi2 : (fun c => if h : colorPrime P col u₂ c ∈ P' then some ⟨colorPrime P col u₂ c, h⟩ else none) = phi := by
          have := congrArg (fun x => x.2.2.2) h2_eq; dsimp only [tplOf] at this; rwa [hcol2] at this
        funext i
        apply signed_eq_of_dSign_and_dPrime hP (hU u₁ hu₁_U i) (hU u₂ hu₂_U i)
          (dSign_eq_of_decide_nonneg (congrFun (hσ1.trans hσ2.symm) i))
        intro j
        set c := col (i, j)
        have hc_used : c ∈ used := Finset.mem_image_of_mem col (Finset.mem_univ (i, j))
        have hp1 : dPrime P (u₁ i) j = colorPrime P col u₁ c :=
          (colorPrime_eq_dPrime P hcol1 (i, j)).symm
        have hp2 : dPrime P (u₂ i) j = colorPrime P col u₂ c :=
          (colorPrime_eq_dPrime P hcol2 (i, j)).symm
        rw [hp1, hp2]
        by_cases hcE : c ∈ E
        · have hcF : c ∈ used.filter (fun c => colorPrime P col u₁ c ∈ P') := hE1.symm ▸ hcE
          have h1P' : colorPrime P col u₁ c ∈ P' := (Finset.mem_filter.mp hcF).2
          have hp_eq := congrFun (hphi1.trans hphi2.symm) c
          rw [dite_eq_left h1P'] at hp_eq
          by_cases h2P' : colorPrime P col u₂ c ∈ P'
          · rw [dite_eq_left h2P'] at hp_eq
            injection hp_eq with hsub; exact congrArg Subtype.val hsub
          · rw [dite_eq_right h2P'] at hp_eq
            exact False.elim (Option.some_ne_none _ hp_eq)
        · have hcE' : c ∈ E' := Finset.mem_sdiff.mpr ⟨hc_used, hcE⟩
          have hg := congrFun heq c
          dsimp only [gOf] at hg
          rwa [ite_eq_left hcE', ite_eq_left hcE'] at hg
      have hprod_eq : ∀ u ∈ fib, ∏ p ∈ dStarSet P u \ P', (1 / (p : ℝ)) =
          ∏ c ∈ E', (1 / (gOf u c : ℝ)) := by
        intro u hu
        have hu_eq := (Finset.mem_filter.mp hu).2
        have hcol : primeColoring P u = col := congrArg (fun x => x.2.1) hu_eq
        have hE : used.filter (fun c => colorPrime P col u c ∈ P') = E := by
          have := congrArg (fun x => x.2.2.1) hu_eq; dsimp only [tplOf] at this; rwa [hcol] at this
        symm
        refine Finset.prod_nbij (fun c => colorPrime P col u c) ?_ ?_ ?_ ?_
        · intro c hc
          have hc_used := (Finset.mem_sdiff.mp hc).1
          have hc_notE := (Finset.mem_sdiff.mp hc).2
          have hnotP' : colorPrime P col u c ∉ P' := fun hp => hc_notE (hE ▸ Finset.mem_filter.mpr ⟨hc_used, hp⟩)
          obtain ⟨ij, _, hij⟩ := Finset.mem_image.mp hc_used
          have hpeq := colorPrime_eq_dPrime P hcol ij
          rw [hij] at hpeq
          exact Finset.mem_sdiff.mpr ⟨hpeq ▸ dPrime_mem_dStarSet P u ij.1 ij.2, hnotP'⟩
        · intro c₁ hc₁ c₂ hc₂ heq
          have h1 := (Finset.mem_sdiff.mp hc₁).1
          have h2 := (Finset.mem_sdiff.mp hc₂).1
          obtain ⟨ij₁, _, hij₁⟩ := Finset.mem_image.mp h1
          obtain ⟨ij₂, _, hij₂⟩ := Finset.mem_image.mp h2
          have hp1 : colorPrime P col u c₁ = dPrime P (u ij₁.1) ij₁.2 := hij₁ ▸ colorPrime_eq_dPrime P hcol ij₁
          have hp2 : colorPrime P col u c₂ = dPrime P (u ij₂.1) ij₂.2 := hij₂ ▸ colorPrime_eq_dPrime P hcol ij₂
          have hpeq : dPrime P (u ij₁.1) ij₁.2 = dPrime P (u ij₂.1) ij₂.2 := hp1.symm.trans (heq.trans hp2)
          have hceq := (primeColoring_eq_iff P u ij₁ ij₂).mpr hpeq
          rw [hcol] at hceq; exact hij₁.symm.trans (hceq.trans hij₂)
        · intro p hp
          obtain ⟨hp_star, hp_notP'⟩ := Finset.mem_sdiff.mp hp
          obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hp_star
          set c := col ij
          have hc_used : c ∈ used := Finset.mem_image_of_mem col (Finset.mem_univ ij)
          have hpeq : colorPrime P col u c = dPrime P (u ij.1) ij.2 := colorPrime_eq_dPrime P hcol ij
          refine ⟨c, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hc_used, fun hcE => by
            have hcF : c ∈ used.filter (fun c => colorPrime P col u c ∈ P') := hE.symm ▸ hcE
            exact hp_notP' (hpeq ▸ (Finset.mem_filter.mp hcF).2)⟩), hpeq⟩
        · intro c hc; dsimp only [gOf]; rw [ite_eq_left hc]
      have hprod_le_real : ∀ (s : Finset C) (f g : C → ℝ),
          (∀ c ∈ s, 0 ≤ f c) → (∀ c ∈ s, f c ≤ g c) → ∏ c ∈ s, f c ≤ ∏ c ∈ s, g c := by
        intro s f g hf hfg
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hfa := hf a (Finset.mem_insert_self a s)
          have hfga := hfg a (Finset.mem_insert_self a s)
          have hfs : 0 ≤ ∏ c ∈ s, f c := Finset.prod_nonneg fun c hc => hf c (Finset.mem_insert_of_mem hc)
          exact mul_le_mul hfga (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc))
            (fun c hc => hfg c (Finset.mem_insert_of_mem hc))) hfs (le_trans hfa hfga)
      calc ∑ u ∈ fib, ∏ p ∈ dStarSet P u \ P', (1 / (p : ℝ))
          = ∑ u ∈ fib, ∏ c ∈ E', (1 / (gOf u c : ℝ)) := Finset.sum_congr rfl hprod_eq
        _ = ∑ g ∈ fib.image gOf, ∏ c ∈ E', (1 / (g c : ℝ)) :=
              (Finset.sum_image (f := fun g : C → ℕ => ∏ c ∈ E', (1 / (g c : ℝ))) hg_inj).symm
        _ ≤ ∑ g ∈ Fintype.piFinset blkSet,
              ∏ c : C, (if c ∈ E' then 1 / (g c : ℝ) else 1) := by
              have hsub : fib.image gOf ⊆ Fintype.piFinset blkSet := by
                intro g hg; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg; exact hg_mem u hu
              have hrew : ∀ g ∈ fib.image gOf,
                  ∏ c ∈ E', (1 / (g c : ℝ)) = ∏ c : C, (if c ∈ E' then 1 / (g c : ℝ) else 1) := by
                intro g _; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
                congr 1; ext c; simp
              rw [Finset.sum_congr rfl hrew]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ =>
                Finset.prod_nonneg fun c _ => by split_ifs <;> positivity
        _ = ∏ c : C, ∑ p ∈ blkSet c, (if c ∈ E' then 1 / (p : ℝ) else 1) :=
              (Finset.prod_univ_sum blkSet fun c p => if c ∈ E' then 1 / (p : ℝ) else 1).symm
        _ ≤ ∏ _c : C, max 1 V := by
              apply hprod_le_real
              · intro c _; apply Finset.sum_nonneg; intro p _; split_ifs <;> positivity
              · intro c _
                dsimp only [blkSet]
                split_ifs with hcE'
                · exact le_trans (hP.2.2 _) (le_max_right 1 V)
                · simp [hmax1]
        _ = (max 1 V) ^ (M * J') := by simp [C]
    have hcard_tpl : ((U_set.image tplOf).card : ℝ) ≤
        (2 : ℝ) ^ M * ((M * J' + 1 : ℕ) : ℝ) ^ (M * J') * (2 : ℝ) ^ (M * J') *
          ((P'.card + 1 : ℕ) : ℝ) ^ (M * J') := by
      have hnat : (U_set.image tplOf).card ≤ Fintype.card Tpl := Finset.card_le_univ _
      have hcard_eq : Fintype.card Tpl =
          2 ^ M * (M * J') ^ (M * J') * 2 ^ (M * J') * (P'.card + 1) ^ (M * J') := by
        simp [Tpl, C, Fintype.card_prod, Fintype.card_pi, Fintype.card_finset,
          Fintype.card_option, Fintype.card_coe, mul_assoc]
      have hle : (U_set.image tplOf).card ≤
          2 ^ M * (M * J' + 1) ^ (M * J') * 2 ^ (M * J') * (P'.card + 1) ^ (M * J') := by
        calc (U_set.image tplOf).card ≤ Fintype.card Tpl := hnat
          _ = 2 ^ M * (M * J') ^ (M * J') * 2 ^ (M * J') * (P'.card + 1) ^ (M * J') := hcard_eq
          _ ≤ 2 ^ M * (M * J' + 1) ^ (M * J') * 2 ^ (M * J') * (P'.card + 1) ^ (M * J') := by
                have : (M * J') ^ (M * J') ≤ (M * J' + 1) ^ (M * J') := Nat.pow_le_pow_left (Nat.le_succ _) _
                gcongr
      exact_mod_cast hle
    calc ∑ tpl ∈ U_set.image tplOf, ∑ u ∈ U_set.filter (fun u => tplOf u = tpl),
            ∏ p ∈ dStarSet P u \ P', (1 / (p : ℝ))
        ≤ ∑ _tpl ∈ U_set.image tplOf, (max 1 V) ^ (M * J') := Finset.sum_le_sum hfib
      _ = ((U_set.image tplOf).card : ℝ) * (max 1 V) ^ (M * J') := by simp
      _ ≤ ((2 : ℝ) ^ M * ((M * J' + 1 : ℕ) : ℝ) ^ (M * J') * (2 : ℝ) ^ (M * J') *
            ((P'.card + 1 : ℕ) : ℝ) ^ (M * J')) * (max 1 V) ^ (M * J') :=
            mul_le_mul_of_nonneg_right hcard_tpl (pow_nonneg (by linarith) _)

/-- Concrete non-vacuity witness for `sum_prod_inv_sdiff_le`:
for `P = {3, 5}`, `P' = {3}`, `u = ![3, 5]`, `∏_{p ∈ {3,5} \ {3}} 1/p = 1/5` satisfies the template bound. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3, 5}
    ∑ u ∈ ({(![(3 : ℤ), 5] : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ)),
      ∏ p ∈ dStarSet P u \ ({3} : Finset ℕ), (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ 2 * ((2 * 1 + 1 : ℕ) : ℝ) ^ (2 * 1) * (2 : ℝ) ^ (2 * 1) *
        ((({3} : Finset ℕ).card + 1 : ℕ) : ℝ) ^ (2 * 1) * (max 1 (1 : ℝ)) ^ (2 * 1) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3, 5} : Finset ℕ)) 2 7 1 := by
    refine ⟨fun _ p hp => ?_, fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
      fun _ => by simp; norm_num⟩
    simp at hp; rcases hp with rfl | rfl <;> exact ⟨by decide, by norm_num, by norm_num⟩
  apply sum_prod_inv_sdiff_le hP {3}
  intro u hu i; simp at hu; subst hu; fin_cases i
  · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 3, fun _ => by simp, by simp⟩
  · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 5, fun _ => by simp, by simp⟩

end

end BallotBessel.PilatteWalks
