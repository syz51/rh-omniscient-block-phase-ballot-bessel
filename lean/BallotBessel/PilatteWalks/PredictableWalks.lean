/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.PredictableWords
import BallotBessel.PilatteWalks.UnlitWalkBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §10.3: Predictable Walks (`Prd_{S,L,r}`, `Unp_{S,L,r}`) & Proposition 10.10

This file formalizes Pilatte §10.3:
- `blockWord`, `subWord1`, `subWord2`, `subWord3`, `IsPredictableWalk`, `Prd_SLr`, `Unp_SLr`
  (Definitions 10.8–10.9),
- `wordEquiv_glue_of_fold`: 5-case equivalence gluing claim (ii) of Prop. 10.10,
- `card_dStarSet_le_singles_half`: `|dStarSet P d| ≤ |S| + (|L| + |U|) / 2`,
- **Pilatte Proposition 10.10** (`pilatte_prop_10_10`): explicit reciprocal-prime sum bound over
  `d ∈ Prd_{S,L,r}`,
- `pilatte_predictable_E_bound`: immediate `E_{S,L,U,r}` predictable contribution corollary via
  `pilatte_lemma_10_1`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

private lemma apply_canonWord {α : Type*} [DecidableEq α] {n : ℕ} (w : Fin n → α) (i : Fin n) :
    w (canonWord w i) = w i :=
  (Finset.mem_filter.mp (Finset.min'_mem (wordPos w (w i)) _)).2

/-! ### 1. Pilatte Definitions 10.8–10.9 -/

/-- Prime word `u_j(i) = dPrime P (d i) j` of length `2 * K` in block `j`. -/
def blockWord {J' K : ℕ} (P : Fin J' → Finset ℕ) (d : Fin (2 * K) → ℤ) (j : Fin J') :
    Fin (2 * K) → ℕ :=
  fun i => dPrime P (d i) j

/-- First-half subword `v^{(1)}_{j,d}` (Pilatte Definition 10.8). -/
def subWord1 {J' K : ℕ} (P : Fin J' → Finset ℕ) (d : Fin (2 * K) → ℤ) (j : Fin J') :
    Fin K → ℕ :=
  fun i => blockWord P d j (subIdx1 K i)

/-- Second-half subword `v^{(2)}_{j,d}` (Pilatte Definition 10.8). -/
def subWord2 {J' K : ℕ} (P : Fin J' → Finset ℕ) (d : Fin (2 * K) → ℤ) (j : Fin J') :
    Fin K → ℕ :=
  fun i => blockWord P d j (subIdx2 K i)

/-- Unfolded subword `v^{(3)}_{j,d}` (Pilatte Definition 10.8). -/
def subWord3 {J' K : ℕ} (P : Fin J' → Finset ℕ) (d : Fin (2 * K) → ℤ) (r : ℕ) (hr : r ≤ K)
    (j : Fin J') : Fin (2 * (K - r)) → ℕ :=
  fun i => blockWord P d j (subIdx3 K r hr i)

/-- **Pilatte Definition 10.9:** `d ∈ D_{S,L,r}` is `t_pred`-predictable when for every block `j`,
all three compressed words `w^{(1)}_{j,d}, w^{(2)}_{j,d}, w^{(3)}_{j,d}` are `t_pred`-predictable. -/
def IsPredictableWalk {J' : ℕ} (P : Fin J' → Finset ℕ) (L K : ℕ)
    (S Lset : Finset (Fin (2 * K) × Fin J')) (r t_pred : ℕ) (d : Fin (2 * K) → ℤ) : Prop :=
  InDSLr P L K S Lset r d ∧
  ∀ (hr : r ≤ K) (j : Fin J'),
    IsTPredictable t_pred (compressWord (subWord1 P d j)).2 ∧
    IsTPredictable t_pred (compressWord (subWord2 P d j)).2 ∧
    IsTPredictable t_pred (compressWord (subWord3 P d r hr j)).2

/-- Finite set `Prd_{S,L,r}` of `t_pred`-predictable walks in `D_{S,L,r}` (Pilatte Def 10.9). -/
def Prd_SLr {J' : ℕ} (P : Fin J' → Finset ℕ) (L K : ℕ)
    (S Lset : Finset (Fin (2 * K) × Fin J')) (r t_pred : ℕ) : Finset (Fin (2 * K) → ℤ) :=
  open Classical in
  (D_SLr P L K S Lset r).filter (IsPredictableWalk P L K S Lset r t_pred)

/-- Finite set `Unp_{S,L,r} = D_{S,L,r} \ Prd_{S,L,r}` of unpredictable walks (Pilatte Def 10.9). -/
def Unp_SLr {J' : ℕ} (P : Fin J' → Finset ℕ) (L K : ℕ)
    (S Lset : Finset (Fin (2 * K) × Fin J')) (r t_pred : ℕ) : Finset (Fin (2 * K) → ℤ) :=
  D_SLr P L K S Lset r \ Prd_SLr P L K S Lset r t_pred

lemma mem_Prd_SLr_iff {J' : ℕ} (P : Fin J' → Finset ℕ) (L K : ℕ)
    (S Lset : Finset (Fin (2 * K) × Fin J')) (r t_pred : ℕ) (d : Fin (2 * K) → ℤ) :
    d ∈ Prd_SLr P L K S Lset r t_pred ↔ IsPredictableWalk P L K S Lset r t_pred d := by
  unfold Prd_SLr
  simp only [Finset.mem_filter, mem_D_SLr_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-! ### 2. Equivalence gluing (Prop. 10.10 claim (ii)) and prime-count bound -/

/-- **Pilatte Proposition 10.10 claim (ii) (5-case gluing):** If `u, u' : Fin (2*K) → ℕ` share the
symmetric fold of width `r` and agree up to word equivalence on `I^(1)`, `I^(2)`, and `I^(3)`,
then `WordEquiv u u'`. -/
theorem wordEquiv_glue_of_fold {K r : ℕ} (hr : r ≤ K) {u u' : Fin (2 * K) → ℕ}
    (h1 : WordEquiv (u ∘ subIdx1 K) (u' ∘ subIdx1 K))
    (h2 : WordEquiv (u ∘ subIdx2 K) (u' ∘ subIdx2 K))
    (h3 : WordEquiv (u ∘ subIdx3 K r hr) (u' ∘ subIdx3 K r hr))
    (hfold_u : ∀ m : Fin r, u ⟨K + m.1, by have := m.2; omega⟩ = u ⟨K - 1 - m.1, by have := m.2; omega⟩)
    (hfold_u' : ∀ m : Fin r, u' ⟨K + m.1, by have := m.2; omega⟩ = u' ⟨K - 1 - m.1, by have := m.2; omega⟩) :
    WordEquiv u u' := by
  have himp : ∀ (a b : Fin (2 * K) → ℕ),
      WordEquiv (a ∘ subIdx1 K) (b ∘ subIdx1 K) →
      WordEquiv (a ∘ subIdx2 K) (b ∘ subIdx2 K) →
      WordEquiv (a ∘ subIdx3 K r hr) (b ∘ subIdx3 K r hr) →
      (∀ m : Fin r, a ⟨K + m.1, by have := m.2; omega⟩ = a ⟨K - 1 - m.1, by have := m.2; omega⟩) →
      (∀ m : Fin r, b ⟨K + m.1, by have := m.2; omega⟩ = b ⟨K - 1 - m.1, by have := m.2; omega⟩) →
      ∀ i₁ i₂ : Fin (2 * K), a i₁ = a i₂ → b i₁ = b i₂ := by
    intro a b ha1 ha2 ha3 hfa hfb
    have hcase : ∀ i₁ i₂ : Fin (2 * K), i₁.1 ≤ i₂.1 → a i₁ = a i₂ → b i₁ = b i₂ := by
      intro i₁ i₂ hle heq
      by_cases h2K : i₂.1 < K
      · have h1K : i₁.1 < K := lt_of_le_of_lt hle h2K
        exact (ha1 ⟨i₁.1, h1K⟩ ⟨i₂.1, h2K⟩).mp heq
      · by_cases h1K : K ≤ i₁.1
        · have hi1 : subIdx2 K ⟨i₁.1 - K, by have := i₁.2; omega⟩ = i₁ := Fin.ext (by dsimp [subIdx2]; omega)
          have hi2 : subIdx2 K ⟨i₂.1 - K, by have := i₂.2; omega⟩ = i₂ := Fin.ext (by dsimp [subIdx2]; omega)
          have := (ha2 ⟨i₁.1 - K, by have := i₁.2; omega⟩ ⟨i₂.1 - K, by have := i₂.2; omega⟩).mp (by
            dsimp [Function.comp]; rwa [hi1, hi2])
          dsimp [Function.comp] at this; rwa [hi1, hi2] at this
        · push Not at h1K h2K
          by_cases hfold2 : i₂.1 < K + r
          · let m : Fin r := ⟨i₂.1 - K, by omega⟩
            have hi2_eq : (⟨K + m.1, by have := m.2; omega⟩ : Fin (2 * K)) = i₂ := Fin.ext (by dsimp [m]; omega)
            have hfa' : a i₂ = a ⟨K - 1 - m.1, by have := m.2; omega⟩ := (congrArg a hi2_eq).symm.trans (hfa m)
            have hfb' : b i₂ = b ⟨K - 1 - m.1, by have := m.2; omega⟩ := (congrArg b hi2_eq).symm.trans (hfb m)
            have hstep := (ha1 ⟨i₁.1, h1K⟩ ⟨K - 1 - m.1, by have := m.2; omega⟩).mp (heq.trans hfa')
            exact hstep.trans hfb'.symm
          · by_cases hfold1 : K - r ≤ i₁.1
            · let m : Fin r := ⟨K - 1 - i₁.1, by omega⟩
              have hi1_eq : (⟨K - 1 - m.1, by have := m.2; omega⟩ : Fin (2 * K)) = i₁ := Fin.ext (by dsimp [m]; omega)
              have hfa' : a ⟨K + m.1, by have := m.2; omega⟩ = a i₁ := (hfa m).trans (congrArg a hi1_eq)
              have hfb' : b ⟨K + m.1, by have := m.2; omega⟩ = b i₁ := (hfb m).trans (congrArg b hi1_eq)
              have hm_eq : subIdx2 K ⟨m.1, by have := m.2; omega⟩ = ⟨K + m.1, by have := m.2; omega⟩ := rfl
              have hi2_eq : subIdx2 K ⟨i₂.1 - K, by have := i₂.2; omega⟩ = i₂ := Fin.ext (by dsimp [subIdx2]; omega)
              have hstep := (ha2 ⟨m.1, by have := m.2; omega⟩ ⟨i₂.1 - K, by have := i₂.2; omega⟩).mp (by
                dsimp [Function.comp]; rw [hm_eq, hi2_eq]; exact hfa'.trans heq)
              dsimp [Function.comp] at hstep; rw [hm_eq, hi2_eq] at hstep
              exact hfb'.symm.trans hstep
            · push Not at hfold1 hfold2
              let idx1 : Fin (2 * (K - r)) := ⟨i₁.1, by omega⟩
              let idx2 : Fin (2 * (K - r)) := ⟨(K - r) + (i₂.1 - (K + r)), by have := i₂.2; omega⟩
              have hs1 : subIdx3 K r hr idx1 = i₁ := by
                unfold subIdx3; dsimp only [idx1]; rw [dite_eq_left hfold1]
              have hs2 : subIdx3 K r hr idx2 = i₂ := by
                unfold subIdx3; dsimp only [idx2]
                have hnot : ¬ (K - r + (i₂.1 - (K + r)) < K - r) := by omega
                rw [dite_eq_right hnot]; exact Fin.ext (by dsimp; omega)
              have hstep := (ha3 idx1 idx2).mp (by dsimp [Function.comp]; rwa [hs1, hs2])
              dsimp [Function.comp] at hstep; rwa [hs1, hs2] at hstep
    intro i₁ i₂ heq
    rcases le_total i₁.1 i₂.1 with hle | hle
    · exact hcase i₁ i₂ hle heq
    · exact (hcase i₂ i₁ hle heq.symm).symm
  intro i₁ i₂
  exact ⟨himp u u' h1 h2 h3 hfold_u hfold_u' i₁ i₂,
         himp u' u (fun a b => (h1 a b).symm) (fun a b => (h2 a b).symm) (fun a b => (h3 a b).symm)
           hfold_u' hfold_u i₁ i₂⟩

/-- For `d ∈ D_{S,L,r}` with `Fin (2*K) × Fin J' = S ⊔ Lset ⊔ U`, every prime not coming from `S`
appears at least twice in `Lset ∪ U`, hence `|dStarSet P d| ≤ |S| + (|Lset| + |U|) / 2`. -/
lemma card_dStarSet_le_singles_half {J' K : ℕ} (P : Fin J' → Finset ℕ)
    {L : ℕ} {S Lset U : Finset (Fin (2 * K) × Fin J')} {r : ℕ}
    (hpart : IsPartition3 S Lset U) {d : Fin (2 * K) → ℤ} (hd : InDSLr P L K S Lset r d) :
    (dStarSet P d).card ≤ S.card + (Lset.card + U.card) / 2 := by
  let f : Fin (2 * K) × Fin J' → ℕ := fun ij => dPrime P (d ij.1) ij.2
  let PS := S.image f
  let Prest := dStarSet P d \ PS
  have hPS_sub : PS ⊆ dStarSet P d := by
    intro p hp; obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hp; exact dPrime_mem_dStarSet P d ij.1 ij.2
  have hcard_split : (dStarSet P d).card = PS.card + Prest.card := by
    rw [add_comm]; exact (Finset.card_sdiff_add_card_eq_card hPS_sub).symm
  have hPS_le : PS.card ≤ S.card := Finset.card_image_le
  have hPrest_le : 2 * Prest.card ≤ Lset.card + U.card := by
    let LU := Lset ∪ U
    have hLU_card : LU.card = Lset.card + U.card := Finset.card_union_of_disjoint hpart.2.2.1
    have hLU_eq : ∀ ij : Fin (2 * K) × Fin J', ij ∉ S → ij ∈ LU := by
      intro ij hij
      have huniv : ij ∈ S ∪ Lset ∪ U := hpart.2.2.2.symm ▸ Finset.mem_univ ij
      rcases Finset.mem_union.mp huniv with hSL | hU
      · rcases Finset.mem_union.mp hSL with hS | hL
        · exact False.elim (hij hS)
        · exact Finset.mem_union_left U hL
      · exact Finset.mem_union_right Lset hU
    have hfib2 : ∀ p ∈ Prest, 2 ≤ (LU.filter (fun ij => f ij = p)).card := by
      intro p hp
      obtain ⟨hp_star, hp_notS⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨ij, _, hij⟩ := Finset.mem_image.mp hp_star
      have hij_notS : ij ∉ S := fun hS => hp_notS (Finset.mem_image.mpr ⟨ij, hS, hij⟩)
      have hij_not_sing : ij ∉ singleIndices P d := hd.2.1.symm ▸ hij_notS
      unfold singleIndices at hij_not_sing
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hij_not_sing
      obtain ⟨ij', hij'_eq, hij'_ne⟩ := hij_not_sing
      have hij'_f : f ij' = p := hij'_eq.trans hij
      have hij'_notS : ij' ∉ S := fun hS => hp_notS (Finset.mem_image.mpr ⟨ij', hS, hij'_f⟩)
      have hsub2 : ({ij, ij'} : Finset (Fin (2 * K) × Fin J')) ⊆ LU.filter (fun x => f x = p) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact Finset.mem_filter.mpr ⟨hLU_eq ij hij_notS, hij⟩
        · rw [hx]; exact Finset.mem_filter.mpr ⟨hLU_eq ij' hij'_notS, hij'_f⟩
      calc 2 = ({ij, ij'} : Finset (Fin (2 * K) × Fin J')).card :=
              (Finset.card_pair (Ne.symm hij'_ne)).symm
        _ ≤ (LU.filter (fun x => f x = p)).card := Finset.card_le_card hsub2
    have hbiU : (Prest.biUnion (fun p => LU.filter (fun ij => f ij = p))).card =
        ∑ p ∈ Prest, (LU.filter (fun ij => f ij = p)).card := by
      apply Finset.card_biUnion
      intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ij h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc 2 * Prest.card = ∑ _p ∈ Prest, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ Prest, (LU.filter (fun ij => f ij = p)).card := Finset.sum_le_sum hfib2
      _ = (Prest.biUnion (fun p => LU.filter (fun ij => f ij = p))).card := hbiU.symm
      _ ≤ LU.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
      _ = Lset.card + U.card := hLU_card
  omega

/-! ### 3. Pilatte Proposition 10.10 -/

/-- Count equivalence classes of a `t_pred`-predictable uncompressed word of length `m` (`m ≤ M_len`). -/
private lemma card_canonWord_of_compress_pred {m t_pred M_len : ℕ} (hm : m ≤ M_len) (ht : 1 ≤ t_pred)
    (W : Finset (Fin m → ℕ))
    (hpred : ∀ v ∈ W, IsTPredictable t_pred (compressWord v).2) :
    (W.image canonWord).card ≤
      2 ^ m * (M_len + 1) * (max 1 M_len) ^ (t_pred * (2 + t_pred + 2 * t_pred ^ 2)) := by
  classical
  let sig : (Fin m → ℕ) → (Fin m → Bool) × Fin (M_len + 1) := fun v =>
    (runChangeBits v, ⟨(compressWord v).1, Nat.lt_succ_of_le (le_trans (compressWord_len_le v) hm)⟩)
  have hfib : ∀ bk : (Fin m → Bool) × Fin (M_len + 1),
      ((W.filter (fun v => sig v = bk)).image canonWord).card ≤
        (max 1 M_len) ^ (t_pred * (2 + t_pred + 2 * t_pred ^ 2)) := by
    intro ⟨bits, ⟨k, hk⟩⟩
    let F := W.filter (fun v => sig v = (bits, ⟨k, hk⟩))
    have hk_eq : ∀ v ∈ F, (compressWord v).1 = k := fun v hv =>
      congrArg (fun x => x.2.1) (Finset.mem_filter.mp hv).2
    have hbits_eq : ∀ v ∈ F, runChangeBits v = bits := fun v hv =>
      congrArg Prod.fst (Finset.mem_filter.mp hv).2
    let compK : (Fin m → ℕ) → (Fin k → ℕ) := fun v =>
      if h : (compressWord v).1 = k then fun i => (compressWord v).2 ⟨i.1, h ▸ i.2⟩ else fun _ => 0
    have hcompK_eval : ∀ v (hv : (compressWord v).1 = k) (x : Fin k),
        compK v x = (compressWord v).2 ⟨x.1, hv.symm ▸ x.2⟩ := fun v hv x => by
      dsimp only [compK]; rw [dite_eq_left hv]
    let Wk : Finset (Fin k → ℕ) := F.image compK
    have hle_Wk : (F.image canonWord).card ≤ (Wk.image canonWord).card := by
      have hex : ∀ c ∈ F.image canonWord, ∃ v ∈ F, canonWord v = c := fun c hc => Finset.mem_image.mp hc
      let mapC : (Fin m → Fin m) → (Fin k → Fin k) := fun c =>
        if h : c ∈ F.image canonWord then canonWord (compK (Classical.choose (hex c h))) else fun i => i
      have hinj : Set.InjOn mapC ((F.image canonWord) : Set (Fin m → Fin m)) := by
        intro c₁ hc₁ c₂ hc₂ heq
        have hc₁' := Finset.mem_coe.mp hc₁
        have hc₂' := Finset.mem_coe.mp hc₂
        have h1 := Classical.choose_spec (hex c₁ hc₁')
        have h2 := Classical.choose_spec (hex c₂ hc₂')
        set v₁ := Classical.choose (hex c₁ hc₁')
        set v₂ := Classical.choose (hex c₂ hc₂')
        have hcw_eq : canonWord (compK v₁) = canonWord (compK v₂) := by
          dsimp only [mapC] at heq; rwa [dite_eq_left hc₁', dite_eq_left hc₂'] at heq
        have hweq_k : WordEquiv (compK v₁) (compK v₂) := (canonWord_eq_iff_wordEquiv _ _).mp hcw_eq
        have hk1 : (compressWord v₁).1 = k := hk_eq v₁ h1.1
        have hk2 : (compressWord v₂).1 = k := hk_eq v₂ h2.1
        have hlen12 : (compressWord v₁).1 = (compressWord v₂).1 := hk1.trans hk2.symm
        have hweq_c : WordEquiv (compressWord v₁).2 (fun i => (compressWord v₂).2 ⟨i.1, hlen12 ▸ i.2⟩) := by
          intro i j
          have h := hweq_k ⟨i.1, hk1 ▸ i.2⟩ ⟨j.1, hk1 ▸ j.2⟩
          rw [hcompK_eval v₁ hk1, hcompK_eval v₁ hk1, hcompK_eval v₂ hk2, hcompK_eval v₂ hk2] at h
          exact h
        have hweq_v := wordEquiv_of_compress_and_bits ((hbits_eq v₁ h1.1).trans (hbits_eq v₂ h2.1).symm) hlen12 hweq_c
        rw [← h1.2, ← h2.2]; exact (canonWord_eq_iff_wordEquiv v₁ v₂).mpr hweq_v
      have hsub : (F.image canonWord).image mapC ⊆ Wk.image canonWord := by
        intro c' hc'; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
        dsimp only [mapC]; rw [dite_eq_left hc]
        exact Finset.mem_image_of_mem canonWord (Finset.mem_image_of_mem compK (Classical.choose_spec (hex c hc)).1)
      calc (F.image canonWord).card = ((F.image canonWord).image mapC).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Wk.image canonWord).card := Finset.card_le_card hsub
    refine le_trans hle_Wk ?_
    by_cases hk0 : k = 0
    · subst hk0
      calc (Wk.image canonWord).card ≤ Fintype.card (Fin 0 → Fin 0) := Finset.card_le_univ _
        _ = 1 := by simp
        _ ≤ (max 1 M_len) ^ (t_pred * (2 + t_pred + 2 * t_pred ^ 2)) := one_le_pow₀ (le_max_left 1 M_len)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hred_Wk : ∀ w ∈ Wk, IsReducedWord w := by
        intro w hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have hkv := hk_eq v hv
        dsimp only [compK]; rw [dite_eq_left hkv]
        intro i hi; exact compressWord_isReduced v ⟨i.1, hkv ▸ i.2⟩ (show i.1 + 1 < (compressWord v).1 by omega)
      have hpred_Wk : ∀ w ∈ Wk, IsTPredictable t_pred w := by
        intro w hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have hkv := hk_eq v hv
        have hpv := hpred v (Finset.mem_filter.mp hv).1
        dsimp only [compK]; rw [dite_eq_left hkv]
        have htrans : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (f : Fin n₁ → ℕ),
            IsTPredictable t_pred f → IsTPredictable t_pred (fun i : Fin n₂ => f ⟨i.1, h ▸ i.2⟩) := by
          intro n₁ n₂ h f hf; subst h; exact hf
        exact htrans _ _ hkv _ hpv
      have h107 := pilatte_lemma_10_7 hk1 ht Wk hred_Wk hpred_Wk
      have hk_le : k ≤ max 1 M_len := le_trans (Nat.le_of_lt_succ hk) (le_max_right 1 M_len)
      exact le_trans h107 (Nat.pow_le_pow_left hk_le _)
  have hcov : W.image canonWord ⊆ Finset.univ.biUnion fun bk => (W.filter (fun v => sig v = bk)).image canonWord := by
    intro c hc; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_biUnion.mpr ⟨sig v, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv, rfl⟩)⟩
  calc (W.image canonWord).card
      ≤ (Finset.univ.biUnion fun bk => (W.filter (fun v => sig v = bk)).image canonWord).card :=
          Finset.card_le_card hcov
    _ ≤ ∑ bk : (Fin m → Bool) × Fin (M_len + 1), ((W.filter (fun v => sig v = bk)).image canonWord).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _bk : (Fin m → Bool) × Fin (M_len + 1), (max 1 M_len) ^ (t_pred * (2 + t_pred + 2 * t_pred ^ 2)) :=
          Finset.sum_le_sum fun bk _ => hfib bk
    _ = 2 ^ m * (M_len + 1) * (max 1 M_len) ^ (t_pred * (2 + t_pred + 2 * t_pred ^ 2)) := by
          simp [Fintype.card_prod, Fintype.card_pi]

/-- Fiber bound for fixed sign vector `σ` and canonical block-word shapes `cw`:
`∑ d ∈ fib, ∏ p ∈ dStarSet P d, 1/p ≤ (max 1 V) ^ (|S| + (|Lset| + |U|) / 2)`. -/
private lemma prop_10_10_fiber_bound {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} {S Lset U : Finset (Fin (2 * K) × Fin J')}
    (hpart : IsPartition3 S Lset U) {r t_pred : ℕ}
    (σ : Fin (2 * K) → Bool) (cw : Fin J' → Fin (2 * K) → Fin (2 * K))
    {dw : Fin (2 * K) → ℤ} (hdw_Prd : dw ∈ Prd_SLr P L K S Lset r t_pred)
    (hdw_cw : ∀ j, canonWord (blockWord P dw j) = cw j) :
    ∑ d ∈ (Prd_SLr P L K S Lset r t_pred).filter (fun d =>
        (fun i => decide (0 ≤ d i)) = σ ∧ (fun j => canonWord (blockWord P d j)) = cw),
      ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
    (max 1 V) ^ (S.card + (Lset.card + U.card) / 2) := by
  classical
  let Prd := Prd_SLr P L K S Lset r t_pred
  let fib := Prd.filter (fun d => (fun i => decide (0 ≤ d i)) = σ ∧ (fun j => canonWord (blockWord P d j)) = cw)
  let A : Fin J' → Finset (Fin (2 * K)) := fun j => Finset.univ.image (cw j)
  have hdw_in : InDSLr P L K S Lset r dw := ((mem_Prd_SLr_iff P L K S Lset r t_pred dw).mp hdw_Prd).1
  have hcard_dw : ∑ j : Fin J', (A j).card = (dStarSet P dw).card := by
    have hdisj_j : ∀ j₁ j₂ : Fin J', j₁ ≠ j₂ →
        Disjoint (Finset.univ.image (blockWord P dw j₁)) (Finset.univ.image (blockWord P dw j₂)) := by
      intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hp2
      have h1 := (prime_dvd_natAbs_unique hP (hdw_in.1 i₁) j₁).1
      have h2 : blockWord P dw j₁ i₁ ∈ P j₂ := by
        unfold blockWord at heq ⊢; rw [← heq]; exact (prime_dvd_natAbs_unique hP (hdw_in.1 i₂) j₂).1
      exact Finset.disjoint_left.mp (hP.2.1 j₁ j₂ hne) h1 h2
    have hstar_eq : dStarSet P dw = Finset.univ.biUnion fun j => Finset.univ.image (blockWord P dw j) := by
      ext p; simp only [dStarSet, blockWord, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Prod.exists]; exact ⟨fun ⟨i, j, h⟩ => ⟨j, i, h⟩, fun ⟨j, i, h⟩ => ⟨i, j, h⟩⟩
    rw [hstar_eq, Finset.card_biUnion fun j₁ _ j₂ _ hne => hdisj_j j₁ j₂ hne]
    apply Finset.sum_congr rfl; intro j _
    refine Finset.card_nbij (fun a => blockWord P dw j a) ?_ ?_ ?_
    · intro a _; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    · intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₁)
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₂)
      dsimp only at heq
      rw [← hi₁, ← hi₂, ← hdw_cw j] at heq ⊢
      rw [apply_canonWord (blockWord P dw j), apply_canonWord (blockWord P dw j)] at heq
      unfold canonWord; simp only [heq]
    · intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      refine ⟨cw j i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
      rw [← hdw_cw j]; exact apply_canonWord (blockWord P dw j) i
  have hsumA_le : ∑ j : Fin J', (A j).card ≤ S.card + (Lset.card + U.card) / 2 := by
    rw [hcard_dw]; exact card_dStarSet_le_singles_half P hpart hdw_in
  let box : Fin J' × Fin (2 * K) → Finset ℕ := fun ja => if ja.2 ∈ A ja.1 then P ja.1 else {0}
  let gOf : (Fin (2 * K) → ℤ) → (Fin J' × Fin (2 * K) → ℕ) := fun d ja =>
    if ja.2 ∈ A ja.1 then blockWord P d ja.1 ja.2 else 0
  have hg_mem : ∀ d ∈ fib, gOf d ∈ Fintype.piFinset box := by
    intro d hd; have hd_in := ((mem_Prd_SLr_iff P L K S Lset r t_pred d).mp (Finset.mem_filter.mp hd).1).1
    rw [Fintype.mem_piFinset]; intro ⟨j, a⟩; dsimp only [gOf, box]
    split_ifs
    · exact (prime_dvd_natAbs_unique hP (hd_in.1 a) j).1
    · exact Finset.mem_singleton_self 0
  have hg_inj : Set.InjOn gOf (fib : Set (Fin (2 * K) → ℤ)) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1_in := ((mem_Prd_SLr_iff P L K S Lset r t_pred d₁).mp (Finset.mem_filter.mp hd₁).1).1
    have h2_in := ((mem_Prd_SLr_iff P L K S Lset r t_pred d₂).mp (Finset.mem_filter.mp hd₂).1).1
    have hσ1 := (Finset.mem_filter.mp hd₁).2.1
    have hσ2 := (Finset.mem_filter.mp hd₂).2.1
    have hcw1 : ∀ j, canonWord (blockWord P d₁ j) = cw j := fun j => congrFun (Finset.mem_filter.mp hd₁).2.2 j
    have hcw2 : ∀ j, canonWord (blockWord P d₂ j) = cw j := fun j => congrFun (Finset.mem_filter.mp hd₂).2.2 j
    funext i
    have hdsign : dSign (d₁ i) = dSign (d₂ i) := by
      have h := congrFun (hσ1.trans hσ2.symm) i
      unfold dSign; have hiff : 0 ≤ d₁ i ↔ 0 ≤ d₂ i := by simpa using h
      split_ifs with h1 h2 h2 <;> first | rfl | exact False.elim (h2 (hiff.mp h1)) | exact False.elim (h1 (hiff.mpr h2))
    apply signed_eq_of_dSign_and_dPrime hP (h1_in.1 i) (h2_in.1 i) hdsign
    intro j
    set a := cw j i
    have ha_in : a ∈ A j := Finset.mem_image_of_mem (cw j) (Finset.mem_univ i)
    have h1a : blockWord P d₁ j a = dPrime P (d₁ i) j := by
      change blockWord P d₁ j (cw j i) = blockWord P d₁ j i
      rw [← hcw1 j]; exact apply_canonWord (blockWord P d₁ j) i
    have h2a : blockWord P d₂ j a = dPrime P (d₂ i) j := by
      change blockWord P d₂ j (cw j i) = blockWord P d₂ j i
      rw [← hcw2 j]; exact apply_canonWord (blockWord P d₂ j) i
    rw [← h1a, ← h2a]
    have hg := congrFun heq (j, a)
    dsimp only [gOf] at hg; rwa [ite_eq_left ha_in, ite_eq_left ha_in] at hg
  have hprod_eq : ∀ d ∈ fib, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) =
      ∏ ja : Fin J' × Fin (2 * K), (if ja.2 ∈ A ja.1 then 1 / (gOf d ja : ℝ) else 1) := by
    intro d hd
    have hd_in := ((mem_Prd_SLr_iff P L K S Lset r t_pred d).mp (Finset.mem_filter.mp hd).1).1
    have hcw_d : ∀ j, canonWord (blockWord P d j) = cw j := fun j => congrFun (Finset.mem_filter.mp hd).2.2 j
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    symm
    refine Finset.prod_nbij (fun ja => blockWord P d ja.1 ja.2) ?_ ?_ ?_ ?_
    · intro ja _; exact dPrime_mem_dStarSet P d ja.2 ja.1
    · intro ja₁ h1 ja₂ h2 heq
      dsimp only at heq
      have hj_eq : ja₁.1 = ja₂.1 := by
        by_contra hne
        have hp1 := (prime_dvd_natAbs_unique hP (hd_in.1 ja₁.2) ja₁.1).1
        have hp2 : blockWord P d ja₁.1 ja₁.2 ∈ P ja₂.1 := by
          rw [heq]; exact (prime_dvd_natAbs_unique hP (hd_in.1 ja₂.2) ja₂.1).1
        exact Finset.disjoint_left.mp (hP.2.1 ja₁.1 ja₂.1 hne) hp1 hp2
      rcases ja₁ with ⟨j₁, a₁⟩; rcases ja₂ with ⟨j₂, a₂⟩; dsimp only at hj_eq; subst hj_eq
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
      dsimp only at hi₁ hi₂
      rw [← hi₁, ← hi₂, ← hcw_d j₁] at heq ⊢
      rw [apply_canonWord (blockWord P d j₁), apply_canonWord (blockWord P d j₁)] at heq
      congr 1; unfold canonWord; simp only [heq]
    · intro p hp; obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      refine ⟨(j, cw j i), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩), ?_⟩
      dsimp only; rw [← hcw_d j]; exact apply_canonWord (blockWord P d j) i
    · intro ja hja; dsimp only [gOf]; rw [ite_eq_left (Finset.mem_filter.mp hja).2]
  have hprod_le_real : ∀ (s : Finset (Fin J' × Fin (2 * K))) (f₁ f₂ : Fin J' × Fin (2 * K) → ℝ),
      (∀ x ∈ s, 0 ≤ f₁ x) → (∀ x ∈ s, f₁ x ≤ f₂ x) → ∏ x ∈ s, f₁ x ≤ ∏ x ∈ s, f₂ x := by
    intro s f₁ f₂ hf1 hle
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have h1 := hf1 x (Finset.mem_insert_self x s)
      have h2 := hle x (Finset.mem_insert_self x s)
      exact mul_le_mul h2 (ih (fun y hy => hf1 y (Finset.mem_insert_of_mem hy))
        (fun y hy => hle y (Finset.mem_insert_of_mem hy)))
        (Finset.prod_nonneg fun y hy => hf1 y (Finset.mem_insert_of_mem hy)) (le_trans h1 h2)
  let F_val : (Fin J' × Fin (2 * K) → ℕ) → ℝ := fun g =>
    ∏ ja : Fin J' × Fin (2 * K), (if ja.2 ∈ A ja.1 then 1 / (g ja : ℝ) else 1)
  have hsum_img : ∑ d ∈ fib, F_val (gOf d) = ∑ g ∈ fib.image gOf, F_val g :=
    (Finset.sum_image (f := F_val) hg_inj).symm
  calc ∑ d ∈ fib, ∏ p ∈ dStarSet P d, (1 / (p : ℝ))
      = ∑ d ∈ fib, F_val (gOf d) := Finset.sum_congr rfl hprod_eq
    _ = ∑ g ∈ fib.image gOf, F_val g := hsum_img
    _ ≤ ∑ g ∈ Fintype.piFinset box, F_val g :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => by
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hg; exact hg_mem d hd)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity)
    _ = ∏ ja : Fin J' × Fin (2 * K), ∑ p ∈ box ja, (if ja.2 ∈ A ja.1 then 1 / (p : ℝ) else 1) :=
          (Finset.prod_univ_sum box fun ja p => if ja.2 ∈ A ja.1 then 1 / (p : ℝ) else 1).symm
    _ ≤ ∏ ja : Fin J' × Fin (2 * K), (if ja.2 ∈ A ja.1 then max 1 V else 1) := by
          apply hprod_le_real
          · intro ja _; apply Finset.sum_nonneg; intro p _; split_ifs <;> positivity
          · intro ja _; dsimp only [box]; split_ifs
            · exact le_trans (hP.2.2 ja.1) (le_max_right 1 V)
            · simp
    _ = (max 1 V) ^ (∑ j : Fin J', (A j).card) := by
          rw [Fintype.prod_prod_type]
          have hinner : ∀ j : Fin J', ∏ a : Fin (2 * K), (if a ∈ A j then max 1 V else 1) =
              (max 1 V) ^ (A j).card := fun j => by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            congr 1; congr 1; ext a; simp
          simp_rw [hinner, Finset.prod_pow_eq_pow_sum]
    _ ≤ (max 1 V) ^ (S.card + (Lset.card + U.card) / 2) :=
          pow_le_pow_right₀ (le_max_left 1 V) hsumA_le

/-- **Pilatte Proposition 10.10:** For `Fin (2*K) × Fin J' = S ⊔ Lset ⊔ U`, `1 ≤ r ≤ K`, and
`1 ≤ t_pred`, the reciprocal-prime sum over `t_pred`-predictable walks `d ∈ Prd_{S,L,r}` satisfies
the explicit exponential-in-`J' K` and `V^{|S| + (|L| + |U|) / 2}` bound. -/
theorem pilatte_prop_10_10 {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} {S Lset U : Finset (Fin (2 * K) × Fin J')}
    (hpart : IsPartition3 S Lset U) {r t_pred : ℕ} (hr : r ≤ K) (ht : 1 ≤ t_pred) :
    ∑ d ∈ Prd_SLr P L K S Lset r t_pred, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ (2 * K) *
      (((2 : ℝ) ^ (4 * K) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 *
        ((max 1 (2 * K) : ℕ) : ℝ) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2))) ^ J') *
      (max 1 V) ^ (S.card + (Lset.card + U.card) / 2) := by
  classical
  let Prd := Prd_SLr P L K S Lset r t_pred
  let sigOf : (Fin (2 * K) → ℤ) → (Fin (2 * K) → Bool) × (Fin J' → Fin (2 * K) → Fin (2 * K)) :=
    fun d => (fun i => decide (0 ≤ d i), fun j => canonWord (blockWord P d j))
  rw [← Finset.sum_fiberwise_of_maps_to (g := sigOf) (t := Prd.image sigOf)
    (fun d hd => Finset.mem_image_of_mem sigOf hd)]
  have hfib : ∀ s ∈ Prd.image sigOf,
      ∑ d ∈ Prd.filter (fun d => sigOf d = s), ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
        (max 1 V) ^ (S.card + (Lset.card + U.card) / 2) := by
    intro ⟨σ, cw⟩ hs
    obtain ⟨dw, hdw_Prd, hdw_sig⟩ := Finset.mem_image.mp hs
    have hfilt_eq : Prd.filter (fun d => sigOf d = (σ, cw)) =
        Prd.filter (fun d => (fun i => decide (0 ≤ d i)) = σ ∧ (fun j => canonWord (blockWord P d j)) = cw) := by
      ext d; simp [sigOf]
    rw [hfilt_eq]
    exact prop_10_10_fiber_bound hP hpart σ cw hdw_Prd fun j => congrFun (congrArg Prod.snd hdw_sig) j
  have hcard_j : ∀ j : Fin J',
      (Prd.image (fun d => canonWord (blockWord P d j))).card ≤
        2 ^ (4 * K) * (2 * K + 1) ^ 3 * (max 1 (2 * K)) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2)) := by
    intro j
    let W1 := Prd.image (fun d => subWord1 P d j)
    let W2 := Prd.image (fun d => subWord2 P d j)
    let W3 := Prd.image (fun d => subWord3 P d r hr j)
    let C1 := W1.image canonWord
    let C2 := W2.image canonWord
    let C3 := W3.image canonWord
    let tripleOf : (Fin (2 * K) → ℤ) → (Fin K → Fin K) × (Fin K → Fin K) × (Fin (2 * (K - r)) → Fin (2 * (K - r))) :=
      fun d => (canonWord (subWord1 P d j), canonWord (subWord2 P d j), canonWord (subWord3 P d r hr j))
    have hex : ∀ c ∈ Prd.image (fun d => canonWord (blockWord P d j)), ∃ d ∈ Prd, canonWord (blockWord P d j) = c :=
      fun c hc => Finset.mem_image.mp hc
    let mapT : (Fin (2 * K) → Fin (2 * K)) → _ := fun c =>
      if h : c ∈ Prd.image (fun d => canonWord (blockWord P d j)) then tripleOf (Classical.choose (hex c h))
      else (fun i => i, fun i => i, fun i => i)
    have hfold_bw : ∀ d ∈ Prd, ∀ m : Fin r,
        blockWord P d j ⟨K + m.1, by have := m.2; omega⟩ = blockWord P d j ⟨K - 1 - m.1, by have := m.2; omega⟩ := by
      intro d hd m
      have hd_in := ((mem_Prd_SLr_iff P L K S Lset r t_pred d).mp hd).1
      obtain ⟨_, _, hfm⟩ := hd_in.2.2.2.1
      unfold blockWord; rw [hfm m]; exact dPrime_neg P _ j
    have hmapT_inj : Set.InjOn mapT ((Prd.image (fun d => canonWord (blockWord P d j))) : Set _) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 := Classical.choose_spec (hex c₁ (Finset.mem_coe.mp hc₁))
      have h2 := Classical.choose_spec (hex c₂ (Finset.mem_coe.mp hc₂))
      set d₁ := Classical.choose (hex c₁ (Finset.mem_coe.mp hc₁))
      set d₂ := Classical.choose (hex c₂ (Finset.mem_coe.mp hc₂))
      have ht_eq : tripleOf d₁ = tripleOf d₂ := by
        dsimp only [mapT] at heq; rwa [dite_eq_left (Finset.mem_coe.mp hc₁), dite_eq_left (Finset.mem_coe.mp hc₂)] at heq
      have he1 : WordEquiv (blockWord P d₁ j ∘ subIdx1 K) (blockWord P d₂ j ∘ subIdx1 K) :=
        (canonWord_eq_iff_wordEquiv _ _).mp (congrArg Prod.fst ht_eq)
      have he2 : WordEquiv (blockWord P d₁ j ∘ subIdx2 K) (blockWord P d₂ j ∘ subIdx2 K) :=
        (canonWord_eq_iff_wordEquiv _ _).mp (congrArg (fun x => x.2.1) ht_eq)
      have he3 : WordEquiv (blockWord P d₁ j ∘ subIdx3 K r hr) (blockWord P d₂ j ∘ subIdx3 K r hr) :=
        (canonWord_eq_iff_wordEquiv _ _).mp (congrArg (fun x => x.2.2) ht_eq)
      have hweq := wordEquiv_glue_of_fold hr he1 he2 he3 (hfold_bw d₁ h1.1) (hfold_bw d₂ h2.1)
      rw [← h1.2, ← h2.2]; exact (canonWord_eq_iff_wordEquiv _ _).mpr hweq
    have hmapT_sub : (Prd.image (fun d => canonWord (blockWord P d j))).image mapT ⊆ C1 ×ˢ (C2 ×ˢ C3) := by
      intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [mapT]; rw [dite_eq_left hc]
      have hd_m := (Classical.choose_spec (hex c hc)).1
      refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hd_m),
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hd_m),
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hd_m)⟩⟩
    have hc1 := card_canonWord_of_compress_pred (M_len := 2 * K) (by omega) ht W1 (by
      intro v hv; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
      exact (((mem_Prd_SLr_iff P L K S Lset r t_pred d).mp hd).2 hr j).1)
    have hc2 := card_canonWord_of_compress_pred (M_len := 2 * K) (by omega) ht W2 (by
      intro v hv; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
      exact (((mem_Prd_SLr_iff P L K S Lset r t_pred d).mp hd).2 hr j).2.1)
    have hc3 := card_canonWord_of_compress_pred (M_len := 2 * K) (by omega) ht W3 (by
      intro v hv; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
      exact (((mem_Prd_SLr_iff P L K S Lset r t_pred d).mp hd).2 hr j).2.2)
    have h2pow : 2 ^ K * (2 ^ K * 2 ^ (2 * (K - r))) ≤ 2 ^ (4 * K) := by
      rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    calc (Prd.image (fun d => canonWord (blockWord P d j))).card
        = ((Prd.image (fun d => canonWord (blockWord P d j))).image mapT).card :=
            (Finset.card_image_of_injOn hmapT_inj).symm
      _ ≤ (C1 ×ˢ (C2 ×ˢ C3)).card := Finset.card_le_card hmapT_sub
      _ = C1.card * (C2.card * C3.card) := by simp [Finset.card_product]
      _ ≤ (2 ^ K * (2 * K + 1) * (max 1 (2 * K)) ^ (t_pred * (2 + t_pred + 2 * t_pred ^ 2))) *
          ((2 ^ K * (2 * K + 1) * (max 1 (2 * K)) ^ (t_pred * (2 + t_pred + 2 * t_pred ^ 2))) *
           (2 ^ (2 * (K - r)) * (2 * K + 1) * (max 1 (2 * K)) ^ (t_pred * (2 + t_pred + 2 * t_pred ^ 2)))) := by
            gcongr
      _ = (2 ^ K * (2 ^ K * 2 ^ (2 * (K - r)))) * (2 * K + 1) ^ 3 *
            (max 1 (2 * K)) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2)) := by
            have h3 : 3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2) =
                t_pred * (2 + t_pred + 2 * t_pred ^ 2) +
                (t_pred * (2 + t_pred + 2 * t_pred ^ 2) + t_pred * (2 + t_pred + 2 * t_pred ^ 2)) := by ring
            rw [h3, pow_add, pow_add]; ring
      _ ≤ 2 ^ (4 * K) * (2 * K + 1) ^ 3 *
            (max 1 (2 * K)) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2)) := by gcongr
  have hcard_sig : ((Prd.image sigOf).card : ℝ) ≤
      (2 : ℝ) ^ (2 * K) *
      (((2 : ℝ) ^ (4 * K) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 *
        ((max 1 (2 * K) : ℕ) : ℝ) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2))) ^ J') := by
    have hsub : Prd.image sigOf ⊆
        (Finset.univ : Finset (Fin (2 * K) → Bool)) ×ˢ
          Fintype.piFinset (fun j : Fin J' => Prd.image (fun d => canonWord (blockWord P d j))) := by
      intro s hs; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun j =>
        Finset.mem_image_of_mem _ hd⟩
    have hnat : (Prd.image sigOf).card ≤
        2 ^ (2 * K) *
        (2 ^ (4 * K) * (2 * K + 1) ^ 3 * (max 1 (2 * K)) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2))) ^ J' := by
      calc (Prd.image sigOf).card
          ≤ ((Finset.univ : Finset (Fin (2 * K) → Bool)) ×ˢ
              Fintype.piFinset (fun j : Fin J' => Prd.image (fun d => canonWord (blockWord P d j)))).card :=
              Finset.card_le_card hsub
        _ = 2 ^ (2 * K) * ∏ j : Fin J', (Prd.image (fun d => canonWord (blockWord P d j))).card := by
              simp [Finset.card_product, Fintype.card_piFinset, Fintype.card_pi]
        _ ≤ 2 ^ (2 * K) * ∏ _j : Fin J', (2 ^ (4 * K) * (2 * K + 1) ^ 3 *
              (max 1 (2 * K)) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2))) := by
              apply Nat.mul_le_mul_left
              exact Finset.prod_le_prod fun j _ => hcard_j j
        _ = 2 ^ (2 * K) * (2 ^ (4 * K) * (2 * K + 1) ^ 3 *
              (max 1 (2 * K)) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2))) ^ J' := by simp
    exact_mod_cast hnat
  calc ∑ s ∈ Prd.image sigOf, ∑ d ∈ Prd.filter (fun d => sigOf d = s), ∏ p ∈ dStarSet P d, (1 / (p : ℝ))
      ≤ ∑ _s ∈ Prd.image sigOf, (max 1 V) ^ (S.card + (Lset.card + U.card) / 2) := Finset.sum_le_sum hfib
    _ = ((Prd.image sigOf).card : ℝ) * (max 1 V) ^ (S.card + (Lset.card + U.card) / 2) := by simp
    _ ≤ ((2 : ℝ) ^ (2 * K) *
          (((2 : ℝ) ^ (4 * K) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 *
            ((max 1 (2 * K) : ℕ) : ℝ) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2))) ^ J')) *
          (max 1 V) ^ (S.card + (Lset.card + U.card) / 2) :=
          mul_le_mul_of_nonneg_right hcard_sig (pow_nonneg (le_trans zero_le_one (le_max_left 1 V)) _)

/-- Predictable walk contribution to `E_{S,L,U,r}` (combining Lemma 10.1 and Prop. 10.10). -/
theorem pilatte_predictable_E_bound {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀)
    {L : ℕ} {a b : ℤ} {S Lset U : Finset (Fin (2 * K) × Fin J')}
    (hpart : IsPartition3 S Lset U) {r t_pred : ℕ} (hr : r ≤ K) (ht : 1 ≤ t_pred)
    (hN_ge : ∀ d ∈ Prd_SLr P L K S Lset r t_pred, ∏ p ∈ dStarSet P d, p ≤ (Finset.Icc a b).card) :
    ∑ d ∈ Prd_SLr P L K S Lset r t_pred, |innerSumSLU P L a b Lset U d| ≤
      2 * (2 : ℝ) ^ S.card * ((Finset.Icc a b).card : ℝ) *
      ((2 : ℝ) ^ (2 * K) *
        (((2 : ℝ) ^ (4 * K) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 *
          ((max 1 (2 * K) : ℕ) : ℝ) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2))) ^ J') *
        (max 1 V) ^ (S.card + (Lset.card + U.card) / 2)) := by
  have hH0_le1 : H₀ ^ (-(U.card : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hH₀ (by linarith [Nat.cast_nonneg (α := ℝ) U.card])
  have h1 : ∀ d ∈ Prd_SLr P L K S Lset r t_pred,
      |innerSumSLU P L a b Lset U d| ≤
        2 * (2 : ℝ) ^ S.card * ((Finset.Icc a b).card : ℝ) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
    intro d hd
    have hdin := ((mem_Prd_SLr_iff P L K S Lset r t_pred d).mp hd).1
    have hbase := abs_innerSumSLU_le hP hH₀ L a b hpart hdin.1 hdin.2.1 (hN_ge d hd)
    calc |innerSumSLU P L a b Lset U d|
        ≤ 2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card * H₀ ^ (-(U.card : ℝ) / 2) *
            ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := hbase
      _ ≤ 2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card * 1 *
            ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
            have hnn : 0 ≤ ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
            have hpref : 0 ≤ 2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH0_le1 hpref) hnn
      _ = 2 * (2 : ℝ) ^ S.card * ((Finset.Icc a b).card : ℝ) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by ring
  calc ∑ d ∈ Prd_SLr P L K S Lset r t_pred, |innerSumSLU P L a b Lset U d|
      ≤ ∑ d ∈ Prd_SLr P L K S Lset r t_pred,
          (2 * (2 : ℝ) ^ S.card * ((Finset.Icc a b).card : ℝ) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ))) :=
          Finset.sum_le_sum h1
    _ = 2 * (2 : ℝ) ^ S.card * ((Finset.Icc a b).card : ℝ) *
          ∑ d ∈ Prd_SLr P L K S Lset r t_pred, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ 2 * (2 : ℝ) ^ S.card * ((Finset.Icc a b).card : ℝ) *
          ((2 : ℝ) ^ (2 * K) *
            (((2 : ℝ) ^ (4 * K) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 *
              ((max 1 (2 * K) : ℕ) : ℝ) ^ (3 * t_pred * (2 + t_pred + 2 * t_pred ^ 2))) ^ J') *
            (max 1 V) ^ (S.card + (Lset.card + U.card) / 2)) :=
          mul_le_mul_of_nonneg_left (pilatte_prop_10_10 hP hpart hr ht) (by positivity)

/-- Concrete non-vacuity witness for `pilatte_prop_10_10`:
for `K = 1, J' = 1, P = {3}, L = 2, r = 1, t_pred = 1`, `Prd_{∅, univ, 1}` satisfies Prop. 10.10. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3}
    ∑ d ∈ Prd_SLr P 2 1 ∅ Finset.univ 1 1, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ (2 * 1) *
      (((2 : ℝ) ^ (4 * 1) * ((2 * 1 + 1 : ℕ) : ℝ) ^ 3 *
        ((max 1 (2 * 1) : ℕ) : ℝ) ^ (3 * 1 * (2 + 1 + 2 * 1 ^ 2))) ^ 1) *
      (max 1 (1 : ℝ)) ^ ((∅ : Finset (Fin 2 × Fin 1)).card +
        ((Finset.univ : Finset (Fin 2 × Fin 1)).card + (∅ : Finset (Fin 2 × Fin 1)).card) / 2) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3} : Finset ℕ)) 2 5 1 := by
    refine ⟨fun _ p hp => ?_, fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
      fun _ => by simp; norm_num⟩
    simp at hp; subst hp; exact ⟨by decide, by norm_num, by norm_num⟩
  have hpart : IsPartition3 (∅ : Finset (Fin 2 × Fin 1)) Finset.univ ∅ :=
    ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_right _, by simp⟩
  exact pilatte_prop_10_10 hP hpart le_rfl le_rfl

end

end BallotBessel.PilatteWalks
