/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteTrace.UnpredictableWordsBase
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pilatte §12.1 (Part 2): Pattern (2), Lemmas 12.7–12.8 & Proposition 12.10

This module completes Pilatte (`arXiv:2310.19357`) §12.1:
- `HasUnpPattern2`: asymmetric missing-letter configuration (unified across forward/reversed
  orientations of both `x` and `y` and both left/right placements);
- `pilatte_lemma_12_7` & `pilatte_lemma_12_8`;
- **Pilatte Proposition 12.10** (`pilatte_prop_12_10`): every word `w : Fin n → α` with
  `¬ IsTPredictable t w`, `1 ≤ m`, and `(8 * m + 1) ^ 12 + 2 ≤ t` satisfies either
  `HasSeparatedReps w m` or `HasUnpPattern2 w m`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open Finset BallotBessel.PilatteWalks

noncomputable section

/-- **Pilatte Proposition 12.10 Pattern (2):** Asymmetric missing-letter configuration on a word
`w : Fin n → α`, unified across forward/reversed orientations of both `x` and `y` and both
left/right relative placements of `x` and `y`. -/
def HasUnpPattern2 {α : Type*} {n : ℕ} (w : Fin n → α) (m : ℕ) : Prop :=
  ∃ (x : Fin (m + 1) → Fin n) (z : Fin m → Fin n) (y : Fin (m + 1) → Fin n),
    ((∀ i : Fin m, x i.castSucc < z i ∧ z i < x i.succ) ∨
     (∀ i : Fin m, x i.succ < z i ∧ z i < x i.castSucc)) ∧
    (StrictMono y ∨ StrictAnti y) ∧
    ((∀ i j : Fin (m + 1), x i < y j) ∨ (∀ i j : Fin (m + 1), y j < x i)) ∧
    (∀ i : Fin (m + 1), w (x i) = w (y i)) ∧
    (∀ (i : Fin m) (k : Fin n),
      (min (x 0) (x i.castSucc) ≤ k ∧ k ≤ max (x 0) (x i.castSucc) ∨
       min (y 0) (y i.succ) ≤ k ∧ k ≤ max (y 0) (y i.succ)) → w k ≠ w (z i)) ∧
    (∀ (i : Fin m) (k : Fin n),
      min (x 0) (z i) ≤ k ∧ k ≤ max (x 0) (z i) → w k ≠ w (x i.succ))

/-- **Pilatte Lemma 12.7 (unified index form on a single word `w`):** Given two disjoint injective
monotone index sequences `q₁, q₂ : Fin (4*m + 1) → Fin n` on `w` (each strictly monotone or strictly
antitone) with `w (q₁ j) = w (q₂ j)` and distinct consecutive segment images, `HasUnpPattern2 w m`
holds. -/
theorem pilatte_lemma_12_7 {α : Type*} [DecidableEq α] {n m : ℕ}
    (w : Fin n → α)
    (q₁ q₂ : Fin (4 * m + 1) → Fin n)
    (hq₁ : StrictMono q₁ ∨ StrictAnti q₁)
    (hq₂ : StrictMono q₂ ∨ StrictAnti q₂)
    (hdisj : (∀ i j, q₁ i < q₂ j) ∨ (∀ i j, q₂ j < q₁ i))
    (hinj₁ : ∀ a b : Fin n, min (q₁ 0) (q₁ (Fin.last (4 * m))) ≤ a →
      a ≤ max (q₁ 0) (q₁ (Fin.last (4 * m))) →
      min (q₁ 0) (q₁ (Fin.last (4 * m))) ≤ b →
      b ≤ max (q₁ 0) (q₁ (Fin.last (4 * m))) → w a = w b → a = b)
    (hinj₂ : ∀ a b : Fin n, min (q₂ 0) (q₂ (Fin.last (4 * m))) ≤ a →
      a ≤ max (q₂ 0) (q₂ (Fin.last (4 * m))) →
      min (q₂ 0) (q₂ (Fin.last (4 * m))) ≤ b →
      b ≤ max (q₂ 0) (q₂ (Fin.last (4 * m))) → w a = w b → a = b)
    (hmatch : ∀ j : Fin (4 * m + 1), w (q₁ j) = w (q₂ j))
    (hseg : ∀ j : Fin (4 * m),
      segImg w (min (q₁ j.castSucc) (q₁ j.succ)) (max (q₁ j.castSucc) (q₁ j.succ)) ≠
      segImg w (min (q₂ j.castSucc) (q₂ j.succ)) (max (q₂ j.castSucc) (q₂ j.succ))) :
    HasUnpPattern2 w m := by
  classical
  have hcore : ∀ (r₁ r₂ : Fin (4 * m + 1) → Fin n),
      (StrictMono r₁ ∨ StrictAnti r₁) → (StrictMono r₂ ∨ StrictAnti r₂) →
      ((∀ i j, r₁ i < r₂ j) ∨ (∀ i j, r₂ j < r₁ i)) →
      (∀ a b : Fin n, min (r₁ 0) (r₁ (Fin.last (4 * m))) ≤ a →
        a ≤ max (r₁ 0) (r₁ (Fin.last (4 * m))) →
        min (r₁ 0) (r₁ (Fin.last (4 * m))) ≤ b →
        b ≤ max (r₁ 0) (r₁ (Fin.last (4 * m))) → w a = w b → a = b) →
      (∀ a b : Fin n, min (r₂ 0) (r₂ (Fin.last (4 * m))) ≤ a →
        a ≤ max (r₂ 0) (r₂ (Fin.last (4 * m))) →
        min (r₂ 0) (r₂ (Fin.last (4 * m))) ≤ b →
        b ≤ max (r₂ 0) (r₂ (Fin.last (4 * m))) → w a = w b → a = b) →
      (∀ j : Fin (4 * m + 1), w (r₁ j) = w (r₂ j)) →
      2 * m ≤ (Finset.univ.filter fun j : Fin (4 * m) =>
        ∃ x : Fin n, min (r₁ j.castSucc) (r₁ j.succ) ≤ x ∧ x ≤ max (r₁ j.castSucc) (r₁ j.succ) ∧
          w x ∉ segImg w (min (r₂ j.castSucc) (r₂ j.succ)) (max (r₂ j.castSucc) (r₂ j.succ))).card →
      HasUnpPattern2 w m := by
    intro r₁ r₂ hr₁ hr₂ hdr hin1 hin2 hmr hJ1
    have hfrom_lt : ∀ (s₁ s₂ : Fin (4 * m + 1) → Fin n),
        (StrictMono s₁ ∨ StrictAnti s₁) → (StrictMono s₂ ∨ StrictAnti s₂) →
        ((∀ i j, s₁ i < s₂ j) ∨ (∀ i j, s₂ j < s₁ i)) →
        (∀ a b : Fin n, min (s₁ 0) (s₁ (Fin.last (4 * m))) ≤ a →
          a ≤ max (s₁ 0) (s₁ (Fin.last (4 * m))) →
          min (s₁ 0) (s₁ (Fin.last (4 * m))) ≤ b →
          b ≤ max (s₁ 0) (s₁ (Fin.last (4 * m))) → w a = w b → a = b) →
        (∀ j : Fin (4 * m + 1), w (s₁ j) = w (s₂ j)) →
        m ≤ (Finset.univ.filter fun j : Fin (4 * m) =>
          ∃ x : Fin n, min (s₁ j.castSucc) (s₁ j.succ) < x ∧ x < max (s₁ j.castSucc) (s₁ j.succ) ∧
            ∀ k : Fin n, min (s₂ 0) (s₂ j.succ) ≤ k → k ≤ max (s₂ 0) (s₂ j.succ) → w k ≠ w x).card →
        HasUnpPattern2 w m := by
      intro s₁ s₂ hs₁ hs₂ hds hins1 hms hcard
      let Jlt := Finset.univ.filter fun j : Fin (4 * m) =>
        ∃ x : Fin n, min (s₁ j.castSucc) (s₁ j.succ) < x ∧ x < max (s₁ j.castSucc) (s₁ j.succ) ∧
          ∀ k : Fin n, min (s₂ 0) (s₂ j.succ) ≤ k → k ≤ max (s₂ 0) (s₂ j.succ) → w k ≠ w x
      let emb := Jlt.orderEmbOfFin rfl
      let idx : Fin m → Fin (4 * m) := fun i => emb ⟨i.1, lt_of_lt_of_le i.2 hcard⟩
      have hidx_mono : StrictMono idx := fun i j hij => emb.strictMono (by exact hij)
      have hidx_spec : ∀ i : Fin m, ∃ x : Fin n,
          min (s₁ (idx i).castSucc) (s₁ (idx i).succ) < x ∧
          x < max (s₁ (idx i).castSucc) (s₁ (idx i).succ) ∧
          ∀ k : Fin n, min (s₂ 0) (s₂ (idx i).succ) ≤ k → k ≤ max (s₂ 0) (s₂ (idx i).succ) → w k ≠ w x :=
        fun i => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Jlt rfl ⟨i.1, lt_of_lt_of_le i.2 hcard⟩)).2
      choose z hz using hidx_spec
      let anchor : Fin (m + 1) → Fin (4 * m + 1) := fun i =>
        if h : i.1 = 0 then 0 else (idx ⟨i.1 - 1, by have := i.2; omega⟩).succ
      have hanc_mono : StrictMono anchor := by
        intro i j hij
        have hij' : i.1 < j.1 := hij
        dsimp only [anchor]
        by_cases hi0 : i.1 = 0
        · rw [dite_eq_left hi0, dite_eq_right (by omega)]
          exact Fin.succ_pos _
        · rw [dite_eq_right hi0, dite_eq_right (by omega)]
          exact Fin.succ_lt_succ_iff.mpr (hidx_mono (by show i.1 - 1 < j.1 - 1; omega))
      have hanc_le_idx : ∀ i : Fin m, anchor i.castSucc ≤ (idx i).castSucc := by
        intro i; dsimp only [anchor]
        by_cases hi0 : i.1 = 0
        · have hi0' : i.castSucc.1 = 0 := by simp [hi0]
          rw [dite_eq_left hi0']; exact Fin.zero_le _
        · have hi0' : i.castSucc.1 ≠ 0 := by simp [hi0]
          rw [dite_eq_right hi0']
          have hlt : idx ⟨i.1 - 1, by omega⟩ < idx i := hidx_mono (by show i.1 - 1 < i.1; omega)
          show (idx ⟨i.1 - 1, by omega⟩).1 + 1 ≤ (idx i).1; exact hlt
      have hanc_succ : ∀ i : Fin m, anchor i.succ = (idx i).succ := by
        intro i; dsimp only [anchor]; rw [dite_eq_right (by simp)]; simp
      let x : Fin (m + 1) → Fin n := fun i => s₁ (anchor i)
      let y : Fin (m + 1) → Fin n := fun i => s₂ (anchor i)
      have hs1_in : ∀ (a : Fin (4 * m + 1)),
          min (s₁ 0) (s₁ (Fin.last (4 * m))) ≤ s₁ a ∧ s₁ a ≤ max (s₁ 0) (s₁ (Fin.last (4 * m))) := by
        intro a; rcases hs₁ with hm | ha
        · rw [min_eq_left (hm.monotone (Fin.zero_le _)), max_eq_right (hm.monotone (Fin.zero_le _))]
          exact ⟨hm.monotone (Fin.zero_le a), hm.monotone (Fin.le_last a)⟩
        · rw [min_eq_right (ha.antitone (Fin.zero_le _)), max_eq_left (ha.antitone (Fin.zero_le _))]
          exact ⟨ha.antitone (Fin.le_last a), ha.antitone (Fin.zero_le a)⟩
      refine ⟨x, z, y, ?_, hs₂.imp (fun h => h.comp hanc_mono) (fun h => h.comp_strictMono hanc_mono),
        hds.imp (fun h i j => h _ _) (fun h i j => h _ _), fun i => hms (anchor i), ?_, ?_⟩
      · rcases hs₁ with hm | ha
        · left; intro i
          have h1 := (hz i).1; have h2 := (hz i).2.1
          have hstep : s₁ (idx i).castSucc ≤ s₁ (idx i).succ := (hm Fin.castSucc_lt_succ).le
          rw [min_eq_left hstep] at h1; rw [max_eq_right hstep] at h2
          exact ⟨lt_of_le_of_lt (hm.monotone (hanc_le_idx i)) h1, by dsimp [x]; rw [hanc_succ i]; exact h2⟩
        · right; intro i
          have h1 := (hz i).1; have h2 := (hz i).2.1
          have hstep : s₁ (idx i).succ ≤ s₁ (idx i).castSucc := (ha Fin.castSucc_lt_succ).le
          rw [min_eq_right hstep] at h1; rw [max_eq_left hstep] at h2
          exact ⟨by dsimp [x]; rw [hanc_succ i]; exact h1, lt_of_lt_of_le h2 (ha.antitone (hanc_le_idx i))⟩
      · intro i k hk
        rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
        · intro heq
          have hz_in : min (s₁ 0) (s₁ (Fin.last (4 * m))) ≤ z i ∧
              z i ≤ max (s₁ 0) (s₁ (Fin.last (4 * m))) := by
            have h1 := hs1_in (idx i).castSucc; have h2 := hs1_in (idx i).succ
            exact ⟨le_trans (le_min h1.1 h2.1) (hz i).1.le, le_trans (hz i).2.1.le (max_le h1.2 h2.2)⟩
          have hk_in : min (s₁ 0) (s₁ (Fin.last (4 * m))) ≤ k ∧
              k ≤ max (s₁ 0) (s₁ (Fin.last (4 * m))) := by
            have h1 := hs1_in (anchor 0); have h2 := hs1_in (anchor i.castSucc)
            exact ⟨le_trans (le_min h1.1 h2.1) hk1, le_trans hk2 (max_le h1.2 h2.2)⟩
          have hkz : k = z i := hins1 k (z i) hk_in.1 hk_in.2 hz_in.1 hz_in.2 heq
          subst hkz
          rcases hs₁ with hm | ha
          · have hmax : max (x 0) (x i.castSucc) = x i.castSucc :=
              max_eq_right (hm.monotone (hanc_mono.monotone (Fin.zero_le _)))
            rw [hmax] at hk2
            have hstep : s₁ (idx i).castSucc ≤ s₁ (idx i).succ := (hm Fin.castSucc_lt_succ).le
            have hlt : x i.castSucc < z i :=
              lt_of_le_of_lt (hm.monotone (hanc_le_idx i)) (by have := (hz i).1; rwa [min_eq_left hstep] at this)
            exact not_lt.mpr hk2 hlt
          · have hmin : min (x 0) (x i.castSucc) = x i.castSucc :=
              min_eq_right (ha.antitone (hanc_mono.monotone (Fin.zero_le _)))
            rw [hmin] at hk1
            have hstep : s₁ (idx i).succ ≤ s₁ (idx i).castSucc := (ha Fin.castSucc_lt_succ).le
            have hgt : z i < x i.castSucc :=
              lt_of_lt_of_le (by have := (hz i).2.1; rwa [max_eq_left hstep] at this) (ha.antitone (hanc_le_idx i))
            exact not_lt.mpr hk1 hgt
        · dsimp only [y] at hk1 hk2
          have ha0 : anchor 0 = 0 := by simp [anchor]
          rw [ha0, hanc_succ i] at hk1 hk2
          exact (hz i).2.2 k hk1 hk2
      · intro i k hk heq
        obtain ⟨hk1, hk2⟩ := hk
        have hz_in : min (s₁ 0) (s₁ (Fin.last (4 * m))) ≤ z i ∧
            z i ≤ max (s₁ 0) (s₁ (Fin.last (4 * m))) := by
          have h1 := hs1_in (idx i).castSucc; have h2 := hs1_in (idx i).succ
          exact ⟨le_trans (le_min h1.1 h2.1) (hz i).1.le, le_trans (hz i).2.1.le (max_le h1.2 h2.2)⟩
        have hk_in : min (s₁ 0) (s₁ (Fin.last (4 * m))) ≤ k ∧
            k ≤ max (s₁ 0) (s₁ (Fin.last (4 * m))) := by
          have h1 := hs1_in (anchor 0)
          exact ⟨le_trans (le_min h1.1 hz_in.1) hk1, le_trans hk2 (max_le h1.2 hz_in.2)⟩
        have hx_in := hs1_in (anchor i.succ)
        have hkx : k = x i.succ := hins1 k (x i.succ) hk_in.1 hk_in.2 hx_in.1 hx_in.2 heq
        subst hkx
        rcases hs₁ with hm | ha
        · have hstep : s₁ (idx i).castSucc ≤ s₁ (idx i).succ := (hm Fin.castSucc_lt_succ).le
          have hltz : z i < x i.succ := by
            have := (hz i).2.1; rw [max_eq_right hstep] at this
            dsimp [x]; rw [hanc_succ i]; exact this
          have h0z : x 0 < z i := lt_of_le_of_lt (hm.monotone (Fin.zero_le _))
            (by have := (hz i).1; rwa [min_eq_left hstep] at this)
          rw [max_eq_right h0z.le] at hk2
          exact not_lt.mpr hk2 hltz
        · have hstep : s₁ (idx i).succ ≤ s₁ (idx i).castSucc := (ha Fin.castSucc_lt_succ).le
          have hgtz : x i.succ < z i := by
            have := (hz i).1; rw [min_eq_right hstep] at this
            dsimp [x]; rw [hanc_succ i]; exact this
          have h0z : z i < x 0 := lt_of_lt_of_le
            (by have := (hz i).2.1; rwa [max_eq_left hstep] at this)
            (ha.antitone (Fin.zero_le _))
          rw [min_eq_right h0z.le] at hk1
          exact not_lt.mpr hk1 hgtz
    let J1 := Finset.univ.filter fun j : Fin (4 * m) =>
      ∃ x : Fin n, min (r₁ j.castSucc) (r₁ j.succ) ≤ x ∧ x ≤ max (r₁ j.castSucc) (r₁ j.succ) ∧
        w x ∉ segImg w (min (r₂ j.castSucc) (r₂ j.succ)) (max (r₂ j.castSucc) (r₂ j.succ))
    let Jlt := Finset.univ.filter fun j : Fin (4 * m) =>
      ∃ x : Fin n, min (r₁ j.castSucc) (r₁ j.succ) < x ∧ x < max (r₁ j.castSucc) (r₁ j.succ) ∧
        ∀ k : Fin n, min (r₂ 0) (r₂ j.succ) ≤ k → k ≤ max (r₂ 0) (r₂ j.succ) → w k ≠ w x
    let Jgt := Finset.univ.filter fun j : Fin (4 * m) =>
      ∃ x : Fin n, min (r₁ j.castSucc) (r₁ j.succ) < x ∧ x < max (r₁ j.castSucc) (r₁ j.succ) ∧
        ∀ k : Fin n, min (r₂ j.castSucc) (r₂ (Fin.last (4 * m))) ≤ k →
          k ≤ max (r₂ j.castSucc) (r₂ (Fin.last (4 * m))) → w k ≠ w x
    have hcov : J1 ⊆ Jlt ∪ Jgt := by
      intro j hj
      obtain ⟨x, hx1, hx2, hxnot⟩ := (Finset.mem_filter.mp hj).2
      have hstrict1 : min (r₁ j.castSucc) (r₁ j.succ) < x := by
        refine lt_of_le_of_ne hx1 (fun heq => hxnot ?_)
        rw [← heq]; unfold segImg
        rcases min_choice (r₁ j.castSucc) (r₁ j.succ) with h | h <;> rw [h]
        · exact Finset.mem_image.mpr ⟨r₂ j.castSucc, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, min_le_left _ _, le_max_left _ _⟩, (hmr j.castSucc).symm⟩
        · exact Finset.mem_image.mpr ⟨r₂ j.succ, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, min_le_right _ _, le_max_right _ _⟩, (hmr j.succ).symm⟩
      have hstrict2 : x < max (r₁ j.castSucc) (r₁ j.succ) := by
        refine lt_of_le_of_ne hx2 (fun heq => hxnot ?_)
        rw [heq]; unfold segImg
        rcases max_choice (r₁ j.castSucc) (r₁ j.succ) with h | h <;> rw [h]
        · exact Finset.mem_image.mpr ⟨r₂ j.castSucc, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, min_le_left _ _, le_max_left _ _⟩, (hmr j.castSucc).symm⟩
        · exact Finset.mem_image.mpr ⟨r₂ j.succ, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, min_le_right _ _, le_max_right _ _⟩, (hmr j.succ).symm⟩
      by_cases h1 : ∀ k : Fin n, min (r₂ 0) (r₂ j.succ) ≤ k → k ≤ max (r₂ 0) (r₂ j.succ) → w k ≠ w x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hstrict1, hstrict2, h1⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hstrict1, hstrict2, ?_⟩
        push Not at h1
        obtain ⟨k₁, hk1a, hk1b, hwk1⟩ := h1
        intro k₂ hk2a hk2b hwk2
        have hr2_in : ∀ (a : Fin (4 * m + 1)),
            min (r₂ 0) (r₂ (Fin.last (4 * m))) ≤ r₂ a ∧ r₂ a ≤ max (r₂ 0) (r₂ (Fin.last (4 * m))) := by
          intro a; rcases hr₂ with hm | ha
          · rw [min_eq_left (hm.monotone (Fin.zero_le _)), max_eq_right (hm.monotone (Fin.zero_le _))]
            exact ⟨hm.monotone (Fin.zero_le a), hm.monotone (Fin.le_last a)⟩
          · rw [min_eq_right (ha.antitone (Fin.zero_le _)), max_eq_left (ha.antitone (Fin.zero_le _))]
            exact ⟨ha.antitone (Fin.le_last a), ha.antitone (Fin.zero_le a)⟩
        have hk1_in : min (r₂ 0) (r₂ (Fin.last (4 * m))) ≤ k₁ ∧ k₁ ≤ max (r₂ 0) (r₂ (Fin.last (4 * m))) := by
          have ha := hr2_in 0; have hb := hr2_in j.succ
          exact ⟨le_trans (le_min ha.1 hb.1) hk1a, le_trans hk1b (max_le ha.2 hb.2)⟩
        have hk2_in : min (r₂ 0) (r₂ (Fin.last (4 * m))) ≤ k₂ ∧ k₂ ≤ max (r₂ 0) (r₂ (Fin.last (4 * m))) := by
          have ha := hr2_in j.castSucc; have hb := hr2_in (Fin.last (4 * m))
          exact ⟨le_trans (le_min ha.1 hb.1) hk2a, le_trans hk2b (max_le ha.2 hb.2)⟩
        have hk12 : k₁ = k₂ := hin2 k₁ k₂ hk1_in.1 hk1_in.2 hk2_in.1 hk2_in.2 (hwk1.trans hwk2.symm)
        subst hk12
        apply hxnot; unfold segImg
        refine Finset.mem_image.mpr ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hwk1⟩
        · rcases hr₂ with hm | ha
          · rw [min_eq_left (hm Fin.castSucc_lt_succ).le]
            rwa [min_eq_left (hm.monotone (Fin.le_last _))] at hk2a
          · rw [min_eq_right (ha Fin.castSucc_lt_succ).le]
            rwa [min_eq_right (ha.antitone (Fin.zero_le _))] at hk1a
        · rcases hr₂ with hm | ha
          · rw [max_eq_right (hm Fin.castSucc_lt_succ).le]
            rwa [max_eq_right (hm.monotone (Fin.zero_le _))] at hk1b
          · rw [max_eq_left (ha Fin.castSucc_lt_succ).le]
            rwa [max_eq_left (ha.antitone (Fin.le_last _))] at hk2b
    have hsum_card : 2 * m ≤ Jlt.card + Jgt.card :=
      le_trans hJ1 (le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _))
    by_cases hlt : m ≤ Jlt.card
    · exact hfrom_lt r₁ r₂ hr₁ hr₂ hdr hin1 hmr hlt
    · have hgt : m ≤ Jgt.card := by omega
      let s₁ : Fin (4 * m + 1) → Fin n := fun i => r₁ i.rev
      let s₂ : Fin (4 * m + 1) → Fin n := fun i => r₂ i.rev
      apply hfrom_lt s₁ s₂
        (hr₁.elim (fun h => Or.inr (fun a b hab => h (Fin.rev_lt_rev.mpr hab)))
          (fun h => Or.inl (fun a b hab => h (Fin.rev_lt_rev.mpr hab))))
        (hr₂.elim (fun h => Or.inr (fun a b hab => h (Fin.rev_lt_rev.mpr hab)))
          (fun h => Or.inl (fun a b hab => h (Fin.rev_lt_rev.mpr hab))))
        (hdr.imp (fun h i j => h _ _) (fun h i j => h _ _))
        (fun a b ha1 ha2 hb1 hb2 => by
          have h0 : s₁ 0 = r₁ (Fin.last (4 * m)) := by simp [s₁]
          have hL : s₁ (Fin.last (4 * m)) = r₁ 0 := by simp [s₁]
          rw [h0, hL, min_comm] at ha1 hb1
          rw [h0, hL, max_comm] at ha2 hb2
          exact hin1 a b ha1 ha2 hb1 hb2)
        (fun j => hmr j.rev)
      have hcard_eq : Jgt.card ≤ (Finset.univ.filter fun j : Fin (4 * m) =>
          ∃ x : Fin n, min (s₁ j.castSucc) (s₁ j.succ) < x ∧ x < max (s₁ j.castSucc) (s₁ j.succ) ∧
            ∀ k : Fin n, min (s₂ 0) (s₂ j.succ) ≤ k → k ≤ max (s₂ 0) (s₂ j.succ) → w k ≠ w x).card := by
        refine Finset.card_le_card_of_injOn Fin.rev (fun j hj => ?_) (fun _ _ _ _ h => Fin.rev_injective h)
        obtain ⟨x, hx1, hx2, hxnot⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, ?_, ?_, ?_⟩
        · have hc : j.rev.castSucc.rev = j.succ := Fin.ext (by simp; omega)
          have hs : j.rev.succ.rev = j.castSucc := Fin.ext (by simp; omega)
          dsimp only [s₁]; rw [hc, hs, min_comm]; exact hx1
        · have hc : j.rev.castSucc.rev = j.succ := Fin.ext (by simp; omega)
          have hs : j.rev.succ.rev = j.castSucc := Fin.ext (by simp; omega)
          dsimp only [s₁]; rw [hc, hs, max_comm]; exact hx2
        · intro k hk1 hk2
          have h0 : s₂ 0 = r₂ (Fin.last (4 * m)) := by simp [s₂]
          have hs : s₂ j.rev.succ = r₂ j.castSucc := by dsimp [s₂]; congr 1; exact Fin.ext (by simp; omega)
          rw [h0, hs, min_comm] at hk1; rw [h0, hs, max_comm] at hk2
          exact hxnot k hk1 hk2
      exact le_trans hgt hcard_eq
  let J1 := Finset.univ.filter fun j : Fin (4 * m) =>
    ∃ x : Fin n, min (q₁ j.castSucc) (q₁ j.succ) ≤ x ∧ x ≤ max (q₁ j.castSucc) (q₁ j.succ) ∧
      w x ∉ segImg w (min (q₂ j.castSucc) (q₂ j.succ)) (max (q₂ j.castSucc) (q₂ j.succ))
  let J2 := Finset.univ.filter fun j : Fin (4 * m) =>
    ∃ x : Fin n, min (q₂ j.castSucc) (q₂ j.succ) ≤ x ∧ x ≤ max (q₂ j.castSucc) (q₂ j.succ) ∧
      w x ∉ segImg w (min (q₁ j.castSucc) (q₁ j.succ)) (max (q₁ j.castSucc) (q₁ j.succ))
  have huniv : Finset.univ ⊆ J1 ∪ J2 := by
    intro j _
    by_contra hnot
    have hnot1 : j ∉ J1 := fun h => hnot (Finset.mem_union_left _ h)
    have hnot2 : j ∉ J2 := fun h => hnot (Finset.mem_union_right _ h)
    apply hseg j
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.mp hx
      by_contra hna; exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx1, hx2, hna⟩)
    · intro ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.mp hx
      by_contra hna; exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx1, hx2, hna⟩)
  have hsum : 4 * m ≤ J1.card + J2.card := by
    calc 4 * m = (Finset.univ : Finset (Fin (4 * m))).card := by simp
      _ ≤ (J1 ∪ J2).card := Finset.card_le_card huniv
      _ ≤ J1.card + J2.card := Finset.card_union_le _ _
  by_cases h1 : 2 * m ≤ J1.card
  · exact hcore q₁ q₂ hq₁ hq₂ hdisj hinj₁ hinj₂ hmatch h1
  · exact hcore q₂ q₁ hq₂ hq₁
      (hdisj.elim (fun h => Or.inr fun i j => h j i) (fun h => Or.inl fun i j => h j i))
      hinj₂ hinj₁ (fun j => (hmatch j).symm) (show 2 * m ≤ J2.card by omega)

/-- **Pilatte Lemma 12.8 (combined on `w`):** Combining Lemmas 12.6 and 12.7 on two disjoint
injective monotone segments of `w` sharing `8*m + 1` letters with variable neighbours. -/
theorem pilatte_lemma_12_8 {α : Type*} [DecidableEq α] {n m : ℕ}
    (w : Fin n → α)
    (p₁ p₂ : Fin (8 * m + 1) → Fin n)
    (hp₁ : StrictMono p₁)
    (hp₂ : StrictMono p₂ ∨ StrictAnti p₂)
    (hdisj : ∀ i j, p₁ i < p₂ j)
    (hinj₁ : ∀ a b : Fin n, p₁ 0 ≤ a → a ≤ p₁ (Fin.last (8 * m)) →
      p₁ 0 ≤ b → b ≤ p₁ (Fin.last (8 * m)) → w a = w b → a = b)
    (hinj₂ : ∀ a b : Fin n, min (p₂ 0) (p₂ (Fin.last (8 * m))) ≤ a →
      a ≤ max (p₂ 0) (p₂ (Fin.last (8 * m))) →
      min (p₂ 0) (p₂ (Fin.last (8 * m))) ≤ b →
      b ≤ max (p₂ 0) (p₂ (Fin.last (8 * m))) → w a = w b → a = b)
    (hmatch : ∀ k : Fin (8 * m + 1), w (p₁ k) = w (p₂ k))
    (hvar : ∀ k : Fin (8 * m + 1), 0 < k.1 → k.1 < 8 * m → wordNeigh w (p₁ k) ≠ wordNeigh w (p₂ k)) :
    HasUnpPattern2 w m := by
  let cast8 : Fin (2 * (4 * m) + 1) → Fin (8 * m + 1) := fun k => ⟨k.1, by have := k.2; omega⟩
  have hcast_last : cast8 (Fin.last (2 * (4 * m))) = Fin.last (8 * m) := Fin.ext (by simp [cast8]; omega)
  have hcast_zero : cast8 0 = 0 := Fin.ext rfl
  rcases hp₂ with hp2_m | hp2_a
  · obtain ⟨q₁, q₂, h01, h02, hl1, hl2, hmq1, hmq2, hqm, hqseg⟩ :=
      pilatte_lemma_12_6 (m := 4 * m) w w (p₁ ∘ cast8) (p₂ ∘ cast8)
        (fun a b hab => hp₁ (by exact hab)) (fun a b hab => hp2_m (by exact hab))
        (fun x y hx1 hx2 hy1 hy2 => by
          dsimp only [Function.comp] at hx1 hx2 hy1 hy2
          rw [hcast_zero] at hx1 hy1; rw [hcast_last] at hx2 hy2
          exact hinj₁ x y hx1 hx2 hy1 hy2)
        (fun x y hx1 hx2 hy1 hy2 => by
          dsimp only [Function.comp] at hx1 hx2 hy1 hy2
          rw [hcast_zero] at hx1 hy1; rw [hcast_last] at hx2 hy2
          exact hinj₂ x y
            (by rwa [min_eq_left (hp2_m.monotone (Fin.zero_le _))])
            (by rwa [max_eq_right (hp2_m.monotone (Fin.zero_le _))])
            (by rwa [min_eq_left (hp2_m.monotone (Fin.zero_le _))])
            (by rwa [max_eq_right (hp2_m.monotone (Fin.zero_le _))]))
        (fun k => hmatch (cast8 k))
        (fun k h1 h2 => hvar (cast8 k) h1 (by dsimp [cast8]; omega))
    dsimp only [Function.comp] at h01 h02 hl1 hl2
    rw [hcast_zero] at h01 h02; rw [hcast_last] at hl1 hl2
    refine pilatte_lemma_12_7 w q₁ q₂ (Or.inl hmq1) (Or.inl hmq2)
      (Or.inl fun i j => lt_of_le_of_lt (le_trans (hmq1.monotone (Fin.le_last i)) hl1)
        (lt_of_lt_of_le (hdisj _ 0) (by rw [← h02]; exact hmq2.monotone (Fin.zero_le j))))
      (fun a b ha1 ha2 hb1 hb2 => by
        rw [min_eq_left (hmq1.monotone (Fin.zero_le _)), h01] at ha1 hb1
        rw [max_eq_right (hmq1.monotone (Fin.zero_le _))] at ha2 hb2
        exact hinj₁ a b ha1 (le_trans ha2 hl1) hb1 (le_trans hb2 hl1))
      (fun a b ha1 ha2 hb1 hb2 => by
        rw [min_eq_left (hmq2.monotone (Fin.zero_le _)), h02] at ha1 hb1
        rw [max_eq_right (hmq2.monotone (Fin.zero_le _))] at ha2 hb2
        exact hinj₂ a b
          (by rwa [min_eq_left (hp2_m.monotone (Fin.zero_le _))])
          (by rw [max_eq_right (hp2_m.monotone (Fin.zero_le _))]; exact le_trans ha2 hl2)
          (by rwa [min_eq_left (hp2_m.monotone (Fin.zero_le _))])
          (by rw [max_eq_right (hp2_m.monotone (Fin.zero_le _))]; exact le_trans hb2 hl2))
      hqm (fun j => by
        rw [min_eq_left (hmq1 Fin.castSucc_lt_succ).le, max_eq_right (hmq1 Fin.castSucc_lt_succ).le,
            min_eq_left (hmq2 Fin.castSucc_lt_succ).le, max_eq_right (hmq2 Fin.castSucc_lt_succ).le]
        exact hqseg j)
  · let wrev : Fin n → α := fun i => w i.rev
    let p₂r : Fin (8 * m + 1) → Fin n := fun k => (p₂ k).rev
    have hp2r_m : StrictMono p₂r := fun a b hab => Fin.rev_lt_rev.mpr (hp2_a hab)
    have hwn_rev : ∀ i : Fin n, wordNeigh wrev i.rev = wordNeigh w i := by
      intro i; ext x; simp only [wordNeigh, wrev, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, h1 | h2, rfl⟩
        · exact ⟨j.rev, Or.inr (by simp only [Fin.val_rev] at h1 ⊢; have := i.2; have := j.2; omega), rfl⟩
        · exact ⟨j.rev, Or.inl (by simp only [Fin.val_rev] at h2 ⊢; have := i.2; have := j.2; omega), rfl⟩
      · rintro ⟨j, h1 | h2, rfl⟩
        · exact ⟨j.rev, Or.inr (by simp only [Fin.val_rev]; have := i.2; have := j.2; omega), by simp⟩
        · exact ⟨j.rev, Or.inl (by simp only [Fin.val_rev]; have := i.2; have := j.2; omega), by simp⟩
    obtain ⟨q₁, q₂r, h01, h02, hl1, hl2, hmq1, hmq2r, hqm, hqseg⟩ :=
      pilatte_lemma_12_6 (m := 4 * m) w wrev (p₁ ∘ cast8) (p₂r ∘ cast8)
        (fun a b hab => hp₁ (by exact hab)) (fun a b hab => hp2r_m (by exact hab))
        (fun x y hx1 hx2 hy1 hy2 => by
          dsimp only [Function.comp] at hx1 hx2 hy1 hy2
          rw [hcast_zero] at hx1 hy1; rw [hcast_last] at hx2 hy2
          exact hinj₁ x y hx1 hx2 hy1 hy2)
        (fun x y hx1 hx2 hy1 hy2 hxy => by
          dsimp only [Function.comp] at hx1 hx2 hy1 hy2
          rw [hcast_zero] at hx1 hy1; rw [hcast_last] at hx2 hy2
          have hxr : min (p₂ 0) (p₂ (Fin.last (8 * m))) ≤ x.rev ∧ x.rev ≤ max (p₂ 0) (p₂ (Fin.last (8 * m))) := by
            rw [min_eq_right (hp2_a.antitone (Fin.zero_le _)), max_eq_left (hp2_a.antitone (Fin.zero_le _))]
            exact ⟨Fin.rev_le_rev.mp (by simpa [p₂r] using hx2), Fin.rev_le_rev.mp (by simpa [p₂r] using hx1)⟩
          have hyr : min (p₂ 0) (p₂ (Fin.last (8 * m))) ≤ y.rev ∧ y.rev ≤ max (p₂ 0) (p₂ (Fin.last (8 * m))) := by
            rw [min_eq_right (hp2_a.antitone (Fin.zero_le _)), max_eq_left (hp2_a.antitone (Fin.zero_le _))]
            exact ⟨Fin.rev_le_rev.mp (by simpa [p₂r] using hy2), Fin.rev_le_rev.mp (by simpa [p₂r] using hy1)⟩
          exact Fin.rev_injective (hinj₂ x.rev y.rev hxr.1 hxr.2 hyr.1 hyr.2 hxy))
        (fun k => by simpa [wrev, p₂r] using hmatch (cast8 k))
        (fun k h1 h2 => by simpa [p₂r, hwn_rev] using hvar (cast8 k) h1 (by dsimp [cast8]; omega))
    dsimp only [Function.comp] at h01 h02 hl1 hl2
    rw [hcast_zero] at h01 h02; rw [hcast_last] at hl1 hl2
    let q₂ : Fin (4 * m + 1) → Fin n := fun j => (q₂r j).rev
    have hmq2 : StrictAnti q₂ := fun a b hab => Fin.rev_lt_rev.mpr (hmq2r hab)
    have hseg_rev : ∀ a b : Fin n, segImg wrev a b = segImg w b.rev a.rev := by
      intro a b; ext x; simp only [segImg, wrev, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        exact ⟨i.rev, ⟨Fin.rev_le_rev.mpr h2, Fin.rev_le_rev.mpr h1⟩, rfl⟩
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        exact ⟨i.rev, ⟨by simpa using Fin.rev_le_rev.mpr h2, by simpa using Fin.rev_le_rev.mpr h1⟩, by simp⟩
    refine pilatte_lemma_12_7 w q₁ q₂ (Or.inl hmq1) (Or.inr hmq2)
      (Or.inl fun i j => lt_of_le_of_lt (le_trans (hmq1.monotone (Fin.le_last i)) hl1)
        (lt_of_lt_of_le (hdisj _ (Fin.last (8 * m))) (by
          have hj : q₂r j ≤ p₂r (Fin.last (8 * m)) := le_trans (hmq2r.monotone (Fin.le_last j)) hl2
          exact Fin.rev_le_rev.mp (by simpa [q₂, p₂r] using hj))))
      (fun a b ha1 ha2 hb1 hb2 => by
        rw [min_eq_left (hmq1.monotone (Fin.zero_le _)), h01] at ha1 hb1
        rw [max_eq_right (hmq1.monotone (Fin.zero_le _))] at ha2 hb2
        exact hinj₁ a b ha1 (le_trans ha2 hl1) hb1 (le_trans hb2 hl1))
      (fun a b ha1 ha2 hb1 hb2 => by
        rw [min_eq_right (hmq2.antitone (Fin.zero_le _))] at ha1 hb1
        rw [max_eq_left (hmq2.antitone (Fin.zero_le _))] at ha2 hb2
        have hlo : p₂ (Fin.last (8 * m)) ≤ q₂ (Fin.last (4 * m)) :=
          Fin.rev_le_rev.mp (by simpa [q₂, p₂r] using hl2)
        have hhi : q₂ 0 = p₂ 0 := by dsimp [q₂]; rw [h02]; simp [p₂r]
        rw [hhi] at ha2 hb2
        exact hinj₂ a b
          (by rw [min_eq_right (hp2_a.antitone (Fin.zero_le _))]; exact le_trans hlo ha1)
          (by rwa [max_eq_left (hp2_a.antitone (Fin.zero_le _))])
          (by rw [min_eq_right (hp2_a.antitone (Fin.zero_le _))]; exact le_trans hlo hb1)
          (by rwa [max_eq_left (hp2_a.antitone (Fin.zero_le _))]))
      (fun j => by simpa [wrev, q₂] using hqm j)
      (fun j => by
        rw [min_eq_left (hmq1 Fin.castSucc_lt_succ).le, max_eq_right (hmq1 Fin.castSucc_lt_succ).le,
            min_eq_right (hmq2 Fin.castSucc_lt_succ).le, max_eq_left (hmq2 Fin.castSucc_lt_succ).le]
        simpa [q₂, hseg_rev] using hqseg j)

/-- **Pilatte Proposition 12.10:** Let `w : Fin n → α` be a word that is NOT `t`-predictable
(`¬ IsTPredictable t w`). If `1 ≤ m` and `(8 * m + 1) ^ 12 + 2 ≤ t`, then either `w` has `m`
separated repetitions (`HasSeparatedReps w m`) or `w` admits Pattern (2) (`HasUnpPattern2 w m`). -/
theorem pilatte_prop_12_10 {α : Type*} [DecidableEq α] {n t m : ℕ}
    (w : Fin n → α) (hm : 1 ≤ m) (ht : (8 * m + 1) ^ 12 + 2 ≤ t)
    (hunp : ¬ IsTPredictable t w) :
    HasSeparatedReps w m ∨ HasUnpPattern2 w m := by
  classical
  unfold IsTPredictable at hunp
  rw [not_and_or] at hunp
  rcases hunp with hmult | hvar
  · push Not at hmult
    obtain ⟨a, ha⟩ := hmult
    left
    refine hasSeparatedReps_mono ?_ (hasSeparatedReps_of_wordPos_gt ha)
    have h1 : 8 * m + 1 ≤ (8 * m + 1) ^ 12 := Nat.le_self_pow (by decide) _
    omega
  · push Not at hvar
    by_cases hn2 : n < 2
    · exfalso
      have hcard_le : ((Finset.univ.image w).filter (HasVarNeigh w)).card ≤ 1 := by
        calc _ ≤ (Finset.univ.image w).card := Finset.card_filter_le _ _
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := by simp
          _ ≤ 1 := by omega
      have : 1 ≤ (8 * m + 1) ^ 12 := one_le_pow₀ (by omega)
      omega
    · let E := ((Finset.univ.image w).filter (HasVarNeigh w)) \
        ({w ⟨0, by omega⟩, w ⟨n - 1, by omega⟩} : Finset α)
      set r₃ := 8 * m + 1
      set r₂ := r₃ * r₃
      set r₁ := r₂ * r₂
      have hr1_pow : r₁ ^ 3 = r₃ ^ 12 := by dsimp only [r₁, r₂]; ring
      have hE_gt : r₁ ^ 3 < E.card := by
        have hsub : ({w ⟨0, by omega⟩, w ⟨n - 1, by omega⟩} : Finset α).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        have h1 : ((Finset.univ.image w).filter (HasVarNeigh w)).card - 2 ≤ E.card := by
          have := Finset.le_card_sdiff ({w ⟨0, by omega⟩, w ⟨n - 1, by omega⟩} : Finset α)
            ((Finset.univ.image w).filter (HasVarNeigh w))
          change ((Finset.univ.image w).filter (HasVarNeigh w)).card -
            ({w ⟨0, by omega⟩, w ⟨n - 1, by omega⟩} : Finset α).card ≤ E.card at this
          omega
        omega
      have hex_pair : ∀ a ∈ E, ∃ k l : Fin n, k < l ∧ w k = a ∧ w l = a ∧
          wordNeigh w k ≠ wordNeigh w l := by
        intro a ha
        have hvn : HasVarNeigh w a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
        obtain ⟨i₁, i₂, h1, h2, hne⟩ := hvn
        have hne12 : i₁ ≠ i₂ := fun h => hne (h ▸ rfl)
        rcases lt_or_gt_of_ne hne12 with hlt | hgt
        · exact ⟨i₁, i₂, hlt, h1, h2, hne⟩
        · exact ⟨i₂, i₁, hgt, h2, h1, hne.symm⟩
      let pickPair : α → ℕ × ℕ := fun a =>
        if h : a ∈ E then ((Classical.choose (hex_pair a h)).1,
          (Classical.choose (Classical.choose_spec (hex_pair a h))).1)
        else (0, 0)
      let S := E.image pickPair
      have hpick_spec : ∀ a (ha : a ∈ E),
          ∃ (h1 : (pickPair a).1 < n) (h2 : (pickPair a).2 < n),
            (pickPair a).1 < (pickPair a).2 ∧
            w ⟨(pickPair a).1, h1⟩ = a ∧ w ⟨(pickPair a).2, h2⟩ = a ∧
            wordNeigh w ⟨(pickPair a).1, h1⟩ ≠ wordNeigh w ⟨(pickPair a).2, h2⟩ := by
        intro a ha
        have hs := Classical.choose_spec (Classical.choose_spec (hex_pair a ha))
        simp only [pickPair, dite_eq_left ha]
        exact ⟨(Classical.choose (hex_pair a ha)).2,
          (Classical.choose (Classical.choose_spec (hex_pair a ha))).2, hs⟩
      have hpick_inj : Set.InjOn pickPair ↑E := by
        intro a₁ ha₁ a₂ ha₂ heq
        obtain ⟨h1a, _, _, hw1, _, _⟩ := hpick_spec a₁ ha₁
        obtain ⟨h1b, _, _, hw2, _, _⟩ := hpick_spec a₂ ha₂
        have hidx : (⟨(pickPair a₁).1, h1a⟩ : Fin n) = ⟨(pickPair a₂).1, h1b⟩ :=
          Fin.ext (by simpa using congrArg Prod.fst heq)
        rw [← hw1, ← hw2, hidx]
      have hScard : r₁ ^ 3 < S.card := by rw [Finset.card_image_of_injOn hpick_inj]; exact hE_gt
      have hSord : ∀ p ∈ S, p.1 < p.2 := by
        intro p hp; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp; exact (hpick_spec a ha).2.2.1
      have hSdisj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
        intro p hp q hq hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
        have hab : a ≠ b := fun h => hne (h ▸ rfl)
        obtain ⟨ha1, ha2, _, hwa1, hwa2, _⟩ := hpick_spec a ha
        obtain ⟨hb1, hb2, _, hwb1, hwb2, _⟩ := hpick_spec b hb
        refine ⟨fun h => hab (by rw [← hwa1, ← hwb1]; congr 1; exact Fin.ext h),
          fun h => hab (by rw [← hwa1, ← hwb2]; congr 1; exact Fin.ext h),
          fun h => hab (by rw [← hwa2, ← hwb1]; congr 1; exact Fin.ext h),
          fun h => hab (by rw [← hwa2, ← hwb2]; congr 1; exact Fin.ext h)⟩
      have hfin_of : ∀ (f : Fin (r₁ + 1) → ℕ × ℕ), (∀ i, f i ∈ S) →
          ∀ i : Fin (r₁ + 1), ∃ (h1 : (f i).1 < n) (h2 : (f i).2 < n),
            (f i).1 < (f i).2 ∧ w ⟨(f i).1, h1⟩ = w ⟨(f i).2, h2⟩ ∧
            wordNeigh w ⟨(f i).1, h1⟩ ≠ wordNeigh w ⟨(f i).2, h2⟩ := by
        intro f hfS i; obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (hfS i)
        obtain ⟨h1, h2, hlt, hw1, hw2, hvn⟩ := hpick_spec a ha
        have hf1' : (f i).1 < n := by rw [← hfa]; exact h1
        have hf2' : (f i).2 < n := by rw [← hfa]; exact h2
        have he1 : (⟨(f i).1, hf1'⟩ : Fin n) = ⟨(pickPair a).1, h1⟩ := Fin.ext (congrArg Prod.fst hfa).symm
        have he2 : (⟨(f i).2, hf2'⟩ : Fin n) = ⟨(pickPair a).2, h2⟩ := Fin.ext (congrArg Prod.snd hfa).symm
        exact ⟨hf1', hf2', by rw [← hfa]; exact hlt, by rw [he1, he2]; exact hw1.trans hw2.symm, by rw [he1, he2]; exact hvn⟩
      rcases pilatte_lemma_12_9 S hSord hSdisj hScard with
        ⟨f, hfS, hfsep⟩ | ⟨f, hfS, hf1, hf2, hfcross⟩ | ⟨f, hfS, hf1, hf2, hfcross⟩
      · left
        have hm_le : m ≤ r₁ + 1 := by
          have : r₃ ≤ r₂ := Nat.le_mul_of_pos_right _ (by omega)
          have : r₂ ≤ r₁ := Nat.le_mul_of_pos_right _ (by omega)
          omega
        refine hasSeparatedReps_mono hm_le ?_
        have hfin := hfin_of f hfS
        refine ⟨fun i => ⟨(f i).1, (hfin i).choose⟩,
          fun i => ⟨(f i).2, (hfin i).choose_spec.choose⟩,
          fun i => (hfin i).choose_spec.choose_spec.1,
          fun i hi => hfsep i hi, fun i => (hfin i).choose_spec.choose_spec.2.1⟩
      · have hfin := hfin_of f hfS
        let k₁ : Fin (r₁ + 1) → Fin n := fun i => ⟨(f i).1, (hfin i).choose⟩
        let l₁ : Fin (r₁ + 1) → Fin n := fun i => ⟨(f i).2, (hfin i).choose_spec.choose⟩
        have hk₁ : StrictMono k₁ := fun a b hab => hf1 hab
        have hl₁ : StrictMono l₁ := fun a b hab => hf2 hab
        have hr2_pos : 1 ≤ r₂ := by dsimp [r₂, r₃]; nlinarith
        have hr2_sq : r₂ * r₂ ≤ r₁ + 1 := by dsimp [r₁]; omega
        rcases pilatte_lemma_12_3 w k₁ hk₁ hr2_pos hr2_sq with hrep | ⟨s₁, hs1, hinj1⟩
        · left; exact hasSeparatedReps_mono (by dsimp [r₂, r₃]; nlinarith) hrep
        · let k₂ : Fin r₂ → Fin n := fun i => k₁ ⟨s₁ * r₂ + i.1, by have := i.2; omega⟩
          let l₂ : Fin r₂ → Fin n := fun i => l₁ ⟨s₁ * r₂ + i.1, by have := i.2; omega⟩
          have hl₂ : StrictMono l₂ := fun a b hab => hl₁ (by show s₁ * r₂ + a.1 < s₁ * r₂ + b.1; exact Nat.add_lt_add_left hab _)
          rcases pilatte_lemma_12_3 (q := r₃) w l₂ hl₂ (by omega) (by rfl) with
            hrep | ⟨s₂, hs2, hinj2⟩
          · left; exact hasSeparatedReps_mono (by omega) hrep
          · right
            have hr3_def : r₃ = 8 * m + 1 := rfl
            let p₁ : Fin (8 * m + 1) → Fin n := fun i => k₂ ⟨s₂ * r₃ + i.1, by have := i.2; omega⟩
            let p₂ : Fin (8 * m + 1) → Fin n := fun i => l₂ ⟨s₂ * r₃ + i.1, by have := i.2; omega⟩
            have hp₁_m : StrictMono p₁ := fun a b hab => hk₁ (by show s₁ * r₂ + (s₂ * r₃ + a.1) < s₁ * r₂ + (s₂ * r₃ + b.1); omega)
            have hp₂_m : StrictMono p₂ := fun a b hab => hl₂ (by show s₂ * r₃ + a.1 < s₂ * r₃ + b.1; omega)
            refine pilatte_lemma_12_8 w p₁ p₂ hp₁_m (Or.inl hp₂_m)
              (fun i j => lt_of_le_of_lt (hk₁.monotone (Fin.le_last _))
                (lt_of_lt_of_le hfcross (hl₁.monotone (Fin.zero_le _))))
              (fun a b ha1 ha2 hb1 hb2 => hinj1 a b
                (le_trans (hk₁.monotone (by show s₁ * r₂ ≤ s₁ * r₂ + (s₂ * r₃ + 0); omega)) ha1)
                (le_trans ha2 (hk₁.monotone (by show s₁ * r₂ + (s₂ * r₃ + 8 * m) ≤ s₁ * r₂ + r₂ - 1; omega)))
                (le_trans (hk₁.monotone (by show s₁ * r₂ ≤ s₁ * r₂ + (s₂ * r₃ + 0); omega)) hb1)
                (le_trans hb2 (hk₁.monotone (by show s₁ * r₂ + (s₂ * r₃ + 8 * m) ≤ s₁ * r₂ + r₂ - 1; omega))))
              (fun a b ha1 ha2 hb1 hb2 => by
                rw [min_eq_left (hp₂_m.monotone (Fin.zero_le _))] at ha1 hb1
                rw [max_eq_right (hp₂_m.monotone (Fin.zero_le _))] at ha2 hb2
                have hhi_eq : p₂ (Fin.last (8 * m)) = l₂ ⟨s₂ * r₃ + r₃ - 1, by omega⟩ :=
                  congrArg l₂ (Fin.ext (by simp only [Fin.val_last]; omega))
                rw [hhi_eq] at ha2 hb2
                exact hinj2 a b ha1 ha2 hb1 hb2)
              (fun k => (hfin _).choose_spec.choose_spec.2.1)
              (fun k _ _ => (hfin _).choose_spec.choose_spec.2.2)
      · have hfin := hfin_of f hfS
        let k₁ : Fin (r₁ + 1) → Fin n := fun i => ⟨(f i).1, (hfin i).choose⟩
        let l₁ : Fin (r₁ + 1) → Fin n := fun i => ⟨(f i).2, (hfin i).choose_spec.choose⟩
        have hk₁ : StrictMono k₁ := fun a b hab => hf1 hab
        have hl₁ : StrictAnti l₁ := fun a b hab => hf2 hab
        have hr2_pos : 1 ≤ r₂ := by dsimp [r₂, r₃]; nlinarith
        have hr2_sq : r₂ * r₂ ≤ r₁ + 1 := by dsimp [r₁]; omega
        rcases pilatte_lemma_12_3 w k₁ hk₁ hr2_pos hr2_sq with hrep | ⟨s₁, hs1, hinj1⟩
        · left; exact hasSeparatedReps_mono (by dsimp [r₂, r₃]; nlinarith) hrep
        · let k₂ : Fin r₂ → Fin n := fun i => k₁ ⟨s₁ * r₂ + i.1, by have := i.2; omega⟩
          let l₂ : Fin r₂ → Fin n := fun i => l₁ ⟨s₁ * r₂ + i.1, by have := i.2; omega⟩
          have hl₂ : StrictAnti l₂ := fun a b hab => hl₁ (by show s₁ * r₂ + a.1 < s₁ * r₂ + b.1; exact Nat.add_lt_add_left hab _)
          rcases pilatte_lemma_12_3_anti (q := r₃) w l₂ hl₂ (by omega) (by rfl) with
            hrep | ⟨s₂, hs2, hinj2⟩
          · left; exact hasSeparatedReps_mono (by omega) hrep
          · right
            have hr3_def : r₃ = 8 * m + 1 := rfl
            let p₁ : Fin (8 * m + 1) → Fin n := fun i => k₂ ⟨s₂ * r₃ + i.1, by have := i.2; omega⟩
            let p₂ : Fin (8 * m + 1) → Fin n := fun i => l₂ ⟨s₂ * r₃ + i.1, by have := i.2; omega⟩
            have hp₁_m : StrictMono p₁ := fun a b hab => hk₁ (by show s₁ * r₂ + (s₂ * r₃ + a.1) < s₁ * r₂ + (s₂ * r₃ + b.1); omega)
            have hp₂_a : StrictAnti p₂ := fun a b hab => hl₂ (by show s₂ * r₃ + a.1 < s₂ * r₃ + b.1; omega)
            refine pilatte_lemma_12_8 w p₁ p₂ hp₁_m (Or.inr hp₂_a)
              (fun i j => lt_of_le_of_lt (hk₁.monotone (Fin.le_last _))
                (lt_of_lt_of_le hfcross (hl₁.antitone (Fin.le_last _))))
              (fun a b ha1 ha2 hb1 hb2 => hinj1 a b
                (le_trans (hk₁.monotone (by show s₁ * r₂ ≤ s₁ * r₂ + (s₂ * r₃ + 0); omega)) ha1)
                (le_trans ha2 (hk₁.monotone (by show s₁ * r₂ + (s₂ * r₃ + 8 * m) ≤ s₁ * r₂ + r₂ - 1; omega)))
                (le_trans (hk₁.monotone (by show s₁ * r₂ ≤ s₁ * r₂ + (s₂ * r₃ + 0); omega)) hb1)
                (le_trans hb2 (hk₁.monotone (by show s₁ * r₂ + (s₂ * r₃ + 8 * m) ≤ s₁ * r₂ + r₂ - 1; omega))))
              (fun a b ha1 ha2 hb1 hb2 => by
                rw [min_eq_right (hp₂_a.antitone (Fin.zero_le _))] at ha1 hb1
                rw [max_eq_left (hp₂_a.antitone (Fin.zero_le _))] at ha2 hb2
                have hlo_eq : p₂ (Fin.last (8 * m)) = l₂ ⟨s₂ * r₃ + r₃ - 1, by omega⟩ :=
                  congrArg l₂ (Fin.ext (by simp only [Fin.val_last]; omega))
                rw [hlo_eq] at ha1 hb1
                exact hinj2 a b ha1 ha2 hb1 hb2)
              (fun k => (hfin _).choose_spec.choose_spec.2.1)
              (fun k _ _ => (hfin _).choose_spec.choose_spec.2.2)

/-- Concrete non-vacuity witness for `HasUnpPattern2`:
the word `![0, 2, 1, 0, 1]` exhibits Pattern (2) at `m = 1` with `x = ![0, 2], z = ![1], y = ![3, 4]`. -/
example : HasUnpPattern2 (![0, 2, 1, 0, 1] : Fin 5 → ℕ) 1 := by
  refine ⟨![0, 2], ![1], ![3, 4], Or.inl (fun i => by fin_cases i; decide),
    Or.inl (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all),
    Or.inl (fun i j => by fin_cases i <;> fin_cases j <;> decide),
    fun i => by fin_cases i <;> decide,
    fun i k hk => by fin_cases i; fin_cases k <;> simp_all,
    fun i k hk => by fin_cases i; fin_cases k <;> simp_all⟩

end

end BallotBessel.PilatteTrace
