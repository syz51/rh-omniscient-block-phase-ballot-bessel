/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.CZCover.CZBesicovitchCore
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (`785` Thm. 1A, Part 1B) — Disjoint Merged CZ Clumps, `ρ_J ≥ M₀/6` & `m_J^{(E)} ≥ m_J/2`

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Completes Theorem 1A Part 1 atop `CZBesicovitchCore`:
- **`cz_besicovitch_nudge_merge_theorem` (`LP2 = 1/6`):** For any finite zero set `(Z, m)`
  (`∀ γ ∈ Z, 1 ≤ m γ`), `T > 2π`, and `M₀ > 0`, nudges every raw CZ component by `≤ 2π / L_T`
  (preserving `dist ≥ π / ((M₀ + 1) L_T)`) and merges overlapping nudged components into pairwise
  strictly disjoint boxes `Ĩ_J` satisfying:
  1. `W̃_J ≥ 1` and total merged width `∑ W̃_J ≤ 3 ∑ W(C_i)`;
  2. Density floor `ρ_J = m_J / W̃_J ≥ M₀ / 6`;
  3. Boundary density `D_Z(ũ_J^±; 1) ≤ 2 M₀` and `BLD(M₀)` outside `⋃ Ĩ_J`;
  4. Exceptional-mass dominance `m_J^{(E)} ≥ (1 / 2) m_J` whenever `Z = Z_g ⊔ E` with `δ`-separated
     simple `Z_g` (`0 < δ ≤ 1/2`, `18 / δ ≤ M₀`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Real Finset Set
open MultiscaleBulk.Bulk

namespace BallotBessel.CZCover

noncomputable section

private lemma badMassOpen_mono_loc {Z : Finset ℝ} {m : ℝ → ℕ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    badMassOpen Z m a₁ b₁ ≤ badMassOpen Z m a₂ b₂ := by
  unfold badMassOpen
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
  obtain ⟨hZ, h1, h2⟩ := Finset.mem_filter.mp hγ
  exact Finset.mem_filter.mpr ⟨hZ, lt_of_le_of_lt ha h1, lt_of_lt_of_le h2 hb⟩

private lemma badMassOpen_nonneg_loc (Z : Finset ℝ) (m : ℝ → ℕ) (a b : ℝ) :
    0 ≤ badMassOpen Z m a b :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private lemma mass_le_of_not_mem_czSuperlevel {Z : Finset ℝ} {m : ℝ → ℕ} {α₀ M₀ u a b : ℝ}
    (hα₀ : 0 < α₀) (hM₀ : 0 < M₀) (hout : u ∉ czSuperlevel Z m α₀ M₀)
    (hba : α₀ ≤ b - a) (hu : u ∈ Set.Icc a b) :
    badMassOpen Z m a b ≤ M₀ * ((b - a) / α₀) := by
  suffices hε : ∀ ε : ℝ, 0 < ε → badMassOpen Z m a b ≤ M₀ * ((b - a + 2 * ε) / α₀) by
    by_contra hlt; push Not at hlt
    let δ : ℝ := badMassOpen Z m a b - M₀ * ((b - a) / α₀)
    have hδ : 0 < δ := sub_pos.mpr hlt
    have h1 := hε (δ * α₀ / (4 * M₀)) (by positivity)
    have h2 : M₀ * ((b - a + 2 * (δ * α₀ / (4 * M₀))) / α₀) = M₀ * ((b - a) / α₀) + δ / 2 := by
      field_simp [hα₀.ne', hM₀.ne']; ring
    dsimp only [δ] at h2; linarith
  intro ε hε
  have hle : badMassOpen Z m (a - ε) (b + ε) ≤ M₀ * (((b + ε) - (a - ε)) / α₀) := by
    by_contra hgt; push Not at hgt
    exact hout ⟨a - ε, b + ε, by linarith, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hgt⟩
  have hsub : badMassOpen Z m a b ≤ badMassOpen Z m (a - ε) (b + ε) :=
    badMassOpen_mono_loc (by linarith) (by linarith)
  have hrew : (b + ε) - (a - ε) = b - a + 2 * ε := by ring
  rw [hrew] at hle
  linarith

private def mergeNudgedStep (cur : (ℝ × ℝ) × List (ℝ × ℝ)) :
    List ((ℝ × ℝ) × List (ℝ × ℝ)) → List ((ℝ × ℝ) × List (ℝ × ℝ))
  | [] => [cur]
  | nxt :: rest =>
    if nxt.1.1 ≤ cur.1.2 then
      mergeNudgedStep ((cur.1.1, max cur.1.2 nxt.1.2), cur.2 ++ nxt.2) rest
    else
      cur :: mergeNudgedStep nxt rest

private lemma mergeNudgedStep_spec (Z : Finset ℝ) (m : ℝ → ℕ) {α₀ M₀ : ℝ}
    (hα₀ : 0 < α₀) (hM₀ : 0 < M₀) :
    ∀ (rest : List ((ℝ × ℝ) × List (ℝ × ℝ))) (cur : (ℝ × ℝ) × List (ℝ × ℝ)),
      cur.1.1 < cur.1.2 →
      (∀ x ∈ rest, x.1.1 < x.1.2) →
      (cur :: rest).Pairwise (fun a b => a.1.1 ≤ b.1.1) →
      (∀ C ∈ cur.2, C.1 ∈ Set.Ioo cur.1.1 cur.1.2 ∧ C.2 ∈ Set.Ioo cur.1.1 cur.1.2) →
      (∀ x ∈ rest, ∀ C ∈ x.2, C.1 ∈ Set.Ioo x.1.1 x.1.2 ∧ C.2 ∈ Set.Ioo x.1.1 x.1.2) →
      (cur.1.2 - cur.1.1 ≤ 3 * (cur.2.map (fun C => C.2 - C.1)).sum) →
      (∀ x ∈ rest, x.1.2 - x.1.1 ≤ 3 * (x.2.map (fun C => C.2 - C.1)).sum) →
      (cur.2.Pairwise (fun a b => a.2 ≤ b.1) ∧ ∀ C ∈ cur.2, C.1 ≤ C.2 ∧ (M₀ / 2) * ((C.2 - C.1) / α₀) ≤ badMassOpen Z m C.1 C.2) →
      (∀ x ∈ rest, x.2.Pairwise (fun a b => a.2 ≤ b.1) ∧ ∀ C ∈ x.2, C.1 ≤ C.2 ∧ (M₀ / 2) * ((C.2 - C.1) / α₀) ≤ badMassOpen Z m C.1 C.2) →
      ((cur :: rest).Pairwise (fun a b => ∀ C₁ ∈ a.2, ∀ C₂ ∈ b.2, C₁.2 ≤ C₂.1)) →
      (∃ uL ∈ (cur :: rest), cur.1.1 = uL.1.1) →
      (∃ uR ∈ (cur :: rest), cur.1.2 = uR.1.2) →
      let M := mergeNudgedStep cur rest
      (∀ y ∈ M, y.1.1 < y.1.2 ∧ cur.1.1 ≤ y.1.1 ∧
        y.1.2 - y.1.1 ≤ 3 * (y.2.map (fun C => C.2 - C.1)).sum ∧
        (∀ C ∈ y.2, C.1 ∈ Set.Ioo y.1.1 y.1.2 ∧ C.2 ∈ Set.Ioo y.1.1 y.1.2) ∧
        y.2.Pairwise (fun a b => a.2 ≤ b.1) ∧
        (∀ C ∈ y.2, C.1 ≤ C.2 ∧ (M₀ / 2) * ((C.2 - C.1) / α₀) ≤ badMassOpen Z m C.1 C.2) ∧
        (∃ x ∈ (cur :: rest), y.1.1 = x.1.1) ∧
        (∃ x ∈ (cur :: rest), y.1.2 = x.1.2)) ∧
      M.Pairwise (fun a b => a.1.2 < b.1.1) ∧
      (∀ x ∈ (cur :: rest), ∀ u ∈ Set.Ioo x.1.1 x.1.2, ∃ y ∈ M, u ∈ Set.Ioo y.1.1 y.1.2) ∧
      (M.map (fun y => y.2)).flatten.Perm ((cur :: rest).map (fun x => x.2)).flatten
  | [], cur, hclt, _, _, hcin, _, hc3, _, hcp, _, _, hL, hR => by
    refine ⟨?_, by simp [mergeNudgedStep], ?_, by simp [mergeNudgedStep]⟩
    · intro y hy; simp only [mergeNudgedStep, List.mem_singleton] at hy; subst hy
      exact ⟨hclt, le_rfl, hc3, hcin, hcp.1, hcp.2, hL, hR⟩
    · intro x hx u hu; simp only [List.mem_singleton] at hx; subst hx
      exact ⟨x, by simp [mergeNudgedStep], hu⟩
  | nxt :: rest, cur, hclt, hrlt, hpair, hcin, hrin, hc3, hr3, hcp, hrp, hdisj, hL, hR => by
    have hcur_le : ∀ x ∈ nxt :: rest, cur.1.1 ≤ x.1.1 := (List.pairwise_cons.mp hpair).1
    have hrest_pair : (nxt :: rest).Pairwise (fun a b => a.1.1 ≤ b.1.1) := (List.pairwise_cons.mp hpair).2
    have hnxt_lt : nxt.1.1 < nxt.1.2 := hrlt nxt (by simp)
    have hrest_lt : ∀ x ∈ rest, x.1.1 < x.1.2 := fun x hx => hrlt x (List.mem_cons_of_mem _ hx)
    have hcur_nxt : cur.1.1 ≤ nxt.1.1 := hcur_le nxt (by simp)
    have hdisj_head : ∀ x ∈ nxt :: rest, ∀ C₁ ∈ cur.2, ∀ C₂ ∈ x.2, C₁.2 ≤ C₂.1 :=
      (List.pairwise_cons.mp hdisj).1
    have hdisj_tail : (nxt :: rest).Pairwise (fun a b => ∀ C₁ ∈ a.2, ∀ C₂ ∈ b.2, C₁.2 ≤ C₂.1) :=
      (List.pairwise_cons.mp hdisj).2
    dsimp only [mergeNudgedStep]
    split_ifs with hmerge
    · let cur' : (ℝ × ℝ) × List (ℝ × ℝ) := ((cur.1.1, max cur.1.2 nxt.1.2), cur.2 ++ nxt.2)
      have hcur'_lt : cur'.1.1 < cur'.1.2 := lt_of_lt_of_le hclt (le_max_left _ _)
      have hpair' : (cur' :: rest).Pairwise (fun a b => a.1.1 ≤ b.1.1) :=
        List.pairwise_cons.mpr ⟨fun x hx => hcur_le x (List.mem_cons_of_mem _ hx),
          (List.pairwise_cons.mp hrest_pair).2⟩
      have hcin' : ∀ C ∈ cur'.2, C.1 ∈ Set.Ioo cur'.1.1 cur'.1.2 ∧ C.2 ∈ Set.Ioo cur'.1.1 cur'.1.2 := by
        intro C hC
        rcases List.mem_append.mp hC with h1 | h2
        · have h := hcin C h1
          exact ⟨⟨h.1.1, lt_of_lt_of_le h.1.2 (le_max_left _ _)⟩,
                 ⟨h.2.1, lt_of_lt_of_le h.2.2 (le_max_left _ _)⟩⟩
        · have h := hrin nxt (by simp) C h2
          exact ⟨⟨lt_of_le_of_lt hcur_nxt h.1.1, lt_of_lt_of_le h.1.2 (le_max_right _ _)⟩,
                 ⟨lt_of_le_of_lt hcur_nxt h.2.1, lt_of_lt_of_le h.2.2 (le_max_right _ _)⟩⟩
      have hc3' : cur'.1.2 - cur'.1.1 ≤ 3 * (cur'.2.map (fun C => C.2 - C.1)).sum := by
        dsimp only [cur']
        rw [List.map_append, List.sum_append, mul_add]
        have hnxt3 := hr3 nxt (by simp)
        rcases le_total cur.1.2 nxt.1.2 with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith
      have hcp' : cur'.2.Pairwise (fun a b => a.2 ≤ b.1) ∧
          ∀ C ∈ cur'.2, C.1 ≤ C.2 ∧ (M₀ / 2) * ((C.2 - C.1) / α₀) ≤ badMassOpen Z m C.1 C.2 := by
        refine ⟨List.pairwise_append.mpr ⟨hcp.1, (hrp nxt (by simp)).1, hdisj_head nxt (by simp)⟩, ?_⟩
        intro C hC
        rcases List.mem_append.mp hC with h1 | h2
        · exact hcp.2 C h1
        · exact (hrp nxt (by simp)).2 C h2
      have hdisj' : (cur' :: rest).Pairwise (fun a b => ∀ C₁ ∈ a.2, ∀ C₂ ∈ b.2, C₁.2 ≤ C₂.1) := by
        refine List.pairwise_cons.mpr ⟨fun x hx C₁ hC₁ C₂ hC₂ => ?_, (List.pairwise_cons.mp hdisj_tail).2⟩
        rcases List.mem_append.mp hC₁ with h1 | h2
        · exact hdisj_head x (List.mem_cons_of_mem _ hx) C₁ h1 C₂ hC₂
        · exact (List.pairwise_cons.mp hdisj_tail).1 x hx C₁ h2 C₂ hC₂
      obtain ⟨h1, h2, h3, h4⟩ := mergeNudgedStep_spec Z m hα₀ hM₀ rest cur' hcur'_lt hrest_lt hpair' hcin'
        (fun x hx => hrin x (List.mem_cons_of_mem _ hx)) hc3'
        (fun x hx => hr3 x (List.mem_cons_of_mem _ hx)) hcp'
        (fun x hx => hrp x (List.mem_cons_of_mem _ hx)) hdisj'
        ⟨cur', by simp, rfl⟩ ⟨cur', by simp, rfl⟩
      refine ⟨fun y hy => ?_, h2, ?_, ?_⟩
      · have hy' := h1 y hy
        refine ⟨hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2.1, hy'.2.2.2.2.1, hy'.2.2.2.2.2.1, ?_, ?_⟩
        · obtain ⟨x, hx, hxeq⟩ := hy'.2.2.2.2.2.2.1
          rcases List.mem_cons.mp hx with rfl | hx'
          · obtain ⟨uL, huL, heqL⟩ := hL; exact ⟨uL, huL, hxeq.trans heqL⟩
          · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'), hxeq⟩
        · obtain ⟨x, hx, hxeq⟩ := hy'.2.2.2.2.2.2.2
          rcases List.mem_cons.mp hx with rfl | hx'
          · dsimp only [cur'] at hxeq
            rcases max_choice cur.1.2 nxt.1.2 with hm | hm <;> rw [hm] at hxeq
            · obtain ⟨uR, huR, heqR⟩ := hR; exact ⟨uR, huR, hxeq.trans heqR⟩
            · exact ⟨nxt, List.mem_cons_of_mem _ (by simp), hxeq⟩
          · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'), hxeq⟩
      · intro x hx u hu
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h3 cur' (by simp) u ⟨hu.1, lt_of_lt_of_le hu.2 (le_max_left _ _)⟩
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact h3 cur' (by simp) u ⟨lt_of_le_of_lt hcur_nxt hu.1, lt_of_lt_of_le hu.2 (le_max_right _ _)⟩
          · exact h3 x (List.mem_cons_of_mem _ hx'') u hu
      · simpa only [List.map_cons, List.flatten_cons, List.append_assoc, cur'] using h4
    · push Not at hmerge
      obtain ⟨h1, h2, h3, h4⟩ := mergeNudgedStep_spec Z m hα₀ hM₀ rest nxt hnxt_lt hrest_lt hrest_pair
        (hrin nxt (by simp)) (fun x hx => hrin x (List.mem_cons_of_mem _ hx))
        (hr3 nxt (by simp)) (fun x hx => hr3 x (List.mem_cons_of_mem _ hx))
        (hrp nxt (by simp)) (fun x hx => hrp x (List.mem_cons_of_mem _ hx))
        hdisj_tail ⟨nxt, by simp, rfl⟩ ⟨nxt, by simp, rfl⟩
      refine ⟨fun y hy => ?_, ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨hclt, le_rfl, hc3, hcin, hcp.1, hcp.2, hL, hR⟩
        · have h := h1 y hy'
          refine ⟨h.1, le_trans hcur_nxt h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_, ?_⟩
          · obtain ⟨x, hx, heq⟩ := h.2.2.2.2.2.2.1
            exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩
          · obtain ⟨x, hx, heq⟩ := h.2.2.2.2.2.2.2
            exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩
      · refine List.pairwise_cons.mpr ⟨fun y hy => lt_of_lt_of_le hmerge (h1 y hy).2.1, h2⟩
      · intro x hx u hu
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨x, by simp, hu⟩
        · obtain ⟨y, hy, huy⟩ := h3 x hx' u hu
          exact ⟨y, List.mem_cons_of_mem _ hy, huy⟩
      · simpa only [List.map_cons, List.flatten_cons] using h4.append_left cur.2

private lemma sum_badMassOpen_of_pairwise (Z : Finset ℝ) (m : ℝ → ℕ) {a b : ℝ} :
    ∀ (Cs : List (ℝ × ℝ)),
      Cs.Pairwise (fun x y => x.2 ≤ y.1) →
      (∀ C ∈ Cs, C.1 ≤ C.2 ∧ a ≤ C.1 ∧ C.2 ≤ b) →
      (Cs.map (fun C => badMassOpen Z m C.1 C.2)).sum ≤ badMassOpen Z m a b := by
  intro Cs
  induction Cs generalizing a with
  | nil => intro _ _; simp [badMassOpen_nonneg_loc]
  | cons C rest ih =>
    intro hpair hin
    have hC := hin C (by simp)
    have hCle : ∀ C' ∈ rest, C.2 ≤ C'.1 := (List.pairwise_cons.mp hpair).1
    have hrest_in : ∀ C' ∈ rest, C'.1 ≤ C'.2 ∧ C.2 ≤ C'.1 ∧ C'.2 ≤ b := fun C' hC' =>
      ⟨(hin C' (List.mem_cons_of_mem _ hC')).1, hCle C' hC', (hin C' (List.mem_cons_of_mem _ hC')).2.2⟩
    have hih := ih (List.pairwise_cons.mp hpair).2 hrest_in
    simp only [List.map_cons, List.sum_cons]
    have hsp : badMassOpen Z m C.1 C.2 + badMassOpen Z m C.2 b ≤ badMassOpen Z m a b := by
      unfold badMassOpen
      have hdisj : Disjoint (Z.filter (fun γ => C.1 < γ ∧ γ < C.2))
          (Z.filter (fun γ => C.2 < γ ∧ γ < b)) := by
        rw [Finset.disjoint_left]
        intro γ h1 h2; linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.1]
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
      rcases Finset.mem_union.mp hγ with h1 | h2
      · obtain ⟨hZ, hlo, hhi⟩ := Finset.mem_filter.mp h1
        exact Finset.mem_filter.mpr ⟨hZ, lt_of_le_of_lt hC.2.1 hlo, lt_of_lt_of_le hhi hC.2.2⟩
      · obtain ⟨hZ, hlo, hhi⟩ := Finset.mem_filter.mp h2
        exact Finset.mem_filter.mpr ⟨hZ, lt_of_le_of_lt (le_trans hC.2.1 hC.1) hlo, hhi⟩
    linarith

private lemma separated_good_card_le {Zg : Finset ℝ} {α₀ δ a b : ℝ}
    (hα₀ : 0 < α₀) (hδ : 0 < δ) (hW1 : α₀ ≤ b - a)
    (hsep : ∀ γ₁ ∈ Zg, ∀ γ₂ ∈ Zg, γ₁ < γ₂ → δ * α₀ ≤ γ₂ - γ₁) :
    ((Zg.filter (fun γ => a < γ ∧ γ < b)).card : ℝ) ≤ ((b - a) / α₀) / δ + 1 := by
  let F := Zg.filter (fun γ => a < γ ∧ γ < b)
  have hba_pos : 0 < b - a := lt_of_lt_of_le hα₀ hW1
  by_cases hne : F.Nonempty
  · let L : List ℝ := F.toList.insertionSort (· ≤ ·)
    have hperm : L.Perm F.toList := List.perm_insertionSort (· ≤ ·) F.toList
    have hnodup : L.Nodup := hperm.nodup_iff.mpr F.nodup_toList
    have hpair : L.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) F.toList
    have hstrict : L.Pairwise (· < ·) := by
      rw [List.pairwise_iff_get] at hpair ⊢
      have hinj := List.nodup_iff_injective_get.mp hnodup
      intro i j hij
      exact lt_of_le_of_ne (hpair i j hij) (fun heq => ne_of_lt hij (hinj heq))
    have hlen_eq : L.length = F.card := hperm.length_eq.trans F.length_toList
    have hLmem : ∀ x ∈ L, x ∈ F := fun x hx => Finset.mem_toList.mp (hperm.subset hx)
    have hstep : ∀ (xs : List ℝ), xs.Pairwise (· < ·) → (∀ x ∈ xs, x ∈ F) →
        ∀ (x₀ : ℝ), x₀ ∈ F → (∀ y ∈ xs, x₀ < y) →
        (xs.length : ℝ) * (δ * α₀) ≤ b - x₀ := by
      intro xs
      induction xs with
      | nil =>
        intro _ _ x₀ hx₀ _
        have := (Finset.mem_filter.mp hx₀).2.2; simp; linarith
      | cons y ys ih =>
        intro hps hmem x₀ hx₀ hlt
        have hyF : y ∈ F := hmem y (by simp)
        have hgap : δ * α₀ ≤ y - x₀ :=
          hsep x₀ (Finset.mem_filter.mp hx₀).1 y (Finset.mem_filter.mp hyF).1 (hlt y (by simp))
        have hih := ih (List.pairwise_cons.mp hps).2 (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
          y hyF (List.pairwise_cons.mp hps).1
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    cases hL : L with
    | nil =>
      have : F.card = 0 := by rw [← hlen_eq, hL]; rfl
      rw [this]; simp; positivity
    | cons x₀ xs =>
      rw [hL] at hstrict hLmem hlen_eq
      have hx₀F : x₀ ∈ F := hLmem x₀ (by simp)
      have hbd := hstep xs (List.pairwise_cons.mp hstrict).2
        (fun z hz => hLmem z (List.mem_cons_of_mem _ hz)) x₀ hx₀F (List.pairwise_cons.mp hstrict).1
      have hba : b - x₀ ≤ b - a := by linarith [(Finset.mem_filter.mp hx₀F).2.1]
      have hxs_le : (xs.length : ℝ) ≤ ((b - a) / α₀) / δ := by
        rw [div_div, le_div_iff₀ (mul_pos hα₀ hδ)]
        linarith [show (xs.length : ℝ) * (α₀ * δ) = (xs.length : ℝ) * (δ * α₀) by ring]
      have hcard : (F.card : ℝ) = (xs.length : ℝ) + 1 := by
        rw [← hlen_eq]; simp [Nat.cast_add, Nat.cast_one]
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : F.card = 0 := by rw [hne]; rfl
    rw [this]; simp; positivity

/-- **Headline CZ/Besicovitch + Gap-Nudge + Merge Theorem (`785` Thm. 1A, Part 1):**
For ANY finite zero set `(Z, m)` (`∀ γ ∈ Z, 1 ≤ m γ`), `T > 2π`, and `M₀ > 0`, produces a finite
sorted pairwise-disjoint list of merged boxes `boxes` (`Ĩ_J`) covering `czSuperlevel Z m (alpha0 T) M₀`
together with raw CZ components `rawComps` satisfying:
1. `W̃_J ≥ 1`, pairwise strictly disjoint (`I.2 < J.1`), and `∑ W̃_J ≤ 3 ∑ W(C_i)`;
2. Merged density floor `ρ_J = m_J / W̃_J ≥ M₀ / 6` (`LP2 = 1/6`);
3. Wall gap separation `dist(ũ_J^±, Z) ≥ π / ((M₀ + 1) L_T)` and boundary density
   `D_Z(ũ_J^±; 1) ≤ 2 M₀`;
4. `BLD(M₀)` outside `⋃ Ĩ_J`;
5. Whenever `Z = Z_g ⊔ E` with `δ`-separated simple `Z_g` (`0 < δ ≤ 1/2`, `18 / δ ≤ M₀`),
   `badMassOpen E m I.1 I.2 ≥ (1 / 2) * badMassOpen Z m I.1 I.2` (`m_J^{(E)} ≥ (1/2) m_J`). -/
theorem cz_besicovitch_nudge_merge_theorem (Z : Finset ℝ) (m : ℝ → ℕ)
    (hm : ∀ γ ∈ Z, 1 ≤ m γ) {T M₀ : ℝ} (hT : 2 * Real.pi < T) (hM₀ : 0 < M₀) :
    ∃ (boxes rawComps : List (ℝ × ℝ)),
      rawComps.Pairwise (fun a b => a.2 ≤ b.1) ∧
      (∀ u : ℝ, u ∈ czSuperlevel Z m (alpha0 T) M₀ ↔ ∃ C ∈ rawComps, C.1 < u ∧ u < C.2) ∧
      (∀ I ∈ boxes, 1 ≤ unfoldedWidth T I.1 I.2) ∧
      boxes.Pairwise (fun a b => a.2 < b.1) ∧
      czSuperlevel Z m (alpha0 T) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
      (boxes.map (fun I => unfoldedWidth T I.1 I.2)).sum ≤
        3 * (rawComps.map (fun C => unfoldedWidth T C.1 C.2)).sum ∧
      (∀ I ∈ boxes,
        M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T I.1 I.2 ∧
        (∀ γ ∈ Z, Real.pi / ((M₀ + 1) * L_T T) ≤ |I.1 - γ|) ∧
        (∀ γ ∈ Z, Real.pi / ((M₀ + 1) * L_T T) ≤ |I.2 - γ|) ∧
        IsBoundaryDensityBounded Z m (alpha0 T) M₀ I.1 ∧
        IsBoundaryDensityBounded Z m (alpha0 T) M₀ I.2) ∧
      IsBLDOutside Z m (alpha0 T) M₀ boxes ∧
      (∀ (Zg E : Finset ℝ) {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → 18 / δ ≤ M₀ →
        Z ⊆ Zg ∪ E → (∀ γ ∈ Zg, m γ = 1) →
        (∀ γ₁ ∈ Zg, ∀ γ₂ ∈ Zg, γ₁ < γ₂ → δ * alpha0 T ≤ γ₂ - γ₁) →
        ∀ I ∈ boxes, (1 / 2 : ℝ) * badMassOpen Z m I.1 I.2 ≤ badMassOpen E m I.1 I.2) := by
  set α₀ : ℝ := alpha0 T
  have hα₀ : 0 < α₀ := alpha0_pos hT
  have hLT : 0 < L_T T := L_T_pos hT
  have hpi_eq : α₀ / (2 * (M₀ + 1)) = Real.pi / ((M₀ + 1) * L_T T) := by
    dsimp only [α₀]; unfold alpha0; field_simp [hLT.ne', (by positivity : M₀ + 1 ≠ 0)]
  obtain ⟨rawComps, hraw_len, hraw_pair, hraw_cov⟩ :=
    cz_superlevel_finite_components Z m hα₀ hM₀
  have hraw_end_out : ∀ C ∈ rawComps,
      C.1 ∉ czSuperlevel Z m α₀ M₀ ∧ C.2 ∉ czSuperlevel Z m α₀ M₀ := by
    intro C hC
    have hlt_all : ∀ D ∈ rawComps, D.1 < D.2 := fun D hD => by linarith [hraw_len D hD]
    have hout : ∀ v : ℝ, (v = C.1 ∨ v = C.2) → v ∉ czSuperlevel Z m α₀ M₀ := by
      intro v hv hmem
      obtain ⟨D, hD, hD1, hD2⟩ := (hraw_cov v).mp hmem
      by_cases hDC : D = C
      · subst hDC; rcases hv with rfl | rfl <;> exact lt_irrefl _ (by first | exact hD1 | exact hD2)
      · have hord : D.2 ≤ C.1 ∨ C.2 ≤ D.1 := by
          have hP := List.pairwise_iff_get.mp hraw_pair
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hD
          obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hC
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact Or.inl (hP i j hij)
          · exact absurd rfl hDC
          · exact Or.inr (hP j i hji)
        rcases hv with rfl | rfl <;> rcases hord with h | h <;> linarith [hlt_all C hC, hlt_all D hD]
    exact ⟨hout C.1 (Or.inl rfl), hout C.2 (Or.inr rfl)⟩
  have hnudge_each : ∀ C ∈ rawComps,
      ∃ uL uR : ℝ, uL ∈ Set.Ioo (C.1 - α₀) C.1 ∧ uR ∈ Set.Ioo C.2 (C.2 + α₀) ∧
        (∀ γ ∈ Z, α₀ / (2 * (M₀ + 1)) ≤ |uL - γ|) ∧
        (∀ γ ∈ Z, α₀ / (2 * (M₀ + 1)) ≤ |uR - γ|) := by
    intro C hC
    obtain ⟨hC1, hC2⟩ := hraw_end_out C hC
    have hLcnt : badMassOpen Z m (C.1 - α₀) ((C.1 - α₀) + α₀) ≤ M₀ := by
      have h := mass_le_of_not_mem_czSuperlevel (a := C.1 - α₀) (b := (C.1 - α₀) + α₀)
        hα₀ hM₀ hC1 (by linarith) ⟨by linarith, by linarith⟩
      have hrew : M₀ * (((C.1 - α₀) + α₀ - (C.1 - α₀)) / α₀) = M₀ := by field_simp [hα₀.ne']; ring
      linarith
    have hRcnt : badMassOpen Z m C.2 (C.2 + α₀) ≤ M₀ := by
      have h := mass_le_of_not_mem_czSuperlevel (a := C.2) (b := C.2 + α₀)
        hα₀ hM₀ hC2 (by linarith) ⟨le_rfl, by linarith⟩
      have hrew : M₀ * ((C.2 + α₀ - C.2) / α₀) = M₀ := by field_simp [hα₀.ne']; ring
      linarith
    obtain ⟨uL, huL, hsepL⟩ := cz_gap_nudge_exists Z m hm hα₀ hM₀ hLcnt
    obtain ⟨uR, huR, hsepR⟩ := cz_gap_nudge_exists Z m hm hα₀ hM₀ hRcnt
    exact ⟨uL, uR, by simpa using huL, huR, hsepL, hsepR⟩
  let mkNudge : ℝ × ℝ → (ℝ × ℝ) × List (ℝ × ℝ) := fun C =>
    if hC : C ∈ rawComps then
      let uL := (hnudge_each C hC).choose
      let uR := (hnudge_each C hC).choose_spec.choose
      ((uL, uR), [C])
    else ((C.1, C.2), [C])
  let nudged : List ((ℝ × ℝ) × List (ℝ × ℝ)) := rawComps.map mkNudge
  have hnudged_pair : nudged.Pairwise (fun a b => a.1.1 ≤ b.1.1) := by
    dsimp only [nudged]; rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (R := fun a b => a.2 ≤ b.1) ?_ hraw_pair
    intro C₁ C₂ hC₁ hC₂ hle
    dsimp only [mkNudge]; simp only [hC₁, hC₂, ↓reduceDIte]
    have h1 := (hnudge_each C₁ hC₁).choose_spec.choose_spec.1
    have h2 := (hnudge_each C₂ hC₂).choose_spec.choose_spec.1
    linarith [h1.2, h2.1, hraw_len C₁ hC₁]
  have hnudged_disj : nudged.Pairwise (fun a b => ∀ C₁ ∈ a.2, ∀ C₂ ∈ b.2, C₁.2 ≤ C₂.1) := by
    dsimp only [nudged]; rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (R := fun a b => a.2 ≤ b.1) ?_ hraw_pair
    intro C₁ C₂ hC₁ hC₂ hle D₁ hD₁ D₂ hD₂
    dsimp only [mkNudge] at hD₁ hD₂
    simp only [hC₁, hC₂, ↓reduceDIte] at hD₁ hD₂
    simp only [List.mem_singleton] at hD₁ hD₂
    subst hD₁; subst hD₂; exact hle
  cases hN : nudged with
  | nil =>
    have hraw_nil : rawComps = [] := List.map_eq_nil_iff.mp hN
    refine ⟨[], [], List.Pairwise.nil, fun u => by simpa [hraw_nil] using hraw_cov u,
      by simp, by simp, ?_, by simp, by simp, ?_, fun _ _ _ _ _ _ _ _ _ I hI => by simp at hI⟩
    · intro u hu; rw [hraw_cov, hraw_nil] at hu; simp at hu
    · intro a b hba ⟨u, huab, _⟩
      have hu_out : u ∉ czSuperlevel Z m α₀ M₀ := by rw [hraw_cov, hraw_nil]; simp
      exact mass_le_of_not_mem_czSuperlevel hα₀ hM₀ hu_out hba ⟨huab.1.le, huab.2.le⟩
  | cons cur rest =>
    have hnudged_elem : ∀ x ∈ cur :: rest,
        x.1.1 < x.1.2 ∧
        (∀ C ∈ x.2, C.1 ∈ Set.Ioo x.1.1 x.1.2 ∧ C.2 ∈ Set.Ioo x.1.1 x.1.2) ∧
        x.1.2 - x.1.1 ≤ 3 * (x.2.map (fun C => C.2 - C.1)).sum ∧
        (x.2.Pairwise (fun a b => a.2 ≤ b.1) ∧
          ∀ C ∈ x.2, C.1 ≤ C.2 ∧ (M₀ / 2) * ((C.2 - C.1) / α₀) ≤ badMassOpen Z m C.1 C.2) ∧
        (∀ γ ∈ Z, α₀ / (2 * (M₀ + 1)) ≤ |x.1.1 - γ|) ∧
        (∀ γ ∈ Z, α₀ / (2 * (M₀ + 1)) ≤ |x.1.2 - γ|) := by
      intro x hx
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp (hN ▸ hx)
      dsimp only [mkNudge]; simp only [hC, ↓reduceDIte]
      have hspec := (hnudge_each C hC).choose_spec.choose_spec
      have hlenC := hraw_len C hC
      have hdens : (M₀ / 2) * ((C.2 - C.1) / α₀) ≤ badMassOpen Z m C.1 C.2 :=
        cz_component_besicovitch_density Z m hα₀ hM₀ (by linarith)
          (fun u hu => (hraw_cov u).mpr ⟨C, hC, hu⟩) (hraw_end_out C hC).1 (hraw_end_out C hC).2
      refine ⟨by linarith [hspec.1.2, hspec.2.1.1], ?_, ?_, ⟨by simp, ?_⟩, hspec.2.2.1, hspec.2.2.2⟩
      · intro D hD; simp only [List.mem_singleton] at hD; subst hD
        exact ⟨⟨hspec.1.2, by linarith [hspec.2.1.1]⟩, ⟨by linarith [hspec.1.2], hspec.2.1.1⟩⟩
      · simp only [List.map_singleton, List.sum_singleton]
        linarith [hspec.1.1, hspec.2.1.2, hlenC]
      · intro D hD; simp only [List.mem_singleton] at hD; subst hD; exact ⟨by linarith, hdens⟩
    rw [hN] at hnudged_pair hnudged_disj
    let merged := mergeNudgedStep cur rest
    obtain ⟨hM_el, hM_pair, hM_cov, hM_perm⟩ :=
      mergeNudgedStep_spec Z m hα₀ hM₀ rest cur
        (hnudged_elem cur (by simp)).1
        (fun x hx => (hnudged_elem x (List.mem_cons_of_mem _ hx)).1)
        hnudged_pair
        (hnudged_elem cur (by simp)).2.1
        (fun x hx => (hnudged_elem x (List.mem_cons_of_mem _ hx)).2.1)
        (hnudged_elem cur (by simp)).2.2.1
        (fun x hx => (hnudged_elem x (List.mem_cons_of_mem _ hx)).2.2.1)
        (hnudged_elem cur (by simp)).2.2.2.1
        (fun x hx => (hnudged_elem x (List.mem_cons_of_mem _ hx)).2.2.2.1)
        hnudged_disj ⟨cur, by simp, rfl⟩ ⟨cur, by simp, rfl⟩
    let boxes : List (ℝ × ℝ) := merged.map Prod.fst
    have hperm_raw : (merged.map (fun y => y.2)).flatten.Perm rawComps := by
      have hflat : ((cur :: rest).map (fun x => x.2)).flatten = rawComps := by
        rw [← hN]; dsimp only [nudged]; rw [List.map_map]
        have hcomp : ((fun x : (ℝ × ℝ) × List (ℝ × ℝ) => x.2) ∘ mkNudge) = fun C => [C] := by
          ext C; dsimp only [Function.comp_apply, mkNudge]; split_ifs <;> rfl
        rw [hcomp]
        clear hN hnudged_elem hnudged_pair hnudged_disj hM_el hM_pair hM_cov hM_perm hraw_len hraw_pair
          hraw_cov hraw_end_out hnudge_each mkNudge nudged merged boxes hcomp
        induction rawComps with | nil => rfl | cons a t ih => simp [ih]
      exact hflat ▸ hM_perm
    have hboxes_cov : czSuperlevel Z m α₀ M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 := by
      intro u hu
      obtain ⟨C, hC, huC⟩ := (hraw_cov u).mp hu
      have hxN : mkNudge C ∈ cur :: rest := hN ▸ List.mem_map.mpr ⟨C, hC, rfl⟩
      have hspec := (hnudge_each C hC).choose_spec.choose_spec
      have hu_nudge : u ∈ Set.Ioo (mkNudge C).1.1 (mkNudge C).1.2 := by
        dsimp only [mkNudge]; simp only [hC, ↓reduceDIte]
        exact ⟨lt_trans hspec.1.2 huC.1, lt_trans huC.2 hspec.2.1.1⟩
      obtain ⟨y, hyM, huy⟩ := hM_cov (mkNudge C) hxN u hu_nudge
      exact Set.mem_iUnion₂.mpr ⟨y.1, List.mem_map.mpr ⟨y, hyM, rfl⟩, huy⟩
    have hboxes_pair : boxes.Pairwise (fun a b => a.2 < b.1) := by
      dsimp only [boxes]; rw [List.pairwise_map]; exact hM_pair
    have hbox_end_out : ∀ I ∈ boxes, I.1 ∉ czSuperlevel Z m α₀ M₀ ∧ I.2 ∉ czSuperlevel Z m α₀ M₀ := by
      intro I hI
      have hlt_all : ∀ J ∈ boxes, J.1 < J.2 := fun J hJ => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hJ; exact (hM_el y hy).1
      have hout_end : ∀ v : ℝ, (v = I.1 ∨ v = I.2) → v ∉ czSuperlevel Z m α₀ M₀ := by
        intro v hv hmem
        obtain ⟨J, hJ, hvJ⟩ := Set.mem_iUnion₂.mp (hboxes_cov hmem)
        by_cases hJI : J = I
        · subst hJI; rcases hv with rfl | rfl <;> exact lt_irrefl _ (by first | exact hvJ.1 | exact hvJ.2)
        · have hord : J.2 < I.1 ∨ I.2 < J.1 := by
            have hP := List.pairwise_iff_get.mp hboxes_pair
            obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hJ
            obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hI
            rcases lt_trichotomy i j with hij | rfl | hji
            · exact Or.inl (hP i j hij)
            · exact absurd rfl hJI
            · exact Or.inr (hP j i hji)
          rcases hv with rfl | rfl <;> rcases hord with h | h <;> linarith [hlt_all I hI, hlt_all J hJ, hvJ.1, hvJ.2]
      exact ⟨hout_end I.1 (Or.inl rfl), hout_end I.2 (Or.inr rfl)⟩
    have hy2_ne : ∀ y ∈ merged, ∃ C ∈ y.2, C ∈ rawComps := by
      intro y hy
      have hlen_pos : 0 < y.2.length := by
        by_contra h0
        have heq : y.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
        have h3 := (hM_el y hy).2.2.1
        rw [heq] at h3; simp at h3; linarith [(hM_el y hy).1]
      obtain ⟨C, hC⟩ := List.exists_mem_of_length_pos hlen_pos
      have hCflat : C ∈ (merged.map (fun z => z.2)).flatten :=
        List.mem_flatten.mpr ⟨y.2, List.mem_map.mpr ⟨y, hy, rfl⟩, hC⟩
      exact ⟨C, hC, hperm_raw.subset hCflat⟩
    have hboxes_W1 : ∀ I ∈ boxes, 1 ≤ unfoldedWidth T I.1 I.2 := by
      intro I hI
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hI
      obtain ⟨C, hCy, hCraw⟩ := hy2_ne y hy
      have hin := (hM_el y hy).2.2.2.1 C hCy
      unfold unfoldedWidth; rw [one_le_div hα₀]
      linarith [hraw_len C hCraw, hin.1.1, hin.2.2]
    have hsum_W : (boxes.map (fun I => unfoldedWidth T I.1 I.2)).sum ≤
        3 * (rawComps.map (fun C => unfoldedWidth T C.1 C.2)).sum := by
      have h1 : (boxes.map (fun I => I.2 - I.1)).sum ≤ 3 * (rawComps.map (fun C => C.2 - C.1)).sum := by
        have hmap : (boxes.map (fun I => I.2 - I.1)).sum = (merged.map (fun y => y.1.2 - y.1.1)).sum := by
          dsimp only [boxes]; rw [List.map_map]; rfl
        rw [hmap]
        have hstep : (merged.map (fun y => y.1.2 - y.1.1)).sum ≤
            (merged.map (fun y => 3 * (y.2.map (fun C => C.2 - C.1)).sum)).sum := by
          have hle_list : ∀ (L : List ((ℝ × ℝ) × List (ℝ × ℝ))) (f g : ((ℝ × ℝ) × List (ℝ × ℝ)) → ℝ),
              (∀ y ∈ L, f y ≤ g y) → (L.map f).sum ≤ (L.map g).sum := by
            intro L f g hfg; induction L with
            | nil => simp
            | cons a t ih => simp only [List.map_cons, List.sum_cons]; linarith [hfg a (by simp), ih (fun z hz => hfg z (List.mem_cons_of_mem _ hz))]
          exact hle_list merged _ _ (fun y hy => (hM_el y hy).2.2.1)
        have h3mul : (merged.map (fun y => 3 * (y.2.map (fun C => C.2 - C.1)).sum)).sum =
            3 * ((merged.map (fun y => y.2)).flatten.map (fun C => C.2 - C.1)).sum := by
          clear hstep hmap hperm_raw
          induction merged with
          | nil => simp
          | cons y ys ih =>
            simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append]
            linarith
        rw [h3mul, (hperm_raw.map _).sum_eq] at hstep
        exact hstep
      have hdiv_sum : ∀ (L : List (ℝ × ℝ)),
          (L.map (fun I => unfoldedWidth T I.1 I.2)).sum = (L.map (fun I => I.2 - I.1)).sum / α₀ := by
        intro L; induction L with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, unfoldedWidth]
          change (a.2 - a.1) / α₀ + (t.map (fun I => unfoldedWidth T I.1 I.2)).sum = _
          rw [ih, add_div]
      rw [hdiv_sum boxes, hdiv_sum rawComps, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 hα₀.le
    have hboxes_props : ∀ I ∈ boxes,
        M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T I.1 I.2 ∧
        (∀ γ ∈ Z, Real.pi / ((M₀ + 1) * L_T T) ≤ |I.1 - γ|) ∧
        (∀ γ ∈ Z, Real.pi / ((M₀ + 1) * L_T T) ≤ |I.2 - γ|) ∧
        IsBoundaryDensityBounded Z m α₀ M₀ I.1 ∧
        IsBoundaryDensityBounded Z m α₀ M₀ I.2 := by
      intro I hI
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hI
      have hy_prop := hM_el y hy
      have hWpos : 0 < unfoldedWidth T y.1.1 y.1.2 :=
        lt_of_lt_of_le zero_lt_one (hboxes_W1 y.1 (List.mem_map.mpr ⟨y, hy, rfl⟩))
      have hdens : M₀ / 6 ≤ badMassOpen Z m y.1.1 y.1.2 / unfoldedWidth T y.1.1 y.1.2 := by
        rw [le_div_iff₀ hWpos]
        have hsum_mass : (M₀ / 2) * ((y.2.map (fun C => C.2 - C.1)).sum / α₀) ≤
            (y.2.map (fun C => badMassOpen Z m C.1 C.2)).sum := by
          have h1 : ∀ (L : List (ℝ × ℝ)), (∀ C ∈ L, (M₀ / 2) * ((C.2 - C.1) / α₀) ≤ badMassOpen Z m C.1 C.2) →
              (M₀ / 2) * ((L.map (fun C => C.2 - C.1)).sum / α₀) ≤ (L.map (fun C => badMassOpen Z m C.1 C.2)).sum := by
            intro L hL; induction L with
            | nil => simp
            | cons C t ih =>
              simp only [List.map_cons, List.sum_cons]
              have hC := hL C (by simp)
              have ht := ih (fun D hD => hL D (List.mem_cons_of_mem _ hD))
              have hrew : (M₀ / 2) * (((C.2 - C.1) + (t.map (fun D => D.2 - D.1)).sum) / α₀) =
                  (M₀ / 2) * ((C.2 - C.1) / α₀) + (M₀ / 2) * ((t.map (fun D => D.2 - D.1)).sum / α₀) := by ring
              linarith
          exact h1 y.2 (fun C hC => (hy_prop.2.2.2.2.2.1 C hC).2)
        have hle_tot := sum_badMassOpen_of_pairwise Z m y.2 hy_prop.2.2.2.2.1
          (fun C hC => ⟨(hy_prop.2.2.2.2.2.1 C hC).1, (hy_prop.2.2.2.1 C hC).1.1.le, (hy_prop.2.2.2.1 C hC).2.2.le⟩)
        have hW3 : unfoldedWidth T y.1.1 y.1.2 ≤ 3 * ((y.2.map (fun C => C.2 - C.1)).sum / α₀) := by
          unfold unfoldedWidth; rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hy_prop.2.2.1 hα₀.le
        have hfinal : (M₀ / 6) * unfoldedWidth T y.1.1 y.1.2 ≤
            (M₀ / 2) * ((y.2.map (fun C => C.2 - C.1)).sum / α₀) := by
          have hmul := mul_le_mul_of_nonneg_left hW3 (by positivity : 0 ≤ M₀ / 6)
          linarith
        exact hfinal.trans (hsum_mass.trans hle_tot)
      obtain ⟨xL, hxL, hL_eq⟩ := hy_prop.2.2.2.2.2.2.1
      obtain ⟨xR, hxR, hR_eq⟩ := hy_prop.2.2.2.2.2.2.2
      have hsepL : ∀ γ ∈ Z, Real.pi / ((M₀ + 1) * L_T T) ≤ |y.1.1 - γ| := fun γ hγ => by
        rw [← hpi_eq, hL_eq]; exact (hnudged_elem xL hxL).2.2.2.2.1 γ hγ
      have hsepR : ∀ γ ∈ Z, Real.pi / ((M₀ + 1) * L_T T) ≤ |y.1.2 - γ| := fun γ hγ => by
        rw [← hpi_eq, hR_eq]; exact (hnudged_elem xR hxR).2.2.2.2.2 γ hγ
      obtain ⟨hout1, hout2⟩ := hbox_end_out y.1 (List.mem_map.mpr ⟨y, hy, rfl⟩)
      have hbd1 : IsBoundaryDensityBounded Z m α₀ M₀ y.1.1 := fun r hr => by
        have hr0 : 0 ≤ r := by linarith
        have h := mass_le_of_not_mem_czSuperlevel (a := y.1.1 - r) (b := y.1.1 + r)
          hα₀ hM₀ hout1 (by linarith) ⟨by linarith, by linarith⟩
        have hrew : M₀ * ((y.1.1 + r - (y.1.1 - r)) / α₀) = 2 * M₀ * (r / α₀) := by ring
        linarith
      have hbd2 : IsBoundaryDensityBounded Z m α₀ M₀ y.1.2 := fun r hr => by
        have hr0 : 0 ≤ r := by linarith
        have h := mass_le_of_not_mem_czSuperlevel (a := y.1.2 - r) (b := y.1.2 + r)
          hα₀ hM₀ hout2 (by linarith) ⟨by linarith, by linarith⟩
        have hrew : M₀ * ((y.1.2 + r - (y.1.2 - r)) / α₀) = 2 * M₀ * (r / α₀) := by ring
        linarith
      exact ⟨hdens, hsepL, hsepR, hbd1, hbd2⟩
    have hBLD : IsBLDOutside Z m α₀ M₀ boxes := by
      intro a b hba ⟨u, huab, huout⟩
      have hu_not_cz : u ∉ czSuperlevel Z m α₀ M₀ := by
        intro hmem
        obtain ⟨I, hI, huI⟩ := Set.mem_iUnion₂.mp (hboxes_cov hmem)
        exact huout I hI ⟨huI.1.le, huI.2.le⟩
      exact mass_le_of_not_mem_czSuperlevel hα₀ hM₀ hu_not_cz hba ⟨huab.1.le, huab.2.le⟩
    have hEdom : ∀ (Zg E : Finset ℝ) {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → 18 / δ ≤ M₀ →
        Z ⊆ Zg ∪ E → (∀ γ ∈ Zg, m γ = 1) →
        (∀ γ₁ ∈ Zg, ∀ γ₂ ∈ Zg, γ₁ < γ₂ → δ * α₀ ≤ γ₂ - γ₁) →
        ∀ I ∈ boxes, (1 / 2 : ℝ) * badMassOpen Z m I.1 I.2 ≤ badMassOpen E m I.1 I.2 := by
      intro Zg E δ hδ0 hδhalf hM18 hZsub hZg1 hZgsep I hI
      have hW1 : 1 ≤ unfoldedWidth T I.1 I.2 := hboxes_W1 I hI
      have hWpos : 0 < unfoldedWidth T I.1 I.2 := lt_of_lt_of_le zero_lt_one hW1
      have hba : α₀ ≤ I.2 - I.1 := (one_le_div hα₀).mp hW1
      have hdens := (le_div_iff₀ hWpos).mp (hboxes_props I hI).1
      have hZg_mass : badMassOpen Zg m I.1 I.2 ≤ (unfoldedWidth T I.1 I.2) / δ + 1 := by
        have heq : badMassOpen Zg m I.1 I.2 = ((Zg.filter (fun γ => I.1 < γ ∧ γ < I.2)).card : ℝ) := by
          unfold badMassOpen
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          refine Finset.sum_congr rfl fun γ hγ => ?_
          rw [hZg1 γ (Finset.mem_filter.mp hγ).1, Nat.cast_one]
        rw [heq]; exact separated_good_card_le hα₀ hδ0 hba hZgsep
      have hsplit : badMassOpen Z m I.1 I.2 ≤ badMassOpen Zg m I.1 I.2 + badMassOpen E m I.1 I.2 := by
        unfold badMassOpen
        have hsub_f : Z.filter (fun γ => I.1 < γ ∧ γ < I.2) ⊆
            Zg.filter (fun γ => I.1 < γ ∧ γ < I.2) ∪ E.filter (fun γ => I.1 < γ ∧ γ < I.2) := by
          intro γ hγ
          obtain ⟨hγZ, h1, h2⟩ := Finset.mem_filter.mp hγ
          rcases Finset.mem_union.mp (hZsub hγZ) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, h1, h2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, h1, h2⟩)
        calc ∑ γ ∈ Z.filter (fun γ => I.1 < γ ∧ γ < I.2), (m γ : ℝ)
            ≤ ∑ γ ∈ Zg.filter (fun γ => I.1 < γ ∧ γ < I.2) ∪ E.filter (fun γ => I.1 < γ ∧ γ < I.2),
                (m γ : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_f (fun _ _ _ => Nat.cast_nonneg _)
          _ ≤ (∑ γ ∈ Zg.filter (fun γ => I.1 < γ ∧ γ < I.2), (m γ : ℝ)) +
              (∑ γ ∈ E.filter (fun γ => I.1 < γ ∧ γ < I.2), (m γ : ℝ)) := by
              have h := Finset.sum_union_inter
                (s₁ := Zg.filter (fun γ => I.1 < γ ∧ γ < I.2))
                (s₂ := E.filter (fun γ => I.1 < γ ∧ γ < I.2)) (f := fun γ => (m γ : ℝ))
              have hnn : 0 ≤ ∑ γ ∈ Zg.filter (fun γ => I.1 < γ ∧ γ < I.2) ∩
                  E.filter (fun γ => I.1 < γ ∧ γ < I.2), (m γ : ℝ) :=
                Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
              linarith
      have h32 : 1 / δ + 1 ≤ M₀ / 12 := by
        have h1 : (1 : ℝ) ≤ 1 / (2 * δ) := (one_le_div (by positivity)).mpr (by linarith)
        have h2 : 1 / δ + 1 / (2 * δ) = 3 / (2 * δ) := by field_simp [hδ0.ne']; ring
        have h3 : 3 / (2 * δ) ≤ M₀ / 12 := by
          have : 3 / (2 * δ) = (18 / δ) / 12 := by ring
          linarith
        linarith
      have hZg_half : badMassOpen Zg m I.1 I.2 ≤ (1 / 2 : ℝ) * badMassOpen Z m I.1 I.2 := by
        calc badMassOpen Zg m I.1 I.2
            ≤ unfoldedWidth T I.1 I.2 / δ + 1 := hZg_mass
          _ ≤ unfoldedWidth T I.1 I.2 / δ + unfoldedWidth T I.1 I.2 := by linarith
          _ = (1 / δ + 1) * unfoldedWidth T I.1 I.2 := by ring
          _ ≤ (M₀ / 12) * unfoldedWidth T I.1 I.2 := mul_le_mul_of_nonneg_right h32 hWpos.le
          _ = (1 / 2 : ℝ) * ((M₀ / 6) * unfoldedWidth T I.1 I.2) := by ring
          _ ≤ (1 / 2 : ℝ) * badMassOpen Z m I.1 I.2 := by linarith
      linarith
    exact ⟨boxes, rawComps, hraw_pair, hraw_cov, hboxes_W1, hboxes_pair, hboxes_cov, hsum_W, hboxes_props, hBLD, hEdom⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `cz_besicovitch_nudge_merge_theorem` at `T = 1000, M₀ = 200` on `Z = ∅`. -/
example :
    ∃ boxes rawComps : List (ℝ × ℝ),
      rawComps.Pairwise (fun a b => a.2 ≤ b.1) ∧
      (∀ u : ℝ, u ∈ czSuperlevel (∅ : Finset ℝ) (fun _ => 1) (alpha0 1000) 200 ↔
        ∃ C ∈ rawComps, C.1 < u ∧ u < C.2) ∧
      boxes.Pairwise (fun a b => a.2 < b.1) ∧
      IsBLDOutside (∅ : Finset ℝ) (fun _ => 1) (alpha0 1000) 200 boxes ∧
      (boxes.map (fun I => unfoldedWidth 1000 I.1 I.2)).sum ≤
        3 * (rawComps.map (fun C => unfoldedWidth 1000 C.1 C.2)).sum := by
  obtain ⟨boxes, rawComps, hrawP, hrawC, _, hpair, _, hW, _, hBLD, _⟩ :=
    cz_besicovitch_nudge_merge_theorem ∅ (fun _ => 1) (by simp) (T := 1000) (M₀ := 200)
      (by linarith [Real.pi_lt_four]) (by norm_num)
  exact ⟨boxes, rawComps, hrawP, hrawC, hpair, hBLD, hW⟩

end BallotBessel.CZCover
