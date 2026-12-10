/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.ShellBase.P6A_VitaliBoxExcision
import MultiscaleBulk.Bulk.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (`785` Thm. 1A, Part 1A) — 1D Besicovitch Covering (`≤ 2`), Gap Nudge & CZ Components

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. Core definitions: `badMassOpen`, `unfoldedWidth`, `czSuperlevel`, `IsBoundaryDensityBounded`,
   `IsBLDOutside`.
2. **`besicovitch_1d_overlap_le_two` (`LP1 = 1/2`):** Every finite family `S` of closed 1D intervals
   admits a subcollection `B ⊆ S` with identical union and pointwise overlap `≤ 2`.
3. **`cz_gap_nudge_exists`:** Pigeonhole outward gap nudge inside `[a, a + α₀]` (`≤ M₀` zero mass)
   producing `u ∈ (a, a + α₀)` with `dist(u, Z) ≥ α₀ / (2 (M₀ + 1)) = π / ((M₀ + 1) L_T)`.
4. **`cz_superlevel_finite_components` & `cz_component_besicovitch_density`:** Exact finite
   pairwise-disjoint open-component decomposition of `czSuperlevel Z m α₀ M₀`, with every component
   `(A, B)` satisfying `B - A ≥ α₀` and Besicovitch density `(M₀ / 2) ((B - A) / α₀) ≤ m((A, B))`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Real Finset Set MeasureTheory
open MultiscaleBulk.Bulk
open BallotBessel.ShellBase

namespace BallotBessel.CZCover

noncomputable section

/-! ## 1. Core Definitions for CZ Superlevel, Density & Boundary Predicates -/

/-- Open-interval multiplicity mass `∑_{γ ∈ Z ∩ (a, b)} m(γ)` of a finite zero set `(Z, m)`. -/
def badMassOpen (Z : Finset ℝ) (m : ℝ → ℕ) (a b : ℝ) : ℝ :=
  ∑ γ ∈ Z.filter (fun γ => a < γ ∧ γ < b), (m γ : ℝ)

/-- Unfolded interval width `(b - a) / α₀(T) = (b - a) L_T(T) / (2π)`. -/
def unfoldedWidth (T a b : ℝ) : ℝ :=
  (b - a) / alpha0 T

/-- 1D Calderón–Zygmund superlevel set `U_CZ(M₀)` at scale `α₀ > 0`:
union of all open intervals `(a, b)` of length `b - a ≥ α₀` with `m((a, b)) > M₀ (b - a) / α₀`. -/
def czSuperlevel (Z : Finset ℝ) (m : ℝ → ℕ) (α₀ M₀ : ℝ) : Set ℝ :=
  {u : ℝ | ∃ a b : ℝ, α₀ ≤ b - a ∧ u ∈ Set.Ioo a b ∧ M₀ * ((b - a) / α₀) < badMassOpen Z m a b}

/-- Boundary density bound `D_Z(u; 1) ≤ 2 M₀`: every centered open interval `(u - r, u + r)` of
half-width `r ≥ α₀ / 2` has zero mass at most `2 M₀ (r / α₀)`. -/
def IsBoundaryDensityBounded (Z : Finset ℝ) (m : ℝ → ℕ) (α₀ M₀ u : ℝ) : Prop :=
  ∀ r : ℝ, α₀ / 2 ≤ r → badMassOpen Z m (u - r) (u + r) ≤ 2 * M₀ * (r / α₀)

/-- `BLD(M₀)` outside `boxes`: every open interval `(a, b)` of length `≥ α₀` meeting the complement
of `⋃ I ∈ boxes, [I.1, I.2]` carries mass at most `M₀ (b - a) / α₀`. -/
def IsBLDOutside (Z : Finset ℝ) (m : ℝ → ℕ) (α₀ M₀ : ℝ) (boxes : List (ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ, α₀ ≤ b - a →
    (∃ u ∈ Set.Ioo a b, ∀ I ∈ boxes, u ∉ Set.Icc I.1 I.2) →
    badMassOpen Z m a b ≤ M₀ * ((b - a) / α₀)

/-! ## 2. 1D Besicovitch Covering Theorem (Overlap `≤ 2`, `LP1 = 1/2`) -/

private lemma exists_min_card_subcover (S : Finset (ℝ × ℝ)) :
    ∃ B : Finset (ℝ × ℝ), B ⊆ S ∧
      (⋃ I ∈ B, Set.Icc I.1 I.2) = (⋃ I ∈ S, Set.Icc I.1 I.2) ∧
      ∀ B' : Finset (ℝ × ℝ), B' ⊆ S →
        (⋃ I ∈ B', Set.Icc I.1 I.2) = (⋃ I ∈ S, Set.Icc I.1 I.2) → B.card ≤ B'.card := by
  let P : ℕ → Prop := fun k => ∃ B : Finset (ℝ × ℝ), B ⊆ S ∧ B.card = k ∧
    (⋃ I ∈ B, Set.Icc I.1 I.2) = (⋃ I ∈ S, Set.Icc I.1 I.2)
  have hP : ∃ k, P k := ⟨S.card, S, Finset.Subset.refl S, rfl, rfl⟩
  obtain ⟨B, hBS, hBcard, hBcov⟩ := Nat.find_spec hP
  refine ⟨B, hBS, hBcov, fun B' hB'S hB'cov => ?_⟩
  rw [hBcard]
  exact Nat.find_min' hP ⟨B', hB'S, rfl, hB'cov⟩

/-- **1D Besicovitch Covering Theorem (Overlap `≤ 2`, `LP1 = 1/2`):**
Every finite family `S` of closed 1D intervals admits a subcollection `B ⊆ S` with the exact same
union and pointwise overlap `(B.filter (fun I => x ∈ Set.Icc I.1 I.2)).card ≤ 2` for all `x : ℝ`. -/
theorem besicovitch_1d_overlap_le_two (S : Finset (ℝ × ℝ)) :
    ∃ B : Finset (ℝ × ℝ), B ⊆ S ∧
      (⋃ I ∈ B, Set.Icc I.1 I.2) = (⋃ I ∈ S, Set.Icc I.1 I.2) ∧
      ∀ x : ℝ, (B.filter (fun I => x ∈ Set.Icc I.1 I.2)).card ≤ 2 := by
  obtain ⟨B, hBS, hBcov, hBmin⟩ := exists_min_card_subcover S
  refine ⟨B, hBS, hBcov, fun x => ?_⟩
  by_contra hgt; push Not at hgt
  set F : Finset (ℝ × ℝ) := B.filter (fun I => x ∈ Set.Icc I.1 I.2)
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨IL, hILF, hILmin⟩ := Finset.exists_min_image F Prod.fst hFne
  obtain ⟨IR, hIRF, hIRmax⟩ := Finset.exists_max_image F Prod.snd hFne
  have hF_sub : F ⊆ B := Finset.filter_subset _ B
  have hcard_erase : 1 ≤ ((F.erase IL).erase IR).card := by
    have h1 : F.card - 1 ≤ (F.erase IL).card := by rw [Finset.card_erase_of_mem hILF]
    by_cases hmem : IR ∈ F.erase IL
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨IM, hIMF⟩ := Finset.card_pos.mp (by omega : 0 < ((F.erase IL).erase IR).card)
  have hIM_ne_IR : IM ≠ IR := (Finset.mem_erase.mp hIMF).1
  have hIM_erase : IM ∈ F.erase IL := (Finset.mem_erase.mp hIMF).2
  have hIM_ne_IL : IM ≠ IL := (Finset.mem_erase.mp hIM_erase).1
  have hIM_in_F : IM ∈ F := (Finset.mem_erase.mp hIM_erase).2
  have hIM_in_B : IM ∈ B := hF_sub hIM_in_F
  have hIL_in_B' : IL ∈ B.erase IM := Finset.mem_erase.mpr ⟨hIM_ne_IL.symm, hF_sub hILF⟩
  have hIR_in_B' : IR ∈ B.erase IM := Finset.mem_erase.mpr ⟨hIM_ne_IR.symm, hF_sub hIRF⟩
  have hxIL : IL.1 ≤ x ∧ x ≤ IL.2 := (Finset.mem_filter.mp hILF).2
  have hxIR : IR.1 ≤ x ∧ x ≤ IR.2 := (Finset.mem_filter.mp hIRF).2
  have hIM_sub : Set.Icc IM.1 IM.2 ⊆ Set.Icc IL.1 IL.2 ∪ Set.Icc IR.1 IR.2 := by
    intro y hy
    rcases le_total y x with hyx | hxy
    · exact Or.inl ⟨le_trans (hILmin IM hIM_in_F) hy.1, le_trans hyx hxIL.2⟩
    · exact Or.inr ⟨le_trans hxIR.1 hxy, le_trans hy.2 (hIRmax IM hIM_in_F)⟩
  have hcov' : (⋃ I ∈ B.erase IM, Set.Icc I.1 I.2) = (⋃ I ∈ S, Set.Icc I.1 I.2) := by
    rw [← hBcov]; ext y; simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨I, hI, hyI⟩; exact ⟨I, Finset.mem_of_mem_erase hI, hyI⟩
    · rintro ⟨I, hI, hyI⟩
      by_cases hIeq : I = IM
      · subst hIeq; rcases hIM_sub hyI with hL | hR
        · exact ⟨IL, hIL_in_B', hL⟩
        · exact ⟨IR, hIR_in_B', hR⟩
      · exact ⟨I, Finset.mem_erase.mpr ⟨hIeq, hI⟩, hyI⟩
  have hle := hBmin (B.erase IM) ((Finset.erase_subset IM B).trans hBS) hcov'
  have hlt : (B.erase IM).card < B.card := Finset.card_erase_lt_of_mem hIM_in_B
  omega

/-! ## 3. Pigeonhole Outward Gap Nudge -/

private lemma sorted_gap_pigeonhole {a b : ℝ} (hab : a < b) :
    ∀ (L : List ℝ), L.Pairwise (· ≤ ·) → (∀ x ∈ L, x ∈ Set.Icc a b) →
      ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧
        (b - a) / ((L.length : ℝ) + 1) ≤ d - c ∧
        ∀ x ∈ L, x ∉ Set.Ioo c d := by
  intro L
  induction L generalizing a with
  | nil =>
    intro _ _
    refine ⟨a, b, le_rfl, hab, le_rfl, by simp, by simp⟩
  | cons x xs ih =>
    intro hpair hmem
    have hx_ab : a ≤ x ∧ x ≤ b := hmem x (by simp)
    have hxs_pair : xs.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    have hx_le : ∀ y ∈ xs, x ≤ y := (List.pairwise_cons.mp hpair).1
    have hxs_xb : ∀ y ∈ xs, y ∈ Set.Icc x b := fun y hy =>
      ⟨hx_le y hy, (hmem y (List.mem_cons_of_mem _ hy)).2⟩
    have hlen_pos : (0 : ℝ) < ((xs.length : ℝ) + 1) + 1 := by positivity
    by_cases hxb : x < b
    · obtain ⟨c, d, hxc, hcd, hdb, hgap, hno⟩ := ih hxb hxs_pair hxs_xb
      by_cases hfirst : (b - a) / (((xs.length : ℝ) + 1) + 1) ≤ x - a
      · refine ⟨a, x, le_rfl, ?_, hx_ab.2, ?_, ?_⟩
        · have hpos : 0 < (b - a) / (((xs.length : ℝ) + 1) + 1) := div_pos (sub_pos.mpr hab) hlen_pos
          linarith
        · simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hfirst
        · intro y hy hyoo
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact lt_irrefl _ hyoo.2
          · exact not_lt_of_ge (hx_le y hy') hyoo.2
      · push Not at hfirst
        refine ⟨c, d, le_trans hx_ab.1 hxc, hcd, hdb, ?_, ?_⟩
        · have hsub_gt : (b - a) * ((xs.length : ℝ) + 1) / (((xs.length : ℝ) + 1) + 1) < b - x := by
            have h3 : (b - a) - (b - a) / (((xs.length : ℝ) + 1) + 1) =
                (b - a) * ((xs.length : ℝ) + 1) / (((xs.length : ℝ) + 1) + 1) := by
              field_simp [hlen_pos.ne']; ring
            linarith
          have hdiv : (b - a) / (((xs.length : ℝ) + 1) + 1) ≤ (b - x) / ((xs.length : ℝ) + 1) := by
            rw [div_le_div_iff₀ hlen_pos (by positivity)]
            have hmul := (div_lt_iff₀ hlen_pos).mp hsub_gt
            linarith
          have hcast : (((x :: xs).length : ℝ) + 1) = ((xs.length : ℝ) + 1) + 1 := by
            simp [Nat.cast_add, Nat.cast_one, add_assoc]
          rw [hcast]
          exact le_trans hdiv hgap
        · intro y hy hyoo
          rcases List.mem_cons.mp hy with rfl | hy'
          · linarith [hyoo.1, hxc]
          · exact hno y hy' hyoo
    · have hxeq : x = b := le_antisymm hx_ab.2 (not_lt.mp hxb)
      subst hxeq
      refine ⟨a, x, le_rfl, hab, le_rfl, ?_, ?_⟩
      · have h1 : (1 : ℝ) ≤ ((x :: xs).length : ℝ) + 1 := by simp; positivity
        exact div_le_self (sub_nonneg.mpr hab.le) h1
      · intro y hy hyoo
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact lt_irrefl _ hyoo.2
        · exact not_lt_of_ge (hx_le y hy') hyoo.2

/-- **Pigeonhole Outward Gap Nudge (`785` Thm. 1A):**
If `(a, a + α₀)` contains total multiplicity mass `≤ M₀` (`∀ γ ∈ Z, 1 ≤ m γ`), then there exists
a nudged wall point `u ∈ (a, a + α₀)` satisfying `α₀ / (2 (M₀ + 1)) ≤ |u - γ|` for ALL `γ ∈ Z`. -/
theorem cz_gap_nudge_exists (Z : Finset ℝ) (m : ℝ → ℕ) (hm : ∀ γ ∈ Z, 1 ≤ m γ)
    {a α₀ M₀ : ℝ} (hα₀ : 0 < α₀) (hM₀ : 0 < M₀)
    (hcnt : badMassOpen Z m a (a + α₀) ≤ M₀) :
    ∃ u ∈ Set.Ioo a (a + α₀), ∀ γ ∈ Z, α₀ / (2 * (M₀ + 1)) ≤ |u - γ| := by
  let F : Finset ℝ := Z.filter (fun γ => a < γ ∧ γ < a + α₀)
  have hFcard : (F.card : ℝ) ≤ M₀ := by
    have h1 : (F.card : ℝ) ≤ badMassOpen Z m a (a + α₀) := by
      unfold badMassOpen
      calc (F.card : ℝ) = ∑ _γ ∈ F, (1 : ℝ) := by simp
        _ ≤ ∑ γ ∈ F, (m γ : ℝ) := Finset.sum_le_sum fun γ hγ => by
            exact_mod_cast hm γ (Finset.mem_filter.mp hγ).1
    exact le_trans h1 hcnt
  let L : List ℝ := F.toList.insertionSort (· ≤ ·)
  have hperm : L.Perm F.toList := List.perm_insertionSort (· ≤ ·) F.toList
  have hpair : L.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) F.toList
  have hLlen : (L.length : ℝ) ≤ M₀ := by
    have h1 : L.length = F.card := hperm.length_eq.trans F.length_toList
    rw [h1]; exact hFcard
  have hLmem : ∀ x ∈ L, x ∈ Set.Icc a (a + α₀) := fun x hx => by
    have hxF : x ∈ F := Finset.mem_toList.mp (hperm.subset hx)
    have h := (Finset.mem_filter.mp hxF).2
    exact ⟨h.1.le, h.2.le⟩
  obtain ⟨c, d, hac, hcd, hdb, hgap, hno⟩ :=
    sorted_gap_pigeonhole (by linarith : a < a + α₀) L hpair hLmem
  refine ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, fun γ hγ => ?_⟩
  have hgap' : α₀ / (M₀ + 1) ≤ d - c := by
    have hsub : a + α₀ - a = α₀ := by ring
    rw [hsub] at hgap
    have hposL : (0 : ℝ) < (L.length : ℝ) + 1 := by positivity
    exact le_trans (div_le_div_of_nonneg_left hα₀.le hposL (by linarith)) hgap
  have hhalf : α₀ / (2 * (M₀ + 1)) ≤ (d - c) / 2 := by
    have h1 : α₀ / (2 * (M₀ + 1)) = (α₀ / (M₀ + 1)) / 2 := by
      field_simp [(by positivity : M₀ + 1 ≠ 0)]
    rw [h1]; linarith
  have hnot_oo : γ ∉ Set.Ioo c d := by
    intro hγoo
    have hγF : γ ∈ F := Finset.mem_filter.mpr ⟨hγ, lt_of_le_of_lt hac hγoo.1, lt_of_lt_of_le hγoo.2 hdb⟩
    exact hno γ (hperm.symm.subset (Finset.mem_toList.mpr hγF)) hγoo
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot_oo
  rcases hnot_oo with hle | hge
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

/-! ## 4. Finite Open-Component Decomposition & Besicovitch Density of `U_CZ(M₀)` -/

private lemma badMassOpen_mono_aux {Z : Finset ℝ} {m : ℝ → ℕ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    badMassOpen Z m a₁ b₁ ≤ badMassOpen Z m a₂ b₂ := by
  unfold badMassOpen
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
  obtain ⟨hZ, h1, h2⟩ := Finset.mem_filter.mp hγ
  exact Finset.mem_filter.mpr ⟨hZ, lt_of_le_of_lt ha h1, lt_of_lt_of_le h2 hb⟩

private def mergeOpenStep (cur : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [cur]
  | nxt :: rest =>
    if nxt.1 < cur.2 then mergeOpenStep (cur.1, max cur.2 nxt.2) rest
    else cur :: mergeOpenStep nxt rest

private lemma mergeOpenStep_spec :
    ∀ (rest : List (ℝ × ℝ)) (cur : ℝ × ℝ),
      cur.1 < cur.2 → (∀ x ∈ rest, x.1 < x.2) →
      (cur :: rest).Pairwise (fun a b => a.1 ≤ b.1) →
      (∀ y ∈ mergeOpenStep cur rest, y.1 < y.2 ∧ cur.1 ≤ y.1) ∧
      (mergeOpenStep cur rest).Pairwise (fun a b => a.2 ≤ b.1) ∧
      (∀ u, (u ∈ Set.Ioo cur.1 cur.2 ∨ ∃ x ∈ rest, u ∈ Set.Ioo x.1 x.2) ↔
        ∃ y ∈ mergeOpenStep cur rest, u ∈ Set.Ioo y.1 y.2) ∧
      (∀ α₀ : ℝ, α₀ ≤ cur.2 - cur.1 → (∀ x ∈ rest, α₀ ≤ x.2 - x.1) →
        ∀ y ∈ mergeOpenStep cur rest, α₀ ≤ y.2 - y.1)
  | [], cur, hcur, _, _ => by
    refine ⟨?_, by simp [mergeOpenStep], fun u => by simp [mergeOpenStep], ?_⟩
    · intro y hy; simp only [mergeOpenStep, List.mem_singleton] at hy; subst hy; exact ⟨hcur, le_rfl⟩
    · intro α₀ hα _ y hy; simp only [mergeOpenStep, List.mem_singleton] at hy; subst hy; exact hα
  | nxt :: rest, cur, hcur, hrest, hpair => by
    have hcur_le : ∀ x ∈ nxt :: rest, cur.1 ≤ x.1 := (List.pairwise_cons.mp hpair).1
    have hrest_pair : (nxt :: rest).Pairwise (fun a b => a.1 ≤ b.1) := (List.pairwise_cons.mp hpair).2
    have hnxt_lt : nxt.1 < nxt.2 := hrest nxt (by simp)
    have hrest_lt : ∀ x ∈ rest, x.1 < x.2 := fun x hx => hrest x (List.mem_cons_of_mem _ hx)
    have hcur_nxt : cur.1 ≤ nxt.1 := hcur_le nxt (by simp)
    dsimp only [mergeOpenStep]
    split_ifs with hmerge
    · let cur' : ℝ × ℝ := (cur.1, max cur.2 nxt.2)
      have hcur'_lt : cur'.1 < cur'.2 := lt_of_lt_of_le hcur (le_max_left _ _)
      have hpair' : (cur' :: rest).Pairwise (fun a b => a.1 ≤ b.1) :=
        List.pairwise_cons.mpr ⟨fun x hx => hcur_le x (List.mem_cons_of_mem _ hx),
          (List.pairwise_cons.mp hrest_pair).2⟩
      obtain ⟨h1, h2, h3, h4⟩ := mergeOpenStep_spec rest cur' hcur'_lt hrest_lt hpair'
      refine ⟨h1, h2, fun u => ?_, fun α₀ hαc hαr => ?_⟩
      · rw [← h3 u]
        constructor
        · rintro (hc | ⟨x, hx, hux⟩)
          · exact Or.inl ⟨hc.1, lt_of_lt_of_le hc.2 (le_max_left _ _)⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inl ⟨lt_of_le_of_lt hcur_nxt hux.1, lt_of_lt_of_le hux.2 (le_max_right _ _)⟩
            · exact Or.inr ⟨x, hx', hux⟩
        · rintro (hc' | ⟨x, hx, hux⟩)
          · by_cases hu2 : u < cur.2
            · exact Or.inl ⟨hc'.1, hu2⟩
            · exact Or.inr ⟨nxt, by simp, lt_of_lt_of_le hmerge (not_lt.mp hu2), by
                have hmax := hc'.2; dsimp only [cur'] at hmax
                rcases max_choice cur.2 nxt.2 with hm | hm <;> rw [hm] at hmax
                · exact absurd hmax hu2
                · exact hmax⟩
          · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hux⟩
      · exact h4 α₀ (by dsimp only [cur']; linarith [le_max_left cur.2 nxt.2])
          (fun x hx => hαr x (List.mem_cons_of_mem _ hx))
    · push Not at hmerge
      obtain ⟨h1, h2, h3, h4⟩ := mergeOpenStep_spec rest nxt hnxt_lt hrest_lt hrest_pair
      refine ⟨?_, ?_, fun u => ?_, fun α₀ hαc hαr y hy => ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨hcur, le_rfl⟩
        · exact ⟨(h1 y hy').1, le_trans hcur_nxt (h1 y hy').2⟩
      · refine List.pairwise_cons.mpr ⟨fun y hy => le_trans hmerge (h1 y hy).2, h2⟩
      · constructor
        · rintro (hc | ⟨x, hx, hux⟩)
          · exact ⟨cur, by simp, hc⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · obtain ⟨y, hy, huy⟩ := (h3 u).mp (Or.inl hux)
              exact ⟨y, List.mem_cons_of_mem _ hy, huy⟩
            · obtain ⟨y, hy, huy⟩ := (h3 u).mp (Or.inr ⟨x, hx', hux⟩)
              exact ⟨y, List.mem_cons_of_mem _ hy, huy⟩
        · rintro ⟨y, hy, huy⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Or.inl huy
          · rcases (h3 u).mpr ⟨y, hy', huy⟩ with h | ⟨x, hx, hux⟩
            · exact Or.inr ⟨nxt, by simp, h⟩
            · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hux⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact hαc
        · exact h4 α₀ (hαr nxt (by simp)) (fun x hx => hαr x (List.mem_cons_of_mem _ hx)) y hy'

/-- **Exact Finite Open-Component Decomposition of `U_CZ(M₀)`:**
`czSuperlevel Z m α₀ M₀` is identically equal to a finite sorted union of pairwise-disjoint open
intervals `(A_i, B_i)` (`B_i - A_i ≥ α₀`, `A_{i+1} ≥ B_i`). -/
theorem cz_superlevel_finite_components (Z : Finset ℝ) (m : ℝ → ℕ)
    {α₀ M₀ : ℝ} (hα₀ : 0 < α₀) (hM₀ : 0 < M₀) :
    ∃ rawComps : List (ℝ × ℝ),
      (∀ C ∈ rawComps, α₀ ≤ C.2 - C.1) ∧
      rawComps.Pairwise (fun a b => a.2 ≤ b.1) ∧
      (∀ u, u ∈ czSuperlevel Z m α₀ M₀ ↔ ∃ C ∈ rawComps, u ∈ Set.Ioo C.1 C.2) := by
  let P : Finset (ℝ × ℝ) := (Z ×ˢ Z).filter (fun p =>
    p.1 ≤ p.2 ∧ M₀ * max 1 ((p.2 - p.1) / α₀) < badMass Z m p.1 p.2)
  let Llen : ℝ × ℝ → ℝ := fun p => (badMass Z m p.1 p.2 / M₀) * α₀
  let raw : List (ℝ × ℝ) := P.toList.map (fun p => (p.2 - Llen p, p.1 + Llen p))
  have hLlen_gt : ∀ p ∈ P, α₀ < Llen p ∧ p.2 - p.1 < Llen p := by
    intro p hpP
    have hcond := (Finset.mem_filter.mp hpP).2
    have hLgt1 : α₀ < Llen p := by
      dsimp only [Llen]
      have h1 : M₀ < badMass Z m p.1 p.2 :=
        lt_of_le_of_lt (by nlinarith [le_max_left (1 : ℝ) ((p.2 - p.1) / α₀)]) hcond.2
      have h2 : 1 < badMass Z m p.1 p.2 / M₀ := (one_lt_div hM₀).mpr h1
      nlinarith
    have hLgt2 : p.2 - p.1 < Llen p := by
      dsimp only [Llen]
      have h1 : M₀ * ((p.2 - p.1) / α₀) < badMass Z m p.1 p.2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right 1 _) hM₀.le) hcond.2
      have h2 : M₀ * (p.2 - p.1) < badMass Z m p.1 p.2 * α₀ := by
        rw [← mul_div_assoc, div_lt_iff₀ hα₀] at h1; exact h1
      rw [div_mul_eq_mul_div, lt_div_iff₀ hM₀]; linarith
    exact ⟨hLgt1, hLgt2⟩
  have hraw_len : ∀ I ∈ raw, α₀ ≤ I.2 - I.1 := by
    intro I hI
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hI
    obtain ⟨h1, h2⟩ := hLlen_gt p (Finset.mem_toList.mp hp)
    linarith
  have hraw_cov : ∀ u : ℝ, u ∈ czSuperlevel Z m α₀ M₀ ↔ ∃ I ∈ raw, u ∈ Set.Ioo I.1 I.2 := by
    intro u; constructor
    · rintro ⟨a, b, hba, ⟨hau, hub⟩, hmass⟩
      let S : Finset ℝ := Z.filter (fun γ => a < γ ∧ γ < b)
      have hSne : S.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        have h0 : badMassOpen Z m a b = 0 := by
          unfold badMassOpen; change ∑ γ ∈ S, (m γ : ℝ) = 0; simp [h]
        have hpos : 0 < M₀ * ((b - a) / α₀) := by
          have : 0 < b - a := by linarith
          positivity
        linarith
      let zL : ℝ := S.min' hSne
      let zR : ℝ := S.max' hSne
      have hzL_S : zL ∈ S := Finset.min'_mem S hSne
      have hzR_S : zR ∈ S := Finset.max'_mem S hSne
      have hzLR : zL ≤ zR := Finset.min'_le S zR hzR_S
      have hSe : badMassOpen Z m a b = badMass Z m zL zR := by
        unfold badMassOpen badMass
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext γ; simp only [Finset.mem_filter]; constructor
        · intro hγ
          have hγS : γ ∈ S := Finset.mem_filter.mpr hγ
          exact ⟨hγ.1, Finset.min'_le S γ hγS, Finset.le_max' S γ hγS⟩
        · rintro ⟨hγZ, h1, h2⟩
          exact ⟨hγZ, lt_of_lt_of_le (Finset.mem_filter.mp hzL_S).2.1 h1,
            lt_of_le_of_lt h2 (Finset.mem_filter.mp hzR_S).2.2⟩
      have hLgt : b - a < Llen (zL, zR) := by
        dsimp only [Llen]
        have h1 : M₀ * (b - a) < badMassOpen Z m a b * α₀ := by
          rw [← mul_div_assoc, div_lt_iff₀ hα₀] at hmass; exact hmass
        rw [← hSe, div_mul_eq_mul_div, lt_div_iff₀ hM₀]; linarith
      have hpP : (zL, zR) ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp hzL_S).1, (Finset.mem_filter.mp hzR_S).1⟩, hzLR, ?_⟩
        rw [← hSe]
        have h1 : 1 ≤ (b - a) / α₀ := (one_le_div hα₀).mpr hba
        have h2 : (zR - zL) / α₀ ≤ (b - a) / α₀ :=
          div_le_div_of_nonneg_right
            (by linarith [(Finset.mem_filter.mp hzL_S).2.1, (Finset.mem_filter.mp hzR_S).2.2]) hα₀.le
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (max_le h1 h2) hM₀.le) hmass
      refine ⟨(zR - Llen (zL, zR), zL + Llen (zL, zR)),
        List.mem_map.mpr ⟨(zL, zR), Finset.mem_toList.mpr hpP, rfl⟩, ?_, ?_⟩
      · linarith [(Finset.mem_filter.mp hzR_S).2.2]
      · linarith [(Finset.mem_filter.mp hzL_S).2.1]
    · rintro ⟨I, hI, huI⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hI
      obtain ⟨hLgt1, hLgt2⟩ := hLlen_gt p (Finset.mem_toList.mp hp)
      set x₁ : ℝ := min u p.1
      set x₂ : ℝ := max u p.2
      have hx_lt : x₂ - x₁ < Llen p := by
        dsimp only [x₁, x₂]
        rcases min_choice u p.1 with hm1 | hm1 <;> rcases max_choice u p.2 with hm2 | hm2 <;>
          rw [hm1, hm2] <;> linarith [huI.1, huI.2, hLgt1, hLgt2]
      set ε : ℝ := (Llen p - (x₂ - x₁)) / 3
      have hε : 0 < ε := div_pos (sub_pos.mpr hx_lt) (by norm_num)
      set a : ℝ := x₁ - ε
      set b : ℝ := max (x₂ + ε) (a + α₀)
      have hba : α₀ ≤ b - a := by dsimp only [b]; linarith [le_max_right (x₂ + ε) (a + α₀)]
      have hba_lt : b - a < Llen p := by
        dsimp only [b]
        rcases max_choice (x₂ + ε) (a + α₀) with hm | hm <;> rw [hm]
        · dsimp only [a, ε]; linarith
        · linarith
      have hau : a < u := by dsimp only [a, x₁]; linarith [min_le_left u p.1]
      have hub : u < b := by dsimp only [b, x₂]; linarith [le_max_left (x₂ + ε) (a + α₀), le_max_left u p.2]
      have hap1 : a < p.1 := by dsimp only [a, x₁]; linarith [min_le_right u p.1]
      have hp2b : p.2 < b := by dsimp only [b, x₂]; linarith [le_max_left (x₂ + ε) (a + α₀), le_max_right u p.2]
      have hmass_ge : badMass Z m p.1 p.2 ≤ badMassOpen Z m a b := by
        unfold badMass badMassOpen
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
        obtain ⟨hγZ, h1, h2⟩ := Finset.mem_filter.mp hγ
        exact Finset.mem_filter.mpr ⟨hγZ, lt_of_lt_of_le hap1 h1, lt_of_le_of_lt h2 hp2b⟩
      have hmass_gt : M₀ * ((b - a) / α₀) < badMass Z m p.1 p.2 := by
        dsimp only [Llen] at hba_lt
        rw [div_mul_eq_mul_div, lt_div_iff₀ hM₀] at hba_lt
        rw [← mul_div_assoc, div_lt_iff₀ hα₀]; linarith
      exact ⟨a, b, hba, ⟨hau, hub⟩, lt_of_lt_of_le hmass_gt hmass_ge⟩
  let S := raw.insertionSort (fun a b => a.1 ≤ b.1)
  have hperm : S.Perm raw := List.perm_insertionSort _ raw
  have hpair : S.Pairwise (fun a b => a.1 ≤ b.1) := List.pairwise_insertionSort _ raw
  have hS_len : ∀ I ∈ S, α₀ ≤ I.2 - I.1 := fun I hI => hraw_len I (hperm.subset hI)
  cases hS : S with
  | nil =>
    refine ⟨[], by simp, by simp, fun u => ?_⟩
    rw [hraw_cov u]
    simp only [List.not_mem_nil, false_and, exists_false, iff_false, not_exists, not_and]
    intro I hI
    exact absurd (hperm.symm.subset hI) (by simp [hS])
  | cons cur rest =>
    rw [hS] at hpair hS_len
    have hcur_lt : cur.1 < cur.2 := by linarith [hS_len cur (by simp)]
    have hrest_lt : ∀ x ∈ rest, x.1 < x.2 := fun x hx => by linarith [hS_len x (List.mem_cons_of_mem _ hx)]
    obtain ⟨_, h2, h3, h4⟩ := mergeOpenStep_spec rest cur hcur_lt hrest_lt hpair
    refine ⟨mergeOpenStep cur rest, h4 α₀ (hS_len cur (by simp))
      (fun x hx => hS_len x (List.mem_cons_of_mem _ hx)), h2, fun u => ?_⟩
    rw [hraw_cov u, ← h3 u]
    constructor
    · rintro ⟨I, hI, huI⟩
      have hIS : I ∈ cur :: rest := hS ▸ hperm.symm.subset hI
      rcases List.mem_cons.mp hIS with rfl | hI'
      · exact Or.inl huI
      · exact Or.inr ⟨I, hI', huI⟩
    · rintro (hu | ⟨I, hI, huI⟩)
      · exact ⟨cur, hperm.subset (hS ▸ List.mem_cons_self ..), hu⟩
      · exact ⟨I, hperm.subset (hS ▸ List.mem_cons_of_mem _ hI), huI⟩

/-- **Besicovitch Overlap-`≤ 2` Density Floor on Every Connected Component of `U_CZ(M₀)` (`LP1 = 1/2`):**
`(M₀ / 2) * ((B - A) / α₀) ≤ badMassOpen Z m A B`. -/
theorem cz_component_besicovitch_density (Z : Finset ℝ) (m : ℝ → ℕ)
    {α₀ M₀ A B : ℝ} (hα₀ : 0 < α₀) (hM₀ : 0 < M₀) (hAB : A < B)
    (hsub : Set.Ioo A B ⊆ czSuperlevel Z m α₀ M₀)
    (hAout : A ∉ czSuperlevel Z m α₀ M₀) (hBout : B ∉ czSuperlevel Z m α₀ M₀) :
    (M₀ / 2) * ((B - A) / α₀) ≤ badMassOpen Z m A B := by
  suffices hη : ∀ η : ℝ, 0 < η → η < (B - A) / 2 →
      (M₀ / 2) * ((B - A - 2 * η) / α₀) ≤ badMassOpen Z m A B by
    by_contra hlt; push Not at hlt
    let ε : ℝ := (M₀ / 2) * ((B - A) / α₀) - badMassOpen Z m A B
    have hε : 0 < ε := sub_pos.mpr hlt
    let η : ℝ := min ((B - A) / 4) (ε * α₀ / (2 * M₀))
    have hη0 : 0 < η := lt_min (by linarith) (by positivity)
    have hη_lt : η < (B - A) / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hη η hη0 hη_lt
    have h2 : M₀ * η / α₀ ≤ ε / 2 := by
      have hη2 : η ≤ ε * α₀ / (2 * M₀) := min_le_right _ _
      rw [div_le_iff₀ hα₀]
      have hmul := mul_le_mul_of_nonneg_left hη2 hM₀.le
      have hr : M₀ * (ε * α₀ / (2 * M₀)) = (ε / 2) * α₀ := by field_simp [hM₀.ne']
      linarith
    have hrew : (M₀ / 2) * ((B - A - 2 * η) / α₀) =
        (M₀ / 2) * ((B - A) / α₀) - M₀ * η / α₀ := by ring
    dsimp only [ε] at h2
    linarith
  intro η hη0 hη_lt
  have hcomp_cov : Set.Icc (A + η) (B - η) ⊆
      ⋃ (p : {p : ℝ × ℝ // α₀ ≤ p.2 - p.1 ∧ M₀ * ((p.2 - p.1) / α₀) < badMassOpen Z m p.1 p.2}),
        Set.Ioo p.1.1 p.1.2 := by
    intro x hx
    obtain ⟨a, b, hba, hxab, hmass⟩ := hsub (show x ∈ Set.Ioo A B from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact Set.mem_iUnion.mpr ⟨⟨(a, b), hba, hmass⟩, hxab⟩
  obtain ⟨F, hFcov⟩ := isCompact_Icc.elim_finite_subcover
    (fun p : {p : ℝ × ℝ // α₀ ≤ p.2 - p.1 ∧ M₀ * ((p.2 - p.1) / α₀) < badMassOpen Z m p.1 p.2} =>
      Set.Ioo p.1.1 p.1.2)
    (fun _ => isOpen_Ioo) hcomp_cov
  let S : Finset (ℝ × ℝ) := F.filter (fun p => (Set.Ioo p.1.1 p.1.2 ∩ Set.Ioo A B).Nonempty)
    |>.image Subtype.val
  have hS_prop : ∀ I ∈ S, α₀ ≤ I.2 - I.1 ∧ M₀ * ((I.2 - I.1) / α₀) < badMassOpen Z m I.1 I.2 ∧
      A ≤ I.1 ∧ I.2 ≤ B := by
    intro I hI
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨y, hyp, hyAB⟩ := (Finset.mem_filter.mp hp).2
    have hIoo_sub : Set.Ioo p.1.1 p.1.2 ⊆ czSuperlevel Z m α₀ M₀ :=
      fun z hz => ⟨p.1.1, p.1.2, p.2.1, hz, p.2.2⟩
    have hA_le : A ≤ p.1.1 := by
      by_contra hlt; push Not at hlt
      exact hAout (hIoo_sub ⟨hlt, lt_trans hyAB.1 hyp.2⟩)
    have hB_ge : p.1.2 ≤ B := by
      by_contra hlt; push Not at hlt
      exact hBout (hIoo_sub ⟨lt_trans hyp.1 hyAB.2, hlt⟩)
    exact ⟨p.2.1, p.2.2, hA_le, hB_ge⟩
  have hS_cov : Set.Icc (A + η) (B - η) ⊆ ⋃ I ∈ S, Set.Icc I.1 I.2 := by
    intro x hx
    obtain ⟨p, hpF, hxp⟩ := Set.mem_iUnion₂.mp (hFcov hx)
    have hne : (Set.Ioo p.1.1 p.1.2 ∩ Set.Ioo A B).Nonempty :=
      ⟨x, hxp, by linarith [hx.1], by linarith [hx.2]⟩
    have hpS : p.1 ∈ S := Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, hne⟩, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨p.1, hpS, hxp.1.le, hxp.2.le⟩
  obtain ⟨Bcov, hBsub, hBunion, hovl⟩ := besicovitch_1d_overlap_le_two S
  have hBcov_Icc : Set.Icc (A + η) (B - η) ⊆ ⋃ I ∈ Bcov, Set.Icc I.1 I.2 := hBunion.symm ▸ hS_cov
  have hlen_le : B - A - 2 * η ≤ ∑ I ∈ Bcov, (I.2 - I.1) := by
    have hvol := (MeasureTheory.measure_mono (μ := volume) hBcov_Icc).trans
      (MeasureTheory.measure_biUnion_finset_le Bcov _)
    rw [Real.volume_Icc] at hvol
    have hsum_eq : ∑ I ∈ Bcov, volume (Set.Icc I.1 I.2) = ENNReal.ofReal (∑ I ∈ Bcov, (I.2 - I.1)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun I hI => by linarith [(hS_prop I (hBsub hI)).1])]
      refine Finset.sum_congr rfl fun I _ => Real.volume_Icc
    rw [hsum_eq] at hvol
    have hsum_nn : 0 ≤ ∑ I ∈ Bcov, (I.2 - I.1) :=
      Finset.sum_nonneg fun I hI => by linarith [(hS_prop I (hBsub hI)).1]
    have h1 := (ENNReal.ofReal_le_ofReal_iff hsum_nn).mp hvol
    have hsub_eq : B - η - (A + η) = B - A - 2 * η := by ring
    linarith
  have hmass_sum : (M₀ / α₀) * ∑ I ∈ Bcov, (I.2 - I.1) ≤ ∑ I ∈ Bcov, badMassOpen Z m I.1 I.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I hI => ?_
    have h := (hS_prop I (hBsub hI)).2.1
    linarith [show (M₀ / α₀) * (I.2 - I.1) = M₀ * ((I.2 - I.1) / α₀) by ring]
  have hdouble : ∑ I ∈ Bcov, badMassOpen Z m I.1 I.2 ≤ 2 * badMassOpen Z m A B := by
    unfold badMassOpen
    have hswap : ∑ I ∈ Bcov, ∑ γ ∈ Z.filter (fun γ => I.1 < γ ∧ γ < I.2), (m γ : ℝ) =
        ∑ γ ∈ Z.filter (fun γ => A < γ ∧ γ < B),
          (m γ : ℝ) * ((Bcov.filter (fun I => I.1 < γ ∧ γ < I.2)).card : ℝ) := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have hsub_cond : ∀ I ∈ Bcov, (I.1 < γ ∧ γ < I.2) → (A < γ ∧ γ < B) := fun I hI h =>
        ⟨lt_of_le_of_lt (hS_prop I (hBsub hI)).2.2.1 h.1, lt_of_lt_of_le h.2 (hS_prop I (hBsub hI)).2.2.2⟩
      by_cases hABγ : A < γ ∧ γ < B
      · simp only [hABγ]
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => by split_ifs <;> simp
      · simp only [hABγ, ite_false]
        refine Finset.sum_eq_zero fun I hI => ?_
        have hnot : ¬ (I.1 < γ ∧ γ < I.2) := fun h => hABγ (hsub_cond I hI h)
        simp [hnot]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    have hcard_le : (Bcov.filter (fun I => I.1 < γ ∧ γ < I.2)).card ≤ 2 := by
      have hsub_f : Bcov.filter (fun I => I.1 < γ ∧ γ < I.2) ⊆
          Bcov.filter (fun I => γ ∈ Set.Icc I.1 I.2) := fun I hI => by
        obtain ⟨hIB, h1, h2⟩ := Finset.mem_filter.mp hI
        exact Finset.mem_filter.mpr ⟨hIB, h1.le, h2.le⟩
      exact (Finset.card_le_card hsub_f).trans (hovl γ)
    have hcard_r : ((Bcov.filter (fun I => I.1 < γ ∧ γ < I.2)).card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
    nlinarith [Nat.cast_nonneg (α := ℝ) (m γ)]
  have hcomb : (M₀ / α₀) * (B - A - 2 * η) ≤ 2 * badMassOpen Z m A B :=
    (mul_le_mul_of_nonneg_left hlen_le (by positivity)).trans (hmass_sum.trans hdouble)
  have hrew : (M₀ / 2) * ((B - A - 2 * η) / α₀) = ((M₀ / α₀) * (B - A - 2 * η)) / 2 := by ring
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: 1D Besicovitch overlap `≤ 2` on 3 overlapping closed intervals and gap nudge
on `[0, 1]` at `M₀ = 200`. -/
example :
    (∃ B : Finset (ℝ × ℝ), B ⊆ ({(0, 2), (1, 3), (1 / 2, 5 / 2)} : Finset (ℝ × ℝ)) ∧
      (⋃ I ∈ B, Set.Icc I.1 I.2) =
        (⋃ I ∈ ({(0, 2), (1, 3), (1 / 2, 5 / 2)} : Finset (ℝ × ℝ)), Set.Icc I.1 I.2) ∧
      ∀ x : ℝ, (B.filter (fun I => x ∈ Set.Icc I.1 I.2)).card ≤ 2) ∧
    (∃ u ∈ Set.Ioo (0 : ℝ) (0 + 1), ∀ γ ∈ (∅ : Finset ℝ), 1 / (2 * (200 + 1)) ≤ |u - γ|) :=
  ⟨besicovitch_1d_overlap_le_two ({(0, 2), (1, 3), (1 / 2, 5 / 2)} : Finset (ℝ × ℝ)),
   cz_gap_nudge_exists ∅ (fun _ => 1) (by simp) (a := 0) (α₀ := 1) (M₀ := 200)
     one_pos (by norm_num) (by unfold badMassOpen; simp)⟩

end BallotBessel.CZCover
