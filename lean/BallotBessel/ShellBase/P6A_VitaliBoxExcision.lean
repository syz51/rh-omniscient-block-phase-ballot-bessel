/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import MultiscaleBulk.Bulk.Defs
import MultiscaleBulk.BoxExcision.BulkAndBoxExcision
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (Part I, `companion-result` Thm. 1) — 1D Vitali Disjoint Box Excision & Separation

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge structures):
1. `vitali_1d_finite_covering`: 1D finite Vitali 3-dilation covering theorem — every finite family
   of closed 1D balls `[c_i - r_i, c_i + r_i]` (`r_i > 0`) has a pairwise-disjoint subcollection
   whose 3-dilations `[c - 3 r, c + 3 r]` cover the entire union.
2. `sortAndMergeIntervals_spec`: recursive 1D interval-merging with configurable separation
   `gap ≥ 0`, producing sorted strictly `gap`-separated components with exact coverage, component
   count `≤ input`, and total length `≤ ∑ len + gap * input`.
3. `hl_vitali_disjoint_excision`: for ANY finite exceptional bad zero set `E : Finset ℝ` with
   arbitrary multiplicities `m : ℝ → ℕ` (ZERO spacing or simplicity assumptions on `E`!), constructs
   a finite sorted pairwise-disjoint family of excised intervals covering `{M μ_E > τ}` with
   component count `≤ E.card`, total excised length `≤ 3 * totalBadMass E m / τ + gap * E.card`,
   and exact Lebesgue volume bound.
4. `hl_good_separation`, `hl_good_dist_ge_pi_div`, & `hl_good_collar_doubling`: Hardy–Littlewood
   separation `dist(G, E) ≥ π / (λ L_T)` and collar doubling `|v - u| ≤ 1 / (4 τ) → v ∈ G(2 λ)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Real Finset MeasureTheory Set
open MultiscaleBulk.Bulk

namespace BallotBessel.ShellBase

noncomputable section

/-! ## 1. 1D Finite Vitali 3-Dilation Covering Theorem -/

/-- Closed 1D ball `[c - r, c + r]` centered at `p.1` with radius `p.2`. -/
def closedBall1D (p : ℝ × ℝ) : Set ℝ :=
  Set.Icc (p.1 - p.2) (p.1 + p.2)

/-- 3-dilated closed 1D ball `[c - 3 r, c + 3 r]`. -/
def dilate3Ball1D (p : ℝ × ℝ) : Set ℝ :=
  Set.Icc (p.1 - 3 * p.2) (p.1 + 3 * p.2)

lemma center_mem_closedBall1D {p : ℝ × ℝ} (hr : 0 ≤ p.2) : p.1 ∈ closedBall1D p :=
  ⟨by linarith, by linarith⟩

lemma closedBall1D_subset_dilate3_of_inter {p q : ℝ × ℝ}
    (_hp : 0 < p.2) (hle : p.2 ≤ q.2)
    (hint : (closedBall1D p ∩ closedBall1D q).Nonempty) :
    closedBall1D p ⊆ dilate3Ball1D q := by
  obtain ⟨x, hxp, hxq⟩ := hint
  intro y hy
  exact ⟨by linarith [hxp.1, hxp.2, hxq.1, hxq.2, hy.1, hy.2, hle],
         by linarith [hxp.1, hxp.2, hxq.1, hxq.2, hy.1, hy.2, hle]⟩

/-- **1D Finite Vitali 3-Dilation Covering Theorem:**
Every finite family `S` of closed 1D balls `[c_i - r_i, c_i + r_i]` (`r_i > 0`) admits a
pairwise-disjoint subcollection `V ⊆ S` whose 3-dilations cover every ball in `S`. -/
theorem vitali_1d_finite_covering (S : Finset (ℝ × ℝ)) (hpos : ∀ p ∈ S, 0 < p.2) :
    ∃ V : Finset (ℝ × ℝ), V ⊆ S ∧
      (V : Set (ℝ × ℝ)).PairwiseDisjoint closedBall1D ∧
      ∀ p ∈ S, ∃ q ∈ V, closedBall1D p ⊆ dilate3Ball1D q := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨q, hqS, hqmax⟩ := Finset.exists_max_image S Prod.snd hne
      let S' : Finset (ℝ × ℝ) := S.filter (fun p => Disjoint (closedBall1D p) (closedBall1D q))
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
      have hq_not_S' : q ∉ S' := by
        intro hmem
        have hdisj := (Finset.mem_filter.mp hmem).2
        exact Set.disjoint_left.mp hdisj
          (center_mem_closedBall1D (hpos q hqS).le) (center_mem_closedBall1D (hpos q hqS).le)
      have hcard_lt : S'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun heq => hq_not_S' (heq ▸ hqS)⟩)
      obtain ⟨V', hV'sub, hV'disj, hV'cov⟩ :=
        ih S'.card hcard_lt S' (fun p hp => hpos p (hS'_sub hp)) rfl
      refine ⟨insert q V', Finset.insert_subset hqS (hV'sub.trans hS'_sub), ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine hV'disj.insert fun p hp _ => ?_
        exact ((Finset.mem_filter.mp (hV'sub hp)).2).symm
      · intro p hpS
        by_cases hdisj : Disjoint (closedBall1D p) (closedBall1D q)
        · obtain ⟨v, hvV', hvsub⟩ := hV'cov p (Finset.mem_filter.mpr ⟨hpS, hdisj⟩)
          exact ⟨v, Finset.mem_insert_of_mem hvV', hvsub⟩
        · have hint : (closedBall1D p ∩ closedBall1D q).Nonempty :=
            Set.not_disjoint_iff_nonempty_inter.mp hdisj
          exact ⟨q, Finset.mem_insert_self q V',
            closedBall1D_subset_dilate3_of_inter (hpos p hpS) (hqmax p hpS) hint⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-! ## 2. 1D Finite Interval Merging into Sorted Pairwise-Disjoint Components -/

/-- Recursive merging step on a left-endpoint-sorted list of intervals with separation `gap`. -/
def mergeStep (gap : ℝ) (cur : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [cur]
  | nxt :: rest =>
    if nxt.1 ≤ cur.2 + gap then
      mergeStep gap (cur.1, max cur.2 nxt.2) rest
    else
      cur :: mergeStep gap nxt rest

/-- Merge a left-endpoint-sorted list of intervals into strictly `gap`-separated components. -/
def mergeSortedIntervals (gap : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | x :: xs => mergeStep gap x xs

/-- Sort an arbitrary list of intervals by left endpoint and merge into `gap`-separated components. -/
def sortAndMergeIntervals (gap : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  mergeSortedIntervals gap (L.insertionSort (fun a b => a.1 ≤ b.1))

private lemma mergeStep_props {gap : ℝ} (hgap : 0 ≤ gap) :
    ∀ (rest : List (ℝ × ℝ)) (cur : ℝ × ℝ),
      cur.1 ≤ cur.2 →
      (∀ x ∈ rest, x.1 ≤ x.2) →
      (cur :: rest).Pairwise (fun a b => a.1 ≤ b.1) →
      (∀ y ∈ mergeStep gap cur rest, y.1 ≤ y.2 ∧ cur.1 ≤ y.1) ∧
      (mergeStep gap cur rest).Pairwise (fun a b => a.2 + gap < b.1) ∧
      (∀ u, (u ∈ Set.Icc cur.1 cur.2 ∨ ∃ x ∈ rest, u ∈ Set.Icc x.1 x.2) →
        ∃ y ∈ mergeStep gap cur rest, u ∈ Set.Icc y.1 y.2) ∧
      (mergeStep gap cur rest).length ≤ rest.length + 1 ∧
      ((mergeStep gap cur rest).map (fun x => x.2 - x.1)).sum ≤
        (cur.2 - cur.1) + (rest.map (fun x => x.2 - x.1)).sum + gap * (rest.length : ℝ)
  | [], cur, hcur, _, _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y hy; simp only [mergeStep, List.mem_singleton] at hy; subst hy; exact ⟨hcur, le_rfl⟩
    · simp [mergeStep]
    · intro u hu
      rcases hu with h1 | ⟨x, hx, _⟩
      · exact ⟨cur, by simp [mergeStep], h1⟩
      · simp at hx
    · simp [mergeStep]
    · simp [mergeStep]
  | nxt :: rest, cur, hcur, hrest, hpair => by
    have hcur_le : ∀ x ∈ nxt :: rest, cur.1 ≤ x.1 := (List.pairwise_cons.mp hpair).1
    have hrest_pair : (nxt :: rest).Pairwise (fun a b => a.1 ≤ b.1) := (List.pairwise_cons.mp hpair).2
    have hnxt_valid : nxt.1 ≤ nxt.2 := hrest nxt (by simp)
    have hrest_valid : ∀ x ∈ rest, x.1 ≤ x.2 := fun x hx => hrest x (List.mem_cons_of_mem _ hx)
    have hcur_nxt : cur.1 ≤ nxt.1 := hcur_le nxt (by simp)
    dsimp only [mergeStep]
    split_ifs with hmerge
    · let cur' : ℝ × ℝ := (cur.1, max cur.2 nxt.2)
      have hcur'_valid : cur'.1 ≤ cur'.2 := le_trans hcur (le_max_left _ _)
      have hpair' : (cur' :: rest).Pairwise (fun a b => a.1 ≤ b.1) :=
        List.pairwise_cons.mpr ⟨fun x hx => hcur_le x (List.mem_cons_of_mem _ hx),
          (List.pairwise_cons.mp hrest_pair).2⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        mergeStep_props hgap rest cur' hcur'_valid hrest_valid hpair'
      have hmax_len : cur'.2 - cur'.1 ≤ (cur.2 - cur.1) + (nxt.2 - nxt.1) + gap := by
        dsimp only [cur']
        rcases le_total cur.2 nxt.2 with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith
      refine ⟨h1, h2, ?_, ?_, ?_⟩
      · intro u hu
        refine h3 u ?_
        rcases hu with hc | ⟨x, hx, hux⟩
        · exact Or.inl ⟨hc.1, le_trans hc.2 (le_max_left _ _)⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl ⟨le_trans hcur_nxt hux.1, le_trans hux.2 (le_max_right _ _)⟩
          · exact Or.inr ⟨x, hx', hux⟩
      · exact le_trans h4 (Nat.le_succ _)
      · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        dsimp only [cur'] at h5 hmax_len
        linarith
    · push Not at hmerge
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        mergeStep_props hgap rest nxt hnxt_valid hrest_valid hrest_pair
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨hcur, le_rfl⟩
        · exact ⟨(h1 y hy').1, le_trans hcur_nxt (h1 y hy').2⟩
      · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, h2⟩
        exact lt_of_lt_of_le hmerge (h1 y hy).2
      · intro u hu
        rcases hu with hc | ⟨x, hx, hux⟩
        · exact ⟨cur, List.mem_cons_self .., hc⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · obtain ⟨y, hy, huy⟩ := h3 u (Or.inl hux)
            exact ⟨y, List.mem_cons_of_mem _ hy, huy⟩
          · obtain ⟨y, hy, huy⟩ := h3 u (Or.inr ⟨x, hx', hux⟩)
            exact ⟨y, List.mem_cons_of_mem _ hy, huy⟩
      · simp only [List.length_cons]; exact Nat.succ_le_succ h4
      · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith

/-- **1D Interval Merging Theorem (`sortAndMergeIntervals`):**
For any finite list `L` of valid closed intervals `[a, b]` (`a ≤ b`) and separation `gap ≥ 0`,
`M := sortAndMergeIntervals gap L` is sorted and strictly `gap`-separated (`a.2 + gap < b.1`),
covers every interval in `L`, has at most `L.length` components, and satisfies
`∑ len(M) ≤ ∑ len(L) + gap * L.length`. -/
theorem sortAndMergeIntervals_spec {gap : ℝ} (hgap : 0 ≤ gap) (L : List (ℝ × ℝ))
    (hvalid : ∀ x ∈ L, x.1 ≤ x.2) :
    let M := sortAndMergeIntervals gap L
    (∀ y ∈ M, y.1 ≤ y.2) ∧
    M.Pairwise (fun a b => a.2 + gap < b.1) ∧
    (∀ x ∈ L, ∀ u ∈ Set.Icc x.1 x.2, ∃ y ∈ M, u ∈ Set.Icc y.1 y.2) ∧
    M.length ≤ L.length ∧
    (M.map (fun x => x.2 - x.1)).sum ≤ (L.map (fun x => x.2 - x.1)).sum + gap * (L.length : ℝ) := by
  let S := L.insertionSort (fun a b => a.1 ≤ b.1)
  have hperm : S.Perm L := List.perm_insertionSort _ L
  have hpair : S.Pairwise (fun a b => a.1 ≤ b.1) :=
    List.pairwise_insertionSort (fun a b => a.1 ≤ b.1) L
  have hS_valid : ∀ x ∈ S, x.1 ≤ x.2 := fun x hx => hvalid x (hperm.subset hx)
  have hlen_eq : S.length = L.length := hperm.length_eq
  have hsum_eq : (S.map (fun x => x.2 - x.1)).sum = (L.map (fun x => x.2 - x.1)).sum :=
    (hperm.map _).sum_eq
  change (∀ y ∈ mergeSortedIntervals gap S, y.1 ≤ y.2) ∧
    (mergeSortedIntervals gap S).Pairwise (fun a b => a.2 + gap < b.1) ∧
    (∀ x ∈ L, ∀ u ∈ Set.Icc x.1 x.2, ∃ y ∈ mergeSortedIntervals gap S, u ∈ Set.Icc y.1 y.2) ∧
    (mergeSortedIntervals gap S).length ≤ L.length ∧
    ((mergeSortedIntervals gap S).map (fun x => x.2 - x.1)).sum ≤
      (L.map (fun x => x.2 - x.1)).sum + gap * (L.length : ℝ)
  rw [← hlen_eq, ← hsum_eq]
  cases hS : S with
  | nil =>
    simp only [mergeSortedIntervals, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil,
      List.length_nil, le_refl, List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero, add_zero,
      true_and, and_true]
    intro x hx
    exact absurd (hperm.symm.subset hx) (by simp [hS])
  | cons cur rest =>
    rw [hS] at hpair hS_valid
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      mergeStep_props hgap rest cur (hS_valid cur (by simp))
        (fun x hx => hS_valid x (List.mem_cons_of_mem _ hx)) hpair
    refine ⟨fun y hy => (h1 y hy).1, h2, ?_, h4, ?_⟩
    · intro x hxL u hu
      have hxS : x ∈ cur :: rest := hS ▸ hperm.symm.subset hxL
      rcases List.mem_cons.mp hxS with rfl | hxrest
      · exact h3 u (Or.inl hu)
      · exact h3 u (Or.inr ⟨x, hxrest, hu⟩)
    · simp only [mergeSortedIntervals, List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      linarith

/-! ## 3. Discrete Hardy–Littlewood Maximal Function & Exact Vitali Excision Around `E` -/

/-- Atomic mass of exceptional bad zero set `E` (with multiplicity weight `m`) on `[a, b]`. -/
def badMass (E : Finset ℝ) (m : ℝ → ℕ) (a b : ℝ) : ℝ :=
  ∑ γ ∈ E.filter (fun γ => a ≤ γ ∧ γ ≤ b), (m γ : ℝ)

/-- Total multiplicity mass `μ_E(E) = ∑_{γ ∈ E} m(γ)` of the exceptional bad zero set `E`. -/
def totalBadMass (E : Finset ℝ) (m : ℝ → ℕ) : ℝ :=
  ∑ γ ∈ E, (m γ : ℝ)

/-- Hardy–Littlewood superlevel predicate `M μ_E(u) > τ`: there exists `r > 0` with
`μ_E([u - r, u + r]) > 2 τ r`. -/
def hlExceeds (E : Finset ℝ) (m : ℝ → ℕ) (τ u : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ 2 * τ * r < badMass E m (u - r) (u + r)

/-- Hardy–Littlewood bad set `U(λ) = {u : M μ_E(u) > λ L_T(T) / (2π)}`. -/
def hlBadSet (E : Finset ℝ) (m : ℝ → ℕ) (T lam : ℝ) : Set ℝ :=
  {u : ℝ | hlExceeds E m (lam * L_T T / (2 * Real.pi)) u}

/-- Surviving good bulk `G(λ) = [T, 2 T] \ U(λ)`. -/
def hlGoodBulk (E : Finset ℝ) (m : ℝ → ℕ) (T lam : ℝ) : Set ℝ :=
  Set.Icc T (2 * T) \ hlBadSet E m T lam

lemma badMass_nonneg (E : Finset ℝ) (m : ℝ → ℕ) (a b : ℝ) : 0 ≤ badMass E m a b :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma badMass_mono {E : Finset ℝ} {m : ℝ → ℕ} {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    badMass E m a₁ b₁ ≤ badMass E m a₂ b₂ := by
  unfold badMass
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
  obtain ⟨hE, h1, h2⟩ := Finset.mem_filter.mp hγ
  exact Finset.mem_filter.mpr ⟨hE, ha.trans h1, h2.trans hb⟩

lemma badMass_le_totalBadMass (E : Finset ℝ) (m : ℝ → ℕ) (a b : ℝ) :
    badMass E m a b ≤ totalBadMass E m :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _

/-- **Hardy–Littlewood Separation (`companion-result` Thm. 1(1)):**
If `¬ hlExceeds E m τ u` (`τ > 0`), then for every `γ ∈ E`, `m(γ) / (2 τ) ≤ |u - γ|`. -/
theorem hl_good_separation {E : Finset ℝ} {m : ℝ → ℕ} {τ u : ℝ} (hτ : 0 < τ)
    (hgood : ¬ hlExceeds E m τ u) {γ : ℝ} (hγ : γ ∈ E) :
    (m γ : ℝ) / (2 * τ) ≤ |u - γ| := by
  rw [div_le_iff₀ (by positivity)]
  by_contra hlt
  push Not at hlt
  have hlt_div : |u - γ| < (m γ : ℝ) / (2 * τ) := (lt_div_iff₀ (by positivity)).mpr hlt
  let r : ℝ := (|u - γ| + (m γ : ℝ) / (2 * τ)) / 2
  have hr_gt_abs : |u - γ| < r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg _) hr_gt_abs
  have h2τr_lt : 2 * τ * r < (m γ : ℝ) := by
    dsimp only [r]
    have hrew : 2 * τ * ((|u - γ| + (m γ : ℝ) / (2 * τ)) / 2) = τ * |u - γ| + (m γ : ℝ) / 2 := by
      field_simp [hτ.ne']
    linarith
  have hγ_in : γ ∈ E.filter (fun x => u - r ≤ x ∧ x ≤ u + r) := by
    refine Finset.mem_filter.mpr ⟨hγ, ?_, ?_⟩
    · linarith [(abs_le.mp hr_gt_abs.le).2]
    · linarith [(abs_le.mp hr_gt_abs.le).1]
  have hmass_ge : (m γ : ℝ) ≤ badMass E m (u - r) (u + r) :=
    Finset.single_le_sum (f := fun x => (m x : ℝ)) (fun _ _ => Nat.cast_nonneg _) hγ_in
  exact hgood ⟨r, hr_pos, lt_of_lt_of_le h2τr_lt hmass_ge⟩

/-- Specialization of `hl_good_separation` to `τ = lam * L_T T / (2π)`:
`π / (lam * L_T T) ≤ |u - γ|` for every `γ ∈ E` with `1 ≤ m γ`. -/
theorem hl_good_dist_ge_pi_div {E : Finset ℝ} {m : ℝ → ℕ} {T lam u : ℝ}
    (hT : 2 * Real.pi < T) (hlam : 0 < lam)
    (hu : u ∉ hlBadSet E m T lam) {γ : ℝ} (hγ : γ ∈ E) (hm : 1 ≤ m γ) :
    Real.pi / (lam * L_T T) ≤ |u - γ| := by
  have hLT : 0 < L_T T := L_T_pos hT
  have hτ : 0 < lam * L_T T / (2 * Real.pi) := by positivity
  have hsep := hl_good_separation hτ hu hγ
  have hm1 : (1 : ℝ) ≤ (m γ : ℝ) := by exact_mod_cast hm
  have heq : 1 / (2 * (lam * L_T T / (2 * Real.pi))) = Real.pi / (lam * L_T T) := by
    field_simp [hlam.ne', hLT.ne', Real.pi_pos.ne']
  rw [← heq]
  exact le_trans (div_le_div_of_nonneg_right hm1 (by positivity)) hsep

/-- **Hardy–Littlewood Collar Doubling (`companion-result` Thm. 1(2)):**
If `¬ hlExceeds E m τ u` (`τ > 0`, `∀ γ ∈ E, 1 ≤ m γ`), then every `v` within `|v - u| ≤ 1 / (4 τ)`
satisfies `¬ hlExceeds E m (2 * τ) v` (so `[u - r, u + r] ⊆ G(2 λ)` for `r ≤ π / (2 λ L_T)`). -/
theorem hl_good_collar_doubling {E : Finset ℝ} {m : ℝ → ℕ} {τ u v : ℝ}
    (hτ : 0 < τ) (hm : ∀ γ ∈ E, 1 ≤ m γ)
    (hgood : ¬ hlExceeds E m τ u) (hclose : |v - u| ≤ 1 / (4 * τ)) :
    ¬ hlExceeds E m (2 * τ) v := by
  rintro ⟨r, hr0, hmass⟩
  by_cases hr_small : r < 1 / (4 * τ)
  · have hzero : badMass E m (v - r) (v + r) = 0 := by
      unfold badMass
      refine Finset.sum_eq_zero fun γ hγ => ?_
      obtain ⟨hγE, h1, h2⟩ := Finset.mem_filter.mp hγ
      have hsep := hl_good_separation hτ hgood hγE
      have hm1 : (1 : ℝ) ≤ (m γ : ℝ) := by exact_mod_cast hm γ hγE
      have hge : 1 / (2 * τ) ≤ |u - γ| :=
        le_trans (div_le_div_of_nonneg_right hm1 (by positivity)) hsep
      have hvγ : |v - γ| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
      have htri : |u - γ| ≤ |v - u| + |v - γ| := by
        calc |u - γ| = |(u - v) + (v - γ)| := by ring_nf
          _ ≤ |u - v| + |v - γ| := abs_add_le _ _
          _ = |v - u| + |v - γ| := by rw [abs_sub_comm]
      have hsum : (1 / (4 * τ) : ℝ) + 1 / (4 * τ) = 1 / (2 * τ) := by field_simp [hτ.ne']; ring
      linarith
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos (by norm_num : (0 : ℝ) < 2) hτ)) hr0]
  · push Not at hr_small
    have hsub : badMass E m (v - r) (v + r) ≤ badMass E m (u - 2 * r) (u + 2 * r) :=
      badMass_mono (by linarith [(abs_le.mp hclose).1]) (by linarith [(abs_le.mp hclose).2])
    have hnot : ¬ (2 * τ * (2 * r) < badMass E m (u - 2 * r) (u + 2 * r)) :=
      fun h => hgood ⟨2 * r, by linarith, h⟩
    linarith

private lemma volume_biUnion_Icc_le_sum (M : List (ℝ × ℝ)) (hvalid : ∀ y ∈ M, y.1 ≤ y.2) :
    MeasureTheory.volume (⋃ y ∈ M, Set.Icc y.1 y.2) ≤
      ENNReal.ofReal ((M.map (fun x => x.2 - x.1)).sum) := by
  induction M with
  | nil => simp
  | cons a rest ih =>
    have ha : a.1 ≤ a.2 := hvalid a (by simp)
    have hrest : ∀ y ∈ rest, y.1 ≤ y.2 := fun y hy => hvalid y (List.mem_cons_of_mem _ hy)
    have hsum_nn : 0 ≤ (rest.map (fun x => x.2 - x.1)).sum :=
      List.sum_nonneg fun z hz => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        linarith [hrest y hy]
    have hunion : (⋃ y ∈ a :: rest, Set.Icc y.1 y.2) = Set.Icc a.1 a.2 ∪ ⋃ y ∈ rest, Set.Icc y.1 y.2 := by
      ext u; simp
    rw [hunion, List.map_cons, List.sum_cons, ENNReal.ofReal_add (sub_nonneg.mpr ha) hsum_nn]
    refine le_trans (MeasureTheory.measure_union_le _ _) ?_
    refine add_le_add ?_ (ih hrest)
    rw [Real.volume_Icc]

/-- **Vitali Disjoint Box Excision Around Arbitrary `E` (`companion-result` Thm. 1(1)):**
For any finite bad zero set `E : Finset ℝ` with multiplicities `m : ℝ → ℕ` (`∀ γ ∈ E, 1 ≤ m γ`),
threshold `τ > 0`, and merge gap `gap ≥ 0`:
there exists a sorted, strictly `gap`-separated list `comps : List (ℝ × ℝ)` of excised closed
intervals `[u_j⁻, u_j⁺]` (`comps.Pairwise (fun a b => a.2 + gap < b.1)`) such that:
1. Every `u` with `hlExceeds E m τ u` is covered by `⋃ I ∈ comps, Set.Icc I.1 I.2`;
2. Disjoint component count `comps.length ≤ E.card`;
3. Total excised length `(comps.map (fun I => I.2 - I.1)).sum ≤ 3 * totalBadMass E m / τ + gap * E.card`;
4. Lebesgue measure bound `volume (⋃ I ∈ comps, Set.Icc I.1 I.2) ≤ ofReal (3 * totalBadMass E m / τ + gap * E.card)`. -/
theorem hl_vitali_disjoint_excision (E : Finset ℝ) (m : ℝ → ℕ)
    (hm : ∀ γ ∈ E, 1 ≤ m γ) {τ gap : ℝ} (hτ : 0 < τ) (hgap : 0 ≤ gap) :
    ∃ comps : List (ℝ × ℝ),
      (∀ I ∈ comps, I.1 ≤ I.2) ∧
      comps.Pairwise (fun a b => a.2 + gap < b.1) ∧
      (∀ u : ℝ, hlExceeds E m τ u → ∃ I ∈ comps, u ∈ Set.Icc I.1 I.2) ∧
      comps.length ≤ E.card ∧
      (comps.map (fun I => I.2 - I.1)).sum ≤ 3 * totalBadMass E m / τ + gap * (E.card : ℝ) ∧
      MeasureTheory.volume (⋃ I ∈ comps, Set.Icc I.1 I.2) ≤
        ENNReal.ofReal (3 * totalBadMass E m / τ + gap * (E.card : ℝ)) := by
  let mkBall : Finset ℝ → ℝ × ℝ := fun A =>
    if hA : A.Nonempty then
      ((A.min' hA + A.max' hA) / 2, (∑ γ ∈ A, (m γ : ℝ)) / (2 * τ))
    else (0, 0)
  let goodSubsets : Finset (Finset ℝ) :=
    E.powerset.filter fun A =>
      ∃ hA : A.Nonempty, A.max' hA - A.min' hA < (∑ γ ∈ A, (m γ : ℝ)) / τ
  let S : Finset (ℝ × ℝ) := goodSubsets.image mkBall
  have hS_pos : ∀ p ∈ S, 0 < p.2 := by
    intro p hp
    obtain ⟨A, hA_mem, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hA_sub, hA_ne, _⟩ := Finset.mem_filter.mp hA_mem
    have hA_E : A ⊆ E := Finset.mem_powerset.mp hA_sub
    have ⟨γ₀, hγ₀⟩ := hA_ne
    have hsum_pos : 0 < ∑ γ ∈ A, (m γ : ℝ) := by
      have h1 : (1 : ℝ) ≤ (m γ₀ : ℝ) := by exact_mod_cast hm γ₀ (hA_E hγ₀)
      have h2 := Finset.single_le_sum (f := fun x => (m x : ℝ)) (fun _ _ => Nat.cast_nonneg _) hγ₀
      linarith
    have hball : (mkBall A).2 = (∑ γ ∈ A, (m γ : ℝ)) / (2 * τ) := by simp [mkBall, hA_ne]
    rw [hball]; positivity
  have hS_mass : ∀ p ∈ S,
      (∃ γ ∈ E, γ ∈ closedBall1D p) ∧ 2 * τ * p.2 ≤ badMass E m (p.1 - p.2) (p.1 + p.2) := by
    intro p hp
    obtain ⟨A, hA_mem, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hA_sub, hA_ne, hdiam⟩ := Finset.mem_filter.mp hA_mem
    have hA_E : A ⊆ E := Finset.mem_powerset.mp hA_sub
    have hA_in : ∀ γ ∈ A, γ ∈ closedBall1D (mkBall A) := by
      intro γ hγ
      have h1 : (mkBall A).1 = (A.min' hA_ne + A.max' hA_ne) / 2 := by simp [mkBall, hA_ne]
      have h2 : (mkBall A).2 = (∑ x ∈ A, (m x : ℝ)) / (2 * τ) := by simp [mkBall, hA_ne]
      have hhalf : (∑ x ∈ A, (m x : ℝ)) / τ = 2 * ((∑ x ∈ A, (m x : ℝ)) / (2 * τ)) := by
        field_simp [hτ.ne']
      have hmin : A.min' hA_ne ≤ γ := Finset.min'_le A γ hγ
      have hmax : γ ≤ A.max' hA_ne := Finset.le_max' A γ hγ
      show (mkBall A).1 - (mkBall A).2 ≤ γ ∧ γ ≤ (mkBall A).1 + (mkBall A).2
      rw [h1, h2]
      constructor <;> linarith
    have ⟨γ₀, hγ₀⟩ := hA_ne
    refine ⟨⟨γ₀, hA_E hγ₀, hA_in γ₀ hγ₀⟩, ?_⟩
    have hsub : A ⊆ E.filter (fun γ => (mkBall A).1 - (mkBall A).2 ≤ γ ∧
        γ ≤ (mkBall A).1 + (mkBall A).2) :=
      fun γ hγ => Finset.mem_filter.mpr ⟨hA_E hγ, hA_in γ hγ⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun γ => (m γ : ℝ)) hsub (fun _ _ _ => Nat.cast_nonneg _)
    have heq : 2 * τ * (mkBall A).2 = ∑ γ ∈ A, (m γ : ℝ) := by
      have h2 : (mkBall A).2 = (∑ x ∈ A, (m x : ℝ)) / (2 * τ) := by simp [mkBall, hA_ne]
      rw [h2]; field_simp [hτ.ne']
    rw [heq]; exact hle
  obtain ⟨V, hV_sub, hV_disj, hV_cov⟩ := vitali_1d_finite_covering S hS_pos
  have hV_card : V.card ≤ E.card := by
    let pick : (ℝ × ℝ) → ℝ := fun p =>
      if h : ∃ γ ∈ E, γ ∈ closedBall1D p then Classical.choose h else 0
    have hpick_mem : ∀ p ∈ V, pick p ∈ E ∧ pick p ∈ closedBall1D p := by
      intro p hp
      have hex := (hS_mass p (hV_sub hp)).1
      simp only [pick, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hpick_inj : Set.InjOn pick (V : Set (ℝ × ℝ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      by_contra hne
      have hd := hV_disj hp₁ hp₂ hne
      exact Set.disjoint_left.mp hd (hpick_mem p₁ hp₁).2 (heq ▸ (hpick_mem p₂ hp₂).2)
    exact Finset.card_le_card_of_injOn pick (fun p hp => (hpick_mem p hp).1) hpick_inj
  have hV_sum : ∑ p ∈ V, 6 * p.2 ≤ 3 * totalBadMass E m / τ := by
    have hdisj_filter : (V : Set (ℝ × ℝ)).PairwiseDisjoint
        (fun p => E.filter (fun γ => p.1 - p.2 ≤ γ ∧ γ ≤ p.1 + p.2)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro γ hγ₁ hγ₂
      exact Set.disjoint_left.mp (hV_disj hp₁ hp₂ hne)
        (Finset.mem_filter.mp hγ₁).2 (Finset.mem_filter.mp hγ₂).2
    have hsum_bad : ∑ p ∈ V, badMass E m (p.1 - p.2) (p.1 + p.2) ≤ totalBadMass E m := by
      unfold badMass totalBadMass
      rw [← Finset.sum_biUnion hdisj_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
      intro γ hγ
      obtain ⟨p, _, hpγ⟩ := Finset.mem_biUnion.mp hγ
      exact (Finset.mem_filter.mp hpγ).1
    have hsum_2τ : 2 * τ * ∑ p ∈ V, p.2 ≤ totalBadMass E m := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun p hp => (hS_mass p (hV_sub hp)).2).trans hsum_bad
    have hrew : ∑ p ∈ V, 6 * p.2 = 3 * (2 * τ * ∑ p ∈ V, p.2) / τ := by
      rw [← Finset.mul_sum]; field_simp [hτ.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hτ.le
  let L : List (ℝ × ℝ) := V.toList.map (fun p => (p.1 - 3 * p.2, p.1 + 3 * p.2))
  have hL_valid : ∀ x ∈ L, x.1 ≤ x.2 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hpos := hS_pos p (hV_sub (Finset.mem_toList.mp hp))
    linarith
  have hL_len : L.length = V.card := by simp [L]
  have hL_sum : (L.map (fun x => x.2 - x.1)).sum = ∑ p ∈ V, 6 * p.2 := by
    have hmap : L.map (fun x => x.2 - x.1) = V.toList.map (fun p => 6 * p.2) := by
      simp only [L, List.map_map]; congr 1; funext p; simp; ring
    rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  obtain ⟨hM_valid, hM_pair, hM_cov, hM_len, hM_sum⟩ := sortAndMergeIntervals_spec hgap L hL_valid
  refine ⟨sortAndMergeIntervals gap L, hM_valid, hM_pair, ?_, ?_, ?_, ?_⟩
  · intro u ⟨r, hr0, hmass⟩
    let A : Finset ℝ := E.filter (fun γ => u - r ≤ γ ∧ γ ≤ u + r)
    have hA_ne : A.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : badMass E m (u - r) (u + r) = 0 := by
        change ∑ γ ∈ A, (m γ : ℝ) = 0; simp [hne]
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hτ) hr0]
    have hA_min : u - r ≤ A.min' hA_ne := (Finset.mem_filter.mp (Finset.min'_mem A hA_ne)).2.1
    have hA_max : A.max' hA_ne ≤ u + r := (Finset.mem_filter.mp (Finset.max'_mem A hA_ne)).2.2
    have hdiam : A.max' hA_ne - A.min' hA_ne < (∑ γ ∈ A, (m γ : ℝ)) / τ := by
      have h1 : 2 * r < (∑ γ ∈ A, (m γ : ℝ)) / τ := by
        rw [lt_div_iff₀ hτ]; unfold badMass at hmass; linarith
      linarith
    have hA_good : A ∈ goodSubsets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hA_ne, hdiam⟩
    have hp_S : mkBall A ∈ S := Finset.mem_image.mpr ⟨A, hA_good, rfl⟩
    have hu_in_ball : u ∈ closedBall1D (mkBall A) := by
      have h1 : (mkBall A).1 = (A.min' hA_ne + A.max' hA_ne) / 2 := by simp [mkBall, hA_ne]
      have h2 : (mkBall A).2 = (∑ x ∈ A, (m x : ℝ)) / (2 * τ) := by simp [mkBall, hA_ne]
      have hmin_le_max : A.min' hA_ne ≤ A.max' hA_ne := Finset.min'_le A _ (Finset.max'_mem A hA_ne)
      have hr_lt : r < (∑ γ ∈ A, (m γ : ℝ)) / (2 * τ) := by
        rw [lt_div_iff₀ (by positivity)]; unfold badMass at hmass; linarith
      show (mkBall A).1 - (mkBall A).2 ≤ u ∧ u ≤ (mkBall A).1 + (mkBall A).2
      rw [h1, h2]
      constructor <;> linarith
    obtain ⟨q, hqV, hqsub⟩ := hV_cov (mkBall A) hp_S
    have hu_dil : u ∈ Set.Icc (q.1 - 3 * q.2) (q.1 + 3 * q.2) := hqsub hu_in_ball
    have hqL : (q.1 - 3 * q.2, q.1 + 3 * q.2) ∈ L :=
      List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqV, rfl⟩
    exact hM_cov _ hqL u hu_dil
  · exact hM_len.trans (hL_len.le.trans hV_card)
  · rw [hL_sum, hL_len] at hM_sum
    have hgap_le : gap * (V.card : ℝ) ≤ gap * (E.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hV_card) hgap
    linarith
  · refine (volume_biUnion_Icc_le_sum _ hM_valid).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [hL_sum, hL_len] at hM_sum
    have hgap_le : gap * (V.card : ℝ) ≤ gap * (E.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hV_card) hgap
    linarith

/-- **Surviving Bulk Excision Budget on `[T, 2 T]` (`companion-result` Thm. 1(1)):**
When `totalBadMass E m ≤ η_e * (T * L_T T / (2π))` (`T > 2π`, `lam > 0`), the excised Vitali cover
of `hlBadSet E m T lam` (at `gap = 0`) has total length `≤ (3 * η_e / lam) * T`, matching
`F151ZeroHardGapAH.vitali_excision_measure_bound`. -/
theorem hl_vitali_excision_T_budget (E : Finset ℝ) (m : ℝ → ℕ)
    (hm : ∀ γ ∈ E, 1 ≤ m γ) {T lam η_e : ℝ}
    (hT : 2 * Real.pi < T) (hlam : 0 < lam)
    (hE_bd : totalBadMass E m ≤ η_e * (T * L_T T / (2 * Real.pi))) :
    ∃ comps : List (ℝ × ℝ),
      (∀ I ∈ comps, I.1 ≤ I.2) ∧
      comps.Pairwise (fun a b => a.2 < b.1) ∧
      (∀ u ∈ hlBadSet E m T lam, ∃ I ∈ comps, u ∈ Set.Icc I.1 I.2) ∧
      comps.length ≤ E.card ∧
      (comps.map (fun I => I.2 - I.1)).sum ≤ (3 * η_e / lam) * T ∧
      MeasureTheory.volume (hlBadSet E m T lam) ≤ ENNReal.ofReal ((3 * η_e / lam) * T) := by
  have hLT : 0 < L_T T := L_T_pos hT
  have hτ : 0 < lam * L_T T / (2 * Real.pi) := by positivity
  obtain ⟨comps, hvalid, hpair, hcov, hlen, hsum, hvol⟩ :=
    hl_vitali_disjoint_excision E m hm hτ (gap := 0) le_rfl
  have hbd : 3 * totalBadMass E m / (lam * L_T T / (2 * Real.pi)) ≤ (3 * η_e / lam) * T := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_bd (by norm_num : (0 : ℝ) ≤ 3)) hτ.le
    have h2 : 3 * (η_e * (T * L_T T / (2 * Real.pi))) / (lam * L_T T / (2 * Real.pi)) =
        (3 * η_e / lam) * T := by
      field_simp [hlam.ne', hLT.ne', Real.pi_pos.ne']
    linarith
  have hsub : hlBadSet E m T lam ⊆ ⋃ I ∈ comps, Set.Icc I.1 I.2 := fun u hu => by
    obtain ⟨I, hI, huI⟩ := hcov u hu
    exact Set.mem_iUnion₂.mpr ⟨I, hI, huI⟩
  refine ⟨comps, hvalid, by simpa only [add_zero] using hpair, hcov, hlen, by linarith, ?_⟩
  exact (MeasureTheory.measure_mono hsub).trans
    (hvol.trans (ENNReal.ofReal_le_ofReal (by linarith)))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: 1D Vitali excision on a single bad zero at `γ = 100` with `m = 2`, `τ = 1`,
`gap = 0` produces `≤ 1` component of total length `≤ 6` and connects to `F151ZeroHardGapAH`. -/
example :
    (∃ comps : List (ℝ × ℝ),
      (∀ I ∈ comps, I.1 ≤ I.2) ∧
      comps.Pairwise (fun a b => a.2 < b.1) ∧
      (∀ u : ℝ, hlExceeds ({100} : Finset ℝ) (fun _ => 2) 1 u → ∃ I ∈ comps, u ∈ Set.Icc I.1 I.2) ∧
      comps.length ≤ 1 ∧
      (comps.map (fun I => I.2 - I.1)).sum ≤ 6 ∧
      MeasureTheory.volume (⋃ I ∈ comps, Set.Icc I.1 I.2) ≤ ENNReal.ofReal 6) ∧
    (0 ≤ (3 * (1 / 10 : ℝ) / (1 / 2 : ℝ)) * 1000) := by
  refine ⟨?_, (MultiscaleBulk.BoxExcision.vitali_excision_measure_bound (1 / 10) (1 / 2) 1000 5 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1⟩
  obtain ⟨comps, h1, h2, h3, h4, h5, h6⟩ :=
    hl_vitali_disjoint_excision ({100} : Finset ℝ) (fun _ => 2) (fun _ _ => by norm_num)
      (τ := 1) (gap := 0) one_pos le_rfl
  have hbm : totalBadMass ({100} : Finset ℝ) (fun _ => 2) = 2 := by simp [totalBadMass]
  refine ⟨comps, h1, by simpa only [add_zero] using h2, h3, by simpa using h4, ?_, ?_⟩
  · rw [hbm] at h5; linarith
  · rw [hbm] at h6; exact h6.trans (ENNReal.ofReal_le_ofReal (by norm_num))

end BallotBessel.ShellBase
