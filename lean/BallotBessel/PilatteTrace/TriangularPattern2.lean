/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteTrace.TriangularUnpredictable
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pilatte §12.2 (Part 2): Pattern (2) Triangular Systems (Unified Lemmas 12.16 & 12.17)

This module formalizes Pilatte (`arXiv:2310.19357`) Lemmas 12.16 and 12.17 in one unified theorem
(`pilatte_lemma_12_16_unified`) covering all four relative orientations of `x` (increasing) and
`y` (increasing or decreasing, left or right of `x`), plus the named specializations
`pilatte_lemma_12_16` and `pilatte_lemma_12_17`.

Each resulting constraint on `concatNeg d = d ++ (-d)` uses at most `2` discrete intervals
(`SatisfiesTriangularSystemWith P (concatNeg d) 2 (s / 4) (R * H_max)`), ensuring that subsequent
lifting through `lift_concatNeg_along` / `subIdx3` (`× 4`) stays within `8 ≤ 10` intervals for `pilatte_lemma_11_6`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open scoped BigOperators
open Finset BallotBessel.PilatteWalks

noncomputable section

/-! ### 1. Unified 4-Orientation Constraint Identity -/

private lemma abs_sum_subset_le {R : ℕ} {d : Fin R → ℤ} {H_max : ℕ}
    (hHmax : ∀ i : Fin R, (d i).natAbs ≤ H_max) (A : Finset (Fin R)) :
    -((R * H_max : ℕ) : ℤ) ≤ ∑ k ∈ A, d k ∧ ∑ k ∈ A, d k ≤ ((R * H_max : ℕ) : ℤ) := by
  have habs : |∑ k ∈ A, d k| ≤ ((R * H_max : ℕ) : ℤ) := by
    calc |∑ k ∈ A, d k|
        ≤ ∑ k ∈ A, |d k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ A, (H_max : ℤ) := Finset.sum_le_sum fun k _ => by
            rw [← Int.natCast_natAbs]; exact_mod_cast hHmax k
      _ = (A.card : ℤ) * (H_max : ℤ) := by simp
      _ ≤ (R : ℤ) * (H_max : ℤ) := by
            have hle : A.card ≤ R := le_trans (Finset.card_le_univ A) (by simp)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
      _ = ((R * H_max : ℕ) : ℤ) := by push_cast; ring
  exact abs_le.mp habs

private lemma sum_Ico_add_Ico {R : ℕ} (d : Fin R → ℤ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin R => a ≤ k.1 ∧ k.1 < b), d k) +
    (∑ k ∈ Finset.univ.filter (fun k : Fin R => b ≤ k.1 ∧ k.1 < c), d k) =
    ∑ k ∈ Finset.univ.filter (fun k : Fin R => a ≤ k.1 ∧ k.1 < c), d k := by
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
  congr 1; ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma sum_Ico_eq_single_add {R : ℕ} (d : Fin R → ℤ) (a : Fin R) {b : ℕ} (hab : a.1 < b) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin R => a.1 ≤ k.1 ∧ k.1 < b), d k =
      d a + ∑ k ∈ Finset.univ.filter (fun k : Fin R => a.1 < k.1 ∧ k.1 < b), d k := by
  have hsp : (Finset.univ.filter fun k : Fin R => a.1 ≤ k.1 ∧ k.1 < b) =
      insert a (Finset.univ.filter fun k : Fin R => a.1 < k.1 ∧ k.1 < b) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hsp, Finset.sum_insert (by simp)]

private lemma pattern2_constraints {J' R m : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {H_max : ℕ} {L : ℕ} {S Lset : Finset (Fin R × Fin J')}
    {d : Fin R → ℤ} (hHmax : ∀ i : Fin R, (d i).natAbs ≤ H_max) (hd : InRedRSL P L S Lset d)
    {j : Fin J'} {x y : Fin (m + 1) → Fin R}
    (hx : StrictMono x) (hy : StrictMono y ∨ StrictAnti y)
    (hdisj : (∀ a b, x a < y b) ∨ (∀ a b, y b < x a))
    (hmatch : ∀ i, dPrime P (d (x i)) j = dPrime P (d (y i)) j)
    (hSL : ∀ (k : Fin R) (j' : Fin J'),
      (x 0 ≤ k ∧ k ≤ x (Fin.last m) ∨ min (y 0) (y (Fin.last m)) ≤ k ∧ k ≤ max (y 0) (y (Fin.last m))) →
      (k, j') ∈ S ∨ (k, j') ∈ Lset) :
    ∃ (κ : ℤ) (σx σy : Bool),
      -((R * H_max : ℕ) : ℤ) ≤ κ ∧ κ ≤ ((R * H_max : ℕ) : ℤ) ∧
      ∀ k : Fin (m + 1),
        ConstraintHolds P (concatNeg d)
          (signedInterval (R := R) σx (x 0).1 (x k).1 ∪
           signedInterval (R := R) σy ((min (y 0) (y k)).1 + 1) (max (y 0) (y k)).1)
          ⟨(x k).1, by have := (x k).2; omega⟩ j κ := by
  have hL_xy : ∀ k : Fin (m + 1), (x k, j) ∈ Lset ∧ (y k, j) ∈ Lset := by
    intro k
    have hne : x k ≠ y k := hdisj.elim (fun h => (h k k).ne) (fun h => (h k k).ne')
    have hx_in : (x k, j) ∈ S ∨ (x k, j) ∈ Lset :=
      hSL (x k) j (Or.inl ⟨hx.monotone (Fin.zero_le k), hx.monotone (Fin.le_last k)⟩)
    have hy_in : (y k, j) ∈ S ∨ (y k, j) ∈ Lset := by
      refine hSL (y k) j (Or.inr ?_)
      rcases hy with hm | ha
      · rw [min_eq_left (hm.monotone (Fin.zero_le _)), max_eq_right (hm.monotone (Fin.zero_le _))]
        exact ⟨hm.monotone (Fin.zero_le k), hm.monotone (Fin.le_last k)⟩
      · rw [min_eq_right (ha.antitone (Fin.zero_le _)), max_eq_left (ha.antitone (Fin.zero_le _))]
        exact ⟨ha.antitone (Fin.le_last k), ha.antitone (Fin.zero_le k)⟩
    refine ⟨hx_in.resolve_left fun hS => hne (congrArg Prod.fst (hd.2.2.2.2.1 (x k, j) hS (y k, j) (hmatch k).symm)).symm,
      hy_in.resolve_left fun hS => hne (congrArg Prod.fst (hd.2.2.2.2.1 (y k, j) hS (x k, j) (hmatch k)))⟩
  have hmod_eq : ∀ k : Fin (m + 1),
      dPrime P (concatNeg d ⟨(x k).1, by have := (x k).2; omega⟩) j = dPrime P (d (x k)) j := fun k => by
    unfold concatNeg; rw [dite_eq_left (x k).2]
  have hdx_dvd : ∀ k : Fin (m + 1), ((dPrime P (d (x k)) j : ℕ) : ℤ) ∣ d (x k) := fun k =>
    Int.ofNat_dvd_left.mpr (prime_dvd_natAbs_unique hP (hd.1 (x k)) j).2.1
  have hdy_dvd : ∀ k : Fin (m + 1), ((dPrime P (d (x k)) j : ℕ) : ℤ) ∣ d (y k) := fun k => by
    rw [hmatch k]; exact Int.ofNat_dvd_left.mpr (prime_dvd_natAbs_unique hP (hd.1 (y k)) j).2.1
  have hdisj_int : ∀ (σx σy : Bool) (k : Fin (m + 1)),
      Disjoint (signedInterval (R := R) σx (x 0).1 (x k).1)
        (signedInterval (R := R) σy ((min (y 0) (y k)).1 + 1) (max (y 0) (y k)).1) := by
    intro σx σy k
    refine signedInterval_disjoint σx σy (x k).2.le (max (y 0) (y k)).2.le ?_
    rcases hdisj with hxy | hyx
    · left; have : (x k).1 < (min (y 0) (y k)).1 := lt_min (hxy k 0) (hxy k k); omega
    · right; have : (max (y 0) (y k)).1 < (x 0).1 := max_lt (hyx 0 0) (hyx 0 k); omega
  rcases hdisj with hxy | hyx
  · rcases hy with hym | hya
    · -- Case 1: `x < y`, `StrictMono y`
      let κ := ∑ u ∈ Finset.univ.filter (fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 ≤ (y 0).1), d u
      refine ⟨κ, false, true, (abs_sum_subset_le hHmax _).1, (abs_sum_subset_le hHmax _).2, fun k => ?_⟩
      unfold ConstraintHolds; rw [hmod_eq, Finset.sum_union (hdisj_int false true k),
        sum_signedInterval d false (x k).2.le, sum_signedInterval d true (max (y 0) (y k)).2.le]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul]
      rw [min_eq_left (hym.monotone (Fin.zero_le k)), max_eq_right (hym.monotone (Fin.zero_le k))]
      have hlit := hd.2.2.2.2.2 (x k) (y k) j (hL_xy k).1 (hL_xy k).2 (hxy k k) (hmatch k)
      have hκ_eq : κ = ∑ u ∈ Finset.univ.filter (fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 < (y 0).1 + 1), d u := rfl
      have h1 := sum_Ico_add_Ico d (show (x 0).1 ≤ (x k).1 from hx.monotone (Fin.zero_le k))
        (show (x k).1 ≤ (y 0).1 + 1 by have : (x k).1 < (y 0).1 := hxy k 0; omega)
      have h2 := sum_Ico_add_Ico d (show (x k).1 ≤ (y 0).1 + 1 by have : (x k).1 < (y 0).1 := hxy k 0; omega)
        (show (y 0).1 + 1 ≤ (y k).1 + 1 by have : (y 0).1 ≤ (y k).1 := hym.monotone (Fin.zero_le k); omega)
      by_cases hk0 : k = 0
      · subst hk0
        have hemp1 : (Finset.univ.filter fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 < (x 0).1) = ∅ := by
          ext u; simp
        have hemp2 : (Finset.univ.filter fun u : Fin R => (y 0).1 + 1 ≤ u.1 ∧ u.1 < (y 0).1) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
        rw [hemp1, hemp2, Finset.sum_empty, neg_zero, add_zero, zero_add]
        have hsp : κ = d (x 0) + d (y 0) + ∑ u ∈ Finset.univ.filter (fun u : Fin R => (x 0).1 < u.1 ∧ u.1 < (y 0).1), d u := by
          have hset : (Finset.univ.filter fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 ≤ (y 0).1) =
              insert (x 0) (insert (y 0) (Finset.univ.filter fun u : Fin R => (x 0).1 < u.1 ∧ u.1 < (y 0).1)) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            have : (x 0).1 < (y 0).1 := hxy 0 0; omega
          dsimp only [κ]; rw [hset, Finset.sum_insert (by simp [(hxy 0 0).ne]),
            Finset.sum_insert (by simp)]; ring
        rw [hsp]; exact dvd_add (dvd_add (hdx_dvd 0) (hdy_dvd 0)) hlit
      · have hy0lt : (y 0).1 < (y k).1 := hym (Fin.pos_of_ne_zero hk0)
        have h3 := sum_Ico_add_Ico d (show (x k).1 ≤ (y 0).1 + 1 by have : (x k).1 < (y 0).1 := hxy k 0; omega)
          (show (y 0).1 + 1 ≤ (y k).1 by omega)
        have h4 := sum_Ico_eq_single_add d (x k) (hxy k k)
        have hEq : -(∑ u ∈ Finset.univ.filter (fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 < (x k).1), d u) +
            (∑ u ∈ Finset.univ.filter (fun u : Fin R => (y 0).1 + 1 ≤ u.1 ∧ u.1 < (y k).1), d u) + κ =
            d (x k) + ∑ u ∈ Finset.univ.filter (fun u : Fin R => (x k).1 < u.1 ∧ u.1 < (y k).1), d u := by
          rw [hκ_eq, ← h1, ← h4, ← h3]; ring
        rw [hEq]; exact dvd_add (hdx_dvd k) hlit
    · -- Case 2: `x < y`, `StrictAnti y`
      let κ := ∑ u ∈ Finset.univ.filter (fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 < (y 0).1), d u
      refine ⟨κ, false, false, (abs_sum_subset_le hHmax _).1, (abs_sum_subset_le hHmax _).2, fun k => ?_⟩
      unfold ConstraintHolds; rw [hmod_eq, Finset.sum_union (hdisj_int false false k),
        sum_signedInterval d false (x k).2.le, sum_signedInterval d false (max (y 0) (y k)).2.le]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      rw [min_eq_right (hya.antitone (Fin.zero_le k)), max_eq_left (hya.antitone (Fin.zero_le k))]
      have hlit := hd.2.2.2.2.2 (x k) (y k) j (hL_xy k).1 (hL_xy k).2 (hxy k k) (hmatch k)
      have h1 := sum_Ico_add_Ico d (show (x 0).1 ≤ (x k).1 from hx.monotone (Fin.zero_le k))
        (show (x k).1 ≤ (y 0).1 by exact (hxy k 0).le)
      by_cases hk0 : k = 0
      · subst hk0
        have hemp1 : (Finset.univ.filter fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 < (x 0).1) = ∅ := by ext u; simp
        have hemp2 : (Finset.univ.filter fun u : Fin R => (y 0).1 + 1 ≤ u.1 ∧ u.1 < (y 0).1) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
        rw [hemp1, hemp2, Finset.sum_empty, neg_zero, add_zero, zero_add]
        dsimp only [κ]; rw [sum_Ico_eq_single_add d (x 0) (hxy 0 0)]
        exact dvd_add (hdx_dvd 0) hlit
      · have hyklt : (y k).1 < (y 0).1 := hya (Fin.pos_of_ne_zero hk0)
        have h2 := sum_Ico_add_Ico d (show (x k).1 ≤ (y k).1 from (hxy k k).le) hyklt.le
        have h3 := sum_Ico_eq_single_add d (x k) (hxy k k)
        have h4 := sum_Ico_eq_single_add d (y k) hyklt
        have hEq : -(∑ u ∈ Finset.univ.filter (fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 < (x k).1), d u) +
            -(∑ u ∈ Finset.univ.filter (fun u : Fin R => (y k).1 + 1 ≤ u.1 ∧ u.1 < (y 0).1), d u) + κ =
            d (x k) + d (y k) + ∑ u ∈ Finset.univ.filter (fun u : Fin R => (x k).1 < u.1 ∧ u.1 < (y k).1), d u := by
          have hlt_eq : (Finset.univ.filter fun u : Fin R => (y k).1 + 1 ≤ u.1 ∧ u.1 < (y 0).1) =
              Finset.univ.filter fun u : Fin R => (y k).1 < u.1 ∧ u.1 < (y 0).1 := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hlt_eq]
          have hκ_eq : κ = ∑ u ∈ Finset.univ.filter (fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 < (y 0).1), d u := rfl
          linarith
        rw [hEq]; exact dvd_add (dvd_add (hdx_dvd k) (hdy_dvd k)) hlit
  · rcases hy with hym | hya
    · -- Case 3: `y < x`, `StrictMono y`
      let κ := ∑ u ∈ Finset.univ.filter (fun u : Fin R => (y 0).1 < u.1 ∧ u.1 < (x 0).1), d u
      refine ⟨κ, true, false, (abs_sum_subset_le hHmax _).1, (abs_sum_subset_le hHmax _).2, fun k => ?_⟩
      unfold ConstraintHolds; rw [hmod_eq, Finset.sum_union (hdisj_int true false k),
        sum_signedInterval d true (x k).2.le, sum_signedInterval d false (max (y 0) (y k)).2.le]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
      rw [min_eq_left (hym.monotone (Fin.zero_le k)), max_eq_right (hym.monotone (Fin.zero_le k))]
      have hlit : ((dPrime P (d (x k)) j : ℕ) : ℤ) ∣
          ∑ u ∈ Finset.univ.filter (fun u : Fin R => (y k).1 < u.1 ∧ u.1 < (x k).1), d u := by
        rw [hmatch k]; exact hd.2.2.2.2.2 (y k) (x k) j (hL_xy k).2 (hL_xy k).1 (hyx k k) (hmatch k).symm
      by_cases hk0 : k = 0
      · subst hk0
        have hemp1 : (Finset.univ.filter fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 < (x 0).1) = ∅ := by ext u; simp
        have hemp2 : (Finset.univ.filter fun u : Fin R => (y 0).1 + 1 ≤ u.1 ∧ u.1 < (y 0).1) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
        rw [hemp1, hemp2, Finset.sum_empty, neg_zero, add_zero, zero_add]
        exact hlit
      · have hy0lt : (y 0).1 < (y k).1 := hym (Fin.pos_of_ne_zero hk0)
        have hκ_eq : κ = ∑ u ∈ Finset.univ.filter (fun u : Fin R => (y 0).1 + 1 ≤ u.1 ∧ u.1 < (x 0).1), d u := rfl
        have h1 := sum_Ico_add_Ico d (show (y 0).1 + 1 ≤ (y k).1 by omega) (show (y k).1 ≤ (x 0).1 from (hyx 0 k).le)
        have h2 := sum_Ico_eq_single_add d (y k) (hyx 0 k)
        have h3 := sum_Ico_add_Ico d (show (y k).1 + 1 ≤ (x 0).1 by have : (y k).1 < (x 0).1 := hyx 0 k; omega)
          (show (x 0).1 ≤ (x k).1 from hx.monotone (Fin.zero_le k))
        have hlt_eq1 : (Finset.univ.filter fun u : Fin R => (y k).1 + 1 ≤ u.1 ∧ u.1 < (x 0).1) =
            Finset.univ.filter fun u : Fin R => (y k).1 < u.1 ∧ u.1 < (x 0).1 := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hlt_eq2 : (Finset.univ.filter fun u : Fin R => (y k).1 + 1 ≤ u.1 ∧ u.1 < (x k).1) =
            Finset.univ.filter fun u : Fin R => (y k).1 < u.1 ∧ u.1 < (x k).1 := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hEq : (∑ u ∈ Finset.univ.filter (fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 < (x k).1), d u) +
            -(∑ u ∈ Finset.univ.filter (fun u : Fin R => (y 0).1 + 1 ≤ u.1 ∧ u.1 < (y k).1), d u) + κ =
            d (y k) + ∑ u ∈ Finset.univ.filter (fun u : Fin R => (y k).1 < u.1 ∧ u.1 < (x k).1), d u := by
          rw [hκ_eq, ← h1, h2, ← hlt_eq2, ← h3, hlt_eq1]; ring
        rw [hEq]; exact dvd_add (hdy_dvd k) hlit
    · -- Case 4: `y < x`, `StrictAnti y`
      let κ := ∑ u ∈ Finset.univ.filter (fun u : Fin R => (y 0).1 ≤ u.1 ∧ u.1 < (x 0).1), d u
      refine ⟨κ, true, true, (abs_sum_subset_le hHmax _).1, (abs_sum_subset_le hHmax _).2, fun k => ?_⟩
      unfold ConstraintHolds; rw [hmod_eq, Finset.sum_union (hdisj_int true true k),
        sum_signedInterval d true (x k).2.le, sum_signedInterval d true (max (y 0) (y k)).2.le]
      simp only [↓reduceIte, one_mul]
      rw [min_eq_right (hya.antitone (Fin.zero_le k)), max_eq_left (hya.antitone (Fin.zero_le k))]
      have hlit : ((dPrime P (d (x k)) j : ℕ) : ℤ) ∣
          ∑ u ∈ Finset.univ.filter (fun u : Fin R => (y k).1 < u.1 ∧ u.1 < (x k).1), d u := by
        rw [hmatch k]; exact hd.2.2.2.2.2 (y k) (x k) j (hL_xy k).2 (hL_xy k).1 (hyx k k) (hmatch k).symm
      by_cases hk0 : k = 0
      · subst hk0
        have hemp1 : (Finset.univ.filter fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 < (x 0).1) = ∅ := by ext u; simp
        have hemp2 : (Finset.univ.filter fun u : Fin R => (y 0).1 + 1 ≤ u.1 ∧ u.1 < (y 0).1) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
        rw [hemp1, hemp2, Finset.sum_empty, add_zero, zero_add]
        dsimp only [κ]; rw [sum_Ico_eq_single_add d (y 0) (hyx 0 0)]
        exact dvd_add (hdy_dvd 0) hlit
      · have hyklt : (y k).1 < (y 0).1 := hya (Fin.pos_of_ne_zero hk0)
        have h1 := sum_Ico_add_Ico d (show (y k).1 + 1 ≤ (y 0).1 by omega) (show (y 0).1 ≤ (x 0).1 from (hyx 0 0).le)
        have h2 := sum_Ico_add_Ico d (show (y k).1 + 1 ≤ (x 0).1 by have : (y k).1 < (x 0).1 := hyx 0 k; omega)
          (show (x 0).1 ≤ (x k).1 from hx.monotone (Fin.zero_le k))
        have hlt_eq : (Finset.univ.filter fun u : Fin R => (y k).1 + 1 ≤ u.1 ∧ u.1 < (x k).1) =
            Finset.univ.filter fun u : Fin R => (y k).1 < u.1 ∧ u.1 < (x k).1 := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hEq : (∑ u ∈ Finset.univ.filter (fun u : Fin R => (x 0).1 ≤ u.1 ∧ u.1 < (x k).1), d u) +
            (∑ u ∈ Finset.univ.filter (fun u : Fin R => (y k).1 + 1 ≤ u.1 ∧ u.1 < (y 0).1), d u) + κ =
            ∑ u ∈ Finset.univ.filter (fun u : Fin R => (y k).1 < u.1 ∧ u.1 < (x k).1), d u := by
          rw [← hlt_eq, ← h2, ← h1]; show _ = _; ring
        rw [hEq]; exact hlit

/-! ### 3. Unified Pilatte Lemmas 12.16 & 12.17 -/

/-- **Unified Pilatte Lemmas 12.16 & 12.17:** Given `d ∈ Red_{R,S,L}` with `R < H₀`,
`|d_i| ≤ H_max`, Pattern (2) coordinates `x 0 < z 0 < x 1 < ... < x m` and monotone/antitone `y`
disjoint from `x` avoiding unlit indices, if `1 ≤ s`, `20 * s ^ 2 ≤ m`, and `4 * R ≤ s * L`, then
`concatNeg d` satisfies a `2`-interval triangular system of `s / 4` constraints with shift `≤ R * H_max`. -/
theorem pilatte_lemma_12_16_unified {J' R m s : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hRH₀ : (R : ℝ) < H₀)
    {H_max : ℕ} {L : ℕ} {S Lset : Finset (Fin R × Fin J')} {d : Fin R → ℤ}
    (hHmax : ∀ i : Fin R, (d i).natAbs ≤ H_max)
    (hd : InRedRSL P L S Lset d) {j : Fin J'}
    (hs : 1 ≤ s) (hm : 20 * s ^ 2 ≤ m) (hRL : 4 * R ≤ s * L)
    (x : Fin (m + 1) → Fin R) (z : Fin m → Fin R) (y : Fin (m + 1) → Fin R)
    (hxz : ∀ i : Fin m, x i.castSucc < z i ∧ z i < x i.succ)
    (hy : StrictMono y ∨ StrictAnti y)
    (hdisj : (∀ a b, x a < y b) ∨ (∀ a b, y b < x a))
    (hmatch : ∀ i : Fin (m + 1), dPrime P (d (x i)) j = dPrime P (d (y i)) j)
    (hqi_ndvd : ∀ (i : Fin m) (k : Fin R),
      (x 0 ≤ k ∧ k ≤ x i.castSucc ∨ min (y 0) (y i.succ) ≤ k ∧ k ≤ max (y 0) (y i.succ)) →
      ¬ (dPrime P (d (z i)) j ∣ (d k).natAbs))
    (hpi_ndvd : ∀ (i : Fin m) (k : Fin R), x 0 ≤ k → k ≤ z i →
      ¬ (dPrime P (d (x i.succ)) j ∣ (d k).natAbs))
    (hSL : ∀ (k : Fin R) (j' : Fin J'),
      (x 0 ≤ k ∧ k ≤ x (Fin.last m) ∨ min (y 0) (y (Fin.last m)) ≤ k ∧ k ≤ max (y 0) (y (Fin.last m))) →
      (k, j') ∈ S ∨ (k, j') ∈ Lset) :
    SatisfiesTriangularSystemWith P (concatNeg d) 2 (s / 4) (R * H_max) := by
  classical
  have hx_step : ∀ i : Fin m, x i.castSucc < x i.succ := fun i => lt_trans (hxz i).1 (hxz i).2
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr hx_step
  -- Unsuitable indices: `Bad1` (long jump `> L`) and `Bad2` (internal divisibility triple)
  let Bad1 := Finset.univ.filter fun i : Fin m => L < (x i.succ).1 - (x i.castSucc).1
  let Bad2 := Finset.univ.filter fun i : Fin m =>
    ∃ (a b : Fin R) (q : ℕ), x i.castSucc < a ∧ b ≤ x i.succ ∧ IsDivTriple P d a b q
  -- Branch 1: `s ≤ Bad2.card` → apply `pilatte_lemma_12_15`!
  by_cases hB2 : s ≤ Bad2.card
  · let emb := Bad2.orderEmbOfFin rfl
    let idx : Fin s → Fin m := fun t => emb ⟨t.1, lt_of_lt_of_le t.2 hB2⟩
    have hex_t : ∀ t : Fin s, ∃ (a b : Fin R) (q : ℕ),
        x (idx t).castSucc < a ∧ b ≤ x (idx t).succ ∧ IsDivTriple P d a b q :=
      fun t => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Bad2 rfl ⟨t.1, lt_of_lt_of_le t.2 hB2⟩)).2
    choose xa xb pq hxt using hex_t
    have htri1 := pilatte_lemma_12_15 hP hRH₀ hd hRL xa xb pq (fun t => (hxt t).2.2)
      (fun t ht => lt_of_le_of_lt (hxt t).2.1
        (lt_of_le_of_lt (hx_mono.monotone (show (idx t).succ ≤ (idx ⟨t.1 + 1, ht⟩).castSucc by
          have : idx t < idx ⟨t.1 + 1, ht⟩ := emb.strictMono (by show t.1 < t.1 + 1; omega)
          show (idx t).1 + 1 ≤ (idx ⟨t.1 + 1, ht⟩).1; exact this)) (hxt ⟨t.1 + 1, ht⟩).1))
      (fun k j' i0 h1 h2 => hSL k j' (Or.inl ⟨le_trans (hx_mono.monotone (Fin.zero_le _))
          (le_trans (hxt i0).1.le h1),
        le_trans h2 (le_trans (hxt ⟨s - 1, by omega⟩).2.1 (hx_mono.monotone (Fin.le_last _)))⟩))
    exact satisfiesTriangularSystemWith_mono (by decide) le_rfl (Nat.zero_le _)
      (lift_tri_to_concatNeg htri1)
  · push Not at hB2
    -- Bound `Bad1.card`: `Bad1.card * (L + 1) ≤ R`, so `4 * Bad1.card ≤ s`
    have hB1_le : Bad1.card ≤ s := by
      have hsum : Bad1.card * (L + 1) ≤ R := by
        have hdisj_I : ∀ a ∈ Bad1, ∀ b ∈ Bad1, a ≠ b →
            Disjoint (Finset.Ico (x a.castSucc).1 (x a.succ).1) (Finset.Ico (x b.castSucc).1 (x b.succ).1) := by
          intro a _ b _ hne
          rw [Finset.disjoint_left]; intro k hk1 hk2
          obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.mp hk1
          obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hk2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (x a.succ).1 ≤ (x b.castSucc).1 := hx_mono.monotone (show a.succ ≤ b.castSucc from hlt); omega
          · have : (x b.succ).1 ≤ (x a.castSucc).1 := hx_mono.monotone (show b.succ ≤ a.castSucc from hgt); omega
        have hsub : Bad1.biUnion (fun i => Finset.Ico (x i.castSucc).1 (x i.succ).1) ⊆ Finset.range R := by
          intro k hk; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hk
          exact Finset.mem_range.mpr (lt_trans (Finset.mem_Ico.mp hi).2 (x i.succ).2)
        calc Bad1.card * (L + 1) = ∑ _i ∈ Bad1, (L + 1) := by simp
          _ ≤ ∑ i ∈ Bad1, ((x i.succ).1 - (x i.castSucc).1) :=
              Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
          _ = ∑ i ∈ Bad1, (Finset.Ico (x i.castSucc).1 (x i.succ).1).card := by simp [Nat.card_Ico]
          _ = (Bad1.biUnion fun i => Finset.Ico (x i.castSucc).1 (x i.succ).1).card := (Finset.card_biUnion hdisj_I).symm
          _ ≤ (Finset.range R).card := Finset.card_le_card hsub
          _ = R := Finset.card_range R
      by_cases hL0 : L = 0
      · exfalso; have hR0 : R = 0 := by rw [hL0, mul_zero] at hRL; omega
        have := (x 0).2; omega
      · nlinarith
    let Bad := Bad1 ∪ Bad2
    have hBad_lt : Bad.card < 2 * s := by
      have : Bad.card ≤ Bad1.card + Bad2.card := Finset.card_union_le Bad1 Bad2
      omega
    have hclean_cond : (Bad.card + 1) * (4 * s) + Bad.card ≤ m := by nlinarith
    obtain ⟨a₀, ha₀, hclean⟩ := exists_clean_subinterval Bad (4 * s) hclean_cond
    -- Obtain the unified constraints `(κ, σx, σy)` on `concatNeg d`
    obtain ⟨κ, σx, σy, hκlo, hκhi, hC_all⟩ := pattern2_constraints hP hHmax hd hx_mono hy hdisj hmatch hSL
    let I_of : Fin (m + 1) → Finset (Fin (2 * R)) := fun k =>
      signedInterval (R := R) σx (x 0).1 (x k).1 ∪
      signedInterval (R := R) σy ((min (y 0) (y k)).1 + 1) (max (y 0) (y k)).1
    have hI_int : ∀ k : Fin (m + 1), IsUnionOfIntervals 2 (I_of k) := fun k =>
      isUnionOfIntervals_union (isUnionOfIntervals_signedInterval σx _ _ (x k).2.le)
        (isUnionOfIntervals_signedInterval σy _ _ (max (y 0) (y k)).2.le)
    have hI_disj : ∀ k : Fin (m + 1), Disjoint (signedInterval (R := R) σx (x 0).1 (x k).1)
        (signedInterval (R := R) σy ((min (y 0) (y k)).1 + 1) (max (y 0) (y k)).1) := by
      intro k; refine signedInterval_disjoint σx σy (x k).2.le (max (y 0) (y k)).2.le ?_
      rcases hdisj with hxy | hyx
      · left; have : (x k).1 < (min (y 0) (y k)).1 := lt_min (hxy k 0) (hxy k k); omega
      · right; have : (max (y 0) (y k)).1 < (x 0).1 := max_lt (hyx 0 0) (hyx 0 k); omega
    have hmod_eq : ∀ k : Fin (m + 1),
        dPrime P (concatNeg d ⟨(x k).1, by have := (x k).2; omega⟩) j = dPrime P (d (x k)) j := fun k => by
      unfold concatNeg; rw [dite_eq_left (x k).2]
    -- Split the clean block `[a₀, a₀ + 4*s)` by presence of single indices `S` in `[x i, x (i+1)]`
    let HasS := Finset.univ.filter fun t : Fin (4 * s) =>
      ∃ (u : Fin R) (v : Fin J'), x ⟨a₀ + t.1, by omega⟩ ≤ u ∧ u ≤ x ⟨a₀ + t.1 + 1, by omega⟩ ∧ (u, v) ∈ S
    by_cases hS_many : 2 * s ≤ HasS.card
    · -- Branch 2: Many single indices in `[x i, x (i+1)]` → split even/odd, shift constraint by `+1`
      let Trim := HasS.filter fun t : Fin (4 * s) => t.1 + 1 < 4 * s
      have hTrim_ge : 2 * s - 1 ≤ Trim.card := by
        have hsub : HasS \ {⟨4 * s - 1, by omega⟩} ⊆ Trim := by
          intro t ht; obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ht
          refine Finset.mem_filter.mpr ⟨h1, ?_⟩
          have hne : t.1 ≠ 4 * s - 1 := fun h => h2 (Finset.mem_singleton.mpr (Fin.ext h))
          have := t.2; omega
        have hsd : HasS.card - 1 ≤ (HasS \ {⟨4 * s - 1, by omega⟩}).card := by
          have := Finset.le_card_sdiff ({⟨4 * s - 1, by omega⟩} : Finset (Fin (4 * s))) HasS
          simpa using this
        have := Finset.card_le_card hsub; omega
      let E0 := Trim.filter fun t : Fin (4 * s) => t.1 % 2 = 0
      let E1 := Trim.filter fun t : Fin (4 * s) => t.1 % 2 = 1
      have hpar_sum : Trim.card ≤ E0.card + E1.card := by
        have hcov : Trim ⊆ E0 ∪ E1 := fun t ht => by
          by_cases h0 : t.1 % 2 = 0
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h0⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, by omega⟩)
        exact le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
      have hpar_ex : ∃ (Par : Finset (Fin (4 * s))),
          Par ⊆ Trim ∧ s / 4 ≤ Par.card ∧ ∀ t₁ ∈ Par, ∀ t₂ ∈ Par, t₁ < t₂ → t₁.1 + 2 ≤ t₂.1 := by
        by_cases h0 : s ≤ E0.card
        · refine ⟨E0, Finset.filter_subset _ _, by omega, fun t₁ h1 t₂ h2 hlt => ?_⟩
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
          have : t₁.1 < t₂.1 := hlt; omega
        · refine ⟨E1, Finset.filter_subset _ _, by omega, fun t₁ h1 t₂ h2 hlt => ?_⟩
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
          have : t₁.1 < t₂.1 := hlt; omega
      obtain ⟨Par, hPar_sub, hPar_card, hPar_gap⟩ := hpar_ex
      let emb := Par.orderEmbOfFin rfl
      let tOf : Fin (s / 4) → Fin (4 * s) := fun r => emb ⟨r.1, lt_of_lt_of_le r.2 hPar_card⟩
      have ht_spec : ∀ r : Fin (s / 4), (tOf r).1 + 1 < 4 * s ∧
          ∃ (u : Fin R) (v : Fin J'), x ⟨a₀ + (tOf r).1, by omega⟩ ≤ u ∧
            u ≤ x ⟨a₀ + (tOf r).1 + 1, by omega⟩ ∧ (u, v) ∈ S := fun r => by
        have hm := hPar_sub (Finset.orderEmbOfFin_mem Par rfl ⟨r.1, lt_of_lt_of_le r.2 hPar_card⟩)
        exact ⟨(Finset.mem_filter.mp hm).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2⟩
      choose su sv hsuv using fun r => (ht_spec r).2
      let cIdx : Fin (s / 4) → Fin (m + 1) := fun r => ⟨a₀ + (tOf r).1 + 2, by have := (ht_spec r).1; omega⟩
      refine ⟨κ, fun r => I_of (cIdx r), fun r => ⟨(x (cIdx r)).1, by have := (x (cIdx r)).2; omega⟩,
        fun _ => j, fun r => dPrime P (d (su r)) (sv r), hκlo, hκhi,
        fun r => hI_int (cIdx r), fun r => hC_all (cIdx r),
        fun r => dPrime_prime hP (hd.1 (su r)) (sv r), ?_, ?_⟩
      · intro r; unfold PrimeInvolved; rw [hmod_eq]
        dsimp only [I_of]
        rw [Finset.filter_union, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hI_disj (cIdx r)))]
        rw [sum_signedInterval_filter_dvd d σx (x (cIdx r)).2.le,
            sum_signedInterval_filter_dvd d σy (max (y 0) (y (cIdx r))).2.le]
        have hno_y : (Finset.univ.filter fun k : Fin R =>
            (min (y 0) (y (cIdx r))).1 + 1 ≤ k.1 ∧ k.1 < (max (y 0) (y (cIdx r))).1 ∧
            dPrime P (d (su r)) (sv r) ∣ (d k).natAbs) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k _ ⟨hk1, hk2, hdvd⟩
          obtain ⟨j', hj'⟩ := (prime_dvd_signed_iff hP (hd.1 k) (dPrime_prime hP (hd.1 (su r)) (sv r))).mp
            (Int.ofNat_dvd_left.mpr hdvd)
          have hkeq : k = su r := congrArg Prod.fst (hd.2.2.2.2.1 (su r, sv r) (hsuv r).2.2 (k, j') hj')
          subst hkeq
          rcases hdisj with hxy | hyx
          · have h1 : (su r).1 < (min (y 0) (y (cIdx r))).1 :=
              lt_of_le_of_lt (hsuv r).2.1 (lt_min (hxy _ 0) (hxy _ (cIdx r))); omega
          · have h1 : (max (y 0) (y (cIdx r))).1 < (su r).1 :=
              lt_of_lt_of_le (max_lt (hyx _ 0) (hyx _ (cIdx r))) (hsuv r).1; omega
        have hsing_x : (Finset.univ.filter fun k : Fin R =>
            (x 0).1 ≤ k.1 ∧ k.1 < (x (cIdx r)).1 ∧ dPrime P (d (su r)) (sv r) ∣ (d k).natAbs) = {su r} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, _, hdvd⟩
            obtain ⟨j', hj'⟩ := (prime_dvd_signed_iff hP (hd.1 k) (dPrime_prime hP (hd.1 (su r)) (sv r))).mp
              (Int.ofNat_dvd_left.mpr hdvd)
            exact congrArg Prod.fst (hd.2.2.2.2.1 (su r, sv r) (hsuv r).2.2 (k, j') hj')
          · rintro rfl
            refine ⟨le_trans (hx_mono.monotone (Fin.zero_le _)) (hsuv r).1,
              lt_of_le_of_lt (hsuv r).2.1 (hx_mono (by show a₀ + (tOf r).1 + 1 < a₀ + (tOf r).1 + 2; omega)),
              (prime_dvd_natAbs_unique hP (hd.1 (su r)) (sv r)).2.1⟩
        rw [hno_y, hsing_x, Finset.sum_empty, Finset.sum_singleton, mul_zero, add_zero]
        intro hdvd
        have hpm : ((dPrime P (d (x (cIdx r))) j : ℕ) : ℤ) ∣ d (su r) := by
          cases σx <;> simpa using hdvd
        let i_prev : Fin m := ⟨a₀ + (tOf r).1 + 1, by have := (ht_spec r).1; omega⟩
        have hc_eq : cIdx r = i_prev.succ := Fin.ext (by dsimp [cIdx, i_prev])
        rw [hc_eq] at hpm
        exact hpi_ndvd i_prev (su r) (le_trans (hx_mono.monotone (Fin.zero_le _)) (hsuv r).1)
          (le_trans (hsuv r).2.1 (hxz i_prev).1.le) (Int.ofNat_dvd_left.mp hpm)
      · intro r₁ r₂ hr12
        have hgap := hPar_gap (tOf r₁) (Finset.orderEmbOfFin_mem Par rfl _) (tOf r₂)
          (Finset.orderEmbOfFin_mem Par rfl _) (emb.strictMono (by exact hr12))
        have hxc1_le_su2 : x (cIdx r₁) ≤ su r₂ :=
          le_trans (hx_mono.monotone (by show a₀ + (tOf r₁).1 + 2 ≤ a₀ + (tOf r₂).1; omega)) (hsuv r₂).1
        refine ⟨fun heq => ?_, fun u hu hdvd => ?_⟩
        · dsimp only at heq; rw [hmod_eq] at heq
          have h1 := congrArg Prod.fst (hd.2.2.2.2.1 (su r₂, sv r₂) (hsuv r₂).2.2 (y (cIdx r₁), j)
            ((hmatch (cIdx r₁)).symm.trans heq.symm))
          have h2 := congrArg Prod.fst (hd.2.2.2.2.1 (su r₂, sv r₂) (hsuv r₂).2.2 (x (cIdx r₁), j) heq.symm)
          have hne : x (cIdx r₁) ≠ y (cIdx r₁) := hdisj.elim (fun h => (h _ _).ne) (fun h => (h _ _).ne')
          exact hne (h2.trans h1.symm)
        · dsimp only [I_of] at hu
          rcases Finset.mem_union.mp hu with hux | huy
          · refine not_dvd_of_signedInterval (x (cIdx r₁)).2.le (fun k _ hk2 hdk => ?_) u hux hdvd
            obtain ⟨j', hj'⟩ := (prime_dvd_signed_iff hP (hd.1 k) (dPrime_prime hP (hd.1 (su r₂)) (sv r₂))).mp
              (Int.ofNat_dvd_left.mpr hdk)
            have hkeq : k = su r₂ := congrArg Prod.fst (hd.2.2.2.2.1 (su r₂, sv r₂) (hsuv r₂).2.2 (k, j') hj')
            subst hkeq; have : (x (cIdx r₁)).1 ≤ (su r₂).1 := hxc1_le_su2; omega
          · refine not_dvd_of_signedInterval (max (y 0) (y (cIdx r₁))).2.le (fun k hk1 hk2 hdk => ?_) u huy hdvd
            obtain ⟨j', hj'⟩ := (prime_dvd_signed_iff hP (hd.1 k) (dPrime_prime hP (hd.1 (su r₂)) (sv r₂))).mp
              (Int.ofNat_dvd_left.mpr hdk)
            have hkeq : k = su r₂ := congrArg Prod.fst (hd.2.2.2.2.1 (su r₂, sv r₂) (hsuv r₂).2.2 (k, j') hj')
            subst hkeq
            rcases hdisj with hxy | hyx
            · have : (su r₂).1 < (min (y 0) (y (cIdx r₁))).1 :=
                lt_of_le_of_lt (hsuv r₂).2.1 (lt_min (hxy _ 0) (hxy _ (cIdx r₁))); omega
            · have : (max (y 0) (y (cIdx r₁))).1 < (su r₂).1 :=
                lt_of_lt_of_le (max_lt (hyx _ 0) (hyx _ (cIdx r₁))) (hsuv r₂).1; omega
    · -- Branch 3: `< 2 * s` indices hit `S` → `≥ 2 * s ≥ s / 4` clean indices with `[x i, x (i+1)] × Fin J' ⊆ Lset`!
      push Not at hS_many
      let NoS := Finset.univ \ HasS
      have hNoS_ge : s / 4 ≤ NoS.card := by
        have : NoS.card = 4 * s - HasS.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      let emb := NoS.orderEmbOfFin rfl
      let tOf : Fin (s / 4) → Fin (4 * s) := fun r => emb ⟨r.1, lt_of_lt_of_le r.2 hNoS_ge⟩
      let iOf : Fin (s / 4) → Fin m := fun r => ⟨a₀ + (tOf r).1, by have := (tOf r).2; omega⟩
      refine ⟨κ, fun r => I_of (iOf r).succ,
        fun r => ⟨(x (iOf r).succ).1, by have := (x (iOf r).succ).2; omega⟩,
        fun _ => j, fun r => dPrime P (d (z (iOf r))) j, hκlo, hκhi,
        fun r => hI_int (iOf r).succ, fun r => hC_all (iOf r).succ,
        fun r => dPrime_prime hP (hd.1 (z (iOf r))) j, ?_, ?_⟩
      · intro r; unfold PrimeInvolved; rw [hmod_eq]
        dsimp only [I_of]
        rw [Finset.filter_union, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hI_disj (iOf r).succ))]
        rw [sum_signedInterval_filter_dvd d σx (x (iOf r).succ).2.le,
            sum_signedInterval_filter_dvd d σy (max (y 0) (y (iOf r).succ)).2.le]
        have hno_y : (Finset.univ.filter fun k : Fin R =>
            (min (y 0) (y (iOf r).succ)).1 + 1 ≤ k.1 ∧ k.1 < (max (y 0) (y (iOf r).succ)).1 ∧
            dPrime P (d (z (iOf r))) j ∣ (d k).natAbs) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k _ ⟨hk1, hk2, hdvd⟩
          exact hqi_ndvd (iOf r) k (Or.inr ⟨by omega, hk2.le⟩) hdvd
        rw [hno_y, Finset.sum_empty, mul_zero, add_zero]
        intro hdvd
        have hpm : ((dPrime P (d (x (iOf r).succ)) j : ℕ) : ℤ) ∣
            ∑ k ∈ Finset.univ.filter (fun k : Fin R => (x 0).1 ≤ k.1 ∧ k.1 < (x (iOf r).succ).1 ∧
              dPrime P (d (z (iOf r))) j ∣ (d k).natAbs), d k := by
          cases σx <;> simpa using hdvd
        -- Restrict filter to `(x (iOf r), x (iOf r).succ)` since `q_i ∤ d_{[x 0, x i]}`
        let Sq := Finset.univ.filter fun k : Fin R =>
          (x (iOf r).castSucc).1 < k.1 ∧ k.1 < (x (iOf r).succ).1 ∧ dPrime P (d (z (iOf r))) j ∣ (d k).natAbs
        have hSq_eq : (Finset.univ.filter fun k : Fin R => (x 0).1 ≤ k.1 ∧ k.1 < (x (iOf r).succ).1 ∧
            dPrime P (d (z (iOf r))) j ∣ (d k).natAbs) = Sq := by
          ext k; simp only [Sq, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hk0, hk1, hdvd⟩
            refine ⟨?_, hk1, hdvd⟩
            by_contra hle; push Not at hle
            exact hqi_ndvd (iOf r) k (Or.inl ⟨hk0, hle⟩) hdvd
          · rintro ⟨hk1, hk2, hdvd⟩
            exact ⟨le_trans (hx_mono.monotone (Fin.zero_le _)) hk1.le, hk2, hdvd⟩
        rw [hSq_eq] at hpm
        -- Suitability of `iOf r`
        have hnotBad : iOf r ∉ Bad := hclean (tOf r)
        have hshort : (x (iOf r).succ).1 - (x (iOf r).castSucc).1 ≤ L := by
          by_contra hgt; push Not at hgt
          exact hnotBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
        have hnoDT : ∀ (a b : Fin R) (q : ℕ), x (iOf r).castSucc < a → b ≤ x (iOf r).succ → ¬ IsDivTriple P d a b q := by
          intro a b q ha hb hdt
          exact hnotBad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, q, ha, hb, hdt⟩))
        have hSq_ne : Sq.Nonempty := ⟨z (iOf r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hxz (iOf r)).1,
          (hxz (iOf r)).2, (prime_dvd_natAbs_unique hP (hd.1 (z (iOf r))) j).2.1⟩⟩
        set rMin := Sq.min' hSq_ne
        set tMax := Sq.max' hSq_ne
        have hrMin_mem := (Finset.mem_filter.mp (Finset.min'_mem Sq hSq_ne)).2
        have htMax_mem := (Finset.mem_filter.mp (Finset.max'_mem Sq hSq_ne)).2
        have hrt_le : rMin ≤ tMax := Finset.min'_le Sq tMax (Finset.max'_mem Sq hSq_ne)
        have hrMin_le_z : rMin ≤ z (iOf r) := Finset.min'_le Sq (z (iOf r)) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hxz (iOf r)).1, (hxz (iOf r)).2, (prime_dvd_natAbs_unique hP (hd.1 (z (iOf r))) j).2.1⟩)
        have hSq_int : Sq = Finset.univ.filter fun k : Fin R => rMin.1 ≤ k.1 ∧ k.1 ≤ tMax.1 := by
          ext k; simp only [Sq, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hk
            exact ⟨Finset.min'_le Sq k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩),
              Finset.le_max' Sq k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩
          · rintro ⟨h1, h2⟩
            refine ⟨lt_of_lt_of_le hrMin_mem.1 h1, lt_of_le_of_lt h2 htMax_mem.2.1, ?_⟩
            by_contra hnd
            have hlt1 : rMin < k := lt_of_le_of_ne h1 (fun h => hnd (h ▸ hrMin_mem.2.2))
            have hlt2 : k < tMax := lt_of_le_of_ne h2 (fun h => hnd (h.symm ▸ htMax_mem.2.2))
            exact hnoDT rMin tMax (dPrime P (d (z (iOf r))) j) hrMin_mem.1 htMax_mem.2.1.le
              ⟨lt_trans hlt1 hlt2, dPrime_prime hP (hd.1 (z (iOf r))) j, hrMin_mem.2.2, htMax_mem.2.2, k, hlt1, hlt2, hnd⟩
        have hrt_lt : rMin.1 < tMax.1 := by
          by_contra hle; push Not at hle
          have hsing : Sq = {rMin} := by
            ext k; rw [hSq_int]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
          rw [hsing, Finset.sum_singleton] at hpm
          exact hpi_ndvd (iOf r) rMin (le_trans (hx_mono.monotone (Fin.zero_le _)) hrMin_mem.1.le)
            hrMin_le_z (Int.ofNat_dvd_left.mp hpm)
        -- Construct prohibited reversed slice `revSlice d rMin.1 ((x (iOf r).succ).1 - rMin.1 + 1) _`
        set len := (x (iOf r).succ).1 - rMin.1 + 1
        have hlen_bd : rMin.1 + len ≤ R := by have := (x (iOf r).succ).2; have : rMin.1 < (x (iOf r).succ).1 := hrMin_mem.2.1; omega
        have hnotHasS : tOf r ∉ HasS := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem NoS rfl _)).2
        have hL_all : ∀ (u : Fin len) (j' : Fin J'), (⟨rMin.1 + u.1, by omega⟩, j') ∈ Lset := by
          intro u j'
          have hlo : x (iOf r).castSucc ≤ ⟨rMin.1 + u.1, by omega⟩ := by
            show (x (iOf r).castSucc).1 ≤ rMin.1 + u.1; have : (x (iOf r).castSucc).1 < rMin.1 := hrMin_mem.1; omega
          have hhi : (⟨rMin.1 + u.1, by omega⟩ : Fin R) ≤ x (iOf r).succ := by
            show rMin.1 + u.1 ≤ (x (iOf r).succ).1; have := u.2; omega
          refine (hSL ⟨rMin.1 + u.1, by omega⟩ j' (Or.inl ⟨le_trans (hx_mono.monotone (Fin.zero_le _)) hlo,
            le_trans hhi (hx_mono.monotone (Fin.le_last _))⟩)).resolve_left fun hS => ?_
          exact hnotHasS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rMin.1 + u.1, by omega⟩, j', hlo, hhi, hS⟩)
        have hproh : IsProhibited P L (revSlice d rMin.1 len hlen_bd) := by
          have hr_lt_x : rMin.1 < (x (iOf r).succ).1 := hrMin_mem.2.1
          have ht_lt_x : tMax.1 < (x (iOf r).succ).1 := htMax_mem.2.1
          have hxi_lt_r : (x (iOf r).castSucc).1 < rMin.1 := hrMin_mem.1
          refine ⟨fun u => hd.1 _, isReducedSeq_revSlice hd.2.1 _ _ _, by omega, by omega, ?_,
            dPrime P (d (x (iOf r).succ)) j, dPrime_prime hP (hd.1 (x (iOf r).succ)) j,
            (x (iOf r).succ).1 - tMax.1, by omega, by omega,
            fun _ => by
              dsimp only [revSlice]
              have heq : (⟨rMin.1 + len - 1 - 0, by omega⟩ : Fin R) = x (iOf r).succ := Fin.ext (by dsimp [len]; omega)
              rw [heq]; exact (prime_dvd_natAbs_unique hP (hd.1 (x (iOf r).succ)) j).2.1,
            fun _ => by
              dsimp only [revSlice]
              have heq : (⟨rMin.1 + len - 1 - (len - 1), by omega⟩ : Fin R) = rMin := Fin.ext (by dsimp [len]; omega)
              rw [heq]; exact hpi_ndvd (iOf r) rMin (le_trans (hx_mono.monotone (Fin.zero_le _)) hrMin_mem.1.le) hrMin_le_z, ?_⟩
          · intro q hq a b c hab hbc ha hc
            by_contra hnb
            have hab' : a.1 < b.1 := lt_of_le_of_ne hab (fun h => hnb (by rw [← Fin.ext h]; exact ha))
            have hbc' : b.1 < c.1 := lt_of_le_of_ne hbc (fun h => hnb (by rw [Fin.ext h]; exact hc))
            exact hnoDT ⟨rMin.1 + len - 1 - c.1, by omega⟩ ⟨rMin.1 + len - 1 - a.1, by omega⟩ q
              (by show (x (iOf r).castSucc).1 < rMin.1 + len - 1 - c.1; have := c.2; omega)
              (by show rMin.1 + len - 1 - a.1 ≤ (x (iOf r).succ).1; omega)
              ⟨by show rMin.1 + len - 1 - c.1 < rMin.1 + len - 1 - a.1; have := c.2; omega,
               hq, hc, ha, ⟨rMin.1 + len - 1 - b.1, by omega⟩,
               by show rMin.1 + len - 1 - c.1 < rMin.1 + len - 1 - b.1; have := c.2; omega,
               by show rMin.1 + len - 1 - b.1 < rMin.1 + len - 1 - a.1; have := b.2; omega, hnb⟩
          · have hbij : ∑ u ∈ Finset.univ.filter (fun u : Fin len => (x (iOf r).succ).1 - tMax.1 ≤ u.1),
                revSlice d rMin.1 len hlen_bd u = ∑ k ∈ Sq, d k := by
              rw [hSq_int]
              refine Finset.sum_nbij (fun u => ⟨rMin.1 + len - 1 - u.1, by omega⟩) ?_ ?_ ?_ ?_
              · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; have := u.2; omega
              · intro u₁ _ u₂ _ heq
                exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; have := u₁.2; have := u₂.2; omega)
              · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                exact ⟨⟨(x (iOf r).succ).1 - k.1, by omega⟩,
                  Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩),
                  Fin.ext (by dsimp [len]; omega)⟩
              · intro _ _; rfl
            rw [hbij]; exact hpm
        exact (hd.2.2.1 rMin.1 len hlen_bd hL_all).2 hproh
      · intro r₁ r₂ hr12
        have hilt : iOf r₁ < iOf r₂ := by
          have : tOf r₁ < tOf r₂ := emb.strictMono (by exact hr12)
          show a₀ + (tOf r₁).1 < a₀ + (tOf r₂).1; exact Nat.add_lt_add_left this a₀
        have hs1_le : (iOf r₁).succ ≤ (iOf r₂).castSucc := hilt
        refine ⟨fun heq => ?_, fun u hu hdvd => ?_⟩
        · dsimp only at heq; rw [hmod_eq] at heq
          exact hqi_ndvd (iOf r₂) (x (iOf r₁).succ)
            (Or.inl ⟨hx_mono.monotone (Fin.zero_le _), hx_mono.monotone hs1_le⟩)
            (heq ▸ (prime_dvd_natAbs_unique hP (hd.1 (x (iOf r₁).succ)) j).2.1)
        · dsimp only [I_of] at hu
          rcases Finset.mem_union.mp hu with hux | huy
          · exact not_dvd_of_signedInterval (x (iOf r₁).succ).2.le
              (fun k hk1 hk2 => hqi_ndvd (iOf r₂) k (Or.inl ⟨hk1, le_trans hk2.le (hx_mono.monotone hs1_le)⟩)) u hux hdvd
          · refine not_dvd_of_signedInterval (max (y 0) (y (iOf r₁).succ)).2.le (fun k hk1 hk2 => ?_) u huy hdvd
            have hle_y : min (y 0) (y (iOf r₂).succ) ≤ k ∧ k ≤ max (y 0) (y (iOf r₂).succ) := by
              rcases hy with hm | ha
              · rw [min_eq_left (hm.monotone (Fin.zero_le _))] at hk1 ⊢
                rw [max_eq_right (hm.monotone (Fin.zero_le _))] at hk2 ⊢
                exact ⟨by omega, le_trans hk2.le (hm.monotone (Fin.succ_le_succ_iff.mpr hilt.le))⟩
              · rw [min_eq_right (ha.antitone (Fin.zero_le _))] at hk1 ⊢
                rw [max_eq_left (ha.antitone (Fin.zero_le _))] at hk2 ⊢
                exact ⟨le_trans (ha.antitone (Fin.succ_le_succ_iff.mpr hilt.le)) (by omega), hk2.le⟩
            exact hqi_ndvd (iOf r₂) k (Or.inr hle_y)

/-- **Pilatte Lemma 12.16:** Direct specialization of `pilatte_lemma_12_16_unified` to `x < y`
with strictly increasing `y`. -/
theorem pilatte_lemma_12_16 {J' R m s : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hRH₀ : (R : ℝ) < H₀)
    {H_max : ℕ} {L : ℕ} {S Lset : Finset (Fin R × Fin J')} {d : Fin R → ℤ}
    (hHmax : ∀ i : Fin R, (d i).natAbs ≤ H_max) (hd : InRedRSL P L S Lset d) {j : Fin J'}
    (hs : 1 ≤ s) (hm : 20 * s ^ 2 ≤ m) (hRL : 4 * R ≤ s * L)
    (x : Fin (m + 1) → Fin R) (z : Fin m → Fin R) (y : Fin (m + 1) → Fin R)
    (hxz : ∀ i : Fin m, x i.castSucc < z i ∧ z i < x i.succ)
    (hy : StrictMono y) (hxy : x (Fin.last m) < y 0)
    (hmatch : ∀ i : Fin (m + 1), dPrime P (d (x i)) j = dPrime P (d (y i)) j)
    (hqi_ndvd : ∀ (i : Fin m) (k : Fin R),
      (x 0 ≤ k ∧ k ≤ x i.castSucc ∨ y 0 ≤ k ∧ k ≤ y i.succ) →
      ¬ (dPrime P (d (z i)) j ∣ (d k).natAbs))
    (hpi_ndvd : ∀ (i : Fin m) (k : Fin R), x 0 ≤ k → k ≤ z i →
      ¬ (dPrime P (d (x i.succ)) j ∣ (d k).natAbs))
    (hSL : ∀ (k : Fin R) (j' : Fin J'),
      (x 0 ≤ k ∧ k ≤ x (Fin.last m) ∨ y 0 ≤ k ∧ k ≤ y (Fin.last m)) → (k, j') ∈ S ∨ (k, j') ∈ Lset) :
    SatisfiesTriangularSystemWith P (concatNeg d) 2 (s / 4) (R * H_max) :=
  pilatte_lemma_12_16_unified hP hRH₀ hHmax hd hs hm hRL x z y hxz (Or.inl hy)
    (Or.inl fun a b => lt_of_le_of_lt ((Fin.strictMono_iff_lt_succ.mpr fun i => lt_trans (hxz i).1 (hxz i).2).monotone (Fin.le_last a))
      (lt_of_lt_of_le hxy (hy.monotone (Fin.zero_le b)))) hmatch
    (fun i k hk => by
      rw [min_eq_left (hy.monotone (Fin.zero_le _)), max_eq_right (hy.monotone (Fin.zero_le _))] at hk
      exact hqi_ndvd i k hk) hpi_ndvd
    (fun k j' hk => by
      rw [min_eq_left (hy.monotone (Fin.zero_le _)), max_eq_right (hy.monotone (Fin.zero_le _))] at hk
      exact hSL k j' hk)

/-- **Pilatte Lemma 12.17:** Direct specialization of `pilatte_lemma_12_16_unified` to `x < y`
with strictly decreasing `y`. -/
theorem pilatte_lemma_12_17 {J' R m s : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hRH₀ : (R : ℝ) < H₀)
    {H_max : ℕ} {L : ℕ} {S Lset : Finset (Fin R × Fin J')} {d : Fin R → ℤ}
    (hHmax : ∀ i : Fin R, (d i).natAbs ≤ H_max) (hd : InRedRSL P L S Lset d) {j : Fin J'}
    (hs : 1 ≤ s) (hm : 20 * s ^ 2 ≤ m) (hRL : 4 * R ≤ s * L)
    (x : Fin (m + 1) → Fin R) (z : Fin m → Fin R) (y : Fin (m + 1) → Fin R)
    (hxz : ∀ i : Fin m, x i.castSucc < z i ∧ z i < x i.succ)
    (hy : StrictAnti y) (hxy : x (Fin.last m) < y (Fin.last m))
    (hmatch : ∀ i : Fin (m + 1), dPrime P (d (x i)) j = dPrime P (d (y i)) j)
    (hqi_ndvd : ∀ (i : Fin m) (k : Fin R),
      (x 0 ≤ k ∧ k ≤ x i.castSucc ∨ y i.succ ≤ k ∧ k ≤ y 0) →
      ¬ (dPrime P (d (z i)) j ∣ (d k).natAbs))
    (hpi_ndvd : ∀ (i : Fin m) (k : Fin R), x 0 ≤ k → k ≤ z i →
      ¬ (dPrime P (d (x i.succ)) j ∣ (d k).natAbs))
    (hSL : ∀ (k : Fin R) (j' : Fin J'),
      (x 0 ≤ k ∧ k ≤ x (Fin.last m) ∨ y (Fin.last m) ≤ k ∧ k ≤ y 0) → (k, j') ∈ S ∨ (k, j') ∈ Lset) :
    SatisfiesTriangularSystemWith P (concatNeg d) 2 (s / 4) (R * H_max) :=
  pilatte_lemma_12_16_unified hP hRH₀ hHmax hd hs hm hRL x z y hxz (Or.inr hy)
    (Or.inl fun a b => lt_of_le_of_lt ((Fin.strictMono_iff_lt_succ.mpr fun i => lt_trans (hxz i).1 (hxz i).2).monotone (Fin.le_last a))
      (lt_of_lt_of_le hxy (hy.antitone (Fin.le_last b)))) hmatch
    (fun i k hk => by
      rw [min_eq_right (hy.antitone (Fin.zero_le _)), max_eq_left (hy.antitone (Fin.zero_le _))] at hk
      exact hqi_ndvd i k hk) hpi_ndvd
    (fun k j' hk => by
      rw [min_eq_right (hy.antitone (Fin.zero_le _)), max_eq_left (hy.antitone (Fin.zero_le _))] at hk
      exact hSL k j' hk)

/-- Concrete witness instantiating `pilatte_lemma_12_16` at `J' = 1, s = 4, m = 320` (`s / 4 = 1`). -/
example {R H_max L : ℕ} {P : Fin 1 → Finset ℕ} {H₀ H V : ℝ} (hP : PrimeFamily P H₀ H V)
    (hRH₀ : (R : ℝ) < H₀) {S Lset : Finset (Fin R × Fin 1)} {d : Fin R → ℤ}
    (hHmax : ∀ i, (d i).natAbs ≤ H_max) (hd : InRedRSL P L S Lset d) (hRL : 4 * R ≤ 4 * L)
    (x y : Fin 321 → Fin R) (z : Fin 320 → Fin R)
    (hxz : ∀ i : Fin 320, x i.castSucc < z i ∧ z i < x i.succ) (hy : StrictMono y)
    (hxy : x (Fin.last 320) < y 0) (hm : ∀ i, dPrime P (d (x i)) 0 = dPrime P (d (y i)) 0)
    (hq : ∀ i k, (x 0 ≤ k ∧ k ≤ x i.castSucc ∨ y 0 ≤ k ∧ k ≤ y i.succ) → ¬ (dPrime P (d (z i)) 0 ∣ (d k).natAbs))
    (hp : ∀ i k, x 0 ≤ k → k ≤ z i → ¬ (dPrime P (d (x i.succ)) 0 ∣ (d k).natAbs))
    (hSL : ∀ k j', (x 0 ≤ k ∧ k ≤ x (Fin.last 320) ∨ y 0 ≤ k ∧ k ≤ y (Fin.last 320)) → (k, j') ∈ S ∨ (k, j') ∈ Lset) :
    SatisfiesTriangularSystemWith P (concatNeg d) 2 1 (R * H_max) :=
  pilatte_lemma_12_16 hP hRH₀ hHmax hd (by omega) (by omega) hRL x z y hxz hy hxy hm hq hp hSL

end

end BallotBessel.PilatteTrace
