/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.PilatteWalks.PrimeFamily
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted Graph `G_Y`, Non-Backtracking Operator `M_Y`, & Pilatte Lemma A.2

Pure-Mathlib (`Bucket B = 0`) formalization of Pilatte (`arXiv:2310.19357`) §§3.2, 4.1, and
Appendix A (`Definition 3.2`, `Definition 4.4`, `Definition 4.6`, `Lemma A.2`), carrying
arbitrary edge signs `c : ℕ → ℝ` (`|c d| ≤ 1`, covering `c_d ∈ {-1, +1}` of Pilatte Remark 2.6
and `TT25` Eq. (3.7)) on an arbitrary finite vertex set `I : Finset ℤ`.

Main results:
1. `centeredWeight`: symmetric weight `w_Y(m, n) = c_d ∏_{p ∣ d} (1_{p ∣ min(m,n)} - 1/p)`
   for `|m - n| = d ∈ D` and `m, n ∈ I ∩ Y`, with `centeredWeight_symm`, `centeredWeight_self`,
   `centeredWeight_eq_primeFactors`, `centeredWeight_eq_right`, and `abs_centeredWeight_le_one`.
2. `primeDirEdges`, `adjMatrix`, `nbMatrix`: weighted adjacency and non-backtracking operators.
3. `nbMatrix_pow_apply` and `trace_nbMatrix_pow_transpose_mul` (Pilatte `Lemma A.2`): exact
   closed `2K`-walk trace identity `Tr((M^K)ᵀ M^K)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix
open Finset

namespace BallotBessel.PilatteWalks

noncomputable section

/-! ## Part 1: Centered Prime-Divisibility Weight `w_Y` -/

/-- Centered prime-divisibility factor `1_{p ∣ n} - 1 / p`. -/
def centeredFactor (p : ℕ) (n : ℤ) : ℝ :=
  (if (p : ℤ) ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)

lemma abs_centeredFactor_le_one {p : ℕ} (hp : 1 ≤ p) (n : ℤ) :
    |centeredFactor p n| ≤ 1 := by
  unfold centeredFactor
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hinv_le : (1 : ℝ) / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast hp
  have hinv_nn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma centeredFactor_eq_of_dvd_sub {p : ℕ} {m n : ℤ} (hdvd : (p : ℤ) ∣ m - n) :
    centeredFactor p m = centeredFactor p n := by
  unfold centeredFactor
  have hiff : (p : ℤ) ∣ m ↔ (p : ℤ) ∣ n := by
    constructor
    · intro hm; have := dvd_sub hm hdvd; rwa [sub_sub_cancel] at this
    · intro hn; have := dvd_add hdvd hn; rwa [sub_add_cancel] at this
  simp [hiff]

lemma centeredFactor_min_eq_right {p : ℕ} {m n : ℤ} (hdvd : (p : ℤ) ∣ n - m) :
    centeredFactor p (min m n) = centeredFactor p n := by
  rcases le_total m n with hle | hle
  · rw [min_eq_left hle]; exact (centeredFactor_eq_of_dvd_sub hdvd).symm
  · rw [min_eq_right hle]

/-- Symmetric centered weight `w_Y(m, n)` with arbitrary edge signs `c : ℕ → ℝ` (`c_d ∈ {-1, +1}`),
for `m, n ∈ I ∩ Y` with `|m - n| ∈ D`. -/
def centeredWeight {J' : ℕ} (c : ℕ → ℝ) (P : Fin J' → Finset ℕ)
    (Y : Set ℤ) (I : Finset ℤ) (m n : ℤ) : ℝ :=
  if m ∈ I ∧ n ∈ I ∧ m ∈ Y ∧ n ∈ Y ∧ (m - n).natAbs ∈ primeProducts P then
    c (m - n).natAbs * ∏ j : Fin J', centeredFactor (dPrime P (n - m) j) (min m n)
  else 0

lemma centeredWeight_symm {J' : ℕ} (c : ℕ → ℝ) (P : Fin J' → Finset ℕ)
    (Y : Set ℤ) (I : Finset ℤ) (m n : ℤ) :
    centeredWeight c P Y I m n = centeredWeight c P Y I n m := by
  unfold centeredWeight
  have habs : (n - m).natAbs = (m - n).natAbs := by rw [← Int.natAbs_neg, neg_sub]
  have hdP : ∀ j, dPrime P (m - n) j = dPrime P (n - m) j := fun j => by
    rw [← neg_sub n m, dPrime_neg]
  by_cases h1 : m ∈ I ∧ n ∈ I ∧ m ∈ Y ∧ n ∈ Y ∧ (m - n).natAbs ∈ primeProducts P
  · have h2 : n ∈ I ∧ m ∈ I ∧ n ∈ Y ∧ m ∈ Y ∧ (n - m).natAbs ∈ primeProducts P :=
      ⟨h1.2.1, h1.1, h1.2.2.2.1, h1.2.2.1, habs.symm ▸ h1.2.2.2.2⟩
    rw [ite_eq_left h1, ite_eq_left h2, habs, min_comm m n]
    exact congrArg (c (m - n).natAbs * ·) (Finset.prod_congr rfl fun j _ => by rw [hdP j])
  · have h2 : ¬ (n ∈ I ∧ m ∈ I ∧ n ∈ Y ∧ m ∈ Y ∧ (n - m).natAbs ∈ primeProducts P) :=
      fun h2 => h1 ⟨h2.2.1, h2.1, h2.2.2.2.1, h2.2.2.1, habs ▸ h2.2.2.2.2⟩
    rw [ite_eq_right h1, ite_eq_right h2]

lemma centeredWeight_self {J' : ℕ} {c : ℕ → ℝ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (Y : Set ℤ) (I : Finset ℤ) (m : ℤ) :
    centeredWeight c P Y I m m = 0 := by
  unfold centeredWeight
  split_ifs with h
  · exfalso
    have h0 : 0 ∈ primeProducts P := by simpa using h.2.2.2.2
    exact (pos_of_mem_primeProducts hP h0).ne' rfl
  · rfl

lemma centeredWeight_eq_primeFactors {J' : ℕ} {c : ℕ → ℝ} {P : Fin J' → Finset ℕ}
    {H₀ H V : ℝ} (hP : PrimeFamily P H₀ H V) (Y : Set ℤ) (I : Finset ℤ) (m n : ℤ) :
    centeredWeight c P Y I m n =
      if m ∈ I ∧ n ∈ I ∧ m ∈ Y ∧ n ∈ Y ∧ (m - n).natAbs ∈ primeProducts P then
        c (m - n).natAbs * ∏ p ∈ (m - n).natAbs.primeFactors, centeredFactor p (min m n)
      else 0 := by
  unfold centeredWeight
  split_ifs with h
  · congr 1
    have hd : n - m ∈ signedPrimeProducts P := by
      rw [mem_signedPrimeProducts_iff, show (n - m).natAbs = (m - n).natAbs by
        rw [← Int.natAbs_neg, neg_sub]]
      exact h.2.2.2.2
    have hpf : (m - n).natAbs.primeFactors =
        Finset.univ.image (fun j : Fin J' => dPrime P (n - m) j) := by
      rw [show (m - n).natAbs = (n - m).natAbs by rw [← Int.natAbs_neg, neg_sub]]
      exact primeFactors_natAbs_eq_image_dPrime hP hd
    rw [hpf, Finset.prod_image]
    intro j₁ _ j₂ _ heq; exact dPrime_inj_j hP hd heq
  · rfl

lemma centeredWeight_eq_right {J' : ℕ} {c : ℕ → ℝ} {P : Fin J' → Finset ℕ}
    {H₀ H V : ℝ} (hP : PrimeFamily P H₀ H V) (Y : Set ℤ) (I : Finset ℤ) {m n : ℤ}
    (hmI : m ∈ I) (hnI : n ∈ I) (hmY : m ∈ Y) (hnY : n ∈ Y)
    (hd : n - m ∈ signedPrimeProducts P) :
    centeredWeight c P Y I m n =
      c (n - m).natAbs * ∏ j : Fin J', centeredFactor (dPrime P (n - m) j) n := by
  have habs : (m - n).natAbs = (n - m).natAbs := by rw [← Int.natAbs_neg, neg_sub]
  have hcond : m ∈ I ∧ n ∈ I ∧ m ∈ Y ∧ n ∈ Y ∧ (m - n).natAbs ∈ primeProducts P :=
    ⟨hmI, hnI, hmY, hnY, habs ▸ mem_signedPrimeProducts_iff.mp hd⟩
  unfold centeredWeight
  rw [ite_eq_left hcond, habs]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hdvd : (dPrime P (n - m) j : ℤ) ∣ n - m :=
    Int.natCast_dvd.mpr (prime_dvd_natAbs_unique hP hd j).2.1
  exact centeredFactor_min_eq_right hdvd

lemma abs_prod_centeredFactor_le_one {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : ℤ} (hd : d ∈ signedPrimeProducts P) (n : ℤ) :
    |∏ j : Fin J', centeredFactor (dPrime P d j) n| ≤ 1 := by
  rw [Finset.abs_prod]
  have hgen : ∀ s : Finset (Fin J'), ∏ j ∈ s, |centeredFactor (dPrime P d j) n| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_le := abs_centeredFactor_le_one (dPrime_prime hP hd a).one_lt.le n
      have hnn : 0 ≤ ∏ j ∈ s, |centeredFactor (dPrime P d j) n| :=
        Finset.prod_nonneg fun _ _ => abs_nonneg _
      nlinarith [abs_nonneg (centeredFactor (dPrime P d a) n)]
  exact hgen Finset.univ

lemma abs_centeredWeight_le_one {J' : ℕ} {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {P : Fin J' → Finset ℕ} {H₀ H V : ℝ} (hP : PrimeFamily P H₀ H V)
    (Y : Set ℤ) (I : Finset ℤ) (m n : ℤ) :
    |centeredWeight c P Y I m n| ≤ 1 := by
  unfold centeredWeight
  split_ifs with h
  · rw [abs_mul]
    have hd : n - m ∈ signedPrimeProducts P := by
      rw [mem_signedPrimeProducts_iff, show (n - m).natAbs = (m - n).natAbs by
        rw [← Int.natAbs_neg, neg_sub]]
      exact h.2.2.2.2
    have hp := abs_prod_centeredFactor_le_one hP hd (min m n)
    nlinarith [hc (m - n).natAbs, abs_nonneg (c (m - n).natAbs),
      abs_nonneg (∏ j : Fin J', centeredFactor (dPrime P (n - m) j) (min m n))]
  · simp

/-! ## Part 2: Weighted Graph, Non-Backtracking Operator `M`, & Pilatte Lemma A.2 -/

/-- Prime-product oriented edge set `E⃗_D(I) := {(x, y) ∈ I × I : y - x ∈ ±D}` for `G_Y`. -/
def primeDirEdges {J' : ℕ} (P : Fin J' → Finset ℕ) (I : Finset ℤ) : Finset (ℤ × ℤ) :=
  (I ×ˢ I).filter fun e => e.2 - e.1 ∈ signedPrimeProducts P

/-- Type of oriented edges in a finite directed edge set `E`. -/
abbrev DirEdge (E : Finset (ℤ × ℤ)) := {e : ℤ × ℤ // e ∈ E}

/-- Weighted adjacency matrix `A` on `I` (`Definition 4.4`). -/
def adjMatrix (I : Finset ℤ) (w : ℤ → ℤ → ℝ) : Matrix {x : ℤ // x ∈ I} {x : ℤ // x ∈ I} ℝ :=
  fun m n => w m.1 n.1

/-- Non-backtracking operator `M` on oriented edges `E` (`Definition 4.4`):
`(M)_{(y,z), (x,y')} = w(y, z)` if `y' = y` and `z ≠ x`, else `0`. -/
def nbMatrix (E : Finset (ℤ × ℤ)) (w : ℤ → ℤ → ℝ) : Matrix (DirEdge E) (DirEdge E) ℝ :=
  fun e₂ e₁ => if e₁.1.2 = e₂.1.1 ∧ e₂.1.2 ≠ e₁.1.1 then w e₂.1.1 e₂.1.2 else 0

/-- Predicate for a non-backtracking `k`-step walk `x : Fin (k + 2) → ℤ` in `E`
(`x 0 = x_{-1}, x 1 = x_0, ..., x (k+1) = x_k`). -/
def IsNBWalk (E : Finset (ℤ × ℤ)) (k : ℕ) (x : Fin (k + 2) → ℤ) : Prop :=
  (∀ i : Fin (k + 1), (x i.castSucc, x i.succ) ∈ E) ∧
  (∀ i : Fin k, x i.castSucc.castSucc ≠ x i.succ.succ)

/-- Finite set of non-backtracking `k`-step walks from oriented edge `e₀` to `ek`. -/
def nbWalks (I : Finset ℤ) (E : Finset (ℤ × ℤ)) (k : ℕ)
    (e₀ ek : DirEdge E) : Finset (Fin (k + 2) → ℤ) :=
  (Fintype.piFinset (fun _ : Fin (k + 2) => I)).filter fun x =>
    IsNBWalk E k x ∧
    x 0 = e₀.1.1 ∧ x 1 = e₀.1.2 ∧
    x ⟨k, by omega⟩ = ek.1.1 ∧ x ⟨k + 1, by omega⟩ = ek.1.2

lemma nbMatrix_pow_apply {I : Finset ℤ} {E : Finset (ℤ × ℤ)}
    (hE : ∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I) (w : ℤ → ℤ → ℝ) :
    ∀ k : ℕ, 1 ≤ k → ∀ e₀ ek : DirEdge E,
      (nbMatrix E w ^ k) ek e₀ =
        ∑ x ∈ nbWalks I E k e₀ ek, ∏ i : Fin k, w (x i.succ.castSucc) (x i.succ.succ) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro e₀ e₁
    rw [pow_one]
    unfold nbMatrix
    split_ifs with h
    · let x₀ : Fin 3 → ℤ := fun i =>
        if i.1 = 0 then e₀.1.1 else if i.1 = 1 then e₀.1.2 else e₁.1.2
      have hx₀_mem : x₀ ∈ nbWalks I E 1 e₀ e₁ := by
        rw [nbWalks, mem_filter]
        have he₀I := hE e₀.1 e₀.2
        have he₁I := hE e₁.1 e₁.2
        refine ⟨Fintype.mem_piFinset.mpr fun i => ?_, ⟨fun i => ?_, fun i => ?_⟩,
          rfl, rfl, h.1, rfl⟩
        · fin_cases i <;> simp [x₀, he₀I.1, he₀I.2, he₁I.2]
        · fin_cases i
          · simp [x₀]
          · simp [x₀, h.1]
        · fin_cases i; simpa [x₀] using h.2.symm
      have hsing : nbWalks I E 1 e₀ e₁ = {x₀} := by
        ext x; simp only [mem_singleton]
        constructor
        · intro hx
          have hxm := (mem_filter.mp hx).2
          funext i; fin_cases i
          · exact hxm.2.1
          · exact hxm.2.2.1
          · exact hxm.2.2.2.2
        · rintro rfl; exact hx₀_mem
      rw [hsing, sum_singleton]; simp [x₀, h.1]
    · have hemp : nbWalks I E 1 e₀ e₁ = ∅ := by
        ext x; simp only [notMem_empty, iff_false]
        intro hx
        obtain ⟨_, ⟨_, hnb⟩, hx0, hx1, hx1', hx2⟩ := mem_filter.mp hx
        apply h
        refine ⟨hx1.symm.trans hx1', ?_⟩
        have h02 := hnb 0
        have h0 : (0 : Fin 1).castSucc.castSucc = 0 := rfl
        have h2 : (0 : Fin 1).succ.succ = ⟨2, by omega⟩ := rfl
        rw [h0, h2, hx0, hx2] at h02; exact h02.symm
      rw [hemp, sum_empty]
  | succ k hk ih =>
    intro e₀ e₂
    rw [pow_succ', Matrix.mul_apply]
    have hstep : ∑ e₁ : DirEdge E, nbMatrix E w e₂ e₁ * (nbMatrix E w ^ k) e₁ e₀ =
        ∑ e₁ ∈ Finset.univ.filter (fun e₁ : DirEdge E => e₁.1.2 = e₂.1.1 ∧ e₂.1.2 ≠ e₁.1.1),
          ∑ x ∈ nbWalks I E k e₀ e₁,
            w e₂.1.1 e₂.1.2 * ∏ i : Fin k, w (x i.succ.castSucc) (x i.succ.succ) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun e₁ : DirEdge E => e₁.1.2 = e₂.1.1 ∧ e₂.1.2 ≠ e₁.1.1)
        (fun e₁ => nbMatrix E w e₂ e₁ * (nbMatrix E w ^ k) e₁ e₀)).symm
      rw [hsplit]
      have hzero : ∑ e₁ ∈ Finset.univ.filter
          (fun e₁ : DirEdge E => ¬ (e₁.1.2 = e₂.1.1 ∧ e₂.1.2 ≠ e₁.1.1)),
          nbMatrix E w e₂ e₁ * (nbMatrix E w ^ k) e₁ e₀ = 0 :=
        sum_eq_zero fun e₁ he₁ => by simp [nbMatrix, (mem_filter.mp he₁).2]
      rw [hzero, add_zero]
      refine sum_congr rfl fun e₁ he₁ => ?_
      rw [nbMatrix, ite_eq_left (mem_filter.mp he₁).2, ih e₀ e₁, Finset.mul_sum]
    rw [hstep]
    rw [Finset.sum_sigma' (Finset.univ.filter (fun e₁ : DirEdge E => e₁.1.2 = e₂.1.1 ∧ e₂.1.2 ≠ e₁.1.1))
      (fun e₁ => nbWalks I E k e₀ e₁)
      (fun _ x => w e₂.1.1 e₂.1.2 * ∏ i : Fin k, w (x i.succ.castSucc) (x i.succ.succ))]
    refine Finset.sum_bij (fun p _ => Fin.snoc p.2 e₂.1.2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨he₁_f, hx_f⟩ := mem_sigma.mp hp
      have ⟨hconn, hnb_end⟩ := (mem_filter.mp he₁_f).2
      obtain ⟨hI_p, ⟨hedges, hnb⟩, hx0, hx1, hxk, hxk1⟩ := mem_filter.mp hx_f
      have hI := Fintype.mem_piFinset.mp hI_p
      have he₂I : e₂.1.2 ∈ I := (hE e₂.1 e₂.2).2
      rw [nbWalks, mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr fun i => ?_, ⟨fun i => ?_, fun i => ?_⟩, ?_, ?_, ?_, ?_⟩
      · refine Fin.lastCases (by simpa [Fin.snoc_last] using he₂I)
          (fun j => by simpa [Fin.snoc_castSucc] using hI j) i
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · have hlast : (Fin.snoc (α := fun _ => ℤ) p.2 e₂.1.2 (Fin.last (k + 1)).castSucc,
              Fin.snoc (α := fun _ => ℤ) p.2 e₂.1.2 (Fin.last (k + 1)).succ) = e₂.1 := by
            rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
            exact Prod.ext (hxk1.trans hconn) rfl
          rw [hlast]; exact e₂.2
        · have h1 : Fin.snoc (α := fun _ => ℤ) p.2 e₂.1.2 j.castSucc.castSucc = p.2 j.castSucc :=
            Fin.snoc_castSucc _ _ _
          have h2 : Fin.snoc (α := fun _ => ℤ) p.2 e₂.1.2 j.castSucc.succ = p.2 j.succ := by
            rw [Fin.succ_castSucc, Fin.snoc_castSucc]
          rw [h1, h2]; exact hedges j
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · have h1 : Fin.snoc (α := fun _ => ℤ) p.2 e₂.1.2 (Fin.last k).castSucc.castSucc =
              p.2 ⟨k, by omega⟩ := by
            rw [Fin.snoc_castSucc]; rfl
          have h2 : Fin.snoc (α := fun _ => ℤ) p.2 e₂.1.2 (Fin.last k).succ.succ = e₂.1.2 := by
            rw [Fin.succ_last, Fin.succ_last, Fin.snoc_last]
          rw [h1, h2, hxk]; exact hnb_end.symm
        · have h1 : Fin.snoc (α := fun _ => ℤ) p.2 e₂.1.2 j.castSucc.castSucc.castSucc =
              p.2 j.castSucc.castSucc := Fin.snoc_castSucc _ _ _
          have h2 : Fin.snoc (α := fun _ => ℤ) p.2 e₂.1.2 j.castSucc.succ.succ = p.2 j.succ.succ := by
            rw [Fin.succ_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          rw [h1, h2]; exact hnb j
      · have h0 : (0 : Fin (k + 3)) = (0 : Fin (k + 2)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc]; exact hx0
      · have h1 : (1 : Fin (k + 3)) = (1 : Fin (k + 2)).castSucc := Fin.ext (by simp)
        rw [h1, Fin.snoc_castSucc]; exact hx1
      · have hk1 : (⟨k + 1, by omega⟩ : Fin (k + 3)) = (⟨k + 1, by omega⟩ : Fin (k + 2)).castSucc := rfl
        rw [hk1, Fin.snoc_castSucc]; exact hxk1.trans hconn
      · exact Fin.snoc_last (α := fun _ => ℤ) e₂.1.2 p.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have hx : p₁.2 = p₂.2 := by
        funext i; simpa [Fin.snoc_castSucc] using congrFun heq i.castSucc
      have hm₁ := (mem_filter.mp (mem_sigma.mp hp₁).2).2
      have hm₂ := (mem_filter.mp (mem_sigma.mp hp₂).2).2
      have he1 : p₁.1 = p₂.1 := Subtype.ext (Prod.ext
        (hm₁.2.2.2.1.symm.trans (by rw [hx]; exact hm₂.2.2.2.1))
        (hm₁.2.2.2.2.symm.trans (by rw [hx]; exact hm₂.2.2.2.2)))
      rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
      dsimp only at he1 hx; subst he1; subst hx; rfl
    · intro y hy
      obtain ⟨hyI_p, ⟨hyedges, hynb⟩, hy0, hy1, hyk1, hyk2⟩ := mem_filter.mp hy
      have hyI := Fintype.mem_piFinset.mp hyI_p
      let e₁ : DirEdge E := ⟨(y ⟨k, by omega⟩, y ⟨k + 1, by omega⟩), hyedges ⟨k, by omega⟩⟩
      let x : Fin (k + 2) → ℤ := fun i => y i.castSucc
      refine ⟨⟨e₁, x⟩, ?_, ?_⟩
      · refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨hyk1, ?_⟩⟩,
          mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hyI i.castSucc,
            ⟨fun i => hyedges i.castSucc, fun i => hynb i.castSucc⟩, hy0, hy1, rfl, rfl⟩⟩
        have hlast := hynb (Fin.last k)
        have h1 : (Fin.last k : Fin (k + 1)).castSucc.castSucc = ⟨k, by omega⟩ := rfl
        have h2 : (Fin.last k : Fin (k + 1)).succ.succ = ⟨k + 2, by omega⟩ := rfl
        rw [h1, h2, hyk2] at hlast; exact hlast.symm
      · funext i
        refine Fin.lastCases (by simp [Fin.snoc_last]; exact hyk2.symm)
          (fun j => by simp [Fin.snoc_castSucc, x]) i
    · intro p hp
      have he₁_f := (mem_filter.mp (mem_sigma.mp hp).1).2
      have hx_f := (mem_filter.mp (mem_sigma.mp hp).2).2
      rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : Fin.snoc (α := fun _ => ℤ) p.2 e₂.1.2 i.castSucc.succ.castSucc =
            p.2 i.succ.castSucc := by rw [Fin.succ_castSucc, Fin.snoc_castSucc]
        have h2 : Fin.snoc (α := fun _ => ℤ) p.2 e₂.1.2 i.castSucc.succ.succ =
            p.2 i.succ.succ := by rw [Fin.succ_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        rw [h1, h2]
      · rw [Fin.succ_last, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        have hlast : (Fin.last k.succ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := rfl
        rw [hlast, hx_f.2.2.2.2, he₁_f.1]

/-- Closed `2K`-walk set appearing in Pilatte `Lemma A.2` (`z : Fin (2K + 2) → ℤ`, indexing
`z 0 = x_{-1}, z 1 = x_0, ..., z (2K + 1) = x_{2K}`). -/
def closedNBWalks2K (I : Finset ℤ) (E : Finset (ℤ × ℤ)) (K : ℕ) : Finset (Fin (2 * K + 2) → ℤ) :=
  (Fintype.piFinset (fun _ : Fin (2 * K + 2) => I)).filter fun z =>
    IsNBWalk E K (fun i => z ⟨i.1, by omega⟩) ∧
    IsNBWalk E K (fun i => if h0 : i.1 = 0 then z 0 else z ⟨2 * K + 2 - i.1, by omega⟩) ∧
    z 1 = z ⟨2 * K + 1, by omega⟩ ∧
    (∀ h : K + 2 < 2 * K + 2, z ⟨K, by omega⟩ = z ⟨K + 2, h⟩)

/-- **Pilatte Lemma A.2:** Exact closed-walk expansion of `Tr((M^K)ᵀ M^K)` for any weighted graph
`(I, E, w)` with symmetric weight `w`. -/
theorem trace_nbMatrix_pow_transpose_mul {I : Finset ℤ} {E : Finset (ℤ × ℤ)}
    (hE : ∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I) {w : ℤ → ℤ → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) {K : ℕ} (hK : 1 ≤ K) :
    Matrix.trace ((nbMatrix E w ^ K)ᵀ * (nbMatrix E w ^ K)) =
      ∑ z ∈ closedNBWalks2K I E K,
        ∏ i : Fin (2 * K), w (z ⟨i.1 + 1, by omega⟩) (z ⟨i.1 + 2, by omega⟩) := by
  have htr : Matrix.trace ((nbMatrix E w ^ K)ᵀ * (nbMatrix E w ^ K)) =
      ∑ e₀ : DirEdge E, ∑ eK : DirEdge E,
        ((nbMatrix E w ^ K) eK e₀) * ((nbMatrix E w ^ K) eK e₀) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [htr]
  have hexp : ∑ e₀ : DirEdge E, ∑ eK : DirEdge E,
        ((nbMatrix E w ^ K) eK e₀) * ((nbMatrix E w ^ K) eK e₀) =
      ∑ p ∈ (Finset.univ : Finset (DirEdge E × DirEdge E)).sigma
          (fun ee => nbWalks I E K ee.1 ee.2 ×ˢ nbWalks I E K ee.1 ee.2),
        (∏ i : Fin K, w (p.2.1 i.succ.castSucc) (p.2.1 i.succ.succ)) *
        (∏ i : Fin K, w (p.2.2 i.succ.castSucc) (p.2.2 i.succ.succ)) := by
    rw [Finset.sum_sigma (Finset.univ : Finset (DirEdge E × DirEdge E))
      (fun ee => nbWalks I E K ee.1 ee.2 ×ˢ nbWalks I E K ee.1 ee.2)
      (fun p => (∏ i : Fin K, w (p.2.1 i.succ.castSucc) (p.2.1 i.succ.succ)) *
        (∏ i : Fin K, w (p.2.2 i.succ.castSucc) (p.2.2 i.succ.succ)))]
    rw [← Fintype.sum_prod_type']
    refine sum_congr rfl fun ee _ => ?_
    rw [nbMatrix_pow_apply hE w K hK ee.1 ee.2, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hexp]
  let stitch : (Fin (K + 2) → ℤ) → (Fin (K + 2) → ℤ) → (Fin (2 * K + 2) → ℤ) :=
    fun x y i => if h : i.1 ≤ K + 1 then x ⟨i.1, by omega⟩ else y ⟨2 * K + 2 - i.1, by omega⟩
  refine Finset.sum_bij (fun p _ => stitch p.2.1 p.2.2) ?_ ?_ ?_ ?_
  · intro p hp
    have ⟨hx_f, hy_f⟩ := mem_product.mp (mem_sigma.mp hp).2
    obtain ⟨hxI_p, hxnb, hx0, hx1, hxk, hxk1⟩ := mem_filter.mp hx_f
    obtain ⟨hyI_p, hynb, hy0, hy1, hyk, hyk1⟩ := mem_filter.mp hy_f
    have hxI := Fintype.mem_piFinset.mp hxI_p
    have hyI := Fintype.mem_piFinset.mp hyI_p
    have hfwd : (fun i : Fin (K + 2) => stitch p.2.1 p.2.2 ⟨i.1, by omega⟩) = p.2.1 := by
      funext i; dsimp only [stitch]; rw [dite_eq_left (by omega)]
    have hbwd : (fun i : Fin (K + 2) =>
        if h0 : i.1 = 0 then stitch p.2.1 p.2.2 0
        else stitch p.2.1 p.2.2 ⟨2 * K + 2 - i.1, by omega⟩) = p.2.2 := by
      funext i; dsimp only [stitch]
      by_cases h0 : i.1 = 0
      · rw [dite_eq_left h0, dite_eq_left (by simp)]
        have hi0 : i = 0 := Fin.ext h0
        rw [hi0]; exact hx0.trans hy0.symm
      · rw [dite_eq_right h0]
        by_cases hle : 2 * K + 2 - i.1 ≤ K + 1
        · rw [dite_eq_left hle]
          have hiK1 : i = ⟨K + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx : (⟨2 * K + 2 - i.1, by omega⟩ : Fin (K + 2)) = ⟨K + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, hiK1]; exact hxk1.trans hyk1.symm
        · rw [dite_eq_right hle]
          exact congrArg p.2.2 (Fin.ext (by dsimp; omega))
    rw [closedNBWalks2K, mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun i => ?_, by rwa [hfwd], by rwa [hbwd], ?_, fun h => ?_⟩
    · dsimp only [stitch]; split_ifs with h
      · exact hxI ⟨i.1, by omega⟩
      · exact hyI ⟨2 * K + 2 - i.1, by omega⟩
    · dsimp only [stitch]
      have h1val : (1 : Fin (2 * K + 2)).1 = 1 := by simp
      rw [dite_eq_left (by rw [h1val]; omega), dite_eq_right (by omega)]
      have h1 : (⟨(1 : Fin (2 * K + 2)).1, by omega⟩ : Fin (K + 2)) = 1 := Fin.ext (by simp)
      have h2 : (⟨2 * K + 2 - (2 * K + 1), by omega⟩ : Fin (K + 2)) = 1 := Fin.ext (by simp)
      rw [h1, h2, hx1, hy1]
    · dsimp only [stitch]
      rw [dite_eq_left (by omega), dite_eq_right (by omega)]
      have h2 : (⟨2 * K + 2 - (K + 2), by omega⟩ : Fin (K + 2)) = ⟨K, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h2, hxk, hyk]
  · intro p₁ hp₁ p₂ hp₂ heq
    have ⟨hx₁, hy₁⟩ := mem_product.mp (mem_sigma.mp hp₁).2
    have ⟨hx₂, hy₂⟩ := mem_product.mp (mem_sigma.mp hp₂).2
    have mx₁ := (mem_filter.mp hx₁).2; have my₁ := (mem_filter.mp hy₁).2
    have mx₂ := (mem_filter.mp hx₂).2; have my₂ := (mem_filter.mp hy₂).2
    have hx : p₁.2.1 = p₂.2.1 := by
      funext i
      simpa [stitch, show i.1 ≤ K + 1 by omega] using congrFun heq ⟨i.1, by omega⟩
    have hy : p₁.2.2 = p₂.2.2 := by
      funext i
      by_cases hi0 : i.1 = 0
      · have : i = 0 := Fin.ext hi0
        rw [this, my₁.2.1, my₂.2.1, ← mx₁.2.1, ← mx₂.2.1, hx]
      · by_cases hiK1 : i.1 = K + 1
        · have : i = ⟨K + 1, by omega⟩ := Fin.ext hiK1
          rw [this, my₁.2.2.2.2, my₂.2.2.2.2, ← mx₁.2.2.2.2, ← mx₂.2.2.2.2, hx]
        · have h := congrFun heq ⟨2 * K + 2 - i.1, by omega⟩
          dsimp only [stitch] at h
          rw [dite_eq_right (by omega), dite_eq_right (by omega)] at h
          have hidx : (⟨2 * K + 2 - (2 * K + 2 - i.1), by omega⟩ : Fin (K + 2)) = i :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at h
    have he₀ : p₁.1.1 = p₂.1.1 := Subtype.ext (Prod.ext
      (mx₁.2.1.symm.trans (by rw [hx]; exact mx₂.2.1))
      (mx₁.2.2.1.symm.trans (by rw [hx]; exact mx₂.2.2.1)))
    have heK : p₁.1.2 = p₂.1.2 := Subtype.ext (Prod.ext
      (mx₁.2.2.2.1.symm.trans (by rw [hx]; exact mx₂.2.2.2.1))
      (mx₁.2.2.2.2.symm.trans (by rw [hx]; exact mx₂.2.2.2.2)))
    rcases p₁ with ⟨ee₁, xy₁⟩; rcases p₂ with ⟨ee₂, xy₂⟩
    dsimp only at he₀ heK hx hy
    have hee : ee₁ = ee₂ := Prod.ext he₀ heK
    subst hee; congr 1; exact Prod.ext hx hy
  · intro z hz
    obtain ⟨hzI_p, hfwd, hbwd, hz1, hzk⟩ := mem_filter.mp hz
    have hzI := Fintype.mem_piFinset.mp hzI_p
    let x : Fin (K + 2) → ℤ := fun i => z ⟨i.1, by omega⟩
    let y : Fin (K + 2) → ℤ := fun i => if h0 : i.1 = 0 then z 0 else z ⟨2 * K + 2 - i.1, by omega⟩
    let e₀ : DirEdge E := ⟨(z 0, z 1), hfwd.1 0⟩
    let eK : DirEdge E := ⟨(z ⟨K, by omega⟩, z ⟨K + 1, by omega⟩), hfwd.1 ⟨K, by omega⟩⟩
    refine ⟨⟨(e₀, eK), (x, y)⟩, ?_, ?_⟩
    · refine mem_sigma.mpr ⟨mem_univ _, mem_product.mpr ⟨?_, ?_⟩⟩
      · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hzI _, hfwd, rfl, ?_, rfl, rfl⟩
        exact congrArg z (Fin.ext (by simp))
      · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by dsimp only [y]; split_ifs <;> exact hzI _,
          hbwd, rfl, ?_, ?_, ?_⟩
        · dsimp only [y, e₀]
          have h1val : (1 : Fin (K + 2)).1 = 1 := by simp
          rw [dite_eq_right (by rw [h1val]; omega)]
          have h1 : (⟨2 * K + 2 - (1 : Fin (K + 2)).1, by omega⟩ : Fin (2 * K + 2)) =
              ⟨2 * K + 1, by omega⟩ := Fin.ext (by
            change 2 * K + 2 - (1 : Fin (K + 2)).1 = 2 * K + 1
            rw [h1val]; omega)
          rw [h1]; exact hz1.symm
        · dsimp only [y, eK]
          rw [dite_eq_right (by omega)]
          have h2 : (⟨2 * K + 2 - K, by omega⟩ : Fin (2 * K + 2)) = ⟨K + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h2]; exact (hzk (by omega)).symm
        · dsimp only [y, eK]
          rw [dite_eq_right (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
    · funext i; dsimp only [stitch, x, y]
      split_ifs with h1 h2
      · rfl
      · omega
      · congr 1; exact Fin.ext (by dsimp; omega)
  · intro p hp
    have ⟨hx_f, hy_f⟩ := mem_product.mp (mem_sigma.mp hp).2
    have mx := (mem_filter.mp hx_f).2; have my := (mem_filter.mp hy_f).2
    have hsplit : (∏ i : Fin (2 * K),
          w (stitch p.2.1 p.2.2 ⟨i.1 + 1, by omega⟩) (stitch p.2.1 p.2.2 ⟨i.1 + 2, by omega⟩)) =
        (∏ i : Fin K,
          w (stitch p.2.1 p.2.2 ⟨i.1 + 1, by omega⟩) (stitch p.2.1 p.2.2 ⟨i.1 + 2, by omega⟩)) *
        (∏ i : Fin K,
          w (stitch p.2.1 p.2.2 ⟨K + i.1 + 1, by omega⟩)
            (stitch p.2.1 p.2.2 ⟨K + i.1 + 2, by omega⟩)) := by
      rw [show (Finset.univ : Finset (Fin (2 * K))) =
          Finset.univ.filter (fun i : Fin (2 * K) => i.1 < K) ∪
          Finset.univ.filter (fun i : Fin (2 * K) => K ≤ i.1) by
        ext i; simp [lt_or_ge]]
      rw [Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
      congr 1
      · refine Finset.prod_bij (fun i hi => (⟨i.1, (mem_filter.mp hi).2⟩ : Fin K)) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
        · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩
        · intro _ _; rfl
      · refine Finset.prod_bij (fun i hi => (⟨i.1 - K, by
            have := (mem_filter.mp hi).2; omega⟩ : Fin K)) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 := (mem_filter.mp hi₁).2; have h2 := (mem_filter.mp hi₂).2
          exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro j _; exact ⟨⟨K + j.1, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩
        · intro i hi
          have h1 := (mem_filter.mp hi).2
          congr 2 <;> exact Fin.ext (by dsimp; omega)
    rw [hsplit]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [stitch]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]; rfl
    · refine Finset.prod_bij (fun j _ => (⟨K - 1 - j.1, by omega⟩ : Fin K)) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j _; exact ⟨⟨K - 1 - j.1, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro j _
        dsimp only [stitch]
        have hjlt : j.1 < K := j.2
        have hgt2 : ¬ (K + (K - 1 - j.1) + 2 ≤ K + 1) := by omega
        rw [dite_eq_right hgt2]
        by_cases hj : j.1 = K - 1
        · have hle1 : K + (K - 1 - j.1) + 1 ≤ K + 1 := by omega
          rw [dite_eq_left hle1, hw_symm]
          have h1 : (⟨K + (K - 1 - j.1) + 1, by omega⟩ : Fin (K + 2)) = ⟨K + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 : (⟨2 * K + 2 - (K + (K - 1 - j.1) + 2), by omega⟩ : Fin (K + 2)) =
              ⟨K, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1, h2, mx.2.2.2.2, ← my.2.2.2.2]
          have h3 : (⟨K, by omega⟩ : Fin (K + 2)) = j.succ.castSucc := Fin.ext (by dsimp; omega)
          have h4 : (⟨K + 1, by omega⟩ : Fin (K + 2)) = j.succ.succ := Fin.ext (by dsimp; omega)
          rw [h3, h4]
        · have hgt1 : ¬ (K + (K - 1 - j.1) + 1 ≤ K + 1) := by omega
          rw [dite_eq_right hgt1, hw_symm]
          have h1 : (⟨2 * K + 2 - (K + (K - 1 - j.1) + 2), by omega⟩ : Fin (K + 2)) =
              j.succ.castSucc := Fin.ext (by dsimp; omega)
          have h2 : (⟨2 * K + 2 - (K + (K - 1 - j.1) + 1), by omega⟩ : Fin (K + 2)) =
              j.succ.succ := Fin.ext (by dsimp; omega)
          rw [h1, h2]

/-- Concrete non-vacuity witness for `centeredWeight_symm` and `abs_centeredWeight_le_one`. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3}
    centeredWeight (fun _ => -1) P Set.univ (Finset.Icc 1 10) 3 6 =
      centeredWeight (fun _ => -1) P Set.univ (Finset.Icc 1 10) 6 3 ∧
    |centeredWeight (fun _ => -1) P Set.univ (Finset.Icc 1 10) 3 6| ≤ 1 := by
  refine ⟨centeredWeight_symm _ _ _ _ _ _, ?_⟩
  have hP : PrimeFamily (J' := 1) (fun _ => ({3} : Finset ℕ)) 2 5 1 :=
    ⟨fun _ p hp => by simp at hp; subst hp; exact ⟨by decide, by norm_num, by norm_num⟩,
     fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
     fun _ => by simp; norm_num⟩
  exact abs_centeredWeight_le_one (fun _ => by norm_num) hP Set.univ (Finset.Icc 1 10) 3 6

end

end BallotBessel.PilatteWalks
