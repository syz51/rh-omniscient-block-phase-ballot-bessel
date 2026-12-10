/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.WeightedGraphAndNB
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-Dimensional Weighted Ihara–Bass Formula (`Pilatte` §4.2, Proposition 4.5)

Pure-Mathlib (`Bucket B = 0`) algebraic proof of Pilatte Proposition 4.5 for any finite weighted
undirected graph `(I, E, w)` over a field `𝕜` (in particular `ℝ` and `ℂ`), via the exact
factorization `1 - u • M = (1 + u • J_w) * (1 - u • K_u * S * T)` and the Weinstein–Aronszajn
identity `Matrix.det_one_sub_mul_comm`:
`det(1 - u • M) = (∏_{e ∈ E⁺} (1 - u² w(e)²)) * det(1 - u • A + u² • (D_u - O_u))`.

Also provides:
- `iharaB`: the deformed symmetric matrix `A - u • (D_u - O_u)` (Hermitian for real `|u| < 1`, `|w| ≤ 1`),
- `ihara_bass_primeGraph`: direct instantiation on `primeDirEdges P I` and `centeredWeight c P Y I`,
- `det_one_sub_nbMatrix_eq_prod_eigs`: exact factorization
  `det(1 - u • M) = (∏ i, (1 - u * λ_i(B(u)))) * ∏_{e ∈ E⁺} (1 - u² w(e)²)` for Lemma 4.15.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical Matrix
open Finset Matrix BallotBessel.PilatteWalks

noncomputable section

/-! ## Part 1: Weighted Ihara–Bass Operators & Block Factorization -/

section FieldIharaBass

variable {α : Type*} [LinearOrder α] {𝕜 : Type*} [Field 𝕜]

/-- Canonical positive-orientation edge set `E⁺ := {e ∈ E : e.1 < e.2}` representing undirected
edges of a symmetric loopless directed edge set `E`. -/
def posEdges (E : Finset (α × α)) : Finset (α × α) :=
  E.filter fun e => e.1 < e.2

/-- General weighted adjacency matrix `A` on vertex finset `I` over field `𝕜`. -/
def adjMatrixK (I : Finset α) (w : α → α → 𝕜) :
    Matrix {x : α // x ∈ I} {x : α // x ∈ I} 𝕜 :=
  fun m n => w m.1 n.1

/-- General weighted non-backtracking matrix `M` on directed edges `E` over field `𝕜`. -/
def nbMatrixK (E : Finset (α × α)) (w : α → α → 𝕜) :
    Matrix {e : α × α // e ∈ E} {e : α × α // e ∈ E} 𝕜 :=
  fun e₂ e₁ => if e₁.1.2 = e₂.1.1 ∧ e₂.1.2 ≠ e₁.1.1 then w e₂.1.1 e₂.1.2 else 0

/-- Diagonal Ihara–Bass deformation operator `D_u` (`Pilatte` Eq. (17)):
`(D_u)_{x, x} = ∑_{y ∈ I} w(x, y)² / (1 - u² w(x, y)²)`. -/
def iharaD (I : Finset α) (w : α → α → 𝕜) (u : 𝕜) :
    Matrix {x : α // x ∈ I} {x : α // x ∈ I} 𝕜 :=
  fun x y => if x = y then ∑ z ∈ I, w x.1 z ^ 2 / (1 - u ^ 2 * w x.1 z ^ 2) else 0

/-- Off-diagonal Ihara–Bass deformation operator `O_u` (`Pilatte` Eq. (17)):
`(O_u)_{x, y} = u * w(x, y)³ / (1 - u² w(x, y)²)`. -/
def iharaO (I : Finset α) (w : α → α → 𝕜) (u : 𝕜) :
    Matrix {x : α // x ∈ I} {x : α // x ∈ I} 𝕜 :=
  fun x y => u * w x.1 y.1 ^ 3 / (1 - u ^ 2 * w x.1 y.1 ^ 2)

/-- Deformed adjacency matrix `B(u) := A - u • (D_u - O_u)`, so that
`1 - u • A + u² • (D_u - O_u) = 1 - u • B(u)`. -/
def iharaB (I : Finset α) (w : α → α → 𝕜) (u : 𝕜) :
    Matrix {x : α // x ∈ I} {x : α // x ∈ I} 𝕜 :=
  adjMatrixK I w - u • (iharaD I w u - iharaO I w u)

/-- Weighted start incidence matrix `S : E → V`, `S_{(y, z), v} = δ_{y, v} w(y, z)`. -/
def incStart (I : Finset α) (E : Finset (α × α)) (w : α → α → 𝕜) :
    Matrix {e : α × α // e ∈ E} {x : α // x ∈ I} 𝕜 :=
  fun e v => if e.1.1 = v.1 then w e.1.1 e.1.2 else 0

/-- Target incidence matrix `T : V → E`, `T_{v, (x, y)} = δ_{v, y}`. -/
def incTarget (I : Finset α) (E : Finset (α × α)) :
    Matrix {x : α // x ∈ I} {e : α × α // e ∈ E} 𝕜 :=
  fun v e => if v.1 = e.1.2 then 1 else 0

/-- Weighted edge-reversal operator `J_w : E → E`, `(J_w)_{e₂, e₁} = w(e₂)` if `e₂ = rev e₁`. -/
def revWeight (E : Finset (α × α)) (w : α → α → 𝕜) :
    Matrix {e : α × α // e ∈ E} {e : α × α // e ∈ E} 𝕜 :=
  fun e₂ e₁ => if e₂.1 = (e₁.1.2, e₁.1.1) then w e₂.1.1 e₂.1.2 else 0

/-- Explicit inverse `K_u` of `1 + u • J_w` when `1 - u² w(e)² ≠ 0` on `E`. -/
def revWeightInv (E : Finset (α × α)) (w : α → α → 𝕜) (u : 𝕜) :
    Matrix {e : α × α // e ∈ E} {e : α × α // e ∈ E} 𝕜 :=
  fun e₂ e₁ =>
    if e₂ = e₁ then (1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2)⁻¹
    else if e₂.1 = (e₁.1.2, e₁.1.1) then
      -(u * w e₂.1.1 e₂.1.2) * (1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2)⁻¹
    else 0

/-- Equivalence splitting symmetric loopless `E` into `E⁺ ⊕ E⁺` via orientation. -/
def dirEdgeSplitEquiv {E : Finset (α × α)}
    (hsym : ∀ e ∈ E, (e.2, e.1) ∈ E) (hloop : ∀ e ∈ E, e.1 ≠ e.2) :
    {e : α × α // e ∈ E} ≃ {e : α × α // e ∈ posEdges E} ⊕ {e : α × α // e ∈ posEdges E} where
  toFun e :=
    if h : e.1.1 < e.1.2 then
      Sum.inl ⟨e.1, mem_filter.mpr ⟨e.2, h⟩⟩
    else
      Sum.inr ⟨(e.1.2, e.1.1), mem_filter.mpr ⟨hsym e.1 e.2,
        lt_of_le_of_ne (not_lt.mp h) (hloop e.1 e.2).symm⟩⟩
  invFun s :=
    Sum.elim
      (fun e => ⟨e.1, (mem_filter.mp e.2).1⟩)
      (fun e => ⟨(e.1.2, e.1.1), hsym e.1 (mem_filter.mp e.2).1⟩) s
  left_inv e := by
    dsimp only
    split_ifs with h
    · rfl
    · apply Subtype.ext; ext <;> rfl
  right_inv s := by
    rcases s with e | e
    · have hlt : e.1.1 < e.1.2 := (mem_filter.mp e.2).2
      simp [hlt]
    · have hlt : e.1.1 < e.1.2 := (mem_filter.mp e.2).2
      have hnot : ¬ (e.1.2 < e.1.1) := not_lt.mpr hlt.le
      simp only [Sum.elim_inr, hnot, ↓reduceDIte]

/-- Exact determinant of `1 + u • revWeight E w` as `∏_{e ∈ E⁺} (1 - u² w(e)²)`. -/
lemma det_one_add_revWeight {E : Finset (α × α)}
    (hsym : ∀ e ∈ E, (e.2, e.1) ∈ E) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    {w : α → α → 𝕜} (hw_symm : ∀ x y, w x y = w y x) (u : 𝕜) :
    (1 + u • revWeight E w).det =
      ∏ e ∈ posEdges E, (1 - u ^ 2 * w e.1 e.2 ^ 2) := by
  let eqv := dirEdgeSplitEquiv hsym hloop
  let D : Matrix {e : α × α // e ∈ posEdges E} {e : α × α // e ∈ posEdges E} 𝕜 :=
    Matrix.diagonal (fun e => u * w e.1.1 e.1.2)
  have hsub : (1 + u • revWeight E w).submatrix eqv.symm eqv.symm =
      Matrix.fromBlocks 1 D D 1 := by
    ext r c
    rcases r with e₂ | e₂ <;> rcases c with e₁ | e₁
    · have hlt₂ := (mem_filter.mp e₂.2).2
      have hlt₁ := (mem_filter.mp e₁.2).2
      have hne_rev : e₂.1 ≠ (e₁.1.2, e₁.1.1) := by
        intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp only at h1 h2; exact lt_asymm hlt₂ (h1 ▸ h2 ▸ hlt₁)
      have heq_iff : (⟨e₂.1, (mem_filter.mp e₂.2).1⟩ : {e // e ∈ E}) =
          ⟨e₁.1, (mem_filter.mp e₁.2).1⟩ ↔ e₂ = e₁ := by
        constructor
        · intro h; exact Subtype.ext (congrArg (fun z : {e // e ∈ E} => z.1) h)
        · intro h; exact Subtype.ext (congrArg (fun z : {e // e ∈ posEdges E} => z.1) h)
      simp [eqv, dirEdgeSplitEquiv, revWeight, Matrix.one_apply, hne_rev, heq_iff]
    · have hlt₂ := (mem_filter.mp e₂.2).2
      have hlt₁ := (mem_filter.mp e₁.2).2
      have hne : (⟨e₂.1, (mem_filter.mp e₂.2).1⟩ : {e // e ∈ E}) ≠
          ⟨(e₁.1.2, e₁.1.1), hsym e₁.1 (mem_filter.mp e₁.2).1⟩ := by
        intro h
        have hv : e₂.1 = (e₁.1.2, e₁.1.1) := congrArg Subtype.val h
        have h1 := congrArg Prod.fst hv; have h2 := congrArg Prod.snd hv
        dsimp only at h1 h2; exact lt_asymm hlt₂ (h1 ▸ h2 ▸ hlt₁)
      have hrev_iff : e₂.1 = e₁.1 ↔ e₂ = e₁ := by
        constructor <;> intro h
        · exact Subtype.ext h
        · exact congrArg Subtype.val h
      simp [eqv, dirEdgeSplitEquiv, revWeight, D, Matrix.diagonal_apply, hne, hrev_iff]
    · have hlt₂ := (mem_filter.mp e₂.2).2
      have hlt₁ := (mem_filter.mp e₁.2).2
      have hne : (⟨(e₂.1.2, e₂.1.1), hsym e₂.1 (mem_filter.mp e₂.2).1⟩ : {e // e ∈ E}) ≠
          ⟨e₁.1, (mem_filter.mp e₁.2).1⟩ := by
        intro h
        have hv : (e₂.1.2, e₂.1.1) = e₁.1 := congrArg Subtype.val h
        have h1 := congrArg Prod.fst hv; have h2 := congrArg Prod.snd hv
        dsimp only at h1 h2; exact lt_asymm hlt₁ (h1 ▸ h2 ▸ hlt₂)
      have hrev_iff : (e₂.1.2, e₂.1.1) = (e₁.1.2, e₁.1.1) ↔ e₂ = e₁ := by
        constructor <;> intro h
        · exact Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        · subst h; rfl
      simp [eqv, dirEdgeSplitEquiv, revWeight, D, Matrix.diagonal_apply, hne, hrev_iff,
        hw_symm e₂.1.2 e₂.1.1]
    · have hlt₂ := (mem_filter.mp e₂.2).2
      have hlt₁ := (mem_filter.mp e₁.2).2
      have hne_rev : (e₂.1.2, e₂.1.1) ≠ e₁.1 := by
        intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp only at h1 h2; exact lt_asymm hlt₁ (h1 ▸ h2 ▸ hlt₂)
      have heq_iff : (⟨(e₂.1.2, e₂.1.1), hsym e₂.1 (mem_filter.mp e₂.2).1⟩ : {e // e ∈ E}) =
          ⟨(e₁.1.2, e₁.1.1), hsym e₁.1 (mem_filter.mp e₁.2).1⟩ ↔ e₂ = e₁ := by
        constructor <;> intro h
        · have hv := congrArg Subtype.val h
          exact Subtype.ext (Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv))
        · subst h; rfl
      simp [eqv, dirEdgeSplitEquiv, revWeight, Matrix.one_apply, hne_rev, heq_iff]
  rw [← Matrix.det_submatrix_equiv_self eqv.symm, hsub, Matrix.det_fromBlocks_one₁₁]
  have hdiag : (1 - D * D) = Matrix.diagonal (fun e : {e // e ∈ posEdges E} =>
      1 - u ^ 2 * w e.1.1 e.1.2 ^ 2) := by
    ext e₂ e₁
    simp only [Matrix.sub_apply, Matrix.one_apply, D, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_coe_sort (posEdges E) (fun e => 1 - u ^ 2 * w e.1 e.2 ^ 2)

/-- Exact matrix identity `M = S * T - J_w` on a loopless directed edge set `E ⊆ I × I`. -/
lemma nbMatrixK_eq_inc_sub_rev {I : Finset α} {E : Finset (α × α)}
    (hE : ∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I) (w : α → α → 𝕜) :
    nbMatrixK E w = incStart I E w * incTarget I E - revWeight E w := by
  ext e₂ e₁
  simp only [nbMatrixK, Matrix.sub_apply, Matrix.mul_apply, incStart, incTarget, revWeight]
  have hST : ∑ v : {x // x ∈ I}, (if e₂.1.1 = v.1 then w e₂.1.1 e₂.1.2 else 0) *
      (if v.1 = e₁.1.2 then 1 else 0) = if e₁.1.2 = e₂.1.1 then w e₂.1.1 e₂.1.2 else 0 := by
    let v₀ : {x // x ∈ I} := ⟨e₁.1.2, (hE e₁.1 e₁.2).2⟩
    rw [Finset.sum_eq_single v₀]
    · simp only [v₀, ↓reduceIte, mul_one]
      by_cases h : e₁.1.2 = e₂.1.1
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    · intro v _ hv
      have hne : v.1 ≠ e₁.1.2 := fun h => hv (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (mem_univ v₀) h
  rw [hST]
  by_cases h1 : e₁.1.2 = e₂.1.1
  · by_cases h2 : e₂.1.2 = e₁.1.1
    · have hrev : e₂.1 = (e₁.1.2, e₁.1.1) := Prod.ext h1.symm h2
      rw [ite_eq_right (by intro hc; exact hc.2 h2), ite_eq_left h1, ite_eq_left hrev, sub_self]
    · have hrev : e₂.1 ≠ (e₁.1.2, e₁.1.1) := fun h => h2 (congrArg Prod.snd h)
      rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_right hrev, sub_zero]
  · have hrev : e₂.1 ≠ (e₁.1.2, e₁.1.1) := fun h => h1 (congrArg Prod.fst h).symm
    rw [ite_eq_right (by intro hc; exact h1 hc.1), ite_eq_right h1, ite_eq_right hrev, sub_self]

/-- `revWeightInv` is the exact right inverse of `1 + u • revWeight E w`. -/
lemma one_add_revWeight_mul_inv {E : Finset (α × α)}
    (hsym : ∀ e ∈ E, (e.2, e.1) ∈ E) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    {w : α → α → 𝕜} (hw_symm : ∀ x y, w x y = w y x) {u : 𝕜}
    (hden : ∀ e ∈ E, 1 - u ^ 2 * w e.1 e.2 ^ 2 ≠ 0) :
    (1 + u • revWeight E w) * revWeightInv E w u = 1 := by
  ext e₂ e₁
  rw [Matrix.mul_apply]
  let e₂rev : {e // e ∈ E} := ⟨(e₂.1.2, e₂.1.1), hsym e₂.1 e₂.2⟩
  have hne_rev : e₂rev ≠ e₂ := fun h => hloop e₂.1 e₂.2 (congrArg (Prod.fst ∘ Subtype.val) h).symm
  have hsum : ∑ e : {e // e ∈ E}, (1 + u • revWeight E w) e₂ e * revWeightInv E w u e e₁ =
      (1 + u • revWeight E w) e₂ e₂ * revWeightInv E w u e₂ e₁ +
      (1 + u • revWeight E w) e₂ e₂rev * revWeightInv E w u e₂rev e₁ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({e₂, e₂rev} : Finset {e // e ∈ E}))]
    · rw [Finset.sum_pair hne_rev.symm]
    · intro e _ he
      simp only [mem_insert, mem_singleton, not_or] at he
      have hnotrev : e₂.1 ≠ (e.1.2, e.1.1) := by
        intro h; apply he.2; apply Subtype.ext; ext
        · exact (congrArg Prod.snd h).symm
        · exact (congrArg Prod.fst h).symm
      simp [revWeight, Ne.symm he.1, hnotrev]
  rw [hsum]
  have h11 : (1 + u • revWeight E w) e₂ e₂ = 1 := by
    have hnot : e₂.1 ≠ (e₂.1.2, e₂.1.1) := fun h => hloop e₂.1 e₂.2 (congrArg Prod.fst h)
    simp [revWeight, hnot]
  have h12 : (1 + u • revWeight E w) e₂ e₂rev = u * w e₂.1.1 e₂.1.2 := by
    simp [revWeight, e₂rev, hne_rev.symm]
  rw [h11, h12, one_mul]
  have hd : 1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2 ≠ 0 := hden e₂.1 e₂.2
  have hweq : w e₂.1.2 e₂.1.1 = w e₂.1.1 e₂.1.2 := hw_symm _ _
  by_cases h21 : e₂ = e₁
  · subst h21
    simp only [revWeightInv, ↓reduceIte, hne_rev, Matrix.one_apply_eq, e₂rev]
    rw [hweq]
    field_simp [hd]
    ring
  · by_cases hrev : e₂rev = e₁
    · subst hrev
      have hrev_not_eq : e₂ ≠ e₂rev := hne_rev.symm
      have h1_val : revWeightInv E w u e₂ e₂rev =
          -(u * w e₂.1.1 e₂.1.2) * (1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2)⁻¹ := by
        unfold revWeightInv; rw [ite_eq_right hrev_not_eq, ite_eq_left rfl]
      have h2_val : revWeightInv E w u e₂rev e₂rev = (1 - u ^ 2 * w e₂.1.2 e₂.1.1 ^ 2)⁻¹ := by
        unfold revWeightInv; rw [ite_eq_left rfl]
      rw [h1_val, h2_val, Matrix.one_apply_ne hrev_not_eq, hweq]
      field_simp [hd]
      ring
    · have hnot1 : e₂.1 ≠ (e₁.1.2, e₁.1.1) := by
        intro h; apply hrev; apply Subtype.ext
        change (e₂.1.2, e₂.1.1) = e₁.1
        ext
        · exact congrArg Prod.snd h
        · exact congrArg Prod.fst h
      have hnot2 : e₂rev.1 ≠ (e₁.1.2, e₁.1.1) := by
        intro h; apply h21; apply Subtype.ext
        change e₂.1 = e₁.1
        ext
        · exact congrArg Prod.snd h
        · exact congrArg Prod.fst h
      simp [revWeightInv, h21, hrev, hnot1, hnot2, Matrix.one_apply_ne h21]

/-- Entrywise identity `1 - u • (T * (K_u * S)) = 1 - u • A + u² • (D_u - O_u)`. -/
lemma deformed_matrix_eq_weinstein {I : Finset α} {E : Finset (α × α)}
    (hE : ∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I)
    (hsym : ∀ e ∈ E, (e.2, e.1) ∈ E) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    {w : α → α → 𝕜} (hw_symm : ∀ x y, w x y = w y x)
    (hw_supp : ∀ x y, (x, y) ∉ E → w x y = 0) {u : 𝕜}
    (hden : ∀ e ∈ E, 1 - u ^ 2 * w e.1 e.2 ^ 2 ≠ 0) :
    1 - u • (incTarget I E * (revWeightInv E w u * incStart I E w)) =
      1 - u • adjMatrixK I w + u ^ 2 • (iharaD I w u - iharaO I w u) := by
  ext v₂ v₁
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    adjMatrixK, iharaD, iharaO, Matrix.mul_apply, incTarget, incStart]
  -- Evaluate `∑ e₂, incTarget v₂ e₂ * ∑ e₁, K_u e₂ e₁ * incStart e₁ v₁`
  have hinner : ∀ e₂ : {e // e ∈ E},
      (∑ e₁ : {e // e ∈ E}, revWeightInv E w u e₂ e₁ *
        (if e₁.1.1 = v₁.1 then w e₁.1.1 e₁.1.2 else 0)) =
      (if e₂.1.1 = v₁.1 then
        w e₂.1.1 e₂.1.2 * (1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2)⁻¹ else 0) +
      (if e₂.1.2 = v₁.1 then
        -(u * w e₂.1.1 e₂.1.2 ^ 2) * (1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2)⁻¹ else 0) := by
    intro e₂
    let e₂rev : {e // e ∈ E} := ⟨(e₂.1.2, e₂.1.1), hsym e₂.1 e₂.2⟩
    have hne_rev : e₂rev ≠ e₂ := fun h => hloop e₂.1 e₂.2 (congrArg (Prod.fst ∘ Subtype.val) h).symm
    rw [← Finset.sum_subset (Finset.subset_univ ({e₂, e₂rev} : Finset {e // e ∈ E}))]
    · rw [Finset.sum_pair hne_rev.symm]
      have h1 : revWeightInv E w u e₂ e₂ = (1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2)⁻¹ := by
        simp [revWeightInv]
      have h2 : revWeightInv E w u e₂ e₂rev =
          -(u * w e₂.1.1 e₂.1.2) * (1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2)⁻¹ := by
        simp [revWeightInv, hne_rev.symm, e₂rev]
      rw [h1, h2]
      dsimp only [e₂rev]
      rw [hw_symm e₂.1.2 e₂.1.1]
      split_ifs <;> ring
    · intro e₁ _ he₁
      simp only [mem_insert, mem_singleton, not_or] at he₁
      have hnotrev : e₂.1 ≠ (e₁.1.2, e₁.1.1) := by
        intro h; apply he₁.2; apply Subtype.ext; ext
        · exact (congrArg Prod.snd h).symm
        · exact (congrArg Prod.fst h).symm
      simp [revWeightInv, Ne.symm he₁.1, hnotrev]
  have houter :
      (∑ e₂ : {e // e ∈ E}, (if v₂.1 = e₂.1.2 then (1 : 𝕜) else 0) *
        ∑ e₁ : {e // e ∈ E}, revWeightInv E w u e₂ e₁ *
          (if e₁.1.1 = v₁.1 then w e₁.1.1 e₁.1.2 else 0)) =
      w v₂.1 v₁.1 / (1 - u ^ 2 * w v₂.1 v₁.1 ^ 2) -
      (if v₂ = v₁ then u * ∑ z ∈ I, w v₂.1 z ^ 2 / (1 - u ^ 2 * w v₂.1 z ^ 2) else 0) := by
    simp_rw [hinner, mul_add, Finset.sum_add_distrib]
    have hterm1 : (∑ e₂ : {e // e ∈ E}, (if v₂.1 = e₂.1.2 then (1 : 𝕜) else 0) *
        (if e₂.1.1 = v₁.1 then w e₂.1.1 e₂.1.2 * (1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2)⁻¹ else 0)) =
        w v₂.1 v₁.1 / (1 - u ^ 2 * w v₂.1 v₁.1 ^ 2) := by
      by_cases hmem : (v₁.1, v₂.1) ∈ E
      · let e₀ : {e // e ∈ E} := ⟨(v₁.1, v₂.1), hmem⟩
        rw [Finset.sum_eq_single e₀]
        · simp [e₀, hw_symm v₁.1 v₂.1, div_eq_mul_inv]
        · intro e _ he
          have hne : ¬ (v₂.1 = e.1.2 ∧ e.1.1 = v₁.1) := fun ⟨h1, h2⟩ =>
            he (Subtype.ext (Prod.ext h2 h1.symm))
          by_cases h1 : v₂.1 = e.1.2 <;> by_cases h2 : e.1.1 = v₁.1 <;> simp_all
        · intro h; exact absurd (mem_univ e₀) h
      · have hw0 : w v₂.1 v₁.1 = 0 := by
          rw [hw_symm]; exact hw_supp v₁.1 v₂.1 hmem
        rw [hw0, zero_div]
        refine Finset.sum_eq_zero fun e _ => ?_
        by_cases h1 : v₂.1 = e.1.2
        · by_cases h2 : e.1.1 = v₁.1
          · exfalso; apply hmem
            have heq : (v₁.1, v₂.1) = e.1 := Prod.ext h2.symm h1
            exact heq ▸ e.2
          · simp [h2]
        · simp [h1]
    have hterm2 : (∑ e₂ : {e // e ∈ E}, (if v₂.1 = e₂.1.2 then (1 : 𝕜) else 0) *
        (if e₂.1.2 = v₁.1 then -(u * w e₂.1.1 e₂.1.2 ^ 2) *
          (1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2)⁻¹ else 0)) =
        -(if v₂ = v₁ then u * ∑ z ∈ I, w v₂.1 z ^ 2 / (1 - u ^ 2 * w v₂.1 z ^ 2) else 0) := by
      by_cases hv : v₂ = v₁
      · subst hv
        simp only [↓reduceIte, Finset.mul_sum, ← Finset.sum_neg_distrib]
        have hstep : (∑ e₂ : {e // e ∈ E}, (if v₂.1 = e₂.1.2 then (1 : 𝕜) else 0) *
            (if e₂.1.2 = v₂.1 then -(u * w e₂.1.1 e₂.1.2 ^ 2) *
              (1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2)⁻¹ else 0)) =
            ∑ e₂ ∈ Finset.univ.filter (fun e₂ : {e // e ∈ E} => e₂.1.2 = v₂.1),
              -(u * (w v₂.1 e₂.1.1 ^ 2 / (1 - u ^ 2 * w v₂.1 e₂.1.1 ^ 2))) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e₂ : {e // e ∈ E} => e₂.1.2 = v₂.1)]
          have hzero : ∑ e₂ ∈ Finset.univ.filter (fun e₂ : {e // e ∈ E} => ¬ e₂.1.2 = v₂.1),
              (if v₂.1 = e₂.1.2 then (1 : 𝕜) else 0) *
              (if e₂.1.2 = v₂.1 then -(u * w e₂.1.1 e₂.1.2 ^ 2) *
                (1 - u ^ 2 * w e₂.1.1 e₂.1.2 ^ 2)⁻¹ else 0) = 0 :=
            Finset.sum_eq_zero fun e₂ he₂ => by simp [(mem_filter.mp he₂).2]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun e₂ he₂ => ?_
          have h2 := (mem_filter.mp he₂).2
          simp only [h2, ↓reduceIte, one_mul, hw_symm e₂.1.1 v₂.1, div_eq_mul_inv]
          ring
        rw [hstep]
        rw [← Finset.sum_filter_add_sum_filter_not I (fun z => (z, v₂.1) ∈ E)]
        have hzeroI : ∑ z ∈ I.filter (fun z => (z, v₂.1) ∉ E),
            -(u * (w v₂.1 z ^ 2 / (1 - u ^ 2 * w v₂.1 z ^ 2))) = 0 :=
          Finset.sum_eq_zero fun z hz => by
            have hw0 : w v₂.1 z = 0 := by rw [hw_symm]; exact hw_supp z v₂.1 (mem_filter.mp hz).2
            simp [hw0]
        rw [hzeroI, add_zero]
        refine Finset.sum_bij (fun e₂ _ => e₂.1.1) ?_ ?_ ?_ ?_
        · intro e₂ he₂
          have h2 := (mem_filter.mp he₂).2
          exact mem_filter.mpr ⟨(hE e₂.1 e₂.2).1, by rw [← h2]; exact e₂.2⟩
        · intro a ha b hb hab
          have h1 := (mem_filter.mp ha).2; have h2 := (mem_filter.mp hb).2
          exact Subtype.ext (Prod.ext hab (h1.trans h2.symm))
        · intro z hz
          have hzE := (mem_filter.mp hz).2
          exact ⟨⟨(z, v₂.1), hzE⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        · intro _ _; rfl
      · simp only [hv, ↓reduceIte, neg_zero]
        refine Finset.sum_eq_zero fun e₂ _ => ?_
        by_cases h1 : v₂.1 = e₂.1.2
        · have h2 : e₂.1.2 ≠ v₁.1 := fun h => hv (Subtype.ext (h1.trans h))
          simp [h2]
        · simp [h1]
    rw [hterm1, hterm2]; ring
  rw [houter]
  have hd_v : 1 - u ^ 2 * w v₂.1 v₁.1 ^ 2 ≠ 0 := by
    by_cases hmem : (v₂.1, v₁.1) ∈ E
    · exact hden (v₂.1, v₁.1) hmem
    · rw [hw_supp v₂.1 v₁.1 hmem]; norm_num
  have hfrac : u * (w v₂.1 v₁.1 / (1 - u ^ 2 * w v₂.1 v₁.1 ^ 2)) =
      u * w v₂.1 v₁.1 + u ^ 2 * (u * w v₂.1 v₁.1 ^ 3 / (1 - u ^ 2 * w v₂.1 v₁.1 ^ 2)) := by
    field_simp [hd_v]
    ring
  by_cases hv : v₂ = v₁
  · simp only [hv, ↓reduceIte] at hfrac ⊢
    rw [mul_sub, hfrac]; ring
  · simp only [hv, ↓reduceIte, sub_zero, zero_sub]
    rw [hfrac]; ring

/-- **Pilatte Proposition 4.5 (Finite-Dimensional Weighted Ihara–Bass Formula):**
For any finite symmetric loopless weighted graph `(I, E, w)` over a field `𝕜` and any `u : 𝕜`
with `1 - u² w(e)² ≠ 0` on `E`:
`det(1 - u • M) = (∏_{e ∈ E⁺} (1 - u² w(e)²)) * det(1 - u • A + u² • (D_u - O_u))`. -/
theorem ihara_bass_weighted {I : Finset α} {E : Finset (α × α)}
    (hE : ∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I)
    (hsym : ∀ e ∈ E, (e.2, e.1) ∈ E) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    {w : α → α → 𝕜} (hw_symm : ∀ x y, w x y = w y x)
    (hw_supp : ∀ x y, (x, y) ∉ E → w x y = 0) {u : 𝕜}
    (hden : ∀ e ∈ E, 1 - u ^ 2 * w e.1 e.2 ^ 2 ≠ 0) :
    (1 - u • nbMatrixK E w).det =
      (∏ e ∈ posEdges E, (1 - u ^ 2 * w e.1 e.2 ^ 2)) *
        (1 - u • adjMatrixK I w + u ^ 2 • (iharaD I w u - iharaO I w u)).det := by
  have hfact : (1 - u • nbMatrixK E w) =
      (1 + u • revWeight E w) *
        (1 - (u • (revWeightInv E w u * incStart I E w)) * incTarget I E) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, one_add_revWeight_mul_inv hsym hloop hw_symm hden, Matrix.one_mul,
      nbMatrixK_eq_inc_sub_rev hE w, smul_sub]
    abel
  rw [hfact, Matrix.det_mul, det_one_add_revWeight hsym hloop hw_symm u,
    Matrix.det_one_sub_mul_comm, Matrix.mul_smul,
    deformed_matrix_eq_weinstein hE hsym hloop hw_symm hw_supp hden]

/-- Rewriting `1 - u • A + u² • (D_u - O_u) = 1 - u • B(u)`. -/
lemma iharaDeformed_eq_one_sub_smul_iharaB (I : Finset α) (w : α → α → 𝕜) (u : 𝕜) :
    1 - u • adjMatrixK I w + u ^ 2 • (iharaD I w u - iharaO I w u) =
      1 - u • iharaB I w u := by
  ext i j
  simp only [iharaB, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end FieldIharaBass

/-! ## Part 2: Real Symmetric Graph & Prime-Product Graph Specialization -/

/-- `iharaB I w u` is real symmetric (`IsHermitian`) whenever `w` is real symmetric. -/
lemma iharaB_isHermitian {α : Type*} [LinearOrder α] (I : Finset α)
    {w : α → α → ℝ} (hw_symm : ∀ x y, w x y = w y x) (u : ℝ) :
    (iharaB I w u).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [iharaB, adjMatrixK, iharaD, iharaO, Matrix.conjTranspose_apply, star_trivial,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h', hw_symm j.1 i.1]

/-- For real symmetric `w` with `|w| ≤ 1` and `|u| < 1`, `det(1 - u • M)` factors as
`(∏ i, (1 - u * λ_i(B(u)))) * ∏_{e ∈ E⁺} (1 - u² w(e)²)`. -/
theorem det_one_sub_nbMatrix_eq_prod_eigs {α : Type*} [LinearOrder α]
    {I : Finset α} {E : Finset (α × α)}
    (hE : ∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I)
    (hsym : ∀ e ∈ E, (e.2, e.1) ∈ E) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    {w : α → α → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_supp : ∀ x y, (x, y) ∉ E → w x y = 0)
    (hw_le : ∀ x y, |w x y| ≤ 1) {u : ℝ} (hu : |u| < 1) :
    let hB := iharaB_isHermitian I hw_symm u
    (1 - u • nbMatrixK E w).det =
      (∏ i : Fin (Fintype.card {x // x ∈ I}), (1 - u * hB.eigenvalues₀ i)) *
        (∏ e ∈ posEdges E, (1 - u ^ 2 * w e.1 e.2 ^ 2)) := by
  intro hB
  have hden : ∀ e ∈ E, 1 - u ^ 2 * w e.1 e.2 ^ 2 ≠ 0 := fun e _ => by
    have hu2 : u ^ 2 < 1 := by nlinarith [sq_abs u, abs_nonneg u]
    have hw2 : w e.1 e.2 ^ 2 ≤ 1 := by nlinarith [hw_le e.1 e.2, sq_abs (w e.1 e.2), abs_nonneg (w e.1 e.2)]
    nlinarith [sq_nonneg u, sq_nonneg (w e.1 e.2)]
  rw [ihara_bass_weighted hE hsym hloop hw_symm hw_supp hden,
    iharaDeformed_eq_one_sub_smul_iharaB, mul_comm]
  congr 1
  have h1uB : (1 - u • iharaB I w u).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, star_trivial, hB.eq]
  -- Unitary diagonalization of `B(u)` simultaneously diagonalizes `1 - u • B(u)`
  let U := hB.eigenvectorUnitary
  have hU2 : star U.1 * U.1 = 1 := by
    simp
  have hdiag : star U.1 * (1 - u • iharaB I w u) * U.1 =
      Matrix.diagonal (fun x => 1 - u * hB.eigenvalues x) := by
    have hspec := hB.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id] at hspec
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU2,
      Matrix.mul_smul, Matrix.smul_mul]
    have hspec' : star U.1 * iharaB I w u * U.1 = Matrix.diagonal (id ∘ hB.eigenvalues) := hspec
    rw [hspec']
    ext x y
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul, Function.comp_apply, id_eq]
    split_ifs <;> ring
  have hdet_conj : (1 - u • iharaB I w u).det =
      (star U.1 * (1 - u • iharaB I w u) * U.1).det := by
    have hdetU : (star U.1).det * U.1.det = 1 := by
      rw [← Matrix.det_mul, hU2, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul]
    calc (1 - u • iharaB I w u).det
        = ((star U.1).det * U.1.det) * (1 - u • iharaB I w u).det := by
          rw [hdetU, one_mul]
      _ = (star U.1).det * (1 - u • iharaB I w u).det * U.1.det := by ring
  rw [hdet_conj, hdiag, Matrix.det_diagonal]
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card {x // x ∈ I}))
  rw [Fintype.prod_equiv eqv.symm _ (fun i => 1 - u * hB.eigenvalues₀ i)]
  intro x; simp [Matrix.IsHermitian.eigenvalues, eqv]

/-- Properties of `primeDirEdges P I` and `centeredWeight c P Y I` matching Ihara–Bass hypotheses. -/
lemma primeDirEdges_mem_I {J' : ℕ} (P : Fin J' → Finset ℕ) (I : Finset ℤ) :
    ∀ e ∈ primeDirEdges P I, e.1 ∈ I ∧ e.2 ∈ I := fun _ he =>
  mem_product.mp (mem_filter.mp he).1

lemma primeDirEdges_symm {J' : ℕ} (P : Fin J' → Finset ℕ) (I : Finset ℤ) :
    ∀ e ∈ primeDirEdges P I, (e.2, e.1) ∈ primeDirEdges P I := by
  intro e he
  obtain ⟨hprod, hdiff⟩ := mem_filter.mp he
  obtain ⟨h1, h2⟩ := mem_product.mp hprod
  refine mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, ?_⟩
  have hneg : e.1 - e.2 = -(e.2 - e.1) := by ring
  rw [hneg]
  exact neg_mem_signedPrimeProducts hdiff

lemma primeDirEdges_loopless {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (I : Finset ℤ) :
    ∀ e ∈ primeDirEdges P I, e.1 ≠ e.2 := by
  intro e he heq
  have hdiff := (mem_filter.mp he).2
  rw [heq, sub_self] at hdiff
  exact ne_zero_of_mem_signedPrimeProducts hP hdiff rfl

lemma centeredWeight_supp_primeDirEdges {J' : ℕ} (c : ℕ → ℝ) (P : Fin J' → Finset ℕ)
    (Y : Set ℤ) (I : Finset ℤ) :
    ∀ x y, (x, y) ∉ primeDirEdges P I → centeredWeight c P Y I x y = 0 := by
  intro x y hnot
  unfold centeredWeight
  split_ifs with h
  · exfalso; apply hnot
    refine mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, ?_⟩
    rw [mem_signedPrimeProducts_iff, show (y - x).natAbs = (x - y).natAbs by
      rw [← Int.natAbs_neg, neg_sub]]
    exact h.2.2.2.2
  · rfl

/-- `nbMatrix` and `adjMatrix` from `B22TT25PilatteWalks` agree definitionally with `nbMatrixK`
and `adjMatrixK`. -/
lemma nbMatrix_eq_nbMatrixK (E : Finset (ℤ × ℤ)) (w : ℤ → ℤ → ℝ) :
    nbMatrix E w = nbMatrixK E w := rfl

lemma adjMatrix_eq_adjMatrixK (I : Finset ℤ) (w : ℤ → ℤ → ℝ) :
    adjMatrix I w = adjMatrixK I w := rfl

/-- Direct specialization of `ihara_bass_weighted` (`Pilatte` Prop. 4.5) to the prime-product graph
`(I, primeDirEdges P I, centeredWeight c P Y I)`. -/
theorem ihara_bass_primeGraph {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    (Y : Set ℤ) (I : Finset ℤ) {u : ℝ} (hu : |u| < 1) :
    let w := centeredWeight c P Y I
    let E := primeDirEdges P I
    (1 - u • nbMatrix E w).det =
      (∏ e ∈ posEdges E, (1 - u ^ 2 * w e.1 e.2 ^ 2)) *
        (1 - u • adjMatrix I w + u ^ 2 • (iharaD I w u - iharaO I w u)).det := by
  dsimp only
  have hden : ∀ e ∈ primeDirEdges P I, 1 - u ^ 2 * centeredWeight c P Y I e.1 e.2 ^ 2 ≠ 0 := by
    intro e _
    have hu2 : u ^ 2 < 1 := by nlinarith [sq_abs u, abs_nonneg u]
    have hw := abs_centeredWeight_le_one hc hP Y I e.1 e.2
    have hw2 : centeredWeight c P Y I e.1 e.2 ^ 2 ≤ 1 := by
      nlinarith [sq_abs (centeredWeight c P Y I e.1 e.2), abs_nonneg (centeredWeight c P Y I e.1 e.2)]
    nlinarith [sq_nonneg u, sq_nonneg (centeredWeight c P Y I e.1 e.2)]
  exact ihara_bass_weighted (primeDirEdges_mem_I P I) (primeDirEdges_symm P I)
    (primeDirEdges_loopless hP I) (centeredWeight_symm c P Y I)
    (centeredWeight_supp_primeDirEdges c P Y I) hden

/-- Concrete non-vacuity witness for `ihara_bass_weighted`: a single weighted edge `K₂` on
`{0, 1}` with weight `1/2` at `u = 1`, where `det(1 - M) = 1` equals `(1 - 1/4) * det(1 - A + D₁ - O₁)`. -/
example :
    let I : Finset ℤ := {0, 1}
    let E : Finset (ℤ × ℤ) := {(0, 1), (1, 0)}
    let w : ℤ → ℤ → ℚ := fun x y => if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 / 2 else 0
    (1 - (1 : ℚ) • nbMatrixK E w).det =
      (∏ e ∈ posEdges E, (1 - (1 : ℚ) ^ 2 * w e.1 e.2 ^ 2)) *
        (1 - (1 : ℚ) • adjMatrixK I w + (1 : ℚ) ^ 2 • (iharaD I w 1 - iharaO I w 1)).det := by
  refine ihara_bass_weighted ?_ ?_ ?_ ?_ ?_ ?_
  · intro e he; simp at he; rcases he with rfl | rfl <;> simp
  · intro e he; simp at he; rcases he with rfl | rfl <;> simp
  · intro e he; simp at he; rcases he with rfl | rfl <;> decide
  · intro x y
    have hiff : ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) ↔ ((y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 0)) := by
      tauto
    simp only [hiff]
  · intro x y hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have h1 : ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot.1 rfl
      · exact hnot.2 rfl
    simp [h1]
  · intro e he; simp at he; rcases he with rfl | rfl <;> norm_num

end

end BallotBessel.PilatteDecoupling
