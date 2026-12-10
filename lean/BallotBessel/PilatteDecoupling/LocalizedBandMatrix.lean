/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteDecoupling.HermitianInterlacing
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized Banded Hermitian Matrices (`Pilatte` §4.4, Lemma 4.16)

Pure-Mathlib (`Bucket B = 0`) formalization of:
1. Block-diagonal Hermitian characteristic polynomial factorization (`charpoly_block_diag_eq_prod`)
   and exact eigenvalue multiset decomposition (`roots_charpoly_block_diag`,
   `card_large_eigs_block_diag_eq_sum`, `all_eigs_le_of_blocks_le`).
2. **Pilatte Lemma 4.16 (`pilatte_lemma_4_16`):**
   Given a Hermitian matrix `A` on any subset `S ⊆ Finset.Icc a b` (with `1 ≤ H`, `10 * H³ ≤ N`)
   satisfying the band condition `H ≤ (m - n).natAbs → A m n = 0` and having at most `N / H³`
   eigenvalues with `|λ| > α` (`α > 0`), there exists a dense subset `E ⊆ Finset.Icc a b` with
   `|I \ E| ≤ 3 * N / H` such that every eigenvalue of `A|_{S ∩ E}` has `|λ| ≤ α`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical Matrix
open Finset Matrix Polynomial

noncomputable section

/-! ## Part 1: Block-Diagonal Real Symmetric Eigenvalue Decomposition -/

section BlockDiag

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-block orthogonal decomposition of characteristic polynomial: if `A` has zero entries
between `P` and `¬ P`, then `A.charpoly = (A|_P).charpoly * (A|_{¬P}).charpoly`. -/
lemma charpoly_eq_mul_of_block_split (A : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p]
    (hzero : ∀ i j, p i ≠ p j → A i j = 0) :
    A.charpoly =
      (A.submatrix (fun x : {i // p i} => x.1) (fun x => x.1)).charpoly *
      (A.submatrix (fun x : {i // ¬ p i} => x.1) (fun x => x.1)).charpoly := by
  let eqv : ι ≃ {i // p i} ⊕ {i // ¬ p i} := (Equiv.sumCompl p).symm
  have hre : Matrix.reindex eqv eqv A =
      Matrix.fromBlocks
        (A.submatrix (fun x : {i // p i} => x.1) (fun x => x.1)) 0
        0 (A.submatrix (fun x : {i // ¬ p i} => x.1) (fun x => x.1)) := by
    ext r c
    rcases r with x | x <;> rcases c with y | y
    · simp [eqv, Matrix.reindex_apply, Matrix.submatrix_apply]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, eqv, Equiv.symm_symm, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
      exact hzero x.1 y.1 (by simp [x.2, y.2])
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, eqv, Equiv.symm_symm, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
      exact hzero x.1 y.1 (by simp [x.2, y.2])
    · simp [eqv, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Matrix.charpoly_reindex eqv A, hre, Matrix.charpoly_fromBlocks_zero₂₁]

/-- Multi-block characteristic polynomial factorization for any finite partition `block : ι → β`
supported on `B : Finset β`. -/
lemma charpoly_block_diag_finset {β : Type*} [DecidableEq β]
    (A : Matrix ι ι ℝ) (block : ι → β)
    (hzero : ∀ i j, block i ≠ block j → A i j = 0) :
    ∀ B : Finset β,
      (A.submatrix (fun x : {i // block i ∈ B} => x.1) (fun x => x.1)).charpoly =
        ∏ r ∈ B, (A.submatrix (fun x : {i // block i = r} => x.1) (fun x => x.1)).charpoly := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    have : IsEmpty {i : ι // block i ∈ (∅ : Finset β)} := ⟨fun x => by simpa using x.2⟩
    simp [Matrix.charpoly, Matrix.det_isEmpty]
  | insert r s hr ih =>
    rw [Finset.prod_insert hr]
    let M := A.submatrix (fun x : {i : ι // block i ∈ insert r s} => x.1)
      (fun x : {i : ι // block i ∈ insert r s} => x.1)
    have hsplit := charpoly_eq_mul_of_block_split M
      (fun x : {i : ι // block i ∈ insert r s} => block x.1 = r)
      (fun x y hne => by apply hzero x.1 y.1; intro heq; apply hne; simp [heq])
    rw [hsplit]
    congr 1
    · let e1 : {x : {i // block i ∈ insert r s} // block x.1 = r} ≃ {i // block i = r} :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun i => ⟨⟨i.1, Finset.mem_insert.mpr (Or.inl i.2)⟩, i.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Matrix.charpoly_reindex e1]
      congr 1
    · let e2 : {x : {i // block i ∈ insert r s} // block x.1 ≠ r} ≃ {i // block i ∈ s} :=
        { toFun := fun x => ⟨x.1.1, (Finset.mem_insert.mp x.1.2).resolve_left x.2⟩
          invFun := fun i => ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩, fun h => hr (h ▸ i.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Matrix.charpoly_reindex e2, ← ih]
      congr 1

/-- Relating the count of `hA.eigenvalues₀` satisfying a predicate `P : ℝ → Prop` to
`A.charpoly.roots.filter P`. -/
lemma card_eigenvalues₀_filter_eq_roots_charpoly {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (P : ℝ → Prop) :
    (Finset.univ.filter fun i : Fin (Fintype.card ι) => P (hA.eigenvalues₀ i)).card =
      (A.charpoly.roots.filter P).card := by
  have hroots : A.charpoly.roots = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    simpa [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.roots_charpoly_eq_eigenvalues₀
  rw [hroots, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
  rfl

/-- Generic root-count additivity for a finite product of nonzero real polynomials. -/
lemma card_roots_prod_filter {β : Type*} (B : Finset β) (p : β → ℝ[X])
    (hne : ∀ r ∈ B, p r ≠ 0) (P : ℝ → Prop) :
    ((∏ r ∈ B, p r).roots.filter P).card = ∑ r ∈ B, ((p r).roots.filter P).card := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_ne : p a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hs_ne : ∏ r ∈ s, p r ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr => hne r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.roots_mul (mul_ne_zero ha_ne hs_ne),
      Multiset.filter_add, Multiset.card_add,
      ih fun r hr => hne r (Finset.mem_insert_of_mem hr)]

/-- For a block-diagonal real symmetric matrix `A` with partition `block : ι → β` into `B : Finset β`,
the number of eigenvalues of `A|_{block ∈ B}` with `|λ| > α` equals the sum over `r ∈ B` of
the number of eigenvalues of block `A|_{block = r}` with `|λ| > α`. -/
theorem card_large_eigs_block_diag_eq_sum {β : Type*} [DecidableEq β]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (block : ι → β)
    (hzero : ∀ i j, block i ≠ block j → A i j = 0) (B : Finset β) (α : ℝ) :
    (Finset.univ.filter fun i =>
        α < |(isHermitian_submatrix hA (fun x : {i // block i ∈ B} => x.1)).eigenvalues₀ i|).card =
      ∑ r ∈ B,
        (Finset.univ.filter fun i =>
          α < |(isHermitian_submatrix hA (fun x : {i // block i = r} => x.1)).eigenvalues₀ i|).card := by
  have h1 := card_eigenvalues₀_filter_eq_roots_charpoly
    (isHermitian_submatrix hA (fun x : {i // block i ∈ B} => x.1)) (fun x => α < |x|)
  rw [h1]
  have hsum_eq : (∑ r ∈ B,
      (Finset.univ.filter fun i =>
        α < |(isHermitian_submatrix hA (fun x : {i // block i = r} => x.1)).eigenvalues₀ i|).card) =
      ∑ r ∈ B, ((A.submatrix (fun x : {i // block i = r} => x.1) (fun x => x.1)).charpoly.roots.filter
        (fun x => α < |x|)).card :=
    Finset.sum_congr rfl fun r _ =>
      card_eigenvalues₀_filter_eq_roots_charpoly
        (isHermitian_submatrix hA (fun x : {i // block i = r} => x.1)) (fun x => α < |x|)
  rw [hsum_eq, charpoly_block_diag_finset A block hzero B]
  rw [card_roots_prod_filter B _ (fun r _ => (Matrix.charpoly_monic _).ne_zero)]

/-- Corollary: if every block `r ∈ B` has all eigenvalues bounded by `|λ| ≤ α`, then so does
the block-diagonal matrix `A|_{block ∈ B}`. -/
theorem all_eigs_le_of_blocks_le {β : Type*} [DecidableEq β]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (block : ι → β)
    (hzero : ∀ i j, block i ≠ block j → A i j = 0) (B : Finset β) {α : ℝ}
    (hblocks : ∀ r ∈ B, ∀ j,
      |(isHermitian_submatrix hA (fun x : {i // block i = r} => x.1)).eigenvalues₀ j| ≤ α) :
    ∀ j, |(isHermitian_submatrix hA (fun x : {i // block i ∈ B} => x.1)).eigenvalues₀ j| ≤ α := by
  intro j
  by_contra hgt
  push Not at hgt
  have hpos : 0 < (Finset.univ.filter fun i =>
      α < |(isHermitian_submatrix hA (fun x : {i // block i ∈ B} => x.1)).eigenvalues₀ i|).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩⟩
  have heq := card_large_eigs_block_diag_eq_sum hA block hzero B α
  rw [heq] at hpos
  have hzero_sum : ∑ r ∈ B,
      (Finset.univ.filter fun i =>
        α < |(isHermitian_submatrix hA (fun x : {i // block i = r} => x.1)).eigenvalues₀ i|).card = 0 :=
    Finset.sum_eq_zero fun r hr => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun i _ => not_lt.mpr (hblocks r hr i))
  omega

end BlockDiag

/-! ## Part 2: Pilatte Lemma 4.16 (Localized Banded Matrix Eigenvalue Excision) -/

/-- **Pilatte Lemma 4.16 (`pilatte_lemma_4_16`):**
Let `1 ≤ H`, `10 * H³ ≤ (Finset.Icc a b).card`, `S ⊆ Finset.Icc a b`, and let
`A : Matrix {x // x ∈ S} {x // x ∈ S} ℝ` be real symmetric with band width `< H`
(`H ≤ (m.1 - n.1).natAbs → A m n = 0`). If `A` has at most `N / H³` eigenvalues with `|λ| > α`
(`α ≥ 0`), then there exists `E ⊆ Finset.Icc a b` with `|I \ E| ≤ 3 * N / H` such that every
eigenvalue of `A|_{S ∩ E}` satisfies `|λ| ≤ α`. -/
theorem pilatte_lemma_4_16 {a b : ℤ} {H : ℕ} (hH : 1 ≤ H)
    (hN : 10 * H ^ 3 ≤ (Finset.Icc a b).card)
    {S : Finset ℤ} (hS : S ⊆ Finset.Icc a b)
    {A : Matrix {x : ℤ // x ∈ S} {x : ℤ // x ∈ S} ℝ} (hA : A.IsHermitian)
    (hband : ∀ m n : {x : ℤ // x ∈ S}, H ≤ (m.1 - n.1).natAbs → A m n = 0)
    {α : ℝ} (hα : 0 ≤ α)
    (hcount : ((Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ S}) =>
        α < |hA.eigenvalues₀ i|).card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) / (H : ℝ) ^ 3) :
    ∃ E : Finset ℤ, E ⊆ Finset.Icc a b ∧
      (((Finset.Icc a b \ E).card : ℝ) ≤ 3 * ((Finset.Icc a b).card : ℝ) / (H : ℝ)) ∧
      ∀ j, |(isHermitian_submatrix hA (fun x : {x // x ∈ S ∩ E} =>
        (⟨x.1, (Finset.mem_inter.mp x.2).1⟩ : {x // x ∈ S}))).eigenvalues₀ j| ≤ α := by
  set I := Finset.Icc a b
  set N := I.card
  set stride : ℕ := H ^ 2 + H
  have hstride_pos : 0 < stride := by positivity
  set q : ℕ := N / stride
  -- Block `r : ℕ`: `[a + r * stride, a + r * stride + H^2)`
  let inBlock (r : ℕ) (n : ℤ) : Prop :=
    a + (r : ℤ) * (stride : ℤ) ≤ n ∧ n < a + (r : ℤ) * (stride : ℤ) + (H ^ 2 : ℕ)
  -- Block index of `n ∈ I` (well-defined since `a ≤ n`)
  let blockIdx (n : ℤ) : ℕ := (n - a).toNat / stride
  let isBlockElem (n : ℤ) : Prop := blockIdx n < q ∧ (n - a).toNat % stride < H ^ 2
  -- Verify `isBlockElem n ↔ ∃ r < q, inBlock r n` for `n ∈ I`
  have hblk_sep : ∀ m n : {x : ℤ // x ∈ S}, isBlockElem m.1 → isBlockElem n.1 →
      blockIdx m.1 ≠ blockIdx n.1 → H ≤ (m.1 - n.1).natAbs := by
    intro m n hm hn hne
    have hm_a : a ≤ m.1 := (Finset.mem_Icc.mp (hS m.2)).1
    have hn_a : a ≤ n.1 := (Finset.mem_Icc.mp (hS n.2)).1
    set um := (m.1 - a).toNat
    set un := (n.1 - a).toNat
    have hm_eq : m.1 = a + (um : ℤ) := by
      have := Int.toNat_of_nonneg (sub_nonneg.mpr hm_a); linarith
    have hn_eq : n.1 = a + (un : ℤ) := by
      have := Int.toNat_of_nonneg (sub_nonneg.mpr hn_a); linarith
    have hdm : um = (um / stride) * stride + um % stride := (Nat.div_add_mod' um stride).symm
    have hdn : un = (un / stride) * stride + un % stride := (Nat.div_add_mod' un stride).symm
    have hrm : um % stride < H ^ 2 := hm.2
    have hrn : un % stride < H ^ 2 := hn.2
    have hdiff_abs : (m.1 - n.1).natAbs = if un ≤ um then um - un else un - um := by
      rw [hm_eq, hn_eq, show (a + (um : ℤ)) - (a + (un : ℤ)) = (um : ℤ) - (un : ℤ) by ring]
      split_ifs with hle
      · rw [← Int.ofNat_sub hle, Int.natAbs_natCast]
      · push Not at hle
        rw [show (um : ℤ) - (un : ℤ) = -((un - um : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hdiff_abs]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : um + H ≤ un := by
        have hstep : (um / stride + 1) * stride ≤ (un / stride) * stride :=
          Nat.mul_le_mul_right stride hlt
        have hmul : (um / stride + 1) * stride = (um / stride) * stride + H ^ 2 + H := by
          dsimp only [stride]; ring
        omega
      split_ifs <;> omega
    · have h1 : un + H ≤ um := by
        have hstep : (un / stride + 1) * stride ≤ (um / stride) * stride :=
          Nat.mul_le_mul_right stride hgt
        have hmul : (un / stride + 1) * stride = (un / stride) * stride + H ^ 2 + H := by
          dsimp only [stride]; ring
        omega
      split_ifs <;> omega
  -- Restrict `A` to `U := S.filter isBlockElem`
  let U := S.filter isBlockElem
  let fU : {x // x ∈ U} → {x // x ∈ S} := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
  have hfU : Function.Injective fU := fun x y h => Subtype.ext (congrArg (fun z : {z // z ∈ S} => z.1) h)
  let AU := A.submatrix fU fU
  have hAU : AU.IsHermitian := isHermitian_submatrix hA fU
  have hAU_zero : ∀ i j : {x // x ∈ U}, blockIdx i.1 ≠ blockIdx j.1 → AU i j = 0 := by
    intro i j hne
    exact hband (fU i) (fU j) (hblk_sep (fU i) (fU j)
      (Finset.mem_filter.mp i.2).2 (Finset.mem_filter.mp j.2).2 hne)
  -- `bad`: blocks `r ∈ range q` whose block matrix has an eigenvalue with `|λ| > α`
  let bad := (Finset.range q).filter fun r =>
    0 < (Finset.univ.filter fun i =>
      α < |(isHermitian_submatrix hAU (fun x : {x : {y // y ∈ U} // blockIdx x.1 = r} => x.1)).eigenvalues₀ i|).card
  let good := (Finset.range q).filter fun r => r ∉ bad
  -- Bound `bad.card ≤ #{|λ(AU)| > α} ≤ #{|λ(A)| > α} ≤ N / H³`
  have hAU_all_in : ∀ x : {y // y ∈ U}, blockIdx x.1 ∈ Finset.range q := fun x =>
    Finset.mem_range.mpr (Finset.mem_filter.mp x.2).2.1
  have hAU_card_eq : (Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ U}) =>
      α < |hAU.eigenvalues₀ i|).card =
      ∑ r ∈ Finset.range q,
        (Finset.univ.filter fun i =>
          α < |(isHermitian_submatrix hAU (fun x : {x : {y // y ∈ U} // blockIdx x.1 = r} => x.1)).eigenvalues₀ i|).card := by
    let eAll : {x : {y // y ∈ U} // blockIdx x.1 ∈ Finset.range q} ≃ {y // y ∈ U} :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, hAU_all_in x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hch : (AU.submatrix (fun x : {x : {y // y ∈ U} // blockIdx x.1 ∈ Finset.range q} => x.1)
        (fun x => x.1)).charpoly = AU.charpoly := by
      have hsub : AU.submatrix (fun x : {x : {y // y ∈ U} // blockIdx x.1 ∈ Finset.range q} => x.1)
          (fun x => x.1) = Matrix.reindex eAll.symm eAll.symm AU := rfl
      rw [hsub, Matrix.charpoly_reindex]
    have h1 := card_large_eigs_block_diag_eq_sum hAU (fun x => blockIdx x.1) hAU_zero (Finset.range q) α
    rw [card_eigenvalues₀_filter_eq_roots_charpoly _ (fun x => α < |x|), hch,
      ← card_eigenvalues₀_filter_eq_roots_charpoly hAU (fun x => α < |x|)] at h1
    exact h1
  have hbad_le_AU : bad.card ≤
      (Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ U}) => α < |hAU.eigenvalues₀ i|).card := by
    rw [hAU_card_eq]
    calc bad.card = ∑ _r ∈ bad, 1 := by simp
      _ ≤ ∑ r ∈ bad,
            (Finset.univ.filter fun i =>
              α < |(isHermitian_submatrix hAU (fun x : {x : {y // y ∈ U} // blockIdx x.1 = r} => x.1)).eigenvalues₀ i|).card :=
          Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ Finset.range q, _ :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hbad_le_A : (bad.card : ℝ) ≤ (N : ℝ) / (H : ℝ) ^ 3 := by
    have h1 : (bad.card : ℝ) ≤ ((Finset.univ.filter fun i => α < |hA.eigenvalues₀ i|).card : ℝ) := by
      exact_mod_cast hbad_le_AU.trans (card_large_eigenvalues_submatrix_le hA hfU hα)
    exact h1.trans hcount
  -- Define `E := I.filter (fun n => blockIdx n ∈ good ∧ (n - a).toNat % stride < H ^ 2)`
  let E := I.filter fun n => blockIdx n ∈ good ∧ (n - a).toNat % stride < H ^ 2
  refine ⟨E, Finset.filter_subset _ _, ?_, ?_⟩
  · -- Bound `|I \ E| ≤ q * H + stride + bad.card * H^2 ≤ 3 * N / H`
    let gapSet := I.filter fun n => blockIdx n < q ∧ H ^ 2 ≤ (n - a).toNat % stride
    let tailSet := I.filter fun n => q ≤ blockIdx n
    let badSet := I.filter fun n => blockIdx n ∈ bad ∧ (n - a).toNat % stride < H ^ 2
    have hcov : I \ E ⊆ gapSet ∪ tailSet ∪ badSet := by
      intro n hn
      obtain ⟨hnI, hnE⟩ := Finset.mem_sdiff.mp hn
      simp only [E, Finset.mem_filter, hnI, true_and, not_and_or] at hnE
      simp only [Finset.mem_union, gapSet, tailSet, badSet, Finset.mem_filter, hnI, true_and]
      by_cases hq : blockIdx n < q
      · by_cases hrem : (n - a).toNat % stride < H ^ 2
        · right
          refine ⟨?_, hrem⟩
          rcases hnE with hnotgood | hnotrem
          · simp only [good, Finset.mem_filter, Finset.mem_range, hq, true_and, not_not] at hnotgood
            exact hnotgood
          · exact absurd hrem hnotrem
        · left; left; exact ⟨hq, not_lt.mp hrem⟩
      · left; right; exact not_lt.mp hq
    have hgap_card : gapSet.card ≤ q * H := by
      have hinj : ∀ n ∈ gapSet, (blockIdx n, (n - a).toNat % stride - H ^ 2) ∈
          Finset.range q ×ˢ Finset.range H := fun n hn => by
        have ⟨hnI, hq, hge⟩ := Finset.mem_filter.mp hn
        have hlt : (n - a).toNat % stride < stride := Nat.mod_lt _ hstride_pos
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq, Finset.mem_range.mpr (by omega)⟩
      have hle := Finset.card_le_card_of_injOn
        (fun n : ℤ => (blockIdx n, (n - a).toNat % stride - H ^ 2))
        (fun n hn => hinj n hn)
        (fun x hx y hy hxy => by
          have hxI := (Finset.mem_filter.mp hx).1; have hyI := (Finset.mem_filter.mp hy).1
          have hxge := (Finset.mem_filter.mp hx).2.2; have hyge := (Finset.mem_filter.mp hy).2.2
          have hqeq : (x - a).toNat / stride = (y - a).toNat / stride := congrArg Prod.fst hxy
          have hreq : (x - a).toNat % stride - H ^ 2 = (y - a).toNat % stride - H ^ 2 := congrArg Prod.snd hxy
          have hmod : (x - a).toNat % stride = (y - a).toNat % stride := by omega
          have hnat : (x - a).toNat = (y - a).toNat := by
            rw [← Nat.div_add_mod (x - a).toNat stride, ← Nat.div_add_mod (y - a).toNat stride, hqeq, hmod]
          have hxa : a ≤ x := (Finset.mem_Icc.mp hxI).1
          have hya : a ≤ y := (Finset.mem_Icc.mp hyI).1
          have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr hxa)
          have h2 := Int.toNat_of_nonneg (sub_nonneg.mpr hya)
          omega)
      simpa [Finset.card_product, Finset.card_range] using hle
    have htail_card : tailSet.card ≤ stride := by
      have hab : a ≤ b := by
        by_contra hlt; push Not at hlt
        have hN0 : N = 0 := by simp [N, I, hlt]
        have : 0 < H ^ 3 := by positivity
        omega
      have hinj : ∀ n ∈ tailSet, (n - a).toNat - q * stride ∈ Finset.range stride := fun n hn => by
        have ⟨hnI, hqge⟩ := Finset.mem_filter.mp hn
        have hxa : a ≤ n := (Finset.mem_Icc.mp hnI).1
        have hxb : n ≤ b := (Finset.mem_Icc.mp hnI).2
        have hltN : (n - a).toNat < N := by
          have hcardI : N = (b + 1 - a).toNat := Int.card_Icc a b
          omega
        have hN_lt : N < q * stride + stride := by
          have hdm := Nat.div_add_mod' N stride
          have hml := Nat.mod_lt N hstride_pos
          dsimp only [q]
          omega
        have hge_qs : q * stride ≤ (n - a).toNat := by
          have hdm := Nat.div_mul_le_self (n - a).toNat stride
          exact (Nat.mul_le_mul_right stride hqge).trans hdm
        exact Finset.mem_range.mpr (by omega)
      have hle := Finset.card_le_card_of_injOn (fun n : ℤ => (n - a).toNat - q * stride)
        (fun n hn => hinj n hn)
        (fun x hx y hy hxy => by
          have hxI := (Finset.mem_filter.mp hx).1; have hyI := (Finset.mem_filter.mp hy).1
          have hxge : q * stride ≤ (x - a).toNat :=
            (Nat.mul_le_mul_right stride (Finset.mem_filter.mp hx).2).trans (Nat.div_mul_le_self _ _)
          have hyge : q * stride ≤ (y - a).toNat :=
            (Nat.mul_le_mul_right stride (Finset.mem_filter.mp hy).2).trans (Nat.div_mul_le_self _ _)
          have hxy' : (x - a).toNat - q * stride = (y - a).toNat - q * stride := hxy
          have hnat : (x - a).toNat = (y - a).toNat := by omega
          have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_Icc.mp hxI).1)
          have h2 := Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_Icc.mp hyI).1)
          omega)
      simpa [Finset.card_range] using hle
    have hbadSet_card : badSet.card ≤ bad.card * H ^ 2 := by
      have hinj : ∀ n ∈ badSet, (blockIdx n, (n - a).toNat % stride) ∈
          bad ×ˢ Finset.range (H ^ 2) := fun n hn => by
        have ⟨_, hb, hrem⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_product.mpr ⟨hb, Finset.mem_range.mpr hrem⟩
      have hle := Finset.card_le_card_of_injOn (fun n : ℤ => (blockIdx n, (n - a).toNat % stride))
        (fun n hn => hinj n hn)
        (fun x hx y hy hxy => by
          have hxI := (Finset.mem_filter.mp hx).1; have hyI := (Finset.mem_filter.mp hy).1
          have hqeq : (x - a).toNat / stride = (y - a).toNat / stride := congrArg Prod.fst hxy
          have hmod : (x - a).toNat % stride = (y - a).toNat % stride := congrArg Prod.snd hxy
          have hnat : (x - a).toNat = (y - a).toNat := by
            rw [← Nat.div_add_mod (x - a).toNat stride, ← Nat.div_add_mod (y - a).toNat stride, hqeq, hmod]
          have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_Icc.mp hxI).1)
          have h2 := Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_Icc.mp hyI).1)
          omega)
      simpa [Finset.card_product, Finset.card_range] using hle
    have htot_nat : (I \ E).card ≤ q * H + stride + bad.card * H ^ 2 :=
      (Finset.card_le_card hcov).trans
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _ |>.trans
            (by omega)))
    have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
    have hqH_le : ((q * H : ℕ) : ℝ) ≤ (N : ℝ) / (H : ℝ) := by
      rw [le_div_iff₀ hH_pos]
      have hnat : q * H * H ≤ N := by
        calc q * H * H = q * H ^ 2 := by ring
          _ ≤ q * stride := Nat.mul_le_mul_left q (by dsimp only [stride]; omega)
          _ ≤ N := Nat.div_mul_le_self N stride
      exact_mod_cast hnat
    have hstride_le : (stride : ℝ) ≤ (N : ℝ) / (H : ℝ) := by
      rw [le_div_iff₀ hH_pos]
      have hnat : stride * H ≤ N := by
        have hH1 : H ≤ H ^ 2 := by nlinarith
        have h1 : stride * H ≤ 2 * H ^ 3 := by dsimp only [stride]; nlinarith
        omega
      exact_mod_cast hnat
    have hbadH2_le : ((bad.card * H ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (H : ℝ) := by
      push_cast
      calc (bad.card : ℝ) * (H : ℝ) ^ 2 ≤ ((N : ℝ) / (H : ℝ) ^ 3) * (H : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hbad_le_A (by positivity)
        _ = (N : ℝ) / (H : ℝ) := by field_simp
    have htot_r : ((I \ E).card : ℝ) ≤ ((q * H : ℕ) : ℝ) + (stride : ℝ) + ((bad.card * H ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast htot_nat
    have hsum3 : (N : ℝ) / (H : ℝ) + (N : ℝ) / (H : ℝ) + (N : ℝ) / (H : ℝ) = 3 * (N : ℝ) / (H : ℝ) := by ring
    linarith
  · -- Every eigenvalue of `A|_{S ∩ E}` has `|λ| ≤ α` via `all_eigs_le_of_blocks_le` on `good`
    have hblocks_good : ∀ r ∈ good, ∀ j,
        |(isHermitian_submatrix hAU (fun x : {x : {y // y ∈ U} // blockIdx x.1 = r} => x.1)).eigenvalues₀ j| ≤ α := by
      intro r hr j
      have hnotbad : r ∉ bad := (Finset.mem_filter.mp hr).2
      have hcard0 : (Finset.univ.filter fun i =>
          α < |(isHermitian_submatrix hAU (fun x : {x : {y // y ∈ U} // blockIdx x.1 = r} => x.1)).eigenvalues₀ i|).card = 0 := by
        by_contra hne
        apply hnotbad
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, Nat.pos_of_ne_zero hne⟩
      by_contra hgt; push Not at hgt
      have hpos : 0 < (Finset.univ.filter fun i =>
          α < |(isHermitian_submatrix hAU (fun x : {x : {y // y ∈ U} // blockIdx x.1 = r} => x.1)).eigenvalues₀ i|).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩⟩
      omega
    have hgood_bound := all_eigs_le_of_blocks_le hAU (fun x => blockIdx x.1) hAU_zero good hblocks_good
    -- Identify `A|_{S ∩ E}` with `AU|_{blockIdx ∈ good}` via bijection `eSE`
    let eSE : {x : ℤ // x ∈ S ∩ E} ≃ {x : {y // y ∈ U} // blockIdx x.1 ∈ good} :=
      { toFun := fun x =>
          let hxS := (Finset.mem_inter.mp x.2).1
          let hxE := (Finset.mem_inter.mp x.2).2
          let hgood := (Finset.mem_filter.mp hxE).2.1
          let hrem := (Finset.mem_filter.mp hxE).2.2
          let hq := Finset.mem_range.mp (Finset.mem_filter.mp hgood).1
          ⟨⟨x.1, Finset.mem_filter.mpr ⟨hxS, hq, hrem⟩⟩, hgood⟩
        invFun := fun x =>
          let hxS := (Finset.mem_filter.mp x.1.2).1
          let hrem := (Finset.mem_filter.mp x.1.2).2.2
          ⟨x.1.1, Finset.mem_inter.mpr ⟨hxS, Finset.mem_filter.mpr ⟨hS hxS, x.2, hrem⟩⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hM_eq : (A.submatrix (fun x : {x // x ∈ S ∩ E} => (⟨x.1, (Finset.mem_inter.mp x.2).1⟩ : {x // x ∈ S}))
          (fun x => ⟨x.1, (Finset.mem_inter.mp x.2).1⟩)) =
        Matrix.reindex eSE.symm eSE.symm
          (AU.submatrix (fun x : {x : {y // y ∈ U} // blockIdx x.1 ∈ good} => x.1) (fun x => x.1)) := rfl
    have hch : (A.submatrix (fun x : {x // x ∈ S ∩ E} => (⟨x.1, (Finset.mem_inter.mp x.2).1⟩ : {x // x ∈ S}))
          (fun x => ⟨x.1, (Finset.mem_inter.mp x.2).1⟩)).charpoly =
        (AU.submatrix (fun x : {x : {y // y ∈ U} // blockIdx x.1 ∈ good} => x.1) (fun x => x.1)).charpoly := by
      rw [hM_eq, Matrix.charpoly_reindex]
    intro j
    by_contra hgt; push Not at hgt
    have hpos : 0 < (Finset.univ.filter fun i =>
        α < |(isHermitian_submatrix hA (fun x : {x // x ∈ S ∩ E} =>
          (⟨x.1, (Finset.mem_inter.mp x.2).1⟩ : {x // x ∈ S}))).eigenvalues₀ i|).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩⟩
    rw [card_eigenvalues₀_filter_eq_roots_charpoly _ (fun x => α < |x|), hch,
      ← card_eigenvalues₀_filter_eq_roots_charpoly
        (isHermitian_submatrix hAU (fun x : {x : {y // y ∈ U} // blockIdx x.1 ∈ good} => x.1))
        (fun x => α < |x|)] at hpos
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    exact not_lt.mpr (hgood_bound k) (Finset.mem_filter.mp hk).2

/-- Concrete non-vacuity witness for `charpoly_eq_mul_of_block_split` on the `2 × 2` diagonal
matrix `!![2, 0; 0, 5]`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 5]
    A.charpoly =
      (A.submatrix (fun x : {i : Fin 2 // i.1 = 0} => x.1) (fun x => x.1)).charpoly *
      (A.submatrix (fun x : {i : Fin 2 // ¬ i.1 = 0} => x.1) (fun x => x.1)).charpoly := by
  refine charpoly_eq_mul_of_block_split !![2, 0; 0, 5] (fun i : Fin 2 => i.1 = 0) ?_
  intro i j hne; fin_cases i <;> fin_cases j <;> simp_all

end

end BallotBessel.PilatteDecoupling
