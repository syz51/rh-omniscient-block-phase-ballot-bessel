/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteDecoupling.PolyRootTransfer
import BallotBessel.PilatteDecoupling.TypicalRowBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Transfer from `M_Y` to `A_Y|_{I_typ}` (`Pilatte` §4.3, Lemma 4.15)

Pure-Mathlib (`Bucket B = 0`) formalization of Pilatte (`arXiv:2310.19357`) Lemma 4.15:
1. `iharaB_lipschitz_rayleigh`: Rayleigh Lipschitz bound on `u ↦ iharaB I w u` over `[-1/2, 1/2]`.
2. **Pilatte Lemma 4.15 (`pilatte_lemma_4_15`):** For `2 ≤ R` and `5 * (3 * V)^{J'} ≤ R²`,
   the number of eigenvalues `μ` of `A_Y|_{I_typ}` with `|μ| > 2 R` is at most the number of
   complex eigenvalues `λ` of `M_Y` with `‖λ‖ > R`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical Matrix
open Finset Matrix Polynomial Real BallotBessel.PilatteWalks

noncomputable section

/-! ## Part 4: Pilatte Lemma 4.15 (Spectral Transfer from `M_Y` to `A_Y|_{I_typ}`) -/

/-- Lipschitz bound on `u ↦ iharaB I w u` over `[-1/2, 1/2]` when `|w| ≤ 1`. -/
lemma iharaB_lipschitz_rayleigh {I : Finset ℤ} {w : ℤ → ℤ → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_le : ∀ x y, |w x y| ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u₁ u₂ : ℝ, |u₁| ≤ 1 / 2 → |u₂| ≤ 1 / 2 →
      ∀ v : {x // x ∈ I} → ℝ,
        |v ⬝ᵥ ((iharaB I w u₁ - iharaB I w u₂) *ᵥ v)| ≤ L * |u₁ - u₂| * (v ⬝ᵥ v) := by
  let L : ℝ := 5 * ((I.card : ℝ) ^ 2 + 1)
  refine ⟨L, by positivity, fun u₁ u₂ hu₁ hu₂ v => ?_⟩
  have hden : ∀ u : ℝ, |u| ≤ 1 / 2 → ∀ x y, (3 / 4 : ℝ) ≤ 1 - u ^ 2 * w x y ^ 2 := fun u hu x y => by
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs u, abs_nonneg u]
    have hw2 : w x y ^ 2 ≤ 1 := by nlinarith [hw_le x y, sq_abs (w x y), abs_nonneg (w x y)]
    nlinarith [sq_nonneg u, sq_nonneg (w x y)]
  -- Entrywise Lipschitz bound on `u / (1 - u² w²)` and `u² / (1 - u² w²)`
  have hlip1 : ∀ x y : ℤ,
      |u₁ * w x y ^ 2 / (1 - u₁ ^ 2 * w x y ^ 2) - u₂ * w x y ^ 2 / (1 - u₂ ^ 2 * w x y ^ 2)| ≤
        3 * |u₁ - u₂| := fun x y => by
    have hd1 : (3 / 4 : ℝ) ≤ 1 - u₁ ^ 2 * w x y ^ 2 := hden u₁ hu₁ x y
    have hd2 : (3 / 4 : ℝ) ≤ 1 - u₂ ^ 2 * w x y ^ 2 := hden u₂ hu₂ x y
    have hd1_ne : 1 - u₁ ^ 2 * w x y ^ 2 ≠ 0 := by linarith
    have hd2_ne : 1 - u₂ ^ 2 * w x y ^ 2 ≠ 0 := by linarith
    have hden_pos : 0 < (1 - u₁ ^ 2 * w x y ^ 2) * (1 - u₂ ^ 2 * w x y ^ 2) :=
      mul_pos (by linarith) (by linarith)
    have hw2 : w x y ^ 2 ≤ 1 := by nlinarith [hw_le x y, sq_abs (w x y), abs_nonneg (w x y)]
    have hid : u₁ * w x y ^ 2 / (1 - u₁ ^ 2 * w x y ^ 2) - u₂ * w x y ^ 2 / (1 - u₂ ^ 2 * w x y ^ 2) =
        (u₁ - u₂) * (w x y ^ 2 * (1 + u₁ * u₂ * w x y ^ 2)) /
          ((1 - u₁ ^ 2 * w x y ^ 2) * (1 - u₂ ^ 2 * w x y ^ 2)) := by
      rw [div_sub_div _ _ hd1_ne hd2_ne]; congr 1; ring
    rw [hid, abs_div, abs_of_pos hden_pos, abs_mul, div_le_iff₀ hden_pos]
    have hu12 : |u₁ * u₂| ≤ 1 / 4 := by rw [abs_mul]; nlinarith [abs_nonneg u₁, abs_nonneg u₂]
    have hnum : |w x y ^ 2 * (1 + u₁ * u₂ * w x y ^ 2)| ≤ 5 / 4 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have h1 : |1 + u₁ * u₂ * w x y ^ 2| ≤ 1 + |u₁ * u₂| * w x y ^ 2 := by
        calc |1 + u₁ * u₂ * w x y ^ 2| ≤ |(1 : ℝ)| + |u₁ * u₂ * w x y ^ 2| := abs_add_le _ _
          _ = 1 + |u₁ * u₂| * w x y ^ 2 := by
              rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg (w x y))]
      have h2 : |1 + u₁ * u₂ * w x y ^ 2| ≤ 5 / 4 := h1.trans (by nlinarith [sq_nonneg (w x y)])
      nlinarith [sq_nonneg (w x y)]
    have hden_ge : (9 / 16 : ℝ) ≤ (1 - u₁ ^ 2 * w x y ^ 2) * (1 - u₂ ^ 2 * w x y ^ 2) := by
      nlinarith
    nlinarith [hden_ge, hnum, abs_nonneg (u₁ - u₂)]
  have hlip2 : ∀ x y : ℤ,
      |u₁ ^ 2 * w x y ^ 3 / (1 - u₁ ^ 2 * w x y ^ 2) - u₂ ^ 2 * w x y ^ 3 / (1 - u₂ ^ 2 * w x y ^ 2)| ≤
        2 * |u₁ - u₂| := fun x y => by
    have hd1 : (3 / 4 : ℝ) ≤ 1 - u₁ ^ 2 * w x y ^ 2 := hden u₁ hu₁ x y
    have hd2 : (3 / 4 : ℝ) ≤ 1 - u₂ ^ 2 * w x y ^ 2 := hden u₂ hu₂ x y
    have hd1_ne : 1 - u₁ ^ 2 * w x y ^ 2 ≠ 0 := by linarith
    have hd2_ne : 1 - u₂ ^ 2 * w x y ^ 2 ≠ 0 := by linarith
    have hden_pos : 0 < (1 - u₁ ^ 2 * w x y ^ 2) * (1 - u₂ ^ 2 * w x y ^ 2) :=
      mul_pos (by linarith) (by linarith)
    have hw3 : |w x y ^ 3| ≤ 1 := by
      rw [abs_pow]; nlinarith [hw_le x y, sq_nonneg |w x y|, abs_nonneg (w x y)]
    have hid : u₁ ^ 2 * w x y ^ 3 / (1 - u₁ ^ 2 * w x y ^ 2) - u₂ ^ 2 * w x y ^ 3 / (1 - u₂ ^ 2 * w x y ^ 2) =
        (u₁ - u₂) * ((u₁ + u₂) * w x y ^ 3) /
          ((1 - u₁ ^ 2 * w x y ^ 2) * (1 - u₂ ^ 2 * w x y ^ 2)) := by
      rw [div_sub_div _ _ hd1_ne hd2_ne]; congr 1; ring
    rw [hid, abs_div, abs_of_pos hden_pos, abs_mul, div_le_iff₀ hden_pos]
    have hsum : |u₁ + u₂| ≤ 1 := (abs_add_le u₁ u₂).trans (by linarith)
    have hnum : |(u₁ + u₂) * w x y ^ 3| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (u₁ + u₂), abs_nonneg (w x y ^ 3)]
    have hden_ge : (9 / 16 : ℝ) ≤ (1 - u₁ ^ 2 * w x y ^ 2) * (1 - u₂ ^ 2 * w x y ^ 2) := by
      nlinarith
    nlinarith [hden_ge, hnum, abs_nonneg (u₁ - u₂)]
  have hrow : ∀ x : {x // x ∈ I}, ∑ y : {x // x ∈ I}, |(iharaB I w u₁ - iharaB I w u₂) x y| ≤
      L * |u₁ - u₂| := fun x => by
    have hdiag_le : |(iharaB I w u₁ - iharaB I w u₂) x x| ≤ (3 * (I.card : ℝ) + 2) * |u₁ - u₂| := by
      simp only [Matrix.sub_apply, iharaB, adjMatrixK, iharaD, iharaO, Matrix.smul_apply,
        smul_eq_mul, ↓reduceIte]
      have hrew : (w x.1 x.1 - u₁ * ((∑ z ∈ I, w x.1 z ^ 2 / (1 - u₁ ^ 2 * w x.1 z ^ 2)) -
            u₁ * w x.1 x.1 ^ 3 / (1 - u₁ ^ 2 * w x.1 x.1 ^ 2))) -
          (w x.1 x.1 - u₂ * ((∑ z ∈ I, w x.1 z ^ 2 / (1 - u₂ ^ 2 * w x.1 z ^ 2)) -
            u₂ * w x.1 x.1 ^ 3 / (1 - u₂ ^ 2 * w x.1 x.1 ^ 2))) =
          -(∑ z ∈ I, (u₁ * w x.1 z ^ 2 / (1 - u₁ ^ 2 * w x.1 z ^ 2) -
              u₂ * w x.1 z ^ 2 / (1 - u₂ ^ 2 * w x.1 z ^ 2))) +
            (u₁ ^ 2 * w x.1 x.1 ^ 3 / (1 - u₁ ^ 2 * w x.1 x.1 ^ 2) -
              u₂ ^ 2 * w x.1 x.1 ^ 3 / (1 - u₂ ^ 2 * w x.1 x.1 ^ 2)) := by
        have h1 : ∀ u : ℝ, ∑ z ∈ I, u * w x.1 z ^ 2 / (1 - u ^ 2 * w x.1 z ^ 2) =
            u * ∑ z ∈ I, w x.1 z ^ 2 / (1 - u ^ 2 * w x.1 z ^ 2) := fun u => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
        rw [Finset.sum_sub_distrib, h1 u₁, h1 u₂]; ring
      rw [hrew]
      let sTerm : ℝ := ∑ z ∈ I, (u₁ * w x.1 z ^ 2 / (1 - u₁ ^ 2 * w x.1 z ^ 2) -
          u₂ * w x.1 z ^ 2 / (1 - u₂ ^ 2 * w x.1 z ^ 2))
      let tTerm : ℝ := u₁ ^ 2 * w x.1 x.1 ^ 3 / (1 - u₁ ^ 2 * w x.1 x.1 ^ 2) -
          u₂ ^ 2 * w x.1 x.1 ^ 3 / (1 - u₂ ^ 2 * w x.1 x.1 ^ 2)
      have hsum_le : |sTerm| ≤ 3 * (I.card : ℝ) * |u₁ - u₂| := by
        calc |sTerm| ≤ ∑ z ∈ I, |u₁ * w x.1 z ^ 2 / (1 - u₁ ^ 2 * w x.1 z ^ 2) -
                u₂ * w x.1 z ^ 2 / (1 - u₂ ^ 2 * w x.1 z ^ 2)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _z ∈ I, 3 * |u₁ - u₂| := Finset.sum_le_sum fun z _ => hlip1 x.1 z
          _ = 3 * (I.card : ℝ) * |u₁ - u₂| := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      calc |-sTerm + tTerm| ≤ |-sTerm| + |tTerm| := abs_add_le _ _
        _ = |sTerm| + |tTerm| := by rw [abs_neg]
        _ ≤ 3 * (I.card : ℝ) * |u₁ - u₂| + 2 * |u₁ - u₂| := add_le_add hsum_le (hlip2 x.1 x.1)
        _ = (3 * (I.card : ℝ) + 2) * |u₁ - u₂| := by ring
    have hoff_le : ∀ y : {x // x ∈ I}, y ≠ x →
        |(iharaB I w u₁ - iharaB I w u₂) x y| ≤ 2 * |u₁ - u₂| := fun y hyx => by
      simp only [Matrix.sub_apply, iharaB, adjMatrixK, iharaD, iharaO, Matrix.smul_apply,
        smul_eq_mul, Ne.symm hyx, ↓reduceIte, zero_sub, mul_neg, sub_neg_eq_add]
      have hrew : (w x.1 y.1 + u₁ * (u₁ * w x.1 y.1 ^ 3 / (1 - u₁ ^ 2 * w x.1 y.1 ^ 2))) -
          (w x.1 y.1 + u₂ * (u₂ * w x.1 y.1 ^ 3 / (1 - u₂ ^ 2 * w x.1 y.1 ^ 2))) =
          u₁ ^ 2 * w x.1 y.1 ^ 3 / (1 - u₁ ^ 2 * w x.1 y.1 ^ 2) -
          u₂ ^ 2 * w x.1 y.1 ^ 3 / (1 - u₂ ^ 2 * w x.1 y.1 ^ 2) := by ring
      rw [hrew]; exact hlip2 x.1 y.1
    calc ∑ y : {x // x ∈ I}, |(iharaB I w u₁ - iharaB I w u₂) x y|
        ≤ ∑ _y : {x // x ∈ I}, (3 * (I.card : ℝ) + 2) * |u₁ - u₂| := Finset.sum_le_sum fun y _ => by
          by_cases h : y = x
          · subst h; exact hdiag_le
          · exact (hoff_le y h).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) I.card, abs_nonneg (u₁ - u₂)])
      _ = (I.card : ℝ) * ((3 * (I.card : ℝ) + 2) * |u₁ - u₂|) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ L * |u₁ - u₂| := by
          dsimp only [L]
          have hI : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
          nlinarith [sq_nonneg ((I.card : ℝ) - 1), abs_nonneg (u₁ - u₂)]
  have hsymm : ∀ x y, (iharaB I w u₁ - iharaB I w u₂) x y = (iharaB I w u₁ - iharaB I w u₂) y x := by
    intro x y
    have h1 := congrFun (congrFun (iharaB_isHermitian I hw_symm u₁).eq x) y
    have h2 := congrFun (congrFun (iharaB_isHermitian I hw_symm u₂).eq x) y
    simp only [Matrix.conjTranspose_apply, star_trivial] at h1 h2
    simp only [Matrix.sub_apply]; linarith
  have hcol : ∀ y : {x // x ∈ I}, ∑ x : {x // x ∈ I}, |(iharaB I w u₁ - iharaB I w u₂) x y| ≤
      L * |u₁ - u₂| := fun y => by simpa only [hsymm] using hrow y
  exact l1_linf_rayleigh_bound _ (by positivity) hrow hcol v

private lemma continuous_finset_prod' {α : Type*} (s : Finset α) (F : α → ℝ → ℝ)
    (hF : ∀ a ∈ s, Continuous (F a)) : Continuous (fun u => ∏ a ∈ s, F a u) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_finset_prod' {α : Type*} (s : Finset α) (F : α → ℝ → ℝ) (t : Set ℝ)
    (hF : ∀ a ∈ s, ContinuousOn (F a) t) : ContinuousOn (fun u => ∏ a ∈ s, F a u) t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

/-- **Pilatte Lemma 4.15 (`pilatte_lemma_4_15`):**
Let `P` be a `PrimeFamily P H₀ H V` with `1 ≤ J'`, `|c d| ≤ 1`, `Y : Set ℤ`, `I : Finset ℤ`,
and `R : ℝ` with `2 ≤ R` and `5 * (3 * V) ^ J' ≤ R ^ 2`.
Then the number of eigenvalues `μ` of `A_Y|_{I_typ}` with `|μ| > 2 * R` is at most the number of
complex eigenvalues `λ` of `M_Y` with `‖λ‖ > R`. -/
theorem pilatte_lemma_4_15 {J' : ℕ} (hJ' : 1 ≤ J')
    {P : Fin J' → Finset ℕ} {H₀ H V : ℝ} (hP : PrimeFamily P H₀ H V)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1) (Y : Set ℤ) (I : Finset ℤ)
    {R : ℝ} (hR2 : 2 ≤ R) (hRsq : 5 * (3 * V) ^ J' ≤ R ^ 2) :
    let w := centeredWeight c P Y I
    let Ityp := typicalPrimeSet P V I
    let inc : {x // x ∈ Ityp} → {x // x ∈ I} := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
    let hAtyp := isHermitian_submatrix (iharaB_isHermitian I (centeredWeight_symm c P Y I) 0) inc
    let M_Y := nbMatrix (primeDirEdges P I) w
    (Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ Ityp}) =>
      2 * R < |hAtyp.eigenvalues₀ i|).card ≤
      ((M_Y.map Complex.ofReal).charpoly.roots.filter fun z => R < ‖z‖).card := by
  intro w Ityp inc hAtyp M_Y
  have hR_pos : 0 < R := by linarith
  set u₀ : ℝ := R⁻¹
  have hu₀_pos : 0 < u₀ := inv_pos.mpr hR_pos
  have hu₀_le : u₀ ≤ 1 / 2 := by
    rw [show u₀ = 1 / R from one_div R |>.symm]
    exact one_div_le_one_div_of_le (by norm_num) hR2
  have hinc_inj : Function.Injective inc := fun x y h =>
    Subtype.ext (congrArg (Subtype.val : {x // x ∈ I} → ℤ) h)
  -- Identify `iharaB I w 0` with `adjMatrixK I w`
  have hB0 : iharaB I w 0 = adjMatrixK I w := by simp [iharaB]
  let hB : ∀ u : ℝ, (iharaB I w u).IsHermitian := fun u =>
    iharaB_isHermitian I (centeredWeight_symm c P Y I) u
  let f : Fin (Fintype.card {x // x ∈ I}) → ℝ → ℝ := fun i u => 1 - u * (hB u).eigenvalues₀ i
  let g : ℝ → ℝ := fun u => ∏ e ∈ posEdges (primeDirEdges P I), (1 - u ^ 2 * w e.1 e.2 ^ 2)
  have hfact_all : ∀ u : ℝ, |u| ≤ 1 / 2 →
      (revCharpoly M_Y).eval u = (∏ i : Fin (Fintype.card {x // x ∈ I}), f i u) * g u := fun u hu => by
    rw [revCharpoly_eval]
    exact det_one_sub_nbMatrix_eq_prod_eigs (primeDirEdges_mem_I P I) (primeDirEdges_symm P I)
      (primeDirEdges_loopless hP I) (centeredWeight_symm c P Y I)
      (centeredWeight_supp_primeDirEdges c P Y I) (abs_centeredWeight_le_one hc hP Y I)
      (lt_of_le_of_lt hu (by norm_num))
  -- Global Lipschitz constant for every `f i` on `[-1/2, 1/2]`
  obtain ⟨L, hL_nn, hL_ray⟩ := iharaB_lipschitz_rayleigh (centeredWeight_symm c P Y I)
    (abs_centeredWeight_le_one hc hP Y I)
  have hB_norm : ∀ u : ℝ, |u| ≤ 1 / 2 → ∀ i, |(hB u).eigenvalues₀ i| ≤ (I.card : ℝ) + L := fun u hu i => by
    have h0_bound : ∀ v : {x // x ∈ I} → ℝ, |v ⬝ᵥ (iharaB I w 0 *ᵥ v)| ≤ (I.card : ℝ) * (v ⬝ᵥ v) := by
      have hrow0 : ∀ x : {x // x ∈ I}, ∑ y : {x // x ∈ I}, |iharaB I w 0 x y| ≤ (I.card : ℝ) := fun x => by
        rw [hB0]
        calc ∑ y : {x // x ∈ I}, |w x.1 y.1| ≤ ∑ _y : {x // x ∈ I}, (1 : ℝ) :=
              Finset.sum_le_sum fun y _ => abs_centeredWeight_le_one hc hP Y I x.1 y.1
          _ = (I.card : ℝ) := by simp
      have hcol0 : ∀ y : {x // x ∈ I}, ∑ x : {x // x ∈ I}, |iharaB I w 0 x y| ≤ (I.card : ℝ) := fun y => by
        rw [hB0]
        calc ∑ x : {x // x ∈ I}, |w x.1 y.1| ≤ ∑ _x : {x // x ∈ I}, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => abs_centeredWeight_le_one hc hP Y I x.1 y.1
          _ = (I.card : ℝ) := by simp
      exact l1_linf_rayleigh_bound _ (Nat.cast_nonneg _) hrow0 hcol0
    have hdiff := abs_eigenvalues₀_sub_le (hB u) (hB 0) (hL_ray u 0 hu (by simp)) i
    have h0_eig : |(hB 0).eigenvalues₀ i| ≤ (I.card : ℝ) := by
      have hspec := symEigVec_mulVec (hB 0) i
      have hdot := symEigVec_dotProduct (hB 0) i i
      simp only [↓reduceIte] at hdot
      have hq : symEigVec (hB 0) i ⬝ᵥ (iharaB I w 0 *ᵥ symEigVec (hB 0) i) = (hB 0).eigenvalues₀ i := by
        rw [hspec, dotProduct_smul, hdot, smul_eq_mul, mul_one]
      have hb := h0_bound (symEigVec (hB 0) i)
      rwa [hq, hdot, mul_one] at hb
    have hu_le1 : |u - 0| ≤ 1 := by simpa using hu.trans (by norm_num)
    have hsub_le : |(hB u).eigenvalues₀ i - (hB 0).eigenvalues₀ i| ≤ L :=
      hdiff.trans (by nlinarith)
    have htri := abs_add_le ((hB u).eigenvalues₀ i - (hB 0).eigenvalues₀ i) ((hB 0).eigenvalues₀ i)
    rw [sub_add_cancel] at htri; linarith
  have hf_lip : ∀ i : Fin (Fintype.card {x // x ∈ I}),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u₁ u₂ : ℝ, |u₁| ≤ 1 / 2 → |u₂| ≤ 1 / 2 →
        |f i u₁ - f i u₂| ≤ K * |u₁ - u₂| := fun i => by
    refine ⟨(I.card : ℝ) + 2 * L, by positivity, fun u₁ u₂ hu₁ hu₂ => ?_⟩
    have hrew : f i u₁ - f i u₂ = -(u₁ - u₂) * (hB u₁).eigenvalues₀ i -
        u₂ * ((hB u₁).eigenvalues₀ i - (hB u₂).eigenvalues₀ i) := by dsimp only [f]; ring
    rw [hrew]
    have h1 := hB_norm u₁ hu₁ i
    have h2 := abs_eigenvalues₀_sub_le (hB u₁) (hB u₂) (hL_ray u₁ u₂ hu₁ hu₂) i
    calc |-(u₁ - u₂) * (hB u₁).eigenvalues₀ i - u₂ * ((hB u₁).eigenvalues₀ i - (hB u₂).eigenvalues₀ i)|
        ≤ |-(u₁ - u₂) * (hB u₁).eigenvalues₀ i| + |u₂ * ((hB u₁).eigenvalues₀ i - (hB u₂).eigenvalues₀ i)| :=
          abs_sub _ _
      _ = |u₁ - u₂| * |(hB u₁).eigenvalues₀ i| + |u₂| * |(hB u₁).eigenvalues₀ i - (hB u₂).eigenvalues₀ i| := by
          rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |u₁ - u₂| * ((I.card : ℝ) + L) + (1 / 2) * (L * |u₁ - u₂|) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul hu₂ h2 (abs_nonneg _) (by norm_num))
      _ ≤ ((I.card : ℝ) + 2 * L) * |u₁ - u₂| := by nlinarith [abs_nonneg (u₁ - u₂)]
  have hg_cont : Continuous g := by
    change Continuous (fun u => ∏ e ∈ posEdges (primeDirEdges P I), (1 - u ^ 2 * w e.1 e.2 ^ 2))
    refine continuous_finset_prod' (posEdges (primeDirEdges P I)) (fun e u => 1 - u ^ 2 * w e.1 e.2 ^ 2) ?_
    intro e _
    exact continuous_const.sub ((continuous_pow 2).mul (continuous_const (y := w e.1 e.2 ^ 2)))
  have hf_cont : ∀ i, ContinuousOn (f i) (Set.Icc (-u₀) u₀) := fun i => by
    obtain ⟨K, hK_nn, hK⟩ := hf_lip i
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (K + 1), by positivity, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    have hx' : |x| ≤ 1 / 2 := (abs_le.mpr hx).trans hu₀_le
    have hy' : |y| ≤ 1 / 2 := (abs_le.mpr hy).trans hu₀_le
    calc |f i y - f i x| ≤ K * |y - x| := hK y x hy' hx'
      _ ≤ (K + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  -- Split `{|λ(A_typ)| > 2 R}` into positive `{λ > 2 R}` (`k⁺`) and negative `{λ < -2 R}` (`k⁻`)
  let Spos := Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ Ityp}) => 2 * R < hAtyp.eigenvalues₀ i
  let Sneg := Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ Ityp}) => hAtyp.eigenvalues₀ i < -(2 * R)
  have hsplit : (Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ Ityp}) =>
      2 * R < |hAtyp.eigenvalues₀ i|).card = Spos.card + Sneg.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Spos, Sneg, mem_filter, mem_univ, true_and, mem_union, lt_abs, lt_neg]
    · exact Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; linarith
  rw [hsplit]
  have hcard_le : Fintype.card {x // x ∈ Ityp} ≤ Fintype.card {x // x ∈ I} :=
    Fintype.card_le_of_injective inc hinc_inj
  -- Positive side: `Spos.card ≤ ((revCharpoly M_Y).roots.filter (0 < · ∧ · < u₀)).card`
  have hpos_bound : Spos.card ≤ ((revCharpoly M_Y).roots.filter fun x => 0 < x ∧ x < u₀).card := by
    let k := Spos.card
    have hk_le_typ : k ≤ Fintype.card {x // x ∈ Ityp} := by
      simpa [Fintype.card_fin] using Finset.card_le_univ Spos
    let fpos : Fin k → ℝ → ℝ := fun j => f ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hk_le_typ) hcard_le⟩
    let gpos : ℝ → ℝ := fun u =>
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card {x // x ∈ I}) => k ≤ i.1), f i u) * g u
    refine pilatte_lemma_4_12 (revCharpoly_ne_zero M_Y) hu₀_pos fpos gpos ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : |x| ≤ 1 / 2 := by rw [abs_of_nonneg hx.1]; exact hx.2.trans hu₀_le
      rw [hfact_all x hx', ← mul_assoc]
      congr 1
      have hpart : (∏ i : Fin (Fintype.card {x // x ∈ I}), f i x) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card {x // x ∈ I}) => i.1 < k), f i x) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card {x // x ∈ I}) => k ≤ i.1), f i x) := by
        rw [← Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
        congr 1; ext i; simp [lt_or_ge]
      rw [hpart]; congr 1
      refine Finset.prod_bij (fun i hi => (⟨i.1, (mem_filter.mp hi).2⟩ : Fin k))
        (fun _ _ => mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hk_le_typ) hcard_le⟩,
          mem_filter.mpr ⟨mem_univ _, j.2⟩, rfl⟩)
        (fun _ _ => rfl)
    · intro j
      obtain ⟨K, hK_nn, hK⟩ := hf_lip ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hk_le_typ) hcard_le⟩
      exact ⟨K, hK_nn, fun x hx y hy =>
        hK x y (by rw [abs_of_nonneg hx.1]; exact hx.2.trans hu₀_le)
          (by rw [abs_of_nonneg hy.1]; exact hy.2.trans hu₀_le)⟩
    · refine ContinuousOn.mul
        (continuousOn_finset_prod' (Finset.univ.filter (fun i : Fin (Fintype.card {x // x ∈ I}) => k ≤ i.1))
          f (Set.Icc 0 u₀) fun i _ =>
            (hf_cont i).mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩))
        hg_cont.continuousOn
    · intro j
      -- Show `fpos j 0 = 1 > 0` and `fpos j u₀ < 0`, apply IVT
      have h0 : fpos j 0 = 1 := by simp [fpos, f]
      have hj_typ : 2 * R < hAtyp.eigenvalues₀ ⟨j.1, lt_of_lt_of_le j.2 hk_le_typ⟩ := by
        by_contra hle; push Not at hle
        have hsub : Spos ⊆ Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ Ityp}) => i.1 < j.1 := by
          intro i hi
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra hge; push Not at hge
          have hanti := hAtyp.eigenvalues₀_antitone
            (show (⟨j.1, lt_of_lt_of_le j.2 hk_le_typ⟩ : Fin (Fintype.card {x // x ∈ Ityp})).1 ≤ i.1 from hge)
          linarith [(mem_filter.mp hi).2]
        have hcard_lt : (Finset.univ.filter fun i : Fin (Fintype.card {x // x ∈ Ityp}) => i.1 < j.1).card = j.1 := by
          refine (Finset.card_bij (fun i _ => i.1) (fun i hi => Finset.mem_range.mpr (mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) (lt_of_lt_of_le j.2 hk_le_typ)⟩,
              mem_filter.mpr ⟨mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans (Finset.card_range j.1)
        have := Finset.card_le_card hsub
        omega
      have hu₀_pert : ∀ v : {x // x ∈ Ityp} → ℝ,
          |v ⬝ᵥ (((iharaB I w 0).submatrix inc inc - (iharaB I w u₀).submatrix inc inc) *ᵥ v)| ≤
            R * (v ⬝ᵥ v) := fun v => by
        have hmat : (iharaB I w 0).submatrix inc inc - (iharaB I w u₀).submatrix inc inc =
            u₀ • ((iharaD I w u₀ - iharaO I w u₀).submatrix inc inc) := by
          ext x y; simp [iharaB]
        rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hu₀_pos]
        have h411 := pilatte_lemma_4_11 hJ' hP hc Y I (by rw [abs_of_pos hu₀_pos]; exact hu₀_le) v
        calc u₀ * |v ⬝ᵥ (((iharaD I w u₀ - iharaO I w u₀).submatrix inc inc) *ᵥ v)|
            ≤ u₀ * (5 * (3 * V) ^ J' * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left h411 hu₀_pos.le
          _ ≤ u₀ * (R ^ 2 * (v ⬝ᵥ v)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRsq ?_) hu₀_pos.le
              exact Finset.sum_nonneg fun x _ => mul_self_nonneg (v x)
          _ = R * (v ⬝ᵥ v) := by dsimp only [u₀]; field_simp [hR_pos.ne']
      have hweyl := (abs_le.mp (abs_eigenvalues₀_sub_le hAtyp (isHermitian_submatrix (hB u₀) inc)
        hu₀_pert ⟨j.1, lt_of_lt_of_le j.2 hk_le_typ⟩)).2
      have hinter := (cauchy_interlacing (hB u₀) hinc_inj ⟨j.1, lt_of_lt_of_le j.2 hk_le_typ⟩).2
      have heig_gt : R < (hB u₀).eigenvalues₀ ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hk_le_typ) hcard_le⟩ := by
        linarith
      have hneg : fpos j u₀ < 0 := by
        dsimp only [fpos, f]
        have : 1 < u₀ * (hB u₀).eigenvalues₀ ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hk_le_typ) hcard_le⟩ := by
          dsimp only [u₀]; rwa [inv_mul_eq_div, one_lt_div hR_pos]
        linarith
      have hcont_j : ContinuousOn (fpos j) (Set.Icc 0 u₀) :=
        (hf_cont _).mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
      have hmem : (0 : ℝ) ∈ Set.Ioo (fpos j u₀) (fpos j 0) := ⟨hneg, by linarith⟩
      obtain ⟨x, hx_ioo, hx_eq⟩ := intermediate_value_Ioo' hu₀_pos.le hcont_j hmem
      exact ⟨x, hx_ioo, hx_eq⟩
  -- Negative side: `Sneg.card ≤ ((revCharpoly M_Y).roots.filter (-u₀ < · ∧ · < 0)).card`
  have hneg_bound : Sneg.card ≤ ((revCharpoly M_Y).roots.filter fun x => -u₀ < x ∧ x < 0).card := by
    let k := Sneg.card
    have hk_le_typ : k ≤ Fintype.card {x // x ∈ Ityp} := by
      simpa [Fintype.card_fin] using Finset.card_le_univ Sneg
    let dI := Fintype.card {x // x ∈ I}
    have hk_le_dI : k ≤ dI := hk_le_typ.trans hcard_le
    let fneg : Fin k → ℝ → ℝ := fun j => f ⟨dI - 1 - j.1, by have := j.2; omega⟩
    let gneg : ℝ → ℝ := fun u =>
      (∏ i ∈ Finset.univ.filter (fun i : Fin dI => i.1 < dI - k), f i u) * g u
    refine pilatte_lemma_4_12 (revCharpoly_ne_zero M_Y) (by linarith : -u₀ < 0) fneg gneg ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : |x| ≤ 1 / 2 := (abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩).trans hu₀_le
      rw [hfact_all x hx', ← mul_assoc]
      congr 1
      have hpart : (∏ i : Fin (Fintype.card {x // x ∈ I}), f i x) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin dI => dI - k ≤ i.1), f i x) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin dI => i.1 < dI - k), f i x) := by
        rw [← Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
        congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and, true_iff]
        exact le_or_gt (dI - k) i.1
      rw [hpart]; congr 1
      refine Finset.prod_bij (fun i hi => (⟨dI - 1 - i.1, by
          have := (mem_filter.mp hi).2; have := i.2; omega⟩ : Fin k))
        (fun _ _ => mem_univ _)
        (fun a ha b hb h => Fin.ext (by
          have ha' := a.2; have hb' := b.2
          have hv := congrArg (Fin.val : Fin k → ℕ) h; dsimp at hv; omega))
        (fun j _ => ⟨⟨dI - 1 - j.1, by have := j.2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by have := j.2; dsimp; omega⟩,
          Fin.ext (by have := j.2; dsimp; omega)⟩)
        (fun i hi => by
          have hi' := i.2; have hi_ge := (mem_filter.mp hi).2
          dsimp only [fneg]; congr 1; exact Fin.ext (by dsimp; omega))
    · intro j
      obtain ⟨K, hK_nn, hK⟩ := hf_lip ⟨dI - 1 - j.1, by have := j.2; omega⟩
      exact ⟨K, hK_nn, fun x hx y hy =>
        hK x y ((abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩).trans hu₀_le)
          ((abs_le.mpr ⟨hy.1, by linarith [hy.2]⟩).trans hu₀_le)⟩
    · refine ContinuousOn.mul
        (continuousOn_finset_prod' (Finset.univ.filter (fun i : Fin dI => i.1 < dI - k))
          f (Set.Icc (-u₀) 0) fun i _ =>
            (hf_cont i).mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩))
        hg_cont.continuousOn
    · intro j
      let mTyp := Fintype.card {x // x ∈ Ityp}
      have hk_le_m : k ≤ mTyp := hk_le_typ
      have hm_le_dI : mTyp ≤ dI := hcard_le
      have hj_lt_k : j.1 < k := j.2
      have h0 : fneg j 0 = 1 := by simp [fneg, f]
      have hj_typ : hAtyp.eigenvalues₀ ⟨mTyp - 1 - j.1, by omega⟩ < -(2 * R) := by
        by_contra hge; push Not at hge
        have hsub : Sneg ⊆ Finset.univ.filter fun i : Fin mTyp => mTyp - 1 - j.1 < i.1 := by
          intro i hi
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra hle; push Not at hle
          have hanti := hAtyp.eigenvalues₀_antitone (show i.1 ≤ (⟨mTyp - 1 - j.1, by omega⟩ : Fin mTyp).1 from hle)
          linarith [(mem_filter.mp hi).2]
        have hcard_gt : (Finset.univ.filter fun i : Fin mTyp => mTyp - 1 - j.1 < i.1).card = j.1 := by
          refine (Finset.card_bij (fun i _ => mTyp - 1 - i.1)
            (fun i hi => Finset.mem_range.mpr (by have := (mem_filter.mp hi).2; have := i.2; omega))
            (fun a ha b hb h => Fin.ext (by have := a.2; have := b.2; omega))
            (fun r hr => ⟨⟨mTyp - 1 - r, by have := Finset.mem_range.mp hr; omega⟩,
              mem_filter.mpr ⟨mem_univ _, by have := Finset.mem_range.mp hr; dsimp; omega⟩,
              by have := Finset.mem_range.mp hr; dsimp; omega⟩)).trans (Finset.card_range j.1)
        have := Finset.card_le_card hsub
        omega
      have hu₀_pert : ∀ v : {x // x ∈ Ityp} → ℝ,
          |v ⬝ᵥ (((iharaB I w 0).submatrix inc inc - (iharaB I w (-u₀)).submatrix inc inc) *ᵥ v)| ≤
            R * (v ⬝ᵥ v) := fun v => by
        have hmat : (iharaB I w 0).submatrix inc inc - (iharaB I w (-u₀)).submatrix inc inc =
            (-u₀) • ((iharaD I w (-u₀) - iharaO I w (-u₀)).submatrix inc inc) := by
          ext x y; simp [iharaB]
        rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_neg,
          abs_of_pos hu₀_pos]
        have h411 := pilatte_lemma_4_11 hJ' hP hc Y I (by rw [abs_neg, abs_of_pos hu₀_pos]; exact hu₀_le) v
        calc u₀ * |v ⬝ᵥ (((iharaD I w (-u₀) - iharaO I w (-u₀)).submatrix inc inc) *ᵥ v)|
            ≤ u₀ * (5 * (3 * V) ^ J' * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left h411 hu₀_pos.le
          _ ≤ u₀ * (R ^ 2 * (v ⬝ᵥ v)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRsq ?_) hu₀_pos.le
              exact Finset.sum_nonneg fun x _ => mul_self_nonneg (v x)
          _ = R * (v ⬝ᵥ v) := by dsimp only [u₀]; field_simp [hR_pos.ne']
      have hweyl := (abs_le.mp (abs_eigenvalues₀_sub_le hAtyp (isHermitian_submatrix (hB (-u₀)) inc)
        hu₀_pert ⟨mTyp - 1 - j.1, by omega⟩)).1
      have hinter := (cauchy_interlacing (hB (-u₀)) hinc_inj ⟨mTyp - 1 - j.1, by omega⟩).1
      have hidx_eq : (⟨(mTyp - 1 - j.1) + (dI - mTyp), by omega⟩ : Fin dI) = ⟨dI - 1 - j.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx_eq] at hinter
      have heig_lt : (hB (-u₀)).eigenvalues₀ ⟨dI - 1 - j.1, by omega⟩ < -R := by linarith
      have hneg : fneg j (-u₀) < 0 := by
        dsimp only [fneg, f]
        have : 1 < (-u₀) * (hB (-u₀)).eigenvalues₀ ⟨dI - 1 - j.1, by omega⟩ := by
          rw [neg_mul, show u₀ = R⁻¹ from rfl, inv_mul_eq_div, ← neg_div, one_lt_div hR_pos]
          linarith
        linarith
      have hcont_j : ContinuousOn (fneg j) (Set.Icc (-u₀) 0) :=
        (hf_cont _).mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
      have hmem : (0 : ℝ) ∈ Set.Ioo (fneg j (-u₀)) (fneg j 0) := ⟨hneg, by linarith⟩
      obtain ⟨x, hx_ioo, hx_eq⟩ := intermediate_value_Ioo (by linarith : -u₀ ≤ 0) hcont_j hmem
      exact ⟨x, hx_ioo, hx_eq⟩
  have hrev := card_revCharpoly_roots_le_complex_eigs M_Y hu₀_pos
  have hu₀_inv : u₀⁻¹ = R := inv_inv R
  rw [hu₀_inv] at hrev
  exact (Nat.add_le_add hpos_bound hneg_bound).trans hrev
/-- Concrete non-vacuity witness for `iharaB_lipschitz_rayleigh` on `I = {0, 1}` with zero weight. -/
example :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u₁ u₂ : ℝ, |u₁| ≤ 1 / 2 → |u₂| ≤ 1 / 2 →
      ∀ v : {x // x ∈ ({0, 1} : Finset ℤ)} → ℝ,
        |v ⬝ᵥ ((iharaB ({0, 1} : Finset ℤ) (fun _ _ => (0 : ℝ)) u₁ -
          iharaB ({0, 1} : Finset ℤ) (fun _ _ => (0 : ℝ)) u₂) *ᵥ v)| ≤
          L * |u₁ - u₂| * (v ⬝ᵥ v) :=
  iharaB_lipschitz_rayleigh (fun _ _ => rfl) (fun _ _ => by norm_num)

end

end BallotBessel.PilatteDecoupling
