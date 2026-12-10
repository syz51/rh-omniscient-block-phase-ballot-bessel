/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteTrace.HighTraceProp53
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schur's Inequality & Non-Backtracking Spectral Tail (`Pilatte` §5.1, Lemma 5.1 → Prop. 4.7)

Pure-Mathlib (`Bucket B = 0`) formalization of:
1. Unitary block-triangularization induction over `ℂ` (`exists_unitary_block_upper`):
   every `(n + 1) × (n + 1)` complex matrix is unitarily similar to a block upper-triangular
   matrix `fromBlocks (of λ₀) w 0 B'`.
2. Eigenvalue power mapping (`roots_charpoly_pow`):
   `(M ^ K).charpoly.roots = M.charpoly.roots.map (· ^ K)`.
3. **Schur's inequality (`schur_inequality` / `schur_inequality_pow`, Pilatte Lemma 5.1):**
   `∑_{λ ∈ roots(M)} ‖λ‖^{2K} ≤ Re(Tr((M^K)ᴴ * (M^K)))`.
4. **Pilatte Proposition 4.7 (`pilatte_prop_4_7`):**
   Combines `schur_inequality_pow` with `B22TT25PilatteTrace.pilatte_high_trace_bound` to deduce
   that for `Y = typicalSetYL P L`, `|I \ Y| ≤ H₀^{-1/3} N` and at most `N / H³` complex
   eigenvalues of `M_Y` (counted with algebraic multiplicity) have `‖λ‖ ≥ exp(12 J') V_bd^{J'/2}`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical Matrix
open Finset Matrix Polynomial BallotBessel.PilatteWalks BallotBessel.PilatteTrace

noncomputable section

/-! ## Part 1: Complex Eigenvectors & Unitary Block Triangularization -/

/-- Every `(n + 1) × (n + 1)` complex matrix admits a complex eigenvalue and a unit eigenvector
in `EuclideanSpace ℂ (Fin (n + 1))`. -/
lemma exists_unit_eigenvector_complex {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∃ (μ : ℂ) (u : EuclideanSpace ℂ (Fin (n + 1))), ‖u‖ = 1 ∧ M *ᵥ u.ofLp = μ • u.ofLp := by
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]
    simp only [Fintype.card_fin]
    exact_mod_cast Nat.succ_ne_zero n
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  have hdet : (Matrix.scalar (Fin (n + 1)) μ - M).det = 0 := by
    have hev := Matrix.eval_charpoly M μ
    rw [Polynomial.IsRoot.def.mp hμ] at hev
    simpa [Matrix.charmatrix, Matrix.scalar_apply] using hev.symm
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : M *ᵥ v = μ • v := by
    have h1 : (Matrix.scalar (Fin (n + 1)) μ) *ᵥ v - M *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_ker
    have h2 : (Matrix.scalar (Fin (n + 1)) μ) *ᵥ v = μ • v := by
      have hsc : Matrix.scalar (Fin (n + 1)) μ = μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
      rw [hsc, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h2, sub_eq_zero] at h1
    exact h1.symm
  let vE : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 v
  have hvE_ne : vE ≠ 0 := fun h => hv_ne (by simpa [vE] using congrArg WithLp.ofLp h)
  have hnorm_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE_ne
  let u : EuclideanSpace ℂ (Fin (n + 1)) := ((‖vE‖ : ℂ)⁻¹) • vE
  refine ⟨μ, u, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']
  · have hu_of : u.ofLp = ((‖vE‖ : ℂ)⁻¹) • v := rfl
    rw [hu_of, Matrix.mulVec_smul, hMv, smul_comm]

/-- Equivalence `Fin (n + 1) ≃ Unit ⊕ Fin n` splitting off index `0`. -/
def finSuccEquivUnitSum (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun s := Sum.elim (fun _ => 0) Fin.succ s
  left_inv i := by refine Fin.cases rfl (fun _ => rfl) i
  right_inv s := by rcases s with ⟨⟩ | j <;> rfl

/-- Unitary similarity of `M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ` to a block upper-triangular
matrix `fromBlocks (of λ₀) w 0 B'` on `Unit ⊕ Fin n`. -/
lemma exists_unitary_block_upper {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∃ (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (μ : ℂ)
      (w : Matrix Unit (Fin n) ℂ) (B' : Matrix (Fin n) (Fin n) ℂ),
      Matrix.reindex (finSuccEquivUnitSum n) (finSuccEquivUnitSum n)
        ((star (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * M * (U : Matrix _ _ ℂ)) =
        Matrix.fromBlocks (Matrix.of fun _ _ => μ) w 0 B' := by
  obtain ⟨μ, u, hu_norm, hMu⟩ := exists_unit_eigenvector_complex M
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) = Fintype.card (Fin (n + 1)) := by
    rw [finrank_euclideanSpace]
  have horth : Orthonormal ℂ (({(0 : Fin (n + 1))} : Set (Fin (n + 1))).domRestrict
      (fun _ : Fin (n + 1) => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 0 := i.2
    have hj : j.1 = 0 := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp only [↓reduceIte, Set.domRestrict_apply, inner_self_eq_norm_sq_to_K, hu_norm]
    norm_num
  obtain ⟨b, hb0⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb_zero : b 0 = u := hb0 0 (Set.mem_singleton 0)
  let Umat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.toMatrix b.toBasis
  have hU_mem : Umat ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  let U : Matrix.unitaryGroup (Fin (n + 1)) ℂ := ⟨Umat, hU_mem⟩
  have hU_mul_single : ∀ j : Fin (n + 1), Umat *ᵥ Pi.single j 1 = (b j).ofLp := by
    intro j
    rw [Matrix.mulVec_single_one]
    ext i
    simp [Umat, Matrix.col_apply, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hUstar_mul : ∀ j : Fin (n + 1), (star Umat) *ᵥ (b j).ofLp = Pi.single j 1 := by
    intro j
    rw [← hU_mul_single j, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self U, Matrix.one_mulVec]
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := star Umat * M * Umat
  have hB_col0 : ∀ i : Fin (n + 1), B i 0 = if i = 0 then μ else 0 := by
    intro i
    have h1 : B *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
      dsimp only [B]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_mul_single 0,
        hb_zero, hMu, Matrix.mulVec_smul, ← hb_zero, hUstar_mul 0]
    have h2 := congrFun h1 i
    rw [Matrix.mulVec_single_one] at h2
    simpa [Matrix.col_apply, Pi.single_apply] using h2
  let w : Matrix Unit (Fin n) ℂ := fun _ j => B 0 j.succ
  let B' : Matrix (Fin n) (Fin n) ℂ := fun i j => B i.succ j.succ
  refine ⟨U, μ, w, B', ?_⟩
  ext r c
  rcases r with ⟨⟩ | i <;> rcases c with ⟨⟩ | j
  · simp [finSuccEquivUnitSum, B, U, hB_col0 0]
  · change B 0 j.succ = w () j; rfl
  · simp [finSuccEquivUnitSum, B, U, hB_col0 i.succ, Fin.succ_ne_zero]
  · change B i.succ j.succ = B' i j; rfl

/-- Block upper-triangular matrix power on `Unit ⊕ Fin n` keeps the top-left `1 × 1` entry as `μ^K`
and bottom-right block as `B'^K`. -/
lemma fromBlocks_unit_zero₂₁_pow {n : ℕ} (μ : ℂ) (w : Matrix Unit (Fin n) ℂ)
    (B' : Matrix (Fin n) (Fin n) ℂ) :
    ∀ K : ℕ, ∃ w_K : Matrix Unit (Fin n) ℂ,
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => μ) w 0 B') ^ K =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit => μ ^ K) w_K 0 (B' ^ K) := by
  intro K
  induction K with
  | zero =>
    refine ⟨0, ?_⟩
    ext r c
    rcases r with ⟨⟩ | i <;> rcases c with ⟨⟩ | j <;> simp [Matrix.one_apply]
  | succ k ih =>
    obtain ⟨w_k, hw_k⟩ := ih
    refine ⟨(Matrix.of fun _ _ : Unit => μ ^ k) * w + w_k * B', ?_⟩
    rw [pow_succ, hw_k, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    congr 1
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply, pow_succ]

/-! ## Part 2: Eigenvalue Power Mapping & Schur's Inequality (Lemma 5.1) -/

/-- Frobenius trace identity `Re(Tr(Mᴴ * M)) = ∑ i, ∑ j, ‖M i j‖^2`. -/
lemma trace_conjTranspose_mul_self_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    (Matrix.trace (Mᴴ * M)).re = ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Unitary conjugation invariance of `Tr((M^K)ᴴ * (M^K))`. -/
lemma trace_conjTranspose_mul_self_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    Matrix.trace ((star (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ))ᴴ *
      (star (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ))) =
      Matrix.trace (Mᴴ * M) := by
  have hU1 : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := by
    simp
  have hstar : (star (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ))ᴴ =
      star (U : Matrix ι ι ℂ) * Mᴴ * (U : Matrix ι ι ℂ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc]
  rw [hstar]
  have hmid : (star (U : Matrix ι ι ℂ) * Mᴴ * (U : Matrix ι ι ℂ)) *
      (star (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)) =
      star (U : Matrix ι ι ℂ) * (Mᴴ * M) * (U : Matrix ι ι ℂ) := by
    calc (star (U : Matrix ι ι ℂ) * Mᴴ * (U : Matrix ι ι ℂ)) *
          (star (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ))
        = star (U : Matrix ι ι ℂ) * Mᴴ * ((U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ)) *
            M * (U : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
      _ = star (U : Matrix ι ι ℂ) * (Mᴴ * M) * (U : Matrix ι ι ℂ) := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmid, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

/-- Unitary conjugation commutes with matrix powers. -/
lemma conj_unitary_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) (K : ℕ) :
    (star (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)) ^ K =
      star (U : Matrix ι ι ℂ) * (M ^ K) * (U : Matrix ι ι ℂ) := by
  have hU1 : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := by
    simp
  have hU2 : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := by
    simp
  induction K with
  | zero =>
    simp [hU2]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    calc star (U : Matrix ι ι ℂ) * M ^ k * (U : Matrix ι ι ℂ) *
          (star (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ))
        = star (U : Matrix ι ι ℂ) * M ^ k * ((U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ)) *
          M * (U : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
      _ = star (U : Matrix ι ι ℂ) * (M ^ k * M) * (U : Matrix ι ι ℂ) := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Characteristic polynomial is invariant under unitary conjugation. -/
lemma charpoly_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    (star (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)).charpoly = M.charpoly := by
  have hU1 : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := by
    simp
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

/-- Characteristic polynomial of a `1 × 1` matrix over `Unit` is `X - C μ`. -/
lemma charpoly_unit_const (μ : ℂ) :
    (Matrix.of (fun _ _ : Unit => μ)).charpoly = Polynomial.X - Polynomial.C μ := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique]

/-- Core induction on `Fin n`: simultaneous proof of `(M^K).charpoly.roots = M.charpoly.roots.map (· ^ K)`
and Schur's inequality `(M.charpoly.roots.map (‖·‖ ^ (2 * K))).sum ≤ Re(Tr((M^K)ᴴ (M^K)))`. -/
lemma roots_pow_and_schur_fin :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (K : ℕ),
      (M ^ K).charpoly.roots = M.charpoly.roots.map (· ^ K) ∧
      (M.charpoly.roots.map (fun z => ‖z‖ ^ (2 * K))).sum ≤
        (Matrix.trace ((M ^ K)ᴴ * (M ^ K))).re := by
  intro n
  induction n with
  | zero =>
    intro M K
    simp [Matrix.charpoly, Matrix.det_isEmpty]
  | succ n ih =>
    intro M K
    obtain ⟨U, μ, w, B', hblock⟩ := exists_unitary_block_upper M
    let e := finSuccEquivUnitSum n
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      star (U : Matrix _ _ ℂ) * M * (U : Matrix _ _ ℂ)
    let Bblk : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ :=
      Matrix.fromBlocks (Matrix.of fun _ _ => μ) w 0 B'
    have hBe : Matrix.reindex e e B = Bblk := hblock
    have hcharB : M.charpoly = (Polynomial.X - Polynomial.C μ) * B'.charpoly := by
      rw [← charpoly_conj_unitary U M]
      change B.charpoly = _
      rw [← Matrix.charpoly_reindex e B, hBe]
      dsimp only [Bblk]
      rw [Matrix.charpoly_fromBlocks_zero₂₁, charpoly_unit_const]
    have hB'_ne : B'.charpoly ≠ 0 := (Matrix.charpoly_monic B').ne_zero
    have hXμ_ne : (Polynomial.X - Polynomial.C μ : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero μ
    have hrootsM : M.charpoly.roots = μ ::ₘ B'.charpoly.roots := by
      rw [hcharB, Polynomial.roots_mul (mul_ne_zero hXμ_ne hB'_ne), Polynomial.roots_X_sub_C]
      simp
    obtain ⟨wK, hBK_blk⟩ := fromBlocks_unit_zero₂₁_pow μ w B' K
    have hBK_re : Matrix.reindex e e (B ^ K) =
        Matrix.fromBlocks (Matrix.of fun _ _ => μ ^ K) wK 0 (B' ^ K) := by
      have hpow : Matrix.reindex e e (B ^ K) = (Matrix.reindex e e B) ^ K :=
        map_pow (Matrix.reindexAlgEquiv ℂ ℂ e) B K
      rw [hpow, hBe]; exact hBK_blk
    have hcharMK : (M ^ K).charpoly = (Polynomial.X - Polynomial.C (μ ^ K)) * (B' ^ K).charpoly := by
      have hconj : (B ^ K).charpoly = (M ^ K).charpoly := by
        dsimp only [B]
        rw [conj_unitary_pow, charpoly_conj_unitary]
      rw [← hconj, ← Matrix.charpoly_reindex e (B ^ K), hBK_re,
        Matrix.charpoly_fromBlocks_zero₂₁, charpoly_unit_const]
    have hB'K_ne : (B' ^ K).charpoly ≠ 0 := (Matrix.charpoly_monic (B' ^ K)).ne_zero
    have hrootsMK : (M ^ K).charpoly.roots = (μ ^ K) ::ₘ (B' ^ K).charpoly.roots := by
      rw [hcharMK, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hB'K_ne),
        Polynomial.roots_X_sub_C]
      simp
    obtain ⟨ih_roots, ih_schur⟩ := ih B' K
    constructor
    · rw [hrootsMK, hrootsM, ih_roots, Multiset.map_cons]
    · rw [hrootsM, Multiset.map_cons, Multiset.sum_cons]
      have htr_eq : (Matrix.trace ((M ^ K)ᴴ * (M ^ K))).re =
          (Matrix.trace ((Matrix.reindex e e (B ^ K))ᴴ * (Matrix.reindex e e (B ^ K)))).re := by
        have h1 : Matrix.trace ((B ^ K)ᴴ * (B ^ K)) = Matrix.trace ((M ^ K)ᴴ * (M ^ K)) := by
          dsimp only [B]
          rw [conj_unitary_pow, trace_conjTranspose_mul_self_conj_unitary]
        rw [← h1, trace_conjTranspose_mul_self_re, trace_conjTranspose_mul_self_re]
        refine Fintype.sum_equiv e _ _ fun r => ?_
        refine Fintype.sum_equiv e _ _ fun c => ?_
        simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [htr_eq, hBK_re, trace_conjTranspose_mul_self_re]
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        Finset.sum_const_zero, zero_add]
      have hw_nn : 0 ≤ ∑ j : Fin n, ‖wK () j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hμ_pow : ‖μ‖ ^ (2 * K) = ‖μ ^ K‖ ^ 2 := by
        rw [norm_pow, ← pow_mul, mul_comm]
      rw [trace_conjTranspose_mul_self_re (B' ^ K)] at ih_schur
      linarith

/-- Eigenvalues of `M ^ K` (with multiplicity) are the `K`-th powers of the eigenvalues of `M`. -/
theorem roots_charpoly_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (K : ℕ) :
    (M ^ K).charpoly.roots = M.charpoly.roots.map (· ^ K) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h1 := (roots_pow_and_schur_fin (Fintype.card ι) (Matrix.reindex e e M) K).1
  have hpow : (Matrix.reindex e e M) ^ K = Matrix.reindex e e (M ^ K) :=
    (map_pow (Matrix.reindexAlgEquiv ℂ ℂ e) M K).symm
  rw [hpow, Matrix.charpoly_reindex, Matrix.charpoly_reindex] at h1
  exact h1

/-- **Schur's Inequality for Powers (`Pilatte` Lemma 5.1 applied to `M^K`):**
For any finite complex matrix `M` and `K : ℕ`,
`∑_{λ ∈ roots(M)} ‖λ‖^{2K} ≤ Re(Tr((M^K)ᴴ (M^K)))`. -/
theorem schur_inequality_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (K : ℕ) :
    (M.charpoly.roots.map (fun z => ‖z‖ ^ (2 * K))).sum ≤
      (Matrix.trace ((M ^ K)ᴴ * (M ^ K))).re := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h := (roots_pow_and_schur_fin (Fintype.card ι) (Matrix.reindex e e M) K).2
  have hpow : (Matrix.reindex e e M) ^ K = Matrix.reindex e e (M ^ K) :=
    (map_pow (Matrix.reindexAlgEquiv ℂ ℂ e) M K).symm
  rw [hpow, Matrix.charpoly_reindex] at h
  have htr : (Matrix.trace ((Matrix.reindex e e (M ^ K))ᴴ * (Matrix.reindex e e (M ^ K)))).re =
      (Matrix.trace ((M ^ K)ᴴ * (M ^ K))).re := by
    rw [trace_conjTranspose_mul_self_re, trace_conjTranspose_mul_self_re]
    refine Fintype.sum_equiv e.symm _ _ fun r => ?_
    refine Fintype.sum_equiv e.symm _ _ fun c => ?_
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rwa [htr] at h

/-- **Schur's Inequality (`Pilatte` Lemma 5.1):**
`∑_{λ ∈ roots(M)} ‖λ‖² ≤ Re(Tr(Mᴴ M))`. -/
theorem schur_inequality {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (M.charpoly.roots.map (fun z => ‖z‖ ^ 2)).sum ≤ (Matrix.trace (Mᴴ * M)).re := by
  simpa using schur_inequality_pow M 1

/-- Real-to-complex Frobenius trace identity: for a real matrix `M`,
`Re(Tr(((M_ℂ)^K)ᴴ (M_ℂ)^K)) = Tr((M^K)ᵀ M^K)`. -/
lemma trace_map_ofReal_pow_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (K : ℕ) :
    (Matrix.trace (((M.map Complex.ofReal) ^ K)ᴴ * ((M.map Complex.ofReal) ^ K))).re =
      Matrix.trace ((M ^ K)ᵀ * (M ^ K)) := by
  have hpow : (M.map Complex.ofReal) ^ K = (M ^ K).map Complex.ofReal :=
    (Matrix.map_pow (f := Complex.ofRealHom) M K).symm
  rw [hpow, trace_conjTranspose_mul_self_re]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Markov spectral tail bound from `schur_inequality_pow` for a real matrix `M`. -/
lemma card_large_eigenvalues_le_of_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (K : ℕ) {α B : ℝ} (hα : 0 < α)
    (htr : Matrix.trace ((M ^ K)ᵀ * (M ^ K)) ≤ B) :
    (((M.map Complex.ofReal).charpoly.roots.filter (fun z => α ≤ ‖z‖)).card : ℝ) ≤
      B / α ^ (2 * K) := by
  have hschur := schur_inequality_pow (M.map Complex.ofReal) K
  rw [trace_map_ofReal_pow_conjTranspose_mul] at hschur
  have hα_pow_pos : 0 < α ^ (2 * K) := pow_pos hα (2 * K)
  rw [le_div_iff₀ hα_pow_pos]
  let S := (M.map Complex.ofReal).charpoly.roots.filter (fun z => α ≤ ‖z‖)
  have hle_filter : (S.map (fun z => ‖z‖ ^ (2 * K))).sum ≤
      ((M.map Complex.ofReal).charpoly.roots.map (fun z => ‖z‖ ^ (2 * K))).sum := by
    have hsplit := Multiset.filter_add_not (fun z : ℂ => α ≤ ‖z‖)
      (M.map Complex.ofReal).charpoly.roots
    rw [← hsplit, Multiset.map_add, Multiset.sum_add]
    have hnn : 0 ≤ (((M.map Complex.ofReal).charpoly.roots.filter
        (fun z => ¬ α ≤ ‖z‖)).map (fun z => ‖z‖ ^ (2 * K))).sum :=
      Multiset.sum_nonneg fun x hx => by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; positivity
    linarith
  have hlower : (S.card : ℝ) * α ^ (2 * K) ≤ (S.map (fun z => ‖z‖ ^ (2 * K))).sum := by
    have hgen : ∀ (T : Multiset ℂ), (∀ z ∈ T, α ≤ ‖z‖) →
        (T.card : ℝ) * α ^ (2 * K) ≤ (T.map (fun z => ‖z‖ ^ (2 * K))).sum := by
      intro T
      induction T using Multiset.induction_on with
      | empty => intro _; simp
      | cons z T ih =>
        intro hz
        have hz1 : α ^ (2 * K) ≤ ‖z‖ ^ (2 * K) :=
          pow_le_pow_left₀ hα.le (hz z (Multiset.mem_cons_self z T)) (2 * K)
        have ih' := ih fun w hw => hz w (Multiset.mem_cons_of_mem hw)
        simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons,
          Multiset.sum_cons]
        linarith
    exact hgen S fun z hz => (Multiset.mem_filter.mp hz).2
  exact hlower.trans (hle_filter.trans (hschur.trans htr))

/-! ## Part 3: Pilatte Proposition 4.7 (Spectral Tail Bound for `M_Y`) -/

/-- **Pilatte Proposition 4.7 (`pilatte_prop_4_7`):**
For `0 < ε₁ ≤ 1/2000`, `exp(exp(1000 / ε₁²)) ≤ H`, `1 ≤ J ≤ ε₁² log log H`, `1 ≤ J'`,
`StrictMono idx : Fin J' → Fin J`, `V_bd ≥ pilatteVMax ε₁ H J`, `|c d| ≤ 1`, and any interval
`I = Finset.Icc a b` of length `N ≥ exp((log H)^{201/100})`, setting `Y = typicalSetYL P L`:
1. `|I \ Y| ≤ H₀^{-1/3} * N`;
2. The number of complex eigenvalues `λ` of `M_Y` (counted with algebraic multiplicity) having
   `‖λ‖ ≥ exp(12 J') * V_bd^{J'/2}` is at most `N / H³`. -/
theorem pilatte_prop_4_7 {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') {idx : Fin J' → Fin J} (hidx : StrictMono idx)
    {V_bd : ℝ} (hV_bd : pilatteVMax ε₁ H J ≤ V_bd)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {a b : ℤ} (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ)) :
    let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
    let L : ℕ := pilatteL ε₁ H
    let Y : Set ℤ := typicalSetYL P L
    let M_Y := nbMatrix (primeDirEdges P (Finset.Icc a b)) (centeredWeight c P Y (Finset.Icc a b))
    let R : ℝ := Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2)
    (((Finset.Icc a b).filter (fun n => n ∉ Y)).card : ℝ) ≤
      (pilatteH0 ε₁ H) ^ (-(1 / 3 : ℝ)) * ((Finset.Icc a b).card : ℝ) ∧
    ((((M_Y.map Complex.ofReal).charpoly.roots.filter (fun z => R ≤ ‖z‖)).card : ℝ) ≤
      ((Finset.Icc a b).card : ℝ) / (H : ℝ) ^ 3) := by
  dsimp only
  obtain ⟨hdens, htr⟩ := pilatte_high_trace_bound hε hε_le hH hJ0 hJ hJ'0 hidx hV_bd hc hN
  refine ⟨hdens, ?_⟩
  set P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
  set K : ℕ := pilatteK H
  set L : ℕ := pilatteL ε₁ H
  set Y : Set ℤ := typicalSetYL P L
  set M_Y := nbMatrix (primeDirEdges P (Finset.Icc a b)) (centeredWeight c P Y (Finset.Icc a b))
  set R : ℝ := Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2)
  have hV := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hVbd_pos : 0 < V_bd := lt_of_lt_of_le (by linarith [hV.1]) hV_bd
  have hR_pos : 0 < R := by positivity
  have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH
  have hmarkov := card_large_eigenvalues_le_of_trace_pow M_Y K hR_pos htr
  have hcancel : ((Finset.Icc a b).card : ℝ) * R ^ (2 * K) * (H : ℝ) ^ (-(3 : ℝ)) / R ^ (2 * K) =
      ((Finset.Icc a b).card : ℝ) / (H : ℝ) ^ 3 := by
    have hRpow_ne : R ^ (2 * K) ≠ 0 := (pow_pos hR_pos (2 * K)).ne'
    have hHneg : (H : ℝ) ^ (-(3 : ℝ)) = ((H : ℝ) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hH_pos.le, show (H : ℝ) ^ (3 : ℝ) = (H : ℝ) ^ (3 : ℕ) by
        exact_mod_cast Real.rpow_natCast (H : ℝ) 3]
    rw [hHneg, div_eq_mul_inv]
    field_simp [hRpow_ne]
  rwa [hcancel] at hmarkov

/-- Concrete non-vacuity witness for `schur_inequality`: the `2 × 2` Jordan block `[[1, 1], [0, 1]]`
satisfies `∑ ‖λ‖² = 2 ≤ 3 = Re(Tr(Mᴴ M))`. -/
example :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    (M.charpoly.roots.map (fun z => ‖z‖ ^ 2)).sum ≤ (Matrix.trace (Mᴴ * M)).re :=
  schur_inequality !![1, 1; 0, 1]

end

end BallotBessel.PilatteDecoupling
