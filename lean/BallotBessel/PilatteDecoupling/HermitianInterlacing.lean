/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Symmetric Spectral Inequalities: Courant–Fischer, Weyl, Cauchy Interlacing, & `ℓ¹-ℓ^∞`

Pure-Mathlib (`Bucket B = 0`) formalization of Pilatte (`arXiv:2310.19357`) §4.3:
1. Courant–Fischer variational bounds (`eigenvalues₀_le_of_subspace`, `le_eigenvalues₀_of_subspace`).
2. **Weyl's inequalities (`weyl_inequality_le`, `weyl_inequality_ge`, Pilatte Lemma 4.13)** and
   1-Lipschitz spectral stability (`abs_eigenvalues₀_sub_le`).
3. **Cauchy's interlacing theorem (`cauchy_interlacing`, Pilatte Lemma 4.14)** for any injective
   principal submatrix `A.submatrix f f`, plus large-eigenvalue count monotonicity
   (`card_large_eigenvalues_submatrix_le`).
4. **`ℓ¹ - ℓ^∞` operator norm bound (`l1_linf_mulVec_norm_sq`, `l1_linf_rayleigh_bound`,
   Pilatte Lemma 4.10)** and Rayleigh spectral radius bound (`abs_dotProduct_mulVec_le_of_eigs_le`).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical Matrix
open Finset Matrix

noncomputable section

section RealSymmetricSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthonormal basis vector `k : Fin (Fintype.card ι)` of a real symmetric matrix `A`,
ordered to match `hA.eigenvalues₀ k`. -/
def symEigVec {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) : ι → ℝ :=
  (hA.eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) k)).ofLp

lemma symEigVec_mulVec {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    A *ᵥ symEigVec hA k = hA.eigenvalues₀ k • symEigVec hA k := by
  unfold symEigVec
  rw [hA.mulVec_eigenvectorBasis]
  simp [Matrix.IsHermitian.eigenvalues]

lemma symEigVec_dotProduct {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (j k : Fin (Fintype.card ι)) :
    symEigVec hA j ⬝ᵥ symEigVec hA k = if j = k then 1 else 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have h1 : inner ℝ (hA.eigenvectorBasis (e j)) (hA.eigenvectorBasis (e k)) =
      if e j = e k then 1 else 0 :=
    orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal (e j) (e k)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
  simpa [symEigVec, e, e.injective.eq_iff] using h1

lemma symEigVec_linearIndependent {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    LinearIndependent ℝ (symEigVec hA) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hbase : LinearIndependent ℝ (fun i : ι => (hA.eigenvectorBasis i).ofLp) :=
    hA.eigenvectorBasis.toBasis.linearIndependent.map'
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap (LinearEquiv.ker _)
  exact hbase.comp e e.injective

/-- Quadratic form and squared norm on the span of a subset of eigenvectors `S`. -/
lemma quad_and_norm_on_eigSpan {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (S : Finset (Fin (Fintype.card ι))) (c : Fin (Fintype.card ι) → ℝ) :
    let x : ι → ℝ := ∑ k ∈ S, c k • symEigVec hA k
    x ⬝ᵥ x = ∑ k ∈ S, (c k) ^ 2 ∧
    x ⬝ᵥ (A *ᵥ x) = ∑ k ∈ S, hA.eigenvalues₀ k * (c k) ^ 2 := by
  intro x
  constructor
  · dsimp only [x]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dotProduct_sum, Finset.sum_eq_single j]
    · simp [smul_dotProduct, dotProduct_smul, symEigVec_dotProduct hA j j, sq]
    · intro k _ hkj
      simp [smul_dotProduct, dotProduct_smul, symEigVec_dotProduct hA j k, Ne.symm hkj]
    · intro h; exact absurd hj h
  · dsimp only [x]
    rw [Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dotProduct_sum, Finset.sum_eq_single j]
    · rw [Matrix.mulVec_smul, symEigVec_mulVec hA j]
      simp [smul_dotProduct, dotProduct_smul, symEigVec_dotProduct hA j j]
      ring
    · intro k _ hkj
      rw [Matrix.mulVec_smul, symEigVec_mulVec hA k]
      simp [smul_dotProduct, dotProduct_smul, symEigVec_dotProduct hA j k, Ne.symm hkj]
    · intro h; exact absurd hj h

/-- Every vector `x : ι → ℝ` decomposes in the eigenbasis `symEigVec hA`. -/
lemma eq_sum_symEigVec {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : ι → ℝ) :
    x = ∑ k : Fin (Fintype.card ι), (symEigVec hA k ⬝ᵥ x) • symEigVec hA k := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hrepr := hA.eigenvectorBasis.sum_repr' (WithLp.toLp 2 x)
  have hof := congrArg WithLp.ofLp hrepr
  have h1 : x = ∑ i : ι, (inner ℝ (hA.eigenvectorBasis i) (WithLp.toLp 2 x)) •
      (hA.eigenvectorBasis i).ofLp := by
    simpa using hof.symm
  have he : ∀ i : ι, e (e.symm i) = i := e.apply_symm_apply
  conv_lhs => rw [h1]
  refine Fintype.sum_equiv e.symm
    (fun i => (inner ℝ (hA.eigenvectorBasis i) (WithLp.toLp 2 x)) • (hA.eigenvectorBasis i).ofLp)
    (fun k => (symEigVec hA k ⬝ᵥ x) • symEigVec hA k) fun i => ?_
  have hvec : symEigVec hA (e.symm i) = (hA.eigenvectorBasis i).ofLp := by
    unfold symEigVec; change (hA.eigenvectorBasis (e (e.symm i))).ofLp = _; rw [he i]
  rw [hvec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Rayleigh spectral radius bound: if every eigenvalue of real symmetric `A` has `|λ_k| ≤ R`,
then `|v ⬝ᵥ (A *ᵥ v)| ≤ R * (v ⬝ᵥ v)` for all `v : ι → ℝ`. -/
theorem abs_dotProduct_mulVec_le_of_eigs_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {R : ℝ} (hR : ∀ k, |hA.eigenvalues₀ k| ≤ R) (v : ι → ℝ) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ R * (v ⬝ᵥ v) := by
  let c : Fin (Fintype.card ι) → ℝ := fun k => symEigVec hA k ⬝ᵥ v
  have hv : v = ∑ k ∈ (Finset.univ : Finset (Fin (Fintype.card ι))), c k • symEigVec hA k :=
    eq_sum_symEigVec hA v
  obtain ⟨hnorm, hquad⟩ := quad_and_norm_on_eigSpan hA Finset.univ c
  rw [← hv] at hnorm hquad
  rw [hquad, hnorm, Finset.mul_sum]
  calc |∑ k : Fin (Fintype.card ι), hA.eigenvalues₀ k * (c k) ^ 2|
      ≤ ∑ k : Fin (Fintype.card ι), |hA.eigenvalues₀ k * (c k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (Fintype.card ι), |hA.eigenvalues₀ k| * (c k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_sq]
    _ ≤ ∑ k : Fin (Fintype.card ι), R * (c k) ^ 2 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hR k) (sq_nonneg _)

/-- Dimension of the span of `symEigVec hA` over a finset `S` equals `S.card`. -/
lemma finrank_span_symEigVec {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (S : Finset (Fin (Fintype.card ι))) :
    Module.finrank ℝ (Submodule.span ℝ (symEigVec hA '' (S : Set (Fin (Fintype.card ι))))) =
      S.card := by
  have himg : symEigVec hA '' (S : Set (Fin (Fintype.card ι))) =
      Set.range (fun k : {k // k ∈ S} => symEigVec hA k.1) := by
    ext v; simp
  rw [himg]
  have hli : LinearIndependent ℝ (fun k : {k // k ∈ S} => symEigVec hA k.1) :=
    (symEigVec_linearIndependent hA).comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_coe]

/-- Membership in `Submodule.span ℝ (symEigVec hA '' S)` implies explicit finite-sum expansion. -/
lemma mem_span_symEigVec_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (S : Finset (Fin (Fintype.card ι))) {x : ι → ℝ}
    (hx : x ∈ Submodule.span ℝ (symEigVec hA '' (S : Set (Fin (Fintype.card ι))))) :
    ∃ c : Fin (Fintype.card ι) → ℝ, x = ∑ k ∈ S, c k • symEigVec hA k := by
  have himg : symEigVec hA '' (S : Set (Fin (Fintype.card ι))) =
      Set.range (fun k : {k // k ∈ S} => symEigVec hA k.1) := by ext v; simp
  rw [himg, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨f, rfl⟩ := hx
  refine ⟨fun k => if hk : k ∈ S then f ⟨k, hk⟩ else 0, ?_⟩
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun k _ => by simp [k.2]

omit [DecidableEq ι] in
/-- Standard dimension intersection lemma: two subspaces whose `finrank`s exceed `card ι`
contain a common nonzero vector. -/
lemma exists_ne_zero_mem_inf {U W : Submodule ℝ (ι → ℝ)}
    (hdim : Fintype.card ι < Module.finrank ℝ U + Module.finrank ℝ W) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ x ∈ U ∧ x ∈ W := by
  have htot : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_pi ℝ
  have hsup : Module.finrank ℝ (U ⊔ W : Submodule ℝ (ι → ℝ)) ≤ Fintype.card ι := by
    rw [← htot]; exact Submodule.finrank_le _
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hinf_pos : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ (ι → ℝ)) := by omega
  have hne_bot : (U ⊓ W : Submodule ℝ (ι → ℝ)) ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hinf_pos; omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨x, hx0, hx.1, hx.2⟩

omit [DecidableEq ι] in
/-- Real vector `x ≠ 0` has strictly positive squared Euclidean norm `0 < x ⬝ᵥ x`. -/
lemma dotProduct_self_pos_of_ne_zero {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hne : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨i, hi⟩ := hne
  have hpos : 0 < x i * x i := mul_self_pos.mpr hi
  have hle : x i * x i ≤ ∑ j : ι, x j * x j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  exact lt_of_lt_of_le hpos hle

/-- Cardinality of `{k : Fin d | k.1 ≤ j}` equals `j + 1`. -/
lemma card_fin_filter_le {d : ℕ} (j : Fin d) :
    (Finset.univ.filter fun k : Fin d => k.1 ≤ j.1).card = j.1 + 1 := by
  refine (Finset.card_bij (fun k _ => k.1)
    (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
    (fun _ _ _ _ h => Fin.ext h)
    (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; have := j.2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change m ≤ j.1; have := Finset.mem_range.mp hm; omega⟩, rfl⟩)).trans
    (Finset.card_range (j.1 + 1))

/-- Cardinality of `{k : Fin d | j ≤ k.1}` equals `d - j`. -/
lemma card_fin_filter_ge {d : ℕ} (j : Fin d) :
    (Finset.univ.filter fun k : Fin d => j.1 ≤ k.1).card = d - j.1 := by
  have hpart : (Finset.univ.filter fun k : Fin d => j.1 ≤ k.1).card +
      (Finset.univ.filter fun k : Fin d => ¬ j.1 ≤ k.1).card = d := by
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin d => j.1 ≤ k.1)
        (Finset.univ.filter fun k : Fin d => ¬ j.1 ≤ k.1) :=
      Finset.disjoint_left.mpr fun k h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : (Finset.univ.filter fun k : Fin d => j.1 ≤ k.1) ∪
        (Finset.univ.filter fun k : Fin d => ¬ j.1 ≤ k.1) = Finset.univ := by
      ext k; simp [le_or_gt]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hlt : (Finset.univ.filter fun k : Fin d => ¬ j.1 ≤ k.1).card = j.1 := by
    refine (Finset.card_bij (fun k _ => k.1)
      (fun k hk => Finset.mem_range.mpr (Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2))
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_le.mpr (Finset.mem_range.mp hm)⟩, rfl⟩)).trans
      (Finset.card_range j.1)
  omega

/-- **Courant–Fischer Upper Bound:** If `W ≤ (ι → ℝ)` has `finrank W ≥ card ι - j` and
`x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x)` on `W`, then `λ_j(A) ≤ c`. -/
theorem eigenvalues₀_le_of_subspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (j : Fin (Fintype.card ι)) (W : Submodule ℝ (ι → ℝ))
    (hdim : Fintype.card ι - j.1 ≤ Module.finrank ℝ W) {c : ℝ}
    (hbound : ∀ x ∈ W, x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x)) :
    hA.eigenvalues₀ j ≤ c := by
  let S := Finset.univ.filter fun k : Fin (Fintype.card ι) => k.1 ≤ j.1
  let U := Submodule.span ℝ (symEigVec hA '' (S : Set (Fin (Fintype.card ι))))
  have hU : Module.finrank ℝ U = j.1 + 1 := by
    rw [finrank_span_symEigVec, card_fin_filter_le]
  have hgt : Fintype.card ι < Module.finrank ℝ U + Module.finrank ℝ W := by
    have hj := j.2; omega
  obtain ⟨x, hx0, hxU, hxW⟩ := exists_ne_zero_mem_inf hgt
  obtain ⟨coeff, hxeq⟩ := mem_span_symEigVec_iff hA S hxU
  obtain ⟨hnorm, hquad⟩ := quad_and_norm_on_eigSpan hA S coeff
  rw [← hxeq] at hnorm hquad
  have hge : hA.eigenvalues₀ j * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
    rw [hnorm, hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Finset.mem_filter.mp hk).2) (sq_nonneg _)
  have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx0
  nlinarith [hbound x hxW]

/-- **Courant–Fischer Lower Bound:** If `W ≤ (ι → ℝ)` has `finrank W ≥ j + 1` and
`c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)` on `W`, then `c ≤ λ_j(A)`. -/
theorem le_eigenvalues₀_of_subspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (j : Fin (Fintype.card ι)) (W : Submodule ℝ (ι → ℝ))
    (hdim : j.1 + 1 ≤ Module.finrank ℝ W) {c : ℝ}
    (hbound : ∀ x ∈ W, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    c ≤ hA.eigenvalues₀ j := by
  let S := Finset.univ.filter fun k : Fin (Fintype.card ι) => j.1 ≤ k.1
  let U := Submodule.span ℝ (symEigVec hA '' (S : Set (Fin (Fintype.card ι))))
  have hU : Module.finrank ℝ U = Fintype.card ι - j.1 := by
    rw [finrank_span_symEigVec, card_fin_filter_ge]
  have hgt : Fintype.card ι < Module.finrank ℝ U + Module.finrank ℝ W := by
    have hj := j.2; omega
  obtain ⟨x, hx0, hxU, hxW⟩ := exists_ne_zero_mem_inf hgt
  obtain ⟨coeff, hxeq⟩ := mem_span_symEigVec_iff hA S hxU
  obtain ⟨hnorm, hquad⟩ := quad_and_norm_on_eigSpan hA S coeff
  rw [← hxeq] at hnorm hquad
  have hle : x ⬝ᵥ (A *ᵥ x) ≤ hA.eigenvalues₀ j * (x ⬝ᵥ x) := by
    rw [hnorm, hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Finset.mem_filter.mp hk).2) (sq_nonneg _)
  have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx0
  nlinarith [hbound x hxW]

/-! ## Part 2: Weyl's Inequalities (`Pilatte` Lemma 4.13) & 1-Lipschitz Stability -/

/-- **Weyl's Upper Inequality (`Pilatte` Lemma 4.13):**
For real symmetric `A, B`, `0 ≤ h ≤ i < d`, `λ_i(A + B) ≤ λ_{i - h}(A) + λ_h(B)`. -/
theorem weyl_inequality_le {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card ι)) {h : ℕ} (hhi : h ≤ i.1) :
    (hA.add hB).eigenvalues₀ i ≤
      hA.eigenvalues₀ ⟨i.1 - h, by omega⟩ + hB.eigenvalues₀ ⟨h, by omega⟩ := by
  let SA := Finset.univ.filter fun k : Fin (Fintype.card ι) => i.1 - h ≤ k.1
  let SB := Finset.univ.filter fun k : Fin (Fintype.card ι) => h ≤ k.1
  let UA := Submodule.span ℝ (symEigVec hA '' (SA : Set (Fin (Fintype.card ι))))
  let UB := Submodule.span ℝ (symEigVec hB '' (SB : Set (Fin (Fintype.card ι))))
  have hUA : Module.finrank ℝ UA = Fintype.card ι - (i.1 - h) := by
    rw [finrank_span_symEigVec, card_fin_filter_ge ⟨i.1 - h, by omega⟩]
  have hUB : Module.finrank ℝ UB = Fintype.card ι - h := by
    rw [finrank_span_symEigVec, card_fin_filter_ge ⟨h, by omega⟩]
  have hsup : Module.finrank ℝ (UA ⊔ UB : Submodule ℝ (ι → ℝ)) ≤ Fintype.card ι := by
    rw [← Module.finrank_pi ℝ (ι := ι)]; exact Submodule.finrank_le _
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq UA UB
  have hdim : Fintype.card ι - i.1 ≤ Module.finrank ℝ (UA ⊓ UB : Submodule ℝ (ι → ℝ)) := by
    have := i.2; omega
  refine eigenvalues₀_le_of_subspace (hA.add hB) i (UA ⊓ UB) hdim fun x hx => ?_
  obtain ⟨cA, hxA⟩ := mem_span_symEigVec_iff hA SA hx.1
  obtain ⟨cB, hxB⟩ := mem_span_symEigVec_iff hB SB hx.2
  obtain ⟨hnA, hqA⟩ := quad_and_norm_on_eigSpan hA SA cA
  obtain ⟨hnB, hqB⟩ := quad_and_norm_on_eigSpan hB SB cB
  rw [← hxA] at hnA hqA; rw [← hxB] at hnB hqB
  have hA_le : x ⬝ᵥ (A *ᵥ x) ≤ hA.eigenvalues₀ ⟨i.1 - h, by omega⟩ * (x ⬝ᵥ x) := by
    rw [hnA, hqA, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
      (hA.eigenvalues₀_antitone (Finset.mem_filter.mp hk).2) (sq_nonneg _)
  have hB_le : x ⬝ᵥ (B *ᵥ x) ≤ hB.eigenvalues₀ ⟨h, by omega⟩ * (x ⬝ᵥ x) := by
    rw [hnB, hqB, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
      (hB.eigenvalues₀_antitone (Finset.mem_filter.mp hk).2) (sq_nonneg _)
  rw [Matrix.add_mulVec, dotProduct_add]; linarith

/-- **Weyl's Lower Inequality (`Pilatte` Lemma 4.13):**
For real symmetric `A, B` and `i + h < d`, `λ_{i + h}(A) + λ_{d - 1 - h}(B) ≤ λ_i(A + B)`. -/
theorem weyl_inequality_ge {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card ι)) {h : ℕ} (hih : i.1 + h < Fintype.card ι) :
    hA.eigenvalues₀ ⟨i.1 + h, hih⟩ + hB.eigenvalues₀ ⟨Fintype.card ι - 1 - h, by omega⟩ ≤
      (hA.add hB).eigenvalues₀ i := by
  let SA := Finset.univ.filter fun k : Fin (Fintype.card ι) => k.1 ≤ i.1 + h
  let SB := Finset.univ.filter fun k : Fin (Fintype.card ι) => k.1 ≤ Fintype.card ι - 1 - h
  let UA := Submodule.span ℝ (symEigVec hA '' (SA : Set (Fin (Fintype.card ι))))
  let UB := Submodule.span ℝ (symEigVec hB '' (SB : Set (Fin (Fintype.card ι))))
  have hUA : Module.finrank ℝ UA = i.1 + h + 1 := by
    rw [finrank_span_symEigVec, card_fin_filter_le ⟨i.1 + h, hih⟩]
  have hUB : Module.finrank ℝ UB = Fintype.card ι - 1 - h + 1 := by
    rw [finrank_span_symEigVec, card_fin_filter_le ⟨Fintype.card ι - 1 - h, by omega⟩]
  have hsup : Module.finrank ℝ (UA ⊔ UB : Submodule ℝ (ι → ℝ)) ≤ Fintype.card ι := by
    rw [← Module.finrank_pi ℝ (ι := ι)]; exact Submodule.finrank_le _
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq UA UB
  have hdim : i.1 + 1 ≤ Module.finrank ℝ (UA ⊓ UB : Submodule ℝ (ι → ℝ)) := by omega
  refine le_eigenvalues₀_of_subspace (hA.add hB) i (UA ⊓ UB) hdim fun x hx => ?_
  obtain ⟨cA, hxA⟩ := mem_span_symEigVec_iff hA SA hx.1
  obtain ⟨cB, hxB⟩ := mem_span_symEigVec_iff hB SB hx.2
  obtain ⟨hnA, hqA⟩ := quad_and_norm_on_eigSpan hA SA cA
  obtain ⟨hnB, hqB⟩ := quad_and_norm_on_eigSpan hB SB cB
  rw [← hxA] at hnA hqA; rw [← hxB] at hnB hqB
  have hA_ge : hA.eigenvalues₀ ⟨i.1 + h, hih⟩ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
    rw [hnA, hqA, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
      (hA.eigenvalues₀_antitone (Finset.mem_filter.mp hk).2) (sq_nonneg _)
  have hB_ge : hB.eigenvalues₀ ⟨Fintype.card ι - 1 - h, by omega⟩ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
    rw [hnB, hqB, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
      (hB.eigenvalues₀_antitone (Finset.mem_filter.mp hk).2) (sq_nonneg _)
  rw [Matrix.add_mulVec, dotProduct_add]; linarith

/-- Rayleigh-form Weyl perturbation bound: if `|x ⬝ᵥ ((A - B) *ᵥ x)| ≤ C * (x ⬝ᵥ x)` for all `x`,
then `|λ_i(A) - λ_i(B)| ≤ C` for every `i`. -/
theorem abs_eigenvalues₀_sub_le {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {C : ℝ} (hC : ∀ x : ι → ℝ, |x ⬝ᵥ ((A - B) *ᵥ x)| ≤ C * (x ⬝ᵥ x))
    (i : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ C := by
  have hle_AB : ∀ {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
      (∀ x : ι → ℝ, x ⬝ᵥ ((X - Y) *ᵥ x) ≤ C * (x ⬝ᵥ x)) →
      hX.eigenvalues₀ i ≤ hY.eigenvalues₀ i + C := by
    intro X Y hX hY hXY
    let S := Finset.univ.filter fun k : Fin (Fintype.card ι) => i.1 ≤ k.1
    let W := Submodule.span ℝ (symEigVec hY '' (S : Set (Fin (Fintype.card ι))))
    have hW : Fintype.card ι - i.1 ≤ Module.finrank ℝ W := by
      rw [finrank_span_symEigVec, card_fin_filter_ge]
    refine eigenvalues₀_le_of_subspace hX i W hW fun x hx => ?_
    obtain ⟨c, rfl⟩ := mem_span_symEigVec_iff hY S hx
    obtain ⟨hn, hq⟩ := quad_and_norm_on_eigSpan hY S c
    have hY_le : (∑ k ∈ S, c k • symEigVec hY k) ⬝ᵥ (Y *ᵥ ∑ k ∈ S, c k • symEigVec hY k) ≤
        hY.eigenvalues₀ i * ((∑ k ∈ S, c k • symEigVec hY k) ⬝ᵥ ∑ k ∈ S, c k • symEigVec hY k) := by
      rw [hn, hq, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (hY.eigenvalues₀_antitone (Finset.mem_filter.mp hk).2) (sq_nonneg _)
    have hdiff := hXY (∑ k ∈ S, c k • symEigVec hY k)
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
    linarith
  rw [abs_le]
  constructor
  · have h1 := hle_AB hB hA fun x => by
      have h := (abs_le.mp (hC x)).1
      rw [Matrix.sub_mulVec, dotProduct_sub] at h ⊢; linarith
    linarith
  · have h2 := hle_AB hA hB fun x => (abs_le.mp (hC x)).2
    linarith

/-! ## Part 3: Cauchy's Interlacing Theorem (`Pilatte` Lemma 4.14) -/

/-- Zero-extension linear map `κ → ℝ` to `ι → ℝ` along an injection `f : κ → ι`. -/
def zeroExtend {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → ι) :
    (κ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := if h : ∃ k : κ, f k = i then x (Classical.choose h) else 0
  map_add' x y := by
    ext i
    change (if h : ∃ k : κ, f k = i then (x + y) (Classical.choose h) else 0) =
      (if h : ∃ k : κ, f k = i then x (Classical.choose h) else 0) +
      (if h : ∃ k : κ, f k = i then y (Classical.choose h) else 0)
    split_ifs <;> simp
  map_smul' r x := by
    ext i
    change (if h : ∃ k : κ, f k = i then (r • x) (Classical.choose h) else 0) =
      r * (if h : ∃ k : κ, f k = i then x (Classical.choose h) else 0)
    split_ifs <;> simp

omit [Fintype ι] in
lemma zeroExtend_apply_of_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) (x : κ → ℝ) (k : κ) :
    zeroExtend f x (f k) = x k := by
  have hex : ∃ k', f k' = f k := ⟨k, rfl⟩
  simp only [zeroExtend, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hex]
  congr 1; exact hf (Classical.choose_spec hex)

omit [Fintype ι] [DecidableEq ι] in
lemma finrank_map_of_inj {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hg : Function.Injective g) (W : Submodule ℝ (κ → ℝ)) :
    Module.finrank ℝ (W.map g) = Module.finrank ℝ W := by
  have hker : LinearMap.ker (g.comp W.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact hg.comp Subtype.val_injective
  have hrange : LinearMap.range (g.comp W.subtype) = W.map g := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hrk := LinearMap.finrank_range_add_finrank_ker (g.comp W.subtype)
  rw [hker, finrank_bot, add_zero, hrange] at hrk
  exact hrk

omit [Fintype ι] in
lemma zeroExtend_injective {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : Function.Injective (zeroExtend f) := by
  intro x y hxy
  ext k
  have := congrFun hxy (f k)
  rwa [zeroExtend_apply_of_eq hf x k, zeroExtend_apply_of_eq hf y k] at this

lemma zeroExtend_dotProduct {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) (x y : κ → ℝ) :
    zeroExtend f x ⬝ᵥ zeroExtend f y = x ⬝ᵥ y := by
  simp only [dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
    refine Finset.sum_congr rfl fun k _ => by
      rw [zeroExtend_apply_of_eq hf x k, zeroExtend_apply_of_eq hf y k]
  · intro i _ hi
    have hnot : ¬ ∃ k : κ, f k = i := by
      rintro ⟨k, rfl⟩; exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    simp [zeroExtend, hnot]

lemma zeroExtend_quad {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) (A : Matrix ι ι ℝ) (x : κ → ℝ) :
    zeroExtend f x ⬝ᵥ (A *ᵥ zeroExtend f x) = x ⬝ᵥ (A.submatrix f f *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [zeroExtend_apply_of_eq hf x k₁]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
      refine Finset.sum_congr rfl fun k₂ _ => by rw [zeroExtend_apply_of_eq hf x k₂]
    · intro i _ hi
      have hnot : ¬ ∃ k : κ, f k = i := by
        rintro ⟨k, rfl⟩; exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
      simp [zeroExtend, hnot]
  · intro i _ hi
    have hnot : ¬ ∃ k : κ, f k = i := by
      rintro ⟨k, rfl⟩; exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    simp [zeroExtend, hnot]

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : κ → ι) :
    (A.submatrix f f).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using congrFun (congrFun hA.eq (f i)) (f j)

/-- **Cauchy's Interlacing Theorem (`Pilatte` Lemma 4.14):**
For any real symmetric matrix `A : Matrix ι ι ℝ` and any injection `f : κ → ι` (principal
submatrix `B := A.submatrix f f` with `r = card ι - card κ`):
`λ_{i + r}(A) ≤ λ_i(B) ≤ λ_i(A)` for all `i : Fin (Fintype.card κ)`. -/
theorem cauchy_interlacing {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : κ → ι} (hf : Function.Injective f)
    (i : Fin (Fintype.card κ)) :
    let hB := isHermitian_submatrix hA f
    have hcard : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective f hf
    hA.eigenvalues₀ ⟨i.1 + (Fintype.card ι - Fintype.card κ), by omega⟩ ≤ hB.eigenvalues₀ i ∧
    hB.eigenvalues₀ i ≤ hA.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ := by
  intro hB hcard
  constructor
  · let S := Finset.univ.filter fun k : Fin (Fintype.card κ) => i.1 ≤ k.1
    let WB := Submodule.span ℝ (symEigVec hB '' (S : Set (Fin (Fintype.card κ))))
    let WA := WB.map (zeroExtend f)
    have hdim : Fintype.card ι - (i.1 + (Fintype.card ι - Fintype.card κ)) ≤ Module.finrank ℝ WA := by
      rw [finrank_map_of_inj (zeroExtend f) (zeroExtend_injective hf), finrank_span_symEigVec,
        card_fin_filter_ge]
      omega
    refine eigenvalues₀_le_of_subspace hA ⟨i.1 + (Fintype.card ι - Fintype.card κ), by omega⟩
      WA hdim fun y hy => ?_
    obtain ⟨x, hxWB, rfl⟩ := Submodule.mem_map.mp hy
    rw [zeroExtend_quad hf A x, zeroExtend_dotProduct hf x x]
    obtain ⟨c, rfl⟩ := mem_span_symEigVec_iff hB S hxWB
    obtain ⟨hn, hq⟩ := quad_and_norm_on_eigSpan hB S c
    rw [hn, hq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
      (hB.eigenvalues₀_antitone (Finset.mem_filter.mp hk).2) (sq_nonneg _)
  · let S := Finset.univ.filter fun k : Fin (Fintype.card κ) => k.1 ≤ i.1
    let WB := Submodule.span ℝ (symEigVec hB '' (S : Set (Fin (Fintype.card κ))))
    let WA := WB.map (zeroExtend f)
    have hdim : i.1 + 1 ≤ Module.finrank ℝ WA := by
      rw [finrank_map_of_inj (zeroExtend f) (zeroExtend_injective hf), finrank_span_symEigVec,
        card_fin_filter_le]
    refine le_eigenvalues₀_of_subspace hA ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ WA hdim fun y hy => ?_
    obtain ⟨x, hxWB, rfl⟩ := Submodule.mem_map.mp hy
    rw [zeroExtend_quad hf A x, zeroExtend_dotProduct hf x x]
    obtain ⟨c, rfl⟩ := mem_span_symEigVec_iff hB S hxWB
    obtain ⟨hn, hq⟩ := quad_and_norm_on_eigSpan hB S c
    rw [hn, hq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
      (hB.eigenvalues₀_antitone (Finset.mem_filter.mp hk).2) (sq_nonneg _)

/-- Large-eigenvalue count monotonicity under principal submatrix restriction:
for any injection `f : κ → ι` and `α ≥ 0`,
`#{i : |λ_i(A.submatrix f f)| > α} ≤ #{i : |λ_i(A)| > α}`. -/
theorem card_large_eigenvalues_submatrix_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : κ → ι} (hf : Function.Injective f)
    {α : ℝ} (hα : 0 ≤ α) :
    let hB := isHermitian_submatrix hA f
    (Finset.univ.filter fun i : Fin (Fintype.card κ) => α < |hB.eigenvalues₀ i|).card ≤
      (Finset.univ.filter fun i : Fin (Fintype.card ι) => α < |hA.eigenvalues₀ i|).card := by
  intro hB
  have hcard : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective f hf
  -- Split `{|λ| > α}` into disjoint `{λ > α}` and `{λ < -α}`
  have hsplit : ∀ {d : ℕ} (g : Fin d → ℝ),
      (Finset.univ.filter fun i : Fin d => α < |g i|).card =
        (Finset.univ.filter fun i : Fin d => α < g i).card +
        (Finset.univ.filter fun i : Fin d => g i < -α).card := fun g => by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_union, lt_abs, lt_neg]
    · rw [Finset.disjoint_left]
      intro i h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; linarith
  rw [hsplit hB.eigenvalues₀, hsplit hA.eigenvalues₀]
  have hpos : (Finset.univ.filter fun i : Fin (Fintype.card κ) => α < hB.eigenvalues₀ i).card ≤
      (Finset.univ.filter fun i : Fin (Fintype.card ι) => α < hA.eigenvalues₀ i).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin (Fintype.card κ) =>
        (⟨i.1, lt_of_lt_of_le i.2 hcard⟩ : Fin (Fintype.card ι))) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le hi (cauchy_interlacing hA hf i).2
    · intro a _ b _ hab
      have hv : a.1 = b.1 := by simpa using congrArg Fin.val hab
      exact Fin.ext hv
  have hneg : (Finset.univ.filter fun i : Fin (Fintype.card κ) => hB.eigenvalues₀ i < -α).card ≤
      (Finset.univ.filter fun i : Fin (Fintype.card ι) => hA.eigenvalues₀ i < -α).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin (Fintype.card κ) =>
        (⟨i.1 + (Fintype.card ι - Fintype.card κ), by omega⟩ : Fin (Fintype.card ι))) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
      exact lt_of_le_of_lt (cauchy_interlacing hA hf i).1 hi
    · intro a _ b _ hab
      have hv : a.1 + (Fintype.card ι - Fintype.card κ) = b.1 + (Fintype.card ι - Fintype.card κ) :=
        congrArg Fin.val hab
      exact Fin.ext (by omega)
  omega

/-- Spectral radius monotonicity under restriction: if all eigenvalues of `A` have `|λ| ≤ R`,
then all eigenvalues of `A.submatrix f f` have `|λ| ≤ R`. -/
theorem abs_eigenvalues₀_submatrix_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : κ → ι} (hf : Function.Injective f)
    {R : ℝ} (hR : ∀ i, |hA.eigenvalues₀ i| ≤ R) (j : Fin (Fintype.card κ)) :
    |(isHermitian_submatrix hA f).eigenvalues₀ j| ≤ R := by
  have hcard : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective f hf
  obtain ⟨hlo, hhi⟩ := cauchy_interlacing hA hf j
  have h1 := (abs_le.mp (hR ⟨j.1 + (Fintype.card ι - Fintype.card κ), by omega⟩)).1
  have h2 := (abs_le.mp (hR ⟨j.1, lt_of_lt_of_le j.2 hcard⟩)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Part 4: `ℓ¹ - ℓ^∞` Operator Norm Bound (`Pilatte` Lemma 4.10) -/

omit [DecidableEq ι] in
/-- **Pilatte Lemma 4.10 (`ℓ¹ - ℓ^∞` Operator Norm Bound):**
If every row `ℓ¹` sum of `A` is `≤ R` and every column `ℓ¹` sum of `A` is `≤ C`, then
`‖A v‖₂² ≤ R * C * ‖v‖₂²`. -/
theorem l1_linf_mulVec_norm_sq (A : Matrix ι ι ℝ) {R C : ℝ} (hR : 0 ≤ R) (_hC : 0 ≤ C)
    (hrow : ∀ i : ι, ∑ j : ι, |A i j| ≤ R)
    (hcol : ∀ j : ι, ∑ i : ι, |A i j| ≤ C) (v : ι → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ R * C * (v ⬝ᵥ v) := by
  have hrow_cs : ∀ i : ι, ((A *ᵥ v) i) ^ 2 ≤ (∑ j : ι, |A i j|) * (∑ j : ι, |A i j| * (v j) ^ 2) := by
    intro i
    have h1 : |(A *ᵥ v) i| ≤ ∑ j : ι, Real.sqrt |A i j| * (Real.sqrt |A i j| * |v j|) := by
      calc |(A *ᵥ v) i|
          = |∑ j : ι, A i j * v j| := rfl
        _ ≤ ∑ j : ι, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : ι, Real.sqrt |A i j| * (Real.sqrt |A i j| * |v j|) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have h2 : ((A *ᵥ v) i) ^ 2 ≤
        (∑ j : ι, Real.sqrt |A i j| * (Real.sqrt |A i j| * |v j|)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : ι => Real.sqrt |A i j|) (fun j : ι => Real.sqrt |A i j| * |v j|)
    have hsq1 : (∑ j : ι, (Real.sqrt |A i j|) ^ 2) = ∑ j : ι, |A i j| :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
    have hsq2 : (∑ j : ι, (Real.sqrt |A i j| * |v j|) ^ 2) = ∑ j : ι, |A i j| * (v j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hsq1, hsq2] at hcs
    exact h2.trans hcs
  calc (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
      = ∑ i : ι, ((A *ᵥ v) i) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ i : ι, R * (∑ j : ι, |A i j| * (v j) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => (hrow_cs i).trans ?_
        exact mul_le_mul_of_nonneg_right (hrow i)
          (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ = R * ∑ j : ι, (∑ i : ι, |A i j|) * (v j) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ ≤ R * ∑ j : ι, C * (v j) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hR
        exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
    _ = R * C * (v ⬝ᵥ v) := by
        rw [← Finset.mul_sum]; simp [dotProduct, sq, mul_assoc]

omit [DecidableEq ι] in
/-- Rayleigh corollary of `l1_linf_mulVec_norm_sq` (`Pilatte` Lemma 4.10):
if every row and column `ℓ¹` sum of `A` is `≤ R`, then `|v ⬝ᵥ (A *ᵥ v)| ≤ R * (v ⬝ᵥ v)`. -/
theorem l1_linf_rayleigh_bound (A : Matrix ι ι ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ i : ι, ∑ j : ι, |A i j| ≤ R)
    (hcol : ∀ j : ι, ∑ i : ι, |A i j| ≤ R) (v : ι → ℝ) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ R * (v ⬝ᵥ v) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (A *ᵥ v)
  have h1 : (v ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (v ⬝ᵥ v) * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    simpa only [dotProduct, sq] using hcs
  have h2 := l1_linf_mulVec_norm_sq A hR hR hrow hcol v
  have hvn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hsq : (v ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (R * (v ⬝ᵥ v)) ^ 2 := by
    calc (v ⬝ᵥ (A *ᵥ v)) ^ 2
        ≤ (v ⬝ᵥ v) * (R * R * (v ⬝ᵥ v)) := h1.trans (mul_le_mul_of_nonneg_left h2 hvn)
      _ = (R * (v ⬝ᵥ v)) ^ 2 := by ring
  nlinarith [sq_abs (v ⬝ᵥ (A *ᵥ v)), abs_nonneg (v ⬝ᵥ (A *ᵥ v)), mul_nonneg hR hvn]

end RealSymmetricSpectrum

/-- Concrete non-vacuity witness for `l1_linf_rayleigh_bound` on the real symmetric
`2 × 2` matrix `!![2, 1; 1, 2]`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    ∀ v : Fin 2 → ℝ, |v ⬝ᵥ (A *ᵥ v)| ≤ 3 * (v ⬝ᵥ v) := by
  intro A v
  refine l1_linf_rayleigh_bound A (by norm_num) ?_ ?_ v
  · intro i; fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num
  · intro j; fin_cases j <;> simp [A, Fin.sum_univ_two] <;> norm_num

/-- Concrete non-vacuity witness for `cauchy_interlacing` restricting `!![2, 1; 1, 2]` to index `0`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    have hA : A.IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    let f : Fin 1 → Fin 2 := fun _ => 0
    hA.eigenvalues₀ ⟨1, by decide⟩ ≤ (isHermitian_submatrix hA f).eigenvalues₀ ⟨0, by decide⟩ ∧
    (isHermitian_submatrix hA f).eigenvalues₀ ⟨0, by decide⟩ ≤ hA.eigenvalues₀ ⟨0, by decide⟩ := by
  intro A hA f
  have hf : Function.Injective f := fun x y _ => Subsingleton.elim x y
  simpa [f] using cauchy_interlacing hA hf ⟨0, by decide⟩

end

end BallotBessel.PilatteDecoupling
