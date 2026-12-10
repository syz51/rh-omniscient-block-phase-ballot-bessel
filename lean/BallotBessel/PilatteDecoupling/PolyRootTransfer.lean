/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Root Counting & Reciprocal Eigenvalue Transfer (`Pilatte` §4.3, Lemma 4.12)

Pure-Mathlib (`Bucket B = 0`) formalization of Pilatte (`arXiv:2310.19357`) §4.3 polynomial
zero-counting and reciprocal characteristic polynomial root transfer:
1. **Polynomial Root Counting (`pilatte_lemma_4_12`, Pilatte Lemma 4.12):**
   If a nonzero polynomial `P ∈ ℝ[X]` factors on `[a, b]` as `(∏_{i : Fin k} f_i(x)) * g(x)`
   with each `f_i` Lipschitz on `[a, b]` having a root in `(a, b)` and `g` continuous on `[a, b]`,
   then `P` has at least `k` roots in `(a, b)` counted with multiplicity.
2. **Reverse-Charpoly Eigenvalue Transfer (`revCharpoly`, `card_revCharpoly_roots_le_complex_eigs`):**
   Defines `revCharpoly M := det(1 - X • M)` and maps its real roots in `(-u₀, 0) ∪ (0, u₀)`
   injectively (with multiplicity) to complex eigenvalues `λ` of `M_ℂ` with `‖λ‖ > u₀⁻¹`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical Matrix
open Finset Matrix Polynomial Real

noncomputable section

/-! ## Part 1: Pilatte Lemma 4.12 (Lipschitz Factor Root-Counting) -/

/-- **Pilatte Lemma 4.12 (`pilatte_lemma_4_12`):**
If `P ∈ ℝ[X]` is nonzero and `P.eval x = (∏ i : Fin k, f i x) * g x` on `[a, b]` (`a < b`),
where each `f i` is Lipschitz on `[a, b]` and vanishes at some point of `(a, b)`, and `g` is
continuous on `[a, b]`, then `k ≤ (P.roots.filter (fun x => a < x ∧ x < b)).card`. -/
theorem pilatte_lemma_4_12 {P : ℝ[X]} (hP : P ≠ 0) {a b : ℝ} (_hab : a < b)
    {k : ℕ} (f : Fin k → ℝ → ℝ) (g : ℝ → ℝ)
    (hfact : ∀ x ∈ Set.Icc a b, P.eval x = (∏ i : Fin k, f i x) * g x)
    (hlip : ∀ i : Fin k, ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f i x - f i y| ≤ K * |x - y|)
    (hg : ContinuousOn g (Set.Icc a b))
    (hroot : ∀ i : Fin k, ∃ x ∈ Set.Ioo a b, f i x = 0) :
    k ≤ (P.roots.filter fun x => a < x ∧ x < b).card := by
  -- Step 1: at any `x₀ ∈ (a, b)`, `#{i | f i x₀ = 0} ≤ P.rootMultiplicity x₀`.
  have hmult : ∀ x₀ ∈ Set.Ioo a b,
      (Finset.univ.filter fun i : Fin k => f i x₀ = 0).card ≤ P.rootMultiplicity x₀ := by
    intro x₀ hx₀
    by_contra hlt; push Not at hlt
    set S := Finset.univ.filter fun i : Fin k => f i x₀ = 0
    set m := P.rootMultiplicity x₀
    obtain ⟨Q, hPQ, hQ_not_dvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP x₀
    have hQx₀_ne : Q.eval x₀ ≠ 0 := by
      intro h0
      exact hQ_not_dvd (Polynomial.dvd_iff_isRoot.mpr h0)
    -- Choose Lipschitz constants `K : Fin k → ℝ`
    choose K hK_nn hK_lip using hlip
    have hf_cont : ∀ i : Fin k, ContinuousOn (f i) (Set.Icc a b) := fun i => by
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      have hK1 : 0 < K i + 1 := by linarith [hK_nn i]
      refine ⟨ε / (K i + 1), div_pos hε hK1, fun y hy hxy => ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      calc |f i y - f i x| ≤ K i * |y - x| := hK_lip i y hy x hx
        _ ≤ (K i + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (K i + 1) * (ε / (K i + 1)) := mul_lt_mul_of_pos_left hxy hK1
        _ = ε := mul_div_cancel₀ ε hK1.ne'
    -- Sequence `u n = x₀ + δ / (n + 1)` inside `(a, b) \ {x₀}` tending to `x₀`
    set δ : ℝ := min (b - x₀) (x₀ - a) / 2
    have hδ_pos : 0 < δ := by
      have h1 : 0 < b - x₀ := sub_pos.mpr hx₀.2
      have h2 : 0 < x₀ - a := sub_pos.mpr hx₀.1
      dsimp only [δ]; positivity
    let u : ℕ → ℝ := fun n => x₀ + δ / ((n : ℝ) + 1)
    have hu_mem : ∀ n, u n ∈ Set.Icc a b := fun n => by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < δ / ((n : ℝ) + 1) := div_pos hδ_pos (by linarith)
      have hdiv_le : δ / ((n : ℝ) + 1) ≤ δ := div_le_self hδ_pos.le hn1
      have hδ1 : δ ≤ (b - x₀) / 2 := by
        dsimp only [δ]; linarith [min_le_left (b - x₀) (x₀ - a)]
      have hxb : x₀ < b := hx₀.2
      exact ⟨by dsimp only [u]; linarith [hx₀.1], by dsimp only [u]; linarith⟩
    have hx₀_mem : x₀ ∈ Set.Icc a b := ⟨hx₀.1.le, hx₀.2.le⟩
    have hu_ne : ∀ n, u n ≠ x₀ := fun n => by
      dsimp only [u]; linarith [div_pos hδ_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds x₀) := by
      have h0 : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := δ)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [u] using tendsto_const_nhds.add h0
    have hbound : ∀ n : ℕ,
        |Q.eval (u n)| ≤ (∏ i ∈ S, K i) * |u n - x₀| ^ (S.card - m) *
          (∏ i ∈ Sᶜ, |f i (u n)|) * |g (u n)| := fun n => by
      have hdiff_pos : 0 < |u n - x₀| := abs_pos.mpr (sub_ne_zero.mpr (hu_ne n))
      have hpow_pos : 0 < |u n - x₀| ^ m := pow_pos hdiff_pos m
      have hP_eval : |P.eval (u n)| = |u n - x₀| ^ m * |Q.eval (u n)| := by
        rw [hPQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, abs_mul, abs_pow]
      have hP_fact : |P.eval (u n)| = (∏ i ∈ S, |f i (u n)|) * (∏ i ∈ Sᶜ, |f i (u n)|) * |g (u n)| := by
        rw [hfact (u n) (hu_mem n), abs_mul, Finset.abs_prod, ← Finset.prod_mul_prod_compl S]
      have hS_le : ∏ i ∈ S, |f i (u n)| ≤ (∏ i ∈ S, K i) * |u n - x₀| ^ S.card := by
        have h1 : ∏ i ∈ S, |f i (u n)| ≤ ∏ i ∈ S, (K i * |u n - x₀|) := by
          gcongr with i hi
          have h0 : f i x₀ = 0 := (Finset.mem_filter.mp hi).2
          simpa [h0] using hK_lip i (u n) (hu_mem n) x₀ hx₀_mem
        exact h1.trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_const])
      have hpow_split : |u n - x₀| ^ S.card = |u n - x₀| ^ m * |u n - x₀| ^ (S.card - m) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      have hmul : |u n - x₀| ^ m * |Q.eval (u n)| ≤
          |u n - x₀| ^ m * ((∏ i ∈ S, K i) * |u n - x₀| ^ (S.card - m) *
            (∏ i ∈ Sᶜ, |f i (u n)|) * |g (u n)|) := by
        rw [← hP_eval, hP_fact]
        have hnn : 0 ≤ (∏ i ∈ Sᶜ, |f i (u n)|) * |g (u n)| :=
          mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
        calc (∏ i ∈ S, |f i (u n)|) * (∏ i ∈ Sᶜ, |f i (u n)|) * |g (u n)|
            = (∏ i ∈ S, |f i (u n)|) * ((∏ i ∈ Sᶜ, |f i (u n)|) * |g (u n)|) := by ring
          _ ≤ ((∏ i ∈ S, K i) * |u n - x₀| ^ S.card) * ((∏ i ∈ Sᶜ, |f i (u n)|) * |g (u n)|) :=
              mul_le_mul_of_nonneg_right hS_le hnn
          _ = _ := by rw [hpow_split]; ring
      exact le_of_mul_le_mul_left hmul hpow_pos
    have hlhs : Filter.Tendsto (fun n => |Q.eval (u n)|) Filter.atTop (nhds |Q.eval x₀|) :=
      (Q.continuous.abs.tendsto x₀).comp hu_tendsto
    have hpow_zero : Filter.Tendsto (fun n => |u n - x₀| ^ (S.card - m)) Filter.atTop (nhds 0) := by
      have hsub0 : Filter.Tendsto (fun n => |u n - x₀|) Filter.atTop (nhds 0) := by
        simpa [sub_self, abs_zero] using (hu_tendsto.sub_const x₀).abs
      simpa [zero_pow (by omega : S.card - m ≠ 0)] using hsub0.pow (S.card - m)
    have hrest_tendsto : Filter.Tendsto (fun n => (∏ i ∈ Sᶜ, |f i (u n)|) * |g (u n)|) Filter.atTop
        (nhds ((∏ i ∈ Sᶜ, |f i x₀|) * |g x₀|)) := by
      have hu_within : Filter.Tendsto u Filter.atTop (nhdsWithin x₀ (Set.Icc a b)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
          (Filter.Eventually.of_forall hu_mem)
      have hf_t : ∀ i ∈ Sᶜ, Filter.Tendsto (fun n => |f i (u n)|) Filter.atTop (nhds |f i x₀|) :=
        fun i _ => ((hf_cont i x₀ hx₀_mem).abs.tendsto).comp hu_within
      have hg_t : Filter.Tendsto (fun n => |g (u n)|) Filter.atTop (nhds |g x₀|) :=
        ((hg x₀ hx₀_mem).abs.tendsto).comp hu_within
      have hprod_t : ∀ T : Finset (Fin k),
          Filter.Tendsto (fun n => ∏ i ∈ T, |f i (u n)|) Filter.atTop
            (nhds (∏ i ∈ T, |f i x₀|)) := fun T => by
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (((hf_cont a x₀ hx₀_mem).abs.tendsto).comp hu_within).mul ih
      exact (hprod_t Sᶜ).mul hg_t
    have hrhs : Filter.Tendsto
        (fun n => (∏ i ∈ S, K i) * |u n - x₀| ^ (S.card - m) *
          (∏ i ∈ Sᶜ, |f i (u n)|) * |g (u n)|) Filter.atTop (nhds 0) := by
      have h1 := ((tendsto_const_nhds (x := ∏ i ∈ S, K i)).mul hpow_zero).mul hrest_tendsto
      simpa [mul_assoc] using h1
    have hle0 : |Q.eval x₀| ≤ 0 := le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hbound)
    exact hQx₀_ne (abs_nonpos_iff.mp hle0)
  -- Step 2: pick one root `r i ∈ (a, b)` for each `i : Fin k` and sum multiplicities over `image r`.
  choose r hr_mem hr_zero using hroot
  let R := Finset.univ.image r
  have hk_sum : k = ∑ x ∈ R, (Finset.univ.filter fun i : Fin k => r i = x).card := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
      (t := R) (f := r) (fun i _ => Finset.mem_image_of_mem r (Finset.mem_univ i))
    simpa [Fintype.card_fin] using this
  have hle_sum : ∑ x ∈ R, (Finset.univ.filter fun i : Fin k => r i = x).card ≤
      ∑ x ∈ R, (P.roots.filter fun y => a < y ∧ y < b).count x := by
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx
    have hsub : (Finset.univ.filter fun i : Fin k => r i = r i₀) ⊆
        (Finset.univ.filter fun i : Fin k => f i (r i₀) = 0) := fun i hi => by
      have heq := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq ▸ hr_zero i⟩
    have hc1 := (Finset.card_le_card hsub).trans (hmult (r i₀) (hr_mem i₀))
    have hcnt : (P.roots.filter fun y => a < y ∧ y < b).count (r i₀) = P.rootMultiplicity (r i₀) := by
      have hmem : a < r i₀ ∧ r i₀ < b := hr_mem i₀
      rw [Multiset.count_filter_of_pos (p := fun y => a < y ∧ y < b) hmem, Polynomial.count_roots]
    omega
  have hsum_le_card : ∑ x ∈ R, (P.roots.filter fun y => a < y ∧ y < b).count x ≤
      (P.roots.filter fun y => a < y ∧ y < b).card := by
    let M := P.roots.filter fun y => a < y ∧ y < b
    have hcard_eq : M.card = ∑ x ∈ M.toFinset, M.count x :=
      (Multiset.toFinset_sum_count_eq M).symm
    have h1 : ∑ x ∈ R, M.count x = ∑ x ∈ R ∩ M.toFinset, M.count x := by
      rw [← Finset.sum_subset (Finset.inter_subset_left)]
      intro x hx hnot
      have hnm : x ∉ M := fun hm => hnot (Finset.mem_inter.mpr ⟨hx, Multiset.mem_toFinset.mpr hm⟩)
      exact Multiset.count_eq_zero_of_notMem hnm
    rw [h1, hcard_eq]
    exact Finset.sum_le_sum_of_subset (Finset.inter_subset_right)
  omega

/-! ## Part 2: Reverse Characteristic Polynomial `det(1 - X • M)` -/

/-- Reverse characteristic polynomial `Q_M(X) := det(1 - X • M)` in `ℝ[X]`. -/
def revCharpoly {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℝ[X] :=
  (1 - (Polynomial.X : ℝ[X]) • M.map Polynomial.C).det

lemma revCharpoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (u : ℝ) :
    (revCharpoly M).eval u = (1 - u • M).det := by
  unfold revCharpoly
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  split_ifs <;> simp

lemma revCharpoly_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    revCharpoly M ≠ 0 := by
  intro h0
  have h1 := revCharpoly_eval M 0
  rw [h0, Polynomial.eval_zero, zero_smul, sub_zero, Matrix.det_one] at h1
  norm_num at h1

/-- Over `ℂ`, `(revCharpoly M).map Complex.ofRealHom = ∏_{λ ∈ roots(M_ℂ)} (1 - C λ * X)`. -/
lemma revCharpoly_map_complex_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (revCharpoly M).map Complex.ofRealHom =
      ((M.map Complex.ofReal).charpoly.roots.map fun z => (1 : ℂ[X]) - Polynomial.C z * Polynomial.X).prod := by
  let MC : Matrix ι ι ℂ := M.map Complex.ofReal
  let Q₁ : ℂ[X] := (revCharpoly M).map Complex.ofRealHom
  let Q₂ : ℂ[X] := (MC.charpoly.roots.map fun z => (1 : ℂ[X]) - Polynomial.C z * Polynomial.X).prod
  -- Two polynomials over `ℂ` agreeing at all nonzero `u : ℂ` are equal
  have heq_eval : ∀ u : ℂ, u ≠ 0 → Q₁.eval u = Q₂.eval u := by
    intro u hu
    have hQ1 : Q₁.eval u = (1 - u • MC).det := by
      dsimp only [Q₁, revCharpoly]
      have hmap : ((1 - (Polynomial.X : ℝ[X]) • M.map Polynomial.C).det).map Complex.ofRealHom =
          (1 - (Polynomial.X : ℂ[X]) • MC.map Polynomial.C).det := by
        rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
        congr 1; ext i j
        simp only [MC, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_mapRingHom,
          Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
        split_ifs <;> simp
      rw [hmap, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      split_ifs <;> simp
    have hsplit : MC.charpoly.Splits := IsAlgClosed.splits MC.charpoly
    have hchar_eq : MC.charpoly = (MC.charpoly.roots.map fun z => Polynomial.X - Polynomial.C z).prod :=
      hsplit.eq_prod_roots_of_monic (Matrix.charpoly_monic MC)
    have hcard : MC.charpoly.roots.card = Fintype.card ι := by
      rw [Polynomial.splits_iff_card_roots.mp hsplit, Matrix.charpoly_natDegree_eq_dim]
    have hdet_scale : (1 - u • MC).det = u ^ Fintype.card ι * MC.charpoly.eval u⁻¹ := by
      have hmat : 1 - u • MC = u • (Matrix.scalar ι u⁻¹ - MC) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> [rw [mul_sub, mul_inv_cancel₀ hu]; simp]
      rw [hmat, Matrix.det_smul]
      congr 1
      have hev := Matrix.eval_charpoly MC u⁻¹
      simpa [Matrix.charmatrix, Matrix.scalar_apply] using hev.symm
    have hprod_eval : ∀ (T : Multiset ℂ),
        u ^ T.card * (T.map fun z => u⁻¹ - z).prod = (T.map fun z => 1 - z * u).prod := by
      intro T
      induction T using Multiset.induction_on with
      | empty => simp
      | cons z T ih =>
        simp only [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons]
        calc u ^ T.card * u * ((u⁻¹ - z) * (Multiset.map (fun z => u⁻¹ - z) T).prod)
            = (u * (u⁻¹ - z)) * (u ^ T.card * (Multiset.map (fun z => u⁻¹ - z) T).prod) := by ring
          _ = (1 - z * u) * (Multiset.map (fun z => 1 - z * u) T).prod := by
              rw [ih, mul_sub, mul_inv_cancel₀ hu, mul_comm u z]
    rw [hQ1, hdet_scale, hchar_eq, Polynomial.eval_multiset_prod, Multiset.map_map, ← hcard]
    have hfn1 : (Polynomial.eval u⁻¹ ∘ fun z : ℂ => Polynomial.X - Polynomial.C z) =
        fun z => u⁻¹ - z := by ext z; simp
    have hfn2 : (Polynomial.eval u ∘ fun z : ℂ => (1 : ℂ[X]) - Polynomial.C z * Polynomial.X) =
        fun z => 1 - z * u := by ext z; simp
    rw [hfn1, hprod_eval]
    dsimp only [Q₂]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, hfn2]
  by_contra hne
  have hsub_ne : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hne
  have hinf : ({u : ℂ | u ≠ 0}).Infinite := by
    have : ({u : ℂ | u ≠ 0}) = Set.univ \ {0} := by ext u; simp
    rw [this]; exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
  obtain ⟨u, hu_ne, hu_not_root⟩ := hinf.exists_notMem_finset (Q₁ - Q₂).roots.toFinset
  have hroot : (Q₁ - Q₂).eval u = 0 := by
    rw [Polynomial.eval_sub, heq_eval u hu_ne, sub_self]
  exact hu_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr hroot))

/-- Real roots of `revCharpoly M` in `(-u₀, 0) ∪ (0, u₀)` (counted with multiplicity) are bounded
by the number of complex eigenvalues `λ` of `M` with `‖λ‖ > u₀⁻¹`. -/
theorem card_revCharpoly_roots_le_complex_eigs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ((revCharpoly M).roots.filter fun x => 0 < x ∧ x < u₀).card +
    ((revCharpoly M).roots.filter fun x => -u₀ < x ∧ x < 0).card ≤
      ((M.map Complex.ofReal).charpoly.roots.filter fun z => u₀⁻¹ < ‖z‖).card := by
  let Q := revCharpoly M
  have hQ_ne : Q ≠ 0 := revCharpoly_ne_zero M
  let MC : Matrix ι ι ℂ := M.map Complex.ofReal
  -- Step 1: For any `x ≠ 0`, `Q.rootMultiplicity x = MC.charpoly.roots.count ((x⁻¹ : ℝ) : ℂ)`.
  have hmult_eq : ∀ x : ℝ, x ≠ 0 →
      Q.rootMultiplicity x = MC.charpoly.roots.count ((x⁻¹ : ℝ) : ℂ) := by
    intro x hx
    have hmap_mult : (Q.map Complex.ofRealHom).rootMultiplicity (x : ℂ) = Q.rootMultiplicity x :=
      (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective x).symm
    rw [← hmap_mult, revCharpoly_map_complex_eq_prod]
    have hprod_mult : ∀ (T : Multiset ℂ),
        (T.map fun z => (1 : ℂ[X]) - Polynomial.C z * Polynomial.X).prod.rootMultiplicity (x : ℂ) =
          T.count ((x⁻¹ : ℝ) : ℂ) := by
      intro T
      induction T using Multiset.induction_on with
      | empty => simp
      | cons z T ih =>
        have hf_ne : ((1 : ℂ[X]) - Polynomial.C z * Polynomial.X) ≠ 0 := by
          intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
        have hT_ne : (T.map fun w => (1 : ℂ[X]) - Polynomial.C w * Polynomial.X).prod ≠ 0 := by
          intro h0
          have hev := congrArg (Polynomial.eval 0) h0
          rw [Polynomial.eval_multiset_prod, Multiset.map_map, Polynomial.eval_zero] at hev
          have h1 : (T.map (Polynomial.eval 0 ∘ fun w : ℂ => (1 : ℂ[X]) - Polynomial.C w * Polynomial.X)).prod = 1 := by
            have hconst : ∀ y ∈ T.map (Polynomial.eval 0 ∘ fun w : ℂ => (1 : ℂ[X]) - Polynomial.C w * Polynomial.X), y = 1 := by
              intro y hy; obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hy; simp
            rw [Multiset.eq_replicate.mpr ⟨rfl, hconst⟩, Multiset.prod_replicate, one_pow]
          rw [h1] at hev; exact one_ne_zero hev
        rw [Multiset.map_cons, Multiset.prod_cons,
          Polynomial.rootMultiplicity_mul (mul_ne_zero hf_ne hT_ne), ih, Multiset.count_cons,
          add_comm]
        congr 1
        by_cases hz : ((x⁻¹ : ℝ) : ℂ) = z
        · subst hz
          have hlin : (1 : ℂ[X]) - Polynomial.C ((x⁻¹ : ℝ) : ℂ) * Polynomial.X =
              Polynomial.C (-((x⁻¹ : ℝ) : ℂ)) * (Polynomial.X - Polynomial.C (x : ℂ)) := by
            apply Polynomial.funext; intro t
            simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_inv]
            have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
            field_simp [hxC]; ring
          have hc_ne : Polynomial.C (-((x⁻¹ : ℝ) : ℂ)) ≠ 0 := by
            simp [hx]
          rw [hlin, Polynomial.rootMultiplicity_mul (mul_ne_zero hc_ne (Polynomial.X_sub_C_ne_zero _)),
            Polynomial.rootMultiplicity_C, zero_add, Polynomial.rootMultiplicity_X_sub_C,
            ite_eq_left rfl, ite_eq_left rfl]
        · have hnotroot : ¬ ((1 : ℂ[X]) - Polynomial.C z * Polynomial.X).IsRoot (x : ℂ) := by
            simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero]
            intro h1
            apply hz
            have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
            rw [Complex.ofReal_inv]
            exact (eq_inv_of_mul_eq_one_left h1.symm).symm
          rw [Polynomial.rootMultiplicity_eq_zero hnotroot, ite_eq_right hz]
    exact hprod_mult MC.charpoly.roots
  -- Step 2: Combine disjoint `(0, u₀)` and `(-u₀, 0)` filters on `Q.roots` and map `x ↦ (x⁻¹ : ℂ)`.
  let A := Q.roots.filter fun x => (0 < x ∧ x < u₀) ∨ (-u₀ < x ∧ x < 0)
  have hadd : (Q.roots.filter fun x => 0 < x ∧ x < u₀).card +
      (Q.roots.filter fun x => -u₀ < x ∧ x < 0).card = A.card := by
    have hunion : (Q.roots.filter fun x => 0 < x ∧ x < u₀) +
        (Q.roots.filter fun x => -u₀ < x ∧ x < 0) = A := by
      ext x
      rw [Multiset.count_add]
      by_cases h1 : 0 < x ∧ x < u₀
      · have h2 : ¬ (-u₀ < x ∧ x < 0) := fun h2 => by linarith [h1.1, h2.2]
        simp [A, h1, h2]
      · by_cases h2 : -u₀ < x ∧ x < 0
        · simp [A, h1, h2]
        · simp [A, h1, h2]
    rw [← Multiset.card_add, hunion]
  rw [hadd]
  let B := MC.charpoly.roots.filter fun z => u₀⁻¹ < ‖z‖
  have hA_card : A.card = ∑ x ∈ A.toFinset, A.count x :=
    (Multiset.toFinset_sum_count_eq A).symm
  have hB_card : B.card = ∑ z ∈ B.toFinset, B.count z :=
    (Multiset.toFinset_sum_count_eq B).symm
  rw [hA_card, hB_card]
  have hmaps : ∀ x ∈ A.toFinset, ((x⁻¹ : ℝ) : ℂ) ∈ B.toFinset := by
    intro x hx
    have hxA := Multiset.mem_toFinset.mp hx
    obtain ⟨hxQ, hcond⟩ := Multiset.mem_filter.mp hxA
    have hx_ne : x ≠ 0 := by rcases hcond with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have hnorm : u₀⁻¹ < ‖((x⁻¹ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_inv]
      have habs : 0 < |x| ∧ |x| < u₀ := by
        rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨abs_pos.mpr hx_ne, by rwa [abs_of_pos h1]⟩
        · exact ⟨abs_pos.mpr hx_ne, by rw [abs_of_neg h2]; linarith⟩
      exact (inv_lt_inv₀ hu₀ habs.1).mpr habs.2
    have hcnt_pos : 0 < MC.charpoly.roots.count ((x⁻¹ : ℝ) : ℂ) := by
      rw [← hmult_eq x hx_ne, ← Polynomial.count_roots]
      exact Multiset.count_pos.mpr hxQ
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨Multiset.count_pos.mp hcnt_pos, hnorm⟩)
  have hinj : Set.InjOn (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) (A.toFinset : Set ℝ) := fun x _ y _ hxy => by
    have h1 : x⁻¹ = y⁻¹ := Complex.ofReal_injective hxy
    exact inv_injective h1
  calc ∑ x ∈ A.toFinset, A.count x
      ≤ ∑ x ∈ A.toFinset, B.count ((x⁻¹ : ℝ) : ℂ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxA := Multiset.mem_toFinset.mp hx
        have hcond := (Multiset.mem_filter.mp hxA).2
        have hx_ne : x ≠ 0 := by rcases hcond with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        have hA_cnt : A.count x = Q.rootMultiplicity x := by
          rw [Multiset.count_filter_of_pos (p := fun y => (0 < y ∧ y < u₀) ∨ (-u₀ < y ∧ y < 0)) hcond,
            Polynomial.count_roots]
        have hB_mem := Multiset.mem_toFinset.mp (hmaps x hx)
        have hB_cnt : B.count ((x⁻¹ : ℝ) : ℂ) = MC.charpoly.roots.count ((x⁻¹ : ℝ) : ℂ) :=
          Multiset.count_filter_of_pos (p := fun z : ℂ => u₀⁻¹ < ‖z‖) (Multiset.mem_filter.mp hB_mem).2
        rw [hA_cnt, hB_cnt, hmult_eq x hx_ne]
    _ = ∑ z ∈ A.toFinset.image (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)), B.count z :=
        (Finset.sum_image (f := fun z : ℂ => B.count z) hinj).symm
    _ ≤ ∑ z ∈ B.toFinset, B.count z :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)

/-- Concrete non-vacuity witness for `pilatte_lemma_4_12`: the quadratic `P(X) = (X - 1/3)(X - 2/3)`
has at least `2` roots in `(0, 1)`. -/
example :
    2 ≤ (((Polynomial.X - Polynomial.C (1 / 3 : ℝ)) *
      (Polynomial.X - Polynomial.C (2 / 3 : ℝ))).roots.filter fun x => 0 < x ∧ x < 1).card := by
  let P : ℝ[X] := (Polynomial.X - Polynomial.C (1 / 3 : ℝ)) * (Polynomial.X - Polynomial.C (2 / 3 : ℝ))
  have hP : P ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  let f : Fin 2 → ℝ → ℝ := fun i x => if i.1 = 0 then x - 1 / 3 else x - 2 / 3
  refine pilatte_lemma_4_12 hP (by norm_num : (0 : ℝ) < 1) f (fun _ => 1) ?_ ?_ continuousOn_const ?_
  · intro x _; simp [P, f, Fin.prod_univ_two]
  · intro i; refine ⟨1, by norm_num, fun x _ y _ => ?_⟩
    fin_cases i <;> simp [f]
  · intro i; fin_cases i
    · exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, by simp [f]⟩
    · exact ⟨2 / 3, ⟨by norm_num, by norm_num⟩, by simp [f]⟩

end

end BallotBessel.PilatteDecoupling
