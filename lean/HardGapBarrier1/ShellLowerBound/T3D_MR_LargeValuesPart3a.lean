/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart2
import HardGapBarrier1.ShellLowerBound.T3D_HaarFactorizationPart1
import OpenAI.PrimeGaps.MellinSmoothing

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Large Values Part 3a (`T3D_MR_LargeValuesPart3a`)

Proves the two RH contour-shifted Riesz-Mellin Gram entry bounds needed for MR16 Lemmas 9 & 11:
1. `sum_inv_one_add_sq_well_spaced`: `∑_{t ∈ 𝒯} 1 / (1 + (t - t₀)^2) ≤ 10` for `1`-separated `𝒯`.
2. `rieszSum_one_shift_bound_rh`: contour shift of `∑ (1 - n/X) n^{-iu}` from `σ = 2` to `σ = 5/8`.
3. `rieszSum_vonMangoldt_shift_bound_rh`: contour shift of `∑ Λ(n) (1 - n/X) n^{-iu}` to `σ = 3/4`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical Topology
open Complex Real MeasureTheory Filter
open OpenAI.PrimeGaps

/-- For any `1`-separated finite set `𝒯 ⊆ ℝ` and any center `t₀ : ℝ`,
`∑ t ∈ 𝒯, 1 / (1 + (t - t₀)^2) ≤ 10`. -/
lemma sum_inv_one_add_sq_well_spaced (𝒯 : Finset ℝ) (t₀ : ℝ)
    (hsep : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    ∑ t ∈ 𝒯, (1 : ℝ) / (1 + (t - t₀) ^ 2) ≤ 10 := by
  have hinj : Set.InjOn (fun t : ℝ => ⌊t - t₀⌋) (𝒯 : Set ℝ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    have h1 := hsep t₁ ht₁ t₂ ht₂ hne
    have hlt1 := Int.floor_le (t₁ - t₀)
    have hgt1 := Int.lt_floor_add_one (t₁ - t₀)
    have hlt2 := Int.floor_le (t₂ - t₀)
    have hgt2 := Int.lt_floor_add_one (t₂ - t₀)
    dsimp only at heq
    rw [heq] at hlt1 hgt1
    have habs : |t₁ - t₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  let A₀ := 𝒯.filter (fun t => ⌊t - t₀⌋ = 0 ∨ ⌊t - t₀⌋ = -1)
  let A_pos := 𝒯.filter (fun t => 1 ≤ ⌊t - t₀⌋)
  let A_neg := 𝒯.filter (fun t => ⌊t - t₀⌋ ≤ -2)
  have hpart : ∑ t ∈ 𝒯, (1 : ℝ) / (1 + (t - t₀) ^ 2) =
      (∑ t ∈ A₀, (1 : ℝ) / (1 + (t - t₀) ^ 2)) +
      (∑ t ∈ A_pos, (1 : ℝ) / (1 + (t - t₀) ^ 2)) +
      (∑ t ∈ A_neg, (1 : ℝ) / (1 + (t - t₀) ^ 2)) := by
    have hd1 : Disjoint A₀ A_pos := Finset.disjoint_left.mpr fun t h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (A₀ ∪ A_pos) A_neg := Finset.disjoint_left.mpr fun t h1 h2 => by
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with ha | hb
      · have := (Finset.mem_filter.mp ha).2; omega
      · have := (Finset.mem_filter.mp hb).2; omega
    have hun : (A₀ ∪ A_pos) ∪ A_neg = 𝒯 := by
      ext t; simp only [A₀, A_pos, A_neg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
      · intro ht; by_cases h1 : 1 ≤ ⌊t - t₀⌋
        · exact Or.inl (Or.inr ⟨ht, h1⟩)
        · by_cases h2 : ⌊t - t₀⌋ ≤ -2
          · exact Or.inr ⟨ht, h2⟩
          · exact Or.inl (Or.inl ⟨ht, by omega⟩)
    rw [← hun, Finset.sum_union hd2, Finset.sum_union hd1]
  rw [hpart]
  have hA0 : ∑ t ∈ A₀, (1 : ℝ) / (1 + (t - t₀) ^ 2) ≤ 2 := by
    have hcard : A₀.card ≤ 2 := by
      have himg : A₀.image (fun t : ℝ => ⌊t - t₀⌋) ⊆ ({0, -1} : Finset ℤ) := by
        intro k hk
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
        rcases (Finset.mem_filter.mp ht).2 with h0 | hm1
        · simp [h0]
        · simp [hm1]
      have hinj0 : Set.InjOn (fun t : ℝ => ⌊t - t₀⌋) (A₀ : Set ℝ) :=
        hinj.mono (Finset.filter_subset _ _)
      calc A₀.card = (A₀.image (fun t : ℝ => ⌊t - t₀⌋)).card := (Finset.card_image_of_injOn hinj0).symm
        _ ≤ ({0, -1} : Finset ℤ).card := Finset.card_le_card himg
        _ ≤ 2 := by decide
    calc ∑ t ∈ A₀, (1 : ℝ) / (1 + (t - t₀) ^ 2) ≤ ∑ _t ∈ A₀, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => div_le_one_of_le₀ (by linarith [sq_nonneg (t - t₀)]) (by positivity)
      _ = (A₀.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 := by exact_mod_cast hcard
  have hinv_sq_fin : ∀ (S : Finset ℕ), (∀ m ∈ S, 1 ≤ m) → ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
    intro S hS
    by_cases hne : S.Nonempty
    · let M := S.sup id
      have hsub : S ⊆ Finset.Ioc 0 M := fun m hm =>
        Finset.mem_Ioc.mpr ⟨hS m hm, Finset.le_sup (f := id) hm⟩
      calc ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2
          ≤ ∑ m ∈ Finset.Ioc 0 M, (1 : ℝ) / (m : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 2 := by
            have h1 := sum_Ioc_inv_sq_le (R := 1) (M := M) le_rfl
            by_cases hM0 : M = 0
            · simp [hM0]
            · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
              have hsplit : Finset.Ioc 0 M = insert 1 (Finset.Ioc 1 M) := by
                ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hsplit, Finset.sum_insert (by simp)]
              have h1' : ∑ n ∈ Finset.Ioc 1 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
                simpa using h1
              simp only [Nat.cast_one, one_pow, div_one]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
  have hA_pos : ∑ t ∈ A_pos, (1 : ℝ) / (1 + (t - t₀) ^ 2) ≤ 2 := by
    let f : ℝ → ℕ := fun t => ⌊t - t₀⌋.toNat
    have hinj_p : Set.InjOn f (A_pos : Set ℝ) := fun t₁ ht₁ t₂ ht₂ heq => by
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      have hc1 : (f t₁ : ℤ) = ⌊t₁ - t₀⌋ := Int.toNat_of_nonneg (by omega)
      have hc2 : (f t₂ : ℤ) = ⌊t₂ - t₀⌋ := Int.toNat_of_nonneg (by omega)
      have hzeq : ⌊t₁ - t₀⌋ = ⌊t₂ - t₀⌋ := by rw [← hc1, ← hc2, heq]
      exact hinj (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1 hzeq
    calc ∑ t ∈ A_pos, (1 : ℝ) / (1 + (t - t₀) ^ 2)
        ≤ ∑ t ∈ A_pos, (1 : ℝ) / (f t : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          have h1 : 1 ≤ ⌊t - t₀⌋ := (Finset.mem_filter.mp ht).2
          have hcast : (f t : ℤ) = ⌊t - t₀⌋ := Int.toNat_of_nonneg (by omega)
          have hfl : (f t : ℝ) ≤ t - t₀ := by
            have : (f t : ℝ) = (⌊t - t₀⌋ : ℝ) := by exact_mod_cast hcast
            rw [this]; exact Int.floor_le (t - t₀)
          have hf_pos : (0 : ℝ) < (f t : ℝ) := by
            have : 1 ≤ f t := by omega
            exact_mod_cast this
          have hsq : (f t : ℝ) ^ 2 ≤ 1 + (t - t₀) ^ 2 := by
            nlinarith [pow_le_pow_left₀ hf_pos.le hfl 2]
          exact one_div_le_one_div_of_le (sq_pos_of_pos hf_pos) hsq
      _ = ∑ m ∈ A_pos.image f, (1 : ℝ) / (m : ℝ) ^ 2 :=
          (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2)
            (fun x hx y hy h => hinj_p hx hy h)).symm
      _ ≤ 2 := hinv_sq_fin _ fun m hm => by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
          have h1 := (Finset.mem_filter.mp ht).2
          have hc : (f t : ℤ) = ⌊t - t₀⌋ := Int.toNat_of_nonneg (by omega)
          omega
  have hA_neg : ∑ t ∈ A_neg, (1 : ℝ) / (1 + (t - t₀) ^ 2) ≤ 2 := by
    let f : ℝ → ℕ := fun t => (-⌊t - t₀⌋ - 1).toNat
    have hinj_n : Set.InjOn f (A_neg : Set ℝ) := fun t₁ ht₁ t₂ ht₂ heq => by
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      have hc1 : (f t₁ : ℤ) = -⌊t₁ - t₀⌋ - 1 := Int.toNat_of_nonneg (by omega)
      have hc2 : (f t₂ : ℤ) = -⌊t₂ - t₀⌋ - 1 := Int.toNat_of_nonneg (by omega)
      have hzeq : ⌊t₁ - t₀⌋ = ⌊t₂ - t₀⌋ := by omega
      exact hinj (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1 hzeq
    calc ∑ t ∈ A_neg, (1 : ℝ) / (1 + (t - t₀) ^ 2)
        ≤ ∑ t ∈ A_neg, (1 : ℝ) / (f t : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          have h1 : ⌊t - t₀⌋ ≤ -2 := (Finset.mem_filter.mp ht).2
          have hcast : (f t : ℤ) = -⌊t - t₀⌋ - 1 := Int.toNat_of_nonneg (by omega)
          have hfl : (f t : ℝ) ≤ -(t - t₀) := by
            have hlt := Int.lt_floor_add_one (t - t₀)
            have : (f t : ℝ) = -((⌊t - t₀⌋ : ℝ) + 1) := by
              have hc : ((f t : ℤ) : ℝ) = ((-⌊t - t₀⌋ - 1 : ℤ) : ℝ) := by exact_mod_cast hcast
              push_cast at hc; linarith
            linarith
          have hf_pos : (0 : ℝ) < (f t : ℝ) := by
            have : 1 ≤ f t := by omega
            exact_mod_cast this
          have hsq : (f t : ℝ) ^ 2 ≤ 1 + (t - t₀) ^ 2 := by
            have := pow_le_pow_left₀ hf_pos.le hfl 2
            rw [neg_sq] at this; linarith
          exact one_div_le_one_div_of_le (sq_pos_of_pos hf_pos) hsq
      _ = ∑ m ∈ A_neg.image f, (1 : ℝ) / (m : ℝ) ^ 2 :=
          (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2)
            (fun x hx y hy h => hinj_n hx hy h)).symm
      _ ≤ 2 := hinv_sq_fin _ fun m hm => by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
          have h1 := (Finset.mem_filter.mp ht).2
          have hc : (f t : ℤ) = -⌊t - t₀⌋ - 1 := Int.toNat_of_nonneg (by omega)
          omega
  linarith

/-- Global `Re s = 5/8` bound under RH for ALL `τ : ℝ` (combining `rh_zeta_five_eighths_bound`
on `|τ| ≥ 4` with compact continuity on `[-4, 4]`). -/
lemma rh_zeta_five_eighths_all (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ,
      ‖riemannZeta ((5 / 8 : ℝ) + (τ : ℂ) * I)‖ ≤ C * (|τ| + 2) ^ (1 / 100 : ℝ) := by
  obtain ⟨C₁, hC₁, hbig⟩ := rh_zeta_five_eighths_bound hRH
  have hcont : ContinuousOn (fun τ : ℝ => riemannZeta ((5 / 8 : ℝ) + (τ : ℂ) * I)) (Set.Icc (-4) 4) := by
    intro τ _
    have hne : ((5 / 8 : ℝ) : ℂ) + (τ : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; norm_num at this
    have hmap : Continuous (fun t : ℝ => ((5 / 8 : ℝ) : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => ((5 / 8 : ℝ) : ℂ) + (t : ℂ) * I)
      (differentiableAt_riemannZeta hne).continuousAt hmap.continuousAt).continuousWithinAt
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C₁ (max C₂ 1), lt_of_lt_of_le hC₁ (le_max_left _ _), fun τ => ?_⟩
  by_cases hτ : 4 ≤ |τ|
  · exact (hbig τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hτ
    have hmem : τ ∈ Set.Icc (-4 : ℝ) 4 := abs_le.mp hτ.le
    have hpow1 : (1 : ℝ) ≤ (|τ| + 2) ^ (1 / 100 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg τ]) (by norm_num)
    calc ‖riemannZeta ((5 / 8 : ℝ) + (τ : ℂ) * I)‖
        ≤ C₂ := hC₂ τ hmem
      _ ≤ max C₁ (max C₂ 1) := le_trans (le_max_left _ _) (le_max_right _ _)
      _ ≤ max C₁ (max C₂ 1) * (|τ| + 2) ^ (1 / 100 : ℝ) :=
          le_mul_of_one_le_right (le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_right _ _))) hpow1

/-- Rewrite `mellinInv σ F (1 / X)` as `(1 / (2 * π)) * ∫ y, X^{σ + iy} * F(σ + iy)`. -/
lemma mellinInv_inv_eq {σ X : ℝ} (hX : 0 < X) (F : ℂ → ℂ) :
    mellinInv σ F (1 / X) =
      (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, (X : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * F ((σ : ℂ) + (y : ℂ) * I) := by
  simp only [mellinInv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hpow : ((1 : ℂ) / (X : ℂ)) ^ (-((σ : ℂ) + (y : ℂ) * I)) = (X : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) := by
    have hinv_pos : 0 < (1 / X : ℝ) := one_div_pos.mpr hX
    have heq1 : ((1 : ℂ) / (X : ℂ)) = ((1 / X : ℝ) : ℂ) := by push_cast; rfl
    rw [heq1, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hinv_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
      ← Complex.ofReal_log hinv_pos.le, ← Complex.ofReal_log hX.le, one_div, Real.log_inv]
    congr 1; push_cast; ring
  dsimp only; rw [hpow, smul_eq_mul]

/-- Auxiliary bound `‖(σ + iy) * (σ + iy + 1)‖ ≥ σ^2 + y^2` for `σ > 0`. -/
lemma norm_s_mul_s_add_one_ge {σ y : ℝ} (hσ : 0 < σ) :
    σ ^ 2 + y ^ 2 ≤ ‖((σ : ℂ) + (y : ℂ) * I) * ((σ : ℂ) + (y : ℂ) * I + 1)‖ := by
  have h1 : ‖(σ : ℂ) + (y : ℂ) * I‖ ^ 2 = σ ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have h2 : ‖(σ : ℂ) + (y : ℂ) * I‖ ≤ ‖(σ : ℂ) + (y : ℂ) * I + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, one_re, add_im, mul_im, one_im]
    nlinarith
  rw [norm_mul, ← h1, sq]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- Helper: differentiability of `z ↦ X^z * (ζ(z + i u) / (z * (z + 1)))` off `{0, -1, 1 - i u}`. -/
private lemma differentiableAt_rieszZeta {X u : ℝ} (hX : 0 < X) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (hne1 : s + (u : ℂ) * I ≠ 1) :
    DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z * (riemannZeta (z + (u : ℂ) * I) / (z * (z + 1)))) s := by
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))
  have hd_sh : DifferentiableAt ℂ (fun z : ℂ => z + (u : ℂ) * I) s :=
    differentiableAt_id.add (differentiableAt_const _)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (z + (u : ℂ) * I)) s :=
    DifferentiableAt.comp (g := riemannZeta) (f := fun z : ℂ => z + (u : ℂ) * I) s
      (differentiableAt_riemannZeta hne1) hd_sh
  have hd3 : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
  exact hd1.mul (hd2.div hd3 (mul_ne_zero hs0 hs1))

/-- Helper: removable-singularity witness for `g(s) = X^s ζ(s + iu) / (s (s + 1))` at `p = 1 - iu`. -/
private lemma rieszZeta_hol_rem {X u : ℝ} (hX_pos : 0 < X) (R : ℝ) :
    let g : ℂ → ℂ := fun s => (X : ℂ) ^ s * (riemannZeta (s + (u : ℂ) * I) / (s * (s + 1)))
    let p : ℂ := 1 - (u : ℂ) * I
    let A : ℂ := (X : ℂ) ^ p / (p * (p + 1))
    ∃ h : ℂ → ℂ,
      HolomorphicOn h (Rectangle (((5 / 8 : ℝ) : ℂ) - (R : ℂ) * I) ((2 : ℂ) + (R : ℂ) * I)) ∧
      Set.EqOn (g - fun s => A / (s - p)) h
        (Rectangle (((5 / 8 : ℝ) : ℂ) - (R : ℂ) * I) ((2 : ℂ) + (R : ℂ) * I) \ {p}) := by
  intro g p A
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let φ : ℂ → ℂ := fun z => (X : ℂ) ^ z / (z * (z + 1))
  let ψ : ℂ → ℂ := fun z => DirichletCharacter.LFunctionTrivChar₁ 1 (z + (u : ℂ) * I)
  let F : ℂ → ℂ := fun z => φ z * ψ z
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hp_in_U : p ∈ U := by simp [U, p]
  have hF_diff : DifferentiableOn ℂ F U := fun z hz => by
    have hz_pos : 0 < z.re := hz
    have hz0 : z ≠ 0 := fun h => by subst h; simp at hz_pos
    have hz1 : z + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hd_φ : DifferentiableAt ℂ φ z :=
      (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))).div
        (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))) (mul_ne_zero hz0 hz1)
    have hd_ψ : DifferentiableAt ℂ ψ z :=
      DifferentiableAt.comp (g := DirichletCharacter.LFunctionTrivChar₁ 1) (f := fun w : ℂ => w + (u : ℂ) * I) z
        (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1 _) (differentiableAt_id.add (differentiableAt_const _))
    exact (hd_φ.mul hd_ψ).differentiableWithinAt
  have hdslope_diff : DifferentiableOn ℂ (dslope F p) U :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds hp_in_U)).mpr hF_diff
  have hrect_sub : Rectangle (((5 / 8 : ℝ) : ℂ) - (R : ℂ) * I) ((2 : ℂ) + (R : ℂ) * I) ⊆ U := fun s hs => by
    have h1 := hs.1
    have hre1 : (((5 / 8 : ℝ) : ℂ) - (R : ℂ) * I).re = 5 / 8 := by simp
    have hre2 : ((2 : ℂ) + (R : ℂ) * I).re = 2 := by simp
    rw [hre1, hre2, Set.uIcc_of_le (by norm_num : (5 / 8 : ℝ) ≤ 2)] at h1
    change 0 < s.re; linarith [h1.1]
  refine ⟨dslope F p, hdslope_diff.mono hrect_sub, fun s hs => ?_⟩
  have hsp : s ≠ p := fun h => hs.2 h
  have hne1 : s + (u : ℂ) * I ≠ 1 := fun h => hsp (by dsimp only [p]; linear_combination h)
  have hsp_eq : s - p = (s + (u : ℂ) * I) - 1 := by simp [p]; ring
  have hψ_s : ψ s = (s - p) * riemannZeta (s + (u : ℂ) * I) := by
    simp only [ψ, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne1,
      DirichletCharacter.LFunction_modOne_eq, hsp_eq]
  have hψ_p : ψ p = 1 := by
    have hp1 : p + (u : ℂ) * I = 1 := by simp [p]
    simp only [ψ, hp1, DirichletCharacter.LFunctionTrivChar₁, Function.update_self,
      Nat.primeFactors_one, Finset.prod_empty]
  rw [dslope_of_ne F hsp, slope_def_field]
  change g s - A / (s - p) = (φ s * ψ s - φ p * ψ p) / (s - p)
  rw [hψ_s, hψ_p, mul_one]
  have hsp_ne : s - p ≠ 0 := sub_ne_zero.mpr hsp
  dsimp only [g, φ, A]
  field_simp [hsp_ne]

/-- Helper: horizontal integrals of `g(s) = X^s ζ(s + iu) / (s (s + 1))` vanish as `R → ∞`. -/
private lemma rieszZeta_HIntegral_tendsto_zero {X u : ℝ} (hX : 2 ≤ X)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    Filter.Tendsto
      (fun R : ℝ => HIntegral (fun s => (X : ℂ) ^ s * (riemannZeta (s + (u : ℂ) * I) / (s * (s + 1))))
        (5 / 8) 2 (sgn * R))
      Filter.atTop (𝓝 0) := by
  have hX_pos : 0 < X := by linarith
  refine squeeze_zero_norm' (a := fun R : ℝ => 40 * X ^ 2 / R) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (|u| + 2)] with R hR
    have hR_pos : 0 < R := by linarith [abs_nonneg u]
    have hpt : ∀ x ∈ Set.uIcc (5 / 8 : ℝ) 2,
        ‖(X : ℂ) ^ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) *
          (riemannZeta ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + (u : ℂ) * I) /
            (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) * ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + 1)))‖ ≤
          20 * X ^ 2 / R := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (5 / 8 : ℝ) ≤ 2)] at hx
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).re = x := by simp
      have him : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + (u : ℂ) * I).im = sgn * R + u := by simp
      have hsabs : |sgn * R| = R := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR_pos]
      have habs_im : 1 ≤ |sgn * R + u| ∧ |sgn * R + u| ≤ 2 * R := by
        have h1 := abs_sub_abs_le_abs_sub (sgn * R) (-u)
        rw [sub_neg_eq_add, abs_neg, hsabs] at h1
        have h2 := abs_add_le (sgn * R) u
        rw [hsabs] at h2
        exact ⟨by linarith, by linarith⟩
      have hlin := Zeta23.RvM.riemannZeta_linear_growth (δ := 5 / 8)
        (s := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + (u : ℂ) * I) (by norm_num)
        (by simpa [hre] using hx.1) (by rw [him]; exact habs_im.1)
      have hζ_le : ‖riemannZeta ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + (u : ℂ) * I)‖ ≤ 10 * R := by
        rw [him] at hlin
        have : (5 / 2 + (5 / 8 : ℝ)⁻¹) * |sgn * R + u| ≤ 5 * (2 * R) := by nlinarith [habs_im.2]
        linarith
      have hden : R ^ 2 ≤ ‖((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) * ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + 1)‖ := by
        have h1 : R ≤ ‖(x : ℂ) + ((sgn * R : ℝ) : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at this
          linarith
        have h2 : R ≤ ‖(x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + 1‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + 1)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add, one_im] at this
          linarith
        rw [norm_mul, sq]; exact mul_le_mul h1 h2 hR_pos.le (norm_nonneg _)
      have hX_pow : X ^ x ≤ X ^ 2 := by
        calc X ^ x ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hx.2
          _ = X ^ 2 := Real.rpow_two X
      rw [hre]
      calc X ^ x * (‖riemannZeta _‖ / _)
          ≤ X ^ 2 * ((10 * R) / R ^ 2) :=
            mul_le_mul hX_pow (div_le_div₀ (by positivity) hζ_le (sq_pos_of_pos hR_pos) hden) (by positivity) (sq_nonneg X)
        _ = 10 * X ^ 2 / R := by field_simp [hR_pos.ne']
        _ ≤ 20 * X ^ 2 / R := by gcongr; norm_num
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hpt x (Set.uIoc_subset_uIcc hx))
    dsimp only [HIntegral]
    calc ‖∫ x in (5 / 8 : ℝ)..(2 : ℝ), _‖
        ≤ (20 * X ^ 2 / R) * |(2 : ℝ) - 5 / 8| := hbd
      _ ≤ (20 * X ^ 2 / R) * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [abs_of_nonneg (by norm_num)]; norm_num
      _ = 40 * X ^ 2 / R := by ring
  · have h0 := tendsto_inv_atTop_zero.const_mul (40 * X ^ 2)
    simpa [div_eq_mul_inv] using h0

/-- Helper: integrability of `(|y| + 2)^(1/100) / ((5/8)^2 + y^2)`. -/
private lemma rieszZeta_weight_integrable :
    Integrable (fun y : ℝ => (|y| + 2) ^ (1 / 100 : ℝ) / ((5 / 8 : ℝ) ^ 2 + y ^ 2)) := by
  have hdom : ∀ y : ℝ, (|y| + 2) ^ (1 / 100 : ℝ) / ((5 / 8 : ℝ) ^ 2 + y ^ 2) ≤
      16 * decayMajorant y := fun y => by
    have h1 : (|y| + 2) ^ (1 / 100 : ℝ) ≤ 2 * (1 + |y|) ^ (1 / 2 : ℝ) := by
      have ha : |y| + 2 ≤ 2 * (1 + |y|) := by linarith [abs_nonneg y]
      calc (|y| + 2) ^ (1 / 100 : ℝ) ≤ (2 * (1 + |y|)) ^ (1 / 100 : ℝ) :=
            Real.rpow_le_rpow (by positivity) ha (by norm_num)
        _ = (2 : ℝ) ^ (1 / 100 : ℝ) * (1 + |y|) ^ (1 / 100 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (1 + |y|) ^ (1 / 2 : ℝ) :=
            mul_le_mul (by calc (2 : ℝ) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2)
              (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by norm_num))
              (by positivity) (by norm_num)
    have h2 : (1 / 8 : ℝ) * (1 + |y|) ^ 2 ≤ (5 / 8 : ℝ) ^ 2 + y ^ 2 := by
      have : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith [sq_nonneg (|y| - 1), abs_nonneg y]
    have h3 : 16 * decayMajorant y = 2 * (1 + |y|) ^ (1 / 2 : ℝ) / ((1 / 8 : ℝ) * (1 + |y|) ^ 2) := by
      dsimp only [decayMajorant]
      have hp : 0 < 1 + |y| := by positivity
      symm
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_natCast (1 + |y|) 2, ← Real.rpow_neg hp.le]
      push_cast
      rw [show 2 * (1 + |y|) ^ (1 / 2 : ℝ) * ((1 / 8 : ℝ)⁻¹ * (1 + |y|) ^ (-(2 : ℝ))) =
          16 * ((1 + |y|) ^ (1 / 2 : ℝ) * (1 + |y|) ^ (-(2 : ℝ))) by norm_num; ring,
        ← Real.rpow_add hp]
      norm_num
    rw [h3]
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  refine (decayMajorant_integrable.const_mul 16).mono'
    (((continuous_abs.add continuous_const).rpow_const (fun _ => Or.inr (by norm_num))).div
      (continuous_const.add (continuous_pow 2))
      (fun y => ne_of_gt (show (0 : ℝ) < (5 / 8 : ℝ) ^ 2 + y ^ 2 by positivity))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hdom y

/-- Helper: vertical integrability of `g(s) = X^s ζ(s + iu) / (s (s + 1))` on `Re(s) = 2`. -/
private lemma rieszZeta_vertical2_integrable {X u : ℝ} (hX_pos : 0 < X) :
    Integrable (fun y : ℝ =>
      (X : ℂ) ^ (((2 : ℝ) : ℂ) + (y : ℂ) * I) *
        (riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I) /
          ((((2 : ℝ) : ℂ) + (y : ℂ) * I) * (((2 : ℝ) : ℂ) + (y : ℂ) * I + 1)))) := by
  let g : ℂ → ℂ := fun s => (X : ℂ) ^ s * (riemannZeta (s + (u : ℂ) * I) / (s * (s + 1)))
  have hcont : Continuous (fun y : ℝ => g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    set s₀ : ℂ := ((2 : ℝ) : ℂ) + (y : ℂ) * I
    have hne1 : s₀ + (u : ℂ) * I ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₀] at this
    have hne0 : s₀ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₀] at this
    have hne1' : s₀ + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₀] at this; norm_num at this
    have hdg : DifferentiableAt ℂ g s₀ := differentiableAt_rieszZeta hX_pos hne0 hne1' hne1
    have hmap : Continuous (fun t : ℝ => ((2 : ℝ) : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ContinuousAt.comp (g := g) (f := fun t : ℝ => ((2 : ℝ) : ℂ) + (t : ℂ) * I) hdg.continuousAt hmap.continuousAt
  refine ((rieszDenominator_verticalIntegrable (σ := 2) (by norm_num)).norm.const_mul (X ^ 2 * 3)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [g]
  rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
  have hre2 : (((2 : ℝ) : ℂ) + (y : ℂ) * I).re = 2 := by simp
  have hζ2 : ‖riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I)‖ ≤ 3 := by
    have h1 : ‖riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I)‖ ≤
        ∑' n : ℕ, ‖LSeries.term 1 (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I) n‖ := by
      rw [← LSeries_one_eq_riemannZeta (by simp)]
      exact norm_tsum_le_tsum_norm (LSeriesSummable_one_iff.mpr (by simp)).norm
    have h2 : ∑' n : ℕ, ‖LSeries.term 1 (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I) n‖ =
        ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_one,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        have : (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I).re = 2 := by simp
        rw [this, Real.rpow_two]
    have h3 : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 := by
      simpa [one_div] using hasSum_zeta_two.tsum_eq
    have hpi : Real.pi ^ 2 / 6 ≤ 3 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    linarith
  rw [hre2, Real.rpow_two]
  calc X ^ 2 * (‖riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I)‖ /
        ‖(((2 : ℝ) : ℂ) + (y : ℂ) * I) * (((2 : ℝ) : ℂ) + (y : ℂ) * I + 1)‖)
      ≤ X ^ 2 * (3 / ‖(((2 : ℝ) : ℂ) + (y : ℂ) * I) * (((2 : ℝ) : ℂ) + (y : ℂ) * I + 1)‖) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hζ2 (norm_nonneg _)) (sq_nonneg X)
    _ = X ^ 2 * 3 * ‖1 / ((((2 : ℝ) : ℂ) + (y : ℂ) * I) * (((2 : ℝ) : ℂ) + (y : ℂ) * I + 1))‖ := by
        rw [norm_div, norm_one]; ring

/-- **RH Contour-Shifted Riesz-Mellin Bound for `1` (`σ = 5/8`):**
Under `RiemannHypothesis`, `‖∑_{n ≤ X} (1 - n/X) n^{-iu}‖ ≤ C * (X / (1 + u^2) + X^{5/8} * (|u| + 2)^{1/100})`. -/
theorem rieszSum_one_shift_bound_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ℝ,
      ‖rieszSum (fun n : ℕ => (n : ℂ) ^ (-(u : ℂ) * I)) X‖ ≤
        C * (X / (1 + u ^ 2) + X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ)) := by
  obtain ⟨Cζ, hCζ, hζ58⟩ := rh_zeta_five_eighths_all hRH
  have hI_int := rieszZeta_weight_integrable
  set I₀ : ℝ := ∫ y : ℝ, (|y| + 2) ^ (1 / 100 : ℝ) / ((5 / 8 : ℝ) ^ 2 + y ^ 2)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ => by positivity
  refine ⟨1 + Cζ * (I₀ + 1), by positivity, fun X hX u => ?_⟩
  have hX_pos : 0 < X := by linarith
  let a : ℕ → ℂ := fun n => (n : ℂ) ^ (-(u : ℂ) * I)
  have ha_sum : LSeriesSummable a (2 : ℂ) := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) (by simp)
    have hre : (-(u : ℂ) * I).re = 0 := by simp
    simp only [a, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hre, Real.rpow_zero, le_refl]
  have hL_eq : ∀ s : ℂ, 1 < s.re → LSeries a s = riemannZeta (s + (u : ℂ) * I) := fun s hs => by
    have hre_sh : 1 < (s + (u : ℂ) * I).re := by simp [hs]
    rw [← LSeries_one_eq_riemannZeta hre_sh]
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, a]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
        show -(u : ℂ) * I = -((u : ℂ) * I) by ring, Complex.cpow_neg]
      ring
  have hm := rieszSum_mellinInv (σ := 2) (x := X) (by norm_num) hX_pos a ha_sum
  rw [← hm, mellinInv_inv_eq hX_pos]
  let g : ℂ → ℂ := fun s => (X : ℂ) ^ s * (riemannZeta (s + (u : ℂ) * I) / (s * (s + 1)))
  have hrew_int : ∫ y : ℝ, (X : ℂ) ^ (((2 : ℝ) : ℂ) + (y : ℂ) * I) *
        (LSeries a (((2 : ℝ) : ℂ) + (y : ℂ) * I) / ((((2 : ℝ) : ℂ) + (y : ℂ) * I) * (((2 : ℝ) : ℂ) + (y : ℂ) * I + 1))) =
      ∫ y : ℝ, g (((2 : ℝ) : ℂ) + (y : ℂ) * I) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by
      dsimp only [g]; rw [hL_eq _ (by simp)])
  rw [hrew_int]
  let p : ℂ := 1 - (u : ℂ) * I
  let A : ℂ := (X : ℂ) ^ p / (p * (p + 1))
  have hp_re : 5 / 8 < p.re ∧ p.re < 2 := by simp [p]; norm_num
  have hhol_rem : ∀ R : ℝ, |p.im| + 1 ≤ R →
      ∃ h : ℂ → ℂ,
        HolomorphicOn h (Rectangle (((5 / 8 : ℝ) : ℂ) - (R : ℂ) * I) (((2 : ℝ) : ℂ) + (R : ℂ) * I)) ∧
        Set.EqOn (g - fun s => A / (s - p)) h
          (Rectangle (((5 / 8 : ℝ) : ℂ) - (R : ℂ) * I) (((2 : ℝ) : ℂ) + (R : ℂ) * I) \ {p}) :=
    fun R _ => by
      simpa only [Complex.ofReal_ofNat] using rieszZeta_hol_rem (u := u) hX_pos R
  have hint2 : Integrable (fun y : ℝ => g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) :=
    rieszZeta_vertical2_integrable hX_pos
  have h58_pt : ∀ y : ℝ, ‖g (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      Cζ * X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ) *
        ((|y| + 2) ^ (1 / 100 : ℝ) / ((5 / 8 : ℝ) ^ 2 + y ^ 2)) := fun y => by
    dsimp only [g]
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre : (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I).re = 5 / 8 := by simp
    rw [hre, show ((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I = ((5 / 8 : ℝ) : ℂ) + ((y + u : ℝ) : ℂ) * I by push_cast; ring]
    have hζ := hζ58 (y + u)
    have hsubm : (|y + u| + 2) ^ (1 / 100 : ℝ) ≤ (|u| + 2) ^ (1 / 100 : ℝ) * (|y| + 2) ^ (1 / 100 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [abs_add_le y u, abs_nonneg y, abs_nonneg u]) (by norm_num)
    have hden := norm_s_mul_s_add_one_ge (σ := 5 / 8) (y := y) (by norm_num)
    calc X ^ (5 / 8 : ℝ) * (‖riemannZeta (((5 / 8 : ℝ) : ℂ) + ((y + u : ℝ) : ℂ) * I)‖ / _)
        ≤ X ^ (5 / 8 : ℝ) * ((Cζ * ((|u| + 2) ^ (1 / 100 : ℝ) * (|y| + 2) ^ (1 / 100 : ℝ))) / ((5 / 8 : ℝ) ^ 2 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (hζ.trans (mul_le_mul_of_nonneg_left hsubm hCζ.le))
            (by positivity) hden) (by positivity)
      _ = Cζ * X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ) *
            ((|y| + 2) ^ (1 / 100 : ℝ) / ((5 / 8 : ℝ) ^ 2 + y ^ 2)) := by ring
  have hint58 : Integrable (fun y : ℝ => g (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hcont : Continuous (fun y : ℝ => g (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      set s₀ : ℂ := ((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I
      have hne1 : s₀ + (u : ℂ) * I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp [s₀] at this; norm_num at this
      have hne0 : s₀ ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [s₀] at this
      have hne1' : s₀ + 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [s₀] at this; norm_num at this
      have hdg : DifferentiableAt ℂ g s₀ := differentiableAt_rieszZeta hX_pos hne0 hne1' hne1
      have hmap : Continuous (fun t : ℝ => ((5 / 8 : ℝ) : ℂ) + (t : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ContinuousAt.comp (g := g) (f := fun t : ℝ => ((5 / 8 : ℝ) : ℂ) + (t : ℂ) * I) hdg.continuousAt hmap.continuousAt
    exact (hI_int.const_mul _).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall h58_pt)
  have htop : Filter.Tendsto (fun R : ℝ => HIntegral g (5 / 8) 2 R) Filter.atTop (𝓝 0) := by
    simpa only [one_mul] using rieszZeta_HIntegral_tendsto_zero (u := u) hX (Or.inl rfl)
  have hbot : Filter.Tendsto (fun R : ℝ => HIntegral g (5 / 8) 2 (-R)) Filter.atTop (𝓝 0) := by
    simpa only [neg_one_mul] using rieszZeta_HIntegral_tendsto_zero (u := u) hX (Or.inr rfl)
  have hshift := vertical_integral_shift_simple_pole (g := g) (σ₀ := 5 / 8) (σ₁ := 2) (p := p) (A := A)
    hp_re.1 hp_re.2 hhol_rem hint58 hint2 htop hbot
  rw [hshift]
  have hA_norm : ‖A‖ ≤ X / (1 + u ^ 2) := by
    dsimp only [A]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hpre : p.re = 1 := by simp [p]
    have hden : 1 + u ^ 2 ≤ ‖p * (p + 1)‖ := by
      have hp_eq : p = ((1 : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * I := by simp [p]; ring
      rw [hp_eq]
      simpa [neg_sq] using norm_s_mul_s_add_one_ge (σ := 1) (y := -u) zero_lt_one
    rw [hpre, Real.rpow_one]
    exact div_le_div_of_nonneg_left hX_pos.le (by positivity) hden
  have h58_int : ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, g (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      Cζ * I₀ * X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ) := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hinv_le1 : 1 / (2 * Real.pi) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
    have hint_le : ‖∫ y : ℝ, g (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        Cζ * X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ) * I₀ := by
      calc ‖∫ y : ℝ, g (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I)‖
          ≤ ∫ y : ℝ, ‖g (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, Cζ * X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ) *
              ((|y| + 2) ^ (1 / 100 : ℝ) / ((5 / 8 : ℝ) ^ 2 + y ^ 2)) :=
            integral_mono hint58.norm (hI_int.const_mul _) h58_pt
        _ = Cζ * X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ) * I₀ := integral_const_mul _ _
    calc 1 / (2 * Real.pi) * ‖∫ y : ℝ, g (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ 1 * (Cζ * X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ) * I₀) :=
          mul_le_mul hinv_le1 hint_le (norm_nonneg _) zero_le_one
      _ = Cζ * I₀ * X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ) := by ring
  calc ‖A + (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, g (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I)‖
      ≤ ‖A‖ + ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, g (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I)‖ := norm_add_le _ _
    _ ≤ X / (1 + u ^ 2) + Cζ * I₀ * X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ) := by linarith
    _ ≤ (1 + Cζ * (I₀ + 1)) * (X / (1 + u ^ 2) + X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ)) := by
        have h1 : 0 ≤ X / (1 + u ^ 2) := by positivity
        have h2 : 0 ≤ X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ) := by positivity
        have hp1 : 0 ≤ (Cζ * (I₀ + 1)) * (X / (1 + u ^ 2)) := mul_nonneg (by positivity) h1
        have hp2 : 0 ≤ (1 + Cζ) * (X ^ (5 / 8 : ℝ) * (|u| + 2) ^ (1 / 100 : ℝ)) := mul_nonneg (by positivity) h2
        linarith

/-- Non-vacuity witness for `T3D_MR_LargeValuesPart3a`. -/
example : ∑ t ∈ ({0, 1, 2} : Finset ℝ), (1 : ℝ) / (1 + (t - 0) ^ 2) ≤ 10 :=
  sum_inv_one_add_sq_well_spaced {0, 1, 2} 0 (by
    intro t₁ ht₁ t₂ ht₂ hne
    simp at ht₁ ht₂
    rcases ht₁ with rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | norm_num)

end HardGapBarrier1.ShellLowerBound
