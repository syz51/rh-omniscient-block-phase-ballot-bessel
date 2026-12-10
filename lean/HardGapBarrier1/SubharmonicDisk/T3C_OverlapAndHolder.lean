/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.SubharmonicDisk.T3C_DiskMeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Track 3C — 2D Disk Overlap & Bounded-`p` Hölder on Disk Unions (`T3C_OverlapAndHolder`)

100% pure-Mathlib proofs of the 2D geometric overlap and bounded-`p` Hölder bounds on
`Δ_M`-separated subsets `B ⊂ [T₀, 2 T₀]`:
1. `separated_finset_card_le` & `disk_overlap_card_le`: every `z : ℂ` lies in at most
   `⌊α / Δ_M⌋₊ + 1 ≤ max 1 (2 * α / Δ_M)` disks `D(1/2 + α + i t, α / 2)` (`t ∈ B`).
2. `disks_pairwiseDisjoint_of_le` & `volume_real_diskUnion_le`: for `α ≤ Δ_M`, the disks are
   pairwise disjoint and their union `U_α` has 2D Lebesgue area `≤ (π α² / 4) * (T₀ / Δ_M + 1)`.
3. `disk_sum_bound_overlap` (general `[T₀ - α/2, 2 T₀ + α/2]`) and
   `disk_sum_bound_interior_I_neg` (interior `[T₀, 2 T₀]` in terms of `I_neg 1`):
   the 2D disk-sum overlap bound for `(1 / T₀) ∑_{t ∈ B} |ζ(1/2 + α + i t)|⁻²`.
4. `disk_union_holder_bound` (general `[T₀ - α/2, 2 T₀ + α/2]`) and
   `disk_union_holder_bound_interior_I_neg` (interior `[T₀, 2 T₀]` in terms of `I_neg p`):
   the disjoint 2D disk-union Hölder bound for any `p ∈ [1, 2]`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Metric Real Set

namespace HardGapBarrier1.SubharmonicDisk

noncomputable section

/-! ## 1. Disk Geometry, Separation Counting & Overlap Multiplicity -/

/-- Open subharmonic disk `D(1/2 + α + i t, α / 2)` in `ℂ`. -/
def diskAt (α t : ℝ) : Set ℂ :=
  ball (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) (α / 2)

/-- Union `U_α = ⋃_{t ∈ B} D(1/2 + α + i t, α / 2)` of subharmonic disks over `B : Finset ℝ`. -/
def diskUnion (B : Finset ℝ) (α : ℝ) : Set ℂ :=
  ⋃ t ∈ B, diskAt α t

/-- Closed axis-aligned rectangle `[a, b] × [c, d]` in `ℂ`. -/
def rectC (a b c d : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d}

/-- Elementary gap-counting bound: any nonempty `Δ`-separated `Finset ℝ` satisfies
`((S.card - 1 : ℕ) : ℝ) * Δ ≤ S.max' hS - S.min' hS`. -/
lemma separated_finset_span_ge {S : Finset ℝ} {Δ : ℝ} (_hΔ : 0 < Δ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Δ ≤ |x - y|) (hS : S.Nonempty) :
    ((S.card - 1 : ℕ) : ℝ) * Δ ≤ S.max' hS - S.min' hS := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h1 : n ≤ 1
    · have h0 : n - 1 = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul]
      exact sub_nonneg.mpr (S.min'_le _ (S.max'_mem hS))
    · set m : ℝ := S.min' hS
      have hm_mem : m ∈ S := S.min'_mem hS
      set S' : Finset ℝ := S.erase m
      have hcard' : S'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hm_mem, hn]
      have hS' : S'.Nonempty := Finset.card_pos.mp (by omega)
      have hsep' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → Δ ≤ |x - y| :=
        fun x hx y hy hxy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have hih := ih (n - 1) (by omega) hsep' hS' hcard'
      set m' : ℝ := S'.min' hS'
      have hm'_mem' : m' ∈ S' := S'.min'_mem hS'
      have hm'_mem : m' ∈ S := Finset.mem_of_mem_erase hm'_mem'
      have hm'_ne : m' ≠ m := (Finset.mem_erase.mp hm'_mem').1
      have hm_lt : m < m' := lt_of_le_of_ne (S.min'_le m' hm'_mem) hm'_ne.symm
      have hgap : Δ ≤ m' - m := by
        have h := hsep m' hm'_mem m hm_mem hm'_ne
        rwa [abs_of_pos (sub_pos.mpr hm_lt)] at h
      have hmax_le : S'.max' hS' ≤ S.max' hS :=
        S.le_max' _ (Finset.mem_of_mem_erase (S'.max'_mem hS'))
      have hnat : ((n - 1 : ℕ) : ℝ) = ((n - 1 - 1 : ℕ) : ℝ) + 1 := by
        have h : n - 1 = (n - 1 - 1) + 1 := by omega
        exact_mod_cast h
      rw [hnat, add_mul, one_mul]
      linarith

/-- Any `Δ`-separated `Finset ℝ` contained in `[a, b]` (`a ≤ b`) has cardinality
`(S.card : ℝ) ≤ (b - a) / Δ + 1`. -/
theorem separated_finset_card_le {S : Finset ℝ} {a b Δ : ℝ} (hab : a ≤ b) (hΔ : 0 < Δ)
    (hsub : ∀ x ∈ S, a ≤ x ∧ x ≤ b)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Δ ≤ |x - y|) :
    (S.card : ℝ) ≤ (b - a) / Δ + 1 := by
  by_cases hS : S.Nonempty
  · have hspan := separated_finset_span_ge hΔ hsep hS
    have hmin : a ≤ S.min' hS := (hsub _ (S.min'_mem hS)).1
    have hmax : S.max' hS ≤ b := (hsub _ (S.max'_mem hS)).2
    have hcard_ge : 1 ≤ S.card := Finset.card_pos.mpr hS
    have hcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := Nat.cast_sub hcard_ge
    rw [hcast] at hspan
    have h1 : ((S.card : ℝ) - 1) * Δ ≤ b - a := by linarith
    have h2 : (S.card : ℝ) - 1 ≤ (b - a) / Δ := (le_div_iff₀ hΔ).mpr h1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (b - a) / Δ := div_nonneg (by linarith) hΔ.le
    linarith

/-- If `z ∈ diskAt α t`, then `|z.re - (1 / 2 + α)| < α / 2` and `|z.im - t| < α / 2`. -/
lemma abs_re_im_lt_of_mem_diskAt {α t : ℝ} {z : ℂ} (hz : z ∈ diskAt α t) :
    |z.re - (1 / 2 + α)| < α / 2 ∧ |z.im - t| < α / 2 := by
  have hd : ‖z - (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ < α / 2 := by
    simpa [diskAt, Metric.mem_ball, dist_eq_norm] using hz
  have hre := Complex.abs_re_le_norm (z - (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  have him := Complex.abs_im_le_norm (z - (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
    Complex.add_im, Complex.mul_im, zero_add] at hre him
  exact ⟨lt_of_le_of_lt hre hd, lt_of_le_of_lt him hd⟩

/-- **Pointwise Disk-Overlap Multiplicity Bound:**
For any `Δ_M`-separated `B : Finset ℝ` (`0 < Δ_M`), `0 < α`, and `z : ℂ`, the set of centers
`t ∈ B` whose disk `D(1/2 + α + i t, α / 2)` contains `z` has cardinality at most
`⌊α / Δ_M⌋₊ + 1 ≤ max 1 (2 * α / Δ_M)`. -/
theorem disk_overlap_card_le {B : Finset ℝ} {α Δ_M : ℝ} (hα : 0 < α) (hΔ : 0 < Δ_M)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) (z : ℂ) :
    (B.filter (fun t => z ∈ diskAt α t)).card ≤ ⌊α / Δ_M⌋₊ + 1 ∧
    ((B.filter (fun t => z ∈ diskAt α t)).card : ℝ) ≤ max 1 (2 * α / Δ_M) := by
  classical
  set S : Finset ℝ := B.filter (fun t => z ∈ diskAt α t)
  have hS_lt : ∀ t ∈ S, z.im - α / 2 < t ∧ t < z.im + α / 2 := by
    intro t ht
    have habs := abs_lt.mp (abs_re_im_lt_of_mem_diskAt (Finset.mem_filter.mp ht).2).2
    exact ⟨by linarith, by linarith⟩
  have hcard_floor : S.card ≤ ⌊α / Δ_M⌋₊ + 1 := by
    by_cases hS : S.Nonempty
    · have hsepS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Δ_M ≤ |x - y| :=
        fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
      have hspan := separated_finset_span_ge hΔ hsepS hS
      have hmin := (hS_lt _ (S.min'_mem hS)).1
      have hmax := (hS_lt _ (S.max'_mem hS)).2
      have hlt : ((S.card - 1 : ℕ) : ℝ) * Δ_M < α := by linarith
      have hdiv : ((S.card - 1 : ℕ) : ℝ) < α / Δ_M := (lt_div_iff₀ hΔ).mpr hlt
      have hle_fl : S.card - 1 ≤ ⌊α / Δ_M⌋₊ := Nat.le_floor hdiv.le
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      omega
  refine ⟨hcard_floor, ?_⟩
  have hreal : (S.card : ℝ) ≤ (⌊α / Δ_M⌋₊ : ℝ) + 1 := by exact_mod_cast hcard_floor
  by_cases hlt : α < Δ_M
  · have hq : α / Δ_M < 1 := (div_lt_one hΔ).mpr hlt
    have hfl0 : ⌊α / Δ_M⌋₊ = 0 := Nat.floor_eq_zero.mpr hq
    rw [hfl0, Nat.cast_zero, zero_add] at hreal
    exact hreal.trans (le_max_left _ _)
  · have hge1 : 1 ≤ α / Δ_M := (one_le_div hΔ).mpr (not_lt.mp hlt)
    have hfl_le : (⌊α / Δ_M⌋₊ : ℝ) ≤ α / Δ_M := Nat.floor_le (by positivity)
    have h2 : (⌊α / Δ_M⌋₊ : ℝ) + 1 ≤ 2 * α / Δ_M := by
      have : 2 * α / Δ_M = α / Δ_M + α / Δ_M := by ring
      linarith
    exact (hreal.trans h2).trans (le_max_right _ _)

/-- For `α ≤ Δ_M`, the disks `D(1/2 + α + i t, α / 2)` (`t ∈ B`) are pairwise disjoint. -/
theorem disks_pairwiseDisjoint_of_le {B : Finset ℝ} {α Δ_M : ℝ} (hα_le : α ≤ Δ_M)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) :
    Set.PairwiseDisjoint (B : Set ℝ) (diskAt α) := by
  intro t₁ ht₁ t₂ ht₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  have hi₁ := (abs_re_im_lt_of_mem_diskAt hz₁).2
  have hi₂ := (abs_re_im_lt_of_mem_diskAt hz₂).2
  have htri : |t₁ - t₂| < α := by
    rw [show t₁ - t₂ = (z.im - t₂) - (z.im - t₁) by ring]
    exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
  linarith [hsep t₁ ht₁ t₂ ht₂ hne]

/-- Exact 2D Lebesgue area of the disjoint disk union `U_α` when `α ≤ Δ_M`, and upper bound
`volume.real U_α ≤ (π α² / 4) * (T₀ / Δ_M + 1)` for `B ⊆ [T₀, 2 T₀]`. -/
theorem volume_real_diskUnion_eq_and_le {B : Finset ℝ} {T₀ α Δ_M : ℝ}
    (hT₀ : 0 ≤ T₀) (hα : 0 < α) (hΔ : 0 < Δ_M) (hα_le : α ≤ Δ_M)
    (hB : ∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) :
    volume.real (diskUnion B α) = (B.card : ℝ) * (Real.pi * (α / 2) ^ 2) ∧
    volume.real (diskUnion B α) ≤ (Real.pi * α ^ 2 / 4) * (T₀ / Δ_M + 1) := by
  have hdisj := disks_pairwiseDisjoint_of_le hα_le hsep
  have hvol : volume (diskUnion B α) = ∑ t ∈ B, volume (diskAt α t) := by
    unfold diskUnion
    exact MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
  have hball_vol : ∀ t : ℝ, volume (diskAt α t) = ENNReal.ofReal (Real.pi * (α / 2) ^ 2) := fun t => by
    unfold diskAt
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity : 0 ≤ α / 2),
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hreal_eq : volume.real (diskUnion B α) = (B.card : ℝ) * (Real.pi * (α / 2) ^ 2) := by
    rw [Measure.real, hvol]
    simp_rw [hball_vol]
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)]
  refine ⟨hreal_eq, ?_⟩
  have hcard := separated_finset_card_le (a := T₀) (b := 2 * T₀) (by linarith) hΔ hB hsep
  have hdiff : 2 * T₀ - T₀ = T₀ := by ring
  rw [hdiff] at hcard
  have harea_eq : Real.pi * (α / 2) ^ 2 = Real.pi * α ^ 2 / 4 := by ring
  rw [hreal_eq, harea_eq, mul_comm]
  exact mul_le_mul_of_nonneg_left hcard (by positivity)

/-! ## 2. Rectangle Fubini on `ℂ` and Integrability on Rectangles -/

/-- Each disk `D(1/2 + α + i t, α / 2)` is contained in `rectC (1/2 + α/2) (1/2 + 3*α/2) u₁ u₂`
whenever `u₁ ≤ t - α/2` and `t + α/2 ≤ u₂`. -/
lemma diskAt_subset_rectC {α t u₁ u₂ : ℝ} (h1 : u₁ ≤ t - α / 2) (h2 : t + α / 2 ≤ u₂) :
    diskAt α t ⊆ rectC (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) u₁ u₂ := by
  intro z hz
  have hre' := abs_lt.mp (abs_re_im_lt_of_mem_diskAt hz).1
  have him' := abs_lt.mp (abs_re_im_lt_of_mem_diskAt hz).2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Compactness of `rectC a b c d` in `ℂ`. -/
lemma isCompact_rectC (a b c d : ℝ) : IsCompact (rectC a b c d) := by
  have heq : rectC a b c d = Complex.equivRealProdCLM.symm '' (Set.Icc a b ×ˢ Set.Icc c d) := by
    ext z
    constructor
    · intro hz
      refine ⟨(z.re, z.im), ⟨hz.1, hz.2⟩, ?_⟩
      apply Complex.ext <;> simp
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨by simpa using hx, by simpa using hy⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

/-- Fubini identity on a closed rectangle in `ℂ`:
`∫ z in rectC a b c d, h z = ∫ x in a..b, ∫ y in c..d, h ((x : ℂ) + (y : ℂ) * Complex.I)`. -/
theorem setIntegral_rectC_eq_iterated {h : ℂ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hh : ContinuousOn h (rectC a b c d)) :
    ∫ z in rectC a b c d, h z =
      ∫ x in a..b, ∫ y in c..d, h ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' rectC a b c d =
      Set.Icc a b ×ˢ Set.Icc c d := by
    ext ⟨x, y⟩
    simp [rectC]; tauto
  have hmap : ∫ z in rectC a b c d, h z =
      ∫ p in Set.Icc a b ×ˢ Set.Icc c d, h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have h1 := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding
      h (rectC a b c d)
    rw [hpre] at h1
    rw [← h1]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ => ?_
    congr 1
    apply Complex.ext <;> simp
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc a b ×ˢ Set.Icc c d) := by
    refine hh.comp ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn ?_
    intro p hp
    exact ⟨by simpa using hp.1, by simpa using hp.2⟩
  have hf_int : IntegrableOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc a b ×ˢ Set.Icc c d) :=
    hf_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [hmap, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hf_int]
  simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
  rw [← intervalIntegral.integral_of_le hab]

/-- Shifted rectangle Fubini identity for `rectC (1/2 + α/2) (1/2 + 3*α/2) u₁ u₂`. -/
lemma setIntegral_rectC_half_shift {h : ℂ → ℝ} {α u₁ u₂ : ℝ} (hα : 0 < α) (hu : u₁ ≤ u₂)
    (hh : ContinuousOn h (rectC (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) u₁ u₂)) :
    ∫ z in rectC (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) u₁ u₂, h z =
      ∫ σ in (α / 2)..(3 * α / 2),
        ∫ u in u₁..u₂, h (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
  rw [setIntegral_rectC_eq_iterated (by linarith) hu hh]
  have hcomp := intervalIntegral.integral_comp_add_left
    (f := fun x : ℝ => ∫ u in u₁..u₂, h ((x : ℂ) + (u : ℂ) * Complex.I))
    (a := α / 2) (b := 3 * α / 2) (1 / 2 : ℝ)
  simpa using hcomp.symm

/-- Continuity of `z ↦ ‖ζ z‖ ^ (-(2 * p))` on any rectangle inside `{Re z > 1/2 ∧ Im z > 0}`
under `RiemannHypothesis`. -/
lemma continuousOn_zeta_inv_rpow_rectC (hRH : RiemannHypothesis) {a b u₁ u₂ p : ℝ}
    (ha : 1 / 2 < a) (hu₁ : 0 < u₁) :
    ContinuousOn (fun z : ℂ => ‖riemannZeta z‖ ^ (-(2 * p))) (rectC a b u₁ u₂) := by
  intro z hz
  have hre : 1 / 2 < z.re := lt_of_lt_of_le ha hz.1.1
  have him : 0 < z.im := lt_of_lt_of_le hu₁ hz.2.1
  have hne1 : z ≠ 1 := fun h => by rw [h] at him; simp at him
  have hζ_ne : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_re_gt_half hRH hre hne1
  have hcont_ζ : ContinuousAt riemannZeta z := (differentiableAt_riemannZeta hne1).continuousAt
  exact ((hcont_ζ.norm).rpow_const (Or.inl (norm_ne_zero_iff.mpr hζ_ne))).continuousWithinAt

/-! ## 3. 2D Disk-Sum Overlap Bounds -/

/-- **General Rectangle 2D Disk-Sum Overlap Bound:**
For any `Δ_M`-separated `B : Finset ℝ` whose disks `D(1/2 + α + i t, α / 2)` lie inside
`[1/2 + α/2, 1/2 + 3α/2] × [u₁, u₂]` (`0 < u₁ ≤ u₂`, `∀ t ∈ B, 2 ≤ t`),
`(1 / T₀) ∑_{t ∈ B} |ζ(1/2 + α + i t)|⁻² ≤ (4 / (π α²)) max(1, 2α / Δ_M) ∫_{α/2}^{3α/2} ((1 / T₀) ∫_{u₁}^{u₂} |ζ(1/2 + σ + i u)|⁻² du) dσ`. -/
theorem disk_sum_bound_rect (hRH : RiemannHypothesis) {B : Finset ℝ} {T₀ Δ_M α u₁ u₂ : ℝ}
    (hT₀ : 0 < T₀) (hΔ : 0 < Δ_M) (hα : 0 < α) (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂)
    (hB_ge2 : ∀ t ∈ B, 2 ≤ t)
    (hB_in : ∀ t ∈ B, u₁ ≤ t - α / 2 ∧ t + α / 2 ≤ u₂)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) :
    (1 / T₀) * (∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
      (4 / (Real.pi * α ^ 2)) * max 1 (2 * α / Δ_M) *
        ∫ σ in (α / 2)..(3 * α / 2),
          ((1 / T₀) * ∫ u in u₁..u₂,
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) := by
  classical
  set R : Set ℂ := rectC (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) u₁ u₂
  set f : ℂ → ℝ := fun z => ‖riemannZeta z‖ ^ (-2 : ℝ)
  have hf_cont : ContinuousOn f R := by
    have h := continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + α / 2) (b := 1 / 2 + 3 * α / 2)
      (u₁ := u₁) (u₂ := u₂) (p := 1) (by linarith) hu₁
    simpa only [f, mul_one] using h
  have hf_int : IntegrableOn f R := hf_cont.integrableOn_compact (isCompact_rectC _ _ _ _)
  have hf_nn : ∀ z : ℂ, 0 ≤ f z := fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hsum_disk : ∑ t ∈ B, f (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≤
      (4 / (Real.pi * α ^ 2)) * ∑ t ∈ B, ∫ z in diskAt α t, f z := by
    have hfac : 1 / (Real.pi * (α / 2) ^ 2) = 4 / (Real.pi * α ^ 2) := by
      field_simp [Real.pi_pos.ne', hα.ne']; ring
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← hfac]
    exact zeta_inv_sq_le_disk_avg hRH hα (hB_ge2 t ht)
  have hsum_ind : ∑ t ∈ B, ∫ z in diskAt α t, f z =
      ∫ z in R, ∑ t ∈ B, Set.indicator (diskAt α t) f z := by
    have hterm : ∀ t ∈ B, ∫ z in diskAt α t, f z =
        ∫ z in R, Set.indicator (diskAt α t) f z := by
      intro t ht
      have hsub : diskAt α t ⊆ R := diskAt_subset_rectC (hB_in t ht).1 (hB_in t ht).2
      rw [MeasureTheory.setIntegral_indicator (show MeasurableSet (diskAt α t) from measurableSet_ball),
          Set.inter_eq_right.mpr hsub]
    rw [Finset.sum_congr rfl hterm]
    rw [← MeasureTheory.integral_finsetSum]
    intro t _
    exact hf_int.indicator (show MeasurableSet (diskAt α t) from measurableSet_ball)
  have hpt_le : ∀ z ∈ R,
      (∑ t ∈ B, Set.indicator (diskAt α t) f z) ≤ max 1 (2 * α / Δ_M) * f z := by
    intro z _
    have hfilt : ∑ t ∈ B, Set.indicator (diskAt α t) f z =
        ((B.filter (fun t => z ∈ diskAt α t)).card : ℝ) * f z := by
      simp_rw [Set.indicator_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hfilt]
    exact mul_le_mul_of_nonneg_right (disk_overlap_card_le hα hΔ hsep z).2 (hf_nn z)
  have hint_lhs : IntegrableOn (fun z => ∑ t ∈ B, Set.indicator (diskAt α t) f z) R :=
    MeasureTheory.integrable_finsetSum B fun t _ =>
      hf_int.indicator (show MeasurableSet (diskAt α t) from measurableSet_ball)
  have hoverlap : ∑ t ∈ B, ∫ z in diskAt α t, f z ≤ max 1 (2 * α / Δ_M) * ∫ z in R, f z := by
    rw [hsum_ind, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_mono_on hint_lhs (hf_int.const_mul _)
      (isCompact_rectC _ _ _ _).measurableSet hpt_le
  have hfub : ∫ z in R, f z =
      ∫ σ in (α / 2)..(3 * α / 2), ∫ u in u₁..u₂,
        f (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
    setIntegral_rectC_half_shift hα hu hf_cont
  have hpull : (1 / T₀) * ∫ σ in (α / 2)..(3 * α / 2), ∫ u in u₁..u₂,
        f (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
      ∫ σ in (α / 2)..(3 * α / 2), ((1 / T₀) * ∫ u in u₁..u₂,
        f (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)) :=
    (intervalIntegral.integral_const_mul _ _).symm
  have hcomb : ∑ t ∈ B, f (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≤
      (4 / (Real.pi * α ^ 2)) * max 1 (2 * α / Δ_M) * ∫ z in R, f z := by
    calc ∑ t ∈ B, f (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        ≤ (4 / (Real.pi * α ^ 2)) * ∑ t ∈ B, ∫ z in diskAt α t, f z := hsum_disk
      _ ≤ (4 / (Real.pi * α ^ 2)) * (max 1 (2 * α / Δ_M) * ∫ z in R, f z) :=
          mul_le_mul_of_nonneg_left hoverlap (by positivity)
      _ = (4 / (Real.pi * α ^ 2)) * max 1 (2 * α / Δ_M) * ∫ z in R, f z := by ring
  calc (1 / T₀) * ∑ t ∈ B, f (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      ≤ (1 / T₀) * ((4 / (Real.pi * α ^ 2)) * max 1 (2 * α / Δ_M) * ∫ z in R, f z) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (4 / (Real.pi * α ^ 2)) * max 1 (2 * α / Δ_M) * ((1 / T₀) * ∫ z in R, f z) := by ring
    _ = (4 / (Real.pi * α ^ 2)) * max 1 (2 * α / Δ_M) *
          ∫ σ in (α / 2)..(3 * α / 2), ((1 / T₀) * ∫ u in u₁..u₂,
            f (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by rw [hfub, hpull]

/-- **2D Disk-Sum Overlap Bound on `[T₀, 2 T₀]` (Theorem 4.1 Overlap Inequality):**
For any `Δ_M`-separated `B ⊆ [T₀, 2 T₀]` (`2 ≤ T₀`, `0 < Δ_M`, `0 < α ≤ 1`),
`(1 / T₀) ∑_{t ∈ B} |ζ(1/2 + α + i t)|⁻² ≤ (4 / (π α²)) max(1, 2α / Δ_M) ∫_{α/2}^{3α/2} ((1 / T₀) ∫_{T₀ - α/2}^{2 T₀ + α/2} |ζ(1/2 + σ + i u)|⁻² du) dσ`. -/
theorem disk_sum_bound_overlap (hRH : RiemannHypothesis) {B : Finset ℝ} {T₀ Δ_M α : ℝ}
    (hT₀ : 2 ≤ T₀) (hΔ : 0 < Δ_M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hB : ∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) :
    (1 / T₀) * (∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
      (4 / (Real.pi * α ^ 2)) * max 1 (2 * α / Δ_M) *
        ∫ σ in (α / 2)..(3 * α / 2),
          ((1 / T₀) * ∫ u in (T₀ - α / 2)..(2 * T₀ + α / 2),
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) :=
  disk_sum_bound_rect hRH (by linarith) hΔ hα (by linarith) (by linarith)
    (fun t ht => by linarith [(hB t ht).1])
    (fun t ht => ⟨by linarith [(hB t ht).1], by linarith [(hB t ht).2]⟩) hsep

/-- **Interior 2D Disk-Sum Overlap Bound directly in terms of `I_neg 1`:**
When `B ⊆ [T₀ + α/2, 2 T₀ - α/2]`, every disk stays inside `[T₀, 2 T₀]` and the RHS is
literally `∫_{α/2}^{3α/2} I_neg 1 σ T₀ dσ`. -/
theorem disk_sum_bound_interior_I_neg (hRH : RiemannHypothesis) {B : Finset ℝ} {T₀ Δ_M α : ℝ}
    (hT₀ : 2 ≤ T₀) (hΔ : 0 < Δ_M) (hα : 0 < α)
    (hB : ∀ t ∈ B, T₀ + α / 2 ≤ t ∧ t ≤ 2 * T₀ - α / 2)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) :
    (1 / T₀) * (∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
      (4 / (Real.pi * α ^ 2)) * max 1 (2 * α / Δ_M) *
        ∫ σ in (α / 2)..(3 * α / 2), I_neg 1 σ T₀ := by
  have h := disk_sum_bound_rect hRH (T₀ := T₀) (u₁ := T₀) (u₂ := 2 * T₀) (by linarith) hΔ hα
    (by linarith) (by linarith) (fun t ht => by linarith [(hB t ht).1])
    (fun t ht => ⟨by linarith [(hB t ht).1], by linarith [(hB t ht).2]⟩) hsep
  simpa only [I_neg, mul_one] using h

/-! ## 4. Disjoint 2D Disk-Union Bounded-`p` Hölder Bounds (`α ≤ Δ_M`, `1 ≤ p ≤ 2`) -/

/-- **General Rectangle Disjoint 2D Disk-Union Hölder Bound (`α ≤ Δ_M`, `1 ≤ p`):**
When `α ≤ Δ_M`, the disks `D(1/2 + α + i t, α / 2)` (`t ∈ B`) are pairwise disjoint and applying
Hölder on `U_α = diskUnion B α` yields
`(1 / T₀) ∑_{t ∈ B} |ζ(1/2 + α + i t)|⁻² ≤ (4 / (π α²)) * (volume.real U_α / T₀)^{1 - 1/p} * (∫_{α/2}^{3α/2} ((1 / T₀) ∫_{u₁}^{u₂} |ζ(1/2 + σ + i u)|⁻²ᵖ du) dσ)^{1/p}`. -/
theorem disk_union_holder_bound_rect (hRH : RiemannHypothesis) {B : Finset ℝ} {T₀ Δ_M α u₁ u₂ p : ℝ}
    (hT₀ : 0 < T₀) (_hΔ : 0 < Δ_M) (hα : 0 < α) (hα_le : α ≤ Δ_M)
    (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂) (hp1 : 1 ≤ p)
    (hB_ge2 : ∀ t ∈ B, 2 ≤ t)
    (hB_in : ∀ t ∈ B, u₁ ≤ t - α / 2 ∧ t + α / 2 ≤ u₂)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) :
    (1 / T₀) * (∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
      (4 / (Real.pi * α ^ 2)) * (volume.real (diskUnion B α) / T₀) ^ (1 - 1 / p) *
        (∫ σ in (α / 2)..(3 * α / 2),
          ((1 / T₀) * ∫ u in u₁..u₂,
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)))) ^ (1 / p) := by
  classical
  set R : Set ℂ := rectC (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) u₁ u₂
  set U : Set ℂ := diskUnion B α
  set f : ℂ → ℝ := fun z => ‖riemannZeta z‖ ^ (-2 : ℝ)
  set fp : ℂ → ℝ := fun z => ‖riemannZeta z‖ ^ (-(2 * p))
  have hp_pos : 0 < p := by linarith
  have hU_sub : U ⊆ R := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨t, ht, hzt⟩
    exact diskAt_subset_rectC (hB_in t ht).1 (hB_in t ht).2 hzt
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion B fun _ _ => measurableSet_ball
  have hf_cont : ContinuousOn f R := by
    have h := continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + α / 2) (b := 1 / 2 + 3 * α / 2)
      (u₁ := u₁) (u₂ := u₂) (p := 1) (by linarith) hu₁
    simpa only [f, mul_one] using h
  have hfp_cont : ContinuousOn fp R :=
    continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + α / 2) (b := 1 / 2 + 3 * α / 2)
      (u₁ := u₁) (u₂ := u₂) (p := p) (by linarith) hu₁
  have hf_int_R : IntegrableOn f R := hf_cont.integrableOn_compact (isCompact_rectC _ _ _ _)
  have hfp_int_R : IntegrableOn fp R := hfp_cont.integrableOn_compact (isCompact_rectC _ _ _ _)
  have hfp_eq : ∀ z : ℂ, f z ^ p = fp z := fun z => by
    simp only [f, fp, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  have hsum_eq_U : ∑ t ∈ B, ∫ z in diskAt α t, f z = ∫ z in U, f z := by
    have hdisj := disks_pairwiseDisjoint_of_le hα_le hsep
    exact (MeasureTheory.integral_biUnion_finset B (fun _ _ => measurableSet_ball) hdisj
      (fun t ht => hf_int_R.mono_set (diskAt_subset_rectC (hB_in t ht).1 (hB_in t ht).2))).symm
  have hsum_disk : ∑ t ∈ B, f (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≤
      (4 / (Real.pi * α ^ 2)) * ∫ z in U, f z := by
    rw [← hsum_eq_U, Finset.mul_sum]
    have hfac : 1 / (Real.pi * (α / 2) ^ 2) = 4 / (Real.pi * α ^ 2) := by
      field_simp [Real.pi_pos.ne', hα.ne']; ring
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← hfac]
    exact zeta_inv_sq_le_disk_avg hRH hα (hB_ge2 t ht)
  have hU_holder : ∫ z in U, f z ≤ (volume.real U) ^ (1 - 1 / p) * (∫ z in R, fp z) ^ (1 / p) := by
    have hint_U_le_R : ∫ z in U, fp z ≤ ∫ z in R, fp z :=
      MeasureTheory.setIntegral_mono_set hfp_int_R
        (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
        (Filter.Eventually.of_forall hU_sub)
    have hint_U_nn : 0 ≤ ∫ z in U, fp z :=
      MeasureTheory.setIntegral_nonneg hU_meas fun z _ => Real.rpow_nonneg (norm_nonneg _) _
    rcases eq_or_lt_of_le hp1 with rfl | hp_gt
    · simp only [div_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
      have hfeq : f = fp := by ext z; simp [f, fp]
      rw [hfeq]
      exact hint_U_le_R
    · set μ : Measure ℂ := volume.restrict U
      have hU_fin : volume U < ⊤ := by
        have hR_fin : volume R < ⊤ := (isCompact_rectC _ _ _ _).measure_lt_top
        exact lt_of_le_of_lt (measure_mono hU_sub) hR_fin
      have : IsFiniteMeasure μ := ⟨by simpa [μ] using hU_fin⟩
      have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp_gt
      obtain ⟨C, hC⟩ := (isCompact_rectC _ _ _ _).exists_bound_of_continuousOn hf_cont
      have hf_meas : AEStronglyMeasurable f μ :=
        (hf_cont.mono hU_sub).aestronglyMeasurable hU_meas
      have hf_Lp : MemLp f (ENNReal.ofReal p) μ :=
        MemLp.of_bound hf_meas C (ae_restrict_of_forall_mem hU_meas fun z hz => hC z (hU_sub hz))
      have h1_Lq : MemLp (fun _ : ℂ => (1 : ℝ)) (ENNReal.ofReal (Real.conjExponent p)) μ :=
        memLp_const 1
      have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
        (Filter.Eventually.of_forall fun _ => zero_le_one) hf_Lp h1_Lq
      simp only [mul_one, Real.one_rpow] at hh
      have h1_int : ∫ _ : ℂ, (1 : ℝ) ∂μ = volume.real U := by
        simp [μ, Measure.real]
      have hfp_int : ∫ z : ℂ, f z ^ p ∂μ = ∫ z in U, fp z := by
        simp_rw [hfp_eq]; rfl
      rw [h1_int, hfp_int] at hh
      have hexp : 1 / Real.conjExponent p = 1 - 1 / p := by
        have hinv := hpq.inv_add_inv_eq_one
        simp only [one_div]
        linarith
      rw [hexp, mul_comm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hint_U_nn hint_U_le_R (by positivity))
        (Real.rpow_nonneg MeasureTheory.measureReal_nonneg _))
  have hfub : ∫ z in R, fp z =
      ∫ σ in (α / 2)..(3 * α / 2), ∫ u in u₁..u₂,
        fp (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
    setIntegral_rectC_half_shift hα hu hfp_cont
  have hpull : (1 / T₀) * ∫ z in R, fp z =
      ∫ σ in (α / 2)..(3 * α / 2), ((1 / T₀) * ∫ u in u₁..u₂,
        fp (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
    rw [hfub, ← intervalIntegral.integral_const_mul]
  have hR_nn : 0 ≤ ∫ z in R, fp z :=
    MeasureTheory.setIntegral_nonneg (isCompact_rectC _ _ _ _).measurableSet
      fun z _ => Real.rpow_nonneg (norm_nonneg _) _
  have hscale : (1 / T₀) * ((volume.real U) ^ (1 - 1 / p) * (∫ z in R, fp z) ^ (1 / p)) =
      (volume.real U / T₀) ^ (1 - 1 / p) * ((1 / T₀) * ∫ z in R, fp z) ^ (1 / p) := by
    rw [Real.div_rpow MeasureTheory.measureReal_nonneg hT₀.le,
        Real.mul_rpow (by positivity) hR_nn,
        one_div, Real.inv_rpow hT₀.le]
    have hT_split : T₀⁻¹ = (T₀ ^ (1 - 1 / p))⁻¹ * (T₀ ^ (1 / p))⁻¹ := by
      rw [← mul_inv, ← Real.rpow_add hT₀, show (1 - 1 / p) + 1 / p = 1 by ring, Real.rpow_one]
    rw [hT_split]
    ring
  calc (1 / T₀) * ∑ t ∈ B, f (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      ≤ (1 / T₀) * ((4 / (Real.pi * α ^ 2)) * ∫ z in U, f z) :=
        mul_le_mul_of_nonneg_left hsum_disk (by positivity)
    _ ≤ (1 / T₀) * ((4 / (Real.pi * α ^ 2)) *
          ((volume.real U) ^ (1 - 1 / p) * (∫ z in R, fp z) ^ (1 / p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_holder (by positivity)) (by positivity)
    _ = (4 / (Real.pi * α ^ 2)) *
          ((1 / T₀) * ((volume.real U) ^ (1 - 1 / p) * (∫ z in R, fp z) ^ (1 / p))) := by ring
    _ = (4 / (Real.pi * α ^ 2)) *
          ((volume.real U / T₀) ^ (1 - 1 / p) * ((1 / T₀) * ∫ z in R, fp z) ^ (1 / p)) := by
        rw [hscale]
    _ = (4 / (Real.pi * α ^ 2)) * (volume.real U / T₀) ^ (1 - 1 / p) *
          (∫ σ in (α / 2)..(3 * α / 2), ((1 / T₀) * ∫ u in u₁..u₂,
            fp (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I))) ^ (1 / p) := by
        rw [hpull]; ring

/-- **Disjoint 2D Disk-Union Hölder Bound on `[T₀, 2 T₀]` (`α ≤ Δ_M`, `1 ≤ p ≤ 2`):**
Matches Theorem 4.1 verbatim on `[T₀ - α/2, 2 T₀ + α/2]`. -/
theorem disk_union_holder_bound (hRH : RiemannHypothesis) {B : Finset ℝ} {T₀ Δ_M α p : ℝ}
    (hT₀ : 2 ≤ T₀) (hΔ : 0 < Δ_M) (hα : 0 < α) (hα1 : α ≤ 1) (hα_le : α ≤ Δ_M) (hp1 : 1 ≤ p)
    (hB : ∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) :
    (1 / T₀) * (∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
      (4 / (Real.pi * α ^ 2)) * (volume.real (diskUnion B α) / T₀) ^ (1 - 1 / p) *
        (∫ σ in (α / 2)..(3 * α / 2),
          ((1 / T₀) * ∫ u in (T₀ - α / 2)..(2 * T₀ + α / 2),
            ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)))) ^ (1 / p) :=
  disk_union_holder_bound_rect hRH (by linarith) hΔ hα hα_le (by linarith) (by linarith) hp1
    (fun t ht => by linarith [(hB t ht).1])
    (fun t ht => ⟨by linarith [(hB t ht).1], by linarith [(hB t ht).2]⟩) hsep

/-- **Interior Disjoint 2D Disk-Union Hölder Bound directly in terms of `I_neg p`:**
When `B ⊆ [T₀ + α/2, 2 T₀ - α/2]` and `α ≤ Δ_M`, the inner integral is literally `I_neg p σ T₀`. -/
theorem disk_union_holder_bound_interior_I_neg (hRH : RiemannHypothesis) {B : Finset ℝ}
    {T₀ Δ_M α p : ℝ} (hT₀ : 2 ≤ T₀) (hΔ : 0 < Δ_M) (hα : 0 < α) (hα_le : α ≤ Δ_M) (hp1 : 1 ≤ p)
    (hB : ∀ t ∈ B, T₀ + α / 2 ≤ t ∧ t ≤ 2 * T₀ - α / 2)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) :
    (1 / T₀) * (∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
      (4 / (Real.pi * α ^ 2)) * (volume.real (diskUnion B α) / T₀) ^ (1 - 1 / p) *
        (∫ σ in (α / 2)..(3 * α / 2), I_neg p σ T₀) ^ (1 / p) := by
  have h := disk_union_holder_bound_rect hRH (T₀ := T₀) (u₁ := T₀) (u₂ := 2 * T₀) (by linarith) hΔ hα hα_le
    (by linarith) (by linarith) hp1 (fun t ht => by linarith [(hB t ht).1])
    (fun t ht => ⟨by linarith [(hB t ht).1], by linarith [(hB t ht).2]⟩) hsep
  simpa only [I_neg] using h

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness: a 2-point `1`-separated set `{10, 11} ⊆ [10, 20]` has
pointwise overlap `≤ 1` at `α = 1 / 2` and disjoint disk-union area `2 * π * (1 / 4)²`. -/
example :
    let B : Finset ℝ := {10, 11}
    ((B.filter (fun t => (0 : ℂ) ∈ diskAt (1 / 2) t)).card : ℝ) ≤ max 1 (2 * (1 / 2) / 1) ∧
    volume.real (diskUnion B (1 / 2)) = (B.card : ℝ) * (Real.pi * ((1 / 2 : ℝ) / 2) ^ 2) := by
  intro B
  have hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → (1 : ℝ) ≤ |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
    · exact absurd rfl hne
    · norm_num
    · norm_num
    · exact absurd rfl hne
  have hB : ∀ t ∈ B, (10 : ℝ) ≤ t ∧ t ≤ 2 * 10 := by
    intro t ht
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> norm_num
  exact ⟨(disk_overlap_card_le (by norm_num) one_pos hsep 0).2,
    (volume_real_diskUnion_eq_and_le (by norm_num) (by norm_num) one_pos (by norm_num) hB hsep).1⟩

end HardGapBarrier1.SubharmonicDisk
