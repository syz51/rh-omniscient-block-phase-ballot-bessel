/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Real.Pi.Bounds
import HardGapBarrier1.ShellLowerBound.T3D_MR_SmallFreqPart1

set_option autoImplicit false

/-!
# Track 3D — Rectangular Newman–Zagier Contour Theorem (`T3D_MR_SmallFreqPart2`)

Proves `rect_newman_zagier`: a pure-Mathlib rectangular contour version of Newman–Zagier using
`ResidueTheoremOnRectangleWithSimplePole` on `[-δ, R] × [-R, R]` and Cauchy's theorem on
`[-R, -δ] × [-R, R]`, with kernel `K_R(z) = 1/z + z/R^2`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

private lemma norm_natCast_cpow_eq {N : ℕ} (hN : 0 < N) (z : ℂ) :
    ‖(N : ℂ) ^ z‖ = (N : ℝ) ^ z.re :=
  Complex.norm_natCast_cpow_of_pos hN z

private lemma norm_VIntegral_le {f : ℂ → ℂ} {x a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ y ∈ Set.Icc a b, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C) :
    ‖VIntegral f x a b‖ ≤ C * (b - a) := by
  unfold VIntegral
  rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) (C := C)
    (fun y hy => by rw [Set.uIoc_of_le hab] at hy; exact hf y ⟨hy.1.le, hy.2⟩)
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h1

private lemma norm_HIntegral_le {f : ℂ → ℂ} {a b y C : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C) :
    ‖HIntegral f a b y‖ ≤ C * (b - a) := by
  unfold HIntegral
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) (C := C)
    (fun x hx => by rw [Set.uIoc_of_le hab] at hx; exact hf x ⟨hx.1.le, hx.2⟩)
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h1

private lemma rect_horiz_mem {δ R x sgn : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hsgn : sgn = 1 ∨ sgn = -1) (hx : x ∈ Set.Icc (-δ) R) :
    ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) ∈
      Rectangle (((-δ : ℝ) : ℂ) - (R : ℂ) * I) (((R : ℝ) : ℂ) + (R : ℂ) * I) \ {0} := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).re ∈
      Set.uIcc (((-δ : ℝ) : ℂ) - (R : ℂ) * I).re (((R : ℝ) : ℂ) + (R : ℂ) * I).re
    have h1 : (((-δ : ℝ) : ℂ) - (R : ℂ) * I).re = -δ := by simp
    have h2 : (((R : ℝ) : ℂ) + (R : ℂ) * I).re = R := by simp
    have h3 : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).re = x := by simp
    rw [h1, h2, h3, Set.uIcc_of_le (by linarith)]; exact hx
  · change ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).im ∈
      Set.uIcc (((-δ : ℝ) : ℂ) - (R : ℂ) * I).im (((R : ℝ) : ℂ) + (R : ℂ) * I).im
    have h1 : (((-δ : ℝ) : ℂ) - (R : ℂ) * I).im = -R := by simp
    have h2 : (((R : ℝ) : ℂ) + (R : ℂ) * I).im = R := by simp
    have h3 : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).im = sgn * R := by simp
    rw [h1, h2, h3, Set.uIcc_of_le (by linarith)]
    rcases hsgn with rfl | rfl <;> constructor <;> linarith
  · intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at him
    rcases hsgn with rfl | rfl <;> linarith

/-- Rectangular Newman–Zagier Tauberian bound: for any `1`-bounded `a : ℕ → ℂ` whose shifted
Dirichlet series `LSeries a (1 + z)` extends holomorphically with bound `M` to `[-δ, R] × [-R, R]`,
`‖g(0) - ∑_{n=1}^N a_n / n‖ ≤ 5/R + 2/N + M R (1/δ + 2/R) N^{-δ} + M / (R log N)`. -/
theorem rect_newman_zagier {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    {g : ℂ → ℂ} {R δ M : ℝ} (hR : 2 ≤ R) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hM : 1 ≤ M)
    (hholo : HolomorphicOn g (Rectangle (((-δ : ℝ) : ℂ) - (R : ℂ) * I) (((R : ℝ) : ℂ) + (R : ℂ) * I)))
    (hM_bd : ∀ z ∈ Rectangle (((-δ : ℝ) : ℂ) - (R : ℂ) * I) (((R : ℝ) : ℂ) + (R : ℂ) * I), ‖g z‖ ≤ M)
    (hL : ∀ z : ℂ, 0 < z.re → g z = LSeries a (1 + z))
    {N : ℕ} (hN : 2 ≤ N) :
    ‖g 0 - ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ)‖ ≤
      5 / R + 2 / (N : ℝ) + M * R * (1 / δ + 2 / R) * (N : ℝ) ^ (-δ) +
      M / (R * Real.log (N : ℝ)) := by
  have hR_pos : 0 < R := by linarith
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  set gN : ℂ → ℂ := fun z => ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 + z)
  have hgN_diff : Differentiable ℂ gN := by
    refine Differentiable.fun_sum fun n hn => ?_
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    refine (differentiable_const (a n)).div ?_ (fun z => Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne))
    exact (differentiable_const (1 : ℂ) |>.add differentiable_id).const_cpow (Or.inl hn_ne)
  have hNpow_diff : Differentiable ℂ (fun z : ℂ => (N : ℂ) ^ z) :=
    differentiable_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hN_pos.ne'))
  set z₁ : ℂ := ((-δ : ℝ) : ℂ) - (R : ℂ) * I
  set w₁ : ℂ := ((R : ℝ) : ℂ) + (R : ℂ) * I
  set z₂ : ℂ := ((-R : ℝ) : ℂ) - (R : ℂ) * I
  set w₂ : ℂ := ((-δ : ℝ) : ℂ) + (R : ℂ) * I
  set fg : ℂ → ℂ := fun z => g z * (N : ℂ) ^ z * nzKernel R z
  set ffin : ℂ → ℂ := fun z => gN z * (N : ℂ) ^ z * nzKernel R z
  set fdiff : ℂ → ℂ := fun z => (g z - gN z) * (N : ℂ) ^ z * nzKernel R z
  -- Step 1: Residue theorem on `Rect₁ = Rectangle z₁ w₁`
  have hres1 : RectangleIntegral' fdiff z₁ w₁ = g 0 - gN 0 := by
    have hz1_re : z₁.re = -δ := by simp [z₁]
    have hw1_re : w₁.re = R := by simp [w₁]
    have hz1_im : z₁.im = -R := by simp [z₁]
    have hw1_im : w₁.im = R := by simp [w₁]
    have h0_in : Rectangle z₁ w₁ ∈ nhds (0 : ℂ) := by
      rw [rectangle_mem_nhds_iff, hz1_re, hw1_re, hz1_im, hw1_im,
        Set.uIoo_of_le (by linarith), Set.uIoo_of_le (by linarith)]
      refine ⟨?_, ?_⟩
      · change (0 : ℂ).re ∈ Set.Ioo (-δ) R; simp; constructor <;> linarith
      · change (0 : ℂ).im ∈ Set.Ioo (-R) R; simp; linarith
    set H : ℂ → ℂ := fun z => (g z - gN z) * (N : ℂ) ^ z
    have hH_holo : HolomorphicOn H (Rectangle z₁ w₁) :=
      (hholo.sub hgN_diff.differentiableOn).mul hNpow_diff.differentiableOn
    have hH0 : H 0 = g 0 - gN 0 := by simp [H]
    have hH_diff0 : DifferentiableAt ℂ H 0 := hH_holo.differentiableAt h0_in
    set rem : ℂ → ℂ := fun z => (if z = 0 then deriv H 0 else (H z - H 0) / z) + H z * z / ((R : ℂ) ^ 2)
    have hrem_holo : HolomorphicOn rem (Rectangle z₁ w₁) := by
      have hq_holo : HolomorphicOn (fun z => if z = 0 then deriv H 0 else (H z - H 0) / z) (Rectangle z₁ w₁) := by
        intro z hz
        by_cases hz0 : z = 0
        · subst hz0
          have hdiff_sdiff : DifferentiableOn ℂ (fun w => if w = 0 then deriv H 0 else (H w - H 0) / w)
              (Rectangle z₁ w₁ \ {0}) := by
            refine DifferentiableOn.congr (f := fun w => (H w - H 0) / w) ?_ (fun w hw => by
              have hw0 : w ≠ 0 := hw.2; simp [hw0])
            exact (hH_holo.mono Set.sdiff_subset |>.sub (differentiableOn_const _)).div differentiableOn_id
              (fun w hw => hw.2)
          have hcont0 : ContinuousAt (fun w => if w = 0 then deriv H 0 else (H w - H 0) / w) 0 := by
            rw [continuousAt_iff_punctured_nhds]
            simp only [↓reduceIte]
            have hlim := hH_diff0.hasDerivAt.tendsto_slope_zero
            refine hlim.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with w hw
            have hw0 : w ≠ 0 := Set.mem_compl_singleton_iff.mp hw
            simp [hw0, div_eq_inv_mul]
          have hdiff_on : DifferentiableOn ℂ (fun w => if w = 0 then deriv H 0 else (H w - H 0) / w) (Rectangle z₁ w₁) := by
            rw [← differentiableOn_compl_singleton_and_continuousAt_iff (c := 0) h0_in]
            exact ⟨hdiff_sdiff, hcont0⟩
          exact (hdiff_on.differentiableAt h0_in).differentiableWithinAt
        · have hsub : DifferentiableWithinAt ℂ (fun w => (H w - H 0) / w) (Rectangle z₁ w₁) z :=
            ((hH_holo z hz).sub (differentiableWithinAt_const _)).div differentiableWithinAt_id hz0
          refine hsub.congr_of_eventuallyEq ?_ (by simp [hz0])
          filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)] with w hw
          have hw0 : w ≠ 0 := hw
          simp [hw0]
      exact hq_holo.add ((hH_holo.mul differentiableOn_id).div_const _)
    have hpp : Set.EqOn (fdiff - fun s => (g 0 - gN 0) / (s - 0)) rem (Rectangle z₁ w₁ \ {0}) := by
      intro z hz
      have hz0 : z ≠ 0 := hz.2
      simp only [Pi.sub_apply, fdiff, rem, H, nzKernel, hz0, ↓reduceIte, sub_zero, hH0]
      ring
    exact ResidueTheoremOnRectangleWithSimplePole (by rw [hz1_re, hw1_re]; linarith)
      (by rw [hz1_im, hw1_im]; linarith) h0_in hrem_holo hpp
  -- Step 2: Cauchy's theorem on `Rect₂ = Rectangle z₂ w₂`
  have hvan2 : RectangleIntegral ffin z₂ w₂ = 0 := by
    have hffin_holo : HolomorphicOn ffin (Rectangle z₂ w₂) := by
      have hne0 : ∀ z ∈ Rectangle z₂ w₂, z ≠ 0 := fun z hz h0 => by
        have hre : z.re ∈ Set.uIcc z₂.re w₂.re := hz.1
        have hz2 : z₂.re = -R := by simp [z₂]
        have hw2 : w₂.re = -δ := by simp [w₂]
        rw [hz2, hw2, Set.uIcc_of_le (by linarith), h0, Complex.zero_re] at hre
        linarith [hre.2]
      have hker_holo : HolomorphicOn (nzKernel R) (Rectangle z₂ w₂) := fun z hz =>
        ((differentiableAt_const (1 : ℂ)).div differentiableAt_id (hne0 z hz)).add
          (differentiableAt_id.div_const _) |>.differentiableWithinAt
      exact (hgN_diff.differentiableOn.mul hNpow_diff.differentiableOn).mul hker_holo
    exact hffin_holo.vanishesOnRectangle (by rfl)
  -- Step 3: Continuity on edges & boundary recombination
  have hker_cont_sdiff : ContinuousOn (nzKernel R) (Rectangle z₁ w₁ \ {0}) :=
    (continuousOn_const.div continuousOn_id fun (z : ℂ) (hz : z ∈ Rectangle z₁ w₁ \ {0}) => hz.2).add
      (continuousOn_id.div_const _)
  have hcont_fdiff_horiz : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ContinuousOn (fun x : ℝ => fdiff ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) (Set.Icc (-δ) R) := fun sgn hsgn =>
    ((((hholo.continuousOn.mono Set.sdiff_subset).sub hgN_diff.continuous.continuousOn).mul
      hNpow_diff.continuous.continuousOn).mul hker_cont_sdiff).comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => rect_horiz_mem hδ hR_pos hsgn hx)
  have hcont_fg_left : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ContinuousOn (fun x : ℝ => fg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) (Set.Icc (-δ) 0) := fun sgn hsgn =>
    (((hholo.continuousOn.mono Set.sdiff_subset).mul
      hNpow_diff.continuous.continuousOn).mul hker_cont_sdiff).comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => rect_horiz_mem hδ hR_pos hsgn ⟨hx.1, by linarith [hx.2]⟩)
  have hcont_ffin_horiz : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ContinuousOn (fun x : ℝ => ffin ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) (Set.Icc (-R) 0) := by
    intro sgn hsgn
    have hmap : Set.MapsTo (fun x : ℝ => (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) (Set.Icc (-R) 0) {0}ᶜ :=
      fun x _ h0 => by
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at him
        rcases hsgn with rfl | rfl <;> linarith
    have hker_cont : ContinuousOn (nzKernel R) {0}ᶜ :=
      (continuousOn_const.div continuousOn_id fun _ hz => hz).add (continuousOn_id.div_const _)
    exact ((hgN_diff.continuous.continuousOn.mul hNpow_diff.continuous.continuousOn).mul hker_cont).comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn hmap
  have hcont_v_negdelta : ContinuousOn (fun y : ℝ => fg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) ∧
      ContinuousOn (fun y : ℝ => ffin (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    have hmap : Set.MapsTo (fun y : ℝ => ((-δ : ℝ) : ℂ) + (y : ℂ) * I) (Set.Icc (-R) R)
        (Rectangle z₁ w₁ \ {0}) := fun y hy => by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change (((-δ : ℝ) : ℂ) + (y : ℂ) * I).re ∈ Set.uIcc z₁.re w₁.re
        have h1 : z₁.re = -δ := by simp [z₁]
        have h2 : w₁.re = R := by simp [w₁]
        have h3 : (((-δ : ℝ) : ℂ) + (y : ℂ) * I).re = -δ := by simp
        rw [h1, h2, h3, Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩
      · change (((-δ : ℝ) : ℂ) + (y : ℂ) * I).im ∈ Set.uIcc z₁.im w₁.im
        have h1 : z₁.im = -R := by simp [z₁]
        have h2 : w₁.im = R := by simp [w₁]
        have h3 : (((-δ : ℝ) : ℂ) + (y : ℂ) * I).im = y := by simp
        rw [h1, h2, h3, Set.uIcc_of_le (by linarith)]; exact hy
      · intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
        linarith
    have hc_y : Continuous (fun y : ℝ => ((-δ : ℝ) : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ⟨(((hholo.continuousOn.mono Set.sdiff_subset).mul
        hNpow_diff.continuous.continuousOn).mul hker_cont_sdiff).comp hc_y.continuousOn hmap,
      ((hgN_diff.continuous.continuousOn.mul hNpow_diff.continuous.continuousOn).mul
        hker_cont_sdiff).comp hc_y.continuousOn hmap⟩
  have hdecomp : RectangleIntegral fdiff z₁ w₁ =
      HIntegral fdiff 0 R (-R) - HIntegral fdiff 0 R R +
      HIntegral fg (-δ) 0 (-R) - HIntegral fg (-δ) 0 R -
      HIntegral ffin (-R) 0 (-R) + HIntegral ffin (-R) 0 R +
      VIntegral fdiff R (-R) R + VIntegral ffin (-R) (-R) R -
      VIntegral fg (-δ) (-R) R := by
    rw [show RectangleIntegral fdiff z₁ w₁ = RectangleIntegral fdiff z₁ w₁ - RectangleIntegral ffin z₂ w₂ by
      rw [hvan2, sub_zero]]
    unfold RectangleIntegral
    have hz1r : z₁.re = -δ := by simp [z₁]
    have hw1r : w₁.re = R := by simp [w₁]
    have hz1i : z₁.im = -R := by simp [z₁]
    have hw1i : w₁.im = R := by simp [w₁]
    have hz2r : z₂.re = -R := by simp [z₂]
    have hw2r : w₂.re = -δ := by simp [w₂]
    have hz2i : z₂.im = -R := by simp [z₂]
    have hw2i : w₂.im = R := by simp [w₂]
    rw [hz1r, hw1r, hz1i, hw1i, hz2r, hw2r, hz2i, hw2i]
    have hHsplit : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        HIntegral fdiff (-δ) R (sgn * R) - HIntegral ffin (-R) (-δ) (sgn * R) =
        HIntegral fdiff 0 R (sgn * R) + HIntegral fg (-δ) 0 (sgn * R) - HIntegral ffin (-R) 0 (sgn * R) := by
      intro sgn hsgn
      unfold HIntegral
      have h1 : IntervalIntegrable (fun x : ℝ => fdiff ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
        ((hcont_fdiff_horiz sgn hsgn).mono (by rw [Set.uIcc_of_le (by linarith)]; exact fun x hx => ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable
      have h2 : IntervalIntegrable (fun x : ℝ => fdiff ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) volume 0 R :=
        ((hcont_fdiff_horiz sgn hsgn).mono (by rw [Set.uIcc_of_le (by linarith)]; exact fun x hx => ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have h3 : IntervalIntegrable (fun x : ℝ => fg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
        ((hcont_fg_left sgn hsgn).mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
      have h4 : IntervalIntegrable (fun x : ℝ => ffin ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
        ((hcont_ffin_horiz sgn hsgn).mono (by rw [Set.uIcc_of_le (by linarith)]; exact fun x hx => ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable
      have h5 : IntervalIntegrable (fun x : ℝ => ffin ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) volume (-R) (-δ) :=
        ((hcont_ffin_horiz sgn hsgn).mono (by rw [Set.uIcc_of_le (by linarith)]; exact fun x hx => ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable
      have hfd_sub : ∫ x in (-δ)..(0 : ℝ), fdiff ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) =
          (∫ x in (-δ)..(0 : ℝ), fg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) -
          (∫ x in (-δ)..(0 : ℝ), ffin ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) := by
        rw [← intervalIntegral.integral_sub h3 h4]
        refine intervalIntegral.integral_congr fun x _ => by simp only [fdiff, fg, ffin]; ring
      rw [hfd_sub, ← intervalIntegral.integral_add_adjacent_intervals h5 h4]
      ring
    have hVadd : VIntegral fdiff (-δ) (-R) R + VIntegral ffin (-δ) (-R) R = VIntegral fg (-δ) (-R) R := by
      unfold VIntegral
      have h1 : IntervalIntegrable (fun y : ℝ => fg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) volume (-R) R :=
        (hcont_v_negdelta.1.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
      have h2 : IntervalIntegrable (fun y : ℝ => ffin (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) volume (-R) R :=
        (hcont_v_negdelta.2.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
      have hsub : IntervalIntegrable (fun y : ℝ => fdiff (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) volume (-R) R := by
        have hcont : ContinuousOn (fun y : ℝ => fdiff (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) :=
          (hcont_v_negdelta.1.sub hcont_v_negdelta.2).congr fun y _ => by
            simp only [Pi.sub_apply, fdiff, fg, ffin]; ring
        exact (hcont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
      rw [← smul_add, ← intervalIntegral.integral_add hsub h2]
      congr 1; refine intervalIntegral.integral_congr fun y _ => by simp only [fdiff, fg, ffin]; ring
    have hbot := hHsplit (-1) (Or.inr rfl)
    have htop := hHsplit 1 (Or.inl rfl)
    simp only [neg_one_mul, one_mul] at hbot htop
    linear_combination hbot - htop - hVadd
  -- Step 4: Bound each of the 9 terms
  have hB_Vright : ‖VIntegral fdiff R (-R) R‖ ≤ 6 / R := by
    have h1 := norm_VIntegral_le (f := fdiff) (x := R) (a := -R) (b := R) (C := 3 / R ^ 2) (by linarith) fun y hy => by
      simp only [fdiff, norm_mul, norm_natCast_cpow_eq hN_pos]
      have hre : ((R : ℂ) + (y : ℂ) * I).re = R := by simp
      rw [hre, hL _ (by rw [hre]; linarith)]
      have htail := dirichlet_tail_norm_le ha (by omega : 1 ≤ N) (z := (R : ℂ) + (y : ℂ) * I) (by rw [hre]; linarith)
      rw [hre] at htail
      have hker := norm_nzKernel_vert_le (R := R) (c := R) (y := y) hR_pos hR_pos le_rfl
        (abs_le.mpr hy) (abs_of_pos hR_pos)
      have hmul1 : ‖LSeries a (1 + ((R : ℂ) + (y : ℂ) * I)) - gN ((R : ℂ) + (y : ℂ) * I)‖ * (N : ℝ) ^ R ≤ 1 / R := by
        calc _ ≤ ((N : ℝ) ^ (-R) / R) * (N : ℝ) ^ R :=
              mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg hN_rpos.le R)
          _ = 1 / R := by rw [div_mul_eq_mul_div, ← Real.rpow_add hN_rpos, neg_add_cancel, Real.rpow_zero]
      calc _ ≤ (1 / R) * (1 / R + 2 / R) := mul_le_mul hmul1 hker (norm_nonneg _) (by positivity)
        _ = 3 / R ^ 2 := by ring
    exact h1.trans (by field_simp [hR_pos.ne']; ring_nf; exact le_rfl)
  have hB_Hright : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ‖HIntegral fdiff 0 R (sgn * R)‖ ≤ 3 / R := by
    intro sgn hsgn
    have h1 := norm_HIntegral_le (f := fdiff) (a := 0) (b := R) (y := sgn * R) (C := 3 / R ^ 2)
      hR_pos.le fun x hx => by
        by_cases hx0 : x = 0
        · subst hx0
          have hker0 : nzKernel R ((0 : ℂ) + ((sgn * R : ℝ) : ℂ) * I) = 0 := by
            unfold nzKernel
            have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
            rcases hsgn with rfl | rfl <;> (field_simp [hR_ne, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq])
          simp only [fdiff, Complex.ofReal_zero, hker0, mul_zero, norm_zero]
          positivity
        · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          simp only [fdiff, norm_mul, norm_natCast_cpow_eq hN_pos]
          have hre : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).re = x := by simp
          rw [hre, hL _ (by rw [hre]; exact hx_pos)]
          have htail := dirichlet_tail_norm_le ha (by omega : 1 ≤ N)
            (z := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) (by rw [hre]; exact hx_pos)
          rw [hre] at htail
          have hker := norm_nzKernel_horiz_le hR_pos hsgn (by rw [abs_of_pos hx_pos]; exact hx.2)
          rw [abs_of_pos hx_pos] at hker
          have hmul1 : ‖LSeries a (1 + ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) -
                gN ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ * (N : ℝ) ^ x ≤ 1 / x := by
            calc _ ≤ ((N : ℝ) ^ (-x) / x) * (N : ℝ) ^ x :=
                  mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg hN_rpos.le x)
              _ = 1 / x := by rw [div_mul_eq_mul_div, ← Real.rpow_add hN_rpos, neg_add_cancel, Real.rpow_zero]
          calc _ ≤ (1 / x) * (3 * x / R ^ 2) := mul_le_mul hmul1 hker (norm_nonneg _) (by positivity)
            _ = 3 / R ^ 2 := by field_simp [hx_pos.ne']
    exact h1.trans (by field_simp [hR_pos.ne']; ring_nf; exact le_rfl)
  have hB_Vfarleft : ‖VIntegral ffin (-R) (-R) R‖ ≤ 6 / R + 6 / (N : ℝ) := by
    have h1 := norm_VIntegral_le (f := ffin) (x := -R) (a := -R) (b := R)
      (C := (1 / R + 1 / (N : ℝ)) * (3 / R)) (by linarith) fun y hy => by
        simp only [ffin, norm_mul, norm_natCast_cpow_eq hN_pos]
        have hre : (((-R : ℝ) : ℂ) + (y : ℂ) * I).re = -R := by simp
        rw [hre]
        have hpre := dirichlet_prefix_norm_le ha (by omega : 1 ≤ N) (z := ((-R : ℝ) : ℂ) + (y : ℂ) * I) hR_pos hre
        have hnot1 : ¬ R ≤ 1 := by linarith
        simp only [hnot1, ↓reduceIte] at hpre
        have hker := norm_nzKernel_vert_le (R := R) (c := R) (y := y) hR_pos hR_pos le_rfl
          (abs_le.mpr hy) (by rw [abs_neg, abs_of_pos hR_pos])
        have hker' : ‖nzKernel R (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 3 / R := by
          linarith [show 1 / R + 2 / R = 3 / R by ring]
        exact mul_le_mul hpre hker' (norm_nonneg _) (by positivity)
    calc ‖VIntegral ffin (-R) (-R) R‖
        ≤ (1 / R + 1 / (N : ℝ)) * (3 / R) * (R - -R) := h1
      _ = 6 / R + 6 / (N : ℝ) := by field_simp [hR_pos.ne', hN_rpos.ne']; ring
  have hB_Hfin : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ‖HIntegral ffin (-R) 0 (sgn * R)‖ ≤ 6 / R + 3 / (N : ℝ) := by
    intro sgn hsgn
    unfold HIntegral
    have h1 : IntervalIntegrable (fun x : ℝ => ffin ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) volume (-R) (-1) :=
      ((hcont_ffin_horiz sgn hsgn).mono (by rw [Set.uIcc_of_le (by linarith)]; exact fun x hx => ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable
    have h2 : IntervalIntegrable (fun x : ℝ => ffin ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) volume (-1) 0 :=
      ((hcont_ffin_horiz sgn hsgn).mono (by rw [Set.uIcc_of_le (by norm_num)]; exact fun x hx => ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hpartA : ‖∫ x in (-R)..(-1 : ℝ), ffin ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 / R + 3 / (N : ℝ) := by
      have hA := norm_HIntegral_le (f := ffin) (a := -R) (b := -1) (y := sgn * R)
        (C := 3 / R ^ 2 + 3 / ((N : ℝ) * R)) (by linarith) fun x hx => by
          have hu_leR : -x ≤ R := by linarith [hx.1]
          simp only [ffin, norm_mul, norm_natCast_cpow_eq hN_pos]
          have hu_pos : 0 < -x := by linarith [hx.2]
          have hre : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).re = -(-x) := by simp
          have hpre := dirichlet_prefix_norm_le ha (by omega : 1 ≤ N)
            (z := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) hu_pos hre
          have hpre' : ‖gN ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ * (N : ℝ) ^ x ≤ 1 / (-x) + 1 / (N : ℝ) := by
            by_cases hx1 : x = -1
            · subst hx1
              have hsum1 : ‖gN (((-1 : ℝ) : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ (N : ℝ) := by
                refine (norm_sum_le _ _).trans ?_
                calc ∑ n ∈ Finset.Icc 1 N, ‖a n / (n : ℂ) ^ (1 + (((-1 : ℝ) : ℂ) + ((sgn * R : ℝ) : ℂ) * I))‖
                    ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n hn => by
                      rw [norm_div, Complex.norm_natCast_cpow_of_pos (by have := (Finset.mem_Icc.mp hn).1; omega)]
                      have hre0 : (1 + (((-1 : ℝ) : ℂ) + ((sgn * R : ℝ) : ℂ) * I)).re = 0 := by simp
                      rw [hre0, Real.rpow_zero, div_one]; exact ha n
                  _ = (N : ℝ) := by simp
              rw [Real.rpow_neg_one]
              calc _ ≤ (N : ℝ) * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hsum1 (by positivity)
                _ = 1 := mul_inv_cancel₀ hN_rpos.ne'
                _ ≤ 1 / -(-1 : ℝ) + 1 / (N : ℝ) := by
                    rw [show -(-1 : ℝ) = 1 by ring, div_one]
                    linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
            · have hlt : ¬ -x ≤ 1 := by linarith [lt_of_le_of_ne hx.2 hx1]
              simpa [hlt, neg_neg] using hpre
          have hre_x : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).re = x := by simp
          rw [hre_x]
          have hx_nonpos : x ≤ 0 := by linarith [hx.2]
          have hx_ne : x ≠ 0 := by linarith [hx.2]
          have hker := norm_nzKernel_horiz_le hR_pos hsgn (by rw [abs_of_nonpos hx_nonpos]; exact hu_leR)
          rw [abs_of_nonpos hx_nonpos] at hker
          calc _ ≤ (1 / (-x) + 1 / (N : ℝ)) * (3 * (-x) / R ^ 2) :=
                mul_le_mul hpre' hker (norm_nonneg _) (by positivity)
            _ = 3 / R ^ 2 + 3 * (-x) / ((N : ℝ) * R ^ 2) := by field_simp [hx_ne, hu_pos.ne', hR_pos.ne', hN_rpos.ne']; ring
            _ ≤ 3 / R ^ 2 + 3 * R / ((N : ℝ) * R ^ 2) := by gcongr
            _ = 3 / R ^ 2 + 3 / ((N : ℝ) * R) := by field_simp [hR_pos.ne', hN_rpos.ne']
      calc ‖∫ x in (-R)..(-1 : ℝ), ffin ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖
          ≤ (3 / R ^ 2 + 3 / ((N : ℝ) * R)) * (-1 - -R) := hA
        _ ≤ (3 / R ^ 2 + 3 / ((N : ℝ) * R)) * R := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 / R + 3 / (N : ℝ) := by field_simp [hR_pos.ne', hN_rpos.ne']
    have hpartB : ‖∫ x in (-1 : ℝ)..(0 : ℝ), ffin ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 / R := by
      have hB := norm_HIntegral_le (f := ffin) (a := -1) (b := 0) (y := sgn * R) (C := 6 / R ^ 2)
        (by norm_num) fun x hx => by
          by_cases hx0 : x = 0
          · subst hx0
            have hker0 : nzKernel R ((0 : ℂ) + ((sgn * R : ℝ) : ℂ) * I) = 0 := by
              unfold nzKernel
              have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
              rcases hsgn with rfl | rfl <;> (field_simp [hR_ne, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq])
            simp only [ffin, Complex.ofReal_zero, hker0, mul_zero, norm_zero]
            positivity
          · have hu_pos : 0 < -x := by linarith [lt_of_le_of_ne hx.2 hx0]
            have hu_le1 : -x ≤ 1 := by linarith [hx.1]
            simp only [ffin, norm_mul, norm_natCast_cpow_eq hN_pos]
            have hre : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).re = -(-x) := by simp
            have hpre := dirichlet_prefix_norm_le ha (by omega : 1 ≤ N)
              (z := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) hu_pos hre
            simp only [hu_le1, ↓reduceIte, neg_neg] at hpre
            have hre_x : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).re = x := by simp
            rw [hre_x]
            have hker := norm_nzKernel_horiz_le hR_pos hsgn (by rw [abs_of_nonpos hx.2]; linarith)
            rw [abs_of_nonpos hx.2] at hker
            calc _ ≤ (1 / (-x) + 1) * (3 * (-x) / R ^ 2) := mul_le_mul hpre hker (norm_nonneg _) (by positivity)
              _ = 3 * (1 + (-x)) / R ^ 2 := by field_simp [hu_pos.ne']; ring
              _ ≤ 3 * (1 + 1) / R ^ 2 := by gcongr
              _ = 6 / R ^ 2 := by ring
      have h6 : 6 / R ^ 2 ≤ 3 / R := by rw [div_le_div_iff₀ (by positivity) hR_pos]; nlinarith
      calc _ ≤ (6 / R ^ 2) * (0 - -1) := hB
        _ = 6 / R ^ 2 := by ring
        _ ≤ 3 / R := h6
    exact (norm_add_le _ _).trans (by linarith [show 3 / R + 3 / R = 6 / R by ring])
  have hB_Vnegdelta : ‖VIntegral fg (-δ) (-R) R‖ ≤ 2 * R * M * (1 / δ + 2 / R) * (N : ℝ) ^ (-δ) := by
    have h1 := norm_VIntegral_le (f := fg) (x := -δ) (a := -R) (b := R)
      (C := M * (N : ℝ) ^ (-δ) * (1 / δ + 2 / R)) (by linarith) fun y hy => by
        simp only [fg, norm_mul, norm_natCast_cpow_eq hN_pos]
        have hmem : (((-δ : ℝ) : ℂ) + (y : ℂ) * I) ∈ Rectangle z₁ w₁ := by
          refine ⟨?_, ?_⟩
          · change (((-δ : ℝ) : ℂ) + (y : ℂ) * I).re ∈ Set.uIcc z₁.re w₁.re
            have h1 : z₁.re = -δ := by simp [z₁]
            have h2 : w₁.re = R := by simp [w₁]
            have h3 : (((-δ : ℝ) : ℂ) + (y : ℂ) * I).re = -δ := by simp
            rw [h1, h2, h3, Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩
          · change (((-δ : ℝ) : ℂ) + (y : ℂ) * I).im ∈ Set.uIcc z₁.im w₁.im
            have h1 : z₁.im = -R := by simp [z₁]
            have h2 : w₁.im = R := by simp [w₁]
            have h3 : (((-δ : ℝ) : ℂ) + (y : ℂ) * I).im = y := by simp
            rw [h1, h2, h3, Set.uIcc_of_le (by linarith)]; exact hy
        have hg_le := hM_bd _ hmem
        have hre : (((-δ : ℝ) : ℂ) + (y : ℂ) * I).re = -δ := by simp
        rw [hre]
        have hker := norm_nzKernel_vert_le (R := R) (c := δ) (y := y) hR_pos hδ (by linarith)
          (abs_le.mpr hy) (by rw [abs_neg, abs_of_pos hδ])
        exact mul_le_mul (mul_le_mul_of_nonneg_right hg_le (Real.rpow_nonneg hN_rpos.le (-δ)))
          hker (norm_nonneg _) (by positivity)
    exact h1.trans (by ring_nf; exact le_rfl)
  have hB_Hfg : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ‖HIntegral fg (-δ) 0 (sgn * R)‖ ≤ 3 * M / (R * Real.log (N : ℝ)) := by
    intro sgn hsgn
    unfold HIntegral
    have hpt : ∀ x ∈ Set.Icc (-δ) 0,
        ‖fg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ (3 * M / R) * Real.exp (x * Real.log (N : ℝ)) := by
      intro x hx
      have hmem : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) ∈ Rectangle z₁ w₁ :=
        (rect_horiz_mem hδ hR_pos hsgn ⟨hx.1, by linarith [hx.2]⟩).1
      have hg_le := hM_bd _ hmem
      have hre : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).re = x := by simp
      have hpow : (N : ℝ) ^ x = Real.exp (x * Real.log (N : ℝ)) := by
        rw [Real.rpow_def_of_pos hN_rpos, mul_comm]
      have hker := norm_nzKernel_horiz_le hR_pos hsgn (by rw [abs_of_nonpos hx.2]; linarith [hx.1])
      have hker' : ‖nzKernel R ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 / R := by
        refine hker.trans ?_
        rw [div_le_div_iff₀ (by positivity) hR_pos, abs_of_nonpos hx.2]; nlinarith [hx.1]
      simp only [fg, norm_mul, norm_natCast_cpow_eq hN_pos, hre, hpow]
      calc ‖g _‖ * Real.exp (x * Real.log (N : ℝ)) * ‖nzKernel R _‖
          ≤ M * Real.exp (x * Real.log (N : ℝ)) * (3 / R) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hg_le (Real.exp_pos _).le) hker' (norm_nonneg _) (by positivity)
        _ = (3 * M / R) * Real.exp (x * Real.log (N : ℝ)) := by ring
    have hint_fg : IntervalIntegrable (fun x : ℝ => ‖fg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖) volume (-δ) 0 :=
      ((hcont_fg_left sgn hsgn).norm.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    have hint_exp : IntervalIntegrable (fun x : ℝ => (3 * M / R) * Real.exp (x * Real.log (N : ℝ)))
        volume (-δ) 0 :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := -δ) (b := 0)
      (f := fun x : ℝ => fg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) (by linarith)
    refine hnorm.trans ((intervalIntegral.integral_mono_on (by linarith) hint_fg hint_exp hpt).trans ?_)
    rw [intervalIntegral.integral_const_mul]
    have hexp_int : ∫ x in (-δ)..(0 : ℝ), Real.exp (x * Real.log (N : ℝ)) ≤ 1 / Real.log (N : ℝ) := by
      have hderiv : ∀ x ∈ Set.uIcc (-δ) (0 : ℝ),
          HasDerivAt (fun t : ℝ => Real.exp (t * Real.log (N : ℝ)) / Real.log (N : ℝ))
            (Real.exp (x * Real.log (N : ℝ))) x := fun x _ => by
        have h1 := ((hasDerivAt_id x).mul_const (Real.log (N : ℝ))).exp.div_const (Real.log (N : ℝ))
        simpa [mul_div_cancel_right₀ _ hlogN_pos.ne'] using h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)]
      simp only [zero_mul, Real.exp_zero]
      linarith [show 0 ≤ Real.exp ((-δ) * Real.log (N : ℝ)) / Real.log (N : ℝ) by positivity]
    calc (3 * M / R) * ∫ x in (-δ)..(0 : ℝ), Real.exp (x * Real.log (N : ℝ))
        ≤ (3 * M / R) * (1 / Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hexp_int (by positivity)
      _ = 3 * M / (R * Real.log (N : ℝ)) := by ring
  -- Step 5: Combine all 9 bounds and divide by `2 * π ≥ 6`
  have hgN0 : gN 0 = ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) := by simp [gN]
  rw [← hgN0, ← hres1, RectangleIntegral', smul_eq_mul, norm_mul, norm_div, norm_one,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one]
  have hrec_norm : ‖RectangleIntegral fdiff z₁ w₁‖ ≤
      30 / R + 12 / (N : ℝ) + 2 * R * M * (1 / δ + 2 / R) * (N : ℝ) ^ (-δ) +
      6 * M / (R * Real.log (N : ℝ)) := by
    rw [hdecomp]
    have hb1 := hB_Hright (-1) (Or.inr rfl)
    have hb2 := hB_Hright 1 (Or.inl rfl)
    have hb3 := hB_Hfg (-1) (Or.inr rfl)
    have hb4 := hB_Hfg 1 (Or.inl rfl)
    have hb5 := hB_Hfin (-1) (Or.inr rfl)
    have hb6 := hB_Hfin 1 (Or.inl rfl)
    simp only [neg_one_mul, one_mul] at hb1 hb2 hb3 hb4 hb5 hb6
    have htri : ‖HIntegral fdiff 0 R (-R) - HIntegral fdiff 0 R R +
        HIntegral fg (-δ) 0 (-R) - HIntegral fg (-δ) 0 R -
        HIntegral ffin (-R) 0 (-R) + HIntegral ffin (-R) 0 R +
        VIntegral fdiff R (-R) R + VIntegral ffin (-R) (-R) R -
        VIntegral fg (-δ) (-R) R‖ ≤
        ‖HIntegral fdiff 0 R (-R)‖ + ‖HIntegral fdiff 0 R R‖ +
        ‖HIntegral fg (-δ) 0 (-R)‖ + ‖HIntegral fg (-δ) 0 R‖ +
        ‖HIntegral ffin (-R) 0 (-R)‖ + ‖HIntegral ffin (-R) 0 R‖ +
        ‖VIntegral fdiff R (-R) R‖ + ‖VIntegral ffin (-R) (-R) R‖ +
        ‖VIntegral fg (-δ) (-R) R‖ := by
      have t1 := norm_sub_le (HIntegral fdiff 0 R (-R) - HIntegral fdiff 0 R R +
        HIntegral fg (-δ) 0 (-R) - HIntegral fg (-δ) 0 R -
        HIntegral ffin (-R) 0 (-R) + HIntegral ffin (-R) 0 R +
        VIntegral fdiff R (-R) R + VIntegral ffin (-R) (-R) R) (VIntegral fg (-δ) (-R) R)
      have t2 := norm_add_le (HIntegral fdiff 0 R (-R) - HIntegral fdiff 0 R R +
        HIntegral fg (-δ) 0 (-R) - HIntegral fg (-δ) 0 R -
        HIntegral ffin (-R) 0 (-R) + HIntegral ffin (-R) 0 R +
        VIntegral fdiff R (-R) R) (VIntegral ffin (-R) (-R) R)
      have t3 := norm_add_le (HIntegral fdiff 0 R (-R) - HIntegral fdiff 0 R R +
        HIntegral fg (-δ) 0 (-R) - HIntegral fg (-δ) 0 R -
        HIntegral ffin (-R) 0 (-R) + HIntegral ffin (-R) 0 R) (VIntegral fdiff R (-R) R)
      have t4 := norm_add_le (HIntegral fdiff 0 R (-R) - HIntegral fdiff 0 R R +
        HIntegral fg (-δ) 0 (-R) - HIntegral fg (-δ) 0 R -
        HIntegral ffin (-R) 0 (-R)) (HIntegral ffin (-R) 0 R)
      have t5 := norm_sub_le (HIntegral fdiff 0 R (-R) - HIntegral fdiff 0 R R +
        HIntegral fg (-δ) 0 (-R) - HIntegral fg (-δ) 0 R) (HIntegral ffin (-R) 0 (-R))
      have t6 := norm_sub_le (HIntegral fdiff 0 R (-R) - HIntegral fdiff 0 R R +
        HIntegral fg (-δ) 0 (-R)) (HIntegral fg (-δ) 0 R)
      have t7 := norm_add_le (HIntegral fdiff 0 R (-R) - HIntegral fdiff 0 R R) (HIntegral fg (-δ) 0 (-R))
      have t8 := norm_sub_le (HIntegral fdiff 0 R (-R)) (HIntegral fdiff 0 R R)
      linarith
    have hsumR : 3 / R + 3 / R + 6 / R + 6 / R + 6 / R + 6 / R = 30 / R := by ring
    have hsumN : 3 / (N : ℝ) + 3 / (N : ℝ) + 6 / (N : ℝ) = 12 / (N : ℝ) := by ring
    have hsumM : 3 * M / (R * Real.log (N : ℝ)) + 3 * M / (R * Real.log (N : ℝ)) =
        6 * M / (R * Real.log (N : ℝ)) := by ring
    linarith
  have hinv_le : 1 / (2 * Real.pi) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  calc 1 / (2 * Real.pi) * ‖RectangleIntegral fdiff z₁ w₁‖
      ≤ (1 / 6) * (30 / R + 12 / (N : ℝ) + 2 * R * M * (1 / δ + 2 / R) * (N : ℝ) ^ (-δ) +
          6 * M / (R * Real.log (N : ℝ))) :=
        mul_le_mul hinv_le hrec_norm (norm_nonneg _) (by positivity)
    _ = 5 / R + 2 / (N : ℝ) + (1 / 3) * (M * R * (1 / δ + 2 / R) * (N : ℝ) ^ (-δ)) +
        M / (R * Real.log (N : ℝ)) := by ring
    _ ≤ 5 / R + 2 / (N : ℝ) + M * R * (1 / δ + 2 / R) * (N : ℝ) ^ (-δ) +
        M / (R * Real.log (N : ℝ)) := by
        have hterm_nn : 0 ≤ M * R * (1 / δ + 2 / R) * (N : ℝ) ^ (-δ) := by positivity
        linarith

/-- Non-vacuity witness for `T3D_MR_SmallFreqPart2`. -/
example : ‖(0 : ℂ) - ∑ n ∈ Finset.Icc (1 : ℕ) 2, (0 : ℂ) / (n : ℂ)‖ ≤
    5 / (2 : ℝ) + 2 / (2 : ℝ) + 1 * 2 * (1 / (1 / 4 : ℝ) + 2 / 2) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) +
    1 / (2 * Real.log (2 : ℝ)) :=
  rect_newman_zagier (a := fun _ => 0) (fun _ => by simp) (g := fun _ => 0)
    (R := 2) (δ := 1 / 4) (M := 1) le_rfl (by norm_num) le_rfl le_rfl
    (differentiableOn_const 0) (fun _ _ => by simp)
    (fun _ _ => by unfold LSeries LSeries.term; simp) le_rfl

end HardGapBarrier1.ShellLowerBound
