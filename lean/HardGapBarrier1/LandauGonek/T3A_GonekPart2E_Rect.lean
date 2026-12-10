/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_GonekPart2B_Horiz
import HardGapBarrier1.LandauGonek.T3A_GonekPart2D_VertZeta
import FormalMath.Zeta23.Analytic.RectangleLogDeriv
import FormalMath.Zeta23.WeilEF.GoodHeights
import FormalMath.Zeta23.RvM.NcountWindow

/-!
# Track 3A — Landau–Gonek Part 2E: Zero Sum & Rectangle Contour Decomposition

Unconditional 100%-Pure-Mathlib argument-principle contour setup on `[1 - c, c] × [T₁, T₂]`:
- `zeroSum T₁ T₂ f`: multiplicity-weighted sum `∑_{T₁ < γ ≤ T₂} m_ρ · f(ρ)`.
- `rectangle_zero_sum_eq`: weighted argument principle via `Zeta23.Analytic.rectangleIntegral'_mul_logDeriv`.
- `rectangle_decomp_vertical`: combined vertical `Γℝ` and `ζ'/ζ` contour bound on `Re s = c, 1 - c`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset Set

namespace HardGapBarrier1.LandauGonek

noncomputable section

/-! ## 1. Multiplicity-Weighted Zero Sum on `(T₁, T₂]` -/

/-- Multiplicity-weighted sum over nontrivial zeros `ρ` of `riemannZeta` with `T₁ < ρ.im ≤ T₂`. -/
def zeroSum (T₁ T₂ : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∑ᶠ ρ ∈ Zeta23.zerosIn T₁ T₂, (Zeta23.zeroMult ρ : ℂ) * f ρ

lemma zeroSum_eq_sum (T₁ T₂ : ℝ) (f : ℂ → ℂ) :
    zeroSum T₁ T₂ f = ∑ ρ ∈ (Zeta23.zerosIn_finite T₁ T₂).toFinset, (Zeta23.zeroMult ρ : ℂ) * f ρ :=
  finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂)

lemma zeroSum_add {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) (f : ℂ → ℂ) :
    zeroSum a c f = zeroSum a b f + zeroSum b c f := by
  unfold zeroSum
  rw [Zeta23.zerosIn_union h1 h2]
  refine finsum_mem_union ?_ (Zeta23.zerosIn_finite a b) (Zeta23.zerosIn_finite b c)
  rw [Set.disjoint_left]
  rintro ρ ⟨_, _, hb⟩ ⟨_, ha, _⟩
  exact absurd hb (not_le.2 ha)

lemma norm_zeroSum_le_Ncount {T₁ T₂ M : ℝ} {f : ℂ → ℂ} (_hM : 0 ≤ M)
    (hf : ∀ ρ ∈ Zeta23.zerosIn T₁ T₂, ‖f ρ‖ ≤ M) :
    ‖zeroSum T₁ T₂ f‖ ≤ (Zeta23.Ncount T₁ T₂ : ℝ) * M := by
  rw [zeroSum_eq_sum, Zeta23.Ncount,
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂)]
  push_cast
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hf ρ ((Zeta23.zerosIn_finite T₁ T₂).mem_toFinset.mp hρ))
    (Nat.cast_nonneg _)

/-! ## 2. Weighted Argument Principle on `[1 - c, c] × [T₁, T₂]` -/

lemma completedRiemannZeta_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  have hmul := (Zeta23.WeilEF.completedZeta_eventuallyEq_mul hs0).eq_of_nhds
  rw [hmul]
  exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs0) (riemannZeta_ne_zero_of_one_le_re hs)

lemma completedRiemannZeta_ne_zero_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) :
    completedRiemannZeta s ≠ 0 := by
  rw [← completedRiemannZeta_one_sub]
  exact completedRiemannZeta_ne_zero_of_one_le_re (by simp; linarith)

lemma rectangle_zero_sum_eq {x T₁ T₂ : ℝ} (hx : 1 < x) (hT₁ : 7 ≤ T₁) (hT : T₁ ≤ T₂)
    (hzf₁ : ∀ s : ℂ, (s.im = T₁ ∨ s.im = -T₁) → 1 / 2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0)
    (hzf₂ : ∀ s : ℂ, (s.im = T₂ ∨ s.im = -T₂) → 1 / 2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0) :
    let c := gonekC x
    RectangleIntegral' (fun s => xPow x s * logDeriv completedRiemannZeta s)
      (((1 - c : ℝ) : ℂ) + (T₁ : ℂ) * I) ((c : ℂ) + (T₂ : ℂ) * I) =
      zeroSum T₁ T₂ (xPow x) := by
  intro c
  have hc1 : 1 < c := gonekC_gt_one hx
  have hc2 : c < 3 / 2 := gonekC_lt_three_halves hx
  set z : ℂ := ((1 - c : ℝ) : ℂ) + (T₁ : ℂ) * I
  set w : ℂ := (c : ℂ) + (T₂ : ℂ) * I
  have hzre : z.re = 1 - c := by simp [z]
  have hzim : z.im = T₁ := by simp [z]
  have hwre : w.re = c := by simp [w]
  have hwim : w.im = T₂ := by simp [w]
  have hre : z.re ≤ w.re := by linarith
  have him : z.im ≤ w.im := by linarith
  -- Analyticity of completedRiemannZeta on Rectangle z w (since Im s ≥ T₁ ≥ 7 > 0 avoids 0, 1)
  have hf_an : AnalyticOnNhd ℂ completedRiemannZeta (Rectangle z w) := fun s hs => by
    have hs_im : T₁ ≤ s.im := by
      have := hs.2; rw [Set.uIcc_of_le him, hzim] at this; exact this.1
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs_im; simp at hs_im; linarith
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs_im; simp at hs_im; linarith
    have hopen : IsOpen ({(0 : ℂ), (1 : ℂ)}ᶜ : Set ℂ) :=
      (isClosed_singleton.union isClosed_singleton).isOpen_compl
    refine DifferentiableOn.analyticAt (s := ({(0 : ℂ), (1 : ℂ)}ᶜ : Set ℂ))
      (fun u hu => (differentiableAt_completedZeta (fun h => hu (Or.inl h))
        (fun h => hu (Or.inr h))).differentiableWithinAt)
      (hopen.mem_nhds ?_)
    rintro (rfl | rfl)
    · exact hs0 rfl
    · exact hs1 rfl
  have hg_an : AnalyticOnNhd ℂ (xPow x) (Rectangle z w) :=
    fun s _ => (differentiable_xPow x).analyticAt s
  -- Nonvanishing on border
  have hhoriz_ne : ∀ {T : ℝ} (hT0 : 7 ≤ T)
      (hzf : ∀ s : ℂ, (s.im = T ∨ s.im = -T) → 1 / 2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0)
      {s : ℂ}, s.im = T → 1 - c ≤ s.re → s.re ≤ c → completedRiemannZeta s ≠ 0 := by
    intro T _ hzf s hsim hlo hhi
    by_cases hhalf : 1 / 2 ≤ s.re
    · have hmul := (Zeta23.WeilEF.completedZeta_eventuallyEq_mul (by linarith : 0 < s.re)).eq_of_nhds
      rw [hmul]
      exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
        (hzf s (Or.inl hsim) hhalf (by linarith))
    · push Not at hhalf
      rw [← completedRiemannZeta_one_sub]
      have h1s_re : 1 / 2 ≤ (1 - s).re := by simp; linarith
      have h1s_re2 : (1 - s).re ≤ 2 := by simp; linarith
      have h1s_im : (1 - s).im = -T := by simp [hsim]
      have hmul := (Zeta23.WeilEF.completedZeta_eventuallyEq_mul (by linarith : 0 < (1 - s).re)).eq_of_nhds
      rw [hmul]
      exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
        (hzf (1 - s) (Or.inr h1s_im) h1s_re h1s_re2)
  have hborder : ∀ s ∈ RectangleBorder z w, completedRiemannZeta s ≠ 0 := by
    intro s hs
    rcases hs with ((⟨hre_m, him_eq⟩ | ⟨hre_eq, _⟩) | ⟨hre_m, him_eq⟩) | ⟨hre_eq, _⟩
    · rw [Set.uIcc_of_le hre, hzre, hwre] at hre_m
      exact hhoriz_ne hT₁ hzf₁ (him_eq.trans hzim) hre_m.1 hre_m.2
    · exact completedRiemannZeta_ne_zero_of_re_le_zero (by linarith [Set.mem_singleton_iff.mp hre_eq, hzre])
    · rw [Set.uIcc_of_le hre, hzre, hwre] at hre_m
      exact hhoriz_ne (by linarith) hzf₂ (him_eq.trans hwim) hre_m.1 hre_m.2
    · exact completedRiemannZeta_ne_zero_of_one_le_re (by linarith [Set.mem_singleton_iff.mp hre_eq, hwre])
  -- Zero set inside Rectangle z w is exactly (Zeta23.zerosIn_finite T₁ T₂).toFinset
  set Z : Finset ℂ := (Zeta23.zerosIn_finite T₁ T₂).toFinset
  have hZsub : (Z : Set ℂ) ⊆ Rectangle z w := fun ρ hρ => by
    obtain ⟨⟨_, h0, h1⟩, hlo, hhi⟩ := (Zeta23.zerosIn_finite T₁ T₂).mem_toFinset.mp hρ
    exact ⟨by rw [Set.uIcc_of_le hre, hzre, hwre]; exact ⟨by linarith, by linarith⟩,
      by rw [Set.uIcc_of_le him, hzim, hwim]; exact ⟨hlo.le, hhi⟩⟩
  have hZ : ∀ s ∈ Rectangle z w, completedRiemannZeta s = 0 ↔ s ∈ Z := fun s hs => by
    have hre_s : 1 - c ≤ s.re ∧ s.re ≤ c := by
      have := hs.1; rw [Set.uIcc_of_le hre, hzre, hwre] at this; exact this
    have him_s : T₁ ≤ s.im ∧ s.im ≤ T₂ := by
      have := hs.2; rw [Set.uIcc_of_le him, hzim, hwim] at this; exact this
    rw [(Zeta23.zerosIn_finite T₁ T₂).mem_toFinset]
    constructor
    · intro h0
      have hs0 : 0 < s.re := by
        by_contra hle; push Not at hle
        exact completedRiemannZeta_ne_zero_of_re_le_zero hle h0
      have hs1 : s.re < 1 := by
        by_contra hge; push Not at hge
        exact completedRiemannZeta_ne_zero_of_one_le_re hge h0
      have hnt : Zeta23.IsNontrivialZero s :=
        (Zeta23.WeilEF.completedZeta_zeros_strip hs0 hs1).1.mp h0
      have hneT₁ : s.im ≠ T₁ := fun heq =>
        hhoriz_ne hT₁ hzf₁ heq hre_s.1 hre_s.2 h0
      exact ⟨hnt, lt_of_le_of_ne him_s.1 (Ne.symm hneT₁), him_s.2⟩
    · rintro ⟨hnt, _, _⟩
      exact (Zeta23.WeilEF.completedZeta_zeros_strip hnt.2.1 hnt.2.2).1.mpr hnt
  have hres := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv hre him hf_an hg_an hborder Z hZ hZsub
  rw [hres, zeroSum_eq_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨⟨_, h0, h1⟩, _, _⟩ := (Zeta23.zerosIn_finite T₁ T₂).mem_toFinset.mp hρ
  have hord := (Zeta23.WeilEF.completedZeta_zeros_strip h0 h1).2
  congr 1
  simp only [analyticOrderNatAt, Zeta23.zeroMult, hord]

/-! ## 3. Vertical Side Decomposition & Main Landau–Gonek Theorem -/

lemma rectangle_decomp_vertical {x T₁ T₂ : ℝ} (hx : 1 < x) (hT₁ : 7 ≤ T₁) (hT : T₁ ≤ T₂)
    (hT3 : T₂ ≤ 3 * T₁) :
    let c := gonekC x
    ‖VIntegral' (fun s => xPow x s * logDeriv completedRiemannZeta s) c T₁ T₂ -
      VIntegral' (fun s => xPow x s * logDeriv completedRiemannZeta s) (1 - c) T₁ T₂ +
      (((T₂ - T₁ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ)‖ ≤
      20000 * (x * Real.log (2 * x) * Real.log (Real.log (3 * x)) + x * (2 + Real.log x) +
        Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x)) +
      100 * (x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x)) +
      50 * (2 + Real.log x) := by
  intro c
  have hc1 : 1 < c := gonekC_gt_one hx
  have hc2 : c < 3 / 2 := gonekC_lt_three_halves hx
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hV_simp : ∀ (f : ℂ → ℂ) (σ : ℝ),
      VIntegral' f σ T₁ T₂ = (1 / (2 * Real.pi : ℂ)) * ∫ t in T₁..T₂, f ((σ : ℂ) + (t : ℂ) * I) := fun f σ => by
    unfold VIntegral' VIntegral
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc]
    congr 1; field_simp
  rw [hV_simp, hV_simp]
  -- Continuity helper for splitting right and left vertical integrals
  have hcont_xPow : ∀ σ : ℝ, Continuous (fun t : ℝ => xPow x ((σ : ℂ) + (t : ℂ) * I)) := fun σ =>
    (differentiable_xPow x).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hcont_G : ∀ s : ℂ, 0 < s.re → ContinuousAt (logDeriv Complex.Gammaℝ) s := fun s hs => by
    have han := Zeta23.WeilEF.analyticAt_Gammaℝ hs
    have hld : ContinuousAt (fun z => deriv Complex.Gammaℝ z / Complex.Gammaℝ z) s :=
      han.deriv.continuousAt.div han.continuousAt (Complex.Gammaℝ_ne_zero_of_re_pos hs)
    exact hld.congr (Filter.Eventually.of_forall fun z => by simp [logDeriv_apply])
  have hcont_Z : ∀ s : ℂ, 1 < s.re → ContinuousAt (logDeriv riemannZeta) s := fun s hs => by
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
    have han := Zeta23.WeilEF.analyticAt_riemannZeta hs1
    have hld : ContinuousAt (fun z => deriv riemannZeta z / riemannZeta z) s :=
      han.deriv.continuousAt.div han.continuousAt (riemannZeta_ne_zero_of_one_le_re hs.le)
    exact hld.congr (Filter.Eventually.of_forall fun z => by simp [logDeriv_apply])
  have hint_Rp : IntervalIntegrable (fun t : ℝ => xPow x ((c : ℂ) + (t : ℂ) * I) *
      logDeriv Complex.Gammaℝ ((c : ℂ) + (t : ℂ) * I)) MeasureTheory.volume T₁ T₂ :=
    ((hcont_xPow c).mul (continuous_iff_continuousAt.mpr fun t =>
      (hcont_G _ (by simp; linarith)).comp_of_eq
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt rfl)).intervalIntegrable _ _
  have hint_Rz : IntervalIntegrable (fun t : ℝ => xPow x ((c : ℂ) + (t : ℂ) * I) *
      logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) MeasureTheory.volume T₁ T₂ :=
    ((hcont_xPow c).mul (continuous_iff_continuousAt.mpr fun t =>
      (hcont_Z _ (by simp; linarith)).comp_of_eq
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt rfl)).intervalIntegrable _ _
  have hint_Lp : IntervalIntegrable (fun t : ℝ => xPow x ((1 - c : ℂ) + (t : ℂ) * I) *
      logDeriv Complex.Gammaℝ ((c : ℂ) - (t : ℂ) * I)) MeasureTheory.volume T₁ T₂ :=
    ((by simpa [Complex.ofReal_sub, Complex.ofReal_one] using hcont_xPow (1 - c) :
        Continuous (fun t : ℝ => xPow x ((1 - c : ℂ) + (t : ℂ) * I))).mul (continuous_iff_continuousAt.mpr fun t =>
      (hcont_G _ (by simp; linarith)).comp_of_eq
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt rfl)).intervalIntegrable _ _
  have hint_Lz : IntervalIntegrable (fun t : ℝ => xPow x ((1 - c : ℂ) + (t : ℂ) * I) *
      logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I)) MeasureTheory.volume T₁ T₂ :=
    ((by simpa [Complex.ofReal_sub, Complex.ofReal_one] using hcont_xPow (1 - c) :
        Continuous (fun t : ℝ => xPow x ((1 - c : ℂ) + (t : ℂ) * I))).mul (continuous_iff_continuousAt.mpr fun t =>
      (hcont_Z _ (by simp; linarith)).comp_of_eq
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt rfl)).intervalIntegrable _ _
  have hRight : (∫ t in T₁..T₂, xPow x ((c : ℂ) + (t : ℂ) * I) *
      logDeriv completedRiemannZeta ((c : ℂ) + (t : ℂ) * I)) =
      (∫ t in T₁..T₂, xPow x ((c : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((c : ℂ) + (t : ℂ) * I)) +
      (∫ t in T₁..T₂, xPow x ((c : ℂ) + (t : ℂ) * I) * logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add hint_Rp hint_Rz]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc1]
    rw [Zeta23.WeilEF.logDeriv_completedZeta _ (fun h => by rw [h] at hre; simp at hre)
      (riemannZeta_ne_zero_of_one_le_re hre.le) (by linarith), mul_add]
  have hLeft : -(∫ t in T₁..T₂, xPow x (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
      logDeriv completedRiemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) =
      (∫ t in T₁..T₂, xPow x ((1 - c : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((c : ℂ) - (t : ℂ) * I)) +
      (∫ t in T₁..T₂, xPow x ((1 - c : ℂ) + (t : ℂ) * I) * logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I)) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hint_Lp hint_Lz]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1sub : (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) = 1 - ((c : ℂ) - (t : ℂ) * I) := by push_cast; ring
    have hre : 1 < ((c : ℂ) - (t : ℂ) * I).re := by simp [hc1]
    have hne0 : (c : ℂ) - (t : ℂ) * I ≠ 0 := fun h => by rw [h] at hre; simp at hre; linarith
    have hne1 : (c : ℂ) - (t : ℂ) * I ≠ 1 := fun h => by rw [h] at hre; simp at hre
    rw [h1sub, Zeta23.WeilEF.logDeriv_completedZeta_one_sub _ hne0 hne1,
      Zeta23.WeilEF.logDeriv_completedZeta _ hne1 (riemannZeta_ne_zero_of_one_le_re hre.le) (by linarith)]
    have h1c : 1 - ((c : ℂ) - (t : ℂ) * I) = (1 - c : ℂ) + (t : ℂ) * I := by ring
    rw [h1c]; ring
  set ZRight := (1 / (2 * Real.pi : ℂ)) * (∫ t in T₁..T₂, xPow x ((c : ℂ) + (t : ℂ) * I) *
      logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) +
      (((T₂ - T₁ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ)
  set GRight := (1 / (2 * Real.pi : ℂ)) * (∫ t in T₁..T₂, xPow x ((c : ℂ) + (t : ℂ) * I) *
      logDeriv Complex.Gammaℝ ((c : ℂ) + (t : ℂ) * I))
  set GLeft := (1 / (2 * Real.pi : ℂ)) * (∫ t in T₁..T₂, xPow x ((1 - c : ℂ) + (t : ℂ) * I) *
      logDeriv Complex.Gammaℝ ((c : ℂ) - (t : ℂ) * I))
  set ZLeft := (1 / (2 * Real.pi : ℂ)) * (∫ t in T₁..T₂, xPow x ((1 - c : ℂ) + (t : ℂ) * I) *
      logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I))
  have hsum_eq : (1 / (2 * Real.pi : ℂ)) * (∫ t in T₁..T₂, xPow x ((c : ℂ) + (t : ℂ) * I) *
      logDeriv completedRiemannZeta ((c : ℂ) + (t : ℂ) * I)) -
      (1 / (2 * Real.pi : ℂ)) * (∫ t in T₁..T₂, xPow x (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
      logDeriv completedRiemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) +
      (((T₂ - T₁ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ) = ZRight + GRight + GLeft + ZLeft := by
    have hL' : -((1 / (2 * Real.pi : ℂ)) * (∫ t in T₁..T₂, xPow x (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
        logDeriv completedRiemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I))) = GLeft + ZLeft := by
      rw [← mul_neg, hLeft]; simp only [GLeft, ZLeft]; ring
    rw [hRight]; linear_combination hL'
  rw [hsum_eq]
  have hpi6 : ‖(1 / (2 * Real.pi : ℂ))‖ ≤ 1 / 6 := by
    rw [norm_div, norm_one, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have hZR := vertical_zeta_right_bound hx hT
  have ⟨hGR0, hGL0⟩ := vertical_gamma_bounds hx hT₁ hT hT3
  have hZL0 := vertical_zeta_left_bound hx hT
  have hGR : ‖GRight‖ ≤ 50 * (x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x)) := by
    rw [norm_mul]
    have hm := mul_le_mul hpi6 hGR0 (norm_nonneg _) (by positivity)
    have hnn : 0 ≤ x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x) := by
      have : 0 ≤ Real.log T₂ := Real.log_nonneg (by linarith)
      have : 0 ≤ min (T₂ - T₁) (1 / Real.log x) := le_min (by linarith) (div_nonneg zero_le_one (Real.log_pos hx).le)
      positivity
    linarith
  have hGL : ‖GLeft‖ ≤ 50 * (x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x)) := by
    rw [norm_mul]
    have hm := mul_le_mul hpi6 hGL0 (norm_nonneg _) (by positivity)
    have hnn : 0 ≤ x * Real.log T₂ + Real.log T₂ * min (T₂ - T₁) (1 / Real.log x) := by
      have : 0 ≤ Real.log T₂ := Real.log_nonneg (by linarith)
      have : 0 ≤ min (T₂ - T₁) (1 / Real.log x) := le_min (by linarith) (div_nonneg zero_le_one (Real.log_pos hx).le)
      positivity
    linarith
  have hZL : ‖ZLeft‖ ≤ 50 * (2 + Real.log x) := by
    rw [norm_mul]
    have hm := mul_le_mul hpi6 hZL0 (norm_nonneg _) (by positivity)
    linarith [Real.log_pos hx]
  have htri : ‖ZRight + GRight + GLeft + ZLeft‖ ≤ ‖ZRight‖ + ‖GRight‖ + ‖GLeft‖ + ‖ZLeft‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `zeroSum_add` on `10 ≤ 15 ≤ 20`. -/
example (f : ℂ → ℂ) : zeroSum 10 20 f = zeroSum 10 15 f + zeroSum 15 20 f :=
  zeroSum_add (by norm_num) (by norm_num) f

end HardGapBarrier1.LandauGonek
