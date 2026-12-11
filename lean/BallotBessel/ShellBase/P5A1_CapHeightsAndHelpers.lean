/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P1_DefsAndTheta
import BallotBessel.ShellBase.P2B_SubMicroscopicINeg
import BallotBessel.ShellBase.P3A_KernelAndMoebius
import HardGapBarrier1.HarperComb.T3B_PointwiseLittlewood
import HardGapBarrier1.HadamardBFH.T2A_HadamardShift

/-!
# Pure-Mathlib Formalization — Part 5A1: Good Cap Heights, Pointwise Strip Bounds & Analytical Helpers

Proves (100% pure-Mathlib, zero `sorry`, zero unformalized analytic assumptions):
1. `exists_mem_E_gap_in_subinterval`: existence of a good horizontal cap height `u ∈ [a, b] ∩ E_gap δ_gap T`
   whenever `b - a ≥ T / 10` and `HardGap δ_gap T` holds (`T ≥ exp 10`).
2. `norm_inv_riemannZeta_le_one_add_inv`: elementary Dirichlet-series bound
   `‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1)` for all `1 < s.re`.
3. `pointwise_inv_zeta_E_gap_all_strip`: uniform bound `‖ζ(1/2 + α + i u)⁻¹‖ ≤ T ^ (1 / 16)`
   for ALL `α ∈ [0, 3/4]` and `u ∈ E_gap δ_gap T` (`T ≥ T_cap(δ_gap)`).
4. `minkowski_l2_intervalIntegral`: compact 2D Minkowski integral inequality in `L²`.
5. `integral_exp_neg_mul_rpow_neg_half_le`: elementary bound
   `∫ α in η..R, exp(-a * α) * α^(-1/2) ≤ 3 / √a` for `a > 0`, `0 < η ≤ R`.
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators ArithmeticFunction Topology
open Real Complex MeasureTheory Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Elementary `L²` Minkowski & Exponential–Power Integral Helpers -/

/-- Elementary Cauchy–Schwarz inequality for continuous nonnegative functions on `[c, d]`. -/
lemma integral_mul_le_sqrt_mul_sqrt {c d : ℝ} (hcd : c ≤ d) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc c d)) (hg₂ : ContinuousOn g₂ (Set.Icc c d))
    (_h1nn : ∀ t ∈ Set.Icc c d, 0 ≤ g₁ t) (_h2nn : ∀ t ∈ Set.Icc c d, 0 ≤ g₂ t) :
    ∫ t in c..d, g₁ t * g₂ t ≤
      Real.sqrt (∫ t in c..d, g₁ t ^ 2) * Real.sqrt (∫ t in c..d, g₂ t ^ 2) := by
  set A : ℝ := ∫ t in c..d, g₁ t ^ 2
  set B : ℝ := ∫ t in c..d, g₂ t ^ 2
  have hi1 : IntervalIntegrable (fun t => g₁ t ^ 2) volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hg₁.pow 2).integrableOn_Icc
  have hi2 : IntervalIntegrable (fun t => g₂ t ^ 2) volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hg₂.pow 2).integrableOn_Icc
  have hi12 : IntervalIntegrable (fun t => g₁ t * g₂ t) volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hg₁.mul hg₂).integrableOn_Icc
  have hAnn : 0 ≤ A := intervalIntegral.integral_nonneg hcd fun t _ => sq_nonneg _
  have hBnn : 0 ≤ B := intervalIntegral.integral_nonneg hcd fun t _ => sq_nonneg _
  have hAM : ∀ s : ℝ, 0 < s → ∫ t in c..d, g₁ t * g₂ t ≤ (s * A + s⁻¹ * B) / 2 := fun s hs => by
    have hpt : ∀ t ∈ Set.Icc c d, g₁ t * g₂ t ≤ (s * g₁ t ^ 2 + s⁻¹ * g₂ t ^ 2) / 2 := fun t _ => by
      have hsq : 0 ≤ (Real.sqrt s * g₁ t - Real.sqrt s⁻¹ * g₂ t) ^ 2 := sq_nonneg _
      have hs1 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      have hs2 : Real.sqrt s⁻¹ ^ 2 = s⁻¹ := Real.sq_sqrt (inv_pos.mpr hs).le
      have hs12 : Real.sqrt s * Real.sqrt s⁻¹ = 1 := by
        rw [← Real.sqrt_mul hs.le, mul_inv_cancel₀ hs.ne', Real.sqrt_one]
      have hexp : (Real.sqrt s * g₁ t - Real.sqrt s⁻¹ * g₂ t) ^ 2 =
          s * g₁ t ^ 2 - 2 * (g₁ t * g₂ t) + s⁻¹ * g₂ t ^ 2 := by
        linear_combination g₁ t ^ 2 * hs1 + g₂ t ^ 2 * hs2 - 2 * g₁ t * g₂ t * hs12
      linarith
    have hmono := intervalIntegral.integral_mono_on hcd hi12
      (((hi1.const_mul s).add (hi2.const_mul s⁻¹)).div_const 2) hpt
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hi1.const_mul s) (hi2.const_mul s⁻¹),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hlt; push Not at hlt
    set I : ℝ := ∫ t in c..d, g₁ t * g₂ t
    have h1 := hAM ((B + 1) / I) (by positivity)
    rw [hA0, mul_zero, zero_add] at h1
    have h2 : ((B + 1) / I)⁻¹ * B / 2 = I * (B / (2 * (B + 1))) := by
      field_simp [hlt.ne', (by linarith : B + 1 ≠ 0)]
    rw [h2] at h1
    have hfrac : B / (2 * (B + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      by_contra hlt; push Not at hlt
      set I : ℝ := ∫ t in c..d, g₁ t * g₂ t
      have h1 := hAM (I / (A + 1)) (by positivity)
      rw [hB0, mul_zero, add_zero] at h1
      have h2 : I / (A + 1) * A / 2 = I * (A / (2 * (A + 1))) := by
        field_simp [(by linarith : A + 1 ≠ 0)]
      rw [h2] at h1
      have hfrac : A / (2 * (A + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
      nlinarith
    · have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hBnn (Ne.symm hB0)
      have h1 := hAM (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBpos hApos))
      have hval : (Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B) / 2 = Real.sqrt A * Real.sqrt B := by
        rw [Real.sqrt_div hBpos.le, inv_div]
        have hsqA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
        have hsqB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
        field_simp [hsqA, hsqB]
        nlinarith [Real.sq_sqrt hApos.le, Real.sq_sqrt hBpos.le]
      exact h1.trans_eq hval

set_option maxHeartbeats 800000 in
/-- **Compact 2D Minkowski Integral Inequality in `L²`:**
For `a ≤ b`, `c ≤ d`, and `F : ℝ × ℝ → ℂ` continuous on `[a, b] × [c, d]`:
`∫ t in c..d, ‖∫ σ in a..b, F (σ, t)‖² ≤ (∫ σ in a..b, √(∫ t in c..d, ‖F (σ, t)‖²))²`. -/
theorem minkowski_l2_intervalIntegral {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℂ} (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    ∫ t in c..d, ‖∫ σ in a..b, F (σ, t)‖ ^ 2 ≤
      (∫ σ in a..b, Real.sqrt (∫ t in c..d, ‖F (σ, t)‖ ^ 2)) ^ 2 := by
  let g : ℝ → ℝ → ℝ := fun σ t => ‖F (σ, t)‖
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) := hF.norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM (a, c) ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩)
  -- Integrability directly from Fubini on compact `[a, b] × [c, d]` (zero dominated-convergence overhead!)
  set μA : Measure ℝ := volume.restrict (Set.Ioc a b)
  set μC : Measure ℝ := volume.restrict (Set.Ioc c d)
  have hμA_fin : IsFiniteMeasure μA := ⟨by simp [μA, Real.volume_Ioc]⟩
  have hμC_fin : IsFiniteMeasure μC := ⟨by simp [μC, Real.volume_Ioc]⟩
  have hF_int : Integrable F (μA.prod μC) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hF_int_t : Integrable (fun t : ℝ => ∫ σ in a..b, F (σ, t)) μC :=
    hF_int.integral_prod_right.congr (Eventually.of_forall fun t => (intervalIntegral.integral_of_le hab).symm)
  have hLHS_int : IntervalIntegrable (fun t : ℝ => ‖∫ σ in a..b, F (σ, t)‖ ^ 2) volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    refine (integrable_const ((M * (b - a)) ^ 2) : Integrable (fun _ : ℝ => (M * (b - a)) ^ 2) μC).mono'
      (hF_int_t.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbd : ‖∫ σ in a..b, F (σ, t)‖ ≤ M * (b - a) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun σ => F (σ, t)) (C := M) fun σ hσ => by
          rw [Set.uIoc_of_le hab] at hσ
          exact hM (σ, t) ⟨Set.Ioc_subset_Icc_self hσ, Set.Ioc_subset_Icc_self ht⟩
      rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hg_int_t : Integrable (fun t : ℝ => ∫ σ in a..b, g σ t) μC :=
    hF_int.norm.integral_prod_right.congr (Eventually.of_forall fun t => (intervalIntegral.integral_of_le hab).symm)
  have hR_int : IntervalIntegrable (fun t : ℝ => (∫ σ in a..b, g σ t) ^ 2) volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    refine (integrable_const ((M * (b - a)) ^ 2) : Integrable (fun _ : ℝ => (M * (b - a)) ^ 2) μC).mono'
      (hg_int_t.aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbd : |∫ σ in a..b, g σ t| ≤ M * (b - a) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun σ => g σ t) (C := M) fun σ hσ => by
          rw [Set.uIoc_of_le hab] at hσ
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact hM (σ, t) ⟨Set.Ioc_subset_Icc_self hσ, Set.Ioc_subset_Icc_self ht⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hS_int : Integrable (fun σ : ℝ => Real.sqrt (∫ t in c..d, g σ t ^ 2)) μA := by
    have hsq_int : Integrable (fun p : ℝ × ℝ => g p.1 p.2 ^ 2) (μA.prod μC) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact ((hg_cont.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have h1 : Integrable (fun σ : ℝ => ∫ t in c..d, g σ t ^ 2) μA :=
      hsq_int.integral_prod_left.congr (Eventually.of_forall fun σ => (intervalIntegral.integral_of_le hcd).symm)
    refine (integrable_const (Real.sqrt (M ^ 2 * (d - c))) : Integrable (fun _ : ℝ => Real.sqrt (M ^ 2 * (d - c))) μA).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable h1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hbd : ∫ t in c..d, g σ t ^ 2 ≤ M ^ 2 * (d - c) := by
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
        (f := fun t => g σ t ^ 2) (C := M ^ 2) fun t ht => by
          rw [Set.uIoc_of_le hcd] at ht
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hM (σ, t) ⟨Set.Ioc_subset_Icc_self hσ, Set.Ioc_subset_Icc_self ht⟩) 2
      rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hcd fun _ _ => sq_nonneg _),
          abs_of_nonneg (sub_nonneg.mpr hcd)] at h2
      exact h2
    exact Real.sqrt_le_sqrt hbd
  -- Step 1: `‖∫_a^b F(σ,t)‖² ≤ (∫_a^b g(σ,t))²`
  have hstep1 : ∫ t in c..d, ‖∫ σ in a..b, F (σ, t)‖ ^ 2 ≤ ∫ t in c..d, (∫ σ in a..b, g σ t) ^ 2 :=
    intervalIntegral.integral_mono_on hcd hLHS_int hR_int
      fun t _ => pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm hab) 2
  -- Step 2: Expand `(∫ σ, g σ t)² = ∫ σ₁, ∫ σ₂, g σ₁ t * g σ₂ t` and swap by Fubini!
  let H : ℝ × ℝ × ℝ → ℝ := fun p => g p.2.1 p.1 * g p.2.2 p.1
  have hH_cont : ContinuousOn H (Set.Icc c d ×ˢ (Set.Icc a b ×ˢ Set.Icc a b)) :=
    (hg_cont.comp (((continuous_fst.comp continuous_snd).prodMk continuous_fst).continuousOn
      (s := Set.Icc c d ×ˢ (Set.Icc a b ×ˢ Set.Icc a b)))
      fun _ hp => ⟨hp.2.1, hp.1⟩).mul
    (hg_cont.comp (((continuous_snd.comp continuous_snd).prodMk continuous_fst).continuousOn
      (s := Set.Icc c d ×ˢ (Set.Icc a b ×ˢ Set.Icc a b)))
      fun _ hp => ⟨hp.2.2, hp.1⟩)
  have hH_int : Integrable H (μC.prod (μA.prod μA)) := by
    rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact (hH_cont.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  have hsq_eq : ∀ t : ℝ, (∫ σ in a..b, g σ t) ^ 2 = ∫ q : ℝ × ℝ, H (t, q) ∂(μA.prod μA) := fun t => by
    rw [sq, intervalIntegral.integral_of_le hab,
        ← integral_prod_mul (μ := μA) (ν := μA) (f := fun σ => g σ t) (g := fun σ => g σ t)]
  have hstep2 : ∫ t in c..d, (∫ σ in a..b, g σ t) ^ 2 =
      ∫ q : ℝ × ℝ, (∫ t in c..d, g q.1 t * g q.2 t) ∂(μA.prod μA) := by
    rw [intervalIntegral.integral_of_le hcd]
    simp_rw [hsq_eq]
    rw [← MeasureTheory.integral_prod H hH_int, MeasureTheory.integral_prod_symm H hH_int]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [H]
    rw [intervalIntegral.integral_of_le hcd]
  -- Step 3: Apply Cauchy–Schwarz on each `q = (σ₁, σ₂) ∈ [a, b] × [a, b]`!
  let Sfn : ℝ → ℝ := fun σ => Real.sqrt (∫ t in c..d, g σ t ^ 2)
  have hS_prod : Integrable (fun q : ℝ × ℝ => Sfn q.1 * Sfn q.2) (μA.prod μA) := hS_int.mul_prod hS_int
  have hslice_g : ∀ σ ∈ Set.Icc a b, ContinuousOn (fun t : ℝ => g σ t) (Set.Icc c d) := fun σ hσ =>
    hg_cont.comp ((continuous_const.prodMk continuous_id).continuousOn (s := Set.Icc c d)) fun t ht => ⟨hσ, ht⟩
  have hstep3 : ∫ q : ℝ × ℝ, (∫ t in c..d, g q.1 t * g q.2 t) ∂(μA.prod μA) ≤
      ∫ q : ℝ × ℝ, Sfn q.1 * Sfn q.2 ∂(μA.prod μA) := by
    refine MeasureTheory.integral_mono_ae
      (hH_int.integral_prod_right.congr (Eventually.of_forall fun q => (intervalIntegral.integral_of_le hcd).symm))
      hS_prod ?_
    have hae : ∀ᵐ q : ℝ × ℝ ∂(μA.prod μA), q.1 ∈ Set.Icc a b ∧ q.2 ∈ Set.Icc a b := by
      rw [MeasureTheory.Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
      exact ⟨Set.Ioc_subset_Icc_self hq.1, Set.Ioc_subset_Icc_self hq.2⟩
    filter_upwards [hae] with q hq
    exact integral_mul_le_sqrt_mul_sqrt hcd (hslice_g q.1 hq.1) (hslice_g q.2 hq.2)
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  have hprod_S : ∫ q : ℝ × ℝ, Sfn q.1 * Sfn q.2 ∂(μA.prod μA) = (∫ σ in a..b, Sfn σ) ^ 2 := by
    rw [integral_prod_mul, sq, intervalIntegral.integral_of_le hab]
  exact hstep1.trans ((hstep2.trans_le hstep3).trans_eq hprod_S)

/-- Elementary upper bound `∫ α in η..R, exp (-a * α) * α^(-1/2) ≤ 3 / √a` for `a > 0`, `0 < η ≤ R`. -/
theorem integral_exp_neg_mul_rpow_neg_half_le {a η R : ℝ} (ha : 0 < a) (hη : 0 < η) (hηR : η ≤ R) :
    ∫ α in η..R, Real.exp (-a * α) * α ^ (-(1 / 2 : ℝ)) ≤ 3 / Real.sqrt a := by
  have hcont : ∀ {x y : ℝ}, 0 < x → x ≤ y →
      ContinuousOn (fun α : ℝ => Real.exp (-a * α) * α ^ (-(1 / 2 : ℝ))) (Set.Icc x y) := fun {x y} hx _ =>
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_id.rpow_const fun α hα => Or.inl (lt_of_lt_of_le hx hα.1).ne')
  have hlow : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ≤ 1 / a →
      ∫ α in x..y, Real.exp (-a * α) * α ^ (-(1 / 2 : ℝ)) ≤ 2 / Real.sqrt a := fun {x y} hx hxy hy => by
    have hrpow_c : ContinuousOn (fun α : ℝ => α ^ (-(1 / 2 : ℝ))) (Set.Icc x y) :=
      continuousOn_id.rpow_const fun α hα => Or.inl (lt_of_lt_of_le hx hα.1).ne'
    have h1 := intervalIntegral.integral_mono_on hxy
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hxy).mpr (hcont hx hxy).integrableOn_Icc)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hxy).mpr hrpow_c.integrableOn_Icc)
      fun α hα => by
        have hexp : Real.exp (-a * α) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hα.1])
        calc Real.exp (-a * α) * α ^ (-(1 / 2 : ℝ)) ≤ 1 * α ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (lt_of_lt_of_le hx hα.1).le _)
          _ = α ^ (-(1 / 2 : ℝ)) := one_mul _
    have hftc : ∫ α in x..y, α ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt y - 2 * Real.sqrt x := by
      have hd : ∀ α ∈ Set.uIcc x y, HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) (α ^ (-(1 / 2 : ℝ))) α := fun α hα => by
        rw [Set.uIcc_of_le hxy] at hα
        have hαpos : 0 < α := lt_of_lt_of_le hx hα.1
        have hder := (Real.hasDerivAt_sqrt hαpos.ne').const_mul 2
        refine hder.congr_deriv ?_
        rw [Real.rpow_neg hαpos.le, ← Real.sqrt_eq_rpow]
        field_simp [(Real.sqrt_pos.mpr hαpos).ne']
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr hrpow_c.integrableOn_Icc)
    have hsqy : Real.sqrt y ≤ 1 / Real.sqrt a := by
      calc Real.sqrt y ≤ Real.sqrt (1 / a) := Real.sqrt_le_sqrt hy
        _ = 1 / Real.sqrt a := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    linarith [Real.sqrt_nonneg x, show (2 : ℝ) * (1 / Real.sqrt a) = 2 / Real.sqrt a by ring]
  have hhigh : ∀ {x y : ℝ}, 1 / a ≤ x → x ≤ y →
      ∫ α in x..y, Real.exp (-a * α) * α ^ (-(1 / 2 : ℝ)) ≤ 1 / Real.sqrt a := fun {x y} hx hxy => by
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hexp_c : Continuous (fun α : ℝ => Real.exp (-a * α) * Real.sqrt a) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    have h1 := intervalIntegral.integral_mono_on hxy
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hxy).mpr (hcont hx_pos hxy).integrableOn_Icc)
      (hexp_c.intervalIntegrable x y)
      fun α hα => by
        have hα_pos : 0 < α := lt_of_lt_of_le hx_pos hα.1
        have hpow : α ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt a := by
          rw [Real.rpow_neg hα_pos.le, ← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.mpr hα_pos) (Real.sqrt_pos.mpr ha)]
          calc (Real.sqrt a)⁻¹ = Real.sqrt (1 / a) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
            _ ≤ Real.sqrt α := Real.sqrt_le_sqrt (hx.trans hα.1)
        exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    have hftc : ∫ α in x..y, Real.exp (-a * α) * Real.sqrt a =
        (Real.sqrt a / a) * (Real.exp (-a * x) - Real.exp (-a * y)) := by
      have hd : ∀ α : ℝ, HasDerivAt (fun t : ℝ => -(Real.sqrt a / a) * Real.exp (-a * t))
          (Real.exp (-a * α) * Real.sqrt a) α := fun α => by
        have h0 := ((Real.hasDerivAt_exp (-a * α)).comp α ((hasDerivAt_id α).const_mul (-a))).const_mul (-(Real.sqrt a / a))
        refine h0.congr_deriv ?_; field_simp [ha.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hd α) (hexp_c.intervalIntegrable x y)]
      ring
    have hexp_le1 : Real.exp (-a * x) - Real.exp (-a * y) ≤ 1 := by
      have h1' : Real.exp (-a * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith [Real.exp_pos (-a * y)]
    have hsq_eq : Real.sqrt a / a = 1 / Real.sqrt a := by
      rw [div_eq_div_iff ha.ne' (Real.sqrt_pos.mpr ha).ne', one_mul, Real.mul_self_sqrt ha.le]
    calc ∫ α in x..y, Real.exp (-a * α) * α ^ (-(1 / 2 : ℝ))
        ≤ (Real.sqrt a / a) * (Real.exp (-a * x) - Real.exp (-a * y)) := h1.trans_eq hftc
      _ ≤ (Real.sqrt a / a) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ = 1 / Real.sqrt a := by rw [mul_one, hsq_eq]
  by_cases hR : R ≤ 1 / a
  · exact (hlow hη hηR hR).trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_pos.mpr ha).le)
  · push Not at hR
    by_cases hηhi : 1 / a ≤ η
    · exact (hhigh hηhi hηR).trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_pos.mpr ha).le)
    · push Not at hηhi
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hηhi.le).mpr (hcont hη hηhi.le).integrableOn_Icc)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hR.le).mpr (hcont (by positivity) hR.le).integrableOn_Icc)
      rw [← hsplit]
      have h1 := hlow hη hηhi.le le_rfl
      have h2 := hhigh le_rfl hR.le
      linarith [show (2 : ℝ) / Real.sqrt a + 1 / Real.sqrt a = 3 / Real.sqrt a by ring]

/-! ## 2. Existence of Good Horizontal Cap Heights in `E_gap δ_gap T` -/

/-- Under `RiemannHypothesis` and `HardGap δ_gap T` (`T ≥ exp 10`), every subinterval `[a, b] ⊆ [T, 2T]`
of length `b - a ≥ T / 10` contains a good cap height `u ∈ [a, b] ∩ E_gap δ_gap T`. -/
theorem exists_mem_E_gap_in_subinterval {δ_gap T a b : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (hT : Real.exp 10 ≤ T) (hRH : RiemannHypothesis) (hHG : HardGap δ_gap T)
    (ha : T ≤ a) (hb : b ≤ 2 * T) (hlen : T / 10 ≤ b - a) :
    ∃ u ∈ Set.Icc a b, u ∈ E_gap δ_gap T := by
  have hT_gt : (20000 : ℝ) < T := by
    have h1 : (2.7 : ℝ) ^ 10 < Real.exp 10 := by
      rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    have h2 : (20000 : ℝ) < (2.7 : ℝ) ^ 10 := by norm_num
    linarith
  have hT_pos : 0 < T := by linarith
  set L_min : ℝ := Real.log (T / (2 * Real.pi))
  set L_max : ℝ := Real.log (3 * T / (2 * Real.pi))
  have hLmin_ge : (8 : ℝ) ≤ L_min := by
    have h1 : Real.exp 8 ≤ T / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : Real.exp 8 * (2 * Real.pi) ≤ Real.exp 10 := by
        rw [show Real.exp 10 = Real.exp 8 * Real.exp 2 by rw [← Real.exp_add]; norm_num]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 8).le
        have he2 : (7 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          nlinarith [Real.exp_one_gt_d9]
        linarith [Real.pi_lt_d2]
      exact h2.trans hT
    rw [← Real.log_exp 8]; exact Real.log_le_log (Real.exp_pos 8) h1
  have hLmax_le : L_max ≤ (5 / 4 : ℝ) * L_min := by
    have hrew : L_max = L_min + Real.log 3 := by
      dsimp only [L_max, L_min]
      rw [show 3 * T / (2 * Real.pi) = (T / (2 * Real.pi)) * 3 by ring,
          Real.log_mul (by positivity) (by norm_num)]
    have hl3 : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_one_gt_d9]
      rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) this
    linarith
  have hLmin_pos : 0 < L_min := by linarith
  have hLmax_pos : 0 < L_max := lt_of_lt_of_le hLmin_pos (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by linarith) (by positivity)))
  set R_bad : ℝ := (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / L_min)
  set h_min : ℝ := 2 * Real.pi * δ_gap / L_max
  have hR_pos : 0 < R_bad := by positivity
  have hh_pos : 0 < h_min := by positivity
  have hR_le_h : 2 * R_bad ≤ (5 / 8 : ℝ) * h_min := by
    dsimp only [R_bad, h_min]
    have h1 : L_max / L_min ≤ 5 / 4 := (div_le_iff₀ hLmin_pos).mpr hLmax_le
    rw [show 2 * (1 / 4 * (2 * Real.pi * δ_gap / L_min)) = (1 / 2) * (2 * Real.pi * δ_gap / L_min) by ring]
    rw [show (5 / 8 : ℝ) * (2 * Real.pi * δ_gap / L_max) = (5 / 8) * (2 * Real.pi * δ_gap) / L_max by ring]
    rw [show (1 / 2 : ℝ) * (2 * Real.pi * δ_gap / L_min) = (1 / 2) * (2 * Real.pi * δ_gap) / L_min by ring]
    rw [div_le_div_iff₀ hLmin_pos hLmax_pos]
    have hpiδ : 0 < 2 * Real.pi * δ_gap := by positivity
    nlinarith [hpiδ, hLmax_le]
  have hR_le1 : R_bad ≤ 1 := by
    have h1 : 2 * Real.pi * δ_gap ≤ 4 := by nlinarith [Real.pi_lt_d2]
    have h2 : 2 * Real.pi * δ_gap / L_min ≤ 4 / 8 := div_le_div₀ (by norm_num) h1 (by norm_num) hLmin_ge
    dsimp only [R_bad]; linarith
  -- Collect all separated zeros in `[a - R_bad, b + R_bad]` from `hardgap_near_zeros_finset`
  obtain ⟨S, hS_mem, hS_cov, hS_sep, _⟩ := hardgap_near_zeros_finset hRH hHG
  let S_sub : Finset ℝ := S.filter (fun γ => a - R_bad ≤ γ ∧ γ ≤ b + R_bad)
  have hcard : (S_sub.card : ℝ) ≤ (b - a + 2 * R_bad) / h_min + 1 := by
    by_cases hne : S_sub.Nonempty
    · let emb := S_sub.orderEmbOfFin rfl
      have hpos : 0 < S_sub.card := Finset.card_pos.mpr hne
      have hfirst : a - R_bad ≤ emb ⟨0, hpos⟩ :=
        (Finset.mem_filter.mp (S_sub.orderEmbOfFin_mem rfl ⟨0, hpos⟩)).2.1
      have hlast : emb ⟨S_sub.card - 1, Nat.sub_lt hpos zero_lt_one⟩ ≤ b + R_bad :=
        (Finset.mem_filter.mp (S_sub.orderEmbOfFin_mem rfl ⟨S_sub.card - 1, Nat.sub_lt hpos zero_lt_one⟩)).2.2
      have hstep : ∀ k : ℕ, (hk : k + 1 < S_sub.card) →
          h_min ≤ emb ⟨k + 1, hk⟩ - emb ⟨k, Nat.lt_of_succ_lt hk⟩ := fun k hk => by
        have hm1 : emb ⟨k, Nat.lt_of_succ_lt hk⟩ ∈ S :=
          (Finset.mem_filter.mp (S_sub.orderEmbOfFin_mem rfl _)).1
        have hm2 : emb ⟨k + 1, hk⟩ ∈ S :=
          (Finset.mem_filter.mp (S_sub.orderEmbOfFin_mem rfl _)).1
        have hlt : emb ⟨k, Nat.lt_of_succ_lt hk⟩ < emb ⟨k + 1, hk⟩ :=
          emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        exact hS_sep _ hm1 _ hm2 hlt
      have htel : ∀ m : ℕ, (hm : m < S_sub.card) →
          (m : ℝ) * h_min ≤ emb ⟨m, hm⟩ - emb ⟨0, hpos⟩ := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hk' : k < S_sub.card := Nat.lt_of_succ_lt hk
          have h1 := ih hk'
          have h2 := hstep k hk
          push_cast; linarith
      have htot := htel (S_sub.card - 1) (Nat.sub_lt hpos zero_lt_one)
      rw [Nat.cast_pred hpos] at htot
      have hbound : ((S_sub.card : ℝ) - 1) * h_min ≤ b - a + 2 * R_bad := by linarith
      have := (le_div_iff₀ hh_pos).mpr hbound
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      have : 0 ≤ (b - a + 2 * R_bad) / h_min := div_nonneg (by linarith) hh_pos.le
      linarith
  -- Volume of the union of bad intervals is strictly `< b - a`!
  let Bad : Set ℝ := ⋃ γ ∈ S_sub, Set.Icc (γ - R_bad) (γ + R_bad)
  have hvol_bad : volume Bad ≤ ENNReal.ofReal ((S_sub.card : ℝ) * (2 * R_bad)) := by
    calc volume Bad
        ≤ ∑ γ ∈ S_sub, volume (Set.Icc (γ - R_bad) (γ + R_bad)) := MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ _γ ∈ S_sub, ENNReal.ofReal (2 * R_bad) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = (S_sub.card : ENNReal) * ENNReal.ofReal (2 * R_bad) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S_sub.card : ℝ) * (2 * R_bad)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hvol_lt : (S_sub.card : ℝ) * (2 * R_bad) < b - a := by
    have h1 : (S_sub.card : ℝ) * (2 * R_bad) ≤ ((b - a + 2 * R_bad) / h_min + 1) * (2 * R_bad) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2 : (b - a + 2 * R_bad) / h_min * (2 * R_bad) ≤ (5 / 8 : ℝ) * (b - a + 2 * R_bad) := by
      rw [mul_comm, ← mul_div_assoc, div_le_iff₀ hh_pos]
      have := mul_le_mul_of_nonneg_right hR_le_h (show 0 ≤ b - a + 2 * R_bad by linarith)
      linarith
    nlinarith
  have hdiff_ne : (Set.Icc a b \ Bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hv1 : ENNReal.ofReal (b - a) ≤ ENNReal.ofReal ((S_sub.card : ℝ) * (2 * R_bad)) := by
      calc ENNReal.ofReal (b - a) = volume (Set.Icc a b) := (Real.volume_Icc).symm
        _ ≤ volume Bad := MeasureTheory.measure_mono hemp
        _ ≤ ENNReal.ofReal ((S_sub.card : ℝ) * (2 * R_bad)) := hvol_bad
    have hv2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv1
    linarith
  obtain ⟨u, hu_Icc, hu_notBad⟩ := hdiff_ne
  refine ⟨u, hu_Icc, ha.trans hu_Icc.1, hu_Icc.2.trans hb, fun γ hζγ => ?_⟩
  have hu_geT : T ≤ u := ha.trans hu_Icc.1
  have hLu_ge : L_min ≤ Real.log (u / (2 * Real.pi)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hu_geT (by positivity))
  have hrad_le : (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / Real.log (u / (2 * Real.pi))) ≤ R_bad := by
    dsimp only [R_bad]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hLmin_pos hLu_ge) (by norm_num)
  by_contra hlt; push Not at hlt
  have hltR : |u - γ| < R_bad := lt_of_lt_of_le hlt hrad_le
  have hγ_range : a - R_bad ≤ γ ∧ γ ≤ b + R_bad := by
    rw [abs_lt] at hltR; constructor <;> linarith [hu_Icc.1, hu_Icc.2]
  have hγ_S : γ ∈ S := by
    have hnt : Zeta23.IsNontrivialZero (sline γ) := ⟨hζγ, by simp [sline], by simp [sline]; norm_num⟩
    have hmem_z : sline γ ∈ Zeta23.zetaZeroConfig.carrier := by
      change Zeta23.IsNontrivialZero (sline γ); exact hnt
    have hcov := hS_cov ⟨sline γ, hmem_z⟩ ⟨by simp [sline]; linarith, by simp [sline]; linarith⟩
    simpa [sline] using hcov
  have hγ_sub : γ ∈ S_sub := Finset.mem_filter.mpr ⟨hγ_S, hγ_range⟩
  exact hu_notBad (Set.mem_biUnion hγ_sub ⟨by linarith [(abs_lt.mp hltR).1], by linarith [(abs_lt.mp hltR).2]⟩)

/-! ## 3. Uniform Pointwise `‖ζ(1/2 + α + i u)⁻¹‖ ≤ T^{1/16}` Across `[0, 3/4]` on `E_gap` -/

/-- Elementary bound `‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1)` for all `1 < s.re`. -/
theorem norm_inv_riemannZeta_le_one_add_inv {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  have hσ1 : 0 < s.re - 1 := by linarith
  have hsum_rpow : Summable (fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
  have hsum_μ : Summable (fun n : ℕ => ‖(ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)‖) := by
    refine hsum_rpow.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp; positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.neg_re, Real.rpow_neg hn_pos.le]
    calc ‖(ArithmeticFunction.moebius n : ℂ)‖ * ((n : ℝ) ^ s.re)⁻¹
        ≤ 1 * ((n : ℝ) ^ s.re)⁻¹ := mul_le_mul_of_nonneg_right (norm_moebius_le_one n) (by positivity)
      _ = ((n : ℝ) ^ s.re)⁻¹ := one_mul _
  have htsum_bd : ∑' n : ℕ, ((n : ℝ) ^ s.re)⁻¹ ≤ 1 + 1 / (s.re - 1) := by
    refine le_of_tendsto (hsum_rpow.hasSum.tendsto_sum_nat) (Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩)
    have hsplit : ∑ n ∈ Finset.range N, ((n : ℝ) ^ s.re)⁻¹ =
        1 + ∑ k ∈ Finset.Ico 2 N, ((k : ℝ) ^ s.re)⁻¹ := by
      have h01 : Finset.range N = insert 0 (insert 1 (Finset.Ico 2 N)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Nat.cast_zero, Real.zero_rpow (by linarith), inv_zero, zero_add,
          Nat.cast_one, Real.one_rpow, inv_one]
    rw [hsplit]
    have hterm : ∀ k ∈ Finset.Ico 2 N, ((k : ℝ) ^ s.re)⁻¹ ≤
        (((k - 1 : ℕ) : ℝ) ^ (1 - s.re) - (k : ℝ) ^ (1 - s.re)) / (s.re - 1) := fun k hk => by
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkm : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
      have hkeq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k)
      have hmono : ∀ x ∈ Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ), ((k : ℝ) ^ s.re)⁻¹ ≤ x ^ (-s.re) := fun x hx => by
        have hx_pos : 0 < x := by linarith [hx.1]
        rw [Real.rpow_neg hx_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_le_rpow hx_pos.le hx.2 (by linarith))
      have hc : ContinuousOn (fun x : ℝ => x ^ (-s.re)) (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
        continuousOn_id.rpow_const fun x hx => Or.inl (by linarith [hx.1] : x ≠ 0)
      have hint := intervalIntegral.integral_mono_on (by linarith : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ))
        intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) (by linarith)).mpr hc.integrableOn_Icc) hmono
      rw [intervalIntegral.integral_const, smul_eq_mul, show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by linarith, one_mul] at hint
      have hftc : ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-s.re) =
          (((k - 1 : ℕ) : ℝ) ^ (1 - s.re) - (k : ℝ) ^ (1 - s.re)) / (s.re - 1) := by
        have hd : ∀ x ∈ Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ),
            HasDerivAt (fun t : ℝ => -(t ^ (1 - s.re) / (s.re - 1))) (x ^ (-s.re)) x := fun x hx => by
          rw [Set.uIcc_of_le (by linarith)] at hx
          have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - s.re) (Or.inl (by linarith [hx.1] : x ≠ 0))).div_const (s.re - 1)).neg
          refine h1.congr_deriv ?_
          rw [show (1 - s.re) - 1 = -s.re by ring]
          field_simp [hσ1.ne']; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hc.integrableOn_Icc)]
        ring
      exact hint.trans_eq hftc
    have hsum_le : ∑ k ∈ Finset.Ico 2 N, ((k : ℝ) ^ s.re)⁻¹ ≤ 1 / (s.re - 1) := by
      calc ∑ k ∈ Finset.Ico 2 N, ((k : ℝ) ^ s.re)⁻¹
          ≤ ∑ k ∈ Finset.Ico 2 N, ((((k - 1 : ℕ) : ℝ) ^ (1 - s.re) - (k : ℝ) ^ (1 - s.re)) / (s.re - 1)) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.Ico 2 N, (((k - 1 : ℕ) : ℝ) ^ (1 - s.re) - (k : ℝ) ^ (1 - s.re))) / (s.re - 1) := by
            rw [Finset.sum_div]
        _ = (1 - ((N - 1 : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) := by
            congr 1
            have htel : ∀ M : ℕ, 2 ≤ M →
                ∑ k ∈ Finset.Ico 2 M, (((k - 1 : ℕ) : ℝ) ^ (1 - s.re) - (k : ℝ) ^ (1 - s.re)) =
                  1 - ((M - 1 : ℕ) : ℝ) ^ (1 - s.re) := by
              intro M hM
              induction M, hM using Nat.le_induction with
              | base => simp
              | succ m hm ih =>
                rw [Finset.sum_Ico_succ_top hm, ih]
                have hm1 : m + 1 - 1 = m := by omega
                rw [hm1]; ring
            exact htel N hN
        _ ≤ 1 / (s.re - 1) := by
            refine div_le_div_of_nonneg_right ?_ hσ1.le
            linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (N - 1)) (1 - s.re)]
    linarith
  rw [inv_riemannZeta_eq_tsum_moebius hs]
  calc ‖∑' n : ℕ, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)‖
      ≤ ∑' n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)‖ := norm_tsum_le_tsum_norm hsum_μ
    _ ≤ ∑' n : ℕ, ((n : ℝ) ^ s.re)⁻¹ := hsum_μ.tsum_le_tsum (fun n => by
        rcases eq_or_ne n 0 with rfl | hn
        · simp; positivity
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
            Complex.neg_re, Real.rpow_neg hn_pos.le]
        exact le_trans (mul_le_mul_of_nonneg_right (norm_moebius_le_one n) (by positivity)) (by rw [one_mul]))
        hsum_rpow
    _ ≤ 1 + 1 / (s.re - 1) := htsum_bd

/-- **Uniform Pointwise `‖ζ(1/2 + α + i u)⁻¹‖ ≤ T ^ (1 / 16)` across ALL `α ∈ [0, 3/4]` on `E_gap`:**
Combines `pointwise_littlewood_E_gap` on `[0, 1/2]`, `hardgap_vertical_shift_E_gap` on `[1/2, 1/2 + 1/log T]`,
and `norm_inv_riemannZeta_le_one_add_inv` on `[1/2 + 1/log T, 3/4]`. -/
theorem pointwise_inv_zeta_E_gap_all_strip {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ T_cap : ℝ, Real.exp 10 ≤ T_cap ∧
      ∀ {T u α : ℝ}, T_cap ≤ T →
        RiemannHypothesis → HardGap δ_gap T →
        u ∈ E_gap δ_gap T → 0 ≤ α → α ≤ 3 / 4 →
        ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤ T ^ (1 / 16 : ℝ) := by
  obtain ⟨C_Lit, hCLit, hLit⟩ := pointwise_littlewood_E_gap hδ0 hδ_half
  obtain ⟨C_gap, hCgap, hShift⟩ := hardgap_vertical_shift_E_gap hδ0 hδ_half
  set A_c : ℝ := Real.exp (2 * κ δ_gap + C_gap)
  set T_cap : ℝ := max (Real.exp 10) (max (Real.exp (Real.exp (16 * C_Lit))) (Real.exp (2048 * (A_c + 2))))
  refine ⟨T_cap, le_max_left _ _, fun {T u α} hT hRH hHG huE hα0 hα34 => ?_⟩
  have hT10 : Real.exp 10 ≤ T := (le_max_left _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 10) hT10
  have hlogT_ge10 : 10 ≤ Real.log T := by
    rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos 10) hT10
  have hlogT_pos : 0 < Real.log T := by linarith
  have hT_ee1 : Real.exp (Real.exp 1) < T := by
    have : Real.exp 1 < 10 := by linarith [Real.exp_one_lt_d9]
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr this) hT10
  have hAc_pos : 0 < A_c := Real.exp_pos _
  -- Show `A_c * (1 + log T) ≤ T^{1/16}` from `T ≥ exp (2048 * (A_c + 2))`
  have hAc_log_le : A_c * (1 + Real.log T) ≤ T ^ (1 / 16 : ℝ) := by
    have hlogT_geA : 2048 * (A_c + 2) ≤ Real.log T := by
      have h1 : Real.exp (2048 * (A_c + 2)) ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
      rw [← Real.log_exp (2048 * (A_c + 2))]; exact Real.log_le_log (Real.exp_pos _) h1
    have hsq : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 ≤ Real.exp x := fun x hx => by
      have h1 := Real.sum_le_exp_of_nonneg hx 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith
    have hpow_eq : T ^ (1 / 16 : ℝ) = Real.exp (Real.log T / 16) := by
      rw [Real.rpow_def_of_pos hT_pos]; ring_nf
    rw [hpow_eq]
    have h1 := hsq (Real.log T / 16) (by positivity)
    have h2 : A_c * (1 + Real.log T) ≤ (Real.log T / 16) ^ 2 / 2 := by
      have : 1 + Real.log T ≤ 2 * Real.log T := by linarith
      nlinarith
    exact h2.trans h1
  rw [norm_inv]
  by_cases hα_half : α ≤ 1 / 2
  · have h1 := hLit hT_ee1 hRH hHG huE hα0 hα_half
    have hll_ge : 16 * C_Lit ≤ Real.log (Real.log T) := by
      have h1' : Real.exp (Real.exp (16 * C_Lit)) ≤ T :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hT)
      have h2' : Real.exp (16 * C_Lit) ≤ Real.log T := by
        rw [← Real.log_exp (Real.exp (16 * C_Lit))]; exact Real.log_le_log (Real.exp_pos _) h1'
      rw [← Real.log_exp (16 * C_Lit)]; exact Real.log_le_log (Real.exp_pos _) h2'
    have hll_pos : 0 < Real.log (Real.log T) := by linarith
    have hexp_le : C_Lit * Real.log T / Real.log (Real.log T) ≤ Real.log T / 16 := by
      rw [div_le_div_iff₀ hll_pos (by norm_num)]; nlinarith
    calc _ ≤ Real.exp (C_Lit * Real.log T / Real.log (Real.log T)) := h1
      _ ≤ Real.exp (Real.log T / 16) := Real.exp_le_exp.mpr hexp_le
      _ = T ^ (1 / 16 : ℝ) := by rw [Real.rpow_def_of_pos hT_pos]; ring_nf
  · push Not at hα_half
    by_cases hα_log : 1 / 2 + 1 / Real.log T ≤ α
    · have h1 := norm_inv_riemannZeta_le_one_add_inv (s := ((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)
        (by simp; linarith [div_pos one_pos hlogT_pos])
      rw [norm_inv] at h1
      have hre : (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I).re - 1 = α - 1 / 2 := by simp; ring
      rw [hre] at h1
      have hinv : 1 / (α - 1 / 2) ≤ Real.log T := by
        rw [div_le_iff₀ (by linarith [div_pos one_pos hlogT_pos])]
        have := (div_le_iff₀ hlogT_pos).mp (show 1 / Real.log T ≤ α - 1 / 2 by linarith)
        linarith
      have hAc_ge1 : 1 ≤ A_c := by
        dsimp only [A_c]
        have hκ_pos : 0 ≤ κ δ_gap := by
          unfold κ; exact div_nonneg (by linarith) (by positivity)
        exact Real.one_le_exp (by linarith)
      calc _ ≤ 1 + Real.log T := by linarith
        _ ≤ A_c * (1 + Real.log T) := le_mul_of_one_le_left (by positivity) hAc_ge1
        _ ≤ T ^ (1 / 16 : ℝ) := hAc_log_le
    · push Not at hα_log
      set δ : ℝ := (1 / 2 + 1 / Real.log T) - α
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      have hδ_le : δ ≤ 1 / Real.log T := by dsimp only [δ]; linarith
      have hsum32 : α + δ ≤ 3 / 2 := by
        dsimp only [δ]; have : 1 / Real.log T ≤ 1 := (div_le_one hlogT_pos).mpr (by linarith); linarith
      have hsh := hShift hRH hHG huE hα0 hδ_pos hsum32
      have hu_pos : 0 < u := lt_of_lt_of_le hT_pos huE.1
      have hlog_u : Real.log (u / (2 * Real.pi)) ≤ Real.log T := by
        refine Real.log_le_log (div_pos hu_pos (by positivity)) ?_
        rw [div_le_iff₀ (by positivity)]; nlinarith [huE.2.1, Real.pi_gt_three]
      have hκ_nn : 0 ≤ κ δ_gap := by
        unfold κ; exact div_nonneg (by linarith) (by positivity)
      have hsh_le : Real.log (‖riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) ≤ 2 * κ δ_gap + C_gap := by
        have h1 : δ * Real.log (u / (2 * Real.pi)) ≤ 1 := by
          have hu_ge2pi : 2 * Real.pi ≤ u := by
            have hT_ge11 : (11 : ℝ) ≤ T := by linarith [Real.add_one_le_exp (10 : ℝ)]
            linarith [huE.1, Real.pi_lt_d2]
          calc δ * Real.log (u / (2 * Real.pi)) ≤ (1 / Real.log T) * Real.log T :=
                mul_le_mul hδ_le hlog_u (Real.log_nonneg ((one_le_div (by positivity)).mpr hu_ge2pi)) (by positivity)
            _ = 1 := by field_simp [hlogT_pos.ne']
        nlinarith
      have hζ1_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
      have hζ2_ne : riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
      have hratio : ‖riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ A_c := by
        have := Real.exp_le_exp.mpr hsh_le
        rwa [Real.exp_log (div_pos (norm_pos_iff.mpr hζ2_ne) (norm_pos_iff.mpr hζ1_ne))] at this
      have hbd2 : ‖riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤ 1 + Real.log T := by
        have h1 := norm_inv_riemannZeta_le_one_add_inv (s := ((1 / 2 + α + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)
          (by simp [δ]; linarith [inv_pos.mpr hlogT_pos])
        rw [norm_inv] at h1
        have hre : (((1 / 2 + α + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I).re - 1 = 1 / Real.log T := by
          simp [δ]; ring
        rw [hre, one_div_one_div] at h1
        exact h1
      have hinv_le : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤
          A_c * ‖riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
        set z₁ : ℝ := ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖
        set z₂ : ℝ := ‖riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖
        have hp1 : 0 < z₁ := norm_pos_iff.mpr hζ1_ne
        have hp2 : 0 < z₂ := norm_pos_iff.mpr hζ2_ne
        calc z₁⁻¹ = (z₂ / z₁) * z₂⁻¹ := by field_simp [hp1.ne', hp2.ne']
          _ ≤ A_c * z₂⁻¹ := mul_le_mul_of_nonneg_right hratio (by positivity)
      exact hinv_le.trans ((mul_le_mul_of_nonneg_left hbd2 hAc_pos.le).trans hAc_log_le)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `integral_exp_neg_mul_rpow_neg_half_le` at `a = 1`, `η = 1/4`, `R = 1`. -/
example : ∫ α in (1 / 4 : ℝ)..1, Real.exp (-(1 : ℝ) * α) * α ^ (-(1 / 2 : ℝ)) ≤ 3 / Real.sqrt 1 :=
  integral_exp_neg_mul_rpow_neg_half_le one_pos (by norm_num) (by norm_num)

end BallotBessel.ShellBase
