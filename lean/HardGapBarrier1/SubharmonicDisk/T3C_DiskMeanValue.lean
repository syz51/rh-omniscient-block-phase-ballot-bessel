/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs
import HardGapBarrier1.HadamardBFH.T2A_HadamardShift
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Track 3C — Subharmonic Disk Mean-Value Inequality for `|ζ|⁻²` (`T3C_DiskMeanValue`)

100% pure-Mathlib proof of the 2D disk subharmonicity of `|ζ|⁻²` on `{Re s > 1/2}` under
`RiemannHypothesis`, plus the near-line vertical shift on `E_gap δ_gap T₀`:
1. `riemannZeta_ne_zero_of_re_gt_half`: under `RiemannHypothesis`, `riemannZeta s ≠ 0` whenever
   `1 / 2 < s.re` (and `s ≠ 1`).
2. `differentiableOn_inv_riemannZeta_closedBall`: `(riemannZeta ·)⁻¹` is holomorphic on every
   closed disk inside `{s | 1 / 2 < s.re ∧ s ≠ 1}` (in particular `closedBall (1/2 + α + i t) (α/2)`
   for all `0 < α` and `2 ≤ t`).
3. `holomorphic_norm_rpow_le_disk_avg`: general 2D disk mean-value inequality
   `‖f c‖ ^ q ≤ (1 / (π R²)) ∫_{ball c R} ‖f z‖ ^ q dA(z)` for any `q ≥ 1` and holomorphic `f`
   on `closedBall c R`, via `DiffContOnCl.circleAverage`, Hölder on `[0, 2π]`, and
   `Complex.integral_comp_polarCoord_symm`.
4. `zeta_inv_sq_le_disk_avg` and `zeta_inv_sq_le_disk_avg_rpow`: the exact `p = 1` and `p ∈ [1, 2]`
   2D disk mean-value bounds for `|ζ(1/2 + α + i t)|⁻²` on `ball (1/2 + α + i t) (α / 2)`.
5. `zeta_inv_sq_near_line_shift_E_gap`: near-line `α ∈ [0, 1 / log T₀]` shift on `E_gap δ_gap T₀`
   from `T2A_HadamardShift.hardgap_vertical_shift_E_gap`.
-/

set_option autoImplicit false

open scoped BigOperators Real
open Complex MeasureTheory Metric Real Set Filter Topology

namespace HardGapBarrier1.SubharmonicDisk

noncomputable section

/-! ## 1. Zero-Freeness and Holomorphicity of `ζ⁻¹` on `{Re s > 1/2}` under RH -/

/-- Under `RiemannHypothesis`, `riemannZeta s ≠ 0` for all `s : ℂ` with `1 / 2 < s.re` and
`s ≠ 1`. -/
theorem riemannZeta_ne_zero_of_re_gt_half (hRH : RiemannHypothesis) {s : ℂ}
    (hre : 1 / 2 < s.re) (_hne1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  · intro h0
    have hnt : Zeta23.IsNontrivialZero s := ⟨h0, by linarith, not_le.mp h1⟩
    have hhalf := riemannHypothesis_imp_nontrivialZero_re_half hRH s hnt
    linarith

/-- Any closed disk `closedBall c R` with `c = (1/2 + α) + i t`, `0 < α`, `R = α / 2`, and `2 ≤ t`
lies strictly inside `{s | 1 / 2 < s.re ∧ s ≠ 1}`. -/
lemma mem_halfPlane_and_ne_one_of_mem_closedBall {α t : ℝ} (hα : 0 < α) (ht : 2 ≤ t)
    {z : ℂ} (hz : z ∈ closedBall (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) (α / 2)) :
    1 / 2 < z.re ∧ z ≠ 1 := by
  set c : ℂ := ((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hdist : ‖z - c‖ ≤ α / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hre_abs : |z.re - (1 / 2 + α)| ≤ α / 2 := by
    have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm (z - c)
    have h2 : (z - c).re = z.re - (1 / 2 + α) := by simp [c]
    rw [← h2]
    exact h1.trans hdist
  have him_abs : |z.im - t| ≤ α / 2 := by
    have h1 : |(z - c).im| ≤ ‖z - c‖ := Complex.abs_im_le_norm (z - c)
    have h2 : (z - c).im = z.im - t := by simp [c]
    rw [← h2]
    exact h1.trans hdist
  have hre_ge : 1 / 2 + α / 2 ≤ z.re := by linarith [(abs_le.mp hre_abs).1]
  refine ⟨by linarith, ?_⟩
  intro h1
  rw [h1] at hre_ge him_abs
  simp only [Complex.one_re, Complex.one_im] at hre_ge him_abs
  by_cases hα2 : α ≤ 2
  · linarith [(abs_le.mp him_abs).1]
  · linarith

/-- Under `RiemannHypothesis`, `(riemannZeta ·)⁻¹` is complex-differentiable at every point
with `1 / 2 < s.re` and `s ≠ 1`. -/
theorem differentiableAt_inv_riemannZeta (hRH : RiemannHypothesis) {s : ℂ}
    (hre : 1 / 2 < s.re) (hne1 : s ≠ 1) :
    DifferentiableAt ℂ (fun z => (riemannZeta z)⁻¹) s :=
  (differentiableAt_riemannZeta hne1).inv (riemannZeta_ne_zero_of_re_gt_half hRH hre hne1)

/-- Under `RiemannHypothesis`, `(riemannZeta ·)⁻¹` is holomorphic (`DifferentiableOn ℂ`) on any
closed disk `closedBall c R ⊆ {s | 1 / 2 < s.re ∧ s ≠ 1}`. -/
theorem differentiableOn_inv_riemannZeta_closedBall (hRH : RiemannHypothesis) {c : ℂ} {R : ℝ}
    (hsub : ∀ z ∈ closedBall c R, 1 / 2 < z.re ∧ z ≠ 1) :
    DifferentiableOn ℂ (fun z => (riemannZeta z)⁻¹) (closedBall c R) :=
  fun z hz => (differentiableAt_inv_riemannZeta hRH (hsub z hz).1 (hsub z hz).2).differentiableWithinAt

/-- Under `RiemannHypothesis`, `(riemannZeta ·)⁻¹` satisfies `DiffContOnCl ℂ` on
`ball (1/2 + α + i t) (α / 2)` for all `0 < α` and `2 ≤ t`. -/
theorem diffContOnCl_inv_riemannZeta_disk (hRH : RiemannHypothesis) {α t : ℝ}
    (hα : 0 < α) (ht : 2 ≤ t) :
    DiffContOnCl ℂ (fun z => (riemannZeta z)⁻¹)
      (ball (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) (α / 2)) := by
  have hdiff := differentiableOn_inv_riemannZeta_closedBall hRH (fun z hz =>
    mem_halfPlane_and_ne_one_of_mem_closedBall hα ht hz)
  refine ⟨hdiff.mono Metric.ball_subset_closedBall, ?_⟩
  rw [closure_ball _ (by positivity)]
  exact hdiff.continuousOn

/-! ## 2. General 2D Disk Mean-Value Inequality for Holomorphic Functions -/

/-- Power-mean inequality on `[0, 2π]` for `q ≥ 1`:
`((2π)⁻¹ ∫_{0}^{2π} g θ dθ) ^ q ≤ (2π)⁻¹ ∫_{0}^{2π} g θ ^ q dθ` for continuous `g ≥ 0`. -/
private lemma circle_avg_rpow_le {g : ℝ → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hg_cont : ContinuousOn g (Set.Icc 0 (2 * Real.pi)))
    (hg_nn : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ g θ) :
    ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) ^ q ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ q := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · simp only [Real.rpow_one]
    exact le_rfl
  · set μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    have hμ_univ : μ.real Set.univ = 2 * Real.pi := by
      simp [μ, Measure.real, Real.volume_Ioc, Real.pi_pos.le]
    have hq'_conj : q.HolderConjugate (Real.conjExponent q) := Real.HolderConjugate.conjExponent hq_gt
    have hg_meas : AEStronglyMeasurable g μ :=
      (hg_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have : IsFiniteMeasure μ := ⟨by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top⟩
    have hg_Lp : MemLp g (ENNReal.ofReal q) μ :=
      MemLp.of_bound hg_meas C (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ =>
        hC θ (Set.Ioc_subset_Icc_self hθ))
    have h1_Lq : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (Real.conjExponent q)) μ :=
      memLp_const 1
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hq'_conj
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => hg_nn θ (Set.Ioc_subset_Icc_self hθ))
      (Filter.Eventually.of_forall fun _ => zero_le_one) hg_Lp h1_Lq
    have hint_g : ∫ θ, g θ ∂μ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      rw [intervalIntegral.integral_of_le h2pi_pos.le]
    have hint_gq : ∫ θ, g θ ^ q ∂μ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ q := by
      rw [intervalIntegral.integral_of_le h2pi_pos.le]
    have hint_1 : ∫ _ : ℝ, (1 : ℝ) ^ (Real.conjExponent q) ∂μ = 2 * Real.pi := by
      simp [Real.one_rpow, hμ_univ]
    simp only [mul_one] at hholder
    rw [hint_g, hint_gq, hint_1] at hholder
    have hint_g_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
      intervalIntegral.integral_nonneg h2pi_pos.le fun θ hθ => hg_nn θ hθ
    have hint_gq_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ q :=
      intervalIntegral.integral_nonneg h2pi_pos.le fun θ hθ => Real.rpow_nonneg (hg_nn θ hθ) q
    have havg_le : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ≤
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ q) ^ (1 / q) := by
      have hmul : (2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (1 / Real.conjExponent q) =
          ((2 * Real.pi)⁻¹) ^ (1 / q) := by
        rw [Real.inv_rpow h2pi_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add h2pi_pos,
            ← Real.rpow_neg h2pi_pos.le]
        congr 1
        have hinv := hq'_conj.inv_add_inv_eq_one
        simp only [one_div]
        linarith
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
          ≤ (2 * Real.pi)⁻¹ * ((∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ q) ^ (1 / q) *
              (2 * Real.pi) ^ (1 / Real.conjExponent q)) :=
            mul_le_mul_of_nonneg_left hholder (by positivity)
        _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (1 / Real.conjExponent q)) *
              (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ q) ^ (1 / q) := by ring
        _ = ((2 * Real.pi)⁻¹) ^ (1 / q) *
              (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ q) ^ (1 / q) := by rw [hmul]
        _ = ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ q) ^ (1 / q) :=
            (Real.mul_rpow (by positivity) hint_gq_nn).symm
    have hrpow := Real.rpow_le_rpow (by positivity) havg_le (by linarith : 0 ≤ q)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : q ≠ 0),
        Real.rpow_one] at hrpow
    exact hrpow

/-- Polar-coordinate integral identity and radial integrability over a disk `ball c R` (`0 < R`):
for any `h : ℂ → ℝ` continuous on `closedBall c R`,
1. `r ↦ (2 * r) * circleAverage h c r` is `IntervalIntegrable` on `0..R`, and
2. `∫ z in ball c R, h z = π * ∫ r in 0..R, (2 * r) * circleAverage h c r`. -/
theorem setIntegral_ball_eq_polar_circleAverage {h : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ContinuousOn h (closedBall c R)) :
    IntervalIntegrable (fun r : ℝ => (2 * r) * circleAverage h c r) volume 0 R ∧
    ∫ z in ball c R, h z = Real.pi * ∫ r in (0 : ℝ)..R, (2 * r) * circleAverage h c r := by
  let g : ℂ → ℝ := Set.indicator (ball 0 R) (fun w => h (c + w))
  have hg_int : ∫ w : ℂ, g w = ∫ z in ball c R, h z := by
    have hshift : (fun w : ℂ => g w) = fun w => Set.indicator (ball c R) h (c + w) := by
      ext w
      by_cases hw : w ∈ ball (0 : ℂ) R
      · have hcw : c + w ∈ ball c R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        simp [g, Set.indicator_of_mem hw, Set.indicator_of_mem hcw]
      · have hcw : c + w ∉ ball c R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        simp [g, Set.indicator_of_notMem hw, Set.indicator_of_notMem hcw]
    rw [hshift, MeasureTheory.integral_add_left_eq_self (fun z => Set.indicator (ball c R) h z) c,
        MeasureTheory.integral_indicator measurableSet_ball]
  have hpol := Complex.integral_comp_polarCoord_symm g
  rw [hg_int] at hpol
  have htarget_eq : (∫ p in polarCoord.target, p.1 • g (Complex.polarCoord.symm p)) =
      ∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * h (circleMap c p.1 p.2) := by
    have hmeas : MeasurableSet (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    rw [← MeasureTheory.integral_indicator polarCoord.open_target.measurableSet,
        ← MeasureTheory.integral_indicator hmeas]
    congr 1
    ext p
    by_cases hp : p ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have hp_t : p ∈ polarCoord.target := ⟨hp.1.1, hp.2⟩
      have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R := by
        simp [Metric.mem_ball, dist_zero_right, abs_of_pos (show 0 < p.1 from hp.1.1), hp.1.2]
      have hcm : c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
        simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
      simp only [Set.indicator_of_mem hp_t, Set.indicator_of_mem hp, g,
        Set.indicator_of_mem hmem, smul_eq_mul, hcm]
    · simp only [Set.indicator_of_notMem hp]
      by_cases hp_t : p ∈ polarCoord.target
      · have hnot_ball : Complex.polarCoord.symm p ∉ ball (0 : ℂ) R := by
          simp only [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
            abs_of_pos (show 0 < p.1 from hp_t.1), not_lt]
          by_contra hlt
          exact hp ⟨⟨hp_t.1, not_le.mp hlt⟩, hp_t.2⟩
        simp only [Set.indicator_of_mem hp_t, g, Set.indicator_of_notMem hnot_ball, smul_zero]
      · simp only [Set.indicator_of_notMem hp_t]
  have hf_int : IntegrableOn (fun p : ℝ × ℝ => p.1 * h (circleMap c p.1 p.2))
      (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 * h (circleMap c p.1 p.2))
        (Set.Icc (0 : ℝ) R ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      refine continuous_fst.continuousOn.mul (hh.comp ?_ ?_)
      · exact (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
            continuous_const)))).continuousOn
      · intro p hp
        simp only [Metric.mem_closedBall, dist_eq_norm, circleMap, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1.1,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hp.1.2
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * h (circleMap c r θ) =
        Real.pi * ((2 * r) * circleAverage h c r) := by
    intro r _
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have hper : Function.Periodic (fun θ : ℝ => h (circleMap c r θ)) (2 * Real.pi) := by
      intro θ; dsimp only; congr 1; exact periodic_circleMap c r θ
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    have heq1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have heq2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [heq1, heq2] at hshift
    rw [hshift, circleAverage_def, smul_eq_mul]
    field_simp [Real.pi_pos.ne']
  have hrad_int : IntegrableOn (fun r : ℝ => Real.pi * ((2 * r) * circleAverage h c r))
      (Set.Ioo (0 : ℝ) R) := by
    have hprod_int : Integrable (fun p : ℝ × ℝ => p.1 * h (circleMap c p.1 p.2))
        ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rwa [Measure.prod_restrict]
    have hleft : IntegrableOn
        (fun r : ℝ => ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * h (circleMap c r θ))
        (Set.Ioo (0 : ℝ) R) := hprod_int.integral_prod_left
    exact hleft.congr_fun (fun r hr => hinner r hr) measurableSet_Ioo
  have hrad_ii : IntervalIntegrable (fun r : ℝ => (2 * r) * circleAverage h c r) volume 0 R := by
    have hdiv : IntegrableOn (fun r : ℝ => (2 * r) * circleAverage h c r) (Set.Ioo (0 : ℝ) R) := by
      have h1 : IntegrableOn
          (fun r : ℝ => Real.pi⁻¹ * (Real.pi * ((2 * r) * circleAverage h c r)))
          (Set.Ioo (0 : ℝ) R) := hrad_int.const_mul Real.pi⁻¹
      exact h1.congr_fun (fun r _ => by field_simp [Real.pi_pos.ne']) measurableSet_Ioo
    have hioc : IntegrableOn (fun r : ℝ => (2 * r) * circleAverage h c r) (Set.Ioc (0 : ℝ) R) :=
      hdiv.congr_set_ae Ioo_ae_eq_Ioc.symm
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hioc
  refine ⟨hrad_ii, ?_⟩
  rw [← hpol, htarget_eq, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hf_int,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner,
      MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le]

/-- **General 2D Disk Mean-Value Inequality for Holomorphic Functions (`q ≥ 1`):**
If `f : ℂ → ℂ` satisfies `DiffContOnCl ℂ f (ball c R)` with `0 < R`, then for every `q ≥ 1`,
`‖f c‖ ^ q ≤ (1 / (π R²)) * ∫ z in ball c R, ‖f z‖ ^ q`. -/
theorem holomorphic_norm_rpow_le_disk_avg {f : ℂ → ℂ} {c : ℂ} {R q : ℝ}
    (hR : 0 < R) (hq : 1 ≤ q) (hf : DiffContOnCl ℂ f (ball c R)) :
    ‖f c‖ ^ q ≤ (1 / (Real.pi * R ^ 2)) * ∫ z in ball c R, ‖f z‖ ^ q := by
  have hcl : closure (ball c R) = closedBall c R := closure_ball c hR.ne'
  have hf_cont : ContinuousOn f (closedBall c R) := hcl ▸ hf.continuousOn
  have hnorm_cont : ContinuousOn (fun z => ‖f z‖ ^ q) (closedBall c R) :=
    (hf_cont.norm).rpow_const fun _ _ => Or.inr (by linarith)
  obtain ⟨hrad_ii, hpol⟩ := setIntegral_ball_eq_polar_circleAverage hR hnorm_cont
  have hcircle : ∀ r ∈ Set.Icc (0 : ℝ) R,
      ‖f c‖ ^ q ≤ circleAverage (fun z => ‖f z‖ ^ q) c r := by
    intro r hr
    have hf_r : DiffContOnCl ℂ f (ball c |r|) := by
      rw [abs_of_nonneg hr.1]
      refine ⟨hf.differentiableOn.mono (Metric.ball_subset_ball hr.2), ?_⟩
      exact hf_cont.mono (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr.2))
    have hmv : circleAverage f c r = f c := hf_r.circleAverage
    have hnorm_le : ‖f c‖ ≤ circleAverage (fun z => ‖f z‖) c r := by
      rw [← hmv]
      exact norm_circleAverage_le_circleAverage_norm
    have hg_cont : ContinuousOn (fun θ => ‖f (circleMap c r θ)‖) (Set.Icc 0 (2 * Real.pi)) := by
      refine (hf_cont.norm).comp (continuous_circleMap c r).continuousOn fun θ _ => ?_
      simp [Metric.mem_closedBall, dist_eq_norm, circleMap, Complex.norm_exp_ofReal_mul_I,
        abs_of_nonneg hr.1, hr.2]
    have hrpow1 : ‖f c‖ ^ q ≤ (circleAverage (fun z => ‖f z‖) c r) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith)
    have hrpow2 : (circleAverage (fun z => ‖f z‖) c r) ^ q ≤
        circleAverage (fun z => ‖f z‖ ^ q) c r := by
      rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
      exact circle_avg_rpow_le hq hg_cont fun θ _ => norm_nonneg _
    exact hrpow1.trans hrpow2
  have hmono := intervalIntegral.integral_mono_on (f := fun r : ℝ => (2 * r) * ‖f c‖ ^ q) hR.le
    (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 R) hrad_ii
    fun r hr => by
      have := hcircle r hr
      have h2r : 0 ≤ 2 * r := by linarith [hr.1]
      nlinarith
  have hlhs : ∫ r in (0 : ℝ)..R, (2 * r) * ‖f c‖ ^ q = R ^ 2 * ‖f c‖ ^ q := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hlhs] at hmono
  rw [hpol]
  have hpiR2 : 0 < Real.pi * R ^ 2 := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpiR2]
  nlinarith [Real.pi_pos]

/-! ## 3. Exact 2D Disk Mean-Value Inequalities for `|ζ|⁻²` and `|ζ|⁻²ᵖ` -/

/-- **2D Disk Mean-Value Inequality for `|ζ|⁻²` (`p = 1`):**
Under `RiemannHypothesis`, for every `c = (1/2 + α) + i t` with `0 < α`, `R = α / 2`, and `2 ≤ t`,
`‖ζ(c)‖⁻² ≤ (1 / (π (α / 2)²)) * ∫ z in ball c (α / 2), ‖ζ(z)‖⁻²`. -/
theorem zeta_inv_sq_le_disk_avg (hRH : RiemannHypothesis) {α t : ℝ} (hα : 0 < α) (ht : 2 ≤ t) :
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
      (1 / (Real.pi * (α / 2) ^ 2)) *
        ∫ z in ball (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) (α / 2),
          ‖riemannZeta z‖ ^ (-2 : ℝ) := by
  have hbase := holomorphic_norm_rpow_le_disk_avg (R := α / 2) (q := 2)
    (by positivity) (by norm_num) (diffContOnCl_inv_riemannZeta_disk hRH hα ht)
  have hpt : ∀ z : ℂ, ‖(riemannZeta z)⁻¹‖ ^ (2 : ℝ) = ‖riemannZeta z‖ ^ (-2 : ℝ) := fun z => by
    rw [norm_inv, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  simpa only [hpt] using hbase

/-- **2D Disk Mean-Value `Lᵖ` Inequality for `|ζ|⁻²` (`1 ≤ p ≤ 2`):**
Under `RiemannHypothesis`, for every `c = (1/2 + α) + i t` with `0 < α`, `R = α / 2`, `2 ≤ t`,
and `p ∈ [1, 2]` (in fact any `1 ≤ p`),
`‖ζ(c)‖⁻² ≤ ((1 / (π (α / 2)²)) * ∫ z in ball c (α / 2), ‖ζ(z)‖⁻²ᵖ) ^ (1 / p)`. -/
theorem zeta_inv_sq_le_disk_avg_rpow (hRH : RiemannHypothesis) {α t p : ℝ}
    (hα : 0 < α) (ht : 2 ≤ t) (hp1 : 1 ≤ p) :
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
      ((1 / (Real.pi * (α / 2) ^ 2)) *
        ∫ z in ball (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) (α / 2),
          ‖riemannZeta z‖ ^ (-(2 * p))) ^ (1 / p) := by
  have hbase := holomorphic_norm_rpow_le_disk_avg (R := α / 2) (q := 2 * p)
    (by positivity) (by linarith) (diffContOnCl_inv_riemannZeta_disk hRH hα ht)
  have hpt : ∀ z : ℂ, ‖(riemannZeta z)⁻¹‖ ^ (2 * p) = ‖riemannZeta z‖ ^ (-(2 * p)) := fun z => by
    rw [norm_inv, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  simp only [hpt] at hbase
  have hp_pos : 0 < p := by linarith
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hbase (by positivity : 0 ≤ 1 / p)
  have hlhs : (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * p))) ^ (1 / p) =
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    field_simp [hp_pos.ne']
  rwa [hlhs] at hrpow

/-! ## 4. Near-Line `α ∈ [0, 1 / log T₀]` Vertical Shift on `E_gap` -/

/-- **Near-Line Vertical Shift on `E_gap` (`0 ≤ α ≤ 1 / log T₀`):**
Directly from `T2A_HadamardShift.hardgap_vertical_shift_E_gap`, for fixed `δ_gap ∈ (0, 1/2]`
there exists `C_shift > 0` such that under `RiemannHypothesis` and `HardGap δ_gap T₀` with
`exp(exp 1) < T₀`, every `t ∈ E_gap δ_gap T₀` and `0 ≤ α ≤ 1 / log T₀` satisfies
`‖ζ(1/2 + α + i t)‖⁻² ≤ C_shift * ‖ζ(1/2 + 1 / log T₀ + i t)‖⁻²`. -/
theorem zeta_inv_sq_near_line_shift_E_gap {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_shift : ℝ, 0 < C_shift ∧
      ∀ {T₀ t α : ℝ}, Real.exp (Real.exp 1) < T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        t ∈ E_gap δ_gap T₀ → 0 ≤ α → α ≤ 1 / Real.log T₀ →
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
          C_shift * ‖riemannZeta (((1 / 2 + 1 / Real.log T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
  obtain ⟨C_gap, hC_gap, hshift⟩ := HadamardBFH.hardgap_vertical_shift_E_gap hδ0 hδ_half
  have hκ_nn : 0 ≤ κ δ_gap := by unfold κ; exact div_nonneg (by linarith) (by positivity)
  refine ⟨Real.exp (2 * (κ δ_gap + C_gap)), Real.exp_pos _,
    fun {T₀ t α} hTee hRH hHG htE hα0 hα_le => ?_⟩
  have hlogT_gt_e : Real.exp 1 < Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) hTee
  have hlogT_pos : 0 < Real.log T₀ := lt_trans (Real.exp_pos 1) hlogT_gt_e
  have hinv_lt_one : 1 / Real.log T₀ < 1 := by
    rw [div_lt_one hlogT_pos]
    exact lt_trans (Real.one_lt_exp_iff.mpr (by norm_num)) hlogT_gt_e
  rcases eq_or_lt_of_le hα_le with rfl | hα_lt
  · have hge1 : (1 : ℝ) ≤ Real.exp (2 * (κ δ_gap + C_gap)) :=
      Real.one_le_exp (by linarith)
    have hnn : 0 ≤ ‖riemannZeta (((1 / 2 + 1 / Real.log T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) :=
      Real.rpow_nonneg (norm_nonneg _) _
    nlinarith
  · set δ : ℝ := 1 / Real.log T₀ - α
    have hδ_pos : 0 < δ := sub_pos.mpr hα_lt
    have hsum_eq : α + δ = 1 / Real.log T₀ := by ring
    have hsum_le : α + δ ≤ 3 / 2 := by linarith
    have hlog := hshift hRH hHG htE hα0 hδ_pos hsum_le
    have hcast : (1 / 2 + α + δ : ℝ) = 1 / 2 + 1 / Real.log T₀ := by ring
    rw [hcast] at hlog
    have ht_pos : 0 < t := lt_of_lt_of_le (lt_trans (Real.exp_pos _) hTee) htE.1
    have hT₀_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hTee
    have ht_lt : t / (2 * Real.pi) ≤ T₀ := by
      rw [div_le_iff₀ (by positivity)]
      have ht2 : t ≤ 2 * T₀ := htE.2.1
      nlinarith [Real.pi_gt_three]
    have hlogt_le : Real.log (t / (2 * Real.pi)) ≤ Real.log T₀ :=
      Real.log_le_log (by positivity) ht_lt
    have hκ_bound : κ δ_gap * δ * Real.log (t / (2 * Real.pi)) ≤ κ δ_gap := by
      have hδ_le : δ ≤ 1 / Real.log T₀ := by dsimp only [δ]; linarith
      have h1 : δ * Real.log (t / (2 * Real.pi)) ≤ δ * Real.log T₀ :=
        mul_le_mul_of_nonneg_left hlogt_le hδ_pos.le
      have h2 : δ * Real.log T₀ ≤ 1 := by
        calc δ * Real.log T₀ ≤ (1 / Real.log T₀) * Real.log T₀ :=
              mul_le_mul_of_nonneg_right hδ_le hlogT_pos.le
          _ = 1 := one_div_mul_cancel hlogT_pos.ne'
      have h3 : δ * Real.log (t / (2 * Real.pi)) ≤ 1 := h1.trans h2
      calc κ δ_gap * δ * Real.log (t / (2 * Real.pi))
          = κ δ_gap * (δ * Real.log (t / (2 * Real.pi))) := by ring
        _ ≤ κ δ_gap * 1 := mul_le_mul_of_nonneg_left h3 hκ_nn
        _ = κ δ_gap := mul_one _
    have hlog_bd : Real.log (‖riemannZeta (((1 / 2 + 1 / Real.log T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤ κ δ_gap + C_gap := by
      linarith
    have hζ1_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · intro h0
        have hd := htE.2.2 t (by simpa using h0)
        rw [sub_self, abs_zero] at hd
        have hT₀_4pi : 4 * Real.pi < T₀ := hHG.2.2.1
        have hlt_pos : 0 < Real.log (t / (2 * Real.pi)) := by
          apply Real.log_pos; rw [one_lt_div (by positivity)]; linarith [htE.1]
        have : 0 < (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / Real.log (t / (2 * Real.pi))) := by positivity
        linarith
      · exact riemannZeta_ne_zero_of_re_gt_half hRH (by simp; linarith) (fun h => by
          have := congrArg Complex.im h; simp at this; linarith)
    have hζ2_ne : riemannZeta (((1 / 2 + 1 / Real.log T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_re_gt_half hRH (by simp; positivity) (fun h => by
        have := congrArg Complex.im h; simp at this; linarith)
    have h1_pos : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr hζ1_ne
    have h2_pos : 0 < ‖riemannZeta (((1 / 2 + 1 / Real.log T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr hζ2_ne
    have hratio : ‖riemannZeta (((1 / 2 + 1 / Real.log T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.exp (κ δ_gap + C_gap) := by
      rw [← Real.exp_log (div_pos h2_pos h1_pos)]
      exact Real.exp_le_exp.mpr hlog_bd
    have hmul : ‖riemannZeta (((1 / 2 + 1 / Real.log T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.exp (κ δ_gap + C_gap) *
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      (div_le_iff₀ h1_pos).mp hratio
    have hsq : ‖riemannZeta (((1 / 2 + 1 / Real.log T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        Real.exp (2 * (κ δ_gap + C_gap)) *
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      have hsq0 := pow_le_pow_left₀ h2_pos.le hmul 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsq0
      simpa [Nat.cast_ofNat] using hsq0
    have hinv_eq : ∀ x : ℝ, 0 < x → x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := fun x hx => by
      rw [Real.rpow_neg hx.le, Real.rpow_two]
    rw [hinv_eq _ h1_pos, hinv_eq _ h2_pos, inv_eq_one_div, inv_eq_one_div,
        mul_one_div, div_le_div_iff₀ (sq_pos_of_pos h1_pos) (sq_pos_of_pos h2_pos)]
    linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness: constant function `f(z) = 1` satisfies
`holomorphic_norm_rpow_le_disk_avg` on `ball 0 1` at `q = 2`, and the near-line `E_gap` shift
instantiates cleanly at `δ_gap = 1 / 2`. -/
example :
    (‖(1 : ℂ)‖ ^ (2 : ℝ) ≤
      (1 / (Real.pi * (1 : ℝ) ^ 2)) * ∫ _z in ball (0 : ℂ) 1, ‖(1 : ℂ)‖ ^ (2 : ℝ)) ∧
    (∃ C_shift : ℝ, 0 < C_shift ∧
      ∀ {T₀ t α : ℝ}, Real.exp (Real.exp 1) < T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
        t ∈ E_gap (1 / 2) T₀ → 0 ≤ α → α ≤ 1 / Real.log T₀ →
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
          C_shift * ‖riemannZeta (((1 / 2 + 1 / Real.log T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) :=
  ⟨holomorphic_norm_rpow_le_disk_avg (f := fun _ => (1 : ℂ)) (c := 0) (R := 1) (q := 2)
    one_pos (by norm_num) ⟨differentiableOn_const 1, continuousOn_const⟩,
   zeta_inv_sq_near_line_shift_E_gap (by norm_num) le_rfl⟩

end HardGapBarrier1.SubharmonicDisk
