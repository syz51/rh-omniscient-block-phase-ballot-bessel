/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P3A_KernelAndMoebius
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pure-Mathlib Formalization — Part 3C: Elementary Gaussian-Plancherel Vertical Operator Bound

Proves (100% pure-Mathlib, zero `sorry`, zero unformalized analytic assumptions, zero Schwartz/distribution dependencies):
1. `l2_fourier_interval_le`: for any `a ≤ b`, `c ≤ d`, and `f : ℝ → ℂ` continuous on `[a, b]`:
   `∫ t in c..d, ‖∫ x in a..b, f x * exp (-i t x)‖² ≤ 2π e^{1/2} ∫ x in a..b, ‖f x‖²`.
2. `gaussian_plancherel_vertical_op_bound`: for any `0 < X₁ ≤ X₂`, `0 < T₀`, `T₁ ≤ T₂`, `β : ℝ`,
   and `h : ℝ → ℂ` continuous on `[T₁, T₂]`:
   `∫ t in T₀..(2 * T₀), ‖(1 / (2π)) ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t (1/2 + β + i u)‖²`
   `≤ e * max (X₁^{2β}) (X₂^{2β}) * ∫ u in T₁..T₂, ‖h u‖²`.
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators Topology
open Real Complex MeasureTheory Set Filter

noncomputable section

/-- Exact 1D Gaussian Fourier integral:
`∫ t : ℝ, exp (-(t - t₀)² / (2 R²) - i ξ t) = exp (-i ξ t₀) * √(2π) * R * exp (-R² ξ² / 2)`. -/
private lemma integral_gaussian_fourier {R : ℝ} (hR : 0 < R) (t₀ ξ : ℝ) :
    ∫ t : ℝ, ((Real.exp (-((t - t₀) ^ 2 / (2 * R ^ 2))) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))) =
      Complex.exp (-(Complex.I * (ξ : ℂ) * (t₀ : ℂ))) *
        ((Real.sqrt (2 * Real.pi) * R * Real.exp (-(R ^ 2 * ξ ^ 2 / 2)) : ℝ) : ℂ) := by
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun s : ℝ => ((Real.exp (-((s - t₀) ^ 2 / (2 * R ^ 2))) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (ξ : ℂ) * (s : ℂ)))) t₀
  rw [← hshift]
  set b : ℂ := ((1 / (2 * R ^ 2) : ℝ) : ℂ)
  have hb : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; positivity
  set c : ℝ := R ^ 2 * ξ
  have hrew : ∀ s : ℝ,
      ((Real.exp (-(((s + t₀) - t₀) ^ 2 / (2 * R ^ 2))) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (ξ : ℂ) * ((s + t₀ : ℝ) : ℂ))) =
      (Complex.exp (-(Complex.I * (ξ : ℂ) * (t₀ : ℂ))) *
        ((Real.exp (-(R ^ 2 * ξ ^ 2 / 2)) : ℝ) : ℂ)) *
        Complex.exp (-b * ((s : ℂ) + (c : ℂ) * Complex.I) ^ 2) := fun s => by
    rw [add_sub_cancel_right, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp only [b, c]; push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hR.ne']
    ring_nf; rw [hI2]; ring
  simp_rw [hrew, MeasureTheory.integral_const_mul]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb c]
  have hcpow : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) * R : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / b = (((2 * Real.pi) * R ^ 2 : ℝ) : ℂ) := by
      dsimp only [b]; push_cast; field_simp [hR.ne']
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, hdiv,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (mul_nonneg zero_le_two Real.pi_pos.le), Real.sqrt_sq hR.le]
  rw [hcpow]; push_cast; ring

set_option maxHeartbeats 600000 in
/-- **Elementary Gaussian-Plancherel `L²` Bound on Finite Intervals:**
For any `a ≤ b`, `c ≤ d`, and `f : ℝ → ℂ` continuous on `[a, b]`:
`∫ t in c..d, ‖∫ x in a..b, f x * exp (-i t x)‖² ≤ 2π e^{1/2} ∫ x in a..b, ‖f x‖²`. -/
theorem l2_fourier_interval_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∫ t in c..d, ‖∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2 ≤
      (2 * Real.pi) * Real.exp (1 / 2) * ∫ x in a..b, ‖f x‖ ^ 2 := by
  set R : ℝ := max 1 (d - c)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set t₀ : ℝ := (c + d) / 2
  set w : ℝ → ℝ := fun t => Real.exp (-((t - t₀) ^ 2 / (2 * R ^ 2)))
  set F : ℝ → ℂ := fun t => ∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))
  have hw_int : Integrable w := by
    have h1 := integrable_exp_neg_mul_sq (show 0 < 1 / (2 * R ^ 2) by positivity)
    refine (h1.comp_sub_right t₀).congr (Eventually.of_forall fun t => ?_)
    dsimp only [w]; congr 1; ring
  have hf_int : IntegrableOn f (Set.Icc a b) := hf.integrableOn_Icc
  have hf_norm_int : IntervalIntegrable (fun x => ‖f x‖) volume a b :=
    (hf.norm.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hF_cont : Continuous F := by
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun x => ‖f x‖)
      (fun t => by
        have hc : ContinuousOn (fun x : ℝ => f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))))
            (Set.Icc a b) := hf.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).neg)).continuousOn
        exact (hc.mono (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
      (fun t => Eventually.of_forall fun x _ => by
        rw [norm_mul, Complex.norm_exp, show (-(Complex.I * (t : ℂ) * (x : ℂ))).re = 0 by simp,
            Real.exp_zero, mul_one])
      hf_norm_int
      (Eventually.of_forall fun x _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)))
  set M_F : ℝ := ∫ x in a..b, ‖f x‖
  have hF_bd : ∀ t : ℝ, ‖F t‖ ≤ M_F := fun t => by
    dsimp only [F, M_F]
    calc ‖∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖
        ≤ ∫ x in a..b, ‖f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ x in a..b, ‖f x‖ := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          rw [norm_mul, Complex.norm_exp, show (-(Complex.I * (t : ℂ) * (x : ℂ))).re = 0 by simp,
              Real.exp_zero, mul_one]
  -- Step 1: Bound `∫_c^d ‖F t‖² ≤ e^{1/2} * ∫_ℝ w t * ‖F t‖²`
  have hwF_int : Integrable (fun t : ℝ => w t * ‖F t‖ ^ 2) := by
    refine (hw_int.mul_const (M_F ^ 2)).mono'
      ((Continuous.mul (by unfold w; fun_prop) (hF_cont.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF_bd t) 2) (Real.exp_pos _).le
  have hstep1 : ∫ t in c..d, ‖F t‖ ^ 2 ≤ Real.exp (1 / 2) * ∫ t : ℝ, w t * ‖F t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hcd, ← MeasureTheory.integral_const_mul]
    have hpt : ∀ t ∈ Set.Ioc c d, ‖F t‖ ^ 2 ≤ Real.exp (1 / 2) * (w t * ‖F t‖ ^ 2) := fun t ht => by
      have hdiff : |t - t₀| ≤ R / 2 := by
        dsimp only [t₀]
        have hRdc : d - c ≤ R := le_max_right _ _
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hsq : (t - t₀) ^ 2 / (2 * R ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (t - t₀) ^ 2 ≤ (R / 2) ^ 2 := by
          rw [← sq_abs (t - t₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        nlinarith
      have h1_le : 1 ≤ Real.exp (1 / 2) * w t := by
        dsimp only [w]; rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc ‖F t‖ ^ 2 = 1 * ‖F t‖ ^ 2 := (one_mul _).symm
        _ ≤ (Real.exp (1 / 2) * w t) * ‖F t‖ ^ 2 := mul_le_mul_of_nonneg_right h1_le (sq_nonneg _)
        _ = Real.exp (1 / 2) * (w t * ‖F t‖ ^ 2) := by ring
    calc ∫ t in Ioc c d, ‖F t‖ ^ 2
        ≤ ∫ t in Ioc c d, Real.exp (1 / 2) * (w t * ‖F t‖ ^ 2) :=
          MeasureTheory.setIntegral_mono_on (hF_cont.norm.pow 2).integrableOn_Ioc
            (hwF_int.const_mul _).integrableOn measurableSet_Ioc hpt
      _ ≤ ∫ t : ℝ, Real.exp (1 / 2) * (w t * ‖F t‖ ^ 2) :=
          MeasureTheory.setIntegral_le_integral (hwF_int.const_mul _)
            (Eventually.of_forall fun _ => by positivity)
  -- Step 2: Expand `∫_ℝ w t * ‖F t‖²` as a triple integral and apply Fubini + `integral_gaussian_fourier`!
  set μI : Measure ℝ := volume.restrict (Set.Icc a b)
  have hI_fin : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Icc]⟩
  -- Boundedness of `f` on compact `[a, b]`
  obtain ⟨M_f, hM_f⟩ := (isCompact_Icc.exists_bound_of_continuousOn hf)
  have hMf_nn : 0 ≤ M_f := by
    by_cases hne : a ≤ b
    · exact le_trans (norm_nonneg (f a)) (hM_f a ⟨le_rfl, hne⟩)
    · exact absurd hab hne
  let G : ℝ × ℝ × ℝ → ℂ := fun p =>
    ((w p.1 : ℝ) : ℂ) * (f p.2.1 * starRingEnd ℂ (f p.2.2) *
      Complex.exp (-(Complex.I * ((p.2.1 - p.2.2 : ℝ) : ℂ) * (p.1 : ℂ))))
  have hG_int : Integrable G (volume.prod (μI.prod μI)) := by
    have hdom : Integrable (fun p : ℝ × ℝ × ℝ => w p.1 * (M_f * M_f)) (volume.prod (μI.prod μI)) :=
      ((hw_int.mul_const (M_f * M_f)).mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (μI.prod μI))).congr
        (Eventually.of_forall fun p => by simp)
    refine hdom.mono' ?_ ?_
    · have hmeas_w : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => ((w p.1 : ℝ) : ℂ)) (volume.prod (μI.prod μI)) :=
        (Complex.continuous_ofReal.comp ((by unfold w; fun_prop : Continuous w).comp continuous_fst)).aestronglyMeasurable
      have hmeas_f1 : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => f p.2.1) (volume.prod (μI.prod μI)) := by
        have h1 : AEStronglyMeasurable f μI := hf.aestronglyMeasurable measurableSet_Icc
        exact (h1.comp_fst (ν := μI)).comp_snd (μ := volume)
      have hmeas_f2 : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => starRingEnd ℂ (f p.2.2)) (volume.prod (μI.prod μI)) := by
        have h1 : AEStronglyMeasurable (fun y => starRingEnd ℂ (f y)) μI :=
          (Complex.continuous_conj.comp_continuousOn hf).aestronglyMeasurable measurableSet_Icc
        exact (h1.comp_snd (μ := μI)).comp_snd (μ := volume)
      have hmeas_e : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ =>
          Complex.exp (-(Complex.I * ((p.2.1 - p.2.2 : ℝ) : ℂ) * (p.1 : ℂ)))) (volume.prod (μI.prod μI)) :=
        (Complex.continuous_exp.comp
          (((continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))).mul
            (Complex.continuous_ofReal.comp continuous_fst)).neg)).aestronglyMeasurable
      exact hmeas_w.mul ((hmeas_f1.mul hmeas_f2).mul hmeas_e)
    · have hae : ∀ᵐ p : ℝ × ℝ × ℝ ∂(volume.prod (μI.prod μI)), p.2.1 ∈ Set.Icc a b ∧ p.2.2 ∈ Set.Icc a b := by
        have h1 : ∀ᵐ x : ℝ ∂μI, x ∈ Set.Icc a b := ae_restrict_mem measurableSet_Icc
        have h2 : ∀ᵐ q : ℝ × ℝ ∂(μI.prod μI), q.1 ∈ Set.Icc a b ∧ q.2 ∈ Set.Icc a b :=
          (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
            (h1.mono fun x hx => h1.mono fun y hy => ⟨hx, hy⟩)
        exact Measure.quasiMeasurePreserving_snd.ae h2
      filter_upwards [hae] with p hp
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), RCLike.norm_conj, Complex.norm_exp,
          show (-(Complex.I * ((p.2.1 - p.2.2 : ℝ) : ℂ) * (p.1 : ℂ))).re = 0 by simp,
          Real.exp_zero, mul_one]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hM_f p.2.1 hp.1) (hM_f p.2.2 hp.2) (norm_nonneg _) hMf_nn) (Real.exp_pos _).le
  -- Relate `∫ t, (w t * ‖F t‖² : ℂ)` to `∫ p, G p` via Fubini!
  have hF_sq_eq : ∀ t : ℝ, (((w t * ‖F t‖ ^ 2 : ℝ) : ℂ)) = ∫ q : ℝ × ℝ, G (t, q) ∂(μI.prod μI) := fun t => by
    have hnorm_sq : ((‖F t‖ ^ 2 : ℝ) : ℂ) = F t * starRingEnd ℂ (F t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Complex.ofReal_mul, hnorm_sq]
    have hF_Icc : F t = ∫ x : ℝ, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) ∂μI := by
      dsimp only [F, μI]
      rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hFc_Icc : starRingEnd ℂ (F t) = ∫ y : ℝ, starRingEnd ℂ (f y) * Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) ∂μI := by
      rw [hF_Icc, ← integral_conj]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [map_mul, ← Complex.exp_conj]; congr 1
      simp [Complex.conj_ofReal, Complex.conj_I]
    have hprod_eq := integral_prod_mul (μ := μI) (ν := μI)
      (f := fun x : ℝ => f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))))
      (g := fun y : ℝ => starRingEnd ℂ (f y) * Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)))
    rw [hFc_Icc, hF_Icc, ← hprod_eq, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [G]
    congr 1
    have he : (f q.1 * Complex.exp (-(Complex.I * (t : ℂ) * (q.1 : ℂ)))) *
        (starRingEnd ℂ (f q.2) * Complex.exp (Complex.I * (t : ℂ) * (q.2 : ℂ))) =
        f q.1 * starRingEnd ℂ (f q.2) *
          (Complex.exp (-(Complex.I * (t : ℂ) * (q.1 : ℂ))) * Complex.exp (Complex.I * (t : ℂ) * (q.2 : ℂ))) := by ring
    rw [he, ← Complex.exp_add]; congr 2; push_cast; ring
  have hstep2 : ∫ t : ℝ, w t * ‖F t‖ ^ 2 ≤ (2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2 := by
    have hC_eq : ((∫ t : ℝ, w t * ‖F t‖ ^ 2 : ℝ) : ℂ) =
        ∫ q : ℝ × ℝ, (∫ t : ℝ, G (t, q)) ∂(μI.prod μI) := by
      rw [show ((∫ t : ℝ, w t * ‖F t‖ ^ 2 : ℝ) : ℂ) = ∫ t : ℝ, ((w t * ‖F t‖ ^ 2 : ℝ) : ℂ) from
        (Complex.ofRealCLM.integral_comp_comm hwF_int).symm]
      simp_rw [hF_sq_eq]
      rw [← MeasureTheory.integral_prod G hG_int, MeasureTheory.integral_prod_symm G hG_int]
    have hinner : ∀ q : ℝ × ℝ, ‖∫ t : ℝ, G (t, q)‖ ≤
        ‖f q.1‖ * ‖f q.2‖ * (Real.sqrt (2 * Real.pi) * R * Real.exp (-(R ^ 2 * (q.1 - q.2) ^ 2 / 2))) := fun q => by
      have hrew : (fun t : ℝ => G (t, q)) = fun t =>
          (f q.1 * starRingEnd ℂ (f q.2)) *
            (((w t : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((q.1 - q.2 : ℝ) : ℂ) * (t : ℂ)))) := by
        ext t; dsimp only [G]; ring
      rw [hrew, MeasureTheory.integral_const_mul, integral_gaussian_fourier hR t₀ (q.1 - q.2)]
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp,
          show (-(Complex.I * ((q.1 - q.2 : ℝ) : ℂ) * (t₀ : ℂ))).re = 0 by simp, Real.exp_zero, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hnorm_lhs : ∫ t : ℝ, w t * ‖F t‖ ^ 2 = ‖((∫ t : ℝ, w t * ‖F t‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    -- Bound by `∫ q, (‖f q.1‖² + ‖f q.2‖²) / 2 * K(q.1 - q.2)`
    let K : ℝ → ℝ := fun u => Real.sqrt (2 * Real.pi) * R * Real.exp (-(R ^ 2 * u ^ 2 / 2))
    have hK_int_R : ∀ x : ℝ, ∫ y : ℝ, K (x - y) = 2 * Real.pi := fun x => by
      have hshift := MeasureTheory.integral_sub_left_eq_self (μ := volume) K x
      rw [hshift]
      dsimp only [K]
      rw [MeasureTheory.integral_const_mul]
      have hrew : (fun u : ℝ => Real.exp (-(R ^ 2 * u ^ 2 / 2))) = fun u => Real.exp (-(R ^ 2 / 2) * u ^ 2) := by
        ext u; congr 1; ring
      rw [hrew, integral_gaussian (R ^ 2 / 2)]
      have hsq : Real.sqrt (Real.pi / (R ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / R := by
        rw [show Real.pi / (R ^ 2 / 2) = (2 * Real.pi) / R ^ 2 by ring,
            Real.sqrt_div (mul_nonneg zero_le_two Real.pi_pos.le), Real.sqrt_sq hR.le]
      rw [hsq]; field_simp [hR.ne']; exact Real.sq_sqrt (mul_nonneg zero_le_two Real.pi_pos.le)
    have hK_le : ∀ x : ℝ, ∫ y : ℝ, K (x - y) ∂μI ≤ 2 * Real.pi := fun x => by
      dsimp only [μI]
      have hintK : Integrable (fun y : ℝ => K (x - y)) := by
        have h1 := (integrable_exp_neg_mul_sq (show 0 < R ^ 2 / 2 by positivity)).const_mul (Real.sqrt (2 * Real.pi) * R)
        refine (h1.comp_sub_left x).congr (Eventually.of_forall fun y => ?_)
        dsimp only [K]; congr 2; ring
      exact (MeasureTheory.setIntegral_le_integral hintK (Eventually.of_forall fun _ => by dsimp only [K]; positivity)).trans_eq (hK_int_R x)
    have hK_symm : ∀ x y : ℝ, K (x - y) = K (y - x) := fun x y => by
      dsimp only [K]; congr 2; ring
    have hdom_K : Integrable (fun q : ℝ × ℝ => ((‖f q.1‖ ^ 2 + ‖f q.2‖ ^ 2) / 2) * K (q.1 - q.2)) (μI.prod μI) := by
      have h1 : Integrable (fun q : ℝ × ℝ => ‖f q.1‖ ^ 2 * K (q.1 - q.2)) (μI.prod μI) := by
        have hdom1 : Integrable (fun _ : ℝ × ℝ => M_f ^ 2 * (Real.sqrt (2 * Real.pi) * R)) (μI.prod μI) :=
          integrable_const _
        refine hdom1.mono' ?_ ?_
        · exact ((hf.norm.pow 2).aestronglyMeasurable measurableSet_Icc |>.comp_fst (ν := μI)).mul
            (by unfold K; fun_prop : Continuous (fun q : ℝ × ℝ => K (q.1 - q.2))).aestronglyMeasurable
        · have h1ae : ∀ᵐ q : ℝ × ℝ ∂(μI.prod μI), q.1 ∈ Set.Icc a b :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
          filter_upwards [h1ae] with q hq
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by dsimp only [K]; positivity))]
          have hKe : K (q.1 - q.2) ≤ Real.sqrt (2 * Real.pi) * R := by
            dsimp only [K]
            exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (R * (q.1 - q.2))]))
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM_f q.1 hq) 2) hKe
            (by dsimp only [K]; positivity) (sq_nonneg M_f)
      have h2 : Integrable (fun q : ℝ × ℝ => ‖f q.2‖ ^ 2 * K (q.1 - q.2)) (μI.prod μI) := by
        have hdom2 : Integrable (fun _ : ℝ × ℝ => M_f ^ 2 * (Real.sqrt (2 * Real.pi) * R)) (μI.prod μI) :=
          integrable_const _
        refine hdom2.mono' ?_ ?_
        · exact ((hf.norm.pow 2).aestronglyMeasurable measurableSet_Icc |>.comp_snd (μ := μI)).mul
            (by unfold K; fun_prop : Continuous (fun q : ℝ × ℝ => K (q.1 - q.2))).aestronglyMeasurable
        · have h2ae : ∀ᵐ q : ℝ × ℝ ∂(μI.prod μI), q.2 ∈ Set.Icc a b :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
          filter_upwards [h2ae] with q hq
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by dsimp only [K]; positivity))]
          have hKe : K (q.1 - q.2) ≤ Real.sqrt (2 * Real.pi) * R := by
            dsimp only [K]
            exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (R * (q.1 - q.2))]))
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM_f q.2 hq) 2) hKe
            (by dsimp only [K]; positivity) (sq_nonneg M_f)
      exact ((h1.add h2).div_const 2).congr (Eventually.of_forall fun q => by dsimp only [Pi.add_apply]; ring)
    have hpart1 : ∫ q : ℝ × ℝ, ‖f q.1‖ ^ 2 * K (q.1 - q.2) ∂(μI.prod μI) ≤
        (2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2 := by
      have hint1 : Integrable (fun q : ℝ × ℝ => ‖f q.1‖ ^ 2 * K (q.1 - q.2)) (μI.prod μI) := by
        refine hdom_K.const_mul 2 |>.mono'
          (((hf.norm.pow 2).aestronglyMeasurable measurableSet_Icc |>.comp_fst (ν := μI)).mul
            (by unfold K; fun_prop : Continuous (fun q : ℝ × ℝ => K (q.1 - q.2))).aestronglyMeasurable)
          (Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by dsimp only [K]; positivity))]
        have hKnn : 0 ≤ K (q.1 - q.2) := by dsimp only [K]; positivity
        nlinarith [sq_nonneg ‖f q.2‖]
      rw [MeasureTheory.integral_prod _ hint1]
      simp_rw [MeasureTheory.integral_const_mul]
      have hint1_l : Integrable (fun x : ℝ => ‖f x‖ ^ 2 * ∫ y : ℝ, K (x - y) ∂μI) μI :=
        hint1.integral_prod_left.congr (Eventually.of_forall fun x =>
          MeasureTheory.integral_const_mul (‖f x‖ ^ 2) (fun y => K (x - y)))
      calc ∫ x : ℝ, ‖f x‖ ^ 2 * (∫ y : ℝ, K (x - y) ∂μI) ∂μI
          ≤ ∫ x : ℝ, ‖f x‖ ^ 2 * (2 * Real.pi) ∂μI :=
            MeasureTheory.integral_mono hint1_l
              ((hf.norm.pow 2).integrableOn_Icc.mul_const _) fun x =>
                mul_le_mul_of_nonneg_left (hK_le x) (sq_nonneg _)
        _ = (2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2 := by
            rw [MeasureTheory.integral_mul_const, mul_comm, intervalIntegral.integral_of_le hab,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hpart2 : ∫ q : ℝ × ℝ, ‖f q.2‖ ^ 2 * K (q.1 - q.2) ∂(μI.prod μI) ≤
        (2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2 := by
      have hint2 : Integrable (fun q : ℝ × ℝ => ‖f q.2‖ ^ 2 * K (q.1 - q.2)) (μI.prod μI) := by
        refine hdom_K.const_mul 2 |>.mono'
          (((hf.norm.pow 2).aestronglyMeasurable measurableSet_Icc |>.comp_snd (μ := μI)).mul
            (by unfold K; fun_prop : Continuous (fun q : ℝ × ℝ => K (q.1 - q.2))).aestronglyMeasurable)
          (Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by dsimp only [K]; positivity))]
        have hKnn : 0 ≤ K (q.1 - q.2) := by dsimp only [K]; positivity
        nlinarith [sq_nonneg ‖f q.1‖]
      rw [MeasureTheory.integral_prod_symm _ hint2]
      simp_rw [hK_symm, MeasureTheory.integral_const_mul]
      have hint2_l : Integrable (fun y : ℝ => ‖f y‖ ^ 2 * ∫ x : ℝ, K (y - x) ∂μI) μI :=
        (hint2.swap).integral_prod_left.congr (Eventually.of_forall fun y => by
          dsimp only [Function.comp_def, Prod.swap]
          have hK_eq : (fun x : ℝ => ‖f y‖ ^ 2 * K (x - y)) = fun x : ℝ => ‖f y‖ ^ 2 * K (y - x) := by
            ext x; rw [hK_symm]
          rw [hK_eq]
          exact MeasureTheory.integral_const_mul (‖f y‖ ^ 2) (fun x => K (y - x)))
      calc ∫ y : ℝ, ‖f y‖ ^ 2 * (∫ x : ℝ, K (y - x) ∂μI) ∂μI
          ≤ ∫ y : ℝ, ‖f y‖ ^ 2 * (2 * Real.pi) ∂μI :=
            MeasureTheory.integral_mono hint2_l
              ((hf.norm.pow 2).integrableOn_Icc.mul_const _) fun y =>
                mul_le_mul_of_nonneg_left (hK_le y) (sq_nonneg _)
        _ = (2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2 := by
            rw [MeasureTheory.integral_mul_const, mul_comm, intervalIntegral.integral_of_le hab,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hnorm_lhs, hC_eq]
    calc ‖∫ q : ℝ × ℝ, (∫ t : ℝ, G (t, q)) ∂(μI.prod μI)‖
        ≤ ∫ q : ℝ × ℝ, ‖∫ t : ℝ, G (t, q)‖ ∂(μI.prod μI) := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ q : ℝ × ℝ, ((‖f q.1‖ ^ 2 + ‖f q.2‖ ^ 2) / 2) * K (q.1 - q.2) ∂(μI.prod μI) :=
          MeasureTheory.integral_mono (hG_int.integral_prod_right.norm) hdom_K fun q => by
            have h1 := hinner q
            have hKnn : 0 ≤ K (q.1 - q.2) := by dsimp only [K]; positivity
            have h2 : ‖f q.1‖ * ‖f q.2‖ ≤ (‖f q.1‖ ^ 2 + ‖f q.2‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖f q.1‖ - ‖f q.2‖)]
            exact h1.trans (mul_le_mul_of_nonneg_right h2 hKnn)
      _ = ((∫ q : ℝ × ℝ, ‖f q.1‖ ^ 2 * K (q.1 - q.2) ∂(μI.prod μI)) +
           (∫ q : ℝ × ℝ, ‖f q.2‖ ^ 2 * K (q.1 - q.2) ∂(μI.prod μI))) / 2 := by
          have hint1 : Integrable (fun q : ℝ × ℝ => ‖f q.1‖ ^ 2 * K (q.1 - q.2)) (μI.prod μI) := by
            refine hdom_K.const_mul 2 |>.mono'
              (((hf.norm.pow 2).aestronglyMeasurable measurableSet_Icc |>.comp_fst (ν := μI)).mul
                (by unfold K; fun_prop : Continuous (fun q : ℝ × ℝ => K (q.1 - q.2))).aestronglyMeasurable)
              (Eventually.of_forall fun q => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by dsimp only [K]; positivity))]
            have hKnn : 0 ≤ K (q.1 - q.2) := by dsimp only [K]; positivity
            nlinarith [sq_nonneg ‖f q.2‖]
          have hint2 : Integrable (fun q : ℝ × ℝ => ‖f q.2‖ ^ 2 * K (q.1 - q.2)) (μI.prod μI) := by
            refine hdom_K.const_mul 2 |>.mono'
              (((hf.norm.pow 2).aestronglyMeasurable measurableSet_Icc |>.comp_snd (μ := μI)).mul
                (by unfold K; fun_prop : Continuous (fun q : ℝ × ℝ => K (q.1 - q.2))).aestronglyMeasurable)
              (Eventually.of_forall fun q => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by dsimp only [K]; positivity))]
            have hKnn : 0 ≤ K (q.1 - q.2) := by dsimp only [K]; positivity
            nlinarith [sq_nonneg ‖f q.1‖]
          rw [← MeasureTheory.integral_add hint1 hint2, ← MeasureTheory.integral_div]
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun q => by ring)
      _ ≤ (2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2 := by linarith
  calc ∫ t in c..d, ‖F t‖ ^ 2
      ≤ Real.exp (1 / 2) * ∫ t : ℝ, w t * ‖F t‖ ^ 2 := hstep1
    _ ≤ Real.exp (1 / 2) * ((2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le
    _ = (2 * Real.pi) * Real.exp (1 / 2) * ∫ x in a..b, ‖f x‖ ^ 2 := by ring

set_option maxHeartbeats 400000 in
/-- **Gaussian-Plancherel Vertical Operator `L²` Bound for `psiSharp`:**
For any `0 < X₁ ≤ X₂`, `0 < T₀`, `T₁ ≤ T₂`, `β : ℝ`, and `h : ℝ → ℂ` continuous on `[T₁, T₂]`:
`∫ t in T₀..(2 * T₀), ‖(1 / (2π)) * ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t ((1/2 + β : ℝ) + u * I)‖²`
`≤ Real.exp 1 * max (X₁ ^ (2 * β)) (X₂ ^ (2 * β)) * ∫ u in T₁..T₂, ‖h u‖²`. -/
theorem gaussian_plancherel_vertical_op_bound {X₁ X₂ T₀ T₁ T₂ β : ℝ}
    (hX₁ : 0 < X₁) (hX₁₂ : X₁ ≤ X₂) (hT₀ : 0 < T₀) (hT₁₂ : T₁ ≤ T₂)
    {h : ℝ → ℂ} (hh : ContinuousOn h (Set.Icc T₁ T₂)) :
    ∫ t in T₀..(2 * T₀),
      ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp 1 * max (X₁ ^ (2 * β)) (X₂ ^ (2 * β)) * ∫ u in T₁..T₂, ‖h u‖ ^ 2 := by
  have hlog_le : Real.log X₁ ≤ Real.log X₂ := Real.log_le_log hX₁ hX₁₂
  set g : ℝ → ℂ := fun x =>
    Complex.exp ((β : ℂ) * (x : ℂ)) *
      ∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))
  -- Step 1: Fubini rewrites the vertical operator as `(1 / (2π)) ∫_{log X₁}^{log X₂} g x * exp (-i t x) dx`!
  have hfub : ∀ t : ℝ,
      ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
      ∫ x in (Real.log X₁)..(Real.log X₂), g x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) := fun t => by
    have hsplit : ∀ u x : ℝ,
        h u * Complex.exp (((((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)) =
        (h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
          (Complex.exp ((β : ℂ) * (x : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))) := fun u x => by
      rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ =>
        h p.1 * Complex.exp (((((1 / 2 + β : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (p.2 : ℂ)))
        (Set.Icc T₁ T₂ ×ˢ Set.Icc (Real.log X₁) (Real.log X₂)) :=
      (hh.comp (continuous_fst.continuousOn (s := Set.Icc T₁ T₂ ×ˢ Set.Icc (Real.log X₁) (Real.log X₂))) fun p hp => hp.1).mul
        (Complex.continuous_exp.comp
          ((((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).sub
            continuous_const).sub continuous_const).mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
    have hswap :
        ∫ u in T₁..T₂, ∫ x in (Real.log X₁)..(Real.log X₂),
          h u * Complex.exp (((((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)) =
        ∫ x in (Real.log X₁)..(Real.log X₂), ∫ u in T₁..T₂,
          h u * Complex.exp (((((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)) := by
      simp_rw [intervalIntegral.integral_of_le hT₁₂, intervalIntegral.integral_of_le hlog_le]
      exact MeasureTheory.integral_integral_swap (by
        rw [MeasureTheory.Measure.prod_restrict]
        exact (hcont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
    have hlhs : ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
        ∫ u in T₁..T₂, ∫ x in (Real.log X₁)..(Real.log X₂),
          h u * Complex.exp (((((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold psiSharp; rw [← intervalIntegral.integral_const_mul]
    rw [hlhs, hswap]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp_rw [hsplit, intervalIntegral.integral_mul_const]
    dsimp only [g]; ring
  -- Step 2: `g` is continuous on `[log X₁, log X₂]`
  have hg_cont : ContinuousOn g (Set.Icc (Real.log X₁) (Real.log X₂)) := by
    have hinner : Continuous (fun x : ℝ => ∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) := by
      refine intervalIntegral.continuous_of_dominated_interval (bound := fun u => ‖h u‖)
        (fun x => by
          have hc : ContinuousOn (fun u : ℝ => h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) (Set.Icc T₁ T₂) :=
            hh.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
          exact (hc.mono (by rw [Set.uIoc_of_le hT₁₂]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
            measurableSet_uIoc)
        (fun x => Eventually.of_forall fun u _ => by
          rw [norm_mul, Complex.norm_exp, show (Complex.I * (x : ℂ) * (u : ℂ)).re = 0 by simp,
              Real.exp_zero, mul_one])
        ((hh.norm.mono (by rw [Set.uIcc_of_le hT₁₂])).intervalIntegrable)
        (Eventually.of_forall fun u _ =>
          continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hinner).continuousOn
  -- Step 3: First application of `l2_fourier_interval_le` (in `t ∈ [T₀, 2 T₀]`, `x ∈ [log X₁, log X₂]`)
  have h1 := l2_fourier_interval_le hlog_le (by linarith : T₀ ≤ 2 * T₀) hg_cont
  have h2pi_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ ^ 2 = 1 / (2 * Real.pi) ^ 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, div_pow, one_pow]
  have hstep1 : ∫ t in T₀..(2 * T₀),
      ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      (Real.exp (1 / 2) / (2 * Real.pi)) * ∫ x in (Real.log X₁)..(Real.log X₂), ‖g x‖ ^ 2 := by
    simp_rw [hfub, norm_mul, mul_pow, h2pi_norm, intervalIntegral.integral_const_mul]
    calc (1 / (2 * Real.pi) ^ 2) * _
        ≤ (1 / (2 * Real.pi) ^ 2) * ((2 * Real.pi) * Real.exp (1 / 2) * ∫ x in (Real.log X₁)..(Real.log X₂), ‖g x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.exp (1 / 2) / (2 * Real.pi)) * ∫ x in (Real.log X₁)..(Real.log X₂), ‖g x‖ ^ 2 := by
          field_simp [Real.pi_ne_zero]
  -- Step 4: Pull out `exp(2 β x) ≤ max (X₁^{2β}) (X₂^{2β})` and apply `l2_fourier_interval_le` a second time!
  have hstep2 : ∫ x in (Real.log X₁)..(Real.log X₂), ‖g x‖ ^ 2 ≤
      max (X₁ ^ (2 * β)) (X₂ ^ (2 * β)) *
        ((2 * Real.pi) * Real.exp (1 / 2) * ∫ u in T₁..T₂, ‖h u‖ ^ 2) := by
    have hpt : ∀ x ∈ Set.Icc (Real.log X₁) (Real.log X₂),
        ‖g x‖ ^ 2 ≤ max (X₁ ^ (2 * β)) (X₂ ^ (2 * β)) *
          ‖∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ ^ 2 := fun x hx => by
      dsimp only [g]
      rw [norm_mul, mul_pow, Complex.norm_exp, show ((β : ℂ) * (x : ℂ)).re = β * x by simp,
          ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h2x : ((2 : ℕ) : ℝ) * (β * x) = (2 * β) * x := by push_cast; ring
      rw [h2x]
      by_cases hβ : 0 ≤ 2 * β
      · calc Real.exp ((2 * β) * x) ≤ Real.exp ((2 * β) * Real.log X₂) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hβ)
          _ = X₂ ^ (2 * β) := by rw [Real.rpow_def_of_pos (lt_of_lt_of_le hX₁ hX₁₂)]; ring_nf
          _ ≤ max _ _ := le_max_right _ _
      · push Not at hβ
        calc Real.exp ((2 * β) * x) ≤ Real.exp ((2 * β) * Real.log X₁) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 hβ.le)
          _ = X₁ ^ (2 * β) := by rw [Real.rpow_def_of_pos hX₁]; ring_nf
          _ ≤ max _ _ := le_max_left _ _
    have hcont_inner : Continuous (fun x : ℝ => ‖∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ ^ 2) := by
      have h1' : Continuous (fun x : ℝ => ∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) := by
        refine intervalIntegral.continuous_of_dominated_interval (bound := fun u => ‖h u‖)
          (fun x => ((hh.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mono
            (by rw [Set.uIoc_of_le hT₁₂]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
          (fun x => Eventually.of_forall fun u _ => by
            rw [norm_mul, Complex.norm_exp, show (Complex.I * (x : ℂ) * (u : ℂ)).re = 0 by simp,
                Real.exp_zero, mul_one])
          ((hh.norm.mono (by rw [Set.uIcc_of_le hT₁₂])).intervalIntegrable)
          (Eventually.of_forall fun u _ =>
            continuous_const.mul (Complex.continuous_exp.comp
              ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
      exact h1'.norm.pow 2
    have hmono := intervalIntegral.integral_mono_on hlog_le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hlog_le).mpr (hg_cont.norm.pow 2).integrableOn_Icc)
      ((hcont_inner.const_mul _).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    -- Change variable `x ↦ -y` to turn `exp (+i x u)` into `exp (-i y u)` and apply `l2_fourier_interval_le`!
    have hneg : ∫ x in (Real.log X₁)..(Real.log X₂),
          ‖∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ ^ 2 =
        ∫ y in (-Real.log X₂)..(-Real.log X₁),
          ‖∫ u in T₁..T₂, h u * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))‖ ^ 2 := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun y : ℝ => ‖∫ u in T₁..T₂, h u * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))‖ ^ 2)
        (a := Real.log X₁) (b := Real.log X₂)
      trans (∫ x in (Real.log X₁)..(Real.log X₂),
          ‖∫ u in T₁..T₂, h u * Complex.exp (-(Complex.I * ((-x : ℝ) : ℂ) * (u : ℂ)))‖ ^ 2)
      · have hpt : ∀ x : ℝ,
            (∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) =
            ∫ u in T₁..T₂, h u * Complex.exp (-(Complex.I * ((-x : ℝ) : ℂ) * (u : ℂ))) := fun x =>
          intervalIntegral.integral_congr fun u _ => by
            rw [Complex.ofReal_neg]; congr 2; ring
        exact intervalIntegral.integral_congr fun x _ => by rw [hpt x]
      · exact hsub
    have h2 := l2_fourier_interval_le hT₁₂ (by linarith : -Real.log X₂ ≤ -Real.log X₁) hh
    rw [← hneg] at h2
    exact hmono.trans (mul_le_mul_of_nonneg_left h2 (le_trans (Real.rpow_nonneg hX₁.le _) (le_max_left _ _)))
  have hexp1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  calc ∫ t in T₀..(2 * T₀), _
      ≤ (Real.exp (1 / 2) / (2 * Real.pi)) * ∫ x in (Real.log X₁)..(Real.log X₂), ‖g x‖ ^ 2 := hstep1
    _ ≤ (Real.exp (1 / 2) / (2 * Real.pi)) *
        (max (X₁ ^ (2 * β)) (X₂ ^ (2 * β)) * ((2 * Real.pi) * Real.exp (1 / 2) * ∫ u in T₁..T₂, ‖h u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = Real.exp 1 * max (X₁ ^ (2 * β)) (X₂ ^ (2 * β)) * ∫ u in T₁..T₂, ‖h u‖ ^ 2 := by
        rw [← hexp1]; field_simp [Real.pi_ne_zero]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `gaussian_plancherel_vertical_op_bound` instantiates at `X₁ = 2`, `X₂ = 4`,
`T₀ = 10`, `T₁ = 5`, `T₂ = 25`, `β = -1/4`, `h = 1`. -/
example :
    ∫ t in (10 : ℝ)..(2 * 10),
      ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ u in (5 : ℝ)..25, (1 : ℂ) * psiSharp 2 4 t (((1 / 2 + -(1 / 4) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp 1 * max ((2 : ℝ) ^ (2 * (-(1 / 4 : ℝ)))) ((4 : ℝ) ^ (2 * (-(1 / 4 : ℝ)))) *
        ∫ _u in (5 : ℝ)..25, ‖(1 : ℂ)‖ ^ 2 :=
  gaussian_plancherel_vertical_op_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    continuousOn_const

end BallotBessel.ShellBase
