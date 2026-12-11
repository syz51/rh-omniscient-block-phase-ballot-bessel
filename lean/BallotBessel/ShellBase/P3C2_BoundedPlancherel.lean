/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P3C_GaussianPlancherel

/-!
# Pure-Mathlib Formalization — Part 3C2: Bounded Measurable Gaussian-Plancherel Vertical Operator Bound

Extends `l2_fourier_interval_le` and `gaussian_plancherel_vertical_op_bound` (`P3C_GaussianPlancherel`)
from `ContinuousOn` inputs to bounded `AEStronglyMeasurable` inputs on `[T₁, T₂]` (specifically needed
for the piecewise-continuous phase derivative `deriv θ u` in the Cauchy–Pompeiu bulk integral!).
Zero `sorry`, zero unformalized analytic assumptions.
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators Topology
open Real Complex MeasureTheory Set Filter

noncomputable section

private lemma integral_gaussian_fourier_ae {R : ℝ} (hR : 0 < R) (t₀ ξ : ℝ) :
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
/-- **Bounded Measurable Gaussian-Plancherel `L²` Bound on Finite Intervals:**
For `a ≤ b`, `c ≤ d`, and `f : ℝ → ℂ` a.e. strongly measurable and a.e. bounded by `M_f ≥ 0` on `[a, b]`:
`∫ t in c..d, ‖∫ x in a..b, f x * exp (-i t x)‖² ≤ 2π e^{1/2} ∫ x in a..b, ‖f x‖²`. -/
theorem l2_fourier_interval_le_ae {a b c d M_f : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hMf_nn : 0 ≤ M_f)
    {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)))
    (hf_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ‖f x‖ ≤ M_f) :
    ∫ t in c..d, ‖∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2 ≤
      (2 * Real.pi) * Real.exp (1 / 2) * ∫ x in a..b, ‖f x‖ ^ 2 := by
  set R : ℝ := max 1 (d - c)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set t₀ : ℝ := (c + d) / 2
  set w : ℝ → ℝ := fun t => Real.exp (-((t - t₀) ^ 2 / (2 * R ^ 2)))
  set F : ℝ → ℂ := fun t => ∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))
  set μI : Measure ℝ := volume.restrict (Set.Icc a b)
  have hI_fin : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Icc]⟩
  have hw_int : Integrable w := by
    have h1 := integrable_exp_neg_mul_sq (show 0 < 1 / (2 * R ^ 2) by positivity)
    refine (h1.comp_sub_right t₀).congr (Eventually.of_forall fun t => ?_)
    dsimp only [w]; congr 1; ring
  have hf_int : Integrable f μI :=
    (integrable_const M_f : Integrable (fun _ : ℝ => M_f) μI).mono' hf_meas hf_bd
  have hf_sq_int : Integrable (fun x : ℝ => ‖f x‖ ^ 2) μI :=
    (integrable_const (M_f ^ 2) : Integrable (fun _ : ℝ => M_f ^ 2) μI).mono'
      (hf_meas.norm.pow 2) (hf_bd.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hf_norm_int : IntervalIntegrable (fun x => ‖f x‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf_int.norm
  have hF_cont : Continuous F := by
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun x => ‖f x‖)
      (fun t => by
        have h1 : AEStronglyMeasurable f (volume.restrict (Set.uIoc a b)) :=
          hf_meas.mono_measure (Measure.restrict_mono (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self) le_rfl)
        exact h1.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable)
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
  let G : ℝ × ℝ × ℝ → ℂ := fun p =>
    ((w p.1 : ℝ) : ℂ) * (f p.2.1 * starRingEnd ℂ (f p.2.2) *
      Complex.exp (-(Complex.I * ((p.2.1 - p.2.2 : ℝ) : ℂ) * (p.1 : ℂ))))
  have hbd_prod : ∀ᵐ q : ℝ × ℝ ∂(μI.prod μI), ‖f q.1‖ ≤ M_f ∧ ‖f q.2‖ ≤ M_f :=
    (Measure.quasiMeasurePreserving_fst.ae hf_bd).and (Measure.quasiMeasurePreserving_snd.ae hf_bd)
  have hG_int : Integrable G (volume.prod (μI.prod μI)) := by
    have hdom : Integrable (fun p : ℝ × ℝ × ℝ => w p.1 * (M_f * M_f)) (volume.prod (μI.prod μI)) :=
      ((hw_int.mul_const (M_f * M_f)).mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (μI.prod μI))).congr
        (Eventually.of_forall fun p => by simp)
    refine hdom.mono' ?_ ?_
    · have hmeas_w : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => ((w p.1 : ℝ) : ℂ)) (volume.prod (μI.prod μI)) :=
        (Complex.continuous_ofReal.comp ((by unfold w; fun_prop : Continuous w).comp continuous_fst)).aestronglyMeasurable
      have hmeas_f1 : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => f p.2.1) (volume.prod (μI.prod μI)) :=
        (hf_meas.comp_fst (ν := μI)).comp_snd (μ := volume)
      have hmeas_f2 : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => starRingEnd ℂ (f p.2.2)) (volume.prod (μI.prod μI)) :=
        ((Complex.continuous_conj.comp_aestronglyMeasurable hf_meas).comp_snd (μ := μI)).comp_snd (μ := volume)
      have hmeas_e : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ =>
          Complex.exp (-(Complex.I * ((p.2.1 - p.2.2 : ℝ) : ℂ) * (p.1 : ℂ)))) (volume.prod (μI.prod μI)) :=
        (Complex.continuous_exp.comp
          (((continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))).mul
            (Complex.continuous_ofReal.comp continuous_fst)).neg)).aestronglyMeasurable
      exact hmeas_w.mul ((hmeas_f1.mul hmeas_f2).mul hmeas_e)
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hbd_prod] with p hp
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), RCLike.norm_conj, Complex.norm_exp,
          show (-(Complex.I * ((p.2.1 - p.2.2 : ℝ) : ℂ) * (p.1 : ℂ))).re = 0 by simp,
          Real.exp_zero, mul_one]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hp.1 hp.2 (norm_nonneg _) hMf_nn) (Real.exp_pos _).le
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
    dsimp only [G]; congr 1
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
    let K : ℝ → ℝ := fun u => Real.sqrt (2 * Real.pi) * R * Real.exp (-(R ^ 2 * u ^ 2 / 2))
    have hinner : ∀ q : ℝ × ℝ, ‖∫ t : ℝ, G (t, q)‖ ≤ ‖f q.1‖ * ‖f q.2‖ * K (q.1 - q.2) := fun q => by
      have hrew : (fun t : ℝ => G (t, q)) = fun t =>
          (f q.1 * starRingEnd ℂ (f q.2)) *
            (((w t : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((q.1 - q.2 : ℝ) : ℂ) * (t : ℂ)))) := by
        ext t; dsimp only [G]; ring
      rw [hrew, MeasureTheory.integral_const_mul, integral_gaussian_fourier_ae hR t₀ (q.1 - q.2)]
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp,
          show (-(Complex.I * ((q.1 - q.2 : ℝ) : ℂ) * (t₀ : ℂ))).re = 0 by simp, Real.exp_zero, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hK_le : ∀ x : ℝ, ∫ y : ℝ, K (x - y) ∂μI ≤ 2 * Real.pi := fun x => by
      have hintK : Integrable (fun y : ℝ => K (x - y)) := by
        have h1 := (integrable_exp_neg_mul_sq (show 0 < R ^ 2 / 2 by positivity)).const_mul (Real.sqrt (2 * Real.pi) * R)
        refine (h1.comp_sub_left x).congr (Eventually.of_forall fun y => ?_)
        dsimp only [K]; congr 2; ring
      have hK_int_R : ∫ y : ℝ, K (x - y) = 2 * Real.pi := by
        rw [MeasureTheory.integral_sub_left_eq_self (μ := volume) K x]
        dsimp only [K]; rw [MeasureTheory.integral_const_mul]
        have hrew : (fun u : ℝ => Real.exp (-(R ^ 2 * u ^ 2 / 2))) = fun u => Real.exp (-(R ^ 2 / 2) * u ^ 2) := by
          ext u; congr 1; ring
        rw [hrew, integral_gaussian (R ^ 2 / 2)]
        have hsq : Real.sqrt (Real.pi / (R ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / R := by
          rw [show Real.pi / (R ^ 2 / 2) = (2 * Real.pi) / R ^ 2 by ring,
              Real.sqrt_div (mul_nonneg zero_le_two Real.pi_pos.le), Real.sqrt_sq hR.le]
        rw [hsq]; field_simp [hR.ne']; exact Real.sq_sqrt (mul_nonneg zero_le_two Real.pi_pos.le)
      exact (MeasureTheory.setIntegral_le_integral hintK (Eventually.of_forall fun _ => by dsimp only [K]; positivity)).trans_eq hK_int_R
    have hK_symm : ∀ x y : ℝ, K (x - y) = K (y - x) := fun x y => by dsimp only [K]; congr 2; ring
    have hK_cont : Continuous (fun q : ℝ × ℝ => K (q.1 - q.2)) := by unfold K; fun_prop
    have hKe : ∀ q : ℝ × ℝ, K (q.1 - q.2) ≤ Real.sqrt (2 * Real.pi) * R := fun q => by
      dsimp only [K]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (R * (q.1 - q.2))]))
    have hint1 : Integrable (fun q : ℝ × ℝ => ‖f q.1‖ ^ 2 * K (q.1 - q.2)) (μI.prod μI) := by
      refine (integrable_const (M_f ^ 2 * (Real.sqrt (2 * Real.pi) * R)) :
        Integrable (fun _ : ℝ × ℝ => M_f ^ 2 * (Real.sqrt (2 * Real.pi) * R)) (μI.prod μI)).mono'
        (((hf_meas.norm.pow 2).comp_fst (ν := μI)).mul hK_cont.aestronglyMeasurable) ?_
      filter_upwards [hbd_prod] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by dsimp only [K]; positivity))]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq.1 2) (hKe q) (by dsimp only [K]; positivity) (sq_nonneg M_f)
    have hint2 : Integrable (fun q : ℝ × ℝ => ‖f q.2‖ ^ 2 * K (q.1 - q.2)) (μI.prod μI) := by
      refine (integrable_const (M_f ^ 2 * (Real.sqrt (2 * Real.pi) * R)) :
        Integrable (fun _ : ℝ × ℝ => M_f ^ 2 * (Real.sqrt (2 * Real.pi) * R)) (μI.prod μI)).mono'
        (((hf_meas.norm.pow 2).comp_snd (μ := μI)).mul hK_cont.aestronglyMeasurable) ?_
      filter_upwards [hbd_prod] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by dsimp only [K]; positivity))]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq.2 2) (hKe q) (by dsimp only [K]; positivity) (sq_nonneg M_f)
    have hdom_K : Integrable (fun q : ℝ × ℝ => ((‖f q.1‖ ^ 2 + ‖f q.2‖ ^ 2) / 2) * K (q.1 - q.2)) (μI.prod μI) :=
      ((hint1.add hint2).div_const 2).congr (Eventually.of_forall fun q => by dsimp only [Pi.add_apply]; ring)
    have hpart1 : ∫ q : ℝ × ℝ, ‖f q.1‖ ^ 2 * K (q.1 - q.2) ∂(μI.prod μI) ≤ (2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2 := by
      rw [MeasureTheory.integral_prod _ hint1]
      simp_rw [MeasureTheory.integral_const_mul]
      have hint1_l : Integrable (fun x : ℝ => ‖f x‖ ^ 2 * ∫ y : ℝ, K (x - y) ∂μI) μI :=
        hint1.integral_prod_left.congr (Eventually.of_forall fun x =>
          MeasureTheory.integral_const_mul (‖f x‖ ^ 2) (fun y => K (x - y)))
      calc ∫ x : ℝ, ‖f x‖ ^ 2 * (∫ y : ℝ, K (x - y) ∂μI) ∂μI
          ≤ ∫ x : ℝ, ‖f x‖ ^ 2 * (2 * Real.pi) ∂μI :=
            MeasureTheory.integral_mono hint1_l (hf_sq_int.mul_const _) fun x =>
              mul_le_mul_of_nonneg_left (hK_le x) (sq_nonneg _)
        _ = (2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2 := by
            rw [MeasureTheory.integral_mul_const, mul_comm, intervalIntegral.integral_of_le hab,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hpart2 : ∫ q : ℝ × ℝ, ‖f q.2‖ ^ 2 * K (q.1 - q.2) ∂(μI.prod μI) ≤ (2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2 := by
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
            MeasureTheory.integral_mono hint2_l (hf_sq_int.mul_const _) fun y =>
              mul_le_mul_of_nonneg_left (hK_le y) (sq_nonneg _)
        _ = (2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2 := by
            rw [MeasureTheory.integral_mul_const, mul_comm, intervalIntegral.integral_of_le hab,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hnorm_lhs : ∫ t : ℝ, w t * ‖F t‖ ^ 2 = ‖((∫ t : ℝ, w t * ‖F t‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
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
          rw [← MeasureTheory.integral_add hint1 hint2, ← MeasureTheory.integral_div]
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun q => by ring)
      _ ≤ (2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2 := by linarith
  calc ∫ t in c..d, ‖F t‖ ^ 2
      ≤ Real.exp (1 / 2) * ∫ t : ℝ, w t * ‖F t‖ ^ 2 := hstep1
    _ ≤ Real.exp (1 / 2) * ((2 * Real.pi) * ∫ x in a..b, ‖f x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le
    _ = (2 * Real.pi) * Real.exp (1 / 2) * ∫ x in a..b, ‖f x‖ ^ 2 := by ring

set_option maxHeartbeats 400000 in
/-- **Bounded Measurable Gaussian-Plancherel Vertical Operator `L²` Bound for `psiSharp`:**
Same as `gaussian_plancherel_vertical_op_bound`, extended to bounded `AEStronglyMeasurable` `h` on `[T₁, T₂]`. -/
theorem gaussian_plancherel_vertical_op_bound_ae {X₁ X₂ T₀ T₁ T₂ β M_h : ℝ}
    (hX₁ : 0 < X₁) (hX₁₂ : X₁ ≤ X₂) (hT₀ : 0 < T₀) (hT₁₂ : T₁ ≤ T₂) (hMh : 0 ≤ M_h)
    {h : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc T₁ T₂)))
    (hh_bd : ∀ᵐ u ∂(volume.restrict (Set.Icc T₁ T₂)), ‖h u‖ ≤ M_h) :
    ∫ t in T₀..(2 * T₀),
      ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp 1 * max (X₁ ^ (2 * β)) (X₂ ^ (2 * β)) * ∫ u in T₁..T₂, ‖h u‖ ^ 2 := by
  have hlog_le : Real.log X₁ ≤ Real.log X₂ := Real.log_le_log hX₁ hX₁₂
  set g : ℝ → ℂ := fun x =>
    Complex.exp ((β : ℂ) * (x : ℂ)) *
      ∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))
  have hh_int : IntegrableOn h (Set.Icc T₁ T₂) :=
    (integrable_const M_h : Integrable (fun _ : ℝ => M_h) (volume.restrict (Set.Icc T₁ T₂))).mono' hh_meas hh_bd
  have hh_norm_int : IntervalIntegrable (fun u => ‖h u‖) volume T₁ T₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT₁₂).mpr hh_int.norm
  have hfub : ∀ t : ℝ,
      ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
      ∫ x in (Real.log X₁)..(Real.log X₂), g x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) := fun t => by
    have hsplit : ∀ u x : ℝ,
        h u * Complex.exp (((((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)) =
        (h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
          (Complex.exp ((β : ℂ) * (x : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))) := fun u x => by
      rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
    have hswap :
        ∫ u in T₁..T₂, ∫ x in (Real.log X₁)..(Real.log X₂),
          h u * Complex.exp (((((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)) =
        ∫ x in (Real.log X₁)..(Real.log X₂), ∫ u in T₁..T₂,
          h u * Complex.exp (((((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)) := by
      simp_rw [intervalIntegral.integral_of_le hT₁₂, intervalIntegral.integral_of_le hlog_le]
      have hfin_L : IsFiniteMeasure (volume.restrict (Set.Ioc (Real.log X₁) (Real.log X₂))) :=
        ⟨by simp [Real.volume_Ioc]⟩
      have hfin_T : IsFiniteMeasure (volume.restrict (Set.Ioc T₁ T₂)) :=
        ⟨by simp [Real.volume_Ioc]⟩
      refine MeasureTheory.integral_integral_swap ?_
      set B_exp : ℝ := max (X₁ ^ β) (X₂ ^ β)
      have hB_nn : 0 ≤ B_exp := le_trans (Real.rpow_nonneg hX₁.le _) (le_max_left _ _)
      refine (integrable_const (M_h * B_exp) :
        Integrable (fun _ : ℝ × ℝ => M_h * B_exp)
          ((volume.restrict (Set.Ioc T₁ T₂)).prod (volume.restrict (Set.Ioc (Real.log X₁) (Real.log X₂))))).mono' ?_ ?_
      · exact ((hh_meas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).comp_fst).mul
          (Complex.continuous_exp.comp
            ((((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).sub
              continuous_const).sub continuous_const).mul (Complex.continuous_ofReal.comp continuous_snd))).aestronglyMeasurable
      · have hae1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc T₁ T₂)).prod (volume.restrict (Set.Ioc (Real.log X₁) (Real.log X₂)))),
            ‖h p.1‖ ≤ M_h :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hh_bd)
        have hae2 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc T₁ T₂)).prod (volume.restrict (Set.Ioc (Real.log X₁) (Real.log X₂)))),
            p.2 ∈ Set.Icc (Real.log X₁) (Real.log X₂) :=
          Measure.quasiMeasurePreserving_snd.ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Set.Ioc_subset_Icc_self hx)
        filter_upwards [hae1, hae2] with p hp1 hp2
        dsimp only [Function.uncurry]
        rw [norm_mul, Complex.norm_exp,
            show (((((1 / 2 + β : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (p.2 : ℂ)).re = β * p.2 by
              simp]
        have he_le : Real.exp (β * p.2) ≤ B_exp := by
          by_cases hβ : 0 ≤ β
          · calc Real.exp (β * p.2) ≤ Real.exp (β * Real.log X₂) := Real.exp_le_exp.mpr (by nlinarith [hp2.2])
              _ = X₂ ^ β := by rw [Real.rpow_def_of_pos (lt_of_lt_of_le hX₁ hX₁₂)]; ring_nf
              _ ≤ B_exp := le_max_right _ _
          · push Not at hβ
            calc Real.exp (β * p.2) ≤ Real.exp (β * Real.log X₁) := Real.exp_le_exp.mpr (by nlinarith [hp2.1])
              _ = X₁ ^ β := by rw [Real.rpow_def_of_pos hX₁]; ring_nf
              _ ≤ B_exp := le_max_left _ _
        exact mul_le_mul hp1 he_le (Real.exp_pos _).le hMh
    have hlhs : ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
        ∫ u in T₁..T₂, ∫ x in (Real.log X₁)..(Real.log X₂),
          h u * Complex.exp (((((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold psiSharp; rw [← intervalIntegral.integral_const_mul]
    rw [hlhs, hswap]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp_rw [hsplit, intervalIntegral.integral_mul_const]
    dsimp only [g]; ring
  have hinner_cont : Continuous (fun x : ℝ => ∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) := by
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun u => ‖h u‖)
      (fun x => (hh_meas.mono_measure (Measure.restrict_mono (by rw [Set.uIoc_of_le hT₁₂]; exact Set.Ioc_subset_Icc_self) le_rfl)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun u _ => by
        rw [norm_mul, Complex.norm_exp, show (Complex.I * (x : ℂ) * (u : ℂ)).re = 0 by simp, Real.exp_zero, mul_one])
      hh_norm_int
      (Eventually.of_forall fun u _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
  have hg_cont : ContinuousOn g (Set.Icc (Real.log X₁) (Real.log X₂)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hinner_cont).continuousOn
  have hstep1 : ∫ t in T₀..(2 * T₀),
      ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      (Real.exp (1 / 2) / (2 * Real.pi)) * ∫ x in (Real.log X₁)..(Real.log X₂), ‖g x‖ ^ 2 := by
    have h1 := l2_fourier_interval_le hlog_le (by linarith : T₀ ≤ 2 * T₀) hg_cont
    have h2pi_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ ^ 2 = 1 / (2 * Real.pi) ^ 2 := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, div_pow, one_pow]
    simp_rw [hfub, norm_mul, mul_pow, h2pi_norm]
    rw [intervalIntegral.integral_const_mul]
    calc (1 / (2 * Real.pi) ^ 2) * _ ≤ (1 / (2 * Real.pi) ^ 2) * ((2 * Real.pi) * Real.exp (1 / 2) * ∫ x in (Real.log X₁)..(Real.log X₂), ‖g x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.exp (1 / 2) / (2 * Real.pi)) * ∫ x in (Real.log X₁)..(Real.log X₂), ‖g x‖ ^ 2 := by
          field_simp [Real.pi_ne_zero]
  have hstep2 : ∫ x in (Real.log X₁)..(Real.log X₂), ‖g x‖ ^ 2 ≤
      max (X₁ ^ (2 * β)) (X₂ ^ (2 * β)) * ((2 * Real.pi) * Real.exp (1 / 2) * ∫ u in T₁..T₂, ‖h u‖ ^ 2) := by
    have hpt : ∀ x ∈ Set.Icc (Real.log X₁) (Real.log X₂),
        ‖g x‖ ^ 2 ≤ max (X₁ ^ (2 * β)) (X₂ ^ (2 * β)) *
          ‖∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ ^ 2 := fun x hx => by
      dsimp only [g]
      rw [norm_mul, mul_pow, Complex.norm_exp, show ((β : ℂ) * (x : ℂ)).re = β * x by simp,
          ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hβ : 0 ≤ β
      · calc Real.exp (2 * (β * x)) ≤ Real.exp (2 * (β * Real.log X₂)) := Real.exp_le_exp.mpr (by nlinarith [hx.2])
          _ = X₂ ^ (2 * β) := by rw [Real.rpow_def_of_pos (lt_of_lt_of_le hX₁ hX₁₂)]; ring_nf
          _ ≤ max (X₁ ^ (2 * β)) (X₂ ^ (2 * β)) := le_max_right _ _
      · push Not at hβ
        calc Real.exp (2 * (β * x)) ≤ Real.exp (2 * (β * Real.log X₁)) := Real.exp_le_exp.mpr (by nlinarith [hx.1])
          _ = X₁ ^ (2 * β) := by rw [Real.rpow_def_of_pos hX₁]; ring_nf
          _ ≤ max (X₁ ^ (2 * β)) (X₂ ^ (2 * β)) := le_max_left _ _
    have hmono := intervalIntegral.integral_mono_on hlog_le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hlog_le).mpr (hg_cont.norm.pow 2).integrableOn_Icc)
      (((hinner_cont.norm.pow 2).const_mul _).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hneg : ∫ x in (Real.log X₁)..(Real.log X₂),
          ‖∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ ^ 2 =
        ∫ y in (-Real.log X₂)..(-Real.log X₁),
          ‖∫ u in T₁..T₂, h u * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))‖ ^ 2 := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun y : ℝ => ‖∫ u in T₁..T₂, h u * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))‖ ^ 2)
        (a := Real.log X₁) (b := Real.log X₂)
      trans (∫ x in (Real.log X₁)..(Real.log X₂),
          ‖∫ u in T₁..T₂, h u * Complex.exp (-(Complex.I * ((-x : ℝ) : ℂ) * (u : ℂ)))‖ ^ 2)
      · have hpt' : ∀ x : ℝ,
            (∫ u in T₁..T₂, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) =
            ∫ u in T₁..T₂, h u * Complex.exp (-(Complex.I * ((-x : ℝ) : ℂ) * (u : ℂ))) := fun x =>
          intervalIntegral.integral_congr fun u _ => by rw [Complex.ofReal_neg]; congr 2; ring
        exact intervalIntegral.integral_congr fun x _ => by rw [hpt' x]
      · exact hsub
    have h2 := l2_fourier_interval_le_ae hT₁₂ (by linarith : -Real.log X₂ ≤ -Real.log X₁) hMh hh_meas hh_bd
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

/-- Concrete witness: `gaussian_plancherel_vertical_op_bound_ae` instantiates at `h = 1`. -/
example :
    ∫ t in (10 : ℝ)..(2 * 10),
      ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ u in (5 : ℝ)..25, (1 : ℂ) * psiSharp 2 4 t (((1 / 2 + -(1 / 4) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp 1 * max ((2 : ℝ) ^ (2 * (-(1 / 4 : ℝ)))) ((4 : ℝ) ^ (2 * (-(1 / 4 : ℝ)))) *
        ∫ _u in (5 : ℝ)..25, ‖(1 : ℂ)‖ ^ 2 :=
  gaussian_plancherel_vertical_op_bound_ae (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one
    aestronglyMeasurable_const (Eventually.of_forall fun _ => by simp)

end BallotBessel.ShellBase
