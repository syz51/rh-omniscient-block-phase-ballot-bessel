/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.GaussianWalkGirsanov

set_option autoImplicit false

/-!
# Discrete Gaussian Ballot Supermartingale & Survival Bound (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) core discrete ballot engine for `stdWalkMeasure` (`Z_j ~ N(0, 1/2)`):

1. **Killed-Walk Supermartingale (`killed_walk_supermartingale`):**
   Using Komatsu–Mills (`GaussianTailAndMills`), `h(x) = (x + 2) 1_{x > 0}` is a nonnegative
   supermartingale for the Gaussian random walk killed on `(-∞, 0]`:
   `E_x[(x + S_n + 2) 1_{∀ j ≤ n, x + S_j > 0}] ≤ x + 2` for all `x > 0`, `n : ℕ`.
2. **Discrete Survival Bound (`discrete_walk_survival_bound`):**
   By halfway splitting + strong induction on `n ≥ 1`,
   `P_x(∀ j ∈ [1, n], x + S_j > 0) ≤ 6 (x + 2) / √n` for all `x ≥ 0`, `n ≥ 1`.

(The 3-segment local ballot bound `discrete_ballot_local_bound` and cyclic-shift excursion lower
bound `discrete_excursion_lower_bound` live in sibling module `DiscreteBallotLocal`.)
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-- Probability density of `halfGauss = N(0, 1/2)`: `φ_{1/2}(x) = π^{-1/2} exp(-x²)`. -/
noncomputable def halfGaussPDF (x : ℝ) : ℝ := gaussianPDFReal 0 (1 / 2 : ℝ≥0) x

lemma halfGaussPDF_eq (x : ℝ) : halfGaussPDF x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
  unfold halfGaussPDF
  rw [gaussianPDFReal_def]
  dsimp only
  have hv : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
  rw [hv]
  have h1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have h2 : -(x - 0) ^ 2 / (2 * (1 / 2 : ℝ)) = -x ^ 2 := by ring
  rw [h1, h2]

lemma halfGaussPDF_nonneg (x : ℝ) : 0 ≤ halfGaussPDF x :=
  gaussianPDFReal_nonneg 0 (1 / 2 : ℝ≥0) x

lemma halfGaussPDF_neg (x : ℝ) : halfGaussPDF (-x) = halfGaussPDF x := by
  simp [halfGaussPDF_eq]

lemma integrable_halfGaussPDF : Integrable halfGaussPDF :=
  integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)

lemma integral_halfGaussPDF_Ioi (x : ℝ) :
    ∫ u in Ioi x, halfGaussPDF u = stdGaussTail (Real.sqrt 2 * x) := by
  have h := gaussianReal_Ioi_eq_stdGaussTail (v := (1 / 2 : ℝ≥0)) (by norm_num) x
  rw [gaussianReal_apply_eq_integral 0 (by norm_num),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ => gaussianPDFReal_nonneg _ _ _)] at h
  have hv : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
  rw [hv] at h
  have harg : x / Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 * x := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, div_inv_eq_mul, mul_comm]
  rw [harg] at h
  exact h

lemma integral_mul_halfGaussPDF_Ioi (x : ℝ) :
    ∫ u in Ioi x, u * halfGaussPDF u = (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
  have hderiv : ∀ u ∈ Ici x,
      HasDerivAt (fun t : ℝ => -((2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2)))
        (u * halfGaussPDF u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * u) u := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      convert hp.neg using 1; ring
    convert (h1.exp.const_mul (2 * Real.sqrt Real.pi)⁻¹).neg using 1
    rw [halfGaussPDF_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have htend : Tendsto (fun t : ℝ => -((2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ => -t ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using ((Real.tendsto_exp_atBot.comp hsq).const_mul _).neg
  have hint : IntegrableOn (fun u : ℝ => u * halfGaussPDF u) (Ioi x) := by
    have hdom := (integrable_abs_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul
      (Real.sqrt Real.pi)⁻¹
    refine hdom.integrableOn.mono' ((measurable_id.mul (measurable_gaussianPDFReal 0 _)).aestronglyMeasurable)
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfGaussPDF_nonneg u), halfGaussPDF_eq]
    rw [show -1 * u ^ 2 = -u ^ 2 by ring]; apply le_of_eq; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  linarith

/-- Mean residual life bound for `halfGauss`: for all `x ≥ 0`,
`∫_{x}^∞ (u - x) φ_{1/2}(u) du ≤ 2 ∫_{x}^∞ φ_{1/2}(u) du`. -/
lemma halfGauss_tail_mean_residual_le {x : ℝ} (hx : 0 ≤ x) :
    ∫ u in Ioi x, (u - x) * halfGaussPDF u ≤ 2 * ∫ u in Ioi x, halfGaussPDF u := by
  have hint_u : IntegrableOn (fun u : ℝ => u * halfGaussPDF u) (Ioi x) := by
    have hdom := (integrable_abs_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul
      (Real.sqrt Real.pi)⁻¹
    refine hdom.integrableOn.mono' ((measurable_id.mul (measurable_gaussianPDFReal 0 _)).aestronglyMeasurable)
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfGaussPDF_nonneg u), halfGaussPDF_eq]
    rw [show -1 * u ^ 2 = -u ^ 2 by ring]; apply le_of_eq; ring
  have hint_c : IntegrableOn (fun u : ℝ => x * halfGaussPDF u) (Ioi x) :=
    integrable_halfGaussPDF.integrableOn.const_mul x
  have hsplit : ∫ u in Ioi x, (u - x) * halfGaussPDF u =
      (∫ u in Ioi x, u * halfGaussPDF u) - x * ∫ u in Ioi x, halfGaussPDF u := by
    have hfun : (fun u : ℝ => (u - x) * halfGaussPDF u) =
        fun u => u * halfGaussPDF u - x * halfGaussPDF u := by ext u; ring
    rw [hfun, integral_sub hint_u hint_c, integral_const_mul]
  rw [hsplit, integral_mul_halfGaussPDF_Ioi, integral_halfGaussPDF_Ioi]
  suffices h : (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) ≤
      (x + 2) * stdGaussTail (Real.sqrt 2 * x) by linarith
  by_cases hx4 : (1 / 4 : ℝ) ≤ x
  · have hkom := komatsu_mills_le_stdGaussTail (x := Real.sqrt 2 * x) (by positivity)
    rw [stdGaussPDF_eq] at hkom
    have hsq : (Real.sqrt 2 * x) ^ 2 = 2 * x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq] at hkom
    have hexp_eq : -(2 * x ^ 2) / 2 = -x ^ 2 := by ring
    rw [hexp_eq] at hkom
    have hrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    have hsimp : Real.sqrt 2 * x / (2 * x ^ 2 + 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2)) =
        (x / (2 * x ^ 2 + 1)) * (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
      rw [hrt, mul_inv]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [hsimp] at hkom
    have hmul := mul_le_mul_of_nonneg_left hkom (by linarith : (0 : ℝ) ≤ x + 2)
    refine le_trans ?_ hmul
    have hrat : (1 / 2 : ℝ) ≤ (x + 2) * (x / (2 * x ^ 2 + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    calc (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)
        = (1 / 2 : ℝ) * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) := by
            rw [mul_inv]; ring
      _ ≤ ((x + 2) * (x / (2 * x ^ 2 + 1))) * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) :=
            mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = (x + 2) * (x / (2 * x ^ 2 + 1) * (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) := by ring
  · push Not at hx4
    have h0 : stdGaussTail 0 = 1 / 2 := by
      have h1 := stdGaussCDF_add_tail 0
      have h2 := stdGaussTail_neg 0
      simp only [neg_zero] at h2
      linarith
    have hdiff := stdGaussTail_sub 0 (1 / 2 : ℝ)
    have hpdf_le : ∀ t ∈ Ioc (0 : ℝ) (1 / 2 : ℝ), stdGaussPDF t ≤ (1 / 2 : ℝ) := by
      intro t _
      rw [stdGaussPDF_eq]
      have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity
      have hrt : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Real.pi_gt_three]
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hrt
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ 1 / 2 := by linarith
    have hint_le : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), stdGaussPDF t ≤ 1 / 4 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have hm := setIntegral_mono_on integrable_stdGaussPDF.integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioc hpdf_le
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hm
      linarith
    have htail_half : (1 / 4 : ℝ) ≤ stdGaussTail (1 / 2 : ℝ) := by linarith
    have harg_le : Real.sqrt 2 * x ≤ 1 / 2 := by
      have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    have htail_x : (1 / 4 : ℝ) ≤ stdGaussTail (Real.sqrt 2 * x) :=
      le_trans htail_half (stdGaussTail_antitone harg_le)
    have hexp_le : Real.exp (-x ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
    have hpi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
    have hinv_pi : (2 * Real.sqrt Real.pi)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    calc (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)
        ≤ (1 / 2 : ℝ) * 1 := mul_le_mul hinv_pi hexp_le (Real.exp_pos _).le (by norm_num)
      _ = 2 * (1 / 4 : ℝ) := by norm_num
      _ ≤ (x + 2) * stdGaussTail (Real.sqrt 2 * x) := by nlinarith

/-- One-step killed-walk supermartingale for `h(x) = (x + 2) 1_{x > 0}` under `halfGauss`. -/
lemma killed_step_supermartingale {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ z, ENNReal.ofReal (if 0 < x + z then x + z + 2 else 0) ∂halfGauss ≤
      ENNReal.ofReal (x + 2) := by
  have hf_nn : ∀ z : ℝ, 0 ≤ (if 0 < x + z then x + z + 2 else 0) := by
    intro z; split_ifs with h <;> linarith
  have hmeas_f : Measurable (fun z : ℝ => if 0 < x + z then x + z + 2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_const.add measurable_id))
      ((measurable_const.add measurable_id).add measurable_const) measurable_const
  unfold halfGauss
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num),
    lintegral_withDensity_eq_lintegral_mul₀ (f := gaussianPDF 0 (1 / 2 : ℝ≥0))
      (g := fun z => ENNReal.ofReal (if 0 < x + z then x + z + 2 else 0))
      (measurable_gaussianPDF 0 _).aemeasurable
      (ENNReal.measurable_ofReal.comp hmeas_f).aemeasurable]
  have hrew : ∀ z : ℝ, gaussianPDF 0 (1 / 2 : ℝ≥0) z *
      ENNReal.ofReal (if 0 < x + z then x + z + 2 else 0) =
      ENNReal.ofReal (halfGaussPDF z * (if 0 < x + z then x + z + 2 else 0)) := by
    intro z
    change ENNReal.ofReal (halfGaussPDF z) * _ = _
    rw [← ENNReal.ofReal_mul (halfGaussPDF_nonneg z)]
  change ∫⁻ z, gaussianPDF 0 (1 / 2 : ℝ≥0) z *
      ENNReal.ofReal (if 0 < x + z then x + z + 2 else 0) ≤ _
  simp_rw [hrew]
  have hint_id : Integrable (fun z : ℝ => halfGaussPDF z * z) volume := by
    have hdom := (integrable_abs_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul
      (Real.sqrt Real.pi)⁻¹
    refine hdom.mono' (((measurable_gaussianPDFReal 0 _).mul measurable_id).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfGaussPDF_nonneg z), halfGaussPDF_eq]
    rw [show -1 * z ^ 2 = -z ^ 2 by ring]; apply le_of_eq; ring
  have hint_lin : Integrable (fun z : ℝ => halfGaussPDF z * (x + z + 2)) volume := by
    have heq : (fun z : ℝ => halfGaussPDF z * (x + z + 2)) =
        fun z => (x + 2) * halfGaussPDF z + halfGaussPDF z * z := by ext z; ring
    rw [heq]; exact (integrable_halfGaussPDF.const_mul (x + 2)).add hint_id
  have hint_f : Integrable (fun z : ℝ => halfGaussPDF z * (if 0 < x + z then x + z + 2 else 0)) volume := by
    have hdom : Integrable (fun z : ℝ => (x + 2) * halfGaussPDF z + |halfGaussPDF z * z|) volume :=
      (integrable_halfGaussPDF.const_mul (x + 2)).add hint_id.abs
    refine hdom.mono' (((measurable_gaussianPDFReal 0 _).mul hmeas_f).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (halfGaussPDF_nonneg z) (hf_nn z))]
    split_ifs with h
    · have h1 : halfGaussPDF z * (x + z + 2) = (x + 2) * halfGaussPDF z + halfGaussPDF z * z := by ring
      rw [h1]; linarith [le_abs_self (halfGaussPDF z * z)]
    · rw [mul_zero]
      have h1 : 0 ≤ (x + 2) * halfGaussPDF z := mul_nonneg (by linarith) (halfGaussPDF_nonneg z)
      have h2 : 0 ≤ |halfGaussPDF z * z| := abs_nonneg _
      linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint_f
    (ae_of_all _ fun z => mul_nonneg (halfGaussPDF_nonneg z) (hf_nn z))]
  apply ENNReal.ofReal_le_ofReal
  have hint_z_zero : ∫ z : ℝ, halfGaussPDF z * z = 0 := by
    have hneg := integral_neg_eq_self (fun z : ℝ => halfGaussPDF z * z) volume
    have hodd : (fun z : ℝ => halfGaussPDF (-z) * -z) = fun z => -(halfGaussPDF z * z) := by
      ext z; rw [halfGaussPDF_neg]; ring
    rw [hodd, integral_neg] at hneg
    linarith
  have hint_lin_eq : ∫ z : ℝ, halfGaussPDF z * (x + z + 2) = x + 2 := by
    have heq : (fun z : ℝ => halfGaussPDF z * (x + z + 2)) =
        fun z => (x + 2) * halfGaussPDF z + halfGaussPDF z * z := by ext z; ring
    rw [heq, integral_add (integrable_halfGaussPDF.const_mul (x + 2)) hint_id,
      integral_const_mul, hint_z_zero, add_zero]
    have h1 : ∫ z, halfGaussPDF z = 1 := integral_gaussianPDFReal_eq_one 0 (by norm_num)
    rw [h1, mul_one]
  have hdiff : ∫ z : ℝ, halfGaussPDF z * (if 0 < x + z then x + z + 2 else 0) =
      (∫ z : ℝ, halfGaussPDF z * (x + z + 2)) +
      ∫ z in Iic (-x), (-x - z - 2) * halfGaussPDF z := by
    rw [← integral_indicator measurableSet_Iic, ← integral_add hint_lin
      (by
        have hlin2 : Integrable (fun z : ℝ => (-x - z - 2) * halfGaussPDF z) volume := by
          have : (fun z : ℝ => (-x - z - 2) * halfGaussPDF z) =
              fun z => -(halfGaussPDF z * (x + z + 2)) := by ext z; ring
          rw [this]; exact hint_lin.neg
        exact hlin2.indicator measurableSet_Iic)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ≤ -x
    · have hnot : ¬ (0 < x + z) := by linarith
      simp [hnot, Set.indicator_of_mem (mem_Iic.mpr hz)]; ring
    · have hpos : 0 < x + z := by linarith
      simp [hpos, Set.indicator_of_notMem (show z ∉ Iic (-x) from hz)]
  rw [hdiff, hint_lin_eq]
  have htail_eq : ∫ z in Iic (-x), (-x - z - 2) * halfGaussPDF z =
      (∫ u in Ioi x, (u - x) * halfGaussPDF u) - 2 * ∫ u in Ioi x, halfGaussPDF u := by
    rw [← integral_indicator measurableSet_Iic]
    have hneg := integral_neg_eq_self
      (fun z : ℝ => (Iic (-x)).indicator (fun t => (-x - t - 2) * halfGaussPDF t) z) volume
    rw [← hneg]
    have hIci : ∫ u, (Ici x).indicator (fun t => (t - x - 2) * halfGaussPDF t) u =
        ∫ u in Ioi x, (u - x - 2) * halfGaussPDF u := by
      rw [integral_indicator measurableSet_Ici]
      exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
    have hpt : (fun u : ℝ => (Iic (-x)).indicator (fun t => (-x - t - 2) * halfGaussPDF t) (-u)) =
        (Ici x).indicator (fun t => (t - x - 2) * halfGaussPDF t) := by
      ext u
      by_cases hu : x ≤ u
      · have h1 : -u ∈ Iic (-x) := by simp only [mem_Iic]; linarith
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem (mem_Ici.mpr hu), halfGaussPDF_neg]; ring
      · have h1 : -u ∉ Iic (-x) := by simp only [mem_Iic]; linarith
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show u ∉ Ici x from hu)]
    rw [hpt, hIci]
    have hint_sub : IntegrableOn (fun u : ℝ => (u - x) * halfGaussPDF u) (Ioi x) := by
      have : (fun u : ℝ => (u - x) * halfGaussPDF u) =
          fun u => halfGaussPDF u * u - x * halfGaussPDF u := by ext u; ring
      rw [this]; exact hint_id.integrableOn.sub (integrable_halfGaussPDF.integrableOn.const_mul x)
    have hfn : (fun u : ℝ => (u - x - 2) * halfGaussPDF u) =
        fun u => (u - x) * halfGaussPDF u - 2 * halfGaussPDF u := by ext u; ring
    rw [hfn, integral_sub hint_sub (integrable_halfGaussPDF.integrableOn.const_mul 2), integral_const_mul]
  rw [htail_eq]
  linarith [halfGauss_tail_mean_residual_le hx]

lemma measurableSet_all_pos (n : ℕ) (x : ℝ) :
    MeasurableSet {z : Fin n → ℝ | ∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j} := by
  have heq : {z : Fin n → ℝ | ∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j} =
      ⋂ j ∈ (↑(Finset.Icc 1 n) : Set ℕ), {z : Fin n → ℝ | 0 < x + walkSum z j} := by
    ext z; simp
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 n)) fun j _ =>
    measurableSet_lt measurable_const (measurable_const.add (measurable_walkSum j))

/-- **Multi-Step Killed-Walk Supermartingale (`killed_walk_supermartingale`):**
For every `n : ℕ` and `x ≥ 0`,
`E_x[(x + S_n + 2) 1_{∀ j ∈ [1, n], x + S_j > 0}] ≤ x + 2`. -/
theorem killed_walk_supermartingale (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ z, ENNReal.ofReal (if (∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j)
        then x + walkSum z n + 2 else 0) ∂(stdWalkMeasure n) ≤
      ENNReal.ofReal (x + 2) := by
  induction n generalizing x with
  | zero =>
    have h0 : ∀ z : Fin 0 → ℝ,
        (if (∀ j ∈ Finset.Icc 1 0, 0 < x + walkSum z j) then x + walkSum z 0 + 2 else 0) = x + 2 := by
      intro z; simp [walkSum_zero]
    simp_rw [h0]
    simp
  | succ n ih =>
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hmp : MeasurePreserving e (halfGauss.prod (stdWalkMeasure n)) (stdWalkMeasure (n + 1)) := by
      simpa [e, halfGauss, stdWalkMeasure, walkMeasure] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 (1 / 2 : ℝ≥0)) 0).symm
    have hmeas_cond : MeasurableSet {z : Fin (n + 1) → ℝ | ∀ j ∈ Finset.Icc 1 (n + 1), 0 < x + walkSum z j} :=
      measurableSet_all_pos (n + 1) x
    have hmeas_g : Measurable (fun z : Fin (n + 1) → ℝ =>
        ENNReal.ofReal (if (∀ j ∈ Finset.Icc 1 (n + 1), 0 < x + walkSum z j)
          then x + walkSum z (n + 1) + 2 else 0)) :=
      ENNReal.measurable_ofReal.comp
        (Measurable.ite hmeas_cond ((measurable_const.add (measurable_walkSum (n + 1))).add measurable_const) measurable_const)
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding _]
    rw [lintegral_prod (f := fun p : ℝ × (Fin n → ℝ) =>
        ENNReal.ofReal (if (∀ j ∈ Finset.Icc 1 (n + 1), 0 < x + walkSum (e p) j)
          then x + walkSum (e p) (n + 1) + 2 else 0)) (hmeas_g.comp e.measurable).aemeasurable]
    have hsum_e : ∀ (z₀ : ℝ) (y : Fin n → ℝ) (j : ℕ), j ≤ n →
        walkSum (e (z₀, y)) (j + 1) = z₀ + walkSum y j := by
      intro z₀ y j hj
      unfold walkSum
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      have h0 : e (z₀, y) 0 = z₀ := by simp [e]
      rw [h0]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : e (z₀, y) i.succ = y i := by simp [e]
      rw [hi]; simp
    have hinner : ∀ z₀ : ℝ,
        ∫⁻ y, ENNReal.ofReal (if (∀ j ∈ Finset.Icc 1 (n + 1), 0 < x + walkSum (e (z₀, y)) j)
            then x + walkSum (e (z₀, y)) (n + 1) + 2 else 0) ∂(stdWalkMeasure n) ≤
          ENNReal.ofReal (if 0 < x + z₀ then x + z₀ + 2 else 0) := by
      intro z₀
      by_cases hz₀ : 0 < x + z₀
      · simp only [hz₀, ite_true]
        have hpt : ∀ y : Fin n → ℝ,
            (if (∀ j ∈ Finset.Icc 1 (n + 1), 0 < x + walkSum (e (z₀, y)) j)
              then x + walkSum (e (z₀, y)) (n + 1) + 2 else 0) =
            (if (∀ j ∈ Finset.Icc 1 n, 0 < (x + z₀) + walkSum y j)
              then (x + z₀) + walkSum y n + 2 else 0) := by
          intro y
          have hiff : (∀ j ∈ Finset.Icc 1 (n + 1), 0 < x + walkSum (e (z₀, y)) j) ↔
              (∀ j ∈ Finset.Icc 1 n, 0 < (x + z₀) + walkSum y j) := by
            constructor
            · intro h j hj
              have hj1 : j + 1 ∈ Finset.Icc 1 (n + 1) := by
                rw [Finset.mem_Icc] at hj ⊢; omega
              have := h (j + 1) hj1
              rw [hsum_e z₀ y j (Finset.mem_Icc.mp hj).2] at this
              linarith
            · intro h j hj
              have hj' := Finset.mem_Icc.mp hj
              rcases eq_or_lt_of_le hj'.1 with rfl | hgt
              · have hs1 := hsum_e z₀ y 0 (Nat.zero_le n)
                rw [walkSum_zero, add_zero] at hs1
                rw [hs1]; exact hz₀
              · have hjm : j - 1 ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
                have := h (j - 1) hjm
                have hjeq : j = (j - 1) + 1 := by omega
                rw [hjeq, hsum_e z₀ y (j - 1) (by omega)]
                linarith
          simp only [hiff]
          rw [hsum_e z₀ y n le_rfl]
          ring_nf
        simp_rw [hpt]
        exact ih hz₀.le
      · simp only [hz₀, ite_false]
        have hzero : ∀ y : Fin n → ℝ,
            ¬ (∀ j ∈ Finset.Icc 1 (n + 1), 0 < x + walkSum (e (z₀, y)) j) := by
          intro y hall
          have h1 := hall 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩)
          have hs1 := hsum_e z₀ y 0 (Nat.zero_le n)
          rw [walkSum_zero, add_zero] at hs1
          rw [hs1] at h1
          exact hz₀ h1
        have hzeq : ∀ y : Fin n → ℝ,
            ENNReal.ofReal (if (∀ j ∈ Finset.Icc 1 (n + 1), 0 < x + walkSum (e (z₀, y)) j)
              then x + walkSum (e (z₀, y)) (n + 1) + 2 else 0) = 0 := fun y => by
          rw [ite_eq_right (hzero y)]; simp
        simp_rw [hzeq]; simp
    refine le_trans (lintegral_mono hinner) (killed_step_supermartingale hx)

/-- **Discrete Gaussian Survival Bound (`discrete_walk_survival_bound`):**
For ALL `n ≥ 1` and `x ≥ 0`:
`P_x(∀ j ∈ [1, n], x + S_j > 0) ≤ 6 (x + 2) / √n`. -/
theorem discrete_walk_survival_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      stdWalkMeasure n {z | ∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j} ≤
        ENNReal.ofReal (6 * (x + 2) / Real.sqrt (n : ℝ)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn x hx
    by_cases hn3 : n < 3
    · have h1le : (1 : ℝ) ≤ 6 * (x + 2) / Real.sqrt (n : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
        have hrt : Real.sqrt (n : ℝ) ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]
          have : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
          linarith
        linarith
      calc stdWalkMeasure n {z | ∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j}
          ≤ stdWalkMeasure n Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal 1 := by simp
        _ ≤ ENNReal.ofReal (6 * (x + 2) / Real.sqrt (n : ℝ)) := ENNReal.ofReal_le_ofReal h1le
    · push Not at hn3
      set m₁ : ℕ := n / 2
      set m₂ : ℕ := n - m₁
      have hm₁_pos : 1 ≤ m₁ := by omega
      have hm₁_lt : m₁ < n := by omega
      have hm₂_pos : 1 ≤ m₂ := by omega
      have hm₁_le : m₁ ≤ n := by omega
      set L : ℝ := ((Real.pi * (m₁ : ℝ) * (m₂ : ℝ)) ^ (1 / 4 : ℝ)) / Real.sqrt 6
      have hL_pos : 0 < L := by
        dsimp [L]
        have hm1r : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm2r : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
        have : 0 < Real.pi * (m₁ : ℝ) * (m₂ : ℝ) := by positivity
        exact div_pos (Real.rpow_pos_of_pos this _) (Real.sqrt_pos.mpr (by norm_num))
      set A : Set (Fin n → ℝ) := {z | ∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j}
      have hsub : A ⊆ (A ∩ {z | L ≤ x + walkSum z n}) ∪ (A ∩ {z | x + walkSum z n < L}) := by
        intro z hz
        by_cases hL : L ≤ x + walkSum z n
        · exact Or.inl ⟨hz, hL⟩
        · exact Or.inr ⟨hz, lt_of_not_ge hL⟩
      have hpart1 : stdWalkMeasure n (A ∩ {z | L ≤ x + walkSum z n}) ≤
          ENNReal.ofReal ((x + 2) / L) := by
        have hle_ind : ∀ z : Fin n → ℝ,
            (A ∩ {z | L ≤ x + walkSum z n}).indicator (fun _ => ENNReal.ofReal L) z ≤
              ENNReal.ofReal (if (∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j)
                then x + walkSum z n + 2 else 0) := by
          intro z
          by_cases hz : z ∈ A ∩ {z | L ≤ x + walkSum z n}
          · have hA : ∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j := hz.1
            have hL : L ≤ x + walkSum z n := hz.2
            rw [Set.indicator_of_mem hz, ite_eq_left hA]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          · rw [Set.indicator_of_notMem hz]; exact bot_le
        have hmeas_int : MeasurableSet (A ∩ {z | L ≤ x + walkSum z n}) :=
          (measurableSet_all_pos n x).inter
            (measurableSet_le measurable_const (measurable_const.add (measurable_walkSum n)))
        have hmul_le : ENNReal.ofReal L * stdWalkMeasure n (A ∩ {z | L ≤ x + walkSum z n}) ≤
            ENNReal.ofReal (x + 2) := by
          calc ENNReal.ofReal L * stdWalkMeasure n (A ∩ {z | L ≤ x + walkSum z n})
              = ∫⁻ z, (A ∩ {z | L ≤ x + walkSum z n}).indicator (fun _ => ENNReal.ofReal L) z
                  ∂(stdWalkMeasure n) := by rw [lintegral_indicator_const hmeas_int]
            _ ≤ ∫⁻ z, ENNReal.ofReal (if (∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j)
                  then x + walkSum z n + 2 else 0) ∂(stdWalkMeasure n) := lintegral_mono hle_ind
            _ ≤ ENNReal.ofReal (x + 2) := killed_walk_supermartingale n hx
        rw [ENNReal.ofReal_div_of_pos hL_pos]
        exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hL_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hmul_le)
      have hpart2 : stdWalkMeasure n (A ∩ {z | x + walkSum z n < L}) ≤
          ENNReal.ofReal (6 * (x + 2) / Real.sqrt (m₁ : ℝ)) *
            ENNReal.ofReal (L / Real.sqrt (Real.pi * (m₂ : ℝ))) := by
        set B₁ : Set (Fin m₁ → ℝ) := {z₁ | ∀ j ∈ Finset.Icc 1 m₁, 0 < x + walkSum z₁ j}
        set E : Set ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) :=
          {p | p.1 ∈ B₁ ∧ walkSum p.2 m₂ ∈ Ico (-(x + walkSum p.1 m₁)) (-(x + walkSum p.1 m₁) + L)}
        have hmp := stdWalkMeasure_split_mp (K := n) hm₁_le
        have hpre : splitMeasEquiv hm₁_le ⁻¹' (A ∩ {z | x + walkSum z n < L}) ⊆ E := by
          rintro ⟨z₁, z₂⟩ ⟨hA, hlt⟩
          refine ⟨fun j hj => ?_, ?_⟩
          · have hj1 : j ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc] at hj ⊢; omega
            have := hA j hj1
            rw [walkSum_split_le hm₁_le z₁ z₂ (Finset.mem_Icc.mp hj).2] at this
            exact this
          · have hsn : walkSum (splitMeasEquiv hm₁_le (z₁, z₂)) n =
                walkSum z₁ m₁ + walkSum z₂ m₂ := by
              have hadd := walkSum_split_add hm₁_le z₁ z₂ m₂
              have heq : m₁ + m₂ = n := by omega
              rw [heq] at hadd; exact hadd
            have hpos_n : 0 < x + walkSum (splitMeasEquiv hm₁_le (z₁, z₂)) n :=
              hA n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
            have hlt_n : x + walkSum (splitMeasEquiv hm₁_le (z₁, z₂)) n < L := hlt
            rw [hsn] at hpos_n hlt_n
            exact ⟨by linarith, by linarith⟩
        have hmeas_E : MeasurableSet E := by
          have hB₁ : MeasurableSet B₁ := measurableSet_all_pos m₁ x
          have hm1 : Measurable (fun p : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) =>
              x + walkSum p.1 m₁ + walkSum p.2 m₂) :=
            (measurable_const.add ((measurable_walkSum m₁).comp measurable_fst)).add
              ((measurable_walkSum m₂).comp measurable_snd)
          have hE_eq : E = (Prod.fst ⁻¹' B₁) ∩ (fun p => x + walkSum p.1 m₁ + walkSum p.2 m₂) ⁻¹' Ico 0 L := by
            ext ⟨z₁, z₂⟩; simp only [E, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ico]
            constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
            · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
          rw [hE_eq]
          exact (hB₁.preimage measurable_fst).inter (measurableSet_Ico.preimage hm1)
        have hmeas_lhs : MeasurableSet (A ∩ {z | x + walkSum z n < L}) :=
          (measurableSet_all_pos n x).inter
            (measurableSet_lt (measurable_const.add (measurable_walkSum n)) measurable_const)
        calc stdWalkMeasure n (A ∩ {z | x + walkSum z n < L})
            = ((stdWalkMeasure m₁).prod (stdWalkMeasure m₂))
                (splitMeasEquiv hm₁_le ⁻¹' (A ∩ {z | x + walkSum z n < L})) :=
                (hmp.measure_preimage hmeas_lhs.nullMeasurableSet).symm
          _ ≤ ((stdWalkMeasure m₁).prod (stdWalkMeasure m₂)) E := measure_mono hpre
          _ = ∫⁻ z₁, stdWalkMeasure m₂ (Prod.mk z₁ ⁻¹' E) ∂(stdWalkMeasure m₁) :=
                Measure.prod_apply hmeas_E
          _ ≤ ∫⁻ z₁, B₁.indicator (fun _ => ENNReal.ofReal (L / Real.sqrt (Real.pi * (m₂ : ℝ)))) z₁
                ∂(stdWalkMeasure m₁) := by
              refine lintegral_mono fun z₁ => ?_
              by_cases hz₁ : z₁ ∈ B₁
              · rw [Set.indicator_of_mem hz₁]
                have hsec : Prod.mk z₁ ⁻¹' E =
                    (fun z₂ : Fin m₂ → ℝ => walkSum z₂ m₂) ⁻¹'
                      Ico (-(x + walkSum z₁ m₁)) (-(x + walkSum z₁ m₁) + L) := by
                  ext z₂; simp [E, hz₁]
                rw [hsec]
                have hlaw := stdWalkSum_hasLaw (K := m₂) (k := m₂) le_rfl
                have hmap_eq : stdWalkMeasure m₂ ((fun z₂ : Fin m₂ → ℝ => walkSum z₂ m₂) ⁻¹'
                    Ico (-(x + walkSum z₁ m₁)) (-(x + walkSum z₁ m₁) + L)) =
                    gaussianReal 0 ((m₂ : ℝ≥0) / 2)
                      (Ico (-(x + walkSum z₁ m₁)) (-(x + walkSum z₁ m₁) + L)) := by
                  rw [← hlaw.map_eq, Measure.map_apply (measurable_walkSum m₂) measurableSet_Ico]
                rw [hmap_eq]
                have hv_ne : ((m₂ : ℝ≥0) / 2) ≠ 0 :=
                  div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)
                have hbd := gaussianReal_Ico_le hv_ne (-(x + walkSum z₁ m₁)) hL_pos.le
                have hcoe : (2 * Real.pi * (((m₂ : ℝ≥0) / 2 : ℝ≥0) : ℝ)) = Real.pi * (m₂ : ℝ) := by
                  simp; ring
                rw [hcoe] at hbd
                rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
                exact ENNReal.ofReal_le_ofReal hbd
              · rw [Set.indicator_of_notMem hz₁]
                have hemp : Prod.mk z₁ ⁻¹' E = ∅ := by ext z₂; simp [E, hz₁]
                rw [hemp, measure_empty]
          _ = ENNReal.ofReal (L / Real.sqrt (Real.pi * (m₂ : ℝ))) * stdWalkMeasure m₁ B₁ :=
              lintegral_indicator_const (measurableSet_all_pos m₁ x) _
          _ ≤ ENNReal.ofReal (6 * (x + 2) / Real.sqrt (m₁ : ℝ)) *
                ENNReal.ofReal (L / Real.sqrt (Real.pi * (m₂ : ℝ))) := by
              rw [mul_comm]
              exact mul_le_mul_left (ih m₁ hm₁_lt hm₁_pos x hx) _
      calc stdWalkMeasure n A
          ≤ stdWalkMeasure n ((A ∩ {z | L ≤ x + walkSum z n}) ∪ (A ∩ {z | x + walkSum z n < L})) :=
              measure_mono hsub
        _ ≤ stdWalkMeasure n (A ∩ {z | L ≤ x + walkSum z n}) +
              stdWalkMeasure n (A ∩ {z | x + walkSum z n < L}) := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((x + 2) / L) +
              ENNReal.ofReal (6 * (x + 2) / Real.sqrt (m₁ : ℝ)) *
                ENNReal.ofReal (L / Real.sqrt (Real.pi * (m₂ : ℝ))) := add_le_add hpart1 hpart2
        _ = ENNReal.ofReal ((x + 2) / L +
              (6 * (x + 2) / Real.sqrt (m₁ : ℝ)) * (L / Real.sqrt (Real.pi * (m₂ : ℝ)))) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal (6 * (x + 2) / Real.sqrt (n : ℝ)) := by
              apply ENNReal.ofReal_le_ofReal
              have hm1r : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
              have hm2r : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
              have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
              set P : ℝ := Real.pi * (m₁ : ℝ) * (m₂ : ℝ)
              have hP_pos : 0 < P := by dsimp [P]; positivity
              have hprod_rt : Real.sqrt (m₁ : ℝ) * Real.sqrt (Real.pi * (m₂ : ℝ)) = P ^ (1 / 2 : ℝ) := by
                rw [← Real.sqrt_mul hm1r.le, Real.sqrt_eq_rpow]
                congr 1; dsimp [P]; ring
              have hP_split : P ^ (1 / 4 : ℝ) / P ^ (1 / 2 : ℝ) = (P ^ (1 / 4 : ℝ))⁻¹ := by
                have h2 : P ^ (1 / 2 : ℝ) = P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_add hP_pos]; norm_num
                rw [h2, div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos hP_pos _).ne', one_div]
              have hsum_eq : (x + 2) / L +
                  (6 * (x + 2) / Real.sqrt (m₁ : ℝ)) * (L / Real.sqrt (Real.pi * (m₂ : ℝ))) =
                  2 * Real.sqrt 6 * (x + 2) / P ^ (1 / 4 : ℝ) := by
                have hterm2 : (6 * (x + 2) / Real.sqrt (m₁ : ℝ)) * (L / Real.sqrt (Real.pi * (m₂ : ℝ))) =
                    Real.sqrt 6 * (x + 2) / P ^ (1 / 4 : ℝ) := by
                  have hrt6 : (6 : ℝ) / Real.sqrt 6 = Real.sqrt 6 := by
                    rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne',
                      Real.mul_self_sqrt (by norm_num)]
                  calc (6 * (x + 2) / Real.sqrt (m₁ : ℝ)) * (L / Real.sqrt (Real.pi * (m₂ : ℝ)))
                      = (6 / Real.sqrt 6) * (x + 2) * (P ^ (1 / 4 : ℝ) /
                          (Real.sqrt (m₁ : ℝ) * Real.sqrt (Real.pi * (m₂ : ℝ)))) := by
                          dsimp [L, P]; ring
                    _ = Real.sqrt 6 * (x + 2) * (P ^ (1 / 4 : ℝ))⁻¹ := by
                          rw [hrt6, hprod_rt, hP_split]
                    _ = Real.sqrt 6 * (x + 2) / P ^ (1 / 4 : ℝ) := by ring
                have hterm1 : (x + 2) / L = Real.sqrt 6 * (x + 2) / P ^ (1 / 4 : ℝ) := by
                  dsimp [L, P]; field_simp [(Real.rpow_pos_of_pos hP_pos _).ne',
                    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
                rw [hterm1, hterm2]; ring
              rw [hsum_eq]
              have hP_ge : (2 / 9 : ℝ) * Real.pi * (n : ℝ) ^ 2 ≤ P := by
                have hnat : 2 * n * n ≤ 9 * (m₁ * m₂) := by
                  have hq : n = 2 * m₁ + n % 2 := by omega
                  have hr : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
                  rcases hr with hr0 | hr1
                  · have : m₂ = m₁ := by omega
                    have : n = 2 * m₁ := by omega
                    nlinarith
                  · have : m₂ = m₁ + 1 := by omega
                    have : n = 2 * m₁ + 1 := by omega
                    nlinarith
                have hcast : (2 : ℝ) * (n : ℝ) ^ 2 ≤ 9 * ((m₁ : ℝ) * (m₂ : ℝ)) := by
                  have h' : ((2 * n * n : ℕ) : ℝ) ≤ ((9 * (m₁ * m₂) : ℕ) : ℝ) := by exact_mod_cast hnat
                  push_cast at h'; nlinarith
                dsimp [P]; nlinarith [Real.pi_pos]
              have h4 : (2 * Real.sqrt 6 * Real.sqrt (n : ℝ)) ^ 4 ≤ (6 * P ^ (1 / 4 : ℝ)) ^ 4 := by
                have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
                have hsqn : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hnr.le
                have hP4 : (P ^ (1 / 4 : ℝ)) ^ 4 = P := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; norm_num
                have hlhs : (2 * Real.sqrt 6 * Real.sqrt (n : ℝ)) ^ 4 = 576 * (n : ℝ) ^ 2 := by
                  calc (2 * Real.sqrt 6 * Real.sqrt (n : ℝ)) ^ 4
                      = 16 * ((Real.sqrt 6) ^ 2) ^ 2 * ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
                    _ = 576 * (n : ℝ) ^ 2 := by rw [hsq6, hsqn]; ring
                have hrhs : (6 * P ^ (1 / 4 : ℝ)) ^ 4 = 1296 * P := by
                  rw [mul_pow, hP4]; norm_num
                rw [hlhs, hrhs]
                have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
                nlinarith [sq_nonneg (n : ℝ)]
              have hroot : 2 * Real.sqrt 6 * Real.sqrt (n : ℝ) ≤ 6 * P ^ (1 / 4 : ℝ) := by
                by_contra hgt; push Not at hgt
                have : (6 * P ^ (1 / 4 : ℝ)) ^ 4 < (2 * Real.sqrt 6 * Real.sqrt (n : ℝ)) ^ 4 :=
                  pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
                linarith
              rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hP_pos _) (Real.sqrt_pos.mpr hnr)]
              nlinarith

/-- Concrete non-vacuity witness for `DiscreteSupermartingale`: at `n = 1, x = 0`, the killed-walk
supermartingale and survival bound hold concretely. -/
example :
    ∫⁻ z, ENNReal.ofReal (if (∀ j ∈ Finset.Icc 1 1, 0 < (0 : ℝ) + walkSum z j)
        then (0 : ℝ) + walkSum z 1 + 2 else 0) ∂(stdWalkMeasure 1) ≤ ENNReal.ofReal 2
    ∧ stdWalkMeasure 1 {z | ∀ j ∈ Finset.Icc 1 1, 0 < (0 : ℝ) + walkSum z j} ≤
        ENNReal.ofReal (6 * ((0 : ℝ) + 2) / Real.sqrt (1 : ℝ)) := by
  have h1 := killed_walk_supermartingale 1 (x := 0) le_rfl
  have h2 := discrete_walk_survival_bound 1 le_rfl 0 le_rfl
  exact ⟨by simpa using h1, h2⟩

end BallotBessel.ProbEngine
