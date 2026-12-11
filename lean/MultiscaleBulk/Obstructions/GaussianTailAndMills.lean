/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# Standard Normal Measure, CDF, Tail & Komatsu–Mills Bounds

Pure-Mathlib (`Bucket B = 0`) foundation for Paper B2-5 Theorem 4(2) (`GaussianCopulaGirsanov`
and `FourCouplingSeparation`), built directly on `ProbabilityTheory.gaussianReal 0 1`:

1. `stdGauss := ProbabilityTheory.gaussianReal 0 1`, `stdGaussPDF`, `stdGaussCDF`, `stdGaussTail`;
2. `stdGaussCDF_add_tail`, reflection symmetry `stdGaussTail_neg`, strict positivity
   `stdGaussTail_pos`, monotonicity, `HasDerivAt` and continuity of `Φ` and `1 - Φ`;
3. Exact Mills ratio upper bound `1 - Φ(x) ≤ φ(x) / x` (`x > 0`) and Komatsu–Gordon lower bound
   `(x / (x² + 1)) φ(x) ≤ 1 - Φ(x)` (`x ≥ 0`);
4. Global pointwise bound on `(1 - Φ(x))^{-α}` and integrability of `w ↦ (1 - Φ(w + s))^{-α}`
   against `stdGauss` for all `α ∈ (0, 1)` and `s ∈ ℝ`.
-/

namespace MultiscaleBulk.Obstructions

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology

/-- Standard normal probability measure `N(0, 1)` on `ℝ`. -/
noncomputable def stdGauss : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure stdGauss := by
  unfold stdGauss; infer_instance

/-- Standard normal probability density function `φ(x) = (2π)^{-1/2} exp(-x² / 2)`. -/
noncomputable def stdGaussPDF (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- Standard normal CDF `Φ(x) = ∫ t in Iic x, φ(t)`. -/
noncomputable def stdGaussCDF (x : ℝ) : ℝ := ∫ t in Iic x, stdGaussPDF t

/-- Standard normal survival function `1 - Φ(x) = ∫ t in Ioi x, φ(t)`. -/
noncomputable def stdGaussTail (x : ℝ) : ℝ := ∫ t in Ioi x, stdGaussPDF t

lemma stdGaussPDF_eq (x : ℝ) :
    stdGaussPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  unfold stdGaussPDF gaussianPDFReal
  simp

lemma stdGaussPDF_pos (x : ℝ) : 0 < stdGaussPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

lemma stdGaussPDF_nonneg (x : ℝ) : 0 ≤ stdGaussPDF x :=
  (stdGaussPDF_pos x).le

lemma stdGaussPDF_neg (x : ℝ) : stdGaussPDF (-x) = stdGaussPDF x := by
  simp [stdGaussPDF_eq]

lemma continuous_stdGaussPDF : Continuous stdGaussPDF := by
  have heq : stdGaussPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    ext x; exact stdGaussPDF_eq x
  rw [heq]; fun_prop

lemma integrable_stdGaussPDF : Integrable stdGaussPDF :=
  integrable_gaussianPDFReal 0 1

lemma integral_stdGaussPDF : ∫ x, stdGaussPDF x = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- Integration against `stdGauss` equals Lebesgue integration weighted by `stdGaussPDF`. -/
lemma integral_stdGauss_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂stdGauss = ∫ x, stdGaussPDF x * f x := by
  unfold stdGauss
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [stdGaussPDF, smul_eq_mul]

/-- Set integration against `stdGauss` equals Lebesgue set integration weighted by `stdGaussPDF`. -/
lemma setIntegral_stdGauss_eq {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂stdGauss = ∫ x in s, stdGaussPDF x * f x := by
  rw [← integral_indicator hs, ← integral_indicator hs, integral_stdGauss_eq]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

/-- Integrability against `stdGauss` is equivalent to Lebesgue integrability weighted by `φ`. -/
lemma integrable_stdGauss_iff {f : ℝ → ℝ} :
    Integrable f stdGauss ↔ Integrable (fun x => stdGaussPDF x * f x) volume := by
  unfold stdGauss
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hlt : ∀ᵐ x ∂volume, gaussianPDF 0 1 x < ∞ := ae_of_all _ fun _ => gaussianPDF_lt_top
  rw [integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable hlt]
  refine integrable_congr (ae_of_all _ fun x => ?_)
  simp [stdGaussPDF, smul_eq_mul]

/-- Integrability of `|x| * exp(-a * x²)` for any `a > 0`. -/
lemma integrable_abs_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => |x| * Real.exp (-a * x ^ 2)) volume := by
  have h1 := (integrable_rpow_mul_exp_neg_mul_sq ha (show (-1 : ℝ) < 1 by norm_num)).norm
  refine h1.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, Real.rpow_one, abs_of_pos (Real.exp_pos _)]

/-- Exact identity `Φ(x) + (1 - Φ(x)) = 1`. -/
theorem stdGaussCDF_add_tail (x : ℝ) : stdGaussCDF x + stdGaussTail x = 1 := by
  unfold stdGaussCDF stdGaussTail
  have hcompl : (Iic x)ᶜ = Ioi x := Set.compl_Iic
  rw [← hcompl, integral_add_compl measurableSet_Iic integrable_stdGaussPDF, integral_stdGaussPDF]

lemma stdGaussTail_eq_one_sub_CDF (x : ℝ) : stdGaussTail x = 1 - stdGaussCDF x := by
  linarith [stdGaussCDF_add_tail x]

/-- Reflection symmetry `1 - Φ(-x) = Φ(x)`. -/
theorem stdGaussTail_neg (x : ℝ) : stdGaussTail (-x) = stdGaussCDF x := by
  unfold stdGaussTail stdGaussCDF
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iic]
  have hneg := integral_neg_eq_self (fun t => (Ioi (-x)).indicator stdGaussPDF t) volume
  rw [← hneg]
  have hIio : ∫ t, (Iio x).indicator stdGaussPDF t = ∫ t, (Iic x).indicator stdGaussPDF t := by
    rw [integral_indicator measurableSet_Iio, integral_indicator measurableSet_Iic]
    exact setIntegral_congr_set Iio_ae_eq_Iic
  rw [← hIio]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t < x
  · have h1 : -t ∈ Ioi (-x) := by simp only [mem_Ioi]; linarith
    have h2 : t ∈ Iio x := ht
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, stdGaussPDF_neg]
  · have h1 : -t ∉ Ioi (-x) := by simp only [mem_Ioi]; linarith
    have h2 : t ∉ Iio x := ht
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

lemma stdGaussCDF_neg (x : ℝ) : stdGaussCDF (-x) = stdGaussTail x := by
  have := stdGaussTail_neg (-x)
  simpa using this.symm

/-- `stdGaussTail x > 0` for every real `x`. -/
theorem stdGaussTail_pos (x : ℝ) : 0 < stdGaussTail x := by
  unfold stdGaussTail
  have hsub : Icc (x + 1) (x + 2) ⊆ Ioi x := fun t ht => by
    simp only [mem_Ioi]; linarith [ht.1]
  have hle : ∫ t in Icc (x + 1) (x + 2), stdGaussPDF t ≤ ∫ t in Ioi x, stdGaussPDF t :=
    setIntegral_mono_set integrable_stdGaussPDF.integrableOn
      (ae_of_all _ fun t => stdGaussPDF_nonneg t) (Eventually.of_forall hsub)
  have hmin : ∀ t ∈ Icc (x + 1) (x + 2), stdGaussPDF (max |x + 1| |x + 2|) ≤ stdGaussPDF t := by
    intro t ht
    rw [stdGaussPDF_eq, stdGaussPDF_eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have habs : |t| ≤ max |x + 1| |x + 2| := by
      rw [abs_le]
      constructor
      · have h1 : -|x + 1| ≤ x + 1 := neg_abs_le _
        have h2 : |x + 1| ≤ max |x + 1| |x + 2| := le_max_left _ _
        linarith [ht.1]
      · have h1 : x + 2 ≤ |x + 2| := le_abs_self _
        have h2 : |x + 2| ≤ max |x + 1| |x + 2| := le_max_right _ _
        linarith [ht.2]
    have hsq : t ^ 2 ≤ (max |x + 1| |x + 2|) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg t) habs
      simpa [sq, sq_abs] using this
    linarith
  have hc_pos : 0 < stdGaussPDF (max |x + 1| |x + 2|) := stdGaussPDF_pos _
  have hconst : stdGaussPDF (max |x + 1| |x + 2|) ≤ ∫ t in Icc (x + 1) (x + 2), stdGaussPDF t := by
    have h1 : ∫ _ in Icc (x + 1) (x + 2), stdGaussPDF (max |x + 1| |x + 2|) ≤
        ∫ t in Icc (x + 1) (x + 2), stdGaussPDF t :=
      setIntegral_mono_on (integrableOn_const (by simp))
        integrable_stdGaussPDF.integrableOn measurableSet_Icc hmin
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)] at h1
    have hlen : x + 2 - (x + 1) = 1 := by ring
    rw [hlen, one_smul] at h1
    exact h1
  linarith

lemma stdGaussCDF_pos (x : ℝ) : 0 < stdGaussCDF x := by
  rw [← stdGaussTail_neg]; exact stdGaussTail_pos (-x)

lemma stdGaussTail_lt_one (x : ℝ) : stdGaussTail x < 1 := by
  linarith [stdGaussCDF_add_tail x, stdGaussCDF_pos x]

lemma stdGaussTail_antitone : Antitone stdGaussTail := by
  intro a b hab
  unfold stdGaussTail
  exact setIntegral_mono_set integrable_stdGaussPDF.integrableOn
    (ae_of_all _ fun t => stdGaussPDF_nonneg t)
    (Eventually.of_forall fun t ht => lt_of_le_of_lt hab ht)

/-- Fundamental identity `stdGaussTail a - stdGaussTail b = ∫ t in a..b, φ(t)`. -/
lemma stdGaussTail_sub (a b : ℝ) :
    stdGaussTail a - stdGaussTail b = ∫ t in a..b, stdGaussPDF t := by
  have hle_case : ∀ u v : ℝ, u ≤ v →
      stdGaussTail u - stdGaussTail v = ∫ t in u..v, stdGaussPDF t := by
    intro u v huv
    rw [intervalIntegral.integral_of_le huv]
    unfold stdGaussTail
    have hunion : Ioi u = Ioc u v ∪ Ioi v := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro ht
        by_cases htv : t ≤ v
        · exact Or.inl ⟨ht, htv⟩
        · exact Or.inr (lt_of_not_ge htv)
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · exact lt_of_le_of_lt huv ht
    have hdisj : Disjoint (Ioc u v) (Ioi v) := by
      rw [Set.disjoint_iff]; intro t ⟨h1, h2⟩; linarith [h1.2, h2.out]
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      integrable_stdGaussPDF.integrableOn integrable_stdGaussPDF.integrableOn]
    ring
  rcases le_total a b with hab | hba
  · exact hle_case a b hab
  · rw [intervalIntegral.integral_symm, ← hle_case b a hba]; ring

lemma hasDerivAt_stdGaussTail (x : ℝ) : HasDerivAt stdGaussTail (-stdGaussPDF x) x := by
  have h1 : HasDerivAt (fun y => ∫ t in x..y, stdGaussPDF t) (stdGaussPDF x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_stdGaussPDF.intervalIntegrable _ _)
      (continuous_stdGaussPDF.stronglyMeasurableAtFilter _ _)
      continuous_stdGaussPDF.continuousAt
  have heq : stdGaussTail = fun y => stdGaussTail x - ∫ t in x..y, stdGaussPDF t := by
    ext y; linarith [stdGaussTail_sub x y]
  rw [heq]
  exact h1.const_sub (stdGaussTail x)

lemma hasDerivAt_stdGaussCDF (x : ℝ) : HasDerivAt stdGaussCDF (stdGaussPDF x) x := by
  have heq : stdGaussCDF = fun y => 1 - stdGaussTail y := by
    ext y; linarith [stdGaussCDF_add_tail y]
  rw [heq]
  simpa using (hasDerivAt_stdGaussTail x).const_sub (1 : ℝ)

lemma continuous_stdGaussTail : Continuous stdGaussTail :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_stdGaussTail x).continuousAt

lemma continuous_stdGaussCDF : Continuous stdGaussCDF :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_stdGaussCDF x).continuousAt

lemma hasDerivAt_stdGaussPDF (x : ℝ) : HasDerivAt stdGaussPDF (-x * stdGaussPDF x) x := by
  have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-x) x := by
    have ha : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert (ha.neg).div_const 2 using 1; ring
  have h2 := h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have heq : stdGaussPDF = fun s => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) := by
    ext s; exact stdGaussPDF_eq s
  rw [heq]
  convert h2 using 1
  ring

lemma tendsto_stdGaussPDF_atTop : Tendsto stdGaussPDF atTop (𝓝 0) := by
  have hsq : Tendsto (fun s : ℝ => -s ^ 2 / 2) atTop atBot := by
    have h1 := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (show (0 : ℝ) < 2 by norm_num)
    simpa [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp h1
  have heq : stdGaussPDF = fun s => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) := by
    ext s; exact stdGaussPDF_eq s
  rw [heq]
  simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi))⁻¹

/-- **Mills Ratio Upper Bound:** For all `x > 0`, `1 - Φ(x) ≤ φ(x) / x`. -/
theorem stdGaussTail_le_mills {x : ℝ} (hx : 0 < x) :
    stdGaussTail x ≤ stdGaussPDF x / x := by
  have hderiv : ∀ t ∈ Ici x,
      HasDerivAt (fun s => -stdGaussPDF s) (t * stdGaussPDF t) t := by
    intro t _
    simpa using (hasDerivAt_stdGaussPDF t).fun_neg
  have htend : Tendsto (fun s => -stdGaussPDF s) atTop (𝓝 0) := by
    simpa using tendsto_stdGaussPDF_atTop.neg
  have hint_t : IntegrableOn (fun t => t * stdGaussPDF t) (Ioi x) := by
    have hdom := (integrable_abs_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
    have h2 : Integrable (fun t : ℝ => t * stdGaussPDF t) volume := by
      refine hdom.mono' (continuous_id.mul continuous_stdGaussPDF).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPDF_pos t), stdGaussPDF_eq]
      have : -t ^ 2 / 2 = -(1 / 2 : ℝ) * t ^ 2 := by ring
      rw [this]; apply le_of_eq; ring
    exact h2.integrableOn
  have hftc : ∫ t in Ioi x, t * stdGaussPDF t = stdGaussPDF x := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_t htend
    simpa using this
  have hmono : ∫ t in Ioi x, x * stdGaussPDF t ≤ ∫ t in Ioi x, t * stdGaussPDF t := by
    refine setIntegral_mono_on (integrable_stdGaussPDF.integrableOn.const_mul x) hint_t
      measurableSet_Ioi fun t ht => ?_
    exact mul_le_mul_of_nonneg_right (le_of_lt ht) (stdGaussPDF_nonneg t)
  rw [integral_const_mul, hftc] at hmono
  change x * stdGaussTail x ≤ stdGaussPDF x at hmono
  exact (le_div_iff₀ hx).mpr (by linarith)

/-- **Komatsu–Gordon Mills Ratio Lower Bound:**
For all `x ≥ 0`, `(x / (x² + 1)) φ(x) ≤ 1 - Φ(x)`. -/
theorem komatsu_mills_le_stdGaussTail {x : ℝ} (_hx : 0 ≤ x) :
    (x / (x ^ 2 + 1)) * stdGaussPDF x ≤ stdGaussTail x := by
  let F : ℝ → ℝ := fun t => -(t / (t ^ 2 + 1)) * stdGaussPDF t
  let F' : ℝ → ℝ := fun t => (1 - 2 / (t ^ 2 + 1) ^ 2) * stdGaussPDF t
  have hderiv : ∀ t ∈ Ici x, HasDerivAt F (F' t) t := by
    intro t _
    have hden : t ^ 2 + 1 ≠ 0 := by positivity
    have hrat : HasDerivAt (fun s : ℝ => -(s / (s ^ 2 + 1)))
        (-(1 * (t ^ 2 + 1) - t * (2 * t)) / (t ^ 2 + 1) ^ 2) t := by
      have hd1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
      convert (hd1.div hd2 hden).neg using 1; ring
    have hprod := hrat.mul (hasDerivAt_stdGaussPDF t)
    convert hprod using 1
    dsimp [F']
    field_simp [hden]; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_stdGaussPDF_atTop
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp [F]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity),
      abs_of_pos (stdGaussPDF_pos t)]
    have h1 : t / (t ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (t - 1)]
    exact mul_le_of_le_one_left (stdGaussPDF_nonneg t) h1
  have hintF' : IntegrableOn F' (Ioi x) := by
    have hcontF' : Continuous F' := by
      dsimp [F']
      have hden_cont : Continuous (fun t : ℝ => (t ^ 2 + 1) ^ 2) :=
        ((continuous_pow 2).add continuous_const).pow 2
      have hden_ne : ∀ t : ℝ, (t ^ 2 + 1) ^ 2 ≠ 0 := fun t => by positivity
      exact (continuous_const.sub (continuous_const.div hden_cont hden_ne)).mul continuous_stdGaussPDF
    refine integrable_stdGaussPDF.integrableOn.mono' hcontF'.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    dsimp [F']
    rw [abs_mul, abs_of_pos (stdGaussPDF_pos t)]
    have h1 : |1 - 2 / (t ^ 2 + 1) ^ 2| ≤ 1 := by
      have hpos : 0 < (t ^ 2 + 1) ^ 2 := by positivity
      have hge1 : 1 ≤ (t ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg t]
      have hle2 : 2 / (t ^ 2 + 1) ^ 2 ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
      have hnn : 0 ≤ 2 / (t ^ 2 + 1) ^ 2 := by positivity
      rw [abs_le]; constructor <;> linarith
    exact mul_le_of_le_one_left (stdGaussPDF_nonneg t) h1
  have hftc : ∫ t in Ioi x, F' t = (x / (x ^ 2 + 1)) * stdGaussPDF x := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintF' htend
    dsimp [F] at this; linarith
  have hmono : ∫ t in Ioi x, F' t ≤ ∫ t in Ioi x, stdGaussPDF t := by
    refine setIntegral_mono_on hintF' integrable_stdGaussPDF.integrableOn measurableSet_Ioi
      fun t _ => ?_
    dsimp [F']
    have hle1 : 1 - 2 / (t ^ 2 + 1) ^ 2 ≤ 1 := by
      have : 0 ≤ 2 / (t ^ 2 + 1) ^ 2 := by positivity
      linarith
    exact mul_le_of_le_one_left (stdGaussPDF_nonneg t) hle1
  rw [hftc] at hmono
  exact hmono

/-- Pointwise upper bound on `(1 - Φ(x))^{-α}` valid for ALL `x ∈ ℝ` (`α > 0`). -/
lemma stdGaussTail_neg_rpow_le {α : ℝ} (hα0 : 0 < α) (x : ℝ) :
    (stdGaussTail x) ^ (-α) ≤
      (stdGaussTail 1) ^ (-α) +
        (2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + |x|) ^ α * Real.exp (α * x ^ 2 / 2) := by
  by_cases hx : x ≤ 1
  · have h1 : stdGaussTail 1 ≤ stdGaussTail x := stdGaussTail_antitone hx
    have h2 : (stdGaussTail x) ^ (-α) ≤ (stdGaussTail 1) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (stdGaussTail_pos 1) h1 (by linarith)
    have hnn : 0 ≤ (2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + |x|) ^ α *
        Real.exp (α * x ^ 2 / 2) := by positivity
    linarith
  · push Not at hx
    have hx_pos : 0 < x := by linarith
    have hkom := komatsu_mills_le_stdGaussTail hx_pos.le
    have h2x : (1 : ℝ) / (2 * x) ≤ x / (x ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hlb : (2 * x)⁻¹ * stdGaussPDF x ≤ stdGaussTail x := by
      have := mul_le_mul_of_nonneg_right h2x (stdGaussPDF_nonneg x)
      rw [one_div] at this; exact le_trans this hkom
    have hlb_pos : 0 < (2 * x)⁻¹ * stdGaussPDF x :=
      mul_pos (inv_pos.mpr (by positivity)) (stdGaussPDF_pos x)
    have hrpow : (stdGaussTail x) ^ (-α) ≤ ((2 * x)⁻¹ * stdGaussPDF x) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hlb_pos hlb (by linarith)
    have hrew : ((2 * x)⁻¹ * stdGaussPDF x) ^ (-α) =
        (2 * Real.sqrt (2 * Real.pi)) ^ α * x ^ α * Real.exp (α * x ^ 2 / 2) := by
      rw [stdGaussPDF_eq]
      have hsimp : (2 * x)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
          ((2 * Real.sqrt (2 * Real.pi)) * x)⁻¹ * Real.exp (-x ^ 2 / 2) := by
        rw [mul_inv, mul_inv]; ring
      rw [hsimp, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        Real.mul_rpow (by positivity) hx_pos.le, ← Real.exp_mul]
      congr 1; congr 1; ring
    have hxle : x ^ α ≤ (1 + |x|) ^ α := by
      apply Real.rpow_le_rpow hx_pos.le _ hα0.le
      rw [abs_of_pos hx_pos]; linarith
    have hmain : ((2 * x)⁻¹ * stdGaussPDF x) ^ (-α) ≤
        (2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + |x|) ^ α * Real.exp (α * x ^ 2 / 2) := by
      rw [hrew]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxle (by positivity)) (Real.exp_pos _).le
    have hnn0 : 0 ≤ (stdGaussTail 1) ^ (-α) := (Real.rpow_pos_of_pos (stdGaussTail_pos 1) _).le
    linarith

/-- Key integrability lemma: for `0 < α < 1` and any real shift `s`, the function
`w ↦ (1 - Φ(w + s))^{-α}` is integrable with respect to `stdGauss`. -/
lemma integrable_stdGaussTail_neg_rpow_shift {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s : ℝ) :
    Integrable (fun w => (stdGaussTail (w + s)) ^ (-α)) stdGauss := by
  have hcont : Continuous (fun w => (stdGaussTail (w + s)) ^ (-α)) :=
    Continuous.rpow_const (continuous_stdGaussTail.comp (continuous_id.add continuous_const))
      fun _ => Or.inl (stdGaussTail_pos _).ne'
  rw [integrable_stdGauss_iff]
  set δ : ℝ := (1 - α) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set wstar : ℝ := α * s / (1 - α)
  set C_exp : ℝ := α * s ^ 2 / (2 * (1 - α))
  have hquad : ∀ w : ℝ, α * (w + s) ^ 2 / 2 - w ^ 2 / 2 = -δ * (w - wstar) ^ 2 + C_exp := by
    intro w
    dsimp [δ, wstar, C_exp]
    have h1α : 1 - α ≠ 0 := by linarith
    field_simp [h1α]
    ring
  have hdom1 : Integrable (fun w => stdGaussPDF w * (stdGaussTail 1) ^ (-α)) volume :=
    integrable_stdGaussPDF.mul_const _
  set A_const : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α * Real.exp C_exp
  have hAc_nn : 0 ≤ A_const := by dsimp [A_const]; positivity
  have hdom2a : Integrable (fun w => (A_const * (1 + |s| + |wstar|)) *
      Real.exp (-δ * (w - wstar) ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq hδ).comp_sub_right wstar).const_mul _
  have hdom2b : Integrable (fun w => A_const * (|w - wstar| * Real.exp (-δ * (w - wstar) ^ 2))) volume :=
    ((integrable_abs_mul_exp_neg_mul_sq hδ).comp_sub_right wstar).const_mul _
  have hdom : Integrable (fun w =>
      stdGaussPDF w * (stdGaussTail 1) ^ (-α) +
      ((A_const * (1 + |s| + |wstar|)) * Real.exp (-δ * (w - wstar) ^ 2) +
        A_const * (|w - wstar| * Real.exp (-δ * (w - wstar) ^ 2)))) volume :=
    hdom1.add (hdom2a.add hdom2b)
  refine hdom.mono' (continuous_stdGaussPDF.mul hcont).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  have hnn : 0 ≤ stdGaussPDF w * (stdGaussTail (w + s)) ^ (-α) :=
    mul_nonneg (stdGaussPDF_nonneg w) (Real.rpow_pos_of_pos (stdGaussTail_pos _) _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hmul := mul_le_mul_of_nonneg_left (stdGaussTail_neg_rpow_le hα0 (w + s)) (stdGaussPDF_nonneg w)
  rw [mul_add] at hmul
  refine le_trans hmul (add_le_add le_rfl ?_)
  have hexp : stdGaussPDF w * ((2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + |w + s|) ^ α *
      Real.exp (α * (w + s) ^ 2 / 2)) =
      A_const * ((1 + |w + s|) ^ α * Real.exp (-δ * (w - wstar) ^ 2)) := by
    rw [stdGaussPDF_eq]
    have he : Real.exp (-w ^ 2 / 2) * Real.exp (α * (w + s) ^ 2 / 2) =
        Real.exp C_exp * Real.exp (-δ * (w - wstar) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hquad w]
    dsimp [A_const]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) *
          ((2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + |w + s|) ^ α * Real.exp (α * (w + s) ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α *
          (1 + |w + s|) ^ α * (Real.exp (-w ^ 2 / 2) * Real.exp (α * (w + s) ^ 2 / 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α *
          (1 + |w + s|) ^ α * (Real.exp C_exp * Real.exp (-δ * (w - wstar) ^ 2)) := by rw [he]
      _ = _ := by ring
  rw [hexp]
  have hpow : (1 + |w + s|) ^ α ≤ 1 + |w + s| := by
    calc (1 + |w + s|) ^ α ≤ (1 + |w + s|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w + s)]) hα1.le
      _ = 1 + |w + s| := Real.rpow_one _
  have htri : |w + s| ≤ |s| + |wstar| + |w - wstar| := by
    have h1 : w + s = s + wstar + (w - wstar) := by ring
    rw [h1]
    exact le_trans (abs_add_le _ _) (by linarith [abs_add_le s wstar])
  have hlin : (1 + |w + s|) ^ α ≤ (1 + |s| + |wstar|) + |w - wstar| := by linarith
  have hstep1 := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-δ * (w - wstar) ^ 2)).le
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 hAc_nn
  calc A_const * ((1 + |w + s|) ^ α * Real.exp (-δ * (w - wstar) ^ 2))
      ≤ A_const * (((1 + |s| + |wstar|) + |w - wstar|) * Real.exp (-δ * (w - wstar) ^ 2)) := hstep2
    _ = (A_const * (1 + |s| + |wstar|)) * Real.exp (-δ * (w - wstar) ^ 2) +
        A_const * (|w - wstar| * Real.exp (-δ * (w - wstar) ^ 2)) := by ring

/-- Concrete witness for `GaussianTailAndMills`: exact `Φ(0) + (1 - Φ(0)) = 1`,
Komatsu lower bound and Mills upper bound at `x = 1`. -/
example :
    stdGaussCDF 0 + stdGaussTail 0 = 1
    ∧ (1 / (1 ^ 2 + 1)) * stdGaussPDF 1 ≤ stdGaussTail 1
    ∧ stdGaussTail 1 ≤ stdGaussPDF 1 / 1 :=
  ⟨stdGaussCDF_add_tail 0, komatsu_mills_le_stdGaussTail zero_le_one,
    stdGaussTail_le_mills zero_lt_one⟩

end MultiscaleBulk.Obstructions
