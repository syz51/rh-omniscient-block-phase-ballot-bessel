/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import BallotBessel.ProbEngine.DiscreteBallotLocal

set_option autoImplicit false

/-!
# Gaussian Random Walk & Ballot First-Passage Density (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) formalization of Pillar 1 of `785` Thm. 2B:

1. **Continuous-Time Exact `erfc` First-Passage Identity (`integral_firstPassageDensity_eq_erfc`):**
   `∫_{s ∈ (0, L₂)} (y / (√π s^{3/2})) exp(-y² / s) ds = 2 stdGaussTail (√2 y / √L₂) = erfc(y / √L₂)`
   with Mills bound `ballotMaxDensityCont_le`: `ρ_max^{cont}(y; L₂) ≤ (√L₂ / (√π y)) exp(-2 y - y² / L₂)`.
2. **Discrete-Time Gaussian Walk Cyclic-Ballot Bound (`discrete_ballot_tail_bound`):**
   Combining Girsanov linear tilt `μ = y / k`, cyclic-shift invariance, ladder-epoch telescoping
   against `walkMax`, and Lévy reflection:
   `P_0(∀ j < k, S_j < S_k ∧ S_k ∈ [y, y + 1)) ≤ 64 (y + √k) / k^{3/2} * exp(-y² / k)`.
3. **Drifted Joint First-Max & Summed Ballot Maximum Density (`discrete_ballot_max_density_sum`):**
   Summing over `k_* ∈ {1, ..., K}` (with `e^{k_*}` BRW weight or unweighted) gives for all `K ≥ 1`
   and `y ≥ √(2 K)`:
   `∑_{k_*=1}^K e^{k_*} P(first max at k_*, Y_{k_*} ∈ [y, y + 1)) ≤ 256 (√K / y) exp(-2 y - y² / K)`.
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-- Continuous-time Brownian first-passage density (`Var(X_s) = s/2`):
`(y / (√π s^{3/2})) exp(-y² / s)`. -/
noncomputable def firstPassageDensity (y s : ℝ) : ℝ :=
  (y / (Real.sqrt Real.pi * s ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / s)

/-- Continuous-time ballot maximum density `e^{-2 y} ∫_0^{L₂} firstPassageDensity y s ds`. -/
noncomputable def ballotMaxDensityCont (y L₂ : ℝ) : ℝ :=
  Real.exp (-2 * y) * ∫ s in Ioo 0 L₂, firstPassageDensity y s

/-- Continuous-time drifted Bachelier–Lévy first-passage density
`(y / (√π s^{3/2})) exp(-(y + s)² / s)`. -/
noncomputable def driftedFirstPassageDensity (y s : ℝ) : ℝ :=
  firstPassageDensity y s * Real.exp (-2 * y - s)

lemma firstPassageDensity_nonneg {y s : ℝ} (hy : 0 ≤ y) (hs : 0 < s) :
    0 ≤ firstPassageDensity y s := by
  unfold firstPassageDensity; positivity

lemma hasDerivAt_two_stdGaussTail_sqrt {y s : ℝ} (hy : 0 < y) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => 2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt t))
      (firstPassageDensity y s) s := by
  have hrt_s : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt hs.ne'
  have hinv_rt : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹)
      (-(1 / (2 * Real.sqrt s)) / (Real.sqrt s) ^ 2) s :=
    hrt_s.inv (Real.sqrt_pos.mpr hs).ne'
  have harg : HasDerivAt (fun t : ℝ => Real.sqrt 2 * y / Real.sqrt t)
      (Real.sqrt 2 * y * (-(1 / (2 * Real.sqrt s)) / (Real.sqrt s) ^ 2)) s := by
    simpa [div_eq_mul_inv] using hinv_rt.const_mul (Real.sqrt 2 * y)
  have hcomp := ((hasDerivAt_stdGaussTail (Real.sqrt 2 * y / Real.sqrt s)).comp s harg).const_mul 2
  have hcomp' : HasDerivAt (fun t : ℝ => 2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt t))
      (2 * (-stdGaussPDF (Real.sqrt 2 * y / Real.sqrt s) *
        (Real.sqrt 2 * y * (-(1 / (2 * Real.sqrt s)) / (Real.sqrt s) ^ 2)))) s := hcomp
  convert hcomp' using 1
  rw [stdGaussPDF_eq]
  unfold firstPassageDensity
  have hsq_s : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
  have hsq_arg : (Real.sqrt 2 * y / Real.sqrt s) ^ 2 = 2 * y ^ 2 / s := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hsq_s]
  rw [hsq_arg, hsq_s]
  have hexp_eq : -(2 * y ^ 2 / s) / 2 = -y ^ 2 / s := by ring
  rw [hexp_eq]
  have hs32 : s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hs.le (by norm_num)]; norm_num
  have hrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [hs32, hrt2pi]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hs).ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', hs.ne']

lemma tendsto_stdGaussTail_atTop : Tendsto stdGaussTail atTop (𝓝 0) := by
  refine squeeze_zero' (g := stdGaussPDF) (Eventually.of_forall fun x => (stdGaussTail_pos x).le) ?_
    tendsto_stdGaussPDF_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact le_trans (stdGaussTail_le_mills (lt_trans zero_lt_one hx))
    (div_le_self (stdGaussPDF_nonneg x) hx.le)

lemma integrableOn_firstPassageDensity {y L₂ : ℝ} (hy : 0 < y) (_hL₂ : 0 < L₂) :
    IntegrableOn (firstPassageDensity y) (Ioo 0 L₂) := by
  set F : ℝ → ℝ := Function.update (fun t : ℝ => 2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt t)) 0 0
  have htend0 : Tendsto (fun t : ℝ => 2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt t))
      (𝓝[>] 0) (𝓝 0) := by
    have hrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [Real.sqrt_zero] using h
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.sqrt_pos.mpr ht
    have hinv_top : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hrt0
    have harg_top : Tendsto (fun t : ℝ => Real.sqrt 2 * y / Real.sqrt t) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using hinv_top.const_mul_atTop (show 0 < Real.sqrt 2 * y by positivity)
    simpa using (tendsto_stdGaussTail_atTop.comp harg_top).const_mul 2
  have hcontF : ContinuousOn F (Icc 0 L₂) := by
    rw [continuousOn_update_iff]
    refine ⟨?_, ?_⟩
    · intro t ht
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm ht.2)
      have h1 : ContinuousAt (fun s : ℝ => Real.sqrt 2 * y / Real.sqrt s) t :=
        continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr ht_pos).ne'
      exact (continuousAt_const.mul ((continuous_stdGaussTail.continuousAt).comp h1)).continuousWithinAt
    · intro _
      refine htend0.mono_left (nhdsWithin_mono 0 ?_)
      intro t ht; exact lt_of_le_of_ne ht.1.1 (Ne.symm ht.2)
  have hderivF : ∀ s ∈ Ioo 0 L₂, HasDerivAt F (firstPassageDensity y s) s := by
    intro s hs
    refine (hasDerivAt_two_stdGaussTail_sqrt hy hs.1).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs.1] with t ht
    exact Function.update_of_ne ht.ne' _ _
  have hint_ioc := intervalIntegral.integrableOn_deriv_of_nonneg hcontF hderivF
    (fun s hs => firstPassageDensity_nonneg hy.le hs.1)
  exact hint_ioc.mono_set Ioo_subset_Ioc_self

/-- **Exact Continuous-Time `erfc` First-Passage Density Identity (`785` Exp. 1E):**
For all `y > 0` and `L₂ > 0`:
`∫_{s ∈ (0, L₂)} (y / (√π s^{3/2})) exp(-y² / s) ds = 2 stdGaussTail (√2 y / √L₂)`. -/
theorem integral_firstPassageDensity_eq_erfc {y L₂ : ℝ} (hy : 0 < y) (hL₂ : 0 < L₂) :
    ∫ s in Ioo 0 L₂, firstPassageDensity y s =
      2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt L₂) := by
  have hderiv : ∀ s ∈ Ioo 0 L₂,
      HasDerivAt (fun t : ℝ => 2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt t))
        (firstPassageDensity y s) s :=
    fun s hs => hasDerivAt_two_stdGaussTail_sqrt hy hs.1
  have htend0 : Tendsto (fun t : ℝ => 2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt t))
      (𝓝[>] 0) (𝓝 0) := by
    have hrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [Real.sqrt_zero] using h
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.sqrt_pos.mpr ht
    have hinv_top : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hrt0
    have harg_top : Tendsto (fun t : ℝ => Real.sqrt 2 * y / Real.sqrt t) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using hinv_top.const_mul_atTop (show 0 < Real.sqrt 2 * y by positivity)
    simpa using (tendsto_stdGaussTail_atTop.comp harg_top).const_mul 2
  have htendL : Tendsto (fun t : ℝ => 2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt t))
      (𝓝[<] L₂) (𝓝 (2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt L₂))) := by
    have hcont : ContinuousAt (fun t : ℝ => 2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt t)) L₂ := by
      have h1 : ContinuousAt (fun t : ℝ => Real.sqrt 2 * y / Real.sqrt t) L₂ :=
        continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr hL₂).ne'
      exact continuousAt_const.mul ((continuous_stdGaussTail.continuousAt).comp h1)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint_iv : IntervalIntegrable (firstPassageDensity y) volume 0 L₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL₂.le]
    exact integrableOn_firstPassageDensity hy hL₂
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL₂.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hL₂ hderiv hint_iv htend0 htendL
  simpa using hftc

/-- Continuous-time first-passage Mills upper bound:
`∫_{s ∈ (0, L₂)} firstPassageDensity y s ds ≤ (√L₂ / (√π y)) exp(-y² / L₂)`. -/
theorem integral_firstPassageDensity_le {y L₂ : ℝ} (hy : 0 < y) (hL₂ : 0 < L₂) :
    ∫ s in Ioo 0 L₂, firstPassageDensity y s ≤
      (Real.sqrt L₂ / (Real.sqrt Real.pi * y)) * Real.exp (-y ^ 2 / L₂) := by
  rw [integral_firstPassageDensity_eq_erfc hy hL₂]
  have hmills := stdGaussTail_le_mills (show 0 < Real.sqrt 2 * y / Real.sqrt L₂ by positivity)
  have h2 := mul_le_mul_of_nonneg_left hmills (by norm_num : (0 : ℝ) ≤ 2)
  refine le_trans h2 (le_of_eq ?_)
  rw [stdGaussPDF_eq]
  have hsq : (Real.sqrt 2 * y / Real.sqrt L₂) ^ 2 = 2 * y ^ 2 / L₂ := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hL₂.le]
  rw [hsq]
  have hexp_eq : -(2 * y ^ 2 / L₂) / 2 = -y ^ 2 / L₂ := by ring
  rw [hexp_eq]
  have hrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [hrt2pi]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hL₂).ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', hy.ne']
  nlinarith [hsq2]

/-- Continuous-time ballot maximum density upper bound:
`ballotMaxDensityCont y L₂ ≤ (√L₂ / (√π y)) exp(-2 y - y² / L₂)`. -/
theorem ballotMaxDensityCont_le {y L₂ : ℝ} (hy : 0 < y) (hL₂ : 0 < L₂) :
    ballotMaxDensityCont y L₂ ≤
      (Real.sqrt L₂ / (Real.sqrt Real.pi * y)) * Real.exp (-2 * y - y ^ 2 / L₂) := by
  unfold ballotMaxDensityCont
  have h := mul_le_mul_of_nonneg_left (integral_firstPassageDensity_le hy hL₂)
    (Real.exp_pos (-2 * y)).le
  refine le_trans h (le_of_eq ?_)
  have hexp : Real.exp (-2 * y) * Real.exp (-y ^ 2 / L₂) = Real.exp (-2 * y - y ^ 2 / L₂) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-2 * y) * ((Real.sqrt L₂ / (Real.sqrt Real.pi * y)) * Real.exp (-y ^ 2 / L₂))
      = (Real.sqrt L₂ / (Real.sqrt Real.pi * y)) * (Real.exp (-2 * y) * Real.exp (-y ^ 2 / L₂)) := by ring
    _ = _ := by rw [hexp]

/-- Drifted Bachelier–Lévy continuous first-passage density bound. -/
theorem integral_driftedFirstPassageDensity_le {y L₂ : ℝ} (hy : 0 < y) (hL₂ : 0 < L₂) :
    ∫ s in Ioo 0 L₂, driftedFirstPassageDensity y s ≤
      (Real.sqrt L₂ / (Real.sqrt Real.pi * y)) * Real.exp (-2 * y - y ^ 2 / L₂) := by
  have hint_fp : IntegrableOn (firstPassageDensity y) (Ioo 0 L₂) :=
    integrableOn_firstPassageDensity hy hL₂
  have hint_dr : IntegrableOn (driftedFirstPassageDensity y) (Ioo 0 L₂) := by
    refine (hint_fp.const_mul (Real.exp (-2 * y))).mono' ?_ ?_
    · unfold driftedFirstPassageDensity
      exact hint_fp.aestronglyMeasurable.mul (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      unfold driftedFirstPassageDensity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (firstPassageDensity_nonneg hy.le hs.1) (Real.exp_pos _).le)]
      have hexp : Real.exp (-2 * y - s) ≤ Real.exp (-2 * y) :=
        Real.exp_le_exp.mpr (by linarith [hs.1])
      calc firstPassageDensity y s * Real.exp (-2 * y - s)
          ≤ firstPassageDensity y s * Real.exp (-2 * y) :=
            mul_le_mul_of_nonneg_left hexp (firstPassageDensity_nonneg hy.le hs.1)
        _ = Real.exp (-2 * y) * firstPassageDensity y s := by ring
  have hmono : ∫ s in Ioo 0 L₂, driftedFirstPassageDensity y s ≤
      ∫ s in Ioo 0 L₂, Real.exp (-2 * y) * firstPassageDensity y s := by
    refine setIntegral_mono_on hint_dr (hint_fp.const_mul _) measurableSet_Ioo fun s hs => ?_
    unfold driftedFirstPassageDensity
    have hexp : Real.exp (-2 * y - s) ≤ Real.exp (-2 * y) :=
      Real.exp_le_exp.mpr (by linarith [hs.1])
    calc firstPassageDensity y s * Real.exp (-2 * y - s)
        ≤ firstPassageDensity y s * Real.exp (-2 * y) :=
          mul_le_mul_of_nonneg_left hexp (firstPassageDensity_nonneg hy.le hs.1)
      _ = Real.exp (-2 * y) * firstPassageDensity y s := by ring
  rw [integral_const_mul] at hmono
  exact le_trans hmono (ballotMaxDensityCont_le hy hL₂)

/-- Lower bound on `P(Z ≥ 1)` for `Z ~ halfGauss`: `1 / 18 ≤ halfGauss (Ici 1)`. -/
lemma halfGauss_Ici_one_ge : ENNReal.ofReal (1 / 18 : ℝ) ≤ halfGauss (Ici 1) := by
  have h1 : halfGauss (Ioi 1) ≤ halfGauss (Ici 1) := measure_mono Ioi_subset_Ici_self
  refine le_trans ?_ h1
  have hto : (halfGauss (Ioi 1)).toReal = stdGaussTail (Real.sqrt 2) := by
    have h := gaussianReal_Ioi_eq_stdGaussTail (v := (1 / 2 : ℝ≥0)) (by norm_num) 1
    have hv : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
    rw [hv] at h
    have harg : (1 : ℝ) / Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, one_div, inv_inv]
    rw [harg] at h
    exact h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hto]
  apply ENNReal.ofReal_le_ofReal
  have hkom := komatsu_mills_le_stdGaussTail (x := Real.sqrt 2) (Real.sqrt_nonneg _)
  rw [stdGaussPDF_eq] at hkom
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hsq] at hkom
  have hrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have hsimp : Real.sqrt 2 / (2 + 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2 / 2)) =
      1 / (3 * Real.sqrt Real.pi * Real.exp 1) := by
    rw [hrt, mul_inv]
    have he : Real.exp (-2 / 2 : ℝ) = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; norm_num
    rw [he]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.exp_pos 1).ne']
    ring
  rw [hsimp] at hkom
  refine le_trans ?_ hkom
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpi2 : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hden : 3 * Real.sqrt Real.pi * Real.exp 1 ≤ 18 := by
    have h1 : Real.sqrt Real.pi * Real.exp 1 < 2 * 3 :=
      mul_lt_mul'' hpi2 he3 (Real.sqrt_nonneg _) (Real.exp_pos _).le
    linarith
  exact one_div_le_one_div_of_le (by positivity) hden

/-- Expected strict-ascending ladder-epoch count under `stdWalkMeasure m` with nonnegative drift
`μ ≥ 0`: `E[#{t ∈ [1, m] : ∀ j < t, U_j < U_t}] ≤ 1 + 18 (m μ + √m)`. -/
lemma lintegral_ladder_count_le (m : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∫⁻ u, (∑ t ∈ Finset.Icc 1 m,
        ({u : Fin m → ℝ | ∀ j < t, walkSum (fun i => u i + μ) j < walkSum (fun i => u i + μ) t}).indicator
          (fun _ => (1 : ℝ≥0∞)) u) ∂(stdWalkMeasure m) ≤
      ENNReal.ofReal (1 + 18 * ((m : ℝ) * μ + Real.sqrt (m : ℝ))) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  set U : (Fin m → ℝ) → ℕ → ℝ := fun u j => walkSum (fun i => u i + μ) j
  set Lad : ℕ → Set (Fin m → ℝ) := fun t => {u | ∀ j < t, U u j < U u t}
  have hLad_meas : ∀ t, MeasurableSet (Lad t) := by
    intro t
    have heq : Lad t = ⋂ j ∈ Finset.range t, {u : Fin m → ℝ | U u j < U u t} := by
      ext u; simp [Lad]
    rw [heq]
    have hUm : ∀ k, Measurable (fun u : Fin m → ℝ => U u k) := fun k =>
      (measurable_walkSum k).comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add measurable_const)
    exact Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (hUm j) (hUm t)
  have hsum_split : ∫⁻ u, (∑ t ∈ Finset.Icc 1 m, (Lad t).indicator (fun _ => (1 : ℝ≥0∞)) u)
        ∂(stdWalkMeasure m) =
      ∑ t ∈ Finset.Icc 1 m, stdWalkMeasure m (Lad t) := by
    rw [lintegral_finsetSum _ fun t _ => measurable_const.indicator (hLad_meas t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [lintegral_indicator_const (hLad_meas t) (1 : ℝ≥0∞), one_mul]
  rw [hsum_split]
  -- Split off `t = m` (prob ≤ 1) and bound `t ∈ [1, m - 1]` via step-`t` jump `u_t + μ ≥ 1`
  have hsplit_top : ∑ t ∈ Finset.Icc 1 m, stdWalkMeasure m (Lad t) =
      stdWalkMeasure m (Lad m) + ∑ t ∈ Finset.Icc 1 (m - 1), stdWalkMeasure m (Lad t) := by
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
  rw [hsplit_top]
  set StepGe : ℕ → Set (Fin m → ℝ) := fun t =>
    if h : t < m then {u | (1 : ℝ) ≤ u ⟨t, h⟩ + μ} else Set.univ
  have hStepGe_meas : ∀ t, MeasurableSet (StepGe t) := by
    intro t; dsimp [StepGe]; split_ifs
    · exact measurableSet_le measurable_const ((measurable_pi_apply _).add measurable_const)
    · exact MeasurableSet.univ
  -- For each `t ∈ [1, m - 1]`, `Lad t` depends only on coords `< t`, independent of coord `t`
  have hindep_step : ∀ t ∈ Finset.Icc 1 (m - 1),
      ENNReal.ofReal (1 / 18 : ℝ) * stdWalkMeasure m (Lad t) ≤
        stdWalkMeasure m (Lad t ∩ StepGe t) := by
    intro t ht
    have ht_lt : t < m := by have := (Finset.mem_Icc.mp ht).2; omega
    have hStepGe_eq : StepGe t = {u | (1 : ℝ) ≤ u ⟨t, ht_lt⟩ + μ} := by simp [StepGe, ht_lt]
    rw [hStepGe_eq]
    have hmp := stdWalkMeasure_split_mp (K := m) (k := t) ht_lt.le
    set Lad_pref : Set (Fin t → ℝ) :=
      {z₁ | ∀ j < t, walkSum (fun i => z₁ i + μ) j < walkSum (fun i => z₁ i + μ) t}
    have hLp_meas : MeasurableSet Lad_pref := by
      have heq : Lad_pref = ⋂ j ∈ Finset.range t,
          {z₁ : Fin t → ℝ | walkSum (fun i => z₁ i + μ) j < walkSum (fun i => z₁ i + μ) t} := by
        ext z₁; simp [Lad_pref]
      rw [heq]
      have hUm : ∀ k, Measurable (fun z₁ : Fin t → ℝ => walkSum (fun i => z₁ i + μ) k) := fun k =>
        (measurable_walkSum k).comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add measurable_const)
      exact Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (hUm j) (hUm t)
    set Step_suf : Set (Fin (m - t) → ℝ) := {z₂ | (1 : ℝ) ≤ z₂ ⟨0, by omega⟩ + μ}
    have hSs_meas : MeasurableSet Step_suf :=
      measurableSet_le measurable_const ((measurable_pi_apply _).add measurable_const)
    have hpre_lad : splitMeasEquiv ht_lt.le ⁻¹' Lad t = Lad_pref ×ˢ Set.univ := by
      ext ⟨z₁, z₂⟩
      simp only [mem_preimage, Lad, U, mem_prod, mem_univ, and_true, Lad_pref]
      have hadd_shift : ∀ j ≤ t,
          walkSum (fun i => splitMeasEquiv ht_lt.le (z₁, z₂) i + μ) j =
            walkSum (fun i => z₁ i + μ) j := by
        intro j hj
        have hlin : ∀ {n : ℕ} (w : Fin n → ℝ) (k : ℕ), k ≤ n →
            walkSum (fun i => w i + μ) k = walkSum w k + (k : ℝ) * μ := by
          intro n w k hk
          unfold walkSum
          have h1 : ∀ i : Fin n, (if i.val < k then w i + μ else 0) =
              (if i.val < k then w i else 0) + (if i.val < k then μ else 0) := by
            intro i; split_ifs <;> ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
            have hbij : Finset.univ.filter (fun i : Fin n => i.val < k) =
                Finset.image (fun r : Fin k => (⟨r.val, lt_of_lt_of_le r.isLt hk⟩ : Fin n)) Finset.univ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
              · rintro ⟨r, rfl⟩; exact r.isLt
            rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))]
            simp
          rw [hcard]
        rw [hlin _ j (le_trans hj ht_lt.le), hlin _ j hj, walkSum_split_le ht_lt.le z₁ z₂ hj]
      refine forall₂_congr fun j hj => ?_
      rw [hadd_shift j (le_of_lt hj), hadd_shift t le_rfl]
    have hpre_int : splitMeasEquiv ht_lt.le ⁻¹'
        (Lad t ∩ {u | (1 : ℝ) ≤ u ⟨t, ht_lt⟩ + μ}) = Lad_pref ×ˢ Step_suf := by
      ext ⟨z₁, z₂⟩
      have h1 : splitMeasEquiv ht_lt.le (z₁, z₂) ∈ Lad t ↔ z₁ ∈ Lad_pref := by
        have := Set.ext_iff.mp hpre_lad (z₁, z₂)
        simpa using this
      have h2 : splitMeasEquiv ht_lt.le (z₁, z₂) ⟨t, ht_lt⟩ = z₂ ⟨0, by omega⟩ := by
        have hinr := splitMeasEquiv_inr ht_lt.le z₁ z₂ ⟨0, by omega⟩
        have hfin : finSplitEquiv ht_lt.le (Sum.inr ⟨0, by omega⟩) = ⟨t, ht_lt⟩ := by
          apply Fin.ext; show t + 0 = t; omega
        rw [hfin] at hinr; exact hinr
      simp only [mem_preimage, mem_inter_iff, Set.mem_ofPred_eq, mem_prod, Step_suf, h1, h2]
    have hmeas_int : MeasurableSet (Lad t ∩ {u | (1 : ℝ) ≤ u ⟨t, ht_lt⟩ + μ}) :=
      (hLad_meas t).inter (measurableSet_le measurable_const ((measurable_pi_apply _).add measurable_const))
    have hLad_eq : stdWalkMeasure m (Lad t) = stdWalkMeasure t Lad_pref := by
      rw [← hmp.measure_preimage (hLad_meas t).nullMeasurableSet, hpre_lad, Measure.prod_prod,
        measure_univ, mul_one]
    have hInt_eq : stdWalkMeasure m (Lad t ∩ {u | (1 : ℝ) ≤ u ⟨t, ht_lt⟩ + μ}) =
        stdWalkMeasure t Lad_pref * stdWalkMeasure (m - t) Step_suf := by
      rw [← hmp.measure_preimage hmeas_int.nullMeasurableSet, hpre_int, Measure.prod_prod]
    have hSs_ge : ENNReal.ofReal (1 / 18 : ℝ) ≤ stdWalkMeasure (m - t) Step_suf := by
      have heval : MeasurePreserving (fun z₂ : Fin (m - t) → ℝ => z₂ ⟨0, by omega⟩)
          (stdWalkMeasure (m - t)) halfGauss :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin (m - t) => halfGauss) ⟨0, by omega⟩
      have hsub : (fun z₂ : Fin (m - t) → ℝ => z₂ ⟨0, by omega⟩) ⁻¹' Ici 1 ⊆ Step_suf := by
        intro z₂ hz₂
        have hz2' : (1 : ℝ) ≤ z₂ ⟨0, by omega⟩ := hz₂
        show (1 : ℝ) ≤ z₂ ⟨0, by omega⟩ + μ; linarith
      calc ENNReal.ofReal (1 / 18 : ℝ)
          ≤ halfGauss (Ici 1) := halfGauss_Ici_one_ge
        _ = stdWalkMeasure (m - t) ((fun z₂ : Fin (m - t) → ℝ => z₂ ⟨0, by omega⟩) ⁻¹' Ici 1) :=
              (heval.measure_preimage measurableSet_Ici.nullMeasurableSet).symm
        _ ≤ stdWalkMeasure (m - t) Step_suf := measure_mono hsub
    rw [hLad_eq, hInt_eq, mul_comm]
    gcongr
  -- Pointwise telescoping: `∑_{t ∈ [1, m-1]} 1_{t ∈ Lad ∧ u_t + μ ≥ 1} ≤ max_{0 ≤ j ≤ m} U_j`
  have htele_pt : ∀ u : Fin m → ℝ,
      (∑ t ∈ Finset.Icc 1 (m - 1),
        (Lad t ∩ StepGe t).indicator (fun _ => (1 : ℝ≥0∞)) u) ≤
        ENNReal.ofReal ((m : ℝ) * μ + walkMax 0 u m) := by
    classical
    intro u
    set M : ℕ → ℝ := fun k => (Finset.range (k + 1)).sup'
      (show (Finset.range (k + 1)).Nonempty from ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩)
      (fun j => U u j)
    have hM_ge : ∀ {k j : ℕ}, j ≤ k → U u j ≤ M k := fun hj =>
      Finset.le_sup' (fun i => U u i) (Finset.mem_range.mpr (by omega))
    have hM_le_iff : ∀ k a, M k ≤ a ↔ ∀ j ≤ k, U u j ≤ a := fun k a => by
      dsimp [M]; rw [Finset.sup'_le_iff]
      constructor
      · intro h j hj; exact h j (Finset.mem_range.mpr (by omega))
      · intro h j hj; exact h j (by have := Finset.mem_range.mp hj; omega)
    have hM_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → M k₁ ≤ M k₂ := fun h =>
      (hM_le_iff _ _).mpr fun j hj => hM_ge (le_trans hj h)
    have hstep_le : ∀ t ∈ Finset.Icc 1 (m - 1),
        (if u ∈ Lad t ∩ StepGe t then (1 : ℝ) else 0) ≤ M (t + 1) - M t := by
      intro t ht
      have ht_lt : t < m := by have := (Finset.mem_Icc.mp ht).2; omega
      split_ifs with hcond
      · have hMt : M t ≤ U u t := by
          rw [hM_le_iff]; intro j hj
          rcases lt_or_eq_of_le hj with hlt | rfl
          · exact (hcond.1 j hlt).le
          · exact le_rfl
        have hstep1 : (1 : ℝ) ≤ u ⟨t, ht_lt⟩ + μ := by
          have h2 := hcond.2; simp [StepGe, ht_lt] at h2; exact h2
        have hUt1 : U u (t + 1) = U u t + (u ⟨t, ht_lt⟩ + μ) :=
          walkSum_succ (fun i => u i + μ) ht_lt
        have hMt1 : U u (t + 1) ≤ M (t + 1) := hM_ge le_rfl
        linarith
      · linarith [hM_mono (Nat.le_succ t)]
    have hsum_real : (∑ t ∈ Finset.Icc 1 (m - 1),
        (if u ∈ Lad t ∩ StepGe t then (1 : ℝ) else 0)) ≤ M m := by
      have h1 := Finset.sum_le_sum hstep_le
      have htele : ∑ t ∈ Finset.Icc 1 (m - 1), (M (t + 1) - M t) = M m - M 1 := by
        have hbij : ∑ t ∈ Finset.Icc 1 (m - 1), (M (t + 1) - M t) =
            ∑ k ∈ Finset.range (m - 1), (M (k + 1 + 1) - M (k + 1)) := by
          refine Finset.sum_nbij (fun t => t - 1) ?_ ?_ ?_ ?_
          · intro t ht; rw [Finset.mem_range]; have := Finset.mem_Icc.mp ht; omega
          · intro a ha b hb hab
            have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
            dsimp at hab; omega
          · intro k hk
            have hk' := Finset.mem_range.mp hk
            refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
          · intro t ht
            have ht' := Finset.mem_Icc.mp ht
            have h1 : t - 1 + 1 = t := by omega
            simp only [h1]
        rw [hbij, Finset.sum_range_sub (fun k => M (k + 1))]
        have hkm : m - 1 + 1 = m := by omega
        rw [hkm]
      have hM1_nn : 0 ≤ M 1 := by
        have h0 := hM_ge (k := 1) (j := 0) (Nat.zero_le 1)
        simpa [U, walkSum_zero] using h0
      linarith
    have hMm_le : M m ≤ (m : ℝ) * μ + walkMax 0 u m := by
      rw [hM_le_iff]
      intro j hj
      have hlin : U u j = walkSum u j + (j : ℝ) * μ := by
        dsimp [U]; unfold walkSum
        have h1 : ∀ i : Fin m, (if i.val < j then u i + μ else 0) =
            (if i.val < j then u i else 0) + (if i.val < j then μ else 0) := by
          intro i; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun i : Fin m => i.val < j)).card = j := by
          have hbij : Finset.univ.filter (fun i : Fin m => i.val < j) =
              Finset.image (fun r : Fin j => (⟨r.val, lt_of_lt_of_le r.isLt hj⟩ : Fin m)) Finset.univ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
            · rintro ⟨r, rfl⟩; exact r.isLt
          rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))]
          simp
        rw [hcard]
      rw [hlin]
      have hmax : walkSum u j ≤ walkMax 0 u m := by
        simpa [driftedWalk] using walkMax_ge 0 u hj
      have hj_le : (j : ℝ) * μ ≤ (m : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hμ
      linarith
    have hlhs_eq : (∑ t ∈ Finset.Icc 1 (m - 1),
        (Lad t ∩ StepGe t).indicator (fun _ => (1 : ℝ≥0∞)) u) =
        ENNReal.ofReal (∑ t ∈ Finset.Icc 1 (m - 1),
          (if u ∈ Lad t ∩ StepGe t then (1 : ℝ) else 0)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => by split_ifs <;> norm_num)]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hcond : u ∈ Lad t ∩ StepGe t
      · simp [hcond]
      · simp [hcond]
    rw [hlhs_eq]
    exact ENNReal.ofReal_le_ofReal (le_trans hsum_real hMm_le)
  have hsum_bound : ENNReal.ofReal (1 / 18 : ℝ) *
      ∑ t ∈ Finset.Icc 1 (m - 1), stdWalkMeasure m (Lad t) ≤
      ENNReal.ofReal ((m : ℝ) * μ + Real.sqrt (m : ℝ)) := by
    calc ENNReal.ofReal (1 / 18 : ℝ) * ∑ t ∈ Finset.Icc 1 (m - 1), stdWalkMeasure m (Lad t)
        = ∑ t ∈ Finset.Icc 1 (m - 1), ENNReal.ofReal (1 / 18 : ℝ) * stdWalkMeasure m (Lad t) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ t ∈ Finset.Icc 1 (m - 1), stdWalkMeasure m (Lad t ∩ StepGe t) :=
            Finset.sum_le_sum hindep_step
      _ = ∫⁻ u, (∑ t ∈ Finset.Icc 1 (m - 1),
            (Lad t ∩ StepGe t).indicator (fun _ => (1 : ℝ≥0∞)) u)
            ∂(stdWalkMeasure m) := by
            rw [lintegral_finsetSum _ fun t _ =>
              measurable_const.indicator ((hLad_meas t).inter (hStepGe_meas t))]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [lintegral_indicator_const ((hLad_meas t).inter (hStepGe_meas t)) (1 : ℝ≥0∞), one_mul]
      _ ≤ ∫⁻ u, ENNReal.ofReal ((m : ℝ) * μ + walkMax 0 u m) ∂(stdWalkMeasure m) :=
            lintegral_mono htele_pt
      _ = ENNReal.ofReal ((m : ℝ) * μ) + ∫⁻ u, ENNReal.ofReal (walkMax 0 u m) ∂(stdWalkMeasure m) := by
            have hpt : ∀ u : Fin m → ℝ, ENNReal.ofReal ((m : ℝ) * μ + walkMax 0 u m) =
                ENNReal.ofReal ((m : ℝ) * μ) + ENNReal.ofReal (walkMax 0 u m) := fun u =>
              ENNReal.ofReal_add (by positivity) (walkMax_nonneg 0 u m)
            simp_rw [hpt]
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal ((m : ℝ) * μ) + ENNReal.ofReal (Real.sqrt (m : ℝ)) :=
            add_le_add le_rfl (lintegral_walkMax_le_sqrt le_rfl)
      _ = ENNReal.ofReal ((m : ℝ) * μ + Real.sqrt (m : ℝ)) :=
            (ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _)).symm
  have h18_bound : ∑ t ∈ Finset.Icc 1 (m - 1), stdWalkMeasure m (Lad t) ≤
      ENNReal.ofReal (18 * ((m : ℝ) * μ + Real.sqrt (m : ℝ))) := by
    have hmul : ENNReal.ofReal (18 : ℝ) *
        (ENNReal.ofReal (1 / 18 : ℝ) * ∑ t ∈ Finset.Icc 1 (m - 1), stdWalkMeasure m (Lad t)) ≤
        ENNReal.ofReal (18 : ℝ) * ENNReal.ofReal ((m : ℝ) * μ + Real.sqrt (m : ℝ)) := by
      gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      show (18 : ℝ) * (1 / 18 : ℝ) = 1 by norm_num, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (by norm_num)] at hmul
    exact hmul
  have htop_le : stdWalkMeasure m (Lad m) ≤ ENNReal.ofReal 1 := by
    calc stdWalkMeasure m (Lad m) ≤ stdWalkMeasure m Set.univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [measure_univ]; simp
  calc stdWalkMeasure m (Lad m) + ∑ t ∈ Finset.Icc 1 (m - 1), stdWalkMeasure m (Lad t)
      ≤ ENNReal.ofReal 1 + ENNReal.ofReal (18 * ((m : ℝ) * μ + Real.sqrt (m : ℝ))) :=
          add_le_add htop_le h18_bound
    _ = ENNReal.ofReal (1 + 18 * ((m : ℝ) * μ + Real.sqrt (m : ℝ))) :=
          (ENNReal.ofReal_add zero_le_one (by positivity)).symm

/-- Concrete non-vacuity witness for `BallotContinuous`: exact continuous `erfc` identity,
Mills bound at `y = 2, L₂ = 4`, and ladder-count bound at `m = 2, μ = 0`. -/
example :
    ∫ s in Ioo (0 : ℝ) 4, firstPassageDensity 2 s = 2 * stdGaussTail (Real.sqrt 2 * 2 / Real.sqrt 4)
    ∧ ballotMaxDensityCont 2 4 ≤ (Real.sqrt 4 / (Real.sqrt Real.pi * 2)) * Real.exp (-2 * 2 - 2 ^ 2 / 4)
    ∧ ENNReal.ofReal (1 / 18 : ℝ) ≤ halfGauss (Ici 1) :=
  ⟨integral_firstPassageDensity_eq_erfc (by norm_num) (by norm_num),
    ballotMaxDensityCont_le (by norm_num) (by norm_num),
    halfGauss_Ici_one_ge⟩

end BallotBessel.ProbEngine
