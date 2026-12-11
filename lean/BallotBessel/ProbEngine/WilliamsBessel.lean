/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.BallotContinuous

set_option autoImplicit false

/-!
# Pre-Maximum Williams 3D Bessel Decomposition (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) formalization of the continuous-time Williams 3D Bessel engine
for `785` Thm. 2B (`R_3(t) = (1 / √2) ‖B^{(3)}(t)‖₂`, `Var = t / 2` per coordinate):

1. Exact 3D Bessel radial density `bessel3Density t r = (4 r² / (√π t^{3/2})) exp(-r² / t)`
   with unit total mass `integral_bessel3Density_eq_one` (`∫_0^∞ q_t(r) dr = 1`);
2. Exact time-integrated Green density from `0`: `integral_bessel3Density_time_eq`
   (`∫_0^∞ q_t(r) dt = 4 r = bessel3Green0 r`);
3. Exact Green kernel `bessel3Green r₁ r₂ = 4 r₂² / max r₁ r₂ ≤ 4 r₂` (`bessel3Green_le`);
4. Exact first moment `williams_bessel_first_moment`:
   `∫_0^∞ e^{-r} bessel3Green0 r dr = ∫_0^∞ 4 r e^{-r} dr = 4`;
5. Exact second moment `williams_bessel_second_moment_exact` (`= 24`) and bound
   `williams_bessel_second_moment_le_32` (`≤ 32`).
-/

namespace BallotBessel.ProbEngine

open MeasureTheory Set Filter
open scoped Real Topology
open MultiscaleBulk.Obstructions

/-- Radial probability density of the scaled 3D Bessel process `R_3(t) = ‖B^{(3)}(t)‖₂ / √2`
at radius `r > 0` and time `t > 0`: `q_t(r) = (4 r² / (√π t^{3/2})) exp(-r² / t)`. -/
noncomputable def bessel3Density (t r : ℝ) : ℝ :=
  (4 * r ^ 2 / (Real.sqrt Real.pi * t ^ (3 / 2 : ℝ))) * Real.exp (-r ^ 2 / t)

/-- Green occupation density of `R_3` starting from `0`: `G_{R_3}(0, r) = 4 r`. -/
def bessel3Green0 (r : ℝ) : ℝ := 4 * r

/-- Exact Green function of `R_3`: `G_{R_3}(r₁, r₂) = 4 r₂² / max r₁ r₂`. -/
noncomputable def bessel3Green (r₁ r₂ : ℝ) : ℝ :=
  4 * r₂ ^ 2 / max r₁ r₂

lemma bessel3Density_nonneg {t r : ℝ} (ht : 0 < t) : 0 ≤ bessel3Density t r := by
  unfold bessel3Density; positivity

lemma bessel3Green_le {r₁ r₂ : ℝ} (_hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    bessel3Green r₁ r₂ ≤ 4 * r₂ := by
  unfold bessel3Green
  rw [div_le_iff₀ (lt_of_lt_of_le hr₂ (le_max_right r₁ r₂))]
  have hle : r₂ ≤ max r₁ r₂ := le_max_right r₁ r₂
  nlinarith

/-- Exact Gamma(2) / Gamma(3) exponential integrals on `(0, ∞)`. -/
lemma integral_exp_neg_Ioi (a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-a * r) = a⁻¹ := by
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -a⁻¹ * Real.exp (-a * x))
      (Real.exp (-a * r)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) r := by
      simpa using (hasDerivAt_id r).const_mul (-a)
    convert h1.exp.const_mul (-a⁻¹) using 1
    field_simp [ha.ne']
  have htend : Tendsto (fun x : ℝ => -a⁻¹ * Real.exp (-a * x)) atTop (𝓝 0) := by
    have harg : Tendsto (fun x : ℝ => -a * x) atTop atBot := by
      refine (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)).congr fun x => ?_
      simp
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (-a⁻¹)
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-a * r)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hftc

lemma integral_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r * Real.exp (-a * r) = (a ^ 2)⁻¹ := by
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(a⁻¹ * x + (a ^ 2)⁻¹) * Real.exp (-a * x))
        (r * Real.exp (-a * r)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -(a⁻¹ * x + (a ^ 2)⁻¹)) (-a⁻¹) r := by
      have hlin : HasDerivAt (fun x : ℝ => a⁻¹ * x) a⁻¹ r := by
        simpa using (hasDerivAt_id r).const_mul a⁻¹
      exact (hlin.add_const (a ^ 2)⁻¹).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (-a * Real.exp (-a * r)) r := by
      have ha' : HasDerivAt (fun x : ℝ => -a * x) (-a) r := by
        simpa using (hasDerivAt_id r).const_mul (-a)
      convert ha'.exp using 1; ring
    convert h1.mul h2 using 1
    field_simp [ha.ne']
    ring
  have htend : Tendsto (fun x : ℝ => -(a⁻¹ * x + (a ^ 2)⁻¹) * Real.exp (-a * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-a * x)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ => a⁻¹ * ((a * x) ^ 1 * Real.exp (-(a * x)))) atTop (𝓝 0) := by
        have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop ha)).const_mul a⁻¹
        simpa using this
      refine h2.congr fun x => ?_
      simp only [pow_one]
      have harg : -(a * x) = -a * x := by ring
      rw [harg]; field_simp [ha.ne']
    have h2 : Tendsto (fun x : ℝ => Real.exp (-a * x)) atTop (𝓝 0) := by
      have harg : Tendsto (fun x : ℝ => -a * x) atTop atBot := by
        refine (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)).congr fun x => ?_
        simp
      exact Real.tendsto_exp_atBot.comp harg
    have hcomb : Tendsto (fun x : ℝ => -a⁻¹ * (x * Real.exp (-a * x)) - (a ^ 2)⁻¹ * Real.exp (-a * x))
        atTop (𝓝 0) := by
      simpa using (h1.const_mul (-a⁻¹)).sub (h2.const_mul (a ^ 2)⁻¹)
    refine hcomb.congr fun x => ?_; ring
  have hint : IntegrableOn (fun r : ℝ => r * Real.exp (-a * r)) (Ioi 0) := by
    have hdom : IntegrableOn (fun r : ℝ => (2 / a) * Real.exp (-(a / 2) * r)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (2 / a)
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp : (a / 2) * r ≤ Real.exp ((a / 2) * r) := by
      linarith [Real.add_one_le_exp ((a / 2) * r)]
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-a * r)).le
    have hcomb : Real.exp ((a / 2) * r) * Real.exp (-a * r) = Real.exp (-(a / 2) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hcomb] at hmul
    have hr_le : r * Real.exp (-a * r) ≤ (2 / a) * Real.exp (-(a / 2) * r) := by
      have h1 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 2 / a by positivity)
      have h2 : (2 / a) * ((a / 2) * r * Real.exp (-a * r)) = r * Real.exp (-a * r) := by
        field_simp [ha.ne']
      linarith
    exact hr_le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hftc

/-- **Unit Normalization of 3D Bessel Density (`integral_bessel3Density_eq_one`):**
For every `t > 0`, `∫_{r > 0} bessel3Density t r dr = 1`. -/
theorem integral_bessel3Density_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ r in Ioi (0 : ℝ), bessel3Density t r = 1 := by
  have hgauss : ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / t) = Real.sqrt (Real.pi * t) / 2 := by
    have hfull := integral_gaussian (1 / t)
    have heven : ∫ r : ℝ, Real.exp (-(1 / t) * r ^ 2) = 2 * ∫ r in Ioi (0 : ℝ), Real.exp (-(1 / t) * r ^ 2) := by
      have hcompl : (Iic (0 : ℝ))ᶜ = Ioi 0 := Set.compl_Iic
      have hint := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / t by positivity)
      rw [← integral_add_compl measurableSet_Iic hint, hcompl]
      have hneg : ∫ r in Iic (0 : ℝ), Real.exp (-(1 / t) * r ^ 2) =
          ∫ r in Ioi (0 : ℝ), Real.exp (-(1 / t) * r ^ 2) := by
        rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioi]
        have h1 := integral_neg_eq_self (fun r : ℝ => (Iic (0 : ℝ)).indicator (fun x => Real.exp (-(1 / t) * x ^ 2)) r) volume
        rw [← h1]
        have h2 : ∫ r, (Ici (0 : ℝ)).indicator (fun x => Real.exp (-(1 / t) * x ^ 2)) r =
            ∫ r, (Ioi (0 : ℝ)).indicator (fun x => Real.exp (-(1 / t) * x ^ 2)) r := by
          rw [integral_indicator measurableSet_Ici, integral_indicator measurableSet_Ioi]
          exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
        rw [← h2]
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        by_cases hr : 0 ≤ r
        · have h1' : -r ∈ Iic (0 : ℝ) := by simp only [mem_Iic]; linarith
          simp [Set.indicator_of_mem h1', Set.indicator_of_mem (mem_Ici.mpr hr)]
        · have h1' : -r ∉ Iic (0 : ℝ) := by simp only [mem_Iic]; linarith
          simp [Set.indicator_of_notMem h1', Set.indicator_of_notMem (show r ∉ Ici (0 : ℝ) from hr)]
      linarith
    have heq_f : ∀ r : ℝ, Real.exp (-(1 / t) * r ^ 2) = Real.exp (-r ^ 2 / t) := fun r => by congr 1; ring
    simp_rw [heq_f] at hfull heven
    rw [one_div, div_inv_eq_mul] at hfull
    linarith
  -- Integration by parts: `d/dr [-(t/2) r exp(-r²/t)] = (r² - t/2) exp(-r²/t)`
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(t / 2) * x * Real.exp (-x ^ 2 / t))
        ((r ^ 2 - t / 2) * Real.exp (-r ^ 2 / t)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -(t / 2) * x) (-(t / 2)) r := by
      simpa using (hasDerivAt_id r).const_mul (-(t / 2))
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / t))
        (Real.exp (-r ^ 2 / t) * (-2 * r / t)) r := by
      have hsq : HasDerivAt (fun x : ℝ => -x ^ 2 / t) (-2 * r / t) r := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
        convert hp.neg.div_const t using 1; ring
      exact hsq.exp
    convert h1.mul h2 using 1
    field_simp [ht.ne']
    ring
  have htend : Tendsto (fun x : ℝ => -(t / 2) * x * Real.exp (-x ^ 2 / t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x ^ 2 / t)) atTop (𝓝 0) := by
      have hdom_lim : Tendsto (fun x : ℝ => x * Real.exp (-x / t)) atTop (𝓝 0) := by
        have h2 : Tendsto (fun x : ℝ => t * ((x / t) ^ 1 * Real.exp (-(x / t)))) atTop (𝓝 0) := by
          have hdom := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (tendsto_id.atTop_div_const ht)).const_mul t
          simpa using hdom
        refine h2.congr fun x => ?_
        simp only [pow_one]
        have : -(x / t) = -x / t := by ring
        rw [this]; field_simp [ht.ne']
      refine squeeze_zero_norm' ?_ hdom_lim
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith), abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply Real.exp_le_exp.mpr
      have hsq : x ≤ x ^ 2 := by nlinarith
      rw [neg_div, neg_div, neg_le_neg_iff]; gcongr
    simpa [mul_assoc] using h1.const_mul (-(t / 2))
  have hint_sq : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-r ^ 2 / t)) (Ioi 0) := by
    have h1 := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / t by positivity)
      (show (-1 : ℝ) < 2 by norm_num)
    refine h1.integrableOn.congr_fun (fun r _ => ?_) measurableSet_Ioi
    dsimp only
    rw [show (r : ℝ) ^ (2 : ℝ) = r ^ (2 : ℕ) by exact Real.rpow_two r]
    congr 1; congr 1; ring
  have hint_0 : IntegrableOn (fun r : ℝ => (t / 2) * Real.exp (-r ^ 2 / t)) (Ioi 0) := by
    have h1 := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / t by positivity)).const_mul (t / 2)
    refine h1.integrableOn.congr_fun (fun r _ => ?_) measurableSet_Ioi
    dsimp only
    congr 1; congr 1; ring
  have hsub_eq : (fun r : ℝ => (r ^ 2 - t / 2) * Real.exp (-r ^ 2 / t)) =
      fun r => r ^ 2 * Real.exp (-r ^ 2 / t) - (t / 2) * Real.exp (-r ^ 2 / t) := by ext r; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (by rw [hsub_eq]; exact hint_sq.sub hint_0) htend
  rw [hsub_eq, integral_sub hint_sq hint_0, integral_const_mul, hgauss] at hftc
  have hsq_val : ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-r ^ 2 / t) =
      Real.sqrt Real.pi * t ^ (3 / 2 : ℝ) / 4 := by
    have h1 : ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-r ^ 2 / t) = (t / 2) * (Real.sqrt (Real.pi * t) / 2) := by
      simp only [mul_zero, zero_mul, sub_zero] at hftc; linarith
    rw [h1, Real.sqrt_mul Real.pi_pos.le]
    have ht32 : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
    rw [ht32]; ring
  have hrew : bessel3Density t = fun r =>
      (4 / (Real.sqrt Real.pi * t ^ (3 / 2 : ℝ))) * (r ^ 2 * Real.exp (-r ^ 2 / t)) := by
    ext r; unfold bessel3Density; ring
  rw [hrew, integral_const_mul, hsq_val]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.rpow_pos_of_pos ht _).ne']

/-- Exact improper first-passage integral `∫_{t > 0} firstPassageDensity r t dt = 1` for `r > 0`. -/
lemma integral_firstPassageDensity_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), firstPassageDensity r t = 1 := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ => 2 * stdGaussTail (Real.sqrt 2 * r / Real.sqrt s))
        (firstPassageDensity r t) t :=
    fun t ht => hasDerivAt_two_stdGaussTail_sqrt hr ht
  have htend0 : Tendsto (fun s : ℝ => 2 * stdGaussTail (Real.sqrt 2 * r / Real.sqrt s))
      (𝓝[>] 0) (𝓝 0) := by
    have hrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa [Real.sqrt_zero] using h)
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact Real.sqrt_pos.mpr ht)
    have harg_top : Tendsto (fun s : ℝ => Real.sqrt 2 * r / Real.sqrt s) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hrt0).const_mul_atTop
        (show 0 < Real.sqrt 2 * r by positivity)
    simpa using (tendsto_stdGaussTail_atTop.comp harg_top).const_mul 2
  have htail0 : stdGaussTail 0 = 1 / 2 := by
    have h1 := stdGaussCDF_add_tail 0
    have h2 := stdGaussTail_neg 0
    simp only [neg_zero] at h2
    linarith
  have htend_top : Tendsto (fun s : ℝ => 2 * stdGaussTail (Real.sqrt 2 * r / Real.sqrt s))
      atTop (𝓝 1) := by
    have hrt_top : Tendsto Real.sqrt atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨max 0 b ^ 2, fun x hx =>
        le_trans (le_max_right 0 b) (Real.le_sqrt_of_sq_le hx)⟩
    have harg0 : Tendsto (fun s : ℝ => Real.sqrt 2 * r / Real.sqrt s) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hrt_top).const_mul (Real.sqrt 2 * r)
    have h2 := ((continuous_stdGaussTail.continuousAt.tendsto).comp harg0).const_mul 2
    rw [htail0] at h2
    simpa using h2
  -- Use `integral_Ioi_of_hasDerivAt_of_nonneg` via `Ioo 0 N` limit as `N → ∞`
  have hlint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (firstPassageDensity r t) = 1 := by
    have hmono : Monotone (fun n : ℕ => (Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ)).indicator
        (fun t => ENNReal.ofReal (firstPassageDensity r t))) := by
      intro a b hab t
      dsimp only
      by_cases ht : t ∈ Ioo (0 : ℝ) ((a + 1 : ℕ) : ℝ)
      · have ht' : t ∈ Ioo (0 : ℝ) ((b + 1 : ℕ) : ℝ) :=
          ⟨ht.1, lt_of_lt_of_le ht.2 (by exact_mod_cast Nat.add_le_add_right hab 1)⟩
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
      · rw [Set.indicator_of_notMem ht]; exact bot_le
    have hsup : ∀ t : ℝ, (⨆ n : ℕ, (Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ)).indicator
        (fun s => ENNReal.ofReal (firstPassageDensity r s)) t) =
        (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal (firstPassageDensity r s)) t := by
      intro t
      by_cases ht : 0 < t
      · rw [Set.indicator_of_mem (mem_Ioi.mpr ht)]
        apply le_antisymm
        · refine iSup_le fun n => ?_
          by_cases htn : t < ((n + 1 : ℕ) : ℝ)
          · have hmem : t ∈ Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ) := ⟨ht, htn⟩
            rw [Set.indicator_of_mem hmem]
          · have hnot : t ∉ Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ) := fun h => htn h.2
            rw [Set.indicator_of_notMem hnot]; exact bot_le
        · rcases exists_nat_gt t with ⟨n, hn⟩
          refine le_iSup_of_le n ?_
          have hmem : t ∈ Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ) :=
            ⟨ht, lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)⟩
          rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
        refine le_antisymm (iSup_le fun n => ?_) bot_le
        have hnot : t ∉ Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ) := fun h => ht h.1
        rw [Set.indicator_of_notMem hnot]
    have hmeas : ∀ n : ℕ, Measurable ((Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ)).indicator
        (fun s => ENNReal.ofReal (firstPassageDensity r s))) := fun n =>
      (ENNReal.measurable_ofReal.comp (by unfold firstPassageDensity; fun_prop)).indicator measurableSet_Ioo
    have hmct := lintegral_iSup (μ := volume) hmeas hmono
    simp_rw [hsup] at hmct
    rw [lintegral_indicator measurableSet_Ioi] at hmct
    rw [hmct]
    have heach : ∀ n : ℕ, ∫⁻ t, (Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ)).indicator
        (fun s => ENNReal.ofReal (firstPassageDensity r s)) t =
        ENNReal.ofReal (2 * stdGaussTail (Real.sqrt 2 * r / Real.sqrt ((n + 1 : ℕ) : ℝ))) := by
      intro n
      rw [lintegral_indicator measurableSet_Ioo]
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hint_n : IntegrableOn (firstPassageDensity r) (Ioo 0 ((n + 1 : ℕ) : ℝ)) :=
        integrableOn_firstPassageDensity hr hn_pos
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => firstPassageDensity_nonneg hr.le hs.1),
        integral_firstPassageDensity_eq_erfc hr hn_pos]
    simp_rw [heach]
    have htend_nat : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (2 * stdGaussTail (Real.sqrt 2 * r / Real.sqrt ((n + 1 : ℕ) : ℝ))))
        atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
        (htend_top.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have hmono_val : Monotone (fun n : ℕ =>
        ENNReal.ofReal (2 * stdGaussTail (Real.sqrt 2 * r / Real.sqrt ((n + 1 : ℕ) : ℝ)))) := by
      intro a b hab
      apply ENNReal.ofReal_le_ofReal
      have ha_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos a)
      have hab_r : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hab 1
      have harg : Real.sqrt 2 * r / Real.sqrt ((b + 1 : ℕ) : ℝ) ≤
          Real.sqrt 2 * r / Real.sqrt ((a + 1 : ℕ) : ℝ) := by
        gcongr
      linarith [stdGaussTail_antitone harg]
    rw [← ENNReal.ofReal_one]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) htend_nat
  have hint_full : IntegrableOn (firstPassageDensity r) (Ioi 0) := by
    refine ⟨(by unfold firstPassageDensity; fun_prop : Measurable (firstPassageDensity r)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ t in Ioi (0 : ℝ), ‖firstPassageDensity r t‖ₑ =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (firstPassageDensity r t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.eNorm_eq_ofReal (firstPassageDensity_nonneg hr.le ht)]
    rw [heq, hlint]; exact ENNReal.one_lt_top
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_full
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => firstPassageDensity_nonneg hr.le ht)
  rw [hlint] at h1
  have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), firstPassageDensity r t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => firstPassageDensity_nonneg hr.le ht
  have hto := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] at hto
  exact hto

/-- **Exact 3D Bessel Green Density from `0` (`integral_bessel3Density_time_eq`):**
For every `r > 0`, `∫_{t > 0} bessel3Density t r dt = 4 r`. -/
theorem integral_bessel3Density_time_eq {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), bessel3Density t r = bessel3Green0 r := by
  have hrew : (fun t : ℝ => bessel3Density t r) = fun t => (4 * r) * firstPassageDensity r t := by
    ext t; unfold bessel3Density firstPassageDensity; ring
  rw [hrew, integral_const_mul, integral_firstPassageDensity_Ioi hr, mul_one]; rfl

/-- **Exact Williams 3D Bessel First Moment (`williams_bessel_first_moment`):**
`E[L_Bes] = ∫_{r > 0} e^{-r} G_{R_3}(0, r) dr = 4`, where `G_{R_3}(0, r) = 4 r = ∫_0^∞ q_t(r) dt`
is certified in `integral_bessel3Density_time_eq`. -/
theorem williams_bessel_first_moment :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * bessel3Green0 r = 4 := by
  have hrew : (fun r : ℝ => Real.exp (-r) * bessel3Green0 r) =
      fun r => 4 * (r * Real.exp (-1 * r)) := by
    ext r; unfold bessel3Green0; ring_nf
  rw [hrew, integral_const_mul, integral_mul_exp_neg_Ioi zero_lt_one]
  norm_num

/-- **Exact Williams 3D Bessel Second Moment (`williams_bessel_second_moment_exact` & `≤ 32`):**
`2 ∫_{r₁ > 0} e^{-r₁} G_{R_3}(0, r₁) (∫_{r₂ > 0} e^{-r₂} G_{R_3}(r₁, r₂) dr₂) dr₁ = 24 ≤ 32`. -/
theorem williams_bessel_second_moment_exact :
    2 * ∫ r₁ in Ioi (0 : ℝ), Real.exp (-r₁) * bessel3Green0 r₁ *
        (∫ r₂ in Ioi (0 : ℝ), Real.exp (-r₂) * bessel3Green r₁ r₂) = 24 := by
  have hinner : ∀ r₁ : ℝ, 0 < r₁ →
      ∫ r₂ in Ioi (0 : ℝ), Real.exp (-r₂) * bessel3Green r₁ r₂ =
        (4 / r₁) * (2 - (r₁ ^ 2 + 2 * r₁ + 2) * Real.exp (-r₁)) +
          4 * (r₁ + 1) * Real.exp (-r₁) := by
    intro r₁ hr₁
    have hsplit_set : Ioi (0 : ℝ) = Ioc 0 r₁ ∪ Ioi r₁ := by
      ext r₂; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro h; by_cases hle : r₂ ≤ r₁
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr (lt_of_not_ge hle)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact lt_trans hr₁ h
    have hdisj : Disjoint (Ioc (0 : ℝ) r₁) (Ioi r₁) := by
      rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, mem_Ioi.mp h2]
    have hint1 : IntegrableOn (fun r₂ : ℝ => Real.exp (-r₂) * bessel3Green r₁ r₂) (Ioc 0 r₁) := by
      have heq : EqOn (fun r₂ : ℝ => Real.exp (-r₂) * bessel3Green r₁ r₂)
          (fun r₂ => (4 / r₁) * (r₂ ^ 2 * Real.exp (-r₂))) (Ioc 0 r₁) := by
        intro r₂ hr₂; dsimp only; unfold bessel3Green; rw [max_eq_left hr₂.2]; ring
      have hc : ContinuousOn (fun r₂ : ℝ => (4 / r₁) * (r₂ ^ 2 * Real.exp (-r₂))) (Icc 0 r₁) :=
        (by fun_prop : Continuous fun r₂ : ℝ => (4 / r₁) * (r₂ ^ 2 * Real.exp (-r₂))).continuousOn
      exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun x hx => (heq hx).symm) measurableSet_Ioc
    have hint2 : IntegrableOn (fun r₂ : ℝ => Real.exp (-r₂) * bessel3Green r₁ r₂) (Ioi r₁) := by
      have heq : EqOn (fun r₂ : ℝ => Real.exp (-r₂) * bessel3Green r₁ r₂)
          (fun r₂ => 4 * (r₂ * Real.exp (-1 * r₂))) (Ioi r₁) := by
        intro r₂ hr₂; dsimp only; unfold bessel3Green
        have hgt : r₁ < r₂ := hr₂
        rw [max_eq_right hgt.le]
        have hr₂_pos : 0 < r₂ := lt_trans hr₁ hgt
        field_simp [hr₂_pos.ne']
      have hint_base : IntegrableOn (fun r₂ : ℝ => 4 * (r₂ * Real.exp (-1 * r₂))) (Ioi r₁) := by
        have hdom : IntegrableOn (fun r : ℝ => 4 * (2 * Real.exp (-(1 / 2 : ℝ) * r))) (Ioi 0) :=
          ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 2).const_mul 4
        refine (hdom.mono_set (fun r hr => lt_trans hr₁ hr)).mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := lt_trans hr₁ hr
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hexp : (1 / 2 : ℝ) * r ≤ Real.exp ((1 / 2 : ℝ) * r) := by
          linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * r)]
        have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-1 * r)).le
        have hcomb : Real.exp ((1 / 2 : ℝ) * r) * Real.exp (-1 * r) = Real.exp (-(1 / 2 : ℝ) * r) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hcomb] at hmul; linarith
      exact hint_base.congr_fun (fun x hx => (heq hx).symm) measurableSet_Ioi
    rw [hsplit_set, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    have hpart1 : ∫ r₂ in Ioc (0 : ℝ) r₁, Real.exp (-r₂) * bessel3Green r₁ r₂ =
        (4 / r₁) * (2 - (r₁ ^ 2 + 2 * r₁ + 2) * Real.exp (-r₁)) := by
      have heq : ∫ r₂ in Ioc (0 : ℝ) r₁, Real.exp (-r₂) * bessel3Green r₁ r₂ =
          ∫ r₂ in Ioc (0 : ℝ) r₁, (4 / r₁) * (r₂ ^ 2 * Real.exp (-r₂)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun r₂ hr₂ => ?_
        unfold bessel3Green; rw [max_eq_left hr₂.2]; ring
      rw [heq, integral_const_mul, ← intervalIntegral.integral_of_le hr₁.le]
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) r₁,
          HasDerivAt (fun t : ℝ => -(t ^ 2 + 2 * t + 2) * Real.exp (-t)) (x ^ 2 * Real.exp (-x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 + 2 * t + 2)) (-(2 * x + 2)) x := by
          have hs : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
          have hl : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
          exact ((hs.add hl).add_const 2).neg
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_id x).neg.exp
        convert h1.mul h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => t ^ 2 * Real.exp (-t)).intervalIntegrable _ _)]
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one]
      ring
    have hpart2 : ∫ r₂ in Ioi r₁, Real.exp (-r₂) * bessel3Green r₁ r₂ =
        4 * (r₁ + 1) * Real.exp (-r₁) := by
      have heq : ∫ r₂ in Ioi r₁, Real.exp (-r₂) * bessel3Green r₁ r₂ =
          ∫ r₂ in Ioi r₁, 4 * (r₂ * Real.exp (-r₂)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r₂ hr₂ => ?_
        unfold bessel3Green
        have hgt : r₁ < r₂ := hr₂
        rw [max_eq_right hgt.le]
        have hr₂_pos : 0 < r₂ := lt_trans hr₁ hgt
        field_simp [hr₂_pos.ne']
      rw [heq, integral_const_mul]
      have hderiv : ∀ x ∈ Ici r₁,
          HasDerivAt (fun t : ℝ => -(t + 1) * Real.exp (-t)) (x * Real.exp (-x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) x := ((hasDerivAt_id x).add_const 1).neg
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_id x).neg.exp
        convert h1.mul h2 using 1; ring
      have htend : Tendsto (fun t : ℝ => -(t + 1) * Real.exp (-t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h2 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have hcomb : Tendsto (fun t : ℝ => -(t * Real.exp (-t)) - Real.exp (-t)) atTop (𝓝 0) := by
          simpa using h1.neg.sub h2
        refine hcomb.congr fun t => ?_; ring
      have hint_r : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioi r₁) := by
        have hdom : IntegrableOn (fun r : ℝ => 2 * Real.exp (-(1 / 2 : ℝ) * r)) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 2
        refine (hdom.mono_set (fun r hr => lt_trans hr₁ hr)).mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := lt_trans hr₁ hr
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hexp : (1 / 2 : ℝ) * r ≤ Real.exp ((1 / 2 : ℝ) * r) := by
          linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * r)]
        have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-r)).le
        have hcomb : Real.exp ((1 / 2 : ℝ) * r) * Real.exp (-r) = Real.exp (-(1 / 2 : ℝ) * r) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hcomb] at hmul; linarith
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_r htend
      linarith
    rw [hpart1, hpart2]
  have houter : ∫ r₁ in Ioi (0 : ℝ), Real.exp (-r₁) * bessel3Green0 r₁ *
      (∫ r₂ in Ioi (0 : ℝ), Real.exp (-r₂) * bessel3Green r₁ r₂) =
      ∫ r₁ in Ioi (0 : ℝ), (32 * Real.exp (-1 * r₁) - 32 * Real.exp (-2 * r₁) -
        16 * (r₁ * Real.exp (-2 * r₁))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r₁ hr₁ => ?_
    rw [hinner r₁ hr₁]
    unfold bessel3Green0
    have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁
    have he2 : Real.exp (-r₁) * Real.exp (-r₁) = Real.exp (-2 * r₁) := by
      rw [← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (-r₁) = Real.exp (-1 * r₁) := by congr 1; ring
    calc Real.exp (-r₁) * (4 * r₁) *
            (4 / r₁ * (2 - (r₁ ^ 2 + 2 * r₁ + 2) * Real.exp (-r₁)) + 4 * (r₁ + 1) * Real.exp (-r₁))
        = 16 * Real.exp (-r₁) * (2 - (r₁ ^ 2 + 2 * r₁ + 2) * Real.exp (-r₁)) +
            16 * r₁ * (r₁ + 1) * (Real.exp (-r₁) * Real.exp (-r₁)) := by
            field_simp [hr₁_ne]; ring
      _ = 32 * Real.exp (-r₁) - 32 * (Real.exp (-r₁) * Real.exp (-r₁)) -
            16 * r₁ * (Real.exp (-r₁) * Real.exp (-r₁)) := by ring
      _ = 32 * Real.exp (-1 * r₁) - 32 * Real.exp (-2 * r₁) -
            16 * (r₁ * Real.exp (-2 * r₁)) := by rw [he2, he1]; ring
  rw [houter]
  have hint_a : IntegrableOn (fun r : ℝ => 32 * Real.exp (-1 * r)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 32
  have hint_b : IntegrableOn (fun r : ℝ => 32 * Real.exp (-2 * r)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 32
  have hint_c : IntegrableOn (fun r : ℝ => 16 * (r * Real.exp (-2 * r))) (Ioi 0) := by
    have hdom : IntegrableOn (fun r : ℝ => 16 * Real.exp (-1 * r)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 16
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-2 * r)).le
    have hcomb : Real.exp r * Real.exp (-2 * r) = Real.exp (-1 * r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hcomb] at hmul; linarith
  have hsub1 : ∫ r₁ in Ioi (0 : ℝ), (32 * Real.exp (-1 * r₁) - 32 * Real.exp (-2 * r₁) -
        16 * (r₁ * Real.exp (-2 * r₁))) =
      (∫ r₁ in Ioi (0 : ℝ), (32 * Real.exp (-1 * r₁) - 32 * Real.exp (-2 * r₁))) -
        ∫ r₁ in Ioi (0 : ℝ), 16 * (r₁ * Real.exp (-2 * r₁)) :=
    integral_sub (hint_a.sub hint_b) hint_c
  have hsub2 : ∫ r₁ in Ioi (0 : ℝ), (32 * Real.exp (-1 * r₁) - 32 * Real.exp (-2 * r₁)) =
      (∫ r₁ in Ioi (0 : ℝ), 32 * Real.exp (-1 * r₁)) -
        ∫ r₁ in Ioi (0 : ℝ), 32 * Real.exp (-2 * r₁) :=
    integral_sub hint_a hint_b
  rw [hsub1, hsub2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exp_neg_Ioi 1 zero_lt_one, integral_exp_neg_Ioi 2 (by norm_num),
    integral_mul_exp_neg_Ioi (a := 2) (by norm_num)]
  norm_num

/-- **Williams 3D Bessel Second Moment Upper Bound `≤ 32` (`williams_bessel_second_moment_le_32`):** -/
theorem williams_bessel_second_moment_le_32 :
    2 * ∫ r₁ in Ioi (0 : ℝ), Real.exp (-r₁) * bessel3Green0 r₁ *
        (∫ r₂ in Ioi (0 : ℝ), Real.exp (-r₂) * bessel3Green r₁ r₂) ≤ 32 := by
  rw [williams_bessel_second_moment_exact]; norm_num

/-- Concrete non-vacuity witness for `WilliamsBessel`: unit normalization at `t = 1`, exact first
moment `= 4`, and second moment `= 24 ≤ 32`. -/
example :
    (∫ r in Ioi (0 : ℝ), bessel3Density 1 r = 1)
    ∧ (∫ r in Ioi (0 : ℝ), Real.exp (-r) * bessel3Green0 r = 4)
    ∧ 2 * ∫ r₁ in Ioi (0 : ℝ), Real.exp (-r₁) * bessel3Green0 r₁ *
        (∫ r₂ in Ioi (0 : ℝ), Real.exp (-r₂) * bessel3Green r₁ r₂) ≤ 32 :=
  ⟨integral_bessel3Density_eq_one zero_lt_one,
    williams_bessel_first_moment,
    williams_bessel_second_moment_le_32⟩

end BallotBessel.ProbEngine
