/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.CCMBump
import HardGapBarrier1.HadamardBFH.T2A_CCKernel
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Paper B2-5 Multi-Scale Bulk — Band-Limited Majorant & Minorant Kernels (`CCMKernels`)

Constructs the explicit 100%-pure-Mathlib band-limited majorant and minorant kernels
`F_±(γ) = G_conv L r₀ (γ - t₀) ± C_edge * (ccG (1/L) (2/L) L (γ - a) + ccG (1/L) (2/L) L (γ - b))`
for the indicator `1_{(a, b]}(γ)` with time-domain support inside `[-L, L]`:
1. `sincC r₀ u = ∫ y in Ioc (-r₀) r₀, exp (-I y u)` (`ContDiff ℝ 2`, `‖sincC r₀ u‖ ≤ 2 r₀`),
   `k_main L r₀ t₀ ∈ C_c²([-L, L])`, and `G_conv L r₀ v` with `paperFT (k_main L r₀ t₀) r = G_conv L r₀ (r - t₀)`,
   `0 ≤ G_conv ≤ 1`, and `∫ G_conv = 2 r₀`.
2. Uniform two-sided bounds on the Carneiro–Chandee edge kernel `ccG (1/L) (2/L) L v`:
   `1 / (1 + (L v)²) ≤ 3 * ccG (1/L) (2/L) L v` and `ccG (1/L) (2/L) L v ≤ 18 / (1 + (L v)²)`.
3. Exact pointwise sandwich `ccm_majorant_minorant_sandwich` valid for every `γ ∈ ℝ`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open HardGapBarrier1.HadamardBFH

attribute [-instance] LieAlgebra.ofAssociativeAlgebra

namespace MultiscaleBulk.Bulk

noncomputable section

/-! ## 1. Entire `sincC`, Convolved Indicator `k_main`, and `G_conv` -/

/-- Entire sinc-like factor `sincC r₀ u = ∫ y in Ioc (-r₀) r₀, exp (-I y u)`. -/
def sincC (r₀ u : ℝ) : ℂ :=
  ∫ y in Set.Ioc (-r₀) r₀, Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))

lemma norm_sincC_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (u : ℝ) : ‖sincC r₀ u‖ ≤ 2 * r₀ := by
  unfold sincC
  have h1 := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc (-r₀) r₀)
    (hs := measure_Ioc_lt_top) (C := 1)
    (f := fun y : ℝ => Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))) fun y _ => by
      rw [Complex.norm_exp]; simp
  rw [one_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at h1
  linarith

private lemma hasDerivAt_sincC_gen {r₀ : ℝ} (_hr₀ : 0 ≤ r₀) (g : ℝ → ℂ) (hg : Continuous g) (u : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ y in Set.Ioc (-r₀) r₀, g y * Complex.exp (-(Complex.I * (y : ℂ) * (x : ℂ))))
      (∫ y in Set.Ioc (-r₀) r₀, (g y * (-(Complex.I * (y : ℂ)))) * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))) u := by
  let μ := volume.restrict (Set.Ioc (-r₀) r₀)
  have h_all : ∀ x : ℝ, Continuous (fun y : ℝ => g y * Complex.exp (-(Complex.I * (y : ℂ) * (x : ℂ)))) :=
    fun x => by fun_prop
  have h_d : Continuous (fun y : ℝ => (g y * (-(Complex.I * (y : ℂ)))) * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))) := by
    fun_prop
  have h_bound : Continuous (fun y : ℝ => ‖g y‖ * |y|) := hg.norm.mul continuous_abs
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := μ) (x₀ := u) (s := Set.univ)
    (F := fun (x : ℝ) (y : ℝ) => g y * Complex.exp (-(Complex.I * (y : ℂ) * (x : ℂ))))
    (F' := fun (x : ℝ) (y : ℝ) => (g y * (-(Complex.I * (y : ℂ)))) * Complex.exp (-(Complex.I * (y : ℂ) * (x : ℂ))))
    (bound := fun y => ‖g y‖ * |y|)
    Filter.univ_mem
    (Eventually.of_forall fun x => (h_all x).aestronglyMeasurable)
    (((h_all u).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
    (h_d.aestronglyMeasurable)
    (ae_of_all _ fun y x _ => by
      rw [norm_mul, norm_mul, Complex.norm_exp]; simp [Complex.norm_real])
    ((h_bound.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
    (ae_of_all _ fun y x _ => by
      have h1 : HasDerivAt (fun z : ℝ => -(Complex.I * (y : ℂ) * (z : ℂ))) (-(Complex.I * (y : ℂ))) x := by
        have := ((hasDerivAt_id x).ofReal_comp).const_mul (-(Complex.I * (y : ℂ)))
        convert this using 1
        · ext z; simp
        · simp
      have h2 := h1.cexp.const_mul (g y)
      convert h2 using 1; ring)
  exact hmain.2

lemma contDiff_sincC {r₀ : ℝ} (hr₀ : 0 ≤ r₀) : ContDiff ℝ 2 (sincC r₀) := by
  have hd1 : ∀ u : ℝ, HasDerivAt (sincC r₀)
      (∫ y in Set.Ioc (-r₀) r₀, (-(Complex.I * (y : ℂ))) * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))) u := by
    intro u
    have h := hasDerivAt_sincC_gen hr₀ (fun _ => 1) continuous_const u
    change HasDerivAt (fun x : ℝ => ∫ y in Set.Ioc (-r₀) r₀, Complex.exp (-(Complex.I * (y : ℂ) * (x : ℂ)))) _ u
    simpa only [one_mul] using h
  have hd2 : ∀ u : ℝ, HasDerivAt
      (fun x : ℝ => ∫ y in Set.Ioc (-r₀) r₀, (-(Complex.I * (y : ℂ))) * Complex.exp (-(Complex.I * (y : ℂ) * (x : ℂ))))
      (∫ y in Set.Ioc (-r₀) r₀, ((-(Complex.I * (y : ℂ))) * (-(Complex.I * (y : ℂ)))) *
        Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))) u :=
    hasDerivAt_sincC_gen hr₀ (fun y => -(Complex.I * (y : ℂ))) (by fun_prop)
  have hderiv_eq : deriv (sincC r₀) = fun x : ℝ =>
      ∫ y in Set.Ioc (-r₀) r₀, (-(Complex.I * (y : ℂ))) * Complex.exp (-(Complex.I * (y : ℂ) * (x : ℂ))) :=
    funext fun u => (hd1 u).deriv
  have hderiv2_eq : deriv (deriv (sincC r₀)) = fun x : ℝ =>
      ∫ y in Set.Ioc (-r₀) r₀, ((-(Complex.I * (y : ℂ))) * (-(Complex.I * (y : ℂ)))) *
        Complex.exp (-(Complex.I * (y : ℂ) * (x : ℂ))) := by
    rw [hderiv_eq]; exact funext fun u => (hd2 u).deriv
  have hcont2 : Continuous (deriv (deriv (sincC r₀))) := by
    rw [hderiv2_eq]
    have h3 : ∀ u : ℝ, HasDerivAt
        (fun x : ℝ => ∫ y in Set.Ioc (-r₀) r₀, ((-(Complex.I * (y : ℂ))) * (-(Complex.I * (y : ℂ)))) *
          Complex.exp (-(Complex.I * (y : ℂ) * (x : ℂ))))
        (∫ y in Set.Ioc (-r₀) r₀, (((-(Complex.I * (y : ℂ))) * (-(Complex.I * (y : ℂ)))) *
          (-(Complex.I * (y : ℂ)))) * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))) u :=
      hasDerivAt_sincC_gen hr₀ (fun y => (-(Complex.I * (y : ℂ))) * (-(Complex.I * (y : ℂ)))) (by fun_prop)
    exact continuous_iff_continuousAt.mpr fun u => (h3 u).continuousAt
  have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv (sincC r₀)) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun u => by rw [hderiv_eq]; exact (hd2 u).differentiableAt, hcont2⟩
  have h2eq : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  rw [h2eq, contDiff_succ_iff_deriv]
  exact ⟨fun u => (hd1 u).differentiableAt, by simp, hc1⟩

/-- Band-limited convolved indicator time-domain kernel on `[-L, L]`. -/
def k_main (L r₀ t₀ u : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * sincC r₀ u * ccmPhi (u / L) *
    Complex.exp (-(Complex.I * (t₀ : ℂ) * (u : ℂ)))

lemma contDiff_k_main {L r₀ : ℝ} (_hL : 0 < L) (hr₀ : 0 ≤ r₀) (t₀ : ℝ) :
    ContDiff ℝ 2 (k_main L r₀ t₀) := by
  unfold k_main
  have h1 : ContDiff ℝ 2 (fun u : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * sincC r₀ u) :=
    contDiff_const.mul (contDiff_sincC hr₀)
  have h2 : ContDiff ℝ 2 (fun u : ℝ => ccmPhi (u / L)) :=
    contDiff_ccmPhi.comp (contDiff_id.div_const L)
  have h3 : ContDiff ℝ 2 (fun u : ℝ => Complex.exp (-(Complex.I * (t₀ : ℂ) * (u : ℂ)))) := by
    have hlin : ContDiff ℝ 2 (fun u : ℝ => -(Complex.I * (t₀ : ℂ) * (u : ℂ))) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).neg
    exact Complex.contDiff_exp.comp hlin
  exact (h1.mul h2).mul h3

lemma k_main_eq_zero_of_abs_gt {L : ℝ} (hL : 0 < L) (r₀ t₀ : ℝ) {u : ℝ} (hu : L < |u|) :
    k_main L r₀ t₀ u = 0 := by
  unfold k_main
  have hdiv : 1 < |u / L| := by rw [abs_div, abs_of_pos hL]; exact (one_lt_div hL).mpr hu
  rw [ccmPhi_eq_zero_of_abs_gt hdiv]; simp

lemma hasCompactSupport_k_main {L : ℝ} (hL : 0 < L) (r₀ t₀ : ℝ) :
    HasCompactSupport (k_main L r₀ t₀) :=
  Zeta23.hasCompactSupport_of_support_subset_abs (Λ := L) fun u hu => by
    by_contra hc; push Not at hc; exact hu (k_main_eq_zero_of_abs_gt hL r₀ t₀ hc)

lemma norm_k_main_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (L t₀ u : ℝ) :
    ‖k_main L r₀ t₀ u‖ ≤ r₀ / Real.pi := by
  unfold k_main
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp]
  simp only [neg_re, mul_re, I_re, zero_mul, ofReal_re, I_im, ofReal_im, mul_zero, sub_self,
    mul_im, one_mul, neg_zero, Real.exp_zero, mul_one]
  calc (1 / (2 * Real.pi)) * ‖sincC r₀ u‖ * ‖ccmPhi (u / L)‖
      ≤ (1 / (2 * Real.pi)) * (2 * r₀) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (norm_sincC_le hr₀ u) (by positivity))
          (norm_ccmPhi_le_one _) (norm_nonneg _) (by positivity)
    _ = r₀ / Real.pi := by field_simp [Real.pi_pos.ne']

/-- Frequency-domain convolved indicator `G_conv L r₀ v = ∫ y in Ioc (-r₀) r₀, L * K_bump (L * (v - y))`. -/
def G_conv (L r₀ v : ℝ) : ℝ :=
  ∫ y in Set.Ioc (-r₀) r₀, L * K_bump (L * (v - y))

lemma G_conv_eq_K_bump_Ioc {L r₀ : ℝ} (hL : 0 < L) (hr₀ : 0 ≤ r₀) (v : ℝ) :
    G_conv L r₀ v = ∫ w in Set.Ioc (L * (v - r₀)) (L * (v + r₀)), K_bump w := by
  unfold G_conv
  rw [← intervalIntegral.integral_of_le (by linarith)]
  have h1 := intervalIntegral.integral_comp_sub_left (fun s => L * K_bump (L * s)) v (a := -r₀) (b := r₀)
  have h2 := intervalIntegral.integral_comp_mul_left (f := K_bump) (c := L) (a := v - r₀) (b := v + r₀)
    (hc := hL.ne')
  rw [show v - -r₀ = v + r₀ by ring] at h1
  rw [h1, intervalIntegral.integral_const_mul, ← smul_eq_mul]
  rw [h2, smul_eq_mul, smul_eq_mul, intervalIntegral.integral_of_le (by nlinarith)]
  field_simp [hL.ne']

lemma G_conv_nonneg {L r₀ : ℝ} (hL : 0 < L) (hr₀ : 0 ≤ r₀) (v : ℝ) : 0 ≤ G_conv L r₀ v := by
  rw [G_conv_eq_K_bump_Ioc hL hr₀]
  exact setIntegral_nonneg measurableSet_Ioc fun w _ => K_bump_nonneg w

lemma G_conv_le_one {L r₀ : ℝ} (hL : 0 < L) (hr₀ : 0 ≤ r₀) (v : ℝ) : G_conv L r₀ v ≤ 1 := by
  rw [G_conv_eq_K_bump_Ioc hL hr₀, ← integral_K_bump]
  exact setIntegral_le_integral integrable_K_bump (ae_of_all _ K_bump_nonneg)

/-- Exact Fourier transform `paperFT (k_main L r₀ t₀) r = G_conv L r₀ (r - t₀)`. -/
theorem paperFT_k_main_eq {L r₀ : ℝ} (hL : 0 < L) (_hr₀ : 0 ≤ r₀) (t₀ r : ℝ) :
    Zeta23.paperFT (k_main L r₀ t₀) (r : ℂ) = ((G_conv L r₀ (r - t₀) : ℝ) : ℂ) := by
  unfold Zeta23.paperFT k_main sincC
  have hsupp : ∀ u, u ∉ Set.Icc (-L) L →
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y in Set.Ioc (-r₀) r₀, Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))) *
        ccmPhi (u / L) * Complex.exp (-(Complex.I * (t₀ : ℂ) * (u : ℂ))) *
        Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) = 0 := by
    intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    have habs : L < |u| := by
      rcases hu with h | h
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
      · exact lt_of_lt_of_le h (le_abs_self u)
    have hdiv : 1 < |u / L| := by rw [abs_div, abs_of_pos hL]; exact (one_lt_div hL).mpr habs
    rw [ccmPhi_eq_zero_of_abs_gt hdiv]; simp
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hstep : ∀ u : ℝ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y in Set.Ioc (-r₀) r₀, Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))) *
        ccmPhi (u / L) * Complex.exp (-(Complex.I * (t₀ : ℂ) * (u : ℂ))) *
        Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) =
      ∫ y in Set.Ioc (-r₀) r₀,
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ccmPhi (u / L) *
          Complex.exp (Complex.I * (((r - t₀ - y : ℝ) : ℂ)) * (u : ℂ)) := by
    intro u
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const,
        ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_mul_const]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y => ?_)
    have hexp : Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ))) *
        Complex.exp (-(Complex.I * (t₀ : ℂ) * (u : ℂ))) *
        Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) =
        Complex.exp (Complex.I * (((r - t₀ - y : ℝ) : ℂ)) * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ))) *
            ccmPhi (u / L) * Complex.exp (-(Complex.I * (t₀ : ℂ) * (u : ℂ))) *
            Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))
        = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ccmPhi (u / L) *
            (Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ))) *
              Complex.exp (-(Complex.I * (t₀ : ℂ) * (u : ℂ))) *
              Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) := by ring
      _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ccmPhi (u / L) *
            Complex.exp (Complex.I * (((r - t₀ - y : ℝ) : ℂ)) * (u : ℂ)) := by rw [hexp]
  simp_rw [hstep]
  have hfub : Integrable (Function.uncurry fun u y : ℝ =>
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ccmPhi (u / L) *
        Complex.exp (Complex.I * (((r - t₀ - y : ℝ) : ℂ)) * (u : ℂ)))
      ((volume.restrict (Set.Icc (-L) L)).prod (volume.restrict (Set.Ioc (-r₀) r₀))) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ccmPhi (p.1 / L) *
          Complex.exp (Complex.I * (((r - t₀ - p.2 : ℝ) : ℂ)) * (p.1 : ℂ))) := by
      have h1 : Continuous (fun p : ℝ × ℝ => ccmPhi (p.1 / L)) :=
        contDiff_ccmPhi.continuous.comp (continuous_fst.div_const L)
      have h2 : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (((r - t₀ - p.2 : ℝ) : ℂ)) * (p.1 : ℂ))) := by
        fun_prop
      exact (continuous_const.mul h1).mul h2
    have hcomp := hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-L) L ×ˢ Set.Icc (-r₀) r₀))
      (μ := volume.prod volume)
    rw [IntegrableOn, ← Measure.prod_restrict] at hcomp
    exact hcomp.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
  rw [MeasureTheory.integral_integral_swap hfub]
  have hinner : ∀ y : ℝ,
      ∫ u in Set.Icc (-L) L, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ccmPhi (u / L) *
          Complex.exp (Complex.I * (((r - t₀ - y : ℝ) : ℂ)) * (u : ℂ)) =
      ((L * K_bump (L * (r - t₀ - y)) : ℝ) : ℂ) := by
    intro y
    have hsupp' : ∀ u, u ∉ Set.Icc (-L) L →
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ccmPhi (u / L) *
          Complex.exp (Complex.I * (((r - t₀ - y : ℝ) : ℂ)) * (u : ℂ)) = 0 := by
      intro u hu
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      have habs : L < |u| := by
        rcases hu with h | h
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
        · exact lt_of_lt_of_le h (le_abs_self u)
      have hdiv : 1 < |u / L| := by rw [abs_div, abs_of_pos hL]; exact (one_lt_div hL).mpr habs
      rw [ccmPhi_eq_zero_of_abs_gt hdiv]; simp
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp']
    have hrew : (fun u : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ccmPhi (u / L) *
        Complex.exp (Complex.I * (((r - t₀ - y : ℝ) : ℂ)) * (u : ℂ))) =
        fun u : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (fun w : ℝ => ccmPhi w * Complex.exp (Complex.I * (((L * (r - t₀ - y) : ℝ) : ℂ)) * (w : ℂ))) (u / L) := by
      ext u
      have : Complex.I * (((r - t₀ - y : ℝ) : ℂ)) * (u : ℂ) =
          Complex.I * (((L * (r - t₀ - y) : ℝ) : ℂ)) * ((u / L : ℝ) : ℂ) := by
        push_cast; field_simp [hL.ne']
      rw [this]; ring
    rw [hrew, Zeta23.EF.cintegral_const_mul]
    have hsub := Measure.integral_comp_div (fun w : ℝ => ccmPhi w *
      Complex.exp (Complex.I * (((L * (r - t₀ - y) : ℝ) : ℂ)) * (w : ℂ))) L
    rw [hsub, abs_of_pos hL, Complex.real_smul]
    change ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((L : ℂ) * Zeta23.paperFT ccmPhi ((L * (r - t₀ - y) : ℝ) : ℂ)) = _
    rw [paperFT_ccmPhi_eq]
    push_cast; field_simp [Real.pi_pos.ne']
  simp_rw [hinner]
  exact integral_ofReal

/-- Exact integral `∫ v : ℝ, G_conv L r₀ v = 2 * r₀`. -/
lemma integral_G_conv {L r₀ : ℝ} (hL : 0 < L) (hr₀ : 0 ≤ r₀) :
    ∫ v : ℝ, G_conv L r₀ v = 2 * r₀ := by
  have hinner_val : ∀ y : ℝ, ∫ v : ℝ, L * K_bump (L * (v - y)) = 1 := by
    intro y
    rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun v => K_bump (L * v)) y,
        Measure.integral_comp_mul_left K_bump L, abs_of_pos (inv_pos.mpr hL), smul_eq_mul, integral_K_bump]
    field_simp [hL.ne']
  have hfub : Integrable (Function.uncurry fun v y : ℝ => L * K_bump (L * (v - y)))
      (volume.prod (volume.restrict (Set.Ioc (-r₀) r₀))) := by
    have hcont : Continuous (fun p : ℝ × ℝ => L * K_bump (L * (p.1 - p.2))) :=
      continuous_const.mul (continuous_K_bump.comp (continuous_const.mul (continuous_fst.sub continuous_snd)))
    refine (MeasureTheory.integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine ae_of_all _ fun y => ?_
      have h1 := integrable_K_bump.comp_mul_left' hL.ne'
      have h2 := h1.comp_sub_right y
      simpa [Function.comp_def] using h2.const_mul L
    · have hinner : ∀ y : ℝ, ∫ v : ℝ, ‖L * K_bump (L * (v - y))‖ = 1 := fun y => by
        have hrew : (fun v : ℝ => ‖L * K_bump (L * (v - y))‖) = fun v => L * K_bump (L * (v - y)) := by
          ext v; exact Real.norm_of_nonneg (mul_nonneg hL.le (K_bump_nonneg _))
        rw [hrew, hinner_val y]
      simp_rw [hinner]
      exact integrableOn_const (by simp)
  unfold G_conv
  rw [MeasureTheory.integral_integral_swap hfub]
  simp_rw [hinner_val]
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
  ring

/-! ## 2. Uniform Two-Sided Bounds on `ccG (1/L) (2/L) L v` & Exact Sandwich -/

/-- Lower bound: `1 / (1 + (L v)²) ≤ 3 * ccG (1/L) (2/L) L v` for all `L > 0, v ∈ ℝ`. -/
lemma inv_one_add_sq_le_three_ccG {L : ℝ} (hL : 0 < L) (v : ℝ) :
    1 / (1 + (L * v) ^ 2) ≤ 3 * ccG (1 / L) (2 / L) L v := by
  have ha : 0 < 1 / L := one_div_pos.mpr hL
  have hab : 1 / L ≤ 2 / L := div_le_div_of_nonneg_right (by norm_num) hL.le
  have hge := ccG_ge_log_ratio (v := v) ha hab hL
  have hratio : ((2 / L) ^ 2 + v ^ 2) / ((1 / L) ^ 2 + v ^ 2) =
      1 + 3 / (1 + (L * v) ^ 2) := by
    field_simp [hL.ne']; ring
  rw [hratio] at hge
  set x : ℝ := 3 / (1 + (L * v) ^ 2)
  have hx_pos : 0 < x := by positivity
  have hx_le3 : x ≤ 3 := by
    dsimp only [x]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (L * v)]
  have hlog_lb : x / (1 + x) ≤ Real.log (1 + x) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + x))
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [(by linarith : 1 + x ≠ 0)]; ring
    linarith
  have h4 : x / 4 ≤ x / (1 + x) :=
    div_le_div_of_nonneg_left hx_pos.le (by linarith) (by linarith)
  have hval : x / 4 = (3 / 4 : ℝ) * (1 / (1 + (L * v) ^ 2)) := by dsimp only [x]; ring
  linarith

/-- Upper bound: `ccG (1/L) (2/L) L v ≤ 18 / (1 + (L v)²)` for all `L > 0, v ∈ ℝ`. -/
lemma ccG_unit_le {L : ℝ} (hL : 0 < L) (v : ℝ) :
    ccG (1 / L) (2 / L) L v ≤ 18 / (1 + (L * v) ^ 2) := by
  have ha : 0 < 1 / L := one_div_pos.mpr hL
  have hab : 1 / L ≤ 2 / L := div_le_div_of_nonneg_right (by norm_num) hL.le
  have hcosh_bd : ∀ a ∈ Set.Icc (1 / L) (2 / L),
      (Real.cosh (a * L) + 1) / (Real.cosh (a * L) - 1) ≤ 12 := by
    intro a haI
    have haL1 : 1 ≤ a * L := by
      have := mul_le_mul_of_nonneg_right haI.1 hL.le; rwa [one_div_mul_cancel hL.ne'] at this
    have haL2 : a * L ≤ 2 := by
      have := mul_le_mul_of_nonneg_right haI.2 hL.le; rwa [div_mul_cancel₀ 2 hL.ne'] at this
    have hden_ge : (1 / 2 : ℝ) ≤ Real.cosh (a * L) - 1 := by
      have he1 : Real.exp 1 ≤ Real.exp (a * L) := Real.exp_le_exp.mpr haL1
      have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hcosh_inc : Real.cosh 1 ≤ Real.cosh (a * L) := by
        rw [Real.cosh_eq, Real.cosh_eq]
        have h1 : Real.exp 1 ≤ Real.exp (a * L) := he1
        have h2 : Real.exp (-1) - Real.exp (-(a * L)) =
            Real.exp (-1 - a * L) * (Real.exp (a * L) - Real.exp 1) := by
          rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; congr 1 <;> congr 1 <;> ring
        have h3 : Real.exp (-1 - a * L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h4 : 0 ≤ Real.exp (a * L) - Real.exp 1 := sub_nonneg.mpr h1
        have h5 : Real.exp (-1) - Real.exp (-(a * L)) ≤ Real.exp (a * L) - Real.exp 1 := by
          rw [h2]; exact mul_le_of_le_one_left h4 h3
        linarith
      have hcosh1 : (1 / 2 : ℝ) ≤ Real.cosh 1 - 1 := by
        rw [Real.cosh_eq, Real.exp_neg]
        have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hinv : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
          rw [one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith
        linarith
      linarith
    have hnum_le : Real.cosh (a * L) + 1 ≤ 6 := by
      rw [Real.cosh_eq]
      have he2 : Real.exp (a * L) ≤ Real.exp 2 := Real.exp_le_exp.mpr haL2
      have hexp2 : Real.exp 2 < 8 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have := Real.exp_one_lt_d9; have := Real.exp_pos 1; nlinarith
      have hneg_le : Real.exp (-(a * L)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpt : ∀ a ∈ Set.Icc (1 / L) (2 / L),
      ccPoissonMajorant a L v ≤ 12 * (a / (a ^ 2 + v ^ 2)) := by
    intro a haI
    have ha_pos : 0 < a := lt_of_lt_of_le ha haI.1
    calc ccPoissonMajorant a L v
        ≤ (a / (a ^ 2 + v ^ 2)) * ((Real.cosh (a * L) + 1) / (Real.cosh (a * L) - 1)) :=
          ccPoissonMajorant_le (v := v) ha_pos hL
      _ ≤ (a / (a ^ 2 + v ^ 2)) * 12 :=
          mul_le_mul_of_nonneg_left (hcosh_bd a haI) (div_nonneg ha_pos.le (by positivity))
      _ = 12 * (a / (a ^ 2 + v ^ 2)) := mul_comm _ _
  have hcont1 : ContinuousOn (fun a => ccPoissonMajorant a L v) (Set.uIcc (1 / L) (2 / L)) := by
    rw [Set.uIcc_of_le hab]
    intro a haI
    have ha_pos : 0 < a := lt_of_lt_of_le ha haI.1
    have hden1 : a ^ 2 + v ^ 2 ≠ 0 := by positivity
    have hden2 : Real.cosh (a * L) - 1 ≠ 0 := (cosh_sub_one_pos (mul_pos ha_pos hL)).ne'
    have hc : ContinuousAt (fun x : ℝ => (x / (x ^ 2 + v ^ 2)) *
        ((Real.cosh (x * L) - Real.cos (v * L)) / (Real.cosh (x * L) - 1))) a := by
      fun_prop (disch := assumption)
    exact hc.continuousWithinAt
  have hcont2 : ContinuousOn (fun a : ℝ => 12 * (a / (a ^ 2 + v ^ 2))) (Set.uIcc (1 / L) (2 / L)) := by
    rw [Set.uIcc_of_le hab]
    intro a haI
    have ha_pos : 0 < a := lt_of_lt_of_le ha haI.1
    have hden1 : a ^ 2 + v ^ 2 ≠ 0 := by positivity
    exact (ContinuousAt.mul continuousAt_const (continuousAt_id.div
      ((continuousAt_id.pow 2).add continuousAt_const) hden1)).continuousWithinAt
  have hint := intervalIntegral.integral_mono_on hab (hcont1.intervalIntegrable (μ := volume))
    (hcont2.intervalIntegrable (μ := volume)) hpt
  have hbase : ∫ a in (1 / L)..(2 / L), a / (a ^ 2 + v ^ 2) =
      (1 / 2 : ℝ) * Real.log (1 + 3 / (1 + (L * v) ^ 2)) := by
    have hd : ∀ a ∈ Set.uIcc (1 / L) (2 / L),
        HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (x ^ 2 + v ^ 2)) (a / (a ^ 2 + v ^ 2)) a := by
      intro a haI
      rw [Set.uIcc_of_le hab] at haI
      have ha_pos : 0 < a := lt_of_lt_of_le ha haI.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + v ^ 2) (2 * a) a := by
        simpa using (hasDerivAt_pow 2 a).add_const (v ^ 2)
      have h2 := (h1.log (by positivity : a ^ 2 + v ^ 2 ≠ 0)).const_mul (1 / 2 : ℝ)
      convert h2 using 1; ring
    have hc : ContinuousOn (fun a : ℝ => a / (a ^ 2 + v ^ 2)) (Set.uIcc (1 / L) (2 / L)) := by
      rw [Set.uIcc_of_le hab]
      intro a haI
      have ha_pos : 0 < a := lt_of_lt_of_le ha haI.1
      exact (continuousAt_id.div ((continuousAt_id.pow 2).add continuousAt_const)
        (by positivity : a ^ 2 + v ^ 2 ≠ 0)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (μ := volume)),
        ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp [hL.ne']; ring
  have hlog_le : Real.log (1 + 3 / (1 + (L * v) ^ 2)) ≤ 3 / (1 + (L * v) ^ 2) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 3 / (1 + (L * v) ^ 2))]
  unfold ccG
  rw [intervalIntegral.integral_const_mul, hbase] at hint
  have h18 : 12 * ((1 / 2 : ℝ) * (3 / (1 + (L * v) ^ 2))) = 18 / (1 + (L * v) ^ 2) := by ring
  linarith

/-- Edge-correction coefficient `C_edge = 3 * (π C_K_bump / 2) > 0`. -/
def C_edge_ccm : ℝ := 3 * (Real.pi * C_K_bump / 2)

lemma C_edge_ccm_pos : 0 < C_edge_ccm := by
  unfold C_edge_ccm; have := C_K_bump_pos; positivity

/-- **Exact Pointwise Band-Limited Majorant & Minorant Sandwich (`ccm_majorant_minorant_sandwich`):**
For every `L > 0`, `a ≤ b` with `t₀ = (a + b) / 2`, `r₀ = (b - a) / 2`, and EVERY `γ ∈ ℝ`:
`G_conv L r₀ (γ - t₀) - C_edge * (ccG(γ - a) + ccG(γ - b)) ≤ 1_{(a, b]}(γ)` and
`1_{(a, b]}(γ) ≤ G_conv L r₀ (γ - t₀) + C_edge * (ccG(γ - a) + ccG(γ - b))`. -/
theorem ccm_majorant_minorant_sandwich {L a b : ℝ} (hL : 0 < L) (hab : a ≤ b) (γ : ℝ) :
    let t₀ : ℝ := (a + b) / 2
    let r₀ : ℝ := (b - a) / 2
    let edge : ℝ := C_edge_ccm * (ccG (1 / L) (2 / L) L (γ - a) + ccG (1 / L) (2 / L) L (γ - b))
    G_conv L r₀ (γ - t₀) - edge ≤ Set.indicator (Set.Ioc a b) (fun _ => (1 : ℝ)) γ ∧
    Set.indicator (Set.Ioc a b) (fun _ => (1 : ℝ)) γ ≤ G_conv L r₀ (γ - t₀) + edge := by
  intro t₀ r₀ edge
  have hr₀ : 0 ≤ r₀ := by dsimp only [r₀]; linarith
  have ha_pos : 0 < 1 / L := one_div_pos.mpr hL
  have habL : 1 / L ≤ 2 / L := div_le_div_of_nonneg_right (by norm_num) hL.le
  have hcc_a_nn : 0 ≤ ccG (1 / L) (2 / L) L (γ - a) := ccG_nonneg ha_pos habL hL
  have hcc_b_nn : 0 ≤ ccG (1 / L) (2 / L) L (γ - b) := ccG_nonneg ha_pos habL hL
  have hedge_nn : 0 ≤ edge := mul_nonneg C_edge_ccm_pos.le (add_nonneg hcc_a_nn hcc_b_nn)
  have hG_lo : 0 ≤ G_conv L r₀ (γ - t₀) := G_conv_nonneg hL hr₀ _
  have hG_hi : G_conv L r₀ (γ - t₀) ≤ 1 := G_conv_le_one hL hr₀ _
  have hrew_int : G_conv L r₀ (γ - t₀) = ∫ w in Set.Ioc (L * (γ - b)) (L * (γ - a)), K_bump w := by
    rw [G_conv_eq_K_bump_Ioc hL hr₀]
    have h1 : L * (γ - t₀ - r₀) = L * (γ - b) := by dsimp only [t₀, r₀]; ring
    have h2 : L * (γ - t₀ + r₀) = L * (γ - a) := by dsimp only [t₀, r₀]; ring
    rw [h1, h2]
  have hcc_edge_a : (Real.pi * C_K_bump / 2) / (1 + (L * (γ - a)) ^ 2) ≤
      C_edge_ccm * ccG (1 / L) (2 / L) L (γ - a) := by
    have h1 := inv_one_add_sq_le_three_ccG hL (γ - a)
    have h2 := mul_le_mul_of_nonneg_left h1 (by have := C_K_bump_pos; positivity : 0 ≤ Real.pi * C_K_bump / 2)
    unfold C_edge_ccm
    calc (Real.pi * C_K_bump / 2) / (1 + (L * (γ - a)) ^ 2)
        = (Real.pi * C_K_bump / 2) * (1 / (1 + (L * (γ - a)) ^ 2)) := by ring
      _ ≤ (Real.pi * C_K_bump / 2) * (3 * ccG (1 / L) (2 / L) L (γ - a)) := h2
      _ = 3 * (Real.pi * C_K_bump / 2) * ccG (1 / L) (2 / L) L (γ - a) := by ring
  have hcc_edge_b : (Real.pi * C_K_bump / 2) / (1 + (L * (γ - b)) ^ 2) ≤
      C_edge_ccm * ccG (1 / L) (2 / L) L (γ - b) := by
    have h1 := inv_one_add_sq_le_three_ccG hL (γ - b)
    have h2 := mul_le_mul_of_nonneg_left h1 (by have := C_K_bump_pos; positivity : 0 ≤ Real.pi * C_K_bump / 2)
    unfold C_edge_ccm
    calc (Real.pi * C_K_bump / 2) / (1 + (L * (γ - b)) ^ 2)
        = (Real.pi * C_K_bump / 2) * (1 / (1 + (L * (γ - b)) ^ 2)) := by ring
      _ ≤ (Real.pi * C_K_bump / 2) * (3 * ccG (1 / L) (2 / L) L (γ - b)) := h2
      _ = 3 * (Real.pi * C_K_bump / 2) * ccG (1 / L) (2 / L) L (γ - b) := by ring
  by_cases hmem : γ ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem hmem]
    refine ⟨by linarith, ?_⟩
    have h1 : 1 - G_conv L r₀ (γ - t₀) =
        (∫ w in Set.Iio (L * (γ - b)), K_bump w) + ∫ w in Set.Ioi (L * (γ - a)), K_bump w := by
      rw [hrew_int, ← integral_K_bump]
      have hle_ab : L * (γ - b) ≤ L * (γ - a) := by nlinarith [hmem.1, hmem.2]
      have hpart1 := integral_eq_Iic_add_Ioi integrable_K_bump (L * (γ - a))
      have hpart2 : ∫ w in Set.Iic (L * (γ - a)), K_bump w =
          (∫ w in Set.Iic (L * (γ - b)), K_bump w) + ∫ w in Set.Ioc (L * (γ - b)) (L * (γ - a)), K_bump w := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
              integrable_K_bump.integrableOn integrable_K_bump.integrableOn,
            Set.Iic_union_Ioc_eq_Iic hle_ab]
      rw [integral_Iic_eq_integral_Iio (μ := volume)] at hpart1
      rw [integral_Iic_eq_integral_Iio (μ := volume), integral_Iic_eq_integral_Iio (μ := volume)] at hpart2
      linarith
    have hleft : ∫ w in Set.Iio (L * (γ - b)), K_bump w ≤
        (Real.pi * C_K_bump / 2) / (1 + (L * (γ - b)) ^ 2) := by
      have h := integral_K_bump_Iio_le (mul_nonneg hL.le (sub_nonneg.mpr hmem.2))
      have hneg : -(L * (b - γ)) = L * (γ - b) := by ring
      have hsq : (L * (b - γ)) ^ 2 = (L * (γ - b)) ^ 2 := by ring
      rwa [hneg, hsq] at h
    have hright : ∫ w in Set.Ioi (L * (γ - a)), K_bump w ≤
        (Real.pi * C_K_bump / 2) / (1 + (L * (γ - a)) ^ 2) :=
      integral_K_bump_Ioi_le (mul_nonneg hL.le (sub_nonneg.mpr hmem.1.le))
    dsimp only [edge]; linarith
  · rw [Set.indicator_of_notMem hmem]
    refine ⟨?_, by linarith⟩
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hmem
    rcases hmem with hle_a | hgt_b
    · have hle_Iic : ∫ w in Set.Ioc (L * (γ - b)) (L * (γ - a)), K_bump w ≤
          ∫ w in Set.Iic (L * (γ - a)), K_bump w :=
        setIntegral_mono_set integrable_K_bump.integrableOn (ae_of_all _ K_bump_nonneg)
          (Eventually.of_forall fun w hw => hw.2)
      rw [integral_Iic_eq_integral_Iio] at hle_Iic
      have htail := integral_K_bump_Iio_le (mul_nonneg hL.le (sub_nonneg.mpr hle_a))
      have hneg : -(L * (a - γ)) = L * (γ - a) := by ring
      have hsq : (L * (a - γ)) ^ 2 = (L * (γ - a)) ^ 2 := by ring
      rw [hneg, hsq] at htail
      dsimp only [edge]
      have : 0 ≤ C_edge_ccm * ccG (1 / L) (2 / L) L (γ - b) := mul_nonneg C_edge_ccm_pos.le hcc_b_nn
      linarith
    · have hle_Ioi : ∫ w in Set.Ioc (L * (γ - b)) (L * (γ - a)), K_bump w ≤
          ∫ w in Set.Ioi (L * (γ - b)), K_bump w :=
        setIntegral_mono_set integrable_K_bump.integrableOn (ae_of_all _ K_bump_nonneg)
          (Eventually.of_forall fun w hw => hw.1)
      have htail := integral_K_bump_Ioi_le (mul_nonneg hL.le (sub_nonneg.mpr hgt_b.le))
      dsimp only [edge]
      have : 0 ≤ C_edge_ccm * ccG (1 / L) (2 / L) L (γ - a) := mul_nonneg C_edge_ccm_pos.le hcc_a_nn
      linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `integral_G_conv` and `ccm_majorant_minorant_sandwich` at `L = 1, a = 0, b = 1, γ = 1/2`. -/
example :
    ∫ v : ℝ, G_conv 1 (1 / 2) v = 1 ∧
    (1 : ℝ) ≤ G_conv 1 (1 / 2) (1 / 2 - 1 / 2) +
      C_edge_ccm * (ccG (1 / 1) (2 / 1) 1 (1 / 2 - 0) + ccG (1 / 1) (2 / 1) 1 (1 / 2 - 1)) := by
  refine ⟨by simpa using integral_G_conv (L := 1) (r₀ := 1 / 2) one_pos (by norm_num), ?_⟩
  have h := (ccm_majorant_minorant_sandwich (L := 1) (a := 0) (b := 1) one_pos zero_le_one (1 / 2)).2
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [Set.indicator_of_mem hmem] at h
  simpa using h

end MultiscaleBulk.Bulk
