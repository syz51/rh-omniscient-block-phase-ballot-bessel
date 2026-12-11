/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_ParsevalPart1

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Short-Interval Parseval (Part 1b: Gaussian-Smoothed Plancherel)

Proves `gauss_box_l2_le_fourier`:
`∫ v : ℝ, ‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log n - v) : ℂ)‖ ^ 2 ≤
  (1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) *
    ‖∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

lemma continuous_sum_finset {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integrable_sum_finset {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_sum_finset {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def gaussDirSum (S : Finset ℕ) (c : ℕ → ℂ) (σ v : ℝ) : ℂ :=
  ∑ n ∈ S, c n * (gaussKer σ (Real.log (n : ℝ) - v) : ℂ)

private noncomputable def fourierDirSum (S : Finset ℕ) (c : ℕ → ℂ) (ξ : ℝ) : ℂ :=
  ∑ n ∈ S, c n * (n : ℂ) ^ (-(2 * Real.pi * ξ : ℝ) * I)

private lemma continuous_gaussDirSum (S : Finset ℕ) (c : ℕ → ℂ) (σ : ℝ) :
    Continuous (gaussDirSum S c σ) :=
  continuous_sum_finset S fun _ _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_gaussKer σ).comp (continuous_const.sub continuous_id)))

private lemma integrable_gaussDirSum {S : Finset ℕ} (c : ℕ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussDirSum S c σ) := by
  unfold gaussDirSum
  refine integrable_sum_finset S fun n _ => ?_
  have hfun : (fun v : ℝ => c n * (gaussKer σ (Real.log (n : ℝ) - v) : ℂ)) =
      (fun v : ℝ => c n * (gaussKer σ (v - Real.log (n : ℝ)) : ℂ)) := by
    funext v; rw [← gaussKer_even]; congr 3; ring
  rw [hfun]
  exact ((integrable_gaussKer hσ).comp_sub_right (Real.log (n : ℝ))).ofReal.const_mul _

private lemma norm_gaussDirSum_le (S : Finset ℕ) (c : ℕ → ℂ) {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    ‖gaussDirSum S c σ v‖ ≤ ∑ n ∈ S, ‖c n‖ * (1 / σ) := by
  unfold gaussDirSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKer_nonneg hσ _)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold gaussKer
  have hexp : Real.exp (-Real.pi * ((Real.log (n : ℝ) - v) / σ) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ((Real.log (n : ℝ) - v) / σ)])
  nlinarith [one_div_pos.mpr hσ]

private lemma norm_fourierDirSum_le {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (c : ℕ → ℂ) (ξ : ℝ) :
    ‖fourierDirSum S c ξ‖ ≤ ∑ n ∈ S, ‖c n‖ := by
  unfold fourierDirSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hS n hn; omega)
  have hunit : ‖(n : ℂ) ^ (-(2 * Real.pi * ξ : ℝ) * I)‖ = 1 := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := hS n hn; omega)),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
      show ((Real.log (n : ℝ) : ℂ) * (-(2 * Real.pi * ξ : ℝ) * I)) =
        ((-(Real.log (n : ℝ) * (2 * Real.pi * ξ)) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hunit, mul_one]

private lemma boxGaussDirSum_eq_integral (S : Finset ℕ) (c : ℕ → ℂ) {δ σ : ℝ} (v : ℝ) :
    ∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ) =
      ((1 / δ : ℝ) : ℂ) * ∫ s in Set.Icc (0 : ℝ) δ, gaussDirSum S c σ (v + s) := by
  have hint_n : ∀ n ∈ S, IntegrableOn (fun s : ℝ => c n * (gaussKer σ (Real.log (n : ℝ) - (v + s)) : ℂ)) (Set.Icc 0 δ) :=
    fun n _ => (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_gaussKer σ).comp (continuous_const.sub (continuous_const.add continuous_id))))).integrableOn_Icc
  unfold gaussDirSum
  rw [integral_sum_finset S hint_n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold boxGaussKer
  have hio : ∫ s in Set.Icc (0 : ℝ) δ, (gaussKer σ (Real.log (n : ℝ) - (v + s)) : ℂ) =
      ((∫ s in Set.Icc (0 : ℝ) δ, gaussKer σ (Real.log (n : ℝ) - (v + s)) : ℝ) : ℂ) := integral_ofReal
  rw [Complex.ofReal_mul, integral_const_mul, hio]
  have harg : ∀ s : ℝ, Real.log (n : ℝ) - (v + s) = Real.log (n : ℝ) - v - s := fun s => by ring
  simp_rw [harg]; ring

/-- Step 1: Inner `v`-integral evaluated via Gaussian Fourier transform. -/
private lemma gauss_box_inner_fourier {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (c : ℕ → ℂ)
    {σ : ℝ} (hσ : 0 < σ) (s₁ s₂ : ℝ) :
    ∫ v : ℝ, gaussDirSum S c σ (v + s₁) * starRingEnd ℂ (gaussDirSum S c σ (v + s₂)) =
      ∫ ξ : ℝ, (Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((s₁ - s₂ : ℝ) : ℂ) * (ξ : ℂ)) *
        ((‖fourierDirSum S c ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hprod_G : ∀ v : ℝ, gaussDirSum S c σ (v + s₁) * starRingEnd ℂ (gaussDirSum S c σ (v + s₂)) =
      ∑ n ∈ S, ∑ m ∈ S, (c n * starRingEnd ℂ (c m)) *
        ((gaussKer σ (v - (Real.log (n : ℝ) - s₁)) * gaussKer σ (v - (Real.log (m : ℝ) - s₂)) : ℝ) : ℂ) := fun v => by
    unfold gaussDirSum; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    have h1 : gaussKer σ (Real.log (n : ℝ) - (v + s₁)) = gaussKer σ (v - (Real.log (n : ℝ) - s₁)) := by
      rw [← gaussKer_even]; congr 1; ring
    have h2 : gaussKer σ (Real.log (m : ℝ) - (v + s₂)) = gaussKer σ (v - (Real.log (m : ℝ) - s₂)) := by
      rw [← gaussKer_even]; congr 1; ring
    rw [h1, h2]; ring
  have hint_nm : ∀ n ∈ S, ∀ m ∈ S, Integrable (fun v : ℝ => (c n * starRingEnd ℂ (c m)) *
      ((gaussKer σ (v - (Real.log (n : ℝ) - s₁)) * gaussKer σ (v - (Real.log (m : ℝ) - s₂)) : ℝ) : ℂ)) := fun n _ m _ => by
    have hbd : ∀ v : ℝ, ‖(gaussKer σ (v - (Real.log (n : ℝ) - s₁)) * gaussKer σ (v - (Real.log (m : ℝ) - s₂)) : ℝ)‖ ≤
        (1 / σ) * gaussKer σ (v - (Real.log (n : ℝ) - s₁)) := fun v => by
      rw [Real.norm_of_nonneg (mul_nonneg (gaussKer_nonneg hσ _) (gaussKer_nonneg hσ _)), mul_comm (1 / σ)]
      refine mul_le_mul_of_nonneg_left ?_ (gaussKer_nonneg hσ _)
      unfold gaussKer
      have hexp : Real.exp (-Real.pi * ((v - (Real.log (m : ℝ) - s₂)) / σ) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ((v - (Real.log (m : ℝ) - s₂)) / σ)])
      nlinarith [one_div_pos.mpr hσ]
    have hcont_r : Continuous (fun v : ℝ => gaussKer σ (v - (Real.log (n : ℝ) - s₁)) *
        gaussKer σ (v - (Real.log (m : ℝ) - s₂))) :=
      ((continuous_gaussKer σ).comp (continuous_id.sub continuous_const)).mul
        ((continuous_gaussKer σ).comp (continuous_id.sub continuous_const))
    have hint_real : Integrable (fun v : ℝ => gaussKer σ (v - (Real.log (n : ℝ) - s₁)) *
        gaussKer σ (v - (Real.log (m : ℝ) - s₂))) :=
      Integrable.mono' (((integrable_gaussKer hσ).comp_sub_right _).const_mul (1 / σ))
        hcont_r.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
    exact hint_real.ofReal.const_mul _
  simp_rw [hprod_G]
  rw [integral_sum_finset S (fun n hn => integrable_sum_finset S fun m hm => hint_nm n hn m hm)]
  have hsum1 : ∑ n ∈ S, ∫ v : ℝ, ∑ m ∈ S, (c n * starRingEnd ℂ (c m)) *
        ((gaussKer σ (v - (Real.log (n : ℝ) - s₁)) * gaussKer σ (v - (Real.log (m : ℝ) - s₂)) : ℝ) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S, (c n * starRingEnd ℂ (c m)) *
        ∫ ξ : ℝ, (Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * I * (((Real.log (m : ℝ) - s₂) - (Real.log (n : ℝ) - s₁) : ℝ) : ℂ) * (ξ : ℂ)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_sum_finset S fun m hm => hint_nm n hn m hm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hio : ∫ v : ℝ, ((gaussKer σ (v - (Real.log (n : ℝ) - s₁)) * gaussKer σ (v - (Real.log (m : ℝ) - s₂)) : ℝ) : ℂ) =
        ((∫ v : ℝ, gaussKer σ (v - (Real.log (n : ℝ) - s₁)) * gaussKer σ (v - (Real.log (m : ℝ) - s₂)) : ℝ) : ℂ) := integral_ofReal
    rw [integral_const_mul, hio, integral_gaussKer_mul_eq_fourier hσ]
  rw [hsum1]
  have hint_ξ : ∀ n ∈ S, ∀ m ∈ S, Integrable (fun ξ : ℝ => (c n * starRingEnd ℂ (c m)) *
      ((Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * I * (((Real.log (m : ℝ) - s₂) - (Real.log (n : ℝ) - s₁) : ℝ) : ℂ) * (ξ : ℂ)))) := fun n _ m _ => by
    have hcont_ξ : Continuous (fun ξ : ℝ => (c n * starRingEnd ℂ (c m)) *
        ((Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * I * (((Real.log (m : ℝ) - s₂) - (Real.log (n : ℝ) - s₁) : ℝ) : ℂ) * (ξ : ℂ)))) := by
      fun_prop
    refine Integrable.mono' ((integrable_exp_neg_mul_sq (show 0 < 2 * Real.pi * σ ^ 2 by positivity)).const_mul ‖c n * starRingEnd ℂ (c m)‖)
      hcont_ξ.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul (Real.exp _ : ℂ), Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hunit : ‖Complex.exp (2 * Real.pi * I * (((Real.log (m : ℝ) - s₂) - (Real.log (n : ℝ) - s₁) : ℝ) : ℂ) * (ξ : ℂ))‖ = 1 := by
      rw [show 2 * Real.pi * I * (((Real.log (m : ℝ) - s₂) - (Real.log (n : ℝ) - s₁) : ℝ) : ℂ) * (ξ : ℂ) =
        (((2 * Real.pi * ((Real.log (m : ℝ) - s₂) - (Real.log (n : ℝ) - s₁)) * ξ : ℝ) : ℂ) * I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hunit, mul_one, show -2 * Real.pi * σ ^ 2 * ξ ^ 2 = -(2 * Real.pi * σ ^ 2) * ξ ^ 2 by ring]
  have hpull' : ∑ n ∈ S, ∑ m ∈ S, (c n * starRingEnd ℂ (c m)) *
        ∫ ξ : ℝ, (Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * I * (((Real.log (m : ℝ) - s₂) - (Real.log (n : ℝ) - s₁) : ℝ) : ℂ) * (ξ : ℂ)) =
      ∫ ξ : ℝ, ∑ n ∈ S, ∑ m ∈ S, (c n * starRingEnd ℂ (c m)) *
        ((Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * I * (((Real.log (m : ℝ) - s₂) - (Real.log (n : ℝ) - s₁) : ℝ) : ℂ) * (ξ : ℂ))) := by
    calc _ = ∑ n ∈ S, ∑ m ∈ S, ∫ ξ : ℝ, (c n * starRingEnd ℂ (c m)) *
              ((Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
                Complex.exp (2 * Real.pi * I * (((Real.log (m : ℝ) - s₂) - (Real.log (n : ℝ) - s₁) : ℝ) : ℂ) * (ξ : ℂ))) :=
            Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => (integral_const_mul _ _).symm
      _ = ∑ n ∈ S, ∫ ξ : ℝ, ∑ m ∈ S, (c n * starRingEnd ℂ (c m)) *
            ((Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
              Complex.exp (2 * Real.pi * I * (((Real.log (m : ℝ) - s₂) - (Real.log (n : ℝ) - s₁) : ℝ) : ℂ) * (ξ : ℂ))) :=
            Finset.sum_congr rfl fun n hn => (integral_sum_finset S fun m hm => hint_ξ n hn m hm).symm
      _ = _ := (integral_sum_finset S fun n hn => integrable_sum_finset S fun m hm => hint_ξ n hn m hm).symm
  rw [hpull']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hnormF : ((‖fourierDirSum S c ξ‖ ^ 2 : ℝ) : ℂ) = fourierDirSum S c ξ * starRingEnd ℂ (fourierDirSum S c ξ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnormF]; unfold fourierDirSum
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hS n hn; omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := hS m hm; omega)
  have hcn : (n : ℂ) ^ (-(2 * Real.pi * ξ : ℝ) * I) = Complex.exp (-(2 * Real.pi * Real.log (n : ℝ) * ξ : ℝ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := hS n hn; omega)),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    congr 1; push_cast; ring
  have hcm : starRingEnd ℂ ((m : ℂ) ^ (-(2 * Real.pi * ξ : ℝ) * I)) =
      Complex.exp ((2 * Real.pi * Real.log (m : ℝ) * ξ : ℝ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := hS m hm; omega)),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le, ← Complex.exp_conj]
    congr 1; simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [map_mul, hcn, hcm]
  have hexp_mul : Complex.exp (2 * Real.pi * I * (((Real.log (m : ℝ) - s₂) - (Real.log (n : ℝ) - s₁) : ℝ) : ℂ) * (ξ : ℂ)) =
      Complex.exp (2 * Real.pi * I * ((s₁ - s₂ : ℝ) : ℂ) * (ξ : ℂ)) *
      Complex.exp (-(2 * Real.pi * Real.log (n : ℝ) * ξ : ℝ) * I) *
      Complex.exp ((2 * Real.pi * Real.log (m : ℝ) * ξ : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_mul]; ring

/-- 2D Fubini swap over `(v, s₂) ∈ ℝ × [0, δ]` for fixed `s₁`. -/
private lemma gauss_box_swap_s2 (S : Finset ℕ) (c : ℕ → ℂ) {δ σ : ℝ} (hσ : 0 < σ) (s₁ : ℝ) :
    ∫ v : ℝ, ∫ s₂ in Set.Icc (0 : ℝ) δ, gaussDirSum S c σ (v + s₁) * starRingEnd ℂ (gaussDirSum S c σ (v + s₂)) =
      ∫ s₂ in Set.Icc (0 : ℝ) δ, ∫ v : ℝ, gaussDirSum S c σ (v + s₁) * starRingEnd ℂ (gaussDirSum S c σ (v + s₂)) := by
  set C_G : ℝ := ∑ n ∈ S, ‖c n‖ * (1 / σ)
  have hG_le : ∀ v : ℝ, ‖gaussDirSum S c σ v‖ ≤ C_G := norm_gaussDirSum_le S c hσ
  have hG_cont : Continuous (gaussDirSum S c σ) := continuous_gaussDirSum S c σ
  have hG_int : Integrable (gaussDirSum S c σ) := integrable_gaussDirSum c hσ
  have hcont : Continuous (fun p : ℝ × ℝ => gaussDirSum S c σ (p.1 + s₁) * starRingEnd ℂ (gaussDirSum S c σ (p.1 + p.2))) :=
    (hG_cont.comp (continuous_fst.add continuous_const)).mul
      (Complex.continuous_conj.comp (hG_cont.comp (continuous_fst.add continuous_snd)))
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) δ)) :=
    isFiniteMeasure_restrict.mpr (measure_Icc_lt_top.ne)
  have hint : Integrable (fun p : ℝ × ℝ => gaussDirSum S c σ (p.1 + s₁) * starRingEnd ℂ (gaussDirSum S c σ (p.1 + p.2)))
      (volume.prod (volume.restrict (Set.Icc (0 : ℝ) δ))) := by
    refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun s₂ => ?_
      exact Integrable.mono' (hG_int.norm.comp_add_right s₁ |>.const_mul C_G)
        (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by
          rw [norm_mul, Complex.norm_conj, mul_comm]; exact mul_le_mul_of_nonneg_right (hG_le _) (norm_nonneg _))
    · refine Integrable.mono' (integrable_const (C_G * ∫ v : ℝ, ‖gaussDirSum S c σ v‖))
        hcont.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable (Filter.Eventually.of_forall fun s₂ => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc _ ≤ ∫ v : ℝ, C_G * ‖gaussDirSum S c σ (v + s₁)‖ :=
            integral_mono (Integrable.mono' (hG_int.norm.comp_add_right s₁ |>.const_mul C_G)
              (hcont.comp (continuous_id.prodMk continuous_const)).norm.aestronglyMeasurable
              (Filter.Eventually.of_forall fun v => by
                dsimp only [Function.comp_apply, id_eq]
                rw [norm_norm, norm_mul, Complex.norm_conj, mul_comm]; exact mul_le_mul_of_nonneg_right (hG_le _) (norm_nonneg _)))
              (hG_int.norm.comp_add_right s₁ |>.const_mul C_G) fun v => by
                dsimp only [Function.comp_apply, id_eq]
                rw [norm_mul, Complex.norm_conj, mul_comm]; exact mul_le_mul_of_nonneg_right (hG_le _) (norm_nonneg _)
        _ = C_G * ∫ v : ℝ, ‖gaussDirSum S c σ v‖ := by
            rw [integral_const_mul, integral_add_right_eq_self (fun v : ℝ => ‖gaussDirSum S c σ v‖) s₁]
  exact MeasureTheory.integral_integral_swap hint

/-- 2D Fubini swap over `(v, s₁) ∈ ℝ × [0, δ]` for `G(v + s₁) * ∫ s₂ ∈ [0, δ], conj(G(v + s₂))`. -/
private lemma gauss_box_swap_s1 (S : Finset ℕ) (c : ℕ → ℂ) {δ σ : ℝ} (hσ : 0 < σ) :
    ∫ v : ℝ, ∫ s₁ in Set.Icc (0 : ℝ) δ,
        gaussDirSum S c σ (v + s₁) * (∫ s₂ in Set.Icc (0 : ℝ) δ, starRingEnd ℂ (gaussDirSum S c σ (v + s₂))) =
      ∫ s₁ in Set.Icc (0 : ℝ) δ, ∫ v : ℝ,
        gaussDirSum S c σ (v + s₁) * (∫ s₂ in Set.Icc (0 : ℝ) δ, starRingEnd ℂ (gaussDirSum S c σ (v + s₂))) := by
  set C_G : ℝ := ∑ n ∈ S, ‖c n‖ * (1 / σ)
  have hG_le : ∀ v : ℝ, ‖gaussDirSum S c σ v‖ ≤ C_G := norm_gaussDirSum_le S c hσ
  have hG_cont : Continuous (gaussDirSum S c σ) := continuous_gaussDirSum S c σ
  have hG_int : Integrable (gaussDirSum S c σ) := integrable_gaussDirSum c hσ
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) δ)) :=
    isFiniteMeasure_restrict.mpr (measure_Icc_lt_top.ne)
  let H : ℝ → ℂ := fun v => ∫ s₂ in Set.Icc (0 : ℝ) δ, starRingEnd ℂ (gaussDirSum S c σ (v + s₂))
  have hH_cont : Continuous H :=
    MeasureTheory.continuous_of_dominated (bound := fun _ => C_G)
      (fun v => (Complex.continuous_conj.comp (hG_cont.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
      (fun v => Filter.Eventually.of_forall fun s₂ => by rw [Complex.norm_conj]; exact hG_le _)
      (integrable_const C_G)
      (Filter.Eventually.of_forall fun s₂ => Complex.continuous_conj.comp (hG_cont.comp (continuous_id.add continuous_const)))
  set B_H : ℝ := (volume (Set.Icc (0 : ℝ) δ)).toReal * C_G
  have hH_le : ∀ v : ℝ, ‖H v‖ ≤ B_H := fun v => by
    dsimp only [H, B_H]
    calc _ ≤ ∫ s₂ in Set.Icc (0 : ℝ) δ, ‖starRingEnd ℂ (gaussDirSum S c σ (v + s₂))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _s₂ in Set.Icc (0 : ℝ) δ, C_G :=
          setIntegral_mono_on (Complex.continuous_conj.comp (hG_cont.comp (continuous_const.add continuous_id))).norm.integrableOn_Icc
            (integrable_const C_G) measurableSet_Icc fun s₂ _ => by rw [Complex.norm_conj]; exact hG_le _
      _ = (volume (Set.Icc (0 : ℝ) δ)).toReal * C_G := by simp [Measure.real_def]
  have hcont : Continuous (fun p : ℝ × ℝ => gaussDirSum S c σ (p.1 + p.2) * H p.1) :=
    (hG_cont.comp (continuous_fst.add continuous_snd)).mul (hH_cont.comp continuous_fst)
  have hint : Integrable (fun p : ℝ × ℝ => gaussDirSum S c σ (p.1 + p.2) * H p.1)
      (volume.prod (volume.restrict (Set.Icc (0 : ℝ) δ))) := by
    refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun s₁ => ?_
      exact Integrable.mono' (hG_int.norm.comp_add_right s₁ |>.const_mul B_H)
        (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by
          rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hH_le v) (norm_nonneg _))
    · refine Integrable.mono' (integrable_const (B_H * ∫ v : ℝ, ‖gaussDirSum S c σ v‖))
        hcont.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable (Filter.Eventually.of_forall fun s₁ => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc _ ≤ ∫ v : ℝ, B_H * ‖gaussDirSum S c σ (v + s₁)‖ :=
            integral_mono (Integrable.mono' (hG_int.norm.comp_add_right s₁ |>.const_mul B_H)
              (hcont.comp (continuous_id.prodMk continuous_const)).norm.aestronglyMeasurable
              (Filter.Eventually.of_forall fun v => by
                dsimp only [Function.comp_apply, id_eq]
                rw [norm_norm, norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hH_le v) (norm_nonneg _)))
              (hG_int.norm.comp_add_right s₁ |>.const_mul B_H) fun v => by
                dsimp only [Function.comp_apply, id_eq]
                rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hH_le v) (norm_nonneg _)
        _ = B_H * ∫ v : ℝ, ‖gaussDirSum S c σ v‖ := by
            rw [integral_const_mul, integral_add_right_eq_self (fun v : ℝ => ‖gaussDirSum S c σ v‖) s₁]
  exact MeasureTheory.integral_integral_swap hint

/-- Pointwise expansion of `‖∑ c_n boxGaussKer‖²` as an iterated `[0, δ]` integral. -/
private lemma norm_sq_boxGaussDirSum_eq (S : Finset ℕ) (c : ℕ → ℂ) (δ σ v : ℝ) :
    ((‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ((1 / δ ^ 2 : ℝ) : ℂ) * ∫ s₁ in Set.Icc (0 : ℝ) δ,
        gaussDirSum S c σ (v + s₁) * (∫ s₂ in Set.Icc (0 : ℝ) δ, starRingEnd ℂ (gaussDirSum S c σ (v + s₂))) := by
  rw [boxGaussDirSum_eq_integral, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  have hmul : ∫ s₁ in Set.Icc (0 : ℝ) δ, gaussDirSum S c σ (v + s₁) *
        ∫ s₂ in Set.Icc (0 : ℝ) δ, starRingEnd ℂ (gaussDirSum S c σ (v + s₂)) =
      (∫ s₁ in Set.Icc (0 : ℝ) δ, gaussDirSum S c σ (v + s₁)) *
        (∫ s₂ in Set.Icc (0 : ℝ) δ, starRingEnd ℂ (gaussDirSum S c σ (v + s₂))) :=
    integral_mul_const _ _
  calc (((1 / δ : ℝ) : ℂ) * ∫ s in Set.Icc (0 : ℝ) δ, gaussDirSum S c σ (v + s)) *
        (((1 / δ : ℝ) : ℂ) * ∫ x in Set.Icc (0 : ℝ) δ, starRingEnd ℂ (gaussDirSum S c σ (v + x)))
      = ((1 / δ ^ 2 : ℝ) : ℂ) * ((∫ s₁ in Set.Icc (0 : ℝ) δ, gaussDirSum S c σ (v + s₁)) *
          (∫ s₂ in Set.Icc (0 : ℝ) δ, starRingEnd ℂ (gaussDirSum S c σ (v + s₂)))) := by push_cast; ring
    _ = _ := by rw [← hmul]

/-- Step 2: Fubini swap expressing the L² boxcar integral as a double `[0, δ]²` integral of the inner integral. -/
private lemma gauss_box_l2_fubini (S : Finset ℕ) (c : ℕ → ℂ) {δ σ : ℝ} (hσ : 0 < σ) :
    ((∫ v : ℝ, ‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ((1 / δ ^ 2 : ℝ) : ℂ) * ∫ s₁ in Set.Icc (0 : ℝ) δ, ∫ s₂ in Set.Icc (0 : ℝ) δ,
        ∫ v : ℝ, gaussDirSum S c σ (v + s₁) * starRingEnd ℂ (gaussDirSum S c σ (v + s₂)) := by
  have hio : ((∫ v : ℝ, ‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∫ v : ℝ, ((‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)‖ ^ 2 : ℝ) : ℂ) := integral_ofReal.symm
  rw [hio]
  simp_rw [norm_sq_boxGaussDirSum_eq S c δ σ]
  rw [integral_const_mul, gauss_box_swap_s1 S c hσ]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s₁ _ => ?_
  have hpull : ∀ v : ℝ, gaussDirSum S c σ (v + s₁) *
        (∫ s₂ in Set.Icc (0 : ℝ) δ, starRingEnd ℂ (gaussDirSum S c σ (v + s₂))) =
      ∫ s₂ in Set.Icc (0 : ℝ) δ, gaussDirSum S c σ (v + s₁) * starRingEnd ℂ (gaussDirSum S c σ (v + s₂)) :=
    fun v => (integral_const_mul _ _).symm
  simp_rw [hpull]
  exact gauss_box_swap_s2 S c hσ s₁

/-- **Gaussian-Smoothed Boxcar Parseval Inequality (`gauss_box_l2_le_fourier`):**
For any finite `S ⊆ {n | 1 ≤ n}`, any `c : ℕ → ℂ`, and any `δ, σ > 0`:
`∫ v : ℝ, ‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log n - v) : ℂ)‖ ^ 2 ≤
  (1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) *
    ‖∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2`. -/
theorem gauss_box_l2_le_fourier {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (c : ℕ → ℂ)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    ∫ v : ℝ, ‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)‖ ^ 2 ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) *
        ‖∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
  set C_F : ℝ := ∑ n ∈ S, ‖c n‖
  have hF_le : ∀ ξ : ℝ, ‖fourierDirSum S c ξ‖ ≤ C_F := norm_fourierDirSum_le hS c
  have hF_cont : Continuous (fourierDirSum S c) :=
    continuous_sum_finset S fun n hn => by
      refine continuous_const.mul ?_
      exact Continuous.cpow continuous_const (by fun_prop)
        (fun _ => Or.inl (by simp only [Complex.natCast_re]; exact Nat.cast_pos.mpr (by have := hS n hn; omega)))
  have hint_expF : Integrable (fun ξ : ℝ => Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) * C_F ^ 2) := by
    have hfun : (fun ξ : ℝ => Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) * C_F ^ 2) =
        fun ξ : ℝ => Real.exp (-(2 * Real.pi * σ ^ 2) * ξ ^ 2) * C_F ^ 2 := by
      funext ξ; congr 2; ring
    rw [hfun]
    exact (integrable_exp_neg_mul_sq (show 0 < 2 * Real.pi * σ ^ 2 by positivity)).mul_const (C_F ^ 2)
  have hint_expF_sq : Integrable (fun ξ : ℝ => Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) * ‖fourierDirSum S c ξ‖ ^ 2) :=
    Integrable.mono' hint_expF
      ((Continuous.mul (by fun_prop) (hF_cont.norm.pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF_le ξ) 2) (Real.exp_pos _).le)
  let K : ℝ × ℝ → ℂ := fun p =>
    ∫ v : ℝ, gaussDirSum S c σ (v + p.1) * starRingEnd ℂ (gaussDirSum S c σ (v + p.2))
  have hK_eq : ∀ s₁ s₂ : ℝ, K (s₁, s₂) =
      ∫ ξ : ℝ, (Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((s₁ - s₂ : ℝ) : ℂ) * (ξ : ℂ)) *
        ((‖fourierDirSum S c ξ‖ ^ 2 : ℝ) : ℂ) :=
    fun s₁ s₂ => gauss_box_inner_fourier hS c hσ s₁ s₂
  have hK_cont : Continuous K := by
    have hfun : K = fun p : ℝ × ℝ => ∫ ξ : ℝ, (Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((p.1 - p.2 : ℝ) : ℂ) * (ξ : ℂ)) *
        ((‖fourierDirSum S c ξ‖ ^ 2 : ℝ) : ℂ) := funext fun p => hK_eq p.1 p.2
    rw [hfun]
    refine MeasureTheory.continuous_of_dominated
      (bound := fun ξ => Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) * C_F ^ 2) ?_ ?_ hint_expF ?_
    · intro p
      exact ((Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp (hF_cont.norm.pow 2)))).aestronglyMeasurable
    · intro p; refine Filter.Eventually.of_forall fun ξ => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (sq_nonneg _)]
      have hu : ‖Complex.exp (2 * Real.pi * I * ((p.1 - p.2 : ℝ) : ℂ) * (ξ : ℂ))‖ = 1 := by
        rw [show 2 * Real.pi * I * ((p.1 - p.2 : ℝ) : ℂ) * (ξ : ℂ) = (((2 * Real.pi * (p.1 - p.2) * ξ : ℝ) : ℂ) * I) by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hu, mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF_le ξ) 2) (Real.exp_pos _).le
    · refine Filter.Eventually.of_forall fun ξ => by fun_prop
  have hK_le : ∀ s₁ s₂ : ℝ, ‖K (s₁, s₂)‖ ≤ ∫ ξ : ℝ, Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) * ‖fourierDirSum S c ξ‖ ^ 2 := fun s₁ s₂ => by
    rw [hK_eq s₁ s₂]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint_expF_sq (Filter.Eventually.of_forall fun ξ => ?_))
    dsimp only
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (sq_nonneg _)]
    have hu : ‖Complex.exp (2 * Real.pi * I * ((s₁ - s₂ : ℝ) : ℂ) * (ξ : ℂ))‖ = 1 := by
      rw [show 2 * Real.pi * I * ((s₁ - s₂ : ℝ) : ℂ) * (ξ : ℂ) = (((2 * Real.pi * (s₁ - s₂) * ξ : ℝ) : ℂ) * I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hu, mul_one]
  have hcont_outer1 : Continuous (fun s₁ : ℝ => ∫ s₂ in Set.Icc (0 : ℝ) δ, K (s₁, s₂)) :=
    MeasureTheory.continuous_of_dominated
      (bound := fun _ => ∫ ξ : ℝ, Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) * ‖fourierDirSum S c ξ‖ ^ 2)
      (fun s₁ => (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun s₁ => Filter.Eventually.of_forall fun s₂ => hK_le s₁ s₂)
      (integrable_const _) (Filter.Eventually.of_forall fun s₂ => hK_cont.comp (continuous_id.prodMk continuous_const))
  have hcont_outer2 : Continuous (fun s₁ : ℝ => ∫ s₂ in Set.Icc (0 : ℝ) δ, ‖K (s₁, s₂)‖) :=
    MeasureTheory.continuous_of_dominated
      (bound := fun _ => ∫ ξ : ℝ, Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) * ‖fourierDirSum S c ξ‖ ^ 2)
      (fun s₁ => (hK_cont.comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable)
      (fun s₁ => Filter.Eventually.of_forall fun s₂ => by rw [norm_norm]; exact hK_le s₁ s₂)
      (integrable_const _) (Filter.Eventually.of_forall fun s₂ => (hK_cont.comp (continuous_id.prodMk continuous_const)).norm)
  have hre := congrArg Complex.re (gauss_box_l2_fubini S c hσ (δ := δ))
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre
  have hRHS_bd : ∫ v : ℝ, ‖∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)‖ ^ 2 ≤
      ∫ ξ : ℝ, Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) * ‖fourierDirSum S c ξ‖ ^ 2 := by
    rw [hre]
    have hstep : (∫ s₁ in Set.Icc (0 : ℝ) δ, ∫ s₂ in Set.Icc (0 : ℝ) δ, K (s₁, s₂)).re ≤
        ∫ _s₁ in Set.Icc (0 : ℝ) δ, ∫ _s₂ in Set.Icc (0 : ℝ) δ,
          ∫ ξ : ℝ, Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) * ‖fourierDirSum S c ξ‖ ^ 2 :=
      calc _ ≤ ‖∫ s₁ in Set.Icc (0 : ℝ) δ, ∫ s₂ in Set.Icc (0 : ℝ) δ, K (s₁, s₂)‖ := Complex.re_le_norm _
        _ ≤ ∫ s₁ in Set.Icc (0 : ℝ) δ, ‖∫ s₂ in Set.Icc (0 : ℝ) δ, K (s₁, s₂)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s₁ in Set.Icc (0 : ℝ) δ, ∫ s₂ in Set.Icc (0 : ℝ) δ, ‖K (s₁, s₂)‖ :=
            setIntegral_mono_on hcont_outer1.norm.integrableOn_Icc hcont_outer2.integrableOn_Icc measurableSet_Icc
              fun s₁ _ => norm_integral_le_integral_norm _
        _ ≤ _ := setIntegral_mono_on hcont_outer2.integrableOn_Icc (integrable_const _) measurableSet_Icc fun s₁ _ =>
              setIntegral_mono_on ((hK_cont.comp (continuous_const.prodMk continuous_id)).norm.integrableOn_Icc)
                (integrable_const _) measurableSet_Icc fun s₂ _ => hK_le s₁ s₂
    have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 1 / δ ^ 2 by positivity)
    refine hmul.trans_eq ?_
    simp only [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
    field_simp [hδ.ne']
  refine hRHS_bd.trans_eq ?_
  have hchg := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ => Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) * ‖∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2)
    (2 * Real.pi)
  have hinv : |(2 * Real.pi)⁻¹| = 1 / (2 * Real.pi) := by
    rw [abs_of_pos (inv_pos.mpr (by positivity)), one_div]
  rw [hinv, smul_eq_mul] at hchg
  have hpt : ∀ ξ : ℝ, Real.exp (-2 * Real.pi * σ ^ 2 * ξ ^ 2) * ‖fourierDirSum S c ξ‖ ^ 2 =
      Real.exp (-(σ ^ 2 / (2 * Real.pi)) * (2 * Real.pi * ξ) ^ 2) *
        ‖∑ n ∈ S, c n * (n : ℂ) ^ (-((2 * Real.pi * ξ : ℝ) : ℂ) * I)‖ ^ 2 := fun ξ => by
    unfold fourierDirSum; congr 2; field_simp [Real.pi_ne_zero]
  simp_rw [hpt]; exact hchg

/-- Non-vacuity witness for `T3D_MR_ParsevalPart1b`. -/
example :
    ∫ v : ℝ, ‖∑ n ∈ ({1} : Finset ℕ), (1 : ℂ) * (boxGaussKer 1 1 (Real.log (n : ℝ) - v) : ℂ)‖ ^ 2 ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-(1 ^ 2 / (2 * Real.pi)) * t ^ 2) *
        ‖∑ n ∈ ({1} : Finset ℕ), (1 : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 :=
  gauss_box_l2_le_fourier (fun _ h => by simp at h; omega) (fun _ => 1) zero_lt_one zero_lt_one

end HardGapBarrier1.ShellLowerBound
