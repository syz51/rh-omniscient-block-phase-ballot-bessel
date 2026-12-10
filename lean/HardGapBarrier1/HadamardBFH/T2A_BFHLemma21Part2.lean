/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HadamardBFH.T2A_BFHLemma21Part1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Track 2A — Archimedean Remainder & Carneiro–Chandee / `BFH` Lem. 2.1 (`T2A_BFHLemma21Part2`)

Completes the Carneiro–Chandee / `BFH` (`2610.27591v1` Lem. 2.1) explicit prime-sum upper bound on
`log ‖ζ(1/2 + β + i t)‖⁻¹` directly from `RiemannHypothesis` (100% pure Mathlib, zero `sorry`):
1. `archimedean_ccG_integral_le`: splits `|t - r| ≤ t / 2` vs `|t - r| > t / 2` using
   `integral_ccG_div_two_pi`, `Zeta23.gammaFacts.stirling`, and `abs_gammaBracket_le` to prove
   `(1 / (2π)) ∫ ccG β (3/2) L (t - r) * gammaBracket r dr ≤ ccK0 β (3/2) L 0 * log (t / (2π)) + C_arch`.
2. `bfh_lemma21`: for any `lam_min > 0`, there exists `C_BFH > 0` such that under `RiemannHypothesis`,
   for all `t ≥ 12`, `2 ≤ x ≤ t`, `0 < β ≤ 3 / 2`, and `lam_min ≤ β * log x`:
   `log ‖ζ(1/2 + β + i t)‖⁻¹ ≤ -∑_{2 ≤ n ≤ ⌊x⌋} (Λ n / log n) w_{β log x}(log n / log x) cos(t log n) / √n + (log (t / (2π)) / log x) * log (1 / (1 - x^{-β})) + C_BFH`.
-/

set_option autoImplicit false

open scoped BigOperators Pointwise
open Complex MeasureTheory Set Filter Topology

namespace HardGapBarrier1.HadamardBFH

noncomputable section

/-! ## 1. Elementary Integral Helpers for the Archimedean Remainder -/

private lemma integral_inv_sq_add_le {β R : ℝ} (hβ : 0 < β) :
    ∫ v in (-R)..R, 1 / (β ^ 2 + v ^ 2) ≤ Real.pi / β := by
  have hderiv : ∀ v ∈ Set.uIcc (-R) R,
      HasDerivAt (fun y : ℝ => (1 / β) * Real.arctan (y / β)) (1 / (β ^ 2 + v ^ 2)) v := by
    intro v _
    have h1 : HasDerivAt (fun y : ℝ => y / β) (1 / β) v := by
      simpa [one_div] using (hasDerivAt_id v).div_const β
    have h2 : HasDerivAt (fun y : ℝ => Real.arctan (y / β)) ((1 + (v / β) ^ 2)⁻¹ * (1 / β)) v := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (v / β)).comp v h1
    convert h2.const_mul (1 / β) using 1
    field_simp [hβ.ne', (by positivity : (0 : ℝ) < β ^ 2 + v ^ 2).ne']
  have hcont : Continuous (fun v : ℝ => 1 / (β ^ 2 + v ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2))
      fun v => (by positivity : (0 : ℝ) < β ^ 2 + v ^ 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-R) R)]
  have h1 : Real.arctan (R / β) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have h2 : -(Real.pi / 2) < Real.arctan (-R / β) := Real.neg_pi_div_two_lt_arctan _
  have hdiff : Real.arctan (R / β) - Real.arctan (-R / β) ≤ Real.pi := by linarith
  have hrew : (1 / β) * Real.arctan (R / β) - (1 / β) * Real.arctan (-R / β) =
      (1 / β) * (Real.arctan (R / β) - Real.arctan (-R / β)) := by ring
  rw [hrew, show Real.pi / β = (1 / β) * Real.pi by ring]
  exact mul_le_mul_of_nonneg_left hdiff (by positivity)

private lemma integral_abs_div_sq_add_eq {β R : ℝ} (hβ : 0 < β) (hR : 0 ≤ R) :
    ∫ v in (-R)..R, |v| / (β ^ 2 + v ^ 2) = Real.log ((β ^ 2 + R ^ 2) / β ^ 2) := by
  have hcont : Continuous (fun v : ℝ => |v| / (β ^ 2 + v ^ 2)) :=
    continuous_abs.div (continuous_const.add (continuous_id.pow 2))
      fun v => (by positivity : (0 : ℝ) < β ^ 2 + v ^ 2).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
  have hleft : ∫ v in (-R)..(0 : ℝ), |v| / (β ^ 2 + v ^ 2) =
      ∫ v in (0 : ℝ)..R, |v| / (β ^ 2 + v ^ 2) := by
    have h := intervalIntegral.integral_comp_neg (fun v : ℝ => |v| / (β ^ 2 + v ^ 2)) (a := -R) (b := 0)
    simp only [neg_zero, neg_neg] at h
    rw [← h]; refine intervalIntegral.integral_congr fun v _ => by simp [abs_neg]
  rw [hleft, ← two_mul]
  have hpos_int : ∫ v in (0 : ℝ)..R, |v| / (β ^ 2 + v ^ 2) =
      ∫ v in (0 : ℝ)..R, v / (β ^ 2 + v ^ 2) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hR] at hv
    rw [abs_of_nonneg hv.1]
  rw [hpos_int]
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log (β ^ 2 + y ^ 2)) (v / (β ^ 2 + v ^ 2)) v := by
    intro v _
    have hsq : HasDerivAt (fun y : ℝ => β ^ 2 + y ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).const_add (β ^ 2)
    convert (hsq.log (by positivity : (0 : ℝ) < β ^ 2 + v ^ 2).ne').const_mul (1 / 2 : ℝ) using 1
    ring
  have hcont2 : Continuous (fun v : ℝ => v / (β ^ 2 + v ^ 2)) :=
    continuous_id.div (continuous_const.add (continuous_id.pow 2))
      fun v => (by positivity : (0 : ℝ) < β ^ 2 + v ^ 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont2.intervalIntegrable 0 R)]
  simp only [zero_pow two_ne_zero, add_zero]
  rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
  ring

private lemma abs_log_one_sub_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |Real.log (1 - s)| ≤ 2 * |s| := by
  have hlo : 1 / 2 ≤ 1 - s := by linarith [(abs_le.mp hs).2]
  have hpos : 0 < 1 - s := by linarith
  rw [abs_le]; constructor
  · have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
    rw [one_div, Real.log_inv] at h1
    have h2 : (1 - s)⁻¹ - 1 = s / (1 - s) := by field_simp [hpos.ne']; ring
    rw [h2] at h1
    have h3 : s / (1 - s) ≤ |s| / (1 / 2) :=
      div_le_div₀ (abs_nonneg s) (le_abs_self s) (by norm_num) hlo
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hpos
    linarith [neg_abs_le s, abs_nonneg s]

private lemma ccG_le_lam_min_div {lam_min β L v : ℝ} (hlam : 0 < lam_min)
    (hβ : 0 < β) (hβ32 : β ≤ 3 / 2) (hL : 0 < L) (hβL : lam_min ≤ β * L) :
    ccG β (3 / 2) L v ≤
      ((Real.cosh lam_min + 1) / (Real.cosh lam_min - 1)) * (2 / (β ^ 2 + v ^ 2)) := by
  have h1 := ccG_le_inv_sq (v := v) hβ hβ32 hL
  have hcosh_mono : Real.cosh lam_min ≤ Real.cosh (β * L) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have h2 : Real.exp (β * L) - Real.exp lam_min ≥ 0 := sub_nonneg.mpr (Real.exp_le_exp.mpr hβL)
    have h3 : Real.exp (-lam_min) - Real.exp (-(β * L)) =
        Real.exp (-lam_min - β * L) * (Real.exp (β * L) - Real.exp lam_min) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; congr 1 <;> congr 1 <;> ring
    have h4 : Real.exp (-lam_min - β * L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h5 : Real.exp (-lam_min) - Real.exp (-(β * L)) ≤ Real.exp (β * L) - Real.exp lam_min := by
      rw [h3]; exact mul_le_of_le_one_left h2 h4
    linarith
  have hd1 : 0 < Real.cosh lam_min - 1 := cosh_sub_one_pos hlam
  have hd2 : 0 < Real.cosh (β * L) - 1 := cosh_sub_one_pos (mul_pos hβ hL)
  have hfac : (Real.cosh (β * L) + 1) / (Real.cosh (β * L) - 1) ≤
      (Real.cosh lam_min + 1) / (Real.cosh lam_min - 1) := by
    rw [div_le_div_iff₀ hd2 hd1]; nlinarith
  have hnum : ((3 / 2 : ℝ) ^ 2 - β ^ 2) / (2 * (β ^ 2 + v ^ 2)) ≤ 2 / (β ^ 2 + v ^ 2) := by
    have hden : 0 < β ^ 2 + v ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) hden]
    nlinarith [sq_nonneg β]
  have hnum_nn : 0 ≤ ((3 / 2 : ℝ) ^ 2 - β ^ 2) / (2 * (β ^ 2 + v ^ 2)) :=
    div_nonneg (by nlinarith) (by positivity)
  exact le_trans h1 (mul_le_mul hfac hnum hnum_nn (div_nonneg (by linarith [Real.cosh_pos lam_min]) hd1.le))

private lemma ccG_integrable_and_gb {lam_min t β L : ℝ} (hlam : 0 < lam_min)
    (hβ : 0 < β) (hβ32 : β ≤ 3 / 2) (hL : 0 < L) (hβL : lam_min ≤ β * L) :
    Integrable (fun r : ℝ => ccG β (3 / 2) L (t - r)) ∧
    Integrable (fun r : ℝ => ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r) := by
  set K_fac : ℝ := (Real.cosh lam_min + 1) / (Real.cosh lam_min - 1)
  have hK_pos : 0 < K_fac := div_pos (by linarith [Real.cosh_pos lam_min]) (cosh_sub_one_pos hlam)
  have hG_bd : ∀ v : ℝ, ccG β (3 / 2) L v ≤ K_fac * (2 / (β ^ 2 + v ^ 2)) :=
    fun v => ccG_le_lam_min_div hlam hβ hβ32 hL hβL
  have hG_cont : Continuous (fun v : ℝ => ccG β (3 / 2) L v) := by
    have hk_cont : Continuous (ccModK β (3 / 2) L 0) :=
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).mul
        (Complex.continuous_ofReal.comp (ccK0_continuous hβ hβ32 hL))
    have hk_int : Integrable (ccModK β (3 / 2) L 0) :=
      hk_cont.integrable_of_hasCompactSupport (((ccK0_hasCompactSupport hL).comp_left Complex.ofReal_zero).mul_left)
    have hfc : Continuous (fun r : ℝ => Zeta23.paperFT (ccModK β (3 / 2) L 0) (r : ℂ)) := by
      have heq : (fun r : ℝ => Zeta23.paperFT (ccModK β (3 / 2) L 0) (r : ℂ)) =
          fun r => (FourierTransform.fourier (ccModK β (3 / 2) L 0)) (-r / (2 * Real.pi)) := by
        ext r; exact Zeta23.EF.paperFT_ofReal_eq_fourier _ r
      rw [heq]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hk_int).comp
        (continuous_id.neg.div_const _)
    have heq2 : (fun v : ℝ => ccG β (3 / 2) L v) =
        fun v => (Zeta23.paperFT (ccModK β (3 / 2) L 0) ((-v : ℝ) : ℂ)).re := by
      ext v; unfold ccModK; rw [paperFT_ccK0_mod hβ hβ32 hL 0 (-v), zero_sub, neg_neg, Complex.ofReal_re]
    rw [heq2]; exact Complex.continuous_re.comp (hfc.comp continuous_neg)
  have hG_inv1 : ∀ v : ℝ, ccG β (3 / 2) L v ≤ (2 * K_fac * max (1 / β ^ 2) 1) * (1 / (1 + v ^ 2)) := by
    intro v
    have hinv : 1 / (β ^ 2 + v ^ 2) ≤ max (1 / β ^ 2) 1 * (1 / (1 + v ^ 2)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hβ1 : 1 ≤ max (1 / β ^ 2) 1 * β ^ 2 := by
        have := mul_le_mul_of_nonneg_right (le_max_left (1 / β ^ 2) 1) (sq_nonneg β)
        rwa [one_div_mul_cancel (pow_ne_zero 2 hβ.ne')] at this
      have hv1 : v ^ 2 ≤ max (1 / β ^ 2) 1 * v ^ 2 := le_mul_of_one_le_left (sq_nonneg v) (le_max_right _ _)
      linarith
    calc ccG β (3 / 2) L v ≤ K_fac * (2 / (β ^ 2 + v ^ 2)) := hG_bd v
      _ = (2 * K_fac) * (1 / (β ^ 2 + v ^ 2)) := by ring
      _ ≤ (2 * K_fac) * (max (1 / β ^ 2) 1 * (1 / (1 + v ^ 2))) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  have hint_G : Integrable (fun r : ℝ => ccG β (3 / 2) L (t - r)) := by
    have hdom : Integrable (fun r : ℝ => (2 * K_fac * max (1 / β ^ 2) 1) * (1 + (t - r) ^ 2)⁻¹) :=
      (integrable_inv_one_add_sq.comp_sub_left t).const_mul _
    refine hdom.mono' (hG_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ccG_nonneg hβ hβ32 hL), ← one_div]
    exact hG_inv1 (t - r)
  have hcont_gb : Continuous Zeta23.EF.gammaBracket := by
    have heq : Zeta23.EF.gammaBracket = fun r => 2 * Real.pi * Zeta23.mu r := by
      ext r; unfold Zeta23.EF.gammaBracket Zeta23.mu; field_simp [Real.pi_pos.ne']
    rw [heq]; exact continuous_const.mul Zeta23.gammaFacts.smooth.continuous
  have hint_Ggb : Integrable (fun r : ℝ => ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r) := by
    refine ((integrable_inv_add_sq_mul_gammaBracket t).const_mul (2 * K_fac * max (1 / β ^ 2) 1)).mono'
      ((hG_cont.comp (continuous_const.sub continuous_id)).mul hcont_gb).aestronglyMeasurable
      (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ccG_nonneg hβ hβ32 hL)]
    calc ccG β (3 / 2) L (t - r) * |Zeta23.EF.gammaBracket r|
        ≤ (2 * K_fac * max (1 / β ^ 2) 1 * (1 / (1 + (t - r) ^ 2))) * |Zeta23.EF.gammaBracket r| :=
          mul_le_mul_of_nonneg_right (hG_inv1 (t - r)) (abs_nonneg _)
      _ = _ := by ring
  exact ⟨hint_G, hint_Ggb⟩

private lemma archimedean_regionA_le {lam_min C_st t β L : ℝ} (hlam : 0 < lam_min)
    (ht : 12 ≤ t) (hβ : 0 < β) (hβ32 : β ≤ 3 / 2) (hL : 0 < L)
    (hβL : lam_min ≤ β * L) (hβ_ge : lam_min / t ≤ β)
    (hst : ∀ y : ℝ, 1 ≤ |y| → |Zeta23.mu y - (1 / (2 * Real.pi)) * Real.log (|y| / (2 * Real.pi))| ≤ C_st / y ^ 2)
    (hF_int : Integrable (fun v : ℝ => ccG β (3 / 2) L v * |Zeta23.EF.gammaBracket (t - v) - Real.log (t / (2 * Real.pi))|)) :
    (1 / (2 * Real.pi)) * ∫ v in Set.Icc (-(t / 2)) (t / 2),
        ccG β (3 / 2) L v * |Zeta23.EF.gammaBracket (t - v) - Real.log (t / (2 * Real.pi))| ≤
      ((Real.cosh lam_min + 1) / (Real.cosh lam_min - 1)) *
        (10 * |C_st| / lam_min + 4 * Real.log (1 + 1 / lam_min ^ 2) + 16) := by
  set K_fac : ℝ := (Real.cosh lam_min + 1) / (Real.cosh lam_min - 1)
  have hK_pos : 0 < K_fac := div_pos (by linarith [Real.cosh_pos lam_min]) (cosh_sub_one_pos hlam)
  set Lt : ℝ := Real.log (t / (2 * Real.pi))
  set R : ℝ := t / 2
  have hlogt_le_t : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hlog_nn : 0 ≤ Real.log (1 + 1 / lam_min ^ 2) :=
    Real.log_nonneg (by linarith [one_div_pos.mpr (sq_pos_of_pos hlam)])
  have hG_bd : ∀ v : ℝ, ccG β (3 / 2) L v ≤ K_fac * (2 / (β ^ 2 + v ^ 2)) :=
    fun v => ccG_le_lam_min_div hlam hβ hβ32 hL hβL
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by dsimp only [R]; linarith : -R ≤ R)]
  have hpt : ∀ v ∈ Set.Icc (-R) R,
      ccG β (3 / 2) L v * |Zeta23.EF.gammaBracket (t - v) - Lt| ≤
        (2 * K_fac * (8 * Real.pi * |C_st| / t ^ 2)) * (1 / (β ^ 2 + v ^ 2)) +
        (4 * K_fac / t) * (|v| / (β ^ 2 + v ^ 2)) := by
    intro v hv
    have htv_ge : t / 2 ≤ t - v := by dsimp only [R] at hv; linarith [hv.2]
    have htv_pos : 0 < t - v := by linarith
    have hgb_eq : Zeta23.EF.gammaBracket (t - v) = 2 * Real.pi * Zeta23.mu (t - v) := by
      unfold Zeta23.EF.gammaBracket Zeta23.mu; field_simp [Real.pi_pos.ne']
    have hst_v := hst (t - v) (by rw [abs_of_pos htv_pos]; linarith)
    rw [abs_of_pos htv_pos] at hst_v
    have hst_gb : |Zeta23.EF.gammaBracket (t - v) - Real.log ((t - v) / (2 * Real.pi))| ≤
        8 * Real.pi * |C_st| / t ^ 2 := by
      rw [hgb_eq]
      have hrew : 2 * Real.pi * Zeta23.mu (t - v) - Real.log ((t - v) / (2 * Real.pi)) =
          (2 * Real.pi) * (Zeta23.mu (t - v) - (1 / (2 * Real.pi)) * Real.log ((t - v) / (2 * Real.pi))) := by
        field_simp [Real.pi_pos.ne']
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have hsq : (t / 2) ^ 2 ≤ (t - v) ^ 2 := pow_le_pow_left₀ (by linarith) htv_ge 2
      have hdiv : C_st / (t - v) ^ 2 ≤ 4 * |C_st| / t ^ 2 := by
        calc C_st / (t - v) ^ 2 ≤ |C_st| / (t - v) ^ 2 := div_le_div_of_nonneg_right (le_abs_self C_st) (sq_nonneg _)
          _ ≤ |C_st| / (t / 2) ^ 2 := div_le_div_of_nonneg_left (abs_nonneg C_st) (by positivity) hsq
          _ = 4 * |C_st| / t ^ 2 := by field_simp [(by linarith : t ≠ 0)]; ring
      calc 2 * Real.pi * |Zeta23.mu (t - v) - 1 / (2 * Real.pi) * Real.log ((t - v) / (2 * Real.pi))|
          ≤ 2 * Real.pi * (C_st / (t - v) ^ 2) := mul_le_mul_of_nonneg_left hst_v (by positivity)
        _ ≤ 2 * Real.pi * (4 * |C_st| / t ^ 2) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 8 * Real.pi * |C_st| / t ^ 2 := by ring
    have hlog_diff : |Real.log ((t - v) / (2 * Real.pi)) - Lt| ≤ 2 * |v| / t := by
      have hratio : (t - v) / (2 * Real.pi) / (t / (2 * Real.pi)) = 1 - v / t := by
        field_simp [Real.pi_pos.ne', (by linarith : t ≠ 0)]
      have hsub : Real.log ((t - v) / (2 * Real.pi)) - Lt = Real.log (1 - v / t) := by
        dsimp only [Lt]; rw [← Real.log_div (by positivity) (by positivity), hratio]
      rw [hsub]
      have hs : |v / t| ≤ 1 / 2 := by
        dsimp only [R] at hv
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < t), div_le_iff₀ (by linarith : (0 : ℝ) < t)]
        rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
      have h1 := abs_log_one_sub_le hs
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < t)] at h1
      linarith [show 2 * (|v| / t) = 2 * |v| / t by ring]
    have htri : |Zeta23.EF.gammaBracket (t - v) - Lt| ≤ 8 * Real.pi * |C_st| / t ^ 2 + 2 * |v| / t := by
      have := abs_add_le (Zeta23.EF.gammaBracket (t - v) - Real.log ((t - v) / (2 * Real.pi)))
        (Real.log ((t - v) / (2 * Real.pi)) - Lt)
      rw [sub_add_sub_cancel] at this; linarith
    calc ccG β (3 / 2) L v * |Zeta23.EF.gammaBracket (t - v) - Lt|
        ≤ K_fac * (2 / (β ^ 2 + v ^ 2)) * (8 * Real.pi * |C_st| / t ^ 2 + 2 * |v| / t) :=
          mul_le_mul (hG_bd v) htri (abs_nonneg _) (by positivity)
      _ = (2 * K_fac * (8 * Real.pi * |C_st| / t ^ 2)) * (1 / (β ^ 2 + v ^ 2)) +
          (4 * K_fac / t) * (|v| / (β ^ 2 + v ^ 2)) := by ring
  have hint1 : IntervalIntegrable (fun v => (2 * K_fac * (8 * Real.pi * |C_st| / t ^ 2)) * (1 / (β ^ 2 + v ^ 2))) volume (-R) R :=
    (continuous_const.mul (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      fun v => (by positivity : (0 : ℝ) < β ^ 2 + v ^ 2).ne')).intervalIntegrable (-R) R
  have hint2 : IntervalIntegrable (fun v => (4 * K_fac / t) * (|v| / (β ^ 2 + v ^ 2))) volume (-R) R :=
    (continuous_const.mul (continuous_abs.div (continuous_const.add (continuous_id.pow 2))
      fun v => (by positivity : (0 : ℝ) < β ^ 2 + v ^ 2).ne')).intervalIntegrable (-R) R
  have hmono := intervalIntegral.integral_mono_on (by dsimp only [R]; linarith : -R ≤ R)
    (hF_int.intervalIntegrable) (hint1.add hint2) hpt
  rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hi1 := integral_inv_sq_add_le (R := R) hβ
  have hi2 := integral_abs_div_sq_add_eq hβ (by dsimp only [R]; linarith : 0 ≤ R)
  have ht1 : (1 / (2 * Real.pi)) * ((2 * K_fac * (8 * Real.pi * |C_st| / t ^ 2)) * (Real.pi / β)) ≤
      K_fac * (10 * |C_st| / lam_min) := by
    have halg : (1 / (2 * Real.pi)) * ((2 * K_fac * (8 * Real.pi * |C_st| / t ^ 2)) * (Real.pi / β)) =
        K_fac * (8 * Real.pi * |C_st| / (t ^ 2 * β)) := by
      field_simp [Real.pi_pos.ne', hβ.ne', (by linarith : t ≠ 0)]
    rw [halg]
    have hden_ge : lam_min * 12 ≤ t ^ 2 * β := by
      have h1 : lam_min ≤ β * t := (div_le_iff₀ (by linarith : (0 : ℝ) < t)).mp hβ_ge
      have h2 : t * lam_min ≤ t * (β * t) := mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : 12 * lam_min ≤ t * lam_min := mul_le_mul_of_nonneg_right ht hlam.le
      linarith [show t * (β * t) = t ^ 2 * β by ring]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hbound : 8 * Real.pi * |C_st| / (t ^ 2 * β) ≤ 10 * |C_st| / lam_min := by
      rw [div_le_div_iff₀ (by positivity) hlam]
      have h4 : 8 * Real.pi ≤ 32 := by linarith
      have h5 : 8 * Real.pi * |C_st| * lam_min ≤ 32 * |C_st| * lam_min :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (abs_nonneg _)) hlam.le
      have h6 : 10 * |C_st| * (lam_min * 12) ≤ 10 * |C_st| * (t ^ 2 * β) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have h7 : 32 * |C_st| * lam_min ≤ 120 * |C_st| * lam_min :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) hlam.le
      linarith [show 10 * |C_st| * (lam_min * 12) = 120 * |C_st| * lam_min by ring]
    exact mul_le_mul_of_nonneg_left hbound hK_pos.le
  have ht2 : (1 / (2 * Real.pi)) * ((4 * K_fac / t) * Real.log ((β ^ 2 + R ^ 2) / β ^ 2)) ≤
      K_fac * (4 * Real.log (1 + 1 / lam_min ^ 2) + 16) := by
    have harg_le : (β ^ 2 + R ^ 2) / β ^ 2 ≤ (1 + 1 / lam_min ^ 2) * t ^ 4 := by
      have hRβ : R / β ≤ t ^ 2 / lam_min := by
        dsimp only [R]
        have h1 : t / (2 * β) ≤ t / β := div_le_div_of_nonneg_left (by linarith) hβ (by linarith)
        have h2 : t / β ≤ t / (lam_min / t) := div_le_div_of_nonneg_left (by linarith) (by positivity) hβ_ge
        rw [div_div_eq_mul_div, ← sq] at h2
        linarith [show t / 2 / β = t / (2 * β) by ring]
      have hsq : (R / β) ^ 2 ≤ (t ^ 2 / lam_min) ^ 2 := pow_le_pow_left₀ (by positivity) hRβ 2
      have h1 : (β ^ 2 + R ^ 2) / β ^ 2 = 1 + (R / β) ^ 2 := by field_simp [hβ.ne']
      rw [h1]
      have ht4 : (1 : ℝ) ≤ t ^ 4 := by
        have : (1 : ℝ) ≤ t := by linarith
        have h2 := mul_le_mul this this zero_le_one (by linarith)
        have h4 := mul_le_mul h2 h2 (by positivity) (by positivity)
        linarith [show t * t * (t * t) = t ^ 4 by ring]
      have hrew : (t ^ 2 / lam_min) ^ 2 = (1 / lam_min ^ 2) * t ^ 4 := by
        rw [div_pow]; field_simp [hlam.ne']
      rw [hrew] at hsq
      linarith [show (1 + 1 / lam_min ^ 2) * t ^ 4 = t ^ 4 + (1 / lam_min ^ 2) * t ^ 4 by ring]
    have hlog_le : Real.log ((β ^ 2 + R ^ 2) / β ^ 2) ≤ Real.log (1 + 1 / lam_min ^ 2) + 4 * Real.log t := by
      calc Real.log ((β ^ 2 + R ^ 2) / β ^ 2)
          ≤ Real.log ((1 + 1 / lam_min ^ 2) * t ^ 4) := Real.log_le_log (by positivity) harg_le
        _ = Real.log (1 + 1 / lam_min ^ 2) + Real.log (t ^ 4) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (1 + 1 / lam_min ^ 2) + 4 * Real.log t := by rw [Real.log_pow]; push_cast; ring
    have hdiv_t : Real.log ((β ^ 2 + R ^ 2) / β ^ 2) / t ≤ Real.log (1 + 1 / lam_min ^ 2) + 4 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : Real.log (1 + 1 / lam_min ^ 2) ≤ Real.log (1 + 1 / lam_min ^ 2) * t :=
        le_mul_of_one_le_right hlog_nn (by linarith)
      linarith
    have hcoeff : (1 / (2 * Real.pi)) * (4 * K_fac / t) * Real.log ((β ^ 2 + R ^ 2) / β ^ 2) =
        (2 / Real.pi) * K_fac * (Real.log ((β ^ 2 + R ^ 2) / β ^ 2) / t) := by
      field_simp [Real.pi_pos.ne', (by linarith : t ≠ 0)]; ring
    have h2pi_le : 2 / Real.pi ≤ 4 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hlog_pos : 0 ≤ Real.log ((β ^ 2 + R ^ 2) / β ^ 2) / t :=
      div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [sq_nonneg R]))) (by linarith)
    calc (1 / (2 * Real.pi)) * ((4 * K_fac / t) * Real.log ((β ^ 2 + R ^ 2) / β ^ 2))
        = (2 / Real.pi) * K_fac * (Real.log ((β ^ 2 + R ^ 2) / β ^ 2) / t) := by rw [← mul_assoc, hcoeff]
      _ ≤ 4 * K_fac * (Real.log (1 + 1 / lam_min ^ 2) + 4) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h2pi_le hK_pos.le) hdiv_t hlog_pos (by positivity)
      _ = K_fac * (4 * Real.log (1 + 1 / lam_min ^ 2) + 16) := by ring
  have hstep1 : ∫ v in (-R)..R, ccG β (3 / 2) L v * |Zeta23.EF.gammaBracket (t - v) - Lt| ≤
      (2 * K_fac * (8 * Real.pi * |C_st| / t ^ 2)) * (Real.pi / β) +
      (4 * K_fac / t) * Real.log ((β ^ 2 + R ^ 2) / β ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hi1 (by positivity : 0 ≤ 2 * K_fac * (8 * Real.pi * |C_st| / t ^ 2))
    rw [hi2] at hmono; linarith
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ 1 / (2 * Real.pi))
  rw [mul_add] at hstep2; linarith

/-! ## 2. Archimedean Gamma Integral Upper Bound -/

/-- **Archimedean Integral Bound:** For any `lam_min > 0`, there exists `C_arch > 0` such that
for all `t ≥ 12`, `2 ≤ x ≤ t`, `0 < β ≤ 3 / 2`, and `lam_min ≤ β * log x`:
`(1 / (2π)) * ∫ r, ccG β (3/2) (log x) (t - r) * gammaBracket r ≤ ccK0 β (3/2) (log x) 0 * log(t/(2π)) + C_arch`. -/
theorem archimedean_ccG_integral_le {lam_min : ℝ} (hlam : 0 < lam_min) :
    ∃ C_arch : ℝ, 0 < C_arch ∧
      ∀ {t x β : ℝ}, 12 ≤ t → 2 ≤ x → x ≤ t → 0 < β → β ≤ 3 / 2 → lam_min ≤ β * Real.log x →
        (1 / (2 * Real.pi)) * ∫ r : ℝ, ccG β (3 / 2) (Real.log x) (t - r) * Zeta23.EF.gammaBracket r ≤
          ccK0 β (3 / 2) (Real.log x) 0 * Real.log (t / (2 * Real.pi)) + C_arch := by
  obtain ⟨C_st, hst⟩ := Zeta23.gammaFacts.stirling
  obtain ⟨C_Γ, hC_Γ, hgb⟩ := abs_gammaBracket_le
  set K_fac : ℝ := (Real.cosh lam_min + 1) / (Real.cosh lam_min - 1)
  have hK_pos : 0 < K_fac := div_pos (by linarith [Real.cosh_pos lam_min]) (cosh_sub_one_pos hlam)
  set C_arch : ℝ :=
    K_fac * (10 * |C_st| / lam_min + 4 * Real.log (1 + 1 / lam_min ^ 2) + 20 + 20 * C_Γ) + 1
  have hlog_nn : 0 ≤ Real.log (1 + 1 / lam_min ^ 2) := Real.log_nonneg (by linarith [one_div_pos.mpr (sq_pos_of_pos hlam)])
  refine ⟨C_arch, by positivity, fun {t x β} ht hx hxt hβ hβ32 hβL => ?_⟩
  set L : ℝ := Real.log x
  have hL : 0 < L := Real.log_pos (by linarith)
  have hL_le : L ≤ Real.log t := Real.log_le_log (by linarith) hxt
  have hlogt_le_t : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hβ_ge : lam_min / t ≤ β := by
    rw [div_le_iff₀ (by linarith)]
    calc lam_min ≤ β * L := hβL
      _ ≤ β * t := mul_le_mul_of_nonneg_left (le_trans hL_le hlogt_le_t) hβ.le
  have hG_bd : ∀ v : ℝ, ccG β (3 / 2) L v ≤ K_fac * (2 / (β ^ 2 + v ^ 2)) :=
    fun v => ccG_le_lam_min_div hlam hβ hβ32 hL hβL
  obtain ⟨hint_G, hint_Ggb⟩ := ccG_integrable_and_gb (t := t) hlam hβ hβ32 hL hβL
  set Lt : ℝ := Real.log (t / (2 * Real.pi))
  have hmain_eq : (1 / (2 * Real.pi)) * (∫ r : ℝ, ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r) -
      ccK0 β (3 / 2) L 0 * Lt =
      (1 / (2 * Real.pi)) * ∫ v : ℝ, ccG β (3 / 2) L v * (Zeta23.EF.gammaBracket (t - v) - Lt) := by
    rw [← integral_ccG_div_two_pi hβ hβ32 hL t, mul_assoc, ← MeasureTheory.integral_mul_const, ← mul_sub]
    have hint_sub : (∫ r : ℝ, ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r) -
        (∫ r : ℝ, ccG β (3 / 2) L (t - r) * Lt) =
        ∫ r : ℝ, ccG β (3 / 2) L (t - r) * (Zeta23.EF.gammaBracket r - Lt) := by
      rw [← MeasureTheory.integral_sub hint_Ggb (hint_G.mul_const Lt)]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun r => by ring)
    rw [hint_sub]
    refine congrArg ((1 / (2 * Real.pi)) * ·) ?_
    have hsub := MeasureTheory.integral_sub_left_eq_self
      (fun v : ℝ => ccG β (3 / 2) L v * (Zeta23.EF.gammaBracket (t - v) - Lt)) volume t
    simpa only [sub_sub_cancel] using hsub
  let F : ℝ → ℝ := fun v => ccG β (3 / 2) L v * |Zeta23.EF.gammaBracket (t - v) - Lt|
  have hF_int : Integrable F := by
    have h1 : Integrable (fun v : ℝ => ccG β (3 / 2) L v * (Zeta23.EF.gammaBracket (t - v) - Lt)) := by
      have h0 := (hint_Ggb.sub (hint_G.mul_const Lt)).comp_sub_left t
      exact h0.congr (ae_of_all _ fun v => by simp [sub_sub_cancel]; ring)
    exact h1.norm.congr (ae_of_all _ fun v => by
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ccG_nonneg hβ hβ32 hL)])
  have hle_F : (1 / (2 * Real.pi)) * ∫ v : ℝ, ccG β (3 / 2) L v * (Zeta23.EF.gammaBracket (t - v) - Lt) ≤
      (1 / (2 * Real.pi)) * ∫ v : ℝ, F v := by
    refine mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono ?_ hF_int fun v => ?_) (by positivity)
    · have h0 := (hint_Ggb.sub (hint_G.mul_const Lt)).comp_sub_left t
      exact h0.congr (ae_of_all _ fun v => by simp [sub_sub_cancel]; ring)
    · exact mul_le_mul_of_nonneg_left (le_abs_self _) (ccG_nonneg hβ hβ32 hL)
  set R : ℝ := t / 2
  have hR_ge6 : 6 ≤ R := by dsimp only [R]; linarith
  have hF_split : ∫ v : ℝ, F v = (∫ v in Set.Icc (-R) R, F v) +
      (∫ v in Set.Ioi R, F v) + (∫ v in Set.Iio (-R), F v) := by
    have hdisj1 : Disjoint (Set.Icc (-R) R) (Set.Ioi R) :=
      Set.disjoint_left.mpr fun v h1 h2 => not_lt_of_ge h1.2 h2
    have hdisj2 : Disjoint (Set.Icc (-R) R ∪ Set.Ioi R) (Set.Iio (-R)) :=
      Set.disjoint_left.mpr fun v h1 h2 => by
        rw [Set.mem_Iio] at h2
        rcases h1 with h | h
        · rw [Set.mem_Icc] at h; linarith [h.1, h2]
        · rw [Set.mem_Ioi] at h; linarith [h, h2, hR_ge6]
    have hunion : (Set.Icc (-R) R ∪ Set.Ioi R) ∪ Set.Iio (-R) = Set.univ := by
      ext v; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, Set.mem_univ, iff_true]
      rcases lt_or_ge v (-R) with h | h
      · exact Or.inr h
      · rcases le_or_gt v R with h2 | h2
        · exact Or.inl (Or.inl ⟨h, h2⟩)
        · exact Or.inl (Or.inr h2)
    rw [← MeasureTheory.setIntegral_univ, ← hunion,
        MeasureTheory.setIntegral_union hdisj2 measurableSet_Iio (hF_int.integrableOn) (hF_int.integrableOn),
        MeasureTheory.setIntegral_union hdisj1 measurableSet_Ioi (hF_int.integrableOn) (hF_int.integrableOn)]
  have hRegA : (1 / (2 * Real.pi)) * ∫ v in Set.Icc (-R) R, F v ≤
      K_fac * (10 * |C_st| / lam_min + 4 * Real.log (1 + 1 / lam_min ^ 2) + 16) :=
    archimedean_regionA_le hlam ht hβ hβ32 hL hβL hβ_ge hst hF_int
  -- Region B: `{v > R}` and `{v < -R}`
  have hTail : ∀ v : ℝ, R < |v| →
      F v ≤ (2 * K_fac * (3 * (C_Γ + 1) * t)) * (|v| ^ (-2 : ℝ)) +
            (2 * K_fac * C_Γ) * (|v| ^ (-3 / 2 : ℝ)) := by
    intro v hv
    have hv_pos : 0 < |v| := by linarith
    have hG_v : ccG β (3 / 2) L v ≤ 2 * K_fac / v ^ 2 := by
      calc ccG β (3 / 2) L v ≤ K_fac * (2 / (β ^ 2 + v ^ 2)) := hG_bd v
        _ ≤ K_fac * (2 / v ^ 2) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num) (by rw [← sq_abs]; positivity) (by linarith [sq_nonneg β]))
            hK_pos.le
        _ = 2 * K_fac / v ^ 2 := by ring
    have hgb_tv : |Zeta23.EF.gammaBracket (t - v) - Lt| ≤ 3 * (C_Γ + 1) * t + C_Γ * Real.sqrt |v| := by
      have h1 := hgb (t - v)
      have hsqrt_tri : Real.sqrt |t - v| ≤ Real.sqrt t + Real.sqrt |v| := by
        have ha : |t - v| ≤ t + |v| := by
          calc |t - v| ≤ |t| + |v| := abs_sub t v
            _ = t + |v| := by rw [abs_of_pos (by linarith)]
        calc Real.sqrt |t - v| ≤ Real.sqrt (t + |v|) := Real.sqrt_le_sqrt ha
          _ ≤ Real.sqrt t + Real.sqrt |v| := by
              rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt t + Real.sqrt |v|)]
              apply Real.sqrt_le_sqrt
              have hsq1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
              have hsq2 : Real.sqrt |v| ^ 2 = |v| := Real.sq_sqrt (abs_nonneg v)
              have hcross : 0 ≤ 2 * Real.sqrt t * Real.sqrt |v| := by positivity
              linarith [show (Real.sqrt t + Real.sqrt |v|) ^ 2 =
                Real.sqrt t ^ 2 + 2 * Real.sqrt t * Real.sqrt |v| + Real.sqrt |v| ^ 2 by ring]
      have hsqrt_t : Real.sqrt t ≤ t := by
        rw [Real.sqrt_le_left (by linarith)]
        have ht1 : (1 : ℝ) ≤ t := by linarith
        rw [sq]; exact le_mul_of_one_le_left (by linarith) ht1
      have hLt_nn : 0 ≤ Lt := Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
      have hLt_le : Lt ≤ t := by
        dsimp only [Lt]
        calc Real.log (t / (2 * Real.pi)) ≤ Real.log t :=
              Real.log_le_log (by positivity) (div_le_self (by linarith) (by linarith [Real.pi_gt_three]))
          _ ≤ t := hlogt_le_t
      have htri : |Zeta23.EF.gammaBracket (t - v) - Lt| ≤ |Zeta23.EF.gammaBracket (t - v)| + Lt := by
        calc |Zeta23.EF.gammaBracket (t - v) - Lt| ≤ |Zeta23.EF.gammaBracket (t - v)| + |Lt| := abs_sub _ _
          _ = |Zeta23.EF.gammaBracket (t - v)| + Lt := by rw [abs_of_nonneg hLt_nn]
      have hC1 : C_Γ * (1 + Real.sqrt |t - v|) ≤ C_Γ * (1 + t + Real.sqrt |v|) :=
        mul_le_mul_of_nonneg_left (by linarith [hsqrt_tri, hsqrt_t]) hC_Γ.le
      have hC2 : C_Γ * (1 + t) ≤ 2 * C_Γ * t := by
        have : 1 + t ≤ 2 * t := by linarith
        calc C_Γ * (1 + t) ≤ C_Γ * (2 * t) := mul_le_mul_of_nonneg_left this hC_Γ.le
          _ = 2 * C_Γ * t := by ring
      have hC3 : 2 * C_Γ * t + t ≤ 3 * (C_Γ + 1) * t := by
        have : 0 ≤ C_Γ * t := mul_nonneg hC_Γ.le (by linarith)
        have : 0 ≤ 2 * t := by linarith
        linarith [show 3 * (C_Γ + 1) * t = 3 * C_Γ * t + 3 * t by ring]
      linarith [htri, h1, hC1, hC2, hC3, hLt_le,
        show C_Γ * (1 + t + Real.sqrt |v|) = C_Γ * (1 + t) + C_Γ * Real.sqrt |v| by ring]
    have hpow2 : 1 / v ^ 2 = |v| ^ (-2 : ℝ) := by
      rw [← sq_abs, Real.rpow_neg hv_pos.le, show |v| ^ (2 : ℝ) = |v| ^ 2 by norm_cast, one_div]
    have hpow32 : Real.sqrt |v| / v ^ 2 = |v| ^ (-3 / 2 : ℝ) := by
      rw [← sq_abs, Real.sqrt_eq_rpow, show |v| ^ 2 = |v| ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hv_pos]
      norm_num
    calc F v ≤ (2 * K_fac / v ^ 2) * (3 * (C_Γ + 1) * t + C_Γ * Real.sqrt |v|) :=
          mul_le_mul hG_v hgb_tv (abs_nonneg _) (by positivity)
      _ = (2 * K_fac * (3 * (C_Γ + 1) * t)) * (1 / v ^ 2) + (2 * K_fac * C_Γ) * (Real.sqrt |v| / v ^ 2) := by ring
      _ = _ := by rw [hpow2, hpow32]
  have hTail_gen : ∀ g : ℝ → ℝ, IntegrableOn g (Set.Ioi R) volume →
      (∀ v ∈ Set.Ioi R, g v ≤ 2 * K_fac * (3 * (C_Γ + 1) * t) * v ^ (-2 : ℝ) +
        2 * K_fac * C_Γ * v ^ (-3 / 2 : ℝ)) →
      ∫ v in Set.Ioi R, g v ≤ 2 * K_fac * (6 * (C_Γ + 1) + 2 * C_Γ) := by
    intro g hg_int hg_bd
    have hi2 : IntegrableOn (fun v : ℝ => v ^ (-2 : ℝ)) (Set.Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
    have hi32 : IntegrableOn (fun v : ℝ => v ^ (-3 / 2 : ℝ)) (Set.Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
    have hmono := MeasureTheory.setIntegral_mono_on hg_int
      ((hi2.const_mul (2 * K_fac * (3 * (C_Γ + 1) * t))).add (hi32.const_mul (2 * K_fac * C_Γ)))
      measurableSet_Ioi hg_bd
    have hrhs_eq : ∫ v in Set.Ioi R,
          ((fun x => 2 * K_fac * (3 * (C_Γ + 1) * t) * x ^ (-2 : ℝ)) +
            fun x => 2 * K_fac * C_Γ * x ^ (-3 / 2 : ℝ)) v =
        2 * K_fac * (3 * (C_Γ + 1) * t) * (∫ v in Set.Ioi R, v ^ (-2 : ℝ)) +
        2 * K_fac * C_Γ * (∫ v in Set.Ioi R, v ^ (-3 / 2 : ℝ)) := by
      simp only [Pi.add_apply]
      rw [MeasureTheory.integral_add (hi2.const_mul _) (hi32.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [hrhs_eq, integral_Ioi_rpow_of_lt (by norm_num) (by linarith),
        integral_Ioi_rpow_of_lt (by norm_num) (by linarith)] at hmono
    have heval1 : -R ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = 2 / t := by
      norm_num; rw [Real.rpow_neg_one]; dsimp only [R]; field_simp [(by linarith : t ≠ 0)]
    have heval2 : -R ^ ((-3 / 2 : ℝ) + 1) / ((-3 / 2 : ℝ) + 1) ≤ 2 := by
      norm_num
      have h1 : R ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
      linarith
    rw [heval1] at hmono
    have ht1 : 2 * K_fac * (3 * (C_Γ + 1) * t) * (2 / t) = 2 * K_fac * (6 * (C_Γ + 1)) := by
      field_simp [(by linarith : t ≠ 0)]; ring
    have ht2 : 2 * K_fac * C_Γ * (-R ^ ((-3 / 2 : ℝ) + 1) / ((-3 / 2 : ℝ) + 1)) ≤ 2 * K_fac * (2 * C_Γ) := by
      have := mul_le_mul_of_nonneg_left heval2 (by positivity : 0 ≤ 2 * K_fac * C_Γ)
      linarith
    linarith
  have hInt_Ioi : ∫ v in Set.Ioi R, F v ≤ 2 * K_fac * (6 * (C_Γ + 1) + 2 * C_Γ) :=
    hTail_gen F hF_int.integrableOn fun v hv => by
      rw [Set.mem_Ioi] at hv
      have hvp : 0 < v := by linarith
      simpa [abs_of_pos hvp] using hTail v (by rwa [abs_of_pos hvp])
  have hInt_Iio : ∫ v in Set.Iio (-R), F v ≤ 2 * K_fac * (6 * (C_Γ + 1) + 2 * C_Γ) := by
    have hcomp : ∫ v in Set.Iio (-R), F v = ∫ v in Set.Ioi R, F (-v) := by
      have hneg := MeasureTheory.integral_neg_eq_self (fun v => Set.indicator (Set.Iio (-R)) F v) volume
      rw [MeasureTheory.integral_indicator measurableSet_Iio] at hneg
      have hind : (fun v => Set.indicator (Set.Iio (-R)) F (-v)) = Set.indicator (Set.Ioi R) (fun v => F (-v)) := by
        ext v; simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi]
        by_cases h1 : -v < -R
        · have h2 : R < v := by linarith
          simp only [h1, h2, ite_true]
        · have h2 : ¬ R < v := by linarith
          simp only [h1, h2, ite_false]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi] at hneg
      exact hneg.symm
    rw [hcomp]
    exact hTail_gen (fun v => F (-v)) (hF_int.comp_neg).integrableOn fun v hv => by
      rw [Set.mem_Ioi] at hv
      have hvp : 0 < v := by linarith
      simpa [abs_neg, abs_of_pos hvp] using hTail (-v) (by rwa [abs_neg, abs_of_pos hvp])
  have hTail_tot : (1 / (2 * Real.pi)) * (∫ v in Set.Ioi R, F v) +
      (1 / (2 * Real.pi)) * (∫ v in Set.Iio (-R), F v) ≤ K_fac * (4 + 20 * C_Γ) := by
    have h1 : (1 / (2 * Real.pi)) * ((∫ v in Set.Ioi R, F v) + (∫ v in Set.Iio (-R), F v)) ≤
        (1 / 6) * (4 * K_fac * (6 * (C_Γ + 1) + 2 * C_Γ)) := by
      have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hinv : 1 / (2 * Real.pi) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) h2pi
      have hsum_nn : 0 ≤ (∫ v in Set.Ioi R, F v) + (∫ v in Set.Iio (-R), F v) :=
        add_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v _ => mul_nonneg (ccG_nonneg hβ hβ32 hL) (abs_nonneg _))
          (MeasureTheory.setIntegral_nonneg measurableSet_Iio fun v _ => mul_nonneg (ccG_nonneg hβ hβ32 hL) (abs_nonneg _))
      have hsum_le : (∫ v in Set.Ioi R, F v) + (∫ v in Set.Iio (-R), F v) ≤
          4 * K_fac * (6 * (C_Γ + 1) + 2 * C_Γ) := by linarith
      exact mul_le_mul hinv hsum_le hsum_nn (by norm_num)
    have h2 : (1 / 6 : ℝ) * (4 * K_fac * (6 * (C_Γ + 1) + 2 * C_Γ)) ≤ K_fac * (4 + 20 * C_Γ) := by
      have hlin : (4 + (16 / 3 : ℝ) * C_Γ) ≤ 4 + 20 * C_Γ := by linarith [hC_Γ]
      calc (1 / 6 : ℝ) * (4 * K_fac * (6 * (C_Γ + 1) + 2 * C_Γ))
          = K_fac * (4 + (16 / 3 : ℝ) * C_Γ) := by ring
        _ ≤ K_fac * (4 + 20 * C_Γ) := mul_le_mul_of_nonneg_left hlin hK_pos.le
    linarith
  have htot : (1 / (2 * Real.pi)) * ∫ v : ℝ, F v ≤ C_arch := by
    rw [hF_split, mul_add, mul_add]
    dsimp only [C_arch]
    linarith [hRegA, hTail_tot]
  have hgoal : (1 / (2 * Real.pi)) * ∫ r : ℝ, ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r ≤
      ccK0 β (3 / 2) L 0 * Lt + C_arch := by
    linarith [hmain_eq, hle_F, htot]
  exact hgoal

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `archimedean_ccG_integral_le` instantiates cleanly at `lam_min = 1 / 2`. -/
example : ∃ C_arch : ℝ, 0 < C_arch ∧
    ∀ {t x β : ℝ}, 12 ≤ t → 2 ≤ x → x ≤ t → 0 < β → β ≤ 3 / 2 → (1 / 2 : ℝ) ≤ β * Real.log x →
      (1 / (2 * Real.pi)) * ∫ r : ℝ, ccG β (3 / 2) (Real.log x) (t - r) * Zeta23.EF.gammaBracket r ≤
        ccK0 β (3 / 2) (Real.log x) 0 * Real.log (t / (2 * Real.pi)) + C_arch :=
  archimedean_ccG_integral_le (by norm_num)

end HardGapBarrier1.HadamardBFH
