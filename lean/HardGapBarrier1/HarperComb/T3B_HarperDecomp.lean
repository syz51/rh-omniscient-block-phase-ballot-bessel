/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart3

/-!
# Track 3B — Holomorphic Harper Continuous `I_{-k}` & Discrete Gonek–Hejhal `J_{-k}` (`T3B_HarperDecomp`)

Headline module 2 of Track 3B (100% pure Mathlib, `0` `sorry`, `0` custom axioms):
1. `hardgap_harper_I_neg_E_gap`: sharp `E_gap` continuous negative `2k`-th moment for ALL `k > 0`,
   `δ_gap ∈ (0, 1/2]`, `0 ≤ α ≤ 1/2`, `T₀ ≥ exp(exp 2) + 1`.
2. `hardgap_harper_I_neg_bound`: sharp continuous negative `2k`-th moment `I_neg k α T₀ ≤ C_k *
   (min (log T₀) (1 / α)) ^ (k ^ 2)` on `c / log T₀ ≤ α ≤ 1 / 2` with `T₀ ≥ exp(exp 2) + 1`
   independent of `k`, `c`, `δ_gap`.
3. `hardgap_harper_J_neg_bound`: sharp discrete Gonek–Hejhal moment `J_neg k T₀ ≤ C_k * T₀ *
   (log T₀) ^ ((k - 1) ^ 2)` for ALL `k > 0`, `δ_gap ∈ (0, 1/2]`, `T₀ ≥ harperT0Min` (independent
   of `k`, `δ_gap`, `c`, `M`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Headline Theorem 1: Continuous `E_gap` Negative Moment (`0 ≤ α ≤ 1/2`) -/

/-- **Hard-Gap Continuous `E_gap` Negative `2k`-th Moment (including `α = 0`):**
For ALL `δ_gap ∈ (0, 1/2]` and `k > 0`, there exists `C_k > 0` such that under RH + `HardGap`,
for all `T₀ ≥ exp(exp 2) + 1` and `0 ≤ α ≤ 1/2`:
`(1 / T₀) ∫_{T₀}^{2 T₀} 1_{E_gap}(t) |ζ(1/2 + α + i t)|^{-2k} dt ≤ C_k * (logScale T₀ α)^{k²}`. -/
theorem hardgap_harper_I_neg_E_gap {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    {k : ℝ} (hk : 0 < k) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ T₀ α : ℝ, Real.exp (Real.exp 2) + 1 ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        0 ≤ α → α ≤ 1 / 2 →
        (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀),
            Set.indicator (E_gap δ_gap T₀)
              (fun t => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k))) t ≤
          C_k * (logScale T₀ α) ^ (k ^ 2) := by
  obtain ⟨C_maj, hC_maj, hmaj⟩ := hardgap_prime_sum_majorant_E_gap_golden hδ0 hδ_half
  obtain ⟨C_mv, hC_mv, hmv⟩ := cont_dirichletPolyAt_l2_bound
  set C_sl : ℝ := max 1 (Real.log Real.goldenRatio / δ_gap)
  have hCsl1 : 1 ≤ C_sl := le_max_left _ _
  obtain ⟨T_thr, _, hL_of⟩ := exists_HarperLargeT hk hCsl1 hC_maj
  set C_asymp : ℝ := harperMasterConst k C_sl C_maj * (1 + C_mv)
  set C_comp : ℝ := Real.exp (2 * k * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj))
  refine ⟨max C_asymp C_comp, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun T₀ α hT₀ hRH hHG hα0 hα_half => ?_⟩
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := by linarith
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT_ee2
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans exp_two_le_exp_exp_two hT_ee2.le
  have hpoint : ∀ t ∈ Set.Icc T₀ (2 * T₀), ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → α + lambda_unit / Real.log x ≤ 3 / 2 →
      Set.indicator (E_gap δ_gap T₀)
        (fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k))) t ≤
      Real.exp (2 * k * (-ccPrimeSum x (α * Real.log x + lambda_unit) t +
        C_sl * (Real.log T₀ / Real.log x) + C_maj)) := by
    intro t ht x hx2 hxT hβ32
    by_cases htE : t ∈ E_gap δ_gap T₀
    · rw [Set.indicator_of_mem htE]
      have h1 := (hmaj hRH hHG htE hx2 (hxT.trans ht.1) hα0 hβ32).1
      have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        intro h0
        by_cases hαz : α = 0
        · rw [hαz, add_zero] at h0
          have h0' : riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0 := by
            simpa [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] using h0
          have hsep := htE.2.2 t h0'
          simp only [sub_self, abs_zero] at hsep
          have hlog_pos : 0 < Real.log (t / (2 * Real.pi)) :=
            Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [hHG.2.2.1, ht.1]))
          linarith [div_pos (by positivity : 0 < 2 * Real.pi * δ_gap) hlog_pos]
        · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
          by_cases hre1 : 1 / 2 + α < 1
          · have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ ⟨h0, by simp; linarith, by simp; linarith⟩
            simp at hre; linarith
          · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
      have hnorm_pos : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζ_ne
      have hrew : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
          Real.exp (2 * k * Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)) := by
        rw [Real.rpow_def_of_pos hnorm_pos, Real.log_inv]; congr 1; ring
      rw [hrew]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity))
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      have hlogt := log_t_div_two_pi_le_log hT_ee2 ht.1 ht.2
      have hlogt_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [hHG.2.2.1, ht.1]))
      have hslope : (Real.log Real.goldenRatio / δ_gap) * (Real.log (t / (2 * Real.pi)) / Real.log x) ≤
          C_sl * (Real.log T₀ / Real.log x) :=
        mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right hlogt hlogx.le)
          (div_nonneg hlogt_nn hlogx.le) (by linarith)
      linarith
    · rw [Set.indicator_of_notMem htE]; exact (Real.exp_pos _).le
  have hf_nn : ∀ t ∈ Set.Icc T₀ (2 * T₀), 0 ≤ Set.indicator (E_gap δ_gap T₀)
      (fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k))) t :=
    fun t _ => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) t
  by_cases hbig : T_thr ≤ T₀
  · have hL := hL_of T₀ hbig
    let M := HarperMeasureModel.ofContinuous hk hL hC_mv (fun X a hX => hmv X a T₀ hX hT_pos)
    have hpt : ∀ t ∈ Set.Icc T₀ (2 * T₀),
        Set.indicator (E_gap δ_gap T₀)
          (fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k))) t ≤
        harperMajorantTotal k C_sl C_maj T₀ α t :=
      fun t ht => harper_pointwise_majorant hk hCsl1 hL hα0 hα_half (hpoint t ht)
    have hint := setIntegral_le_of_nonneg_of_le measurableSet_Icc hf_nn hpt
      (continuous_harperMajorantTotal k C_sl C_maj T₀ α).continuousOn.integrableOn_Icc
    have hmast := harper_master_integral_bound hk hCsl1 hL hα0 hα_half M
    have hfin : (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀),
        Set.indicator (E_gap δ_gap T₀)
          (fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k))) t ≤
        C_asymp * (logScale T₀ α) ^ (k ^ 2) := by
      have h1 : (1 / T₀) * (C_asymp * T₀ * (logScale T₀ α) ^ (k ^ 2)) = C_asymp * (logScale T₀ α) ^ (k ^ 2) := by
        field_simp [hT_pos.ne']
      calc (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀), _
          ≤ (1 / T₀) * (C_asymp * T₀ * (logScale T₀ α) ^ (k ^ 2)) :=
            mul_le_mul_of_nonneg_left (hint.trans (by simpa [M, C_asymp, HarperMeasureModel.ofContinuous,
              HarperMeasureModel.ofUnweighted, mul_assoc] using hmast)) (by positivity)
        _ = C_asymp * (logScale T₀ α) ^ (k ^ 2) := h1
    exact hfin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [one_le_logScale_rpow (k := k) hT_e2 hα_half]))
  · push Not at hbig
    have h4T : (4 : ℝ) ≤ T₀ := (exp_exp_two_gt_four.trans hT_ee2).le
    have hβ4 : α + lambda_unit / Real.log 4 ≤ 3 / 2 := by linarith [lambda_unit_div_log_four_le_one]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hpt : ∀ t ∈ Set.Icc T₀ (2 * T₀),
        Set.indicator (E_gap δ_gap T₀)
          (fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k))) t ≤ C_comp := by
      intro t ht
      refine (hpoint t ht 4 (by norm_num) h4T hβ4).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      have hcc := (abs_le.mp (abs_ccPrimeSum_le (x := 4) (lam := α * Real.log 4 + lambda_unit)
        (by norm_num) (by linarith [mul_nonneg hα0 hlog4_pos.le]) t)).1
      rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at hcc
      have h92 : 46 * 2 / Real.log 4 = 92 / Real.log 4 := by ring
      have hlogT_le : Real.log T₀ ≤ Real.log T_thr := Real.log_le_log hT_pos hbig.le
      have h1 : C_sl * (Real.log T₀ / Real.log 4) ≤ C_sl * (Real.log T_thr / Real.log 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogT_le hlog4_pos.le) (by linarith)
      linarith
    have hint := setIntegral_le_of_nonneg_of_le measurableSet_Icc hf_nn hpt
      (continuous_const (y := C_comp)).continuousOn.integrableOn_Icc
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith), show 2 * T₀ - T₀ = T₀ by ring] at hint
    calc (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀),
          (E_gap δ_gap T₀).indicator (fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k))) t
        ≤ (1 / T₀) * (T₀ * C_comp) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = C_comp := by field_simp [hT_pos.ne']
      _ ≤ max C_asymp C_comp * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max C_asymp C_comp * (logScale T₀ α) ^ (k ^ 2) :=
          mul_le_mul_of_nonneg_left (one_le_logScale_rpow hT_e2 hα_half)
            (le_trans (Real.exp_pos _).le (le_max_right _ _))

/-! ## 2. Headline Theorem 2: Continuous Shifted Negative Moment `I_neg` -/

/-- **Hard-Gap Continuous Shifted Negative `2k`-th Moment `I_{-k}(α, T₀)`:**
Proves the sharp continuous negative moment bound with universal threshold
`T₀ ≥ exp(exp 2) + 1` (independent of `k`, `c`, `δ_gap`). -/
theorem hardgap_harper_I_neg_bound {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (k c : ℝ) (hk : 0 < k) (hc : 0 < c) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ T₀ α : ℝ, Real.exp (Real.exp 2) + 1 ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
        I_neg k α T₀ ≤ C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2) := by
  obtain ⟨C_maj0, hC_maj0, hmaj⟩ := hardgap_prime_sum_majorant_shifted hδ0 hδ_half lambda_unit_pos
  obtain ⟨C_mv, hC_mv, hmv⟩ := cont_dirichletPolyAt_l2_bound
  set C_sl : ℝ := max 1 (C2 lambda_unit δ_gap)
  have hCsl1 : 1 ≤ C_sl := le_max_left _ _
  have h1m_pos : 0 < 1 - Real.exp (-(c / δ_gap)) := by
    have : Real.exp (-(c / δ_gap)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hc hδ0))
    linarith
  have hlogc_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-(c / δ_gap)))) :=
    Real.log_nonneg ((one_le_div h1m_pos).mpr (by linarith [Real.exp_pos (-(c / δ_gap))]))
  set C_maj : ℝ := Real.log (1 / (1 - Real.exp (-(c / δ_gap)))) + C_maj0
  have hCmaj_pos : 0 < C_maj := by linarith
  obtain ⟨T_thr, _, hL_of⟩ := exists_HarperLargeT hk hCsl1 hCmaj_pos
  set C_asymp : ℝ := harperMasterConst k C_sl C_maj * (1 + C_mv)
  set C_comp : ℝ := Real.exp (2 * k * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj))
  refine ⟨max C_asymp C_comp, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun T₀ α hT₀ hRH hHG hαc hα_half => ?_⟩
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := by linarith
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT_ee2
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans exp_two_le_exp_exp_two hT_ee2.le
  have hT_e1 : Real.exp 1 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by norm_num)) hT_e2
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith [exp_exp_two_gt_four])
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hc hlogT_pos) hαc
  rw [← logScale_eq_min hT_e1 hα_pos]
  have hI_eq : I_neg k α T₀ = (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀),
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) := by
    unfold I_neg
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hI_eq]
  have hpoint : ∀ t ∈ Set.Icc T₀ (2 * T₀), ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → α + lambda_unit / Real.log x ≤ 3 / 2 →
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
      Real.exp (2 * k * (-ccPrimeSum x (α * Real.log x + lambda_unit) t +
        C_sl * (Real.log T₀ / Real.log x) + C_maj)) := by
    intro t ht x hx2 hxT hβ32
    have h1 := hmaj hRH hHG ht.1 ht.2 hx2 (hxT.trans ht.1) hc hαc hβ32
    have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      by_cases hre1 : 1 / 2 + α < 1
      · have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ ⟨h0, by simp; linarith, by simp; linarith⟩
        simp at hre; linarith
      · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    have hnorm_pos : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζ_ne
    have hrew : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
        Real.exp (2 * k * Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)) := by
      rw [Real.rpow_def_of_pos hnorm_pos, Real.log_inv]; congr 1; ring
    rw [hrew]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity))
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogt := log_t_div_two_pi_le_log hT_ee2 ht.1 ht.2
    have hlogt_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [hHG.2.2.1, ht.1]))
    have hslope : C2 lambda_unit δ_gap * (Real.log (t / (2 * Real.pi)) / Real.log x) ≤
        C_sl * (Real.log T₀ / Real.log x) :=
      mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right hlogt hlogx.le)
        (div_nonneg hlogt_nn hlogx.le) (by linarith)
    dsimp only [C_maj]; linarith
  have hf_nn : ∀ t ∈ Set.Icc T₀ (2 * T₀),
      0 ≤ ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) :=
    fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  by_cases hbig : T_thr ≤ T₀
  · have hL := hL_of T₀ hbig
    let M := HarperMeasureModel.ofContinuous hk hL hC_mv (fun X a hX => hmv X a T₀ hX hT_pos)
    have hpt : ∀ t ∈ Set.Icc T₀ (2 * T₀),
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
        harperMajorantTotal k C_sl C_maj T₀ α t :=
      fun t ht => harper_pointwise_majorant hk hCsl1 hL hα_pos.le hα_half (hpoint t ht)
    have hint := setIntegral_le_of_nonneg_of_le measurableSet_Icc hf_nn hpt
      (continuous_harperMajorantTotal k C_sl C_maj T₀ α).continuousOn.integrableOn_Icc
    have hmast := harper_master_integral_bound hk hCsl1 hL hα_pos.le hα_half M
    have hfin : (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀),
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
        C_asymp * (logScale T₀ α) ^ (k ^ 2) := by
      have h1 : (1 / T₀) * (C_asymp * T₀ * (logScale T₀ α) ^ (k ^ 2)) = C_asymp * (logScale T₀ α) ^ (k ^ 2) := by
        field_simp [hT_pos.ne']
      calc (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀), _
          ≤ (1 / T₀) * (C_asymp * T₀ * (logScale T₀ α) ^ (k ^ 2)) :=
            mul_le_mul_of_nonneg_left (hint.trans (by simpa [M, C_asymp, HarperMeasureModel.ofContinuous,
              HarperMeasureModel.ofUnweighted, mul_assoc] using hmast)) (by positivity)
        _ = C_asymp * (logScale T₀ α) ^ (k ^ 2) := h1
    exact hfin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [one_le_logScale_rpow (k := k) hT_e2 hα_half]))
  · push Not at hbig
    have h4T : (4 : ℝ) ≤ T₀ := (exp_exp_two_gt_four.trans hT_ee2).le
    have hβ4 : α + lambda_unit / Real.log 4 ≤ 3 / 2 := by linarith [lambda_unit_div_log_four_le_one]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hpt : ∀ t ∈ Set.Icc T₀ (2 * T₀),
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤ C_comp := by
      intro t ht
      refine (hpoint t ht 4 (by norm_num) h4T hβ4).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      have hcc := (abs_le.mp (abs_ccPrimeSum_le (x := 4) (lam := α * Real.log 4 + lambda_unit)
        (by norm_num) (by linarith [mul_nonneg hα_pos.le hlog4_pos.le]) t)).1
      rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at hcc
      have h92 : 46 * 2 / Real.log 4 = 92 / Real.log 4 := by ring
      have hlogT_le : Real.log T₀ ≤ Real.log T_thr := Real.log_le_log hT_pos hbig.le
      have h1 : C_sl * (Real.log T₀ / Real.log 4) ≤ C_sl * (Real.log T_thr / Real.log 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogT_le hlog4_pos.le) (by linarith)
      linarith
    have hint := setIntegral_le_of_nonneg_of_le measurableSet_Icc hf_nn hpt
      (continuous_const (y := C_comp)).continuousOn.integrableOn_Icc
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith), show 2 * T₀ - T₀ = T₀ by ring] at hint
    calc (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀),
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k))
        ≤ (1 / T₀) * (T₀ * C_comp) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = C_comp := by field_simp [hT_pos.ne']
      _ ≤ max C_asymp C_comp * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max C_asymp C_comp * (logScale T₀ α) ^ (k ^ 2) :=
          mul_le_mul_of_nonneg_left (one_le_logScale_rpow hT_e2 hα_half)
            (le_trans (Real.exp_pos _).le (le_max_right _ _))

/-! ## 3. Headline Theorem 3: Discrete Gonek–Hejhal Moment `J_neg` -/

/-- **Hard-Gap Discrete Gonek–Hejhal Negative `2k`-th Moment `J_{-k}(T₀)`:**
Proves the sharp discrete Gonek–Hejhal moment bound for ALL `k > 0`, `δ_gap ∈ (0, 1/2]`,
with universal threshold `T₀ ≥ harperT0Min` (independent of `k`, `δ_gap`, `c`, `M`). -/
theorem hardgap_harper_J_neg_bound {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (k : ℝ) (hk : 0 < k) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ T₀ : ℝ, harperT0Min ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        J_neg k T₀ ≤ C_k * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) := by
  let hspec_d := Classical.choose_spec disc_harper_moment_bound
  let C_d : ℝ := Classical.choose disc_harper_moment_bound
  let T_d : ℝ := Classical.choose hspec_d
  obtain ⟨hCd, hTd100, hdisc⟩ := Classical.choose_spec hspec_d
  let hspec_r := Classical.choose_spec (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts).main
  let C_rvm : ℝ := Classical.choose (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts).main
  let T_rvm : ℝ := Classical.choose hspec_r
  have hRvM := Classical.choose_spec hspec_r
  obtain ⟨C_maj, hCmaj, hmaj⟩ := hardgap_prime_sum_majorant_simple_zero hδ0 hδ_half lambda_unit_pos
  set C_sl : ℝ := max 1 (C2 lambda_unit δ_gap)
  have hCsl1 : 1 ≤ C_sl := le_max_left _ _
  obtain ⟨T_thr, _, hL_of⟩ := exists_HarperLargeT hk hCsl1 hCmaj
  have hHMC := harperMasterConst_pos k C_sl C_maj
  set C_mom_d : ℝ := C_d * (1 + 2 * k + (2 * k) ^ 2 * Real.exp ((2 * k) / 2))
  set C_asymp : ℝ := (2 : ℝ) ^ (2 * k) * harperMasterConst k C_sl C_maj * C_mom_d
  set C_comp : ℝ := (2 : ℝ) ^ (2 * k) *
    Real.exp (2 * k * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj)) *
    (|C_rvm| + 2) * max 1 ((Real.log T_thr) ^ (1 - (k - 1) ^ 2))
  refine ⟨max C_asymp C_comp, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun T₀ hT₀ hRH hHG => ?_⟩
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := lt_of_lt_of_le harperT0Min_gt_ee2 hT₀
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT_ee2
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans exp_two_le_exp_exp_two hT_ee2.le
  have hT_e1 : Real.exp 1 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by norm_num)) hT_e2
  have hTd_le : T_d ≤ T₀ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hT₀
  have hTrvm_le : T_rvm ≤ T₀ := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hT₀
  have hT100 : 100 ≤ T₀ := hTd100.trans hTd_le
  have hlogT_ge2 : 2 ≤ Real.log T₀ := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hT_e2
  have hlogT_half : Real.log T₀ / 2 ≤ Real.log (T₀ / (2 * Real.pi)) := by
    rw [Real.log_div hT_pos.ne' (by positivity)]
    have h2pi : Real.log (2 * Real.pi) ≤ 2.1 := by
      have h1 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      calc Real.log (2 * Real.pi) ≤ Real.log 8 := Real.log_le_log (by positivity) h1
        _ = 3 * Real.log 2 := by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
        _ ≤ 2.1 := by linarith [Real.log_two_lt_d9]
    have hlog_ge5 : 4.2 ≤ Real.log T₀ := by
      have h1 : Real.exp 2 ≤ Real.log T₀ := by
        rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hT_ee2.le
      have he2 : (7 : ℝ) ≤ Real.exp 2 := by
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (7 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    linarith
  set Z := (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset
  have hJ_eq : J_neg k T₀ = ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) := by
    unfold J_neg; exact finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₀ (2 * T₀))
  rw [hJ_eq]
  have hρ_prop : ∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ T₀ ≤ ρ.im ∧ ρ.im ≤ 2 * T₀ ∧
      Zeta23.zeroMult ρ = 1 ∧ deriv riemannZeta ρ ≠ 0 ∧
      riemannZeta ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I) = 0 := by
    intro ρ hρ
    have hmem := (Zeta23.zerosIn_finite T₀ (2 * T₀)).mem_toFinset.mp hρ
    have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hmem.1
    have hρeq : (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I = ρ := by apply Complex.ext <;> simp [hre]
    have hζ0 : riemannZeta ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I) = 0 := hρeq.symm ▸ hmem.1.1
    have hsimp := hHG.2.2.2.1 ρ.im (by linarith [hmem.2.1]) (by linarith [hmem.2.2]) hζ0
    rw [hρeq] at hsimp
    exact ⟨hre, hmem.2.1.le, hmem.2.2, hsimp.1, hsimp.2, hζ0⟩
  have hpoint_z : ∀ ρ ∈ Z, ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → 0 + lambda_unit / Real.log x ≤ 3 / 2 →
      (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) ≤
      Real.exp (2 * k * (-ccPrimeSum x (0 * Real.log x + lambda_unit) ρ.im +
        C_sl * (Real.log T₀ / Real.log x) + C_maj)) := by
    intro ρ hρ x hx2 hxT hβ32
    obtain ⟨hre, hlo, hhi, _, hζ'ne, hζ0⟩ := hρ_prop ρ hρ
    have hρeq : (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I = ρ := by apply Complex.ext <;> simp [hre]
    have h1 := hmaj hRH hHG hlo hhi hζ0 hx2 (hxT.trans hlo) (by linarith)
    rw [hρeq] at h1
    have hlt_pos : 0 < Real.log (ρ.im / (2 * Real.pi)) :=
      lt_of_lt_of_le (by linarith) (hlogT_half.trans (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right hlo (by positivity))))
    have hq_pos : 0 < Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖ :=
      div_pos hlt_pos (norm_pos_iff.mpr hζ'ne)
    rw [Real.rpow_def_of_pos hq_pos, mul_comm _ (2 * k)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity))
    rw [zero_mul, zero_add]
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogt := log_t_div_two_pi_le_log hT_ee2 hlo hhi
    have hslope : C2 lambda_unit δ_gap * (Real.log (ρ.im / (2 * Real.pi)) / Real.log x) ≤
        C_sl * (Real.log T₀ / Real.log x) :=
      mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right hlogt hlogx.le)
        (div_nonneg hlt_pos.le hlogx.le) (by linarith)
    have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    linarith
  have hfactor : ∀ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
      (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) *
        ((Zeta23.zeroMult ρ : ℝ) * (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k)) := by
    intro ρ hρ
    obtain ⟨_, hlo, _, hmult, hζ'ne, _⟩ := hρ_prop ρ hρ
    rw [hmult, Nat.cast_one, one_mul]
    have hnorm_pos : 0 < ‖deriv riemannZeta ρ‖ := norm_pos_iff.mpr hζ'ne
    have hlt_ge : Real.log T₀ / 2 ≤ Real.log (ρ.im / (2 * Real.pi)) :=
      hlogT_half.trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hlo (by positivity)))
    have hlt_pos : 0 < Real.log (ρ.im / (2 * Real.pi)) := by linarith
    rw [Real.div_rpow hlt_pos.le hnorm_pos.le, div_eq_mul_inv]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) * (Real.log (ρ.im / (2 * Real.pi))) ^ (2 * k) := by
      have hratio : (Real.log T₀ / 2) ^ (2 * k) ≤ (Real.log (ρ.im / (2 * Real.pi))) ^ (2 * k) :=
        Real.rpow_le_rpow (by positivity) hlt_ge (by positivity)
      have hrew : (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) * (Real.log T₀ / 2) ^ (2 * k) = 1 := by
        rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by linarith)]
        have h2p : (2 : ℝ) ^ (2 * k) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hlp : (Real.log T₀) ^ (2 * k) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
        field_simp [h2p, hlp]
      calc (1 : ℝ) = (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) * (Real.log T₀ / 2) ^ (2 * k) := hrew.symm
        _ ≤ (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) * (Real.log (ρ.im / (2 * Real.pi))) ^ (2 * k) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
    have hinv_eq : (‖deriv riemannZeta ρ‖ ^ (2 * k))⁻¹ = ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) :=
      (Real.rpow_neg hnorm_pos.le (2 * k)).symm
    rw [hinv_eq]
    calc ‖deriv riemannZeta ρ‖ ^ (-(2 * k))
        = 1 * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) := (one_mul _).symm
      _ ≤ ((2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) * (Real.log (ρ.im / (2 * Real.pi))) ^ (2 * k)) *
            ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnorm_pos.le _)
      _ = (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) *
            ((Real.log (ρ.im / (2 * Real.pi))) ^ (2 * k) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k))) := by ring
  have hsum_fac : ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
      (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) *
        ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hfactor
  by_cases hbig : T_thr ≤ T₀
  · have hL := hL_of T₀ hbig
    let M := HarperMeasureModel.ofDiscrete hk hL hRH hCd
      (fun X a hX hXlen hsm hrec => hdisc hRH X T₀ T₀ (2 * k) a hX hTd_le (by linarith) le_rfl (by positivity) hXlen hsm hrec)
    have hpt : ∀ ρ ∈ Z, (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) ≤
        harperMajorantTotal k C_sl C_maj T₀ 0 ρ.im :=
      fun ρ hρ => harper_pointwise_majorant hk hCsl1 hL le_rfl (by norm_num) (hpoint_z ρ hρ)
    have hsum_maj : ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) ≤
        M.eval (harperMajorantTotal k C_sl C_maj T₀ 0) :=
      Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hpt ρ hρ) (Nat.cast_nonneg _)
    have hmast := harper_master_integral_bound hk hCsl1 hL le_rfl (by norm_num) M
    rw [logScale_zero hT_e1] at hmast
    have hexp_comb : (Real.log T₀) ^ (-(2 * k)) * (Real.log T₀ * (Real.log T₀) ^ (k ^ 2)) =
        (Real.log T₀) ^ ((k - 1) ^ 2) := by
      have hpos : 0 < Real.log T₀ := by linarith
      calc (Real.log T₀) ^ (-(2 * k)) * (Real.log T₀ * (Real.log T₀) ^ (k ^ 2))
          = (Real.log T₀) ^ (-(2 * k)) * ((Real.log T₀) ^ (1 : ℝ) * (Real.log T₀) ^ (k ^ 2)) := by rw [Real.rpow_one]
        _ = (Real.log T₀) ^ (-(2 * k) + (1 + k ^ 2)) := by rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        _ = (Real.log T₀) ^ ((k - 1) ^ 2) := by congr 1; ring
    have hfin : ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤ C_asymp * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) := by
      calc ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k))
          ≤ (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) *
              (harperMasterConst k C_sl C_maj * C_mom_d * (T₀ * Real.log T₀) * (Real.log T₀) ^ (k ^ 2)) :=
            hsum_fac.trans (mul_le_mul_of_nonneg_left (hsum_maj.trans hmast) (by positivity))
        _ = C_asymp * T₀ * ((Real.log T₀) ^ (-(2 * k)) * (Real.log T₀ * (Real.log T₀) ^ (k ^ 2))) := by
            dsimp only [C_asymp]; ring
        _ = C_asymp * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) := by rw [hexp_comb]
    exact hfin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hT_pos.le) (by positivity))
  · push Not at hbig
    have h4T : (4 : ℝ) ≤ T₀ := (exp_exp_two_gt_four.trans hT_ee2).le
    have hβ4 : 0 + lambda_unit / Real.log 4 ≤ 3 / 2 := by linarith [lambda_unit_div_log_four_le_one]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    set E4 : ℝ := Real.exp (2 * k * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj))
    have hpt4 : ∀ ρ ∈ Z, (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) ≤ E4 := by
      intro ρ hρ
      refine (hpoint_z ρ hρ 4 (by norm_num) h4T hβ4).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      have hcc := (abs_le.mp (abs_ccPrimeSum_le (x := 4) (lam := 0 * Real.log 4 + lambda_unit)
        (by norm_num) (by linarith) ρ.im)).1
      rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at hcc
      have h92 : 46 * 2 / Real.log 4 = 92 / Real.log 4 := by ring
      have hlogT_le : Real.log T₀ ≤ Real.log T_thr := Real.log_le_log hT_pos hbig.le
      have h1 : C_sl * (Real.log T₀ / Real.log 4) ≤ C_sl * (Real.log T_thr / Real.log 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogT_le hlog4_pos.le) (by linarith)
      linarith
    have hN_eq : ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) = (Zeta23.Ncount T₀ (2 * T₀) : ℝ) := by
      unfold Zeta23.Ncount
      rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₀ (2 * T₀)), Nat.cast_sum]
    have hN_le : (Zeta23.Ncount T₀ (2 * T₀) : ℝ) ≤ (|C_rvm| + 2) * T₀ * Real.log T₀ := by
      have h2 := (abs_le.mp (hRvM T₀ hTrvm_le)).2
      rw [Zeta23.zetaZeroConfig_N] at h2
      have hell_le : Zeta23.ell1 T₀ ≤ 2 * Real.log T₀ := by
        unfold Zeta23.ell1 Zeta23.l
        have hl1 := Real.log_le_log (by positivity) (div_le_self hT_pos.le (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi))
        linarith [Real.log_two_lt_d9]
      have hell_nn : 0 ≤ Zeta23.ell1 T₀ := by
        unfold Zeta23.ell1 Zeta23.l
        have : Real.log (T₀ / (2 * Real.pi)) ≥ 1 := by linarith
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hmain : T₀ / (2 * Real.pi) * Zeta23.ell1 T₀ ≤ T₀ * Real.log T₀ := by
        have : T₀ / (2 * Real.pi) ≤ T₀ / 2 := div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith [Real.pi_gt_three])
        nlinarith
      have hc2 : C_rvm * Real.log T₀ ≤ |C_rvm| * T₀ * Real.log T₀ := by
        have h1' : C_rvm * Real.log T₀ ≤ |C_rvm| * Real.log T₀ := mul_le_mul_of_nonneg_right (le_abs_self C_rvm) (by linarith)
        have h2' : |C_rvm| ≤ |C_rvm| * T₀ := by nlinarith [abs_nonneg C_rvm]
        nlinarith
      nlinarith
    have hlog_pow : (Real.log T₀) ^ (-(2 * k)) * Real.log T₀ ≤
        max 1 ((Real.log T_thr) ^ (1 - (k - 1) ^ 2)) * (Real.log T₀) ^ ((k - 1) ^ 2) := by
      have hpos : 0 < Real.log T₀ := by linarith
      have hlogT_le : Real.log T₀ ≤ Real.log T_thr := Real.log_le_log hT_pos hbig.le
      have h1 : (Real.log T₀) ^ (-(2 * k)) * Real.log T₀ ≤ Real.log T₀ := by
        have hle1 : (Real.log T₀) ^ (-(2 * k)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        nlinarith
      have hsplit : Real.log T₀ = (Real.log T₀) ^ (1 - (k - 1) ^ 2) * (Real.log T₀) ^ ((k - 1) ^ 2) := by
        rw [← Real.rpow_add hpos, show 1 - (k - 1) ^ 2 + (k - 1) ^ 2 = 1 by ring, Real.rpow_one]
      have hbd : (Real.log T₀) ^ (1 - (k - 1) ^ 2) ≤ max 1 ((Real.log T_thr) ^ (1 - (k - 1) ^ 2)) := by
        by_cases hex : 0 ≤ 1 - (k - 1) ^ 2
        · exact (Real.rpow_le_rpow hpos.le hlogT_le hex).trans (le_max_right _ _)
        · push Not at hex
          exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hex.le).trans (le_max_left _ _)
      calc (Real.log T₀) ^ (-(2 * k)) * Real.log T₀ ≤ Real.log T₀ := h1
        _ = (Real.log T₀) ^ (1 - (k - 1) ^ 2) * (Real.log T₀) ^ ((k - 1) ^ 2) := hsplit
        _ ≤ max 1 ((Real.log T_thr) ^ (1 - (k - 1) ^ 2)) * (Real.log T₀) ^ ((k - 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hpos.le _)
    have hsum_E4 : ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * (Real.log (ρ.im / (2 * Real.pi)) / ‖deriv riemannZeta ρ‖) ^ (2 * k) ≤
        E4 * ((|C_rvm| + 2) * T₀ * Real.log T₀) := by
      calc _ ≤ ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * E4 :=
            Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hpt4 ρ hρ) (Nat.cast_nonneg _)
        _ = E4 * ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) := by rw [← Finset.sum_mul, mul_comm]
        _ = E4 * (Zeta23.Ncount T₀ (2 * T₀) : ℝ) := by rw [hN_eq]
        _ ≤ E4 * ((|C_rvm| + 2) * T₀ * Real.log T₀) := mul_le_mul_of_nonneg_left hN_le (Real.exp_pos _).le
    have hfin : ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤ C_comp * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) := by
      calc ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (-(2 * k))
          ≤ (2 : ℝ) ^ (2 * k) * (Real.log T₀) ^ (-(2 * k)) * (E4 * ((|C_rvm| + 2) * T₀ * Real.log T₀)) :=
            hsum_fac.trans (mul_le_mul_of_nonneg_left hsum_E4 (by positivity))
        _ = (2 : ℝ) ^ (2 * k) * E4 * (|C_rvm| + 2) * T₀ * ((Real.log T₀) ^ (-(2 * k)) * Real.log T₀) := by ring
        _ ≤ (2 : ℝ) ^ (2 * k) * E4 * (|C_rvm| + 2) * T₀ *
              (max 1 ((Real.log T_thr) ^ (1 - (k - 1) ^ 2)) * (Real.log T₀) ^ ((k - 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hlog_pow (by positivity)
        _ = C_comp * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) := by dsimp only [C_comp, E4]; ring
    exact hfin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hT_pos.le) (by positivity))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `hardgap_harper_I_neg_bound` and `hardgap_harper_J_neg_bound` instantiate
cleanly at `δ_gap = 1/2, k = 1, c = 1`. -/
example :
    (∃ C_k : ℝ, 0 < C_k ∧ ∀ T₀ α : ℝ, Real.exp (Real.exp 2) + 1 ≤ T₀ → RiemannHypothesis →
      HardGap (1 / 2) T₀ → 1 / Real.log T₀ ≤ α → α ≤ 1 / 2 →
      I_neg 1 α T₀ ≤ C_k * (min (Real.log T₀) (1 / α)) ^ ((1 : ℝ) ^ 2)) ∧
    (∃ C_k : ℝ, 0 < C_k ∧ ∀ T₀ : ℝ, harperT0Min ≤ T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
      J_neg 1 T₀ ≤ C_k * T₀ * (Real.log T₀) ^ (((1 : ℝ) - 1) ^ 2)) :=
  ⟨hardgap_harper_I_neg_bound (by norm_num) le_rfl 1 1 one_pos one_pos,
   hardgap_harper_J_neg_bound (by norm_num) le_rfl 1 one_pos⟩

end HardGapBarrier1.HarperComb
