/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P6B_ZeroHardGapBulkShift
import MultiscaleBulk.Bulk.Main
import MultiscaleBulk.OptLambda.OptLambdaHarperBulk
import HardGapBarrier1.HadamardBFH.T2A_BFHLemma21
import HardGapBarrier1.HarperComb.T3B_HarperDecomp
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (Part I, `companion-result` Thm. 1(1)) — Zero-Hard-Gap `I_neg_subset` & `B25` Bulk Bridge

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge structures):
1. `zero_hardgap_I_neg_subset_shifted`: proves `I_neg_subset k α T₀ (G_bulk E T₀ lam) ≤
   C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)` for ALL `c / log T₀ ≤ α ≤ 1 / 2` with ZERO spacing
   or simplicity assumptions on the excised set `E`.
2. `zero_hardgap_I_neg_subset_E_good_gap`: proves `I_neg_subset k α T₀ (G_bulk E T₀ lam ∩
   E_good_gap δ T₀ E) ≤ C_k * (logScale T₀ α) ^ (k ^ 2)` down to `α = 0`.
3. `zero_hardgap_B25_bulk_bridge`: connects surviving good zeros directly to `B25MultiscaleBulk`'s
   `B_L`, `B_W`, `J_neg_subset`, `M_hor_subset` and `B25OptLambdaHarper`'s bulk bounds.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambda
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.LandauGonek

namespace BallotBessel.ShellBase

noncomputable section

/-- General continuous Harper bridge on ANY measurable subset `S ⊆ ℝ` satisfying a uniform
prime-sum majorant on `[T₀, 2 T₀] ∩ S`. -/
private lemma continuous_harper_subset_bound {k C_sl C_maj : ℝ}
    (hk : 0 < k) (hCsl1 : 1 ≤ C_sl) (hCmaj : 0 < C_maj) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {T₀ α : ℝ} {S : Set ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
        MeasurableSet S → 0 ≤ α → α ≤ 1 / 2 →
        (∀ t ∈ Set.Icc T₀ (2 * T₀) ∩ S,
          ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → α + lambda_unit / Real.log x ≤ 3 / 2 →
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
              Real.exp (2 * k * (-ccPrimeSum x (α * Real.log x + lambda_unit) t +
                C_sl * (Real.log T₀ / Real.log x) + C_maj))) →
        I_neg_subset k α T₀ S ≤ C_k * (logScale T₀ α) ^ (k ^ 2) := by
  obtain ⟨C_mv, hC_mv, hmv⟩ := cont_dirichletPolyAt_l2_bound
  obtain ⟨T_thr, _, hL_of⟩ := exists_HarperLargeT hk hCsl1 hCmaj
  set C_asymp : ℝ := harperMasterConst k C_sl C_maj * (1 + C_mv)
  set C_comp : ℝ := Real.exp (2 * k * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj))
  refine ⟨max C_asymp C_comp, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun {T₀ α S} hT₀ hS_meas hα0 hα_half hmaj => ?_⟩
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := by linarith
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT_ee2
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans exp_two_le_exp_exp_two hT_ee2.le
  set f : ℝ → ℝ := fun t => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k))
  have hf_nn : ∀ t, 0 ≤ f t := fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hI_eq : I_neg_subset k α T₀ S = (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀), S.indicator f t := by
    unfold I_neg_subset
    rw [MeasureTheory.setIntegral_indicator hS_meas]
  rw [hI_eq]
  by_cases hbig : T_thr ≤ T₀
  · have hL := hL_of T₀ hbig
    let M := HarperMeasureModel.ofContinuous hk hL hC_mv (fun X a hX => hmv X a T₀ hX hT_pos)
    have hpt : ∀ t ∈ Set.Icc T₀ (2 * T₀), S.indicator f t ≤ harperMajorantTotal k C_sl C_maj T₀ α t := by
      intro t ht
      by_cases htS : t ∈ S
      · rw [Set.indicator_of_mem htS]
        exact harper_pointwise_majorant hk hCsl1 hL hα0 hα_half (hmaj t ⟨ht, htS⟩)
      · rw [Set.indicator_of_notMem htS]
        exact harperMajorantTotal_nonneg (by linarith [Real.add_one_le_exp (2 : ℝ)]) t
    have hint := setIntegral_le_of_nonneg_of_le measurableSet_Icc
      (fun t _ => Set.indicator_nonneg (fun _ _ => hf_nn _) t) hpt
      (continuous_harperMajorantTotal k C_sl C_maj T₀ α).continuousOn.integrableOn_Icc
    have hmast := harper_master_integral_bound hk hCsl1 hL hα0 hα_half M
    have hfin : (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀), S.indicator f t ≤
        C_asymp * (logScale T₀ α) ^ (k ^ 2) := by
      have h1 : (1 / T₀) * (C_asymp * T₀ * (logScale T₀ α) ^ (k ^ 2)) = C_asymp * (logScale T₀ α) ^ (k ^ 2) := by
        field_simp [hT_pos.ne']
      calc (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀), S.indicator f t
          ≤ (1 / T₀) * (C_asymp * T₀ * (logScale T₀ α) ^ (k ^ 2)) :=
            mul_le_mul_of_nonneg_left (hint.trans (by simpa [M, C_asymp, HarperMeasureModel.ofContinuous,
              HarperMeasureModel.ofUnweighted, mul_assoc] using hmast)) (by positivity)
        _ = C_asymp * (logScale T₀ α) ^ (k ^ 2) := h1
    exact hfin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [one_le_logScale_rpow (k := k) hT_e2 hα_half]))
  · push Not at hbig
    have h4T : (4 : ℝ) ≤ T₀ := (exp_exp_two_gt_four.trans hT_ee2).le
    have hβ4 : α + lambda_unit / Real.log 4 ≤ 3 / 2 := by linarith [lambda_unit_div_log_four_le_one]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hpt : ∀ t ∈ Set.Icc T₀ (2 * T₀), S.indicator f t ≤ C_comp := by
      intro t ht
      by_cases htS : t ∈ S
      · rw [Set.indicator_of_mem htS]
        refine (hmaj t ⟨ht, htS⟩ 4 (by norm_num) h4T hβ4).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        have hcc := (abs_le.mp (abs_ccPrimeSum_le (x := 4) (lam := α * Real.log 4 + lambda_unit)
          (by norm_num) (by linarith [mul_nonneg hα0 hlog4_pos.le]) t)).1
        rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at hcc
        have hlogT_le : Real.log T₀ ≤ Real.log T_thr := Real.log_le_log hT_pos hbig.le
        have h1 : C_sl * (Real.log T₀ / Real.log 4) ≤ C_sl * (Real.log T_thr / Real.log 4) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogT_le hlog4_pos.le) (by linarith)
        linarith
      · rw [Set.indicator_of_notMem htS]; exact (Real.exp_pos _).le
    have hint := setIntegral_le_of_nonneg_of_le measurableSet_Icc
      (fun t _ => Set.indicator_nonneg (fun _ _ => hf_nn _) t) hpt
      (continuous_const (y := C_comp)).continuousOn.integrableOn_Icc
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
        show 2 * T₀ - T₀ = T₀ by ring] at hint
    calc (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀), S.indicator f t
        ≤ (1 / T₀) * (T₀ * C_comp) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = C_comp := by field_simp [hT_pos.ne']
      _ ≤ max C_asymp C_comp * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max C_asymp C_comp * (logScale T₀ α) ^ (k ^ 2) :=
          mul_le_mul_of_nonneg_left (one_le_logScale_rpow hT_e2 hα_half)
            (le_trans (Real.exp_pos _).le (le_max_right _ _))

/-- **Headline `companion-result` Thm. 1(1) — Zero-Hard-Gap Continuous `I_neg_subset` on `G_bulk` (`c / log T₀ ≤ α ≤ 1/2`):**
For ALL `δ ∈ (0, 1/2]`, `lam > 0`, `k > 0`, `c > 0`, there exists `C_k > 0` such that under
`RiemannHypothesis` and `ZeroHardGapSplit δ T₀ E` (ZERO spacing or simplicity assumptions on `E`!),
for ALL `T₀ ≥ exp(exp 2) + 1` and `c / log T₀ ≤ α ≤ 1 / 2`:
`I_neg_subset k α T₀ (G_bulk E T₀ lam) ≤ C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)`. -/
theorem zero_hardgap_I_neg_subset_shifted {δ lam k c : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) (hk : 0 < k) (hc : 0 < c) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
        RiemannHypothesis → ZeroHardGapSplit δ T₀ E →
        c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
        I_neg_subset k α T₀ (G_bulk E T₀ lam) ≤ C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2) := by
  obtain ⟨C_bfh, hC_bfh, hbfh⟩ := bfh_lemma21 HardGapBarrier1.lambda_unit_pos
  obtain ⟨C_sh, hC_sh, hsh⟩ := zero_hardgap_vertical_shift_shifted hδ0 hδ_half
  have h1m_lu : 0 < 1 - Real.exp (-lambda_unit) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos]))
  have h1m_c : 0 < 1 - Real.exp (-(c / δ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hc hδ0)))
  set C_sl : ℝ := max 1 ((κ δ + lam / 2) * lambda_unit + Real.log (1 / (1 - Real.exp (-lambda_unit))))
  set C_maj : ℝ := Real.log (1 / (1 - Real.exp (-(c / δ)))) + C_sh + C_bfh
  have hCsl1 : 1 ≤ C_sl := le_max_left _ _
  have hlogc_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-(c / δ)))) :=
    Real.log_nonneg ((one_le_div h1m_c).mpr (by linarith [Real.exp_pos (-(c / δ))]))
  have hCmaj_pos : 0 < C_maj := by linarith
  obtain ⟨C_k, hCk, hhar⟩ := continuous_harper_subset_bound hk hCsl1 hCmaj_pos
  refine ⟨C_k, hCk, fun {T₀ α E} hT₀ hRH hZ hαc hα_half => ?_⟩
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := by linarith
  have hT_e1 : Real.exp 1 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by norm_num))
    (le_trans exp_two_le_exp_exp_two hT_ee2.le)
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith [Real.exp_one_gt_d9])
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hc hlogT_pos) hαc
  rw [← logScale_eq_min hT_e1 hα_pos]
  refine hhar hT₀ (measurableSet_G_bulk E (by linarith [hZ.2.2.1, Real.pi_pos]) hlam) hα_pos.le hα_half ?_
  intro t ⟨htIcc, htG⟩ x hx2 hxT hβ32
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hΔ : 0 < lambda_unit / Real.log x := div_pos HardGapBarrier1.lambda_unit_pos hlogx
  have hβ_pos : 0 < α + lambda_unit / Real.log x := by linarith
  have ht_ge12 : 12 ≤ t := by linarith [htIcc.1, hZ.2.2.1, Real.pi_gt_three]
  have hβL_eq : (α + lambda_unit / Real.log x) * Real.log x = α * Real.log x + lambda_unit := by
    field_simp [hlogx.ne']
  have hβL_ge : lambda_unit ≤ (α + lambda_unit / Real.log x) * Real.log x := by
    rw [hβL_eq]; linarith [mul_nonneg hα_pos.le hlogx.le]
  have hshift := hsh hRH hZ hlam htG hc hαc hΔ hβ32
  have hbfh_t := hbfh hRH ht_ge12 hx2 (hxT.trans htIcc.1) hβ_pos hβ32 hβL_ge
  have hζα_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith)
  have hζβ_ne : riemannZeta (((1 / 2 + (α + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half_RH hRH hβ_pos (by linarith)
  have hnormα : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζα_ne
  have hnormβ : 0 < ‖riemannZeta (((1 / 2 + (α + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr hζβ_ne
  have hlog_split : Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) =
      Real.log (‖riemannZeta (((1 / 2 + α + lambda_unit / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) +
      Real.log (‖riemannZeta (((1 / 2 + (α + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) := by
    have hadd : (1 / 2 + α + lambda_unit / Real.log x : ℝ) = 1 / 2 + (α + lambda_unit / Real.log x) := by ring
    rw [hadd, Real.log_div hnormβ.ne' hnormα.ne', Real.log_inv, Real.log_inv]; ring
  have h1mβ_pos : 0 < 1 - Real.exp (-((α + lambda_unit / Real.log x) * Real.log x)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos]))
  have h1mβ_le : 1 - Real.exp (-lambda_unit) ≤ 1 - Real.exp (-((α + lambda_unit / Real.log x) * Real.log x)) := by
    linarith [Real.exp_le_exp.mpr (show -((α + lambda_unit / Real.log x) * Real.log x) ≤ -lambda_unit by linarith)]
  have hlog_mono : Real.log (1 / (1 - Real.exp (-((α + lambda_unit / Real.log x) * Real.log x)))) ≤
      Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
    Real.log_le_log (one_div_pos.mpr h1mβ_pos) (one_div_le_one_div_of_le h1m_lu h1mβ_le)
  have hlogt_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [htIcc.1, hZ.2.2.1, Real.pi_pos]))
  have hlogt_le : Real.log (t / (2 * Real.pi)) ≤ Real.log T₀ :=
    log_t_div_two_pi_le_log hT_ee2 htIcc.1 htIcc.2
  have hslope_le : ((κ δ + lam / 2) * lambda_unit + Real.log (1 / (1 - Real.exp (-lambda_unit)))) *
      (Real.log (t / (2 * Real.pi)) / Real.log x) ≤ C_sl * (Real.log T₀ / Real.log x) :=
    mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right hlogt_le hlogx.le)
      (div_nonneg hlogt_nn hlogx.le) (by linarith)
  have hcomb : Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
      -ccPrimeSum x (α * Real.log x + lambda_unit) t + C_sl * (Real.log T₀ / Real.log x) + C_maj := by
    rw [hβL_eq] at hbfh_t
    have hmul : (Real.log (t / (2 * Real.pi)) / Real.log x) *
        Real.log (1 / (1 - Real.exp (-(α * Real.log x + lambda_unit)))) ≤
        (Real.log (t / (2 * Real.pi)) / Real.log x) * Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
      mul_le_mul_of_nonneg_left (by rwa [hβL_eq] at hlog_mono) (div_nonneg hlogt_nn hlogx.le)
    have hsh_rew : (κ δ + lam / 2) * (lambda_unit / Real.log x) * Real.log (t / (2 * Real.pi)) =
        (κ δ + lam / 2) * lambda_unit * (Real.log (t / (2 * Real.pi)) / Real.log x) := by ring
    dsimp only [C_maj]
    linarith [hlog_split, hshift, hbfh_t, hmul, hsh_rew, hslope_le]
  have hrew : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
      Real.exp (2 * k * Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)) := by
    rw [Real.rpow_def_of_pos hnormα, Real.log_inv]; congr 1; ring
  rw [hrew]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcomb (by positivity))

/-- **Headline `companion-result` Thm. 1(1) — Zero-Hard-Gap `I_neg_subset` on `G_bulk ∩ E_good_gap` (ALL `0 ≤ α ≤ 1/2`):**
Uniform down to `α = 0` with ZERO spacing or simplicity assumptions on `E`! -/
theorem zero_hardgap_I_neg_subset_E_good_gap {δ lam k : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) (hk : 0 < k) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
        RiemannHypothesis → ZeroHardGapSplit δ T₀ E →
        0 ≤ α → α ≤ 1 / 2 →
        I_neg_subset k α T₀ (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E) ≤ C_k * (logScale T₀ α) ^ (k ^ 2) := by
  obtain ⟨C_bfh, hC_bfh, hbfh⟩ := bfh_lemma21 HardGapBarrier1.lambda_unit_pos
  obtain ⟨C_gap, hC_gap, hgap⟩ := zero_hardgap_vertical_shift_E_good_gap hδ0 hδ_half
  have h1m_lu : 0 < 1 - Real.exp (-lambda_unit) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos]))
  set C_sl : ℝ := max 1 ((κ δ + lam / 2) * lambda_unit + Real.log (1 / (1 - Real.exp (-lambda_unit))))
  set C_maj : ℝ := C_gap + C_bfh
  have hCsl1 : 1 ≤ C_sl := le_max_left _ _
  have hCmaj_pos : 0 < C_maj := by linarith
  obtain ⟨C_k, hCk, hhar⟩ := continuous_harper_subset_bound hk hCsl1 hCmaj_pos
  refine ⟨C_k, hCk, fun {T₀ α E} hT₀ hRH hZ hα0 hα_half => ?_⟩
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := by linarith
  refine hhar hT₀ ((measurableSet_G_bulk E (by linarith [hZ.2.2.1, Real.pi_pos]) hlam).inter
    (measurableSet_E_good_gap hZ.2.2.1 E)) hα0 hα_half ?_
  intro t ⟨htIcc, htG, htE⟩ x hx2 hxT hβ32
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hΔ : 0 < lambda_unit / Real.log x := div_pos HardGapBarrier1.lambda_unit_pos hlogx
  have hβ_pos : 0 < α + lambda_unit / Real.log x := by linarith
  have ht_ge12 : 12 ≤ t := by linarith [htIcc.1, hZ.2.2.1, Real.pi_gt_three]
  have hβL_eq : (α + lambda_unit / Real.log x) * Real.log x = α * Real.log x + lambda_unit := by
    field_simp [hlogx.ne']
  have hβL_ge : lambda_unit ≤ (α + lambda_unit / Real.log x) * Real.log x := by
    rw [hβL_eq]; linarith [mul_nonneg hα0 hlogx.le]
  have hshift := hgap hRH hZ hlam htG htE hα0 hΔ hβ32
  have hbfh_t := hbfh hRH ht_ge12 hx2 (hxT.trans htIcc.1) hβ_pos hβ32 hβL_ge
  have hζα_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · intro h0
      have h0' : riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0 := by simpa using h0
      by_cases ht_in_E : t ∈ E
      · have hsep := hl_good_dist_ge_pi_div (by linarith [hZ.2.2.1, Real.pi_pos]) hlam htG.2 ht_in_E
          (zero_hardgap_bad_mult_ge_one hZ t ht_in_E)
        rw [sub_self, abs_zero] at hsep
        have hLT : 0 < L_T T₀ := L_T_pos (by linarith [hZ.2.2.1, Real.pi_pos])
        linarith [div_pos Real.pi_pos (mul_pos hlam hLT)]
      · have hd := htE.2.2 t h0' ht_in_E
        rw [sub_self, abs_zero] at hd
        have hLt_pos : 0 < Real.log (t / (2 * Real.pi)) :=
          Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [htIcc.1, hZ.2.2.1]))
        linarith [div_pos (by positivity : 0 < 2 * Real.pi * δ) hLt_pos]
    · exact riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith)
  have hζβ_ne : riemannZeta (((1 / 2 + (α + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half_RH hRH hβ_pos (by linarith)
  have hnormα : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζα_ne
  have hnormβ : 0 < ‖riemannZeta (((1 / 2 + (α + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr hζβ_ne
  have hlog_split : Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) =
      Real.log (‖riemannZeta (((1 / 2 + α + lambda_unit / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) +
      Real.log (‖riemannZeta (((1 / 2 + (α + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) := by
    have hadd : (1 / 2 + α + lambda_unit / Real.log x : ℝ) = 1 / 2 + (α + lambda_unit / Real.log x) := by ring
    rw [hadd, Real.log_div hnormβ.ne' hnormα.ne', Real.log_inv, Real.log_inv]; ring
  have h1mβ_pos : 0 < 1 - Real.exp (-((α + lambda_unit / Real.log x) * Real.log x)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos]))
  have h1mβ_le : 1 - Real.exp (-lambda_unit) ≤ 1 - Real.exp (-((α + lambda_unit / Real.log x) * Real.log x)) := by
    linarith [Real.exp_le_exp.mpr (show -((α + lambda_unit / Real.log x) * Real.log x) ≤ -lambda_unit by linarith)]
  have hlog_mono : Real.log (1 / (1 - Real.exp (-((α + lambda_unit / Real.log x) * Real.log x)))) ≤
      Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
    Real.log_le_log (one_div_pos.mpr h1mβ_pos) (one_div_le_one_div_of_le h1m_lu h1mβ_le)
  have hlogt_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [htIcc.1, hZ.2.2.1, Real.pi_pos]))
  have hlogt_le : Real.log (t / (2 * Real.pi)) ≤ Real.log T₀ :=
    log_t_div_two_pi_le_log hT_ee2 htIcc.1 htIcc.2
  have hslope_le : ((κ δ + lam / 2) * lambda_unit + Real.log (1 / (1 - Real.exp (-lambda_unit)))) *
      (Real.log (t / (2 * Real.pi)) / Real.log x) ≤ C_sl * (Real.log T₀ / Real.log x) :=
    mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right hlogt_le hlogx.le)
      (div_nonneg hlogt_nn hlogx.le) (by linarith)
  have hcomb : Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
      -ccPrimeSum x (α * Real.log x + lambda_unit) t + C_sl * (Real.log T₀ / Real.log x) + C_maj := by
    rw [hβL_eq] at hbfh_t
    have hmul : (Real.log (t / (2 * Real.pi)) / Real.log x) *
        Real.log (1 / (1 - Real.exp (-(α * Real.log x + lambda_unit)))) ≤
        (Real.log (t / (2 * Real.pi)) / Real.log x) * Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
      mul_le_mul_of_nonneg_left (by rwa [hβL_eq] at hlog_mono) (div_nonneg hlogt_nn hlogx.le)
    have hsh_rew : (κ δ + lam / 2) * (lambda_unit / Real.log x) * Real.log (t / (2 * Real.pi)) =
        (κ δ + lam / 2) * lambda_unit * (Real.log (t / (2 * Real.pi)) / Real.log x) := by ring
    dsimp only [C_maj]
    linarith [hlog_split, hshift, hbfh_t, hmul, hsh_rew, hslope_le]
  have hrew : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
      Real.exp (2 * k * Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)) := by
    rw [Real.rpow_def_of_pos hnormα, Real.log_inv]; congr 1; ring
  rw [hrew]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcomb (by positivity))

/-- **Surviving Bulk Bridge to `B25MultiscaleBulk` & `B25OptLambdaHarper`:**
Excising any bad set `E : Set ℝ` from `B_L T C₀ C₁` or `B_W T M₀ C₀ (C_H / L_2 T)` preserves the
full `B25OptLambdaHarper` `M_hor_subset` and `J_neg_subset` bulk bounds directly on the surviving
good zeros `{ρ | ρ.im ∉ E}`! -/
theorem zero_hardgap_B25_bulk_bridge {k M₀ C₀ C₁ C_H : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hM₀ : 1 ≤ M₀) (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 < C_H) :
    (∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ (T : ℝ) (E : Set ℝ), T₀ ≤ T →
        M_hor_subset k T (alpha0 T) (B_L T C₀ C₁ ∩ {ρ : ℂ | ρ.im ∉ E}) ≤
          K_Har * T * (L_T T) ^ (1 + k ^ 2) ∧
        J_neg_subset k T (B_L T C₀ C₁ ∩ {ρ : ℂ | ρ.im ∉ E}) ≤
          C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)) ∧
    (∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ (T : ℝ) (E : Set ℝ), T₀ ≤ T →
        J_neg_subset k T (B_W T M₀ C₀ (C_H / L_2 T) ∩ {ρ : ℂ | ρ.im ∉ E}) ≤
          C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)) := by
  obtain ⟨K₁, T₁, hK₁, hT₁, hBL⟩ := f146_M_hor_and_J_neg_B_L_bound hRH hk hC₀ hC₁
  obtain ⟨K₂, T₂, hK₂, hT₂, hBW⟩ := f146_J_neg_B_W_bound hRH hk hM₀ hC₀ hCH
  refine ⟨⟨K₁, T₁, hK₁, hT₁, fun T E hT => ?_⟩, ⟨K₂, T₂, hK₂, hT₂, fun T E hT => ?_⟩⟩
  · exact ⟨(M_hor_subset_mono k T (alpha0 T) Set.inter_subset_left).trans (hBL T hT).1,
           (J_neg_subset_mono k T Set.inter_subset_left).trans (hBL T hT).2⟩
  · exact (J_neg_subset_mono k T Set.inter_subset_left).trans (hBW T hT)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `zero_hardgap_I_neg_subset_shifted` and `zero_hardgap_B25_bulk_bridge`
instantiate cleanly at `δ = 1/4, lam = 1/2, k = 1, c = 1`. -/
example (hRH : RiemannHypothesis) :
    (∃ C_k : ℝ, 0 < C_k ∧
      ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
        RiemannHypothesis → ZeroHardGapSplit (1 / 4) T₀ E →
        1 / Real.log T₀ ≤ α → α ≤ 1 / 2 →
        I_neg_subset 1 α T₀ (G_bulk E T₀ (1 / 2)) ≤ C_k * (min (Real.log T₀) (1 / α)) ^ ((1 : ℝ) ^ 2)) ∧
    (∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ (T : ℝ) (E : Set ℝ), T₀ ≤ T →
        J_neg_subset 1 T (B_W T 3 200 (1 / L_2 T) ∩ {ρ : ℂ | ρ.im ∉ E}) ≤
          (200 : ℝ) ^ (1 : ℝ) * K_Har * T * (L_T T) ^ (((1 : ℝ) - 1) ^ 2)) :=
  ⟨zero_hardgap_I_neg_subset_shifted (by norm_num) (by norm_num) (by norm_num) one_pos one_pos,
   (zero_hardgap_B25_bulk_bridge (C₁ := 0) hRH one_pos (by norm_num) (by norm_num) le_rfl one_pos).2⟩

end BallotBessel.ShellBase
