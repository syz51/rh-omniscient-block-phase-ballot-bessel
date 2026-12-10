/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.ShellBase.P6C1_ZeroHardGapNearTransfer
import BallotBessel.ShellBase.AlgebraicCore

/-!
# Paper B2-2 Wave 1A — Sub-Microscopic Zero-Hard-Gap Bulk `I_{-1}(α; G(λ)) ≪_{δ, λ} α⁻¹` (`companion-result` Thm. 1(2))

100% pure-Mathlib closure of `companion-result` Theorem 1(2) (`0` `sorry`, standard axioms, zero analytic-bridge
structures, zero spacing or simplicity assumptions on the bad zero set `E`):
- `zero_hardgap_submicroscopic_I_neg_on_G`: for EVERY `δ ∈ (0, 1/2]` and `lam > 0`, there exists
  `C_{δ, lam} > 0` such that for ALL `T₀ ≥ exp 10`, ALL finite bad zero sets `E : Finset ℝ`
  (with arbitrary close pairs, clusters, or higher multiplicities), and ALL `α ∈ (0, 1/2]`
  down to `α → 0⁺`, under `RiemannHypothesis` and `ZeroHardGapSplit δ T₀ E`:
  `I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_{δ, lam} / α`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Metric Real Set Filter Topology
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.SubharmonicDisk
open MultiscaleBulk.Bulk
open BallotBessel.ShellBase.AlgebraicCore

namespace BallotBessel.ShellBase

noncomputable section

set_option maxHeartbeats 800000 in
/-- **Headline `companion-result` Thm. 1(2) — Sub-Microscopic Bulk Negative Moment on `G_bulk E T₀ lam`:**
For EVERY `δ ∈ (0, 1/2]` and `lam > 0`, there exists `C_{δ, lam} > 0` such that for ALL
`T₀ ≥ exp 10`, ALL finite bad zero sets `E : Finset ℝ` (ZERO spacing or simplicity assumptions
on `E`), and ALL `α ∈ (0, 1/2]` down to `α → 0⁺`:
`I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_{δ, lam} / α`. -/
theorem zero_hardgap_submicroscopic_I_neg_on_G {δ lam : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) :
    ∃ C_sub : ℝ, 0 < C_sub ∧
      ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp 10 ≤ T₀ →
        RiemannHypothesis → ZeroHardGapSplit δ T₀ E →
        0 < α → α ≤ 1 / 2 →
        I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_sub / α := by
  set M_lam : ℝ := max 1 lam
  have hM1 : 1 ≤ M_lam := le_max_left 1 lam
  have hMlam : lam ≤ M_lam := le_max_right 1 lam
  have hM_pos : 0 < M_lam := lt_of_lt_of_le one_pos hM1
  set c_cut : ℝ := 1 / (4 * M_lam)
  have hc_cut : 0 < c_cut := by positivity
  set c_two : ℝ := 1 / (2 * M_lam)
  have hc_two : 0 < c_two := by positivity
  obtain ⟨C_har1, hChar1, hHar1⟩ := zero_hardgap_I_neg_subset_shifted hδ0 hδ_half hlam one_pos hc_cut
  obtain ⟨C_har2, hChar2, hHar2⟩ := zero_hardgap_I_neg_subset_shifted hδ0 hδ_half (by positivity : 0 < 2 * lam) one_pos hc_two
  obtain ⟨C_egap, hCegap, hEgap⟩ := zero_hardgap_I_neg_subset_E_good_gap hδ0 hδ_half hlam one_pos
  obtain ⟨C_had, hChad, hHad⟩ := zero_hardgap_hadamard_euler_near_zero_ratio hδ0 hδ_half hlam
  obtain ⟨C_bdy, hCbdy, hBdy⟩ := zero_hardgap_pointwise_shifted_littlewood_bound hδ0 hδ_half hlam
  set K_lor : ℝ := 8 * δ * M_lam + 9
  set M_ov : ℝ := 2 + 1 / (4 * Real.pi * δ * M_lam)
  set C_int : ℝ := C_had * K_lor * M_ov * C_har2
  set C_end : ℝ := (2 * (2 + 1 / (8 * Real.pi * δ * M_lam))) * (C_had * C_bdy * (Real.pi * K_lor))
  set C_sub : ℝ := max C_har1 (C_egap + C_int + C_end)
  refine ⟨C_sub, by positivity, fun {T₀ α E} hT10 hRH hZ hα0 hα_half => ?_⟩
  have hT₀ : Real.exp (Real.exp 2) + 1 ≤ T₀ := by
    have he2_lt8 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have h1 : Real.exp (Real.exp 2) < Real.exp 8 := Real.exp_lt_exp.mpr he2_lt8
    have h2 : Real.exp 8 + 1 ≤ Real.exp 10 := by
      have : Real.exp 10 = Real.exp 8 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have he2_ge2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have he8_ge1 : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
      nlinarith
    linarith
  have hL := Lstar_bounds hT₀
  set Lstar : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  have hL_gt8 : 8 < Lstar := by
    have hlogT_ge10 : 10 ≤ Real.log T₀ := by
      rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos 10) hT10
    have hlog_2pi3_lt1 : Real.log (2 * Real.pi / 3) < 1 := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      linarith [Real.pi_lt_four, Real.exp_one_gt_d9]
    have hLstar_eq : Lstar = Real.log T₀ - Real.log (2 * Real.pi / 3) := by
      dsimp only [Lstar]
      rw [show 3 * T₀ / (2 * Real.pi) = T₀ / (2 * Real.pi / 3) by field_simp [Real.pi_ne_zero],
          Real.log_div (lt_of_lt_of_le (Real.exp_pos 10) hT10).ne' (by positivity)]
    linarith
  have hL_pos : 0 < Lstar := by linarith
  have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos 10) hT10
  have hT₀_2pi : 2 * Real.pi < T₀ := by linarith [hZ.2.2.1, Real.pi_pos]
  have hG_meas : MeasurableSet (G_bulk E T₀ lam) := measurableSet_G_bulk E hT₀_2pi hlam
  have hG2_meas : MeasurableSet (G_bulk E T₀ (2 * lam)) := measurableSet_G_bulk E hT₀_2pi (by positivity)
  by_cases hα_big : c_cut / Real.log T₀ ≤ α
  · have h1 := hHar1 hT₀ hRH hZ hα_big hα_half
    have hmin : (min (Real.log T₀) (1 / α)) ^ ((1 : ℝ) ^ 2) ≤ 1 / α := by
      rw [one_pow, Real.rpow_one]; exact min_le_right _ _
    calc I_neg_subset 1 α T₀ (G_bulk E T₀ lam)
        ≤ C_har1 * (min (Real.log T₀) (1 / α)) ^ ((1 : ℝ) ^ 2) := h1
      _ ≤ C_har1 * (1 / α) := mul_le_mul_of_nonneg_left hmin hChar1.le
      _ ≤ C_sub * (1 / α) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = C_sub / α := by ring
  · push Not at hα_big
    set r : ℝ := 1 / (4 * M_lam * Lstar)
    set σ₀ : ℝ := 3 * r
    set R_loc : ℝ := Real.pi * δ / Lstar
    set h_min : ℝ := 2 * Real.pi * δ / Lstar
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hR_pos : 0 < R_loc := by dsimp only [R_loc]; positivity
    have hh_pos : 0 < h_min := by dsimp only [h_min]; positivity
    have hσ₀_eq : σ₀ = 3 / (4 * M_lam * Lstar) := by dsimp only [σ₀, r]; ring
    have hα_le_r : α ≤ r := by
      have h1 : c_cut / Real.log T₀ ≤ c_cut / Lstar :=
        div_le_div_of_nonneg_left hc_cut.le hL_pos hL.2.2.1.le
      have h2 : c_cut / Lstar = r := by dsimp only [c_cut, r]; field_simp [hM_pos.ne', hL_pos.ne']
      linarith
    have hα_le_σ₀ : α ≤ σ₀ := by dsimp only [σ₀]; linarith
    -- Collar radius `r ≤ 1 / (4 * τ)` for `hl_good_collar_doubling`
    have hr_le_collar : r ≤ 1 / (4 * (lam * L_T T₀ / (2 * Real.pi))) := by
      have hLT_pos : 0 < L_T T₀ := L_T_pos hT₀_2pi
      have hLT_le : L_T T₀ ≤ Lstar := by
        unfold L_T
        exact Real.log_le_log (div_pos hT_pos (by positivity))
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have hrew : 1 / (4 * (lam * L_T T₀ / (2 * Real.pi))) = Real.pi / (2 * lam * L_T T₀) := by
        field_simp [hlam.ne', hLT_pos.ne', Real.pi_pos.ne']; ring
      rw [hrew]; dsimp only [r]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 2 * lam * L_T T₀ ≤ 4 * M_lam * Lstar := by nlinarith [hMlam, hLT_le, hLT_pos]
      calc 1 * (2 * lam * L_T T₀) = 2 * lam * L_T T₀ := one_mul _
        _ ≤ 4 * M_lam * Lstar := h1
        _ ≤ Real.pi * (4 * M_lam * Lstar) := le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
    obtain ⟨S_good, hS_mem, hS_cov, hS_sep, _⟩ := zero_hardgap_near_zeros_finset hRH hZ
    set S_hit : Finset ℝ := S_good.filter (fun γ => T₀ - R_loc ≤ γ ∧ γ ≤ 2 * T₀ + R_loc)
    set S_int : Finset ℝ := S_hit.filter (fun γ => T₀ + (R_loc + r) ≤ γ ∧ γ ≤ 2 * T₀ - (R_loc + r))
    set S_bdy : Finset ℝ := S_hit.filter (fun γ => ¬(T₀ + (R_loc + r) ≤ γ ∧ γ ≤ 2 * T₀ - (R_loc + r)))
    set f : ℝ → ℝ := fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ)
    set fG : ℝ → ℝ := (G_bulk E T₀ lam).indicator f
    have hf_cont : ContinuousOn f (Set.Icc T₀ (2 * T₀)) := by
      have h := continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + α) (b := 1 / 2 + α)
        (u₁ := T₀) (u₂ := 2 * T₀) (p := 1) (by linarith) hT_pos
      intro u hu
      have hline : Continuous (fun y : ℝ => ((1 / 2 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hc : ContinuousOn (fun y : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))))
          (Set.Icc T₀ (2 * T₀)) :=
        h.comp hline.continuousOn fun y hy => ⟨⟨by simp, by simp⟩, by simpa using hy⟩
      exact (hc u hu).congr (fun y _ => by simp [f]) (by simp [f])
    have hf_int : IntegrableOn f (Set.Icc T₀ (2 * T₀)) := hf_cont.integrableOn_Icc
    have hfG_int : IntegrableOn fG (Set.Icc T₀ (2 * T₀)) := hf_int.indicator hG_meas
    have hf_nn : ∀ u, 0 ≤ f u := fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hfG_nn : ∀ u, 0 ≤ fG u := fun u => Set.indicator_nonneg (fun _ _ => hf_nn _) u
    -- Pointwise cover of `G_bulk`: every `u ∈ G_bulk` is either in `G_bulk ∩ E_good_gap` or in some `J_γ` (`γ ∈ S_hit`)!
    have hcov_pt : ∀ u ∈ Set.Icc T₀ (2 * T₀),
        fG u ≤ (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E).indicator f u +
          ∑ γ ∈ S_hit, (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u := by
      intro u hu
      by_cases huG : u ∈ G_bulk E T₀ lam
      · by_cases hhit : ∃ γ ∈ S_hit, u ∈ Set.Icc (γ - R_loc) (γ + R_loc)
        · obtain ⟨γ, hγ, huγ⟩ := hhit
          have hsingle := Finset.single_le_sum (f := fun x => (Set.Icc (x - R_loc) (x + R_loc)).indicator fG u)
            (fun _ _ => Set.indicator_nonneg (fun _ _ => hfG_nn _) _) hγ
          rw [Set.indicator_of_mem huγ] at hsingle
          linarith [Set.indicator_nonneg (s := G_bulk E T₀ lam ∩ E_good_gap δ T₀ E) (f := f) (fun _ _ => hf_nn _) u]
        · push Not at hhit
          have hu_E : u ∈ E_good_gap δ T₀ E := by
            refine ⟨hu.1, hu.2, fun γ hζγ hγE => ?_⟩
            have hlog_u_pos : 0 < Real.log (u / (2 * Real.pi)) :=
              Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [hZ.2.2.1, hu.1]))
            have hlog_u_ge : Real.log (T₀ / (2 * Real.pi)) ≤ Real.log (u / (2 * Real.pi)) :=
              Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hu.1 (by positivity))
            have hR_ge : (1 / 4 : ℝ) * (2 * Real.pi * δ / Real.log (u / (2 * Real.pi))) ≤ R_loc := by
              dsimp only [R_loc]
              rw [show (1 / 4 : ℝ) * (2 * Real.pi * δ / Real.log (u / (2 * Real.pi))) =
                  Real.pi * δ / (2 * Real.log (u / (2 * Real.pi))) by ring]
              exact div_le_div_of_nonneg_left (by positivity) hL_pos (by linarith [hL.2.2.2])
            by_cases hγ_near : T₀ - R_loc ≤ γ ∧ γ ≤ 2 * T₀ + R_loc
            · have hR_le : R_loc ≤ 1 := by
                dsimp only [R_loc]; rw [div_le_one hL_pos]; nlinarith [Real.pi_lt_four, hδ_half, hL_gt8]
              have hT_gt2 : 2 < T₀ := by linarith [hZ.2.2.1, Real.pi_gt_three]
              have hγ_S : γ ∈ S_good := by
                have hnt : Zeta23.IsNontrivialZero ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) :=
                  ⟨hζγ, by simp, by simp; norm_num⟩
                have hcov := hS_cov ⟨(1 / 2 : ℂ) + (γ : ℂ) * Complex.I, hnt⟩
                  (by simp; exact ⟨by linarith [hγ_near.1, hR_le, hT_gt2], by linarith [hγ_near.2, hR_le, hT_gt2]⟩)
                rcases hcov with h | h
                · simpa using h
                · exfalso; exact hγE (by simpa using h)
              have hnot := hhit γ (Finset.mem_filter.mpr ⟨hγ_S, hγ_near⟩)
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
              have habs : R_loc < |u - γ| := by
                rcases hnot with h | h
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              linarith
            · rw [not_and_or, not_le, not_le] at hγ_near
              have habs : R_loc ≤ |u - γ| := by
                rcases hγ_near with h | h
                · rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.1]
                · rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2]
              linarith
          rw [Set.indicator_of_mem (s := G_bulk E T₀ lam ∩ E_good_gap δ T₀ E) ⟨huG, hu_E⟩]
          have hfG_eq : fG u = f u := Set.indicator_of_mem huG f
          rw [hfG_eq]
          linarith [Finset.sum_nonneg (s := S_hit) fun x _ =>
            Set.indicator_nonneg (s := Set.Icc (x - R_loc) (x + R_loc)) (f := fG) (fun _ _ => hfG_nn _) u]
      · have h1 : fG u = 0 := Set.indicator_of_notMem huG f
        rw [h1]
        exact add_nonneg (Set.indicator_nonneg (fun _ _ => hf_nn _) u)
          (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => hfG_nn _) u)
    have hE_int : IntegrableOn ((G_bulk E T₀ lam ∩ E_good_gap δ T₀ E).indicator f) (Set.Icc T₀ (2 * T₀)) :=
      hf_int.indicator (hG_meas.inter (measurableSet_E_good_gap hZ.2.2.1 E))
    have hJ_int : ∀ γ ∈ S_hit, IntegrableOn ((Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG) (Set.Icc T₀ (2 * T₀)) :=
      fun _ _ => hfG_int.indicator measurableSet_Icc
    have hint_cov : ∫ u in Set.Icc T₀ (2 * T₀), fG u ≤
        (∫ u in Set.Icc T₀ (2 * T₀), (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E).indicator f u) +
        (∑ γ ∈ S_int, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u) +
        (∑ γ ∈ S_bdy, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u) := by
      have h1 := MeasureTheory.setIntegral_mono_on hfG_int
        (hE_int.add (MeasureTheory.integrable_finsetSum S_hit hJ_int)) measurableSet_Icc hcov_pt
      have h1' : ∫ u in Set.Icc T₀ (2 * T₀), fG u ≤
          ∫ u in Set.Icc T₀ (2 * T₀), ((G_bulk E T₀ lam ∩ E_good_gap δ T₀ E).indicator f u +
            ∑ γ ∈ S_hit, (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u) := h1
      have hadd := MeasureTheory.integral_add hE_int (MeasureTheory.integrable_finsetSum S_hit hJ_int)
      have hsum_eq := MeasureTheory.integral_finsetSum S_hit hJ_int
      rw [hadd, hsum_eq,
          ← Finset.sum_filter_add_sum_filter_not S_hit
            (fun γ => T₀ + (R_loc + r) ≤ γ ∧ γ ≤ 2 * T₀ - (R_loc + r))] at h1'
      linarith
    -- Part A: `G_bulk ∩ E_good_gap`
    have hpartA : (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀),
        (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E).indicator f u ≤ C_egap / α := by
      have h1 := hEgap hT₀ hRH hZ hα0.le hα_half
      have hT_e1 : Real.exp 1 ≤ T₀ := (Real.exp_le_exp.mpr (by norm_num)).trans hT10
      rw [logScale_eq_min hT_e1 hα0, one_pow, Real.rpow_one] at h1
      have hI_eq : I_neg_subset 1 α T₀ (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E) =
          (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E).indicator f u := by
        unfold I_neg_subset
        rw [MeasureTheory.setIntegral_indicator (hG_meas.inter (measurableSet_E_good_gap hZ.2.2.1 E))]
        simp [f, mul_one]
      rw [← hI_eq]
      calc I_neg_subset 1 α T₀ (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E)
          ≤ C_egap * min (Real.log T₀) (1 / α) := h1
        _ ≤ C_egap * (1 / α) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCegap.le
        _ = C_egap / α := by ring
    -- Scaled Lorentzian integral bound: `∫_{γ-R_loc}^{γ+R_loc} (σ₀² + (u-γ)²) / (α² + (u-γ)²) ≤ π r² K_lor / α`
    have hlor_int : ∀ γ : ℝ,
        ∫ u in Set.Icc (γ - R_loc) (γ + R_loc), (σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2) ≤
          (Real.pi * r ^ 2 * K_lor) / α := fun γ => by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hsub := intervalIntegral.integral_comp_sub_right
        (f := fun v : ℝ => (σ₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2)) (a := γ - R_loc) (b := γ + R_loc) γ
      simp only [sub_sub_cancel_left, add_sub_cancel_left] at hsub
      rw [hsub]
      have h1 := lorentzian_ratio_integral_bound hα0 hα_le_σ₀ hR_pos.le
      have hR_eq : 2 * R_loc = 8 * Real.pi * δ * M_lam * r := by
        dsimp only [R_loc, r]; field_simp [hM_pos.ne', hL_pos.ne']; ring
      have hr_le : r ≤ r ^ 2 / α := by
        rw [le_div_iff₀ hα0]; nlinarith
      have h2R : 2 * R_loc ≤ 8 * Real.pi * δ * M_lam * (r ^ 2 / α) := by
        rw [hR_eq]; exact mul_le_mul_of_nonneg_left hr_le (by positivity)
      have htot : 8 * Real.pi * δ * M_lam * (r ^ 2 / α) + Real.pi * σ₀ ^ 2 / α =
          (Real.pi * r ^ 2 * K_lor) / α := by
        dsimp only [σ₀, K_lor]; ring
      linarith
    -- Part B: Interior good zeros `S_int` via collar doubling + subharmonic disk mean-value + Fubini on `G_bulk(2λ)`
    set R_tot : Set ℂ := rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) T₀ (2 * T₀)
    set g2 : ℂ → ℝ := fun z => ‖riemannZeta z‖ ^ (-2 : ℝ)
    set g2G : ℂ → ℝ := ({z : ℂ | z.im ∈ G_bulk E T₀ (2 * lam)}).indicator g2
    have hg2_cont : ContinuousOn g2 R_tot := by
      simpa only [g2, mul_one] using continuousOn_zeta_inv_rpow_rectC hRH
        (a := 1 / 2 + 2 * r) (b := 1 / 2 + 4 * r) (u₁ := T₀) (u₂ := 2 * T₀) (p := 1)
        (by linarith) hT_pos
    have hg2_int : IntegrableOn g2 R_tot := hg2_cont.integrableOn_compact (isCompact_rectC _ _ _ _)
    have hstrip_meas : MeasurableSet {z : ℂ | z.im ∈ G_bulk E T₀ (2 * lam)} :=
      hG2_meas.preimage Complex.continuous_im.measurable
    have hg2G_int : IntegrableOn g2G R_tot := hg2_int.indicator hstrip_meas
    have hg2G_nn : ∀ z, 0 ≤ g2G z := fun z => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) z
    have hInt_term : ∀ γ ∈ S_int,
        ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u ≤
          (C_had * K_lor / α) *
            ∫ z in rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r)), g2G z := by
      intro γ hγ
      have hγ_hit : γ ∈ S_hit := (Finset.mem_filter.mp hγ).1
      have hγ_inT : T₀ + (R_loc + r) ≤ γ ∧ γ ≤ 2 * T₀ - (R_loc + r) := (Finset.mem_filter.mp hγ).2
      have hγ_m := hS_mem γ (Finset.mem_filter.mp hγ_hit).1
      set R_γ : Set ℂ := rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r))
      have hRγ_sub : R_γ ⊆ R_tot := fun z hz =>
        ⟨hz.1, ⟨by linarith [hz.2.1, hγ_inT.1], by linarith [hz.2.2, hγ_inT.2]⟩⟩
      set M_γ : ℝ := (1 / (Real.pi * r ^ 2)) * ∫ z in R_γ, g2G z
      have hMγ_nn : 0 ≤ M_γ := mul_nonneg (by positivity)
        (MeasureTheory.setIntegral_nonneg (isCompact_rectC _ _ _ _).measurableSet fun z _ => hg2G_nn z)
      have hpt_γ : ∀ u ∈ Set.Icc T₀ (2 * T₀),
          (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u ≤
            (Set.Icc (γ - R_loc) (γ + R_loc)).indicator
              (fun u => C_had * ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) * M_γ) u := by
        intro u hu
        by_cases huJ : u ∈ Set.Icc (γ - R_loc) (γ + R_loc)
        · rw [Set.indicator_of_mem huJ, Set.indicator_of_mem huJ]
          by_cases huG : u ∈ G_bulk E T₀ lam
          · rw [show fG u = f u from Set.indicator_of_mem huG f]
            have hhad_u := hHad hRH hZ hT₀ hα0 hα_le_r huG hγ_m.1 hγ_m.2.1 hγ_m.2.2.1 hγ_m.2.2.2
              (abs_le.mpr ⟨by linarith [huJ.1], by linarith [huJ.2]⟩)
            rw [← hσ₀_eq] at hhad_u
            set c_u : ℂ := ((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I
            have hdisk_sub : closedBall c_u r ⊆ R_γ := by
              intro z hz
              have hd : ‖z - c_u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
              have hre := (Complex.abs_re_le_norm (z - c_u)).trans hd
              have him := (Complex.abs_im_le_norm (z - c_u)).trans hd
              simp only [c_u, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
                Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add] at hre him
              have hre' := abs_le.mp hre
              have him' := abs_le.mp him
              exact ⟨⟨by dsimp only [σ₀] at hre'; linarith [hre'.1], by dsimp only [σ₀] at hre'; linarith [hre'.2]⟩,
                     ⟨by linarith [huJ.1, him'.1], by linarith [huJ.2, him'.2]⟩⟩
            have hdisk_G2 : ∀ z ∈ ball c_u r, z.im ∈ G_bulk E T₀ (2 * lam) := by
              intro z hz
              have hzR := hRγ_sub (hdisk_sub (Metric.ball_subset_closedBall hz))
              refine ⟨hzR.2, ?_⟩
              have hd : ‖z - c_u‖ ≤ r := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).le
              have him : |z.im - u| ≤ r := by
                have h1 := (Complex.abs_im_le_norm (z - c_u)).trans hd
                simpa [c_u] using h1
              have hτ_pos : 0 < lam * L_T T₀ / (2 * Real.pi) := by
                have := L_T_pos hT₀_2pi; positivity
              have hcol := hl_good_collar_doubling hτ_pos (zero_hardgap_bad_mult_ge_one hZ)
                huG.2 (him.trans hr_le_collar)
              have h2τ : 2 * (lam * L_T T₀ / (2 * Real.pi)) = (2 * lam) * L_T T₀ / (2 * Real.pi) := by ring
              simpa [hlBadSet, h2τ] using hcol
            have hdiff : DiffContOnCl ℂ (fun z => (riemannZeta z)⁻¹) (ball c_u r) := by
              have hd_cl := differentiableOn_inv_riemannZeta_closedBall hRH (c := c_u) (R := r)
                fun z hz => by
                  have hzR := hRγ_sub (hdisk_sub hz)
                  refine ⟨by linarith [hzR.1.1], fun h1 => ?_⟩
                  have him := hzR.2.1; rw [h1] at him; simp at him; linarith [hZ.2.2.1, Real.pi_pos]
              refine ⟨hd_cl.mono Metric.ball_subset_closedBall, ?_⟩
              rw [closure_ball _ hr_pos.ne']; exact hd_cl.continuousOn
            have hmv := holomorphic_norm_rpow_le_disk_avg (R := r) (q := 2) hr_pos (by norm_num) hdiff
            have hpt2 : ∀ z : ℂ, ‖(riemannZeta z)⁻¹‖ ^ (2 : ℝ) = g2 z := fun z => by
              simp only [g2, norm_inv, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
            simp only [hpt2] at hmv
            have hball_eq : ∫ z in ball c_u r, g2 z = ∫ z in ball c_u r, g2G z :=
              MeasureTheory.setIntegral_congr_fun measurableSet_ball fun z hz =>
                (Set.indicator_of_mem (show z ∈ {w : ℂ | w.im ∈ G_bulk E T₀ (2 * lam)} from hdisk_G2 z hz) g2).symm
            have hball_le_R : ∫ z in ball c_u r, g2G z ≤ ∫ z in R_γ, g2G z :=
              MeasureTheory.setIntegral_mono_set (hg2G_int.mono_set hRγ_sub)
                (Filter.Eventually.of_forall hg2G_nn)
                (Filter.Eventually.of_forall (Metric.ball_subset_closedBall.trans hdisk_sub))
            rw [hball_eq] at hmv
            exact hhad_u.trans (mul_le_mul_of_nonneg_left
              (hmv.trans (mul_le_mul_of_nonneg_left hball_le_R (by positivity))) (by positivity))
          · rw [show fG u = 0 from Set.indicator_of_notMem huG f]; positivity
        · rw [Set.indicator_of_notMem huJ, Set.indicator_of_notMem huJ]
      have hlor_cont : Continuous (fun u : ℝ => C_had * ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) * M_γ) :=
        (continuous_const.mul (((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          fun u => (by positivity : (0 : ℝ) < α ^ 2 + (u - γ) ^ 2).ne'))).mul continuous_const
      have hmono := MeasureTheory.setIntegral_mono_on (hJ_int γ hγ_hit)
        ((hlor_cont.continuousOn.integrableOn_Icc).indicator measurableSet_Icc) measurableSet_Icc hpt_γ
      have hsub_int : ∫ u in Set.Icc T₀ (2 * T₀),
            (Set.Icc (γ - R_loc) (γ + R_loc)).indicator
              (fun u => C_had * ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) * M_γ) u ≤
          (C_had * M_γ) * ∫ u in Set.Icc (γ - R_loc) (γ + R_loc), (σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2) := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
        refine (MeasureTheory.setIntegral_mono_set hlor_cont.continuousOn.integrableOn_Icc
          (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall Set.inter_subset_right)).trans_eq ?_
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun _ _ => by ring
      calc _ ≤ (C_had * M_γ) * ((Real.pi * r ^ 2 * K_lor) / α) :=
            (hmono.trans hsub_int).trans (mul_le_mul_of_nonneg_left (hlor_int γ) (by positivity))
        _ = (C_had * K_lor / α) * ∫ z in R_γ, g2G z := by
            dsimp only [M_γ]; field_simp [Real.pi_pos.ne', hr_pos.ne', hα0.ne']
    have hoverlap : ∑ γ ∈ S_int,
        ∫ z in rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r)), g2G z ≤
        M_ov * ∫ z in R_tot, g2G z := by
      have hsum_ind : ∑ γ ∈ S_int,
          ∫ z in rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r)), g2G z =
          ∫ z in R_tot, ∑ γ ∈ S_int,
            (rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r))).indicator g2G z := by
        have hterm : ∀ γ ∈ S_int,
            ∫ z in rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r)), g2G z =
            ∫ z in R_tot, (rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r))).indicator g2G z := by
          intro γ hγ
          have hγ_inT := (Finset.mem_filter.mp hγ).2
          have hsub : rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r)) ⊆ R_tot :=
            fun z hz => ⟨hz.1, ⟨by linarith [hz.2.1, hγ_inT.1], by linarith [hz.2.2, hγ_inT.2]⟩⟩
          rw [MeasureTheory.setIntegral_indicator (isCompact_rectC _ _ _ _).measurableSet,
              Set.inter_eq_right.mpr hsub]
        rw [Finset.sum_congr rfl hterm, ← MeasureTheory.integral_finsetSum]
        intro γ _; exact hg2G_int.indicator (isCompact_rectC _ _ _ _).measurableSet
      rw [hsum_ind, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrable_finsetSum S_int fun _ _ => hg2G_int.indicator (isCompact_rectC _ _ _ _).measurableSet)
        (hg2G_int.const_mul _) (isCompact_rectC _ _ _ _).measurableSet fun z _ => ?_
      have hfilt : ∑ γ ∈ S_int,
          (rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r))).indicator g2G z =
          ((S_int.filter (fun γ => z ∈ rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r)))).card : ℝ) * g2G z := by
        simp_rw [Set.indicator_apply]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hfilt]
      refine mul_le_mul_of_nonneg_right ?_ (hg2G_nn z)
      have hcard := separated_finset_card_le
        (S := S_int.filter (fun γ => z ∈ rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r))))
        (a := z.im - (R_loc + r)) (b := z.im + (R_loc + r)) (Δ := h_min) (by linarith) hh_pos
        (fun γ hγ => by have hzR := (Finset.mem_filter.mp hγ).2; exact ⟨by linarith [hzR.2.2], by linarith [hzR.2.1]⟩)
        (fun x hx y hy hxy => by
          have hxS : x ∈ S_good := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
          have hyS : y ∈ S_good := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact hS_sep x hxS y hyS hlt
          · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hS_sep y hyS x hxS hgt)
      have hspan : (z.im + (R_loc + r) - (z.im - (R_loc + r))) / h_min + 1 = M_ov := by
        dsimp only [R_loc, r, h_min, M_ov]
        field_simp [Real.pi_pos.ne', hδ0.ne', hM_pos.ne', hL_pos.ne']; ring
      linarith
    have hRtot_bd : (1 / T₀) * ∫ z in R_tot, g2G z ≤ C_har2 := by
      have h24 : 2 * r ≤ 4 * r := by linarith
      have hfub := setIntegral_rectC_eq_iterated_integrable (a := 1 / 2 + 2 * r) (b := 1 / 2 + 4 * r)
        (c := T₀) (d := 2 * T₀) (by linarith) (by linarith) hg2G_int
      have hshift := intervalIntegral.integral_comp_add_left
        (f := fun x : ℝ => ∫ y in T₀..(2 * T₀), g2G ((x : ℂ) + (y : ℂ) * Complex.I))
        (a := 2 * r) (b := 4 * r) (1 / 2 : ℝ)
      rw [hfub, ← hshift, ← intervalIntegral.integral_const_mul]
      have hcont_σ : IntervalIntegrable (fun σ : ℝ => (1 / T₀) * ∫ y in T₀..(2 * T₀),
          g2G (((1 / 2 + σ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume (2 * r) (4 * r) := by
        have hmp := Complex.volume_preserving_equiv_real_prod.symm
        have hpre : Complex.measurableEquivRealProd.symm ⁻¹' R_tot =
            Set.Icc (1 / 2 + 2 * r) (1 / 2 + 4 * r) ×ˢ Set.Icc T₀ (2 * T₀) := by
          ext ⟨x, y⟩; simp [R_tot, rectC]; tauto
        have hp_int0 : IntegrableOn (fun p : ℝ × ℝ => g2G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
            (Set.Icc (1 / 2 + 2 * r) (1 / 2 + 4 * r) ×ˢ Set.Icc T₀ (2 * T₀)) := by
          have h1 := (hmp.integrableOn_comp_preimage
            Complex.measurableEquivRealProd.symm.measurableEmbedding (s := R_tot) (f := g2G)).mpr hg2G_int
          rw [hpre] at h1
          exact h1.congr_fun (fun p _ => by dsimp only [Function.comp_apply]; congr 1; apply Complex.ext <;> simp)
            (measurableSet_Icc.prod measurableSet_Icc)
        have hfp : IntegrableOn (fun x : ℝ => ∫ y in Set.Icc T₀ (2 * T₀),
            g2G ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc (1 / 2 + 2 * r) (1 / 2 + 4 * r)) := by
          have hprod : Integrable (fun p : ℝ × ℝ => g2G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
              ((volume.restrict (Set.Icc (1 / 2 + 2 * r) (1 / 2 + 4 * r))).prod
               (volume.restrict (Set.Icc T₀ (2 * T₀)))) := by
            rw [MeasureTheory.Measure.prod_restrict]; exact hp_int0
          exact hprod.integral_prod_left
        have hfp_shift : IntervalIntegrable (fun x : ℝ => ∫ y in T₀..(2 * T₀),
            g2G ((x : ℂ) + (y : ℂ) * Complex.I)) volume (1 / 2 + 2 * r) (1 / 2 + 4 * r) := by
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr ?_
          refine hfp.congr_fun (fun x _ => ?_) measurableSet_Icc
          dsimp only
          rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
        have hcomp := hfp_shift.comp_add_left (1 / 2 : ℝ)
        simpa only [add_sub_cancel_left] using hcomp.const_mul (1 / T₀)
      have hσ_pt : ∀ σ ∈ Set.Icc (2 * r) (4 * r),
          (1 / T₀) * ∫ y in T₀..(2 * T₀), g2G (((1 / 2 + σ : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≤
            C_har2 * (1 / (2 * r)) := by
        intro σ hσ
        have hlo : c_two / Real.log T₀ ≤ σ := by
          have h1 : c_two / Lstar = 2 * r := by dsimp only [c_two, r]; field_simp [hM_pos.ne', hL_pos.ne']; ring
          exact (div_le_div_of_nonneg_left hc_two.le hL_pos hL.2.2.1.le).trans (by linarith [hσ.1])
        have hhi : σ ≤ 1 / 2 := hσ.2.trans (by
          dsimp only [r]
          have h4r : 4 * (1 / (4 * M_lam * Lstar)) = 1 / (M_lam * Lstar) := by
            field_simp [hM_pos.ne', hL_pos.ne']
          rw [h4r, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hM1, hL_gt8])
        have h1 := hHar2 hT₀ hRH hZ hlo hhi
        have hmin : (min (Real.log T₀) (1 / σ)) ^ ((1 : ℝ) ^ 2) ≤ 1 / (2 * r) := by
          rw [one_pow, Real.rpow_one]
          exact (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) hσ.1)
        have hI : I_neg_subset 1 σ T₀ (G_bulk E T₀ (2 * lam)) =
            (1 / T₀) * ∫ y in T₀..(2 * T₀), g2G (((1 / 2 + σ : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
          unfold I_neg_subset
          rw [← MeasureTheory.setIntegral_indicator hG2_meas,
              MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
          congr 1
          refine intervalIntegral.integral_congr fun y _ => ?_
          simp only [g2G, g2, Set.indicator_apply, Set.mem_ofPred_eq,
            Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
            Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
        rw [← hI]; exact h1.trans (mul_le_mul_of_nonneg_left hmin hChar2.le)
      calc _ ≤ ∫ _σ in (2 * r)..(4 * r), (C_har2 * (1 / (2 * r))) :=
            intervalIntegral.integral_mono_on h24 hcont_σ intervalIntegrable_const hσ_pt
        _ = (4 * r - 2 * r) * (C_har2 * (1 / (2 * r))) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = C_har2 := by field_simp [hr_pos.ne']; ring
    have hpartB : (1 / T₀) * ∑ γ ∈ S_int,
        ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u ≤ C_int / α := by
      have h1 : ∑ γ ∈ S_int, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u ≤
          (C_had * K_lor / α) * (M_ov * ∫ z in R_tot, g2G z) := by
        calc _ ≤ ∑ γ ∈ S_int, (C_had * K_lor / α) *
              ∫ z in rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r)), g2G z :=
              Finset.sum_le_sum hInt_term
          _ = (C_had * K_lor / α) * ∑ γ ∈ S_int,
              ∫ z in rectC (1 / 2 + 2 * r) (1 / 2 + 4 * r) (γ - (R_loc + r)) (γ + (R_loc + r)), g2G z :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (C_had * K_lor / α) * (M_ov * ∫ z in R_tot, g2G z) := mul_le_mul_of_nonneg_left hoverlap (by positivity)
      calc (1 / T₀) * _ ≤ (1 / T₀) * ((C_had * K_lor / α) * (M_ov * ∫ z in R_tot, g2G z)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (C_had * K_lor * M_ov / α) * ((1 / T₀) * ∫ z in R_tot, g2G z) := by ring
        _ ≤ (C_had * K_lor * M_ov / α) * C_har2 := mul_le_mul_of_nonneg_left hRtot_bd (by positivity)
        _ = C_int / α := by dsimp only [C_int]; ring
    -- Part C: Boundary good zeros `S_bdy`
    have hBdy_term : ∀ γ ∈ S_bdy,
        (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u ≤
          (C_had * C_bdy * (Real.pi * K_lor)) / α := by
      intro γ hγ
      have hγ_hit : γ ∈ S_hit := (Finset.mem_filter.mp hγ).1
      have hγ_m := hS_mem γ (Finset.mem_filter.mp hγ_hit).1
      have hpt_b : ∀ u ∈ Set.Icc T₀ (2 * T₀),
          (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u ≤
            (Set.Icc (γ - R_loc) (γ + R_loc)).indicator
              (fun u => C_had * ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) * (C_bdy * Real.sqrt T₀)) u := by
        intro u hu
        by_cases huJ : u ∈ Set.Icc (γ - R_loc) (γ + R_loc)
        · rw [Set.indicator_of_mem huJ, Set.indicator_of_mem huJ]
          by_cases huG : u ∈ G_bulk E T₀ lam
          · rw [show fG u = f u from Set.indicator_of_mem huG f]
            have hhad_u := hHad hRH hZ hT₀ hα0 hα_le_r huG hγ_m.1 hγ_m.2.1 hγ_m.2.2.1 hγ_m.2.2.2
              (abs_le.mpr ⟨by linarith [huJ.1], by linarith [huJ.2]⟩)
            have hbdy_u := hBdy hT₀ hRH hZ huG
            rw [← hσ₀_eq] at hhad_u hbdy_u
            exact hhad_u.trans (mul_le_mul_of_nonneg_left hbdy_u (by positivity))
          · rw [show fG u = 0 from Set.indicator_of_notMem huG f]; positivity
        · rw [Set.indicator_of_notMem huJ, Set.indicator_of_notMem huJ]
      have hlor_cont : Continuous (fun u : ℝ => C_had * ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) * (C_bdy * Real.sqrt T₀)) :=
        (continuous_const.mul (((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          fun u => (by positivity : (0 : ℝ) < α ^ 2 + (u - γ) ^ 2).ne'))).mul continuous_const
      have hmono := MeasureTheory.setIntegral_mono_on (hJ_int γ hγ_hit)
        ((hlor_cont.continuousOn.integrableOn_Icc).indicator measurableSet_Icc) measurableSet_Icc hpt_b
      have hsub_int : ∫ u in Set.Icc T₀ (2 * T₀),
            (Set.Icc (γ - R_loc) (γ + R_loc)).indicator
              (fun u => C_had * ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) * (C_bdy * Real.sqrt T₀)) u ≤
          (C_had * (C_bdy * Real.sqrt T₀)) *
            ∫ u in Set.Icc (γ - R_loc) (γ + R_loc), (σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2) := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
        refine (MeasureTheory.setIntegral_mono_set hlor_cont.continuousOn.integrableOn_Icc
          (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall Set.inter_subset_right)).trans_eq ?_
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun _ _ => by ring
      have hsqrt_le : Real.sqrt T₀ * r ^ 2 / T₀ ≤ 1 := by
        have hr_le1 : r ≤ 1 := by dsimp only [r]; rw [div_le_one (by positivity)]; nlinarith [hM1, hL_gt8]
        have hsq_le : r ^ 2 ≤ 1 := by nlinarith
        have hsqrt_ge1 : 1 ≤ Real.sqrt T₀ := by
          rw [Real.le_sqrt (by norm_num) hT_pos.le]; linarith [hT₀_2pi, Real.pi_gt_three]
        have h1 : Real.sqrt T₀ / T₀ ≤ 1 := by
          rw [div_le_one hT_pos]; nlinarith [Real.sq_sqrt hT_pos.le]
        calc Real.sqrt T₀ * r ^ 2 / T₀ = (Real.sqrt T₀ / T₀) * r ^ 2 := by ring
          _ ≤ 1 * 1 := mul_le_mul h1 hsq_le (sq_nonneg r) zero_le_one
          _ = 1 := one_mul 1
      calc (1 / T₀) * _ ≤ (1 / T₀) * ((C_had * (C_bdy * Real.sqrt T₀)) * ((Real.pi * r ^ 2 * K_lor) / α)) :=
            mul_le_mul_of_nonneg_left ((hmono.trans hsub_int).trans (mul_le_mul_of_nonneg_left (hlor_int γ) (by positivity))) (by positivity)
        _ = ((C_had * C_bdy * (Real.pi * K_lor)) / α) * (Real.sqrt T₀ * r ^ 2 / T₀) := by ring
        _ ≤ ((C_had * C_bdy * (Real.pi * K_lor)) / α) * 1 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = (C_had * C_bdy * (Real.pi * K_lor)) / α := mul_one _
    have hSbdy_card : (S_bdy.card : ℝ) ≤ 2 * (2 + 1 / (8 * Real.pi * δ * M_lam)) := by
      set S_lo : Finset ℝ := S_bdy.filter (fun γ => γ < T₀ + (R_loc + r))
      set S_hi : Finset ℝ := S_bdy.filter (fun γ => 2 * T₀ - (R_loc + r) < γ)
      have hsub : S_bdy ⊆ S_lo ∪ S_hi := by
        intro γ hγ
        have hnot := (Finset.mem_filter.mp hγ).2
        rw [not_and_or, not_le, not_le] at hnot
        rcases hnot with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h⟩)
      have hcard_u : (S_bdy.card : ℝ) ≤ (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S_lo S_hi)
      have hlo_c := separated_finset_card_le (S := S_lo) (a := T₀ - R_loc) (b := T₀ + (R_loc + r)) (Δ := h_min)
        (by linarith) hh_pos
        (fun γ hγ => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).2.1,
                      (Finset.mem_filter.mp hγ).2.le⟩)
        (fun x hx y hy hxy => by
          have hxS : x ∈ S_good := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
          have hyS : y ∈ S_good := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact hS_sep x hxS y hyS hlt
          · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hS_sep y hyS x hxS hgt)
      have hhi_c := separated_finset_card_le (S := S_hi) (a := 2 * T₀ - (R_loc + r)) (b := 2 * T₀ + R_loc) (Δ := h_min)
        (by linarith) hh_pos
        (fun γ hγ => ⟨(Finset.mem_filter.mp hγ).2.le,
                      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).2.2⟩)
        (fun x hx y hy hxy => by
          have hxS : x ∈ S_good := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
          have hyS : y ∈ S_good := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact hS_sep x hxS y hyS hlt
          · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hS_sep y hyS x hxS hgt)
      have hspan1 : (T₀ + (R_loc + r) - (T₀ - R_loc)) / h_min + 1 = 2 + 1 / (8 * Real.pi * δ * M_lam) := by
        dsimp only [R_loc, r, h_min]; field_simp [Real.pi_pos.ne', hδ0.ne', hM_pos.ne', hL_pos.ne']; ring
      have hspan2 : (2 * T₀ + R_loc - (2 * T₀ - (R_loc + r))) / h_min + 1 = 2 + 1 / (8 * Real.pi * δ * M_lam) := by
        dsimp only [R_loc, r, h_min]; field_simp [Real.pi_pos.ne', hδ0.ne', hM_pos.ne', hL_pos.ne']; ring
      linarith
    have hpartC : (1 / T₀) * ∑ γ ∈ S_bdy,
        ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u ≤ C_end / α := by
      rw [Finset.mul_sum]
      calc ∑ γ ∈ S_bdy, (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u
          ≤ ∑ _γ ∈ S_bdy, ((C_had * C_bdy * (Real.pi * K_lor)) / α) := Finset.sum_le_sum hBdy_term
        _ = (S_bdy.card : ℝ) * ((C_had * C_bdy * (Real.pi * K_lor)) / α) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (2 + 1 / (8 * Real.pi * δ * M_lam))) * ((C_had * C_bdy * (Real.pi * K_lor)) / α) :=
            mul_le_mul_of_nonneg_right hSbdy_card (by positivity)
        _ = C_end / α := by dsimp only [C_end]; ring
    -- Combine Parts A + B + C!
    have hI_eq : I_neg_subset 1 α T₀ (G_bulk E T₀ lam) = (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), fG u := by
      unfold I_neg_subset
      rw [MeasureTheory.setIntegral_indicator hG_meas]
      simp [f, mul_one]
    rw [hI_eq]
    have hmul_cov := mul_le_mul_of_nonneg_left hint_cov (by positivity : (0 : ℝ) ≤ 1 / T₀)
    have hle_sum : (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), fG u ≤ (C_egap + C_int + C_end) / α := by
      have hdist : (1 / T₀) *
          ((∫ u in Set.Icc T₀ (2 * T₀), (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E).indicator f u) +
           (∑ γ ∈ S_int, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u) +
           (∑ γ ∈ S_bdy, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u)) =
          (1 / T₀) * (∫ u in Set.Icc T₀ (2 * T₀), (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E).indicator f u) +
          (1 / T₀) * (∑ γ ∈ S_int, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u) +
          (1 / T₀) * (∑ γ ∈ S_bdy, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator fG u) := by
        ring
      have hsum_div : C_egap / α + C_int / α + C_end / α = (C_egap + C_int + C_end) / α := by ring
      linarith
    exact hle_sum.trans (div_le_div_of_nonneg_right (le_max_right _ _) hα0.le)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `zero_hardgap_submicroscopic_I_neg_on_G` instantiates cleanly at `δ = 1/4, lam = 1/2`. -/
example :
    ∃ C_sub : ℝ, 0 < C_sub ∧
      ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp 10 ≤ T₀ →
        RiemannHypothesis → ZeroHardGapSplit (1 / 4) T₀ E →
        0 < α → α ≤ 1 / 2 →
        I_neg_subset 1 α T₀ (G_bulk E T₀ (1 / 2)) ≤ C_sub / α :=
  zero_hardgap_submicroscopic_I_neg_on_G (by norm_num) (by norm_num) (by norm_num)

end BallotBessel.ShellBase
