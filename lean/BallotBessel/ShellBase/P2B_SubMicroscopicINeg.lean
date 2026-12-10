/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.ShellBase.P2A_NearZeroTransfer
import BallotBessel.ShellBase.AlgebraicCore
import HardGapBarrier1.SubharmonicDisk.T3C_OverlapAndHolder
import HardGapBarrier1.SubharmonicDisk.T3C_RightStripMoment

/-!
# Pure-AH Cauchy-Pompeiu — Lemma 1 Part B: Sub-Microscopic Hard-Gap `I_{-1}(α, T₀) ≪_δ α⁻¹`

100% pure-Mathlib closure of Lemma 1 (`0` `sorry`, standard axioms only, zero unformalized analytic assumptions):
1. `submicroscopic_I_neg_bound`: for EVERY `δ_gap ∈ (0, 1/2]`, proves
   `I_neg 1 α T₀ ≤ C_δ / α` uniformly for ALL `α ∈ (0, 1/2]` down to `α → 0⁺`
   directly from `RiemannHypothesis` and `HardGap δ_gap T₀` (`T₀ ≥ exp 10`).
2. `submicroscopic_I_neg_extended`: extends cleanly across ALL `α ∈ (0, 3/4]` via
   `I_neg_rpow_right_strip_le`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Metric Real Set Filter Topology
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.SubharmonicDisk
open BallotBessel.ShellBase.AlgebraicCore

namespace BallotBessel.ShellBase

noncomputable section

/-- Measurability of `E_gap δ_gap T₀` (closed subset of `[T₀, 2 T₀]`). -/
lemma measurableSet_E_gap {δ_gap T₀ : ℝ} (hT₀ : 4 * Real.pi < T₀) :
    MeasurableSet (E_gap δ_gap T₀) := by
  have hrew : E_gap δ_gap T₀ = Set.Icc T₀ (2 * T₀) ∩
      ⋂ γ : {γ : ℝ // riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0},
        (Set.Icc T₀ (2 * T₀) ∩
          (fun t : ℝ => |t - γ.1| -
            (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / Real.log (t / (2 * Real.pi)))) ⁻¹' Set.Ici 0) := by
    ext t
    simp only [E_gap, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Ici, sub_nonneg, Subtype.forall]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun γ hγ => ⟨⟨h1, h2⟩, h3 γ hγ⟩⟩,
           fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun γ hγ => (h3 γ hγ).2⟩⟩
  rw [hrew]
  refine (isClosed_Icc.inter (isClosed_iInter fun γ => ?_)).measurableSet
  have hcont : ContinuousOn (fun t : ℝ => |t - γ.1| -
      (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / Real.log (t / (2 * Real.pi))))
      (Set.Icc T₀ (2 * T₀)) := by
    refine ((continuous_id.sub continuous_const).abs).continuousOn.sub
      (continuousOn_const.mul (continuousOn_const.div ?_ fun t ht => ?_))
    · exact ContinuousOn.log (continuousOn_id.div_const _) fun t ht =>
        div_ne_zero (by linarith [ht.1, hT₀, Real.pi_pos]) (by positivity)
    · exact (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [ht.1, hT₀, Real.pi_pos]))).ne'
  exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici

set_option maxHeartbeats 800000 in
/-- **Lemma 1 (Sub-Microscopic Hard-Gap `I_{-1}(α, T₀) ≪_δ α⁻¹`):**
For EVERY `δ_gap ∈ (0, 1/2]`, there exists `C_δ > 0` such that for ALL `T₀ ≥ exp 10`,
under `RiemannHypothesis` and `HardGap δ_gap T₀`, uniformly for ALL `α ∈ (0, 1/2]`
(down to `α → 0⁺`, with ZERO lower cutoff `α ≥ c / log T₀`):
`I_neg 1 α T₀ ≤ C_δ / α`. -/
theorem submicroscopic_I_neg_bound {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_δ : ℝ, 0 < C_δ ∧
      ∀ T₀ α : ℝ, Real.exp 10 ≤ T₀ →
        RiemannHypothesis → HardGap δ_gap T₀ →
        0 < α → α ≤ 1 / 2 →
        I_neg 1 α T₀ ≤ C_δ / α := by
  obtain ⟨C_har1, hChar1, hHar1⟩ := hardgap_harper_I_neg_bound hδ0 hδ_half 1 1 one_pos one_pos
  obtain ⟨C_har2, hChar2, hHar2⟩ := hardgap_harper_I_neg_bound hδ0 hδ_half 1 2 one_pos (by norm_num)
  obtain ⟨C_egap, hCegap, hEgap⟩ := hardgap_harper_I_neg_E_gap hδ0 hδ_half (k := 1) one_pos
  obtain ⟨C_had, hChad, hHad⟩ := hadamard_euler_near_zero_ratio hδ0 hδ_half
  obtain ⟨C_bdy, hCbdy, hBdy⟩ := pointwise_shifted_littlewood_bound hδ0 hδ_half
  set M_ov : ℝ := 3 / (Real.pi * δ_gap) + 1
  set C_int : ℝ := C_had * 10 * M_ov * (2 * C_har2)
  set C_end : ℝ := (2 * (3 / (Real.pi * δ_gap) + 2)) * (C_had * C_bdy * (10 * Real.pi))
  set C_δ : ℝ := max C_har1 (C_egap + C_int + C_end)
  refine ⟨C_δ, by positivity, fun T₀ α hT10 hRH hHG hα0 hα_half => ?_⟩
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
  have hlogT_pos : 0 < Real.log T₀ := lt_trans hL_pos hL.2.2.1
  by_cases hα_big : 1 / Real.log T₀ ≤ α
  · have h1 := hHar1 T₀ α hT₀ hRH hHG hα_big hα_half
    have hmin : (min (Real.log T₀) (1 / α)) ^ ((1 : ℝ) ^ 2) ≤ 1 / α := by
      rw [one_pow, Real.rpow_one]; exact min_le_right _ _
    calc I_neg 1 α T₀ ≤ C_har1 * (min (Real.log T₀) (1 / α)) ^ ((1 : ℝ) ^ 2) := h1
      _ ≤ C_har1 * (1 / α) := mul_le_mul_of_nonneg_left hmin hChar1.le
      _ ≤ C_δ * (1 / α) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = C_δ / α := by ring
  · push Not at hα_big
    have hα_lt_L : α ≤ 1 / Lstar :=
      hα_big.le.trans (one_div_le_one_div_of_le hL_pos hL.2.2.1.le)
    set R_loc : ℝ := Real.pi * δ_gap / Lstar
    set h_min : ℝ := 2 * Real.pi * δ_gap / Lstar
    set σ₀ : ℝ := 3 / Lstar
    have hR_pos : 0 < R_loc := by dsimp only [R_loc]; positivity
    have hh_pos : 0 < h_min := by dsimp only [h_min]; positivity
    obtain ⟨S, hS_mem, hS_cov, hS_sep, _⟩ := hardgap_near_zeros_finset hRH hHG
    set S_hit : Finset ℝ := S.filter (fun γ => T₀ - R_loc ≤ γ ∧ γ ≤ 2 * T₀ + R_loc)
    set S_int : Finset ℝ := S_hit.filter (fun γ => T₀ + 3 / Lstar ≤ γ ∧ γ ≤ 2 * T₀ - 3 / Lstar)
    set S_bdy : Finset ℝ := S_hit.filter (fun γ => ¬(T₀ + 3 / Lstar ≤ γ ∧ γ ≤ 2 * T₀ - 3 / Lstar))
    set f : ℝ → ℝ := fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ)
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
    have hf_nn : ∀ u, 0 ≤ f u := fun u => Real.rpow_nonneg (norm_nonneg _) _
    have hcov_pt : ∀ u ∈ Set.Icc T₀ (2 * T₀),
        f u ≤ (E_gap δ_gap T₀).indicator f u +
          ∑ γ ∈ S_hit, (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u := by
      intro u hu
      by_cases hhit : ∃ γ ∈ S_hit, u ∈ Set.Icc (γ - R_loc) (γ + R_loc)
      · obtain ⟨γ, hγ, huγ⟩ := hhit
        have hsingle := Finset.single_le_sum (f := fun x => (Set.Icc (x - R_loc) (x + R_loc)).indicator f u)
          (fun _ _ => Set.indicator_nonneg (fun _ _ => hf_nn _) _) hγ
        rw [Set.indicator_of_mem huγ] at hsingle
        linarith [Set.indicator_nonneg (s := E_gap δ_gap T₀) (f := f) (fun _ _ => hf_nn _) u]
      · push Not at hhit
        have hu_E : u ∈ E_gap δ_gap T₀ := by
          refine ⟨hu.1, hu.2, fun γ hζγ => ?_⟩
          have hlog_u_pos : 0 < Real.log (u / (2 * Real.pi)) :=
            Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [hHG.2.2.1, hu.1]))
          have hlog_u_ge : Real.log (T₀ / (2 * Real.pi)) ≤ Real.log (u / (2 * Real.pi)) :=
            Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hu.1 (by positivity))
          have hR_ge : (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / Real.log (u / (2 * Real.pi))) ≤ R_loc := by
            dsimp only [R_loc]
            rw [show (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / Real.log (u / (2 * Real.pi))) =
                Real.pi * δ_gap / (2 * Real.log (u / (2 * Real.pi))) by ring]
            exact div_le_div_of_nonneg_left (by positivity) hL_pos (by linarith [hL.2.2.2])
          by_cases hγ_near : T₀ - R_loc ≤ γ ∧ γ ≤ 2 * T₀ + R_loc
          · have hR_le : R_loc ≤ 1 := by
              dsimp only [R_loc]; rw [div_le_one hL_pos]; nlinarith [Real.pi_lt_four, hδ_half, hL_gt8]
            have hT_gt2 : 2 < T₀ := by linarith [hHG.2.2.1, Real.pi_gt_three]
            have hγ_S : γ ∈ S := by
              have hnt : Zeta23.IsNontrivialZero ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) :=
                ⟨hζγ, by simp, by simp; norm_num⟩
              simpa using hS_cov ⟨(1 / 2 : ℂ) + (γ : ℂ) * Complex.I, hnt⟩
                (by simp; exact ⟨by linarith [hγ_near.1, hR_le, hT_gt2], by linarith [hγ_near.2, hR_le, hT_gt2]⟩)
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
        rw [Set.indicator_of_mem hu_E]
        linarith [Finset.sum_nonneg (s := S_hit) fun x _ => Set.indicator_nonneg (s := Set.Icc (x - R_loc) (x + R_loc)) (f := f) (fun _ _ => hf_nn _) u]
    have hE_int : IntegrableOn ((E_gap δ_gap T₀).indicator f) (Set.Icc T₀ (2 * T₀)) :=
      hf_int.indicator (measurableSet_E_gap hHG.2.2.1)
    have hJ_int : ∀ γ ∈ S_hit, IntegrableOn ((Set.Icc (γ - R_loc) (γ + R_loc)).indicator f) (Set.Icc T₀ (2 * T₀)) :=
      fun _ _ => hf_int.indicator measurableSet_Icc
    have hint_cov : ∫ u in Set.Icc T₀ (2 * T₀), f u ≤
        (∫ u in Set.Icc T₀ (2 * T₀), (E_gap δ_gap T₀).indicator f u) +
        (∑ γ ∈ S_int, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u) +
        (∑ γ ∈ S_bdy, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u) := by
      have h1 := MeasureTheory.setIntegral_mono_on hf_int
        (hE_int.add (MeasureTheory.integrable_finsetSum S_hit hJ_int)) measurableSet_Icc hcov_pt
      have hadd : ∫ u in Set.Icc T₀ (2 * T₀), ((E_gap δ_gap T₀).indicator f u +
            ∑ γ ∈ S_hit, (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u) =
          (∫ u in Set.Icc T₀ (2 * T₀), (E_gap δ_gap T₀).indicator f u) +
          (∫ u in Set.Icc T₀ (2 * T₀), ∑ γ ∈ S_hit, (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u) :=
        MeasureTheory.integral_add hE_int (MeasureTheory.integrable_finsetSum S_hit hJ_int)
      have hsum_eq : ∫ u in Set.Icc T₀ (2 * T₀), ∑ γ ∈ S_hit, (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u =
          ∑ γ ∈ S_hit, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u :=
        MeasureTheory.integral_finsetSum S_hit hJ_int
      have h1' : ∫ u in Set.Icc T₀ (2 * T₀), f u ≤
          ∫ u in Set.Icc T₀ (2 * T₀), ((E_gap δ_gap T₀).indicator f u +
            ∑ γ ∈ S_hit, (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u) := h1
      rw [hadd, hsum_eq,
          ← Finset.sum_filter_add_sum_filter_not S_hit (fun γ => T₀ + 3 / Lstar ≤ γ ∧ γ ≤ 2 * T₀ - 3 / Lstar)] at h1'
      linarith
    -- Part A: `E_gap`
    have hpartA : (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), (E_gap δ_gap T₀).indicator f u ≤ C_egap / α := by
      have h1 := hEgap T₀ α hT₀ hRH hHG hα0.le hα_half
      have hT_e1 : Real.exp 1 ≤ T₀ := (Real.exp_le_exp.mpr (by norm_num)).trans hT10
      rw [logScale_eq_min hT_e1 hα0, one_pow, Real.rpow_one] at h1
      calc (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), (E_gap δ_gap T₀).indicator f u
          ≤ C_egap * min (Real.log T₀) (1 / α) := by simpa [f, mul_one] using h1
        _ ≤ C_egap * (1 / α) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCegap.le
        _ = C_egap / α := by ring
    -- Lorentzian integral helper
    have hlor_spec := lorentzian_lemma1_specialization hL_pos hδ0 hδ_half hα0 hα_lt_L
    have hlor_int : ∀ γ : ℝ,
        ∫ u in Set.Icc (γ - R_loc) (γ + R_loc), (σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2) ≤
          10 * Real.pi / (α * Lstar ^ 2) := fun γ => by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hsub := intervalIntegral.integral_comp_sub_right
        (f := fun v : ℝ => (σ₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2)) (a := γ - R_loc) (b := γ + R_loc) γ
      simp only [sub_sub_cancel_left, add_sub_cancel_left] at hsub
      rw [hsub]; exact hlor_spec.1
    -- Part B: Interior zeros `S_int`
    set R_tot : Set ℂ := rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) T₀ (2 * T₀)
    set g2 : ℂ → ℝ := fun z => ‖riemannZeta z‖ ^ (-2 : ℝ)
    have hg2_cont : ContinuousOn g2 R_tot := by
      simpa only [g2, mul_one] using continuousOn_zeta_inv_rpow_rectC hRH
        (a := 1 / 2 + 2 / Lstar) (b := 1 / 2 + 4 / Lstar) (u₁ := T₀) (u₂ := 2 * T₀) (p := 1)
        (by linarith [show (0 : ℝ) < 2 / Lstar by positivity]) hT_pos
    have hg2_int : IntegrableOn g2 R_tot := hg2_cont.integrableOn_compact (isCompact_rectC _ _ _ _)
    have hInt_term : ∀ γ ∈ S_int,
        ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u ≤
          (C_had * (10 / α)) *
            ∫ z in rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar), g2 z := by
      intro γ hγ
      have hγ_hit : γ ∈ S_hit := (Finset.mem_filter.mp hγ).1
      have hγ_inT : T₀ + 3 / Lstar ≤ γ ∧ γ ≤ 2 * T₀ - 3 / Lstar := (Finset.mem_filter.mp hγ).2
      have hγ_m := hS_mem γ (Finset.mem_filter.mp hγ_hit).1
      set R_γ : Set ℂ := rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar)
      have hRγ_sub : R_γ ⊆ R_tot := fun z hz =>
        ⟨hz.1, ⟨by linarith [hz.2.1, hγ_inT.1], by linarith [hz.2.2, hγ_inT.2]⟩⟩
      set M_γ : ℝ := (Lstar ^ 2 / Real.pi) * ∫ z in R_γ, g2 z
      have hMγ_nn : 0 ≤ M_γ := mul_nonneg (by positivity)
        (MeasureTheory.setIntegral_nonneg (isCompact_rectC _ _ _ _).measurableSet fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      have hpt_γ : ∀ u ∈ Set.Icc T₀ (2 * T₀),
          (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u ≤
            (Set.Icc (γ - R_loc) (γ + R_loc)).indicator
              (fun u => C_had * ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) * M_γ) u := by
        intro u hu
        by_cases huJ : u ∈ Set.Icc (γ - R_loc) (γ + R_loc)
        · rw [Set.indicator_of_mem huJ, Set.indicator_of_mem huJ]
          have hhad_u := hHad hRH hHG hT₀ hα0 hα_lt_L hu.1 hu.2 hγ_m.1 hγ_m.2.1 hγ_m.2.2
            (abs_le.mpr ⟨by linarith [huJ.1], by linarith [huJ.2]⟩)
          set c_u : ℂ := ((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I
          have hdisk_sub : closedBall c_u (1 / Lstar) ⊆ R_γ := by
            intro z hz
            have hd : ‖z - c_u‖ ≤ 1 / Lstar := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
            have hre := (Complex.abs_re_le_norm (z - c_u)).trans hd
            have him := (Complex.abs_im_le_norm (z - c_u)).trans hd
            simp only [c_u, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
              Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add] at hre him
            have hre' := abs_le.mp hre
            have him' := abs_le.mp him
            have hR_add : R_loc + 1 / Lstar ≤ 3 / Lstar := by
              dsimp only [R_loc]; rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_lt_four]) hL_pos.le
            have h2L : (1 / 2 + 2 / Lstar : ℝ) = (1 / 2 + σ₀) - 1 / Lstar := by dsimp only [σ₀]; ring
            have h4L : (1 / 2 + 4 / Lstar : ℝ) = (1 / 2 + σ₀) + 1 / Lstar := by dsimp only [σ₀]; ring
            exact ⟨⟨by linarith [hre'.1, h2L], by linarith [hre'.2, h4L]⟩,
                   ⟨by linarith [huJ.1, him'.1, hR_add], by linarith [huJ.2, him'.2, hR_add]⟩⟩
          have hdiff : DiffContOnCl ℂ (fun z => (riemannZeta z)⁻¹) (ball c_u (1 / Lstar)) := by
            have hd_cl := differentiableOn_inv_riemannZeta_closedBall hRH (c := c_u) (R := 1 / Lstar)
              fun z hz => by
                have hzR := hRγ_sub (hdisk_sub hz)
                refine ⟨by linarith [hzR.1.1, show (0 : ℝ) < 2 / Lstar by positivity], fun h1 => ?_⟩
                have him := hzR.2.1; rw [h1] at him; simp at him; linarith [hHG.2.2.1, Real.pi_pos]
            refine ⟨hd_cl.mono Metric.ball_subset_closedBall, ?_⟩
            rw [closure_ball _ (by positivity)]; exact hd_cl.continuousOn
          have hmv := holomorphic_norm_rpow_le_disk_avg (R := 1 / Lstar) (q := 2) (by positivity)
            (by norm_num) hdiff
          have hpt2 : ∀ z : ℂ, ‖(riemannZeta z)⁻¹‖ ^ (2 : ℝ) = g2 z := fun z => by
            simp only [g2, norm_inv, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
          simp only [hpt2] at hmv
          have hball_le_R : ∫ z in ball c_u (1 / Lstar), g2 z ≤ ∫ z in R_γ, g2 z :=
            MeasureTheory.setIntegral_mono_set (hg2_int.mono_set hRγ_sub)
              (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
              (Filter.Eventually.of_forall (Metric.ball_subset_closedBall.trans hdisk_sub))
          have hfac : 1 / (Real.pi * (1 / Lstar) ^ 2) = Lstar ^ 2 / Real.pi := by
            field_simp [Real.pi_pos.ne', hL_pos.ne']
          rw [hfac] at hmv
          exact hhad_u.trans (mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left hball_le_R (by positivity))) (by positivity))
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
      calc _ ≤ (C_had * M_γ) * (10 * Real.pi / (α * Lstar ^ 2)) :=
            (hmono.trans hsub_int).trans (mul_le_mul_of_nonneg_left (hlor_int γ) (by positivity))
        _ = C_had * ((10 * Real.pi / (α * Lstar ^ 2)) * (Lstar ^ 2 / Real.pi)) * ∫ z in R_γ, g2 z := by
            dsimp only [M_γ]; ring
        _ = (C_had * (10 / α)) * ∫ z in R_γ, g2 z := by rw [hlor_spec.2]
    have hoverlap : ∑ γ ∈ S_int,
        ∫ z in rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar), g2 z ≤
        M_ov * ∫ z in R_tot, g2 z := by
      have hsum_ind : ∑ γ ∈ S_int,
          ∫ z in rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar), g2 z =
          ∫ z in R_tot, ∑ γ ∈ S_int,
            (rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar)).indicator g2 z := by
        have hterm : ∀ γ ∈ S_int,
            ∫ z in rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar), g2 z =
            ∫ z in R_tot, (rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar)).indicator g2 z := by
          intro γ hγ
          have hγ_inT := (Finset.mem_filter.mp hγ).2
          have hsub : rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar) ⊆ R_tot :=
            fun z hz => ⟨hz.1, ⟨by linarith [hz.2.1, hγ_inT.1], by linarith [hz.2.2, hγ_inT.2]⟩⟩
          rw [MeasureTheory.setIntegral_indicator (isCompact_rectC _ _ _ _).measurableSet,
              Set.inter_eq_right.mpr hsub]
        rw [Finset.sum_congr rfl hterm, ← MeasureTheory.integral_finsetSum]
        intro γ _; exact hg2_int.indicator (isCompact_rectC _ _ _ _).measurableSet
      rw [hsum_ind, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrable_finsetSum S_int fun _ _ => hg2_int.indicator (isCompact_rectC _ _ _ _).measurableSet)
        (hg2_int.const_mul _) (isCompact_rectC _ _ _ _).measurableSet fun z _ => ?_
      have hfilt : ∑ γ ∈ S_int,
          (rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar)).indicator g2 z =
          ((S_int.filter (fun γ => z ∈ rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar))).card : ℝ) * g2 z := by
        simp_rw [Set.indicator_apply]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hfilt]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      have h3L_pos : 0 < 3 / Lstar := by positivity
      have hcard := separated_finset_card_le
        (S := S_int.filter (fun γ => z ∈ rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar)))
        (a := z.im - 3 / Lstar) (b := z.im + 3 / Lstar) (Δ := h_min) (by linarith) hh_pos
        (fun γ hγ => by have hzR := (Finset.mem_filter.mp hγ).2; exact ⟨by linarith [hzR.2.2], by linarith [hzR.2.1]⟩)
        (fun x hx y hy hxy => by
          have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
          have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact hS_sep x hxS y hyS hlt
          · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hS_sep y hyS x hxS hgt)
      have hspan : (z.im + 3 / Lstar - (z.im - 3 / Lstar)) / h_min + 1 = M_ov := by
        dsimp only [h_min, M_ov]; field_simp [Real.pi_pos.ne', hδ0.ne', hL_pos.ne']; ring
      linarith
    have hRtot_bd : (1 / T₀) * ∫ z in R_tot, g2 z ≤ 2 * C_har2 := by
      have h24 : 2 / Lstar ≤ 4 / Lstar := div_le_div_of_nonneg_right (by norm_num) hL_pos.le
      have hfub := setIntegral_rectC_eq_iterated (a := 1 / 2 + 2 / Lstar) (b := 1 / 2 + 4 / Lstar)
        (c := T₀) (d := 2 * T₀) (by linarith) (by linarith) hg2_cont
      have hshift := intervalIntegral.integral_comp_add_left
        (f := fun x : ℝ => ∫ y in T₀..(2 * T₀), g2 ((x : ℂ) + (y : ℂ) * Complex.I))
        (a := 2 / Lstar) (b := 4 / Lstar) (1 / 2 : ℝ)
      rw [hfub, ← hshift, ← intervalIntegral.integral_const_mul]
      have hcont_σ : IntervalIntegrable (fun σ : ℝ => (1 / T₀) * ∫ y in T₀..(2 * T₀),
          g2 (((1 / 2 + σ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume (2 / Lstar) (4 / Lstar) := by
        have hp_cont : ContinuousOn (fun p : ℝ × ℝ => g2 (((1 / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I))
            (Set.Icc (2 / Lstar) (4 / Lstar) ×ˢ Set.Icc T₀ (2 * T₀)) :=
          hg2_cont.comp ((Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
            (fun p hp => ⟨⟨by simp [hp.1.1], by simp [hp.1.2]⟩, by simpa using hp.2⟩)
        have hp_int : Integrable (fun p : ℝ × ℝ => g2 (((1 / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I))
            ((volume.restrict (Set.Icc (2 / Lstar) (4 / Lstar))).prod (volume.restrict (Set.Icc T₀ (2 * T₀)))) := by
          rw [MeasureTheory.Measure.prod_restrict]
          exact hp_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        have hfp : IntegrableOn (fun σ : ℝ => ∫ y in Set.Icc T₀ (2 * T₀),
            g2 (((1 / 2 + σ : ℝ) : ℂ) + (y : ℂ) * Complex.I))
            (Set.Icc (2 / Lstar) (4 / Lstar)) := hp_int.integral_prod_left
        have hcon : IntegrableOn (fun σ : ℝ => (1 / T₀) * ∫ y in T₀..(2 * T₀),
            g2 (((1 / 2 + σ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc (2 / Lstar) (4 / Lstar)) := by
          refine MeasureTheory.IntegrableOn.congr_fun (hfp.const_mul (1 / T₀)) (fun σ _ => ?_) measurableSet_Icc
          rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le h24).mpr hcon
      have hσ_pt : ∀ σ ∈ Set.Icc (2 / Lstar) (4 / Lstar),
          (1 / T₀) * ∫ y in T₀..(2 * T₀), g2 (((1 / 2 + σ : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≤
            C_har2 * Lstar := by
        intro σ hσ
        have hlo : 2 / Real.log T₀ ≤ σ :=
          (div_le_div_of_nonneg_left (by norm_num) hL_pos hL.2.2.1.le).trans hσ.1
        have hhi : σ ≤ 1 / 2 := hσ.2.trans (by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith)
        have h1 := hHar2 T₀ σ hT₀ hRH hHG hlo hhi
        have hmin : (min (Real.log T₀) (1 / σ)) ^ ((1 : ℝ) ^ 2) ≤ Lstar := by
          rw [one_pow, Real.rpow_one]
          have h1σ : 1 / σ ≤ Lstar / 2 := by
            rw [div_le_div_iff₀ (by linarith [hσ.1, show (0 : ℝ) < 2 / Lstar by positivity]) (by norm_num)]
            have := (div_le_iff₀ hL_pos).mp hσ.1; linarith
          exact (min_le_right _ _).trans (by linarith)
        have hI : I_neg 1 σ T₀ = (1 / T₀) * ∫ y in T₀..(2 * T₀), g2 (((1 / 2 + σ : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
          unfold I_neg g2; simp [mul_one]
        rw [← hI]; exact h1.trans (mul_le_mul_of_nonneg_left hmin hChar2.le)
      calc _ ≤ ∫ _σ in (2 / Lstar)..(4 / Lstar), (C_har2 * Lstar) :=
            intervalIntegral.integral_mono_on h24 hcont_σ intervalIntegrable_const hσ_pt
        _ = (4 / Lstar - 2 / Lstar) * (C_har2 * Lstar) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = 2 * C_har2 := by field_simp [hL_pos.ne']; ring
    have hpartB : (1 / T₀) * ∑ γ ∈ S_int,
        ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u ≤ C_int / α := by
      have h1 : ∑ γ ∈ S_int, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u ≤
          (C_had * (10 / α)) * (M_ov * ∫ z in R_tot, g2 z) := by
        calc _ ≤ ∑ γ ∈ S_int, (C_had * (10 / α)) *
              ∫ z in rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar), g2 z :=
              Finset.sum_le_sum hInt_term
          _ = (C_had * (10 / α)) * ∑ γ ∈ S_int,
              ∫ z in rectC (1 / 2 + 2 / Lstar) (1 / 2 + 4 / Lstar) (γ - 3 / Lstar) (γ + 3 / Lstar), g2 z :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (C_had * (10 / α)) * (M_ov * ∫ z in R_tot, g2 z) := mul_le_mul_of_nonneg_left hoverlap (by positivity)
      calc (1 / T₀) * _ ≤ (1 / T₀) * ((C_had * (10 / α)) * (M_ov * ∫ z in R_tot, g2 z)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (C_had * 10 * M_ov / α) * ((1 / T₀) * ∫ z in R_tot, g2 z) := by ring
        _ ≤ (C_had * 10 * M_ov / α) * (2 * C_har2) := mul_le_mul_of_nonneg_left hRtot_bd (by positivity)
        _ = C_int / α := by dsimp only [C_int]; ring
    -- Part C: Boundary zeros `S_bdy`
    have hBdy_term : ∀ γ ∈ S_bdy,
        (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u ≤
          (C_had * C_bdy * (10 * Real.pi)) / α := by
      intro γ hγ
      have hγ_hit : γ ∈ S_hit := (Finset.mem_filter.mp hγ).1
      have hγ_m := hS_mem γ (Finset.mem_filter.mp hγ_hit).1
      have hpt_b : ∀ u ∈ Set.Icc T₀ (2 * T₀),
          (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u ≤
            (Set.Icc (γ - R_loc) (γ + R_loc)).indicator
              (fun u => C_had * ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) * (C_bdy * Real.sqrt T₀)) u := by
        intro u hu
        by_cases huJ : u ∈ Set.Icc (γ - R_loc) (γ + R_loc)
        · rw [Set.indicator_of_mem huJ, Set.indicator_of_mem huJ]
          exact (hHad hRH hHG hT₀ hα0 hα_lt_L hu.1 hu.2 hγ_m.1 hγ_m.2.1 hγ_m.2.2
            (abs_le.mpr ⟨by linarith [huJ.1], by linarith [huJ.2]⟩)).trans
            (mul_le_mul_of_nonneg_left (hBdy hT₀ hRH hHG hu.1 hu.2) (by positivity))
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
          (C_had * C_bdy * Real.sqrt T₀) * (10 * Real.pi / (α * Lstar ^ 2)) := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
        refine ((MeasureTheory.setIntegral_mono_set hlor_cont.continuousOn.integrableOn_Icc
          (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall Set.inter_subset_right)).trans_eq ?_).trans
          (mul_le_mul_of_nonneg_left (hlor_int γ) (by positivity))
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun _ _ => by ring
      have hT_sqrt : Real.sqrt T₀ / (T₀ * Lstar ^ 2) ≤ 1 := by
        have h1 : Real.sqrt T₀ ≤ T₀ := by
          have : 1 ≤ Real.sqrt T₀ := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hHG.2.2.1, Real.pi_gt_three])
          nlinarith [Real.sq_sqrt hT_pos.le]
        rw [div_le_one (by positivity)]
        have hL1 : 1 ≤ Lstar ^ 2 := by nlinarith
        nlinarith
      calc (1 / T₀) * _ ≤ (1 / T₀) * ((C_had * C_bdy * Real.sqrt T₀) * (10 * Real.pi / (α * Lstar ^ 2))) :=
            mul_le_mul_of_nonneg_left (hmono.trans hsub_int) (by positivity)
        _ = ((C_had * C_bdy * (10 * Real.pi)) / α) * (Real.sqrt T₀ / (T₀ * Lstar ^ 2)) := by ring
        _ ≤ ((C_had * C_bdy * (10 * Real.pi)) / α) * 1 := mul_le_mul_of_nonneg_left hT_sqrt (by positivity)
        _ = (C_had * C_bdy * (10 * Real.pi)) / α := mul_one _
    have hBdy_card : (S_bdy.card : ℝ) ≤ 2 * (3 / (Real.pi * δ_gap) + 2) := by
      set SL : Finset ℝ := S_bdy.filter (fun γ => γ < T₀ + 3 / Lstar)
      set SR : Finset ℝ := S_bdy.filter (fun γ => 2 * T₀ - 3 / Lstar < γ)
      have hsub_LR : S_bdy ⊆ SL ∪ SR := by
        intro γ hγ
        have hnot := (Finset.mem_filter.mp hγ).2
        rw [not_and_or, not_le, not_le] at hnot
        rcases hnot with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h⟩)
      have hsep_sub : ∀ A : Finset ℝ, A ⊆ S_bdy → ∀ x ∈ A, ∀ y ∈ A, x ≠ y → h_min ≤ |x - y| := by
        intro A hA x hx y hy hxy
        have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp (hA hx)).1).1
        have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp (hA hy)).1).1
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact hS_sep x hxS y hyS hlt
        · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hS_sep y hyS x hxS hgt
      have hcardL := separated_finset_card_le (S := SL) (a := T₀ - R_loc) (b := T₀ + 3 / Lstar) (Δ := h_min)
        (by linarith [show 0 < 3 / Lstar by positivity]) hh_pos
        (fun γ hγ => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).2.1,
                      (Finset.mem_filter.mp hγ).2.le⟩)
        (hsep_sub SL (Finset.filter_subset _ _))
      have hcardR := separated_finset_card_le (S := SR) (a := 2 * T₀ - 3 / Lstar) (b := 2 * T₀ + R_loc) (Δ := h_min)
        (by linarith [show 0 < 3 / Lstar by positivity]) hh_pos
        (fun γ hγ => ⟨(Finset.mem_filter.mp hγ).2.le,
                      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).2.2⟩)
        (hsep_sub SR (Finset.filter_subset _ _))
      have hspanL : (T₀ + 3 / Lstar - (T₀ - R_loc)) / h_min + 1 ≤ 3 / (Real.pi * δ_gap) + 2 := by
        have h1 : (T₀ + 3 / Lstar - (T₀ - R_loc)) / h_min = 3 / (2 * Real.pi * δ_gap) + 1 / 2 := by
          dsimp only [R_loc, h_min]; field_simp [Real.pi_pos.ne', hδ0.ne', hL_pos.ne']; ring
        have h2 : 3 / (2 * Real.pi * δ_gap) ≤ 3 / (Real.pi * δ_gap) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
        linarith
      have hspanR : (2 * T₀ + R_loc - (2 * T₀ - 3 / Lstar)) / h_min + 1 ≤ 3 / (Real.pi * δ_gap) + 2 := by
        have h1 : (2 * T₀ + R_loc - (2 * T₀ - 3 / Lstar)) / h_min = 3 / (2 * Real.pi * δ_gap) + 1 / 2 := by
          dsimp only [R_loc, h_min]; field_simp [Real.pi_pos.ne', hδ0.ne', hL_pos.ne']; ring
        have h2 : 3 / (2 * Real.pi * δ_gap) ≤ 3 / (Real.pi * δ_gap) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
        linarith
      have hnat : S_bdy.card ≤ SL.card + SR.card :=
        (Finset.card_le_card hsub_LR).trans (Finset.card_union_le SL SR)
      have hcast : (S_bdy.card : ℝ) ≤ (SL.card : ℝ) + (SR.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hpartC : (1 / T₀) * ∑ γ ∈ S_bdy,
        ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u ≤ C_end / α := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _γ ∈ S_bdy, ((C_had * C_bdy * (10 * Real.pi)) / α) := Finset.sum_le_sum hBdy_term
        _ = (S_bdy.card : ℝ) * ((C_had * C_bdy * (10 * Real.pi)) / α) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (3 / (Real.pi * δ_gap) + 2)) * ((C_had * C_bdy * (10 * Real.pi)) / α) :=
            mul_le_mul_of_nonneg_right hBdy_card (by positivity)
        _ = C_end / α := by dsimp only [C_end]; ring
    -- Combine Parts A + B + C
    have hI_eq : I_neg 1 α T₀ = (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), f u := by
      unfold I_neg f
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc, mul_one]
    rw [hI_eq]
    have htot := mul_le_mul_of_nonneg_left hint_cov (by positivity : 0 ≤ 1 / T₀)
    have hdist : (1 / T₀) * ((∫ u in Set.Icc T₀ (2 * T₀), (E_gap δ_gap T₀).indicator f u) +
        (∑ γ ∈ S_int, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u) +
        (∑ γ ∈ S_bdy, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u)) =
        (1 / T₀) * (∫ u in Set.Icc T₀ (2 * T₀), (E_gap δ_gap T₀).indicator f u) +
        (1 / T₀) * (∑ γ ∈ S_int, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u) +
        (1 / T₀) * (∑ γ ∈ S_bdy, ∫ u in Set.Icc T₀ (2 * T₀), (Set.Icc (γ - R_loc) (γ + R_loc)).indicator f u) := by ring
    have hsum_C : C_egap / α + C_int / α + C_end / α ≤ C_δ / α := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hα0.le
    linarith

/-- **Extended Sub-Microscopic Hard-Gap `I_{-1}(α, T₀) ≪_δ α⁻¹` across ALL `α ∈ (0, 3/4]`:**
Combines `submicroscopic_I_neg_bound` on `(0, 1/2]` with `I_neg_rpow_right_strip_le` on `[1/2, 3/4]`. -/
theorem submicroscopic_I_neg_extended {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_ext T_ext : ℝ, 0 < C_ext ∧ Real.exp 10 ≤ T_ext ∧
      ∀ T₀ α : ℝ, T_ext ≤ T₀ →
        RiemannHypothesis → HardGap δ_gap T₀ →
        0 < α → α ≤ 3 / 4 →
        I_neg 1 α T₀ ≤ C_ext / α := by
  obtain ⟨C_δ, hCδ, hLem1⟩ := submicroscopic_I_neg_bound hδ0 hδ_half
  obtain ⟨C_far, T_far, hCfar, _, hRight⟩ := I_neg_rpow_right_strip_le
  obtain ⟨C₂, hC₂, hHar2⟩ := hardgap_harper_I_neg_bound hδ0 hδ_half 2 1 (by norm_num) one_pos
  set C_R : ℝ := 1 + max (Real.exp 6 * (C₂ * 16)) C_far
  set C_ext : ℝ := max C_δ C_R
  set T_ext : ℝ := max (Real.exp 10) T_far
  refine ⟨C_ext, T_ext, lt_of_lt_of_le hCδ (le_max_left _ _), le_max_left _ _,
    fun T₀ α hT₀ hRH hHG hα0 hα34 => ?_⟩
  have hT10 : Real.exp 10 ≤ T₀ := (le_max_left _ _).trans hT₀
  have hTfar : T_far ≤ T₀ := (le_max_right _ _).trans hT₀
  by_cases hα_half : α ≤ 1 / 2
  · exact (hLem1 T₀ α hT10 hRH hHG hα0 hα_half).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hα0.le)
  · push Not at hα_half
    have hT_ee2 : Real.exp (Real.exp 2) + 1 ≤ T₀ := by
      have he2_lt8 : Real.exp 2 < 8 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have h1 : Real.exp (Real.exp 2) < Real.exp 8 := Real.exp_lt_exp.mpr he2_lt8
      have h2 : Real.exp 8 + 1 ≤ Real.exp 10 := by
        have : Real.exp 10 = Real.exp 8 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.add_one_le_exp (2 : ℝ), Real.one_le_exp (show (0 : ℝ) ≤ 8 by norm_num)]
      linarith
    have hlogT_ge10 : 10 ≤ Real.log T₀ := by
      rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos 10) hT10
    have hI2 : I_neg 2 (1 / 2) T₀ ≤ C₂ * 16 := by
      have h1 := hHar2 T₀ (1 / 2) hT_ee2 hRH hHG (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith) le_rfl
      have hmin : (min (Real.log T₀) (1 / (1 / 2 : ℝ))) ^ ((2 : ℝ) ^ 2) ≤ 16 := by
        have hm : min (Real.log T₀) (1 / (1 / 2 : ℝ)) ≤ 2 := (min_le_right _ _).trans (by norm_num)
        have hnn : 0 ≤ min (Real.log T₀) (1 / (1 / 2 : ℝ)) := le_min (by linarith) (by norm_num)
        calc _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 2) := Real.rpow_le_rpow hnn hm (by norm_num)
          _ = 16 := by norm_num
      exact h1.trans (mul_le_mul_of_nonneg_left hmin hC₂.le)
    have hR := hRight hTfar hRH hα_half.le hα34 le_rfl (by norm_num)
    have hR_le : I_neg 1 α T₀ ≤ C_R := by
      dsimp only [C_R]
      exact hR.trans (add_le_add le_rfl (max_le_max_right C_far (mul_le_mul_of_nonneg_left hI2 (Real.exp_pos 6).le)))
    have hCR_nn : 0 ≤ C_R := by dsimp only [C_R]; linarith [le_max_right (Real.exp 6 * (C₂ * 16)) C_far]
    have h1_le_inv : 1 ≤ 1 / α := (one_le_div hα0).mpr (by linarith)
    calc I_neg 1 α T₀ ≤ C_R := hR_le
      _ ≤ C_R * (1 / α) := le_mul_of_one_le_right hCR_nn h1_le_inv
      _ ≤ C_ext * (1 / α) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = C_ext / α := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: Lemma 1 (`submicroscopic_I_neg_bound`) and its `[1/2, 3/4]` extension
instantiate cleanly at `δ_gap = 1 / 4` (the Pure `AH` gap density) and `δ_gap = 1 / 2`. -/
example :
    (∃ C : ℝ, 0 < C ∧ ∀ T₀ α : ℝ, Real.exp 10 ≤ T₀ →
      RiemannHypothesis → HardGap (1 / 4) T₀ → 0 < α → α ≤ 1 / 2 → I_neg 1 α T₀ ≤ C / α) ∧
    (∃ C T : ℝ, 0 < C ∧ Real.exp 10 ≤ T ∧ ∀ T₀ α : ℝ, T ≤ T₀ →
      RiemannHypothesis → HardGap (1 / 2) T₀ → 0 < α → α ≤ 3 / 4 → I_neg 1 α T₀ ≤ C / α) :=
  ⟨submicroscopic_I_neg_bound (by norm_num) (by norm_num),
   submicroscopic_I_neg_extended (by norm_num) le_rfl⟩

end BallotBessel.ShellBase
