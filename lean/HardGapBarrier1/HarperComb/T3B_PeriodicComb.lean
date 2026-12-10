/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PeriodicCombPart3

/-!
# Track 3B — No-Cap `N̄`-Periodic `0B` Fejér Comb Bound (`T3B_PeriodicComb`)

Headline Module 3 of Track 3B: proves the unconditional (under `RiemannHypothesis` + `HardGap`)
no-cap periodic-Comb bound `comb_cut_bound` for ALL `1 ≤ M ≤ T₀^{3/20}` with `M`-uniform constants
`K_Har > 0` and `T_har > exp(exp 1)`:
`E_cut m δ_gap β M T₀ ≤ K_Har * (m.v1 / (β * log (log T₀))) * (1 + log T₀ / M)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open Foundations.LibANTGL1

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Contour-Shift Cauchy–Schwarz on `cutShellAmp` -/

private lemma cutShellAmp_sq_le {T₀ β τ : ℝ} {M : ℝ → ℝ}
    (hT : Real.exp (Real.exp 1) < T₀) (hβ : 0 < β)
    (hM_cont : ContinuousOn M (Set.Icc (0 : ℝ) (1 / 4)))
    (hM_nn : ∀ α ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ M α)
    (hpt : ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖⁻¹ ≤ Real.sqrt (M α)) :
    (cutShellAmp β T₀ τ) ^ 2 ≤
      Real.sqrt (Real.pi / (β * Real.log (Real.log T₀))) *
        ∫ α in Set.Icc (0 : ℝ) (1 / 4),
          (Real.log T₀) ^ (-(β * α)) * Real.sqrt α * M α := by
  have hlogT_gt : Real.exp 1 < Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T₀ := lt_trans (Real.exp_pos 1) hlogT_gt
  have hll_pos : 0 < Real.log (Real.log T₀) := by
    have : 1 < Real.log (Real.log T₀) := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hlogT_gt
    linarith
  set f : ℝ → ℝ := fun α => (Real.log T₀) ^ (-(β * α / 2)) * α ^ (-(1 / 4 : ℝ))
  set g : ℝ → ℝ := fun α => (Real.log T₀) ^ (-(β * α / 2)) * α ^ (1 / 4 : ℝ) * Real.sqrt (M α)
  have hlog_pow_cont : ContinuousOn (fun α : ℝ => (Real.log T₀) ^ (-(β * α))) (Set.Icc 0 (1 / 4)) := by
    refine Continuous.continuousOn ?_
    have heq : (fun α : ℝ => (Real.log T₀) ^ (-(β * α))) =
        fun α : ℝ => Real.exp (Real.log (Real.log T₀) * (-(β * α))) := by
      ext α; exact Real.rpow_def_of_pos hlogT_pos _
    rw [heq]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id).neg)
  have hfg_eq : ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
      f α * g α = (Real.log T₀) ^ (-(β * α)) * Real.sqrt (M α) := by
    intro α hα
    have hα_pos : 0 < α := hα.1
    have h1 : (Real.log T₀) ^ (-(β * α / 2)) * (Real.log T₀) ^ (-(β * α / 2)) = (Real.log T₀) ^ (-(β * α)) := by
      rw [← Real.rpow_add hlogT_pos]; congr 1; ring
    have h2 : α ^ (-(1 / 4 : ℝ)) * α ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hα_pos]; norm_num
    calc f α * g α
        = ((Real.log T₀) ^ (-(β * α / 2)) * (Real.log T₀) ^ (-(β * α / 2))) *
            (α ^ (-(1 / 4 : ℝ)) * α ^ (1 / 4 : ℝ)) * Real.sqrt (M α) := by simp only [f, g]; ring
      _ = (Real.log T₀) ^ (-(β * α)) * Real.sqrt (M α) := by rw [h1, h2, mul_one]
  have hf2_eq : ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
      f α ^ 2 = (Real.log T₀) ^ (-(β * α)) * α ^ (-(1 / 2 : ℝ)) := by
    intro α hα
    have hα_pos : 0 < α := hα.1
    have h1 : (Real.log T₀) ^ (-(β * α / 2)) * (Real.log T₀) ^ (-(β * α / 2)) = (Real.log T₀) ^ (-(β * α)) := by
      rw [← Real.rpow_add hlogT_pos]; congr 1; ring
    have h2 : α ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) = α ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hα_pos]; norm_num
    calc f α ^ 2
        = ((Real.log T₀) ^ (-(β * α / 2)) * (Real.log T₀) ^ (-(β * α / 2))) *
            (α ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) := by simp only [f]; ring
      _ = (Real.log T₀) ^ (-(β * α)) * α ^ (-(1 / 2 : ℝ)) := by rw [h1, h2]
  have hg2_eq : ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
      g α ^ 2 = (Real.log T₀) ^ (-(β * α)) * Real.sqrt α * M α := by
    intro α hα
    have hα_pos : 0 < α := hα.1
    have h1 : (Real.log T₀) ^ (-(β * α / 2)) * (Real.log T₀) ^ (-(β * α / 2)) = (Real.log T₀) ^ (-(β * α)) := by
      rw [← Real.rpow_add hlogT_pos]; congr 1; ring
    have h2 : α ^ (1 / 4 : ℝ) * α ^ (1 / 4 : ℝ) = Real.sqrt α := by
      rw [← Real.rpow_add hα_pos, Real.sqrt_eq_rpow]; norm_num
    have h3 : Real.sqrt (M α) ^ 2 = M α := Real.sq_sqrt (hM_nn α (Set.Ioc_subset_Icc_self hα))
    calc g α ^ 2
        = ((Real.log T₀) ^ (-(β * α / 2)) * (Real.log T₀) ^ (-(β * α / 2))) *
            (α ^ (1 / 4 : ℝ) * α ^ (1 / 4 : ℝ)) * Real.sqrt (M α) ^ 2 := by simp only [g]; ring
      _ = (Real.log T₀) ^ (-(β * α)) * Real.sqrt α * M α := by rw [h1, h2, h3]
  have hfg_int : IntegrableOn (fun α => f α * g α) (Set.Ioc (0 : ℝ) (1 / 4)) := by
    have hcont : ContinuousOn (fun α : ℝ => (Real.log T₀) ^ (-(β * α)) * Real.sqrt (M α)) (Set.Icc 0 (1 / 4)) :=
      hlog_pow_cont.mul (Real.continuous_sqrt.comp_continuousOn hM_cont)
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun α hα => (hfg_eq α hα).symm) measurableSet_Ioc
  have hf2_int : IntegrableOn (fun α => f α ^ 2) (Set.Ioc (0 : ℝ) (1 / 4)) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ))
      (b := β * Real.log (Real.log T₀)) (by norm_num) one_pos (mul_pos hβ hll_pos)
    have h1' : IntegrableOn (fun α : ℝ => α ^ (-(1 / 2 : ℝ)) * Real.exp (-(β * Real.log (Real.log T₀)) * α ^ (1 : ℝ)))
        (Set.Ioc (0 : ℝ) (1 / 4)) := h1.mono_set Set.Ioc_subset_Ioi_self
    refine h1'.congr_fun (fun α hα => ?_) measurableSet_Ioc
    dsimp only
    rw [hf2_eq α hα, Real.rpow_one, Real.rpow_def_of_pos hlogT_pos, mul_comm]
    congr 1; congr 1; ring
  have hg2_int : IntegrableOn (fun α => g α ^ 2) (Set.Ioc (0 : ℝ) (1 / 4)) := by
    have hcont : ContinuousOn (fun α : ℝ => (Real.log T₀) ^ (-(β * α)) * Real.sqrt α * M α) (Set.Icc 0 (1 / 4)) :=
      (hlog_pow_cont.mul Real.continuous_sqrt.continuousOn).mul hM_cont
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun α hα => (hg2_eq α hα).symm) measurableSet_Ioc
  have hamp_le : cutShellAmp β T₀ τ ≤ ∫ α in Set.Ioc (0 : ℝ) (1 / 4), f α * g α := by
    unfold cutShellAmp
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_le_of_nonneg_of_le measurableSet_Ioc (fun α _ => ?_) (fun α hα => ?_) hfg_int
    · exact mul_nonneg (Real.rpow_nonneg hlogT_pos.le _) (inv_nonneg.mpr (norm_nonneg _))
    · rw [hfg_eq α hα]
      exact mul_le_mul_of_nonneg_left (hpt α hα) (Real.rpow_nonneg hlogT_pos.le _)
  have hcs := integral_mul_le_sqrt_mul_sqrt measurableSet_Ioc
    (fun α hα => mul_nonneg (Real.rpow_nonneg hlogT_pos.le _) (Real.rpow_nonneg hα.1.le _))
    (fun α hα => mul_nonneg (mul_nonneg (Real.rpow_nonneg hlogT_pos.le _) (Real.rpow_nonneg hα.1.le _))
      (Real.sqrt_nonneg _))
    hf2_int hg2_int hfg_int
  have hamp_nn : 0 ≤ cutShellAmp β T₀ τ :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ =>
      mul_nonneg (Real.rpow_nonneg hlogT_pos.le _) (inv_nonneg.mpr (norm_nonneg _))
  have hsq : (cutShellAmp β T₀ τ) ^ 2 ≤
      (∫ α in Set.Ioc (0 : ℝ) (1 / 4), f α ^ 2) * (∫ α in Set.Ioc (0 : ℝ) (1 / 4), g α ^ 2) := by
    have h1 := pow_le_pow_left₀ hamp_nn (hamp_le.trans hcs) 2
    rw [mul_pow, Real.sq_sqrt (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _),
      Real.sq_sqrt (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _)] at h1
    exact h1
  have hI1 : ∫ α in Set.Ioc (0 : ℝ) (1 / 4), f α ^ 2 =
      ∫ α in Set.Icc (0 : ℝ) (1 / 4), (Real.log T₀) ^ (-(β * α)) * α ^ (-(1 / 2 : ℝ)) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hf2_eq
  have hI2 : ∫ α in Set.Ioc (0 : ℝ) (1 / 4), g α ^ 2 =
      ∫ α in Set.Icc (0 : ℝ) (1 / 4), (Real.log T₀) ^ (-(β * α)) * Real.sqrt α * M α := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hg2_eq
  rw [hI1, hI2] at hsq
  refine hsq.trans (mul_le_mul_of_nonneg_right (integral_contour_weight_le hβ hT) ?_)
  exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun α hα =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hlogT_pos.le _) (Real.sqrt_nonneg _)) (hM_nn α hα)

/-! ## 2. Disjoint Cut-Window Summation & Fubini Comb Bound -/

private lemma cutWindows_disjoint_sum_le {M T₀ : ℝ} (hM1 : 1 ≤ M) (hT : Real.exp (Real.exp 1) < T₀)
    {G : ℝ → ℝ} (hG_nn : ∀ τ ∈ Set.Icc T₀ (2 * T₀), 0 ≤ G τ)
    (hG_int : IntegrableOn G (Set.Icc T₀ (2 * T₀))) :
    ∑ b ∈ cutIndices M T₀,
        ∫ τ in Set.Ioc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀)
            ((b : ℝ) * cutSpacing M T₀ + cutEta T₀) ∩ Set.Icc T₀ (2 * T₀), G τ ≤
      ∫ τ in Set.Icc T₀ (2 * T₀), G τ := by
  set S : ℕ → Set ℝ := fun b =>
    Set.Ioc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀) ((b : ℝ) * cutSpacing M T₀ + cutEta T₀) ∩
      Set.Icc T₀ (2 * T₀)
  have hL_pos : 0 < cutLogT T₀ := cutLogT_pos hT
  have hΔ_pos : 0 < cutSpacing M T₀ := cutSpacing_pos (by linarith) hT
  have h2η_le : 2 * cutEta T₀ ≤ cutSpacing M T₀ := by
    unfold cutEta cutSpacing
    have hmul : 2 * Real.pi ≤ 2 * Real.pi * M := by nlinarith [Real.pi_pos]
    calc 2 * (Real.pi / cutLogT T₀) = (2 * Real.pi) / cutLogT T₀ := by ring
      _ ≤ (2 * Real.pi * M) / cutLogT T₀ := div_le_div_of_nonneg_right hmul hL_pos.le
  have hdisj : Set.PairwiseDisjoint (cutIndices M T₀ : Set ℕ) S := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro τ hτ1 hτ2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h12 : (b₁ : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast hlt
      have hsep : (b₁ : ℝ) * cutSpacing M T₀ + cutEta T₀ ≤ (b₂ : ℝ) * cutSpacing M T₀ - cutEta T₀ := by
        nlinarith [hΔ_pos, h2η_le]
      linarith [hτ1.1.2, hτ2.1.1]
    · have h21 : (b₂ : ℝ) + 1 ≤ (b₁ : ℝ) := by exact_mod_cast hgt
      have hsep : (b₂ : ℝ) * cutSpacing M T₀ + cutEta T₀ ≤ (b₁ : ℝ) * cutSpacing M T₀ - cutEta T₀ := by
        nlinarith [hΔ_pos, h2η_le]
      linarith [hτ2.1.2, hτ1.1.1]
  rw [← MeasureTheory.integral_biUnion_finset (cutIndices M T₀)
    (fun b _ => measurableSet_Ioc.inter measurableSet_Icc) hdisj
    (fun b _ => hG_int.mono_set Set.inter_subset_right)]
  refine MeasureTheory.setIntegral_mono_set hG_int
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hG_nn) ?_
  refine Filter.Eventually.of_forall fun τ hτ => ?_
  rcases Set.mem_iUnion₂.mp hτ with ⟨_, _, hmem⟩
  exact hmem.2

private lemma comb_fubini_swap_le {C_sl C_maj T₀ M C_mv β : ℝ}
    (hCsl1 : 1 ≤ C_sl) (hT_comb : combMinT0 ≤ T₀)
    (hL : HarperLargeT 1 C_sl C_maj T₀) (hM1 : 1 ≤ M) (hM_le : M ≤ T₀ ^ (3 / 20 : ℝ))
    (hC_mv : 0 < C_mv)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ) (T : ℝ), 1 ≤ X → 0 < T →
      ∫ t in Set.Icc T (2 * T), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (T + C_mv * (X : ℝ)) * dirichletPolyDiag X a)
    (hβ : 0 < β) :
    let G : ℝ → ℝ := fun τ =>
      (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) τ *
        ∫ α in Set.Icc (0 : ℝ) (1 / 4),
          (Real.log T₀) ^ (-(β * α)) * Real.sqrt α * harperMajorantTotal 1 C_sl C_maj T₀ α τ
    IntegrableOn G (Set.Icc T₀ (2 * T₀)) ∧
      ∫ τ in Set.Icc T₀ (2 * T₀), G τ ≤
        harperMasterConst 1 C_sl C_maj * max 2880 (1 + C_mv) *
          (T₀ * (1 + Real.log T₀ / M)) *
          Real.sqrt (Real.pi / (β * Real.log (Real.log T₀))) := by
  intro G
  have hT := hL.hT_ee1
  have hT_gt1 : 1 < T₀ := lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT
  have hlogT_gt : Real.exp 1 < Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T₀ := lt_trans (Real.exp_pos 1) hlogT_gt
  have hL_pos : 0 < cutLogT T₀ := cutLogT_pos hT
  let H : ℝ → ℝ → ℝ := fun α τ =>
    (Real.log T₀) ^ (-(β * α)) * Real.sqrt α *
      ((cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) τ *
        harperMajorantTotal 1 C_sl C_maj T₀ α τ)
  have hH_cont : ContinuousOn (Function.uncurry H) (Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc T₀ (2 * T₀)) := by
    have hlog_c : Continuous (fun p : ℝ × ℝ => (Real.log T₀) ^ (-(β * p.1))) := by
      have heq : (fun p : ℝ × ℝ => (Real.log T₀) ^ (-(β * p.1))) =
          fun p : ℝ × ℝ => Real.exp (Real.log (Real.log T₀) * (-(β * p.1))) := by
        ext p; exact Real.rpow_def_of_pos hlogT_pos _
      rw [heq]; fun_prop
    have hsq_c : Continuous (fun p : ℝ × ℝ => Real.sqrt p.1) :=
      Real.continuous_sqrt.comp continuous_fst
    have hcomb_c : Continuous (fun p : ℝ × ℝ =>
        (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) p.2) :=
      continuous_const.mul ((continuous_fejerComb (combOrder M) (combFreq M T₀)).comp continuous_snd)
    exact (hlog_c.mul hsq_c).continuousOn.mul
      (hcomb_c.continuousOn.mul (continuousOn_harperMajorantTotal_prod hCsl1 hL))
  have hH_int_prod : Integrable (Function.uncurry H)
      ((volume.restrict (Set.Icc (0 : ℝ) (1 / 4))).prod (volume.restrict (Set.Icc T₀ (2 * T₀)))) := by
    rw [Measure.prod_restrict]
    exact hH_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hG_eq : ∀ τ : ℝ, G τ = ∫ α in Set.Icc (0 : ℝ) (1 / 4), H α τ := fun τ => by
    simp only [G, H]
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext α; ring
  have hG_int : IntegrableOn G (Set.Icc T₀ (2 * T₀)) := by
    have h : IntegrableOn (fun τ => ∫ α in Set.Icc (0 : ℝ) (1 / 4), H α τ) (Set.Icc T₀ (2 * T₀)) :=
      hH_int_prod.integral_prod_right
    exact h.congr_fun (fun τ _ => (hG_eq τ).symm) measurableSet_Icc
  refine ⟨hG_int, ?_⟩
  have hswap : ∫ τ in Set.Icc T₀ (2 * T₀), G τ =
      ∫ α in Set.Icc (0 : ℝ) (1 / 4), ∫ τ in Set.Icc T₀ (2 * T₀), H α τ := by
    simp_rw [hG_eq]
    exact (MeasureTheory.integral_integral_swap hH_int_prod).symm
  rw [hswap, MeasureTheory.integral_Icc_eq_integral_Ioc]
  set C₀ : ℝ := harperMasterConst 1 C_sl C_maj * max 2880 (1 + C_mv) * (T₀ * (1 + Real.log T₀ / M))
  have hC₀_nn : 0 ≤ C₀ := by
    have hTpos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
    have hMC : 0 ≤ harperMasterConst 1 C_sl C_maj := (harperMasterConst_pos 1 C_sl C_maj).le
    positivity
  have hinner : ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
      ∫ τ in Set.Icc T₀ (2 * T₀), H α τ ≤
        C₀ * ((Real.log T₀) ^ (-(β * α)) * α ^ (-(1 / 2 : ℝ))) := by
    intro α hα
    have hα_pos : 0 < α := hα.1
    have hα_half : α ≤ 1 / 2 := hα.2.trans (by norm_num)
    have hpull : ∫ τ in Set.Icc T₀ (2 * T₀), H α τ =
        ((Real.log T₀) ^ (-(β * α)) * Real.sqrt α) *
          ∫ τ in Set.Icc T₀ (2 * T₀),
            (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) τ *
              harperMajorantTotal 1 C_sl C_maj T₀ α τ := by
      simp only [H]; rw [MeasureTheory.integral_const_mul]
    rw [hpull]
    have hbd := harper_comb_majorant_bound hCsl1 hT_comb hL hM1 hM_le hC_mv hmv hα_pos.le hα_half
    have hls : logScale T₀ α ≤ 1 / α := by
      unfold logScale
      exact (min_le_right _ _).trans (one_div_le_one_div_of_le hα_pos (le_max_left _ _))
    have hsq_inv : Real.sqrt α * (1 / α) = α ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, show (1 : ℝ) / α = α ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one, one_div],
        ← Real.rpow_add hα_pos]; norm_num
    calc ((Real.log T₀) ^ (-(β * α)) * Real.sqrt α) *
          ∫ τ in Set.Icc T₀ (2 * T₀),
            (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) τ *
              harperMajorantTotal 1 C_sl C_maj T₀ α τ
        ≤ ((Real.log T₀) ^ (-(β * α)) * Real.sqrt α) * (C₀ * logScale T₀ α) :=
          mul_le_mul_of_nonneg_left hbd (mul_nonneg (Real.rpow_nonneg hlogT_pos.le _) (Real.sqrt_nonneg _))
      _ ≤ ((Real.log T₀) ^ (-(β * α)) * Real.sqrt α) * (C₀ * (1 / α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hls hC₀_nn)
            (mul_nonneg (Real.rpow_nonneg hlogT_pos.le _) (Real.sqrt_nonneg _))
      _ = C₀ * ((Real.log T₀) ^ (-(β * α)) * (Real.sqrt α * (1 / α))) := by ring
      _ = C₀ * ((Real.log T₀) ^ (-(β * α)) * α ^ (-(1 / 2 : ℝ))) := by rw [hsq_inv]
  have hrhs_int : IntegrableOn (fun α : ℝ => C₀ * ((Real.log T₀) ^ (-(β * α)) * α ^ (-(1 / 2 : ℝ))))
      (Set.Ioc (0 : ℝ) (1 / 4)) := by
    have hll_pos : 0 < Real.log (Real.log T₀) := by linarith [hL.hll_ge2]
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ))
      (b := β * Real.log (Real.log T₀)) (by norm_num) one_pos (mul_pos hβ hll_pos)
    have h1' : IntegrableOn (fun α : ℝ => C₀ * (α ^ (-(1 / 2 : ℝ)) * Real.exp (-(β * Real.log (Real.log T₀)) * α ^ (1 : ℝ))))
        (Set.Ioc (0 : ℝ) (1 / 4)) := (h1.mono_set Set.Ioc_subset_Ioi_self).const_mul C₀
    refine h1'.congr_fun (fun α _ => ?_) measurableSet_Ioc
    dsimp only
    rw [Real.rpow_one, Real.rpow_def_of_pos hlogT_pos]
    have hexp : Real.log (Real.log T₀) * -(β * α) = -(β * Real.log (Real.log T₀)) * α := by ring
    rw [hexp]; ring
  have hmono : ∫ α in Set.Ioc (0 : ℝ) (1 / 4), ∫ τ in Set.Icc T₀ (2 * T₀), H α τ ≤
      ∫ α in Set.Ioc (0 : ℝ) (1 / 4), C₀ * ((Real.log T₀) ^ (-(β * α)) * α ^ (-(1 / 2 : ℝ))) :=
    setIntegral_le_of_nonneg_of_le measurableSet_Ioc
      (fun α _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc fun τ _ =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hlogT_pos.le _) (Real.sqrt_nonneg _))
          (mul_nonneg (mul_nonneg (div_nonneg hL_pos.le (by linarith)) (fejerComb_nonneg _ _ _))
            (harperMajorantTotal_nonneg hT_gt1.le τ)))
      hinner hrhs_int
  refine hmono.trans ?_
  rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact mul_le_mul_of_nonneg_left (integral_contour_weight_le hβ hT) hC₀_nn

private lemma continuousOn_prod_slice {f : ℝ × ℝ → ℝ} {s₁ s₂ : Set ℝ} {y : ℝ}
    (hf : ContinuousOn f (s₁ ×ˢ s₂)) (hy : y ∈ s₂) :
    ContinuousOn (fun x => f (x, y)) s₁ :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, hy⟩

/-! ## 3. Headline Theorem: No-Cap Periodic Comb Bound on `1 ≤ M ≤ T₀^{3/20}` -/

/-- **Track 3B No-Cap `N̄`-Periodic Comb Bound:**
For all `δ_gap ∈ (0, 1/2]` and `β > 0`, there exist `M`-uniform constants `K_Har > 0` and
`T_har > exp(exp 1)` such that for every `UncorrelatedBlockPhaseModel` `m`, every `T₀ ≥ T_har`,
and every `1 ≤ M ≤ T₀^{3/20}`, under RH + `HardGap δ_gap T₀`:
`E_cut m δ_gap β M T₀ ≤ K_Har * (m.v1 / (β * log (log T₀))) * (1 + log T₀ / M)`. -/
theorem comb_cut_bound {δ_gap β : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hβ0 : 0 < β) :
    ∃ K_Har T_har : ℝ, 0 < K_Har ∧ Real.exp (Real.exp 1) < T_har ∧
      ∀ (m : UncorrelatedBlockPhaseModel) (M T₀ : ℝ),
        1 ≤ M → T_har ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        M ≤ T₀ ^ (3 / 20 : ℝ) →
        E_cut m δ_gap β M T₀ ≤
          K_Har * (m.v1 / (β * Real.log (Real.log T₀))) * (1 + Real.log T₀ / M) := by
  obtain ⟨C_maj, hCmaj_pos, hmaj⟩ := hardgap_prime_sum_majorant_E_gap_golden hδ0 hδ_half
  obtain ⟨C_mv, hC_mv, hmv⟩ := cont_dirichletPolyAt_l2_bound
  set C_sl : ℝ := max 1 (Real.log Real.goldenRatio / δ_gap)
  have hCsl1 : 1 ≤ C_sl := le_max_left _ _
  obtain ⟨T_thr, _, hL_of⟩ := exists_HarperLargeT one_pos hCsl1 hCmaj_pos
  set T_har : ℝ := max combMinT0 T_thr
  have hT_har_gt : Real.exp (Real.exp 1) < T_har := by
    have hee : Real.exp (Real.exp 1) < Real.exp (Real.exp 2) :=
      Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 2))
    linarith [combMinT0_gt_ee2, le_max_left combMinT0 T_thr]
  set K_Har : ℝ := 128 * harperMasterConst 1 C_sl C_maj * max 2880 (1 + C_mv)
  have hK_pos : 0 < K_Har := by
    have h1 := harperMasterConst_pos 1 C_sl C_maj
    have h2 : (0 : ℝ) < max 2880 (1 + C_mv) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    positivity
  refine ⟨K_Har, T_har, hK_pos, hT_har_gt, fun m M T₀ hM1 hT₀ hRH hHG hM_le => ?_⟩
  have hT_comb : combMinT0 ≤ T₀ := le_trans (le_max_left _ _) hT₀
  have hL : HarperLargeT 1 C_sl C_maj T₀ := hL_of T₀ (le_trans (le_max_right _ _) hT₀)
  have hT := hL.hT_ee1
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := by linarith [combMinT0_gt_ee2, hT_comb]
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT_gt1 : 1 < T₀ := lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos hT_gt1
  have hL_pos : 0 < cutLogT T₀ := cutLogT_pos hT
  have hll_pos : 0 < Real.log (Real.log T₀) := by linarith [hL.hll_ge2]
  set G : ℝ → ℝ := fun τ =>
    (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) τ *
      ∫ α in Set.Icc (0 : ℝ) (1 / 4),
        (Real.log T₀) ^ (-(β * α)) * Real.sqrt α * harperMajorantTotal 1 C_sl C_maj T₀ α τ
  obtain ⟨hG_int, hG_bd⟩ := comb_fubini_swap_le hCsl1 hT_comb hL hM1 hM_le hC_mv hmv hβ0
  have hG_nn : ∀ τ ∈ Set.Icc T₀ (2 * T₀), 0 ≤ G τ := fun τ _ =>
    mul_nonneg (mul_nonneg (div_nonneg hL_pos.le (by linarith)) (fejerComb_nonneg _ _ _))
      (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun α _ =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hlogT_pos.le _) (Real.sqrt_nonneg _))
          (harperMajorantTotal_nonneg hT_gt1.le τ))
  have hpt_E : ∀ τ ∈ E_gap δ_gap T₀,
      (cutShellAmp β T₀ τ) ^ 2 ≤
        Real.sqrt (Real.pi / (β * Real.log (Real.log T₀))) *
          ∫ α in Set.Icc (0 : ℝ) (1 / 4),
            (Real.log T₀) ^ (-(β * α)) * Real.sqrt α * harperMajorantTotal 1 C_sl C_maj T₀ α τ := by
    intro τ hτE
    have hτI : τ ∈ Set.Icc T₀ (2 * T₀) := ⟨hτE.1, hτE.2.1⟩
    refine cutShellAmp_sq_le (M := fun α => harperMajorantTotal 1 C_sl C_maj T₀ α τ) hT hβ0
      (continuousOn_prod_slice (continuousOn_harperMajorantTotal_prod hCsl1 hL) hτI)
      (fun α _ => harperMajorantTotal_nonneg hT_gt1.le τ) fun α hα => ?_
    have hα0 : 0 ≤ α := hα.1.le
    have hα_half : α ≤ 1 / 2 := hα.2.trans (by norm_num)
    have hmaj_inv : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))) ≤
        harperMajorantTotal 1 C_sl C_maj T₀ α τ := by
      refine harper_pointwise_majorant one_pos hCsl1 hL hα0 hα_half fun x hx2 hxT hβ32 => ?_
      have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 := by
        intro h0
        by_cases hre1 : 1 / 2 + α < 1
        · have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ ⟨h0, by simp; linarith, by simp; linarith⟩
          simp at hre; linarith [hα.1]
        · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
      have hnorm_pos : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζ_ne
      have hrew : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))) =
          Real.exp (2 * 1 * Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖⁻¹)) := by
        rw [Real.rpow_def_of_pos hnorm_pos, Real.log_inv]; congr 1; ring
      rw [hrew]
      have h1 := (hmaj hRH hHG hτE hx2 (hxT.trans hτI.1) hα0 hβ32).1
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      have hlogt := log_t_div_two_pi_le_log hT_ee2 hτI.1 hτI.2
      have hlogt_nn : 0 ≤ Real.log (τ / (2 * Real.pi)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [hHG.2.2.1, hτI.1]))
      have hslope : (Real.log Real.goldenRatio / δ_gap) * (Real.log (τ / (2 * Real.pi)) / Real.log x) ≤
          C_sl * (Real.log T₀ / Real.log x) :=
        mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right hlogt hlogx.le)
          (div_nonneg hlogt_nn hlogx.le) (by linarith)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
    by_cases h0 : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ = 0
    · rw [h0, inv_zero]; exact Real.sqrt_nonneg _
    · have hp : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖⁻¹) ^ 2 =
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))) := by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hp.le]; norm_num
      rw [hsq]; exact hmaj_inv
  have hwin : ∀ b ∈ cutIndices M T₀,
      (1 / (2 * cutEta T₀)) *
        ∫ τ in Set.Icc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀)
            ((b : ℝ) * cutSpacing M T₀ + cutEta T₀),
          (if τ ∈ E_gap δ_gap T₀ then (cutShellAmp β T₀ τ) ^ 2 else 0) ≤
        ((16 / Real.pi) * Real.sqrt (Real.pi / (β * Real.log (Real.log T₀)))) *
          ∫ τ in Set.Ioc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀)
              ((b : ℝ) * cutSpacing M T₀ + cutEta T₀) ∩ Set.Icc T₀ (2 * T₀), G τ := by
    intro b _
    set a_b := (b : ℝ) * cutSpacing M T₀ - cutEta T₀
    set c_b := (b : ℝ) * cutSpacing M T₀ + cutEta T₀
    set S_G : ℝ := (16 / Real.pi) * Real.sqrt (Real.pi / (β * Real.log (Real.log T₀)))
    have hSG_nn : 0 ≤ S_G := by positivity
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_const_mul]
    have hind_int : IntegrableOn (Set.indicator (Set.Icc T₀ (2 * T₀)) (fun τ => S_G * G τ)) (Set.Ioc a_b c_b) := by
      rw [IntegrableOn, MeasureTheory.integrable_indicator_iff measurableSet_Icc,
        IntegrableOn, Measure.restrict_restrict measurableSet_Icc, Set.inter_comm]
      exact (hG_int.mono_set Set.inter_subset_right).const_mul S_G
    have hle := setIntegral_le_of_nonneg_of_le
      (f := fun τ => (1 / (2 * cutEta T₀)) * if τ ∈ E_gap δ_gap T₀ then (cutShellAmp β T₀ τ) ^ 2 else 0)
      measurableSet_Ioc
      (fun τ _ => mul_nonneg (one_div_nonneg.mpr (by linarith [cutEta_pos hT]))
        (by split_ifs; exact sq_nonneg _; exact le_rfl))
      (fun τ hτ => by
        by_cases hτE : τ ∈ E_gap δ_gap T₀
        · have hτI : τ ∈ Set.Icc T₀ (2 * T₀) := ⟨hτE.1, hτE.2.1⟩
          rw [Set.indicator_of_mem hτI]
          simp only [hτE, ↓reduceIte]
          have habs : |τ - (b : ℝ) * cutSpacing M T₀| ≤ cutEta T₀ :=
            abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          have hcomb_lb : M / 32 ≤ fejerComb (combOrder M) (combFreq M T₀) τ :=
            fejerComb_lower_on_cut hM1 hT habs
          have hwt : 1 / (2 * cutEta T₀) ≤
              (16 / Real.pi) * ((cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) τ) := by
            have h1 : 1 / (2 * cutEta T₀) = cutLogT T₀ / (2 * Real.pi) := by
              unfold cutEta; field_simp [Real.pi_ne_zero, hL_pos.ne']
            rw [h1]
            calc cutLogT T₀ / (2 * Real.pi)
                = (16 / Real.pi) * ((cutLogT T₀ / M) * (M / 32)) := by
                  field_simp [Real.pi_ne_zero, show M ≠ 0 by linarith]; ring
              _ ≤ (16 / Real.pi) * ((cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) τ) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb_lb (by positivity)) (by positivity)
          calc 1 / (2 * cutEta T₀) * (cutShellAmp β T₀ τ) ^ 2
              ≤ ((16 / Real.pi) * ((cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) τ)) *
                  (Real.sqrt (Real.pi / (β * Real.log (Real.log T₀))) *
                    ∫ α in Set.Icc (0 : ℝ) (1 / 4),
                      (Real.log T₀) ^ (-(β * α)) * Real.sqrt α * harperMajorantTotal 1 C_sl C_maj T₀ α τ) :=
                mul_le_mul hwt (hpt_E τ hτE) (sq_nonneg _)
                  (mul_nonneg (by positivity) (mul_nonneg (by positivity) (fejerComb_nonneg _ _ _)))
            _ = S_G * G τ := by simp only [S_G, G]; ring
        · simp only [hτE, ↓reduceIte, mul_zero]
          exact Set.indicator_nonneg (fun u hu => mul_nonneg hSG_nn (hG_nn u hu)) τ)
      hind_int
    refine hle.trans_eq ?_
    rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, MeasureTheory.integral_const_mul]
  have hsum_le :
      ∑ b ∈ cutIndices M T₀,
        (1 / (2 * cutEta T₀)) *
          ∫ τ in Set.Icc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀)
              ((b : ℝ) * cutSpacing M T₀ + cutEta T₀),
            (if τ ∈ E_gap δ_gap T₀ then (cutShellAmp β T₀ τ) ^ 2 else 0) ≤
        ((16 / Real.pi) * Real.sqrt (Real.pi / (β * Real.log (Real.log T₀)))) *
          ∫ τ in Set.Icc T₀ (2 * T₀), G τ := by
    calc _ ≤ ∑ b ∈ cutIndices M T₀,
            ((16 / Real.pi) * Real.sqrt (Real.pi / (β * Real.log (Real.log T₀)))) *
              ∫ τ in Set.Ioc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀)
                  ((b : ℝ) * cutSpacing M T₀ + cutEta T₀) ∩ Set.Icc T₀ (2 * T₀), G τ :=
          Finset.sum_le_sum hwin
      _ = ((16 / Real.pi) * Real.sqrt (Real.pi / (β * Real.log (Real.log T₀)))) *
            ∑ b ∈ cutIndices M T₀,
              ∫ τ in Set.Ioc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀)
                  ((b : ℝ) * cutSpacing M T₀ + cutEta T₀) ∩ Set.Icc T₀ (2 * T₀), G τ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (cutWindows_disjoint_sum_le hM1 hT hG_nn hG_int) (by positivity)
  have hsum_nn : 0 ≤ ∑ b ∈ cutIndices M T₀,
      (1 / (2 * cutEta T₀)) *
        ∫ τ in Set.Icc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀)
            ((b : ℝ) * cutSpacing M T₀ + cutEta T₀),
          (if τ ∈ E_gap δ_gap T₀ then (cutShellAmp β T₀ τ) ^ 2 else 0) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (one_div_nonneg.mpr (by linarith [cutEta_pos hT]))
      (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
  have hsqrt_sq : Real.sqrt (Real.pi / (β * Real.log (Real.log T₀))) *
      Real.sqrt (Real.pi / (β * Real.log (Real.log T₀))) =
      Real.pi / (β * Real.log (Real.log T₀)) :=
    Real.mul_self_sqrt (div_nonneg Real.pi_pos.le (mul_pos hβ0 hll_pos).le)
  unfold E_cut
  calc jumpVar m * ((1 / T₀) * ∑ b ∈ cutIndices M T₀,
          (1 / (2 * cutEta T₀)) *
            ∫ τ in Set.Icc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀)
                ((b : ℝ) * cutSpacing M T₀ + cutEta T₀),
              (if τ ∈ E_gap δ_gap T₀ then (cutShellAmp β T₀ τ) ^ 2 else 0))
      ≤ (8 * m.v1) * ((1 / T₀) * (((16 / Real.pi) * Real.sqrt (Real.pi / (β * Real.log (Real.log T₀)))) *
          (harperMasterConst 1 C_sl C_maj * max 2880 (1 + C_mv) * (T₀ * (1 + Real.log T₀ / M)) *
            Real.sqrt (Real.pi / (β * Real.log (Real.log T₀)))))) := by
        refine mul_le_mul (jumpVar_le_eight_v1 m)
          (mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hG_bd (by positivity)))
            (by positivity))
          (mul_nonneg (by positivity) hsum_nn) (by linarith [m.v1_pos])
    _ = (128 * harperMasterConst 1 C_sl C_maj * max 2880 (1 + C_mv)) * m.v1 *
          (T₀ / T₀) * ((1 / Real.pi) * (Real.sqrt (Real.pi / (β * Real.log (Real.log T₀))) *
            Real.sqrt (Real.pi / (β * Real.log (Real.log T₀))))) * (1 + Real.log T₀ / M) := by ring
    _ = K_Har * (m.v1 / (β * Real.log (Real.log T₀))) * (1 + Real.log T₀ / M) := by
        rw [div_self hT_pos.ne', mul_one, hsqrt_sq]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hden : β * Real.log (Real.log T₀) ≠ 0 := (mul_pos hβ0 hll_pos).ne'
        simp only [K_Har]; field_simp [hpi, hden]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `comb_cut_bound` instantiates concretely at `δ_gap = 1 / 2`, `β = 1 / 50`. -/
example :
    ∃ K_Har T_har : ℝ, 0 < K_Har ∧ Real.exp (Real.exp 1) < T_har ∧
      ∀ (m : UncorrelatedBlockPhaseModel) (M T₀ : ℝ),
        1 ≤ M → T_har ≤ T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
        M ≤ T₀ ^ (3 / 20 : ℝ) →
        E_cut m (1 / 2) (1 / 50) M T₀ ≤
          K_Har * (m.v1 / ((1 / 50) * Real.log (Real.log T₀))) * (1 + Real.log T₀ / M) :=
  comb_cut_bound (by norm_num) le_rfl (by norm_num)

end HardGapBarrier1.HarperComb
