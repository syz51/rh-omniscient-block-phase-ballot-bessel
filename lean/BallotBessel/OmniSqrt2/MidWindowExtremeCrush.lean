/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MidWindowExtreme
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Fixed-`σ` Extreme-Set Crush Under RH Alone
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open HardGapBarrier1.SubharmonicDisk
  (continuousOn_zeta_inv_rpow_rectC zeta_inv_sq_le_disk_avg_rpow diskAt
   riemannZeta_ne_zero_of_re_gt_half)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-- **Fixed-`σ` RH-Only Extreme-Set Crush (`fixed_sigma_extreme_set_crush`):**
For any `1`-separated `B_ext ⊆ [T₀, 2 T₀]` obeying `HasMidBLD T₀ (topSliverM0 T₀) t` and
`B_ext.card / T₀ ≤ exp (-100 (L₂ T₀)²)` and any `s ∈ [2 L₃ T₀, L₂'(T₀)]`:
`(1 / T₀) ∑_{t ∈ B_ext} exp (2 zetaField s t - 2 s) ≤ C_fx exp (-40 (L₂ T₀)²)`. -/
theorem fixed_sigma_extreme_set_crush :
    ∃ C_fx T_fx : ℝ, 0 < C_fx ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_fx ∧
      (RiemannHypothesis → ∀ {T₀ s : ℝ} {B_ext : Finset ℝ},
        T_fx ≤ T₀ → 2 * L_3 T₀ ≤ s → s ≤ L2Prime T₀ →
        (∀ t ∈ B_ext, T₀ ≤ t ∧ t ≤ 2 * T₀) →
        (∀ t₁ ∈ B_ext, ∀ t₂ ∈ B_ext, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        (∀ t ∈ B_ext, HasMidBLD T₀ (topSliverM0 T₀) t) →
        (B_ext.card : ℝ) / T₀ ≤ Real.exp (-100 * (L_2 T₀) ^ 2) →
        (1 / T₀) * ∑ t ∈ B_ext, Real.exp (2 * zetaField s t - 2 * s) ≤
          C_fx * Real.exp (-40 * (L_2 T₀) ^ 2)) := by
  obtain ⟨C_mid, T_mid, hCmid, _, h4th⟩ := rh_only_bld_mid_fourth_moment
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hM0_top : Tendsto topSliverM0 atTop atTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hL3_top
  have hev : ∀ᶠ T₀ : ℝ in atTop,
      max T_mid 10000 ≤ T₀ ∧ 1 ≤ topSliverM0 T₀ ∧ 20 ≤ L_3 T₀ ∧
      4 * alpha0 T₀ ≤ Real.exp (-L2Prime T₀) := by
    filter_upwards [Filter.eventually_ge_atTop (max T_mid 10000),
      hM0_top.eventually (Filter.eventually_ge_atTop 1),
      hL2_top.eventually (Filter.eventually_ge_atTop 100),
      hL3_top.eventually (Filter.eventually_ge_atTop 20)] with T₀ hT hM0 hL2 hL3
    have hT10k : 10000 ≤ T₀ := le_trans (le_max_right _ _) hT
    have hlogT : 0 < Real.log T₀ := Real.log_pos (by linarith)
    have hLT_pos : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
    have hLT_ge : Real.log T₀ / 2 ≤ L_T T₀ := by
      unfold L_T; rw [Real.log_div (by linarith) (by positivity)]
      have hl2p : Real.log (2 * Real.pi) ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi), Real.pi_lt_four]
      have hlogT20 : 20 ≤ Real.log T₀ := by
        have h1 : Real.exp 100 ≤ Real.log T₀ := by unfold L_2 at hL2; rw [← Real.exp_log hlogT]; exact Real.exp_le_exp.mpr hL2
        linarith [Real.add_one_le_exp (100 : ℝ)]
      linarith
    have he_eq : Real.exp (-L2Prime T₀) = Real.exp (11 * L_3 T₀) / Real.log T₀ := by
      unfold L2Prime; rw [show -(L_2 T₀ - 11 * L_3 T₀) = 11 * L_3 T₀ - L_2 T₀ by ring, Real.exp_sub]
      congr 1; unfold L_2; exact Real.exp_log hlogT
    refine ⟨hT, hM0, hL3, ?_⟩
    rw [he_eq]; unfold alpha0
    have h1 : 4 * (2 * Real.pi / L_T T₀) ≤ 16 * Real.pi / Real.log T₀ := by
      rw [show 4 * (2 * Real.pi / L_T T₀) = 8 * Real.pi / L_T T₀ by ring, div_le_div_iff₀ hLT_pos hlogT]; nlinarith [hLT_ge, Real.pi_pos]
    exact h1.trans (div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (11 * L_3 T₀), Real.pi_lt_four]) hlogT.le)
  obtain ⟨T_fx, hTfx⟩ := Filter.eventually_atTop.mp hev
  refine ⟨4 * Real.sqrt C_mid, max T_fx (Real.exp (Real.exp (Real.exp 3))), by positivity, le_max_right _ _,
    fun hRH {T₀ s B_ext} hT₀ hs_lo hs_hi hB hsep hbld hcard => ?_⟩
  obtain ⟨hTmid10k, hM0_1, hL3_20, h4α0_le⟩ := hTfx T₀ (le_trans (le_max_left _ _) hT₀)
  have hTmid_le : T_mid ≤ T₀ := le_trans (le_max_left _ _) hTmid10k
  have hT10k : 10000 ≤ T₀ := le_trans (le_max_right _ _) hTmid10k
  have hT₀_pos : 0 < T₀ := by linarith
  set α : ℝ := Real.exp (-s)
  have hα_pos : 0 < α := Real.exp_pos _
  have hα_lo : Real.exp (-L2Prime T₀) ≤ α := Real.exp_le_exp.mpr (by linarith)
  have hα_hi : α ≤ Real.exp (-(2 * L_3 T₀)) := Real.exp_le_exp.mpr (by linarith)
  have hα_half : α ≤ 1 / 2 := by
    have h1 : Real.exp (-(2 * L_3 T₀)) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (2 * L_3 T₀)]
    exact hα_hi.trans h1
  -- Rewrite `exp (2 zetaField s t - 2 s) = α² * ‖ζ(1/2 + α + i t)‖⁻²`
  have hterm_eq : ∀ t ∈ B_ext, Real.exp (2 * zetaField s t - 2 * s) =
      α ^ 2 * ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := fun t ht => by
    have hζ : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half hRH (by simp; linarith)
        (fun h => by have := congrArg Complex.im h; simp at this; linarith [(hB t ht).1]))
    rw [Real.exp_sub, show 2 * zetaField s t = ((2 : ℕ) : ℝ) * zetaField s t by norm_num, Real.exp_nat_mul,
      show zetaField s t = Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) by rfl,
      Real.exp_log (inv_pos.mpr hζ), show Real.exp (2 * s) = (α ^ 2)⁻¹ by
        dsimp only [α]; rw [Real.exp_neg, inv_pow, inv_inv, ← Real.exp_nat_mul]; congr 1,
      div_inv_eq_mul, mul_comm, Real.rpow_neg hζ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  -- Disk average + `rh_only_bld_mid_fourth_moment` (exact copy of `MidWindowFourthMoment` Step 2)
  set U_ext : Set ℝ := ⋃ t ∈ B_ext, Set.Icc (t - α / 2) (t + α / 2)
  have hU_meas : MeasurableSet U_ext := Finset.measurableSet_biUnion B_ext fun _ _ => measurableSet_Icc
  have hU_sub : U_ext ⊆ Set.Icc (T₀ - 1) (2 * T₀ + 1) := by
    intro u hu; obtain ⟨t, ht, hI⟩ := Set.mem_iUnion₂.mp hu
    exact ⟨by linarith [(hB t ht).1, hI.1], by linarith [(hB t ht).2, hI.2]⟩
  have hpt_avg : ∀ t ∈ B_ext,
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
        Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)) := fun t ht => by
    have h1 := zeta_inv_sq_le_disk_avg_rpow hRH (t := t) hα_pos (by linarith [(hB t ht).1, hT10k]) (p := 2) (by norm_num)
    have hfac : 1 / (Real.pi * (α / 2) ^ 2) = 4 / (Real.pi * α ^ 2) := by field_simp [Real.pi_pos.ne', hα_pos.ne']; ring
    rw [hfac, ← Real.sqrt_eq_rpow] at h1
    simpa only [show -(2 * (2 : ℝ)) = (-4 : ℝ) by norm_num, diskAt] using h1
  have hcs_sum : ∑ t ∈ B_ext, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
      Real.sqrt (B_ext.card : ℝ) *
        Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)) := by
    have h1 := Finset.sum_le_sum hpt_avg
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq B_ext (fun _ => (1 : ℝ))
      (fun t => Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    have hsq_r : ∑ t ∈ B_ext, (Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ))) ^ 2 =
        (4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => Real.sq_sqrt (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
    rw [hsq_r] at h2
    have hrt := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)] at hrt
    exact h1.trans hrt
  have hsum_disks : ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ) ≤
      ∫ σ in Set.Icc (α / 2) (3 * α / 2), ∫ u in U_ext, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) := by
    have hcont_rec : ContinuousOn (fun z : ℂ => ‖riemannZeta z‖ ^ (-4 : ℝ))
        (Complex.re ⁻¹' Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ∩ Complex.im ⁻¹' Set.Icc (T₀ - 1) (2 * T₀ + 1)) := by
      have hc := continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + α / 2) (b := 1 / 2 + 3 * α / 2)
        (u₁ := T₀ - 1) (u₂ := 2 * T₀ + 1) (p := 2) (by linarith) (by linarith)
      exact hc.congr fun z _ => by norm_num
    have hsub_u : (⋃ t ∈ B_ext, diskAt α t) ⊆
        (Complex.re ⁻¹' Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2)) ∩ Complex.im ⁻¹' U_ext := by
      intro z hz; obtain ⟨t, ht, hdz⟩ := Set.mem_iUnion₂.mp hz
      have hdist : ‖z - (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ < α / 2 := by simpa [diskAt, Complex.dist_eq] using hdz
      have hre := (Complex.abs_re_le_norm _).trans hdist.le; have him := (Complex.abs_im_le_norm _).trans hdist.le
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero, Complex.sub_im, Complex.add_im, zero_add] at hre him
      exact ⟨⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩,
        Set.mem_iUnion₂.mpr ⟨t, ht, by linarith [(abs_le.mp him).1], by linarith [(abs_le.mp him).2]⟩⟩
    have hdisj : Set.PairwiseDisjoint (B_ext : Set ℝ) (fun t => diskAt α t) := by
      intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz1 hz2
      have h1 : ‖z - (((1 / 2 + α : ℝ) : ℂ) + (t₁ : ℂ) * Complex.I)‖ < α / 2 := by simpa [diskAt, Complex.dist_eq] using hz1
      have h2 : ‖z - (((1 / 2 + α : ℝ) : ℂ) + (t₂ : ℂ) * Complex.I)‖ < α / 2 := by simpa [diskAt, Complex.dist_eq] using hz2
      have him1 := (Complex.abs_im_le_norm _).trans h1.le; have him2 := (Complex.abs_im_le_norm _).trans h2.le
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him1 him2
      have hsep1 := hsep t₁ ht₁ t₂ ht₂ hne
      have : |t₁ - t₂| ≤ |z.im - t₁| + |z.im - t₂| := by rw [show t₁ - t₂ = -(z.im - t₁) + (z.im - t₂) by ring]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith
    have hbox_meas : MeasurableSet ((Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2)) ×ˢ U_ext) := measurableSet_Icc.prod hU_meas
    have hbox_sub : (Complex.re ⁻¹' Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ∩ Complex.im ⁻¹' U_ext) ⊆
        (Complex.re ⁻¹' Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ∩ Complex.im ⁻¹' Set.Icc (T₀ - 1) (2 * T₀ + 1)) :=
      fun z hz => ⟨hz.1, hU_sub hz.2⟩
    have hbox_int : IntegrableOn (fun z : ℂ => ‖riemannZeta z‖ ^ (-4 : ℝ))
        (Complex.re ⁻¹' Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ∩ Complex.im ⁻¹' U_ext) volume := by
      have hcomp : IsCompact (Complex.re ⁻¹' Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ∩ Complex.im ⁻¹' Set.Icc (T₀ - 1) (2 * T₀ + 1)) := by
        have heq : (Complex.re ⁻¹' Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ∩ Complex.im ⁻¹' Set.Icc (T₀ - 1) (2 * T₀ + 1)) =
            Complex.equivRealProdCLM.symm '' (Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ Set.Icc (T₀ - 1) (2 * T₀ + 1)) := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_prod]
          exact ⟨fun h => ⟨(z.re, z.im), h, Complex.ext rfl rfl⟩, fun ⟨p, hp, hpeq⟩ => by rw [← hpeq]; exact hp⟩
        rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
      exact (hcont_rec.integrableOn_compact hcomp).mono_set hbox_sub
    have hsum_eq : ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ) ≤
        ∫ z in Complex.re ⁻¹' Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ∩ Complex.im ⁻¹' U_ext, ‖riemannZeta z‖ ^ (-4 : ℝ) := by
      rw [← integral_biUnion_finset B_ext (fun _ _ => by unfold diskAt; exact measurableSet_ball) hdisj
        (fun t ht => hbox_int.mono_set ((Set.subset_biUnion_of_mem ht).trans hsub_u))]
      exact setIntegral_mono_set hbox_int (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _) (Filter.Eventually.of_forall hsub_u)
    refine hsum_eq.trans_eq ?_
    set S_box : Set ℂ := Complex.re ⁻¹' Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ∩ Complex.im ⁻¹' U_ext
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' S_box =
        Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ U_ext := by
      ext ⟨x, y⟩; simp only [S_box, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod]
      have hre : (Complex.measurableEquivRealProd.symm (x, y)).re = x := rfl
      have him : (Complex.measurableEquivRealProd.symm (x, y)).im = y := rfl
      rw [hre, him]
    have hmap : ∫ z in S_box, ‖riemannZeta z‖ ^ (-4 : ℝ) =
        ∫ p in Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ U_ext,
          ‖riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-4 : ℝ) := by
      have h1 := Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding (fun z : ℂ => ‖riemannZeta z‖ ^ (-4 : ℝ)) S_box
      rw [hpre] at h1; rw [← h1]
      refine setIntegral_congr_fun (measurableSet_Icc.prod hU_meas) fun p _ => ?_
      congr 3; apply Complex.ext <;> simp
    have hprod_int : IntegrableOn (fun p : ℝ × ℝ => ‖riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
        (Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ U_ext) := by
      have hfull : IntegrableOn (fun p : ℝ × ℝ => ‖riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
          (Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ Set.Icc (T₀ - 1) (2 * T₀ + 1)) :=
        (hcont_rec.comp ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
          (fun p hp => ⟨by simpa using hp.1, by simpa using hp.2⟩)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      exact hfull.mono_set (Set.prod_mono Subset.rfl hU_sub)
    rw [hmap, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hprod_int]
    have htr : ∫ x in Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2),
          ∫ u in U_ext, ‖riemannZeta ((x : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) =
        ∫ σ in Set.Icc (α / 2) (3 * α / 2), ∫ u in U_ext, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith)]
      have hcomp := intervalIntegral.integral_comp_add_left
        (f := fun x : ℝ => ∫ u in U_ext, ‖riemannZeta ((x : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
        (a := α / 2) (b := 3 * α / 2) (1 / 2 : ℝ)
      simpa using hcomp.symm
    exact htr
  have hσ_int_le : (1 / T₀) * ∫ σ in Set.Icc (α / 2) (3 * α / 2),
        ∫ u in U_ext, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) ≤
      α * (C_mid * Real.exp (4 * (L_2 T₀) ^ 2)) := by
    have hpt_σ : ∀ σ ∈ Set.Icc (α / 2) (3 * α / 2),
        (1 / T₀) * ∫ u in U_ext, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ) ≤
          C_mid * Real.exp (4 * (L_2 T₀) ^ 2) := fun σ hσ => by
      refine h4th hRH hTmid_le (by linarith [hσ.1, hα_lo]) (by linarith [hσ.2, hα_half]) hU_meas hU_sub fun u hu x hx0 hx_hi => ?_
      obtain ⟨t, ht, hI⟩ := Set.mem_iUnion₂.mp hu
      exact bld_disk_Ncount_transfer hT10k hM0_1 (h4α0_le.trans hα_lo) (by linarith) hσ.1 hσ.2
        (abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩) (hbld t ht) x hx0 hx_hi
    have hint_σ : IntegrableOn (fun σ : ℝ => ∫ u in U_ext, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
        (Set.Icc (α / 2) (3 * α / 2)) volume := by
      have hcont_rec : ContinuousOn (fun z : ℂ => ‖riemannZeta z‖ ^ (-4 : ℝ))
          (Complex.re ⁻¹' Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ∩ Complex.im ⁻¹' Set.Icc (T₀ - 1) (2 * T₀ + 1)) :=
        (continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + α / 2) (b := 1 / 2 + 3 * α / 2)
          (u₁ := T₀ - 1) (u₂ := 2 * T₀ + 1) (p := 2) (by linarith) (by linarith)).congr fun z _ => by norm_num
      have hcomp : IsCompact (Set.Icc (α / 2) (3 * α / 2) ×ˢ Set.Icc (T₀ - 1) (2 * T₀ + 1)) := isCompact_Icc.prod isCompact_Icc
      have hcont_p : ContinuousOn (fun p : ℝ × ℝ => ‖riemannZeta (((1 / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
          (Set.Icc (α / 2) (3 * α / 2) ×ˢ Set.Icc (T₀ - 1) (2 * T₀ + 1)) :=
        hcont_rec.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (((1 / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)).continuousOn
          fun p hp => ⟨⟨by simp [hp.1.1], by simp [hp.1.2]⟩, ⟨by simp [hp.2.1], by simp [hp.2.2]⟩⟩
      have hp_int := (hcont_p.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ))) hcomp).mono_set (Set.prod_mono_right hU_sub)
      have hp_prod : Integrable (fun p : ℝ × ℝ => ‖riemannZeta (((1 / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ (-4 : ℝ))
          ((volume.restrict (Set.Icc (α / 2) (3 * α / 2))).prod (volume.restrict U_ext)) := by
        unfold IntegrableOn at hp_int
        rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hp_int
      exact hp_prod.integral_prod_left
    rw [← integral_const_mul]
    calc ∫ σ in Set.Icc (α / 2) (3 * α / 2), (1 / T₀) * ∫ u in U_ext, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-4 : ℝ)
        ≤ ∫ _σ in Set.Icc (α / 2) (3 * α / 2), (C_mid * Real.exp (4 * (L_2 T₀) ^ 2)) :=
          setIntegral_mono_on (hint_σ.const_mul _) (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hpt_σ
      _ = α * (C_mid * Real.exp (4 * (L_2 T₀) ^ 2)) := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
  have h4pi : Real.sqrt (4 / (Real.pi * α ^ 2) * α) ≤ 4 * α ^ (-(1 / 2 : ℝ)) := by
    rw [show 4 / (Real.pi * α ^ 2) * α = (4 / Real.pi) / α by field_simp [Real.pi_pos.ne', hα_pos.ne'],
      Real.sqrt_div (by positivity), Real.rpow_neg hα_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  have hexp_comb : Real.sqrt (Real.exp (-100 * (L_2 T₀) ^ 2)) * Real.sqrt (Real.exp (4 * (L_2 T₀) ^ 2)) ≤
      Real.exp (-40 * (L_2 T₀) ^ 2) := by
    rw [← Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (L_2 T₀)])
  have hα_pow : α ^ 2 * α ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    have h1 : α ^ 2 * α ^ (-(1 / 2 : ℝ)) = α ^ (3 / 2 : ℝ) := by
      rw [show α ^ 2 = α ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two α).symm, ← Real.rpow_add hα_pos]; norm_num
    rw [h1]; exact Real.rpow_le_one hα_pos.le (by linarith) (by norm_num)
  calc (1 / T₀) * ∑ t ∈ B_ext, Real.exp (2 * zetaField s t - 2 * s)
      = α ^ 2 * ((1 / T₀) * ∑ t ∈ B_ext, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) := by
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]; ring
    _ ≤ α ^ 2 * (Real.sqrt ((B_ext.card : ℝ) / T₀) *
          Real.sqrt ((4 / (Real.pi * α ^ 2)) * ((1 / T₀) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
        have hrew : Real.sqrt ((B_ext.card : ℝ) / T₀) *
            Real.sqrt ((4 / (Real.pi * α ^ 2)) * ((1 / T₀) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ))) =
          (1 / T₀) * (Real.sqrt (B_ext.card : ℝ) *
            Real.sqrt ((4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ))) := by
          have hsum_nn : 0 ≤ (4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              setIntegral_nonneg (by unfold diskAt; exact measurableSet_ball) fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          rw [Real.sqrt_div (Nat.cast_nonneg _), show (4 / (Real.pi * α ^ 2)) * ((1 / T₀) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)) =
            ((4 / (Real.pi * α ^ 2)) * ∑ t ∈ B_ext, ∫ z in diskAt α t, ‖riemannZeta z‖ ^ (-4 : ℝ)) / T₀ by ring,
            Real.sqrt_div hsum_nn]
          field_simp [hT₀_pos.ne', (Real.sqrt_pos.mpr hT₀_pos).ne']
          rw [Real.sq_sqrt hT₀_pos.le]; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hcs_sum (by positivity)
    _ ≤ α ^ 2 * (Real.sqrt (Real.exp (-100 * (L_2 T₀) ^ 2)) *
          Real.sqrt ((4 / (Real.pi * α ^ 2)) * (α * (C_mid * Real.exp (4 * (L_2 T₀) ^ 2))))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hcard)
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsum_disks (by positivity)).trans hσ_int_le) (by positivity)))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg α)
    _ = α ^ 2 * (Real.sqrt (4 / (Real.pi * α ^ 2) * α) * Real.sqrt C_mid *
          (Real.sqrt (Real.exp (-100 * (L_2 T₀) ^ 2)) * Real.sqrt (Real.exp (4 * (L_2 T₀) ^ 2)))) := by
        congr 1; rw [show (4 / (Real.pi * α ^ 2)) * (α * (C_mid * Real.exp (4 * (L_2 T₀) ^ 2))) =
          (4 / (Real.pi * α ^ 2) * α) * (C_mid * Real.exp (4 * (L_2 T₀) ^ 2)) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul hCmid.le]; ring
    _ ≤ α ^ 2 * ((4 * α ^ (-(1 / 2 : ℝ))) * Real.sqrt C_mid * Real.exp (-40 * (L_2 T₀) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right h4pi (Real.sqrt_nonneg _)) hexp_comb (by positivity) (by positivity)) (sq_nonneg α)
    _ = (α ^ 2 * α ^ (-(1 / 2 : ℝ))) * (4 * Real.sqrt C_mid * Real.exp (-40 * (L_2 T₀) ^ 2)) := by ring
    _ ≤ 1 * (4 * Real.sqrt C_mid * Real.exp (-40 * (L_2 T₀) ^ 2)) := mul_le_mul_of_nonneg_right hα_pow (by positivity)
    _ = _ := one_mul _

end

/-- Concrete non-vacuity witness for `MidWindowExtremeCrush`. -/
example : ∃ C_fx : ℝ, 0 < C_fx :=
  let ⟨C_fx, _, h2, _, _⟩ := fixed_sigma_extreme_set_crush; ⟨C_fx, h2⟩

end BallotBessel.OmniSqrt2
