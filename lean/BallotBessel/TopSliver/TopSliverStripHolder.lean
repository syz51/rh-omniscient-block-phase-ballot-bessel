/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.TopSliverContMoment
import HardGapBarrier1.SubharmonicDisk.T3C_OverlapAndHolder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — BLD-Filtered Strip Disk-Union Hölder & Top-Sliver Cauchy–Schwarz (`TopSliverStripHolder`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. **`disk_union_holder_bound_strip`:** BLD-filtered disjoint 2D subharmonic-disk Hölder bound on
   the strip `S_strip = [1/2 + α/2, 1/2 + 3α/2] × U_B` (`U_B = ⋃ t ∈ B, [t - α/2, t + α/2]`),
   so every `(σ, u)` in the strip stays within `α/2 ≤ σ` of a `HasMidBLD` point `t ∈ B`.
2. **`top_sliver_decay_tendsto_zero`:** Proves the explicit top-sliver prefactor decay
   `32 * 121 * (L_3 T)² * exp((A + 1) * (L_3 T)^{3/5} * (L_4 T)^8 - (1/2) * L_3 T) → 0`.
3. **`omniLaplaceTop_sq_le_cs`:** Cauchy–Schwarz on `s ∈ [L2Prime T₀, L_2 T₀]` (width `11 * L_3 T₀`)
   bounding `(omniLaplaceTop T₀ t)² ≤ (11 * L_3 T₀) * ∫_{L2Prime T₀}^{L_2 T₀} e^{-2s} ‖ζ(1/2 + e^{-s} + i t)‖^{-2} ds`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set Metric
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open BallotBessel.OmniSqrt2
open HardGapBarrier1.SubharmonicDisk

namespace BallotBessel.TopSliver

noncomputable section

/-! ## 1. BLD-Filtered Subharmonic-Disk Strip Hölder Bound -/

/-- BLD-filtered vertical strip `S_strip = [1/2 + α/2, 1/2 + 3α/2] × (⋃ t ∈ B, [t - α/2, t + α/2])`
disjoint-disk Hölder bound on `Δ_M`-separated `B ⊆ [T₀, 2 T₀]`. -/
theorem disk_union_holder_bound_strip (hRH : RiemannHypothesis) {B : Finset ℝ} {T₀ Δ_M α p : ℝ}
    (hT₀ : 10 ≤ T₀) (_hΔ : 0 < Δ_M) (hα : 0 < α) (hα1 : α ≤ 1) (hα_le : α ≤ Δ_M)
    (hp1 : 1 < p)
    (hB : ∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|)
    {M_mom : ℝ} (_hM_nn : 0 ≤ M_mom)
    (hmom : ∀ σ ∈ Set.Icc (α / 2) (3 * α / 2),
      ∫ u in (⋃ t ∈ B, Set.Icc (t - α / 2) (t + α / 2)),
        ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)) ≤ M_mom) :
    (1 / T₀) * (∑ t ∈ B, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
      (4 / (Real.pi * α ^ 2)) * (volume.real (diskUnion B α) / T₀) ^ (1 - 1 / p) *
        (α * (M_mom / T₀)) ^ (1 / p) := by
  set U_B : Set ℝ := ⋃ t ∈ B, Set.Icc (t - α / 2) (t + α / 2)
  set S_strip : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ∧ z.im ∈ U_B}
  set R : Set ℂ := rectC (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) (T₀ - 1) (2 * T₀ + 1)
  set U : Set ℂ := diskUnion B α
  set f : ℂ → ℝ := fun z => ‖riemannZeta z‖ ^ (-2 : ℝ)
  set fp : ℂ → ℝ := fun z => ‖riemannZeta z‖ ^ (-(2 * p))
  have hT₀_pos : 0 < T₀ := by linarith
  have hp_pos : 0 < p := by linarith
  have hU_sub_S : U ⊆ S_strip := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨t, ht, hzt⟩
    have hre := abs_lt.mp (abs_re_im_lt_of_mem_diskAt hzt).1
    have him := abs_lt.mp (abs_re_im_lt_of_mem_diskAt hzt).2
    refine ⟨⟨by linarith, by linarith⟩, Set.mem_iUnion₂.mpr ⟨t, ht, ⟨by linarith, by linarith⟩⟩⟩
  have hS_sub_R : S_strip ⊆ R := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz.2 with ⟨t, ht, hzt⟩
    exact ⟨hz.1, ⟨by linarith [(hB t ht).1, hzt.1], by linarith [(hB t ht).2, hzt.2]⟩⟩
  have hU_sub_R : U ⊆ R := hU_sub_S.trans hS_sub_R
  have hUB_meas : MeasurableSet U_B := Finset.measurableSet_biUnion B fun _ _ => measurableSet_Icc
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion B fun _ _ => measurableSet_ball
  have hS_meas : MeasurableSet S_strip :=
    (Complex.continuous_re.measurable measurableSet_Icc).inter (Complex.continuous_im.measurable hUB_meas)
  have hf_cont : ContinuousOn f R := by
    have h := continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + α / 2) (b := 1 / 2 + 3 * α / 2)
      (u₁ := T₀ - 1) (u₂ := 2 * T₀ + 1) (p := 1) (by linarith) (by linarith)
    simpa only [f, mul_one] using h
  have hfp_cont : ContinuousOn fp R :=
    continuousOn_zeta_inv_rpow_rectC hRH (a := 1 / 2 + α / 2) (b := 1 / 2 + 3 * α / 2)
      (u₁ := T₀ - 1) (u₂ := 2 * T₀ + 1) (p := p) (by linarith) (by linarith)
  have hf_int_R : IntegrableOn f R := hf_cont.integrableOn_compact (isCompact_rectC _ _ _ _)
  have hfp_int_R : IntegrableOn fp R := hfp_cont.integrableOn_compact (isCompact_rectC _ _ _ _)
  have hfp_int_S : IntegrableOn fp S_strip := hfp_int_R.mono_set hS_sub_R
  have hfp_eq : ∀ z : ℂ, f z ^ p = fp z := fun z => by
    simp only [f, fp, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  have hsum_eq_U : ∑ t ∈ B, ∫ z in diskAt α t, f z = ∫ z in U, f z := by
    have hdisj := disks_pairwiseDisjoint_of_le hα_le hsep
    exact (MeasureTheory.integral_biUnion_finset B (fun _ _ => measurableSet_ball) hdisj
      (fun t ht => hf_int_R.mono_set (diskAt_subset_rectC (by linarith [(hB t ht).1]) (by linarith [(hB t ht).2])))).symm
  have hsum_disk : ∑ t ∈ B, f (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≤
      (4 / (Real.pi * α ^ 2)) * ∫ z in U, f z := by
    rw [← hsum_eq_U, Finset.mul_sum]
    have hfac : 1 / (Real.pi * (α / 2) ^ 2) = 4 / (Real.pi * α ^ 2) := by
      field_simp [Real.pi_pos.ne', hα.ne']; ring
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← hfac]
    exact zeta_inv_sq_le_disk_avg hRH hα (by linarith [(hB t ht).1])
  -- Hölder on U dominated by ∫_{S_strip} fp
  have hU_holder : ∫ z in U, f z ≤ (volume.real U) ^ (1 - 1 / p) * (∫ z in S_strip, fp z) ^ (1 / p) := by
    have hint_U_le_S : ∫ z in U, fp z ≤ ∫ z in S_strip, fp z :=
      MeasureTheory.setIntegral_mono_set hfp_int_S
        (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
        (Filter.Eventually.of_forall hU_sub_S)
    have hint_U_nn : 0 ≤ ∫ z in U, fp z :=
      MeasureTheory.setIntegral_nonneg hU_meas fun z _ => Real.rpow_nonneg (norm_nonneg _) _
    set μ : Measure ℂ := volume.restrict U
    have hU_fin : volume U < ⊤ := lt_of_le_of_lt (measure_mono hU_sub_R) (isCompact_rectC _ _ _ _).measure_lt_top
    have : IsFiniteMeasure μ := ⟨by simpa [μ] using hU_fin⟩
    have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
    obtain ⟨C, hC⟩ := (isCompact_rectC _ _ _ _).exists_bound_of_continuousOn hf_cont
    have hf_meas : AEStronglyMeasurable f μ := (hf_cont.mono hU_sub_R).aestronglyMeasurable hU_meas
    have hf_Lp : MemLp f (ENNReal.ofReal p) μ :=
      MemLp.of_bound hf_meas C (ae_restrict_of_forall_mem hU_meas fun z hz => hC z (hU_sub_R hz))
    have h1_Lq : MemLp (fun _ : ℂ => (1 : ℝ)) (ENNReal.ofReal (Real.conjExponent p)) μ := memLp_const 1
    have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
      (Filter.Eventually.of_forall fun _ => zero_le_one) hf_Lp h1_Lq
    simp only [mul_one, Real.one_rpow] at hh
    have h1_int : ∫ _ : ℂ, (1 : ℝ) ∂μ = volume.real U := by simp [μ, Measure.real]
    have hfp_int : ∫ z : ℂ, f z ^ p ∂μ = ∫ z in U, fp z := by simp_rw [hfp_eq]; rfl
    rw [h1_int, hfp_int] at hh
    have hexp : 1 / Real.conjExponent p = 1 - 1 / p := by
      have hinv := hpq.inv_add_inv_eq_one; simp only [one_div]; linarith
    rw [hexp, mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hint_U_nn hint_U_le_S (by positivity))
      (Real.rpow_nonneg MeasureTheory.measureReal_nonneg _))
  -- Fubini on S_strip
  have hS_le : ∫ z in S_strip, fp z ≤ α * M_mom := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' S_strip =
        Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ U_B := by
      ext ⟨x, y⟩; simp [S_strip]
    have hmap : ∫ z in S_strip, fp z =
        ∫ q in Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ U_B,
          fp ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) := by
      have h1 := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding
        fp S_strip
      rw [hpre] at h1
      rw [← h1]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod hUB_meas) fun q _ =>
        congrArg fp (Complex.ext (by simp) (by simp))
    have hint_prod : IntegrableOn (fun q : ℝ × ℝ => fp ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
        (Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ U_B) := by
      have h1 : IntegrableOn (fun q : ℝ × ℝ => fp (Complex.measurableEquivRealProd.symm q))
          (Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2) ×ˢ U_B) := by
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hfp_int_S
      exact h1.congr_fun (fun q _ => congrArg fp (Complex.ext (by simp) (by simp))) (measurableSet_Icc.prod hUB_meas)
    rw [hmap, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
    have hinner_le : ∀ x ∈ Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2),
        ∫ u in U_B, fp ((x : ℂ) + (u : ℂ) * Complex.I) ≤ M_mom := fun x hx => by
      have hσ_mem : x - 1 / 2 ∈ Set.Icc (α / 2) (3 * α / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hrew : (fun u : ℝ => fp ((x : ℂ) + (u : ℂ) * Complex.I)) =
          fun u : ℝ => ‖riemannZeta (((1 / 2 + (x - 1 / 2) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * p)) := by
        ext u; congr 3; ring_nf
      rw [hrew]
      exact hmom (x - 1 / 2) hσ_mem
    have hint_prod_m : Integrable (fun q : ℝ × ℝ => fp ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
        ((volume.restrict (Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2))).prod (volume.restrict U_B)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hint_prod
    have hinner_int : IntegrableOn (fun x : ℝ => ∫ u in U_B, fp ((x : ℂ) + (u : ℂ) * Complex.I))
        (Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2)) :=
      hint_prod_m.integral_prod_left
    have hconst_int : IntegrableOn (fun _ : ℝ => M_mom) (Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2)) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    calc ∫ x in Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2),
            ∫ u in U_B, fp ((x : ℂ) + (u : ℂ) * Complex.I)
        ≤ ∫ _x in Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2), M_mom :=
          MeasureTheory.setIntegral_mono_on hinner_int hconst_int measurableSet_Icc hinner_le
      _ = volume.real (Set.Icc (1 / 2 + α / 2) (1 / 2 + 3 * α / 2)) * M_mom := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ = α * M_mom := by
          rw [Real.volume_real_Icc_of_le (by linarith)]
          congr 1; ring
  have hS_nn : 0 ≤ ∫ z in S_strip, fp z :=
    MeasureTheory.setIntegral_nonneg hS_meas fun z _ => Real.rpow_nonneg (norm_nonneg _) _
  have hscale : (1 / T₀) * ((volume.real U) ^ (1 - 1 / p) * (∫ z in S_strip, fp z) ^ (1 / p)) =
      (volume.real U / T₀) ^ (1 - 1 / p) * ((∫ z in S_strip, fp z) / T₀) ^ (1 / p) := by
    rw [Real.div_rpow MeasureTheory.measureReal_nonneg hT₀_pos.le,
      Real.div_rpow hS_nn hT₀_pos.le]
    have hT_split : T₀ ^ (1 - 1 / p) * T₀ ^ (1 / p) = T₀ := by
      rw [← Real.rpow_add hT₀_pos, show (1 - 1 / p) + 1 / p = 1 by ring, Real.rpow_one]
    have hrew : ((volume.real U) ^ (1 - 1 / p) / T₀ ^ (1 - 1 / p)) *
        ((∫ z in S_strip, fp z) ^ (1 / p) / T₀ ^ (1 / p)) =
        ((volume.real U) ^ (1 - 1 / p) * (∫ z in S_strip, fp z) ^ (1 / p)) /
          (T₀ ^ (1 - 1 / p) * T₀ ^ (1 / p)) := by ring
    rw [hrew, hT_split]; ring
  have hdiv_le : ((∫ z in S_strip, fp z) / T₀) ^ (1 / p) ≤ (α * (M_mom / T₀)) ^ (1 / p) := by
    apply Real.rpow_le_rpow (div_nonneg hS_nn hT₀_pos.le) _ (by positivity)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hS_le hT₀_pos.le
  calc (1 / T₀) * ∑ t ∈ B, f (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      ≤ (1 / T₀) * ((4 / (Real.pi * α ^ 2)) * ∫ z in U, f z) :=
        mul_le_mul_of_nonneg_left hsum_disk (by positivity)
    _ ≤ (1 / T₀) * ((4 / (Real.pi * α ^ 2)) * ((volume.real U) ^ (1 - 1 / p) * (∫ z in S_strip, fp z) ^ (1 / p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_holder (by positivity)) (by positivity)
    _ = (4 / (Real.pi * α ^ 2)) * ((1 / T₀) * ((volume.real U) ^ (1 - 1 / p) * (∫ z in S_strip, fp z) ^ (1 / p))) := by ring
    _ = (4 / (Real.pi * α ^ 2)) * ((volume.real U / T₀) ^ (1 - 1 / p) * ((∫ z in S_strip, fp z) / T₀) ^ (1 / p)) := by
        rw [hscale]
    _ ≤ (4 / (Real.pi * α ^ 2)) * ((volume.real U / T₀) ^ (1 - 1 / p) * (α * (M_mom / T₀)) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg (div_nonneg MeasureTheory.measureReal_nonneg hT₀_pos.le) _))
          (by positivity)
    _ = (4 / (Real.pi * α ^ 2)) * (volume.real U / T₀) ^ (1 - 1 / p) * (α * (M_mom / T₀)) ^ (1 / p) := by ring

/-! ## 2. Top-Sliver Decay & Cauchy–Schwarz Bound -/

lemma top_sliver_decay_tendsto_zero (A : ℝ) :
    Tendsto (fun T : ℝ => 32 * 121 * (L_3 T) ^ 2 *
      Real.exp ((A + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T))
      atTop (𝓝 0) := by
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  -- Bound (A + 1) x^{3/5} (log x)^8 ≤ (1/4) x for large x = L_3 T
  have hlog8 : ∀ᶠ x : ℝ in atTop, (max 1 (A + 1)) * (Real.log x) ^ 8 ≤ (1 / 4 : ℝ) * x ^ (2 / 5 : ℝ) := by
    have hpow := Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero
    have hsim : (fun y : ℝ => (Real.log y) ^ 8 / y) = fun y : ℝ => (Real.log y) ^ 8 / (1 * y + 0) := by
      ext y; ring
    rw [← hsim] at hpow
    have hsub := hpow.comp (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 5 by norm_num))
    have hconst : Tendsto (fun x : ℝ => ((2 / 5 : ℝ) ^ 8)⁻¹ * ((Real.log (x ^ (2 / 5 : ℝ))) ^ 8 / (x ^ (2 / 5 : ℝ))))
        atTop (𝓝 (((2 / 5 : ℝ) ^ 8)⁻¹ * 0)) := tendsto_const_nhds.mul hsub
    rw [mul_zero] at hconst
    have ht : Tendsto (fun x : ℝ => (Real.log x) ^ 8 / x ^ (2 / 5 : ℝ)) atTop (𝓝 0) := by
      refine hconst.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.log_rpow hx, mul_pow]; field_simp
    have hc : 0 < (1 / 4 : ℝ) / max 1 (A + 1) := div_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    filter_upwards [(tendsto_order.mp ht).2 _ hc, Filter.eventually_gt_atTop (0 : ℝ)] with x hlt hx
    have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hx (2 / 5))).mp hlt
    have h2 := mul_le_mul_of_nonneg_left h1.le (le_trans zero_le_one (le_max_left 1 (A + 1)))
    have hne : max 1 (A + 1) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left 1 (A + 1))).ne'
    calc max 1 (A + 1) * (Real.log x) ^ 8
        ≤ max 1 (A + 1) * ((1 / 4 : ℝ) / max 1 (A + 1) * x ^ (2 / 5 : ℝ)) := h2
      _ = (1 / 4 : ℝ) * x ^ (2 / 5 : ℝ) := by field_simp [hne]
  have hmain_x : Tendsto (fun x : ℝ => 32 * 121 * x ^ 2 * Real.exp (-(1 / 4 : ℝ) * x)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h1 := h0.comp (Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 4 by norm_num) tendsto_id)
    have h2 := h1.const_mul (32 * 121 * 16 : ℝ)
    rw [mul_zero] at h2
    refine h2.congr' (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, id_eq]
    have : -(1 / 4 * x) = -(1 / 4 : ℝ) * x := by ring
    rw [this]; ring
  refine squeeze_zero' ?_ ?_ (hmain_x.comp hL3_top)
  · exact Filter.Eventually.of_forall fun T => by positivity
  · filter_upwards [hL3_top.eventually hlog8, hL3_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with T hT hx1
    have hx_pos : 0 < L_3 T := by linarith
    have hexp_le : (A + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T ≤ -(1 / 4 : ℝ) * L_3 T := by
      have h1 : (A + 1) * (L_4 T) ^ 8 ≤ max 1 (A + 1) * (L_4 T) ^ 8 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (Real.log_nonneg hx1) 8)
      have h2 := mul_le_mul_of_nonneg_right (h1.trans hT) (Real.rpow_nonneg hx_pos.le (3 / 5))
      have hprod : (L_3 T) ^ (2 / 5 : ℝ) * (L_3 T) ^ (3 / 5 : ℝ) = L_3 T := by
        rw [← Real.rpow_add hx_pos]; norm_num
      linarith [h2, hprod, show (A + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 =
        (A + 1) * (L_4 T) ^ 8 * (L_3 T) ^ (3 / 5 : ℝ) by ring,
        show (1 / 4 : ℝ) * (L_3 T) ^ (2 / 5 : ℝ) * (L_3 T) ^ (3 / 5 : ℝ) = (1 / 4 : ℝ) * L_3 T by
          rw [mul_assoc, hprod]]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)

lemma omniLaplaceTop_sq_le_cs (hRH : RiemannHypothesis) {T₀ t : ℝ}
    (hT₀ : 10 ≤ T₀) (_h2p : 0 < L2Prime T₀) (hL2p_le : L2Prime T₀ ≤ L_2 T₀) (ht : T₀ ≤ t) :
    (omniLaplaceTop T₀ t) ^ 2 ≤
      (11 * L_3 T₀) * ∫ s in L2Prime T₀..L_2 T₀,
        Real.exp (-2 * s) * ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
  have hcont : ContinuousOn (fun s : ℝ => Real.exp (zetaField s t - s)) (Set.Icc (L2Prime T₀) (L_2 T₀)) := by
    have hmap : Continuous (fun s : ℝ => (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
    have hne1 : ∀ s ∈ Set.Icc (L2Prime T₀) (L_2 T₀),
        (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun s _ heq => by
      have him := congr_arg Complex.im heq
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
        Complex.one_im, mul_zero, mul_one, zero_add] at him
      linarith
    have hζ_cont : ContinuousOn (fun s : ℝ =>
        ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) (Set.Icc (L2Prime T₀) (L_2 T₀)) :=
      ContinuousOn.norm (fun s hs =>
        ((differentiableAt_riemannZeta (hne1 s hs)).continuousAt.comp
          (g := riemannZeta) (f := fun v : ℝ => (((1 / 2 + Real.exp (-v) : ℝ) : ℂ) + (t : ℂ) * Complex.I))
          hmap.continuousAt).continuousWithinAt)
    have hζ_ne : ∀ s ∈ Set.Icc (L2Prime T₀) (L_2 T₀),
        ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≠ 0 := fun s _ =>
      norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH (Real.exp_pos _) (by linarith))
    have heq : Set.EqOn (fun s : ℝ => Real.exp (zetaField s t - s))
        (fun s : ℝ => Real.exp (-s) * ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)
        (Set.Icc (L2Prime T₀) (L_2 T₀)) := fun s hs => by
      dsimp only; unfold zetaField MicroWindow.SeamC.W_delta
      rw [Real.exp_sub, Real.exp_log (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (hζ_ne s hs).symm)),
        div_eq_mul_inv, ← Real.exp_neg, mul_comm]
    exact ((Real.continuous_exp.comp continuous_neg).continuousOn.mul (hζ_cont.inv₀ hζ_ne)).congr heq
  -- Direct Cauchy–Schwarz: 0 ≤ ∫ (c * 1 - g(s))^2 ds
  set g : ℝ → ℝ := fun s => Real.exp (zetaField s t - s)
  have hg_int : IntervalIntegrable g volume (L2Prime T₀) (L_2 T₀) :=
    hcont.intervalIntegrable_of_Icc hL2p_le
  have hg2_int : IntervalIntegrable (fun s => (g s) ^ 2) volume (L2Prime T₀) (L_2 T₀) :=
    (hcont.pow 2).intervalIntegrable_of_Icc hL2p_le
  have h1_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (L2Prime T₀) (L_2 T₀) :=
    intervalIntegrable_const
  set W : ℝ := L_2 T₀ - L2Prime T₀
  have hW_eq : W = 11 * L_3 T₀ := by dsimp only [W]; unfold L2Prime; ring
  rcases eq_or_lt_of_le (sub_nonneg.mpr hL2p_le) with hW0 | hW_pos
  · have heq_end : L2Prime T₀ = L_2 T₀ := by linarith
    unfold omniLaplaceTop omniLaplaceSeg; simp [heq_end]
  set I1 : ℝ := ∫ s in L2Prime T₀..L_2 T₀, g s
  set I2 : ℝ := ∫ s in L2Prime T₀..L_2 T₀, (g s) ^ 2
  set c : ℝ := I1 / W
  have hquad : 0 ≤ ∫ s in L2Prime T₀..L_2 T₀, (c - g s) ^ 2 :=
    intervalIntegral.integral_nonneg hL2p_le fun _ _ => sq_nonneg _
  have hexp : ∫ s in L2Prime T₀..L_2 T₀, (c - g s) ^ 2 = c ^ 2 * W - 2 * c * I1 + I2 := by
    have hrew : (fun s => (c - g s) ^ 2) = fun s => (c ^ 2 * (1 : ℝ) - (2 * c) * g s) + (g s) ^ 2 := by
      ext s; ring
    rw [hrew, intervalIntegral.integral_add ((h1_int.const_mul _).sub (hg_int.const_mul _)) hg2_int,
      intervalIntegral.integral_sub (h1_int.const_mul _) (hg_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hexp] at hquad
  have hsimpl : c ^ 2 * W - 2 * c * I1 + I2 = I2 - I1 ^ 2 / W := by
    dsimp only [c]; field_simp [hW_pos.ne']; ring
  rw [hsimpl] at hquad
  have hcs : I1 ^ 2 ≤ W * I2 := by
    have h1 := (div_le_iff₀ hW_pos).mp (show I1 ^ 2 / W ≤ I2 by linarith)
    linarith
  have hI2_eq : I2 = ∫ s in L2Prime T₀..L_2 T₀,
      Real.exp (-2 * s) * ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [g]; unfold zetaField MicroWindow.SeamC.W_delta
    have hζ_pos : 0 < ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH (Real.exp_pos _) (by linarith))
    rw [Real.exp_sub, Real.exp_log (inv_pos.mpr hζ_pos), div_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * s = 2 * s by push_cast; ring,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hζ_pos.le, Real.rpow_natCast,
      div_eq_mul_inv, show (Real.exp (2 * s))⁻¹ = Real.exp (-((2 : ℕ) : ℝ) * s) by
        rw [← Real.exp_neg]; congr 1; push_cast; ring,
      inv_pow, mul_comm]
  rw [hW_eq, hI2_eq] at hcs
  exact hcs

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `top_sliver_decay_tendsto_zero 1` converges to `0`. -/
example : Tendsto (fun T : ℝ => 32 * 121 * (L_3 T) ^ 2 *
    Real.exp ((1 + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T)) atTop (𝓝 0) :=
  top_sliver_decay_tendsto_zero 1

end BallotBessel.TopSliver
