/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.CZCover.RoofIBPBound
import MultiscaleBulk.Bulk.CCMShortInterval
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (`785` Thm. 1A, Part 2B) — Horizontal Wall Shift & `CCM` Cap (`LP8 = 1`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. **`wall_disk_overlap_le_three` & `horizontal_wall_shift_bound`:** Shifts horizontal walls from
   any `α ∈ (0, 2π / L_T]` to `2π / L_T` at cost `exp(2 M₀ log(3(M₀ + 1)) + π M₀ + C_w) = exp(O(M₀ log M₀))`
   under `RiemannHypothesis`, with `(π / L_T)`-disk overlap `≤ 2 ≤ 3`.
2. **`ccm_merged_clump_cap` (`LP8 = 1`):** Directly from `B25MultiscaleBulk.rh_ccm_short_interval_upper`,
   caps every merged clump with `ρ_J ≥ M₀ / 6 ≥ 2` at physical width `≤ 1`,
   `m_J ≤ (ρ_J / (ρ_J - 1)) C_CCM (L_T / L_2) ≤ 2 C_CCM (L_T / L_2)`, and
   `α_J = (2π / L_T)(m_J / M₀) ≤ 4π C_CCM / (M₀ L_2) ≪ c_L`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open MultiscaleBulk.Bulk
open HardGapBarrier1.HadamardBFH

namespace BallotBessel.CZCover

noncomputable section

/-! ## 1. Horizontal-Wall Shift to `2π / L_T` & `(π / L_T)`-Disk Overlap `≤ 3` -/

/-- **Wall `(π / L_T)`-Disk Overlap `≤ 3` (`785` Thm. 1A):**
For any finite sorted list of disjoint merged boxes of unfolded width `≥ 1`, every point `y : ℝ`
lies within `π / L_T(T)` of at most `2` (hence `≤ 3`) box endpoints. -/
theorem wall_disk_overlap_le_three {T : ℝ} (hT : 2 * Real.pi < T) (boxes : List (ℝ × ℝ))
    (hW : ∀ I ∈ boxes, 1 ≤ unfoldedWidth T I.1 I.2)
    (hpair : boxes.Pairwise (fun a b => a.2 < b.1)) (y : ℝ) :
    boxes.countP (fun I => decide (|y - I.1| ≤ Real.pi / L_T T)) +
      boxes.countP (fun I => decide (|y - I.2| ≤ Real.pi / L_T T)) ≤ 3 := by
  have hα₀ : 0 < alpha0 T := alpha0_pos hT
  have hLT : 0 < L_T T := L_T_pos hT
  have hhalf : 2 * (Real.pi / L_T T) = alpha0 T := by unfold alpha0; ring
  have hcount_le1 : ∀ (f : ℝ × ℝ → ℝ),
      boxes.Pairwise (fun a b => alpha0 T < f b - f a) →
      boxes.countP (fun I => decide (|y - f I| ≤ Real.pi / L_T T)) ≤ 1 := by
    intro f hpf
    induction boxes with
    | nil => simp
    | cons a t ih =>
      have hhead := (List.pairwise_cons.mp hpf).1
      have htail := (List.pairwise_cons.mp hpf).2
      simp only [List.countP_cons]
      by_cases ha : |y - f a| ≤ Real.pi / L_T T
      · simp only [decide_eq_true ha, ↓reduceIte]
        have hzero : t.countP (fun I => decide (|y - f I| ≤ Real.pi / L_T T)) = 0 := by
          rw [List.countP_eq_zero]
          intro b hb; simp only [decide_eq_true_eq, not_le]
          have hgap := hhead b hb
          have ha' := abs_le.mp ha
          by_contra hle; push Not at hle
          have hb' := abs_le.mp hle
          linarith
        omega
      · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih (fun I hI => hW I (List.mem_cons_of_mem _ hI)) (List.pairwise_cons.mp hpair).2 htail
  have h1 : boxes.countP (fun I => decide (|y - I.1| ≤ Real.pi / L_T T)) ≤ 1 := by
    refine hcount_le1 Prod.fst (List.Pairwise.imp_of_mem ?_ hpair)
    intro a b ha _ hab
    have hWa : alpha0 T ≤ a.2 - a.1 := (one_le_div hα₀).mp (hW a ha)
    linarith
  have h2 : boxes.countP (fun I => decide (|y - I.2| ≤ Real.pi / L_T T)) ≤ 1 := by
    refine hcount_le1 Prod.snd (List.Pairwise.imp_of_mem ?_ hpair)
    intro a b _ hb hab
    have hWb : alpha0 T ≤ b.2 - b.1 := (one_le_div hα₀).mp (hW b hb)
    linarith
  omega

/-- Helper: IBP bound on the annulus zeros `(u - (2T+1), u + (2T+1)] \ (u - α₀, u + α₀]`. -/
private lemma annulus_wall_ibp_bound {T M₀ u α : ℝ} (hT : 1000 ≤ T) (hM₀ : 1 ≤ M₀)
    (hα₀_pos : 0 < alpha0 T) (hα₀_le : alpha0 T ≤ 3 / 2)
    (hbd : ∀ r : ℝ, alpha0 T ≤ r → r ≤ 2 * T + 1 →
      (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T)) :
    let S_all : Finset ℂ := (Zeta23.zerosIn_finite (u - (2 * T + 1)) (u + (2 * T + 1))).toFinset
    let S_near : Finset ℂ := (Zeta23.zerosIn_finite (u - alpha0 T) (u + alpha0 T)).toFinset
    ∑ ρ ∈ S_all \ S_near, (Zeta23.zeroMult ρ : ℝ) *
      ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2))) ≤
    Real.pi * M₀ := by
  intro S_all S_near
  set S_ann : Finset ℂ := S_all \ S_near
  set R_a : ℝ := (2 * T + 1) / alpha0 T
  have hRa1 : 1 ≤ R_a := (one_le_div hα₀_pos).mpr (by linarith)
  have hpt_ann : ∀ ρ ∈ S_ann,
      (1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2)) ≤
        (1 / 2 : ℝ) * (1 / R_a ^ 2) +
          ∫ v in Set.Ioc 1 R_a, (if |ρ.im - u| / alpha0 T ≤ v then (1 : ℝ) else 0) * (1 / v ^ 3) := by
    intro ρ hρ
    have hmAll := (Zeta23.zerosIn_finite _ _).mem_toFinset.mp (Finset.mem_sdiff.mp hρ).1
    have hnotNear := (Finset.mem_sdiff.mp hρ).2
    set v₀ : ℝ := |ρ.im - u| / alpha0 T
    have hv₀_ge1 : 1 ≤ v₀ := by
      dsimp only [v₀]; rw [one_le_div hα₀_pos]
      by_contra hlt; push Not at hlt
      have habs := abs_lt.mp hlt
      exact hnotNear ((Zeta23.zerosIn_finite _ _).mem_toFinset.mpr
        ⟨hmAll.1, by linarith [habs.1], by linarith [habs.2]⟩)
    have hv₀_leR : v₀ ≤ R_a := by
      dsimp only [v₀, R_a]; exact div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hmAll.2.1], by linarith [hmAll.2.2]⟩) hα₀_pos.le
    have hlog_le : (1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2)) ≤
        (1 / 2 : ℝ) * (1 / v₀ ^ 2) := by
      have hd_pos : 0 < (u - ρ.im) ^ 2 := by
        have hpos_abs : 0 < |ρ.im - u| := lt_of_lt_of_le hα₀_pos ((one_le_div hα₀_pos).mp hv₀_ge1)
        rw [show (u - ρ.im) ^ 2 = |ρ.im - u| ^ 2 by rw [sq_abs]; ring]
        exact sq_pos_of_pos hpos_abs
      have h1 : ((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2) ≤ 1 + 1 / v₀ ^ 2 := by
        have hdiv1 : ((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2) ≤
            ((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (u - ρ.im) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hd_pos (by nlinarith)
        have hveq : 1 / v₀ ^ 2 = (alpha0 T) ^ 2 / (u - ρ.im) ^ 2 := by
          dsimp only [v₀]; rw [div_pow, sq_abs, one_div_div]; congr 1; ring
        have hsplit : ((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (u - ρ.im) ^ 2 =
            1 + (alpha0 T) ^ 2 / (u - ρ.im) ^ 2 := by
          rw [add_div, div_self hd_pos.ne']; ring
        rw [hveq]; linarith
      have h2 := Real.log_le_log (by positivity) h1
      have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / v₀ ^ 2 by positivity)
      linarith
    have hftc : (1 / 2 : ℝ) * (1 / v₀ ^ 2) - (1 / 2 : ℝ) * (1 / R_a ^ 2) =
        ∫ v in v₀..R_a, 1 / v ^ 3 := by
      have hd : ∀ v ∈ Set.uIcc v₀ R_a,
          HasDerivAt (fun x : ℝ => -(1 / (2 * x ^ 2))) (1 / v ^ 3) v := fun v hv => by
        rw [Set.uIcc_of_le hv₀_leR] at hv
        have hv0 : v ≠ 0 := by linarith [hv.1]
        have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * v) v := by
          convert (hasDerivAt_pow 2 v).const_mul 2 using 1; ring
        have h2 := (h1.inv (by positivity : 2 * v ^ 2 ≠ 0)).neg
        convert h2 using 1
        · ext x; simp [one_div]
        · field_simp [hv0]; ring
      have hc : ContinuousOn (fun v : ℝ => 1 / v ^ 3) (Set.uIcc v₀ R_a) := by
        rw [Set.uIcc_of_le hv₀_leR]; intro v hv
        exact (continuousAt_const.div (continuousAt_id.pow 3)
          (pow_ne_zero 3 (show id v ≠ 0 by simp; linarith [hv.1]))).continuousWithinAt
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
      linarith [show -(1 / (2 * R_a ^ 2)) - -(1 / (2 * v₀ ^ 2)) =
        (1 / 2 : ℝ) * (1 / v₀ ^ 2) - (1 / 2 : ℝ) * (1 / R_a ^ 2) by ring_nf]
    rw [intervalIntegral.integral_of_le hv₀_leR] at hftc
    have hind : ∫ v in Set.Ioc 1 R_a, (if v₀ ≤ v then (1 : ℝ) else 0) * (1 / v ^ 3) =
        ∫ v in Set.Ioc v₀ R_a, 1 / v ^ 3 := by
      have hsub : Set.Ioc v₀ R_a ⊆ Set.Ioc 1 R_a := fun x hx => ⟨lt_of_le_of_lt hv₀_ge1 hx.1, hx.2⟩
      rw [← Set.inter_eq_right.mpr hsub, ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ x ∂volume, x ≠ v₀ := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx hmem
      by_cases hle : v₀ ≤ x
      · simp only [hle, ite_true, one_mul]
        rw [Set.indicator_of_mem (show x ∈ Set.Ioc v₀ R_a from ⟨lt_of_le_of_ne hle hx.symm, hmem.2⟩)]
      · simp only [hle, ite_false, zero_mul]
        rw [Set.indicator_of_notMem (fun hm' => hle (Set.mem_Ioc.mp hm').1.le)]
    linarith
  have hbase_int : IntegrableOn (fun v : ℝ => 1 / v ^ 3) (Set.Ioc 1 R_a) := by
    have hc : ContinuousOn (fun v : ℝ => 1 / v ^ 3) (Set.Icc 1 R_a) := fun v hv =>
      (continuousAt_const.div (continuousAt_id.pow 3)
        (pow_ne_zero 3 (show id v ≠ 0 by simp; linarith [hv.1]))).continuousWithinAt
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_t : ∀ ρ ∈ S_ann, IntegrableOn
      (fun v : ℝ => (Zeta23.zeroMult ρ : ℝ) * ((if |ρ.im - u| / alpha0 T ≤ v then (1 : ℝ) else 0) * (1 / v ^ 3)))
      (Set.Ioc 1 R_a) := fun ρ _ => by
    have hmeas : Measurable (fun v : ℝ => if |ρ.im - u| / alpha0 T ≤ v then (1 : ℝ) else (0 : ℝ)) :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    refine (hbase_int.const_mul (Zeta23.zeroMult ρ : ℝ)).mono'
      ((measurable_const.mul (hmeas.mul (measurable_const.div (measurable_id.pow_const 3)))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => ?_)
    have hv0 : 0 < v := by linarith [hv.1]
    split_ifs
    · rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · simp only [zero_mul, mul_zero, norm_zero]; positivity
  have hsum_ann : ∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2))) ≤
      (Zeta23.Ncount (u - (2 * T + 1)) (u + (2 * T + 1)) : ℝ) * ((1 / 2 : ℝ) * (1 / R_a ^ 2)) +
      ∫ v in Set.Ioc 1 R_a,
        (∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / alpha0 T ≤ v then (1 : ℝ) else 0)) * (1 / v ^ 3) := by
    calc ∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2)))
        ≤ ∑ ρ ∈ S_ann, ((Zeta23.zeroMult ρ : ℝ) * ((1 / 2 : ℝ) * (1 / R_a ^ 2)) +
            ∫ v in Set.Ioc 1 R_a, (Zeta23.zeroMult ρ : ℝ) *
              ((if |ρ.im - u| / alpha0 T ≤ v then (1 : ℝ) else 0) * (1 / v ^ 3))) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have h := mul_le_mul_of_nonneg_left (hpt_ann ρ hρ) (Nat.cast_nonneg (Zeta23.zeroMult ρ))
          rw [mul_add, ← MeasureTheory.integral_const_mul] at h; exact h
      _ = (∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ)) * ((1 / 2 : ℝ) * (1 / R_a ^ 2)) +
          ∫ v in Set.Ioc 1 R_a,
            (∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / alpha0 T ≤ v then (1 : ℝ) else 0)) * (1 / v ^ 3) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← MeasureTheory.integral_finsetSum S_ann hint_t]
          congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
          have hnc_eq : (Zeta23.Ncount (u - (2 * T + 1)) (u + (2 * T + 1)) : ℝ) =
              ∑ ρ ∈ S_all, (Zeta23.zeroMult ρ : ℝ) := by
            rw [← Nat.cast_sum]; congr 1; unfold Zeta23.Ncount
            rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _)]
          rw [hnc_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Nat.cast_nonneg _
  let badV : Set ℝ := (S_ann.image (fun ρ => (u - ρ.im) / alpha0 T) : Set ℝ)
  have hbadV_ae : ∀ᵐ v ∂volume.restrict (Set.Ioc 1 R_a), v ∈ Set.Ioc 1 R_a ∧ v ∉ badV := by
    have h1 : ∀ᵐ v ∂volume, v ∉ badV := by
      rw [ae_iff]; simp only [not_not]; exact (Finset.finite_toSet _).measure_zero volume
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h1] with v hv1 hv2
    exact ⟨hv1, hv2⟩
  have hint_lhs : IntegrableOn
      (fun v => (∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / alpha0 T ≤ v then (1 : ℝ) else 0)) * (1 / v ^ 3))
      (Set.Ioc 1 R_a) := by
    refine (MeasureTheory.integrable_finsetSum S_ann hint_t).congr (ae_of_all _ fun v => ?_)
    dsimp only; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hint_rhs : IntegrableOn (fun v => (2 * M₀) * (1 / v ^ 2)) (Set.Ioc 1 R_a) := by
    have hc : ContinuousOn (fun v : ℝ => (2 * M₀) * (1 / v ^ 2)) (Set.Icc 1 R_a) := fun v hv =>
      (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (show id v ≠ 0 by simp; linarith [hv.1])))).continuousWithinAt
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_mono : ∫ v in Set.Ioc 1 R_a,
      (∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / alpha0 T ≤ v then (1 : ℝ) else 0)) * (1 / v ^ 3) ≤
      ∫ v in Set.Ioc 1 R_a, (2 * M₀) * (1 / v ^ 2) := by
    refine MeasureTheory.setIntegral_mono_ae_restrict hint_lhs hint_rhs ?_
    filter_upwards [hbadV_ae] with v ⟨hv, hnotbad⟩
    have hv0 : 0 < v := by linarith [hv.1]
    have hcnt_v : ∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / alpha0 T ≤ v then (1 : ℝ) else 0) ≤
        2 * M₀ * v := by
      have hite : ∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / alpha0 T ≤ v then (1 : ℝ) else 0) =
          ∑ ρ ∈ S_ann.filter (fun ρ => |ρ.im - u| / alpha0 T ≤ v), (Zeta23.zeroMult ρ : ℝ) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hite]
      have hnc : (Zeta23.Ncount (u - v * alpha0 T) (u + v * alpha0 T) : ℝ) ≤ 2 * M₀ * v := by
        have h1 := hbd (v * alpha0 T) (by nlinarith [hv.1])
          (by have := (le_div_iff₀ hα₀_pos).mp hv.2; linarith)
        rwa [mul_div_cancel_right₀ _ hα₀_pos.ne'] at h1
      refine le_trans ?_ hnc
      have hnc_eq : (Zeta23.Ncount (u - v * alpha0 T) (u + v * alpha0 T) : ℝ) =
          ∑ ρ ∈ (Zeta23.zerosIn_finite (u - v * alpha0 T) (u + v * alpha0 T)).toFinset, (Zeta23.zeroMult ρ : ℝ) := by
        rw [← Nat.cast_sum]; congr 1; unfold Zeta23.Ncount
        rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _)]
      rw [hnc_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
      obtain ⟨hρA, hle⟩ := Finset.mem_filter.mp hρ
      have hnt := ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp (Finset.mem_sdiff.mp hρA).1).1
      have habs := abs_le.mp ((div_le_iff₀ hα₀_pos).mp hle)
      have hne_lo : ρ.im ≠ u - v * alpha0 T := fun heq => hnotbad (by
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨ρ, hρA, by rw [heq]; field_simp [hα₀_pos.ne']; ring⟩)
      exact (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr
        ⟨hnt, lt_of_le_of_ne (by linarith [habs.1]) hne_lo.symm, by linarith [habs.2]⟩
    calc (∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / alpha0 T ≤ v then (1 : ℝ) else 0)) * (1 / v ^ 3)
        ≤ (2 * M₀ * v) * (1 / v ^ 3) := mul_le_mul_of_nonneg_right hcnt_v (by positivity)
      _ = (2 * M₀) * (1 / v ^ 2) := by field_simp [hv0.ne']
  have heval_v2 : ∫ v in Set.Ioc 1 R_a, (2 * M₀) * (1 / v ^ 2) = 2 * M₀ * (1 - 1 / R_a) := by
    rw [← intervalIntegral.integral_of_le hRa1, intervalIntegral.integral_const_mul]
    congr 1
    have hd : ∀ v ∈ Set.uIcc 1 R_a, HasDerivAt (fun x : ℝ => -(1 / x)) (1 / v ^ 2) v := fun v hv => by
      rw [Set.uIcc_of_le hRa1] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      convert (hasDerivAt_inv hv0).neg using 1
      · ext x; simp [one_div]
      · simp [one_div]
    have hc : ContinuousOn (fun v : ℝ => 1 / v ^ 2) (Set.uIcc 1 R_a) := by
      rw [Set.uIcc_of_le hRa1]; intro v hv
      exact (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (show id v ≠ 0 by simp; linarith [hv.1]))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; ring
  have htop_bd : (Zeta23.Ncount (u - (2 * T + 1)) (u + (2 * T + 1)) : ℝ) * ((1 / 2 : ℝ) * (1 / R_a ^ 2)) ≤
      M₀ / R_a := by
    have h1 := hbd (2 * T + 1) (by linarith) le_rfl
    have h2 : (2 * M₀ * R_a) * ((1 / 2 : ℝ) * (1 / R_a ^ 2)) = M₀ / R_a := by
      field_simp [(by linarith : R_a ≠ 0)]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 / R_a ^ 2))
    linarith
  have hpi3 : (2 : ℝ) * M₀ ≤ Real.pi * M₀ := by nlinarith [Real.pi_gt_three]
  have hRa_pos : 0 < R_a := by linarith
  have hfin : M₀ / R_a + 2 * M₀ * (1 - 1 / R_a) ≤ 2 * M₀ := by
    have : M₀ / R_a + 2 * M₀ * (1 - 1 / R_a) = 2 * M₀ - M₀ / R_a := by ring
    linarith [div_nonneg (by linarith : 0 ≤ M₀) hRa_pos.le]
  linarith

/-- **Horizontal-Wall Shift to `2π / L_T` at Cost `exp(O(M₀ log M₀))` (`785` Thm. 1A):**
Under `RiemannHypothesis`, there exists an absolute constant `C_w > 0` such that for all `T ≥ 1000`,
`M₀ ≥ 1`, `u ∈ [T, 2T]` satisfying wall separation `dist(u, Z) ≥ π / ((M₀ + 1) L_T)` on
`(u - α₀, u + α₀]` and boundary density `N(u - r, u + r) ≤ 2 M₀ (r / α₀)` for `α₀ ≤ r ≤ 2T + 1`,
every `α ∈ (0, alpha0 T]` satisfies:
`log (‖ζ(1/2 + α₀ + i u)‖ / ‖ζ(1/2 + α + i u)‖) ≤ 2 M₀ log(3(M₀ + 1)) + π M₀ + C_w`. -/
theorem horizontal_wall_shift_bound :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ {T M₀ u α : ℝ}, RiemannHypothesis → 1000 ≤ T → 1 ≤ M₀ →
        T ≤ u → u ≤ 2 * T → 0 < α → α ≤ alpha0 T →
        (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T) (u + alpha0 T)).toFinset,
          Real.pi / ((M₀ + 1) * L_T T) ≤ |u - ρ.im|) →
        (∀ r : ℝ, alpha0 T ≤ r → r ≤ 2 * T + 1 →
          (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T)) →
        Real.log (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) ≤
          2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w := by
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  refine ⟨6 * C_far + 1, by positivity, fun {T M₀ u α} hRH hT hM₀ hu1 hu2 hα0 hαle hsep hbd => ?_⟩
  rcases eq_or_lt_of_le hαle with rfl | hαlt
  · have hζne : riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_re_gt_half_RH hRH hα0 (by linarith)
    rw [div_self (norm_ne_zero_iff.mpr hζne), Real.log_one]
    have hlog3 : 0 ≤ Real.log (3 * (M₀ + 1)) := Real.log_nonneg (by linarith)
    positivity
  · have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
    have hα₀_pos : 0 < alpha0 T := alpha0_pos hT_pi
    have hα₀_le : alpha0 T ≤ 3 / 2 := alpha0_le_three_halves hT
    have hLT : 0 < L_T T := L_T_pos hT_pi
    set δ : ℝ := alpha0 T - α
    have hδ : 0 < δ := sub_pos.mpr hαlt
    have hζne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_re_gt_half_RH hRH hα0 (by linarith)
    obtain ⟨hsumm, hst⟩ := hadamard_zeta_ratio_stirling hRH (t := u) (α := α) (δ := δ)
      (by linarith) hα0.le hδ (by dsimp only [δ]; linarith) hζne
    have hαδ : α + δ = alpha0 T := by dsimp only [δ]; ring
    rw [hαδ] at hsumm hst
    have hcast : ((1 / 2 + α + δ : ℝ) : ℂ) = ((1 / 2 + alpha0 T : ℝ) : ℂ) := by congr 1; linarith
    have hst_hi := (abs_le.mp hst).2
    rw [hcast] at hst_hi
    have hstir_nn : 0 ≤ (δ / 2) * Real.log (u / (2 * Real.pi)) :=
      mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith)))
    have herr_le : 13 * δ / u ^ 2 ≤ 1 := by
      have husq : (1000 : ℝ) ≤ u ^ 2 := by nlinarith
      rw [div_le_one (by positivity)]; nlinarith
    let f_z : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - (ρ : ℂ).im) ^ 2) / (α ^ 2 + (u - (ρ : ℂ).im) ^ 2)))
    let g_far : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      if (ρ : ℂ).im ∈ Set.Icc (T / 2) (3 * T) then 0 else f_z ρ
    let g_in : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      if (ρ : ℂ).im ∈ Set.Icc (T / 2) (3 * T) then f_z ρ else 0
    obtain ⟨hs_far_raw, hfar_bd⟩ := hfar (T₀ := T) (t := u) (α := α) (δ := δ)
      (by linarith [Real.pi_lt_four]) hu1 hu2 hα0.le hδ
    rw [hαδ] at hs_far_raw hfar_bd
    have hfar_le : ∑' ρ, g_far ρ ≤ 6 * C_far := by
      have hlogT : Real.log T / T ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < T)]
      have hprod : δ * (2 * α + δ) ≤ 6 := by nlinarith
      have h1 : C_far * (δ * (2 * α + δ)) * (Real.log T / T) ≤ C_far * (δ * (2 * α + δ)) :=
        mul_le_of_le_one_right (by positivity) hlogT
      exact hfar_bd.trans (h1.trans (by nlinarith))
    let S_all : Finset ℂ := (Zeta23.zerosIn_finite (u - (2 * T + 1)) (u + (2 * T + 1))).toFinset
    let S_near : Finset ℂ := (Zeta23.zerosIn_finite (u - alpha0 T) (u + alpha0 T)).toFinset
    let S_ann : Finset ℂ := S_all \ S_near
    have hs_in : Summable g_in := by
      let F' : Finset Zeta23.zetaZeroConfig.carrier :=
        S_all.attach.map ⟨fun ρ => ⟨ρ.1, ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp ρ.2).1⟩,
          fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      refine summable_of_ne_finset_zero (s := F') fun ρ hρ => ?_
      dsimp only [g_in]; split_ifs with hm
      · exfalso; apply hρ
        have hmS : (ρ : ℂ) ∈ S_all :=
          (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨ρ.2, by linarith [hm.1, hu2], by linarith [hm.2, hu1]⟩
        exact Finset.mem_map.mpr ⟨⟨(ρ : ℂ), hmS⟩, Finset.mem_attach S_all _, rfl⟩
      · rfl
    have htsum_eq : ∑' ρ, f_z ρ = (∑' ρ, g_in ρ) + ∑' ρ, g_far ρ := by
      rw [← hs_in.tsum_add hs_far_raw]
      refine tsum_congr fun ρ => ?_; dsimp only [g_in, g_far]; split_ifs <;> ring
    have hin_le_fin : ∑' ρ, g_in ρ ≤
        (∑ ρ ∈ S_near, (Zeta23.zeroMult ρ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2)))) +
        (∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2)))) := by
      let F' : Finset Zeta23.zetaZeroConfig.carrier :=
        S_all.attach.map ⟨fun ρ => ⟨ρ.1, ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp ρ.2).1⟩,
          fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      have hzero : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ρ ∉ F' → g_in ρ = 0 := fun ρ hρ => by
        dsimp only [g_in]; split_ifs with hm
        · exfalso; apply hρ
          have hmS : (ρ : ℂ) ∈ S_all :=
            (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨ρ.2, by linarith [hm.1, hu2], by linarith [hm.2, hu1]⟩
          exact Finset.mem_map.mpr ⟨⟨(ρ : ℂ), hmS⟩, Finset.mem_attach S_all _, rfl⟩
        · rfl
      rw [tsum_eq_sum hzero, Finset.sum_map]
      have hsub_near : S_near ⊆ S_all := fun ρ hρ => by
        have hm := (Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ
        exact (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, by linarith [hm.2.1], by linarith [hm.2.2]⟩
      have hpart : (∑ ρ ∈ S_near, (Zeta23.zeroMult ρ : ℝ) *
            ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2)))) +
          (∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) *
            ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2)))) =
          ∑ ρ ∈ S_all, (Zeta23.zeroMult ρ : ℝ) *
            ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2))) := by
        rw [add_comm]; exact Finset.sum_sdiff hsub_near
      rw [hpart]
      calc ∑ x ∈ S_all.attach, g_in ⟨x.1, ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp x.2).1⟩
          ≤ ∑ x ∈ S_all.attach, (Zeta23.zeroMult x.1 : ℝ) *
              ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - x.1.im) ^ 2) / (α ^ 2 + (u - x.1.im) ^ 2))) := by
            refine Finset.sum_le_sum fun x _ => ?_
            dsimp only [g_in, f_z]; split_ifs
            · exact le_rfl
            · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg
                ((one_le_div (by positivity)).mpr (by nlinarith))))
        _ = _ := Finset.sum_attach S_all (fun ρ : ℂ => (Zeta23.zeroMult ρ : ℝ) *
              ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2))))
    have hnear_le : ∑ ρ ∈ S_near, (Zeta23.zeroMult ρ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2))) ≤
        2 * M₀ * Real.log (3 * (M₀ + 1)) := by
      have hterm : ∀ ρ ∈ S_near,
          (1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2)) ≤
            Real.log (3 * (M₀ + 1)) := by
        intro ρ hρ
        have hgap := hsep ρ hρ
        have hgap_eq : Real.pi / ((M₀ + 1) * L_T T) = alpha0 T / (2 * (M₀ + 1)) := by
          unfold alpha0; field_simp [hLT.ne', (by positivity : M₀ + 1 ≠ 0)]
        rw [hgap_eq] at hgap
        have hsq_pos : 0 < (u - ρ.im) ^ 2 := by
          rw [← sq_abs]; exact sq_pos_of_pos (lt_of_lt_of_le (by positivity) hgap)
        have hrat : ((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2) ≤ (3 * (M₀ + 1)) ^ 2 := by
          have h1 : ((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2) ≤
              ((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (u - ρ.im) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hsq_pos (by nlinarith)
          have h2 : (alpha0 T) ^ 2 / (u - ρ.im) ^ 2 ≤ (2 * (M₀ + 1)) ^ 2 := by
            rw [← div_pow]
            have hle' : alpha0 T / |u - ρ.im| ≤ 2 * (M₀ + 1) := by
              rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hgap)]
              have := (div_le_iff₀ (by positivity : 0 < 2 * (M₀ + 1))).mp hgap
              linarith
            have habs2 : (alpha0 T / (u - ρ.im)) ^ 2 = (alpha0 T / |u - ρ.im|) ^ 2 := by
              rw [div_pow, div_pow, sq_abs]
            rw [habs2]; exact pow_le_pow_left₀ (by positivity) hle' 2
          have h3 : ((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (u - ρ.im) ^ 2 =
              (alpha0 T) ^ 2 / (u - ρ.im) ^ 2 + 1 := by rw [add_div, div_self hsq_pos.ne']
          have h4 : (2 * (M₀ + 1)) ^ 2 + 1 ≤ (3 * (M₀ + 1)) ^ 2 := by nlinarith
          linarith
        have hlog := Real.log_le_log (by positivity) hrat
        rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith
      calc ∑ ρ ∈ S_near, (Zeta23.zeroMult ρ : ℝ) *
              ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2)))
          ≤ ∑ ρ ∈ S_near, (Zeta23.zeroMult ρ : ℝ) * Real.log (3 * (M₀ + 1)) :=
            Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hterm ρ hρ) (Nat.cast_nonneg _)
        _ = (Zeta23.Ncount (u - alpha0 T) (u + alpha0 T) : ℝ) * Real.log (3 * (M₀ + 1)) := by
            rw [← Finset.sum_mul, ← Nat.cast_sum]; congr 2
            unfold Zeta23.Ncount; rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _)]
        _ ≤ (2 * M₀) * Real.log (3 * (M₀ + 1)) := by
            have h1 := hbd (alpha0 T) le_rfl (by linarith)
            rw [div_self hα₀_pos.ne', mul_one] at h1
            exact mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by linarith))
    have hann_le : ∑ ρ ∈ S_ann, (Zeta23.zeroMult ρ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((alpha0 T) ^ 2 + (u - ρ.im) ^ 2) / (α ^ 2 + (u - ρ.im) ^ 2))) ≤
        Real.pi * M₀ :=
      annulus_wall_ibp_bound hT hM₀ hα₀_pos hα₀_le hbd
    linarith [hst_hi, hstir_nn, herr_le, htsum_eq, hin_le_fin, hfar_le, hnear_le, hann_le]

/-! ## 2. Pure-Mathlib `CCM` Cap on Merged Clumps (`LP8 = 1`, `m_J ≤ (1 + o(1)) L_T / L_2`) -/

/-- **Pure-Mathlib `CCM` Cap on Merged Clumps (`785` Thm. 1A, `LP8 = 1`):**
Directly from `B25MultiscaleBulk.rh_ccm_short_interval_upper`, there exist `T_ccm ≥ 1000` and
`C_CCM > 0` such that under `RiemannHypothesis`, for all `T ≥ T_ccm`, `M₀ ≥ 12`, and any box
`[u_L, u_R] ⊆ [T, 2T]` of width `W_J = unfoldedWidth T u_L u_R > 0`, zero count
`m_J = (Zeta23.Ncount u_L u_R : ℝ)`, and density `ρ_J = m_J / W_J ≥ M₀ / 6`:
1. Physical width `u_R - u_L ≤ 1` (automatic sub-unit span!);
2. `m_J ≤ (ρ_J / (ρ_J - 1)) * C_CCM * (L_T T / L_2 T) ≤ 2 * C_CCM * (L_T T / L_2 T)`;
3. Roof shift `α_J = (2π / L_T T) * (m_J / M₀) ≤ 4π C_CCM / (M₀ * L_2 T)`. -/
theorem ccm_merged_clump_cap :
    ∃ T_ccm C_CCM : ℝ, 1000 ≤ T_ccm ∧ 0 < C_CCM ∧
      ∀ (_hRH : RiemannHypothesis) {T M₀ u_L u_R : ℝ},
        T_ccm ≤ T → 12 ≤ M₀ → T ≤ u_L → u_L < u_R → u_R ≤ 2 * T →
        let W_J : ℝ := unfoldedWidth T u_L u_R
        let m_J : ℝ := (Zeta23.Ncount u_L u_R : ℝ)
        let ρ_J : ℝ := m_J / W_J
        M₀ / 6 ≤ ρ_J →
        u_R - u_L ≤ 1 ∧
        m_J ≤ (ρ_J / (ρ_J - 1)) * C_CCM * (L_T T / L_2 T) ∧
        m_J ≤ 2 * C_CCM * (L_T T / L_2 T) ∧
        (2 * Real.pi / L_T T) * (m_J / M₀) ≤ 4 * Real.pi * C_CCM / (M₀ * L_2 T) := by
  obtain ⟨T₀, C_CCM, hT₀, hC_CCM, hccm⟩ := rh_ccm_short_interval_upper
  set K₂ : ℝ := max 6 (8 * Real.pi * C_CCM)
  set T_ccm : ℝ := max T₀ (Real.exp (Real.exp K₂))
  refine ⟨T_ccm, C_CCM, le_trans hT₀ (le_max_left _ _), hC_CCM,
    fun hRH {T M₀ u_L u_R} hT hM₀ huL huLR huR => ?_⟩
  intro W_J m_J ρ_J hρ
  have hT₀_le : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT1000 : 1000 ≤ T := le_trans hT₀ hT₀_le
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T T := L_T_pos hT_pi
  have hα₀ : 0 < alpha0 T := alpha0_pos hT_pi
  have hL2_ge : K₂ ≤ L_2 T := by
    unfold L_2
    have h1 : Real.exp (Real.exp K₂) ≤ T := le_trans (le_max_right _ _) hT
    have h2 : Real.exp K₂ ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp K₂)]; exact Real.log_le_log (Real.exp_pos _) h1
    rw [← Real.log_exp K₂]; exact Real.log_le_log (Real.exp_pos _) h2
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hL2_ge)
  have hL2_ccm : 8 * Real.pi * C_CCM ≤ L_2 T := le_trans (le_max_right _ _) hL2_ge
  have hW_pos : 0 < W_J := div_pos (sub_pos.mpr huLR) hα₀
  have hρ_ge2 : 2 ≤ ρ_J := by linarith
  have hm_eq_ρW : m_J = ρ_J * W_J := by dsimp only [ρ_J]; exact (div_mul_cancel₀ m_J hW_pos.ne').symm
  have hlen_le1 : u_R - u_L ≤ 1 := by
    by_contra hgt; push Not at hgt
    set h : ℝ := u_R - u_L
    set n : ℕ := ⌈h⌉₊
    have hn_ge2 : 2 ≤ n := by
      have : (1 : ℝ) < (n : ℝ) := lt_of_lt_of_le hgt (Nat.le_ceil h)
      have : 1 < n := by exact_mod_cast this
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ 2 * h := by
      have h1 : (n : ℝ) < h + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    set step : ℝ := h / (n : ℝ)
    have hstep_pos : 0 < step := div_pos (by linarith) hn_pos
    have hstep_le1 : step ≤ 1 := (div_le_one hn_pos).mpr (Nat.le_ceil h)
    have htile : ∀ k : ℕ, k ≤ n →
        (Zeta23.Ncount u_L (u_L + (k : ℝ) * step) : ℝ) ≤
          ((k : ℝ) * step / (2 * Real.pi)) * L_T T + (k : ℝ) * (C_CCM * (L_T T / L_2 T)) := by
      intro k; induction k with
      | zero =>
        intro _; simp only [Nat.cast_zero, zero_mul, add_zero, zero_div]
        have h0 : Zeta23.Ncount u_L u_L = 0 := by
          unfold Zeta23.Ncount
          rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite u_L u_L)]
          refine Finset.sum_eq_zero fun ρ hρ => ?_
          exfalso; have := (Zeta23.zerosIn_finite u_L u_L).mem_toFinset.mp hρ; linarith [this.2.1, this.2.2]
        rw [h0]; simp
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        set a_k : ℝ := u_L + (k : ℝ) * step
        have hak_lo : T / 2 ≤ a_k := by dsimp only [a_k]; linarith [mul_nonneg (Nat.cast_nonneg k) hstep_pos.le]
        have hak_hi : a_k ≤ 3 * T := by
          have hk_le : (k : ℝ) * step ≤ h := by
            have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
            calc (k : ℝ) * step ≤ (n : ℝ) * (h / (n : ℝ)) := mul_le_mul_of_nonneg_right hkn hstep_pos.le
              _ = h := mul_div_cancel₀ h hn_pos.ne'
          dsimp only [a_k, h] at *; linarith
        have hstep_bd := hccm hRH hT₀_le hak_lo hak_hi hstep_pos.le hstep_le1
        have hadd_nc : Zeta23.Ncount u_L (a_k + step) ≤ Zeta23.Ncount u_L a_k + Zeta23.Ncount a_k (a_k + step) := by
          unfold Zeta23.Ncount
          rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _),
              finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _),
              finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _)]
          have hsub_u : (Zeta23.zerosIn_finite u_L (a_k + step)).toFinset ⊆
              (Zeta23.zerosIn_finite u_L a_k).toFinset ∪ (Zeta23.zerosIn_finite a_k (a_k + step)).toFinset := by
            intro ρ hρ
            have hm := (Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ
            by_cases hle : ρ.im ≤ a_k
            · exact Finset.mem_union_left _ ((Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, hm.2.1, hle⟩)
            · exact Finset.mem_union_right _ ((Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, not_le.mp hle, hm.2.2⟩)
          have hunion := Finset.sum_union_inter
            (s₁ := (Zeta23.zerosIn_finite u_L a_k).toFinset)
            (s₂ := (Zeta23.zerosIn_finite a_k (a_k + step)).toFinset)
            (f := Zeta23.zeroMult)
          have hsub_le := Finset.sum_le_sum_of_subset (f := Zeta23.zeroMult) hsub_u
          omega
        have hadd_r : (Zeta23.Ncount u_L (a_k + step) : ℝ) ≤
            (Zeta23.Ncount u_L a_k : ℝ) + (Zeta23.Ncount a_k (a_k + step) : ℝ) := by exact_mod_cast hadd_nc
        have heq_end : u_L + ((k + 1 : ℕ) : ℝ) * step = a_k + step := by dsimp only [a_k]; push_cast; ring
        rw [heq_end]
        have hmain_eq : ((k + 1 : ℕ) : ℝ) * step / (2 * Real.pi) * L_T T =
            ((k : ℝ) * step / (2 * Real.pi)) * L_T T + (step / (2 * Real.pi)) * L_T T := by push_cast; ring
        have herr_eq : ((k + 1 : ℕ) : ℝ) * (C_CCM * (L_T T / L_2 T)) =
            (k : ℝ) * (C_CCM * (L_T T / L_2 T)) + C_CCM * (L_T T / L_2 T) := by push_cast; ring
        linarith
    have hfull := htile n le_rfl
    have hnstep : (n : ℝ) * step = h := mul_div_cancel₀ h hn_pos.ne'
    have hend : u_L + (n : ℝ) * step = u_R := by rw [hnstep]; dsimp only [h]; ring
    rw [hend, hnstep] at hfull
    have hW_eq : (h / (2 * Real.pi)) * L_T T = W_J := by
      dsimp only [W_J, h]; unfold unfoldedWidth alpha0; field_simp [hLT.ne', Real.pi_pos.ne']
    have h2nd : (n : ℝ) * (C_CCM * (L_T T / L_2 T)) ≤ (1 / 2 : ℝ) * W_J := by
      have h1 : (n : ℝ) * (C_CCM * (L_T T / L_2 T)) ≤ (2 * h) * (C_CCM * (L_T T / L_2 T)) :=
        mul_le_mul_of_nonneg_right hn_le (by positivity)
      have h2 : (2 * h) * (C_CCM * (L_T T / L_2 T)) = (4 * Real.pi * C_CCM / L_2 T) * W_J := by
        rw [← hW_eq]; field_simp [Real.pi_pos.ne', hL2_pos.ne']; ring
      have h3 : 4 * Real.pi * C_CCM / L_2 T ≤ 1 / 2 := (div_le_iff₀ hL2_pos).mpr (by linarith)
      have h4 := mul_le_mul_of_nonneg_right h3 hW_pos.le
      linarith
    have hm_le : m_J ≤ (3 / 2 : ℝ) * W_J := by change (Zeta23.Ncount u_L u_R : ℝ) ≤ _; linarith
    have hm_ge : 2 * W_J ≤ m_J := by rw [hm_eq_ρW]; nlinarith
    linarith
  have hbase := hccm hRH hT₀_le (t := u_L) (h := u_R - u_L) (by linarith) (by linarith) (by linarith) hlen_le1
  have hadd : u_L + (u_R - u_L) = u_R := by ring
  have hW_eq : ((u_R - u_L) / (2 * Real.pi)) * L_T T = W_J := by
    dsimp only [W_J]; unfold unfoldedWidth alpha0; field_simp [hLT.ne', Real.pi_pos.ne']
  rw [hadd, hW_eq] at hbase
  have h1m : m_J * (1 - 1 / ρ_J) ≤ C_CCM * (L_T T / L_2 T) := by
    have hrew : m_J * (1 - 1 / ρ_J) = m_J - W_J := by
      rw [hm_eq_ρW]; field_simp [(by linarith : ρ_J ≠ 0)]
    linarith
  have hm_exact : m_J ≤ (ρ_J / (ρ_J - 1)) * C_CCM * (L_T T / L_2 T) := by
    have hpos1 : 0 < 1 - 1 / ρ_J := by
      have : 1 / ρ_J ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hρ_ge2
      linarith
    have hdiv := (le_div_iff₀ hpos1).mpr h1m
    have hrew : C_CCM * (L_T T / L_2 T) / (1 - 1 / ρ_J) = (ρ_J / (ρ_J - 1)) * C_CCM * (L_T T / L_2 T) := by
      field_simp [(by linarith : ρ_J ≠ 0), (by linarith : ρ_J - 1 ≠ 0)]
    linarith
  have hrat2 : ρ_J / (ρ_J - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hm_2 : m_J ≤ 2 * C_CCM * (L_T T / L_2 T) :=
    hm_exact.trans (by
      have hnn : 0 ≤ C_CCM * (L_T T / L_2 T) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hrat2 hnn
      linarith [show (ρ_J / (ρ_J - 1)) * (C_CCM * (L_T T / L_2 T)) = (ρ_J / (ρ_J - 1)) * C_CCM * (L_T T / L_2 T) by ring,
                show 2 * (C_CCM * (L_T T / L_2 T)) = 2 * C_CCM * (L_T T / L_2 T) by ring])
  have hαJ : (2 * Real.pi / L_T T) * (m_J / M₀) ≤ 4 * Real.pi * C_CCM / (M₀ * L_2 T) := by
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm_2 (by linarith : 0 ≤ M₀))
      (by positivity : 0 ≤ 2 * Real.pi / L_T T)
    have h2 : (2 * Real.pi / L_T T) * (2 * C_CCM * (L_T T / L_2 T) / M₀) =
        4 * Real.pi * C_CCM / (M₀ * L_2 T) := by
      field_simp [hLT.ne', hL2_pos.ne', (by linarith : M₀ ≠ 0)]; ring
    linarith
  exact ⟨hlen_le1, hm_exact, hm_2, hαJ⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `wall_disk_overlap_le_three` on `[(10, 20)]` at `T = 1000, y = 10`,
together with `horizontal_wall_shift_bound` and `ccm_merged_clump_cap`. -/
example :
    ([(10, 20)] : List (ℝ × ℝ)).countP (fun I => decide (|(10 : ℝ) - I.1| ≤ Real.pi / L_T 1000)) +
      ([(10, 20)] : List (ℝ × ℝ)).countP (fun I => decide (|(10 : ℝ) - I.2| ≤ Real.pi / L_T 1000)) ≤ 3 ∧
    (∃ C_w : ℝ, 0 < C_w) ∧
    (∃ T_ccm C_CCM : ℝ, 1000 ≤ T_ccm ∧ 0 < C_CCM) := by
  have hT1000 : 2 * Real.pi < (1000 : ℝ) := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T 1000 := L_T_pos hT1000
  have hW1 : ∀ I ∈ ([(10, 20)] : List (ℝ × ℝ)), 1 ≤ unfoldedWidth 1000 I.1 I.2 := by
    intro I hI; simp only [List.mem_singleton] at hI; subst hI
    unfold unfoldedWidth alpha0
    have hLT_ge1 : (1 : ℝ) ≤ L_T 1000 := by
      unfold L_T; rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_four, Real.pi_pos, Real.exp_one_lt_d9, Real.exp_pos 1]
    rw [one_le_div (div_pos (by positivity) hLT), div_le_iff₀ hLT]
    nlinarith [Real.pi_lt_four]
  have hov := wall_disk_overlap_le_three hT1000 [(10, 20)] hW1 (List.pairwise_singleton _ _) 10
  obtain ⟨C_w, hCw, _⟩ := horizontal_wall_shift_bound
  obtain ⟨T_ccm, C_CCM, hT, hC, _⟩ := ccm_merged_clump_cap
  exact ⟨hov, ⟨C_w, hCw⟩, ⟨T_ccm, C_CCM, hT, hC⟩⟩

end BallotBessel.CZCover
