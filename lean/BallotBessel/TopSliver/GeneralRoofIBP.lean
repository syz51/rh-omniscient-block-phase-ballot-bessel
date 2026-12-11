/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.CZCover.RoofIBPBound
import BallotBessel.OmniSqrt2.MidWindowTail
import MultiscaleBulk.OptHarper.OptimalLambdaAndVariance
import MultiscaleBulk.Bulk.GeneralLambdaBFH
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — General-Abscissa Roof IBP & `HasMidBLD` BFH Bridge (`GeneralRoofIBP`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. **`sigmaShiftDelta`:** Continuous-abscissa horizontal shift `δ_σ(T, λ, β) = σ + λ / (β log T)`
   satisfying `lam ≤ sigmaShiftDelta T lam σ β * log (T ^ β)`.
2. **`general_roof_ibp_hadamard_bound`:** Generalizes `B22MergedClumps.RoofIBPBound.roof_ibp_hadamard_bound`
   from `α_r = a_J * alpha0 T` (`a_J ≥ 1`) to **arbitrary** `0 < σ` and `u ∈ [T - 1, 2 T + 1]`:
   under `RiemannHypothesis`, if `N(u - x σ, u + x σ) ≤ K_max * max 1 x` for `0 < x ≤ (2 * T + 3) / σ`,
   then `log (‖ζ(1/2 + (σ + δ_r) + i u)‖ / ‖ζ(1/2 + σ + i u)‖) ≤ (K_max / 2) * C_roof * (δ_r / σ) + C_rf + 1`.
3. **`bld_top_sliver_Ncount_transfer`:** Uniformly transfers `HasMidBLD T M₀ t` to every `u` with
   `|u - t| ≤ σ` across the entire top sliver `σ ∈ [1 / (2 log T), 1]` (including `σ < alpha0 T`!),
   yielding `N(u - x σ, u + x σ) ≤ 80 * M₀ * (σ / alpha0 T) * max 1 x`.
4. **`bfh_general_sigma_on_bld`:** Combines (2) with `W_delta_le_prime_sq_uniform` to give the exact
   optimal-`λ` `BFH` prime+prime-square upper bound at `C₁ = 40 * C_roof * M₀` uniformly for ALL
   `σ ∈ [1 / (2 log T), 1 / 2]` and `0 < β ≤ 1 / 2`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open BallotBessel.OmniSqrt2
open MultiscaleBulk.OptHarper
open HardGapBarrier1.HadamardBFH
open MicroWindow.SeamC
  (W_delta P_x Q_sq_x Z_lam Z_lam_nonneg Z_lam_anti W_delta_le_prime_sq_uniform)

namespace BallotBessel.TopSliver

noncomputable section

/-! ## 1. Continuous-Abscissa Horizontal Shift `sigmaShiftDelta` -/

/-- Continuous-abscissa horizontal shift `δ_σ(T, λ, β) = σ + λ / (β log T)`. -/
def sigmaShiftDelta (T lam σ β : ℝ) : ℝ :=
  σ + lam / (β * Real.log T)

lemma sigmaShiftDelta_pos {T lam σ β : ℝ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hσ : 0 < σ) (hβ : 0 < β) : 0 < sigmaShiftDelta T lam σ β := by
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  unfold sigmaShiftDelta; positivity

lemma lam_le_sigmaShiftDelta_mul_log {T lam σ β : ℝ} (hT : 1000 ≤ T) (_hlam : 0 < lam)
    (hσ : 0 ≤ σ) (hβ : 0 < β) :
    lam ≤ sigmaShiftDelta T lam σ β * Real.log (T ^ β) := by
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  rw [Real.log_rpow hTpos β]
  unfold sigmaShiftDelta
  have h1 : (lam / (β * Real.log T)) * (β * Real.log T) = lam :=
    div_mul_cancel₀ lam (mul_pos hβ hlogT).ne'
  nlinarith [mul_nonneg hσ (mul_pos hβ hlogT).le]

/-! ## 2. General-Abscissa Discrete Stieltjes IBP & Hadamard Ratio Bound -/

private lemma stieltjes_ibp_general_finset {u σ t R K_max : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (hR : 1 ≤ R) (hK : 0 ≤ K_max)
    (hcnt : ∀ x : ℝ, 0 < x → x ≤ R →
      (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤ K_max * max 1 x) :
    (∑ ρ ∈ (Zeta23.zerosIn_finite (u - R * σ) (u + R * σ)).toFinset,
      (Zeta23.zeroMult ρ : ℝ) * shiftKernel t ((ρ.im - u) / σ)) ≤
      (K_max / 2) * t * C_roof_fn t := by
  let S : Finset ℂ := (Zeta23.zerosIn_finite (u - R * σ) (u + R * σ)).toFinset
  have hpt : ∀ ρ ∈ S,
      shiftKernel t ((ρ.im - u) / σ) =
        shiftKernel t R +
          ∫ v in Set.Ioc 0 R,
            (if |ρ.im - u| / σ ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv t v := by
    intro ρ hρ
    have hm := (Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ
    set v₀ : ℝ := |ρ.im - u| / σ
    have hv₀_nn : 0 ≤ v₀ := by positivity
    have hv₀_le : v₀ ≤ R := by
      dsimp only [v₀]; rw [div_le_iff₀ hσ, abs_le]; exact ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩
    have hev : shiftKernel t ((ρ.im - u) / σ) = shiftKernel t v₀ := by
      dsimp only [v₀]
      rcases le_or_gt 0 (ρ.im - u) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_div, shiftKernel_even]
    rw [hev]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v => -shiftKernel t v) (f' := shiftKernelNegDeriv t) (a := v₀) (b := R)
      (fun v _ => by have hd := (hasDerivAt_shiftKernel ht.le v).neg; rwa [neg_neg] at hd)
      ((continuous_shiftKernelNegDeriv ht.le).intervalIntegrable v₀ R)
    rw [intervalIntegral.integral_of_le hv₀_le] at hftc
    have hind : ∫ v in Set.Ioc 0 R, (if v₀ ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv t v =
        ∫ v in Set.Ioc v₀ R, shiftKernelNegDeriv t v := by
      have hsub : Set.Ioc v₀ R ⊆ Set.Ioc 0 R := fun x hx => ⟨lt_of_le_of_lt hv₀_nn hx.1, hx.2⟩
      have h1 : ∫ x in Set.Ioc 0 R, (Set.Ioc v₀ R).indicator (shiftKernelNegDeriv t) x =
          ∫ x in Set.Ioc v₀ R, shiftKernelNegDeriv t x := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
      rw [← h1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ x ∂volume, x ≠ v₀ := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx hmem
      by_cases hle : v₀ ≤ x
      · simp only [hle, ite_true, one_mul]
        rw [Set.indicator_of_mem (show x ∈ Set.Ioc v₀ R from ⟨lt_of_le_of_ne hle hx.symm, hmem.2⟩)]
      · simp only [hle, ite_false, zero_mul]
        rw [Set.indicator_of_notMem (fun hm' => hle (Set.mem_Ioc.mp hm').1.le)]
    rw [hind]; linarith
  have hint_term : ∀ ρ ∈ S, IntegrableOn
      (fun v : ℝ => (Zeta23.zeroMult ρ : ℝ) * ((if |ρ.im - u| / σ ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv t v))
      (Set.Ioc 0 R) := fun ρ _ => by
    have hbase : IntegrableOn (shiftKernelNegDeriv t) (Set.Ioc 0 R) :=
      (continuous_shiftKernelNegDeriv ht.le).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Set.Ioc_subset_Icc_self
    have hmeas : Measurable (fun v : ℝ => if |ρ.im - u| / σ ≤ v then (1 : ℝ) else (0 : ℝ)) :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    refine (hbase.const_mul (Zeta23.zeroMult ρ : ℝ)).mono'
      ((measurable_const.mul (hmeas.mul (continuous_shiftKernelNegDeriv ht.le).measurable)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => ?_)
    have hnd := shiftKernelNegDeriv_nonneg ht.le hv.1.le
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg, Nat.cast_nonneg, hnd, mul_nonneg]
  have hsum_eq : (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel t ((ρ.im - u) / σ)) =
      (Zeta23.Ncount (u - R * σ) (u + R * σ) : ℝ) * shiftKernel t R +
        ∫ v in Set.Ioc 0 R,
          (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / σ ≤ v then (1 : ℝ) else 0)) *
            shiftKernelNegDeriv t v := by
    calc ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel t ((ρ.im - u) / σ)
        = (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel t R) +
          ∑ ρ ∈ S, ∫ v in Set.Ioc 0 R,
            (Zeta23.zeroMult ρ : ℝ) * ((if |ρ.im - u| / σ ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv t v) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          rw [hpt ρ hρ, mul_add, ← MeasureTheory.integral_const_mul]
      _ = (Zeta23.Ncount (u - R * σ) (u + R * σ) : ℝ) * shiftKernel t R +
          ∫ v in Set.Ioc 0 R,
            (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / σ ≤ v then (1 : ℝ) else 0)) *
              shiftKernelNegDeriv t v := by
          rw [← Finset.sum_mul, ← MeasureTheory.integral_finsetSum S hint_term]
          congr 1
          · congr 1; rw [← Nat.cast_sum]; congr 1
            unfold Zeta23.Ncount
            rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _)]
          · refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  let badV : Set ℝ := (S.image (fun ρ => (u - ρ.im) / σ) : Set ℝ)
  have hbadV_ae : ∀ᵐ v ∂volume.restrict (Set.Ioc 0 R), v ∈ Set.Ioc 0 R ∧ v ∉ badV := by
    have h1 : ∀ᵐ v ∂volume, v ∉ badV := by
      rw [ae_iff]; simp only [not_not]
      exact (Finset.finite_toSet _).measure_zero volume
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h1] with v hv1 hv2
    exact ⟨hv1, hv2⟩
  have hint_lhs : IntegrableOn
      (fun v => (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / σ ≤ v then (1 : ℝ) else 0)) *
        shiftKernelNegDeriv t v) (Set.Ioc 0 R) := by
    refine (MeasureTheory.integrable_finsetSum S hint_term).congr (ae_of_all _ fun v => ?_)
    dsimp only; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hint_rhs : IntegrableOn (fun v => (K_max * max 1 v) * shiftKernelNegDeriv t v) (Set.Ioc 0 R) :=
    ((continuous_const.mul (continuous_const.max continuous_id)).mul
      (continuous_shiftKernelNegDeriv ht.le)).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Set.Ioc_subset_Icc_self
  have hint_mono : ∫ v in Set.Ioc 0 R,
      (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / σ ≤ v then (1 : ℝ) else 0)) *
        shiftKernelNegDeriv t v ≤
      ∫ v in Set.Ioc 0 R, (K_max * max 1 v) * shiftKernelNegDeriv t v := by
    refine MeasureTheory.setIntegral_mono_ae_restrict hint_lhs hint_rhs ?_
    filter_upwards [hbadV_ae] with v ⟨hv, hnotbad⟩
    have hcnt_v : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / σ ≤ v then (1 : ℝ) else 0) ≤
        (Zeta23.Ncount (u - v * σ) (u + v * σ) : ℝ) := by
      have hite : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if |ρ.im - u| / σ ≤ v then (1 : ℝ) else 0) =
          ∑ ρ ∈ S.filter (fun ρ => |ρ.im - u| / σ ≤ v), (Zeta23.zeroMult ρ : ℝ) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hite]
      have hnc_eq : (Zeta23.Ncount (u - v * σ) (u + v * σ) : ℝ) =
          ∑ ρ ∈ (Zeta23.zerosIn_finite (u - v * σ) (u + v * σ)).toFinset, (Zeta23.zeroMult ρ : ℝ) := by
        rw [← Nat.cast_sum]; congr 1
        unfold Zeta23.Ncount; rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite _ _)]
      rw [hnc_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
      obtain ⟨hρS, hle⟩ := Finset.mem_filter.mp hρ
      have hnt := ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρS).1
      have habs := abs_le.mp ((div_le_iff₀ hσ).mp hle)
      have hne_lo : ρ.im ≠ u - v * σ := fun heq => hnotbad (by
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨ρ, hρS, by rw [heq]; field_simp [hσ.ne']; ring⟩)
      exact (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr
        ⟨hnt, lt_of_le_of_ne (by linarith [habs.1]) hne_lo.symm, by linarith [habs.2]⟩
    exact mul_le_mul_of_nonneg_right (hcnt_v.trans (hcnt v hv.1 hv.2)) (shiftKernelNegDeriv_nonneg ht.le hv.1.le)
  have hrhs_eval : ∫ v in Set.Ioc 0 R, (K_max * max 1 v) * shiftKernelNegDeriv t v =
      K_max * (Real.log (1 + t) + (∫ v in (0 : ℝ)..R, shiftKernel t v) -
        (∫ v in (0 : ℝ)..1, shiftKernel t v) - R * shiftKernel t R) := by
    rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ R)]
    have hrew : (fun v => (K_max * max 1 v) * shiftKernelNegDeriv t v) =
        fun v => K_max * (max 1 v * shiftKernelNegDeriv t v) := by ext v; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    congr 1
    have hcont_m : Continuous (fun v : ℝ => max 1 v * shiftKernelNegDeriv t v) :=
      (continuous_const.max continuous_id).mul (continuous_shiftKernelNegDeriv ht.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_m.intervalIntegrable 0 1) (hcont_m.intervalIntegrable 1 R)]
    have h01 : ∫ v in (0 : ℝ)..1, max 1 v * shiftKernelNegDeriv t v = Real.log (1 + t) - shiftKernel t 1 := by
      have hcg : ∫ v in (0 : ℝ)..1, max 1 v * shiftKernelNegDeriv t v =
          ∫ v in (0 : ℝ)..1, shiftKernelNegDeriv t v := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le zero_le_one] at hv
        rw [max_eq_left hv.2, one_mul]
      rw [hcg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v => -shiftKernel t v) (f' := shiftKernelNegDeriv t) (a := 0) (b := 1)
        (fun v _ => by have hd := (hasDerivAt_shiftKernel ht.le v).neg; rwa [neg_neg] at hd)
        ((continuous_shiftKernelNegDeriv ht.le).intervalIntegrable 0 1)
      rw [shiftKernel_zero ht.le] at hftc; linarith
    have h1R : ∫ v in (1 : ℝ)..R, max 1 v * shiftKernelNegDeriv t v =
        (∫ v in (1 : ℝ)..R, shiftKernel t v) + shiftKernel t 1 - R * shiftKernel t R := by
      have hcg : ∫ v in (1 : ℝ)..R, max 1 v * shiftKernelNegDeriv t v =
          ∫ v in (1 : ℝ)..R, v * shiftKernelNegDeriv t v := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le hR] at hv
        rw [max_eq_right hv.1]
      rw [hcg]
      have hd : ∀ v ∈ Set.uIcc 1 R,
          HasDerivAt (fun x => x * shiftKernel t x) (shiftKernel t v - v * shiftKernelNegDeriv t v) v :=
        fun v _ => by convert (hasDerivAt_id' v).mul (hasDerivAt_shiftKernel ht.le v) using 1; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_shiftKernel ht.le).intervalIntegrable 1 R).sub
          ((continuous_id.mul (continuous_shiftKernelNegDeriv ht.le)).intervalIntegrable (μ := volume) 1 R))
      have hsub := intervalIntegral.integral_sub
        ((continuous_shiftKernel ht.le).intervalIntegrable (μ := volume) 1 R)
        ((continuous_id.mul (continuous_shiftKernelNegDeriv ht.le)).intervalIntegrable (μ := volume) 1 R)
      dsimp only [Pi.mul_apply, id_eq] at hsub
      linarith [show (1 : ℝ) * shiftKernel t 1 = shiftKernel t 1 by ring]
    have hsplit_sk := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_shiftKernel ht.le).intervalIntegrable (μ := volume) 0 1)
      ((continuous_shiftKernel ht.le).intervalIntegrable (μ := volume) 1 R)
    linarith
  have hbd_R : (Zeta23.Ncount (u - R * σ) (u + R * σ) : ℝ) * shiftKernel t R ≤
      (K_max * R) * shiftKernel t R := by
    have h1 := hcnt R (by linarith) le_rfl
    rw [max_eq_right hR] at h1
    exact mul_le_mul_of_nonneg_right h1 (shiftKernel_nonneg ht.le R)
  have hpi_le := integral_shiftKernel_le_half_pi_mul ht.le (by linarith : (0 : ℝ) ≤ R)
  have hcroof_eq : K_max * (Real.log (1 + t) + (Real.pi / 2) * t - ∫ v in (0 : ℝ)..1, shiftKernel t v) =
      (K_max / 2) * t * C_roof_fn t := by
    unfold C_roof_fn
    have h2int : 2 * ∫ v in (0 : ℝ)..1, shiftKernel t v =
        ∫ x in (0 : ℝ)..1, Real.log (((1 + t) ^ 2 + x ^ 2) / (1 + x ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_; unfold shiftKernel; ring
    rw [← h2int]; field_simp [ht.ne']
  have hstep1 : K_max * (Real.log (1 + t) + (∫ v in (0 : ℝ)..R, shiftKernel t v) -
        (∫ v in (0 : ℝ)..1, shiftKernel t v) - R * shiftKernel t R) + (K_max * R) * shiftKernel t R ≤
      K_max * (Real.log (1 + t) + (Real.pi / 2) * t - ∫ v in (0 : ℝ)..1, shiftKernel t v) := by
    have hcancel : K_max * (Real.log (1 + t) + (∫ v in (0 : ℝ)..R, shiftKernel t v) -
          (∫ v in (0 : ℝ)..1, shiftKernel t v) - R * shiftKernel t R) + (K_max * R) * shiftKernel t R =
        K_max * (Real.log (1 + t) + (∫ v in (0 : ℝ)..R, shiftKernel t v) - ∫ v in (0 : ℝ)..1, shiftKernel t v) := by ring
    rw [hcancel]
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  linarith

/-- **General-Abscissa IBP Roof Hadamard Ratio Bound (`0 < σ`, `u ∈ [T - 1, 2 T + 1]`):**
For ANY `0 < σ` and `0 < δ_r` with `σ + δ_r ≤ 3 / 2` and `u ∈ [T - 1, 2 T + 1]` (`1000 ≤ T`),
whenever `N(u - x σ, u + x σ) ≤ K_max * max 1 x` for all `0 < x ≤ (2 T + 3) / σ`:
under `RiemannHypothesis`,
`log (‖ζ(1/2 + (σ + δ_r) + i u)‖ / ‖ζ(1/2 + σ + i u)‖) ≤ (K_max / 2) * C_roof * (δ_r / σ) + C_rf + 1`. -/
theorem general_roof_ibp_hadamard_bound :
    ∃ C_rf : ℝ, 0 < C_rf ∧
      ∀ {T K_max σ δ_r u : ℝ}, 1000 ≤ T → 0 ≤ K_max → 0 < σ → 0 < δ_r →
        T - 1 ≤ u → u ≤ 2 * T + 1 → σ + δ_r ≤ 3 / 2 →
        (∀ x : ℝ, 0 < x → x ≤ (2 * T + 3) / σ →
          (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤ K_max * max 1 x) →
        RiemannHypothesis →
        Real.log (‖riemannZeta (((1 / 2 + (σ + δ_r) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) ≤
          (K_max / 2) * C_roof * (δ_r / σ) + C_rf + 1 := by
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  refine ⟨6 * C_far + 1, by positivity, fun {T K_max σ δ_r u} hT hK hσ hδ hu1 hu2 hsum hcnt hRH => ?_⟩
  set t : ℝ := δ_r / σ
  have ht : 0 < t := div_pos hδ hσ
  set R : ℝ := (2 * T + 3) / σ
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; rw [one_le_div hσ]; linarith
  have hR_eq : R * σ = 2 * T + 3 := div_mul_cancel₀ _ hσ.ne'
  set T' : ℝ := if u ≤ 2 * (T - 1) then T - 1 else T + 1
  have hT'_lo : 4 * Real.pi < T' := by
    dsimp only [T']; split_ifs <;> linarith [Real.pi_lt_four]
  have hT'_u1 : T' ≤ u := by
    dsimp only [T']; split_ifs with h
    · exact hu1
    · push Not at h; linarith
  have hT'_u2 : u ≤ 2 * T' := by
    dsimp only [T']; split_ifs with h
    · exact h
    · linarith
  have hT'_pos : 0 < T' := by dsimp only [T']; split_ifs <;> linarith
  have hIcc_in : ∀ γ : ℝ, γ ∈ Set.Icc (T' / 2) (3 * T') → u - R * σ < γ ∧ γ ≤ u + R * σ := by
    intro γ hγ
    rw [hR_eq]
    dsimp only [T'] at hγ
    split_ifs at hγ with h
    · exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
    · push Not at h; exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  obtain ⟨hs_far, hfar_bd⟩ := hfar (T₀ := T') (t := u) (α := σ) (δ := δ_r)
    hT'_lo hT'_u1 hT'_u2 hσ.le hδ
  let f_tot : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      ((1 / 2 : ℝ) * Real.log (((σ + δ_r) ^ 2 + (u - (ρ : ℂ).im) ^ 2) / (σ ^ 2 + (u - (ρ : ℂ).im) ^ 2)))
  let g_in : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T' / 2) (3 * T') then f_tot ρ else 0
  let g_far : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T' / 2) (3 * T') then 0 else f_tot ρ
  let S_in : Finset ℂ := (Zeta23.zerosIn_finite (u - R * σ) (u + R * σ)).toFinset
  let S_in' : Finset Zeta23.zetaZeroConfig.carrier :=
    S_in.attach.map ⟨fun ρ => ⟨ρ.1, ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp ρ.2).1⟩,
      fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hzero_in : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ρ ∉ S_in' → g_in ρ = 0 := fun ρ hρ => by
    dsimp only [g_in]; split_ifs with hm
    · exfalso; apply hρ
      have hγ := hIcc_in (ρ : ℂ).im hm
      have hmS : (ρ : ℂ) ∈ S_in := (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨ρ.2, hγ.1, hγ.2⟩
      exact Finset.mem_map.mpr ⟨⟨(ρ : ℂ), hmS⟩, Finset.mem_attach S_in _, rfl⟩
    · rfl
  have hs_in : Summable g_in := summable_of_ne_finset_zero hzero_in
  have hfar_le : ∑' ρ, g_far ρ ≤ 6 * C_far := by
    have hlogT' : Real.log T' / T' ≤ 1 := by
      rw [div_le_one hT'_pos]; linarith [Real.log_le_sub_one_of_pos hT'_pos]
    have hprod : δ_r * (2 * σ + δ_r) ≤ 6 := by nlinarith
    exact hfar_bd.trans ((mul_le_of_le_one_right (by positivity) hlogT').trans (by nlinarith))
  have hkern_eq : ∀ ρ : ℂ,
      (1 / 2 : ℝ) * Real.log (((σ + δ_r) ^ 2 + (u - ρ.im) ^ 2) / (σ ^ 2 + (u - ρ.im) ^ 2)) =
        shiftKernel t ((ρ.im - u) / σ) := fun ρ => by
    unfold shiftKernel; congr 2
    have h1t : 1 + t = (σ + δ_r) / σ := by dsimp only [t]; field_simp [hσ.ne']
    rw [h1t, div_pow, div_pow]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp [hσ2]; ring
  have hin_le : ∑' ρ, g_in ρ ≤ (K_max / 2) * C_roof * t := by
    have h1 : ∑' ρ, g_in ρ ≤ ∑ ρ ∈ S_in, (Zeta23.zeroMult ρ : ℝ) * shiftKernel t ((ρ.im - u) / σ) := by
      rw [tsum_eq_sum hzero_in, Finset.sum_map]
      calc ∑ x ∈ S_in.attach, g_in ⟨x.1, ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp x.2).1⟩
          ≤ ∑ x ∈ S_in.attach, (Zeta23.zeroMult x.1 : ℝ) * shiftKernel t ((x.1.im - u) / σ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            dsimp only [g_in, f_tot]; rw [hkern_eq x.1]; split_ifs
            · exact le_rfl
            · exact mul_nonneg (Nat.cast_nonneg _) (shiftKernel_nonneg ht.le _)
        _ = _ := Finset.sum_attach S_in (fun ρ : ℂ => (Zeta23.zeroMult ρ : ℝ) * shiftKernel t ((ρ.im - u) / σ))
    have hibp := stieltjes_ibp_general_finset hσ ht hR_ge1 hK hcnt
    have hlt := C_roof_strict_anti_and_bounds.1 t ht
    have h2 : (K_max / 2) * t * C_roof_fn t ≤ (K_max / 2) * C_roof * t := by
      have hmul := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ (K_max / 2) * t)
      linarith
    exact h1.trans (hibp.trans h2)
  have htsum_eq : ∑' ρ, f_tot ρ = (∑' ρ, g_in ρ) + ∑' ρ, g_far ρ := by
    rw [← hs_in.tsum_add hs_far]
    refine tsum_congr fun ρ => ?_; dsimp only [g_in, g_far]; split_ifs <;> ring
  have hζne : riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half_RH hRH hσ (by linarith)
  obtain ⟨_, hst⟩ := hadamard_zeta_ratio_stirling hRH (t := u) (α := σ) (δ := δ_r)
    (by linarith) hσ.le hδ (by linarith) hζne
  have hst_hi := (abs_le.mp hst).2
  have hlog_nn : 0 ≤ Real.log (u / (2 * Real.pi)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
  have hsub_nn : 0 ≤ (δ_r / 2) * Real.log (u / (2 * Real.pi)) := by positivity
  have herr_le : 13 * δ_r / u ^ 2 ≤ 1 := by
    have husq : (1000 : ℝ) ≤ u ^ 2 := by nlinarith
    rw [div_le_one (by positivity)]; nlinarith
  have hcast : ((1 / 2 + σ + δ_r : ℝ) : ℂ) = ((1 / 2 + (σ + δ_r) : ℝ) : ℂ) := by congr 1; ring
  rw [hcast] at hst_hi
  have hf_eq : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((σ + δ_r) ^ 2 + (u - (ρ : ℂ).im) ^ 2) / (σ ^ 2 + (u - (ρ : ℂ).im) ^ 2)))) =
      ∑' ρ, f_tot ρ := rfl
  linarith [hst_hi, hsub_nn, herr_le, hf_eq, htsum_eq, hin_le, hfar_le]

/-! ## 3. Uniform Top-Sliver `HasMidBLD` Transfer & Optimal-`λ` `BFH` Bound -/

/-- **Uniform Top-Sliver `HasMidBLD` Transfer (`1 / (2 log T) ≤ σ ≤ 1`, `|u - t| ≤ σ`):**
Transfers `HasMidBLD T M₀ t` uniformly to ALL `u` within `σ` of `t` across the entire top sliver
(including `σ < alpha0 T` down to `1 / (2 log T)`!):
`N(u - x σ, u + x σ) ≤ 80 * M₀ * (σ / alpha0 T) * max 1 x` for all `0 < x ≤ (2 T + 3) / σ`. -/
theorem bld_top_sliver_Ncount_transfer {T M₀ σ t u : ℝ}
    (hT : 10000 ≤ T) (hM₀ : 1 ≤ M₀)
    (hσ_lo : 1 / (2 * Real.log T) ≤ σ) (hσ_hi : σ ≤ 1)
    (hut : |u - t| ≤ σ) (hbld : HasMidBLD T M₀ t) :
    ∀ x : ℝ, 0 < x → x ≤ (2 * T + 3) / σ →
      (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤
        (80 * M₀ * (σ / alpha0 T)) * max 1 x := by
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hLT_pos : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hα₀_pos : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  have hlogT9 : 9 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hTpos]
    have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have he9 : Real.exp 9 ≤ 10000 := by
      have h1 : (Real.exp 1) ^ 9 ≤ (272 / 100 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 9
      have h2 : (Real.exp 1) ^ 9 = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (272 / 100 : ℝ) ^ 9 ≤ 10000 := by norm_num
      linarith
    linarith
  have hLT_ge : (2 / 3 : ℝ) * Real.log T ≤ L_T T := by
    unfold L_T; rw [Real.log_div hTpos.ne' (by positivity)]
    have hlog2pi : Real.log (2 * Real.pi) ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        have := pow_le_pow_left₀ (by norm_num) he1 3
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      linarith [Real.pi_lt_four]
    linarith
  have hratio_lb : (1 / 20 : ℝ) ≤ σ / alpha0 T := by
    unfold alpha0
    rw [div_div_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 : 1 / 3 ≤ σ * L_T T := by
      calc (1 / 3 : ℝ) = (1 / (2 * Real.log T)) * ((2 / 3 : ℝ) * Real.log T) := by
            field_simp [hlogT.ne']
        _ ≤ σ * L_T T := mul_le_mul hσ_lo hLT_ge (by positivity) hσ_pos.le
    linarith [Real.pi_lt_d2]
  intro x hx0 hx_hi
  have hxσ : x * σ ≤ 2 * T + 3 := (le_div_iff₀ hσ_pos).mp hx_hi
  by_cases hbig : alpha0 T ≤ (x + 1) * σ
  · set R : ℝ := (x + 1) * σ
    have hR_hi : R ≤ 3 * T := by dsimp only [R]; nlinarith
    have hsub : (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤ (Zeta23.Ncount (t - R) (t + R) : ℝ) := by
      exact_mod_cast Zeta23.Ncount_mono
        (by have := (abs_le.mp hut).1; dsimp only [R]; linarith)
        (by have := (abs_le.mp hut).2; dsimp only [R]; linarith)
    have hb := hbld R hbig hR_hi
    have hx1 : x + 1 ≤ 2 * max 1 x := by linarith [le_max_left (1 : ℝ) x, le_max_right (1 : ℝ) x]
    have hrew : 2 * M₀ * (R / alpha0 T) = (2 * M₀ * (σ / alpha0 T)) * (x + 1) := by dsimp only [R]; ring
    have h2 : (2 * M₀ * (σ / alpha0 T)) * (x + 1) ≤ (80 * M₀ * (σ / alpha0 T)) * max 1 x := by
      have hpos : 0 ≤ M₀ * (σ / alpha0 T) := by positivity
      have hm : 0 ≤ max 1 x := le_trans zero_le_one (le_max_left 1 x)
      nlinarith
    linarith
  · push Not at hbig
    set R : ℝ := alpha0 T
    have hR_hi : R ≤ 3 * T := by
      dsimp only [R]; unfold alpha0; rw [div_le_iff₀ hLT_pos]
      have hLT1 : 1 ≤ L_T T := by linarith [hLT_ge, hlogT9]
      nlinarith [Real.pi_lt_four]
    have hsub : (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤ (Zeta23.Ncount (t - R) (t + R) : ℝ) := by
      exact_mod_cast Zeta23.Ncount_mono
        (by have := (abs_le.mp hut).1; dsimp only [R]; linarith)
        (by have := (abs_le.mp hut).2; dsimp only [R]; linarith)
    have hb := hbld R le_rfl hR_hi
    rw [div_self hα₀_pos.ne', mul_one] at hb
    have h1_le : 1 ≤ 20 * (σ / alpha0 T) := by linarith
    have hm1 : 1 ≤ max 1 x := le_max_left 1 x
    have hbound : 2 * M₀ ≤ (80 * M₀ * (σ / alpha0 T)) * max 1 x := by
      have h1 : 2 * M₀ ≤ 40 * M₀ * (σ / alpha0 T) := by nlinarith
      nlinarith [show 0 ≤ 40 * M₀ * (σ / alpha0 T) by positivity]
    linarith

/-- **General-Abscissa Optimal-`λ` `BFH` Bound on `BLD`-Controlled Points (`1 / (2 log T) ≤ σ ≤ 1/2`):**
Under `RiemannHypothesis`, there exists an absolute constant `C_P_top > 0` such that for all
`T ≥ 10000`, `M₀ ≥ 1`, `1 / (2 log T) ≤ σ ≤ 1/2`, `u ∈ [T - 1, 2 T + 1]` obeying
`N(u - x σ, u + x σ) ≤ 80 * M₀ * (σ / alpha0 T) * max 1 x` for `0 < x ≤ (2 T + 3) / σ`,
`0 < lam`, `0 < β ≤ 1 / 2` with `2 ≤ T ^ β` and `lam / (β * log T) ≤ 1`:
`W_delta σ u ≤ (P_x (T^β) (sigmaShiftDelta T lam σ β) (1/2 + i u) + Q_sq_x (T^β) (sigmaShiftDelta T lam σ β) (1/2 + i u)).re + C2OptLam (40 * C_roof * M₀) lam / β + (6 * Z_lam lam + C_P_top)`. -/
theorem bfh_general_sigma_on_bld :
    ∃ C_P_top : ℝ, 0 < C_P_top ∧
      ∀ {T M₀ σ u lam β : ℝ}, RiemannHypothesis →
        10000 ≤ T → 1 ≤ M₀ →
        1 / (2 * Real.log T) ≤ σ → σ ≤ 1 / 2 →
        T - 1 ≤ u → u ≤ 2 * T + 1 →
        (∀ x : ℝ, 0 < x → x ≤ (2 * T + 3) / σ →
          (Zeta23.Ncount (u - x * σ) (u + x * σ) : ℝ) ≤ (80 * M₀ * (σ / alpha0 T)) * max 1 x) →
        0 < lam → 0 < β → β ≤ 1 / 2 → 2 ≤ T ^ β → lam / (β * Real.log T) ≤ 1 →
        W_delta σ u ≤
          (P_x (T ^ β) (sigmaShiftDelta T lam σ β) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) +
           Q_sq_x (T ^ β) (sigmaShiftDelta T lam σ β) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)).re +
            C2OptLam (40 * C_roof * M₀) lam / β + (6 * Z_lam lam + C_P_top) := by
  obtain ⟨C_rf, hCrf, hroof⟩ := general_roof_ibp_hadamard_bound
  obtain ⟨C_U, hCU, hW⟩ := W_delta_le_prime_sq_uniform
  refine ⟨C_rf + 1 + C_U, by positivity, fun {T M₀ σ u lam β} hRH hT hM₀ hσ_lo hσ_hi hu1 hu2 hcnt hlam hβ hβ1 hx2 hδ1 => ?_⟩
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hLT_pos : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hLT_le : L_T T ≤ Real.log T := L_T_le_log hTpos
  have hα₀_pos : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  set δ_r : ℝ := lam / (β * Real.log T)
  have hδr_pos : 0 < δ_r := div_pos hlam (mul_pos hβ hlogT)
  have hδ_eq : σ + δ_r = sigmaShiftDelta T lam σ β := rfl
  have hsum32 : σ + δ_r ≤ 3 / 2 := by linarith
  have hK_nn : 0 ≤ 80 * M₀ * (σ / alpha0 T) := by positivity
  have hratio := hroof (by linarith) hK_nn hσ_pos hδr_pos hu1 hu2 hsum32 hcnt hRH
  have hshift_le : (80 * M₀ * (σ / alpha0 T) / 2) * C_roof * (δ_r / σ) ≤
      (40 * C_roof * M₀) / (2 * Real.pi) * lam / β := by
    have h1 : (80 * M₀ * (σ / alpha0 T) / 2) * C_roof * (δ_r / σ) =
        ((40 * C_roof * M₀) / (2 * Real.pi) * lam / β) * (L_T T / Real.log T) := by
      dsimp only [δ_r]; unfold alpha0
      field_simp [hσ_pos.ne', hLT_pos.ne', Real.pi_pos.ne', hβ.ne', hlogT.ne']; ring
    rw [h1]
    have hCroof_nn : 0 ≤ C_roof := by unfold C_roof; positivity
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hlogT).mpr hLT_le)
  have hx_le_u : T ^ β ≤ u := by
    have h1 : T ^ β ≤ Real.sqrt T := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
    have h2 : Real.sqrt T ≤ T - 1 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have h1u_le : 1 / u ≤ sigmaShiftDelta T lam σ β := by
    have hlog_le : 2 * Real.log T ≤ u := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < T / 4 by positivity)
      rw [Real.log_div hTpos.ne' (by norm_num)] at h1
      have h4 : Real.log 4 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have := pow_le_pow_left₀ (by norm_num) he1 2
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      linarith
    have hinv : 1 / u ≤ 1 / (2 * Real.log T) := one_div_le_one_div_of_le (by positivity) hlog_le
    linarith [hδ_eq]
  have hbfh := hW hRH (t := u) (x := T ^ β) (δ := sigmaShiftDelta T lam σ β)
    (by linarith) hx2 hx_le_u h1u_le (by linarith [hδ_eq])
  have hlog_u_le : Real.log (u / (2 * Real.pi)) ≤ Real.log T := by
    refine Real.log_le_log (div_pos (by linarith) (by positivity)) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hlog_x_eq : Real.log (T ^ β) = β * Real.log T := Real.log_rpow hTpos β
  have hZ_le : Z_lam (sigmaShiftDelta T lam σ β * Real.log (T ^ β)) ≤ Z_lam lam :=
    Z_lam_anti hlam (lam_le_sigmaShiftDelta_mul_log (by linarith) hlam hσ_pos.le hβ)
  have hZ_nn : 0 ≤ Z_lam (sigmaShiftDelta T lam σ β * Real.log (T ^ β)) :=
    Z_lam_nonneg (lt_of_lt_of_le hlam (lam_le_sigmaShiftDelta_mul_log (by linarith) hlam hσ_pos.le hβ))
  have hfac_le : Real.log (u / (2 * Real.pi)) / Real.log (T ^ β) + 6 ≤ 1 / β + 6 := by
    have hdiv : Real.log (u / (2 * Real.pi)) / Real.log (T ^ β) ≤ 1 / β := by
      rw [hlog_x_eq, div_le_div_iff₀ (mul_pos hβ hlogT) hβ]
      nlinarith
    linarith
  have hbfh_err : (Real.log (u / (2 * Real.pi)) / Real.log (T ^ β) + 6) *
      Z_lam (sigmaShiftDelta T lam σ β * Real.log (T ^ β)) ≤ Z_lam lam / β + 6 * Z_lam lam := by
    have hlog_u_nn : 0 ≤ Real.log (u / (2 * Real.pi)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
    have hmul := mul_le_mul hfac_le hZ_le hZ_nn (by positivity)
    linarith [show (1 / β + 6) * Z_lam lam = Z_lam lam / β + 6 * Z_lam lam by ring]
  have hnorm_σ : 0 < ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hσ_pos (by linarith))
  have hnorm_δ : 0 < ‖riemannZeta (((1 / 2 + sigmaShiftDelta T lam σ β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH (by linarith [hδ_eq]) (by linarith))
  have hW_split : W_delta σ u =
      Real.log (‖riemannZeta (((1 / 2 + (σ + δ_r) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) +
      W_delta (sigmaShiftDelta T lam σ β) u := by
    rw [hδ_eq]; unfold W_delta
    rw [Real.log_div hnorm_δ.ne' hnorm_σ.ne', Real.log_inv, Real.log_inv]; ring
  have hC2_eq : C2OptLam (40 * C_roof * M₀) lam / β =
      (40 * C_roof * M₀) / (2 * Real.pi) * lam / β + Z_lam lam / β := by
    rw [C2OptLam_eq_Z_lam _ hlam, add_div]
  linarith [hW_split, hratio, hshift_le, hbfh, hbfh_err, hC2_eq]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `sigmaShiftDelta` positivity and `general_roof_ibp_hadamard_bound` existence. -/
example :
    0 < sigmaShiftDelta 10000 1 (1 / 10) (1 / 4) ∧ (∃ C_rf : ℝ, 0 < C_rf) := by
  obtain ⟨C_rf, hC, _⟩ := general_roof_ibp_hadamard_bound
  exact ⟨sigmaShiftDelta_pos (by norm_num) one_pos (by norm_num) (by norm_num), ⟨C_rf, hC⟩⟩

end BallotBessel.TopSliver
