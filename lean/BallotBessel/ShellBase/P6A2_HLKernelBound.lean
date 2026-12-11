/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P6A_VitaliBoxExcision
import MultiscaleBulk.Bulk.ShiftKernelIBP
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (Part I, `companion-result` Thm. 1) — Radial-Decreasing HL Hadamard Shift-Kernel Bound

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge structures):
Proves the radial-decreasing Hardy–Littlewood kernel summation bound on the surviving bulk `G(λ)`:
1. `hl_hadamard_kernel_sum_le`: for ANY finite bad zero set `E : Finset ℝ` with arbitrary
   multiplicities `m : ℝ → ℕ` (`∀ γ ∈ E, 1 ≤ m γ`, zero spacing/simplicity assumptions!), any
   `u` with `¬ hlExceeds E m τ u` (`τ > 0`), and ALL `α ≥ 0, Δ > 0`:
   `∑_{γ ∈ E} m(γ) * (1/2) log (((α + Δ)² + (u - γ)²) / (α² + (u - γ)²)) ≤ τ * π * Δ`.
2. `hl_hadamard_kernel_sum_le_LT`: specializing to `τ = lam * L_T T / (2π)` gives
   `≤ (lam / 2) * Δ * L_T T = π * lam * b` (`b = Δ L_T T / (2π)`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Real Finset MeasureTheory Set Filter Topology
open MultiscaleBulk.Bulk

namespace BallotBessel.ShellBase

noncomputable section

private lemma hl_hadamard_kernel_sum_le_pos (E : Finset ℝ) (m : ℝ → ℕ) {τ u α Δ : ℝ}
    (hτ : 0 < τ) (hgood : ¬ hlExceeds E m τ u) (hα : 0 < α) (hΔ : 0 < Δ) :
    (∑ γ ∈ E, (m γ : ℝ) *
      ((1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)))) ≤
      τ * Real.pi * Δ := by
  set b : ℝ := Δ / α
  have hb : 0 ≤ b := by positivity
  have h1b : 1 + b = (α + Δ) / α := by dsimp only [b]; field_simp [hα.ne']
  let R : ℝ := (∑ γ ∈ E, |u - γ| / α) + 1
  have hR_pos : 0 < R := by
    dsimp only [R]
    have hnn : 0 ≤ ∑ γ ∈ E, |u - γ| / α := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hR_ge : ∀ γ ∈ E, |u - γ| / α ≤ R := fun γ hγ => by
    have h1 := Finset.single_le_sum (f := fun x => |u - x| / α) (fun _ _ => by positivity) hγ
    linarith
  have hrew_term : ∀ γ ∈ E,
      (1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) =
        shiftKernel b R +
          ∫ v in Set.Ioc 0 R,
            (if |u - γ| / α ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv b v := by
    intro γ hγ
    have hkeq : (1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) =
        shiftKernel b (|u - γ| / α) := by
      unfold shiftKernel
      rw [h1b, div_pow, div_pow, sq_abs]
      congr 2
      field_simp [hα.ne']
    rw [hkeq]
    set v₀ : ℝ := |u - γ| / α
    have hv₀_nn : 0 ≤ v₀ := by positivity
    have hv₀_le : v₀ ≤ R := hR_ge γ hγ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v => -shiftKernel b v) (f' := shiftKernelNegDeriv b) (a := v₀) (b := R)
      (fun v _ => by have hd := (hasDerivAt_shiftKernel hb v).neg; rwa [neg_neg] at hd)
      ((continuous_shiftKernelNegDeriv hb).intervalIntegrable v₀ R)
    rw [intervalIntegral.integral_of_le hv₀_le] at hftc
    have hind : ∫ v in Set.Ioc 0 R, (if v₀ ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv b v =
        ∫ v in Set.Ioc v₀ R, shiftKernelNegDeriv b v := by
      have hsub : Set.Ioc v₀ R ⊆ Set.Ioc 0 R := fun x hx => ⟨lt_of_le_of_lt hv₀_nn hx.1, hx.2⟩
      have h1 : ∫ x in Set.Ioc 0 R, (Set.Ioc v₀ R).indicator (shiftKernelNegDeriv b) x =
          ∫ x in Set.Ioc v₀ R, shiftKernelNegDeriv b x := by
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
  have hint_term : ∀ γ ∈ E, IntegrableOn
      (fun v : ℝ => (m γ : ℝ) * ((if |u - γ| / α ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv b v))
      (Set.Ioc 0 R) := fun γ _ => by
    have hbase : IntegrableOn (shiftKernelNegDeriv b) (Set.Ioc 0 R) :=
      (continuous_shiftKernelNegDeriv hb).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Set.Ioc_subset_Icc_self
    have hmeas : Measurable (fun v : ℝ => if |u - γ| / α ≤ v then (1 : ℝ) else (0 : ℝ)) :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    refine (hbase.const_mul (m γ : ℝ)).mono'
      ((measurable_const.mul (hmeas.mul (continuous_shiftKernelNegDeriv hb).measurable)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => ?_)
    have hnd : 0 ≤ shiftKernelNegDeriv b v := shiftKernelNegDeriv_nonneg hb hv.1.le
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg, Nat.cast_nonneg, hnd, mul_nonneg]
  have hsum_eq : (∑ γ ∈ E, (m γ : ℝ) *
      ((1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)))) =
      totalBadMass E m * shiftKernel b R +
        ∫ v in Set.Ioc 0 R,
          (∑ γ ∈ E, (m γ : ℝ) * (if |u - γ| / α ≤ v then (1 : ℝ) else 0)) * shiftKernelNegDeriv b v := by
    calc ∑ γ ∈ E, (m γ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)))
        = ∑ γ ∈ E, ((m γ : ℝ) * shiftKernel b R +
            ∫ v in Set.Ioc 0 R,
              (m γ : ℝ) * ((if |u - γ| / α ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv b v)) := by
          refine Finset.sum_congr rfl fun γ hγ => ?_
          rw [hrew_term γ hγ, mul_add, ← MeasureTheory.integral_const_mul]
      _ = (∑ γ ∈ E, (m γ : ℝ) * shiftKernel b R) +
          ∑ γ ∈ E, ∫ v in Set.Ioc 0 R,
            (m γ : ℝ) * ((if |u - γ| / α ≤ v then (1 : ℝ) else 0) * shiftKernelNegDeriv b v) :=
          Finset.sum_add_distrib
      _ = totalBadMass E m * shiftKernel b R +
          ∫ v in Set.Ioc 0 R,
            (∑ γ ∈ E, (m γ : ℝ) * (if |u - γ| / α ≤ v then (1 : ℝ) else 0)) * shiftKernelNegDeriv b v := by
          rw [← Finset.sum_mul, ← MeasureTheory.integral_finsetSum E hint_term]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => by ring
  have hinner_le : ∀ v ∈ Set.Ioc 0 R,
      (∑ γ ∈ E, (m γ : ℝ) * (if |u - γ| / α ≤ v then (1 : ℝ) else 0)) * shiftKernelNegDeriv b v ≤
        (2 * τ * α * v) * shiftKernelNegDeriv b v := by
    intro v hv
    have hv_pos : 0 < v := hv.1
    have hsum_eq_bm : ∑ γ ∈ E, (m γ : ℝ) * (if |u - γ| / α ≤ v then (1 : ℝ) else 0) =
        badMass E m (u - v * α) (u + v * α) := by
      unfold badMass
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have hiff : |u - γ| / α ≤ v ↔ u - v * α ≤ γ ∧ γ ≤ u + v * α := by
        rw [div_le_iff₀ hα, abs_le]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      by_cases h : |u - γ| / α ≤ v
      · have h' := hiff.mp h; simp only [h, h', and_self, ↓reduceIte, mul_one]
      · have hnot : ¬ (u - v * α ≤ γ ∧ γ ≤ u + v * α) := fun h' => h (hiff.mpr h')
        simp only [h, hnot, ↓reduceIte, mul_zero]
    have hbm_le : badMass E m (u - v * α) (u + v * α) ≤ 2 * τ * (v * α) := by
      by_contra hgt; push Not at hgt
      exact hgood ⟨v * α, mul_pos hv_pos hα, hgt⟩
    rw [hsum_eq_bm]
    exact mul_le_mul_of_nonneg_right (by linarith) (shiftKernelNegDeriv_nonneg hb hv_pos.le)
  have hbm_R : totalBadMass E m ≤ 2 * τ * (R * α) := by
    have heq : totalBadMass E m = badMass E m (u - R * α) (u + R * α) := by
      unfold totalBadMass badMass
      congr 1; ext γ
      simp only [Finset.mem_filter, iff_self_and]
      intro hγ
      have h1 : |u - γ| ≤ R * α := (div_le_iff₀ hα).mp (hR_ge γ hγ)
      exact ⟨by linarith [(abs_le.mp h1).2], by linarith [(abs_le.mp h1).1]⟩
    rw [heq]
    by_contra hgt; push Not at hgt
    exact hgood ⟨R * α, mul_pos hR_pos hα, hgt⟩
  have hint_lhs : IntegrableOn
      (fun v => (∑ γ ∈ E, (m γ : ℝ) * (if |u - γ| / α ≤ v then (1 : ℝ) else 0)) * shiftKernelNegDeriv b v)
      (Set.Ioc 0 R) := by
    have h1 := MeasureTheory.integrable_finsetSum E hint_term
    refine h1.congr (ae_of_all _ fun v => ?_)
    dsimp only
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hint_rhs : IntegrableOn (fun v => (2 * τ * α * v) * shiftKernelNegDeriv b v) (Set.Ioc 0 R) :=
    ((continuous_const.mul continuous_id).mul (continuous_shiftKernelNegDeriv hb)).continuousOn
      |>.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  have hint_mono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hinner_le
  have hibp : ∫ v in (0 : ℝ)..R, v * shiftKernelNegDeriv b v =
      (∫ v in (0 : ℝ)..R, shiftKernel b v) - R * shiftKernel b R := by
    have hd : ∀ v ∈ Set.uIcc 0 R,
        HasDerivAt (fun x => x * shiftKernel b x)
          (shiftKernel b v - v * shiftKernelNegDeriv b v) v := fun v _ => by
      have hp := (hasDerivAt_id' v).mul (hasDerivAt_shiftKernel hb v)
      exact hp.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_shiftKernel hb).intervalIntegrable (μ := volume) 0 R).sub
        ((continuous_id.mul (continuous_shiftKernelNegDeriv hb)).intervalIntegrable (μ := volume) 0 R))
    have hsub := intervalIntegral.integral_sub
      ((continuous_shiftKernel hb).intervalIntegrable (μ := volume) 0 R)
      ((continuous_id.mul (continuous_shiftKernelNegDeriv hb)).intervalIntegrable (μ := volume) 0 R)
    dsimp only [Pi.mul_apply, id_eq] at hsub
    linarith [show (0 : ℝ) * shiftKernel b 0 = 0 by ring]
  have hrhs_eval : ∫ v in Set.Ioc 0 R, (2 * τ * α * v) * shiftKernelNegDeriv b v =
      2 * τ * α * ((∫ v in (0 : ℝ)..R, shiftKernel b v) - R * shiftKernel b R) := by
    rw [← intervalIntegral.integral_of_le hR_pos.le]
    have hrew : (fun v => (2 * τ * α * v) * shiftKernelNegDeriv b v) =
        fun v => (2 * τ * α) * (v * shiftKernelNegDeriv b v) := by funext v; ring
    rw [hrew, intervalIntegral.integral_const_mul, hibp]
  have hker_int := integral_shiftKernel_le_half_pi_mul hb hR_pos.le
  have hpi_eq : 2 * τ * α * ((Real.pi / 2) * b) = τ * Real.pi * Δ := by
    dsimp only [b]; field_simp [hα.ne']
  have htop : totalBadMass E m * shiftKernel b R ≤ 2 * τ * α * (R * shiftKernel b R) := by
    have hsk_nn : 0 ≤ shiftKernel b R := shiftKernel_nonneg hb R
    nlinarith
  have hint_le_pi : 2 * τ * α * (∫ v in (0 : ℝ)..R, shiftKernel b v) ≤ τ * Real.pi * Δ := by
    rw [← hpi_eq]
    exact mul_le_mul_of_nonneg_left hker_int (by positivity)
  rw [hsum_eq]
  linarith [hint_mono, hrhs_eval, htop, hint_le_pi]

/-- **Hardy–Littlewood Hadamard Shift-Kernel Summation Bound (`companion-result` Thm. 1(1), ALL `α ≥ 0`):**
For any finite bad zero set `E : Finset ℝ` with multiplicities `m : ℝ → ℕ` (`∀ γ ∈ E, 1 ≤ m γ`),
`u ∈ ℝ` with `¬ hlExceeds E m τ u` (`τ > 0`), and ALL `α ≥ 0`, `Δ > 0`:
`∑_{γ ∈ E} m(γ) * (1/2) log (((α + Δ)² + (u - γ)²) / (α² + (u - γ)²)) ≤ τ * π * Δ`. -/
theorem hl_hadamard_kernel_sum_le (E : Finset ℝ) (m : ℝ → ℕ)
    (hm : ∀ γ ∈ E, 1 ≤ m γ) {τ u α Δ : ℝ}
    (hτ : 0 < τ) (hgood : ¬ hlExceeds E m τ u) (hα : 0 ≤ α) (hΔ : 0 < Δ) :
    (∑ γ ∈ E, (m γ : ℝ) *
      ((1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)))) ≤
      τ * Real.pi * Δ := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hcont : ContinuousAt (fun a : ℝ => ∑ γ ∈ E, (m γ : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((a + Δ) ^ 2 + (u - γ) ^ 2) / (a ^ 2 + (u - γ) ^ 2)))) 0 := by
      have hterm : ∀ γ ∈ E, ContinuousAt (fun a : ℝ => (m γ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((a + Δ) ^ 2 + (u - γ) ^ 2) / (a ^ 2 + (u - γ) ^ 2)))) 0 := by
        intro γ hγ
        have hsep := hl_good_separation hτ hgood hγ
        have hm1 : (1 : ℝ) ≤ (m γ : ℝ) := by exact_mod_cast hm γ hγ
        have hug_pos : 0 < |u - γ| := lt_of_lt_of_le (by positivity : 0 < 1 / (2 * τ))
          (le_trans (div_le_div_of_nonneg_right hm1 (by positivity)) hsep)
        have hsq_pos : 0 < (u - γ) ^ 2 := by rw [← sq_abs]; positivity
        have hnum_ne : ((0 : ℝ) + Δ) ^ 2 + (u - γ) ^ 2 ≠ 0 :=
          (by positivity : 0 < (0 + Δ) ^ 2 + (u - γ) ^ 2).ne'
        have hden_ne : (0 : ℝ) ^ 2 + (u - γ) ^ 2 ≠ 0 := by linarith
        refine continuousAt_const.mul (continuousAt_const.mul (ContinuousAt.log ?_ (div_ne_zero hnum_ne hden_ne)))
        exact (((continuousAt_id.add continuousAt_const).pow 2).add continuousAt_const).div
          ((continuousAt_id.pow 2).add continuousAt_const) hden_ne
      have hsum_cont : ∀ (F : Finset ℝ), (∀ γ ∈ F, ContinuousAt (fun a : ℝ => (m γ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((a + Δ) ^ 2 + (u - γ) ^ 2) / (a ^ 2 + (u - γ) ^ 2)))) 0) →
          ContinuousAt (fun a : ℝ => ∑ γ ∈ F, (m γ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((a + Δ) ^ 2 + (u - γ) ^ 2) / (a ^ 2 + (u - γ) ^ 2)))) 0 := by
        intro F
        induction F using Finset.induction_on with
        | empty => intro _; simpa using continuousAt_const
        | insert γ s hγs ih =>
          intro hF
          have h1 := hF γ (Finset.mem_insert_self γ s)
          have h2 := ih fun x hx => hF x (Finset.mem_insert_of_mem hx)
          simp_rw [Finset.sum_insert hγs]
          exact h1.add h2
      exact hsum_cont E hterm
    have htend : Tendsto (fun a : ℝ => ∑ γ ∈ E, (m γ : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((a + Δ) ^ 2 + (u - γ) ^ 2) / (a ^ 2 + (u - γ) ^ 2))))
        (𝓝[>] 0) (𝓝 (∑ γ ∈ E, (m γ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((0 + Δ) ^ 2 + (u - γ) ^ 2) / (0 ^ 2 + (u - γ) ^ 2))))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend (by
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact hl_hadamard_kernel_sum_le_pos E m hτ hgood ha hΔ)
  · exact hl_hadamard_kernel_sum_le_pos E m hτ hgood hα_pos hΔ

/-- Specialization of `hl_hadamard_kernel_sum_le` to `τ = lam * L_T T / (2π)`:
`∑_{γ ∈ E} m(γ) * (1/2) log (((α + Δ)² + (u - γ)²) / (α² + (u - γ)²)) ≤ (lam / 2) * Δ * L_T T`. -/
theorem hl_hadamard_kernel_sum_le_LT (E : Finset ℝ) (m : ℝ → ℕ)
    (hm : ∀ γ ∈ E, 1 ≤ m γ) {T lam u α Δ : ℝ}
    (hT : 2 * Real.pi < T) (hlam : 0 < lam)
    (hu : u ∉ hlBadSet E m T lam) (hα : 0 ≤ α) (hΔ : 0 < Δ) :
    (∑ γ ∈ E, (m γ : ℝ) *
      ((1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)))) ≤
      (lam / 2) * Δ * L_T T := by
  have hLT : 0 < L_T T := L_T_pos hT
  have hτ : 0 < lam * L_T T / (2 * Real.pi) := by positivity
  have h := hl_hadamard_kernel_sum_le E m hm hτ hu hα hΔ
  have heq : (lam * L_T T / (2 * Real.pi)) * Real.pi * Δ = (lam / 2) * Δ * L_T T := by
    field_simp [Real.pi_pos.ne']
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: radial-decreasing HL kernel bound on the empty exceptional set `E = ∅`. -/
example :
    (∑ γ ∈ (∅ : Finset ℝ), ((1 : ℕ) : ℝ) *
      ((1 / 2 : ℝ) * Real.log (((1 + 2 : ℝ) ^ 2 + (10 - γ) ^ 2) / ((1 : ℝ) ^ 2 + (10 - γ) ^ 2)))) ≤
      1 * Real.pi * 2 :=
  hl_hadamard_kernel_sum_le ∅ (fun _ => 1) (by simp) one_pos
    (by rintro ⟨r, hr, h⟩; unfold badMass at h; simp at h; linarith) (by norm_num) (by norm_num)

end BallotBessel.ShellBase
