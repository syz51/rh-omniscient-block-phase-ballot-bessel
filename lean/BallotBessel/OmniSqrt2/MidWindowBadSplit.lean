/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MidWindowBadEvents
import BallotBessel.OmniSqrt2.MidWindowExtremeCrush
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Measurable Good+Bad Split of `omniLaplaceMid`
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1.SubharmonicDisk
  (continuousOn_zeta_inv_rpow_rectC riemannZeta_ne_zero_of_re_gt_half)
open MicroWindow.SeamC (primeSet primeIoc c_primeSq)

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma measurable_primeSet_sum (T₀ : ℝ) (f : ℝ → ℕ → ℝ) (hf : ∀ p, Measurable (fun s => f s p))
    (M_x : ℝ) (hM : ∀ s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀), bfhCutoff T₀ s ≤ M_x) :
    Measurable (fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
      ∑ p ∈ primeSet (bfhCutoff T₀ s), f s p else 0) := by
  have heq : (fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then ∑ p ∈ primeSet (bfhCutoff T₀ s), f s p else 0) =
      fun s => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
        ∑ p ∈ primeSet M_x, if (p : ℝ) ≤ bfhCutoff T₀ s then f s p else 0 else 0 := by
    ext s; split_ifs with hs
    · have hsub : primeSet (bfhCutoff T₀ s) ⊆ primeSet M_x := fun p hp => by
        have h1 := Finset.mem_filter.mp hp; have h2 := Finset.mem_Icc.mp h1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.1, h2.2.trans (Nat.floor_mono (hM s hs))⟩, h1.2⟩
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [Finset.mem_filter, primeSet, Finset.mem_Icc]
      constructor
      · intro h; refine ⟨⟨⟨h.1.1, h.1.2.trans (Nat.floor_mono (hM s hs))⟩, h.2⟩,
          (Nat.cast_le.mpr h.1.2).trans (Nat.floor_le (by unfold bfhCutoff; positivity))⟩
      · rintro ⟨⟨⟨h2, _⟩, hpr⟩, hle⟩; exact ⟨⟨h2, Nat.le_floor hle⟩, hpr⟩
    · rfl
  rw [heq]
  have hcut_m : Measurable (bfhCutoff T₀) := by unfold bfhCutoff bfhLogCutoff; fun_prop
  exact Measurable.ite measurableSet_Icc
    (Finset.measurable_sum _ fun p _ => Measurable.ite (measurableSet_le measurable_const hcut_m) (hf p) measurable_const)
    measurable_const


private lemma measurable_b_delta_bfh (T₀ : ℝ) (n : ℕ) :
    Measurable (fun s : ℝ =>
      if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
        MicroWindow.SeamC.b_delta n (bfhCutoff T₀ s) (Real.exp (-s))
      else 0) := by
  unfold MicroWindow.SeamC.b_delta MicroWindow.SeamC.a_delta
    MicroWindow.SeamC.g_lambda
  have hcut_m : Measurable (bfhCutoff T₀) := by unfold bfhCutoff bfhLogCutoff; fun_prop
  have hlogc_m : Measurable (fun s : ℝ => Real.log (bfhCutoff T₀ s)) := Real.measurable_log.comp hcut_m
  let lam : ℝ → ℝ := fun s => Real.exp (-s) * Real.log (bfhCutoff T₀ s)
  let u : ℝ → ℝ := fun s => Real.log (n : ℝ) / Real.log (bfhCutoff T₀ s)
  let cond : ℝ → Prop := fun s => s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) ∧ 2 ≤ n ∧ (n : ℝ) ≤ bfhCutoff T₀ s
  have hcond_m : MeasurableSet {s : ℝ | cond s} :=
    measurableSet_Icc.inter ((MeasurableSet.const _).inter (measurableSet_le measurable_const hcut_m))
  have htsum_m : Measurable (fun s : ℝ => if cond s then ∑' j : ℕ, HardGapBarrier1.w_lambda_term (lam s) (u s) j else 0) := by
    refine measurable_of_tendsto_metrizable (f := fun N s =>
      if cond s then ∑ j ∈ Finset.range N, HardGapBarrier1.w_lambda_term (lam s) (u s) j else 0)
      (fun N => Measurable.ite hcond_m (Finset.measurable_sum _ fun j _ => by
        unfold HardGapBarrier1.w_lambda_term lam u bfhCutoff bfhLogCutoff
        fun_prop) measurable_const)
      (tendsto_pi_nhds.mpr fun s => ?_)
    by_cases hs : cond s
    · simp only [hs, ↓reduceIte]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs.2.1
      have hx_gt1 : 1 < bfhCutoff T₀ s := by linarith [hs.2.2]
      have hlogx_pos : 0 < Real.log (bfhCutoff T₀ s) := Real.log_pos hx_gt1
      have hlam_pos : 0 < lam s := mul_pos (Real.exp_pos _) hlogx_pos
      have hu0 : 0 < u s := div_pos (Real.log_pos (by linarith)) hlogx_pos
      have hu1 : u s ≤ 1 := (div_le_one hlogx_pos).mpr (Real.log_le_log (by linarith) hs.2.2)
      exact (HardGapBarrier1.summable_w_lambda_term hlam_pos hu0 hu1).hasSum.tendsto_sum_nat
    · simp only [hs, ↓reduceIte]; exact tendsto_const_nhds
  have heq : (fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
        -(ArithmeticFunction.vonMangoldt n) *
          (if 2 ≤ n ∧ (n : ℝ) ≤ bfhCutoff T₀ s then
            (u s * ∑' j : ℕ, HardGapBarrier1.w_lambda_term (lam s) (u s) j) / Real.log (n : ℝ) else 0)
        else 0) =
      fun s => -(ArithmeticFunction.vonMangoldt n) *
        ((u s * (if cond s then ∑' j : ℕ, HardGapBarrier1.w_lambda_term (lam s) (u s) j else 0)) / Real.log (n : ℝ)) := by
    ext s; by_cases hs : s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀)
    · by_cases hn : 2 ≤ n ∧ (n : ℝ) ≤ bfhCutoff T₀ s
      · have hc : cond s := ⟨hs, hn⟩; simp [hs, hn, hc]
      · have hc : ¬cond s := fun h => hn h.2; simp [hs, hn, hc]
    · have hc : ¬cond s := fun h => hs h.1; simp [hs, hc]
  rw [heq]
  have hu_m : Measurable u := measurable_const.div hlogc_m
  exact measurable_const.mul ((hu_m.mul htsum_m).div measurable_const)

/-- Exact `Good + Bad` split of `omniLaplaceMid T₀ t` under `RiemannHypothesis`. -/
theorem omniLaplaceMid_eq_good_add_bad (hRH : RiemannHypothesis) {T₀ t : ℝ}
    (h2L3_nn : 0 ≤ 2 * L_3 T₀) (h2L3_le : 2 * L_3 T₀ ≤ L2Prime T₀) (ht : 2 ≤ t) :
    omniLaplaceMid T₀ t = omniLaplaceMidGood T₀ t + omniLaplaceMidBad T₀ t := by
  have hk0_le : (midK0 T₀ : ℝ) ≤ 2 * L_3 T₀ := Nat.floor_le h2L3_nn
  have hk1_ge : L2Prime T₀ ≤ (midK1 T₀ : ℝ) := Nat.le_ceil _
  have hk0_le_k1 : midK0 T₀ ≤ midK1 T₀ := by exact_mod_cast (hk0_le.trans (h2L3_le.trans hk1_ge))
  have hcont_exp : ContinuousOn (fun s : ℝ => Real.exp (zetaField s t - s)) (Set.Icc (2 * L_3 T₀) (L2Prime T₀)) := by
    have hc : ContinuousOn (fun s : ℝ => ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        (Set.Icc (2 * L_3 T₀) (L2Prime T₀)) := by
      have h1 := HardGapBarrier1.SubharmonicDisk.continuousOn_zeta_inv_rpow_rectC hRH
        (a := 1 / 2 + Real.exp (-L2Prime T₀)) (b := 1 / 2 + Real.exp (-(2 * L_3 T₀)))
        (u₁ := t) (u₂ := t) (p := 1 / 2) (by linarith [Real.exp_pos (-L2Prime T₀)]) (by linarith)
      have hre_gt : ∀ s : ℝ, (1 / 2 : ℝ) < (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := fun s => by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
          Complex.ofReal_im, mul_one, sub_self, add_zero]; linarith [Real.exp_pos (-s)]
      have hne1 : ∀ s : ℝ, ((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun s h => by
        have := congrArg Complex.im h
        simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, zero_add, Complex.one_im] at this; linarith
      have hinv : ContinuousOn (fun s : ℝ => (‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * (1 / 2 : ℝ))))⁻¹)
          (Set.Icc (2 * L_3 T₀) (L2Prime T₀)) :=
        (h1.comp (by fun_prop : Continuous fun s : ℝ => (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)).continuousOn
          fun s (hs : s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀)) => by
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
            · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
                Complex.ofReal_im, mul_one, sub_self, add_zero]; linarith [Real.exp_le_exp.mpr (show -L2Prime T₀ ≤ -s by linarith [hs.2])]
            · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
                Complex.ofReal_im, mul_one, sub_self, add_zero]; linarith [Real.exp_le_exp.mpr (show -s ≤ -(2 * L_3 T₀) by linarith [hs.1])]
            · simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                mul_one, mul_zero, zero_add]; linarith
            · simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                mul_one, mul_zero, zero_add]; linarith).inv₀
          fun s _ => (Real.rpow_pos_of_pos (norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half hRH (hre_gt s) (hne1 s))) _).ne'
      refine hinv.congr fun s _ => ?_
      dsimp only
      rw [show -(2 * (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, inv_inv]
    have hlog : ContinuousOn (fun s : ℝ => zetaField s t) (Set.Icc (2 * L_3 T₀) (L2Prime T₀)) := by
      have hre_gt : ∀ s : ℝ, (1 / 2 : ℝ) < (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := fun s => by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
          Complex.ofReal_im, mul_one, sub_self, add_zero]; linarith [Real.exp_pos (-s)]
      have hne1 : ∀ s : ℝ, ((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun s h => by
        have := congrArg Complex.im h
        simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, zero_add, Complex.one_im] at this; linarith
      unfold zetaField MicroWindow.SeamC.W_delta
      exact (hc.inv₀ fun s _ => (norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half hRH (hre_gt s) (hne1 s))).ne').log fun s _ =>
        inv_ne_zero (norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half hRH (hre_gt s) (hne1 s))).ne'
    exact Real.continuous_exp.comp_continuousOn (hlog.sub continuousOn_id)
  set M_x : ℝ := Real.exp (2 * Real.exp (L2Prime T₀) * (max 0 (L_2 T₀) + 1))
  have hcut_le : ∀ s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀), bfhCutoff T₀ s ≤ M_x := fun s hs => by
    unfold bfhCutoff bfhLogCutoff; apply Real.exp_le_exp.mpr
    have h1 : Real.exp s ≤ Real.exp (L2Prime T₀) := Real.exp_le_exp.mpr hs.2
    have h2 : L_2 T₀ - s + 1 ≤ max 0 (L_2 T₀) + 1 := by linarith [le_max_right 0 (L_2 T₀), hs.1]
    have h3 : 2 * Real.exp s * (L_2 T₀ - s + 1) ≤ 2 * Real.exp s * (max 0 (L_2 T₀) + 1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 2 * Real.exp s * (max 0 (L_2 T₀) + 1) ≤ 2 * Real.exp (L2Prime T₀) * (max 0 (L_2 T₀) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [le_max_left 0 (L_2 T₀)])
    linarith
  have hpart : ∀ j ∈ Finset.range (midK T₀),
      ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
          Real.exp (zetaField s t - s) =
      (∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
          if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then 0 else Real.exp (zetaField s t - s)) +
      (∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
          if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then Real.exp (zetaField s t - s) else 0) := fun j _ => by
    set I_j : Set ℝ := Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ))
    have hIj_sub : I_j ⊆ Set.Icc (2 * L_3 T₀) (L2Prime T₀) := fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
    have hint_all : IntegrableOn (fun s => Real.exp (zetaField s t - s)) I_j volume :=
      hcont_exp.integrableOn_Icc.mono_set hIj_sub
    have hmeas_res : Measurable (fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhPrimeRes T₀ s j t else 0) := by
      have h1 := measurable_primeSet_sum T₀
        (fun s p => ((if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
            MicroWindow.SeamC.b_delta p (bfhCutoff T₀ s) (Real.exp (-s)) else 0) *
            (p : ℝ) ^ (-Real.exp (-s)) - bfhWalkCoeff T₀ j p) / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)))
        (fun p => (((measurable_b_delta_bfh T₀ p).mul (measurable_const.pow (Real.measurable_exp.comp measurable_neg).neg)).sub
          measurable_const).div measurable_const |>.mul measurable_const)
        M_x hcut_le
      have heq_res : (fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhPrimeRes T₀ s j t else 0) =
          fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
            ∑ p ∈ primeSet (bfhCutoff T₀ s), ((if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
              MicroWindow.SeamC.b_delta p (bfhCutoff T₀ s) (Real.exp (-s)) else 0) *
              (p : ℝ) ^ (-Real.exp (-s)) - bfhWalkCoeff T₀ j p) / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) else 0 := by
        ext s; split_ifs with hs
        · unfold bfhPrimeRes primeShellPoly bfhResCoeff bfhPrimeCoeff
          exact Finset.sum_congr rfl fun p _ => by simp
        · rfl
      rw [heq_res]; exact h1
    have hmeas_Q : Measurable (fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhSqHighCut T₀ s t else 0) := by
      have heq : (fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhSqHighCut T₀ s t else 0) =
          fun s => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
            ∑ p ∈ primeSet (Real.sqrt M_x),
              if ⌊bfhSqCut T₀⌋₊ < p ∧ (p : ℝ) ≤ Real.sqrt (bfhCutoff T₀ s) then
                (((if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
                  MicroWindow.SeamC.b_delta (p ^ 2) (bfhCutoff T₀ s) (Real.exp (-s)) else 0) *
                  ((p : ℝ) ^ 2) ^ (-Real.exp (-s)) : ℝ) : ℂ) *
                  ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) |>.re else 0 else 0 := by
        ext s; split_ifs with hs
        · unfold bfhSqHighCut c_primeSq; rw [Complex.re_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun p _ => by simp
          ext p; simp only [primeIoc, primeSet, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hgt, hle⟩, hpr⟩
            exact ⟨⟨⟨hpr.two_le, hle.trans (Nat.floor_mono (Real.sqrt_le_sqrt (hcut_le s hs)))⟩, hpr⟩,
              hgt, (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.sqrt_nonneg _))⟩
          · rintro ⟨⟨⟨_, _⟩, hpr⟩, hgt, hle⟩; exact ⟨⟨hgt, Nat.le_floor hle⟩, hpr⟩
        · rfl
      rw [heq]
      have hsq_m : Measurable (fun s : ℝ => Real.sqrt (bfhCutoff T₀ s)) :=
        Real.continuous_sqrt.measurable.comp (by unfold bfhCutoff bfhLogCutoff; fun_prop)
      refine Measurable.ite measurableSet_Icc (Finset.measurable_sum _ fun p _ =>
        Measurable.ite (MeasurableSet.inter (MeasurableSet.const _) (measurableSet_le measurable_const hsq_m)) ?_ measurable_const) measurable_const
      exact Complex.continuous_re.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp ((measurable_b_delta_bfh T₀ (p ^ 2)).mul
          (measurable_const.pow (Real.measurable_exp.comp measurable_neg).neg))).mul measurable_const)
    set E_bad : Set ℝ := {s : ℝ | midResCut T₀ < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhPrimeRes T₀ s j t else 0) ∨
      1 < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhSqHighCut T₀ s t else 0)}
    have hE_meas : MeasurableSet E_bad := by
      have h1 : E_bad = {s : ℝ | midResCut T₀ < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhPrimeRes T₀ s j t else 0)} ∪
          {s : ℝ | 1 < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhSqHighCut T₀ s t else 0)} := rfl
      rw [h1]
      exact (measurableSet_lt measurable_const hmeas_res).union (measurableSet_lt measurable_const hmeas_Q)
    have hint_bad : IntegrableOn (fun s => if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then Real.exp (zetaField s t - s) else 0) I_j volume := by
      have hcongr : Set.EqOn (fun s => if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then Real.exp (zetaField s t - s) else 0)
          (E_bad.indicator fun s => Real.exp (zetaField s t - s)) I_j := fun s hs => by
        have hs' := hIj_sub hs
        by_cases hb : midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
        · have hm : s ∈ E_bad := by simp only [E_bad, Set.mem_ofPred_eq, hs', ↓reduceIte]; exact hb
          dsimp only; rw [Set.indicator_of_mem hm]; simp [hb]
        · have hm : s ∉ E_bad := fun h => by simp only [E_bad, Set.mem_ofPred_eq, hs', ↓reduceIte] at h; exact hb h
          dsimp only; rw [Set.indicator_of_notMem hm]; simp [hb]
      exact (hint_all.indicator hE_meas).congr_fun hcongr.symm measurableSet_Icc
    have hint_good : IntegrableOn (fun s => if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then 0 else Real.exp (zetaField s t - s)) I_j volume := by
      have hcongr : Set.EqOn (fun s => if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then 0 else Real.exp (zetaField s t - s))
          (E_badᶜ.indicator fun s => Real.exp (zetaField s t - s)) I_j := fun s hs => by
        have hs' := hIj_sub hs
        by_cases hb : midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
        · have hm : s ∉ E_badᶜ := fun h => h (by simp only [E_bad, Set.mem_ofPred_eq, hs', ↓reduceIte]; exact hb)
          dsimp only; rw [Set.indicator_of_notMem hm]; simp [hb]
        · have hm : s ∈ E_badᶜ := fun h => by simp only [E_bad, Set.mem_ofPred_eq, hs', ↓reduceIte] at h; exact hb h
          dsimp only; rw [Set.indicator_of_mem hm]; simp [hb]
      exact (hint_all.indicator hE_meas.compl).congr_fun hcongr.symm measurableSet_Icc
    rw [← integral_add hint_good hint_bad]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    split_ifs <;> ring
  -- Partition `[2 L_3 T₀, L2Prime T₀]` into the `midK T₀` consecutive subintervals `I_j`
  have hsum_part : ∫ s in Set.Icc (2 * L_3 T₀) (L2Prime T₀), Real.exp (zetaField s t - s) =
      ∑ j ∈ Finset.range (midK T₀),
        ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
          Real.exp (zetaField s t - s) := by
    have hio : ∀ a b : ℝ, ∫ s in Set.Icc a b, Real.exp (zetaField s t - s) = ∫ s in Set.Ioc a b, Real.exp (zetaField s t - s) :=
      fun _ _ => MeasureTheory.integral_Icc_eq_integral_Ioc
    simp_rw [hio]
    have hdisj : Set.PairwiseDisjoint (Finset.range (midK T₀) : Set ℕ) (fun j =>
        Set.Ioc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ))) := by
      intro j₁ _ j₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro s h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((midK0 T₀ + j₁ + 1 : ℕ) : ℝ) ≤ ((midK0 T₀ + j₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : midK0 T₀ + j₁ + 1 ≤ midK0 T₀ + j₂)
        linarith [h1.2, min_le_right (L2Prime T₀) ((midK0 T₀ + j₁ + 1 : ℕ) : ℝ), h2.1, le_max_right (2 * L_3 T₀) ((midK0 T₀ + j₂ : ℕ) : ℝ)]
      · have hle : ((midK0 T₀ + j₂ + 1 : ℕ) : ℝ) ≤ ((midK0 T₀ + j₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : midK0 T₀ + j₂ + 1 ≤ midK0 T₀ + j₁)
        linarith [h2.2, min_le_right (L2Prime T₀) ((midK0 T₀ + j₂ + 1 : ℕ) : ℝ), h1.1, le_max_right (2 * L_3 T₀) ((midK0 T₀ + j₁ : ℕ) : ℝ)]
    have hunion : (⋃ j ∈ Finset.range (midK T₀),
        Set.Ioc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ))) =
        Set.Ioc (2 * L_3 T₀) (L2Prime T₀) := by
      ext s; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ioc, max_lt_iff, le_min_iff]
      constructor
      · rintro ⟨_, _, ⟨h1, _⟩, ⟨h2, _⟩⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hs_pos : 0 < s := lt_of_le_of_lt h2L3_nn h1
        set n : ℕ := ⌈s⌉₊ - 1
        have hceil_pos : 1 ≤ ⌈s⌉₊ := Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.le_ceil s; rw [h0, Nat.cast_zero] at this; linarith)
        have hn_lt : (n : ℝ) < s := by
          have : (n : ℝ) = (⌈s⌉₊ : ℝ) - 1 := by dsimp only [n]; exact Nat.cast_sub hceil_pos
          rw [this]; exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hs_pos.le)
        have hs_le_n1 : s ≤ ((n + 1 : ℕ) : ℝ) := by
          have : n + 1 = ⌈s⌉₊ := Nat.sub_add_cancel hceil_pos
          rw [this]; exact Nat.le_ceil s
        have hk0_le_n : midK0 T₀ ≤ n := by
          have : (midK0 T₀ : ℝ) < (⌈s⌉₊ : ℝ) := lt_of_le_of_lt hk0_le (lt_of_lt_of_le h1 (Nat.le_ceil s))
          have hlt_nat : midK0 T₀ < ⌈s⌉₊ := by exact_mod_cast this
          omega
        have hn_lt_k1 : n < midK1 T₀ := by exact_mod_cast (lt_of_lt_of_le hn_lt (h2.trans hk1_ge))
        refine ⟨n - midK0 T₀, by unfold midK; omega, ⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
        · have : midK0 T₀ + (n - midK0 T₀) = n := Nat.add_sub_cancel' hk0_le_n
          rw [this]; exact hn_lt
        · have : midK0 T₀ + (n - midK0 T₀) + 1 = n + 1 := by omega
          rw [this]; exact hs_le_n1
    rw [← hunion, integral_biUnion_finset (Finset.range (midK T₀)) (fun _ _ => measurableSet_Ioc) hdisj
      (fun j _ => hcont_exp.integrableOn_Icc.mono_set (fun s hs => ⟨(le_max_left _ _).trans hs.1.le, hs.2.trans (min_le_left _ _)⟩))]
  unfold omniLaplaceMid omniLaplaceSeg omniLaplaceMidGood omniLaplaceMidBad
  rw [intervalIntegral.integral_of_le h2L3_le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    hsum_part, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hpart

/-- `IntegrableOn` of the squared bad-sliver integrand and Cauchy–Schwarz bound over `j < K` and `I_j`. -/
theorem omniLaplaceMidBad_sq_le_sum_integral (hRH : RiemannHypothesis) {T₀ t : ℝ}
    (h2L3_nn : 0 ≤ 2 * L_3 T₀) (_h2L3_le : 2 * L_3 T₀ ≤ L2Prime T₀) (ht : 2 ≤ t) :
    (∀ j ∈ Finset.range (midK T₀),
      IntegrableOn (fun s => (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
        then Real.exp (zetaField s t - s) else 0) ^ 2)
        (Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ))) volume) ∧
    (omniLaplaceMidBad T₀ t) ^ 2 ≤
      (midK T₀ : ℝ) * ∑ j ∈ Finset.range (midK T₀),
        ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
          (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
            then Real.exp (zetaField s t - s) else 0) ^ 2 := by
  have hcont_exp : ContinuousOn (fun s : ℝ => Real.exp (zetaField s t - s)) (Set.Icc (2 * L_3 T₀) (L2Prime T₀)) := by
    have hc : ContinuousOn (fun s : ℝ => ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        (Set.Icc (2 * L_3 T₀) (L2Prime T₀)) := by
      have h1 := HardGapBarrier1.SubharmonicDisk.continuousOn_zeta_inv_rpow_rectC hRH
        (a := 1 / 2 + Real.exp (-L2Prime T₀)) (b := 1 / 2 + Real.exp (-(2 * L_3 T₀)))
        (u₁ := t) (u₂ := t) (p := 1 / 2) (by linarith [Real.exp_pos (-L2Prime T₀)]) (by linarith)
      have hre_gt : ∀ s : ℝ, (1 / 2 : ℝ) < (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := fun s => by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
          Complex.ofReal_im, mul_one, sub_self, add_zero]; linarith [Real.exp_pos (-s)]
      have hne1 : ∀ s : ℝ, ((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun s h => by
        have := congrArg Complex.im h
        simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, zero_add, Complex.one_im] at this; linarith
      have hinv : ContinuousOn (fun s : ℝ => (‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * (1 / 2 : ℝ))))⁻¹)
          (Set.Icc (2 * L_3 T₀) (L2Prime T₀)) :=
        (h1.comp (by fun_prop : Continuous fun s : ℝ => (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)).continuousOn
          fun s (hs : s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀)) => by
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
            · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
                Complex.ofReal_im, mul_one, sub_self, add_zero]; linarith [Real.exp_le_exp.mpr (show -L2Prime T₀ ≤ -s by linarith [hs.2])]
            · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
                Complex.ofReal_im, mul_one, sub_self, add_zero]; linarith [Real.exp_le_exp.mpr (show -s ≤ -(2 * L_3 T₀) by linarith [hs.1])]
            · simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                mul_one, mul_zero, zero_add]; linarith
            · simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                mul_one, mul_zero, zero_add]; linarith).inv₀
          fun s _ => (Real.rpow_pos_of_pos (norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half hRH (hre_gt s) (hne1 s))) _).ne'
      refine hinv.congr fun s _ => ?_
      dsimp only
      rw [show -(2 * (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, inv_inv]
    have hlog : ContinuousOn (fun s : ℝ => zetaField s t) (Set.Icc (2 * L_3 T₀) (L2Prime T₀)) := by
      have hre_gt : ∀ s : ℝ, (1 / 2 : ℝ) < (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := fun s => by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
          Complex.ofReal_im, mul_one, sub_self, add_zero]; linarith [Real.exp_pos (-s)]
      have hne1 : ∀ s : ℝ, ((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun s h => by
        have := congrArg Complex.im h
        simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, zero_add, Complex.one_im] at this; linarith
      unfold zetaField MicroWindow.SeamC.W_delta
      exact (hc.inv₀ fun s _ => (norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half hRH (hre_gt s) (hne1 s))).ne').log fun s _ =>
        inv_ne_zero (norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half hRH (hre_gt s) (hne1 s))).ne'
    exact Real.continuous_exp.comp_continuousOn (hlog.sub continuousOn_id)
  set M_x : ℝ := Real.exp (2 * Real.exp (L2Prime T₀) * (max 0 (L_2 T₀) + 1))
  have hcut_le : ∀ s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀), bfhCutoff T₀ s ≤ M_x := fun s hs => by
    unfold bfhCutoff bfhLogCutoff; apply Real.exp_le_exp.mpr
    have h1 : Real.exp s ≤ Real.exp (L2Prime T₀) := Real.exp_le_exp.mpr hs.2
    have h2 : L_2 T₀ - s + 1 ≤ max 0 (L_2 T₀) + 1 := by linarith [le_max_right 0 (L_2 T₀), hs.1]
    have h3 : 2 * Real.exp s * (L_2 T₀ - s + 1) ≤ 2 * Real.exp s * (max 0 (L_2 T₀) + 1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 2 * Real.exp s * (max 0 (L_2 T₀) + 1) ≤ 2 * Real.exp (L2Prime T₀) * (max 0 (L_2 T₀) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [le_max_left 0 (L_2 T₀)])
    linarith
  have hmeas_E : ∀ j : ℕ, MeasurableSet {s : ℝ |
      midResCut T₀ < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhPrimeRes T₀ s j t else 0) ∨
      1 < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhSqHighCut T₀ s t else 0)} := fun j => by
    have hmeas_res : Measurable (fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhPrimeRes T₀ s j t else 0) := by
      have h1 := measurable_primeSet_sum T₀
        (fun s p => ((if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
            MicroWindow.SeamC.b_delta p (bfhCutoff T₀ s) (Real.exp (-s)) else 0) *
            (p : ℝ) ^ (-Real.exp (-s)) - bfhWalkCoeff T₀ j p) / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)))
        (fun p => (((measurable_b_delta_bfh T₀ p).mul (measurable_const.pow (Real.measurable_exp.comp measurable_neg).neg)).sub
          measurable_const).div measurable_const |>.mul measurable_const)
        M_x hcut_le
      have heq_res : (fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhPrimeRes T₀ s j t else 0) =
          fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
            ∑ p ∈ primeSet (bfhCutoff T₀ s), ((if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
              MicroWindow.SeamC.b_delta p (bfhCutoff T₀ s) (Real.exp (-s)) else 0) *
              (p : ℝ) ^ (-Real.exp (-s)) - bfhWalkCoeff T₀ j p) / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) else 0 := by
        ext s; split_ifs with hs
        · unfold bfhPrimeRes primeShellPoly bfhResCoeff bfhPrimeCoeff
          exact Finset.sum_congr rfl fun p _ => by simp
        · rfl
      rw [heq_res]; exact h1
    have hmeas_Q : Measurable (fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhSqHighCut T₀ s t else 0) := by
      have heq : (fun s : ℝ => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhSqHighCut T₀ s t else 0) =
          fun s => if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
            ∑ p ∈ primeSet (Real.sqrt M_x),
              if ⌊bfhSqCut T₀⌋₊ < p ∧ (p : ℝ) ≤ Real.sqrt (bfhCutoff T₀ s) then
                (((if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then
                  MicroWindow.SeamC.b_delta (p ^ 2) (bfhCutoff T₀ s) (Real.exp (-s)) else 0) *
                  ((p : ℝ) ^ 2) ^ (-Real.exp (-s)) : ℝ) : ℂ) *
                  ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) |>.re else 0 else 0 := by
        ext s; split_ifs with hs
        · unfold bfhSqHighCut c_primeSq; rw [Complex.re_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun p _ => by simp
          ext p; simp only [primeIoc, primeSet, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hgt, hle⟩, hpr⟩
            exact ⟨⟨⟨hpr.two_le, hle.trans (Nat.floor_mono (Real.sqrt_le_sqrt (hcut_le s hs)))⟩, hpr⟩,
              hgt, (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.sqrt_nonneg _))⟩
          · rintro ⟨⟨⟨_, _⟩, hpr⟩, hgt, hle⟩; exact ⟨⟨hgt, Nat.le_floor hle⟩, hpr⟩
        · rfl
      rw [heq]
      have hsq_m : Measurable (fun s : ℝ => Real.sqrt (bfhCutoff T₀ s)) :=
        Real.continuous_sqrt.measurable.comp (by unfold bfhCutoff bfhLogCutoff; fun_prop)
      refine Measurable.ite measurableSet_Icc (Finset.measurable_sum _ fun p _ =>
        Measurable.ite (MeasurableSet.inter (MeasurableSet.const _) (measurableSet_le measurable_const hsq_m)) ?_ measurable_const) measurable_const
      exact Complex.continuous_re.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp ((measurable_b_delta_bfh T₀ (p ^ 2)).mul
          (measurable_const.pow (Real.measurable_exp.comp measurable_neg).neg))).mul measurable_const)
    exact ((measurableSet_lt measurable_const hmeas_res).union (measurableSet_lt measurable_const hmeas_Q) :
      MeasurableSet ({s : ℝ | midResCut T₀ < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhPrimeRes T₀ s j t else 0)} ∪
        {s : ℝ | 1 < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhSqHighCut T₀ s t else 0)}))
  have hint_sq : ∀ j ∈ Finset.range (midK T₀),
      IntegrableOn (fun s => (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
        then Real.exp (zetaField s t - s) else 0) ^ 2)
        (Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ))) volume := fun j _ => by
    set I_j : Set ℝ := Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ))
    have hIj_sub : I_j ⊆ Set.Icc (2 * L_3 T₀) (L2Prime T₀) := fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
    have hint_all2 : IntegrableOn (fun s => (Real.exp (zetaField s t - s)) ^ 2) I_j volume :=
      (hcont_exp.pow 2).integrableOn_Icc.mono_set hIj_sub
    set E_bad : Set ℝ := {s : ℝ | midResCut T₀ < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhPrimeRes T₀ s j t else 0) ∨
      1 < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhSqHighCut T₀ s t else 0)}
    have hcongr : Set.EqOn (fun s => (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
          then Real.exp (zetaField s t - s) else 0) ^ 2)
        (E_bad.indicator fun s => (Real.exp (zetaField s t - s)) ^ 2) I_j := fun s hs => by
      have hs' := hIj_sub hs
      by_cases hb : midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
      · have hm : s ∈ E_bad := by simp only [E_bad, Set.mem_ofPred_eq, hs', ↓reduceIte]; exact hb
        dsimp only; rw [Set.indicator_of_mem hm]; simp [hb]
      · have hm : s ∉ E_bad := fun h => by simp only [E_bad, Set.mem_ofPred_eq, hs', ↓reduceIte] at h; exact hb h
        dsimp only; rw [Set.indicator_of_notMem hm]; simp [hb]
    exact (hint_all2.indicator (hmeas_E j)).congr_fun hcongr.symm measurableSet_Icc
  refine ⟨hint_sq, ?_⟩
  unfold omniLaplaceMidBad
  have hcs_sum : (∑ j ∈ Finset.range (midK T₀),
        ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
          if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then Real.exp (zetaField s t - s) else 0) ^ 2 ≤
      (midK T₀ : ℝ) * ∑ j ∈ Finset.range (midK T₀),
        (∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
          if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then Real.exp (zetaField s t - s) else 0) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (midK T₀)) (f := fun j =>
      ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
        if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then Real.exp (zetaField s t - s) else 0)
    rwa [Finset.card_range] at h
  refine hcs_sum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (Nat.cast_nonneg _))
  set a_j : ℝ := max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)
  set b_j : ℝ := min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)
  set f_j : ℝ → ℝ := fun s => if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then Real.exp (zetaField s t - s) else 0
  have hvol_le : volume.real (Set.Icc a_j b_j) ≤ 1 := by
    by_cases hab : a_j ≤ b_j
    · rw [Real.volume_real_Icc_of_le hab]
      have h1 : ((midK0 T₀ + j : ℕ) : ℝ) ≤ a_j := le_max_right _ _
      have h2 : b_j ≤ ((midK0 T₀ + j + 1 : ℕ) : ℝ) := min_le_right _ _
      push_cast at h1 h2; linarith
    · rw [Set.Icc_eq_empty hab, measureReal_empty]; norm_num
  have hint_f1 : IntegrableOn f_j (Set.Icc a_j b_j) volume := by
    have hIj_sub : Set.Icc a_j b_j ⊆ Set.Icc (2 * L_3 T₀) (L2Prime T₀) := fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
    set E_bad : Set ℝ := {s : ℝ | midResCut T₀ < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhPrimeRes T₀ s j t else 0) ∨
      1 < (if s ∈ Set.Icc (2 * L_3 T₀) (L2Prime T₀) then bfhSqHighCut T₀ s t else 0)}
    have hcongr : Set.EqOn f_j (E_bad.indicator fun s => Real.exp (zetaField s t - s)) (Set.Icc a_j b_j) := fun s hs => by
      have hs' := hIj_sub hs
      by_cases hb : midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t
      · have hm : s ∈ E_bad := by simp only [E_bad, Set.mem_ofPred_eq, hs', ↓reduceIte]; exact hb
        dsimp only [f_j]; rw [Set.indicator_of_mem hm]; simp [hb]
      · have hm : s ∉ E_bad := fun h => by simp only [E_bad, Set.mem_ofPred_eq, hs', ↓reduceIte] at h; exact hb h
        dsimp only [f_j]; rw [Set.indicator_of_notMem hm]; simp [hb]
    exact ((hcont_exp.integrableOn_Icc.mono_set hIj_sub).indicator (hmeas_E j)).congr_fun hcongr.symm measurableSet_Icc
  have hint_f2 : IntegrableOn (fun s => (f_j s) ^ 2) (Set.Icc a_j b_j) volume := hint_sq j hj
  have hcs_int : (∫ s in Set.Icc a_j b_j, f_j s) ^ 2 ≤
      volume.real (Set.Icc a_j b_j) * ∫ s in Set.Icc a_j b_j, (f_j s) ^ 2 := by
    by_cases hI2 : ∫ s in Set.Icc a_j b_j, (f_j s) ^ 2 = 0
    · have h0 : ∫ s in Set.Icc a_j b_j, f_j s = 0 := by
        have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_f2).mp hI2
        exact integral_eq_zero_of_ae (hae.mono fun s hs => sq_eq_zero_iff.mp hs)
      rw [h0, hI2]; norm_num
    · have hI2_pos : 0 < ∫ s in Set.Icc a_j b_j, (f_j s) ^ 2 :=
        lt_of_le_of_ne (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _) (Ne.symm hI2)
      set c : ℝ := (∫ s in Set.Icc a_j b_j, f_j s) / (∫ s in Set.Icc a_j b_j, (f_j s) ^ 2)
      have hquad : 0 ≤ ∫ s in Set.Icc a_j b_j, (1 - c * f_j s) ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
      have hexp : ∫ s in Set.Icc a_j b_j, (1 - c * f_j s) ^ 2 =
          volume.real (Set.Icc a_j b_j) - 2 * c * (∫ s in Set.Icc a_j b_j, f_j s) +
          c ^ 2 * (∫ s in Set.Icc a_j b_j, (f_j s) ^ 2) := by
        have hrew : (fun s => (1 - c * f_j s) ^ 2) = fun s => ((1 : ℝ) + (-2 * c) * f_j s) + (c ^ 2) * (f_j s) ^ 2 := by
          ext s; ring
        rw [hrew, integral_add (f := fun s => (1 : ℝ) + (-2 * c) * f_j s) (g := fun s => (c ^ 2) * (f_j s) ^ 2)
            ((integrableOn_const measure_Icc_lt_top.ne).add (hint_f1.const_mul (-2 * c))) (hint_f2.const_mul (c ^ 2)),
          integral_add (f := fun _ => (1 : ℝ)) (g := fun s => (-2 * c) * f_j s)
            (integrableOn_const measure_Icc_lt_top.ne) (hint_f1.const_mul (-2 * c)),
          setIntegral_const, smul_eq_mul, mul_one, integral_const_mul, integral_const_mul]; ring
      rw [hexp] at hquad
      have hmul : 0 ≤ (volume.real (Set.Icc a_j b_j) - 2 * c * (∫ s in Set.Icc a_j b_j, f_j s) +
          c ^ 2 * (∫ s in Set.Icc a_j b_j, (f_j s) ^ 2)) * (∫ s in Set.Icc a_j b_j, (f_j s) ^ 2) :=
        mul_nonneg hquad hI2_pos.le
      have hsimp : (volume.real (Set.Icc a_j b_j) - 2 * c * (∫ s in Set.Icc a_j b_j, f_j s) +
          c ^ 2 * (∫ s in Set.Icc a_j b_j, (f_j s) ^ 2)) * (∫ s in Set.Icc a_j b_j, (f_j s) ^ 2) =
          volume.real (Set.Icc a_j b_j) * (∫ s in Set.Icc a_j b_j, (f_j s) ^ 2) - (∫ s in Set.Icc a_j b_j, f_j s) ^ 2 := by
        dsimp only [c]; field_simp [hI2_pos.ne']; ring
      linarith
  exact hcs_int.trans (mul_le_of_le_one_left (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _) hvol_le)

end

/-- Concrete non-vacuity witness for `MidWindowBadSplit`. -/
example (hRH : RiemannHypothesis) {T₀ t : ℝ}
    (h1 : 0 ≤ 2 * L_3 T₀) (h2 : 2 * L_3 T₀ ≤ L2Prime T₀) (ht : 2 ≤ t) :
    omniLaplaceMid T₀ t = omniLaplaceMidGood T₀ t + omniLaplaceMidBad T₀ t :=
  omniLaplaceMid_eq_good_add_bad hRH h1 h2 ht

end BallotBessel.OmniSqrt2
