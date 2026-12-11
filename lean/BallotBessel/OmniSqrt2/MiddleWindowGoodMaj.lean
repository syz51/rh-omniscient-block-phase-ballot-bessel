/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MidWindowBadEvents
import BallotBessel.OmniSqrt2.MidWindowBadSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Pointwise Good-Event Middle-Window Majorant

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero `HardGap`):
proves `omniLaplaceMidGood_le_walk_sum`, bounding the unexcised good middle-window
Laplace integral pointwise by
`exp(midResCut T₀ + 7 (L₄ T₀ + 27) + C_U + 2) * exp(lowPrimePoly T₀ t - midK0 T₀) * ∑_{j ≤ K} exp(driftedWalk 1 Z_t j)`
under `RiemannHypothesis` alone.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MultiscaleBulk.Bulk
open BallotBessel.ProbEngine (driftedWalk walkSum)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-- **Pointwise Good-Event Majorant (`omniLaplaceMidGood_le_walk_sum`):**
Under `RiemannHypothesis` alone, for `t ∈ [T₀, 2 T₀]`,
`omniLaplaceMidGood T₀ t ≤ exp(midResCut T₀ + 7 (L₄ T₀ + 27) + C_U + 2) * exp(lowPrimePoly T₀ t - midK0 T₀) * ∑_{j ≤ K} exp(driftedWalk 1 Z_t j)`. -/
theorem omniLaplaceMidGood_le_walk_sum (_hRH : RiemannHypothesis)
    {C_U T₀ t : ℝ}
    (hbfh : ∀ {s : ℝ}, 0 ≤ s → s ≤ L2Prime T₀ →
      zetaField s t ≤
        (MicroWindow.SeamC.P_x (bfhCutoff T₀ s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          MicroWindow.SeamC.Q_sq_x (bfhCutoff T₀ s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
          C_U + (L_2 T₀) ^ (-(11 : ℝ)))
    (hL2 : 10 ^ 8 ≤ L_2 T₀) (hL3 : 100 ≤ L_3 T₀) (hL3_le : L_3 T₀ ≤ L_2 T₀ / 100)
    (hk0 : 10 ≤ midK0 T₀) (hK : 10 ^ 7 ≤ midK T₀)
    (hK_ek0 : (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000) :
    omniLaplaceMidGood T₀ t ≤
      Real.exp (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) *
        Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) *
          ∑ j ∈ Finset.range (midK T₀ + 1),
            Real.exp (driftedWalk 1 (fun r => midWalkStep T₀ r t) j) := by
  set C_rem : ℝ := midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2
  set Z : Fin (midK T₀) → ℝ := fun r => midWalkStep T₀ r t
  have hL2_inv : (L_2 T₀) ^ (-(11 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
  have hcut_e4 : Real.exp 4 ≤ bfhSqCut T₀ := by
    unfold bfhSqCut
    have he4 : Real.exp 4 ≤ (10 ^ 8 : ℝ) := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        _ ≤ 10 ^ 8 := by norm_num
    have h1 : (10 ^ 8 : ℝ) ≤ (L_2 T₀) ^ 1 := by simpa using hL2
    exact he4.trans (h1.trans (pow_le_pow_right₀ (by linarith) (by norm_num : 1 ≤ 10)))
  have hslab : ∀ j ∈ Finset.range (midK T₀),
      ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
        (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then 0 else Real.exp (zetaField s t - s)) ≤
      Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) * Real.exp (driftedWalk 1 Z j) := fun j hj => by
    set a_j : ℝ := max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)
    set b_j : ℝ := min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)
    have hj_lt : j < midK T₀ := Finset.mem_range.mp hj
    have hvol_le : volume.real (Set.Icc a_j b_j) ≤ 1 := by
      by_cases hab : a_j ≤ b_j
      · rw [Real.volume_real_Icc_of_le hab]
        have h1 : ((midK0 T₀ + j : ℕ) : ℝ) ≤ a_j := le_max_right _ _
        have h2 : b_j ≤ ((midK0 T₀ + j + 1 : ℕ) : ℝ) := min_le_right _ _
        push_cast at h1 h2; linarith
      · rw [Set.Icc_eq_empty hab, measureReal_empty]; norm_num
    have hpt : ∀ s ∈ Set.Icc a_j b_j,
        (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then 0 else Real.exp (zetaField s t - s)) ≤
          Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) * Real.exp (driftedWalk 1 Z j) := fun s hs => by
      split_ifs with hbad
      · positivity
      · push Not at hbad
        have hs_2L3 : 2 * L_3 T₀ ≤ s := (le_max_left _ _).trans hs.1
        have hs_lo : ((midK0 T₀ + j : ℕ) : ℝ) ≤ s := (le_max_right _ _).trans hs.1
        have hs_hi : s ≤ L2Prime T₀ := hs.2.trans (min_le_left _ _)
        have hbfh_s := hbfh (by linarith) hs_hi
        have hgap : 11 * L_3 T₀ + 1 ≤ L_2 T₀ - s + 1 := by unfold L2Prime at hs_hi; linarith
        have hx_ge : Real.exp (Real.exp (((midK0 T₀ + j : ℕ) : ℝ))) ≤ bfhCutoff T₀ s := by
          unfold bfhCutoff bfhLogCutoff
          apply Real.exp_le_exp.mpr
          have he_mono : Real.exp (((midK0 T₀ + j : ℕ) : ℝ)) ≤ Real.exp s := Real.exp_le_exp.mpr hs_lo
          nlinarith [Real.exp_pos s]
        have hP_eq := bfh_P_x_re_eq_walk_add_res hk0 hK hK_ek0 hj_lt.le hx_ge t
        have hcut_sq : bfhSqCut T₀ ≤ Real.sqrt (bfhCutoff T₀ s) := by
          unfold bfhSqCut bfhCutoff bfhLogCutoff
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul, show (L_2 T₀) ^ 10 = Real.exp (10 * L_3 T₀) by
            rw [show 10 * L_3 T₀ = ((10 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul]; unfold L_3; rw [Real.exp_log (by linarith)]]
          apply Real.exp_le_exp.mpr
          have hes : (L_2 T₀) ^ 2 ≤ Real.exp s := by
            have h1 : Real.exp (2 * L_3 T₀) ≤ Real.exp s := Real.exp_le_exp.mpr hs_2L3
            rw [show 2 * L_3 T₀ = ((2 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul] at h1
            unfold L_3 at h1; rwa [Real.exp_log (by linarith)] at h1
          nlinarith [Real.exp_pos s]
        have hlam1 : 1 ≤ Real.exp (-s) * Real.log (bfhCutoff T₀ s) := by
          unfold bfhCutoff bfhLogCutoff; rw [Real.log_exp]
          have : Real.exp (-s) * (2 * Real.exp s * (L_2 T₀ - s + 1)) = 2 * (L_2 T₀ - s + 1) := by
            rw [show Real.exp (-s) * (2 * Real.exp s * (L_2 T₀ - s + 1)) =
              2 * (Real.exp (-s) * Real.exp s) * (L_2 T₀ - s + 1) by ring, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          linarith
        have hQ := bfh_Q_sq_cut_split_and_bounds (by linarith) hcut_e4 hcut_sq hlam1 t
        have hQlow : bfhSqLowCut T₀ s t ≤ 7 * (L_4 T₀ + 27) := (abs_le.mp hQ.2.1).2
        have hwalk_eq : midWalkSum T₀ j t - (j : ℝ) = driftedWalk 1 Z j := by
          simp [driftedWalk, walkSum, midWalkSum, Z]
        have hexp_le : zetaField s t - s ≤ C_rem + (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) + driftedWalk 1 Z j := by
          rw [Complex.add_re, hP_eq, hQ.1] at hbfh_s
          push_cast at hs_lo
          dsimp only [C_rem]; linarith [hbad.1, hbad.2, hQlow, hL2_inv, hwalk_eq]
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hexp_le
    by_cases hint : IntegrableOn (fun s => if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then 0 else Real.exp (zetaField s t - s)) (Set.Icc a_j b_j) volume
    · calc ∫ s in Set.Icc a_j b_j, (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then 0 else Real.exp (zetaField s t - s))
          ≤ ∫ _s in Set.Icc a_j b_j, (Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) * Real.exp (driftedWalk 1 Z j)) :=
            setIntegral_mono_on hint (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hpt
        _ = volume.real (Set.Icc a_j b_j) * (Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) * Real.exp (driftedWalk 1 Z j)) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) * Real.exp (driftedWalk 1 Z j)) :=
            mul_le_mul_of_nonneg_right hvol_le (by positivity)
        _ = _ := one_mul _
    · rw [integral_undef hint]; positivity
  unfold omniLaplaceMidGood
  calc ∑ j ∈ Finset.range (midK T₀),
          ∫ s in Set.Icc (max (2 * L_3 T₀) ((midK0 T₀ + j : ℕ) : ℝ)) (min (L2Prime T₀) ((midK0 T₀ + j + 1 : ℕ) : ℝ)),
            (if midResCut T₀ < bfhPrimeRes T₀ s j t ∨ 1 < bfhSqHighCut T₀ s t then 0 else Real.exp (zetaField s t - s))
      ≤ ∑ j ∈ Finset.range (midK T₀),
          Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) * Real.exp (driftedWalk 1 Z j) :=
        Finset.sum_le_sum hslab
    _ = Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) *
          ∑ j ∈ Finset.range (midK T₀), Real.exp (driftedWalk 1 Z j) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp C_rem * Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) *
          ∑ j ∈ Finset.range (midK T₀ + 1), Real.exp (driftedWalk 1 Z j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _)) fun _ _ _ => (Real.exp_pos _).le

/-- Non-vacuity concrete witness for `MiddleWindowGoodMaj`: exercises both `omniLaplaceMidGood`
and `omniLaplaceMidGood_le_walk_sum` directly. -/
example (hRH : RiemannHypothesis) {C_U T₀ t : ℝ}
    (hbfh : ∀ {s : ℝ}, 0 ≤ s → s ≤ L2Prime T₀ →
      zetaField s t ≤
        (MicroWindow.SeamC.P_x (bfhCutoff T₀ s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          MicroWindow.SeamC.Q_sq_x (bfhCutoff T₀ s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
          C_U + (L_2 T₀) ^ (-(11 : ℝ)))
    (hL2 : 10 ^ 8 ≤ L_2 T₀) (hL3 : 100 ≤ L_3 T₀) (hL3_le : L_3 T₀ ≤ L_2 T₀ / 100)
    (hk0 : 10 ≤ midK0 T₀) (hK : 10 ^ 7 ≤ midK T₀)
    (hK_ek0 : (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000) :
    omniLaplaceMidGood 1 0 = 0 ∧
    omniLaplaceMidGood T₀ t ≤
      Real.exp (midResCut T₀ + 7 * (L_4 T₀ + 27) + C_U + 2) *
        Real.exp (lowPrimePoly T₀ t - (midK0 T₀ : ℝ)) *
        ∑ j ∈ Finset.range (midK T₀ + 1), Real.exp (driftedWalk 1 (fun r => midWalkStep T₀ r t) j) :=
  ⟨by unfold omniLaplaceMidGood midK midK1 midK0 L2Prime L_3 L_2; simp,
   omniLaplaceMidGood_le_walk_sum hRH hbfh hL2 hL3 hL3_le hk0 hK hK_ek0⟩

end

end BallotBessel.OmniSqrt2
