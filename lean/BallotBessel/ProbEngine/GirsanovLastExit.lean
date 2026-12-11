/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.WilliamsBesselDiscrete
import BallotBessel.ProbEngine.KhasminskiiLemma

set_option autoImplicit false

/-!
# Girsanov Last-Exit Cancellation & Uniform Post-Max `L²` Bounds (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) formalization of the Girsanov last-exit half of Pillar 3 of
`785` Thm. 2B:

1. **Convergent `s^{-3/2}` Series (`summable_inv_three_halves`, `tsum_inv_three_halves_le`):**
   `Summable (fun s : ℕ => ((s + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹` with sum `≤ 3`.
2. **Girsanov Last-Exit Drift Cancellation (`girsanov_last_exit_cancellation`, `girsanov_last_exit_tsum_le`):**
   At every last-exit step `s ≥ 1` from shell `Ioc (-(m + 1)) (-m)` (`(-(m + 1), -m]`), the
   Girsanov tilt cancels `e^s` against `e^{-s}` to leave `e^{2(m+1)}` times the `O((m + 4) / s^{3/2})`
   local ballot density, summing convergently over all `s ≥ 1` to `≤ 1620 (m + 4) exp(2 (m + 1))`.
3. **Girsanov–Khas'minskii Shell Tail (`girsanov_khasminskii_shell_tail`):**
   Combines `e^{2m}` with Khas'minskii `2 exp(-T_m / (4 (m + 1)²))` at shell weight
   `6 e^m / (π² (m + 1)²) * W` to yield `≤ 2 exp(2 m - W / 100)`.
4. **Uniform Post-Maximum `L²` Bounds
   (`discrete_postmax_stay_prob_ge`, `discrete_postmax_cond_second_moment_le`):**
   - `P(∀ j ∈ [1, N], S_j - j ≤ 0) ≥ 4 / 5` uniformly for ALL `N : ℕ`;
   - `E[(∑_{j=0}^N exp(S_j - j))² | ∀ j ∈ [1, N], S_j - j ≤ 0] ≤ 13` uniformly for ALL `N : ℕ`.

(The full-width `W_b = L_b / e^{M_b}` combination `discrete_full_width_L2_bound` lives in sibling
module `FullWidthL2`.)
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators

/-! ### Section 1: Convergent `s^{-3/2}` Series & Girsanov Last-Exit Cancellation -/

/-- Convergence of the ballot last-exit series `∑_{s ≥ 0} (s + 1)^{-3/2} < ∞`. -/
theorem summable_inv_three_halves :
    Summable (fun s : ℕ => (((s + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
  summable_of_sum_range_le (fun s => by positivity) sum_inv_three_halves_le

/-- Explicit upper bound `∑' s : ℕ, (s + 1)^{-3/2} ≤ 3`. -/
theorem tsum_inv_three_halves_le :
    ∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 3 :=
  Real.tsum_le_of_sum_range_le (fun s => by positivity) sum_inv_three_halves_le

/-- **Girsanov Last-Exit Cancellation (`girsanov_last_exit_cancellation`):**
For every `s ≥ 1` and `m ≥ 0`, multiplying the drifted walk last-exit probability from shell
`(-(m + 1), -m]` (while staying `< 1` up to step `s`) by `e^s` cancels the Girsanov drift
factor `e^{-s}` to leave `e^{2(m + 1)}` times `540 (m + 4) / s^{3/2}`. -/
theorem girsanov_last_exit_cancellation {s : ℕ} (hs : 1 ≤ s) {m : ℝ} (hm : 0 ≤ m) :
    ENNReal.ofReal (Real.exp (s : ℝ)) *
      stdWalkMeasure s {z | (∀ j ∈ Finset.Icc 1 s, driftedWalk 1 z j < 1) ∧
        driftedWalk 1 z s ∈ Ioc (-(m + 1)) (-m)} ≤
      ENNReal.ofReal (540 * (m + 4) * Real.exp (2 * (m + 1)) / ((s : ℝ) ^ (3 / 2 : ℝ))) := by
  set E : Set (Fin s → ℝ) :=
    {z | (∀ j ∈ Finset.Icc 1 s, driftedWalk 1 z j < 1) ∧ driftedWalk 1 z s ∈ Ioc (-(m + 1)) (-m)}
  set F : Set (Fin s → ℝ) :=
    {w | (∀ j ∈ Finset.Icc 1 s, walkSum w j < 1) ∧ walkSum w s ∈ Ioc (-(m + 1)) (-m)}
  have hF_meas : MeasurableSet F := by
    have h1 : MeasurableSet {w : Fin s → ℝ | ∀ j ∈ Finset.Icc 1 s, walkSum w j < 1} := by
      have heq : {w : Fin s → ℝ | ∀ j ∈ Finset.Icc 1 s, walkSum w j < 1} =
          ⋂ j ∈ Finset.Icc 1 s, {w : Fin s → ℝ | walkSum w j < 1} := by ext w; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_walkSum j) measurable_const
    exact h1.inter (measurableSet_Ioc.preimage (measurable_walkSum s))
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {z : Fin s → ℝ | ∀ j ∈ Finset.Icc 1 s, driftedWalk 1 z j < 1} := by
      have heq : {z : Fin s → ℝ | ∀ j ∈ Finset.Icc 1 s, driftedWalk 1 z j < 1} =
          ⋂ j ∈ Finset.Icc 1 s, {z : Fin s → ℝ | driftedWalk 1 z j < 1} := by ext z; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_driftedWalk 1 j) measurable_const
    exact h1.inter (measurableSet_Ioc.preimage (measurable_driftedWalk 1 s))
  have hshift_eq : ∀ (z : Fin s → ℝ) (j : ℕ), j ≤ s →
      walkSum (fun i => z i - 1) j = driftedWalk 1 z j := by
    intro z j hj; unfold driftedWalk walkSum
    have h1 : ∀ i : Fin s, (if i.val < j then z i - 1 else 0) =
        (if i.val < j then z i else 0) - (if i.val < j then (1 : ℝ) else 0) := by
      intro i; split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hcard : (Finset.univ.filter (fun i : Fin s => i.val < j)).card = j := by
      have hbij : Finset.univ.filter (fun i : Fin s => i.val < j) =
          Finset.image (fun r : Fin j => (⟨r.val, lt_of_lt_of_le r.isLt hj⟩ : Fin s)) Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨r, hr⟩ => by rw [← hr]; exact r.isLt⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))]
      simp
    rw [hcard]; ring
  have hgirs : stdWalkMeasure s E =
      ∫⁻ w, F.indicator (fun _ => (1 : ℝ≥0∞)) w *
        ENNReal.ofReal (Real.exp (-2 * walkSum w s - (s : ℝ))) ∂(stdWalkMeasure s) := by
    have h := stdWalkMeasure_girsanov_tilt (K := s) (μ := 1)
      (f := F.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hF_meas)
    have hpre : (fun z : Fin s → ℝ => F.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => z i - 1)) =
        E.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext z
      have hiff : (fun i => z i - 1) ∈ F ↔ z ∈ E := by
        simp only [F, E, Set.mem_ofPred_eq]
        refine and_congr (forall₂_congr fun j hj => ?_) ?_
        · rw [hshift_eq z j (Finset.mem_Icc.mp hj).2]
        · rw [hshift_eq z s le_rfl]
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (fun hm => hz (hiff.mp hm)), Set.indicator_of_notMem hz]
    rw [hpre, lintegral_indicator_const hE_meas (1 : ℝ≥0∞), one_mul] at h
    rw [h]; refine lintegral_congr fun w => ?_; congr 3; ring
  have hcancel : ENNReal.ofReal (Real.exp (s : ℝ)) * stdWalkMeasure s E ≤
      ENNReal.ofReal (Real.exp (2 * (m + 1))) * stdWalkMeasure s F := by
    have hmeas_g : Measurable (fun w : Fin s → ℝ =>
        F.indicator (fun _ => (1 : ℝ≥0∞)) w * ENNReal.ofReal (Real.exp (-2 * walkSum w s - (s : ℝ)))) :=
      (measurable_const.indicator hF_meas).mul (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp ((measurable_const.mul (measurable_walkSum s)).sub measurable_const)))
    rw [hgirs, ← lintegral_const_mul _ hmeas_g, ← lintegral_indicator_const hF_meas]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ F
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, one_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hw.2.1])
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_mul, mul_zero]
  -- Reflect `w ↦ -w` to apply `discrete_ballot_local_bound` at `x = 1, y = m + 1`
  have hF_bd : stdWalkMeasure s F ≤ ENNReal.ofReal (540 * (m + 4) / ((s : ℝ) ^ (3 / 2 : ℝ))) := by
    set neg : (Fin s → ℝ) → (Fin s → ℝ) := fun w i => -w i
    have hmp_neg : MeasurePreserving neg (stdWalkMeasure s) (stdWalkMeasure s) := by
      simpa [neg] using stdWalkMeasure_map_sign (K := s) (fun _ => true)
    set G : Set (Fin s → ℝ) :=
      {u | (∀ j ∈ Finset.Icc 1 s, 0 < 1 + walkSum u j) ∧ 1 + walkSum u s ∈ Ico (m + 1) ((m + 1) + 1)}
    have hG_meas : MeasurableSet G :=
      (measurableSet_all_pos s 1).inter (measurableSet_Ico.preimage (measurable_const.add (measurable_walkSum s)))
    have hsum_neg : ∀ (w : Fin s → ℝ) (j : ℕ), walkSum (neg w) j = -walkSum w j := by
      intro w j; unfold walkSum neg
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> ring
    have hsub : F ⊆ neg ⁻¹' G := by
      intro w hw
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hsum_neg]; linarith [hw.1 j hj]
      · rw [hsum_neg]; exact ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩
    calc stdWalkMeasure s F
        ≤ stdWalkMeasure s (neg ⁻¹' G) := measure_mono hsub
      _ = stdWalkMeasure s G := hmp_neg.measure_preimage hG_meas.nullMeasurableSet
      _ ≤ ENNReal.ofReal (180 * (1 + 2) * ((m + 1) + 3) / ((s : ℝ) ^ (3 / 2 : ℝ))) :=
            discrete_ballot_local_bound hs (by norm_num) (by linarith)
      _ = ENNReal.ofReal (540 * (m + 4) / ((s : ℝ) ^ (3 / 2 : ℝ))) := by congr 1; ring
  calc ENNReal.ofReal (Real.exp (s : ℝ)) * stdWalkMeasure s E
      ≤ ENNReal.ofReal (Real.exp (2 * (m + 1))) * stdWalkMeasure s F := hcancel
    _ ≤ ENNReal.ofReal (Real.exp (2 * (m + 1))) *
          ENNReal.ofReal (540 * (m + 4) / ((s : ℝ) ^ (3 / 2 : ℝ))) := by gcongr
    _ = ENNReal.ofReal (540 * (m + 4) * Real.exp (2 * (m + 1)) / ((s : ℝ) ^ (3 / 2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring

/-- Convergent sum over ALL last-exit steps `s ≥ 1` of the Girsanov-tilted shell probability. -/
theorem girsanov_last_exit_tsum_le {m : ℝ} (hm : 0 ≤ m) :
    ∑' s : ℕ, ENNReal.ofReal (Real.exp ((s + 1 : ℕ) : ℝ)) *
      stdWalkMeasure (s + 1) {z | (∀ j ∈ Finset.Icc 1 (s + 1), driftedWalk 1 z j < 1) ∧
        driftedWalk 1 z (s + 1) ∈ Ioc (-(m + 1)) (-m)} ≤
      ENNReal.ofReal (1620 * (m + 4) * Real.exp (2 * (m + 1))) := by
  calc ∑' s : ℕ, ENNReal.ofReal (Real.exp ((s + 1 : ℕ) : ℝ)) *
          stdWalkMeasure (s + 1) {z | (∀ j ∈ Finset.Icc 1 (s + 1), driftedWalk 1 z j < 1) ∧
            driftedWalk 1 z (s + 1) ∈ Ioc (-(m + 1)) (-m)}
      ≤ ∑' s : ℕ, ENNReal.ofReal (540 * (m + 4) * Real.exp (2 * (m + 1)) / (((s + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) :=
        tsum_le_tsum fun s => girsanov_last_exit_cancellation (Nat.succ_pos s) hm
    _ = ENNReal.ofReal (540 * (m + 4) * Real.exp (2 * (m + 1))) *
          ∑' s : ℕ, ENNReal.ofReal ((((s + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        rw [← ENNReal.tsum_mul_left]; congr 1; ext s
        rw [← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
    _ = ENNReal.ofReal (540 * (m + 4) * Real.exp (2 * (m + 1)) *
          ∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun s => by positivity) summable_inv_three_halves,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (1620 * (m + 4) * Real.exp (2 * (m + 1))) := by
        apply ENNReal.ofReal_le_ofReal
        have h3 := tsum_inv_three_halves_le
        have hc : 0 ≤ 540 * (m + 4) * Real.exp (2 * (m + 1)) := by positivity
        nlinarith

/-- **Girsanov–Khas'minskii Shell Tail (`girsanov_khasminskii_shell_tail`):**
Combining the `e^{2m}` Girsanov factor with the Khas'minskii tail `2 exp(-T_m / (4 (m + 1)²))`
at shell threshold `T_m = (6 e^m / (π² (m + 1)²)) W` yields
`≤ 2 exp(2 m - (3 e³ / (512 π²)) W) ≤ 2 exp(2 m - W / 100)` for every shell `m : ℕ` and `W ≥ 0`. -/
theorem girsanov_khasminskii_shell_tail (m : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    Real.exp (2 * (m : ℝ)) *
      (2 * Real.exp (-((6 * Real.exp (m : ℝ) / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) * W) /
        (4 * ((m : ℝ) + 1) ^ 2))) ≤
      2 * Real.exp (2 * (m : ℝ) - W / 100) := by
  have hmin := khasminskii_m3_global_min
  have hrate : (1 / 100 : ℝ) ≤ 3 * Real.exp (m : ℝ) / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 4) :=
    le_trans hmin.2.le (hmin.1 m)
  have hquot : ((6 * Real.exp (m : ℝ) / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) * W) /
      (4 * ((m : ℝ) + 1) ^ 2) =
      (3 * Real.exp (m : ℝ) / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 4)) * W := by
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [Real.pi_pos.ne', hm1]; ring
  have hmul : W / 100 ≤ (3 * Real.exp (m : ℝ) / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 4)) * W := by
    have h1 := mul_le_mul_of_nonneg_right hrate hW
    linarith
  calc Real.exp (2 * (m : ℝ)) *
          (2 * Real.exp (-((6 * Real.exp (m : ℝ) / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) * W) /
            (4 * ((m : ℝ) + 1) ^ 2)))
      = 2 * Real.exp (2 * (m : ℝ) -
          ((6 * Real.exp (m : ℝ) / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) * W) /
            (4 * ((m : ℝ) + 1) ^ 2)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * Real.exp (2 * (m : ℝ) - W / 100) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        rw [hquot]; linarith

/-! ### Section 2: Uniform Post-Maximum Stay Probability & Conditional `L²` Bound -/

/-- **Uniform Post-Maximum Stay Probability Lower Bound (`discrete_postmax_stay_prob_ge`):**
For EVERY `N : ℕ`, `P(∀ j ∈ [1, N], S_j - j ≤ 0) ≥ 4 / 5`. -/
theorem discrete_postmax_stay_prob_ge (N : ℕ) :
    ENNReal.ofReal (4 / 5 : ℝ) ≤
      stdWalkMeasure N {z | ∀ j ∈ Finset.Icc 1 N, driftedWalk 1 z j ≤ 0} := by
  set Stay : Set (Fin N → ℝ) := {z | ∀ j ∈ Finset.Icc 1 N, driftedWalk 1 z j ≤ 0}
  have hStay_meas : MeasurableSet Stay := by
    have heq : Stay = ⋂ j ∈ Finset.Icc 1 N, {z : Fin N → ℝ | driftedWalk 1 z j ≤ 0} := by
      ext z; simp [Stay]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (measurable_driftedWalk 1 j) measurable_const
  have hcompl_eq : Stayᶜ = ⋃ j ∈ Finset.Icc 1 N, {z : Fin N → ℝ | (j : ℝ) < walkSum z j} := by
    ext z
    simp only [Stay, mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, mem_iUnion, exists_prop]
    refine exists_congr fun j => and_congr Iff.rfl ?_
    unfold driftedWalk; constructor <;> intro h <;> linarith
  have he_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hcompl_le : stdWalkMeasure N Stayᶜ ≤ ENNReal.ofReal (1 / 5 : ℝ) := by
    rw [hcompl_eq]
    have hterm : ∀ j ∈ Finset.Icc 1 N,
        stdWalkMeasure N {z | (j : ℝ) < walkSum z j} ≤
          ENNReal.ofReal ((1 / (2 * Real.sqrt Real.pi)) * (2 / 5 : ℝ) ^ j) := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmills := stdWalkSum_tail_le_mills (K := N) (k := j) (a := (j : ℝ)) hj'.1 hj'.2 hj_pos
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal (le_trans hmills ?_)
      have hsq : Real.sqrt (j : ℝ) / (2 * Real.sqrt Real.pi * (j : ℝ)) ≤ 1 / (2 * Real.sqrt Real.pi) := by
        have h1 : Real.sqrt (j : ℝ) ≤ (j : ℝ) := by
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj'.1
          rw [Real.sqrt_le_left hj_pos.le]; nlinarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
      have hexp_le : Real.exp (-(j : ℝ) ^ 2 / (j : ℝ)) ≤ (2 / 5 : ℝ) ^ j := by
        have harg : -(j : ℝ) ^ 2 / (j : ℝ) = -((j : ℝ)) := by field_simp [hj_pos.ne']
        rw [harg, show Real.exp (-(j : ℝ)) = (Real.exp 1)⁻¹ ^ j by
          rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring]
        apply pow_le_pow_left₀ (by positivity)
        rw [le_div_iff₀ (by norm_num), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos 1)]
        linarith
      exact mul_le_mul hsq hexp_le (Real.exp_pos _).le (by positivity)
    calc stdWalkMeasure N (⋃ j ∈ Finset.Icc 1 N, {z : Fin N → ℝ | (j : ℝ) < walkSum z j})
        ≤ ∑ j ∈ Finset.Icc 1 N, stdWalkMeasure N {z | (j : ℝ) < walkSum z j} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 N, ENNReal.ofReal ((1 / (2 * Real.sqrt Real.pi)) * (2 / 5 : ℝ) ^ j) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ j ∈ Finset.Icc 1 N, (1 / (2 * Real.sqrt Real.pi)) * (2 / 5 : ℝ) ^ j) :=
          (ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)).symm
      _ ≤ ENNReal.ofReal (1 / 5 : ℝ) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.mul_sum]
          have hgeom : ∑ j ∈ Finset.Icc 1 N, (2 / 5 : ℝ) ^ j ≤ 2 / 3 := by
            have hsub : ∑ j ∈ Finset.Icc 1 N, (2 / 5 : ℝ) ^ j =
                (2 / 5 : ℝ) * ∑ k ∈ Finset.range N, (2 / 5 : ℝ) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hj; omega
              · intro a ha b hb hab
                have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
                have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
                dsimp at hab; omega
              · intro k hk
                have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
                exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
              · intro j hj
                have hj' := Finset.mem_Icc.mp hj
                have heq : j = (j - 1) + 1 := by omega
                conv_lhs => rw [heq]
                rw [pow_succ']
            rw [hsub, geom_sum_eq (by norm_num), show (2 / 5 : ℝ) - 1 = -(3 / 5) by norm_num]
            have hnn : 0 ≤ (2 / 5 : ℝ) ^ N := by positivity
            linarith
          have hpi_ge : (17 / 10 : ℝ) ≤ Real.sqrt Real.pi := by
            rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
            linarith [Real.pi_gt_three]
          have hcoef : 1 / (2 * Real.sqrt Real.pi) ≤ 10 / 34 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have hprod : (1 / (2 * Real.sqrt Real.pi)) * ∑ j ∈ Finset.Icc 1 N, (2 / 5 : ℝ) ^ j ≤
              (10 / 34 : ℝ) * (2 / 3 : ℝ) :=
            mul_le_mul hcoef hgeom (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
          linarith
  have hsum : stdWalkMeasure N Stay + stdWalkMeasure N Stayᶜ = 1 := by
    rw [measure_add_measure_compl hStay_meas, measure_univ]
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (4 / 5 : ℝ) + ENNReal.ofReal (1 / 5 : ℝ) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hfin : stdWalkMeasure N Stayᶜ ≠ ⊤ := measure_ne_top _ _
  have hle : ENNReal.ofReal (4 / 5 : ℝ) + stdWalkMeasure N Stayᶜ ≤
      stdWalkMeasure N Stay + stdWalkMeasure N Stayᶜ := by
    rw [hsum, h1]; exact add_le_add le_rfl hcompl_le
  exact (ENNReal.add_le_add_iff_right hfin).mp hle

/-- Exact Gaussian MGF of the drifted walk: `E[exp(2 (S_j - j))] = exp(-j)` for all `j ≤ N`. -/
lemma lintegral_exp_two_driftedWalk {N j : ℕ} (hj : j ≤ N) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z j)) ∂(stdWalkMeasure N) =
      ENNReal.ofReal (Real.exp (-(j : ℝ))) := by
  have hgirs := stdWalkMeasure_girsanov_tilt (K := j) (μ := -1)
    (f := fun _ : Fin j → ℝ => (1 : ℝ≥0∞)) measurable_const
  rw [lintegral_const, measure_univ, one_mul] at hgirs
  have hpref : ∫⁻ w, ENNReal.ofReal (Real.exp (2 * driftedWalk 1 w j)) ∂(stdWalkMeasure j) =
      ENNReal.ofReal (Real.exp (-(j : ℝ))) := by
    have hrew : ∀ w : Fin j → ℝ,
        ENNReal.ofReal (Real.exp (2 * driftedWalk 1 w j)) =
          ENNReal.ofReal (Real.exp (-(j : ℝ))) *
            ((1 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (-1 : ℝ) * walkSum w j - (j : ℝ) * (-1 : ℝ) ^ 2))) := by
      intro w
      rw [one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; unfold driftedWalk; ring
    simp_rw [hrew]
    have hmeas : Measurable (fun w : Fin j → ℝ =>
        (1 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (-1 : ℝ) * walkSum w j - (j : ℝ) * (-1 : ℝ) ^ 2))) :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const.mul (measurable_walkSum j)).sub measurable_const)))
    rw [lintegral_const_mul _ hmeas, ← hgirs, mul_one]
  set e := splitMeasEquiv (K := N) (k := j) hj
  have hmp := stdWalkMeasure_split_mp (K := N) (k := j) hj
  have hmeas_N : Measurable (fun z : Fin N → ℝ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z j))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_driftedWalk 1 j)))
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding (fun z => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z j)))]
  have hmeas_p : Measurable (fun p : (Fin j → ℝ) × (Fin (N - j) → ℝ) =>
      ENNReal.ofReal (Real.exp (2 * driftedWalk 1 (e p) j))) := hmeas_N.comp e.measurable
  rw [lintegral_prod _ hmeas_p.aemeasurable]
  have heq : ∀ z₁ : Fin j → ℝ,
      ∫⁻ z₂, ENNReal.ofReal (Real.exp (2 * driftedWalk 1 (e (z₁, z₂)) j)) ∂(stdWalkMeasure (N - j)) =
        ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ j)) := by
    intro z₁
    have hpt : ∀ z₂, driftedWalk 1 (e (z₁, z₂)) j = driftedWalk 1 z₁ j := fun z₂ => by
      unfold driftedWalk; rw [walkSum_split_le hj z₁ z₂ le_rfl]
    simp_rw [hpt]
    rw [lintegral_const, measure_univ, mul_one]
  simp_rw [heq]; exact hpref

/-- **Uniform Post-Maximum Conditional `L²` Bound (`discrete_postmax_cond_second_moment_le`):**
For EVERY `N : ℕ`, conditioned on staying nonpositive (`∀ j ∈ [1, N], S_j - j ≤ 0`),
`E[(∑_{j=0}^N exp(S_j - j))² | ∀ j ∈ [1, N], S_j - j ≤ 0] ≤ 13`. -/
theorem discrete_postmax_cond_second_moment_le (N : ℕ) :
    (∫⁻ z, ({z : Fin N → ℝ | ∀ j ∈ Finset.Icc 1 N, driftedWalk 1 z j ≤ 0}).indicator
        (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (N + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
      ∂(stdWalkMeasure N)) /
    stdWalkMeasure N {z | ∀ j ∈ Finset.Icc 1 N, driftedWalk 1 z j ≤ 0} ≤
      ENNReal.ofReal 13 := by
  set Stay : Set (Fin N → ℝ) := {z | ∀ j ∈ Finset.Icc 1 N, driftedWalk 1 z j ≤ 0}
  -- Unconditional second moment `≤ 10` via weighted Cauchy–Schwarz `(∑ u_j)² ≤ (∑ 2^{-j})(∑ 2^j u_j²)`
  have hcs : ∀ z : Fin N → ℝ,
      (∑ j ∈ Finset.range (N + 1), Real.exp (driftedWalk 1 z j)) ^ 2 ≤
        2 * ∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ j * Real.exp (2 * driftedWalk 1 z j) := by
    intro z
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + 1))
      (fun j => (1 / Real.sqrt 2) ^ j)
      (fun j => (Real.sqrt 2) ^ j * Real.exp (driftedWalk 1 z j))
    have hprod_eq : ∀ j ∈ Finset.range (N + 1),
        (1 / Real.sqrt 2) ^ j * ((Real.sqrt 2) ^ j * Real.exp (driftedWalk 1 z j)) =
          Real.exp (driftedWalk 1 z j) := by
      intro j _
      rw [← mul_assoc, ← mul_pow, one_div_mul_cancel (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        one_pow, one_mul]
    rw [Finset.sum_congr rfl hprod_eq] at hsq
    have hgeom : ∑ j ∈ Finset.range (N + 1), ((1 / Real.sqrt 2) ^ j) ^ 2 ≤ 2 := by
      have hterm : ∀ j : ℕ, ((1 / Real.sqrt 2) ^ j) ^ 2 = (1 / 2 : ℝ) ^ j := by
        intro j; rw [← pow_mul, mul_comm j 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      simp_rw [hterm]
      rw [geom_sum_eq (by norm_num), show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
      linarith
    have hrhs_eq : ∑ j ∈ Finset.range (N + 1), ((Real.sqrt 2) ^ j * Real.exp (driftedWalk 1 z j)) ^ 2 =
        ∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ j * Real.exp (2 * driftedWalk 1 z j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num),
        sq, ← Real.exp_add]; congr 2; ring
    rw [hrhs_eq] at hsq
    exact le_trans hsq (mul_le_mul_of_nonneg_right hgeom (Finset.sum_nonneg fun _ _ => by positivity))
  have huncond : ∫⁻ z, ENNReal.ofReal ((∑ j ∈ Finset.range (N + 1), Real.exp (driftedWalk 1 z j)) ^ 2)
        ∂(stdWalkMeasure N) ≤ ENNReal.ofReal 10 := by
    have hpt : ∀ z : Fin N → ℝ,
        ENNReal.ofReal ((∑ j ∈ Finset.range (N + 1), Real.exp (driftedWalk 1 z j)) ^ 2) ≤
          ENNReal.ofReal 2 * ∑ j ∈ Finset.range (N + 1),
            ENNReal.ofReal ((2 : ℝ) ^ j) * ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z j)) := by
      intro z
      refine le_trans (ENNReal.ofReal_le_ofReal (hcs z)) (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
      congr 1; refine Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (by positivity)
    calc ∫⁻ z, ENNReal.ofReal ((∑ j ∈ Finset.range (N + 1), Real.exp (driftedWalk 1 z j)) ^ 2)
            ∂(stdWalkMeasure N)
        ≤ ∫⁻ z, (ENNReal.ofReal 2 * ∑ j ∈ Finset.range (N + 1),
            ENNReal.ofReal ((2 : ℝ) ^ j) * ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z j)))
            ∂(stdWalkMeasure N) := lintegral_mono hpt
      _ = ENNReal.ofReal 2 * ∑ j ∈ Finset.range (N + 1), ENNReal.ofReal ((2 : ℝ) ^ j) *
            ∫⁻ z, ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z j)) ∂(stdWalkMeasure N) := by
          have hm_exp : ∀ j : ℕ, Measurable (fun z : Fin N → ℝ =>
              ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z j))) := fun j =>
            ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
              (measurable_const.mul (measurable_driftedWalk 1 j)))
          have hm_term : ∀ j ∈ Finset.range (N + 1), Measurable (fun z : Fin N → ℝ =>
              ENNReal.ofReal ((2 : ℝ) ^ j) * ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z j))) :=
            fun j _ => (hm_exp j).const_mul _
          have hm_sum : Measurable (fun z : Fin N → ℝ =>
              ∑ j ∈ Finset.range (N + 1),
                ENNReal.ofReal ((2 : ℝ) ^ j) * ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z j))) :=
            Finset.measurable_sum _ hm_term
          rw [lintegral_const_mul _ hm_sum, lintegral_finsetSum _ hm_term]
          congr 1; refine Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hm_exp j)
      _ = ENNReal.ofReal (2 * ∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ j * Real.exp (-(j : ℝ))) := by
          have hsum_eq : ∑ j ∈ Finset.range (N + 1), ENNReal.ofReal ((2 : ℝ) ^ j) *
              ∫⁻ z, ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z j)) ∂(stdWalkMeasure N) =
              ∑ j ∈ Finset.range (N + 1), ENNReal.ofReal ((2 : ℝ) ^ j * Real.exp (-(j : ℝ))) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
            rw [lintegral_exp_two_driftedWalk hjN, ← ENNReal.ofReal_mul (by positivity)]
          rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal 10 := by
          apply ENNReal.ofReal_le_ofReal
          have he_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
            have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
          have hterm : ∀ j : ℕ, (2 : ℝ) ^ j * Real.exp (-(j : ℝ)) ≤ (4 / 5 : ℝ) ^ j := by
            intro j
            rw [show Real.exp (-(j : ℝ)) = (Real.exp 1)⁻¹ ^ j by
              rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring, ← mul_pow]
            apply pow_le_pow_left₀ (by positivity)
            rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
          have hsum5 : ∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ j * Real.exp (-(j : ℝ)) ≤ 5 := by
            refine le_trans (Finset.sum_le_sum fun j _ => hterm j) ?_
            rw [geom_sum_eq (by norm_num), show (4 / 5 : ℝ) - 1 = -(1 / 5) by norm_num]
            have hnn : 0 ≤ (4 / 5 : ℝ) ^ (N + 1) := by positivity
            linarith
          linarith
  have hnum_le : ∫⁻ z, Stay.indicator
        (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (N + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
      ∂(stdWalkMeasure N) ≤ ENNReal.ofReal 10 :=
    le_trans (lintegral_mono fun z => Set.indicator_le_self Stay _ z) huncond
  have hden_ge := discrete_postmax_stay_prob_ge N
  have hden_ne : stdWalkMeasure N Stay ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hden_ge).ne'
  have hden_top : stdWalkMeasure N Stay ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.div_le_iff hden_ne hden_top]
  have hmul_den : ENNReal.ofReal 13 * ENNReal.ofReal (4 / 5 : ℝ) ≤
      ENNReal.ofReal 13 * stdWalkMeasure N Stay := by gcongr
  refine le_trans hnum_le (le_trans ?_ hmul_den)
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal; norm_num

/-- Concrete non-vacuity witness for `GirsanovLastExit`: convergent `s^{-3/2}` sum `≤ 3`,
shell tail at `m = 3, W = 1000`, uniform post-max stay prob `≥ 4/5`, and post-max conditional
`L²` bound `≤ 13` at `N = 2`. -/
example :
    (∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 3)
    ∧ ENNReal.ofReal (4 / 5 : ℝ) ≤
        stdWalkMeasure 2 {z | ∀ j ∈ Finset.Icc 1 2, driftedWalk 1 z j ≤ 0}
    ∧ (∫⁻ z, ({z : Fin 2 → ℝ | ∀ j ∈ Finset.Icc 1 2, driftedWalk 1 z j ≤ 0}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range 3, Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure 2)) /
      stdWalkMeasure 2 {z | ∀ j ∈ Finset.Icc 1 2, driftedWalk 1 z j ≤ 0} ≤
        ENNReal.ofReal 13 :=
  ⟨tsum_inv_three_halves_le, discrete_postmax_stay_prob_ge 2,
    discrete_postmax_cond_second_moment_le 2⟩

end BallotBessel.ProbEngine
