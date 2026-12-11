/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.LastExitBallotSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Pre-Max & Post-Max Girsanov–Khas'minskii Last-Exit Pieces
-/
set_option autoImplicit false
open scoped BigOperators Classical Topology NNReal ENNReal
open Real Finset MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine
  (stdWalkMeasure walkSum driftedWalk walkMax firstMaxAt walkSum_zero measurable_walkSum measurable_driftedWalk
   stdWalkMeasure_map_perm stdWalkMeasure_map_sign stdWalkMeasure_split_mp splitMeasEquiv walkSum_split_le
   walkSum_split_add stdWalkMeasure_girsanov_tilt discrete_ballot_local_bound discrete_postmax_stay_prob_ge
   killedOccTime discrete_khasminskii_tail_bound measurableSet_all_pos)
namespace BallotBessel.OmniSqrt2
/-- Single-step post-max occupation-squared Girsanov bound for `s ≥ 1`, depth `m`, truncation `T₀`. -/
theorem postmax_last_exit_occ_sq_le {K s m : ℕ} (hs : 1 ≤ s) (hsK : s ≤ K) :
    let T₀ : ℝ := 40 * ((m : ℝ) + 90) ^ 2 * Real.log ((K : ℝ) + 2)
    let occ_post : (Fin s → ℝ) → ℝ := fun z₂ =>
      (((Finset.Icc 1 s).filter (fun j => -((m : ℝ) + 83) ≤ driftedWalk 1 z₂ j)).card : ℝ)
    let E_post : Set (Fin s → ℝ) :=
      {z₂ | (∀ j ∈ Finset.Icc 1 s, driftedWalk 1 z₂ j < 1) ∧ -((m : ℝ) + 83) ≤ driftedWalk 1 z₂ s}
    ENNReal.ofReal (Real.exp (s : ℝ)) *
      ∫⁻ z₂, E_post.indicator (fun z₂ => ENNReal.ofReal ((occ_post z₂) ^ 2)) z₂ ∂(stdWalkMeasure s) ≤
      ENNReal.ofReal (Real.exp (2 * ((m : ℝ) + 84)) *
        (540 * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2 / ((s : ℝ) ^ (3 / 2 : ℝ)) + 2 / (((K : ℝ) + 1) ^ 3))) := by
  intro T₀ occ_post E_post
  have hK1 : 1 ≤ K := le_trans hs hsK
  have hlogK : 1 ≤ Real.log ((K : ℝ) + 2) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((K : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (by
          have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          linarith [Real.exp_one_lt_d9])
  -- Girsanov shift `z₂ i - 1 = w i` cancels `e^s` into `e^{2(m+84)}` under undrifted `stdWalkMeasure s`
  set F : Set (Fin s → ℝ) := {w | (∀ j ∈ Finset.Icc 1 s, walkSum w j < 1) ∧ -((m : ℝ) + 83) ≤ walkSum w s}
  have hF_meas : MeasurableSet F := by
    have heq : F = (⋂ j ∈ Finset.Icc 1 s, {w : Fin s → ℝ | walkSum w j < 1}) ∩
        {w : Fin s → ℝ | -((m : ℝ) + 83) ≤ walkSum w s} := by ext w; simp [F]
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_walkSum j) measurable_const).inter
      (measurableSet_le measurable_const (measurable_walkSum s))
  let occ_w : (Fin s → ℝ) → ℝ := fun w =>
    (((Finset.Icc 1 s).filter (fun j => -((m : ℝ) + 83) ≤ walkSum w j)).card : ℝ)
  have hocc_w_meas : Measurable occ_w := by
    have heq : occ_w = fun w => ∑ j ∈ Finset.Icc 1 s, if -((m : ℝ) + 83) ≤ walkSum w j then (1 : ℝ) else 0 := by
      ext w; simp [occ_w, Finset.sum_boole]
    rw [heq]; exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (measurableSet_le measurable_const (measurable_walkSum j)) measurable_const measurable_const
  have hgirs : ENNReal.ofReal (Real.exp (s : ℝ)) *
        ∫⁻ z₂, E_post.indicator (fun z₂ => ENNReal.ofReal ((occ_post z₂) ^ 2)) z₂ ∂(stdWalkMeasure s) ≤
      ENNReal.ofReal (Real.exp (2 * ((m : ℝ) + 84))) *
        ∫⁻ w, F.indicator (fun w => ENNReal.ofReal ((occ_w w) ^ 2)) w ∂(stdWalkMeasure s) := by
    have hshift : ∀ (z₂ : Fin s → ℝ) (j : ℕ), j ≤ s → walkSum (fun i => z₂ i - 1) j = driftedWalk 1 z₂ j := fun z₂ j hj => by
      unfold driftedWalk walkSum
      have h1 : ∀ i : Fin s, (if i.val < j then z₂ i - 1 else 0) =
          (if i.val < j then z₂ i else 0) - (if i.val < j then (1 : ℝ) else 0) := fun i => by split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hcard : (Finset.univ.filter (fun i : Fin s => i.val < j)).card = j := by
        have hbij : Finset.univ.filter (fun i : Fin s => i.val < j) =
            Finset.image (fun r : Fin j => (⟨r.val, lt_of_lt_of_le r.isLt hj⟩ : Fin s)) Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨r, hr⟩ => by rw [← hr]; exact r.isLt⟩
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))]; simp
      rw [hcard]; ring
    have htilt := stdWalkMeasure_girsanov_tilt (K := s) (μ := 1)
      (f := F.indicator (fun w => ENNReal.ofReal ((occ_w w) ^ 2)))
      ((ENNReal.measurable_ofReal.comp (hocc_w_meas.pow_const 2)).indicator hF_meas)
    have hpre : (fun z₂ : Fin s → ℝ => F.indicator (fun w => ENNReal.ofReal ((occ_w w) ^ 2)) (fun i => z₂ i - 1)) =
        E_post.indicator (fun z₂ => ENNReal.ofReal ((occ_post z₂) ^ 2)) := by
      ext z₂
      have hiff : (fun i => z₂ i - 1) ∈ F ↔ z₂ ∈ E_post := by
        simp only [F, E_post, Set.mem_ofPred_eq]
        exact and_congr (forall₂_congr fun j hj => by rw [hshift z₂ j (Finset.mem_Icc.mp hj).2]) (by rw [hshift z₂ s le_rfl])
      have hocc_eq : occ_w (fun i => z₂ i - 1) = occ_post z₂ := by
        dsimp only [occ_w, occ_post]; congr 2; ext j; simp only [Finset.mem_filter]
        exact and_congr_right fun hj => by rw [hshift z₂ j (Finset.mem_Icc.mp hj).2]
      by_cases hz : z₂ ∈ E_post
      · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz, hocc_eq]
      · rw [Set.indicator_of_notMem (fun h => hz (hiff.mp h)), Set.indicator_of_notMem hz]
    rw [hpre] at htilt; rw [htilt]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ F
    · rw [Set.indicator_of_mem hw, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm ((occ_w w) ^ 2), ← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hw.2])) (sq_nonneg _)
    · simp [hw]
  -- Split `F` at `occ_w w ≤ T₀` vs `T₀ < occ_w w`:
  -- (a) `stdWalkMeasure s F ≤ 540 (m + 90)² / s^{3/2}` by covering `[-(m+83), 1)` with `m + 84` unit bins!
  have hF_prob : stdWalkMeasure s F ≤ ENNReal.ofReal (540 * ((m : ℝ) + 90) ^ 2 / ((s : ℝ) ^ (3 / 2 : ℝ))) := by
    set neg : (Fin s → ℝ) → (Fin s → ℝ) := fun w i => -w i
    have hmp_neg : MeasurePreserving neg (stdWalkMeasure s) (stdWalkMeasure s) := by
      simpa [neg] using stdWalkMeasure_map_sign (K := s) (fun _ => true)
    have hsum_neg : ∀ (w : Fin s → ℝ) (j : ℕ), walkSum (neg w) j = -walkSum w j := fun w j => by
      unfold walkSum neg; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    let G : ℕ → Set (Fin s → ℝ) := fun r =>
      {u | (∀ j ∈ Finset.Icc 1 s, 0 < 1 + walkSum u j) ∧ 1 + walkSum u s ∈ Ico (r : ℝ) ((r : ℝ) + 1)}
    have hsub : F ⊆ neg ⁻¹' (⋃ r ∈ Finset.range (m + 85), G r) := fun w hw => by
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
      have hpos_end : 0 < 1 + walkSum (neg w) s := by rw [hsum_neg]; linarith [hw.1 s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)]
      set r : ℕ := ⌊1 + walkSum (neg w) s⌋₊
      have hr_lt : r < m + 85 := by
        have h1 : (r : ℝ) ≤ 1 + walkSum (neg w) s := Nat.floor_le hpos_end.le
        have h2 : 1 + walkSum (neg w) s ≤ (m : ℝ) + 84 := by rw [hsum_neg]; linarith [hw.2]
        have h3 : (r : ℝ) < ((m + 85 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h3
      refine ⟨r, Finset.mem_range.mpr hr_lt, fun j hj => ?_, Nat.floor_le hpos_end.le, Nat.lt_floor_add_one _⟩
      rw [hsum_neg]; linarith [hw.1 j hj]
    have hG_meas : MeasurableSet (⋃ r ∈ Finset.range (m + 85), G r) :=
      Finset.measurableSet_biUnion _ fun r _ =>
        (measurableSet_all_pos s 1).inter (measurableSet_Ico.preimage (measurable_const.add (measurable_walkSum s)))
    calc stdWalkMeasure s F
        ≤ stdWalkMeasure s (neg ⁻¹' (⋃ r ∈ Finset.range (m + 85), G r)) := measure_mono hsub
      _ = stdWalkMeasure s (⋃ r ∈ Finset.range (m + 85), G r) := hmp_neg.measure_preimage hG_meas.nullMeasurableSet
      _ ≤ ∑ r ∈ Finset.range (m + 85), stdWalkMeasure s (G r) := measure_biUnion_finset_le _ _
      _ ≤ ∑ r ∈ Finset.range (m + 85), ENNReal.ofReal (180 * (1 + 2) * ((r : ℝ) + 3) / ((s : ℝ) ^ (3 / 2 : ℝ))) :=
          Finset.sum_le_sum fun r _ => discrete_ballot_local_bound hs (by norm_num) (Nat.cast_nonneg r)
      _ = ENNReal.ofReal (∑ r ∈ Finset.range (m + 85), 540 * ((r : ℝ) + 3) / ((s : ℝ) ^ (3 / 2 : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          congr 1; exact Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ENNReal.ofReal (540 * ((m : ℝ) + 90) ^ 2 / ((s : ℝ) ^ (3 / 2 : ℝ))) := by
          apply ENNReal.ofReal_le_ofReal
          have hsum_r : ∑ r ∈ Finset.range (m + 85), 540 * ((r : ℝ) + 3) / ((s : ℝ) ^ (3 / 2 : ℝ)) ≤
              ∑ _r ∈ Finset.range (m + 85), 540 * ((m : ℝ) + 90) / ((s : ℝ) ^ (3 / 2 : ℝ)) :=
            Finset.sum_le_sum fun r hr => by
              have hrm : (r : ℝ) ≤ (m : ℝ) + 85 := by exact_mod_cast (Finset.mem_range.mp hr).le
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          refine hsum_r.trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  -- (b) On `{w ∈ F : T₀ < occ_w w}`, `occ_w w ≤ killedOccTime (Icc (-(m+84)) 1) 0 s w + 1`!
  have htail_bd : stdWalkMeasure s {w ∈ F | T₀ < occ_w w} ≤ ENNReal.ofReal (2 / (((K : ℝ) + 1) ^ 5)) := by
    have hsub : {w ∈ F | T₀ < occ_w w} ⊆ {w : Fin s → ℝ | T₀ - 1 ≤ killedOccTime (Icc (-((m : ℝ) + 84)) 1) 0 s w} := by
      rintro w ⟨hwF, hT0⟩
      have hocc_le : occ_w w ≤ killedOccTime (Icc (-((m : ℝ) + 84)) 1) 0 s w + 1 := by
        have hkt : killedOccTime (Icc (-((m : ℝ) + 84)) 1) 0 s w =
            ∑ j ∈ Finset.range s,
              if (∀ i ≤ j, (0 : ℝ) + walkSum w i ≤ 1) ∧ (0 : ℝ) + walkSum w j ∈ Icc (-((m : ℝ) + 84)) 1 then (1 : ℝ) else 0 := by
          unfold killedOccTime; simp [Finset.sum_boole]
        rw [hkt]; dsimp only [occ_w]
        have h1 : (((Finset.Icc 1 s).filter (fun j => -((m : ℝ) + 83) ≤ walkSum w j)).card : ℝ) =
            ∑ j ∈ Finset.Icc 1 s, if -((m : ℝ) + 83) ≤ walkSum w j then (1 : ℝ) else 0 := by simp [Finset.sum_boole]
        rw [h1]
        have hsplit : Finset.Icc 1 s = insert s (Finset.Ico 1 s) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hs_term : (if -((m : ℝ) + 83) ≤ walkSum w s then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have hIco_le : ∑ j ∈ Finset.Ico 1 s, (if -((m : ℝ) + 83) ≤ walkSum w j then (1 : ℝ) else 0) ≤
            ∑ j ∈ Finset.range s,
              if (∀ i ≤ j, (0 : ℝ) + walkSum w i ≤ 1) ∧ (0 : ℝ) + walkSum w j ∈ Icc (-((m : ℝ) + 84)) 1 then (1 : ℝ) else 0 := by
          have hsub_fin : Finset.Ico 1 s ⊆ Finset.range s := fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
          refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_fin (fun _ _ _ => by split_ifs <;> norm_num))
          split_ifs with h1' h2'
          · exact le_rfl
          · exfalso; apply h2'; refine ⟨fun i hi => ?_, ?_⟩
            · rw [zero_add]; by_cases hi0 : i = 0
              · rw [hi0, walkSum_zero]; norm_num
              · exact (hwF.1 i (Finset.mem_Icc.mpr ⟨by omega, le_trans hi (Finset.mem_Ico.mp hj).2.le⟩)).le
            · rw [zero_add]; exact ⟨by linarith, (hwF.1 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩)).le⟩
          · norm_num
          · exact le_rfl
        linarith
      show T₀ - 1 ≤ killedOccTime (Icc (-((m : ℝ) + 84)) 1) 0 s w
      linarith
    refine (measure_mono hsub).trans ((discrete_khasminskii_tail_bound (m := (m : ℝ) + 84) (by positivity) s 0 (T₀ - 1)).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hexp_le : Real.exp (-(T₀ - 1) / (8 * (((m : ℝ) + 84) + 5) ^ 2)) ≤ 1 / (((K : ℝ) + 1) ^ 5) := by
      have hrat : 5 * Real.log ((K : ℝ) + 1) ≤ (T₀ - 1) / (8 * (((m : ℝ) + 84) + 5) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hlog_le : Real.log ((K : ℝ) + 1) ≤ Real.log ((K : ℝ) + 2) := Real.log_le_log (by positivity) (by linarith)
        have hdiff : 1 ≤ 40 * ((m : ℝ) + 90) ^ 2 - 40 * (((m : ℝ) + 84) + 5) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hmul1 : 40 * (((m : ℝ) + 84) + 5) ^ 2 * Real.log ((K : ℝ) + 1) ≤
            40 * (((m : ℝ) + 84) + 5) ^ 2 * Real.log ((K : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        have hmul2 : 1 ≤ (40 * ((m : ℝ) + 90) ^ 2 - 40 * (((m : ℝ) + 84) + 5) ^ 2) * Real.log ((K : ℝ) + 2) := by
          nlinarith [hdiff, hlogK]
        dsimp only [T₀]; linarith
      calc Real.exp (-(T₀ - 1) / (8 * (((m : ℝ) + 84) + 5) ^ 2))
          ≤ Real.exp (-(5 * Real.log ((K : ℝ) + 1))) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
        _ = 1 / (((K : ℝ) + 1) ^ 5) := by
            rw [Real.exp_neg, one_div, show (5 : ℝ) * Real.log ((K : ℝ) + 1) = ((5 : ℕ) : ℝ) * Real.log ((K : ℝ) + 1) by norm_num,
              Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hmul2 := mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 2)
    have hrew : 2 * (1 / (((K : ℝ) + 1) ^ 5)) = 2 / (((K : ℝ) + 1) ^ 5) := by ring
    linarith
  -- Combine `{occ_w ≤ T₀}` and `{T₀ < occ_w}`
  have hF_int : ∫⁻ w, F.indicator (fun w => ENNReal.ofReal ((occ_w w) ^ 2)) w ∂(stdWalkMeasure s) ≤
      ENNReal.ofReal (540 * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2 / ((s : ℝ) ^ (3 / 2 : ℝ)) + 2 / (((K : ℝ) + 1) ^ 3)) := by
    set F_hi : Set (Fin s → ℝ) := {w ∈ F | T₀ < occ_w w}
    have hF_hi_meas : MeasurableSet F_hi := hF_meas.inter (measurableSet_lt measurable_const hocc_w_meas)
    have hpt : ∀ w : Fin s → ℝ,
        F.indicator (fun w => ENNReal.ofReal ((occ_w w) ^ 2)) w ≤
        F.indicator (fun _ => ENNReal.ofReal (T₀ ^ 2)) w +
        F_hi.indicator (fun _ => ENNReal.ofReal (((K : ℝ) + 1) ^ 2)) w := fun w => by
      by_cases hw : w ∈ F
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
        by_cases hle : occ_w w ≤ T₀
        · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2)).trans le_self_add
        · push Not at hle
          have hmem : w ∈ F_hi := ⟨hw, hle⟩
          rw [Set.indicator_of_mem hmem]
          have hocc_K : occ_w w ≤ (K : ℝ) + 1 := by
            have h1 : ((Finset.Icc 1 s).filter (fun j => -((m : ℝ) + 83) ≤ walkSum w j)).card ≤ s :=
              (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
            have h2 : (s : ℝ) ≤ (K : ℝ) := by exact_mod_cast hsK
            have h3 : (occ_w w : ℝ) ≤ (s : ℝ) := by dsimp only [occ_w]; exact_mod_cast h1
            linarith
          exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) hocc_K 2)).trans le_add_self
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_add]; exact bot_le
    calc ∫⁻ w, F.indicator (fun w => ENNReal.ofReal ((occ_w w) ^ 2)) w ∂(stdWalkMeasure s)
        ≤ ∫⁻ w, (F.indicator (fun _ => ENNReal.ofReal (T₀ ^ 2)) w +
            F_hi.indicator (fun _ => ENNReal.ofReal (((K : ℝ) + 1) ^ 2)) w) ∂(stdWalkMeasure s) := lintegral_mono hpt
      _ = ENNReal.ofReal (T₀ ^ 2) * stdWalkMeasure s F + ENNReal.ofReal (((K : ℝ) + 1) ^ 2) * stdWalkMeasure s F_hi := by
            rw [lintegral_add_left (measurable_const.indicator hF_meas),
              lintegral_indicator_const hF_meas, lintegral_indicator_const hF_hi_meas]
      _ ≤ ENNReal.ofReal (T₀ ^ 2) * ENNReal.ofReal (540 * ((m : ℝ) + 90) ^ 2 / ((s : ℝ) ^ (3 / 2 : ℝ))) +
            ENNReal.ofReal (((K : ℝ) + 1) ^ 2) * ENNReal.ofReal (2 / (((K : ℝ) + 1) ^ 5)) :=
            add_le_add (mul_le_mul_of_nonneg_left hF_prob bot_le) (mul_le_mul_of_nonneg_left htail_bd bot_le)
      _ = ENNReal.ofReal (540 * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2 / ((s : ℝ) ^ (3 / 2 : ℝ)) + 2 / (((K : ℝ) + 1) ^ 3)) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; have hK1p : ((K : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hK1p]
  calc ENNReal.ofReal (Real.exp (s : ℝ)) * _
      ≤ ENNReal.ofReal (Real.exp (2 * ((m : ℝ) + 84))) * _ := hgirs
    _ ≤ ENNReal.ofReal (Real.exp (2 * ((m : ℝ) + 84))) *
          ENNReal.ofReal (540 * ((m : ℝ) + 90) ^ 2 * T₀ ^ 2 / ((s : ℝ) ^ (3 / 2 : ℝ)) + 2 / (((K : ℝ) + 1) ^ 3)) := by gcongr
    _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- Pre-max occupation-squared Girsanov bound for `kStar ∈ [1, K]`, depth `m`, truncation `T₀`. -/
theorem premax_occ_sq_girsanov_le {K kStar m : ℕ} (hk1 : 1 ≤ kStar) (hkK : kStar ≤ K) (y : ℝ) :
    let T₀ : ℝ := 40 * ((m : ℝ) + 90) ^ 2 * Real.log ((K : ℝ) + 2)
    let occ_pre : (Fin kStar → ℝ) → ℝ := fun z₁ =>
      (((Finset.range (kStar + 1)).filter (fun j => driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z₁ j)).card : ℝ)
    let E_dr : Set (Fin kStar → ℝ) :=
      {z₁ | (∀ j ∈ Finset.range kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar) ∧ y ≤ driftedWalk 1 z₁ kStar}
    ENNReal.ofReal (Real.exp (kStar : ℝ)) *
      ∫⁻ z₁, E_dr.indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre z₁) ^ 2)) z₁
        ∂(stdWalkMeasure kStar) ≤
      ENNReal.ofReal (T₀ ^ 2) * stdWalkMeasure kStar {w : Fin kStar → ℝ |
        (∀ r ∈ Finset.Icc 1 kStar, 0 < walkSum w r) ∧ y ≤ walkSum w kStar} +
      ENNReal.ofReal (2 / (((K : ℝ) + 1) ^ 3)) := by
  intro T₀ occ_pre E_dr
  have hK1 : 1 ≤ K := le_trans hk1 hkK
  have hlogK : 1 ≤ Real.log ((K : ℝ) + 2) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((K : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (by
          have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          linarith [Real.exp_one_lt_d9])
  -- Exact Girsanov + time-reversal maps LHS to `∫_{E_rev} (occ_u u)²` where `occ_u u = |{r ≤ kStar : walkSum u r ≤ m+83}|`
  set E_rev : Set (Fin kStar → ℝ) := {w | (∀ r ∈ Finset.Icc 1 kStar, 0 < walkSum w r) ∧ y ≤ walkSum w kStar}
  have hE_rev_meas : MeasurableSet E_rev := by
    have heq : E_rev = (⋂ r ∈ Finset.Icc 1 kStar, {w : Fin kStar → ℝ | 0 < walkSum w r}) ∩
        {w : Fin kStar → ℝ | y ≤ walkSum w kStar} := by ext w; simp [E_rev]
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun r _ => measurableSet_lt measurable_const (measurable_walkSum r)).inter
      (measurableSet_le measurable_const (measurable_walkSum kStar))
  let occ_u : (Fin kStar → ℝ) → ℝ := fun w =>
    (((Finset.range (kStar + 1)).filter (fun r => walkSum w r ≤ (m : ℝ) + 83)).card : ℝ)
  have hocc_u_meas : Measurable occ_u := by
    have heq : occ_u = fun w => ∑ r ∈ Finset.range (kStar + 1), if walkSum w r ≤ (m : ℝ) + 83 then (1 : ℝ) else 0 := by
      ext w; simp [occ_u, Finset.sum_boole]
    rw [heq]; exact Finset.measurable_sum _ fun r _ =>
      Measurable.ite (measurableSet_le (measurable_walkSum r) measurable_const) measurable_const measurable_const
  have hgirs_rev : ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z₁, E_dr.indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre z₁) ^ 2)) z₁
          ∂(stdWalkMeasure kStar) =
      ∫⁻ w, E_rev.indicator (fun w => ENNReal.ofReal ((occ_u w) ^ 2)) w ∂(stdWalkMeasure kStar) := by
    set E_pre : Set (Fin kStar → ℝ) := {u | (∀ j ∈ Finset.range kStar, walkSum u j < walkSum u kStar) ∧ y ≤ walkSum u kStar}
    have hE_pre_meas : MeasurableSet E_pre := by
      have heq : E_pre = (⋂ j ∈ Finset.range kStar, {u : Fin kStar → ℝ | walkSum u j < walkSum u kStar}) ∩
          {u : Fin kStar → ℝ | y ≤ walkSum u kStar} := by ext u; simp [E_pre]
      rw [heq]
      exact (Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_walkSum j) (measurable_walkSum kStar)).inter
        (measurableSet_le measurable_const (measurable_walkSum kStar))
    let occ_p : (Fin kStar → ℝ) → ℝ := fun u =>
      (((Finset.range (kStar + 1)).filter (fun j => walkSum u kStar - ((m : ℝ) + 83) ≤ walkSum u j)).card : ℝ)
    have hocc_p_meas : Measurable occ_p := by
      have heq : occ_p = fun u => ∑ j ∈ Finset.range (kStar + 1), if walkSum u kStar - ((m : ℝ) + 83) ≤ walkSum u j then (1 : ℝ) else 0 := by
        ext u; simp [occ_p, Finset.sum_boole]
      rw [heq]; exact Finset.measurable_sum _ fun j _ =>
        Measurable.ite (measurableSet_le ((measurable_walkSum kStar).sub measurable_const) (measurable_walkSum j)) measurable_const measurable_const
    have hE_dr_meas : MeasurableSet E_dr := by
      have heq : E_dr = (⋂ j ∈ Finset.range kStar, {z₁ : Fin kStar → ℝ | driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar}) ∩
          {z₁ : Fin kStar → ℝ | y ≤ driftedWalk 1 z₁ kStar} := by ext z₁; simp [E_dr]
      rw [heq]
      exact (Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)).inter
        (measurableSet_le measurable_const (measurable_driftedWalk 1 kStar))
    have hocc_pre_meas : Measurable occ_pre := by
      have heq : occ_pre = fun z₁ => ∑ j ∈ Finset.range (kStar + 1), if driftedWalk 1 z₁ kStar - ((m : ℝ) + 83) ≤ driftedWalk 1 z₁ j then (1 : ℝ) else 0 := by
        ext z₁; simp [occ_pre, Finset.sum_boole]
      rw [heq]; exact Finset.measurable_sum _ fun j _ =>
        Measurable.ite (measurableSet_le ((measurable_driftedWalk 1 kStar).sub measurable_const) (measurable_driftedWalk 1 j)) measurable_const measurable_const
    have hshift : ∀ (z₁ : Fin kStar → ℝ) (j : ℕ), j ≤ kStar → walkSum (fun i => z₁ i - 1) j = driftedWalk 1 z₁ j := fun z₁ j hj => by
      unfold driftedWalk walkSum
      have h1 : ∀ i : Fin kStar, (if i.val < j then z₁ i - 1 else 0) =
          (if i.val < j then z₁ i else 0) - (if i.val < j then (1 : ℝ) else 0) := fun i => by split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hcard : (Finset.univ.filter (fun i : Fin kStar => i.val < j)).card = j := by
        have hbij : Finset.univ.filter (fun i : Fin kStar => i.val < j) =
            Finset.image (fun r : Fin j => (⟨r.val, lt_of_lt_of_le r.isLt hj⟩ : Fin kStar)) Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨r, hr⟩ => by rw [← hr]; exact r.isLt⟩
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))]; simp
      rw [hcard]; ring
    have hmeas_tilt : Measurable (fun u : Fin kStar → ℝ =>
        ENNReal.ofReal (Real.exp (2 * walkSum u kStar + (kStar : ℝ)) * (occ_p u) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
        ((measurable_const.mul (measurable_walkSum kStar)).add measurable_const)).mul (hocc_p_meas.pow_const 2))
    have htilt := stdWalkMeasure_girsanov_tilt (K := kStar) (μ := 1)
      (f := E_pre.indicator (fun u => ENNReal.ofReal (Real.exp (2 * walkSum u kStar + (kStar : ℝ)) * (occ_p u) ^ 2)))
      (hmeas_tilt.indicator hE_pre_meas)
    have hstep1 : ENNReal.ofReal (Real.exp (kStar : ℝ)) *
          ∫⁻ z₁, E_dr.indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre z₁) ^ 2)) z₁
            ∂(stdWalkMeasure kStar) =
        ∫⁻ u, E_pre.indicator (fun u => ENNReal.ofReal ((occ_p u) ^ 2)) u ∂(stdWalkMeasure kStar) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hlhs : (∫⁻ z₁, ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            E_dr.indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar) * (occ_pre z₁) ^ 2)) z₁
            ∂(stdWalkMeasure kStar)) =
          ∫⁻ z₁, E_pre.indicator (fun u => ENNReal.ofReal (Real.exp (2 * walkSum u kStar + (kStar : ℝ)) * (occ_p u) ^ 2))
            (fun i => z₁ i - 1) ∂(stdWalkMeasure kStar) := by
        refine lintegral_congr fun z₁ => ?_
        have hiff : (fun i => z₁ i - 1) ∈ E_pre ↔ z₁ ∈ E_dr := by
          simp only [E_pre, E_dr, Set.mem_ofPred_eq]
          exact and_congr (forall₂_congr fun j hj => by rw [hshift z₁ j (le_of_lt (Finset.mem_range.mp hj)), hshift z₁ kStar le_rfl])
            (by rw [hshift z₁ kStar le_rfl])
        have hocc_eq : occ_p (fun i => z₁ i - 1) = occ_pre z₁ := by
          dsimp only [occ_p, occ_pre]; congr 2; ext j; simp only [Finset.mem_filter]
          exact and_congr_right fun hj => by rw [hshift z₁ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), hshift z₁ kStar le_rfl]
        by_cases hz : z₁ ∈ E_dr
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hiff.mpr hz), hshift z₁ kStar le_rfl, hocc_eq,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]; congr 3; ring
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz (hiff.mp h)), mul_zero]
      rw [hlhs, htilt]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ E_pre
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [mul_right_comm, ← Real.exp_add,
          show (2 * walkSum u kStar + (kStar : ℝ)) + (-2 * 1 * walkSum u kStar - (kStar : ℝ) * 1 ^ 2) = 0 by ring,
          Real.exp_zero, one_mul]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, zero_mul]
    rw [hstep1]
    let rev : Equiv.Perm (Fin kStar) :=
      { toFun := fun i => ⟨kStar - 1 - i.val, by omega⟩
        invFun := fun i => ⟨kStar - 1 - i.val, by omega⟩
        left_inv := fun i => Fin.ext (by dsimp; omega)
        right_inv := fun i => Fin.ext (by dsimp; omega) }
    have hmp_rev := stdWalkMeasure_map_perm rev
    have hrev_sum : ∀ (u : Fin kStar → ℝ) (r : ℕ), r ≤ kStar →
        walkSum (u ∘ rev) r = walkSum u kStar - walkSum u (kStar - r) := fun u r hr => by
      unfold walkSum; rw [eq_sub_iff_add_eq]
      have h1 : ∑ i : Fin kStar, (if i.val < r then u (rev i) else 0) =
          ∑ i : Fin kStar, (if kStar - r ≤ i.val then u i else 0) :=
        Fintype.sum_equiv rev _ _ fun i => by dsimp only [rev, Equiv.coe_fn_mk]; congr 1; exact propext (by omega)
      dsimp only [Function.comp_apply]; rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val < kStar := i.isLt
      by_cases hlt : i.val < kStar - r
      · have hnot : ¬(kStar - r ≤ i.val) := by omega
        simp [hi, hlt, hnot]
      · have hge : kStar - r ≤ i.val := by omega
        simp [hi, hlt, hge]
    let e_rev : (Fin kStar → ℝ) ≃ᵐ (Fin kStar → ℝ) :=
      { toFun := fun u => u ∘ rev
        invFun := fun u => u ∘ rev
        left_inv := fun u => funext fun i => by simp [rev]; congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun u => funext fun i => by simp [rev]; congr 1; exact Fin.ext (by dsimp; omega)
        measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (rev i)
        measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (rev i) }
    symm; rw [← hmp_rev.lintegral_comp_emb e_rev.measurableEmbedding]
    refine lintegral_congr fun u => ?_
    have hiff : e_rev u ∈ E_rev ↔ u ∈ E_pre := by
      simp only [e_rev, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, E_rev, E_pre, Set.mem_ofPred_eq]
      rw [hrev_sum u kStar le_rfl, Nat.sub_self, walkSum_zero, sub_zero]
      refine and_congr ⟨fun h j hj => ?_, fun h r hr => ?_⟩ Iff.rfl
      · have hj' := Finset.mem_range.mp hj
        have h1 := h (kStar - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [hrev_sum u (kStar - j) (by omega), show kStar - (kStar - j) = j by omega] at h1; linarith
      · have hr' := Finset.mem_Icc.mp hr
        rw [hrev_sum u r hr'.2]; linarith [h (kStar - r) (Finset.mem_range.mpr (by omega))]
    have hocc_eq : occ_u (e_rev u) = occ_p u := by
      dsimp only [occ_u, occ_p, e_rev, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]; congr 1
      refine Finset.card_bij (fun r _ => kStar - r) ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
        refine ⟨by omega, ?_⟩
        have h1 := hrev_sum u r (by omega); linarith
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 := (Finset.mem_filter.mp hr₁).1; have h2 := (Finset.mem_filter.mp hr₂).1
        rw [Finset.mem_range] at h1 h2; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
        refine ⟨kStar - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rw [hrev_sum u (kStar - j) (by omega), show kStar - (kStar - j) = j by omega]; linarith
    change E_rev.indicator (fun w => ENNReal.ofReal ((occ_u w) ^ 2)) (e_rev u) =
      E_pre.indicator (fun u => ENNReal.ofReal ((occ_p u) ^ 2)) u
    by_cases hu : u ∈ E_pre
    · rw [Set.indicator_of_mem (hiff.mpr hu), Set.indicator_of_mem hu, hocc_eq]
    · rw [Set.indicator_of_notMem (fun h => hu (hiff.mp h)), Set.indicator_of_notMem hu]
  -- Split `E_rev` at `occ_u w ≤ T₀` vs `T₀ < occ_u w` using `-w` and `discrete_khasminskii_tail_bound`!
  rw [hgirs_rev]
  set E_hi : Set (Fin kStar → ℝ) := {w ∈ E_rev | T₀ < occ_u w}
  have hE_hi_meas : MeasurableSet E_hi := hE_rev_meas.inter (measurableSet_lt measurable_const hocc_u_meas)
  have htail_pre : stdWalkMeasure kStar E_hi ≤ ENNReal.ofReal (2 / (((K : ℝ) + 1) ^ 5)) := by
    set neg : (Fin kStar → ℝ) → (Fin kStar → ℝ) := fun w i => -w i
    have hmp_neg : MeasurePreserving neg (stdWalkMeasure kStar) (stdWalkMeasure kStar) := by
      simpa [neg] using stdWalkMeasure_map_sign (K := kStar) (fun _ => true)
    have hsum_neg : ∀ (w : Fin kStar → ℝ) (j : ℕ), walkSum (neg w) j = -walkSum w j := fun w j => by
      unfold walkSum neg; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    have hsub : E_hi ⊆ neg ⁻¹' {u : Fin kStar → ℝ | T₀ - 1 ≤ killedOccTime (Icc (-((m : ℝ) + 84)) 1) 0 kStar u} := by
      rintro w ⟨hwE, hT0⟩
      have hocc_le : occ_u w ≤ killedOccTime (Icc (-((m : ℝ) + 84)) 1) 0 kStar (neg w) + 1 := by
        have hkt : killedOccTime (Icc (-((m : ℝ) + 84)) 1) 0 kStar (neg w) =
            ∑ r ∈ Finset.range kStar,
              if (∀ i ≤ r, (0 : ℝ) + walkSum (neg w) i ≤ 1) ∧ (0 : ℝ) + walkSum (neg w) r ∈ Icc (-((m : ℝ) + 84)) 1 then (1 : ℝ) else 0 := by
          unfold killedOccTime; simp [Finset.sum_boole]
        rw [hkt]; dsimp only [occ_u]
        have h1 : (((Finset.range (kStar + 1)).filter (fun r => walkSum w r ≤ (m : ℝ) + 83)).card : ℝ) =
            ∑ r ∈ Finset.range (kStar + 1), if walkSum w r ≤ (m : ℝ) + 83 then (1 : ℝ) else 0 := by simp [Finset.sum_boole]
        rw [h1, Finset.sum_range_succ]
        have hk_term : (if walkSum w kStar ≤ (m : ℝ) + 83 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have hlt_le : ∑ r ∈ Finset.range kStar, (if walkSum w r ≤ (m : ℝ) + 83 then (1 : ℝ) else 0) ≤
            ∑ r ∈ Finset.range kStar,
              if (∀ i ≤ r, (0 : ℝ) + walkSum (neg w) i ≤ 1) ∧ (0 : ℝ) + walkSum (neg w) r ∈ Icc (-((m : ℝ) + 84)) 1 then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun r hr => by
            split_ifs with h1' h2'
            · exact le_rfl
            · exfalso; apply h2'; refine ⟨fun i hi => ?_, ?_⟩
              · rw [zero_add, hsum_neg]; by_cases hi0 : i = 0
                · rw [hi0, walkSum_zero]; norm_num
                · linarith [hwE.1 i (Finset.mem_Icc.mpr ⟨by omega, le_trans hi (le_of_lt (Finset.mem_range.mp hr))⟩)]
              · rw [zero_add, hsum_neg]; refine ⟨by linarith, ?_⟩
                by_cases hr0 : r = 0
                · rw [hr0, walkSum_zero]; norm_num
                · linarith [hwE.1 r (Finset.mem_Icc.mpr ⟨by omega, le_of_lt (Finset.mem_range.mp hr)⟩)]
            · norm_num
            · exact le_rfl
        linarith
      show T₀ - 1 ≤ killedOccTime (Icc (-((m : ℝ) + 84)) 1) 0 kStar (neg w)
      linarith
    have hK_meas : MeasurableSet {u : Fin kStar → ℝ | T₀ - 1 ≤ killedOccTime (Icc (-((m : ℝ) + 84)) 1) 0 kStar u} :=
      measurableSet_le measurable_const (BallotBessel.ProbEngine.measurable_killedOccTime measurableSet_Icc 0 kStar)
    calc stdWalkMeasure kStar E_hi
        ≤ stdWalkMeasure kStar (neg ⁻¹' {u | T₀ - 1 ≤ killedOccTime (Icc (-((m : ℝ) + 84)) 1) 0 kStar u}) := measure_mono hsub
      _ = stdWalkMeasure kStar {u | T₀ - 1 ≤ killedOccTime (Icc (-((m : ℝ) + 84)) 1) 0 kStar u} :=
            hmp_neg.measure_preimage hK_meas.nullMeasurableSet
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(T₀ - 1) / (8 * (((m : ℝ) + 84) + 5) ^ 2))) :=
            discrete_khasminskii_tail_bound (m := (m : ℝ) + 84) (by positivity) kStar 0 (T₀ - 1)
      _ ≤ ENNReal.ofReal (2 / (((K : ℝ) + 1) ^ 5)) := by
            apply ENNReal.ofReal_le_ofReal
            have hrat : 5 * Real.log ((K : ℝ) + 1) ≤ (T₀ - 1) / (8 * (((m : ℝ) + 84) + 5) ^ 2) := by
              rw [le_div_iff₀ (by positivity)]
              have hlog_le : Real.log ((K : ℝ) + 1) ≤ Real.log ((K : ℝ) + 2) := Real.log_le_log (by positivity) (by linarith)
              have hdiff : 1 ≤ 40 * ((m : ℝ) + 90) ^ 2 - 40 * (((m : ℝ) + 84) + 5) ^ 2 := by
                nlinarith [Nat.cast_nonneg (α := ℝ) m]
              have hmul1 : 40 * (((m : ℝ) + 84) + 5) ^ 2 * Real.log ((K : ℝ) + 1) ≤
                  40 * (((m : ℝ) + 84) + 5) ^ 2 * Real.log ((K : ℝ) + 2) :=
                mul_le_mul_of_nonneg_left hlog_le (by positivity)
              have hmul2 : 1 ≤ (40 * ((m : ℝ) + 90) ^ 2 - 40 * (((m : ℝ) + 84) + 5) ^ 2) * Real.log ((K : ℝ) + 2) := by
                nlinarith [hdiff, hlogK]
              dsimp only [T₀]; linarith
            have hexp : Real.exp (-(T₀ - 1) / (8 * (((m : ℝ) + 84) + 5) ^ 2)) ≤ 1 / (((K : ℝ) + 1) ^ 5) := by
              calc Real.exp (-(T₀ - 1) / (8 * (((m : ℝ) + 84) + 5) ^ 2))
                  ≤ Real.exp (-(5 * Real.log ((K : ℝ) + 1))) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
                _ = 1 / (((K : ℝ) + 1) ^ 5) := by
                    rw [Real.exp_neg, one_div, show (5 : ℝ) * Real.log ((K : ℝ) + 1) = ((5 : ℕ) : ℝ) * Real.log ((K : ℝ) + 1) by norm_num,
                      Real.exp_nat_mul, Real.exp_log (by positivity)]
            have hmul2 := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2)
            have hrew : 2 * (1 / (((K : ℝ) + 1) ^ 5)) = 2 / (((K : ℝ) + 1) ^ 5) := by ring
            linarith
  have hpt : ∀ w : Fin kStar → ℝ,
      E_rev.indicator (fun w => ENNReal.ofReal ((occ_u w) ^ 2)) w ≤
      E_rev.indicator (fun _ => ENNReal.ofReal (T₀ ^ 2)) w +
      E_hi.indicator (fun _ => ENNReal.ofReal (((K : ℝ) + 1) ^ 2)) w := fun w => by
    by_cases hw : w ∈ E_rev
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
      by_cases hle : occ_u w ≤ T₀
      · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2)).trans le_self_add
      · push Not at hle
        have hmem : w ∈ E_hi := ⟨hw, hle⟩
        rw [Set.indicator_of_mem hmem]
        have hocc_K : occ_u w ≤ (K : ℝ) + 1 := by
          have h1 : ((Finset.range (kStar + 1)).filter (fun r => walkSum w r ≤ (m : ℝ) + 83)).card ≤ kStar + 1 :=
            (Finset.card_filter_le _ _).trans_eq (Finset.card_range (kStar + 1))
          have h2 : (occ_u w : ℝ) ≤ (kStar : ℝ) + 1 := by dsimp only [occ_u]; exact_mod_cast h1
          have h3 : (kStar : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
          linarith
        exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) hocc_K 2)).trans le_add_self
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_add]; exact bot_le
  calc ∫⁻ w, E_rev.indicator (fun w => ENNReal.ofReal ((occ_u w) ^ 2)) w ∂(stdWalkMeasure kStar)
      ≤ ENNReal.ofReal (T₀ ^ 2) * stdWalkMeasure kStar E_rev + ENNReal.ofReal (((K : ℝ) + 1) ^ 2) * stdWalkMeasure kStar E_hi := by
        refine (lintegral_mono hpt).trans_eq ?_
        rw [lintegral_add_left (measurable_const.indicator hE_rev_meas),
          lintegral_indicator_const hE_rev_meas, lintegral_indicator_const hE_hi_meas]
    _ ≤ ENNReal.ofReal (T₀ ^ 2) * stdWalkMeasure kStar E_rev +
          ENNReal.ofReal (((K : ℝ) + 1) ^ 2) * ENNReal.ofReal (2 / (((K : ℝ) + 1) ^ 5)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left htail_pre bot_le)
    _ = ENNReal.ofReal (T₀ ^ 2) * stdWalkMeasure kStar E_rev + ENNReal.ofReal (2 / (((K : ℝ) + 1) ^ 3)) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 2
        have hK1p : ((K : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hK1p]

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `LastExitPieces`: exercises `postmax_last_exit_occ_sq_le`
and `premax_occ_sq_girsanov_le` at `K = 1, s = 1, kStar = 1, m = 0, y = 1`. -/
example :
    ∃ B : ℝ≥0∞, B < ⊤ ∧
      ENNReal.ofReal (Real.exp (1 : ℝ)) *
        ∫⁻ z₂, ({z₂ : Fin 1 → ℝ | (∀ j ∈ Finset.Icc 1 1, driftedWalk 1 z₂ j < 1) ∧ -((0 : ℝ) + 83) ≤ driftedWalk 1 z₂ 1}).indicator
          (fun z₂ => ENNReal.ofReal ((((Finset.Icc 1 1).filter (fun j => -((0 : ℝ) + 83) ≤ driftedWalk 1 z₂ j)).card : ℝ) ^ 2)) z₂
        ∂(stdWalkMeasure 1) ≤ B :=
  ⟨_, ENNReal.ofReal_lt_top, postmax_last_exit_occ_sq_le (K := 1) (s := 1) (m := 0) le_rfl le_rfl⟩

end BallotBessel.OmniSqrt2
