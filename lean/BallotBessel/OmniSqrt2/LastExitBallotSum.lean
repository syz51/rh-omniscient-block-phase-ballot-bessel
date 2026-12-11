/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.KolmogorovSmoothing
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
noncomputable section
/-- Pre-max ballot sum over `kStar = 1..K` extracted from `JointBallotTail.gaussian_walk_tail_full_width_bound`. -/
theorem premax_ballot_sum_le {K : ℕ} (hK : 10 ^ 7 ≤ K) {y : ℝ} (hy : Real.sqrt (2 * (K : ℝ)) ≤ y) :
    ∑ kStar ∈ Finset.Icc 1 K,
      stdWalkMeasure kStar {w : Fin kStar → ℝ |
        (∀ r ∈ Finset.Icc 1 kStar, 0 < walkSum w r) ∧ y ≤ walkSum w kStar} ≤
      ENNReal.ofReal ((5 / 4 : ℝ) * (2 : ℝ) ^ 71 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) := by
  have hfull := gaussian_walk_tail_full_width_bound hK hy
  have hterm : ∀ kStar ∈ Finset.Icc 1 K,
      ENNReal.ofReal (4 / 5 : ℝ) *
        stdWalkMeasure kStar {w : Fin kStar → ℝ |
          (∀ r ∈ Finset.Icc 1 kStar, 0 < walkSum w r) ∧ y ≤ walkSum w kStar} ≤
      ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧ y ≤ driftedWalk 1 z kStar}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure K) := fun kStar hkStar => by
    have hk1 : 1 ≤ kStar := (Finset.mem_Icc.mp hkStar).1
    have hkK : kStar ≤ K := (Finset.mem_Icc.mp hkStar).2
    -- Step A: Time-reversal `rev : Fin kStar ≃ Fin kStar` sends `{∀ r ∈ [1, kStar], walkSum w r > 0 ∧ y ≤ walkSum w kStar}`
    -- to `{∀ j < kStar, walkSum u j < walkSum u kStar ∧ y ≤ walkSum u kStar}`!
    let rev : Equiv.Perm (Fin kStar) :=
      { toFun := fun i => ⟨kStar - 1 - i.val, by omega⟩
        invFun := fun i => ⟨kStar - 1 - i.val, by omega⟩
        left_inv := fun i => Fin.ext (by dsimp; omega)
        right_inv := fun i => Fin.ext (by dsimp; omega) }
    have hmp_rev := stdWalkMeasure_map_perm rev
    set E_rev : Set (Fin kStar → ℝ) := {w | (∀ r ∈ Finset.Icc 1 kStar, 0 < walkSum w r) ∧ y ≤ walkSum w kStar}
    set E_pre : Set (Fin kStar → ℝ) := {u | (∀ j ∈ Finset.range kStar, walkSum u j < walkSum u kStar) ∧ y ≤ walkSum u kStar}
    have hE_pre_meas : MeasurableSet E_pre := by
      have heq : E_pre = (⋂ j ∈ Finset.range kStar, {u : Fin kStar → ℝ | walkSum u j < walkSum u kStar}) ∩
          {u : Fin kStar → ℝ | y ≤ walkSum u kStar} := by ext u; simp [E_pre]
      rw [heq]
      exact (Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_walkSum j) (measurable_walkSum kStar)).inter
        (measurableSet_le measurable_const (measurable_walkSum kStar))
    have hrev_sum : ∀ (u : Fin kStar → ℝ) (r : ℕ), r ≤ kStar →
        walkSum (u ∘ rev) r = walkSum u kStar - walkSum u (kStar - r) := fun u r hr => by
      unfold walkSum; rw [eq_sub_iff_add_eq]
      have h1 : ∑ i : Fin kStar, (if i.val < r then u (rev i) else 0) =
          ∑ i : Fin kStar, (if kStar - r ≤ i.val then u i else 0) := by
        refine Fintype.sum_equiv rev _ _ fun i => ?_
        dsimp only [rev, Equiv.coe_fn_mk]; congr 1; exact propext (by omega)
      dsimp only [Function.comp_apply]; rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val < kStar := i.isLt
      by_cases hlt : i.val < kStar - r
      · have hnot : ¬(kStar - r ≤ i.val) := by omega
        simp [hi, hlt, hnot]
      · have hge : kStar - r ≤ i.val := by omega
        simp [hi, hlt, hge]
    have hrev_eq : stdWalkMeasure kStar E_rev = stdWalkMeasure kStar E_pre := by
      have hpre_eq : (fun u : Fin kStar → ℝ => u ∘ rev) ⁻¹' E_rev = E_pre := by
        ext u; simp only [Set.mem_preimage, E_rev, E_pre, Set.mem_ofPred_eq]
        rw [hrev_sum u kStar le_rfl, Nat.sub_self, walkSum_zero, sub_zero]
        refine and_congr ⟨fun h j hj => ?_, fun h r hr => ?_⟩ Iff.rfl
        · have hj' := Finset.mem_range.mp hj
          have h1 := h (kStar - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [hrev_sum u (kStar - j) (by omega), show kStar - (kStar - j) = j by omega] at h1; linarith
        · have hr' := Finset.mem_Icc.mp hr
          rw [hrev_sum u r hr'.2]; linarith [h (kStar - r) (Finset.mem_range.mpr (by omega))]
      rw [← hpre_eq]
      have hE_rev_meas : MeasurableSet E_rev := by
        have heq : E_rev = (⋂ r ∈ Finset.Icc 1 kStar, {w : Fin kStar → ℝ | 0 < walkSum w r}) ∩
            {w : Fin kStar → ℝ | y ≤ walkSum w kStar} := by ext w; simp [E_rev]
        rw [heq]
        exact (Finset.measurableSet_biInter _ fun r _ => measurableSet_lt measurable_const (measurable_walkSum r)).inter
          (measurableSet_le measurable_const (measurable_walkSum kStar))
      exact (hmp_rev.measure_preimage hE_rev_meas.nullMeasurableSet).symm
    -- Step B: Exact Girsanov cancellation `stdWalkMeasure kStar E_pre = e^{kStar} * ∫_{E_dr} e^{2 Y_{kStar}}`
    set E_dr : Set (Fin kStar → ℝ) :=
      {z₁ | (∀ j ∈ Finset.range kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar) ∧ y ≤ driftedWalk 1 z₁ kStar}
    have hE_dr_meas : MeasurableSet E_dr := by
      have heq : E_dr = (⋂ j ∈ Finset.range kStar, {z₁ : Fin kStar → ℝ | driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar}) ∩
          {z₁ : Fin kStar → ℝ | y ≤ driftedWalk 1 z₁ kStar} := by ext z₁; simp [E_dr]
      rw [heq]
      exact (Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)).inter
        (measurableSet_le measurable_const (measurable_driftedWalk 1 kStar))
    have hgirs_eq : stdWalkMeasure kStar E_pre =
        ENNReal.ofReal (Real.exp (kStar : ℝ)) *
          ∫⁻ z₁, E_dr.indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar))) z₁
            ∂(stdWalkMeasure kStar) := by
      have hshift_eq : ∀ (z₁ : Fin kStar → ℝ) (j : ℕ), j ≤ kStar →
          walkSum (fun i => z₁ i - 1) j = driftedWalk 1 z₁ j := fun z₁ j hj => by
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
      have htilt := stdWalkMeasure_girsanov_tilt (K := kStar) (μ := 1)
        (f := E_pre.indicator (fun u => ENNReal.ofReal (Real.exp (2 * walkSum u kStar + (kStar : ℝ)))))
        ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_const.mul (measurable_walkSum kStar)).add measurable_const))).indicator hE_pre_meas)
      have hlhs : ∫⁻ z₁, E_pre.indicator (fun u => ENNReal.ofReal (Real.exp (2 * walkSum u kStar + (kStar : ℝ))))
            (fun i => z₁ i - 1) ∂(stdWalkMeasure kStar) =
          ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            ∫⁻ z₁, E_dr.indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar))) z₁
              ∂(stdWalkMeasure kStar) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z₁ => ?_
        have hiff : (fun i => z₁ i - 1) ∈ E_pre ↔ z₁ ∈ E_dr := by
          simp only [E_pre, E_dr, Set.mem_ofPred_eq]
          refine and_congr (forall₂_congr fun j hj => ?_) ?_
          · rw [hshift_eq z₁ j (le_of_lt (Finset.mem_range.mp hj)), hshift_eq z₁ kStar le_rfl]
          · rw [hshift_eq z₁ kStar le_rfl]
        by_cases hz : z₁ ∈ E_dr
        · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz, hshift_eq z₁ kStar le_rfl,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
        · rw [Set.indicator_of_notMem (fun h => hz (hiff.mp h)), Set.indicator_of_notMem hz, mul_zero]
      have hrhs : ∫⁻ w, E_pre.indicator (fun u => ENNReal.ofReal (Real.exp (2 * walkSum u kStar + (kStar : ℝ)))) w *
            ENNReal.ofReal (Real.exp (-2 * 1 * walkSum w kStar - (kStar : ℝ) * 1 ^ 2)) ∂(stdWalkMeasure kStar) =
          stdWalkMeasure kStar E_pre := by
        rw [← one_mul (stdWalkMeasure kStar E_pre), ← lintegral_indicator_const hE_pre_meas (1 : ℝ≥0∞)]
        refine lintegral_congr fun w => ?_
        by_cases hw : w ∈ E_pre
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            show (2 * walkSum w kStar + (kStar : ℝ)) + (-2 * 1 * walkSum w kStar - (kStar : ℝ) * 1 ^ 2) = 0 by ring,
            Real.exp_zero, ENNReal.ofReal_one]
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_mul]
      rw [← hrhs, ← htilt, hlhs]
    -- Step C: Multiply by `P(post-max stay ≤ 0) ≥ 4/5` and merge via `stdWalkMeasure_split_mp`
    set Stay : Set (Fin (K - kStar) → ℝ) := {z₂ | ∀ j ∈ Finset.Icc 1 (K - kStar), driftedWalk 1 z₂ j ≤ 0}
    have hStay_meas : MeasurableSet Stay := by
      have heq : Stay = ⋂ j ∈ Finset.Icc 1 (K - kStar), {z₂ : Fin (K - kStar) → ℝ | driftedWalk 1 z₂ j ≤ 0} := by
        ext z₂; simp [Stay]
      rw [heq]; exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (measurable_driftedWalk 1 j) measurable_const
    have hmp := stdWalkMeasure_split_mp (K := K) (k := kStar) hkK
    set e := splitMeasEquiv (K := K) (k := kStar) hkK
    rw [hrev_eq, hgirs_eq]
    calc ENNReal.ofReal (4 / 5 : ℝ) * (ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            ∫⁻ z₁, E_dr.indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar))) z₁ ∂(stdWalkMeasure kStar))
        ≤ stdWalkMeasure (K - kStar) Stay * (ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            ∫⁻ z₁, E_dr.indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar))) z₁ ∂(stdWalkMeasure kStar)) :=
          mul_le_mul_of_nonneg_right (discrete_postmax_stay_prob_ge (K - kStar)) bot_le
      _ = ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            ((∫⁻ z₁, E_dr.indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar))) z₁ ∂(stdWalkMeasure kStar)) *
              (∫⁻ z₂, Stay.indicator (fun _ => (1 : ℝ≥0∞)) z₂ ∂(stdWalkMeasure (K - kStar)))) := by
          rw [lintegral_indicator_const hStay_meas, one_mul]; ring
      _ = ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            ∫⁻ p : (Fin kStar → ℝ) × (Fin (K - kStar) → ℝ),
              E_dr.indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar))) p.1 *
              Stay.indicator (fun _ => (1 : ℝ≥0∞)) p.2
            ∂((stdWalkMeasure kStar).prod (stdWalkMeasure (K - kStar))) := by
          have hm1 : AEMeasurable (fun z₁ : Fin kStar → ℝ =>
              E_dr.indicator (fun z₁ => ENNReal.ofReal (Real.exp (2 * driftedWalk 1 z₁ kStar))) z₁) (stdWalkMeasure kStar) :=
            ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
              (measurable_const.mul (measurable_driftedWalk 1 kStar)))).indicator hE_dr_meas).aemeasurable
          have hm2 : AEMeasurable (fun z₂ : Fin (K - kStar) → ℝ =>
              Stay.indicator (fun _ => (1 : ℝ≥0∞)) z₂) (stdWalkMeasure (K - kStar)) :=
            (measurable_const.indicator hStay_meas).aemeasurable
          rw [← MeasureTheory.lintegral_prod_mul hm1 hm2]
      _ ≤ ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧ y ≤ driftedWalk 1 z kStar}).indicator
              (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
            ∂(stdWalkMeasure K) := by
          gcongr
          rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
          refine lintegral_mono fun ⟨z₁, z₂⟩ => ?_
          by_cases h12 : z₁ ∈ E_dr ∧ z₂ ∈ Stay
          · have hfm : firstMaxAt 1 (e (z₁, z₂)) kStar ∧ y ≤ driftedWalk 1 (e (z₁, z₂)) kStar := by
              have hwk : driftedWalk 1 (e (z₁, z₂)) kStar = driftedWalk 1 z₁ kStar := by
                unfold driftedWalk; rw [walkSum_split_le hkK z₁ z₂ le_rfl]
              refine ⟨⟨fun j hj => ?_, fun j hkj hjK => ?_⟩, hwk ▸ h12.1.2⟩
              · rw [hwk]; unfold driftedWalk; rw [walkSum_split_le hkK z₁ z₂ (le_of_lt hj)]
                exact h12.1.1 j (Finset.mem_range.mpr hj)
              · rw [hwk]; rcases eq_or_lt_of_le hkj with rfl | hlt
                · rw [hwk]
                · have hsplit : driftedWalk 1 (e (z₁, z₂)) j = driftedWalk 1 z₁ kStar + driftedWalk 1 z₂ (j - kStar) := by
                    unfold driftedWalk
                    have h := walkSum_split_add hkK z₁ z₂ (j - kStar)
                    rw [show kStar + (j - kStar) = j by omega] at h
                    rw [h]; push_cast [Nat.cast_sub hkj]; ring
                  rw [hsplit]
                  linarith [h12.2 (j - kStar) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
            rw [Set.indicator_of_mem h12.1, Set.indicator_of_mem h12.2, mul_one, Set.indicator_of_mem hfm]
            apply ENNReal.ofReal_le_ofReal
            have hwk : driftedWalk 1 (e (z₁, z₂)) kStar = driftedWalk 1 z₁ kStar := by
              unfold driftedWalk; rw [walkSum_split_le hkK z₁ z₂ le_rfl]
            rw [← hwk, show Real.exp (2 * driftedWalk 1 (e (z₁, z₂)) kStar) = (Real.exp (driftedWalk 1 (e (z₁, z₂)) kStar)) ^ 2 by
              rw [sq, ← Real.exp_add]; congr 1; ring]
            exact pow_le_pow_left₀ (Real.exp_pos _).le (Finset.single_le_sum (f := fun j => Real.exp (driftedWalk 1 (e (z₁, z₂)) j))
              (fun _ _ => (Real.exp_pos _).le) (Finset.mem_range.mpr (by omega))) 2
          · by_cases h1 : z₁ ∈ E_dr
            · have h2 : z₂ ∉ Stay := fun h => h12 ⟨h1, h⟩
              rw [Set.indicator_of_notMem h2, mul_zero]; exact bot_le
            · rw [Set.indicator_of_notMem h1, zero_mul]; exact bot_le
  have hsum_le : ENNReal.ofReal (4 / 5 : ℝ) * ∑ kStar ∈ Finset.Icc 1 K,
        stdWalkMeasure kStar {w : Fin kStar → ℝ | (∀ r ∈ Finset.Icc 1 kStar, 0 < walkSum w r) ∧ y ≤ walkSum w kStar} ≤
      ENNReal.ofReal ((2 : ℝ) ^ 71 * (Real.sqrt (K : ℝ) * Real.exp (-y ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum hterm).trans hfull
  have hmul := mul_le_mul_of_nonneg_left hsum_le (zero_le (a := ENNReal.ofReal (5 / 4 : ℝ)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), show (5 / 4 : ℝ) * (4 / 5 : ℝ) = 1 by norm_num,
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by norm_num)] at hmul
  simpa [mul_assoc] using hmul


end

/-- Concrete non-vacuity witness for `LastExitBallotSum`: exercises `premax_ballot_sum_le`
at `K = 10 ^ 7`, `y = √(2 * 10 ^ 7)`. -/
example :
    ∑ kStar ∈ Finset.Icc 1 (10 ^ 7),
      stdWalkMeasure kStar {w : Fin kStar → ℝ |
        (∀ r ∈ Finset.Icc 1 kStar, 0 < walkSum w r) ∧ Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ)) ≤ walkSum w kStar} ≤
      ENNReal.ofReal ((5 / 4 : ℝ) * (2 : ℝ) ^ 71 *
        (Real.sqrt ((10 ^ 7 : ℕ) : ℝ) * Real.exp (-(Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ))) ^ 2 / ((10 ^ 7 : ℕ) : ℝ)) +
          1 / ((10 ^ 7 : ℕ) : ℝ))) :=
  premax_ballot_sum_le le_rfl le_rfl

end BallotBessel.OmniSqrt2
