/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.BallotFirstPassage

set_option autoImplicit false

/-!
# Drifted Joint First-Max & Summed Ballot Maximum Density (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) completion of Pillar 1 of `785` Thm. 2B:

1. `discrete_drifted_first_max_bound`: joint first-maximum probability at step `k_* ∈ [1, K]`
   for the drifted Gaussian walk `Y_j = S_j - j`:
   `P(firstMaxAt 1 z k_* ∧ Y_{k_*} ∈ [y, y + 1)) ≤ 64 ((y + √k_*) / k_*^{3/2}) exp(-2 y - k_* - y² / k_*)`;
2. `discrete_ballot_max_density_sum`: summing `e^{k_*} P(first max at k_*, Y_{k_*} ∈ [y, y + 1))`
   over `k_* ∈ {1, ..., K}` (for `y ≥ √(2 K)`) gives the exact ballot maximum density bound
   `ρ_max(y) ≤ 256 (√K / y) exp(-2 y - y² / K)`;
3. `discrete_single_walk_max_density_sum`: unweighted single-walk maximum bin bound
   `P(walkMax 1 z K ∈ [y, y + 1)) ≤ 256 (√K / y) exp(-2 y - y² / K)`.
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-- **Drifted Walk Joint First-Max Bound at Step `kStar`:**
For `1 ≤ kStar ≤ K` and `y ≥ 0`:
`P(firstMaxAt 1 z kStar ∧ Y_{kStar} ∈ [y, y + 1)) ≤ 64 ((y + √kStar) / kStar^{3/2}) exp(-2 y - kStar - y² / kStar)`. -/
theorem discrete_drifted_first_max_bound {K kStar : ℕ} (hk1 : 1 ≤ kStar) (hkK : kStar ≤ K)
    {y : ℝ} (hy : 0 ≤ y) :
    stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} ≤
      ENNReal.ofReal (64 * ((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
        Real.exp (-2 * y - (kStar : ℝ) - y ^ 2 / (kStar : ℝ))) := by
  set Pref : Set (Fin kStar → ℝ) :=
    {z₁ | (∀ j < kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar) ∧
      driftedWalk 1 z₁ kStar ∈ Ico y (y + 1)}
  have hPref_meas : MeasurableSet Pref := by
    have h1 : MeasurableSet {z₁ : Fin kStar → ℝ | ∀ j < kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar} := by
      have heq : {z₁ : Fin kStar → ℝ | ∀ j < kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar} =
          ⋂ j ∈ Finset.range kStar, {z₁ : Fin kStar → ℝ | driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar} := by
        ext z₁; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun j _ =>
        measurableSet_lt (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)
    exact h1.inter (measurableSet_Ico.preimage (measurable_driftedWalk 1 kStar))
  have hmp := stdWalkMeasure_split_mp (K := K) (k := kStar) hkK
  have hproj : stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} ≤
      stdWalkMeasure kStar Pref := by
    set Big : Set (Fin K → ℝ) := (splitMeasEquiv hkK) '' (Pref ×ˢ Set.univ)
    have hBig_meas : MeasurableSet Big := by
      have heq : Big = (splitMeasEquiv hkK).symm ⁻¹' (Pref ×ˢ Set.univ) := by
        ext z; simp only [Big, mem_image, mem_preimage]
        exact ⟨fun ⟨p, hp, hpeq⟩ => by rw [← hpeq, (splitMeasEquiv hkK).symm_apply_apply]; exact hp,
          fun hz => ⟨(splitMeasEquiv hkK).symm z, hz, (splitMeasEquiv hkK).apply_symm_apply z⟩⟩
      rw [heq]
      exact (hPref_meas.prod MeasurableSet.univ).preimage (splitMeasEquiv hkK).symm.measurable
    have hsub : {z : Fin K → ℝ | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} ⊆ Big := by
      intro z ⟨hfmax, hmem⟩
      refine ⟨(splitMeasEquiv hkK).symm z, ⟨?_, trivial⟩, (splitMeasEquiv hkK).apply_symm_apply z⟩
      set p := (splitMeasEquiv hkK).symm z
      have hpz : splitMeasEquiv hkK p = z := (splitMeasEquiv hkK).apply_symm_apply z
      have hwalk_eq : ∀ j ≤ kStar, driftedWalk 1 p.1 j = driftedWalk 1 z j := by
        intro j hj
        unfold driftedWalk
        have := walkSum_split_le hkK p.1 p.2 hj
        rw [hpz] at this; rw [this]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hwalk_eq j (le_of_lt hj), hwalk_eq kStar le_rfl]; exact hfmax.1 j hj
      · rw [hwalk_eq kStar le_rfl]; exact hmem
    calc stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}
        ≤ stdWalkMeasure K Big := measure_mono hsub
      _ = ((stdWalkMeasure kStar).prod (stdWalkMeasure (K - kStar)))
            (splitMeasEquiv hkK ⁻¹' Big) := (hmp.measure_preimage hBig_meas.nullMeasurableSet).symm
      _ = ((stdWalkMeasure kStar).prod (stdWalkMeasure (K - kStar))) (Pref ×ˢ Set.univ) := by
            congr 1; ext p; simp [Big]
      _ = stdWalkMeasure kStar Pref := by rw [Measure.prod_prod, measure_univ, mul_one]
  -- Apply exact discrete Girsanov tilt `μ = 1` on `stdWalkMeasure kStar`
  set F₀ : Set (Fin kStar → ℝ) :=
    {z | (∀ j < kStar, walkSum z j < walkSum z kStar) ∧ walkSum z kStar ∈ Ico y (y + 1)}
  have hF₀_meas : MeasurableSet F₀ := by
    have h1 : MeasurableSet {z : Fin kStar → ℝ | ∀ j < kStar, walkSum z j < walkSum z kStar} := by
      have heq : {z : Fin kStar → ℝ | ∀ j < kStar, walkSum z j < walkSum z kStar} =
          ⋂ j ∈ Finset.range kStar, {z : Fin kStar → ℝ | walkSum z j < walkSum z kStar} := by
        ext z; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun j _ =>
        measurableSet_lt (measurable_walkSum j) (measurable_walkSum kStar)
    exact h1.inter (measurableSet_Ico.preimage (measurable_walkSum kStar))
  have hsub_shift : ∀ z : Fin kStar → ℝ, ∀ j ≤ kStar,
      walkSum (fun i => z i - 1) j = driftedWalk 1 z j := by
    intro z j hj
    unfold driftedWalk walkSum
    have h1 : ∀ i : Fin kStar, (if i.val < j then z i - 1 else 0) =
        (if i.val < j then z i else 0) - (if i.val < j then (1 : ℝ) else 0) := by
      intro i; split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hcard : (Finset.univ.filter (fun i : Fin kStar => i.val < j)).card = j := by
      have hbij : Finset.univ.filter (fun i : Fin kStar => i.val < j) =
          Finset.image (fun r : Fin j => (⟨r.val, lt_of_lt_of_le r.isLt hj⟩ : Fin kStar)) Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨r, rfl⟩; exact r.isLt
      rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))]
      simp
    rw [hcard]; ring
  have hgirs : stdWalkMeasure kStar Pref =
      ∫⁻ z, F₀.indicator (fun _ => (1 : ℝ≥0∞)) z *
        ENNReal.ofReal (Real.exp (-2 * 1 * walkSum z kStar - (kStar : ℝ) * 1 ^ 2)) ∂(stdWalkMeasure kStar) := by
    have h := stdWalkMeasure_girsanov_tilt (K := kStar) (μ := 1)
      (f := F₀.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hF₀_meas)
    have hpre : (fun z : Fin kStar → ℝ => F₀.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => z i - 1)) =
        Pref.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext z
      have hiff : (fun i => z i - 1) ∈ F₀ ↔ z ∈ Pref := by
        simp only [F₀, Pref, mem_ofPred_eq]
        refine and_congr (forall₂_congr fun j hj => ?_) ?_
        · rw [hsub_shift z j (le_of_lt hj), hsub_shift z kStar le_rfl]
        · rw [hsub_shift z kStar le_rfl]
      by_cases hz : z ∈ Pref
      · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (fun hm => hz (hiff.mp hm)), Set.indicator_of_notMem hz]
    rw [hpre, lintegral_indicator_const hPref_meas (1 : ℝ≥0∞), one_mul] at h
    exact h
  have hbound : stdWalkMeasure kStar Pref ≤
      ENNReal.ofReal (Real.exp (-2 * y - (kStar : ℝ))) * stdWalkMeasure kStar F₀ := by
    rw [hgirs, ← lintegral_indicator_const hF₀_meas]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ F₀
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, one_mul]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hz.2.1]))
    · rw [Set.indicator_of_notMem hz, zero_mul]; exact bot_le
  refine le_trans hproj (le_trans hbound ?_)
  calc ENNReal.ofReal (Real.exp (-2 * y - (kStar : ℝ))) * stdWalkMeasure kStar F₀
      ≤ ENNReal.ofReal (Real.exp (-2 * y - (kStar : ℝ))) *
          ENNReal.ofReal (64 * ((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
            Real.exp (-y ^ 2 / (kStar : ℝ))) := by
          gcongr; exact discrete_ballot_tail_bound hk1 hy
    _ = ENNReal.ofReal (64 * ((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
          Real.exp (-2 * y - (kStar : ℝ) - y ^ 2 / (kStar : ℝ))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          have hexp : Real.exp (-2 * y - (kStar : ℝ)) * Real.exp (-y ^ 2 / (kStar : ℝ)) =
              Real.exp (-2 * y - (kStar : ℝ) - y ^ 2 / (kStar : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-2 * y - (kStar : ℝ)) *
                (64 * ((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
                  Real.exp (-y ^ 2 / (kStar : ℝ)))
              = 64 * ((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
                  (Real.exp (-2 * y - (kStar : ℝ)) * Real.exp (-y ^ 2 / (kStar : ℝ))) := by ring
            _ = _ := by rw [hexp]

/-- Endpoint marginal bound at `kStar = K` (avoids any `y / K` overshoot for large `y`). -/
lemma discrete_drifted_endpoint_bound {K : ℕ} (hK : 1 ≤ K) {y : ℝ} (hy : 0 < y) :
    stdWalkMeasure K {z | firstMaxAt 1 z K ∧ driftedWalk 1 z K ∈ Ico y (y + 1)} ≤
      ENNReal.ofReal ((Real.sqrt (K : ℝ) / (2 * Real.sqrt Real.pi * y)) *
        Real.exp (-2 * y - (K : ℝ) - y ^ 2 / (K : ℝ))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : {z : Fin K → ℝ | firstMaxAt 1 z K ∧ driftedWalk 1 z K ∈ Ico y (y + 1)} ⊆
      {z | y + (K : ℝ) < walkSum z K} ∪ {z | walkSum z K = y + (K : ℝ)} := by
    intro z ⟨_, hlo, _⟩
    have hge : y + (K : ℝ) ≤ walkSum z K := by unfold driftedWalk at hlo; linarith
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq.symm
  have hnull : stdWalkMeasure K {z | walkSum z K = y + (K : ℝ)} = 0 := by
    have hlaw := stdWalkSum_hasLaw (K := K) (k := K) le_rfl
    have hv_ne : ((K : ℝ≥0) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)
    have hmap : stdWalkMeasure K {z | walkSum z K = y + (K : ℝ)} =
        gaussianReal 0 ((K : ℝ≥0) / 2) {y + (K : ℝ)} := by
      rw [← hlaw.map_eq, Measure.map_apply (measurable_walkSum K) (measurableSet_singleton _)]; rfl
    rw [hmap, gaussianReal_apply_eq_integral 0 hv_ne]
    simp
  have hle_tail : stdWalkMeasure K {z | firstMaxAt 1 z K ∧ driftedWalk 1 z K ∈ Ico y (y + 1)} ≤
      stdWalkMeasure K {z | y + (K : ℝ) < walkSum z K} := by
    calc stdWalkMeasure K {z | firstMaxAt 1 z K ∧ driftedWalk 1 z K ∈ Ico y (y + 1)}
        ≤ stdWalkMeasure K ({z | y + (K : ℝ) < walkSum z K} ∪ {z | walkSum z K = y + (K : ℝ)}) :=
            measure_mono hsub
      _ ≤ stdWalkMeasure K {z | y + (K : ℝ) < walkSum z K} +
            stdWalkMeasure K {z | walkSum z K = y + (K : ℝ)} := measure_union_le _ _
      _ = stdWalkMeasure K {z | y + (K : ℝ) < walkSum z K} := by rw [hnull, add_zero]
  refine le_trans hle_tail ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  have hm := stdWalkSum_tail_le_mills (K := K) (k := K) (by omega) le_rfl (show 0 < y + (K : ℝ) by linarith)
  refine le_trans hm ?_
  have hexp_eq : -(y + (K : ℝ)) ^ 2 / (K : ℝ) = -2 * y - (K : ℝ) - y ^ 2 / (K : ℝ) := by
    field_simp [hKpos.ne']; ring
  rw [hexp_eq]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  gcongr
  linarith

/-- Monotonicity of `s ↦ firstPassageDensity y s` on `(0, 2 y² / 3]`. -/
lemma firstPassageDensity_monoOn {y : ℝ} (hy : 0 < y) :
    MonotoneOn (firstPassageDensity y) (Ioc 0 (2 * y ^ 2 / 3)) := by
  have hdiff : ∀ s ∈ Ioo 0 (2 * y ^ 2 / 3),
      HasDerivAt (firstPassageDensity y)
        ((y / (Real.sqrt Real.pi * s ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / s) *
          ((2 * y ^ 2 - 3 * s) / (2 * s ^ 2))) s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hpow : HasDerivAt (fun t : ℝ => t ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ) - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs0.ne')
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-y ^ 2 / t))
        (Real.exp (-y ^ 2 / s) * (y ^ 2 / s ^ 2)) s := by
      have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs0.ne'
      have harg : HasDerivAt (fun t : ℝ => -y ^ 2 / t) (y ^ 2 / s ^ 2) s := by
        convert hinv.const_mul (-y ^ 2) using 1
        · ext t; ring
        · ring
      exact harg.exp
    have hprod := (hpow.mul hexp).const_mul (y / Real.sqrt Real.pi)
    have hderiv_rew : HasDerivAt (firstPassageDensity y)
        ((y / Real.sqrt Real.pi) *
          ((-(3 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ) - 1)) * Real.exp (-y ^ 2 / s) +
            s ^ (-(3 / 2 : ℝ)) * (Real.exp (-y ^ 2 / s) * (y ^ 2 / s ^ 2)))) s := by
      refine hprod.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs0] with t ht
      simp only [Pi.mul_apply]; unfold firstPassageDensity
      rw [Real.rpow_neg (le_of_lt ht)]; ring
    convert hderiv_rew using 1
    have hpow_neg : s ^ (-(3 / 2 : ℝ)) = (s ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg hs0.le _
    have hpow_step : s ^ (-(3 / 2 : ℝ) - 1) = (s ^ (3 / 2 : ℝ))⁻¹ / s := by
      rw [Real.rpow_sub hs0, hpow_neg, Real.rpow_one]
    rw [hpow_neg, hpow_step]
    field_simp [hs0.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.rpow_pos_of_pos hs0 _).ne']
    ring
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  have hcont : ContinuousOn (firstPassageDensity y) (Icc a b) := by
    unfold firstPassageDensity
    refine (continuousOn_const.div (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun (s : ℝ) (hs : s ∈ Icc a b) =>
        Or.inl (lt_of_lt_of_le ha.1 hs.1).ne'))
      fun (s : ℝ) (hs : s ∈ Icc a b) => ne_of_gt (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
        (Real.rpow_pos_of_pos (lt_of_lt_of_le ha.1 hs.1) _))).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun (s : ℝ) (hs : s ∈ Icc a b) =>
          (lt_of_lt_of_le ha.1 hs.1).ne'))
  have hmono_Icc := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
    (fun s hs => by
      rw [interior_Icc] at hs
      exact ((hdiff s ⟨lt_trans ha.1 hs.1, lt_of_lt_of_le hs.2 hb.2⟩).differentiableAt).differentiableWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs
      have hs_in : s ∈ Ioo 0 (2 * y ^ 2 / 3) := ⟨lt_trans ha.1 hs.1, lt_of_lt_of_le hs.2 hb.2⟩
      rw [(hdiff s hs_in).deriv]
      have hnum : 0 ≤ 2 * y ^ 2 - 3 * s := by linarith [hs_in.2]
      have hs0 : 0 < s := hs_in.1
      positivity)
  exact hmono_Icc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Summed Ballot Maximum Density Bound (`discrete_ballot_max_density_sum`):**
Summing over first-maximum step `k_* ∈ {1, ..., K}` (with the `e^{k_*}` BRW branching weight!)
for ALL `K ≥ 1` and `y ≥ √(2 K)`:
`∑_{k_*=1}^K e^{k_*} P(firstMaxAt 1 z k_* ∧ Y_{k_*} ∈ [y, y + 1)) ≤ 256 (√K / y) exp(-2 y - y² / K)`. -/
theorem discrete_ballot_max_density_sum {K : ℕ} (hK : 1 ≤ K) {y : ℝ}
    (hy : Real.sqrt (2 * (K : ℝ)) ≤ y) :
    ∑ kStar ∈ Finset.Icc 1 K,
      ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} ≤
      ENNReal.ofReal (256 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hy
  have hy2_ge : 2 * (K : ℝ) ≤ y ^ 2 := by
    have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hy
    rw [← sq, Real.sq_sqrt (by positivity), ← sq] at h1; exact h1
  -- Split off `kStar = K`
  have hIcc : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : K ∉ Finset.Icc 1 (K - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnot]
  -- Bound the `kStar = K` term via `discrete_drifted_endpoint_bound`
  have hlast : ENNReal.ofReal (Real.exp (K : ℝ)) *
      stdWalkMeasure K {z | firstMaxAt 1 z K ∧ driftedWalk 1 z K ∈ Ico y (y + 1)} ≤
      ENNReal.ofReal ((Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) := by
    have hmul_ep : ENNReal.ofReal (Real.exp (K : ℝ)) *
        stdWalkMeasure K {z | firstMaxAt 1 z K ∧ driftedWalk 1 z K ∈ Ico y (y + 1)} ≤
        ENNReal.ofReal (Real.exp (K : ℝ)) *
          ENNReal.ofReal ((Real.sqrt (K : ℝ) / (2 * Real.sqrt Real.pi * y)) *
            Real.exp (-2 * y - (K : ℝ) - y ^ 2 / (K : ℝ))) := by
      gcongr; exact discrete_drifted_endpoint_bound hK hy_pos
    refine le_trans hmul_ep ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp (K : ℝ) * Real.exp (-2 * y - (K : ℝ) - y ^ 2 / (K : ℝ)) =
        Real.exp (-2 * y - y ^ 2 / (K : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcoeff : Real.sqrt (K : ℝ) / (2 * Real.sqrt Real.pi * y) ≤ Real.sqrt (K : ℝ) / y := by
      have h1 : 1 ≤ 2 * Real.sqrt Real.pi := by
        have : (1 : ℝ) ≤ Real.sqrt Real.pi := by
          rw [Real.le_sqrt zero_le_one Real.pi_pos.le]; linarith [Real.pi_gt_three]
        linarith
      rw [div_le_div_iff₀ (by positivity) hy_pos]
      have hnn : 0 ≤ Real.sqrt (K : ℝ) * y := by positivity
      have hm := mul_le_mul_of_nonneg_left h1 hnn
      linarith
    calc Real.exp (K : ℝ) * ((Real.sqrt (K : ℝ) / (2 * Real.sqrt Real.pi * y)) *
          Real.exp (-2 * y - (K : ℝ) - y ^ 2 / (K : ℝ)))
        = (Real.sqrt (K : ℝ) / (2 * Real.sqrt Real.pi * y)) *
          (Real.exp (K : ℝ) * Real.exp (-2 * y - (K : ℝ) - y ^ 2 / (K : ℝ))) := by ring
      _ = (Real.sqrt (K : ℝ) / (2 * Real.sqrt Real.pi * y)) * Real.exp (-2 * y - y ^ 2 / (K : ℝ)) := by
          rw [hexp]
      _ ≤ (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  -- Bound each `kStar ∈ [1, K - 1]` by `128 √π e^{-2 y} * ∫_{kStar}^{kStar+1} firstPassageDensity y s ds`
  have hbulk : ∑ kStar ∈ Finset.Icc 1 (K - 1),
      ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} ≤
      ENNReal.ofReal (128 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) := by
    have hterm : ∀ kStar ∈ Finset.Icc 1 (K - 1),
        ENNReal.ofReal (Real.exp (kStar : ℝ)) *
          stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} ≤
        ENNReal.ofReal (128 * Real.sqrt Real.pi * Real.exp (-2 * y) *
          ∫ s in Ioc (kStar : ℝ) ((kStar : ℝ) + 1), firstPassageDensity y s) := by
      intro kStar hk
      have hk' := Finset.mem_Icc.mp hk
      have hk_le_K : kStar ≤ K := by omega
      have hbd := discrete_drifted_first_max_bound hk'.1 hk_le_K hy_pos.le
      have hmul_bd : ENNReal.ofReal (Real.exp (kStar : ℝ)) *
          stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} ≤
          ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            ENNReal.ofReal (64 * ((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
              Real.exp (-2 * y - (kStar : ℝ) - y ^ 2 / (kStar : ℝ))) := by gcongr
      refine le_trans hmul_bd ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      have hexp : Real.exp (kStar : ℝ) * Real.exp (-2 * y - (kStar : ℝ) - y ^ 2 / (kStar : ℝ)) =
          Real.exp (-2 * y) * Real.exp (-y ^ 2 / (kStar : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hrt_le : Real.sqrt (kStar : ℝ) ≤ y := by
        have h1 : (kStar : ℝ) ≤ 2 * (K : ℝ) := by
          have : (kStar : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_le_K
          linarith
        exact le_trans (Real.sqrt_le_sqrt h1) hy
      have hfp_le_int : firstPassageDensity y (kStar : ℝ) ≤
          ∫ s in Ioc (kStar : ℝ) ((kStar : ℝ) + 1), firstPassageDensity y s := by
        have hmono := firstPassageDensity_monoOn hy_pos
        have hk_pos : (0 : ℝ) < (kStar : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk1_le : (kStar : ℝ) + 1 ≤ 2 * y ^ 2 / 3 := by
          have h1 : (kStar : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (by omega : kStar + 1 ≤ K)
          linarith
        have hpt : ∀ s ∈ Ioc (kStar : ℝ) ((kStar : ℝ) + 1),
            firstPassageDensity y (kStar : ℝ) ≤ firstPassageDensity y s := fun s hs =>
          hmono ⟨hk_pos, by linarith⟩ ⟨lt_trans hk_pos hs.1, le_trans hs.2 hk1_le⟩ hs.1.le
        have hint : IntegrableOn (firstPassageDensity y) (Ioc (kStar : ℝ) ((kStar : ℝ) + 1)) := by
          have hcont : ContinuousOn (firstPassageDensity y) (Icc (kStar : ℝ) ((kStar : ℝ) + 1)) := by
            unfold firstPassageDensity
            refine (continuousOn_const.div (continuousOn_const.mul
              (ContinuousOn.rpow_const continuousOn_id fun (s : ℝ) (hs : s ∈ Icc (kStar : ℝ) ((kStar : ℝ) + 1)) =>
                Or.inl (lt_of_lt_of_le hk_pos hs.1).ne'))
              fun (s : ℝ) (hs : s ∈ Icc (kStar : ℝ) ((kStar : ℝ) + 1)) =>
                ne_of_gt (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
                  (Real.rpow_pos_of_pos (lt_of_lt_of_le hk_pos hs.1) _))).mul
              (Real.continuous_exp.comp_continuousOn
                (continuousOn_const.div continuousOn_id fun (s : ℝ) (hs : s ∈ Icc (kStar : ℝ) ((kStar : ℝ) + 1)) =>
                  (lt_of_lt_of_le hk_pos hs.1).ne'))
          exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hm := setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Ioc hpt
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)] at hm
        have hlen : (kStar : ℝ) + 1 - (kStar : ℝ) = 1 := by ring
        rw [hlen, one_smul] at hm
        exact hm
      have hfp_eq : 128 * Real.sqrt Real.pi * Real.exp (-2 * y) * firstPassageDensity y (kStar : ℝ) =
          128 * (y / (kStar : ℝ) ^ (3 / 2 : ℝ)) * (Real.exp (-2 * y) * Real.exp (-y ^ 2 / (kStar : ℝ))) := by
        unfold firstPassageDensity
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      calc Real.exp (kStar : ℝ) * (64 * ((y + Real.sqrt (kStar : ℝ)) / (kStar : ℝ) ^ (3 / 2 : ℝ)) *
            Real.exp (-2 * y - (kStar : ℝ) - y ^ 2 / (kStar : ℝ)))
          = 64 * ((y + Real.sqrt (kStar : ℝ)) / (kStar : ℝ) ^ (3 / 2 : ℝ)) *
            (Real.exp (-2 * y) * Real.exp (-y ^ 2 / (kStar : ℝ))) := by rw [← hexp]; ring
        _ ≤ 128 * (y / (kStar : ℝ) ^ (3 / 2 : ℝ)) *
            (Real.exp (-2 * y) * Real.exp (-y ^ 2 / (kStar : ℝ))) := by
            have h1 : 64 * ((y + Real.sqrt (kStar : ℝ)) / (kStar : ℝ) ^ (3 / 2 : ℝ)) ≤
                128 * (y / (kStar : ℝ) ^ (3 / 2 : ℝ)) := by
              have hden : 0 < (kStar : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
              rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hden hden]
              nlinarith
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 128 * Real.sqrt Real.pi * Real.exp (-2 * y) * firstPassageDensity y (kStar : ℝ) := hfp_eq.symm
        _ ≤ 128 * Real.sqrt Real.pi * Real.exp (-2 * y) *
            ∫ s in Ioc (kStar : ℝ) ((kStar : ℝ) + 1), firstPassageDensity y s :=
            mul_le_mul_of_nonneg_left hfp_le_int (by positivity)
    calc ∑ kStar ∈ Finset.Icc 1 (K - 1),
          ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}
        ≤ ∑ kStar ∈ Finset.Icc 1 (K - 1),
            ENNReal.ofReal (128 * Real.sqrt Real.pi * Real.exp (-2 * y) *
              ∫ s in Ioc (kStar : ℝ) ((kStar : ℝ) + 1), firstPassageDensity y s) :=
            Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ kStar ∈ Finset.Icc 1 (K - 1),
            128 * Real.sqrt Real.pi * Real.exp (-2 * y) *
              ∫ s in Ioc (kStar : ℝ) ((kStar : ℝ) + 1), firstPassageDensity y s) := by
            rw [← ENNReal.ofReal_sum_of_nonneg]
            intro kStar hk
            have hk_pos : (0 : ℝ) < (kStar : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
            exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun s hs =>
              firstPassageDensity_nonneg hy_pos.le (lt_trans hk_pos hs.1))
      _ ≤ ENNReal.ofReal (128 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) := by
            apply ENNReal.ofReal_le_ofReal
            rw [← Finset.mul_sum]
            have htele : ∑ kStar ∈ Finset.Icc 1 (K - 1),
                ∫ s in Ioc (kStar : ℝ) ((kStar : ℝ) + 1), firstPassageDensity y s =
                ∫ s in Ioc (1 : ℝ) (K : ℝ), firstPassageDensity y s := by
              have hgen : ∀ M : ℕ, 1 ≤ M →
                  ∑ kStar ∈ Finset.Icc 1 (M - 1),
                    ∫ s in Ioc (kStar : ℝ) ((kStar : ℝ) + 1), firstPassageDensity y s =
                    ∫ s in Ioc (1 : ℝ) (M : ℝ), firstPassageDensity y s := by
                intro M hM
                induction M with
                | zero => omega
                | succ M ih =>
                  by_cases hM0 : M = 0
                  · subst hM0; simp
                  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
                  have hIccM : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
                    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  have hnotM : M ∉ Finset.Icc 1 (M - 1) := by simp only [Finset.mem_Icc]; omega
                  simp only [Nat.add_sub_cancel]
                  rw [hIccM, Finset.sum_insert hnotM, ih hM1, add_comm]
                  have hunion : Ioc (1 : ℝ) (M : ℝ) ∪ Ioc (M : ℝ) ((M : ℝ) + 1) =
                      Ioc (1 : ℝ) (((M + 1 : ℕ) : ℝ)) := by
                    push_cast; exact Set.Ioc_union_Ioc_eq_Ioc (by exact_mod_cast hM1) (by linarith)
                  have hdisj : Disjoint (Ioc (1 : ℝ) (M : ℝ)) (Ioc (M : ℝ) ((M : ℝ) + 1)) :=
                    Set.Ioc_disjoint_Ioc_of_le le_rfl
                  have hcont_on : ∀ a b : ℝ, 0 < a → IntegrableOn (firstPassageDensity y) (Ioc a b) := by
                    intro a b ha
                    have hc : ContinuousOn (firstPassageDensity y) (Icc a b) := by
                      unfold firstPassageDensity
                      refine (continuousOn_const.div (continuousOn_const.mul
                        (ContinuousOn.rpow_const continuousOn_id fun (s : ℝ) (hs : s ∈ Icc a b) =>
                          Or.inl (lt_of_lt_of_le ha hs.1).ne'))
                        fun (s : ℝ) (hs : s ∈ Icc a b) => ne_of_gt (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
                          (Real.rpow_pos_of_pos (lt_of_lt_of_le ha hs.1) _))).mul
                        (Real.continuous_exp.comp_continuousOn
                          (continuousOn_const.div continuousOn_id fun (s : ℝ) (hs : s ∈ Icc a b) =>
                            (lt_of_lt_of_le ha hs.1).ne'))
                    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
                  rw [← setIntegral_union hdisj measurableSet_Ioc
                    (hcont_on 1 (M : ℝ) zero_lt_one) (hcont_on (M : ℝ) ((M : ℝ) + 1) (Nat.cast_pos.mpr hM1)),
                    hunion]
              exact hgen K hK
            rw [htele]
            have hIoc_le_Ioo : ∫ s in Ioc (1 : ℝ) (K : ℝ), firstPassageDensity y s ≤
                ∫ s in Ioo (0 : ℝ) (K : ℝ), firstPassageDensity y s := by
              rw [← integral_Ioc_eq_integral_Ioo]
              have hint_Ioo : IntegrableOn (firstPassageDensity y) (Ioc (0 : ℝ) (K : ℝ)) :=
                (integrableOn_firstPassageDensity hy_pos hKpos).congr_set_ae Ioo_ae_eq_Ioc.symm
              exact setIntegral_mono_set hint_Ioo
                (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => firstPassageDensity_nonneg hy_pos.le hs.1)
                (Eventually.of_forall fun s hs => ⟨lt_trans zero_lt_one hs.1, hs.2⟩)
            have hfp_ub := integral_firstPassageDensity_le hy_pos hKpos
            have htot := le_trans hIoc_le_Ioo hfp_ub
            have hmul := mul_le_mul_of_nonneg_left htot
              (by positivity : (0 : ℝ) ≤ 128 * Real.sqrt Real.pi * Real.exp (-2 * y))
            refine le_trans hmul (le_of_eq ?_)
            have hexp : Real.exp (-2 * y) * Real.exp (-y ^ 2 / (K : ℝ)) =
                Real.exp (-2 * y - y ^ 2 / (K : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
            calc 128 * Real.sqrt Real.pi * Real.exp (-2 * y) *
                    (Real.sqrt (K : ℝ) / (Real.sqrt Real.pi * y) * Real.exp (-y ^ 2 / (K : ℝ)))
                = 128 * (Real.sqrt Real.pi * (Real.sqrt (K : ℝ) / (Real.sqrt Real.pi * y))) *
                    (Real.exp (-2 * y) * Real.exp (-y ^ 2 / (K : ℝ))) := by ring
              _ = 128 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ)) := by
                    rw [hexp]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hy_pos.ne']
  calc ENNReal.ofReal (Real.exp (K : ℝ)) *
          stdWalkMeasure K {z | firstMaxAt 1 z K ∧ driftedWalk 1 z K ∈ Ico y (y + 1)} +
        ∑ kStar ∈ Finset.Icc 1 (K - 1),
          ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}
      ≤ ENNReal.ofReal ((Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) +
          ENNReal.ofReal (128 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) :=
        add_le_add hlast hbulk
    _ = ENNReal.ofReal (129 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (256 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        have hnn : 0 ≤ (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ)) := by positivity
        nlinarith

/-- **Single-Walk Ballot Maximum Bin Density Bound (`discrete_single_walk_max_density_sum`):**
For ALL `K ≥ 1` and `y ≥ √(2 K)`:
`P(walkMax 1 z K ∈ [y, y + 1)) ≤ 256 (√K / y) exp(-2 y - y² / K)`. -/
theorem discrete_single_walk_max_density_sum {K : ℕ} (hK : 1 ≤ K) {y : ℝ}
    (hy : Real.sqrt (2 * (K : ℝ)) ≤ y) :
    stdWalkMeasure K {z | walkMax 1 z K ∈ Ico y (y + 1)} ≤
      ENNReal.ofReal (256 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hy
  have hcover : {z : Fin K → ℝ | walkMax 1 z K ∈ Ico y (y + 1)} ⊆
      ⋃ kStar ∈ Finset.Icc 1 K, {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} := by
    intro z hz
    have hex : ∃ j ≤ K, driftedWalk 1 z j = walkMax 1 z K := by
      have hne : (Finset.range (K + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
      rcases Finset.exists_mem_eq_sup' hne (fun j => driftedWalk 1 z j) with ⟨j, hj, heq⟩
      exact ⟨j, by have := Finset.mem_range.mp hj; omega, heq.symm⟩
    classical
    let kStar := Nat.find hex
    have hk_spec : kStar ≤ K ∧ driftedWalk 1 z kStar = walkMax 1 z K := Nat.find_spec hex
    have hk_pos : 1 ≤ kStar := by
      by_contra h0
      have hk0 : kStar = 0 := by omega
      have hzero : driftedWalk 1 z 0 = 0 := by simp [driftedWalk, walkSum_zero]
      have : walkMax 1 z K = 0 := by rw [← hk_spec.2, hk0, hzero]
      linarith [hz.1]
    refine mem_iUnion₂.mpr ⟨kStar, Finset.mem_Icc.mpr ⟨hk_pos, hk_spec.1⟩, ⟨?_, ?_⟩, ?_⟩
    · intro j hj
      have hle : driftedWalk 1 z j ≤ driftedWalk 1 z kStar := by
        rw [hk_spec.2]; exact walkMax_ge 1 z (le_trans (le_of_lt hj) hk_spec.1)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        exact Nat.find_min hex hj ⟨le_trans (le_of_lt hj) hk_spec.1, heq.trans hk_spec.2⟩
    · intro j _ hjK
      rw [hk_spec.2]; exact walkMax_ge 1 z hjK
    · rw [hk_spec.2]; exact hz
  calc stdWalkMeasure K {z | walkMax 1 z K ∈ Ico y (y + 1)}
      ≤ stdWalkMeasure K (⋃ kStar ∈ Finset.Icc 1 K,
          {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}) := measure_mono hcover
    _ ≤ ∑ kStar ∈ Finset.Icc 1 K,
          stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} :=
          measure_biUnion_finset_le _ _
    _ ≤ ∑ kStar ∈ Finset.Icc 1 K,
          ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} := by
          refine Finset.sum_le_sum fun kStar _ => ?_
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (kStar : ℝ)) := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (Nat.cast_nonneg _))
          calc stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}
              = 1 * stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} := (one_mul _).symm
            _ ≤ ENNReal.ofReal (Real.exp (kStar : ℝ)) *
                stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} := by gcongr
    _ ≤ ENNReal.ofReal (256 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) :=
          discrete_ballot_max_density_sum hK hy

/-- Concrete non-vacuity witness for `BallotDensitySum`: at `K = 2, y = 2 = √(2 K)`, both the
`e^{k_*}`-weighted ballot sum and the single-walk maximum bin probability obey the explicit bound. -/
example :
    stdWalkMeasure 2 {z | walkMax 1 z 2 ∈ Ico 2 (2 + 1)} ≤
      ENNReal.ofReal (256 * (Real.sqrt (2 : ℝ) / 2) * Real.exp (-2 * 2 - 2 ^ 2 / (2 : ℝ))) := by
  refine discrete_single_walk_max_density_sum (K := 2) (by norm_num) ?_
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

end BallotBessel.ProbEngine
