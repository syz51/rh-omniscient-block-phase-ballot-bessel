/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.BallotContinuous

set_option autoImplicit false

/-!
# Discrete Gaussian Walk Cyclic-Ballot Fixed-Step Local Bound (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) discrete ballot first-passage theorem built on `BallotContinuous`:

- `discrete_ballot_tail_bound`: for every `k ≥ 1` and `y ≥ 0`,
  `P_0(∀ j < k, S_j < S_k ∧ S_k ∈ [y, y + 1)) ≤ 64 * ((y + √k) / k^{3/2}) * exp(-y² / k)`.

(Drifted first-maximum bounds and summed ballot maximum density over `k_* ∈ {1, ..., K}` live in
sibling module `BallotDensitySum`.)
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-- **Discrete-Time Gaussian Walk Cyclic-Ballot Tail Bound (`discrete_ballot_tail_bound`):**
For every `k ≥ 1` and `y ≥ 0`:
`P_0(∀ j < k, S_j < S_k ∧ S_k ∈ [y, y + 1)) ≤ 64 * ((y + √k) / k^{3/2}) * exp(-y² / k)`. -/
theorem discrete_ballot_tail_bound {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 ≤ y) :
    stdWalkMeasure k {z | (∀ j < k, walkSum z j < walkSum z k) ∧ walkSum z k ∈ Ico y (y + 1)} ≤
      ENNReal.ofReal (64 * ((y + Real.sqrt (k : ℝ)) / ((k : ℝ) ^ (3 / 2 : ℝ))) *
        Real.exp (-y ^ 2 / (k : ℝ))) := by
  by_cases hk1 : k = 1
  · subst hk1
    have hsub : {z : Fin 1 → ℝ | (∀ j < 1, walkSum z j < walkSum z 1) ∧ walkSum z 1 ∈ Ico y (y + 1)} ⊆
        {z | walkSum z 1 ∈ Ico y (y + 1)} := fun _ h => h.2
    refine le_trans (measure_mono hsub) ?_
    have hlaw := stdWalkSum_hasLaw (K := 1) (k := 1) le_rfl
    have hmap : stdWalkMeasure 1 {z | walkSum z 1 ∈ Ico y (y + 1)} =
        gaussianReal 0 (1 / 2 : ℝ≥0) (Ico y (y + 1)) := by
      have hv : ((1 : ℕ) : ℝ≥0) / 2 = (1 / 2 : ℝ≥0) := by norm_num
      rw [← hv, ← hlaw.map_eq, Measure.map_apply (measurable_walkSum 1) measurableSet_Ico]; rfl
    rw [hmap, gaussianReal_apply_eq_integral 0 (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hpt : ∀ t ∈ Ico y (y + 1), gaussianPDFReal 0 (1 / 2 : ℝ≥0) t ≤
        (Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2) := by
      intro t ht
      have heq : gaussianPDFReal 0 (1 / 2 : ℝ≥0) t = halfGaussPDF t := rfl
      rw [heq, halfGaussPDF_eq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hsq : y ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
      linarith
    have hm := setIntegral_mono_on (integrable_gaussianPDFReal 0 _).integrableOn
      (integrableOn_const (by simp)) measurableSet_Ico hpt
    rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith)] at hm
    have hlen : y + 1 - y = 1 := by ring
    rw [hlen, one_smul] at hm
    refine le_trans hm ?_
    simp only [Nat.cast_one, Real.sqrt_one, Real.one_rpow, div_one]
    have hpi : (Real.sqrt Real.pi)⁻¹ ≤ 1 := by
      have : (1 : ℝ) ≤ Real.sqrt Real.pi := by
        rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
      exact inv_le_one_of_one_le₀ this
    have hc : (1 : ℝ) ≤ 64 * (y + 1) := by linarith
    nlinarith [Real.exp_pos (-y ^ 2)]
  have hk2 : 2 ≤ k := by omega
  -- Step 1: Time reversal turns `{∀ j < k, S_j < S_k}` into `G = {∀ m ∈ [1, k], S_m > 0 ∧ S_k ∈ [y, y+1)}`
  set F : Set (Fin k → ℝ) := {z | (∀ j < k, walkSum z j < walkSum z k) ∧ walkSum z k ∈ Ico y (y + 1)}
  set G : Set (Fin k → ℝ) := {z | (∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m) ∧ walkSum z k ∈ Ico y (y + 1)}
  have hG_meas : MeasurableSet G := by
    have h1 : MeasurableSet {z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m} := by
      have heq : {z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m} =
          {z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < (0 : ℝ) + walkSum z m} := by ext z; simp
      rw [heq]; exact measurableSet_all_pos k 0
    exact h1.inter (measurableSet_Ico.preimage (measurable_walkSum k))
  have hrev_eq : stdWalkMeasure k F = stdWalkMeasure k G := by
    have hmp := stdWalkMeasure_map_perm (K := k) Fin.revPerm
    have hpre : (fun z : Fin k → ℝ => fun j => z (Fin.revPerm j)) ⁻¹' G = F := by
      ext z
      have hsum_rev : ∀ m ≤ k, walkSum (fun j => z (Fin.revPerm j)) m = walkSum z k - walkSum z (k - m) := by
        intro m hm
        have hsub : walkSum z k - walkSum z (k - m) =
            ∑ i : Fin k, if k - m ≤ i.val then z i else 0 := by
          rw [walkSum_eq_sum]; unfold walkSum; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.val < k - m
          · have hnot : ¬ (k - m ≤ i.val) := by omega
            simp [hi, hnot]
          · have hge : k - m ≤ i.val := by omega
            simp [hi, hge]
        rw [hsub]; unfold walkSum
        refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
        have hrv : (Fin.revPerm i).val = k - (i.val + 1) := Fin.val_rev i
        have hiff : i.val < m ↔ k - m ≤ (Fin.revPerm i).val := by rw [hrv]; omega
        simp [hiff]
      simp only [mem_preimage, G, F, Set.mem_ofPred_eq]
      have hsk := hsum_rev k le_rfl
      rw [Nat.sub_self, walkSum_zero, sub_zero] at hsk
      rw [hsk]
      refine and_congr ?_ Iff.rfl
      constructor
      · intro h j hj
        have hm : k - j ∈ Finset.Icc 1 k := by rw [Finset.mem_Icc]; omega
        have := h (k - j) hm
        rw [hsum_rev (k - j) (by omega), show k - (k - j) = j by omega] at this
        linarith
      · intro h m hm
        have hm' := Finset.mem_Icc.mp hm
        rw [hsum_rev m hm'.2]
        linarith [h (k - m) (by omega)]
    rw [← hpre, hmp.measure_preimage hG_meas.nullMeasurableSet]
  rw [hrev_eq]
  -- Step 2: Cyclic shift identity + Girsanov linear tilt `μ = y / k`
  set μ : ℝ := y / (k : ℝ)
  have hμ_nn : 0 ≤ μ := by dsimp [μ]; positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcyc_eq : (k : ℝ≥0∞) * stdWalkMeasure k G =
      ∫⁻ z, (∑ r : Fin k, ((fun w => fun j => w (cyclicShiftPerm k r j)) ⁻¹' G).indicator
        (fun _ => (1 : ℝ≥0∞)) z) ∂(stdWalkMeasure k) := by
    have hmeas_r : ∀ r : Fin k, MeasurableSet ((fun w : Fin k → ℝ => fun j => w (cyclicShiftPerm k r j)) ⁻¹' G) :=
      fun r => hG_meas.preimage (stdWalkMeasure_map_perm (cyclicShiftPerm k r)).measurable
    rw [lintegral_finsetSum _ fun r _ => measurable_const.indicator (hmeas_r r)]
    have heach : ∀ r : Fin k, ∫⁻ z, ((fun w => fun j => w (cyclicShiftPerm k r j)) ⁻¹' G).indicator
        (fun _ => (1 : ℝ≥0∞)) z ∂(stdWalkMeasure k) = stdWalkMeasure k G := by
      intro r
      rw [lintegral_indicator_const (hmeas_r r) (1 : ℝ≥0∞), one_mul]
      exact (stdWalkMeasure_map_perm (cyclicShiftPerm k r)).measure_preimage hG_meas.nullMeasurableSet
    simp [heach]
  set countG : (Fin k → ℝ) → ℝ≥0∞ := fun w =>
    ∑ r : Fin k, ((fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) w
  have hmeas_cG : Measurable countG :=
    Finset.measurable_sum _ fun r _ => measurable_const.indicator
      (hG_meas.preimage (stdWalkMeasure_map_perm (cyclicShiftPerm k r)).measurable)
  have hgirs : ∫⁻ z, countG z ∂(stdWalkMeasure k) =
      ∫⁻ z, countG (fun j => z j + μ) *
        ENNReal.ofReal (Real.exp (-2 * μ * walkSum z k - (k : ℝ) * μ ^ 2)) ∂(stdWalkMeasure k) := by
    have h := stdWalkMeasure_girsanov_tilt (K := k) μ
      (f := fun z => countG (fun j => z j + μ))
      (hmeas_cG.comp (measurable_pi_iff.mpr fun j => (measurable_pi_apply j).add measurable_const))
    have hcancel : (fun z : Fin k → ℝ => countG (fun j => (z j - μ) + μ)) = countG := by
      ext z; congr 1; ext j; ring
    rw [hcancel] at h
    exact h
  have htilt_le : ∫⁻ z, countG z ∂(stdWalkMeasure k) ≤
      ENNReal.ofReal (Real.exp (-y ^ 2 / (k : ℝ))) *
        ∫⁻ z, countG (fun j => z j + μ) ∂(stdWalkMeasure k) := by
    have hmeas_shift : Measurable (fun z : Fin k → ℝ => countG (fun j => z j + μ)) :=
      hmeas_cG.comp (measurable_pi_iff.mpr fun j => (measurable_pi_apply j).add measurable_const)
    rw [hgirs, ← lintegral_const_mul _ hmeas_shift]
    refine lintegral_mono fun z => ?_
    by_cases hsum_in : walkSum (fun j => z j + μ) k ∈ Ico y (y + 1)
    · rw [mul_comm]
      gcongr
      have hlin : walkSum (fun j => z j + μ) k = walkSum z k + y := by
        rw [walkSum_eq_sum, walkSum_eq_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [μ]; field_simp [hk_pos.ne']
      have hz_nn : 0 ≤ walkSum z k := by linarith [hsum_in.1, hlin]
      have hkmu2 : (k : ℝ) * μ ^ 2 = y ^ 2 / (k : ℝ) := by dsimp [μ]; field_simp [hk_pos.ne']
      rw [hkmu2, neg_div]
      nlinarith [hμ_nn, hz_nn]
    · have hzero : countG (fun j => z j + μ) = 0 := by
        dsimp [countG]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hnot : (fun j => z j + μ) ∉ (fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G := by
          intro hmem
          have hsk : walkSum (fun j => (fun i => z i + μ) (cyclicShiftPerm k r j)) k =
              walkSum (fun i => z i + μ) k := by
            rw [walkSum_eq_sum, walkSum_eq_sum]
            exact Fintype.sum_equiv (cyclicShiftPerm k r) _ _ fun _ => rfl
          exact hsum_in (hsk ▸ hmem.2)
        simp [Set.indicator_of_notMem hnot]
      simp [hzero]
  -- Step 3: Split `Fin k` into two overlapping halves of size `m₁ = (k + 1) / 2`, `m₂ = k - m₁`
  set m₁ : ℕ := (k + 1) / 2
  set m₂ : ℕ := k - m₁
  have hm₁_pos : 1 ≤ m₁ := by omega
  have hm₂_pos : 1 ≤ m₂ := by omega
  have hm₁_le : m₁ ≤ k := by omega
  set I₁ : Finset (Fin k) := Finset.univ.filter (fun r : Fin k => k - m₁ ≤ r.val)
  set I₂ : Finset (Fin k) := Finset.univ.filter (fun r : Fin k => r.val < m₁)
  have hcover_I : ∀ r : Fin k, r ∈ I₁ ∨ r ∈ I₂ := by
    intro r; simp only [I₁, I₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  set countI : Finset (Fin k) → (Fin k → ℝ) → ℝ≥0∞ := fun I w =>
    ∑ r ∈ I, ((fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) w
  have hdouble : ∫⁻ z, countG (fun j => z j + μ) ∂(stdWalkMeasure k) ≤
      2 * ∫⁻ z, countI I₁ (fun j => z j + μ) ∂(stdWalkMeasure k) := by
    have hpt : ∀ z : Fin k → ℝ, countG (fun j => z j + μ) ≤
        countI I₁ (fun j => z j + μ) + countI I₂ (fun j => z j + μ) := by
      intro z; dsimp [countG, countI]
      have hunion : Finset.univ ⊆ I₁ ∪ I₂ := fun r _ => Finset.mem_union.mpr (hcover_I r)
      calc ∑ r : Fin k, ((fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) (fun j => z j + μ)
          ≤ ∑ r ∈ I₁ ∪ I₂, ((fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) (fun j => z j + μ) :=
            Finset.sum_le_sum_of_subset hunion
        _ = (∑ r ∈ I₁, ((fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) (fun j => z j + μ)) +
            (∑ r ∈ (I₁ ∪ I₂) \ I₁, ((fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) (fun j => z j + μ)) := by
            rw [add_comm, Finset.sum_sdiff Finset.subset_union_left]
        _ ≤ (∑ r ∈ I₁, ((fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) (fun j => z j + μ)) +
            (∑ r ∈ I₂, ((fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) (fun j => z j + μ)) := by
            have hsub2 : (I₁ ∪ I₂) \ I₁ ⊆ I₂ := by
              intro r hr
              rcases Finset.mem_sdiff.mp hr with ⟨hu, hn1⟩
              rcases Finset.mem_union.mp hu with h1 | h2
              · exact absurd h1 hn1
              · exact h2
            exact add_le_add le_rfl (Finset.sum_le_sum_of_subset hsub2)
    have hmeas_I : ∀ I : Finset (Fin k), Measurable (fun z : Fin k → ℝ => countI I (fun j => z j + μ)) :=
      fun I => (Finset.measurable_sum _ fun r _ => measurable_const.indicator
        (hG_meas.preimage (stdWalkMeasure_map_perm (cyclicShiftPerm k r)).measurable)).comp
        (measurable_pi_iff.mpr fun j => (measurable_pi_apply j).add measurable_const)
    have hI2_eq_I1 : ∫⁻ z, countI I₂ (fun j => z j + μ) ∂(stdWalkMeasure k) =
        ∫⁻ z, countI I₁ (fun j => z j + μ) ∂(stdWalkMeasure k) := by
      let hshift_r : Fin k := ⟨k - m₁, by omega⟩
      have hshift_val : hshift_r.val = k - m₁ := rfl
      have hmp := stdWalkMeasure_map_perm (K := k) (cyclicShiftPerm k hshift_r)
      let eShift : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
        { toFun := fun z i => z (cyclicShiftPerm k hshift_r i)
          invFun := fun z i => z ((cyclicShiftPerm k hshift_r).symm i)
          left_inv := fun z => by ext i; simp
          right_inv := fun z => by ext i; simp
          measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_apply _
          measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply _ }
      rw [← hmp.lintegral_comp_emb eShift.measurableEmbedding
        (fun z => countI I₂ (fun j => z j + μ))]
      refine lintegral_congr fun z => ?_
      dsimp [countI, eShift]
      refine Finset.sum_nbij (fun r => cyclicShiftPerm k hshift_r r) ?_ ?_ ?_ ?_
      · intro r hr
        have hr' : r.val < m₁ := (Finset.mem_filter.mp hr).2
        simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and]
        have hval : (cyclicShiftPerm k hshift_r r).val = (r.val + (k - m₁)) % k := by
          change (r.val + hshift_r.val) % k = _; rw [hshift_val]
        rw [hval, Nat.mod_eq_of_lt (by omega)]; omega
      · intro a _ b _ hab; exact (cyclicShiftPerm k hshift_r).injective hab
      · intro s hs
        have hs' : k - m₁ ≤ s.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
        have hslt : s.val < k := s.isLt
        refine ⟨⟨s.val - (k - m₁), by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, I₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Fin.ext
          change (s.val - (k - m₁) + hshift_r.val) % k = s.val
          rw [hshift_val]
          have heq : s.val - (k - m₁) + (k - m₁) = s.val := by omega
          rw [heq, Nat.mod_eq_of_lt s.isLt]
      · intro r _
        have hcomp_eq : (fun j => ((fun i => z (cyclicShiftPerm k hshift_r i) + μ) (cyclicShiftPerm k r j))) =
            (fun j => (z (cyclicShiftPerm k (cyclicShiftPerm k hshift_r r) j) + μ)) := by
          ext j; dsimp only; congr 1; congr 1
          apply Fin.ext
          change ((j.val + r.val) % k + hshift_r.val) % k = (j.val + (r.val + hshift_r.val) % k) % k
          rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
        by_cases hmem : (fun j => z (cyclicShiftPerm k (cyclicShiftPerm k hshift_r r) j) + μ) ∈ G
        · have hmem1 : (fun j => z (cyclicShiftPerm k hshift_r j) + μ) ∈
              (fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G := by
            change (fun j => ((fun i => z (cyclicShiftPerm k hshift_r i) + μ) (cyclicShiftPerm k r j))) ∈ G
            rw [hcomp_eq]; exact hmem
          have hmem2 : (fun j => z j + μ) ∈
              (fun v => fun j => v (cyclicShiftPerm k (cyclicShiftPerm k hshift_r r) j)) ⁻¹' G := hmem
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
        · have hmem1 : (fun j => z (cyclicShiftPerm k hshift_r j) + μ) ∉
              (fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G := by
            intro h; apply hmem
            change (fun j => ((fun i => z (cyclicShiftPerm k hshift_r i) + μ) (cyclicShiftPerm k r j))) ∈ G at h
            rwa [hcomp_eq] at h
          have hmem2 : (fun j => z j + μ) ∉
              (fun v => fun j => v (cyclicShiftPerm k (cyclicShiftPerm k hshift_r r) j)) ⁻¹' G := hmem
          rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2]
    calc ∫⁻ z, countG (fun j => z j + μ) ∂(stdWalkMeasure k)
        ≤ ∫⁻ z, (countI I₁ (fun j => z j + μ) + countI I₂ (fun j => z j + μ)) ∂(stdWalkMeasure k) :=
            lintegral_mono hpt
      _ = ∫⁻ z, countI I₁ (fun j => z j + μ) ∂(stdWalkMeasure k) +
            ∫⁻ z, countI I₂ (fun j => z j + μ) ∂(stdWalkMeasure k) :=
            lintegral_add_left (hmeas_I I₁) _
      _ = 2 * ∫⁻ z, countI I₁ (fun j => z j + μ) ∂(stdWalkMeasure k) := by
            rw [hI2_eq_I1, two_mul]
  -- Step 4: Reverse `z ↦ u`, bound `countI I₁` by `L(u₁) * 1_{U_k ∈ [y, y+1)}`, split at `m₁`
  have hI1_bound : ∫⁻ z, countI I₁ (fun j => z j + μ) ∂(stdWalkMeasure k) ≤
      ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ))) *
        ENNReal.ofReal (1 + 18 * ((m₁ : ℝ) * μ + Real.sqrt (m₁ : ℝ))) := by
    have hmp_rev := stdWalkMeasure_map_perm (K := k) Fin.revPerm
    have hmeas_I1 : Measurable (fun z : Fin k → ℝ => countI I₁ (fun j => z j + μ)) :=
      (Finset.measurable_sum _ fun r _ => measurable_const.indicator
        (hG_meas.preimage (stdWalkMeasure_map_perm (cyclicShiftPerm k r)).measurable)).comp
        (measurable_pi_iff.mpr fun j => (measurable_pi_apply j).add measurable_const)
    -- Reindex by `u_i = z_{k - 1 - i}`
    let eRev : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
      { toFun := fun z i => z (Fin.revPerm i)
        invFun := fun z i => z (Fin.revPerm.symm i)
        left_inv := fun z => by ext i; simp
        right_inv := fun z => by ext i; simp
        measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_apply _
        measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply _ }
    rw [← hmp_rev.lintegral_comp_emb eRev.measurableEmbedding
      (fun z => countI I₁ (fun j => z j + μ))]
    dsimp only [eRev]
    set LadFin : (Fin m₁ → ℝ) → ℝ≥0∞ := fun u₁ =>
      ∑ t ∈ Finset.Icc 1 m₁,
        ({v : Fin m₁ → ℝ | ∀ j < t, walkSum (fun i => v i + μ) j < walkSum (fun i => v i + μ) t}).indicator
          (fun _ => (1 : ℝ≥0∞)) u₁
    have hmp_sp := stdWalkMeasure_split_mp (K := k) (k := m₁) hm₁_le
    rw [← hmp_sp.lintegral_comp_emb (splitMeasEquiv hm₁_le).measurableEmbedding
      (fun u => countI I₁ (fun j => u (Fin.revPerm j) + μ))]
    have hmeas_sp : Measurable (fun p : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) =>
        countI I₁ (fun j => splitMeasEquiv hm₁_le p (Fin.revPerm j) + μ)) :=
      (hmeas_I1.comp hmp_rev.measurable).comp (splitMeasEquiv hm₁_le).measurable
    rw [lintegral_prod _ hmeas_sp.aemeasurable]
    have hpt_sp : ∀ (u₁ : Fin m₁ → ℝ) (u₂ : Fin m₂ → ℝ),
        countI I₁ (fun j => splitMeasEquiv hm₁_le (u₁, u₂) (Fin.revPerm j) + μ) ≤
          LadFin u₁ * ({w : Fin m₂ → ℝ | walkSum w m₂ ∈
            Ico (y - (walkSum u₁ m₁ + (k : ℝ) * μ)) (y - (walkSum u₁ m₁ + (k : ℝ) * μ) + 1)}).indicator
            (fun _ => (1 : ℝ≥0∞)) u₂ := by
      intro u₁ u₂
      set u : Fin k → ℝ := splitMeasEquiv hm₁_le (u₁, u₂)
      set w : Fin k → ℝ := fun j => u (Fin.revPerm j) + μ
      have hsum_w : walkSum w k = walkSum u₁ m₁ + walkSum u₂ m₂ + (k : ℝ) * μ := by
        rw [walkSum_eq_sum]
        have hperm := Fintype.sum_equiv Fin.revPerm (fun j : Fin k => u (Fin.revPerm j) + μ)
          (fun i : Fin k => u i + μ) (fun _ => rfl)
        rw [hperm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← walkSum_eq_sum]
        have hsp := walkSum_split_add hm₁_le u₁ u₂ m₂
        rw [show m₁ + m₂ = k by omega] at hsp
        rw [hsp]
      by_cases hwin : walkSum w k ∈ Ico y (y + 1)
      · have hu2_mem : u₂ ∈ {w : Fin m₂ → ℝ | walkSum w m₂ ∈ Ico (y - (walkSum u₁ m₁ + (k : ℝ) * μ))
            (y - (walkSum u₁ m₁ + (k : ℝ) * μ) + 1)} := by
          change walkSum u₂ m₂ ∈ Ico _ _
          rw [hsum_w] at hwin; exact ⟨by linarith [hwin.1], by linarith [hwin.2]⟩
        rw [Set.indicator_of_mem hu2_mem, mul_one]
        dsimp [countI, LadFin]
        have hsum_map : ∑ r ∈ I₁,
            ((fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) w ≤
            ∑ t ∈ Finset.Icc 1 m₁,
              ({v : Fin m₁ → ℝ | ∀ j < t, walkSum (fun i => v i + μ) j < walkSum (fun i => v i + μ) t}).indicator
                (fun _ => (1 : ℝ≥0∞)) u₁ := by
          have hinj : Set.InjOn (fun r : Fin k => k - r.val) I₁ := by
            intro r₁ _ r₂ _ h; apply Fin.ext; dsimp at h; omega
          have hsub_img : I₁.image (fun r : Fin k => k - r.val) ⊆ Finset.Icc 1 m₁ := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨r, hr, rfl⟩
            have hr' : k - m₁ ≤ r.val := (Finset.mem_filter.mp hr).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hterm_le : ∀ r ∈ I₁,
              ((fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) w ≤
              ({v : Fin m₁ → ℝ | ∀ j < k - r.val,
                  walkSum (fun i => v i + μ) j < walkSum (fun i => v i + μ) (k - r.val)}).indicator
                (fun _ => (1 : ℝ≥0∞)) u₁ := by
            intro r hr
            by_cases hmem : w ∈ (fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G
            · rw [Set.indicator_of_mem hmem]
              have hr' : k - m₁ ≤ r.val := (Finset.mem_filter.mp hr).2
              have hlad : u₁ ∈ {v : Fin m₁ → ℝ | ∀ j < k - r.val,
                  walkSum (fun i => v i + μ) j < walkSum (fun i => v i + μ) (k - r.val)} := by
                intro j hj
                set t : ℕ := k - r.val
                have ht_le : t ≤ m₁ := by omega
                have hpos_m : 0 < walkSum (fun i => w (cyclicShiftPerm k r i)) (t - j) :=
                  hmem.1 (t - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                have hcyc_val := walkSum_cyclicShift r w (m := t - j) (by omega)
                have hle_cond : t - j ≤ k - r.val := by omega
                simp only [hle_cond, ite_true] at hcyc_val
                rw [hcyc_val] at hpos_m
                -- Relate `walkSum w (k - s)` to `walkSum u₁ s` for `s ≤ m₁`
                have hrev_u1 : ∀ s ≤ m₁,
                    walkSum w k - walkSum w (k - s) = walkSum (fun i => u₁ i + μ) s := by
                  intro s hs
                  have hsub_w : walkSum w k - walkSum w (k - s) =
                      ∑ i : Fin k, if k - s ≤ i.val then w i else 0 := by
                    rw [walkSum_eq_sum]; unfold walkSum; rw [← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    by_cases hi : i.val < k - s
                    · have hnot : ¬ (k - s ≤ i.val) := by omega
                      simp [hi, hnot]
                    · have hge : k - s ≤ i.val := by omega
                      simp [hi, hge]
                  rw [hsub_w]
                  have hperm_rev : ∑ i : Fin k, (if k - s ≤ i.val then w i else 0) =
                      ∑ i : Fin k, (if i.val < s then u i + μ else 0) := by
                    refine (Fintype.sum_equiv Fin.revPerm
                      (fun i : Fin k => if i.val < s then u i + μ else 0)
                      (fun i : Fin k => if k - s ≤ i.val then w i else 0) fun i => ?_).symm
                    have hrv : (Fin.revPerm i).val = k - (i.val + 1) := Fin.val_rev i
                    have hiff : i.val < s ↔ k - s ≤ (Fin.revPerm i).val := by rw [hrv]; omega
                    have hwv : w (Fin.revPerm i) = u i + μ := by
                      dsimp [w]; simp [Fin.revPerm]
                    rw [hwv]; simp [hiff]
                  rw [hperm_rev]
                  have hlin_u : ∑ i : Fin k, (if i.val < s then u i + μ else 0) =
                      walkSum u s + (s : ℝ) * μ := by
                    have h1 : ∀ i : Fin k, (if i.val < s then u i + μ else 0) =
                        (if i.val < s then u i else 0) + (if i.val < s then μ else 0) := by
                      intro i; split_ifs <;> ring
                    simp_rw [h1]
                    rw [Finset.sum_add_distrib]
                    have hsum_u : (∑ i : Fin k, if i.val < s then u i else 0) = walkSum u s := rfl
                    rw [hsum_u, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                    congr 1
                    have hcard : (Finset.univ.filter (fun i : Fin k => i.val < s)).card = s := by
                      have hbij : Finset.univ.filter (fun i : Fin k => i.val < s) =
                          Finset.image (fun p : Fin s => (⟨p.val, by omega⟩ : Fin k)) Finset.univ := by
                        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                        constructor
                        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
                        · rintro ⟨p, rfl⟩; exact p.isLt
                      rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))]
                      simp
                    rw [hcard]
                  have hlin_u1 : walkSum (fun i => u₁ i + μ) s = walkSum u₁ s + (s : ℝ) * μ := by
                    unfold walkSum
                    have h1 : ∀ i : Fin m₁, (if i.val < s then u₁ i + μ else 0) =
                        (if i.val < s then u₁ i else 0) + (if i.val < s then μ else 0) := by
                      intro i; split_ifs <;> ring
                    simp_rw [h1]
                    rw [Finset.sum_add_distrib]
                    have hsum_u1 : (∑ i : Fin m₁, if i.val < s then u₁ i else 0) = walkSum u₁ s := rfl
                    rw [hsum_u1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                    congr 1
                    have hcard : (Finset.univ.filter (fun i : Fin m₁ => i.val < s)).card = s := by
                      have hbij : Finset.univ.filter (fun i : Fin m₁ => i.val < s) =
                          Finset.image (fun p : Fin s => (⟨p.val, by omega⟩ : Fin m₁)) Finset.univ := by
                        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                        constructor
                        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
                        · rintro ⟨p, rfl⟩; exact p.isLt
                      rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))]
                      simp
                    rw [hcard]
                  rw [hlin_u, hlin_u1, walkSum_split_le hm₁_le u₁ u₂ hs]
                have h1 := hrev_u1 t ht_le
                have h2 := hrev_u1 j (le_trans (le_of_lt hj) ht_le)
                have hkt : k - t = r.val := by omega
                have hkj : k - j = r.val + (t - j) := by omega
                rw [hkt] at h1
                rw [hkj] at h2
                linarith
              rw [Set.indicator_of_mem hlad]
            · rw [Set.indicator_of_notMem hmem]; exact bot_le
          calc ∑ r ∈ I₁, ((fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) w
              ≤ ∑ r ∈ I₁, ({v : Fin m₁ → ℝ | ∀ j < k - r.val,
                  walkSum (fun i => v i + μ) j < walkSum (fun i => v i + μ) (k - r.val)}).indicator
                  (fun _ => (1 : ℝ≥0∞)) u₁ := Finset.sum_le_sum hterm_le
            _ = ∑ t ∈ I₁.image (fun r : Fin k => k - r.val),
                  ({v : Fin m₁ → ℝ | ∀ j < t, walkSum (fun i => v i + μ) j < walkSum (fun i => v i + μ) t}).indicator
                  (fun _ => (1 : ℝ≥0∞)) u₁ :=
                (Finset.sum_image (f := fun t =>
                  ({v : Fin m₁ → ℝ | ∀ j < t, walkSum (fun i => v i + μ) j < walkSum (fun i => v i + μ) t}).indicator
                  (fun _ => (1 : ℝ≥0∞)) u₁) hinj).symm
            _ ≤ ∑ t ∈ Finset.Icc 1 m₁,
                  ({v : Fin m₁ → ℝ | ∀ j < t, walkSum (fun i => v i + μ) j < walkSum (fun i => v i + μ) t}).indicator
                  (fun _ => (1 : ℝ≥0∞)) u₁ := Finset.sum_le_sum_of_subset hsub_img
        exact hsum_map
      · have hzero : countI I₁ w = 0 := by
          dsimp [countI]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hnot : w ∉ (fun v => fun j => v (cyclicShiftPerm k r j)) ⁻¹' G := by
            intro hm
            have hsk : walkSum (fun j => w (cyclicShiftPerm k r j)) k = walkSum w k := by
              rw [walkSum_eq_sum, walkSum_eq_sum]
              exact Fintype.sum_equiv (cyclicShiftPerm k r) _ _ fun _ => rfl
            exact hwin (hsk ▸ hm.2)
          simp [Set.indicator_of_notMem hnot]
        rw [hzero]; exact bot_le
    have hinner_u2 : ∀ u₁ : Fin m₁ → ℝ,
        ∫⁻ u₂, countI I₁ (fun j => splitMeasEquiv hm₁_le (u₁, u₂) (Fin.revPerm j) + μ) ∂(stdWalkMeasure m₂) ≤
          LadFin u₁ * ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ))) := by
      intro u₁
      set a : ℝ := y - (walkSum u₁ m₁ + (k : ℝ) * μ)
      have hmeas_ind : Measurable (fun u₂ : Fin m₂ → ℝ =>
          ({w : Fin m₂ → ℝ | walkSum w m₂ ∈ Ico a (a + 1)}).indicator (fun _ => (1 : ℝ≥0∞)) u₂) :=
        measurable_const.indicator (measurableSet_Ico.preimage (measurable_walkSum m₂))
      calc ∫⁻ u₂, countI I₁ (fun j => splitMeasEquiv hm₁_le (u₁, u₂) (Fin.revPerm j) + μ) ∂(stdWalkMeasure m₂)
          ≤ ∫⁻ u₂, LadFin u₁ * ({w : Fin m₂ → ℝ | walkSum w m₂ ∈ Ico a (a + 1)}).indicator
              (fun _ => (1 : ℝ≥0∞)) u₂ ∂(stdWalkMeasure m₂) := lintegral_mono (hpt_sp u₁)
        _ = LadFin u₁ * stdWalkMeasure m₂ {w | walkSum w m₂ ∈ Ico a (a + 1)} := by
              have hmeas_set : MeasurableSet {w : Fin m₂ → ℝ | walkSum w m₂ ∈ Ico a (a + 1)} :=
                measurableSet_Ico.preimage (measurable_walkSum m₂)
              rw [lintegral_const_mul _ hmeas_ind, lintegral_indicator_const hmeas_set (1 : ℝ≥0∞), one_mul]
        _ ≤ LadFin u₁ * ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ))) := by
              gcongr
              have hlaw := stdWalkSum_hasLaw (K := m₂) (k := m₂) le_rfl
              have hmap : stdWalkMeasure m₂ {w | walkSum w m₂ ∈ Ico a (a + 1)} =
                  gaussianReal 0 ((m₂ : ℝ≥0) / 2) (Ico a (a + 1)) := by
                rw [← hlaw.map_eq, Measure.map_apply (measurable_walkSum m₂) measurableSet_Ico]; rfl
              rw [hmap]
              have hv_ne : ((m₂ : ℝ≥0) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)
              have hbd := gaussianReal_Ico_le hv_ne a zero_le_one
              have hcoe : (2 * Real.pi * (((m₂ : ℝ≥0) / 2 : ℝ≥0) : ℝ)) = Real.pi * (m₂ : ℝ) := by simp; ring
              rw [hcoe] at hbd
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal hbd
    have hmeas_LF : Measurable LadFin := by
      refine Finset.measurable_sum _ fun t _ => measurable_const.indicator ?_
      have heq : {v : Fin m₁ → ℝ | ∀ j < t, walkSum (fun i => v i + μ) j < walkSum (fun i => v i + μ) t} =
          ⋂ j ∈ Finset.range t,
            {v : Fin m₁ → ℝ | walkSum (fun i => v i + μ) j < walkSum (fun i => v i + μ) t} := by
        ext v; simp
      rw [heq]
      have hUm : ∀ s, Measurable (fun v : Fin m₁ → ℝ => walkSum (fun i => v i + μ) s) := fun s =>
        (measurable_walkSum s).comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add measurable_const)
      exact Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (hUm j) (hUm t)
    calc ∫⁻ u₁, (∫⁻ u₂, countI I₁ (fun j => splitMeasEquiv hm₁_le (u₁, u₂) (Fin.revPerm j) + μ) ∂(stdWalkMeasure m₂))
            ∂(stdWalkMeasure m₁)
        ≤ ∫⁻ u₁, LadFin u₁ * ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ))) ∂(stdWalkMeasure m₁) :=
            lintegral_mono hinner_u2
      _ = ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ))) * ∫⁻ u₁, LadFin u₁ ∂(stdWalkMeasure m₁) := by
            rw [lintegral_mul_const _ hmeas_LF, mul_comm]
      _ ≤ ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ))) *
            ENNReal.ofReal (1 + 18 * ((m₁ : ℝ) * μ + Real.sqrt (m₁ : ℝ))) := by
            gcongr; exact lintegral_ladder_count_le m₁ hμ_nn
  -- Step 5: Assemble final constant `2 * 19 / √(π m₂) ≤ 64 / √k` and divide by `k`
  have hcomb : (k : ℝ≥0∞) * stdWalkMeasure k G ≤
      ENNReal.ofReal (64 * ((y + Real.sqrt (k : ℝ)) / Real.sqrt (k : ℝ)) * Real.exp (-y ^ 2 / (k : ℝ))) := by
    calc (k : ℝ≥0∞) * stdWalkMeasure k G
        = ∫⁻ z, countG z ∂(stdWalkMeasure k) := hcyc_eq
      _ ≤ ENNReal.ofReal (Real.exp (-y ^ 2 / (k : ℝ))) *
            (2 * (ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ))) *
              ENNReal.ofReal (1 + 18 * ((m₁ : ℝ) * μ + Real.sqrt (m₁ : ℝ))))) := by
            refine le_trans htilt_le ?_
            gcongr
            exact le_trans hdouble (by gcongr)
      _ = ENNReal.ofReal (Real.exp (-y ^ 2 / (k : ℝ)) *
            (2 * ((1 / Real.sqrt (Real.pi * (m₂ : ℝ))) * (1 + 18 * ((m₁ : ℝ) * μ + Real.sqrt (m₁ : ℝ)))))) := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ ENNReal.ofReal (64 * ((y + Real.sqrt (k : ℝ)) / Real.sqrt (k : ℝ)) * Real.exp (-y ^ 2 / (k : ℝ))) := by
            apply ENNReal.ofReal_le_ofReal
            have hm1_le_k : (m₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm₁_le
            have hm1_mu : (m₁ : ℝ) * μ ≤ y := by
              dsimp [μ]
              have h1 := mul_le_mul_of_nonneg_right hm1_le_k (div_nonneg hy hk_pos.le)
              have h2 : (k : ℝ) * (y / (k : ℝ)) = y := by field_simp [hk_pos.ne']
              linarith
            have hrt_m1 : Real.sqrt (m₁ : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hm1_le_k
            have h1_le_rtk : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
              rw [Real.le_sqrt zero_le_one hk_pos.le]; exact_mod_cast hk
            have hnum : 1 + 18 * ((m₁ : ℝ) * μ + Real.sqrt (m₁ : ℝ)) ≤ 19 * (y + Real.sqrt (k : ℝ)) := by
              linarith
            have hpi_m2 : (k : ℝ) ≤ Real.pi * (m₂ : ℝ) := by
              have hnat : k ≤ 3 * m₂ := by omega
              have hcast : (k : ℝ) ≤ 3 * (m₂ : ℝ) := by exact_mod_cast hnat
              have hm2_nn : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg _
              nlinarith [Real.pi_gt_three]
            have hrt_den : Real.sqrt (k : ℝ) ≤ Real.sqrt (Real.pi * (m₂ : ℝ)) :=
              Real.sqrt_le_sqrt hpi_m2
            have hinv_den : 1 / Real.sqrt (Real.pi * (m₂ : ℝ)) ≤ 1 / Real.sqrt (k : ℝ) :=
              one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk_pos) hrt_den
            have hprod : 2 * ((1 / Real.sqrt (Real.pi * (m₂ : ℝ))) *
                (1 + 18 * ((m₁ : ℝ) * μ + Real.sqrt (m₁ : ℝ)))) ≤
                64 * ((y + Real.sqrt (k : ℝ)) / Real.sqrt (k : ℝ)) := by
              have h1 : (1 / Real.sqrt (Real.pi * (m₂ : ℝ))) * (1 + 18 * ((m₁ : ℝ) * μ + Real.sqrt (m₁ : ℝ))) ≤
                  (1 / Real.sqrt (k : ℝ)) * (19 * (y + Real.sqrt (k : ℝ))) :=
                mul_le_mul hinv_den hnum (by positivity) (by positivity)
              have h2 : 2 * ((1 / Real.sqrt (k : ℝ)) * (19 * (y + Real.sqrt (k : ℝ)))) =
                  38 * ((y + Real.sqrt (k : ℝ)) / Real.sqrt (k : ℝ)) := by ring
              have h3 : (0 : ℝ) ≤ (y + Real.sqrt (k : ℝ)) / Real.sqrt (k : ℝ) := by positivity
              linarith
            calc Real.exp (-y ^ 2 / (k : ℝ)) *
                  (2 * ((1 / Real.sqrt (Real.pi * (m₂ : ℝ))) *
                    (1 + 18 * ((m₁ : ℝ) * μ + Real.sqrt (m₁ : ℝ)))))
                = (2 * ((1 / Real.sqrt (Real.pi * (m₂ : ℝ))) *
                    (1 + 18 * ((m₁ : ℝ) * μ + Real.sqrt (m₁ : ℝ))))) * Real.exp (-y ^ 2 / (k : ℝ)) := by ring
              _ ≤ 64 * ((y + Real.sqrt (k : ℝ)) / Real.sqrt (k : ℝ)) * Real.exp (-y ^ 2 / (k : ℝ)) :=
                  mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
  have hk_ne : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hdiv : stdWalkMeasure k G ≤
      ENNReal.ofReal (64 * ((y + Real.sqrt (k : ℝ)) / Real.sqrt (k : ℝ)) * Real.exp (-y ^ 2 / (k : ℝ))) /
        (k : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hk_ne) (Or.inl hk_top)).mpr (by rw [mul_comm]; exact hcomb)
  refine le_trans hdiv (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hk_pos]
  congr 1
  have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (k : ℝ) * (k : ℝ) := by
    rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_one_add' hk_pos.le (by norm_num)]; norm_num
  rw [hk32]
  field_simp [hk_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']

/-- Concrete non-vacuity witness for `BallotFirstPassage`: instantiates
`discrete_ballot_tail_bound` directly at `k = 2, y = 1`. -/
example :
    stdWalkMeasure 2 {z | (∀ j < 2, walkSum z j < walkSum z 2) ∧ walkSum z 2 ∈ Ico (1 : ℝ) (1 + 1)} ≤
      ENNReal.ofReal (64 * ((1 + Real.sqrt (2 : ℝ)) / ((2 : ℝ) ^ (3 / 2 : ℝ))) *
        Real.exp (-(1 : ℝ) ^ 2 / (2 : ℝ))) :=
  discrete_ballot_tail_bound (k := 2) (by norm_num) (by norm_num)

end BallotBessel.ProbEngine
