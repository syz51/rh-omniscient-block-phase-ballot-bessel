/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.GirsanovLastExit
import BallotBessel.ProbEngine.KhasminskiiLemma
import BallotBessel.OmniSqrt2.JointBallotTail
import BallotBessel.OmniSqrt2.MVGaussianTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Kolmogorov Smoothing & Boxed Last-Exit Indicator

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. **`kolmogorov_gaussian_walk_max_prob_ge` & `gaussianSmoothed_lower_of_sup_walk_shift`:**
   For `K ≥ 1` and `σ = 10 / √K`, Kolmogorov's maximal inequality proves
   `P_{η ~ N(0, σ² I_K)}(∀ j ≤ K, |walkSum η j| ≤ 40) ≥ 1 / 2`, yielding the smoothing lower bound
   `f_lo x ≤ 2 * C * gaussianSmoothed σ f_hi x` whenever `f_lo x ≤ C * f_hi (x + η)` on `max |S_j(η)| ≤ 40`.
2. **`lastExitHat` & `lastExitHatBox`:**
   Defines the depth-`m` last-exit hat indicator and its boxed version (`lastExitHat_nonneg`,
   `lastExitHatBox_nonneg`, `lastExitHatBox_le`, `measurable_lastExitHat`,
   `lastExitHatBox_integrable_and_L1`), feeding `LastExitGaussianBound.gaussian_last_exit_depth_m_sum_bound`
   (which proves the `(M_cut + 90)^13 * (log (K + 2))^4` depth-`m` master sum bound).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real Finset MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine
  (halfGauss walkMeasure stdWalkMeasure walkSum driftedWalk walkMax firstMaxAt
   walkSum_zero walkSum_eq_sum measurable_walkSum measurable_driftedWalk measurable_walkMax
   walkMax_ge walkMax_nonneg walkMax_le_iff walkSum_hasLaw_gaussianReal
   stdWalkMeasure_map_perm stdWalkMeasure_map_sign stdWalkMeasure_split_mp
   splitMeasEquiv walkSum_split_le walkSum_split_add stdWalkMeasure_girsanov_tilt
   discrete_ballot_local_bound discrete_postmax_stay_prob_ge
   sum_inv_three_halves_le killedOccTime discrete_khasminskii_tail_bound
   measurableSet_all_pos)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Kolmogorov Maximal Inequality & Gaussian Smoothing Lower Bound -/

private instance instIsProbabilityMeasureProdGauss {K : ℕ} (v : Fin K → ℝ≥0) :
    IsProbabilityMeasure (prodGaussMeasure v) := by
  unfold prodGaussMeasure; infer_instance

private lemma walkMeasure_split_mp {K k : ℕ} (hk : k ≤ K) (v : ℝ≥0) :
    MeasurePreserving (splitMeasEquiv (K := K) (k := k) hk)
      ((prodGaussMeasure (fun _ : Fin k => v)).prod (prodGaussMeasure (fun _ : Fin (K - k) => v)))
      (prodGaussMeasure (fun _ : Fin K => v)) := by
  let he := splitMeasEquiv (K := K) (k := k) hk
  refine ⟨he.measurable, ?_⟩
  symm; unfold prodGaussMeasure
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply he.measurable (MeasurableSet.univ_pi hs)]
  have hpre : he ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun i : Fin k => s ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) ×ˢ
      (Set.univ.pi (fun j : Fin (K - k) => s ⟨k + j.val, by omega⟩)) := by
    ext ⟨z₁, z₂⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hi := h (BallotBessel.ProbEngine.finSplitEquiv hk (Sum.inl i))
        rwa [BallotBessel.ProbEngine.splitMeasEquiv_inl hk z₁ z₂ i] at hi
      · have hj := h (BallotBessel.ProbEngine.finSplitEquiv hk (Sum.inr j))
        rwa [BallotBessel.ProbEngine.splitMeasEquiv_inr hk z₁ z₂ j] at hj
    · rintro ⟨h1, h2⟩ r
      by_cases hr : r.val < k
      · have hr_eq : r = BallotBessel.ProbEngine.finSplitEquiv hk (Sum.inl ⟨r.val, hr⟩) := Fin.ext rfl
        rw [hr_eq, BallotBessel.ProbEngine.splitMeasEquiv_inl hk z₁ z₂]; exact h1 ⟨r.val, hr⟩
      · have hr_eq : r = BallotBessel.ProbEngine.finSplitEquiv hk (Sum.inr ⟨r.val - k, by omega⟩) :=
          Fin.ext (by change r.val = k + (r.val - k); omega)
        have h2' := h2 ⟨r.val - k, by omega⟩
        have hrew : (⟨k + (r.val - k), by omega⟩ : Fin K) = r := Fin.ext (by dsimp; omega)
        rw [hrew] at h2'
        rw [hr_eq, BallotBessel.ProbEngine.splitMeasEquiv_inr hk z₁ z₂]; exact hr_eq ▸ h2'
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hprod : (∏ i : Fin k, gaussianReal 0 v (s ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) *
      (∏ j : Fin (K - k), gaussianReal 0 v (s ⟨k + j.val, by omega⟩)) =
      ∏ r : Fin K, gaussianReal 0 v (s r) := by
    have hsplit_sum := Fintype.prod_equiv (BallotBessel.ProbEngine.finSplitEquiv hk)
      (fun x : Fin k ⊕ Fin (K - k) => gaussianReal 0 v (s (BallotBessel.ProbEngine.finSplitEquiv hk x)))
      (fun r : Fin K => gaussianReal 0 v (s r)) (fun _ => rfl)
    rw [← hsplit_sum, Fintype.prod_sum_type]; rfl
  exact hprod

private lemma walkSum_sq_integral_eq {K : ℕ} (v : ℝ≥0) :
    ∫ η : Fin K → ℝ, (walkSum η K) ^ 2 ∂(prodGaussMeasure (fun _ : Fin K => v)) = (K : ℝ) * (v : ℝ) := by
  have hlaw := walkSum_hasLaw_gaussianReal (K := K) (v := fun _ : Fin K => v) K
  have hvar : ∑ i : Fin K, (if i.val < K then v else 0) = (K : ℝ≥0) * v := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hvar] at hlaw
  have hmap : Measure.map (fun η : Fin K → ℝ => walkSum η K) (prodGaussMeasure (fun _ : Fin K => v)) =
      gaussianReal 0 ((K : ℝ≥0) * v) := hlaw.map_eq
  have hsq : ∫ η : Fin K → ℝ, (walkSum η K) ^ 2 ∂(prodGaussMeasure (fun _ : Fin K => v)) =
      ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 ((K : ℝ≥0) * v)) := by
    rw [← hmap, integral_map (measurable_walkSum K).aemeasurable (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable]
  rw [hsq]
  have hvar_eq := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (K : ℝ≥0) * v)
  have hmean := ProbabilityTheory.integral_id_gaussianReal (μ := (0 : ℝ)) (v := (K : ℝ≥0) * v)
  rw [ProbabilityTheory.variance_eq_integral (measurable_id.aemeasurable)] at hvar_eq
  simpa [hmean] using hvar_eq

private lemma walkSum_mean_zero {K : ℕ} (v : ℝ≥0) :
    ∫ η : Fin K → ℝ, walkSum η K ∂(prodGaussMeasure (fun _ : Fin K => v)) = 0 := by
  have hlaw := walkSum_hasLaw_gaussianReal (K := K) (v := fun _ : Fin K => v) K
  have hmap : Measure.map (fun η : Fin K → ℝ => walkSum η K) (prodGaussMeasure (fun _ : Fin K => v)) =
      gaussianReal 0 (∑ i : Fin K, if i.val < K then v else 0) := hlaw.map_eq
  have hint := integral_map (μ := prodGaussMeasure (fun _ : Fin K => v)) (f := fun x : ℝ => x)
    (measurable_walkSum K).aemeasurable continuous_id.aestronglyMeasurable
  rw [← hint, hmap]; exact ProbabilityTheory.integral_id_gaussianReal

private lemma integrable_walkSum_sq {K : ℕ} (v : ℝ≥0) (j : ℕ) :
    Integrable (fun η : Fin K → ℝ => (walkSum η j) ^ 2) (prodGaussMeasure (fun _ : Fin K => v)) := by
  have hlaw := walkSum_hasLaw_gaussianReal (K := K) (v := fun _ : Fin K => v) j
  have h2 : MemLp id 2 (gaussianReal 0 (∑ i : Fin K, if i.val < j then v else 0)) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  have hint_x : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (∑ i : Fin K, if i.val < j then v else 0)) := by
    have := h2.integrable_sq; simpa using this
  have hmap := hlaw.map_eq
  exact (integrable_map_measure (hmap.symm ▸ hint_x.aestronglyMeasurable) (measurable_walkSum j).aemeasurable).mp
    (hmap.symm ▸ hint_x)

/-- **Kolmogorov Maximal Inequality for `N(0, σ² I_K)` (`kolmogorov_gaussian_walk_max_prob_ge`):**
For EVERY `K ≥ 1` and `σ : ℝ` with `(K : ℝ) * σ ^ 2 ≤ 100`, `P(∀ j ≤ K, |walkSum η j| ≤ 40) ≥ 1 / 2`. -/
theorem kolmogorov_gaussian_walk_max_prob_ge {K : ℕ} {σ : ℝ} (_hK : 1 ≤ K) (hKσ : (K : ℝ) * σ ^ 2 ≤ 100) :
    let μ : Measure (Fin K → ℝ) := prodGaussMeasure (fun _ : Fin K => ⟨σ ^ 2, sq_nonneg σ⟩)
    ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {η : Fin K → ℝ | ∀ j ∈ Finset.range (K + 1), |walkSum η j| ≤ 40} := by
  intro μ
  have : IsProbabilityMeasure μ := instIsProbabilityMeasureProdGauss _
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let A : ℕ → Set (Fin K → ℝ) := fun j =>
    {η : Fin K → ℝ | (∀ i ∈ Finset.range j, |walkSum η i| ≤ 40) ∧ 40 < |walkSum η j|}
  have hA_meas : ∀ j : ℕ, MeasurableSet (A j) := fun j => by
    have heq : A j = (⋂ i ∈ Finset.range j, {η : Fin K → ℝ | |walkSum η i| ≤ 40}) ∩
        {η : Fin K → ℝ | 40 < |walkSum η j|} := by ext η; simp [A]
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun i _ => measurableSet_le (measurable_walkSum i).abs measurable_const).inter
      (measurableSet_lt measurable_const (measurable_walkSum j).abs)
  have hA_disj : Pairwise (fun j₁ j₂ => Disjoint (A j₁) (A j₂)) := by
    intro j₁ j₂ hne
    refine Set.disjoint_left.mpr fun η h1 h2 => ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h1.2, h2.1 j₁ (Finset.mem_range.mpr hlt)]
    · linarith [h2.2, h1.1 j₂ (Finset.mem_range.mpr hgt)]
  set Good : Set (Fin K → ℝ) := {η : Fin K → ℝ | ∀ j ∈ Finset.range (K + 1), |walkSum η j| ≤ 40}
  have hGood_meas : MeasurableSet Good := by
    have heq : Good = ⋂ j ∈ Finset.range (K + 1), {η : Fin K → ℝ | |walkSum η j| ≤ 40} := by ext η; simp [Good]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (measurable_walkSum j).abs measurable_const
  have hcompl_eq : Goodᶜ = ⋃ j ∈ Finset.Icc 1 K, A j := by
    ext η; simp only [Good, mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, hgt⟩
      have hex : ∃ n : ℕ, 40 < |walkSum η n| := ⟨j, hgt⟩
      let j0 := Nat.find hex
      have hj0_gt : 40 < |walkSum η j0| := Nat.find_spec hex
      have hj0_le : j0 ≤ j := Nat.find_min' hex hgt
      have hj0_ge1 : 1 ≤ j0 := by
        by_contra h0; have heq : j0 = 0 := by omega
        rw [heq, walkSum_zero, abs_zero] at hj0_gt; linarith
      refine ⟨j0, Finset.mem_Icc.mpr ⟨hj0_ge1, by have := Finset.mem_range.mp hj; omega⟩, ?_, hj0_gt⟩
      intro i hi; by_contra hlt; push Not at hlt
      exact absurd hlt (not_lt.mpr (le_of_not_gt (Nat.find_min hex (Finset.mem_range.mp hi))))
    · rintro ⟨j, hj, _, hgt⟩
      exact ⟨j, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega), hgt⟩
  -- For each `j ∈ [1, K]`, `40² * μ.real (A j) ≤ ∫_{A j} (walkSum η K)² dμ`
  have hkolm_j : ∀ j ∈ Finset.Icc 1 K,
      1600 * μ.real (A j) ≤ ∫ η in A j, (walkSum η K) ^ 2 ∂μ := fun j hj => by
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    have hmp := walkMeasure_split_mp (K := K) (k := j) hjK v
    set e := splitMeasEquiv (K := K) (k := j) hjK
    let A1 : Set (Fin j → ℝ) := {z₁ | (∀ i ∈ Finset.range j, |walkSum z₁ i| ≤ 40) ∧ 40 < |walkSum z₁ j|}
    have hA1_meas : MeasurableSet A1 := by
      have heq : A1 = (⋂ i ∈ Finset.range j, {z₁ : Fin j → ℝ | |walkSum z₁ i| ≤ 40}) ∩
          {z₁ : Fin j → ℝ | 40 < |walkSum z₁ j|} := by ext z₁; simp [A1]
      rw [heq]
      exact (Finset.measurableSet_biInter _ fun i _ => measurableSet_le (measurable_walkSum i).abs measurable_const).inter
        (measurableSet_lt measurable_const (measurable_walkSum j).abs)
    have hpre : ∀ p : (Fin j → ℝ) × (Fin (K - j) → ℝ), e p ∈ A j ↔ p.1 ∈ A1 := fun ⟨z₁, z₂⟩ => by
      simp only [A, A1, Set.mem_ofPred_eq]
      refine and_congr (forall₂_congr fun i hi => ?_) ?_
      · rw [walkSum_split_le hjK z₁ z₂ (le_of_lt (Finset.mem_range.mp hi))]
      · rw [walkSum_split_le hjK z₁ z₂ le_rfl]
    have hint_sq := integrable_walkSum_sq (K := K) v K
    have hrew : ∫ η in A j, (walkSum η K) ^ 2 ∂μ =
        ∫ p : (Fin j → ℝ) × (Fin (K - j) → ℝ),
          A1.indicator (fun z₁ => (walkSum z₁ j) ^ 2) p.1 +
          2 * (A1.indicator (fun z₁ => walkSum z₁ j) p.1 * walkSum p.2 (K - j)) +
          A1.indicator (fun _ => (1 : ℝ)) p.1 * (walkSum p.2 (K - j)) ^ 2
        ∂((prodGaussMeasure (fun _ : Fin j => v)).prod (prodGaussMeasure (fun _ : Fin (K - j) => v))) := by
      rw [← integral_indicator (hA_meas j), ← hmp.integral_comp e.measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨z₁, z₂⟩ => ?_)
      have hws : walkSum (e (z₁, z₂)) K = walkSum z₁ j + walkSum z₂ (K - j) := by
        simpa [Nat.add_sub_cancel' hjK] using walkSum_split_add hjK z₁ z₂ (K - j)
      by_cases hz : z₁ ∈ A1
      · dsimp only
        rw [Set.indicator_of_mem ((hpre (z₁, z₂)).mpr hz), Set.indicator_of_mem hz, Set.indicator_of_mem hz,
          Set.indicator_of_mem hz, hws]; ring
      · dsimp only
        rw [Set.indicator_of_notMem (fun h => hz ((hpre (z₁, z₂)).mp h)), Set.indicator_of_notMem hz,
          Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; ring
    have hI1 : Integrable (fun p : (Fin j → ℝ) × (Fin (K - j) → ℝ) =>
        A1.indicator (fun z₁ => (walkSum z₁ j) ^ 2) p.1)
        ((prodGaussMeasure (fun _ : Fin j => v)).prod (prodGaussMeasure (fun _ : Fin (K - j) => v))) := by
      have h := ((integrable_walkSum_sq (K := j) v j).indicator hA1_meas).mul_prod
        (integrable_const (μ := prodGaussMeasure (fun _ : Fin (K - j) => v)) (1 : ℝ))
      simpa using h
    have hI2 : Integrable (fun p : (Fin j → ℝ) × (Fin (K - j) → ℝ) =>
        2 * (A1.indicator (fun z₁ => walkSum z₁ j) p.1 * walkSum p.2 (K - j)))
        ((prodGaussMeasure (fun _ : Fin j => v)).prod (prodGaussMeasure (fun _ : Fin (K - j) => v))) := by
      have h1 : Integrable (fun z₁ : Fin j → ℝ => walkSum z₁ j) (prodGaussMeasure (fun _ : Fin j => v)) := by
        have hlaw := walkSum_hasLaw_gaussianReal (K := j) (v := fun _ : Fin j => v) j
        have h2 : Integrable id (gaussianReal 0 (∑ i : Fin j, if i.val < j then v else 0)) :=
          (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
        exact (integrable_map_measure (hlaw.map_eq.symm ▸ h2.aestronglyMeasurable) (measurable_walkSum j).aemeasurable).mp
          (hlaw.map_eq.symm ▸ h2)
      have h2 : Integrable (fun z₂ : Fin (K - j) → ℝ => walkSum z₂ (K - j)) (prodGaussMeasure (fun _ : Fin (K - j) => v)) := by
        have hlaw := walkSum_hasLaw_gaussianReal (K := K - j) (v := fun _ : Fin (K - j) => v) (K - j)
        have h' : Integrable id (gaussianReal 0 (∑ i : Fin (K - j), if i.val < K - j then v else 0)) :=
          (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
        exact (integrable_map_measure (hlaw.map_eq.symm ▸ h'.aestronglyMeasurable) (measurable_walkSum (K - j)).aemeasurable).mp
          (hlaw.map_eq.symm ▸ h')
      exact ((h1.indicator hA1_meas).mul_prod h2).const_mul 2
    have hI3 : Integrable (fun p : (Fin j → ℝ) × (Fin (K - j) → ℝ) =>
        A1.indicator (fun _ => (1 : ℝ)) p.1 * (walkSum p.2 (K - j)) ^ 2)
        ((prodGaussMeasure (fun _ : Fin j => v)).prod (prodGaussMeasure (fun _ : Fin (K - j) => v))) :=
      ((integrable_const (1 : ℝ)).indicator hA1_meas).mul_prod (integrable_walkSum_sq (K := K - j) v (K - j))
    have hI12 : Integrable (fun p : (Fin j → ℝ) × (Fin (K - j) → ℝ) =>
        A1.indicator (fun z₁ => (walkSum z₁ j) ^ 2) p.1 +
          2 * (A1.indicator (fun z₁ => walkSum z₁ j) p.1 * walkSum p.2 (K - j)))
        ((prodGaussMeasure (fun _ : Fin j => v)).prod (prodGaussMeasure (fun _ : Fin (K - j) => v))) := hI1.add hI2
    rw [hrew, integral_add hI12 hI3, integral_add hI1 hI2, integral_const_mul,
      MeasureTheory.integral_prod_mul (f := A1.indicator (fun z₁ => walkSum z₁ j)) (g := fun z₂ => walkSum z₂ (K - j)),
      walkSum_mean_zero (K := K - j) v, mul_zero, mul_zero, add_zero]
    have h3_nn : 0 ≤ ∫ p, A1.indicator (fun _ => (1 : ℝ)) p.1 * (walkSum p.2 (K - j)) ^ 2
        ∂((prodGaussMeasure (fun _ : Fin j => v)).prod (prodGaussMeasure (fun _ : Fin (K - j) => v))) :=
      integral_nonneg fun p => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
    have h1_ge : 1600 * μ.real (A j) ≤ ∫ p, A1.indicator (fun z₁ => (walkSum z₁ j) ^ 2) p.1
        ∂((prodGaussMeasure (fun _ : Fin j => v)).prod (prodGaussMeasure (fun _ : Fin (K - j) => v))) := by
      have h1_eq : (∫ p, A1.indicator (fun z₁ => (walkSum z₁ j) ^ 2) p.1
          ∂((prodGaussMeasure (fun _ : Fin j => v)).prod (prodGaussMeasure (fun _ : Fin (K - j) => v)))) =
          ∫ z₁, A1.indicator (fun z₁ => (walkSum z₁ j) ^ 2) z₁ ∂(prodGaussMeasure (fun _ : Fin j => v)) := by
        have := MeasureTheory.integral_prod_mul (μ := prodGaussMeasure (fun _ : Fin j => v))
          (ν := prodGaussMeasure (fun _ : Fin (K - j) => v))
          (f := A1.indicator (fun z₁ => (walkSum z₁ j) ^ 2)) (g := fun _ => (1 : ℝ))
        simpa [prodGaussMeasure] using this
      have hvol : μ.real (A j) = (prodGaussMeasure (fun _ : Fin j => v)).real A1 := by
        unfold Measure.real; congr 1
        rw [← hmp.measure_preimage (hA_meas j).nullMeasurableSet]
        have heq_set : e ⁻¹' A j = A1 ×ˢ Set.univ := by ext p; simp [hpre p]
        rw [heq_set, Measure.prod_prod]
        have : IsProbabilityMeasure (prodGaussMeasure (fun _ : Fin (K - j) => v)) := by unfold prodGaussMeasure; infer_instance
        simp
      rw [h1_eq, hvol]
      calc 1600 * (prodGaussMeasure (fun _ : Fin j => v)).real A1
          = ∫ z₁, A1.indicator (fun _ => (1600 : ℝ)) z₁ ∂(prodGaussMeasure (fun _ : Fin j => v)) := by
              rw [integral_indicator_const _ hA1_meas, smul_eq_mul, mul_comm]
        _ ≤ ∫ z₁, A1.indicator (fun z₁ => (walkSum z₁ j) ^ 2) z₁ ∂(prodGaussMeasure (fun _ : Fin j => v)) :=
              integral_mono ((integrable_const (1600 : ℝ)).indicator hA1_meas)
                ((integrable_walkSum_sq (K := j) v j).indicator hA1_meas) fun z₁ => by
                  by_cases hz : z₁ ∈ A1
                  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
                    have := hz.2; nlinarith [sq_abs (walkSum z₁ j)]
                  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
    linarith
  have hcompl_real : μ.real Goodᶜ ≤ 1 / 16 := by
    have hsum_A : μ.real Goodᶜ = ∑ j ∈ Finset.Icc 1 K, μ.real (A j) := by
      rw [hcompl_eq, measureReal_biUnion_finset (fun j₁ _ j₂ _ hne => hA_disj hne) (fun j _ => hA_meas j)]
    have hint_sq := integrable_walkSum_sq (K := K) v K
    have hsum_int : ∑ j ∈ Finset.Icc 1 K, ∫ η in A j, (walkSum η K) ^ 2 ∂μ ≤
        ∫ η, (walkSum η K) ^ 2 ∂μ := by
      rw [← integral_biUnion_finset (Finset.Icc 1 K) (fun j _ => hA_meas j)
        (fun j₁ _ j₂ _ hne => hA_disj hne) (fun j _ => hint_sq.integrableOn)]
      exact setIntegral_le_integral hint_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have hvar_le : ∫ η, (walkSum η K) ^ 2 ∂μ ≤ 100 := by
      rw [walkSum_sq_integral_eq (K := K) v]
      exact hKσ
    have h1600 : 1600 * μ.real Goodᶜ ≤ 100 := by
      rw [hsum_A, Finset.mul_sum]
      exact (Finset.sum_le_sum hkolm_j).trans (hsum_int.trans hvar_le)
    linarith
  have hsum_m : μ Good + μ Goodᶜ = 1 := by rw [measure_add_measure_compl hGood_meas, measure_univ]
  have hc_le : μ Goodᶜ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Goodᶜ)]
    exact ENNReal.ofReal_le_ofReal (by unfold Measure.real at hcompl_real; linarith [hcompl_real])
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hle : ENNReal.ofReal (1 / 2 : ℝ) + μ Goodᶜ ≤ μ Good + μ Goodᶜ := by
    rw [hsum_m, h1]; exact add_le_add le_rfl hc_le
  exact (ENNReal.add_le_add_iff_right (measure_ne_top μ Goodᶜ)).mp hle

/-- **Gaussian Smoothing Lower Bound via Kolmogorov Maximal Inequality (`gaussianSmoothed_lower_of_sup_walk_shift`):**
For `K ≥ 1`, `σ : ℝ` with `(K : ℝ) * σ ^ 2 ≤ 100`, `C > 0`, and nonnegative integrable `f_hi : (Fin K → ℝ) → ℝ`:
if `f_lo ≤ C * f_hi (x + η)` for every shift `η` with `max_{j ≤ K} |walkSum η j| ≤ 40`, then
`f_lo ≤ 2 * C * gaussianSmoothed σ f_hi x`. -/
theorem gaussianSmoothed_lower_of_sup_walk_shift {K : ℕ} {σ : ℝ} (hK : 1 ≤ K)
    (hKσ : (K : ℝ) * σ ^ 2 ≤ 100) {C f_lo : ℝ}
    (hC : 0 < C) (hf_lo_nn : 0 ≤ f_lo) (x : Fin K → ℝ)
    {f_hi : (Fin K → ℝ) → ℝ} (hf_hi_nn : ∀ u, 0 ≤ f_hi u)
    (hf_hi_int : Integrable (fun η : Fin K → ℝ => f_hi (x + η))
      (prodGaussMeasure (fun _ : Fin K => ⟨σ ^ 2, sq_nonneg σ⟩)))
    (hshift : ∀ η : Fin K → ℝ, (∀ j ∈ Finset.range (K + 1), |walkSum η j| ≤ 40) → f_lo ≤ C * f_hi (x + η)) :
    f_lo ≤ 2 * C * gaussianSmoothed σ f_hi x := by
  set μ : Measure (Fin K → ℝ) := prodGaussMeasure (fun _ : Fin K => ⟨σ ^ 2, sq_nonneg σ⟩)
  have : IsProbabilityMeasure μ := instIsProbabilityMeasureProdGauss _
  set Good : Set (Fin K → ℝ) := {η : Fin K → ℝ | ∀ j ∈ Finset.range (K + 1), |walkSum η j| ≤ 40}
  have hGood_meas : MeasurableSet Good := by
    have heq : Good = ⋂ j ∈ Finset.range (K + 1), {η : Fin K → ℝ | |walkSum η j| ≤ 40} := by ext η; simp [Good]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (measurable_walkSum j).abs measurable_const
  have hprob : (1 / 2 : ℝ) ≤ μ.real Good := by
    have h := kolmogorov_gaussian_walk_max_prob_ge hK hKσ
    have hto := ENNReal.toReal_mono (measure_ne_top μ Good) h
    rwa [ENNReal.toReal_ofReal (by norm_num)] at hto
  have hstep : (f_lo / C) * (1 / 2 : ℝ) ≤ gaussianSmoothed σ f_hi x := by
    unfold gaussianSmoothed
    calc (f_lo / C) * (1 / 2 : ℝ)
        ≤ (f_lo / C) * μ.real Good := mul_le_mul_of_nonneg_left hprob (div_nonneg hf_lo_nn hC.le)
      _ = ∫ η, Good.indicator (fun _ => f_lo / C) η ∂μ := by rw [integral_indicator_const _ hGood_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ η, f_hi (x + η) ∂μ := integral_mono ((integrable_const _).indicator hGood_meas) hf_hi_int fun η => by
            by_cases hη : η ∈ Good
            · rw [Set.indicator_of_mem hη]; exact (div_le_iff₀ hC).mpr (by linarith [hshift η hη])
            · rw [Set.indicator_of_notMem hη]; exact hf_hi_nn _
  have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * C by positivity)
  have heq : 2 * C * (f_lo / C * (1 / 2 : ℝ)) = f_lo := by field_simp [hC.ne']
  linarith

/-! ## 2. Depth-`m` Last-Exit `k_last = k` Gaussian Bound -/

/-- Unboxed depth-`m` last-exit weight on `{0, ..., k}` with `42`/`83` smoothing slack. -/
def lastExitHat (K k m : ℕ) (y₀ : ℝ) (z : Fin K → ℝ) : ℝ :=
  let M_k := walkMax 1 z k
  let occ := ((Finset.range (k + 1)).filter (fun j => M_k - ((m : ℝ) + 83) ≤ driftedWalk 1 z j)).card
  if y₀ - 42 ≤ M_k ∧ M_k - ((m : ℝ) + 83) ≤ driftedWalk 1 z k then
    Real.exp (2 * M_k) * (occ : ℝ) ^ 2
  else 0

/-- Compactly supported (`[-B_box, B_box]^K`, `M_k ≤ B_max`) version of `lastExitHat` for `L¹(volume)`. -/
def lastExitHatBox (K k m : ℕ) (y₀ B_box B_max : ℝ) (z : Fin K → ℝ) : ℝ :=
  if (∀ r : Fin K, |z r| ≤ B_box) ∧ walkMax 1 z k ≤ B_max then lastExitHat K k m y₀ z else 0

lemma lastExitHat_nonneg (K k m : ℕ) (y₀ : ℝ) (z : Fin K → ℝ) : 0 ≤ lastExitHat K k m y₀ z := by
  unfold lastExitHat; dsimp only; split_ifs <;> positivity

lemma lastExitHatBox_nonneg (K k m : ℕ) (y₀ B_box B_max : ℝ) (z : Fin K → ℝ) :
    0 ≤ lastExitHatBox K k m y₀ B_box B_max z := by
  unfold lastExitHatBox; split_ifs
  · exact lastExitHat_nonneg _ _ _ _ _
  · exact le_rfl

lemma lastExitHatBox_le (K k m : ℕ) (y₀ B_box B_max : ℝ) (z : Fin K → ℝ) :
    lastExitHatBox K k m y₀ B_box B_max z ≤ lastExitHat K k m y₀ z := by
  unfold lastExitHatBox; split_ifs
  · exact le_rfl
  · exact lastExitHat_nonneg _ _ _ _ _

theorem measurable_lastExitHat (K k m : ℕ) (y₀ : ℝ) : Measurable (lastExitHat K k m y₀) := by
  unfold lastExitHat
  have hcond : MeasurableSet {z : Fin K → ℝ | y₀ - 42 ≤ walkMax 1 z k ∧ walkMax 1 z k - ((m : ℝ) + 83) ≤ driftedWalk 1 z k} :=
    (measurableSet_le measurable_const (measurable_walkMax 1 k)).inter
      (measurableSet_le ((measurable_walkMax 1 k).sub measurable_const) (measurable_driftedWalk 1 k))
  have hocc : Measurable (fun z : Fin K → ℝ =>
      (((Finset.range (k + 1)).filter (fun j => walkMax 1 z k - ((m : ℝ) + 83) ≤ driftedWalk 1 z j)).card : ℝ)) := by
    have heq : (fun z : Fin K → ℝ =>
        (((Finset.range (k + 1)).filter (fun j => walkMax 1 z k - ((m : ℝ) + 83) ≤ driftedWalk 1 z j)).card : ℝ)) =
        fun z => ∑ j ∈ Finset.range (k + 1),
          if walkMax 1 z k - ((m : ℝ) + 83) ≤ driftedWalk 1 z j then (1 : ℝ) else 0 := by
      ext z; simp [Finset.sum_boole]
    rw [heq]
    exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (measurableSet_le ((measurable_walkMax 1 k).sub measurable_const) (measurable_driftedWalk 1 j))
        measurable_const measurable_const
  exact Measurable.ite hcond
    ((Real.measurable_exp.comp (measurable_const.mul (measurable_walkMax 1 k))).mul (hocc.pow_const 2))
    measurable_const

/-- Compact-box Lebesgue `L¹(volume)` integrability and bound for `lastExitHatBox`. -/
theorem lastExitHatBox_integrable_and_L1 {K k m : ℕ} {y₀ B_box B_max : ℝ}
    (hB_box : 0 < B_box) :
    Integrable (lastExitHatBox K k m y₀ B_box B_max) volume ∧
    ∫ z : Fin K → ℝ, lastExitHatBox K k m y₀ B_box B_max z ≤
      (2 * B_box) ^ K * (Real.exp (2 * B_max) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  set Box : Set (Fin K → ℝ) := Set.univ.pi (fun _ : Fin K => Set.Icc (-B_box) B_box)
  have hBox_meas : MeasurableSet Box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hmeas : Measurable (lastExitHatBox K k m y₀ B_box B_max) := by
    unfold lastExitHatBox
    have hc' : {z : Fin K → ℝ | (∀ r : Fin K, |z r| ≤ B_box) ∧ walkMax 1 z k ≤ B_max} =
        (⋂ r ∈ (Finset.univ : Finset (Fin K)), {z : Fin K → ℝ | |z r| ≤ B_box}) ∩
        {z : Fin K → ℝ | walkMax 1 z k ≤ B_max} := by ext z; simp
    have hc : MeasurableSet ((⋂ r ∈ (Finset.univ : Finset (Fin K)), {z : Fin K → ℝ | |z r| ≤ B_box}) ∩
        {z : Fin K → ℝ | walkMax 1 z k ≤ B_max}) :=
      (Finset.measurableSet_biInter Finset.univ fun r _ => measurableSet_le (measurable_pi_apply r).abs measurable_const).inter
        (measurableSet_le (measurable_walkMax 1 k) measurable_const)
    exact Measurable.ite (hc'.symm ▸ hc) (measurable_lastExitHat K k m y₀) measurable_const
  set M_bd : ℝ := Real.exp (2 * B_max) * ((k + 1 : ℕ) : ℝ) ^ 2
  have hpt : ∀ z : Fin K → ℝ, lastExitHatBox K k m y₀ B_box B_max z ≤ Box.indicator (fun _ => M_bd) z := fun z => by
    unfold lastExitHatBox
    split_ifs with h
    · have hzBox : z ∈ Box := fun r _ => abs_le.mp (h.1 r)
      rw [Set.indicator_of_mem hzBox]
      unfold lastExitHat; dsimp only
      split_ifs with h2
      · have hcard : (((Finset.range (k + 1)).filter
            (fun j => walkMax 1 z k - ((m : ℝ) + 83) ≤ driftedWalk 1 z j)).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (k + 1))
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [h.2]))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (sq_nonneg _) (Real.exp_pos _).le
      · positivity
    · exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hBox_vol : volume.real Box = (2 * B_box) ^ K := by
    unfold Measure.real Box
    rw [volume_pi_pi]
    simp_rw [Real.volume_Icc, show B_box - (-B_box) = 2 * B_box by ring]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  have hBox_fin : volume Box ≠ ⊤ := by
    unfold Box; rw [volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hdom : Integrable (Box.indicator (fun _ => M_bd)) volume :=
    (integrableOn_const hBox_fin).integrable_indicator hBox_meas
  have hint : Integrable (lastExitHatBox K k m y₀ B_box B_max) volume :=
    hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (lastExitHatBox_nonneg _ _ _ _ _ _ z)]; exact hpt z)
  refine ⟨hint, (integral_mono hint hdom hpt).trans_eq ?_⟩
  rw [integral_indicator_const _ hBox_meas, smul_eq_mul, hBox_vol]


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `KolmogorovSmoothing`: exercises `kolmogorov_gaussian_walk_max_prob_ge`
at `K = 1` and `lastExitHatBox_integrable_and_L1` at `K = 1, k = 1, m = 0, y₀ = 1, B_box = 2, B_max = 2`. -/
example :
    ENNReal.ofReal (1 / 2 : ℝ) ≤
      prodGaussMeasure (fun _ : Fin 1 => ⟨(10 : ℝ) ^ 2, sq_nonneg _⟩)
        {η : Fin 1 → ℝ | ∀ j ∈ Finset.range 2, |walkSum η j| ≤ 40} ∧
    Integrable (lastExitHatBox 1 1 0 1 2 2) volume :=
  ⟨kolmogorov_gaussian_walk_max_prob_ge (σ := 10) le_rfl (by norm_num),
   (lastExitHatBox_integrable_and_L1 (K := 1) (k := 1) (m := 0) (y₀ := 1) (B_box := 2) (B_max := 2) (by norm_num)).1⟩

end BallotBessel.OmniSqrt2
