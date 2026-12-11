/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.JointBallotPremax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Single-Step Pre-Maximum Full-Width `L²` Bound

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
Girsanov + time reversal identity (`premax_girsanov_reversal_eq`) and uniform single-step
pre-maximum binned `L²` bound (`premax_step_L2_bound`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma premax_girsanov_reversal_eq {k : ℕ} (_hk : 1 ≤ k) {y : ℝ} :
    ENNReal.ofReal (Real.exp (k : ℝ)) *
      ∫⁻ z, ({z : Fin k → ℝ | (∀ j < k, driftedWalk 1 z j < driftedWalk 1 z k) ∧
          driftedWalk 1 z k ∈ Ico y (y + 1)}).indicator
        (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (k + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
      ∂(stdWalkMeasure k) =
    ∫⁻ w, ({w : Fin k → ℝ | (∀ m ∈ Finset.Icc 1 k, 0 < walkSum w m) ∧ walkSum w k ∈ Ico y (y + 1)}).indicator
      (fun w => ENNReal.ofReal ((∑ m ∈ Finset.range (k + 1), Real.exp (-walkSum w m)) ^ 2)) w
      ∂(stdWalkMeasure k) := by
  set Pref : Set (Fin k → ℝ) := {z | (∀ j < k, driftedWalk 1 z j < driftedWalk 1 z k) ∧ driftedWalk 1 z k ∈ Ico y (y + 1)}
  set F₀ : Set (Fin k → ℝ) := {w | (∀ j < k, walkSum w j < walkSum w k) ∧ walkSum w k ∈ Ico y (y + 1)}
  set G : Set (Fin k → ℝ) := {w | (∀ m ∈ Finset.Icc 1 k, 0 < walkSum w m) ∧ walkSum w k ∈ Ico y (y + 1)}
  have hF₀_meas : MeasurableSet F₀ := by
    have h1 : MeasurableSet {w : Fin k → ℝ | ∀ j < k, walkSum w j < walkSum w k} := by
      have : {w : Fin k → ℝ | ∀ j < k, walkSum w j < walkSum w k} =
          ⋂ j ∈ Finset.range k, {w | walkSum w j < walkSum w k} := by ext w; simp
      rw [this]; exact Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_walkSum j) (measurable_walkSum k)
    exact h1.inter (measurableSet_Ico.preimage (measurable_walkSum k))
  have hG_meas : MeasurableSet G := by
    have h1 : MeasurableSet {w : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum w m} := by
      have : {w : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum w m} =
          {w | ∀ m ∈ Finset.Icc 1 k, 0 < (0 : ℝ) + walkSum w m} := by ext w; simp
      rw [this]; exact measurableSet_all_pos k 0
    exact h1.inter (measurableSet_Ico.preimage (measurable_walkSum k))
  have hshift : ∀ z : Fin k → ℝ, ∀ j ≤ k, walkSum (fun i => z i - 1) j = driftedWalk 1 z j := fun z j hj => by
    unfold driftedWalk walkSum
    have h1 : ∀ i : Fin k, (if i.val < j then z i - 1 else 0) =
        (if i.val < j then z i else 0) - (if i.val < j then (1 : ℝ) else 0) := fun i => by split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hcard : (Finset.univ.filter fun i : Fin k => i.val < j).card = j := by
      have hbij : (Finset.univ.filter fun i : Fin k => i.val < j) =
          (Finset.range j).attach.image (fun a => ⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) hj⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h => ⟨i.1, h, Fin.ext rfl⟩, fun ⟨a, ha, hia⟩ => by rw [← hia]; exact ha⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    rw [hcard]; ring
  set f₀ : (Fin k → ℝ) → ℝ≥0∞ := F₀.indicator fun w =>
    ENNReal.ofReal (Real.exp (k : ℝ) * (∑ j ∈ Finset.range (k + 1), Real.exp (walkSum w j)) ^ 2)
  have hf₀_meas : Measurable f₀ :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((Finset.measurable_sum _ fun j _ => Real.measurable_exp.comp (measurable_walkSum j)).pow_const 2))).indicator hF₀_meas
  have hgirs := stdWalkMeasure_girsanov_tilt (K := k) (μ := 1) hf₀_meas
  have hlhs_eq : ENNReal.ofReal (Real.exp (k : ℝ)) *
        ∫⁻ z, Pref.indicator (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (k + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
          ∂(stdWalkMeasure k) =
      ∫⁻ z, f₀ (fun i => z i - 1) ∂(stdWalkMeasure k) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    have hiff : (fun i => z i - 1) ∈ F₀ ↔ z ∈ Pref := by
      simp only [F₀, Pref, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨fun j hj => ?_, ?_⟩
        · have := h1 j hj; rwa [hshift z j (le_of_lt hj), hshift z k le_rfl] at this
        · rwa [hshift z k le_rfl] at h2
      · rintro ⟨h1, h2⟩; refine ⟨fun j hj => ?_, ?_⟩
        · rw [hshift z j (le_of_lt hj), hshift z k le_rfl]; exact h1 j hj
        · rw [hshift z k le_rfl]; exact h2
    by_cases hz : z ∈ Pref
    · dsimp only [f₀]
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hiff.mpr hz), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hsum : ∑ j ∈ Finset.range (k + 1), Real.exp (driftedWalk 1 z j) =
          ∑ j ∈ Finset.range (k + 1), Real.exp (walkSum (fun i => z i - 1) j) :=
        Finset.sum_congr rfl fun j hj => by rw [hshift z j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [hsum]
    · dsimp only [f₀]; rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hiff.mp hz), mul_zero]
  rw [hlhs_eq, hgirs]
  have hcancel_girs : ∫⁻ w, f₀ w * ENNReal.ofReal (Real.exp (-2 * 1 * walkSum w k - (k : ℝ) * 1 ^ 2)) ∂(stdWalkMeasure k) =
      ∫⁻ w, F₀.indicator (fun w => ENNReal.ofReal ((∑ j ∈ Finset.range (k + 1), Real.exp (walkSum w j - walkSum w k)) ^ 2)) w
        ∂(stdWalkMeasure k) := by
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ F₀
    · dsimp only [f₀]
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hfac : ∑ j ∈ Finset.range (k + 1), Real.exp (walkSum w j) =
          Real.exp (walkSum w k) * ∑ j ∈ Finset.range (k + 1), Real.exp (walkSum w j - walkSum w k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [← Real.exp_add]; congr 1; ring
      rw [hfac, mul_pow, ← Real.exp_nat_mul]
      have hcan : Real.exp (k : ℝ) * Real.exp (((2 : ℕ) : ℝ) * walkSum w k) *
          Real.exp (-2 * 1 * walkSum w k - (k : ℝ) * 1 ^ 2) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; push_cast
        rw [show (k : ℝ) + 2 * walkSum w k + (-2 * 1 * walkSum w k - (k : ℝ) * 1 ^ 2) = 0 by ring, Real.exp_zero]
      calc Real.exp (k : ℝ) * (Real.exp (((2 : ℕ) : ℝ) * walkSum w k) *
              (∑ j ∈ Finset.range (k + 1), Real.exp (walkSum w j - walkSum w k)) ^ 2) *
              Real.exp (-2 * 1 * walkSum w k - (k : ℝ) * 1 ^ 2)
          = (Real.exp (k : ℝ) * Real.exp (((2 : ℕ) : ℝ) * walkSum w k) *
              Real.exp (-2 * 1 * walkSum w k - (k : ℝ) * 1 ^ 2)) *
              (∑ j ∈ Finset.range (k + 1), Real.exp (walkSum w j - walkSum w k)) ^ 2 := by ring
        _ = _ := by rw [hcan, one_mul]
    · dsimp only [f₀]; rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_mul]
  rw [hcancel_girs]
  have hmp_rev := stdWalkMeasure_map_perm (K := k) Fin.revPerm
  set gRev : (Fin k → ℝ) → ℝ≥0∞ := G.indicator fun w =>
    ENNReal.ofReal ((∑ m ∈ Finset.range (k + 1), Real.exp (-walkSum w m)) ^ 2)
  have hrev_emb : MeasurableEmbedding (fun (w : Fin k → ℝ) (i : Fin k) => w (Fin.revPerm i)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) Fin.revPerm).symm.measurableEmbedding
  rw [← hmp_rev.lintegral_comp_emb hrev_emb gRev]
  refine lintegral_congr fun w => ?_
  have hsum_rev : ∀ m ≤ k, walkSum (fun i => w (Fin.revPerm i)) m = walkSum w k - walkSum w (k - m) := fun m hm => by
    have hsub : walkSum w k - walkSum w (k - m) = ∑ i : Fin k, if k - m ≤ i.val then w i else 0 := by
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
  have hsk : walkSum (fun i => w (Fin.revPerm i)) k = walkSum w k := by
    have h := hsum_rev k le_rfl; rwa [Nat.sub_self, walkSum_zero, sub_zero] at h
  have hiff_rev : (fun i => w (Fin.revPerm i)) ∈ G ↔ w ∈ F₀ := by
    simp only [G, F₀, Set.mem_ofPred_eq, hsk]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h j hj
      have := h (k - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hsum_rev (k - j) (by omega), show k - (k - j) = j by omega] at this; linarith
    · intro h m hm
      have hm' := Finset.mem_Icc.mp hm
      rw [hsum_rev m hm'.2]; linarith [h (k - m) (by omega)]
  by_cases hw : w ∈ F₀
  · dsimp only [gRev]
    rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hiff_rev.mpr hw)]
    congr 1; congr 1
    have hsum_eq : ∑ j ∈ Finset.range (k + 1), Real.exp (walkSum w j - walkSum w k) =
        ∑ m ∈ Finset.range (k + 1), Real.exp (-walkSum (fun i => w (Fin.revPerm i)) m) := by
      refine Finset.sum_bij (fun j _ => k - j) (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ heq => by have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
        (fun m hm => ⟨k - m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),
          by have := Finset.mem_range.mp hm; omega⟩)
        (fun j hj => by
          have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hsum_rev (k - j) (by omega), show k - (k - j) = j by omega]; congr 1; ring)
    rw [hsum_eq]
  · dsimp only [gRev]; rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hiff_rev.mp hw)]

private lemma premax_pos_ballot_prob {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 ≤ y) :
    stdWalkMeasure k {w | (∀ m ∈ Finset.Icc 1 k, 0 < walkSum w m) ∧ walkSum w k ∈ Ico y (y + 1)} ≤
      ENNReal.ofReal (64 * ((y + Real.sqrt (k : ℝ)) / ((k : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (k : ℝ))) := by
  set G : Set (Fin k → ℝ) := {w | (∀ m ∈ Finset.Icc 1 k, 0 < walkSum w m) ∧ walkSum w k ∈ Ico y (y + 1)}
  set F₀ : Set (Fin k → ℝ) := {w | (∀ j < k, walkSum w j < walkSum w k) ∧ walkSum w k ∈ Ico y (y + 1)}
  have hG_meas : MeasurableSet G := by
    have h1 : MeasurableSet {w : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum w m} := by
      have : {w : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum w m} =
          {w | ∀ m ∈ Finset.Icc 1 k, 0 < (0 : ℝ) + walkSum w m} := by ext w; simp
      rw [this]; exact measurableSet_all_pos k 0
    exact h1.inter (measurableSet_Ico.preimage (measurable_walkSum k))
  have hmp_rev := stdWalkMeasure_map_perm (K := k) Fin.revPerm
  have hpre : (fun (w : Fin k → ℝ) (i : Fin k) => w (Fin.revPerm i)) ⁻¹' G = F₀ := by
    ext w
    have hsum_rev : ∀ m ≤ k, walkSum (fun i => w (Fin.revPerm i)) m = walkSum w k - walkSum w (k - m) := fun m hm => by
      have hsub : walkSum w k - walkSum w (k - m) = ∑ i : Fin k, if k - m ≤ i.val then w i else 0 := by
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
    have hsk : walkSum (fun i => w (Fin.revPerm i)) k = walkSum w k := by
      have h := hsum_rev k le_rfl; rwa [Nat.sub_self, walkSum_zero, sub_zero] at h
    simp only [Set.mem_preimage, G, F₀, Set.mem_ofPred_eq, hsk]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h j hj; have := h (k - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hsum_rev (k - j) (by omega), show k - (k - j) = j by omega] at this; linarith
    · intro h m hm; have hm' := Finset.mem_Icc.mp hm
      rw [hsum_rev m hm'.2]; linarith [h (k - m) (by omega)]
  rw [← hmp_rev.measure_preimage hG_meas.nullMeasurableSet, hpre]
  exact discrete_ballot_tail_bound hk hy

theorem premax_step_L2_bound {K kStar : ℕ} (hK : 10 ^ 7 ≤ K) (hk1 : 1 ≤ kStar) (hkK : kStar ≤ K)
    {y : ℝ} (hy_lo : Real.sqrt (2 * (K : ℝ)) ≤ y) (hy_hi : y ≤ 2 * Real.sqrt ((K : ℝ) * Real.log (K : ℝ))) :
    ENNReal.ofReal (Real.exp (kStar : ℝ)) *
      ∫⁻ z₁, ({z₁ : Fin kStar → ℝ | (∀ j < kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar) ∧
          driftedWalk 1 z₁ kStar ∈ Ico y (y + 1)}).indicator
        (fun z₁ => ENNReal.ofReal ((∑ j ∈ Finset.range (kStar + 1), Real.exp (driftedWalk 1 z₁ j)) ^ 2)) z₁
      ∂(stdWalkMeasure kStar) ≤
    ENNReal.ofReal ((2 : ℝ) ^ 64 *
      ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (kStar : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hy_lo
  have hsq_y : 2 * (K : ℝ) ≤ y ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy_lo 2; rwa [Real.sq_sqrt (by positivity)] at this
  have hrtK_le_y : Real.sqrt (K : ℝ) ≤ y := (Real.sqrt_le_sqrt (by linarith)).trans hy_lo
  have hrtk_le_y : Real.sqrt (kStar : ℝ) ≤ y :=
    (Real.sqrt_le_sqrt (by exact_mod_cast hkK)).trans hrtK_le_y
  have hnum := large_K_numeric_bounds hK
  dsimp only at hnum
  obtain ⟨hscut_y, h16log_scut, h800_half, hsmall_kill, h4scut_k⟩ := hnum
  set s_cut : ℕ := ⌊10 * Real.log ((K : ℝ) + 2)⌋₊ + 1
  set k_small : ℕ := 800 * ⌊Real.log ((K : ℝ) + 2)⌋₊ + 1
  rw [premax_girsanov_reversal_eq hk1]
  set G : Set (Fin kStar → ℝ) := {w | (∀ m ∈ Finset.Icc 1 kStar, 0 < walkSum w m) ∧ walkSum w kStar ∈ Ico y (y + 1)}
  have hG_meas : MeasurableSet G := by
    have h1 : MeasurableSet {w : Fin kStar → ℝ | ∀ m ∈ Finset.Icc 1 kStar, 0 < walkSum w m} := by
      have : {w : Fin kStar → ℝ | ∀ m ∈ Finset.Icc 1 kStar, 0 < walkSum w m} =
          {w | ∀ m ∈ Finset.Icc 1 kStar, 0 < (0 : ℝ) + walkSum w m} := by ext w; simp
      rw [this]; exact measurableSet_all_pos kStar 0
    exact h1.inter (measurableSet_Ico.preimage (measurable_walkSum kStar))
  have hG_prob := premax_pos_ballot_prob hk1 hy_pos.le
  by_cases hsmall : kStar ≤ k_small
  · have hpt_s : ∀ w : Fin kStar → ℝ,
        G.indicator (fun w => ENNReal.ofReal ((∑ m ∈ Finset.range (kStar + 1), Real.exp (-walkSum w m)) ^ 2)) w ≤
          G.indicator (fun _ => ENNReal.ofReal (((kStar : ℝ) + 1) ^ 2)) w := fun w => by
      by_cases hw : w ∈ G
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
        apply ENNReal.ofReal_le_ofReal
        have hle : ∑ m ∈ Finset.range (kStar + 1), Real.exp (-walkSum w m) ≤ (kStar : ℝ) + 1 := by
          calc ∑ m ∈ Finset.range (kStar + 1), Real.exp (-walkSum w m)
              ≤ ∑ _m ∈ Finset.range (kStar + 1), (1 : ℝ) := Finset.sum_le_sum fun m hm => by
                rw [Real.exp_le_one_iff]
                by_cases hm0 : m = 0
                · subst hm0; rw [walkSum_zero]; norm_num
                · have := hw.1 m (Finset.mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩); linarith
            _ = (kStar : ℝ) + 1 := by simp
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hle 2
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
    refine (lintegral_mono hpt_s).trans ?_
    rw [lintegral_indicator_const hG_meas]
    refine (mul_le_mul_of_nonneg_left hG_prob bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hk_half : (kStar : ℝ) ≤ (K : ℝ) / 2 := le_trans (by exact_mod_cast hsmall) h800_half
    have hks_le : (kStar : ℝ) ≤ (k_small : ℝ) := by exact_mod_cast hsmall
    have hexp_split : Real.exp (-y ^ 2 / (kStar : ℝ)) ≤
        Real.exp (-((K : ℝ) / (2 * (k_small : ℝ)))) * Real.exp (-y ^ 2 / (4 * (kStar : ℝ))) *
          Real.exp (-y ^ 2 / (K : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : y ^ 2 / (K : ℝ) ≤ y ^ 2 / (2 * (kStar : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
      have h2 : (K : ℝ) / (2 * (k_small : ℝ)) ≤ y ^ 2 / (4 * (kStar : ℝ)) := by
        have hks_pos : (0 : ℝ) < (k_small : ℝ) := by dsimp only [k_small]; positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h3 : -(y ^ 2 / (kStar : ℝ)) = -(y ^ 2 / (2 * (kStar : ℝ))) - y ^ 2 / (4 * (kStar : ℝ)) - y ^ 2 / (4 * (kStar : ℝ)) := by ring
      simp_rw [neg_div]; linarith
    have hkill : ((kStar : ℝ) + 1) ^ 2 * Real.exp (-((K : ℝ) / (2 * (k_small : ℝ)))) ≤ 1 := by
      have hk2 : ((kStar : ℝ) + 1) ^ 2 ≤ ((K : ℝ) + 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : kStar + 1 ≤ K + 2)) 2
      exact (mul_le_mul_of_nonneg_right hk2 (Real.exp_pos _).le).trans hsmall_kill
    have hinv_u : Real.exp (-y ^ 2 / (4 * (kStar : ℝ))) ≤ 4 * (kStar : ℝ) / y ^ 2 := by
      rw [show -y ^ 2 / (4 * (kStar : ℝ)) = -(y ^ 2 / (4 * (kStar : ℝ))) by ring]
      exact (exp_neg_le_inv_of_pos (by positivity)).trans (by rw [one_div_div])
    have hk32 : (kStar : ℝ) ^ (3 / 2 : ℝ) = (kStar : ℝ) * Real.sqrt (kStar : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num)]; norm_num
    have hfrac : ((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) * (4 * (kStar : ℝ) / y ^ 2) ≤
        8 / (y * Real.sqrt (kStar : ℝ)) := by
      rw [hk32]
      have h1 : (y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) * Real.sqrt (kStar : ℝ)) ≤
          (2 * y) / ((kStar : ℝ) * Real.sqrt (kStar : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc ((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) * Real.sqrt (kStar : ℝ))) * (4 * (kStar : ℝ) / y ^ 2)
          ≤ ((2 * y) / ((kStar : ℝ) * Real.sqrt (kStar : ℝ))) * (4 * (kStar : ℝ) / y ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 8 / (y * Real.sqrt (kStar : ℝ)) := by field_simp [hk_pos.ne', hy_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']; ring
    calc ((kStar : ℝ) + 1) ^ 2 * (64 * ((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (kStar : ℝ)))
        ≤ ((kStar : ℝ) + 1) ^ 2 * (64 * ((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) *
            (Real.exp (-((K : ℝ) / (2 * (k_small : ℝ)))) * Real.exp (-y ^ 2 / (4 * (kStar : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split (by positivity)) (by positivity)
      _ = 64 * (((kStar : ℝ) + 1) ^ 2 * Real.exp (-((K : ℝ) / (2 * (k_small : ℝ))))) *
            (((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (4 * (kStar : ℝ)))) *
            Real.exp (-y ^ 2 / (K : ℝ)) := by ring
      _ ≤ 64 * 1 * (8 / (y * Real.sqrt (kStar : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left hinv_u (by positivity)).trans hfrac
      _ ≤ (2 : ℝ) ^ 64 * ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)) := by
          have h1 : 64 * 1 * (8 / (y * Real.sqrt (kStar : ℝ))) = 512 * (1 / (y * Real.sqrt (kStar : ℝ))) := by ring
          rw [h1]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hnn1 : 0 ≤ 1 / (y * Real.sqrt (kStar : ℝ)) := by positivity
          have hnn2 : 0 ≤ y / ((K : ℝ) ^ (3 / 2 : ℝ)) := by positivity
          nlinarith
  · -- Large `kStar > k_small`: expand `(∑ e^{-S_m})² ≤ 2 ∑_{b=0}^{kStar} ∑_{a=0}^b e^{-S_a - S_b}`
    push Not at hsmall
    have hk2 : 2 ≤ kStar := by omega
    have h4scut_le : 4 * s_cut ≤ kStar / 10 := le_trans h4scut_k (Nat.div_le_div_right (le_of_lt hsmall))
    have hexpand : ∀ w : Fin kStar → ℝ,
        G.indicator (fun w => ENNReal.ofReal ((∑ m ∈ Finset.range (kStar + 1), Real.exp (-walkSum w m)) ^ 2)) w ≤
        ENNReal.ofReal 2 * (
          G.indicator (fun _ => ENNReal.ofReal (((kStar : ℝ) + 1) ^ 2 * Real.exp (-(s_cut : ℝ)))) w +
          ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
            (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
              (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w +
          ∑ b ∈ Finset.Ioo (kStar / 2) kStar, ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
            (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
              (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w) := fun w => by
      by_cases hw : w ∈ G
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
        have hsq_le : (∑ m ∈ Finset.range (kStar + 1), Real.exp (-walkSum w m)) ^ 2 ≤
            2 * ∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.range (b + 1), Real.exp (-walkSum w a - walkSum w b) := by
          have hpair : (∑ m ∈ Finset.range (kStar + 1), Real.exp (-walkSum w m)) ^ 2 =
              ∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.range (kStar + 1), Real.exp (-walkSum w a - walkSum w b) := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Real.exp_add]; congr 1; ring
          have hsym : ∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.range (kStar + 1), Real.exp (-walkSum w a - walkSum w b) ≤
              2 * ∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.range (b + 1), Real.exp (-walkSum w a - walkSum w b) := by
            have hsplit : ∀ b ∈ Finset.range (kStar + 1),
                ∑ a ∈ Finset.range (kStar + 1), Real.exp (-walkSum w a - walkSum w b) ≤
                  (∑ a ∈ Finset.range (b + 1), Real.exp (-walkSum w a - walkSum w b)) +
                  (∑ a ∈ Finset.Ioo b (kStar + 1), Real.exp (-walkSum w a - walkSum w b)) := fun b hb => by
              have hsub : Finset.range (kStar + 1) ⊆ Finset.range (b + 1) ∪ Finset.Ioo b (kStar + 1) := fun a ha => by
                rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ioo]; have := Finset.mem_range.mp ha; omega
              have hdisj : Disjoint (Finset.range (b + 1)) (Finset.Ioo b (kStar + 1)) :=
                Finset.disjoint_left.mpr fun a ha1 ha2 => by
                  rw [Finset.mem_range] at ha1; rw [Finset.mem_Ioo] at ha2; omega
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans
                (Finset.sum_union hdisj).le
            have hswap : ∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.Ioo b (kStar + 1), Real.exp (-walkSum w a - walkSum w b) ≤
                ∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.range (a + 1), Real.exp (-walkSum w b - walkSum w a) := by
              have hl : ∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.Ioo b (kStar + 1), Real.exp (-walkSum w a - walkSum w b) =
                  ∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.range (kStar + 1),
                    if b < a then Real.exp (-walkSum w a - walkSum w b) else 0 :=
                Finset.sum_congr rfl fun b _ => by
                  rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
                  ext a; simp only [Finset.mem_Ioo, Finset.mem_filter, Finset.mem_range]; omega
              rw [hl, Finset.sum_comm]
              refine Finset.sum_le_sum fun a _ => ?_
              rw [← Finset.sum_filter]
              refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (a + 1)) (fun b hb => Finset.mem_range.mpr (by
                  have := (Finset.mem_filter.mp hb).2; omega)) fun _ _ _ => (Real.exp_pos _).le).trans_eq ?_
              exact Finset.sum_congr rfl fun b _ => congrArg Real.exp (by ring)
            calc ∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.range (kStar + 1), Real.exp (-walkSum w a - walkSum w b)
                ≤ (∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.range (b + 1), Real.exp (-walkSum w a - walkSum w b)) +
                  (∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.Ioo b (kStar + 1), Real.exp (-walkSum w a - walkSum w b)) := by
                    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hsplit
              _ ≤ _ := by linarith
          linarith
        refine (ENNReal.ofReal_le_ofReal hsq_le).trans ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le]
        gcongr
        have hpart : ∀ b ∈ Finset.range (kStar + 1),
            ENNReal.ofReal (∑ a ∈ Finset.range (b + 1), Real.exp (-walkSum w a - walkSum w b)) ≤
              ENNReal.ofReal (((kStar : ℝ) + 1) * Real.exp (-(s_cut : ℝ))) +
              (if b ≤ kStar / 2 then ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
                  (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                    (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w else 0) +
              (if kStar / 2 < b ∧ b < kStar then ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
                  (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                    (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w else 0) := fun b hb => by
          have hb_le : b ≤ kStar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          have hwb_nn : 0 ≤ walkSum w b := by
            by_cases hb0 : b = 0
            · subst hb0; rw [walkSum_zero]
            · exact (hw.1 b (Finset.mem_Icc.mpr ⟨by omega, hb_le⟩)).le
          by_cases hhigh : (s_cut : ℝ) ≤ walkSum w b
          · refine le_trans ?_ (le_trans le_self_add le_self_add)
            apply ENNReal.ofReal_le_ofReal
            calc ∑ a ∈ Finset.range (b + 1), Real.exp (-walkSum w a - walkSum w b)
                ≤ ∑ _a ∈ Finset.range (b + 1), Real.exp (-(s_cut : ℝ)) := Finset.sum_le_sum fun a ha => by
                  apply Real.exp_le_exp.mpr
                  have ha_nn : 0 ≤ walkSum w a := by
                    by_cases ha0 : a = 0
                    · subst ha0; rw [walkSum_zero]
                    · exact (hw.1 a (Finset.mem_Icc.mpr ⟨by omega, le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hb_le⟩)).le
                  linarith
              _ = ((b + 1 : ℕ) : ℝ) * Real.exp (-(s_cut : ℝ)) := by simp
              _ ≤ ((kStar : ℝ) + 1) * Real.exp (-(s_cut : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : b + 1 ≤ kStar + 1)) (Real.exp_pos _).le
          · push Not at hhigh
            have hb_ne_k : b ≠ kStar := by
              intro hbk; subst hbk
              have hsc_lt : (s_cut : ℝ) < y := by linarith [hscut_y, hy_lo, hy_pos]
              linarith [hw.2.1]
            set sb : ℕ := ⌊walkSum w b⌋₊
            have hsb_lt : sb < s_cut := Nat.floor_lt hwb_nn |>.mpr hhigh
            have hwb_bin : walkSum w b ∈ Ico (sb : ℝ) ((sb : ℝ) + 1) := ⟨Nat.floor_le hwb_nn, Nat.lt_floor_add_one _⟩
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
            have hpick : ∑ a ∈ Finset.range (b + 1), ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b)) ≤
                ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
                  (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                    (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w :=
              Finset.sum_le_sum fun a _ => by
                have hmem : w ∈ G ∩ {w | walkSum w b ∈ Ico (sb : ℝ) ((sb : ℝ) + 1)} := ⟨hw, hwb_bin⟩
                calc ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))
                    = (G ∩ {w | walkSum w b ∈ Ico (sb : ℝ) ((sb : ℝ) + 1)}).indicator
                        (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w :=
                      (Set.indicator_of_mem hmem (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b)))).symm
                  _ ≤ ∑ s ∈ Finset.range s_cut,
                        (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                          (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w :=
                      Finset.single_le_sum (f := fun s : ℕ =>
                        (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                          (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w)
                        (fun _ _ => bot_le) (Finset.mem_range.mpr hsb_lt)
            by_cases hbh : b ≤ kStar / 2
            · simp only [hbh, ↓reduceIte]; exact hpick.trans (le_trans (le_add_left le_rfl) le_self_add)
            · have h2 : kStar / 2 < b ∧ b < kStar := ⟨by omega, by omega⟩
              simp only [h2, and_self, ↓reduceIte]; exact hpick.trans (le_add_left le_rfl)
        calc ∑ b ∈ Finset.range (kStar + 1), ENNReal.ofReal (∑ a ∈ Finset.range (b + 1), Real.exp (-walkSum w a - walkSum w b))
            ≤ ∑ b ∈ Finset.range (kStar + 1), (ENNReal.ofReal (((kStar : ℝ) + 1) * Real.exp (-(s_cut : ℝ))) +
                (if b ≤ kStar / 2 then ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
                    (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                      (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w else 0) +
                (if kStar / 2 < b ∧ b < kStar then ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
                    (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                      (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w else 0)) :=
              Finset.sum_le_sum hpart
          _ = ENNReal.ofReal (((kStar : ℝ) + 1) ^ 2 * Real.exp (-(s_cut : ℝ))) +
              ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
                (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                  (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w +
              ∑ b ∈ Finset.Ioo (kStar / 2) kStar, ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
                (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                  (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
              congr 1
              · congr 1
                · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                  congr 1; push_cast; ring
                · rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
                  ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
              · rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
                ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega
      · rw [Set.indicator_of_notMem hw]; exact bot_le
    -- Integrate the 3 pieces term-by-term
    have hmeas_piece : ∀ b a s : ℕ, Measurable fun w : Fin kStar → ℝ =>
        (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
          (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w := fun b a s =>
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_walkSum a).neg.sub (measurable_walkSum b)))).indicator
        (hG_meas.inter (measurableSet_Ico.preimage (measurable_walkSum b)))
    have hint_eq : ∫⁻ w, ENNReal.ofReal 2 *
          (G.indicator (fun _ => ENNReal.ofReal (((kStar : ℝ) + 1) ^ 2 * Real.exp (-(s_cut : ℝ)))) w +
            ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
              (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w +
            ∑ b ∈ Finset.Ioo (kStar / 2) kStar, ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
              (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w) ∂(stdWalkMeasure kStar) =
        ENNReal.ofReal 2 *
          (ENNReal.ofReal (((kStar : ℝ) + 1) ^ 2 * Real.exp (-(s_cut : ℝ))) * stdWalkMeasure kStar G +
            ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
              ∫⁻ w, (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w ∂(stdWalkMeasure kStar) +
            ∑ b ∈ Finset.Ioo (kStar / 2) kStar, ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
              ∫⁻ w, (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
                (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w ∂(stdWalkMeasure kStar)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      set f1 : (Fin kStar → ℝ) → ℝ≥0∞ := fun w =>
        G.indicator (fun _ => ENNReal.ofReal (((kStar : ℝ) + 1) ^ 2 * Real.exp (-(s_cut : ℝ)))) w
      set f2 : (Fin kStar → ℝ) → ℝ≥0∞ := fun w =>
        ∑ b ∈ Finset.range (kStar / 2 + 1), ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
          (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
            (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w
      set f3 : (Fin kStar → ℝ) → ℝ≥0∞ := fun w =>
        ∑ b ∈ Finset.Ioo (kStar / 2) kStar, ∑ a ∈ Finset.range (b + 1), ∑ s ∈ Finset.range s_cut,
          (G ∩ {w | walkSum w b ∈ Ico (s : ℝ) ((s : ℝ) + 1)}).indicator
            (fun w => ENNReal.ofReal (Real.exp (-walkSum w a - walkSum w b))) w
      have h1 : Measurable f1 := measurable_const.indicator hG_meas
      have h2 : Measurable f2 :=
        Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun s _ => hmeas_piece b a s
      change ∫⁻ w, (f1 w + f2 w + f3 w) ∂(stdWalkMeasure kStar) = _
      rw [lintegral_add_left (f := fun w => f1 w + f2 w) (h1.add h2), lintegral_add_left (f := f1) h1]
      dsimp only [f1, f2, f3]
      rw [lintegral_indicator_const hG_meas,
        lintegral_finsetSum _ fun b _ => Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun s _ => hmeas_piece b a s,
        lintegral_finsetSum _ fun b _ => Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun s _ => hmeas_piece b a s]
      simp_rw [lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun s _ => hmeas_piece _ a s,
        lintegral_finsetSum _ fun s _ => hmeas_piece _ _ s]
    have hint_all := (lintegral_mono hexpand).trans_eq hint_eq
    -- Piece 1: High-`S_b` tail `≤ 128 (y / K^{3/2}) exp(-y² / K)`
    have hp1 : ENNReal.ofReal (((kStar : ℝ) + 1) ^ 2 * Real.exp (-(s_cut : ℝ))) * stdWalkMeasure kStar G ≤
        ENNReal.ofReal (128 * (y / ((K : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ))) := by
      refine (mul_le_mul_of_nonneg_left hG_prob bot_le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsc_ge : 10 * Real.log ((K : ℝ) + 2) ≤ (s_cut : ℝ) := by
        dsimp only [s_cut]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
      have hexp_sc : Real.exp (-(s_cut : ℝ)) ≤ ((K : ℝ) + 2) ^ (-(10 : ℝ)) := by
        rw [Real.rpow_def_of_pos (by positivity)]; exact Real.exp_le_exp.mpr (by linarith)
      have hK_pow : ((kStar : ℝ) + 1) ^ 2 * ((K : ℝ) + 2) ^ (-(10 : ℝ)) ≤ ((K : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        have hk2_le : ((kStar : ℝ) + 1) ^ 2 ≤ ((K : ℝ) + 2) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : kStar + 1 ≤ K + 2)) 2
        calc ((kStar : ℝ) + 1) ^ 2 * ((K : ℝ) + 2) ^ (-(10 : ℝ))
            ≤ ((K : ℝ) + 2) ^ (2 : ℝ) * ((K : ℝ) + 2) ^ (-(10 : ℝ)) :=
              mul_le_mul_of_nonneg_right hk2_le (Real.rpow_nonneg (by positivity) _)
          _ = ((K : ℝ) + 2) ^ (-(8 : ℝ)) := by rw [← Real.rpow_add (by positivity)]; norm_num
          _ ≤ (K : ℝ) ^ (-(3 / 2 : ℝ)) := by
              calc ((K : ℝ) + 2) ^ (-(8 : ℝ)) ≤ ((K : ℝ) + 2) ^ (-(3 / 2 : ℝ)) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                _ ≤ (K : ℝ) ^ (-(3 / 2 : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos hK_pos (by linarith) (by norm_num)
          _ = ((K : ℝ) ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg hK_pos.le _
      have hexp_K : Real.exp (-y ^ 2 / (kStar : ℝ)) ≤ Real.exp (-y ^ 2 / (K : ℝ)) := by
        apply Real.exp_le_exp.mpr; rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg y) hk_pos (by exact_mod_cast hkK)
      have hnum_le : (y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ)) ≤ 2 * y := by
        have h1 : (1 : ℝ) ≤ (kStar : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
        exact (div_le_self (by positivity) h1).trans (by linarith)
      calc ((kStar : ℝ) + 1) ^ 2 * Real.exp (-(s_cut : ℝ)) *
              (64 * ((y + Real.sqrt (kStar : ℝ)) / ((kStar : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (kStar : ℝ)))
          ≤ (((K : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (64 * (2 * y) * Real.exp (-y ^ 2 / (K : ℝ))) :=
            mul_le_mul ((mul_le_mul_of_nonneg_left hexp_sc (by positivity)).trans hK_pow)
              (mul_le_mul (mul_le_mul_of_nonneg_left hnum_le (by norm_num)) hexp_K (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
        _ = 128 * (y / ((K : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)) := by ring
    -- Piece 2: Low-`S_b` with `b ≤ kStar / 2` via `premax_low_sb_pair_le_half`
    have hp2 := premax_piece2_le_half_sum hk2 hkK h4scut_le hy_lo hy_hi h16log_scut (by omega : 4 ≤ K)
    have hp3 := premax_piece3_gt_half_sum hk2 hkK hy_lo hscut_y
    -- Combine the 3 pieces in `hint_all`
    refine hint_all.trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp1 hp2) hp3) bot_le).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hnn1 : 0 ≤ 1 / (y * Real.sqrt (kStar : ℝ)) := by positivity
    have hnn2 : 0 ≤ y / ((K : ℝ) ^ (3 / 2 : ℝ)) := by positivity
    have hre : 0 ≤ Real.exp (-y ^ 2 / (K : ℝ)) := (Real.exp_pos _).le
    have hsum_c : 2 * (128 * (y / ((K : ℝ) ^ (3 / 2 : ℝ))) +
          (2 : ℝ) ^ 62 * (1 / (y * Real.sqrt (kStar : ℝ)) + y / ((K : ℝ) ^ (3 / 2 : ℝ))) +
          (2 : ℝ) ^ 56 * (1 / (y * Real.sqrt (kStar : ℝ)) + y / ((K : ℝ) ^ (3 / 2 : ℝ)))) ≤
        (2 : ℝ) ^ 64 * (1 / (y * Real.sqrt (kStar : ℝ)) + y / ((K : ℝ) ^ (3 / 2 : ℝ))) := by
      have hc : (2 : ℝ) * (128 + (2 : ℝ) ^ 62 + (2 : ℝ) ^ 56) ≤ (2 : ℝ) ^ 64 := by norm_num
      nlinarith only [hc, hnn1, hnn2]
    calc 2 * (128 * (y / ((K : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)) +
            (2 : ℝ) ^ 62 * (1 / (y * Real.sqrt (kStar : ℝ)) + y / ((K : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)) +
            (2 : ℝ) ^ 56 * (1 / (y * Real.sqrt (kStar : ℝ)) + y / ((K : ℝ) ^ (3 / 2 : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)))
        = (2 * (128 * (y / ((K : ℝ) ^ (3 / 2 : ℝ))) +
            (2 : ℝ) ^ 62 * (1 / (y * Real.sqrt (kStar : ℝ)) + y / ((K : ℝ) ^ (3 / 2 : ℝ))) +
            (2 : ℝ) ^ 56 * (1 / (y * Real.sqrt (kStar : ℝ)) + y / ((K : ℝ) ^ (3 / 2 : ℝ))))) *
          Real.exp (-y ^ 2 / (K : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum_c hre

/-! ## 2. Headline Binned Full-Width `L²` Sum -/
end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `JointBallotStep`: exercises `premax_step_L2_bound` at `K = 10 ^ 7`, `kStar = 1`. -/
example :
    ENNReal.ofReal (Real.exp ((1 : ℕ) : ℝ)) *
      ∫⁻ z₁, ({z₁ : Fin 1 → ℝ | (∀ j < 1, driftedWalk 1 z₁ j < driftedWalk 1 z₁ 1) ∧
          driftedWalk 1 z₁ 1 ∈ Ico (Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ))) (Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ)) + 1)}).indicator
        (fun z₁ => ENNReal.ofReal ((∑ j ∈ Finset.range 2, Real.exp (driftedWalk 1 z₁ j)) ^ 2)) z₁
      ∂(stdWalkMeasure 1) ≤
    ENNReal.ofReal ((2 : ℝ) ^ 64 *
      ((1 / (Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ)) * Real.sqrt ((1 : ℕ) : ℝ))) +
        (Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ)) / (((10 ^ 7 : ℕ) : ℝ) ^ (3 / 2 : ℝ)))) *
      Real.exp (-(Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ))) ^ 2 / ((10 ^ 7 : ℕ) : ℝ))) := by
  refine premax_step_L2_bound (K := 10 ^ 7) (kStar := 1) le_rfl le_rfl (by omega) le_rfl ?_
  have hlog : (1 : ℝ) ≤ Real.log ((10 ^ 7 : ℕ) : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by push_cast; linarith [Real.exp_one_lt_d9])
  have h1 : Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ)) ≤ Real.sqrt (4 * (((10 ^ 7 : ℕ) : ℝ) * Real.log ((10 ^ 7 : ℕ) : ℝ))) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  exact h1

end BallotBessel.OmniSqrt2
