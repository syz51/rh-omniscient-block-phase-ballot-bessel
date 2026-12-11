/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.RampedBallotWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Case 1 (`M_K ≥ y₀`) Pointwise Ramped Decomposition & Integrability

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero `HardGap`):
1. `truncVec`: coordinate restriction `Fin K → ℝ` to `Fin k → ℝ` (`k ≤ K`).
2. `sum_exp_neg_sub_le_two`: `∑ r : Fin k, exp (r - k) ≤ 2`.
3. `integrable_lastExitHat_stdWalk`: `Integrable (lastExitHat k k m y₀) (stdWalkMeasure k)` via Girsanov.
4. `case1_pointwise_ramped_decomp`: absorbs the deep tail `M_K - W_j > M_cut + 1` into `m = 0` and
   decomposes `(∑_{j ≤ K} exp (driftedWalk 1 Z j))²` into `8 ∑_{m=0}^{M_cut} (m+1)² e^{-2m} ∑_{k=1}^K g₀(Z|_k)²`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real Finset MeasureTheory Set Filter
open BallotBessel.ProbEngine
  (stdWalkMeasure walkSum driftedWalk walkMax walkSum_zero
   stdWalkMeasure_girsanov_tilt stdWalkMeasure_split_mp splitMeasEquiv walkSum_split_le
   measurable_walkSum)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-- Restriction of a `Fin K → ℝ` walk step vector to `Fin k → ℝ` (padded by `0` if `r.1 ≥ K`). -/
def truncVec {K : ℕ} (k : ℕ) (Z : Fin K → ℝ) : Fin k → ℝ :=
  fun r => if h : r.1 < K then Z ⟨r.1, h⟩ else 0

private lemma walkSum_truncVec {K k : ℕ} (hkK : k ≤ K) (Z : Fin K → ℝ) {j : ℕ} (hj : j ≤ k) :
    walkSum (truncVec k Z) j = walkSum Z j := by
  unfold walkSum truncVec
  have h1 : ∑ r : Fin k, (if r.1 < j then if h : r.1 < K then Z ⟨r.1, h⟩ else 0 else 0) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.1 < j), Z ⟨r.1, lt_of_lt_of_le r.2 hkK⟩ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => by simp [lt_of_lt_of_le r.2 hkK]
  have h2 : ∑ r : Fin K, (if r.1 < j then Z r else 0) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin K => r.1 < j), Z r := by rw [← Finset.sum_filter]
  rw [h1, h2]
  refine Finset.sum_bij (fun (r : Fin k) _ => (⟨r.1, lt_of_lt_of_le r.2 hkK⟩ : Fin K))
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
    (fun r₁ _ r₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun r hr => ⟨⟨r.1, lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, Fin.ext rfl⟩)
    (fun _ _ => rfl)

private lemma driftedWalk_truncVec {K k : ℕ} (hkK : k ≤ K) (Z : Fin K → ℝ) {j : ℕ} (hj : j ≤ k) :
    driftedWalk 1 (truncVec k Z) j = driftedWalk 1 Z j := by
  unfold driftedWalk; rw [walkSum_truncVec hkK Z hj]

private lemma sum_inv_sq_succ_le_two (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 := by
  have htele : ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((k : ℝ) + 1) := by
    intro k; induction k with
    | zero => simp; norm_num
    | succ j ihj =>
      rw [Finset.sum_range_succ]
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hj2 : (0 : ℝ) < (j : ℝ) + 1 + 1 := by positivity
      have hstep : (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1) := by
        push_cast; rw [div_sub_div _ _ hj1.ne' hj2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  linarith [htele N, (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))]

/-- Exponential Cauchy–Schwarz weight sum `∑ r : Fin k, exp (r - k) ≤ 2`. -/
theorem sum_exp_neg_sub_le_two (k : ℕ) :
    ∑ r : Fin k, Real.exp ((r.1 : ℝ) - (k : ℝ)) ≤ 2 := by
  have hrew : ∑ r : Fin k, Real.exp ((r.1 : ℝ) - (k : ℝ)) =
      ∑ j ∈ Finset.range k, (Real.exp (-1)) ^ (j + 1) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_bij (fun r _ => k - 1 - r) (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
      (fun r₁ h1 r₂ h2 heq => by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
      (fun j hj => ⟨k - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
      (fun r hr => ?_)
    have hr' : r < k := Finset.mem_range.mp hr
    simp only [hr', ↓reduceDIte]
    rw [← Real.exp_nat_mul]; congr 1
    have hcast : ((k - 1 - r + 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := by
      have h1 : k - 1 - r + 1 = k - r := by omega
      rw [h1, Nat.cast_sub hr'.le]
    rw [hcast]; ring
  rw [hrew]
  have hlt : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
  calc ∑ j ∈ Finset.range k, (Real.exp (-1)) ^ (j + 1)
      ≤ ∑ j ∈ Finset.range k, ((1 / 2 : ℝ)) ^ (j + 1) :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (Real.exp_pos _).le hlt _
    _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range k, ((1 / 2 : ℝ)) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    _ ≤ (1 / 2 : ℝ) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [geom_sum_eq (by norm_num), show ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ k by ring]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    _ ≤ 2 := by norm_num

/-- `lastExitHat k k m y₀` is integrable under `stdWalkMeasure k` for every `k, m, y₀`. -/
private lemma lintegral_sum_finset {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem integrable_lastExitHat_stdWalk (k m : ℕ) (y₀ : ℝ) :
    Integrable (lastExitHat k k m y₀) (stdWalkMeasure k) := by
  have hmeas : Measurable (lastExitHat k k m y₀) := measurable_lastExitHat k k m y₀
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (lastExitHat_nonneg k k m y₀))]
  have hpt : ∀ z : Fin k → ℝ, ENNReal.ofReal (lastExitHat k k m y₀ z) ≤
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ 2) *
        ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (Real.exp (2 * walkSum z j)) := fun z => by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold lastExitHat; dsimp only; split_ifs with h
    · have hcard : (((Finset.range (k + 1)).filter
          (fun j => walkMax 1 z k - ((m : ℝ) + 83) ≤ driftedWalk 1 z j)).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (k + 1))
      obtain ⟨jM, hjM, hjM_eq⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ (fun j => driftedWalk 1 z j)
      have hexp_le : Real.exp (2 * walkMax 1 z k) ≤ ∑ j ∈ Finset.range (k + 1), Real.exp (2 * walkSum z j) := by
        calc Real.exp (2 * walkMax 1 z k) = Real.exp (2 * driftedWalk 1 z jM) := by rw [← hjM_eq]; rfl
          _ ≤ Real.exp (2 * walkSum z jM) := Real.exp_le_exp.mpr (by unfold driftedWalk; linarith [Nat.cast_nonneg (α := ℝ) jM])
          _ ≤ _ := Finset.single_le_sum (f := fun j => Real.exp (2 * walkSum z j)) (fun _ _ => (Real.exp_pos _).le) hjM
      rw [mul_comm (((k + 1 : ℕ) : ℝ) ^ 2)]
      exact mul_le_mul hexp_le (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    · positivity
  have hj_fin : ∀ j ∈ Finset.range (k + 1),
      ∫⁻ z, ENNReal.ofReal (Real.exp (2 * walkSum z j)) ∂(stdWalkMeasure k) < ⊤ := fun j hj => by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmp := stdWalkMeasure_split_mp hjk
    have heq_j : ∫⁻ z, ENNReal.ofReal (Real.exp (2 * walkSum z j)) ∂(stdWalkMeasure k) =
        ∫⁻ z₁, ENNReal.ofReal (Real.exp (2 * walkSum z₁ j)) ∂(stdWalkMeasure j) := by
      rw [← hmp.lintegral_comp_emb (splitMeasEquiv hjk).measurableEmbedding]
      have hsimp : (fun p : (Fin j → ℝ) × (Fin (k - j) → ℝ) =>
          ENNReal.ofReal (Real.exp (2 * walkSum (splitMeasEquiv hjk p) j))) =
          fun p => ENNReal.ofReal (Real.exp (2 * walkSum p.1 j)) * (1 : ℝ≥0∞) := by
        ext ⟨z₁, z₂⟩; rw [mul_one, walkSum_split_le hjk z₁ z₂ le_rfl]
      have hmf : AEMeasurable (fun z₁ : Fin j → ℝ => ENNReal.ofReal (Real.exp (2 * walkSum z₁ j))) (stdWalkMeasure j) :=
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_walkSum j)))).aemeasurable
      rw [hsimp, MeasureTheory.lintegral_prod_mul hmf measurable_const.aemeasurable]
      simp
    rw [heq_j]
    have htilt := stdWalkMeasure_girsanov_tilt (K := j) (μ := -1) (f := fun _ => (1 : ℝ≥0∞)) measurable_const
    have hmul_eq : ENNReal.ofReal (Real.exp (-(j : ℝ))) *
        ∫⁻ w, ENNReal.ofReal (Real.exp (2 * walkSum w j)) ∂(stdWalkMeasure j) = 1 := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hcon : ∫⁻ w, ENNReal.ofReal (Real.exp (-(j : ℝ))) * ENNReal.ofReal (Real.exp (2 * walkSum w j)) ∂(stdWalkMeasure j) =
          ∫⁻ w, (1 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (-1) * walkSum w j - (j : ℝ) * (-1) ^ 2)) ∂(stdWalkMeasure j) := by
        refine lintegral_congr fun w => ?_
        rw [one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      rw [hcon, ← htilt]; simp
    have hfin_j : ∫⁻ w, ENNReal.ofReal (Real.exp (2 * walkSum w j)) ∂(stdWalkMeasure j) = ENNReal.ofReal (Real.exp (j : ℝ)) := by
      have h1 := congrArg (fun x => ENNReal.ofReal (Real.exp (j : ℝ)) * x) hmul_eq
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        ENNReal.ofReal_one, one_mul, mul_one] at h1
      exact h1
    rw [hfin_j]; exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sum_finset (Finset.range (k + 1)) (fun j z => ENNReal.ofReal (Real.exp (2 * walkSum z j)))
      fun j _ => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_walkSum j)))]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr hj_fin)

set_option maxHeartbeats 400000 in
/-- **Pointwise Case-1 Depth-`m` & Last-Exit `k` Ramped Decomposition (`case1_pointwise_ramped_decomp`):** -/
theorem case1_pointwise_ramped_decomp {K M_cut : ℕ} {y₀ B_box B_max : ℝ}
    (_hK : 1 ≤ K) (hy₀ : 1 ≤ y₀)
    (htail : ((K : ℝ) + 1) * Real.exp (-((M_cut : ℝ) + 1)) ≤ 1)
    {Z : Fin K → ℝ}
    (hZ_box : ∀ r : Fin K, |Z r| ≤ B_box - 151)
    (hM_lo : y₀ ≤ walkMax 1 Z K) (hM_hi : walkMax 1 Z K ≤ B_max - 151) :
    (∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 Z j)) ^ 2 ≤
      8 * ∑ m ∈ Finset.range (M_cut + 1),
        ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
          ∑ k ∈ Finset.Icc 1 K,
            (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k Z)) ^ 2 := by
  set M_K : ℝ := walkMax 1 Z K
  obtain ⟨jStar, hjStar_mem, hjStar_eq⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩ (fun j => driftedWalk 1 Z j)
  change M_K = driftedWalk 1 Z jStar at hjStar_eq
  have hjStar_ge1 : 1 ≤ jStar := by
    by_contra h0; push Not at h0
    have hj0 : jStar = 0 := by omega
    rw [hj0] at hjStar_eq; unfold driftedWalk at hjStar_eq; rw [walkSum_zero] at hjStar_eq; simp at hjStar_eq; linarith
  have hm_dom : ∀ m ∈ Finset.range (M_cut + 1),
      Real.exp M_K * (((Finset.range (K + 1)).filter (fun j => M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j)).card : ℝ) ≤
        Real.sqrt (∑ k ∈ Finset.Icc 1 K, (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k Z)) ^ 2) := fun m _ => by
    set S_m : Finset ℕ := (Finset.range (K + 1)).filter (fun j => M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j)
    have hne : S_m.Nonempty := ⟨jStar, Finset.mem_filter.mpr ⟨hjStar_mem, by linarith⟩⟩
    set k_m : ℕ := S_m.max' hne
    have hk_mem : k_m ∈ S_m := Finset.max'_mem S_m hne
    have hk_ge_jStar : jStar ≤ k_m := Finset.le_max' S_m jStar (Finset.mem_filter.mpr ⟨hjStar_mem, by linarith⟩)
    have hk_ge1 : 1 ≤ k_m := le_trans hjStar_ge1 hk_ge_jStar
    have hk_leK : k_m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
    have hMk_eq : walkMax 1 (truncVec k_m Z) k_m = M_K := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun j hj => by
          rw [driftedWalk_truncVec hk_leK Z (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          exact Finset.le_sup' (f := fun j => driftedWalk 1 Z j) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      · rw [hjStar_eq, ← driftedWalk_truncVec hk_leK Z hk_ge_jStar]
        exact Finset.le_sup' (f := fun j => driftedWalk 1 (truncVec k_m Z) j) (Finset.mem_range.mpr (by omega))
    have hbox_le : (Finset.univ : Finset (Fin k_m)).sup' ⟨⟨0, hk_ge1⟩, Finset.mem_univ _⟩ (fun r => |truncVec k_m Z r|) ≤ B_box - 151 :=
      Finset.sup'_le _ _ fun r _ => by
        unfold truncVec; simp only [lt_of_lt_of_le r.2 hk_leK, ↓reduceDIte]; exact hZ_box ⟨r.1, lt_of_lt_of_le r.2 hk_leK⟩
    have hr1 : rampFun (B_max - 150 + 0 - walkMax 1 (truncVec k_m Z) k_m) = 1 := by rw [hMk_eq]; exact rampFun_eq_one (by linarith)
    have hr2 : rampFun (B_box - 150 + 0 - (Finset.univ : Finset (Fin k_m)).sup' ⟨⟨0, hk_ge1⟩, Finset.mem_univ _⟩ (fun r => |truncVec k_m Z r|)) = 1 :=
      rampFun_eq_one (by linarith)
    have hr3 : rampFun (walkMax 1 (truncVec k_m Z) k_m - (y₀ - 1 - 0)) = 1 := by rw [hMk_eq]; exact rampFun_eq_one (by linarith)
    have hr4 : rampFun (driftedWalk 1 (truncVec k_m Z) k_m - walkMax 1 (truncVec k_m Z) k_m + ((m : ℝ) + 2 + 0)) = 1 := by
      rw [hMk_eq, driftedWalk_truncVec hk_leK Z le_rfl]; exact rampFun_eq_one (by linarith [(Finset.mem_filter.mp hk_mem).2])
    have hcard_le_sum : (S_m.card : ℝ) ≤
        ∑ j ∈ Finset.range (k_m + 1), rampFun (driftedWalk 1 (truncVec k_m Z) j - walkMax 1 (truncVec k_m Z) k_m + ((m : ℝ) + 2 + 0)) := by
      have hsub_Sm : S_m ⊆ Finset.range (k_m + 1) := fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_m j hj))
      calc (S_m.card : ℝ) = ∑ _j ∈ S_m, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ j ∈ S_m, rampFun (driftedWalk 1 (truncVec k_m Z) j - walkMax 1 (truncVec k_m Z) k_m + ((m : ℝ) + 2 + 0)) :=
            Finset.sum_le_sum fun j hj => by
              rw [hMk_eq, driftedWalk_truncVec hk_leK Z (Finset.le_max' S_m j hj), rampFun_eq_one (by linarith [(Finset.mem_filter.mp hj).2])]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_Sm fun _ _ _ => rampFun_nonneg _
    have hg_ge : Real.exp M_K * (S_m.card : ℝ) ≤ rampedLastExitBox k_m m y₀ B_box B_max 0 (truncVec k_m Z) := by
      have hk_pos : 0 < k_m := by omega
      unfold rampedLastExitBox; dsimp only; rw [dite_eq_left hk_pos]
      rw [hr1, hr2, hr3, hr4, hMk_eq]; simp only [one_mul]
      rw [hMk_eq] at hcard_le_sum
      exact mul_le_mul_of_nonneg_left hcard_le_sum (Real.exp_pos _).le
    calc Real.exp M_K * (S_m.card : ℝ)
        ≤ rampedLastExitBox k_m m y₀ B_box B_max 0 (truncVec k_m Z) := hg_ge
      _ = Real.sqrt ((rampedLastExitBox k_m m y₀ B_box B_max 0 (truncVec k_m Z)) ^ 2) :=
          (Real.sqrt_sq (rampedLastExitBox_nonneg _ _ _ _ _ _ _)).symm
      _ ≤ Real.sqrt (∑ k ∈ Finset.Icc 1 K, (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k Z)) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.single_le_sum
            (f := fun k => (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k Z)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_Icc.mpr ⟨hk_ge1, hk_leK⟩))
  have hsum_le : ∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 Z j) ≤
      2 * ∑ m ∈ Finset.range (M_cut + 1), Real.exp (-(m : ℝ)) *
        (Real.exp M_K * (((Finset.range (K + 1)).filter (fun j => M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j)).card : ℝ)) := by
    have hpt_j : ∀ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 Z j) ≤
        Real.exp M_K * Real.exp (-((M_cut : ℝ) + 1)) +
        ∑ m ∈ Finset.range (M_cut + 1),
          if M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j then Real.exp M_K * Real.exp (-(m : ℝ)) else 0 := fun j hj => by
      have hj_leM : driftedWalk 1 Z j ≤ M_K := Finset.le_sup' (f := fun j => driftedWalk 1 Z j) hj
      by_cases hdeep : driftedWalk 1 Z j < M_K - ((M_cut : ℝ) + 1)
      · have h1 : Real.exp (driftedWalk 1 Z j) ≤ Real.exp M_K * Real.exp (-((M_cut : ℝ) + 1)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (M_cut + 1),
            if M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j then Real.exp M_K * Real.exp (-(m : ℝ)) else 0 :=
          Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
        linarith only [h1, hsum_nn]
      · push Not at hdeep
        have hex : ∃ m ∈ Finset.range (M_cut + 1), M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j ∧ driftedWalk 1 Z j ≤ M_K - (m : ℝ) := by
          by_cases heq : M_K - driftedWalk 1 Z j = (M_cut : ℝ) + 1
          · exact ⟨M_cut, Finset.mem_range.mpr (Nat.lt_succ_self _), by linarith, by linarith⟩
          · set d : ℕ := ⌊M_K - driftedWalk 1 Z j⌋₊
            have hlt : M_K - driftedWalk 1 Z j < ((M_cut + 1 : ℕ) : ℝ) := by push_cast; exact lt_of_le_of_ne (by linarith) heq
            have hd_lt : d < M_cut + 1 := (Nat.floor_lt (by linarith)).mpr hlt
            exact ⟨d, Finset.mem_range.mpr hd_lt, by linarith [Nat.lt_floor_add_one (M_K - driftedWalk 1 Z j)],
              by linarith [Nat.floor_le (by linarith : 0 ≤ M_K - driftedWalk 1 Z j)]⟩
        obtain ⟨m₀, hm₀, hlo, hhi⟩ := hex
        have hterm : Real.exp (driftedWalk 1 Z j) ≤
            (if M_K - ((m₀ : ℝ) + 1) ≤ driftedWalk 1 Z j then Real.exp M_K * Real.exp (-(m₀ : ℝ)) else 0) := by
          rw [ite_eq_left_of_eq_true _ _ (eq_true hlo), ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hle_sum := Finset.single_le_sum (s := Finset.range (M_cut + 1))
          (f := fun m : ℕ => if M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j then Real.exp M_K * Real.exp (-(m : ℝ)) else 0)
          (fun _ _ => by split_ifs <;> positivity) hm₀
        have hpos : 0 < Real.exp M_K * Real.exp (-((M_cut : ℝ) + 1)) := by positivity
        linarith only [hterm, hle_sum, hpos]
    have hsum1 : ∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 Z j) ≤
        Real.exp M_K * (((K : ℝ) + 1) * Real.exp (-((M_cut : ℝ) + 1))) +
        ∑ m ∈ Finset.range (M_cut + 1), Real.exp (-(m : ℝ)) *
          (Real.exp M_K * (((Finset.range (K + 1)).filter (fun j => M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j)).card : ℝ)) := by
      calc ∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 Z j)
          ≤ ∑ j ∈ Finset.range (K + 1), (Real.exp M_K * Real.exp (-((M_cut : ℝ) + 1)) +
              ∑ m ∈ Finset.range (M_cut + 1), if M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j then Real.exp M_K * Real.exp (-(m : ℝ)) else 0) :=
            Finset.sum_le_sum hpt_j
        _ = Real.exp M_K * (((K : ℝ) + 1) * Real.exp (-((M_cut : ℝ) + 1))) +
            ∑ m ∈ Finset.range (M_cut + 1), ∑ j ∈ Finset.range (K + 1),
              if M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j then Real.exp M_K * Real.exp (-(m : ℝ)) else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Finset.sum_comm]
            ring
        _ = _ := by congr 1; refine Finset.sum_congr rfl fun m _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    have htail_abs : Real.exp M_K * (((K : ℝ) + 1) * Real.exp (-((M_cut : ℝ) + 1))) ≤
        ∑ m ∈ Finset.range (M_cut + 1), Real.exp (-(m : ℝ)) *
          (Real.exp M_K * (((Finset.range (K + 1)).filter (fun j => M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j)).card : ℝ)) := by
      have hcard0 : (1 : ℝ) ≤ (((Finset.range (K + 1)).filter (fun j => M_K - (((0 : ℕ) : ℝ) + 1) ≤ driftedWalk 1 Z j)).card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr ⟨jStar, Finset.mem_filter.mpr ⟨hjStar_mem, by linarith only [hjStar_eq]⟩⟩
      have h0_le := Finset.single_le_sum (s := Finset.range (M_cut + 1)) (f := fun m : ℕ => Real.exp (-(m : ℝ)) *
          (Real.exp M_K * (((Finset.range (K + 1)).filter (fun j => M_K - ((m : ℝ) + 1) ≤ driftedWalk 1 Z j)).card : ℝ)))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos M_cut))
      calc Real.exp M_K * (((K : ℝ) + 1) * Real.exp (-((M_cut : ℝ) + 1)))
          ≤ Real.exp M_K * 1 := mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
        _ ≤ Real.exp (-((0 : ℕ) : ℝ)) * (Real.exp M_K * (((Finset.range (K + 1)).filter (fun j => M_K - (((0 : ℕ) : ℝ) + 1) ≤ driftedWalk 1 Z j)).card : ℝ)) := by
            rw [Nat.cast_zero, neg_zero, Real.exp_zero, one_mul]; exact mul_le_mul_of_nonneg_left hcard0 (Real.exp_pos _).le
        _ ≤ _ := h0_le
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (M_cut + 1))
    (fun m => (1 : ℝ) / ((m : ℝ) + 1))
    (fun m => ((m : ℝ) + 1) * Real.exp (-(m : ℝ)) *
      Real.sqrt (∑ k ∈ Finset.Icc 1 K, (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k Z)) ^ 2))
  have hsum_dom : ∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 Z j) ≤
      2 * ∑ m ∈ Finset.range (M_cut + 1), ((1 : ℝ) / ((m : ℝ) + 1)) *
        (((m : ℝ) + 1) * Real.exp (-(m : ℝ)) *
          Real.sqrt (∑ k ∈ Finset.Icc 1 K, (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k Z)) ^ 2)) := by
    refine hsum_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) (by norm_num))
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) * (((m : ℝ) + 1) * Real.exp (-(m : ℝ)) *
        Real.sqrt (∑ k ∈ Finset.Icc 1 K, (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k Z)) ^ 2)) =
      Real.exp (-(m : ℝ)) * Real.sqrt (∑ k ∈ Finset.Icc 1 K, (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k Z)) ^ 2) := by
      field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
    rw [h1]; exact mul_le_mul_of_nonneg_left (hm_dom m hm) (Real.exp_pos _).le
  have hsq1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hsum_dom 2
  rw [mul_pow] at hsq1
  have hsum1_le : ∑ m ∈ Finset.range (M_cut + 1), ((1 : ℝ) / ((m : ℝ) + 1)) ^ 2 ≤ 2 :=
    (Finset.sum_le_sum fun _ _ => by rw [div_pow, one_pow]).trans (sum_inv_sq_succ_le_two M_cut)
  have hsum2_eq : ∑ m ∈ Finset.range (M_cut + 1),
        (((m : ℝ) + 1) * Real.exp (-(m : ℝ)) *
          Real.sqrt (∑ k ∈ Finset.Icc 1 K, (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k Z)) ^ 2)) ^ 2 =
      ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
        ∑ k ∈ Finset.Icc 1 K, (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k Z)) ^ 2 :=
    Finset.sum_congr rfl fun m _ => by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * -(m : ℝ) = -2 * (m : ℝ) by push_cast; ring]
  rw [hsum2_eq] at hcs
  have hsum2_nn : 0 ≤ ∑ m ∈ Finset.range (M_cut + 1), ((m : ℝ) + 1) ^ 2 * Real.exp (-2 * (m : ℝ)) *
      ∑ k ∈ Finset.Icc 1 K, (rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k Z)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcs2 := hcs.trans (mul_le_mul_of_nonneg_right hsum1_le hsum2_nn)
  nlinarith only [hsq1, hcs2]

end

/-- Concrete non-vacuity witness for `MiddleWindowCase1`: exercises `integrable_lastExitHat_stdWalk`
and `sum_exp_neg_sub_le_two` at `k = 1, m = 0, y₀ = 1`. -/
example :
    Integrable (lastExitHat 1 1 0 1) (stdWalkMeasure 1) ∧
    ∑ r : Fin 1, Real.exp ((r.1 : ℝ) - (1 : ℝ)) ≤ 2 :=
  ⟨integrable_lastExitHat_stdWalk 1 0 1, sum_exp_neg_sub_le_two 1⟩

end BallotBessel.OmniSqrt2
