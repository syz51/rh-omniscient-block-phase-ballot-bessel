/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MiddleWindowCase1
import BallotBessel.OmniSqrt2.WeightedMVGaussian
import BallotBessel.OmniSqrt2.ShellBFHDecomp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Case 1 Single-`(k, m)` Sobolev + MV-to-Gaussian Transfer

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Transfers `exp (-2 k₀) * (1 / T₀) * ∑_{t ∈ B_pts} (realTruncExp R_low (lowPrimePoly T₀ t) * g₀(Z|_k(t)))²`
at Gallagher scale `δ_k = exp(-(k₀ + k))` and uniform smoothing `σ = shellSigma T₀ = 10 / √K`
directly to `(10^7 * exp 104) * exp k * ∫ lastExitHat K k m y₀ d(stdWalkMeasure K)` plus the
explicit `WeightedMVGaussian` error `E_single`, with ZERO `√K` or `L_3` Sobolev loss!
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real Finset MeasureTheory Set Filter ProbabilityTheory
open MultiscaleBulk.Bulk
open BallotBessel.ProbEngine (stdWalkMeasure walkSum driftedWalk walkMax measurable_walkMax)
open MicroWindow.SeamC (primeSet primeSet_prime primeIoc primeIoc_prime)

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]; exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sup'_finset_mwt {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have hrew : (fun x => (insert a t).sup' hs (fun i => f i x)) = fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
        ext x; exact Finset.sup'_insert ht _
      rw [hrew]; exact (hf a (Finset.mem_insert_self a t)).max (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have hrew : (fun x => (insert a t).sup' hs (fun i => f i x)) = fun x => f a x := by ext x; simp [ht0]
      rw [hrew]; exact hf a (Finset.mem_insert_self a t)

private lemma intervalIntegral_sum_finset_mwt {ι : Type*} (s : Finset ι) {a b : ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hrew : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by ext x; exact Finset.sum_insert hi
    rw [hrew, intervalIntegral.integral_add ((hf i (Finset.mem_insert_self i t)).intervalIntegrable _ _)
      ((continuous_sum_finset t f fun j hj => hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable _ _),
      Finset.sum_insert hi, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma measurable_lastExitHatBox_mwt {k m : ℕ} (y₀ B_box B_max : ℝ) :
    Measurable (lastExitHatBox k k m y₀ B_box B_max) := by
  unfold lastExitHatBox
  have hc : MeasurableSet ((⋂ r : Fin k, {u : Fin k → ℝ | |u r| ≤ B_box}) ∩ {u : Fin k → ℝ | walkMax 1 u k ≤ B_max}) :=
    (MeasurableSet.iInter fun r => measurableSet_le (measurable_pi_apply r).abs measurable_const).inter
      (measurableSet_le (measurable_walkMax 1 k) measurable_const)
  have hc' : {u : Fin k → ℝ | (∀ r : Fin k, |u r| ≤ B_box) ∧ walkMax 1 u k ≤ B_max} =
      (⋂ r : Fin k, {u : Fin k → ℝ | |u r| ≤ B_box}) ∩ {u : Fin k → ℝ | walkMax 1 u k ≤ B_max} := by ext u; simp [Set.mem_iInter]
  exact Measurable.ite (hc'.symm ▸ hc) (measurable_lastExitHat k k m y₀) measurable_const

private lemma lastExitHatBox_integrable_and_L1_le {k m : ℕ} {y₀ B_box B_max : ℝ} (hBbox : 0 < B_box) :
    Integrable (lastExitHatBox k k m y₀ B_box B_max) volume ∧
    ∫ u : Fin k → ℝ, lastExitHatBox k k m y₀ B_box B_max u ≤
      (2 * B_box) ^ k * (Real.exp (2 * B_max) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  set C_hi : ℝ := Real.exp (2 * B_max) * ((k + 1 : ℕ) : ℝ) ^ 2
  set dom : (Fin k → ℝ) → ℝ := fun u => C_hi * ∏ r : Fin k, (Set.Icc (-B_box) B_box).indicator (fun _ => (1 : ℝ)) (u r)
  have h1d_int : Integrable ((Set.Icc (-B_box) B_box).indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have h1d_eq : ∫ x : ℝ, (Set.Icc (-B_box) B_box).indicator (fun _ => (1 : ℝ)) x = 2 * B_box := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith)]; ring
  have hprod_int : Integrable (fun u : Fin k → ℝ => ∏ r : Fin k, (Set.Icc (-B_box) B_box).indicator (fun _ => (1 : ℝ)) (u r)) volume :=
    Integrable.fintype_prod (f := fun (_ : Fin k) (x : ℝ) => (Set.Icc (-B_box) B_box).indicator (fun _ => (1 : ℝ)) x) (fun _ => h1d_int)
  have hdom_int : Integrable dom volume := hprod_int.const_mul C_hi
  have hmeas_g : Measurable (lastExitHatBox k k m y₀ B_box B_max) := measurable_lastExitHatBox_mwt y₀ B_box B_max
  have hpt : ∀ u : Fin k → ℝ, lastExitHatBox k k m y₀ B_box B_max u ≤ dom u := fun u => by
    unfold lastExitHatBox; split_ifs with h
    · have hprod1 : ∏ r : Fin k, (Set.Icc (-B_box) B_box).indicator (fun _ => (1 : ℝ)) (u r) = 1 :=
        Finset.prod_eq_one fun r _ => Set.indicator_of_mem (abs_le.mp (h.1 r)) _
      dsimp only [dom]; rw [hprod1, mul_one]; unfold lastExitHat; dsimp only; split_ifs with h2
      · have hcard : (((Finset.range (k + 1)).filter
            (fun j => walkMax 1 u k - ((m : ℝ) + 83) ≤ driftedWalk 1 u j)).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (k + 1))
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [h.2])) (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (sq_nonneg _) (Real.exp_pos _).le
      · positivity
    · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun r _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hg_int : Integrable (lastExitHatBox k k m y₀ B_box B_max) volume :=
    hdom_int.mono' hmeas_g.aestronglyMeasurable (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (lastExitHatBox_nonneg _ _ _ _ _ _ _)]; exact hpt u)
  refine ⟨hg_int, (integral_mono hg_int hdom_int hpt).trans_eq ?_⟩
  dsimp only [dom]; rw [integral_const_mul, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (_ : Fin k) (x : ℝ) => (Set.Icc (-B_box) B_box).indicator (fun _ => (1 : ℝ)) x)]
  simp only [h1d_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma lastExitHatBox_stdWalk_le {K k m : ℕ} (hkK : k ≤ K) (y₀ B_box B_max : ℝ) :
    ∫ u : Fin k → ℝ, lastExitHatBox k k m y₀ B_box B_max u ∂(stdWalkMeasure k) ≤
      ∫ z : Fin K → ℝ, lastExitHat K k m y₀ z ∂(stdWalkMeasure K) := by
  have hmeas_g : Measurable (lastExitHatBox k k m y₀ B_box B_max) := measurable_lastExitHatBox_mwt y₀ B_box B_max
  have hle : ∀ u : Fin k → ℝ, lastExitHatBox k k m y₀ B_box B_max u ≤ lastExitHat k k m y₀ u := fun u => by
    unfold lastExitHatBox; split_ifs
    · exact le_rfl
    · exact lastExitHat_nonneg _ _ _ _ _
  have hint_hat := integrable_lastExitHat_stdWalk k m y₀
  have hint_box : Integrable (lastExitHatBox k k m y₀ B_box B_max) (stdWalkMeasure k) :=
    hint_hat.mono' hmeas_g.aestronglyMeasurable (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (lastExitHatBox_nonneg _ _ _ _ _ _ _)]; exact hle u)
  rw [← lastExitHat_marginal_eq hkK y₀]
  exact integral_mono hint_box hint_hat hle

private lemma setIntegral_two_windows_le {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    {T₀ δ : ℝ} (hT : 10 ≤ T₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {B_pts : Finset ℝ} (hB_sub : ∀ t ∈ B_pts, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t₁ ∈ B_pts, ∀ t₂ ∈ B_pts, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    ∑ t ∈ B_pts, ∫ x in (t - δ / 2)..(t + δ / 2), f x ≤
      (∫ x in (T₀ - 1)..(2 * (T₀ - 1)), f x) + (∫ x in (T₀ + 1)..(2 * (T₀ + 1)), f x) := by
  have hdisj : Set.PairwiseDisjoint (B_pts : Set ℝ) (fun t => Set.Ioo (t - δ / 2) (t + δ / 2)) := by
    intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
    have h1 := hsep t₁ ht₁ t₂ ht₂ hne
    rcases le_or_gt t₁ t₂ with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at h1; linarith [hx1.2, hx2.1]
    · rw [abs_of_pos (by linarith)] at h1; linarith [hx2.2, hx1.1]
  have hbiU_sub : (⋃ t ∈ B_pts, Set.Ioo (t - δ / 2) (t + δ / 2)) ⊆ Set.Icc (T₀ - 1) (2 * T₀ + 1) := by
    intro x hx; obtain ⟨t, ht, hxI⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨by linarith [(hB_sub t ht).1, hxI.1], by linarith [(hB_sub t ht).2, hxI.2]⟩
  have hcov2 : Set.Icc (T₀ - 1) (2 * T₀ + 1) ⊆ Set.Icc (T₀ - 1) (2 * (T₀ - 1)) ∪ Set.Icc (T₀ + 1) (2 * (T₀ + 1)) := by
    intro x hx; by_cases h : x ≤ 2 * (T₀ - 1)
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨by linarith, by linarith [hx.2]⟩
  have hio : ∀ t : ℝ, ∫ x in (t - δ / 2)..(t + δ / 2), f x = ∫ x in Set.Ioo (t - δ / 2) (t + δ / 2), f x := fun t => by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp_rw [hio]
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← integral_biUnion_finset B_pts (fun _ _ => measurableSet_Ioo) hdisj
      (fun t _ => hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)]
  set A₁ := Set.Icc (T₀ - 1) (2 * (T₀ - 1))
  set A₂ := Set.Icc (T₀ + 1) (2 * (T₀ + 1))
  have h1_int : IntegrableOn f A₁ := hf_cont.continuousOn.integrableOn_Icc
  have h2_int : IntegrableOn f A₂ := hf_cont.continuousOn.integrableOn_Icc
  calc ∫ x in ⋃ t ∈ B_pts, Set.Ioo (t - δ / 2) (t + δ / 2), f x
      ≤ ∫ x in A₁ ∪ A₂, f x :=
        setIntegral_mono_set (h1_int.union h2_int) (ae_of_all _ hf_nn) (Filter.Eventually.of_forall (hbiU_sub.trans hcov2))
    _ = (∫ x in A₁, f x) + (∫ x in A₂ \ A₁, f x) := by
        rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right
          (measurableSet_Icc.diff measurableSet_Icc) h1_int (h2_int.mono_set Set.sdiff_subset)]
    _ ≤ (∫ x in A₁, f x) + (∫ x in A₂, f x) :=
        add_le_add le_rfl (setIntegral_mono_set h2_int (ae_of_all _ hf_nn) (Filter.Eventually.of_forall Set.sdiff_subset))

private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have h2 : (Real.exp 1) ^ 2 < 2.8 ^ 2 := by nlinarith [Real.exp_pos 1]
  rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith

set_option maxHeartbeats 800000 in
/-- **Single-`(k, m)` Case-1 Sobolev + Weighted MV-to-Gaussian Transfer (`case1_single_km_mv_transfer`):** -/
theorem case1_single_km_mv_transfer {T₀ y₀ B_box B_max R_f : ℝ}
    (hT : 10 ≤ T₀) (hBbox : 0 < B_box) (hRf : 0 < R_f)
    {k m R_low q : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ midK T₀) (hRlow : 1 ≤ R_low) (hq : 1 ≤ q)
    (hk0 : 10 ≤ midK0 T₀) (hK : 10 ^ 7 ≤ midK T₀)
    (hK_ek0 : (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000)
    {B_pts : Finset ℝ}
    (hB_sub : ∀ t ∈ B_pts, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t₁ ∈ B_pts, ∀ t₂ ∈ B_pts, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    let B_nat : ℕ := ⌊Real.exp (Real.exp (midK1 T₀ : ℝ))⌋₊
    let S_low : Finset ℕ := lowPrimes T₀
    let S : Fin k → Finset ℕ := fun r => shellP T₀ ⟨r.1, lt_of_lt_of_le r.2 hkK⟩
    let P_all : Finset ℕ := S_low ∪ Finset.univ.biUnion S
    let δ_k : ℝ := Real.exp (-((midK0 T₀ + k : ℕ) : ℝ))
    let σ : ℝ := shellSigma T₀
    let V_low : ℝ := shellVar S_low (fun _ => -1)
    let M_low : ℝ := ∑ p ∈ S_low, (1 : ℝ) / Real.sqrt (p : ℝ)
    let M_Z : ℝ := ∑ r : Fin k, ∑ p ∈ S r, |shellWeight T₀ p| / Real.sqrt (p : ℝ)
    let M_der : ℝ := ∑ p ∈ P_all, (2 * δ_k * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)
    let L1_hi : ℝ := (2 * B_box) ^ k * (Real.exp (2 * B_max) * ((k + 1 : ℕ) : ℝ) ^ 2)
    let E_mv_u : ℝ := (2 * (B_nat : ℝ) ^ (2 * R_low + 2 + 2 * q) / (T₀ - 1)) *
        (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (3 + M_der ^ 2) *
        (((2 * q + 1 : ℕ) : ℝ) * (max 1 (R_f * M_Z)) ^ (2 * q))
    let E_tay_u : ℝ := 2 * 250 * Real.exp (2 * V_low) * ((R_f ^ 2 * (1 / 2) / 2) ^ q / (Nat.factorial q : ℝ))
    let E_bess_u : ℝ := R_f ^ 4 * (32 * (k : ℝ) * Real.exp (-Real.exp (midK0 T₀ : ℝ)))
    let E_hf_u : ℝ := (2 * 250 * Real.exp (2 * V_low) + E_mv_u) *
        Real.exp (-(σ ^ 2 * R_f ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ k
    let E_single : ℝ := (L1_hi / (2 * Real.pi) ^ k) *
        ((Real.sqrt (2 * Real.pi) / σ) ^ k * (E_mv_u + E_tay_u + 250 * Real.exp (2 * V_low) * E_bess_u) +
          (E_hf_u + 250 * Real.exp (2 * V_low) * 2 * Real.exp (-(σ ^ 2 * R_f ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ k))
    Real.exp (-2 * (midK0 T₀ : ℝ)) * (1 / T₀) * ∑ t ∈ B_pts,
        (realTruncExp R_low (lowPrimePoly T₀ t) *
          rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2 ≤
      (10 ^ 7 * Real.exp 104) * Real.exp (k : ℝ) *
        (∫ z : Fin (midK T₀) → ℝ, lastExitHat (midK T₀) k m y₀ z ∂(stdWalkMeasure (midK T₀))) +
      (4000 * Real.exp 80) * Real.exp ((k : ℝ) - (midK0 T₀ : ℝ)) *
        (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single := by
  intro B_nat S_low S P_all δ_k σ V_low M_low M_Z M_der L1_hi E_mv_u E_tay_u E_bess_u E_hf_u E_single
  have hsh := shellP_properties hk0 hK hK_ek0
  have hT₀_pos : 0 < T₀ := by linarith
  have hK_pos : (0 : ℝ) < (midK T₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < σ := by unfold σ shellSigma; positivity
  have hσ2 : σ ^ 2 = 100 / (midK T₀ : ℝ) := by
    unfold σ shellSigma; rw [div_pow, Real.sq_sqrt hK_pos.le]; norm_num
  have hkσ : (k : ℝ) * σ ^ 2 ≤ 100 := by
    rw [hσ2, ← mul_div_assoc, div_le_iff₀ hK_pos]
    have hkK_r : (k : ℝ) ≤ (midK T₀ : ℝ) := by exact_mod_cast hkK
    linarith
  have hδ_pos : 0 < δ_k := Real.exp_pos _
  have hδ_le1 : δ_k ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hk0_le_k1 : midK0 T₀ ≤ midK1 T₀ := by unfold midK at hK; omega
  have hBnat_ge1 : 1 ≤ B_nat := Nat.le_floor (by
    have h1 : (1 : ℝ) ≤ Real.exp (midK1 T₀ : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
    exact_mod_cast (by linarith only [h1, Real.add_one_le_exp (Real.exp (midK1 T₀ : ℝ))] : (1 : ℝ) ≤ Real.exp (Real.exp (midK1 T₀ : ℝ))))
  have hdisj_S : Pairwise (fun r₁ r₂ : Fin k => Disjoint (S r₁) (S r₂)) := fun r₁ r₂ hne =>
    hsh.1 (show (⟨r₁.1, lt_of_lt_of_le r₁.2 hkK⟩ : Fin (midK T₀)) ≠ ⟨r₂.1, lt_of_lt_of_le r₂.2 hkK⟩ from
      fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
  have hdisj_low : ∀ r : Fin k, Disjoint S_low (S r) := fun r => hsh.2.1 ⟨r.1, lt_of_lt_of_le r.2 hkK⟩
  have hP_all : ∀ p ∈ P_all, Nat.Prime p ∧ p ≤ B_nat := fun p hp => by
    rcases Finset.mem_union.mp hp with hlo | hbi
    · refine ⟨primeSet_prime _ p hlo, ?_⟩
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hlo).1).2
      exact h1.trans (Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast hk0_le_k1))))
    · obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hbi
      exact ⟨(hsh.2.2.1 ⟨r.1, lt_of_lt_of_le r.2 hkK⟩ p hpr).1, (hsh.2.2.1 ⟨r.1, lt_of_lt_of_le r.2 hkK⟩ p hpr).2.1⟩
  have hwt_le2 : ∀ (r : Fin k) (p : ℕ), p ∈ S r → |shellWeight T₀ p| ≤ 2 := fun r p hpr => by
    have h1 := (hsh.2.2.1 ⟨r.1, lt_of_lt_of_le r.2 hkK⟩ p hpr).2.2
    have h400 : 400 / (midK T₀ : ℝ) ≤ 1 := by
      have hK7 : (10 ^ 7 : ℝ) ≤ (midK T₀ : ℝ) := by exact_mod_cast hK
      rw [div_le_one hK_pos]; linarith only [hK7]
    have h2 := abs_le.mp (h1.trans h400)
    rw [abs_le]; constructor <;> linarith only [h2.1, h2.2]
  -- Exact variance `v r = 1/2 - σ² > 0`
  have hv_pos : (0 : ℝ) < 1 / 2 - σ ^ 2 := by
    rw [hσ2]; have hK7 : (10 ^ 7 : ℝ) ≤ (midK T₀ : ℝ) := by exact_mod_cast hK
    have h1 : 100 / (midK T₀ : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hK_pos (by norm_num)]; linarith only [hK7]
    linarith only [h1]
  let v : Fin k → ℝ≥0 := fun _ => ⟨1 / 2 - σ ^ 2, hv_pos.le⟩
  have hv_eq : ∀ r : Fin k, (v r : ℝ) = shellVar (S r) (shellWeight T₀) := fun r =>
    ((hsh.2.2.2 ⟨r.1, lt_of_lt_of_le r.2 hkK⟩).1).symm
  have hv_ne0 : ∀ r : Fin k, v r ≠ 0 := fun _ => NNReal.coe_ne_zero.mp hv_pos.ne'
  have hv_sum : ∀ r : Fin k, (v r : ℝ) + σ ^ 2 = 1 / 2 := fun _ => by change (1 / 2 - σ ^ 2) + σ ^ 2 = 1 / 2; ring
  have hv_le_half : ∀ r : Fin k, (v r : ℝ) ≤ 1 / 2 := fun _ => by change 1 / 2 - σ ^ 2 ≤ 1 / 2; linarith only [sq_nonneg σ]
  -- `g := lastExitHatBox k k m y₀ B_box B_max` integrability, L1 bound, and Gaussian expectation bound
  set g : (Fin k → ℝ) → ℝ := lastExitHatBox k k m y₀ B_box B_max
  obtain ⟨hg_int, hg_L1⟩ := lastExitHatBox_integrable_and_L1_le (k := k) (m := m) (y₀ := y₀) (B_max := B_max) hBbox
  have hg_nn : ∀ u, 0 ≤ g u := lastExitHatBox_nonneg k k m y₀ B_box B_max
  have hsmooth_cont : Continuous (gaussianSmoothed σ g) := (gaussianSmoothed_bound_and_measurable hσ_pos hg_nn hg_int).2
  have hsmooth_nn : ∀ u, 0 ≤ gaussianSmoothed σ g u := fun u => integral_nonneg fun _ => hg_nn _
  set I_G : ℝ := ∫ z : Fin (midK T₀) → ℝ, lastExitHat (midK T₀) k m y₀ z ∂(stdWalkMeasure (midK T₀))
  have hIG_nn : 0 ≤ I_G := integral_nonneg (lastExitHat_nonneg _ _ _ _)
  have hgauss_le_IG : ∫ z : Fin k → ℝ, gaussianSmoothed σ g z ∂(prodGaussMeasure v) ≤ I_G := by
    rw [integral_gaussianSmoothed_eq_stdWalkMeasure hσ_pos hv_ne0 hv_sum hg_int]
    exact lastExitHatBox_stdWalk_le hkK y₀ B_box B_max
  -- `2 V_low ≤ midK0 T₀ + 24` by Mertens
  have h2Vlow_le : 2 * V_low ≤ (midK0 T₀ : ℝ) + 24 := by
    have hV_eq : 2 * V_low = ∑ p ∈ S_low, (1 : ℝ) / (p : ℝ) := by
      unfold V_low shellVar; simp only [neg_one_sq]; ring
    rw [hV_eq]; unfold S_low lowPrimes
    have he4 : Real.exp 4 ≤ Real.exp (Real.exp (midK0 T₀ : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hk0_r : (10 : ℝ) ≤ (midK0 T₀ : ℝ) := by exact_mod_cast hk0
      linarith [Real.add_one_le_exp (midK0 T₀ : ℝ)]
    have hm := sum_inv_prime_le_log_log_add he4
    rwa [Real.log_exp, Real.log_exp] at hm
  -- Define `b_low` and `b_r` on `P_all` and bound their derivative variances!
  let b_low : ℕ → ℝ := fun p => if p ∈ S_low then δ_k * (-1) * Real.log (p : ℝ) else 0
  let b_r : Fin k → ℕ → ℝ := fun r p => if p ∈ S r then δ_k * shellWeight T₀ p * Real.log (p : ℝ) else 0
  have hV_blow : ∑ p ∈ P_all, (b_low p) ^ 2 / (p : ℝ) ≤ 7 := by
    have hsub : ∑ p ∈ P_all, (b_low p) ^ 2 / (p : ℝ) = ∑ p ∈ S_low, (δ_k * (-1) * Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
      rw [← Finset.sum_subset Finset.subset_union_left fun p _ hp => by simp [b_low, hp]]
      exact Finset.sum_congr rfl fun p hp => by simp [b_low, hp]
    rw [hsub]
    have hfac : ∑ p ∈ S_low, (δ_k * (-1) * Real.log (p : ℝ)) ^ 2 / (p : ℝ) =
        δ_k ^ 2 * ∑ p ∈ S_low, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    rw [hfac]
    have hδ2 : δ_k ^ 2 ≤ Real.exp (-2 * (midK0 T₀ : ℝ)) := by
      dsimp only [δ_k]; rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
    exact (mul_le_mul_of_nonneg_right hδ2 (Finset.sum_nonneg fun _ _ => by positivity)).trans
      (gallagher_short_interval_sobolev_bound.2 (midK0 T₀) (by omega))
  have hV_br : ∀ r : Fin k, ∑ p ∈ P_all, (b_r r p) ^ 2 / (p : ℝ) ≤ 28 * Real.exp 2 * Real.exp (2 * ((r.1 : ℝ) - (k : ℝ))) := fun r => by
    have hSr_sub : S r ⊆ P_all := fun p hp => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hp⟩)
    have hsub : ∑ p ∈ P_all, (b_r r p) ^ 2 / (p : ℝ) = ∑ p ∈ S r, (δ_k * shellWeight T₀ p * Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
      rw [← Finset.sum_subset hSr_sub fun p _ hp => by simp [b_r, hp]]
      exact Finset.sum_congr rfl fun p hp => by simp [b_r, hp]
    rw [hsub]
    have hsub_ps : S r ⊆ primeSet (Real.exp (Real.exp (((midK0 T₀ + r.1 + 1 : ℕ) : ℝ)))) := fun p hp => by
      have hpr := primeIoc_prime _ _ p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩, hpr⟩
    have h1 : ∑ p ∈ S r, (δ_k * shellWeight T₀ p * Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤
        4 * δ_k ^ 2 * ∑ p ∈ primeSet (Real.exp (Real.exp (((midK0 T₀ + r.1 + 1 : ℕ) : ℝ)))), (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
      calc ∑ p ∈ S r, (δ_k * shellWeight T₀ p * Real.log (p : ℝ)) ^ 2 / (p : ℝ)
          ≤ ∑ p ∈ S r, (4 * δ_k ^ 2) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := Finset.sum_le_sum fun p hp => by
            have hw2 : (shellWeight T₀ p) ^ 2 ≤ 4 := by
              have h := pow_le_pow_left₀ (abs_nonneg _) (hwt_le2 r p hp) 2; rw [sq_abs] at h; linarith
            rw [show (δ_k * shellWeight T₀ p * Real.log (p : ℝ)) ^ 2 / (p : ℝ) =
              ((shellWeight T₀ p) ^ 2 * δ_k ^ 2) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)) (by positivity)
        _ = 4 * δ_k ^ 2 * ∑ p ∈ S r, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_ps fun _ _ _ => by positivity) (by positivity)
    have hgal := gallagher_short_interval_sobolev_bound.2 (midK0 T₀ + r.1 + 1) (by omega)
    have hexp_split : 4 * δ_k ^ 2 = (4 * Real.exp 2 * Real.exp (2 * ((r.1 : ℝ) - (k : ℝ)))) *
        Real.exp (-2 * (((midK0 T₀ + r.1 + 1 : ℕ) : ℝ))) := by
      dsimp only [δ_k]
      rw [← Real.exp_nat_mul, mul_assoc (4 : ℝ), ← Real.exp_add, mul_assoc (4 : ℝ), ← Real.exp_add]
      congr 2; push_cast; ring
    refine h1.trans ?_
    rw [hexp_split, mul_assoc]
    calc (4 * Real.exp 2 * Real.exp (2 * ((r.1 : ℝ) - (k : ℝ)))) *
            (Real.exp (-2 * (((midK0 T₀ + r.1 + 1 : ℕ) : ℝ))) *
              ∑ p ∈ primeSet (Real.exp (Real.exp (((midK0 T₀ + r.1 + 1 : ℕ) : ℝ)))), (Real.log (p : ℝ)) ^ 2 / (p : ℝ))
        ≤ (4 * Real.exp 2 * Real.exp (2 * ((r.1 : ℝ) - (k : ℝ)))) * 7 :=
          mul_le_mul_of_nonneg_left hgal (by positivity)
      _ = 28 * Real.exp 2 * Real.exp (2 * ((r.1 : ℝ) - (k : ℝ))) := by ring
  -- Unified single-window MV-transfer helper for ANY `(R', c0, b)` with `R' ≤ R_low`, `c0 ≤ 3`, `c0 + V_b ≤ 250`, `M_b ≤ M_der`!
  have hmv_call : ∀ (T' : ℝ) (R' : ℕ) (c0 : ℝ) (b : ℕ → ℝ),
      T₀ - 1 ≤ T' → T' ≤ T₀ + 1 → R' ≤ R_low → 0 ≤ c0 → c0 ≤ 3 →
      c0 + (∑ p ∈ P_all, (b p) ^ 2 / (p : ℝ)) ≤ 250 →
      (∑ p ∈ P_all, |b p| / Real.sqrt (p : ℝ)) ≤ M_der →
      (1 / T') * ∫ x in T'..(2 * T'),
          (realTruncExp R' (primeShellPoly S_low (fun _ => -1) x)) ^ 2 *
            (c0 + (primeShellSinPoly P_all b x) ^ 2) *
            gaussianSmoothed σ g (fun r => primeShellPoly (S r) (shellWeight T₀) x) ≤
        (c0 + ∑ p ∈ P_all, (b p) ^ 2 / (p : ℝ)) * Real.exp (2 * V_low) * I_G + E_single := by
    intro T' R' c0 b hT'1 hT'2 hR'le hc0_nn hc0_3 hcVb_250 hMb_le
    have hT'pos : 0 < T' := by linarith
    have htr := mv_weighted_gaussian_smoothed_transfer (K := k) (B := B_nat) (R_low := R') (q := q)
      (σ := σ) (R := R_f) (T := T') (c0 := c0) hBnat_ge1 hq hσ_pos hRf hT'pos hc0_nn
      S_low S hdisj_low hdisj_S hP_all (fun _ => -1) (shellWeight T₀) b hv_eq hv_le_half (by norm_num) hg_nn hg_int
    dsimp only at htr
    have hMlow_eq : ∑ p ∈ S_low, |(-1 : ℝ)| / Real.sqrt (p : ℝ) = M_low := by
      dsimp only [M_low]; simp only [abs_neg, abs_one]
    have hEmv_le : (2 * (B_nat : ℝ) ^ (2 * R' + 2 + 2 * q) / T') *
          (((R' + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ S_low, |(-1 : ℝ)| / Real.sqrt (p : ℝ))) ^ R') ^ 2 *
          (c0 + (∑ p ∈ P_all, |b p| / Real.sqrt (p : ℝ)) ^ 2) *
          (((2 * q + 1 : ℕ) : ℝ) * (max 1 (R_f * M_Z)) ^ (2 * q)) ≤ E_mv_u := by
      rw [hMlow_eq]; dsimp only [E_mv_u]
      have hB1 : (B_nat : ℝ) ^ (2 * R' + 2 + 2 * q) ≤ (B_nat : ℝ) ^ (2 * R_low + 2 + 2 * q) :=
        pow_le_pow_right₀ (by exact_mod_cast hBnat_ge1) (by omega)
      have hdiv : 2 * (B_nat : ℝ) ^ (2 * R' + 2 + 2 * q) / T' ≤ 2 * (B_nat : ℝ) ^ (2 * R_low + 2 + 2 * q) / (T₀ - 1) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB1 (by norm_num)) hT'pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by linarith) hT'1)
      have hR1 : (((R' + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R') ^ 2 ≤ (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul (by exact_mod_cast (show R' + 1 ≤ R_low + 1 by omega))
          (pow_le_pow_right₀ (le_max_left _ _) hR'le) (by positivity) (by positivity)) 2
      have hT0m1 : 0 < T₀ - 1 := by linarith only [hT]
      have hM1 : c0 + (∑ p ∈ P_all, |b p| / Real.sqrt (p : ℝ)) ^ 2 ≤ 3 + M_der ^ 2 :=
        add_le_add hc0_3 (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMb_le 2)
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hdiv hR1 (sq_nonneg _) (by positivity)) hM1
        (by positivity) (by positivity)) (by positivity)
    have hEtay_le : 2 * (c0 + ∑ p ∈ P_all, (b p) ^ 2 / (p : ℝ)) * Real.exp (2 * V_low) *
          ((R_f ^ 2 * (1 / 2) / 2) ^ q / (Nat.factorial q : ℝ)) ≤ E_tay_u := by
      dsimp only [E_tay_u]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcVb_250 (by norm_num))
        (Real.exp_pos _).le) (by positivity)
    have hEbess_le : R_f ^ 4 * ∑ r : Fin k, ∑ p ∈ S r, (shellWeight T₀ p) ^ 4 / ((p : ℝ) ^ 2) ≤ E_bess_u := by
      dsimp only [E_bess_u]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ r : Fin k, ∑ p ∈ S r, (shellWeight T₀ p) ^ 4 / ((p : ℝ) ^ 2)
          ≤ ∑ _r : Fin k, 32 * Real.exp (-Real.exp (midK0 T₀ : ℝ)) := Finset.sum_le_sum fun r _ => by
            refine (hsh.2.2.2 ⟨r.1, lt_of_lt_of_le r.2 hkK⟩).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            exact Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr (by push_cast; linarith)))
        _ = 32 * (k : ℝ) * Real.exp (-Real.exp (midK0 T₀ : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hEhf_le : (2 * (c0 + ∑ p ∈ P_all, (b p) ^ 2 / (p : ℝ)) * Real.exp (2 * V_low) +
          (2 * (B_nat : ℝ) ^ (2 * R' + 2 + 2 * q) / T') *
            (((R' + 1 : ℕ) : ℝ) * (max 1 (∑ p ∈ S_low, |(-1 : ℝ)| / Real.sqrt (p : ℝ))) ^ R') ^ 2 *
            (c0 + (∑ p ∈ P_all, |b p| / Real.sqrt (p : ℝ)) ^ 2) *
            (((2 * q + 1 : ℕ) : ℝ) * (max 1 (R_f * M_Z)) ^ (2 * q))) *
          Real.exp (-(σ ^ 2 * R_f ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ k ≤ E_hf_u := by
      dsimp only [E_hf_u]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcVb_250 (by norm_num)) (Real.exp_pos _).le) hEmv_le)
        (Real.exp_pos _).le) (by positivity)
    have hVb_nn : 0 ≤ ∑ p ∈ P_all, (b p) ^ 2 / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    refine htr.trans (add_le_add (mul_le_mul_of_nonneg_left hgauss_le_IG (by positivity)) ?_)
    dsimp only [E_single]
    refine mul_le_mul (div_le_div_of_nonneg_right hg_L1 (by positivity)) (add_le_add ?_ ?_) (by positivity) (by positivity)
    · refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add hEmv_le hEtay_le) ?_) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hcVb_250 (Real.exp_pos _).le) hEbess_le (by positivity) (by positivity)
    · exact add_le_add hEhf_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcVb_250 (Real.exp_pos _).le) (by norm_num))
        (Real.exp_pos _).le) (by positivity))
  -- Pointwise Lipschitz Sobolev + Kolmogorov smoothing + Cauchy-Schwarz over `r : Fin k`
  let A : ℝ → ℝ := fun x => realTruncExp R_low (primeShellPoly S_low (fun _ => -1) x)
  let A' : ℝ → ℝ := fun x => realTruncExp (R_low - 1) (primeShellPoly S_low (fun _ => -1) x) *
    (-primeShellSinPoly S_low (fun p => (-1 : ℝ) * Real.log (p : ℝ)) x)
  let Z : ℝ → Fin k → ℝ := fun x r => primeShellPoly (S r) (shellWeight T₀) x
  let Z' : ℝ → Fin k → ℝ := fun x r => -primeShellSinPoly (S r) (fun p => shellWeight T₀ p * Real.log (p : ℝ)) x
  have hP_cont : ∀ (P : Finset ℕ) (f : ℕ → ℝ), Continuous (primeShellPoly P f) := fun P f =>
    continuous_sum_finset P _ fun p _ => continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hS_cont : ∀ (P : Finset ℕ) (f : ℕ → ℝ), Continuous (primeShellSinPoly P f) := fun P f =>
    continuous_sum_finset P _ fun p _ => continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))
  have hre_cont : ∀ m' : ℕ, Continuous (fun x => realTruncExp m' (primeShellPoly S_low (fun _ => -1) x)) := fun m' =>
    continuous_sum_finset _ _ fun n _ => ((hP_cont S_low _).pow n).div_const _
  have hA_deriv : ∀ x, HasDerivAt A (A' x) x := fun x => by
    have hR1 : R_low - 1 + 1 = R_low := by omega
    have hd := hasDerivAt_realTruncExp (R_low - 1) (primeShellPoly S_low (fun _ => -1) x)
    rw [hR1] at hd; exact hd.comp x (hasDerivAt_primeShellPoly S_low (fun _ => -1) x)
  have hA'_cont : Continuous A' := (hre_cont (R_low - 1)).mul (hS_cont S_low _).neg
  have hZ_deriv : ∀ (r : Fin k) (x : ℝ), HasDerivAt (fun s => Z s r) (Z' x r) x := fun r x =>
    hasDerivAt_primeShellPoly (S r) (shellWeight T₀) x
  have hZ'_cont : ∀ r : Fin k, Continuous (fun x => Z' x r) := fun r => (hS_cont (S r) _).neg
  have hZ_cont : Continuous Z := continuous_pi fun r => hP_cont (S r) (shellWeight T₀)
  -- Express `H_tot x` as the sum of `(2 + k)` weighted `gaussianSmoothed` terms!
  let T1 : ℝ → ℝ := fun x => (realTruncExp R_low (primeShellPoly S_low (fun _ => -1) x)) ^ 2 *
    (3 + (primeShellSinPoly P_all (fun _ => 0) x) ^ 2) * gaussianSmoothed σ g (Z x)
  let T2 : ℝ → ℝ := fun x => (realTruncExp (R_low - 1) (primeShellPoly S_low (fun _ => -1) x)) ^ 2 *
    (0 + (primeShellSinPoly P_all b_low x) ^ 2) * gaussianSmoothed σ g (Z x)
  let T3 : Fin k → ℝ → ℝ := fun r x => (realTruncExp R_low (primeShellPoly S_low (fun _ => -1) x)) ^ 2 *
    (0 + (primeShellSinPoly P_all (b_r r) x) ^ 2) * gaussianSmoothed σ g (Z x)
  let H_tot : ℝ → ℝ := fun x => T1 x + 2 * T2 x + 400 * ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ)) * T3 r x
  have hT1_cont : Continuous T1 := (((hre_cont R_low).pow 2).mul (continuous_const.add ((hS_cont P_all _).pow 2))).mul (hsmooth_cont.comp hZ_cont)
  have hT2_cont : Continuous T2 := (((hre_cont (R_low - 1)).pow 2).mul (continuous_const.add ((hS_cont P_all _).pow 2))).mul (hsmooth_cont.comp hZ_cont)
  have hT3_cont : ∀ r : Fin k, Continuous (T3 r) := fun r =>
    (((hre_cont R_low).pow 2).mul (continuous_const.add ((hS_cont P_all _).pow 2))).mul (hsmooth_cont.comp hZ_cont)
  have hH_cont : Continuous H_tot :=
    (hT1_cont.add (continuous_const.mul hT2_cont)).add
      (continuous_const.mul (continuous_sum_finset Finset.univ (fun r x => Real.exp ((k : ℝ) - (r.1 : ℝ)) * T3 r x)
        fun r _ => continuous_const.mul (hT3_cont r)))
  have hH_nn : ∀ x, 0 ≤ H_tot x := fun x =>
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hsmooth_nn _))
      (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hsmooth_nn _))))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hsmooth_nn _))))
  have hsob_pt : ∀ t : ℝ,
      (realTruncExp R_low (lowPrimePoly T₀ t) *
        rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2 ≤
      (2 * Real.exp 80 / δ_k) * ∫ x in (t - δ_k / 2)..(t + δ_k / 2), H_tot x := fun t => by
    have hZeq : truncVec k (fun r => midWalkStep T₀ r t) = Z t := by
      ext r; unfold truncVec midWalkStep Z S; simp [lt_of_lt_of_le r.2 hkK]
    rw [hZeq]
    have hsob := rampedLastExitBox_lipschitz_sobolev (m := m) (y₀ := y₀) (B_box := B_box) (B_max := B_max)
      hk1 hδ_pos (u := t - δ_k / 2) (t := t) ⟨by linarith, by linarith⟩ hA_deriv hA'_cont hZ_deriv hZ'_cont
    dsimp only at hsob; rw [show t - δ_k / 2 + δ_k = t + δ_k / 2 by ring] at hsob
    have hpt_x : ∀ x : ℝ,
        (3 * (A x) ^ 2 + 2 * (δ_k * A' x) ^ 2 + 200 * (A x) ^ 2 * (δ_k * ∑ r : Fin k, |Z' x r|) ^ 2) *
          (rampedLastExitBox k m y₀ B_box B_max 1 (Z x)) ^ 2 ≤
        (2 * Real.exp 80) * H_tot x := fun x => by
      have hkolm := rampedLastExitBox_sq_le_gaussianSmoothed (m := m) (y₀ := y₀) (B_box := B_box) (B_max := B_max)
        hk1 hkσ hBbox (Z x)
      have hsin0 : primeShellSinPoly P_all (fun _ => 0) x = 0 := by unfold primeShellSinPoly; simp
      have hblow_eq : δ_k * A' x = -(realTruncExp (R_low - 1) (primeShellPoly S_low (fun _ => -1) x) *
          primeShellSinPoly P_all b_low x) := by
        dsimp only [A']; rw [show primeShellSinPoly P_all b_low x = δ_k * primeShellSinPoly S_low (fun p => (-1 : ℝ) * Real.log (p : ℝ)) x by
          unfold primeShellSinPoly; rw [← Finset.sum_subset Finset.subset_union_left fun p _ hp => by simp [b_low, hp],
            Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp => by simp [b_low, hp]; ring]; ring
      have hbr_eq : ∀ r : Fin k, δ_k * |Z' x r| = |primeShellSinPoly P_all (b_r r) x| := fun r => by
        have hSr_sub : S r ⊆ P_all := fun p hp => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hp⟩)
        dsimp only [Z']; rw [abs_neg, ← abs_of_pos hδ_pos, ← abs_mul]
        congr 1; unfold primeShellSinPoly
        rw [← Finset.sum_subset hSr_sub fun p _ hp => by simp [b_r, hp], Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by simp [b_r, hp]; ring
      have hcs_Z : (δ_k * ∑ r : Fin k, |Z' x r|) ^ 2 ≤
          2 * ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ)) * (primeShellSinPoly P_all (b_r r) x) ^ 2 := by
        rw [Finset.mul_sum]; simp_rw [hbr_eq]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
          (fun r => Real.exp (((r.1 : ℝ) - (k : ℝ)) / 2))
          (fun r => Real.exp (((k : ℝ) - (r.1 : ℝ)) / 2) * |primeShellSinPoly P_all (b_r r) x|)
        have hlhs : ∑ r : Fin k, Real.exp (((r.1 : ℝ) - (k : ℝ)) / 2) *
              (Real.exp (((k : ℝ) - (r.1 : ℝ)) / 2) * |primeShellSinPoly P_all (b_r r) x|) =
            ∑ r : Fin k, |primeShellSinPoly P_all (b_r r) x| := Finset.sum_congr rfl fun r _ => by
          rw [← mul_assoc, ← Real.exp_add, show ((r.1 : ℝ) - (k : ℝ)) / 2 + ((k : ℝ) - (r.1 : ℝ)) / 2 = 0 by ring, Real.exp_zero, one_mul]
        rw [hlhs] at hcs
        have h1 : ∑ r : Fin k, (Real.exp (((r.1 : ℝ) - (k : ℝ)) / 2)) ^ 2 ≤ 2 := by
          have heq : ∑ r : Fin k, (Real.exp (((r.1 : ℝ) - (k : ℝ)) / 2)) ^ 2 = ∑ r : Fin k, Real.exp ((r.1 : ℝ) - (k : ℝ)) :=
            Finset.sum_congr rfl fun r _ => by rw [← Real.exp_nat_mul]; congr 1; ring
          rw [heq]; exact sum_exp_neg_sub_le_two k
        have h2 : ∑ r : Fin k, (Real.exp (((k : ℝ) - (r.1 : ℝ)) / 2) * |primeShellSinPoly P_all (b_r r) x|) ^ 2 =
            ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ)) * (primeShellSinPoly P_all (b_r r) x) ^ 2 :=
          Finset.sum_congr rfl fun r _ => by rw [mul_pow, ← Real.exp_nat_mul, sq_abs]; congr 2; ring
        rw [h2] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => by positivity))
      have hfac_le : (3 * (A x) ^ 2 + 2 * (δ_k * A' x) ^ 2 + 200 * (A x) ^ 2 * (δ_k * ∑ r : Fin k, |Z' x r|) ^ 2) *
            gaussianSmoothed σ g (Z x) ≤ H_tot x := by
        dsimp only [H_tot, T1, T2, T3]; rw [hsin0, hblow_eq, neg_sq, mul_pow]
        simp only [zero_pow two_ne_zero, add_zero, zero_add]
        have h3 : (200 * (A x) ^ 2 * (δ_k * ∑ r : Fin k, |Z' x r|) ^ 2) * gaussianSmoothed σ g (Z x) ≤
            400 * ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ)) *
              ((A x) ^ 2 * (primeShellSinPoly P_all (b_r r) x) ^ 2 * gaussianSmoothed σ g (Z x)) := by
          calc (200 * (A x) ^ 2 * (δ_k * ∑ r : Fin k, |Z' x r|) ^ 2) * gaussianSmoothed σ g (Z x)
              ≤ (200 * (A x) ^ 2 * (2 * ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ)) * (primeShellSinPoly P_all (b_r r) x) ^ 2)) *
                  gaussianSmoothed σ g (Z x) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs_Z (by positivity)) (hsmooth_nn _)
            _ = _ := by rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        linarith [show (3 * (A x) ^ 2 + 2 * ((realTruncExp (R_low - 1) (primeShellPoly S_low (fun _ => -1) x)) ^ 2 *
          (primeShellSinPoly P_all b_low x) ^ 2)) * gaussianSmoothed σ g (Z x) =
          (A x) ^ 2 * 3 * gaussianSmoothed σ g (Z x) + 2 * ((realTruncExp (R_low - 1) (primeShellPoly S_low (fun _ => -1) x)) ^ 2 *
            (primeShellSinPoly P_all b_low x) ^ 2 * gaussianSmoothed σ g (Z x)) by ring]
      calc (3 * (A x) ^ 2 + 2 * (δ_k * A' x) ^ 2 + 200 * (A x) ^ 2 * (δ_k * ∑ r : Fin k, |Z' x r|) ^ 2) *
            (rampedLastExitBox k m y₀ B_box B_max 1 (Z x)) ^ 2
          ≤ (3 * (A x) ^ 2 + 2 * (δ_k * A' x) ^ 2 + 200 * (A x) ^ 2 * (δ_k * ∑ r : Fin k, |Z' x r|) ^ 2) *
              (2 * Real.exp 80 * gaussianSmoothed σ g (Z x)) :=
            mul_le_mul_of_nonneg_left hkolm (by positivity)
        _ = (2 * Real.exp 80) * ((3 * (A x) ^ 2 + 2 * (δ_k * A' x) ^ 2 + 200 * (A x) ^ 2 * (δ_k * ∑ r : Fin k, |Z' x r|) ^ 2) *
              gaussianSmoothed σ g (Z x)) := by ring
        _ ≤ (2 * Real.exp 80) * H_tot x := mul_le_mul_of_nonneg_left hfac_le (by positivity)
    have hcont_lhs : Continuous (fun x => (3 * (A x) ^ 2 + 2 * (δ_k * A' x) ^ 2 +
        200 * (A x) ^ 2 * (δ_k * ∑ r : Fin k, |Z' x r|) ^ 2) * (rampedLastExitBox k m y₀ B_box B_max 1 (Z x)) ^ 2) := by
      have hg1_cont : Continuous (fun x => rampedLastExitBox k m y₀ B_box B_max 1 (Z x)) := by
        have hW_c : ∀ j : ℕ, Continuous (fun x => driftedWalk 1 (Z x) j) := fun j => by
          unfold driftedWalk walkSum
          exact (continuous_sum_finset Finset.univ (fun r x => if r.1 < j then Z x r else 0) fun r _ => by
            split_ifs; exact hP_cont (S r) (shellWeight T₀); exact continuous_const).sub continuous_const
        have hM_c : Continuous (fun x => walkMax 1 (Z x) k) :=
          continuous_sup'_finset_mwt (Finset.range (k + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
            (fun j x => driftedWalk 1 (Z x) j) fun j _ => hW_c j
        have hsup_c : Continuous (fun x => (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk1⟩, Finset.mem_univ _⟩ (fun r => |Z x r|)) :=
          continuous_sup'_finset_mwt Finset.univ ⟨⟨0, hk1⟩, Finset.mem_univ _⟩ (fun r x => |Z x r|)
            fun r _ => (hP_cont (S r) (shellWeight T₀)).abs
        have hramp_c : Continuous rampFun := continuous_const.max (continuous_const.min continuous_id)
        have hk_pos : 0 < k := by omega
        have heq_g1 : (fun x => rampedLastExitBox k m y₀ B_box B_max 1 (Z x)) = fun x =>
            rampFun (B_max - 150 + 1 - walkMax 1 (Z x) k) *
            rampFun (B_box - 150 + 1 - (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩ (fun r => |Z x r|)) *
            rampFun (walkMax 1 (Z x) k - (y₀ - 1 - 1)) *
            rampFun (driftedWalk 1 (Z x) k - walkMax 1 (Z x) k + ((m : ℝ) + 2 + 1)) *
            Real.exp (walkMax 1 (Z x) k) *
            ∑ j ∈ Finset.range (k + 1), rampFun (driftedWalk 1 (Z x) j - walkMax 1 (Z x) k + ((m : ℝ) + 2 + 1)) := by
          ext x; unfold rampedLastExitBox; dsimp only; rw [dite_eq_left hk_pos]
        rw [heq_g1]
        exact (((((hramp_c.comp (continuous_const.sub hM_c)).mul (hramp_c.comp (continuous_const.sub hsup_c))).mul
          (hramp_c.comp (hM_c.sub continuous_const))).mul
          (hramp_c.comp (((hW_c k).sub hM_c).add continuous_const))).mul (Real.continuous_exp.comp hM_c)).mul
          (continuous_sum_finset (Finset.range (k + 1))
            (fun j x => rampFun (driftedWalk 1 (Z x) j - walkMax 1 (Z x) k + ((m : ℝ) + 2 + 1)))
            fun j _ => hramp_c.comp (((hW_c j).sub hM_c).add continuous_const))
      exact (((continuous_const.mul ((hre_cont R_low).pow 2)).add (continuous_const.mul ((continuous_const.mul hA'_cont).pow 2))).add
        ((continuous_const.mul ((hre_cont R_low).pow 2)).mul ((continuous_const.mul (continuous_sum_finset _ _ fun r _ => (hZ'_cont r).abs)).pow 2))).mul
        (hg1_cont.pow 2)
    refine hsob.trans ?_
    have hint_le := intervalIntegral.integral_mono_on (a := t - δ_k / 2) (b := t + δ_k / 2) (by linarith only [hδ_pos])
      (hcont_lhs.intervalIntegrable (μ := volume) _ _)
      ((continuous_const.mul hH_cont).intervalIntegrable (μ := volume) _ _) (fun x _ => hpt_x x)
    dsimp only [Pi.mul_apply] at hint_le
    rw [intervalIntegral.integral_const_mul] at hint_le
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
  have hT0m1 : 0 < T₀ - 1 := by linarith only [hT]
  have hE_nn : 0 ≤ E_single := by dsimp only [E_single, L1_hi, E_mv_u, E_tay_u, E_bess_u, E_hf_u]; positivity
  -- Bound `(1 / T') * ∫_{T'}^{2 T'} H_tot x dx` via `hmv_call` on `(T1, T2, T3 r)`
  have hwin_H : ∀ T' : ℝ, T₀ - 1 ≤ T' → T' ≤ T₀ + 1 →
      (1 / T') * ∫ x in T'..(2 * T'), H_tot x ≤
        200000 * Real.exp (2 * V_low) * I_G + 400 * (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single := fun T' hT'1 hT'2 => by
    have hsplit_int : ∫ x in T'..(2 * T'), H_tot x =
        (∫ x in T'..(2 * T'), T1 x) + 2 * (∫ x in T'..(2 * T'), T2 x) +
        400 * ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ)) * (∫ x in T'..(2 * T'), T3 r x) := by
      dsimp only [H_tot]
      have hs_int : IntervalIntegrable (fun x => ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ)) * T3 r x) volume T' (2 * T') :=
        (continuous_sum_finset Finset.univ (fun r x => Real.exp ((k : ℝ) - (r.1 : ℝ)) * T3 r x)
          fun r _ => continuous_const.mul (hT3_cont r)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (f := fun x => T1 x + 2 * T2 x)
          (g := fun x => 400 * ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ)) * T3 r x)
          ((hT1_cont.add (continuous_const.mul hT2_cont)).intervalIntegrable _ _) (hs_int.const_mul 400),
        intervalIntegral.integral_add (f := T1) (g := fun x => 2 * T2 x)
          (hT1_cont.intervalIntegrable _ _) ((hT2_cont.intervalIntegrable _ _).const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral_sum_finset_mwt Finset.univ (fun r x => Real.exp ((k : ℝ) - (r.1 : ℝ)) * T3 r x)
          fun r _ => continuous_const.mul (hT3_cont r)]
      congr 2; exact Finset.sum_congr rfl fun r _ => intervalIntegral.integral_const_mul _ _
    have h1 := hmv_call T' R_low 3 (fun _ => 0) hT'1 hT'2 le_rfl (by norm_num) le_rfl (by simp; norm_num)
      (by simp only [abs_zero, zero_div, Finset.sum_const_zero]; exact Finset.sum_nonneg fun p hp =>
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ_pos.le) (Real.log_nonneg (by exact_mod_cast (hP_all p hp).1.one_le))) (Real.sqrt_nonneg _))
    simp only [zero_pow two_ne_zero, zero_div, Finset.sum_const_zero, add_zero] at h1
    have hMb_low : ∑ p ∈ P_all, |b_low p| / Real.sqrt (p : ℝ) ≤ M_der := Finset.sum_le_sum fun p hp => by
      have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (hP_all p hp).1.one_le)
      dsimp only [b_low]; split_ifs
      · rw [abs_mul, abs_mul, abs_neg, abs_one, mul_one, abs_of_pos hδ_pos, abs_of_nonneg hlp_nn]
        exact div_le_div_of_nonneg_right (by nlinarith only [hδ_pos, hlp_nn]) (Real.sqrt_nonneg _)
      · rw [abs_zero, zero_div]; exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ_pos.le) hlp_nn) (Real.sqrt_nonneg _)
    have h2 := hmv_call T' (R_low - 1) 0 b_low hT'1 hT'2 (Nat.sub_le R_low 1) le_rfl (by norm_num) (by linarith only [hV_blow]) hMb_low
    change (1 / T') * ∫ x in T'..(2 * T'), T2 x ≤ (0 + ∑ p ∈ P_all, (b_low p) ^ 2 / (p : ℝ)) * Real.exp (2 * V_low) * I_G + E_single at h2
    rw [zero_add] at h2
    have h3 : ∀ r : Fin k, (1 / T') * ∫ x in T'..(2 * T'), T3 r x ≤
        (28 * Real.exp 2 * Real.exp (2 * ((r.1 : ℝ) - (k : ℝ)))) * Real.exp (2 * V_low) * I_G + E_single := fun r => by
      have hMb_r : ∑ p ∈ P_all, |b_r r p| / Real.sqrt (p : ℝ) ≤ M_der := Finset.sum_le_sum fun p hp => by
        have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (hP_all p hp).1.one_le)
        dsimp only [b_r]; split_ifs with hpr
        · rw [abs_mul, abs_mul, abs_of_pos hδ_pos, abs_of_nonneg hlp_nn]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith only [hwt_le2 r p hpr, hδ_pos]) hlp_nn) (Real.sqrt_nonneg _)
        · rw [abs_zero, zero_div]; exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ_pos.le) hlp_nn) (Real.sqrt_nonneg _)
      have hV250 : 0 + ∑ p ∈ P_all, (b_r r p) ^ 2 / (p : ℝ) ≤ 250 := by
        have hle1 : Real.exp (2 * ((r.1 : ℝ) - (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have hrk : (r.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast r.2.le
          linarith only [hrk])
        have h1' := hV_br r; have he2 := exp_two_lt_eight; nlinarith only [h1', he2, hle1, Real.exp_pos 2]
      have hr := hmv_call T' R_low 0 (b_r r) hT'1 hT'2 le_rfl le_rfl (by norm_num) hV250 hMb_r
      change (1 / T') * ∫ x in T'..(2 * T'), T3 r x ≤ (0 + ∑ p ∈ P_all, (b_r r p) ^ 2 / (p : ℝ)) * Real.exp (2 * V_low) * I_G + E_single at hr
      rw [zero_add] at hr
      exact hr.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hV_br r) (Real.exp_pos _).le) hIG_nn) le_rfl)
    have hsum3 : ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ)) * ((1 / T') * ∫ x in T'..(2 * T'), T3 r x) ≤
        (56 * Real.exp 2) * Real.exp (2 * V_low) * I_G + ((k : ℝ) * Real.exp (k : ℝ)) * E_single := by
      calc ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ)) * ((1 / T') * ∫ x in T'..(2 * T'), T3 r x)
          ≤ ∑ r : Fin k, (28 * Real.exp 2 * Real.exp ((r.1 : ℝ) - (k : ℝ)) * Real.exp (2 * V_low) * I_G +
              Real.exp ((k : ℝ) - (r.1 : ℝ)) * E_single) := Finset.sum_le_sum fun r _ => by
            have h := mul_le_mul_of_nonneg_left (h3 r) (Real.exp_pos ((k : ℝ) - (r.1 : ℝ))).le
            rw [mul_add] at h
            refine h.trans_eq (congrArg (· + _) ?_)
            have hexp : Real.exp ((k : ℝ) - (r.1 : ℝ)) * Real.exp (2 * ((r.1 : ℝ) - (k : ℝ))) = Real.exp ((r.1 : ℝ) - (k : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination (28 * Real.exp 2 * Real.exp (2 * V_low) * I_G) * hexp
        _ = (28 * Real.exp 2 * (∑ r : Fin k, Real.exp ((r.1 : ℝ) - (k : ℝ)))) * Real.exp (2 * V_low) * I_G +
            (∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ))) * E_single := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ (56 * Real.exp 2) * Real.exp (2 * V_low) * I_G + ((k : ℝ) * Real.exp (k : ℝ)) * E_single := by
            refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by linarith [mul_le_mul_of_nonneg_left (sum_exp_neg_sub_le_two k) (by positivity : (0 : ℝ) ≤ 28 * Real.exp 2)])
              (Real.exp_pos _).le) hIG_nn) (mul_le_mul_of_nonneg_right ?_ (by positivity))
            calc ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ))
                ≤ ∑ _r : Fin k, Real.exp (k : ℝ) := Finset.sum_le_sum fun r _ => Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) r.1])
              _ = (k : ℝ) * Real.exp (k : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsplit_int, mul_add, mul_add, mul_left_comm (1 / T') 2, mul_left_comm (1 / T') 400, Finset.mul_sum]
    have hrew3 : ∑ r : Fin k, (1 / T') * (Real.exp ((k : ℝ) - (r.1 : ℝ)) * ∫ x in T'..(2 * T'), T3 r x) =
        ∑ r : Fin k, Real.exp ((k : ℝ) - (r.1 : ℝ)) * ((1 / T') * ∫ x in T'..(2 * T'), T3 r x) :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [hrew3]
    have h2' : (1 / T') * ∫ x in T'..(2 * T'), T2 x ≤ 7 * Real.exp (2 * V_low) * I_G + E_single :=
      h2.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV_blow (Real.exp_pos _).le) hIG_nn) le_rfl)
    have hmain_c : (3 + 2 * 7 + 400 * (56 * Real.exp 2)) * (Real.exp (2 * V_low) * I_G) ≤ 200000 * (Real.exp (2 * V_low) * I_G) :=
      mul_le_mul_of_nonneg_right (by linarith only [exp_two_lt_eight]) (mul_nonneg (Real.exp_pos _).le hIG_nn)
    nlinarith only [h1, h2', hsum3, hmain_c, hE_nn]
  -- Combine both `[T₀-1, 2(T₀-1)]` and `[T₀+1, 2(T₀+1)]` windows and multiply by `exp (-2 k₀)`!
  have hsum_B : (1 / T₀) * ∑ t ∈ B_pts, (realTruncExp R_low (lowPrimePoly T₀ t) *
        rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2 ≤
      (8 * Real.exp 80 / δ_k) * (200000 * Real.exp (2 * V_low) * I_G + 400 * (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single) := by
    have h1 : ∑ t ∈ B_pts, (realTruncExp R_low (lowPrimePoly T₀ t) *
          rampedLastExitBox k m y₀ B_box B_max 0 (truncVec k (fun r => midWalkStep T₀ r t))) ^ 2 ≤
        (2 * Real.exp 80 / δ_k) * ((∫ x in (T₀ - 1)..(2 * (T₀ - 1)), H_tot x) + (∫ x in (T₀ + 1)..(2 * (T₀ + 1)), H_tot x)) := by
      calc _ ≤ ∑ t ∈ B_pts, (2 * Real.exp 80 / δ_k) * ∫ x in (t - δ_k / 2)..(t + δ_k / 2), H_tot x := Finset.sum_le_sum fun t _ => hsob_pt t
        _ = (2 * Real.exp 80 / δ_k) * ∑ t ∈ B_pts, ∫ x in (t - δ_k / 2)..(t + δ_k / 2), H_tot x := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_two_windows_le hH_cont hH_nn hT hδ_pos hδ_le1 hB_sub hsep) (by positivity)
    have hwin1 : (1 / T₀) * ∫ x in (T₀ - 1)..(2 * (T₀ - 1)), H_tot x ≤
        2 * (200000 * Real.exp (2 * V_low) * I_G + 400 * (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single) := by
      have hrat : (T₀ - 1) / T₀ ≤ 2 := (div_le_iff₀ hT₀_pos).mpr (by linarith only [hT])
      rw [show (1 / T₀) * ∫ x in (T₀ - 1)..(2 * (T₀ - 1)), H_tot x = ((T₀ - 1) / T₀) * ((1 / (T₀ - 1)) * ∫ x in (T₀ - 1)..(2 * (T₀ - 1)), H_tot x) by field_simp [hT₀_pos.ne', hT0m1.ne']]
      exact mul_le_mul hrat (hwin_H (T₀ - 1) le_rfl (by linarith only [hT])) (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith only [hT]) fun x _ => hH_nn x)) (by norm_num)
    have hwin2 : (1 / T₀) * ∫ x in (T₀ + 1)..(2 * (T₀ + 1)), H_tot x ≤
        2 * (200000 * Real.exp (2 * V_low) * I_G + 400 * (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single) := by
      have hrat : (T₀ + 1) / T₀ ≤ 2 := (div_le_iff₀ hT₀_pos).mpr (by linarith only [hT])
      rw [show (1 / T₀) * ∫ x in (T₀ + 1)..(2 * (T₀ + 1)), H_tot x = ((T₀ + 1) / T₀) * ((1 / (T₀ + 1)) * ∫ x in (T₀ + 1)..(2 * (T₀ + 1)), H_tot x) by field_simp [hT₀_pos.ne', (by linarith only [hT] : T₀ + 1 ≠ 0)]]
      exact mul_le_mul hrat (hwin_H (T₀ + 1) (by linarith only [hT]) le_rfl) (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith only [hT]) fun x _ => hH_nn x)) (by norm_num)
    calc (1 / T₀) * _ ≤ (2 * Real.exp 80 / δ_k) * (((1 / T₀) * ∫ x in (T₀ - 1)..(2 * (T₀ - 1)), H_tot x) +
            ((1 / T₀) * ∫ x in (T₀ + 1)..(2 * (T₀ + 1)), H_tot x)) := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / T₀); linarith
      _ ≤ (2 * Real.exp 80 / δ_k) * (4 * (200000 * Real.exp (2 * V_low) * I_G + 400 * (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hexp_cancel : Real.exp (-2 * (midK0 T₀ : ℝ)) / δ_k = Real.exp ((k : ℝ) - (midK0 T₀ : ℝ)) := by
    dsimp only [δ_k]; rw [← Real.exp_sub]; congr 1; push_cast; ring
  have hmain_cancel : Real.exp ((k : ℝ) - (midK0 T₀ : ℝ)) * Real.exp (2 * V_low) ≤ Real.exp 24 * Real.exp (k : ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsum_B (Real.exp_pos (-2 * (midK0 T₀ : ℝ))).le
  rw [← mul_assoc] at hmul
  refine hmul.trans ?_
  have hrew : Real.exp (-2 * (midK0 T₀ : ℝ)) * ((8 * Real.exp 80 / δ_k) *
        (200000 * Real.exp (2 * V_low) * I_G + 400 * (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single)) =
      (1600000 * Real.exp 80) * (Real.exp ((k : ℝ) - (midK0 T₀ : ℝ)) * Real.exp (2 * V_low)) * I_G +
      (3200 * Real.exp 80) * Real.exp ((k : ℝ) - (midK0 T₀ : ℝ)) * (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single := by
    linear_combination (8 * Real.exp 80 * (200000 * Real.exp (2 * V_low) * I_G + 400 * (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single)) * hexp_cancel
  rw [hrew]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [Real.exp_pos 80]) (Real.exp_pos _).le) (by positivity)) (by positivity))
  calc (1600000 * Real.exp 80) * (Real.exp ((k : ℝ) - (midK0 T₀ : ℝ)) * Real.exp (2 * V_low)) * I_G
      ≤ (1600000 * Real.exp 80) * (Real.exp 24 * Real.exp (k : ℝ)) * I_G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmain_cancel (by positivity)) hIG_nn
    _ = (1600000 * Real.exp 104) * Real.exp (k : ℝ) * I_G := by
        rw [show (104 : ℝ) = 80 + 24 by norm_num, Real.exp_add]; ring
    _ ≤ (10 ^ 7 * Real.exp 104) * Real.exp (k : ℝ) * I_G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos 104).le) (Real.exp_pos _).le) hIG_nn

end
/-- Concrete non-vacuity witness exercising `case1_single_km_mv_transfer` at `k = 1, m = 0, B_pts = ∅`. -/
example {T₀ : ℝ} (hT : 10 ≤ T₀) (hk0 : 10 ≤ midK0 T₀) (hK : 10 ^ 7 ≤ midK T₀)
    (hK_ek0 : (midK T₀ : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000) :
    ∃ E : ℝ, 0 ≤ (10 ^ 7 * Real.exp 104) * Real.exp 1 *
      (∫ z : Fin (midK T₀) → ℝ, lastExitHat (midK T₀) 1 0 0 z ∂(stdWalkMeasure (midK T₀))) + E := by
  have h := case1_single_km_mv_transfer (T₀ := T₀) (y₀ := 0) (B_box := 10) (B_max := 10) (R_f := 1)
    hT (by norm_num) (by norm_num) (k := 1) (m := 0) (R_low := 1) (q := 1) le_rfl (by omega) le_rfl le_rfl
    hk0 hK hK_ek0 (B_pts := ∅) (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
  exact ⟨_, by simpa using h⟩
end BallotBessel.OmniSqrt2
