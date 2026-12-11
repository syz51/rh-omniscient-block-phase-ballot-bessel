/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import MultiscaleBulk.Obstructions.GaussianTailAndMills

set_option autoImplicit false

/-!
# Discrete Gaussian Random Walk Core (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) foundation for finite-horizon discrete-time Gaussian random walks
`S_k = ∑_{j < k} Z_j` with independent increments `Z_j ~ N(0, v_j)` (especially `v_j = 1/2`,
matching the `785` Thm. 2B / prime-polynomial BRW variance normalization `Var(X_s) = s/2`):

1. `halfGauss := gaussianReal 0 (1 / 2)` and product walk measures `walkMeasure v`,
   `stdWalkMeasure K`;
2. `walkSum`, `driftedWalk`, `walkMax`, `firstMaxAt`;
3. Exact partial-sum Gaussian law `walkSum_hasLaw_gaussianReal`, Gaussian interval-mass bound
   `gaussianReal_Ico_le`, and Mills tail bound `stdWalkSum_tail_le_mills`;
4. Exact permutation/cyclic-shift/reversal invariance `stdWalkMeasure_map_perm`, sign-flip
   invariance `stdWalkMeasure_map_sign`, and prefix/suffix independence splitting
   `stdWalkMeasure_split_mp`.
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-- Centered Gaussian step measure `N(0, 1/2)` matching `Var(X_s) = s/2` in `785` Thm. 2B. -/
noncomputable def halfGauss : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)

instance : IsProbabilityMeasure halfGauss := by
  unfold halfGauss; infer_instance

/-- Independent `K`-step Gaussian increment product measure with step variances `v : Fin K → ℝ≥0`. -/
noncomputable def walkMeasure {K : ℕ} (v : Fin K → ℝ≥0) : Measure (Fin K → ℝ) :=
  Measure.pi fun j => gaussianReal 0 (v j)

instance {K : ℕ} (v : Fin K → ℝ≥0) : IsProbabilityMeasure (walkMeasure v) := by
  unfold walkMeasure; infer_instance

/-- Uniform `K`-step Gaussian walk measure with `Z_j ~ N(0, 1/2)` i.i.d. -/
noncomputable def stdWalkMeasure (K : ℕ) : Measure (Fin K → ℝ) :=
  walkMeasure fun _ : Fin K => (1 / 2 : ℝ≥0)

instance (K : ℕ) : IsProbabilityMeasure (stdWalkMeasure K) := by
  unfold stdWalkMeasure; infer_instance

/-- Partial sum `S_k(z) = ∑_{j < k} z_j` for `z : Fin K → ℝ` and `k : ℕ`. -/
def walkSum {K : ℕ} (z : Fin K → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin K, if j.val < k then z j else 0

/-- Linearly drifted random walk `Y_k(z) = S_k(z) - μ * k`. -/
def driftedWalk {K : ℕ} (μ : ℝ) (z : Fin K → ℝ) (k : ℕ) : ℝ :=
  walkSum z k - μ * (k : ℝ)

/-- Running maximum `max_{0 ≤ j ≤ k} (S_j(z) - μ * j)`. -/
noncomputable def walkMax {K : ℕ} (μ : ℝ) (z : Fin K → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup'
    (show (Finset.range (k + 1)).Nonempty from ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩)
    (fun j => driftedWalk μ z j)

/-- Event that `kStar` is the first attainment of the maximum of `driftedWalk μ z` on `[0, K]`. -/
def firstMaxAt {K : ℕ} (μ : ℝ) (z : Fin K → ℝ) (kStar : ℕ) : Prop :=
  (∀ j < kStar, driftedWalk μ z j < driftedWalk μ z kStar) ∧
  (∀ j, kStar ≤ j → j ≤ K → driftedWalk μ z j ≤ driftedWalk μ z kStar)

lemma walkSum_zero {K : ℕ} (z : Fin K → ℝ) : walkSum z 0 = 0 := by
  simp [walkSum]

lemma walkSum_eq_sum {K : ℕ} (z : Fin K → ℝ) : walkSum z K = ∑ j : Fin K, z j := by
  unfold walkSum
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.isLt]

lemma walkSum_succ {K : ℕ} (z : Fin K → ℝ) {k : ℕ} (hk : k < K) :
    walkSum z (k + 1) = walkSum z k + z ⟨k, hk⟩ := by
  unfold walkSum
  have hsplit : ∀ j : Fin K,
      (if j.val < k + 1 then z j else 0) =
        (if j.val < k then z j else 0) + (if j = ⟨k, hk⟩ then z j else 0) := by
    intro j
    by_cases hlt : j.val < k
    · have hne : j ≠ ⟨k, hk⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hlt' : j.val < k + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : j = ⟨k, hk⟩
      · subst heq; simp
      · have hne_val : j.val ≠ k := fun h => heq (Fin.ext h)
        have hnot : ¬ j.val < k + 1 := by omega
        simp [hlt, hnot, heq]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma measurable_walkSum {K : ℕ} (k : ℕ) : Measurable (fun z : Fin K → ℝ => walkSum z k) := by
  unfold walkSum
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases h : j.val < k
  · simp [h, measurable_pi_apply]
  · simp [h]

lemma measurable_driftedWalk {K : ℕ} (μ : ℝ) (k : ℕ) :
    Measurable (fun z : Fin K → ℝ => driftedWalk μ z k) :=
  (measurable_walkSum k).sub measurable_const

lemma walkMax_ge {K : ℕ} (μ : ℝ) (z : Fin K → ℝ) {k j : ℕ} (hj : j ≤ k) :
    driftedWalk μ z j ≤ walkMax μ z k := by
  unfold walkMax
  exact Finset.le_sup' (fun i => driftedWalk μ z i) (Finset.mem_range.mpr (by omega))

lemma walkMax_nonneg {K : ℕ} (μ : ℝ) (z : Fin K → ℝ) (k : ℕ) : 0 ≤ walkMax μ z k := by
  have h0 := walkMax_ge μ z (Nat.zero_le k)
  simpa [driftedWalk, walkSum_zero] using h0

lemma walkMax_le_iff {K : ℕ} (μ : ℝ) (z : Fin K → ℝ) (k : ℕ) (a : ℝ) :
    walkMax μ z k ≤ a ↔ ∀ j ≤ k, driftedWalk μ z j ≤ a := by
  unfold walkMax
  rw [Finset.sup'_le_iff]
  constructor
  · intro h j hj; exact h j (Finset.mem_range.mpr (by omega))
  · intro h j hj; exact h j (by have := Finset.mem_range.mp hj; omega)

lemma walkMax_mono {K : ℕ} (μ : ℝ) (z : Fin K → ℝ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    walkMax μ z k₁ ≤ walkMax μ z k₂ := by
  rw [walkMax_le_iff]
  intro j hj
  exact walkMax_ge μ z (le_trans hj h)

lemma measurable_walkMax {K : ℕ} (μ : ℝ) (k : ℕ) :
    Measurable (fun z : Fin K → ℝ => walkMax μ z k) := by
  induction k with
  | zero =>
    have heq : (fun z : Fin K → ℝ => walkMax μ z 0) = fun _ => 0 := by
      ext z; simp [walkMax, driftedWalk, walkSum_zero]
    rw [heq]; exact measurable_const
  | succ k ih =>
    have heq : (fun z : Fin K → ℝ => walkMax μ z (k + 1)) =
        fun z => max (walkMax μ z k) (driftedWalk μ z (k + 1)) := by
      ext z
      apply le_antisymm
      · rw [walkMax_le_iff]
        intro j hj
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact le_trans (walkMax_ge μ z (by omega)) (le_max_left _ _)
        · exact le_max_right _ _
      · exact max_le (walkMax_mono μ z (Nat.le_succ k)) (walkMax_ge μ z le_rfl)
    rw [heq]
    exact ih.max (measurable_driftedWalk μ (k + 1))

/-- Exact law of `walkSum · k` under `walkMeasure v`: `N(0, ∑_{j < k} v_j)`. -/
theorem walkSum_hasLaw_gaussianReal {K : ℕ} (v : Fin K → ℝ≥0) (k : ℕ) :
    HasLaw (fun z : Fin K → ℝ => walkSum z k)
      (gaussianReal 0 (∑ j : Fin K, if j.val < k then v j else 0)) (walkMeasure v) := by
  have hind : ∀ n : ℕ, n ≤ K →
      HasLaw (fun z : Fin K → ℝ => walkSum z n)
        (gaussianReal 0 (∑ j : Fin K, if j.val < n then v j else 0)) (walkMeasure v) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨(measurable_walkSum 0).aemeasurable, ?_⟩
      have h0 : (fun z : Fin K → ℝ => walkSum z 0) = fun _ => (0 : ℝ) := by
        ext z; exact walkSum_zero z
      rw [h0, Measure.map_const, measure_univ, one_smul]
      simp [gaussianReal_zero_var]
    | succ n ih =>
      intro hn
      have hnK : n < K := by omega
      have hprev := ih (by omega)
      have hcoord : HasLaw (fun z : Fin K → ℝ => z ⟨n, hnK⟩)
          (gaussianReal 0 (v ⟨n, hnK⟩)) (walkMeasure v) := by
        refine ⟨(measurable_pi_apply _).aemeasurable, ?_⟩
        unfold walkMeasure
        exact (MeasureTheory.measurePreserving_eval (fun j => gaussianReal 0 (v j)) ⟨n, hnK⟩).map_eq
      have hindep : IndepFun (fun z : Fin K → ℝ => walkSum z n)
          (fun z : Fin K → ℝ => z ⟨n, hnK⟩) (walkMeasure v) := by
        have hiInd : iIndepFun (fun (j : Fin K) (z : Fin K → ℝ) => z j) (walkMeasure v) := by
          unfold walkMeasure
          exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
        set S : Finset (Fin K) := Finset.univ.filter (fun j : Fin K => j.val < n)
        have hnot : (⟨n, hnK⟩ : Fin K) ∉ S := by simp [S]
        have hdisj : Disjoint S {⟨n, hnK⟩} := Finset.disjoint_singleton_right.mpr hnot
        have hsum_eq : (fun z : Fin K → ℝ => walkSum z n) =
            (fun f : S → ℝ => ∑ j : S, f j) ∘ (fun z (j : S) => z j.1) := by
          ext z
          simp only [Function.comp_apply, walkSum, S]
          rw [← Finset.sum_filter, Finset.sum_coe_sort_eq_attach]
          exact (Finset.sum_attach _ (fun j => z j)).symm
        have hcoord_eq : (fun z : Fin K → ℝ => z ⟨n, hnK⟩) =
            (fun f : ({⟨n, hnK⟩} : Finset (Fin K)) → ℝ => f ⟨⟨n, hnK⟩, by simp⟩) ∘
              (fun z (j : ({⟨n, hnK⟩} : Finset (Fin K))) => z j.1) := by
          ext z; rfl
        have hblocks := hiInd.indepFun_finset S {⟨n, hnK⟩} hdisj
          (fun j => measurable_pi_apply j)
        rw [hsum_eq, hcoord_eq]
        exact hblocks.comp (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
          (measurable_pi_apply _)
      have hadd := gaussianReal_add_gaussianReal_of_indepFun hindep hprev hcoord
      have hfn_eq : (fun z : Fin K → ℝ => walkSum z (n + 1)) =
          (fun z : Fin K → ℝ => walkSum z n) + (fun z : Fin K → ℝ => z ⟨n, hnK⟩) := by
        ext z; exact walkSum_succ z hnK
      have hv_eq : (∑ j : Fin K, if j.val < n + 1 then v j else 0) =
          (∑ j : Fin K, if j.val < n then v j else 0) + v ⟨n, hnK⟩ := by
        have hsplit : ∀ j : Fin K,
            (if j.val < n + 1 then v j else 0) =
              (if j.val < n then v j else 0) + (if j = ⟨n, hnK⟩ then v j else 0) := by
          intro j
          by_cases hlt : j.val < n
          · have hne : j ≠ ⟨n, hnK⟩ := by
              intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
            have hlt' : j.val < n + 1 := by omega
            simp [hlt, hlt', hne]
          · by_cases heq : j = ⟨n, hnK⟩
            · subst heq; simp
            · have hne_val : j.val ≠ n := fun h => heq (Fin.ext h)
              have hnot : ¬ j.val < n + 1 := by omega
              simp [hlt, hnot, heq]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      refine ⟨(measurable_walkSum (n + 1)).aemeasurable, ?_⟩
      rw [hfn_eq, hv_eq]
      simpa using hadd
  by_cases hk : k ≤ K
  · exact hind k hk
  · have hK := hind K le_rfl
    have heq_fn : (fun z : Fin K → ℝ => walkSum z k) = (fun z : Fin K → ℝ => walkSum z K) := by
      ext z; unfold walkSum
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj1 : j.val < k := lt_trans j.isLt (by omega)
      have hj2 : j.val < K := j.isLt
      simp [hj1, hj2]
    have heq_v : (∑ j : Fin K, if j.val < k then v j else 0) =
        (∑ j : Fin K, if j.val < K then v j else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj1 : j.val < k := lt_trans j.isLt (by omega)
      have hj2 : j.val < K := j.isLt
      simp [hj1, hj2]
    rw [heq_fn, heq_v]
    exact hK

/-- For uniform variance `v = 1/2`, `walkSum · k` under `stdWalkMeasure K` (`k ≤ K`) has law
`gaussianReal 0 (k / 2)`. -/
theorem stdWalkSum_hasLaw {K k : ℕ} (hk : k ≤ K) :
    HasLaw (fun z : Fin K → ℝ => walkSum z k)
      (gaussianReal 0 ((k : ℝ≥0) / 2)) (stdWalkMeasure K) := by
  have h := walkSum_hasLaw_gaussianReal (fun _ : Fin K => (1 / 2 : ℝ≥0)) k
  have hcard : (Finset.univ.filter (fun j : Fin K => j.val < k)).card = k := by
    have hbij : Finset.univ.filter (fun j : Fin K => j.val < k) =
        Finset.image (fun i : Fin k => (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin K)) Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))]
    simp
  have hsum : (∑ j : Fin K, if j.val < k then (1 / 2 : ℝ≥0) else 0) = (k : ℝ≥0) / 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  rw [hsum] at h
  exact h

/-- Scaling identity: `N(0, v)` tail `(a, ∞)` equals `stdGaussTail (a / √v)`. -/
lemma gaussianReal_Ioi_eq_stdGaussTail {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    (gaussianReal 0 v (Ioi a)).toReal = stdGaussTail (a / Real.sqrt (v : ℝ)) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hvpos
  have hmap : gaussianReal 0 v = stdGauss.map (fun x : ℝ => Real.sqrt (v : ℝ) * x) := by
    unfold stdGauss
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply Subtype.ext
      simp [Real.sq_sqrt hvpos.le]
  rw [hmap, Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]
  have hpre : (fun x : ℝ => Real.sqrt (v : ℝ) * x) ⁻¹' Ioi a = Ioi (a / Real.sqrt (v : ℝ)) := by
    ext x; simp only [mem_preimage, mem_Ioi, div_lt_iff₀ hsqrt_pos]; ring_nf
  rw [hpre]
  unfold stdGauss stdGaussTail stdGaussPDF
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ => gaussianPDFReal_nonneg _ _ _)

/-- Exact upper bound on the probability that `N(0, v)` lands in `[a, a + L)` (`L ≥ 0`):
`≤ L / √(2 π v)`. -/
theorem gaussianReal_Ico_le {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (gaussianReal 0 v (Ico a (a + L))).toReal ≤ L / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  have hbound : ∀ x ∈ Ico a (a + L),
      gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    intro x _
    rw [gaussianPDFReal_def]
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
      positivity
    simpa using mul_le_mul_of_nonneg_left hexp
      (by positivity : (0 : ℝ) ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)
  have hle : ∫ x in Ico a (a + L), gaussianPDFReal 0 v x ≤
      ∫ _ in Ico a (a + L), (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
      (integrableOn_const (by simp)) measurableSet_Ico hbound
  rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (by linarith)] at hle
  simpa [div_eq_mul_inv, add_sub_cancel_left] using hle

/-- Mills tail bound on `walkSum · k` under `stdWalkMeasure K`:
`P(S_k > a) ≤ √k / (2 √π a) * exp(-a² / k)` for `a > 0` and `0 < k ≤ K`. -/
theorem stdWalkSum_tail_le_mills {K k : ℕ} (hk0 : 0 < k) (hkK : k ≤ K) {a : ℝ} (ha : 0 < a) :
    (stdWalkMeasure K {z | a < walkSum z k}).toReal ≤
      (Real.sqrt (k : ℝ) / (2 * Real.sqrt Real.pi * a)) * Real.exp (-a ^ 2 / (k : ℝ)) := by
  have hlaw := stdWalkSum_hasLaw hkK
  have hv_ne : ((k : ℝ≥0) / 2) ≠ 0 := by
    have hk_ne : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero hk_ne (by norm_num)
  have hmeas_eq : stdWalkMeasure K {z | a < walkSum z k} =
      gaussianReal 0 ((k : ℝ≥0) / 2) (Ioi a) := by
    rw [← hlaw.map_eq, Measure.map_apply (measurable_walkSum k) measurableSet_Ioi]
    rfl
  rw [hmeas_eq, gaussianReal_Ioi_eq_stdGaussTail hv_ne]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hsqrt_pos : 0 < Real.sqrt (((k : ℝ≥0) / 2 : ℝ≥0) : ℝ) := by
    apply Real.sqrt_pos.mpr; positivity
  have hmills := stdGaussTail_le_mills (div_pos ha hsqrt_pos)
  refine le_trans hmills (le_of_eq ?_)
  rw [stdGaussPDF_eq]
  have hv_coe : (((k : ℝ≥0) / 2 : ℝ≥0) : ℝ) = (k : ℝ) / 2 := by simp
  rw [hv_coe]
  have hsq : (a / Real.sqrt ((k : ℝ) / 2)) ^ 2 = 2 * a ^ 2 / (k : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  rw [hsq]
  have hexp_eq : -(2 * a ^ 2 / (k : ℝ)) / 2 = -a ^ 2 / (k : ℝ) := by ring
  rw [hexp_eq]
  have hrt2 : Real.sqrt ((k : ℝ) / 2) / Real.sqrt (2 * Real.pi) =
      Real.sqrt (k : ℝ) / (2 * Real.sqrt Real.pi) := by
    have h2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    have hkd : Real.sqrt ((k : ℝ) / 2) = Real.sqrt (k : ℝ) / Real.sqrt 2 :=
      Real.sqrt_div hkpos.le 2
    rw [h2, hkd, div_div, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / (k : ℝ)) / (a / Real.sqrt ((k : ℝ) / 2))
      = (Real.sqrt ((k : ℝ) / 2) / Real.sqrt (2 * Real.pi) / a) * Real.exp (-a ^ 2 / (k : ℝ)) := by
          field_simp
    _ = (Real.sqrt (k : ℝ) / (2 * Real.sqrt Real.pi * a)) * Real.exp (-a ^ 2 / (k : ℝ)) := by
          rw [hrt2, div_div]

/-- Permutation invariance of `stdWalkMeasure K` under any `σ : Equiv.Perm (Fin K)` (covers both
time-reversal and cyclic shifts!). -/
theorem stdWalkMeasure_map_perm {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    MeasurePreserving (fun z : Fin K → ℝ => fun j => z (σ j))
      (stdWalkMeasure K) (stdWalkMeasure K) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin K => gaussianReal 0 (1 / 2 : ℝ≥0)) σ.symm
  have hfn : (MeasurableEquiv.piCongrLeft (fun _ : Fin K => ℝ) σ.symm : (Fin K → ℝ) → (Fin K → ℝ)) =
      fun z j => z (σ j) := by
    ext z j
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  rw [hfn] at h
  exact h

/-- Negation of any subset of coordinates preserves `stdWalkMeasure K` (symmetry of `N(0, 1/2)`). -/
theorem stdWalkMeasure_map_sign {K : ℕ} (s : Fin K → Bool) :
    MeasurePreserving (fun z : Fin K → ℝ => fun j => if s j then -z j else z j)
      (stdWalkMeasure K) (stdWalkMeasure K) := by
  unfold stdWalkMeasure walkMeasure
  refine measurePreserving_pi
    (fun _ : Fin K => gaussianReal 0 (1 / 2 : ℝ≥0))
    (fun _ : Fin K => gaussianReal 0 (1 / 2 : ℝ≥0))
    (f := fun j x => if s j then -x else x) fun j => ?_
  cases h : s j
  · exact MeasurePreserving.id (gaussianReal 0 (1 / 2 : ℝ≥0))
  · refine ⟨measurable_neg, ?_⟩
    simpa using (gaussianReal_map_neg (μ := 0) (v := (1 / 2 : ℝ≥0)))

/-- Exact prefix/suffix splitting equivalence `Fin K ≃ Fin k ⊕ Fin (K - k)` for `k ≤ K`. -/
def finSplitEquiv {K k : ℕ} (hk : k ≤ K) : Fin k ⊕ Fin (K - k) ≃ Fin K where
  toFun := Sum.elim (fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
    (fun j => ⟨k + j.val, by omega⟩)
  invFun := fun m =>
    if h : m.val < k then Sum.inl ⟨m.val, h⟩
    else Sum.inr ⟨m.val - k, by omega⟩
  left_inv := by
    rintro (i | j)
    · simp [i.isLt]
    · have hnot : ¬ (k + j.val < k) := by omega
      simp [hnot]
  right_inv := by
    intro m
    by_cases h : m.val < k
    · simp [h]
    · simp only [h, dite_false, Sum.elim_inr]
      apply Fin.ext; dsimp; omega

/-- Measure-preserving prefix/suffix decomposition of `stdWalkMeasure K` at `k ≤ K`. -/
def splitMeasEquiv {K k : ℕ} (hk : k ≤ K) :
    (Fin k → ℝ) × (Fin (K - k) → ℝ) ≃ᵐ (Fin K → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (K - k) => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin K => ℝ) (finSplitEquiv hk))

theorem stdWalkMeasure_split_mp {K k : ℕ} (hk : k ≤ K) :
    MeasurePreserving (splitMeasEquiv hk)
      ((stdWalkMeasure k).prod (stdWalkMeasure (K - k))) (stdWalkMeasure K) := by
  unfold splitMeasEquiv stdWalkMeasure walkMeasure
  have h1 := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin k ⊕ Fin (K - k) => gaussianReal 0 (1 / 2 : ℝ≥0))
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin K => gaussianReal 0 (1 / 2 : ℝ≥0))
    (finSplitEquiv hk)
  exact h2.comp h1

lemma splitMeasEquiv_inl {K k : ℕ} (hk : k ≤ K) (z₁ : Fin k → ℝ) (z₂ : Fin (K - k) → ℝ)
    (i : Fin k) :
    splitMeasEquiv hk (z₁, z₂) (finSplitEquiv hk (Sum.inl i)) = z₁ i := by
  change (Equiv.piCongrLeft (fun _ : Fin K => ℝ) (finSplitEquiv hk))
      ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (K - k) => ℝ)).symm (z₁, z₂))
      (finSplitEquiv hk (Sum.inl i)) = z₁ i
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

lemma splitMeasEquiv_inr {K k : ℕ} (hk : k ≤ K) (z₁ : Fin k → ℝ) (z₂ : Fin (K - k) → ℝ)
    (j : Fin (K - k)) :
    splitMeasEquiv hk (z₁, z₂) (finSplitEquiv hk (Sum.inr j)) = z₂ j := by
  change (Equiv.piCongrLeft (fun _ : Fin K => ℝ) (finSplitEquiv hk))
      ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (K - k) => ℝ)).symm (z₁, z₂))
      (finSplitEquiv hk (Sum.inr j)) = z₂ j
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

lemma walkSum_split_le {K k : ℕ} (hk : k ≤ K) (z₁ : Fin k → ℝ) (z₂ : Fin (K - k) → ℝ)
    {j : ℕ} (hj : j ≤ k) :
    walkSum (splitMeasEquiv hk (z₁, z₂)) j = walkSum z₁ j := by
  unfold walkSum
  have heq : ∑ m : Fin K, (if m.val < j then splitMeasEquiv hk (z₁, z₂) m else 0) =
      ∑ s : Fin k ⊕ Fin (K - k),
        (if (finSplitEquiv hk s).val < j then splitMeasEquiv hk (z₁, z₂) (finSplitEquiv hk s) else 0) :=
    (Fintype.sum_equiv (finSplitEquiv hk) _ _ fun _ => rfl).symm
  rw [heq, Fintype.sum_sum_type]
  have hr : ∑ i : Fin (K - k),
      (if (finSplitEquiv hk (Sum.inr i)).val < j then
        splitMeasEquiv hk (z₁, z₂) (finSplitEquiv hk (Sum.inr i)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ (k + i.val < j) := by omega
    simp [finSplitEquiv, hnot]
  rw [hr, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [splitMeasEquiv_inl]
  rfl

lemma walkSum_split_add {K k : ℕ} (hk : k ≤ K) (z₁ : Fin k → ℝ) (z₂ : Fin (K - k) → ℝ)
    (m : ℕ) :
    walkSum (splitMeasEquiv hk (z₁, z₂)) (k + m) = walkSum z₁ k + walkSum z₂ m := by
  unfold walkSum
  have heq : ∑ idx : Fin K, (if idx.val < k + m then splitMeasEquiv hk (z₁, z₂) idx else 0) =
      ∑ s : Fin k ⊕ Fin (K - k),
        (if (finSplitEquiv hk s).val < k + m then splitMeasEquiv hk (z₁, z₂) (finSplitEquiv hk s) else 0) :=
    (Fintype.sum_equiv (finSplitEquiv hk) _ _ fun _ => rfl).symm
  rw [heq, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [splitMeasEquiv_inl]
    have hlt1 : (finSplitEquiv hk (Sum.inl i)).val < k + m := by
      show i.val < k + m; omega
    have hlt2 : i.val < k := i.isLt
    simp [hlt1, hlt2]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [splitMeasEquiv_inr]
    have hiff : (finSplitEquiv hk (Sum.inr j)).val < k + m ↔ j.val < m := by
      show k + j.val < k + m ↔ j.val < m; omega
    simp [hiff]

/-- Concrete non-vacuity witness for `GaussianWalkCore`: at `K = 2`, the walk sum has exact law
`N(0, 1)` and its probability of landing in `[0, 1)` is `≤ 1 / √(2 π)`. -/
example :
    HasLaw (fun z : Fin 2 → ℝ => walkSum z 2) (gaussianReal 0 1) (stdWalkMeasure 2)
    ∧ (gaussianReal 0 1 (Ico 0 (0 + 1))).toReal ≤ 1 / Real.sqrt (2 * Real.pi * (1 : ℝ)) := by
  have h1 := stdWalkSum_hasLaw (K := 2) (k := 2) le_rfl
  have hv : ((2 : ℕ) : ℝ≥0) / 2 = 1 := by norm_num
  rw [hv] at h1
  have h2 := gaussianReal_Ico_le (v := 1) one_ne_zero 0 (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨h1, by simpa using h2⟩

end BallotBessel.ProbEngine
