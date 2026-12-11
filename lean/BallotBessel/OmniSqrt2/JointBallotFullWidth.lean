/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.JointBallotStep
import BallotBessel.ProbEngine.GirsanovLastExit
import BallotBessel.ProbEngine.BallotIntegration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Full-Width Binned `L²` Sum

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
full-width `e^{k_*}`-weighted `L²` bound on `B22BallotBesselKhas.stdWalkMeasure`:
- `discrete_full_width_binned_L2_sum`: for EVERY `K ≥ 10 ^ 7` and `√(2 K) ≤ y ≤ 2 √(K log K)`,
  `∑_{k_*=1}^K e^{k_*} E[1_{firstMaxAt 1 z k_* ∧ Y_{k_*} ∈ [y, y+1)} (∑_{j=0}^K e^{Y_j})²] ≤ 2^68 (y / √K) exp(-y² / K)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine

namespace BallotBessel.OmniSqrt2

noncomputable section

/-- **Full-Width Binned `L²` Sum (`discrete_full_width_binned_L2_sum`):**
For EVERY `K ≥ 10 ^ 7` and `√(2 K) ≤ y ≤ 2 √(K log K)`:
`∑_{k_*=1}^K e^{k_*} E[1_{firstMaxAt 1 z k_* ∧ Y_{k_*} ∈ [y, y+1)} (∑_{j=0}^K e^{Y_j})²] ≤ 2^62 (y / √K) exp(-y² / K)`. -/
theorem discrete_full_width_binned_L2_sum {K : ℕ} (hK : 10 ^ 7 ≤ K) {y : ℝ}
    (hy_lo : Real.sqrt (2 * (K : ℝ)) ≤ y) (hy_hi : y ≤ 2 * Real.sqrt ((K : ℝ) * Real.log (K : ℝ))) :
    ∑ kStar ∈ Finset.Icc 1 K,
      ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure K) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 68 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ))) := by
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hy_lo
  -- Step 1: Split each `kStar` into `2 * Prefix(z₁)² + 26 e^{2y+2} * Suffix`
  have hsplit_step : ∀ kStar ∈ Finset.Icc 1 K,
      ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure K) ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z₁, ({z₁ : Fin kStar → ℝ | (∀ j < kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar) ∧
            driftedWalk 1 z₁ kStar ∈ Ico y (y + 1)}).indicator
          (fun z₁ => ENNReal.ofReal ((∑ j ∈ Finset.range (kStar + 1), Real.exp (driftedWalk 1 z₁ j)) ^ 2)) z₁
        ∂(stdWalkMeasure kStar)) +
      ENNReal.ofReal (26 * Real.exp (2 * y + 2)) * (ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}) := fun kStar hk => by
    have hkK : kStar ≤ K := (Finset.mem_Icc.mp hk).2
    set e := splitMeasEquiv (K := K) (k := kStar) hkK
    have hmp := stdWalkMeasure_split_mp (K := K) (k := kStar) hkK
    set FmaxY : Set (Fin K → ℝ) := {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}
    set Epre : Set (Fin kStar → ℝ) :=
      {z₁ | (∀ j < kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar) ∧ driftedWalk 1 z₁ kStar ∈ Ico y (y + 1)}
    set Epost : Set (Fin (K - kStar) → ℝ) := {z₂ | ∀ m ∈ Finset.Icc 1 (K - kStar), driftedWalk 1 z₂ m ≤ 0}
    have hEpre_meas : MeasurableSet Epre := by
      have h1 : MeasurableSet {z₁ : Fin kStar → ℝ | ∀ j < kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar} := by
        have : {z₁ : Fin kStar → ℝ | ∀ j < kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar} =
            ⋂ j ∈ Finset.range kStar, {z₁ | driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar} := by ext z₁; simp
        rw [this]; exact Finset.measurableSet_biInter _ fun j _ =>
          measurableSet_lt (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)
      exact h1.inter (measurableSet_Ico.preimage (measurable_driftedWalk 1 kStar))
    have hEpost_meas : MeasurableSet Epost := by
      have : Epost = ⋂ m ∈ Finset.Icc 1 (K - kStar), {z₂ : Fin (K - kStar) → ℝ | driftedWalk 1 z₂ m ≤ 0} := by
        ext z₂; simp [Epost]
      rw [this]; exact Finset.measurableSet_biInter _ fun m _ => measurableSet_le (measurable_driftedWalk 1 m) measurable_const
    have hpre_prod : e ⁻¹' FmaxY = Epre ×ˢ Epost := by
      ext ⟨z₁, z₂⟩
      simp only [Set.mem_preimage, FmaxY, Set.mem_ofPred_eq, firstMaxAt, Set.mem_prod, Epre, Epost]
      have hle : ∀ j ≤ kStar, driftedWalk 1 (e (z₁, z₂)) j = driftedWalk 1 z₁ j := fun j hj => by
        unfold driftedWalk; rw [walkSum_split_le hkK z₁ z₂ hj]
      have hadd : ∀ m : ℕ, driftedWalk 1 (e (z₁, z₂)) (kStar + m) - driftedWalk 1 (e (z₁, z₂)) kStar =
          driftedWalk 1 z₂ m := fun m => by
        unfold driftedWalk; rw [walkSum_split_add hkK z₁ z₂ m, walkSum_split_le hkK z₁ z₂ le_rfl]; push_cast; ring
      constructor
      · rintro ⟨⟨h1, h2⟩, hy_m⟩
        refine ⟨⟨fun j hj => by rw [← hle j (le_of_lt hj), ← hle kStar le_rfl]; exact h1 j hj,
          by rwa [← hle kStar le_rfl]⟩, fun m hm => by
            have hm' := Finset.mem_Icc.mp hm
            linarith [h2 (kStar + m) (by omega) (by omega), hadd m]⟩
      · rintro ⟨⟨h1, hy_m⟩, h2⟩
        refine ⟨⟨fun j hj => by rw [hle j (le_of_lt hj), hle kStar le_rfl]; exact h1 j hj, fun j hge hjK => ?_⟩,
          by rw [hle kStar le_rfl]; exact hy_m⟩
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact le_rfl
        · have hm : j - kStar ∈ Finset.Icc 1 (K - kStar) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have ha := hadd (j - kStar); rw [show kStar + (j - kStar) = j by omega] at ha
          linarith [h2 (j - kStar) hm]
    have hFmaxY_meas : MeasurableSet FmaxY := by
      have : FmaxY = e.symm ⁻¹' (Epre ×ˢ Epost) := by ext z; rw [Set.mem_preimage, ← hpre_prod, Set.mem_preimage, e.apply_symm_apply]
      rw [this]; exact (hEpre_meas.prod hEpost_meas).preimage e.symm.measurable
    have hFmaxY_prod : stdWalkMeasure K FmaxY = stdWalkMeasure kStar Epre * stdWalkMeasure (K - kStar) Epost := by
      rw [← hmp.measure_preimage hFmaxY_meas.nullMeasurableSet, hpre_prod, Measure.prod_prod]
    set A : (Fin kStar → ℝ) → ℝ := fun z₁ => ∑ j ∈ Finset.range (kStar + 1), Real.exp (driftedWalk 1 z₁ j)
    set B : (Fin (K - kStar) → ℝ) → ℝ := fun z₂ => ∑ m ∈ Finset.range (K - kStar + 1), Real.exp (driftedWalk 1 z₂ m)
    set Gf : (Fin K → ℝ) → ℝ≥0∞ := FmaxY.indicator fun z =>
      ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)
    have hGf_meas : Measurable Gf :=
      (ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun j _ =>
        Real.measurable_exp.comp (measurable_driftedWalk 1 j)).pow_const 2)).indicator hFmaxY_meas
    have hpt : ∀ (z₁ : Fin kStar → ℝ) (z₂ : Fin (K - kStar) → ℝ),
        Gf (e (z₁, z₂)) ≤
          ENNReal.ofReal 2 * Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ +
          ENNReal.ofReal (2 * Real.exp (2 * y + 2)) *
            (Epre.indicator (fun _ => (1 : ℝ≥0∞)) z₁ * Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂) := fun z₁ z₂ => by
      by_cases hz : e (z₁, z₂) ∈ FmaxY
      · have hp : z₁ ∈ Epre ∧ z₂ ∈ Epost := by have : (z₁, z₂) ∈ e ⁻¹' FmaxY := hz; rwa [hpre_prod] at this
        dsimp only [Gf]
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2,
          one_mul, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hsum_le : ∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 (e (z₁, z₂)) j) ≤
            A z₁ + Real.exp (y + 1) * B z₂ := by
          have hsub : Finset.range (K + 1) ⊆ Finset.range (kStar + 1) ∪ Finset.Ioo kStar (K + 1) := fun j hj => by
            rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ioo]; have := Finset.mem_range.mp hj; omega
          have hdisj : Disjoint (Finset.range (kStar + 1)) (Finset.Ioo kStar (K + 1)) :=
            Finset.disjoint_left.mpr fun j hj1 hj2 => by
              rw [Finset.mem_range] at hj1; rw [Finset.mem_Ioo] at hj2; omega
          have h1 : ∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 (e (z₁, z₂)) j) ≤
              (∑ j ∈ Finset.range (kStar + 1), Real.exp (driftedWalk 1 (e (z₁, z₂)) j)) +
              (∑ j ∈ Finset.Icc kStar K, Real.exp (driftedWalk 1 (e (z₁, z₂)) j)) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans ?_
            rw [Finset.sum_union hdisj]
            refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => (Real.exp_pos _).le)
            rw [Finset.mem_Ioo] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hAeq : ∑ j ∈ Finset.range (kStar + 1), Real.exp (driftedWalk 1 (e (z₁, z₂)) j) = A z₁ :=
            Finset.sum_congr rfl fun j hj => by
              unfold driftedWalk; rw [walkSum_split_le hkK z₁ z₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          have hBle : ∑ j ∈ Finset.Icc kStar K, Real.exp (driftedWalk 1 (e (z₁, z₂)) j) ≤ Real.exp (y + 1) * B z₂ := by
            have hbij : ∑ j ∈ Finset.Icc kStar K, Real.exp (driftedWalk 1 (e (z₁, z₂)) j) =
                Real.exp (driftedWalk 1 z₁ kStar) * B z₂ := by
              dsimp only [B]; rw [Finset.mul_sum]
              refine Finset.sum_bij (fun j _ => j - kStar)
                (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
                (fun j₁ hj₁ j₂ hj₂ heq => by have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
                (fun m hm => ⟨kStar + m, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩, by omega⟩)
                (fun j hj => by
                  have hj' := Finset.mem_Icc.mp hj
                  rw [← Real.exp_add]; congr 1
                  unfold driftedWalk
                  have hadd := walkSum_split_add hkK z₁ z₂ (j - kStar)
                  rw [show kStar + (j - kStar) = j by omega] at hadd
                  rw [hadd]; push_cast [Nat.cast_sub hj'.1]; ring)
            rw [hbij]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hp.1.2.2.le)
              (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          linarith
        have hsq_exp : Real.exp (y + 1) ^ 2 = Real.exp (2 * y + 2) := by
          rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
        calc (∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 (e (z₁, z₂)) j)) ^ 2
            ≤ (A z₁ + Real.exp (y + 1) * B z₂) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hsum_le 2
          _ ≤ 2 * (A z₁) ^ 2 + 2 * (Real.exp (y + 1) * B z₂) ^ 2 := by nlinarith [sq_nonneg (A z₁ - Real.exp (y + 1) * B z₂)]
          _ = 2 * (A z₁) ^ 2 + 2 * Real.exp (2 * y + 2) * (B z₂) ^ 2 := by rw [mul_pow, hsq_exp]; ring
      · dsimp only [Gf]; rw [Set.indicator_of_notMem hz]; exact bot_le
    have hint_le : ∫⁻ z, Gf z ∂(stdWalkMeasure K) ≤
        ENNReal.ofReal 2 * ∫⁻ z₁, Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ ∂(stdWalkMeasure kStar) +
        ENNReal.ofReal (26 * Real.exp (2 * y + 2)) * stdWalkMeasure K FmaxY := by
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding Gf,
        lintegral_prod (f := fun p => Gf (e p)) (hGf_meas.comp hmp.measurable).aemeasurable]
      have hmono := lintegral_mono (μ := stdWalkMeasure kStar) fun z₁ =>
        lintegral_mono (μ := stdWalkMeasure (K - kStar)) fun z₂ => hpt z₁ z₂
      have hm1 : Measurable fun z₁ : Fin kStar → ℝ =>
          ENNReal.ofReal 2 * Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ :=
        measurable_const.mul ((ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun j _ =>
          Real.measurable_exp.comp (measurable_driftedWalk 1 j)).pow_const 2)).indicator hEpre_meas)
      have hm2 : Measurable fun z₂ : Fin (K - kStar) → ℝ =>
          Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂ :=
        (ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun m _ =>
          Real.measurable_exp.comp (measurable_driftedWalk 1 m)).pow_const 2)).indicator hEpost_meas
      have hinner_eq : ∀ z₁ : Fin kStar → ℝ,
          ∫⁻ z₂, (ENNReal.ofReal 2 * Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ +
            ENNReal.ofReal (2 * Real.exp (2 * y + 2)) *
              (Epre.indicator (fun _ => (1 : ℝ≥0∞)) z₁ * Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂))
            ∂(stdWalkMeasure (K - kStar)) =
          ENNReal.ofReal 2 * Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ +
            (ENNReal.ofReal (2 * Real.exp (2 * y + 2)) *
              ∫⁻ z₂, Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂ ∂(stdWalkMeasure (K - kStar))) *
              Epre.indicator (fun _ => (1 : ℝ≥0∞)) z₁ := fun z₁ => by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul _ hm2]
        congr 1; ring
      have heval : ∫⁻ z₁, ∫⁻ z₂,
          (ENNReal.ofReal 2 * Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ +
           ENNReal.ofReal (2 * Real.exp (2 * y + 2)) *
            (Epre.indicator (fun _ => (1 : ℝ≥0∞)) z₁ * Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂))
          ∂(stdWalkMeasure (K - kStar)) ∂(stdWalkMeasure kStar) =
        ENNReal.ofReal 2 * ∫⁻ z₁, Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ ∂(stdWalkMeasure kStar) +
        ENNReal.ofReal (2 * Real.exp (2 * y + 2)) * stdWalkMeasure kStar Epre *
          ∫⁻ z₂, Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂ ∂(stdWalkMeasure (K - kStar)) := by
        simp_rw [hinner_eq]
        rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul _ (measurable_const.indicator hEpre_meas), lintegral_indicator_const hEpre_meas, one_mul]
        congr 1; ring
      refine (hmono.trans_eq heval).trans ?_
      refine add_le_add le_rfl ?_
      rw [hFmaxY_prod, show ENNReal.ofReal (26 * Real.exp (2 * y + 2)) =
        ENNReal.ofReal (2 * Real.exp (2 * y + 2)) * ENNReal.ofReal 13 by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]
      have hpost_mul : ∫⁻ z₂, Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂ ∂(stdWalkMeasure (K - kStar)) ≤
          ENNReal.ofReal 13 * stdWalkMeasure (K - kStar) Epost := by
        by_cases h0 : stdWalkMeasure (K - kStar) Epost = 0
        · rw [lintegral_indicator hEpost_meas, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]; exact bot_le
        · exact (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl (measure_ne_top _ _))).mp
            (discrete_postmax_cond_second_moment_le (K - kStar))
      calc ENNReal.ofReal (2 * Real.exp (2 * y + 2)) * stdWalkMeasure kStar Epre *
              ∫⁻ z₂, Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂ ∂(stdWalkMeasure (K - kStar))
          ≤ ENNReal.ofReal (2 * Real.exp (2 * y + 2)) * stdWalkMeasure kStar Epre *
              (ENNReal.ofReal 13 * stdWalkMeasure (K - kStar) Epost) := mul_le_mul_of_nonneg_left hpost_mul bot_le
        _ = ENNReal.ofReal (2 * Real.exp (2 * y + 2)) * ENNReal.ofReal 13 *
              (stdWalkMeasure kStar Epre * stdWalkMeasure (K - kStar) Epost) := by ring
    calc ENNReal.ofReal (Real.exp (kStar : ℝ)) * ∫⁻ z, Gf z ∂(stdWalkMeasure K)
        ≤ ENNReal.ofReal (Real.exp (kStar : ℝ)) * _ := mul_le_mul_of_nonneg_left hint_le bot_le
      _ = _ := by rw [mul_add]; ring
  -- Step 2: Sum Prefix + Suffix across `kStar ∈ [1, K]`
  have hrat : Real.sqrt (K : ℝ) / y ≤ (1 / 2 : ℝ) * (y / Real.sqrt (K : ℝ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hy_pos (Real.sqrt_pos.mpr hK_pos)]
    have hsq : 2 * (K : ℝ) ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy_lo 2; rwa [Real.sq_sqrt (by positivity)] at this
    have : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
    nlinarith
  have hsuf_sum : ∑ kStar ∈ Finset.Icc 1 K,
        ENNReal.ofReal (26 * Real.exp (2 * y + 2)) * (ENNReal.ofReal (Real.exp (kStar : ℝ)) *
          stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}) ≤
      ENNReal.ofReal (30000 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ))) := by
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (discrete_ballot_max_density_sum hK1 hy_lo) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hcan : Real.exp (2 * y + 2) * Real.exp (-2 * y - y ^ 2 / (K : ℝ)) = Real.exp 2 * Real.exp (-y ^ 2 / (K : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp 2 ≤ 9 := by
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
        _ = 9 := by norm_num
    calc 26 * Real.exp (2 * y + 2) * (256 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ)))
        = 26 * 256 * (Real.sqrt (K : ℝ) / y) * (Real.exp (2 * y + 2) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) := by ring
      _ = 26 * 256 * Real.exp 2 * (Real.sqrt (K : ℝ) / y) * Real.exp (-y ^ 2 / (K : ℝ)) := by rw [hcan]; ring
      _ ≤ 26 * 256 * 9 * ((1 / 2 : ℝ) * (y / Real.sqrt (K : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ)) := by gcongr
      _ ≤ 30000 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ)) := by
          have hnn : 0 ≤ (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ)) := by positivity
          calc 26 * 256 * 9 * ((1 / 2 : ℝ) * (y / Real.sqrt (K : ℝ))) * Real.exp (-y ^ 2 / (K : ℝ))
              = (26 * 256 * 9 / 2 : ℝ) * ((y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ))) := by ring
            _ ≤ 30000 * _ := mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  have hpre_sum : ∑ kStar ∈ Finset.Icc 1 K,
        ENNReal.ofReal 2 * (ENNReal.ofReal (Real.exp (kStar : ℝ)) *
          ∫⁻ z₁, ({z₁ : Fin kStar → ℝ | (∀ j < kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar) ∧
              driftedWalk 1 z₁ kStar ∈ Ico y (y + 1)}).indicator
            (fun z₁ => ENNReal.ofReal ((∑ j ∈ Finset.range (kStar + 1), Real.exp (driftedWalk 1 z₁ j)) ^ 2)) z₁
          ∂(stdWalkMeasure kStar)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 67 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ))) := by
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kStar hk =>
      premax_step_L2_bound hK (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hy_lo hy_hi) bot_le).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hK32 : (K : ℝ) ^ (3 / 2 : ℝ) = (K : ℝ) * Real.sqrt (K : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hK_pos.le (by norm_num)]; norm_num
    have hsum_k : ∑ kStar ∈ Finset.Icc 1 K, ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) ≤
        2 * (y / Real.sqrt (K : ℝ)) := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ kStar ∈ Finset.Icc 1 K, (1 : ℝ) / (y * Real.sqrt (kStar : ℝ)) ≤ y / Real.sqrt (K : ℝ) := by
        have hrew : ∑ kStar ∈ Finset.Icc 1 K, (1 : ℝ) / (y * Real.sqrt (kStar : ℝ)) =
            (1 / y) * ∑ kStar ∈ Finset.Icc 1 K, (1 : ℝ) / Real.sqrt (kStar : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [hrew]
        calc (1 / y) * ∑ kStar ∈ Finset.Icc 1 K, (1 : ℝ) / Real.sqrt (kStar : ℝ)
            ≤ (1 / y) * (2 * Real.sqrt (K : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le K) (by positivity)
          _ = 2 * (Real.sqrt (K : ℝ) / y) := by ring
          _ ≤ y / Real.sqrt (K : ℝ) := by linarith
      have h2 : ∑ _kStar ∈ Finset.Icc 1 K, y / ((K : ℝ) ^ (3 / 2 : ℝ)) = y / Real.sqrt (K : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hK32]
        field_simp [hK_pos.ne', (Real.sqrt_pos.mpr hK_pos).ne']
      linarith
    have hfac : ∑ kStar ∈ Finset.Icc 1 K, (2 : ℝ) ^ 64 *
          ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp (-y ^ 2 / (K : ℝ)) =
        (2 : ℝ) ^ 64 * Real.exp (-y ^ 2 / (K : ℝ)) *
          ∑ kStar ∈ Finset.Icc 1 K, ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hfac]
    calc 2 * ((2 : ℝ) ^ 64 * Real.exp (-y ^ 2 / (K : ℝ)) *
            ∑ kStar ∈ Finset.Icc 1 K, ((1 / (y * Real.sqrt (kStar : ℝ))) + (y / ((K : ℝ) ^ (3 / 2 : ℝ)))))
        ≤ 2 * ((2 : ℝ) ^ 64 * Real.exp (-y ^ 2 / (K : ℝ)) * (2 * (y / Real.sqrt (K : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_k (by positivity)) (by norm_num)
      _ = (2 : ℝ) ^ 66 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ 67 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ)) := by
          have hnn : 0 ≤ (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ)) := by positivity
          calc (2 : ℝ) ^ 66 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ))
              = (2 : ℝ) ^ 66 * ((y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ))) := by ring
            _ ≤ (2 : ℝ) ^ 67 * _ := mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  refine ((Finset.sum_le_sum hsplit_step).trans_eq (Finset.sum_add_distrib)).trans ?_
  refine (add_le_add hpre_sum hsuf_sum).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hnn : 0 ≤ (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ)) := by positivity
  calc (2 : ℝ) ^ 67 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ)) +
          30000 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ))
      = ((2 : ℝ) ^ 67 + 30000) * ((y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (K : ℝ))) := by ring
    _ ≤ (2 : ℝ) ^ 68 * _ := mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = _ := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `JointBallotFullWidth`: exercises
`discrete_full_width_binned_L2_sum` at `K = 10 ^ 7`, `y = √(2 * 10 ^ 7)`. -/
example :
    ∑ kStar ∈ Finset.Icc (1 : ℕ) (10 ^ 7),
      ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z, ({z : Fin (10 ^ 7) → ℝ | firstMaxAt 1 z kStar ∧
            driftedWalk 1 z kStar ∈ Ico (Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ))) (Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ)) + 1)}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (10 ^ 7 + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure (10 ^ 7)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 68 * (Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ)) / Real.sqrt ((10 ^ 7 : ℕ) : ℝ)) *
        Real.exp (-(Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ))) ^ 2 / ((10 ^ 7 : ℕ) : ℝ))) := by
  refine discrete_full_width_binned_L2_sum (K := 10 ^ 7) le_rfl le_rfl ?_
  have hlog : (1 : ℝ) ≤ Real.log ((10 ^ 7 : ℕ) : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by push_cast; linarith [Real.exp_one_lt_d9])
  have h1 : Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ)) ≤ Real.sqrt (4 * (((10 ^ 7 : ℕ) : ℝ) * Real.log ((10 ^ 7 : ℕ) : ℝ))) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  exact h1

end BallotBessel.OmniSqrt2
