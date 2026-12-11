/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.GirsanovLastExit

set_option autoImplicit false

/-!
# Full-Width `W_b = L_b / e^{M_b}` Uniform `L²` Bound (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) combination of Pillar 2 (`WilliamsBesselDiscrete`, pre-maximum
conditional `L² ≤ 10^19`) and Pillar 3 (`GirsanovLastExit`, post-maximum conditional `L² ≤ 13`)
by exact split independence at the first-maximum step `kStar`:

- `discrete_full_width_L2_bound`: for EVERY `1 ≤ kStar ≤ K`,
  `E[(∑_{j=0}^K exp((S_j - j) - (S_{kStar} - kStar)))² | firstMaxAt 1 z kStar] ≤ 2 * (10^19 + 13)`.
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-- **Full-Width `W_b = L_b / e^{M_b}` Uniform `L²` Bound (`discrete_full_width_L2_bound`):**
Combining the pre-maximum conditional second moment (`WilliamsBesselDiscrete`, `≤ 10^19`) and
post-maximum conditional second moment (`discrete_postmax_cond_second_moment_le`, `≤ 13`) by
exact split independence at `kStar`: for EVERY `1 ≤ kStar ≤ K`,
`E[(∑_{j=0}^K exp((S_j - j) - (S_{kStar} - kStar)))² | firstMaxAt 1 z kStar] ≤ 2 * (10^19 + 13)`. -/
theorem discrete_full_width_L2_bound {K kStar : ℕ} (hk1 : 1 ≤ kStar) (hkK : kStar ≤ K) :
    (∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar}).indicator
        (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1),
          Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2)) z
      ∂(stdWalkMeasure K)) /
    stdWalkMeasure K {z | firstMaxAt 1 z kStar} ≤
      ENNReal.ofReal (2 * ((10 : ℝ) ^ 19 + 13)) := by
  set Fmax : Set (Fin K → ℝ) := {z | firstMaxAt 1 z kStar}
  set Epre : Set (Fin kStar → ℝ) := {z₁ | ∀ j < kStar, driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar}
  set Epost : Set (Fin (K - kStar) → ℝ) :=
    {z₂ | ∀ j ∈ Finset.Icc 1 (K - kStar), driftedWalk 1 z₂ j ≤ 0}
  have hEpre_meas : MeasurableSet Epre := by
    have heq : Epre = ⋂ j ∈ Finset.range kStar,
        {z₁ : Fin kStar → ℝ | driftedWalk 1 z₁ j < driftedWalk 1 z₁ kStar} := by ext z₁; simp [Epre]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j _ =>
      measurableSet_lt (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)
  have hEpost_meas : MeasurableSet Epost := by
    have heq : Epost = ⋂ j ∈ Finset.Icc 1 (K - kStar),
        {z₂ : Fin (K - kStar) → ℝ | driftedWalk 1 z₂ j ≤ 0} := by ext z₂; simp [Epost]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j _ =>
      measurableSet_le (measurable_driftedWalk 1 j) measurable_const
  set e := splitMeasEquiv (K := K) (k := kStar) hkK
  have hmp := stdWalkMeasure_split_mp (K := K) (k := kStar) hkK
  have hpre_prod : e ⁻¹' Fmax = Epre ×ˢ Epost := by
    ext ⟨z₁, z₂⟩
    simp only [mem_preimage, Fmax, Set.mem_ofPred_eq, firstMaxAt, mem_prod, Epre, Epost]
    have hdrift_le : ∀ j ≤ kStar, driftedWalk 1 (e (z₁, z₂)) j = driftedWalk 1 z₁ j := fun j hj => by
      unfold driftedWalk; rw [walkSum_split_le hkK z₁ z₂ hj]
    have hdrift_add : ∀ m : ℕ, driftedWalk 1 (e (z₁, z₂)) (kStar + m) - driftedWalk 1 (e (z₁, z₂)) kStar =
        driftedWalk 1 z₂ m := fun m => by
      unfold driftedWalk; rw [walkSum_split_add hkK z₁ z₂ m, walkSum_split_le hkK z₁ z₂ le_rfl]
      push_cast; ring
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, fun m hm => ?_⟩
      · rw [← hdrift_le j (le_of_lt hj), ← hdrift_le kStar le_rfl]; exact h1 j hj
      · have hm' := Finset.mem_Icc.mp hm
        have hle := h2 (kStar + m) (by omega) (by omega)
        linarith [hdrift_add m]
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, fun j hge hjK => ?_⟩
      · rw [hdrift_le j (le_of_lt hj), hdrift_le kStar le_rfl]; exact h1 j hj
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · exact le_rfl
        · have hm : j - kStar ∈ Finset.Icc 1 (K - kStar) := by rw [Finset.mem_Icc]; omega
          have hle := h2 (j - kStar) hm
          have hsub : kStar + (j - kStar) = j := by omega
          have hadd := hdrift_add (j - kStar)
          rw [hsub] at hadd; linarith
  have hFmax_meas : MeasurableSet Fmax := by
    have heq : Fmax = e.symm ⁻¹' (Epre ×ˢ Epost) := by
      ext z; rw [mem_preimage, ← hpre_prod, mem_preimage, e.apply_symm_apply]
    rw [heq]; exact (hEpre_meas.prod hEpost_meas).preimage e.symm.measurable
  have hden_eq : stdWalkMeasure K Fmax = stdWalkMeasure kStar Epre * stdWalkMeasure (K - kStar) Epost := by
    rw [← hmp.measure_preimage hFmax_meas.nullMeasurableSet, hpre_prod, Measure.prod_prod]
  -- Pointwise split `(A + B)² ≤ 2 A² + 2 B²`
  set A : (Fin kStar → ℝ) → ℝ := fun z₁ =>
    ∑ j ∈ Finset.range (kStar + 1), Real.exp (driftedWalk 1 z₁ j - driftedWalk 1 z₁ kStar)
  set B : (Fin (K - kStar) → ℝ) → ℝ := fun z₂ =>
    ∑ m ∈ Finset.range (K - kStar + 1), Real.exp (driftedWalk 1 z₂ m)
  have hpt : ∀ (z₁ : Fin kStar → ℝ) (z₂ : Fin (K - kStar) → ℝ),
      Fmax.indicator (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1),
        Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2)) (e (z₁, z₂)) ≤
      ENNReal.ofReal 2 * (Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ *
        Epost.indicator (fun _ => (1 : ℝ≥0∞)) z₂) +
      ENNReal.ofReal 2 * (Epre.indicator (fun _ => (1 : ℝ≥0∞)) z₁ *
        Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂) := by
    intro z₁ z₂
    by_cases hz : e (z₁, z₂) ∈ Fmax
    · have hp : z₁ ∈ Epre ∧ z₂ ∈ Epost := by
        have hmem : (z₁, z₂) ∈ e ⁻¹' Fmax := hz
        rwa [hpre_prod] at hmem
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2,
        Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2, mul_one, one_mul]
      have hsum_le : ∑ j ∈ Finset.range (K + 1),
          Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar) ≤ A z₁ + B z₂ := by
        have hsplit_r : Finset.range (K + 1) ⊆ Finset.range (kStar + 1) ∪ Finset.Icc kStar K := by
          intro j hj; rw [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
          have := Finset.mem_range.mp hj; omega
        have h1 : ∑ j ∈ Finset.range (K + 1),
            Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar) ≤
            (∑ j ∈ Finset.range (kStar + 1),
              Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar)) +
            (∑ j ∈ Finset.Icc kStar K,
              Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar)) := by
          calc ∑ j ∈ Finset.range (K + 1),
                Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar)
              ≤ ∑ j ∈ Finset.range (kStar + 1) ∪ Finset.Icc kStar K,
                Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsplit_r fun _ _ _ => (Real.exp_pos _).le
            _ = (∑ j ∈ Finset.range (kStar + 1),
                  Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar)) +
                (∑ j ∈ (Finset.range (kStar + 1) ∪ Finset.Icc kStar K) \ Finset.range (kStar + 1),
                  Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar)) := by
                rw [add_comm (∑ j ∈ Finset.range (kStar + 1), _),
                  Finset.sum_sdiff Finset.subset_union_left]
            _ ≤ (∑ j ∈ Finset.range (kStar + 1),
                  Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar)) +
                (∑ j ∈ Finset.Icc kStar K,
                  Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar)) := by
                have hsd : (Finset.range (kStar + 1) ∪ Finset.Icc kStar K) \ Finset.range (kStar + 1) ⊆
                    Finset.Icc kStar K := by
                  intro j hj; rcases Finset.mem_sdiff.mp hj with ⟨hu, hn⟩
                  rcases Finset.mem_union.mp hu with h1 | h2
                  · exact absurd h1 hn
                  · exact h2
                exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hsd fun _ _ _ => (Real.exp_pos _).le)
        have hA_eq : ∑ j ∈ Finset.range (kStar + 1),
            Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar) = A z₁ := by
          dsimp [A]; refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≤ kStar := by have := Finset.mem_range.mp hj; omega
          unfold driftedWalk; rw [walkSum_split_le hkK z₁ z₂ hjk, walkSum_split_le hkK z₁ z₂ le_rfl]
        have hB_eq : ∑ j ∈ Finset.Icc kStar K,
            Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar) = B z₂ := by
          dsimp [B]
          refine Finset.sum_nbij (fun j => j - kStar) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hj; omega
          · intro a ha b hb hab
            have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
            have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
            dsimp at hab; omega
          · intro m hm
            have hm' := Finset.mem_range.mp (Finset.mem_coe.mp hm)
            exact ⟨kStar + m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
          · intro j hj
            have hj' := Finset.mem_Icc.mp hj
            have hsub : kStar + (j - kStar) = j := by omega
            unfold driftedWalk
            have hadd := walkSum_split_add hkK z₁ z₂ (j - kStar)
            rw [hsub] at hadd
            rw [hadd, walkSum_split_le hkK z₁ z₂ le_rfl]
            congr 1
            have hcast : ((j - kStar : ℕ) : ℝ) = (j : ℝ) - (kStar : ℝ) := Nat.cast_sub hj'.1
            rw [hcast]; ring
        linarith
      have hsq_le : (∑ j ∈ Finset.range (K + 1),
          Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar)) ^ 2 ≤
          2 * (A z₁) ^ 2 + 2 * (B z₂) ^ 2 := by
        have hnn : 0 ≤ ∑ j ∈ Finset.range (K + 1),
            Real.exp (driftedWalk 1 (e (z₁, z₂)) j - driftedWalk 1 (e (z₁, z₂)) kStar) :=
          Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
        nlinarith [sq_nonneg (A z₁ - B z₂)]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsq_le
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  -- Integrate via Fubini and divide by `P(Epre) * P(Epost)`
  have hmeas_F : Measurable (Fmax.indicator (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1),
      Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2))) :=
    (ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun j _ =>
      Real.measurable_exp.comp ((measurable_driftedWalk 1 j).sub (measurable_driftedWalk 1 kStar))).pow_const 2)).indicator
      hFmax_meas
  have hmeas_A : Measurable (Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2))) :=
    (ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun j _ =>
      Real.measurable_exp.comp ((measurable_driftedWalk 1 j).sub (measurable_driftedWalk 1 kStar))).pow_const 2)).indicator
      hEpre_meas
  have hmeas_B : Measurable (Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2))) :=
    (ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun m _ =>
      Real.measurable_exp.comp (measurable_driftedWalk 1 m)).pow_const 2)).indicator hEpost_meas
  have hnum_le : ∫⁻ z, Fmax.indicator (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1),
        Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2)) z ∂(stdWalkMeasure K) ≤
      ENNReal.ofReal 2 * ((∫⁻ z₁, Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ ∂(stdWalkMeasure kStar)) *
        stdWalkMeasure (K - kStar) Epost) +
      ENNReal.ofReal 2 * (stdWalkMeasure kStar Epre *
        (∫⁻ z₂, Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂ ∂(stdWalkMeasure (K - kStar)))) := by
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    have hmeas_comp : Measurable (fun p : (Fin kStar → ℝ) × (Fin (K - kStar) → ℝ) =>
        Fmax.indicator (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1),
          Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2)) (e p)) :=
      hmeas_F.comp e.measurable
    rw [lintegral_prod _ hmeas_comp.aemeasurable]
    have h1 : ∀ z₁ : Fin kStar → ℝ,
        ∫⁻ z₂, Fmax.indicator (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1),
          Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2)) (e (z₁, z₂)) ∂(stdWalkMeasure (K - kStar)) ≤
        ENNReal.ofReal 2 * (Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ *
          stdWalkMeasure (K - kStar) Epost) +
        ENNReal.ofReal 2 * (Epre.indicator (fun _ => (1 : ℝ≥0∞)) z₁ *
          ∫⁻ z₂, Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂ ∂(stdWalkMeasure (K - kStar))) := by
      intro z₁
      calc _ ≤ ∫⁻ z₂, (ENNReal.ofReal 2 * (Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ *
                Epost.indicator (fun _ => (1 : ℝ≥0∞)) z₂) +
              ENNReal.ofReal 2 * (Epre.indicator (fun _ => (1 : ℝ≥0∞)) z₁ *
                Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂)) ∂(stdWalkMeasure (K - kStar)) :=
            lintegral_mono (hpt z₁)
        _ = _ := by
            have hm1 : Measurable (fun z₂ : Fin (K - kStar) → ℝ =>
                Epost.indicator (fun _ => (1 : ℝ≥0∞)) z₂) := measurable_const.indicator hEpost_meas
            rw [lintegral_add_left ((hm1.const_mul _).const_mul _),
              lintegral_const_mul _ (hm1.const_mul _),
              lintegral_const_mul _ hm1,
              lintegral_indicator_const hEpost_meas (1 : ℝ≥0∞), one_mul,
              lintegral_const_mul _ (hmeas_B.const_mul _),
              lintegral_const_mul _ hmeas_B]
    refine le_trans (lintegral_mono h1) (le_of_eq ?_)
    have hm_pre1 : Measurable (fun z₁ : Fin kStar → ℝ =>
        Epre.indicator (fun _ => (1 : ℝ≥0∞)) z₁) := measurable_const.indicator hEpre_meas
    rw [lintegral_add_left ((hmeas_A.mul_const _).const_mul _),
      lintegral_const_mul _ (hmeas_A.mul_const _),
      lintegral_mul_const _ hmeas_A,
      lintegral_const_mul _ (hm_pre1.mul_const _),
      lintegral_mul_const _ hm_pre1,
      lintegral_indicator_const hEpre_meas (1 : ℝ≥0∞), one_mul]
  -- Combine with pre-max (`≤ 10^19`) and post-max (`≤ 13`) bounds
  have hpre_bd := discrete_premax_cond_second_moment_le hk1
  have hpost_bd := discrete_postmax_cond_second_moment_le (K - kStar)
  have hEpost_ne : stdWalkMeasure (K - kStar) Epost ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) (discrete_postmax_stay_prob_ge (K - kStar))).ne'
  have hEpost_top : stdWalkMeasure (K - kStar) Epost ≠ ⊤ := measure_ne_top _ _
  have hEpre_top : stdWalkMeasure kStar Epre ≠ ⊤ := measure_ne_top _ _
  have hEpre_ne : stdWalkMeasure kStar Epre ≠ 0 := by
    have hsub : {z : Fin kStar → ℝ | ∀ i : Fin kStar, 1 < z i} ⊆ Epre := by
      intro z hz j hj
      unfold driftedWalk walkSum
      have hdiff : (∑ i : Fin kStar, if i.val < kStar then z i else 0) -
          (∑ i : Fin kStar, if i.val < j then z i else 0) =
          ∑ i : Fin kStar, if j ≤ i.val then z i else 0 := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        have hlt : i.val < kStar := i.isLt
        by_cases hij : i.val < j
        · have hnot : ¬ (j ≤ i.val) := by omega
          simp [hlt, hij, hnot]
        · have hge : j ≤ i.val := by omega
          simp [hlt, hij, hge]
      have hgt_s : ((kStar - j : ℕ) : ℝ) < ∑ i : Fin kStar, if j ≤ i.val then z i else 0 := by
        have hcard : (Finset.univ.filter (fun i : Fin kStar => j ≤ i.val)).card = kStar - j := by
          have hbij : Finset.univ.filter (fun i : Fin kStar => j ≤ i.val) =
              Finset.image (fun r : Fin (kStar - j) => (⟨j + r.val, by omega⟩ : Fin kStar)) Finset.univ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hi => ⟨⟨i.val - j, by omega⟩, Fin.ext (by dsimp; omega)⟩,
              fun ⟨r, hr⟩ => by rw [← hr]; dsimp; omega⟩
          rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))]
          simp
        rw [← Finset.sum_filter]
        have hne : (Finset.univ.filter (fun i : Fin kStar => j ≤ i.val)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro he; rw [he] at hcard; simp at hcard; omega
        have hlt_s := Finset.sum_lt_sum_of_nonempty hne fun i _ => hz i
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at hlt_s
        exact hlt_s
      have hcast : ((kStar - j : ℕ) : ℝ) = (kStar : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hj)
      linarith
    have hpos_box : (0 : ℝ≥0∞) < stdWalkMeasure kStar {z | ∀ i : Fin kStar, 1 < z i} := by
      have heq : {z : Fin kStar → ℝ | ∀ i : Fin kStar, 1 < z i} = Set.univ.pi (fun _ => Ioi (1 : ℝ)) := by
        ext z; simp
      rw [heq]; unfold stdWalkMeasure walkMeasure
      rw [Measure.pi_pi]
      refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => ?_)
      have hkom := gaussianReal_Ioi_eq_stdGaussTail (v := (1 / 2 : ℝ≥0)) (by norm_num) 1
      have hpos : 0 < (halfGauss (Ioi 1)).toReal := by
        unfold halfGauss; rw [hkom]; exact stdGaussTail_pos _
      exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'
    exact (lt_of_lt_of_le hpos_box (measure_mono hsub)).ne'
  have hpre_mul : ∫⁻ z₁, Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ ∂(stdWalkMeasure kStar) ≤
      ENNReal.ofReal ((10 : ℝ) ^ 19) * stdWalkMeasure kStar Epre :=
    (ENNReal.div_le_iff hEpre_ne hEpre_top).mp hpre_bd
  have hpost_mul : ∫⁻ z₂, Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂ ∂(stdWalkMeasure (K - kStar)) ≤
      ENNReal.ofReal 13 * stdWalkMeasure (K - kStar) Epost :=
    (ENNReal.div_le_iff hEpost_ne hEpost_top).mp hpost_bd
  have hFmax_ne : stdWalkMeasure K Fmax ≠ 0 := by rw [hden_eq]; exact mul_ne_zero hEpre_ne hEpost_ne
  have hFmax_top : stdWalkMeasure K Fmax ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.div_le_iff hFmax_ne hFmax_top, hden_eq]
  refine le_trans hnum_le ?_
  calc ENNReal.ofReal 2 * ((∫⁻ z₁, Epre.indicator (fun w => ENNReal.ofReal ((A w) ^ 2)) z₁ ∂(stdWalkMeasure kStar)) *
          stdWalkMeasure (K - kStar) Epost) +
        ENNReal.ofReal 2 * (stdWalkMeasure kStar Epre *
          ∫⁻ z₂, Epost.indicator (fun w => ENNReal.ofReal ((B w) ^ 2)) z₂ ∂(stdWalkMeasure (K - kStar)))
      ≤ ENNReal.ofReal 2 * ((ENNReal.ofReal ((10 : ℝ) ^ 19) * stdWalkMeasure kStar Epre) *
          stdWalkMeasure (K - kStar) Epost) +
        ENNReal.ofReal 2 * (stdWalkMeasure kStar Epre *
          (ENNReal.ofReal 13 * stdWalkMeasure (K - kStar) Epost)) := by gcongr
    _ = ENNReal.ofReal (2 * ((10 : ℝ) ^ 19 + 13)) *
          (stdWalkMeasure kStar Epre * stdWalkMeasure (K - kStar) Epost) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num)]
        ring

/-- Concrete non-vacuity witness for `FullWidthL2`: at `K = 2, k_* = 1`, the full-width
conditional second moment `E[(L_b / e^{M_b})² | firstMaxAt 1 z 1]` is bounded by
`2 * (10^19 + 13)`. -/
example :
    (∫⁻ z, ({z : Fin 2 → ℝ | firstMaxAt 1 z 1}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range 3,
            Real.exp (driftedWalk 1 z j - driftedWalk 1 z 1)) ^ 2)) z
        ∂(stdWalkMeasure 2)) /
      stdWalkMeasure 2 {z | firstMaxAt 1 z 1} ≤
        ENNReal.ofReal (2 * ((10 : ℝ) ^ 19 + 13)) :=
  discrete_full_width_L2_bound le_rfl (by norm_num)

end BallotBessel.ProbEngine
