/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.DiscreteSupermartingale

set_option autoImplicit false

/-!
# Discrete Local Ballot / Excursion Bound & Cyclic-Shift Lower Bound (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) local ballot bounds built on `DiscreteSupermartingale`:

1. **3-Segment Local Ballot / Excursion Bound (`discrete_ballot_local_bound`):**
   `P_x(∀ j ∈ [1, n], x + S_j > 0 ∧ x + S_n ∈ [y, y + 1)) ≤ 180 (x + 2) (y + 3) / n^{3/2}`;
2. **Deterministic Cyclic-Shift Positivity (`cyclic_shift_strict_pos_exists`)** and
   **Discrete Excursion Lower Bound (`discrete_excursion_lower_bound`):**
   `E_0[1_{∀ m ∈ [1, k], S_m > 0} exp(-2 S_k)] ≥ exp(-3) / (√π k^{3/2})` for all `k ≥ 1`.
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-- **3-Segment Local Ballot / Excursion Bound (`discrete_ballot_local_bound`):**
For ALL `n ≥ 1`, `x ≥ 0`, `y ≥ 0`:
`P_x(∀ j ∈ [1, n], x + S_j > 0 ∧ x + S_n ∈ [y, y + 1)) ≤ 180 (x + 2) (y + 3) / n^{3/2}`. -/
theorem discrete_ballot_local_bound {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    stdWalkMeasure n {z | (∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j) ∧
        x + walkSum z n ∈ Ico y (y + 1)} ≤
      ENNReal.ofReal (180 * (x + 2) * (y + 3) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
  by_cases hn3 : n < 3
  · have h1le : (1 : ℝ) ≤ 180 * (x + 2) * (y + 3) / ((n : ℝ) ^ (3 / 2 : ℝ)) := by
      have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hnp _)]
      have hle2 : (n : ℝ) ^ (3 / 2 : ℝ) ≤ 8 := by
        have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
        have h1 : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hnp.le hn2 (by norm_num)
        have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h3 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
        linarith
      nlinarith
    calc stdWalkMeasure n {z | (∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j) ∧
            x + walkSum z n ∈ Ico y (y + 1)}
        ≤ stdWalkMeasure n Set.univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [measure_univ]; simp
      _ ≤ ENNReal.ofReal (180 * (x + 2) * (y + 3) / ((n : ℝ) ^ (3 / 2 : ℝ))) :=
          ENNReal.ofReal_le_ofReal h1le
  · push Not at hn3
    set m₁ : ℕ := n / 3
    set m₂ : ℕ := n - 2 * m₁
    have hm₁_pos : 1 ≤ m₁ := by omega
    have hm₂_pos : 1 ≤ m₂ := by omega
    have hm₁_le : m₁ ≤ n := by omega
    have hm₂_le : m₂ ≤ n - m₁ := by omega
    have hrem : (n - m₁) - m₂ = m₁ := by omega
    set S_tgt : Set (Fin n → ℝ) :=
      {z | (∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j) ∧ x + walkSum z n ∈ Ico y (y + 1)}
    have hmeas_S : MeasurableSet S_tgt :=
      (measurableSet_all_pos n x).inter
        (measurableSet_Ico.preimage (measurable_const.add (measurable_walkSum n)))
    -- Split `Fin n → ℝ` into `(Fin m₁ → ℝ) × ((Fin m₂ → ℝ) × (Fin m₁ → ℝ))`
    set e₁ := splitMeasEquiv (K := n) (k := m₁) hm₁_le
    set e₂ := splitMeasEquiv (K := n - m₁) (k := m₂) hm₂_le
    set e_cast : (Fin ((n - m₁) - m₂) → ℝ) ≃ᵐ (Fin m₁ → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin m₁ => ℝ) (finCongr hrem)
    have hmp₁ := stdWalkMeasure_split_mp (K := n) hm₁_le
    have hmp₂ := stdWalkMeasure_split_mp (K := n - m₁) hm₂_le
    have hmp_c : MeasurePreserving e_cast (stdWalkMeasure ((n - m₁) - m₂)) (stdWalkMeasure m₁) := by
      unfold e_cast stdWalkMeasure walkMeasure
      exact measurePreserving_piCongrLeft (fun _ : Fin m₁ => gaussianReal 0 (1 / 2 : ℝ≥0)) (finCongr hrem)
    -- Reversed & negated suffix event on Segment 3
    set B₁ : Set (Fin m₁ → ℝ) := {z₁ | ∀ j ∈ Finset.Icc 1 m₁, 0 < x + walkSum z₁ j}
    set B₃ : Set (Fin m₁ → ℝ) :=
      {z₃ | ∀ j ∈ Finset.Icc 1 m₁, 0 < (y + 1) - (walkSum z₃ m₁ - walkSum z₃ (m₁ - j))}
    have hB₁_meas : MeasurableSet B₁ := measurableSet_all_pos m₁ x
    have hB₃_meas : MeasurableSet B₃ := by
      have hEq : B₃ = ⋂ j ∈ Finset.Icc 1 m₁,
          {z₃ : Fin m₁ → ℝ | 0 < (y + 1) - (walkSum z₃ m₁ - walkSum z₃ (m₁ - j))} := by
        ext z₃; simp [B₃]
      rw [hEq]
      exact Finset.measurableSet_biInter _ fun j _ =>
        measurableSet_lt measurable_const (measurable_const.sub ((measurable_walkSum m₁).sub (measurable_walkSum (m₁ - j))))
    -- Reversal + negation maps `B₃` to `{w | ∀ j ∈ [1, m₁], 0 < (y + 1) + walkSum w j}`
    have hB₃_bound : stdWalkMeasure m₁ B₃ ≤ ENNReal.ofReal (6 * (y + 3) / Real.sqrt (m₁ : ℝ)) := by
      let revNeg : (Fin m₁ → ℝ) → (Fin m₁ → ℝ) := fun z i => -z (Fin.rev i)
      have hmp_rev : MeasurePreserving revNeg (stdWalkMeasure m₁) (stdWalkMeasure m₁) := by
        have h1 := stdWalkMeasure_map_perm (K := m₁) Fin.revPerm
        have h2 := stdWalkMeasure_map_sign (K := m₁) (fun _ => true)
        exact h2.comp h1
      have hsum_rev : ∀ (z : Fin m₁ → ℝ) (j : ℕ), j ≤ m₁ →
          walkSum (revNeg z) j = -(walkSum z m₁ - walkSum z (m₁ - j)) := by
        intro z j hj
        have hsub : walkSum z m₁ - walkSum z (m₁ - j) =
            ∑ i : Fin m₁, if m₁ - j ≤ i.val then z i else 0 := by
          rw [walkSum_eq_sum]
          unfold walkSum
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.val < m₁ - j
          · have hnot : ¬ (m₁ - j ≤ i.val) := by omega
            simp [hi, hnot]
          · have hge : m₁ - j ≤ i.val := by omega
            simp [hi, hge]
        rw [hsub]
        unfold walkSum
        have hperm := (Fintype.sum_equiv Fin.revPerm
          (fun i : Fin m₁ => if i.val < j then revNeg z i else 0)
          (fun i : Fin m₁ => if m₁ - j ≤ i.val then -z i else 0) (fun i => ?_))
        · rw [hperm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        · dsimp [revNeg]
          have hrev_val : (Fin.revPerm i).val = m₁ - (i.val + 1) := Fin.val_rev i
          have hiff : i.val < j ↔ m₁ - j ≤ (Fin.revPerm i).val := by
            rw [hrev_val]; omega
          simp [hiff]
      have hpre_B₃ : B₃ = revNeg ⁻¹' {w | ∀ j ∈ Finset.Icc 1 m₁, 0 < (y + 1) + walkSum w j} := by
        ext z
        simp only [B₃, Set.mem_ofPred_eq, mem_preimage]
        refine forall₂_congr fun j hj => ?_
        rw [hsum_rev z j (Finset.mem_Icc.mp hj).2]
        constructor <;> intro h <;> linarith
      have hmeas_pos : MeasurableSet {w : Fin m₁ → ℝ | ∀ j ∈ Finset.Icc 1 m₁, 0 < (y + 1) + walkSum w j} :=
        measurableSet_all_pos m₁ (y + 1)
      rw [hpre_B₃, hmp_rev.measure_preimage hmeas_pos.nullMeasurableSet]
      have hbd := discrete_walk_survival_bound m₁ hm₁_pos (y + 1) (by linarith)
      have heq : y + 1 + 2 = y + 3 := by ring
      rw [heq] at hbd
      exact hbd
    -- Assemble 3-segment Fubini bound
    set combine : (Fin m₁ → ℝ) × ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) → (Fin n → ℝ) :=
      fun p => e₁ (p.1, e₂ (p.2.2, e_cast.symm p.2.1))
    have hmp_comb : MeasurePreserving combine
        ((stdWalkMeasure m₁).prod ((stdWalkMeasure m₁).prod (stdWalkMeasure m₂)))
        (stdWalkMeasure n) := by
      have hswap : MeasurePreserving Prod.swap
          ((stdWalkMeasure m₁).prod (stdWalkMeasure m₂))
          ((stdWalkMeasure m₂).prod (stdWalkMeasure m₁)) := Measure.measurePreserving_swap
      have hc2 : MeasurePreserving (fun q : (Fin m₂ → ℝ) × (Fin m₁ → ℝ) => (q.1, e_cast.symm q.2))
          ((stdWalkMeasure m₂).prod (stdWalkMeasure m₁))
          ((stdWalkMeasure m₂).prod (stdWalkMeasure ((n - m₁) - m₂))) :=
        (MeasurePreserving.id _).prod hmp_c.symm
      have hinner_mp : MeasurePreserving
          (fun q : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) => e₂ (q.2, e_cast.symm q.1))
          ((stdWalkMeasure m₁).prod (stdWalkMeasure m₂)) (stdWalkMeasure (n - m₁)) :=
        hmp₂.comp (hc2.comp hswap)
      exact hmp₁.comp ((MeasurePreserving.id _).prod hinner_mp)
    have hsum_cast : ∀ (z₃ : Fin m₁ → ℝ) (k : ℕ), walkSum (e_cast.symm z₃) k = walkSum z₃ k := by
      intro z₃ k
      unfold walkSum
      refine (Fintype.sum_equiv (finCongr hrem) _ _ fun i => ?_)
      have hval : e_cast.symm z₃ i = z₃ (finCongr hrem i) := by
        change (Equiv.piCongrLeft (fun _ : Fin m₁ => ℝ) (finCongr hrem)).symm z₃ i = _
        simp [Equiv.piCongrLeft_symm_apply]
      rw [hval]; simp
    have hpre_comb : combine ⁻¹' S_tgt ⊆
        {p | p.1 ∈ B₁ ∧ p.2.1 ∈ B₃ ∧
          walkSum p.2.2 m₂ ∈ Ico (y - x - walkSum p.1 m₁ - walkSum p.2.1 m₁)
            (y - x - walkSum p.1 m₁ - walkSum p.2.1 m₁ + 1)} := by
      rintro ⟨z₁, z₃, z₂⟩ ⟨hA, hlo, hhi⟩
      have hsn : walkSum (combine (z₁, z₃, z₂)) n =
          walkSum z₁ m₁ + walkSum z₂ m₂ + walkSum z₃ m₁ := by
        have h1 : m₁ + (m₂ + m₁) = n := by omega
        have h2 : walkSum (combine (z₁, z₃, z₂)) (m₁ + (m₂ + m₁)) =
            walkSum z₁ m₁ + walkSum (e₂ (z₂, e_cast.symm z₃)) (m₂ + m₁) :=
          walkSum_split_add hm₁_le z₁ _ (m₂ + m₁)
        rw [h1] at h2
        rw [h2, walkSum_split_add hm₂_le z₂ (e_cast.symm z₃) m₁, hsum_cast z₃ m₁]
        ring
      refine ⟨fun j hj => ?_, fun j hj => ?_, ⟨by linarith, by linarith⟩⟩
      · have hj1 : j ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc] at hj ⊢; omega
        have hpos := hA j hj1
        rw [walkSum_split_le hm₁_le z₁ _ (Finset.mem_Icc.mp hj).2] at hpos
        exact hpos
      · have hj' := Finset.mem_Icc.mp hj
        have hidx : n - j ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
        have hpos := hA (n - j) hidx
        have hnj : m₁ + (m₂ + (m₁ - j)) = n - j := by omega
        have hsnj : walkSum (combine (z₁, z₃, z₂)) (n - j) =
            walkSum z₁ m₁ + walkSum z₂ m₂ + walkSum z₃ (m₁ - j) := by
          have h2 : walkSum (combine (z₁, z₃, z₂)) (m₁ + (m₂ + (m₁ - j))) =
              walkSum z₁ m₁ + walkSum (e₂ (z₂, e_cast.symm z₃)) (m₂ + (m₁ - j)) :=
            walkSum_split_add hm₁_le z₁ _ (m₂ + (m₁ - j))
          rw [hnj] at h2
          rw [h2, walkSum_split_add hm₂_le z₂ (e_cast.symm z₃) (m₁ - j), hsum_cast z₃ (m₁ - j)]
          ring
        rw [hsnj] at hpos
        rw [hsn] at hhi
        linarith
    set T : Set ((Fin m₁ → ℝ) × ((Fin m₁ → ℝ) × (Fin m₂ → ℝ))) :=
      {p | p.1 ∈ B₁ ∧ p.2.1 ∈ B₃ ∧
        walkSum p.2.2 m₂ ∈ Ico (y - x - walkSum p.1 m₁ - walkSum p.2.1 m₁)
          (y - x - walkSum p.1 m₁ - walkSum p.2.1 m₁ + 1)}
    have hT_meas : MeasurableSet T := by
      have hm_sum : Measurable (fun p : (Fin m₁ → ℝ) × ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) =>
          x + walkSum p.1 m₁ + walkSum p.2.1 m₁ + walkSum p.2.2 m₂) :=
        ((measurable_const.add ((measurable_walkSum m₁).comp measurable_fst)).add
          ((measurable_walkSum m₁).comp (measurable_fst.comp measurable_snd))).add
          ((measurable_walkSum m₂).comp (measurable_snd.comp measurable_snd))
      have hT_eq : T = (Prod.fst ⁻¹' B₁) ∩ ((Prod.fst ∘ Prod.snd) ⁻¹' B₃) ∩
          (fun p => x + walkSum p.1 m₁ + walkSum p.2.1 m₁ + walkSum p.2.2 m₂) ⁻¹' Ico y (y + 1) := by
        ext ⟨z₁, z₃, z₂⟩
        simp only [T, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, Function.comp_apply, mem_Ico]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, by linarith, by linarith⟩
      rw [hT_eq]
      exact ((hB₁_meas.preimage measurable_fst).inter
        (hB₃_meas.preimage (measurable_fst.comp measurable_snd))).inter
        (measurableSet_Ico.preimage hm_sum)
    have hprod_bound : ((stdWalkMeasure m₁).prod ((stdWalkMeasure m₁).prod (stdWalkMeasure m₂))) T ≤
        ENNReal.ofReal (6 * (x + 2) / Real.sqrt (m₁ : ℝ)) *
        (ENNReal.ofReal (6 * (y + 3) / Real.sqrt (m₁ : ℝ)) *
          ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ)))) := by
      rw [Measure.prod_apply hT_meas]
      have hinner : ∀ z₁ : Fin m₁ → ℝ,
          ((stdWalkMeasure m₁).prod (stdWalkMeasure m₂)) (Prod.mk z₁ ⁻¹' T) ≤
            B₁.indicator (fun _ =>
              ENNReal.ofReal (6 * (y + 3) / Real.sqrt (m₁ : ℝ)) *
                ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ)))) z₁ := by
        intro z₁
        by_cases hz₁ : z₁ ∈ B₁
        · rw [Set.indicator_of_mem hz₁]
          rw [Measure.prod_apply (hT_meas.preimage measurable_prodMk_left)]
          have hinner2 : ∀ z₃ : Fin m₁ → ℝ,
              stdWalkMeasure m₂ (Prod.mk z₃ ⁻¹' (Prod.mk z₁ ⁻¹' T)) ≤
                B₃.indicator (fun _ => ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ)))) z₃ := by
            intro z₃
            by_cases hz₃ : z₃ ∈ B₃
            · rw [Set.indicator_of_mem hz₃]
              have hsec : Prod.mk z₃ ⁻¹' (Prod.mk z₁ ⁻¹' T) =
                  (fun z₂ : Fin m₂ → ℝ => walkSum z₂ m₂) ⁻¹'
                    Ico (y - x - walkSum z₁ m₁ - walkSum z₃ m₁)
                      (y - x - walkSum z₁ m₁ - walkSum z₃ m₁ + 1) := by
                ext z₂; simp [T, hz₁, hz₃]
              rw [hsec]
              have hlaw := stdWalkSum_hasLaw (K := m₂) (k := m₂) le_rfl
              have hmap : stdWalkMeasure m₂ ((fun z₂ : Fin m₂ → ℝ => walkSum z₂ m₂) ⁻¹'
                  Ico (y - x - walkSum z₁ m₁ - walkSum z₃ m₁)
                    (y - x - walkSum z₁ m₁ - walkSum z₃ m₁ + 1)) =
                  gaussianReal 0 ((m₂ : ℝ≥0) / 2)
                    (Ico (y - x - walkSum z₁ m₁ - walkSum z₃ m₁)
                      (y - x - walkSum z₁ m₁ - walkSum z₃ m₁ + 1)) := by
                rw [← hlaw.map_eq, Measure.map_apply (measurable_walkSum m₂) measurableSet_Ico]
              rw [hmap]
              have hv_ne : ((m₂ : ℝ≥0) / 2) ≠ 0 :=
                div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)
              have hbd := gaussianReal_Ico_le hv_ne (y - x - walkSum z₁ m₁ - walkSum z₃ m₁) zero_le_one
              have hcoe : (2 * Real.pi * (((m₂ : ℝ≥0) / 2 : ℝ≥0) : ℝ)) = Real.pi * (m₂ : ℝ) := by
                simp; ring
              rw [hcoe] at hbd
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal hbd
            · rw [Set.indicator_of_notMem hz₃]
              have hemp : Prod.mk z₃ ⁻¹' (Prod.mk z₁ ⁻¹' T) = ∅ := by ext z₂; simp [T, hz₃]
              rw [hemp, measure_empty]
          calc ∫⁻ z₃, stdWalkMeasure m₂ (Prod.mk z₃ ⁻¹' (Prod.mk z₁ ⁻¹' T)) ∂(stdWalkMeasure m₁)
              ≤ ∫⁻ z₃, B₃.indicator (fun _ => ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ)))) z₃
                  ∂(stdWalkMeasure m₁) := lintegral_mono hinner2
            _ = ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ))) * stdWalkMeasure m₁ B₃ :=
                  lintegral_indicator_const hB₃_meas _
            _ ≤ ENNReal.ofReal (6 * (y + 3) / Real.sqrt (m₁ : ℝ)) *
                  ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ))) := by
                  rw [mul_comm]; gcongr
        · rw [Set.indicator_of_notMem hz₁]
          have hemp : Prod.mk z₁ ⁻¹' T = ∅ := by ext ⟨z₃, z₂⟩; simp [T, hz₁]
          rw [hemp, measure_empty]
      calc ∫⁻ z₁, ((stdWalkMeasure m₁).prod (stdWalkMeasure m₂)) (Prod.mk z₁ ⁻¹' T) ∂(stdWalkMeasure m₁)
          ≤ ∫⁻ z₁, B₁.indicator (fun _ =>
              ENNReal.ofReal (6 * (y + 3) / Real.sqrt (m₁ : ℝ)) *
                ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ)))) z₁ ∂(stdWalkMeasure m₁) :=
              lintegral_mono hinner
        _ = (ENNReal.ofReal (6 * (y + 3) / Real.sqrt (m₁ : ℝ)) *
              ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ)))) * stdWalkMeasure m₁ B₁ :=
              lintegral_indicator_const hB₁_meas _
        _ ≤ ENNReal.ofReal (6 * (x + 2) / Real.sqrt (m₁ : ℝ)) *
              (ENNReal.ofReal (6 * (y + 3) / Real.sqrt (m₁ : ℝ)) *
                ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ)))) := by
              rw [mul_comm]
              gcongr
              exact discrete_walk_survival_bound m₁ hm₁_pos x hx
    calc stdWalkMeasure n S_tgt
        = ((stdWalkMeasure m₁).prod ((stdWalkMeasure m₁).prod (stdWalkMeasure m₂)))
            (combine ⁻¹' S_tgt) := (hmp_comb.measure_preimage hmeas_S.nullMeasurableSet).symm
      _ ≤ ((stdWalkMeasure m₁).prod ((stdWalkMeasure m₁).prod (stdWalkMeasure m₂))) T :=
            measure_mono hpre_comb
      _ ≤ ENNReal.ofReal (6 * (x + 2) / Real.sqrt (m₁ : ℝ)) *
            (ENNReal.ofReal (6 * (y + 3) / Real.sqrt (m₁ : ℝ)) *
              ENNReal.ofReal (1 / Real.sqrt (Real.pi * (m₂ : ℝ)))) := hprod_bound
      _ = ENNReal.ofReal ((6 * (x + 2) / Real.sqrt (m₁ : ℝ)) *
            ((6 * (y + 3) / Real.sqrt (m₁ : ℝ)) * (1 / Real.sqrt (Real.pi * (m₂ : ℝ))))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (180 * (x + 2) * (y + 3) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
            apply ENNReal.ofReal_le_ofReal
            have hm1r : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
            have hm2r : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
            have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hsimp : (6 * (x + 2) / Real.sqrt (m₁ : ℝ)) *
                ((6 * (y + 3) / Real.sqrt (m₁ : ℝ)) * (1 / Real.sqrt (Real.pi * (m₂ : ℝ)))) =
                36 * (x + 2) * (y + 3) / ((m₁ : ℝ) * Real.sqrt (Real.pi * (m₂ : ℝ))) := by
              have hsq : Real.sqrt (m₁ : ℝ) * Real.sqrt (m₁ : ℝ) = (m₁ : ℝ) := Real.mul_self_sqrt hm1r.le
              field_simp [(Real.sqrt_pos.mpr hm1r).ne', (Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * (m₂ : ℝ))).ne']
              rw [Real.sq_sqrt hm1r.le]; ring
            rw [hsimp]
            have hm1_ge : (n : ℝ) / 5 ≤ (m₁ : ℝ) := by
              have hnat : n ≤ 5 * m₁ := by omega
              have hcast : (n : ℝ) ≤ 5 * (m₁ : ℝ) := by exact_mod_cast hnat
              linarith
            have hm2_ge : (n : ℝ) / 3 ≤ (m₂ : ℝ) := by
              have hnat : n ≤ 3 * m₂ := by omega
              have hcast : (n : ℝ) ≤ 3 * (m₂ : ℝ) := by exact_mod_cast hnat
              linarith
            have hrt_ge : Real.sqrt (n : ℝ) ≤ Real.sqrt (Real.pi * (m₂ : ℝ)) := by
              apply Real.sqrt_le_sqrt
              nlinarith [Real.pi_gt_three]
            have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hnr.le (by norm_num)]; norm_num
            have hden : (n : ℝ) ^ (3 / 2 : ℝ) ≤ 5 * ((m₁ : ℝ) * Real.sqrt (Real.pi * (m₂ : ℝ))) := by
              rw [hn32, ← mul_assoc]
              have h1 : (n : ℝ) ≤ 5 * (m₁ : ℝ) := by linarith
              exact mul_le_mul h1 hrt_ge (Real.sqrt_nonneg _) (by positivity)
            rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hnr _)]
            have hfac_nn : 0 ≤ (x + 2) * (y + 3) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hden hfac_nn]

/-- Cyclic shift permutation `j ↦ (j + r) mod k` on `Fin k`. -/
def cyclicShiftPerm (k : ℕ) (r : Fin k) : Equiv.Perm (Fin k) where
  toFun j := ⟨(j.val + r.val) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 r))⟩
  invFun j := ⟨(j.val + (k - r.val)) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 r))⟩
  left_inv j := by
    apply Fin.ext; dsimp
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 r)
    rw [Nat.mod_add_mod]
    have h1 : j.val + r.val + (k - r.val) = j.val + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv j := by
    apply Fin.ext; dsimp
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 r)
    rw [Nat.mod_add_mod]
    have h1 : j.val + (k - r.val) + r.val = j.val + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

lemma walkSum_cyclicShift {k : ℕ} (r : Fin k) (z : Fin k → ℝ) {m : ℕ} (hm : m ≤ k) :
    walkSum (fun j => z (cyclicShiftPerm k r j)) m =
      if m ≤ k - r.val then walkSum z (r.val + m) - walkSum z r.val
      else walkSum z k - walkSum z r.val + walkSum z (m + r.val - k) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 r)
  have hperm_sum : ∀ f : Fin k → ℝ, ∑ j : Fin k, f (cyclicShiftPerm k r j) = ∑ i : Fin k, f i :=
    fun f => Fintype.sum_equiv (cyclicShiftPerm k r) _ _ fun _ => rfl
  unfold walkSum
  have hrew : ∑ j : Fin k, (if j.val < m then z (cyclicShiftPerm k r j) else 0) =
      ∑ i : Fin k, (if ((cyclicShiftPerm k r).symm i).val < m then z i else 0) := by
    have h := Fintype.sum_equiv (cyclicShiftPerm k r)
      (fun j : Fin k => if j.val < m then z (cyclicShiftPerm k r j) else 0)
      (fun i : Fin k => if ((cyclicShiftPerm k r).symm i).val < m then z i else 0)
      (fun j => by simp)
    exact h
  rw [hrew]
  split_ifs with hle
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinv : ((cyclicShiftPerm k r).symm i).val =
        if r.val ≤ i.val then i.val - r.val else i.val + k - r.val := by
      change (i.val + (k - r.val)) % k = _
      by_cases hi : r.val ≤ i.val
      · have h1 : i.val + (k - r.val) = (i.val - r.val) + k := by omega
        simp [hi, h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - r.val < k)]
      · have h1 : i.val + (k - r.val) = i.val + k - r.val := by omega
        simp [hi, h1, Nat.mod_eq_of_lt (by omega : i.val + k - r.val < k)]
    rw [hinv]
    by_cases hi : r.val ≤ i.val
    · have h1 : i.val - r.val < m ↔ i.val < r.val + m := by omega
      have hnot : ¬ (i.val < r.val) := by omega
      simp [hi, h1, hnot]
    · have hnot : ¬ (i.val + k - r.val < m) := by omega
      have h1 : i.val < r.val := by omega
      have h2 : i.val < r.val + m := by omega
      simp [hi, hnot, h1, h2]
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinv : ((cyclicShiftPerm k r).symm i).val =
        if r.val ≤ i.val then i.val - r.val else i.val + k - r.val := by
      change (i.val + (k - r.val)) % k = _
      by_cases hi : r.val ≤ i.val
      · have h1 : i.val + (k - r.val) = (i.val - r.val) + k := by omega
        simp [hi, h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - r.val < k)]
      · have h1 : i.val + (k - r.val) = i.val + k - r.val := by omega
        simp [hi, h1, Nat.mod_eq_of_lt (by omega : i.val + k - r.val < k)]
    rw [hinv]
    by_cases hi : r.val ≤ i.val
    · have h1 : i.val - r.val < m := by omega
      have h2 : i.val < k := i.isLt
      have h3 : ¬ (i.val < r.val) := by omega
      have h4 : ¬ (i.val < m + r.val - k) := by omega
      simp [hi, h1, h2, h3, h4]
    · have h1 : i.val + k - r.val < m ↔ i.val < m + r.val - k := by omega
      have h2 : i.val < k := i.isLt
      have h3 : i.val < r.val := by omega
      simp [hi, h1, h2, h3]

/-- **Deterministic Cyclic-Shift Positivity Lemma:**
For every `k ≥ 1` and `z : Fin k → ℝ` with `walkSum z k > 0`, there exists a cyclic shift `r : Fin k`
(namely the rightmost global minimizer of `j ↦ walkSum z j` on `Fin k`) whose partial sums are ALL
strictly positive for `m ∈ [1, k]`. -/
theorem cyclic_shift_strict_pos_exists {k : ℕ} (hk : 1 ≤ k) (z : Fin k → ℝ)
    (hpos : 0 < walkSum z k) :
    ∃ r : Fin k, ∀ m ∈ Finset.Icc 1 k, 0 < walkSum (fun j => z (cyclicShiftPerm k r j)) m := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set minVal : ℝ := Finset.univ.inf' hne (fun j : Fin k => walkSum z j.val)
  have hex_min : ∃ j : Fin k, walkSum z j.val = minVal := by
    rcases Finset.exists_mem_eq_inf' hne (fun j : Fin k => walkSum z j.val) with ⟨j, _, hj⟩
    exact ⟨j, hj.symm⟩
  set mins : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => walkSum z j.val = minVal)
  have hmins_ne : mins.Nonempty := by
    rcases hex_min with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  set r : Fin k := mins.max' hmins_ne
  have hr_mem : r ∈ mins := Finset.max'_mem mins hmins_ne
  have hr_eq : walkSum z r.val = minVal := (Finset.mem_filter.mp hr_mem).2
  have hr_le : ∀ j : Fin k, walkSum z r.val ≤ walkSum z j.val := by
    intro j; rw [hr_eq]; exact Finset.inf'_le (fun i : Fin k => walkSum z i.val) (Finset.mem_univ j)
  have hr_gt : ∀ j : Fin k, r.val < j.val → walkSum z r.val < walkSum z j.val := by
    intro j hj
    have hle := hr_le j
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hj_mem : j ∈ mins := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hr_eq⟩
      have hj_le : j ≤ r := Finset.le_max' mins j hj_mem
      have : j.val ≤ r.val := hj_le
      omega
  refine ⟨r, fun m hm => ?_⟩
  have hm' := Finset.mem_Icc.mp hm
  rw [walkSum_cyclicShift r z hm'.2]
  split_ifs with hle
  · rcases lt_or_eq_of_le hle with hlt | heq
    · have hlt_k : r.val + m < k := by omega
      have := hr_gt ⟨r.val + m, hlt_k⟩ (by dsimp; omega)
      linarith
    · have heq_k : r.val + m = k := by omega
      rw [heq_k]
      have h0 := hr_le ⟨0, by omega⟩
      rw [walkSum_zero] at h0
      linarith
  · have hlt_k : m + r.val - k < k := by omega
    have hle_i := hr_le ⟨m + r.val - k, hlt_k⟩
    linarith

/-- **Discrete Excursion Lower Bound (`discrete_excursion_lower_bound`):**
For every `k ≥ 1`,
`E_0[1_{∀ m ∈ [1, k], S_m > 0} exp(-2 S_k)] ≥ exp(-3) / (√π k^{3/2})`. -/
theorem discrete_excursion_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    ENNReal.ofReal (Real.exp (-3) / (Real.sqrt Real.pi * (k : ℝ) ^ (3 / 2 : ℝ))) ≤
      ∫⁻ z, ({z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m}).indicator
        (fun z => ENNReal.ofReal (Real.exp (-2 * walkSum z k))) z ∂(stdWalkMeasure k) := by
  set PosSet : Set (Fin k → ℝ) := {z | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m}
  set E : Set (Fin k → ℝ) := PosSet ∩ {z | walkSum z k ∈ Ioc 0 1}
  have hPos_meas : MeasurableSet PosSet := by
    have hEq : PosSet = {z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < (0 : ℝ) + walkSum z m} := by
      ext z; simp [PosSet]
    rw [hEq]
    exact measurableSet_all_pos k 0
  have hE_meas : MeasurableSet E :=
    hPos_meas.inter (measurableSet_Ioc.preimage (measurable_walkSum k))
  -- Lower bound integrand by `exp(-2) * 1_E`
  have hstep1 : ENNReal.ofReal (Real.exp (-2)) * stdWalkMeasure k E ≤
      ∫⁻ z, PosSet.indicator (fun z => ENNReal.ofReal (Real.exp (-2 * walkSum z k))) z
        ∂(stdWalkMeasure k) := by
    rw [← lintegral_indicator_const hE_meas]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz.1]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hz.2.2]))
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  -- By cyclic shift invariance, `k * P(E) ≥ P(S_k ∈ (0, 1])`
  have hcyc : stdWalkMeasure k {z | walkSum z k ∈ Ioc 0 1} ≤
      (k : ℝ≥0∞) * stdWalkMeasure k E := by
    have hcover : {z : Fin k → ℝ | walkSum z k ∈ Ioc 0 1} ⊆
        ⋃ r : Fin k, (fun z => fun j => z (cyclicShiftPerm k r j)) ⁻¹' E := by
      intro z hz
      rcases cyclic_shift_strict_pos_exists hk z hz.1 with ⟨r, hr⟩
      refine mem_iUnion.mpr ⟨r, hr, ?_⟩
      have hsum_k : walkSum (fun j => z (cyclicShiftPerm k r j)) k = walkSum z k := by
        rw [walkSum_eq_sum, walkSum_eq_sum]
        exact Fintype.sum_equiv (cyclicShiftPerm k r) _ _ fun _ => rfl
      change walkSum (fun j => z (cyclicShiftPerm k r j)) k ∈ Ioc 0 1
      rw [hsum_k]; exact hz
    calc stdWalkMeasure k {z | walkSum z k ∈ Ioc 0 1}
        ≤ stdWalkMeasure k (⋃ r : Fin k, (fun z => fun j => z (cyclicShiftPerm k r j)) ⁻¹' E) :=
            measure_mono hcover
      _ ≤ ∑ r : Fin k, stdWalkMeasure k ((fun z => fun j => z (cyclicShiftPerm k r j)) ⁻¹' E) :=
            measure_iUnion_fintype_le _ _
      _ = ∑ _r : Fin k, stdWalkMeasure k E := by
            refine Finset.sum_congr rfl fun r _ => ?_
            exact (stdWalkMeasure_map_perm (cyclicShiftPerm k r)).measure_preimage hE_meas.nullMeasurableSet
      _ = (k : ℝ≥0∞) * stdWalkMeasure k E := by simp
  -- Lower bound `P(S_k ∈ (0, 1]) ≥ exp(-1) / √(π k)`
  have hSk_lb : ENNReal.ofReal (Real.exp (-1) / Real.sqrt (Real.pi * (k : ℝ))) ≤
      stdWalkMeasure k {z | walkSum z k ∈ Ioc 0 1} := by
    have hlaw := stdWalkSum_hasLaw (K := k) (k := k) le_rfl
    have hmap : stdWalkMeasure k {z | walkSum z k ∈ Ioc 0 1} =
        gaussianReal 0 ((k : ℝ≥0) / 2) (Ioc 0 1) := by
      rw [← hlaw.map_eq, Measure.map_apply (measurable_walkSum k) measurableSet_Ioc]; rfl
    rw [hmap]
    have hv_ne : ((k : ℝ≥0) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)
    rw [gaussianReal_apply_eq_integral 0 hv_ne]
    apply ENNReal.ofReal_le_ofReal
    have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
        Real.exp (-1) / Real.sqrt (Real.pi * (k : ℝ)) ≤ gaussianPDFReal 0 ((k : ℝ≥0) / 2) t := by
      intro t ht
      rw [gaussianPDFReal_def]
      have hcoe : (2 * Real.pi * (((k : ℝ≥0) / 2 : ℝ≥0) : ℝ)) = Real.pi * (k : ℝ) := by simp; ring
      have hcoe2 : (2 * (((k : ℝ≥0) / 2 : ℝ≥0) : ℝ)) = (k : ℝ) := by simp; ring
      rw [hcoe, hcoe2, div_eq_mul_inv, mul_comm (Real.exp (-1)) _]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have htsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hdiv : t ^ 2 / (k : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have : -(t - 0) ^ 2 / (k : ℝ) = -(t ^ 2 / (k : ℝ)) := by ring
      rw [this]; linarith
    have hm := setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_gaussianPDFReal 0 _).integrableOn measurableSet_Ioc hpt
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by norm_num)] at hm
    simpa using hm
  have hE_lb : ENNReal.ofReal (Real.exp (-1) / (Real.sqrt Real.pi * (k : ℝ) ^ (3 / 2 : ℝ))) ≤
      stdWalkMeasure k E := by
    have hk_ne : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    rw [show ENNReal.ofReal (Real.exp (-1) / (Real.sqrt Real.pi * (k : ℝ) ^ (3 / 2 : ℝ))) =
        ENNReal.ofReal (Real.exp (-1) / Real.sqrt (Real.pi * (k : ℝ))) / (k : ℝ≥0∞) by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hk_pos]
      congr 1
      have hrt : Real.sqrt (Real.pi * (k : ℝ)) = Real.sqrt Real.pi * Real.sqrt (k : ℝ) :=
        Real.sqrt_mul Real.pi_pos.le _
      have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (k : ℝ) * (k : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_one_add' hk_pos.le (by norm_num)]; norm_num
      rw [hrt, hk32, div_div]; ring]
    exact (ENNReal.div_le_iff hk_ne hk_top).mpr (le_trans hSk_lb (by rw [mul_comm]; exact hcyc))
  refine le_trans ?_ hstep1
  calc ENNReal.ofReal (Real.exp (-3) / (Real.sqrt Real.pi * (k : ℝ) ^ (3 / 2 : ℝ)))
      = ENNReal.ofReal (Real.exp (-2)) *
          ENNReal.ofReal (Real.exp (-1) / (Real.sqrt Real.pi * (k : ℝ) ^ (3 / 2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1
          have : Real.exp (-2) * Real.exp (-1) = Real.exp (-3) := by rw [← Real.exp_add]; norm_num
          rw [mul_div_assoc', this]
    _ ≤ ENNReal.ofReal (Real.exp (-2)) * stdWalkMeasure k E := by gcongr

/-- Concrete non-vacuity witness for `DiscreteBallotCore`: at `k = 1`, the survival, local ballot,
and cyclic-shift excursion lower bounds hold concretely. -/
example :
    stdWalkMeasure 1 {z | ∀ j ∈ Finset.Icc 1 1, 0 < (0 : ℝ) + walkSum z j} ≤
      ENNReal.ofReal (6 * ((0 : ℝ) + 2) / Real.sqrt (1 : ℝ))
    ∧ ENNReal.ofReal (Real.exp (-3) / (Real.sqrt Real.pi * (1 : ℝ) ^ (3 / 2 : ℝ))) ≤
      ∫⁻ z, ({z : Fin 1 → ℝ | ∀ m ∈ Finset.Icc 1 1, 0 < walkSum z m}).indicator
        (fun z => ENNReal.ofReal (Real.exp (-2 * walkSum z 1))) z ∂(stdWalkMeasure 1) :=
  ⟨discrete_walk_survival_bound 1 le_rfl 0 le_rfl, discrete_excursion_lower_bound le_rfl⟩

end BallotBessel.ProbEngine
