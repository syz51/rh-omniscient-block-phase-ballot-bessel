/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.ThreeHalvesConvolution

set_option autoImplicit false

/-!
# Discrete-Step Pre-Maximum Conditional Second-Moment Bound (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) discrete counterpart to Williams' 3D Bessel decomposition for
`785` Thm. 2B:

1. `discrete_premax_pair_bound`: 3-segment Fubini factorization for any `0 ≤ a ≤ b ≤ k`;
2. `discrete_premax_cond_second_moment_le`: for EVERY `k_* ≥ 1`,
   `E[(∑_{j=0}^{k_*} exp((S_j - j) - (S_{k_*} - k_*)))² | ∀ j < k_*, S_j - j < S_{k_*} - k_*] ≤ C_pre`
   with an explicit absolute constant `C_pre = 10^19` independent of `k_*`.
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-- Single-pair excursion expectation bound for `0 ≤ a ≤ b ≤ k`:
`E_0[1_{∀ m ∈ [1, k], S_m > 0} exp(-S_a - S_b - 2 S_k)] ≤ 2 * 35000^3 * (a+1)^{-3/2} (b-a+1)^{-3/2} (k-b+1)^{-3/2}`. -/
lemma discrete_premax_pair_bound {k a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    ∫⁻ z, ({z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m}).indicator
        (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b - 2 * walkSum z k))) z
      ∂(stdWalkMeasure k) ≤
      ENNReal.ofReal (2 * (35000 : ℝ) ^ 3 *
        (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
        (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
        (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
  have hak : a ≤ k := le_trans hab hbk
  have hba_le : b - a ≤ k - a := by omega
  have hrem : (k - a) - (b - a) = k - b := by omega
  set e₁ := splitMeasEquiv (K := k) (k := a) hak
  set e₂ := splitMeasEquiv (K := k - a) (k := b - a) hba_le
  set ec : (Fin ((k - a) - (b - a)) → ℝ) ≃ᵐ (Fin (k - b) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (k - b) => ℝ) (finCongr hrem)
  have hmp₁ := stdWalkMeasure_split_mp (K := k) (k := a) hak
  have hmp₂ := stdWalkMeasure_split_mp (K := k - a) (k := b - a) hba_le
  have hmp_c : MeasurePreserving ec (stdWalkMeasure ((k - a) - (b - a))) (stdWalkMeasure (k - b)) := by
    unfold ec stdWalkMeasure walkMeasure
    exact measurePreserving_piCongrLeft (fun _ : Fin (k - b) => gaussianReal 0 (1 / 2 : ℝ≥0)) (finCongr hrem)
  set comb : (Fin a → ℝ) × ((Fin (b - a) → ℝ) × (Fin (k - b) → ℝ)) → (Fin k → ℝ) :=
    fun p => e₁ (p.1, e₂ (p.2.1, ec.symm p.2.2))
  have hmp_comb : MeasurePreserving comb
      ((stdWalkMeasure a).prod ((stdWalkMeasure (b - a)).prod (stdWalkMeasure (k - b))))
      (stdWalkMeasure k) :=
    hmp₁.comp ((MeasurePreserving.id _).prod (hmp₂.comp ((MeasurePreserving.id _).prod hmp_c.symm)))
  have hsum_ec : ∀ (z₃ : Fin (k - b) → ℝ) (j : ℕ), walkSum (ec.symm z₃) j = walkSum z₃ j := by
    intro z₃ j; unfold walkSum
    refine Fintype.sum_equiv (finCongr hrem) _ _ fun i => ?_
    have hv : ec.symm z₃ i = z₃ (finCongr hrem i) := by
      change (Equiv.piCongrLeft (fun _ : Fin (k - b) => ℝ) (finCongr hrem)).symm z₃ i = _
      simp [Equiv.piCongrLeft_symm_apply]
    rw [hv]; simp
  set PosK : Set (Fin k → ℝ) := {z | ∀ m ∈ Finset.Icc 1 k, 0 < walkSum z m}
  have hPosK_meas : MeasurableSet PosK := by
    have heq : PosK = {z : Fin k → ℝ | ∀ m ∈ Finset.Icc 1 k, 0 < (0 : ℝ) + walkSum z m} := by
      ext z; simp [PosK]
    rw [heq]; exact measurableSet_all_pos k 0
  set F : (Fin k → ℝ) → ℝ≥0∞ := PosK.indicator
    (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b - 2 * walkSum z k)))
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_walkSum a).neg.sub (measurable_walkSum b)).sub
        (measurable_const.mul (measurable_walkSum k))))).indicator hPosK_meas
  rw [← hmp_comb.lintegral_comp_emb
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) ec.symm).trans e₂)).trans e₁).measurableEmbedding F]
  rw [lintegral_prod (f := fun p => F (comb p)) (hF_meas.comp hmp_comb.measurable).aemeasurable]
  -- Pointwise bound by factored indicators on the 3 segments
  have hpt3 : ∀ (z₁ : Fin a → ℝ) (z₂ : Fin (b - a) → ℝ) (z₃ : Fin (k - b) → ℝ),
      F (comb (z₁, z₂, z₃)) ≤
        ({w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j}).indicator
          (fun w => ENNReal.ofReal (Real.exp (-walkSum w a)) *
            ({v : Fin (b - a) → ℝ | ∀ j ∈ Finset.Icc 1 (b - a), 0 < walkSum w a + walkSum v j}).indicator
              (fun v => ENNReal.ofReal (Real.exp (-(walkSum w a + walkSum v (b - a)))) *
                ({u : Fin (k - b) → ℝ | ∀ j ∈ Finset.Icc 1 (k - b),
                    0 < (walkSum w a + walkSum v (b - a)) + walkSum u j}).indicator
                  (fun u => ENNReal.ofReal (Real.exp (-((walkSum w a + walkSum v (b - a)) + walkSum u (k - b))) *
                    (((walkSum w a + walkSum v (b - a)) + walkSum u (k - b)) + 2))) z₃) z₂) z₁ := by
    intro z₁ z₂ z₃
    by_cases hz : comb (z₁, z₂, z₃) ∈ PosK
    · have h1 : z₁ ∈ {w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j} := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hpos := hz j (Finset.mem_Icc.mpr ⟨hj'.1, le_trans hj'.2 hak⟩)
        rw [walkSum_split_le hak z₁ _ hj'.2] at hpos
        linarith
      have h2 : z₂ ∈ {v : Fin (b - a) → ℝ | ∀ j ∈ Finset.Icc 1 (b - a), 0 < walkSum z₁ a + walkSum v j} := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hpos := hz (a + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [walkSum_split_add hak z₁ _ j, walkSum_split_le hba_le z₂ _ hj'.2] at hpos
        exact hpos
      have h3 : z₃ ∈ {u : Fin (k - b) → ℝ | ∀ j ∈ Finset.Icc 1 (k - b),
          0 < (walkSum z₁ a + walkSum z₂ (b - a)) + walkSum u j} := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hpos := hz (a + ((b - a) + j)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [walkSum_split_add hak z₁ _ ((b - a) + j),
          walkSum_split_add hba_le z₂ (ec.symm z₃) j, hsum_ec z₃ j] at hpos
        linarith
      dsimp only [F]
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3]
      have hsa : walkSum (comb (z₁, z₂, z₃)) a = walkSum z₁ a := walkSum_split_le hak z₁ _ le_rfl
      have hsb : walkSum (comb (z₁, z₂, z₃)) b = walkSum z₁ a + walkSum z₂ (b - a) := by
        have hb_eq : b = a + (b - a) := by omega
        rw [congrArg (walkSum (comb (z₁, z₂, z₃))) hb_eq,
          walkSum_split_add hak z₁ _ (b - a), walkSum_split_le hba_le z₂ _ le_rfl]
      have hsk : walkSum (comb (z₁, z₂, z₃)) k =
          (walkSum z₁ a + walkSum z₂ (b - a)) + walkSum z₃ (k - b) := by
        have hk_eq : k = a + ((b - a) + (k - b)) := by omega
        rw [congrArg (walkSum (comb (z₁, z₂, z₃))) hk_eq,
          walkSum_split_add hak z₁ _ ((b - a) + (k - b)),
          walkSum_split_add hba_le z₂ (ec.symm z₃) (k - b), hsum_ec z₃ (k - b)]
        ring
      have hsk_nn : 0 ≤ walkSum (comb (z₁, z₂, z₃)) k := by
        by_cases hk0 : k = 0
        · subst hk0; simp [walkSum_zero]
        · exact (hz k (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).le
      rw [hsa, hsb, hsk]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      set S₁ := walkSum z₁ a
      set S₂ := S₁ + walkSum z₂ (b - a)
      set S₃ := S₂ + walkSum z₃ (k - b)
      have hexp_le : Real.exp (-S₁ - S₂ - 2 * S₃) ≤ Real.exp (-S₁) * (Real.exp (-S₂) * Real.exp (-S₃)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have : 0 ≤ S₃ := by simpa [S₃, S₂, S₁, hsk] using hsk_nn
        linarith
      have h1le : (1 : ℝ) ≤ S₃ + 2 := by
        have : 0 ≤ S₃ := by simpa [S₃, S₂, S₁, hsk] using hsk_nn
        linarith
      calc Real.exp (-S₁ - S₂ - 2 * S₃)
          ≤ Real.exp (-S₁) * (Real.exp (-S₂) * Real.exp (-S₃)) := hexp_le
        _ ≤ Real.exp (-S₁) * (Real.exp (-S₂) * (Real.exp (-S₃) * (S₃ + 2))) := by
            have hnn : 0 ≤ Real.exp (-S₁) * (Real.exp (-S₂) * Real.exp (-S₃)) := by positivity
            nlinarith
    · dsimp only [F]; rw [Set.indicator_of_notMem hz]; exact bot_le
  -- Integrate successively over `z₃`, `z₂`, `z₁` using `excursion_weighted_step_bound`
  have hstep_z1 : ∀ z₁ : Fin a → ℝ,
      ∫⁻ q, F (comb (z₁, q)) ∂((stdWalkMeasure (b - a)).prod (stdWalkMeasure (k - b))) ≤
        ({w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j}).indicator
          (fun w => ENNReal.ofReal (Real.exp (-((0 : ℝ) + walkSum w a)) * ((0 : ℝ) + walkSum w a + 2))) z₁ *
          ENNReal.ofReal (35000 ^ 2 * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    intro z₁
    have hmeas_q : Measurable (fun q : (Fin (b - a) → ℝ) × (Fin (k - b) → ℝ) => F (comb (z₁, q))) :=
      (hF_meas.comp hmp_comb.measurable).comp measurable_prodMk_left
    rw [lintegral_prod _ hmeas_q.aemeasurable]
    by_cases hz₁ : z₁ ∈ {w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j}
    · rw [Set.indicator_of_mem hz₁]
      have hx₁_nn : 0 ≤ walkSum z₁ a := by
        by_cases ha0 : a = 0
        · subst ha0; simp [walkSum_zero]
        · have := hz₁ a (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩); linarith
      have hinner_z2 : ∀ z₂ : Fin (b - a) → ℝ,
          ∫⁻ z₃, F (comb (z₁, z₂, z₃)) ∂(stdWalkMeasure (k - b)) ≤
            ENNReal.ofReal (Real.exp (-walkSum z₁ a)) *
              (({v : Fin (b - a) → ℝ | ∀ j ∈ Finset.Icc 1 (b - a), 0 < walkSum z₁ a + walkSum v j}).indicator
                (fun v => ENNReal.ofReal (Real.exp (-(walkSum z₁ a + walkSum v (b - a))) *
                  (walkSum z₁ a + walkSum v (b - a) + 2))) z₂ *
                ENNReal.ofReal (35000 * (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)) := by
        intro z₂
        by_cases hz₂ : z₂ ∈ {v : Fin (b - a) → ℝ | ∀ j ∈ Finset.Icc 1 (b - a), 0 < walkSum z₁ a + walkSum v j}
        · rw [Set.indicator_of_mem hz₂]
          have hx₂_nn : 0 ≤ walkSum z₁ a + walkSum z₂ (b - a) := by
            by_cases hba0 : b - a = 0
            · have h0 : walkSum z₂ (b - a) = 0 := by rw [congrArg (walkSum z₂) hba0, walkSum_zero]
              linarith
            · exact (hz₂ (b - a) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).le
          have hle_z3 : ∀ z₃, F (comb (z₁, z₂, z₃)) ≤
              (ENNReal.ofReal (Real.exp (-walkSum z₁ a)) *
                ENNReal.ofReal (Real.exp (-(walkSum z₁ a + walkSum z₂ (b - a))))) *
              ({u : Fin (k - b) → ℝ | ∀ j ∈ Finset.Icc 1 (k - b),
                  0 < (walkSum z₁ a + walkSum z₂ (b - a)) + walkSum u j}).indicator
                (fun u => ENNReal.ofReal (Real.exp (-((walkSum z₁ a + walkSum z₂ (b - a)) + walkSum u (k - b))) *
                  (((walkSum z₁ a + walkSum z₂ (b - a)) + walkSum u (k - b)) + 2))) z₃ := by
            intro z₃
            have h := hpt3 z₁ z₂ z₃
            rw [Set.indicator_of_mem hz₁, Set.indicator_of_mem hz₂] at h
            simpa [mul_assoc] using h
          have hmeas_z3 : Measurable (fun u : Fin (k - b) → ℝ =>
              ({u : Fin (k - b) → ℝ | ∀ j ∈ Finset.Icc 1 (k - b),
                  0 < (walkSum z₁ a + walkSum z₂ (b - a)) + walkSum u j}).indicator
                (fun u => ENNReal.ofReal (Real.exp (-((walkSum z₁ a + walkSum z₂ (b - a)) + walkSum u (k - b))) *
                  (((walkSum z₁ a + walkSum z₂ (b - a)) + walkSum u (k - b)) + 2))) u) :=
            (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
              (measurable_const.add (measurable_walkSum (k - b))).neg).mul
              ((measurable_const.add (measurable_walkSum (k - b))).add measurable_const))).indicator
              (measurableSet_all_pos (k - b) (walkSum z₁ a + walkSum z₂ (b - a)))
          calc ∫⁻ z₃, F (comb (z₁, z₂, z₃)) ∂(stdWalkMeasure (k - b))
              ≤ (ENNReal.ofReal (Real.exp (-walkSum z₁ a)) *
                  ENNReal.ofReal (Real.exp (-(walkSum z₁ a + walkSum z₂ (b - a))))) *
                ∫⁻ z₃, ({u : Fin (k - b) → ℝ | ∀ j ∈ Finset.Icc 1 (k - b),
                    0 < (walkSum z₁ a + walkSum z₂ (b - a)) + walkSum u j}).indicator
                  (fun u => ENNReal.ofReal (Real.exp (-((walkSum z₁ a + walkSum z₂ (b - a)) + walkSum u (k - b))) *
                    (((walkSum z₁ a + walkSum z₂ (b - a)) + walkSum u (k - b)) + 2))) z₃
                  ∂(stdWalkMeasure (k - b)) := by
                rw [← lintegral_const_mul _ hmeas_z3]; exact lintegral_mono hle_z3
            _ ≤ (ENNReal.ofReal (Real.exp (-walkSum z₁ a)) *
                  ENNReal.ofReal (Real.exp (-(walkSum z₁ a + walkSum z₂ (b - a))))) *
                ENNReal.ofReal (35000 * (walkSum z₁ a + walkSum z₂ (b - a) + 2) /
                  (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
                gcongr; exact excursion_weighted_step_bound (k - b) hx₂_nn
            _ = ENNReal.ofReal (Real.exp (-walkSum z₁ a)) *
                  (ENNReal.ofReal (Real.exp (-(walkSum z₁ a + walkSum z₂ (b - a))) *
                    (walkSum z₁ a + walkSum z₂ (b - a) + 2)) *
                  ENNReal.ofReal (35000 * (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)) := by
                rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
                  ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (by linarith))]
                congr 2; rw [div_eq_mul_inv]; ring
        · rw [Set.indicator_of_notMem hz₂, zero_mul, mul_zero]
          have h0 : ∀ z₃, F (comb (z₁, z₂, z₃)) = 0 := fun z₃ => by
            have h := hpt3 z₁ z₂ z₃
            rw [Set.indicator_of_mem hz₁, Set.indicator_of_notMem hz₂, mul_zero] at h
            exact le_antisymm h bot_le
          simp_rw [h0]; simp
      have hmeas_z2 : Measurable (fun v : Fin (b - a) → ℝ =>
          ({v : Fin (b - a) → ℝ | ∀ j ∈ Finset.Icc 1 (b - a), 0 < walkSum z₁ a + walkSum v j}).indicator
            (fun v => ENNReal.ofReal (Real.exp (-(walkSum z₁ a + walkSum v (b - a))) *
              (walkSum z₁ a + walkSum v (b - a) + 2))) v) :=
        (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
          (measurable_const.add (measurable_walkSum (b - a))).neg).mul
          ((measurable_const.add (measurable_walkSum (b - a))).add measurable_const))).indicator
          (measurableSet_all_pos (b - a) (walkSum z₁ a))
      calc ∫⁻ z₂, (∫⁻ z₃, F (comb (z₁, z₂, z₃)) ∂(stdWalkMeasure (k - b))) ∂(stdWalkMeasure (b - a))
          ≤ ∫⁻ z₂, ENNReal.ofReal (Real.exp (-walkSum z₁ a)) *
              (({v : Fin (b - a) → ℝ | ∀ j ∈ Finset.Icc 1 (b - a), 0 < walkSum z₁ a + walkSum v j}).indicator
                (fun v => ENNReal.ofReal (Real.exp (-(walkSum z₁ a + walkSum v (b - a))) *
                  (walkSum z₁ a + walkSum v (b - a) + 2))) z₂ *
                ENNReal.ofReal (35000 * (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹))
              ∂(stdWalkMeasure (b - a)) := lintegral_mono hinner_z2
        _ = ENNReal.ofReal (Real.exp (-walkSum z₁ a)) *
              (ENNReal.ofReal (35000 * (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
                ∫⁻ z₂, ({v : Fin (b - a) → ℝ | ∀ j ∈ Finset.Icc 1 (b - a), 0 < walkSum z₁ a + walkSum v j}).indicator
                  (fun v => ENNReal.ofReal (Real.exp (-(walkSum z₁ a + walkSum v (b - a))) *
                    (walkSum z₁ a + walkSum v (b - a) + 2))) z₂ ∂(stdWalkMeasure (b - a))) := by
              rw [lintegral_const_mul _ (hmeas_z2.mul_const _),
                lintegral_mul_const _ hmeas_z2, mul_comm (∫⁻ _, _ ∂_)]
        _ ≤ ENNReal.ofReal (Real.exp (-walkSum z₁ a)) *
              (ENNReal.ofReal (35000 * (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
                ENNReal.ofReal (35000 * (walkSum z₁ a + 2) / (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)))) := by
              gcongr; exact excursion_weighted_step_bound (b - a) hx₁_nn
        _ = ENNReal.ofReal (Real.exp (-((0 : ℝ) + walkSum z₁ a)) * ((0 : ℝ) + walkSum z₁ a + 2)) *
              ENNReal.ofReal (35000 ^ 2 * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
                ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (by linarith))]
              congr 1; rw [zero_add, div_eq_mul_inv]; ring
    · rw [Set.indicator_of_notMem hz₁, zero_mul]
      have h0 : ∀ z₂ z₃, F (comb (z₁, z₂, z₃)) = 0 := fun z₂ z₃ => by
        have h := hpt3 z₁ z₂ z₃
        rw [Set.indicator_of_notMem hz₁] at h
        exact le_antisymm h bot_le
      simp_rw [h0]; simp
  have hmeas_z1 : Measurable (fun w : Fin a → ℝ =>
      ({w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j}).indicator
        (fun w => ENNReal.ofReal (Real.exp (-((0 : ℝ) + walkSum w a)) * ((0 : ℝ) + walkSum w a + 2))) w) :=
    (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      (measurable_const.add (measurable_walkSum a)).neg).mul
      ((measurable_const.add (measurable_walkSum a)).add measurable_const))).indicator
      (measurableSet_all_pos a 0)
  calc ∫⁻ z₁, (∫⁻ q, F (comb (z₁, q)) ∂((stdWalkMeasure (b - a)).prod (stdWalkMeasure (k - b)))) ∂(stdWalkMeasure a)
      ≤ ∫⁻ z₁, ({w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j}).indicator
          (fun w => ENNReal.ofReal (Real.exp (-((0 : ℝ) + walkSum w a)) * ((0 : ℝ) + walkSum w a + 2))) z₁ *
          ENNReal.ofReal (35000 ^ 2 * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) ∂(stdWalkMeasure a) := lintegral_mono hstep_z1
    _ = (∫⁻ z₁, ({w : Fin a → ℝ | ∀ j ∈ Finset.Icc 1 a, 0 < (0 : ℝ) + walkSum w j}).indicator
          (fun w => ENNReal.ofReal (Real.exp (-((0 : ℝ) + walkSum w a)) * ((0 : ℝ) + walkSum w a + 2))) z₁
          ∂(stdWalkMeasure a)) *
          ENNReal.ofReal (35000 ^ 2 * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := lintegral_mul_const _ hmeas_z1
    _ ≤ ENNReal.ofReal (35000 * ((0 : ℝ) + 2) / (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
          ENNReal.ofReal (35000 ^ 2 * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          gcongr; exact excursion_weighted_step_bound a le_rfl
    _ = ENNReal.ofReal (2 * (35000 : ℝ) ^ 3 *
          (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- **Discrete-Step Pre-Maximum Conditional Second-Moment Bound (`discrete_premax_cond_second_moment_le`):**
For EVERY `kStar ≥ 1`, conditioned on `∀ j < kStar, S_j - j < S_{kStar} - kStar`,
`E[(∑_{j=0}^{kStar} exp((S_j - j) - (S_{kStar} - kStar)))² | first max at kStar] ≤ 10^19`
(explicit absolute constant independent of `kStar`!). -/
theorem discrete_premax_cond_second_moment_le {kStar : ℕ} (hk : 1 ≤ kStar) :
    (∫⁻ z, ({z : Fin kStar → ℝ | ∀ j < kStar, driftedWalk 1 z j < driftedWalk 1 z kStar}).indicator
        (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (kStar + 1),
          Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2)) z
      ∂(stdWalkMeasure kStar)) /
    stdWalkMeasure kStar {z | ∀ j < kStar, driftedWalk 1 z j < driftedWalk 1 z kStar} ≤
      ENNReal.ofReal ((10 : ℝ) ^ 19) := by
  set Epre : Set (Fin kStar → ℝ) := {z | ∀ j < kStar, driftedWalk 1 z j < driftedWalk 1 z kStar}
  set PosK : Set (Fin kStar → ℝ) := {z | ∀ m ∈ Finset.Icc 1 kStar, 0 < walkSum z m}
  have hEpre_meas : MeasurableSet Epre := by
    have heq : Epre = ⋂ j ∈ Finset.range kStar,
        {z : Fin kStar → ℝ | driftedWalk 1 z j < driftedWalk 1 z kStar} := by ext z; simp [Epre]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j _ =>
      measurableSet_lt (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)
  have hPosK_meas : MeasurableSet PosK := by
    have heq : PosK = {z : Fin kStar → ℝ | ∀ m ∈ Finset.Icc 1 kStar, 0 < (0 : ℝ) + walkSum z m} := by
      ext z; simp [PosK]
    rw [heq]; exact measurableSet_all_pos kStar 0
  -- Time reversal + Girsanov shift `μ = 1` identity on `Fin kStar → ℝ`
  have hshift_eq : ∀ (z : Fin kStar → ℝ) (j : ℕ), j ≤ kStar →
      walkSum (fun i => z i - 1) j = driftedWalk 1 z j := by
    intro z j hj; unfold driftedWalk walkSum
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
  have hrev_sum : ∀ (z : Fin kStar → ℝ) (m : ℕ), m ≤ kStar →
      walkSum (fun i => z (Fin.revPerm i)) m = walkSum z kStar - walkSum z (kStar - m) := by
    intro z m hm
    have hsub : walkSum z kStar - walkSum z (kStar - m) =
        ∑ i : Fin kStar, if kStar - m ≤ i.val then z i else 0 := by
      rw [walkSum_eq_sum]; unfold walkSum; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < kStar - m
      · have hnot : ¬ (kStar - m ≤ i.val) := by omega
        simp [hi, hnot]
      · have hge : kStar - m ≤ i.val := by omega
        simp [hi, hge]
    rw [hsub]; unfold walkSum
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    have hrv : (Fin.revPerm i).val = kStar - (i.val + 1) := Fin.val_rev i
    have hiff : i.val < m ↔ kStar - m ≤ (Fin.revPerm i).val := by rw [hrv]; omega
    simp [hiff]
  have hrev_girs : ∀ (g : (Fin kStar → ℝ) → ℝ≥0∞), Measurable g →
      ∫⁻ z, Epre.indicator (fun w => g (fun i => w (Fin.revPerm i) - 1)) z ∂(stdWalkMeasure kStar) =
        ENNReal.ofReal (Real.exp (-(kStar : ℝ))) *
          ∫⁻ z, PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar)) * g w) z
            ∂(stdWalkMeasure kStar) := by
    intro g hg
    have hmp_rev := stdWalkMeasure_map_perm (K := kStar) Fin.revPerm
    have h1 := stdWalkMeasure_girsanov_tilt (K := kStar) (μ := 1)
      (f := PosK.indicator g) (hg.indicator hPosK_meas)
    have hpre_rev : (fun z : Fin kStar → ℝ =>
        PosK.indicator g (fun i => z (Fin.revPerm i) - 1)) =
        Epre.indicator (fun w => g (fun i => w (Fin.revPerm i) - 1)) := by
      ext z
      have hiff : (fun i => z (Fin.revPerm i) - 1) ∈ PosK ↔ z ∈ Epre := by
        simp only [PosK, Epre, Set.mem_ofPred_eq]
        constructor
        · intro h j hj
          have hm : kStar - j ∈ Finset.Icc 1 kStar := by rw [Finset.mem_Icc]; omega
          have hpos := h (kStar - j) hm
          rw [hshift_eq _ (kStar - j) (by omega)] at hpos
          unfold driftedWalk at hpos ⊢
          rw [hrev_sum z (kStar - j) (by omega), show kStar - (kStar - j) = j by omega] at hpos
          have hcast : ((kStar - j : ℕ) : ℝ) = (kStar : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hj)
          rw [hcast] at hpos; linarith
        · intro h m hm
          have hm' := Finset.mem_Icc.mp hm
          rw [hshift_eq _ m hm'.2]
          unfold driftedWalk
          rw [hrev_sum z m hm'.2]
          have hlt := h (kStar - m) (by omega)
          unfold driftedWalk at hlt
          have hcast : ((kStar - m : ℕ) : ℝ) = (kStar : ℝ) - (m : ℝ) := Nat.cast_sub hm'.2
          rw [hcast] at hlt; linarith
      by_cases hz : z ∈ Epre
      · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (fun hm => hz (hiff.mp hm)), Set.indicator_of_notMem hz]
    let eRev : (Fin kStar → ℝ) ≃ᵐ (Fin kStar → ℝ) :=
      { toFun := fun z i => z (Fin.revPerm i)
        invFun := fun z i => z (Fin.revPerm.symm i)
        left_inv := fun z => by ext i; simp
        right_inv := fun z => by ext i; simp
        measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_apply _
        measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply _ }
    have hcomp := hmp_rev.lintegral_comp_emb eRev.measurableEmbedding
      (fun z => PosK.indicator g (fun i => z i - 1))
    rw [← hpre_rev, hcomp, h1]
    have hmeas_in : Measurable (fun w : Fin kStar → ℝ =>
        PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar)) * g w) w) :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_walkSum kStar)))).mul hg).indicator hPosK_meas
    rw [← lintegral_const_mul _ hmeas_in]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ PosK
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      have hexp : Real.exp (-2 * 1 * walkSum z kStar - (kStar : ℝ) * 1 ^ 2) =
          Real.exp (-(kStar : ℝ)) * Real.exp (-2 * walkSum z kStar) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_mul, mul_zero]
  -- Apply `hrev_girs` to denominator (`g = 1`) and numerator (`g(w) = (∑ exp(-S_m(w)))²`)
  have hden_eq : stdWalkMeasure kStar Epre =
      ENNReal.ofReal (Real.exp (-(kStar : ℝ))) *
        ∫⁻ z, PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar))) z
          ∂(stdWalkMeasure kStar) := by
    have h := hrev_girs (fun _ => (1 : ℝ≥0∞)) measurable_const
    simp only [mul_one] at h
    rw [lintegral_indicator_const hEpre_meas (1 : ℝ≥0∞), one_mul] at h
    exact h
  set g_num : (Fin kStar → ℝ) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ((∑ m ∈ Finset.range (kStar + 1), Real.exp (-walkSum w m)) ^ 2)
  have hg_meas : Measurable g_num :=
    ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun m _ =>
      Real.measurable_exp.comp (measurable_walkSum m).neg).pow_const 2)
  have hnum_eq : ∫⁻ z, Epre.indicator (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (kStar + 1),
        Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2)) z ∂(stdWalkMeasure kStar) =
      ENNReal.ofReal (Real.exp (-(kStar : ℝ))) *
        ∫⁻ z, PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar)) * g_num w) z
          ∂(stdWalkMeasure kStar) := by
    have h := hrev_girs g_num hg_meas
    convert h using 2
    ext z
    by_cases hz : z ∈ Epre
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      dsimp [g_num]; congr 2
      refine Finset.sum_nbij (fun j => kStar - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb heq
        have ha' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
        dsimp at heq; omega
      · intro m hm
        have hm' := Finset.mem_range.mp (Finset.mem_coe.mp hm)
        exact ⟨kStar - m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
      · intro j hj
        have hjk : j ≤ kStar := by have := Finset.mem_range.mp hj; omega
        rw [hshift_eq _ (kStar - j) (by omega)]
        unfold driftedWalk
        rw [hrev_sum z (kStar - j) (by omega), show kStar - (kStar - j) = j by omega]
        have hcast : ((kStar - j : ℕ) : ℝ) = (kStar : ℝ) - (j : ℝ) := Nat.cast_sub hjk
        rw [hcast]; congr 1; ring
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  -- Upper bound the inner numerator integral via `discrete_premax_pair_bound` + `triple_convolution_three_halves_le`
  have hnum_inner_le :
      ∫⁻ z, PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar)) * g_num w) z
        ∂(stdWalkMeasure kStar) ≤
      ENNReal.ofReal (4 * (35000 : ℝ) ^ 3 * 324 * (((kStar + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    have hsq_le : ∀ w : Fin kStar → ℝ,
        PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar)) * g_num w) w ≤
          2 * ∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.Icc a kStar,
            PosK.indicator (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b - 2 * walkSum z kStar))) w := by
      intro w
      by_cases hw : w ∈ PosK
      · rw [Set.indicator_of_mem hw]
        have hreal : Real.exp (-2 * walkSum w kStar) *
            (∑ m ∈ Finset.range (kStar + 1), Real.exp (-walkSum w m)) ^ 2 ≤
            2 * ∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.Icc a kStar,
              Real.exp (-walkSum w a - walkSum w b - 2 * walkSum w kStar) := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          have hpair : ∑ a ∈ Finset.range (kStar + 1),
              Real.exp (-2 * walkSum w kStar) *
                (Real.exp (-walkSum w a) * ∑ b ∈ Finset.range (kStar + 1), Real.exp (-walkSum w b)) =
              ∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.range (kStar + 1),
                Real.exp (-walkSum w a - walkSum w b - 2 * walkSum w kStar) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [hpair]
          set f : ℕ → ℕ → ℝ := fun a b => Real.exp (-walkSum w a - walkSum w b - 2 * walkSum w kStar)
          have hfsym : ∀ a b, f a b = f b a := fun a b => by dsimp [f]; congr 1; ring
          have hsplit_ab : ∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.range (kStar + 1), f a b ≤
              (∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.Icc a kStar, f a b) +
              (∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.Icc b kStar, f a b) := by
            have h1 : ∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.range (kStar + 1), f a b ≤
                ∑ a ∈ Finset.range (kStar + 1),
                  ((∑ b ∈ Finset.Icc a kStar, f a b) + (∑ b ∈ Finset.Icc 0 a, f a b)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have hsub : Finset.range (kStar + 1) ⊆ Finset.Icc a kStar ∪ Finset.Icc 0 a := by
                intro b hb; rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
                have := Finset.mem_range.mp hb; omega
              calc ∑ b ∈ Finset.range (kStar + 1), f a b
                  ≤ ∑ b ∈ Finset.Icc a kStar ∪ Finset.Icc 0 a, f a b :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
                _ = (∑ b ∈ Finset.Icc a kStar, f a b) +
                      (∑ b ∈ (Finset.Icc a kStar ∪ Finset.Icc 0 a) \ Finset.Icc a kStar, f a b) := by
                    rw [add_comm, Finset.sum_sdiff Finset.subset_union_left]
                _ ≤ (∑ b ∈ Finset.Icc a kStar, f a b) + (∑ b ∈ Finset.Icc 0 a, f a b) := by
                    have hsd : (Finset.Icc a kStar ∪ Finset.Icc 0 a) \ Finset.Icc a kStar ⊆ Finset.Icc 0 a := by
                      intro b hb; rcases Finset.mem_sdiff.mp hb with ⟨hu, hn⟩
                      rcases Finset.mem_union.mp hu with h1 | h2
                      · exact absurd h1 hn
                      · exact h2
                    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hsd fun _ _ _ => (Real.exp_pos _).le)
            refine le_trans h1 ?_
            rw [Finset.sum_add_distrib]
            refine add_le_add le_rfl (le_of_eq ?_)
            -- Swap sums: `∑_{a ≤ k} ∑_{b ≤ a} f a b = ∑_{b ≤ k} ∑_{a ∈ [b, k]} f a b`
            have hswap : ∀ M : ℕ, ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.Icc 0 a, f a b =
                ∑ b ∈ Finset.range (M + 1), ∑ a ∈ Finset.Icc b M, f a b := by
              intro M
              have hlhs : ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.Icc 0 a, f a b =
                  ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), if b ≤ a then f a b else 0 := by
                refine Finset.sum_congr rfl fun a ha => ?_
                have haM : a ≤ M := by have := Finset.mem_range.mp ha; omega
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext b; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
              have hrhs : ∑ b ∈ Finset.range (M + 1), ∑ a ∈ Finset.Icc b M, f a b =
                  ∑ b ∈ Finset.range (M + 1), ∑ a ∈ Finset.range (M + 1), if b ≤ a then f a b else 0 := by
                refine Finset.sum_congr rfl fun b hb => ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext a; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
              rw [hlhs, hrhs, Finset.sum_comm]
            exact hswap kStar
          have hsym_sum : ∑ b ∈ Finset.range (kStar + 1), ∑ a ∈ Finset.Icc b kStar, f a b =
              ∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.Icc a kStar, f a b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hfsym b a
          linarith
        dsimp [g_num]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine le_trans (ENNReal.ofReal_le_ofReal hreal) (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by norm_num]
        congr 1
        rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => (Real.exp_pos _).le)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => (Real.exp_pos _).le)]
        refine Finset.sum_congr rfl fun b _ => ?_
        exact (Set.indicator_of_mem hw
          (fun z : Fin kStar → ℝ => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b - 2 * walkSum z kStar)))).symm
      · rw [Set.indicator_of_notMem hw]; exact bot_le
    have hmeas_sum : Measurable (fun w : Fin kStar → ℝ =>
        ∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.Icc a kStar,
          PosK.indicator (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b - 2 * walkSum z kStar))) w) :=
      Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (((measurable_walkSum a).neg.sub (measurable_walkSum b)).sub
            (measurable_const.mul (measurable_walkSum kStar))))).indicator hPosK_meas
    calc ∫⁻ z, PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar)) * g_num w) z
            ∂(stdWalkMeasure kStar)
        ≤ 2 * ∫⁻ z, (∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.Icc a kStar,
            PosK.indicator (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b - 2 * walkSum z kStar))) z)
            ∂(stdWalkMeasure kStar) := by
          rw [← lintegral_const_mul _ hmeas_sum]; exact lintegral_mono hsq_le
      _ = 2 * ∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.Icc a kStar,
            ∫⁻ z, PosK.indicator (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b - 2 * walkSum z kStar))) z
              ∂(stdWalkMeasure kStar) := by
          congr 1
          have houter : ∫⁻ z, (∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.Icc a kStar,
              PosK.indicator (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b - 2 * walkSum z kStar))) z)
              ∂(stdWalkMeasure kStar) =
              ∑ a ∈ Finset.range (kStar + 1), ∫⁻ z, (∑ b ∈ Finset.Icc a kStar,
                PosK.indicator (fun z => ENNReal.ofReal (Real.exp (-walkSum z a - walkSum z b - 2 * walkSum z kStar))) z)
                ∂(stdWalkMeasure kStar) :=
            lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun b _ =>
              (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                (((measurable_walkSum a).neg.sub (measurable_walkSum b)).sub
                  (measurable_const.mul (measurable_walkSum kStar))))).indicator hPosK_meas
          rw [houter]
          refine Finset.sum_congr rfl fun a _ => ?_
          exact lintegral_finsetSum _ fun b _ =>
            (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
              (((measurable_walkSum a).neg.sub (measurable_walkSum b)).sub
                (measurable_const.mul (measurable_walkSum kStar))))).indicator hPosK_meas
      _ ≤ 2 * ∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.Icc a kStar,
            ENNReal.ofReal (2 * (35000 : ℝ) ^ 3 *
              (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
              (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
              (((kStar - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          gcongr with a ha b hb
          exact discrete_premax_pair_bound (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2
      _ = ENNReal.ofReal (4 * (35000 : ℝ) ^ 3 *
            ∑ a ∈ Finset.range (kStar + 1), ∑ b ∈ Finset.Icc a kStar,
              (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
              (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
              (((kStar - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          have ht_nn : ∀ a b : ℕ, 0 ≤ (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
              (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
              (((kStar - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun a b => by positivity
          have hc_nn : (0 : ℝ) ≤ 2 * (35000 : ℝ) ^ 3 := by positivity
          have hstep1 : ∀ a : ℕ,
              ∑ b ∈ Finset.Icc a kStar,
                ENNReal.ofReal (2 * (35000 : ℝ) ^ 3 *
                  (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                  (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                  (((kStar - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) =
              ENNReal.ofReal (2 * (35000 : ℝ) ^ 3 *
                ∑ b ∈ Finset.Icc a kStar,
                  (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                  (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
                  (((kStar - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
            intro a
            rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity), Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun b _ => by ring
          simp_rw [hstep1]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg hc_nn (Finset.sum_nonneg fun b _ => ht_nn a b)),
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; rw [← Finset.mul_sum]; ring
      _ ≤ ENNReal.ofReal (4 * (35000 : ℝ) ^ 3 * 324 * (((kStar + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          apply ENNReal.ofReal_le_ofReal
          have h := triple_convolution_three_halves_le kStar
          have hc : (0 : ℝ) ≤ 4 * (35000 : ℝ) ^ 3 := by positivity
          calc 4 * (35000 : ℝ) ^ 3 * _ ≤ 4 * (35000 : ℝ) ^ 3 * (324 * (((kStar + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
                mul_le_mul_of_nonneg_left h hc
            _ = _ := by ring
  -- Divide numerator by denominator (`e^{-kStar}` cancels!)
  rw [hnum_eq, hden_eq]
  have hexp_ne : ENNReal.ofReal (Real.exp (-(kStar : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hexp_top : ENNReal.ofReal (Real.exp (-(kStar : ℝ))) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_div_mul_left _ _ hexp_ne hexp_top]
  have hden_lb := discrete_excursion_lower_bound hk
  have hden_pos : (0 : ℝ≥0∞) < ∫⁻ z, PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar))) z
      ∂(stdWalkMeasure kStar) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by
      have : (0 : ℝ) < (kStar : ℝ) := Nat.cast_pos.mpr (by omega); positivity)) hden_lb
  have hden_ne : (∫⁻ z, PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar))) z
      ∂(stdWalkMeasure kStar)) ≠ 0 := hden_pos.ne'
  have hden_top : (∫⁻ z, PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar))) z
      ∂(stdWalkMeasure kStar)) ≠ ⊤ := by
    have hle1 : ∫⁻ z, PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar))) z
        ∂(stdWalkMeasure kStar) ≤ 1 := by
      calc _ ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂(stdWalkMeasure kStar) := by
              refine lintegral_mono fun z => ?_
              by_cases hz : z ∈ PosK
              · rw [Set.indicator_of_mem hz]
                have hpos : 0 < walkSum z kStar := hz kStar (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith))
              · rw [Set.indicator_of_notMem hz]; exact bot_le
        _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  rw [ENNReal.div_le_iff hden_ne hden_top]
  refine le_trans hnum_inner_le ?_
  have hmul_den : ENNReal.ofReal ((10 : ℝ) ^ 19) *
        ENNReal.ofReal (Real.exp (-3) / (Real.sqrt Real.pi * (kStar : ℝ) ^ (3 / 2 : ℝ))) ≤
      ENNReal.ofReal ((10 : ℝ) ^ 19) *
        ∫⁻ z, PosK.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * walkSum w kStar))) z
          ∂(stdWalkMeasure kStar) := by gcongr
  refine le_trans ?_ hmul_den
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hk_pos : (0 : ℝ) < (kStar : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_ge : (kStar : ℝ) ^ (3 / 2 : ℝ) ≤ ((kStar + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hk_pos.le (by exact_mod_cast Nat.le_succ kStar) (by norm_num)
  have hinv_le : (((kStar + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ ((kStar : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hk_pos _) hk1_ge
  have he3_lt : Real.exp 3 < 27 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp 1) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he3 (Real.exp_pos _).le (by norm_num)
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; exact hpow
  have hpi2 : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hconst_le : 4 * (35000 : ℝ) ^ 3 * 324 ≤ (10 : ℝ) ^ 19 * (Real.exp (-3) / Real.sqrt Real.pi) := by
    rw [Real.exp_neg, div_eq_mul_inv, mul_comm (Real.exp 3)⁻¹, ← mul_inv]
    have hden_pos : 0 < Real.sqrt Real.pi * Real.exp 3 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hden_pos]
    have hprod_lt : Real.sqrt Real.pi * Real.exp 3 < 54 := by nlinarith [Real.exp_pos 3]
    nlinarith
  have hk32_pos : 0 < (kStar : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  calc 4 * (35000 : ℝ) ^ 3 * 324 * (((kStar + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹
      ≤ (10 : ℝ) ^ 19 * (Real.exp (-3) / Real.sqrt Real.pi) * ((kStar : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        mul_le_mul hconst_le hinv_le (by positivity) (by positivity)
    _ = (10 : ℝ) ^ 19 * (Real.exp (-3) / (Real.sqrt Real.pi * (kStar : ℝ) ^ (3 / 2 : ℝ))) := by
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hk32_pos.ne']

/-- Concrete non-vacuity witness for `WilliamsBesselDiscrete`: at `k_* = 1`, the pre-maximum
conditional second moment is bounded by `10^19`, and the triple convolution at `k = 2` is bounded
by `324 * 3^{-3/2}`. -/
example :
    (∫⁻ z, ({z : Fin 1 → ℝ | ∀ j < 1, driftedWalk 1 z j < driftedWalk 1 z 1}).indicator
        (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range 2,
          Real.exp (driftedWalk 1 z j - driftedWalk 1 z 1)) ^ 2)) z
      ∂(stdWalkMeasure 1)) /
    stdWalkMeasure 1 {z | ∀ j < 1, driftedWalk 1 z j < driftedWalk 1 z 1} ≤
      ENNReal.ofReal ((10 : ℝ) ^ 19)
    ∧ ∑ j ∈ Finset.range 3, (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 3 :=
  ⟨discrete_premax_cond_second_moment_le le_rfl, sum_inv_three_halves_le 3⟩

end BallotBessel.ProbEngine
