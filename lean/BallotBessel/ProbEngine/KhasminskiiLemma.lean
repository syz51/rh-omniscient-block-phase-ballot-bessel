/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import BallotBessel.ProbEngine.GreenPotential

set_option autoImplicit false

/-!
# Genuine Probabilistic Khas'minskii Lemma & `m = 3` Shell Minimum (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) formalization of the Khas'minskii occupation-time engine for
`785` Thm. 2B:

1. **Deterministic Suffix-Power Inequality (`suffix_pow_succ_le`):**
   `(∑_{j < N} a_j)^{n+1} ≤ (n + 1) ∑_{j < N} a_j (∑_{k=j}^{N-1} a_k)^n` for `a_j ≥ 0`.
2. **Genuine Probabilistic Khas'minskii Moment Lemma (`khasminskii_moment_bound`):**
   For ANY measurable set `A ⊆ ℝ` and constant `M_G ≥ 0`, if the killed occupation time obeys
   `sup_{K ≤ N, x} E_x[killedOccTime A x K] ≤ M_G`, then for EVERY `n : ℕ` and `x : ℝ`,
   `E_x[(killedOccTime A x N)^n] ≤ n! * M_G^n`.
3. **Exponential Moment & Tail Bounds (`khasminskii_exp_moment_le`, `khasminskii_tail_bound`):**
   `E_x[exp(λ T_A)] ≤ (1 - λ M_G)⁻¹` for `0 ≤ λ < 1 / M_G`, hence
   `P_x(T_A ≥ T) ≤ 2 * exp(-T / (2 M_G))` (`2 * exp(-T / (4 (m + 1)²))` at `M_G = 2 (m + 1)²`,
   and unconditionally `2 * exp(-T / (8 (m + 5)²))` for the discrete Gaussian walk on `[-m, 1]`).
4. **Exact `m = 3` Shell Minimum (`khasminskii_m3_global_min`):**
   `∀ m : ℕ, 3 e³ / (512 π²) ≤ 3 e^m / (2 π² (m + 1)⁴)` and `1 / 100 < 3 e³ / (512 π²)`.
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators

/-! ### Section 1: Deterministic Suffix-Power Inequality -/

lemma pow_succ_sub_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (n : ℕ) :
    x ^ (n + 1) - y ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * (x - y) * x ^ n := by
  have hgeom := geom_sum₂_mul x y (n + 1)
  have hsum_le : ∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i) ≤
      ((n + 1 : ℕ) : ℝ) * x ^ n := by
    calc ∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)
        ≤ ∑ _i ∈ Finset.range (n + 1), x ^ n := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ n := by have := Finset.mem_range.mp hi; omega
          have hpow_y : y ^ (n - i) ≤ x ^ (n - i) := pow_le_pow_left₀ hy hyx (n - i)
          calc x ^ i * y ^ (n - i)
              ≤ x ^ i * x ^ (n - i) := mul_le_mul_of_nonneg_left hpow_y (pow_nonneg (le_trans hy hyx) i)
            _ = x ^ (i + (n - i)) := (pow_add x i (n - i)).symm
            _ = x ^ n := by rw [Nat.add_sub_cancel' hi_le]
      _ = ((n + 1 : ℕ) : ℝ) * x ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsub_nn : 0 ≤ x - y := by linarith
  have hmul := mul_le_mul_of_nonneg_right hsum_le hsub_nn
  have heq : (∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)) * (x - y) = x ^ (n + 1) - y ^ (n + 1) := by
    simpa [Nat.succ_sub_succ_eq_sub] using hgeom
  rw [heq] at hmul
  linarith

/-- Deterministic ordered-visit inequality for nonnegative sequences `a : ℕ → ℝ`:
`(∑_{j < N} a j)^{n + 1} ≤ (n + 1) ∑_{j < N} a j (∑_{k ∈ [j, N)} a k)^n`. -/
lemma suffix_pow_succ_le (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (N n : ℕ) :
    (∑ j ∈ Finset.range N, a j) ^ (n + 1) ≤
      ((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range N, a j * (∑ k ∈ Finset.Ico j N, a k) ^ n := by
  set S : ℕ → ℝ := fun j => ∑ k ∈ Finset.Ico j N, a k
  have hS_zero : S 0 = ∑ j ∈ Finset.range N, a j := by
    dsimp [S]; congr 1; ext j; simp
  have hS_N : S N = 0 := by simp [S]
  have hS_diff : ∀ j ∈ Finset.range N, S j - S (j + 1) = a j := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have hIco : Finset.Ico j N = insert j (Finset.Ico (j + 1) N) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.Ico (j + 1) N := by simp only [Finset.mem_Ico]; omega
    dsimp [S]; rw [hIco, Finset.sum_insert hnot]; ring
  have htele : S 0 ^ (n + 1) = ∑ j ∈ Finset.range N, (S j ^ (n + 1) - S (j + 1) ^ (n + 1)) := by
    have h := Finset.sum_range_sub' (fun j => S j ^ (n + 1)) N
    rw [hS_N, zero_pow (Nat.succ_ne_zero n), sub_zero] at h
    exact h.symm
  rw [← hS_zero, htele, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hS_nn : 0 ≤ S (j + 1) := Finset.sum_nonneg fun k _ => ha k
  have hS_le : S (j + 1) ≤ S j := by linarith [hS_diff j hj, ha j]
  have hstep := pow_succ_sub_le hS_nn hS_le n
  rw [hS_diff j hj] at hstep
  linarith

/-! ### Section 2: Genuine Probabilistic Khas'minskii Moment Lemma -/

/-- **Khas'minskii Moment Lemma (`khasminskii_moment_bound`):**
If a measurable set `A ⊆ ℝ` satisfies the uniform Green potential bound
`sup_{K ≤ N, x} E_x[killedOccTime A x K] ≤ M_G`, then for ALL `n : ℕ`, `K ≤ N`, and `x : ℝ`:
`E_x[(killedOccTime A x K)^n] ≤ n! * M_G^n`. -/
theorem khasminskii_moment_bound {A : Set ℝ} (hA : MeasurableSet A) {M_G : ℝ} (hMG : 0 ≤ M_G)
    {N : ℕ}
    (hpot : ∀ (K : ℕ), K ≤ N → ∀ x : ℝ,
      ∫⁻ z, ENNReal.ofReal (killedOccTime A x K z) ∂(stdWalkMeasure K) ≤ ENNReal.ofReal M_G) :
    ∀ (n : ℕ) (K : ℕ), K ≤ N → ∀ x : ℝ,
      ∫⁻ z, ENNReal.ofReal ((killedOccTime A x K z) ^ n) ∂(stdWalkMeasure K) ≤
        ENNReal.ofReal ((n.factorial : ℝ) * M_G ^ n) := by
  intro n
  induction n with
  | zero =>
    intro K _ x
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, ENNReal.ofReal_one,
      lintegral_const, measure_univ, le_rfl]
  | succ n ih =>
    intro K hKN x
    classical
    set ind : ℕ → (Fin K → ℝ) → ℝ := fun j z =>
      if (∀ i ≤ j, x + walkSum z i ≤ 1) ∧ x + walkSum z j ∈ A then (1 : ℝ) else 0
    have hind_nn : ∀ j z, 0 ≤ ind j z := fun j z => by dsimp [ind]; split_ifs <;> norm_num
    have hind_meas : ∀ j : ℕ, Measurable (ind j) := by
      intro j
      have hS : MeasurableSet {z : Fin K → ℝ | (∀ i ≤ j, x + walkSum z i ≤ 1) ∧ x + walkSum z j ∈ A} := by
        have h1 : MeasurableSet {z : Fin K → ℝ | ∀ i ≤ j, x + walkSum z i ≤ 1} := by
          have heq : {z : Fin K → ℝ | ∀ i ≤ j, x + walkSum z i ≤ 1} =
              ⋂ i ∈ Finset.range (j + 1), {z : Fin K → ℝ | x + walkSum z i ≤ 1} := by
            ext z; simp only [Set.mem_ofPred_eq, mem_iInter, Finset.mem_range]
            exact ⟨fun h i hi => h i (by omega), fun h i hi => h i (by omega)⟩
          rw [heq]
          exact Finset.measurableSet_biInter _ fun i _ =>
            measurableSet_le (measurable_const.add (measurable_walkSum i)) measurable_const
        exact h1.inter (hA.preimage (measurable_const.add (measurable_walkSum j)))
      exact measurable_const.ite hS measurable_const
    have hpt : ∀ z : Fin K → ℝ,
        ENNReal.ofReal ((killedOccTime A x K z) ^ (n + 1)) ≤
          ENNReal.ofReal ((n + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range K, ENNReal.ofReal (ind j z * (∑ k ∈ Finset.Ico j K, ind k z) ^ n) := by
      intro z
      have hdet := suffix_pow_succ_le (fun j => ind j z) (fun j => hind_nn j z) K n
      have hocc_eq : killedOccTime A x K z = ∑ j ∈ Finset.range K, ind j z := rfl
      rw [hocc_eq]
      refine le_trans (ENNReal.ofReal_le_ofReal hdet) (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hind_nn j z)
          (pow_nonneg (Finset.sum_nonneg fun k _ => hind_nn k z) n))]
    have hterm_meas : ∀ j ∈ Finset.range K,
        Measurable (fun z : Fin K → ℝ => ENNReal.ofReal (ind j z * (∑ k ∈ Finset.Ico j K, ind k z) ^ n)) :=
      fun j _ => ENNReal.measurable_ofReal.comp
        ((hind_meas j).mul ((Finset.measurable_sum _ fun k _ => hind_meas k).pow_const n))
    -- Key Markov splitting for each visit index `j < K`
    have hmarkov : ∀ j ∈ Finset.range K,
        ∫⁻ z, ENNReal.ofReal (ind j z * (∑ k ∈ Finset.Ico j K, ind k z) ^ n) ∂(stdWalkMeasure K) ≤
          ENNReal.ofReal ((n.factorial : ℝ) * M_G ^ n) *
            ∫⁻ z, ENNReal.ofReal (ind j z) ∂(stdWalkMeasure K) := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      have hj_le : j ≤ K := le_of_lt hjK
      set e := splitMeasEquiv (K := K) (k := j) hj_le
      have hmp := stdWalkMeasure_split_mp (K := K) (k := j) hj_le
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      have hmeas_comp : Measurable (fun p : (Fin j → ℝ) × (Fin (K - j) → ℝ) =>
          ENNReal.ofReal (ind j (e p) * (∑ k ∈ Finset.Ico j K, ind k (e p)) ^ n)) :=
        (hterm_meas j hj).comp e.measurable
      rw [lintegral_prod _ hmeas_comp.aemeasurable]
      set indPref : (Fin j → ℝ) → ℝ := fun z₁ =>
        if (∀ i ≤ j, x + walkSum z₁ i ≤ 1) ∧ x + walkSum z₁ j ∈ A then (1 : ℝ) else 0
      have hindPref_eq : ∀ (z₁ : Fin j → ℝ) (z₂ : Fin (K - j) → ℝ),
          ind j (e (z₁, z₂)) = indPref z₁ := by
        intro z₁ z₂
        dsimp [ind, indPref]
        have hiff : ((∀ i ≤ j, x + walkSum (e (z₁, z₂)) i ≤ 1) ∧ x + walkSum (e (z₁, z₂)) j ∈ A) ↔
            ((∀ i ≤ j, x + walkSum z₁ i ≤ 1) ∧ x + walkSum z₁ j ∈ A) := by
          rw [walkSum_split_le hj_le z₁ z₂ le_rfl]
          refine and_congr ?_ Iff.rfl
          exact forall₂_congr fun i hi => by rw [walkSum_split_le hj_le z₁ z₂ hi]
        simp [hiff]
      have hinner : ∀ z₁ : Fin j → ℝ,
          ∫⁻ z₂, ENNReal.ofReal (ind j (e (z₁, z₂)) * (∑ k ∈ Finset.Ico j K, ind k (e (z₁, z₂))) ^ n)
              ∂(stdWalkMeasure (K - j)) ≤
            ENNReal.ofReal (indPref z₁) * ENNReal.ofReal ((n.factorial : ℝ) * M_G ^ n) := by
        intro z₁
        by_cases h1 : (∀ i ≤ j, x + walkSum z₁ i ≤ 1) ∧ x + walkSum z₁ j ∈ A
        · have hp1 : indPref z₁ = 1 := by dsimp only [indPref]; split_ifs; rfl
          rw [hp1, ENNReal.ofReal_one, one_mul]
          have hrew : ∀ z₂ : Fin (K - j) → ℝ,
              ind j (e (z₁, z₂)) * (∑ k ∈ Finset.Ico j K, ind k (e (z₁, z₂))) ^ n =
                (killedOccTime A (x + walkSum z₁ j) (K - j) z₂) ^ n := by
            intro z₂
            rw [hindPref_eq z₁ z₂, hp1, one_mul]
            congr 1
            unfold killedOccTime
            refine Finset.sum_nbij (fun k => k - j) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_range]; have := Finset.mem_Ico.mp hk; omega
            · intro a ha b hb hab
              have ha' := Finset.mem_Ico.mp (Finset.mem_coe.mp ha)
              have hb' := Finset.mem_Ico.mp (Finset.mem_coe.mp hb)
              dsimp only at hab; omega
            · intro r hr
              have hr' := Finset.mem_range.mp (Finset.mem_coe.mp hr)
              refine ⟨j + r, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
            · intro k hk
              have hk' := Finset.mem_Ico.mp hk
              dsimp [ind]
              have hk_eq : j + (k - j) = k := by omega
              have hsk : walkSum (e (z₁, z₂)) k = walkSum z₁ j + walkSum z₂ (k - j) := by
                have h := walkSum_split_add hj_le z₁ z₂ (k - j)
                rwa [hk_eq] at h
              have hiff : ((∀ i ≤ k, x + walkSum (e (z₁, z₂)) i ≤ 1) ∧ x + walkSum (e (z₁, z₂)) k ∈ A) ↔
                  ((∀ i ≤ k - j, (x + walkSum z₁ j) + walkSum z₂ i ≤ 1) ∧
                    (x + walkSum z₁ j) + walkSum z₂ (k - j) ∈ A) := by
                rw [hsk, ← add_assoc]
                refine and_congr ?_ Iff.rfl
                constructor
                · intro hall i hi
                  have hji := hall (j + i) (by omega)
                  rw [walkSum_split_add hj_le z₁ z₂ i] at hji; linarith
                · intro hall i hi
                  by_cases hij : i ≤ j
                  · rw [walkSum_split_le hj_le z₁ z₂ hij]; exact h1.1 i hij
                  · have hsub : j + (i - j) = i := by omega
                    have h := hall (i - j) (by omega)
                    have hwi := walkSum_split_add hj_le z₁ z₂ (i - j)
                    rw [hsub] at hwi; linarith
              simp [hiff]
          simp_rw [hrew]
          exact ih (K - j) (by omega) (x + walkSum z₁ j)
        · have hp0 : indPref z₁ = 0 := by dsimp only [indPref]; split_ifs; rfl
          have hzero : ∀ z₂ : Fin (K - j) → ℝ,
              ENNReal.ofReal (ind j (e (z₁, z₂)) * (∑ k ∈ Finset.Ico j K, ind k (e (z₁, z₂))) ^ n) = 0 := by
            intro z₂; rw [hindPref_eq z₁ z₂, hp0, zero_mul, ENNReal.ofReal_zero]
          simp_rw [hzero]; simp
      have hindPref_meas : Measurable (fun z₁ : Fin j → ℝ => ENNReal.ofReal (indPref z₁)) := by
        have hS : MeasurableSet {z₁ : Fin j → ℝ | (∀ i ≤ j, x + walkSum z₁ i ≤ 1) ∧ x + walkSum z₁ j ∈ A} := by
          have h1 : MeasurableSet {z₁ : Fin j → ℝ | ∀ i ≤ j, x + walkSum z₁ i ≤ 1} := by
            have heq : {z₁ : Fin j → ℝ | ∀ i ≤ j, x + walkSum z₁ i ≤ 1} =
                ⋂ i ∈ Finset.range (j + 1), {z₁ : Fin j → ℝ | x + walkSum z₁ i ≤ 1} := by
              ext z₁; simp only [Set.mem_ofPred_eq, mem_iInter, Finset.mem_range]
              exact ⟨fun h i hi => h i (by omega), fun h i hi => h i (by omega)⟩
            rw [heq]
            exact Finset.measurableSet_biInter _ fun i _ =>
              measurableSet_le (measurable_const.add (measurable_walkSum i)) measurable_const
          exact h1.inter (hA.preimage (measurable_const.add (measurable_walkSum j)))
        exact ENNReal.measurable_ofReal.comp (measurable_const.ite hS measurable_const)
      have hmarg : ∫⁻ z₁, ENNReal.ofReal (indPref z₁) ∂(stdWalkMeasure j) =
          ∫⁻ z, ENNReal.ofReal (ind j z) ∂(stdWalkMeasure K) := by
        rw [← hmp.lintegral_comp_emb e.measurableEmbedding (fun z => ENNReal.ofReal (ind j z))]
        have hmeas_e : Measurable (fun p : (Fin j → ℝ) × (Fin (K - j) → ℝ) =>
            ENNReal.ofReal (ind j (e p))) :=
          (ENNReal.measurable_ofReal.comp (hind_meas j)).comp e.measurable
        rw [lintegral_prod _ hmeas_e.aemeasurable]
        refine lintegral_congr fun z₁ => ?_
        simp_rw [hindPref_eq z₁]
        rw [lintegral_const, measure_univ, mul_one]
      calc ∫⁻ z₁, (∫⁻ z₂, ENNReal.ofReal (ind j (e (z₁, z₂)) * (∑ k ∈ Finset.Ico j K, ind k (e (z₁, z₂))) ^ n)
              ∂(stdWalkMeasure (K - j))) ∂(stdWalkMeasure j)
          ≤ ∫⁻ z₁, ENNReal.ofReal (indPref z₁) * ENNReal.ofReal ((n.factorial : ℝ) * M_G ^ n)
              ∂(stdWalkMeasure j) := lintegral_mono hinner
        _ = (∫⁻ z₁, ENNReal.ofReal (indPref z₁) ∂(stdWalkMeasure j)) *
              ENNReal.ofReal ((n.factorial : ℝ) * M_G ^ n) := lintegral_mul_const _ hindPref_meas
        _ = ENNReal.ofReal ((n.factorial : ℝ) * M_G ^ n) *
              ∫⁻ z, ENNReal.ofReal (ind j z) ∂(stdWalkMeasure K) := by rw [hmarg, mul_comm]
    -- Sum over `j < K` and combine with `hpot K hKN x`
    calc ∫⁻ z, ENNReal.ofReal ((killedOccTime A x K z) ^ (n + 1)) ∂(stdWalkMeasure K)
        ≤ ∫⁻ z, (ENNReal.ofReal ((n + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range K, ENNReal.ofReal (ind j z * (∑ k ∈ Finset.Ico j K, ind k z) ^ n))
            ∂(stdWalkMeasure K) := lintegral_mono hpt
      _ = ENNReal.ofReal ((n + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range K, ∫⁻ z, ENNReal.ofReal (ind j z * (∑ k ∈ Finset.Ico j K, ind k z) ^ n)
              ∂(stdWalkMeasure K) := by
          have hsum_meas : Measurable (fun z : Fin K → ℝ =>
              ∑ j ∈ Finset.range K, ENNReal.ofReal (ind j z * (∑ k ∈ Finset.Ico j K, ind k z) ^ n)) :=
            Finset.measurable_sum _ hterm_meas
          rw [lintegral_const_mul _ hsum_meas, lintegral_finsetSum _ hterm_meas]
      _ ≤ ENNReal.ofReal ((n + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range K, (ENNReal.ofReal ((n.factorial : ℝ) * M_G ^ n) *
              ∫⁻ z, ENNReal.ofReal (ind j z) ∂(stdWalkMeasure K)) := by
          gcongr with j hj; exact hmarkov j hj
      _ = ENNReal.ofReal ((n + 1 : ℕ) : ℝ) *
            (ENNReal.ofReal ((n.factorial : ℝ) * M_G ^ n) *
              ∫⁻ z, ENNReal.ofReal (killedOccTime A x K z) ∂(stdWalkMeasure K)) := by
          rw [← Finset.mul_sum]
          have hind_sum : ∑ j ∈ Finset.range K, ∫⁻ z, ENNReal.ofReal (ind j z) ∂(stdWalkMeasure K) =
              ∫⁻ z, ENNReal.ofReal (killedOccTime A x K z) ∂(stdWalkMeasure K) := by
            rw [← lintegral_finsetSum (Finset.range K) (f := fun j z => ENNReal.ofReal (ind j z))
              (fun j _ => ENNReal.measurable_ofReal.comp (hind_meas j))]
            refine lintegral_congr fun z => ?_
            exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => hind_nn j z)).symm
          rw [hind_sum]
      _ ≤ ENNReal.ofReal ((n + 1 : ℕ) : ℝ) *
            (ENNReal.ofReal ((n.factorial : ℝ) * M_G ^ n) * ENNReal.ofReal M_G) := by
          gcongr; exact hpot K hKN x
      _ = ENNReal.ofReal (((n + 1).factorial : ℝ) * M_G ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; rw [Nat.factorial_succ, pow_succ]; push_cast; ring

/-! ### Section 3: Khas'minskii Exponential Moment & Tail Bounds -/

private lemma ennreal_ofReal_exp_eq_tsum {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (Real.exp u) = ∑' n : ℕ, ENNReal.ofReal (u ^ n / (n.factorial : ℝ)) := by
  have hts : Real.exp u = ∑' n : ℕ, u ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  rw [hts]
  exact ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg (pow_nonneg hu n) (Nat.cast_nonneg _))
    (Real.summable_pow_div_factorial u)

private lemma lintegral_ofReal_exp_mul_eq_tsum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {g : α → ℝ} (hg : Measurable g) (hg_nn : ∀ z, 0 ≤ g z) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (lam * g z)) ∂μ =
      ∑' n : ℕ, ENNReal.ofReal (lam ^ n / (n.factorial : ℝ)) *
        ∫⁻ z, ENNReal.ofReal ((g z) ^ n) ∂μ := by
  have hpt : ∀ z : α,
      ENNReal.ofReal (Real.exp (lam * g z)) =
        ∑' n : ℕ, ENNReal.ofReal (lam ^ n / (n.factorial : ℝ)) * ENNReal.ofReal ((g z) ^ n) := by
    intro z
    rw [ennreal_ofReal_exp_eq_tsum (mul_nonneg hlam (hg_nn z))]
    congr 1; ext n
    rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hlam n) (Nat.cast_nonneg _)), mul_pow,
      mul_div_right_comm]
  simp_rw [hpt]
  have hm : ∀ n : ℕ, Measurable (fun z : α => ENNReal.ofReal ((g z) ^ n)) :=
    fun n => ENNReal.measurable_ofReal.comp (hg.pow_const n)
  rw [lintegral_tsum fun n => ((hm n).const_mul _).aemeasurable]
  congr 1; ext n
  exact lintegral_const_mul _ (hm n)

/-- **Khas'minskii Exponential Moment Bound (`khasminskii_exp_moment_le`):**
Under the uniform Green potential bound `M_G`, for every `0 ≤ lam` with `lam * M_G < 1`:
`E_x[exp(lam * killedOccTime A x N)] ≤ (1 - lam * M_G)⁻¹`. -/
theorem khasminskii_exp_moment_le {A : Set ℝ} (hA : MeasurableSet A) {M_G : ℝ} (hMG : 0 ≤ M_G)
    {N : ℕ}
    (hpot : ∀ (K : ℕ), K ≤ N → ∀ x : ℝ,
      ∫⁻ z, ENNReal.ofReal (killedOccTime A x K z) ∂(stdWalkMeasure K) ≤ ENNReal.ofReal M_G)
    {lam : ℝ} (hlam : 0 ≤ lam) (hlt : lam * M_G < 1) (x : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (lam * killedOccTime A x N z)) ∂(stdWalkMeasure N) ≤
      ENNReal.ofReal ((1 - lam * M_G)⁻¹) := by
  rw [lintegral_ofReal_exp_mul_eq_tsum (stdWalkMeasure N) (measurable_killedOccTime hA x N)
    (killedOccTime_nonneg A x N) hlam]
  calc ∑' n : ℕ, ENNReal.ofReal (lam ^ n / (n.factorial : ℝ)) *
          ∫⁻ z, ENNReal.ofReal ((killedOccTime A x N z) ^ n) ∂(stdWalkMeasure N)
      ≤ ∑' n : ℕ, ENNReal.ofReal (lam ^ n / (n.factorial : ℝ)) *
          ENNReal.ofReal ((n.factorial : ℝ) * M_G ^ n) := by
        refine tsum_le_tsum fun n => by
          gcongr; exact khasminskii_moment_bound hA hMG hpot n N le_rfl x
    _ = ∑' n : ℕ, ENNReal.ofReal ((lam * M_G) ^ n) := by
        congr 1; ext n
        rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hlam n) (Nat.cast_nonneg _))]
        congr 1
        have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [mul_pow]; field_simp [hfac]
    _ = ENNReal.ofReal ((1 - lam * M_G)⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg (mul_nonneg hlam hMG) n)
          (summable_geometric_of_lt_one (mul_nonneg hlam hMG) hlt),
          tsum_geometric_of_lt_one (mul_nonneg hlam hMG) hlt]

/-- **Khas'minskii Exponential Tail Bound (`khasminskii_tail_bound`):**
Under the uniform Green potential bound `M_G > 0`, for ALL `x, T : ℝ`:
`P_x(killedOccTime A x N ≥ T) ≤ 2 * exp(-T / (2 M_G))`. -/
theorem khasminskii_tail_bound {A : Set ℝ} (hA : MeasurableSet A) {M_G : ℝ} (hMG : 0 < M_G)
    {N : ℕ}
    (hpot : ∀ (K : ℕ), K ≤ N → ∀ x : ℝ,
      ∫⁻ z, ENNReal.ofReal (killedOccTime A x K z) ∂(stdWalkMeasure K) ≤ ENNReal.ofReal M_G)
    (x T : ℝ) :
    stdWalkMeasure N {z | T ≤ killedOccTime A x N z} ≤
      ENNReal.ofReal (2 * Real.exp (-T / (2 * M_G))) := by
  set lam : ℝ := 1 / (2 * M_G)
  have hlam : 0 ≤ lam := by dsimp [lam]; positivity
  have hlt : lam * M_G < 1 := by dsimp [lam]; field_simp [hMG.ne']; norm_num
  have hval : (1 - lam * M_G)⁻¹ = 2 := by dsimp [lam]; field_simp [hMG.ne']; norm_num
  have hexp_bd := khasminskii_exp_moment_le hA hMG.le hpot hlam hlt x
  rw [hval] at hexp_bd
  have hS_meas : MeasurableSet {z : Fin N → ℝ | T ≤ killedOccTime A x N z} :=
    measurableSet_le measurable_const (measurable_killedOccTime hA x N)
  have hmarkov : ENNReal.ofReal (Real.exp (lam * T)) *
      stdWalkMeasure N {z | T ≤ killedOccTime A x N z} ≤ ENNReal.ofReal 2 := by
    refine le_trans ?_ hexp_bd
    rw [← lintegral_indicator_const hS_meas]
    refine lintegral_mono fun z => ?_
    by_cases hz : T ≤ killedOccTime A x N z
    · rw [Set.indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hlam))
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  have hc_ne : ENNReal.ofReal (Real.exp (lam * T)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hc_top : ENNReal.ofReal (Real.exp (lam * T)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc stdWalkMeasure N {z | T ≤ killedOccTime A x N z}
      ≤ ENNReal.ofReal 2 / ENNReal.ofReal (Real.exp (lam * T)) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hc_ne) (Or.inl hc_top)).mpr (by rw [mul_comm]; exact hmarkov)
    _ = ENNReal.ofReal (2 * Real.exp (-T / (2 * M_G))) := by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
        congr 1; dsimp [lam]
        rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring

/-- Specialization of `khasminskii_tail_bound` to the exact continuous Green supremum
`M_G = 2 * (m + 1)²`: gives `2 * exp(-T / (4 * (m + 1)²))`. -/
theorem khasminskii_tail_cont_green {A : Set ℝ} (hA : MeasurableSet A) {m : ℝ} (hm : -1 < m)
    {N : ℕ}
    (hpot : ∀ (K : ℕ), K ≤ N → ∀ x : ℝ,
      ∫⁻ z, ENNReal.ofReal (killedOccTime A x K z) ∂(stdWalkMeasure K) ≤
        ENNReal.ofReal (2 * (m + 1) ^ 2))
    (x T : ℝ) :
    stdWalkMeasure N {z | T ≤ killedOccTime A x N z} ≤
      ENNReal.ofReal (2 * Real.exp (-T / (4 * (m + 1) ^ 2))) := by
  have h := khasminskii_tail_bound hA (show 0 < 2 * (m + 1) ^ 2 by nlinarith) hpot x T
  have heq : 2 * (2 * (m + 1) ^ 2) = 4 * (m + 1) ^ 2 := by ring
  rwa [heq] at h

/-- **Unconditional Discrete Gaussian Walk Khas'minskii Tail Bound (`discrete_khasminskii_tail_bound`):**
Combining `discrete_green_potential_le` with `khasminskii_tail_bound` gives unconditionally for ALL
`m ≥ 0`, `N : ℕ`, `x, T : ℝ`:
`P_x(killedOccTime (Icc (-m) 1) x N ≥ T) ≤ 2 * exp(-T / (8 * (m + 5)²))`. -/
theorem discrete_khasminskii_tail_bound {m : ℝ} (hm : 0 ≤ m) (N : ℕ) (x T : ℝ) :
    stdWalkMeasure N {z | T ≤ killedOccTime (Icc (-m) 1) x N z} ≤
      ENNReal.ofReal (2 * Real.exp (-T / (8 * (m + 5) ^ 2))) := by
  have h := khasminskii_tail_bound (N := N) measurableSet_Icc (show 0 < 4 * (m + 5) ^ 2 by positivity)
    (fun K _ x₀ => discrete_green_potential_le hm K x₀) x T
  have heq : 2 * (4 * (m + 5) ^ 2) = 8 * (m + 5) ^ 2 := by ring
  rwa [heq] at h

/-! ### Section 4: Exact `m = 3` Shell Global Minimum (`785` `FL95` & `LP20`) -/

/-- **Exact `m = 3` Khas'minskii Shell Global Minimum (`khasminskii_m3_global_min`):**
1. Over all shells `m : ℕ`, `3 e^m / (2 π² (m + 1)⁴)` is uniquely minimized at `m = 3`
   with value `3 e³ / (512 π²)`;
2. `1 / 100 < 3 e³ / (512 π²)` (certifying `FL95` `0.0119243576` and `LP20`). -/
theorem khasminskii_m3_global_min :
    (∀ m : ℕ, 3 * Real.exp 3 / (512 * Real.pi ^ 2) ≤
        3 * Real.exp (m : ℝ) / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 4))
    ∧ (1 / 100 : ℝ) < 3 * Real.exp 3 / (512 * Real.pi ^ 2) := by
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_ge_52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  constructor
  · intro m
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    suffices hcore : (((m : ℝ) + 1) / 4) ^ 4 ≤ Real.exp ((m : ℝ) - 3) by
      have hexp : Real.exp 3 * Real.exp ((m : ℝ) - 3) = Real.exp (m : ℝ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hcore (Real.exp_pos 3).le
      rw [hexp] at hmul
      have h256 : ((m : ℝ) + 1) ^ 4 * Real.exp 3 ≤ 256 * Real.exp (m : ℝ) := by
        rw [div_pow] at hmul; norm_num at hmul; linarith
      nlinarith [sq_pos_of_pos Real.pi_pos]
    rcases lt_or_ge m 3 with hlt | hge
    · interval_cases m
      · norm_num
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 3)]
        have hpow : (Real.exp 1) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he_lt3 (Real.exp_pos 1).le (by norm_num)
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
      · norm_num
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
        have hpow : (Real.exp 1) ^ 2 < 3 ^ 2 := pow_lt_pow_left₀ he_lt3 (Real.exp_pos 1).le (by norm_num)
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
      · norm_num
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
        linarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      clear hm1_pos hge
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hk_ge : (4 : ℝ) ≤ ((3 + k : ℕ) : ℝ) + 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hstep : (((3 + (k + 1) : ℕ) : ℝ) + 1) / (((3 + k : ℕ) : ℝ) + 1) ≤ 5 / 4 := by
          rw [div_le_iff₀ (by linarith)]
          push_cast; linarith
        have hstep4 : ((((3 + (k + 1) : ℕ) : ℝ) + 1) / (((3 + k : ℕ) : ℝ) + 1)) ^ 4 ≤ Real.exp 1 := by
          have h1 : ((((3 + (k + 1) : ℕ) : ℝ) + 1) / (((3 + k : ℕ) : ℝ) + 1)) ^ 4 ≤ (5 / 4 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hstep 4
          linarith [show (5 / 4 : ℝ) ^ 4 ≤ 5 / 2 by norm_num]
        have hrew : (((3 + (k + 1) : ℕ) : ℝ) + 1) / 4 =
            ((((3 + (k + 1) : ℕ) : ℝ) + 1) / (((3 + k : ℕ) : ℝ) + 1)) * ((((3 + k : ℕ) : ℝ) + 1) / 4) := by
          field_simp [(by linarith : ((3 + k : ℕ) : ℝ) + 1 ≠ 0)]
        rw [hrew, mul_pow]
        have hexp_step : Real.exp (((3 + (k + 1) : ℕ) : ℝ) - 3) =
            Real.exp 1 * Real.exp (((3 + k : ℕ) : ℝ) - 3) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hexp_step]
        exact mul_le_mul hstep4 ih (by positivity) (Real.exp_pos 1).le
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have he3 : (199 / 10 : ℝ) < Real.exp 3 := by
      have h1 : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (271 / 100 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have hpi2 : Real.pi ^ 2 < (987 / 100 : ℝ) := by
      have h1 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
      have hsq : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ h1 Real.pi_pos.le (by norm_num)
      linarith [show (3.1416 : ℝ) ^ 2 < 987 / 100 by norm_num]
    nlinarith

/-- Concrete non-vacuity witness for `KhasminskiiLemma`: the unconditional discrete Gaussian walk
Khas'minskii tail at `m = 3, N = 2, x = 0, T = 10` and the exact `m = 3` minimum `> 1 / 100`. -/
example :
    stdWalkMeasure 2 {z | (10 : ℝ) ≤ killedOccTime (Icc (-(3 : ℝ)) 1) 0 2 z} ≤
      ENNReal.ofReal (2 * Real.exp (-(10 : ℝ) / (8 * ((3 : ℝ) + 5) ^ 2)))
    ∧ (1 / 100 : ℝ) < 3 * Real.exp 3 / (512 * Real.pi ^ 2) :=
  ⟨discrete_khasminskii_tail_bound (m := (3 : ℝ)) (by norm_num) 2 0 10,
    khasminskii_m3_global_min.2⟩

end BallotBessel.ProbEngine
