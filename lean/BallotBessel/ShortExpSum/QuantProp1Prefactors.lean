/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.ShortExpSum.QuantProp1Chain
import BallotBessel.ShortExpSum.QuantProp1Last

/-!
# Asymptotic Prefactor Bounds and Partition Helpers for `QuantProp1` (`QuantProp1Prefactors`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
helper bounds feeding directly into `QuantProp1Card` and `QuantProp1`:
1. `bucketCount_le_add_two`: elementary `bucketCount P Q Δ ≤ Δ * log(Q / P) + 2`.
2. `prime_bucket_large_values_card`: clean wrapper around `prime_dirichlet_large_values` for a
   single prime bucket `primeBucket P Q Δ r` with `a p = μ(p) χ(p) / p`.
3. `chain_step_prefactors_eventually`: proves that for all sufficiently large `L`,
   - `j = 0`: `R_0^2 * P_0^{-2 α_0} ≤ L^{-100}`;
   - `j < 20`: the full `small_next_interval_l2_bound_sifted` prefactor is `≤ L^{-100}`.
4. `partitionSlice` / `partitionRest` / `sum_le_partition`: classical frequency-partition helpers.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Filter
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

private lemma norm_moebius_le_one_qph (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

/-- Elementary upper bound `bucketCount P Q Δ ≤ Δ * log(Q / P) + 2`. -/
lemma bucketCount_le_add_two {P Q Δ : ℕ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    (bucketCount P Q Δ : ℝ) ≤ (Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ)) + 2 := by
  unfold bucketCount
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn : 0 ≤ (Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg Δ) (Real.log_nonneg ((one_le_div hP_pos).mpr (by exact_mod_cast hPQ)))
  push_cast; linarith [(Nat.ceil_lt_add_one hnn).le]

/-- `k.factorial ≤ k ^ k` as reals for all `k : ℕ`. -/
lemma factorial_le_pow_self_real (k : ℕ) : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
  exact_mod_cast Nat.factorial_le_pow k

/-- Wrapper around `prime_dirichlet_large_values` for a single prime bucket `primeBucket P Q Δ r`:
for `4 ≤ P ≤ Q`, `1 ≤ Δ`, `r < bucketCount P Q Δ`, `0 ≤ T`, `0 < V`, `1 ≤ k`, on any `1`-separated
`𝒯 ⊆ [-T, T]` where `∀ t ∈ 𝒯, V ≤ ‖primeBucketPoly χ P Q Δ r t‖`, setting `L := bucketLeft P Δ r`:
`(𝒯.card : ℝ) ≤ C_MV * V ^ (-(2 * k : ℝ)) * (T + 1 + (3 * L) ^ k) * (2 + 4 * (k : ℝ) ^ 2) * (k : ℝ) ^ k * (20 / (L * Real.log (P : ℝ))) ^ k`. -/
lemma prime_bucket_large_values_card :
    ∃ C_MV : ℝ, 0 < C_MV ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
        {P Q Δ r k : ℕ} {T V : ℝ},
        4 ≤ P → P ≤ Q → 1 ≤ Δ → r < bucketCount P Q Δ → 0 ≤ T → 0 < V → 1 ≤ k →
        ∀ (𝒯 : Finset ℝ),
          (∀ t ∈ 𝒯, |t| ≤ T) →
          (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
          (∀ t ∈ 𝒯, V ≤ ‖primeBucketPoly χ P Q Δ r t‖) →
          (𝒯.card : ℝ) * V ^ (2 * k) ≤
            C_MV * (T + 1 + (3 * bucketLeft P Δ r) ^ k) * (2 + 4 * (k : ℝ) ^ 2) *
              (k : ℝ) ^ k * (20 / (bucketLeft P Δ r * Real.log (P : ℝ))) ^ k := by
  obtain ⟨C_MV, hC_MV, hlv⟩ := prime_dirichlet_large_values
  refine ⟨C_MV, hC_MV, fun {q} _ χ {P Q Δ r k} {T V} hP hPQ hΔ hr hT hV hk 𝒯 h𝒯_bd h𝒯_sep h𝒯_V => ?_⟩
  set L := bucketLeft P Δ r
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_geP : (P : ℝ) ≤ L := by unfold L bucketLeft; exact le_mul_of_one_le_right hP_pos.le (Real.one_le_exp (by positivity))
  have hL_pos : 0 < L := lt_of_lt_of_le hP_pos hL_geP
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  by_cases hemp : (primeBucket P Q Δ r).Nonempty
  · set N₁ : ℕ := ⌈L⌉₊
    set N₂ : ℕ := ⌊Real.exp (1 / (Δ : ℝ)) * L⌋₊
    have hN1_geP : (P : ℝ) ≤ (N₁ : ℝ) := hL_geP.trans (Nat.le_ceil L)
    have hN1_ge2 : 2 ≤ N₁ := by exact_mod_cast (show (2 : ℝ) ≤ (N₁ : ℝ) by linarith [show (4 : ℝ) ≤ (P : ℝ) by exact_mod_cast hP])
    have hN1_le_N2 : N₁ ≤ N₂ := by
      obtain ⟨p, hp⟩ := hemp; have hI := Finset.mem_Icc.mp (primeBucket_subset_Icc (by omega) hp); exact hI.1.trans hI.2
    have hN2_le : (N₂ : ℝ) ≤ 3 * L := (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (div_le_one_of_le₀ (by exact_mod_cast hΔ) (by positivity))).trans
        (by linarith [Real.exp_one_lt_d9])) hL_pos.le)
    let a : ℕ → ℂ := fun p => (ArithmeticFunction.moebius p : ℂ) * χ p / (p : ℂ)
    have h1 := hlv N₁ N₂ (by omega) hN1_le_N2 (primeBucket P Q Δ r)
      (fun p hp => (Finset.mem_filter.mp hp).2.1) (primeBucket_subset_Icc (by omega)) a T V hT hV 𝒯 h𝒯_bd h𝒯_sep h𝒯_V k hk
    have hrat_le : (N₂ : ℝ) / (N₁ : ℝ) ≤ 3 := (div_le_iff₀ (by positivity)).mpr (hN2_le.trans (by linarith [Nat.le_ceil L]))
    have hlog_le : Real.log ((N₂ : ℝ) / (N₁ : ℝ)) ≤ 2 :=
      (Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) hrat_le).trans
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)])
    have hlog_nn : 0 ≤ Real.log ((N₂ : ℝ) / (N₁ : ℝ)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hN1_le_N2))
    have h2log : 2 + ((k : ℝ) * Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2 ≤ 2 + 4 * (k : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) hlog_nn)
        (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg k)) 2
      rw [mul_pow] at hsq; linarith
    have hl2 : ∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2 ≤ 20 / (L * Real.log (P : ℝ)) := by
      have hpt : ∀ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2 ≤ (1 : ℝ) / (p : ℝ) ^ 2 := fun p _ => by
        dsimp only [a]; rw [norm_div, norm_mul, Complex.norm_natCast, div_pow]
        have hmu := (mul_le_mul (norm_moebius_le_one_qph p) (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans (by norm_num : (1 : ℝ) * 1 ≤ 1)
        exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hmu 2).trans (by norm_num)) (sq_nonneg _)
      have hsub : primeBucket P Q Δ r ⊆ (Finset.Icc N₁ N₂).filter Nat.Prime := fun p hp =>
        Finset.mem_filter.mpr ⟨primeBucket_subset_Icc (by omega) hp, (Finset.mem_filter.mp hp).2.1⟩
      have hcheb := prime_inv_sq_sum_le hN1_ge2 hN1_le_N2
      have hlog4 : Real.log 4 + 4 ≤ 6 := by
        have : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc ∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2
          ≤ ∑ p ∈ (Finset.Icc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 :=
            (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        _ ≤ (Real.log 4 + 4) * (N₂ : ℝ) / ((N₁ : ℝ) ^ 2 * Real.log (N₁ : ℝ)) := hcheb
        _ ≤ 6 * (3 * L) / (L ^ 2 * Real.log (P : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul hlog4 hN2_le (Nat.cast_nonneg _) (by norm_num))
              (by positivity) (mul_le_mul (pow_le_pow_left₀ hL_pos.le (Nat.le_ceil L) 2) (Real.log_le_log hP_pos hN1_geP) hlogP_pos.le (sq_nonneg _))
        _ = 18 / (L * Real.log (P : ℝ)) := by field_simp [hL_pos.ne', hlogP_pos.ne']; ring
        _ ≤ 20 / (L * Real.log (P : ℝ)) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    refine h1.trans ?_
    have hfac := factorial_le_pow_self_real k
    have hN2k : (N₂ : ℝ) ^ k ≤ (3 * L) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg N₂) hN2_le k
    have hl2k : (∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2) ^ k ≤ (20 / (L * Real.log (P : ℝ))) ^ k :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2 k
    gcongr
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h𝒯0 : 𝒯 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      have := h𝒯_V t ht; unfold primeBucketPoly at this; rw [hemp] at this; simp at this; linarith
    rw [h𝒯0]; simp; positivity

set_option maxHeartbeats 600000 in
/-- **Asymptotic Step Prefactors (`chain_step_prefactors_eventually`):**
Eventually in `L → ∞`:
1. `j = 0` prefactor `(bucketCount (chainP L 0) (chainQ L 0) (chainDelta L))^2 * (chainP L 0)^{-2 α_0} ≤ L^{-100}`.
2. For all `j ∈ range 20`, the full `small_next_interval_l2_bound_sifted` prefactor is `≤ L^{-100}`. -/
theorem chain_step_prefactors_eventually :
    ∀ᶠ L : ℝ in atTop,
      ((bucketCount (chainP L 0) (chainQ L 0) (chainDelta L) : ℝ) ^ 2) *
        (chainP L 0 : ℝ) ^ (-2 * chainAlpha 0) ≤ L ^ (-(100 : ℝ)) ∧
      (∀ j ∈ Finset.range 20,
        let P₁ := chainP L j; let Q₁ := chainQ L j
        let P₂ := chainP L (j + 1); let Q₂ := chainQ L (j + 1)
        let Δ := chainDelta L
        let Lmax : ℕ := ⌈Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ)⌉₊ + 1
        ((bucketCount P₂ Q₂ Δ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ : ℝ) *
          ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
          (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) *
          (P₂ : ℝ) ^ (-2 * (chainAlpha (j + 1) - chainAlpha j)) ≤ L ^ (-(100 : ℝ))) := by
  obtain ⟨hExpAB, hExpGap, _, hAlpha, hAlphaDiff⟩ := chainExp_props
  -- Step `j = 0`: `R_0^2 * P_0^{-2 α_0} ≤ (10 * L^2)^2 * exp(-α_0 * L^{1/160000}) ≤ L^{-100}`
  have hj0 : ∀ᶠ L : ℝ in atTop,
      ((bucketCount (chainP L 0) (chainQ L 0) (chainDelta L) : ℝ) ^ 2) *
        (chainP L 0 : ℝ) ^ (-2 * chainAlpha 0) ≤ L ^ (-(100 : ℝ)) := by
    have hα0_pos : 0 < chainAlpha 0 := (hAlpha 0 (Finset.mem_range.mpr (by omega))).1
    have hA0_pos : 0 < chainExpA 0 := by linarith [(hExpAB 0 (Finset.mem_range.mpr (by omega))).1]
    filter_upwards [chain_basic_eventually,
      eventually_rpow_mul_exp_neg_rpow_le_one (A := 105) (a := chainExpA 0) (c := chainAlpha 0) hA0_pos hα0_pos] with L hB hdec
    obtain ⟨hL100, _, h21, _, _, _, _, hΔ⟩ := hB
    have hL_pos : 0 < L := by linarith
    have h0 := h21 0 (Finset.mem_range.mpr (by omega))
    have hR0 : (bucketCount (chainP L 0) (chainQ L 0) (chainDelta L) : ℝ) ≤ 4 * L ^ (2 : ℝ) := by
      have h1 := bucketCount_le_add_two (by omega : 1 ≤ chainP L 0) h0.2.1 (Δ := chainDelta L)
      have hlog : Real.log ((chainQ L 0 : ℝ) / (chainP L 0 : ℝ)) ≤ L := by
        rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
        have hPnn : 0 ≤ Real.log (chainP L 0 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ chainP L 0))
        have hQle : L ^ chainExpB 0 ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith) ((hExpAB 0 (Finset.mem_range.mpr (by omega))).2.1.trans (by norm_num))).trans (Real.rpow_one L).le
        linarith [h0.2.2.2.2.2]
      have hΔL : (chainDelta L : ℝ) ≤ 2 * L := hΔ.2.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one L).le) (by norm_num))
      have hLsq : (2 : ℝ) ≤ 2 * L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
      have hlog_nn : 0 ≤ Real.log ((chainQ L 0 : ℝ) / (chainP L 0 : ℝ)) :=
        Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega : 0 < chainP L 0))).mpr (by exact_mod_cast h0.2.1))
      have hprod : (chainDelta L : ℝ) * Real.log ((chainQ L 0 : ℝ) / (chainP L 0 : ℝ)) ≤ 2 * L ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith only [hΔL, hlog, hlog_nn, hL_pos]
      linarith only [h1, hprod, hLsq]
    have hP0_pow : (chainP L 0 : ℝ) ^ (-2 * chainAlpha 0) ≤ Real.exp (-chainAlpha 0 * L ^ chainExpA 0) := by
      have hP_pos : (0 : ℝ) < (chainP L 0 : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.rpow_def_of_pos hP_pos]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left h0.2.2.1 (show 0 ≤ 2 * chainAlpha 0 by positivity)
      linarith
    have hR0_sq : (bucketCount (chainP L 0) (chainQ L 0) (chainDelta L) : ℝ) ^ 2 ≤ L ^ (5 : ℝ) := by
      have h1 : (bucketCount (chainP L 0) (chainQ L 0) (chainDelta L) : ℝ) ^ 2 ≤ 16 * L ^ (4 : ℝ) := by
        calc (bucketCount (chainP L 0) (chainQ L 0) (chainDelta L) : ℝ) ^ 2
            ≤ (4 * L ^ (2 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR0 2
          _ = 16 * (L ^ (2 : ℝ)) ^ (2 : ℕ) := by ring
          _ = 16 * L ^ (4 : ℝ) := by rw [← Real.rpow_natCast (L ^ (2 : ℝ)) 2, ← Real.rpow_mul hL_pos.le]; norm_num
      have h16 : (16 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hL100]
      calc _ ≤ 16 * L ^ (4 : ℝ) := h1
        _ ≤ L ^ (1 : ℝ) * L ^ (4 : ℝ) := mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = L ^ (5 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
    calc _ ≤ L ^ (5 : ℝ) * Real.exp (-chainAlpha 0 * L ^ chainExpA 0) :=
          mul_le_mul hR0_sq hP0_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = L ^ (-(100 : ℝ)) * (L ^ (105 : ℝ) * Real.exp (-chainAlpha 0 * L ^ chainExpA 0)) := by
          rw [← mul_assoc, ← Real.rpow_add hL_pos]; norm_num
      _ ≤ L ^ (-(100 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = L ^ (-(100 : ℝ)) := mul_one _
  -- Step `j ∈ range 20`: every factor is `≤ exp(o(L^{a_{j+1}}))` while `P_{j+1}^{-2 Δα} ≤ exp(-c * L^{a_{j+1}})`!
  have hj_step : ∀ j ∈ Finset.range 20, ∀ᶠ L : ℝ in atTop,
      let P₁ := chainP L j; let Q₁ := chainQ L j
      let P₂ := chainP L (j + 1); let Q₂ := chainQ L (j + 1)
      let Δ := chainDelta L
      let Lmax : ℕ := ⌈Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ)⌉₊ + 1
      ((bucketCount P₂ Q₂ Δ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ : ℝ) *
        ((Q₁ : ℝ) ^ 2) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
        (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) *
        (P₂ : ℝ) ^ (-2 * (chainAlpha (j + 1) - chainAlpha j)) ≤ L ^ (-(100 : ℝ)) := fun j hj => by
    have hj21 : j ∈ Finset.range 21 := Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    have hj1_21 : j + 1 ∈ Finset.range 21 := Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    set δα : ℝ := chainAlpha (j + 1) - chainAlpha j
    have hδα_pos : 0 < δα := by dsimp only [δα]; rw [hAlphaDiff j hj]; positivity
    have hAj_pos : 0 < chainExpA j := by linarith [(hExpAB j hj21).1]
    have hAj1_pos : 0 < chainExpA (j + 1) := by linarith [(hExpAB (j + 1) hj1_21).1]
    have hBj_lt : chainExpB j < chainExpA (j + 1) := by linarith [(hExpGap j hj).1]
    have hLmax_exp_lt : chainExpB (j + 1) - chainExpA j < chainExpA (j + 1) := by linarith [(hExpGap j hj).2]
    set γ : ℝ := (chainExpB (j + 1) - chainExpA j + chainExpA (j + 1)) / 2
    have hγ_gt : chainExpB (j + 1) - chainExpA j < γ := by dsimp only [γ]; linarith
    have hγ_lt : γ < chainExpA (j + 1) := by dsimp only [γ]; linarith
    filter_upwards [chain_basic_eventually,
      eventually_rpow_le_mul_rpow hBj_lt (show 0 < δα / 16 by positivity),
      eventually_rpow_le_mul_rpow hγ_lt (show 0 < δα / 16 by positivity),
      eventually_log_pow_le_mul_rpow (k := 1) (ε := γ - (chainExpB (j + 1) - chainExpA j)) (c := 1 / 100) (by linarith) (by norm_num),
      eventually_rpow_mul_exp_neg_rpow_le_one (A := 120) (a := chainExpA (j + 1)) (c := δα / 2) hAj1_pos (by positivity)] with
      L hB hQ1_small hγ_small hlog_small hdec
    intro P₁ Q₁ P₂ Q₂ Δ Lmax
    obtain ⟨hL100, _, h21, _, _, _, _, hΔ⟩ := hB
    have hL_pos : 0 < L := by linarith
    have hP1Q1 := h21 j hj21
    have hP2Q2 := h21 (j + 1) hj1_21
    have hlogP1_pos : 0 < Real.log (P₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P₁))
    have hlogQ1_le : Real.log (Q₁ : ℝ) ≤ L ^ chainExpB j := hP1Q1.2.2.2.2.2
    have hlogQ2_le : Real.log (Q₂ : ℝ) ≤ L ^ chainExpB (j + 1) := hP2Q2.2.2.2.2.2
    -- Bound `Lmax ≤ 8 * L^{b_{j+1} - a_j}`
    have hLmax_le : (Lmax : ℝ) ≤ 8 * L ^ (chainExpB (j + 1) - chainExpA j) := by
      have hlog3Q2 : Real.log (3 * (Q₂ : ℝ)) ≤ 2 * L ^ chainExpB (j + 1) := by
        rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega))]
        have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hge2 : (2 : ℝ) ≤ L ^ chainExpB (j + 1) := by
          have := hP2Q2.2.2.2.2.2
          have h16 : Real.log 16 ≤ Real.log (Q₂ : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ Q₂))
          have h2_16 : (2 : ℝ) ≤ Real.log 16 := by
            have : Real.exp 2 < 16 := by
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
              have h3' : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
              linarith [mul_lt_mul'' h3' h3' (Real.exp_pos 1).le (Real.exp_pos 1).le]
            simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 2) this).le
          linarith only [this, h16, h2_16]
        linarith only [h3, hge2, hlogQ2_le]
      have hrat : Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ) ≤ 4 * L ^ (chainExpB (j + 1) - chainExpA j) := by
        calc _ ≤ (2 * L ^ chainExpB (j + 1)) / (L ^ chainExpA j / 2) :=
              div_le_div₀ (by positivity) hlog3Q2 (by positivity) hP1Q1.2.2.1
          _ = 4 * (L ^ chainExpB (j + 1) / L ^ chainExpA j) := by ring
          _ = 4 * L ^ (chainExpB (j + 1) - chainExpA j) := by rw [Real.rpow_sub hL_pos]
      have hnn : 0 ≤ Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * Q₂))) hlogP1_pos.le
      have hge1 : (1 : ℝ) ≤ L ^ (chainExpB (j + 1) - chainExpA j) :=
        Real.one_le_rpow (by linarith only [hL100])
          (by linarith only [hAj_pos, hAj1_pos, hBj_lt, (hExpAB (j + 1) hj1_21).2.2, (hExpAB j hj21).2.2])
      have hcl := (Nat.ceil_lt_add_one hnn).le
      dsimp only [Lmax]; push_cast; linarith only [hrat, hge1, hcl]
    -- Bound `R_1, R_2 ≤ 4 * L^2`, `(2 + (Lmax + log(6 Q_1))^2) ≤ L^5`
    have hR1 : (bucketCount P₁ Q₁ Δ : ℝ) ≤ 4 * L ^ (2 : ℝ) := by
      have h1 := bucketCount_le_add_two (by omega : 1 ≤ P₁) hP1Q1.2.1 (Δ := Δ)
      have hlog : Real.log ((Q₁ : ℝ) / (P₁ : ℝ)) ≤ L := by
        rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
        have hQle : L ^ chainExpB j ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) ((hExpAB j hj21).2.1.trans (by norm_num))).trans (Real.rpow_one L).le
        linarith only [hP1Q1.2.2.2.2.2, hQle, Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₁) : (1 : ℝ) ≤ (P₁ : ℝ))]
      have hΔL : (Δ : ℝ) ≤ 2 * L := hΔ.2.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by norm_num)).trans (Real.rpow_one L).le) (by norm_num))
      have hlog_nn : 0 ≤ Real.log ((Q₁ : ℝ) / (P₁ : ℝ)) :=
        Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega : 0 < P₁))).mpr (by exact_mod_cast hP1Q1.2.1))
      rw [Real.rpow_two]; nlinarith only [h1, hlog, hΔL, hlog_nn, hL100]
    have hR2 : (bucketCount P₂ Q₂ Δ : ℝ) ≤ 4 * L ^ (2 : ℝ) := by
      have h1 := bucketCount_le_add_two (by omega : 1 ≤ P₂) hP2Q2.2.1 (Δ := Δ)
      have hlog : Real.log ((Q₂ : ℝ) / (P₂ : ℝ)) ≤ L := by
        rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
        have hQle : L ^ chainExpB (j + 1) ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) ((hExpAB (j + 1) hj1_21).2.1.trans (by norm_num))).trans (Real.rpow_one L).le
        linarith only [hP2Q2.2.2.2.2.2, hQle, Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₂) : (1 : ℝ) ≤ (P₂ : ℝ))]
      have hΔL : (Δ : ℝ) ≤ 2 * L := hΔ.2.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by norm_num)).trans (Real.rpow_one L).le) (by norm_num))
      have hlog_nn : 0 ≤ Real.log ((Q₂ : ℝ) / (P₂ : ℝ)) :=
        Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega : 0 < P₂))).mpr (by exact_mod_cast hP2Q2.2.1))
      rw [Real.rpow_two]; nlinarith only [h1, hlog, hΔL, hlog_nn, hL100]
    have hpoly_le : ((bucketCount P₂ Q₂ Δ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ : ℝ) *
        (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) ≤ L ^ (20 : ℝ) := by
      have hLmax_L : (Lmax : ℝ) ≤ 8 * L := hLmax_le.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by linarith only [(hExpAB (j + 1) hj1_21).2.1, hAj_pos])).trans (Real.rpow_one L).le) (by norm_num))
      have hlog6Q : Real.log (6 * (Q₁ : ℝ)) ≤ 2 * L := by
        rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega))]
        have h6 : Real.log 6 ≤ 6 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have hQle : L ^ chainExpB j ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) ((hExpAB j hj21).2.1.trans (by norm_num))).trans (Real.rpow_one L).le
        linarith only [hP1Q1.2.2.2.2.2, h6, hQle, hL100]
      have hbr : 2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2 ≤ 200 * L ^ (2 : ℝ) := by
        have hnn : 0 ≤ (Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ)) := add_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 6 * Q₁)))
        have hsq := pow_le_pow_left₀ hnn (show (Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ)) ≤ 10 * L by linarith only [hLmax_L, hlog6Q]) 2
        rw [Real.rpow_two]; nlinarith only [hsq, hL100]
      have hR2sq : (bucketCount P₂ Q₂ Δ : ℝ) ^ 2 ≤ 16 * L ^ (4 : ℝ) := by
        calc (bucketCount P₂ Q₂ Δ : ℝ) ^ 2 ≤ (4 * L ^ (2 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR2 2
          _ = 16 * (L ^ (2 : ℝ)) ^ (2 : ℕ) := by ring
          _ = 16 * L ^ (4 : ℝ) := by rw [← Real.rpow_natCast (L ^ (2 : ℝ)) 2, ← Real.rpow_mul hL_pos.le]; norm_num
      have hconst : (12800 : ℝ) ≤ L ^ (12 : ℝ) := by
        have h1 : (12800 : ℝ) ≤ L ^ (12 : ℕ) :=
          (by norm_num : (12800 : ℝ) ≤ (100 : ℝ) ^ (12 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hL100 12)
        rwa [← Real.rpow_natCast L 12] at h1
      calc _ ≤ (16 * L ^ (4 : ℝ)) * (4 * L ^ (2 : ℝ)) * (200 * L ^ (2 : ℝ)) := by gcongr
        _ = 12800 * (L ^ (4 : ℝ) * L ^ (2 : ℝ) * L ^ (2 : ℝ)) := by ring
        _ ≤ L ^ (12 : ℝ) * (L ^ (4 : ℝ) * L ^ (2 : ℝ) * L ^ (2 : ℝ)) := mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = L ^ (20 : ℝ) := by rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
    -- Exponential factors: `Q₁^2 * exp(2 Lmax) * (6 Lmax + 9)^Lmax ≤ exp((δα / 2) * L^{a_{j+1}})`
    have hexp_fac : ((Q₁ : ℝ) ^ 2) * (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) ≤
        Real.exp ((δα / 2) * L ^ chainExpA (j + 1)) := by
      have hQ1_sq : (Q₁ : ℝ) ^ 2 ≤ Real.exp (2 * L ^ chainExpB j) := by
        have h1 : (Q₁ : ℝ) ≤ Real.exp (L ^ chainExpB j) := Nat.floor_le (Real.exp_pos _).le
        calc (Q₁ : ℝ) ^ 2 ≤ (Real.exp (L ^ chainExpB j)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          _ = Real.exp (2 * L ^ chainExpB j) := by rw [← Real.exp_nat_mul]; norm_num
      have h6L : 6 * (Lmax : ℝ) + 9 ≤ Real.exp (2 * Real.log L) := by
        have hLmax_L : (Lmax : ℝ) ≤ 8 * L := hLmax_le.trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(hExpAB (j + 1) hj1_21).2.1, hAj_pos])).trans (Real.rpow_one L).le) (by norm_num))
        have h1 : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]; congr 1; push_cast; ring
        rw [h1]; nlinarith
      have hpow_fac : Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax ≤ Real.exp (4 * (Lmax : ℝ) * Real.log L) := by
        have h1 : (6 * (Lmax : ℝ) + 9) ^ Lmax ≤ Real.exp (2 * (Lmax : ℝ) * Real.log L) :=
          (pow_le_pow_left₀ (by positivity) h6L Lmax).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
        calc _ ≤ Real.exp (2 * (Lmax : ℝ)) * Real.exp (2 * (Lmax : ℝ) * Real.log L) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = Real.exp (2 * (Lmax : ℝ) + 2 * (Lmax : ℝ) * Real.log L) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (4 * (Lmax : ℝ) * Real.log L) := by
              refine Real.exp_le_exp.mpr ?_
              have hlog1 : 1 ≤ Real.log L := by
                have he : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
                simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
              nlinarith [Nat.cast_nonneg (α := ℝ) Lmax]
      have h4Llog : 4 * (Lmax : ℝ) * Real.log L ≤ (δα / 4) * L ^ chainExpA (j + 1) := by
        simp only [pow_one] at hlog_small
        have h1 : 4 * (Lmax : ℝ) * Real.log L ≤ 4 * (8 * L ^ (chainExpB (j + 1) - chainExpA j)) * ((1 / 100 : ℝ) * L ^ (γ - (chainExpB (j + 1) - chainExpA j))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLmax_le (by norm_num)) hlog_small (Real.log_nonneg (by linarith)) (by positivity)
        have h2 : 4 * (8 * L ^ (chainExpB (j + 1) - chainExpA j)) * ((1 / 100 : ℝ) * L ^ (γ - (chainExpB (j + 1) - chainExpA j))) =
            (32 / 100 : ℝ) * L ^ γ := by
          rw [show 4 * (8 * L ^ (chainExpB (j + 1) - chainExpA j)) * ((1 / 100 : ℝ) * L ^ (γ - (chainExpB (j + 1) - chainExpA j))) =
            (32 / 100 : ℝ) * (L ^ (chainExpB (j + 1) - chainExpA j) * L ^ (γ - (chainExpB (j + 1) - chainExpA j))) by ring,
            ← Real.rpow_add hL_pos, add_sub_cancel]
        linarith [h1.trans_eq h2]
      calc ((Q₁ : ℝ) ^ 2) * (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax)
          ≤ Real.exp (2 * L ^ chainExpB j) * Real.exp (4 * (Lmax : ℝ) * Real.log L) :=
            mul_le_mul hQ1_sq hpow_fac (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 * L ^ chainExpB j + 4 * (Lmax : ℝ) * Real.log L) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((δα / 2) * L ^ chainExpA (j + 1)) := Real.exp_le_exp.mpr (by linarith)
    have hP2_pow : (P₂ : ℝ) ^ (-2 * δα) ≤ Real.exp (-δα * L ^ chainExpA (j + 1)) := by
      have hP2_pos : (0 : ℝ) < (P₂ : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.rpow_def_of_pos hP2_pos]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hP2Q2.2.2.1 (show 0 ≤ 2 * δα by positivity)
      linarith
    have hrearr : ((bucketCount P₂ Q₂ Δ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ : ℝ) * ((Q₁ : ℝ) ^ 2) *
          (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
          (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) * (P₂ : ℝ) ^ (-2 * δα) =
        (((bucketCount P₂ Q₂ Δ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ : ℝ) * (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2)) *
          (((Q₁ : ℝ) ^ 2) * (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax)) * (P₂ : ℝ) ^ (-2 * δα) := by ring
    rw [hrearr]
    calc _ ≤ L ^ (20 : ℝ) * Real.exp ((δα / 2) * L ^ chainExpA (j + 1)) * Real.exp (-δα * L ^ chainExpA (j + 1)) := by gcongr
      _ = L ^ (-(100 : ℝ)) * (L ^ (120 : ℝ) * Real.exp (-(δα / 2) * L ^ chainExpA (j + 1))) := by
          rw [mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.rpow_add hL_pos]; congr 1; · norm_num
          · congr 1; ring
      _ ≤ L ^ (-(100 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = L ^ (-(100 : ℝ)) := mul_one _
  filter_upwards [hj0, (Filter.eventually_all_finset (Finset.range 20)).mpr hj_step] with L h0 h20
  exact ⟨h0, h20⟩

/-- Elementary triangle-squared split: `‖a‖² ≤ 2 * ‖a - b‖² + 2 * ‖b‖²`. -/
lemma norm_sq_le_two_sub_add_two (a b : ℂ) :
    ‖a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by simpa [sub_add_cancel] using norm_add_le (a - b) b
  have h2 := pow_le_pow_left₀ (norm_nonneg a) h1 2
  nlinarith [sq_nonneg (‖a - b‖ - ‖b‖)]

/-- Partition slice: elements `t ∈ 𝒯` whose first index with `P j t` is `j`. -/
noncomputable def partitionSlice (𝒯 : Finset ℝ) (P : ℕ → ℝ → Prop) (j : ℕ) : Finset ℝ :=
  @Finset.filter ℝ (fun t => P j t ∧ ∀ i < j, ¬ P i t) (Classical.decPred _) 𝒯

/-- Partition complement: elements `t ∈ 𝒯` failing `P j t` for all `j < N`. -/
noncomputable def partitionRest (N : ℕ) (𝒯 : Finset ℝ) (P : ℕ → ℝ → Prop) : Finset ℝ :=
  @Finset.filter ℝ (fun t => ∀ j < N, ¬ P j t) (Classical.decPred _) 𝒯

lemma mem_partitionSlice {𝒯 : Finset ℝ} {P : ℕ → ℝ → Prop} {j : ℕ} {t : ℝ} :
    t ∈ partitionSlice 𝒯 P j ↔ t ∈ 𝒯 ∧ P j t ∧ ∀ i < j, ¬ P i t :=
  @Finset.mem_filter ℝ (fun t => P j t ∧ ∀ i < j, ¬ P i t) (Classical.decPred _) 𝒯 t

lemma mem_partitionRest {N : ℕ} {𝒯 : Finset ℝ} {P : ℕ → ℝ → Prop} {t : ℝ} :
    t ∈ partitionRest N 𝒯 P ↔ t ∈ 𝒯 ∧ ∀ j < N, ¬ P j t :=
  @Finset.mem_filter ℝ (fun t => ∀ j < N, ¬ P j t) (Classical.decPred _) 𝒯 t

/-- Partition of a finite set `𝒯` by first small-bucket index `j ∈ {0, ..., N - 1}`, plus `𝒰 = 𝒯_S ∪ 𝒯_L`. -/
lemma sum_le_partition (N : ℕ) {𝒯 : Finset ℝ} {f : ℝ → ℝ} (hf : ∀ t ∈ 𝒯, 0 ≤ f t)
    (P : ℕ → ℝ → Prop) (Pstar : ℝ → Prop) :
    ∑ t ∈ 𝒯, f t ≤
      (∑ j ∈ Finset.range N, ∑ t ∈ partitionSlice 𝒯 P j, f t) +
      (∑ t ∈ (partitionRest N 𝒯 P).filter Pstar, f t) +
      (∑ t ∈ (partitionRest N 𝒯 P).filter (fun t => ¬ Pstar t), f t) := by
  set T0 := partitionSlice 𝒯 P
  set U := partitionRest N 𝒯 P
  have hU_split : ∑ t ∈ U, f t = (∑ t ∈ U.filter Pstar, f t) + ∑ t ∈ U.filter (fun t => ¬ Pstar t), f t :=
    (Finset.sum_filter_add_sum_filter_not U Pstar f).symm
  rw [add_assoc, ← hU_split]
  have hcov : 𝒯 ⊆ (Finset.range N).biUnion T0 ∪ U := fun t ht => by
    by_cases hex : ∃ j < N, P j t
    · let j₀ := Nat.find hex
      have hj₀ : j₀ < N ∧ P j₀ t := Nat.find_spec hex
      have hmin : ∀ i < j₀, ¬ P i t := fun i hi hPi => Nat.find_min hex hi ⟨by omega, hPi⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_range.mpr hj₀.1,
        mem_partitionSlice.mpr ⟨ht, hj₀.2, hmin⟩⟩)
    · exact Finset.mem_union_right _ (mem_partitionRest.mpr ⟨ht, fun j hj hPj => hex ⟨j, hj, hPj⟩⟩)
  have hdisj_T0 : ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint T0 := fun i _ j _ hne =>
    Finset.disjoint_left.mpr fun t h1 h2 => by
      have m1 := (mem_partitionSlice.mp h1).2
      have m2 := (mem_partitionSlice.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact m2.2 i hlt m1.1
      · exact m1.2 j hgt m2.1
  have hdisj_U : Disjoint ((Finset.range N).biUnion T0) U :=
    Finset.disjoint_left.mpr fun t h1 h2 => by
      obtain ⟨j, hj, ht⟩ := Finset.mem_biUnion.mp h1
      exact (mem_partitionRest.mp h2).2 j (Finset.mem_range.mp hj) (mem_partitionSlice.mp ht).2.1
  calc ∑ t ∈ 𝒯, f t
      ≤ ∑ t ∈ (Finset.range N).biUnion T0 ∪ U, f t := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hcov fun t ht _ => ?_
        rcases Finset.mem_union.mp ht with h1 | h2
        · obtain ⟨j, _, ht'⟩ := Finset.mem_biUnion.mp h1; exact hf t (mem_partitionSlice.mp ht').1
        · exact hf t (mem_partitionRest.mp h2).1
    _ = (∑ t ∈ (Finset.range N).biUnion T0, f t) + ∑ t ∈ U, f t := Finset.sum_union hdisj_U
    _ = (∑ j ∈ Finset.range N, ∑ t ∈ T0 j, f t) + ∑ t ∈ U, f t := by rw [Finset.sum_biUnion hdisj_T0]

/-- Concrete non-vacuity witness for `QuantProp1Prefactors`. -/
example :
    (bucketCount 4 4 1 : ℝ) ≤ (1 : ℝ) * Real.log ((4 : ℝ) / (4 : ℝ)) + 2 :=
  bucketCount_le_add_two (by omega) le_rfl

end BallotBessel.ShortExpSum
