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
import BallotBessel.ShortExpSum.QuantProp1Prefactors

/-!
# Unconditional Cardinality Bounds for `𝒰` and `𝒯_L` (`QuantProp1Card`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
large-values cardinality bounds (`last_regime_card_bounds`) for the final regimes `𝒯_S` and `𝒯_L`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Filter
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

private lemma two_add_three_pow_le_five_pow {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) + (3 : ℝ) ^ k ≤ (5 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    have h3m : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]; nlinarith only [ih, h3m]

set_option maxHeartbeats 1200000 in
/-- **Unconditional Cardinality Bounds for `𝒰` (`𝒯_S`) and `𝒯_L` (`last_regime_card_bounds`):**
For any `c_V > 0`, there exists `X₀ ≥ 100` such that for all `X ≥ X₀`, `L := Real.log X`,
all `X' ∈ [X^{1/4}, 2 * X]`, `1 ≤ T ≤ X'`, all `q ≥ 1`, `χ mod q`, and any `1`-separated `𝒯 ⊆ [-T, T]`:
1. If every `t ∈ 𝒯` has a large bucket on `[P_{20}, Q_{20}]` (`> L_r^{-α_{20}}`), then
   `(𝒯.card : ℝ) * (X' / (3 * starQ L)) ^ (-(1 / 10^10)) * (T + 2) ^ (2 / 10^11) ≤ 1`.
2. If every `t ∈ 𝒯` has a bucket on `[P_*, Q_*]` with `> L^{-100}`, then
   `(𝒯.card : ℝ) * exp(-c_V * log(starP L) / (log(9 * starQ L + T + 16))^{3/4}) * (log(9 * starQ L + T + 16))^2 ≤ 1`. -/
theorem last_regime_card_bounds (c_V : ℝ) (hcV : 0 < c_V) :
    ∃ X₀ : ℝ, 100 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        let L : ℝ := Real.log X
        ∀ X' : ℝ, X ^ (1 / 4 : ℝ) ≤ X' → X' ≤ 2 * X →
          ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),
            1 ≤ T → T ≤ X' →
            (∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) →
              (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
              (∀ t ∈ 𝒯, ∃ r ∈ Finset.range (bucketCount (chainP L 20) (chainQ L 20) (chainDelta L)),
                (bucketLeft (chainP L 20) (chainDelta L) r) ^ (-chainAlpha 20) <
                  ‖primeBucketPoly χ (chainP L 20) (chainQ L 20) (chainDelta L) r t‖) →
              (𝒯.card : ℝ) * (X' / (3 * (starQ L : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) *
                (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ) ≤ 1) ∧
            (∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) →
              (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
              (∀ t ∈ 𝒯, ∃ r ∈ Finset.range (bucketCount (starP L) (starQ L) (chainDelta L)),
                L ^ (-(100 : ℝ)) < ‖primeBucketPoly χ (starP L) (starQ L) (chainDelta L) r t‖) →
              (𝒯.card : ℝ) *
                Real.exp (-c_V * Real.log (starP L : ℝ) / (Real.log (9 * (starQ L : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
                (Real.log (9 * (starQ L : ℝ) + T + 16)) ^ 2 ≤ 1) := by
  obtain ⟨C_MV, hC_MV, hlv⟩ := prime_bucket_large_values_card
  obtain ⟨hExpAB, _, _, hAlpha, _⟩ := chainExp_props
  have hA20_ge : 1 / 4 ≤ chainExpA 20 := by unfold chainExpA; norm_num
  have hB20_le : chainExpB 20 ≤ 7 / 10 := (hExpAB 20 (Finset.mem_range.mpr (by omega))).2.1
  have hα20_lt : chainAlpha 20 < 1 / (10 : ℝ) ^ 11 := (hAlpha 20 (Finset.mem_range.mpr (by omega))).2
  -- Filter threshold on `L = Real.log X`
  have hev : ∀ᶠ L : ℝ in atTop,
      100 ≤ L ∧
      (∀ j ∈ Finset.range 21, 16 ≤ chainP L j ∧ chainP L j ≤ chainQ L j ∧
        L ^ chainExpA j / 2 ≤ Real.log (chainP L j : ℝ) ∧ Real.log (chainP L j : ℝ) ≤ L ^ chainExpA j ∧
        L ^ chainExpB j / 2 ≤ Real.log (chainQ L j : ℝ) ∧ Real.log (chainQ L j : ℝ) ≤ L ^ chainExpB j) ∧
      (16 ≤ starP L ∧ starP L ≤ starQ L ∧ L ^ (1999 / 2000 : ℝ) / 2 ≤ Real.log (starP L : ℝ) ∧
        Real.log (starQ L : ℝ) ≤ L / (500 * Real.log L)) ∧
      (3 * (starQ L : ℝ) ≤ Real.exp (L / 400)) ∧
      (1 ≤ chainDelta L ∧ (chainDelta L : ℝ) ≤ 2 * L ^ (1 / 1000 : ℝ)) ∧
      (Real.log (max C_MV 1) + 10 * Real.log L + 20 * L ^ (3 / 4 : ℝ) * Real.log L + 2 * L ^ (7 / 10 : ℝ) ≤
        (1 / (10 : ℝ) ^ 12) * (L / 4)) ∧
      (Real.log (max C_MV 1) + 10 * Real.log L + 2000 * L ^ (1 / 2000 : ℝ) * Real.log L ≤
        (c_V / 8) * L ^ (1 / 4 - 1 / 2000 : ℝ)) := by
    filter_upwards [chain_basic_eventually,
      eventually_log_pow_le_mul_rpow (k := 1) (ε := 1 / 8) (c := 1 / (1000 * (10 : ℝ) ^ 12)) (by norm_num) (by positivity),
      eventually_rpow_le_mul_rpow (a := 7 / 8) (b := 1) (c := 1 / (100 * (10 : ℝ) ^ 12)) (by norm_num) (by positivity),
      eventually_rpow_le_mul_rpow (a := 7 / 10) (b := 1) (c := 1 / (100 * (10 : ℝ) ^ 12)) (by norm_num) (by positivity),
      eventually_log_pow_le_mul_rpow (k := 1) (ε := 1 / 100) (c := c_V / 1000000) (by norm_num) (by positivity),
      eventually_rpow_le_mul_rpow (a := 1 / 2000 + 1 / 100) (b := 1 / 4 - 1 / 2000) (c := 1 / 10) (by norm_num) (by norm_num),
      eventually_ge_atTop (max 100 ((100 * (10 : ℝ) ^ 12 * (Real.log (max C_MV 1) + 1)) +
        ((100 * (Real.log (max C_MV 1) + 1) / c_V) ^ (8 : ℕ))))] with
      L hB hlg1 hpow1 hpow2 hlg2 hpow3 hLbig
    obtain ⟨hL100, _, h21, _, hst, _, h3stQ, hΔ⟩ := hB
    have hL_pos : 0 < L := by linarith
    simp only [pow_one] at hlg1 hlg2
    have hlogC_nn : 0 ≤ Real.log (max C_MV 1) := Real.log_nonneg (le_max_right _ _)
    have hbd1 : Real.log (max C_MV 1) + 10 * Real.log L + 20 * L ^ (3 / 4 : ℝ) * Real.log L + 2 * L ^ (7 / 10 : ℝ) ≤
        (1 / (10 : ℝ) ^ 12) * (L / 4) := by
      have h1 : Real.log (max C_MV 1) ≤ (1 / (100 * (10 : ℝ) ^ 12)) * L := by
        have hbig1 : 100 * (10 : ℝ) ^ 12 * (Real.log (max C_MV 1) + 1) ≤ L :=
          (le_add_of_nonneg_right (by positivity)).trans ((le_max_right _ _).trans hLbig)
        have : Real.log (max C_MV 1) ≤ L / (100 * (10 : ℝ) ^ 12) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        linarith [show (1 / (100 * (10 : ℝ) ^ 12)) * L = L / (100 * (10 : ℝ) ^ 12) by ring]
      have h2 : 10 * Real.log L ≤ (1 / (100 * (10 : ℝ) ^ 12)) * L := by
        have hge : L ^ (1 / 8 : ℝ) ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one L).le
        have hmul := mul_le_mul_of_nonneg_left hlg1 (by norm_num : (0 : ℝ) ≤ 10)
        have hmul2 := mul_le_mul_of_nonneg_left hge (show (0 : ℝ) ≤ 10 * (1 / (1000 * (10 : ℝ) ^ 12)) by positivity)
        linarith
      have h3 : 20 * L ^ (3 / 4 : ℝ) * Real.log L ≤ (20 / (1000 * (10 : ℝ) ^ 12)) * L ^ (7 / 8 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlg1 (show (0 : ℝ) ≤ 20 * L ^ (3 / 4 : ℝ) by positivity)
        have hrw : 20 * L ^ (3 / 4 : ℝ) * (1 / (1000 * (10 : ℝ) ^ 12) * L ^ (1 / 8 : ℝ)) =
            (20 / (1000 * (10 : ℝ) ^ 12)) * (L ^ (3 / 4 : ℝ) * L ^ (1 / 8 : ℝ)) := by ring
        rw [hrw, ← Real.rpow_add hL_pos, show (3 / 4 : ℝ) + 1 / 8 = 7 / 8 by norm_num] at hmul
        exact hmul
      have h3' : 20 * L ^ (3 / 4 : ℝ) * Real.log L ≤ (20 / (1000 * (10 : ℝ) ^ 12)) * L := by
        have hge : L ^ (7 / 8 : ℝ) ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one L).le
        exact h3.trans (mul_le_mul_of_nonneg_left hge (by positivity))
      rw [Real.rpow_one] at hpow1 hpow2
      linarith only [h1, h2, h3', hpow2, hL_pos]
    have hbd2 : Real.log (max C_MV 1) + 10 * Real.log L + 2000 * L ^ (1 / 2000 : ℝ) * Real.log L ≤
        (c_V / 8) * L ^ (1 / 4 - 1 / 2000 : ℝ) := by
      have hL_pow18 : (100 * (Real.log (max C_MV 1) + 1) / c_V) ≤ L ^ (1 / 8 : ℝ) := by
        have hbig2 : (100 * (Real.log (max C_MV 1) + 1) / c_V) ^ (8 : ℕ) ≤ L :=
          (le_add_of_nonneg_left (by positivity)).trans ((le_max_right _ _).trans hLbig)
        have h := Real.rpow_le_rpow (by positivity) hbig2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      have hnn_cL : 0 ≤ c_V * L ^ (1 / 4 - 1 / 2000 : ℝ) := by positivity
      have h1 : Real.log (max C_MV 1) ≤ (c_V / 100) * L ^ (1 / 4 - 1 / 2000 : ℝ) := by
        have hge : L ^ (1 / 8 : ℝ) ≤ L ^ (1 / 4 - 1 / 2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h1' := (div_le_iff₀ hcV).mp (hL_pow18.trans hge)
        linarith only [h1']
      have h2 : 10 * Real.log L ≤ (c_V / 100) * L ^ (1 / 4 - 1 / 2000 : ℝ) := by
        have hge : L ^ (1 / 100 : ℝ) ≤ L ^ (1 / 4 - 1 / 2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h2' := mul_le_mul_of_nonneg_left (hlg2.trans (mul_le_mul_of_nonneg_left hge (by positivity))) (by norm_num : (0 : ℝ) ≤ 10)
        linarith only [h2', hnn_cL]
      have h3 : 2000 * L ^ (1 / 2000 : ℝ) * Real.log L ≤ (c_V / 50) * L ^ (1 / 4 - 1 / 2000 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlg2 (show (0 : ℝ) ≤ 2000 * L ^ (1 / 2000 : ℝ) by positivity)
        have hrw : 2000 * L ^ (1 / 2000 : ℝ) * (c_V / 1000000 * L ^ (1 / 100 : ℝ)) =
            (c_V / 500) * (L ^ (1 / 2000 : ℝ) * L ^ (1 / 100 : ℝ)) := by ring
        rw [hrw, ← Real.rpow_add hL_pos] at hmul
        have h3a := hmul.trans (mul_le_mul_of_nonneg_left hpow3 (by positivity))
        linarith only [h3a, hnn_cL]
      linarith only [h1, h2, h3, hnn_cL]
    exact ⟨hL100, h21, ⟨hst.1, hst.2.1, hst.2.2.2.1, hst.2.2.2.2.2.2⟩, h3stQ, hΔ, hbd1, hbd2⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L₀, hL₀⟩ := hev
  refine ⟨max 100 (Real.exp L₀), le_max_left _ _, fun X hX => ?_⟩
  intro L X' hX'_lo hX'_hi q _ χ T hT1 hTX'
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ X := (le_max_right _ _).trans hX
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) h1
  obtain ⟨hL100, h21, hst, h3stQ, hΔ, hbd1, hbd2⟩ := hL₀ L hL_ge
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hX)
  have hX'_pos : 0 < X' := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hX'_lo
  have hlogX'_lo : L / 4 ≤ Real.log X' := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hX'_lo
    rw [Real.log_rpow hX_pos] at h; dsimp only [L]; linarith
  have hlogX'_hi : Real.log X' ≤ 2 * L := by
    have h := Real.log_le_log hX'_pos hX'_hi
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [L]; linarith
  have hlogX'_pos : 0 < Real.log X' := by linarith
  constructor
  · -- Part 1: `𝒰` cardinality bound via `prime_bucket_large_values_card` on `[P_{20}, Q_{20}]`
    intro 𝒯 h𝒯_bd h𝒯_sep h𝒯_big
    set P₂₀ := chainP L 20; set Q₂₀ := chainQ L 20; set Δ := chainDelta L
    set R₂₀ := bucketCount P₂₀ Q₂₀ Δ
    have h20 := h21 20 (Finset.mem_range.mpr (by omega))
    -- Union bound over `r ∈ range R₂₀`
    have hcard_union : (𝒯.card : ℝ) ≤ ∑ r ∈ Finset.range R₂₀,
        ((𝒯.filter (fun t => (bucketLeft P₂₀ Δ r) ^ (-chainAlpha 20) < ‖primeBucketPoly χ P₂₀ Q₂₀ Δ r t‖)).card : ℝ) := by
      have hsub : 𝒯 ⊆ (Finset.range R₂₀).biUnion (fun r =>
          𝒯.filter (fun t => (bucketLeft P₂₀ Δ r) ^ (-chainAlpha 20) < ‖primeBucketPoly χ P₂₀ Q₂₀ Δ r t‖)) := fun t ht => by
        obtain ⟨r, hr, hbig⟩ := h𝒯_big t ht
        exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨ht, hbig⟩⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hper_r : ∀ r ∈ Finset.range R₂₀,
        ((𝒯.filter (fun t => (bucketLeft P₂₀ Δ r) ^ (-chainAlpha 20) < ‖primeBucketPoly χ P₂₀ Q₂₀ Δ r t‖)).card : ℝ) ≤
          Real.exp (Real.log (max C_MV 1) + 7 * Real.log L + 20 * L ^ (3 / 4 : ℝ) * Real.log L + 2 * L ^ (7 / 10 : ℝ)) *
            X' ^ (2 * chainAlpha 20) := fun r hr => by
      set 𝒯_r := 𝒯.filter (fun t => (bucketLeft P₂₀ Δ r) ^ (-chainAlpha 20) < ‖primeBucketPoly χ P₂₀ Q₂₀ Δ r t‖)
      set L_r := bucketLeft P₂₀ Δ r
      have hLr_geP : (P₂₀ : ℝ) ≤ L_r := by unfold L_r bucketLeft; exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp (by positivity))
      have hLr_le3Q : L_r ≤ 3 * (Q₂₀ : ℝ) := bucketLeft_le_three_mul (by omega) h20.2.1 hΔ.1 (Finset.mem_range.mp hr)
      have hLr_pos : 0 < L_r := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < P₂₀)) hLr_geP
      have hlogLr_ge : L ^ (1 / 4 : ℝ) / 2 ≤ Real.log L_r := by
        have h1 : L ^ (1 / 4 : ℝ) ≤ L ^ chainExpA 20 := Real.rpow_le_rpow_of_exponent_le (by linarith) hA20_ge
        have h2 : Real.log (P₂₀ : ℝ) ≤ Real.log L_r := Real.log_le_log (by exact_mod_cast (by omega : 0 < P₂₀)) hLr_geP
        linarith [h20.2.2.1]
      have hlogLr_pos : 0 < Real.log L_r := lt_of_lt_of_le (by positivity) hlogLr_ge
      set k : ℕ := ⌊Real.log X' / Real.log L_r⌋₊ + 1
      have hk1 : 1 ≤ k := by omega
      have hk_le : (k : ℝ) ≤ 5 * L ^ (3 / 4 : ℝ) := by
        have hrat : Real.log X' / Real.log L_r ≤ 4 * L ^ (3 / 4 : ℝ) := by
          calc Real.log X' / Real.log L_r ≤ (2 * L) / (L ^ (1 / 4 : ℝ) / 2) :=
                div_le_div₀ (by positivity) hlogX'_hi (by positivity) hlogLr_ge
            _ = 4 * (L ^ (1 : ℝ) / L ^ (1 / 4 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = 4 * L ^ (3 / 4 : ℝ) := by rw [← Real.rpow_sub hL_pos]; norm_num
        have h1 : (⌊Real.log X' / Real.log L_r⌋₊ : ℝ) ≤ 4 * L ^ (3 / 4 : ℝ) := (Nat.floor_le (by positivity)).trans hrat
        have hge1 : (1 : ℝ) ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        dsimp only [k]; push_cast; linarith
      have hX'_le_Lrk : X' ≤ L_r ^ k := by
        have hlt := Nat.lt_floor_add_one (Real.log X' / Real.log L_r)
        have hmul : Real.log X' ≤ (k : ℝ) * Real.log L_r := (div_le_iff₀ hlogLr_pos).mp (by dsimp only [k]; push_cast; linarith)
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hLr_pos, ← Real.exp_log hX'_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      have hLrk_le : L_r ^ k ≤ X' * (3 * (Q₂₀ : ℝ)) := by
        have hkm1 : ((k - 1 : ℕ) : ℝ) * Real.log L_r ≤ Real.log X' := by
          have : (k - 1 : ℕ) = ⌊Real.log X' / Real.log L_r⌋₊ := by dsimp only [k]; omega
          rw [this]; exact (le_div_iff₀ hlogLr_pos).mp (Nat.floor_le (by positivity))
        have hpow_m1 : L_r ^ (k - 1) ≤ X' := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hLr_pos, ← Real.exp_log hX'_pos]
          exact Real.exp_le_exp.mpr (by linarith)
        calc L_r ^ k = L_r ^ (k - 1) * L_r := by rw [← pow_succ, show k - 1 + 1 = k by omega]
          _ ≤ X' * (3 * (Q₂₀ : ℝ)) := mul_le_mul hpow_m1 hLr_le3Q hLr_pos.le hX'_pos.le
      have hV_pos : 0 < L_r ^ (-chainAlpha 20) := Real.rpow_pos_of_pos hLr_pos _
      have hlv_r := hlv χ (P := P₂₀) (Q := Q₂₀) (Δ := Δ) (r := r) (k := k) (T := T) (V := L_r ^ (-chainAlpha 20))
        (by omega) h20.2.1 hΔ.1 (Finset.mem_range.mp hr) (by linarith) hV_pos hk1 𝒯_r
        (fun t ht => h𝒯_bd t (Finset.mem_filter.mp ht).1)
        (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne)
        (fun t ht => (Finset.mem_filter.mp ht).2.le)
      -- Divide by `V^(2k) = L_r^(-2 α₂₀ k)` → multiply by `L_r^(2 α₂₀ k) ≤ (X' * 3 Q₂₀)^(2 α₂₀)`!
      have hV_inv : (L_r ^ (-chainAlpha 20)) ^ (2 * k) = (L_r ^ (2 * chainAlpha 20 * (k : ℝ)))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLr_pos.le, ← Real.rpow_neg hLr_pos.le]; congr 1; push_cast; ring
      have hcard_mul : (𝒯_r.card : ℝ) ≤
          C_MV * (T + 1 + (3 * L_r) ^ k) * (2 + 4 * (k : ℝ) ^ 2) * (k : ℝ) ^ k *
            (20 / (L_r * Real.log (P₂₀ : ℝ))) ^ k * L_r ^ (2 * chainAlpha 20 * (k : ℝ)) := by
        rw [hV_inv] at hlv_r
        have hpos_pow := Real.rpow_pos_of_pos hLr_pos (2 * chainAlpha 20 * (k : ℝ))
        have hmul := mul_le_mul_of_nonneg_right hlv_r hpos_pow.le
        rwa [mul_assoc, inv_mul_cancel₀ hpos_pow.ne', mul_one] at hmul
      -- Bound `(T + 1 + (3 L_r)^k) * (20 / (L_r * log P₂₀))^k ≤ (2 + 3^k) * 20^k ≤ (60)^k`
      have hcancel : (T + 1 + (3 * L_r) ^ k) * (20 / (L_r * Real.log (P₂₀ : ℝ))) ^ k ≤ (100 : ℝ) ^ k := by
        have hlogP20_ge1 : (1 : ℝ) ≤ Real.log (P₂₀ : ℝ) := by
          have : (2 : ℝ) ≤ (P₂₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ P₂₀)
          have h16 : (16 : ℝ) ≤ (P₂₀ : ℝ) := by exact_mod_cast h20.1
          have he : Real.exp 1 ≤ (P₂₀ : ℝ) := by linarith [Real.exp_one_lt_d9]
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
        have hinv_le : (20 / (L_r * Real.log (P₂₀ : ℝ))) ^ k ≤ (20 / L_r) ^ k :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hLr_pos (le_mul_of_one_le_right hLr_pos.le hlogP20_ge1)) k
        have hnum : T + 1 + (3 * L_r) ^ k ≤ 5 ^ k * L_r ^ k := by
          have hT1' : T + 1 ≤ 2 * L_r ^ k := by linarith only [hT1, hTX', hX'_le_Lrk]
          have h3 : (3 * L_r) ^ k = 3 ^ k * L_r ^ k := mul_pow 3 L_r k
          have h23 : (2 : ℝ) + 3 ^ k ≤ 5 ^ k := two_add_three_pow_le_five_pow hk1
          calc T + 1 + (3 * L_r) ^ k ≤ (2 + 3 ^ k) * L_r ^ k := by rw [h3]; linarith only [hT1']
            _ ≤ 5 ^ k * L_r ^ k := mul_le_mul_of_nonneg_right h23 (by positivity)
        calc _ ≤ (5 ^ k * L_r ^ k) * (20 / L_r) ^ k := mul_le_mul hnum hinv_le (by positivity) (by positivity)
          _ = (5 * 20 : ℝ) ^ k := by rw [div_pow, mul_pow]; field_simp [(pow_pos hLr_pos k).ne']
          _ = (100 : ℝ) ^ k := by norm_num
      have hLr_2α : L_r ^ (2 * chainAlpha 20 * (k : ℝ)) ≤ Real.exp (2 * L ^ (7 / 10 : ℝ)) * X' ^ (2 * chainAlpha 20) := by
        have h1 : L_r ^ (2 * chainAlpha 20 * (k : ℝ)) = (L_r ^ k) ^ (2 * chainAlpha 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLr_pos.le]; congr 1; ring
        have h2 : (L_r ^ k) ^ (2 * chainAlpha 20) ≤ (X' * (3 * (Q₂₀ : ℝ))) ^ (2 * chainAlpha 20) :=
          Real.rpow_le_rpow (by positivity) hLrk_le (by have := (hAlpha 20 (Finset.mem_range.mpr (by omega))).1; positivity)
        rw [h1, Real.mul_rpow hX'_pos.le (by positivity)] at *
        have h3 : (3 * (Q₂₀ : ℝ)) ^ (2 * chainAlpha 20) ≤ Real.exp (2 * L ^ (7 / 10 : ℝ)) := by
          have h3Q : 3 * (Q₂₀ : ℝ) ≤ Real.exp (2 * L ^ (7 / 10 : ℝ)) := by
            have hQle : (Q₂₀ : ℝ) ≤ Real.exp (L ^ (7 / 10 : ℝ)) :=
              (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) hB20_le))
            have h3e : (3 : ℝ) ≤ Real.exp (L ^ (7 / 10 : ℝ)) := by
              have hge2 : (2 : ℝ) ≤ L ^ (7 / 10 : ℝ) := by
                have h4 : (4 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
                  have := Real.rpow_le_rpow (by norm_num) (by linarith : (16 : ℝ) ≤ L) (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
                    rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                  linarith
                linarith [h4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 2 : ℝ) ≤ 7 / 10))]
              linarith [Real.add_one_le_exp (L ^ (7 / 10 : ℝ))]
            calc 3 * (Q₂₀ : ℝ) ≤ Real.exp (L ^ (7 / 10 : ℝ)) * Real.exp (L ^ (7 / 10 : ℝ)) := mul_le_mul h3e hQle (Nat.cast_nonneg _) (Real.exp_pos _).le
              _ = Real.exp (2 * L ^ (7 / 10 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 3 * Q₂₀)) (by linarith : 2 * chainAlpha 20 ≤ 1)).trans ((Real.rpow_one _).le.trans h3Q)
        calc (L_r ^ k) ^ (2 * chainAlpha 20) ≤ X' ^ (2 * chainAlpha 20) * (3 * (Q₂₀ : ℝ)) ^ (2 * chainAlpha 20) := h2
          _ ≤ Real.exp (2 * L ^ (7 / 10 : ℝ)) * X' ^ (2 * chainAlpha 20) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
      -- Combine: `C_MV * (2 + 4 k^2) * (100 * k)^k ≤ exp(log(max C_MV 1) + 7 log L + 20 L^{3/4} log L)`
      have hrest : C_MV * (2 + 4 * (k : ℝ) ^ 2) * ((100 : ℝ) ^ k * (k : ℝ) ^ k) ≤
          Real.exp (Real.log (max C_MV 1) + 7 * Real.log L + 20 * L ^ (3 / 4 : ℝ) * Real.log L) := by
        have hC : C_MV ≤ Real.exp (Real.log (max C_MV 1)) := (le_max_left _ _).trans_eq (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
        have h24 : 2 + 4 * (k : ℝ) ^ 2 ≤ Real.exp (7 * Real.log L) := by
          have hkL : (k : ℝ) ≤ 5 * L := hk_le.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one L).le) (by norm_num))
          have h1 : Real.exp (7 * Real.log L) = L ^ (7 : ℕ) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]; congr 1; push_cast; ring
          have h2 : 2 + 4 * (k : ℝ) ^ 2 ≤ 200 * L ^ (2 : ℕ) := by nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg k) hkL 2]
          have h3 : (200 : ℝ) * L ^ (2 : ℕ) ≤ L ^ (7 : ℕ) := by
            have : (200 : ℝ) ≤ L ^ (5 : ℕ) := by have := pow_le_pow_left₀ (by norm_num) hL100 5; norm_num at this; linarith
            calc 200 * L ^ (2 : ℕ) ≤ L ^ (5 : ℕ) * L ^ (2 : ℕ) := mul_le_mul_of_nonneg_right this (by positivity)
              _ = L ^ (7 : ℕ) := by ring
          linarith
        have h100k : (100 : ℝ) ^ k * (k : ℝ) ^ k ≤ Real.exp (20 * L ^ (3 / 4 : ℝ) * Real.log L) := by
          have hkL : 100 * (k : ℝ) ≤ L ^ (4 : ℕ) := by
            have hkL1 : (k : ℝ) ≤ 5 * L := hk_le.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one L).le) (by norm_num))
            have : (500 : ℝ) ≤ L ^ (3 : ℕ) := by have := pow_le_pow_left₀ (by norm_num) hL100 3; norm_num at this; linarith
            calc 100 * (k : ℝ) ≤ 500 * L := by linarith
              _ ≤ L ^ (3 : ℕ) * L := mul_le_mul_of_nonneg_right this hL_pos.le
              _ = L ^ (4 : ℕ) := by ring
          have hpow : (100 * (k : ℝ)) ^ k ≤ Real.exp (4 * (k : ℝ) * Real.log L) := by
            have hL4 : L ^ (4 : ℕ) = Real.exp (4 * Real.log L) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]; congr 1; push_cast; ring
            exact (pow_le_pow_left₀ (by positivity) (hkL.trans_eq hL4) k).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
          rw [← mul_pow]
          exact hpow.trans (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by linarith only [hk_le]) (Real.log_nonneg (by linarith only [hL100]))))
        calc _ ≤ Real.exp (Real.log (max C_MV 1)) * Real.exp (7 * Real.log L) * Real.exp (20 * L ^ (3 / 4 : ℝ) * Real.log L) := by gcongr
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
      have hrearr2 : C_MV * (T + 1 + (3 * L_r) ^ k) * (2 + 4 * (k : ℝ) ^ 2) * (k : ℝ) ^ k *
            (20 / (L_r * Real.log (P₂₀ : ℝ))) ^ k * L_r ^ (2 * chainAlpha 20 * (k : ℝ)) =
          (C_MV * (2 + 4 * (k : ℝ) ^ 2) * (((T + 1 + (3 * L_r) ^ k) * (20 / (L_r * Real.log (P₂₀ : ℝ))) ^ k) * (k : ℝ) ^ k)) *
            L_r ^ (2 * chainAlpha 20 * (k : ℝ)) := by ring
      rw [hrearr2] at hcard_mul
      calc (𝒯_r.card : ℝ)
          ≤ (C_MV * (2 + 4 * (k : ℝ) ^ 2) * ((100 : ℝ) ^ k * (k : ℝ) ^ k)) * (Real.exp (2 * L ^ (7 / 10 : ℝ)) * X' ^ (2 * chainAlpha 20)) :=
            hcard_mul.trans (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcancel (by positivity)) (by positivity)) hLr_2α (by positivity) (by positivity))
        _ ≤ Real.exp (Real.log (max C_MV 1) + 7 * Real.log L + 20 * L ^ (3 / 4 : ℝ) * Real.log L) *
              (Real.exp (2 * L ^ (7 / 10 : ℝ)) * X' ^ (2 * chainAlpha 20)) := mul_le_mul_of_nonneg_right hrest (by positivity)
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]
    have hR20_le : (R₂₀ : ℝ) ≤ Real.exp (3 * Real.log L) := by
      have h1 := bucketCount_le_add_two (by omega : 1 ≤ P₂₀) h20.2.1 (Δ := Δ)
      have hlog : Real.log ((Q₂₀ : ℝ) / (P₂₀ : ℝ)) ≤ L := by
        rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
        have hQle : L ^ chainExpB 20 ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith) (hB20_le.trans (by norm_num))).trans (Real.rpow_one L).le
        linarith only [h20.2.2.2.2.2, hQle, Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₂₀) : (1 : ℝ) ≤ (P₂₀ : ℝ))]
      have hΔL : (Δ : ℝ) ≤ 2 * L := hΔ.2.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one L).le) (by norm_num))
      have hlog_nn : 0 ≤ Real.log ((Q₂₀ : ℝ) / (P₂₀ : ℝ)) :=
        Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega : 0 < P₂₀))).mpr (by exact_mod_cast h20.2.1))
      have hR_4L2 : (R₂₀ : ℝ) ≤ 4 * L ^ (2 : ℕ) := by nlinarith only [h1, hlog, hΔL, hlog_nn, hL100]
      have h3L : Real.exp (3 * Real.log L) = L ^ (3 : ℕ) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]; congr 1; push_cast; ring
      rw [h3L]; nlinarith only [hR_4L2, hL100]
    have hcard_tot : (𝒯.card : ℝ) ≤ X' ^ (1 / (10 : ℝ) ^ 12 + 2 * chainAlpha 20) := by
      have h1 := hcard_union.trans (Finset.sum_le_sum hper_r)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hexp_X' : Real.exp (Real.log (max C_MV 1) + 10 * Real.log L + 20 * L ^ (3 / 4 : ℝ) * Real.log L + 2 * L ^ (7 / 10 : ℝ)) ≤
          X' ^ (1 / (10 : ℝ) ^ 12 : ℝ) := by
        rw [Real.rpow_def_of_pos hX'_pos]
        exact Real.exp_le_exp.mpr (hbd1.trans (mul_le_mul_of_nonneg_left hlogX'_lo (by positivity)) |>.trans_eq (mul_comm _ _))
      calc (𝒯.card : ℝ) ≤ Real.exp (3 * Real.log L) *
              (Real.exp (Real.log (max C_MV 1) + 7 * Real.log L + 20 * L ^ (3 / 4 : ℝ) * Real.log L + 2 * L ^ (7 / 10 : ℝ)) * X' ^ (2 * chainAlpha 20)) :=
            h1.trans (mul_le_mul_of_nonneg_right hR20_le (by positivity))
        _ = Real.exp (Real.log (max C_MV 1) + 10 * Real.log L + 20 * L ^ (3 / 4 : ℝ) * Real.log L + 2 * L ^ (7 / 10 : ℝ)) * X' ^ (2 * chainAlpha 20) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ X' ^ (1 / (10 : ℝ) ^ 12 : ℝ) * X' ^ (2 * chainAlpha 20) := mul_le_mul_of_nonneg_right hexp_X' (by positivity)
        _ = X' ^ (1 / (10 : ℝ) ^ 12 + 2 * chainAlpha 20) := (Real.rpow_add hX'_pos _ _).symm
    -- Finally: `X' / (3 starQ) ≥ X'^{9/10}` and `T + 2 ≤ 3 X'`, so exponent is `< -5 / 10^11`!
    have hX'_div_ge : X' ^ (9 / 10 : ℝ) ≤ X' / (3 * (starQ L : ℝ)) := by
      have h1 : 3 * (starQ L : ℝ) ≤ X' ^ (1 / 10 : ℝ) := by
        rw [Real.rpow_def_of_pos hX'_pos]
        exact h3stQ.trans (Real.exp_le_exp.mpr (by linarith))
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < 3 * starQ L))]
      calc X' ^ (9 / 10 : ℝ) * (3 * (starQ L : ℝ)) ≤ X' ^ (9 / 10 : ℝ) * X' ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = X' := by rw [← Real.rpow_add hX'_pos]; norm_num
    have hT2_le : T + 2 ≤ X' ^ (2 : ℝ) := by
      have hX'3 : 3 ≤ X' := by
        have h1 : Real.exp 25 ≤ X' := by rw [← Real.exp_log hX'_pos]; exact Real.exp_le_exp.mpr (by linarith)
        linarith [Real.add_one_le_exp (25 : ℝ)]
      rw [Real.rpow_two]; nlinarith
    have hneg_pow : (X' / (3 * (starQ L : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) ≤ X' ^ (-(9 / (10 * (10 : ℝ) ^ 10) : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hX'_pos.le]
      have h1 : X' ^ (9 / (10 * (10 : ℝ) ^ 10) : ℝ) ≤ (X' / (3 * (starQ L : ℝ))) ^ (1 / (10 : ℝ) ^ 10 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hX'_div_ge (by positivity : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 10)
        rw [← Real.rpow_mul hX'_pos.le] at this
        rwa [show (9 / 10 : ℝ) * (1 / (10 : ℝ) ^ 10) = 9 / (10 * (10 : ℝ) ^ 10) by ring] at this
      exact inv_anti₀ (by positivity) h1
    have hT2_pow : (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ) ≤ X' ^ (4 / (10 : ℝ) ^ 11 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hT2_le (by positivity : (0 : ℝ) ≤ 2 / (10 : ℝ) ^ 11)
      rw [← Real.rpow_mul hX'_pos.le] at this
      rwa [show (2 : ℝ) * (2 / (10 : ℝ) ^ 11) = 4 / (10 : ℝ) ^ 11 by ring] at this
    calc (𝒯.card : ℝ) * (X' / (3 * (starQ L : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) * (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)
        ≤ X' ^ (1 / (10 : ℝ) ^ 12 + 2 * chainAlpha 20) * X' ^ (-(9 / (10 * (10 : ℝ) ^ 10) : ℝ)) * X' ^ (4 / (10 : ℝ) ^ 11 : ℝ) := by gcongr
      _ = X' ^ (1 / (10 : ℝ) ^ 12 + 2 * chainAlpha 20 - 9 / (10 * (10 : ℝ) ^ 10) + 4 / (10 : ℝ) ^ 11) := by
          rw [← Real.rpow_add hX'_pos, ← Real.rpow_add hX'_pos, sub_eq_add_neg]
      _ ≤ X' ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by
          have : Real.exp 25 ≤ X' := by rw [← Real.exp_log hX'_pos]; exact Real.exp_le_exp.mpr (by linarith)
          linarith [Real.add_one_le_exp (25 : ℝ)]) (by linarith)
      _ = 1 := Real.rpow_zero X'
  · -- Part 2: `𝒯_L` VK-crushing bound via `prime_bucket_large_values_card` on `[P_*, Q_*]`
    intro 𝒯 h𝒯_bd h𝒯_sep h𝒯_big
    set P_s := starP L; set Q_s := starQ L; set Δ := chainDelta L
    set R_s := bucketCount P_s Q_s Δ
    have hcard_union : (𝒯.card : ℝ) ≤ ∑ r ∈ Finset.range R_s,
        ((𝒯.filter (fun t => L ^ (-(100 : ℝ)) < ‖primeBucketPoly χ P_s Q_s Δ r t‖)).card : ℝ) := by
      have hsub : 𝒯 ⊆ (Finset.range R_s).biUnion (fun r =>
          𝒯.filter (fun t => L ^ (-(100 : ℝ)) < ‖primeBucketPoly χ P_s Q_s Δ r t‖)) := fun t ht => by
        obtain ⟨r, hr, hbig⟩ := h𝒯_big t ht
        exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨ht, hbig⟩⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hper_r : ∀ r ∈ Finset.range R_s,
        ((𝒯.filter (fun t => L ^ (-(100 : ℝ)) < ‖primeBucketPoly χ P_s Q_s Δ r t‖)).card : ℝ) ≤
          Real.exp (Real.log (max C_MV 1) + 4 * Real.log L + 2000 * L ^ (1 / 2000 : ℝ) * Real.log L) := fun r hr => by
      set 𝒯_r := 𝒯.filter (fun t => L ^ (-(100 : ℝ)) < ‖primeBucketPoly χ P_s Q_s Δ r t‖)
      set L_r := bucketLeft P_s Δ r
      have hLr_geP : (P_s : ℝ) ≤ L_r := by unfold L_r bucketLeft; exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp (by positivity))
      have hLr_pos : 0 < L_r := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < P_s)) hLr_geP
      have hlogLr_ge : L ^ (1999 / 2000 : ℝ) / 2 ≤ Real.log L_r :=
        hst.2.2.1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < P_s)) hLr_geP)
      have hlogLr_pos : 0 < Real.log L_r := lt_of_lt_of_le (by positivity) hlogLr_ge
      set k : ℕ := ⌊Real.log X' / Real.log L_r⌋₊ + 1
      have hk1 : 1 ≤ k := by omega
      have hk_le : (k : ℝ) ≤ 5 * L ^ (1 / 2000 : ℝ) := by
        have hrat : Real.log X' / Real.log L_r ≤ 4 * L ^ (1 / 2000 : ℝ) := by
          calc _ ≤ (2 * L) / (L ^ (1999 / 2000 : ℝ) / 2) := div_le_div₀ (by positivity) hlogX'_hi (by positivity) hlogLr_ge
            _ = 4 * (L ^ (1 : ℝ) / L ^ (1999 / 2000 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = 4 * L ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_sub hL_pos]; norm_num
        have h1 := (Nat.floor_le (by positivity)).trans hrat
        have hge1 : (1 : ℝ) ≤ L ^ (1 / 2000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        dsimp only [k]; push_cast; linarith
      have hX'_le_Lrk : X' ≤ L_r ^ k := by
        have hlt := Nat.lt_floor_add_one (Real.log X' / Real.log L_r)
        have hmul : Real.log X' ≤ (k : ℝ) * Real.log L_r := (div_le_iff₀ hlogLr_pos).mp (by dsimp only [k]; push_cast; linarith)
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hLr_pos, ← Real.exp_log hX'_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      have hV_pos : 0 < L ^ (-(100 : ℝ)) := Real.rpow_pos_of_pos hL_pos _
      have hlv_r := hlv χ (P := P_s) (Q := Q_s) (Δ := Δ) (r := r) (k := k) (T := T) (V := L ^ (-(100 : ℝ)))
        (by omega) hst.2.1 hΔ.1 (Finset.mem_range.mp hr) (by linarith) hV_pos hk1 𝒯_r
        (fun t ht => h𝒯_bd t (Finset.mem_filter.mp ht).1)
        (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne)
        (fun t ht => (Finset.mem_filter.mp ht).2.le)
      have hV_inv : (L ^ (-(100 : ℝ))) ^ (2 * k) = ((L ^ (200 : ℝ)) ^ k)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast (L ^ (200 : ℝ)), ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hL_pos.le, ← Real.rpow_neg hL_pos.le]
        congr 1; push_cast; ring
      have hcard_mul : (𝒯_r.card : ℝ) ≤
          C_MV * (T + 1 + (3 * L_r) ^ k) * (2 + 4 * (k : ℝ) ^ 2) * (k : ℝ) ^ k *
            (20 / (L_r * Real.log (P_s : ℝ))) ^ k * (L ^ (200 : ℝ)) ^ k := by
        rw [hV_inv] at hlv_r
        have hpos_pow : 0 < (L ^ (200 : ℝ)) ^ k := by positivity
        have hmul := mul_le_mul_of_nonneg_right hlv_r hpos_pow.le
        rwa [mul_assoc, inv_mul_cancel₀ hpos_pow.ne', mul_one] at hmul
      have hcancel : (T + 1 + (3 * L_r) ^ k) * (20 / (L_r * Real.log (P_s : ℝ))) ^ k ≤ (100 : ℝ) ^ k := by
        have hlogPs_ge1 : (1 : ℝ) ≤ Real.log (P_s : ℝ) := by
          have he : Real.exp 1 ≤ (P_s : ℝ) := by linarith [Real.exp_one_lt_d9, show (16 : ℝ) ≤ (P_s : ℝ) by exact_mod_cast hst.1]
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
        have hinv_le : (20 / (L_r * Real.log (P_s : ℝ))) ^ k ≤ (20 / L_r) ^ k :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hLr_pos (le_mul_of_one_le_right hLr_pos.le hlogPs_ge1)) k
        have hnum : T + 1 + (3 * L_r) ^ k ≤ 5 ^ k * L_r ^ k := by
          have hT1' : T + 1 ≤ 2 * L_r ^ k := by linarith only [hT1, hTX', hX'_le_Lrk]
          have h23 : (2 : ℝ) + 3 ^ k ≤ 5 ^ k := two_add_three_pow_le_five_pow hk1
          have h3 : (3 * L_r) ^ k = 3 ^ k * L_r ^ k := mul_pow 3 L_r k
          calc T + 1 + (3 * L_r) ^ k ≤ (2 + 3 ^ k) * L_r ^ k := by rw [h3]; linarith only [hT1']
            _ ≤ 5 ^ k * L_r ^ k := mul_le_mul_of_nonneg_right h23 (by positivity)
        calc _ ≤ (5 ^ k * L_r ^ k) * (20 / L_r) ^ k := mul_le_mul hnum hinv_le (by positivity) (by positivity)
          _ = (5 * 20 : ℝ) ^ k := by rw [div_pow, mul_pow]; field_simp [(pow_pos hLr_pos k).ne']
          _ = (100 : ℝ) ^ k := by norm_num
      have hC : C_MV ≤ Real.exp (Real.log (max C_MV 1)) := (le_max_left _ _).trans_eq (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
      have h24 : 2 + 4 * (k : ℝ) ^ 2 ≤ Real.exp (4 * Real.log L) := by
        have hkL : (k : ℝ) ≤ 5 * L := hk_le.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one L).le) (by norm_num))
        have h1 : Real.exp (4 * Real.log L) = L ^ (4 : ℕ) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]; congr 1; push_cast; ring
        have h2 : 2 + 4 * (k : ℝ) ^ 2 ≤ 200 * L ^ (2 : ℕ) := by nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg k) hkL 2]
        have h3 : (200 : ℝ) * L ^ (2 : ℕ) ≤ L ^ (4 : ℕ) := by
          have : (200 : ℝ) ≤ L ^ (2 : ℕ) := by have := pow_le_pow_left₀ (by norm_num) hL100 2; norm_num at this; linarith
          calc 200 * L ^ (2 : ℕ) ≤ L ^ (2 : ℕ) * L ^ (2 : ℕ) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = L ^ (4 : ℕ) := by ring
        linarith
      have hpow_big : (100 : ℝ) ^ k * (k : ℝ) ^ k * (L ^ (200 : ℝ)) ^ k ≤ Real.exp (2000 * L ^ (1 / 2000 : ℝ) * Real.log L) := by
        have hbase : 100 * (k : ℝ) * L ^ (200 : ℝ) ≤ L ^ (400 : ℝ) := by
          have hkL : (k : ℝ) ≤ 5 * L := hk_le.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one L).le) (by norm_num))
          have h500 : (500 : ℝ) * L ≤ L ^ (200 : ℝ) := by
            have h1 : (500 : ℝ) ≤ L ^ (2 : ℕ) := by have := pow_le_pow_left₀ (by norm_num) hL100 2; norm_num at this; linarith only [this]
            have h2 : L ^ (3 : ℝ) ≤ L ^ (200 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by norm_num)
            calc (500 : ℝ) * L ≤ L ^ (2 : ℕ) * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
              _ = L ^ (3 : ℕ) := by ring
              _ = L ^ (3 : ℝ) := by rw [← Real.rpow_natCast L 3, Nat.cast_ofNat]
              _ ≤ L ^ (200 : ℝ) := h2
          calc 100 * (k : ℝ) * L ^ (200 : ℝ) ≤ (500 * L) * L ^ (200 : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith only [hkL]) (by positivity)
            _ ≤ L ^ (200 : ℝ) * L ^ (200 : ℝ) := mul_le_mul_of_nonneg_right h500 (by positivity)
            _ = L ^ (400 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
        have hL400 : L ^ (400 : ℝ) = Real.exp (400 * Real.log L) := by rw [Real.rpow_def_of_pos hL_pos]; ring_nf
        have hp : (100 * (k : ℝ) * L ^ (200 : ℝ)) ^ k ≤ Real.exp (400 * (k : ℝ) * Real.log L) :=
          (pow_le_pow_left₀ (by positivity) (hbase.trans_eq hL400) k).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
        rw [← mul_pow, ← mul_pow]
        exact hp.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith only [hk_le]) (Real.log_nonneg (by linarith only [hL100]))))
      have hrearr : C_MV * (T + 1 + (3 * L_r) ^ k) * (2 + 4 * (k : ℝ) ^ 2) * (k : ℝ) ^ k *
            (20 / (L_r * Real.log (P_s : ℝ))) ^ k * (L ^ (200 : ℝ)) ^ k =
          C_MV * (2 + 4 * (k : ℝ) ^ 2) * (((T + 1 + (3 * L_r) ^ k) * (20 / (L_r * Real.log (P_s : ℝ))) ^ k) * (k : ℝ) ^ k * (L ^ (200 : ℝ)) ^ k) := by ring
      rw [hrearr] at hcard_mul
      calc (𝒯_r.card : ℝ)
          ≤ C_MV * (2 + 4 * (k : ℝ) ^ 2) * ((100 : ℝ) ^ k * (k : ℝ) ^ k * (L ^ (200 : ℝ)) ^ k) :=
            hcard_mul.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcancel (by positivity)) (by positivity)) (by positivity))
        _ ≤ Real.exp (Real.log (max C_MV 1)) * Real.exp (4 * Real.log L) * Real.exp (2000 * L ^ (1 / 2000 : ℝ) * Real.log L) := by gcongr
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
    have hRs_le : (R_s : ℝ) ≤ Real.exp (3 * Real.log L) := by
      have h1 := bucketCount_le_add_two (by omega : 1 ≤ P_s) hst.2.1 (Δ := Δ)
      have hlog : Real.log ((Q_s : ℝ) / (P_s : ℝ)) ≤ L := by
        rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
        have hQle : L / (500 * Real.log L) ≤ L := div_le_self hL_pos.le (by
          have h1L : 1 ≤ Real.log L := by
            have he : Real.exp 1 ≤ L := by linarith only [Real.exp_one_lt_d9, hL100]
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
          linarith only [h1L])
        linarith only [hst.2.2.2, hQle, Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P_s) : (1 : ℝ) ≤ (P_s : ℝ))]
      have hΔL : (Δ : ℝ) ≤ 2 * L := hΔ.2.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one L).le) (by norm_num))
      have hlog_nn : 0 ≤ Real.log ((Q_s : ℝ) / (P_s : ℝ)) :=
        Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega : 0 < P_s))).mpr (by exact_mod_cast hst.2.1))
      have hR_4L2 : (R_s : ℝ) ≤ 4 * L ^ (2 : ℕ) := by nlinarith only [h1, hlog, hΔL, hlog_nn, hL100]
      have h3L : Real.exp (3 * Real.log L) = L ^ (3 : ℕ) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]; congr 1; push_cast; ring
      rw [h3L]; nlinarith only [hR_4L2, hL100]
    have hlog9_le : Real.log (9 * (Q_s : ℝ) + T + 16) ≤ 4 * L := by
      have hsum_le : 9 * (Q_s : ℝ) + T + 16 ≤ X ^ (4 : ℝ) := by
        have hQsX : 9 * (Q_s : ℝ) ≤ 3 * X := by
          have : Real.exp (L / 400) ≤ X := by rw [← Real.exp_log hX_pos]; exact Real.exp_le_exp.mpr (by dsimp only [L]; linarith)
          linarith
        have hX4 : 6 * X + 16 ≤ X ^ (4 : ℝ) := by
          have h100 : (100 : ℝ) ≤ X := (le_max_left _ _).trans hX
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have : (100 : ℝ) ^ (3 : ℕ) ≤ X ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h100 3
          norm_num at this; nlinarith
        linarith
      calc Real.log (9 * (Q_s : ℝ) + T + 16) ≤ Real.log (X ^ (4 : ℝ)) := Real.log_le_log (by positivity) hsum_le
        _ = 4 * L := by rw [Real.log_rpow hX_pos]
    have hlog9_sq : (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ 2 ≤ Real.exp (3 * Real.log L) := by
      have hnn : 0 ≤ Real.log (9 * (Q_s : ℝ) + T + 16) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Q_s])
      have hsq : (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ 2 ≤ 16 * L ^ (2 : ℕ) := by
        have := pow_le_pow_left₀ hnn hlog9_le 2; linarith
      have h3L : Real.exp (3 * Real.log L) = L ^ (3 : ℕ) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]; congr 1; push_cast; ring
      rw [h3L]; nlinarith
    have hvk_exp : Real.exp (-c_V * Real.log (P_s : ℝ) / (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) ≤
        Real.exp (-(c_V / 8) * L ^ (1 / 4 - 1 / 2000 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hden_le : (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ (3 / 4 : ℝ) ≤ 4 * L ^ (3 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Q_s])) hlog9_le (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [Real.mul_rpow (by norm_num) hL_pos.le] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 4).le) (by positivity))
      have hden_pos : 0 < (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ (3 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) Q_s])) _
      have hdiv : (c_V / 8) * L ^ (1 / 4 - 1 / 2000 : ℝ) ≤ c_V * Real.log (P_s : ℝ) / (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ (3 / 4 : ℝ) := by
        calc (c_V / 8) * L ^ (1 / 4 - 1 / 2000 : ℝ)
            = c_V * (L ^ (1999 / 2000 : ℝ) / 2) / (4 * L ^ (3 / 4 : ℝ)) := by
              rw [show L ^ (1 / 4 - 1 / 2000 : ℝ) = L ^ (1999 / 2000 : ℝ) / L ^ (3 / 4 : ℝ) by rw [← Real.rpow_sub hL_pos]; norm_num]; ring
          _ ≤ c_V * Real.log (P_s : ℝ) / (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ (3 / 4 : ℝ) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hst.2.2.1 hcV.le) hden_pos hden_le
      linarith [show -c_V * Real.log (P_s : ℝ) / (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ (3 / 4 : ℝ) =
        -(c_V * Real.log (P_s : ℝ) / (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) by ring]
    have hcard_tot : (𝒯.card : ℝ) * (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ 2 ≤
        Real.exp (Real.log (max C_MV 1) + 10 * Real.log L + 2000 * L ^ (1 / 2000 : ℝ) * Real.log L) := by
      have h1 := hcard_union.trans (Finset.sum_le_sum hper_r)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      calc _ ≤ (Real.exp (3 * Real.log L) * Real.exp (Real.log (max C_MV 1) + 4 * Real.log L + 2000 * L ^ (1 / 2000 : ℝ) * Real.log L)) *
              Real.exp (3 * Real.log L) := mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right hRs_le (by positivity))) hlog9_sq (sq_nonneg _) (by positivity)
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (𝒯.card : ℝ) * Real.exp (-c_V * Real.log (P_s : ℝ) / (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
          (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ 2
        = ((𝒯.card : ℝ) * (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ 2) *
            Real.exp (-c_V * Real.log (P_s : ℝ) / (Real.log (9 * (Q_s : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) := by ring
      _ ≤ Real.exp (Real.log (max C_MV 1) + 10 * Real.log L + 2000 * L ^ (1 / 2000 : ℝ) * Real.log L) *
            Real.exp (-(c_V / 8) * L ^ (1 / 4 - 1 / 2000 : ℝ)) :=
          mul_le_mul hcard_tot hvk_exp (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((Real.log (max C_MV 1) + 10 * Real.log L + 2000 * L ^ (1 / 2000 : ℝ) * Real.log L) -
            (c_V / 8) * L ^ (1 / 4 - 1 / 2000 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero

/-- Concrete non-vacuity witness for `QuantProp1Card` (`last_regime_card_bounds`). -/
example :
    ∃ X₀ : ℝ, 100 ≤ X₀ ∧
      (((∅ : Finset ℝ).card : ℝ) * (X₀ / (3 * (starQ (Real.log X₀) : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) *
        ((1 : ℝ) + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ) ≤ 1) := by
  obtain ⟨X₀, hX₀, hmain⟩ := last_regime_card_bounds 1 zero_lt_one
  refine ⟨X₀, hX₀, (hmain X₀ le_rfl X₀ ?_ (by linarith) (1 : DirichletCharacter ℂ 1) 1 le_rfl (by linarith)).1
    ∅ (by simp) (by simp) (by simp)⟩
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one X₀).le

end BallotBessel.ShortExpSum
