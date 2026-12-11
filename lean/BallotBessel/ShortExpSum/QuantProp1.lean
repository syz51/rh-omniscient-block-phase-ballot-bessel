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
import BallotBessel.ShortExpSum.QuantProp1Card

/-!
# Unconditional Quantitative Matomäki–Radziwiłł Proposition 1 (`QuantProp1`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
unconditional quantitative Matomäki–Radziwiłł Proposition 1 (`MRT15` Thm. A.2 / `MR16` Prop. 1)
for the sifted Möbius–character Dirichlet polynomial `siftedMuChiPoly χ (goodPred (log X)) X' t`:

`tt25_mr_prop1_sifted_uncond`:
There exist absolute constants `C_P > 0` and `X₀ ≥ 100` such that for all `X ≥ X₀`,
all `X' ∈ [X^{1/4}, 2 * X]`, all `1 ≤ q ≤ (log X)^{1/10000}`, all `χ : DirichletCharacter ℂ q`,
and all `1 ≤ T ≤ X' / exp((1 / 4) * (log X)^{1/40000})`:
`∫ t in Set.Icc (-T) T, ‖siftedMuChiPoly χ (goodPred (Real.log X)) X' t‖ ^ 2 ≤ C_P * (Real.log X) ^ (-(1 / 1000 : ℝ))`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Filter MeasureTheory
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

set_option maxHeartbeats 1600000 in
/-- **Headline Unconditional Quantitative Matomäki–Radziwiłł Proposition 1 (`tt25_mr_prop1_sifted_uncond`):**
Completely unconditional (zero `RiemannHypothesis`, zero `D`-truncation!), uniform over
`X' ∈ [X^{1/4}, 2 * X]`, `1 ≤ q ≤ (log X)^{1/10000}`, `χ mod q`, `1 ≤ T ≤ X' / exp((1/4) (log X)^{1/40000})`:
`∫ t in Set.Icc (-T) T, ‖siftedMuChiPoly χ (goodPred (Real.log X)) X' t‖ ^ 2 ≤ C_P * (Real.log X) ^ (-(1 / 1000 : ℝ))`. -/
theorem tt25_mr_prop1_sifted_uncond :
    ∃ C_P X₀ : ℝ, 0 < C_P ∧ 100 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        ∀ X' : ℝ, X ^ (1 / 4 : ℝ) ≤ X' → X' ≤ 2 * X →
          ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log X) ^ (1 / 10000 : ℝ) →
            ∀ (χ : DirichletCharacter ℂ q) (T : ℝ),
              1 ≤ T → T ≤ X' / Real.exp ((1 / 4 : ℝ) * (Real.log X) ^ (1 / 40000 : ℝ)) →
              ∫ t in Set.Icc (-T) T, ‖siftedMuChiPoly χ (goodPred (Real.log X)) X' t‖ ^ 2 ≤
                C_P * (Real.log X) ^ (-(1 / 1000 : ℝ)) := by
  obtain ⟨C_ram, hC_ram, hram⟩ := sifted_ramare_decomp_l2_bound
  obtain ⟨C_1, hC_1, hsm0⟩ := small_first_interval_l2_bound_sifted
  obtain ⟨C_step, hC_step, hsmj⟩ := small_next_interval_l2_bound_sifted
  obtain ⟨C_cof, M₀, hC_cof, hM₀, hcof⟩ := siftedCofactorPoly_halasz_uncond
  obtain ⟨C₉, hC₉, hsmall_last⟩ := small_last_interval_l2_bound_uncond
  obtain ⟨c_V, C_L, hcV, hC_L, hlarge_last⟩ := large_last_interval_l2_bound_uncond
  obtain ⟨X_card, hX_card, hcards⟩ := last_regime_card_bounds c_V hcV
  obtain ⟨hExpAB, _, _, hAlpha, _⟩ := chainExp_props
  -- Combine all asymptotic `L = Real.log X` thresholds into ONE `L₀`
  have hev : ∀ᶠ L : ℝ in atTop,
      100 ≤ L ∧
      (∀ j ∈ Finset.range 21, 16 ≤ chainP L j ∧ chainP L j ≤ chainQ L j ∧
        L ^ chainExpA j / 2 ≤ Real.log (chainP L j : ℝ) ∧ Real.log (chainP L j : ℝ) ≤ L ^ chainExpA j ∧
        L ^ chainExpB j / 2 ≤ Real.log (chainQ L j : ℝ) ∧ Real.log (chainQ L j : ℝ) ≤ L ^ chainExpB j) ∧
      (∀ j ∈ Finset.range 20, 3 * chainQ L j ≤ chainP L (j + 1)) ∧
      (16 ≤ starP L ∧ starP L ≤ starQ L ∧ 3 * chainQ L 20 ≤ starP L ∧
        L ^ (1999 / 2000 : ℝ) / 2 ≤ Real.log (starP L : ℝ) ∧ Real.log (starP L : ℝ) ≤ L ^ (1999 / 2000 : ℝ) ∧
        L / (1000 * Real.log L) ≤ Real.log (starQ L : ℝ) ∧ Real.log (starQ L : ℝ) ≤ L / (500 * Real.log L)) ∧
      (3 * (chainQ L 0 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ))) ∧
      (3 * (starQ L : ℝ) ≤ Real.exp (L / 400)) ∧
      (1 ≤ chainDelta L ∧ (chainDelta L : ℝ) ≤ 2 * L ^ (1 / 1000 : ℝ)) ∧
      (((bucketCount (chainP L 0) (chainQ L 0) (chainDelta L) : ℝ) ^ 2) * (chainP L 0 : ℝ) ^ (-2 * chainAlpha 0) ≤ L ^ (-(100 : ℝ))) ∧
      (∀ j ∈ Finset.range 20,
        let P₁ := chainP L j; let Q₁ := chainQ L j
        let P₂ := chainP L (j + 1); let Q₂ := chainQ L (j + 1)
        let Δ := chainDelta L
        let Lmax : ℕ := ⌈Real.log (3 * (Q₂ : ℝ)) / Real.log (P₁ : ℝ)⌉₊ + 1
        ((bucketCount P₂ Q₂ Δ : ℝ) ^ 2) * (bucketCount P₁ Q₁ Δ : ℝ) * ((Q₁ : ℝ) ^ 2) *
          (2 + ((Lmax : ℝ) + Real.log (6 * (Q₁ : ℝ))) ^ 2) *
          (Real.exp (2 * (Lmax : ℝ)) * (6 * (Lmax : ℝ) + 9) ^ Lmax) *
          (P₂ : ℝ) ^ (-2 * (chainAlpha (j + 1) - chainAlpha j)) ≤ L ^ (-(100 : ℝ))) ∧
      (L ^ (1 / 10000 : ℝ) ≤ ((3 / 20 : ℝ) * L) ^ (1 / 125 : ℝ)) ∧
      (M₀ ≤ Real.exp (L / 5)) ∧
      (16 * Real.exp (L / 400) ≤ Real.exp (L / 4)) ∧
      ((1 / (chainP L 0 : ℝ)) ≤ L ^ (-(1 / 1000 : ℝ))) ∧
      (Real.exp (L / 800) ≥ 4) ∧
      ((Real.log L) ^ (3 : ℕ) ≤ L ^ (1 / 1000 : ℝ)) := by
    filter_upwards [chain_basic_eventually, chain_step_prefactors_eventually,
      eventually_rpow_le_mul_rpow (a := 1 / 10000) (b := 1 / 125) (c := (3 / 20 : ℝ) ^ (1 / 125 : ℝ)) (by norm_num) (by positivity),
      eventually_rpow_mul_exp_neg_rpow_le_one (A := 1 / 1000) (a := 1 / 160000) (c := 1 / 2) (by norm_num) (by norm_num),
      eventually_log_pow_le_mul_rpow (k := 3) (ε := 1 / 1000) (c := 1) (by norm_num) zero_lt_one,
      eventually_ge_atTop (max (10000 : ℝ) (5 * Real.log (max M₀ 1) + 100))] with
      L hB hPref hq_cmp hP0_dec hlog3 hLbig
    obtain ⟨hL100, _, h21, h20, hst, h3Q0, h3stQ, hΔ⟩ := hB
    have hL_pos : 0 < L := by linarith
    have hq_ok : L ^ (1 / 10000 : ℝ) ≤ ((3 / 20 : ℝ) * L) ^ (1 / 125 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hL_pos.le]; exact hq_cmp
    have hM0_ok : M₀ ≤ Real.exp (L / 5) := by
      have h1 : Real.log (max M₀ 1) ≤ L / 5 := by linarith [(le_max_right _ _).trans hLbig]
      exact (le_max_left M₀ 1).trans ((Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm.trans_le (Real.exp_le_exp.mpr h1))
    have h16_ok : 16 * Real.exp (L / 400) ≤ Real.exp (L / 4) := by
      have h16 : (16 : ℝ) ≤ Real.exp 10 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := pow_le_pow_left₀ (by norm_num) h2 4
        rw [← Real.exp_nat_mul] at h4; norm_num at h4
        exact h4.trans (Real.exp_le_exp.mpr (by norm_num))
      have hL10k : 10000 ≤ L := (le_max_left _ _).trans hLbig
      calc 16 * Real.exp (L / 400) ≤ Real.exp 10 * Real.exp (L / 400) := mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
        _ = Real.exp (10 + L / 400) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (L / 4) := Real.exp_le_exp.mpr (by linarith)
    have hP0_inv : 1 / (chainP L 0 : ℝ) ≤ L ^ (-(1 / 1000 : ℝ)) := by
      have h0 := h21 0 (Finset.mem_range.mpr (by omega))
      have hA0 : chainExpA 0 = 1 / 160000 := by unfold chainExpA; norm_num
      have hP0_pos : (0 : ℝ) < (chainP L 0 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hP0_ge : Real.exp (L ^ (1 / 160000 : ℝ) / 2) ≤ (chainP L 0 : ℝ) := by
        rw [← Real.exp_log hP0_pos]; exact Real.exp_le_exp.mpr (by rw [← hA0]; exact h0.2.2.1)
      have hinv : 1 / (chainP L 0 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ)) := by
        rw [one_div, show -(1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ) = -(L ^ (1 / 160000 : ℝ) / 2) by ring, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) hP0_ge
      calc 1 / (chainP L 0 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ)) := hinv
        _ = L ^ (-(1 / 1000 : ℝ)) * (L ^ (1 / 1000 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L ^ (1 / 160000 : ℝ))) := by
            rw [← mul_assoc, ← Real.rpow_add hL_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ L ^ (-(1 / 1000 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hP0_dec (by positivity)
        _ = L ^ (-(1 / 1000 : ℝ)) := mul_one _
    have h4_ok : 4 ≤ Real.exp (L / 800) := by
      have hL10k : 10000 ≤ L := (le_max_left _ _).trans hLbig
      linarith [Real.add_one_le_exp (L / 800)]
    rw [one_mul] at hlog3
    exact ⟨hL100, h21, h20, hst, h3Q0, h3stQ, hΔ, hPref.1, hPref.2, hq_ok, hM0_ok, h16_ok, hP0_inv, h4_ok, hlog3⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L₀, hL₀⟩ := hev
  -- Explicit constant `C_P`
  set C_P : ℝ := 2 * (2 * (23 * (14 * C_ram)) + 2 * (3 * C_1 + 20 * C_step + 128 * C₉ +
    4000 * C_L * ((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2))
  refine ⟨C_P, max X_card (max 100 (Real.exp L₀)), by positivity, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro X hX X' hX'_lo hX'_hi q _ hq_le χ T hT1 hT_hi
  set L : ℝ := Real.log X
  have hX_card_le : X_card ≤ X := (le_max_left _ _).trans hX
  have hX100 : 100 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX_pos : 0 < X := by linarith
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) h1
  obtain ⟨hL100, h21, h20, hst, h3Q0, h3stQ, hΔ, hPref0, hPrefj, hq_ok, hM0_ok, h16_ok, hP0_inv, h4_ok, hlog3⟩ := hL₀ L hL_ge
  have hL_pos : 0 < L := by linarith
  have hX'_pos : 0 < X' := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hX'_lo
  have hX'_ge_exp : Real.exp (L / 4) ≤ X' := by
    have h1 : X ^ (1 / 4 : ℝ) = Real.exp (L / 4) := by rw [Real.rpow_def_of_pos hX_pos]; dsimp only [L]; ring_nf
    linarith
  have hX'_ge16 : 16 ≤ X' := by
    have : (16 : ℝ) ≤ Real.exp (L / 4) := by linarith [Real.add_one_le_exp (L / 4)]
    linarith
  have hT_le_X' : T ≤ X' := hT_hi.trans (div_le_self hX'_pos.le (Real.one_le_exp (by positivity)))
  have hT2_le_X' : T + 2 ≤ X' := by
    have hdiv2 : X' / Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ X' / 2 := by
      refine div_le_div_of_nonneg_left hX'_pos.le (by norm_num) ?_
      have hge1 : 1 ≤ L ^ (1 / 40000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      -- Wait: `(1/4) * L^{1/40000}` might be `< 1` if `L = 10000`? Check `h3Q0`: `3 * Q_0 ≤ exp((1/8) L^{1/40000})` and `16 ≤ Q_0`, so `48 ≤ exp((1/8) L^{1/40000}) ≤ exp((1/4) L^{1/40000})`!
      have h0 := h21 0 (Finset.mem_range.mpr (by omega))
      have h48 : (48 : ℝ) ≤ 3 * (chainQ L 0 : ℝ) := by exact_mod_cast (by omega : 48 ≤ 3 * chainQ L 0)
      exact (by linarith only : (2 : ℝ) ≤ 48).trans ((h48.trans h3Q0).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))
    linarith
  -- Discretize `∫_{-T}^T ‖F t‖^2` into two `1`-separated sets `𝒯₁, 𝒯₂ ⊆ [-(T + 2), T + 2]`
  obtain ⟨𝒯₁, 𝒯₂, h1_bd, h1_sep, h2_bd, h2_sep, hint_le⟩ :=
    integral_sq_le_two_well_spaced (fun t => siftedMuChiPoly χ (goodPred L) X' t)
      (continuous_siftedMuChiPoly χ (goodPred L) X') hT1
  -- Prove the unified bound for ANY `1`-separated `𝒯 ⊆ [-(T + 2), T + 2]`!
  have hdiscrete : ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, |t| ≤ T + 2) →
      (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ 𝒯, ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2 ≤ (C_P / 2) * L ^ (-(1 / 1000 : ℝ)) := by
    intro 𝒯 h𝒯_bd h𝒯_sep
    set Δ := chainDelta L
    have hT2_pos : 0 ≤ T + 2 := by linarith
    have hT2_1 : 1 ≤ T + 2 := by linarith
    -- Disjointness / prime-invariance helpers for `omitPred L j` and `omitStarPred L`
    have hP_lt_Q_mono : ∀ i j : ℕ, i < 21 → j < 21 → i < j → chainQ L i < chainP L j := by
      intro i j hi hj hij
      induction j with
      | zero => omega
      | succ k ih =>
        have hk20 : k ∈ Finset.range 20 := Finset.mem_range.mpr (by omega)
        have hstep : chainQ L k < chainP L (k + 1) := by have := h20 k hk20; have := (h21 k (Finset.mem_range.mpr (by omega))).1; have := (h21 k (Finset.mem_range.mpr (by omega))).2.1; omega
        by_cases heq : i = k
        · rw [heq]; exact hstep
        · have h1 := ih (by omega) (by omega)
          have h2 := (h21 k (Finset.mem_range.mpr (by omega))).2.1
          omega
    have hQ_lt_starP : ∀ i ∈ Finset.range 21, chainQ L i < starP L := fun i hi => by
      have hi21 : i < 21 := Finset.mem_range.mp hi
      have h20s : chainQ L 20 < starP L := by have := hst.2.2.1; have := (h21 20 (Finset.mem_range.mpr (by omega))).1; have := (h21 20 (Finset.mem_range.mpr (by omega))).2.1; omega
      by_cases heq : i = 20
      · rw [heq]; exact h20s
      · have h1 := hP_lt_Q_mono i 20 hi21 (by omega) (by omega)
        have h2 := (h21 20 (Finset.mem_range.mpr (by omega))).2.1
        omega
    have hinv_omit : ∀ j₀ ∈ Finset.range 21, ∀ p m : ℕ, p.Prime → chainP L j₀ ≤ p → p ≤ chainQ L j₀ →
        (omitPred L j₀ (p * m) ↔ omitPred L j₀ m) := fun j₀ hj₀ p m hp hlo hhi => by
      unfold omitPred
      have h1 : ∀ j ∈ (Finset.range 21).erase j₀, omegaIcc (chainP L j) (chainQ L j) (p * m) = omegaIcc (chainP L j) (chainQ L j) m := fun j hj => by
        refine omegaIcc_mul_prime_of_not_mem hp ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hj21 : j < 21 := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
        have hj₀21 : j₀ < 21 := Finset.mem_range.mp hj₀
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hP_lt_Q_mono j j₀ hj21 hj₀21 hlt; omega
        · have := hP_lt_Q_mono j₀ j hj₀21 hj21 hgt; omega
      have h2 : omegaIcc (starP L) (starQ L) (p * m) = omegaIcc (starP L) (starQ L) m :=
        omegaIcc_mul_prime_of_not_mem hp (by have := hQ_lt_starP j₀ hj₀; omega)
      constructor
      · rintro ⟨ha, hb⟩; exact ⟨fun j hj => by rw [← h1 j hj]; exact ha j hj, by rw [← h2]; exact hb⟩
      · rintro ⟨ha, hb⟩; exact ⟨fun j hj => by rw [h1 j hj]; exact ha j hj, by rw [h2]; exact hb⟩
    have hinv_star : ∀ p m : ℕ, p.Prime → starP L ≤ p → p ≤ starQ L →
        (omitStarPred L (p * m) ↔ omitStarPred L m) := fun p m hp hlo _ => by
      unfold omitStarPred
      have h1 : ∀ j ∈ Finset.range 21, omegaIcc (chainP L j) (chainQ L j) (p * m) = omegaIcc (chainP L j) (chainQ L j) m := fun j hj =>
        omegaIcc_mul_prime_of_not_mem hp (by have := hQ_lt_starP j hj; omega)
      constructor
      · intro ha j hj; rw [← h1 j hj]; exact ha j hj
      · intro ha j hj; rw [h1 j hj]; exact ha j hj
    -- Helper: Ramaré error on any subset `𝒯' ⊆ 𝒯` for any `[P, Q]` with `P_0 ≤ P ≤ Q ≤ starQ`
    have hram_sub : ∀ (𝒯' : Finset ℝ), 𝒯' ⊆ 𝒯 →
        ∀ (G : ℕ → Prop) (P Q : ℕ), chainP L 0 ≤ P → P ≤ Q → Q ≤ starQ L →
          (∀ p m : ℕ, p.Prime → P ≤ p → p ≤ Q → (G (p * m) ↔ G m)) →
          (∀ n, goodPred L n ↔ G n ∧ 1 ≤ omegaIcc P Q n) →
          ∑ t ∈ 𝒯', ‖siftedMuChiPoly χ (goodPred L) X' t -
              ∑ r ∈ Finset.range (bucketCount P Q Δ), primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X' Δ r t‖ ^ 2 ≤
            14 * C_ram * L ^ (-(1 / 1000 : ℝ)) := fun 𝒯' hsub G P Q hP0P hPQ hQst hGinv hiff => by
      have hpoly_eq : ∀ t : ℝ, siftedMuChiPoly χ (goodPred L) X' t = siftedMuChiPoly χ (fun k => G k ∧ 1 ≤ omegaIcc P Q k) X' t := fun t => by
        unfold siftedMuChiPoly; congr 1; ext n; simp only [Finset.mem_filter]; exact and_congr_right fun _ => hiff n
      simp_rw [hpoly_eq]
      have hP2 : 2 ≤ P := by have := (h21 0 (Finset.mem_range.mpr (by omega))).1; omega
      have hQX' : (Q : ℝ) ≤ X' / 4 := by
        have h1 : (Q : ℝ) ≤ (starQ L : ℝ) := by exact_mod_cast hQst
        linarith
      have hr := hram χ G hP2 hPQ hΔ.1 hX'_ge16 hQX' hT2_pos hGinv 𝒯'
        (fun t ht => h𝒯_bd t (hsub ht)) (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (hsub h1) t₂ (hsub h2) hne)
      have hTX_le7 : (T + 2 + 1) / X' + 6 ≤ 7 := by
        have : (T + 2 + 1) / X' ≤ 1 := by
          rw [div_le_one hX'_pos]
          -- `T + 3 ≤ X'` since `T ≤ X' / 48` and `16 ≤ X'`
          have h0 := h21 0 (Finset.mem_range.mpr (by omega))
          have h48 : (48 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) :=
            (by exact_mod_cast (by omega : 48 ≤ 3 * chainQ L 0) : (48 : ℝ) ≤ 3 * (chainQ L 0 : ℝ)).trans
              (h3Q0.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))
          have hdiv48 : X' / Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ X' / 48 :=
            div_le_div_of_nonneg_left hX'_pos.le (by norm_num) h48
          linarith
        linarith
      have hinv_sum : 1 / (Δ : ℝ) + 1 / (P : ℝ) ≤ 2 * L ^ (-(1 / 1000 : ℝ)) := by
        have hΔ_ge : L ^ (1 / 1000 : ℝ) ≤ (Δ : ℝ) := Nat.le_ceil _
        have h1 : 1 / (Δ : ℝ) ≤ L ^ (-(1 / 1000 : ℝ)) := by
          rw [Real.rpow_neg hL_pos.le, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) hΔ_ge
        have h2 : 1 / (P : ℝ) ≤ L ^ (-(1 / 1000 : ℝ)) :=
          (one_div_le_one_div_of_le (by exact_mod_cast (by have := (h21 0 (Finset.mem_range.mpr (by omega))).1; omega : 0 < chainP L 0))
            (by exact_mod_cast hP0P)).trans hP0_inv
        linarith
      calc _ ≤ C_ram * ((T + 2 + 1) / X' + 6) * (1 / (Δ : ℝ) + 1 / (P : ℝ)) := hr
        _ ≤ C_ram * 7 * (2 * L ^ (-(1 / 1000 : ℝ))) := by gcongr
        _ = 14 * C_ram * L ^ (-(1 / 1000 : ℝ)) := by ring
    -- Partition `𝒯` using `sum_le_partition`!
    let P_sm : ℕ → ℝ → Prop := fun j t =>
      ∀ r ∈ Finset.range (bucketCount (chainP L j) (chainQ L j) Δ),
        ‖primeBucketPoly χ (chainP L j) (chainQ L j) Δ r t‖ ≤ (bucketLeft (chainP L j) Δ r) ^ (-chainAlpha j)
    let P_st : ℝ → Prop := fun t =>
      ∀ r ∈ Finset.range (bucketCount (starP L) (starQ L) Δ),
        ‖primeBucketPoly χ (starP L) (starQ L) Δ r t‖ ≤ L ^ (-(100 : ℝ))
    have hpart := sum_le_partition 21 (𝒯 := 𝒯) (f := fun t => ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2)
      (fun _ _ => sq_nonneg _) P_sm P_st
    set T0 : ℕ → Finset ℝ := partitionSlice 𝒯 P_sm
    set U : Finset ℝ := partitionRest 21 𝒯 P_sm
    have hL100_le : L ^ (-(100 : ℝ)) ≤ L ^ (-(1 / 1000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    -- Bound each `j ∈ range 21`
    have hper_j : ∀ j ∈ Finset.range 21,
        ∑ t ∈ T0 j, ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2 ≤
          (2 * (14 * C_ram) + (if j = 0 then 2 * (3 * C_1) else 2 * C_step)) * L ^ (-(1 / 1000 : ℝ)) := fun j hj => by
      have hj21 : j < 21 := Finset.mem_range.mp hj
      have hTj_sub : T0 j ⊆ 𝒯 := fun t ht => (mem_partitionSlice.mp ht).1
      have hPj_ge : chainP L 0 ≤ chainP L j := by
        by_cases h0 : j = 0
        · rw [h0]
        · have := hP_lt_Q_mono 0 j (by omega) hj21 (by omega)
          have := (h21 0 (Finset.mem_range.mpr (by omega))).2.1; omega
      have hQj_le : chainQ L j ≤ starQ L := (hQ_lt_starP j hj).le.trans hst.2.1
      have hram_j := hram_sub (T0 j) hTj_sub (omitPred L j) (chainP L j) (chainQ L j) hPj_ge (h21 j hj).2.1 hQj_le
        (hinv_omit j hj) (goodPred_iff_omitPred hj)
      have htri : ∑ t ∈ T0 j, ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2 ≤
          2 * (∑ t ∈ T0 j, ‖siftedMuChiPoly χ (goodPred L) X' t -
              ∑ r ∈ Finset.range (bucketCount (chainP L j) (chainQ L j) Δ),
                primeBucketPoly χ (chainP L j) (chainQ L j) Δ r t *
                  siftedCofactorPoly χ (omitPred L j) (chainP L j) (chainQ L j) X' Δ r t‖ ^ 2) +
          2 * (∑ t ∈ T0 j, ‖∑ r ∈ Finset.range (bucketCount (chainP L j) (chainQ L j) Δ),
                primeBucketPoly χ (chainP L j) (chainQ L j) Δ r t *
                  siftedCofactorPoly χ (omitPred L j) (chainP L j) (chainQ L j) X' Δ r t‖ ^ 2) := by
        calc _ ≤ ∑ t ∈ T0 j, (2 * ‖siftedMuChiPoly χ (goodPred L) X' t - _‖ ^ 2 + 2 * ‖_‖ ^ 2) :=
              Finset.sum_le_sum fun t _ => norm_sq_le_two_sub_add_two _ _
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte]
        have hQX' : 16 * (3 * (chainQ L 0 : ℝ)) ≤ X' := by
          have : (chainQ L 0 : ℝ) ≤ (starQ L : ℝ) := by exact_mod_cast hQj_le
          linarith
        have hmain := hsm0 χ (omitPred L 0) (chainP L 0) (chainQ L 0) Δ X' (T + 2) (chainAlpha 0)
          (by have := (h21 0 hj).1; omega) (h21 0 hj).2.1 hΔ.1 hX'_ge16 hQX' hT2_pos (hAlpha 0 hj).1
          (T0 0) (fun t ht => h𝒯_bd t (hTj_sub ht)) (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (hTj_sub h1) t₂ (hTj_sub h2) hne)
          (fun t ht => (mem_partitionSlice.mp ht).2.1)
        have hTfac : (T + 2 + 1) * (3 * (chainQ L 0 : ℝ)) / X' + 2 ≤ 3 := by
          have h1 : (T + 2 + 1) * (3 * (chainQ L 0 : ℝ)) / X' ≤ 1 := by
            rw [div_le_one hX'_pos]
            have hT3 : T + 2 + 1 ≤ 4 * (X' / Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ))) := by
              -- Wait: `T + 3 ≤ 4 * T` since `1 ≤ T`!
              linarith
            have hratio : 4 * Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
              have hge4 : (4 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
                have h0 := h21 0 hj
                exact (by exact_mod_cast (by omega : 4 ≤ 3 * chainQ L 0) : (4 : ℝ) ≤ 3 * (chainQ L 0 : ℝ)).trans h3Q0
              have hsq : Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) * Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) =
                  Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
              rw [← hsq]; exact mul_le_mul_of_nonneg_right hge4 (Real.exp_pos _).le
            calc (T + 2 + 1) * (3 * (chainQ L 0 : ℝ))
                ≤ (4 * (X' / Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)))) * Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) :=
                  mul_le_mul hT3 h3Q0 (by positivity) (by positivity)
              _ = X' * (4 * Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) / Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ))) := by ring
              _ ≤ X' * 1 := mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).mpr hratio) hX'_pos.le
              _ = X' := mul_one X'
          linarith
        have hmain_bd : ∑ t ∈ T0 0, ‖∑ r ∈ Finset.range (bucketCount (chainP L 0) (chainQ L 0) Δ),
              primeBucketPoly χ (chainP L 0) (chainQ L 0) Δ r t *
                siftedCofactorPoly χ (omitPred L 0) (chainP L 0) (chainQ L 0) X' Δ r t‖ ^ 2 ≤
            3 * C_1 * L ^ (-(1 / 1000 : ℝ)) := by
          calc _ ≤ C_1 * (((bucketCount (chainP L 0) (chainQ L 0) Δ : ℝ) ^ 2) * (chainP L 0 : ℝ) ^ (-2 * chainAlpha 0)) *
                  ((T + 2 + 1) * (3 * (chainQ L 0 : ℝ)) / X' + 2) := by linarith [hmain, show C_1 * ((bucketCount (chainP L 0) (chainQ L 0) Δ : ℝ) ^ 2) * (chainP L 0 : ℝ) ^ (-2 * chainAlpha 0) * ((T + 2 + 1) * (3 * (chainQ L 0 : ℝ)) / X' + 2) = C_1 * (((bucketCount (chainP L 0) (chainQ L 0) Δ : ℝ) ^ 2) * (chainP L 0 : ℝ) ^ (-2 * chainAlpha 0)) * ((T + 2 + 1) * (3 * (chainQ L 0 : ℝ)) / X' + 2) by ring]
            _ ≤ C_1 * L ^ (-(100 : ℝ)) * 3 := by gcongr
            _ ≤ 3 * C_1 * L ^ (-(1 / 1000 : ℝ)) := by nlinarith [hL100_le]
        linarith
      · simp only [hj0, ↓reduceIte]
        have hj_pos : 1 ≤ j := by omega
        set j₁ : ℕ := j - 1
        have hj1_20 : j₁ ∈ Finset.range 20 := Finset.mem_range.mpr (by omega)
        have hj1_21 : j₁ ∈ Finset.range 21 := Finset.mem_range.mpr (by omega)
        have hj_eq : j = j₁ + 1 := by omega
        have hQX' : 16 * (3 * (chainQ L (j₁ + 1) : ℝ)) ≤ X' := by
          have : (chainQ L (j₁ + 1) : ℝ) ≤ (starQ L : ℝ) := by exact_mod_cast (hj_eq ▸ hQj_le)
          linarith
        have hα_lt : chainAlpha j₁ < chainAlpha (j₁ + 1) := by
          have := (chainExp_props.2.2.2.2 j₁ hj1_20); linarith [show (0 : ℝ) < 1 / (42 * (10 : ℝ) ^ 11) by positivity]
        have hlarge_j1 : ∀ t ∈ T0 (j₁ + 1), ∃ r' ∈ Finset.range (bucketCount (chainP L j₁) (chainQ L j₁) Δ),
            (bucketLeft (chainP L j₁) Δ r') ^ (-chainAlpha j₁) < ‖primeBucketPoly χ (chainP L j₁) (chainQ L j₁) Δ r' t‖ := fun t ht => by
          have hnot := (mem_partitionSlice.mp ht).2.2 j₁ (by omega)
          dsimp only [P_sm] at hnot; push Not at hnot; exact hnot
        have hmain := hsmj χ (omitPred L (j₁ + 1)) (chainP L j₁) (chainQ L j₁) (chainP L (j₁ + 1)) (chainQ L (j₁ + 1))
          Δ Δ X' (T + 2) (chainAlpha j₁) (chainAlpha (j₁ + 1))
          (by have := (h21 j₁ hj1_21).1; omega) (h21 j₁ hj1_21).2.1
          (by have := (h21 (j₁ + 1) (hj_eq ▸ hj)).1; omega) (h21 (j₁ + 1) (hj_eq ▸ hj)).2.1
          (h20 j₁ hj1_20) hΔ.1 hΔ.1 hX'_ge16 hQX' hT2_pos hT2_le_X' (hAlpha j₁ hj1_21).1 hα_lt
          (T0 (j₁ + 1)) (fun t ht => h𝒯_bd t (hTj_sub (hj_eq ▸ ht)))
          (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (hTj_sub (hj_eq ▸ h1)) t₂ (hTj_sub (hj_eq ▸ h2)) hne)
          (fun t ht => (mem_partitionSlice.mp ht).2.1) hlarge_j1
        have hmain_bd : ∑ t ∈ T0 (j₁ + 1), ‖∑ r ∈ Finset.range (bucketCount (chainP L (j₁ + 1)) (chainQ L (j₁ + 1)) Δ),
              primeBucketPoly χ (chainP L (j₁ + 1)) (chainQ L (j₁ + 1)) Δ r t *
                siftedCofactorPoly χ (omitPred L (j₁ + 1)) (chainP L (j₁ + 1)) (chainQ L (j₁ + 1)) X' Δ r t‖ ^ 2 ≤
            C_step * L ^ (-(1 / 1000 : ℝ)) := by
          have hpf := hPrefj j₁ hj1_20
          have hmul_eq : C_step * ((bucketCount (chainP L (j₁ + 1)) (chainQ L (j₁ + 1)) Δ : ℝ) ^ 2) *
                (bucketCount (chainP L j₁) (chainQ L j₁) Δ : ℝ) * ((chainQ L j₁ : ℝ) ^ 2) *
                (2 + (((⌈Real.log (3 * (chainQ L (j₁ + 1) : ℝ)) / Real.log (chainP L j₁ : ℝ)⌉₊ + 1 : ℕ) : ℝ) + Real.log (6 * (chainQ L j₁ : ℝ))) ^ 2) *
                (Real.exp (2 * ((⌈Real.log (3 * (chainQ L (j₁ + 1) : ℝ)) / Real.log (chainP L j₁ : ℝ)⌉₊ + 1 : ℕ) : ℝ)) *
                  (6 * ((⌈Real.log (3 * (chainQ L (j₁ + 1) : ℝ)) / Real.log (chainP L j₁ : ℝ)⌉₊ + 1 : ℕ) : ℝ) + 9) ^
                    (⌈Real.log (3 * (chainQ L (j₁ + 1) : ℝ)) / Real.log (chainP L j₁ : ℝ)⌉₊ + 1)) *
                (chainP L (j₁ + 1) : ℝ) ^ (-2 * (chainAlpha (j₁ + 1) - chainAlpha j₁)) =
              C_step * (((bucketCount (chainP L (j₁ + 1)) (chainQ L (j₁ + 1)) Δ : ℝ) ^ 2) *
                (bucketCount (chainP L j₁) (chainQ L j₁) Δ : ℝ) * ((chainQ L j₁ : ℝ) ^ 2) *
                (2 + (((⌈Real.log (3 * (chainQ L (j₁ + 1) : ℝ)) / Real.log (chainP L j₁ : ℝ)⌉₊ + 1 : ℕ) : ℝ) + Real.log (6 * (chainQ L j₁ : ℝ))) ^ 2) *
                (Real.exp (2 * ((⌈Real.log (3 * (chainQ L (j₁ + 1) : ℝ)) / Real.log (chainP L j₁ : ℝ)⌉₊ + 1 : ℕ) : ℝ)) *
                  (6 * ((⌈Real.log (3 * (chainQ L (j₁ + 1) : ℝ)) / Real.log (chainP L j₁ : ℝ)⌉₊ + 1 : ℕ) : ℝ) + 9) ^
                    (⌈Real.log (3 * (chainQ L (j₁ + 1) : ℝ)) / Real.log (chainP L j₁ : ℝ)⌉₊ + 1)) *
                (chainP L (j₁ + 1) : ℝ) ^ (-2 * (chainAlpha (j₁ + 1) - chainAlpha j₁))) := by ring
          exact hmain.trans (hmul_eq.le.trans ((mul_le_mul_of_nonneg_left hpf hC_step.le).trans (mul_le_mul_of_nonneg_left hL100_le hC_step.le)))
        rw [hj_eq] at htri hram_j ⊢; linarith
    -- Bound `𝒯_S = U.filter P_st` and `𝒯_L = U.filter (¬ P_st)`
    set 𝒯_S := U.filter P_st
    set 𝒯_L := U.filter (fun t => ¬ P_st t)
    have hTS_sub : 𝒯_S ⊆ 𝒯 := fun t ht => (mem_partitionRest.mp (Finset.mem_filter.mp ht).1).1
    have hTL_sub : 𝒯_L ⊆ 𝒯 := fun t ht => (mem_partitionRest.mp (Finset.mem_filter.mp ht).1).1
    have hP0_le_st : chainP L 0 ≤ starP L := (h21 0 (Finset.mem_range.mpr (by omega))).2.1.trans (hQ_lt_starP 0 (Finset.mem_range.mpr (by omega))).le
    have hram_TS := hram_sub 𝒯_S hTS_sub (omitStarPred L) (starP L) (starQ L) hP0_le_st hst.2.1 le_rfl hinv_star (goodPred_iff_omitStarPred L)
    have hram_TL := hram_sub 𝒯_L hTL_sub (omitStarPred L) (starP L) (starQ L) hP0_le_st hst.2.1 le_rfl hinv_star (goodPred_iff_omitStarPred L)
    have hcards_X := hcards X hX_card_le X' hX'_lo hX'_hi χ (T + 2) hT2_1 hT2_le_X'
    have hRs_le : (bucketCount (starP L) (starQ L) Δ : ℝ) ≤ 4 * L ^ (1 + 1 / 1000 : ℝ) := by
      have h1 := bucketCount_le_add_two (by omega : 1 ≤ starP L) hst.2.1 (Δ := Δ)
      have hlog : Real.log ((starQ L : ℝ) / (starP L : ℝ)) ≤ L := by
        rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
        have hQle : L / (500 * Real.log L) ≤ L := div_le_self hL_pos.le (by
          have h1L : 1 ≤ Real.log L := by
            have he : Real.exp 1 ≤ L := by linarith only [Real.exp_one_lt_d9, hL100]
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
          linarith only [h1L])
        linarith only [hst.2.2.2.2.2.2, hQle, Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ starP L) : (1 : ℝ) ≤ (starP L : ℝ))]
      have hprod : (Δ : ℝ) * Real.log ((starQ L : ℝ) / (starP L : ℝ)) ≤ 2 * L ^ (1 + 1 / 1000 : ℝ) := by
        have hlog_nn : 0 ≤ Real.log ((starQ L : ℝ) / (starP L : ℝ)) :=
          Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega : 0 < starP L))).mpr (by exact_mod_cast hst.2.1))
        calc _ ≤ (2 * L ^ (1 / 1000 : ℝ)) * L := mul_le_mul hΔ.2 hlog hlog_nn (by positivity)
          _ = 2 * (L ^ (1 : ℝ) * L ^ (1 / 1000 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 2 * L ^ (1 + 1 / 1000 : ℝ) := by rw [← Real.rpow_add hL_pos]
      have h2le : (2 : ℝ) ≤ 2 * L ^ (1 + 1 / 1000 : ℝ) := by
        have : (1 : ℝ) ≤ L ^ (1 + 1 / 1000 : ℝ) := Real.one_le_rpow (by linarith only [hL100]) (by norm_num); linarith only [this]
      linarith only [h1, hprod, h2le]
    -- `𝒯_S` main bound
    have hTS_main : ∑ t ∈ 𝒯_S, ‖∑ r ∈ Finset.range (bucketCount (starP L) (starQ L) Δ),
          primeBucketPoly χ (starP L) (starQ L) Δ r t * siftedCofactorPoly χ (omitStarPred L) (starP L) (starQ L) X' Δ r t‖ ^ 2 ≤
        128 * C₉ * L ^ (-(1 / 1000 : ℝ)) := by
      have hQX' : 16 * (3 * (starQ L : ℝ)) ≤ X' := by linarith only [h3stQ, h16_ok, hX'_ge_exp]
      have hsl := hsmall_last χ (omitStarPred L) (starP L) (starQ L) Δ X' (T + 2) (L ^ (-(100 : ℝ)))
        (by omega) hst.2.1 hΔ.1 hX'_ge16 hQX' hT2_pos (by positivity) 𝒯_S
        (fun t ht => h𝒯_bd t (hTS_sub ht)) (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (hTS_sub h1) t₂ (hTS_sub h2) hne)
        (fun t ht => (Finset.mem_filter.mp ht).2)
      have hcard_S : (𝒯_S.card : ℝ) * (X' / (3 * (starQ L : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) *
          ((T + 2) + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ) ≤ 1 := by
        have hbig20 : ∀ t ∈ 𝒯_S, ∃ r ∈ Finset.range (bucketCount (chainP L 20) (chainQ L 20) Δ),
            (bucketLeft (chainP L 20) Δ r) ^ (-chainAlpha 20) < ‖primeBucketPoly χ (chainP L 20) (chainQ L 20) Δ r t‖ := fun t ht => by
          have hnot := (mem_partitionRest.mp (Finset.mem_filter.mp ht).1).2 20 (by omega)
          dsimp only [P_sm] at hnot; push Not at hnot; exact hnot
        exact hcards_X.1 𝒯_S (fun t ht => h𝒯_bd t (hTS_sub ht))
          (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (hTS_sub h1) t₂ (hTS_sub h2) hne) hbig20
      have hRV : ((bucketCount (starP L) (starQ L) Δ : ℝ) ^ 2) * (L ^ (-(100 : ℝ))) ^ 2 ≤ 16 * L ^ (-(1 / 1000 : ℝ)) := by
        have h1 : (bucketCount (starP L) (starQ L) Δ : ℝ) ^ 2 ≤ 16 * L ^ (2 + 2 / 1000 : ℝ) := by
          calc (bucketCount (starP L) (starQ L) Δ : ℝ) ^ 2
              ≤ (4 * L ^ (1 + 1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRs_le 2
            _ = 16 * (L ^ (1 + 1 / 1000 : ℝ)) ^ (2 : ℕ) := by ring
            _ = 16 * L ^ (2 + 2 / 1000 : ℝ) := by
                rw [← Real.rpow_natCast (L ^ _) 2, ← Real.rpow_mul hL_pos.le]; congr 2; norm_num
        have h2 : (L ^ (-(100 : ℝ))) ^ 2 = L ^ (-(200 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
        rw [h2]
        calc _ ≤ (16 * L ^ (2 + 2 / 1000 : ℝ)) * L ^ (-(200 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 16 * L ^ (2 + 2 / 1000 - 200 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hL_pos, sub_eq_add_neg]
          _ ≤ 16 * L ^ (-(1 / 1000 : ℝ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
      calc _ ≤ 4 * C₉ * (((bucketCount (starP L) (starQ L) Δ : ℝ) ^ 2) * (L ^ (-(100 : ℝ))) ^ 2) *
              (1 + (𝒯_S.card : ℝ) * (X' / (3 * (starQ L : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) * ((T + 2) + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) := by
            linarith [hsl, show 4 * C₉ * ((bucketCount (starP L) (starQ L) Δ : ℝ) ^ 2) * (L ^ (-(100 : ℝ))) ^ 2 *
              (1 + (𝒯_S.card : ℝ) * (X' / (3 * (starQ L : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) * (T + 2 + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) =
              4 * C₉ * (((bucketCount (starP L) (starQ L) Δ : ℝ) ^ 2) * (L ^ (-(100 : ℝ))) ^ 2) *
              (1 + (𝒯_S.card : ℝ) * (X' / (3 * (starQ L : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) * ((T + 2) + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) by ring]
        _ ≤ 4 * C₉ * (16 * L ^ (-(1 / 1000 : ℝ))) * (1 + 1) := by gcongr
        _ = 128 * C₉ * L ^ (-(1 / 1000 : ℝ)) := by ring
    -- `𝒯_L` main bound via `siftedCofactorPoly_halasz_uncond` + `large_last_interval_l2_bound_uncond`
    set E_cof : ℝ := (2 : ℝ) ^ (21 : ℕ) * C_cof * (5 * L ^ (1 / 2000 - 1 / 256 : ℝ))
    have hEc_nn : 0 ≤ E_cof := by dsimp only [E_cof]; positivity
    have hcof_unif : ∀ t ∈ 𝒯_L, ∀ r ∈ Finset.range (bucketCount (starP L) (starQ L) Δ),
        ‖siftedCofactorPoly χ (omitStarPred L) (starP L) (starQ L) X' Δ r t‖ ≤ E_cof := fun t ht r hr => by
      let E_fam : ℕ → Finset ℕ := fun j => (Finset.Icc (chainP L j) (chainQ L j)).filter Nat.Prime
      have hpred_eq : omitStarPred L = (fun m => ∀ j ∈ Finset.range 21, ∃ p ∈ E_fam j, p ∣ m) := by
        funext m; unfold omitStarPred omegaIcc E_fam; apply propext
        refine forall₂_congr fun j _ => ?_
        constructor
        · intro h; obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le zero_lt_one h)
          have hm := Finset.mem_filter.mp hp; exact ⟨p, Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩, hm.2.2⟩
        · rintro ⟨p, hp, hdvd⟩; have hm := Finset.mem_filter.mp hp
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hm.1, hm.2, hdvd⟩⟩
      rw [hpred_eq]
      set M : ℝ := X' / bucketLeft (starP L) Δ r
      have hLr_le3Q : bucketLeft (starP L) Δ r ≤ 3 * (starQ L : ℝ) := bucketLeft_le_three_mul (by omega) hst.2.1 hΔ.1 (Finset.mem_range.mp hr)
      have hLr_pos : 0 < bucketLeft (starP L) Δ r := by unfold bucketLeft; exact mul_pos (Nat.cast_pos.mpr (by omega)) (Real.exp_pos _)
      have hM_ge_exp : Real.exp (L / 5) ≤ M := by
        have h1 : Real.exp (L / 4) / Real.exp (L / 400) ≤ M :=
          div_le_div₀ hX'_pos.le hX'_ge_exp hLr_pos (hLr_le3Q.trans h3stQ)
        rw [← Real.exp_sub] at h1
        exact (Real.exp_le_exp.mpr (by linarith)).trans h1
      have hM_ge_M0 : M₀ ≤ M := hM0_ok.trans hM_ge_exp
      have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) hM_ge_M0
      have hlogM_ge : L / 5 ≤ Real.log M := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hM_ge_exp
      have hq_M : (q : ℝ) ≤ (Real.log (M ^ (3 / 4 : ℝ))) ^ (1 / 125 : ℝ) := by
        rw [Real.log_rpow hM_pos]
        exact hq_le.trans (hq_ok.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)))
      have ht_M : |t| ≤ M ^ (3 / 2 : ℝ) / 2 := by
        have hM_ge_X' : X' ^ (9 / 10 : ℝ) ≤ M := by
          have h1 : 3 * (starQ L : ℝ) ≤ X' ^ (1 / 10 : ℝ) := by
            rw [Real.rpow_def_of_pos hX'_pos]
            exact h3stQ.trans (Real.exp_le_exp.mpr (by
              have : L / 4 ≤ Real.log X' := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX'_ge_exp
              linarith))
          rw [le_div_iff₀ hLr_pos]
          calc X' ^ (9 / 10 : ℝ) * bucketLeft (starP L) Δ r ≤ X' ^ (9 / 10 : ℝ) * (3 * (starQ L : ℝ)) := mul_le_mul_of_nonneg_left hLr_le3Q (by positivity)
            _ ≤ X' ^ (9 / 10 : ℝ) * X' ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = X' := by rw [← Real.rpow_add hX'_pos]; norm_num
        have h2X' : 2 * X' ≤ M ^ (3 / 2 : ℝ) := by
          have h1 := Real.rpow_le_rpow (by positivity) hM_ge_X' (by norm_num : (0 : ℝ) ≤ 3 / 2)
          rw [← Real.rpow_mul hX'_pos.le] at h1
          have h2 : 2 * X' ≤ X' ^ (27 / 20 : ℝ) := by
            have hX'20 : (2 : ℝ) ≤ X' ^ (7 / 20 : ℝ) := by
              have : (16 : ℝ) ≤ X' := hX'_ge16
              have h4 : (2 : ℝ) ≤ (16 : ℝ) ^ (7 / 20 : ℝ) := by
                have h216 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
                  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                rw [h216]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              exact h4.trans (Real.rpow_le_rpow (by norm_num) this (by norm_num))
            calc 2 * X' ≤ X' ^ (7 / 20 : ℝ) * X' ^ (1 : ℝ) := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hX'20 hX'_pos.le
              _ = X' ^ (27 / 20 : ℝ) := by rw [← Real.rpow_add hX'_pos]; norm_num
          exact h2.trans (by simpa [show (9 / 10 : ℝ) * (3 / 2 : ℝ) = 27 / 20 by norm_num] using h1)
        linarith [h𝒯_bd t (hTL_sub ht)]
      have hQM : (starQ L : ℝ) ≤ M ^ (3 / 4 : ℝ) := by
        have h1 : (starQ L : ℝ) ≤ Real.exp (L / 400) := by linarith [h3stQ, Nat.cast_nonneg (α := ℝ) (starQ L)]
        have h2 : Real.exp (L / 400) ≤ (Real.exp (L / 5)) ^ (3 / 4 : ℝ) := by
          rw [← Real.exp_mul]; exact Real.exp_le_exp.mpr (by linarith)
        exact h1.trans (h2.trans (Real.rpow_le_rpow (Real.exp_pos _).le hM_ge_exp (by norm_num)))
      have hE_ok : ∀ j ∈ Finset.range 21, ∀ p ∈ E_fam j, p.Prime ∧ p ≤ ⌊M ^ (3 / 4 : ℝ)⌋₊ ∧ p ∉ (Finset.Icc (starP L) (starQ L)).filter Nat.Prime := fun j hj p hp => by
        have hm := Finset.mem_filter.mp hp
        have hp_le_st : p < starP L := lt_of_le_of_lt (Finset.mem_Icc.mp hm.1).2 (hQ_lt_starP j hj)
        refine ⟨hm.2, Nat.le_floor ((by exact_mod_cast (hp_le_st.le.trans hst.2.1) : (p : ℝ) ≤ (starQ L : ℝ)).trans hQM), fun hmem => by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1; omega⟩
      have hcr := hcof χ (Finset.range 21) E_fam (starP L) (starQ L) Δ r X' t hM_ge_M0 hq_M ht_M (by omega) hst.2.1 hQM hE_ok
      rw [Finset.card_range] at hcr
      -- Bound `(log Q_* / log P_*) * (log M)^{-1/256} + (log Q_* / log P_*)^3 * exp(-log M / (4 log Q_*)) ≤ 5 * L^{1/2000 - 1/256}`
      have hrat_le : Real.log (starQ L : ℝ) / Real.log (starP L : ℝ) ≤ L ^ (1 / 2000 : ℝ) := by
        have h1 : L / (500 * Real.log L) ≤ L / 2 := div_le_div_of_nonneg_left hL_pos.le (by norm_num) (by
          have h1L : 1 ≤ Real.log L := by
            have he : Real.exp 1 ≤ L := by linarith only [Real.exp_one_lt_d9, hL100]
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
          linarith only [h1L])
        calc _ ≤ (L / 2) / (L ^ (1999 / 2000 : ℝ) / 2) := div_le_div₀ (by positivity) (hst.2.2.2.2.2.2.trans h1) (by positivity) hst.2.2.2.1
          _ = L ^ (1 : ℝ) / L ^ (1999 / 2000 : ℝ) := by rw [Real.rpow_one]; ring
          _ = L ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_sub hL_pos]; norm_num
      have ht1 : (Real.log (starQ L : ℝ) / Real.log (starP L : ℝ)) * (Real.log M) ^ (-(1 / 256 : ℝ)) ≤ 2 * L ^ (1 / 2000 - 1 / 256 : ℝ) := by
        have hlm : (Real.log M) ^ (-(1 / 256 : ℝ)) ≤ 2 * L ^ (-(1 / 256 : ℝ)) := by
          have h5 : (5 : ℝ) ^ (1 / 256 : ℝ) ≤ 2 := by
            have h1 : (5 : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by norm_num
            have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 256)
            rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((256 : ℕ) : ℝ) * (1 / 256 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
          rw [Real.rpow_neg (by linarith), Real.rpow_neg hL_pos.le]
          calc ((Real.log M) ^ (1 / 256 : ℝ))⁻¹ ≤ ((L / 5) ^ (1 / 256 : ℝ))⁻¹ :=
                inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlogM_ge (by norm_num))
            _ = (5 : ℝ) ^ (1 / 256 : ℝ) * (L ^ (1 / 256 : ℝ))⁻¹ := by
                rw [Real.div_rpow hL_pos.le (by norm_num), inv_div, div_eq_mul_inv]
            _ ≤ 2 * (L ^ (1 / 256 : ℝ))⁻¹ := mul_le_mul_of_nonneg_right h5 (by positivity)
        calc _ ≤ L ^ (1 / 2000 : ℝ) * (2 * L ^ (-(1 / 256 : ℝ))) :=
              mul_le_mul hrat_le hlm (Real.rpow_nonneg (by linarith only [hlogM_ge, hL_pos]) _) (by positivity)
          _ = 2 * (L ^ (1 / 2000 : ℝ) * L ^ (-(1 / 256 : ℝ))) := by ring
          _ = 2 * L ^ (1 / 2000 - 1 / 256 : ℝ) := by rw [← Real.rpow_add hL_pos, sub_eq_add_neg]
      have ht2 : (Real.log (starQ L : ℝ) / Real.log (starP L : ℝ)) ^ 3 * Real.exp (-Real.log M / (4 * Real.log (starQ L : ℝ))) ≤
          L ^ (1 / 2000 - 1 / 256 : ℝ) := by
        have hrat3 : (Real.log (starQ L : ℝ) / Real.log (starP L : ℝ)) ^ 3 ≤ L ^ (3 / 2000 : ℝ) := by
          calc (Real.log (starQ L : ℝ) / Real.log (starP L : ℝ)) ^ 3
              ≤ (L ^ (1 / 2000 : ℝ)) ^ (3 : ℕ) :=
                pow_le_pow_left₀ (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ starQ L)))
                  (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ starP L)))) hrat_le 3
            _ = L ^ (3 / 2000 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; norm_num
        have hexp_L : Real.exp (-Real.log M / (4 * Real.log (starQ L : ℝ))) ≤ L ^ (-(25 : ℝ)) := by
          have hlogQ_pos : 0 < Real.log (starQ L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < starQ L))
          have hdiv_ge : 25 * Real.log L ≤ Real.log M / (4 * Real.log (starQ L : ℝ)) := by
            have h1 : 4 * Real.log (starQ L : ℝ) ≤ L / (125 * Real.log L) := by
              have := mul_le_mul_of_nonneg_left hst.2.2.2.2.2.2 (by norm_num : (0 : ℝ) ≤ 4)
              linarith [show 4 * (L / (500 * Real.log L)) = L / (125 * Real.log L) by ring]
            calc 25 * Real.log L = (L / 5) / (L / (125 * Real.log L)) := by
                  field_simp [hL_pos.ne', (Real.log_pos (by linarith : (1 : ℝ) < L)).ne']; ring
              _ ≤ Real.log M / (4 * Real.log (starQ L : ℝ)) :=
                  div_le_div₀ (by linarith only [hlogM_ge, hL_pos]) hlogM_ge (by positivity) h1
          rw [Real.rpow_def_of_pos hL_pos]
          refine Real.exp_le_exp.mpr ?_
          linarith [show -Real.log M / (4 * Real.log (starQ L : ℝ)) = -(Real.log M / (4 * Real.log (starQ L : ℝ))) by ring]
        calc _ ≤ L ^ (3 / 2000 : ℝ) * L ^ (-(25 : ℝ)) := mul_le_mul hrat3 hexp_L (Real.exp_pos _).le (by positivity)
          _ = L ^ (3 / 2000 - 25 : ℝ) := by rw [← Real.rpow_add hL_pos, sub_eq_add_neg]
          _ ≤ L ^ (1 / 2000 - 1 / 256 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      refine hcr.trans ?_
      have hnn_L : 0 ≤ L ^ (1 / 2000 - 1 / 256 : ℝ) := by positivity
      dsimp only [E_cof]; gcongr; linarith only [ht1, ht2, hnn_L]
    have hTL_main : ∑ t ∈ 𝒯_L, ‖∑ r ∈ Finset.range (bucketCount (starP L) (starQ L) Δ),
          primeBucketPoly χ (starP L) (starQ L) Δ r t * siftedCofactorPoly χ (omitStarPred L) (starP L) (starQ L) X' Δ r t‖ ^ 2 ≤
        4000 * C_L * ((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2 * L ^ (-(1 / 1000 : ℝ)) := by
      have hll := hlarge_last χ (omitStarPred L) (starP L) (starQ L) Δ X' (T + 2) E_cof
        (by omega) hst.2.1 hΔ.1 hT2_pos hEc_nn 𝒯_L
        (fun t ht => h𝒯_bd t (hTL_sub ht)) (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (hTL_sub h1) t₂ (hTL_sub h2) hne) hcof_unif
      have hcard_L : (𝒯_L.card : ℝ) *
          Real.exp (-c_V * Real.log (starP L : ℝ) / (Real.log (9 * (starQ L : ℝ) + (T + 2) + 16)) ^ (3 / 4 : ℝ)) *
          (Real.log (9 * (starQ L : ℝ) + (T + 2) + 16)) ^ 2 ≤ 1 := by
        have hbig_st : ∀ t ∈ 𝒯_L, ∃ r ∈ Finset.range (bucketCount (starP L) (starQ L) Δ),
            L ^ (-(100 : ℝ)) < ‖primeBucketPoly χ (starP L) (starQ L) Δ r t‖ := fun t ht => by
          have hnot := (Finset.mem_filter.mp ht).2
          dsimp only [P_st] at hnot; push Not at hnot; exact hnot
        exact hcards_X.2 𝒯_L (fun t ht => h𝒯_bd t (hTL_sub ht))
          (fun t₁ h1 t₂ h2 hne => h𝒯_sep t₁ (hTL_sub h1) t₂ (hTL_sub h2) hne) hbig_st
      have hlogPs_pos : 0 < Real.log (starP L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < starP L))
      have hfac2 : 1 / (Real.log (starP L : ℝ)) ^ 2 +
          (𝒯_L.card : ℝ) * Real.exp (-c_V * Real.log (starP L : ℝ) / (Real.log (9 * (starQ L : ℝ) + (T + 2) + 16)) ^ (3 / 4 : ℝ)) *
            (Real.log (9 * (starQ L : ℝ) + (T + 2) + 16)) ^ 2 / (Real.log (starP L : ℝ)) ^ 2 ≤
          2 / (Real.log (starP L : ℝ)) ^ 2 := by
        have h1 := div_le_div_of_nonneg_right hcard_L (sq_nonneg (Real.log (starP L : ℝ)))
        have h2 : 1 / (Real.log (starP L : ℝ)) ^ 2 + 1 / (Real.log (starP L : ℝ)) ^ 2 = 2 / (Real.log (starP L : ℝ)) ^ 2 := by ring
        linarith only [h1, h2]
      have hRs_div_logP : (bucketCount (starP L) (starQ L) Δ : ℝ) / Real.log (starP L : ℝ) ≤ 8 * L ^ (3 / 2000 : ℝ) := by
        calc _ ≤ (4 * L ^ (1 + 1 / 1000 : ℝ)) / (L ^ (1999 / 2000 : ℝ) / 2) :=
              div_le_div₀ (by positivity) hRs_le (by positivity) hst.2.2.2.1
          _ = 8 * (L ^ (1 + 1 / 1000 : ℝ) / L ^ (1999 / 2000 : ℝ)) := by ring
          _ = 8 * L ^ (3 / 2000 : ℝ) := by rw [← Real.rpow_sub hL_pos]; norm_num
      have hprod_L : ((bucketCount (starP L) (starQ L) Δ : ℝ) ^ 2) * E_cof ^ 2 * (2 / (Real.log (starP L : ℝ)) ^ 2) ≤
          4000 * ((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2 * L ^ (-(1 / 1000 : ℝ)) := by
        have hrew : ((bucketCount (starP L) (starQ L) Δ : ℝ) ^ 2) * E_cof ^ 2 * (2 / (Real.log (starP L : ℝ)) ^ 2) =
            2 * ((bucketCount (starP L) (starQ L) Δ : ℝ) / Real.log (starP L : ℝ)) ^ 2 * E_cof ^ 2 := by rw [div_pow]; ring
        rw [hrew]
        have h1 : ((bucketCount (starP L) (starQ L) Δ : ℝ) / Real.log (starP L : ℝ)) ^ 2 ≤ 64 * L ^ (3 / 1000 : ℝ) := by
          have := pow_le_pow_left₀ (by positivity) hRs_div_logP 2
          rw [mul_pow, ← Real.rpow_natCast (L ^ _) 2, ← Real.rpow_mul hL_pos.le] at this; norm_num at this; exact this
        have h2 : E_cof ^ 2 = ((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2 * (25 * L ^ (2 * (1 / 2000 - 1 / 256) : ℝ)) := by
          dsimp only [E_cof]; rw [mul_pow]; congr 1
          rw [mul_pow, ← Real.rpow_natCast (L ^ (1 / 2000 - 1 / 256 : ℝ)) 2, ← Real.rpow_mul hL_pos.le,
            show (5 : ℝ) ^ (2 : ℕ) = 25 by norm_num,
            show (1 / 2000 - 1 / 256 : ℝ) * ((2 : ℕ) : ℝ) = 2 * (1 / 2000 - 1 / 256) by push_cast; ring]
        rw [h2]
        calc 2 * ((bucketCount (starP L) (starQ L) Δ : ℝ) / Real.log (starP L : ℝ)) ^ 2 *
              (((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2 * (25 * L ^ (2 * (1 / 2000 - 1 / 256) : ℝ)))
            ≤ 2 * (64 * L ^ (3 / 1000 : ℝ)) * (((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2 * (25 * L ^ (2 * (1 / 2000 - 1 / 256) : ℝ))) := by gcongr
          _ = 3200 * ((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2 * (L ^ (3 / 1000 : ℝ) * L ^ (2 * (1 / 2000 - 1 / 256) : ℝ)) := by ring
          _ = 3200 * ((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2 * L ^ (3 / 1000 + 2 * (1 / 2000 - 1 / 256) : ℝ) := by rw [← Real.rpow_add hL_pos]
          _ ≤ 4000 * ((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2 * L ^ (-(1 / 1000 : ℝ)) := by
              have hexp : L ^ (3 / 1000 + 2 * (1 / 2000 - 1 / 256) : ℝ) ≤ L ^ (-(1 / 1000 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              have h32 : (3200 : ℝ) ≤ 4000 := by norm_num
              gcongr
      calc _ ≤ C_L * ((bucketCount (starP L) (starQ L) Δ : ℝ) ^ 2) * E_cof ^ 2 * (2 / (Real.log (starP L : ℝ)) ^ 2) :=
            hll.trans (mul_le_mul_of_nonneg_left hfac2 (by positivity))
        _ = C_L * (((bucketCount (starP L) (starQ L) Δ : ℝ) ^ 2) * E_cof ^ 2 * (2 / (Real.log (starP L : ℝ)) ^ 2)) := by ring
        _ ≤ C_L * (4000 * ((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2 * L ^ (-(1 / 1000 : ℝ))) := mul_le_mul_of_nonneg_left hprod_L hC_L.le
        _ = 4000 * C_L * ((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2 * L ^ (-(1 / 1000 : ℝ)) := by ring
    -- Combine `𝒯_S` and `𝒯_L` with their Ramaré errors
    have hTS_tot : ∑ t ∈ 𝒯_S, ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2 ≤
        (2 * (14 * C_ram) + 2 * (128 * C₉)) * L ^ (-(1 / 1000 : ℝ)) := by
      have htri : ∑ t ∈ 𝒯_S, ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2 ≤
          2 * (∑ t ∈ 𝒯_S, ‖siftedMuChiPoly χ (goodPred L) X' t -
              ∑ r ∈ Finset.range (bucketCount (starP L) (starQ L) Δ),
                primeBucketPoly χ (starP L) (starQ L) Δ r t * siftedCofactorPoly χ (omitStarPred L) (starP L) (starQ L) X' Δ r t‖ ^ 2) +
          2 * (∑ t ∈ 𝒯_S, ‖∑ r ∈ Finset.range (bucketCount (starP L) (starQ L) Δ),
                primeBucketPoly χ (starP L) (starQ L) Δ r t * siftedCofactorPoly χ (omitStarPred L) (starP L) (starQ L) X' Δ r t‖ ^ 2) := by
        calc _ ≤ ∑ t ∈ 𝒯_S, (2 * ‖siftedMuChiPoly χ (goodPred L) X' t - _‖ ^ 2 + 2 * ‖_‖ ^ 2) :=
              Finset.sum_le_sum fun t _ => norm_sq_le_two_sub_add_two _ _
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith
    have hTL_tot : ∑ t ∈ 𝒯_L, ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2 ≤
        (2 * (14 * C_ram) + 2 * (4000 * C_L * ((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2)) * L ^ (-(1 / 1000 : ℝ)) := by
      have htri : ∑ t ∈ 𝒯_L, ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2 ≤
          2 * (∑ t ∈ 𝒯_L, ‖siftedMuChiPoly χ (goodPred L) X' t -
              ∑ r ∈ Finset.range (bucketCount (starP L) (starQ L) Δ),
                primeBucketPoly χ (starP L) (starQ L) Δ r t * siftedCofactorPoly χ (omitStarPred L) (starP L) (starQ L) X' Δ r t‖ ^ 2) +
          2 * (∑ t ∈ 𝒯_L, ‖∑ r ∈ Finset.range (bucketCount (starP L) (starQ L) Δ),
                primeBucketPoly χ (starP L) (starQ L) Δ r t * siftedCofactorPoly χ (omitStarPred L) (starP L) (starQ L) X' Δ r t‖ ^ 2) := by
        calc _ ≤ ∑ t ∈ 𝒯_L, (2 * ‖siftedMuChiPoly χ (goodPred L) X' t - _‖ ^ 2 + 2 * ‖_‖ ^ 2) :=
              Finset.sum_le_sum fun t _ => norm_sq_le_two_sub_add_two _ _
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith
    have hsum21 : ∑ j ∈ Finset.range 21, ∑ t ∈ T0 j, ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2 ≤
        (2 * (21 * (14 * C_ram)) + 2 * (3 * C_1 + 20 * C_step)) * L ^ (-(1 / 1000 : ℝ)) := by
      refine (Finset.sum_le_sum hper_j).trans_eq ?_
      rw [← Finset.sum_mul]; congr 1
      have hsp : Finset.range 21 = insert 0 ((Finset.range 21).erase 0) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_erase]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      have her : ∑ j ∈ (Finset.range 21).erase 0, (2 * (14 * C_ram) + if j = 0 then 2 * (3 * C_1) else 2 * C_step) =
          ∑ _j ∈ (Finset.range 21).erase 0, (2 * (14 * C_ram) + 2 * C_step) :=
        Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range, nsmul_eq_mul]
      norm_num; ring
    refine hpart.trans ?_
    have htot := add_le_add (add_le_add hsum21 hTS_tot) hTL_tot
    have hC_ge : (2 * (21 * (14 * C_ram)) + 2 * (3 * C_1 + 20 * C_step)) +
        (2 * (14 * C_ram) + 2 * (128 * C₉)) +
        (2 * (14 * C_ram) + 2 * (4000 * C_L * ((2 : ℝ) ^ (21 : ℕ) * C_cof) ^ 2)) ≤ C_P / 2 := by
      dsimp only [C_P]; linarith
    rw [← add_mul, ← add_mul] at htot
    refine le_trans (le_of_eq ?_) (htot.trans (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hL_pos.le (-(1 / 1000 : ℝ)))))
    congr 1
    · congr 1; exact Finset.sum_congr (by ext t; simp only [𝒯_S, Finset.mem_filter]) fun _ _ => rfl
    · exact Finset.sum_congr (by ext t; simp only [𝒯_L, Finset.mem_filter]) fun _ _ => rfl
  calc ∫ t in Set.Icc (-T) T, ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2
      ≤ (∑ t ∈ 𝒯₁, ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2) + ∑ t ∈ 𝒯₂, ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2 := hint_le
    _ ≤ (C_P / 2) * L ^ (-(1 / 1000 : ℝ)) + (C_P / 2) * L ^ (-(1 / 1000 : ℝ)) :=
        add_le_add (hdiscrete 𝒯₁ h1_bd h1_sep) (hdiscrete 𝒯₂ h2_bd h2_sep)
    _ = C_P * L ^ (-(1 / 1000 : ℝ)) := by ring

/-- Concrete non-vacuity witness for `QuantProp1`. -/
example :
    ∃ C_P X₀ : ℝ, 0 < C_P ∧ 100 ≤ X₀ ∧
      ∫ t in Set.Icc (-1 : ℝ) 1, ‖siftedMuChiPoly (1 : DirichletCharacter ℂ 1) (goodPred (Real.log X₀)) X₀ t‖ ^ 2 ≤
        C_P * (Real.log X₀) ^ (-(1 / 1000 : ℝ)) := by
  obtain ⟨C_P, X₀, hCP, hX₀, hmain⟩ := tt25_mr_prop1_sifted_uncond
  refine ⟨C_P, max X₀ (Real.exp (Real.exp 100000)), hCP, hX₀.trans (le_max_left _ _), ?_⟩
  set X₁ := max X₀ (Real.exp (Real.exp 100000))
  have hX1_ge : X₀ ≤ X₁ := le_max_left _ _
  have hX1_ge1 : (1 : ℝ) ≤ X₁ := by linarith
  have hX1_4 : X₁ ^ (1 / 4 : ℝ) ≤ X₁ := (Real.rpow_le_rpow_of_exponent_le hX1_ge1 (by norm_num)).trans (Real.rpow_one X₁).le
  have hlogX1 : Real.exp 100000 ≤ Real.log X₁ := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_max_right X₀ _)
  have h1q : ((1 : ℕ) : ℝ) ≤ (Real.log X₁) ^ (1 / 10000 : ℝ) := by
    simpa using Real.one_le_rpow (by linarith [Real.add_one_le_exp (100000 : ℝ)]) (by norm_num : (0 : ℝ) ≤ 1 / 10000)
  have h1T : (1 : ℝ) ≤ X₁ / Real.exp ((1 / 4 : ℝ) * (Real.log X₁) ^ (1 / 40000 : ℝ)) := by
    rw [le_div_iff₀ (Real.exp_pos _), one_mul]
    have h1 : (Real.log X₁) ^ (1 / 40000 : ℝ) ≤ Real.log X₁ :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (100000 : ℝ)]) (by norm_num)).trans (Real.rpow_one _).le
    calc Real.exp ((1 / 4 : ℝ) * (Real.log X₁) ^ (1 / 40000 : ℝ))
        ≤ Real.exp (Real.log X₁) := Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (100000 : ℝ)])
      _ = X₁ := Real.exp_log (by linarith)
  exact hmain X₁ hX1_ge X₁ hX1_4 (by linarith) 1 h1q 1 1 le_rfl h1T

end BallotBessel.ShortExpSum
