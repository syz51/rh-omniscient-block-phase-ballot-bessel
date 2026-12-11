/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.RichertBound
import BallotBessel.NonPretentious.ZeroFreeAndLogL
import FormalMath.Zeta23.FromPNTPlus.StrongPNTPrefix

/-!
# Unconditional Vinogradov–Korobov Zero-Free Region and `-ζ'/ζ` Bound (`ZetaVKLogDeriv`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
unconditional bounds for `riemannZeta` needed by `LargeValuesPrimes`:
1. `zeta_vk_zfr_unified`: unified VK zero-free region `σ ≥ 1 - c_Z / (log(|t| + 16))^{3/4}` for ALL `t : ℝ`.
2. `zeta_logderiv_vk_bound`: unconditional Borel–Carathéodory bound
   `‖-deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ C_ld * (log(T + 17))^2`
   on `σ = 1 - η / 4` for ALL `|t| ≤ T`, and on `σ ∈ [1 - η / 4, 2]` for ALL `5 ≤ |t| ≤ T`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real MeasureTheory
open BallotBessel.NonPretentious

namespace BallotBessel.ShortExpSum

/-- **Unified Unconditional VK Zero-Free Region for `riemannZeta` (`zeta_vk_zfr_unified`):**
There exists `c_Z ∈ (0, 1 / 8]` such that for ALL `t : ℝ` and ALL `σ : ℝ` with
`1 - c_Z / (Real.log (|t| + 16)) ^ (3 / 4 : ℝ) ≤ σ` and `(σ : ℂ) + (t : ℂ) * I ≠ 1`:
`riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0`. -/
theorem zeta_vk_zfr_unified :
    ∃ c_Z : ℝ, 0 < c_Z ∧ c_Z ≤ 1 / 8 ∧
      ∀ {σ t : ℝ},
        1 - c_Z / (Real.log (|t| + 16)) ^ (3 / 4 : ℝ) ≤ σ →
        (σ : ℂ) + (t : ℂ) * I ≠ 1 →
        riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
  obtain ⟨c_vk, hc_vk_pos, _, hvk⟩ := vk_LFunction_zfr
  obtain ⟨c_cl, hc_cl_pos, _, hcl⟩ := classical_LFunction_zfr
  -- Compactness on `|t| ≤ 5`: `h = LFunctionTrivChar₁ 1` is entire and nonzero on `{1} × [-5, 5]`
  let h : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
  have hh_cont : Continuous h := (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous
  let K : Set ℂ := (fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) '' Set.Icc (-5 : ℝ) 5
  have hK_cpt : IsCompact K :=
    isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hU_open : IsOpen {s : ℂ | h s ≠ 0} := isOpen_ne.preimage hh_cont
  have hK_sub : K ⊆ {s : ℂ | h s ≠ 0} := by
    rintro _ ⟨t, _, rfl⟩
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Set.mem_ofPred_eq, h, Complex.ofReal_zero, zero_mul, add_zero,
        DirichletCharacter.LFunctionTrivChar₁, Function.update_self, Nat.primeFactors_one, Finset.prod_empty]
      exact one_ne_zero
    · have hne1 : (1 : ℂ) + (t : ℂ) * I ≠ 1 := fun h1 => by
        have := congrArg Complex.im h1; simp at this; exact ht0 this
      simp only [Set.mem_ofPred_eq, h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne1,
        DirichletCharacter.LFunction_modOne_eq]
      exact mul_ne_zero (sub_ne_zero.mpr hne1) (riemannZeta_ne_zero_of_one_le_re (by simp))
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hK_cpt.exists_thickening_subset_open hU_open hK_sub
  set c_mid : ℝ := c_cl / Real.log (3 * (Real.exp 100 + 2))
  have hcmid_pos : 0 < c_mid := div_pos hc_cl_pos (Real.log_pos (by linarith [Real.exp_pos 100]))
  set c_Z : ℝ := min (1 / 8) (min (c_vk / 4) (min c_mid (δ₀ / 2)))
  have hcZ_pos : 0 < c_Z := by
    dsimp only [c_Z]; exact lt_min (by norm_num) (lt_min (by positivity) (lt_min hcmid_pos (by positivity)))
  have hcZ_le18 : c_Z ≤ 1 / 8 := min_le_left _ _
  refine ⟨c_Z, hcZ_pos, hcZ_le18, fun {σ t} hσ hne1 => ?_⟩
  have hlog16_ge1 : (1 : ℝ) ≤ Real.log (|t| + 16) := by
    have he : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith [abs_nonneg t] : Real.exp 1 ≤ |t| + 16)
  have hpow_ge1 : (1 : ℝ) ≤ (Real.log (|t| + 16)) ^ (3 / 4 : ℝ) := Real.one_le_rpow hlog16_ge1 (by norm_num)
  by_cases hσ1 : 1 ≤ σ
  · exact riemannZeta_ne_zero_of_one_le_re (by simp [hσ1])
  · push Not at hσ1
    by_cases ht5 : |t| ≤ 5
    · have hdist : dist ((σ : ℂ) + (t : ℂ) * I) ((1 : ℂ) + (t : ℂ) * I) < δ₀ := by
        rw [Complex.dist_eq, show (σ : ℂ) + (t : ℂ) * I - ((1 : ℂ) + (t : ℂ) * I) = ((σ - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        have hcZ_le_δ : c_Z ≤ δ₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hdiv_le : c_Z / (Real.log (|t| + 16)) ^ (3 / 4 : ℝ) ≤ c_Z := div_le_self hcZ_pos.le hpow_ge1
        linarith
      have hmem : (σ : ℂ) + (t : ℂ) * I ∈ Metric.thickening δ₀ K :=
        Metric.mem_thickening_iff.mpr ⟨(1 : ℂ) + (t : ℂ) * I, ⟨t, abs_le.mp ht5, rfl⟩, hdist⟩
      have hh_nz : h ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := hthick hmem
      simp only [h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne1,
        DirichletCharacter.LFunction_modOne_eq] at hh_nz
      exact fun hz => hh_nz (by simp [hz])
    · push Not at ht5
      by_cases ht100 : |t| ≤ Real.exp 100
      · have hcZ_mid : c_Z ≤ c_mid := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have hσ_cl : 1 - c_cl / Real.log (((1 : ℕ) + 2 : ℝ) * (|t| + 2)) ≤ σ := by
          have hlog_le : Real.log (((1 : ℕ) + 2 : ℝ) * (|t| + 2)) ≤ Real.log (3 * (Real.exp 100 + 2)) :=
            Real.log_le_log (by positivity) (by push_cast; linarith)
          have hdiv1 : c_mid ≤ c_cl / Real.log (((1 : ℕ) + 2 : ℝ) * (|t| + 2)) :=
            div_le_div_of_nonneg_left hc_cl_pos.le (Real.log_pos (by push_cast; linarith)) hlog_le
          have hdiv2 : c_Z / (Real.log (|t| + 16)) ^ (3 / 4 : ℝ) ≤ c_Z := div_le_self hcZ_pos.le hpow_ge1
          linarith
        have hnz := hcl 1 (1 : DirichletCharacter ℂ 1) ht5.le hσ_cl
        rwa [DirichletCharacter.LFunction_modOne_eq] at hnz
      · push Not at ht100
        set L : ℝ := Real.log (|t| + 2)
        have hL_ge : 100 ≤ L := by
          simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 100) (by linarith : Real.exp 100 ≤ |t| + 2)
        have hL_pos : 0 < L := by linarith
        have hLL_le : (Real.log L) ^ (1 / 3 : ℝ) ≤ 4 * L ^ (1 / 12 : ℝ) := by
          have h1 : (1 / 4 : ℝ) * Real.log L ≤ L ^ (1 / 4 : ℝ) := by
            have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ))
            rw [Real.log_rpow hL_pos] at this; linarith
          have h2 : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by linarith
          calc (Real.log L) ^ (1 / 3 : ℝ) ≤ (4 * L ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) :=
                Real.rpow_le_rpow (Real.log_nonneg (by linarith)) h2 (by norm_num)
            _ = (4 : ℝ) ^ (1 / 3 : ℝ) * (L ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ 4 * L ^ (1 / 12 : ℝ) := by
                rw [← Real.rpow_mul hL_pos.le, show (1 / 4 : ℝ) * (1 / 3 : ℝ) = 1 / 12 by norm_num]
                exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 4).le) (by positivity)
        have hden_le : L ^ (2 / 3 : ℝ) * (Real.log L) ^ (1 / 3 : ℝ) ≤ 4 * (Real.log (|t| + 16)) ^ (3 / 4 : ℝ) := by
          calc L ^ (2 / 3 : ℝ) * (Real.log L) ^ (1 / 3 : ℝ)
              ≤ L ^ (2 / 3 : ℝ) * (4 * L ^ (1 / 12 : ℝ)) := mul_le_mul_of_nonneg_left hLL_le (by positivity)
            _ = 4 * (L ^ (2 / 3 : ℝ) * L ^ (1 / 12 : ℝ)) := by ring
            _ = 4 * L ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
            _ ≤ 4 * (Real.log (|t| + 16)) ^ (3 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL_pos.le (Real.log_le_log (by positivity) (by linarith)) (by norm_num)) (by norm_num)
        have hcZ_vk : c_Z ≤ c_vk / 4 := (min_le_right _ _).trans (min_le_left _ _)
        have hσ_vk : 1 - c_vk / (L ^ (2 / 3 : ℝ) * (Real.log L) ^ (1 / 3 : ℝ)) ≤ σ := by
          have hLL_pos : 0 < Real.log L := Real.log_pos (by linarith)
          have h1 : c_vk / (4 * (Real.log (|t| + 16)) ^ (3 / 4 : ℝ)) ≤ c_vk / (L ^ (2 / 3 : ℝ) * (Real.log L) ^ (1 / 3 : ℝ)) :=
            div_le_div_of_nonneg_left hc_vk_pos.le (by positivity) hden_le
          have h2 : c_Z / (Real.log (|t| + 16)) ^ (3 / 4 : ℝ) ≤ c_vk / (4 * (Real.log (|t| + 16)) ^ (3 / 4 : ℝ)) := by
            rw [show c_vk / (4 * (Real.log (|t| + 16)) ^ (3 / 4 : ℝ)) = (c_vk / 4) / (Real.log (|t| + 16)) ^ (3 / 4 : ℝ) by ring]
            exact div_le_div_of_nonneg_right hcZ_vk (by positivity)
          linarith
        have hq1 : ((1 : ℕ) : ℝ) ≤ L ^ (1 / 25 : ℝ) := by
          simpa using Real.one_le_rpow (by linarith : (1 : ℝ) ≤ L) (by norm_num : (0 : ℝ) ≤ 1 / 25)
        have hnz := hvk 1 (1 : DirichletCharacter ℂ 1) ht100.le hq1 hσ_vk
        rwa [DirichletCharacter.LFunction_modOne_eq] at hnz

/-- Trivial `Re s > 1` bound `‖-ζ'(s) / ζ(s)‖ ≤ 40 / (σ - 1)^2` for `1 < σ ≤ 2`. -/
private lemma norm_zeta_logderiv_of_one_lt_re {σ t : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    ‖-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 40 / (σ - 1) ^ 2 := by
  have hre : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [hσ1]
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
  set δ : ℝ := (σ - 1) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hΛ_s := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ) + (t : ℂ) * I) hre
  have hζ_s : LSeriesSummable (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) := LSeriesSummable_one_iff.mpr (by simp [hδ_pos])
  have hζ_le : ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) n‖ ≤ 10 / δ := by
    have hreal : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + δ))) := by
      simpa [Real.rpow_neg] using Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)
    have hsum1 : ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) n‖ = ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ)) := by
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · rw [hn, LSeries.term_zero, norm_zero, Nat.cast_zero, Real.zero_rpow (by linarith)]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_one,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
        rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
    rw [hsum1]
    have htail : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-(1 + δ)) ≤ 1 / δ := by
      have h1 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-(1 + δ)) ≤
          ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-(1 + δ)) := fun N => by
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
          have hk12 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
          have hstep : ((k + 2 : ℕ) : ℝ) ^ (-(1 + δ)) ≤ ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-(1 + δ)) := by
            have hle : ∀ x ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ), ((k + 2 : ℕ) : ℝ) ^ (-(1 + δ)) ≤ x ^ (-(1 + δ)) := fun x hx => by
              have hx_pos : 0 < x := by linarith [hx.1]
              rw [Real.rpow_neg (by positivity), Real.rpow_neg hx_pos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_le_rpow hx_pos.le hx.2 (by linarith))
            have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + δ))) volume ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
              (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by rw [Set.uIcc_of_le hk12] at hx; dsimp only [id]; linarith [hx.1])).intervalIntegrable
            have hm := intervalIntegral.integral_mono_on hk12 intervalIntegrable_const hint hle
            rw [intervalIntegral.integral_const, smul_eq_mul, show ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at hm
            exact hm
          have hcont : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + δ))) volume (1 : ℝ) ((k + 2 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by rw [Set.uIcc_of_le (hk1.trans hk12)] at hx; dsimp only [id]; linarith [hx.1])).intervalIntegrable
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hcont.mono_set (by rw [Set.uIcc_of_le hk1, Set.uIcc_of_le (hk1.trans hk12)]; intro x hx; exact ⟨hx.1, hx.2.trans hk12⟩))
            (hcont.mono_set (by rw [Set.uIcc_of_le hk12, Set.uIcc_of_le (hk1.trans hk12)]; intro x hx; exact ⟨hk1.trans hx.1, hx.2⟩))
          rw [show k + 1 + 1 = k + 2 from rfl, ← hadd]; linarith
      have h2 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-(1 + δ)) ≤ 1 / δ := fun N => by
        refine (h1 N).trans ?_
        rw [integral_rpow (Or.inr ⟨by linarith, by rw [Set.mem_uIcc]; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith [show (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ N + 1)]⟩),
          Real.one_rpow, show -(1 + δ) + 1 = -δ by ring, div_neg, sub_div, neg_sub]
        linarith [show 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (-δ) / δ by positivity]
      exact le_of_tendsto ((summable_nat_add_iff 2).mpr hreal).hasSum.tendsto_sum_nat (Filter.Eventually.of_forall h2)
    have hsp : ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ)) = (0 : ℝ) ^ (-(1 + δ)) + (1 : ℝ) ^ (-(1 + δ)) + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-(1 + δ)) := by
      rw [hreal.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hreal).tsum_eq_zero_add]; push_cast; ring_nf
    rw [hsp, Real.zero_rpow (by linarith : -(1 + δ) ≠ 0), Real.one_rpow, zero_add]
    have h1le : 1 ≤ 9 / δ := by rw [le_div_iff₀ hδ_pos]; dsimp only [δ]; linarith
    have : 10 / δ = 9 / δ + 1 / δ := by ring
    linarith
  have hpt : ∀ n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((σ : ℂ) + (t : ℂ) * I) n‖ ≤
      (1 / δ) * ‖LSeries.term (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) n‖ := fun n => by
    by_cases hn : n = 0
    · simp [hn]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_re,
        I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      have hlog_le : ArithmeticFunction.vonMangoldt n ≤ (1 / δ) * (n : ℝ) ^ δ := by
        have h2 : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ)
          rw [Real.log_rpow hn_pos] at this; linarith
        exact ArithmeticFunction.vonMangoldt_le_log.trans (by rw [one_div_mul_eq_div, le_div_iff₀ hδ_pos]; linarith)
      have hsp : (n : ℝ) ^ σ = (n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [δ]; ring
      rw [hsp]
      calc ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ))
          ≤ ((1 / δ) * (n : ℝ) ^ δ) / ((n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ)) := div_le_div_of_nonneg_right hlog_le (by positivity)
        _ = (1 / δ) * (1 / (n : ℝ) ^ (1 + δ)) := by field_simp [(Real.rpow_pos_of_pos hn_pos δ).ne', (Real.rpow_pos_of_pos hn_pos (1 + δ)).ne']
  calc ‖LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((σ : ℂ) + (t : ℂ) * I) n‖ :=
        norm_tsum_le_tsum_norm hΛ_s.norm
    _ ≤ (1 / δ) * ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) n‖ := by
        rw [← tsum_mul_left]; exact Summable.tsum_le_tsum hpt hΛ_s.norm (hζ_s.norm.mul_left _)
    _ ≤ (1 / δ) * (10 / δ) := mul_le_mul_of_nonneg_left hζ_le (by positivity)
    _ = 40 / (σ - 1) ^ 2 := by dsimp only [δ]; field_simp [show σ - 1 ≠ 0 by linarith]; ring

/-- Borel–Carathéodory strip bound for `5 ≤ |t| ≤ T` and `1 - η / 4 ≤ σ < 1 + 3 * η / 4`. -/
private lemma norm_zeta_logderiv_bc_strip {c_Z T σ t : ℝ}
    (hcZ_pos : 0 < c_Z) (hcZ_le : c_Z ≤ 1 / 8) (hT : 16 ≤ T)
    (hlogT_ge2 : 2 ≤ Real.log (T + 17))
    (hnz_wide : ∀ σ' t' : ℝ,
      1 - (c_Z / (Real.log (T + 17)) ^ (3 / 4 : ℝ)) / 2 ≤ σ' → |t'| ≤ T + 1 →
      (σ' : ℂ) + (t' : ℂ) * I ≠ 1 → riemannZeta ((σ' : ℂ) + (t' : ℂ) * I) ≠ 0)
    (hσ_lo : 1 - (c_Z / (Real.log (T + 17)) ^ (3 / 4 : ℝ)) / 4 ≤ σ)
    (hσ_mid : σ < 1 + 3 * (c_Z / (Real.log (T + 17)) ^ (3 / 4 : ℝ)) / 4)
    (ht5 : 5 ≤ |t|) (htT : |t| ≤ T) :
    ‖-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (576 * (10000 + Real.log (8 / c_Z)) / c_Z) * (Real.log (T + 17)) ^ 2 := by
  set η : ℝ := c_Z / (Real.log (T + 17)) ^ (3 / 4 : ℝ)
  have hlogT_pos : 0 < Real.log (T + 17) := by linarith
  have hη_pos : 0 < η := div_pos hcZ_pos (Real.rpow_pos_of_pos hlogT_pos _)
  have hpow_ge1 : (1 : ℝ) ≤ (Real.log (T + 17)) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hη_le18 : η ≤ 1 / 8 := (div_le_self hcZ_pos.le hpow_ge1).trans hcZ_le
  set s₀ : ℂ := ((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I
  set B_fn : ℂ → ℂ := fun z => riemannZeta (s₀ + z)
  have hB_ne1 : ∀ z ∈ Metric.closedBall (0 : ℂ) (3 * η / 4), s₀ + z ≠ 1 := fun z hz h1 => by
    have hzn : ‖z‖ ≤ 3 * η / 4 := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
    have him : |t| ≤ ‖z‖ := by
      have : z.im = -t := by have := congrArg Complex.im h1; simp [s₀] at this; linarith
      simpa [this, abs_neg] using Complex.abs_im_le_norm z
    linarith
  have hB_an : AnalyticOnNhd ℂ B_fn (Metric.closedBall (0 : ℂ) (3 * η / 4)) := fun z hz =>
    (differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds (hB_ne1 z hz))).comp
      (analyticAt_const.add analyticAt_id)
  have hB_nz : ∀ z ∈ Metric.closedBall (0 : ℂ) (3 * η / 4), B_fn z ≠ 0 := fun z hz => by
    have hzn : ‖z‖ ≤ 3 * η / 4 := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
    have hre : 1 - η / 2 ≤ (s₀ + z).re := by
      have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hzn)).1
      simp only [s₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]; linarith
    have him : |(s₀ + z).im| ≤ T + 1 := by
      have h1 : (s₀ + z).im = t + z.im := by simp [s₀]
      have h2 : |z.im| ≤ 3 * η / 4 := (Complex.abs_im_le_norm z).trans hzn
      rw [h1]; exact (abs_add_le t z.im).trans (by linarith)
    have hnz := hnz_wide (s₀ + z).re (s₀ + z).im hre him (by rw [Complex.re_add_im]; exact hB_ne1 z hz)
    rwa [Complex.re_add_im] at hnz
  obtain ⟨J, hJ_an, hJ0, hJ_deriv, hJ_re⟩ :=
    LogOfAnalyticFunction (r := η / 2) (R := 3 * η / 4) (by linarith) (by linarith) hB_an hB_nz
  have h8c_ge1 : 1 ≤ Real.log (8 / c_Z) := by
    have h64 : (64 : ℝ) ≤ 8 / c_Z := (le_div_iff₀ hcZ_pos).mpr (by linarith)
    have he : Real.exp 1 ≤ 8 / c_Z := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  set M : ℝ := (10000 + Real.log (8 / c_Z)) * Real.log (T + 17)
  have hM_pos : 0 < M := mul_pos (by linarith) hlogT_pos
  have hs₀_low : η / 8 ≤ ‖B_fn 0‖ := by
    have h := norm_LFunction_ge_of_one_lt_re (q := 1) (1 : DirichletCharacter ℂ 1) (δ := η / 4) (t := t) (by linarith) (by linarith)
    rw [DirichletCharacter.LFunction_modOne_eq] at h
    simpa [B_fn, s₀] using (by linarith : η / 8 ≤ (η / 4) / 2).trans h
  have hJ_re_le : ∀ z ∈ Metric.ball (0 : ℂ) (3 * η / 4), (J z).re ≤ M := fun z hz => by
    rw [← hJ_re z hz]
    have hzn : ‖z‖ ≤ 3 * η / 4 := by
      have := (Metric.mem_ball.mp hz).le; rwa [Complex.dist_eq, sub_zero] at this
    have hre_lo : 3 / 4 ≤ (s₀ + z).re := by
      have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hzn)).1
      simp only [s₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]; linarith
    have hre_hi : (s₀ + z).re ≤ 2 := by
      have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hzn)).2
      simp only [s₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]; linarith
    have him_ge4 : 4 ≤ |(s₀ + z).im| := by
      have h1 : (s₀ + z).im = t + z.im := by simp [s₀]
      have h2 : |z.im| ≤ 3 * η / 4 := (Complex.abs_im_le_norm z).trans hzn
      have h3 := abs_sub_abs_le_abs_sub t (-z.im)
      rw [sub_neg_eq_add, abs_neg] at h3; rw [h1]; linarith
    have him_le : |(s₀ + z).im| + 2 ≤ T + 17 := by
      have h1 : (s₀ + z).im = t + z.im := by simp [s₀]
      have h2 : |z.im| ≤ 3 * η / 4 := (Complex.abs_im_le_norm z).trans hzn
      rw [h1]; linarith [abs_add_le t z.im]
    have hrich := richert_LFunction_bound (q := 1) (1 : DirichletCharacter ℂ 1) hre_lo hre_hi him_ge4
    rw [DirichletCharacter.LFunction_modOne_eq, Complex.re_add_im, Nat.cast_one, mul_one] at hrich
    have hB_pos : 0 < ‖B_fn z‖ := norm_pos_iff.mpr (hB_nz z (Metric.ball_subset_closedBall hz))
    have hlogB : Real.log ‖B_fn z‖ ≤ 9999 * Real.log (T + 17) := by
      have hpow1 : 10000 * (max (0 : ℝ) (1 - (s₀ + z).re)) ^ (3 / 2 : ℝ) ≤ 5000 := by
        have hm : max (0 : ℝ) (1 - (s₀ + z).re) ≤ 1 / 4 := max_le (by norm_num) (by linarith only [hre_lo])
        have h1 : (max (0 : ℝ) (1 - (s₀ + z).re)) ^ (3 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (le_max_left _ _) hm (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have h2 : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h2
        linarith only [h1, h2]
      have hT17_pos : 0 < T + 17 := by linarith only [hT]
      have hT17_ge1 : (1 : ℝ) ≤ T + 17 := by linarith only [hT]
      have him2_pos : 0 < |(s₀ + z).im| + 2 := by linarith only [abs_nonneg (s₀ + z).im]
      have him2_ge1 : (1 : ℝ) ≤ |(s₀ + z).im| + 2 := by linarith only [abs_nonneg (s₀ + z).im]
      have hpow_pos : 0 < (T + 17) ^ (5000 : ℝ) := Real.rpow_pos_of_pos hT17_pos 5000
      have hbd : ‖B_fn z‖ ≤ 100 * Real.exp 80 * (T + 17) ^ (5000 : ℝ) * Real.log (T + 17) := by
        have h1 : (|(s₀ + z).im| + 2) ^ (10000 * (max (0 : ℝ) (1 - (s₀ + z).re)) ^ (3 / 2 : ℝ)) ≤ (T + 17) ^ (5000 : ℝ) :=
          (Real.rpow_le_rpow him2_pos.le him_le (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_max_left _ _) _))).trans
            (Real.rpow_le_rpow_of_exponent_le hT17_ge1 hpow1)
        have h2 : Real.log (|(s₀ + z).im| + 2) ≤ Real.log (T + 17) := Real.log_le_log him2_pos him_le
        have h3 := mul_le_mul h1 h2 (Real.log_nonneg him2_ge1) hpow_pos.le
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) (Real.exp_pos 80).le)
        have hrich' : ‖B_fn z‖ ≤ (100 * Real.exp 80) *
            ((|(s₀ + z).im| + 2) ^ (10000 * (max (0 : ℝ) (1 - (s₀ + z).re)) ^ (3 / 2 : ℝ)) * Real.log (|(s₀ + z).im| + 2)) := by
          simpa only [B_fn, mul_assoc] using hrich
        have h4' : (100 * Real.exp 80) * ((T + 17) ^ (5000 : ℝ) * Real.log (T + 17)) =
            100 * Real.exp 80 * (T + 17) ^ (5000 : ℝ) * Real.log (T + 17) := by ring
        exact hrich'.trans (h4.trans_eq h4')
      have hlg := Real.log_le_log hB_pos hbd
      have h100e_ne : (100 : ℝ) * Real.exp 80 ≠ 0 := mul_ne_zero (by norm_num) (Real.exp_pos 80).ne'
      rw [Real.log_mul (mul_ne_zero h100e_ne hpow_pos.ne') hlogT_pos.ne',
        Real.log_mul h100e_ne hpow_pos.ne', Real.log_mul (by norm_num) (Real.exp_pos 80).ne',
        Real.log_exp, Real.log_rpow hT17_pos] at hlg
      have h100 : Real.log 100 ≤ 100 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hll : Real.log (Real.log (T + 17)) ≤ Real.log (T + 17) := (Real.log_le_sub_one_of_pos hlogT_pos).trans (by linarith only [hlogT_ge2])
      linarith only [hlg, h100, hll, hlogT_ge2]
    have hlog0 : -Real.log ‖B_fn 0‖ ≤ (1 + Real.log (8 / c_Z)) * Real.log (T + 17) := by
      have h := Real.log_le_log (div_pos hη_pos (by norm_num)) hs₀_low
      rw [show η / 8 = (8 / η)⁻¹ by field_simp [hη_pos.ne'], Real.log_inv] at h
      have h8η : Real.log (8 / η) = Real.log (8 / c_Z) + (3 / 4 : ℝ) * Real.log (Real.log (T + 17)) := by
        dsimp only [η]; rw [div_div_eq_mul_div, mul_div_right_comm,
          Real.log_mul (div_pos (by norm_num) hcZ_pos).ne' (Real.rpow_pos_of_pos hlogT_pos _).ne',
          Real.log_rpow hlogT_pos]
      have hll : Real.log (Real.log (T + 17)) ≤ Real.log (T + 17) := (Real.log_le_sub_one_of_pos hlogT_pos).trans (by linarith only [hlogT_ge2])
      have h8c_mul : Real.log (8 / c_Z) ≤ Real.log (8 / c_Z) * Real.log (T + 17) :=
        le_mul_of_one_le_right (by linarith only [h8c_ge1]) (by linarith only [hlogT_ge2])
      linarith only [h, h8η, hll, h8c_mul, hlogT_ge2]
    dsimp only [M]; linarith only [hlogB, hlog0]
  set z₀ : ℂ := ((σ - (1 + η / 4) : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ Metric.closedBall (0 : ℂ) (η / 2) := by
    rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hσ_lo, hσ_mid]
  have hbc := BorelCaratheodoryDeriv hM_pos (by linarith only [hη_pos] : 0 < η / 2) (by linarith only [hη_pos] : η / 2 < 3 * η / 4)
    hJ_an.analyticOn hJ0 hJ_re_le hz₀_mem
  have hrew : 16 * M * (3 * η / 4) ^ 2 / (3 * η / 4 - η / 2) ^ 3 = 576 * M / η := by field_simp [hη_pos.ne']; ring
  rw [hrew, hJ_deriv z₀ hz₀_mem] at hbc
  have hder_eq : deriv B_fn z₀ = deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) := by
    have hcomp : B_fn = riemannZeta ∘ fun w : ℂ => s₀ + w := rfl
    have hs0z : s₀ + z₀ = (σ : ℂ) + (t : ℂ) * I := by dsimp only [s₀, z₀]; push_cast; ring
    have hd1 : HasDerivAt riemannZeta (deriv riemannZeta (s₀ + z₀)) (s₀ + z₀) :=
      (differentiableAt_riemannZeta (hB_ne1 z₀ (Metric.closedBall_subset_closedBall (by linarith only [hη_pos]) hz₀_mem))).hasDerivAt
    have hd2 : HasDerivAt (fun w : ℂ => s₀ + w) 1 z₀ := by simpa using (hasDerivAt_id z₀).const_add s₀
    simpa [hcomp, hs0z] using (hd1.comp z₀ hd2).deriv
  have hB_eq : B_fn z₀ = riemannZeta ((σ : ℂ) + (t : ℂ) * I) := by
    dsimp only [B_fn, s₀, z₀]; congr 1; push_cast; ring
  rw [hder_eq, hB_eq] at hbc
  rw [neg_div, norm_neg]
  have h576 : 576 * M / η ≤ (576 * (10000 + Real.log (8 / c_Z)) / c_Z) * (Real.log (T + 17)) ^ 2 := by
    dsimp only [M, η]
    rw [div_div_eq_mul_div, show 576 * ((10000 + Real.log (8 / c_Z)) * Real.log (T + 17)) * (Real.log (T + 17)) ^ (3 / 4 : ℝ) / c_Z =
      (576 * (10000 + Real.log (8 / c_Z)) / c_Z) * ((Real.log (T + 17)) ^ (1 : ℝ) * (Real.log (T + 17)) ^ (3 / 4 : ℝ)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hlogT_pos]
    have h1 : (Real.log (T + 17)) ^ (1 + 3 / 4 : ℝ) ≤ (Real.log (T + 17)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogT_ge2]) (by norm_num)
    rw [Real.rpow_two] at h1
    exact mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg (by norm_num) (by linarith only [h8c_ge1])) hcZ_pos.le)
  exact hbc.trans h576

/-- **Unconditional VK `-ζ'/ζ` Bound (`zeta_logderiv_vk_bound`):**
There exist absolute constants `c_Z ∈ (0, 1 / 8]` and `C_ld > 0` such that for every `T ≥ 16`,
setting `η := c_Z / (Real.log (T + 17)) ^ (3 / 4 : ℝ)`:
1. For ALL `σ ∈ [1 - η / 4, 2]` and ALL `|t| ≤ T` with `(σ : ℂ) + (t : ℂ) * I ≠ 1`:
   `riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0`.
2. For ALL `|t| ≤ T`, `‖-deriv riemannZeta ((1 - η / 4 : ℝ) + t * I) / riemannZeta ((1 - η / 4 : ℝ) + t * I)‖ ≤ C_ld * (Real.log (T + 17)) ^ 2`.
3. For ALL `σ ∈ [1 - η / 4, 2]` and ALL `5 ≤ |t| ≤ T`:
   `‖-deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ C_ld * (Real.log (T + 17)) ^ 2`. -/
theorem zeta_logderiv_vk_bound :
    ∃ c_Z C_ld : ℝ, 0 < c_Z ∧ c_Z ≤ 1 / 8 ∧ 0 < C_ld ∧
      ∀ T : ℝ, 16 ≤ T →
        let η : ℝ := c_Z / (Real.log (T + 17)) ^ (3 / 4 : ℝ)
        (∀ σ t : ℝ, 1 - η / 4 ≤ σ → |t| ≤ T → (σ : ℂ) + (t : ℂ) * I ≠ 1 →
          riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0) ∧
        (∀ t : ℝ, |t| ≤ T →
          ‖-deriv riemannZeta (((1 - η / 4 : ℝ) : ℂ) + (t : ℂ) * I) /
            riemannZeta (((1 - η / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C_ld * (Real.log (T + 17)) ^ 2) ∧
        (∀ σ t : ℝ, 1 - η / 4 ≤ σ → σ ≤ 2 → 5 ≤ |t| → |t| ≤ T →
          ‖-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
            C_ld * (Real.log (T + 17)) ^ 2) := by
  obtain ⟨c_Z, hcZ_pos, hcZ_le, hzfr⟩ := zeta_vk_zfr_unified
  -- Compactness for `h'/h` on `[1 - c_Z / 4, 2] × [-5, 5]`
  let h : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
  have hh_diff : Differentiable ℂ h := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  let Box : Set ℂ := Set.Icc (1 - c_Z / 4) 2 ×ℂ Set.Icc (-5 : ℝ) 5
  have hBox_cpt : IsCompact Box := by
    have heq : Box = (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Set.Icc (1 - c_Z / 4) 2 ×ˢ Set.Icc (-5 : ℝ) 5) := by
      ext z; simp only [Box, Complex.mem_reProdIm, Set.mem_image, Set.mem_prod, Prod.exists]
      exact ⟨fun ⟨h1, h2⟩ => ⟨z.re, z.im, ⟨h1, h2⟩, Complex.re_add_im z⟩,
        fun ⟨x, y, ⟨h1, h2⟩, hz⟩ => by subst hz; simp [h1, h2]⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image
      ((Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hh_nz_box : ∀ s ∈ Box, h s ≠ 0 := fun s hs => by
    have hre : 1 - c_Z / 4 ≤ s.re := hs.1.1
    have him : |s.im| ≤ 5 := abs_le.mpr hs.2
    by_cases hs1 : s = 1
    · subst hs1
      simp only [h, DirichletCharacter.LFunctionTrivChar₁, Function.update_self, Nat.primeFactors_one, Finset.prod_empty]
      exact one_ne_zero
    · simp only [h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1, DirichletCharacter.LFunction_modOne_eq]
      have hlog_ge1 : (1 : ℝ) ≤ (Real.log (|s.im| + 16)) ^ (3 / 4 : ℝ) := by
        have he : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
        exact Real.one_le_rpow (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith [abs_nonneg s.im])) (by norm_num)
      have hlog_le4 : (Real.log (|s.im| + 16)) ^ (3 / 4 : ℝ) ≤ 4 := by
        have h21 : |s.im| + 16 ≤ Real.exp 4 := by
          have h2 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h4 := pow_le_pow_left₀ (by norm_num) h2 4
          rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith [him]
        have hlg : Real.log (|s.im| + 16) ≤ 4 := by simpa [Real.log_exp] using Real.log_le_log (by positivity) h21
        exact (Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg s.im])) hlg (by norm_num)).trans
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 4).le)
      have hσ_ge : 1 - c_Z / (Real.log (|s.im| + 16)) ^ (3 / 4 : ℝ) ≤ s.re := by
        have : c_Z / 4 ≤ c_Z / (Real.log (|s.im| + 16)) ^ (3 / 4 : ℝ) :=
          div_le_div_of_nonneg_left hcZ_pos.le (by positivity) hlog_le4
        linarith
      have hne : (s.re : ℂ) + (s.im : ℂ) * I ≠ 1 := by rwa [Complex.re_add_im]
      have hnz := hzfr hσ_ge hne
      rw [Complex.re_add_im] at hnz
      exact mul_ne_zero (sub_ne_zero.mpr hs1) hnz
  have hcont_hd : ContinuousOn (fun s : ℂ => -deriv h s / h s) Box := fun s hs =>
    (((hh_diff.analyticAt s).deriv.continuousAt.neg).div (hh_diff.continuous.continuousAt) (hh_nz_box s hs)).continuousWithinAt
  obtain ⟨C_box, hC_box⟩ := hBox_cpt.exists_bound_of_continuousOn hcont_hd
  set C_ld : ℝ := max (max C_box 0 + 4 / c_Z) (max (576 * (10000 + Real.log (8 / c_Z)) / c_Z) (100 / c_Z ^ 2))
  refine ⟨c_Z, C_ld, hcZ_pos, hcZ_le, lt_of_lt_of_le (by positivity : 0 < 100 / c_Z ^ 2) ((le_max_right _ _).trans (le_max_right _ _)), fun T hT => ?_⟩
  intro η
  have hlogT_ge2 : 2 ≤ Real.log (T + 17) := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h9 := mul_lt_mul'' h3 h3 (Real.exp_pos 1).le (Real.exp_pos 1).le
      linarith
    simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 2) (by linarith)).le
  have hlogT_pos : 0 < Real.log (T + 17) := by linarith
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hpow_ge1 : (1 : ℝ) ≤ (Real.log (T + 17)) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hη_le_cZ : η ≤ c_Z := div_le_self hcZ_pos.le hpow_ge1
  have hη_le18 : η ≤ 1 / 8 := hη_le_cZ.trans hcZ_le
  -- Zero-freeness on `σ ≥ 1 - η / 2` for `|t| ≤ T + 1` (needed for closedBall of radius `3 η / 4` around `1 + η / 4`!)
  have hnz_wide : ∀ σ t : ℝ, 1 - η / 2 ≤ σ → |t| ≤ T + 1 → (σ : ℂ) + (t : ℂ) * I ≠ 1 →
      riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun σ t hσ ht hne1 => by
    have hlog_le : Real.log (|t| + 16) ≤ Real.log (T + 17) := Real.log_le_log (by positivity) (by linarith)
    have hpow_le : (Real.log (|t| + 16)) ^ (3 / 4 : ℝ) ≤ (Real.log (T + 17)) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg t])) hlog_le (by norm_num)
    have hdiv : η ≤ c_Z / (Real.log (|t| + 16)) ^ (3 / 4 : ℝ) :=
      div_le_div_of_nonneg_left hcZ_pos.le
        (Real.rpow_pos_of_pos (Real.log_pos (by linarith [abs_nonneg t])) _) hpow_le
    exact hzfr (by linarith) hne1
  -- Part 3 (`5 ≤ |t| ≤ T`, `σ ∈ [1 - η/4, 2]`) via Borel–Carathéodory on `[1 - η/4, 1 + 3η/4]` and trivial bound on `[1 + 3η/4, 2]`
  have hbig_t : ∀ σ t : ℝ, 1 - η / 4 ≤ σ → σ ≤ 2 → 5 ≤ |t| → |t| ≤ T →
      ‖-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C_ld * (Real.log (T + 17)) ^ 2 := by
    intro σ t hσ_lo hσ_hi ht5 htT
    by_cases hσ_mid : 1 + 3 * η / 4 ≤ σ
    · have htriv := norm_zeta_logderiv_of_one_lt_re (t := t) (by linarith) hσ_hi
      have hsq : (3 * η / 4) ^ 2 ≤ (σ - 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h40 : 40 / (σ - 1) ^ 2 ≤ 100 / η ^ 2 := by
        calc 40 / (σ - 1) ^ 2 ≤ 40 / (3 * η / 4) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
          _ = (640 / 9 : ℝ) / η ^ 2 := by field_simp [hη_pos.ne']; ring
          _ ≤ 100 / η ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg η)
      have hη2 : 1 / η ^ 2 ≤ (1 / c_Z ^ 2) * (Real.log (T + 17)) ^ 2 := by
        dsimp only [η]; rw [div_pow, one_div_div, div_eq_mul_inv, mul_comm, ← div_eq_inv_mul,
          ← Real.rpow_natCast ((Real.log (T + 17)) ^ _) 2, ← Real.rpow_mul hlogT_pos.le,
          show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 3 / 2 by norm_num]
        have h1 : (Real.log (T + 17)) ^ (3 / 2 : ℝ) ≤ (Real.log (T + 17)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [Real.rpow_two] at h1
        rw [div_eq_mul_inv, one_div, mul_comm ((Real.log (T + 17)) ^ (3 / 2 : ℝ)) _]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      calc _ ≤ 100 / η ^ 2 := htriv.trans h40
        _ = 100 * (1 / η ^ 2) := by ring
        _ ≤ 100 * ((1 / c_Z ^ 2) * (Real.log (T + 17)) ^ 2) := mul_le_mul_of_nonneg_left hη2 (by norm_num)
        _ = (100 / c_Z ^ 2) * (Real.log (T + 17)) ^ 2 := by ring
        _ ≤ C_ld * (Real.log (T + 17)) ^ 2 :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)
    · push Not at hσ_mid
      exact (norm_zeta_logderiv_bc_strip hcZ_pos hcZ_le hT hlogT_ge2 hnz_wide hσ_lo hσ_mid ht5 htT).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))
  -- Assemble all 3 conclusions
  refine ⟨fun σ t hσ ht hne1 => hnz_wide σ t (by linarith) (by linarith) hne1, ?_, hbig_t⟩
  intro t ht
  by_cases ht5 : 5 ≤ |t|
  · exact hbig_t (1 - η / 4) t le_rfl (by linarith) ht5 ht
  · push Not at ht5
    set s : ℂ := ((1 - η / 4 : ℝ) : ℂ) + (t : ℂ) * I
    have hs_box : s ∈ Box := ⟨⟨by simp [s]; linarith, by simp [s]; linarith⟩, by simp [s]; exact abs_le.mp ht5.le⟩
    have hs_ne1 : s ≠ 1 := fun h1 => by have := congrArg Complex.re h1; simp [s] at this; linarith
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    have hζ_nz : riemannZeta s ≠ 0 := hnz_wide (1 - η / 4) t (by linarith) (by linarith) hs_ne1
    have hloc : h =ᶠ[𝓝 s] fun z : ℂ => (z - 1) * riemannZeta z := by
      filter_upwards [isOpen_ne.mem_nhds hs_ne1] with z hz
      simp only [h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz, DirichletCharacter.LFunction_modOne_eq]
    have hdh : deriv h s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
      rw [hloc.deriv_eq]
      have hd1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have hd2 : HasDerivAt riemannZeta (deriv riemannZeta s) s := (differentiableAt_riemannZeta hs_ne1).hasDerivAt
      simpa [Pi.mul_def, one_mul] using (hd1.mul hd2).deriv
    have hhs : h s = (s - 1) * riemannZeta s := hloc.self_of_nhds
    have hid : -deriv riemannZeta s / riemannZeta s = 1 / (s - 1) + (-deriv h s / h s) := by
      rw [hdh, hhs]; field_simp [hsm1, hζ_nz]; ring
    have hre_dist : η / 4 ≤ ‖s - 1‖ := by
      have hre : (s - 1).re = -(η / 4) := by simp [s]
      simpa [hre, abs_neg, abs_of_pos (show 0 < η / 4 by linarith)] using Complex.abs_re_le_norm (s - 1)
    have h1s : ‖(1 : ℂ) / (s - 1)‖ ≤ 4 / η := by
      rw [norm_div, norm_one]; calc 1 / ‖s - 1‖ ≤ 1 / (η / 4) := div_le_div_of_nonneg_left zero_le_one (by positivity) hre_dist
        _ = 4 / η := by field_simp [hη_pos.ne']
    have h4η : 4 / η ≤ (4 / c_Z) * (Real.log (T + 17)) ^ 2 := by
      dsimp only [η]; rw [div_div_eq_mul_div, show 4 * (Real.log (T + 17)) ^ (3 / 4 : ℝ) / c_Z = (4 / c_Z) * (Real.log (T + 17)) ^ (3 / 4 : ℝ) by ring]
      have h1 : (Real.log (T + 17)) ^ (3 / 4 : ℝ) ≤ (Real.log (T + 17)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_two] at h1; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hbox_bd : ‖-deriv h s / h s‖ ≤ max C_box 0 * (Real.log (T + 17)) ^ 2 := by
      have h1 : ‖-deriv h s / h s‖ ≤ max C_box 0 := (hC_box s hs_box).trans (le_max_left _ _)
      have hsq1 : (1 : ℝ) ≤ (Real.log (T + 17)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ Real.log (T + 17)) 2
        simpa using this
      exact h1.trans (le_mul_of_one_le_right (le_max_right _ _) hsq1)
    rw [hid]
    calc ‖(1 : ℂ) / (s - 1) + (-deriv h s / h s)‖
        ≤ ‖(1 : ℂ) / (s - 1)‖ + ‖-deriv h s / h s‖ := norm_add_le _ _
      _ ≤ (max C_box 0 + 4 / c_Z) * (Real.log (T + 17)) ^ 2 := by linarith
      _ ≤ C_ld * (Real.log (T + 17)) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- Concrete non-vacuity witness for `ZetaVKLogDeriv`. -/
example :
    ∃ c_Z C_ld : ℝ, 0 < c_Z ∧ c_Z ≤ 1 / 8 ∧ 0 < C_ld ∧
      riemannZeta ((1 : ℂ) + (10 : ℂ) * I) ≠ 0 := by
  obtain ⟨c_Z, C_ld, hcZ, hcZ_le, hC, hmain⟩ := zeta_logderiv_vk_bound
  exact ⟨c_Z, C_ld, hcZ, hcZ_le, hC, (hmain 16 le_rfl).1 1 10
    (by linarith [div_pos hcZ (Real.rpow_pos_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 16 + 17)) (3 / 4 : ℝ))])
    (by norm_num) (fun h => by have := congrArg Complex.im h; simp at this)⟩

end BallotBessel.ShortExpSum
