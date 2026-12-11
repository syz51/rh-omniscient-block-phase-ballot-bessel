/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HardGapBarrier1.ShellLowerBound.T3D_MR_HalaszMuChi
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart3a
import BallotBessel.ShortExpSum.SiftedLSeries
import BallotBessel.ShortExpSum.SiftedVonMangoldtL2
import BallotBessel.ShortExpSum.UncondHalaszL2

/-!
# Unconditional Uniform Sifted Halász Decay (`UncondHalasz`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
uniform unconditional Halász decay for `siftedChi E χ` on ANY sub-dyadic interval `Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊`:
1. `rieszSum_sifted_mu_chi_log_bound_uncond`: Riesz-smoothed `O(X * (log X)^{1 - 1/128})` bound.
2. `halasz_sifted_mu_chi_log_prefix_uncond`: prefix log-weighted `O(X * (log X)^{1 - 1/256})` bound.
3. `halasz_sifted_mu_chi_Ioc_uncond`: uniform `O(X * (log X)^{-1/256})` bound for all `X ≤ Y₁ ≤ Y₂ ≤ 2 * X`,
   all `1 ≤ q ≤ (log X)^{1/125}`, all `χ mod q`, all `|u| ≤ X^2 / 2`, and all `E ⊆ (Icc 1 ⌊X⌋₊).filter Nat.Prime`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter
open OpenAI.PrimeGaps
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

private lemma integral_inv_one_add_sq_tail' {X : ℝ} (hX : 0 < X) :
    ∫ t in (Set.Icc (-X) X)ᶜ, (1 : ℝ) / (1 + t ^ 2) ≤ 2 / X := by
  have hcompl : (Set.Icc (-X) X)ᶜ = Set.Iio (-X) ∪ Set.Ioi X := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h; by_cases h1 : -X ≤ t
      · exact Or.inr (lt_of_not_ge fun h2 => h ⟨h1, h2⟩)
      · exact Or.inl (lt_of_not_ge h1)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iio (-X)) (Set.Ioi X) :=
    Set.disjoint_left.mpr fun t h1 h2 => by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hint_all : Integrable (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) := by
    simpa [one_div] using integrable_inv_one_add_sq
  have hpos_int : ∫ t in Set.Ioi X, (1 : ℝ) / (1 + t ^ 2) ≤ 1 / X := by
    have hpow : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ))) (Set.Ioi X) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hX
    have hmono : ∫ t in Set.Ioi X, (1 : ℝ) / (1 + t ^ 2) ≤ ∫ t in Set.Ioi X, t ^ (-(2 : ℝ)) := by
      refine setIntegral_mono_on hint_all.integrableOn hpow measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := lt_trans hX ht
      rw [Real.rpow_neg ht_pos.le, Real.rpow_two, ← one_div]
      exact one_div_le_one_div_of_le (sq_pos_of_pos ht_pos) (by linarith)
    have hval := integral_Ioi_rpow_of_lt (a := -(2 : ℝ)) (c := X) (by norm_num) hX
    have hval' : ∫ t in Set.Ioi X, t ^ (-(2 : ℝ)) = 1 / X := by
      rw [hval, show (-(2 : ℝ) + 1) = -1 by norm_num, Real.rpow_neg_one]; ring
    linarith
  have hneg_int : ∫ t in Set.Iio (-X), (1 : ℝ) / (1 + t ^ 2) = ∫ t in Set.Ioi X, (1 : ℝ) / (1 + t ^ 2) := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio]
    have h1 := integral_comp_neg_Iic (-X) (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2))
    simp only [neg_sq, neg_neg] at h1; exact h1
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn, hneg_int]
  exact (add_le_add hpos_int hpos_int).trans_eq (by ring)

private lemma trivial_sifted_L_bounds (E : Finset ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (τ : ℝ) :
    ‖LSeries (siftedChi E χ) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 10 / (σ - 1) ∧
    ‖LSeries (fun n => (siftedVonMangoldt E n : ℂ) * χ n) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 40 / (σ - 1) ^ 2 := by
  have hζ_any : ∀ s : ℝ, 1 < s → s ≤ 2 → ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s : ℂ) n‖ ≤ 10 / (s - 1) := by
    intro s hs1 hs2
    have hs_pos : 0 < s - 1 := by linarith
    have hsum1 : ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s : ℂ) n‖ = ∑' n : ℕ, (n : ℝ) ^ (-s) := by
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn, Real.zero_rpow (by linarith : -s ≠ 0)]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_one,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
        rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
    rw [hsum1]
    have hreal : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
      simpa [Real.rpow_neg] using Real.summable_nat_rpow_inv.mpr hs1
    have htail : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-s) ≤ 1 / (s - 1) := by
      have h1 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-s) ≤
          ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-s) := by
        intro N; induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have hk1_le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
          have hk12_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
          have hk1_le2 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := hk1_le.trans hk12_le
          have hstep : ((k + 2 : ℕ) : ℝ) ^ (-s) ≤ ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-s) := by
            have hle : ∀ x ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ), ((k + 2 : ℕ) : ℝ) ^ (-s) ≤ x ^ (-s) := fun x hx => by
              have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) hx.1
              rw [Real.rpow_neg (by positivity), Real.rpow_neg hx_pos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos s) (Real.rpow_le_rpow hx_pos.le hx.2 (by linarith))
            have hint : IntervalIntegrable (fun x : ℝ => x ^ (-s)) volume ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
              (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by
                rw [Set.uIcc_of_le hk12_le] at hx; dsimp only [id]; linarith [hx.1])).intervalIntegrable
            have hm := intervalIntegral.integral_mono_on hk12_le intervalIntegrable_const hint hle
            rw [intervalIntegral.integral_const, smul_eq_mul] at hm
            have hlen : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
            rw [hlen, one_mul] at hm; exact hm
          have hcont_all : IntervalIntegrable (fun x : ℝ => x ^ (-s)) volume (1 : ℝ) ((k + 2 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by
              rw [Set.uIcc_of_le hk1_le2] at hx; dsimp only [id]; linarith [hx.1])).intervalIntegrable
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hcont_all.mono_set (by rw [Set.uIcc_of_le hk1_le, Set.uIcc_of_le hk1_le2]; intro x hx; exact ⟨hx.1, hx.2.trans hk12_le⟩))
            (hcont_all.mono_set (by rw [Set.uIcc_of_le hk12_le, Set.uIcc_of_le hk1_le2]; intro x hx; exact ⟨hk1_le.trans hx.1, hx.2⟩))
          linarith
      have h2 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-s) ≤ 1 / (s - 1) := fun N => by
        refine (h1 N).trans ?_
        rw [integral_rpow (Or.inr ⟨by linarith, by rw [Set.mem_uIcc]; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith [show (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ N + 1)]⟩)]
        rw [Real.one_rpow, show -s + 1 = -(s - 1) by ring, div_neg, sub_div, neg_sub]
        have hnn : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (-(s - 1)) / (s - 1) := by positivity
        linarith
      exact le_of_tendsto ((summable_nat_add_iff 2).mpr hreal).hasSum.tendsto_sum_nat (Filter.Eventually.of_forall h2)
    have hsplit : ∑' n : ℕ, (n : ℝ) ^ (-s) =
        (0 : ℝ) ^ (-s) + (1 : ℝ) ^ (-s) + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-s) := by
      rw [hreal.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hreal).tsum_eq_zero_add]; push_cast; ring_nf
    rw [hsplit, Real.zero_rpow (by linarith : -s ≠ 0), Real.one_rpow, zero_add]
    have h1le : 1 ≤ 9 / (s - 1) := by rw [le_div_iff₀ hs_pos]; linarith
    have : 10 / (s - 1) = 9 / (s - 1) + 1 / (s - 1) := by ring
    linarith
  constructor
  · have hsum_s : LSeriesSummable (siftedChi E χ) ((σ : ℂ) + (τ : ℂ) * I) :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_siftedChi_le_one E χ n) (by simp [hσ1])
    refine (norm_tsum_le_tsum_norm hsum_s.norm).trans ((Summable.tsum_le_tsum (fun n => ?_) hsum_s.norm
      (LSeriesSummable_one_iff.mpr (by simpa using hσ1)).norm).trans (hζ_any σ hσ1 hσ2))
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_one,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      exact div_le_div_of_nonneg_right (norm_siftedChi_le_one E χ n) (by positivity)
  · set δ : ℝ := (σ - 1) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hΛ_sum : LSeriesSummable (fun n => (siftedVonMangoldt E n : ℂ) * χ n) ((σ : ℂ) + (τ : ℂ) * I) := by
      have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ1)
      refine hΛ.norm.of_norm_bounded fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (siftedVonMangoldt_nonneg E n),
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        exact div_le_div_of_nonneg_right
          ((mul_le_of_le_one_right (siftedVonMangoldt_nonneg E n) (norm_dirichletChar_le_one χ n)).trans (siftedVonMangoldt_le E n))
          (by positivity)
    have hζ1δ_s : LSeriesSummable (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) :=
      LSeriesSummable_one_iff.mpr (by simp [hδ_pos])
    have hpt_le : ∀ n : ℕ, ‖LSeries.term (fun k => (siftedVonMangoldt E k : ℂ) * χ k) ((σ : ℂ) + (τ : ℂ) * I) n‖ ≤
        (1 / δ) * ‖LSeries.term (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) n‖ := fun n => by
      by_cases hn : n = 0
      · simp [hn]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_mul, norm_one,
          Complex.norm_real, Real.norm_of_nonneg (siftedVonMangoldt_nonneg E n),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hlog_le : ArithmeticFunction.vonMangoldt n ≤ (1 / δ) * (n : ℝ) ^ δ := by
          have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
          have h2 : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
            have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ)
            rw [Real.log_rpow hn_pos] at this; linarith
          exact h1.trans (by rw [one_div_mul_eq_div, le_div_iff₀ hδ_pos]; linarith)
        have hsplit : (n : ℝ) ^ σ = (n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [δ]; ring
        have hnum : siftedVonMangoldt E n * ‖χ n‖ ≤ (1 / δ) * (n : ℝ) ^ δ :=
          ((mul_le_of_le_one_right (siftedVonMangoldt_nonneg E n) (norm_dirichletChar_le_one χ n)).trans
            (siftedVonMangoldt_le E n)).trans hlog_le
        calc siftedVonMangoldt E n * ‖χ n‖ / (n : ℝ) ^ σ
            ≤ ((1 / δ) * (n : ℝ) ^ δ) / ((n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ)) := by
              rw [hsplit]; exact div_le_div_of_nonneg_right hnum (by positivity)
          _ = (1 / δ) * (1 / (n : ℝ) ^ (1 + δ)) := by
              field_simp [(Real.rpow_pos_of_pos hn_pos δ).ne', (Real.rpow_pos_of_pos hn_pos (1 + δ)).ne']
    calc ‖LSeries (fun n => (siftedVonMangoldt E n : ℂ) * χ n) ((σ : ℂ) + (τ : ℂ) * I)‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (siftedVonMangoldt E k : ℂ) * χ k) ((σ : ℂ) + (τ : ℂ) * I) n‖ :=
          norm_tsum_le_tsum_norm hΛ_sum.norm
      _ ≤ ∑' n : ℕ, (1 / δ) * ‖LSeries.term (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) n‖ :=
          Summable.tsum_le_tsum hpt_le hΛ_sum.norm (hζ1δ_s.norm.mul_left (1 / δ))
      _ = (1 / δ) * ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) n‖ := tsum_mul_left
      _ ≤ (1 / δ) * (10 / ((1 + δ) - 1)) := mul_le_mul_of_nonneg_left (hζ_any (1 + δ) (by linarith) (by dsimp only [δ]; linarith)) (by positivity)
      _ = 40 / (σ - 1) ^ 2 := by dsimp only [δ]; field_simp [show σ - 1 ≠ 0 by linarith]; ring

/-- **Unconditional Riesz-smoothed sifted Halász bound (`rieszSum_sifted_mu_chi_log_bound_uncond`):** -/
theorem rieszSum_sifted_mu_chi_log_bound_uncond :
    ∃ C_R X₀ : ℝ, 0 < C_R ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ q) (u : ℝ), |u| ≤ X ^ 2 / 2 →
            ∀ (E : Finset ℕ), E ⊆ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime →
              ∀ Y : ℝ, X ≤ Y → Y ≤ 3 * X →
                ‖rieszSum (fun n : ℕ => siftedChi E χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)) Y‖ ≤
                  C_R * X * (Real.log X) ^ (1 - 1 / 128 : ℝ) := by
  obtain ⟨C_F, X₀, hC_F, hX₀, hinvL⟩ := weighted_sifted_invL_l2_bound_uncond
  obtain ⟨C_ΛW, hC_ΛW, hΛW⟩ := weighted_sifted_vonMangoldt_l2_bound
  set C_R : ℝ := 3 * Real.exp 3 * (Real.sqrt (C_F * C_ΛW) + 25000)
  refine ⟨C_R, X₀, by positivity, hX₀, fun X hX q _ hq_le χ u hu E hE_sub Y hXY hY3X => ?_⟩
  have hX16 : 16 ≤ X := hX₀.trans hX
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  have hE_pr : ∀ p ∈ E, p.Prime := fun p hp => (Finset.mem_filter.mp (hE_sub hp)).2
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX16)
  have hlogX_pos : 0 < Real.log X := by linarith
  set σ : ℝ := 1 + 1 / Real.log X
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX_pos]
  have hσ2 : σ ≤ 2 := by dsimp only [σ]; have : 1 / Real.log X ≤ 1 := (div_le_one hlogX_pos).mpr (by linarith); linarith
  have hσ_sub : σ - 1 = 1 / Real.log X := by dsimp only [σ]; ring
  let b : ℕ → ℂ := fun n => siftedChi E χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)
  have ⟨hb_sum, _⟩ := LSeries_siftedChi_log_eq hE_pr χ u (s := (σ : ℂ)) (by simpa using hσ1)
  have hm := rieszSum_mellinInv (σ := σ) (x := Y) hσ1.le hY_pos b hb_sum
  rw [← hm, mellinInv_inv_eq hY_pos]
  let F₁ : ℝ → ℝ := fun t => ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖
  let F₂ : ℝ → ℝ := fun t => ‖LSeries (fun n => (siftedVonMangoldt E n : ℂ) * χ n) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖
  let g : ℝ → ℂ := fun t => (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) *
    (LSeries b ((σ : ℂ) + (t : ℂ) * I) / (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)))
  have hYσ_le : Y ^ σ ≤ 3 * Real.exp 3 * X := by
    have hY3 : Y ^ (1 / Real.log X) ≤ Real.exp 3 := by
      have hlogY : Real.log Y ≤ 3 * Real.log X := by
        have h1 : Real.log Y ≤ Real.log (3 * X) := Real.log_le_log hY_pos hY3X
        rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
        have h3 : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
        linarith
      rw [Real.rpow_def_of_pos hY_pos]; apply Real.exp_le_exp.mpr
      calc Real.log Y * (1 / Real.log X) ≤ (3 * Real.log X) * (1 / Real.log X) := mul_le_mul_of_nonneg_right hlogY (by positivity)
        _ = 3 := by field_simp [hlogX_pos.ne']
    rw [show Y ^ σ = Y * Y ^ (1 / Real.log X) by dsimp only [σ]; rw [Real.rpow_add hY_pos, Real.rpow_one]]
    calc Y * Y ^ (1 / Real.log X) ≤ (3 * X) * Real.exp 3 := mul_le_mul hY3X hY3 (by positivity) (by positivity)
      _ = 3 * Real.exp 3 * X := by ring
  have hg_pt : ∀ t : ℝ, ‖g t‖ ≤ (3 * Real.exp 3 * X) * (F₁ t * F₂ t / (1 + t ^ 2)) := fun t => by
    dsimp only [g, F₁, F₂]
    have ⟨_, hLeq⟩ := LSeries_siftedChi_log_eq hE_pr χ u (s := (σ : ℂ) + (t : ℂ) * I) (by simp [hσ1])
    rw [hLeq, norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]
    have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have hsh : (σ : ℂ) + (t : ℂ) * I + (u : ℂ) * I = (σ : ℂ) + ((u + t : ℝ) : ℂ) * I := by push_cast; ring
    have hden : 1 + t ^ 2 ≤ ‖((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)‖ := by
      have := norm_s_mul_s_add_one_ge (σ := σ) (y := t) (by linarith); nlinarith [hσ1]
    rw [hre, hsh]
    exact mul_le_mul hYσ_le (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) (by positivity) (by positivity)
  have htriv : ∀ t : ℝ, F₁ t * F₂ t ≤ 400 * (Real.log X) ^ 3 := fun t => by
    have ⟨h1, h2⟩ := trivial_sifted_L_bounds E χ hσ1 hσ2 (u + t)
    have h1' : F₁ t ≤ 10 * Real.log X := by dsimp only [F₁]; rw [hσ_sub] at h1; exact h1.trans_eq (by field_simp [hlogX_pos.ne'])
    have h2' : F₂ t ≤ 40 * (Real.log X) ^ 2 := by dsimp only [F₂]; rw [hσ_sub] at h2; exact h2.trans_eq (by field_simp [hlogX_pos.ne'])
    calc F₁ t * F₂ t ≤ (10 * Real.log X) * (40 * (Real.log X) ^ 2) := mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
      _ = 400 * (Real.log X) ^ 3 := by ring
  have hint_inv : Integrable (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) := by simpa [one_div] using integrable_inv_one_add_sq
  have hint_all_dom : Integrable (fun t : ℝ => (3 * Real.exp 3 * X) * (400 * (Real.log X) ^ 3) * ((1 : ℝ) / (1 + t ^ 2))) :=
    hint_inv.const_mul _
  have hg_cont : Continuous g := by
    have hLb : Continuous (fun t : ℝ => LSeries b ((σ : ℂ) + (t : ℂ) * I)) := by
      refine continuous_tsum (fun n => ?_) hb_sum.norm (fun n t => ?_)
      · by_cases hn : n = 0
        · simp [hn]; exact continuous_const
        · simp only [LSeries.term_of_ne_zero hn]
          exact continuous_const.div
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
              (Or.inl (Nat.cast_ne_zero.mpr hn)))
            (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))
      · by_cases hn : n = 0
        · simp [hn]
        · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
          have : ((σ : ℂ) + (t : ℂ) * I).re = (σ : ℂ).re := by simp
          rw [this]
    have hden_ne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1) ≠ 0 := fun t =>
      mul_ne_zero (fun h => by have := congrArg Complex.re h; simp at this; linarith)
        (fun h => by have := congrArg Complex.re h; simp at this; linarith)
    exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hY_pos.ne'))).mul
      (hLb.div ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)) hden_ne)
  have hg_int : Integrable g :=
    hint_all_dom.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t =>
      (hg_pt t).trans (by
        have := htriv t
        calc (3 * Real.exp 3 * X) * (F₁ t * F₂ t / (1 + t ^ 2))
            ≤ (3 * Real.exp 3 * X) * (400 * (Real.log X) ^ 3 / (1 + t ^ 2)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by positivity)) (by positivity)
          _ = (3 * Real.exp 3 * X) * (400 * (Real.log X) ^ 3) * ((1 : ℝ) / (1 + t ^ 2)) := by ring))
  have hsplit_int : ∫ t : ℝ, ‖g t‖ = (∫ t in Set.Icc (-X) X, ‖g t‖) + ∫ t in (Set.Icc (-X) X)ᶜ, ‖g t‖ :=
    (MeasureTheory.integral_add_compl measurableSet_Icc hg_int.norm).symm
  have hmain_part : ∫ t in Set.Icc (-X) X, ‖g t‖ ≤
      (3 * Real.exp 3 * X) * Real.sqrt (C_F * C_ΛW) * (Real.log X) ^ (1 - 1 / 128 : ℝ) := by
    let f1 : ℝ → ℝ := fun t => F₁ t / Real.sqrt (1 + t ^ 2)
    let f2 : ℝ → ℝ := fun t => F₂ t / Real.sqrt (1 + t ^ 2)
    have hprod_eq : ∀ t : ℝ, F₁ t * F₂ t / (1 + t ^ 2) = f1 t * f2 t := fun t => by
      dsimp only [f1, f2]; rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
    have hf1_sq : ∀ t : ℝ, f1 t ^ 2 = F₁ t ^ 2 / (1 + t ^ 2) := fun t => by
      dsimp only [f1]; rw [div_pow, Real.sq_sqrt (by positivity)]
    have hf2_sq : ∀ t : ℝ, f2 t ^ 2 = F₂ t ^ 2 / (1 + t ^ 2) := fun t => by
      dsimp only [f2]; rw [div_pow, Real.sq_sqrt (by positivity)]
    have hF1_cont : Continuous F₁ := by
      have hs1 : LSeriesSummable (siftedChi E χ) (σ : ℂ) :=
        LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_siftedChi_le_one E χ n) (by simpa using hσ1)
      have hL : Continuous (fun t : ℝ => LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)) := by
        refine continuous_tsum (fun n => ?_) hs1.norm (fun n t => ?_)
        · by_cases hn : n = 0
          · simp [hn]; exact continuous_const
          · simp only [LSeries.term_of_ne_zero hn]
            exact continuous_const.div
              ((continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)).const_cpow
                (Or.inl (Nat.cast_ne_zero.mpr hn)))
              (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))
        · by_cases hn : n = 0
          · simp [hn]
          · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
            have : ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I).re = (σ : ℂ).re := by simp
            rw [this]
      exact hL.norm
    have hF2_cont : Continuous F₂ := by
      have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ1)
      have ha_s : LSeriesSummable (fun n => (siftedVonMangoldt E n : ℂ) * χ n) (σ : ℂ) :=
        hΛ.norm.of_norm_bounded fun n => by
          by_cases hn : n = 0
          · simp [hn]
          · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (siftedVonMangoldt_nonneg E n),
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact div_le_div_of_nonneg_right
              ((mul_le_of_le_one_right (siftedVonMangoldt_nonneg E n) (norm_dirichletChar_le_one χ n)).trans (siftedVonMangoldt_le E n))
              (norm_nonneg _)
      have hL : Continuous (fun t : ℝ => LSeries (fun n => (siftedVonMangoldt E n : ℂ) * χ n) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)) := by
        refine continuous_tsum (fun n => ?_) ha_s.norm (fun n t => ?_)
        · by_cases hn : n = 0
          · simp [hn]; exact continuous_const
          · simp only [LSeries.term_of_ne_zero hn]
            exact continuous_const.div
              ((continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)).const_cpow
                (Or.inl (Nat.cast_ne_zero.mpr hn)))
              (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))
        · by_cases hn : n = 0
          · simp [hn]
          · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
            have : ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I).re = (σ : ℂ).re := by simp
            rw [this]
      exact hL.norm
    have hden_cont : Continuous (fun t : ℝ => Real.sqrt (1 + t ^ 2)) := (continuous_const.add (continuous_pow 2)).sqrt
    have hf1_cont : Continuous f1 := hF1_cont.div hden_cont (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    have hf2_cont : Continuous f2 := hF2_cont.div hden_cont (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    have hcs : ∫ t in Set.Icc (-X) X, f1 t * f2 t ≤
        Real.sqrt (∫ t in Set.Icc (-X) X, f1 t ^ 2) * Real.sqrt (∫ t in Set.Icc (-X) X, f2 t ^ 2) := by
      set A := ∫ t in Set.Icc (-X) X, f1 t ^ 2
      set B := ∫ t in Set.Icc (-X) X, f2 t ^ 2
      have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Icc fun t _ => sq_nonneg _
      have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Icc fun t _ => sq_nonneg _
      have hint1 : IntegrableOn (fun t => f1 t ^ 2) (Set.Icc (-X) X) := (hf1_cont.pow 2).integrableOn_Icc
      have hint2 : IntegrableOn (fun t => f2 t ^ 2) (Set.Icc (-X) X) := (hf2_cont.pow 2).integrableOn_Icc
      have hint12 : IntegrableOn (fun t => f1 t * f2 t) (Set.Icc (-X) X) := (hf1_cont.mul hf2_cont).integrableOn_Icc
      have hamgm : ∀ c : ℝ, 0 < c → ∫ t in Set.Icc (-X) X, f1 t * f2 t ≤ (c / 2) * A + (1 / (2 * c)) * B := fun c hc => by
        have hpt : ∀ t ∈ Set.Icc (-X) X, f1 t * f2 t ≤ (c / 2) * f1 t ^ 2 + (1 / (2 * c)) * f2 t ^ 2 := fun t _ => by
          have hsq : 0 ≤ (Real.sqrt c * f1 t - f2 t / Real.sqrt c) ^ 2 := sq_nonneg _
          have h1 : (Real.sqrt c * f1 t - f2 t / Real.sqrt c) ^ 2 =
              c * f1 t ^ 2 - 2 * (f1 t * f2 t) + f2 t ^ 2 / c := by
            have hsne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
            have hsqc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
            field_simp [hsne, hc.ne']; rw [hsqc]; ring
          linarith [show (c / 2) * f1 t ^ 2 + (1 / (2 * c)) * f2 t ^ 2 = (c * f1 t ^ 2 + f2 t ^ 2 / c) / 2 by ring]
        calc ∫ t in Set.Icc (-X) X, f1 t * f2 t
            ≤ ∫ t in Set.Icc (-X) X, ((c / 2) * f1 t ^ 2 + (1 / (2 * c)) * f2 t ^ 2) :=
              setIntegral_mono_on hint12 (((hf1_cont.pow 2).const_mul (c / 2)).add ((hf2_cont.pow 2).const_mul (1 / (2 * c)))).integrableOn_Icc measurableSet_Icc hpt
          _ = (c / 2) * A + (1 / (2 * c)) * B := by
              rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul]
      by_cases hA0 : A = 0
      · have hle : ∀ ε : ℝ, 0 < ε → ∫ t in Set.Icc (-X) X, f1 t * f2 t ≤ ε := fun ε hε => by
          by_cases hB0 : B = 0
          · have h1 := hamgm 1 one_pos; rw [hA0, hB0] at h1; linarith
          · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
            have h1 := hamgm (B / (2 * ε)) (by positivity)
            rw [hA0, mul_zero, zero_add] at h1
            have heq : 1 / (2 * (B / (2 * ε))) * B = ε := by field_simp [hB_pos.ne', hε.ne']
            linarith
        have hle0 : ∫ t in Set.Icc (-X) X, f1 t * f2 t ≤ 0 := le_of_forall_pos_le_add fun ε hε => by linarith [hle ε hε]
        rw [hA0, Real.sqrt_zero, zero_mul]; exact hle0
      · by_cases hB0 : B = 0
        · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have hle : ∀ ε : ℝ, 0 < ε → ∫ t in Set.Icc (-X) X, f1 t * f2 t ≤ ε := fun ε hε => by
            have h1 := hamgm (2 * ε / A) (by positivity)
            rw [hB0, mul_zero, add_zero] at h1
            have heq : (2 * ε / A) / 2 * A = ε := by field_simp [hA_pos.ne']
            linarith
          have hle0 : ∫ t in Set.Icc (-X) X, f1 t * f2 t ≤ 0 := le_of_forall_pos_le_add fun ε hε => by linarith [hle ε hε]
          rw [hB0, Real.sqrt_zero, mul_zero]; exact hle0
        · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
          have h1 := hamgm (Real.sqrt B / Real.sqrt A) (div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos))
          have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
          have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          have heq : (Real.sqrt B / Real.sqrt A) / 2 * A + 1 / (2 * (Real.sqrt B / Real.sqrt A)) * B =
              Real.sqrt A * Real.sqrt B := by
            field_simp [hsA, hsB]; rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]; ring
          linarith
    simp_rw [hf1_sq, hf2_sq] at hcs
    have hbd1 : ∫ t in Set.Icc (-X) X, F₁ t ^ 2 / (1 + t ^ 2) ≤ C_F * (Real.log X) ^ (1 - 1 / 64 : ℝ) :=
      hinvL X hX q hq_le χ u hu E hE_sub
    have hbd2 : ∫ t in Set.Icc (-X) X, F₂ t ^ 2 / (1 + t ^ 2) ≤ C_ΛW * Real.log X := by
      have h := hΛW E q χ σ hσ1 hσ2 u X (by linarith)
      rw [hσ_sub] at h; exact h.trans_eq (by field_simp [hlogX_pos.ne'])
    have hsqrt_prod : Real.sqrt (C_F * (Real.log X) ^ (1 - 1 / 64 : ℝ)) * Real.sqrt (C_ΛW * Real.log X) =
        Real.sqrt (C_F * C_ΛW) * (Real.log X) ^ (1 - 1 / 128 : ℝ) := by
      rw [← Real.sqrt_mul (by positivity),
        show C_F * (Real.log X) ^ (1 - 1 / 64 : ℝ) * (C_ΛW * Real.log X) =
          (C_F * C_ΛW) * ((Real.log X) ^ (1 - 1 / 64 : ℝ) * (Real.log X) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hlogX_pos, Real.sqrt_mul (by positivity)]
      congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlogX_pos.le]; congr 1; norm_num
    calc ∫ t in Set.Icc (-X) X, ‖g t‖
        ≤ ∫ t in Set.Icc (-X) X, (3 * Real.exp 3 * X) * (f1 t * f2 t) :=
          setIntegral_mono_on hg_int.norm.integrableOn (continuous_const.mul (hf1_cont.mul hf2_cont)).integrableOn_Icc
            measurableSet_Icc fun t _ => by rw [← hprod_eq t]; exact hg_pt t
      _ = (3 * Real.exp 3 * X) * ∫ t in Set.Icc (-X) X, f1 t * f2 t := integral_const_mul _ _
      _ ≤ (3 * Real.exp 3 * X) * (Real.sqrt (C_F * (Real.log X) ^ (1 - 1 / 64 : ℝ)) * Real.sqrt (C_ΛW * Real.log X)) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hbd1) (Real.sqrt_le_sqrt hbd2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity)
      _ = (3 * Real.exp 3 * X) * Real.sqrt (C_F * C_ΛW) * (Real.log X) ^ (1 - 1 / 128 : ℝ) := by rw [hsqrt_prod]; ring
  have htail_part : ∫ t in (Set.Icc (-X) X)ᶜ, ‖g t‖ ≤
      (3 * Real.exp 3 * X) * 25000 * (Real.log X) ^ (1 - 1 / 128 : ℝ) := by
    have hlog3_le : (Real.log X) ^ 3 ≤ 27 * X := by
      have h1 : Real.log X / 3 ≤ Real.exp (Real.log X / 3) := by linarith [Real.add_one_le_exp (Real.log X / 3)]
      have h2 := pow_le_pow_left₀ (by positivity) h1 3
      rw [div_pow, ← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (Real.log X / 3) = Real.log X by push_cast; ring,
        Real.exp_log hX_pos] at h2
      norm_num at h2; linarith
    have hpow_ge1 : (1 : ℝ) ≤ (Real.log X) ^ (1 - 1 / 128 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    calc ∫ t in (Set.Icc (-X) X)ᶜ, ‖g t‖
        ≤ ∫ t in (Set.Icc (-X) X)ᶜ, (3 * Real.exp 3 * X) * (400 * (Real.log X) ^ 3) * ((1 : ℝ) / (1 + t ^ 2)) :=
          setIntegral_mono_on hg_int.norm.integrableOn hint_all_dom.integrableOn measurableSet_Icc.compl fun t _ =>
            (hg_pt t).trans (by
              have := htriv t
              calc (3 * Real.exp 3 * X) * (F₁ t * F₂ t / (1 + t ^ 2))
                  ≤ (3 * Real.exp 3 * X) * (400 * (Real.log X) ^ 3 / (1 + t ^ 2)) :=
                    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by positivity)) (by positivity)
                _ = (3 * Real.exp 3 * X) * (400 * (Real.log X) ^ 3) * ((1 : ℝ) / (1 + t ^ 2)) := by ring)
      _ = (3 * Real.exp 3 * X) * (400 * (Real.log X) ^ 3) * ∫ t in (Set.Icc (-X) X)ᶜ, (1 : ℝ) / (1 + t ^ 2) :=
          integral_const_mul _ _
      _ ≤ (3 * Real.exp 3 * X) * (400 * (27 * X)) * (2 / X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (integral_inv_one_add_sq_tail' hX_pos) (setIntegral_nonneg measurableSet_Icc.compl fun _ _ => by positivity) (by positivity)
      _ = (3 * Real.exp 3 * X) * 21600 := by field_simp [hX_pos.ne']; ring
      _ ≤ (3 * Real.exp 3 * X) * 25000 * (Real.log X) ^ (1 - 1 / 128 : ℝ) := by
          have hnn : 0 ≤ 3 * Real.exp 3 * X := by positivity
          calc (3 * Real.exp 3 * X) * 21600 ≤ (3 * Real.exp 3 * X) * 25000 := by nlinarith
            _ ≤ (3 * Real.exp 3 * X) * 25000 * (Real.log X) ^ (1 - 1 / 128 : ℝ) := le_mul_of_one_le_right (by positivity) hpow_ge1
  rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hinv_le1 : 1 / (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, g t‖
      ≤ 1 * ((3 * Real.exp 3 * X) * Real.sqrt (C_F * C_ΛW) * (Real.log X) ^ (1 - 1 / 128 : ℝ) +
          (3 * Real.exp 3 * X) * 25000 * (Real.log X) ^ (1 - 1 / 128 : ℝ)) :=
        mul_le_mul hinv_le1 ((norm_integral_le_integral_norm g).trans (by rw [hsplit_int]; linarith)) (norm_nonneg _) zero_le_one
    _ = C_R * X * (Real.log X) ^ (1 - 1 / 128 : ℝ) := by dsimp only [C_R]; ring

/-- **Unconditional Uniform Sifted Halász Prefix Log-Weighted Bound:** -/
theorem halasz_sifted_mu_chi_log_prefix_uncond :
    ∃ C_p X₀ : ℝ, 0 < C_p ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ q) (u : ℝ), |u| ≤ X ^ 2 / 2 →
            ∀ (E : Finset ℕ), E ⊆ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime →
              ∀ Y : ℝ, X ≤ Y → Y ≤ 2 * X →
                ‖∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊,
                  siftedChi E χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)‖ ≤
                  C_p * X * (Real.log X) ^ (1 - 1 / 256 : ℝ) := by
  obtain ⟨C_R, X₀, hC_R, hX₀, hriesz⟩ := rieszSum_sifted_mu_chi_log_bound_uncond
  refine ⟨10 * C_R + 4, X₀, by positivity, hX₀, fun X hX q _ hq_le χ u hu E hE_sub Y hXY hY2X => ?_⟩
  have hX16 : 16 ≤ X := hX₀.trans hX
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX16)
  have hlogX_pos : 0 < Real.log X := by linarith
  set c₁ : ℝ := 1 / 256
  set η : ℝ := (1 / 4 : ℝ) * (Real.log X) ^ (-c₁)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ 1 / 4 := by
    dsimp only [η]
    have h1 : (Real.log X) ^ (-c₁) ≤ 1 := by
      rw [Real.rpow_neg hlogX_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by dsimp only [c₁]; norm_num))
    linarith
  let b : ℕ → ℂ := fun n => siftedChi E χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)
  have hb_norm : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 3 * X → ‖b n‖ ≤ 2 * Real.log X := fun n hn1 hn3X => by
    dsimp only [b]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1)),
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
    have hre : (-(u : ℂ) * I).re = 0 := by simp
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.log X := by
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn3X
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
      have h3 : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
      linarith
    rw [hre, Real.rpow_zero, mul_one]
    exact (mul_le_mul (norm_siftedChi_le_one E χ n) hlog_le (Real.log_nonneg (by exact_mod_cast hn1)) zero_le_one).trans (by ring_nf; rfl)
  have h1ηY : (1 + η) * Y ≤ 3 * X := by nlinarith
  have hun := rieszSum_unsmooth b hY_pos hη_pos
  have hr1 := hriesz X hX q hq_le χ u hu E hE_sub ((1 + η) * Y) (by nlinarith) h1ηY
  have hr2 := hriesz X hX q hq_le χ u hu E hE_sub Y hXY (by linarith)
  have htail_sum : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊, ‖b n‖ ≤ 4 * X * (Real.log X) ^ (1 - c₁) := by
    have hcard : ((Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊).card : ℝ) ≤ 2 * η * X + 1 := by
      rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by nlinarith))]
      nlinarith [Nat.lt_floor_add_one Y, Nat.floor_le (by positivity : 0 ≤ (1 + η) * Y)]
    have h1_le : (1 : ℝ) ≤ η * X := by
      have hpow : (Real.log X) ^ c₁ ≤ Real.log X :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [c₁]; norm_num)).trans (Real.rpow_one _).le
      have h4log_leX : 4 * Real.log X ≤ X := by
        have h16 := Real.log_le_sub_one_of_pos (show 0 < X / 16 by linarith)
        rw [Real.log_div hX_pos.ne' (by norm_num)] at h16
        have hlog16 : Real.log 16 ≤ 4 := by
          have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
        linarith
      dsimp only [η]
      rw [Real.rpow_neg hlogX_pos.le, mul_assoc, ← div_eq_inv_mul,
        show (1 / 4 : ℝ) * (X / (Real.log X) ^ c₁) = X / (4 * (Real.log X) ^ c₁) by ring, one_le_div (by positivity)]
      linarith
    calc ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊, ‖b n‖
        ≤ ∑ _n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊, (2 * Real.log X) :=
          Finset.sum_le_sum fun n hn => hb_norm n (by have := (Finset.mem_Ioc.mp hn).1; omega)
            (((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hn).2).trans h1ηY)
      _ = ((Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊).card : ℝ) * (2 * Real.log X) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * η * X) * (2 * Real.log X) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (3 / 2 : ℝ) * X * ((Real.log X) ^ (1 : ℝ) * (Real.log X) ^ (-c₁)) := by dsimp only [η]; rw [Real.rpow_one]; ring
      _ = (3 / 2 : ℝ) * X * (Real.log X) ^ (1 - c₁) := by rw [← Real.rpow_add hlogX_pos, sub_eq_add_neg]
      _ ≤ 4 * X * (Real.log X) ^ (1 - c₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (3 / 2 : ℝ) ≤ 4) hX_pos.le) (by positivity)
  have hinv_η : (1 / η) * (Real.log X) ^ (1 - 1 / 128 : ℝ) = 4 * (Real.log X) ^ (1 - c₁) := by
    dsimp only [η]
    have hpow_ne : (Real.log X) ^ c₁ ≠ 0 := (Real.rpow_pos_of_pos hlogX_pos c₁).ne'
    have h1 : (1 : ℝ) / ((1 / 4 : ℝ) * (Real.log X) ^ (-c₁)) = 4 * (Real.log X) ^ c₁ := by
      rw [Real.rpow_neg hlogX_pos.le]; field_simp [hpow_ne]
    rw [h1, mul_assoc, ← Real.rpow_add hlogX_pos]; congr 2; dsimp only [c₁]; norm_num
  have h1η_le : (1 + η) / η ≤ (5 / 4 : ℝ) * (1 / η) := by
    rw [div_eq_mul_inv, show (5 / 4 : ℝ) * (1 / η) = (5 / 4 : ℝ) * η⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hterm1 : ((1 + η) / η) * ‖rieszSum b ((1 + η) * Y)‖ ≤ 5 * C_R * X * (Real.log X) ^ (1 - c₁) := by
    calc _ ≤ ((5 / 4 : ℝ) * (1 / η)) * (C_R * X * (Real.log X) ^ (1 - 1 / 128 : ℝ)) :=
          mul_le_mul h1η_le hr1 (norm_nonneg _) (by positivity)
      _ = (5 / 4 : ℝ) * C_R * X * ((1 / η) * (Real.log X) ^ (1 - 1 / 128 : ℝ)) := by ring
      _ = 5 * C_R * X * (Real.log X) ^ (1 - c₁) := by rw [hinv_η]; ring
  have hterm2 : (1 / η) * ‖rieszSum b Y‖ ≤ 4 * C_R * X * (Real.log X) ^ (1 - c₁) := by
    calc _ ≤ (1 / η) * (C_R * X * (Real.log X) ^ (1 - 1 / 128 : ℝ)) := mul_le_mul_of_nonneg_left hr2 (by positivity)
      _ = C_R * X * ((1 / η) * (Real.log X) ^ (1 - 1 / 128 : ℝ)) := by ring
      _ = 4 * C_R * X * (Real.log X) ^ (1 - c₁) := by rw [hinv_η]; ring
  dsimp only [c₁] at htail_sum hterm1 hterm2 ⊢
  have hnn : 0 ≤ C_R * X * (Real.log X) ^ (1 - 1 / 256 : ℝ) := by positivity
  linarith

/-- **Headline Unconditional Uniform Sifted Halász Decay on Sub-Dyadic Intervals (`halasz_sifted_mu_chi_Ioc_uncond`):**
Completely unconditional (zero RH!), uniform over ALL `1 ≤ q ≤ (log X)^{1/125}`, ALL `χ mod q`,
ALL `|u| ≤ X^2 / 2`, ALL `E ⊆ (Icc 1 ⌊X⌋₊).filter Nat.Prime`, and ALL `X ≤ Y₁ ≤ Y₂ ≤ 2 * X`:
`‖∑ n ∈ Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, siftedChi E χ n * n^{-iu}‖ ≤ C_H * X * (log X)^{-1/256}`. -/
theorem halasz_sifted_mu_chi_Ioc_uncond :
    ∃ C_H X₀ : ℝ, 0 < C_H ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ q) (u : ℝ), |u| ≤ X ^ 2 / 2 →
            ∀ (E : Finset ℕ), E ⊆ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime →
              ∀ Y₁ Y₂ : ℝ, X ≤ Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ 2 * X →
                ‖∑ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, siftedChi E χ n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ≤
                  C_H * X * (Real.log X) ^ (-(1 / 256 : ℝ)) := by
  obtain ⟨C_p, X₀, hC_p, hX₀, hpref⟩ := halasz_sifted_mu_chi_log_prefix_uncond
  refine ⟨2 * C_p + 2, X₀, by positivity, hX₀, fun X hX q _ hq_le χ u hu E hE_sub Y₁ Y₂ hXY₁ hY₁₂ hY₂2X => ?_⟩
  have hX16 : 16 ≤ X := hX₀.trans hX
  have hX_pos : 0 < X := by linarith
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX16)
  have hlogX_pos : 0 < Real.log X := by linarith
  let b : ℕ → ℂ := fun n => siftedChi E χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)
  have hlog_sub : ‖∑ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, b n‖ ≤ 2 * C_p * X * (Real.log X) ^ (1 - 1 / 256 : ℝ) := by
    have hle : ⌊Y₁⌋₊ ≤ ⌊Y₂⌋₊ := Nat.floor_mono hY₁₂
    have hsplit : Finset.Ioc 0 ⌊Y₂⌋₊ = Finset.Ioc 0 ⌊Y₁⌋₊ ∪ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊ := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc 0 ⌊Y₁⌋₊) (Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hsub_eq : ∑ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, b n =
        (∑ n ∈ Finset.Ioc 0 ⌊Y₂⌋₊, b n) - ∑ n ∈ Finset.Ioc 0 ⌊Y₁⌋₊, b n := by
      rw [hsplit, Finset.sum_union hdisj]; ring
    rw [hsub_eq]
    have h1 := hpref X hX q hq_le χ u hu E hE_sub Y₂ (by linarith) hY₂2X
    have h2 := hpref X hX q hq_le χ u hu E hE_sub Y₁ hXY₁ (by linarith)
    exact (norm_sub_le _ _).trans (by linarith)
  have hdiff_log : ‖(Real.log X : ℂ) * (∑ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, siftedChi E χ n * (n : ℂ) ^ (-(u : ℂ) * I)) -
      ∑ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, b n‖ ≤ 2 * X := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊,
        ‖(Real.log X : ℂ) * (siftedChi E χ n * (n : ℂ) ^ (-(u : ℂ) * I)) - b n‖ ≤ 1 := fun n hn => by
      have hmem := Finset.mem_Ioc.mp hn
      have hn_gtX : X < (n : ℝ) := by
        have h1 : Y₁ < (⌊Y₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y₁
        have h2 : (⌊Y₁⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmem.1
        linarith
      have hn_le2X : (n : ℝ) ≤ 2 * X := ((Nat.le_floor_iff (by linarith)).mp hmem.2).trans hY₂2X
      have hrew : (Real.log X : ℂ) * (siftedChi E χ n * (n : ℂ) ^ (-(u : ℂ) * I)) - b n =
          ((Real.log X - Real.log (n : ℝ) : ℝ) : ℂ) * (siftedChi E χ n * (n : ℂ) ^ (-(u : ℂ) * I)) := by
        dsimp only [b]; push_cast; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_natCast_cpow_of_pos (Nat.cast_pos.mp (by linarith : (0 : ℝ) < (n : ℝ)))]
      have hre : (-(u : ℂ) * I).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
      have hlog_diff : |Real.log X - Real.log (n : ℝ)| ≤ 1 := by
        have h1 : Real.log X ≤ Real.log (n : ℝ) := Real.log_le_log hX_pos hn_gtX.le
        have h2 : Real.log (n : ℝ) ≤ Real.log X + Real.log 2 := by
          rw [← Real.log_mul hX_pos.ne' (by norm_num), mul_comm]
          exact Real.log_le_log (by linarith) hn_le2X
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_mul hlog_diff (norm_siftedChi_le_one E χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
    calc _ ≤ ∑ _n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, (1 : ℝ) := Finset.sum_le_sum hpt
      _ = ((Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 * X := by
          rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hY₁₂)]
          have h2 : (⌊Y₂⌋₊ : ℝ) ≤ 2 * X := (Nat.floor_le (by linarith)).trans hY₂2X
          linarith [Nat.cast_nonneg (α := ℝ) ⌊Y₁⌋₊]
  have hmul_bd : Real.log X * ‖∑ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, siftedChi E χ n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ≤
      (2 * C_p + 2) * X * (Real.log X) ^ (1 - 1 / 256 : ℝ) := by
    have hnorm_eq : Real.log X * ‖∑ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, siftedChi E χ n * (n : ℂ) ^ (-(u : ℂ) * I)‖ =
        ‖(Real.log X : ℂ) * ∑ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, siftedChi E χ n * (n : ℂ) ^ (-(u : ℂ) * I)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogX_pos.le]
    have htri := norm_sub_norm_le ((Real.log X : ℂ) * ∑ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, siftedChi E χ n * (n : ℂ) ^ (-(u : ℂ) * I))
      (∑ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, b n)
    have hpow_ge1 : (1 : ℝ) ≤ (Real.log X) ^ (1 - 1 / 256 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2X_le : 2 * X ≤ 2 * X * (Real.log X) ^ (1 - 1 / 256 : ℝ) := le_mul_of_one_le_right (by positivity) hpow_ge1
    rw [hnorm_eq]; linarith
  have hdiv := (le_div_iff₀' hlogX_pos).mpr hmul_bd
  have hpow_div : (Real.log X) ^ (1 - 1 / 256 : ℝ) / Real.log X = (Real.log X) ^ (-(1 / 256 : ℝ)) := by
    rw [show (1 - 1 / 256 : ℝ) = 1 + (-(1 / 256 : ℝ)) by ring, Real.rpow_add hlogX_pos, Real.rpow_one]
    field_simp [hlogX_pos.ne']
  calc ‖∑ n ∈ Finset.Ioc ⌊Y₁⌋₊ ⌊Y₂⌋₊, siftedChi E χ n * (n : ℂ) ^ (-(u : ℂ) * I)‖
      ≤ ((2 * C_p + 2) * X * (Real.log X) ^ (1 - 1 / 256 : ℝ)) / Real.log X := hdiv
    _ = (2 * C_p + 2) * X * ((Real.log X) ^ (1 - 1 / 256 : ℝ) / Real.log X) := by ring
    _ = (2 * C_p + 2) * X * (Real.log X) ^ (-(1 / 256 : ℝ)) := by rw [hpow_div]

/-- Concrete non-vacuity witness for `UncondHalasz`. -/
example :
    ∃ C_H X₀ : ℝ, 0 < C_H ∧ 16 ≤ X₀ ∧
      ‖∑ n ∈ Finset.Ioc ⌊X₀⌋₊ ⌊2 * X₀⌋₊,
        siftedChi ∅ (1 : DirichletCharacter ℂ 1) n * (n : ℂ) ^ (-(0 : ℂ) * I)‖ ≤
        C_H * X₀ * (Real.log X₀) ^ (-(1 / 256 : ℝ)) := by
  obtain ⟨C_H, X₀, hCH, hX₀, hmain⟩ := halasz_sifted_mu_chi_Ioc_uncond
  refine ⟨C_H, X₀, hCH, hX₀, hmain X₀ le_rfl 1 ?_ 1 0 (by positivity) ∅ (Finset.empty_subset _) X₀ (2 * X₀) le_rfl (by linarith) le_rfl⟩
  have hlog1 : 1 ≤ Real.log X₀ := by
    have he : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he.trans hX₀)
  simpa using Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 1 / 125)

end BallotBessel.ShortExpSum
