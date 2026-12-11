/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_HalaszMuChiPart2b
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart3a

set_option autoImplicit false

/-!
# Track 3D — Quantitative Halász Decay for `μ · χ` under RH (Part 3: Riesz-Smoothed Bound)

Proves `rieszSum_mu_chi_log_bound_rh` by combining the exact convolution factorization
`LSeries_mu_chi_log_eq` with the weighted `L²` bounds `weighted_invL_l2_bound_rh` and
`weighted_vonMangoldt_l2_bound` via Cauchy–Schwarz and a trivial `|t| > X` tail bound.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter
open Foundations.LibANTGL1
open OpenAI.PrimeGaps

private lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

/-- Exact `LSeries` factorization of `μ · χ · log` via `moebius_mul_vonMangoldt_conv`
(zero `deriv` of `LSeries` needed!): for `1 < s.re`,
`LSeries (fun n => μ(n) χ(n) log(n) n^{-iu}) s = -(L(s + iu, χ))⁻¹ * LSeries (Λ · χ) (s + iu)`. -/
lemma LSeries_mu_chi_log_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ)
    {s : ℂ} (hs : 1 < s.re) :
    let b : ℕ → ℂ := fun n =>
      (ArithmeticFunction.moebius n : ℂ) * χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)
    LSeriesSummable b s ∧
      LSeries b s =
        -(DirichletCharacter.LFunction χ (s + (u : ℂ) * I))⁻¹ *
          LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) (s + (u : ℂ) * I) := by
  intro b
  let f : ArithmeticFunction ℂ :=
    ⟨fun n => if n = 0 then 0 else (ArithmeticFunction.moebius n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I), by simp⟩
  let g : ArithmeticFunction ℂ :=
    ⟨fun n => if n = 0 then 0 else (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I), by simp⟩
  have hf_sum : LSeriesSummable (⇑f) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    simp only [f, ArithmeticFunction.coe_mk, hn, ↓reduceIte, norm_mul,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hre : (-(u : ℂ) * I).re = 0 := by simp
    have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := norm_moebius_le_one n
    rw [hre, Real.rpow_zero, mul_one]
    exact (mul_le_mul hμ (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hg_sum : LSeriesSummable (⇑g) s := by
    have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) hs
    refine hΛ.norm.of_norm_bounded fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp only [LSeries.term_zero, norm_zero, le_refl]
    · simp only [LSeries.term_of_ne_zero hn, g, ArithmeticFunction.coe_mk, hn, ↓reduceIte,
        norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hre : (-(u : ℂ) * I).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
      have hmul : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ * ‖χ n‖ ≤ ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (norm_dirichletChar_le_one χ n)
      exact div_le_div_of_nonneg_right hmul (by positivity)
  have hconv_eq : ∀ n : ℕ, ((f * g : ArithmeticFunction ℂ) n) = -b n := fun n => by
    by_cases hn : n = 0
    · simp [b, hn]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      rw [ArithmeticFunction.mul_apply]
      have hterm : ∀ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 =
          χ n * (n : ℂ) ^ (-(u : ℂ) * I) *
            ((ArithmeticFunction.moebius x.1 : ℂ) * (ArithmeticFunction.vonMangoldt x.2 : ℂ)) := fun x hx => by
        obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hx1 : x.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact hn hmul.symm
        have hx2 : x.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact hn hmul.symm
        simp only [f, g, ArithmeticFunction.coe_mk, hx1, hx2, ↓reduceIte]
        have hχmul : χ x.1 * χ x.2 = χ n := by rw [← map_mul, ← Nat.cast_mul, hmul]
        have hpow : (x.1 : ℂ) ^ (-(u : ℂ) * I) * (x.2 : ℂ) ^ (-(u : ℂ) * I) = (n : ℂ) ^ (-(u : ℂ) * I) := by
          have h1 : (0 : ℝ) < (x.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx1)
          have h2 : (0 : ℝ) < (x.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx2)
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h2.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
            ← Complex.ofReal_log h1.le, ← Complex.ofReal_log h2.le,
            ← Complex.ofReal_log (Nat.cast_nonneg n), ← Complex.exp_add, ← add_mul,
            ← Complex.ofReal_add, ← Real.log_mul h1.ne' h2.ne', ← Nat.cast_mul, hmul]
        calc (ArithmeticFunction.moebius x.1 : ℂ) * χ x.1 * (x.1 : ℂ) ^ (-(u : ℂ) * I) *
              ((ArithmeticFunction.vonMangoldt x.2 : ℂ) * χ x.2 * (x.2 : ℂ) ^ (-(u : ℂ) * I))
            = (χ x.1 * χ x.2) * ((x.1 : ℂ) ^ (-(u : ℂ) * I) * (x.2 : ℂ) ^ (-(u : ℂ) * I)) *
                ((ArithmeticFunction.moebius x.1 : ℂ) * (ArithmeticFunction.vonMangoldt x.2 : ℂ)) := by ring
          _ = χ n * (n : ℂ) ^ (-(u : ℂ) * I) *
                ((ArithmeticFunction.moebius x.1 : ℂ) * (ArithmeticFunction.vonMangoldt x.2 : ℂ)) := by
                rw [hχmul, hpow]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hcast : ∑ x ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.moebius x.1 : ℂ) * (ArithmeticFunction.vonMangoldt x.2 : ℂ) =
          (((∑ x ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [hcast, moebius_mul_vonMangoldt_conv n hn1]
      dsimp only [b]; push_cast; ring
  have hmul_sum : LSeriesSummable (⇑(f * g : ArithmeticFunction ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_mul hf_sum hg_sum
  have hb_sum : LSeriesSummable b s := by
    have h1 : (fun n => -((f * g : ArithmeticFunction ℂ) n)) = b := funext fun n => by rw [hconv_eq n, neg_neg]
    rw [← h1]
    exact hmul_sum.neg
  have hf_eq : LSeries (⇑f) s = (DirichletCharacter.LFunction χ (s + (u : ℂ) * I))⁻¹ := by
    have hre_sh : 1 < (s + (u : ℂ) * I).re := by simp [hs]
    have hinv := invLFunction_eq_LSeries_moebius χ hre_sh
    have hinv_eq : invLFunction χ (s + (u : ℂ) * I) = (DirichletCharacter.LFunction χ (s + (u : ℂ) * I))⁻¹ := by
      unfold invLFunction
      split_ifs with hχ
      · subst hχ
        have hne1 : s + (u : ℂ) * I ≠ 1 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne1]
        have hsm1 : s + (u : ℂ) * I - 1 ≠ 0 := sub_ne_zero.mpr hne1
        field_simp [hsm1]
      · rfl
    rw [← hinv_eq, ← hinv]
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp only [LSeries.term_zero]
    · simp only [LSeries.term_of_ne_zero hn, f, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
        show -(u : ℂ) * I = -((u : ℂ) * I) by ring, Complex.cpow_neg]
      ring
  have hg_eq : LSeries (⇑g) s = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) (s + (u : ℂ) * I) := by
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp only [LSeries.term_zero]
    · simp only [LSeries.term_of_ne_zero hn, g, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
        show -(u : ℂ) * I = -((u : ℂ) * I) by ring, Complex.cpow_neg]
      ring
  refine ⟨hb_sum, ?_⟩
  have h1 : -((f * g : ArithmeticFunction ℂ) : ℕ → ℂ) = b :=
    funext fun n => by simp only [Pi.neg_apply, hconv_eq n, neg_neg]
  rw [← h1, LSeries_neg, ArithmeticFunction.LSeries_mul' hf_sum hg_sum, hf_eq, hg_eq, neg_mul]

/-- Tail bound `∫_{|t| > X} 1 / (1 + t²) ≤ 2 / X` for `X > 0`. -/
private lemma integral_inv_one_add_sq_tail {X : ℝ} (hX : 0 < X) :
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
    simp only [neg_sq, neg_neg] at h1
    exact h1
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn, hneg_int]
  exact (add_le_add hpos_int hpos_int).trans_eq (by ring)

/-- Trivial `σ > 1` norm bounds for `1 / L(σ + iτ, χ)` and `LSeries (Λ · χ) (σ + iτ)`:
`‖1/L‖ ≤ 10 / (σ - 1)` and `‖LSeries (Λ · χ)‖ ≤ 40 / (σ - 1)²` for `1 < σ ≤ 2`. -/
private lemma trivial_invL_and_logderiv_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (τ : ℝ) :
    ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I))⁻¹‖ ≤ 10 / (σ - 1) ∧
    ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      40 / (σ - 1) ^ 2 := by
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
        rw [Real.one_rpow]
        have hneg_den : -s + 1 = -(s - 1) := by ring
        rw [hneg_den, div_neg, sub_div, neg_sub]
        have hnn : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (-(s - 1)) / (s - 1) := by positivity
        linarith
      have hsum_sh : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-s)) :=
        (summable_nat_add_iff 2).mpr hreal
      exact le_of_tendsto hsum_sh.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall h2)
    have hsplit : ∑' n : ℕ, (n : ℝ) ^ (-s) =
        (0 : ℝ) ^ (-s) + (1 : ℝ) ^ (-s) + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-s) := by
      rw [hreal.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hreal).tsum_eq_zero_add]
      push_cast; ring_nf
    rw [hsplit, Real.zero_rpow (by linarith : -s ≠ 0), Real.one_rpow, zero_add]
    have h1le : 1 ≤ 9 / (s - 1) := by rw [le_div_iff₀ hs_pos]; linarith
    have hsum10 : 1 + 1 / (s - 1) ≤ 10 / (s - 1) := by
      have : 10 / (s - 1) = 9 / (s - 1) + 1 / (s - 1) := by ring
      linarith
    linarith
  have hζ_le := hζ_any σ hσ1 hσ2
  constructor
  · have hinv := invLFunction_eq_LSeries_moebius χ (s := (σ : ℂ) + (τ : ℂ) * I) (by simp [hσ1])
    have hinv_eq : invLFunction χ ((σ : ℂ) + (τ : ℂ) * I) = (DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I))⁻¹ := by
      unfold invLFunction; split_ifs with hχ
      · subst hχ
        have hne1 : (σ : ℂ) + (τ : ℂ) * I ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne1]
        field_simp [sub_ne_zero.mpr hne1]
      · rfl
    rw [← hinv_eq, ← hinv]
    have hsum_s : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ) * χ n) ((σ : ℂ) + (τ : ℂ) * I) :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
        rw [norm_mul]
        exact (mul_le_mul (norm_moebius_le_one n) (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num))
        (by simp [hσ1])
    refine (norm_tsum_le_tsum_norm hsum_s.norm).trans ((Summable.tsum_le_tsum (fun n => ?_) hsum_s.norm
      (LSeriesSummable_one_iff.mpr (by simpa using hσ1)).norm).trans hζ_le)
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_mul, norm_one,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul (norm_moebius_le_one n) (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num))
        (by positivity)
  · set δ : ℝ := (σ - 1) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have h1δ_gt1 : 1 < 1 + δ := by linarith
    have h1δ_le2 : 1 + δ ≤ 2 := by dsimp only [δ]; linarith
    have hΛ_sum : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) ((σ : ℂ) + (τ : ℂ) * I) := by
      have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ1)
      refine hΛ.norm.of_norm_bounded fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp only [LSeries.term_zero, norm_zero, le_refl]
      · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (norm_nonneg _) (norm_dirichletChar_le_one χ n)) (by positivity)
    have hζ1δ_s : LSeriesSummable (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) :=
      LSeriesSummable_one_iff.mpr (by simp [h1δ_gt1])
    have hζ1δ := hζ1δ_s.norm.mul_left (1 / δ)
    have hpt_le : ∀ n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ) * χ k) ((σ : ℂ) + (τ : ℂ) * I) n‖ ≤
        (1 / δ) * ‖LSeries.term (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) n‖ := fun n => by
      by_cases hn : n = 0
      · simp [hn]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_mul, norm_one,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hlog_le : ArithmeticFunction.vonMangoldt n ≤ (1 / δ) * (n : ℝ) ^ δ := by
          have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
          have h2 : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
            have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ)
            rw [Real.log_rpow hn_pos] at this; linarith
          have h3 : Real.log (n : ℝ) ≤ (1 / δ) * (n : ℝ) ^ δ := by
            rw [one_div_mul_eq_div, le_div_iff₀ hδ_pos]; linarith
          exact h1.trans h3
        have hsplit : (n : ℝ) ^ σ = (n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [δ]; ring
        calc ArithmeticFunction.vonMangoldt n * ‖χ n‖ / (n : ℝ) ^ σ
            ≤ ((1 / δ) * (n : ℝ) ^ δ * 1) / ((n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ)) := by
              rw [hsplit]
              exact div_le_div_of_nonneg_right (mul_le_mul hlog_le (norm_dirichletChar_le_one χ n)
                (norm_nonneg _) (by positivity)) (by positivity)
          _ = (1 / δ) * (1 / (n : ℝ) ^ (1 + δ)) := by
              field_simp [(Real.rpow_pos_of_pos hn_pos δ).ne', (Real.rpow_pos_of_pos hn_pos (1 + δ)).ne']
    calc ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) ((σ : ℂ) + (τ : ℂ) * I)‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ) * χ k) ((σ : ℂ) + (τ : ℂ) * I) n‖ :=
          norm_tsum_le_tsum_norm hΛ_sum.norm
      _ ≤ ∑' n : ℕ, (1 / δ) * ‖LSeries.term (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) n‖ :=
          Summable.tsum_le_tsum hpt_le hΛ_sum.norm hζ1δ
      _ = (1 / δ) * ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((1 + δ : ℝ) : ℂ) n‖ := tsum_mul_left
      _ ≤ (1 / δ) * (10 / ((1 + δ) - 1)) := mul_le_mul_of_nonneg_left (hζ_any (1 + δ) h1δ_gt1 h1δ_le2) (by positivity)
      _ = 40 / (σ - 1) ^ 2 := by dsimp only [δ]; field_simp [show σ - 1 ≠ 0 by linarith]; ring

/-- **Riesz-smoothed Halász bound for `μ · χ · log` under RH:**
For every `q ≥ 1` and `χ : DirichletCharacter ℂ q`, there exist `c ∈ (0, 1/2]` and `C_R > 0`
such that for all `X ≥ 16`, `|u| ≤ X²`, and `Y ∈ [X, 3 * X]`:
`‖rieszSum (fun n => μ(n) χ(n) log(n) n^{-iu}) Y‖ ≤ C_R * X * (Real.log X) ^ (1 - c² / 2)`. -/
lemma rieszSum_mu_chi_log_bound_rh (hRH : RiemannHypothesis) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∃ c C_R : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < C_R ∧
      ∀ X : ℝ, 16 ≤ X → ∀ u : ℝ, |u| ≤ X ^ 2 → ∀ Y : ℝ, X ≤ Y → Y ≤ 3 * X →
        ‖rieszSum (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ) * χ n *
          (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)) Y‖ ≤
          C_R * X * (Real.log X) ^ (1 - c ^ 2 / 2) := by
  obtain ⟨c, C_F, hc_pos, hc_le, hC_F, hinvL⟩ := weighted_invL_l2_bound_rh hRH χ
  obtain ⟨C_ΛW, hC_ΛW, hΛW⟩ := weighted_vonMangoldt_l2_bound
  set C_R : ℝ := 3 * Real.exp 3 * (Real.sqrt (C_F * C_ΛW) + 25000)
  refine ⟨c, C_R, hc_pos, hc_le, by positivity, fun X hX u hu Y hXY hY3X => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX)
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  set σ : ℝ := 1 + 1 / Real.log X
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX_pos]
  have hσ2 : σ ≤ 2 := by dsimp only [σ]; have : 1 / Real.log X ≤ 1 := (div_le_one hlogX_pos).mpr (by linarith); linarith
  have hσ_sub : σ - 1 = 1 / Real.log X := by dsimp only [σ]; ring
  let b : ℕ → ℂ := fun n =>
    (ArithmeticFunction.moebius n : ℂ) * χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)
  have ⟨hb_sum, _⟩ := LSeries_mu_chi_log_eq χ u (s := (σ : ℂ)) (by simpa using hσ1)
  have hm := rieszSum_mellinInv (σ := σ) (x := Y) hσ1.le hY_pos b hb_sum
  rw [← hm, mellinInv_inv_eq hY_pos]
  let F₁ : ℝ → ℝ := fun t => ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖
  let F₂ : ℝ → ℝ := fun t => ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖
  let g : ℝ → ℂ := fun t => (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) *
    (LSeries b ((σ : ℂ) + (t : ℂ) * I) / (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)))
  have hYσ_le : Y ^ σ ≤ 3 * Real.exp 3 * X := by
    have hY3 : Y ^ (1 / Real.log X) ≤ Real.exp 3 := by
      have hlogY : Real.log Y ≤ 3 * Real.log X := by
        have h1 : Real.log Y ≤ Real.log (3 * X) := Real.log_le_log hY_pos hY3X
        rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
        have h3 : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
        linarith
      rw [Real.rpow_def_of_pos hY_pos]
      apply Real.exp_le_exp.mpr
      calc Real.log Y * (1 / Real.log X)
          ≤ (3 * Real.log X) * (1 / Real.log X) := mul_le_mul_of_nonneg_right hlogY (by positivity)
        _ = 3 := by field_simp [hlogX_pos.ne']
    have hsp : Y ^ σ = Y * Y ^ (1 / Real.log X) := by
      dsimp only [σ]; rw [Real.rpow_add hY_pos, Real.rpow_one]
    rw [hsp]
    calc Y * Y ^ (1 / Real.log X) ≤ (3 * X) * Real.exp 3 := mul_le_mul hY3X hY3 (by positivity) (by positivity)
      _ = 3 * Real.exp 3 * X := by ring
  have hg_pt : ∀ t : ℝ, ‖g t‖ ≤ (3 * Real.exp 3 * X) * (F₁ t * F₂ t / (1 + t ^ 2)) := fun t => by
    dsimp only [g, F₁, F₂]
    have ⟨_, hLeq⟩ := LSeries_mu_chi_log_eq χ u (s := (σ : ℂ) + (t : ℂ) * I) (by simp [hσ1])
    rw [hLeq, norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]
    have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have hsh : (σ : ℂ) + (t : ℂ) * I + (u : ℂ) * I = (σ : ℂ) + ((u + t : ℝ) : ℂ) * I := by push_cast; ring
    have hden : 1 + t ^ 2 ≤ ‖((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)‖ := by
      have := norm_s_mul_s_add_one_ge (σ := σ) (y := t) (by linarith)
      nlinarith [hσ1]
    rw [hre, hsh]
    exact mul_le_mul hYσ_le (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) (by positivity) (by positivity)
  have htriv : ∀ t : ℝ, F₁ t * F₂ t ≤ 400 * (Real.log X) ^ 3 := fun t => by
    have ⟨h1, h2⟩ := trivial_invL_and_logderiv_le χ hσ1 hσ2 (u + t)
    have h1' : F₁ t ≤ 10 * Real.log X := by
      dsimp only [F₁]; rw [hσ_sub] at h1
      exact h1.trans_eq (by field_simp [hlogX_pos.ne'])
    have h2' : F₂ t ≤ 40 * (Real.log X) ^ 2 := by
      dsimp only [F₂]; rw [hσ_sub] at h2
      exact h2.trans_eq (by field_simp [hlogX_pos.ne'])
    calc F₁ t * F₂ t ≤ (10 * Real.log X) * (40 * (Real.log X) ^ 2) := mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
      _ = 400 * (Real.log X) ^ 3 := by ring
  have hint_inv : Integrable (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) := by
    simpa [one_div] using integrable_inv_one_add_sq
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
        · simp only [LSeries.term_of_ne_zero hn, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
          have : ((σ : ℂ) + (t : ℂ) * I).re = (σ : ℂ).re := by simp
          rw [this]
    have hden_ne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1) ≠ 0 := fun t => by
      refine mul_ne_zero ?_ ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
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
  have hsplit_int : ∫ t : ℝ, ‖g t‖ =
      (∫ t in Set.Icc (-X) X, ‖g t‖) + ∫ t in (Set.Icc (-X) X)ᶜ, ‖g t‖ :=
    (MeasureTheory.integral_add_compl measurableSet_Icc hg_int.norm).symm
  have hmain_part : ∫ t in Set.Icc (-X) X, ‖g t‖ ≤
      (3 * Real.exp 3 * X) * Real.sqrt (C_F * C_ΛW) * (Real.log X) ^ (1 - c ^ 2 / 2) := by
    let f1 : ℝ → ℝ := fun t => F₁ t / Real.sqrt (1 + t ^ 2)
    let f2 : ℝ → ℝ := fun t => F₂ t / Real.sqrt (1 + t ^ 2)
    have hprod_eq : ∀ t : ℝ, F₁ t * F₂ t / (1 + t ^ 2) = f1 t * f2 t := fun t => by
      dsimp only [f1, f2]
      rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
    have hf1_sq : ∀ t : ℝ, f1 t ^ 2 = F₁ t ^ 2 / (1 + t ^ 2) := fun t => by
      dsimp only [f1]; rw [div_pow, Real.sq_sqrt (by positivity)]
    have hf2_sq : ∀ t : ℝ, f2 t ^ 2 = F₂ t ^ 2 / (1 + t ^ 2) := fun t => by
      dsimp only [f2]; rw [div_pow, Real.sq_sqrt (by positivity)]
    have hF1_cont : Continuous F₁ := by
      have hL : Continuous (fun t : ℝ => (DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹) := by
        refine continuous_iff_continuousAt.mpr fun t => ?_
        have hne1 : (σ : ℂ) + ((u + t : ℝ) : ℂ) * I ≠ 1 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have hnz := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (s := (σ : ℂ) + ((u + t : ℝ) : ℂ) * I) (.inr hne1) (by simp [hσ1.le])
        have hd := DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hne1)
        have hmap : Continuous (fun s : ℝ => (σ : ℂ) + ((u + s : ℝ) : ℂ) * I) :=
          continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)
        exact (ContinuousAt.comp (g := DirichletCharacter.LFunction χ)
          (f := fun s : ℝ => (σ : ℂ) + ((u + s : ℝ) : ℂ) * I) hd.continuousAt hmap.continuousAt).inv₀ hnz
      exact hL.norm
    have hF2_cont : Continuous F₂ := by
      have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ1)
      have ha_s : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) (σ : ℂ) :=
        hΛ.norm.of_norm_bounded fun n => by
          by_cases hn : n = 0
          · simp [hn]
          · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul]
            exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (norm_dirichletChar_le_one χ n)) (norm_nonneg _)
      have hL : Continuous (fun t : ℝ => LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)) := by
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
          · simp only [LSeries.term_of_ne_zero hn, norm_div,
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
            have : ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I).re = (σ : ℂ).re := by simp
            rw [this]
      exact hL.norm
    have hden_cont : Continuous (fun t : ℝ => Real.sqrt (1 + t ^ 2)) :=
      (continuous_const.add (continuous_pow 2)).sqrt
    have hf1_cont : Continuous f1 := hF1_cont.div hden_cont (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    have hf2_cont : Continuous f2 := hF2_cont.div hden_cont (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    have hcs := integral_mul_le_sqrt_mul_sqrt (s := Set.Icc (-X) X) (f := f1) (g := f2) measurableSet_Icc
      (fun t _ => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (fun t _ => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (hf1_cont.pow 2).integrableOn_Icc (hf2_cont.pow 2).integrableOn_Icc (hf1_cont.mul hf2_cont).integrableOn_Icc
    simp_rw [hf1_sq, hf2_sq] at hcs
    have hbd1 : ∫ t in Set.Icc (-X) X, F₁ t ^ 2 / (1 + t ^ 2) ≤ C_F * (Real.log X) ^ (1 - c ^ 2) :=
      hinvL X hX u hu
    have hbd2 : ∫ t in Set.Icc (-X) X, F₂ t ^ 2 / (1 + t ^ 2) ≤ C_ΛW * Real.log X := by
      have h := hΛW q χ σ hσ1 hσ2 u X (by linarith)
      rw [hσ_sub] at h
      exact h.trans_eq (by field_simp [hlogX_pos.ne'])
    have hsqrt_prod : Real.sqrt (C_F * (Real.log X) ^ (1 - c ^ 2)) * Real.sqrt (C_ΛW * Real.log X) =
        Real.sqrt (C_F * C_ΛW) * (Real.log X) ^ (1 - c ^ 2 / 2) := by
      rw [← Real.sqrt_mul (by positivity),
        show C_F * (Real.log X) ^ (1 - c ^ 2) * (C_ΛW * Real.log X) =
          (C_F * C_ΛW) * ((Real.log X) ^ (1 - c ^ 2) * (Real.log X) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hlogX_pos, Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((Real.log X) ^ (1 - c ^ 2 + 1)),
        ← Real.rpow_mul hlogX_pos.le]
      congr 2; ring
    calc ∫ t in Set.Icc (-X) X, ‖g t‖
        ≤ ∫ t in Set.Icc (-X) X, (3 * Real.exp 3 * X) * (f1 t * f2 t) :=
          setIntegral_mono_on hg_int.norm.integrableOn (continuous_const.mul (hf1_cont.mul hf2_cont)).integrableOn_Icc
            measurableSet_Icc fun t _ => by rw [← hprod_eq t]; exact hg_pt t
      _ = (3 * Real.exp 3 * X) * ∫ t in Set.Icc (-X) X, f1 t * f2 t := integral_const_mul _ _
      _ ≤ (3 * Real.exp 3 * X) * (Real.sqrt (C_F * (Real.log X) ^ (1 - c ^ 2)) * Real.sqrt (C_ΛW * Real.log X)) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hbd1) (Real.sqrt_le_sqrt hbd2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity)
      _ = (3 * Real.exp 3 * X) * Real.sqrt (C_F * C_ΛW) * (Real.log X) ^ (1 - c ^ 2 / 2) := by
          rw [hsqrt_prod]; ring
  have htail_part : ∫ t in (Set.Icc (-X) X)ᶜ, ‖g t‖ ≤
      (3 * Real.exp 3 * X) * 25000 * (Real.log X) ^ (1 - c ^ 2 / 2) := by
    have hlog3_le : (Real.log X) ^ 3 ≤ 27 * X := by
      have h1 : Real.log X / 3 ≤ Real.exp (Real.log X / 3) := by linarith [Real.add_one_le_exp (Real.log X / 3)]
      have h2 := pow_le_pow_left₀ (by positivity) h1 3
      rw [div_pow, ← Real.exp_nat_mul] at h2
      have h3 : (3 : ℕ) * (Real.log X / 3) = Real.log X := by push_cast; ring
      rw [h3, Real.exp_log hX_pos] at h2
      norm_num at h2; linarith
    have hpow_ge1 : (1 : ℝ) ≤ (Real.log X) ^ (1 - c ^ 2 / 2) :=
      Real.one_le_rpow (by linarith) (by nlinarith)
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
            (integral_inv_one_add_sq_tail hX_pos) (setIntegral_nonneg measurableSet_Icc.compl fun _ _ => by positivity) (by positivity)
      _ = (3 * Real.exp 3 * X) * 21600 := by field_simp [hX_pos.ne']; ring
      _ ≤ (3 * Real.exp 3 * X) * 25000 * (Real.log X) ^ (1 - c ^ 2 / 2) := by
          have hnn : 0 ≤ 3 * Real.exp 3 * X := by positivity
          calc (3 * Real.exp 3 * X) * 21600 ≤ (3 * Real.exp 3 * X) * 25000 := by nlinarith
            _ ≤ (3 * Real.exp 3 * X) * 25000 * (Real.log X) ^ (1 - c ^ 2 / 2) :=
                le_mul_of_one_le_right (by positivity) hpow_ge1
  rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hinv_le1 : 1 / (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
  have hint_norm : ‖∫ t : ℝ, g t‖ ≤ ∫ t : ℝ, ‖g t‖ := norm_integral_le_integral_norm g
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, g t‖
      ≤ 1 * ((3 * Real.exp 3 * X) * Real.sqrt (C_F * C_ΛW) * (Real.log X) ^ (1 - c ^ 2 / 2) +
          (3 * Real.exp 3 * X) * 25000 * (Real.log X) ^ (1 - c ^ 2 / 2)) :=
        mul_le_mul hinv_le1 (hint_norm.trans (by rw [hsplit_int]; linarith)) (norm_nonneg _) zero_le_one
    _ = C_R * X * (Real.log X) ^ (1 - c ^ 2 / 2) := by dsimp only [C_R]; ring

/-- Non-vacuity witness for `T3D_MR_HalaszMuChiPart3`. -/
example (hRH : RiemannHypothesis) :
    ∃ c C_R : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < C_R ∧
      ∀ X : ℝ, 16 ≤ X → ∀ u : ℝ, |u| ≤ X ^ 2 → ∀ Y : ℝ, X ≤ Y → Y ≤ 3 * X →
        ‖rieszSum (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ) * (1 : DirichletCharacter ℂ 1) n *
          (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)) Y‖ ≤
          C_R * X * (Real.log X) ^ (1 - c ^ 2 / 2) :=
  rieszSum_mu_chi_log_bound_rh hRH (1 : DirichletCharacter ℂ 1)

end HardGapBarrier1.ShellLowerBound
