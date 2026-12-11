/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_HalaszMuChiPart3

set_option autoImplicit false

/-!
# Track 3D — Quantitative Halász Decay for `μ · χ` under RH (`T3D_MR_HalaszMuChi`)

Proves `halasz_mu_chi_rh`: under `RiemannHypothesis`, for every modulus `q ≥ 1` and Dirichlet
character `χ : DirichletCharacter ℂ q`, there exist constants `c₁, C₁ > 0` such that for all
`X ≥ 16` and all `|u| ≤ X²`:
`‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (μ n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ≤ C₁ * X * (Real.log X) ^ (-c₁)`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter
open Foundations.LibANTGL1
open OpenAI.PrimeGaps

private lemma abs_moebius_le_one' (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    norm_num

/-- Elementary Riesz unsmoothing identity: for any `b : ℕ → ℂ`, `Y > 0`, `η > 0`,
`‖∑_{n ∈ Ioc 0 ⌊Y⌋₊} b n‖ ≤ ((1 + η) / η) * ‖rieszSum b ((1 + η) * Y)‖ + (1 / η) * ‖rieszSum b Y‖ + ∑_{n ∈ Ioc ⌊Y⌋₊ ⌊(1+η)*Y⌋₊} ‖b n‖`. -/
lemma rieszSum_unsmooth (b : ℕ → ℂ) {Y η : ℝ} (hY : 0 < Y) (hη : 0 < η) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, b n‖ ≤
      ((1 + η) / η) * ‖rieszSum b ((1 + η) * Y)‖ + (1 / η) * ‖rieszSum b Y‖ +
        ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊, ‖b n‖ := by
  have hle_fl : ⌊Y⌋₊ ≤ ⌊(1 + η) * Y⌋₊ := Nat.floor_mono (by nlinarith)
  have hsplit : Finset.Ioc 0 ⌊(1 + η) * Y⌋₊ = Finset.Ioc 0 ⌊Y⌋₊ ∪ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊ := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc 0 ⌊Y⌋₊) (Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊) :=
    Finset.disjoint_left.mpr fun n h1 h2 => by have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  have hid : ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, b n =
      (((1 + η) / η : ℝ) : ℂ) * rieszSum b ((1 + η) * Y) - ((1 / η : ℝ) : ℂ) * rieszSum b Y -
        ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊,
          b n * (((1 + η - (n : ℝ) / Y) / η : ℝ) : ℂ) := by
    unfold rieszSum
    rw [hsplit, Finset.sum_union hdisj, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hA : ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (((1 + η) / η : ℝ) : ℂ) * (b n * (1 - (n : ℂ) / (((1 + η) * Y : ℝ) : ℂ))) -
        ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, ((1 / η : ℝ) : ℂ) * (b n * (1 - (n : ℂ) / (Y : ℂ))) =
        ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, b n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have h1η : (1 : ℂ) + (η : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + η ≠ 0)
      have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
      have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
      push_cast; field_simp [h1η, hηc, hYc]; ring
    have hB : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊,
          (((1 + η) / η : ℝ) : ℂ) * (b n * (1 - (n : ℂ) / (((1 + η) * Y : ℝ) : ℂ))) =
        ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊, b n * (((1 + η - (n : ℝ) / Y) / η : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      have h1η : (1 : ℂ) + (η : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + η ≠ 0)
      have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
      have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
      push_cast; field_simp [h1η, hηc, hYc]
    rw [hB]; linear_combination -hA
  rw [hid]
  have h1 := norm_sub_le ((((1 + η) / η : ℝ) : ℂ) * rieszSum b ((1 + η) * Y) - ((1 / η : ℝ) : ℂ) * rieszSum b Y)
    (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊, b n * (((1 + η - (n : ℝ) / Y) / η : ℝ) : ℂ))
  have h2 := norm_sub_le ((((1 + η) / η : ℝ) : ℂ) * rieszSum b ((1 + η) * Y)) (((1 / η : ℝ) : ℂ) * rieszSum b Y)
  have htail : ‖∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊, b n * (((1 + η - (n : ℝ) / Y) / η : ℝ) : ℂ)‖ ≤
      ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊, ‖b n‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hmem := Finset.mem_Ioc.mp hn
    have hn_gt : Y < (n : ℝ) := by
      have : ⌊Y⌋₊ < n := hmem.1
      have h1 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have h2 : (⌊Y⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hn_le : (n : ℝ) ≤ (1 + η) * Y := (Nat.le_floor_iff (by positivity)).mp hmem.2
    have hw_nn : 0 ≤ (1 + η - (n : ℝ) / Y) / η :=
      div_nonneg (by linarith [(div_le_iff₀ hY).mpr hn_le]) hη.le
    have hw_le1 : (1 + η - (n : ℝ) / Y) / η ≤ 1 := by
      rw [div_le_one hη]
      have : 1 < (n : ℝ) / Y := (one_lt_div hY).mpr hn_gt
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
    exact mul_le_of_le_one_right (norm_nonneg _) hw_le1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  linarith

/-- Prefix log-weighted Halász bound for `μ · χ` under RH (exported for partial summation). -/
theorem halasz_mu_chi_log_prefix_rh (hRH : RiemannHypothesis) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 16 ∧ 0 < C₁ ∧
      ∀ X : ℝ, 16 ≤ X → ∀ u : ℝ, |u| ≤ X ^ 2 → ∀ Y : ℝ, X ≤ Y → Y ≤ 2 * X →
        ‖∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊,
          (ArithmeticFunction.moebius n : ℂ) * χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)‖ ≤
          C₁ * X * (Real.log X) ^ (1 - c₁) := by
  obtain ⟨c, C_R, hc_pos, hc_le, hC_R, hriesz⟩ := rieszSum_mu_chi_log_bound_rh hRH χ
  set c₁ : ℝ := c ^ 2 / 4
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₁_le : c₁ ≤ 1 / 16 := by dsimp only [c₁]; nlinarith
  refine ⟨c₁, 10 * C_R + 4, hc₁_pos, hc₁_le, by positivity, fun X hX u hu Y hXY hY2X => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX)
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  set η : ℝ := (1 / 4 : ℝ) * (Real.log X) ^ (-c₁)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ 1 / 4 := by
    dsimp only [η]
    have h1 : (Real.log X) ^ (-c₁) ≤ 1 := by
      rw [Real.rpow_neg hlogX_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hc₁_pos.le)
    linarith
  let b : ℕ → ℂ := fun n =>
    (ArithmeticFunction.moebius n : ℂ) * χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)
  have hb_norm : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 3 * X → ‖b n‖ ≤ 2 * Real.log X := fun n hn1 hn3X => by
    dsimp only [b]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1)),
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
    have hre : (-(u : ℂ) * I).re = 0 := by simp
    have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := abs_moebius_le_one' n
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.log X := by
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn3X
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
      have h3 : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
      linarith
    rw [hre, Real.rpow_zero, mul_one]
    calc |(ArithmeticFunction.moebius n : ℝ)| * ‖χ n‖ * Real.log (n : ℝ)
        ≤ 1 * 1 * (2 * Real.log X) :=
          mul_le_mul (mul_le_mul hμ (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one)
            hlog_le (Real.log_nonneg (by exact_mod_cast hn1)) (by positivity)
      _ = 2 * Real.log X := by ring
  have h1ηY : (1 + η) * Y ≤ 3 * X := by nlinarith
  have hun := rieszSum_unsmooth b hY_pos hη_pos
  have hr1 := hriesz X hX u hu ((1 + η) * Y) (by nlinarith) h1ηY
  have hr2 := hriesz X hX u hu Y hXY (by linarith)
  have htail_sum : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊, ‖b n‖ ≤ 4 * X * (Real.log X) ^ (1 - c₁) := by
    have hcard : ((Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊).card : ℝ) ≤ 2 * η * X + 1 := by
      rw [Nat.card_Ioc]
      have hfl1 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have hfl2 : (⌊(1 + η) * Y⌋₊ : ℝ) ≤ (1 + η) * Y := Nat.floor_le (by positivity)
      have hle : ⌊Y⌋₊ ≤ ⌊(1 + η) * Y⌋₊ := Nat.floor_mono (by nlinarith)
      rw [Nat.cast_sub hle]; nlinarith
    have h1_le : (1 : ℝ) ≤ η * X := by
      have hpow : (Real.log X) ^ c₁ ≤ Real.log X := by
        calc (Real.log X) ^ c₁ ≤ (Real.log X) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = Real.log X := Real.rpow_one _
      have h4log_leX : 4 * Real.log X ≤ X := by
        have h16 := Real.log_le_sub_one_of_pos (show 0 < X / 16 by linarith)
        rw [Real.log_div hX_pos.ne' (by norm_num)] at h16
        have hlog16 : Real.log 16 ≤ 4 := by
          have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
        linarith
      dsimp only [η]
      rw [Real.rpow_neg hlogX_pos.le, mul_assoc, ← div_eq_inv_mul,
        show (1 / 4 : ℝ) * (X / (Real.log X) ^ c₁) = X / (4 * (Real.log X) ^ c₁) by ring,
        one_le_div (by positivity)]
      linarith
    calc ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊, ‖b n‖
        ≤ ∑ _n ∈ Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊, (2 * Real.log X) :=
          Finset.sum_le_sum fun n hn => hb_norm n (by have := (Finset.mem_Ioc.mp hn).1; omega)
            (((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hn).2).trans h1ηY)
      _ = ((Finset.Ioc ⌊Y⌋₊ ⌊(1 + η) * Y⌋₊).card : ℝ) * (2 * Real.log X) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * η * X) * (2 * Real.log X) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (3 / 2 : ℝ) * X * ((Real.log X) ^ (1 : ℝ) * (Real.log X) ^ (-c₁)) := by
          dsimp only [η]; rw [Real.rpow_one]; ring
      _ = (3 / 2 : ℝ) * X * (Real.log X) ^ (1 - c₁) := by rw [← Real.rpow_add hlogX_pos]; ring_nf
      _ ≤ 4 * X * (Real.log X) ^ (1 - c₁) := by
          have hnn : 0 ≤ X * (Real.log X) ^ (1 - c₁) := by positivity
          linarith
  have hinv_η : (1 / η) * (Real.log X) ^ (1 - c ^ 2 / 2) = 4 * (Real.log X) ^ (1 - c₁) := by
    dsimp only [η]
    have hpow_ne : (Real.log X) ^ c₁ ≠ 0 := (Real.rpow_pos_of_pos hlogX_pos c₁).ne'
    have h1 : (1 : ℝ) / ((1 / 4 : ℝ) * (Real.log X) ^ (-c₁)) = 4 * (Real.log X) ^ c₁ := by
      rw [Real.rpow_neg hlogX_pos.le]; field_simp [hpow_ne]
    rw [h1, mul_assoc, ← Real.rpow_add hlogX_pos]
    congr 2; dsimp only [c₁]; ring
  have h1η_le : (1 + η) / η ≤ (5 / 4 : ℝ) * (1 / η) := by
    rw [div_eq_mul_inv, show (5 / 4 : ℝ) * (1 / η) = (5 / 4 : ℝ) * η⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hterm1 : ((1 + η) / η) * ‖rieszSum b ((1 + η) * Y)‖ ≤ 5 * C_R * X * (Real.log X) ^ (1 - c₁) := by
    calc ((1 + η) / η) * ‖rieszSum b ((1 + η) * Y)‖
        ≤ ((5 / 4 : ℝ) * (1 / η)) * (C_R * X * (Real.log X) ^ (1 - c ^ 2 / 2)) :=
          mul_le_mul h1η_le hr1 (norm_nonneg _) (by positivity)
      _ = (5 / 4 : ℝ) * C_R * X * ((1 / η) * (Real.log X) ^ (1 - c ^ 2 / 2)) := by ring
      _ = 5 * C_R * X * (Real.log X) ^ (1 - c₁) := by rw [hinv_η]; ring
  have hterm2 : (1 / η) * ‖rieszSum b Y‖ ≤ 4 * C_R * X * (Real.log X) ^ (1 - c₁) := by
    calc (1 / η) * ‖rieszSum b Y‖
        ≤ (1 / η) * (C_R * X * (Real.log X) ^ (1 - c ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hr2 (by positivity)
      _ = C_R * X * ((1 / η) * (Real.log X) ^ (1 - c ^ 2 / 2)) := by ring
      _ = 4 * C_R * X * (Real.log X) ^ (1 - c₁) := by rw [hinv_η]; ring
  have hnn : 0 ≤ C_R * X * (Real.log X) ^ (1 - c₁) := by positivity
  linarith

/-- **Headline Quantitative Halász Decay for `μ · χ` under RH (`halasz_mu_chi_rh`):**
Under `RiemannHypothesis`, for every `q ≥ 1` and `χ : DirichletCharacter ℂ q`, there exist
`c₁, C₁ > 0` such that for all `X ≥ 16` and all `|u| ≤ X²`:
`‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (μ n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ≤ C₁ * X * (Real.log X) ^ (-c₁)`. -/
theorem halasz_mu_chi_rh (hRH : RiemannHypothesis) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
      ∀ X : ℝ, 16 ≤ X → ∀ u : ℝ, |u| ≤ X ^ 2 →
        ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          (ArithmeticFunction.moebius n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ≤
          C₁ * X * (Real.log X) ^ (-c₁) := by
  obtain ⟨c₁, C_p, hc₁_pos, hc₁_le, hC_p, hpref⟩ := halasz_mu_chi_log_prefix_rh hRH χ
  set C₁ : ℝ := 2 * C_p + 2
  refine ⟨c₁, C₁, hc₁_pos, by positivity, fun X hX u hu => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX)
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  let b : ℕ → ℂ := fun n =>
    (ArithmeticFunction.moebius n : ℂ) * χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)
  have hlog_dyad : ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, b n‖ ≤ 2 * C_p * X * (Real.log X) ^ (1 - c₁) := by
    have hsplit : Finset.Ioc 0 ⌊2 * X⌋₊ = Finset.Ioc 0 ⌊X⌋₊ ∪ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ := by
      have hle : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
      ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc 0 ⌊X⌋₊) (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hsub_eq : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, b n =
        (∑ n ∈ Finset.Ioc 0 ⌊2 * X⌋₊, b n) - ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, b n := by
      rw [hsplit, Finset.sum_union hdisj]; ring
    rw [hsub_eq]
    have h1 := hpref X hX u hu (2 * X) (by linarith) le_rfl
    have h2 := hpref X hX u hu X le_rfl (by linarith)
    exact (norm_sub_le _ _).trans (by linarith)
  have hdiff_log : ‖(Real.log X : ℂ) * (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        (ArithmeticFunction.moebius n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I)) -
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, b n‖ ≤ 2 * X := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        ‖(Real.log X : ℂ) * ((ArithmeticFunction.moebius n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I)) - b n‖ ≤ 1 := fun n hn => by
      have hmem := Finset.mem_Ioc.mp hn
      have hn_gt : X < (n : ℝ) := by
        have : (⌊X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmem.1
        linarith [Nat.lt_floor_add_one X]
      have hn_le : (n : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by linarith)).mp hmem.2
      have hrew : (Real.log X : ℂ) * ((ArithmeticFunction.moebius n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I)) - b n =
          (((Real.log X - Real.log (n : ℝ) : ℝ) : ℂ)) *
            ((ArithmeticFunction.moebius n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I)) := by
        dsimp only [b]; push_cast; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
        Complex.norm_intCast, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
      have hre : (-(u : ℂ) * I).re = 0 := by simp
      have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := abs_moebius_le_one' n
      have hldiff : |Real.log X - Real.log (n : ℝ)| ≤ 1 := by
        have h1 : Real.log X ≤ Real.log (n : ℝ) := Real.log_le_log hX_pos hn_gt.le
        have h2 : Real.log (n : ℝ) ≤ Real.log X + 1 := by
          have ha := Real.log_le_log (by linarith) hn_le
          rw [Real.log_mul (by norm_num) hX_pos.ne'] at ha
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          linarith
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      rw [hre, Real.rpow_zero, mul_one]
      have hprod1 : |(ArithmeticFunction.moebius n : ℝ)| * ‖χ n‖ ≤ 1 :=
        (mul_le_mul hμ (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
      exact (mul_le_mul hldiff hprod1 (by positivity) zero_le_one).trans (by norm_num)
    calc ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, _
        ≤ ∑ _n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (1 : ℝ) := Finset.sum_le_sum hpt
      _ = ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 * X := by
          rw [Nat.card_Ioc]
          have hle : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
          rw [Nat.cast_sub hle]
          linarith [Nat.floor_le (by linarith : 0 ≤ 2 * X), Nat.cast_nonneg (α := ℝ) ⌊X⌋₊]
  have hmul_bd : Real.log X * ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        (ArithmeticFunction.moebius n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ≤
      C₁ * X * (Real.log X) ^ (1 - c₁) := by
    have htri : ‖(Real.log X : ℂ) * (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          (ArithmeticFunction.moebius n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I))‖ ≤
        2 * C_p * X * (Real.log X) ^ (1 - c₁) + 2 * X := by
      have := norm_add_le ((Real.log X : ℂ) * (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          (ArithmeticFunction.moebius n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I)) -
        ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, b n) (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, b n)
      rw [sub_add_cancel] at this; linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogX_pos.le] at htri
    have hpow_ge1 : (1 : ℝ) ≤ (Real.log X) ^ (1 - c₁) := Real.one_le_rpow (by linarith) (by linarith)
    have h2X : 2 * X ≤ 2 * X * (Real.log X) ^ (1 - c₁) := le_mul_of_one_le_right (by positivity) hpow_ge1
    dsimp only [C₁]; nlinarith [show 0 ≤ X * (Real.log X) ^ (1 - c₁) by positivity]
  have hdiv := div_le_div_of_nonneg_right hmul_bd hlogX_pos.le
  rw [mul_div_cancel_left₀ _ hlogX_pos.ne'] at hdiv
  have hrhs_eq : C₁ * X * (Real.log X) ^ (1 - c₁) / Real.log X = C₁ * X * (Real.log X) ^ (-c₁) := by
    rw [show (1 - c₁ : ℝ) = 1 + (-c₁) by ring, Real.rpow_add hlogX_pos, Real.rpow_one]
    field_simp [hlogX_pos.ne']
  rwa [hrhs_eq] at hdiv

/-- Non-vacuity witness for `T3D_MR_HalaszMuChi`. -/
example (hRH : RiemannHypothesis) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
      ∀ X : ℝ, 16 ≤ X → ∀ u : ℝ, |u| ≤ X ^ 2 →
        ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          (ArithmeticFunction.moebius n : ℂ) * (1 : DirichletCharacter ℂ 1) n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ≤
          C₁ * X * (Real.log X) ^ (-c₁) :=
  halasz_mu_chi_rh hRH (1 : DirichletCharacter ℂ 1)

end HardGapBarrier1.ShellLowerBound
