/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P3B1_PerronCutoffSum

/-!
# Pure-Mathlib Formalization — Part 3B2: Pointwise Perron Approximation for `shellPoly`

Proves `perron_shellPoly_approx` on `Re s = 5 / 4` directly from `inv_riemannZeta_eq_tsum_moebius`
and `perron_single_cutoff_sum_bound` (Zero `sorry`, zero unformalized analytic assumptions).
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators ArithmeticFunction Topology
open Real Complex MeasureTheory Set Filter
open HardGapBarrier1.ShellLowerBound

noncomputable section

set_option maxHeartbeats 600000 in
/-- **Pointwise Perron Approximation of `shellPoly X₁ (2 * X₁) t` on `Re s = 5 / 4`:**
Uniformly for `X₁ ≥ 2`, `T₀ ≥ 4`, `T₁ ∈ [T₀/2, 3/4 * T₀]`, `T₂ ∈ [9/4 * T₀, 5/2 * T₀]`, `t ∈ [T₀, 2 T₀]`,
`‖shellPoly X₁ (2 X₁) t - (1 / (2π)) ∫_{T₁}^{T₂} ζ(5/4 + i u)⁻¹ psiSharp X₁ (2 X₁) t (5/4 + i u) du‖`
`≤ 11000 * (X₁^{3/4} / T₀ + (1 + log T₀) / √X₁)`. -/
theorem perron_shellPoly_approx {X₁ T₀ T₁ T₂ t : ℝ} (hX₁ : 2 ≤ X₁) (hT₀ : 4 ≤ T₀)
    (hT₁_lo : T₀ / 2 ≤ T₁) (hT₁_hi : T₁ ≤ 3 / 4 * T₀)
    (hT₂_lo : 9 / 4 * T₀ ≤ T₂) (hT₂_hi : T₂ ≤ 5 / 2 * T₀)
    (ht₁ : T₀ ≤ t) (ht₂ : t ≤ 2 * T₀) :
    ‖shellPoly X₁ (2 * X₁) t -
      (1 / (2 * Real.pi) : ℂ) *
        ∫ u in T₁..T₂, (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          psiSharp X₁ (2 * X₁) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      11000 * (X₁ ^ (3 / 4 : ℝ) / T₀ + (1 + Real.log T₀) / Real.sqrt X₁) := by
  have hX₁_pos : 0 < X₁ := by linarith
  have hT_pos : 0 < T₀ := by linarith
  have hT₁₂ : T₁ ≤ T₂ := by linarith
  set H₁ : ℝ := t - T₁
  set H₂ : ℝ := T₂ - t
  have hH₁ : T₀ / 4 ≤ H₁ := by dsimp only [H₁]; linarith
  have hH₂ : T₀ / 4 ≤ H₂ := by dsimp only [H₂]; linarith
  have hHsum : H₁ + H₂ ≤ 2 * T₀ := by dsimp only [H₁, H₂]; linarith
  -- Expand `(ζ(5/4 + iu))⁻¹ * psiSharp` as a uniformly convergent `tsum` and swap `∫` and `∑'`!
  let term : ℕ → ℝ → ℂ := fun n u =>
    (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
      psiSharp X₁ (2 * X₁) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)
  have hterm_eq : ∀ u : ℝ,
      (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
        psiSharp X₁ (2 * X₁) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) = ∑' n : ℕ, term n u := fun u => by
    rw [inv_riemannZeta_eq_tsum_moebius (by simp; norm_num), ← tsum_mul_right]
  have hpsi_bd : ∀ u : ℝ, ‖psiSharp X₁ (2 * X₁) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      (2 * X₁) ^ (3 / 4 : ℝ) * Real.log 2 := fun u => by
    have h := norm_psiSharp_le_length (t := t) hX₁_pos (by linarith : X₁ ≤ 2 * X₁) ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)
    have hre : ((5 / 4 : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2 = 3 / 4 := by simp; norm_num
    rw [hre, show 2 * X₁ / X₁ = 2 by field_simp [hX₁_pos.ne'],
        max_eq_right (Real.rpow_le_rpow hX₁_pos.le (by linarith) (by norm_num))] at h
    exact h
  have hterm_cont : ∀ n : ℕ, Continuous (term n) := fun n => by
    have hcp : Continuous (fun u : ℝ => (n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I))) := by
      rcases eq_or_ne n 0 with rfl | hn
      · refine (continuous_const (y := (0 : ℂ))).congr fun u => ?_
        symm; exact Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this)
      · have hrew : (fun u : ℝ => (n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I))) =
            fun u : ℝ => Complex.exp (Complex.log (n : ℂ) * (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I))) := by
          ext u; rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
        rw [hrew]; fun_prop
    have hpsi_c : Continuous (fun u : ℝ => psiSharp X₁ (2 * X₁) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) :=
      (differentiable_psiSharp X₁ (2 * X₁) t).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    exact (continuous_const.mul hcp).mul hpsi_c
  have hterm_norm : ∀ (n : ℕ) (u : ℝ),
      ‖term n u‖ ≤ ((2 * X₁) ^ (3 / 4 : ℝ) * Real.log 2) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := fun n u => by
    dsimp only [term]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := norm_moebius_le_one n
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hre : (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)).re = -(5 / 4 : ℝ) := by simp
    rw [hre, Real.rpow_neg hn_pos.le]
    calc ‖(ArithmeticFunction.moebius n : ℂ)‖ * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ‖psiSharp _ _ _ _‖
        ≤ 1 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ((2 * X₁) ^ (3 / 4 : ℝ) * Real.log 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hμ (by positivity)) (hpsi_bd u) (norm_nonneg _) (by positivity)
      _ = ((2 * X₁) ^ (3 / 4 : ℝ) * Real.log 2) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by ring
  have hswap : ∫ u in T₁..T₂, (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
        psiSharp X₁ (2 * X₁) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) =
      ∑' n : ℕ, ∫ u in T₁..T₂, term n u := by
    simp_rw [hterm_eq, intervalIntegral.integral_of_le hT₁₂]
    refine MeasureTheory.integral_tsum (fun n => (hterm_cont n).aestronglyMeasurable) ?_
    set M_c : ℝ := ((2 * X₁) ^ (3 / 4 : ℝ) * Real.log 2) * (T₂ - T₁)
    have hlint : ∀ n : ℕ, ∫⁻ u in Ioc T₁ T₂, ‖term n u‖ₑ ≤
        ENNReal.ofReal (M_c * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) := fun n => by
      have h1 : ∫⁻ u in Ioc T₁ T₂, ‖term n u‖ₑ ≤
          ∫⁻ _u in Ioc T₁ T₂, ENNReal.ofReal (((2 * X₁) ^ (3 / 4 : ℝ) * Real.log 2) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
        MeasureTheory.lintegral_mono fun u => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hterm_norm n u)
      rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc,
          ← ENNReal.ofReal_mul (by positivity)] at h1
      simpa [M_c, mul_comm, mul_left_comm, mul_assoc] using h1
    exact ne_of_lt <| calc ∑' n : ℕ, ∫⁻ u in Ioc T₁ T₂, ‖term n u‖ₑ
        ≤ ∑' n : ℕ, ENNReal.ofReal (M_c * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) := tsum_le_tsum hlint
      _ = ENNReal.ofReal (∑' n : ℕ, M_c * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_nat_rpow_inv_five_fourths.mul_left _)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- Rewrite each `∫_{T₁}^{T₂} term n u` in terms of `I_n(2 X₁) - I_n(X₁)`
  let J : ℝ → ℕ → ℂ := fun X n =>
    (1 / (2 * Real.pi) : ℂ) *
      ∫ v in (-H₁)..H₂, ((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (v : ℂ) * Complex.I) /
        ((3 / 4 : ℂ) + (v : ℂ) * Complex.I)
  have hterm_int : ∀ n : ℕ, (1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂, term n u =
      if n = 0 then 0
      else (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (n : ℂ) ^ (-(Complex.I * (t : ℂ))) * (J (2 * X₁) n - J X₁ n) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [term]
    simp only [hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsplit_u : ∀ u : ℝ, term n u =
        (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) *
          ((((2 * X₁ / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I) /
              ((3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I)) -
           (((X₁ / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I) /
              ((3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I))) := fun u => by
      dsimp only [term]
      have hw : ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I =
          (3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hw_ne : ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) - (1 / 2 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
        rw [hw]; intro h; have := congrArg Complex.re h; simp at this
      rw [psiSharp_eq_div hX₁_pos (by linarith) hw_ne, hw, sub_div]
      have hcp : ∀ {X : ℝ}, 0 < X →
          (n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
            (X : ℂ) ^ ((3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I) =
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) *
            ((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I) := fun {X} hX => by
        have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
        have hdiv : ((X / (n : ℝ) : ℝ) : ℂ) = (X : ℂ) / (n : ℂ) := by push_cast; rfl
        have hlogn : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
        rw [hdiv, Complex.cpow_def_of_ne_zero (div_ne_zero hXc hnc),
            Complex.cpow_def_of_ne_zero hnc, Complex.cpow_def_of_ne_zero hnc,
            Complex.cpow_def_of_ne_zero hXc,
            Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp,
            ← Complex.ofReal_log hX.le, hlogn,
            show Complex.log ((X : ℂ) / (n : ℂ)) = (Real.log (X / (n : ℝ)) : ℂ) by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_log (by positivity)],
            Real.log_div hX.ne' hn_pos.ne', Complex.ofReal_sub,
            ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [mul_assoc, mul_sub, mul_div_assoc', mul_div_assoc', hcp (by linarith), hcp hX₁_pos]
      ring
    simp_rw [hsplit_u, intervalIntegral.integral_const_mul]
    have hcont_J : ∀ {X : ℝ}, 0 < X →
        Continuous (fun v : ℝ => ((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (v : ℂ) * Complex.I) /
          ((3 / 4 : ℂ) + (v : ℂ) * Complex.I)) := fun {X} hX => by
      have hnum : Continuous (fun v : ℝ => ((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (v : ℂ) * Complex.I)) := by
        have hrew : (fun v : ℝ => ((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (v : ℂ) * Complex.I)) =
            fun v : ℝ => Complex.exp ((Real.log (X / (n : ℝ)) : ℂ) * ((3 / 4 : ℂ) + (v : ℂ) * Complex.I)) := by
          ext v; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hX hn_pos).ne'),
              ← Complex.ofReal_log (div_pos hX hn_pos).le]
        rw [hrew]; fun_prop
      exact hnum.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun v h => by have := congrArg Complex.re h; simp at this
    have hint_shift : ∀ {X : ℝ}, 0 < X →
        IntervalIntegrable (fun u : ℝ => ((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I) /
          ((3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I)) volume T₁ T₂ := fun {X} hX =>
      ((hcont_J hX).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    have hshift : ∀ {X : ℝ}, 0 < X →
        ∫ u in T₁..T₂, ((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I) /
            ((3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * Complex.I) =
        ∫ v in (-H₁)..H₂, ((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (v : ℂ) * Complex.I) /
            ((3 / 4 : ℂ) + (v : ℂ) * Complex.I) := fun {X} hX => by
      have h := intervalIntegral.integral_comp_sub_right
        (f := fun v : ℝ => ((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (v : ℂ) * Complex.I) /
          ((3 / 4 : ℂ) + (v : ℂ) * Complex.I)) (a := T₁) (b := T₂) t
      simpa [H₁, H₂, neg_sub] using h
    rw [intervalIntegral.integral_sub (hint_shift (by linarith)) (hint_shift hX₁_pos),
        hshift (by linarith), hshift hX₁_pos]
    dsimp only [J]; ring
  -- Express `shellPoly` as a `tsum` over `n : ℕ` using `(if n ≤ 2 X₁ then 1 else 0) - (if n ≤ X₁ then 1 else 0)`!
  have hshell_tsum : shellPoly X₁ (2 * X₁) t =
      ∑' n : ℕ, if n = 0 then (0 : ℂ)
        else (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) *
          ((if (n : ℝ) ≤ 2 * X₁ then (1 : ℂ) else 0) - (if (n : ℝ) ≤ X₁ then (1 : ℂ) else 0)) := by
    rw [tsum_eq_sum (s := Finset.Ioc ⌊X₁⌋₊ ⌊2 * X₁⌋₊)]
    · unfold shellPoly
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ioc] at hn
      have hn0 : n ≠ 0 := by omega
      have hle2 : (n : ℝ) ≤ 2 * X₁ := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by positivity))
      have hgt1 : ¬((n : ℝ) ≤ X₁) := by
        intro h; have := Nat.le_floor h; omega
      simp [hn0, hle2, hgt1]
    · intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
      simp only [hn0, ↓reduceIte]
      rcases hn with h1 | h2
      · have hle1 : (n : ℝ) ≤ X₁ := le_trans (by exact_mod_cast h1) (Nat.floor_le hX₁_pos.le)
        have hle2 : (n : ℝ) ≤ 2 * X₁ := by linarith
        simp [hle1, hle2]
      · have hgt2 : ¬((n : ℝ) ≤ 2 * X₁) := fun h => by have := Nat.le_floor h; omega
        have hgt1 : ¬((n : ℝ) ≤ X₁) := fun h => hgt2 (by linarith)
        simp [hgt1, hgt2]
  -- Combine both `tsum`s via triangle inequality and `perron_single_cutoff_sum_bound`!
  obtain ⟨hsum1, hbd1⟩ := perron_single_cutoff_sum_bound hX₁ hT₀ hH₁ hH₂ hHsum
  obtain ⟨hsum2, hbd2⟩ := perron_single_cutoff_sum_bound (by linarith : 2 ≤ 2 * X₁) hT₀ hH₁ hH₂ hHsum
  have hrew_diff : shellPoly X₁ (2 * X₁) t -
      (1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂, (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
        psiSharp X₁ (2 * X₁) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ)
        else (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) *
          (((if (n : ℝ) ≤ 2 * X₁ then (1 : ℂ) else 0) - J (2 * X₁) n) -
           ((if (n : ℝ) ≤ X₁ then (1 : ℂ) else 0) - J X₁ n)) := by
    rw [hswap, ← tsum_mul_left, hshell_tsum]
    simp_rw [hterm_int]
    have hsum_A : Summable (fun n : ℕ => if n = 0 then (0 : ℂ)
        else (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) *
          ((if (n : ℝ) ≤ 2 * X₁ then (1 : ℂ) else 0) - (if (n : ℝ) ≤ X₁ then (1 : ℂ) else 0))) := by
      refine summable_of_ne_finset_zero (s := Finset.Ioc ⌊X₁⌋₊ ⌊2 * X₁⌋₊) fun n hn => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
      simp only [hn0, ↓reduceIte]
      rcases hn with h1 | h2
      · have hle1 : (n : ℝ) ≤ X₁ := le_trans (by exact_mod_cast h1) (Nat.floor_le hX₁_pos.le)
        simp [hle1, show (n : ℝ) ≤ 2 * X₁ by linarith]
      · have hgt2 : ¬((n : ℝ) ≤ 2 * X₁) := fun h => by have := Nat.le_floor h; omega
        simp [hgt2, show ¬((n : ℝ) ≤ X₁) from fun h => hgt2 (by linarith)]
    have hsum_B : Summable (fun n : ℕ => if n = 0 then (0 : ℂ)
        else (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) * (J (2 * X₁) n - J X₁ n)) := by
      have hdom : Summable (fun n : ℕ => ((2 * X₁) ^ (3 / 4 : ℝ) * Real.log 2 * (T₂ - T₁) / (2 * Real.pi)) *
          ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) := summable_nat_rpow_inv_five_fourths.mul_left _
      refine Summable.of_norm_bounded hdom fun n => ?_
      rw [← hterm_int n, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := T₁) (b := T₂)
        (f := term n) (C := ((2 * X₁) ^ (3 / 4 : ℝ) * Real.log 2) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹)
        (fun u _ => hterm_norm n u)
      rw [abs_of_nonneg (sub_nonneg.mpr hT₁₂)] at hni
      calc (1 / (2 * Real.pi)) * ‖∫ u in T₁..T₂, term n u‖
          ≤ (1 / (2 * Real.pi)) * (((2 * X₁) ^ (3 / 4 : ℝ) * Real.log 2) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * (T₂ - T₁)) :=
            mul_le_mul_of_nonneg_left hni (by positivity)
        _ = _ := by ring
    rw [← Summable.tsum_sub hsum_A hsum_B]
    refine tsum_congr fun n => ?_
    split_ifs <;> ring
  rw [hrew_diff]
  have hnorm_le : ∀ n : ℕ,
      ‖if n = 0 then (0 : ℂ)
        else (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) *
          (((if (n : ℝ) ≤ 2 * X₁ then (1 : ℂ) else 0) - J (2 * X₁) n) -
           ((if (n : ℝ) ≤ X₁ then (1 : ℂ) else 0) - J X₁ n))‖ ≤
      (if n = 0 then 0 else (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖J (2 * X₁) n - (if (n : ℝ) ≤ 2 * X₁ then (1 : ℂ) else 0)‖) +
      (if n = 0 then 0 else (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖J X₁ n - (if (n : ℝ) ≤ X₁ then (1 : ℂ) else 0)‖) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := norm_moebius_le_one n
    have hcp1 : ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simp
    rw [norm_mul, norm_mul, norm_mul, hcp1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    calc ‖(ArithmeticFunction.moebius n : ℂ)‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖_ - _‖
        ≤ 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (‖(if (n : ℝ) ≤ 2 * X₁ then (1 : ℂ) else 0) - J (2 * X₁) n‖ +
             ‖(if (n : ℝ) ≤ X₁ then (1 : ℂ) else 0) - J X₁ n‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hμ (Real.rpow_nonneg hn_pos.le _))
            (norm_sub_le _ _) (norm_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖J (2 * X₁) n - (if (n : ℝ) ≤ 2 * X₁ then (1 : ℂ) else 0)‖ +
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖J X₁ n - (if (n : ℝ) ≤ X₁ then (1 : ℂ) else 0)‖ := by
          rw [one_mul, norm_sub_rev (if (n : ℝ) ≤ 2 * X₁ then (1 : ℂ) else 0),
              norm_sub_rev (if (n : ℝ) ≤ X₁ then (1 : ℂ) else 0)]; ring
  let E1 : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) ^ (-(1 / 2 : ℝ)) *
    ‖J X₁ n - (if (n : ℝ) ≤ X₁ then (1 : ℂ) else 0)‖
  let E2 : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) ^ (-(1 / 2 : ℝ)) *
    ‖J (2 * X₁) n - (if (n : ℝ) ≤ 2 * X₁ then (1 : ℂ) else 0)‖
  have hsum1' : Summable E1 := hsum1
  have hsum2' : Summable E2 := hsum2
  have hbd1' : ∑' n : ℕ, E1 n ≤ 3500 * (X₁ ^ (3 / 4 : ℝ) / T₀ + (1 + Real.log T₀) / Real.sqrt X₁) := hbd1
  have hbd2' : ∑' n : ℕ, E2 n ≤ 3500 * ((2 * X₁) ^ (3 / 4 : ℝ) / T₀ + (1 + Real.log T₀) / Real.sqrt (2 * X₁)) := hbd2
  have hnorm_le' : ∀ n : ℕ,
      ‖if n = 0 then (0 : ℂ)
        else (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) *
          (((if (n : ℝ) ≤ 2 * X₁ then (1 : ℂ) else 0) - J (2 * X₁) n) -
           ((if (n : ℝ) ≤ X₁ then (1 : ℂ) else 0) - J X₁ n))‖ ≤ E2 n + E1 n := hnorm_le
  have hsum_norm : Summable (fun n : ℕ =>
      ‖if n = 0 then (0 : ℂ)
        else (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) *
          (((if (n : ℝ) ≤ 2 * X₁ then (1 : ℂ) else 0) - J (2 * X₁) n) -
           ((if (n : ℝ) ≤ X₁ then (1 : ℂ) else 0) - J X₁ n))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le' (hsum2'.add hsum1')
  have h2X_pow : (2 * X₁) ^ (3 / 4 : ℝ) ≤ 2 * X₁ ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hX₁_pos.le]
    have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX₁_pos.le _)
  have h2X_sqrt : 1 / Real.sqrt (2 * X₁) ≤ 1 / Real.sqrt X₁ :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hX₁_pos) (Real.sqrt_le_sqrt (by linarith))
  have hlogT_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
  calc ‖∑' n : ℕ, _‖ ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (E2 n + E1 n) := Summable.tsum_le_tsum hnorm_le' hsum_norm (hsum2'.add hsum1')
    _ = (∑' n : ℕ, E2 n) + (∑' n : ℕ, E1 n) := Summable.tsum_add hsum2' hsum1'
    _ ≤ 3500 * ((2 * X₁) ^ (3 / 4 : ℝ) / T₀ + (1 + Real.log T₀) / Real.sqrt (2 * X₁)) +
        3500 * (X₁ ^ (3 / 4 : ℝ) / T₀ + (1 + Real.log T₀) / Real.sqrt X₁) := add_le_add hbd2' hbd1'
    _ ≤ 11000 * (X₁ ^ (3 / 4 : ℝ) / T₀ + (1 + Real.log T₀) / Real.sqrt X₁) := by
        have h1 : (2 * X₁) ^ (3 / 4 : ℝ) / T₀ ≤ 2 * (X₁ ^ (3 / 4 : ℝ) / T₀) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2X_pow hT_pos.le
        have h2 : (1 + Real.log T₀) / Real.sqrt (2 * X₁) ≤ (1 + Real.log T₀) / Real.sqrt X₁ := by
          rw [div_eq_mul_one_div (1 + Real.log T₀), div_eq_mul_one_div (1 + Real.log T₀)]
          exact mul_le_mul_of_nonneg_left h2X_sqrt (by positivity)
        have hnn1 : 0 ≤ X₁ ^ (3 / 4 : ℝ) / T₀ := by positivity
        have hnn2 : 0 ≤ (1 + Real.log T₀) / Real.sqrt X₁ := by positivity
        linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `perron_shellPoly_approx` instantiates at `X₁ = 10`, `T₀ = 20`,
`T₁ = 12`, `T₂ = 48`, `t = 25`. -/
example :
    ‖shellPoly 10 (2 * 10) 25 -
      (1 / (2 * Real.pi) : ℂ) *
        ∫ u in (12 : ℝ)..48, (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          psiSharp 10 (2 * 10) 25 ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      11000 * ((10 : ℝ) ^ (3 / 4 : ℝ) / 20 + (1 + Real.log 20) / Real.sqrt 10) :=
  perron_shellPoly_approx (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end BallotBessel.ShellBase

