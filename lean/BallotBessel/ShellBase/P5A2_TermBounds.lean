/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P2B_SubMicroscopicINeg
import BallotBessel.ShellBase.P3B2_PerronShellApprox
import BallotBessel.ShellBase.P3C2_BoundedPlancherel
import BallotBessel.ShellBase.P4B_MicroStripAnnihilation
import BallotBessel.ShellBase.P5A1_CapHeightsAndHelpers

/-!
# Pure-Mathlib Formalization — Part 5A2: Term-by-Term `L²` Bounds for Cauchy–Pompeiu Collapse

Proves (100% pure-Mathlib, zero `sorry`, zero unformalized analytic assumptions):
1. `inv_zeta_sq_integral_on_T1_T2`: two-window `I_neg` tiling on `[T₁, T₂] ⊆ [5/8 T₀, 5/2 T₀]`.
2. `norm_inv_zeta_left_eq`, `norm_chiFE_sq_div_zeta_left_eq`: exact functional-equation reflection
   at `Re s = 1/2 - α`.
3. `edge_R2_l2`, `edge_L1_l2`, `edge_L2_l2`: `L²` averages on the right and left vertical edges.
4. `horizontal_cap_pointwise_bound`: uniform pointwise bound on horizontal `E_gap` caps across
   `σ ∈ [1/4, 5/4] \ {1/2}` (splitting at `σ = 1/2` so `X₁^{-α}` cancels `(T₀/(2π))^{+α}`).
   (The left/right `∂̄`-bulk `L²` bounds `bulk_left_l2` and `bulk_right_l2` live in `P5A3_BulkBounds.lean`.)
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators Topology ComplexConjugate
open Real Complex MeasureTheory Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1

noncomputable section

/-! ## 1. Two-Window `I_neg` Tiling & Functional-Equation Reflection -/

/-- Exact reflection identity on `Re s = 1/2 - α` (`u ≠ 0`):
`‖ζ(1/2 - α + i u)⁻¹‖ = ‖χ(1/2 - α + i u)‖⁻¹ * ‖ζ(1/2 + α + i u)⁻¹‖`. -/
lemma norm_inv_zeta_left_eq {α u : ℝ} (hu : u ≠ 0) :
    ‖(riemannZeta (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ =
      ‖chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ *
      ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ := by
  set s : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I
  have him : s.im ≠ 0 := by simp [s, hu]
  have h1s : 1 - s = conj (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [s]; ring
    · simp [s]
  rw [zeta_eq_chiFE_mul him, h1s, _root_.riemannZeta_conj, norm_inv, norm_mul, Complex.norm_conj,
      mul_inv, norm_inv]

/-- Exact reflection identity for `χ² / ζ` on `Re s = 1/2 - α` (`u ≠ 0`, `α ∈ (0, 1/4]`):
`‖χ(1/2 - α + i u)² / ζ(1/2 - α + i u)‖ = ‖χ(1/2 - α + i u)‖ * ‖ζ(1/2 + α + i u)⁻¹‖`. -/
lemma norm_chiFE_sq_div_zeta_left_eq {α u : ℝ} (hα1 : -(1 / 4 : ℝ) ≤ -α) (hα2 : -α ≤ 3 / 4)
    (hu : 12 ≤ u) :
    ‖chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
        riemannZeta (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ =
      ‖chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
      ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ := by
  set s : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I
  have hχ_pos : 0 < ‖chiFE s‖ := by
    have h := (norm_chiFE_bounds (α := -α) (u := u) hα1 hα2 hu).1
    have hrew : ((1 / 2 + -α : ℝ) : ℂ) + (u : ℂ) * Complex.I = s := by
      apply Complex.ext
      · simp [s]; ring
      · simp [s]
    rw [hrew] at h
    exact lt_of_lt_of_le (by positivity) h
  rw [div_eq_mul_inv, norm_mul, norm_pow, norm_inv_zeta_left_eq (by linarith)]
  dsimp only [s] at hχ_pos ⊢
  rw [sq, mul_assoc, ← mul_assoc ‖chiFE _‖ ‖chiFE _‖⁻¹, mul_inv_cancel₀ hχ_pos.ne', one_mul]

/-- Tiling `[T₁, T₂] ⊆ [5/8 T₀, 5/2 T₀]` by the two dyadic windows `[5/8 T₀, 5/4 T₀]` and
`[5/4 T₀, 5/2 T₀]` converts `I_neg 1 α` bounds into a uniform `L²` bound on `[T₁, T₂]`. -/
lemma inv_zeta_sq_integral_on_T1_T2 (hRH : RiemannHypothesis)
    {T₀ T₁ T₂ α M : ℝ} (hT₀ : 16 ≤ T₀)
    (hT₁_lo : 5 / 8 * T₀ ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hT₂_hi : T₂ ≤ 5 / 2 * T₀)
    (hα0 : 0 < α) (hM : 0 ≤ M)
    (hI₁ : I_neg 1 α (5 / 8 * T₀) ≤ M) (hI₂ : I_neg 1 α (5 / 4 * T₀) ≤ M) :
    ∫ u in T₁..T₂, ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2 ≤
      2 * T₀ * M := by
  let f : ℝ → ℝ := fun u => ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2
  have hf_eq : ∀ u : ℝ,
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))) = f u := fun u => by
    dsimp only [f]
    rw [norm_inv, inv_pow, show -(2 * (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  have hf_cont : ContinuousOn f (Set.Icc (5 / 8 * T₀) (5 / 2 * T₀)) := by
    have hline : Continuous (fun u : ℝ => ((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hζ : ContinuousOn (fun u : ℝ => riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))
        (Set.Icc (5 / 8 * T₀) (5 / 2 * T₀)) := fun u hu =>
      ContinuousAt.comp_continuousWithinAt (g := riemannZeta)
        (f := fun y : ℝ => ((1 / 2 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt
        hline.continuousWithinAt
    have hne : ∀ u ∈ Set.Icc (5 / 8 * T₀) (5 / 2 * T₀),
        riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun u hu =>
      riemannZeta_ne_zero_off_half hRH (by simp; linarith) (by simp; linarith) (by simp; linarith [hu.1])
    exact ((hζ.inv₀ hne).norm).pow 2
  have hsub : ∫ u in T₁..T₂, f u ≤ ∫ u in (5 / 8 * T₀)..(5 / 2 * T₀), f u := by
    rw [intervalIntegral.integral_of_le hT₁₂, intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_mono_set
      (hf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun u hu => ⟨lt_of_le_of_lt hT₁_lo hu.1, hu.2.trans hT₂_hi⟩)
  have hsplit : ∫ u in (5 / 8 * T₀)..(5 / 2 * T₀), f u =
      (∫ u in (5 / 8 * T₀)..(5 / 4 * T₀), f u) + (∫ u in (5 / 4 * T₀)..(5 / 2 * T₀), f u) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        (hf_cont.mono fun u (hu : u ∈ Set.Icc (5 / 8 * T₀) (5 / 4 * T₀)) => ⟨hu.1, by linarith [hu.2]⟩).integrableOn_Icc)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        (hf_cont.mono fun u (hu : u ∈ Set.Icc (5 / 4 * T₀) (5 / 2 * T₀)) => ⟨by linarith [hu.1], hu.2⟩).integrableOn_Icc)
  have h1 : ∫ u in (5 / 8 * T₀)..(5 / 4 * T₀), f u ≤ (5 / 8 * T₀) * M := by
    unfold I_neg at hI₁
    rw [show 2 * (5 / 8 * T₀) = 5 / 4 * T₀ by ring] at hI₁
    simp_rw [hf_eq] at hI₁
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hI₁
    linarith
  have h2 : ∫ u in (5 / 4 * T₀)..(5 / 2 * T₀), f u ≤ (5 / 4 * T₀) * M := by
    unfold I_neg at hI₂
    rw [show 2 * (5 / 4 * T₀) = 5 / 2 * T₀ by ring] at hI₂
    simp_rw [hf_eq] at hI₂
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hI₂
    linarith
  calc ∫ u in T₁..T₂, f u ≤ (5 / 8 * T₀) * M + (5 / 4 * T₀) * M := by linarith
    _ ≤ 2 * T₀ * M := by nlinarith

/-! ## 2. Vertical Edge `L²` Bounds (`R2`, `L1`, `L2`) -/

/-- Right vertical edge `F₀ χ² / ζ` at `σ = 5/4` (`β = 3/4`): `L²` average `≪ c₀^{3/2} T₀^{-3/2}`. -/
lemma edge_R2_l2 {c₀ T₀ T₁ T₂ : ℝ} (hc₀ : 2 ≤ c₀) (hT₀ : 32 ≤ T₀)
    (hT₁_lo : 5 / 8 * T₀ ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hT₂_hi : T₂ ≤ 5 / 2 * T₀)
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Set.Icc T₁ T₂)) :
    let X₁ := c₀ * T₀ / (2 * Real.pi)
    (1 / T₀) * ∫ t in T₀..(2 * T₀),
        ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂,
          (F0Phase θ u * (chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
            riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))) *
          psiSharp X₁ (2 * X₁) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp 18 * 1000 * c₀ ^ (3 / 2 : ℝ) * (T₀ / (2 * Real.pi)) ^ (-(3 / 2 : ℝ)) := by
  intro X₁
  have hX₁ : 0 < X₁ := by dsimp only [X₁]; positivity
  have hT_pos : 0 < T₀ := by linarith
  have hT2pi : 0 < T₀ / (2 * Real.pi) := by positivity
  let h : ℝ → ℂ := fun u =>
    F0Phase θ u * (chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
      riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))
  have hh_cont : ContinuousOn h (Set.Icc T₁ T₂) := by
    have hline : Continuous (fun u : ℝ => (5 / 4 : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hχ : ContinuousOn (fun u : ℝ => chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
      ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun y : ℝ => (5 / 4 : ℂ) + (y : ℂ) * Complex.I)
        (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt hline.continuousWithinAt
    have hζ : ContinuousOn (fun u : ℝ => riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
      ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun y : ℝ => (5 / 4 : ℂ) + (y : ℂ) * Complex.I)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
    have hne : ∀ u ∈ Set.Icc T₁ T₂, riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun u _ =>
      riemannZeta_ne_zero_of_one_lt_re (by simp; norm_num)
    exact (continuousOn_F0Phase hθ).mul ((hχ.pow 2).div hζ hne)
  have hpl := gaussian_plancherel_vertical_op_bound (X₁ := X₁) (X₂ := 2 * X₁) (T₀ := T₀)
    (T₁ := T₁) (T₂ := T₂) (β := 3 / 4) hX₁ (by linarith) hT_pos hT₁₂ hh_cont
  have hcast54 : ((1 / 2 + (3 / 4 : ℝ) : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; norm_num
  simp_rw [hcast54] at hpl
  have hmax : max (X₁ ^ (2 * (3 / 4 : ℝ))) ((2 * X₁) ^ (2 * (3 / 4 : ℝ))) ≤
      3 * c₀ ^ (3 / 2 : ℝ) * (T₀ / (2 * Real.pi)) ^ (3 / 2 : ℝ) := by
    have h23 : 2 * (3 / 4 : ℝ) = 3 / 2 := by norm_num
    rw [h23, max_eq_right (Real.rpow_le_rpow hX₁.le (by linarith) (by norm_num))]
    have hXeq : 2 * X₁ = 2 * c₀ * (T₀ / (2 * Real.pi)) := by dsimp only [X₁]; ring
    rw [hXeq, Real.mul_rpow (by positivity) hT2pi.le, Real.mul_rpow (by norm_num) (by linarith)]
    have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (3 / 2 : ℝ)]
    have hnn : 0 ≤ c₀ ^ (3 / 2 : ℝ) * (T₀ / (2 * Real.pi)) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  have hpt : ∀ u ∈ Set.Icc T₁ T₂,
      ‖h u‖ ^ 2 ≤ 25 * Real.exp 16 * 5 * (T₀ / (2 * Real.pi)) ^ (-(3 : ℝ)) := fun u hu => by
    have hu12 : 12 ≤ u := by linarith [hu.1]
    have hχ := (norm_chiFE_bounds (α := 3 / 4) (u := u) (by norm_num) le_rfl hu12).2
    rw [hcast54] at hχ
    have hζ : ‖(riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤ 5 :=
      norm_inv_riemannZeta_le_five (by simp)
    have hnorm_h : ‖h u‖ ≤ 5 * (Real.exp 4 * (u / (2 * Real.pi)) ^ (-(3 / 4 : ℝ))) ^ 2 := by
      dsimp only [h]
      rw [norm_mul, norm_F0Phase, one_mul, div_eq_mul_inv, norm_mul, norm_pow]
      calc ‖chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 * ‖(riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹‖
          ≤ (Real.exp 4 * (u / (2 * Real.pi)) ^ (-(3 / 4 : ℝ))) ^ 2 * 5 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hχ 2) hζ (norm_nonneg _) (by positivity)
        _ = 5 * (Real.exp 4 * (u / (2 * Real.pi)) ^ (-(3 / 4 : ℝ))) ^ 2 := by ring
    have hu_ge : (5 / 8 : ℝ) * (T₀ / (2 * Real.pi)) ≤ u / (2 * Real.pi) := by
      have : 5 / 8 * T₀ ≤ u := hT₁_lo.trans hu.1
      rw [show (5 / 8 : ℝ) * (T₀ / (2 * Real.pi)) = (5 / 8 * T₀) / (2 * Real.pi) by ring]
      exact div_le_div_of_nonneg_right this (by positivity)
    have hpow_le : (u / (2 * Real.pi)) ^ (-(3 : ℝ)) ≤ 5 * (T₀ / (2 * Real.pi)) ^ (-(3 : ℝ)) := by
      have h1 : (u / (2 * Real.pi)) ^ (-(3 : ℝ)) ≤ ((5 / 8 : ℝ) * (T₀ / (2 * Real.pi))) ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge (by norm_num)
      rw [Real.mul_rpow (by norm_num) hT2pi.le] at h1
      have h58 : ((5 / 8 : ℝ) ^ (-(3 : ℝ))) ≤ 5 := by
        rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right h58 (by positivity))
    calc ‖h u‖ ^ 2 ≤ (5 * (Real.exp 4 * (u / (2 * Real.pi)) ^ (-(3 / 4 : ℝ))) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_h 2
      _ = 25 * (Real.exp 4) ^ 4 * ((u / (2 * Real.pi)) ^ (-(3 / 4 : ℝ))) ^ 4 := by ring
      _ = 25 * Real.exp 16 * (u / (2 * Real.pi)) ^ (-(3 : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ 25 * Real.exp 16 * (5 * (T₀ / (2 * Real.pi)) ^ (-(3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = 25 * Real.exp 16 * 5 * (T₀ / (2 * Real.pi)) ^ (-(3 : ℝ)) := by ring
  have hint_h : ∫ u in T₁..T₂, ‖h u‖ ^ 2 ≤ 2 * T₀ * (125 * Real.exp 16 * (T₀ / (2 * Real.pi)) ^ (-(3 : ℝ))) := by
    have h1 : ∫ u in T₁..T₂, ‖h u‖ ^ 2 ≤
        ∫ _u in T₁..T₂, (125 * Real.exp 16 * (T₀ / (2 * Real.pi)) ^ (-(3 : ℝ))) :=
      intervalIntegral.integral_mono_on hT₁₂
        ((hh_cont.norm.pow 2).intervalIntegrable_of_Icc hT₁₂)
        intervalIntegrable_const (fun u hu => (hpt u hu).trans_eq (by ring))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : T₂ - T₁ ≤ 2 * T₀ := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  have hexp_mul : Real.exp 1 * Real.exp 16 = Real.exp 17 := by rw [← Real.exp_add]; norm_num
  have hexp17 : Real.exp 17 ≤ Real.exp 18 := Real.exp_le_exp.mpr (by norm_num)
  have hrpow_comb : (T₀ / (2 * Real.pi)) ^ (3 / 2 : ℝ) * (T₀ / (2 * Real.pi)) ^ (-(3 : ℝ)) =
      (T₀ / (2 * Real.pi)) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hT2pi]; norm_num
  calc (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂, h u * psiSharp X₁ (2 * X₁) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
      ≤ (1 / T₀) * (Real.exp 1 * (3 * c₀ ^ (3 / 2 : ℝ) * (T₀ / (2 * Real.pi)) ^ (3 / 2 : ℝ)) *
          (2 * T₀ * (125 * Real.exp 16 * (T₀ / (2 * Real.pi)) ^ (-(3 : ℝ))))) :=
        mul_le_mul_of_nonneg_left (hpl.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmax (by positivity))
          hint_h (intervalIntegral.integral_nonneg hT₁₂ fun _ _ => sq_nonneg _) (by positivity))) (by positivity)
    _ = 750 * (Real.exp 1 * Real.exp 16) * c₀ ^ (3 / 2 : ℝ) *
          ((T₀ / (2 * Real.pi)) ^ (3 / 2 : ℝ) * (T₀ / (2 * Real.pi)) ^ (-(3 : ℝ))) := by
        field_simp [hT_pos.ne']; ring
    _ = 750 * Real.exp 17 * c₀ ^ (3 / 2 : ℝ) * (T₀ / (2 * Real.pi)) ^ (-(3 / 2 : ℝ)) := by
        rw [hexp_mul, hrpow_comb]
    _ ≤ Real.exp 18 * 1000 * c₀ ^ (3 / 2 : ℝ) * (T₀ / (2 * Real.pi)) ^ (-(3 / 2 : ℝ)) := by
        have hnn : 0 ≤ c₀ ^ (3 / 2 : ℝ) * (T₀ / (2 * Real.pi)) ^ (-(3 / 2 : ℝ)) := by positivity
        nlinarith [Real.exp_pos 17]

/-- Left vertical edge `1 / ζ` at `σ = 1/4` (`β = -1/4`): `L²` average `≪ M * c₀^{-1/2}`. -/
lemma edge_L1_l2 (hRH : RiemannHypothesis) {c₀ T₀ T₁ T₂ M : ℝ} (hc₀ : 2 ≤ c₀) (hT₀ : 32 ≤ T₀)
    (hT₁_lo : 5 / 8 * T₀ ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hT₂_hi : T₂ ≤ 5 / 2 * T₀)
    (hM : 0 ≤ M) (hI₁ : I_neg 1 (1 / 4) (5 / 8 * T₀) ≤ M) (hI₂ : I_neg 1 (1 / 4) (5 / 4 * T₀) ≤ M) :
    let X₁ := c₀ * T₀ / (2 * Real.pi)
    (1 / T₀) * ∫ t in T₀..(2 * T₀),
        ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂,
          (riemannZeta ((1 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          psiSharp X₁ (2 * X₁) t ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      4 * Real.exp 9 * M * c₀ ^ (-(1 / 2 : ℝ)) := by
  intro X₁
  have hX₁ : 0 < X₁ := by dsimp only [X₁]; positivity
  have hT_pos : 0 < T₀ := by linarith
  have hT2pi : 1 ≤ T₀ / (2 * Real.pi) := by
    rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]
  let h : ℝ → ℂ := fun u => (riemannZeta ((1 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹
  have hh_cont : ContinuousOn h (Set.Icc T₁ T₂) := by
    have hline : Continuous (fun u : ℝ => (1 / 4 : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hζ : ContinuousOn (fun u : ℝ => riemannZeta ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
      ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun y : ℝ => (1 / 4 : ℂ) + (y : ℂ) * Complex.I)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
    have hne : ∀ u ∈ Set.Icc T₁ T₂, riemannZeta ((1 / 4 : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun u hu =>
      riemannZeta_ne_zero_off_half hRH (by simp) (by simp) (by simp; linarith [hu.1])
    exact hζ.inv₀ hne
  have hpl := gaussian_plancherel_vertical_op_bound (X₁ := X₁) (X₂ := 2 * X₁) (T₀ := T₀)
    (T₁ := T₁) (T₂ := T₂) (β := -(1 / 4 : ℝ)) hX₁ (by linarith) hT_pos hT₁₂ hh_cont
  have hcast14 : ((1 / 2 + -(1 / 4 : ℝ) : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; norm_num
  have hcast14' : ((1 / 2 - (1 / 4 : ℝ) : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; norm_num
  simp_rw [hcast14] at hpl
  have hmax : max (X₁ ^ (2 * -(1 / 4 : ℝ))) ((2 * X₁) ^ (2 * -(1 / 4 : ℝ))) =
      c₀ ^ (-(1 / 2 : ℝ)) * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) := by
    have h2 : 2 * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [h2, max_eq_left (Real.rpow_le_rpow_of_nonpos hX₁ (by linarith) (by norm_num))]
    dsimp only [X₁]; rw [mul_div_assoc, Real.mul_rpow (by linarith) (by positivity)]
  have hpt : ∀ u ∈ Set.Icc T₁ T₂,
      ‖h u‖ ^ 2 ≤ 2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) *
        ‖(riemannZeta (((1 / 2 + (1 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2 := fun u hu => by
    have hu12 : 12 ≤ u := by linarith [hu.1]
    have hrefl := norm_inv_zeta_left_eq (α := 1 / 4) (u := u) (by linarith)
    rw [hcast14'] at hrefl
    have hχ_lo := (norm_chiFE_bounds (α := -(1 / 4 : ℝ)) (u := u) le_rfl (by norm_num) hu12).1
    rw [hcast14] at hχ_lo
    have hχ_inv : ‖chiFE ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤
        Real.exp 4 * (u / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) := by
      have hpos : 0 < Real.exp (-4) * (u / (2 * Real.pi)) ^ (-(-(1 / 4 : ℝ))) := by positivity
      calc ‖chiFE ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)‖⁻¹
          ≤ (Real.exp (-4) * (u / (2 * Real.pi)) ^ (-(-(1 / 4 : ℝ))))⁻¹ := inv_anti₀ hpos hχ_lo
        _ = Real.exp 4 * (u / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) := by
            rw [mul_inv, ← Real.exp_neg, neg_neg, ← Real.rpow_neg (by positivity), neg_neg]
    have hu_ge : (5 / 8 : ℝ) * (T₀ / (2 * Real.pi)) ≤ u / (2 * Real.pi) := by
      rw [show (5 / 8 : ℝ) * (T₀ / (2 * Real.pi)) = (5 / 8 * T₀) / (2 * Real.pi) by ring]
      exact div_le_div_of_nonneg_right (hT₁_lo.trans hu.1) (by positivity)
    have hpow : (u / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) ≤ 2 * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
      have h58 : (5 / 8 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
        have hsq : ((5 / 8 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 8 / 5 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
        nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 5 / 8 by norm_num) (-(1 / 2 : ℝ))]
      exact h1.trans (mul_le_mul_of_nonneg_right h58 (by positivity))
    dsimp only [h]; rw [hrefl, mul_pow]
    have hχ2 : ‖chiFE ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ^ 2 ≤
        2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) := by
      calc ‖chiFE ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ^ 2
          ≤ (Real.exp 4 * (u / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hχ_inv 2
        _ = Real.exp 8 * (u / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) := by
            rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ 2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) := by nlinarith [Real.exp_pos 8]
    exact mul_le_mul_of_nonneg_right hχ2 (sq_nonneg _)
  have hint_ζ : ContinuousOn (fun u : ℝ => ‖(riemannZeta (((1 / 2 + (1 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2)
      (Set.Icc T₁ T₂) := by
    have hline : Continuous (fun u : ℝ => ((1 / 2 + (1 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hζ : ContinuousOn (fun u : ℝ => riemannZeta (((1 / 2 + (1 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
      ContinuousAt.comp_continuousWithinAt (g := riemannZeta)
        (f := fun y : ℝ => ((1 / 2 + (1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
    exact ((hζ.inv₀ fun u hu => riemannZeta_ne_zero_off_half hRH (by simp; norm_num) (by simp)
      (by simp; linarith [hu.1])).norm).pow 2
  have hint_h : ∫ u in T₁..T₂, ‖h u‖ ^ 2 ≤
      2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * (2 * T₀ * M) := by
    have h1 := intervalIntegral.integral_mono_on hT₁₂
      ((hh_cont.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hT₁₂)
      ((hint_ζ.intervalIntegrable_of_Icc (μ := volume) hT₁₂).const_mul _) hpt
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (inv_zeta_sq_integral_on_T1_T2 hRH (by linarith) hT₁_lo hT₁₂ hT₂_hi (by norm_num) hM hI₁ hI₂)
      (by positivity))
  have hT_le1 : (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    have h1 : (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hT2pi (by norm_num)
    nlinarith [Real.rpow_nonneg (show 0 ≤ T₀ / (2 * Real.pi) by positivity) (-(1 / 2 : ℝ))]
  calc (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂, h u * psiSharp X₁ (2 * X₁) t ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
      ≤ (1 / T₀) * (Real.exp 1 * (c₀ ^ (-(1 / 2 : ℝ)) * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) *
          (2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * (2 * T₀ * M))) :=
        mul_le_mul_of_nonneg_left (hpl.trans (by rw [hmax]; exact mul_le_mul_of_nonneg_left hint_h (by positivity))) (by positivity)
    _ = 4 * (Real.exp 1 * Real.exp 8) * M * c₀ ^ (-(1 / 2 : ℝ)) *
          ((T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) := by
        field_simp [hT_pos.ne']; ring
    _ ≤ 4 * Real.exp 9 * M * c₀ ^ (-(1 / 2 : ℝ)) * 1 := by
        rw [← Real.exp_add, show (1 : ℝ) + 8 = 9 by norm_num]
        exact mul_le_mul_of_nonneg_left hT_le1 (by positivity)
    _ = 4 * Real.exp 9 * M * c₀ ^ (-(1 / 2 : ℝ)) := mul_one _

/-- Left vertical edge `F₀ χ² / ζ` at `σ = 1/4` (`β = -1/4`): `(T₀/(2π))^{-1/2}` and `(T₀/(2π))^{+1/2}`
cancel EXACTLY, giving `L²` average `≪ M * c₀^{-1/2}`! -/
lemma edge_L2_l2 (hRH : RiemannHypothesis) {c₀ T₀ T₁ T₂ M : ℝ} (hc₀ : 2 ≤ c₀) (hT₀ : 32 ≤ T₀)
    (hT₁_lo : 5 / 8 * T₀ ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hT₂_hi : T₂ ≤ 5 / 2 * T₀)
    (hM : 0 ≤ M) (hI₁ : I_neg 1 (1 / 4) (5 / 8 * T₀) ≤ M) (hI₂ : I_neg 1 (1 / 4) (5 / 4 * T₀) ≤ M)
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Set.Icc T₁ T₂)) :
    let X₁ := c₀ * T₀ / (2 * Real.pi)
    (1 / T₀) * ∫ t in T₀..(2 * T₀),
        ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂,
          (F0Phase θ u * (chiFE ((1 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
            riemannZeta ((1 / 4 : ℂ) + (u : ℂ) * Complex.I))) *
          psiSharp X₁ (2 * X₁) t ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      4 * Real.exp 9 * M * c₀ ^ (-(1 / 2 : ℝ)) := by
  intro X₁
  have hX₁ : 0 < X₁ := by dsimp only [X₁]; positivity
  have hT_pos : 0 < T₀ := by linarith
  have hT2pi_pos : 0 < T₀ / (2 * Real.pi) := by positivity
  let h : ℝ → ℂ := fun u =>
    F0Phase θ u * (chiFE ((1 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
      riemannZeta ((1 / 4 : ℂ) + (u : ℂ) * Complex.I))
  have hh_cont : ContinuousOn h (Set.Icc T₁ T₂) := by
    have hline : Continuous (fun u : ℝ => (1 / 4 : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hχ : ContinuousOn (fun u : ℝ => chiFE ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
      ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun y : ℝ => (1 / 4 : ℂ) + (y : ℂ) * Complex.I)
        (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt hline.continuousWithinAt
    have hζ : ContinuousOn (fun u : ℝ => riemannZeta ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
      ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun y : ℝ => (1 / 4 : ℂ) + (y : ℂ) * Complex.I)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
    have hne : ∀ u ∈ Set.Icc T₁ T₂, riemannZeta ((1 / 4 : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun u hu =>
      riemannZeta_ne_zero_off_half hRH (by simp) (by simp) (by simp; linarith [hu.1])
    exact (continuousOn_F0Phase hθ).mul ((hχ.pow 2).div hζ hne)
  have hpl := gaussian_plancherel_vertical_op_bound (X₁ := X₁) (X₂ := 2 * X₁) (T₀ := T₀)
    (T₁ := T₁) (T₂ := T₂) (β := -(1 / 4 : ℝ)) hX₁ (by linarith) hT_pos hT₁₂ hh_cont
  have hcast14 : ((1 / 2 + -(1 / 4 : ℝ) : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; norm_num
  have hcast14' : ((1 / 2 - (1 / 4 : ℝ) : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; norm_num
  simp_rw [hcast14] at hpl
  have hmax : max (X₁ ^ (2 * -(1 / 4 : ℝ))) ((2 * X₁) ^ (2 * -(1 / 4 : ℝ))) =
      c₀ ^ (-(1 / 2 : ℝ)) * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) := by
    have h2 : 2 * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [h2, max_eq_left (Real.rpow_le_rpow_of_nonpos hX₁ (by linarith) (by norm_num))]
    dsimp only [X₁]; rw [mul_div_assoc, Real.mul_rpow (by linarith) hT2pi_pos.le]
  have hpt : ∀ u ∈ Set.Icc T₁ T₂,
      ‖h u‖ ^ 2 ≤ 2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ) *
        ‖(riemannZeta (((1 / 2 + (1 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2 := fun u hu => by
    have hu12 : 12 ≤ u := by linarith [hu.1]
    have hrefl := norm_chiFE_sq_div_zeta_left_eq (α := 1 / 4) (u := u) (by norm_num) (by norm_num) hu12
    rw [hcast14'] at hrefl
    have hχ_hi := (norm_chiFE_bounds (α := -(1 / 4 : ℝ)) (u := u) le_rfl (by norm_num) hu12).2
    rw [hcast14, neg_neg] at hχ_hi
    have hu_le : u / (2 * Real.pi) ≤ (5 / 2 : ℝ) * (T₀ / (2 * Real.pi)) := by
      rw [show (5 / 2 : ℝ) * (T₀ / (2 * Real.pi)) = (5 / 2 * T₀) / (2 * Real.pi) by ring]
      exact div_le_div_of_nonneg_right (hu.2.trans hT₂_hi) (by positivity)
    have hpow : (u / (2 * Real.pi)) ^ (1 / 2 : ℝ) ≤ 2 * (T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hu_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [Real.mul_rpow (by norm_num) hT2pi_pos.le] at h1
      have h52 : (5 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        have hsq : ((5 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 5 / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 5 / 2 by norm_num) (1 / 2 : ℝ)]
      exact h1.trans (mul_le_mul_of_nonneg_right h52 (by positivity))
    dsimp only [h]; rw [norm_mul, norm_F0Phase, one_mul, hrefl, mul_pow]
    have hχ2 : ‖chiFE ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ) := by
      calc ‖chiFE ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
          ≤ (Real.exp 4 * (u / (2 * Real.pi)) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hχ_hi 2
        _ = Real.exp 8 * (u / (2 * Real.pi)) ^ (1 / 2 : ℝ) := by
            rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ 2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ) := by nlinarith [Real.exp_pos 8]
    exact mul_le_mul_of_nonneg_right hχ2 (sq_nonneg _)
  have hint_ζ : ContinuousOn (fun u : ℝ => ‖(riemannZeta (((1 / 2 + (1 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2)
      (Set.Icc T₁ T₂) := by
    have hline : Continuous (fun u : ℝ => ((1 / 2 + (1 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hζ : ContinuousOn (fun u : ℝ => riemannZeta (((1 / 2 + (1 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
      ContinuousAt.comp_continuousWithinAt (g := riemannZeta)
        (f := fun y : ℝ => ((1 / 2 + (1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
    exact ((hζ.inv₀ fun u hu => riemannZeta_ne_zero_off_half hRH (by simp; norm_num) (by simp)
      (by simp; linarith [hu.1])).norm).pow 2
  have hint_h : ∫ u in T₁..T₂, ‖h u‖ ^ 2 ≤
      2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ) * (2 * T₀ * M) := by
    have h1 := intervalIntegral.integral_mono_on hT₁₂
      ((hh_cont.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hT₁₂)
      ((hint_ζ.intervalIntegrable_of_Icc (μ := volume) hT₁₂).const_mul _) hpt
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (inv_zeta_sq_integral_on_T1_T2 hRH (by linarith) hT₁_lo hT₁₂ hT₂_hi (by norm_num) hM hI₁ hI₂)
      (by positivity))
  have hcancel : (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * (T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hT2pi_pos, neg_add_cancel, Real.rpow_zero]
  calc (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂, h u * psiSharp X₁ (2 * X₁) t ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
      ≤ (1 / T₀) * (Real.exp 1 * (c₀ ^ (-(1 / 2 : ℝ)) * (T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) *
          (2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ) * (2 * T₀ * M))) :=
        mul_le_mul_of_nonneg_left (hpl.trans (by rw [hmax]; exact mul_le_mul_of_nonneg_left hint_h (by positivity))) (by positivity)
    _ = 4 * (Real.exp 1 * Real.exp 8) * M * c₀ ^ (-(1 / 2 : ℝ)) *
          ((T₀ / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * (T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ)) := by
        field_simp [hT_pos.ne']; ring
    _ = 4 * Real.exp 9 * M * c₀ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.exp_add, show (1 : ℝ) + 8 = 9 by norm_num, hcancel, mul_one]

/-! ## 3. Horizontal Cap Pointwise Bound -/

set_option maxHeartbeats 600000 in
/-- Uniform pointwise bound on horizontal `E_gap` cap `u` (`|u - t| ≥ T₀/4`, `u ∈ [5/8 T₀, 5/2 T₀]`):
splitting at `σ = 1/2` lets `X₁^{-α}` cancel `(T₀/(2π))^{+α}` on `[1/4, 1/2)` while `(2 X₁)^{3/4} / T₀`
yields `c₀^{3/4} T₀^{-3/16}` on `(1/2, 5/4]`. -/
lemma horizontal_cap_pointwise_bound {c₀ T₀ u t σ : ℝ} {θ : ℝ → ℝ}
    (hc₀ : 2 ≤ c₀) (hT₀ : 32 ≤ T₀)
    (hu_lo : 5 / 8 * T₀ ≤ u) (hu_hi : u ≤ 5 / 2 * T₀)
    (hdist : T₀ / 4 ≤ |u - t|) (hσ1 : 1 / 4 ≤ σ) (hσ2 : σ ≤ 5 / 4)
    (hζ_bd : ∀ α : ℝ, 0 ≤ α → α ≤ 3 / 4 →
      ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤ (5 / 4 * T₀) ^ (1 / 16 : ℝ)) :
    let X₁ := c₀ * T₀ / (2 * Real.pi)
    ‖cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      40 * Real.exp 8 * c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(3 / 16 : ℝ)) := by
  intro X₁
  have hT_pos : 0 < T₀ := by linarith
  have hu12 : 12 ≤ u := by linarith
  have hT2pi_ge1 : 1 ≤ T₀ / (2 * Real.pi) := by
    rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]
  have hu2pi_ge1 : 1 ≤ u / (2 * Real.pi) := by
    rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]
  have hX₁_ge2 : 2 ≤ X₁ := by
    dsimp only [X₁]; rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  have hX₁_pos : 0 < X₁ := by linarith
  have hne : ((σ : ℂ) + (u : ℂ) * Complex.I).im ≠ t := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re]
    intro h; rw [h, sub_self, abs_zero] at hdist; linarith
  have hψ := norm_psiSharp_le_div hX₁_pos (by linarith : 0 < 2 * X₁) hne
  have hre_s : ((σ : ℂ) + (u : ℂ) * Complex.I).re = σ := by simp
  have him_s : ((σ : ℂ) + (u : ℂ) * Complex.I).im = u := by simp
  rw [hre_s, him_s] at hψ
  have hT54 : (5 / 4 * T₀) ^ (1 / 16 : ℝ) ≤ 2 * T₀ ^ (1 / 16 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hT_pos.le]
    have h1 : (5 / 4 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 := by
      calc (5 / 4 : ℝ) ^ (1 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  unfold cpIntegrand
  rw [norm_mul]
  by_cases hσ_ge : 1 / 2 ≤ σ
  · -- Right half `σ = 1/2 + α`, `α ∈ [0, 3/4]`
    set α : ℝ := σ - 1 / 2
    have hα0 : 0 ≤ α := by dsimp only [α]; linarith
    have hα34 : α ≤ 3 / 4 := by dsimp only [α]; linarith
    have hs_eq : (σ : ℂ) + (u : ℂ) * Complex.I = ((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [α]
      · simp
    have hχ := (norm_chiFE_bounds (α := α) (u := u) (by linarith) hα34 hu12).2
    have hu_le1 : (u / (2 * Real.pi)) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hu2pi_ge1 (by linarith)
    have hχ_le : ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ Real.exp 4 := by
      rw [hs_eq]; exact hχ.trans (by nlinarith [Real.exp_pos 4])
    have hnum : ‖1 - F0Phase θ u * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2‖ ≤ 2 * Real.exp 8 := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖F0Phase θ u * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2‖ := norm_sub_le _ _
        _ = 1 + ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by rw [norm_one, norm_mul, norm_F0Phase, one_mul, norm_pow]
        _ ≤ 1 + (Real.exp 4) ^ 2 := by linarith [pow_le_pow_left₀ (norm_nonneg _) hχ_le 2]
        _ = 1 + Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2 * Real.exp 8 := by linarith [Real.one_le_exp (show (0 : ℝ) ≤ 8 by norm_num)]
    have hζ : ‖(riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤ 2 * T₀ ^ (1 / 16 : ℝ) := by
      rw [hs_eq]; exact (hζ_bd α hα0 hα34).trans hT54
    have hψ_bd : ‖psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        8 * c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 / 4 : ℝ)) := by
      have h2X_le : (2 * X₁) ^ α ≤ c₀ ^ (3 / 4 : ℝ) * T₀ ^ (3 / 4 : ℝ) := by
        have h1 : (2 * X₁) ^ α ≤ (2 * X₁) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hα34
        have h2X : 2 * X₁ ≤ c₀ * T₀ := by
          dsimp only [X₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_gt_three, mul_pos (show 0 < c₀ by linarith) hT_pos]
        exact h1.trans ((Real.rpow_le_rpow (by positivity) h2X (by norm_num)).trans_eq
          (Real.mul_rpow (by linarith) hT_pos.le))
      have hX_le : X₁ ^ α ≤ c₀ ^ (3 / 4 : ℝ) * T₀ ^ (3 / 4 : ℝ) :=
        (Real.rpow_le_rpow hX₁_pos.le (by linarith) hα0).trans h2X_le
      calc ‖psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖
          ≤ ((2 * X₁) ^ α + X₁ ^ α) / |u - t| := hψ
        _ ≤ (2 * (c₀ ^ (3 / 4 : ℝ) * T₀ ^ (3 / 4 : ℝ))) / (T₀ / 4) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hdist
        _ = 8 * c₀ ^ (3 / 4 : ℝ) * (T₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 : ℝ))) := by
            rw [Real.rpow_neg_one]; field_simp [hT_pos.ne']; ring
        _ = 8 * c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hT_pos]; norm_num
    have hfac : ‖(1 - F0Phase θ ((σ : ℂ) + (u : ℂ) * Complex.I).im *
          chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2) / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        4 * Real.exp 8 * T₀ ^ (1 / 16 : ℝ) := by
      rw [him_s, div_eq_mul_inv, norm_mul]
      calc _ ≤ (2 * Real.exp 8) * (2 * T₀ ^ (1 / 16 : ℝ)) :=
            mul_le_mul hnum hζ (norm_nonneg _) (by positivity)
        _ = 4 * Real.exp 8 * T₀ ^ (1 / 16 : ℝ) := by ring
    calc _ ≤ (4 * Real.exp 8 * T₀ ^ (1 / 16 : ℝ)) * (8 * c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul hfac hψ_bd (norm_nonneg _) (by positivity)
      _ = 32 * Real.exp 8 * c₀ ^ (3 / 4 : ℝ) * (T₀ ^ (1 / 16 : ℝ) * T₀ ^ (-(1 / 4 : ℝ))) := by ring
      _ = 32 * Real.exp 8 * c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(3 / 16 : ℝ)) := by
          rw [← Real.rpow_add hT_pos]; norm_num
      _ ≤ 40 * Real.exp 8 * c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(3 / 16 : ℝ)) := by
          have hnn : 0 ≤ Real.exp 8 * c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(3 / 16 : ℝ)) := by positivity
          linarith
  · -- Left half `σ = 1/2 - α`, `α ∈ (0, 1/4]`: `X₁^{-α}` cancels `(T₀/(2π))^{+α}`!
    push Not at hσ_ge
    set α : ℝ := 1 / 2 - σ
    have hα0 : 0 < α := by dsimp only [α]; linarith
    have hα14 : α ≤ 1 / 4 := by dsimp only [α]; linarith
    have hs_eq : (σ : ℂ) + (u : ℂ) * Complex.I = ((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [α]
      · simp
    have hs_eq' : (σ : ℂ) + (u : ℂ) * Complex.I = ((1 / 2 + (-α) : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [α]
      · simp
    have hχ_bounds := norm_chiFE_bounds (α := -α) (u := u) (by linarith) (by linarith) hu12
    rw [← hs_eq', neg_neg] at hχ_bounds
    have hχ_inv : ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤ Real.exp 4 := by
      have h1 : Real.exp (-4) ≤ ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ := by
        have hge1 : 1 ≤ (u / (2 * Real.pi)) ^ α := Real.one_le_rpow hu2pi_ge1 hα0.le
        exact le_trans (by nlinarith [Real.exp_pos (-4)]) hχ_bounds.1
      calc ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤ (Real.exp (-4))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
        _ = Real.exp 4 := by rw [← Real.exp_neg, neg_neg]
    have hχ_hi : ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 2 * Real.exp 4 * (T₀ / (2 * Real.pi)) ^ α := by
      have hu_le : u / (2 * Real.pi) ≤ (5 / 2 : ℝ) * (T₀ / (2 * Real.pi)) := by
        rw [show (5 / 2 : ℝ) * (T₀ / (2 * Real.pi)) = (5 / 2 * T₀) / (2 * Real.pi) by ring]
        exact div_le_div_of_nonneg_right hu_hi (by positivity)
      have hpow : (u / (2 * Real.pi)) ^ α ≤ 2 * (T₀ / (2 * Real.pi)) ^ α := by
        have h1 := Real.rpow_le_rpow (by positivity) hu_le hα0.le
        rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
        have h52 : (5 / 2 : ℝ) ^ α ≤ 2 := by
          calc (5 / 2 : ℝ) ^ α ≤ (5 / 2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα14
            _ ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            _ = 2 := by rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        exact h1.trans (mul_le_mul_of_nonneg_right h52 (by positivity))
      exact hχ_bounds.2.trans (by nlinarith [Real.exp_pos 4])
    have hfac : ‖(1 - F0Phase θ ((σ : ℂ) + (u : ℂ) * Complex.I).im *
          chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2) / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        6 * Real.exp 4 * (T₀ / (2 * Real.pi)) ^ α * T₀ ^ (1 / 16 : ℝ) := by
      rw [him_s, sub_div, one_div]
      have h1 : ‖(riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤
          Real.exp 4 * (2 * T₀ ^ (1 / 16 : ℝ)) := by
        rw [hs_eq, norm_inv_zeta_left_eq (by linarith), ← hs_eq]
        exact mul_le_mul hχ_inv ((hζ_bd α hα0.le (by linarith)).trans hT54) (norm_nonneg _) (by positivity)
      have h2 : ‖F0Phase θ u * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
          riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          (2 * Real.exp 4 * (T₀ / (2 * Real.pi)) ^ α) * (2 * T₀ ^ (1 / 16 : ℝ)) := by
        rw [mul_div_assoc, norm_mul, norm_F0Phase, one_mul, hs_eq,
            norm_chiFE_sq_div_zeta_left_eq (by linarith) (by linarith) hu12, ← hs_eq]
        exact mul_le_mul hχ_hi ((hζ_bd α hα0.le (by linarith)).trans hT54) (norm_nonneg _) (by positivity)
      have hge1 : 1 ≤ (T₀ / (2 * Real.pi)) ^ α := Real.one_le_rpow hT2pi_ge1 hα0.le
      calc _ ≤ ‖(riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ +
            ‖F0Phase θ u * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ :=
          norm_sub_le _ _
        _ ≤ Real.exp 4 * (2 * T₀ ^ (1 / 16 : ℝ)) +
            (2 * Real.exp 4 * (T₀ / (2 * Real.pi)) ^ α) * (2 * T₀ ^ (1 / 16 : ℝ)) := add_le_add h1 h2
        _ ≤ 6 * Real.exp 4 * (T₀ / (2 * Real.pi)) ^ α * T₀ ^ (1 / 16 : ℝ) := by
            have hnn : 0 ≤ Real.exp 4 * T₀ ^ (1 / 16 : ℝ) := by positivity
            nlinarith
    have hψ_bd : ‖psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        8 * (T₀ / (2 * Real.pi)) ^ (-α) * T₀ ^ (-(1 : ℝ)) := by
      have hσ_eq : σ - 1 / 2 = -α := by dsimp only [α]; ring
      rw [hσ_eq] at hψ
      have h2X_le : (2 * X₁) ^ (-α) ≤ X₁ ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hX₁_pos (by linarith) (by linarith)
      have hX_le : X₁ ^ (-α) ≤ (T₀ / (2 * Real.pi)) ^ (-α) := by
        dsimp only [X₁]; rw [mul_div_assoc, Real.mul_rpow (by linarith) (by positivity)]
        have hc1 : c₀ ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        nlinarith [Real.rpow_nonneg (show 0 ≤ T₀ / (2 * Real.pi) by positivity) (-α)]
      calc _ ≤ ((2 * X₁) ^ (-α) + X₁ ^ (-α)) / |u - t| := hψ
        _ ≤ (2 * (T₀ / (2 * Real.pi)) ^ (-α)) / (T₀ / 4) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hdist
        _ = 8 * (T₀ / (2 * Real.pi)) ^ (-α) * T₀ ^ (-(1 : ℝ)) := by
            rw [Real.rpow_neg_one]; field_simp [hT_pos.ne']; ring
    have hcancel : (T₀ / (2 * Real.pi)) ^ α * (T₀ / (2 * Real.pi)) ^ (-α) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    have hT_cmp : T₀ ^ (-(15 / 16 : ℝ)) ≤ T₀ ^ (-(3 / 16 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hc_ge1 : 1 ≤ c₀ ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have he_cmp : 48 * Real.exp 4 ≤ 40 * Real.exp 8 := by
      have he4 : 2 ≤ Real.exp 4 := by
        have := Real.add_one_le_exp (4 : ℝ); linarith
      have : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 4]
    calc _ ≤ (6 * Real.exp 4 * (T₀ / (2 * Real.pi)) ^ α * T₀ ^ (1 / 16 : ℝ)) *
          (8 * (T₀ / (2 * Real.pi)) ^ (-α) * T₀ ^ (-(1 : ℝ))) :=
          mul_le_mul hfac hψ_bd (norm_nonneg _) (by positivity)
      _ = 48 * Real.exp 4 * ((T₀ / (2 * Real.pi)) ^ α * (T₀ / (2 * Real.pi)) ^ (-α)) *
          (T₀ ^ (1 / 16 : ℝ) * T₀ ^ (-(1 : ℝ))) := by ring
      _ = 48 * Real.exp 4 * T₀ ^ (-(15 / 16 : ℝ)) := by
          rw [hcancel, mul_one, ← Real.rpow_add hT_pos]; norm_num
      _ ≤ 40 * Real.exp 8 * c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(3 / 16 : ℝ)) := by
          have h1 : 48 * Real.exp 4 * T₀ ^ (-(15 / 16 : ℝ)) ≤ 40 * Real.exp 8 * T₀ ^ (-(3 / 16 : ℝ)) :=
            mul_le_mul he_cmp hT_cmp (by positivity) (by positivity)
          have h2 : 40 * Real.exp 8 * T₀ ^ (-(3 / 16 : ℝ)) ≤
              40 * Real.exp 8 * c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(3 / 16 : ℝ)) := by
            nlinarith [show 0 ≤ 40 * Real.exp 8 * T₀ ^ (-(3 / 16 : ℝ)) by positivity]
          exact h1.trans h2


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `edge_R2_l2` instantiates at `c₀ = 2`, `T₀ = 40`, `T₁ = 25`, `T₂ = 100`, `θ = 0`. -/
example :
    (1 / 40 : ℝ) * ∫ t in (40 : ℝ)..(2 * 40),
        ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in (25 : ℝ)..100,
          (F0Phase (fun _ => 0) u * (chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
            riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))) *
          psiSharp (2 * 40 / (2 * Real.pi)) (2 * (2 * 40 / (2 * Real.pi))) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp 18 * 1000 * (2 : ℝ) ^ (3 / 2 : ℝ) * ((40 : ℝ) / (2 * Real.pi)) ^ (-(3 / 2 : ℝ)) :=
  edge_R2_l2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) continuousOn_const

end BallotBessel.ShellBase
