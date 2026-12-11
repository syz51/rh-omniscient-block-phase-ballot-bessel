/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.RichertBound
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart1
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart3a
import OpenAI.PrimeGaps.AdditiveSieve

/-!
# Unconditional Richert Large-Values Bound for Integers (`LargeValuesInt`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
unconditional MR16 Lemma 9 (`halasz_integers_uncond`) via `B22TT25NonPretentious.richert_LFunction_bound`
at `σ₀ = 1 - 10⁻¹⁰` (where Richert's exponent `10000 * (10⁻¹⁰)^{3/2} = 10⁻¹¹`, giving
`|ζ(σ₀ + iτ)| ≪ (|τ| + 2)^{2 * 10⁻¹¹}`), Riesz-Mellin contour shift, and `gram_large_sieve`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real MeasureTheory Filter
open BallotBessel.NonPretentious
open HardGapBarrier1.ShellLowerBound
open OpenAI.PrimeGaps

namespace BallotBessel.ShortExpSum

/-- Unconditional Richert bound on `Re s = 1 - 10⁻¹⁰` for ALL `τ : ℝ`:
`‖riemannZeta ((1 - 10⁻¹⁰) + τ * I)‖ ≤ C * (|τ| + 2)^(2 * 10⁻¹¹)`. -/
lemma zeta_richert_strip_all :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ,
      ‖riemannZeta (((1 - 1 / (10 : ℝ) ^ 10 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤
        C * (|τ| + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ) := by
  set σ₀ : ℝ := 1 - 1 / (10 : ℝ) ^ 10
  have hσ₀_lo : 3 / 4 ≤ σ₀ := by dsimp only [σ₀]; norm_num
  have hσ₀_hi : σ₀ ≤ 2 := by dsimp only [σ₀]; norm_num
  have hcont : ContinuousOn (fun τ : ℝ => riemannZeta ((σ₀ : ℂ) + (τ : ℂ) * I)) (Set.Icc (-4) 4) := by
    intro τ _
    have hne : (σ₀ : ℂ) + (τ : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp [σ₀] at this; norm_num at this
    have hmap : Continuous (fun t : ℝ => (σ₀ : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (σ₀ : ℂ) + (t : ℂ) * I)
      (differentiableAt_riemannZeta hne).continuousAt hmap.continuousAt).continuousWithinAt
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C₁ : ℝ := 100 * Real.exp 80 * (10 : ℝ) ^ 11
  refine ⟨max C₁ (max C₂ 1), lt_of_lt_of_le (by positivity) (le_max_left _ _), fun τ => ?_⟩
  by_cases hτ : 4 ≤ |τ|
  · have hrich := richert_LFunction_bound (q := 1) (1 : DirichletCharacter ℂ 1) hσ₀_lo hσ₀_hi hτ
    rw [DirichletCharacter.LFunction_modOne_eq, Nat.cast_one, mul_one] at hrich
    have hexp_eq : 10000 * (max 0 (1 - σ₀)) ^ (3 / 2 : ℝ) = 1 / (10 : ℝ) ^ 11 := by
      have h1 : max (0 : ℝ) (1 - σ₀) = ((1 / (10 : ℝ) ^ 5) ^ (2 : ℕ)) := by dsimp only [σ₀]; norm_num
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hexp_eq] at hrich
    have hlog_le : Real.log (|τ| + 2) ≤ (10 : ℝ) ^ 11 * (|τ| + 2) ^ (1 / (10 : ℝ) ^ 11 : ℝ) := by
      have hp : 0 < (|τ| + 2) ^ (1 / (10 : ℝ) ^ 11 : ℝ) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hp
      rw [Real.log_rpow (by positivity)] at h1
      have hpos : (0 : ℝ) < (10 : ℝ) ^ 11 := by positivity
      nlinarith [show (10 : ℝ) ^ 11 * ((1 / (10 : ℝ) ^ 11) * Real.log (|τ| + 2)) = Real.log (|τ| + 2) by field_simp [hpos.ne']]
    have hcomb : (|τ| + 2) ^ (1 / (10 : ℝ) ^ 11 : ℝ) * (|τ| + 2) ^ (1 / (10 : ℝ) ^ 11 : ℝ) =
        (|τ| + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have hbig : ‖riemannZeta ((σ₀ : ℂ) + (τ : ℂ) * I)‖ ≤ C₁ * (|τ| + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ) := by
      calc ‖riemannZeta ((σ₀ : ℂ) + (τ : ℂ) * I)‖
          ≤ 100 * Real.exp 80 * (|τ| + 2) ^ (1 / (10 : ℝ) ^ 11 : ℝ) * Real.log (|τ| + 2) := hrich
        _ ≤ 100 * Real.exp 80 * (|τ| + 2) ^ (1 / (10 : ℝ) ^ 11 : ℝ) *
              ((10 : ℝ) ^ 11 * (|τ| + 2) ^ (1 / (10 : ℝ) ^ 11 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = C₁ * ((|τ| + 2) ^ (1 / (10 : ℝ) ^ 11 : ℝ) * (|τ| + 2) ^ (1 / (10 : ℝ) ^ 11 : ℝ)) := by dsimp only [C₁]; ring
        _ = C₁ * (|τ| + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ) := by rw [hcomb]
    exact hbig.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hτ
    have hpow1 : (1 : ℝ) ≤ (|τ| + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg τ]) (by norm_num)
    calc ‖riemannZeta ((σ₀ : ℂ) + (τ : ℂ) * I)‖
        ≤ C₂ := hC₂ τ (abs_le.mp hτ.le)
      _ ≤ max C₁ (max C₂ 1) := le_trans (le_max_left _ _) (le_max_right _ _)
      _ ≤ max C₁ (max C₂ 1) * (|τ| + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ) :=
          le_mul_of_one_le_right (le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_right _ _))) hpow1

/-- Unconditional Riesz-Mellin contour-shifted bound for `∑ (1 - n/X) n^{-iu}` (`σ₀ = 1 - 10⁻¹⁰`). -/
theorem rieszSum_one_shift_bound_uncond :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ℝ,
      ‖rieszSum (fun n : ℕ => (n : ℂ) ^ (-(u : ℂ) * I)) X‖ ≤
        C * (X / (1 + u ^ 2) + X ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) * (|u| + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) := by
  set σ₀ : ℝ := 1 - 1 / (10 : ℝ) ^ 10
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; norm_num
  set η : ℝ := 2 / (10 : ℝ) ^ 11
  obtain ⟨Cz, hCz, hζ⟩ := zeta_richert_strip_all
  have hwt_int : Integrable (fun y : ℝ => (|y| + 2) ^ η / (σ₀ ^ 2 + y ^ 2)) := by
    have hdom : ∀ y : ℝ, (|y| + 2) ^ η / (σ₀ ^ 2 + y ^ 2) ≤ 16 * decayMajorant y := fun y => by
      have h1 : (|y| + 2) ^ η ≤ 2 * (1 + |y|) ^ (1 / 2 : ℝ) := by
        calc (|y| + 2) ^ η ≤ (2 * (1 + |y|)) ^ η := Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg y]) (by dsimp only [η]; norm_num)
          _ = (2 : ℝ) ^ η * (1 + |y|) ^ η := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 2 * (1 + |y|) ^ (1 / 2 : ℝ) :=
              mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [η]; norm_num)).trans (Real.rpow_one 2).le)
                (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by dsimp only [η]; norm_num))
                (by positivity) (by norm_num)
      have h2 : (1 / 8 : ℝ) * (1 + |y|) ^ 2 ≤ σ₀ ^ 2 + y ^ 2 := by
        have : |y| ^ 2 = y ^ 2 := sq_abs y
        dsimp only [σ₀]; nlinarith [sq_nonneg (|y| - 1), abs_nonneg y]
      have h3 : 16 * decayMajorant y = 2 * (1 + |y|) ^ (1 / 2 : ℝ) / ((1 / 8 : ℝ) * (1 + |y|) ^ 2) := by
        dsimp only [decayMajorant]
        have hp : 0 < 1 + |y| := by positivity
        symm; rw [div_eq_mul_inv, mul_inv, ← Real.rpow_natCast (1 + |y|) 2, ← Real.rpow_neg hp.le]
        push_cast
        rw [show 2 * (1 + |y|) ^ (1 / 2 : ℝ) * ((1 / 8 : ℝ)⁻¹ * (1 + |y|) ^ (-(2 : ℝ))) =
            16 * ((1 + |y|) ^ (1 / 2 : ℝ) * (1 + |y|) ^ (-(2 : ℝ))) by norm_num; ring, ← Real.rpow_add hp]
        norm_num
      rw [h3]; exact div_le_div₀ (by positivity) h1 (by positivity) h2
    refine (decayMajorant_integrable.const_mul 16).mono'
      (((continuous_abs.add continuous_const).rpow_const (fun _ => Or.inr (by dsimp only [η]; norm_num))).div
        (continuous_const.add (continuous_pow 2))
        (fun y => ne_of_gt (by dsimp only [Pi.add_apply]; linarith [sq_pos_of_pos hσ₀_pos, sq_nonneg y]))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (by positivity)]; exact hdom y)
  set I₀ : ℝ := ∫ y : ℝ, (|y| + 2) ^ η / (σ₀ ^ 2 + y ^ 2)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun y => by positivity
  refine ⟨1 + Cz * (I₀ + 1), by positivity, fun X hX u => ?_⟩
  have hX_pos : 0 < X := by linarith
  let a : ℕ → ℂ := fun n => (n : ℂ) ^ (-(u : ℂ) * I)
  have ha_sum : LSeriesSummable a (2 : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => by
      dsimp only [a]; rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have : (-(u : ℂ) * I).re = 0 := by simp
      rw [this, Real.rpow_zero]) (by simp)
  have hL_eq : ∀ s : ℂ, 1 < s.re → LSeries a s = riemannZeta (s + (u : ℂ) * I) := fun s hs => by
    rw [← LSeries_one_eq_riemannZeta (by simp [hs])]; unfold LSeries; refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, a, Pi.one_apply]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), show -(u : ℂ) * I = -((u : ℂ) * I) by ring, Complex.cpow_neg]; ring
  have hm := rieszSum_mellinInv (σ := 2) (x := X) (by norm_num) hX_pos a ha_sum
  rw [← hm, mellinInv_inv_eq hX_pos]
  let g : ℂ → ℂ := fun s => (X : ℂ) ^ s * (riemannZeta (s + (u : ℂ) * I) / (s * (s + 1)))
  have hrew_int : ∫ y : ℝ, (X : ℂ) ^ (((2 : ℝ) : ℂ) + (y : ℂ) * I) *
        (LSeries a (((2 : ℝ) : ℂ) + (y : ℂ) * I) / ((((2 : ℝ) : ℂ) + (y : ℂ) * I) * (((2 : ℝ) : ℂ) + (y : ℂ) * I + 1))) =
      ∫ y : ℝ, g (((2 : ℝ) : ℂ) + (y : ℂ) * I) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only [g]; rw [hL_eq _ (by simp)])
  rw [hrew_int]
  let p : ℂ := 1 - (u : ℂ) * I
  let A : ℂ := (X : ℂ) ^ p / (p * (p + 1))
  have hp_re : σ₀ < p.re ∧ p.re < 2 := by simp [p, σ₀]
  have hdiff_g : ∀ s : ℂ, s ≠ 0 → s + 1 ≠ 0 → s + (u : ℂ) * I ≠ 1 → DifferentiableAt ℂ g s := fun s hs0 hs1 hne1 =>
    (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))).mul
      ((DifferentiableAt.comp (g := riemannZeta) (f := fun z : ℂ => z + (u : ℂ) * I) s
        (differentiableAt_riemannZeta hne1) (differentiableAt_id.add (differentiableAt_const _))).div
        (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))) (mul_ne_zero hs0 hs1))
  have hhol_rem : ∀ R : ℝ, |p.im| + 1 ≤ R →
      ∃ h : ℂ → ℂ,
        HolomorphicOn h (Rectangle ((σ₀ : ℂ) - (R : ℂ) * I) ((2 : ℂ) + (R : ℂ) * I)) ∧
        Set.EqOn (g - fun s => A / (s - p)) h
          (Rectangle ((σ₀ : ℂ) - (R : ℂ) * I) ((2 : ℂ) + (R : ℂ) * I) \ {p}) := fun R _ => by
    let U : Set ℂ := {z : ℂ | 0 < z.re}
    let φ : ℂ → ℂ := fun z => (X : ℂ) ^ z / (z * (z + 1))
    let ψ : ℂ → ℂ := fun z => DirichletCharacter.LFunctionTrivChar₁ 1 (z + (u : ℂ) * I)
    let F : ℂ → ℂ := fun z => φ z * ψ z
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hp_in_U : p ∈ U := by simp [U, p]
    have hF_diff : DifferentiableOn ℂ F U := fun z hz => by
      have hz0 : z ≠ 0 := fun h => by subst h; simp [U] at hz
      have hz1 : z + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; change 0 < z.re at hz; linarith
      exact (((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))).div
        (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))) (mul_ne_zero hz0 hz1)).mul
        (DifferentiableAt.comp (g := DirichletCharacter.LFunctionTrivChar₁ 1) (f := fun w : ℂ => w + (u : ℂ) * I) z
          (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1 _) (differentiableAt_id.add (differentiableAt_const _)))).differentiableWithinAt
    have hrect_sub : Rectangle ((σ₀ : ℂ) - (R : ℂ) * I) ((2 : ℂ) + (R : ℂ) * I) ⊆ U := fun s hs => by
      have h1 := hs.1
      have hre1 : ((σ₀ : ℂ) - (R : ℂ) * I).re = σ₀ := by simp
      have hre2 : ((2 : ℂ) + (R : ℂ) * I).re = 2 := by simp
      rw [hre1, hre2, Set.uIcc_of_le (by dsimp only [σ₀]; norm_num)] at h1
      change 0 < s.re; dsimp only [σ₀] at h1; linarith [h1.1]
    refine ⟨dslope F p, ((Complex.differentiableOn_dslope (hU_open.mem_nhds hp_in_U)).mpr hF_diff).mono hrect_sub, fun s hs => ?_⟩
    have hsp : s ≠ p := fun h => hs.2 h
    have hne1 : s + (u : ℂ) * I ≠ 1 := fun h => hsp (by dsimp only [p]; linear_combination h)
    have hψ_s : ψ s = (s - p) * riemannZeta (s + (u : ℂ) * I) := by
      simp only [ψ, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne1,
        DirichletCharacter.LFunction_modOne_eq, show s - p = (s + (u : ℂ) * I) - 1 by simp [p]; ring]
    have hψ_p : ψ p = 1 := by
      simp only [ψ, show p + (u : ℂ) * I = 1 by simp [p], DirichletCharacter.LFunctionTrivChar₁,
        Function.update_self, Nat.primeFactors_one, Finset.prod_empty]
    rw [dslope_of_ne F hsp, slope_def_field]
    change g s - A / (s - p) = (φ s * ψ s - φ p * ψ p) / (s - p)
    rw [hψ_s, hψ_p, mul_one]; dsimp only [g, φ, A]; field_simp [sub_ne_zero.mpr hsp]
  have hint2 : Integrable (fun y : ℝ => g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hcont : Continuous (fun y : ℝ => g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := continuous_iff_continuousAt.mpr fun y => by
      have hdg := hdiff_g (((2 : ℝ) : ℂ) + (y : ℂ) * I)
        (fun h => by have := congrArg Complex.re h; simp at this)
        (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)
        (fun h => by have := congrArg Complex.re h; simp at this)
      exact ContinuousAt.comp (g := g) (f := fun t : ℝ => ((2 : ℝ) : ℂ) + (t : ℂ) * I) hdg.continuousAt
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    let B₂ : ℝ := ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖
    refine ((rieszDenominator_verticalIntegrable (σ := 2) (by norm_num)).norm.const_mul (X ^ 2 * B₂)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [g]; rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre2 : (((2 : ℝ) : ℂ) + (y : ℂ) * I).re = 2 := by simp
    have hζ2 : ‖riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I)‖ ≤ B₂ := by
      rw [← LSeries_one_eq_riemannZeta (by simp)]
      have hs2 := LSeriesSummable_one_iff.mpr (show 1 < (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I).re by simp)
      refine (norm_tsum_le_tsum_norm hs2.norm).trans (le_of_eq (tsum_congr fun n => ?_))
      by_cases hn : n = 0
      · simp [hn]
      · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        have : (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I).re = (2 : ℂ).re := by simp
        rw [this]
    rw [hre2, Real.rpow_two]
    calc X ^ 2 * (‖riemannZeta _‖ / _) ≤ X ^ 2 * (B₂ / _) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hζ2 (norm_nonneg _)) (sq_nonneg X)
      _ = X ^ 2 * B₂ * ‖1 / ((((2 : ℝ) : ℂ) + (y : ℂ) * I) * (((2 : ℝ) : ℂ) + (y : ℂ) * I + 1))‖ := by rw [norm_div, norm_one]; ring
  have hσ₀_pt : ∀ y : ℝ, ‖g ((σ₀ : ℂ) + (y : ℂ) * I)‖ ≤
      Cz * X ^ σ₀ * (|u| + 2) ^ η * ((|y| + 2) ^ η / (σ₀ ^ 2 + y ^ 2)) := fun y => by
    dsimp only [g]; rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre : ((σ₀ : ℂ) + (y : ℂ) * I).re = σ₀ := by simp
    rw [hre, show (σ₀ : ℂ) + (y : ℂ) * I + (u : ℂ) * I = (σ₀ : ℂ) + ((y + u : ℝ) : ℂ) * I by push_cast; ring]
    have hζy := hζ (y + u)
    have hsub : (|y + u| + 2) ^ η ≤ (|u| + 2) ^ η * (|y| + 2) ^ η := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [abs_add_le y u, abs_nonneg y, abs_nonneg u]) (by dsimp only [η]; norm_num)
    have hden := norm_s_mul_s_add_one_ge (σ := σ₀) (y := y) (by dsimp only [σ₀]; norm_num)
    calc X ^ σ₀ * (‖riemannZeta _‖ / _)
        ≤ X ^ σ₀ * ((Cz * ((|u| + 2) ^ η * (|y| + 2) ^ η)) / (σ₀ ^ 2 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (hζy.trans (mul_le_mul_of_nonneg_left hsub hCz.le))
            (by dsimp only [σ₀]; positivity) hden) (by positivity)
      _ = Cz * X ^ σ₀ * (|u| + 2) ^ η * ((|y| + 2) ^ η / (σ₀ ^ 2 + y ^ 2)) := by ring
  have hintσ₀ : Integrable (fun y : ℝ => g ((σ₀ : ℂ) + (y : ℂ) * I)) := by
    have hcont : Continuous (fun y : ℝ => g ((σ₀ : ℂ) + (y : ℂ) * I)) := continuous_iff_continuousAt.mpr fun y => by
      have hdg := hdiff_g ((σ₀ : ℂ) + (y : ℂ) * I)
        (fun h => by have := congrArg Complex.re h; simp [σ₀] at this; norm_num at this)
        (fun h => by have := congrArg Complex.re h; simp [σ₀] at this; norm_num at this)
        (fun h => by have := congrArg Complex.re h; simp [σ₀] at this; norm_num at this)
      exact ContinuousAt.comp (g := g) (f := fun t : ℝ => (σ₀ : ℂ) + (t : ℂ) * I) hdg.continuousAt
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    exact (hwt_int.const_mul _).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hσ₀_pt)
  have hH_zero : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → Filter.Tendsto (fun R : ℝ => HIntegral g σ₀ 2 (sgn * R)) Filter.atTop (𝓝 0) := by
    intro sgn hsgn
    have htend : Filter.Tendsto (fun R : ℝ => 40 * X ^ 2 / R) Filter.atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (40 * X ^ 2)
      rw [mul_zero] at h
      simpa [div_eq_mul_inv] using h
    refine squeeze_zero_norm' (a := fun R : ℝ => 40 * X ^ 2 / R) ?_ htend
    filter_upwards [Filter.eventually_ge_atTop (|u| + 2)] with R hR
    have hR_pos : 0 < R := by linarith [abs_nonneg u]
    have hpt : ∀ x ∈ Set.uIcc σ₀ 2, ‖g ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 20 * X ^ 2 / R := fun x hx => by
      rw [Set.uIcc_of_le (by dsimp only [σ₀]; norm_num)] at hx
      dsimp only [g]; rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).re = x := by simp
      have him : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + (u : ℂ) * I).im = sgn * R + u := by simp
      have hsabs : |sgn * R| = R := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR_pos]
      have habs_im : 1 ≤ |sgn * R + u| ∧ |sgn * R + u| ≤ 2 * R := by
        have h1 := abs_sub_abs_le_abs_sub (sgn * R) (-u); rw [sub_neg_eq_add, abs_neg, hsabs] at h1
        have h2 := abs_add_le (sgn * R) u; rw [hsabs] at h2; exact ⟨by linarith, by linarith⟩
      have hlin := Zeta23.RvM.riemannZeta_linear_growth (δ := 5 / 8)
        (s := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + (u : ℂ) * I) (by norm_num)
        (by rw [show ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + (u : ℂ) * I).re = x by simp]; dsimp only [σ₀] at hx; linarith [hx.1])
        (by rw [him]; exact habs_im.1)
      have hζ_le : ‖riemannZeta ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + (u : ℂ) * I)‖ ≤ 10 * R := by
        rw [him] at hlin; nlinarith [habs_im.2]
      have hden : R ^ 2 ≤ ‖((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) * ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + 1)‖ := by
        have h1 : R ≤ ‖(x : ℂ) + ((sgn * R : ℝ) : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at this; linarith
        have h2 : R ≤ ‖(x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + 1‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + 1)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add, one_im] at this; linarith
        rw [norm_mul, sq]; exact mul_le_mul h1 h2 hR_pos.le (norm_nonneg _)
      have hX_pow : X ^ x ≤ X ^ 2 := (Real.rpow_le_rpow_of_exponent_le (by linarith) hx.2).trans_eq (Real.rpow_two X)
      rw [hre]
      calc X ^ x * (‖riemannZeta _‖ / _) ≤ X ^ 2 * ((10 * R) / R ^ 2) :=
            mul_le_mul hX_pow (div_le_div₀ (by positivity) hζ_le (sq_pos_of_pos hR_pos) hden) (by positivity) (sq_nonneg X)
        _ = 10 * X ^ 2 / R := by field_simp [hR_pos.ne']
        _ ≤ 20 * X ^ 2 / R := by gcongr; norm_num
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hpt x (Set.uIoc_subset_uIcc hx))
    dsimp only [HIntegral]
    calc ‖∫ x in σ₀..(2 : ℝ), g ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ (20 * X ^ 2 / R) * |(2 : ℝ) - σ₀| := hbd
      _ ≤ (20 * X ^ 2 / R) * 2 := mul_le_mul_of_nonneg_left (by dsimp only [σ₀]; rw [abs_of_nonneg (by norm_num)]; norm_num) (by positivity)
      _ = 40 * X ^ 2 / R := by ring
  have hshift := vertical_integral_shift_simple_pole (g := g) (σ₀ := σ₀) (σ₁ := 2) (p := p) (A := A)
    hp_re.1 hp_re.2 hhol_rem hintσ₀ hint2 (by simpa using hH_zero 1 (Or.inl rfl)) (by simpa using hH_zero (-1) (Or.inr rfl))
  rw [hshift]
  have hA_norm : ‖A‖ ≤ X / (1 + u ^ 2) := by
    dsimp only [A]; rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hpre : p.re = 1 := by simp [p]
    have hden : 1 + u ^ 2 ≤ ‖p * (p + 1)‖ := by
      rw [show p = ((1 : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * I by simp [p]; ring]
      simpa [neg_sq] using norm_s_mul_s_add_one_ge (σ := 1) (y := -u) zero_lt_one
    rw [hpre, Real.rpow_one]; exact div_le_div_of_nonneg_left hX_pos.le (by positivity) hden
  have hσ₀_int : ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, g ((σ₀ : ℂ) + (y : ℂ) * I)‖ ≤
      Cz * I₀ * X ^ σ₀ * (|u| + 2) ^ η := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hinv_le1 : 1 / (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
    have hint_le : ‖∫ y : ℝ, g ((σ₀ : ℂ) + (y : ℂ) * I)‖ ≤ Cz * X ^ σ₀ * (|u| + 2) ^ η * I₀ :=
      (norm_integral_le_integral_norm _).trans ((integral_mono hintσ₀.norm (hwt_int.const_mul _) hσ₀_pt).trans_eq (integral_const_mul _ _))
    calc 1 / (2 * Real.pi) * ‖∫ y : ℝ, g ((σ₀ : ℂ) + (y : ℂ) * I)‖ ≤ 1 * (Cz * X ^ σ₀ * (|u| + 2) ^ η * I₀) :=
          mul_le_mul hinv_le1 hint_le (norm_nonneg _) zero_le_one
      _ = Cz * I₀ * X ^ σ₀ * (|u| + 2) ^ η := by ring
  refine (norm_add_le _ _).trans ?_
  have h1 : 0 ≤ Cz * (I₀ + 1) * (X / (1 + u ^ 2)) := by positivity
  have h2 : 0 ≤ (1 + Cz) * (X ^ σ₀ * (|u| + 2) ^ η) := by positivity
  have hid : (1 + Cz * (I₀ + 1)) * (X / (1 + u ^ 2) + X ^ σ₀ * (|u| + 2) ^ η) =
      X / (1 + u ^ 2) + Cz * I₀ * X ^ σ₀ * (|u| + 2) ^ η +
      Cz * (I₀ + 1) * (X / (1 + u ^ 2)) + (1 + Cz) * (X ^ σ₀ * (|u| + 2) ^ η) := by ring
  have hsum := add_le_add hA_norm hσ₀_int
  calc ‖A‖ + ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, g ((σ₀ : ℂ) + (y : ℂ) * I)‖
      ≤ X / (1 + u ^ 2) + Cz * I₀ * X ^ σ₀ * (|u| + 2) ^ η := by simpa [Complex.ofReal_mul] using hsum
    _ ≤ (1 + Cz * (I₀ + 1)) * (X / (1 + u ^ 2) + X ^ σ₀ * (|u| + 2) ^ η) := by
        rw [hid, add_assoc (X / (1 + u ^ 2) + Cz * I₀ * X ^ σ₀ * (|u| + 2) ^ η)]
        exact le_add_of_nonneg_right (add_nonneg h1 h2)

private lemma conj_natCast_cpow_mul_I' {n : ℕ} (hn : 0 < n) (t : ℝ) :
    starRingEnd ℂ ((n : ℂ) ^ ((t : ℂ) * I)) = (n : ℂ) ^ (-(t : ℂ) * I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    ← Complex.ofReal_log hn_pos.le, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma natCast_cpow_neg_mul_pos' {n : ℕ} (hn : 0 < n) (t₁ t₂ : ℝ) :
    (n : ℂ) ^ (-(t₁ : ℂ) * I) * (n : ℂ) ^ ((t₂ : ℂ) * I) = (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I) := by
  rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]; congr 1; push_cast; ring

private lemma sum_fin_succ_eq_sum_Ioc' {M : ℕ} (f : ℕ → ℂ) (hf0 : f 0 = 0) :
    ∑ i : Fin (M + 1), f i.1 = ∑ n ∈ Finset.Ioc 0 M, f n := by
  rw [Fin.sum_univ_eq_sum_range (fun n => f n) (M + 1)]
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ioc 0 M) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp), hf0, zero_add]

/-- **Headline Unconditional MR16 Lemma 9 (`halasz_integers_uncond`):**
Completely unconditional (zero RH!), via Richert + Riesz-Mellin + `gram_large_sieve`:
`∑ t ∈ 𝒯, ‖∑ n ∈ Icc N₁ N₂, a n * n^{-it}‖^2 ≤ C₉ * (N₂ + |𝒯| * N₂^{1 - 10⁻¹⁰} * (T + 2)^{2 * 10⁻¹¹}) * ∑ n ∈ Icc N₁ N₂, ‖a n‖^2`. -/
theorem halasz_integers_uncond :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ (N₁ N₂ : ℕ), 1 ≤ N₁ → N₁ ≤ N₂ →
        ∀ (a : ℕ → ℂ) (T : ℝ), 0 ≤ T →
          ∀ (𝒯 : Finset ℝ),
            (∀ t ∈ 𝒯, |t| ≤ T) →
            (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
            ∑ t ∈ 𝒯, ‖∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
              C₉ * ((N₂ : ℝ) + (𝒯.card : ℝ) * (N₂ : ℝ) ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) *
                (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) *
                ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hriesz⟩ := rieszSum_one_shift_bound_uncond
  refine ⟨40 * C * 2, by positivity, fun N₁ N₂ hN₁ hN₁₂ a T hT 𝒯 h𝒯_bd h𝒯_sep => ?_⟩
  set σ₀ : ℝ := 1 - 1 / (10 : ℝ) ^ 10
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; norm_num
  set η : ℝ := 2 / (10 : ℝ) ^ 11
  let M : ℕ := 2 * N₂
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N₂)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  let w : ℕ → ℝ := fun n => 1 - (n : ℝ) / (M : ℝ)
  have hw_nn : ∀ n : ℕ, n ≤ M → 0 ≤ w n := fun n hn => by
    dsimp only [w]; linarith [(div_le_one hM_pos).mpr (by exact_mod_cast hn : (n : ℝ) ≤ (M : ℝ))]
  have hw_half : ∀ n : ℕ, n ≤ N₂ → (1 / 2 : ℝ) ≤ w n := fun n hn => by
    dsimp only [w, M]
    have h1 : (n : ℝ) / ((2 * N₂ : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith [show (n : ℝ) ≤ (N₂ : ℝ) by exact_mod_cast hn]
    linarith
  let E := EuclideanSpace ℂ (Fin (M + 1))
  let v : ℝ → E := fun t => WithLp.toLp 2 (fun i : Fin (M + 1) =>
    if i.1 = 0 then 0 else ((Real.sqrt (w i.1) : ℝ) : ℂ) * (i.1 : ℂ) ^ ((t : ℂ) * I))
  let x : E := WithLp.toLp 2 (fun i : Fin (M + 1) =>
    if N₁ ≤ i.1 ∧ i.1 ≤ N₂ then a i.1 / ((Real.sqrt (w i.1) : ℝ) : ℂ) else 0)
  have hinner_x : ∀ t : ℝ, inner ℂ (v t) x = ∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I) := fun t => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [Pi.star_apply]
    have hrew : ∑ i : Fin (M + 1), x i * star (v t i) =
        ∑ i : Fin (M + 1), (if N₁ ≤ i.1 ∧ i.1 ≤ N₂ then a i.1 * (i.1 : ℂ) ^ (-(t : ℂ) * I) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [v, x]
      by_cases hmem : N₁ ≤ i.1 ∧ i.1 ≤ N₂
      · have hi0 : i.1 ≠ 0 := by omega
        have hsq_ne : ((Real.sqrt (w i.1) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (hw_half i.1 hmem.2))).ne'
        simp only [hmem, and_self, ↓reduceIte, hi0, star_mul', RCLike.star_def, Complex.conj_ofReal,
          conj_natCast_cpow_mul_I' (Nat.pos_of_ne_zero hi0) t]
        field_simp [hsq_ne]
      · simp [hmem]
    rw [hrew, sum_fin_succ_eq_sum_Ioc' (fun n => if N₁ ≤ n ∧ n ≤ N₂ then a n * (n : ℂ) ^ (-(t : ℂ) * I) else 0) (by simp; omega)]
    have hsub : Finset.Icc N₁ N₂ ⊆ Finset.Ioc 0 M := fun n hn => by
      have h := Finset.mem_Icc.mp hn; exact Finset.mem_Ioc.mpr ⟨by omega, by dsimp only [M]; omega⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => by simp [Finset.mem_Icc.mp hn]
    · intro n _ hnot; have : ¬ (N₁ ≤ n ∧ n ≤ N₂) := fun h => hnot (Finset.mem_Icc.mpr h); simp [this]
  have hnorm_x : ‖x‖ ^ 2 ≤ 2 * ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrew : ∑ i : Fin (M + 1), ‖x i‖ ^ 2 = ∑ i : Fin (M + 1), (if N₁ ≤ i.1 ∧ i.1 ≤ N₂ then ‖a i.1‖ ^ 2 / w i.1 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [x]
      by_cases hmem : N₁ ≤ i.1 ∧ i.1 ≤ N₂
      · simp only [hmem, and_self, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (le_trans (by norm_num) (hw_half i.1 hmem.2))]
      · simp [hmem]
    rw [hrew, Fin.sum_univ_eq_sum_range (fun n => if N₁ ≤ n ∧ n ≤ N₂ then ‖a n‖ ^ 2 / w n else 0) (M + 1)]
    have hsub : Finset.Icc N₁ N₂ ⊆ Finset.range (M + 1) := fun n hn =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; dsimp only [M]; omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
      simp only [Finset.mem_Icc.mp hn, and_self, ↓reduceIte]
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hw_half n (Finset.mem_Icc.mp hn).2))]
      nlinarith [hw_half n (Finset.mem_Icc.mp hn).2, sq_nonneg ‖a n‖]
    · intro n _ hnot; have : ¬ (N₁ ≤ n ∧ n ≤ N₂) := fun h => hnot (Finset.mem_Icc.mpr h); simp [this]
  have hgram : ∀ t₁ t₂ : ℝ, inner ℂ (v t₁) (v t₂) =
      rieszSum (fun n => (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) (M : ℝ) := fun t₁ t₂ => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [Pi.star_apply]
    have hrew : ∑ i : Fin (M + 1), v t₂ i * star (v t₁ i) =
        ∑ i : Fin (M + 1), (if i.1 = 0 then 0 else ((w i.1 : ℝ) : ℂ) * (i.1 : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) := by
      refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [v]
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal,
          conj_natCast_cpow_mul_I' (Nat.pos_of_ne_zero hi0) t₁]
        have hsq : ((Real.sqrt (w i.1) : ℝ) : ℂ) * ((Real.sqrt (w i.1) : ℝ) : ℂ) = (w i.1 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw_nn i.1 (Nat.lt_succ_iff.mp i.2))]
        calc ((Real.sqrt (w i.1) : ℂ) * (i.1 : ℂ) ^ ((t₂ : ℂ) * I)) *
              ((Real.sqrt (w i.1) : ℂ) * (i.1 : ℂ) ^ (-(t₁ : ℂ) * I))
            = ((Real.sqrt (w i.1) : ℂ) * (Real.sqrt (w i.1) : ℂ)) *
                ((i.1 : ℂ) ^ (-(t₁ : ℂ) * I) * (i.1 : ℂ) ^ ((t₂ : ℂ) * I)) := by ring
          _ = (w i.1 : ℂ) * (i.1 : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I) := by
                rw [hsq, natCast_cpow_neg_mul_pos' (Nat.pos_of_ne_zero hi0) t₁ t₂]
    rw [hrew, sum_fin_succ_eq_sum_Ioc' (fun n => if n = 0 then 0 else ((w n : ℝ) : ℂ) * (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) (by simp)]
    unfold rieszSum; rw [Nat.floor_natCast M]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    simp only [hn0, ↓reduceIte, w, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]; ring
  let B : ℝ := 40 * C * ((N₂ : ℝ) + (𝒯.card : ℝ) * (N₂ : ℝ) ^ σ₀ * (T + 2) ^ η)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hrows : ∀ t₁ ∈ 𝒯, (∑ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖) ≤ B := fun t₁ ht₁ => by
    have hpt : ∀ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖ ≤
        C * ((M : ℝ) / (1 + (t₂ - t₁) ^ 2) + (M : ℝ) ^ σ₀ * (2 * T + 2) ^ η) := fun t₂ ht₂ => by
      rw [hgram t₁ t₂]
      refine (hriesz (M : ℝ) hM_ge2 (t₁ - t₂)).trans ?_
      have hsq_eq : (t₁ - t₂) ^ 2 = (t₂ - t₁) ^ 2 := by ring
      have habs_le : |t₁ - t₂| ≤ 2 * T := (abs_sub t₁ t₂).trans (by linarith [h𝒯_bd t₁ ht₁, h𝒯_bd t₂ ht₂])
      have hpow_le : (|t₁ - t₂| + 2) ^ η ≤ (2 * T + 2) ^ η := Real.rpow_le_rpow (by positivity) (by linarith) (by dsimp only [η]; norm_num)
      rw [hsq_eq]; gcongr
    have hMσ : (M : ℝ) ^ σ₀ ≤ 2 * (N₂ : ℝ) ^ σ₀ := by
      rw [show (M : ℝ) = 2 * (N₂ : ℝ) by dsimp only [M]; push_cast; rfl, Real.mul_rpow (by norm_num) (Nat.cast_nonneg N₂)]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [σ₀]; norm_num)).trans (Real.rpow_one 2).le) (by positivity)
    have hTη : (2 * T + 2) ^ η ≤ 2 * (T + 2) ^ η := by
      calc (2 * T + 2) ^ η ≤ (2 * (T + 2)) ^ η := Real.rpow_le_rpow (by positivity) (by linarith) (by dsimp only [η]; norm_num)
        _ = (2 : ℝ) ^ η * (T + 2) ^ η := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (T + 2) ^ η := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [η]; norm_num)).trans (Real.rpow_one 2).le) (by positivity)
    calc ∑ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖
        ≤ C * ((M : ℝ) * (∑ t₂ ∈ 𝒯, (1 : ℝ) / (1 + (t₂ - t₁) ^ 2)) + (𝒯.card : ℝ) * ((M : ℝ) ^ σ₀ * (2 * T + 2) ^ η)) := by
          refine (Finset.sum_le_sum hpt).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; congr 1; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C * ((M : ℝ) * 10 + (𝒯.card : ℝ) * ((2 * (N₂ : ℝ) ^ σ₀) * (2 * (T + 2) ^ η))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (sum_inv_one_add_sq_well_spaced 𝒯 t₁ h𝒯_sep) hM_pos.le)
            (mul_le_mul_of_nonneg_left (mul_le_mul hMσ hTη (by positivity) (by positivity)) (Nat.cast_nonneg _))) hC.le
      _ ≤ B := by
          have hMc : (M : ℝ) = 2 * (N₂ : ℝ) := by dsimp only [M]; push_cast; rfl
          dsimp only [B]; rw [hMc]
          have h1 : 0 ≤ (N₂ : ℝ) := Nat.cast_nonneg N₂
          have h2 : 0 ≤ (𝒯.card : ℝ) * (N₂ : ℝ) ^ σ₀ * (T + 2) ^ η := by positivity
          nlinarith [hC]
  have hgs := gram_large_sieve 𝒯 v hB_nn hrows x
  simp_rw [hinner_x] at hgs
  calc ∑ t ∈ 𝒯, ‖∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
      ≤ B * ‖x‖ ^ 2 := hgs
    _ ≤ B * (2 * ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_x hB_nn
    _ = 40 * C * 2 * ((N₂ : ℝ) + (𝒯.card : ℝ) * (N₂ : ℝ) ^ σ₀ * (T + 2) ^ η) * ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by dsimp only [B]; ring

/-- Concrete non-vacuity witness for `LargeValuesInt`. -/
example :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∑ t ∈ ({(0 : ℝ)} : Finset ℝ), ‖∑ n ∈ Finset.Icc (1 : ℕ) 4, (1 : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        C₉ * ((4 : ℝ) + (({(0 : ℝ)} : Finset ℝ).card : ℝ) * (4 : ℝ) ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) *
          ((0 : ℝ) + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) * ∑ _n ∈ Finset.Icc (1 : ℕ) 4, ‖(1 : ℂ)‖ ^ 2 := by
  obtain ⟨C₉, hC, hmain⟩ := halasz_integers_uncond
  exact ⟨C₉, hC, hmain 1 4 le_rfl (by omega) (fun _ => 1) 0 le_rfl {0} (by simp) (by simp)⟩

end BallotBessel.ShortExpSum
