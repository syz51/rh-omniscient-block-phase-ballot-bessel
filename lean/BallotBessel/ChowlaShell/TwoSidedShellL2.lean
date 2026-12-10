/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TwoSidedShellKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `L²` Norm and `ω`-Perturbation Bounds for Weighted Shell Polynomials (`TwoSidedShellL2`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) Fejér-weighted
`L²` norm and `ω`-perturbation bounds for `shellPolyWeight`, derived from `fejer_dirichlet_l2_bound`
for off-net Lipschitz transfer in `TwoSidedShellCovariance`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open HardGapBarrier1.ShellLowerBound

noncomputable section

private lemma harm_Ioc_log_add_two {u v : ℝ} (hu : 4 ≤ u) (huv : u ≤ v) :
    ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (1 : ℝ) / (n : ℝ) ≤ Real.log (v / u) + 2 :=
  (sum_Ioc_inv_le_log_any (by linarith) huv).trans (by linarith)

private lemma shellPolyWeight_l2_norm {a b M_V ω ω' T₀ : ℝ}
    (ha : 0 < a) (hab : a < b) (_hMV : 0 ≤ M_V) (hT : 0 < T₀)
    (hX_ge : 8 ≤ a * (Real.exp (min ω ω') * T₀ / (2 * Real.pi)))
    {V : ℝ → ℝ} (hV_bd : ∀ x ∈ Set.Icc a b, |V x| ≤ M_V) :
    (1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) * ‖shellPolyWeight a b V ω T₀ t‖ ^ 2 ≤
      (3 + 30 * b * Real.exp (max ω ω')) * (M_V ^ 2 * (Real.log (b / a) + 2)) := by
  have hb_pos : 0 < b := lt_trans ha hab
  set E_max : ℝ := Real.exp (max ω ω')
  set X₁ := Real.exp ω * T₀ / (2 * Real.pi)
  set X₂ := Real.exp ω' * T₀ / (2 * Real.pi)
  set I₁ := Finset.Ioc ⌊a * X₁⌋₊ ⌊b * X₁⌋₊
  set M₁ : ℕ := min ⌊a * X₁⌋₊ ⌊a * X₂⌋₊
  set M₂ : ℕ := max ⌊b * X₁⌋₊ ⌊b * X₂⌋₊
  have hX₁_pos : 0 < X₁ := by positivity
  have hX₂_pos : 0 < X₂ := by positivity
  have haX_ge8 : 8 ≤ min (a * X₁) (a * X₂) := by
    have heq : min (a * X₁) (a * X₂) = a * (Real.exp (min ω ω') * T₀ / (2 * Real.pi)) := by
      dsimp only [X₁, X₂]
      rcases le_total ω ω' with h | h
      · rw [min_eq_left h, min_eq_left (by gcongr)]
      · rw [min_eq_right h, min_eq_right (by gcongr)]
    rw [heq]; exact hX_ge
  have hM₁_ge1 : 1 ≤ M₁ := by
    have h1 : 8 ≤ a * X₁ := haX_ge8.trans (min_le_left _ _)
    have h2 : 8 ≤ a * X₂ := haX_ge8.trans (min_le_right _ _)
    exact le_min (Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ a * X₁))
      (Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ a * X₂))
  have hM₂_le : (M₂ : ℝ) / T₀ ≤ b * E_max / (2 * Real.pi) := by
    have h1 : (⌊b * X₁⌋₊ : ℝ) ≤ b * E_max * T₀ / (2 * Real.pi) :=
      (Nat.floor_le (by positivity)).trans (by dsimp only [X₁, E_max]; rw [← mul_div_assoc, ← mul_assoc]; gcongr; exact le_max_left _ _)
    have h2 : (⌊b * X₂⌋₊ : ℝ) ≤ b * E_max * T₀ / (2 * Real.pi) :=
      (Nat.floor_le (by positivity)).trans (by dsimp only [X₂, E_max]; rw [← mul_div_assoc, ← mul_assoc]; gcongr; exact le_max_right _ _)
    have hM2r : (M₂ : ℝ) ≤ b * E_max * T₀ / (2 * Real.pi) := by
      dsimp only [M₂]; push_cast; exact max_le h1 h2
    rw [div_le_iff₀ hT]; exact hM2r.trans_eq (by ring)
  have h140 : 3 + 140 * (M₂ : ℝ) / T₀ ≤ 3 + 30 * b * E_max := by
    have h1 : 140 * ((M₂ : ℝ) / T₀) ≤ 140 * (b * E_max / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hM₂_le (by norm_num)
    have h2 : 140 / (2 * Real.pi) ≤ 30 := by
      rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
    have h3 : 140 * (b * E_max / (2 * Real.pi)) = (140 / (2 * Real.pi)) * (b * E_max) := by ring
    have h4 : (140 / (2 * Real.pi)) * (b * E_max) ≤ 30 * (b * E_max) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith [show 140 * (M₂ : ℝ) / T₀ = 140 * ((M₂ : ℝ) / T₀) by ring]
  have hI1_sub : I₁ ⊆ Finset.Ioc M₁ M₂ := fun n hn => by
    have h := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (min_le_left _ _) h.1, h.2.trans (le_max_left _ _)⟩
  have hl2 := fejer_dirichlet_l2_bound hT hM₁_ge1 hI1_sub
    (fun n => (ArithmeticFunction.moebius n : ℂ) *
      ((V ((n : ℝ) / X₁) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
  have hsum_a : ∑ n ∈ I₁, ‖(ArithmeticFunction.moebius n : ℂ) *
      ((V ((n : ℝ) / X₁) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2 ≤
      M_V ^ 2 * (Real.log (b / a) + 2) := by
    calc _ ≤ ∑ n ∈ I₁, M_V ^ 2 * ((1 : ℝ) / (n : ℝ)) := Finset.sum_le_sum fun n hn => by
          have hn_mem : (n : ℝ) / X₁ ∈ Set.Icc a b :=
            ⟨(le_div_iff₀ hX₁_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hn).1).le,
             (div_le_iff₀ hX₁_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hn).2)⟩
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            exact Nat.cast_pos.mpr this
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, abs_mul, mul_pow,
            abs_of_pos (Real.rpow_pos_of_pos hn_pos _), ← Real.rpow_natCast ((n : ℝ) ^ _),
            ← Real.rpow_mul hn_pos.le, show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num,
            Real.rpow_neg_one, ← one_div]
          have hmu1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ^ 2 ≤ 1 := by
            have := norm_moebius_complex_le_one n
            nlinarith [norm_nonneg (ArithmeticFunction.moebius n : ℂ)]
          have hV2 : |V ((n : ℝ) / X₁)| ^ 2 ≤ M_V ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hV_bd _ hn_mem) 2
          calc ‖(ArithmeticFunction.moebius n : ℂ)‖ ^ 2 * (|V ((n : ℝ) / X₁)| ^ 2 * (1 / (n : ℝ)))
              ≤ 1 * (M_V ^ 2 * (1 / (n : ℝ))) :=
                mul_le_mul hmu1 (mul_le_mul_of_nonneg_right hV2 (by positivity))
                  (by positivity) (by norm_num)
            _ = M_V ^ 2 * (1 / (n : ℝ)) := one_mul _
      _ = M_V ^ 2 * ∑ n ∈ I₁, (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ M_V ^ 2 * (Real.log (b / a) + 2) := by
          have h1 := harm_Ioc_log_add_two (u := a * X₁) (v := b * X₁) (by linarith [haX_ge8.trans (min_le_left _ _)])
            (mul_le_mul_of_nonneg_right hab.le hX₁_pos.le)
          rw [mul_div_mul_right b a hX₁_pos.ne'] at h1
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hres := hl2.trans
    (mul_le_mul h140 hsum_a (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  simpa only [shellPolyWeight] using hres

private lemma shellPolyWeight_l2_diff {a b M_V L_V ω ω' δ T₀ : ℝ}
    (ha : 0 < a) (hab : a < b) (_hMV : 0 ≤ M_V) (hLV : 0 ≤ L_V) (hT : 0 < T₀)
    (hω_lo : 0 ≤ ω) (hω'_lo : 0 ≤ ω') (hδ : |ω - ω'| ≤ δ) (hδ1 : δ ≤ 1)
    (hX_ge : 8 ≤ a * (Real.exp (min ω ω') * T₀ / (2 * Real.pi)))
    {V : ℝ → ℝ} (hV_bd : ∀ x ∈ Set.Icc a b, |V x| ≤ M_V)
    (hV_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |V x - V y| ≤ L_V * |x - y|) :
    (1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) *
        ‖shellPolyWeight a b V ω T₀ t - shellPolyWeight a b V ω' T₀ t‖ ^ 2 ≤
      (3 + 30 * b * Real.exp (max ω ω')) *
        ((6 * M_V ^ 2 + 4 * L_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2)) *
          (δ + 4 * Real.pi / (a * T₀))) := by
  have hb_pos : 0 < b := lt_trans ha hab
  set E_max : ℝ := Real.exp (max ω ω')
  set X₁ := Real.exp ω * T₀ / (2 * Real.pi)
  set X₂ := Real.exp ω' * T₀ / (2 * Real.pi)
  set I₁ := Finset.Ioc ⌊a * X₁⌋₊ ⌊b * X₁⌋₊
  set I₂ := Finset.Ioc ⌊a * X₂⌋₊ ⌊b * X₂⌋₊
  set M₁ : ℕ := min ⌊a * X₁⌋₊ ⌊a * X₂⌋₊
  set M₂ : ℕ := max ⌊b * X₁⌋₊ ⌊b * X₂⌋₊
  have hX₁_pos : 0 < X₁ := by positivity
  have hX₂_pos : 0 < X₂ := by positivity
  have haX_ge8 : 8 ≤ min (a * X₁) (a * X₂) := by
    have heq : min (a * X₁) (a * X₂) = a * (Real.exp (min ω ω') * T₀ / (2 * Real.pi)) := by
      dsimp only [X₁, X₂]
      rcases le_total ω ω' with h | h
      · rw [min_eq_left h, min_eq_left (by gcongr)]
      · rw [min_eq_right h, min_eq_right (by gcongr)]
    rw [heq]; exact hX_ge
  have hM₁_ge1 : 1 ≤ M₁ := by
    have h1 : 8 ≤ a * X₁ := haX_ge8.trans (min_le_left _ _)
    have h2 : 8 ≤ a * X₂ := haX_ge8.trans (min_le_right _ _)
    exact le_min (Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ a * X₁))
      (Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ a * X₂))
  have hM₂_le : (M₂ : ℝ) / T₀ ≤ b * E_max / (2 * Real.pi) := by
    have h1 : (⌊b * X₁⌋₊ : ℝ) ≤ b * E_max * T₀ / (2 * Real.pi) :=
      (Nat.floor_le (by positivity)).trans (by dsimp only [X₁, E_max]; rw [← mul_div_assoc, ← mul_assoc]; gcongr; exact le_max_left _ _)
    have h2 : (⌊b * X₂⌋₊ : ℝ) ≤ b * E_max * T₀ / (2 * Real.pi) :=
      (Nat.floor_le (by positivity)).trans (by dsimp only [X₂, E_max]; rw [← mul_div_assoc, ← mul_assoc]; gcongr; exact le_max_right _ _)
    have hM2r : (M₂ : ℝ) ≤ b * E_max * T₀ / (2 * Real.pi) := by
      dsimp only [M₂]; push_cast; exact max_le h1 h2
    rw [div_le_iff₀ hT]; exact hM2r.trans_eq (by ring)
  have h140 : 3 + 140 * (M₂ : ℝ) / T₀ ≤ 3 + 30 * b * E_max := by
    have h1 : 140 * ((M₂ : ℝ) / T₀) ≤ 140 * (b * E_max / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hM₂_le (by norm_num)
    have h2 : 140 / (2 * Real.pi) ≤ 30 := by
      rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
    have h3 : 140 * (b * E_max / (2 * Real.pi)) = (140 / (2 * Real.pi)) * (b * E_max) := by ring
    have h4 : (140 / (2 * Real.pi)) * (b * E_max) ≤ 30 * (b * E_max) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith [show 140 * (M₂ : ℝ) / T₀ = 140 * ((M₂ : ℝ) / T₀) by ring]
  set U := I₁ ∪ I₂
  have hU_sub : U ⊆ Finset.Ioc M₁ M₂ := Finset.union_subset
    (fun n hn => Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (min_le_left _ _) (Finset.mem_Ioc.mp hn).1,
      (Finset.mem_Ioc.mp hn).2.trans (le_max_left _ _)⟩)
    (fun n hn => Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (min_le_right _ _) (Finset.mem_Ioc.mp hn).1,
      (Finset.mem_Ioc.mp hn).2.trans (le_max_right _ _)⟩)
  let a_diff : ℕ → ℂ := fun n =>
    (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((((if n ∈ I₁ then V ((n : ℝ) / X₁) else 0) -
        (if n ∈ I₂ then V ((n : ℝ) / X₂) else 0) : ℝ) : ℂ))
  have hdiff_eq : ∀ t : ℝ, shellPolyWeight a b V ω T₀ t - shellPolyWeight a b V ω' T₀ t =
      ∑ n ∈ U, a_diff n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := fun t => by
    unfold shellPolyWeight
    have hs1 : ∑ n ∈ I₁, (ArithmeticFunction.moebius n : ℂ) *
          ((V ((n : ℝ) / X₁) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        ∑ n ∈ U, (if n ∈ I₁ then (ArithmeticFunction.moebius n : ℂ) *
          ((V ((n : ℝ) / X₁) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) else 0) := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun n _ hn => by simp only [hn, ↓reduceIte])]
      exact Finset.sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]
    have hs2 : ∑ n ∈ I₂, (ArithmeticFunction.moebius n : ℂ) *
          ((V ((n : ℝ) / X₂) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        ∑ n ∈ U, (if n ∈ I₂ then (ArithmeticFunction.moebius n : ℂ) *
          ((V ((n : ℝ) / X₂) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) else 0) := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun n _ hn => by simp only [hn, ↓reduceIte])]
      exact Finset.sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [a_diff]; split_ifs <;> push_cast <;> ring
  simp_rw [hdiff_eq]
  have hl2 := fejer_dirichlet_l2_bound hT hM₁_ge1 hU_sub a_diff
  have hsum_diff : ∑ n ∈ U, ‖a_diff n‖ ^ 2 ≤
      (6 * M_V ^ 2 + 4 * L_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2)) *
        (δ + 4 * Real.pi / (a * T₀)) := by
      have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans hδ
      have hexp2 : Real.exp δ - 1 ≤ 2 * δ := by
        by_cases hδ0 : δ = 0
        · subst hδ0; simp
        · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
          have hsec := convexOn_exp.secant_mono (Set.mem_univ (0 : ℝ)) (Set.mem_univ δ)
            (Set.mem_univ (1 : ℝ)) (ne_of_gt hδ_pos) (by norm_num) hδ1
          simp only [Real.exp_zero, sub_zero, div_one] at hsec
          rw [div_le_iff₀ hδ_pos] at hsec
          nlinarith [Real.exp_one_lt_d9]
      have hsymdiff_harm : ∀ {u₁ u₂ : ℝ}, 8 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ Real.exp δ * u₁ →
          ∑ n ∈ Finset.Ioc ⌊u₁⌋₊ ⌊u₂⌋₊, (1 : ℝ) / (n : ℝ) ≤ 2 * δ + 1 / u₁ := fun {u₁ u₂} hu₁ hu12 hu2 => by
        have hcard : (((Finset.Ioc ⌊u₁⌋₊ ⌊u₂⌋₊).card : ℕ) : ℝ) ≤ (u₂ - u₁) + 1 := by
          rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hu12)]
          linarith [Nat.floor_le (by linarith : 0 ≤ u₂), Nat.lt_floor_add_one u₁]
        calc ∑ n ∈ Finset.Ioc ⌊u₁⌋₊ ⌊u₂⌋₊, (1 : ℝ) / (n : ℝ)
            ≤ ∑ _n ∈ Finset.Ioc ⌊u₁⌋₊ ⌊u₂⌋₊, (1 : ℝ) / u₁ := Finset.sum_le_sum fun n hn =>
              one_div_le_one_div_of_le (by linarith) ((Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hn).1).le
          _ = (((Finset.Ioc ⌊u₁⌋₊ ⌊u₂⌋₊).card : ℕ) : ℝ) / u₁ := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ ((u₂ - u₁) + 1) / u₁ := div_le_div_of_nonneg_right hcard (by linarith)
          _ ≤ ((Real.exp δ - 1) * u₁ + 1) / u₁ := div_le_div_of_nonneg_right (by linarith) (by linarith)
          _ = (Real.exp δ - 1) + 1 / u₁ := by field_simp [(show (0 : ℝ) < u₁ by linarith).ne']
          _ ≤ 2 * δ + 1 / u₁ := by linarith
      have hpartU : ∑ n ∈ U, ‖a_diff n‖ ^ 2 =
          (∑ n ∈ I₁ ∩ I₂, ‖a_diff n‖ ^ 2) + (∑ n ∈ U \ (I₁ ∩ I₂), ‖a_diff n‖ ^ 2) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; exact (Finset.union_sdiff_of_subset (Finset.inter_subset_left.trans Finset.subset_union_left)).symm
      rw [hpartU]
      have hinter_bd : ∑ n ∈ I₁ ∩ I₂, ‖a_diff n‖ ^ 2 ≤
          4 * L_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2) * δ := by
        calc ∑ n ∈ I₁ ∩ I₂, ‖a_diff n‖ ^ 2
            ≤ ∑ n ∈ I₁ ∩ I₂, (4 * L_V ^ 2 * b ^ 2 * δ) * ((1 : ℝ) / (n : ℝ)) := Finset.sum_le_sum fun n hn => by
              have h1 := (Finset.mem_inter.mp hn).1
              have h2 := (Finset.mem_inter.mp hn).2
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp h1).1; omega)
              have hx1 : (n : ℝ) / X₁ ∈ Set.Icc a b :=
                ⟨(le_div_iff₀ hX₁_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h1).1).le,
                 (div_le_iff₀ hX₁_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h1).2)⟩
              have hx2 : (n : ℝ) / X₂ ∈ Set.Icc a b :=
                ⟨(le_div_iff₀ hX₂_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h2).1).le,
                 (div_le_iff₀ hX₂_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h2).2)⟩
              have hdx : |(n : ℝ) / X₁ - (n : ℝ) / X₂| ≤ 2 * b * δ := by
                have hrat : (n : ℝ) / X₁ - (n : ℝ) / X₂ = ((n : ℝ) / X₁) * (1 - Real.exp (ω - ω')) := by
                  dsimp only [X₁, X₂]; rw [Real.exp_sub]
                  field_simp [(Real.exp_pos ω).ne', (Real.exp_pos ω').ne', hT.ne', Real.pi_ne_zero]
                have hrat2 : (n : ℝ) / X₂ - (n : ℝ) / X₁ = ((n : ℝ) / X₂) * (1 - Real.exp (ω' - ω)) := by
                  dsimp only [X₁, X₂]; rw [Real.exp_sub]
                  field_simp [(Real.exp_pos ω).ne', (Real.exp_pos ω').ne', hT.ne', Real.pi_ne_zero]
                rcases le_total ω ω' with hww | hww
                · rw [abs_sub_comm, hrat2, abs_mul, abs_of_pos (div_pos hn_pos hX₂_pos)]
                  have he : |1 - Real.exp (ω' - ω)| = Real.exp (ω' - ω) - 1 := by
                    rw [abs_of_nonpos (by linarith [Real.one_le_exp (by linarith : 0 ≤ ω' - ω)])]; ring
                  rw [he]
                  have hle : Real.exp (ω' - ω) - 1 ≤ 2 * δ :=
                    (sub_le_sub_right (Real.exp_le_exp.mpr (by rw [abs_of_nonpos (by linarith)] at hδ; linarith)) 1).trans hexp2
                  calc ((n : ℝ) / X₂) * (Real.exp (ω' - ω) - 1) ≤ b * (2 * δ) :=
                        mul_le_mul hx2.2 hle (by linarith [Real.one_le_exp (by linarith : 0 ≤ ω' - ω)]) (lt_trans ha hab).le
                    _ = 2 * b * δ := by ring
                · rw [hrat, abs_mul, abs_of_pos (div_pos hn_pos hX₁_pos)]
                  have he : |1 - Real.exp (ω - ω')| = Real.exp (ω - ω') - 1 := by
                    rw [abs_of_nonpos (by linarith [Real.one_le_exp (by linarith : 0 ≤ ω - ω')])]; ring
                  rw [he]
                  have hle : Real.exp (ω - ω') - 1 ≤ 2 * δ :=
                    (sub_le_sub_right (Real.exp_le_exp.mpr (by rw [abs_of_nonneg (by linarith)] at hδ; linarith)) 1).trans hexp2
                  calc ((n : ℝ) / X₁) * (Real.exp (ω - ω') - 1) ≤ b * (2 * δ) :=
                        mul_le_mul hx1.2 hle (by linarith [Real.one_le_exp (by linarith : 0 ≤ ω - ω')]) (lt_trans ha hab).le
                    _ = 2 * b * δ := by ring
              have hVdiff : |V ((n : ℝ) / X₁) - V ((n : ℝ) / X₂)| ^ 2 ≤ 4 * L_V ^ 2 * b ^ 2 * δ := by
                have h1' : |V ((n : ℝ) / X₁) - V ((n : ℝ) / X₂)| ≤ 2 * L_V * b * δ :=
                  (hV_lip _ hx1 _ hx2).trans (by nlinarith [hdx])
                have h2' := pow_le_pow_left₀ (abs_nonneg _) h1' 2
                have hδ2 : δ ^ 2 ≤ δ := by nlinarith
                calc |V ((n : ℝ) / X₁) - V ((n : ℝ) / X₂)| ^ 2 ≤ (2 * L_V * b * δ) ^ 2 := h2'
                  _ = 4 * L_V ^ 2 * b ^ 2 * δ ^ 2 := by ring
                  _ ≤ 4 * L_V ^ 2 * b ^ 2 * δ := mul_le_mul_of_nonneg_left hδ2 (by positivity)
              dsimp only [a_diff]
              simp only [h1, h2, ↓reduceIte]
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
                abs_of_pos (Real.rpow_pos_of_pos hn_pos _), ← Real.rpow_natCast ((n : ℝ) ^ _),
                ← Real.rpow_mul hn_pos.le, show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num,
                Real.rpow_neg_one, ← one_div]
              have hmu1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ^ 2 ≤ 1 := by
                have := norm_moebius_complex_le_one n
                nlinarith [norm_nonneg (ArithmeticFunction.moebius n : ℂ)]
              calc ‖(ArithmeticFunction.moebius n : ℂ)‖ ^ 2 * (1 / (n : ℝ)) *
                    |V ((n : ℝ) / X₁) - V ((n : ℝ) / X₂)| ^ 2
                  ≤ 1 * (1 / (n : ℝ)) * (4 * L_V ^ 2 * b ^ 2 * δ) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hmu1 (by positivity)) hVdiff (sq_nonneg _) (by positivity)
                _ = (4 * L_V ^ 2 * b ^ 2 * δ) * (1 / (n : ℝ)) := by ring
          _ = (4 * L_V ^ 2 * b ^ 2 * δ) * ∑ n ∈ I₁ ∩ I₂, (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ (4 * L_V ^ 2 * b ^ 2 * δ) * ∑ n ∈ I₁, (1 : ℝ) / (n : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => by positivity)
                (by positivity)
          _ ≤ (4 * L_V ^ 2 * b ^ 2 * δ) * (Real.log (b / a) + 2) := by
              have h1 := harm_Ioc_log_add_two (u := a * X₁) (v := b * X₁) (by linarith [haX_ge8.trans (min_le_left _ _)])
                (mul_le_mul_of_nonneg_right hab.le hX₁_pos.le)
              rw [mul_div_mul_right b a hX₁_pos.ne'] at h1
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 4 * L_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2) * δ := by ring
      have hsym_bd : ∑ n ∈ U \ (I₁ ∩ I₂), ‖a_diff n‖ ^ 2 ≤
          6 * M_V ^ 2 * (δ + 4 * Real.pi / (a * T₀)) := by
        set X_min := min X₁ X₂
        set X_max := max X₁ X₂
        have hsub_bd : U \ (I₁ ∩ I₂) ⊆
            Finset.Ioc ⌊a * X_min⌋₊ ⌊a * X_max⌋₊ ∪ Finset.Ioc ⌊b * X_min⌋₊ ⌊b * X_max⌋₊ := by
          intro n hn
          have hU_m := (Finset.mem_sdiff.mp hn).1
          have hnotI := (Finset.mem_sdiff.mp hn).2
          simp only [U, Finset.mem_union, Finset.mem_inter, not_and_or, Finset.mem_Ioc] at hU_m hnotI ⊢
          have hmin_a : ⌊a * X_min⌋₊ = min ⌊a * X₁⌋₊ ⌊a * X₂⌋₊ := by
            dsimp only [X_min]; rcases le_total X₁ X₂ with h | h
            · rw [min_eq_left h, min_eq_left (Nat.floor_mono (mul_le_mul_of_nonneg_left h ha.le))]
            · rw [min_eq_right h, min_eq_right (Nat.floor_mono (mul_le_mul_of_nonneg_left h ha.le))]
          have hmax_a : ⌊a * X_max⌋₊ = max ⌊a * X₁⌋₊ ⌊a * X₂⌋₊ := by
            dsimp only [X_max]; rcases le_total X₁ X₂ with h | h
            · rw [max_eq_right h, max_eq_right (Nat.floor_mono (mul_le_mul_of_nonneg_left h ha.le))]
            · rw [max_eq_left h, max_eq_left (Nat.floor_mono (mul_le_mul_of_nonneg_left h ha.le))]
          have hmin_b : ⌊b * X_min⌋₊ = min ⌊b * X₁⌋₊ ⌊b * X₂⌋₊ := by
            dsimp only [X_min]; rcases le_total X₁ X₂ with h | h
            · rw [min_eq_left h, min_eq_left (Nat.floor_mono (mul_le_mul_of_nonneg_left h hb_pos.le))]
            · rw [min_eq_right h, min_eq_right (Nat.floor_mono (mul_le_mul_of_nonneg_left h hb_pos.le))]
          have hmax_b : ⌊b * X_max⌋₊ = max ⌊b * X₁⌋₊ ⌊b * X₂⌋₊ := by
            dsimp only [X_max]; rcases le_total X₁ X₂ with h | h
            · rw [max_eq_right h, max_eq_right (Nat.floor_mono (mul_le_mul_of_nonneg_left h hb_pos.le))]
            · rw [max_eq_left h, max_eq_left (Nat.floor_mono (mul_le_mul_of_nonneg_left h hb_pos.le))]
          rw [hmin_a, hmax_a, hmin_b, hmax_b]
          rcases hU_m with h1m | h2m
          · rcases hnotI with h1 | h2
            · exfalso; exact h1 h1m
            · have ⟨h1a, h1b⟩ := Finset.mem_Ioc.mp h1m
              rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at h2
              rcases h2 with hle | hgt
              · left; exact ⟨lt_of_le_of_lt (min_le_left _ _) h1a, hle.trans (le_max_right _ _)⟩
              · right; exact ⟨lt_of_le_of_lt (min_le_right _ _) hgt, h1b.trans (le_max_left _ _)⟩
          · rcases hnotI with h1 | h2
            · have ⟨h2a, h2b⟩ := Finset.mem_Ioc.mp h2m
              rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at h1
              rcases h1 with hle | hgt
              · left; exact ⟨lt_of_le_of_lt (min_le_right _ _) h2a, hle.trans (le_max_left _ _)⟩
              · right; exact ⟨lt_of_le_of_lt (min_le_left _ _) hgt, h2b.trans (le_max_right _ _)⟩
            · exfalso; exact h2 h2m
        have hX_rat : X_max ≤ Real.exp δ * X_min := by
          have heq : X_max = Real.exp |ω - ω'| * X_min := by
            dsimp only [X_max, X_min, X₁, X₂]
            rcases le_total ω ω' with h | h
            · rw [abs_of_nonpos (by linarith), max_eq_right (by gcongr), min_eq_left (by gcongr)]
              rw [show -(ω - ω') = ω' - ω by ring, Real.exp_sub]
              field_simp [(Real.exp_pos ω).ne', Real.pi_ne_zero]
            · rw [abs_of_nonneg (by linarith), max_eq_left (by gcongr), min_eq_right (by gcongr)]
              rw [Real.exp_sub]; field_simp [(Real.exp_pos ω').ne', Real.pi_ne_zero]
          rw [heq]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hδ) (by positivity)
        have haX_min : 8 ≤ a * X_min := by
          have : a * X_min = min (a * X₁) (a * X₂) := by dsimp only [X_min]; exact mul_min_of_nonneg _ _ ha.le
          rw [this]; exact haX_ge8
        have hbX_min : 8 ≤ b * X_min := haX_min.trans (mul_le_mul_of_nonneg_right hab.le (by positivity))
        have h1_a := hsymdiff_harm haX_min (mul_le_mul_of_nonneg_left min_le_max ha.le)
          (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hX_rat ha.le)
        have h1_b := hsymdiff_harm hbX_min (mul_le_mul_of_nonneg_left min_le_max (lt_trans ha hab).le)
          (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hX_rat (lt_trans ha hab).le)
        have hX_min_ge : T₀ / (2 * Real.pi) ≤ X_min := by
          have h1 : T₀ / (2 * Real.pi) ≤ X₁ := by
            dsimp only [X₁]; have := Real.one_le_exp hω_lo
            have : 1 * T₀ / (2 * Real.pi) ≤ Real.exp ω * T₀ / (2 * Real.pi) := by gcongr
            simpa using this
          have h2 : T₀ / (2 * Real.pi) ≤ X₂ := by
            dsimp only [X₂]; have := Real.one_le_exp hω'_lo
            have : 1 * T₀ / (2 * Real.pi) ≤ Real.exp ω' * T₀ / (2 * Real.pi) := by gcongr
            simpa using this
          exact le_min h1 h2
        have hinv_a : 1 / (a * X_min) ≤ 2 * Real.pi / (a * T₀) := by
          have ha_lo : a * T₀ / (2 * Real.pi) ≤ a * X_min := by
            have := mul_le_mul_of_nonneg_left hX_min_ge ha.le; linarith [show a * (T₀ / (2 * Real.pi)) = a * T₀ / (2 * Real.pi) by ring]
          calc 1 / (a * X_min) ≤ 1 / (a * T₀ / (2 * Real.pi)) := one_div_le_one_div_of_le (by positivity) ha_lo
            _ = 2 * Real.pi / (a * T₀) := by field_simp [ha.ne', hT.ne', Real.pi_ne_zero]
        have hinv_b : 1 / (b * X_min) ≤ 1 / (a * X_min) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hab.le (by positivity))
        have hpt_sym : ∀ n ∈ U \ (I₁ ∩ I₂), ‖a_diff n‖ ^ 2 ≤ M_V ^ 2 * ((1 : ℝ) / (n : ℝ)) := fun n hn => by
          have hU_m := (Finset.mem_sdiff.mp hn).1
          have hnotI := (Finset.mem_sdiff.mp hn).2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            rcases Finset.mem_union.mp hU_m with h1 | h2
            · exact Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp h1).1; omega)
            · exact Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp h2).1; omega)
          have hdiff_le : |(if n ∈ I₁ then V ((n : ℝ) / X₁) else 0) -
              (if n ∈ I₂ then V ((n : ℝ) / X₂) else 0)| ≤ M_V := by
            rcases Finset.mem_union.mp hU_m with h1 | h2
            · have h2n : n ∉ I₂ := fun h2 => hnotI (Finset.mem_inter.mpr ⟨h1, h2⟩)
              simp only [h1, h2n, ↓reduceIte, sub_zero]
              exact hV_bd _ ⟨(le_div_iff₀ hX₁_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h1).1).le,
                (div_le_iff₀ hX₁_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h1).2)⟩
            · by_cases h1 : n ∈ I₁
              · exfalso; exact hnotI (Finset.mem_inter.mpr ⟨h1, h2⟩)
              · simp only [h1, h2, ↓reduceIte, zero_sub, abs_neg]
                exact hV_bd _ ⟨(le_div_iff₀ hX₂_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h2).1).le,
                  (div_le_iff₀ hX₂_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h2).2)⟩
          dsimp only [a_diff]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
            ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
            show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, ← one_div]
          have hmu1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ^ 2 ≤ 1 := by
            have := norm_moebius_complex_le_one n
            nlinarith [norm_nonneg (ArithmeticFunction.moebius n : ℂ)]
          have hV2 := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
          calc ‖(ArithmeticFunction.moebius n : ℂ)‖ ^ 2 * (1 / (n : ℝ)) * _ ^ 2
              ≤ 1 * (1 / (n : ℝ)) * M_V ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hmu1 (by positivity)) hV2 (sq_nonneg _) (by positivity)
            _ = M_V ^ 2 * (1 / (n : ℝ)) := by ring
        calc ∑ n ∈ U \ (I₁ ∩ I₂), ‖a_diff n‖ ^ 2
            ≤ ∑ n ∈ U \ (I₁ ∩ I₂), M_V ^ 2 * ((1 : ℝ) / (n : ℝ)) := Finset.sum_le_sum hpt_sym
          _ = M_V ^ 2 * ∑ n ∈ U \ (I₁ ∩ I₂), (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ M_V ^ 2 * ∑ n ∈ Finset.Ioc ⌊a * X_min⌋₊ ⌊a * X_max⌋₊ ∪
                Finset.Ioc ⌊b * X_min⌋₊ ⌊b * X_max⌋₊, (1 : ℝ) / (n : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_bd fun _ _ _ => by positivity) (sq_nonneg _)
          _ ≤ M_V ^ 2 * ((∑ n ∈ Finset.Ioc ⌊a * X_min⌋₊ ⌊a * X_max⌋₊, (1 : ℝ) / (n : ℝ)) +
                (∑ n ∈ Finset.Ioc ⌊b * X_min⌋₊ ⌊b * X_max⌋₊, (1 : ℝ) / (n : ℝ))) := by
              have hu := Finset.sum_union_inter
                (s₁ := Finset.Ioc ⌊a * X_min⌋₊ ⌊a * X_max⌋₊)
                (s₂ := Finset.Ioc ⌊b * X_min⌋₊ ⌊b * X_max⌋₊)
                (f := fun n => (1 : ℝ) / (n : ℝ))
              have hnn : 0 ≤ ∑ n ∈ Finset.Ioc ⌊a * X_min⌋₊ ⌊a * X_max⌋₊ ∩
                  Finset.Ioc ⌊b * X_min⌋₊ ⌊b * X_max⌋₊, (1 : ℝ) / (n : ℝ) :=
                Finset.sum_nonneg fun _ _ => by positivity
              exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ ≤ M_V ^ 2 * ((2 * δ + 1 / (a * X_min)) + (2 * δ + 1 / (b * X_min))) :=
              mul_le_mul_of_nonneg_left (by linarith [h1_a, h1_b]) (sq_nonneg _)
          _ ≤ M_V ^ 2 * (4 * δ + 4 * Real.pi / (a * T₀)) := by
              have h4 : 2 * δ + 1 / (a * X_min) + (2 * δ + 1 / (b * X_min)) ≤ 4 * δ + 4 * Real.pi / (a * T₀) := by
                linarith [hinv_a, hinv_b, show 2 * (2 * Real.pi / (a * T₀)) = 4 * Real.pi / (a * T₀) by ring]
              exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
          _ ≤ 6 * M_V ^ 2 * (δ + 4 * Real.pi / (a * T₀)) := by
              have hpi_p : (0 : ℝ) < 4 * Real.pi / (a * T₀) := by positivity
              nlinarith only [sq_nonneg M_V, hδ_nn, hpi_p]
      have hlog_nn : 0 ≤ Real.log (b / a) + 2 := by
        linarith [Real.log_pos ((one_lt_div ha).mpr hab)]
      have hterm_nn : 0 ≤ 4 * L_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2) := by positivity
      have hpi_nn : 0 ≤ 4 * Real.pi / (a * T₀) := by positivity
      nlinarith only [hinter_bd, hsym_bd, hterm_nn, hpi_nn]
  exact hl2.trans (mul_le_mul h140 hsum_diff (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-- `L²` norm and `ω`-perturbation bounds for `shellPolyWeight` via `fejer_dirichlet_l2_bound`. -/
theorem shellPolyWeight_l2_bounds {a b M_V L_V ω ω' δ T₀ : ℝ}
    (ha : 0 < a) (hab : a < b) (hMV : 0 ≤ M_V) (hLV : 0 ≤ L_V) (hT : 0 < T₀)
    (hω_lo : 0 ≤ ω) (hω'_lo : 0 ≤ ω') (hδ : |ω - ω'| ≤ δ) (hδ1 : δ ≤ 1)
    (hX_ge : 8 ≤ a * (Real.exp (min ω ω') * T₀ / (2 * Real.pi)))
    {V : ℝ → ℝ} (hV_bd : ∀ x ∈ Set.Icc a b, |V x| ≤ M_V)
    (hV_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |V x - V y| ≤ L_V * |x - y|) :
    let E_max : ℝ := Real.exp (max ω ω')
    ((1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) * ‖shellPolyWeight a b V ω T₀ t‖ ^ 2 ≤
      (3 + 30 * b * E_max) * (M_V ^ 2 * (Real.log (b / a) + 2))) ∧
    ((1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) *
        ‖shellPolyWeight a b V ω T₀ t - shellPolyWeight a b V ω' T₀ t‖ ^ 2 ≤
      (3 + 30 * b * E_max) *
        ((6 * M_V ^ 2 + 4 * L_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2)) *
          (δ + 4 * Real.pi / (a * T₀)))) :=
  ⟨shellPolyWeight_l2_norm ha hab hMV hT hX_ge hV_bd,
   shellPolyWeight_l2_diff ha hab hMV hLV hT hω_lo hω'_lo hδ hδ1 hX_ge hV_bd hV_lip⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `shellPolyWeight_l2_bounds` applies at `a = 1, b = 2, V = 1, ω = ω' = 2, δ = 1, T₀ = 100`. -/
example :
    ((1 / (100 : ℝ)) * ∫ t in (100 : ℝ)..(2 * 100),
      fejerWindow ((t - 100) / 100) * ‖shellPolyWeight 1 2 (fun _ => 1) 2 100 t‖ ^ 2) ≤
    (3 + 30 * 2 * Real.exp (max (2 : ℝ) 2)) * ((1 : ℝ) ^ 2 * (Real.log (2 / 1) + 2)) :=
  (shellPolyWeight_l2_bounds (a := 1) (b := 2) (M_V := 1) (L_V := 0) (ω := 2) (ω' := 2) (δ := 1)
    (T₀ := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      rw [min_self, one_mul, le_div_iff₀ (by positivity)]
      have he2 : (7 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      nlinarith [Real.pi_lt_four])
    (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)).1

end BallotBessel.ChowlaShell
