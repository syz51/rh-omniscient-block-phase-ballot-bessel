/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TwoSidedLargeTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Shift Abel Summation Bound (`TwoSidedSingleShift`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) unified
Abel-summation bound for a single positive shift `h ≥ 1` (`m = n + h`) in the 2-sided Plancherel
shell covariance expansion, handling both overlapping and disjoint shells simultaneously.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-! ## Part 3: Small-Shift Abel Bound & Master Fixed-Pair Decomposition -/

private lemma rpow_neg_half_diff_le {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) - (x + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 / (2 * x * Real.sqrt x) := by
  have hsq_x : x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x := by
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, one_div]
  have hsq_x1 : (x + 1) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (x + 1) := by
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
  rw [hsq_x, hsq_x1]
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsx1 : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
  have hconj : 1 / Real.sqrt x - 1 / Real.sqrt (x + 1) =
      1 / (Real.sqrt x * Real.sqrt (x + 1) * (Real.sqrt x + Real.sqrt (x + 1))) := by
    have hdiff : Real.sqrt (x + 1) ^ 2 - Real.sqrt x ^ 2 = 1 := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hx.le]; ring
    field_simp [hsx.ne', hsx1.ne', (show Real.sqrt x + Real.sqrt (x + 1) ≠ 0 by positivity)]
    nlinarith only [hdiff]
  rw [hconj]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hle_s : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hle_prod : x ≤ Real.sqrt x * Real.sqrt (x + 1) :=
    calc x = Real.sqrt x * Real.sqrt x := hxx.symm
      _ ≤ Real.sqrt x * Real.sqrt (x + 1) := mul_le_mul_of_nonneg_left hle_s hsx.le
  nlinarith only [hsx, hle_s, hxx, hle_prod]

private lemma rpow_pair_diff_le {A : ℝ} (hA_pos : 0 < A) {u h : ℕ} (hu_ge1 : 1 ≤ u) (huA : A < (u : ℝ)) :
    |(u : ℝ) ^ (-(1 / 2 : ℝ)) * ((u + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) -
      ((u + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((u + 1 + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))| ≤ 1 / A ^ 2 := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_ge1
  have huh_pos : (0 : ℝ) < ((u + h : ℕ) : ℝ) := by positivity
  have hge : ((u + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((u + 1 + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (u : ℝ) ^ (-(1 / 2 : ℝ)) * ((u + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul (Real.rpow_le_rpow_of_nonpos hu_pos (by push_cast; linarith) (by norm_num))
      (Real.rpow_le_rpow_of_nonpos huh_pos (by push_cast; linarith) (by norm_num))
      (by positivity) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  rw [show (u : ℝ) ^ (-(1 / 2 : ℝ)) * ((u + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) -
      ((u + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((u + 1 + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
    ((u : ℝ) ^ (-(1 / 2 : ℝ)) - ((u + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * ((u + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) +
    ((u + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (((u + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((u + 1 + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) by ring]
  have hd1 := rpow_neg_half_diff_le hu_pos
  have hd2 := rpow_neg_half_diff_le huh_pos
  have hu_c : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
  have huh_c : ((u + 1 + h : ℕ) : ℝ) = ((u + h : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hu_c, huh_c]
  have hs_u : ((u + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / Real.sqrt (u : ℝ) := by
    rw [Real.rpow_neg huh_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hu_pos)
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right u h))
  have hs_u1 : ((u : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 / Real.sqrt (u : ℝ) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hu_pos) (Real.sqrt_le_sqrt (by linarith))
  have hd2' : ((u + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - (((u + h : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
      1 / (2 * (u : ℝ) * Real.sqrt (u : ℝ)) :=
    hd2.trans (one_div_le_one_div_of_le (by positivity) (by
      have hle : (u : ℝ) ≤ ((u + h : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right u h
      have hle2 : 2 * (u : ℝ) ≤ 2 * ((u + h : ℕ) : ℝ) := by linarith only [hle]
      exact mul_le_mul hle2 (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) (by positivity)))
  have h2_nn : 0 ≤ ((u + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - (((u + h : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos huh_pos (by linarith) (by norm_num))
  have ht1 := mul_le_mul hd1 hs_u (by positivity) (by positivity)
  have ht2 := mul_le_mul hs_u1 hd2' h2_nn (by positivity)
  have hsq_eq : (1 / (2 * (u : ℝ) * Real.sqrt (u : ℝ))) * (1 / Real.sqrt (u : ℝ)) = 1 / (2 * (u : ℝ) ^ 2) := by
    have hsq := Real.mul_self_sqrt hu_pos.le
    field_simp [hu_pos.ne', (Real.sqrt_pos.mpr hu_pos).ne']; nlinarith only [hsq]
  have hsq_eq2 : (1 / Real.sqrt (u : ℝ)) * (1 / (2 * (u : ℝ) * Real.sqrt (u : ℝ))) = 1 / (2 * (u : ℝ) ^ 2) := by
    rw [mul_comm, hsq_eq]
  have hsum_u : 1 / (u : ℝ) ^ 2 ≤ 1 / A ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hA_pos.le huA.le 2)
  have hhalf : 1 / (2 * (u : ℝ) ^ 2) + 1 / (2 * (u : ℝ) ^ 2) = 1 / (u : ℝ) ^ 2 := by ring
  linarith only [ht1, ht2, hsq_eq, hsq_eq2, hsum_u, hhalf]

set_option maxHeartbeats 600000 in
/-- Bounds a single positive shift `h ≥ 1` (`m = n + h`) by `abelErr h c_A c_B T₀` + boundary `O(h / A)`. -/
lemma two_sided_single_shift_bound {a b M_V L_V T₀ ω₁ ω₂ : ℝ} {h : ℕ}
    (ha : 0 < a) (hab : a < b) (hMV : 0 ≤ M_V) (hLV : 0 ≤ L_V) (hT : 0 < T₀)
    (hω1 : 0 ≤ ω₁) (hω2 : 0 ≤ ω₂) (hh : 1 ≤ h)
    (hX_ge : 8 ≤ a * (Real.exp (min ω₁ ω₂) * T₀ / (2 * Real.pi)))
    {V : ℝ → ℝ} (hV_bd : ∀ x ∈ Set.Icc a b, |V x| ≤ M_V)
    (hV_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |V x - V y| ≤ L_V * |x - y|) :
    let X₁ : ℝ := Real.exp ω₁ * T₀ / (2 * Real.pi)
    let X₂ : ℝ := Real.exp ω₂ * T₀ / (2 * Real.pi)
    let I₁ := Finset.Ioc ⌊a * X₁⌋₊ ⌊b * X₁⌋₊
    let I₂ := Finset.Ioc ⌊a * X₂⌋₊ ⌊b * X₂⌋₊
    let c_A : ℝ := max (a * Real.exp ω₁) (a * Real.exp ω₂) / (2 * Real.pi)
    let c_B : ℝ := min (b * Real.exp ω₁) (b * Real.exp ω₂) / (2 * Real.pi)
    let g : ℕ → ℂ := fun n =>
      ((V ((n : ℝ) / X₁) * V (((n + h : ℕ) : ℝ) / X₂) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) *
        pairKernel T₀ n (n + h)
    ‖∑ n ∈ I₁.filter (fun n => n + h ∈ I₂),
        (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ) : ℝ) : ℂ) * g n‖ ≤
      (4 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ +
      (if c_A < c_B then
        (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 *
          (h : ℝ) * abelErr h c_A c_B T₀ else 0) := by
  intro X₁ X₂ I₁ I₂ c_A c_B g
  have hb_pos : 0 < b := lt_trans ha hab
  have hX₁_pos : 0 < X₁ := by positivity
  have hX₂_pos : 0 < X₂ := by positivity
  set A : ℝ := c_A * T₀
  set B : ℝ := c_B * T₀
  have hA_eq : A = max (a * X₁) (a * X₂) := by
    dsimp only [A, c_A, X₁, X₂]
    rcases le_total (a * Real.exp ω₁) (a * Real.exp ω₂) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ T₀ / (2 * Real.pi) by positivity); linarith [
          show a * Real.exp ω₁ * (T₀ / (2 * Real.pi)) = a * (Real.exp ω₁ * T₀ / (2 * Real.pi)) by ring,
          show a * Real.exp ω₂ * (T₀ / (2 * Real.pi)) = a * (Real.exp ω₂ * T₀ / (2 * Real.pi)) by ring])]
      ring
    · rw [max_eq_left h1, max_eq_left (by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ T₀ / (2 * Real.pi) by positivity); linarith [
          show a * Real.exp ω₁ * (T₀ / (2 * Real.pi)) = a * (Real.exp ω₁ * T₀ / (2 * Real.pi)) by ring,
          show a * Real.exp ω₂ * (T₀ / (2 * Real.pi)) = a * (Real.exp ω₂ * T₀ / (2 * Real.pi)) by ring])]
      ring
  have hB_eq : B = min (b * X₁) (b * X₂) := by
    dsimp only [B, c_B, X₁, X₂]
    rcases le_total (b * Real.exp ω₁) (b * Real.exp ω₂) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ T₀ / (2 * Real.pi) by positivity); linarith [
          show b * Real.exp ω₁ * (T₀ / (2 * Real.pi)) = b * (Real.exp ω₁ * T₀ / (2 * Real.pi)) by ring,
          show b * Real.exp ω₂ * (T₀ / (2 * Real.pi)) = b * (Real.exp ω₂ * T₀ / (2 * Real.pi)) by ring])]
      ring
    · rw [min_eq_right h1, min_eq_right (by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ T₀ / (2 * Real.pi) by positivity); linarith [
          show b * Real.exp ω₁ * (T₀ / (2 * Real.pi)) = b * (Real.exp ω₁ * T₀ / (2 * Real.pi)) by ring,
          show b * Real.exp ω₂ * (T₀ / (2 * Real.pi)) = b * (Real.exp ω₂ * T₀ / (2 * Real.pi)) by ring])]
      ring
  have haX_min : a * T₀ / (2 * Real.pi) ≤ min (a * X₁) (a * X₂) := by
    have h1 : a * T₀ / (2 * Real.pi) ≤ a * X₁ := by
      dsimp only [X₁]; have := Real.one_le_exp hω1
      calc a * T₀ / (2 * Real.pi) = a * (1 * T₀ / (2 * Real.pi)) := by ring
        _ ≤ a * (Real.exp ω₁ * T₀ / (2 * Real.pi)) := by gcongr
    have h2 : a * T₀ / (2 * Real.pi) ≤ a * X₂ := by
      dsimp only [X₂]; have := Real.one_le_exp hω2
      calc a * T₀ / (2 * Real.pi) = a * (1 * T₀ / (2 * Real.pi)) := by ring
        _ ≤ a * (Real.exp ω₂ * T₀ / (2 * Real.pi)) := by gcongr
    exact le_min h1 h2
  have haX_ge8 : 8 ≤ min (a * X₁) (a * X₂) := by
    have heq : min (a * X₁) (a * X₂) = a * (Real.exp (min ω₁ ω₂) * T₀ / (2 * Real.pi)) := by
      dsimp only [X₁, X₂]
      rcases le_total ω₁ ω₂ with h1 | h1
      · rw [min_eq_left h1, min_eq_left (by gcongr)]
      · rw [min_eq_right h1, min_eq_right (by gcongr)]
    rw [heq]; exact hX_ge
  have hA_ge8 : 8 ≤ A := haX_ge8.trans ((min_le_left _ _).trans (hA_eq ▸ le_max_left _ _))
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by
    rw [hB_eq]
    have h1 : a * X₁ < b * X₁ := mul_lt_mul_of_pos_right hab hX₁_pos
    have h2 : a * X₂ < b * X₂ := mul_lt_mul_of_pos_right hab hX₂_pos
    exact lt_min (by linarith [haX_ge8.trans (min_le_left _ _)]) (by linarith [haX_ge8.trans (min_le_right _ _)])
  set J_h := I₁.filter (fun n => n + h ∈ I₂)
  set I_AB_h := Finset.Ioc ⌊A⌋₊ (⌊B⌋₊ - h)
  have hfl_A : ⌊A⌋₊ = max ⌊a * X₁⌋₊ ⌊a * X₂⌋₊ := by
    rw [hA_eq]; rcases le_total (a * X₁) (a * X₂) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (Nat.floor_mono h1)]
    · rw [max_eq_left h1, max_eq_left (Nat.floor_mono h1)]
  have hfl_B : ⌊B⌋₊ = min ⌊b * X₁⌋₊ ⌊b * X₂⌋₊ := by
    rw [hB_eq]; rcases le_total (b * X₁) (b * X₂) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (Nat.floor_mono h1)]
    · rw [min_eq_right h1, min_eq_right (Nat.floor_mono h1)]
  have hsub_I : I_AB_h ⊆ J_h := fun n hn => by
    have h1 := Finset.mem_Ioc.mp hn
    rw [hfl_A] at h1; rw [hfl_B] at h1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (le_max_left _ _) h1.1,
      h1.2.trans ((Nat.sub_le _ _).trans (min_le_left _ _))⟩,
      Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h1.1 (Nat.le_add_right n h)),
      by have : n + h ≤ min ⌊b * X₁⌋₊ ⌊b * X₂⌋₊ := by omega
         exact this.trans (min_le_right _ _)⟩⟩
  have hdiff_sub : J_h \ I_AB_h ⊆ Finset.Ioc (⌊A⌋₊ - h) ⌊A⌋₊ ∪ Finset.Ioc (⌊B⌋₊ - h) ⌊B⌋₊ := fun n hn => by
    have hJ := (Finset.mem_sdiff.mp hn).1
    have hnot := (Finset.mem_sdiff.mp hn).2
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hJ).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hJ).2
    rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc]
    simp only [I_AB_h, Finset.mem_Ioc, not_and_or, not_lt, not_le] at hnot
    have hle_B : n ≤ ⌊B⌋₊ := by rw [hfl_B]; exact le_min h1.2 (by omega)
    have hgt_Ah : ⌊A⌋₊ - h < n := by
      rw [hfl_A]; rcases le_total ⌊a * X₁⌋₊ ⌊a * X₂⌋₊ with hle | hle
      · rw [max_eq_right hle]; omega
      · rw [max_eq_left hle]; omega
    rcases hnot with hle_A | hgt_Bh
    · exact Or.inl ⟨hgt_Ah, hle_A⟩
    · exact Or.inr ⟨hgt_Bh, hle_B⟩
  have hdiff_card : (J_h \ I_AB_h).card ≤ 2 * h := by
    calc (J_h \ I_AB_h).card
        ≤ (Finset.Ioc (⌊A⌋₊ - h) ⌊A⌋₊ ∪ Finset.Ioc (⌊B⌋₊ - h) ⌊B⌋₊).card := Finset.card_le_card hdiff_sub
      _ ≤ (Finset.Ioc (⌊A⌋₊ - h) ⌊A⌋₊).card + (Finset.Ioc (⌊B⌋₊ - h) ⌊B⌋₊).card := Finset.card_union_le _ _
      _ ≤ h + h := by rw [Nat.card_Ioc, Nat.card_Ioc]; omega
      _ = 2 * h := by ring
  have hg_norm : ∀ n ∈ J_h, ‖g n‖ ≤ M_V ^ 2 / (n : ℝ) := fun n hn => by
    have h1 := (Finset.mem_filter.mp hn).1
    have h2 := (Finset.mem_filter.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp h1).1; omega)
    have hnh_pos : (0 : ℝ) < ((n + h : ℕ) : ℝ) := by positivity
    have hV1 := hV_bd ((n : ℝ) / X₁) ⟨(le_div_iff₀ hX₁_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h1).1).le,
      (div_le_iff₀ hX₁_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h1).2)⟩
    have hV2 := hV_bd (((n + h : ℕ) : ℝ) / X₂) ⟨(le_div_iff₀ hX₂_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h2).1).le,
      (div_le_iff₀ hX₂_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h2).2)⟩
    have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / (n : ℝ) := by
      have hle : ((n + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_add_right n h) (by norm_num)
      calc _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (n : ℝ) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
        _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have hpk1 : ‖pairKernel T₀ n (n + h)‖ ≤ 1 := by
      unfold pairKernel
      rw [norm_mul, show Complex.I * (T₀ : ℂ) * (Real.log (((n + h : ℕ) : ℝ) / (n : ℝ)) : ℂ) =
        ((T₀ * Real.log (((n + h : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_fejerHat_le_one _
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hnh_pos _))]
    calc (|V ((n : ℝ) / X₁)| * |V (((n + h : ℕ) : ℝ) / X₂)| * _) * ‖pairKernel T₀ n (n + h)‖
        ≤ (M_V * M_V * (1 / (n : ℝ))) * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul hV1 hV2 (abs_nonneg _) hMV) hrpow (by positivity) (by positivity))
            hpk1 (norm_nonneg _) (by positivity)
      _ = M_V ^ 2 / (n : ℝ) := by ring
  have hpart_J : ∑ n ∈ J_h, (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ) : ℝ) : ℂ) * g n =
      (∑ n ∈ I_AB_h, (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ) : ℝ) : ℂ) * g n) +
      (∑ n ∈ J_h \ I_AB_h, (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ) : ℝ) : ℂ) * g n) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_I]
  have hdiff_bd : ‖∑ n ∈ J_h \ I_AB_h,
      (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ) : ℝ) : ℂ) * g n‖ ≤
      (2 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ := by
    calc _ ≤ ∑ n ∈ J_h \ I_AB_h, ‖(((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ) : ℝ) : ℂ) * g n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ J_h \ I_AB_h, M_V ^ 2 / (a * T₀ / (2 * Real.pi)) := Finset.sum_le_sum fun n hn => by
          have hJn := (Finset.mem_sdiff.mp hn).1
          have h1 := (Finset.mem_filter.mp hJn).1
          have hn_gt : a * T₀ / (2 * Real.pi) < (n : ℝ) :=
            lt_of_le_of_lt (haX_min.trans (min_le_left _ _)) ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h1).1)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hmu1 : |(ArithmeticFunction.moebius n : ℝ)| * |(ArithmeticFunction.moebius (n + h) : ℝ)| ≤ 1 := by
            nlinarith [abs_moebius_real_le_one n, abs_moebius_real_le_one (n + h),
              abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (ArithmeticFunction.moebius (n + h) : ℝ)]
          calc _ ≤ 1 * (M_V ^ 2 / (n : ℝ)) := mul_le_mul hmu1 (hg_norm n hJn) (norm_nonneg _) (by norm_num)
            _ = M_V ^ 2 / (n : ℝ) := one_mul _
            _ ≤ M_V ^ 2 / (a * T₀ / (2 * Real.pi)) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hn_gt.le
      _ = ((J_h \ I_AB_h).card : ℝ) * (M_V ^ 2 / (a * T₀ / (2 * Real.pi))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * h : ℕ) : ℝ) * (M_V ^ 2 / (a * T₀ / (2 * Real.pi))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff_card) (by positivity)
      _ = (2 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ := by
          push_cast; field_simp [ha.ne', hT.ne', Real.pi_ne_zero]
  rw [hpart_J]
  refine (norm_add_le _ _).trans ?_
  by_cases hlt_c : c_A < c_B
  · simp only [hlt_c, ↓reduceIte]
    have hAB_lt : A < B := mul_lt_mul_of_pos_right hlt_c hT
    have hBA_le : B / A ≤ b / a := by
      rw [hA_eq, hB_eq, div_le_div_iff₀ (lt_of_lt_of_le (by linarith : 0 < (8 : ℝ)) (haX_ge8.trans ((min_le_left _ _).trans (le_max_left _ _)))) ha]
      have h1 : min (b * X₁) (b * X₂) * a ≤ b * X₁ * a := mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le
      have h2 : b * (a * X₁) ≤ b * max (a * X₁) (a * X₂) := mul_le_mul_of_nonneg_left (le_max_left _ _) (lt_trans ha hab).le
      linarith
    have hBA_ge1 : 1 ≤ B / A := (one_le_div hA_pos).mpr hAB_lt.le
    have hG_max : ∀ n ∈ I_AB_h, ‖g n‖ ≤ M_V ^ 2 / A := fun n hn => by
      have hnA : A < (n : ℝ) := (Nat.floor_lt hA_pos.le).mp (Finset.mem_Ioc.mp hn).1
      calc ‖g n‖ ≤ M_V ^ 2 / (n : ℝ) := hg_norm n (hsub_I hn)
        _ ≤ M_V ^ 2 / A := div_le_div_of_nonneg_left (sq_nonneg _) hA_pos hnA.le
    have hG_diff : ∀ u ∈ Finset.Ico (⌊A⌋₊ + 1) (⌊B⌋₊ - h),
        ‖g u - g (u + 1)‖ ≤
          (M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 * (h : ℝ) / B ^ 2 := fun u hu => by
      have hu_mem : u ∈ I_AB_h := Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ico.mp hu).1; omega,
        (Finset.mem_Ico.mp hu).2.le⟩
      have hu1_mem : u + 1 ∈ I_AB_h := Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ico.mp hu).1; omega,
        (Finset.mem_Ico.mp hu).2⟩
      have huJ := hsub_I hu_mem
      have hu1J := hsub_I hu1_mem
      have hu_ge1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu_mem).1; omega
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_ge1
      have huA : A < (u : ℝ) := (Nat.floor_lt hA_pos.le).mp (Finset.mem_Ioc.mp hu_mem).1
      set W : ℕ → ℝ := fun n => V ((n : ℝ) / X₁) * V (((n + h : ℕ) : ℝ) / X₂) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      have hsplit : g u - g (u + 1) =
          (((W u - W (u + 1) : ℝ) : ℂ)) * pairKernel T₀ u (u + h) +
          ((W (u + 1) : ℝ) : ℂ) * (pairKernel T₀ u (u + h) - pairKernel T₀ (u + 1) (u + 1 + h)) := by
        dsimp only [g, W]; push_cast; ring
      have hpk1 : ‖pairKernel T₀ u (u + h)‖ ≤ 1 := by
        unfold pairKernel
        rw [norm_mul, show Complex.I * (T₀ : ℂ) * (Real.log (((u + h : ℕ) : ℝ) / (u : ℝ)) : ℂ) =
          ((T₀ * Real.log (((u + h : ℕ) : ℝ) / (u : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        exact norm_fejerHat_le_one _
      have hW_u1 : |W (u + 1)| ≤ M_V ^ 2 / A := by
        have h1 := (Finset.mem_filter.mp hu1J).1
        have h2 := (Finset.mem_filter.mp hu1J).2
        have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
        have hV1 := hV_bd (((u + 1 : ℕ) : ℝ) / X₁) ⟨(le_div_iff₀ hX₁_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h1).1).le,
          (div_le_iff₀ hX₁_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h1).2)⟩
        have hV2 := hV_bd (((u + 1 + h : ℕ) : ℝ) / X₂) ⟨(le_div_iff₀ hX₂_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h2).1).le,
          (div_le_iff₀ hX₂_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h2).2)⟩
        have hrp : ((u + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((u + 1 + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / ((u + 1 : ℕ) : ℝ) := by
          have hle : ((u + 1 + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((u + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hu1_pos
              (by exact_mod_cast Nat.le_add_right (u + 1) h : ((u + 1 : ℕ) : ℝ) ≤ ((u + 1 + h : ℕ) : ℝ)) (by norm_num)
          calc _ ≤ ((u + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((u + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
            _ = ((u + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hu1_pos]; norm_num
            _ = 1 / ((u + 1 : ℕ) : ℝ) := by rw [Real.rpow_neg_one, one_div]
        have hu1h_pos : (0 : ℝ) < ((u + 1 + h : ℕ) : ℝ) := by positivity
        dsimp only [W]
        rw [abs_mul, abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu1_pos _) (Real.rpow_pos_of_pos hu1h_pos _))]
        calc (|V (((u + 1 : ℕ) : ℝ) / X₁)| * |V (((u + 1 + h : ℕ) : ℝ) / X₂)|) *
              (((u + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((u + 1 + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
            ≤ (M_V * M_V) * (1 / ((u + 1 : ℕ) : ℝ)) :=
              mul_le_mul (mul_le_mul hV1 hV2 (abs_nonneg _) hMV) hrp (by positivity) (by positivity)
          _ = M_V ^ 2 / ((u + 1 : ℕ) : ℝ) := by ring
          _ ≤ M_V ^ 2 / A := div_le_div_of_nonneg_left (sq_nonneg _) hA_pos (by push_cast; linarith)
      have hW_diff : |W u - W (u + 1)| ≤ (M_V ^ 2 + 2 * M_V * L_V * b) / A ^ 2 := by
        set F₁ : ℕ → ℝ := fun n => V ((n : ℝ) / X₁) * V (((n + h : ℕ) : ℝ) / X₂)
        set F₂ : ℕ → ℝ := fun n => (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
        have hW_eq : W u - W (u + 1) = (F₁ u - F₁ (u + 1)) * F₂ u + F₁ (u + 1) * (F₂ u - F₂ (u + 1)) := by
          dsimp only [W, F₁, F₂]; ring
        have hF1_u1 : |F₁ (u + 1)| ≤ M_V ^ 2 := by
          have h1 := (Finset.mem_filter.mp hu1J).1; have h2 := (Finset.mem_filter.mp hu1J).2
          have hV1 := hV_bd (((u + 1 : ℕ) : ℝ) / X₁) ⟨(le_div_iff₀ hX₁_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h1).1).le,
            (div_le_iff₀ hX₁_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h1).2)⟩
          have hV2 := hV_bd (((u + 1 + h : ℕ) : ℝ) / X₂) ⟨(le_div_iff₀ hX₂_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h2).1).le,
            (div_le_iff₀ hX₂_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h2).2)⟩
          dsimp only [F₁]; rw [abs_mul, sq]; exact mul_le_mul hV1 hV2 (abs_nonneg _) hMV
        have hF1_diff : |F₁ u - F₁ (u + 1)| ≤ 2 * M_V * L_V * b / A := by
          have h1 := (Finset.mem_filter.mp huJ).1; have h2 := (Finset.mem_filter.mp huJ).2
          have h3 := (Finset.mem_filter.mp hu1J).1; have h4 := (Finset.mem_filter.mp hu1J).2
          have hx1 : (u : ℝ) / X₁ ∈ Set.Icc a b := ⟨(le_div_iff₀ hX₁_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h1).1).le,
            (div_le_iff₀ hX₁_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h1).2)⟩
          have hx1' : ((u + 1 : ℕ) : ℝ) / X₁ ∈ Set.Icc a b := ⟨(le_div_iff₀ hX₁_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h3).1).le,
            (div_le_iff₀ hX₁_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h3).2)⟩
          have hx2 : ((u + h : ℕ) : ℝ) / X₂ ∈ Set.Icc a b := ⟨(le_div_iff₀ hX₂_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h2).1).le,
            (div_le_iff₀ hX₂_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h2).2)⟩
          have hx2' : ((u + 1 + h : ℕ) : ℝ) / X₂ ∈ Set.Icc a b := ⟨(le_div_iff₀ hX₂_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp h4).1).le,
            (div_le_iff₀ hX₂_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp h4).2)⟩
          have hd1 : |(u : ℝ) / X₁ - ((u + 1 : ℕ) : ℝ) / X₁| = 1 / X₁ := by
            rw [← sub_div, abs_div, abs_of_pos hX₁_pos]; push_cast; simp
          have hd2 : |((u + h : ℕ) : ℝ) / X₂ - ((u + 1 + h : ℕ) : ℝ) / X₂| = 1 / X₂ := by
            rw [← sub_div, abs_div, abs_of_pos hX₂_pos]; push_cast
            rw [show ((u : ℝ) + (h : ℝ)) - ((u : ℝ) + 1 + (h : ℝ)) = -1 by ring, abs_neg, abs_one]
          have hA_bX1 : A ≤ b * X₁ := hAB_lt.le.trans (hB_eq ▸ min_le_left _ _)
          have hA_bX2 : A ≤ b * X₂ := hAB_lt.le.trans (hB_eq ▸ min_le_right _ _)
          have hinv1 : 1 / X₁ ≤ b / A := by rw [div_le_div_iff₀ hX₁_pos hA_pos]; linarith
          have hinv2 : 1 / X₂ ≤ b / A := by rw [div_le_div_iff₀ hX₂_pos hA_pos]; linarith
          dsimp only [F₁]
          rw [show V ((u : ℝ) / X₁) * V (((u + h : ℕ) : ℝ) / X₂) -
              V (((u + 1 : ℕ) : ℝ) / X₁) * V (((u + 1 + h : ℕ) : ℝ) / X₂) =
            (V ((u : ℝ) / X₁) - V (((u + 1 : ℕ) : ℝ) / X₁)) * V (((u + h : ℕ) : ℝ) / X₂) +
            V (((u + 1 : ℕ) : ℝ) / X₁) * (V (((u + h : ℕ) : ℝ) / X₂) - V (((u + 1 + h : ℕ) : ℝ) / X₂)) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have ht1 : |V ((u : ℝ) / X₁) - V (((u + 1 : ℕ) : ℝ) / X₁)| * |V (((u + h : ℕ) : ℝ) / X₂)| ≤
              (L_V * (b / A)) * M_V :=
            mul_le_mul ((hV_lip _ hx1 _ hx1').trans (by rw [hd1]; exact mul_le_mul_of_nonneg_left hinv1 hLV))
              (hV_bd _ hx2) (abs_nonneg _) (by positivity)
          have ht2 : |V (((u + 1 : ℕ) : ℝ) / X₁)| * |V (((u + h : ℕ) : ℝ) / X₂) - V (((u + 1 + h : ℕ) : ℝ) / X₂)| ≤
              M_V * (L_V * (b / A)) :=
            mul_le_mul (hV_bd _ hx1')
              ((hV_lip _ hx2 _ hx2').trans (by rw [hd2]; exact mul_le_mul_of_nonneg_left hinv2 hLV))
              (abs_nonneg _) hMV
          have hsum_eq : (L_V * (b / A)) * M_V + M_V * (L_V * (b / A)) = 2 * M_V * L_V * b / A := by ring
          linarith only [ht1, ht2, hsum_eq]
        have hF2_u : |F₂ u| ≤ 1 / A := by
          dsimp only [F₂]; rw [abs_of_pos (by positivity)]
          have hle : ((u + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (u : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hu_pos
              (by exact_mod_cast Nat.le_add_right u h : (u : ℝ) ≤ ((u + h : ℕ) : ℝ)) (by norm_num)
          calc _ ≤ (u : ℝ) ^ (-(1 / 2 : ℝ)) * (u : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hle (by positivity)
            _ = (u : ℝ) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hu_pos]; norm_num
            _ = 1 / (u : ℝ) := by rw [Real.rpow_neg_one, one_div]
            _ ≤ 1 / A := one_div_le_one_div_of_le hA_pos huA.le
        have hF2_diff : |F₂ u - F₂ (u + 1)| ≤ 1 / A ^ 2 := rpow_pair_diff_le hA_pos hu_ge1 huA
        rw [hW_eq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (F₁ u - F₁ (u + 1)) (F₂ u), abs_mul (F₁ (u + 1)) (F₂ u - F₂ (u + 1))]
        have ht1 : |F₁ u - F₁ (u + 1)| * |F₂ u| ≤ (2 * M_V * L_V * b / A) * (1 / A) :=
          mul_le_mul hF1_diff hF2_u (abs_nonneg _) (by positivity)
        have ht2 : |F₁ (u + 1)| * |F₂ u - F₂ (u + 1)| ≤ M_V ^ 2 * (1 / A ^ 2) :=
          mul_le_mul hF1_u1 hF2_diff (abs_nonneg _) (sq_nonneg _)
        have hsum_A : (2 * M_V * L_V * b / A) * (1 / A) + M_V ^ 2 * (1 / A ^ 2) =
            (M_V ^ 2 + 2 * M_V * L_V * b) / A ^ 2 := by ring
        linarith only [ht1, ht2, hsum_A]
      have hT_div_A : T₀ / A ≤ 2 * Real.pi / a := by
        have hlo : a * T₀ / (2 * Real.pi) ≤ A :=
          haX_min.trans ((min_le_left _ _).trans (hA_eq ▸ le_max_left _ _))
        rw [div_le_div_iff₀ hA_pos ha]; rw [div_le_iff₀ (by positivity)] at hlo; linarith
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hterm1 : |W u - W (u + 1)| * ‖pairKernel T₀ u (u + h)‖ ≤
          (M_V ^ 2 + 2 * M_V * L_V * b) / A ^ 2 :=
        (mul_le_mul hW_diff hpk1 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hterm2 : |W (u + 1)| * ‖pairKernel T₀ u (u + h) - pairKernel T₀ (u + 1) (u + 1 + h)‖ ≤
          (4 * Real.pi * M_V ^ 2 / a) * (h : ℝ) / A ^ 2 := by
        have hpkd := (pairKernel_diff_le hT hu_ge1 (h := h)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hA_pos.le huA.le 2))
        calc |W (u + 1)| * ‖pairKernel T₀ u (u + h) - pairKernel T₀ (u + 1) (u + 1 + h)‖
            ≤ (M_V ^ 2 / A) * (2 * T₀ * (h : ℝ) / A ^ 2) :=
              mul_le_mul hW_u1 hpkd (norm_nonneg _) (by positivity)
          _ = 2 * M_V ^ 2 * (T₀ / A) * (h : ℝ) / A ^ 2 := by ring
          _ ≤ 2 * M_V ^ 2 * (2 * Real.pi / a) * (h : ℝ) / A ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_div_A (by positivity)) (Nat.cast_nonneg _)
          _ = (4 * Real.pi * M_V ^ 2 / a) * (h : ℝ) / A ^ 2 := by ring
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have hterm1' : (M_V ^ 2 + 2 * M_V * L_V * b) / A ^ 2 ≤
          (M_V ^ 2 + 2 * M_V * L_V * b) * (h : ℝ) / A ^ 2 :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hh1) (by positivity)
      have hinv_A2 : 1 / A ^ 2 ≤ (b / a) ^ 2 / B ^ 2 := by
        have heq : 1 / A ^ 2 = (B / A) ^ 2 / B ^ 2 := by field_simp [hA_pos.ne', hB_pos.ne']
        rw [heq]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hBA_le 2) (by positivity)
      calc _ ≤ (M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (h : ℝ) * (1 / A ^ 2) := by
            linarith [show (M_V ^ 2 + 2 * M_V * L_V * b) * (h : ℝ) / A ^ 2 +
              (4 * Real.pi * M_V ^ 2 / a) * (h : ℝ) / A ^ 2 =
              (M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (h : ℝ) * (1 / A ^ 2) by ring]
        _ ≤ (M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (h : ℝ) * ((b / a) ^ 2 / B ^ 2) :=
            mul_le_mul_of_nonneg_left hinv_A2 (by positivity)
        _ = _ := by ring
    have habel := abel_sum_Ioc_bound
      (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
      g hG_max hG_diff
    -- Relate endpoint `|S(A, ⌊B⌋₊ - h)|` to `|S(A, ⌊B⌋₊)| + h`
    have hend_le : |∑ n ∈ I_AB_h, (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤
        B * moebiusIntervalNorm h A B + (h : ℝ) := by
      have hI_sub : I_AB_h ⊆ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ := fun n hn =>
        Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2.trans (Nat.sub_le _ _)⟩
      have hsplit_s : ∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ) =
          (∑ n ∈ I_AB_h, (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) +
          (∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ \ I_AB_h,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hI_sub]
      have hcard_tail : (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ \ I_AB_h).card ≤ h := by
        have hsub_t : Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ \ I_AB_h ⊆ Finset.Ioc (⌊B⌋₊ - h) ⌊B⌋₊ := fun n hn => by
          have h1 := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hn).1
          have h2 := (Finset.mem_sdiff.mp hn).2
          simp only [I_AB_h, Finset.mem_Ioc, not_and_or, not_lt, not_le] at h2
          rcases h2 with hle | hgt
          · omega
          · exact Finset.mem_Ioc.mpr ⟨hgt, h1.2⟩
        exact (Finset.card_le_card hsub_t).trans (by rw [Nat.card_Ioc]; omega)
      have htail_bd : |∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ \ I_AB_h,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤ (h : ℝ) := by
        calc _ ≤ ∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ \ I_AB_h,
              |(ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ \ I_AB_h, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
              rw [abs_mul]; nlinarith [abs_moebius_real_le_one n, abs_moebius_real_le_one (n + h),
                abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (ArithmeticFunction.moebius (n + h) : ℝ)]
          _ = ((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ \ I_AB_h).card : ℝ) := by simp
          _ ≤ (h : ℝ) := by exact_mod_cast hcard_tail
      have hnorm_eq : B * moebiusIntervalNorm h A B =
          |∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| := by
        unfold moebiusIntervalNorm intervalSum
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hB_pos)]; field_simp [hB_pos.ne']
      rw [hnorm_eq]
      have htri := abs_sub (∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
        (∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ \ I_AB_h,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
      conv_lhs at htri => rw [hsplit_s, add_sub_cancel_right]
      linarith only [htri, htail_bd]
    have hIco_sub : Finset.Ico (⌊A⌋₊ + 1) (⌊B⌋₊ - h) ⊆ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊ := fun u hu =>
      Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hu).1, lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 (Nat.sub_le _ _)⟩
    have hsum_Ico : ∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) (⌊B⌋₊ - h),
          |∑ n ∈ Finset.Ioc ⌊A⌋₊ u, (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤
        ∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊,
          |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) A (u : ℝ)| := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ => abs_nonneg _).trans_eq ?_
      refine Finset.sum_congr rfl fun u _ => by unfold intervalSum; rw [Nat.floor_natCast]
    have hba_ge1 : 1 ≤ b / a := (one_le_div ha).mpr hab.le
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hA_lo : a * T₀ / (2 * Real.pi) ≤ A :=
      haX_min.trans ((min_le_left _ _).trans (hA_eq ▸ le_max_left _ _))
    have hinv_A_lo : 1 / A ≤ (2 * Real.pi / a) / T₀ := by
      calc 1 / A ≤ 1 / (a * T₀ / (2 * Real.pi)) := one_div_le_one_div_of_le (by positivity) hA_lo
        _ = (2 * Real.pi / a) / T₀ := by field_simp [ha.ne', hT.ne', Real.pi_ne_zero]
    have hterm_end1 : (M_V ^ 2 / A) * (B * moebiusIntervalNorm h A B) ≤
        M_V ^ 2 * (b / a) ^ 2 * (h : ℝ) * moebiusIntervalNorm h A B := by
      have hBA_sq : B / A ≤ (b / a) ^ 2 := hBA_le.trans (by nlinarith [hba_ge1])
      have hBA_h : B / A ≤ (b / a) ^ 2 * (h : ℝ) := hBA_sq.trans (le_mul_of_one_le_right (by positivity) hh1)
      have heq : (M_V ^ 2 / A) * (B * moebiusIntervalNorm h A B) =
          M_V ^ 2 * (B / A) * moebiusIntervalNorm h A B := by ring
      rw [heq]
      have hm1 : M_V ^ 2 * (B / A) ≤ M_V ^ 2 * (b / a) ^ 2 * (h : ℝ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBA_h (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right hm1 (moebiusIntervalNorm_nonneg _ _ _)
    have hterm_end2 : (M_V ^ 2 / A) * (h : ℝ) ≤ (2 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ := by
      calc (M_V ^ 2 / A) * (h : ℝ) = M_V ^ 2 * (1 / A) * (h : ℝ) := by ring
        _ ≤ M_V ^ 2 * ((2 * Real.pi / a) / T₀) * (h : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_A_lo (sq_nonneg _)) (Nat.cast_nonneg _)
        _ = (M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ := by ring
        _ ≤ (2 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ := by
            have hnn : (0 : ℝ) ≤ (M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ := by positivity
            have h2eq : (2 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ =
                2 * ((M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀) := by ring
            linarith only [hnn, h2eq]
    have hC_nn : 0 ≤ 2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a := by positivity
    have habel_fin :
        ‖∑ n ∈ I_AB_h, (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ) : ℝ) : ℂ) * g n‖ ≤
          (2 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ +
          (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 * (h : ℝ) *
            abelErr h c_A c_B T₀ := by
      have h1 : (M_V ^ 2 / A) * |∑ n ∈ I_AB_h, (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤
          (2 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ +
          (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 * (h : ℝ) *
            moebiusIntervalNorm h A B := by
        have hm := mul_le_mul_of_nonneg_left hend_le (show 0 ≤ M_V ^ 2 / A by positivity)
        have hM_le : M_V ^ 2 ≤ 2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a := by
          have : 0 ≤ M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a := by positivity
          linarith
        have hM_mul : M_V ^ 2 * (b / a) ^ 2 * (h : ℝ) * moebiusIntervalNorm h A B ≤
            (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 * (h : ℝ) *
              moebiusIntervalNorm h A B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le (by positivity))
            (Nat.cast_nonneg _)) (moebiusIntervalNorm_nonneg _ _ _)
        linarith [hm, hterm_end1, hterm_end2, hM_mul]
      have h2 : ((M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 * (h : ℝ) / B ^ 2) *
            ∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) (⌊B⌋₊ - h),
              |∑ n ∈ Finset.Ioc ⌊A⌋₊ u, (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤
          (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 * (h : ℝ) *
            ((1 / B ^ 2) * ∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊,
              |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) A (u : ℝ)|) := by
        have hle_c : M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a ≤
            2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a := by linarith [sq_nonneg M_V]
        calc _ ≤ ((2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 * (h : ℝ) / B ^ 2) *
              ∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊,
                |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) A (u : ℝ)| :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_c (by positivity))
              (Nat.cast_nonneg _)) (by positivity)) hsum_Ico (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
          _ = _ := by ring
      have habel_eq : abelErr h c_A c_B T₀ =
          moebiusIntervalNorm h A B +
          (1 / B ^ 2) * ∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊,
            |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) A (u : ℝ)| := rfl
      rw [habel_eq, mul_add]
      linarith [habel, h1, h2]
    have h24 : (2 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ +
        (2 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ =
        (4 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ := by ring
    linarith only [habel_fin, hdiff_bd, h24]
  · simp only [hlt_c, ↓reduceIte, add_zero]
    push Not at hlt_c
    have hBA_le : B ≤ A := mul_le_mul_of_nonneg_right hlt_c hT.le
    have hemp : I_AB_h = ∅ := by
      ext n; simp only [I_AB_h, Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      have : ⌊B⌋₊ ≤ ⌊A⌋₊ := Nat.floor_mono hBA_le
      omega
    have hsum0 : ∑ n ∈ I_AB_h,
        (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ) : ℝ) : ℂ) * g n = 0 := by
      rw [hemp, Finset.sum_empty]
    rw [hsum0, norm_zero, zero_add]
    exact hdiff_bd.trans (by
      have hnn : (0 : ℝ) ≤ (2 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ := by positivity
      have h24 : (4 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ =
          2 * ((2 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀) := by ring
      linarith only [hnn, h24])

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `two_sided_single_shift_bound` at `a = 1, b = 2, V = 1, ω₁ = ω₂ = 2, T₀ = 100, h = 1`. -/
example :
    ∃ B : ℝ,
      let X₁ : ℝ := Real.exp 2 * 100 / (2 * Real.pi)
      let I₁ := Finset.Ioc ⌊(1 : ℝ) * X₁⌋₊ ⌊(2 : ℝ) * X₁⌋₊
      ‖∑ n ∈ I₁.filter (fun n => n + 1 ∈ I₁),
        (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + 1) : ℝ) : ℝ) : ℂ) *
        ((((1 : ℝ) * 1 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) *
          pairKernel 100 n (n + 1))‖ ≤ B :=
  ⟨_, two_sided_single_shift_bound (a := 1) (b := 2) (M_V := 1) (L_V := 0) (T₀ := 100) (ω₁ := 2) (ω₂ := 2) (h := 1)
    (V := fun _ => 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by
      rw [min_self, one_mul, le_div_iff₀ (by positivity)]
      have he2 : (7 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      nlinarith [Real.pi_lt_four])
    (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)⟩

end BallotBessel.ChowlaShell
