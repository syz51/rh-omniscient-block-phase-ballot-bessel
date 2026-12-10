/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TwoSidedShellKernel
import BallotBessel.ChowlaShell.HaarAbelBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Shift Off-Diagonal Tail (`TwoSidedLargeTail`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) large-shift
off-diagonal tail decomposition for the 2-sided `TT25` Plancherel shell covariance:
1. `pairKernel_conj`, `norm_exp_I_mul_sub_le`, `pairKernel_diff_le`: conjugate symmetry and discrete
   Lipschitz bound `‖pairKernel T₀ u (u+h) - pairKernel T₀ (u+1) (u+1+h)‖ ≤ 2 T₀ h / u²`.
2. `sum_Ioc_inv_sq_le`: harmonic-square tail bound `∑_{n ∈ Ioc A B} 1 / n² ≤ 2 / A`.
3. `two_sided_large_shift_tail`: tail bound `≤ 2 M_V² b² (log(b/a)+2) e^{2 max ω₁ ω₂} / R_cut`
   for `|m - n| > R_cut` (consumed downstream by `TwoSidedFixedPair`).
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-! ## Part 1: Pair-Kernel Lipschitz & Telescoping Tail Bounds -/

lemma pairKernel_conj {T₀ : ℝ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    pairKernel T₀ m n = starRingEnd ℂ (pairKernel T₀ n m) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog : Real.log ((n : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / (n : ℝ)) := by
    rw [Real.log_div hn_pos.ne' hm_pos.ne', Real.log_div hm_pos.ne' hn_pos.ne']; ring
  unfold pairKernel
  rw [map_mul]
  have h1 : Complex.exp (Complex.I * (T₀ : ℂ) * (Real.log ((n : ℝ) / (m : ℝ)) : ℂ)) =
      starRingEnd ℂ (Complex.exp (Complex.I * (T₀ : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ))) := by
    rw [hlog, ← Complex.exp_conj]
    congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  have h2 : fejerHat (T₀ * Real.log ((n : ℝ) / (m : ℝ))) =
      starRingEnd ℂ (fejerHat (T₀ * Real.log ((m : ℝ) / (n : ℝ)))) := by
    rw [hlog, mul_neg, fejerHat_neg]
  exact congrArg₂ (· * ·) h1 h2

lemma norm_exp_I_mul_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have hftc : ∫ t in y..x, Complex.I * Complex.exp (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
      (f' := fun t : ℝ => Complex.I * Complex.exp (Complex.I * (t : ℂ))) (fun t _ => ?_)
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable y x)
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := fun t : ℝ => Complex.I * Complex.exp (Complex.I * (t : ℂ))) (fun t _ => by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I])
  simpa only [one_mul, Real.norm_eq_abs] using hle

/-- Discrete Lipschitz bound for `pairKernel T₀ u (u + h)` as `u ↦ u + 1`. -/
lemma pairKernel_diff_le {T₀ : ℝ} (hT : 0 < T₀) {u h : ℕ} (hu : 1 ≤ u) :
    ‖pairKernel T₀ u (u + h) - pairKernel T₀ (u + 1) (u + 1 + h)‖ ≤
      2 * T₀ * (h : ℝ) / (u : ℝ) ^ 2 := by
  set ξ₁ : ℝ := T₀ * Real.log (((u + h : ℕ) : ℝ) / (u : ℝ))
  set ξ₂ : ℝ := T₀ * Real.log (((u + 1 + h : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ))
  have hrew : pairKernel T₀ u (u + h) - pairKernel T₀ (u + 1) (u + 1 + h) =
      (Complex.exp (Complex.I * (ξ₁ : ℂ)) - Complex.exp (Complex.I * (ξ₂ : ℂ))) * fejerHat ξ₁ +
      Complex.exp (Complex.I * (ξ₂ : ℂ)) * (fejerHat ξ₁ - fejerHat ξ₂) := by
    unfold pairKernel
    have h1 : Complex.I * (T₀ : ℂ) * (Real.log (((u + h : ℕ) : ℝ) / (u : ℝ)) : ℂ) =
        Complex.I * (ξ₁ : ℂ) := by dsimp only [ξ₁]; push_cast; ring
    have h2 : Complex.I * (T₀ : ℂ) * (Real.log (((u + 1 + h : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) : ℂ) =
        Complex.I * (ξ₂ : ℂ) := by dsimp only [ξ₂]; push_cast; ring
    rw [h1, h2]; ring
  have hnorm2 : ‖pairKernel T₀ u (u + h) - pairKernel T₀ (u + 1) (u + 1 + h)‖ ≤ 2 * |ξ₁ - ξ₂| := by
    rw [hrew]
    refine (norm_add_le _ _).trans ?_
    have hexp2 : ‖Complex.exp (Complex.I * (ξ₂ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp2, one_mul]
    have h1 : ‖Complex.exp (Complex.I * (ξ₁ : ℂ)) - Complex.exp (Complex.I * (ξ₂ : ℂ))‖ * ‖fejerHat ξ₁‖ ≤
        |ξ₁ - ξ₂| * 1 := mul_le_mul (norm_exp_I_mul_sub_le ξ₁ ξ₂) (norm_fejerHat_le_one ξ₁) (norm_nonneg _) (abs_nonneg _)
    have h2 : ‖fejerHat ξ₁ - fejerHat ξ₂‖ ≤ |ξ₁ - ξ₂| := norm_fejerHat_sub_le ξ₁ ξ₂
    linarith [h1, h2]
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hξ_diff : |ξ₁ - ξ₂| ≤ T₀ * (h : ℝ) / (u : ℝ) ^ 2 := by
    have hr1 : 0 < (((u + h : ℕ) : ℝ) / (u : ℝ)) := by positivity
    have hr2 : 0 < (((u + 1 + h : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) := by positivity
    have hdiv_eq : (((u + h : ℕ) : ℝ) / (u : ℝ)) / (((u + 1 + h : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) =
        1 + (h : ℝ) / ((u : ℝ) * ((u : ℝ) + 1 + (h : ℝ))) := by
      push_cast; field_simp [hu_pos.ne', (show (0 : ℝ) < (u : ℝ) + 1 by linarith).ne',
        (show (0 : ℝ) < (u : ℝ) + 1 + (h : ℝ) by positivity).ne']; ring
    have hge1 : 1 ≤ (((u + h : ℕ) : ℝ) / (u : ℝ)) / (((u + 1 + h : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) := by
      rw [hdiv_eq]; linarith [show (0 : ℝ) ≤ (h : ℝ) / ((u : ℝ) * ((u : ℝ) + 1 + (h : ℝ))) by positivity]
    have hlog_eq : ξ₁ - ξ₂ = T₀ * Real.log (1 + (h : ℝ) / ((u : ℝ) * ((u : ℝ) + 1 + (h : ℝ)))) := by
      dsimp only [ξ₁, ξ₂]; rw [← mul_sub, ← Real.log_div hr1.ne' hr2.ne', hdiv_eq]
    have hlog_nn : 0 ≤ Real.log (1 + (h : ℝ) / ((u : ℝ) * ((u : ℝ) + 1 + (h : ℝ)))) :=
      Real.log_nonneg (hdiv_eq ▸ hge1)
    have hlog_le : Real.log (1 + (h : ℝ) / ((u : ℝ) * ((u : ℝ) + 1 + (h : ℝ)))) ≤
        (h : ℝ) / ((u : ℝ) * ((u : ℝ) + 1 + (h : ℝ))) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (h : ℝ) / ((u : ℝ) * ((u : ℝ) + 1 + (h : ℝ))) by positivity)
      linarith
    rw [hlog_eq, abs_of_nonneg (mul_nonneg hT.le hlog_nn)]
    calc T₀ * Real.log (1 + (h : ℝ) / ((u : ℝ) * ((u : ℝ) + 1 + (h : ℝ))))
        ≤ T₀ * ((h : ℝ) / ((u : ℝ) * ((u : ℝ) + 1 + (h : ℝ)))) := mul_le_mul_of_nonneg_left hlog_le hT.le
      _ ≤ T₀ * ((h : ℝ) / (u : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hT.le
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) h])
      _ = T₀ * (h : ℝ) / (u : ℝ) ^ 2 := by ring
  calc ‖pairKernel T₀ u (u + h) - pairKernel T₀ (u + 1) (u + 1 + h)‖
      ≤ 2 * |ξ₁ - ξ₂| := hnorm2
    _ ≤ 2 * (T₀ * (h : ℝ) / (u : ℝ) ^ 2) := by linarith [hξ_diff]
    _ = 2 * T₀ * (h : ℝ) / (u : ℝ) ^ 2 := by ring

/-- Telescoping tail sum `∑_{h ∈ Ioc R N} 1 / h² ≤ 1 / R` for `1 ≤ R`. -/
lemma sum_Ioc_inv_sq_le {R N : ℕ} (hR : 1 ≤ R) :
    ∑ h ∈ Finset.Ioc R N, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 1 / (R : ℝ) := by
  by_cases hRN : R ≤ N
  · calc ∑ h ∈ Finset.Ioc R N, (1 : ℝ) / (h : ℝ) ^ 2
        ≤ ∑ h ∈ Finset.Ioc R N, ((1 : ℝ) / ((h - 1 : ℕ) : ℝ) - (1 : ℝ) / (h : ℝ)) :=
          Finset.sum_le_sum fun h hh => by
            have hh2 : 2 ≤ h := by have := (Finset.mem_Ioc.mp hh).1; omega
            have h1_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
            have hsub : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := Nat.cast_sub (by omega)
            have hdiff : (1 : ℝ) / ((h - 1 : ℕ) : ℝ) - (1 : ℝ) / (h : ℝ) =
                (1 : ℝ) / (((h - 1 : ℕ) : ℝ) * (h : ℝ)) := by
              rw [hsub]; field_simp [(show (0 : ℝ) < (h : ℝ) - 1 by linarith).ne', hh_pos.ne']; ring
            rw [hdiff]
            exact one_div_le_one_div_of_le (by positivity) (by rw [hsub]; nlinarith)
      _ = 1 / (R : ℝ) - 1 / (N : ℝ) := by
          induction N, hRN using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hIoc : Finset.Ioc R (k + 1) = insert (k + 1) (Finset.Ioc R k) := by
              ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hIoc, Finset.sum_insert (by simp), ih]
            simp only [Nat.add_sub_cancel]; ring
      _ ≤ 1 / (R : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

/-! ## Part 2: Large-Shift Tail Bound (`|m - n| > R_cut`) -/

/-- Bounds the large-shift (`|m - n| > R_cut`) off-diagonal contribution in `two_sided_plancherel_expand`. -/
lemma two_sided_large_shift_tail {a b M_V T₀ ω₁ ω₂ : ℝ} {R_cut : ℕ}
    (ha : 0 < a) (hab : a < b) (hMV : 0 ≤ M_V) (hT : 0 < T₀) (hR : 1 ≤ R_cut)
    (hX_ge : 8 ≤ a * (Real.exp (min ω₁ ω₂) * T₀ / (2 * Real.pi)))
    {V : ℝ → ℝ} (hV_bd : ∀ x ∈ Set.Icc a b, |V x| ≤ M_V) :
    let X₁ : ℝ := Real.exp ω₁ * T₀ / (2 * Real.pi)
    let X₂ : ℝ := Real.exp ω₂ * T₀ / (2 * Real.pi)
    let I₁ := Finset.Ioc ⌊a * X₁⌋₊ ⌊b * X₁⌋₊
    let I₂ := Finset.Ioc ⌊a * X₂⌋₊ ⌊b * X₂⌋₊
    let term : ℕ → ℕ → ℂ := fun n m =>
      (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
        V ((n : ℝ) / X₁) * V ((m : ℝ) / X₂) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) *
        pairKernel T₀ n m
    ‖∑ p ∈ (I₁ ×ˢ I₂).filter (fun p => R_cut < Nat.dist p.1 p.2), term p.1 p.2‖ ≤
      2 * M_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2) * Real.exp (2 * max ω₁ ω₂) / (R_cut : ℝ) := by
  intro X₁ X₂ I₁ I₂ term
  have hb_pos : 0 < b := lt_trans ha hab
  have hX₁_pos : 0 < X₁ := by positivity
  have hX₂_pos : 0 < X₂ := by positivity
  have haX1 : 8 ≤ a * X₁ := hX_ge.trans (by
    dsimp only [X₁]; gcongr; exact min_le_left _ _)
  have haX2 : 8 ≤ a * X₂ := hX_ge.trans (by
    dsimp only [X₂]; gcongr; exact min_le_right _ _)
  set E_max : ℝ := Real.exp (max ω₁ ω₂)
  set M_max : ℝ := b * E_max * T₀ / (2 * Real.pi)
  have hM_pos : 0 < M_max := by positivity
  have hle_M : ∀ n ∈ I₁, (n : ℝ) ≤ M_max := fun n hn => by
    have h1 : (n : ℝ) ≤ b * X₁ := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hn).2
    exact h1.trans (by dsimp only [X₁, M_max, E_max]; rw [← mul_div_assoc, ← mul_assoc]; gcongr; exact le_max_left _ _)
  have hle_M2 : ∀ m ∈ I₂, (m : ℝ) ≤ M_max := fun m hm => by
    have h1 : (m : ℝ) ≤ b * X₂ := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hm).2
    exact h1.trans (by dsimp only [X₂, M_max, E_max]; rw [← mul_div_assoc, ← mul_assoc]; gcongr; exact le_max_right _ _)
  have hpk_bd : ∀ n ∈ I₁, ∀ m ∈ I₂, R_cut < Nat.dist n m →
      ‖pairKernel T₀ n m‖ ≤ b ^ 2 * E_max ^ 2 / (Nat.dist n m : ℝ) ^ 2 := fun n hn m hm hd => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hm).1; omega)
    have hd_pos : (0 : ℝ) < (Nat.dist n m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge : (Nat.dist n m : ℝ) / M_max ≤ |Real.log ((m : ℝ) / (n : ℝ))| := by
      rcases lt_trichotomy m n with hlt | heq | hgt
      · have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
        have hdeq : (Nat.dist n m : ℝ) = (n : ℝ) - (m : ℝ) := by
          rw [Nat.dist_comm, Nat.dist_eq_max_sub_min, max_eq_right hlt.le, min_eq_left hlt.le, Nat.cast_sub hlt.le]
        have h2 : (Nat.dist n m : ℝ) / (n : ℝ) ≤ -Real.log ((m : ℝ) / (n : ℝ)) := by
          rw [hdeq, sub_div, div_self hn_pos.ne']; linarith
        exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_pos (hle_M n hn)).trans (h2.trans (neg_le_abs _))
      · subst heq; simp at hd
      · have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
        have hln : Real.log ((n : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / (n : ℝ)) := by
          rw [Real.log_div hn_pos.ne' hm_pos.ne', Real.log_div hm_pos.ne' hn_pos.ne']; ring
        rw [hln] at h1
        have hdeq : (Nat.dist n m : ℝ) = (m : ℝ) - (n : ℝ) := by
          rw [Nat.dist_comm, Nat.dist_eq_max_sub_min, max_eq_left hgt.le, min_eq_right hgt.le, Nat.cast_sub hgt.le]
        have h2 : (Nat.dist n m : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
          rw [hdeq, sub_div, div_self hm_pos.ne']; linarith
        exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_pos (hle_M2 m hm)).trans (h2.trans (le_abs_self _))
    have hξ_ge : T₀ * (Nat.dist n m : ℝ) / M_max ≤ |T₀ * Real.log ((m : ℝ) / (n : ℝ))| := by
      rw [abs_mul, abs_of_pos hT, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog_ge hT.le
    have hξ_ne : T₀ * Real.log ((m : ℝ) / (n : ℝ)) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hξ_ge)
    have hnp : ‖pairKernel T₀ n m‖ = ‖fejerHat (T₀ * Real.log ((m : ℝ) / (n : ℝ)))‖ := by
      unfold pairKernel
      rw [norm_mul, show Complex.I * (T₀ : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ) =
        ((T₀ * Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hnp]
    have h16pi : 16 / (2 * Real.pi) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    calc ‖fejerHat (T₀ * Real.log ((m : ℝ) / (n : ℝ)))‖
        ≤ 16 / (T₀ * Real.log ((m : ℝ) / (n : ℝ))) ^ 2 := norm_fejerHat_le_inv_sq hξ_ne
      _ = 16 / |T₀ * Real.log ((m : ℝ) / (n : ℝ))| ^ 2 := by rw [sq_abs]
      _ ≤ 16 / (T₀ * (Nat.dist n m : ℝ) / M_max) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hξ_ge 2)
      _ = (16 / (2 * Real.pi) ^ 2) * (b ^ 2 * E_max ^ 2 / (Nat.dist n m : ℝ) ^ 2) := by
          dsimp only [M_max]; field_simp [hT.ne', Real.pi_ne_zero, hd_pos.ne']
      _ ≤ 1 * (b ^ 2 * E_max ^ 2 / (Nat.dist n m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h16pi (by positivity)
      _ = b ^ 2 * E_max ^ 2 / (Nat.dist n m : ℝ) ^ 2 := one_mul _
  have hharm : ∀ {u v : ℝ}, 4 ≤ u → u ≤ v →
      ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (1 : ℝ) / (n : ℝ) ≤ Real.log (v / u) + 2 := fun {u v} hu huv =>
    (sum_Ioc_inv_le_log_any (by linarith) huv).trans (by linarith)
  have hterm_pt : ∀ n ∈ I₁, ∀ m ∈ I₂, R_cut < Nat.dist n m →
      ‖term n m‖ ≤ M_V ^ 2 * b ^ 2 * E_max ^ 2 * (1 / ((min n m : ℕ) : ℝ)) * (1 / (Nat.dist n m : ℝ) ^ 2) := by
    intro n hn m hm hd
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hm).1; omega)
    have hmin_pos : (0 : ℝ) < ((min n m : ℕ) : ℝ) := by
      have : 1 ≤ min n m := le_min (by have := (Finset.mem_Ioc.mp hn).1; omega) (by have := (Finset.mem_Ioc.mp hm).1; omega)
      exact Nat.cast_pos.mpr this
    have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / ((min n m : ℕ) : ℝ) := by
      have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((min n m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hmin_pos (by exact_mod_cast min_le_left n m) (by norm_num)
      have h2 : (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((min n m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hmin_pos (by exact_mod_cast min_le_right n m) (by norm_num)
      calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ ((min n m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((min n m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((min n m : ℕ) : ℝ) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hmin_pos]; norm_num
        _ = 1 / ((min n m : ℕ) : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have hV1 := hV_bd ((n : ℝ) / X₁) ⟨(le_div_iff₀ hX₁_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hn).1).le,
      (div_le_iff₀ hX₁_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hn).2)⟩
    have hV2 := hV_bd ((m : ℝ) / X₂) ⟨(le_div_iff₀ hX₂_pos).mpr ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hm).1).le,
      (div_le_iff₀ hX₂_pos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hm).2)⟩
    dsimp only [term]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hm_pos _))]
    have hcoeff : |(ArithmeticFunction.moebius n : ℝ)| * |(ArithmeticFunction.moebius m : ℝ)| *
        |V ((n : ℝ) / X₁)| * |V ((m : ℝ) / X₂)| ≤ M_V ^ 2 := by
      have hm1 := abs_moebius_real_le_one n
      have hm2 := abs_moebius_real_le_one m
      have h12 : |(ArithmeticFunction.moebius n : ℝ)| * |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
        nlinarith [abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (ArithmeticFunction.moebius m : ℝ)]
      have hV12 : |V ((n : ℝ) / X₁)| * |V ((m : ℝ) / X₂)| ≤ M_V ^ 2 := by
        rw [sq]; exact mul_le_mul hV1 hV2 (abs_nonneg _) hMV
      calc _ = (|(ArithmeticFunction.moebius n : ℝ)| * |(ArithmeticFunction.moebius m : ℝ)|) *
            (|V ((n : ℝ) / X₁)| * |V ((m : ℝ) / X₂)|) := by ring
        _ ≤ 1 * M_V ^ 2 := mul_le_mul h12 hV12 (by positivity) (by norm_num)
        _ = M_V ^ 2 := one_mul _
    calc _ ≤ (M_V ^ 2 * (1 / ((min n m : ℕ) : ℝ))) * (b ^ 2 * E_max ^ 2 / (Nat.dist n m : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul hcoeff hrpow (by positivity) (by positivity))
            (hpk_bd n hn m hm hd) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- Split into `p.1 < p.2` (`S_up`) and `p.2 < p.1` (`S_dn`)
  set S_all := (I₁ ×ˢ I₂).filter (fun p => R_cut < Nat.dist p.1 p.2)
  set S_up := S_all.filter (fun p => p.1 < p.2)
  set S_dn := S_all.filter (fun p => p.2 < p.1)
  have hsub_u : S_all ⊆ S_up ∪ S_dn := fun p hp => by
    have hd := (Finset.mem_filter.mp hp).2
    rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, h1⟩))
    · exfalso; rw [h2, Nat.dist_self] at hd; omega
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, h3⟩))
  have hup_bd : ∑ p ∈ S_up, ‖term p.1 p.2‖ ≤
      M_V ^ 2 * b ^ 2 * E_max ^ 2 * (Real.log (b / a) + 2) / (R_cut : ℝ) := by
    have h1 : ∑ p ∈ S_up, ‖term p.1 p.2‖ ≤
        ∑ n ∈ I₁, ∑ h ∈ Finset.Ioc R_cut ⌊b * X₂⌋₊,
          M_V ^ 2 * b ^ 2 * E_max ^ 2 * (1 / (n : ℝ)) * (1 / (h : ℝ) ^ 2) := by
      have hinj : ∀ p ∈ S_up, (p.1, p.2 - p.1) ∈ I₁ ×ˢ Finset.Ioc R_cut ⌊b * X₂⌋₊ := fun p hp => by
        have hpa := (Finset.mem_filter.mp hp).1
        have hlt := (Finset.mem_filter.mp hp).2
        have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hpa).1
        have hd := (Finset.mem_filter.mp hpa).2
        have hdeq : Nat.dist p.1 p.2 = p.2 - p.1 := by
          rw [Nat.dist_comm, Nat.dist_eq_max_sub_min, max_eq_left hlt.le, min_eq_right hlt.le]
        exact Finset.mem_product.mpr ⟨hpm.1, Finset.mem_Ioc.mpr ⟨by omega,
          (Nat.sub_le _ _).trans (Finset.mem_Ioc.mp hpm.2).2⟩⟩
      rw [← Finset.sum_product']
      calc ∑ p ∈ S_up, ‖term p.1 p.2‖
          ≤ ∑ p ∈ S_up, M_V ^ 2 * b ^ 2 * E_max ^ 2 * (1 / (p.1 : ℝ)) * (1 / ((p.2 - p.1 : ℕ) : ℝ) ^ 2) :=
            Finset.sum_le_sum fun p hp => by
              have hpa := (Finset.mem_filter.mp hp).1
              have hlt := (Finset.mem_filter.mp hp).2
              have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hpa).1
              have hdeq : Nat.dist p.1 p.2 = p.2 - p.1 := by
                rw [Nat.dist_comm, Nat.dist_eq_max_sub_min, max_eq_left hlt.le, min_eq_right hlt.le]
              have hmin : min p.1 p.2 = p.1 := min_eq_left hlt.le
              simpa [hdeq, hmin] using hterm_pt p.1 hpm.1 p.2 hpm.2 (Finset.mem_filter.mp hpa).2
        _ ≤ ∑ q ∈ I₁ ×ˢ Finset.Ioc R_cut ⌊b * X₂⌋₊,
              M_V ^ 2 * b ^ 2 * E_max ^ 2 * (1 / (q.1 : ℝ)) * (1 / (q.2 : ℝ) ^ 2) := by
            have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := S_up.image (fun p => (p.1, p.2 - p.1)))
              (f := fun q : ℕ × ℕ => M_V ^ 2 * b ^ 2 * E_max ^ 2 * (1 / (q.1 : ℝ)) * (1 / (q.2 : ℝ) ^ 2))
              (fun q hq => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hinj p hp)
              (fun _ _ _ => by positivity)
            rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq => by
              have hlt1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
              have hlt2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
              have ⟨h1, h2⟩ := Prod.mk.inj heq
              exact Prod.ext h1 (by omega))] at hsub
            exact hsub
    have hfac : ∑ n ∈ I₁, ∑ h ∈ Finset.Ioc R_cut ⌊b * X₂⌋₊,
          M_V ^ 2 * b ^ 2 * E_max ^ 2 * (1 / (n : ℝ)) * (1 / (h : ℝ) ^ 2) =
        M_V ^ 2 * b ^ 2 * E_max ^ 2 * (∑ n ∈ I₁, (1 : ℝ) / (n : ℝ)) *
          (∑ h ∈ Finset.Ioc R_cut ⌊b * X₂⌋₊, (1 : ℝ) / (h : ℝ) ^ 2) := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hfac] at h1
    have hh1 := hharm (u := a * X₁) (v := b * X₁) (by linarith) (mul_le_mul_of_nonneg_right hab.le hX₁_pos.le)
    rw [mul_div_mul_right b a hX₁_pos.ne'] at hh1
    have hh2 := sum_Ioc_inv_sq_le (N := ⌊b * X₂⌋₊) hR
    calc ∑ p ∈ S_up, ‖term p.1 p.2‖
        ≤ M_V ^ 2 * b ^ 2 * E_max ^ 2 * (Real.log (b / a) + 2) * (1 / (R_cut : ℝ)) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hh1 (by positivity)) hh2
            (Finset.sum_nonneg fun _ _ => by positivity) (by
              have := Real.log_pos ((one_lt_div ha).mpr hab); positivity))
      _ = _ := by ring
  have hdn_bd : ∑ p ∈ S_dn, ‖term p.1 p.2‖ ≤
      M_V ^ 2 * b ^ 2 * E_max ^ 2 * (Real.log (b / a) + 2) / (R_cut : ℝ) := by
    have h1 : ∑ p ∈ S_dn, ‖term p.1 p.2‖ ≤
        ∑ m ∈ I₂, ∑ h ∈ Finset.Ioc R_cut ⌊b * X₁⌋₊,
          M_V ^ 2 * b ^ 2 * E_max ^ 2 * (1 / (m : ℝ)) * (1 / (h : ℝ) ^ 2) := by
      have hinj : ∀ p ∈ S_dn, (p.2, p.1 - p.2) ∈ I₂ ×ˢ Finset.Ioc R_cut ⌊b * X₁⌋₊ := fun p hp => by
        have hpa := (Finset.mem_filter.mp hp).1
        have hlt := (Finset.mem_filter.mp hp).2
        have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hpa).1
        have hd := (Finset.mem_filter.mp hpa).2
        have hdeq : Nat.dist p.1 p.2 = p.1 - p.2 := by
          rw [Nat.dist_eq_max_sub_min, max_eq_left hlt.le, min_eq_right hlt.le]
        exact Finset.mem_product.mpr ⟨hpm.2, Finset.mem_Ioc.mpr ⟨by omega,
          (Nat.sub_le _ _).trans (Finset.mem_Ioc.mp hpm.1).2⟩⟩
      rw [← Finset.sum_product']
      calc ∑ p ∈ S_dn, ‖term p.1 p.2‖
          ≤ ∑ p ∈ S_dn, M_V ^ 2 * b ^ 2 * E_max ^ 2 * (1 / (p.2 : ℝ)) * (1 / ((p.1 - p.2 : ℕ) : ℝ) ^ 2) :=
            Finset.sum_le_sum fun p hp => by
              have hpa := (Finset.mem_filter.mp hp).1
              have hlt := (Finset.mem_filter.mp hp).2
              have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hpa).1
              have hdeq : Nat.dist p.1 p.2 = p.1 - p.2 := by
                rw [Nat.dist_eq_max_sub_min, max_eq_left hlt.le, min_eq_right hlt.le]
              have hmin : min p.1 p.2 = p.2 := min_eq_right hlt.le
              simpa [hdeq, hmin] using hterm_pt p.1 hpm.1 p.2 hpm.2 (Finset.mem_filter.mp hpa).2
        _ ≤ ∑ q ∈ I₂ ×ˢ Finset.Ioc R_cut ⌊b * X₁⌋₊,
              M_V ^ 2 * b ^ 2 * E_max ^ 2 * (1 / (q.1 : ℝ)) * (1 / (q.2 : ℝ) ^ 2) := by
            have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := S_dn.image (fun p => (p.2, p.1 - p.2)))
              (f := fun q : ℕ × ℕ => M_V ^ 2 * b ^ 2 * E_max ^ 2 * (1 / (q.1 : ℝ)) * (1 / (q.2 : ℝ) ^ 2))
              (fun q hq => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hinj p hp)
              (fun _ _ _ => by positivity)
            rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq => by
              have hlt1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
              have hlt2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
              have h1 : p₁.2 = p₂.2 := congrArg Prod.fst heq
              have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
              exact Prod.ext (by omega) h1)] at hsub
            exact hsub
    have hfac : ∑ m ∈ I₂, ∑ h ∈ Finset.Ioc R_cut ⌊b * X₁⌋₊,
          M_V ^ 2 * b ^ 2 * E_max ^ 2 * (1 / (m : ℝ)) * (1 / (h : ℝ) ^ 2) =
        M_V ^ 2 * b ^ 2 * E_max ^ 2 * (∑ m ∈ I₂, (1 : ℝ) / (m : ℝ)) *
          (∑ h ∈ Finset.Ioc R_cut ⌊b * X₁⌋₊, (1 : ℝ) / (h : ℝ) ^ 2) := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hfac] at h1
    have hh1 := hharm (u := a * X₂) (v := b * X₂) (by linarith) (mul_le_mul_of_nonneg_right hab.le hX₂_pos.le)
    rw [mul_div_mul_right b a hX₂_pos.ne'] at hh1
    have hh2 := sum_Ioc_inv_sq_le (N := ⌊b * X₁⌋₊) hR
    calc ∑ p ∈ S_dn, ‖term p.1 p.2‖
        ≤ M_V ^ 2 * b ^ 2 * E_max ^ 2 * (Real.log (b / a) + 2) * (1 / (R_cut : ℝ)) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hh1 (by positivity)) hh2
            (Finset.sum_nonneg fun _ _ => by positivity) (by
              have := Real.log_pos ((one_lt_div ha).mpr hab); positivity))
      _ = _ := by ring
  have hE2 : E_max ^ 2 = Real.exp (2 * max ω₁ ω₂) := by
    dsimp only [E_max]; rw [sq, ← Real.exp_add, two_mul]
  calc ‖∑ p ∈ S_all, term p.1 p.2‖
      ≤ ∑ p ∈ S_all, ‖term p.1 p.2‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ S_up ∪ S_dn, ‖term p.1 p.2‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ => norm_nonneg _
    _ ≤ (∑ p ∈ S_up, ‖term p.1 p.2‖) + (∑ p ∈ S_dn, ‖term p.1 p.2‖) := by
        have hu := Finset.sum_union_inter (s₁ := S_up) (s₂ := S_dn) (f := fun p => ‖term p.1 p.2‖)
        have hnn : 0 ≤ ∑ p ∈ S_up ∩ S_dn, ‖term p.1 p.2‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
    _ ≤ 2 * M_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2) * E_max ^ 2 / (R_cut : ℝ) := by
        linarith [hup_bd, hdn_bd,
          show M_V ^ 2 * b ^ 2 * E_max ^ 2 * (Real.log (b / a) + 2) / (R_cut : ℝ) +
               M_V ^ 2 * b ^ 2 * E_max ^ 2 * (Real.log (b / a) + 2) / (R_cut : ℝ) =
               2 * M_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2) * E_max ^ 2 / (R_cut : ℝ) by ring]
    _ = 2 * M_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2) * Real.exp (2 * max ω₁ ω₂) / (R_cut : ℝ) := by rw [hE2]


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `sum_Ioc_inv_sq_le` at `R = 1, N = 2`. -/
example : ∑ h ∈ Finset.Ioc (1 : ℕ) 2, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 1 / ((1 : ℕ) : ℝ) :=
  sum_Ioc_inv_sq_le (R := 1) (N := 2) le_rfl

end BallotBessel.ChowlaShell
