/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P3A2_PerronStepBound
import HardGapBarrier1.ShellLowerBound.T3D_HaarFactorizationPart2

/-!
# Pure-Mathlib Formalization — Part 3B1: Single-Cutoff Perron Error Sum Bound

Proves (100% pure-Mathlib, zero `sorry`, zero unformalized analytic assumptions):
- `perron_single_cutoff_sum_bound`: effective truncated Perron error bound for a single cutoff
  `X ∈ [2, ∞)` on `Re s = 5 / 4`, bounding
  `‖(∑_{n ≤ X} μ(n) n^{-1/2 - it}) - (1 / (2π)) ∫_{T₁}^{T₂} ζ(5/4 + iu)⁻¹ X^{3/4 + i(u-t)} / (3/4 + i(u-t)) du‖`
  by `5500 * (X^{3/4} / T₀ + (1 + log T₀) / √X)` uniformly for `t ∈ [T₀, 2 T₀]`,
  `T₁ ∈ [T₀/2, 3/4 T₀]`, `T₂ ∈ [9/4 T₀, 5/2 T₀]`.
  Consumed by `P3B2_PerronShellApprox.lean` (`perron_shellPoly_approx`).
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators ArithmeticFunction Topology
open Real Complex MeasureTheory Set Filter
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-! ## 1. Perron Approximation of `shellPoly X₁ (2 X₁) t` on `Re s = 5 / 4` -/

/-- Elementary lower bound `|log (X / n)| ≥ |X - n| / (2 * max X n)` for `X, n > 0`. -/
private lemma abs_log_div_ge {X y : ℝ} (hX : 0 < X) (hy : 0 < y) :
    |X - y| / (2 * max X y) ≤ |Real.log (X / y)| := by
  by_cases hle : y ≤ X
  · have h1 : 1 ≤ X / y := (one_le_div hy).mpr hle
    have hlog : 1 - y / X ≤ Real.log (X / y) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hX hy)
      rwa [inv_div] at this
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (Real.log_nonneg h1), max_eq_left hle]
    have hrew : 1 - y / X = (X - y) / X := by field_simp [hX.ne']
    rw [hrew] at hlog
    calc (X - y) / (2 * X) ≤ (X - y) / X :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hX (by linarith)
      _ ≤ Real.log (X / y) := hlog
  · push Not at hle
    have h1 : 1 ≤ y / X := (one_le_div hX).mpr hle.le
    have hlog : 1 - X / y ≤ Real.log (y / X) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hy hX)
      rwa [inv_div] at this
    have habs_log : |Real.log (X / y)| = Real.log (y / X) := by
      rw [← abs_neg, ← Real.log_inv, inv_div, abs_of_nonneg (Real.log_nonneg h1)]
    rw [abs_of_neg (sub_neg.mpr hle), neg_sub, habs_log, max_eq_right hle.le]
    have hrew : 1 - X / y = (y - X) / y := by field_simp [hy.ne']
    rw [hrew] at hlog
    calc (y - X) / (2 * y) ≤ (y - X) / y :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hle.le) hy (by linarith)
      _ ≤ Real.log (y / X) := hlog

private def perronErrTerm (X H₁ H₂ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (n : ℝ) ^ (-(1 / 2 : ℝ)) *
    ‖(1 / (2 * Real.pi) : ℂ) *
      (∫ v in (-H₁)..H₂, ((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (v : ℂ) * Complex.I) /
        ((3 / 4 : ℂ) + (v : ℂ) * Complex.I)) -
      (if (n : ℝ) ≤ X then (1 : ℂ) else 0)‖

set_option maxHeartbeats 400000 in
private lemma perron_near_sum_bound {X T₀ H₁ H₂ : ℝ} (hX : 2 ≤ X) (hT₀ : 4 ≤ T₀)
    (hH₁ : T₀ / 4 ≤ H₁) (hH₂ : T₀ / 4 ≤ H₂) (hHsum : H₁ + H₂ ≤ 2 * T₀) :
    ∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ => X / 2 < (n : ℝ) ∧ |(n : ℝ) - X| < 1 / 2),
      perronErrTerm X H₁ H₂ n ≤ 20 * (1 + Real.log T₀) / Real.sqrt X := by
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T₀ := by linarith
  have hH₁_pos : 0 < H₁ := by linarith
  have hH₂_pos : 0 < H₂ := by linarith
  let E := perronErrTerm X H₁ H₂
  set N2 : ℕ := ⌊2 * X⌋₊
  set S_all : Finset ℕ := Finset.Icc 1 N2
  set S_near : Finset ℕ := S_all.filter (fun n => X / 2 < (n : ℝ) ∧ |(n : ℝ) - X| < 1 / 2)
  change ∑ n ∈ S_near, E n ≤ 20 * (1 + Real.log T₀) / Real.sqrt X
  have hcard : S_near.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have h1 := (Finset.mem_filter.mp ha).2.2
    have h2 := (Finset.mem_filter.mp hb).2.2
    have hdiff : |(a : ℝ) - (b : ℝ)| < 1 := by
      calc |(a : ℝ) - (b : ℝ)| = |((a : ℝ) - X) - ((b : ℝ) - X)| := by ring_nf
        _ ≤ |(a : ℝ) - X| + |(b : ℝ) - X| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
        _ = 1 := by norm_num
    have hab_int : |(a : ℤ) - (b : ℤ)| < 1 := by exact_mod_cast hdiff
    rw [abs_lt] at hab_int; omega
  have hterm : ∀ n ∈ S_near, E n ≤ 20 * (1 + Real.log T₀) / Real.sqrt X := fun n hn => by
    have hm := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hm.1).1
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcr := truncated_perron_crude_bound (a := 3 / 4) (y := X / (n : ℝ)) (H₁ := H₁) (H₂ := H₂)
      (by norm_num) (div_pos hX_pos hn_pos) hH₁_pos hH₂_pos
    rw [show ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) by push_cast; rfl] at hcr
    let I_n : ℂ := ∫ v in (-H₁)..H₂,
      (((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (v : ℂ) * Complex.I) / ((3 / 4 : ℂ) + (v : ℂ) * Complex.I))
    have htri : ‖(1 / (2 * Real.pi) : ℂ) * I_n - (if (n : ℝ) ≤ X then (1 : ℂ) else 0)‖ ≤
        (X / (n : ℝ)) ^ (3 / 4 : ℝ) * (1 + Real.log (1 + (H₁ + H₂) / (3 / 4))) + 1 := by
      calc ‖(1 / (2 * Real.pi) : ℂ) * I_n - (if (n : ℝ) ≤ X then (1 : ℂ) else 0)‖
          ≤ ‖(1 / (2 * Real.pi) : ℂ) * I_n‖ + ‖if (n : ℝ) ≤ X then (1 : ℂ) else 0‖ := norm_sub_le _ _
        _ ≤ (X / (n : ℝ)) ^ (3 / 4 : ℝ) * (1 + Real.log (1 + (H₁ + H₂) / (3 / 4))) + 1 :=
            add_le_add hcr (by split_ifs <;> simp)
    have hXn : (X / (n : ℝ)) ^ (3 / 4 : ℝ) ≤ 2 := by
      have hle2 : X / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hn_pos]; linarith [hm.2.1]
      calc (X / (n : ℝ)) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hle2 (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hlogH : 1 + Real.log (1 + (H₁ + H₂) / (3 / 4)) ≤ 4 * (1 + Real.log T₀) := by
      have h1 : 1 + (H₁ + H₂) / (3 / 4) ≤ 4 * T₀ := by linarith
      have hl : Real.log (1 + (H₁ + H₂) / (3 / 4)) ≤ Real.log (4 * T₀) :=
        Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) hT_pos.ne'] at hl
      have hl4 : Real.log 4 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          nlinarith [Real.exp_one_gt_d9]
        exact this
      have hlogT_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
      linarith
    have hinv_sqrt : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 / Real.sqrt X := by
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
          div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_pos.mpr hX_pos)]
      have : X ≤ 4 * (n : ℝ) := by linarith [hm.2.1]
      have hsq := Real.sqrt_le_sqrt this
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsq
      linarith
    have hlogT_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
    dsimp only [E, perronErrTerm]; simp only [hn0, ↓reduceIte]
    calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * _
        ≤ (2 / Real.sqrt X) * (2 * (4 * (1 + Real.log T₀)) + 1) := by
          have hlog_nn : 0 ≤ 1 + Real.log (1 + (H₁ + H₂) / (3 / 4)) := by
            have h0 : 0 ≤ (H₁ + H₂) / (3 / 4) := by positivity
            have : 0 ≤ Real.log (1 + (H₁ + H₂) / (3 / 4)) := Real.log_nonneg (by linarith)
            linarith
          have hbr : (X / (n : ℝ)) ^ (3 / 4 : ℝ) * (1 + Real.log (1 + (H₁ + H₂) / (3 / 4))) + 1 ≤
              2 * (4 * (1 + Real.log T₀)) + 1 := by
            have h1' := mul_le_mul hXn hlogH hlog_nn (by norm_num)
            linarith
          exact mul_le_mul hinv_sqrt (htri.trans hbr) (norm_nonneg _) (by positivity)
      _ ≤ 20 * (1 + Real.log T₀) / Real.sqrt X := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hX_pos)]
          linarith
  have hlogT_nn' : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
  calc ∑ n ∈ S_near, E n ≤ ∑ _n ∈ S_near, (20 * (1 + Real.log T₀) / Real.sqrt X) := Finset.sum_le_sum hterm
    _ = (S_near.card : ℝ) * (20 * (1 + Real.log T₀) / Real.sqrt X) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * (20 * (1 + Real.log T₀) / Real.sqrt X) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 20 * (1 + Real.log T₀) / Real.sqrt X := one_mul _

set_option maxHeartbeats 600000 in
private lemma perron_mid_sum_bound {X T₀ H₁ H₂ : ℝ} (hX : 2 ≤ X) (hT₀ : 4 ≤ T₀)
    (hH₁ : T₀ / 4 ≤ H₁) (hH₂ : T₀ / 4 ≤ H₂) :
    ∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ => X / 2 < (n : ℝ) ∧ 1 / 2 ≤ |(n : ℝ) - X|),
      perronErrTerm X H₁ H₂ n ≤ 3000 * (X ^ (3 / 4 : ℝ) / T₀) := by
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T₀ := by linarith
  have hH₁_pos : 0 < H₁ := by linarith
  have hH₂_pos : 0 < H₂ := by linarith
  have hinvH : 1 / H₁ + 1 / H₂ ≤ 8 / T₀ := by
    have h1 : 1 / H₁ ≤ 4 / T₀ := by rw [div_le_div_iff₀ hH₁_pos hT_pos]; linarith
    have h2 : 1 / H₂ ≤ 4 / T₀ := by rw [div_le_div_iff₀ hH₂_pos hT_pos]; linarith
    linarith [show (4 : ℝ) / T₀ + 4 / T₀ = 8 / T₀ by ring]
  let E := perronErrTerm X H₁ H₂
  set N2 : ℕ := ⌊2 * X⌋₊
  set S_all : Finset ℕ := Finset.Icc 1 N2
  set S_mid : Finset ℕ := S_all.filter (fun n => X / 2 < (n : ℝ) ∧ 1 / 2 ≤ |(n : ℝ) - X|)
  change ∑ n ∈ S_mid, E n ≤ 3000 * (X ^ (3 / 4 : ℝ) / T₀)
  have hpt : ∀ n ∈ S_mid, E n ≤ (64 * Real.sqrt X / T₀) * (1 / |(n : ℝ) - X|) := fun n hn => by
    have hm := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hm.1).1
    have hnN2 : n ≤ N2 := (Finset.mem_Icc.mp hm.1).2
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_le2X : (n : ℝ) ≤ 2 * X := le_trans (by exact_mod_cast hnN2) (Nat.floor_le (by positivity))
    have habs_ge : (1 / 2 : ℝ) ≤ |(n : ℝ) - X| := hm.2.2
    have hneX : (n : ℝ) ≠ X := fun h => by rw [h, sub_self, abs_zero] at habs_ge; linarith
    have hne1 : X / (n : ℝ) ≠ 1 := fun h => hneX ((div_eq_one_iff_eq hn_pos.ne').mp h).symm
    have hstep := truncated_perron_step_bound (a := 3 / 4) (y := X / (n : ℝ)) (H₁ := H₁) (H₂ := H₂)
      (by norm_num) (div_pos hX_pos hn_pos) hne1 hH₁_pos hH₂_pos
    rw [show ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) by push_cast; rfl] at hstep
    have hiff : (1 < X / (n : ℝ)) ↔ ((n : ℝ) ≤ X) := by
      rw [one_lt_div hn_pos]; exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hneX⟩
    simp only [hiff] at hstep
    have hlog_ge : |(n : ℝ) - X| / (4 * X) ≤ |Real.log (X / (n : ℝ))| := by
      have h1 := abs_log_div_ge hX_pos hn_pos
      rw [abs_sub_comm] at h1
      have hmax : max X (n : ℝ) ≤ 2 * X := max_le (by linarith) hn_le2X
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)).trans h1
    have hXn : (X / (n : ℝ)) ^ (3 / 4 : ℝ) ≤ 2 := by
      have hle2 : X / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hn_pos]; linarith [hm.2.1]
      calc (X / (n : ℝ)) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hle2 (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hinv_sqrt : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 / Real.sqrt X := by
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
          div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_pos.mpr hX_pos)]
      have hsq := Real.sqrt_le_sqrt (show X ≤ 4 * (n : ℝ) by linarith [hm.2.1])
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsq
      linarith
    have hpi_inv : 1 / (Real.pi * |Real.log (X / (n : ℝ))|) ≤ (2 * X) / |(n : ℝ) - X| := by
      have hlog_pos : 0 < |Real.log (X / (n : ℝ))| := lt_of_lt_of_le (by positivity) hlog_ge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ 2 * X * Real.pi)
      have hrew : 2 * X * Real.pi * (|(n : ℝ) - X| / (4 * X)) = (Real.pi / 2) * |(n : ℝ) - X| := by
        field_simp [hX_pos.ne']; ring
      have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
      nlinarith [abs_nonneg ((n : ℝ) - X)]
    dsimp only [E, perronErrTerm]; simp only [hn0, ↓reduceIte]
    have hX_eq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
    calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * _
        ≤ (2 / Real.sqrt X) * (2 * ((2 * X) / |(n : ℝ) - X|) * (8 / T₀)) := by
          have h1' : (X / (n : ℝ)) ^ (3 / 4 : ℝ) / (Real.pi * |Real.log (X / (n : ℝ))|) * (1 / H₁ + 1 / H₂) ≤
              2 * ((2 * X) / |(n : ℝ) - X|) * (8 / T₀) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul (mul_le_mul hXn hpi_inv (by positivity) (by norm_num)) hinvH
              (by positivity) (by positivity)
          exact mul_le_mul hinv_sqrt (hstep.trans h1') (norm_nonneg _) (by positivity)
      _ = (64 * Real.sqrt X / T₀) * (1 / |(n : ℝ) - X|) := by
          field_simp [(Real.sqrt_pos.mpr hX_pos).ne', hT_pos.ne', (by linarith : |(n : ℝ) - X| ≠ 0)]
          nlinarith [hX_eq]
  -- Split `S_mid` into `n < X` and `X < n`, map each injectively to `Icc 1 (N2 + 1)`
  set SL : Finset ℕ := S_mid.filter (fun n => (n : ℝ) < X)
  set SR : Finset ℕ := S_mid.filter (fun n => ¬((n : ℝ) < X))
  have hharm : ∑ k ∈ Finset.Icc 1 (N2 + 1), (1 / (k : ℝ)) ≤ 2 + Real.log ((N2 + 1 : ℕ) : ℝ) := by
    have h1 := sum_Ioc_inv_le_log_any (a := (1 : ℝ)) (b := ((N2 + 1 : ℕ) : ℝ))
      (by norm_num) (by exact_mod_cast (Nat.succ_pos N2 : 1 ≤ N2 + 1))
    rw [Nat.floor_one, Nat.floor_natCast, div_one] at h1
    have heq : Finset.Icc 1 (N2 + 1) = insert 1 (Finset.Ioc 1 (N2 + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [heq, Finset.sum_insert (by simp), Nat.cast_one, div_one]
    linarith
  have hSL : ∑ n ∈ SL, (1 / |(n : ℝ) - X|) ≤ 2 * ∑ k ∈ Finset.Icc 1 (N2 + 1), (1 / (k : ℝ)) := by
    rw [Finset.mul_sum]
    let eL : ℕ → ℕ := fun n => ⌊X⌋₊ + 1 - n
    have hinjL : Set.InjOn eL (SL : Set ℕ) := fun a ha b hb hab => by
      have ha' : a ≤ ⌊X⌋₊ := Nat.le_floor (Finset.mem_filter.mp ha).2.le
      have hb' : b ≤ ⌊X⌋₊ := Nat.le_floor (Finset.mem_filter.mp hb).2.le
      dsimp only [eL] at hab; omega
    have hsubL : SL.image eL ⊆ Finset.Icc 1 (N2 + 1) := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have hle : n ≤ ⌊X⌋₊ := Nat.le_floor (Finset.mem_filter.mp hn).2.le
      have hfl : ⌊X⌋₊ ≤ N2 := Nat.floor_mono (by linarith)
      exact Finset.mem_Icc.mpr ⟨by dsimp only [eL]; omega, by dsimp only [eL]; omega⟩
    calc ∑ n ∈ SL, (1 / |(n : ℝ) - X|)
        ≤ ∑ n ∈ SL, (2 * (1 / (eL n : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hm := Finset.mem_filter.mp hn
          have hmid := (Finset.mem_filter.mp hm.1).2
          have hlt : (n : ℝ) < X := hm.2
          have hle : n ≤ ⌊X⌋₊ := Nat.le_floor hlt.le
          have habs : |(n : ℝ) - X| = X - (n : ℝ) := by rw [abs_of_neg (by linarith)]; ring
          rw [habs]
          set k : ℕ := eL n
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by dsimp only [k, eL]; omega)
          have hkx : (k : ℝ) / 2 ≤ X - (n : ℝ) := by
            by_cases heq : n = ⌊X⌋₊
            · have hk1 : k = 1 := by dsimp only [k, eL]; omega
              rw [hk1, Nat.cast_one]; linarith [hmid.2]
            · have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_pos.le
              have hk_eq : (k : ℝ) = (⌊X⌋₊ : ℝ) + 1 - (n : ℝ) := by
                have : k + n = ⌊X⌋₊ + 1 := by dsimp only [k, eL]; omega
                have hcast : (k : ℝ) + (n : ℝ) = (⌊X⌋₊ : ℝ) + 1 := by exact_mod_cast this
                linarith
              have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp only [k, eL]; omega : 2 ≤ k)
              linarith
          rw [show 2 * (1 / (k : ℝ)) = 1 / ((k : ℝ) / 2) by field_simp [hk_pos.ne']]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) hkx
      _ = ∑ k ∈ SL.image eL, (2 * (1 / (k : ℝ))) :=
          (Finset.sum_image (f := fun k : ℕ => 2 * (1 / (k : ℝ))) hinjL).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 (N2 + 1), (2 * (1 / (k : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubL (fun _ _ _ => by positivity)
  have hSR : ∑ n ∈ SR, (1 / |(n : ℝ) - X|) ≤ 2 * ∑ k ∈ Finset.Icc 1 (N2 + 1), (1 / (k : ℝ)) := by
    rw [Finset.mul_sum]
    let eR : ℕ → ℕ := fun n => n - ⌊X⌋₊
    have hfl_SR : ∀ n ∈ SR, ⌊X⌋₊ < n := fun n hn => by
      have hm := Finset.mem_filter.mp hn
      have hmid := Finset.mem_filter.mp hm.1
      have hge : X ≤ (n : ℝ) := not_lt.mp hm.2
      have hne : (n : ℝ) ≠ X := fun h => by rw [h, sub_self, abs_zero] at hmid; linarith [hmid.2.2]
      have hgt : X < (n : ℝ) := lt_of_le_of_ne hge hne.symm
      by_contra h; push Not at h
      have : (n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h
      linarith [Nat.floor_le hX_pos.le]
    have hinjR : Set.InjOn eR (SR : Set ℕ) := fun a ha b hb hab => by
      have ha' := hfl_SR a ha; have hb' := hfl_SR b hb
      dsimp only [eR] at hab; omega
    have hsubR : SR.image eR ⊆ Finset.Icc 1 (N2 + 1) := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have hfl := hfl_SR n hn
      have hnN2 : n ≤ N2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
      exact Finset.mem_Icc.mpr ⟨by dsimp only [eR]; omega, by dsimp only [eR]; omega⟩
    calc ∑ n ∈ SR, (1 / |(n : ℝ) - X|)
        ≤ ∑ n ∈ SR, (2 * (1 / (eR n : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hm := Finset.mem_filter.mp hn
          have hmid := (Finset.mem_filter.mp hm.1).2
          have hge : X ≤ (n : ℝ) := not_lt.mp hm.2
          have habs : |(n : ℝ) - X| = (n : ℝ) - X := abs_of_nonneg (by linarith)
          rw [habs]
          have hfl_lt : ⌊X⌋₊ < n := hfl_SR n hn
          set k : ℕ := eR n
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by dsimp only [k, eR]; omega)
          have hkx : (k : ℝ) / 2 ≤ (n : ℝ) - X := by
            by_cases heq : n = ⌊X⌋₊ + 1
            · have hk1 : k = 1 := by dsimp only [k, eR]; omega
              rw [hk1, Nat.cast_one]; linarith [hmid.2]
            · have hfl_lt1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
              have hk_eq : (k : ℝ) = (n : ℝ) - (⌊X⌋₊ : ℝ) := by
                have : k + ⌊X⌋₊ = n := by dsimp only [k, eR]; omega
                have hcast : (k : ℝ) + (⌊X⌋₊ : ℝ) = (n : ℝ) := by exact_mod_cast this
                linarith
              have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp only [k, eR]; omega : 2 ≤ k)
              linarith
          rw [show 2 * (1 / (k : ℝ)) = 1 / ((k : ℝ) / 2) by field_simp [hk_pos.ne']]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) hkx
      _ = ∑ k ∈ SR.image eR, (2 * (1 / (k : ℝ))) :=
          (Finset.sum_image (f := fun k : ℕ => 2 * (1 / (k : ℝ))) hinjR).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 (N2 + 1), (2 * (1 / (k : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubR (fun _ _ _ => by positivity)
  have hlog_rpow : 2 + Real.log ((N2 + 1 : ℕ) : ℝ) ≤ 10 * X ^ (1 / 4 : ℝ) := by
    have hN2_le : ((N2 + 1 : ℕ) : ℝ) ≤ 3 * X := by
      push_cast; linarith [Nat.floor_le (show 0 ≤ 2 * X by positivity)]
    have hl : Real.log ((N2 + 1 : ℕ) : ℝ) ≤ 4 * (3 * X) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hN2_le
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 3 * X) (1 / 4 : ℝ))
      rw [Real.log_rpow (by positivity)] at h2; linarith
    have h3r : (3 * X) ^ (1 / 4 : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hX_pos.le]
      have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (3 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by norm_num
          _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hX_pos.le _)
    have hX14 : 1 ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hsqrt_mul : Real.sqrt X * X ^ (1 / 4 : ℝ) = X ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]; norm_num
  calc ∑ n ∈ S_mid, E n
      ≤ ∑ n ∈ S_mid, (64 * Real.sqrt X / T₀) * (1 / |(n : ℝ) - X|) := Finset.sum_le_sum hpt
    _ = (64 * Real.sqrt X / T₀) * ∑ n ∈ S_mid, (1 / |(n : ℝ) - X|) := (Finset.mul_sum _ _ _).symm
    _ = (64 * Real.sqrt X / T₀) * ((∑ n ∈ SL, (1 / |(n : ℝ) - X|)) + (∑ n ∈ SR, (1 / |(n : ℝ) - X|))) := by
        rw [Finset.sum_filter_add_sum_filter_not]
    _ ≤ (64 * Real.sqrt X / T₀) * (4 * (2 + Real.log ((N2 + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (64 * Real.sqrt X / T₀) * (4 * (10 * X ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2560 * ((Real.sqrt X * X ^ (1 / 4 : ℝ)) / T₀) := by ring
    _ = 2560 * (X ^ (3 / 4 : ℝ) / T₀) := by rw [hsqrt_mul]
    _ ≤ 3000 * (X ^ (3 / 4 : ℝ) / T₀) := by
        have : 0 ≤ X ^ (3 / 4 : ℝ) / T₀ := by positivity
        linarith

private lemma perron_lo_sum_bound {X T₀ H₁ H₂ : ℝ} (hX : 2 ≤ X) (hT₀ : 4 ≤ T₀)
    (hH₁ : T₀ / 4 ≤ H₁) (hH₂ : T₀ / 4 ≤ H₂) :
    ∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ X / 2),
      perronErrTerm X H₁ H₂ n ≤ 80 * X ^ (3 / 4 : ℝ) / T₀ := by
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T₀ := by linarith
  have hH₁_pos : 0 < H₁ := by linarith
  have hH₂_pos : 0 < H₂ := by linarith
  have hinvH : 1 / H₁ + 1 / H₂ ≤ 8 / T₀ := by
    have h1 : 1 / H₁ ≤ 4 / T₀ := by rw [div_le_div_iff₀ hH₁_pos hT_pos]; linarith
    have h2 : 1 / H₂ ≤ 4 / T₀ := by rw [div_le_div_iff₀ hH₂_pos hT_pos]; linarith
    linarith [show (4 : ℝ) / T₀ + 4 / T₀ = 8 / T₀ by ring]
  let E := perronErrTerm X H₁ H₂
  let M_tail : ℕ → ℝ := fun n => (16 * X ^ (3 / 4 : ℝ) / T₀) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹
  have hM_tail_sum : Summable M_tail := summable_nat_rpow_inv_five_fourths.mul_left _
  set N2 : ℕ := ⌊2 * X⌋₊
  set S_all : Finset ℕ := Finset.Icc 1 N2
  set S_lo : Finset ℕ := S_all.filter (fun n : ℕ => (n : ℝ) ≤ X / 2)
  change ∑ n ∈ S_lo, E n ≤ 80 * X ^ (3 / 4 : ℝ) / T₀
  have hpt : ∀ n ∈ S_lo, E n ≤ M_tail n := fun n hn => by
    have hm := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hm.1).1
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hleX : (n : ℝ) ≤ X := by linarith [hm.2]
    have hltX : 1 < X / (n : ℝ) := (one_lt_div hn_pos).mpr (by linarith [hm.2])
    have hne1 : X / (n : ℝ) ≠ 1 := ne_of_gt hltX
    have hstep := truncated_perron_step_bound (a := 3 / 4) (y := X / (n : ℝ)) (H₁ := H₁) (H₂ := H₂)
      (by norm_num) (div_pos hX_pos hn_pos) hne1 hH₁_pos hH₂_pos
    rw [show ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) by push_cast; rfl] at hstep
    simp only [hltX, ↓reduceIte] at hstep
    have hlog2 : (1 / 2 : ℝ) ≤ |Real.log (X / (n : ℝ))| := by
      have h2 : (2 : ℝ) ≤ X / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith [hm.2]
      rw [abs_of_nonneg (Real.log_nonneg hltX.le)]
      linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
    have hpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (X / (n : ℝ)) ^ (3 / 4 : ℝ) =
        X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
      rw [Real.div_rpow hX_pos.le hn_pos.le, Real.rpow_neg hn_pos.le]
      have hmul : ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 4 : ℝ))⁻¹ = ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
        rw [← mul_inv, ← Real.rpow_add hn_pos]; norm_num
      calc ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (X ^ (3 / 4 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ))
          = X ^ (3 / 4 : ℝ) * (((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 4 : ℝ))⁻¹) := by ring
        _ = X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by rw [hmul]
    have hpi : 1 / (Real.pi * |Real.log (X / (n : ℝ))|) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    dsimp only [E, perronErrTerm, M_tail]; simp only [hn0, hleX, ↓reduceIte]
    calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * _
        ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((X / (n : ℝ)) ^ (3 / 4 : ℝ) / (Real.pi * |Real.log (X / (n : ℝ))|) * (1 / H₁ + 1 / H₂)) :=
          mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hn_pos.le _)
      _ = X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * (1 / (Real.pi * |Real.log (X / (n : ℝ))|)) * (1 / H₁ + 1 / H₂) := by
          rw [← hpow]; ring
      _ ≤ X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * 1 * (8 / T₀) := by
          have h1 := mul_le_mul_of_nonneg_left hpi (by positivity : 0 ≤ X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹)
          exact mul_le_mul h1 hinvH (by positivity) (by positivity)
      _ ≤ (16 * X ^ (3 / 4 : ℝ) / T₀) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
          have : 0 ≤ X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ / T₀ := by positivity
          linarith [show X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * 1 * (8 / T₀) =
              8 * (X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ / T₀) by ring,
            show (16 * X ^ (3 / 4 : ℝ) / T₀) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ =
              16 * (X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ / T₀) by ring]
  calc ∑ n ∈ S_lo, E n ≤ ∑ n ∈ S_lo, M_tail n := Finset.sum_le_sum hpt
    _ ≤ ∑' n : ℕ, M_tail n := hM_tail_sum.sum_le_tsum S_lo (fun _ _ => by dsimp only [M_tail]; positivity)
    _ ≤ 80 * X ^ (3 / 4 : ℝ) / T₀ := by
        dsimp only [M_tail]; rw [tsum_mul_left]
        calc (16 * X ^ (3 / 4 : ℝ) / T₀) * _ ≤ (16 * X ^ (3 / 4 : ℝ) / T₀) * 5 :=
              mul_le_mul_of_nonneg_left tsum_nat_rpow_inv_five_fourths_le_five (by positivity)
          _ = 80 * X ^ (3 / 4 : ℝ) / T₀ := by ring

set_option maxHeartbeats 800000 in
/-- Single-cutoff Perron error sum over all `n ≥ 1` at `a = 3 / 4`. -/
theorem perron_single_cutoff_sum_bound {X T₀ H₁ H₂ : ℝ} (hX : 2 ≤ X) (hT₀ : 4 ≤ T₀)
    (hH₁ : T₀ / 4 ≤ H₁) (hH₂ : T₀ / 4 ≤ H₂) (hHsum : H₁ + H₂ ≤ 2 * T₀) :
    let E : ℕ → ℝ := fun n =>
      if n = 0 then 0
      else (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ‖(1 / (2 * Real.pi) : ℂ) *
          (∫ v in (-H₁)..H₂, ((X / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (v : ℂ) * Complex.I) /
            ((3 / 4 : ℂ) + (v : ℂ) * Complex.I)) -
          (if (n : ℝ) ≤ X then (1 : ℂ) else 0)‖
    Summable E ∧ ∑' n : ℕ, E n ≤ 3500 * (X ^ (3 / 4 : ℝ) / T₀ + (1 + Real.log T₀) / Real.sqrt X) := by
  change Summable (perronErrTerm X H₁ H₂) ∧
    ∑' n : ℕ, perronErrTerm X H₁ H₂ n ≤ 3500 * (X ^ (3 / 4 : ℝ) / T₀ + (1 + Real.log T₀) / Real.sqrt X)
  let E := perronErrTerm X H₁ H₂
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T₀ := by linarith
  have hH₁_pos : 0 < H₁ := by linarith
  have hH₂_pos : 0 < H₂ := by linarith
  have hinvH : 1 / H₁ + 1 / H₂ ≤ 8 / T₀ := by
    have h1 : 1 / H₁ ≤ 4 / T₀ := by rw [div_le_div_iff₀ hH₁_pos hT_pos]; linarith
    have h2 : 1 / H₂ ≤ 4 / T₀ := by rw [div_le_div_iff₀ hH₂_pos hT_pos]; linarith
    linarith [show (4 : ℝ) / T₀ + 4 / T₀ = 8 / T₀ by ring]
  -- Majorant `M n` valid for all `n`
  let M_tail : ℕ → ℝ := fun n => (16 * X ^ (3 / 4 : ℝ) / T₀) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹
  have hM_tail_sum : Summable M_tail := summable_nat_rpow_inv_five_fourths.mul_left _
  have hE_nn : ∀ n, 0 ≤ E n := fun n => by
    dsimp only [E, perronErrTerm]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (norm_nonneg _)
  -- For `n > 2 X`, `|log(X/n)| ≥ log 2 ≥ 1/2`, so `E n ≤ M_tail n`!
  have hE_large : ∀ n : ℕ, 2 * X < (n : ℝ) → E n ≤ M_tail n := fun n hn => by
    have hn0 : n ≠ 0 := by intro h; rw [h] at hn; simp at hn; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hnot_le : ¬((n : ℝ) ≤ X) := by linarith
    have hnot_lt : ¬(1 < X / (n : ℝ)) := by rw [one_lt_div hn_pos]; linarith
    have hne1 : X / (n : ℝ) ≠ 1 := by intro h; rw [div_eq_one_iff_eq hn_pos.ne'] at h; linarith
    have hstep := truncated_perron_step_bound (a := 3 / 4) (y := X / (n : ℝ)) (H₁ := H₁) (H₂ := H₂)
      (by norm_num) (div_pos hX_pos hn_pos) hne1 hH₁_pos hH₂_pos
    rw [show ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) by push_cast; rfl] at hstep
    simp only [hnot_lt, ↓reduceIte] at hstep
    have hlog2 : (1 / 2 : ℝ) ≤ |Real.log (X / (n : ℝ))| := by
      have h2 : (2 : ℝ) < (n : ℝ) / X := by rw [lt_div_iff₀ hX_pos]; linarith
      have hl := Real.log_le_log (by norm_num) h2.le
      rw [← abs_neg, ← Real.log_inv, inv_div, abs_of_nonneg (Real.log_nonneg (by linarith))]
      linarith [Real.log_two_gt_d9]
    have hpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (X / (n : ℝ)) ^ (3 / 4 : ℝ) =
        X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
      rw [Real.div_rpow hX_pos.le hn_pos.le, Real.rpow_neg hn_pos.le]
      have hmul : ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 4 : ℝ))⁻¹ = ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
        rw [← mul_inv, ← Real.rpow_add hn_pos]; norm_num
      calc ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (X ^ (3 / 4 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ))
          = X ^ (3 / 4 : ℝ) * (((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 4 : ℝ))⁻¹) := by ring
        _ = X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by rw [hmul]
    have hpi : 1 / (Real.pi * |Real.log (X / (n : ℝ))|) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    dsimp only [E, perronErrTerm, M_tail]; simp only [hn0, hnot_le, ↓reduceIte]
    calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * _
        ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((X / (n : ℝ)) ^ (3 / 4 : ℝ) / (Real.pi * |Real.log (X / (n : ℝ))|) * (1 / H₁ + 1 / H₂)) :=
          mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hn_pos.le _)
      _ = X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * (1 / (Real.pi * |Real.log (X / (n : ℝ))|)) * (1 / H₁ + 1 / H₂) := by
          rw [← hpow]; ring
      _ ≤ X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * 1 * (8 / T₀) := by
          have h1 := mul_le_mul_of_nonneg_left hpi (by positivity : 0 ≤ X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹)
          exact mul_le_mul h1 hinvH (by positivity) (by positivity)
      _ ≤ (16 * X ^ (3 / 4 : ℝ) / T₀) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
          have : 0 ≤ X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ / T₀ := by positivity
          linarith [show X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * 1 * (8 / T₀) =
              8 * (X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ / T₀) by ring,
            show (16 * X ^ (3 / 4 : ℝ) / T₀) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ =
              16 * (X ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ / T₀) by ring]
  -- Summability follows immediately from finite exception set `{n | n ≤ ⌊2 X⌋₊}`!
  set N2 : ℕ := ⌊2 * X⌋₊
  have hE_sum : Summable E := by
    refine Summable.of_nonneg_of_le hE_nn (fun n => ?_) (hM_tail_sum.add (summable_of_ne_finset_zero (s := Finset.range (N2 + 1))
      (f := fun n => if n ∈ Finset.range (N2 + 1) then E n else 0) (fun n hn => by simp [hn])))
    by_cases h : n ∈ Finset.range (N2 + 1)
    · simp only [h, ↓reduceIte]; linarith [show 0 ≤ M_tail n by dsimp only [M_tail]; positivity]
    · simp only [h, ↓reduceIte, add_zero]
      have hgt : 2 * X < (n : ℝ) := by
        rw [Finset.mem_range, not_lt] at h
        have := Nat.lt_floor_add_one (2 * X)
        have hcast : ((N2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        push_cast at hcast; linarith
      exact hE_large n hgt
  refine ⟨hE_sum, ?_⟩
  -- Split `∑' n, E n = ∑_{n ≤ N2} E n + ∑'_{n > N2} E n`
  have hsplit : ∑' n : ℕ, E n = (∑ n ∈ Finset.range (N2 + 1), E n) +
      ∑' n : ℕ, (if n ∈ Finset.range (N2 + 1) then 0 else E n) := by
    have h1 := hE_sum.sum_add_tsum_compl (s := Finset.range (N2 + 1))
    rw [← h1]; congr 1
    rw [tsum_subtype ((Finset.range (N2 + 1) : Set ℕ))ᶜ E]
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hn) E
    · exact Set.indicator_of_mem (Set.mem_compl hn) E
  rw [hsplit]
  -- Bound the tail `n > N2`:
  have htail_bd : ∑' n : ℕ, (if n ∈ Finset.range (N2 + 1) then 0 else E n) ≤ 80 * X ^ (3 / 4 : ℝ) / T₀ := by
    have hle : ∑' n : ℕ, (if n ∈ Finset.range (N2 + 1) then 0 else E n) ≤ ∑' n : ℕ, M_tail n := by
      refine Summable.tsum_le_tsum (fun n => ?_) ?_ hM_tail_sum
      · split_ifs with hn
        · dsimp only [M_tail]; positivity
        · rw [Finset.mem_range, not_lt] at hn
          have := Nat.lt_floor_add_one (2 * X)
          have hcast : ((N2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          push_cast at hcast
          exact hE_large n (by linarith)
      · exact Summable.of_nonneg_of_le (fun n => by split_ifs; exact le_rfl; exact hE_nn n)
          (fun n => by split_ifs; exact hE_nn n; exact le_rfl) hE_sum
    have hM5 : ∑' n : ℕ, M_tail n ≤ 80 * X ^ (3 / 4 : ℝ) / T₀ := by
      dsimp only [M_tail]; rw [tsum_mul_left]
      calc (16 * X ^ (3 / 4 : ℝ) / T₀) * ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹
          ≤ (16 * X ^ (3 / 4 : ℝ) / T₀) * 5 := mul_le_mul_of_nonneg_left tsum_nat_rpow_inv_five_fourths_le_five (by positivity)
        _ = 80 * X ^ (3 / 4 : ℝ) / T₀ := by ring
    exact hle.trans hM5
  -- Split `Finset.range (N2 + 1)` into:
  -- S_lo (`1 ≤ n ≤ X / 2`), S_near (`|n - X| < 1 / 2`), S_mid (`X / 2 < n ≤ 2 X` and `|n - X| ≥ 1 / 2`)
  set S_all : Finset ℕ := Finset.Icc 1 N2
  have hsum_eq : ∑ n ∈ Finset.range (N2 + 1), E n = ∑ n ∈ S_all, E n := by
    have h0 : E 0 = 0 := by simp [E, perronErrTerm]
    have hrew : Finset.range (N2 + 1) = insert 0 S_all := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc, S_all]; omega
    rw [hrew, Finset.sum_insert (by simp [S_all]), h0, zero_add]
  rw [hsum_eq]
  set S_lo : Finset ℕ := S_all.filter (fun n => (n : ℝ) ≤ X / 2)
  set S_near : Finset ℕ := S_all.filter (fun n => X / 2 < (n : ℝ) ∧ |(n : ℝ) - X| < 1 / 2)
  set S_mid : Finset ℕ := S_all.filter (fun n => X / 2 < (n : ℝ) ∧ 1 / 2 ≤ |(n : ℝ) - X|)
  have hpart : ∑ n ∈ S_all, E n = (∑ n ∈ S_lo, E n) + (∑ n ∈ S_near, E n) + (∑ n ∈ S_mid, E n) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S_all (fun n : ℕ => (n : ℝ) ≤ X / 2) E).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (S_all.filter (fun n : ℕ => ¬((n : ℝ) ≤ X / 2)))
      (fun n : ℕ => |(n : ℝ) - X| < 1 / 2) E).symm
    have hA : (S_all.filter (fun n : ℕ => ¬((n : ℝ) ≤ X / 2))).filter (fun n : ℕ => |(n : ℝ) - X| < 1 / 2) = S_near := by
      ext n; simp [S_near, not_le, and_assoc]
    have hB : (S_all.filter (fun n : ℕ => ¬((n : ℝ) ≤ X / 2))).filter (fun n : ℕ => ¬(|(n : ℝ) - X| < 1 / 2)) = S_mid := by
      ext n; simp [S_mid, not_le, not_lt, and_assoc]
    rw [hA, hB] at h2; linarith
  rw [hpart]
  have hlo_bd : ∑ n ∈ S_lo, E n ≤ 80 * X ^ (3 / 4 : ℝ) / T₀ := perron_lo_sum_bound hX hT₀ hH₁ hH₂
  have hnear_bd : ∑ n ∈ S_near, E n ≤ 20 * (1 + Real.log T₀) / Real.sqrt X :=
    perron_near_sum_bound hX hT₀ hH₁ hH₂ hHsum
  have hmid_bd : ∑ n ∈ S_mid, E n ≤ 3000 * (X ^ (3 / 4 : ℝ) / T₀) :=
    perron_mid_sum_bound hX hT₀ hH₁ hH₂
  have hterm1 : 0 ≤ X ^ (3 / 4 : ℝ) / T₀ := by positivity
  have hterm2 : 0 ≤ (1 + Real.log T₀) / Real.sqrt X := by
    have : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith); positivity
  have hrew1 : 80 * X ^ (3 / 4 : ℝ) / T₀ = 80 * (X ^ (3 / 4 : ℝ) / T₀) := by ring
  have hrew2 : 20 * (1 + Real.log T₀) / Real.sqrt X = 20 * ((1 + Real.log T₀) / Real.sqrt X) := by ring
  linarith only [htail_bd, hlo_bd, hnear_bd, hmid_bd, hterm1, hterm2, hrew1, hrew2]


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `perron_single_cutoff_sum_bound` instantiates at `X = 10`, `T₀ = 20`,
`H₁ = 10`, `H₂ = 10`. -/
example :
    ∃ s : ℝ, s ≤ 3500 * ((10 : ℝ) ^ (3 / 4 : ℝ) / 20 + (1 + Real.log 20) / Real.sqrt 10) :=
  ⟨_, (perron_single_cutoff_sum_bound (X := 10) (T₀ := 20) (H₁ := 10) (H₂ := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2⟩

end BallotBessel.ShellBase
