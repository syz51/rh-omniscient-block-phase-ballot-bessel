/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.ShellLowerBound.T3D_HaarFactorizationPart3

/-!
# Track 3D — Exact `11C` Shell Haar `dT₀ / T₀` Factorization (`T3D_HaarFactorization`)

Assembles `T3D_HaarFactorizationPart1`–`Part3` to prove the diagonal bound (`haar_diag_bound`),
shifted off-diagonal bound (`haar_offdiag_bound`), and the headline exact Haar factorization
theorem (`haar_shell_factorization`) for `haarAvgShellEnergy c₀ X ω`:
```
|haarAvgShellEnergy c₀ X ω
  - (log 2 / log ω) * logDiagSum N₁ N₂
  - 2 * Re ∑_{r=1}^R offDiagWeight c₀ r * (logChowlaSum N₁ N₂ r / log ω)|
  ≤ 32 * c₀² / R + (4 + 16 * R) / log ω + 80 * (R + 1)³ / N₁.
```
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Finset

namespace HardGapBarrier1.ShellLowerBound

noncomputable section

/-- Diagonal Haar bound `|(1 / log ω) ∫ haarDiagFn - (log 2 / log ω) logDiagSum N₁ N₂| ≤ 4 / log ω`. -/
lemma haar_diag_bound {c₀ X ω : ℝ} (hc₀ : 1 ≤ c₀) (hω : 4 ≤ ω) (hX : 0 < X) :
    let N₁ := c₀ * X / (2 * Real.pi * ω)
    let N₂ := c₀ * X / (2 * Real.pi)
    let M : ℕ := ⌊2 * N₂⌋₊
    |(1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarDiagFn c₀ M T₀) -
      (Real.log 2 / Real.log ω) * logDiagSum N₁ N₂| ≤ 4 / Real.log ω := by
  intro N₁ N₂ M
  have hc0 : 0 < c₀ := by linarith
  have hω0 : 0 < ω := by linarith
  have hlogω : 0 < Real.log ω := Real.log_pos (by linarith)
  have hXω_pos : 0 < X / ω := div_pos hX hω0
  have hXω_le : X / ω ≤ X := div_le_self hX.le (by linarith)
  have hN₁_pos : 0 < N₁ := by dsimp only [N₁]; positivity
  have hN₂_pos : 0 < N₂ := by dsimp only [N₂]; positivity
  have hint_diag : ∫ T₀ in (X / ω)..X, haarDiagFn c₀ M T₀ =
      ∑ n ∈ Finset.Icc 1 M, ∫ T₀ in (X / ω)..X,
        Set.indicator (Set.Ico (Real.pi * (n : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
          (fun T => (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) / T) T₀ :=
    intervalIntegral_finset_sum fun n _ => (integral_indicator_Ico_eq hXω_le
      (continuousOn_const.div continuousOn_id (fun T (hT : T ∈ Set.Icc (X / ω) X) =>
        ne_of_gt (lt_of_lt_of_le hXω_pos hT.1)))).1
  have hlogDiag_rew : Real.log 2 * logDiagSum N₁ N₂ =
      ∑ n ∈ Finset.Icc 1 M, if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ then
        Real.log 2 * (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) else 0 := by
    unfold logDiagSum; rw [Finset.mul_sum]
    have hsub : Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ ⊆ Finset.Icc 1 M := fun n hn => by
      rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]
      exact ⟨by omega, le_trans hn.2 (Nat.floor_mono (by linarith))⟩
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun n hn => by simp [hn]
    · intro n _ hnot; simp [hnot]
  rw [show (Real.log 2 / Real.log ω) * logDiagSum N₁ N₂ = (1 / Real.log ω) * (Real.log 2 * logDiagSum N₁ N₂) by ring,
    ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hlogω), hint_diag, hlogDiag_rew, ← Finset.sum_sub_distrib]
  suffices hdiff : |∑ n ∈ Finset.Icc 1 M, ((∫ T₀ in (X / ω)..X,
      Set.indicator (Set.Ico (Real.pi * (n : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
        (fun T => (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) / T) T₀) -
      (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ then Real.log 2 * (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) else 0))| ≤ 4 by
    calc (1 / Real.log ω) * _ ≤ (1 / Real.log ω) * 4 := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 4 / Real.log ω := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ n ∈ Finset.Icc 1 M,
      |(∫ T₀ in (X / ω)..X,
        Set.indicator (Set.Ico (Real.pi * (n : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
          (fun T => (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) / T) T₀) -
        (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ then Real.log 2 * (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) else 0)| ≤
      (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊ then (1 : ℝ) / (n : ℝ) else 0) +
      (if n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊ then (1 : ℝ) / (n : ℝ) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hcont_g : ContinuousOn (fun T : ℝ => (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) / T)
        (Set.Icc (X / ω) X) :=
      continuousOn_const.div continuousOn_id (fun T hT => ne_of_gt (lt_of_lt_of_le hXω_pos hT.1))
    have hico := integral_indicator_Ico_eq (a := X / ω) (b := X)
      (u := Real.pi * (n : ℝ) / c₀) (v := 2 * Real.pi * (n : ℝ) / c₀) hXω_le hcont_g
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hmu2 : (ArithmeticFunction.moebius n : ℝ) ^ 2 ≤ 1 := sq_moebius_le_one n
    have hint_bnd : |∫ T₀ in (X / ω)..X,
        Set.indicator (Set.Ico (Real.pi * (n : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
          (fun T => (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) / T) T₀| ≤
        Real.log 2 * (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) := by
      have hb := hico.2.2.2 (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ))
        (fun T hT => by rw [abs_div, abs_of_pos (lt_of_lt_of_le hXω_pos hT.1), abs_of_nonneg (by positivity)])
        hXω_pos (by positivity) (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hc0.le)
      rw [show (2 * Real.pi * (n : ℝ) / c₀) / (Real.pi * (n : ℝ) / c₀) = 2 by
        field_simp [hc0.ne', Real.pi_ne_zero, hn0.ne']] at hb
      linarith
    by_cases h1 : n ≤ ⌊N₁⌋₊
    · have hle : (n : ℝ) ≤ N₁ := le_trans (by exact_mod_cast h1) (Nat.floor_le hN₁_pos.le)
      have hv_le : 2 * Real.pi * (n : ℝ) / c₀ ≤ X / ω := by
        have hrew : X / ω = N₁ * (2 * Real.pi / c₀) := by dsimp only [N₁]; field_simp [hc0.ne', hω0.ne', Real.pi_ne_zero]
        rw [hrew, show 2 * Real.pi * (n : ℝ) / c₀ = (n : ℝ) * (2 * Real.pi / c₀) by ring]
        exact mul_le_mul_of_nonneg_right hle (by positivity)
      have hnotI : n ∉ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ := by rw [Finset.mem_Ioc]; omega
      rw [hico.2.2.1 (Or.inl hv_le)]; simp only [hnotI, ↓reduceIte, sub_self, abs_zero]
      have : (0 : ℝ) ≤ (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊ then (1 : ℝ) / (n : ℝ) else 0) := by split_ifs <;> positivity
      have : (0 : ℝ) ≤ (if n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊ then (1 : ℝ) / (n : ℝ) else 0) := by split_ifs <;> positivity
      linarith
    · by_cases h2 : n ≤ ⌊2 * N₁⌋₊
      · have hmem1 : n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊ := Finset.mem_Ioc.mpr ⟨by omega, h2⟩
        simp only [hmem1, ↓reduceIte]
        have hnn : 0 ≤ ∫ T₀ in (X / ω)..X,
            Set.indicator (Set.Ico (Real.pi * (n : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
              (fun T => (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) / T) T₀ :=
          intervalIntegral.integral_nonneg hXω_le fun T hT => by
            by_cases hm : T ∈ Set.Ico (Real.pi * (n : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀)
            · rw [Set.indicator_of_mem hm]; exact div_nonneg (by positivity) (lt_of_lt_of_le hXω_pos hT.1).le
            · rw [Set.indicator_of_notMem hm]
        have hle_inv : Real.log 2 * (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
          have h1' : ((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ) ≤ 1 / (n : ℝ) :=
            div_le_div_of_nonneg_right hmu2 hn0.le
          exact (mul_le_mul hlog2 h1' (by positivity) zero_le_one).trans (one_mul _).le
        have h0_2 : 0 ≤ (if n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊ then (1 : ℝ) / (n : ℝ) else 0) := by split_ifs <;> positivity
        by_cases hmI : n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ <;> simp only [hmI, ↓reduceIte] <;> rw [abs_le] <;> constructor <;> linarith [abs_le.mp hint_bnd]
      · by_cases h3 : n ≤ ⌊N₂⌋₊
        · have hau : X / ω ≤ Real.pi * (n : ℝ) / c₀ := by
            have hgt : 2 * N₁ < (n : ℝ) := (Nat.floor_lt (by positivity)).mp (by omega)
            have hrew : X / ω = (2 * N₁) * (Real.pi / c₀) := by dsimp only [N₁]; field_simp [hc0.ne', hω0.ne', Real.pi_ne_zero]
            rw [hrew, show Real.pi * (n : ℝ) / c₀ = (n : ℝ) * (Real.pi / c₀) by ring]
            exact mul_le_mul_of_nonneg_right hgt.le (by positivity)
          have hvb : 2 * Real.pi * (n : ℝ) / c₀ ≤ X := by
            have hle : (n : ℝ) ≤ N₂ := le_trans (by exact_mod_cast h3) (Nat.floor_le (by positivity))
            dsimp only [N₂] at hle; rw [div_le_iff₀ hc0]; rw [le_div_iff₀ (by positivity)] at hle; linarith
          have hmemI : n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ := Finset.mem_Ioc.mpr ⟨by omega, h3⟩
          simp only [hmemI, ↓reduceIte]
          rw [hico.2.1 hau hvb (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hc0.le)]
          have heval : ∫ T in (Real.pi * (n : ℝ) / c₀)..(2 * Real.pi * (n : ℝ) / c₀),
              (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) / T =
              Real.log 2 * (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) := by
            have hrew : (fun T : ℝ => (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) / T) =
                fun T : ℝ => (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) * T⁻¹ := by
              funext T; rw [div_eq_mul_inv]
            rw [hrew, intervalIntegral.integral_const_mul,
              integral_inv_of_pos (by positivity) (by positivity),
              show (2 * Real.pi * (n : ℝ) / c₀) / (Real.pi * (n : ℝ) / c₀) = 2 by
                field_simp [hc0.ne', Real.pi_ne_zero, hn0.ne'], mul_comm]
          rw [heval, sub_self, abs_zero]
          have : (0 : ℝ) ≤ (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊ then (1 : ℝ) / (n : ℝ) else 0) := by split_ifs <;> positivity
          have : (0 : ℝ) ≤ (if n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊ then (1 : ℝ) / (n : ℝ) else 0) := by split_ifs <;> positivity
          linarith
        · have hnotI : n ∉ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ := by rw [Finset.mem_Ioc]; omega
          have hmem2 : n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊ := Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp hn).2⟩
          simp only [hnotI, hmem2, ↓reduceIte, sub_zero]
          have hle_inv : Real.log 2 * (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
            have h1' : ((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ) ≤ 1 / (n : ℝ) :=
              div_le_div_of_nonneg_right hmu2 hn0.le
            exact (mul_le_mul hlog2 h1' (by positivity) zero_le_one).trans (one_mul _).le
          have h0_1 : 0 ≤ (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊ then (1 : ℝ) / (n : ℝ) else 0) := by split_ifs <;> positivity
          linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hs1 : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊), (1 : ℝ) / (n : ℝ) ≤ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2)
      fun _ _ _ => by positivity).trans ?_
    have h := sum_Ioc_inv_le_log_any hN₁_pos (by linarith : N₁ ≤ 2 * N₁)
    rw [show 2 * N₁ / N₁ = 2 by field_simp [hN₁_pos.ne']] at h; linarith [Real.log_two_lt_d9]
  have hs2 : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊), (1 : ℝ) / (n : ℝ) ≤ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2)
      fun _ _ _ => by positivity).trans ?_
    have h := sum_Ioc_inv_le_log_any hN₂_pos (by linarith : N₂ ≤ 2 * N₂)
    rw [show 2 * N₂ / N₂ = 2 by field_simp [hN₂_pos.ne']] at h; linarith [Real.log_two_lt_d9]
  linarith

/-- Single-shift `r` Haar factorization bound. -/
lemma haar_offdiag_bound {c₀ X ω : ℝ} {R r : ℕ}
    (hc₀ : 1 ≤ c₀) (hω : 4 ≤ ω) (hX : 0 < X)
    (hr1 : 1 ≤ r) (hrR : r ≤ R)
    (hN₁_ge : 4 * ((R : ℝ) + 2) ≤ c₀ * X / (2 * Real.pi * ω)) :
    let N₁ := c₀ * X / (2 * Real.pi * ω)
    let N₂ := c₀ * X / (2 * Real.pi)
    let M : ℕ := ⌊2 * N₂⌋₊
    |(1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarOffFn c₀ M r T₀) -
      (offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re| ≤
      8 / Real.log ω + 40 * (r : ℝ) ^ 2 / N₁ := by
  intro N₁ N₂ M
  have hc0 : 0 < c₀ := by linarith
  have hω0 : 0 < ω := by linarith
  have hlogω : 0 < Real.log ω := Real.log_pos (by linarith)
  have hXω_pos : 0 < X / ω := div_pos hX hω0
  have hXω_le : X / ω ≤ X := div_le_self hX.le (by linarith)
  have hN₁_pos : 0 < N₁ := by dsimp only [N₁]; positivity
  have hN₂_pos : 0 < N₂ := by dsimp only [N₂]; positivity
  have hlogω_ge1 : 1 ≤ Real.log ω := by
    have : Real.exp 1 ≤ ω := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hω
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hrew_rhs : (offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re =
      (1 / Real.log ω) * ((offDiagWeight c₀ r).re * logChowlaSum N₁ N₂ r) := by
    rw [Complex.re_mul_ofReal]; ring
  rw [hrew_rhs, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hlogω)]
  have hint_off : ∫ T₀ in (X / ω)..X, haarOffFn c₀ M r T₀ =
      ∑ n ∈ Finset.Icc 1 M, ∫ T₀ in (X / ω)..X,
        Set.indicator (Set.Ico (Real.pi * ((n + r : ℕ) : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
          (fun T => ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
            Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T n (n + r)).re / T) T₀ :=
    intervalIntegral_finset_sum fun n _ => (integral_indicator_Ico_eq hXω_le
      ((continuousOn_const.mul (Complex.continuous_re.comp (continuous_pairKernel n (n + r))).continuousOn).div
        continuousOn_id (fun T (hT : T ∈ Set.Icc (X / ω) X) => ne_of_gt (lt_of_lt_of_le hXω_pos hT.1)))).1
  have hchow_rew : (offDiagWeight c₀ r).re * logChowlaSum N₁ N₂ r =
      ∑ n ∈ Finset.Icc 1 M, if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ then
        (offDiagWeight c₀ r).re * (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)) / (n : ℝ))
      else 0 := by
    unfold logChowlaSum; rw [Finset.mul_sum]
    have hsub : Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ ⊆ Finset.Icc 1 M := fun n hn => by
      rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]
      exact ⟨by omega, le_trans hn.2 (Nat.floor_mono (by linarith))⟩
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun n hn => by simp [hn]
    · intro n _ hnot; simp [hnot]
  rw [hint_off, hchow_rew, ← Finset.sum_sub_distrib]
  suffices hsum_err : |∑ n ∈ Finset.Icc 1 M, ((∫ T₀ in (X / ω)..X,
      Set.indicator (Set.Ico (Real.pi * ((n + r : ℕ) : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
        (fun T => ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
          Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T n (n + r)).re / T) T₀) -
      (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ then
        (offDiagWeight c₀ r).re * (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)) / (n : ℝ))
      else 0))| ≤ 8 + 40 * (r : ℝ) ^ 2 / N₁ * Real.log ω by
    calc (1 / Real.log ω) * _ ≤ (1 / Real.log ω) * (8 + 40 * (r : ℝ) ^ 2 / N₁ * Real.log ω) :=
          mul_le_mul_of_nonneg_left hsum_err (by positivity)
      _ = 8 / Real.log ω + 40 * (r : ℝ) ^ 2 / N₁ := by field_simp [hlogω.ne']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ n ∈ Finset.Icc 1 M,
      |(∫ T₀ in (X / ω)..X,
        Set.indicator (Set.Ico (Real.pi * ((n + r : ℕ) : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
          (fun T => ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
            Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T n (n + r)).re / T) T₀) -
        (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ then
          (offDiagWeight c₀ r).re * (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)) / (n : ℝ))
        else 0)| ≤
      (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊ then 2 / (n : ℝ) else 0) +
      (if n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊ then 2 / (n : ℝ) else 0) +
      (if n ∈ Finset.Ioc ⌊2 * N₁⌋₊ ⌊N₂⌋₊ then 22 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hmu_le : |(ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_moebius_le_one n, abs_moebius_le_one (n + r),
        abs_nonneg (ArithmeticFunction.moebius n : ℝ)]
    have hsqrt_ge : (n : ℝ) ≤ Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ)) :=
      calc (n : ℝ) = Real.sqrt ((n : ℝ) * (n : ℝ)) := (Real.sqrt_mul_self hn0.le).symm
        _ ≤ Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (show (n : ℝ) ≤ ((n + r : ℕ) : ℝ) by exact_mod_cast (by omega : n ≤ n + r)) hn0.le)
    have hpk1 : ∀ T : ℝ, |(pairKernel T n (n + r)).re| ≤ 1 := fun T => by
      refine (Complex.abs_re_le_norm _).trans ?_; unfold pairKernel
      rw [norm_mul, show Complex.I * (T : ℂ) * (Real.log (((n + r : ℕ) : ℝ) / (n : ℝ)) : ℂ) =
        ((T * Real.log (((n + r : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]; exact norm_fejerHat_le_one _
    have hw_le : |(offDiagWeight c₀ r).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans ((norm_offDiagWeight_le hc0 r).trans (by linarith [Real.log_two_lt_d9]))
    have hcont_g : ContinuousOn (fun T : ℝ => ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
        Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T n (n + r)).re / T) (Set.Icc (X / ω) X) :=
      (continuousOn_const.mul (Complex.continuous_re.comp (continuous_pairKernel n (n + r))).continuousOn).div
        continuousOn_id (fun T hT => ne_of_gt (lt_of_lt_of_le hXω_pos hT.1))
    have hico := integral_indicator_Ico_eq (a := X / ω) (b := X)
      (u := Real.pi * ((n + r : ℕ) : ℝ) / c₀) (v := 2 * Real.pi * (n : ℝ) / c₀) hXω_le hcont_g
    by_cases h1 : n ≤ ⌊N₁⌋₊
    · have hle : (n : ℝ) ≤ N₁ := le_trans (by exact_mod_cast h1) (Nat.floor_le hN₁_pos.le)
      have hv_le : 2 * Real.pi * (n : ℝ) / c₀ ≤ X / ω := by
        have hrew : X / ω = N₁ * (2 * Real.pi / c₀) := by dsimp only [N₁]; field_simp [hc0.ne', hω0.ne', Real.pi_ne_zero]
        rw [hrew, show 2 * Real.pi * (n : ℝ) / c₀ = (n : ℝ) * (2 * Real.pi / c₀) by ring]
        exact mul_le_mul_of_nonneg_right hle (by positivity)
      have hnotI : n ∉ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ := by rw [Finset.mem_Ioc]; omega
      rw [hico.2.2.1 (Or.inl hv_le)]; simp only [hnotI, ↓reduceIte, sub_self, abs_zero]
      have : (0 : ℝ) ≤ (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊ then 2 / (n : ℝ) else 0) := by split_ifs <;> positivity
      have : (0 : ℝ) ≤ (if n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊ then 2 / (n : ℝ) else 0) := by split_ifs <;> positivity
      have : (0 : ℝ) ≤ (if n ∈ Finset.Ioc ⌊2 * N₁⌋₊ ⌊N₂⌋₊ then 22 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
      linarith
    · have hn_gt : N₁ < (n : ℝ) := (Nat.floor_lt hN₁_pos.le).mp (by omega)
      have hrn : r < n := by
        have hrR' : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
        have hlt : (r : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast hlt
      have huv : Real.pi * ((n + r : ℕ) : ℝ) / c₀ ≤ 2 * Real.pi * (n : ℝ) / c₀ := by
        apply div_le_div_of_nonneg_right _ hc0.le
        have hrn' : (r : ℝ) < (n : ℝ) := by exact_mod_cast hrn
        have hle2 : ((n + r : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
        nlinarith [Real.pi_pos]
      have hint_bnd : |∫ T₀ in (X / ω)..X,
          Set.indicator (Set.Ico (Real.pi * ((n + r : ℕ) : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
            (fun T => ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
              Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T n (n + r)).re / T) T₀| ≤ 1 / (n : ℝ) := by
        have hb := hico.2.2.2 (1 / (n : ℝ)) (fun T hT => by
          rw [abs_div, abs_of_pos (lt_of_lt_of_le hXω_pos hT.1), abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hfrac : |(ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)| /
              Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ)) ≤ 1 / (n : ℝ) :=
            div_le_div₀ zero_le_one hmu_le hn0 hsqrt_ge
          exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (by positivity) (hpk1 T)).trans hfrac)
            (lt_of_lt_of_le hXω_pos hT.1).le) hXω_pos (by positivity) huv
        have hlog_le : Real.log ((2 * Real.pi * (n : ℝ) / c₀) / (Real.pi * ((n + r : ℕ) : ℝ) / c₀)) ≤ 1 := by
          have hratio : (2 * Real.pi * (n : ℝ) / c₀) / (Real.pi * ((n + r : ℕ) : ℝ) / c₀) ≤ 2 := by
            rw [show (2 * Real.pi * (n : ℝ) / c₀) / (Real.pi * ((n + r : ℕ) : ℝ) / c₀) =
              2 * (n : ℝ) / ((n + r : ℕ) : ℝ) by field_simp [hc0.ne', Real.pi_ne_zero]]
            rw [div_le_iff₀ (by positivity)]; push_cast; linarith
          exact (Real.log_le_log (by positivity) hratio).trans (by linarith [Real.log_two_lt_d9])
        calc _ ≤ (1 / (n : ℝ)) * Real.log _ := hb
          _ ≤ (1 / (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = 1 / (n : ℝ) := mul_one _
      by_cases h2 : n ≤ ⌊2 * N₁⌋₊
      · have hmem1 : n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊ := Finset.mem_Ioc.mpr ⟨by omega, h2⟩
        simp only [hmem1, ↓reduceIte]
        have hrhs_le : |(offDiagWeight c₀ r).re * (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)) / (n : ℝ))| ≤ 1 / (n : ℝ) := by
          rw [abs_mul, abs_div, abs_of_pos hn0]
          exact (mul_le_of_le_one_left (by positivity) hw_le).trans (div_le_div_of_nonneg_right hmu_le hn0.le)
        have h0_2 : 0 ≤ (if n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊ then 2 / (n : ℝ) else 0) := by split_ifs <;> positivity
        have h0_3 : 0 ≤ (if n ∈ Finset.Ioc ⌊2 * N₁⌋₊ ⌊N₂⌋₊ then 22 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
        by_cases hmI : n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ <;> simp only [hmI, ↓reduceIte]
        · have htri := (abs_sub _ _).trans (add_le_add hint_bnd hrhs_le)
          linarith [show (1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) by ring]
        · rw [sub_zero]
          linarith [div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 2 by norm_num) hn0.le]
      · by_cases h3 : n ≤ ⌊N₂⌋₊
        · have hau : X / ω ≤ Real.pi * ((n + r : ℕ) : ℝ) / c₀ := by
            have hgt : 2 * N₁ < (n : ℝ) := (Nat.floor_lt (by positivity)).mp (by omega)
            have hrew : X / ω = (2 * N₁) * (Real.pi / c₀) := by dsimp only [N₁]; field_simp [hc0.ne', hω0.ne', Real.pi_ne_zero]
            rw [hrew, show Real.pi * ((n + r : ℕ) : ℝ) / c₀ = ((n + r : ℕ) : ℝ) * (Real.pi / c₀) by ring]
            exact mul_le_mul_of_nonneg_right (le_trans hgt.le (by exact_mod_cast (by omega : n ≤ n + r))) (by positivity)
          have hvb : 2 * Real.pi * (n : ℝ) / c₀ ≤ X := by
            have hle : (n : ℝ) ≤ N₂ := le_trans (by exact_mod_cast h3) (Nat.floor_le (by positivity))
            dsimp only [N₂] at hle; rw [div_le_iff₀ hc0]; rw [le_div_iff₀ (by positivity)] at hle; linarith
          have hmemI : n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ := Finset.mem_Ioc.mpr ⟨by omega, h3⟩
          have hmem3 : n ∈ Finset.Ioc ⌊2 * N₁⌋₊ ⌊N₂⌋₊ := Finset.mem_Ioc.mpr ⟨by omega, h3⟩
          simp only [hmemI, hmem3, ↓reduceIte]
          rw [hico.2.1 hau hvb huv]
          have hpull : ∫ T in (Real.pi * ((n + r : ℕ) : ℝ) / c₀)..(2 * Real.pi * (n : ℝ) / c₀),
              ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
                Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T n (n + r)).re / T =
              ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
                Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) *
              (∫ T in (Real.pi * ((n + r : ℕ) : ℝ) / c₀)..(2 * Real.pi * (n : ℝ) / c₀),
                pairKernel T n (n + r) / (T : ℂ)).re := by
            have h1 : (fun T : ℝ => ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
                Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T n (n + r)).re / T) =
                fun T : ℝ => ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
                  Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T n (n + r) / (T : ℂ)).re := by
              funext T; rw [Complex.div_ofReal_re]; ring
            rw [h1, intervalIntegral.integral_const_mul]; congr 1
            have hci : IntervalIntegrable (fun T : ℝ => pairKernel T n (n + r) / (T : ℂ)) volume
                (Real.pi * ((n + r : ℕ) : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀) :=
              ((continuous_pairKernel n (n + r)).continuousOn.div
                Complex.continuous_ofReal.continuousOn (fun T (hT : T ∈ Set.Icc (Real.pi * ((n + r : ℕ) : ℝ) / c₀)
                  (2 * Real.pi * (n : ℝ) / c₀)) =>
                    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by positivity) hT.1)))).intervalIntegrable_of_Icc huv
            have hre := Complex.reCLM.intervalIntegral_comp_comm hci
            simpa [Complex.reCLM_apply] using hre
          rw [hpull]
          set I_k : ℝ := (∫ T in (Real.pi * ((n + r : ℕ) : ℝ) / c₀)..(2 * Real.pi * (n : ℝ) / c₀),
            pairKernel T n (n + r) / (T : ℂ)).re
          have hIk_diff : |I_k - (offDiagWeight c₀ r).re| ≤ 20 * (r : ℝ) ^ 2 / (n : ℝ) := by
            have hre : I_k - (offDiagWeight c₀ r).re =
                ((∫ T in (Real.pi * ((n + r : ℕ) : ℝ) / c₀)..(2 * Real.pi * (n : ℝ) / c₀),
                  pairKernel T n (n + r) / (T : ℂ)) - offDiagWeight c₀ r).re := by simp [I_k]
            rw [hre]; exact (Complex.abs_re_le_norm _).trans (interior_pairKernel_approx hc₀ hr1 hrn)
          have hinv_diff : |1 / Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ)) - 1 / (n : ℝ)| ≤ (r : ℝ) / (n : ℝ) ^ 2 := by
            have hle : 1 / Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ)) ≤ 1 / (n : ℝ) :=
              one_div_le_one_div_of_le hn0 hsqrt_ge
            rw [abs_of_nonpos (by linarith), neg_sub]
            have hsq_le : Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ)) ≤ ((n + r : ℕ) : ℝ) :=
              calc Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))
                  ≤ Real.sqrt (((n + r : ℕ) : ℝ) * ((n + r : ℕ) : ℝ)) :=
                    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
                      (show (n : ℝ) ≤ ((n + r : ℕ) : ℝ) by exact_mod_cast (by omega : n ≤ n + r)) (by positivity))
                _ = ((n + r : ℕ) : ℝ) := Real.sqrt_mul_self (by positivity)
            have hge := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsq_le
            calc 1 / (n : ℝ) - 1 / Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))
                ≤ 1 / (n : ℝ) - 1 / ((n + r : ℕ) : ℝ) := by linarith
              _ = (r : ℝ) / ((n : ℝ) * ((n + r : ℕ) : ℝ)) := by push_cast; field_simp [hn0.ne']; ring
              _ ≤ (r : ℝ) / (n : ℝ) ^ 2 := by
                  rw [sq]; exact div_le_div_of_nonneg_left (by positivity) (mul_pos hn0 hn0)
                    (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n ≤ n + r)) hn0.le)
          rw [show ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
                Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * I_k -
              (offDiagWeight c₀ r).re * (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)) / (n : ℝ)) =
              ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)) *
                ((1 / Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (I_k - (offDiagWeight c₀ r).re) +
                 (1 / Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ)) - 1 / (n : ℝ)) * (offDiagWeight c₀ r).re) by ring, abs_mul]
          have hterm1 : |(1 / Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (I_k - (offDiagWeight c₀ r).re)| ≤
              20 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            calc (1 / Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * |I_k - (offDiagWeight c₀ r).re|
                ≤ (1 / (n : ℝ)) * (20 * (r : ℝ) ^ 2 / (n : ℝ)) :=
                  mul_le_mul (one_div_le_one_div_of_le hn0 hsqrt_ge) hIk_diff (abs_nonneg _) (by positivity)
              _ = 20 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
          have hterm2 : |(1 / Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ)) - 1 / (n : ℝ)) * (offDiagWeight c₀ r).re| ≤
              (r : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
            rw [abs_mul]
            have hr_le_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
              rw [sq]; exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hr1)
            calc _ ≤ ((r : ℝ) / (n : ℝ) ^ 2) * 1 := mul_le_mul hinv_diff hw_le (abs_nonneg _) (by positivity)
              _ ≤ (r : ℝ) ^ 2 / (n : ℝ) ^ 2 := by rw [mul_one]; exact div_le_div_of_nonneg_right hr_le_sq (sq_nonneg _)
          have hsum_t : |(1 / Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (I_k - (offDiagWeight c₀ r).re) +
              (1 / Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ)) - 1 / (n : ℝ)) * (offDiagWeight c₀ r).re| ≤
              22 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
            have hnn : 0 ≤ (r : ℝ) ^ 2 / (n : ℝ) ^ 2 := by positivity
            have hadd := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
            linarith [show 20 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 + (r : ℝ) ^ 2 / (n : ℝ) ^ 2 = 21 * ((r : ℝ) ^ 2 / (n : ℝ) ^ 2) by ring,
              show 22 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 = 22 * ((r : ℝ) ^ 2 / (n : ℝ) ^ 2) by ring]
          have h0_1 : 0 ≤ (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊ then 2 / (n : ℝ) else 0) := by split_ifs <;> positivity
          have h0_2 : 0 ≤ (if n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊ then 2 / (n : ℝ) else 0) := by split_ifs <;> positivity
          linarith [(mul_le_of_le_one_left (abs_nonneg _) hmu_le).trans hsum_t]
        · have hnotI : n ∉ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊ := by rw [Finset.mem_Ioc]; omega
          have hmem2 : n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊ := Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp hn).2⟩
          simp only [hnotI, hmem2, ↓reduceIte, sub_zero]
          have h0_1 : 0 ≤ (if n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊ then 2 / (n : ℝ) else 0) := by split_ifs <;> positivity
          have h0_3 : 0 ≤ (if n ∈ Finset.Ioc ⌊2 * N₁⌋₊ ⌊N₂⌋₊ then 22 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          linarith [div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 2 by norm_num) hn0.le]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  have hs1 : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊2 * N₁⌋₊), (2 : ℝ) / (n : ℝ) ≤ 4 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2)
      fun _ _ _ => by positivity).trans ?_
    simp_rw [show ∀ n : ℕ, (2 : ℝ) / (n : ℝ) = 2 * ((1 : ℝ) / (n : ℝ)) by intro n; ring, ← Finset.mul_sum]
    have h := sum_Ioc_inv_le_log_any hN₁_pos (by linarith : N₁ ≤ 2 * N₁)
    rw [show 2 * N₁ / N₁ = 2 by field_simp [hN₁_pos.ne']] at h; linarith [Real.log_two_lt_d9]
  have hs2 : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n ∈ Finset.Ioc ⌊N₂⌋₊ ⌊2 * N₂⌋₊), (2 : ℝ) / (n : ℝ) ≤ 4 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2)
      fun _ _ _ => by positivity).trans ?_
    simp_rw [show ∀ n : ℕ, (2 : ℝ) / (n : ℝ) = 2 * ((1 : ℝ) / (n : ℝ)) by intro n; ring, ← Finset.mul_sum]
    have h := sum_Ioc_inv_le_log_any hN₂_pos (by linarith : N₂ ≤ 2 * N₂)
    rw [show 2 * N₂ / N₂ = 2 by field_simp [hN₂_pos.ne']] at h; linarith [Real.log_two_lt_d9]
  have hs3 : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n ∈ Finset.Ioc ⌊2 * N₁⌋₊ ⌊N₂⌋₊),
      22 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 40 * (r : ℝ) ^ 2 / N₁ * Real.log ω := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2)
      fun _ _ _ => by positivity).trans ?_
    simp_rw [show ∀ n : ℕ, 22 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 = (22 * (r : ℝ) ^ 2) * ((1 : ℝ) / (n : ℝ) ^ 2) by intro n; ring,
      ← Finset.mul_sum]
    have hfl1 : 1 ≤ ⌊2 * N₁⌋₊ := Nat.le_floor (by
      dsimp only [N₁]
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_trans hr1 hrR)
      norm_num
      linarith)
    have hsq := sum_Ioc_inv_sq_le (R := ⌊2 * N₁⌋₊) (M := ⌊N₂⌋₊) hfl1
    have hinv_le : (1 : ℝ) / (⌊2 * N₁⌋₊ : ℝ) ≤ 1 / N₁ :=
      one_div_le_one_div_of_le hN₁_pos (by linarith [Nat.lt_floor_add_one (2 * N₁)])
    calc (22 * (r : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc ⌊2 * N₁⌋₊ ⌊N₂⌋₊, (1 : ℝ) / (n : ℝ) ^ 2
        ≤ (22 * (r : ℝ) ^ 2) * (1 / N₁) := mul_le_mul_of_nonneg_left (hsq.trans hinv_le) (by positivity)
      _ = 22 * (r : ℝ) ^ 2 / N₁ := by ring
      _ ≤ 40 * (r : ℝ) ^ 2 / N₁ * Real.log ω := by
          have h1 : 22 * (r : ℝ) ^ 2 / N₁ ≤ 40 * (r : ℝ) ^ 2 / N₁ := by
            have hnn : 0 ≤ (r : ℝ) ^ 2 / N₁ := by positivity
            linarith [show 22 * (r : ℝ) ^ 2 / N₁ = 22 * ((r : ℝ) ^ 2 / N₁) by ring,
              show 40 * (r : ℝ) ^ 2 / N₁ = 40 * ((r : ℝ) ^ 2 / N₁) by ring]
          exact h1.trans (le_mul_of_one_le_right (by positivity) hlogω_ge1)
  linarith

/-- **Headline Exact `11C` Shell Haar `dT₀ / T₀` Factorization (`haar_shell_factorization`):** -/
theorem haar_shell_factorization {c₀ X ω : ℝ} {R : ℕ}
    (hc₀ : 1 ≤ c₀) (hR : 1 ≤ R) (hω : 4 ≤ ω) (hX : 0 < X)
    (hN₁_ge : 4 * ((R : ℝ) + 2) ≤ c₀ * X / (2 * Real.pi * ω)) :
    let N₁ := c₀ * X / (2 * Real.pi * ω)
    let N₂ := c₀ * X / (2 * Real.pi)
    |haarAvgShellEnergy c₀ X ω -
      (Real.log 2 / Real.log ω) * logDiagSum N₁ N₂ -
      2 * (∑ r ∈ Finset.Icc 1 R,
        offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re| ≤
      32 * c₀ ^ 2 / (R : ℝ) + (4 + 16 * (R : ℝ)) / Real.log ω + 80 * ((R : ℝ) + 1) ^ 3 / N₁ := by
  intro N₁ N₂
  have hc0 : 0 < c₀ := by linarith
  have hω0 : 0 < ω := by linarith
  have hlogω : 0 < Real.log ω := Real.log_pos (by linarith)
  have hXω_pos : 0 < X / ω := div_pos hX hω0
  have hXω_le : X / ω ≤ X := div_le_self hX.le (by linarith)
  have hN₁_pos : 0 < N₁ := by dsimp only [N₁]; positivity
  set M : ℕ := ⌊2 * N₂⌋₊
  have hdiag_int : IntervalIntegrable (haarDiagFn c₀ M) volume (X / ω) X :=
    intervalIntegrable_finset_sum fun n _ => (integral_indicator_Ico_eq hXω_le
      (continuousOn_const.div continuousOn_id (fun T (hT : T ∈ Set.Icc (X / ω) X) =>
        ne_of_gt (lt_of_lt_of_le hXω_pos hT.1)))).1
  have hoff_int : ∀ r : ℕ, IntervalIntegrable (haarOffFn c₀ M r) volume (X / ω) X := fun r =>
    intervalIntegrable_finset_sum fun n _ => (integral_indicator_Ico_eq hXω_le
      ((continuousOn_const.mul (Complex.continuous_re.comp (continuous_pairKernel n (n + r))).continuousOn).div
        continuousOn_id (fun T (hT : T ∈ Set.Icc (X / ω) X) => ne_of_gt (lt_of_lt_of_le hXω_pos hT.1)))).1
  have htail_int : IntervalIntegrable (haarTailFn c₀ M R) volume (X / ω) X :=
    (intervalIntegrable_finset_sum fun r _ => hoff_int r).const_mul 2
  have hhaar_split : haarAvgShellEnergy c₀ X ω =
      (1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarDiagFn c₀ M T₀) +
      2 * (∑ r ∈ Finset.Icc 1 R, (1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarOffFn c₀ M r T₀)) +
      (1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarTailFn c₀ M R T₀) := by
    unfold haarAvgShellEnergy
    have hcongr : ∫ T₀ in (X / ω)..X, shellEnergySmooth c₀ T₀ / T₀ =
        ∫ T₀ in (X / ω)..X, (haarDiagFn c₀ M T₀ + 2 * (∑ r ∈ Finset.Icc 1 R, haarOffFn c₀ M r T₀) + haarTailFn c₀ M R T₀) :=
      intervalIntegral.integral_congr fun T₀ hT₀ =>
        haar_pointwise_decomp hc₀ hR hω hX hN₁_ge T₀ (by rwa [Set.uIcc_of_le hXω_le] at hT₀)
    rw [hcongr]
    have hsum_int : IntervalIntegrable (fun T₀ => 2 * ∑ r ∈ Finset.Icc 1 R, haarOffFn c₀ M r T₀) volume (X / ω) X :=
      (intervalIntegrable_finset_sum fun r _ => hoff_int r).const_mul 2
    rw [intervalIntegral.integral_add (hdiag_int.add hsum_int) htail_int,
      intervalIntegral.integral_add hdiag_int hsum_int,
      intervalIntegral.integral_const_mul,
      intervalIntegral_finset_sum (fun r _ => hoff_int r), mul_add, mul_add]
    have hmid : (1 / Real.log ω) * (2 * ∑ r ∈ Finset.Icc 1 R, ∫ T₀ in (X / ω)..X, haarOffFn c₀ M r T₀) =
        2 * ∑ r ∈ Finset.Icc 1 R, (1 / Real.log ω) * ∫ T₀ in (X / ω)..X, haarOffFn c₀ M r T₀ := by
      rw [← mul_assoc, mul_comm (1 / Real.log ω) 2, mul_assoc, Finset.mul_sum]
    rw [hmid]
  have hdiag_b := haar_diag_bound hc₀ hω hX
  have htail_b := haar_tail_bound hc₀ hR hω hX hN₁_ge
  have hsum_off : |2 * (∑ r ∈ Finset.Icc 1 R, (1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarOffFn c₀ M r T₀)) -
      2 * (∑ r ∈ Finset.Icc 1 R, offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re| ≤
      16 * (R : ℝ) / Real.log ω + 80 * ((R : ℝ) + 1) ^ 3 / N₁ := by
    rw [Complex.re_sum, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← Finset.sum_sub_distrib]
    have htri : |∑ r ∈ Finset.Icc 1 R, ((1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarOffFn c₀ M r T₀) -
        (offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re)| ≤
        ∑ r ∈ Finset.Icc 1 R, (8 / Real.log ω + 40 * (r : ℝ) ^ 2 / N₁) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
        haar_offdiag_bound hc₀ hω hX (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 hN₁_ge)
    have hsum_le : ∑ r ∈ Finset.Icc 1 R, (8 / Real.log ω + 40 * (r : ℝ) ^ 2 / N₁) ≤
        8 * (R : ℝ) / Real.log ω + 40 * ((R : ℝ) + 1) ^ 3 / N₁ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, show R + 1 - 1 = R by omega, nsmul_eq_mul]
      have hsq_le : ∑ r ∈ Finset.Icc 1 R, 40 * (r : ℝ) ^ 2 / N₁ ≤ 40 * ((R : ℝ) + 1) ^ 3 / N₁ := by
        calc ∑ r ∈ Finset.Icc 1 R, 40 * (r : ℝ) ^ 2 / N₁
            ≤ ∑ _r ∈ Finset.Icc 1 R, 40 * (R : ℝ) ^ 2 / N₁ :=
              Finset.sum_le_sum fun r hr => div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg r)
                  (by exact_mod_cast (Finset.mem_Icc.mp hr).2) 2) (by norm_num)) hN₁_pos.le
          _ = 40 * (R : ℝ) ^ 3 / N₁ := by
              rw [Finset.sum_const, Nat.card_Icc, show R + 1 - 1 = R by omega, nsmul_eq_mul]; ring
          _ ≤ 40 * ((R : ℝ) + 1) ^ 3 / N₁ := by
              apply div_le_div_of_nonneg_right _ hN₁_pos.le
              linarith [pow_le_pow_left₀ (Nat.cast_nonneg R) (show (R : ℝ) ≤ (R : ℝ) + 1 by linarith) 3]
      linarith [show (R : ℝ) * (8 / Real.log ω) = 8 * (R : ℝ) / Real.log ω by ring]
    have h2eq : 2 * (8 * (R : ℝ) / Real.log ω + 40 * ((R : ℝ) + 1) ^ 3 / N₁) =
        16 * (R : ℝ) / Real.log ω + 80 * ((R : ℝ) + 1) ^ 3 / N₁ := by ring
    linarith
  rw [show haarAvgShellEnergy c₀ X ω - (Real.log 2 / Real.log ω) * logDiagSum N₁ N₂ -
      2 * (∑ r ∈ Finset.Icc 1 R, offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re =
      ((1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarDiagFn c₀ M T₀) - (Real.log 2 / Real.log ω) * logDiagSum N₁ N₂) +
      (2 * (∑ r ∈ Finset.Icc 1 R, (1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarOffFn c₀ M r T₀)) -
        2 * (∑ r ∈ Finset.Icc 1 R, offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re) +
      (1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarTailFn c₀ M R T₀) by rw [hhaar_split]; ring]
  have htri1 := abs_add_le
    (((1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarDiagFn c₀ M T₀) - (Real.log 2 / Real.log ω) * logDiagSum N₁ N₂) +
     (2 * (∑ r ∈ Finset.Icc 1 R, (1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarOffFn c₀ M r T₀)) -
      2 * (∑ r ∈ Finset.Icc 1 R, offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re))
    ((1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarTailFn c₀ M R T₀))
  have htri2 := abs_add_le
    ((1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarDiagFn c₀ M T₀) - (Real.log 2 / Real.log ω) * logDiagSum N₁ N₂)
    (2 * (∑ r ∈ Finset.Icc 1 R, (1 / Real.log ω) * (∫ T₀ in (X / ω)..X, haarOffFn c₀ M r T₀)) -
      2 * (∑ r ∈ Finset.Icc 1 R, offDiagWeight c₀ r * ((logChowlaSum N₁ N₂ r / Real.log ω : ℝ) : ℂ)).re)
  linarith [show (4 + 16 * (R : ℝ)) / Real.log ω = 4 / Real.log ω + 16 * (R : ℝ) / Real.log ω by ring]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `haar_shell_factorization` instantiates cleanly at `c₀ = 1, R = 1, ω = 4, X = 400`. -/
example :
    let N₁ := (1 : ℝ) * 400 / (2 * Real.pi * 4)
    let N₂ := (1 : ℝ) * 400 / (2 * Real.pi)
    |haarAvgShellEnergy 1 400 4 -
      (Real.log 2 / Real.log 4) * logDiagSum N₁ N₂ -
      2 * (∑ r ∈ Finset.Icc 1 1,
        offDiagWeight 1 r * ((logChowlaSum N₁ N₂ r / Real.log 4 : ℝ) : ℂ)).re| ≤
      32 * (1 : ℝ) ^ 2 / (1 : ℕ) + (4 + 16 * (1 : ℕ)) / Real.log 4 + 80 * ((1 : ℕ) + 1 : ℝ) ^ 3 / N₁ := by
  apply haar_shell_factorization (by norm_num) le_rfl (by norm_num) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  push_cast
  nlinarith [Real.pi_lt_four]

end HardGapBarrier1.ShellLowerBound
