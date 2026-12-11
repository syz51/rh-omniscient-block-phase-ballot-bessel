/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_EntropyDecrementPart2a

set_option autoImplicit false

/-!
# Track 3D — Entropy Decrement Part 2b: Tao15 Prop. 2.6 Prime Averaging (`T3D_EntropyDecrementPart2b`)

Proves `tao15_prop26_prime_avg_mu`: relates the logarithmic average of `primeDivCorrSum δ H r`
to `logChowlaSum (X / ω) X r / logNorm X ω` using shift-invariance (`logExpect_shift_diff`),
dilation-invariance (`logExpect_dilate_diff`), and multiplicativity `μ(p n) μ(p (n + r)) = μ(n) μ(n + r)`
for primes `p ∤ n(n + r)`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real ArithmeticFunction

/-- Prime-divisibility correlation sum at scale `(δ, H)` for shift `r`:
`S_div(n) = ∑_{p ∈ primeDyadic δ H} ∑_{j ∈ Icc 1 (H - p * r)} 1_{p ∣ (n + j)} μ(n + j) μ(n + j + p * r)`. -/
noncomputable def primeDivCorrSum (δ : ℝ) (H r n : ℕ) : ℝ :=
  ∑ p ∈ primeDyadic δ H,
    ∑ j ∈ Finset.Icc 1 (H - p * r),
      if p ∣ (n + j) then ((moebius (n + j) * moebius (n + j + p * r) : ℤ) : ℝ) else 0

lemma abs_moebius_cast_le_one (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
  by_cases hs : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp

/-- **Tao15 Proposition 2.6 for `μ` (`tao15_prop26_prime_avg_mu`):**
Relates the logarithmic average of `primeDivCorrSum δ H r` to `logChowlaSum (X / ω) X r / logNorm X ω`. -/
theorem tao15_prop26_prime_avg_mu {X ω δ : ℝ} {H r : ℕ}
    (hω : 4 ≤ ω) (hX : 16 * ω ≤ X) (hr : 1 ≤ r) (hδ_pos : 0 < δ)
    (hδ_r : 2 * δ * (r : ℝ) ≤ 1 / 2) (hδH : 2 ≤ δ * (H : ℝ)) :
    let P_H := primeDyadic δ H
    let c_P := ∑ p ∈ P_H, (1 : ℝ) / (p : ℝ)
    let c_ch := logChowlaSum (X / ω) X r / logNorm X ω
    ((H : ℝ) / 2) * c_P * |c_ch| -
      (H : ℝ) * c_P * (4 * (Real.log (H : ℝ) + 2) / Real.log ω + 4 / (δ * (H : ℝ)) +
        (64 * ((H : ℝ) + (r : ℝ)) + 16 * (H : ℝ) ^ 2) / (X / ω)) ≤
      |∑ n ∈ logRange X ω, logPMF X ω n * primeDivCorrSum δ H r n| := by
  intro P_H c_P c_ch
  have hω_pos : 0 < ω := by linarith
  have hX_pos : 0 < X := by nlinarith
  have hXω_pos : 0 < X / ω := div_pos hX_pos hω_pos
  have h1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h2δ_le1 : 2 * δ ≤ 1 := by nlinarith
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by nlinarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg hH_ge1
  have hlogω_pos : 0 < Real.log ω := Real.log_pos (by linarith)
  have hpmf := logPMF_isFinPMF hω hX
  have hc_ch_eq : c_ch = ∑ n ∈ logRange X ω, logPMF X ω n * ((moebius n * moebius (n + r) : ℤ) : ℝ) := by
    dsimp only [c_ch]; unfold logChowlaSum logRange logPMF
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; ring
  have hμ_bd : ∀ a b : ℕ, |((moebius a * moebius b : ℤ) : ℝ)| ≤ 1 := fun a b => by
    have h1 := abs_moebius_cast_le_one a
    have h2 := abs_moebius_cast_le_one b
    push_cast; rw [abs_mul]; nlinarith [abs_nonneg (moebius a : ℝ), abs_nonneg (moebius b : ℝ)]
  have hp_single : ∀ p ∈ P_H,
      |(∑ n ∈ logRange X ω, logPMF X ω n *
          (if p ∣ n then ((moebius n * moebius (n + p * r) : ℤ) : ℝ) else 0)) -
        ((1 : ℝ) / (p : ℝ)) * c_ch| ≤
        (1 / (p : ℝ)) * (4 * (Real.log (H : ℝ) + 2) / Real.log ω + 4 / (δ * (H : ℝ)) +
          64 * ((H : ℝ) + (r : ℝ)) / (X / ω)) := fun p hp => by
    have hf := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := hf.2
    have hp_pos : 0 < p := hp_prime.pos
    have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hp_lo : δ * (H : ℝ) ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hf.1).1)
    have hp_hi : (p : ℝ) ≤ (H : ℝ) := by
      have h1 : (p : ℝ) ≤ 2 * δ * (H : ℝ) := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hf.1).2
      nlinarith
    let g : ℕ → ℝ := fun m => ((moebius m * moebius (m + p * r) : ℤ) : ℝ)
    have hg_bd : ∀ m, |g m| ≤ 1 := fun m => hμ_bd m (m + p * r)
    have hdil := logExpect_dilate_diff g hω hX hp_pos zero_le_one hg_bd
    have hfilt_eq : ∑ n ∈ logRange X ω, logPMF X ω n * (if p ∣ n then g n else 0) =
        ∑ m ∈ (logRange X ω).filter (fun m => p ∣ m), logPMF X ω m * g m := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    have hcop_diff : |(∑ n ∈ logRange X ω, logPMF X ω n * g (p * n)) - c_ch| ≤
        4 / (p : ℝ) + 64 * ((p : ℝ) + (r : ℝ)) / (X / ω) := by
      rw [hc_ch_eq, ← Finset.sum_sub_distrib]
      have hpt : ∀ n ∈ logRange X ω,
          |logPMF X ω n * g (p * n) - logPMF X ω n * ((moebius n * moebius (n + r) : ℤ) : ℝ)| ≤
            2 * logPMF X ω n * ((if n % p = 0 then (1 : ℝ) else 0) + (if (n + r) % p = 0 then (1 : ℝ) else 0)) := fun n hn => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hpmf.1 n hn)]
        by_cases h1 : p ∣ n
        · have hm : n % p = 0 := Nat.mod_eq_zero_of_dvd h1
          have hbd : |g (p * n) - ((moebius n * moebius (n + r) : ℤ) : ℝ)| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [hg_bd (p * n), hμ_bd n (n + r)])
          simp only [hm, ↓reduceIte]
          have hnn : (0 : ℝ) ≤ if (n + r) % p = 0 then 1 else 0 := by split_ifs <;> norm_num
          nlinarith [hpmf.1 n hn]
        · by_cases h2 : p ∣ (n + r)
          · have hm : (n + r) % p = 0 := Nat.mod_eq_zero_of_dvd h2
            have hbd : |g (p * n) - ((moebius n * moebius (n + r) : ℤ) : ℝ)| ≤ 2 :=
              (abs_sub _ _).trans (by linarith [hg_bd (p * n), hμ_bd n (n + r)])
            simp only [hm, ↓reduceIte]
            have hnn : (0 : ℝ) ≤ if n % p = 0 then 1 else 0 := by split_ifs <;> norm_num
            nlinarith [hpmf.1 n hn]
          · have hc1 : Nat.Coprime p n := hp_prime.coprime_iff_not_dvd.mpr h1
            have hc2 : Nat.Coprime p (n + r) := hp_prime.coprime_iff_not_dvd.mpr h2
            have hgeq : g (p * n) = ((moebius n * moebius (n + r) : ℤ) : ℝ) := by
              dsimp only [g]
              rw [show p * n + p * r = p * (n + r) by ring,
                  ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc1,
                  ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc2,
                  ArithmeticFunction.moebius_apply_prime hp_prime]
              push_cast; ring
            rw [hgeq, sub_self, abs_zero, mul_zero]
            have hnn1 : (0 : ℝ) ≤ if n % p = 0 then 1 else 0 := by split_ifs <;> norm_num
            have hnn2 : (0 : ℝ) ≤ if (n + r) % p = 0 then 1 else 0 := by split_ifs <;> norm_num
            nlinarith [hpmf.1 n hn]
      have hmod0 := logExpect_mod_eq hω hX hp_pos hp_pos
      have hsh := logExpect_shift_diff hω hX (h := r) zero_le_one
        (f := fun n => if n % p = 0 then (1 : ℝ) else 0) (fun n => by split_ifs <;> norm_num)
      have hmod0' : ∑ n ∈ logRange X ω, logPMF X ω n * (if n % p = 0 then (1 : ℝ) else 0) ≤
          1 / (p : ℝ) + 16 * (p : ℝ) / (X / ω) := by
        have heq : ∑ n ∈ logRange X ω, logPMF X ω n * (if n % p = 0 then (1 : ℝ) else 0) =
            ∑ n ∈ (logRange X ω).filter (fun n => n % p = 0), logPMF X ω n := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
        rw [heq]; linarith [(abs_le.mp hmod0).2]
      have hmodr' : ∑ n ∈ logRange X ω, logPMF X ω n * (if (n + r) % p = 0 then (1 : ℝ) else 0) ≤
          1 / (p : ℝ) + 16 * (p : ℝ) / (X / ω) + 16 * (r : ℝ) / (X / ω) := by
        linarith [(abs_le.mp hsh).2, hmod0']
      calc |∑ n ∈ logRange X ω, (logPMF X ω n * g (p * n) - logPMF X ω n * ((moebius n * moebius (n + r) : ℤ) : ℝ))|
          ≤ ∑ n ∈ logRange X ω, |logPMF X ω n * g (p * n) - logPMF X ω n * ((moebius n * moebius (n + r) : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ logRange X ω, 2 * logPMF X ω n *
              ((if n % p = 0 then (1 : ℝ) else 0) + (if (n + r) % p = 0 then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum hpt
        _ = 2 * (∑ n ∈ logRange X ω, logPMF X ω n * (if n % p = 0 then (1 : ℝ) else 0)) +
            2 * (∑ n ∈ logRange X ω, logPMF X ω n * (if (n + r) % p = 0 then (1 : ℝ) else 0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2 * (1 / (p : ℝ) + 16 * (p : ℝ) / (X / ω)) +
            2 * (1 / (p : ℝ) + 16 * (p : ℝ) / (X / ω) + 16 * (r : ℝ) / (X / ω)) := by linarith
        _ = 4 / (p : ℝ) + (64 * (p : ℝ) + 32 * (r : ℝ)) / (X / ω) := by ring
        _ ≤ 4 / (p : ℝ) + 64 * ((p : ℝ) + (r : ℝ)) / (X / ω) := by
            have hle : (64 * (p : ℝ) + 32 * (r : ℝ)) / (X / ω) ≤ 64 * ((p : ℝ) + (r : ℝ)) / (X / ω) :=
              div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r]) hXω_pos.le
            linarith
    rw [hfilt_eq]
    have hmul_p : |(p : ℝ) * (∑ m ∈ (logRange X ω).filter (fun m => p ∣ m), logPMF X ω m * g m) - c_ch| ≤
        4 * (Real.log (H : ℝ) + 2) / Real.log ω + 4 / (δ * (H : ℝ)) + 64 * ((H : ℝ) + (r : ℝ)) / (X / ω) := by
      have htri := abs_sub_le ((p : ℝ) * ∑ m ∈ (logRange X ω).filter (fun m => p ∣ m), logPMF X ω m * g m)
        (∑ n ∈ logRange X ω, logPMF X ω n * g (p * n)) c_ch
      rw [abs_sub_comm] at hdil
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log (H : ℝ) := Real.log_le_log hp_posR hp_hi
      have h1 : 4 * (Real.log (p : ℝ) + 2) / Real.log ω ≤ 4 * (Real.log (H : ℝ) + 2) / Real.log ω :=
        div_le_div_of_nonneg_right (by linarith) hlogω_pos.le
      have h2 : 4 / (p : ℝ) ≤ 4 / (δ * (H : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hp_lo
      have h3 : 64 * ((p : ℝ) + (r : ℝ)) / (X / ω) ≤ 64 * ((H : ℝ) + (r : ℝ)) / (X / ω) :=
        div_le_div_of_nonneg_right (by linarith) hXω_pos.le
      linarith
    have hdiv_eq : (∑ m ∈ (logRange X ω).filter (fun m => p ∣ m), logPMF X ω m * g m) - (1 / (p : ℝ)) * c_ch =
        ((p : ℝ) * (∑ m ∈ (logRange X ω).filter (fun m => p ∣ m), logPMF X ω m * g m) - c_ch) / (p : ℝ) := by
      field_simp [hp_posR.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hp_posR, div_eq_mul_inv, mul_comm, ← one_div]
    exact mul_le_mul_of_nonneg_left hmul_p (by positivity)
  have hmain_eq : ∑ n ∈ logRange X ω, logPMF X ω n * primeDivCorrSum δ H r n =
      ∑ p ∈ P_H, ∑ j ∈ Finset.Icc 1 (H - p * r),
        ∑ n ∈ logRange X ω, logPMF X ω n *
          (if p ∣ (n + j) then ((moebius (n + j) * moebius (n + j + p * r) : ℤ) : ℝ) else 0) := by
    unfold primeDivCorrSum; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  set W : ℝ := ∑ p ∈ P_H, ((H - p * r : ℕ) : ℝ) / (p : ℝ)
  have hW_ge : ((H : ℝ) / 2) * c_P ≤ W := by
    dsimp only [W, c_P]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hf := Finset.mem_filter.mp hp
    have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hf.2.pos
    have hpr_le : (p : ℝ) * (r : ℝ) ≤ (H : ℝ) / 2 := by
      have hp_le : (p : ℝ) ≤ 2 * δ * (H : ℝ) := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hf.1).2
      calc (p : ℝ) * (r : ℝ) ≤ (2 * δ * (H : ℝ)) * (r : ℝ) := mul_le_mul_of_nonneg_right hp_le (Nat.cast_nonneg r)
        _ = (2 * δ * (r : ℝ)) * (H : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (H : ℝ) := mul_le_mul_of_nonneg_right hδ_r hH_pos.le
        _ = (H : ℝ) / 2 := by ring
    have hpr_nat : p * r ≤ H := by
      have : ((p * r : ℕ) : ℝ) ≤ (H : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hsub : (H : ℝ) / 2 ≤ ((H - p * r : ℕ) : ℝ) := by rw [Nat.cast_sub hpr_nat]; push_cast; linarith
    calc (H : ℝ) / 2 * (1 / (p : ℝ)) = ((H : ℝ) / 2) / (p : ℝ) := by ring
      _ ≤ ((H - p * r : ℕ) : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hsub hp_posR.le
  set E_err : ℝ := 4 * (Real.log (H : ℝ) + 2) / Real.log ω + 4 / (δ * (H : ℝ)) +
    (64 * ((H : ℝ) + (r : ℝ)) + 16 * (H : ℝ) ^ 2) / (X / ω)
  have hE_nn : 0 ≤ E_err := by
    dsimp only [E_err]
    exact add_nonneg (add_nonneg (div_nonneg (by linarith) hlogω_pos.le) (by positivity)) (by positivity)
  have herr_tot : |(∑ n ∈ logRange X ω, logPMF X ω n * primeDivCorrSum δ H r n) - W * c_ch| ≤
      (H : ℝ) * c_P * E_err := by
    rw [hmain_eq]
    have hW_exp : W * c_ch = ∑ p ∈ P_H, ∑ _j ∈ Finset.Icc 1 (H - p * r), ((1 : ℝ) / (p : ℝ)) * c_ch := by
      dsimp only [W]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_const, Nat.card_Icc, show H - p * r + 1 - 1 = H - p * r by omega, nsmul_eq_mul]; ring
    rw [hW_exp, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ p ∈ P_H, |(∑ j ∈ Finset.Icc 1 (H - p * r),
              ∑ n ∈ logRange X ω, logPMF X ω n *
                (if p ∣ (n + j) then ((moebius (n + j) * moebius (n + j + p * r) : ℤ) : ℝ) else 0)) -
              (∑ _j ∈ Finset.Icc 1 (H - p * r), ((1 : ℝ) / (p : ℝ)) * c_ch)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P_H, (H : ℝ) * ((1 / (p : ℝ)) * E_err) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [← Finset.sum_sub_distrib]
          have hcard : ((Finset.Icc 1 (H - p * r)).card : ℝ) ≤ (H : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : H - p * r + 1 - 1 ≤ H)
          have hinner : ∀ j ∈ Finset.Icc 1 (H - p * r),
              |(∑ n ∈ logRange X ω, logPMF X ω n *
                  (if p ∣ (n + j) then ((moebius (n + j) * moebius (n + j + p * r) : ℤ) : ℝ) else 0)) -
                ((1 : ℝ) / (p : ℝ)) * c_ch| ≤ (1 / (p : ℝ)) * E_err := fun j hj => by
            have hsh := logExpect_shift_diff hω hX (h := j) zero_le_one
              (f := fun m => if p ∣ m then ((moebius m * moebius (m + p * r) : ℤ) : ℝ) else 0)
              (fun m => by
                by_cases hd : p ∣ m
                · simp only [hd, ↓reduceIte]; exact hμ_bd m (m + p * r)
                · simp [hd])
            have hps := hp_single p hp
            have hj_le : (j : ℝ) ≤ (H : ℝ) := by
              have := (Finset.mem_Icc.mp hj).2; exact_mod_cast (le_trans this (Nat.sub_le H (p * r)))
            have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
            have hp_leH : (p : ℝ) ≤ (H : ℝ) := by
              have h1 : (p : ℝ) ≤ 2 * δ * (H : ℝ) := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
              nlinarith
            have h16j : 16 * (j : ℝ) / (X / ω) ≤ (1 / (p : ℝ)) * (16 * (H : ℝ) ^ 2 / (X / ω)) := by
              have h1 : (p : ℝ) * (j : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
              rw [show (1 / (p : ℝ)) * (16 * (H : ℝ) ^ 2 / (X / ω)) = (16 * (H : ℝ) ^ 2) / ((p : ℝ) * (X / ω)) by ring]
              rw [div_le_div_iff₀ hXω_pos (mul_pos hp_posR hXω_pos)]
              nlinarith only [h1, hXω_pos, hp_posR]
            have htri := abs_sub_le
              (∑ n ∈ logRange X ω, logPMF X ω n * (if p ∣ (n + j) then ((moebius (n + j) * moebius (n + j + p * r) : ℤ) : ℝ) else 0))
              (∑ n ∈ logRange X ω, logPMF X ω n * (if p ∣ n then ((moebius n * moebius (n + p * r) : ℤ) : ℝ) else 0))
              (((1 : ℝ) / (p : ℝ)) * c_ch)
            have hadd_eq : (1 / (p : ℝ)) * (4 * (Real.log (H : ℝ) + 2) / Real.log ω + 4 / (δ * (H : ℝ)) +
                64 * ((H : ℝ) + (r : ℝ)) / (X / ω)) + (1 / (p : ℝ)) * (16 * (H : ℝ) ^ 2 / (X / ω)) =
                (1 / (p : ℝ)) * E_err := by dsimp only [E_err]; ring
            have hsh' : |∑ n ∈ logRange X ω, logPMF X ω n *
                  (if p ∣ (n + j) then ((moebius (n + j) * moebius (n + j + p * r) : ℤ) : ℝ) else 0) -
                ∑ n ∈ logRange X ω, logPMF X ω n *
                  (if p ∣ n then ((moebius n * moebius (n + p * r) : ℤ) : ℝ) else 0)| ≤
                16 * (j : ℝ) / (X / ω) := by simpa [mul_one] using hsh
            linarith only [htri, hsh', hps, h16j, hadd_eq]
          calc _ ≤ ∑ j ∈ Finset.Icc 1 (H - p * r), _ := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.Icc 1 (H - p * r), ((1 / (p : ℝ)) * E_err) := Finset.sum_le_sum hinner
            _ = ((Finset.Icc 1 (H - p * r)).card : ℝ) * ((1 / (p : ℝ)) * E_err) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (H : ℝ) * ((1 / (p : ℝ)) * E_err) := mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hE_nn)
      _ = (H : ℝ) * c_P * E_err := by
          dsimp only [c_P]; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
  have hrev := abs_sub_abs_le_abs_sub (W * c_ch) (∑ n ∈ logRange X ω, logPMF X ω n * primeDivCorrSum δ H r n)
  rw [abs_sub_comm] at hrev
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  rw [abs_mul, abs_of_nonneg hW_nn] at hrev
  have hW_abs : ((H : ℝ) / 2) * c_P * |c_ch| ≤ W * |c_ch| :=
    mul_le_mul_of_nonneg_right hW_ge (abs_nonneg _)
  linarith

/-- Non-vacuity witness for `T3D_EntropyDecrementPart2b`. -/
example : |(moebius 6 : ℝ)| ≤ 1 :=
  abs_moebius_cast_le_one 6

end HardGapBarrier1.ShellLowerBound
