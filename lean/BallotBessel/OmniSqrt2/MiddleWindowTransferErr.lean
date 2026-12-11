/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.MiddleWindowTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Asymptotic Crush of the Case-1 `WeightedMVGaussian` Error

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Proves `case1_error_single_le_exp_neg`: for sufficiently large `T₀`, at the canonical Case-1
parameters `B_box = 100 K + 200`, `B_max = 100 K^{3/2} + 200`, `R_low = ⌊1000 K²⌋₊`,
`q = ⌊1000 K³⌋₊`, `R_f = 10 K^{5/4}`, every `(k, m)` error term from `case1_single_km_mv_transfer`
satisfies `(4000 * exp 80) * exp (k - k₀) * (1 + k * exp k) * E_single ≤ exp (-1500 * K^{3/2})`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal
open Real Finset Filter
open MultiscaleBulk.Bulk
open MicroWindow.SeamC (primeSet primeSet_prime)

namespace BallotBessel.OmniSqrt2

noncomputable section

private lemma pow_div_factorial_le_exp_mul {x : ℝ} (hx : 0 ≤ x) (q : ℕ) (hq : 1 ≤ q) :
    x ^ q / (Nat.factorial q : ℝ) ≤ (x * Real.exp 1 / (q : ℝ)) ^ q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (Nat.factorial q : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have hterm_le : (q : ℝ) ^ q / (Nat.factorial q : ℝ) ≤ Real.exp (q : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hq_pos.le (q + 1)
    exact (Finset.single_le_sum (f := fun n => (q : ℝ) ^ n / (Nat.factorial n : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self q))).trans hsum
  have hinv : (1 : ℝ) / (Nat.factorial q : ℝ) ≤ (Real.exp 1 / (q : ℝ)) ^ q := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hfac_pos (pow_pos hq_pos q), one_mul]
    exact (div_le_iff₀ hfac_pos).mp hterm_le
  calc x ^ q / (Nat.factorial q : ℝ) = x ^ q * (1 / (Nat.factorial q : ℝ)) := by ring
    _ ≤ x ^ q * (Real.exp 1 / (q : ℝ)) ^ q := mul_le_mul_of_nonneg_left hinv (pow_nonneg hx q)
    _ = (x * Real.exp 1 / (q : ℝ)) ^ q := by rw [← mul_pow]; congr 1; ring

private lemma rpow_three_halves_ge_linear {x : ℝ} (hx : 10 ^ 9 ≤ x) :
    30000 * x ≤ x ^ (3 / 2 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hrt : 30000 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num; linarith
  have heq : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one]
  rw [heq]; nlinarith

private lemma log_300_mul_le_sqrt {x : ℝ} (hx : 10 ^ 9 ≤ x) :
    Real.log (300 * x) ≤ Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < (300 * x) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hlog_eq : Real.log (300 * x) = 4 * Real.log ((300 * x) ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow (by positivity)]; ring
  have hlog_le : Real.log ((300 * x) ^ (1 / 4 : ℝ)) ≤ (300 * x) ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
  have hpow4 : (4 * (300 * x) ^ (1 / 4 : ℝ)) ^ 4 ≤ (Real.sqrt x) ^ 4 := by
    have h1 : (4 * (300 * x) ^ (1 / 4 : ℝ)) ^ 4 = 256 * (300 * x) := by
      rw [mul_pow, ← Real.rpow_natCast ((300 * x) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : (Real.sqrt x) ^ 4 = x ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hx_pos.le]
    rw [h1, h2]; nlinarith
  have h4le : 4 * (300 * x) ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg x) (by norm_num : 4 ≠ 0)
    linarith
  linarith

private lemma exp_ge_pow_four_div_24 {x : ℝ} (hx : 0 ≤ x) :
    x ^ 4 / 24 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 5
  have h4 := Finset.single_le_sum (f := fun n => x ^ n / (Nat.factorial n : ℝ))
    (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : 4 < 5))
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf4] at h4; exact h4.trans hsum

private lemma exp_four_ge_40 : (40 : ℝ) ≤ Real.exp 4 := by
  have h := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) 4
  rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith only [h]

private lemma exp_ten_ge_10000 : (10000 : ℝ) ≤ Real.exp 10 := by
  have h := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) 10
  rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith only [h]

set_option maxHeartbeats 800000 in

/-- **Asymptotic Crush of `case1_single_km_mv_transfer` Error (`case1_error_single_le_exp_neg`):**
For every `T₀` sufficiently large (`T_err ≤ T₀`) and every `1 ≤ k ≤ midK T₀`, the scaled Case-1
`WeightedMVGaussian` error `(4000 * exp 80) * exp (k - k₀) * (1 + k * exp k) * E_single`
is uniformly bounded by `exp (-1500 * (midK T₀)^{3/2})`. -/
theorem case1_error_single_le_exp_neg :
    ∃ T_err : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_err ∧
      ∀ {T₀ : ℝ}, T_err ≤ T₀ →
        let K : ℕ := midK T₀
        let B_box : ℝ := 100 * (K : ℝ) + 200
        let B_max : ℝ := 100 * ((K : ℝ) ^ (3 / 2 : ℝ)) + 200
        let R_low : ℕ := ⌊1000 * (K : ℝ) ^ 2⌋₊
        let q : ℕ := ⌊1000 * (K : ℝ) ^ 3⌋₊
        let R_f : ℝ := 10 * ((K : ℝ) ^ (5 / 4 : ℝ))
        let B_nat : ℕ := ⌊Real.exp (Real.exp (midK1 T₀ : ℝ))⌋₊
        let S_low : Finset ℕ := lowPrimes T₀
        let σ : ℝ := shellSigma T₀
        let V_low : ℝ := shellVar S_low (fun _ => -1)
        let M_low : ℝ := ∑ p ∈ S_low, (1 : ℝ) / Real.sqrt (p : ℝ)
        10 ≤ midK0 T₀ ∧ 10 ^ 9 ≤ K ∧
        (K : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000 ∧
        (9 / 10 : ℝ) * L_2 T₀ ≤ (K : ℝ) ∧ (K : ℝ) ≤ L_2 T₀ ∧
        1 ≤ R_low ∧ 1 ≤ q ∧ 0 < B_box ∧ 0 < R_f ∧
        ∀ {k : ℕ}, 1 ≤ k → ∀ (hkK : k ≤ K),
          let S : Fin k → Finset ℕ := fun r => shellP T₀ ⟨r.1, lt_of_lt_of_le r.2 hkK⟩
          let P_all : Finset ℕ := S_low ∪ Finset.univ.biUnion S
          let δ_k : ℝ := Real.exp (-((midK0 T₀ + k : ℕ) : ℝ))
          let M_Z : ℝ := ∑ r : Fin k, ∑ p ∈ S r, |shellWeight T₀ p| / Real.sqrt (p : ℝ)
          let M_der : ℝ := ∑ p ∈ P_all, (2 * δ_k * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)
          let L1_hi : ℝ := (2 * B_box) ^ k * (Real.exp (2 * B_max) * ((k + 1 : ℕ) : ℝ) ^ 2)
          let E_mv_u : ℝ := (2 * (B_nat : ℝ) ^ (2 * R_low + 2 + 2 * q) / (T₀ - 1)) *
              (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (3 + M_der ^ 2) *
              (((2 * q + 1 : ℕ) : ℝ) * (max 1 (R_f * M_Z)) ^ (2 * q))
          let E_tay_u : ℝ := 2 * 250 * Real.exp (2 * V_low) * ((R_f ^ 2 * (1 / 2) / 2) ^ q / (Nat.factorial q : ℝ))
          let E_bess_u : ℝ := R_f ^ 4 * (32 * (k : ℝ) * Real.exp (-Real.exp (midK0 T₀ : ℝ)))
          let E_hf_u : ℝ := (2 * 250 * Real.exp (2 * V_low) + E_mv_u) *
              Real.exp (-(σ ^ 2 * R_f ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ k
          let E_single : ℝ := (L1_hi / (2 * Real.pi) ^ k) *
              ((Real.sqrt (2 * Real.pi) / σ) ^ k * (E_mv_u + E_tay_u + 250 * Real.exp (2 * V_low) * E_bess_u) +
                (E_hf_u + 250 * Real.exp (2 * V_low) * 2 * Real.exp (-(σ ^ 2 * R_f ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ k))
          (4000 * Real.exp 80) * Real.exp ((k : ℝ) - (midK0 T₀ : ℝ)) *
            (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single ≤
          Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by
  have hL2_top : Tendsto L_2 atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop :=
    Real.tendsto_log_atTop.comp hL2_top
  have hL3_div_L2 : Tendsto (fun T => L_3 T / L_2 T) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL2_top |>.congr (fun T => by simp [L_3])
  have hev : ∀ᶠ T₀ : ℝ in atTop,
      10000 ≤ T₀ ∧ (10 : ℝ) ^ 10 ≤ L_2 T₀ ∧ 100 ≤ L_3 T₀ ∧ L_3 T₀ / L_2 T₀ < 1 / 200 := by
    filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ),
      hL2_top.eventually (Filter.eventually_ge_atTop ((10 : ℝ) ^ 10)),
      hL3_top.eventually (Filter.eventually_ge_atTop (100 : ℝ)),
      (tendsto_order.mp hL3_div_L2).2 (1 / 200) (by norm_num)] with T₀ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨T_raw, hTraw⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max T_raw (Real.exp (Real.exp (Real.exp 3))), le_max_right _ _, fun {T₀} hT₀ => ?_⟩
  intro K B_box B_max R_low q R_f B_nat S_low σ V_low M_low
  obtain ⟨hT10k, hL2, hL3, hrat⟩ := hTraw T₀ (le_trans (le_max_left _ _) hT₀)
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hL3_le : L_3 T₀ ≤ L_2 T₀ / 200 := by linarith [(div_lt_iff₀ (by linarith : 0 < L_2 T₀)).mp hrat]
  have hk0_ge : 10 ≤ midK0 T₀ := Nat.le_floor (by norm_cast; linarith)
  have hk0_le : (midK0 T₀ : ℝ) ≤ 2 * L_3 T₀ := Nat.floor_le (by linarith)
  have hk0_gt : 2 * L_3 T₀ - 1 < (midK0 T₀ : ℝ) := Nat.sub_one_lt_floor _
  have hL2p_ge : (9 / 10 : ℝ) * L_2 T₀ + 2 * L_3 T₀ ≤ L2Prime T₀ := by unfold L2Prime; linarith
  have hk1_ge : L2Prime T₀ ≤ (midK1 T₀ : ℝ) := Nat.le_ceil _
  have hk1_lt : (midK1 T₀ : ℝ) < L2Prime T₀ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk0_le_k1 : midK0 T₀ ≤ midK1 T₀ := by exact_mod_cast (by linarith : (midK0 T₀ : ℝ) ≤ (midK1 T₀ : ℝ))
  have hK_eq : (K : ℝ) = (midK1 T₀ : ℝ) - (midK0 T₀ : ℝ) := by unfold K midK; exact Nat.cast_sub hk0_le_k1
  have hK_lo : (9 / 10 : ℝ) * L_2 T₀ ≤ (K : ℝ) := by linarith
  have hK_hi : (K : ℝ) ≤ L_2 T₀ := by unfold L2Prime at hk1_lt; linarith
  have hK_ge9 : (10 : ℝ) ^ 9 ≤ (K : ℝ) := by linarith
  have hK_9nat : 10 ^ 9 ≤ K := by exact_mod_cast (by norm_num at hK_ge9 ⊢; linarith : ((10 ^ 9 : ℕ) : ℝ) ≤ (K : ℝ))
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK_ek0 : (K : ℝ) ≤ Real.exp (midK0 T₀ : ℝ) / 1000 := by
    have h1 : Real.exp (2 * L_3 T₀ - 1) ≤ Real.exp (midK0 T₀ : ℝ) := Real.exp_le_exp.mpr hk0_gt.le
    have h2 : Real.exp (2 * L_3 T₀ - 1) = (L_2 T₀) ^ 2 / Real.exp 1 := by
      rw [Real.exp_sub, show 2 * L_3 T₀ = ((2 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul,
        show Real.exp (L_3 T₀) = L_2 T₀ from Real.exp_log (by linarith)]
    have h3 : 1000 * L_2 T₀ ≤ (L_2 T₀) ^ 2 / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1)]; nlinarith [Real.exp_one_lt_d9]
    linarith
  have hRlow_ge1 : 1 ≤ R_low := Nat.le_floor (by
    have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hK_ge9])
    push_cast; linarith only [hK2])
  have hq_ge1 : 1 ≤ q := Nat.le_floor (by
    have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hK_ge9])
    push_cast; linarith only [hK3])
  have hBbox_pos : 0 < B_box := by dsimp only [B_box]; positivity
  have hRf_pos : 0 < R_f := by dsimp only [R_f]; positivity
  refine ⟨hk0_ge, hK_9nat, hK_ek0, hK_lo, hK_hi, hRlow_ge1, hq_ge1, hBbox_pos, hRf_pos, fun {k} hk1 hkK => ?_⟩
  intro S P_all δ_k M_Z M_der L1_hi E_mv_u E_tay_u E_bess_u E_hf_u E_single
  have hsh := shellP_properties hk0_ge (by omega : 10 ^ 7 ≤ midK T₀) hK_ek0
  have hK32 : 30000 * (K : ℝ) ≤ (K : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_ge_linear hK_ge9
  have hK32_pos : 0 < (K : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hK_pos _
  have hk_leK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
  have hσ_pos : 0 < σ := by unfold σ shellSigma; positivity
  have hσ2 : σ ^ 2 = 100 / (K : ℝ) := by unfold σ shellSigma; rw [div_pow, Real.sq_sqrt hK_pos.le]; norm_num
  have hσRf : σ ^ 2 * R_f ^ 2 / 4 = 2500 * ((K : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [hσ2]; dsimp only [R_f]
    have h1 : ((K : ℝ) ^ (5 / 4 : ℝ)) ^ 2 = (K : ℝ) * ((K : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le,
        show (5 / 4 : ℝ) * (2 : ℕ) = 1 + 3 / 2 by norm_num, Real.rpow_add hK_pos, Real.rpow_one]
    rw [mul_pow, h1]; field_simp [hK_pos.ne']; ring
  -- (1) `2 V_low ≤ K`
  have h2Vlow : 2 * V_low ≤ (K : ℝ) := by
    have hV_eq : 2 * V_low = ∑ p ∈ S_low, (1 : ℝ) / (p : ℝ) := by
      unfold V_low shellVar; simp only [neg_one_sq]; ring
    rw [hV_eq]; unfold S_low lowPrimes
    have he4 : Real.exp 4 ≤ Real.exp (Real.exp (midK0 T₀ : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hk0_r : (10 : ℝ) ≤ (midK0 T₀ : ℝ) := by exact_mod_cast hk0_ge
      linarith [Real.add_one_le_exp (midK0 T₀ : ℝ)]
    have hm := sum_inv_prime_le_log_log_add he4
    rw [Real.log_exp, Real.log_exp] at hm; linarith
  -- (2) `L1_hi / (2 π)^k ≤ exp (203 K^{3/2})` and `(2 √π / σ)^k ≤ exp (K^{3/2})`
  have hL1_bd : L1_hi / (2 * Real.pi) ^ k ≤ Real.exp (203 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by
    have h2pi1 : (1 : ℝ) ≤ (2 * Real.pi) ^ k := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hbox : (2 * B_box) ^ k ≤ Real.exp ((K : ℝ) ^ (3 / 2 : ℝ)) := by
      have h1 : 2 * B_box ≤ 300 * (K : ℝ) := by dsimp only [B_box]; linarith
      have h2 : (2 * B_box) ^ k ≤ (300 * (K : ℝ)) ^ K :=
        (pow_le_pow_left₀ (by positivity) h1 k).trans (pow_le_pow_right₀ (by linarith) hkK)
      have h3 : (300 * (K : ℝ)) ^ K = Real.exp ((K : ℝ) * Real.log (300 * (K : ℝ))) := by
        rw [mul_comm (K : ℝ), Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
      have h4 : (K : ℝ) * Real.log (300 * (K : ℝ)) ≤ (K : ℝ) ^ (3 / 2 : ℝ) := by
        rw [show (K : ℝ) ^ (3 / 2 : ℝ) = (K : ℝ) * Real.sqrt (K : ℝ) by
          rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hK_pos, Real.rpow_one]]
        exact mul_le_mul_of_nonneg_left (log_300_mul_le_sqrt hK_ge9) hK_pos.le
      exact h2.trans (h3 ▸ Real.exp_le_exp.mpr h4)
    have hk1_sq : (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ Real.exp (2 * (K : ℝ)) := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ Real.exp (K : ℝ) := by
        push_cast; linarith [Real.add_one_le_exp (K : ℝ)]
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at h2
    calc L1_hi / (2 * Real.pi) ^ k ≤ L1_hi := div_le_self (by positivity) h2pi1
      _ ≤ Real.exp ((K : ℝ) ^ (3 / 2 : ℝ)) * (Real.exp (2 * B_max) * Real.exp (2 * (K : ℝ))) :=
          mul_le_mul hbox (mul_le_mul_of_nonneg_left hk1_sq (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((K : ℝ) ^ (3 / 2 : ℝ) + 2 * B_max + 2 * (K : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (203 * ((K : ℝ) ^ (3 / 2 : ℝ))) := Real.exp_le_exp.mpr (by dsimp only [B_max]; linarith)
  have hsig_fac : (2 * Real.sqrt Real.pi / σ) ^ k ≤ Real.exp ((K : ℝ) ^ (3 / 2 : ℝ)) := by
    have h1 : 2 * Real.sqrt Real.pi / σ ≤ Real.sqrt (K : ℝ) := by
      unfold σ shellSigma
      have hrt : Real.sqrt Real.pi ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
      rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
      nlinarith [Real.sqrt_nonneg (K : ℝ)]
    have h2 : (2 * Real.sqrt Real.pi / σ) ^ k ≤ (Real.sqrt (K : ℝ)) ^ K :=
      (pow_le_pow_left₀ (by positivity) h1 k).trans (pow_le_pow_right₀ (by
        rw [Real.le_sqrt zero_le_one hK_pos.le]; linarith) hkK)
    have h3 : (Real.sqrt (K : ℝ)) ^ K ≤ (300 * (K : ℝ)) ^ K :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (by
        have : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by rw [Real.sqrt_le_left hK_pos.le]; nlinarith
        linarith) K
    have h4 : (300 * (K : ℝ)) ^ K ≤ Real.exp ((K : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [show (300 * (K : ℝ)) ^ K = Real.exp ((K : ℝ) * Real.log (300 * (K : ℝ))) by
        rw [mul_comm (K : ℝ), Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]]
      apply Real.exp_le_exp.mpr
      rw [show (K : ℝ) ^ (3 / 2 : ℝ) = (K : ℝ) * Real.sqrt (K : ℝ) by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hK_pos, Real.rpow_one]]
      exact mul_le_mul_of_nonneg_left (log_300_mul_le_sqrt hK_ge9) hK_pos.le
    exact (h2.trans h3).trans h4
  have hsig_fac2 : (Real.sqrt (2 * Real.pi) / σ) ^ k ≤ Real.exp ((K : ℝ) ^ (3 / 2 : ℝ)) := by
    have hle : Real.sqrt (2 * Real.pi) / σ ≤ 2 * Real.sqrt Real.pi / σ := by
      apply div_le_div_of_nonneg_right _ hσ_pos.le
      rw [Real.sqrt_mul (by norm_num)]
      have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith only [hrt2, Real.sqrt_nonneg Real.pi]
    exact (pow_le_pow_left₀ (by positivity) hle k).trans hsig_fac
  have hT0m1 : 0 < T₀ - 1 := by linarith only [hT10k]
  -- (3) `E_mv_u ≤ exp (-2500 K^{3/2})`
  have hEmv_bd : E_mv_u ≤ Real.exp (-2500 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by
    have hBnat_le : (B_nat : ℝ) ≤ Real.exp (Real.exp (midK1 T₀ : ℝ)) := Nat.floor_le (by positivity)
    have hek1_ge : 1000 * (K : ℝ) ≤ Real.exp (midK1 T₀ : ℝ) := by
      have hk1_9 : (9 / 10 : ℝ) * L_2 T₀ ≤ (midK1 T₀ : ℝ) := by linarith
      have h4 := exp_ge_pow_four_div_24 (show (0 : ℝ) ≤ (midK1 T₀ : ℝ) by linarith)
      have hK1_ge : (10 : ℝ) ^ 9 ≤ (midK1 T₀ : ℝ) := by linarith
      have hpow : 1000 * (K : ℝ) ≤ (midK1 T₀ : ℝ) ^ 4 / 24 := by
        have h1 : (K : ℝ) ≤ (midK1 T₀ : ℝ) := by linarith
        have h2 : (10 : ℝ) ^ 18 ≤ (midK1 T₀ : ℝ) ^ 2 := by nlinarith
        have h3 : (10 : ℝ) ^ 27 ≤ (midK1 T₀ : ℝ) ^ 3 := by nlinarith
        nlinarith
      exact hpow.trans h4
    have hBnat_ge_exp : Real.exp (1000 * (K : ℝ)) - 1 ≤ (B_nat : ℝ) := by
      have h1 : Real.exp (1000 * (K : ℝ)) ≤ Real.exp (Real.exp (midK1 T₀ : ℝ)) := Real.exp_le_exp.mpr hek1_ge
      have h2 := Nat.sub_one_lt_floor (Real.exp (Real.exp (midK1 T₀ : ℝ)))
      dsimp only [B_nat]; linarith only [h1, h2]
    have hK4_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hK_ge9])
    have hBnat_ge : 20 * (K : ℝ) ^ 4 ≤ (B_nat : ℝ) := by
      have h4 := exp_ge_pow_four_div_24 (show (0 : ℝ) ≤ 1000 * (K : ℝ) by positivity)
      have heq4 : (1000 * (K : ℝ)) ^ 4 / 24 = (10 ^ 12 / 24 : ℝ) * (K : ℝ) ^ 4 := by ring
      rw [heq4] at h4; linarith only [h4, hBnat_ge_exp, hK4_ge1]
    have hBnat_ge2 : (2 : ℝ) ≤ (B_nat : ℝ) := by linarith only [hBnat_ge, hK4_ge1]
    have hBnat_ge1 : (1 : ℝ) ≤ (B_nat : ℝ) := by linarith only [hBnat_ge2]
    have hP_all_le : ∀ p ∈ P_all, Nat.Prime p ∧ p ≤ B_nat := fun p hp => by
      rcases Finset.mem_union.mp hp with hlo | hbi
      · refine ⟨primeSet_prime _ p hlo, ?_⟩
        exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hlo).1).2.trans
          (Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast hk0_le_k1))))
      · obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hbi
        exact ⟨(hsh.2.2.1 ⟨r.1, lt_of_lt_of_le r.2 hkK⟩ p hpr).1, (hsh.2.2.1 ⟨r.1, lt_of_lt_of_le r.2 hkK⟩ p hpr).2.1⟩
    have hcard_le : ∀ F : Finset ℕ, (∀ p ∈ F, Nat.Prime p ∧ p ≤ B_nat) → (F.card : ℝ) ≤ (B_nat : ℝ) := fun F hF => by
      have hsub : F ⊆ Finset.Icc 1 B_nat := fun p hp => Finset.mem_Icc.mpr ⟨(hF p hp).1.one_le, (hF p hp).2⟩
      have hc : F.card ≤ B_nat := (Finset.card_le_card hsub).trans_eq (by simp)
      exact_mod_cast hc
    have hMlow_le : max 1 M_low ≤ (B_nat : ℝ) := max_le hBnat_ge1 (by
      calc M_low ≤ ∑ _p ∈ S_low, (1 : ℝ) := Finset.sum_le_sum fun p hp => by
            rw [div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (primeSet_prime _ p hp).pos)),
              Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
            exact_mod_cast (primeSet_prime _ p hp).one_le
        _ = (S_low.card : ℝ) := by simp
        _ ≤ (B_nat : ℝ) := hcard_le S_low fun p hp => hP_all_le p (Finset.mem_union_left _ hp))
    have hMZ_le : M_Z ≤ 2 * (B_nat : ℝ) := by
      have hdisj_S : Pairwise (fun r₁ r₂ : Fin k => Disjoint (S r₁) (S r₂)) := fun r₁ r₂ hne =>
        hsh.1 (show (⟨r₁.1, lt_of_lt_of_le r₁.2 hkK⟩ : Fin (midK T₀)) ≠ ⟨r₂.1, lt_of_lt_of_le r₂.2 hkK⟩ from
          fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
      have hwt2 : ∀ (r : Fin k) (p : ℕ), p ∈ S r → |shellWeight T₀ p| ≤ 2 := fun r p hpr => by
        have h1 := (hsh.2.2.1 ⟨r.1, lt_of_lt_of_le r.2 hkK⟩ p hpr).2.2
        have h400 : 400 / (midK T₀ : ℝ) ≤ 1 := by rw [div_le_one hK_pos]; linarith
        have h2 := abs_le.mp (h1.trans h400); rw [abs_le]; constructor <;> linarith
      calc M_Z ≤ ∑ r : Fin k, ∑ _p ∈ S r, (2 : ℝ) := Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun p hp => by
            have hrt1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
              rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
              exact_mod_cast (hsh.2.2.1 ⟨r.1, lt_of_lt_of_le r.2 hkK⟩ p hp).1.one_le
            exact (div_le_self (abs_nonneg _) hrt1).trans (hwt2 r p hp)
        _ = 2 * ((Finset.univ.biUnion S).card : ℝ) := by
            rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hdisj_S hne), Nat.cast_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * (B_nat : ℝ) := mul_le_mul_of_nonneg_left
            (hcard_le _ fun p hp => hP_all_le p (Finset.mem_union_right _ hp)) (by norm_num)
    have hRfMZ_le : max 1 (R_f * M_Z) ≤ (B_nat : ℝ) ^ 2 := max_le (by nlinarith only [hBnat_ge1]) (by
      have hRf_le : R_f ≤ 10 * (K : ℝ) ^ 2 := by
        dsimp only [R_f]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [show (K : ℝ) ^ 2 = (K : ℝ) ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two (K : ℝ)).symm]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hK_ge9]) (by norm_num)
      have hK24 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith only [hK_ge9]) (by norm_num)
      have h20 : 20 * (K : ℝ) ^ 2 ≤ (B_nat : ℝ) := by linarith only [hBnat_ge, hK24]
      calc R_f * M_Z ≤ (10 * (K : ℝ) ^ 2) * (2 * (B_nat : ℝ)) :=
            mul_le_mul hRf_le hMZ_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (20 * (K : ℝ) ^ 2) * (B_nat : ℝ) := by ring
        _ ≤ (B_nat : ℝ) * (B_nat : ℝ) := mul_le_mul_of_nonneg_right h20 (by linarith only [hBnat_ge1])
        _ = (B_nat : ℝ) ^ 2 := by ring)
    have hMder_le : 3 + M_der ^ 2 ≤ 10 * (B_nat : ℝ) ^ 4 := by
      have hδ1 : δ_k ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
      have hm : M_der ≤ 2 * (B_nat : ℝ) ^ 2 := by
        calc M_der ≤ ∑ _p ∈ P_all, (2 * (B_nat : ℝ)) := Finset.sum_le_sum fun p hp => by
              have hrt1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
                rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; exact_mod_cast (hP_all_le p hp).1.one_le
              have hp_le : (p : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast (hP_all_le p hp).2
              have hlp : Real.log (p : ℝ) ≤ (B_nat : ℝ) :=
                (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (hP_all_le p hp).1.pos)).trans (by linarith only [hp_le])
              have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (hP_all_le p hp).1.one_le)
              have hnum : 2 * δ_k * Real.log (p : ℝ) ≤ 2 * (B_nat : ℝ) := by nlinarith only [hδ1, hlp, hlp_nn]
              exact (div_le_self (by positivity) hrt1).trans hnum
          _ = (P_all.card : ℝ) * (2 * (B_nat : ℝ)) := by simp
          _ ≤ (B_nat : ℝ) * (2 * (B_nat : ℝ)) := mul_le_mul_of_nonneg_right (hcard_le P_all hP_all_le) (by positivity)
          _ = 2 * (B_nat : ℝ) ^ 2 := by ring
      have hMder_nn : 0 ≤ M_der := Finset.sum_nonneg fun p hp =>
        div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (hP_all_le p hp).1.one_le)))
          (Real.sqrt_nonneg _)
      have hsq : M_der ^ 2 ≤ 4 * (B_nat : ℝ) ^ 4 := by
        have h := pow_le_pow_left₀ hMder_nn hm 2
        linarith only [h, show (2 * (B_nat : ℝ) ^ 2) ^ 2 = 4 * (B_nat : ℝ) ^ 4 by ring]
      nlinarith only [hsq, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hBnat_ge2 4]
    have hR1_le : (((R_low + 1 : ℕ) : ℝ)) ^ 2 ≤ (B_nat : ℝ) := by
      have hRl : (R_low : ℝ) ≤ 1000 * (K : ℝ) ^ 2 := Nat.floor_le (by positivity)
      have hK2_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hK_ge9])
      have h1 : ((R_low + 1 : ℕ) : ℝ) ≤ 1001 * (K : ℝ) ^ 2 := by push_cast; linarith only [hRl, hK2_ge1]
      have hsq : (((R_low + 1 : ℕ) : ℝ)) ^ 2 ≤ (1001 * (K : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      have h1001 : (1001 * (K : ℝ) ^ 2) ^ 2 = 1002001 * (K : ℝ) ^ 4 := by ring
      have h4 := exp_ge_pow_four_div_24 (show (0 : ℝ) ≤ 1000 * (K : ℝ) by positivity)
      have heq4 : (1000 * (K : ℝ)) ^ 4 / 24 = (10 ^ 12 / 24 : ℝ) * (K : ℝ) ^ 4 := by ring
      rw [heq4] at h4; linarith only [hsq, h1001, h4, hBnat_ge_exp, hK4_ge1]
    have h2q1_le : ((2 * q + 1 : ℕ) : ℝ) ≤ (B_nat : ℝ) := by
      have hql : (q : ℝ) ≤ 1000 * (K : ℝ) ^ 3 := Nat.floor_le (by positivity)
      have hK3_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hK_ge9])
      have h1 : ((2 * q + 1 : ℕ) : ℝ) ≤ 2001 * (K : ℝ) ^ 3 := by push_cast; linarith only [hql, hK3_ge1]
      have hK34 : 2001 * (K : ℝ) ^ 3 ≤ 20 * (K : ℝ) ^ 4 := by
        have hK4_eq : (K : ℝ) ^ 4 = (K : ℝ) * (K : ℝ) ^ 3 := by ring
        nlinarith only [hK_ge9, hK3_ge1, hK4_eq]
      linarith only [h1, hK34, hBnat_ge]
    have hEmv_poly : E_mv_u ≤ (20 / (T₀ - 1)) * (B_nat : ℝ) ^ (4 * R_low + 6 * q + 8) := by
      dsimp only [E_mv_u]
      have hA : (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 ≤ (B_nat : ℝ) * (B_nat : ℝ) ^ (2 * R_low) := by
        rw [mul_pow, ← pow_mul, mul_comm R_low 2]
        exact mul_le_mul hR1_le (pow_le_pow_left₀ (by positivity) hMlow_le _) (by positivity) (by positivity)
      have hC : ((2 * q + 1 : ℕ) : ℝ) * (max 1 (R_f * M_Z)) ^ (2 * q) ≤ (B_nat : ℝ) * (B_nat : ℝ) ^ (4 * q) := by
        have h1 : (max 1 (R_f * M_Z)) ^ (2 * q) ≤ ((B_nat : ℝ) ^ 2) ^ (2 * q) := pow_le_pow_left₀ (by positivity) hRfMZ_le _
        rw [← pow_mul, show 2 * (2 * q) = 4 * q by ring] at h1
        exact mul_le_mul h2q1_le h1 (by positivity) (by positivity)
      calc (2 * (B_nat : ℝ) ^ (2 * R_low + 2 + 2 * q) / (T₀ - 1)) *
            (((R_low + 1 : ℕ) : ℝ) * (max 1 M_low) ^ R_low) ^ 2 * (3 + M_der ^ 2) *
            (((2 * q + 1 : ℕ) : ℝ) * (max 1 (R_f * M_Z)) ^ (2 * q))
          ≤ (2 * (B_nat : ℝ) ^ (2 * R_low + 2 + 2 * q) / (T₀ - 1)) *
              ((B_nat : ℝ) * (B_nat : ℝ) ^ (2 * R_low)) * (10 * (B_nat : ℝ) ^ 4) *
              ((B_nat : ℝ) * (B_nat : ℝ) ^ (4 * q)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hA (div_nonneg (by positivity) hT0m1.le))
              hMder_le (by positivity) (mul_nonneg (div_nonneg (by positivity) hT0m1.le) (by positivity)))
              hC (by positivity) (mul_nonneg (mul_nonneg (div_nonneg (by positivity) hT0m1.le) (by positivity)) (by positivity))
        _ = (20 / (T₀ - 1)) * (B_nat : ℝ) ^ (4 * R_low + 6 * q + 8) := by
            have hpow : (B_nat : ℝ) ^ (2 * R_low + 2 + 2 * q) * ((B_nat : ℝ) * (B_nat : ℝ) ^ (2 * R_low)) *
                (B_nat : ℝ) ^ 4 * ((B_nat : ℝ) * (B_nat : ℝ) ^ (4 * q)) = (B_nat : ℝ) ^ (4 * R_low + 6 * q + 8) := by
              have hexp_eq : 2 * R_low + 2 + 2 * q + 1 + 2 * R_low + 4 + 1 + 4 * q = 4 * R_low + 6 * q + 8 := by omega
              rw [← hexp_eq]; simp only [pow_add, pow_one]; ring
            linear_combination (20 / (T₀ - 1)) * hpow
    have hpow_log : ((4 * R_low + 6 * q + 8 : ℕ) : ℝ) * Real.exp (midK1 T₀ : ℝ) ≤ Real.log T₀ / 4 := by
      have hL2_pos : 0 < L_2 T₀ := by linarith only [hL2]
      have hek1 : Real.exp (midK1 T₀ : ℝ) ≤ Real.exp 1 * Real.log T₀ / (L_2 T₀) ^ 11 := by
        have h1 : Real.exp (midK1 T₀ : ℝ) ≤ Real.exp (L_2 T₀ - 11 * L_3 T₀ + 1) := by unfold L2Prime at hk1_lt; exact Real.exp_le_exp.mpr hk1_lt.le
        have h2 : Real.exp (L_2 T₀ - 11 * L_3 T₀ + 1) = Real.exp 1 * Real.log T₀ / (L_2 T₀) ^ 11 := by
          rw [Real.exp_add, Real.exp_sub, show 11 * L_3 T₀ = ((11 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul,
            show Real.exp (L_3 T₀) = L_2 T₀ from Real.exp_log hL2_pos,
            show Real.exp (L_2 T₀) = Real.log T₀ from Real.exp_log hlogT_pos]; ring
        linarith only [h1, h2]
      have hdeg : ((4 * R_low + 6 * q + 8 : ℕ) : ℝ) ≤ 10010 * (L_2 T₀) ^ 3 := by
        push_cast
        have hRl : (R_low : ℝ) ≤ 1000 * (K : ℝ) ^ 2 := Nat.floor_le (by positivity)
        have hql : (q : ℝ) ≤ 1000 * (K : ℝ) ^ 3 := Nat.floor_le (by positivity)
        have hK2 : (K : ℝ) ^ 2 ≤ (L_2 T₀) ^ 2 := pow_le_pow_left₀ hK_pos.le hK_hi 2
        have hK3 : (K : ℝ) ^ 3 ≤ (L_2 T₀) ^ 3 := pow_le_pow_left₀ hK_pos.le hK_hi 3
        have hL2_23 : (L_2 T₀) ^ 2 ≤ (L_2 T₀) ^ 3 := pow_le_pow_right₀ (by linarith only [hL2]) (by norm_num)
        have hL2_3_ge1 : (1 : ℝ) ≤ (L_2 T₀) ^ 3 := one_le_pow₀ (by linarith only [hL2])
        linarith only [hRl, hql, hK2, hK3, hL2_23, hL2_3_ge1]
      calc ((4 * R_low + 6 * q + 8 : ℕ) : ℝ) * Real.exp (midK1 T₀ : ℝ)
          ≤ (10010 * (L_2 T₀) ^ 3) * (Real.exp 1 * Real.log T₀ / (L_2 T₀) ^ 11) :=
            mul_le_mul hdeg hek1 (Real.exp_pos _).le (by positivity)
        _ = (10010 * Real.exp 1 / (L_2 T₀) ^ 8) * Real.log T₀ := by field_simp [hL2_pos.ne']
        _ ≤ (1 / 4) * Real.log T₀ := mul_le_mul_of_nonneg_right (by
            rw [div_le_iff₀ (pow_pos hL2_pos 8)]
            have h8 : (10 : ℝ) ^ 10 ≤ (L_2 T₀) ^ 8 :=
              (show (10 : ℝ) ^ 10 ≤ (L_2 T₀) ^ 1 by simpa using hL2).trans
                (pow_le_pow_right₀ (by linarith only [hL2]) (by norm_num : 1 ≤ 8))
            linarith only [h8, Real.exp_one_lt_d9]) hlogT_pos.le
        _ = Real.log T₀ / 4 := by ring
    have hlogT_big : 5000 * ((K : ℝ) ^ (3 / 2 : ℝ)) + 10 ≤ Real.log T₀ / 2 := by
      have hL2_eq : Real.log T₀ = Real.exp (L_2 T₀) := (Real.exp_log hlogT_pos).symm
      have h4 := exp_ge_pow_four_div_24 hK_pos.le
      have hexpK : Real.exp (K : ℝ) ≤ Real.log T₀ := hL2_eq ▸ Real.exp_le_exp.mpr hK_hi
      have hK32_le : (K : ℝ) ^ (3 / 2 : ℝ) ≤ (K : ℝ) ^ 2 := by
        rw [show (K : ℝ) ^ 2 = (K : ℝ) ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two (K : ℝ)).symm]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hK_ge9]) (by norm_num)
      have hK2 : (10 : ℝ) ^ 18 ≤ (K : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hK_ge9 2
        norm_num at h ⊢; exact h
      have hK4_eq : (K : ℝ) ^ 4 = ((K : ℝ) ^ 2) ^ 2 := by ring
      nlinarith only [h4, hexpK, hK32_le, hK2, hK4_eq]
    have hBpow_le : (B_nat : ℝ) ^ (4 * R_low + 6 * q + 8) ≤ Real.exp (Real.log T₀ / 4) := by
      calc (B_nat : ℝ) ^ (4 * R_low + 6 * q + 8)
          ≤ (Real.exp (Real.exp (midK1 T₀ : ℝ))) ^ (4 * R_low + 6 * q + 8) := pow_le_pow_left₀ (Nat.cast_nonneg _) hBnat_le _
        _ = Real.exp (((4 * R_low + 6 * q + 8 : ℕ) : ℝ) * Real.exp (midK1 T₀ : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (Real.log T₀ / 4) := Real.exp_le_exp.mpr hpow_log
    have hT1_ge : Real.exp (Real.log T₀) / 2 ≤ T₀ - 1 := by rw [Real.exp_log (by linarith)]; linarith
    refine hEmv_poly.trans ?_
    calc (20 / (T₀ - 1)) * (B_nat : ℝ) ^ (4 * R_low + 6 * q + 8)
        ≤ (20 / (Real.exp (Real.log T₀) / 2)) * Real.exp (Real.log T₀ / 4) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hT1_ge) hBpow_le (by positivity) (by positivity)
      _ = 40 * Real.exp (-(3 / 4 : ℝ) * Real.log T₀) := by
          rw [show -(3 / 4 : ℝ) * Real.log T₀ = Real.log T₀ / 4 - Real.log T₀ by ring, Real.exp_sub]; ring
      _ ≤ Real.exp 4 * Real.exp (-(3 / 4 : ℝ) * Real.log T₀) :=
          mul_le_mul_of_nonneg_right exp_four_ge_40 (Real.exp_pos _).le
      _ = Real.exp (4 - (3 / 4 : ℝ) * Real.log T₀) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2500 * ((K : ℝ) ^ (3 / 2 : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hlogT_big, hK32_pos])
  -- (4) `E_tay_u ≤ exp (-2400 K^{3/2})`
  have hEtay_bd : E_tay_u ≤ Real.exp (-2400 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by
    dsimp only [E_tay_u]
    have hq_ge : 500 * (K : ℝ) ^ 3 ≤ (q : ℝ) := by
      have h := Nat.sub_one_lt_floor (1000 * (K : ℝ) ^ 3)
      have hK3_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hK_ge9])
      dsimp only [q]; linarith only [h, hK3_ge1]
    have harg : R_f ^ 2 * (1 / 2) / 2 = 25 * ((K : ℝ) ^ (5 / 2 : ℝ)) := by
      dsimp only [R_f]; rw [mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ (5 / 4 : ℝ)) 2, ← Real.rpow_mul hK_pos.le]; norm_num; ring
    have hrat_e : (R_f ^ 2 * (1 / 2) / 2) * Real.exp 1 / (q : ℝ) ≤ Real.exp (-1) := by
      rw [harg, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      have hK52 : (K : ℝ) ^ (5 / 2 : ℝ) ≤ (K : ℝ) ^ 3 := by
        rw [show (K : ℝ) ^ 3 = (K : ℝ) ^ (3 : ℝ) by exact_mod_cast (Real.rpow_natCast (K : ℝ) 3).symm]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hK_ge9]) (by norm_num)
      have he_m1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9])
      have h1 : 25 * ((K : ℝ) ^ (5 / 2 : ℝ)) * Real.exp 1 ≤ 75 * (K : ℝ) ^ 3 := by
        have he1 := Real.exp_one_lt_d9; nlinarith only [hK52, he1, Real.rpow_pos_of_pos hK_pos (5 / 2 : ℝ)]
      nlinarith only [h1, hq_ge, he_m1, pow_pos hK_pos 3]
    have hpow_q : ((R_f ^ 2 * (1 / 2) / 2) ^ q / (Nat.factorial q : ℝ)) ≤ Real.exp (-(q : ℝ)) := by
      calc _ ≤ ((R_f ^ 2 * (1 / 2) / 2) * Real.exp 1 / (q : ℝ)) ^ q := pow_div_factorial_le_exp_mul (by positivity) q hq_ge1
        _ ≤ (Real.exp (-1)) ^ q := pow_le_pow_left₀ (by positivity) hrat_e q
        _ = Real.exp (-(q : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h500 : (500 : ℝ) ≤ Real.exp 10 := by linarith only [exp_ten_ge_10000]
    have hK3_ge : 2500 * ((K : ℝ) ^ (3 / 2 : ℝ)) ≤ 500 * (K : ℝ) ^ 3 := by
      have hK32_le : (K : ℝ) ^ (3 / 2 : ℝ) ≤ (K : ℝ) ^ 2 := by
        rw [show (K : ℝ) ^ 2 = (K : ℝ) ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two (K : ℝ)).symm]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hK_ge9]) (by norm_num)
      nlinarith only [hK32_le, hK_ge9, pow_pos hK_pos 2]
    calc 2 * 250 * Real.exp (2 * V_low) * ((R_f ^ 2 * (1 / 2) / 2) ^ q / (Nat.factorial q : ℝ))
        ≤ Real.exp 10 * Real.exp (K : ℝ) * Real.exp (-(q : ℝ)) :=
          mul_le_mul (mul_le_mul (by linarith only [h500]) (Real.exp_le_exp.mpr h2Vlow) (Real.exp_pos _).le (Real.exp_pos _).le)
            hpow_q (by positivity) (by positivity)
      _ = Real.exp (10 + (K : ℝ) - (q : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-2400 * ((K : ℝ) ^ (3 / 2 : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hq_ge, hK3_ge, hK32, hK_ge9])
  -- (5) `250 * exp (2 V_low) * E_bess_u ≤ exp (-2400 K^{3/2})`
  have hEbess_bd : 250 * Real.exp (2 * V_low) * E_bess_u ≤ Real.exp (-2400 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by
    dsimp only [E_bess_u]
    have hek0_ge : (K : ℝ) ^ 2 / 3 ≤ Real.exp (midK0 T₀ : ℝ) := by
      have h1 : Real.exp (2 * L_3 T₀ - 1) ≤ Real.exp (midK0 T₀ : ℝ) := Real.exp_le_exp.mpr hk0_gt.le
      have h2 : Real.exp (2 * L_3 T₀ - 1) = (L_2 T₀) ^ 2 / Real.exp 1 := by
        rw [Real.exp_sub, show 2 * L_3 T₀ = ((2 : ℕ) : ℝ) * L_3 T₀ by norm_num, Real.exp_nat_mul,
          show Real.exp (L_3 T₀) = L_2 T₀ from Real.exp_log (by linarith only [hL2])]
      have h3 : (K : ℝ) ^ 2 ≤ (L_2 T₀) ^ 2 := pow_le_pow_left₀ hK_pos.le hK_hi 2
      have h4 : (K : ℝ) ^ 2 / 3 ≤ (L_2 T₀) ^ 2 / Real.exp 1 := by
        rw [div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]; nlinarith only [h3, Real.exp_one_lt_d9, sq_nonneg (L_2 T₀)]
      linarith only [h1, h2, h4]
    have hRf4 : R_f ^ 4 = 10000 * (K : ℝ) ^ 5 := by
      dsimp only [R_f]; rw [mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul hK_pos.le]; norm_num
    have hpoly : 250 * (10000 * (K : ℝ) ^ 5 * (32 * (k : ℝ))) ≤ Real.exp (100 * (K : ℝ)) := by
      have h1 : 250 * (10000 * (K : ℝ) ^ 5 * (32 * (k : ℝ))) ≤ 8 * 10 ^ 7 * (K : ℝ) ^ 6 := by nlinarith only [hk_leK, pow_pos hK_pos 5]
      have h6 : (K : ℝ) ^ 6 ≤ Real.exp (6 * (K : ℝ)) := by
        have h := pow_le_pow_left₀ hK_pos.le (by linarith only [Real.add_one_le_exp (K : ℝ)] : (K : ℝ) ≤ Real.exp (K : ℝ)) 6
        rw [← Real.exp_nat_mul] at h; simpa using h
      have hc : (8 * 10 ^ 7 : ℝ) ≤ Real.exp (20 : ℝ) := by
        have hsq := pow_le_pow_left₀ (by norm_num) exp_ten_ge_10000 2
        rw [← Real.exp_nat_mul] at hsq; norm_num at hsq ⊢; linarith only [hsq]
      calc 250 * (10000 * (K : ℝ) ^ 5 * (32 * (k : ℝ))) ≤ 8 * 10 ^ 7 * (K : ℝ) ^ 6 := h1
        _ ≤ Real.exp 20 * Real.exp (6 * (K : ℝ)) := mul_le_mul hc h6 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (20 + 6 * (K : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (100 * (K : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hK_ge9])
    have hK2_big : 2500 * ((K : ℝ) ^ (3 / 2 : ℝ)) ≤ (K : ℝ) ^ 2 / 3 := by
      have hrt : 7500 ≤ Real.sqrt (K : ℝ) := by rw [Real.le_sqrt (by norm_num) hK_pos.le]; norm_num; omega
      have heq : (K : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hK_pos]; norm_num
      nlinarith only [hrt, heq, hK32_pos]
    rw [hRf4]
    calc 250 * Real.exp (2 * V_low) * (10000 * (K : ℝ) ^ 5 * (32 * (k : ℝ) * Real.exp (-Real.exp (midK0 T₀ : ℝ))))
        = (250 * (10000 * (K : ℝ) ^ 5 * (32 * (k : ℝ)))) * Real.exp (2 * V_low) * Real.exp (-Real.exp (midK0 T₀ : ℝ)) := by ring
      _ ≤ Real.exp (100 * (K : ℝ)) * Real.exp (K : ℝ) * Real.exp (-((K : ℝ) ^ 2 / 3)) :=
          mul_le_mul (mul_le_mul hpoly (Real.exp_le_exp.mpr h2Vlow) (Real.exp_pos _).le (Real.exp_pos _).le)
            (Real.exp_le_exp.mpr (neg_le_neg hek0_ge)) (Real.exp_pos _).le (by positivity)
      _ = Real.exp (101 * (K : ℝ) - (K : ℝ) ^ 2 / 3) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2400 * ((K : ℝ) ^ (3 / 2 : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hK2_big, hK32])
  -- (6) `E_hf_u` and second HF term, then assemble `E_single`!
  have hEhf_bd : E_hf_u + 250 * Real.exp (2 * V_low) * 2 * Real.exp (-(σ ^ 2 * R_f ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ k ≤
      Real.exp (-2400 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by
    dsimp only [E_hf_u]; rw [hσRf]
    have hEmv1 : E_mv_u ≤ 1 := hEmv_bd.trans (Real.exp_le_one_iff.mpr (by linarith only [hK32_pos]))
    have h1001 : (2 * 250 * Real.exp (2 * V_low) + E_mv_u) + 250 * Real.exp (2 * V_low) * 2 ≤ Real.exp (10 + (K : ℝ)) := by
      have h1001' : (1001 : ℝ) ≤ Real.exp 10 := by linarith only [exp_ten_ge_10000]
      have h1 : (1 : ℝ) ≤ Real.exp (2 * V_low) := Real.one_le_exp (by unfold V_low shellVar; positivity)
      calc (2 * 250 * Real.exp (2 * V_low) + E_mv_u) + 250 * Real.exp (2 * V_low) * 2
          ≤ 1001 * Real.exp (2 * V_low) := by linarith only [hEmv1, h1]
        _ ≤ Real.exp 10 * Real.exp (K : ℝ) := mul_le_mul h1001' (Real.exp_le_exp.mpr h2Vlow) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (10 + (K : ℝ)) := (Real.exp_add _ _).symm
    calc _ = ((2 * 250 * Real.exp (2 * V_low) + E_mv_u) + 250 * Real.exp (2 * V_low) * 2) *
              Real.exp (-(2500 * ((K : ℝ) ^ (3 / 2 : ℝ)))) * (2 * Real.sqrt Real.pi / σ) ^ k := by ring
      _ ≤ Real.exp (10 + (K : ℝ)) * Real.exp (-(2500 * ((K : ℝ) ^ (3 / 2 : ℝ)))) * Real.exp ((K : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1001 (Real.exp_pos _).le) hsig_fac (by positivity) (by positivity)
      _ = Real.exp (10 + (K : ℝ) - 2499 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2400 * ((K : ℝ) ^ (3 / 2 : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hK32, hK_ge9])
  have hEsingle_bd : E_single ≤ Real.exp (-2000 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by
    dsimp only [E_single]
    have hsum3 : E_mv_u + E_tay_u + 250 * Real.exp (2 * V_low) * E_bess_u ≤ 3 * Real.exp (-2400 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by
      have h1 : E_mv_u ≤ Real.exp (-2400 * ((K : ℝ) ^ (3 / 2 : ℝ))) := hEmv_bd.trans (Real.exp_le_exp.mpr (by linarith only [hK32_pos]))
      linarith only [h1, hEtay_bd, hEbess_bd]
    have hinner : (Real.sqrt (2 * Real.pi) / σ) ^ k * (E_mv_u + E_tay_u + 250 * Real.exp (2 * V_low) * E_bess_u) +
          (E_hf_u + 250 * Real.exp (2 * V_low) * 2 * Real.exp (-(σ ^ 2 * R_f ^ 2 / 4)) * (2 * Real.sqrt Real.pi / σ) ^ k) ≤
        4 * Real.exp (-2399 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by
      have h1 : (Real.sqrt (2 * Real.pi) / σ) ^ k * (E_mv_u + E_tay_u + 250 * Real.exp (2 * V_low) * E_bess_u) ≤
          3 * Real.exp (-2399 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by
        calc _ ≤ Real.exp ((K : ℝ) ^ (3 / 2 : ℝ)) * (3 * Real.exp (-2400 * ((K : ℝ) ^ (3 / 2 : ℝ)))) :=
              mul_le_mul hsig_fac2 hsum3 (by positivity) (Real.exp_pos _).le
          _ = 3 * Real.exp (-2399 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by
              rw [← mul_assoc, mul_comm _ 3, mul_assoc, ← Real.exp_add]; congr 2; ring
      have h2 : Real.exp (-2400 * ((K : ℝ) ^ (3 / 2 : ℝ))) ≤ Real.exp (-2399 * ((K : ℝ) ^ (3 / 2 : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith only [hK32_pos])
      linarith only [h1, h2, hEhf_bd]
    calc _ ≤ Real.exp (203 * ((K : ℝ) ^ (3 / 2 : ℝ))) * (4 * Real.exp (-2399 * ((K : ℝ) ^ (3 / 2 : ℝ)))) :=
          mul_le_mul hL1_bd hinner (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp (203 * ((K : ℝ) ^ (3 / 2 : ℝ))) * (Real.exp 2 * Real.exp (-2399 * ((K : ℝ) ^ (3 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
            have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 2
            rw [← Real.exp_nat_mul] at h; norm_num at h; linarith only [h]) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (2 - 2196 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2000 * ((K : ℝ) ^ (3 / 2 : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hK32, hK_ge9])
  -- Final prefactor absorption!
  have hpref : (4000 * Real.exp 80) * Real.exp ((k : ℝ) - (midK0 T₀ : ℝ)) * (1 + (k : ℝ) * Real.exp (k : ℝ)) ≤
      Real.exp (100 + 3 * (K : ℝ)) := by
    have h4000 : (4000 : ℝ) ≤ Real.exp 10 := by linarith only [exp_ten_ge_10000]
    have hk_exp : 1 + (k : ℝ) * Real.exp (k : ℝ) ≤ 2 * Real.exp (2 * (K : ℝ)) := by
      have h1 : (k : ℝ) ≤ Real.exp (K : ℝ) := by linarith only [hk_leK, Real.add_one_le_exp (K : ℝ)]
      have h2 : (k : ℝ) * Real.exp (k : ℝ) ≤ Real.exp (2 * (K : ℝ)) := by
        rw [show 2 * (K : ℝ) = (K : ℝ) + (K : ℝ) by ring, Real.exp_add]
        exact mul_le_mul h1 (Real.exp_le_exp.mpr hk_leK) (Real.exp_pos _).le (Real.exp_pos _).le
      have h3 : (1 : ℝ) ≤ Real.exp (2 * (K : ℝ)) := Real.one_le_exp (by positivity)
      linarith only [h2, h3]
    have h2e : (2 : ℝ) ≤ Real.exp 10 := by linarith only [h4000]
    calc (4000 * Real.exp 80) * Real.exp ((k : ℝ) - (midK0 T₀ : ℝ)) * (1 + (k : ℝ) * Real.exp (k : ℝ))
        ≤ (Real.exp 10 * Real.exp 80) * Real.exp (K : ℝ) * (Real.exp 10 * Real.exp (2 * (K : ℝ))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h4000 (Real.exp_pos _).le)
            (Real.exp_le_exp.mpr (by linarith only [hk_leK, Nat.cast_nonneg (α := ℝ) (midK0 T₀)])) (Real.exp_pos _).le (by positivity))
            (hk_exp.trans (mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le)) (by positivity) (by positivity)
      _ = Real.exp (100 + 3 * (K : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (4000 * Real.exp 80) * Real.exp ((k : ℝ) - (midK0 T₀ : ℝ)) * (1 + (k : ℝ) * Real.exp (k : ℝ)) * E_single
      ≤ Real.exp (100 + 3 * (K : ℝ)) * Real.exp (-2000 * ((K : ℝ) ^ (3 / 2 : ℝ))) :=
        mul_le_mul hpref hEsingle_bd (by positivity) (Real.exp_pos _).le
    _ = Real.exp (100 + 3 * (K : ℝ) - 2000 * ((K : ℝ) ^ (3 / 2 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-1500 * ((K : ℝ) ^ (3 / 2 : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hK32, hK_ge9])

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `MiddleWindowTransferErr`: exercises `case1_error_single_le_exp_neg`
existence of `T_err ≥ exp (exp (exp 3))`. -/
example : ∃ T_err : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_err :=
  let ⟨T_err, hT, _⟩ := case1_error_single_le_exp_neg; ⟨T_err, hT⟩

end BallotBessel.OmniSqrt2
