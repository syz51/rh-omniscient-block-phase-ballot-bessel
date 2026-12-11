/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.VMVTDefs
import BallotBessel.NonPretentious.KaratsubaStep

set_option autoImplicit false

/-!
# Karatsuba's Elementary $p$-adic Proof of Vinogradov's Mean Value Theorem (`KaratsubaVMVT`)

Pure-Mathlib induction on `r` and strong induction on `P` (using Mathlib's Bertrand postulate
`Nat.exists_prime_lt_and_le_two_mul` and `KaratsubaStep.karatsuba_one_step_recurrence`) proving:
1. `vmvt_karatsuba`: for `k ≥ 2`, `r ≤ 8 * k`, and `P ≥ 1`,
   `J_{k^2 + r*k, k}(P) ≤ (2k)^(200 k^3 + 20 k^2 r) * P^(2(k^2 + r*k) - Δ(k, r))`,
   where `Δ(k, r) = (k(k+1)/2) * (1 - (1 - 1/k)^r)`.
2. `vmvt_karatsuba_8k`: specializing to `r = 8 * k` (`s = 9 * k^2`),
   `J_{9 k^2, k}(P) ≤ (2k)^(360 k^3) * P^(18 k^2 - k(k+1)/2 + k^2 / 2048)`,
   with `((2k)^(360 k^3))^(1 / (2 * (9 k^2)^2)) ≤ 2^8` (an absolute constant independent of `k`!).
-/

namespace BallotBessel.NonPretentious

open Real

/-- Karatsuba saving exponent `Δ(k, r) = (k(k+1)/2) * (1 - (1 - 1/k)^r)`. -/
noncomputable def karatsubaDelta (k r : ℕ) : ℝ :=
  ((k * (k + 1) : ℕ) : ℝ) / 2 * (1 - (1 - 1 / (k : ℝ)) ^ r)

/-- Explicit Karatsuba prefactor `D(k, r) = (2k)^(200 k^3 + 20 k^2 r)`. -/
noncomputable def karatsubaConst (k r : ℕ) : ℝ :=
  (2 * (k : ℝ)) ^ (200 * k ^ 3 + 20 * k ^ 2 * r)

lemma karatsubaDelta_zero (k : ℕ) : karatsubaDelta k 0 = 0 := by
  simp [karatsubaDelta]

lemma karatsubaDelta_succ {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    karatsubaDelta k (r + 1) = ((k + 1 : ℕ) : ℝ) / 2 + karatsubaDelta k r * (1 - 1 / (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold karatsubaDelta
  rw [pow_succ]
  push_cast
  field_simp [hk0]
  ring

lemma karatsubaDelta_bounds {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    0 ≤ karatsubaDelta k r ∧ karatsubaDelta k r ≤ ((k * (k + 1) : ℕ) : ℝ) / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1k : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast (by omega : 1 ≤ k))
    linarith
  have h1k_le : 1 - 1 / (k : ℝ) ≤ 1 := by linarith [one_div_pos.mpr hk_pos]
  have hpow_nn : 0 ≤ (1 - 1 / (k : ℝ)) ^ r := pow_nonneg h1k r
  have hpow_le : (1 - 1 / (k : ℝ)) ^ r ≤ 1 := pow_le_one₀ h1k h1k_le
  unfold karatsubaDelta
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  · nlinarith [show (0 : ℝ) ≤ ((k * (k + 1) : ℕ) : ℝ) / 2 by positivity]

lemma nat_factorial_le_pow (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    have h1 : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    exact Nat.mul_le_mul_left (k + 1) (ih.trans h1)

/-- Elementary `(1 + x)^n ≤ 3` for `0 ≤ x` and `n * x ≤ 1`. -/
lemma one_add_pow_le_three {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hnx : (n : ℝ) * x ≤ 1) :
    (1 + x) ^ n ≤ 3 := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc (1 + x) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by linarith) h1 n
    _ = Real.exp ((n : ℝ) * x) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hnx
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

/-- **Karatsuba's Vinogradov Mean Value Theorem (`vmvt_karatsuba`):**
For every `k ≥ 2`, every `r ≤ 8 * k`, and every `P ≥ 1`, with `s = k^2 + r * k`:
`(vmvtCount s k P : ℝ) ≤ karatsubaConst k r * (P : ℝ) ^ (2 * s - karatsubaDelta k r)`. -/
theorem vmvt_karatsuba {k : ℕ} (hk : 2 ≤ k) :
    ∀ r : ℕ, r ≤ 8 * k → ∀ P : ℕ, 1 ≤ P →
      (vmvtCount (k ^ 2 + r * k) k P : ℝ) ≤
        karatsubaConst k r * (P : ℝ) ^ (2 * ((k ^ 2 + r * k : ℕ) : ℝ) - karatsubaDelta k r) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h2k_ge4 : (4 : ℝ) ≤ 2 * (k : ℝ) := by linarith
  have h2k_ge1 : (1 : ℝ) ≤ 2 * (k : ℝ) := by linarith
  intro r
  induction r with
  | zero =>
    intro _ P hP
    simp only [zero_mul, add_zero, karatsubaDelta_zero, sub_zero]
    have htriv : (vmvtCount (k ^ 2) k P : ℝ) ≤ (P : ℝ) ^ (2 * k ^ 2) := by
      exact_mod_cast vmvtCount_le_pow (k ^ 2) k P
    have hC_ge1 : 1 ≤ karatsubaConst k 0 := one_le_pow₀ h2k_ge1
    have hrew : (P : ℝ) ^ (2 * ((k ^ 2 : ℕ) : ℝ)) = (P : ℝ) ^ (2 * k ^ 2) := by
      rw [show 2 * ((k ^ 2 : ℕ) : ℝ) = ((2 * k ^ 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hrew]
    exact htriv.trans (le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg P) _) hC_ge1)
  | succ r ih =>
    intro hr5k P
    have ih_r := ih (by omega)
    set s : ℕ := k ^ 2 + r * k
    set s' : ℕ := s + k
    have hs'_eq : k ^ 2 + (r + 1) * k = s' := by dsimp only [s, s']; ring
    rw [hs'_eq]
    have hs_ge : k ^ 2 ≤ s := Nat.le_add_right _ _
    have hs_pos : 1 ≤ s := by nlinarith
    have hs'_le : s' ≤ 9 * k ^ 2 := by dsimp only [s', s]; nlinarith
    set Δ : ℝ := karatsubaDelta k r
    set Δ' : ℝ := karatsubaDelta k (r + 1)
    have hΔ_bnd := karatsubaDelta_bounds hk r
    have hΔ'_bnd := karatsubaDelta_bounds hk (r + 1)
    have hΔ'_le_k2 : Δ' ≤ (k : ℝ) ^ 2 := by
      have h1 : ((k * (k + 1) : ℕ) : ℝ) / 2 ≤ (k : ℝ) ^ 2 := by push_cast; nlinarith
      exact hΔ'_bnd.2.trans h1
    set P₀ : ℕ := (4 * (2 * k) ^ 20) ^ k
    -- Strong induction on `P`
    induction P using Nat.strong_induction_on with
    | ind P ihP =>
      intro hP
      have hPR : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
      by_cases hsmall : P ≤ P₀
      · -- Base regime `P ≤ P₀`: trivial bound `P^(2 s') ≤ P₀^(k^2) * P^(2 s' - Δ')`
        have htriv : (vmvtCount s' k P : ℝ) ≤ (P : ℝ) ^ (2 * s') := by
          exact_mod_cast vmvtCount_le_pow s' k P
        have hsplit : (P : ℝ) ^ (2 * s') =
            (P : ℝ) ^ Δ' * (P : ℝ) ^ (2 * (s' : ℝ) - Δ') := by
          rw [← Real.rpow_add hP_pos, add_sub_cancel,
            show 2 * (s' : ℝ) = ((2 * s' : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        have hPΔ : (P : ℝ) ^ Δ' ≤ karatsubaConst k (r + 1) := by
          have h1 : (P : ℝ) ^ Δ' ≤ (P₀ : ℝ) ^ (k ^ 2) := by
            calc (P : ℝ) ^ Δ' ≤ (P : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hPR (by exact_mod_cast hΔ'_le_k2)
              _ = (P : ℝ) ^ (k ^ 2) := Real.rpow_natCast _ _
              _ ≤ (P₀ : ℝ) ^ (k ^ 2) := pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hsmall) _
          have hP0_le : (P₀ : ℝ) ≤ (2 * (k : ℝ)) ^ (22 * k) := by
            dsimp only [P₀]; push_cast
            calc (4 * (2 * (k : ℝ)) ^ 20) ^ k
                ≤ ((2 * (k : ℝ)) ^ 2 * (2 * (k : ℝ)) ^ 20) ^ k :=
                  pow_le_pow_left₀ (by positivity)
                    (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) k
              _ = (2 * (k : ℝ)) ^ (22 * k) := by rw [← pow_add, ← pow_mul]
          have h2 : (P₀ : ℝ) ^ (k ^ 2) ≤ (2 * (k : ℝ)) ^ (22 * k ^ 3) := by
            calc (P₀ : ℝ) ^ (k ^ 2) ≤ ((2 * (k : ℝ)) ^ (22 * k)) ^ (k ^ 2) :=
                  pow_le_pow_left₀ (Nat.cast_nonneg P₀) hP0_le _
              _ = (2 * (k : ℝ)) ^ (22 * k ^ 3) := by rw [← pow_mul]; congr 1; ring
          have h3 : (2 * (k : ℝ)) ^ (22 * k ^ 3) ≤ karatsubaConst k (r + 1) := by
            unfold karatsubaConst
            exact pow_le_pow_right₀ h2k_ge1 (by nlinarith)
          exact h1.trans (h2.trans h3)
        rw [hsplit] at htriv
        exact htriv.trans (mul_le_mul_of_nonneg_right hPΔ (Real.rpow_nonneg hP_pos.le _))
      · -- Large regime `P > P₀`: choose prime `p ∈ (P^(1/k), 2 P^(1/k)]` via Bertrand's postulate!
        push Not at hsmall
        set N₀ : ℕ := Nat.floor ((P : ℝ) ^ (1 / (k : ℝ)))
        have hP_gt_rpow : (4 * (2 * (k : ℝ)) ^ 20) < (P : ℝ) ^ (1 / (k : ℝ)) := by
          have hP0_lt : ((4 * (2 * (k : ℝ)) ^ 20) ^ k) < (P : ℝ) := by
            have : (P₀ : ℝ) < (P : ℝ) := by exact_mod_cast hsmall
            simpa [P₀] using this
          have hrp := Real.rpow_lt_rpow (by positivity) hP0_lt (one_div_pos.mpr hk_pos)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hrp
        have hN0_ge : 4 * (2 * k) ^ 20 ≤ N₀ := by
          exact Nat.le_floor (by exact_mod_cast hP_gt_rpow.le)
        have hN0_pos : N₀ ≠ 0 := by
          have : 0 < 4 * (2 * k) ^ 20 := by positivity
          omega
        obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul N₀ hN0_pos
        have : Fact (Nat.Prime p) := ⟨hp_prime⟩
        have hp_ge : 4 * (2 * k) ^ 20 ≤ p := by omega
        have hp_gt_k : k < p := by
          have : 2 * k ≤ (2 * k) ^ 20 := le_self_pow₀ (by omega) (by norm_num)
          omega
        have hp_gt_rpow : (P : ℝ) ^ (1 / (k : ℝ)) < (p : ℝ) := by
          have hlt : (P : ℝ) ^ (1 / (k : ℝ)) < (N₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hge : (N₀ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt
          linarith
        have hPpk : P ≤ p ^ k := by
          have h1 : (P : ℝ) < (p : ℝ) ^ k := by
            have := pow_lt_pow_left₀ hp_gt_rpow (Real.rpow_nonneg hP_pos.le _) (by omega : k ≠ 0)
            rwa [← Real.rpow_natCast ((P : ℝ) ^ (1 / (k : ℝ))), ← Real.rpow_mul hP_pos.le,
              one_div_mul_cancel hk_pos.ne', Real.rpow_one] at this
          have h2 : (P : ℝ) < ((p ^ k : ℕ) : ℝ) := by simpa [Nat.cast_pow] using h1
          exact (Nat.cast_lt.mp h2).le
        have hp_le_rpow : (p : ℝ) ≤ 2 * (P : ℝ) ^ (1 / (k : ℝ)) := by
          have h1 : (N₀ : ℝ) ≤ (P : ℝ) ^ (1 / (k : ℝ)) := Nat.floor_le (Real.rpow_nonneg hP_pos.le _)
          have h2 : (p : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hp_le
          linarith
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
        set Q : ℕ := P / p + 1
        have hQ_pos : 1 ≤ Q := Nat.succ_pos _
        have hQ_lt : Q < P := by
          have hp4 : 4 ≤ p := by
            have : 1 ≤ (2 * k) ^ 20 := one_le_pow₀ (by omega)
            omega
          have hP4 : 4 ≤ P := by
            have : 4 ≤ P₀ := by
              have h1 : 4 ≤ 4 * (2 * k) ^ 20 := Nat.le_mul_of_pos_right 4 (pow_pos (by omega) 20)
              exact h1.trans (le_self_pow₀ (by omega) (by omega))
            omega
          have hdiv_lt : P / p < P - 1 := by
            rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
            have h1 : P + p < P * p := by nlinarith
            have h2 : (P - 1) * p = P * p - p := by simpa using Nat.sub_mul P 1 p
            omega
          omega
        -- Bound `(Q : ℝ) ≤ (P / p) * (1 + p / P)` and `(1 + p / P)^(2 * s') ≤ 3`.
        have hQ_le : (Q : ℝ) ≤ ((P : ℝ) / (p : ℝ)) * (1 + (p : ℝ) / (P : ℝ)) := by
          have hdiv : ((P / p : ℕ) : ℝ) ≤ (P : ℝ) / (p : ℝ) := Nat.cast_div_le
          have hrew : ((P : ℝ) / (p : ℝ)) * (1 + (p : ℝ) / (P : ℝ)) = (P : ℝ) / (p : ℝ) + 1 := by
            field_simp [hp_pos.ne', hP_pos.ne']
          rw [hrew]; dsimp only [Q]; push_cast; linarith
        have hpP_small : (2 * (s' : ℝ)) * ((p : ℝ) / (P : ℝ)) ≤ 1 := by
          have hPk : (P : ℝ) ^ (1 / (k : ℝ)) * (4 * (2 * (k : ℝ)) ^ 20) ≤ (P : ℝ) := by
            have h1 : (P : ℝ) ^ (1 - 1 / (k : ℝ)) ≥ (P : ℝ) ^ (1 / (k : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le hPR
              have h2k : 2 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hkR
              have hsum : 1 / (k : ℝ) + 1 / (k : ℝ) = 2 / (k : ℝ) := by ring
              linarith only [h2k, hsum]
            have h2 : (4 * (2 * (k : ℝ)) ^ 20) ≤ (P : ℝ) ^ (1 - 1 / (k : ℝ)) :=
              hP_gt_rpow.le.trans h1
            have hprod : (P : ℝ) ^ (1 / (k : ℝ)) * (P : ℝ) ^ (1 - 1 / (k : ℝ)) = (P : ℝ) := by
              rw [← Real.rpow_add hP_pos]; simp
            calc (P : ℝ) ^ (1 / (k : ℝ)) * (4 * (2 * (k : ℝ)) ^ 20)
                ≤ (P : ℝ) ^ (1 / (k : ℝ)) * (P : ℝ) ^ (1 - 1 / (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hP_pos.le _)
              _ = (P : ℝ) := hprod
          have h2s'_le : 2 * (s' : ℝ) * 2 ≤ 4 * (2 * (k : ℝ)) ^ 20 := by
            have hs'R : (s' : ℝ) ≤ 9 * (k : ℝ) ^ 2 := by exact_mod_cast hs'_le
            have hpow : (2 * (k : ℝ)) ^ 4 ≤ (2 * (k : ℝ)) ^ 20 := pow_le_pow_right₀ h2k_ge1 (by norm_num)
            have h1k2 : 1 ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
            have h4k : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
              have : (k : ℝ) ^ 4 = (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
              nlinarith only [h1k2, this]
            have h16 : (2 * (k : ℝ)) ^ 4 = 16 * (k : ℝ) ^ 4 := by ring
            linarith only [hs'R, hpow, h4k, h16]
          rw [mul_div_assoc', div_le_one hP_pos]
          calc 2 * (s' : ℝ) * (p : ℝ)
              ≤ 2 * (s' : ℝ) * (2 * (P : ℝ) ^ (1 / (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hp_le_rpow (by positivity)
            _ = (2 * (s' : ℝ) * 2) * (P : ℝ) ^ (1 / (k : ℝ)) := by ring
            _ ≤ (4 * (2 * (k : ℝ)) ^ 20) * (P : ℝ) ^ (1 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right h2s'_le (Real.rpow_nonneg hP_pos.le _)
            _ = (P : ℝ) ^ (1 / (k : ℝ)) * (4 * (2 * (k : ℝ)) ^ 20) := mul_comm _ _
            _ ≤ (P : ℝ) := hPk
        have h1pP_s' : (1 + (p : ℝ) / (P : ℝ)) ^ (2 * (s' : ℝ) - Δ') ≤ 3 := by
          have hexp_le : 2 * (s' : ℝ) - Δ' ≤ ((2 * s' : ℕ) : ℝ) := by push_cast; linarith [hΔ'_bnd.1]
          calc (1 + (p : ℝ) / (P : ℝ)) ^ (2 * (s' : ℝ) - Δ')
              ≤ (1 + (p : ℝ) / (P : ℝ)) ^ ((2 * s' : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos hp_pos hP_pos]) hexp_le
            _ = (1 + (p : ℝ) / (P : ℝ)) ^ (2 * s') := Real.rpow_natCast _ _
            _ ≤ 3 := one_add_pow_le_three (by positivity) (by push_cast; linarith)
        have h1pP_s : (1 + (p : ℝ) / (P : ℝ)) ^ (2 * (s : ℝ) - Δ) ≤ 3 := by
          have hexp_le : 2 * (s : ℝ) - Δ ≤ ((2 * s' : ℕ) : ℝ) := by
            have : (s : ℝ) ≤ (s' : ℝ) := by exact_mod_cast Nat.le_add_right s k
            push_cast; linarith [hΔ_bnd.1]
          calc (1 + (p : ℝ) / (P : ℝ)) ^ (2 * (s : ℝ) - Δ)
              ≤ (1 + (p : ℝ) / (P : ℝ)) ^ ((2 * s' : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos hp_pos hP_pos]) hexp_le
            _ = (1 + (p : ℝ) / (P : ℝ)) ^ (2 * s') := Real.rpow_natCast _ _
            _ ≤ 3 := one_add_pow_le_three (by positivity) (by push_cast; linarith)
        -- Apply Karatsuba's one-step recurrence!
        have hrec_nat := karatsuba_one_step_recurrence (s := s) (k := k) (P := P) (p := p)
          hs_pos hk hp_gt_k hP hPpk
        have hrec : (vmvtCount s' k P : ℝ) ≤
            2 * (((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) * (p : ℝ) ^ (2 * s + k * (k - 1) / 2) *
              (P : ℝ) ^ k * (vmvtCount s k Q : ℝ))) +
            2 * ((s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s') * (p : ℝ) ^ (2 * k - 2) * (vmvtCount s' k Q : ℝ)) := by
          exact_mod_cast hrec_nat
        -- Bound Term 1 (regular part) ≤ (1/2) * karatsubaConst k (r+1) * P^(2 s' - Δ')
        have hterm1 : 2 * (((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) * (p : ℝ) ^ (2 * s + k * (k - 1) / 2) *
            (P : ℝ) ^ k * (vmvtCount s k Q : ℝ))) ≤
            (1 / 2 : ℝ) * (karatsubaConst k (r + 1) * (P : ℝ) ^ (2 * (s' : ℝ) - Δ')) := by
          have hJQ := ih_r Q hQ_pos
          have hQpow : (Q : ℝ) ^ (2 * (s : ℝ) - Δ) ≤ 3 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ) := by
            have hexp_nn : 0 ≤ 2 * (s : ℝ) - Δ := by
              have hsR : (k : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast hs_ge
              have hΔ_le_k2 : Δ ≤ (k : ℝ) ^ 2 := by
                have h1 : ((k * (k + 1) : ℕ) : ℝ) / 2 ≤ (k : ℝ) ^ 2 := by
                  push_cast; nlinarith only [hkR]
                exact hΔ_bnd.2.trans h1
              linarith only [hsR, hΔ_le_k2]
            calc (Q : ℝ) ^ (2 * (s : ℝ) - Δ)
                ≤ (((P : ℝ) / (p : ℝ)) * (1 + (p : ℝ) / (P : ℝ))) ^ (2 * (s : ℝ) - Δ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_le hexp_nn
              _ = ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ) *
                    (1 + (p : ℝ) / (P : ℝ)) ^ (2 * (s : ℝ) - Δ) :=
                  Real.mul_rpow (by positivity) (by positivity)
              _ ≤ ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ) * 3 :=
                  mul_le_mul_of_nonneg_left h1pP_s (Real.rpow_nonneg (by positivity) _)
              _ = 3 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ) := mul_comm _ _
          -- Combine powers of `p` and `P`!
          have hdiv_p : (p : ℝ) ^ (2 * s + k * (k - 1) / 2) * (P : ℝ) ^ k *
              ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ) =
              (P : ℝ) ^ (2 * (s : ℝ) + (k : ℝ) - Δ) *
              (p : ℝ) ^ (((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) := by
            rw [Real.div_rpow hP_pos.le hp_pos.le, ← Real.rpow_natCast (p : ℝ),
              ← Real.rpow_natCast (P : ℝ)]
            have hp_comb : (p : ℝ) ^ ((2 * s + k * (k - 1) / 2 : ℕ) : ℝ) /
                (p : ℝ) ^ (2 * (s : ℝ) - Δ) = (p : ℝ) ^ (((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) := by
              rw [← Real.rpow_sub hp_pos]; congr 1; push_cast; ring
            have hP_comb : (P : ℝ) ^ (k : ℝ) * (P : ℝ) ^ (2 * (s : ℝ) - Δ) =
                (P : ℝ) ^ (2 * (s : ℝ) + (k : ℝ) - Δ) := by
              rw [← Real.rpow_add hP_pos]; congr 1; ring
            calc (p : ℝ) ^ ((2 * s + k * (k - 1) / 2 : ℕ) : ℝ) * (P : ℝ) ^ (k : ℝ) *
                  ((P : ℝ) ^ (2 * (s : ℝ) - Δ) / (p : ℝ) ^ (2 * (s : ℝ) - Δ))
                = ((P : ℝ) ^ (k : ℝ) * (P : ℝ) ^ (2 * (s : ℝ) - Δ)) *
                  ((p : ℝ) ^ ((2 * s + k * (k - 1) / 2 : ℕ) : ℝ) / (p : ℝ) ^ (2 * (s : ℝ) - Δ)) := by ring
              _ = (P : ℝ) ^ (2 * (s : ℝ) + (k : ℝ) - Δ) *
                  (p : ℝ) ^ (((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) := by rw [hP_comb, hp_comb]
          have hhalf_k : ((k * (k - 1) / 2 : ℕ) : ℝ) = ((k : ℝ) * ((k : ℝ) - 1)) / 2 := by
            have heven : 2 ∣ k * (k - 1) := by
              rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
              · exact ⟨m * (m + m - 1), by ring⟩
              · refine ⟨(2 * m + 1) * m, ?_⟩
                have : 2 * m + 1 - 1 = 2 * m := by omega
                rw [this]; ring
            have hnat := Nat.div_mul_cancel heven
            have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) * 2 = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
            have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            rw [Nat.cast_mul, hsub] at hcast
            linarith only [hcast]
          have hexp_p_nn : 0 ≤ ((k * (k - 1) / 2 : ℕ) : ℝ) + Δ :=
            add_nonneg (Nat.cast_nonneg _) hΔ_bnd.1
          have hexp_p_le : ((k * (k - 1) / 2 : ℕ) : ℝ) + Δ ≤ (k : ℝ) ^ 2 := by
            rw [hhalf_k]
            have hΔ_le : Δ ≤ ((k : ℝ) * ((k : ℝ) + 1)) / 2 := by
              have h := hΔ_bnd.2; push_cast at h; exact h
            have hid : (k : ℝ) * ((k : ℝ) - 1) / 2 + (k : ℝ) * ((k : ℝ) + 1) / 2 = (k : ℝ) ^ 2 := by ring
            linarith only [hΔ_le, hid]
          have hp_pow_le : (p : ℝ) ^ (((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) ≤
              (2 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ ((((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) / (k : ℝ)) := by
            calc (p : ℝ) ^ (((k * (k - 1) / 2 : ℕ) : ℝ) + Δ)
                ≤ (2 * (P : ℝ) ^ (1 / (k : ℝ))) ^ (((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) :=
                  Real.rpow_le_rpow hp_pos.le hp_le_rpow hexp_p_nn
              _ = (2 : ℝ) ^ (((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) *
                    ((P : ℝ) ^ (1 / (k : ℝ))) ^ (((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) :=
                  Real.mul_rpow (by norm_num) (Real.rpow_nonneg hP_pos.le _)
              _ ≤ (2 : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) *
                    (P : ℝ) ^ ((((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) / (k : ℝ)) := by
                  rw [← Real.rpow_mul hP_pos.le, one_div_mul_eq_div]
                  exact mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hexp_p_le))
                    (Real.rpow_nonneg hP_pos.le _)
              _ = (2 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ ((((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) / (k : ℝ)) := by
                  rw [Real.rpow_natCast]
          have hP_exp_eq : (2 * (s : ℝ) + (k : ℝ) - Δ) + ((((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) / (k : ℝ)) =
              2 * (s' : ℝ) - Δ' := by
            have hrecΔ := karatsubaDelta_succ (by omega : 1 ≤ k) r
            dsimp only [Δ, Δ', s'] at hrecΔ ⊢
            rw [hhalf_k]
            push_cast at hrecΔ ⊢
            field_simp [hk_pos.ne'] at hrecΔ ⊢
            linarith
          have hcoeff_le : 2 * 3 * ((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2)) ≤
              (1 / 2 : ℝ) * (2 * (k : ℝ)) ^ (20 * k ^ 2) := by
            have hch : (s'.choose k : ℝ) ≤ (9 * (k : ℝ) ^ 2) ^ k := by
              have h1 : s'.choose k ≤ s' ^ k := nat_choose_le_pow s' k
              have h2 : s' ^ k ≤ (9 * k ^ 2) ^ k := Nat.pow_le_pow_left hs'_le k
              exact_mod_cast h1.trans h2
            have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast nat_factorial_le_pow k
            have h9k2 : 9 * (k : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 4 := by
              have h16 : (2 * (k : ℝ)) ^ 4 = 16 * (k : ℝ) ^ 4 := by ring
              have h1k2 : 1 ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
              have h4k : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
                have : (k : ℝ) ^ 4 = (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
                nlinarith only [h1k2, this]
              linarith only [h16, h4k, h1k2]
            have hch2 : (s'.choose k : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ (8 * k) := by
              calc (s'.choose k : ℝ) ^ 2 ≤ ((9 * (k : ℝ) ^ 2) ^ k) ^ 2 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) hch 2
                _ ≤ (((2 * (k : ℝ)) ^ 4) ^ k) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h9k2 k) 2
                _ = (2 * (k : ℝ)) ^ (8 * k) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
            have hfac2 : (k.factorial : ℝ) ≤ (2 * (k : ℝ)) ^ k :=
              hfac.trans (pow_le_pow_left₀ hk_pos.le (by linarith only [hk_pos]) k)
            have h2pow : (2 : ℝ) ^ (k ^ 2) ≤ (2 * (k : ℝ)) ^ (k ^ 2) :=
              pow_le_pow_left₀ (by norm_num) (by linarith only [hkR]) _
            have h12 : (12 : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by nlinarith only [h2k_ge4]
            have hprod3 : (s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2) ≤
                (2 * (k : ℝ)) ^ (8 * k) * (2 * (k : ℝ)) ^ k * (2 * (k : ℝ)) ^ (k ^ 2) :=
              mul_le_mul (mul_le_mul hch2 hfac2 (by positivity) (by positivity)) h2pow (by positivity) (by positivity)
            calc 2 * 3 * ((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2))
                = (1 / 2 : ℝ) * (12 * ((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2))) := by ring
              _ ≤ (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ 2 * ((2 * (k : ℝ)) ^ (8 * k) * (2 * (k : ℝ)) ^ k * (2 * (k : ℝ)) ^ (k ^ 2))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h12 hprod3 (by positivity) (by positivity)) (by norm_num)
              _ = (1 / 2 : ℝ) * (2 * (k : ℝ)) ^ (2 + 8 * k + k + k ^ 2) := by
                  rw [← pow_add, ← pow_add, ← pow_add]; congr 2; ring
              _ ≤ (1 / 2 : ℝ) * (2 * (k : ℝ)) ^ (20 * k ^ 2) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2k_ge1 (by nlinarith only [hk])) (by norm_num)
          have hC_step : (2 * (k : ℝ)) ^ (20 * k ^ 2) * karatsubaConst k r = karatsubaConst k (r + 1) := by
            unfold karatsubaConst; rw [← pow_add]; congr 1; ring
          have hCr_nn : 0 ≤ karatsubaConst k r := by unfold karatsubaConst; positivity
          have hJQ_comb : (vmvtCount s k Q : ℝ) ≤
              karatsubaConst k r * (3 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ)) :=
            hJQ.trans (mul_le_mul_of_nonneg_left hQpow hCr_nn)
          have hpre_nn : 0 ≤ 2 * ((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) *
              (p : ℝ) ^ (2 * s + k * (k - 1) / 2) * (P : ℝ) ^ k) := by positivity
          calc 2 * (((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) * (p : ℝ) ^ (2 * s + k * (k - 1) / 2) *
                (P : ℝ) ^ k * (vmvtCount s k Q : ℝ)))
              = (2 * ((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) * (p : ℝ) ^ (2 * s + k * (k - 1) / 2) *
                (P : ℝ) ^ k)) * (vmvtCount s k Q : ℝ) := by ring
            _ ≤ (2 * ((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) * (p : ℝ) ^ (2 * s + k * (k - 1) / 2) *
                (P : ℝ) ^ k)) * (karatsubaConst k r * (3 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ))) :=
                mul_le_mul_of_nonneg_left hJQ_comb hpre_nn
            _ = (2 * 3 * ((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ))) * karatsubaConst k r *
                ((p : ℝ) ^ (2 * s + k * (k - 1) / 2) * (P : ℝ) ^ k * ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ)) := by ring
            _ = (2 * 3 * ((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ))) * karatsubaConst k r *
                ((P : ℝ) ^ (2 * (s : ℝ) + (k : ℝ) - Δ) * (p : ℝ) ^ (((k * (k - 1) / 2 : ℕ) : ℝ) + Δ)) := by
                rw [hdiv_p]
            _ ≤ (2 * 3 * ((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ))) * karatsubaConst k r *
                ((P : ℝ) ^ (2 * (s : ℝ) + (k : ℝ) - Δ) *
                  ((2 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ ((((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) / (k : ℝ)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp_pow_le (Real.rpow_nonneg hP_pos.le _)) (by positivity)
            _ = (2 * 3 * ((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2))) * karatsubaConst k r *
                ((P : ℝ) ^ (2 * (s : ℝ) + (k : ℝ) - Δ) *
                  (P : ℝ) ^ ((((k * (k - 1) / 2 : ℕ) : ℝ) + Δ) / (k : ℝ))) := by ring
            _ = (2 * 3 * ((s'.choose k : ℝ) ^ 2 * (k.factorial : ℝ) * (2 : ℝ) ^ (k ^ 2))) * karatsubaConst k r *
                (P : ℝ) ^ (2 * (s' : ℝ) - Δ') := by rw [← Real.rpow_add hP_pos, hP_exp_eq]
            _ ≤ ((1 / 2 : ℝ) * (2 * (k : ℝ)) ^ (20 * k ^ 2)) * karatsubaConst k r *
                (P : ℝ) ^ (2 * (s' : ℝ) - Δ') :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoeff_le hCr_nn) (Real.rpow_nonneg hP_pos.le _)
            _ = (1 / 2 : ℝ) * (karatsubaConst k (r + 1) * (P : ℝ) ^ (2 * (s' : ℝ) - Δ')) := by
                rw [← hC_step]; ring
        -- Bound Term 2 (irregular part) ≤ (1/2) * karatsubaConst k (r+1) * P^(2 s' - Δ')
        have hterm2 : 2 * ((s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s') * (p : ℝ) ^ (2 * k - 2) *
            (vmvtCount s' k Q : ℝ)) ≤
            (1 / 2 : ℝ) * (karatsubaConst k (r + 1) * (P : ℝ) ^ (2 * (s' : ℝ) - Δ')) := by
          have hJQ' := ihP Q hQ_lt hQ_pos
          have hQpow' : (Q : ℝ) ^ (2 * (s' : ℝ) - Δ') ≤ 3 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s' : ℝ) - Δ') := by
            have hexp_nn : 0 ≤ 2 * (s' : ℝ) - Δ' := by
              have hs'R : (k : ℝ) ^ 2 ≤ (s' : ℝ) := by exact_mod_cast (hs_ge.trans (Nat.le_add_right s k))
              linarith only [hs'R, hΔ'_le_k2]
            calc (Q : ℝ) ^ (2 * (s' : ℝ) - Δ')
                ≤ (((P : ℝ) / (p : ℝ)) * (1 + (p : ℝ) / (P : ℝ))) ^ (2 * (s' : ℝ) - Δ') :=
                  Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_le hexp_nn
              _ = ((P : ℝ) / (p : ℝ)) ^ (2 * (s' : ℝ) - Δ') *
                    (1 + (p : ℝ) / (P : ℝ)) ^ (2 * (s' : ℝ) - Δ') :=
                  Real.mul_rpow (by positivity) (by positivity)
              _ ≤ ((P : ℝ) / (p : ℝ)) ^ (2 * (s' : ℝ) - Δ') * 3 :=
                  mul_le_mul_of_nonneg_left h1pP_s' (Real.rpow_nonneg (by positivity) _)
              _ = 3 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s' : ℝ) - Δ') := mul_comm _ _
          have hp_exp_ge : ((k ^ 2 : ℕ) : ℝ) ≤ (2 * (s' : ℝ) - Δ') - ((2 * k - 2 : ℕ) : ℝ) := by
            have hs'R : (k : ℝ) ^ 2 + (k : ℝ) ≤ (s' : ℝ) := by
              have : k ^ 2 + k ≤ s' := by dsimp only [s', s]; nlinarith only [hk]
              exact_mod_cast this
            have h2k2 : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
            rw [h2k2]; push_cast; linarith only [hs'R, hΔ'_le_k2]
          have hp_kill : 6 * (s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s') *
              ((p : ℝ) ^ (2 * k - 2) / (p : ℝ) ^ (2 * (s' : ℝ) - Δ')) ≤ 1 / 2 := by
            have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.pos
            have hp_rat : (p : ℝ) ^ (2 * k - 2) / (p : ℝ) ^ (2 * (s' : ℝ) - Δ') ≤ 1 / (p : ℝ) ^ (k ^ 2) := by
              rw [← Real.rpow_natCast (p : ℝ) (2 * k - 2), ← Real.rpow_sub hp_pos,
                ← Real.rpow_natCast (p : ℝ) (k ^ 2), one_div, ← Real.rpow_neg hp_pos.le]
              exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith only [hp_exp_ge])
            have hnum_le : 12 * (s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s') ≤ (p : ℝ) ^ (k ^ 2) := by
              have hs'R : (s' : ℝ) ≤ 9 * (k : ℝ) ^ 2 := by exact_mod_cast hs'_le
              have h12s : 12 * (s' : ℝ) ^ 2 ≤ (4 : ℝ) ^ (k ^ 2) * (2 * (k : ℝ)) ^ (2 * k ^ 2) := by
                have h1 : 12 * (s' : ℝ) ^ 2 ≤ 972 * (k : ℝ) ^ 4 := by
                  have hnn : 0 ≤ (s' : ℝ) := Nat.cast_nonneg s'
                  nlinarith only [hs'R, hnn]
                have h4k2 : (4 : ℝ) ^ 4 ≤ (4 : ℝ) ^ (k ^ 2) :=
                  pow_le_pow_right₀ (by norm_num) (by nlinarith only [hk])
                have h2k4 : (2 * (k : ℝ)) ^ 4 ≤ (2 * (k : ℝ)) ^ (2 * k ^ 2) :=
                  pow_le_pow_right₀ h2k_ge1 (by nlinarith only [hk])
                have h972 : 972 * (k : ℝ) ^ 4 ≤ (4 : ℝ) ^ 4 * (2 * (k : ℝ)) ^ 4 := by
                  have hid : (4 : ℝ) ^ 4 * (2 * (k : ℝ)) ^ 4 = 4096 * (k : ℝ) ^ 4 := by ring
                  have hnn4 : 0 ≤ (k : ℝ) ^ 4 := pow_nonneg hk_pos.le 4
                  linarith only [hid, hnn4]
                exact h1.trans (h972.trans (mul_le_mul h4k2 h2k4 (by positivity) (by positivity)))
              have hk2s : (k : ℝ) ^ (2 * s') ≤ (2 * (k : ℝ)) ^ (18 * k ^ 2) := by
                calc (k : ℝ) ^ (2 * s') ≤ (2 * (k : ℝ)) ^ (2 * s') :=
                      pow_le_pow_left₀ hk_pos.le (by linarith only [hk_pos]) _
                  _ ≤ (2 * (k : ℝ)) ^ (18 * k ^ 2) :=
                      pow_le_pow_right₀ h2k_ge1 (by omega)
              have hp_geR : 4 * (2 * (k : ℝ)) ^ 20 ≤ (p : ℝ) := by exact_mod_cast hp_ge
              calc 12 * (s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s')
                  ≤ ((4 : ℝ) ^ (k ^ 2) * (2 * (k : ℝ)) ^ (2 * k ^ 2)) * (2 * (k : ℝ)) ^ (18 * k ^ 2) :=
                    mul_le_mul h12s hk2s (by positivity) (by positivity)
                _ = (4 * (2 * (k : ℝ)) ^ 20) ^ (k ^ 2) := by
                    rw [mul_assoc, ← pow_add, show 2 * k ^ 2 + 18 * k ^ 2 = 20 * k ^ 2 by ring,
                      pow_mul, ← mul_pow]
                _ ≤ (p : ℝ) ^ (k ^ 2) := pow_le_pow_left₀ (by positivity) hp_geR _
            calc 6 * (s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s') *
                  ((p : ℝ) ^ (2 * k - 2) / (p : ℝ) ^ (2 * (s' : ℝ) - Δ'))
                ≤ 6 * (s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s') * (1 / (p : ℝ) ^ (k ^ 2)) :=
                  mul_le_mul_of_nonneg_left hp_rat (by positivity)
              _ ≤ 1 / 2 := by
                  rw [mul_one_div, div_le_div_iff₀ (pow_pos hp_pos _) (by norm_num)]
                  linarith only [hnum_le]
          have hCr1_nn : 0 ≤ karatsubaConst k (r + 1) := by unfold karatsubaConst; positivity
          have hJQ'_comb : (vmvtCount s' k Q : ℝ) ≤
              karatsubaConst k (r + 1) * (3 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s' : ℝ) - Δ')) :=
            hJQ'.trans (mul_le_mul_of_nonneg_left hQpow' hCr1_nn)
          have hpre2_nn : 0 ≤ 2 * ((s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s') * (p : ℝ) ^ (2 * k - 2)) := by positivity
          calc 2 * ((s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s') * (p : ℝ) ^ (2 * k - 2) * (vmvtCount s' k Q : ℝ))
              = (2 * ((s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s') * (p : ℝ) ^ (2 * k - 2))) * (vmvtCount s' k Q : ℝ) := by ring
            _ ≤ (2 * ((s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s') * (p : ℝ) ^ (2 * k - 2))) *
                  (karatsubaConst k (r + 1) * (3 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s' : ℝ) - Δ'))) :=
                mul_le_mul_of_nonneg_left hJQ'_comb hpre2_nn
            _ = (6 * (s' : ℝ) ^ 2 * (k : ℝ) ^ (2 * s') *
                  ((p : ℝ) ^ (2 * k - 2) / (p : ℝ) ^ (2 * (s' : ℝ) - Δ'))) *
                (karatsubaConst k (r + 1) * (P : ℝ) ^ (2 * (s' : ℝ) - Δ')) := by
                rw [Real.div_rpow hP_pos.le hp_pos.le]; ring
            _ ≤ (1 / 2 : ℝ) * (karatsubaConst k (r + 1) * (P : ℝ) ^ (2 * (s' : ℝ) - Δ')) :=
                mul_le_mul_of_nonneg_right hp_kill (mul_nonneg hCr1_nn (Real.rpow_nonneg hP_pos.le _))
        exact hrec.trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- **Specialized Karatsuba VMVT at `r = 8 * k` (`s = 9 * k^2`):**
For every `k ≥ 2` and `P ≥ 1`:
1. `J_{9 k^2, k}(P) ≤ (2k)^(360 k^3) * P^(18 k^2 - k(k+1)/2 + k^2 / 2048)`,
2. `((2k)^(360 k^3))^(1 / (2 * (9 k^2)^2)) ≤ 2^8` (an absolute constant independent of `k`!). -/
theorem vmvt_karatsuba_8k {k : ℕ} (hk : 2 ≤ k) {P : ℕ} (hP : 1 ≤ P) :
    (vmvtCount (9 * k ^ 2) k P : ℝ) ≤
      (2 * (k : ℝ)) ^ (360 * k ^ 3) *
        (P : ℝ) ^ ((18 * (k : ℝ) ^ 2) - ((k * (k + 1) : ℕ) : ℝ) / 2 + (k : ℝ) ^ 2 / 2048) := by
  have hmain := vmvt_karatsuba hk (8 * k) le_rfl P hP
  have hs_eq : k ^ 2 + 8 * k * k = 9 * k ^ 2 := by ring
  rw [hs_eq] at hmain
  have hC_eq : karatsubaConst k (8 * k) = (2 * (k : ℝ)) ^ (360 * k ^ 3) := by
    unfold karatsubaConst; congr 1; ring
  rw [hC_eq] at hmain
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1k_le : (1 - 1 / (k : ℝ)) ^ (8 * k) ≤ 1 / 2048 := by
    have h1 : 1 - 1 / (k : ℝ) ≤ Real.exp (-1 / (k : ℝ)) := by
      have h := Real.add_one_le_exp (-1 / (k : ℝ))
      have heq : 1 - 1 / (k : ℝ) = -1 / (k : ℝ) + 1 := by ring
      linarith
    have h1_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast (by omega : 1 ≤ k))
      linarith
    have hpow : (1 - 1 / (k : ℝ)) ^ (8 * k) ≤ Real.exp (-8) := by
      calc (1 - 1 / (k : ℝ)) ^ (8 * k)
          ≤ (Real.exp (-1 / (k : ℝ))) ^ (8 * k) := pow_le_pow_left₀ h1_nn h1 (8 * k)
        _ = Real.exp (((8 * k : ℕ) : ℝ) * (-1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-8) := by congr 1; push_cast; field_simp [hk_pos.ne']
    have he8 : (2048 : ℝ) ≤ Real.exp 8 := by
      have h1e := Real.exp_one_gt_d9
      have h2e : (7.3 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      have h4e : (53 : ℝ) ≤ Real.exp 4 := by
        rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
      rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]; nlinarith
    calc (1 - 1 / (k : ℝ)) ^ (8 * k) ≤ Real.exp (-8) := hpow
      _ = (Real.exp 8)⁻¹ := Real.exp_neg 8
      _ ≤ (2048 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he8
      _ = 1 / 2048 := (one_div (2048 : ℝ)).symm
  have hΔ_ge : ((k * (k + 1) : ℕ) : ℝ) / 2 - (k : ℝ) ^ 2 / 2048 ≤ karatsubaDelta k (8 * k) := by
    unfold karatsubaDelta
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_le : ((k * (k + 1) : ℕ) : ℝ) / 2 ≤ (k : ℝ) ^ 2 := by
      push_cast
      nlinarith only [hkR]
    nlinarith only [h1k_le, hk_le, show (0 : ℝ) ≤ ((k * (k + 1) : ℕ) : ℝ) / 2 by positivity]
  have hexp_le : 2 * ((9 * k ^ 2 : ℕ) : ℝ) - karatsubaDelta k (8 * k) ≤
      18 * (k : ℝ) ^ 2 - ((k * (k + 1) : ℕ) : ℝ) / 2 + (k : ℝ) ^ 2 / 2048 := by
    have h9 : 2 * ((9 * k ^ 2 : ℕ) : ℝ) = 18 * (k : ℝ) ^ 2 := by push_cast; ring
    linarith
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP) hexp_le) (by positivity))

/-- Absolute constant bound on the `2 s^2`-th root of Karatsuba's prefactor at `s = 9 k^2`:
`((2k)^(360 k^3))^(1 / (2 * (9 k^2)^2)) ≤ 2^8` for all `k ≥ 2`. -/
lemma karatsuba_const_root_le {k : ℕ} (hk : 2 ≤ k) :
    ((2 * (k : ℝ)) ^ (360 * k ^ 3)) ^ (1 / (2 * (9 * (k : ℝ) ^ 2) ^ 2)) ≤ (2 : ℝ) ^ 8 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h2k_pos : 0 < 2 * (k : ℝ) := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul h2k_pos.le, Real.rpow_def_of_pos h2k_pos]
  have hlog : Real.log (2 * (k : ℝ)) ≤ 2 * (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos h2k_pos]
  have hexp : Real.log (2 * (k : ℝ)) * (((360 * k ^ 3 : ℕ) : ℝ) * (1 / (2 * (9 * (k : ℝ) ^ 2) ^ 2))) ≤ 5 := by
    have hrat : ((360 * k ^ 3 : ℕ) : ℝ) * (1 / (2 * (9 * (k : ℝ) ^ 2) ^ 2)) = 20 / (9 * (k : ℝ)) := by
      push_cast; field_simp [hk_pos.ne']; ring
    rw [hrat]
    calc Real.log (2 * (k : ℝ)) * (20 / (9 * (k : ℝ)))
        ≤ (2 * (k : ℝ)) * (20 / (9 * (k : ℝ))) := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = 40 / 9 := by field_simp [hk_pos.ne']; ring
      _ ≤ 5 := by norm_num
  have he5 : Real.exp 5 ≤ (2 : ℝ) ^ 8 := by
    have h1e := Real.exp_one_lt_d9
    have h2e : Real.exp 2 ≤ 7.4 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have h4e : Real.exp 4 ≤ 55 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 2]
    rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 4]
  exact (Real.exp_le_exp.mpr hexp).trans he5

/-- Non-vacuity witness for `KaratsubaVMVT`. -/
example :
    (vmvtCount (9 * 2 ^ 2) 2 1 : ℝ) ≤
      (2 * (2 : ℝ)) ^ (360 * 2 ^ 3) *
        (1 : ℝ) ^ ((18 * (2 : ℝ) ^ 2) - ((2 * (2 + 1) : ℕ) : ℝ) / 2 + (2 : ℝ) ^ 2 / 2048) :=
  vmvt_karatsuba_8k (by norm_num) le_rfl

end BallotBessel.NonPretentious
