/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteTrace.AsymptoticHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §13.3 Asymptotics (Part 1): Floor/Log Utilities, Density & Unlit Discharges

Proves universal `⌊K^α⌋₊` / log-to-exp utilities and discharges:
- `pilatte_density_dom_bound`: discharges `pilatte_lemma_13_2_H0_third` (`|I \ Y_L| ≤ H₀^(-1/3) N`);
- `pilatte_unlit_factor_le_one`: discharges `pilatte_lemma_8_7` (`E_SLUr ≤ N` when `U.card > U_cut`).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open scoped BigOperators
open Finset Real BallotBessel.PilatteWalks

noncomputable section

/-! ### 1. Universal Floor-of-`K^α` and Log-to-Exp Helpers -/

lemma pilatte_floor_K_rpow_bounds {ε₁ : ℝ} {H : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hbig : 4 ≤ (Real.log (H : ℝ)) ^ α) :
    (Real.log (H : ℝ)) ^ α / 4 ≤ (⌊((pilatteK H : ℝ) ^ α)⌋₊ : ℝ) ∧
    (⌊((pilatteK H : ℝ) ^ α)⌋₊ : ℝ) ≤ (Real.log (H : ℝ)) ^ α := by
  have hX_pos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le (by positivity) (pilatte_X_pos hε hε_le hH)
  have hK := pilatte_K_bounds hε hε_le hH
  have hK_nn : 0 ≤ (pilatteK H : ℝ) := Nat.cast_nonneg _
  have h2α : (2 : ℝ) ^ α ≤ 2 := by
    calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 2 := Real.rpow_one 2
  have hloK : (Real.log (H : ℝ)) ^ α / 2 ≤ (pilatteK H : ℝ) ^ α := by
    calc (Real.log (H : ℝ)) ^ α / 2
        ≤ (Real.log (H : ℝ)) ^ α / (2 : ℝ) ^ α :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le α) (by positivity) h2α
      _ = (Real.log (H : ℝ) / 2) ^ α := (Real.div_rpow hX_pos.le (by norm_num) α).symm
      _ ≤ (pilatteK H : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hK.2.2.1 hα0
  have hhiK : (pilatteK H : ℝ) ^ α ≤ (Real.log (H : ℝ)) ^ α :=
    Real.rpow_le_rpow hK_nn hK.2.1 hα0
  constructor
  · have hf := Nat.lt_floor_add_one ((pilatteK H : ℝ) ^ α)
    linarith
  · exact le_trans (Nat.floor_le (Real.rpow_nonneg hK_nn α)) hhiK

lemma pilatte_X_rpow_ge_of_eps {ε₁ : ℝ} {H : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    {α : ℝ} (hα : ε₁ / 2 ≤ α) :
    (10 : ℝ) ^ 20 ≤ (Real.log (H : ℝ)) ^ α := by
  have hX1 : 1 ≤ Real.log (H : ℝ) := le_trans (by norm_num) (pilatte_X_pos hε hε_le hH)
  exact le_trans (pilatte_X_rpow_eps_half_ge hε hε_le hH) (Real.rpow_le_rpow_of_exponent_le hX1 hα)

lemma pilatte_log_le_mul_X_eps {ε₁ : ℝ} {H : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    {x : ℝ} (hx : 0 < x) (hxc : x ≤ (Real.log (H : ℝ)) ^ (2 : ℝ)) :
    Real.log x ≤ 2 * (Real.log (H : ℝ)) ^ (ε₁ / 2) := by
  have hX_pos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le (by positivity) (pilatte_X_pos hε hε_le hH)
  calc Real.log x ≤ Real.log ((Real.log (H : ℝ)) ^ (2 : ℝ)) := Real.log_le_log hx hxc
    _ = 2 * Real.log (Real.log (H : ℝ)) := by rw [Real.log_rpow hX_pos]
    _ ≤ 2 * (Real.log (H : ℝ)) ^ (ε₁ / 2) := by linarith [pilatte_logX_le_rpow_eps_half hε hε_le hH]

lemma pow_le_exp_of_log_le {a : ℝ} (ha : 0 < a) {n : ℕ} {B : ℝ}
    (h : (n : ℝ) * Real.log a ≤ B) : a ^ n ≤ Real.exp B := by
  have h1 : a ^ n = Real.exp ((n : ℝ) * Real.log a) := by
    rw [← Real.exp_log ha, ← Real.exp_nat_mul]; congr 1; rw [Real.log_exp]
  rw [h1]; exact Real.exp_le_exp.mpr h

lemma le_exp_of_pos_log {a B : ℝ} (ha : 0 < a) (h : Real.log a ≤ B) : a ≤ Real.exp B := by
  rw [← Real.exp_log ha]; exact Real.exp_le_exp.mpr h

lemma mul_rpow_le_of_gap {x a b c : ℝ} (hx : 0 < x) (hc : c ≤ x ^ b) :
    c * x ^ a ≤ x ^ (a + b) := by
  rw [Real.rpow_add hx, mul_comm]; exact mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hx.le a)

lemma pilatte_H0_ge_one {ε₁ : ℝ} {H : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ)) :
    1 ≤ pilatteH0 ε₁ H ∧ 1 ≤ (H : ℝ) ∧ ((2 * pilatteK H : ℕ) : ℝ) < pilatteH0 ε₁ H ∧
    (pilatteL ε₁ H : ℝ) < pilatteH0 ε₁ H := by
  have hX := pilatte_X_pos hε hε_le hH
  have hX_pos : 0 < Real.log (H : ℝ) := by positivity
  have hX1 : 1 ≤ Real.log (H : ℝ) := by linarith
  have hH0_def : pilatteH0 ε₁ H = Real.exp ((Real.log (H : ℝ)) ^ (1 - ε₁)) := rfl
  have hH0_1 : 1 ≤ pilatteH0 ε₁ H := by rw [hH0_def]; exact Real.one_le_exp (by positivity)
  have hH_1 : 1 ≤ (H : ℝ) := le_trans (Real.one_le_exp (by positivity)) hH
  have h2K_lt : ((2 * pilatteK H : ℕ) : ℝ) < pilatteH0 ε₁ H := by
    have hK := (pilatte_K_bounds hε hε_le hH).2.1
    have h1 : Real.log (2 * Real.log (H : ℝ)) < (Real.log (H : ℝ)) ^ (1 - ε₁) := by
      have hle : 2 * Real.log (H : ℝ) ≤ (Real.log (H : ℝ)) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith only [hX]
      have hlg := pilatte_log_le_mul_X_eps hε hε_le hH (by positivity) hle
      have hgap : (10 : ℝ) ^ 20 ≤ (Real.log (H : ℝ)) ^ (1 - 3 * ε₁ / 2) :=
        pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith)
      have hmul : (Real.log (H : ℝ)) ^ (1 - ε₁) =
          (Real.log (H : ℝ)) ^ (ε₁ / 2) * (Real.log (H : ℝ)) ^ (1 - 3 * ε₁ / 2) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      have heps_pos : 0 < (Real.log (H : ℝ)) ^ (ε₁ / 2) := by positivity
      nlinarith
    have h2 : ((2 * pilatteK H : ℕ) : ℝ) ≤ 2 * Real.log (H : ℝ) := by push_cast; linarith
    have h3 : 2 * Real.log (H : ℝ) < pilatteH0 ε₁ H := by
      rw [hH0_def, ← Real.exp_log (by positivity : 0 < 2 * Real.log (H : ℝ))]
      exact Real.exp_lt_exp.mpr h1
    linarith
  have hL_lt : (pilatteL ε₁ H : ℝ) < pilatteH0 ε₁ H := by
    have hL_hi : (pilatteL ε₁ H : ℝ) ≤ (Real.log (H : ℝ)) ^ (1 - 10 * ε₁) :=
      (pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
        (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - 10 * ε₁)))).2
    have h1 : (Real.log (H : ℝ)) ^ (1 - 10 * ε₁) ≤ Real.log (H : ℝ) := by
      calc (Real.log (H : ℝ)) ^ (1 - 10 * ε₁) ≤ (Real.log (H : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = Real.log (H : ℝ) := Real.rpow_one _
    have h2 : Real.log (H : ℝ) < pilatteH0 ε₁ H := by
      have hK := (pilatte_K_bounds hε hε_le hH).2.2.1
      have : Real.log (H : ℝ) ≤ ((2 * pilatteK H : ℕ) : ℝ) := by push_cast; linarith
      linarith
    linarith
  exact ⟨hH0_1, hH_1, h2K_lt, hL_lt⟩

/-! ### 2. Discharge (1): Typical Set `Y_L` Density (`pilatte_lemma_13_2_H0_third`) -/

theorem pilatte_density_dom_bound {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') (hJ'le : J' ≤ J) :
    2 * (∑ ℓ ∈ Finset.Ioc 2 (pilatteL ε₁ H),
        (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
          (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) *
          (max 1 (pilatteVMax ε₁ H J)) ^ (ℓ * J')) * (2 + Real.log (H : ℝ)) ≤
      (pilatteH0 ε₁ H) ^ (2 / 3 : ℝ) := by
  set X := Real.log (H : ℝ)
  set L := pilatteL ε₁ H
  set V := pilatteVMax ε₁ H J
  have hX : (10 : ℝ) ^ 20 ≤ X := pilatte_X_pos hε hε_le hH
  have hX_pos : 0 < X := by positivity
  have hX1 : 1 ≤ X := by linarith
  have hV : 1 ≤ V ∧ V ≤ Real.log X ∧ V ≤ X ^ (ε₁ / 2) := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV_nn : 0 ≤ V := by linarith [hV.1]
  have hmaxV : max 1 V = V := max_eq_right hV.1
  rw [hmaxV]
  have hJ'_le : (J' : ℝ) ≤ X ^ (ε₁ / 2) := pilatte_J'_le_rpow hε hε_le hH hJ hJ'le
  have hL_bd := pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
    (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - 10 * ε₁)))
  have hL_hi : (L : ℝ) ≤ X ^ (1 - 10 * ε₁) := hL_bd.2
  have hLJ'_le : ((L * J' : ℕ) : ℝ) ≤ X ^ (1 - 19 * ε₁ / 2) := by
    push_cast
    calc (L : ℝ) * (J' : ℝ) ≤ X ^ (1 - 10 * ε₁) * X ^ (ε₁ / 2) :=
          mul_le_mul hL_hi hJ'_le (Nat.cast_nonneg _) (by positivity)
      _ = X ^ (1 - 19 * ε₁ / 2) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hLJ'_le_X : ((L * J' : ℕ) : ℝ) ≤ X := by
    calc ((L * J' : ℕ) : ℝ) ≤ X ^ (1 - 19 * ε₁ / 2) := hLJ'_le
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hlogLJ : ∀ ℓ ∈ Finset.Ioc 2 L,
      (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
        (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) * V ^ (ℓ * J') ≤
      Real.exp (6 * X ^ (1 - 9 * ε₁)) := fun ℓ hℓ => by
    have hℓ_le : (ℓ : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hℓ).2
    have hℓ_pos : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hℓ).1; omega : 1 ≤ ℓ)
    have hℓJ_le : ((ℓ * J' : ℕ) : ℝ) ≤ X ^ (1 - 19 * ε₁ / 2) :=
      le_trans (by exact_mod_cast Nat.mul_le_mul_right J' (Finset.mem_Ioc.mp hℓ).2) hLJ'_le
    have hℓJ_le_X : ((ℓ * J' : ℕ) : ℝ) ≤ X :=
      le_trans (by exact_mod_cast Nat.mul_le_mul_right J' (Finset.mem_Ioc.mp hℓ).2) hLJ'_le_X
    have hℓJ_pos : (0 : ℝ) < ((ℓ * J' : ℕ) : ℝ) := by
      have : 1 ≤ ℓ * J' := Nat.mul_pos (by have := (Finset.mem_Ioc.mp hℓ).1; omega) hJ'0
      exact_mod_cast this
    have hlogX_le : Real.log X ≤ X ^ (ε₁ / 2) := pilatte_logX_le_rpow_eps_half hε hε_le hH
    have h_mul : X ^ (1 - 19 * ε₁ / 2) * X ^ (ε₁ / 2) = X ^ (1 - 9 * ε₁) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    have h1 : (2 : ℝ) ^ ℓ ≤ Real.exp (X ^ (1 - 9 * ε₁)) := by
      refine pow_le_exp_of_log_le (by norm_num) ?_
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : (ℓ : ℝ) ≤ X ^ (1 - 9 * ε₁) := le_trans hℓ_le (le_trans hL_hi (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)))
      nlinarith
    have h2 : ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') ≤ Real.exp (X ^ (1 - 9 * ε₁)) := by
      refine pow_le_exp_of_log_le hℓJ_pos ?_
      have hl : Real.log ((ℓ * J' : ℕ) : ℝ) ≤ X ^ (ε₁ / 2) :=
        le_trans (Real.log_le_log hℓJ_pos hℓJ_le_X) hlogX_le
      calc ((ℓ * J' : ℕ) : ℝ) * Real.log ((ℓ * J' : ℕ) : ℝ)
          ≤ X ^ (1 - 19 * ε₁ / 2) * X ^ (ε₁ / 2) := mul_le_mul hℓJ_le hl (Real.log_nonneg (by
            have : 1 ≤ ℓ * J' := Nat.mul_pos (by have := (Finset.mem_Ioc.mp hℓ).1; omega) hJ'0
            exact_mod_cast this)) (by positivity)
        _ = X ^ (1 - 9 * ε₁) := h_mul
    have h3 : ((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2 ≤ Real.exp (X ^ (1 - 9 * ε₁)) := by
      have hℓ1 : ((ℓ + 1 : ℕ) : ℝ) ≤ X ^ (2 : ℝ) := by
        push_cast; rw [Real.rpow_two]
        have hℓX : (ℓ : ℝ) ≤ X := le_trans hℓ_le (le_trans hL_hi (by
          calc X ^ (1 - 10 * ε₁) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
            _ = X := Real.rpow_one X))
        nlinarith only [hℓX, hX]
      have h3a : ((ℓ + 1 : ℕ) : ℝ) ^ 20 ≤ Real.exp (40 * X ^ (ε₁ / 2)) :=
        pow_le_exp_of_log_le (by positivity) (by
          have hl : Real.log ((ℓ + 1 : ℕ) : ℝ) ≤ 2 * X ^ (ε₁ / 2) :=
            pilatte_log_le_mul_X_eps hε hε_le hH (by positivity) hℓ1
          rw [Nat.cast_ofNat]; linarith)
      have h3b : ((ℓ * J' : ℕ) : ℝ) ^ 2 ≤ Real.exp (2 * X ^ (ε₁ / 2)) :=
        pow_le_exp_of_log_le hℓJ_pos (by
          have hl : Real.log ((ℓ * J' : ℕ) : ℝ) ≤ X ^ (ε₁ / 2) :=
            le_trans (Real.log_le_log hℓJ_pos hℓJ_le_X) hlogX_le
          rw [Nat.cast_ofNat]; linarith)
      have h42 : 42 * X ^ (ε₁ / 2) ≤ X ^ (1 - 9 * ε₁) := by
        have hgap : (10 : ℝ) ^ 20 ≤ X ^ (1 - 19 * ε₁ / 2) :=
          pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - 19 * ε₁ / 2)
        have hmul2 : X ^ (1 - 9 * ε₁) = X ^ (ε₁ / 2) * X ^ (1 - 19 * ε₁ / 2) := by
          rw [← Real.rpow_add hX_pos]; congr 1; ring
        have hp : 0 < X ^ (ε₁ / 2) := by positivity
        nlinarith only [hgap, hmul2, hp]
      calc ((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2
          ≤ Real.exp (40 * X ^ (ε₁ / 2)) * Real.exp (2 * X ^ (ε₁ / 2)) :=
            mul_le_mul h3a h3b (by positivity) (by positivity)
        _ = Real.exp (42 * X ^ (ε₁ / 2)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (X ^ (1 - 9 * ε₁)) := Real.exp_le_exp.mpr h42
    have h4 : V ^ (ℓ * J') ≤ Real.exp (X ^ (1 - 9 * ε₁)) := by
      refine pow_le_exp_of_log_le (by linarith [hV.1]) ?_
      have hlogV : Real.log V ≤ X ^ (ε₁ / 2) :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith [hV.1])) (by linarith [hV.2.2])
      calc ((ℓ * J' : ℕ) : ℝ) * Real.log V
          ≤ X ^ (1 - 19 * ε₁ / 2) * X ^ (ε₁ / 2) := mul_le_mul hℓJ_le hlogV (Real.log_nonneg hV.1) (by positivity)
        _ = X ^ (1 - 9 * ε₁) := h_mul
    calc (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
          (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) * V ^ (ℓ * J')
        ≤ Real.exp (X ^ (1 - 9 * ε₁)) * Real.exp (X ^ (1 - 9 * ε₁)) *
          Real.exp (X ^ (1 - 9 * ε₁)) * Real.exp (X ^ (1 - 9 * ε₁)) := by
          gcongr
      _ = Real.exp (4 * X ^ (1 - 9 * ε₁)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (6 * X ^ (1 - 9 * ε₁)) := Real.exp_le_exp.mpr (by linarith [Real.rpow_pos_of_pos hX_pos (1 - 9 * ε₁)])
  have hsum_le : ∑ ℓ ∈ Finset.Ioc 2 L,
      (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
        (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) * V ^ (ℓ * J') ≤
      (L : ℝ) * Real.exp (6 * X ^ (1 - 9 * ε₁)) := by
    calc _ ≤ ∑ _ℓ ∈ Finset.Ioc 2 L, Real.exp (6 * X ^ (1 - 9 * ε₁)) := Finset.sum_le_sum hlogLJ
      _ = ((Finset.Ioc 2 L).card : ℝ) * Real.exp (6 * X ^ (1 - 9 * ε₁)) := by simp
      _ ≤ (L : ℝ) * Real.exp (6 * X ^ (1 - 9 * ε₁)) := by
          gcongr; exact_mod_cast (by simp only [Nat.card_Ioc]; omega : (Finset.Ioc 2 L).card ≤ L)
  have hpref : 2 * (L : ℝ) * (2 + X) ≤ Real.exp (X ^ (1 - 9 * ε₁)) := by
    have hL_le_X : (L : ℝ) ≤ X := le_trans hL_hi (by
      calc X ^ (1 - 10 * ε₁) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X := Real.rpow_one X)
    have hbd : 2 * (L : ℝ) * (2 + X) ≤ 4 * X ^ 2 := by nlinarith
    have h4X2 : 4 * X ^ 2 ≤ Real.exp (X ^ (1 - 9 * ε₁)) := by
      refine le_exp_of_pos_log (by positivity) ?_
      have hle : 4 * X ^ 2 ≤ X ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
      have hlg : Real.log (4 * X ^ 2) ≤ 3 * Real.log X := by
        calc Real.log (4 * X ^ 2) ≤ Real.log (X ^ (3 : ℝ)) := Real.log_le_log (by positivity) hle
          _ = 3 * Real.log X := Real.log_rpow hX_pos 3
      have hgap : (10 : ℝ) ^ 20 ≤ X ^ (1 - 19 * ε₁ / 2) :=
        pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - 19 * ε₁ / 2)
      have hmul2 : X ^ (1 - 9 * ε₁) = X ^ (ε₁ / 2) * X ^ (1 - 19 * ε₁ / 2) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      have hlogX_le : Real.log X ≤ X ^ (ε₁ / 2) := pilatte_logX_le_rpow_eps_half hε hε_le hH
      have hp : 0 < X ^ (ε₁ / 2) := by positivity
      nlinarith only [hlg, hgap, hmul2, hlogX_le, hp]
    linarith
  have hrhs : (pilatteH0 ε₁ H) ^ (2 / 3 : ℝ) = Real.exp ((2 / 3 : ℝ) * X ^ (1 - ε₁)) := by
    change (Real.exp (X ^ (1 - ε₁))) ^ (2 / 3 : ℝ) = _; rw [← Real.exp_mul]; congr 1; ring
  rw [hrhs]
  have hfinal : 7 * X ^ (1 - 9 * ε₁) ≤ (2 / 3 : ℝ) * X ^ (1 - ε₁) := by
    have hgap : (10 : ℝ) ^ 20 ≤ X ^ (8 * ε₁) :=
      pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 8 * ε₁)
    have hmul : X ^ (1 - ε₁) = X ^ (1 - 9 * ε₁) * X ^ (8 * ε₁) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hp : 0 < X ^ (1 - 9 * ε₁) := by positivity
    nlinarith only [hgap, hmul, hp]
  calc 2 * (∑ ℓ ∈ Finset.Ioc 2 L, _) * (2 + X)
      ≤ 2 * ((L : ℝ) * Real.exp (6 * X ^ (1 - 9 * ε₁))) * (2 + X) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) (by positivity)
    _ = (2 * (L : ℝ) * (2 + X)) * Real.exp (6 * X ^ (1 - 9 * ε₁)) := by ring
    _ ≤ Real.exp (X ^ (1 - 9 * ε₁)) * Real.exp (6 * X ^ (1 - 9 * ε₁)) :=
        mul_le_mul_of_nonneg_right hpref (by positivity)
    _ = Real.exp (7 * X ^ (1 - 9 * ε₁)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((2 / 3 : ℝ) * X ^ (1 - ε₁)) := Real.exp_le_exp.mpr hfinal

/-! ### 3. Discharge (2): Unlit Walk Bound (`pilatte_lemma_8_7`) -/

theorem pilatte_unlit_factor_le_one {ε₁ : ℝ} {H J J' S_card U_card : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') (hJ'le : J' ≤ J)
    (hS : S_card ≤ 2 * pilatteK H * J') (hU : pilatteUCut ε₁ H < U_card) :
    2 * (2 : ℝ) ^ S_card * (2 : ℝ) ^ (2 * pilatteK H) *
      ((2 * pilatteK H * J' : ℕ) : ℝ) ^ (2 * pilatteK H * J') *
      (max 1 (pilatteVMax ε₁ H J)) ^ (2 * pilatteK H * J') *
      (pilatteH0 ε₁ H) ^ (-(U_card : ℝ) / 2) ≤ 1 := by
  set X := Real.log (H : ℝ)
  set K := pilatteK H
  set V := pilatteVMax ε₁ H J
  have hX : (10 : ℝ) ^ 20 ≤ X := pilatte_X_pos hε hε_le hH
  have hX_pos : 0 < X := by positivity
  have hX1 : 1 ≤ X := by linarith
  have hK : X - 1 < (K : ℝ) ∧ (K : ℝ) ≤ X ∧ X / 2 ≤ (K : ℝ) ∧ 1 ≤ K := pilatte_K_bounds hε hε_le hH
  have hV : 1 ≤ V ∧ V ≤ Real.log X ∧ V ≤ X ^ (ε₁ / 2) := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV_nn : 0 ≤ V := by linarith [hV.1]
  rw [max_eq_right hV.1]
  have hJ'_le : (J' : ℝ) ≤ X ^ (ε₁ / 2) := pilatte_J'_le_rpow hε hε_le hH hJ hJ'le
  have h2KJ_le : ((2 * K * J' : ℕ) : ℝ) ≤ 2 * X ^ (1 + ε₁ / 2) := by
    push_cast
    calc 2 * (K : ℝ) * (J' : ℝ) ≤ (2 * X) * X ^ (ε₁ / 2) :=
          mul_le_mul (by linarith [hK.2.1]) hJ'_le (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (X ^ (1 : ℝ) * X ^ (ε₁ / 2)) := by rw [Real.rpow_one]; ring
      _ = 2 * X ^ (1 + ε₁ / 2) := by rw [← Real.rpow_add hX_pos]
  have h2KJ_pos : (0 : ℝ) < ((2 * K * J' : ℕ) : ℝ) := by
    have : 1 ≤ 2 * K * J' := by have := hK.2.2.2; nlinarith only [this, hJ'0]
    exact_mod_cast this
  have h2KJ_le_X2 : ((2 * K * J' : ℕ) : ℝ) ≤ X ^ (2 : ℝ) := by
    have h1 : 2 * X ^ (1 + ε₁ / 2) ≤ X ^ (2 : ℝ) := by
      have hgap : (2 : ℝ) ≤ X ^ (1 - ε₁ / 2) :=
        le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - ε₁ / 2))
      simpa [show (1 + ε₁ / 2) + (1 - ε₁ / 2) = (2 : ℝ) by ring] using
        mul_rpow_le_of_gap (a := 1 + ε₁ / 2) hX_pos hgap
    linarith
  have hlog2KJ : Real.log ((2 * K * J' : ℕ) : ℝ) ≤ 2 * X ^ (ε₁ / 2) :=
    pilatte_log_le_mul_X_eps hε hε_le hH h2KJ_pos h2KJ_le_X2
  have hmulX : X ^ (1 + ε₁ / 2) * X ^ (ε₁ / 2) = X ^ (1 + ε₁) := by
    rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hpos_le : 2 * (2 : ℝ) ^ S_card * (2 : ℝ) ^ (2 * K) *
      ((2 * K * J' : ℕ) : ℝ) ^ (2 * K * J') * V ^ (2 * K * J') ≤
      Real.exp (20 * X ^ (1 + ε₁)) := by
    have h2S : 2 * (2 : ℝ) ^ S_card * (2 : ℝ) ^ (2 * K) ≤ Real.exp (6 * X ^ (1 + ε₁)) := by
      have hcomb : 2 * (2 : ℝ) ^ S_card * (2 : ℝ) ^ (2 * K) = (2 : ℝ) ^ (1 + S_card + 2 * K) := by
        rw [pow_add, pow_add, pow_one]
      rw [hcomb]
      refine pow_le_exp_of_log_le (by norm_num) ?_
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hidx_le : ((1 + S_card + 2 * K : ℕ) : ℝ) ≤ 6 * X ^ (1 + ε₁) := by
        have hS' : (S_card : ℝ) ≤ 2 * X ^ (1 + ε₁ / 2) := le_trans (by exact_mod_cast hS) h2KJ_le
        have hX_le : X ≤ X ^ (1 + ε₁) := by
          calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
            _ ≤ X ^ (1 + ε₁) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        have hX12 : X ^ (1 + ε₁ / 2) ≤ X ^ (1 + ε₁) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        push_cast; linarith [hK.2.1]
      nlinarith
    have hpow : ((2 * K * J' : ℕ) : ℝ) ^ (2 * K * J') ≤ Real.exp (4 * X ^ (1 + ε₁)) := by
      refine pow_le_exp_of_log_le h2KJ_pos ?_
      calc ((2 * K * J' : ℕ) : ℝ) * Real.log ((2 * K * J' : ℕ) : ℝ)
          ≤ (2 * X ^ (1 + ε₁ / 2)) * (2 * X ^ (ε₁ / 2)) :=
            mul_le_mul h2KJ_le hlog2KJ (Real.log_nonneg (by
              have : 1 ≤ 2 * K * J' := by have := hK.2.2.2; nlinarith
              exact_mod_cast this)) (by positivity)
        _ = 4 * X ^ (1 + ε₁) := by linarith [hmulX]
    have hVpow : V ^ (2 * K * J') ≤ Real.exp (2 * X ^ (1 + ε₁)) := by
      refine pow_le_exp_of_log_le (by linarith [hV.1]) ?_
      have hlogV : Real.log V ≤ X ^ (ε₁ / 2) :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith [hV.1])) (by linarith [hV.2.2])
      calc ((2 * K * J' : ℕ) : ℝ) * Real.log V
          ≤ (2 * X ^ (1 + ε₁ / 2)) * X ^ (ε₁ / 2) := mul_le_mul h2KJ_le hlogV (Real.log_nonneg hV.1) (by positivity)
        _ = 2 * X ^ (1 + ε₁) := by linarith [hmulX]
    calc 2 * (2 : ℝ) ^ S_card * (2 : ℝ) ^ (2 * K) *
          ((2 * K * J' : ℕ) : ℝ) ^ (2 * K * J') * V ^ (2 * K * J')
        ≤ Real.exp (6 * X ^ (1 + ε₁)) * Real.exp (4 * X ^ (1 + ε₁)) * Real.exp (2 * X ^ (1 + ε₁)) := by
          gcongr
      _ = Real.exp (12 * X ^ (1 + ε₁)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (20 * X ^ (1 + ε₁)) := Real.exp_le_exp.mpr (by linarith [Real.rpow_pos_of_pos hX_pos (1 + ε₁)])
  have hU_lo : X ^ (3 * ε₁) / 4 ≤ (U_card : ℝ) := by
    have hbd := pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 3 * ε₁)))
    have hU' : (pilatteUCut ε₁ H : ℝ) ≤ (U_card : ℝ) := by exact_mod_cast hU.le
    exact le_trans hbd.1 hU'
  have hH0_eq : (pilatteH0 ε₁ H) ^ (-(U_card : ℝ) / 2) = Real.exp ((-(U_card : ℝ) / 2) * X ^ (1 - ε₁)) := by
    change (Real.exp (X ^ (1 - ε₁))) ^ (-(U_card : ℝ) / 2) = _; rw [← Real.exp_mul]; congr 1; ring
  rw [hH0_eq]
  have hneg : 20 * X ^ (1 + ε₁) ≤ ((U_card : ℝ) / 2) * X ^ (1 - ε₁) := by
    have hgap : (10 : ℝ) ^ 20 ≤ X ^ ε₁ := pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ ε₁)
    have hmul : X ^ (1 + 2 * ε₁) = X ^ (1 + ε₁) * X ^ ε₁ := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hmul2 : X ^ (3 * ε₁) * X ^ (1 - ε₁) = X ^ (1 + 2 * ε₁) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hstep : (X ^ (3 * ε₁) / 4) / 2 * X ^ (1 - ε₁) ≤ ((U_card : ℝ) / 2) * X ^ (1 - ε₁) := by
      gcongr
    have hp : 0 < X ^ (1 + ε₁) := by positivity
    nlinarith only [hgap, hmul, hmul2, hstep, hp]
  calc _ ≤ Real.exp (20 * X ^ (1 + ε₁)) * Real.exp ((-(U_card : ℝ) / 2) * X ^ (1 - ε₁)) :=
        mul_le_mul_of_nonneg_right hpos_le (by positivity)
    _ = Real.exp (20 * X ^ (1 + ε₁) + (-(U_card : ℝ) / 2) * X ^ (1 - ε₁)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-- Concrete non-vacuity witness instantiating `pilatte_unlit_factor_le_one` at `ε₁ = 1 / 2000, J = J' = 1, S_card = 0`. -/
example {H U_card : ℕ}
    (hH : Real.exp (Real.exp (1000 / (1 / 2000 : ℝ) ^ 2)) ≤ (H : ℝ))
    (hJ : (1 : ℝ) ≤ (1 / 2000 : ℝ) ^ 2 * Real.log (Real.log (H : ℝ)))
    (hU : pilatteUCut (1 / 2000) H < U_card) :
    2 * (2 : ℝ) ^ 0 * (2 : ℝ) ^ (2 * pilatteK H) *
      ((2 * pilatteK H * 1 : ℕ) : ℝ) ^ (2 * pilatteK H * 1) *
      (max 1 (pilatteVMax (1 / 2000) H 1)) ^ (2 * pilatteK H * 1) *
      (pilatteH0 (1 / 2000) H) ^ (-(U_card : ℝ) / 2) ≤ 1 :=
  pilatte_unlit_factor_le_one (by norm_num) le_rfl hH le_rfl hJ le_rfl le_rfl (Nat.zero_le _) hU

end

end BallotBessel.PilatteTrace
