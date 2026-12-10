/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteTrace.AsymptoticProp91
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §13.3 Asymptotics (Part 3): Predictable, Unpredictable & Trace-Assembly Discharges

Discharges the predictable walk bound (`pilatte_pred_factor_le_exp`), the unpredictable walk
parameter chain and Prop. 12.1 RHS bound (`pilatte_unp_params_valid`, `pilatte_unp_rhs_le_one`),
and the final trace-assembly prefactors (`pilatte_trace_assembly_bounds`).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open scoped BigOperators
open Finset Real BallotBessel.PilatteWalks

noncomputable section


theorem pilatte_pred_factor_le_exp {ε₁ : ℝ} {H J J' S_card L_card U_card : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') (_hJ'le : J' ≤ J)
    (hpart : S_card + L_card + U_card = 2 * pilatteK H * J')
    (hS : S_card ≤ J' * pilatteL ε₁ H * pilatteTCut ε₁ H) :
    2 * (2 : ℝ) ^ S_card *
      ((2 : ℝ) ^ (2 * pilatteK H) *
        (((2 : ℝ) ^ (4 * pilatteK H) * ((2 * pilatteK H + 1 : ℕ) : ℝ) ^ 3 *
          ((max 1 (2 * pilatteK H) : ℕ) : ℝ) ^
            (3 * pilatteTPred H * (2 + pilatteTPred H + 2 * pilatteTPred H ^ 2))) ^ J') *
        (max 1 (pilatteVMax ε₁ H J)) ^ (S_card + (L_card + U_card) / 2)) ≤
      Real.exp (11 * ((J' * pilatteK H : ℕ) : ℝ)) *
        (pilatteVMax ε₁ H J) ^ (J' * pilatteK H) := by
  set X := Real.log (H : ℝ)
  set K := pilatteK H
  set L := pilatteL ε₁ H
  set T := pilatteTCut ε₁ H
  set t := pilatteTPred H
  set V := pilatteVMax ε₁ H J
  have hX : (10 : ℝ) ^ 20 ≤ X := pilatte_X_pos hε hε_le hH
  have hX_pos : 0 < X := by positivity
  have hX1 : 1 ≤ X := by linarith
  have hK : X - 1 < (K : ℝ) ∧ (K : ℝ) ≤ X ∧ X / 2 ≤ (K : ℝ) ∧ 1 ≤ K := pilatte_K_bounds hε hε_le hH
  have hV : 1 ≤ V ∧ V ≤ Real.log X ∧ V ≤ X ^ (ε₁ / 2) := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV_nn : 0 ≤ V := by linarith [hV.1]
  rw [max_eq_right hV.1]
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK.2.2.2
  have hJ'_ge1 : (1 : ℝ) ≤ (J' : ℝ) := by exact_mod_cast hJ'0
  have hJK_ge : (K : ℝ) ≤ ((J' * K : ℕ) : ℝ) := by push_cast; nlinarith only [hK_ge1, hJ'_ge1]
  have hL_bd : X ^ (1 - 10 * ε₁) / 4 ≤ (L : ℝ) ∧ (L : ℝ) ≤ X ^ (1 - 10 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - 10 * ε₁)))
  have hT_bd : X ^ (5 * ε₁) / 4 ≤ (T : ℝ) ∧ (T : ℝ) ≤ X ^ (5 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 5 * ε₁)))
  have ht_bd : X ^ (3 / 10 : ℝ) / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ X ^ (3 / 10 : ℝ) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by norm_num) (by norm_num)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 3 / 10)))
  -- Split `V^(S + (L+U)/2) ≤ V^(J'*K) * V^S`
  have hexp_le : S_card + (L_card + U_card) / 2 ≤ J' * K + S_card := by
    have h1 : L_card + U_card ≤ 2 * (J' * K) := by
      have : 2 * K * J' = 2 * (J' * K) := by ring
      omega
    omega
  have hV_split : V ^ (S_card + (L_card + U_card) / 2) ≤ V ^ (J' * K) * V ^ S_card := by
    rw [← pow_add]; exact pow_le_pow_right₀ hV.1 hexp_le
  -- Bound `V^S ≤ exp(J' * K)` and `2^S ≤ exp(J' * K)`
  have hS_le : (S_card : ℝ) ≤ (J' : ℝ) * X ^ (1 - 5 * ε₁) := by
    have hS' : (S_card : ℝ) ≤ (J' : ℝ) * (L : ℝ) * (T : ℝ) := by exact_mod_cast hS
    calc (S_card : ℝ) ≤ (J' : ℝ) * ((L : ℝ) * (T : ℝ)) := by linarith
      _ ≤ (J' : ℝ) * (X ^ (1 - 10 * ε₁) * X ^ (5 * ε₁)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hL_bd.2 hT_bd.2 (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
      _ = (J' : ℝ) * X ^ (1 - 5 * ε₁) := by rw [← Real.rpow_add hX_pos]; congr 2; ring
  have hVS : V ^ S_card ≤ Real.exp ((J' * K : ℕ) : ℝ) := by
    refine pow_le_exp_of_log_le (by linarith [hV.1]) ?_
    have hlogV : Real.log V ≤ X ^ (ε₁ / 2) :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith [hV.1])) (by linarith [hV.2.2])
    have hgap : (2 : ℝ) ≤ X ^ (9 * ε₁ / 2) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 9 * ε₁ / 2))
    have h1 : X ^ (1 - 9 * ε₁ / 2) ≤ (K : ℝ) := by
      have hm := mul_rpow_le_of_gap (a := 1 - 9 * ε₁ / 2) hX_pos hgap
      rw [show (1 - 9 * ε₁ / 2) + 9 * ε₁ / 2 = (1 : ℝ) by ring, Real.rpow_one] at hm
      linarith [hK.2.2.1]
    have hmul2 : X ^ (1 - 5 * ε₁) * X ^ (ε₁ / 2) = X ^ (1 - 9 * ε₁ / 2) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    calc (S_card : ℝ) * Real.log V ≤ ((J' : ℝ) * X ^ (1 - 5 * ε₁)) * X ^ (ε₁ / 2) :=
          mul_le_mul hS_le hlogV (Real.log_nonneg hV.1) (by positivity)
      _ = (J' : ℝ) * X ^ (1 - 9 * ε₁ / 2) := by rw [mul_assoc, hmul2]
      _ ≤ (J' : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = ((J' * K : ℕ) : ℝ) := by push_cast; rfl
  have h2S : 2 * (2 : ℝ) ^ S_card * (2 : ℝ) ^ (2 * K) ≤ Real.exp (4 * ((J' * K : ℕ) : ℝ)) := by
    have hcomb : 2 * (2 : ℝ) ^ S_card * (2 : ℝ) ^ (2 * K) = (2 : ℝ) ^ (1 + S_card + 2 * K) := by
      rw [pow_add, pow_add, pow_one]
    rw [hcomb]
    refine pow_le_exp_of_log_le (by norm_num) ?_
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hS_le_JK : (S_card : ℝ) ≤ ((J' * K : ℕ) : ℝ) := by
      have hgap : (2 : ℝ) ≤ X ^ (5 * ε₁) :=
        le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 5 * ε₁))
      have hm := mul_rpow_le_of_gap (a := 1 - 5 * ε₁) hX_pos hgap
      rw [show (1 - 5 * ε₁) + 5 * ε₁ = (1 : ℝ) by ring, Real.rpow_one] at hm
      have h1 : X ^ (1 - 5 * ε₁) ≤ (K : ℝ) := by linarith [hK.2.2.1]
      push_cast; nlinarith only [hS_le, h1, hJ'_ge1]
    have h1K : (1 : ℝ) + (S_card : ℝ) + 2 * (K : ℝ) ≤ 4 * ((J' * K : ℕ) : ℝ) := by linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hcast : ((1 + S_card + 2 * K : ℕ) : ℝ) = 1 + (S_card : ℝ) + 2 * (K : ℝ) := by push_cast; ring
    rw [hcast]; nlinarith only [h1K, hlog2, hlog2_nn]
  -- Inner `J'`-th power factor ≤ `exp(6 * K)` per coordinate
  have hinner : (2 : ℝ) ^ (4 * K) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 *
      ((max 1 (2 * K) : ℕ) : ℝ) ^ (3 * t * (2 + t + 2 * t ^ 2)) ≤ Real.exp (6 * (K : ℝ)) := by
    have hmaxK : max 1 (2 * K) = 2 * K := max_eq_right (by have := hK.2.2.2; omega)
    rw [hmaxK]
    have h1 : (2 : ℝ) ^ (4 * K) ≤ Real.exp (4 * (K : ℝ)) :=
      pow_le_exp_of_log_le (by norm_num) (by
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        push_cast; nlinarith only [hK_ge1, hlog2, hlog2_nn])
    have h2 : ((2 * K + 1 : ℕ) : ℝ) ^ 3 ≤ Real.exp (K : ℝ) := by
      refine pow_le_exp_of_log_le (by positivity) ?_
      have hle : ((2 * K + 1 : ℕ) : ℝ) ≤ X ^ (2 : ℝ) := by
        push_cast; rw [Real.rpow_two]; nlinarith only [hK.2.1, hX]
      have hlg : Real.log ((2 * K + 1 : ℕ) : ℝ) ≤ 2 * X ^ (ε₁ / 2) :=
        pilatte_log_le_mul_X_eps hε hε_le hH (by positivity) hle
      have hgap : (12 : ℝ) ≤ X ^ (1 - ε₁ / 2) :=
        le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - ε₁ / 2))
      have hm := mul_rpow_le_of_gap (a := ε₁ / 2) hX_pos hgap
      rw [show ε₁ / 2 + (1 - ε₁ / 2) = (1 : ℝ) by ring, Real.rpow_one] at hm
      rw [Nat.cast_ofNat]; linarith [hK.2.2.1]
    have h3 : ((2 * K : ℕ) : ℝ) ^ (3 * t * (2 + t + 2 * t ^ 2)) ≤ Real.exp (K : ℝ) := by
      have h2K_pos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by push_cast; linarith
      refine pow_le_exp_of_log_le h2K_pos ?_
      have h2K_le : ((2 * K : ℕ) : ℝ) ≤ X ^ (2 : ℝ) := by
        push_cast; rw [Real.rpow_two]; nlinarith only [hK.2.1, hX]
      have hlg : Real.log ((2 * K : ℕ) : ℝ) ≤ 2 * X ^ (ε₁ / 2) :=
        pilatte_log_le_mul_X_eps hε hε_le hH h2K_pos h2K_le
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
        have hbig : (4 : ℝ) ≤ X ^ (3 / 10 : ℝ) :=
          le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 3 / 10))
        linarith [ht_bd.1]
      have hpoly : ((3 * t * (2 + t + 2 * t ^ 2) : ℕ) : ℝ) ≤ 15 * (t : ℝ) ^ 3 := by
        push_cast; nlinarith only [ht1]
      have ht3 : (t : ℝ) ^ 3 ≤ X ^ (9 / 10 : ℝ) := by
        calc (t : ℝ) ^ 3 ≤ (X ^ (3 / 10 : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) ht_bd.2 3
          _ = X ^ (9 / 10 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      have hgap : (60 : ℝ) ≤ X ^ (1 / 10 - ε₁ / 2) :=
        le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 / 10 - ε₁ / 2))
      have hm := mul_rpow_le_of_gap (a := 9 / 10 + ε₁ / 2) hX_pos hgap
      have heq : X ^ ((9 / 10 + ε₁ / 2) + (1 / 10 - ε₁ / 2)) = X := by
        rw [show (9 / 10 + ε₁ / 2) + (1 / 10 - ε₁ / 2) = (1 : ℝ) by ring, Real.rpow_one]
      rw [heq, Real.rpow_add hX_pos] at hm
      have h2K1 : (1 : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by push_cast; linarith
      calc ((3 * t * (2 + t + 2 * t ^ 2) : ℕ) : ℝ) * Real.log ((2 * K : ℕ) : ℝ)
          ≤ (15 * X ^ (9 / 10 : ℝ)) * (2 * X ^ (ε₁ / 2)) :=
            mul_le_mul (le_trans hpoly (by linarith)) hlg (Real.log_nonneg h2K1) (by positivity)
        _ ≤ (K : ℝ) := by linarith [hK.2.2.1]
    calc _ ≤ Real.exp (4 * (K : ℝ)) * Real.exp (K : ℝ) * Real.exp (K : ℝ) := by gcongr
      _ = Real.exp (6 * (K : ℝ)) := by simp only [← Real.exp_add]; congr 1; ring
  have hinner_J' : ((2 : ℝ) ^ (4 * K) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 *
      ((max 1 (2 * K) : ℕ) : ℝ) ^ (3 * t * (2 + t + 2 * t ^ 2))) ^ J' ≤
      Real.exp (6 * ((J' * K : ℕ) : ℝ)) := by
    calc _ ≤ (Real.exp (6 * (K : ℝ))) ^ J' := pow_le_pow_left₀ (by positivity) hinner J'
      _ = Real.exp (6 * ((J' * K : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc 2 * (2 : ℝ) ^ S_card * ((2 : ℝ) ^ (2 * K) *
        (((2 : ℝ) ^ (4 * K) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 *
          ((max 1 (2 * K) : ℕ) : ℝ) ^ (3 * t * (2 + t + 2 * t ^ 2))) ^ J') *
        V ^ (S_card + (L_card + U_card) / 2))
      = (2 * (2 : ℝ) ^ S_card * (2 : ℝ) ^ (2 * K)) *
          (((2 : ℝ) ^ (4 * K) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 *
            ((max 1 (2 * K) : ℕ) : ℝ) ^ (3 * t * (2 + t + 2 * t ^ 2))) ^ J') *
          V ^ (S_card + (L_card + U_card) / 2) := by ring
    _ ≤ Real.exp (4 * ((J' * K : ℕ) : ℝ)) * Real.exp (6 * ((J' * K : ℕ) : ℝ)) *
          (V ^ (J' * K) * V ^ S_card) := by gcongr
    _ ≤ Real.exp (4 * ((J' * K : ℕ) : ℝ)) * Real.exp (6 * ((J' * K : ℕ) : ℝ)) *
          (V ^ (J' * K) * Real.exp ((J' * K : ℕ) : ℝ)) := by gcongr
    _ = Real.exp (11 * ((J' * K : ℕ) : ℝ)) * V ^ (J' * K) := by
          have h11 : Real.exp (4 * ((J' * K : ℕ) : ℝ)) * Real.exp (6 * ((J' * K : ℕ) : ℝ)) *
              Real.exp ((J' * K : ℕ) : ℝ) = Real.exp (11 * ((J' * K : ℕ) : ℝ)) := by
            simp only [← Real.exp_add]; congr 1; ring
          rw [← h11]; ring

/-! ### 6. Discharge (5): Unpredictable Walk Bound (`pilatte_prop_12_1_explicit`) -/

theorem pilatte_unp_params_valid {ε₁ : ℝ} {H : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ)) :
    1 ≤ pilatteSTri H ∧
    8 * pilatteK H ≤ pilatteSTri H * pilatteL ε₁ H ∧
    20 * pilatteSTri H ^ 2 ≤ pilatteM1 H ∧
    (2 * pilatteUCut ε₁ H + 1) * (pilatteM1 H + 2) + 2 * pilatteUCut ε₁ H ≤ pilatteM0 H ∧
    (8 * pilatteM0 H + 1) ^ 12 + 2 ≤ pilatteTPred H := by
  set X := Real.log (H : ℝ)
  have hX : (10 : ℝ) ^ 20 ≤ X := pilatte_X_pos hε hε_le hH
  have hX_pos : 0 < X := by positivity
  have hK : X - 1 < (pilatteK H : ℝ) ∧ (pilatteK H : ℝ) ≤ X ∧ X / 2 ≤ (pilatteK H : ℝ) ∧ 1 ≤ pilatteK H :=
    pilatte_K_bounds hε hε_le hH
  have hL : X ^ (1 - 10 * ε₁) / 4 ≤ (pilatteL ε₁ H : ℝ) ∧ (pilatteL ε₁ H : ℝ) ≤ X ^ (1 - 10 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - 10 * ε₁)))
  have hU : X ^ (3 * ε₁) / 4 ≤ (pilatteUCut ε₁ H : ℝ) ∧ (pilatteUCut ε₁ H : ℝ) ≤ X ^ (3 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 3 * ε₁)))
  have hs : X ^ (1 / 120 : ℝ) / 4 ≤ (pilatteSTri H : ℝ) ∧ (pilatteSTri H : ℝ) ≤ X ^ (1 / 120 : ℝ) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by norm_num) (by norm_num)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 120)))
  have hm1 : X ^ (1 / 54 : ℝ) / 4 ≤ (pilatteM1 H : ℝ) ∧ (pilatteM1 H : ℝ) ≤ X ^ (1 / 54 : ℝ) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by norm_num) (by norm_num)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 54)))
  have hm0 : X ^ (1 / 44 : ℝ) / 4 ≤ (pilatteM0 H : ℝ) ∧ (pilatteM0 H : ℝ) ≤ X ^ (1 / 44 : ℝ) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by norm_num) (by norm_num)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 44)))
  have ht : X ^ (3 / 10 : ℝ) / 4 ≤ (pilatteTPred H : ℝ) ∧ (pilatteTPred H : ℝ) ≤ X ^ (3 / 10 : ℝ) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by norm_num) (by norm_num)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 3 / 10)))
  have hs1 : 1 ≤ pilatteSTri H := by
    have hbig : (4 : ℝ) ≤ X ^ (1 / 120 : ℝ) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 120))
    exact_mod_cast (by linarith [hs.1] : (1 : ℝ) ≤ (pilatteSTri H : ℝ))
  have h8K : 8 * pilatteK H ≤ pilatteSTri H * pilatteL ε₁ H := by
    have hgap : (128 : ℝ) ≤ X ^ (1 / 120 - 10 * ε₁) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 / 120 - 10 * ε₁))
    have hm := mul_rpow_le_of_gap (a := 1) hX_pos hgap
    have heq : X ^ ((1 : ℝ) + (1 / 120 - 10 * ε₁)) = X ^ (1 / 120 : ℝ) * X ^ (1 - 10 * ε₁) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    rw [Real.rpow_one, heq] at hm
    have hprod : (X ^ (1 / 120 : ℝ) / 4) * (X ^ (1 - 10 * ε₁) / 4) ≤ (pilatteSTri H : ℝ) * (pilatteL ε₁ H : ℝ) :=
      mul_le_mul hs.1 hL.1 (by positivity) (by positivity)
    exact_mod_cast (by push_cast; linarith [hK.2.1] : ((8 * pilatteK H : ℕ) : ℝ) ≤ ((pilatteSTri H * pilatteL ε₁ H : ℕ) : ℝ))
  have h20s : 20 * pilatteSTri H ^ 2 ≤ pilatteM1 H := by
    have hgap : (80 : ℝ) ≤ X ^ (1 / 54 - 1 / 60 : ℝ) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 54 - 1 / 60))
    have hm := mul_rpow_le_of_gap (a := 1 / 60) hX_pos hgap
    rw [show (1 / 60 : ℝ) + (1 / 54 - 1 / 60) = 1 / 54 by ring] at hm
    have hsq : (pilatteSTri H : ℝ) ^ 2 ≤ X ^ (1 / 60 : ℝ) := by
      calc (pilatteSTri H : ℝ) ^ 2 ≤ (X ^ (1 / 120 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs.2 2
        _ = X ^ (1 / 60 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    exact_mod_cast (by push_cast; linarith [hm1.1] : ((20 * pilatteSTri H ^ 2 : ℕ) : ℝ) ≤ (pilatteM1 H : ℝ))
  have hm0_ge : (2 * pilatteUCut ε₁ H + 1) * (pilatteM1 H + 2) + 2 * pilatteUCut ε₁ H ≤ pilatteM0 H := by
    have hgap : (44 : ℝ) ≤ X ^ (1 / 44 - (1 / 54 + 3 * ε₁)) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 / 44 - (1 / 54 + 3 * ε₁)))
    have hm := mul_rpow_le_of_gap (a := 3 * ε₁ + 1 / 54) hX_pos hgap
    have heq : X ^ ((3 * ε₁ + 1 / 54) + (1 / 44 - (1 / 54 + 3 * ε₁))) = X ^ (1 / 44 : ℝ) := by
      congr 1; ring
    rw [heq, Real.rpow_add hX_pos] at hm
    have hU1 : (1 : ℝ) ≤ X ^ (3 * ε₁) := le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith))
    have hm1_1 : (1 : ℝ) ≤ X ^ (1 / 54 : ℝ) := le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num))
    have hprod : (2 * (pilatteUCut ε₁ H : ℝ) + 1) * ((pilatteM1 H : ℝ) + 2) + 2 * (pilatteUCut ε₁ H : ℝ) ≤
        11 * (X ^ (3 * ε₁) * X ^ (1 / 54 : ℝ)) := by
      have hUnn : (0 : ℝ) ≤ (pilatteUCut ε₁ H : ℝ) := Nat.cast_nonneg _
      have hm1nn : (0 : ℝ) ≤ (pilatteM1 H : ℝ) := Nat.cast_nonneg _
      nlinarith only [hU.2, hm1.2, hU1, hm1_1, hUnn, hm1nn]
    exact_mod_cast (by push_cast; linarith [hm0.1] :
      (((2 * pilatteUCut ε₁ H + 1) * (pilatteM1 H + 2) + 2 * pilatteUCut ε₁ H : ℕ) : ℝ) ≤ (pilatteM0 H : ℝ))
  have ht_ge : (8 * pilatteM0 H + 1) ^ 12 + 2 ≤ pilatteTPred H := by
    have hgap : (4 * (10 : ℝ) ^ 12) ≤ X ^ (3 / 10 - 12 / 44 : ℝ) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 3 / 10 - 12 / 44))
    have hm := mul_rpow_le_of_gap (a := 12 / 44) hX_pos hgap
    rw [show (12 / 44 : ℝ) + (3 / 10 - 12 / 44) = 3 / 10 by ring] at hm
    have hm0_1 : (1 : ℝ) ≤ X ^ (1 / 44 : ℝ) := le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num))
    have h9 : (8 * (pilatteM0 H : ℝ) + 1) ^ 12 ≤ (9 : ℝ) ^ 12 * X ^ (12 / 44 : ℝ) := by
      calc (8 * (pilatteM0 H : ℝ) + 1) ^ 12 ≤ (9 * X ^ (1 / 44 : ℝ)) ^ 12 :=
            pow_le_pow_left₀ (by positivity) (by linarith [hm0.2]) 12
        _ = (9 : ℝ) ^ 12 * (X ^ (1 / 44 : ℝ)) ^ 12 := mul_pow _ _ 12
        _ = (9 : ℝ) ^ 12 * X ^ (12 / 44 : ℝ) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have h912 : (9 : ℝ) ^ 12 + 2 ≤ (10 : ℝ) ^ 12 := by norm_num
    have hX12 : (1 : ℝ) ≤ X ^ (12 / 44 : ℝ) := le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num))
    have h10 : (8 * (pilatteM0 H : ℝ) + 1) ^ 12 + 2 ≤ (10 : ℝ) ^ 12 * X ^ (12 / 44 : ℝ) := by
      nlinarith only [h9, h912, hX12]
    exact_mod_cast (by push_cast; linarith [ht.1] :
      (((8 * pilatteM0 H + 1) ^ 12 + 2 : ℕ) : ℝ) ≤ (pilatteTPred H : ℝ))
  exact ⟨hs1, h8K, h20s, hm0_ge, ht_ge⟩

theorem pilatte_unp_rhs_le_one {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') (hJ'le : J' ≤ J) :
    (2 : ℝ) ^ (4 * pilatteK H) * ((4 * pilatteK H * J' : ℕ) : ℝ) ^ (4 * pilatteK H * J') *
      ((((4 * pilatteK H + 1 : ℕ) : ℝ) ^ 20 * ((4 * pilatteK H * J' : ℕ) : ℝ) ^ 2) ^ (pilatteSTri H / 4)) *
      ((2 * (2 * pilatteK H * H) + 1 : ℕ) : ℝ) * (max 1 (pilatteVMax ε₁ H J)) ^ (4 * pilatteK H * J') *
      ((2 + Real.log (H : ℝ)) / pilatteH0 ε₁ H) ^ (pilatteSTri H / 4) ≤ 1 := by
  set X := Real.log (H : ℝ)
  set K := pilatteK H
  set s := pilatteSTri H
  set V := pilatteVMax ε₁ H J
  have hX : (10 : ℝ) ^ 20 ≤ X := pilatte_X_pos hε hε_le hH
  have hX_pos : 0 < X := by positivity
  have hX1 : 1 ≤ X := by linarith
  have hK : X - 1 < (K : ℝ) ∧ (K : ℝ) ≤ X ∧ X / 2 ≤ (K : ℝ) ∧ 1 ≤ K := pilatte_K_bounds hε hε_le hH
  have hV : 1 ≤ V ∧ V ≤ Real.log X ∧ V ≤ X ^ (ε₁ / 2) := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV_nn : 0 ≤ V := by linarith [hV.1]
  rw [max_eq_right hV.1]
  have hJ'_le : (J' : ℝ) ≤ X ^ (ε₁ / 2) := pilatte_J'_le_rpow hε hε_le hH hJ hJ'le
  have hs_bd : X ^ (1 / 120 : ℝ) / 4 ≤ (s : ℝ) ∧ (s : ℝ) ≤ X ^ (1 / 120 : ℝ) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by norm_num) (by norm_num)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 120)))
  have h4KJ_le : ((4 * K * J' : ℕ) : ℝ) ≤ 4 * X ^ (1 + ε₁ / 2) := by
    push_cast
    calc 4 * (K : ℝ) * (J' : ℝ) ≤ (4 * X) * X ^ (ε₁ / 2) :=
          mul_le_mul (by linarith [hK.2.1]) hJ'_le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * X ^ (1 + ε₁ / 2) := by rw [mul_assoc, show X * X ^ (ε₁ / 2) = X ^ (1 + ε₁ / 2) by
            rw [Real.rpow_add hX_pos, Real.rpow_one]]
  have h4KJ_pos : (0 : ℝ) < ((4 * K * J' : ℕ) : ℝ) := by
    have : 1 ≤ 4 * K * J' := by have := hK.2.2.2; nlinarith only [this, hJ'0]
    exact_mod_cast this
  have h4KJ_X2 : ((4 * K * J' : ℕ) : ℝ) ≤ X ^ (2 : ℝ) := by
    have hgap : (4 : ℝ) ≤ X ^ (1 - ε₁ / 2) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - ε₁ / 2))
    have hm := mul_rpow_le_of_gap (a := 1 + ε₁ / 2) hX_pos hgap
    rw [show (1 + ε₁ / 2) + (1 - ε₁ / 2) = (2 : ℝ) by ring] at hm
    linarith
  have hmulX : X ^ (1 + ε₁ / 2) * X ^ (ε₁ / 2) = X ^ (1 + ε₁) := by
    rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogV : Real.log V ≤ X ^ (ε₁ / 2) :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith [hV.1])) (by linarith [hV.2.2])
  have hf1 : (2 : ℝ) ^ (4 * K) * ((4 * K * J' : ℕ) : ℝ) ^ (4 * K * J') *
      ((2 * (2 * K * H) + 1 : ℕ) : ℝ) * V ^ (4 * K * J') ≤ Real.exp (20 * X ^ (1 + ε₁)) := by
    have hX_1e : X ≤ X ^ (1 + ε₁) := by
      calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
        _ ≤ X ^ (1 + ε₁) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have ha : (2 : ℝ) ^ (4 * K) ≤ Real.exp (4 * X ^ (1 + ε₁)) :=
      pow_le_exp_of_log_le (by norm_num) (by
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        push_cast; nlinarith only [hK.2.1, hX_1e, hlog2, hlog2_nn])
    have hb : ((4 * K * J' : ℕ) : ℝ) ^ (4 * K * J') ≤ Real.exp (8 * X ^ (1 + ε₁)) := by
      refine pow_le_exp_of_log_le h4KJ_pos ?_
      have hlg : Real.log ((4 * K * J' : ℕ) : ℝ) ≤ 2 * X ^ (ε₁ / 2) :=
        pilatte_log_le_mul_X_eps hε hε_le hH h4KJ_pos h4KJ_X2
      calc ((4 * K * J' : ℕ) : ℝ) * Real.log ((4 * K * J' : ℕ) : ℝ)
          ≤ (4 * X ^ (1 + ε₁ / 2)) * (2 * X ^ (ε₁ / 2)) :=
            mul_le_mul h4KJ_le hlg (Real.log_nonneg (by
              have : 1 ≤ 4 * K * J' := by have := hK.2.2.2; nlinarith only [this, hJ'0]
              exact_mod_cast this)) (by positivity)
        _ = 8 * X ^ (1 + ε₁) := by linarith [hmulX]
    have hc : ((2 * (2 * K * H) + 1 : ℕ) : ℝ) ≤ Real.exp (2 * X ^ (1 + ε₁)) := by
      have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH
      have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := le_trans (Real.one_le_exp (by positivity)) hH
      have hbd : ((2 * (2 * K * H) + 1 : ℕ) : ℝ) ≤ (H : ℝ) ^ 2 := by
        have h5K : 5 * (K : ℝ) ≤ (H : ℝ) := by
          have : (5 : ℝ) * X ≤ Real.exp X := by
            have h1 := sq_le_exp_of_ge_nine (by linarith : 9 ≤ X); nlinarith only [h1, hX]
          rw [Real.exp_log hH_pos] at this; linarith [hK.2.1]
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK.2.2.2
        push_cast; nlinarith only [h5K, hH_ge1, hK1]
      refine le_trans hbd ?_
      rw [show (H : ℝ) ^ 2 = Real.exp (2 * X) by rw [← Real.exp_log hH_pos, ← Real.exp_nat_mul]; congr 1]
      exact Real.exp_le_exp.mpr (by linarith)
    have hd : V ^ (4 * K * J') ≤ Real.exp (4 * X ^ (1 + ε₁)) := by
      refine pow_le_exp_of_log_le (by linarith [hV.1]) ?_
      calc ((4 * K * J' : ℕ) : ℝ) * Real.log V ≤ (4 * X ^ (1 + ε₁ / 2)) * X ^ (ε₁ / 2) :=
            mul_le_mul h4KJ_le hlogV (Real.log_nonneg hV.1) (by positivity)
        _ = 4 * X ^ (1 + ε₁) := by linarith [hmulX]
    calc _ ≤ Real.exp (4 * X ^ (1 + ε₁)) * Real.exp (8 * X ^ (1 + ε₁)) *
              Real.exp (2 * X ^ (1 + ε₁)) * Real.exp (4 * X ^ (1 + ε₁)) := by gcongr
      _ = Real.exp (18 * X ^ (1 + ε₁)) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (20 * X ^ (1 + ε₁)) := Real.exp_le_exp.mpr (by linarith [Real.rpow_pos_of_pos hX_pos (1 + ε₁)])
  have hf2 : ((((4 * K + 1 : ℕ) : ℝ) ^ 20 * ((4 * K * J' : ℕ) : ℝ) ^ 2) ^ (s / 4)) *
      ((2 + X) / pilatteH0 ε₁ H) ^ (s / 4) ≤ Real.exp (-(20 * X ^ (1 + ε₁))) := by
    rw [← mul_pow]
    have hbase : (((4 * K + 1 : ℕ) : ℝ) ^ 20 * ((4 * K * J' : ℕ) : ℝ) ^ 2) * ((2 + X) / pilatteH0 ε₁ H) ≤
        Real.exp (-(X ^ (1 - ε₁) / 2)) := by
      have h4K1 : ((4 * K + 1 : ℕ) : ℝ) ≤ X ^ (2 : ℝ) := by
        push_cast; rw [Real.rpow_two]; nlinarith only [hK.2.1, hX]
      have h2X : 2 + X ≤ X ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith only [hX]
      have ha : ((4 * K + 1 : ℕ) : ℝ) ^ 20 ≤ Real.exp (40 * X ^ (ε₁ / 2)) :=
        pow_le_exp_of_log_le (by positivity) (by
          have hl : Real.log ((4 * K + 1 : ℕ) : ℝ) ≤ 2 * X ^ (ε₁ / 2) :=
            pilatte_log_le_mul_X_eps hε hε_le hH (by positivity) h4K1
          rw [Nat.cast_ofNat]; linarith)
      have hb : ((4 * K * J' : ℕ) : ℝ) ^ 2 ≤ Real.exp (4 * X ^ (ε₁ / 2)) :=
        pow_le_exp_of_log_le h4KJ_pos (by
          have hl : Real.log ((4 * K * J' : ℕ) : ℝ) ≤ 2 * X ^ (ε₁ / 2) :=
            pilatte_log_le_mul_X_eps hε hε_le hH h4KJ_pos h4KJ_X2
          rw [Nat.cast_ofNat]; linarith)
      have hc : 2 + X ≤ Real.exp (2 * X ^ (ε₁ / 2)) :=
        le_exp_of_pos_log (by positivity) (pilatte_log_le_mul_X_eps hε hε_le hH (by positivity) h2X)
      have h46 : 46 * X ^ (ε₁ / 2) ≤ X ^ (1 - ε₁) / 2 := by
        have hgap : (92 : ℝ) ≤ X ^ (1 - 3 * ε₁ / 2) :=
          le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - 3 * ε₁ / 2))
        have hm := mul_rpow_le_of_gap (a := ε₁ / 2) hX_pos hgap
        rw [show ε₁ / 2 + (1 - 3 * ε₁ / 2) = 1 - ε₁ by ring] at hm
        linarith
      have hH0_inv : (pilatteH0 ε₁ H)⁻¹ = Real.exp (-(X ^ (1 - ε₁))) := by
        change (Real.exp (X ^ (1 - ε₁)))⁻¹ = _; rw [Real.exp_neg]
      rw [div_eq_mul_inv, hH0_inv]
      calc _ ≤ (Real.exp (40 * X ^ (ε₁ / 2)) * Real.exp (4 * X ^ (ε₁ / 2))) *
                (Real.exp (2 * X ^ (ε₁ / 2)) * Real.exp (-X ^ (1 - ε₁))) := by gcongr
        _ = Real.exp (46 * X ^ (ε₁ / 2) - X ^ (1 - ε₁)) := by simp only [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(X ^ (1 - ε₁) / 2)) := Real.exp_le_exp.mpr (by linarith)
    have hH0_pos : 0 < pilatteH0 ε₁ H := by unfold pilatteH0; positivity
    have hpow := pow_le_pow_left₀ (by positivity) hbase (s / 4)
    rw [← Real.exp_nat_mul] at hpow
    refine le_trans hpow (Real.exp_le_exp.mpr ?_)
    have hs4 : X ^ (1 / 120 : ℝ) / 32 ≤ ((s / 4 : ℕ) : ℝ) := by
      have hs_big : (32 : ℝ) ≤ X ^ (1 / 120 : ℝ) :=
        le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 120))
      have hdiv : (s : ℝ) - 4 ≤ 4 * ((s / 4 : ℕ) : ℝ) := by
        have := Nat.div_add_mod s 4
        have hm := Nat.mod_lt s (by decide : 0 < 4)
        have hR : (s : ℝ) = 4 * ((s / 4 : ℕ) : ℝ) + ((s % 4 : ℕ) : ℝ) := by exact_mod_cast this.symm
        have hmR : ((s % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hm
        linarith
      linarith [hs_bd.1]
    have hgap : (1280 : ℝ) ≤ X ^ (1 / 120 - 2 * ε₁) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 / 120 - 2 * ε₁))
    have hm := mul_rpow_le_of_gap (a := 1 + ε₁) hX_pos hgap
    have heq : X ^ ((1 + ε₁) + (1 / 120 - 2 * ε₁)) = X ^ (1 / 120 : ℝ) * X ^ (1 - ε₁) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    rw [heq] at hm
    have hstep : (X ^ (1 / 120 : ℝ) / 32) * (X ^ (1 - ε₁) / 2) ≤ ((s / 4 : ℕ) : ℝ) * (X ^ (1 - ε₁) / 2) := by gcongr
    linarith
  have hrw : (2 : ℝ) ^ (4 * K) * ((4 * K * J' : ℕ) : ℝ) ^ (4 * K * J') *
      ((((4 * K + 1 : ℕ) : ℝ) ^ 20 * ((4 * K * J' : ℕ) : ℝ) ^ 2) ^ (s / 4)) *
      ((2 * (2 * K * H) + 1 : ℕ) : ℝ) * V ^ (4 * K * J') *
      ((2 + X) / pilatteH0 ε₁ H) ^ (s / 4) =
      ((2 : ℝ) ^ (4 * K) * ((4 * K * J' : ℕ) : ℝ) ^ (4 * K * J') *
        ((2 * (2 * K * H) + 1 : ℕ) : ℝ) * V ^ (4 * K * J')) *
      (((((4 * K + 1 : ℕ) : ℝ) ^ 20 * ((4 * K * J' : ℕ) : ℝ) ^ 2) ^ (s / 4)) *
        ((2 + X) / pilatteH0 ε₁ H) ^ (s / 4)) := by ring
  rw [hrw]
  have hH0_pos : 0 < pilatteH0 ε₁ H := by unfold pilatteH0; positivity
  calc _ ≤ Real.exp (20 * X ^ (1 + ε₁)) * Real.exp (-(20 * X ^ (1 + ε₁))) := by gcongr
    _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
    _ = 1 := Real.exp_zero

/-! ### 7. Discharge (6): Trace Prefactors, Boundary Error & `H^3` Conversion -/

theorem pilatte_trace_assembly_bounds {ε₁ : ℝ} {H J' N : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ)) (hJ'0 : 1 ≤ J')
    (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ (N : ℝ)) :
    (2 * (H : ℝ)) * ((3 : ℝ) ^ (2 * pilatteK H * J') * (pilatteK H : ℝ)) ≤
      Real.exp (6 * ((J' * pilatteK H : ℕ) : ℝ)) ∧
    4 * ((2 * pilatteK H + 1 : ℕ) : ℝ) * (H : ℝ) * (2 * (H : ℝ)) ^ (2 * pilatteK H + 1) ≤ (N : ℝ) ∧
    (H : ℝ) ^ (3 : ℝ) ≤ Real.exp (4 * ((J' * pilatteK H : ℕ) : ℝ)) := by
  set X := Real.log (H : ℝ)
  set K := pilatteK H
  have hX : (10 : ℝ) ^ 20 ≤ X := pilatte_X_pos hε hε_le hH
  have hX_pos : 0 < X := by positivity
  have hK : X - 1 < (K : ℝ) ∧ (K : ℝ) ≤ X ∧ X / 2 ≤ (K : ℝ) ∧ 1 ≤ K := pilatte_K_bounds hε hε_le hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH
  have hH_ge4 : (4 : ℝ) ≤ (H : ℝ) := by
    have : X + 1 ≤ (H : ℝ) := by rw [← Real.exp_log hH_pos]; exact Real.add_one_le_exp X
    linarith
  have hJK_geK : (K : ℝ) ≤ ((J' * K : ℕ) : ℝ) := by
    have hJ1 : (1 : ℝ) ≤ (J' : ℝ) := by exact_mod_cast hJ'0
    have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    push_cast; nlinarith only [hJ1, hKnn]
  have h2H : 2 * (H : ℝ) ≤ Real.exp (2 * (K : ℝ)) := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine le_exp_of_pos_log (by positivity) ?_
    rw [Real.log_mul (by norm_num) hH_pos.ne']
    linarith [hK.1]
  have h1 : (2 * (H : ℝ)) * ((3 : ℝ) ^ (2 * K * J') * (K : ℝ)) ≤ Real.exp (6 * ((J' * K : ℕ) : ℝ)) := by
    have h3 : (3 : ℝ) ^ (2 * K * J') ≤ Real.exp (3 * ((J' * K : ℕ) : ℝ)) := by
      refine pow_le_exp_of_log_le (by norm_num) ?_
      have hlog3 : Real.log 3 ≤ 3 / 2 := by
        have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
        have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) h32 3
        have he : Real.exp (1 / 2 : ℝ) ^ 3 = Real.exp (3 / 2) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
        rw [he] at hp
        have h3le : (3 : ℝ) ≤ Real.exp (3 / 2) := by linarith [show (3 : ℝ) ≤ (3 / 2 : ℝ) ^ 3 by norm_num]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h3le
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hnn : (0 : ℝ) ≤ ((J' * K : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcast : ((2 * K * J' : ℕ) : ℝ) = 2 * ((J' * K : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; nlinarith only [hlog3, hlog3_nn, hnn]
    have hKle : (K : ℝ) ≤ Real.exp (K : ℝ) := by linarith [Real.add_one_le_exp (K : ℝ)]
    calc _ ≤ Real.exp (2 * (K : ℝ)) * (Real.exp (3 * ((J' * K : ℕ) : ℝ)) * Real.exp (K : ℝ)) := by gcongr
      _ = Real.exp (3 * (K : ℝ) + 3 * ((J' * K : ℕ) : ℝ)) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (6 * ((J' * K : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have h2 : 4 * ((2 * K + 1 : ℕ) : ℝ) * (H : ℝ) * (2 * (H : ℝ)) ^ (2 * K + 1) ≤ (N : ℝ) := by
    have h4K : 4 * ((2 * K + 1 : ℕ) : ℝ) ≤ (H : ℝ) := by
      have hsq : X ^ 2 ≤ (H : ℝ) := by
        have h := sq_le_exp_of_ge_nine (by linarith : 9 ≤ X)
        rwa [Real.exp_log hH_pos] at h
      push_cast; nlinarith only [hsq, hK.2.1, hX]
    have h2H_pow : (2 * (H : ℝ)) ^ (2 * K + 1) ≤ (H : ℝ) ^ (4 * K + 2) := by
      calc (2 * (H : ℝ)) ^ (2 * K + 1) ≤ ((H : ℝ) * (H : ℝ)) ^ (2 * K + 1) := by gcongr; linarith
        _ = ((H : ℝ) ^ 2) ^ (2 * K + 1) := by rw [sq]
        _ = (H : ℝ) ^ (4 * K + 2) := by rw [← pow_mul]; congr 1; ring
    have hprod : 4 * ((2 * K + 1 : ℕ) : ℝ) * (H : ℝ) * (2 * (H : ℝ)) ^ (2 * K + 1) ≤ (H : ℝ) ^ (4 * K + 4) := by
      calc _ ≤ (H : ℝ) * (H : ℝ) * (H : ℝ) ^ (4 * K + 2) := by gcongr
        _ = (H : ℝ) ^ (4 * K + 4) := by ring
    refine le_trans hprod (pilatte_H_pow_le_N hε hε_le hH hN ?_)
    have hgap : (8 : ℝ) ≤ X ^ (1 / 100 : ℝ) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 100))
    have hm := mul_rpow_le_of_gap (a := 1) hX_pos hgap
    rw [Real.rpow_one, show (1 : ℝ) + 1 / 100 = 101 / 100 by norm_num] at hm
    push_cast; linarith [hK.2.1]
  have h3 : (H : ℝ) ^ (3 : ℝ) ≤ Real.exp (4 * ((J' * K : ℕ) : ℝ)) := by
    rw [Real.rpow_def_of_pos hH_pos]
    exact Real.exp_le_exp.mpr (by linarith [hK.1])
  exact ⟨h1, h2, h3⟩

/-- Concrete non-vacuity witness for `pilatte_trace_assembly_bounds` at `ε₁ = 1 / 2000, J' = 1`. -/
example {H N : ℕ}
    (hH : Real.exp (Real.exp (1000 / (1 / 2000 : ℝ) ^ 2)) ≤ (H : ℝ))
    (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ (N : ℝ)) :
    (H : ℝ) ^ (3 : ℝ) ≤ Real.exp (4 * ((1 * pilatteK H : ℕ) : ℝ)) :=
  (pilatte_trace_assembly_bounds (by norm_num) le_rfl hH le_rfl hN).2.2

end

end BallotBessel.PilatteTrace
