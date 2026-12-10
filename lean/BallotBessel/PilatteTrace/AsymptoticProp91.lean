/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteTrace.AsymptoticSieve
import BallotBessel.PilatteWalks.Prop91Cancellation
import BallotBessel.PilatteWalks.SieveRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §13.3 Asymptotics (Part 2): Proposition 9.1 Discharges

Discharges the single-prime cancellation main term (`pilatte_prop91_main_le_N`) and combinatorial
sieve remainder (`pilatte_prop91_rem_le_one`) in Pilatte's regime.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open scoped BigOperators
open Finset Real BallotBessel.PilatteWalks

noncomputable section

lemma pilatte_prop91_params {ε₁ : ℝ} {H J J' U_card : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) (hJ'le : J' ≤ J)
    (hU : U_card ≤ pilatteUCut ε₁ H) :
    1 ≤ pilatteTCut ε₁ H ∧ 10 * U_card ≤ pilatteTCut ε₁ H ∧
    ((4 * pilatteK H * J' + J' * pilatteL ε₁ H * (pilatteTCut ε₁ H + 1) : ℕ) : ℝ) ≤
      (Real.log (H : ℝ)) ^ (101 / 100 : ℝ) := by
  set X := Real.log (H : ℝ)
  have hX : (10 : ℝ) ^ 20 ≤ X := pilatte_X_pos hε hε_le hH
  have hX_pos : 0 < X := by positivity
  have hX1 : 1 ≤ X := by linarith
  have hK : X - 1 < (pilatteK H : ℝ) ∧ (pilatteK H : ℝ) ≤ X ∧ X / 2 ≤ (pilatteK H : ℝ) ∧ 1 ≤ pilatteK H :=
    pilatte_K_bounds hε hε_le hH
  have hJ'_le : (J' : ℝ) ≤ X ^ (ε₁ / 2) := pilatte_J'_le_rpow hε hε_le hH hJ hJ'le
  have hU_bd : X ^ (3 * ε₁) / 4 ≤ (pilatteUCut ε₁ H : ℝ) ∧ (pilatteUCut ε₁ H : ℝ) ≤ X ^ (3 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 3 * ε₁)))
  have hT_bd : X ^ (5 * ε₁) / 4 ≤ (pilatteTCut ε₁ H : ℝ) ∧ (pilatteTCut ε₁ H : ℝ) ≤ X ^ (5 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 5 * ε₁)))
  have hL_bd : X ^ (1 - 10 * ε₁) / 4 ≤ (pilatteL ε₁ H : ℝ) ∧ (pilatteL ε₁ H : ℝ) ≤ X ^ (1 - 10 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - 10 * ε₁)))
  have hT1 : 1 ≤ pilatteTCut ε₁ H := by
    have hbig : (4 : ℝ) ≤ X ^ (5 * ε₁) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 5 * ε₁))
    exact_mod_cast (by linarith [hT_bd.1] : (1 : ℝ) ≤ (pilatteTCut ε₁ H : ℝ))
  have h10U : 10 * U_card ≤ pilatteTCut ε₁ H := by
    have hgap : (40 : ℝ) ≤ X ^ (2 * ε₁) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 2 * ε₁))
    have hm := mul_rpow_le_of_gap (a := 3 * ε₁) hX_pos hgap
    rw [show 3 * ε₁ + 2 * ε₁ = 5 * ε₁ by ring] at hm
    have hU' : (U_card : ℝ) ≤ X ^ (3 * ε₁) := le_trans (by exact_mod_cast hU) hU_bd.2
    exact_mod_cast (by push_cast; linarith [hT_bd.1] : ((10 * U_card : ℕ) : ℝ) ≤ (pilatteTCut ε₁ H : ℝ))
  have hM : ((4 * pilatteK H * J' + J' * pilatteL ε₁ H * (pilatteTCut ε₁ H + 1) : ℕ) : ℝ) ≤
      X ^ (101 / 100 : ℝ) := by
    have hLT : (pilatteL ε₁ H : ℝ) * ((pilatteTCut ε₁ H : ℝ) + 1) ≤ 2 * X := by
      have hT2 : (pilatteTCut ε₁ H : ℝ) + 1 ≤ 2 * X ^ (5 * ε₁) := by
        have h1 : (1 : ℝ) ≤ X ^ (5 * ε₁) :=
          le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 5 * ε₁))
        linarith [hT_bd.2]
      calc (pilatteL ε₁ H : ℝ) * ((pilatteTCut ε₁ H : ℝ) + 1)
          ≤ X ^ (1 - 10 * ε₁) * (2 * X ^ (5 * ε₁)) := mul_le_mul hL_bd.2 hT2 (by positivity) (by positivity)
        _ = 2 * X ^ (1 - 5 * ε₁) := by rw [mul_comm (2 : ℝ), ← mul_assoc, ← Real.rpow_add hX_pos]; ring_nf
        _ ≤ 2 * X ^ (1 : ℝ) := by gcongr; linarith
        _ = 2 * X := by rw [Real.rpow_one]
    have h6 : 6 * (X * X ^ (ε₁ / 2)) ≤ X ^ (101 / 100 : ℝ) := by
      have hgap : (6 : ℝ) ≤ X ^ (1 / 100 - ε₁ / 2) :=
        le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 / 100 - ε₁ / 2))
      have hm := mul_rpow_le_of_gap (a := 1 + ε₁ / 2) hX_pos hgap
      rw [show (1 + ε₁ / 2) + (1 / 100 - ε₁ / 2) = (101 / 100 : ℝ) by ring, Real.rpow_add hX_pos, Real.rpow_one] at hm
      exact hm
    have h1 : 4 * (pilatteK H : ℝ) * (J' : ℝ) ≤ 4 * (X * X ^ (ε₁ / 2)) := by
      have := mul_le_mul hK.2.1 hJ'_le (Nat.cast_nonneg _) (by positivity)
      linarith
    have h2 : (J' : ℝ) * ((pilatteL ε₁ H : ℝ) * ((pilatteTCut ε₁ H : ℝ) + 1)) ≤ X ^ (ε₁ / 2) * (2 * X) :=
      mul_le_mul hJ'_le hLT (by positivity) (by positivity)
    push_cast; linarith
  exact ⟨hT1, h10U, hM⟩

theorem pilatte_prop91_main_le_N {ε₁ : ℝ} {H J J' N : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') (hJ'le : J' ≤ J)
    (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ (N : ℝ)) :
    prop91MainBound J' (pilatteK H) (pilatteL ε₁ H) (pilatteTCut ε₁ H) (H : ℝ) ≤ (N : ℝ) := by
  set X := Real.log (H : ℝ)
  set K := pilatteK H
  set L := pilatteL ε₁ H
  set T := pilatteTCut ε₁ H
  set M := 2 * K * J' + J' * L * T
  have hX : (10 : ℝ) ^ 20 ≤ X := pilatte_X_pos hε hε_le hH
  have hX_pos : 0 < X := by positivity
  have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH
  have hH_ge5 : (5 : ℝ) ≤ (H : ℝ) := by
    have : X + 1 ≤ (H : ℝ) := by rw [← Real.exp_log hH_pos]; exact Real.add_one_le_exp X
    linarith
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by linarith
  have hHJ : (2 : ℝ) ≤ (H : ℝ) ^ J' := by
    calc (2 : ℝ) ≤ (H : ℝ) ^ 1 := by rw [pow_one]; linarith
      _ ≤ (H : ℝ) ^ J' := pow_le_pow_right₀ hH1 hJ'0
  have h1 : (2 * (H : ℝ) ^ J') ^ (2 * K) ≤ (H : ℝ) ^ (4 * K * J') := by
    calc (2 * (H : ℝ) ^ J') ^ (2 * K) ≤ ((H : ℝ) ^ J' * (H : ℝ) ^ J') ^ (2 * K) := by gcongr
      _ = ((H : ℝ) ^ (2 * J')) ^ (2 * K) := by rw [← pow_add]; congr 2; ring
      _ = (H : ℝ) ^ (4 * K * J') := by rw [← pow_mul]; congr 1; ring
  have h2 : (2 * (H : ℝ) ^ M) ^ 2 + 1 ≤ (H : ℝ) ^ (2 * M + 1) := by
    have hHM : (1 : ℝ) ≤ (H : ℝ) ^ (2 * M) := one_le_pow₀ hH1
    have : (2 * (H : ℝ) ^ M) ^ 2 + 1 = 4 * (H : ℝ) ^ (2 * M) + 1 := by
      rw [mul_pow, ← pow_mul]; ring
    rw [this, pow_succ]
    nlinarith only [hH_ge5, hHM]
  have h3 : (2 : ℝ) ^ M ≤ (H : ℝ) ^ M := pow_le_pow_left₀ (by norm_num) (by linarith) M
  have hprod : prop91MainBound J' K L T (H : ℝ) ≤ (H : ℝ) ^ (6 * K * J' + 4 * M + 1) := by
    unfold prop91MainBound
    calc (2 * (H : ℝ) ^ J') ^ (2 * K) * ((2 * (H : ℝ) ^ M) ^ 2 + 1) * (2 : ℝ) ^ M *
          (H : ℝ) ^ (2 * K * J') * (H : ℝ) ^ M
        ≤ (H : ℝ) ^ (4 * K * J') * (H : ℝ) ^ (2 * M + 1) * (H : ℝ) ^ M *
          (H : ℝ) ^ (2 * K * J') * (H : ℝ) ^ M := by gcongr
      _ = (H : ℝ) ^ (6 * K * J' + 4 * M + 1) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  refine le_trans hprod (pilatte_H_pow_le_N hε hε_le hH hN ?_)
  have hK : X - 1 < (K : ℝ) ∧ (K : ℝ) ≤ X ∧ X / 2 ≤ (K : ℝ) ∧ 1 ≤ K := pilatte_K_bounds hε hε_le hH
  have hJ'_le : (J' : ℝ) ≤ X ^ (ε₁ / 2) := pilatte_J'_le_rpow hε hε_le hH hJ hJ'le
  have hL_bd : X ^ (1 - 10 * ε₁) / 4 ≤ (L : ℝ) ∧ (L : ℝ) ≤ X ^ (1 - 10 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - 10 * ε₁)))
  have hT_bd : X ^ (5 * ε₁) / 4 ≤ (T : ℝ) ∧ (T : ℝ) ≤ X ^ (5 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 5 * ε₁)))
  have hLT : (L : ℝ) * (T : ℝ) ≤ X := by
    calc (L : ℝ) * (T : ℝ) ≤ X ^ (1 - 10 * ε₁) * X ^ (5 * ε₁) :=
          mul_le_mul hL_bd.2 hT_bd.2 (Nat.cast_nonneg _) (by positivity)
      _ = X ^ (1 - 5 * ε₁) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one X
  have hKJ : (K : ℝ) * (J' : ℝ) ≤ X * X ^ (ε₁ / 2) := mul_le_mul hK.2.1 hJ'_le (Nat.cast_nonneg _) (by positivity)
  have hJL : (J' : ℝ) * (L : ℝ) * (T : ℝ) ≤ X * X ^ (ε₁ / 2) := by
    rw [mul_assoc, mul_comm (X : ℝ)]; exact mul_le_mul hJ'_le hLT (by positivity) (by positivity)
  have hgap : (20 : ℝ) ≤ X ^ (1 / 100 - ε₁ / 2) :=
    le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 / 100 - ε₁ / 2))
  have hm := mul_rpow_le_of_gap (a := 1 + ε₁ / 2) hX_pos hgap
  rw [show (1 + ε₁ / 2) + (1 / 100 - ε₁ / 2) = (101 / 100 : ℝ) by ring, Real.rpow_add hX_pos, Real.rpow_one] at hm
  have h1le : (1 : ℝ) ≤ X * X ^ (ε₁ / 2) := by
    have h1 : (1 : ℝ) ≤ X ^ (ε₁ / 2) := le_trans (by norm_num) (pilatte_X_rpow_eps_half_ge hε hε_le hH)
    nlinarith only [h1, hX]
  dsimp [M]; push_cast; linarith

private lemma pilatte_prop91_rem_hf45 {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') (hJ'le : J' ≤ J) :
    let X := Real.log (H : ℝ)
    let R_max := 2 * pilatteK H + 2 * pilatteTCut ε₁ H * pilatteL ε₁ H
    let T := pilatteTCut ε₁ H
    let V := pilatteVMax ε₁ H J
    (2 : ℝ) ^ R_max * ((R_max * J' : ℕ) : ℝ) ^ (R_max * J') *
      ((((R_max + 1 : ℕ) : ℝ) ^ 20 * ((R_max * J' : ℕ) : ℝ) ^ 2) ^ (T / 10)) *
      (max 1 V) ^ (R_max * J') * ((2 + X) / pilatteH0 ε₁ H) ^ (T / 10) ≤
    Real.exp (-(38 * X ^ (1 + ε₁))) := by
  dsimp only
  set X := Real.log (H : ℝ)
  set K := pilatteK H
  set L := pilatteL ε₁ H
  set T := pilatteTCut ε₁ H
  set V := pilatteVMax ε₁ H J
  set R_max := 2 * K + 2 * T * L
  have hX : (10 : ℝ) ^ 20 ≤ X := pilatte_X_pos hε hε_le hH
  have hX_pos : 0 < X := by positivity
  have hX1 : 1 ≤ X := by linarith
  have hK : X - 1 < (K : ℝ) ∧ (K : ℝ) ≤ X ∧ X / 2 ≤ (K : ℝ) ∧ 1 ≤ K := pilatte_K_bounds hε hε_le hH
  have hV : 1 ≤ V ∧ V ≤ Real.log X ∧ V ≤ X ^ (ε₁ / 2) := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV_nn : 0 ≤ V := by linarith [hV.1]
  have hJ'_le : (J' : ℝ) ≤ X ^ (ε₁ / 2) := pilatte_J'_le_rpow hε hε_le hH hJ hJ'le
  have hL_bd : X ^ (1 - 10 * ε₁) / 4 ≤ (L : ℝ) ∧ (L : ℝ) ≤ X ^ (1 - 10 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - 10 * ε₁)))
  have hT_bd : X ^ (5 * ε₁) / 4 ≤ (T : ℝ) ∧ (T : ℝ) ≤ X ^ (5 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 5 * ε₁)))
  have hX_rpow1 : X * X ^ (ε₁ / 2) = X ^ (1 + ε₁ / 2) := by rw [Real.rpow_add hX_pos, Real.rpow_one]
  have hTL_le : ((T * L : ℕ) : ℝ) ≤ X := by
    push_cast
    calc (T : ℝ) * (L : ℝ) ≤ X ^ (5 * ε₁) * X ^ (1 - 10 * ε₁) :=
          mul_le_mul hT_bd.2 hL_bd.2 (Nat.cast_nonneg _) (by positivity)
      _ = X ^ (1 - 5 * ε₁) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hR_le : (R_max : ℝ) ≤ 4 * X := by
    have : ((2 * K + 2 * T * L : ℕ) : ℝ) = 2 * (K : ℝ) + 2 * ((T * L : ℕ) : ℝ) := by push_cast; ring
    rw [show (R_max : ℝ) = ((2 * K + 2 * T * L : ℕ) : ℝ) from rfl, this]; linarith [hK.2.1]
  have hRJ_le : ((R_max * J' : ℕ) : ℝ) ≤ 4 * X ^ (1 + ε₁ / 2) := by
    push_cast
    calc (R_max : ℝ) * (J' : ℝ) ≤ (4 * X) * X ^ (ε₁ / 2) := mul_le_mul hR_le hJ'_le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * X ^ (1 + ε₁ / 2) := by rw [mul_assoc, hX_rpow1]
  have hmulX : X ^ (1 + ε₁ / 2) * X ^ (ε₁ / 2) = X ^ (1 + ε₁) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hX1e : X ^ (1 + ε₁ / 2) ≤ X ^ (1 + ε₁) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hX_le_12 : X ≤ X ^ (1 + ε₁ / 2) := by
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ X ^ (1 + ε₁ / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hlog4X : ∀ {y : ℝ}, 0 < y → y ≤ 4 * X ^ (1 + ε₁ / 2) → Real.log y ≤ 2 * X ^ (ε₁ / 2) := fun {y} hy hle => by
    refine pilatte_log_le_mul_X_eps hε hε_le hH hy (le_trans hle ?_)
    have hgap : (4 : ℝ) ≤ X ^ (1 - ε₁ / 2) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - ε₁ / 2))
    simpa [show (1 + ε₁ / 2) + (1 - ε₁ / 2) = (2 : ℝ) by ring] using
      mul_rpow_le_of_gap (a := 1 + ε₁ / 2) hX_pos hgap
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogV : Real.log V ≤ X ^ (ε₁ / 2) :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith [hV.1])) (by linarith [hV.2.2])
  have hRJ_pos : (0 : ℝ) < ((R_max * J' : ℕ) : ℝ) := by
    have : 1 ≤ R_max * J' := Nat.mul_pos (by have := hK.2.2.2; dsimp [R_max]; omega) hJ'0
    exact_mod_cast this
  have hf4 : (2 : ℝ) ^ R_max * ((R_max * J' : ℕ) : ℝ) ^ (R_max * J') * (max 1 V) ^ (R_max * J') ≤
      Real.exp (16 * X ^ (1 + ε₁)) := by
    rw [max_eq_right hV.1]
    have ha : (2 : ℝ) ^ R_max ≤ Real.exp (4 * X ^ (1 + ε₁)) :=
      pow_le_exp_of_log_le (by norm_num) (by
        have hle : (R_max : ℝ) ≤ 4 * X ^ (1 + ε₁) := by linarith [le_trans hX_le_12 hX1e]
        nlinarith only [hle, hlog2, hlog2_nn])
    have hb : ((R_max * J' : ℕ) : ℝ) ^ (R_max * J') ≤ Real.exp (8 * X ^ (1 + ε₁)) := by
      refine pow_le_exp_of_log_le hRJ_pos ?_
      have hlg := hlog4X hRJ_pos hRJ_le
      calc ((R_max * J' : ℕ) : ℝ) * Real.log ((R_max * J' : ℕ) : ℝ)
          ≤ (4 * X ^ (1 + ε₁ / 2)) * (2 * X ^ (ε₁ / 2)) :=
            mul_le_mul hRJ_le hlg (Real.log_nonneg (by
              have : 1 ≤ R_max * J' := Nat.mul_pos (by have := hK.2.2.2; dsimp [R_max]; omega) hJ'0
              exact_mod_cast this)) (by positivity)
        _ = 8 * X ^ (1 + ε₁) := by linarith [hmulX]
    have hc : V ^ (R_max * J') ≤ Real.exp (4 * X ^ (1 + ε₁)) := by
      refine pow_le_exp_of_log_le (by linarith [hV.1]) ?_
      calc ((R_max * J' : ℕ) : ℝ) * Real.log V ≤ (4 * X ^ (1 + ε₁ / 2)) * X ^ (ε₁ / 2) :=
            mul_le_mul hRJ_le hlogV (Real.log_nonneg hV.1) (by positivity)
        _ = 4 * X ^ (1 + ε₁) := by linarith [hmulX]
    calc _ ≤ Real.exp (4 * X ^ (1 + ε₁)) * Real.exp (8 * X ^ (1 + ε₁)) * Real.exp (4 * X ^ (1 + ε₁)) := by
          gcongr
      _ = Real.exp (16 * X ^ (1 + ε₁)) := by simp only [← Real.exp_add]; congr 1; ring
  have hf5 : ((((R_max + 1 : ℕ) : ℝ) ^ 20 * ((R_max * J' : ℕ) : ℝ) ^ 2) ^ (T / 10)) *
      ((2 + X) / pilatteH0 ε₁ H) ^ (T / 10) ≤ Real.exp (-(54 * X ^ (1 + ε₁))) := by
    rw [← mul_pow]
    have hbase_le : (((R_max + 1 : ℕ) : ℝ) ^ 20 * ((R_max * J' : ℕ) : ℝ) ^ 2) * ((2 + X) / pilatteH0 ε₁ H) ≤
        Real.exp (-(X ^ (1 - ε₁) / 2)) := by
      have hR1 : ((R_max + 1 : ℕ) : ℝ) ≤ X ^ (2 : ℝ) := by
        have h4 : ((R_max + 1 : ℕ) : ℝ) ≤ 4 * X + 1 := by push_cast; linarith
        rw [Real.rpow_two]; nlinarith only [h4, hX]
      have h2X : 2 + X ≤ X ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith only [hX]
      have ha : ((R_max + 1 : ℕ) : ℝ) ^ 20 ≤ Real.exp (40 * X ^ (ε₁ / 2)) :=
        pow_le_exp_of_log_le (by positivity) (by
          have hl : Real.log ((R_max + 1 : ℕ) : ℝ) ≤ 2 * X ^ (ε₁ / 2) :=
            pilatte_log_le_mul_X_eps hε hε_le hH (by positivity) hR1
          rw [Nat.cast_ofNat]; linarith)
      have hb : ((R_max * J' : ℕ) : ℝ) ^ 2 ≤ Real.exp (4 * X ^ (ε₁ / 2)) :=
        pow_le_exp_of_log_le hRJ_pos (by
          have hl := hlog4X hRJ_pos hRJ_le; rw [Nat.cast_ofNat]; linarith)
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
      calc (((R_max + 1 : ℕ) : ℝ) ^ 20 * ((R_max * J' : ℕ) : ℝ) ^ 2) * ((2 + X) * Real.exp (-X ^ (1 - ε₁)))
          ≤ (Real.exp (40 * X ^ (ε₁ / 2)) * Real.exp (4 * X ^ (ε₁ / 2))) *
              (Real.exp (2 * X ^ (ε₁ / 2)) * Real.exp (-X ^ (1 - ε₁))) := by gcongr
        _ = Real.exp (46 * X ^ (ε₁ / 2) - X ^ (1 - ε₁)) := by
            simp only [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(X ^ (1 - ε₁) / 2)) := Real.exp_le_exp.mpr (by linarith)
    have hpow := pow_le_pow_left₀ (by
      have : 0 < pilatteH0 ε₁ H := by unfold pilatteH0; positivity
      positivity) hbase_le (T / 10)
    rw [← Real.exp_nat_mul] at hpow
    refine le_trans hpow (Real.exp_le_exp.mpr ?_)
    have hT10 : X ^ (5 * ε₁) / 80 ≤ ((T / 10 : ℕ) : ℝ) := by
      have hT_big : (80 : ℝ) ≤ X ^ (5 * ε₁) :=
        le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 5 * ε₁))
      have hdiv : (T : ℝ) - 10 ≤ 10 * ((T / 10 : ℕ) : ℝ) := by
        have := Nat.div_add_mod T 10
        have hm := Nat.mod_lt T (by decide : 0 < 10)
        have hR : (T : ℝ) = 10 * ((T / 10 : ℕ) : ℝ) + ((T % 10 : ℕ) : ℝ) := by exact_mod_cast this.symm
        have hmR : ((T % 10 : ℕ) : ℝ) < 10 := by exact_mod_cast hm
        linarith
      linarith [hT_bd.1]
    have hgap : (8640 : ℝ) ≤ X ^ (3 * ε₁) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 3 * ε₁))
    have hm := mul_rpow_le_of_gap (a := 1 + ε₁) hX_pos hgap
    have heq : X ^ ((1 + ε₁) + 3 * ε₁) = X ^ (5 * ε₁) * X ^ (1 - ε₁) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    rw [heq] at hm
    have hstep : (X ^ (5 * ε₁) / 80) * (X ^ (1 - ε₁) / 2) ≤ ((T / 10 : ℕ) : ℝ) * (X ^ (1 - ε₁) / 2) := by gcongr
    linarith
  have hfac_eq :
      ((2 : ℝ) ^ R_max * ((R_max * J' : ℕ) : ℝ) ^ (R_max * J') *
        ((((R_max + 1 : ℕ) : ℝ) ^ 20 * ((R_max * J' : ℕ) : ℝ) ^ 2) ^ (T / 10)) *
        (max 1 V) ^ (R_max * J') * ((2 + X) / pilatteH0 ε₁ H) ^ (T / 10)) =
      ((2 : ℝ) ^ R_max * ((R_max * J' : ℕ) : ℝ) ^ (R_max * J') * (max 1 V) ^ (R_max * J')) *
      (((((R_max + 1 : ℕ) : ℝ) ^ 20 * ((R_max * J' : ℕ) : ℝ) ^ 2) ^ (T / 10)) *
        ((2 + X) / pilatteH0 ε₁ H) ^ (T / 10)) := by ring
  rw [hfac_eq]
  have hnn5 : 0 ≤ ((((R_max + 1 : ℕ) : ℝ) ^ 20 * ((R_max * J' : ℕ) : ℝ) ^ 2) ^ (T / 10)) *
      ((2 + X) / pilatteH0 ε₁ H) ^ (T / 10) := by
    have : 0 < pilatteH0 ε₁ H := by unfold pilatteH0; positivity
    positivity
  calc _ ≤ Real.exp (16 * X ^ (1 + ε₁)) * Real.exp (-(54 * X ^ (1 + ε₁))) :=
        mul_le_mul hf4 hf5 hnn5 (by positivity)
    _ = Real.exp (-(38 * X ^ (1 + ε₁))) := by rw [← Real.exp_add]; congr 1; ring

theorem pilatte_prop91_rem_le_one {ε₁ : ℝ} {H J J' S_card : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ'0 : 1 ≤ J') (hJ'le : J' ≤ J)
    (hS : S_card ≤ 2 * pilatteK H * J') :
    (3 : ℝ) ^ (2 * pilatteK H * J' + J' * pilatteL ε₁ H * (pilatteTCut ε₁ H + 1)) *
      (2 : ℝ) ^ (S_card + 1) *
      sieveRemainderBound J' (pilatteK H) (pilatteL ε₁ H) (pilatteTCut ε₁ H)
        (pilatteH0 ε₁ H) (H : ℝ) (pilatteVMax ε₁ H J) ≤ 1 := by
  set X := Real.log (H : ℝ)
  set K := pilatteK H
  set L := pilatteL ε₁ H
  set T := pilatteTCut ε₁ H
  set V := pilatteVMax ε₁ H J
  set R_max := 2 * K + 2 * T * L
  set M_p := 2 * K * J' + T * L * J'
  have hX : (10 : ℝ) ^ 20 ≤ X := pilatte_X_pos hε hε_le hH
  have hX_pos : 0 < X := by positivity
  have hX1 : 1 ≤ X := by linarith
  have hK : X - 1 < (K : ℝ) ∧ (K : ℝ) ≤ X ∧ X / 2 ≤ (K : ℝ) ∧ 1 ≤ K := pilatte_K_bounds hε hε_le hH
  have hV : 1 ≤ V ∧ V ≤ Real.log X ∧ V ≤ X ^ (ε₁ / 2) := pilatte_V_bounds hε hε_le hH hJ0 hJ
  have hV_nn : 0 ≤ V := by linarith [hV.1]
  have hJ'_le : (J' : ℝ) ≤ X ^ (ε₁ / 2) := pilatte_J'_le_rpow hε hε_le hH hJ hJ'le
  have hL_bd : X ^ (1 - 10 * ε₁) / 4 ≤ (L : ℝ) ∧ (L : ℝ) ≤ X ^ (1 - 10 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - 10 * ε₁)))
  have hT_bd : X ^ (5 * ε₁) / 4 ≤ (T : ℝ) ∧ (T : ℝ) ≤ X ^ (5 * ε₁) :=
    pilatte_floor_K_rpow_bounds hε hε_le hH (by linarith) (by linarith)
      (le_trans (by norm_num) (pilatte_X_rpow_ge_of_eps hε hε_le hH (by linarith : ε₁ / 2 ≤ 5 * ε₁)))
  have hX_rpow1 : X * X ^ (ε₁ / 2) = X ^ (1 + ε₁ / 2) := by rw [Real.rpow_add hX_pos, Real.rpow_one]
  have hTL_le : ((T * L : ℕ) : ℝ) ≤ X := by
    push_cast
    calc (T : ℝ) * (L : ℝ) ≤ X ^ (5 * ε₁) * X ^ (1 - 10 * ε₁) :=
          mul_le_mul hT_bd.2 hL_bd.2 (Nat.cast_nonneg _) (by positivity)
      _ = X ^ (1 - 5 * ε₁) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hTLJ_le : ((T * L * J' : ℕ) : ℝ) ≤ X ^ (1 + ε₁ / 2) := by
    have : ((T * L * J' : ℕ) : ℝ) = ((T * L : ℕ) : ℝ) * (J' : ℝ) := by push_cast; ring
    rw [this]
    calc ((T * L : ℕ) : ℝ) * (J' : ℝ) ≤ X * X ^ (ε₁ / 2) := mul_le_mul hTL_le hJ'_le (Nat.cast_nonneg _) (by positivity)
      _ = X ^ (1 + ε₁ / 2) := hX_rpow1
  have hKJ_le : ((K * J' : ℕ) : ℝ) ≤ X ^ (1 + ε₁ / 2) := by
    push_cast
    calc (K : ℝ) * (J' : ℝ) ≤ X * X ^ (ε₁ / 2) := mul_le_mul hK.2.1 hJ'_le (Nat.cast_nonneg _) (by positivity)
      _ = X ^ (1 + ε₁ / 2) := hX_rpow1
  have hMp_le : ((M_p + 1 : ℕ) : ℝ) ≤ 4 * X ^ (1 + ε₁ / 2) := by
    have h1le : (1 : ℝ) ≤ X ^ (1 + ε₁ / 2) := le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith))
    have : ((M_p + 1 : ℕ) : ℝ) = 2 * ((K * J' : ℕ) : ℝ) + ((T * L * J' : ℕ) : ℝ) + 1 := by
      dsimp [M_p]; push_cast; ring
    linarith
  have hmulX : X ^ (1 + ε₁ / 2) * X ^ (ε₁ / 2) = X ^ (1 + ε₁) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hX1e : X ^ (1 + ε₁ / 2) ≤ X ^ (1 + ε₁) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hX_le_12 : X ≤ X ^ (1 + ε₁ / 2) := by
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ X ^ (1 + ε₁ / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hlog4X : ∀ {y : ℝ}, 0 < y → y ≤ 4 * X ^ (1 + ε₁ / 2) → Real.log y ≤ 2 * X ^ (ε₁ / 2) := fun {y} hy hle => by
    refine pilatte_log_le_mul_X_eps hε hε_le hH hy (le_trans hle ?_)
    have hgap : (4 : ℝ) ≤ X ^ (1 - ε₁ / 2) :=
      le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith : 1 / 1000 ≤ 1 - ε₁ / 2))
    simpa [show (1 + ε₁ / 2) + (1 - ε₁ / 2) = (2 : ℝ) by ring] using
      mul_rpow_le_of_gap (a := 1 + ε₁ / 2) hX_pos hgap
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlogV : Real.log V ≤ X ^ (ε₁ / 2) :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith [hV.1])) (by linarith [hV.2.2])
  have h1le_X1e : (1 : ℝ) ≤ X ^ (1 + ε₁) := le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith))
  have hf1 : (3 : ℝ) ^ (2 * K * J' + J' * L * (T + 1)) * (2 : ℝ) ^ (S_card + 1) ≤ Real.exp (16 * X ^ (1 + ε₁)) := by
    have he1 : ((2 * K * J' + J' * L * (T + 1) : ℕ) : ℝ) ≤ 4 * X ^ (1 + ε₁) := by
      have hLX : (L : ℝ) ≤ X := le_trans hL_bd.2 (by
        calc X ^ (1 - 10 * ε₁) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
          _ = X := Real.rpow_one X)
      have hL1 : ((J' * L : ℕ) : ℝ) ≤ X ^ (1 + ε₁ / 2) := by
        push_cast
        calc (J' : ℝ) * (L : ℝ) ≤ X ^ (ε₁ / 2) * X := mul_le_mul hJ'_le hLX (Nat.cast_nonneg _) (by positivity)
          _ = X ^ (1 + ε₁ / 2) := by rw [mul_comm, hX_rpow1]
      have : ((2 * K * J' + J' * L * (T + 1) : ℕ) : ℝ) =
          2 * ((K * J' : ℕ) : ℝ) + ((T * L * J' : ℕ) : ℝ) + ((J' * L : ℕ) : ℝ) := by push_cast; ring
      linarith
    have ha : (3 : ℝ) ^ (2 * K * J' + J' * L * (T + 1)) ≤ Real.exp (8 * X ^ (1 + ε₁)) :=
      pow_le_exp_of_log_le (by norm_num) (by nlinarith only [he1, hlog3, hlog3_nn])
    have hb : (2 : ℝ) ^ (S_card + 1) ≤ Real.exp (3 * X ^ (1 + ε₁)) := by
      refine pow_le_exp_of_log_le (by norm_num) ?_
      have hS' : ((S_card + 1 : ℕ) : ℝ) ≤ 3 * X ^ (1 + ε₁) := by
        have hS1 : (S_card : ℝ) ≤ 2 * ((K * J' : ℕ) : ℝ) := by
          have : S_card ≤ 2 * (K * J') := by rw [← mul_assoc]; exact hS
          exact_mod_cast this
        push_cast; linarith
      nlinarith only [hS', hlog2, hlog2_nn]
    calc _ ≤ Real.exp (8 * X ^ (1 + ε₁)) * Real.exp (3 * X ^ (1 + ε₁)) := mul_le_mul ha hb (by positivity) (by positivity)
      _ = Real.exp (11 * X ^ (1 + ε₁)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (16 * X ^ (1 + ε₁)) := Real.exp_le_exp.mpr (by linarith [Real.rpow_pos_of_pos hX_pos (1 + ε₁)])
  have hf2 : ((2 * K + 1 : ℕ) : ℝ) ^ T * ((L + 1 : ℕ) : ℝ) ^ T ≤ Real.exp (4 * X ^ (1 + ε₁)) := by
    have hT_leX : (T : ℝ) ≤ X := le_trans hT_bd.2 (by
      calc X ^ (5 * ε₁) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X := Real.rpow_one X)
    have h2K1 : ((2 * K + 1 : ℕ) : ℝ) ≤ 4 * X ^ (1 + ε₁ / 2) := by push_cast; linarith [hK.2.1]
    have hL1 : ((L + 1 : ℕ) : ℝ) ≤ 4 * X ^ (1 + ε₁ / 2) := by
      have hLX : (L : ℝ) ≤ X := le_trans hL_bd.2 (by
        calc X ^ (1 - 10 * ε₁) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
          _ = X := Real.rpow_one X)
      push_cast; linarith
    have ha : ((2 * K + 1 : ℕ) : ℝ) ^ T ≤ Real.exp (2 * X ^ (1 + ε₁)) :=
      pow_le_exp_of_log_le (by positivity) (by
        have hlg := hlog4X (by positivity) h2K1
        calc (T : ℝ) * Real.log ((2 * K + 1 : ℕ) : ℝ) ≤ X ^ (1 + ε₁ / 2) * (2 * X ^ (ε₁ / 2)) :=
              mul_le_mul (le_trans hT_leX hX_le_12) hlg (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 _)) (by positivity)
          _ = 2 * X ^ (1 + ε₁) := by linarith [hmulX])
    have hb : ((L + 1 : ℕ) : ℝ) ^ T ≤ Real.exp (2 * X ^ (1 + ε₁)) :=
      pow_le_exp_of_log_le (by positivity) (by
        have hlg := hlog4X (by positivity) hL1
        calc (T : ℝ) * Real.log ((L + 1 : ℕ) : ℝ) ≤ X ^ (1 + ε₁ / 2) * (2 * X ^ (ε₁ / 2)) :=
              mul_le_mul (le_trans hT_leX hX_le_12) hlg (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 _)) (by positivity)
          _ = 2 * X ^ (1 + ε₁) := by linarith [hmulX])
    calc _ ≤ Real.exp (2 * X ^ (1 + ε₁)) * Real.exp (2 * X ^ (1 + ε₁)) := mul_le_mul ha hb (by positivity) (by positivity)
      _ = Real.exp (4 * X ^ (1 + ε₁)) := by rw [← Real.exp_add]; congr 1; ring
  have hf3 : (2 : ℝ) ^ (2 * K * J' + J' * L * T) *
      (((2 * K + 1 : ℕ) : ℝ) ^ T * ((L + 1 : ℕ) : ℝ) ^ T *
        (2 : ℝ) ^ (T * L) * ((T * L * J' + 1 : ℕ) : ℝ) ^ (T * L * J') *
        (2 : ℝ) ^ (T * L * J') * ((M_p + 1 : ℕ) : ℝ) ^ (T * L * J') *
        (max 1 V) ^ (T * L * J')) ≤ Real.exp (18 * X ^ (1 + ε₁)) := by
    rw [max_eq_right hV.1]
    have ha : (2 : ℝ) ^ (2 * K * J' + J' * L * T) ≤ Real.exp (3 * X ^ (1 + ε₁)) := by
      refine pow_le_exp_of_log_le (by norm_num) ?_
      have hle : ((2 * K * J' + J' * L * T : ℕ) : ℝ) ≤ 3 * X ^ (1 + ε₁) := by
        have : ((2 * K * J' + J' * L * T : ℕ) : ℝ) = 2 * ((K * J' : ℕ) : ℝ) + ((T * L * J' : ℕ) : ℝ) := by
          push_cast; ring
        linarith
      nlinarith only [hle, hlog2, hlog2_nn]
    have hb : (2 : ℝ) ^ (T * L) ≤ Real.exp (X ^ (1 + ε₁)) :=
      pow_le_exp_of_log_le (by norm_num) (by
        have hle : ((T * L : ℕ) : ℝ) ≤ X ^ (1 + ε₁) := le_trans hTL_le (le_trans hX_le_12 hX1e)
        nlinarith only [hle, hlog2, hlog2_nn])
    have hc : ((T * L * J' + 1 : ℕ) : ℝ) ^ (T * L * J') ≤ Real.exp (2 * X ^ (1 + ε₁)) := by
      refine pow_le_exp_of_log_le (by positivity) ?_
      have h1 : ((T * L * J' + 1 : ℕ) : ℝ) ≤ 4 * X ^ (1 + ε₁ / 2) := by
        have h1le : (1 : ℝ) ≤ X ^ (1 + ε₁ / 2) := le_trans (by norm_num) (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith))
        have : ((T * L * J' + 1 : ℕ) : ℝ) = ((T * L * J' : ℕ) : ℝ) + 1 := by push_cast; ring
        linarith
      have hlg := hlog4X (by positivity) h1
      calc ((T * L * J' : ℕ) : ℝ) * Real.log ((T * L * J' + 1 : ℕ) : ℝ)
          ≤ X ^ (1 + ε₁ / 2) * (2 * X ^ (ε₁ / 2)) :=
            mul_le_mul hTLJ_le hlg (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 _)) (by positivity)
        _ = 2 * X ^ (1 + ε₁) := by linarith [hmulX]
    have hd : (2 : ℝ) ^ (T * L * J') ≤ Real.exp (X ^ (1 + ε₁)) :=
      pow_le_exp_of_log_le (by norm_num) (by
        have hle : ((T * L * J' : ℕ) : ℝ) ≤ X ^ (1 + ε₁) := le_trans hTLJ_le hX1e
        nlinarith only [hle, hlog2, hlog2_nn])
    have he : ((M_p + 1 : ℕ) : ℝ) ^ (T * L * J') ≤ Real.exp (2 * X ^ (1 + ε₁)) := by
      refine pow_le_exp_of_log_le (by positivity) ?_
      have hlg := hlog4X (by positivity) hMp_le
      calc ((T * L * J' : ℕ) : ℝ) * Real.log ((M_p + 1 : ℕ) : ℝ)
          ≤ X ^ (1 + ε₁ / 2) * (2 * X ^ (ε₁ / 2)) :=
            mul_le_mul hTLJ_le hlg (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 _)) (by positivity)
        _ = 2 * X ^ (1 + ε₁) := by linarith [hmulX]
    have hf : V ^ (T * L * J') ≤ Real.exp (X ^ (1 + ε₁)) := by
      refine pow_le_exp_of_log_le (by linarith [hV.1]) ?_
      calc ((T * L * J' : ℕ) : ℝ) * Real.log V ≤ X ^ (1 + ε₁ / 2) * X ^ (ε₁ / 2) :=
            mul_le_mul hTLJ_le hlogV (Real.log_nonneg hV.1) (by positivity)
        _ = X ^ (1 + ε₁) := hmulX
    calc _ ≤ Real.exp (3 * X ^ (1 + ε₁)) *
            (Real.exp (4 * X ^ (1 + ε₁)) * Real.exp (X ^ (1 + ε₁)) * Real.exp (2 * X ^ (1 + ε₁)) *
              Real.exp (X ^ (1 + ε₁)) * Real.exp (2 * X ^ (1 + ε₁)) * Real.exp (X ^ (1 + ε₁))) := by
            gcongr
      _ = Real.exp (14 * X ^ (1 + ε₁)) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (18 * X ^ (1 + ε₁)) := Real.exp_le_exp.mpr (by linarith [Real.rpow_pos_of_pos hX_pos (1 + ε₁)])
  have hf45 := pilatte_prop91_rem_hf45 hε hε_le hH hJ0 hJ hJ'0 hJ'le
  have hnn2 : 0 ≤ ((2 * K + 1 : ℕ) : ℝ) ^ T * ((L + 1 : ℕ) : ℝ) ^ T := by positivity
  have hnn3 : 0 ≤ (2 : ℝ) ^ (2 * K * J' + J' * L * T) *
      (((2 * K + 1 : ℕ) : ℝ) ^ T * ((L + 1 : ℕ) : ℝ) ^ T *
        (2 : ℝ) ^ (T * L) * ((T * L * J' + 1 : ℕ) : ℝ) ^ (T * L * J') *
        (2 : ℝ) ^ (T * L * J') * ((M_p + 1 : ℕ) : ℝ) ^ (T * L * J') *
        (max 1 V) ^ (T * L * J')) := by positivity
  have hnn45 : 0 ≤ (2 : ℝ) ^ R_max * ((R_max * J' : ℕ) : ℝ) ^ (R_max * J') *
      ((((R_max + 1 : ℕ) : ℝ) ^ 20 * ((R_max * J' : ℕ) : ℝ) ^ 2) ^ (T / 10)) *
      (max 1 V) ^ (R_max * J') * ((2 + X) / pilatteH0 ε₁ H) ^ (T / 10) := by
    have : 0 < pilatteH0 ε₁ H := by unfold pilatteH0; positivity
    positivity
  have hmid : (((2 * K + 1 : ℕ) : ℝ) ^ T * ((L + 1 : ℕ) : ℝ) ^ T) *
      ((2 : ℝ) ^ (2 * K * J' + J' * L * T) *
        (((2 * K + 1 : ℕ) : ℝ) ^ T * ((L + 1 : ℕ) : ℝ) ^ T *
          (2 : ℝ) ^ (T * L) * ((T * L * J' + 1 : ℕ) : ℝ) ^ (T * L * J') *
          (2 : ℝ) ^ (T * L * J') * ((M_p + 1 : ℕ) : ℝ) ^ (T * L * J') *
          (max 1 V) ^ (T * L * J'))) ≤ Real.exp (4 * X ^ (1 + ε₁)) * Real.exp (18 * X ^ (1 + ε₁)) :=
    mul_le_mul hf2 hf3 hnn3 (by positivity)
  have hsieve_le : sieveRemainderBound J' K L T (pilatteH0 ε₁ H) (H : ℝ) V ≤
      (Real.exp (4 * X ^ (1 + ε₁)) * Real.exp (18 * X ^ (1 + ε₁))) * Real.exp (-(38 * X ^ (1 + ε₁))) :=
    mul_le_mul hmid hf45 hnn45 (by positivity)
  have hsieve_nn : 0 ≤ sieveRemainderBound J' K L T (pilatteH0 ε₁ H) (H : ℝ) V :=
    mul_nonneg (mul_nonneg hnn2 hnn3) hnn45
  calc _ ≤ Real.exp (16 * X ^ (1 + ε₁)) *
            ((Real.exp (4 * X ^ (1 + ε₁)) * Real.exp (18 * X ^ (1 + ε₁))) *
              Real.exp (-(38 * X ^ (1 + ε₁)))) := mul_le_mul hf1 hsieve_le hsieve_nn (by positivity)
    _ = Real.exp 0 := by simp only [← Real.exp_add]; congr 1; ring
    _ = 1 := Real.exp_zero

/-- Concrete non-vacuity witness instantiating `pilatte_prop91_params` at `ε₁ = 1 / 2000, J = J' = 1, U_card = 0`. -/
example {H : ℕ}
    (hH : Real.exp (Real.exp (1000 / (1 / 2000 : ℝ) ^ 2)) ≤ (H : ℝ))
    (hJ : (1 : ℝ) ≤ (1 / 2000 : ℝ) ^ 2 * Real.log (Real.log (H : ℝ))) :
    1 ≤ pilatteTCut (1 / 2000) H :=
  (pilatte_prop91_params (by norm_num) le_rfl hH hJ le_rfl (Nat.zero_le _)).1

end

end BallotBessel.PilatteTrace
