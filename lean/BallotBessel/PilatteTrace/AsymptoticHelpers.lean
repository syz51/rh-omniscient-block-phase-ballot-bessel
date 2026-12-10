/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.ParamsAndPrimeFamily
import BallotBessel.PilatteWalks.ProhibitedSeq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §13.3 Asymptotic Helpers & Parameter Schedule

Defines the explicit natural-number parameter schedule (`K, L, U_cut, T_cut, t_pred, m₀, m₁, s_tri`)
for Pilatte's regime (`0 < ε₁ ≤ 1/2000`, `exp(exp(1000 / ε₁²)) ≤ H`, `1 ≤ J ≤ ε₁² log log H`,
`1 ≤ J'`, `StrictMono idx : Fin J' → Fin J`, `exp((log H)^(201/100)) ≤ N`), and proves the core
elementary real-analysis inequalities (`X^α ≥ 10^20`, `log X ≤ X^(ε₁/2)`, `1 ≤ V ≤ X^(ε₁/2)`,
`|±D| ≤ 2H`, `∏ dStarSet ≤ H^(R*J')`, `H^(M) ≤ N`) used to discharge every bound in §13.3.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open scoped BigOperators
open Finset Real BallotBessel.PilatteWalks

noncomputable section

/-! ### 1. Pilatte §13.3 Parameter Schedule -/

/-- Walk half-length `K := ⌊log H⌋₊`. -/
def pilatteK (H : ℕ) : ℕ := ⌊Real.log (H : ℝ)⌋₊

/-- Prohibited-sequence cutoff `L := ⌊K^(1 - 10 ε₁)⌋₊`. -/
def pilatteL (ε₁ : ℝ) (H : ℕ) : ℕ := ⌊((pilatteK H : ℝ) ^ (1 - 10 * ε₁))⌋₊

/-- Unlit threshold `U_cut := ⌊K^(3 ε₁)⌋₊`. -/
def pilatteUCut (ε₁ : ℝ) (H : ℕ) : ℕ := ⌊((pilatteK H : ℝ) ^ (3 * ε₁))⌋₊

/-- Sieve tree depth `T_cut := ⌊K^(5 ε₁)⌋₊`. -/
def pilatteTCut (ε₁ : ℝ) (H : ℕ) : ℕ := ⌊((pilatteK H : ℝ) ^ (5 * ε₁))⌋₊

/-- Predictability threshold `t_pred := ⌊K^(3/10)⌋₊`. -/
def pilatteTPred (H : ℕ) : ℕ := ⌊((pilatteK H : ℝ) ^ (3 / 10 : ℝ))⌋₊

/-- Prop. 12.10 pattern scale `m₀ := ⌊K^(1/44)⌋₊`. -/
def pilatteM0 (H : ℕ) : ℕ := ⌊((pilatteK H : ℝ) ^ (1 / 44 : ℝ))⌋₊

/-- Post-unlit-avoidance scale `m₁ := ⌊K^(1/54)⌋₊`. -/
def pilatteM1 (H : ℕ) : ℕ := ⌊((pilatteK H : ℝ) ^ (1 / 54 : ℝ))⌋₊

/-- Triangular constraint scale `s_tri := ⌊K^(1/120)⌋₊`. -/
def pilatteSTri (H : ℕ) : ℕ := ⌊((pilatteK H : ℝ) ^ (1 / 120 : ℝ))⌋₊

/-! ### 2. Elementary Real-Analysis Utilities -/

lemma sq_le_exp_of_ge_nine {u : ℝ} (hu : 9 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h1 : u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
  have h2 : (u / 3) ^ 2 ≤ Real.exp (u / 3) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have h9 : (9 : ℝ) ≤ Real.exp (u / 3) := by
    have hq : (7 / 4 : ℝ) ≤ Real.exp (u / 12) := by linarith [Real.add_one_le_exp (u / 12)]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 4) hq 4
    have hexp : Real.exp (u / 12) ^ 4 = Real.exp (u / 3) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp] at hp; linarith [show (9 : ℝ) ≤ (7 / 4 : ℝ) ^ 4 by norm_num]
  have hmul := mul_le_mul h2 h9 (by norm_num) (by positivity)
  have hexp3 : Real.exp (u / 3) ^ 2 * Real.exp (u / 3) = Real.exp u := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [hexp3] at hmul
  linarith

/-! ### 3. Core Bounds in Pilatte's Regime -/

lemma pilatte_H_ge_200 {ε₁ : ℝ} {H : ℕ} (_hε : 0 < ε₁) (_hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ)) :
    Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ) := by
  refine le_trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_)) hH
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε₁)

lemma pilatte_logX_ge {ε₁ : ℝ} {H : ℕ} (_hε : 0 < ε₁)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ)) :
    1000 / ε₁ ^ 2 ≤ Real.log (Real.log (H : ℝ)) := by
  have hX : Real.exp (1000 / ε₁ ^ 2) ≤ Real.log (H : ℝ) := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hH
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX

lemma pilatte_logX_ge_4e9 {ε₁ : ℝ} {H : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ)) :
    (4000000000 : ℝ) ≤ Real.log (Real.log (H : ℝ)) := by
  have h1 := pilatte_logX_ge hε hH
  have hsq : ε₁ ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := pow_le_pow_left₀ hε.le hε_le 2
  have h2 : (4000000000 : ℝ) ≤ 1000 / ε₁ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith
  linarith

lemma pilatte_X_pos {ε₁ : ℝ} {H : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ)) :
    (10 : ℝ) ^ 20 ≤ Real.log (H : ℝ) := by
  have h1 : Real.exp (4000000000 : ℝ) ≤ Real.log (H : ℝ) := by
    have hX_pos : (0 : ℝ) < Real.log (H : ℝ) := by
      have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH
      exact lt_of_lt_of_le (Real.exp_pos _) (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hH)
    simpa [Real.exp_log hX_pos] using Real.exp_le_exp.mpr (pilatte_logX_ge_4e9 hε hε_le hH)
  have h2 : (10 : ℝ) ^ 20 ≤ Real.exp (4000000000 : ℝ) := by
    have ha : (10 : ℝ) ≤ Real.exp (200000000 : ℝ) := by linarith [Real.add_one_le_exp (200000000 : ℝ)]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) ha 20
    have he : Real.exp (200000000 : ℝ) ^ 20 = Real.exp (4000000000 : ℝ) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rwa [he] at hp
  linarith

lemma pilatte_X_rpow_ge_1e20 {ε₁ : ℝ} {H : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    {α : ℝ} (hα : 1 / 1000 ≤ α) :
    (10 : ℝ) ^ 20 ≤ (Real.log (H : ℝ)) ^ α := by
  have hX_pos : (0 : ℝ) < Real.log (H : ℝ) := lt_of_lt_of_le (by positivity) (pilatte_X_pos hε hε_le hH)
  rw [Real.rpow_def_of_pos hX_pos]
  have h4e6 : (4000000 : ℝ) ≤ Real.log (Real.log (H : ℝ)) * α := by
    have := pilatte_logX_ge_4e9 hε hε_le hH; nlinarith
  have h10 : (10 : ℝ) ^ 20 ≤ Real.exp (4000000 : ℝ) := by
    have ha : (10 : ℝ) ≤ Real.exp (200000 : ℝ) := by linarith [Real.add_one_le_exp (200000 : ℝ)]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) ha 20
    have he : Real.exp (200000 : ℝ) ^ 20 = Real.exp (4000000 : ℝ) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rwa [he] at hp
  exact le_trans h10 (Real.exp_le_exp.mpr h4e6)

lemma pilatte_X_rpow_eps_half_ge {ε₁ : ℝ} {H : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ)) :
    (10 : ℝ) ^ 20 ≤ (Real.log (H : ℝ)) ^ (ε₁ / 2) := by
  have hX_pos : (0 : ℝ) < Real.log (H : ℝ) := lt_of_lt_of_le (by positivity) (pilatte_X_pos hε hε_le hH)
  rw [Real.rpow_def_of_pos hX_pos]
  have hlog := pilatte_logX_ge hε hH
  have hu : (1000000 : ℝ) ≤ Real.log (Real.log (H : ℝ)) * (ε₁ / 2) := by
    have h1 : 500 / ε₁ ≤ Real.log (Real.log (H : ℝ)) * (ε₁ / 2) := by
      have : 1000 / ε₁ ^ 2 * (ε₁ / 2) = 500 / ε₁ := by field_simp; ring
      rw [← this]; exact mul_le_mul_of_nonneg_right hlog (by positivity)
    have h2 : (1000000 : ℝ) ≤ 500 / ε₁ := by rw [le_div_iff₀ hε]; linarith
    linarith
  have h10 : (10 : ℝ) ^ 20 ≤ Real.exp (1000000 : ℝ) := by
    have ha : (10 : ℝ) ≤ Real.exp (50000 : ℝ) := by linarith [Real.add_one_le_exp (50000 : ℝ)]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) ha 20
    have he : Real.exp (50000 : ℝ) ^ 20 = Real.exp (1000000 : ℝ) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rwa [he] at hp
  exact le_trans h10 (Real.exp_le_exp.mpr hu)

lemma pilatte_logX_le_rpow_eps_half {ε₁ : ℝ} {H : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ)) :
    Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ (ε₁ / 2) := by
  have hX_pos : (0 : ℝ) < Real.log (H : ℝ) := lt_of_lt_of_le (by positivity) (pilatte_X_pos hε hε_le hH)
  set y := Real.log (Real.log (H : ℝ))
  set u := y * (ε₁ / 2)
  have hlog : 1000 / ε₁ ^ 2 ≤ y := pilatte_logX_ge hε hH
  have hu_ge : 500 / ε₁ ≤ u := by
    have : 1000 / ε₁ ^ 2 * (ε₁ / 2) = 500 / ε₁ := by field_simp; ring
    rw [← this]; exact mul_le_mul_of_nonneg_right hlog (by positivity)
  have hu9 : 9 ≤ u := by
    have : (1000000 : ℝ) ≤ 500 / ε₁ := by rw [le_div_iff₀ hε]; linarith
    linarith
  have hy_le : y ≤ u ^ 2 := by
    have h2 : 2 / ε₁ ≤ u := by
      have : 2 / ε₁ ≤ 500 / ε₁ := div_le_div_of_nonneg_right (by norm_num) hε.le
      linarith
    have hy_eq : y = (2 / ε₁) * u := by dsimp only [u]; field_simp
    rw [hy_eq, sq]; exact mul_le_mul_of_nonneg_right h2 (by linarith)
  rw [Real.rpow_def_of_pos hX_pos]
  exact le_trans hy_le (sq_le_exp_of_ge_nine hu9)

lemma pilatte_K_bounds {ε₁ : ℝ} {H : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ)) :
    Real.log (H : ℝ) - 1 < (pilatteK H : ℝ) ∧ (pilatteK H : ℝ) ≤ Real.log (H : ℝ) ∧
    Real.log (H : ℝ) / 2 ≤ (pilatteK H : ℝ) ∧ 1 ≤ pilatteK H := by
  have hX := pilatte_X_pos hε hε_le hH
  have hX_nn : 0 ≤ Real.log (H : ℝ) := by positivity
  have hlo : Real.log (H : ℝ) - 1 < (pilatteK H : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (H : ℝ)); unfold pilatteK; linarith
  have hhi : (pilatteK H : ℝ) ≤ Real.log (H : ℝ) := Nat.floor_le hX_nn
  have hhalf : Real.log (H : ℝ) / 2 ≤ (pilatteK H : ℝ) := by linarith [show (2 : ℝ) ≤ Real.log (H : ℝ) by linarith]
  have hK1 : 1 ≤ pilatteK H := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have : (pilatteK H : ℝ) = 0 := by simp [h0]
    linarith [show (1 : ℝ) < (pilatteK H : ℝ) by linarith]
  exact ⟨hlo, hhi, hhalf, hK1⟩

lemma pilatte_V_bounds {ε₁ : ℝ} {H J : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) :
    1 ≤ pilatteVMax ε₁ H J ∧ pilatteVMax ε₁ H J ≤ Real.log (Real.log (H : ℝ)) ∧
    pilatteVMax ε₁ H J ≤ (Real.log (H : ℝ)) ^ (ε₁ / 2) := by
  have h23 := pilatte_lemma_2_3 hε (by linarith) (pilatte_H_ge_200 hε hε_le hH) hJ0 hJ
  have hVj_err := h23.2.2.2.1
  have hH0_log : Real.log (pilatteH0 ε₁ H) = (Real.log (H : ℝ)) ^ (1 - ε₁) := by
    unfold pilatteH0; exact Real.log_exp _
  have hH0_big : (1000 : ℝ) ≤ Real.log (pilatteH0 ε₁ H) := by
    rw [hH0_log]
    exact le_trans (by norm_num : (1000 : ℝ) ≤ (10 : ℝ) ^ 20)
      (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith))
  have herr_le1 : 32 / Real.log (pilatteH0 ε₁ H) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ0
  have hlow_j : ∀ j < J, 1 ≤ pilatteVj ε₁ H J j := fun j hj => by
    have h1 := (abs_le.mp (hVj_err j hj)).1
    have hratio : 1 / (2 * ε₁) ≤ ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 2 * (J : ℝ) ≤ 2 * (ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) := by linarith
      nlinarith
    have h1000 : (1000 : ℝ) ≤ 1 / (2 * ε₁) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hhi_j : ∀ j < J, pilatteVj ε₁ H J j ≤ Real.log (Real.log (H : ℝ)) := fun j hj => by
    have h1 := (abs_le.mp (hVj_err j hj)).2
    have hlogX := pilatte_logX_ge_4e9 hε hε_le hH
    have hmain : ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ)) ≤ Real.log (Real.log (H : ℝ)) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hV_lo : 1 ≤ pilatteVMax ε₁ H J := by
    unfold pilatteVMax; rw [dite_eq_left (by omega)]
    exact le_trans (hlow_j 0 (by omega)) (Finset.le_sup' (pilatteVj ε₁ H J) (Finset.mem_range.mpr (by omega)))
  have hV_hi : pilatteVMax ε₁ H J ≤ Real.log (Real.log (H : ℝ)) := by
    unfold pilatteVMax; rw [dite_eq_left (by omega)]
    exact Finset.sup'_le _ _ fun j hj => hhi_j j (Finset.mem_range.mp hj)
  exact ⟨hV_lo, hV_hi, le_trans hV_hi (pilatte_logX_le_rpow_eps_half hε hε_le hH)⟩

lemma pilatte_J'_le_J {J J' : ℕ} {idx : Fin J' → Fin J} (hidx : StrictMono idx) : J' ≤ J := by
  have := Fintype.card_le_of_injective idx hidx.injective
  simpa using this

lemma pilatte_J'_le_rpow {ε₁ : ℝ} {H J J' : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) (hJ'le : J' ≤ J) :
    (J' : ℝ) ≤ (Real.log (H : ℝ)) ^ (ε₁ / 2) := by
  have hlogX_nn : 0 ≤ Real.log (Real.log (H : ℝ)) := by linarith [pilatte_logX_ge_4e9 hε hε_le hH]
  have hJ'_le_J : (J' : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ'le
  have hε2 : ε₁ ^ 2 ≤ 1 := by nlinarith
  exact le_trans hJ'_le_J (le_trans hJ (le_trans (mul_le_of_le_one_left hlogX_nn hε2)
    (pilatte_logX_le_rpow_eps_half hε hε_le hH)))

/-! ### 4. Product & Cardinality Bounds for Sub-Selected Prime Families -/

lemma pilatte_primeProducts_le_H {ε₁ : ℝ} {H J J' : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    {idx : Fin J' → Fin J} (hidx : StrictMono idx) :
    ∀ d ∈ primeProducts (fun k => pilattePrimeSet ε₁ H J (idx k).1), d ≤ H := by
  have h23 := pilatte_lemma_2_3 hε (by linarith) (pilatte_H_ge_200 hε hε_le hH) hJ0 hJ
  have hH0_log : Real.log (pilatteH0 ε₁ H) = (Real.log (H : ℝ)) ^ (1 - ε₁) := by
    unfold pilatteH0; exact Real.log_exp _
  have hH0_big : (1000 : ℝ) ≤ Real.log (pilatteH0 ε₁ H) := by
    rw [hH0_log]; exact le_trans (by norm_num : (1000 : ℝ) ≤ (10 : ℝ) ^ 20)
      (pilatte_X_rpow_ge_1e20 hε hε_le hH (by linarith))
  have hne : ∀ j : Fin J, (pilattePrimeSet ε₁ H J j.1).Nonempty := fun j => by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hVj0 : pilatteVj ε₁ H J j.1 = 0 := by unfold pilatteVj; simp [hemp]
    have h1 := (abs_le.mp (h23.2.2.2.1 j.1 j.2)).1
    have hratio : 1 / (2 * ε₁) ≤ ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h1000 : (1000 : ℝ) ≤ 1 / (2 * ε₁) := by rw [le_div_iff₀ (by positivity)]; linarith
    have herr : 32 / Real.log (pilatteH0 ε₁ H) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  intro d hd
  obtain ⟨f, hf, rfl⟩ := mem_primeProducts_iff.mp hd
  classical
  let g : Fin J → ℕ := fun j =>
    if h : ∃ k : Fin J', idx k = j then f (Classical.choose h) else (hne j).choose
  have hg : ∀ j : Fin J, g j ∈ pilattePrimeSet ε₁ H J j.1 := fun j => by
    dsimp only [g]; split_ifs with h
    · have hk := hf (Classical.choose h)
      rwa [Classical.choose_spec h] at hk
    · exact (hne j).choose_spec
  have hprod_lt : (∏ j : Fin J, (g j : ℝ)) < (H : ℝ) := (h23.2.2.1 g hg).1
  have hle_prod : (∏ k : Fin J', f k) ≤ ∏ j : Fin J, g j := by
    have himg : (∏ k : Fin J', f k) = ∏ j ∈ Finset.univ.image idx, g j := by
      rw [Finset.prod_image (fun _ _ _ _ h => hidx.injective h)]
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [g]
      have hex : ∃ k' : Fin J', idx k' = idx k := ⟨k, rfl⟩
      rw [dite_eq_left hex, hidx.injective (Classical.choose_spec hex)]
    rw [himg]
    have hge1 : ∀ j ∈ (Finset.univ : Finset (Fin J)), 1 ≤ g j := fun j _ =>
      ((h23.2.1 j.1 j.2 (g j) (hg j)).1).one_le
    have := Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ (Finset.univ.image idx))
      (fun j hj _ => hge1 j hj)
    exact this
  have hnat : (∏ k : Fin J', f k : ℝ) < (H : ℝ) := by
    calc (∏ k : Fin J', f k : ℝ) ≤ (∏ j : Fin J, g j : ℝ) := by exact_mod_cast hle_prod
      _ = ∏ j : Fin J, (g j : ℝ) := by rfl
      _ < (H : ℝ) := hprod_lt
  exact Nat.le_of_lt (by exact_mod_cast hnat)

lemma pilatte_signedPrimeProducts_card_le {J' H : ℕ} {P : Fin J' → Finset ℕ} {H₀ H' V : ℝ}
    (hP : PrimeFamily P H₀ H' V) (hHmax : ∀ d ∈ primeProducts P, d ≤ H) :
    (signedPrimeProducts P).card ≤ 2 * H := by
  have hsub : primeProducts P ⊆ Finset.Icc 1 H := fun d hd => by
    refine Finset.mem_Icc.mpr ⟨?_, hHmax d hd⟩
    obtain ⟨f, hf, rfl⟩ := mem_primeProducts_iff.mp hd
    exact Finset.one_le_prod fun j _ => (hP.1 j (f j) (hf j)).1.one_le
  have hcard1 : (primeProducts P).card ≤ H := by
    calc (primeProducts P).card ≤ (Finset.Icc 1 H).card := Finset.card_le_card hsub
      _ = H := by simp
  have hcard2 : (signedPrimeProducts P).card ≤ 2 * (primeProducts P).card := by
    unfold signedPrimeProducts
    calc ((primeProducts P).image (fun d : ℕ => (d : ℤ)) ∪
            (primeProducts P).image (fun d : ℕ => -(d : ℤ))).card
        ≤ ((primeProducts P).image (fun d : ℕ => (d : ℤ))).card +
            ((primeProducts P).image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
      _ ≤ (primeProducts P).card + (primeProducts P).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (primeProducts P).card := by ring
  omega

lemma pilatte_prod_dStarSet_le_H_pow {J' R : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH : 1 ≤ H) {d : Fin R → ℤ}
    (hd : ∀ i, d i ∈ signedPrimeProducts P) :
    ((∏ p ∈ dStarSet P d, p : ℕ) : ℝ) ≤ H ^ (R * J') := by
  have hcard : (dStarSet P d).card ≤ R * J' := by
    unfold dStarSet
    calc (Finset.univ.image (fun ij : Fin R × Fin J' => dPrime P (d ij.1) ij.2)).card
        ≤ (Finset.univ : Finset (Fin R × Fin J')).card := Finset.card_image_le
      _ = R * J' := by simp
  have hle : ((∏ p ∈ dStarSet P d, p : ℕ) : ℝ) ≤ H ^ (dStarSet P d).card := by
    rw [Nat.cast_prod]
    calc ∏ p ∈ dStarSet P d, (p : ℝ)
        ≤ ∏ _p ∈ dStarSet P d, H := by
          gcongr with p hp
          obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hp
          exact (hP.1 ij.2 _ (prime_dvd_natAbs_unique hP (hd ij.1) ij.2).1).2.2.le
      _ = H ^ (dStarSet P d).card := by simp
  exact le_trans hle (pow_le_pow_right₀ hH hcard)

lemma pilatte_H_pow_le_N {ε₁ : ℝ} {H N M : ℕ} (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hN : Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ (N : ℝ))
    (hM : (M : ℝ) ≤ (Real.log (H : ℝ)) ^ (101 / 100 : ℝ)) :
    (H : ℝ) ^ M ≤ (N : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH
  have hX_pos : (0 : ℝ) < Real.log (H : ℝ) := lt_of_lt_of_le (by positivity) (pilatte_X_pos hε hε_le hH)
  have hHM : (H : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log (H : ℝ)) := by
    rw [← Real.exp_log hH_pos, ← Real.exp_nat_mul]; congr 1; rw [Real.log_exp]
  rw [hHM]
  refine le_trans (Real.exp_le_exp.mpr ?_) hN
  calc (M : ℝ) * Real.log (H : ℝ)
      ≤ (Real.log (H : ℝ)) ^ (101 / 100 : ℝ) * (Real.log (H : ℝ)) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hM hX_pos.le
    _ = (Real.log (H : ℝ)) ^ (201 / 100 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num

/-- Concrete non-vacuity witness for `sq_le_exp_of_ge_nine` and `pilatte_K_bounds` at `ε₁ = 1 / 2000`. -/
example {H : ℕ}
    (hH : Real.exp (Real.exp (1000 / (1 / 2000 : ℝ) ^ 2)) ≤ (H : ℝ)) :
    (9 : ℝ) ^ 2 ≤ Real.exp 9 ∧ 1 ≤ pilatteK H :=
  ⟨sq_le_exp_of_ge_nine le_rfl, (pilatte_K_bounds (by norm_num) le_rfl hH).2.2.2⟩

end

end BallotBessel.PilatteTrace
