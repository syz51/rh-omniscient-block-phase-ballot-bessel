/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HadamardBFH.T2A_BFHLemma21
import FormalMath.Zeta23.ChebyshevPart2

/-!
# Track 3B — Mertens Second Theorem & Prime-Sum Upper Bounds (`T3B_PrimeMomentsPart1A`)

Pure-Mathlib prime-sum upper bounds via discrete summation by parts from
`Zeta23.Cheb.mertensFirst` and `Zeta23.Cheb.sum_vonMangoldt_le`:
1. `sum_inv_prime_Ioc_le`: `∑_{y < p ≤ z} 1 / p ≤ log (log z / log y) + 32 / log y` (`e⁴ ≤ y ≤ z`)
2. `sum_inv_prime_le`: `∑_{p ≤ x} 1 / p ≤ log (log x) + 64` (`2 ≤ x`)
3. `sum_inv_prime_rpow_le`: `∑_{p ≤ x} p^{-(1 + 2α)} ≤ log (min (log x) (1 / α)) + 90` (`0 < α ≤ 1/2`)
4. `abs_ccPrimeSum_le`: `|ccPrimeSum x lam t| ≤ 46 * √x / log x` (`2 ≤ x`, `lambda_unit ≤ lam`)
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset

namespace HardGapBarrier1.HarperComb

noncomputable section

/-- Elementary inequality `1 / m ≤ log m - log (m - 1)` for `m ≥ 2`. -/
lemma inv_nat_le_log_sub_pred {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
  have hdiv : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
    rw [hcast]; field_simp [hm_pos.ne']
  have hexp : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
    rw [hdiv]; linarith [Real.add_one_le_exp (-(1 / (m : ℝ)))]
  have hlog := Real.log_le_log (div_pos hm1_pos hm_pos) hexp
  rw [Real.log_div hm1_pos.ne' hm_pos.ne', Real.log_exp] at hlog
  linarith

/-- Discrete telescoping bound `∑_{m ∈ Ico a b} 1 / m ≤ log ((b - 1) / (a - 1))` for `2 ≤ a < b`. -/
lemma sum_inv_Ico_le_log {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) ≤
      Real.log (((b - 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) := by
  have h1 : ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) ≤
      ∑ m ∈ Finset.Ico a b, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun m hm => inv_nat_le_log_sub_pred (le_trans ha (Finset.mem_Ico.mp hm).1)
  have htel : ∑ m ∈ Finset.Ico a b, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) =
      Real.log ((b - 1 : ℕ) : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := by
    have hshift : ∑ m ∈ Finset.Ico a b, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Ico (a - 1) (b - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨k + 1, by rw [Finset.mem_Ico]; omega, by omega⟩
      · intro m hm; rw [Finset.mem_Ico] at hm
        rw [show m - 1 + 1 = m by omega]
    rw [hshift, Finset.sum_Ico_sub (f := fun k : ℕ => Real.log (k : ℝ)) (by omega)]
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
  have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
  rw [htel, ← Real.log_div hb1_pos.ne' ha1_pos.ne'] at h1
  exact h1

/-- Discrete Abel summation bound: if `|E m| ≤ K` for all `m`, then
`∑_{m ∈ Ico a b} (1 / m) * (E (m + 1) - E m) ≤ 2 * K / a` for `1 ≤ a ≤ b`. -/
lemma sum_inv_mul_diff_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {K : ℝ} (hK : 0 ≤ K)
    (E : ℕ → ℝ) (hE : ∀ m, |E m| ≤ K) :
    ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) * (E (m + 1) - E m) ≤ 2 * K / (a : ℝ) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp; positivity
  have habel : ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) * (E (m + 1) - E m) =
      (1 : ℝ) / ((b - 1 : ℕ) : ℝ) * E b - (1 : ℝ) / (a : ℝ) * E a +
      ∑ m ∈ Finset.Ico (a + 1) b, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) * E m := by
    have hsplit : ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) * (E (m + 1) - E m) =
        (∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) * E (m + 1)) -
        (∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) * E m) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
    have hs1 : ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) * E (m + 1) =
        (1 : ℝ) / ((b - 1 : ℕ) : ℝ) * E b +
        ∑ m ∈ Finset.Ico (a + 1) b, (1 : ℝ) / ((m - 1 : ℕ) : ℝ) * E m := by
      have hsh : ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) * E (m + 1) =
          ∑ k ∈ Finset.Ico (a + 1) (b + 1), (1 : ℝ) / ((k - 1 : ℕ) : ℝ) * E k := by
        refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
        · intro m₁ _ m₂ _ h; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨k - 1, by rw [Finset.mem_Ico]; omega, by omega⟩
        · intro m _; simp
      rw [hsh, Finset.sum_Ico_succ_top (by omega : a + 1 ≤ b), add_comm]
    have hs2 : ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) * E m =
        (1 : ℝ) / (a : ℝ) * E a + ∑ m ∈ Finset.Ico (a + 1) b, (1 : ℝ) / (m : ℝ) * E m :=
      Finset.sum_eq_sum_Ico_succ_bot hlt _
    rw [hsplit, hs1, hs2]
    have hsub : (∑ m ∈ Finset.Ico (a + 1) b, (1 : ℝ) / ((m - 1 : ℕ) : ℝ) * E m) -
        (∑ m ∈ Finset.Ico (a + 1) b, (1 : ℝ) / (m : ℝ) * E m) =
        ∑ m ∈ Finset.Ico (a + 1) b, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) * E m := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
    linarith
  rw [habel]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
  have h1 : (1 : ℝ) / ((b - 1 : ℕ) : ℝ) * E b ≤ (1 : ℝ) / ((b - 1 : ℕ) : ℝ) * K :=
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hE b)) (by positivity)
  have h2 : -((1 : ℝ) / (a : ℝ) * E a) ≤ (1 : ℝ) / (a : ℝ) * K := by
    have := (abs_le.mp (hE a)).1
    have hmul := mul_le_mul_of_nonneg_left (show -E a ≤ K by linarith) (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ))
    linarith
  have h3 : ∑ m ∈ Finset.Ico (a + 1) b, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) * E m ≤
      ∑ m ∈ Finset.Ico (a + 1) b, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) * K := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_ge : a + 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hpos : 0 ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) := by
      have h1' : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have h2' : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
      linarith [one_div_le_one_div_of_le h1' h2']
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hE m)) hpos
  have htel3 : ∑ m ∈ Finset.Ico (a + 1) b, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) * K =
      ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((b - 1 : ℕ) : ℝ)) * K := by
    rw [← Finset.sum_mul]
    congr 1
    have hsh : ∑ m ∈ Finset.Ico (a + 1) b, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) =
        -(∑ k ∈ Finset.Ico a (b - 1), ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨k + 1, by rw [Finset.mem_Ico]; omega, by omega⟩
      · intro m hm; rw [Finset.mem_Ico] at hm
        rw [show m - 1 + 1 = m by omega]; ring
    rw [hsh, Finset.sum_Ico_sub (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (by omega)]
    ring
  rw [htel3] at h3
  linarith [show (1 : ℝ) / (a : ℝ) * K + (1 : ℝ) / (a : ℝ) * K = 2 * K / (a : ℝ) by ring]

/-- **Mertens Second-Theorem Interval Upper Bound:**
For `exp 4 ≤ y ≤ z`, `∑_{y < p ≤ z} 1 / p ≤ log (log z / log y) + 32 / log y`. -/
theorem sum_inv_prime_Ioc_le {y z : ℝ} (hy : Real.exp 4 ≤ y) (hyz : y ≤ z) :
    ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log z / Real.log y) + 32 / Real.log y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) hy
  have hz_pos : 0 < z := lt_of_lt_of_le hy_pos hyz
  have hly_ge4 : 4 ≤ Real.log y := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hy
  have hlz_ge : Real.log y ≤ Real.log z := Real.log_le_log hy_pos hyz
  set a : ℕ := ⌈Real.log y⌉₊ - 1
  set b : ℕ := ⌈Real.log z⌉₊
  have hceil_y : 4 ≤ ⌈Real.log y⌉₊ := by
    have : (4 : ℝ) ≤ (⌈Real.log y⌉₊ : ℝ) := hly_ge4.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hceil_le : ⌈Real.log y⌉₊ ≤ ⌈Real.log z⌉₊ := Nat.ceil_mono hlz_ge
  have ha3 : 3 ≤ a := by omega
  have hab : a < b := by omega
  have ha_ge : Real.log y - 1 ≤ (a : ℝ) := by
    have h1 : Real.log y ≤ (⌈Real.log y⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : (a : ℝ) = (⌈Real.log y⌉₊ : ℝ) - 1 := Nat.cast_sub (by omega)
    linarith
  have ha_half : Real.log y / 2 ≤ (a : ℝ) := by linarith
  have ha1_ge : Real.log y - 2 ≤ ((a - 1 : ℕ) : ℝ) := by
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := Nat.cast_sub (by omega)
    linarith
  have hb1_le : ((b - 1 : ℕ) : ℝ) ≤ Real.log z := by
    have hlt : ((b - 1 : ℕ) : ℝ) < Real.log z := (Nat.lt_ceil).mp (by omega : b - 1 < ⌈Real.log z⌉₊)
    exact hlt.le
  set S : Finset ℕ := (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime
  set g : ℕ → ℕ := fun p => ⌈Real.log (p : ℝ)⌉₊ - 1
  have hmaps : ∀ p ∈ S, g p ∈ Finset.Ico a b := by
    intro p hp
    obtain ⟨hpIoc, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hpIoc
    have hpy : y < (p : ℝ) := (Nat.floor_lt hy_pos.le).mp hlo
    have hpz : (p : ℝ) ≤ z := le_trans (by exact_mod_cast hhi) (Nat.floor_le hz_pos.le)
    have hlp_gt : Real.log y < Real.log (p : ℝ) := Real.log_lt_log hy_pos hpy
    have hlp_le : Real.log (p : ℝ) ≤ Real.log z := Real.log_le_log (by exact_mod_cast hpr.pos) hpz
    have hc1 : ⌈Real.log y⌉₊ ≤ ⌈Real.log (p : ℝ)⌉₊ := Nat.ceil_mono hlp_gt.le
    have hc2 : ⌈Real.log (p : ℝ)⌉₊ ≤ ⌈Real.log z⌉₊ := Nat.ceil_mono hlp_le
    rw [Finset.mem_Ico]; dsimp only [g]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hblock : ∀ m ∈ Finset.Ico a b,
      ∑ p ∈ S.filter (fun p => g p = m), (1 : ℝ) / (p : ℝ) ≤
        (1 : ℝ) / (m : ℝ) * (Zeta23.Cheb.Msum (Real.exp ((m + 1 : ℕ) : ℝ)) -
          Zeta23.Cheb.Msum (Real.exp (m : ℝ))) := by
    intro m hm
    have hm_ge : 3 ≤ m := le_trans ha3 (Finset.mem_Ico.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    set F : Finset ℕ := S.filter (fun p => g p = m)
    have hsub : F ⊆ Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊ := by
      intro p hp
      obtain ⟨hpS, hcl⟩ := Finset.mem_filter.mp hp
      have hpr := (Finset.mem_filter.mp hpS).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
      have hceil_pos : 1 ≤ ⌈Real.log (p : ℝ)⌉₊ := Nat.ceil_pos.mpr hlp_pos
      have hceil_eq : ⌈Real.log (p : ℝ)⌉₊ = m + 1 := by dsimp only [g] at hcl; omega
      have hlp_gt : (m : ℝ) < Real.log (p : ℝ) := (Nat.lt_ceil).mp (by omega : m < ⌈Real.log (p : ℝ)⌉₊)
      have hlp_le : Real.log (p : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by rw [← hceil_eq]; exact Nat.le_ceil _
      have hexp_lt : Real.exp (m : ℝ) < (p : ℝ) := by
        rw [← Real.exp_log hp_pos]; exact Real.exp_lt_exp.mpr hlp_gt
      have hexp_le : (p : ℝ) ≤ Real.exp ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.mpr hlp_le
      rw [Finset.mem_Ioc]
      exact ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr hexp_lt, Nat.le_floor hexp_le⟩
    have hterm : ∀ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / (m : ℝ) * (Λ p / (p : ℝ)) := by
      intro p hp
      obtain ⟨hpS, hcl⟩ := Finset.mem_filter.mp hp
      have hpr := (Finset.mem_filter.mp hpS).2
      have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
      have hceil_pos : 1 ≤ ⌈Real.log (p : ℝ)⌉₊ := Nat.ceil_pos.mpr hlp_pos
      have hlp_gt : (m : ℝ) < Real.log (p : ℝ) := (Nat.lt_ceil).mp (by dsimp only [g] at hcl; omega)
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      have hratio : (1 : ℝ) ≤ Real.log (p : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr hlp_gt.le
      calc (1 : ℝ) / (p : ℝ) = 1 * (1 / (p : ℝ)) := (one_mul _).symm
        _ ≤ (Real.log (p : ℝ) / (m : ℝ)) * (1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (1 : ℝ) / (m : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
    have hmsum_diff : Zeta23.Cheb.Msum (Real.exp ((m + 1 : ℕ) : ℝ)) -
          Zeta23.Cheb.Msum (Real.exp (m : ℝ)) =
        ∑ n ∈ Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊, Λ n / (n : ℝ) := by
      rw [Zeta23.Cheb.Msum_eq_Ioc, Zeta23.Cheb.Msum_eq_Ioc]
      have hle : ⌊Real.exp (m : ℝ)⌋₊ ≤ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊ :=
        Nat.floor_le_floor (Real.exp_le_exp.mpr (by push_cast; linarith))
      have hcon := Finset.sum_Ioc_consecutive (fun n : ℕ => Λ n / (n : ℝ)) (Nat.zero_le _) hle
      linarith
    calc ∑ p ∈ F, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ F, (1 : ℝ) / (m : ℝ) * (Λ p / (p : ℝ)) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) / (m : ℝ) * ∑ p ∈ F, Λ p / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 : ℝ) / (m : ℝ) * ∑ n ∈ Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊, Λ n / (n : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)) (by positivity)
      _ = (1 : ℝ) / (m : ℝ) * (Zeta23.Cheb.Msum (Real.exp ((m + 1 : ℕ) : ℝ)) -
            Zeta23.Cheb.Msum (Real.exp (m : ℝ))) := by rw [hmsum_diff]
  let E : ℕ → ℝ := fun m => Zeta23.Cheb.Msum (Real.exp (m : ℝ)) - (m : ℝ)
  have hE_le : ∀ m : ℕ, |E m| ≤ 6 := fun m => by
    have hmert := Zeta23.Cheb.mertensFirst (x := Real.exp (m : ℝ)) (Real.one_le_exp (Nat.cast_nonneg m))
    rw [← Zeta23.Cheb.Msum_eq_Ioc, Real.log_exp] at hmert
    have hlog4 : Real.log 4 + 4 ≤ 6 := by
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith
    exact hmert.trans hlog4
  have hdiff_E : ∀ m : ℕ,
      Zeta23.Cheb.Msum (Real.exp ((m + 1 : ℕ) : ℝ)) - Zeta23.Cheb.Msum (Real.exp (m : ℝ)) =
        1 + (E (m + 1) - E m) := fun m => by
    dsimp only [E]; push_cast; ring
  have hstep1 : ∑ m ∈ Finset.Ico a b,
      ∑ p ∈ S.filter (fun p => g p = m), (1 : ℝ) / (p : ℝ) ≤
      (∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ)) +
      (∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) * (E (m + 1) - E m)) := by
    calc _ ≤ ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) * (1 + (E (m + 1) - E m)) :=
          Finset.sum_le_sum fun m hm => by rw [← hdiff_E m]; exact hblock m hm
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
  have hmain := sum_inv_Ico_le_log (by omega : 2 ≤ a) hab
  have herr := sum_inv_mul_diff_le (by omega : 1 ≤ a) hab.le (by norm_num : (0 : ℝ) ≤ 6) E hE_le
  have hmain_log : Real.log (((b - 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log z / Real.log y) + 4 / Real.log y := by
    have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
    have hly_pos : 0 < Real.log y := by linarith
    have hlz_pos : 0 < Real.log z := by linarith
    have h1 : ((b - 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ) ≤ Real.log z / (Real.log y - 2) :=
      div_le_div₀ (by positivity) hb1_le (by linarith) ha1_ge
    have h2 : Real.log z / (Real.log y - 2) = (Real.log z / Real.log y) * (Real.log y / (Real.log y - 2)) := by
      field_simp [hly_pos.ne', (show Real.log y - 2 ≠ 0 by linarith)]
    have h3 : Real.log y / (Real.log y - 2) ≤ Real.exp (4 / Real.log y) := by
      have hlin : Real.log y / (Real.log y - 2) ≤ 1 + 4 / Real.log y := by
        rw [div_le_iff₀ (by linarith : 0 < Real.log y - 2)]
        have hmul : (1 + 4 / Real.log y) * (Real.log y - 2) = Real.log y + 2 - 8 / Real.log y := by
          field_simp [hly_pos.ne']; ring
        have h8 : 8 / Real.log y ≤ 2 := (div_le_iff₀ hly_pos).mpr (by linarith)
        linarith
      exact hlin.trans (by linarith [Real.add_one_le_exp (4 / Real.log y)])
    have h4 : ((b - 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ) ≤ (Real.log z / Real.log y) * Real.exp (4 / Real.log y) := by
      calc _ ≤ Real.log z / (Real.log y - 2) := h1
        _ = (Real.log z / Real.log y) * (Real.log y / (Real.log y - 2)) := h2
        _ ≤ (Real.log z / Real.log y) * Real.exp (4 / Real.log y) :=
            mul_le_mul_of_nonneg_left h3 (div_nonneg hlz_pos.le hly_pos.le)
    have hlog4 := Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < b - 1)) ha1_pos) h4
    rw [Real.log_mul (div_pos hlz_pos hly_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog4
    exact hlog4
  have herr_ly : 2 * 6 / (a : ℝ) ≤ 24 / Real.log y := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ)) (by linarith : 0 < Real.log y)]
    linarith
  have hly_nn : 0 ≤ 4 / Real.log y := by positivity
  have h32 : 4 / Real.log y + 24 / Real.log y + 4 / Real.log y = 32 / Real.log y := by ring
  linarith

/-- **Mertens Second-Theorem Global Upper Bound:**
For every `x ≥ 2`, `∑_{p ≤ x} 1 / p ≤ log (log x) + 64`. -/
theorem sum_inv_prime_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log x) + 64 := by
  have he4_lt : Real.exp 4 < 55 := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have hsq : Real.exp 1 ^ 2 < 7.4 := by nlinarith [Real.exp_pos 1]
    nlinarith [sq_nonneg (Real.exp 1)]
  have hsmall : ∀ N : ℕ, N ≤ 55 →
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 55 := by
    intro N hN
    calc ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) :=
          Finset.sum_le_sum fun p hp => by
            have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
            exact (div_le_one (by linarith)).mpr h1
      _ = (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) := by simp
      _ ≤ ((Finset.Icc 2 N).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ (N : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 2 ≤ N)
      _ ≤ 55 := by exact_mod_cast hN
  by_cases hx4 : x ≤ Real.exp 4
  · have hfl : ⌊x⌋₊ ≤ 55 := Nat.floor_le_of_le (by push_cast; linarith)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogx : (1 / 2 : ℝ) ≤ Real.log x := hlog2.trans (Real.log_le_log (by norm_num) hx)
    have hll : -1 ≤ Real.log (Real.log x) := by
      have h1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      calc (-1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
        _ ≤ Real.log (Real.log x) := Real.log_le_log (Real.exp_pos _) (h1.trans hlogx)
    linarith [hsmall ⌊x⌋₊ hfl]
  · push Not at hx4
    have hfl_le : ⌊Real.exp 4⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hx4.le
    have hfl55 : ⌊Real.exp 4⌋₊ ≤ 55 := Nat.floor_le_of_le (by push_cast; linarith)
    have hpart : (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime =
        (Finset.Icc 2 ⌊Real.exp 4⌋₊).filter Nat.Prime ∪
        (Finset.Ioc ⌊Real.exp 4⌋₊ ⌊x⌋₊).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h2, hx'⟩, hp⟩; by_cases hle : p ≤ ⌊Real.exp 4⌋₊
        · exact Or.inl ⟨⟨h2, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hx'⟩, hp⟩
      · rintro (⟨⟨h2, hle⟩, hp⟩ | ⟨⟨hgt, hx'⟩, hp⟩)
        · exact ⟨⟨h2, le_trans hle hfl_le⟩, hp⟩
        · have : 2 ≤ ⌊Real.exp 4⌋₊ := Nat.le_floor (by
            have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            exact this.trans (Real.exp_le_exp.mpr (by norm_num)))
          exact ⟨⟨by omega, hx'⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 2 ⌊Real.exp 4⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊Real.exp 4⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    rw [hpart, Finset.sum_union hdisj]
    have hhi := sum_inv_prime_Ioc_le le_rfl hx4.le
    rw [Real.log_exp] at hhi
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hdiv : Real.log (Real.log x / 4) = Real.log (Real.log x) - Real.log 4 :=
      Real.log_div (Real.log_pos (by linarith)).ne' (by norm_num)
    rw [hdiv] at hhi
    linarith [hsmall ⌊Real.exp 4⌋₊ hfl55, hhi, hlog4_pos]

/-- **Damped Prime Reciprocal Sum (`∑_{p ≤ x} p^{-(1 + 2α)}`):**
For `0 < α ≤ 1 / 2` and `2 ≤ x`,
`∑_{p ≤ x} p^{-(1 + 2α)} ≤ log (min (log x) (1 / α)) + 90`. -/
theorem sum_inv_prime_rpow_le {x α : ℝ} (hx : 2 ≤ x) (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) :
    ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, (p : ℝ) ^ (-(1 + 2 * α)) ≤
      Real.log (min (Real.log x) (1 / α)) + 90 := by
  have h1α_ge2 : (2 : ℝ) ≤ 1 / α := (le_div_iff₀ hα0).mpr (by linarith)
  set Y : ℝ := min x (Real.exp (1 / α)) with hY_def
  have hY_ge2 : 2 ≤ Y := le_min hx (by
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      _ ≤ Real.exp (1 / α) := Real.exp_le_exp.mpr (by linarith))
  have hY_le_x : Y ≤ x := min_le_left _ _
  have hlogY : Real.log Y = min (Real.log x) (1 / α) := by
    rw [hY_def]
    rcases le_total x (Real.exp (1 / α)) with hle | hge
    · rw [min_eq_left hle, min_eq_left]
      calc Real.log x ≤ Real.log (Real.exp (1 / α)) := Real.log_le_log (by linarith) hle
        _ = 1 / α := Real.log_exp _
    · rw [min_eq_right hge, Real.log_exp, min_eq_right]
      calc 1 / α = Real.log (Real.exp (1 / α)) := (Real.log_exp _).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hge
  have hpart : (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime =
      (Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊Y⌋₊ ⌊x⌋₊).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    have hfl : ⌊Y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hY_le_x
    have hfl2 : 2 ≤ ⌊Y⌋₊ := Nat.le_floor hY_ge2
    constructor
    · rintro ⟨⟨h2, hx'⟩, hp⟩; by_cases hle : p ≤ ⌊Y⌋₊
      · exact Or.inl ⟨⟨h2, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hx'⟩, hp⟩
    · rintro (⟨⟨h2, hle⟩, hp⟩ | ⟨⟨hgt, hx'⟩, hp⟩)
      · exact ⟨⟨h2, le_trans hle hfl⟩, hp⟩
      · exact ⟨⟨by omega, hx'⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊Y⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  rw [hpart, Finset.sum_union hdisj]
  have h1 : ∑ p ∈ (Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime, (p : ℝ) ^ (-(1 + 2 * α)) ≤
      Real.log (Real.log Y) + 64 := by
    calc _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ ≤ Real.log (Real.log Y) + 64 := sum_inv_prime_le hY_ge2
  have h2 : ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊x⌋₊).filter Nat.Prime, (p : ℝ) ^ (-(1 + 2 * α)) ≤ 26 := by
    by_cases hYeq : x ≤ Real.exp (1 / α)
    · have hfl : ⌊Y⌋₊ = ⌊x⌋₊ := by rw [hY_def, min_eq_left hYeq]
      rw [hfl, Finset.Ioc_self]; simp
    · push Not at hYeq
      have hY_exp : Y = Real.exp (1 / α) := by rw [hY_def, min_eq_right hYeq.le]
      have htail_le : ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊x⌋₊).filter Nat.Prime, (p : ℝ) ^ (-(1 + 2 * α)) ≤
          α * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (n : ℝ) ^ (-(1 + 2 * α)) := by
        rw [Finset.mul_sum]
        have hsub : (Finset.Ioc ⌊Y⌋₊ ⌊x⌋₊).filter Nat.Prime ⊆ Finset.Icc 1 ⌊x⌋₊ := fun p hp => by
          obtain ⟨hpIoc, hpr⟩ := Finset.mem_filter.mp hp
          rw [Finset.mem_Icc]; exact ⟨hpr.pos, (Finset.mem_Ioc.mp hpIoc).2⟩
        refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ => mul_nonneg hα0.le (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
        obtain ⟨hpIoc, hpr⟩ := Finset.mem_filter.mp hp
        have hpY : Y < (p : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hpIoc).1
        have hlp : 1 / α < Real.log (p : ℝ) := by
          rw [← Real.log_exp (1 / α), ← hY_exp]; exact Real.log_lt_log (by linarith) hpY
        have hαlp : 1 ≤ α * Real.log (p : ℝ) := by have := (div_lt_iff₀ hα0).mp hlp; linarith
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, ← mul_assoc]
        calc (p : ℝ) ^ (-(1 + 2 * α)) = 1 * (p : ℝ) ^ (-(1 + 2 * α)) := (one_mul _).symm
          _ ≤ (α * Real.log (p : ℝ)) * (p : ℝ) ^ (-(1 + 2 * α)) :=
              mul_le_mul_of_nonneg_right hαlp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      set J := Nat.log 2 ⌊x⌋₊ + 1
      have hmaps : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, Nat.log 2 n ∈ Finset.range J := fun n hn => by
        rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_Icc.mp hn).2)
      have hdyad : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (n : ℝ) ^ (-(1 + 2 * α)) ≤
          ∑ j ∈ Finset.range J, 12 * ((2 : ℝ) ^ (-(2 * α))) ^ j := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum fun j _ => ?_
        set F := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.log 2 n = j)
        have hsubF : F ⊆ Finset.Ioc 0 (2 ^ (j + 1)) := fun n hn => by
          obtain ⟨hnIcc, hlj⟩ := Finset.mem_filter.mp hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
          rw [Finset.mem_Ioc]
          exact ⟨by omega, (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le.trans (by rw [hlj])⟩
        have htermF : ∀ n ∈ F, Λ n * (n : ℝ) ^ (-(1 + 2 * α)) ≤
            Λ n * ((2 : ℝ) ^ j) ^ (-(1 + 2 * α)) := fun n hn => by
          obtain ⟨hnIcc, hlj⟩ := Finset.mem_filter.mp hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
          have hge : 2 ^ j ≤ n := by rw [← hlj]; exact Nat.pow_log_le_self 2 (by omega)
          refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hge) (by linarith)
        have hcheb := Zeta23.Cheb.sum_vonMangoldt_le (x := ((2 ^ (j + 1) : ℕ) : ℝ)) (by positivity)
        rw [Nat.floor_natCast] at hcheb
        have h46 : Real.log 4 + 4 ≤ 6 := by
          have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have h4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
          linarith
        have hpsi : ∑ n ∈ Finset.Ioc 0 (2 ^ (j + 1)), Λ n ≤ 12 * (2 : ℝ) ^ j := by
          have hcast : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by push_cast; ring
          rw [hcast] at hcheb; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
        have hpow_alg : 12 * (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-(1 + 2 * α)) =
            12 * ((2 : ℝ) ^ (-(2 * α))) ^ j := by
          have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
          rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul h2pos.le, mul_assoc,
            ← Real.rpow_add h2pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 * α))) j,
            ← Real.rpow_mul h2pos.le]
          congr 2; ring
        calc ∑ n ∈ F, Λ n * (n : ℝ) ^ (-(1 + 2 * α))
            ≤ ∑ n ∈ F, Λ n * ((2 : ℝ) ^ j) ^ (-(1 + 2 * α)) := Finset.sum_le_sum htermF
          _ = (∑ n ∈ F, Λ n) * ((2 : ℝ) ^ j) ^ (-(1 + 2 * α)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ n ∈ Finset.Ioc 0 (2 ^ (j + 1)), Λ n) * ((2 : ℝ) ^ j) ^ (-(1 + 2 * α)) :=
              mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsubF fun _ _ _ =>
                ArithmeticFunction.vonMangoldt_nonneg) (Real.rpow_nonneg (by positivity) _)
          _ ≤ (12 * (2 : ℝ) ^ j) * ((2 : ℝ) ^ j) ^ (-(1 + 2 * α)) :=
              mul_le_mul_of_nonneg_right hpsi (Real.rpow_nonneg (by positivity) _)
          _ = 12 * ((2 : ℝ) ^ (-(2 * α))) ^ j := hpow_alg
      set r : ℝ := (2 : ℝ) ^ (-(2 * α))
      have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
      have hr_eq : r = Real.exp (-(2 * α * Real.log 2)) := by
        dsimp only [r]; rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
      have h2αl2_pos : 0 < 2 * α * Real.log 2 := mul_pos (by linarith) (Real.log_pos (by norm_num))
      have h2αl2_le1 : 2 * α * Real.log 2 ≤ 1 := by
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith
      have h1mr : α * Real.log 2 ≤ 1 - r := by
        rw [hr_eq]
        have h1' : 1 + 2 * α * Real.log 2 ≤ Real.exp (2 * α * Real.log 2) := by
          linarith [Real.add_one_le_exp (2 * α * Real.log 2)]
        have h2' : Real.exp (-(2 * α * Real.log 2)) ≤ 1 / (1 + 2 * α * Real.log 2) := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) h1'
        have h3' : α * Real.log 2 ≤ 1 - 1 / (1 + 2 * α * Real.log 2) := by
          have hden : 0 < 1 + 2 * α * Real.log 2 := by linarith
          rw [show 1 - 1 / (1 + 2 * α * Real.log 2) = (2 * α * Real.log 2) / (1 + 2 * α * Real.log 2) by
            field_simp [hden.ne']; ring, le_div_iff₀ hden]
          nlinarith
        linarith
      have hr_lt1 : r < 1 := by linarith [mul_pos hα0 (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      have hgeo : ∑ j ∈ Finset.range J, 12 * r ^ j ≤ 12 / (1 - r) := by
        rw [← Finset.mul_sum, geom_sum_eq hr_lt1.ne]
        have h1' : (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) := by
          have hne : 1 - r ≠ 0 := by linarith
          have hne' : r - 1 ≠ 0 := by linarith
          field_simp [hne, hne']; ring
        rw [h1']
        have hnum : 1 - r ^ J ≤ 1 := by linarith [pow_nonneg hr0 J]
        calc 12 * ((1 - r ^ J) / (1 - r)) ≤ 12 * (1 / (1 - r)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by linarith)) (by norm_num)
          _ = 12 / (1 - r) := by ring
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊x⌋₊).filter Nat.Prime, (p : ℝ) ^ (-(1 + 2 * α))
          ≤ α * (12 / (1 - r)) := htail_le.trans (mul_le_mul_of_nonneg_left (hdyad.trans hgeo) hα0.le)
        _ ≤ α * (12 / (α * Real.log 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1mr) hα0.le
        _ = 12 / Real.log 2 := by field_simp [hα0.ne']
        _ ≤ 26 := (div_le_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
  rw [← hlogY]; linarith

/-- Direct bound on `|ccPrimeSum x lam t|` for `2 ≤ x` and `lambda_unit ≤ lam` via
`Zeta23.Cheb.sum_vonMangoldt_div_sqrt_mul_log_le` and `w_lambda_le_one_of_ge_lambda_unit`. -/
theorem abs_ccPrimeSum_le {x lam : ℝ} (hx : 2 ≤ x) (hlam : lambda_unit ≤ lam) (t : ℝ) :
    |HadamardBFH.ccPrimeSum x lam t| ≤ 46 * Real.sqrt x / Real.log x := by
  unfold HadamardBFH.ccPrimeSum
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlam_pos : 0 < lam := lt_of_lt_of_le lambda_unit_pos hlam
  have h1 : |∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
      (Λ n / Real.log n) * w_lambda lam (Real.log n / Real.log x) *
        (Real.cos (t * Real.log n) / Real.sqrt n)| ≤
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : Finset.Icc 2 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊x⌋₊ := fun n hn => by
      rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioc]; omega
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun n hn _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by
          have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
          exact_mod_cast hn1))))
    obtain ⟨hn2, hnx⟩ := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hnx_r : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (Nat.floor_le (by linarith))
    have hu0 : 0 < Real.log (n : ℝ) / Real.log x := div_pos hlogn hL
    have hu1 : Real.log (n : ℝ) / Real.log x ≤ 1 := (div_le_one hL).mpr (Real.log_le_log hn_pos hnx_r)
    have hw0 : 0 ≤ w_lambda lam (Real.log (n : ℝ) / Real.log x) := w_lambda_nonneg hlam_pos hu0 hu1
    have hw1 : w_lambda lam (Real.log (n : ℝ) / Real.log x) ≤ 1 :=
      HadamardBFH.w_lambda_le_one_of_ge_lambda_unit hlam hu0 hu1
    rw [abs_mul, abs_mul, abs_div, abs_div,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hlogn,
      abs_of_nonneg hw0, abs_of_pos (Real.sqrt_pos.mpr hn_pos)]
    calc (Λ n / Real.log n) * w_lambda lam (Real.log n / Real.log x) * (|Real.cos (t * Real.log n)| / Real.sqrt n)
        ≤ (Λ n / Real.log n) * 1 * (1 / Real.sqrt n) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hw1 (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogn.le)
          · exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
          · positivity
          · positivity
      _ = Λ n / (Real.sqrt n * Real.log n) := by ring
  have hcheb := Zeta23.Cheb.sum_vonMangoldt_div_sqrt_mul_log_le hx
  have hconst : 4 * Real.log 4 + 40 ≤ 46 := by
    have h2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith
  calc _ ≤ (4 * Real.log 4 + 40) * Real.sqrt x / Real.log x := h1.trans hcheb
    _ ≤ 46 * Real.sqrt x / Real.log x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)) hL.le

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Mertens prime reciprocal sum at `x = 10` and `abs_ccPrimeSum_le` at `x = 4`. -/
example :
    (∑ p ∈ (Finset.Icc 2 ⌊(10 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log 10) + 64 ∧
    |HadamardBFH.ccPrimeSum 4 lambda_unit 0| ≤ 46 * Real.sqrt 4 / Real.log 4 :=
  ⟨sum_inv_prime_le (by norm_num), abs_ccPrimeSum_le (by norm_num) le_rfl 0⟩

end HardGapBarrier1.HarperComb
