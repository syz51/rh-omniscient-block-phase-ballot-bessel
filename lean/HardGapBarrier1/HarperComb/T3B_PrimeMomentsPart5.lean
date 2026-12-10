/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart4B

/-!
# Track 3B — Prime-Square Dyadic Shell Bounds (`T3B_PrimeMomentsPart5`)

Proves elementary telescoping/geometric helpers and all prime-square dyadic shell diagonal,
length, and Chebyshev decay bounds:
1. `sum_inv_sq_Ioc_le`, `sum_exp_neg_Icc_le_one`, `sum_two_rpow_neg_tenth_le`.
2. `sqShell_diag_le`: `∑_{p ∈ sqShell x m} ‖c_{p²}‖² / p² ≤ 2^{-m}`.
3. `sqSmallR`, `sqLargeR`, `sqSmall_decay_le`, `sqLarge_decay_le`, and length bounds
   `sqSmallLen_le`, `sqLargeLen_le` (`≤ T₀^{2/25}`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Elementary Telescoping & Geometric Helper Lemmas -/

/-- Telescoping bound `∑_{n ∈ Ioc a b} 1 / n² ≤ 1 / a` for `1 ≤ a`. -/
lemma sum_inv_sq_Ioc_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / (a : ℝ) := by
  by_cases hab : b ≤ a
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hab
    have hterm : ∀ n ∈ Finset.Ioc a b,
        (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := fun n hn => by
      have hn_gt : a < n := (Finset.mem_Ioc.mp hn).1
      have hn1 : 1 ≤ n - 1 := by omega
      have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
      have h2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hcast, div_sub_div _ _ (by linarith) h2.ne', one_mul, mul_one,
        show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) h2) (by nlinarith)
    have htele : ∑ n ∈ Finset.Ioc a b, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
        (1 : ℝ) / (a : ℝ) - (1 : ℝ) / (b : ℝ) := by
      have hrew : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
      rw [hrew]
      have hshift : ∑ n ∈ Finset.Ico (a + 1) (b + 1), ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
          ∑ k ∈ Finset.Ico a b, ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Ico] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Ico] at hn₁ hn₂; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro n hn; rw [Finset.mem_Ico] at hn; congr 3; omega
      rw [hshift]
      have hsub := Finset.sum_Ico_sub (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hab.le
      have hneg : ∑ k ∈ Finset.Ico a b, ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          -(∑ i ∈ Finset.Ico a b, ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) - (1 : ℝ) / (i : ℝ))) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    calc ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Ioc a b, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (1 : ℝ) / (a : ℝ) - (1 : ℝ) / (b : ℝ) := htele
      _ ≤ (1 : ℝ) / (a : ℝ) := by linarith [show (0 : ℝ) ≤ (1 : ℝ) / (b : ℝ) by positivity]

/-- Geometric bound `∑_{n ∈ Icc a b} exp(-n) ≤ 1` for `1 ≤ a`. -/
lemma sum_exp_neg_Icc_le_one {a b : ℕ} (ha : 1 ≤ a) :
    ∑ n ∈ Finset.Icc a b, Real.exp (-(n : ℝ)) ≤ 1 := by
  have hsub : Finset.Icc a b ⊆ Finset.Ico 1 (b + 1) := fun n hn => by
    rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ico]; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans ?_
  have hrew : ∑ n ∈ Finset.Ico 1 (b + 1), Real.exp (-(n : ℝ)) =
      Real.exp (-1) * ∑ k ∈ Finset.range b, (Real.exp (-1)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Ico] at hn₁ hn₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro n hn
      rw [Finset.mem_Ico] at hn
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [Nat.cast_sub hn.1]; push_cast; ring
  rw [hrew]
  have hne : Real.exp (-1) ≠ 1 := by
    intro h; have := congrArg Real.log h; simp at this
  rw [geom_sum_eq hne]
  have he1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have h1m : 1 / 2 < 1 - Real.exp (-1) := by linarith
  have hdiv : ((Real.exp (-1)) ^ b - 1) / (Real.exp (-1) - 1) =
      (1 - (Real.exp (-1)) ^ b) / (1 - Real.exp (-1)) := by
    have h1 : Real.exp (-1) - 1 ≠ 0 := by linarith
    have h2 : 1 - Real.exp (-1) ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  rw [hdiv]
  have hnum : 1 - (Real.exp (-1)) ^ b ≤ 1 := by linarith [pow_nonneg (Real.exp_pos (-1)).le b]
  have hnum0 : 0 ≤ 1 - (Real.exp (-1)) ^ b := by
    have : (Real.exp (-1)) ^ b ≤ 1 := pow_le_one₀ (Real.exp_pos (-1)).le (by linarith)
    linarith
  calc Real.exp (-1) * ((1 - (Real.exp (-1)) ^ b) / (1 - Real.exp (-1)))
      ≤ (1 / 2) * (1 / (1 / 2)) :=
        mul_le_mul he1.le (div_le_div₀ zero_le_one hnum (by norm_num) h1m.le)
          (div_nonneg hnum0 (by linarith)) (by norm_num)
    _ = 1 := by norm_num

/-- Geometric tail `∑_{m ∈ Icc a b} 2^{-m/10} ≤ 16` for any `a b : ℕ`. -/
lemma sum_two_rpow_neg_tenth_le (a b : ℕ) :
    ∑ m ∈ Finset.Icc a b, (2 : ℝ) ^ (-(m : ℝ) / 10) ≤ 16 := by
  have hsub : Finset.Icc a b ⊆ Finset.range (b + 1) := fun m hm =>
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (by norm_num) _).trans ?_
  set r : ℝ := (2 : ℝ) ^ (-(1 / 10 : ℝ))
  have hr_eq : ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℝ) / 10) = r ^ m := fun m => by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  simp_rw [hr_eq]
  have hr_lt : r ≤ 15 / 16 := by
    have h1 : (1 / 2 : ℝ) ≤ (15 / 16 : ℝ) ^ 10 := by norm_num
    have h2 : r ^ (10 : ℕ) = 1 / 2 := by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hgt; push Not at hgt
    have : (15 / 16 : ℝ) ^ 10 < r ^ 10 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  have hr_ne : r ≠ 1 := by linarith
  rw [geom_sum_eq hr_ne]
  have hrew : (r ^ (b + 1) - 1) / (r - 1) = (1 - r ^ (b + 1)) / (1 - r) := by
    have h1 : r - 1 ≠ 0 := by linarith
    have h2 : 1 - r ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  rw [hrew]
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hnum : 1 - r ^ (b + 1) ≤ 1 := by linarith [pow_nonneg hr0 (b + 1)]
  calc (1 - r ^ (b + 1)) / (1 - r) ≤ 1 / (1 / 16) :=
        div_le_div₀ zero_le_one hnum (by norm_num) (by linarith)
    _ = 16 := by norm_num

/-- Geometric tail `∑_{m ∈ Icc a b} 2^{-m} ≤ 1` for `1 ≤ a`. -/
lemma sum_two_rpow_neg_Icc_le_one {a b : ℕ} (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Icc a b, (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 := by
  have hterm : ∀ m ∈ Finset.Icc a b, (2 : ℝ) ^ (-(m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := fun m _ => by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsub : Finset.Icc a b ⊆ Finset.Ico 1 (b + 1) := fun m hm => by
    rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have hrew : ∑ m ∈ Finset.Ico 1 (b + 1), (1 / 2 : ℝ) ^ m =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range b, (1 / 2 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Ico] at hm₁ hm₂; omega
    · intro k hk; rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro m hm; rw [Finset.mem_Ico] at hm
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
  rw [hrew, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h1 : ((1 / 2 : ℝ) ^ b - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ b) := by ring
  rw [h1]
  have : 0 ≤ (1 / 2 : ℝ) ^ b := by positivity
  linarith

/-! ## 2. Prime-Square Dyadic Shell Diagonal, Power & Decay Bounds -/

/-- Prime-square shell diagonal bound: `∑_{p ∈ sqShell x m} ‖c_{p²}‖² / p² ≤ 2^{-m}`. -/
lemma sqShell_diag_le {x α : ℝ} (hx : 2 ≤ x) (hα : 0 ≤ α) (m : ℕ) :
    ∑ p ∈ sqShell x m, ‖ccPrimeSqCoeff x α p‖ ^ 2 / ((p ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
  have hterm : ∀ p ∈ sqShell x m,
      ‖ccPrimeSqCoeff x α p‖ ^ 2 / ((p ^ 2 : ℕ) : ℝ) ≤ (1 / 4 : ℝ) / ((2 : ℝ) ^ m) ^ 2 := fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    have hIoc := Finset.mem_Ioc.mp hmem.1
    have hp_pr := hmem.2
    have hp_sq : p ≤ ⌊Real.sqrt x⌋₊ := hIoc.2.trans (min_le_right _ _)
    have hc : ‖ccPrimeSqCoeff x α p‖ ≤ 1 / 2 := norm_ccPrimeSqCoeff_le hx hα hp_pr.two_le hp_sq
    have hc2 : ‖ccPrimeSqCoeff x α p‖ ^ 2 ≤ 1 / 4 := by
      have : 0 ≤ ‖ccPrimeSqCoeff x α p‖ := norm_nonneg _
      nlinarith
    have hpgt : (2 : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast hIoc.1.le
    have hp2 : ((2 : ℝ) ^ m) ^ 2 ≤ ((p ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hpgt 2
    exact div_le_div₀ (by norm_num) hc2 (by positivity) hp2
  have hcard : (sqShell x m).card ≤ 2 ^ m := by
    have hsub : sqShell x m ⊆ Finset.Ioc (2 ^ m) (2 ^ (m + 1)) := fun p hp => by
      have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨hIoc.1, hIoc.2.trans (min_le_left _ _)⟩
    calc (sqShell x m).card ≤ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).card := Finset.card_le_card hsub
      _ = 2 ^ (m + 1) - 2 ^ m := Nat.card_Ioc _ _
      _ = 2 ^ m := by rw [pow_succ]; omega
  calc ∑ p ∈ sqShell x m, ‖ccPrimeSqCoeff x α p‖ ^ 2 / ((p ^ 2 : ℕ) : ℝ)
      ≤ ∑ _p ∈ sqShell x m, (1 / 4 : ℝ) / ((2 : ℝ) ^ m) ^ 2 := Finset.sum_le_sum hterm
    _ = ((sqShell x m).card : ℝ) * ((1 / 4 : ℝ) / ((2 : ℝ) ^ m) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ m) * ((1 / 4 : ℝ) / ((2 : ℝ) ^ m) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (1 / 4 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
        have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpos]
    _ ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        have : 0 ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
        linarith

/-- Small-shell power `r_m = ⌈2^{5m/8}⌉` for `m₀(k) ≤ m` with `2^m ≤ (log log T₀)^2`. -/
def sqSmallR (m : ℕ) : ℕ :=
  Nat.ceil ((2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8))

/-- Large-shell power `r_m = min ⌈100(k²+k+10) log₂ T₀⌉ ⌊0.04 log T₀ / ((m+1) log 2)⌋`. -/
def sqLargeR (k T₀ : ℝ) (m : ℕ) : ℕ :=
  min (Nat.ceil (100 * (k ^ 2 + k + 10) * Real.log (Real.log T₀)))
      (Nat.floor (0.04 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2)))

/-- Small prime-square shell Chebyshev decay:
`exp(8 k 2^{m/2}) * ((r_m * 2^{-m}) / (2^{-m/10})^2)^{r_m} ≤ 2^{-m}` for all `m ≥ sqStart k`. -/
lemma sqSmall_decay_le {k : ℝ} (hk : 0 < k) {m : ℕ} (hm : sqStart k ≤ m) :
    Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
      (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ (sqSmallR m) ≤
      (2 : ℝ) ^ (-(m : ℝ)) := by
  have hm8 : 8 ≤ m := le_trans (le_max_left _ _) hm
  have hm_r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
  have hr_ge : (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8) ≤ (sqSmallR m : ℝ) := Nat.le_ceil _
  have hr_le : (sqSmallR m : ℝ) ≤ 2 * (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8) := by
    unfold sqSmallR
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8))).le
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8) := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hbase_le : ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2 ≤
      (2 : ℝ) ^ (-(1 / 20 : ℝ) * (m : ℝ)) := by
    have hsq : ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2 = (2 : ℝ) ^ (-(m : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hsq, div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
    calc (sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ) + -(-(m : ℝ) / 5))
        ≤ (2 * (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8)) * (2 : ℝ) ^ (-(m : ℝ) + -(-(m : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_right hr_le (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((5 : ℝ) * (m : ℝ) / 8) + (-(m : ℝ) + -(-(m : ℝ) / 5))) := by
          rw [Real.rpow_one, mul_assoc, ← Real.rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ (1 + ((5 : ℝ) * (m : ℝ) / 8 + (-(m : ℝ) + -(-(m : ℝ) / 5)))) := by
          rw [← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow_le : (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ (sqSmallR m) ≤
      Real.exp (-((1 / 20 : ℝ) * Real.log 2 * (m : ℝ) * (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8))) := by
    refine (pow_le_pow_left₀ (by positivity) hbase_le _).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hprod : (1 / 20 : ℝ) * Real.log 2 * (m : ℝ) * (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8) ≤
        (1 / 20 : ℝ) * Real.log 2 * (m : ℝ) * (sqSmallR m : ℝ) :=
      mul_le_mul_of_nonneg_left hr_ge (by positivity)
    nlinarith
  have hm_big : 1000 * (k + 1) ≤ (2 : ℝ) ^ ((m : ℝ) / 8) := by
    have hc : 8 * Nat.ceil (Real.log (1000 * (k + 1)) / Real.log 2) ≤ m := le_trans (le_max_right _ _) hm
    have hcr : Real.log (1000 * (k + 1)) / Real.log 2 ≤ (m : ℝ) / 8 := by
      have h1 : (Nat.ceil (Real.log (1000 * (k + 1)) / Real.log 2) : ℝ) ≤ (m : ℝ) / 8 := by
        have : (8 : ℝ) * (Nat.ceil (Real.log (1000 * (k + 1)) / Real.log 2) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hc
        linarith
      exact (Nat.le_ceil _).trans h1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num)]
    calc 1000 * (k + 1) = Real.exp (Real.log (1000 * (k + 1))) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log 2 * ((m : ℝ) / 8)) := by
          apply Real.exp_le_exp.mpr
          have := (div_le_iff₀ hlog2).mp hcr
          linarith
  have hsplit_pow : (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8) = (2 : ℝ) ^ ((m : ℝ) / 8) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  conv_rhs => rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.mpr ?_
  rw [hsplit_pow]
  have h2m2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hdec1 : (1 / 20 : ℝ) * (1 / 2 : ℝ) * (m : ℝ) * (1000 * (k + 1)) * (2 : ℝ) ^ ((m : ℝ) / 2) ≤
      (1 / 20 : ℝ) * Real.log 2 * (m : ℝ) * ((2 : ℝ) ^ ((m : ℝ) / 8) * (2 : ℝ) ^ ((m : ℝ) / 2)) := by
    have h1 : (1 / 20 : ℝ) * (1 / 2 : ℝ) * (m : ℝ) ≤ (1 / 20 : ℝ) * Real.log 2 * (m : ℝ) := by nlinarith
    have h2 : 1000 * (k + 1) * (2 : ℝ) ^ ((m : ℝ) / 2) ≤ (2 : ℝ) ^ ((m : ℝ) / 8) * (2 : ℝ) ^ ((m : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hm_big (by positivity)
    calc _ = ((1 / 20 : ℝ) * (1 / 2 : ℝ) * (m : ℝ)) * (1000 * (k + 1) * (2 : ℝ) ^ ((m : ℝ) / 2)) := by ring
      _ ≤ ((1 / 20 : ℝ) * Real.log 2 * (m : ℝ)) * ((2 : ℝ) ^ ((m : ℝ) / 8) * (2 : ℝ) ^ ((m : ℝ) / 2)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hdec2 : 8 * k * (2 : ℝ) ^ ((m : ℝ) / 2) + (m : ℝ) ≤
      1 / 20 * (1 / 2) * (m : ℝ) * (1000 * (k + 1)) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
    have h25 : 1 / 20 * (1 / 2) * (m : ℝ) * (1000 * (k + 1)) * (2 : ℝ) ^ ((m : ℝ) / 2) =
        25 * (m : ℝ) * k * (2 : ℝ) ^ ((m : ℝ) / 2) + 25 * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2) := by ring
    rw [h25]
    have h1 : 8 * k * (2 : ℝ) ^ ((m : ℝ) / 2) ≤ 25 * (m : ℝ) * k * (2 : ℝ) ^ ((m : ℝ) / 2) := by
      have : 8 ≤ 25 * (m : ℝ) := by linarith
      have hkp : 0 ≤ k * (2 : ℝ) ^ ((m : ℝ) / 2) := by positivity
      nlinarith
    have h2 : (m : ℝ) ≤ 25 * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2) := by nlinarith
    linarith
  nlinarith

/-- Large prime-square shell probability decay: for `2^m > (log log T₀)^2` and `(m+1) log 2 ≤ log T₀ / 1000`,
`((r_m * 2^{-m}) / (2^{-m/10})^2)^{r_m} ≤ (log T₀)^{-100(k² + k + 10)}`. -/
lemma sqLarge_decay_le {k T₀ : ℝ} (hk : 0 < k) (hT : Real.exp (Real.exp 1) < T₀)
    (hll_big : Real.exp 100 * (k ^ 2 + k + 10) ^ 2 ≤ Real.log (Real.log T₀))
    (hT_pow : (Real.log T₀) ^ (100 * (k ^ 2 + k + 10)) ≤ T₀ ^ (1 / 2000 : ℝ))
    {m : ℕ} (hm8 : 8 ≤ m) (hm_lo : (Real.log (Real.log T₀)) ^ 2 < (2 : ℝ) ^ m)
    (hm_hi : (((m + 1 : ℕ) : ℝ) * Real.log 2) ≤ (1 / 1000 : ℝ) * Real.log T₀) :
    (((sqLargeR k T₀ m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ (sqLargeR k T₀ m) ≤
      (Real.log T₀) ^ (-(100 * (k ^ 2 + k + 10))) := by
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT)
  have hll_pos : 1 < Real.log (Real.log T₀) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by
      rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT)
  set K : ℝ := 100 * (k ^ 2 + k + 10)
  have hK_pos : 0 < K := by positivity
  set A : ℕ := Nat.ceil (K * Real.log (Real.log T₀))
  set B : ℕ := Nat.floor (0.04 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2))
  have hsq_eq : ((sqLargeR k T₀ m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2 =
      (sqLargeR k T₀ m : ℝ) * (2 : ℝ) ^ (-(4 / 5 : ℝ) * (m : ℝ)) := by
    have h1 : ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2 = (2 : ℝ) ^ (-(m : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [h1, div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 2; ring
  rw [hsq_eq]
  have hr_leA : (sqLargeR k T₀ m : ℝ) ≤ (A : ℝ) := by exact_mod_cast min_le_left A B
  have hA_le : (A : ℝ) ≤ 2 * K * Real.log (Real.log T₀) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ K * Real.log (Real.log T₀))).le
    have h2 : 1 ≤ K * Real.log (Real.log T₀) := by nlinarith
    linarith
  -- Key comparison: `2 K * e * ll ≤ 2^{(3/4) m}` since `2^{(3/4) m} > ll^{3/2} = ll * ll^{1/2}`
  -- and `ll^{1/2} ≥ exp 50 * (k² + k + 10) ≥ 2 K * e`!
  have h2Ke_le : 2 * K * Real.exp 1 * Real.log (Real.log T₀) ≤ (2 : ℝ) ^ ((3 / 4 : ℝ) * (m : ℝ)) := by
    have hll_half : 2 * K * Real.exp 1 ≤ (Real.log (Real.log T₀)) ^ (1 / 2 : ℝ) := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hsq : (2 * K * Real.exp 1) ^ 2 ≤ Real.log (Real.log T₀) := by
        have h600 : (600 : ℝ) ^ 2 ≤ Real.exp 100 := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h100 : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
            calc (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) he2 100
              _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
          have : (600 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 100 := by norm_num
          linarith
        have h1 : 2 * K * Real.exp 1 ≤ 600 * (k ^ 2 + k + 10) := by dsimp only [K]; nlinarith
        calc (2 * K * Real.exp 1) ^ 2 ≤ (600 * (k ^ 2 + k + 10)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = (600 : ℝ) ^ 2 * (k ^ 2 + k + 10) ^ 2 := by ring
          _ ≤ Real.exp 100 * (k ^ 2 + k + 10) ^ 2 := mul_le_mul_of_nonneg_right h600 (sq_nonneg _)
          _ ≤ Real.log (Real.log T₀) := hll_big
      have h := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      norm_num at h; exact h
    have h2m_34 : (Real.log (Real.log T₀)) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ ((3 / 4 : ℝ) * (m : ℝ)) := by
      have h1 : ((Real.log (Real.log T₀)) ^ (2 : ℕ)) ^ (3 / 4 : ℝ) ≤ ((2 : ℝ) ^ m) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg _) hm_lo.le (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)] at h1
      have h2 : (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 := by norm_num
      rw [Nat.cast_ofNat, h2, mul_comm ((m : ℝ)) (3 / 4 : ℝ)] at h1
      exact h1
    calc 2 * K * Real.exp 1 * Real.log (Real.log T₀)
        ≤ (Real.log (Real.log T₀)) ^ (1 / 2 : ℝ) * (Real.log (Real.log T₀)) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hll_half (by linarith)
      _ = (Real.log (Real.log T₀)) ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add (by linarith) _ _).symm
      _ = (Real.log (Real.log T₀)) ^ (3 / 2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((3 / 4 : ℝ) * (m : ℝ)) := h2m_34
  have hbase_both : (sqLargeR k T₀ m : ℝ) * (2 : ℝ) ^ (-(4 / 5 : ℝ) * (m : ℝ)) ≤
      Real.exp (-1) * (2 : ℝ) ^ (-(1 / 20 : ℝ) * (m : ℝ)) := by
    have hsplit : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (m : ℝ)) =
        (2 : ℝ) ^ (-((3 / 4 : ℝ) * (m : ℝ))) * (2 : ℝ) ^ (-(1 / 20 : ℝ) * (m : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1), Real.rpow_neg (by norm_num),
      mul_comm, ← mul_assoc, mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), one_mul]
    calc Real.exp 1 * (sqLargeR k T₀ m : ℝ)
        ≤ Real.exp 1 * (2 * K * Real.log (Real.log T₀)) :=
          mul_le_mul_of_nonneg_left (hr_leA.trans hA_le) (Real.exp_pos 1).le
      _ = 2 * K * Real.exp 1 * Real.log (Real.log T₀) := by ring
      _ ≤ (2 : ℝ) ^ ((3 / 4 : ℝ) * (m : ℝ)) := h2Ke_le
  by_cases hAB : A ≤ B
  · have hmin : sqLargeR k T₀ m = A := min_eq_left hAB
    have hstep1 : (sqLargeR k T₀ m : ℝ) * (2 : ℝ) ^ (-(4 / 5 : ℝ) * (m : ℝ)) ≤ Real.exp (-1) := by
      refine hbase_both.trans ?_
      have hle1 : (2 : ℝ) ^ (-(1 / 20 : ℝ) * (m : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      nlinarith [Real.exp_pos (-1)]
    calc ((sqLargeR k T₀ m : ℝ) * (2 : ℝ) ^ (-(4 / 5 : ℝ) * (m : ℝ))) ^ (sqLargeR k T₀ m)
        ≤ (Real.exp (-1)) ^ (sqLargeR k T₀ m) := pow_le_pow_left₀ (by positivity) hstep1 _
      _ = Real.exp (-(sqLargeR k T₀ m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(K * Real.log (Real.log T₀))) := by
          apply Real.exp_le_exp.mpr; rw [hmin]; linarith [Nat.le_ceil (K * Real.log (Real.log T₀))]
      _ = (Real.log T₀) ^ (-K) := by rw [Real.rpow_def_of_pos hlogT_pos]; congr 1; ring
  · push Not at hAB
    have hmin : sqLargeR k T₀ m = B := min_eq_right hAB.le
    have hstep2 : (sqLargeR k T₀ m : ℝ) * (2 : ℝ) ^ (-(4 / 5 : ℝ) * (m : ℝ)) ≤
        (2 : ℝ) ^ (-(1 / 20 : ℝ) * (m : ℝ)) := by
      refine hbase_both.trans ?_
      have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 20 : ℝ) * (m : ℝ))]
    have hB_ge : 0.02 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2) ≤ (B : ℝ) := by
      have h1 := Nat.lt_floor_add_one (0.04 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2))
      have hden_pos : 0 < ((m + 1 : ℕ) : ℝ) * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
      have hge40 : 40 ≤ 0.04 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [le_div_iff₀ hden_pos]; linarith
      have hhalf : 0.02 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2) =
          (1 / 2) * (0.04 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2)) := by ring
      dsimp only [B]; linarith
    have hexp_ge : (1 / 2000 : ℝ) * Real.log T₀ ≤ (1 / 20 : ℝ) * (m : ℝ) * (B : ℝ) * Real.log 2 := by
      have hm_ratio : (8 / 9 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
        push_cast; linarith
      have hden_pos : 0 < ((m + 1 : ℕ) : ℝ) * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
      have h1 : (m : ℝ) * Real.log 2 * (B : ℝ) ≥
          ((8 / 9 : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.log 2) * (0.02 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2)) := by
        refine mul_le_mul ?_ hB_ge (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hm_ratio (Real.log_pos (by norm_num)).le
      have h2 : ((8 / 9 : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.log 2) *
          (0.02 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2)) = (8 / 9 : ℝ) * 0.02 * Real.log T₀ := by
        field_simp [hden_pos.ne']
      linarith
    calc ((sqLargeR k T₀ m : ℝ) * (2 : ℝ) ^ (-(4 / 5 : ℝ) * (m : ℝ))) ^ (sqLargeR k T₀ m)
        ≤ ((2 : ℝ) ^ (-(1 / 20 : ℝ) * (m : ℝ))) ^ (sqLargeR k T₀ m) := pow_le_pow_left₀ (by positivity) hstep2 _
      _ = Real.exp (-((1 / 20 : ℝ) * (m : ℝ) * (B : ℝ) * Real.log 2)) := by
          rw [hmin, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
          congr 1; ring
      _ ≤ Real.exp (-((1 / 2000 : ℝ) * Real.log T₀)) := Real.exp_le_exp.mpr (by linarith)
      _ = (T₀ ^ (1 / 2000 : ℝ))⁻¹ := by
          rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_neg]; congr 1; ring
      _ ≤ ((Real.log T₀) ^ K)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hlogT_pos _) hT_pow
      _ = (Real.log T₀) ^ (-K) := (Real.rpow_neg hlogT_pos.le K).symm

/-- Length bound for large prime-square shells: `(2^{2(m+1)})^{sqLargeR k T₀ m} ≤ T₀^{2/25}`. -/
lemma sqLargeLen_le {k T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀) (m : ℕ) :
    (((2 ^ (2 * (m + 1))) ^ (sqLargeR k T₀ m) : ℕ) : ℝ) ≤ T₀ ^ (2 / 25 : ℝ) := by
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT)
  have hden_pos : 0 < ((m + 1 : ℕ) : ℝ) * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have hr_le : (sqLargeR k T₀ m : ℝ) ≤ 0.04 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2) := by
    have h1 : sqLargeR k T₀ m ≤ Nat.floor (0.04 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2)) :=
      min_le_right _ _
    exact (by exact_mod_cast h1 : (sqLargeR k T₀ m : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast,
    Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hT_pos]
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hmul := mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ 2 * (((m + 1 : ℕ) : ℝ) * Real.log 2))
  have hrew : 2 * (((m + 1 : ℕ) : ℝ) * Real.log 2) *
      (0.04 * Real.log T₀ / (((m + 1 : ℕ) : ℝ) * Real.log 2)) = (2 / 25 : ℝ) * Real.log T₀ := by
    field_simp [hden_pos.ne']; ring
  linarith

/-- Length bound for small prime-square shells (`2^m ≤ (log log T₀)^2`):
`(2^{2(m+1)})^{sqSmallR m} ≤ T₀^{1/25}` once `20 * (log log T₀)^3 ≤ log T₀`. -/
lemma sqSmallLen_le {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀)
    (hll3 : 200 * (Real.log (Real.log T₀)) ^ 3 ≤ Real.log T₀)
    {m : ℕ} (_hm8 : 8 ≤ m) (hm_le : (2 : ℝ) ^ m ≤ (Real.log (Real.log T₀)) ^ 2) :
    (((2 ^ (2 * (m + 1))) ^ (sqSmallR m) : ℕ) : ℝ) ≤ T₀ ^ (1 / 25 : ℝ) := by
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hll_ge1 : 1 ≤ Real.log (Real.log T₀) := by
    have : 1 < Real.log (Real.log T₀) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by
        rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT)
    linarith
  have hr_le : (sqSmallR m : ℝ) ≤ 2 * (Real.log (Real.log T₀)) ^ 2 := by
    unfold sqSmallR
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8))).le
    have h2 : (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8) ≤ (2 : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [Real.rpow_natCast] at h2
    have hsq1 : 1 ≤ (Real.log (Real.log T₀)) ^ 2 := one_le_pow₀ hll_ge1
    linarith
  have hm_log : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log (Real.log T₀) := by
    have hm_r : (m : ℝ) * Real.log 2 ≤ 2 * Real.log (Real.log (Real.log T₀)) := by
      have h := Real.log_le_log (by positivity) hm_le
      rw [Real.log_pow, Real.log_pow] at h
      exact h
    have hll_le : Real.log (Real.log (Real.log T₀)) ≤ Real.log (Real.log T₀) - 1 := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (Real.log T₀))
      exact h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast; linarith
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast,
    Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hT_pos]
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hprod : 2 * (((m + 1 : ℕ) : ℝ) * Real.log 2) * (sqSmallR m : ℝ) ≤
      2 * (2 * Real.log (Real.log T₀)) * (2 * (Real.log (Real.log T₀)) ^ 2) := by
    refine mul_le_mul (by linarith) hr_le (Nat.cast_nonneg _) (by positivity)
  have h8 : 2 * (2 * Real.log (Real.log T₀)) * (2 * (Real.log (Real.log T₀)) ^ 2) =
      8 * (Real.log (Real.log T₀)) ^ 3 := by ring
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_inv_sq_Ioc_le` and `sum_exp_neg_Icc_le_one` instantiate cleanly. -/
example :
    (∑ n ∈ Finset.Ioc (2 : ℕ) 5, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ (1 : ℝ) / 2 ∧
    (∑ n ∈ Finset.Icc (1 : ℕ) 5, Real.exp (-(n : ℝ))) ≤ 1 :=
  ⟨sum_inv_sq_Ioc_le (by norm_num), sum_exp_neg_Icc_le_one le_rfl⟩

end HardGapBarrier1.HarperComb
