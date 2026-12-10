/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.SquarefreeDiag
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth-Weight Shell Diagonal Asymptotic (`ShellDiagonalAsymp`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional):
- `shell_diagonal_asymptotic`: for any `4 ≤ A ≤ B` and `M_g`-bounded `L_g`-Lipschitz continuous
  `g` on `[A, B]`, `|∑_{n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊} (μ(n)² / n) g(n) - (6 / π²) ∫_A^B g(x) / x dx| ≤
  24 * (M_g + L_g * B) * (B / A)² / √A`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real MeasureTheory

noncomputable section

/-! ## Part 2: Smooth-Weight Shell Diagonal Asymptotic (`shell_diagonal_asymptotic`) -/

set_option maxHeartbeats 600000 in
/-- **Smooth-Weight Shell Diagonal Asymptotic (`shell_diagonal_asymptotic`):**
For `4 ≤ A ≤ B` and any `M_g`-bounded `L_g`-Lipschitz continuous function `g : ℝ → ℝ` on `[A, B]`:
`|∑_{n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊} (μ(n)² / n) * g(n) - (6 / π²) * ∫ x in A..B, g x / x| ≤
  24 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A`. -/
theorem shell_diagonal_asymptotic {A B M_g L_g : ℝ} (hA : 4 ≤ A) (hAB : A ≤ B)
    (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc A B))
    (hg_bd : ∀ x ∈ Set.Icc A B, |g x| ≤ M_g)
    (hg_lip : ∀ x ∈ Set.Icc A B, ∀ y ∈ Set.Icc A B, |g x - g y| ≤ L_g * |x - y|) :
    |∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, ((ArithmeticFunction.moebius n : ℝ) ^ 2 / (n : ℝ)) * g (n : ℝ) -
      (6 / Real.pi ^ 2) * ∫ x in A..B, g x / x| ≤
      24 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := lt_of_lt_of_le hA_pos hAB
  have hsqA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have h6pi_le1 : 6 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.pi_gt_three]
  set E : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, (ArithmeticFunction.moebius n : ℝ) ^ 2 - (6 / Real.pi ^ 2) * (k : ℝ)
  have hE_bd : ∀ k : ℕ, |E k| ≤ 4 * Real.sqrt (k : ℝ) := sum_moebius_sq_asymptotic
  have hmu_diff : ∀ n : ℕ, 1 ≤ n → (ArithmeticFunction.moebius n : ℝ) ^ 2 = (6 / Real.pi ^ 2) + (E n - E (n - 1)) := fun n hn => by
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [E]; rw [hIcc, Finset.sum_insert (by simp; omega)]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast]; ring
  -- Split `∑ μ(n)² g(n) / n = (6 / π²) ∑ g(n) / n + ∑ (E n - E (n - 1)) (g(n) / n)`
  set I_AB := Finset.Ioc ⌊A⌋₊ ⌊B⌋₊
  have hmem_Icc : ∀ n ∈ I_AB, (n : ℝ) ∈ Set.Icc A B := fun n hn =>
    ⟨((Nat.floor_lt hA_pos.le).mp (Finset.mem_Ioc.mp hn).1).le,
     (Nat.le_floor_iff hB_pos.le).mp (Finset.mem_Ioc.mp hn).2⟩
  have hsplit_sum : ∑ n ∈ I_AB, ((ArithmeticFunction.moebius n : ℝ) ^ 2 / (n : ℝ)) * g (n : ℝ) =
      (6 / Real.pi ^ 2) * ∑ n ∈ I_AB, g (n : ℝ) / (n : ℝ) +
      ∑ n ∈ I_AB, (E n - E (n - 1)) * (g (n : ℝ) / (n : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (hmem_Icc n hn).1; exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
    rw [hmu_diff n hn1]; ring
  -- Difference bound for `h(x) = g(x) / x` on `[A, B]`
  have hh_lip : ∀ x ∈ Set.Icc A B, ∀ y ∈ Set.Icc A B,
      |g x / x - g y / y| ≤ ((M_g + L_g * B) / A ^ 2) * |x - y| := fun x hx y hy => by
    have hx_pos : 0 < x := lt_of_lt_of_le hA_pos hx.1
    have hy_pos : 0 < y := lt_of_lt_of_le hA_pos hy.1
    have hrew : g x / x - g y / y = (g x - g y) / x + g y * (y - x) / (x * y) := by
      field_simp [hx_pos.ne', hy_pos.ne']; ring
    rw [hrew]
    calc |(g x - g y) / x + g y * (y - x) / (x * y)|
        ≤ |(g x - g y) / x| + |g y * (y - x) / (x * y)| := abs_add_le _ _
      _ = |g x - g y| / x + |g y| * |x - y| / (x * y) := by
          rw [abs_div, abs_of_pos hx_pos, abs_div, abs_mul, abs_of_pos (mul_pos hx_pos hy_pos), abs_sub_comm y x]
      _ ≤ (L_g * |x - y|) / A + M_g * |x - y| / A ^ 2 := by
          refine add_le_add ?_ ?_
          · exact div_le_div₀ (by positivity) (hg_lip x hx y hy) hA_pos hx.1
          · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hg_bd y hy) (abs_nonneg _))
              (by positivity) (by nlinarith [hx.1, hy.1])
      _ ≤ (L_g * B / A ^ 2) * |x - y| + (M_g / A ^ 2) * |x - y| := by
          have h1 : L_g / A ≤ L_g * B / A ^ 2 := by
            rw [div_le_div_iff₀ hA_pos (by positivity)]
            calc L_g * A ^ 2 = L_g * A * A := by ring
              _ ≤ L_g * B * A := by gcongr
          have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (x - y))
          linarith [show (L_g * |x - y|) / A = (L_g / A) * |x - y| by ring,
            show M_g * |x - y| / A ^ 2 = (M_g / A ^ 2) * |x - y| by ring]
      _ = ((M_g + L_g * B) / A ^ 2) * |x - y| := by ring
  have hBA_ge1 : 1 ≤ B / A := (one_le_div hA_pos).mpr hAB
  have hBA_le_sq : B / A ≤ (B / A) ^ 2 := by nlinarith
  -- Part A: Bound `|∑ (E n - E (n - 1)) * (g n / n)| ≤ 16 * (M_g + L_g B) * (B / A)² / √A`
  have hE_part : |∑ n ∈ I_AB, (E n - E (n - 1)) * (g (n : ℝ) / (n : ℝ))| ≤
      16 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by
    by_cases hlt : ⌊A⌋₊ < ⌊B⌋₊
    · have htele : ∑ n ∈ I_AB, (E n - E (n - 1)) * (g (n : ℝ) / (n : ℝ)) =
          E ⌊B⌋₊ * (g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ)) - E ⌊A⌋₊ * (g ((⌊A⌋₊ + 1 : ℕ) : ℝ) / ((⌊A⌋₊ + 1 : ℕ) : ℝ)) +
          ∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, E u * (g (u : ℝ) / (u : ℝ) - g ((u + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) := by
        obtain ⟨d, hd⟩ : ∃ d, ⌊B⌋₊ = ⌊A⌋₊ + d + 1 := ⟨⌊B⌋₊ - ⌊A⌋₊ - 1, by omega⟩
        dsimp only [I_AB]; rw [hd]
        clear hlt hd
        induction d with
        | zero =>
          have h1 : Finset.Ioc ⌊A⌋₊ (⌊A⌋₊ + 0 + 1) = {⌊A⌋₊ + 1} := by ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          have h2 : Finset.Ico (⌊A⌋₊ + 1) (⌊A⌋₊ + 0 + 1) = ∅ := Finset.Ico_eq_empty (by omega)
          rw [h1, h2]; simp; ring
        | succ d ih =>
          have hIoc_s : Finset.Ioc ⌊A⌋₊ (⌊A⌋₊ + (d + 1) + 1) = insert (⌊A⌋₊ + d + 2) (Finset.Ioc ⌊A⌋₊ (⌊A⌋₊ + d + 1)) := by
            ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hIco_s : Finset.Ico (⌊A⌋₊ + 1) (⌊A⌋₊ + (d + 1) + 1) = insert (⌊A⌋₊ + d + 1) (Finset.Ico (⌊A⌋₊ + 1) (⌊A⌋₊ + d + 1)) := by
            ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIoc_s, Finset.sum_insert (by simp), ih, hIco_s, Finset.sum_insert (by simp)]
          have hsub : ⌊A⌋₊ + d + 2 - 1 = ⌊A⌋₊ + d + 1 := by omega
          have hidx : ⌊A⌋₊ + (d + 1) + 1 = ⌊A⌋₊ + d + 2 := by omega
          rw [hsub, hidx]; ring
      rw [htele]
      have hsqB_le : Real.sqrt B / A ≤ (B / A) / Real.sqrt A := by
        rw [div_div, div_le_div_iff₀ hA_pos (by positivity)]
        have h1 : Real.sqrt B * Real.sqrt A ≤ B := by
          rw [← Real.sqrt_mul hB_pos.le]
          exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_mul_self hB_pos.le)
        nlinarith [hA_pos]
      have hb1 : |E ⌊B⌋₊ * (g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ))| ≤ 4 * M_g * (B / A) / Real.sqrt A := by
        have hmB : (⌊B⌋₊ : ℝ) ∈ Set.Icc A B := hmem_Icc ⌊B⌋₊ (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩)
        rw [abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le hA_pos hmB.1)]
        have h1 : |E ⌊B⌋₊| ≤ 4 * Real.sqrt B := (hE_bd ⌊B⌋₊).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hB_pos.le)) (by norm_num))
        have h2 : |g (⌊B⌋₊ : ℝ)| / (⌊B⌋₊ : ℝ) ≤ M_g / A := div_le_div₀ hMg (hg_bd _ hmB) hA_pos hmB.1
        calc _ ≤ (4 * Real.sqrt B) * (M_g / A) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 4 * M_g * (Real.sqrt B / A) := by ring
          _ ≤ 4 * M_g * ((B / A) / Real.sqrt A) := mul_le_mul_of_nonneg_left hsqB_le (by positivity)
          _ = 4 * M_g * (B / A) / Real.sqrt A := by ring
      have hb2 : |E ⌊A⌋₊ * (g ((⌊A⌋₊ + 1 : ℕ) : ℝ) / ((⌊A⌋₊ + 1 : ℕ) : ℝ))| ≤ 4 * M_g * (B / A) / Real.sqrt A := by
        have hmA : ((⌊A⌋₊ + 1 : ℕ) : ℝ) ∈ Set.Icc A B := hmem_Icc (⌊A⌋₊ + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        rw [abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le hA_pos hmA.1)]
        have h1 : |E ⌊A⌋₊| ≤ 4 * Real.sqrt B :=
          (hE_bd ⌊A⌋₊).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((Nat.floor_le hA_pos.le).trans hAB)) (by norm_num))
        have h2 : |g ((⌊A⌋₊ + 1 : ℕ) : ℝ)| / ((⌊A⌋₊ + 1 : ℕ) : ℝ) ≤ M_g / A := div_le_div₀ hMg (hg_bd _ hmA) hA_pos hmA.1
        calc _ ≤ (4 * Real.sqrt B) * (M_g / A) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 4 * M_g * (Real.sqrt B / A) := by ring
          _ ≤ 4 * M_g * ((B / A) / Real.sqrt A) := mul_le_mul_of_nonneg_left hsqB_le (by positivity)
          _ = 4 * M_g * (B / A) / Real.sqrt A := by ring
      have hint_sum : |∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊,
            E u * (g (u : ℝ) / (u : ℝ) - g ((u + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ))| ≤
          4 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by
        calc _ ≤ ∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, |E u * (g (u : ℝ) / (u : ℝ) - g ((u + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, (4 * Real.sqrt B * ((M_g + L_g * B) / A ^ 2)) :=
              Finset.sum_le_sum fun u hu => by
                have hu1 : u ∈ I_AB := Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ico.mp hu).1; omega,
                  (Finset.mem_Ico.mp hu).2.le⟩
                have hu2 : u + 1 ∈ I_AB := Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ico.mp hu).1; omega,
                  (Finset.mem_Ico.mp hu).2⟩
                have hdiff := hh_lip (u : ℝ) (hmem_Icc u hu1) ((u + 1 : ℕ) : ℝ) (hmem_Icc (u + 1) hu2)
                have habs1 : |(u : ℝ) - ((u + 1 : ℕ) : ℝ)| = 1 := by push_cast; norm_num
                rw [habs1, mul_one] at hdiff
                rw [abs_mul]
                have hEu : |E u| ≤ 4 * Real.sqrt B :=
                  (hE_bd u).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmem_Icc u hu1).2) (by norm_num))
                exact mul_le_mul hEu hdiff (abs_nonneg _) (by positivity)
          _ = (((Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊).card : ℕ) : ℝ) * (4 * Real.sqrt B * ((M_g + L_g * B) / A ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ B * (4 * Real.sqrt B * ((M_g + L_g * B) / A ^ 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [Nat.card_Ico]
              have hsub : ((⌊B⌋₊ - (⌊A⌋₊ + 1) : ℕ) : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
              exact hsub.trans (Nat.floor_le hB_pos.le)
          _ = 4 * (M_g + L_g * B) * (B / A) * (Real.sqrt B / A) := by ring
          _ ≤ 4 * (M_g + L_g * B) * (B / A) * ((B / A) / Real.sqrt A) :=
              mul_le_mul_of_nonneg_left hsqB_le (by positivity)
          _ = 4 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by ring
      have htri := abs_add_le (E ⌊B⌋₊ * (g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ)) - E ⌊A⌋₊ * (g ((⌊A⌋₊ + 1 : ℕ) : ℝ) / ((⌊A⌋₊ + 1 : ℕ) : ℝ)))
        (∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, E u * (g (u : ℝ) / (u : ℝ) - g ((u + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)))
      have htri2 := abs_sub (E ⌊B⌋₊ * (g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ))) (E ⌊A⌋₊ * (g ((⌊A⌋₊ + 1 : ℕ) : ℝ) / ((⌊A⌋₊ + 1 : ℕ) : ℝ)))
      have hMg_le : M_g ≤ M_g + L_g * B := by linarith [mul_nonneg hLg hB_pos.le]
      have h4_le : 4 * M_g * (B / A) / Real.sqrt A ≤ 4 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by gcongr
      have h16_eq : 16 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A =
          4 * (4 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A) := by ring
      have h4_nn : 0 ≤ 4 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by positivity
      linarith
    · have hemp : I_AB = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, abs_zero]; positivity
  -- Part B: Riemann sum approximation `|∑_{n ∈ I_AB} g(n) / n - ∫_A^B g(x) / x dx| ≤ 8 * (M_g + L_g B) * (B / A)² / √A`
  have hriem : |∑ n ∈ I_AB, g (n : ℝ) / (n : ℝ) - ∫ x in A..B, g x / x| ≤
      8 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by
    have hh_cont : ContinuousOn (fun x => g x / x) (Set.Icc A B) :=
      hg_cont.div continuousOn_id fun x hx => (lt_of_lt_of_le hA_pos hx.1).ne'
    have hh_int : ∀ {u v : ℝ}, A ≤ u → u ≤ v → v ≤ B → IntervalIntegrable (fun x => g x / x) volume u v := by
      intro u v hu huv hv
      have hsub : Set.Icc u v ⊆ Set.Icc A B := fun x hx => ⟨hu.trans hx.1, hx.2.trans hv⟩
      exact (hh_cont.mono hsub).intervalIntegrable_of_Icc huv
    have hh_bd : ∀ x ∈ Set.Icc A B, |g x / x| ≤ M_g / A := fun x hx => by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hA_pos hx.1)]
      exact div_le_div₀ hMg (hg_bd x hx) hA_pos hx.1
    have h1_div_A : 1 / A ≤ 1 / Real.sqrt A := by
      have hsq_le : Real.sqrt A ≤ A := by
        rw [Real.sqrt_le_left hA_pos.le]; nlinarith
      exact one_div_le_one_div_of_le hsqA_pos hsq_le
    by_cases hlt : ⌊A⌋₊ < ⌊B⌋₊
    · have hA1_le_B : ((⌊A⌋₊ + 1 : ℕ) : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast (show ⌊A⌋₊ + 1 ≤ ⌊B⌋₊ by omega)
      have hA_le_A1 : A ≤ ((⌊A⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one A).le
      have hBfl_le_B : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hB_pos.le
      -- Split `∫_A^B = ∫_A^{⌊A⌋₊+1} + ∑_{u ∈ Ico (⌊A⌋₊+1) ⌊B⌋₊} ∫_u^{u+1} + ∫_{⌊B⌋₊}^B`
      have hint_split : ∫ x in A..B, g x / x =
          (∫ x in A..((⌊A⌋₊ + 1 : ℕ) : ℝ), g x / x) +
          (∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), g x / x) +
          (∫ x in (⌊B⌋₊ : ℝ)..B, g x / x) := by
        have hmid : ∫ x in ((⌊A⌋₊ + 1 : ℕ) : ℝ)..(⌊B⌋₊ : ℝ), g x / x =
            ∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), g x / x := by
          obtain ⟨d, hd⟩ : ∃ d, ⌊B⌋₊ = (⌊A⌋₊ + 1) + d := ⟨⌊B⌋₊ - (⌊A⌋₊ + 1), by omega⟩
          have hd_le : ((⌊A⌋₊ + 1 + d : ℕ) : ℝ) ≤ B := hd ▸ hBfl_le_B
          rw [hd]; clear hlt hA1_le_B hBfl_le_B hd
          induction d with
          | zero => simp
          | succ d ih =>
            have hIco : Finset.Ico (⌊A⌋₊ + 1) (⌊A⌋₊ + 1 + (d + 1)) =
                insert (⌊A⌋₊ + 1 + d) (Finset.Ico (⌊A⌋₊ + 1) (⌊A⌋₊ + 1 + d)) := by
              ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp)]
            have hle1 : ((⌊A⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌊A⌋₊ + 1 + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ d
            have hle2 : ((⌊A⌋₊ + 1 + d : ℕ) : ℝ) ≤ ((⌊A⌋₊ + 1 + (d + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
            have hle3 : ((⌊A⌋₊ + 1 + d : ℕ) : ℝ) ≤ B := hle2.trans hd_le
            have hidx : 1 + ⌊A⌋₊ + (d + 1) = (1 + ⌊A⌋₊ + d) + 1 := by omega
            rw [← ih hle3]
            have hstep := (intervalIntegral.integral_add_adjacent_intervals
              (hh_int hA_le_A1 hle1 hle3) (hh_int (hA_le_A1.trans hle1) hle2 hd_le)).symm.trans (add_comm _ _)
            simpa only [add_comm ⌊A⌋₊ 1, hidx] using hstep
        rw [← hmid,
          intervalIntegral.integral_add_adjacent_intervals
            (hh_int le_rfl hA_le_A1 (hA1_le_B.trans hBfl_le_B))
            (hh_int hA_le_A1 hA1_le_B hBfl_le_B),
          intervalIntegral.integral_add_adjacent_intervals
            (hh_int le_rfl (hA_le_A1.trans hA1_le_B) hBfl_le_B)
            (hh_int (hA_le_A1.trans hA1_le_B) hBfl_le_B le_rfl)]
      have hsum_split : ∑ n ∈ I_AB, g (n : ℝ) / (n : ℝ) =
          (∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, g (u : ℝ) / (u : ℝ)) + g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ) := by
        have hIoc : I_AB = insert ⌊B⌋₊ (Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊) := by
          ext m; simp only [I_AB, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hIoc, Finset.sum_insert (by simp), add_comm]
      rw [hsum_split, hint_split]
      -- Bound endpoint terms (`≤ 3 * M_g / A`) and interior Riemann errors (`≤ B * (M_g + L_g B) / A²`)
      have hep1 : |∫ x in A..((⌊A⌋₊ + 1 : ℕ) : ℝ), g x / x| ≤ M_g / A := by
        have hlen : ((⌊A⌋₊ + 1 : ℕ) : ℝ) - A ≤ 1 := by push_cast; linarith [Nat.floor_le hA_pos.le]
        calc |∫ x in A..((⌊A⌋₊ + 1 : ℕ) : ℝ), g x / x|
            ≤ ∫ x in A..((⌊A⌋₊ + 1 : ℕ) : ℝ), |g x / x| := by
              simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := fun x => g x / x) hA_le_A1
          _ ≤ ∫ _x in A..((⌊A⌋₊ + 1 : ℕ) : ℝ), (M_g / A) :=
              intervalIntegral.integral_mono_on hA_le_A1
                (hh_int le_rfl hA_le_A1 (hA1_le_B.trans hBfl_le_B)).abs intervalIntegrable_const
                fun x hx => hh_bd x ⟨hx.1, hx.2.trans (hA1_le_B.trans hBfl_le_B)⟩
          _ = (((⌊A⌋₊ + 1 : ℕ) : ℝ) - A) * (M_g / A) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ 1 * (M_g / A) := mul_le_mul_of_nonneg_right hlen (by positivity)
          _ = M_g / A := one_mul _
      have hep2 : |∫ x in (⌊B⌋₊ : ℝ)..B, g x / x| ≤ M_g / A := by
        have hlen : B - (⌊B⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one B]
        calc |∫ x in (⌊B⌋₊ : ℝ)..B, g x / x|
            ≤ ∫ x in (⌊B⌋₊ : ℝ)..B, |g x / x| := by
              simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := fun x => g x / x) hBfl_le_B
          _ ≤ ∫ _x in (⌊B⌋₊ : ℝ)..B, (M_g / A) :=
              intervalIntegral.integral_mono_on hBfl_le_B
                (hh_int (hA_le_A1.trans hA1_le_B) hBfl_le_B le_rfl).abs intervalIntegrable_const
                fun x hx => hh_bd x ⟨(hA_le_A1.trans hA1_le_B).trans hx.1, hx.2⟩
          _ = (B - (⌊B⌋₊ : ℝ)) * (M_g / A) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ 1 * (M_g / A) := mul_le_mul_of_nonneg_right hlen (by positivity)
          _ = M_g / A := one_mul _
      have hep3 : |g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ)| ≤ M_g / A :=
        hh_bd (⌊B⌋₊ : ℝ) ⟨hA_le_A1.trans hA1_le_B, hBfl_le_B⟩
      have hmid_err : |∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊,
            (g (u : ℝ) / (u : ℝ) - ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), g x / x)| ≤
          B * ((M_g + L_g * B) / A ^ 2) := by
        calc _ ≤ ∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊,
              |g (u : ℝ) / (u : ℝ) - ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), g x / x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, ((M_g + L_g * B) / A ^ 2) := Finset.sum_le_sum fun u hu => by
              have hu_lo : A ≤ (u : ℝ) := hA_le_A1.trans (by exact_mod_cast (Finset.mem_Ico.mp hu).1)
              have hu_hi : ((u + 1 : ℕ) : ℝ) ≤ B :=
                (by exact_mod_cast (Finset.mem_Ico.mp hu).2 : ((u + 1 : ℕ) : ℝ) ≤ (⌊B⌋₊ : ℝ)).trans hBfl_le_B
              have hu_step : (u : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ u
              have hconst : g (u : ℝ) / (u : ℝ) = ∫ _x in (u : ℝ)..((u + 1 : ℕ) : ℝ), g (u : ℝ) / (u : ℝ) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
              rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hh_int hu_lo hu_step hu_hi)]
              calc |∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), (g (u : ℝ) / (u : ℝ) - g x / x)|
                  ≤ ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), |g (u : ℝ) / (u : ℝ) - g x / x| := by
                    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
                      (f := fun x => g (u : ℝ) / (u : ℝ) - g x / x) hu_step
                _ ≤ ∫ _x in (u : ℝ)..((u + 1 : ℕ) : ℝ), ((M_g + L_g * B) / A ^ 2) :=
                    intervalIntegral.integral_mono_on hu_step
                      (intervalIntegrable_const.sub (hh_int hu_lo hu_step hu_hi)).abs intervalIntegrable_const
                      fun x hx => by
                        have hlip := hh_lip (u : ℝ) ⟨hu_lo, hu_step.trans hu_hi⟩ x ⟨hu_lo.trans hx.1, hx.2.trans hu_hi⟩
                        have hdx : |(u : ℝ) - x| ≤ 1 := by
                          have hx1 : (u : ℝ) ≤ x := hx.1
                          have hx2 : x ≤ (u : ℝ) + 1 := by have := hx.2; push_cast at this; linarith
                          rw [abs_le]; constructor <;> linarith
                        exact hlip.trans (mul_le_of_le_one_right (by positivity) hdx)
                _ = (M_g + L_g * B) / A ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
          _ = (((Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊).card : ℕ) : ℝ) * ((M_g + L_g * B) / A ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ B * ((M_g + L_g * B) / A ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [Nat.card_Ico]
              have hsub : ((⌊B⌋₊ - (⌊A⌋₊ + 1) : ℕ) : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
              exact hsub.trans (Nat.floor_le hB_pos.le)
      have hrew_diff : ((∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, g (u : ℝ) / (u : ℝ)) + g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ)) -
            ((∫ x in A..((⌊A⌋₊ + 1 : ℕ) : ℝ), g x / x) +
              (∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), g x / x) +
              (∫ x in (⌊B⌋₊ : ℝ)..B, g x / x)) =
          (∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, (g (u : ℝ) / (u : ℝ) - ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), g x / x)) +
          g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ) - (∫ x in A..((⌊A⌋₊ + 1 : ℕ) : ℝ), g x / x) - (∫ x in (⌊B⌋₊ : ℝ)..B, g x / x) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew_diff]
      have htot_tri : |(∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, (g (u : ℝ) / (u : ℝ) - ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), g x / x)) +
            g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ) - (∫ x in A..((⌊A⌋₊ + 1 : ℕ) : ℝ), g x / x) - (∫ x in (⌊B⌋₊ : ℝ)..B, g x / x)| ≤
          B * ((M_g + L_g * B) / A ^ 2) + 3 * (M_g / A) := by
        have h1 := abs_sub ((∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, (g (u : ℝ) / (u : ℝ) - ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), g x / x)) +
            g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ) - (∫ x in A..((⌊A⌋₊ + 1 : ℕ) : ℝ), g x / x)) (∫ x in (⌊B⌋₊ : ℝ)..B, g x / x)
        have h2 := abs_sub ((∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, (g (u : ℝ) / (u : ℝ) - ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), g x / x)) +
            g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ)) (∫ x in A..((⌊A⌋₊ + 1 : ℕ) : ℝ), g x / x)
        have h3 := abs_add_le (∑ u ∈ Finset.Ico (⌊A⌋₊ + 1) ⌊B⌋₊, (g (u : ℝ) / (u : ℝ) - ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), g x / x))
            (g (⌊B⌋₊ : ℝ) / (⌊B⌋₊ : ℝ))
        linarith
      have hbound_1 : B * ((M_g + L_g * B) / A ^ 2) ≤ (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by
        calc B * ((M_g + L_g * B) / A ^ 2) = (M_g + L_g * B) * (B / A) * (1 / A) := by ring
          _ ≤ (M_g + L_g * B) * (B / A) ^ 2 * (1 / Real.sqrt A) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hBA_le_sq (by positivity)) h1_div_A (by positivity) (by positivity)
          _ = _ := by ring
      have hbound_2 : M_g / A ≤ (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by
        have h1 : M_g / A = M_g * (1 / A) := by ring
        have h2 : M_g ≤ (M_g + L_g * B) * (B / A) ^ 2 := by
          have : M_g ≤ M_g + L_g * B := by linarith [mul_nonneg hLg hB_pos.le]
          exact this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hBA_ge1))
        calc M_g / A = M_g * (1 / A) := h1
          _ ≤ ((M_g + L_g * B) * (B / A) ^ 2) * (1 / Real.sqrt A) :=
              mul_le_mul h2 h1_div_A (by positivity) (by positivity)
          _ = _ := by ring
      have h8_eq : 8 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A =
          8 * ((M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A) := by ring
      have hR_nn : 0 ≤ (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by positivity
      linarith
    · -- `⌊A⌋₊ = ⌊B⌋₊`: `I_AB = ∅` and `B - A < 1`
      have hemp : I_AB = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, zero_sub, abs_neg]
      have hBA_lt1 : B - A ≤ 1 := by
        have heq : ⌊A⌋₊ = ⌊B⌋₊ := le_antisymm (Nat.floor_mono hAB) (not_lt.mp hlt)
        linarith [Nat.floor_le hA_pos.le, Nat.lt_floor_add_one B, show (⌊A⌋₊ : ℝ) = (⌊B⌋₊ : ℝ) by exact_mod_cast heq]
      have hint_le : |∫ x in A..B, g x / x| ≤ M_g / A := by
        calc |∫ x in A..B, g x / x| ≤ ∫ x in A..B, |g x / x| := by
              simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := fun x => g x / x) hAB
          _ ≤ ∫ _x in A..B, (M_g / A) :=
              intervalIntegral.integral_mono_on hAB (hh_int le_rfl hAB le_rfl).abs intervalIntegrable_const hh_bd
          _ = (B - A) * (M_g / A) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ 1 * (M_g / A) := mul_le_mul_of_nonneg_right hBA_lt1 (by positivity)
          _ = M_g / A := one_mul _
      have hbound_2 : M_g / A ≤ (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by
        have h2 : M_g ≤ (M_g + L_g * B) * (B / A) ^ 2 := by
          have : M_g ≤ M_g + L_g * B := by linarith [mul_nonneg hLg hB_pos.le]
          exact this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hBA_ge1))
        calc M_g / A = M_g * (1 / A) := by ring
          _ ≤ ((M_g + L_g * B) * (B / A) ^ 2) * (1 / Real.sqrt A) :=
              mul_le_mul h2 h1_div_A (by positivity) (by positivity)
          _ = _ := by ring
      have h8_eq : 8 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A =
          8 * ((M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A) := by ring
      have hR_nn : 0 ≤ (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by positivity
      linarith
  rw [hsplit_sum]
  have hrew_tot : ((6 / Real.pi ^ 2) * ∑ n ∈ I_AB, g (n : ℝ) / (n : ℝ) +
        ∑ n ∈ I_AB, (E n - E (n - 1)) * (g (n : ℝ) / (n : ℝ))) -
      (6 / Real.pi ^ 2) * ∫ x in A..B, g x / x =
      (6 / Real.pi ^ 2) * (∑ n ∈ I_AB, g (n : ℝ) / (n : ℝ) - ∫ x in A..B, g x / x) +
      ∑ n ∈ I_AB, (E n - E (n - 1)) * (g (n : ℝ) / (n : ℝ)) := by ring
  rw [hrew_tot]
  calc _ ≤ |(6 / Real.pi ^ 2) * (∑ n ∈ I_AB, g (n : ℝ) / (n : ℝ) - ∫ x in A..B, g x / x)| +
          |∑ n ∈ I_AB, (E n - E (n - 1)) * (g (n : ℝ) / (n : ℝ))| := abs_add_le _ _
    _ = (6 / Real.pi ^ 2) * |∑ n ∈ I_AB, g (n : ℝ) / (n : ℝ) - ∫ x in A..B, g x / x| +
          |∑ n ∈ I_AB, (E n - E (n - 1)) * (g (n : ℝ) / (n : ℝ))| := by
        rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ 1 * (8 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A) +
          16 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A :=
        add_le_add (mul_le_mul h6pi_le1 hriem (abs_nonneg _) (by norm_num)) hE_part
    _ = 24 * (M_g + L_g * B) * (B / A) ^ 2 / Real.sqrt A := by ring


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `shell_diagonal_asymptotic` for constant `g = 1` on `[4, 8]`. -/
example :
    |∑ n ∈ Finset.Ioc ⌊(4 : ℝ)⌋₊ ⌊(8 : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℝ) ^ 2 / (n : ℝ)) * (1 : ℝ) -
      (6 / Real.pi ^ 2) * ∫ x in (4 : ℝ)..8, (1 : ℝ) / x| ≤
      24 * (1 + 0 * 8) * (8 / 4) ^ 2 / Real.sqrt 4 :=
  shell_diagonal_asymptotic (by norm_num) (by norm_num) (by norm_num) le_rfl
    continuousOn_const (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)

end BallotBessel.ChowlaShell
