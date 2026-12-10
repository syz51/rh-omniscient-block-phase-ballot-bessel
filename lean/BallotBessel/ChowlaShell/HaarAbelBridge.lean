/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.DyadicTelescoping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Abel Summation & Continuous-Floor Tonelli Bridge (`HaarAbelBridge`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) smooth-weight
Abel-summation bridge from `dyadic_telescoping_haar_bound` to the full Abel error functional
`abelErr h c_A c_B T₀` via continuous floor integration and Tonelli's theorem on `[√X, X] × [c_A, c_B]`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory

noncomputable section

/-! ## Part 2: Exact Abel Summation & Continuous-Floor Tonelli Bridge -/

/-- Exact Abel summation (summation by parts) on `Finset.Ioc A B` (`A < B`) for `f : ℕ → ℝ`, `g : ℕ → ℂ`. -/
lemma abel_sum_Ioc_eq (f : ℕ → ℝ) (g : ℕ → ℂ) {A B : ℕ} (hAB : A < B) :
    (∑ n ∈ Finset.Ioc A B, (f n : ℂ) * g n) =
      ((∑ n ∈ Finset.Ioc A B, f n : ℝ) : ℂ) * g B +
      ∑ u ∈ Finset.Ico (A + 1) B, ((∑ n ∈ Finset.Ioc A u, f n : ℝ) : ℂ) * (g u - g (u + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, B = A + d + 1 := ⟨B - A - 1, by omega⟩
  subst hd
  clear hAB
  induction d with
  | zero =>
    have h1 : Finset.Ioc A (A + 0 + 1) = {A + 1} := by ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have h2 : Finset.Ico (A + 1) (A + 0 + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [h1, h2]; simp
  | succ d ih =>
    have hIoc_s : Finset.Ioc A (A + (d + 1) + 1) = insert (A + d + 2) (Finset.Ioc A (A + d + 1)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIco_s : Finset.Ico (A + 1) (A + (d + 1) + 1) = insert (A + d + 1) (Finset.Ico (A + 1) (A + d + 1)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hidx : A + (d + 1) + 1 = A + d + 2 := by omega
    rw [hIoc_s, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih, hIco_s, Finset.sum_insert (by simp), hidx]
    push_cast; ring

/-- Triangle-inequality Abel bound on `Finset.Ioc A B` (`A ≤ B`). -/
lemma abel_sum_Ioc_bound (f : ℕ → ℝ) (g : ℕ → ℂ) {A B : ℕ} {G_max G_diff : ℝ}
    (hG_max : ∀ n ∈ Finset.Ioc A B, ‖g n‖ ≤ G_max)
    (hG_diff : ∀ u ∈ Finset.Ico (A + 1) B, ‖g u - g (u + 1)‖ ≤ G_diff) :
    ‖∑ n ∈ Finset.Ioc A B, (f n : ℂ) * g n‖ ≤
      G_max * |∑ n ∈ Finset.Ioc A B, f n| +
      G_diff * ∑ u ∈ Finset.Ico (A + 1) B, |∑ n ∈ Finset.Ioc A u, f n| := by
  by_cases hAB : A < B
  · rw [abel_sum_Ioc_eq f g hAB]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hG_max B (Finset.mem_Ioc.mpr ⟨hAB, le_rfl⟩)) (abs_nonneg _)
    · calc ‖∑ u ∈ Finset.Ico (A + 1) B, ((∑ n ∈ Finset.Ioc A u, f n : ℝ) : ℂ) * (g u - g (u + 1))‖
          ≤ ∑ u ∈ Finset.Ico (A + 1) B, ‖((∑ n ∈ Finset.Ioc A u, f n : ℝ) : ℂ) * (g u - g (u + 1))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ u ∈ Finset.Ico (A + 1) B, G_diff * |∑ n ∈ Finset.Ioc A u, f n| :=
            Finset.sum_le_sum fun u hu => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
              exact mul_le_mul_of_nonneg_right (hG_diff u hu) (abs_nonneg _)
        _ = G_diff * ∑ u ∈ Finset.Ico (A + 1) B, |∑ n ∈ Finset.Ioc A u, f n| := (Finset.mul_sum _ _ _).symm
  · have h1 : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty (by omega)
    have h2 : Finset.Ico (A + 1) B = ∅ := Finset.Ico_eq_empty (by omega)
    rw [h1, h2]; simp

/-- Exact continuous-integral representation of a floor-indexed finite sum:
`∑_{u ∈ Ico A B} F u = ∫ y in Set.Icc (A : ℝ) (B : ℝ), F ⌊y⌋₊` for `A ≤ B`. -/
lemma sum_Ico_eq_integral_floor (F : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    (∑ u ∈ Finset.Ico A B, F u) = ∫ y in Set.Icc (A : ℝ) (B : ℝ), F ⌊y⌋₊ := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp [Set.Icc_self]
  | succ k hAk ih =>
    have hIco : Finset.Ico A (k + 1) = insert k (Finset.Ico A k) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]
    have hAk_r : (A : ℝ) ≤ (k : ℝ) := by exact_mod_cast hAk
    have hk_r : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hAk_r.trans hk_r), ← intervalIntegral.integral_of_le hAk_r]
    have hi_le : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable (fun y : ℝ => F ⌊y⌋₊) volume a b := fun {a b} hab => by
      have hmeas : Measurable (fun y : ℝ => F ⌊y⌋₊) := (Measurable.of_discrete (f := F)).comp measurable_floor_nat
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      refine Integrable.mono' (g := fun _ => ∑ m ∈ Finset.Icc 0 ⌊b⌋₊, |F m|)
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs]
      have hmem : ⌊y⌋₊ ∈ Finset.Icc 0 ⌊b⌋₊ := Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono hy.2⟩
      exact Finset.single_le_sum (fun m _ => abs_nonneg (F m)) hmem
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi_le hAk_r) (hi_le hk_r)]
    have hstep : ∫ y in (k : ℝ)..((k + 1 : ℕ) : ℝ), F ⌊y⌋₊ = F k := by
      have hcongr : ∫ y in (k : ℝ)..((k + 1 : ℕ) : ℝ), F ⌊y⌋₊ =
          ∫ _y in (k : ℝ)..((k + 1 : ℕ) : ℝ), F k := by
        rw [intervalIntegral.integral_of_le hk_r, intervalIntegral.integral_of_le hk_r]
        have hae : ∀ᵐ y ∂(volume.restrict (Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ))), F ⌊y⌋₊ = F k := by
          have hne : ∀ᵐ y ∂volume, y ≠ ((k + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with y hy hny
          have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg k) hy.1.le
          have hlt : y < (k : ℝ) + 1 := by
            have := hy.2; push_cast at this hny; exact lt_of_le_of_ne this hny
          have hfl : ⌊y⌋₊ = k := (Nat.floor_eq_iff hy0).mpr ⟨hy.1.le, hlt⟩
          rw [hfl]
        exact MeasureTheory.integral_congr_ae hae
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [hstep, add_comm]

/-- Abel-summation error functional for `h`, scale factors `0 < c_A < c_B`, at scale `T₀`:
`abelErr h c_A c_B T₀ = moebiusIntervalNorm h (c_A T₀) (c_B T₀) + (1 / (c_B T₀)^2) * ∑_{u ∈ Ico (⌊c_A T₀⌋₊ + 1) ⌊c_B T₀⌋₊} |S_h(c_A T₀, u)|`. -/
def abelErr (h : ℕ) (c_A c_B T₀ : ℝ) : ℝ :=
  moebiusIntervalNorm h (c_A * T₀) (c_B * T₀) +
  (1 / (c_B * T₀) ^ 2) * ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
    |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
      (c_A * T₀) (u : ℝ)|

lemma abelErr_nonneg (h : ℕ) (c_A c_B T₀ : ℝ) : 0 ≤ abelErr h c_A c_B T₀ :=
  add_nonneg (moebiusIntervalNorm_nonneg _ _ _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-- **Haar-Abel `L¹` Bridge (`haar_abelErr_bound`):**
Converts a uniform `L¹` Haar bound `E_avg` on `moebiusCorrNorm h` into an `L¹` Haar bound on
`abelErr h c_A c_B T₀` via `sum_Ico_eq_integral_floor`, substitution `y = s * T₀`, Tonelli on
`[√X, X] × [c_A, c_B]`, and `dyadic_telescoping_haar_bound`. -/
theorem haar_abelErr_bound {h k : ℕ} {X c_A c_B E_avg : ℝ}
    (hX : 16 ≤ X) (hcA : 0 < c_A) (hcAB : c_A ≤ c_B)
    (h2k : (2 : ℝ) ^ k ≤ c_A * Real.sqrt X) (hcB_hi : c_B ≤ Real.sqrt X)
    (hcA_inv : 1 / c_A ≤ Real.sqrt X)
    (hAvg : (1 / Real.log X) * ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u ≤ E_avg) :
    (1 / Real.log X) * ∫ T₀ in Set.Icc (Real.sqrt X) X, abelErr h c_A c_B T₀ / T₀ ≤
      2 * (2 * E_avg + (8 * (|Real.log c_B| + |Real.log c_A| + 4)) / Real.log X +
        (1 / (2 : ℝ) ^ k + 1 / (c_A * Real.sqrt X))) := by
  have hX_pos : 0 < X := by linarith
  have hL_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hsq_le_X : Real.sqrt X ≤ X := by
    have : Real.sqrt X ≤ Real.sqrt (X * X) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_mul_self hX_pos.le] at this
  have hcB_pos : 0 < c_B := lt_of_lt_of_le hcA hcAB
  set B_err := 2 * E_avg + (8 * (|Real.log c_B| + |Real.log c_A| + 4)) / Real.log X +
      (1 / (2 : ℝ) ^ k + 1 / (c_A * Real.sqrt X))
  -- Step 1: Bound the first term `moebiusIntervalNorm h (c_A T₀) (c_B T₀)` directly by `B_err`
  have hterm1 : (1 / Real.log X) * ∫ T₀ in Set.Icc (Real.sqrt X) X,
      moebiusIntervalNorm h (c_A * T₀) (c_B * T₀) / T₀ ≤ B_err := by
    have h1 := dyadic_telescoping_haar_bound (h := h) (k := k) hX hcA hcAB h2k hcB_hi hcA_inv
    have hinv_le : 1 / (c_B * Real.sqrt X) ≤ 1 / (c_A * Real.sqrt X) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hcAB hsq_pos.le)
    have hlog_le : (4 * (|Real.log c_B| + |Real.log c_A| + 4)) / Real.log X ≤
        (8 * (|Real.log c_B| + |Real.log c_A| + 4)) / Real.log X :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg (Real.log c_B), abs_nonneg (Real.log c_A)]) hL_pos.le
    linarith
  -- Step 2: Pointwise bound on the second term via `sum_Ico_eq_integral_floor` + `y = s * T₀`
  let K : ℝ → ℝ → ℝ := fun T₀ s => moebiusIntervalNorm h (c_A * T₀) (s * T₀) / T₀
  have hpt_term2 : ∀ T₀ ∈ Set.Icc (Real.sqrt X) X,
      ((1 / (c_B * T₀) ^ 2) * ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
        |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
          (c_A * T₀) (u : ℝ)|) / T₀ ≤
      (1 / c_B) * ∫ s in Set.Icc c_A c_B, K T₀ s := fun T₀ hT => by
    have hT_pos : 0 < T₀ := lt_of_lt_of_le hsq_pos hT.1
    by_cases hlt : ⌊c_A * T₀⌋₊ + 1 ≤ ⌊c_B * T₀⌋₊
    · let F : ℕ → ℝ := fun u => |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) *
        (ArithmeticFunction.moebius (n + h) : ℝ)) (c_A * T₀) (u : ℝ)|
      have hsum_eq : ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊, F u =
          ∫ y in Set.Icc ((⌊c_A * T₀⌋₊ + 1 : ℕ) : ℝ) (⌊c_B * T₀⌋₊ : ℝ), F ⌊y⌋₊ :=
        sum_Ico_eq_integral_floor F hlt
      have hsub_y : Set.Icc ((⌊c_A * T₀⌋₊ + 1 : ℕ) : ℝ) (⌊c_B * T₀⌋₊ : ℝ) ⊆ Set.Icc (c_A * T₀) (c_B * T₀) :=
        fun y hy => ⟨(Nat.lt_floor_add_one (c_A * T₀)).le.trans (by push_cast at hy; exact hy.1),
          hy.2.trans (Nat.floor_le (by positivity))⟩
      have hFy_eq : ∀ y ∈ Set.Icc (c_A * T₀) (c_B * T₀), F ⌊y⌋₊ =
          y * moebiusIntervalNorm h (c_A * T₀) y := fun y hy => by
        have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos hcA hT_pos) hy.1
        unfold F moebiusIntervalNorm intervalSum
        rw [Nat.floor_natCast, abs_mul, abs_of_pos (one_div_pos.mpr hy_pos)]
        field_simp [hy_pos.ne']
      have hFy_le : ∀ y ∈ Set.Icc (c_A * T₀) (c_B * T₀), F ⌊y⌋₊ ≤
          (c_B * T₀) * moebiusIntervalNorm h (c_A * T₀) y := fun y hy => by
        rw [hFy_eq y hy]
        exact mul_le_mul_of_nonneg_right hy.2 (moebiusIntervalNorm_nonneg _ _ _)
      have hmeas_F : Measurable (fun y : ℝ => F ⌊y⌋₊) := (Measurable.of_discrete (f := F)).comp measurable_floor_nat
      have hi_F : IntegrableOn (fun y : ℝ => F ⌊y⌋₊) (Set.Icc (c_A * T₀) (c_B * T₀)) volume := by
        refine Integrable.mono' (g := fun _ => 2 * (c_B * T₀))
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) hmeas_F.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        have hy1 : 1 ≤ y := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith [hy.1, hT.1]
        exact (hFy_le y hy).trans (by
          have hle2 := moebiusIntervalNorm_le_two h (N := c_A * T₀) (M := y) (by positivity) hy1
          nlinarith [mul_pos hcB_pos hT_pos])
      have hi_rhs : IntegrableOn (fun y : ℝ => (c_B * T₀) * moebiusIntervalNorm h (c_A * T₀) y)
          (Set.Icc (c_A * T₀) (c_B * T₀)) volume := by
        have hcongr : Set.EqOn (fun y : ℝ => (c_B * T₀) * moebiusIntervalNorm h (c_A * T₀) y)
            (fun y : ℝ => (c_B * T₀) * (F ⌊y⌋₊ / y)) (Set.Icc (c_A * T₀) (c_B * T₀)) := fun y hy => by
          have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos hcA hT_pos) hy.1
          dsimp only; rw [hFy_eq y hy]; field_simp [hy_pos.ne']
        have hi_div : IntegrableOn (fun y : ℝ => F ⌊y⌋₊ / y) (Set.Icc (c_A * T₀) (c_B * T₀)) volume :=
          integrableOn_div_of_bounded hmeas_F (mul_pos hcA hT_pos) (M := 2 * (c_B * T₀)) fun y hy => by
            rw [abs_of_nonneg (abs_nonneg _)]
            have hy1 : 1 ≤ y := by have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); nlinarith [hy.1, hT.1]
            exact (hFy_le y hy).trans (by
              have hle2 := moebiusIntervalNorm_le_two h (N := c_A * T₀) (M := y) (by positivity) hy1
              nlinarith [mul_pos hcB_pos hT_pos])
        exact IntegrableOn.congr_fun (Integrable.const_mul hi_div (c_B * T₀)) hcongr.symm measurableSet_Icc
      have hint_le : ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊, F u ≤
          (c_B * T₀) * ∫ y in Set.Icc (c_A * T₀) (c_B * T₀), moebiusIntervalNorm h (c_A * T₀) y := by
        rw [hsum_eq, ← MeasureTheory.integral_const_mul]
        calc ∫ y in Set.Icc ((⌊c_A * T₀⌋₊ + 1 : ℕ) : ℝ) (⌊c_B * T₀⌋₊ : ℝ), F ⌊y⌋₊
            ≤ ∫ y in Set.Icc (c_A * T₀) (c_B * T₀), F ⌊y⌋₊ :=
              setIntegral_mono_set hi_F (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall hsub_y)
          _ ≤ ∫ y in Set.Icc (c_A * T₀) (c_B * T₀), (c_B * T₀) * moebiusIntervalNorm h (c_A * T₀) y :=
              setIntegral_mono_on hi_F hi_rhs measurableSet_Icc hFy_le
      -- Change variables `y = s * T₀` in `∫ y in Icc (c_A * T₀) (c_B * T₀)`
      have hsubst : ∫ y in Set.Icc (c_A * T₀) (c_B * T₀), moebiusIntervalNorm h (c_A * T₀) y =
          T₀ * ∫ s in Set.Icc c_A c_B, moebiusIntervalNorm h (c_A * T₀) (s * T₀) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right hcAB hT_pos.le),
          ← intervalIntegral.integral_of_le hcAB]
        have hcomp := intervalIntegral.integral_comp_mul_right
          (f := fun y => moebiusIntervalNorm h (c_A * T₀) y) (a := c_A) (b := c_B) hT_pos.ne'
        rw [smul_eq_mul] at hcomp
        calc ∫ y in (c_A * T₀)..(c_B * T₀), moebiusIntervalNorm h (c_A * T₀) y
            = T₀ * (T₀⁻¹ * ∫ y in (c_A * T₀)..(c_B * T₀), moebiusIntervalNorm h (c_A * T₀) y) := by
              field_simp [hT_pos.ne']
          _ = T₀ * ∫ s in c_A..c_B, moebiusIntervalNorm h (c_A * T₀) (s * T₀) := by rw [hcomp]
      rw [hsubst] at hint_le
      have hdiv_T : ((1 / (c_B * T₀) ^ 2) * ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊, F u) / T₀ ≤
          (1 / c_B) * ∫ s in Set.Icc c_A c_B, moebiusIntervalNorm h (c_A * T₀) (s * T₀) / T₀ := by
        have h1 := mul_le_mul_of_nonneg_left hint_le (show 0 ≤ (1 / (c_B * T₀) ^ 2) / T₀ by positivity)
        have hL_eq : ((1 / (c_B * T₀) ^ 2) / T₀) * ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊, F u =
            ((1 / (c_B * T₀) ^ 2) * ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊, F u) / T₀ := by ring
        have hR_eq : ((1 / (c_B * T₀) ^ 2) / T₀) * ((c_B * T₀) * (T₀ * ∫ s in Set.Icc c_A c_B, moebiusIntervalNorm h (c_A * T₀) (s * T₀))) =
            (1 / c_B) * ∫ s in Set.Icc c_A c_B, moebiusIntervalNorm h (c_A * T₀) (s * T₀) / T₀ := by
          rw [MeasureTheory.integral_div]; field_simp [hcB_pos.ne', hT_pos.ne']
        linarith
      exact hdiv_T
    · have hemp : Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊ = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, mul_zero, zero_div]
      exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun s _ =>
        div_nonneg (moebiusIntervalNorm_nonneg _ _ _) hT_pos.le)
  -- Step 3: Integrate `hpt_term2` over `T₀ ∈ [√X, X]` and apply Tonelli (`integral_integral_swap`)!
  have hK_meas : Measurable (Function.uncurry K) := by
    have hfloor_prod : Measurable (fun p : ℝ × ℝ => ⌊p.2 * p.1⌋₊) :=
      measurable_floor_nat.comp (measurable_snd.mul measurable_fst)
    have hfloor_A : Measurable (fun p : ℝ × ℝ => ⌊c_A * p.1⌋₊) :=
      measurable_floor_nat.comp (measurable_const.mul measurable_fst)
    let G0 : ℕ × ℕ → ℝ := fun ab => ∑ n ∈ Finset.Ioc ab.1 ab.2,
      (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)
    have hsum_meas : Measurable (fun p : ℝ × ℝ =>
        intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
          (c_A * p.1) (p.2 * p.1)) := by
      have hrew2 : (fun p : ℝ × ℝ => intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) *
            (ArithmeticFunction.moebius (n + h) : ℝ)) (c_A * p.1) (p.2 * p.1)) =
          fun p => G0 (⌊c_A * p.1⌋₊, ⌊p.2 * p.1⌋₊) := rfl
      rw [hrew2]
      exact (Measurable.of_discrete (f := G0)).comp (hfloor_A.prodMk hfloor_prod)
    unfold Function.uncurry K moebiusIntervalNorm
    exact (((measurable_const.div (measurable_snd.mul measurable_fst)).mul hsum_meas).abs).div measurable_fst
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Set.Icc (Real.sqrt X) X)).prod (volume.restrict (Set.Icc c_A c_B))) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (Real.sqrt X) X)) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure (volume.restrict (Set.Icc c_A c_B)) := ⟨by simp⟩
    refine Integrable.mono' (g := fun _ => 2 / Real.sqrt X) (integrable_const _)
      hK_meas.aestronglyMeasurable ?_
    have hae := ae_restrict_mem (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      ((measurableSet_Icc (a := Real.sqrt X) (b := X)).prod (measurableSet_Icc (a := c_A) (b := c_B)))
    rw [Measure.prod_restrict]
    filter_upwards [hae] with p hp
    have hT_pos : 0 < p.1 := lt_of_lt_of_le hsq_pos hp.1.1
    dsimp only [Function.uncurry, K]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (moebiusIntervalNorm_nonneg _ _ _) hT_pos.le)]
    have h1_sT : 1 ≤ p.2 * p.1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith [hp.1.1, hp.2.1]
    exact div_le_div₀ (by norm_num) (moebiusIntervalNorm_le_two h (by positivity) h1_sT) hsq_pos hp.1.1
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have htonelli : (1 / Real.log X) * ∫ T₀ in Set.Icc (Real.sqrt X) X,
        ((1 / c_B) * ∫ s in Set.Icc c_A c_B, K T₀ s) ≤ B_err := by
    rw [MeasureTheory.integral_const_mul, hswap]
    have hinner : ∀ s ∈ Set.Icc c_A c_B,
        ∫ T₀ in Set.Icc (Real.sqrt X) X, K T₀ s ≤ Real.log X * B_err := fun s hs => by
      have h1 := dyadic_telescoping_haar_bound (h := h) (k := k) hX hcA hs.1 h2k (hs.2.trans hcB_hi) hcA_inv
      have hs_pos : 0 < s := lt_of_lt_of_le hcA hs.1
      have hlog_s : |Real.log s| ≤ |Real.log c_B| + |Real.log c_A| := by
        have hlo := Real.log_le_log hcA hs.1
        have hhi := Real.log_le_log hs_pos hs.2
        rw [abs_le]; constructor <;> linarith [neg_abs_le (Real.log c_A), le_abs_self (Real.log c_B),
          abs_nonneg (Real.log c_A), abs_nonneg (Real.log c_B)]
      have hinv_le : 1 / (s * Real.sqrt X) ≤ 1 / (c_A * Real.sqrt X) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hs.1 hsq_pos.le)
      have hlog_le : (4 * (|Real.log s| + |Real.log c_A| + 4)) / Real.log X ≤
          (8 * (|Real.log c_B| + |Real.log c_A| + 4)) / Real.log X :=
        div_le_div_of_nonneg_right (by linarith [abs_nonneg (Real.log c_B), abs_nonneg (Real.log c_A)]) hL_pos.le
      have hdiv_le : (1 / Real.log X) * ∫ T₀ in Set.Icc (Real.sqrt X) X, K T₀ s ≤ B_err := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv_le hL_pos.le
      have hcancel : Real.log X * ((1 / Real.log X) * ∫ T₀ in Set.Icc (Real.sqrt X) X, K T₀ s) =
          ∫ T₀ in Set.Icc (Real.sqrt X) X, K T₀ s := by field_simp [hL_pos.ne']
      linarith
    have hi_s : IntegrableOn (fun s => ∫ T₀ in Set.Icc (Real.sqrt X) X, K T₀ s) (Set.Icc c_A c_B) volume :=
      hK_int.integral_prod_right
    have houter : ∫ s in Set.Icc c_A c_B, ∫ T₀ in Set.Icc (Real.sqrt X) X, K T₀ s ≤
        (c_B - c_A) * (Real.log X * B_err) := by
      have hmono := setIntegral_mono_on hi_s (integrableOn_const (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc hinner
      rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hmono
      exact hmono
    have hB_nn : 0 ≤ B_err := by
      have hE_nn : 0 ≤ E_avg :=
        (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun u hu =>
          div_nonneg (moebiusCorrNorm_nonneg h u) (lt_of_lt_of_le hsq_pos hu.1).le)).trans hAvg
      positivity
    have hcb_le : (c_B - c_A) / c_B ≤ 1 := by rw [div_le_one hcB_pos]; linarith
    calc (1 / Real.log X) * ((1 / c_B) * ∫ s in Set.Icc c_A c_B, ∫ T₀ in Set.Icc (Real.sqrt X) X, K T₀ s)
        ≤ (1 / Real.log X) * ((1 / c_B) * ((c_B - c_A) * (Real.log X * B_err))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left houter (by positivity)) (by positivity)
      _ = ((c_B - c_A) / c_B) * B_err := by field_simp [hL_pos.ne', hcB_pos.ne']
      _ ≤ 1 * B_err := mul_le_mul_of_nonneg_right hcb_le hB_nn
      _ = B_err := one_mul B_err
  -- Combine Term 1 + Term 2 on `abelErr`
  have hi_t1 : IntegrableOn (fun T₀ => moebiusIntervalNorm h (c_A * T₀) (c_B * T₀) / T₀)
      (Set.Icc (Real.sqrt X) X) volume := by
    let G1 : ℕ × ℕ → ℝ := fun ab => ∑ n ∈ Finset.Ioc ab.1 ab.2,
      (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)
    have hmeas1 : Measurable (fun T₀ : ℝ => moebiusIntervalNorm h (c_A * T₀) (c_B * T₀)) := by
      have hrew : (fun T₀ : ℝ => moebiusIntervalNorm h (c_A * T₀) (c_B * T₀)) =
          fun T₀ => |(1 / (c_B * T₀)) * G1 (⌊c_A * T₀⌋₊, ⌊c_B * T₀⌋₊)| := rfl
      rw [hrew]
      exact ((measurable_const.div (measurable_const.mul measurable_id)).mul
        ((Measurable.of_discrete (f := G1)).comp ((measurable_floor_nat.comp (measurable_const.mul measurable_id)).prodMk
          (measurable_floor_nat.comp (measurable_const.mul measurable_id))))).abs
    exact integrableOn_div_of_bounded hmeas1 hsq_pos (M := 2) fun T₀ hT => by
      rw [abs_of_nonneg (moebiusIntervalNorm_nonneg _ _ _)]
      have h1_cBT : 1 ≤ c_B * T₀ := by have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); nlinarith [hT.1]
      exact moebiusIntervalNorm_le_two h (by nlinarith [hT.1]) h1_cBT
  have hi_t2 : IntegrableOn (fun T₀ => ((1 / (c_B * T₀) ^ 2) * ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
        |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
          (c_A * T₀) (u : ℝ)|) / T₀) (Set.Icc (Real.sqrt X) X) volume := by
    have hmeas2 : Measurable (fun T₀ : ℝ => (1 / (c_B * T₀) ^ 2) * ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
        |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
          (c_A * T₀) (u : ℝ)|) := by
      let G : ℕ × ℕ → ℝ := fun ab => ∑ u ∈ Finset.Ico (ab.1 + 1) ab.2,
        |∑ n ∈ Finset.Ioc ab.1 u, (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)|
      have hrew : (fun T₀ : ℝ => (1 / (c_B * T₀) ^ 2) * ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
          |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
            (c_A * T₀) (u : ℝ)|) = fun T₀ => (1 / (c_B * T₀) ^ 2) * G (⌊c_A * T₀⌋₊, ⌊c_B * T₀⌋₊) := by
        ext T₀; congr 1; dsimp only [G]
        refine Finset.sum_congr rfl fun u _ => by unfold intervalSum; rw [Nat.floor_natCast]
      rw [hrew]
      exact (measurable_const.div ((measurable_const.mul measurable_id).pow_const 2)).mul
        ((Measurable.of_discrete (f := G)).comp ((measurable_floor_nat.comp (measurable_const.mul measurable_id)).prodMk
          (measurable_floor_nat.comp (measurable_const.mul measurable_id))))
    exact integrableOn_div_of_bounded hmeas2 hsq_pos (M := 2) fun T₀ hT => by
      have hT_pos : 0 < T₀ := lt_of_lt_of_le hsq_pos hT.1
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
      have hle_sum : ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
          |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
            (c_A * T₀) (u : ℝ)| ≤ (c_B * T₀) ^ 2 := by
        have hcard : (((Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊).card : ℕ) : ℝ) ≤ c_B * T₀ := by
          rw [Nat.card_Ico]
          have hsub : ((⌊c_B * T₀⌋₊ - (⌊c_A * T₀⌋₊ + 1) : ℕ) : ℝ) ≤ (⌊c_B * T₀⌋₊ : ℝ) := by
            exact_mod_cast Nat.sub_le ⌊c_B * T₀⌋₊ (⌊c_A * T₀⌋₊ + 1)
          exact hsub.trans (Nat.floor_le (by positivity))
        have hterm : ∀ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
            |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
              (c_A * T₀) (u : ℝ)| ≤ c_B * T₀ := fun u hu => by
          unfold intervalSum; rw [Nat.floor_natCast]
          have hu_le : (u : ℝ) ≤ c_B * T₀ := (by exact_mod_cast (Finset.mem_Ico.mp hu).2.le : (u : ℝ) ≤ (⌊c_B * T₀⌋₊ : ℝ)).trans
            (Nat.floor_le (by positivity))
          calc _ ≤ ∑ n ∈ Finset.Ioc ⌊c_A * T₀⌋₊ u,
                  |(ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _n ∈ Finset.Ioc ⌊c_A * T₀⌋₊ u, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
                rw [abs_mul]
                nlinarith [abs_moebius_real_le_one n, abs_moebius_real_le_one (n + h),
                  abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (ArithmeticFunction.moebius (n + h) : ℝ)]
            _ = (((Finset.Ioc ⌊c_A * T₀⌋₊ u).card : ℕ) : ℝ) := by simp
            _ ≤ (u : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le u ⌊c_A * T₀⌋₊
            _ ≤ c_B * T₀ := hu_le
        calc _ ≤ ∑ _u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊, (c_B * T₀) := Finset.sum_le_sum hterm
          _ = (((Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊).card : ℕ) : ℝ) * (c_B * T₀) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (c_B * T₀) * (c_B * T₀) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (c_B * T₀) ^ 2 := by ring
      calc (1 / (c_B * T₀) ^ 2) * _ ≤ (1 / (c_B * T₀) ^ 2) * (c_B * T₀) ^ 2 := mul_le_mul_of_nonneg_left hle_sum (by positivity)
        _ = 1 := by field_simp [(mul_pos hcB_pos hT_pos).ne']
        _ ≤ 2 := by norm_num
  have hterm2 : (1 / Real.log X) * ∫ T₀ in Set.Icc (Real.sqrt X) X,
      ((1 / (c_B * T₀) ^ 2) * ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
        |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
          (c_A * T₀) (u : ℝ)|) / T₀ ≤ B_err := by
    have hmono := setIntegral_mono_on hi_t2 (hK_int.integral_prod_left.const_mul (1 / c_B)) measurableSet_Icc hpt_term2
    exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans htonelli
  have hrew_abel : (fun T₀ : ℝ => abelErr h c_A c_B T₀ / T₀) =
      fun T₀ => moebiusIntervalNorm h (c_A * T₀) (c_B * T₀) / T₀ +
        ((1 / (c_B * T₀) ^ 2) * ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
          |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
            (c_A * T₀) (u : ℝ)|) / T₀ := by ext T₀; unfold abelErr; ring
  rw [hrew_abel, MeasureTheory.integral_add hi_t1 hi_t2, mul_add]
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `abel_sum_Ioc_eq` on `Ioc 0 2` with constant `f = 1`, `g = 1`. -/
example :
    (∑ _n ∈ Finset.Ioc 0 2, ((1 : ℝ) : ℂ) * (1 : ℂ)) =
      ((∑ _n ∈ Finset.Ioc 0 2, (1 : ℝ) : ℝ) : ℂ) * (1 : ℂ) +
      ∑ u ∈ Finset.Ico (0 + 1) 2, ((∑ _n ∈ Finset.Ioc 0 u, (1 : ℝ) : ℝ) : ℂ) * ((1 : ℂ) - 1) :=
  abel_sum_Ioc_eq (fun _ => 1) (fun _ => 1) (by norm_num)

end BallotBessel.ChowlaShell
