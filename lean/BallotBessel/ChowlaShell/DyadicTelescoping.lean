/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TT25Thm31Mu
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Telescoping Bridge (`DyadicTelescoping`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) bridge from
dyadic two-point Möbius Chowla (`tt25_log_avg_mu_chowla`) to arbitrary sub-intervals `(A, B]`:
1. `dyadic_telescoping_sum`: exact algebraic identity
   `S(N, M) = ∑_{j=1}^k (D(M / 2^j) - D(N / 2^j)) + S(N / 2^k, M / 2^k)`.
2. `dyadic_telescoping_haar_bound`: converts `tt25_log_avg_mu_chowla` to an `L¹` Haar bound on
   `(1 / (c_M T₀)) |S_h(c_N T₀, c_M T₀)|` with ZERO `k`-loss (geometric weight `2^{-j}`),
   consumed downstream by `HaarAbelBridge`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory

noncomputable section

/-! ## Part 1: Exact Dyadic Telescoping Identity & Geometric-Weight Haar Bound -/

/-- Interval sum `S_f(A, B) = ∑_{n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊} f n`. -/
def intervalSum (f : ℕ → ℝ) (A B : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f n

/-- Prefix-difference representation `intervalSum f A B = F ⌊B⌋₊ - F ⌊A⌋₊` for `0 ≤ A ≤ B`. -/
lemma intervalSum_eq_prefix_sub (f : ℕ → ℝ) {A B : ℝ} (_hA : 0 ≤ A) (hAB : A ≤ B) :
    intervalSum f A B =
      (∑ n ∈ Finset.Icc 1 ⌊B⌋₊, f n) - (∑ n ∈ Finset.Icc 1 ⌊A⌋₊, f n) := by
  unfold intervalSum
  have hle : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hAB
  have hunion : Finset.Icc 1 ⌊B⌋₊ = Finset.Icc 1 ⌊A⌋₊ ∪ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊A⌋₊) (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊) :=
    Finset.disjoint_left.mpr fun n h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  rw [hunion, Finset.sum_union hdisj]; ring

/-- **Exact Dyadic Telescoping Identity (`dyadic_telescoping_sum`):**
For any `f : ℕ → ℝ`, `0 ≤ N ≤ M`, and `k : ℕ`:
`S(N, M) = ∑_{j=1}^k (D(M / 2^j) - D(N / 2^j)) + S(N / 2^k, M / 2^k)`,
where `D(y) = intervalSum f y (2 * y)`. -/
theorem dyadic_telescoping_sum (f : ℕ → ℝ) {N M : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) (k : ℕ) :
    intervalSum f N M =
      (∑ j ∈ Finset.Icc 1 k,
        (intervalSum f (M / (2 : ℝ) ^ j) (2 * (M / (2 : ℝ) ^ j)) -
         intervalSum f (N / (2 : ℝ) ^ j) (2 * (N / (2 : ℝ) ^ j)))) +
      intervalSum f (N / (2 : ℝ) ^ k) (M / (2 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    set A : ℝ := N / (2 : ℝ) ^ (k + 1)
    set B : ℝ := M / (2 : ℝ) ^ (k + 1)
    have hA : 0 ≤ A := div_nonneg hN (by positivity)
    have hAB : A ≤ B := div_le_div_of_nonneg_right hNM (by positivity)
    have h2A : 2 * A = N / (2 : ℝ) ^ k := by dsimp only [A]; rw [pow_succ]; ring
    have h2B : 2 * B = M / (2 : ℝ) ^ k := by dsimp only [B]; rw [pow_succ]; ring
    have hstep : intervalSum f (2 * A) (2 * B) =
        (intervalSum f B (2 * B) - intervalSum f A (2 * A)) + intervalSum f A B := by
      rw [intervalSum_eq_prefix_sub f (by linarith) (by linarith),
        intervalSum_eq_prefix_sub f (by linarith) (by linarith),
        intervalSum_eq_prefix_sub f hA (by linarith),
        intervalSum_eq_prefix_sub f hA hAB]
      ring
    rw [← h2A, ← h2B] at ih
    linarith

/-- Normalized two-point Möbius interval sum `|(1 / M) * ∑_{N < n ≤ M} μ(n) μ(n + h)|`. -/
def moebiusIntervalNorm (h : ℕ) (N M : ℝ) : ℝ :=
  |(1 / M) * intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) N M|

lemma moebiusIntervalNorm_nonneg (h : ℕ) (N M : ℝ) : 0 ≤ moebiusIntervalNorm h N M := abs_nonneg _

lemma moebiusIntervalNorm_le_two (h : ℕ) {N M : ℝ} (_hN : 0 ≤ N) (hM : 1 ≤ M) :
    moebiusIntervalNorm h N M ≤ 2 := by
  unfold moebiusIntervalNorm intervalSum
  have hM_pos : 0 < M := by linarith
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hM_pos)]
  have hcard : (((Finset.Ioc ⌊N⌋₊ ⌊M⌋₊).card : ℕ) : ℝ) ≤ M := by
    rw [Nat.card_Ioc]
    have hle : ⌊M⌋₊ - ⌊N⌋₊ ≤ ⌊M⌋₊ := Nat.sub_le _ _
    exact (by exact_mod_cast hle : ((⌊M⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) ≤ (⌊M⌋₊ : ℝ)).trans (Nat.floor_le hM_pos.le)
  have hsum : |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊M⌋₊,
      (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤ M := by
    calc _ ≤ ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊M⌋₊, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Ioc ⌊N⌋₊ ⌊M⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
          rw [abs_mul]; nlinarith [abs_moebius_real_le_one n, abs_moebius_real_le_one (n + h),
            abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (ArithmeticFunction.moebius (n + h) : ℝ)]
      _ = (((Finset.Ioc ⌊N⌋₊ ⌊M⌋₊).card : ℕ) : ℝ) := by simp
      _ ≤ M := hcard
  calc (1 / M) * |_| ≤ (1 / M) * M := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp [hM_pos.ne']
    _ ≤ 2 := by norm_num

/-- Pointwise dyadic telescoping bound with geometric weights `2^{-j}` (zero `k`-loss). -/
lemma moebiusIntervalNorm_le_telescoping (h : ℕ) {N M : ℝ} (hN : 0 < N) (hNM : N ≤ M) (k : ℕ) :
    moebiusIntervalNorm h N M ≤
      (∑ j ∈ Finset.Icc 1 k, (1 / (2 : ℝ) ^ j) *
        (moebiusCorrNorm h (M / (2 : ℝ) ^ j) + moebiusCorrNorm h (N / (2 : ℝ) ^ j))) +
      (1 / (2 : ℝ) ^ k + 1 / M) := by
  have hM_pos : 0 < M := lt_of_lt_of_le hN hNM
  unfold moebiusIntervalNorm
  rw [dyadic_telescoping_sum _ hN.le hNM k, abs_mul, abs_of_pos (one_div_pos.mpr hM_pos)]
  set f : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)
  have hf1 : ∀ n, |f n| ≤ 1 := fun n => by
    dsimp only [f]; rw [abs_mul]
    nlinarith [abs_moebius_real_le_one n, abs_moebius_real_le_one (n + h),
      abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (ArithmeticFunction.moebius (n + h) : ℝ)]
  have htail : |intervalSum f (N / (2 : ℝ) ^ k) (M / (2 : ℝ) ^ k)| ≤ M / (2 : ℝ) ^ k + 1 := by
    unfold intervalSum
    have hcard : (((Finset.Ioc ⌊N / (2 : ℝ) ^ k⌋₊ ⌊M / (2 : ℝ) ^ k⌋₊).card : ℕ) : ℝ) ≤ M / (2 : ℝ) ^ k := by
      rw [Nat.card_Ioc]
      exact (by exact_mod_cast Nat.sub_le _ _ : ((⌊M / (2 : ℝ) ^ k⌋₊ - ⌊N / (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) ≤
        (⌊M / (2 : ℝ) ^ k⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    calc |∑ n ∈ Finset.Ioc ⌊N / (2 : ℝ) ^ k⌋₊ ⌊M / (2 : ℝ) ^ k⌋₊, f n|
        ≤ ∑ n ∈ Finset.Ioc ⌊N / (2 : ℝ) ^ k⌋₊ ⌊M / (2 : ℝ) ^ k⌋₊, |f n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (((Finset.Ioc ⌊N / (2 : ℝ) ^ k⌋₊ ⌊M / (2 : ℝ) ^ k⌋₊).card : ℕ) : ℝ) :=
          (Finset.sum_le_sum fun n _ => hf1 n).trans_eq (by simp)
      _ ≤ M / (2 : ℝ) ^ k + 1 := by linarith
  have hterm_j : ∀ j ∈ Finset.Icc 1 k,
      |intervalSum f (M / (2 : ℝ) ^ j) (2 * (M / (2 : ℝ) ^ j)) -
       intervalSum f (N / (2 : ℝ) ^ j) (2 * (N / (2 : ℝ) ^ j))| ≤
      (M / (2 : ℝ) ^ j) * (moebiusCorrNorm h (M / (2 : ℝ) ^ j) + moebiusCorrNorm h (N / (2 : ℝ) ^ j)) := fun j _ => by
    have h1 : |intervalSum f (M / (2 : ℝ) ^ j) (2 * (M / (2 : ℝ) ^ j))| =
        (M / (2 : ℝ) ^ j) * moebiusCorrNorm h (M / (2 : ℝ) ^ j) := by
      unfold moebiusCorrNorm intervalSum; dsimp only [f]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (div_pos hM_pos (by positivity)))]
      field_simp [(div_pos hM_pos (by positivity)).ne']
    have h2 : |intervalSum f (N / (2 : ℝ) ^ j) (2 * (N / (2 : ℝ) ^ j))| =
        (N / (2 : ℝ) ^ j) * moebiusCorrNorm h (N / (2 : ℝ) ^ j) := by
      unfold moebiusCorrNorm intervalSum; dsimp only [f]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (div_pos hN (by positivity)))]
      field_simp [(div_pos hN (by positivity)).ne']
    have hNMj : N / (2 : ℝ) ^ j ≤ M / (2 : ℝ) ^ j := div_le_div_of_nonneg_right hNM (by positivity)
    have hle2 : (N / (2 : ℝ) ^ j) * moebiusCorrNorm h (N / (2 : ℝ) ^ j) ≤
        (M / (2 : ℝ) ^ j) * moebiusCorrNorm h (N / (2 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_right hNMj (moebiusCorrNorm_nonneg _ _)
    calc |intervalSum f (M / (2 : ℝ) ^ j) (2 * (M / (2 : ℝ) ^ j)) -
            intervalSum f (N / (2 : ℝ) ^ j) (2 * (N / (2 : ℝ) ^ j))|
        ≤ |intervalSum f (M / (2 : ℝ) ^ j) (2 * (M / (2 : ℝ) ^ j))| +
          |intervalSum f (N / (2 : ℝ) ^ j) (2 * (N / (2 : ℝ) ^ j))| := abs_sub _ _
      _ ≤ _ := by rw [h1, h2]; linarith
  have hsum_j : |∑ j ∈ Finset.Icc 1 k, (intervalSum f (M / (2 : ℝ) ^ j) (2 * (M / (2 : ℝ) ^ j)) -
        intervalSum f (N / (2 : ℝ) ^ j) (2 * (N / (2 : ℝ) ^ j)))| ≤
      ∑ j ∈ Finset.Icc 1 k, (M / (2 : ℝ) ^ j) *
        (moebiusCorrNorm h (M / (2 : ℝ) ^ j) + moebiusCorrNorm h (N / (2 : ℝ) ^ j)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_j)
  have htri := abs_add_le
    (∑ j ∈ Finset.Icc 1 k, (intervalSum f (M / (2 : ℝ) ^ j) (2 * (M / (2 : ℝ) ^ j)) -
      intervalSum f (N / (2 : ℝ) ^ j) (2 * (N / (2 : ℝ) ^ j))))
    (intervalSum f (N / (2 : ℝ) ^ k) (M / (2 : ℝ) ^ k))
  calc (1 / M) * |_|
      ≤ (1 / M) * ((∑ j ∈ Finset.Icc 1 k, (M / (2 : ℝ) ^ j) *
          (moebiusCorrNorm h (M / (2 : ℝ) ^ j) + moebiusCorrNorm h (N / (2 : ℝ) ^ j))) +
          (M / (2 : ℝ) ^ k + 1)) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add hsum_j htail)) (by positivity)
    _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_; field_simp [hM_pos.ne']
        · field_simp [hM_pos.ne']

/-- Shifted Haar integral comparison for `g (α * T₀) / T₀` vs `g u / u` on `[√X, X]`:
for `0 < α` with `1 ≤ α * √X`, `∫_{√X}^X g(α T₀) / T₀ ≤ ∫_{√X}^X g(u) / u + 2 * |log α|`. -/
lemma haar_integral_shift_le {h : ℕ} {X α : ℝ} (hX : 16 ≤ X) (hα : 0 < α)
    (hlo : 1 ≤ α * Real.sqrt X) (hhi : α ≤ Real.sqrt X) (_hinv : 1 / α ≤ Real.sqrt X) :
    ∫ T₀ in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h (α * T₀) / T₀ ≤
      (∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u) + 2 * |Real.log α| := by
  have hX_pos : 0 < X := by linarith
  have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hsq_le_X : Real.sqrt X ≤ X := by
    have : Real.sqrt X ≤ Real.sqrt (X * X) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_mul_self hX_pos.le] at this
  have hrew : (fun T₀ : ℝ => moebiusCorrNorm h (α * T₀) / T₀) =
      fun T₀ => moebiusCorrNorm h (T₀ / α⁻¹) / T₀ := by ext T₀; rw [div_inv_eq_mul, mul_comm]
  rw [hrew, haar_integral_comp_div hsq_pos hsq_le_X (inv_pos.mpr hα)]
  simp only [div_inv_eq_mul]
  -- Now compare `Set.Icc (√X * α) (X * α)` with `Set.Icc (√X) X`
  by_cases hα1 : 1 ≤ α
  · -- `[√X α, X α] ⊆ [√X, X] ∪ [X, X α]`
    have hX_le : X ≤ X * α := le_mul_of_one_le_right hX_pos.le hα1
    have hsq_le_sqα : Real.sqrt X ≤ Real.sqrt X * α := le_mul_of_one_le_right hsq_pos.le hα1
    have hsqα_le_X : Real.sqrt X * α ≤ X := by
      have : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
      nlinarith
    have hint_big : IntegrableOn (fun u => moebiusCorrNorm h u / u) (Set.Icc (Real.sqrt X) (X * α)) volume :=
      integrableOn_div_of_bounded (measurable_moebiusCorrNorm h) hsq_pos (M := 2) fun u hu => by
        rw [abs_of_nonneg (moebiusCorrNorm_nonneg h u)]
        have hsq1 : (1 : ℝ) ≤ Real.sqrt X :=
          (show (1 : ℝ) ≤ Real.sqrt 16 by norm_num).trans (Real.sqrt_le_sqrt (by linarith))
        exact moebiusCorrNorm_le_two h (hsq1.trans hu.1)
    have h1 : ∫ u in Set.Icc (Real.sqrt X * α) (X * α), moebiusCorrNorm h u / u ≤
        ∫ u in Set.Icc (Real.sqrt X) (X * α), moebiusCorrNorm h u / u :=
      setIntegral_mono_set hint_big
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            exact div_nonneg (moebiusCorrNorm_nonneg h u) (lt_of_lt_of_le hsq_pos hu.1).le)
        (Filter.Eventually.of_forall fun u hu => ⟨hsq_le_sqα.trans hu.1, hu.2⟩)
    have hsplit : ∫ u in Set.Icc (Real.sqrt X) (X * α), moebiusCorrNorm h u / u =
        (∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u) +
        (∫ u in Set.Icc X (X * α), moebiusCorrNorm h u / u) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hsq_le_X.trans hX_le),
        ← intervalIntegral.integral_of_le hsq_le_X, ← intervalIntegral.integral_of_le hX_le]
      have hi1 : IntervalIntegrable (fun u => moebiusCorrNorm h u / u) volume (Real.sqrt X) X :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hsq_le_X).mpr
          (hint_big.mono_set fun u hu => ⟨hu.1, hu.2.trans hX_le⟩)
      have hi2 : IntervalIntegrable (fun u => moebiusCorrNorm h u / u) volume X (X * α) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hX_le).mpr
          (hint_big.mono_set fun u hu => ⟨hsq_le_X.trans hu.1, hu.2⟩)
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have htail : ∫ u in Set.Icc X (X * α), moebiusCorrNorm h u / u ≤ 2 * |Real.log α| := by
      have hi_rhs : IntegrableOn (fun u => 2 * ((1 : ℝ) / u)) (Set.Icc X (X * α)) volume :=
        (integrableOn_div_of_bounded measurable_const hX_pos (M := 1) (fun _ _ => by norm_num)).const_mul 2
      have hsub : Set.Icc X (X * α) ⊆ Set.Icc (Real.sqrt X) (X * α) := fun u hu => ⟨hsq_le_X.trans hu.1, hu.2⟩
      have hmono := setIntegral_mono_on (hint_big.mono_set hsub) hi_rhs measurableSet_Icc fun u hu => by
        have hle2 := moebiusCorrNorm_le_two h (N := u) (by linarith [hu.1])
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hle2 (by linarith [hu.1])
      rw [MeasureTheory.integral_const_mul, setIntegral_Icc_inv hX_pos hX_le,
        mul_div_cancel_left₀ α hX_pos.ne'] at hmono
      rw [abs_of_nonneg (Real.log_nonneg hα1)]
      exact hmono
    linarith
  · push Not at hα1
    -- `α < 1`: `[√X α, X α] ⊆ [√X α, √X] ∪ [√X, X]`
    have hsqα_pos : 0 < Real.sqrt X * α := mul_pos hsq_pos hα
    have hsqα_le_sq : Real.sqrt X * α ≤ Real.sqrt X := mul_le_of_le_one_right hsq_pos.le hα1.le
    have hXα_le_X : X * α ≤ X := mul_le_of_le_one_right hX_pos.le hα1.le
    have hint_big : IntegrableOn (fun u => moebiusCorrNorm h u / u) (Set.Icc (Real.sqrt X * α) X) volume :=
      integrableOn_div_of_bounded (measurable_moebiusCorrNorm h) hsqα_pos (M := 2) fun u hu => by
        rw [abs_of_nonneg (moebiusCorrNorm_nonneg h u)]
        exact moebiusCorrNorm_le_two h (by linarith [hu.1])
    have h1 : ∫ u in Set.Icc (Real.sqrt X * α) (X * α), moebiusCorrNorm h u / u ≤
        ∫ u in Set.Icc (Real.sqrt X * α) X, moebiusCorrNorm h u / u :=
      setIntegral_mono_set hint_big
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            exact div_nonneg (moebiusCorrNorm_nonneg h u) (lt_of_lt_of_le hsqα_pos hu.1).le)
        (Filter.Eventually.of_forall fun u hu => ⟨hu.1, hu.2.trans hXα_le_X⟩)
    have hsplit : ∫ u in Set.Icc (Real.sqrt X * α) X, moebiusCorrNorm h u / u =
        (∫ u in Set.Icc (Real.sqrt X * α) (Real.sqrt X), moebiusCorrNorm h u / u) +
        (∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hsqα_le_sq.trans hsq_le_X),
        ← intervalIntegral.integral_of_le hsqα_le_sq, ← intervalIntegral.integral_of_le hsq_le_X]
      have hi1 : IntervalIntegrable (fun u => moebiusCorrNorm h u / u) volume (Real.sqrt X * α) (Real.sqrt X) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hsqα_le_sq).mpr
          (hint_big.mono_set fun u hu => ⟨hu.1, hu.2.trans hsq_le_X⟩)
      have hi2 : IntervalIntegrable (fun u => moebiusCorrNorm h u / u) volume (Real.sqrt X) X :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hsq_le_X).mpr
          (hint_big.mono_set fun u hu => ⟨hsqα_le_sq.trans hu.1, hu.2⟩)
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have htail : ∫ u in Set.Icc (Real.sqrt X * α) (Real.sqrt X), moebiusCorrNorm h u / u ≤ 2 * |Real.log α| := by
      have hi_rhs : IntegrableOn (fun u => 2 * ((1 : ℝ) / u)) (Set.Icc (Real.sqrt X * α) (Real.sqrt X)) volume :=
        (integrableOn_div_of_bounded measurable_const hsqα_pos (M := 1) (fun _ _ => by norm_num)).const_mul 2
      have hsub : Set.Icc (Real.sqrt X * α) (Real.sqrt X) ⊆ Set.Icc (Real.sqrt X * α) X :=
        fun u hu => ⟨hu.1, hu.2.trans hsq_le_X⟩
      have hmono := setIntegral_mono_on (hint_big.mono_set hsub) hi_rhs measurableSet_Icc fun u hu => by
        have hle2 := moebiusCorrNorm_le_two h (N := u) (by linarith [hu.1])
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hle2 (lt_of_lt_of_le hsqα_pos hu.1).le
      rw [MeasureTheory.integral_const_mul, setIntegral_Icc_inv hsqα_pos hsqα_le_sq] at hmono
      have hdiv : Real.sqrt X / (Real.sqrt X * α) = α⁻¹ := by field_simp [hsq_pos.ne', hα.ne']
      rw [hdiv, Real.log_inv] at hmono
      rw [abs_of_neg (Real.log_neg hα hα1)]
      exact hmono
    linarith

/-- Elementary geometric series bounds: `∑_{j=1}^k 2^{-j} ≤ 1` and `∑_{j=1}^k j * 2^{-j} ≤ 2`. -/
lemma sum_inv_two_pow_le (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (2 : ℝ) ^ j) ≤ 1 ∧
    (∑ j ∈ Finset.Icc 1 k, ((j : ℝ) / (2 : ℝ) ^ j)) ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    -- Exact closed forms proved simultaneously by induction!
    have hexact : ∀ m : ℕ,
        (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (2 : ℝ) ^ j) = 1 - 1 / (2 : ℝ) ^ m ∧
        (∑ j ∈ Finset.Icc 1 m, ((j : ℝ) / (2 : ℝ) ^ j)) = 2 - ((m : ℝ) + 2) / (2 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ n ihn =>
        have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ihn.1, ihn.2]
        constructor
        · rw [pow_succ]; ring
        · push_cast; rw [pow_succ]; ring
    have he := hexact (k + 1)
    exact ⟨by rw [he.1]; linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 1) by positivity],
      by rw [he.2]; linarith [show (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (k + 1) by positivity]⟩

/-- **Zero-`k`-loss Haar `L¹` bound for arbitrary scaled sub-intervals `(c_N T₀, c_M T₀]`:**
For any `0 < c_N ≤ c_M` and `k ≥ 1` with `2^k ≤ c_N * √X` and `c_M ≤ √X`, `1 / c_N ≤ √X`:
`(1 / log X) * ∫_{√X}^X moebiusIntervalNorm h (c_N T₀) (c_M T₀) / T₀`
`≤ 2 * ((1 / log X) * ∫_{√X}^X moebiusCorrNorm h u / u) + (4 * (|log c_M| + |log c_N| + 4)) / log X + 1 / 2^k + 1 / (c_M * √X)`. -/
theorem dyadic_telescoping_haar_bound {h k : ℕ} {X c_N c_M : ℝ}
    (hX : 16 ≤ X) (hcN : 0 < c_N) (hcNM : c_N ≤ c_M)
    (h2k : (2 : ℝ) ^ k ≤ c_N * Real.sqrt X) (hcM_hi : c_M ≤ Real.sqrt X)
    (_hcN_inv : 1 / c_N ≤ Real.sqrt X) :
    (1 / Real.log X) * ∫ T₀ in Set.Icc (Real.sqrt X) X,
        moebiusIntervalNorm h (c_N * T₀) (c_M * T₀) / T₀ ≤
      2 * ((1 / Real.log X) * ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u) +
      (4 * (|Real.log c_M| + |Real.log c_N| + 4)) / Real.log X +
      (1 / (2 : ℝ) ^ k + 1 / (c_M * Real.sqrt X)) := by
  have hX_pos : 0 < X := by linarith
  have hL_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hsq_le_X : Real.sqrt X ≤ X := by
    have : Real.sqrt X ≤ Real.sqrt (X * X) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_mul_self hX_pos.le] at this
  have hcM_pos : 0 < c_M := lt_of_lt_of_le hcN hcNM
  have h1_le_cMsq : 1 ≤ c_M * Real.sqrt X := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hmeas_int : Measurable (fun T₀ : ℝ => moebiusIntervalNorm h (c_N * T₀) (c_M * T₀)) := by
    let F : ℕ → ℝ := fun m => ∑ n ∈ Finset.Icc 1 m,
      (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)
    have hrew : ∀ T₀ : ℝ, intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) *
        (ArithmeticFunction.moebius (n + h) : ℝ)) (c_N * T₀) (c_M * T₀) =
        if 0 ≤ T₀ then F ⌊c_M * T₀⌋₊ - F ⌊c_N * T₀⌋₊ else 0 := fun T₀ => by
      by_cases hT : 0 ≤ T₀
      · simp only [hT, ↓reduceIte]; exact intervalSum_eq_prefix_sub _ (by positivity) (by nlinarith)
      · simp only [hT, ↓reduceIte]; unfold intervalSum
        have h1 : ⌊c_N * T₀⌋₊ = 0 := Nat.floor_eq_zero.mpr (by nlinarith)
        have h2 : ⌊c_M * T₀⌋₊ = 0 := Nat.floor_eq_zero.mpr (by nlinarith)
        simp [h1, h2]
    unfold moebiusIntervalNorm; simp_rw [hrew]
    exact ((measurable_const.div (measurable_const.mul measurable_id)).mul
      (Measurable.ite (measurableSet_Ici : MeasurableSet {T₀ : ℝ | 0 ≤ T₀})
        (((Measurable.of_discrete (f := F)).comp (measurable_floor_nat.comp (measurable_const.mul measurable_id))).sub
          ((Measurable.of_discrete (f := F)).comp (measurable_floor_nat.comp (measurable_const.mul measurable_id))))
        measurable_const)).abs
  have hi_lhs : IntegrableOn (fun T₀ => moebiusIntervalNorm h (c_N * T₀) (c_M * T₀) / T₀)
      (Set.Icc (Real.sqrt X) X) volume :=
    integrableOn_div_of_bounded hmeas_int hsq_pos (M := 2) fun T₀ hT => by
      rw [abs_of_nonneg (moebiusIntervalNorm_nonneg _ _ _)]
      exact moebiusIntervalNorm_le_two h (by nlinarith [hT.1]) (by nlinarith [hT.1])
  have hi_j : ∀ j ∈ Finset.Icc 1 k, IntegrableOn (fun T₀ =>
      (1 / (2 : ℝ) ^ j) * ((moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) +
        moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀)) / T₀)) (Set.Icc (Real.sqrt X) X) volume := fun j hj => by
    have hj_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hj).2
    have h1_cNj : 1 ≤ (c_N / (2 : ℝ) ^ j) * Real.sqrt X := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
    have h1_cMj : 1 ≤ (c_M / (2 : ℝ) ^ j) * Real.sqrt X := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]; nlinarith
    have hi1 : IntegrableOn (fun T₀ => moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) / T₀) (Set.Icc (Real.sqrt X) X) volume :=
      integrableOn_div_of_bounded ((measurable_moebiusCorrNorm h).comp (measurable_const.mul measurable_id)) hsq_pos
        (M := 2) fun T₀ hT => by
          dsimp only [Function.comp_apply, Pi.mul_apply, id]
          rw [abs_of_nonneg (moebiusCorrNorm_nonneg _ _)]
          exact moebiusCorrNorm_le_two h (h1_cMj.trans (mul_le_mul_of_nonneg_left hT.1 (by positivity)))
    have hi2 : IntegrableOn (fun T₀ => moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀) / T₀) (Set.Icc (Real.sqrt X) X) volume :=
      integrableOn_div_of_bounded ((measurable_moebiusCorrNorm h).comp (measurable_const.mul measurable_id)) hsq_pos
        (M := 2) fun T₀ hT => by
          dsimp only [Function.comp_apply, Pi.mul_apply, id]
          rw [abs_of_nonneg (moebiusCorrNorm_nonneg _ _)]
          exact moebiusCorrNorm_le_two h (h1_cNj.trans (mul_le_mul_of_nonneg_left hT.1 (by positivity)))
    have hrew : (fun T₀ : ℝ => (1 / (2 : ℝ) ^ j) * ((moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) +
        moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀)) / T₀)) =
        fun T₀ => (1 / (2 : ℝ) ^ j) * (moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) / T₀ +
          moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀) / T₀) := by ext T₀; ring
    rw [hrew]; exact (hi1.add hi2).const_mul _
  let termJ : ℕ → ℝ → ℝ := fun j T₀ =>
    (1 / (2 : ℝ) ^ j) * ((moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) +
      moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀)) / T₀)
  have hint_sum_j : ∀ s : Finset ℕ, (∀ j ∈ s, IntegrableOn (termJ j) (Set.Icc (Real.sqrt X) X) volume) →
      IntegrableOn (fun T₀ => ∑ j ∈ s, termJ j T₀) (Set.Icc (Real.sqrt X) X) volume := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]; exact integrable_zero _ _ _
    | insert a s ha ih =>
      intro hs
      have hia := hs a (Finset.mem_insert_self a s)
      have his := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
      have heq : (fun T₀ => ∑ j ∈ insert a s, termJ j T₀) = termJ a + fun T₀ => ∑ j ∈ s, termJ j T₀ := by
        ext T₀; simp only [Finset.sum_insert ha, Pi.add_apply]
      rw [heq]; exact hia.add his
  have hswap_j : ∀ s : Finset ℕ, (∀ j ∈ s, IntegrableOn (termJ j) (Set.Icc (Real.sqrt X) X) volume) →
      ∫ T₀ in Set.Icc (Real.sqrt X) X, ∑ j ∈ s, termJ j T₀ =
        ∑ j ∈ s, ∫ T₀ in Set.Icc (Real.sqrt X) X, termJ j T₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha, ← ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))]
      have hia := hs a (Finset.mem_insert_self a s)
      have his := hint_sum_j s (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      rw [← MeasureTheory.integral_add hia his]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun T₀ => ?_)
      dsimp only; rw [Finset.sum_insert ha]
  have hi_sum : IntegrableOn (fun T₀ => ∑ j ∈ Finset.Icc 1 k, termJ j T₀) (Set.Icc (Real.sqrt X) X) volume :=
    hint_sum_j (Finset.Icc 1 k) hi_j
  have hi_tail : IntegrableOn (fun T₀ => (1 / (2 : ℝ) ^ k + 1 / (c_M * Real.sqrt X)) * ((1 : ℝ) / T₀))
      (Set.Icc (Real.sqrt X) X) volume :=
    (integrableOn_div_of_bounded measurable_const hsq_pos (M := 1) (fun _ _ => by norm_num)).const_mul _
  have hmono := setIntegral_mono_on hi_lhs (hi_sum.add hi_tail) measurableSet_Icc fun T₀ hT => by
    have hT_pos : 0 < T₀ := lt_of_lt_of_le hsq_pos hT.1
    have hpt := moebiusIntervalNorm_le_telescoping h (mul_pos hcN hT_pos) (mul_le_mul_of_nonneg_right hcNM hT_pos.le) k
    have hinv_T : 1 / (c_M * T₀) ≤ 1 / (c_M * Real.sqrt X) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hT.1 hcM_pos.le)
    have hpt2 : moebiusIntervalNorm h (c_N * T₀) (c_M * T₀) ≤
        (∑ j ∈ Finset.Icc 1 k, (1 / (2 : ℝ) ^ j) *
          (moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) + moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀))) +
        (1 / (2 : ℝ) ^ k + 1 / (c_M * Real.sqrt X)) := by
      have hrew_j : ∀ j ∈ Finset.Icc 1 k,
          (c_M * T₀) / (2 : ℝ) ^ j = (c_M / (2 : ℝ) ^ j) * T₀ ∧
          (c_N * T₀) / (2 : ℝ) ^ j = (c_N / (2 : ℝ) ^ j) * T₀ := fun j _ => ⟨by ring, by ring⟩
      have hsum_eq : (∑ j ∈ Finset.Icc 1 k, (1 / (2 : ℝ) ^ j) *
          (moebiusCorrNorm h ((c_M * T₀) / (2 : ℝ) ^ j) + moebiusCorrNorm h ((c_N * T₀) / (2 : ℝ) ^ j))) =
        ∑ j ∈ Finset.Icc 1 k, (1 / (2 : ℝ) ^ j) *
          (moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) + moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀)) :=
        Finset.sum_congr rfl fun j hj => by rw [(hrew_j j hj).1, (hrew_j j hj).2]
      linarith
    have hdiv := div_le_div_of_nonneg_right hpt2 hT_pos.le
    refine hdiv.trans_eq ?_
    dsimp only [Pi.add_apply, termJ]
    rw [add_div, Finset.sum_div]; congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · ring
  dsimp only [Pi.add_apply] at hmono
  have hadd_m : ∫ T₀ in Set.Icc (Real.sqrt X) X,
        ((∑ j ∈ Finset.Icc 1 k, termJ j T₀) + (1 / (2 : ℝ) ^ k + 1 / (c_M * Real.sqrt X)) * ((1 : ℝ) / T₀)) =
      (∫ T₀ in Set.Icc (Real.sqrt X) X, ∑ j ∈ Finset.Icc 1 k, termJ j T₀) +
      ∫ T₀ in Set.Icc (Real.sqrt X) X, (1 / (2 : ℝ) ^ k + 1 / (c_M * Real.sqrt X)) * ((1 : ℝ) / T₀) :=
    MeasureTheory.integral_add hi_sum hi_tail
  rw [hadd_m, hswap_j (Finset.Icc 1 k) hi_j, MeasureTheory.integral_const_mul] at hmono
  have hint_inv : ∫ T₀ in Set.Icc (Real.sqrt X) X, (1 : ℝ) / T₀ = (1 / 2 : ℝ) * Real.log X := by
    rw [setIntegral_Icc_inv hsq_pos hsq_le_X]
    have hdiv : X / Real.sqrt X = Real.sqrt X := by rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hX_pos.le]
    rw [hdiv, Real.log_sqrt hX_pos.le]; ring
  rw [hint_inv] at hmono
  -- Bound each `j`-term using `haar_integral_shift_le`
  set I_base := ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u
  have hI_base_nn : 0 ≤ I_base := setIntegral_nonneg measurableSet_Icc fun u hu =>
    div_nonneg (moebiusCorrNorm_nonneg h u) (lt_of_lt_of_le hsq_pos hu.1).le
  have hterm_int : ∀ j ∈ Finset.Icc 1 k,
      ∫ T₀ in Set.Icc (Real.sqrt X) X,
        (1 / (2 : ℝ) ^ j) * ((moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) +
          moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀)) / T₀) ≤
      (1 / (2 : ℝ) ^ j) * (2 * I_base + 2 * (|Real.log c_M| + |Real.log c_N|) + 4 * (j : ℝ)) := fun j hj => by
    have hj_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hj).2
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hrew : (fun T₀ : ℝ => (1 / (2 : ℝ) ^ j) * ((moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) +
        moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀)) / T₀)) =
        fun T₀ => (1 / (2 : ℝ) ^ j) * (moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) / T₀ +
          moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀) / T₀) := by ext T₀; ring
    have h1_cNj : 1 ≤ (c_N / (2 : ℝ) ^ j) * Real.sqrt X := by rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
    have h1_cMj : 1 ≤ (c_M / (2 : ℝ) ^ j) * Real.sqrt X := by rw [div_mul_eq_mul_div, one_le_div (by positivity)]; nlinarith
    have hi1 : IntegrableOn (fun T₀ => moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) / T₀) (Set.Icc (Real.sqrt X) X) volume :=
      integrableOn_div_of_bounded ((measurable_moebiusCorrNorm h).comp (measurable_const.mul measurable_id)) hsq_pos
        (M := 2) fun T₀ hT => by
          dsimp only [Function.comp_apply, Pi.mul_apply, id]
          rw [abs_of_nonneg (moebiusCorrNorm_nonneg _ _)]
          exact moebiusCorrNorm_le_two h (h1_cMj.trans (mul_le_mul_of_nonneg_left hT.1 (by positivity)))
    have hi2 : IntegrableOn (fun T₀ => moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀) / T₀) (Set.Icc (Real.sqrt X) X) volume :=
      integrableOn_div_of_bounded ((measurable_moebiusCorrNorm h).comp (measurable_const.mul measurable_id)) hsq_pos
        (M := 2) fun T₀ hT => by
          dsimp only [Function.comp_apply, Pi.mul_apply, id]
          rw [abs_of_nonneg (moebiusCorrNorm_nonneg _ _)]
          exact moebiusCorrNorm_le_two h (h1_cNj.trans (mul_le_mul_of_nonneg_left hT.1 (by positivity)))
    rw [hrew, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hi1 hi2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinv_M : 1 / (c_M / (2 : ℝ) ^ j) ≤ Real.sqrt X := by
      rw [one_div_div, div_le_iff₀ hcM_pos]; nlinarith
    have hinv_N : 1 / (c_N / (2 : ℝ) ^ j) ≤ Real.sqrt X := by
      rw [one_div_div, div_le_iff₀ hcN]; linarith
    have hshM := haar_integral_shift_le (h := h) hX (div_pos hcM_pos (by positivity)) h1_cMj
      ((div_le_self hcM_pos.le h2j_ge1).trans hcM_hi) hinv_M
    have hshN := haar_integral_shift_le (h := h) hX (div_pos hcN (by positivity)) h1_cNj
      ((div_le_self hcN.le h2j_ge1).trans (hcNM.trans hcM_hi)) hinv_N
    have hlogM : |Real.log (c_M / (2 : ℝ) ^ j)| ≤ |Real.log c_M| + (j : ℝ) := by
      rw [Real.log_div hcM_pos.ne' (by positivity), Real.log_pow]
      have hl2 : |Real.log 2| ≤ 1 := by rw [abs_of_pos (Real.log_pos (by norm_num))]; linarith [Real.log_two_lt_d9]
      calc |Real.log c_M - (j : ℝ) * Real.log 2| ≤ |Real.log c_M| + |(j : ℝ) * Real.log 2| := abs_sub _ _
        _ = |Real.log c_M| + (j : ℝ) * |Real.log 2| := by rw [abs_mul, abs_of_nonneg (a := (j : ℝ)) (Nat.cast_nonneg j)]
        _ ≤ |Real.log c_M| + (j : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hlogN : |Real.log (c_N / (2 : ℝ) ^ j)| ≤ |Real.log c_N| + (j : ℝ) := by
      rw [Real.log_div hcN.ne' (by positivity), Real.log_pow]
      have hl2 : |Real.log 2| ≤ 1 := by rw [abs_of_pos (Real.log_pos (by norm_num))]; linarith [Real.log_two_lt_d9]
      calc |Real.log c_N - (j : ℝ) * Real.log 2| ≤ |Real.log c_N| + |(j : ℝ) * Real.log 2| := abs_sub _ _
        _ = |Real.log c_N| + (j : ℝ) * |Real.log 2| := by rw [abs_mul, abs_of_nonneg (a := (j : ℝ)) (Nat.cast_nonneg j)]
        _ ≤ |Real.log c_N| + (j : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    linarith
  obtain ⟨hsum1, hsumj⟩ := sum_inv_two_pow_le k
  have hsum_bd : ∑ j ∈ Finset.Icc 1 k, ∫ T₀ in Set.Icc (Real.sqrt X) X,
        (1 / (2 : ℝ) ^ j) * ((moebiusCorrNorm h ((c_M / (2 : ℝ) ^ j) * T₀) +
          moebiusCorrNorm h ((c_N / (2 : ℝ) ^ j) * T₀)) / T₀) ≤
      2 * I_base + 4 * (|Real.log c_M| + |Real.log c_N| + 4) := by
    calc _ ≤ ∑ j ∈ Finset.Icc 1 k, (1 / (2 : ℝ) ^ j) *
            (2 * I_base + 2 * (|Real.log c_M| + |Real.log c_N|) + 4 * (j : ℝ)) := Finset.sum_le_sum hterm_int
      _ = (∑ j ∈ Finset.Icc 1 k, (1 / (2 : ℝ) ^ j)) * (2 * I_base + 2 * (|Real.log c_M| + |Real.log c_N|)) +
          4 * ∑ j ∈ Finset.Icc 1 k, ((j : ℝ) / (2 : ℝ) ^ j) := by
          have hrew : ∀ j ∈ Finset.Icc 1 k,
              (1 / (2 : ℝ) ^ j) * (2 * I_base + 2 * (|Real.log c_M| + |Real.log c_N|) + 4 * (j : ℝ)) =
              (1 / (2 : ℝ) ^ j) * (2 * I_base + 2 * (|Real.log c_M| + |Real.log c_N|)) + 4 * ((j : ℝ) / (2 : ℝ) ^ j) :=
            fun j _ => by ring
          rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 1 * (2 * I_base + 2 * (|Real.log c_M| + |Real.log c_N|)) + 4 * 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hsum1 (by positivity)) (mul_le_mul_of_nonneg_left hsumj (by norm_num))
      _ ≤ 2 * I_base + 4 * (|Real.log c_M| + |Real.log c_N| + 4) := by
          linarith [abs_nonneg (Real.log c_M), abs_nonneg (Real.log c_N)]
  have hcomb : ∫ T₀ in Set.Icc (Real.sqrt X) X,
        moebiusIntervalNorm h (c_N * T₀) (c_M * T₀) / T₀ ≤
      (2 * I_base + 4 * (|Real.log c_M| + |Real.log c_N| + 4)) +
        (1 / (2 : ℝ) ^ k + 1 / (c_M * Real.sqrt X)) * ((1 / 2 : ℝ) * Real.log X) := by
    dsimp only [termJ] at hmono
    linarith [hmono, hsum_bd]
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 1 / Real.log X by positivity)
  have hsimp : (1 / Real.log X) * ((2 * I_base + 4 * (|Real.log c_M| + |Real.log c_N| + 4)) +
        (1 / (2 : ℝ) ^ k + 1 / (c_M * Real.sqrt X)) * ((1 / 2 : ℝ) * Real.log X)) =
      2 * ((1 / Real.log X) * I_base) + (4 * (|Real.log c_M| + |Real.log c_N| + 4)) / Real.log X +
        (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ k + 1 / (c_M * Real.sqrt X)) := by
    field_simp [hL_pos.ne']
  rw [hsimp] at hmul
  linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k + 1 / (c_M * Real.sqrt X) by positivity]


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `dyadic_telescoping_sum` at `k = 1`, `N = 2`, `M = 4`, `f = 1`. -/
example :
    intervalSum (fun _ => (1 : ℝ)) 2 4 =
      (∑ j ∈ Finset.Icc 1 1,
        (intervalSum (fun _ => (1 : ℝ)) (4 / (2 : ℝ) ^ j) (2 * (4 / (2 : ℝ) ^ j)) -
         intervalSum (fun _ => (1 : ℝ)) (2 / (2 : ℝ) ^ j) (2 * (2 / (2 : ℝ) ^ j)))) +
      intervalSum (fun _ => (1 : ℝ)) (2 / (2 : ℝ) ^ 1) (4 / (2 : ℝ) ^ 1) :=
  dyadic_telescoping_sum (fun _ => (1 : ℝ)) (by norm_num) (by norm_num) 1

end BallotBessel.ChowlaShell
