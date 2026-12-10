/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TT25DecouplingBridge
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haar-Measure & Measurability Helpers for `TT25` Theorem 3.1(ii) (`TT25HaarMeasure`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) measure-theoretic
building blocks for `TT25Thm31Mu` and `DyadicTelescoping`:
- `moebiusCorrNorm`: `|(1/N) ∑_{N < n ≤ 2 N} μ(n) μ(n + h)|`, its measurability, and bound `≤ 2`.
- `measurable_floor_nat`, `measurable_moebiusCorrNorm`, `integrableOn_div_of_bounded`.
- `setIntegral_Icc_inv`: exact `∫ x in Icc a b, 1 / x = Real.log (b / a)`.
- `haar_integral_comp_div`: exact Haar scaling `∫ x in Icc a b, f (x / d) / x = ∫ u in Icc (a/d) (b/d), f u / u`.
- `measurable_slice_abs`, `integrableOn_slice_abs`: measurability/integrability of prime-product slice sums.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real MeasureTheory

noncomputable section

/-- Normalized dyadic two-point Möbius correlation on `(N, 2 N]` with shift `h`. -/
def moebiusCorrNorm (h : ℕ) (N : ℝ) : ℝ :=
  |(1 / N) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
    (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)|

lemma moebiusCorrNorm_nonneg (h : ℕ) (N : ℝ) : 0 ≤ moebiusCorrNorm h N := abs_nonneg _

lemma moebiusCorrNorm_le_two (h : ℕ) {N : ℝ} (hN : 1 ≤ N) : moebiusCorrNorm h N ≤ 2 := by
  unfold moebiusCorrNorm
  have hN_pos : 0 < N := by linarith
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
  have hcard : (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℕ) : ℝ) ≤ 2 * N := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith [Nat.floor_le (show 0 ≤ 2 * N by linarith), Nat.lt_floor_add_one N]
  have hsum : |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤ 2 * N := by
    calc _ ≤ ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            |(ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
          rw [abs_mul]; nlinarith [abs_moebius_real_le_one n, abs_moebius_real_le_one (n + h),
            abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (ArithmeticFunction.moebius (n + h) : ℝ)]
      _ = (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℕ) : ℝ) := by simp
      _ ≤ 2 * N := hcard
  calc (1 / N) * |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, _|
      ≤ (1 / N) * (2 * N) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 := by field_simp [hN_pos.ne']

lemma measurable_floor_nat : Measurable (fun x : ℝ => ⌊x⌋₊) := by
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
    have heq : (fun x : ℝ => ⌊x⌋₊) ⁻¹' {0} = Set.Iio 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio, Nat.floor_eq_zero]
    rw [heq]; exact measurableSet_Iio
  | succ k =>
    have heq : (fun x : ℝ => ⌊x⌋₊) ⁻¹' {k + 1} = Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · intro hx
        have hpos : 0 ≤ x := by
          by_contra hlt; push Not at hlt
          have := Nat.floor_eq_zero.mpr (by linarith : x < 1); omega
        exact ⟨by rw [← hx]; exact Nat.floor_le hpos, by
          have hlt := Nat.lt_floor_add_one x; rw [hx] at hlt; push_cast at hlt ⊢; linarith⟩
      · rintro ⟨h1, h2⟩
        have hpos : 0 ≤ x := le_trans (Nat.cast_nonneg _) h1
        have hge : k + 1 ≤ ⌊x⌋₊ := Nat.le_floor h1
        have hlt : ⌊x⌋₊ < k + 2 := (Nat.floor_lt hpos).mpr h2
        omega
    rw [heq]; exact measurableSet_Ico

lemma measurable_moebiusCorrNorm (h : ℕ) : Measurable (moebiusCorrNorm h) := by
  let F : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k,
    (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)
  have hrew : ∀ N : ℝ,
      (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) =
      if 0 ≤ N then F ⌊2 * N⌋₊ - F ⌊N⌋₊ else 0 := fun N => by
    by_cases hN : 0 ≤ N
    · simp only [hN, ↓reduceIte]
      have hle : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono (by linarith)
      have hunion : Finset.Icc 1 ⌊2 * N⌋₊ = Finset.Icc 1 ⌊N⌋₊ ∪ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 ⌊N⌋₊) (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) :=
        Finset.disjoint_left.mpr fun n h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      dsimp only [F]; rw [hunion, Finset.sum_union hdisj]; ring
    · simp only [hN, ↓reduceIte]
      have h1 : ⌊N⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have h2 : ⌊2 * N⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      simp [h1, h2]
  have hF_meas : Measurable F := Measurable.of_discrete
  have hsum_meas : Measurable (fun N : ℝ => ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) := by
    simp_rw [hrew]
    refine Measurable.ite (measurableSet_Ici : MeasurableSet {N : ℝ | 0 ≤ N}) ?_ measurable_const
    exact (hF_meas.comp (measurable_floor_nat.comp (measurable_const.mul measurable_id))).sub
      (hF_meas.comp measurable_floor_nat)
  unfold moebiusCorrNorm
  exact ((measurable_const.div measurable_id).mul hsum_meas).abs

lemma integrableOn_div_of_bounded {f : ℝ → ℝ} (hf_meas : Measurable f)
    {M a b : ℝ} (ha : 0 < a) (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    IntegrableOn (fun x => f x / x) (Set.Icc a b) volume := by
  by_cases hab : a ≤ b
  · have hM' : 0 ≤ M := (abs_nonneg (f a)).trans (hM a ⟨le_rfl, hab⟩)
    refine Integrable.mono' (g := fun _ => M / a)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      ((hf_meas.div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le ha hx.1)]
    exact div_le_div₀ hM' (hM x hx) ha hx.1
  · rw [Set.Icc_eq_empty hab]; exact integrableOn_empty

/-- Exact integral `∫ x in Icc a b, 1 / x = Real.log (b / a)` for `0 < a ≤ b`. -/
lemma setIntegral_Icc_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Set.Icc a b, (1 : ℝ) / x = Real.log (b / a) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  simp_rw [one_div]
  rw [integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]

/-- Exact Haar scaling: `∫ x in Icc a b, f (x / d) / x = ∫ u in Icc (a / d) (b / d), f u / u` for `0 < d`. -/
lemma haar_integral_comp_div {f : ℝ → ℝ} {a b d : ℝ} (_ha : 0 < a) (hab : a ≤ b) (hd : 0 < d) :
    ∫ x in Set.Icc a b, f (x / d) / x = ∫ u in Set.Icc (a / d) (b / d), f u / u := by
  have hab_d : a / d ≤ b / d := div_le_div_of_nonneg_right hab hd.le
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab_d]
  have hrew : (fun x : ℝ => f (x / d) / x) = fun x => d⁻¹ * (f (x / d) / (x / d)) := by
    ext x; field_simp [hd.ne']
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_div (f := fun u => f u / u) (a := a) (b := b) hd.ne'
  rw [smul_eq_mul] at hsub
  calc d⁻¹ * ∫ x in a..b, f (x / d) / (x / d)
      = d⁻¹ * (d * ∫ u in a / d..b / d, f u / u) := by rw [hsub]
    _ = ∫ u in a / d..b / d, f u / u := by field_simp [hd.ne']

/-- Measurability of the `f`-th prime-product slice sum as a function of `N`. -/
lemma measurable_slice_abs (h d : ℕ) :
    Measurable (fun N : ℝ =>
      (1 / N) * |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ) *
          (if d ∣ n then (1 : ℝ) else 0)|) := by
  let F : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k,
    (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ) *
      (if d ∣ n then (1 : ℝ) else 0)
  have hrew : ∀ N : ℝ,
      (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ) *
          (if d ∣ n then (1 : ℝ) else 0)) =
      if 0 ≤ N then F ⌊2 * N⌋₊ - F ⌊N⌋₊ else 0 := fun N => by
    by_cases hN : 0 ≤ N
    · simp only [hN, ↓reduceIte]
      have hle : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono (by linarith)
      have hunion : Finset.Icc 1 ⌊2 * N⌋₊ = Finset.Icc 1 ⌊N⌋₊ ∪ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 ⌊N⌋₊) (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) :=
        Finset.disjoint_left.mpr fun n h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      dsimp only [F]; rw [hunion, Finset.sum_union hdisj]; ring
    · simp only [hN, ↓reduceIte]
      simp [Nat.floor_eq_zero.mpr (by linarith : N < 1), Nat.floor_eq_zero.mpr (by linarith : 2 * N < 1)]
  have hsum_meas : Measurable (fun N : ℝ => ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ) *
        (if d ∣ n then (1 : ℝ) else 0)) := by
    simp_rw [hrew]
    exact Measurable.ite (measurableSet_Ici : MeasurableSet {N : ℝ | 0 ≤ N})
      (((Measurable.of_discrete (f := F)).comp (measurable_floor_nat.comp (measurable_const.mul measurable_id))).sub
        ((Measurable.of_discrete (f := F)).comp measurable_floor_nat))
      measurable_const
  exact (measurable_const.div measurable_id).mul hsum_meas.abs

lemma integrableOn_slice_abs (h d : ℕ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun N => ((1 / N) * |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ) *
        (if d ∣ n then (1 : ℝ) else 0)|) / N) (Set.Icc a b) volume :=
  integrableOn_div_of_bounded (measurable_slice_abs h d) ha (M := 2) fun N hN => by
    have hN_pos : 0 < N := lt_of_lt_of_le ha hN.1
    rw [abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    have hcard : (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℕ) : ℝ) ≤ 2 * N := by
      rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
      linarith [Nat.floor_le (show 0 ≤ 2 * N by linarith), Nat.lt_floor_add_one N]
    have hsum : |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ) *
          (if d ∣ n then (1 : ℝ) else 0)| ≤ 2 * N := by
      calc _ ≤ ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
            rw [abs_mul, abs_mul]
            have h1 := abs_moebius_real_le_one n
            have h2 := abs_moebius_real_le_one (n + h * d)
            have h3 : |(if d ∣ n then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
            have h12 : |(ArithmeticFunction.moebius n : ℝ)| * |(ArithmeticFunction.moebius (n + h * d) : ℝ)| ≤ 1 := by
              nlinarith [abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (ArithmeticFunction.moebius (n + h * d) : ℝ)]
            nlinarith [abs_nonneg (if d ∣ n then (1 : ℝ) else 0)]
        _ = (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℕ) : ℝ) := by simp
        _ ≤ 2 * N := hcard
    calc (1 / N) * |_| ≤ (1 / N) * (2 * N) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 := by field_simp [hN_pos.ne']

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `setIntegral_Icc_inv` on `[1, 2]`. -/
example : ∫ x in Set.Icc (1 : ℝ) 2, (1 : ℝ) / x = Real.log 2 := by
  simpa using setIntegral_Icc_inv (a := 1) (b := 2) (by norm_num) (by norm_num)

end BallotBessel.ChowlaShell
