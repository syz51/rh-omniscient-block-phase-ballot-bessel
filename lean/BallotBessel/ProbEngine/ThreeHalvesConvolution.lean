/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecificLimits.Normed
import BallotBessel.ProbEngine.WilliamsBessel

set_option autoImplicit false

/-!
# Weighted Excursion Step Bound and Discrete `n^{-3/2}` Convolutions (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) analytic helpers powering the discrete-step pre-maximum conditional
second-moment bound (`WilliamsBesselDiscrete`) and Girsanov last-exit convergence (`GirsanovLastExit`):

1. `excursion_weighted_step_bound`: for any `n : ℕ` and `x ≥ 0`,
   `E_x[1_{∀ j ∈ [1, n], x + S_j > 0} exp(-(x + S_n)) (x + S_n + 2)] ≤ 35000 (x + 2) / (n + 1)^{3/2}`;
2. `sum_inv_three_halves_le`: exact telescoping bound `∑_{j < M} (j + 1)^{-3/2} ≤ 3`;
3. `convolution_three_halves_le` and `triple_convolution_three_halves_le`: exact binary (`≤ 18`)
   and triple (`≤ 324`) discrete `n^{-3/2}` self-convolution bounds.
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-- Elementary bound `(m + 3)² ≤ 16 * (3 / 2)^m` for every `m : ℕ`. -/
lemma nat_add_three_sq_le_pow (m : ℕ) : ((m : ℝ) + 3) ^ 2 ≤ 16 * (3 / 2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m =>
      cases m with
      | zero => norm_num
      | succ m =>
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hsq : (((m + 1 + 1 + 1 : ℕ) : ℝ) + 3) ^ 2 ≤
            (3 / 2 : ℝ) * (((m + 1 + 1 : ℕ) : ℝ) + 3) ^ 2 := by
          push_cast; nlinarith
        calc (((m + 1 + 1 + 1 : ℕ) : ℝ) + 3) ^ 2
            ≤ (3 / 2 : ℝ) * (((m + 1 + 1 : ℕ) : ℝ) + 3) ^ 2 := hsq
          _ ≤ (3 / 2 : ℝ) * (16 * (3 / 2 : ℝ) ^ (m + 1 + 1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 16 * (3 / 2 : ℝ) ^ (m + 1 + 1 + 1) := by rw [pow_succ]; ring

/-- Convergent bin-weight sum `∑' m : ℕ, ofReal (exp (-m) * (m + 3)²) ≤ ofReal 64`. -/
lemma tsum_exp_neg_sq_add_three_le :
    ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(m : ℝ)) * ((m : ℝ) + 3) ^ 2) ≤ ENNReal.ofReal 64 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hterm : ∀ m : ℕ, Real.exp (-(m : ℝ)) * ((m : ℝ) + 3) ^ 2 ≤ 16 * (3 / 4 : ℝ) ^ m := by
    intro m
    have hexp_inv : Real.exp (-(m : ℝ)) = (Real.exp 1)⁻¹ ^ m := by
      rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    have hinv_le : (Real.exp 1)⁻¹ ^ m ≤ (1 / 2 : ℝ) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      rw [one_div]; exact inv_anti₀ (by norm_num) he2
    rw [hexp_inv]
    calc (Real.exp 1)⁻¹ ^ m * ((m : ℝ) + 3) ^ 2
        ≤ (1 / 2 : ℝ) ^ m * (16 * (3 / 2 : ℝ) ^ m) :=
          mul_le_mul hinv_le (nat_add_three_sq_le_pow m) (by positivity) (by positivity)
      _ = 16 * ((1 / 2 : ℝ) * (3 / 2 : ℝ)) ^ m := by rw [mul_pow]; ring
      _ = 16 * (3 / 4 : ℝ) ^ m := by norm_num
  have hgeom : ∑' m : ℕ, ENNReal.ofReal (16 * (3 / 4 : ℝ) ^ m) = ENNReal.ofReal 64 := by
    have hsumm : Summable (fun m : ℕ => (16 : ℝ) * (3 / 4 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 16
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsumm,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [← hgeom]
  exact tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal (hterm m)

/-- **Weighted Local Excursion Step Bound (`excursion_weighted_step_bound`):**
For ALL `n : ℕ` and `x ≥ 0`,
`E_x[1_{∀ j ∈ [1, n], x + S_j > 0} exp(-(x + S_n)) (x + S_n + 2)] ≤ 35000 (x + 2) / (n + 1)^{3/2}`. -/
theorem excursion_weighted_step_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ z, ({z : Fin n → ℝ | ∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j}).indicator
        (fun z => ENNReal.ofReal (Real.exp (-(x + walkSum z n)) * (x + walkSum z n + 2))) z
      ∂(stdWalkMeasure n) ≤
      ENNReal.ofReal (35000 * (x + 2) / (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hpt : ∀ z : Fin 0 → ℝ,
        ({z : Fin 0 → ℝ | ∀ j ∈ Finset.Icc 1 0, 0 < x + walkSum z j}).indicator
          (fun z => ENNReal.ofReal (Real.exp (-(x + walkSum z 0)) * (x + walkSum z 0 + 2))) z ≤
          ENNReal.ofReal (35000 * (x + 2) / (((0 + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
      intro z
      have hmem : z ∈ {z : Fin 0 → ℝ | ∀ j ∈ Finset.Icc 1 0, 0 < x + walkSum z j} := by simp
      rw [Set.indicator_of_mem hmem, walkSum_zero, add_zero]
      apply ENNReal.ofReal_le_ofReal
      simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, div_one]
      have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    calc ∫⁻ z, _ ∂(stdWalkMeasure 0)
        ≤ ∫⁻ _z, ENNReal.ofReal (35000 * (x + 2) / (((0 + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) ∂(stdWalkMeasure 0) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (35000 * (x + 2) / (((0 + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  set Pos : Set (Fin n → ℝ) := {z | ∀ j ∈ Finset.Icc 1 n, 0 < x + walkSum z j}
  set Bin : ℕ → Set (Fin n → ℝ) := fun m => Pos ∩ {z | x + walkSum z n ∈ Ico (m : ℝ) ((m : ℝ) + 1)}
  have hBin_meas : ∀ m : ℕ, MeasurableSet (Bin m) := fun m =>
    (measurableSet_all_pos n x).inter (measurableSet_Ico.preimage (measurable_const.add (measurable_walkSum n)))
  have hpt : ∀ z : Fin n → ℝ,
      Pos.indicator (fun z => ENNReal.ofReal (Real.exp (-(x + walkSum z n)) * (x + walkSum z n + 2))) z ≤
        ∑' m : ℕ, (Bin m).indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(m : ℝ)) * ((m : ℝ) + 3))) z := by
    intro z
    by_cases hz : z ∈ Pos
    · rw [Set.indicator_of_mem hz]
      have hpos_n : 0 < x + walkSum z n := hz n (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
      set m : ℕ := ⌊x + walkSum z n⌋₊
      have hm_le : (m : ℝ) ≤ x + walkSum z n := Nat.floor_le hpos_n.le
      have hm_lt : x + walkSum z n < (m : ℝ) + 1 := Nat.lt_floor_add_one (x + walkSum z n)
      have hz_bin : z ∈ Bin m := ⟨hz, hm_le, hm_lt⟩
      refine le_trans ?_ (le_tsum (f := fun j : ℕ => (Bin j).indicator
        (fun _ => ENNReal.ofReal (Real.exp (-(j : ℝ)) * ((j : ℝ) + 3))) z) m)
      rw [Set.indicator_of_mem hz_bin]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (by linarith) (by linarith) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  calc ∫⁻ z, Pos.indicator (fun z => ENNReal.ofReal (Real.exp (-(x + walkSum z n)) * (x + walkSum z n + 2))) z
          ∂(stdWalkMeasure n)
      ≤ ∫⁻ z, (∑' m : ℕ, (Bin m).indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(m : ℝ)) * ((m : ℝ) + 3))) z) ∂(stdWalkMeasure n) :=
          lintegral_mono hpt
    _ = ∑' m : ℕ, ∫⁻ z, (Bin m).indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(m : ℝ)) * ((m : ℝ) + 3))) z ∂(stdWalkMeasure n) :=
          lintegral_tsum fun m => (measurable_const.indicator (hBin_meas m)).aemeasurable
    _ = ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(m : ℝ)) * ((m : ℝ) + 3)) * stdWalkMeasure n (Bin m) := by
          congr 1; ext m; exact lintegral_indicator_const (hBin_meas m) _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(m : ℝ)) * ((m : ℝ) + 3)) *
          ENNReal.ofReal (180 * (x + 2) * ((m : ℝ) + 3) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
          refine tsum_le_tsum fun m => by
            gcongr; exact discrete_ballot_local_bound hn1 hx (Nat.cast_nonneg m)
    _ = ∑' m : ℕ, ENNReal.ofReal (180 * (x + 2) / ((n : ℝ) ^ (3 / 2 : ℝ))) *
          ENNReal.ofReal (Real.exp (-(m : ℝ)) * ((m : ℝ) + 3) ^ 2) := by
          congr 1; ext m
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
    _ = ENNReal.ofReal (180 * (x + 2) / ((n : ℝ) ^ (3 / 2 : ℝ))) *
          ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(m : ℝ)) * ((m : ℝ) + 3) ^ 2) :=
          ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (180 * (x + 2) / ((n : ℝ) ^ (3 / 2 : ℝ))) * ENNReal.ofReal 64 := by
          gcongr; exact tsum_exp_neg_sq_add_three_le
    _ ≤ ENNReal.ofReal (35000 * (x + 2) / (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
          have hratio : ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * (n : ℝ) ^ (3 / 2 : ℝ) := by
            have hle2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
              have hnat : n + 1 ≤ 2 * n := by omega
              exact_mod_cast hnat
            have h1 : ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (n : ℝ)) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow hn1_pos.le hle2 (by norm_num)
            have h2 : (2 * (n : ℝ)) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) hn_pos.le
            have h2lt3 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
              have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (3 / 2 : ℝ)]
            rw [h2] at h1
            nlinarith [Real.rpow_pos_of_pos hn_pos (3 / 2 : ℝ)]
          rw [mul_comm, mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)
            (Real.rpow_pos_of_pos hn1_pos _)]
          nlinarith [Real.rpow_pos_of_pos hn_pos (3 / 2 : ℝ)]

/-- Elementary telescoping bound `∑_{j=0}^{M-1} (j + 1)^{-3/2} ≤ 3` for all `M : ℕ`. -/
lemma sum_inv_three_halves_le (M : ℕ) :
    ∑ j ∈ Finset.range M, (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 3 := by
  cases M with
  | zero => norm_num
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, inv_one]
    have hstep : ∀ k : ℕ, (((k + 1 + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
        2 * ((Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k + 2 : ℕ) : ℝ))⁻¹) := by
      intro k
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrt1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1
      have hrt2 : 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk2
      have hrt_le : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k + 1 ≤ k + 2))
      have hdiff_sq : (Real.sqrt ((k + 2 : ℕ) : ℝ) - Real.sqrt ((k + 1 : ℕ) : ℝ)) *
          (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ)) = 1 := by
        have h1 : (Real.sqrt ((k + 2 : ℕ) : ℝ)) ^ 2 = (k : ℝ) + 2 := by
          rw [Real.sq_sqrt hk2.le]; push_cast; ring
        have h2 : (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 = (k : ℝ) + 1 := by
          rw [Real.sq_sqrt hk1.le]; push_cast; ring
        nlinarith
      have hpow32 : ((k + 1 + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
          ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
        have heq : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by norm_cast
        rw [heq, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk2.le (by norm_num)]; norm_num
      rw [hpow32]
      have hden_le : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) *
          (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
          2 * (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
        have hsq2 : Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) :=
          Real.mul_self_sqrt hk2.le
        nlinarith
      have hrhs_eq : 2 * ((Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k + 2 : ℕ) : ℝ))⁻¹) =
          2 / (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) *
            (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
        have hsum_pos : 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith
        field_simp [hrt1.ne', hrt2.ne', hsum_pos.ne']
        nlinarith [hdiff_sq]
      rw [hrhs_eq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have htele : ∑ k ∈ Finset.range M,
        2 * ((Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k + 2 : ℕ) : ℝ))⁻¹) =
        2 * (1 - (Real.sqrt ((M + 1 : ℕ) : ℝ))⁻¹) := by
      rw [← Finset.mul_sum]
      congr 1
      have h := Finset.sum_range_sub' (fun k : ℕ => (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹) M
      convert h using 1
      simp only [Nat.zero_add, Nat.cast_one, Real.sqrt_one, inv_one]
    have hsum_le := Finset.sum_le_sum (s := Finset.range M) fun k _ => hstep k
    rw [htele] at hsum_le
    have hnn : 0 ≤ (Real.sqrt ((M + 1 : ℕ) : ℝ))⁻¹ := by positivity
    linarith

/-- Binary discrete `n^{-3/2}` self-convolution bound:
`∑_{j=0}^m (j + 1)^{-3/2} (m - j + 1)^{-3/2} ≤ 18 (m + 1)^{-3/2}`. -/
lemma convolution_three_halves_le (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
        (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((m - j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
      18 * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hpart : ∀ j ∈ Finset.range (m + 1),
      (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((m - j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
        3 * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          ((((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ + (((m - j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    intro j hj
    have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hhalf : ∀ a : ℕ, m + 1 ≤ 2 * (a + 1) →
        (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 3 * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      intro a ha
      have ha_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos a)
      have hle : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((a + 1 : ℕ) : ℝ) := by exact_mod_cast ha
      have h1 : ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * ((a + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hm1_pos.le hle (by norm_num)
      have h2 : (2 * ((a + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) =
          (2 : ℝ) ^ (3 / 2 : ℝ) * ((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
        Real.mul_rpow (by norm_num) ha_pos.le
      have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (3 / 2 : ℝ)]
      have h3 : ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * ((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
        rw [h2] at h1; nlinarith [Real.rpow_pos_of_pos ha_pos (3 / 2 : ℝ)]
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hm1_pos _)]
      linarith
    by_cases hj_lo : m + 1 ≤ 2 * (m - j + 1)
    · have h1 := hhalf (m - j) hj_lo
      have hnn : 0 ≤ (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
      have hnn2 : 0 ≤ (((m - j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
      have hnn3 : 0 ≤ 3 * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
      nlinarith
    · have hj_hi : m + 1 ≤ 2 * (j + 1) := by omega
      have h1 := hhalf j hj_hi
      have hnn : 0 ≤ (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
      have hnn2 : 0 ≤ (((m - j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
      have hnn3 : 0 ≤ 3 * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
      nlinarith
  have hsum_rev : ∑ j ∈ Finset.range (m + 1), (((m - j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ =
      ∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    refine Finset.sum_nbij (fun j => m - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
      have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
      dsimp at hab; omega
    · intro k hk
      have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
      exact ⟨m - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro _ _; rfl
  calc ∑ j ∈ Finset.range (m + 1),
        (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((m - j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹
      ≤ ∑ j ∈ Finset.range (m + 1),
          3 * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            ((((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ + (((m - j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
        Finset.sum_le_sum hpart
    _ = 3 * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          ((∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) +
            ∑ j ∈ Finset.range (m + 1), (((m - j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 3 * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (3 + 3) := by
        rw [hsum_rev]
        have h3 := sum_inv_three_halves_le (m + 1)
        gcongr
    _ = 18 * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring

/-- Triple discrete `n^{-3/2}` self-convolution bound (`≤ 324 (k + 1)^{-3/2}`). -/
lemma triple_convolution_three_halves_le (k : ℕ) :
    ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.Icc a k,
        (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
      324 * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hinner : ∀ a ∈ Finset.range (k + 1),
      ∑ b ∈ Finset.Icc a k,
          (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
        18 * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((k - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro a ha
    have hak : a ≤ k := by have := Finset.mem_range.mp ha; omega
    have hfactor : ∑ b ∈ Finset.Icc a k,
        (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ =
        (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (k - a + 1),
            (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((k - a - j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      have hmul : ∀ b, (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ =
          (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            ((((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((k - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := fun b => by ring
      simp_rw [hmul, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_nbij (fun b => b - a) ?_ ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hb; omega
      · intro b₁ h1 b₂ h2 heq
        have h1' := Finset.mem_Icc.mp (Finset.mem_coe.mp h1)
        have h2' := Finset.mem_Icc.mp (Finset.mem_coe.mp h2)
        dsimp at heq; omega
      · intro j hj
        have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        exact ⟨a + j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
      · intro b hb
        have hb' := Finset.mem_Icc.mp hb
        have hsub : k - a - (b - a) = k - b := by omega
        rw [hsub]
    rw [hfactor]
    have hconv := convolution_three_halves_le (k - a)
    calc (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * _
        ≤ (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (18 * (((k - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
      _ = 18 * (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((k - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring
  calc ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.Icc a k, _
      ≤ ∑ a ∈ Finset.range (k + 1),
          18 * ((((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((k - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have h := hinner a ha; linarith
    _ = 18 * ∑ a ∈ Finset.range (k + 1),
          (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((k - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ 18 * (18 * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left (convolution_three_halves_le k) (by norm_num)
    _ = 324 * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring

/-- Concrete non-vacuity witness for `ThreeHalvesConvolution`: partial `j^{-3/2}` sum at `M = 4`
and triple convolution at `k = 2` hold concretely. -/
example :
    ∑ j ∈ Finset.range 4, (((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 3
    ∧ ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.Icc a 2,
        (((a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (((b - a + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (((2 - b + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
      324 * (((3 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
  ⟨sum_inv_three_halves_le 4, triple_convolution_three_halves_le 2⟩

end BallotBessel.ProbEngine
