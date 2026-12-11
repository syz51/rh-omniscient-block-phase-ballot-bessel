/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import BallotBessel.ProbEngine.DiscreteSupermartingale

set_option autoImplicit false

/-!
# Killed Brownian & Discrete Gaussian Walk Green Potential (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`) formalization of the Green-function half of Pillar 3 of `785` Thm. 2B:

1. **Continuous Killed Green Function & Exact Supremum (`integral_killedGreen_eq`, `green_supremum_eq`):**
   For the Brownian walk `Var(X_s) = s/2` killed upon crossing `1`, the Green kernel is
   `killedGreen x y = 4 * min (1 - x) (1 - y)`, satisfying for all `x ≤ 1` and `m ≥ -1`:
   `∫ y in (-m)..1, killedGreen x y = 2 * (m + 1)² - 2 * (max 0 (x + m))²`,
   with exact supremum `sup_{x ≤ 1} ∫_{-m}^1 killedGreen x y dy = 2 * (m + 1)²`.
2. **Discrete-Walk Occupation Time & Green Potential Bound (`discrete_green_potential_le`):**
   For the discrete Gaussian walk `stdWalkMeasure N` (`Z_j ~ N(0, 1/2)`) killed upon crossing `1`,
   the concave truncated Lyapunov function `greenLyap m x = (4(m+5)² - 4(max 0 (x+m+2))²) 1_{x ≤ 1}`
   obeys the exact one-step drift inequality
   `1_{[-m, 1]}(x) + E[greenLyap m (x + Z)] ≤ greenLyap m x` for all `x ≤ 1`,
   yielding the uniform discrete Green potential bound
   `E_x[killedOccTime (Icc (-m) 1) x N] ≤ 4 * (m + 5)²` for ALL `m ≥ 0`, `x : ℝ`, and `N : ℕ`.
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-! ### Section 1: Continuous Killed Green Function and Exact Supremum -/

/-- Killed Brownian Green function on `(-∞, 1)` for `Var(X_s) = s/2`:
`G(x, y) = 4 * min (1 - x) (1 - y)`. -/
def killedGreen (x y : ℝ) : ℝ := 4 * min (1 - x) (1 - y)

/-- Exact closed-form Green potential integral for all `x ≤ 1` and `m ≥ -1`:
`∫ y in (-m)..1, 4 * min (1 - x) (1 - y) = 2 * (m + 1)² - 2 * (max 0 (x + m))²`. -/
theorem integral_killedGreen_eq {x m : ℝ} (hx : x ≤ 1) (hm : -1 ≤ m) :
    ∫ y in (-m)..1, killedGreen x y = 2 * (m + 1) ^ 2 - 2 * (max 0 (x + m)) ^ 2 := by
  have hint_lin : ∀ a b : ℝ, ∫ y in a..b, 4 * (1 - y) = 2 * (1 - a) ^ 2 - 2 * (1 - b) ^ 2 := by
    intro a b
    have hderiv : ∀ y ∈ uIcc a b, HasDerivAt (fun t : ℝ => -2 * (1 - t) ^ 2) (4 * (1 - y)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := (hasDerivAt_id y).const_sub 1
      have h2 := (h1.pow 2).const_mul (-2 : ℝ)
      convert h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => 4 * (1 - t)).intervalIntegrable _ _)]
    ring
  by_cases hxm : x ≤ -m
  · have hmax : max (0 : ℝ) (x + m) = 0 := max_eq_left (by linarith)
    rw [hmax, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]
    have hcongr : ∫ y in (-m)..1, killedGreen x y = ∫ y in (-m)..1, 4 * (1 - y) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by linarith)] at hy
      unfold killedGreen; rw [min_eq_right (by linarith [hy.1])]
    rw [hcongr, hint_lin]; ring
  · push Not at hxm
    have hmax : max (0 : ℝ) (x + m) = x + m := max_eq_right (by linarith)
    rw [hmax]
    have hcont : Continuous (killedGreen x) := by unfold killedGreen; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-m) x) (hcont.intervalIntegrable x 1)]
    have hleft : ∫ y in (-m)..x, killedGreen x y = 4 * (1 - x) * (x + m) := by
      have hcongr : ∫ y in (-m)..x, killedGreen x y = ∫ _y in (-m)..x, 4 * (1 - x) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hxm.le] at hy
        unfold killedGreen; rw [min_eq_left (by linarith [hy.2])]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hright : ∫ y in x..1, killedGreen x y = 2 * (1 - x) ^ 2 := by
      have hcongr : ∫ y in x..1, killedGreen x y = ∫ y in x..1, 4 * (1 - y) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hx] at hy
        unfold killedGreen; rw [min_eq_right (by linarith [hy.1])]
      rw [hcongr, hint_lin]; ring
    rw [hleft, hright]; ring

/-- The Green potential integral on `[-m, 1]` achieves its exact maximum `2 * (m + 1)²` on `(-∞, 1]`. -/
theorem green_supremum_isGreatest {m : ℝ} (hm : -1 ≤ m) :
    IsGreatest ((fun x : ℝ => ∫ y in (-m)..1, killedGreen x y) '' Iic 1) (2 * (m + 1) ^ 2) := by
  refine ⟨⟨-m, by simp only [mem_Iic]; linarith, ?_⟩, ?_⟩
  · dsimp only
    rw [integral_killedGreen_eq (by linarith) hm]
    simp
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [integral_killedGreen_eq hx hm]
    nlinarith [sq_nonneg (max (0 : ℝ) (x + m))]

/-- Exact continuous Green supremum identity:
`sup_{x ≤ 1} ∫_{-m}^1 4 min(1 - x, 1 - y) dy = 2 * (m + 1)²`. -/
theorem green_supremum_eq {m : ℝ} (hm : -1 ≤ m) :
    sSup ((fun x : ℝ => ∫ y in (-m)..1, killedGreen x y) '' Iic 1) = 2 * (m + 1) ^ 2 :=
  (green_supremum_isGreatest hm).csSup_eq

/-! ### Section 2: Discrete Killed Occupation Time and Split Recursion -/

/-- Discrete killed occupation time of a set `A ⊆ ℝ` up to horizon `N` for a walk starting at `x`
and killed upon exceeding level `1`. -/
noncomputable def killedOccTime (A : Set ℝ) (x : ℝ) (N : ℕ) (z : Fin N → ℝ) : ℝ :=
  letI := Classical.decPred (fun y : ℝ => y ∈ A)
  ∑ j ∈ Finset.range N, if (∀ i ≤ j, x + walkSum z i ≤ 1) ∧ x + walkSum z j ∈ A then (1 : ℝ) else 0

lemma killedOccTime_nonneg (A : Set ℝ) (x : ℝ) (N : ℕ) (z : Fin N → ℝ) :
    0 ≤ killedOccTime A x N z := by
  unfold killedOccTime
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma killedOccTime_zero (A : Set ℝ) (x : ℝ) (z : Fin 0 → ℝ) :
    killedOccTime A x 0 z = 0 := by
  simp [killedOccTime]

lemma killedOccTime_eq_zero_of_gt (A : Set ℝ) {x : ℝ} (hx : 1 < x) (N : ℕ) (z : Fin N → ℝ) :
    killedOccTime A x N z = 0 := by
  unfold killedOccTime
  refine Finset.sum_eq_zero fun j _ => ?_
  have hnot : ¬ ((∀ i ≤ j, x + walkSum z i ≤ 1) ∧ x + walkSum z j ∈ A) := by
    rintro ⟨h1, _⟩
    have h0 := h1 0 (Nat.zero_le j)
    rw [walkSum_zero, add_zero] at h0
    linarith
  simp [hnot]

lemma measurable_killedOccTime {A : Set ℝ} (hA : MeasurableSet A) (x : ℝ) (N : ℕ) :
    Measurable (killedOccTime A x N) := by
  classical
  unfold killedOccTime
  refine Finset.measurable_sum _ fun j _ => ?_
  have hS : MeasurableSet {z : Fin N → ℝ | (∀ i ≤ j, x + walkSum z i ≤ 1) ∧ x + walkSum z j ∈ A} := by
    have h1 : MeasurableSet {z : Fin N → ℝ | ∀ i ≤ j, x + walkSum z i ≤ 1} := by
      have heq : {z : Fin N → ℝ | ∀ i ≤ j, x + walkSum z i ≤ 1} =
          ⋂ i ∈ Finset.range (j + 1), {z : Fin N → ℝ | x + walkSum z i ≤ 1} := by
        ext z; simp only [Set.mem_ofPred_eq, mem_iInter, Finset.mem_range]; constructor
        · intro h i hi; exact h i (by omega)
        · intro h i hi; exact h i (by omega)
      rw [heq]
      exact Finset.measurableSet_biInter _ fun i _ =>
        measurableSet_le (measurable_const.add (measurable_walkSum i)) measurable_const
    exact h1.inter (hA.preimage (measurable_const.add (measurable_walkSum j)))
  exact measurable_const.ite hS measurable_const

/-- Exact one-step Markov recursion for `killedOccTime` under `splitMeasEquiv (k := 1)`. -/
lemma killedOccTime_split_one (A : Set ℝ) (x : ℝ) (N : ℕ) (z₀ : Fin 1 → ℝ) (z' : Fin N → ℝ) :
    letI := Classical.decPred (fun y : ℝ => y ∈ A)
    killedOccTime A x (N + 1) (splitMeasEquiv (K := N + 1) (k := 1) (Nat.succ_le_succ (Nat.zero_le N)) (z₀, z')) =
      if x ≤ 1 then (if x ∈ A then (1 : ℝ) else 0) + killedOccTime A (x + z₀ 0) N z' else 0 := by
  classical
  set e := splitMeasEquiv (K := N + 1) (k := 1) (Nat.succ_le_succ (Nat.zero_le N))
  by_cases hx : x ≤ 1
  · simp only [hx, ite_true]
    unfold killedOccTime
    rw [Finset.sum_range_succ']
    have h0 : (if (∀ i ≤ 0, x + walkSum (e (z₀, z')) i ≤ 1) ∧ x + walkSum (e (z₀, z')) 0 ∈ A
        then (1 : ℝ) else 0) = if x ∈ A then (1 : ℝ) else 0 := by
      simp [walkSum_zero, hx]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsum1 : walkSum z₀ 1 = z₀ 0 := by
      unfold walkSum; simp
    have hsum_succ : ∀ m : ℕ, walkSum (e (z₀, z')) (m + 1) = z₀ 0 + walkSum z' m := by
      intro m
      have h := walkSum_split_add (K := N + 1) (k := 1) (Nat.succ_le_succ (Nat.zero_le N)) z₀ z' m
      have hcomm : 1 + m = m + 1 := Nat.add_comm 1 m
      rw [hsum1] at h
      simpa [hcomm] using h
    have hiff : ((∀ i ≤ k + 1, x + walkSum (e (z₀, z')) i ≤ 1) ∧ x + walkSum (e (z₀, z')) (k + 1) ∈ A) ↔
        ((∀ i ≤ k, (x + z₀ 0) + walkSum z' i ≤ 1) ∧ (x + z₀ 0) + walkSum z' k ∈ A) := by
      rw [hsum_succ k, ← add_assoc]
      refine and_congr ?_ Iff.rfl
      constructor
      · intro h i hi
        have := h (i + 1) (by omega)
        rw [hsum_succ i] at this; linarith
      · intro h i hi
        cases i with
        | zero => rw [walkSum_zero, add_zero]; exact hx
        | succ m => rw [hsum_succ m]; linarith [h m (by omega)]
    simp [hiff]
  · simp only [hx, ite_false]
    exact killedOccTime_eq_zero_of_gt A (lt_of_not_ge hx) (N + 1) _

/-! ### Section 3: Gaussian Moment Identities & Truncated Concave Lyapunov Function -/

lemma halfGaussPDF_formula (y : ℝ) :
    halfGaussPDF y = (Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2) := by
  simpa [div_eq_mul_inv, mul_comm] using halfGaussPDF_eq y

lemma halfGaussPDF_pos (y : ℝ) : 0 < halfGaussPDF y := by
  rw [halfGaussPDF_formula]; positivity

lemma halfGauss_tail_sq_residual_le {a : ℝ} (ha : 0 ≤ a) :
    ∫ y in Ioi a, (y - a) ^ 2 * halfGaussPDF y ≤ (1 / 2 : ℝ) * ∫ y in Ioi a, halfGaussPDF y := by
  have hderiv : ∀ y ∈ Ici a,
      HasDerivAt (fun t : ℝ => -((t - a) / 2) * halfGaussPDF t)
        (((y - a) * y - 1 / 2) * halfGaussPDF y) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => -((t - a) / 2)) (-(1 / 2)) y := by
      have ha1 : HasDerivAt (fun t : ℝ => t - a) 1 y := (hasDerivAt_id y).sub_const a
      convert (ha1.div_const 2).neg using 1
    have h2 : HasDerivAt halfGaussPDF (-2 * y * halfGaussPDF y) y := by
      have hfun : halfGaussPDF = fun t => (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) :=
        funext halfGaussPDF_formula
      rw [hfun]
      have hsq : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * y) y := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        convert hp.neg using 1; ring
      convert hsq.exp.const_mul (Real.sqrt Real.pi)⁻¹ using 1; ring
    convert h1.mul h2 using 1; ring
  have htend : Tendsto (fun t : ℝ => -((t - a) / 2) * halfGaussPDF t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)
    have h2 : Tendsto (fun t : ℝ => Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hcomb : Tendsto (fun t : ℝ => -(1 / (2 * Real.sqrt Real.pi)) * (t * Real.exp (-t ^ 2)) +
        (a / (2 * Real.sqrt Real.pi)) * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      simpa using (h1.const_mul (-(1 / (2 * Real.sqrt Real.pi)))).add
        (h2.const_mul (a / (2 * Real.sqrt Real.pi)))
    refine hcomb.congr fun t => ?_
    rw [halfGaussPDF_formula]; ring
  have hint_sq : IntegrableOn (fun y : ℝ => y ^ 2 * halfGaussPDF y) (Ioi a) := by
    have h1 := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
      (show (-1 : ℝ) < 2 by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
    refine h1.integrableOn.congr_fun (fun y _ => ?_) measurableSet_Ioi
    dsimp only; rw [halfGaussPDF_formula, show (y : ℝ) ^ (2 : ℝ) = y ^ (2 : ℕ) by exact Real.rpow_two y]
    ring_nf
  have hint_lin : IntegrableOn (fun y : ℝ => y * halfGaussPDF y) (Ioi a) := by
    have h1 := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
      (show (-1 : ℝ) < 1 by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
    refine h1.integrableOn.congr_fun (fun y _ => ?_) measurableSet_Ioi
    dsimp only; rw [halfGaussPDF_formula, Real.rpow_one]; ring_nf
  have hint_0 : IntegrableOn halfGaussPDF (Ioi a) := by
    have h1 := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
    refine h1.integrableOn.congr_fun (fun y _ => ?_) measurableSet_Ioi
    dsimp only; rw [halfGaussPDF_formula]; ring_nf
  have hint_prod : IntegrableOn (fun y : ℝ => (y - a) * y * halfGaussPDF y) (Ioi a) := by
    have heq : (fun y : ℝ => (y - a) * y * halfGaussPDF y) =
        fun y => y ^ 2 * halfGaussPDF y - a * (y * halfGaussPDF y) := by ext y; ring
    rw [heq]; exact hint_sq.sub (hint_lin.const_mul a)
  have hint_res : IntegrableOn (fun y : ℝ => (y - a) ^ 2 * halfGaussPDF y) (Ioi a) := by
    have heq : (fun y : ℝ => (y - a) ^ 2 * halfGaussPDF y) =
        fun y => y ^ 2 * halfGaussPDF y - (2 * a) * (y * halfGaussPDF y) + a ^ 2 * halfGaussPDF y := by
      ext y; ring
    rw [heq]; exact (hint_sq.sub (hint_lin.const_mul (2 * a))).add (hint_0.const_mul (a ^ 2))
  have hsub_eq : (fun y : ℝ => ((y - a) * y - 1 / 2) * halfGaussPDF y) =
      fun y => (y - a) * y * halfGaussPDF y - (1 / 2 : ℝ) * halfGaussPDF y := by ext y; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (by rw [hsub_eq]; exact hint_prod.sub (hint_0.const_mul (1 / 2 : ℝ))) htend
  rw [hsub_eq, integral_sub hint_prod (hint_0.const_mul (1 / 2 : ℝ)), integral_const_mul] at hftc
  have heq_int : ∫ y in Ioi a, (y - a) * y * halfGaussPDF y =
      (1 / 2 : ℝ) * ∫ y in Ioi a, halfGaussPDF y := by
    simp only [sub_self, zero_div, neg_zero, zero_mul] at hftc; linarith
  rw [← heq_int]
  refine setIntegral_mono_on hint_res hint_prod measurableSet_Ioi fun y hy => ?_
  have hy_gt : a < y := hy
  have hpdf : 0 ≤ halfGaussPDF y := halfGaussPDF_nonneg y
  have h1 : (y - a) ^ 2 ≤ (y - a) * y := by nlinarith
  exact mul_le_mul_of_nonneg_right h1 hpdf

lemma halfGauss_sq_Ioi_zero_eq :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * halfGaussPDF y = 1 / 4 := by
  have hderiv : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(t / 2) * halfGaussPDF t) ((y ^ 2 - 1 / 2) * halfGaussPDF y) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => -(t / 2)) (-(1 / 2)) y := ((hasDerivAt_id y).div_const 2).neg
    have h2 : HasDerivAt halfGaussPDF (-2 * y * halfGaussPDF y) y := by
      have hfun : halfGaussPDF = fun t => (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) :=
        funext halfGaussPDF_formula
      rw [hfun]
      have hsq : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * y) y := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        convert hp.neg using 1; ring
      convert hsq.exp.const_mul (Real.sqrt Real.pi)⁻¹ using 1; ring
    convert h1.mul h2 using 1; ring
  have htend : Tendsto (fun t : ℝ => -(t / 2) * halfGaussPDF t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)
    have h2 : Tendsto (fun t : ℝ => -(1 / (2 * Real.sqrt Real.pi)) * (t * Real.exp (-t ^ 2)))
        atTop (𝓝 0) := by
      simpa using h1.const_mul (-(1 / (2 * Real.sqrt Real.pi)))
    refine h2.congr fun t => ?_
    rw [halfGaussPDF_formula]; ring
  have hint_sq : IntegrableOn (fun y : ℝ => y ^ 2 * halfGaussPDF y) (Ioi 0) := by
    have h1 := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
      (show (-1 : ℝ) < 2 by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
    refine h1.integrableOn.congr_fun (fun y _ => ?_) measurableSet_Ioi
    dsimp only; rw [halfGaussPDF_formula, show (y : ℝ) ^ (2 : ℝ) = y ^ (2 : ℕ) by exact Real.rpow_two y]; ring_nf
  have hint_0 : IntegrableOn halfGaussPDF (Ioi 0) := by
    have h1 := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
    refine h1.integrableOn.congr_fun (fun y _ => ?_) measurableSet_Ioi
    dsimp only; rw [halfGaussPDF_formula]; ring_nf
  have hsub_eq : (fun y : ℝ => (y ^ 2 - 1 / 2) * halfGaussPDF y) =
      fun y => y ^ 2 * halfGaussPDF y - (1 / 2 : ℝ) * halfGaussPDF y := by ext y; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (by rw [hsub_eq]; exact hint_sq.sub (hint_0.const_mul (1 / 2 : ℝ))) htend
  rw [hsub_eq, integral_sub hint_sq (hint_0.const_mul (1 / 2 : ℝ)), integral_const_mul] at hftc
  have hhalf : ∫ y in Ioi (0 : ℝ), halfGaussPDF y = 1 / 2 := by
    have hfull : ∫ y : ℝ, halfGaussPDF y = 1 := by
      have h := integral_gaussian (1 : ℝ)
      have heq : halfGaussPDF = fun y => (Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 : ℝ) * y ^ 2) := by
        ext y; rw [halfGaussPDF_formula]; ring_nf
      rw [heq, integral_const_mul, h, div_one, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
    have hint_all : Integrable halfGaussPDF := by
      have h := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
      refine h.congr (ae_of_all _ fun y => ?_); dsimp only; rw [halfGaussPDF_formula]; ring_nf
    rw [← integral_add_compl measurableSet_Iic hint_all, Set.compl_Iic] at hfull
    have heven : ∫ y in Iic (0 : ℝ), halfGaussPDF y = ∫ y in Ioi (0 : ℝ), halfGaussPDF y := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioi]
      rw [← integral_neg_eq_self (fun y => (Iic (0 : ℝ)).indicator halfGaussPDF y) volume]
      have h1 : ∫ y, (Ici (0 : ℝ)).indicator halfGaussPDF y = ∫ y, (Ioi (0 : ℝ)).indicator halfGaussPDF y := by
        rw [integral_indicator measurableSet_Ici, integral_indicator measurableSet_Ioi]
        exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
      rw [← h1]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      by_cases hy : 0 ≤ y
      · have hmem : -y ∈ Iic (0 : ℝ) := by simp only [mem_Iic]; linarith
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (mem_Ici.mpr hy), halfGaussPDF_neg]
      · have hnot : -y ∉ Iic (0 : ℝ) := by simp only [mem_Iic]; linarith
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem (show y ∉ Ici (0 : ℝ) from hy)]
    linarith
  simp only [zero_div, neg_zero, zero_mul, sub_zero] at hftc
  linarith

/-- Truncated concave Lyapunov potential for the discrete Gaussian walk killed above `1`:
`greenLyap m x = (4(m+5)² - 4(max 0 (x + m + 2))²) 1_{x ≤ 1}`. -/
noncomputable def greenLyap (m x : ℝ) : ℝ :=
  if x ≤ 1 then 4 * (m + 5) ^ 2 - 4 * (max 0 (x + m + 2)) ^ 2 else 0

lemma greenLyap_nonneg {m : ℝ} (hm : 0 ≤ m) (x : ℝ) : 0 ≤ greenLyap m x := by
  unfold greenLyap
  split_ifs with hx
  · have hle : max 0 (x + m + 2) ≤ m + 5 := max_le (by linarith) (by linarith)
    nlinarith [le_max_left (0 : ℝ) (x + m + 2)]
  · exact le_rfl

lemma greenLyap_le {m : ℝ} (hm : 0 ≤ m) (x : ℝ) : greenLyap m x ≤ 4 * (m + 5) ^ 2 := by
  unfold greenLyap
  split_ifs
  · nlinarith [sq_nonneg (max 0 (x + m + 2))]
  · positivity

lemma measurable_greenLyap (m : ℝ) : Measurable (greenLyap m) := by
  unfold greenLyap
  exact (measurable_const.sub (measurable_const.mul
    (((measurable_const.max ((measurable_id.add measurable_const).add measurable_const)).pow_const 2)))).ite
    measurableSet_Iic measurable_const

/-- Exact one-step supermartingale drift inequality for `greenLyap` under `halfGauss`:
for every `m ≥ 0` and `x ≤ 1`,
`1_{[-m, 1]}(x) + E[greenLyap m (x + Z)] ≤ greenLyap m x`. -/
lemma greenLyap_one_step_drift {m x : ℝ} (hm : 0 ≤ m) (hx : x ≤ 1) :
    (if x ∈ Icc (-m) 1 then (1 : ℝ) else 0) +
      ∫ y, greenLyap m (x + y) * halfGaussPDF y ≤ greenLyap m x := by
  set q : ℝ → ℝ := fun t => 4 * (m + 5) ^ 2 - 4 * (max 0 (t + m + 2)) ^ 2
  set a : ℝ := 1 - x
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hpdf_all : Integrable halfGaussPDF := by
    have h := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
    refine h.congr (ae_of_all _ fun y => ?_); dsimp only; rw [halfGaussPDF_formula]; ring_nf
  have hlin_all : Integrable (fun y : ℝ => y * halfGaussPDF y) := by
    have hdom : Integrable (fun y : ℝ => (Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
      (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
    have hm : Continuous (fun y : ℝ => y * halfGaussPDF y) := by
      have hf : (fun y : ℝ => y * halfGaussPDF y) = fun y => y * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2)) := by
        ext y; rw [halfGaussPDF_formula]
      rw [hf]; fun_prop
    refine (hdom.const_mul 2).mono' hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (halfGaussPDF_pos y), halfGaussPDF_formula]
    have hexp : |y| ≤ 2 * Real.exp ((1 / 2 : ℝ) * y ^ 2) := by
      have h1 : (1 / 2 : ℝ) * y ^ 2 + 1 ≤ Real.exp ((1 / 2 : ℝ) * y ^ 2) := Real.add_one_le_exp _
      have h2 : |y| ≤ 1 + y ^ 2 := by
        rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg hy]; nlinarith [sq_nonneg (y - 1)]
        · rw [abs_of_neg hy]; nlinarith [sq_nonneg (y + 1)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-y ^ 2)).le
    have hcomb : Real.exp ((1 / 2 : ℝ) * y ^ 2) * Real.exp (-y ^ 2) = Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hcomb] at hmul
    have hrt : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmul hrt]
  have hsq_all : Integrable (fun y : ℝ => y ^ 2 * halfGaussPDF y) := by
    have hdom : Integrable (fun y : ℝ => (Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
      (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
    have hm : Continuous (fun y : ℝ => y ^ 2 * halfGaussPDF y) := by
      have hf : (fun y : ℝ => y ^ 2 * halfGaussPDF y) = fun y => y ^ 2 * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2)) := by
        ext y; rw [halfGaussPDF_formula]
      rw [hf]; fun_prop
    refine (hdom.const_mul 2).mono' hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_pos (halfGaussPDF_pos y), halfGaussPDF_formula]
    have hexp : y ^ 2 ≤ 2 * Real.exp ((1 / 2 : ℝ) * y ^ 2) := by
      have h1 : (1 / 2 : ℝ) * y ^ 2 + 1 ≤ Real.exp ((1 / 2 : ℝ) * y ^ 2) := Real.add_one_le_exp _
      linarith
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-y ^ 2)).le
    have hcomb : Real.exp ((1 / 2 : ℝ) * y ^ 2) * Real.exp (-y ^ 2) = Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hcomb] at hmul
    have hrt : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmul hrt]
  have hpdf_meas : Measurable halfGaussPDF := by
    have hf : halfGaussPDF = fun y => (Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2) := funext halfGaussPDF_formula
    rw [hf]; fun_prop
  have hint_V : Integrable (fun y : ℝ => greenLyap m (x + y) * halfGaussPDF y) := by
    refine (hpdf_all.const_mul (4 * (m + 5) ^ 2)).mono'
      (((measurable_greenLyap m).comp (measurable_const.add measurable_id)).mul hpdf_meas).aestronglyMeasurable ?_
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (greenLyap_nonneg hm _) (halfGaussPDF_nonneg y))]
    exact mul_le_mul_of_nonneg_right (greenLyap_le hm _) (halfGaussPDF_nonneg y)
  have hint_q : Integrable (fun y : ℝ => q (x + y) * halfGaussPDF y) := by
    have hdom : Integrable (fun y : ℝ => (4 * (m + 5) ^ 2 + 8 * (x + m + 2) ^ 2) * halfGaussPDF y +
        8 * (y ^ 2 * halfGaussPDF y)) :=
      (hpdf_all.const_mul _).add (hsq_all.const_mul 8)
    have hq_cont : Continuous (fun y : ℝ => q (x + y) * halfGaussPDF y) := by
      have hf : (fun y : ℝ => q (x + y) * halfGaussPDF y) =
          fun y => (4 * (m + 5) ^ 2 - 4 * (max (0 : ℝ) (x + y + m + 2)) ^ 2) *
            ((Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2)) := by
        ext y; dsimp [q]; rw [halfGaussPDF_formula]
      rw [hf]; fun_prop
    refine hdom.mono' hq_cont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hpdf_nn : 0 ≤ halfGaussPDF y := halfGaussPDF_nonneg y
    have hsq_bound : (max (0 : ℝ) (x + y + m + 2)) ^ 2 ≤ 2 * (x + m + 2) ^ 2 + 2 * y ^ 2 := by
      by_cases h0 : x + y + m + 2 ≤ 0
      · rw [max_eq_left h0]; nlinarith [sq_nonneg (x + m + 2), sq_nonneg y]
      · rw [max_eq_right (le_of_not_ge h0)]
        have : (x + y + m + 2) ^ 2 = ((x + m + 2) + y) ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg ((x + m + 2) - y)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn]
    have habs : |q (x + y)| ≤ 4 * (m + 5) ^ 2 + 8 * (x + m + 2) ^ 2 + 8 * y ^ 2 := by
      dsimp [q]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (max (0 : ℝ) (x + y + m + 2))]
    have hmul := mul_le_mul_of_nonneg_right habs hpdf_nn
    linarith
  -- Step 1: Boundary truncation `∫ (V(x+y) - q(x+y)) halfGaussPDF y ≤ 0`
  have htrunc : ∫ y, (greenLyap m (x + y) - q (x + y)) * halfGaussPDF y ≤ 0 := by
    have hzero_le : ∀ y ∈ Iic a, (greenLyap m (x + y) - q (x + y)) * halfGaussPDF y = 0 := by
      intro y hy
      have hxy : x + y ≤ 1 := by dsimp [a] at hy; linarith [mem_Iic.mp hy]
      unfold greenLyap; simp [hxy, q]
    have hint_diff : Integrable (fun y : ℝ => (greenLyap m (x + y) - q (x + y)) * halfGaussPDF y) := by
      have heq : (fun y : ℝ => (greenLyap m (x + y) - q (x + y)) * halfGaussPDF y) =
          fun y => greenLyap m (x + y) * halfGaussPDF y - q (x + y) * halfGaussPDF y := by ext y; ring
      rw [heq]; exact hint_V.sub hint_q
    rw [← integral_add_compl measurableSet_Iic hint_diff, Set.compl_Iic,
      setIntegral_eq_zero_of_forall_eq_zero hzero_le, zero_add]
    have hgt_eq : ∀ y ∈ Ioi a, (greenLyap m (x + y) - q (x + y)) * halfGaussPDF y =
        4 * ((y - a) ^ 2 * halfGaussPDF y) + 8 * (m + 3) * ((y - a) * halfGaussPDF y) -
          16 * (m + 4) * halfGaussPDF y := by
      intro y hy
      have hxy : ¬ (x + y ≤ 1) := by dsimp [a] at hy; linarith [mem_Ioi.mp hy]
      have hpos : 0 ≤ x + y + m + 2 := by dsimp [a] at hy; linarith [mem_Ioi.mp hy]
      unfold greenLyap; simp only [hxy, ite_false, zero_sub]
      dsimp [q]; rw [max_eq_right hpos]; dsimp [a]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hgt_eq]
    have hint_r2 : IntegrableOn (fun y : ℝ => (y - a) ^ 2 * halfGaussPDF y) (Ioi a) := by
      have heq : (fun y : ℝ => (y - a) ^ 2 * halfGaussPDF y) =
          fun y => y ^ 2 * halfGaussPDF y - (2 * a) * (y * halfGaussPDF y) + a ^ 2 * halfGaussPDF y := by
        ext y; ring
      rw [heq]; exact ((hsq_all.integrableOn).sub ((hlin_all.integrableOn).const_mul (2 * a))).add
        ((hpdf_all.integrableOn).const_mul (a ^ 2))
    have hint_r1 : IntegrableOn (fun y : ℝ => (y - a) * halfGaussPDF y) (Ioi a) := by
      have heq : (fun y : ℝ => (y - a) * halfGaussPDF y) =
          fun y => y * halfGaussPDF y - a * halfGaussPDF y := by ext y; ring
      rw [heq]; exact (hlin_all.integrableOn).sub ((hpdf_all.integrableOn).const_mul a)
    have hsplit1 : ∫ y in Ioi a, (4 * ((y - a) ^ 2 * halfGaussPDF y) + 8 * (m + 3) * ((y - a) * halfGaussPDF y) -
          16 * (m + 4) * halfGaussPDF y) =
        (∫ y in Ioi a, (4 * ((y - a) ^ 2 * halfGaussPDF y) + 8 * (m + 3) * ((y - a) * halfGaussPDF y))) -
          ∫ y in Ioi a, 16 * (m + 4) * halfGaussPDF y :=
      integral_sub ((hint_r2.const_mul 4).add (hint_r1.const_mul (8 * (m + 3))))
        ((hpdf_all.integrableOn).const_mul (16 * (m + 4)))
    have hsplit2 : ∫ y in Ioi a, (4 * ((y - a) ^ 2 * halfGaussPDF y) + 8 * (m + 3) * ((y - a) * halfGaussPDF y)) =
        (∫ y in Ioi a, 4 * ((y - a) ^ 2 * halfGaussPDF y)) +
          ∫ y in Ioi a, 8 * (m + 3) * ((y - a) * halfGaussPDF y) :=
      integral_add (hint_r2.const_mul 4) (hint_r1.const_mul (8 * (m + 3)))
    rw [hsplit1, hsplit2, integral_const_mul, integral_const_mul, integral_const_mul]
    have h1 := halfGauss_tail_sq_residual_le ha
    have h2 := halfGauss_tail_mean_residual_le ha
    have hp_nn : 0 ≤ ∫ y in Ioi a, halfGaussPDF y :=
      setIntegral_nonneg measurableSet_Ioi fun y _ => halfGaussPDF_nonneg y
    nlinarith
  have hVq : ∫ y, greenLyap m (x + y) * halfGaussPDF y ≤ ∫ y, q (x + y) * halfGaussPDF y := by
    have hsub : ∫ y, (greenLyap m (x + y) - q (x + y)) * halfGaussPDF y =
        (∫ y, greenLyap m (x + y) * halfGaussPDF y) - ∫ y, q (x + y) * halfGaussPDF y := by
      have heq : (fun y : ℝ => (greenLyap m (x + y) - q (x + y)) * halfGaussPDF y) =
          fun y => greenLyap m (x + y) * halfGaussPDF y - q (x + y) * halfGaussPDF y := by ext y; ring
      rw [heq, integral_sub hint_V hint_q]
    linarith
  -- Step 2: Concavity of `q`: `E[q(x+Z)] ≤ q(x) - 1_{x ≥ -m}`
  have hfull_pdf : ∫ y : ℝ, halfGaussPDF y = 1 := by
    have h := integral_gaussian (1 : ℝ)
    have heq : halfGaussPDF = fun y => (Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 : ℝ) * y ^ 2) := by
      ext y; rw [halfGaussPDF_formula]; ring_nf
    rw [heq, integral_const_mul, h, div_one, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hmean0 : ∫ y : ℝ, y * halfGaussPDF y = 0 := by
    have hneg := integral_neg_eq_self (fun y : ℝ => y * halfGaussPDF y) volume
    have hodd : (fun y : ℝ => (-y) * halfGaussPDF (-y)) = fun y => -(y * halfGaussPDF y) := by
      ext y; rw [halfGaussPDF_neg]; ring
    rw [hodd, integral_neg] at hneg; linarith
  set u : ℝ := max 0 (x + m + 2)
  have hconc : ∀ y : ℝ, q (x + y) ≤ q x - 8 * u * y := by
    intro y
    dsimp [q, u]
    by_cases h0 : x + m + 2 ≤ 0
    · rw [max_eq_left h0]; nlinarith [sq_nonneg (max (0 : ℝ) (x + y + m + 2))]
    · rw [max_eq_right (le_of_not_ge h0)]
      have hu_nn : 0 ≤ x + m + 2 := le_of_not_ge h0
      have hv_ge : x + y + m + 2 ≤ max 0 (x + y + m + 2) := le_max_right _ _
      nlinarith [sq_nonneg (max 0 (x + y + m + 2) - (x + m + 2))]
  have hq_eq_V : greenLyap m x = q x := by unfold greenLyap; simp [hx, q]
  rw [hq_eq_V]
  by_cases hxm : x ∈ Icc (-m) 1
  · simp only [hxm, ite_true]
    have hu_ge2 : 2 ≤ x + m + 2 := by linarith [hxm.1]
    have hu_eq : u = x + m + 2 := max_eq_right (by linarith)
    have hpt : ∀ y : ℝ, q (x + y) * halfGaussPDF y ≤
        q x * halfGaussPDF y - (8 * u) * (y * halfGaussPDF y) -
          (Ioi (0 : ℝ)).indicator (fun t => 4 * (t ^ 2 * halfGaussPDF t)) y := by
      intro y
      have hpdf_nn : 0 ≤ halfGaussPDF y := halfGaussPDF_nonneg y
      by_cases hy : 0 < y
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hy)]
        have hpos : 0 ≤ x + y + m + 2 := by linarith
        have hq_ex : q (x + y) = q x - 8 * u * y - 4 * y ^ 2 := by
          dsimp [q]; rw [max_eq_right hpos, max_eq_right (by linarith : 0 ≤ x + m + 2), hu_eq]; ring
        rw [hq_ex]; ring_nf; exact le_rfl
      · rw [Set.indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy), sub_zero]
        have h1 := mul_le_mul_of_nonneg_right (hconc y) hpdf_nn
        linarith
    have hint_ind : Integrable ((Ioi (0 : ℝ)).indicator (fun t => 4 * (t ^ 2 * halfGaussPDF t))) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (hsq_all.integrableOn.const_mul 4)
    have hint_rhs : Integrable (fun y : ℝ =>
        q x * halfGaussPDF y - (8 * u) * (y * halfGaussPDF y) -
          (Ioi (0 : ℝ)).indicator (fun t => 4 * (t ^ 2 * halfGaussPDF t)) y) :=
      ((hpdf_all.const_mul (q x)).sub (hlin_all.const_mul (8 * u))).sub hint_ind
    have hmono := integral_mono hint_q hint_rhs hpt
    have hsp1 : ∫ y : ℝ, (q x * halfGaussPDF y - (8 * u) * (y * halfGaussPDF y) -
          (Ioi (0 : ℝ)).indicator (fun t => 4 * (t ^ 2 * halfGaussPDF t)) y) =
        (∫ y : ℝ, (q x * halfGaussPDF y - (8 * u) * (y * halfGaussPDF y))) -
          ∫ y : ℝ, (Ioi (0 : ℝ)).indicator (fun t => 4 * (t ^ 2 * halfGaussPDF t)) y :=
      integral_sub ((hpdf_all.const_mul (q x)).sub (hlin_all.const_mul (8 * u))) hint_ind
    have hsp2 : ∫ y : ℝ, (q x * halfGaussPDF y - (8 * u) * (y * halfGaussPDF y)) =
        (∫ y : ℝ, q x * halfGaussPDF y) - ∫ y : ℝ, (8 * u) * (y * halfGaussPDF y) :=
      integral_sub (hpdf_all.const_mul (q x)) (hlin_all.const_mul (8 * u))
    rw [hsp1, hsp2, integral_const_mul, integral_const_mul, hfull_pdf, hmean0,
      integral_indicator measurableSet_Ioi, integral_const_mul, halfGauss_sq_Ioi_zero_eq] at hmono
    linarith
  · simp only [hxm, ite_false, zero_add]
    have hint_rhs : Integrable (fun y : ℝ => q x * halfGaussPDF y - (8 * u) * (y * halfGaussPDF y)) :=
      (hpdf_all.const_mul (q x)).sub (hlin_all.const_mul (8 * u))
    have hmono := integral_mono hint_q hint_rhs fun y => by
      have h1 := mul_le_mul_of_nonneg_right (hconc y) (halfGaussPDF_nonneg y)
      linarith
    rw [integral_sub (hpdf_all.const_mul (q x)) (hlin_all.const_mul (8 * u)),
      integral_const_mul, integral_const_mul, hfull_pdf, hmean0] at hmono
    linarith

/-- **Discrete-Walk Green Potential Bound (`discrete_green_potential_le`):**
For EVERY `m ≥ 0`, `N : ℕ`, and `x : ℝ`:
`E_x[killedOccTime (Icc (-m) 1) x N] ≤ 4 * (m + 5)²`. -/
theorem discrete_green_potential_le {m : ℝ} (hm : 0 ≤ m) (N : ℕ) (x : ℝ) :
    ∫⁻ z, ENNReal.ofReal (killedOccTime (Icc (-m) 1) x N z) ∂(stdWalkMeasure N) ≤
      ENNReal.ofReal (4 * (m + 5) ^ 2) := by
  suffices hlyap : ∀ (K : ℕ) (x₀ : ℝ),
      ∫⁻ z, ENNReal.ofReal (killedOccTime (Icc (-m) 1) x₀ K z) ∂(stdWalkMeasure K) ≤
        ENNReal.ofReal (greenLyap m x₀) by
    exact le_trans (hlyap N x) (ENNReal.ofReal_le_ofReal (greenLyap_le hm x))
  intro K
  induction K with
  | zero =>
    intro x₀
    simp only [killedOccTime_zero, ENNReal.ofReal_zero, lintegral_zero]
    exact bot_le
  | succ K ih =>
    intro x₀
    by_cases hx₀ : x₀ ≤ 1
    · set e := splitMeasEquiv (K := K + 1) (k := 1) (Nat.succ_le_succ (Nat.zero_le K))
      have hmp := stdWalkMeasure_split_mp (K := K + 1) (k := 1) (Nat.succ_le_succ (Nat.zero_le K))
      have hmeas_occ : Measurable (fun z : Fin (K + 1) → ℝ =>
          ENNReal.ofReal (killedOccTime (Icc (-m) 1) x₀ (K + 1) z)) :=
        ENNReal.measurable_ofReal.comp (measurable_killedOccTime measurableSet_Icc x₀ (K + 1))
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      have hmeas_comp : Measurable (fun p : (Fin 1 → ℝ) × (Fin (K + 1 - 1) → ℝ) =>
          ENNReal.ofReal (killedOccTime (Icc (-m) 1) x₀ (K + 1) (e p))) :=
        hmeas_occ.comp e.measurable
      rw [lintegral_prod _ hmeas_comp.aemeasurable]
      have hinner : ∀ z₀ : Fin 1 → ℝ,
          ∫⁻ z', ENNReal.ofReal (killedOccTime (Icc (-m) 1) x₀ (K + 1) (e (z₀, z'))) ∂(stdWalkMeasure K) ≤
            ENNReal.ofReal (if x₀ ∈ Icc (-m) 1 then (1 : ℝ) else 0) + ENNReal.ofReal (greenLyap m (x₀ + z₀ 0)) := by
        intro z₀
        have hsplit : ∀ z' : Fin K → ℝ,
            ENNReal.ofReal (killedOccTime (Icc (-m) 1) x₀ (K + 1) (e (z₀, z'))) =
              ENNReal.ofReal (if x₀ ∈ Icc (-m) 1 then (1 : ℝ) else 0) +
                ENNReal.ofReal (killedOccTime (Icc (-m) 1) (x₀ + z₀ 0) K z') := by
          intro z'
          have hrec := killedOccTime_split_one (Icc (-m) 1) x₀ K z₀ z'
          simp only [hx₀, ite_true] at hrec
          rw [hrec, ENNReal.ofReal_add (by split_ifs <;> norm_num) (killedOccTime_nonneg _ _ _ _)]
          congr 1; split_ifs <;> rfl
        simp_rw [hsplit]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        exact add_le_add le_rfl (ih (x₀ + z₀ 0))
      have heval : MeasurePreserving (fun z₀ : Fin 1 → ℝ => z₀ 0) (stdWalkMeasure 1) halfGauss :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => halfGauss) 0
      have hpdf_meas : Measurable halfGaussPDF := by
        have hf : halfGaussPDF = fun y => (Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2) := funext halfGaussPDF_formula
        rw [hf]; fun_prop
      have hlyap_int : ∫⁻ z₀, ENNReal.ofReal (greenLyap m (x₀ + z₀ 0)) ∂(stdWalkMeasure 1) =
          ENNReal.ofReal (∫ y, greenLyap m (x₀ + y) * halfGaussPDF y) := by
        have hcomp := heval.lintegral_comp_emb
          (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
          (fun y : ℝ => ENNReal.ofReal (greenLyap m (x₀ + y)))
        change ∫⁻ z₀, (fun y : ℝ => ENNReal.ofReal (greenLyap m (x₀ + y))) (z₀ 0) ∂(stdWalkMeasure 1) = _
        rw [hcomp]
        have hdens : halfGauss = volume.withDensity (fun y => ENNReal.ofReal (halfGaussPDF y)) := by
          unfold halfGauss
          rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)]
          rfl
        have hdens_meas : Measurable (fun y : ℝ => ENNReal.ofReal (halfGaussPDF y)) :=
          ENNReal.measurable_ofReal.comp hpdf_meas
        have hf_meas : Measurable (fun y : ℝ => ENNReal.ofReal (greenLyap m (x₀ + y))) :=
          ENNReal.measurable_ofReal.comp ((measurable_greenLyap m).comp (measurable_const.add measurable_id))
        rw [hdens, lintegral_withDensity_eq_lintegral_mul volume hdens_meas hf_meas]
        have hmul : ∀ y : ℝ, ((fun y => ENNReal.ofReal (halfGaussPDF y)) *
            (fun y => ENNReal.ofReal (greenLyap m (x₀ + y)))) y =
            ENNReal.ofReal (greenLyap m (x₀ + y) * halfGaussPDF y) := fun y => by
          change ENNReal.ofReal (halfGaussPDF y) * ENNReal.ofReal (greenLyap m (x₀ + y)) = _
          rw [← ENNReal.ofReal_mul (halfGaussPDF_nonneg y), mul_comm]
        rw [lintegral_congr hmul]
        have hint : Integrable (fun y : ℝ => greenLyap m (x₀ + y) * halfGaussPDF y) := by
          have hpdf : Integrable halfGaussPDF := by
            have h := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
            refine h.congr (ae_of_all _ fun y => ?_); dsimp only; rw [halfGaussPDF_formula]; ring_nf
          refine (hpdf.const_mul (4 * (m + 5) ^ 2)).mono'
            (((measurable_greenLyap m).comp (measurable_const.add measurable_id)).mul
              hpdf_meas).aestronglyMeasurable (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (greenLyap_nonneg hm _) (halfGaussPDF_nonneg y))]
          exact mul_le_mul_of_nonneg_right (greenLyap_le hm _) (halfGaussPDF_nonneg y)
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun y => mul_nonneg (greenLyap_nonneg hm _) (halfGaussPDF_nonneg y))).symm
      calc ∫⁻ z₀, (∫⁻ z', ENNReal.ofReal (killedOccTime (Icc (-m) 1) x₀ (K + 1) (e (z₀, z'))) ∂(stdWalkMeasure K))
              ∂(stdWalkMeasure 1)
          ≤ ∫⁻ z₀, (ENNReal.ofReal (if x₀ ∈ Icc (-m) 1 then (1 : ℝ) else 0) +
              ENNReal.ofReal (greenLyap m (x₀ + z₀ 0))) ∂(stdWalkMeasure 1) := lintegral_mono hinner
        _ = ENNReal.ofReal (if x₀ ∈ Icc (-m) 1 then (1 : ℝ) else 0) +
              ∫⁻ z₀, ENNReal.ofReal (greenLyap m (x₀ + z₀ 0)) ∂(stdWalkMeasure 1) := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ = ENNReal.ofReal ((if x₀ ∈ Icc (-m) 1 then (1 : ℝ) else 0) +
              ∫ y, greenLyap m (x₀ + y) * halfGaussPDF y) := by
              rw [hlyap_int, ← ENNReal.ofReal_add (by split_ifs <;> norm_num)
                (integral_nonneg fun y => mul_nonneg (greenLyap_nonneg hm _) (halfGaussPDF_nonneg y))]
        _ ≤ ENNReal.ofReal (greenLyap m x₀) :=
              ENNReal.ofReal_le_ofReal (greenLyap_one_step_drift hm hx₀)
    · have hzero : ∀ z : Fin (K + 1) → ℝ,
          ENNReal.ofReal (killedOccTime (Icc (-m) 1) x₀ (K + 1) z) = 0 := fun z => by
        rw [killedOccTime_eq_zero_of_gt _ (lt_of_not_ge hx₀), ENNReal.ofReal_zero]
      simp_rw [hzero]; simp

/-- Concrete non-vacuity witness for `GreenPotential`: at `m = 3`, the continuous killed Green
supremum equals `2 * (3 + 1)² = 32` and the discrete Gaussian walk occupation expectation at
`x = 0, N = 2` is bounded by `4 * (3 + 5)² = 256`. -/
example :
    sSup ((fun x : ℝ => ∫ y in (-(3 : ℝ))..1, killedGreen x y) '' Iic 1) = 32
    ∧ ∫⁻ z, ENNReal.ofReal (killedOccTime (Icc (-(3 : ℝ)) 1) 0 2 z) ∂(stdWalkMeasure 2) ≤
        ENNReal.ofReal 256 := by
  refine ⟨?_, ?_⟩
  · have h := green_supremum_eq (m := (3 : ℝ)) (by norm_num)
    norm_num at h; exact h
  · have h := discrete_green_potential_le (m := (3 : ℝ)) (by norm_num) 2 0
    norm_num at h; exact h

end BallotBessel.ProbEngine
