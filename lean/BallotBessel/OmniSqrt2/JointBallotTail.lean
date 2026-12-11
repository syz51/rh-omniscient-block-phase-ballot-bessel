/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.JointBallotFullWidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Full-Width Gaussian Walk Tail & Sharp `a > 1/√2` Threshold

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
summation of `JointBallotFullWidth.discrete_full_width_binned_L2_sum` over all unit height bins
`y = y₀ + n` (`n : ℕ`):
1. `gaussian_walk_tail_full_width_bound`: for EVERY `K ≥ 10 ^ 7` and `y₀ ≥ √(2 K)`:
   `∑_{k_*=1}^K e^{k_*} E[1_{firstMaxAt 1 z k_* ∧ y₀ ≤ Y_{k_*}} (∑_{j=0}^K e^{Y_j})²] ≤ 2^71 * (√K exp(-y₀² / K) + 1 / K)`;
2. `gaussian_walk_tail_full_width_tendsto_zero`: at `y₀(K) = a √(K log K)`, the upper bound tends
   to `0` as `K → ∞` for EVERY `a > 1 / √2`, wired directly to `B22BallotBesselKhas.ballot_rpow_tendsto_zero_iff`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal
open Real MeasureTheory Set Filter ProbabilityTheory
open BallotBessel.ProbEngine

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Integral Comparison Helpers for Discrete Tail Sums -/

private lemma antitoneOn_mul_exp_neg_sq_div {K : ℝ} (hK : 0 < K) :
    AntitoneOn (fun y : ℝ => y * Real.exp (-y ^ 2 / K)) (Ici (Real.sqrt K)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (by fun_prop) (by fun_prop) fun y hy => ?_
  have hy_ge : Real.sqrt K ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
  have hderiv : HasDerivAt (fun t : ℝ => t * Real.exp (-t ^ 2 / K))
      ((1 - 2 * y ^ 2 / K) * Real.exp (-y ^ 2 / K)) y := by
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / K) (-2 * y / K) y := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      exact (hp.neg.div_const K).congr_deriv (by ring)
    exact ((hasDerivAt_id y).mul h1.exp).congr_deriv (by dsimp only [id]; ring)
  rw [hderiv.deriv]
  have hy2 : K ≤ y ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg K) hy_ge 2; rwa [Real.sq_sqrt hK.le] at this
  have hfrac : 1 ≤ y ^ 2 / K := (one_le_div hK).mpr hy2
  have h2 : 2 * y ^ 2 / K = 2 * (y ^ 2 / K) := by ring
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le

private lemma tsum_mul_exp_neg_sq_div_le {K y₀ : ℝ} (hK : 0 < K) (hy₀ : Real.sqrt K ≤ y₀) :
    ∑' n : ℕ, ENNReal.ofReal ((y₀ + (n : ℝ)) * Real.exp (-(y₀ + (n : ℝ)) ^ 2 / K)) ≤
      ENNReal.ofReal (y₀ * Real.exp (-y₀ ^ 2 / K) + (K / 2) * Real.exp (-y₀ ^ 2 / K)) := by
  have hanti := antitoneOn_mul_exp_neg_sq_div hK
  have hint_all : IntegrableOn (fun y : ℝ => y * Real.exp (-y ^ 2 / K)) (Ioi y₀) := by
    have hdom := MultiscaleBulk.Obstructions.integrable_abs_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / K by positivity)
    refine hdom.integrableOn.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -y ^ 2 / K = -(1 / K) * y ^ 2 by ring]
  have hstep : ∀ n : ℕ,
      (y₀ + ((n + 1 : ℕ) : ℝ)) * Real.exp (-(y₀ + ((n + 1 : ℕ) : ℝ)) ^ 2 / K) ≤
        ∫ y in Ioc (y₀ + (n : ℝ)) (y₀ + ((n + 1 : ℕ) : ℝ)), y * Real.exp (-y ^ 2 / K) := fun n => by
    have hpt : ∀ y ∈ Ioc (y₀ + (n : ℝ)) (y₀ + ((n + 1 : ℕ) : ℝ)),
        (y₀ + ((n + 1 : ℕ) : ℝ)) * Real.exp (-(y₀ + ((n + 1 : ℕ) : ℝ)) ^ 2 / K) ≤ y * Real.exp (-y ^ 2 / K) :=
      fun y hy => hanti (Set.mem_Ici.mpr (by linarith [hy₀, hy.1, Nat.cast_nonneg (α := ℝ) n]))
        (Set.mem_Ici.mpr (by push_cast; linarith [hy₀, Nat.cast_nonneg (α := ℝ) n])) hy.2
    have hsub : Ioc (y₀ + (n : ℝ)) (y₀ + ((n + 1 : ℕ) : ℝ)) ⊆ Ioi y₀ :=
      fun y hy => lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) n]) hy.1
    have hm := setIntegral_mono_on (integrableOn_const (by simp)) (hint_all.mono_set hsub)
      measurableSet_Ioc hpt
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      show y₀ + ((n + 1 : ℕ) : ℝ) - (y₀ + (n : ℝ)) = 1 by push_cast; ring,
      ENNReal.toReal_ofReal zero_le_one, one_smul] at hm
    exact hm
  have hpart : ∀ N : ℕ,
      ∑ n ∈ Finset.range (N + 1), (y₀ + (n : ℝ)) * Real.exp (-(y₀ + (n : ℝ)) ^ 2 / K) ≤
        y₀ * Real.exp (-y₀ ^ 2 / K) + (K / 2) * Real.exp (-y₀ ^ 2 / K) := fun N => by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero]
    rw [add_comm]
    refine add_le_add le_rfl ?_
    have hsum_int : ∑ n ∈ Finset.range N,
          ∫ y in Ioc (y₀ + (n : ℝ)) (y₀ + ((n + 1 : ℕ) : ℝ)), y * Real.exp (-y ^ 2 / K) =
        ∫ y in Ioc y₀ (y₀ + (N : ℝ)), y * Real.exp (-y ^ 2 / K) := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hdisj : Disjoint (Ioc y₀ (y₀ + (m : ℝ))) (Ioc (y₀ + (m : ℝ)) (y₀ + ((m + 1 : ℕ) : ℝ))) :=
          Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
        have hunion : Ioc y₀ (y₀ + (m : ℝ)) ∪ Ioc (y₀ + (m : ℝ)) (y₀ + ((m + 1 : ℕ) : ℝ)) =
            Ioc y₀ (y₀ + ((m + 1 : ℕ) : ℝ)) :=
          Ioc_union_Ioc_eq_Ioc (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by push_cast; linarith)
        rw [← setIntegral_union hdisj measurableSet_Ioc
          (hint_all.mono_set fun x hx => hx.1)
          (hint_all.mono_set fun x hx => lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) m]) hx.1), hunion]
    calc ∑ n ∈ Finset.range N, (y₀ + ((n + 1 : ℕ) : ℝ)) * Real.exp (-(y₀ + ((n + 1 : ℕ) : ℝ)) ^ 2 / K)
        ≤ ∑ n ∈ Finset.range N, ∫ y in Ioc (y₀ + (n : ℝ)) (y₀ + ((n + 1 : ℕ) : ℝ)), y * Real.exp (-y ^ 2 / K) :=
          Finset.sum_le_sum fun n _ => hstep n
      _ = ∫ y in Ioc y₀ (y₀ + (N : ℝ)), y * Real.exp (-y ^ 2 / K) := hsum_int
      _ ≤ ∫ y in Ioi y₀, y * Real.exp (-y ^ 2 / K) := by
          refine setIntegral_mono_set hint_all ?_ (Filter.Eventually.of_forall fun y hy => hy.1)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          exact mul_nonneg (le_trans (le_trans (Real.sqrt_nonneg K) hy₀) (le_of_lt hy)) (Real.exp_pos _).le
      _ = (K / 2) * Real.exp (-y₀ ^ 2 / K) := integral_mul_exp_neg_sq_div hK
  refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (le_trans (Real.sqrt_nonneg K) (by linarith [Nat.cast_nonneg (α := ℝ) n])) (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  cases M with
  | zero =>
    have hy₀_nn : 0 ≤ y₀ := le_trans (Real.sqrt_nonneg K) hy₀
    simp; positivity
  | succ N => exact hpart N

private lemma extreme_tail_bin_bound {K : ℕ} (hK : 10 ^ 7 ≤ K) {y : ℝ}
    (hy_ge : 2 * Real.sqrt ((K : ℝ) * Real.log (K : ℝ)) ≤ y) :
    ∑ kStar ∈ Finset.Icc 1 K,
      ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure K) ≤
      ENNReal.ofReal (10000 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (2 * (K : ℝ)))) := by
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogK_ge2 : 2 ≤ Real.log (K : ℝ) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) (by
      have hK_r : (10 ^ 7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have he2 : Real.exp 2 ≤ 9 := by
        calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
          _ = 9 := by norm_num
      linarith)
  have hy_lo : Real.sqrt (2 * (K : ℝ)) ≤ y :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans ((le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)).trans hy_ge)
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hy_lo
  have hstep : ∀ kStar ∈ Finset.Icc 1 K,
      ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure K) ≤
      ENNReal.ofReal (((K : ℝ) + 1) ^ 2 * Real.exp (2 * y + 2)) *
        (ENNReal.ofReal (Real.exp (kStar : ℝ)) *
          stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}) := fun kStar hk => by
    have hkK : kStar ≤ K := (Finset.mem_Icc.mp hk).2
    set E : Set (Fin K → ℝ) := {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)}
    have hE_meas : MeasurableSet E := by
      have h1 : MeasurableSet {z : Fin K → ℝ | ∀ j < kStar, driftedWalk 1 z j < driftedWalk 1 z kStar} := by
        have : {z : Fin K → ℝ | ∀ j < kStar, driftedWalk 1 z j < driftedWalk 1 z kStar} =
            ⋂ j ∈ Finset.range kStar, {z | driftedWalk 1 z j < driftedWalk 1 z kStar} := by ext z; simp
        rw [this]; exact Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)
      have h2 : MeasurableSet {z : Fin K → ℝ | ∀ j, kStar ≤ j → j ≤ K → driftedWalk 1 z j ≤ driftedWalk 1 z kStar} := by
        have : {z : Fin K → ℝ | ∀ j, kStar ≤ j → j ≤ K → driftedWalk 1 z j ≤ driftedWalk 1 z kStar} =
            ⋂ j ∈ Finset.Icc kStar K, {z | driftedWalk 1 z j ≤ driftedWalk 1 z kStar} := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc]; exact ⟨fun h j hj => h j hj.1 hj.2, fun h j h1 h2 => h j ⟨h1, h2⟩⟩
        rw [this]; exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)
      exact (h1.inter h2).inter (measurableSet_Ico.preimage (measurable_driftedWalk 1 kStar))
    have hpt : ∀ z : Fin K → ℝ,
        E.indicator (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z ≤
          E.indicator (fun _ => ENNReal.ofReal (((K : ℝ) + 1) ^ 2 * Real.exp (2 * y + 2))) z := fun z => by
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
        apply ENNReal.ofReal_le_ofReal
        have hsum : ∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j) ≤ ((K : ℝ) + 1) * Real.exp (y + 1) := by
          calc ∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)
              ≤ ∑ _j ∈ Finset.range (K + 1), Real.exp (y + 1) := Finset.sum_le_sum fun j hj => by
                apply Real.exp_le_exp.mpr
                have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have hle_max : driftedWalk 1 z j ≤ driftedWalk 1 z kStar := by
                  by_cases hlt : j < kStar
                  · exact (hz.1.1 j hlt).le
                  · exact hz.1.2 j (by omega) hjK
                linarith [hz.2.2]
            _ = ((K : ℝ) + 1) * Real.exp (y + 1) := by simp
        have hsq : (((K : ℝ) + 1) * Real.exp (y + 1)) ^ 2 = ((K : ℝ) + 1) ^ 2 * Real.exp (2 * y + 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast; congr 1; congr 1; ring
        rw [← hsq]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hsum 2
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
    calc ENNReal.ofReal (Real.exp (kStar : ℝ)) * ∫⁻ z, E.indicator _ z ∂(stdWalkMeasure K)
        ≤ ENNReal.ofReal (Real.exp (kStar : ℝ)) * ∫⁻ z, E.indicator (fun _ => ENNReal.ofReal (((K : ℝ) + 1) ^ 2 * Real.exp (2 * y + 2))) z ∂(stdWalkMeasure K) :=
          mul_le_mul_of_nonneg_left (lintegral_mono hpt) bot_le
      _ = ENNReal.ofReal (Real.exp (kStar : ℝ)) * (ENNReal.ofReal (((K : ℝ) + 1) ^ 2 * Real.exp (2 * y + 2)) * stdWalkMeasure K E) := by
          rw [lintegral_indicator_const hE_meas]
      _ = _ := by ring
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (discrete_ballot_max_density_sum hK1 hy_lo) bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hy2_ge : 4 * (K : ℝ) * Real.log (K : ℝ) ≤ y ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hy_ge 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h; linarith
  have hkill : ((K : ℝ) + 1) ^ 2 * Real.exp (-y ^ 2 / (2 * (K : ℝ))) ≤ 4 := by
    have hexp : Real.exp (-y ^ 2 / (2 * (K : ℝ))) ≤ (K : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hK_pos]
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ (by positivity)] at *
      have : 2 * Real.log (K : ℝ) ≤ y ^ 2 / (2 * (K : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have hK1_le : ((K : ℝ) + 1) ^ 2 ≤ 4 * (K : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      nlinarith
    calc ((K : ℝ) + 1) ^ 2 * Real.exp (-y ^ 2 / (2 * (K : ℝ)))
        ≤ (4 * (K : ℝ) ^ 2) * (K : ℝ) ^ (-(2 : ℝ)) :=
          mul_le_mul hK1_le hexp (Real.exp_pos _).le (by positivity)
      _ = 4 := by
          rw [mul_assoc, ← Real.rpow_natCast _ 2, ← Real.rpow_add hK_pos]; norm_num
  have hcan : Real.exp (2 * y + 2) * Real.exp (-2 * y - y ^ 2 / (K : ℝ)) =
      Real.exp 2 * Real.exp (-y ^ 2 / (2 * (K : ℝ))) * Real.exp (-y ^ 2 / (2 * (K : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he2 : Real.exp 2 ≤ 9 := by
    calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
      _ = 9 := by norm_num
  have hrat : Real.sqrt (K : ℝ) / y ≤ y / Real.sqrt (K : ℝ) := by
    rw [div_le_div_iff₀ hy_pos (Real.sqrt_pos.mpr hK_pos)]
    have hsq : 2 * (K : ℝ) ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy_lo 2; rwa [Real.sq_sqrt (by positivity)] at this
    rw [Real.mul_self_sqrt hK_pos.le]; linarith
  calc ((K : ℝ) + 1) ^ 2 * Real.exp (2 * y + 2) * (256 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ)))
      = 256 * ((K : ℝ) + 1) ^ 2 * (Real.sqrt (K : ℝ) / y) *
          (Real.exp (2 * y + 2) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))) := by ring
    _ = 256 * Real.exp 2 * (((K : ℝ) + 1) ^ 2 * Real.exp (-y ^ 2 / (2 * (K : ℝ)))) *
          (Real.sqrt (K : ℝ) / y) * Real.exp (-y ^ 2 / (2 * (K : ℝ))) := by rw [hcan]; ring
    _ ≤ 256 * 9 * 4 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (2 * (K : ℝ))) := by gcongr
    _ ≤ 10000 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (2 * (K : ℝ))) := by
        have hnn : 0 ≤ (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (2 * (K : ℝ))) := by positivity
        calc 256 * 9 * 4 * (y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (2 * (K : ℝ)))
            = (256 * 9 * 4 : ℝ) * ((y / Real.sqrt (K : ℝ)) * Real.exp (-y ^ 2 / (2 * (K : ℝ)))) := by ring
          _ ≤ 10000 * _ := mul_le_mul_of_nonneg_right (by norm_num) hnn
          _ = _ := by ring

/-! ## 2. Headline Full-Width Tail Bound & Sharp `a > 1 / √2` Closure -/

/-- **Full-Width Gaussian Walk Tail Bound (`gaussian_walk_tail_full_width_bound`):**
For EVERY `K ≥ 10 ^ 7` and `y₀ ≥ √(2 K)`:
`∑_{k_*=1}^K e^{k_*} E[1_{firstMaxAt 1 z k_* ∧ y₀ ≤ Y_{k_*}} (∑_{j=0}^K e^{Y_j})²] ≤ 2^71 * (√K exp(-y₀² / K) + 1 / K)`. -/
theorem gaussian_walk_tail_full_width_bound {K : ℕ} (hK : 10 ^ 7 ≤ K) {y₀ : ℝ}
    (hy₀ : Real.sqrt (2 * (K : ℝ)) ≤ y₀) :
    ∑ kStar ∈ Finset.Icc 1 K,
      ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧ y₀ ≤ driftedWalk 1 z kStar}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure K) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 71 * (Real.sqrt (K : ℝ) * Real.exp (-y₀ ^ 2 / (K : ℝ)) + 1 / (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hcov : ∀ kStar ∈ Finset.Icc 1 K,
      ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧ y₀ ≤ driftedWalk 1 z kStar}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure K) ≤
      ∑' n : ℕ, ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧
          driftedWalk 1 z kStar ∈ Ico (y₀ + (n : ℝ)) (y₀ + (n : ℝ) + 1)}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure K) := fun kStar _ => by
    have hpt : ∀ z : Fin K → ℝ,
        ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧ y₀ ≤ driftedWalk 1 z kStar}).indicator
            (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z ≤
          ∑' n : ℕ, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧
            driftedWalk 1 z kStar ∈ Ico (y₀ + (n : ℝ)) (y₀ + (n : ℝ) + 1)}).indicator
            (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z := fun z => by
      by_cases hz : firstMaxAt 1 z kStar ∧ y₀ ≤ driftedWalk 1 z kStar
      · rw [Set.indicator_of_mem hz]
        set n : ℕ := ⌊driftedWalk 1 z kStar - y₀⌋₊
        have hmem : driftedWalk 1 z kStar ∈ Ico (y₀ + (n : ℝ)) (y₀ + (n : ℝ) + 1) := by
          have h1 := Nat.floor_le (sub_nonneg.mpr hz.2)
          have h2 := Nat.lt_floor_add_one (driftedWalk 1 z kStar - y₀)
          exact ⟨by linarith, by linarith⟩
        refine le_trans ?_ (le_tsum (f := fun m : ℕ =>
          ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧
            driftedWalk 1 z kStar ∈ Ico (y₀ + (m : ℝ)) (y₀ + (m : ℝ) + 1)}).indicator
            (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z) n)
        have hmem_set : z ∈ {z : Fin K → ℝ | firstMaxAt 1 z kStar ∧
            driftedWalk 1 z kStar ∈ Ico (y₀ + (n : ℝ)) (y₀ + (n : ℝ) + 1)} := ⟨hz.1, hmem⟩
        rw [Set.indicator_of_mem hmem_set]
      · rw [Set.indicator_of_notMem hz]; exact bot_le
    refine (lintegral_mono hpt).trans_eq ?_
    exact lintegral_tsum fun n => (by
      have hE : MeasurableSet {z : Fin K → ℝ | firstMaxAt 1 z kStar ∧
          driftedWalk 1 z kStar ∈ Ico (y₀ + (n : ℝ)) (y₀ + (n : ℝ) + 1)} := by
        have h1 : MeasurableSet {z : Fin K → ℝ | ∀ j < kStar, driftedWalk 1 z j < driftedWalk 1 z kStar} := by
          have : {z : Fin K → ℝ | ∀ j < kStar, driftedWalk 1 z j < driftedWalk 1 z kStar} =
              ⋂ j ∈ Finset.range kStar, {z | driftedWalk 1 z j < driftedWalk 1 z kStar} := by ext z; simp
          rw [this]; exact Finset.measurableSet_biInter _ fun j _ => measurableSet_lt (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)
        have h2 : MeasurableSet {z : Fin K → ℝ | ∀ j, kStar ≤ j → j ≤ K → driftedWalk 1 z j ≤ driftedWalk 1 z kStar} := by
          have : {z : Fin K → ℝ | ∀ j, kStar ≤ j → j ≤ K → driftedWalk 1 z j ≤ driftedWalk 1 z kStar} =
              ⋂ j ∈ Finset.Icc kStar K, {z | driftedWalk 1 z j ≤ driftedWalk 1 z kStar} := by
            ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc]; exact ⟨fun h j hj => h j hj.1 hj.2, fun h j h1 h2 => h j ⟨h1, h2⟩⟩
          rw [this]; exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (measurable_driftedWalk 1 j) (measurable_driftedWalk 1 kStar)
        exact (h1.inter h2).inter (measurableSet_Ico.preimage (measurable_driftedWalk 1 kStar))
      exact ((ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun j _ =>
        Real.measurable_exp.comp (measurable_driftedWalk 1 j)).pow_const 2)).indicator hE).aemeasurable)
  -- Swap finite `kStar` sum and `tsum` over `n : ℕ`
  have hswap : ∑ kStar ∈ Finset.Icc 1 K,
        ENNReal.ofReal (Real.exp (kStar : ℝ)) *
          ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧ y₀ ≤ driftedWalk 1 z kStar}).indicator
            (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
          ∂(stdWalkMeasure K) ≤
      ∑' n : ℕ, ∑ kStar ∈ Finset.Icc 1 K,
        ENNReal.ofReal (Real.exp (kStar : ℝ)) *
          ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧
            driftedWalk 1 z kStar ∈ Ico (y₀ + (n : ℝ)) (y₀ + (n : ℝ) + 1)}).indicator
            (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
          ∂(stdWalkMeasure K) := by
    calc _ ≤ ∑ kStar ∈ Finset.Icc 1 K, ENNReal.ofReal (Real.exp (kStar : ℝ)) * ∑' n : ℕ, _ :=
            Finset.sum_le_sum fun kStar hk => mul_le_mul_of_nonneg_left (hcov kStar hk) bot_le
      _ = ∑ kStar ∈ Finset.Icc 1 K, ∑' n : ℕ, ENNReal.ofReal (Real.exp (kStar : ℝ)) * _ :=
            Finset.sum_congr rfl fun _ _ => ENNReal.tsum_mul_left.symm
      _ = _ := by
          have hfin_tsum : ∀ (S : Finset ℕ) (F : ℕ → ℕ → ℝ≥0∞),
              ∑ k ∈ S, ∑' n : ℕ, F k n = ∑' n : ℕ, ∑ k ∈ S, F k n := by
            intro S F
            induction S using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => simp only [Finset.sum_cons, ih, ← tsum_add]
          exact hfin_tsum _ _
  -- Split each `n` into Main (`y₀ + n ≤ 2 √(K log K)`) + Extreme (`y₀ + n > 2 √(K log K)`)
  set Y_hi : ℝ := 2 * Real.sqrt ((K : ℝ) * Real.log (K : ℝ))
  have hYhi_ge : Real.sqrt (2 * (K : ℝ)) ≤ Y_hi := by
    have hlog2 : 2 ≤ Real.log (K : ℝ) := by
      rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) (by
        have hK_r : (10 ^ 7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have he2 : Real.exp 2 ≤ 9 := by
          calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
            _ = 9 := by norm_num
        linarith)
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num))
  have hterm_n : ∀ n : ℕ,
      ∑ kStar ∈ Finset.Icc 1 K, ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar ∧
          driftedWalk 1 z kStar ∈ Ico (y₀ + (n : ℝ)) (y₀ + (n : ℝ) + 1)}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure K) ≤
      (if y₀ + (n : ℝ) ≤ Y_hi then
        ENNReal.ofReal ((2 : ℝ) ^ 68 * ((y₀ + (n : ℝ)) / Real.sqrt (K : ℝ)) * Real.exp (-(y₀ + (n : ℝ)) ^ 2 / (K : ℝ)))
       else 0) +
      (if Y_hi < y₀ + (n : ℝ) then
        ENNReal.ofReal (10000 * ((y₀ + (n : ℝ)) / Real.sqrt (K : ℝ)) * Real.exp (-(y₀ + (n : ℝ)) ^ 2 / (2 * (K : ℝ))))
       else 0) := fun n => by
    by_cases hle : y₀ + (n : ℝ) ≤ Y_hi
    · simp only [hle, not_lt.mpr hle, ↓reduceIte, add_zero]
      exact discrete_full_width_binned_L2_sum hK (le_trans hy₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) hle
    · push Not at hle
      simp only [not_le.mpr hle, hle, ↓reduceIte, zero_add]
      exact extreme_tail_bin_bound hK hle.le
  -- Bound main sum (`≤ 2^68 * 3 * √K * exp(-y₀² / K)`)
  have hmain_sum : ∑' n : ℕ, (if y₀ + (n : ℝ) ≤ Y_hi then
        ENNReal.ofReal ((2 : ℝ) ^ 68 * ((y₀ + (n : ℝ)) / Real.sqrt (K : ℝ)) * Real.exp (-(y₀ + (n : ℝ)) ^ 2 / (K : ℝ)))
       else 0) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 70 * Real.sqrt (K : ℝ) * Real.exp (-y₀ ^ 2 / (K : ℝ))) := by
    by_cases hy0_hi : Y_hi < y₀
    · have hzero : ∀ n : ℕ, ¬ (y₀ + (n : ℝ) ≤ Y_hi) := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [hzero, ↓reduceIte, tsum_zero]; exact bot_le
    · push Not at hy0_hi
      have hterm_le : ∀ n : ℕ, (if y₀ + (n : ℝ) ≤ Y_hi then
            ENNReal.ofReal ((2 : ℝ) ^ 68 * ((y₀ + (n : ℝ)) / Real.sqrt (K : ℝ)) * Real.exp (-(y₀ + (n : ℝ)) ^ 2 / (K : ℝ)))
           else 0) ≤
          ENNReal.ofReal ((2 : ℝ) ^ 68 / Real.sqrt (K : ℝ)) *
            ENNReal.ofReal ((y₀ + (n : ℝ)) * Real.exp (-(y₀ + (n : ℝ)) ^ 2 / (K : ℝ))) := fun n => by
        by_cases h : y₀ + (n : ℝ) ≤ Y_hi
        · simp only [h, ↓reduceIte]
          rw [← ENNReal.ofReal_mul (by positivity)]; apply ENNReal.ofReal_le_ofReal; apply le_of_eq; ring
        · simp only [h, ↓reduceIte]; exact bot_le
      refine (tsum_le_tsum hterm_le).trans ?_
      rw [ENNReal.tsum_mul_left]
      have hy0_rtK : Real.sqrt (K : ℝ) ≤ y₀ := (Real.sqrt_le_sqrt (by linarith)).trans hy₀
      refine (mul_le_mul_of_nonneg_left (tsum_mul_exp_neg_sq_div_le hK_pos hy0_rtK) bot_le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hy0_le_2K : y₀ ≤ 2 * (K : ℝ) := by
        have hlog_le : Real.log (K : ℝ) ≤ (K : ℝ) := Real.log_le_self hK_pos.le
        have hrt : Real.sqrt ((K : ℝ) * Real.log (K : ℝ)) ≤ (K : ℝ) := by
          rw [Real.sqrt_le_left hK_pos.le]; nlinarith
        linarith
      have hdiv : (y₀ + (K : ℝ) / 2) / Real.sqrt (K : ℝ) ≤ 3 * Real.sqrt (K : ℝ) := by
        rw [div_le_iff₀ hrtK_pos]
        have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
        nlinarith
      calc (2 : ℝ) ^ 68 / Real.sqrt (K : ℝ) * (y₀ * Real.exp (-y₀ ^ 2 / (K : ℝ)) + (K : ℝ) / 2 * Real.exp (-y₀ ^ 2 / (K : ℝ)))
          = (2 : ℝ) ^ 68 * ((y₀ + (K : ℝ) / 2) / Real.sqrt (K : ℝ)) * Real.exp (-y₀ ^ 2 / (K : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ 68 * (3 * Real.sqrt (K : ℝ)) * Real.exp (-y₀ ^ 2 / (K : ℝ)) := by gcongr
        _ ≤ (2 : ℝ) ^ 70 * Real.sqrt (K : ℝ) * Real.exp (-y₀ ^ 2 / (K : ℝ)) := by
            have hnn : 0 ≤ Real.sqrt (K : ℝ) * Real.exp (-y₀ ^ 2 / (K : ℝ)) := by positivity
            calc (2 : ℝ) ^ 68 * (3 * Real.sqrt (K : ℝ)) * Real.exp (-y₀ ^ 2 / (K : ℝ))
                = ((2 : ℝ) ^ 68 * 3) * (Real.sqrt (K : ℝ) * Real.exp (-y₀ ^ 2 / (K : ℝ))) := by ring
              _ ≤ (2 : ℝ) ^ 70 * _ := mul_le_mul_of_nonneg_right (by norm_num) hnn
              _ = _ := by ring
  -- Bound extreme tail (`y₀ + n > Y_hi`) by `tsum_mul_exp_neg_sq_div_le (2 * K)` shifted to `y₁ = max y₀ Y_hi`
  have hext_sum : ∑' n : ℕ, (if Y_hi < y₀ + (n : ℝ) then
        ENNReal.ofReal (10000 * ((y₀ + (n : ℝ)) / Real.sqrt (K : ℝ)) * Real.exp (-(y₀ + (n : ℝ)) ^ 2 / (2 * (K : ℝ))))
       else 0) ≤
      ENNReal.ofReal (40000 / (K : ℝ)) := by
    set n₀ : ℕ := if Y_hi < y₀ then 0 else ⌊Y_hi - y₀⌋₊ + 1
    have hn0_ge : Y_hi ≤ y₀ + (n₀ : ℝ) := by
      dsimp only [n₀]; split_ifs with h
      · simp; linarith
      · push Not at h; push_cast; linarith [Nat.lt_floor_add_one (Y_hi - y₀)]
    have hn0_le : ∀ n : ℕ, Y_hi < y₀ + (n : ℝ) → n₀ ≤ n := fun n hn => by
      dsimp only [n₀]; split_ifs with h
      · exact Nat.zero_le n
      · push Not at h
        have hlt : ⌊Y_hi - y₀⌋₊ < n := (Nat.floor_lt (sub_nonneg.mpr h)).mpr (by linarith)
        omega
    have hshift : ∑' n : ℕ, (if Y_hi < y₀ + (n : ℝ) then
          ENNReal.ofReal (10000 * ((y₀ + (n : ℝ)) / Real.sqrt (K : ℝ)) * Real.exp (-(y₀ + (n : ℝ)) ^ 2 / (2 * (K : ℝ))))
         else 0) ≤
        ∑' m : ℕ, ENNReal.ofReal (10000 / Real.sqrt (K : ℝ)) *
          ENNReal.ofReal (((y₀ + (n₀ : ℝ)) + (m : ℝ)) * Real.exp (-((y₀ + (n₀ : ℝ)) + (m : ℝ)) ^ 2 / (2 * (K : ℝ)))) := by
      refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
      have hsub : ∑ n ∈ Finset.range M, (if Y_hi < y₀ + (n : ℝ) then
            ENNReal.ofReal (10000 * ((y₀ + (n : ℝ)) / Real.sqrt (K : ℝ)) * Real.exp (-(y₀ + (n : ℝ)) ^ 2 / (2 * (K : ℝ))))
           else 0) ≤
          ∑ m ∈ Finset.range M, ENNReal.ofReal (10000 / Real.sqrt (K : ℝ)) *
            ENNReal.ofReal (((y₀ + (n₀ : ℝ)) + (m : ℝ)) * Real.exp (-((y₀ + (n₀ : ℝ)) + (m : ℝ)) ^ 2 / (2 * (K : ℝ)))) := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_le_sum_of_subset fun n hn => Finset.mem_Ico.mpr
          ⟨hn0_le n (Finset.mem_filter.mp hn).2, Finset.mem_range.mp (Finset.mem_filter.mp hn).1⟩).trans ?_
        have hbij : ∑ n ∈ Finset.Ico n₀ M,
              ENNReal.ofReal (10000 * ((y₀ + (n : ℝ)) / Real.sqrt (K : ℝ)) * Real.exp (-(y₀ + (n : ℝ)) ^ 2 / (2 * (K : ℝ)))) =
            ∑ m ∈ Finset.range (M - n₀),
              ENNReal.ofReal (10000 / Real.sqrt (K : ℝ)) *
                ENNReal.ofReal (((y₀ + (n₀ : ℝ)) + (m : ℝ)) * Real.exp (-((y₀ + (n₀ : ℝ)) + (m : ℝ)) ^ 2 / (2 * (K : ℝ)))) :=
          Finset.sum_bij (fun n _ => n - n₀)
            (fun n hn => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hn; omega))
            (fun n₁ hn₁ n₂ hn₂ heq => by have := Finset.mem_Ico.mp hn₁; have := Finset.mem_Ico.mp hn₂; omega)
            (fun m hm => ⟨n₀ + m, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩, by omega⟩)
            (fun n hn => by
              have hn' := Finset.mem_Ico.mp hn
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hcast : (n : ℝ) = (n₀ : ℝ) + ((n - n₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : n = n₀ + (n - n₀))
              have hy_eq : y₀ + (n : ℝ) = y₀ + (n₀ : ℝ) + ((n - n₀ : ℕ) : ℝ) := by rw [hcast]; ring
              rw [hy_eq]; ring)
        rw [hbij]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le M n₀))
      exact hsub.trans (sum_le_tsum _)
    refine hshift.trans ?_
    rw [ENNReal.tsum_mul_left]
    set y₁ : ℝ := y₀ + (n₀ : ℝ)
    have hy1_ge : Real.sqrt (2 * (K : ℝ)) ≤ y₁ := hYhi_ge.trans hn0_ge
    refine (mul_le_mul_of_nonneg_left (tsum_mul_exp_neg_sq_div_le (by positivity : 0 < 2 * (K : ℝ)) hy1_ge) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hy1_sq : 4 * (K : ℝ) * Real.log (K : ℝ) ≤ y₁ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hn0_ge 2
      have hYsq : Y_hi ^ 2 = 4 * (K : ℝ) * Real.log (K : ℝ) := by
        dsimp only [Y_hi]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hK_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))))]; ring
      linarith
    have hexp_split : Real.exp (-y₁ ^ 2 / (2 * (K : ℝ))) =
        Real.exp (-y₁ ^ 2 / (4 * (K : ℝ))) * Real.exp (-y₁ ^ 2 / (4 * (K : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hK_inv : Real.exp (-y₁ ^ 2 / (4 * (K : ℝ))) ≤ 1 / (K : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one, Real.rpow_def_of_pos hK_pos]
      apply Real.exp_le_exp.mpr
      have : Real.log (K : ℝ) ≤ y₁ ^ 2 / (4 * (K : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      rw [show -y₁ ^ 2 / (4 * (K : ℝ)) = -(y₁ ^ 2 / (4 * (K : ℝ))) by ring]
      linarith
    have hy1_kill : y₁ * Real.exp (-y₁ ^ 2 / (4 * (K : ℝ))) ≤ 2 * Real.sqrt (K : ℝ) := by
      have hy1_pos : 0 < y₁ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hy1_ge
      have hinv : Real.exp (-y₁ ^ 2 / (4 * (K : ℝ))) ≤ 4 * (K : ℝ) / y₁ ^ 2 := by
        rw [show -y₁ ^ 2 / (4 * (K : ℝ)) = -(y₁ ^ 2 / (4 * (K : ℝ))) by ring]
        rw [Real.exp_neg]
        have hpos : 0 < y₁ ^ 2 / (4 * (K : ℝ)) := by positivity
        exact (inv_anti₀ hpos (by linarith [Real.add_one_le_exp (y₁ ^ 2 / (4 * (K : ℝ)))])).trans (by rw [inv_div])
      calc y₁ * Real.exp (-y₁ ^ 2 / (4 * (K : ℝ)))
          ≤ y₁ * (4 * (K : ℝ) / y₁ ^ 2) := mul_le_mul_of_nonneg_left hinv hy1_pos.le
        _ = 4 * (K : ℝ) / y₁ := by field_simp [hy1_pos.ne']
        _ ≤ 4 * (K : ℝ) / (2 * Real.sqrt (K : ℝ)) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have h1 : 2 * Real.sqrt (K : ℝ) ≤ Y_hi := by
              have hlog1 : 1 ≤ Real.log (K : ℝ) := by
                rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by
                  have : (10 ^ 7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
                  linarith [Real.exp_one_lt_d9])
              dsimp only [Y_hi]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)
            linarith
        _ = 2 * Real.sqrt (K : ℝ) := by
            have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
            field_simp [hrtK_pos.ne']; linarith
    have hK_part : (2 * (K : ℝ) / 2) * Real.exp (-y₁ ^ 2 / (2 * (K : ℝ))) ≤ Real.sqrt (K : ℝ) * (1 / (K : ℝ)) := by
      rw [hexp_split]
      have h1 : (K : ℝ) * Real.exp (-y₁ ^ 2 / (4 * (K : ℝ))) ≤ 1 := by
        calc (K : ℝ) * Real.exp (-y₁ ^ 2 / (4 * (K : ℝ))) ≤ (K : ℝ) * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left hK_inv hK_pos.le
          _ = 1 := by field_simp [hK_pos.ne']
      have hrt_ge1 : 1 ≤ Real.sqrt (K : ℝ) := by rw [Real.le_sqrt zero_le_one hK_pos.le]; exact_mod_cast (by omega : 1 ≤ K)
      calc (2 * (K : ℝ) / 2) * (Real.exp (-y₁ ^ 2 / (4 * (K : ℝ))) * Real.exp (-y₁ ^ 2 / (4 * (K : ℝ))))
          = ((K : ℝ) * Real.exp (-y₁ ^ 2 / (4 * (K : ℝ)))) * Real.exp (-y₁ ^ 2 / (4 * (K : ℝ))) := by ring
        _ ≤ 1 * (1 / (K : ℝ)) := mul_le_mul h1 hK_inv (Real.exp_pos _).le zero_le_one
        _ ≤ Real.sqrt (K : ℝ) * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_right hrt_ge1 (by positivity)
    have hy1_part : y₁ * Real.exp (-y₁ ^ 2 / (2 * (K : ℝ))) ≤ 2 * Real.sqrt (K : ℝ) * (1 / (K : ℝ)) := by
      rw [hexp_split, ← mul_assoc]
      exact mul_le_mul hy1_kill hK_inv (Real.exp_pos _).le (by positivity)
    calc 10000 / Real.sqrt (K : ℝ) * (y₁ * Real.exp (-y₁ ^ 2 / (2 * (K : ℝ))) + 2 * (K : ℝ) / 2 * Real.exp (-y₁ ^ 2 / (2 * (K : ℝ))))
        ≤ 10000 / Real.sqrt (K : ℝ) * (2 * Real.sqrt (K : ℝ) * (1 / (K : ℝ)) + Real.sqrt (K : ℝ) * (1 / (K : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hy1_part hK_part) (by positivity)
      _ = 30000 / (K : ℝ) := by field_simp [hrtK_pos.ne', hK_pos.ne']; ring
      _ ≤ 40000 / (K : ℝ) := div_le_div_of_nonneg_right (by norm_num) hK_pos.le
  -- Combine `hmain_sum` + `hext_sum`
  refine hswap.trans ?_
  refine (tsum_le_tsum hterm_n).trans ?_
  rw [tsum_add]
  refine (add_le_add hmain_sum hext_sum).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hnn1 : 0 ≤ Real.sqrt (K : ℝ) * Real.exp (-y₀ ^ 2 / (K : ℝ)) := by positivity
  have hnn2 : 0 ≤ 1 / (K : ℝ) := by positivity
  have hc1 : (2 : ℝ) ^ 70 ≤ (2 : ℝ) ^ 71 := by norm_num
  have hc2 : (40000 : ℝ) ≤ (2 : ℝ) ^ 71 := by norm_num
  calc (2 : ℝ) ^ 70 * Real.sqrt (K : ℝ) * Real.exp (-y₀ ^ 2 / (K : ℝ)) + 40000 / (K : ℝ)
      = (2 : ℝ) ^ 70 * (Real.sqrt (K : ℝ) * Real.exp (-y₀ ^ 2 / (K : ℝ))) + 40000 * (1 / (K : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ 71 * (Real.sqrt (K : ℝ) * Real.exp (-y₀ ^ 2 / (K : ℝ))) + (2 : ℝ) ^ 71 * (1 / (K : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 hnn1) (mul_le_mul_of_nonneg_right hc2 hnn2)
    _ = (2 : ℝ) ^ 71 * (Real.sqrt (K : ℝ) * Real.exp (-y₀ ^ 2 / (K : ℝ)) + 1 / (K : ℝ)) := by ring

/-- **Sharp `a > 1 / √2` Full-Width Tail Vanishing (`gaussian_walk_tail_full_width_tendsto_zero`):**
For EVERY `a > 1 / √2`, the full-width tail envelope `√K exp(-(a √(K log K))² / K) + 1 / K`
tends to `0` as `K → ∞`, wired directly to `B22BallotBesselKhas.ballot_rpow_tendsto_zero_iff`. -/
theorem gaussian_walk_tail_full_width_tendsto_zero {a : ℝ} (ha : 1 / Real.sqrt 2 < a) :
    Tendsto (fun K : ℕ =>
      Real.sqrt (K : ℝ) * Real.exp (-(a * Real.sqrt ((K : ℝ) * Real.log (K : ℝ))) ^ 2 / (K : ℝ)) +
        1 / (K : ℝ)) atTop (𝓝 0) := by
  have ha_pos : 0 < a := lt_trans (by positivity) ha
  have hrpow : Tendsto (fun x : ℝ => x ^ ((1 / 2 : ℝ) - a ^ 2)) atTop (𝓝 0) :=
    (ballot_rpow_tendsto_zero_iff ha_pos).mpr ha
  have h1 : Tendsto (fun K : ℕ =>
      Real.sqrt (K : ℝ) * Real.exp (-(a * Real.sqrt ((K : ℝ) * Real.log (K : ℝ))) ^ 2 / (K : ℝ)))
      atTop (𝓝 0) := by
    refine (hrpow.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
    simp only [Function.comp_apply]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hK_pos.le hlog_nn),
      show -(a ^ 2 * ((K : ℝ) * Real.log (K : ℝ))) / (K : ℝ) = -a ^ 2 * Real.log (K : ℝ) by
        field_simp [hK_pos.ne'],
      Real.sqrt_eq_rpow, show Real.exp (-a ^ 2 * Real.log (K : ℝ)) = (K : ℝ) ^ (-a ^ 2) by
        rw [Real.rpow_def_of_pos hK_pos]; congr 1; ring,
      ← Real.rpow_add hK_pos, sub_eq_add_neg]
  have h2 : Tendsto (fun K : ℕ => (1 : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  simpa only [add_zero] using h1.add h2

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `JointBallotTail`: exercises `gaussian_walk_tail_full_width_bound`
at `K = 10 ^ 7`, `y₀ = √(2 * 10 ^ 7)` and `gaussian_walk_tail_full_width_tendsto_zero` at `a = 1`. -/
example :
    (∑ kStar ∈ Finset.Icc (1 : ℕ) (10 ^ 7),
      ENNReal.ofReal (Real.exp (kStar : ℝ)) *
        ∫⁻ z, ({z : Fin (10 ^ 7) → ℝ | firstMaxAt 1 z kStar ∧
            Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ)) ≤ driftedWalk 1 z kStar}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (10 ^ 7 + 1), Real.exp (driftedWalk 1 z j)) ^ 2)) z
        ∂(stdWalkMeasure (10 ^ 7)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 71 * (Real.sqrt ((10 ^ 7 : ℕ) : ℝ) *
        Real.exp (-(Real.sqrt (2 * ((10 ^ 7 : ℕ) : ℝ))) ^ 2 / ((10 ^ 7 : ℕ) : ℝ)) + 1 / ((10 ^ 7 : ℕ) : ℝ)))) ∧
    Tendsto (fun K : ℕ =>
      Real.sqrt (K : ℝ) * Real.exp (-((1 : ℝ) * Real.sqrt ((K : ℝ) * Real.log (K : ℝ))) ^ 2 / (K : ℝ)) +
        1 / (K : ℝ)) atTop (𝓝 0) :=
  ⟨gaussian_walk_tail_full_width_bound (K := 10 ^ 7) le_rfl le_rfl,
   gaussian_walk_tail_full_width_tendsto_zero (by rw [div_lt_one (Real.sqrt_pos.mpr two_pos), Real.lt_sqrt zero_le_one]; norm_num)⟩

end BallotBessel.OmniSqrt2
