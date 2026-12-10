/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart2F

/-!
# Track 3B — Continuous & Discrete `HarperMeasureModel` Constructors (`T3B_HarperDecompPart3`)

Provides the elementary integral/cutoff helpers, the continuous `L²([T₀, 2 T₀])` and discrete
RH zero-sum constructors `HarperMeasureModel.ofContinuous` and `HarperMeasureModel.ofDiscrete`,
and the universal threshold `harperT0Min > exp(exp 2)` (independent of `k`, `c`, `δ_gap`, `M`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Elementary Integral & Cutoff Helpers -/

/-- Bochner integral monotonicity for any nonnegative function `f` bounded pointwise by an integrable `g`
(requires ZERO measurability/integrability hypotheses on `f`, using `integral_undef` if non-integrable!). -/
lemma setIntegral_le_of_nonneg_of_le {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℝ}
    (hf_nn : ∀ t ∈ s, 0 ≤ f t) (hfg : ∀ t ∈ s, f t ≤ g t) (hg_int : IntegrableOn g s) :
    ∫ t in s, f t ≤ ∫ t in s, g t := by
  by_cases hfi : IntegrableOn f s
  · exact setIntegral_mono_on hfi hg_int hs hfg
  · rw [integral_undef hfi]
    exact setIntegral_nonneg hs fun t ht => (hf_nn t ht).trans (hfg t ht)

lemma lambda_unit_pos : 0 < lambda_unit := by
  unfold lambda_unit
  have hφ : 1 < Real.goldenRatio := by
    have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    have h5 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  linarith [Real.log_pos hφ]

lemma lambda_unit_lt_one : lambda_unit < 1 := by
  unfold lambda_unit
  have hφ : Real.goldenRatio < Real.exp (1 / 2) := by
    have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    have h5 : Real.sqrt 5 < 2.24 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have he : (1.64 : ℝ) < Real.exp (1 / 2) := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    linarith
  have hφ_pos : 0 < Real.goldenRatio := by
    have : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl; positivity
  have : Real.log Real.goldenRatio < 1 / 2 := by
    calc Real.log Real.goldenRatio < Real.log (Real.exp (1 / 2)) := Real.log_lt_log hφ_pos hφ
      _ = 1 / 2 := Real.log_exp _
  linarith

lemma lambda_unit_div_log_four_le_one : lambda_unit / Real.log 4 ≤ 1 := by
  have hlog4 : 1 < Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_gt_d9]
  exact (div_le_one (by linarith)).mpr (by linarith [lambda_unit_lt_one])

lemma exp_exp_two_gt_four : (4 : ℝ) < Real.exp (Real.exp 2) := by
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (4 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
  linarith [Real.add_one_le_exp (Real.exp 2)]

lemma exp_two_le_exp_exp_two : Real.exp 2 ≤ Real.exp (Real.exp 2) :=
  Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])

/-- Clean `log (t / (2π)) ≤ log T₀` for `T₀ ≤ t ≤ 2 T₀` (`T₀ > exp(exp 2)`). -/
lemma log_t_div_two_pi_le_log {T₀ t : ℝ} (hT : Real.exp (Real.exp 2) < T₀) (ht1 : T₀ ≤ t) (ht2 : t ≤ 2 * T₀) :
    Real.log (t / (2 * Real.pi)) ≤ Real.log T₀ := by
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  refine Real.log_le_log (div_pos (by linarith) (by positivity)) ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three]

/-! ## 2. Continuous & Discrete `HarperMeasureModel` Constructors -/

/-- Continuous `L²([T₀, 2 T₀])` instantiation of `HarperMeasureModel`. -/
def HarperMeasureModel.ofContinuous {k C_sl C_maj T₀ : ℝ}
    (hk : 0 < k) (hL : HarperLargeT k C_sl C_maj T₀)
    {C_mv : ℝ} (hCmv : 0 < C_mv)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X →
      ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (T₀ + C_mv * (X : ℝ)) * dirichletPolyDiag X a) :
    HarperMeasureModel k C_sl T₀ :=
  HarperMeasureModel.ofUnweighted hk hL
    (fun f => ∫ t in Set.Icc T₀ (2 * T₀), f t)
    T₀ (1 + C_mv) (lt_trans (Real.exp_pos _) hL.hT_ee1) (by positivity)
    (fun f _ hfn => setIntegral_nonneg measurableSet_Icc fun t _ => hfn t)
    (fun f g hf hg hfg => setIntegral_mono_on hf.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc
      measurableSet_Icc fun t _ => hfg t)
    (fun f g hf hg => (integral_add hf.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc).le)
    (fun c f _ _ => (integral_const_mul c f).le)
    (fun f g hf hg hfn hgn =>
      Foundations.LibANTGL1.integral_mul_le_sqrt_mul_sqrt measurableSet_Icc
        (fun t _ => hfn t) (fun t _ => hgn t)
        (hf.pow 2).continuousOn.integrableOn_Icc (hg.pow 2).continuousOn.integrableOn_Icc
        (hf.mul hg).continuousOn.integrableOn_Icc)
    (fun X a hX hXlen _ _ => by
      have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1), hL.hT_ee1]
      have hX_le_T : (X : ℝ) ≤ T₀ := hXlen.trans (by
        calc T₀ ^ (3 / 20 : ℝ) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
          _ = T₀ := Real.rpow_one T₀)
      refine (hmv X a (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (dirichletPolyDiag_nonneg X a))
      nlinarith)

/-- Discrete RH zero-sum instantiation of `HarperMeasureModel` on `Zeta23.zerosIn T₀ (2 * T₀)`. -/
def HarperMeasureModel.ofDiscrete {k C_sl C_maj T₀ : ℝ}
    (hk : 0 < k) (hL : HarperLargeT k C_sl C_maj T₀) (hRH : RiemannHypothesis)
    {C_d : ℝ} (hCd : 0 < C_d)
    (hdisc : ∀ (X : ℕ) (a : ℕ → ℂ), 2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 ≤ T₀ →
      (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) → a n = 0) →
      (∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
        ‖a (p ^ r * n)‖ ≤ (2 * k) ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
      ∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_d * (1 + 2 * k + (2 * k) ^ 2 * Real.exp ((2 * k) / 2)) * T₀ * Real.log T₀ * dirichletPolyDiag X a) :
    HarperMeasureModel k C_sl T₀ :=
  HarperMeasureModel.ofUnweighted hk hL
    (fun f => ∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset, (Zeta23.zeroMult ρ : ℝ) * f ρ.im)
    (T₀ * Real.log T₀) (C_d * (1 + 2 * k + (2 * k) ^ 2 * Real.exp ((2 * k) / 2)))
    (mul_pos (lt_trans (Real.exp_pos _) hL.hT_ee1) (Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hL.hT_ee1)))
    (by positivity)
    (fun f _ hfn => Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (hfn ρ.im))
    (fun f g _ _ hfg => Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hfg ρ.im) (Nat.cast_nonneg _))
    (fun f g _ _ => (by
      have h : ∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset, (Zeta23.zeroMult ρ : ℝ) * (f ρ.im + g ρ.im) =
          (∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset, (Zeta23.zeroMult ρ : ℝ) * f ρ.im) +
          (∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset, (Zeta23.zeroMult ρ : ℝ) * g ρ.im) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
      exact h.le))
    (fun c f _ _ => (by
      have h : ∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset, (Zeta23.zeroMult ρ : ℝ) * (c * f ρ.im) =
          c * ∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset, (Zeta23.zeroMult ρ : ℝ) * f ρ.im := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      exact h.le))
    (fun f g _ _ hfn hgn => by
      set S := (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun ρ => Real.sqrt (Zeta23.zeroMult ρ : ℝ) * f ρ.im)
        (fun ρ => Real.sqrt (Zeta23.zeroMult ρ : ℝ) * g ρ.im)
      have hL_eq : ∑ ρ ∈ S, (Real.sqrt (Zeta23.zeroMult ρ : ℝ) * f ρ.im) *
          (Real.sqrt (Zeta23.zeroMult ρ : ℝ) * g ρ.im) =
          ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (f ρ.im * g ρ.im) :=
        Finset.sum_congr rfl fun ρ _ => by
          calc (Real.sqrt (Zeta23.zeroMult ρ : ℝ) * f ρ.im) * (Real.sqrt (Zeta23.zeroMult ρ : ℝ) * g ρ.im)
              = (Real.sqrt (Zeta23.zeroMult ρ : ℝ) * Real.sqrt (Zeta23.zeroMult ρ : ℝ)) * (f ρ.im * g ρ.im) := by ring
            _ = (Zeta23.zeroMult ρ : ℝ) * (f ρ.im * g ρ.im) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have hR1 : ∑ ρ ∈ S, (Real.sqrt (Zeta23.zeroMult ρ : ℝ) * f ρ.im) ^ 2 =
          ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (f ρ.im) ^ 2 :=
        Finset.sum_congr rfl fun ρ _ => by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hR2 : ∑ ρ ∈ S, (Real.sqrt (Zeta23.zeroMult ρ : ℝ) * g ρ.im) ^ 2 =
          ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (g ρ.im) ^ 2 :=
        Finset.sum_congr rfl fun ρ _ => by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hL_eq, hR1, hR2] at hcs
      have hnn : 0 ≤ ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (f ρ.im * g ρ.im) :=
        Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hfn ρ.im) (hgn ρ.im))
      have hsq1 : 0 ≤ ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (f ρ.im) ^ 2 :=
        Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      calc ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (f ρ.im * g ρ.im)
          = Real.sqrt ((∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (f ρ.im * g ρ.im)) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt ((∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (f ρ.im) ^ 2) *
              (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (g ρ.im) ^ 2)) := Real.sqrt_le_sqrt hcs
        _ = Real.sqrt (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (f ρ.im) ^ 2) *
              Real.sqrt (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (g ρ.im) ^ 2) := Real.sqrt_mul hsq1 _)
    (fun X a hX hXlen hsm hrec => by
      have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hL.hT_ee1
      have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1), hL.hT_ee1]
      have hX_bfm : (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 ≤ T₀ := by
        have hXT : (X : ℝ) * T₀ ≤ T₀ ^ (2 : ℝ) := by
          have hXT1 : (X : ℝ) ≤ T₀ := hXlen.trans (by
            calc T₀ ^ (3 / 20 : ℝ) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
              _ = T₀ := Real.rpow_one T₀)
          rw [Real.rpow_two, sq]
          exact mul_le_mul_of_nonneg_right hXT1 hT_pos.le
        have hlog_le : Real.log ((X : ℝ) * T₀) ≤ Real.log (T₀ ^ (2 : ℝ)) :=
          Real.log_le_log (mul_pos (by exact_mod_cast (by omega : 0 < X)) hT_pos) hXT
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
        have hlog_nn : 0 ≤ Real.log ((X : ℝ) * T₀) := Real.log_nonneg (by nlinarith)
        calc (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2
            ≤ T₀ ^ (3 / 20 : ℝ) * (Real.log (T₀ ^ (2 : ℝ))) ^ 2 :=
              mul_le_mul hXlen (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _) (Real.rpow_nonneg hT_pos.le _)
          _ ≤ T₀ := hL.hX_bfm
      have heq : ∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ 2 =
          ∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 :=
        Finset.sum_congr rfl fun ρ hρ => by
          have hmem := (Zeta23.zerosIn_finite T₀ (2 * T₀)).mem_toFinset.mp hρ
          have hre : ρ.re = 1 / 2 := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hmem.1
          have hρeq : (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ := by
            apply Complex.ext <;> simp [hre]
          rw [hρeq]
      rw [heq]
      refine (hdisc X a hX hX_bfm hsm hrec).trans_eq ?_
      ring)

/-! ## 3. Universal Threshold `harperT0Min` -/

/-- Universal threshold `harperT0Min > exp(exp 2)` (independent of `k`, `c`, `δ_gap`, `M`) above
which both `disc_harper_moment_bound` and `Zeta23.RvM.riemannVonMangoldt` are effective. -/
def harperT0Min : ℝ :=
  max (Real.exp (Real.exp 2) + 1)
    (max (Classical.choose (Classical.choose_spec disc_harper_moment_bound))
         (Classical.choose (Classical.choose_spec (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts).main)))

lemma harperT0Min_gt_ee2 : Real.exp (Real.exp 2) < harperT0Min :=
  lt_of_lt_of_le (by linarith) (le_max_left _ _)

lemma harperT0Min_gt_ee1 : Real.exp (Real.exp 1) < harperT0Min :=
  lt_trans (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num))) harperT0Min_gt_ee2

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `lambda_unit ∈ (0, 1)` and `harperT0Min > exp(exp 2)`. -/
example : 0 < lambda_unit ∧ lambda_unit < 1 ∧ Real.exp (Real.exp 2) < harperT0Min :=
  ⟨lambda_unit_pos, lambda_unit_lt_one, harperT0Min_gt_ee2⟩

end HardGapBarrier1.HarperComb
