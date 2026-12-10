/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart1C
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Track 3B — Asymptotic Threshold Existence & Abstract Harper Functional (`T3B_HarperDecompPart2A`)

1. Proves `exists_HarperLargeT`: for every `k > 0`, `C_sl ≥ 1`, `C_maj > 0`, there exists
   `T_thr > exp (exp 2)` such that `HarperLargeT k C_sl C_maj T₀` holds for ALL `T₀ ≥ T_thr`.
2. Defines `HarperMeasureModel k C_sl T₀`, a lightweight abstract interface unified across:
   - Continuous `L²` integrals (`cont_dirichletPolyAt_l2_bound`),
   - Discrete zero sums (`disc_harper_moment_bound`),
   - Comb-weighted `k = 1` integrals (`T3B_PeriodicComb`).
3. Provides `HarperMeasureModel.ofUnweighted` deriving all 4 weighted Harper moment fields from a
   single `2k`-recursion unweighted moment bound (used for both continuous and discrete moments).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset Filter
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Existence of the Asymptotic Threshold `exists_HarperLargeT` -/

/-- Helper: `Real.log x ≤ C * x ^ ε` eventually as `x → ∞` for any `ε > 0` and `C > 0`. -/
lemma eventually_log_le_mul_rpow {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ C * x ^ ε := by
  have hlim := (isLittleO_log_rpow_atTop hε).bound hC
  filter_upwards [hlim, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_of_nonneg (Real.log_nonneg hx1), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  exact hx

/-- Helper: `(Real.log x) ^ K ≤ C * x ^ ε` eventually as `x → ∞` for any `K ≥ 0, ε > 0, C > 0`. -/
lemma eventually_log_rpow_le_mul_rpow {K ε C : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ K ≤ C * x ^ ε := by
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · filter_upwards [eventually_ge_atTop (max 1 (C⁻¹ ^ (1 / ε)))] with x hx
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hxC : C⁻¹ ^ (1 / ε) ≤ x := le_trans (le_max_right _ _) hx
    rw [Real.rpow_zero]
    have hpow : C⁻¹ ≤ x ^ ε := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hC.le) _) hxC hε.le
      rw [← Real.rpow_mul (inv_nonneg.mpr hC.le), one_div_mul_cancel hε.ne', Real.rpow_one] at h
      exact h
    calc (1 : ℝ) = C * C⁻¹ := (mul_inv_cancel₀ hC.ne').symm
      _ ≤ C * x ^ ε := mul_le_mul_of_nonneg_left hpow hC.le
  · have hε' : 0 < ε / K := div_pos hε hK_pos
    have hC' : 0 < C ^ (1 / K) := Real.rpow_pos_of_pos hC _
    filter_upwards [eventually_log_le_mul_rpow hε' hC', eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have h := Real.rpow_le_rpow (Real.log_nonneg hx1) hx hK
    rw [Real.mul_rpow hC'.le (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul hC.le, one_div_mul_cancel hK_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hK_pos.ne'] at h
    exact h

/-- Helper: `∀ᶠ T₀ in atTop, M ≤ Real.log (Real.log T₀)` for any `M : ℝ`. -/
lemma eventually_ge_log_log (M : ℝ) : ∀ᶠ T₀ : ℝ in atTop, M ≤ Real.log (Real.log T₀) := by
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp (max M 1)))] with T₀ hT
  have h1 : Real.exp (max M 1) ≤ Real.log T₀ := by
    rw [← Real.log_exp (Real.exp (max M 1))]; exact Real.log_le_log (Real.exp_pos _) hT
  have h2 : max M 1 ≤ Real.log (Real.log T₀) := by
    rw [← Real.log_exp (max M 1)]; exact Real.log_le_log (Real.exp_pos _) h1
  exact le_trans (le_max_left M 1) h2

/-- Helper: `(Real.log (Real.log T₀)) ^ a ≤ C * Real.log T₀` eventually as `T₀ → ∞` for `a ≥ 0, C > 0`. -/
lemma eventually_ll_pow_le_mul_log {a : ℕ} {C : ℝ} (hC : 0 < C) :
    ∀ᶠ T₀ : ℝ in atTop, (Real.log (Real.log T₀)) ^ a ≤ C * Real.log T₀ := by
  have h := Real.tendsto_log_atTop.eventually
    (eventually_log_rpow_le_mul_rpow (K := (a : ℝ)) (ε := 1) (C := C) (Nat.cast_nonneg a) one_pos hC)
  filter_upwards [h] with T₀ hT
  simpa [Real.rpow_natCast, Real.rpow_one] using hT

/-- **Existence of Asymptotic Threshold `T_thr(k, C_sl, C_maj)`:**
For any `k > 0`, `C_sl ≥ 1`, `C_maj > 0`, there exists `T_thr > exp (exp 2)` such that
`HarperLargeT k C_sl C_maj T₀` holds for all `T₀ ≥ T_thr`. -/
theorem exists_HarperLargeT {k C_sl C_maj : ℝ} (hk : 0 < k) (hCsl : 1 ≤ C_sl) (hCmaj : 0 < C_maj) :
    ∃ T_thr : ℝ, Real.exp (Real.exp 2) < T_thr ∧
      ∀ T₀ : ℝ, T_thr ≤ T₀ → HarperLargeT k C_sl C_maj T₀ := by
  have hbm_pos : 0 < harperBetaMax k C_sl := harperBetaMax_pos hk
  -- Collect each of the 15 conditions as an `∀ᶠ T₀ in atTop` event!
  have e1 : ∀ᶠ T₀ : ℝ in atTop, Real.exp (Real.exp 2) ≤ T₀ := eventually_ge_atTop _
  have e2 : ∀ᶠ T₀ : ℝ in atTop, 1 ≤ harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2 := by
    filter_upwards [eventually_ge_log_log (Real.sqrt (20 / harperBetaMax k C_sl) + 1)] with T₀ hll
    have hsq : 20 / harperBetaMax k C_sl ≤ (Real.log (Real.log T₀)) ^ 2 := by
      have h1 : Real.sqrt (20 / harperBetaMax k C_sl) ≤ Real.log (Real.log T₀) := by linarith
      calc 20 / harperBetaMax k C_sl = (Real.sqrt (20 / harperBetaMax k C_sl)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ (Real.log (Real.log T₀)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have h20 := mul_le_mul_of_nonneg_left hsq hbm_pos.le
    rw [mul_div_cancel₀ _ hbm_pos.ne'] at h20; linarith
  have e3 : ∀ᶠ T₀ : ℝ in atTop, 2 ≤ harperI (harperBetaMax k C_sl) T₀ := by
    filter_upwards [eventually_ge_log_log (Real.sqrt (20 / harperBetaMax k C_sl) + 1)] with T₀ hll
    have hsq : 20 / harperBetaMax k C_sl ≤ (Real.log (Real.log T₀)) ^ 2 := by
      have h1 : Real.sqrt (20 / harperBetaMax k C_sl) ≤ Real.log (Real.log T₀) := by linarith
      calc 20 / harperBetaMax k C_sl = (Real.sqrt (20 / harperBetaMax k C_sl)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ (Real.log (Real.log T₀)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have h20 := mul_le_mul_of_nonneg_left hsq hbm_pos.le
    rw [mul_div_cancel₀ _ hbm_pos.ne'] at h20
    have hge1 : 1 ≤ Real.log (harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2) / Real.log 20 := by
      rw [one_le_div (Real.log_pos (by norm_num))]
      exact Real.log_le_log (by norm_num) h20
    unfold harperI
    have : 1 ≤ Nat.floor (Real.log (harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2) / Real.log 20) :=
      Nat.le_floor (by simpa using hge1)
    omega
  have e4 : ∀ᶠ T₀ : ℝ in atTop, Real.exp 8 ≤ harperCutoff T₀ 0 := by
    filter_upwards [eventually_ll_pow_le_mul_log (a := 2) (C := 1 / 8) (by norm_num),
      eventually_ge_atTop (Real.exp (Real.exp 2))] with T₀ h2 hT
    have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos _) hT
    have hll_pos : 0 < Real.log (Real.log T₀) := by
      have h1 : Real.exp 2 ≤ Real.log T₀ := by rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hT
      have : 2 ≤ Real.log (Real.log T₀) := by rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) h1
      linarith
    unfold harperCutoff harperBeta
    rw [pow_zero, Real.rpow_def_of_pos hT_pos]
    apply Real.exp_le_exp.mpr
    rw [mul_one_div, le_div_iff₀ (sq_pos_of_pos hll_pos)]; linarith
  have e5 : ∀ᶠ T₀ : ℝ in atTop, 4 * (Real.log (Real.log T₀)) ^ 2 < harperCutoff T₀ 0 := by
    filter_upwards [eventually_ll_pow_le_mul_log (a := 3) (C := 1 / 100) (by norm_num),
      eventually_ge_log_log 100, eventually_ge_atTop (Real.exp (Real.exp 2))] with T₀ h3 hll hT
    have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos _) hT
    have hll_pos : 0 < Real.log (Real.log T₀) := by linarith
    unfold harperCutoff harperBeta
    rw [pow_zero, Real.rpow_def_of_pos hT_pos]
    have hstep1 : 4 * (Real.log (Real.log T₀)) ^ 2 < Real.exp (10 * Real.log (Real.log T₀)) := by
      have h1 : 10 * Real.log (Real.log T₀) ≥ 1000 := by linarith
      have hexp3 : 4 * (Real.log (Real.log T₀)) ^ 2 < (1 + Real.log (Real.log T₀)) ^ 3 := by nlinarith
      have hle := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (Real.log (Real.log T₀))) 3
      rw [← Real.exp_nat_mul] at hle
      have h310 : Real.exp ((3 : ℕ) * Real.log (Real.log T₀)) ≤ Real.exp (10 * Real.log (Real.log T₀)) := by
        apply Real.exp_le_exp.mpr; push_cast; linarith
      linarith
    have hstep2 : 10 * Real.log (Real.log T₀) ≤ Real.log T₀ * (1 / (Real.log (Real.log T₀)) ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (sq_pos_of_pos hll_pos)]
      have hcube : 10 * Real.log (Real.log T₀) * (Real.log (Real.log T₀)) ^ 2 = 10 * (Real.log (Real.log T₀)) ^ 3 := by ring
      have hpos_log : 0 ≤ Real.log T₀ := by
        have : 0 ≤ (Real.log (Real.log T₀)) ^ 3 := pow_nonneg hll_pos.le 3
        linarith
      linarith
    exact lt_of_lt_of_le hstep1 (Real.exp_le_exp.mpr hstep2)
  have e6 : ∀ᶠ T₀ : ℝ in atTop, (2 : ℝ) ^ (sqStart k) ≤ (Real.log (Real.log T₀)) ^ 2 := by
    filter_upwards [eventually_ge_log_log ((2 : ℝ) ^ (sqStart k) + 1)] with T₀ hll
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (sqStart k) := one_le_pow₀ (by norm_num)
    nlinarith
  have e7 : ∀ᶠ T₀ : ℝ in atTop, Real.exp 100 * (k ^ 2 + k + 10) ^ 2 ≤ Real.log (Real.log T₀) :=
    eventually_ge_log_log _
  have e8 : ∀ᶠ T₀ : ℝ in atTop, 200 * (k + 1) * Real.exp (320 * C_sl * (2 * k + 10)) ≤ Real.log (Real.log T₀) :=
    eventually_ge_log_log _
  have e9 : ∀ᶠ T₀ : ℝ in atTop, 200 * (Real.log (Real.log T₀)) ^ 3 ≤ Real.log T₀ := by
    filter_upwards [eventually_ll_pow_le_mul_log (a := 3) (C := 1 / 200) (by norm_num)] with T₀ h; linarith
  have e10 : ∀ᶠ T₀ : ℝ in atTop, (Real.log T₀) ^ (100 * (k ^ 2 + k + 10)) ≤ T₀ ^ (1 / 2000 : ℝ) := by
    filter_upwards [eventually_log_rpow_le_mul_rpow (K := 100 * (k ^ 2 + k + 10)) (ε := 1 / 2000) (C := 1)
      (by positivity) (by norm_num) one_pos] with T₀ h; simpa using h
  have e11 : ∀ᶠ T₀ : ℝ in atTop, C_maj ≤ Real.log T₀ / Real.log (Real.log T₀) := by
    filter_upwards [eventually_ll_pow_le_mul_log (a := 1) (C := 1 / C_maj) (by positivity),
      eventually_ge_log_log 2] with T₀ h hll
    rw [pow_one] at h
    rw [le_div_iff₀ (by linarith)]
    have hmul := mul_le_mul_of_nonneg_left h hCmaj.le
    rw [← mul_assoc, mul_one_div_cancel hCmaj.ne', one_mul] at hmul; linarith
  have e12 : ∀ᶠ T₀ : ℝ in atTop, max 1000 (max (4 * (6 + C_maj)) (160 * C_sl)) ≤ s0V0 k T₀ / 2 := by
    set M := max 1000 (max (4 * (6 + C_maj)) (160 * C_sl))
    filter_upwards [eventually_ge_log_log (Real.sqrt (400 * (k + 1) * max M 1) + 1)] with T₀ hll
    have hsq : 400 * (k + 1) * max M 1 ≤ (Real.log (Real.log T₀)) ^ 2 := by
      have h1 : Real.sqrt (400 * (k + 1) * max M 1) ≤ Real.log (Real.log T₀) := by linarith
      calc 400 * (k + 1) * max M 1 = (Real.sqrt (400 * (k + 1) * max M 1)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ (Real.log (Real.log T₀)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    unfold s0V0
    have hrew : (Real.log (Real.log T₀)) ^ 2 / (200 * (k + 1)) / 2 =
        (Real.log (Real.log T₀)) ^ 2 / (400 * (k + 1)) := by
      have hk1 : k + 1 ≠ 0 := by positivity
      field_simp [hk1]; ring
    rw [hrew, le_div_iff₀ (by positivity)]
    have hM : M ≤ max M 1 := le_max_left _ _
    nlinarith
  have e13 : ∀ᶠ T₀ : ℝ in atTop, 1600 * (k + 1) * C_sl / (Real.log (Real.log T₀)) ^ 2 ≤ 1 / 100 := by
    filter_upwards [eventually_ge_log_log (Real.sqrt (160000 * (k + 1) * C_sl) + 1)] with T₀ hll
    have hll_pos : 0 < Real.log (Real.log T₀) := by linarith [Real.sqrt_nonneg (160000 * (k + 1) * C_sl)]
    have hsq : 160000 * (k + 1) * C_sl ≤ (Real.log (Real.log T₀)) ^ 2 := by
      have h1 : Real.sqrt (160000 * (k + 1) * C_sl) ≤ Real.log (Real.log T₀) := by linarith
      calc 160000 * (k + 1) * C_sl = (Real.sqrt (160000 * (k + 1) * C_sl)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ (Real.log (Real.log T₀)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [div_le_div_iff₀ (sq_pos_of_pos hll_pos) (by norm_num)]; linarith
  have e14 : ∀ᶠ T₀ : ℝ in atTop, 4 ≤ 4 * C_sl * Real.log T₀ / (s0VMax C_sl T₀ + 2) := by
    filter_upwards [eventually_ge_log_log (2 * (C_sl + 52)),
      eventually_ll_pow_le_mul_log (a := 1) (C := 1) one_pos] with T₀ hll hlog
    rw [pow_one, one_mul] at hlog
    have hll_pos : 0 < Real.log (Real.log T₀) := by linarith
    have hlog_pos : 0 < Real.log T₀ := lt_of_lt_of_le hll_pos hlog
    have hV_pos : 0 < s0VMax C_sl T₀ + 2 := by unfold s0VMax; positivity
    rw [le_div_iff₀ hV_pos]
    have h2_le : 2 ≤ 2 * Real.log T₀ / Real.log (Real.log T₀) := by
      rw [le_div_iff₀ hll_pos]; linarith
    have hV2 : s0VMax C_sl T₀ + 2 ≤ (C_sl + 52) * Real.log T₀ / Real.log (Real.log T₀) := by
      unfold s0VMax
      have hrew : (C_sl + 52) * Real.log T₀ / Real.log (Real.log T₀) =
          (C_sl + 50) * Real.log T₀ / Real.log (Real.log T₀) + 2 * Real.log T₀ / Real.log (Real.log T₀) := by ring
      linarith
    have h1 : (C_sl + 52) * Real.log T₀ / Real.log (Real.log T₀) ≤ C_sl * Real.log T₀ := by
      rw [div_le_iff₀ hll_pos]
      have hmul : (C_sl + 52) ≤ C_sl * Real.log (Real.log T₀) := by nlinarith
      nlinarith
    linarith
  have e15 : ∀ᶠ T₀ : ℝ in atTop, T₀ ^ (3 / 20 : ℝ) * (Real.log (T₀ ^ (2 : ℝ))) ^ 2 ≤ T₀ := by
    filter_upwards [eventually_log_rpow_le_mul_rpow (K := 2) (ε := 1 / 2) (C := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num), eventually_ge_atTop (1 : ℝ)] with T₀ h hT1
    have hT_pos : 0 < T₀ := by linarith
    have hlog2 : (Real.log (T₀ ^ (2 : ℝ))) ^ 2 = 4 * (Real.log T₀) ^ 2 := by
      rw [Real.log_rpow hT_pos]; ring
    rw [hlog2]
    have h4 : 4 * (Real.log T₀) ^ 2 ≤ T₀ ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_two] at h; linarith
    calc T₀ ^ (3 / 20 : ℝ) * (4 * (Real.log T₀) ^ 2)
        ≤ T₀ ^ (3 / 20 : ℝ) * T₀ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hT_pos.le _)
      _ = T₀ ^ ((3 / 20 : ℝ) + 1 / 2) := (Real.rpow_add hT_pos _ _).symm
      _ ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      _ = T₀ := Real.rpow_one T₀
  have hall : ∀ᶠ T₀ : ℝ in atTop, HarperLargeT k C_sl C_maj T₀ := by
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] with
      T₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  rw [eventually_atTop] at hall
  obtain ⟨T₁, hT₁⟩ := hall
  exact ⟨max (Real.exp (Real.exp 2) + 1) T₁, lt_of_lt_of_le (by linarith) (le_max_left _ _),
    fun T₀ hT₀ => hT₁ T₀ ((le_max_right _ _).trans hT₀)⟩

/-! ## 2. Unified Abstract Harper Functional `HarperMeasureModel` -/

/-- Abstract linear functional model unifying continuous `L²` integrals, discrete zero sums,
and comb-weighted `k = 1` integrals for `harperMajorantTotal`. -/
structure HarperMeasureModel (k C_sl T₀ : ℝ) where
  eval : (ℝ → ℝ) → ℝ
  eval_unw : (ℝ → ℝ) → ℝ
  W : ℝ
  hW_pos : 0 < W
  W_unw : ℝ
  hW_unw_pos : 0 < W_unw
  hW_le : W_unw ≤ W
  C_mom : ℝ
  hC_mom_pos : 0 < C_mom
  eval_nonneg : ∀ f : ℝ → ℝ, Continuous f → (∀ t, 0 ≤ f t) → 0 ≤ eval f
  eval_unw_nonneg : ∀ f : ℝ → ℝ, Continuous f → (∀ t, 0 ≤ f t) → 0 ≤ eval_unw f
  eval_mono : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → (∀ t, f t ≤ g t) → eval f ≤ eval g
  eval_add : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → eval (fun t => f t + g t) ≤ eval f + eval g
  eval_smul : ∀ (c : ℝ) (f : ℝ → ℝ), 0 ≤ c → Continuous f → eval (fun t => c * f t) ≤ c * eval f
  eval_le_log_unw : ∀ f : ℝ → ℝ, Continuous f → (∀ t, 0 ≤ f t) → eval f ≤ Real.log T₀ * eval_unw f
  eval_unw_cs : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → (∀ t, 0 ≤ f t) → (∀ t, 0 ≤ g t) →
    eval_unw (fun t => f t * g t) ≤
      Real.sqrt (eval_unw (fun t => (f t) ^ 2)) * Real.sqrt (eval_unw (fun t => (g t) ^ 2))
  eval_unw_poly : ∀ (X : ℕ) (a : ℕ → ℂ), 2 ≤ X → (X : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) →
    (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) → a n = 0) →
    (∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
      ‖a (p ^ r * n)‖ ≤ (2 * k) ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
    eval_unw (fun t => ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      C_mom * W_unw * dirichletPolyDiag X a
  eval_exp_poly : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 / 2 →
    ∀ (ℓ : ℕ), ℓ < harperI (harperBetaMax k C_sl) T₀ →
      eval (fun t => ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ) (harperExpCoeff k T₀ α ℓ)
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C_mom * W * Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90))
  eval_exp_sq_poly : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 / 2 →
    ∀ (ℓ : ℕ), ℓ < harperI (harperBetaMax k C_sl) T₀ →
    ∀ (m : ℕ), sqStart k ≤ m → m ≤ min (sqSplitIdx T₀) (sqMax (harperCutoff T₀ ℓ)) →
      eval (fun t => ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
          (dirichletConv (harperExpAboveCoeff k T₀ α ℓ m)
            (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α)))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C_mom * W * Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
          ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)
  eval_exp_bad_poly : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 / 2 →
    ∀ (j ℓ_bad : ℕ), 1 ≤ j → j ≤ ℓ_bad → ℓ_bad < harperI (harperBetaMax k C_sl) T₀ →
      eval (fun t => ‖dirichletPolyAt (harperExpTotalLen k T₀ (j - 1) * ⌊harperCutoff T₀ j⌋₊ ^ harperM T₀ j)
          (dirichletConv (harperExpCoeff k T₀ α (j - 1))
            (blockHomCoeff (harperBlock T₀ j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C_mom * W * Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
          ((Nat.factorial (harperM T₀ j) : ℝ) * (10 : ℝ) ^ harperM T₀ j)
  eval_exp_bad_sq_poly : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 / 2 →
    ∀ (j ℓ_bad : ℕ), 1 ≤ j → j ≤ ℓ_bad → ℓ_bad < harperI (harperBetaMax k C_sl) T₀ →
    ∀ (m : ℕ), sqStart k ≤ m → m ≤ min (sqSplitIdx T₀) (sqMax (harperCutoff T₀ (j - 1))) →
      eval (fun t => ‖dirichletPolyAt ((harperExpTotalLen k T₀ (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) *
            ⌊harperCutoff T₀ j⌋₊ ^ harperM T₀ j)
          (dirichletConv (dirichletConv (harperExpAboveCoeff k T₀ α (j - 1) m)
            (sqHomCoeff (sqShell (harperCutoff T₀ (j - 1)) m) (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ (j - 1)) α)))
            (blockHomCoeff (harperBlock T₀ j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C_mom * W * Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
          ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m) *
          ((Nat.factorial (harperM T₀ j) : ℝ) * (10 : ℝ) ^ harperM T₀ j)

lemma HarperMeasureModel.eval_finset_sum {k C_sl T₀ : ℝ} (M : HarperMeasureModel k C_sl T₀)
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    M.eval (fun t => ∑ i ∈ s, f i t) ≤ ∑ i ∈ s, M.eval (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : M.eval (fun _ => 0) ≤ 0 * M.eval (fun _ => 0) := by
      have h := M.eval_smul 0 (fun _ => 0) le_rfl continuous_const
      simpa using h
    linarith
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hcont_s : Continuous (fun t => ∑ i ∈ s, f i t) :=
      continuous_finset_sum_real s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h1 := M.eval_add (f a) (fun t => ∑ i ∈ s, f i t) (hf a (Finset.mem_insert_self a s)) hcont_s
    linarith [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `exists_HarperLargeT` instantiates cleanly at `k = 1, C_sl = 1, C_maj = 1`. -/
example : ∃ T_thr : ℝ, Real.exp (Real.exp 2) < T_thr ∧
    ∀ T₀ : ℝ, T_thr ≤ T₀ → HarperLargeT 1 1 1 T₀ :=
  exists_HarperLargeT one_pos le_rfl one_pos

end HardGapBarrier1.HarperComb
