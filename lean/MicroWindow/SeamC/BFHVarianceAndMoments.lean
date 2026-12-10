/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.BFHWeightBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Pi

/-!
# companion-result Seam (c) — BFH Lemma 2.3 Variance & Lemma 2.4 Steinhaus / Continuous Moments

100% pure-Mathlib proofs of:
1. **BFH Lemma 2.3** (`bfh_lemma23_general_variance`, `bfh_lemma23_variance_P1`):
   variance upper bound `∑_{p ≤ y} ‖c_prime z δ p‖² / p ≤ log (min (log y) (1/δ)) + 90 + 40 (10 + 2 Z_z)²`
   and specialization `σ_P² ≤ min (L_δ, L₂) + C_v (1 + L₃²)` on `P₁`.
2. **RvM Lower Bound Helper** (`Ncount_lower_bound_of_RvM`): `T * log T / 20 ≤ Ncount T (2T)` for `T ≥ T_N`.
3. **BFH Lemma 2.4 — Genuine Steinhaus Product Measure** (`E_rand_prod_exp_int`,
   `bfh_lemma24_steinhaus_moment`): `E_rand P (fun θ => ‖∑ γ_p X(p)‖^{2q}) ≤ q! (∑ ‖γ_p‖²)^q`.
4. **BFH Lemma 2.4 — Continuous MV Moments** (`bfh_lemma24_cont_moment`, `bfh_lemma24_sq_cont_moment`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MicroWindow.SeamC

noncomputable section

/-! ## 1. BFH Lemma 2.3 — Prime-Sum Variance Asymptotic -/

/-- Helper: `∑_{p ≤ x} (log p) / p ≤ log x + 6` directly from `Zeta23.Cheb.mertensFirst`. -/
lemma sum_log_div_prime_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ primeSet x, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log x + 6 := by
  have hmert := (abs_le.mp (Zeta23.Cheb.mertensFirst (x := x) (by linarith))).2
  have hsub : primeSet x ⊆ Finset.Ioc 0 ⌊x⌋₊ := fun p hp => by
    have h1 := Finset.mem_filter.mp hp
    exact Finset.mem_Ioc.mpr ⟨h1.2.pos, (Finset.mem_Icc.mp h1.1).2⟩
  have hlog4 : Real.log 4 + 4 ≤ 6 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_lt_d9]
  calc ∑ p ∈ primeSet x, Real.log (p : ℝ) / (p : ℝ)
      = ∑ p ∈ primeSet x, Λ p / (p : ℝ) :=
        Finset.sum_congr rfl fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (primeSet_prime x p hp)]
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ ≤ Real.log x + 6 := by linarith

/-- **BFH Lemma 2.3 (General Prime Variance Upper Bound):**
For `exp 6 ≤ y ≤ z` and `0 < δ ≤ 1/2`,
`∑_{p ≤ y} ‖c_prime z δ p‖² / p ≤ log (min (log y) (1 / δ)) + 90 + 40 * (10 + 2 Z_z)²`. -/
theorem bfh_lemma23_general_variance {y z δ : ℝ}
    (hy : Real.exp 6 ≤ y) (hyz : y ≤ z) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    ∑ p ∈ primeSet y, ‖c_prime z δ p‖ ^ 2 / (p : ℝ) ≤
      Real.log (min (Real.log y) (1 / δ)) + 90 + 40 * (10 + 2 * Z_lam (δ * Real.log z)) ^ 2 := by
  have hy2 : 2 ≤ y := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact this.trans ((Real.exp_le_exp.mpr (by norm_num)).trans hy)
  have hLy_ge6 : 6 ≤ Real.log y := by
    rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hy
  have hLz_ge6 : 6 ≤ Real.log z := hLy_ge6.trans (Real.log_le_log (by linarith) hyz)
  set K : ℝ := 10 + 2 * Z_lam (δ * Real.log z)
  have hK_ge10 : 10 ≤ K := by dsimp only [K]; linarith [Z_lam_nonneg (mul_pos hδ0 (by linarith))]
  have hterm : ∀ p ∈ primeSet y, ‖c_prime z δ p‖ ^ 2 / (p : ℝ) ≤
      (p : ℝ) ^ (-(1 + 2 * δ)) + (2 * K + K ^ 2) * (Real.log (p : ℝ) / (Real.log z * (p : ℝ))) := fun p hp => by
    have hpr := primeSet_prime y p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hpy : (p : ℝ) ≤ y := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      (Nat.floor_le (by linarith))
    have hpz : (p : ℝ) ≤ z := hpy.trans hyz
    have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hu_le1 : Real.log (p : ℝ) / Real.log z ≤ 1 := (div_le_one (by linarith)).mpr (Real.log_le_log hp_pos hpz)
    have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log z := div_nonneg hlp_pos.le (by linarith)
    have hb1 := (abs_b_delta_prime_add_one_le hpr hpz hδ0).1
    have hb_abs : |b_delta p z δ| ≤ 1 + (Real.log (p : ℝ) / Real.log z) * K := by
      have := (abs_le.mp hb1).1; have := (abs_le.mp hb1).2
      rw [abs_le]; constructor <;> linarith
    have hb_sq : b_delta p z δ ^ 2 ≤ 1 + (2 * K + K ^ 2) * (Real.log (p : ℝ) / Real.log z) := by
      have hsq : |b_delta p z δ| ^ 2 ≤ (1 + (Real.log (p : ℝ) / Real.log z) * K) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
      rw [sq_abs] at hsq
      have hu2 : (Real.log (p : ℝ) / Real.log z) ^ 2 ≤ Real.log (p : ℝ) / Real.log z := by nlinarith
      have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
      nlinarith
    have hpow_eq : ((p : ℝ) ^ (-δ)) ^ 2 / (p : ℝ) = (p : ℝ) ^ (-(1 + 2 * δ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
      congr 1; push_cast; ring
    have hpow_le1 : ((p : ℝ) ^ (-δ)) ^ 2 ≤ 1 := by
      have h1 : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
      have h0 : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg hp_pos.le _
      nlinarith
    unfold c_prime
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
      mul_pow, sq_abs,
      show b_delta p z δ ^ 2 * ((p : ℝ) ^ (-δ)) ^ 2 / (p : ℝ) =
        b_delta p z δ ^ 2 * (((p : ℝ) ^ (-δ)) ^ 2 / (p : ℝ)) by ring]
    calc b_delta p z δ ^ 2 * (((p : ℝ) ^ (-δ)) ^ 2 / (p : ℝ))
        ≤ (1 + (2 * K + K ^ 2) * (Real.log (p : ℝ) / Real.log z)) * (((p : ℝ) ^ (-δ)) ^ 2 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hb_sq (by positivity)
      _ = (p : ℝ) ^ (-(1 + 2 * δ)) +
            (2 * K + K ^ 2) * (Real.log (p : ℝ) / (Real.log z * (p : ℝ))) * ((p : ℝ) ^ (-δ)) ^ 2 := by
          rw [add_mul, one_mul]
          refine congrArg₂ (· + ·) hpow_eq ?_; ring
      _ ≤ (p : ℝ) ^ (-(1 + 2 * δ)) + (2 * K + K ^ 2) * (Real.log (p : ℝ) / (Real.log z * (p : ℝ))) * 1 := by
          gcongr
      _ = _ := by ring
  have hsum1 := sum_inv_prime_rpow_le hy2 hδ0 hδ_half
  have hsum2 : ∑ p ∈ primeSet y, Real.log (p : ℝ) / (Real.log z * (p : ℝ)) ≤ 2 := by
    have hrew : ∑ p ∈ primeSet y, Real.log (p : ℝ) / (Real.log z * (p : ℝ)) =
        (1 / Real.log z) * ∑ p ∈ primeSet y, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    calc (1 / Real.log z) * ∑ p ∈ primeSet y, Real.log (p : ℝ) / (p : ℝ)
        ≤ (1 / Real.log z) * (Real.log y + 6) := mul_le_mul_of_nonneg_left (sum_log_div_prime_le hy2) (by positivity)
      _ ≤ (1 / Real.log z) * (2 * Real.log z) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := Real.log_le_log (by linarith) hyz; linarith
      _ = 2 := by field_simp [(by linarith : Real.log z ≠ 0)]
  calc ∑ p ∈ primeSet y, ‖c_prime z δ p‖ ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ primeSet y, ((p : ℝ) ^ (-(1 + 2 * δ)) + (2 * K + K ^ 2) * (Real.log (p : ℝ) / (Real.log z * (p : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ = (∑ p ∈ primeSet y, (p : ℝ) ^ (-(1 + 2 * δ))) +
          (2 * K + K ^ 2) * ∑ p ∈ primeSet y, Real.log (p : ℝ) / (Real.log z * (p : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (Real.log (min (Real.log y) (1 / δ)) + 90) + (2 * K + K ^ 2) * 2 := by
        have h1 : ∑ p ∈ primeSet y, (p : ℝ) ^ (-(1 + 2 * δ)) ≤ Real.log (min (Real.log y) (1 / δ)) + 90 := hsum1
        have h2 : (2 * K + K ^ 2) * ∑ p ∈ primeSet y, Real.log (p : ℝ) / (Real.log z * (p : ℝ)) ≤ (2 * K + K ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
        linarith
    _ ≤ Real.log (min (Real.log y) (1 / δ)) + 90 + 40 * K ^ 2 := by nlinarith

/-- **BFH Lemma 2.3 Specialization to `P_1` (`x₀ = T^{L₂^{-30}}`):**
Gives `σ_P² = ∑_{p ≤ x₀} ‖c_prime (x₀ T) δ p‖² / p ≤ min(L_δ, L₂) + C_v * (1 + L₃²)` for `c / L_T ≤ δ ≤ 1/2`. -/
theorem bfh_lemma23_variance_P1 {c : ℝ} (hc : 0 < c) :
    ∃ C_v T_v : ℝ, 0 < C_v ∧ Real.exp (Real.exp (Real.exp 2)) ≤ T_v ∧
      ∀ {T δ : ℝ}, T_v ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) ≤
          min (L_delta δ) (L_2 T) + C_v * (1 + (L_3 T) ^ 2) := by
  set C_c : ℝ := 300000 * (1 + |Real.log (1 / c)|) ^ 2
  have htend : Tendsto (fun u : ℝ => u / (Real.log u) ^ (30 : ℕ)) atTop atTop := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 30 one_ne_zero
    have hinv : Tendsto (fun u : ℝ => (Real.log u) ^ 30 / u) atTop (nhds 0) := by simpa using h
    have hpos : ∀ᶠ u : ℝ in atTop, 0 < (Real.log u) ^ 30 / u := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      exact div_pos (pow_pos (Real.log_pos hu) 30) (by linarith)
    have hinv2 := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv hpos)
    refine hinv2.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u _
    simp [inv_div]
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (6 : ℝ))
  set T_v : ℝ := max (Real.exp (Real.exp (Real.exp 2))) (Real.exp (max M₀ 2))
  refine ⟨C_c, T_v, by positivity, le_max_left _ _, fun {T δ} hT hδ_lb hδ_ub => ?_⟩
  have hTe3 : Real.exp (Real.exp (Real.exp 2)) ≤ T := le_trans (le_max_left _ _) hT
  have hT_M0 : Real.exp (max M₀ 2) ≤ T := le_trans (le_max_right _ _) hT
  have hlogT_ge : max M₀ 2 ≤ Real.log T := by
    rw [← Real.log_exp (max M₀ 2)]; exact Real.log_le_log (Real.exp_pos _) hT_M0
  have hlogT_e2 : Real.exp (Real.exp 2) ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp (Real.exp 2))]; exact Real.log_le_log (Real.exp_pos _) hTe3
  have hL2_e2 : Real.exp 2 ≤ L_2 T := by
    unfold L_2; rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hlogT_e2
  have hL3_ge2 : 2 ≤ L_3 T := by
    unfold L_3; rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hL2_e2
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos 2) hL2_e2
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe3
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hlogT_ge)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hlogT_pos) hδ_lb
  have hlogx0_eq : Real.log (x0 T) = Real.log T / (L_2 T) ^ (30 : ℕ) := by
    unfold x0 beta0
    rw [Real.log_rpow hT_pos, Real.rpow_neg hL2_pos.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_eq_mul_inv, mul_comm]
  have hlogx0_ge6 : 6 ≤ Real.log (x0 T) := by
    rw [hlogx0_eq]; exact hM₀ (Real.log T) (le_trans (le_max_left _ _) hlogT_ge)
  have hx0_pos : 0 < x0 T := Real.rpow_pos_of_pos hT_pos _
  have hx0_e6 : Real.exp 6 ≤ x0 T := by
    rw [← Real.exp_log hx0_pos]; exact Real.exp_le_exp.mpr hlogx0_ge6
  have hbase := bfh_lemma23_general_variance hx0_e6 le_rfl hδ_pos hδ_ub
  have hmin_le : Real.log (min (Real.log (x0 T)) (1 / δ)) ≤ min (L_delta δ) (L_2 T) := by
    have hlogx0_leT : Real.log (x0 T) ≤ Real.log T := by
      rw [hlogx0_eq]
      have h1 : (1 : ℝ) ≤ (L_2 T) ^ (30 : ℕ) := one_le_pow₀ (by linarith [Real.add_one_le_exp 2])
      exact div_le_self hlogT_pos.le h1
    refine le_min ?_ ?_
    · unfold L_delta
      exact Real.log_le_log (lt_min (by linarith) (one_div_pos.mpr hδ_pos)) (min_le_right _ _)
    · unfold L_2
      exact Real.log_le_log (lt_min (by linarith) (one_div_pos.mpr hδ_pos)) ((min_le_left _ _).trans hlogx0_leT)
  have hZ_le : Z_lam (δ * Real.log (x0 T)) ≤ 30 * L_3 T + |Real.log (1 / c)| + 2 := by
    have hlam_ge : c / (L_2 T) ^ (30 : ℕ) ≤ δ * Real.log (x0 T) := by
      rw [hlogx0_eq]
      have h1 := mul_le_mul_of_nonneg_right hδ_lb (div_nonneg hlogT_pos.le (pow_nonneg hL2_pos.le 30))
      have h2 : c / L_T T * (Real.log T / (L_2 T) ^ (30 : ℕ)) = c / (L_2 T) ^ (30 : ℕ) := by
        unfold L_T; field_simp [hlogT_pos.ne', (pow_pos hL2_pos 30).ne']
      linarith
    have h1 := (Z_lam_anti (div_pos hc (pow_pos hL2_pos 30)) hlam_ge).trans
      (Z_lam_le_log_one_add_inv (div_pos hc (pow_pos hL2_pos 30)))
    have hinv_eq : 1 / (c / (L_2 T) ^ (30 : ℕ)) = (1 / c) * (L_2 T) ^ (30 : ℕ) := by
      field_simp [hc.ne', (pow_pos hL2_pos 30).ne']
    rw [hinv_eq] at h1
    have hadd_le : 1 + (1 / c) * (L_2 T) ^ (30 : ℕ) ≤ (1 + 1 / c) * (L_2 T) ^ (30 : ℕ) := by
      have hge1 : (1 : ℝ) ≤ (L_2 T) ^ (30 : ℕ) := one_le_pow₀ (by linarith [Real.add_one_le_exp 2])
      nlinarith
    have hlog_add : Real.log (1 + 1 / c) ≤ |Real.log (1 / c)| + 2 := by
      by_cases hc1 : 1 / c ≤ 1
      · have hle : 1 + 1 / c ≤ 2 := by linarith
        have h2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
        calc Real.log (1 + 1 / c) ≤ Real.log 2 := Real.log_le_log (by positivity) hle
          _ ≤ |Real.log (1 / c)| + 2 := by linarith [abs_nonneg (Real.log (1 / c))]
      · push Not at hc1
        have hle : 1 + 1 / c ≤ 2 * (1 / c) := by linarith
        calc Real.log (1 + 1 / c) ≤ Real.log (2 * (1 / c)) := Real.log_le_log (by positivity) hle
          _ = Real.log 2 + Real.log (1 / c) := Real.log_mul (by norm_num) (by positivity)
          _ ≤ |Real.log (1 / c)| + 2 := by linarith [Real.log_two_lt_d9, le_abs_self (Real.log (1 / c))]
    calc Z_lam (δ * Real.log (x0 T))
        ≤ Real.log (1 + (1 / c) * (L_2 T) ^ (30 : ℕ)) := h1
      _ ≤ Real.log ((1 + 1 / c) * (L_2 T) ^ (30 : ℕ)) := Real.log_le_log (by positivity) hadd_le
      _ = Real.log (1 + 1 / c) + 30 * L_3 T := by
          rw [Real.log_mul (by positivity) (pow_pos hL2_pos 30).ne', Real.log_pow]; unfold L_3 L_2; push_cast; ring
      _ ≤ 30 * L_3 T + |Real.log (1 / c)| + 2 := by linarith
  have hK_bd : 10 + 2 * Z_lam (δ * Real.log (x0 T)) ≤ 60 * L_3 T + 2 * |Real.log (1 / c)| + 14 := by linarith
  have hK_sq : 90 + 40 * (10 + 2 * Z_lam (δ * Real.log (x0 T))) ^ 2 ≤ C_c * (1 + (L_3 T) ^ 2) := by
    have hK0 : 0 ≤ 10 + 2 * Z_lam (δ * Real.log (x0 T)) := by
      linarith [Z_lam_nonneg (mul_pos hδ_pos (show 0 < Real.log (x0 T) by linarith))]
    have h1 : (10 + 2 * Z_lam (δ * Real.log (x0 T))) ^ 2 ≤ (60 * L_3 T + 2 * |Real.log (1 / c)| + 14) ^ 2 :=
      pow_le_pow_left₀ hK0 hK_bd 2
    have hA : 60 * L_3 T + 2 * |Real.log (1 / c)| + 14 ≤ 74 * (1 + |Real.log (1 / c)|) * L_3 T := by
      have ha : 0 ≤ |Real.log (1 / c)| := abs_nonneg _
      nlinarith
    have h2 : (60 * L_3 T + 2 * |Real.log (1 / c)| + 14) ^ 2 ≤
        (74 * (1 + |Real.log (1 / c)|) * L_3 T) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA 2
    dsimp only [C_c]
    have ha : 0 ≤ (1 + |Real.log (1 / c)|) ^ 2 := sq_nonneg _
    have h1a : 1 ≤ (1 + |Real.log (1 / c)|) ^ 2 := by nlinarith [abs_nonneg (Real.log (1 / c))]
    nlinarith [sq_nonneg (L_3 T)]
  linarith

/-! ## 2. Shared RvM Lower Bound on `Ncount T (2T)` -/

/-- Effective Riemann–von Mangoldt lower bound: `T * log T / 20 ≤ Ncount T (2T)` for `T ≥ T_N`. -/
theorem Ncount_lower_bound_of_RvM :
    ∃ T_N : ℝ, 100 ≤ T_N ∧
      ∀ {T : ℝ}, T_N ≤ T → T * Real.log T / 20 ≤ (Zeta23.Ncount T (2 * T) : ℝ) := by
  obtain ⟨C2, T2, hRvM⟩ := (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts).main
  set T_N : ℝ := max (max 100 T2) (Real.exp (100 * (|C2| + 1)))
  refine ⟨T_N, le_trans (le_max_left _ _) (le_max_left _ _), fun {T} hT => ?_⟩
  have hT100 : 100 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T2 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTexp : Real.exp (100 * (|C2| + 1)) ≤ T := le_trans (le_max_right _ _) hT
  have hlogT_big : 100 * (|C2| + 1) ≤ Real.log T := by
    rw [← Real.log_exp (100 * (|C2| + 1))]; exact Real.log_le_log (Real.exp_pos _) hTexp
  have hlogT_pos : 0 < Real.log T := by linarith [abs_nonneg C2]
  have hrvm := (abs_le.mp (hRvM T hT2)).1
  rw [Zeta23.zetaZeroConfig_N] at hrvm
  have hell_ge : (1 / 2 : ℝ) * Real.log T ≤ Zeta23.ell1 T := by
    unfold Zeta23.ell1 Zeta23.l
    have hlog2pi : Real.log (2 * Real.pi) ≤ 3 := by
      have : 2 * Real.pi ≤ Real.exp 3 := by
        have h1 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
        have h2 : (8 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
        have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
        rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
      rw [← Real.log_exp 3]; exact Real.log_le_log (by positivity) this
    rw [Real.log_div (by linarith) (by positivity)]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [abs_nonneg C2]
  have h1 : T / (2 * Real.pi) * ((1 / 2 : ℝ) * Real.log T) ≤ T / (2 * Real.pi) * Zeta23.ell1 T :=
    mul_le_mul_of_nonneg_left hell_ge (by positivity)
  have h2 : T * Real.log T / 16 ≤ T / (2 * Real.pi) * ((1 / 2 : ℝ) * Real.log T) := by
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hdiv : 1 / 8 ≤ 1 / (2 * Real.pi) := one_div_le_one_div_of_le (by positivity) hpi
    have : T * Real.log T / 16 = (1 / 8) * ((1 / 2 : ℝ) * T * Real.log T) := by ring
    have : T / (2 * Real.pi) * ((1 / 2 : ℝ) * Real.log T) = (1 / (2 * Real.pi)) * ((1 / 2 : ℝ) * T * Real.log T) := by ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T) hlogT_pos.le]
  have h3 : C2 * Real.log T ≤ T * Real.log T / 100 := by
    have hC2_le : C2 ≤ |C2| := le_abs_self C2
    have hT_big : 100 * |C2| ≤ T := by
      have h1' : 100 * |C2| ≤ Real.log T := by linarith
      have h2' : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      linarith
    nlinarith
  linarith

/-! ## 3. BFH Lemma 2.4 — Genuine Steinhaus Product-Measure & Continuous MV Moments -/

private lemma integrable_finset_sum_aux {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hfs : Integrable (fun a => ∑ j ∈ s, f j a) μ :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert his]
    exact hfi.add hfs

private lemma integral_finset_sum_aux {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hfs : Integrable (fun a => ∑ j ∈ s, f j a) μ :=
      integrable_finset_sum_aux s f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert his]
    rw [integral_add hfi hfs, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma norm_sum_sq_eq_re_double_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖∑ n ∈ s, g n‖ ^ 2 = (∑ n ∈ s, ∑ m ∈ s, g n * starRingEnd ℂ (g m)).re := by
  have hmul : (∑ n ∈ s, g n) * starRingEnd ℂ (∑ m ∈ s, g m) =
      ∑ n ∈ s, ∑ m ∈ s, g n * starRingEnd ℂ (g m) := by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _
  have hns := congrArg Complex.re (Complex.mul_conj (∑ n ∈ s, g n))
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq, hmul] at hns
  exact hns.symm

/-- Factoring product-measure integral over independent Steinhaus phases `θ : P → ℝ`:
for any `e : P → ℤ`, `E_rand P (fun θ => ∏ p : P, exp(i * e p * θ p)) = if ∀ p, e p = 0 then 1 else 0`. -/
lemma E_rand_prod_exp_int (P : Finset ℕ) (e : P → ℤ) :
    E_rand P (fun θ => ∏ p : P, Complex.exp (((e p : ℝ) * θ p : ℝ) * Complex.I)) =
      if ∀ p : P, e p = 0 then 1 else 0 := by
  unfold E_rand steinhausMeasure
  dsimp only
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun (p : P) (x : ℝ) =>
    Complex.exp (((e p : ℝ) * x : ℝ) * Complex.I))]
  simp_rw [integral_steinhausPhase_exp_int]
  by_cases h : ∀ p : P, e p = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨p, hp⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])

/-- **BFH Lemma 2.4 (Genuine Steinhaus Product-Measure High Moment):**
For any finite prime set `P`, `γ : ℕ → ℂ`, and `q : ℕ`:
`E_rand P (fun θ => ‖∑ p : P, γ p * steinhausX p θ‖ ^ (2 * q)) ≤ q! * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q`. -/
theorem bfh_lemma24_steinhaus_moment {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (γ : ℕ → ℂ) (q : ℕ) :
    E_rand P (fun θ => ‖∑ p : P, γ p * steinhausX p θ‖ ^ (2 * q)) ≤
      (Nat.factorial q : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q := by
  set B : ℕ := P.sup id + 1
  have hB1 : 1 ≤ B := by omega
  have hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ q → n ≤ B ^ q := fun n hsm hlen =>
    smooth_len_le_pow (fun p hp => by
      have : p ≤ P.sup id := Finset.le_sup (f := id) hp
      omega) hB1 hsm hlen
  set Sq := (Finset.Icc 1 (B ^ q)).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = q)
  have hpow_exp : ∀ θ : P → ℝ,
      (∑ p : P, γ p * steinhausX p θ) ^ q =
        (Nat.factorial q : ℂ) * ∑ n ∈ Sq,
          (multPow γ n * (multNu n : ℂ)) *
            ∏ p : P, Complex.exp (((n.factorization p : ℝ) * θ p : ℝ) * Complex.I) := fun θ => by
    let f : ℕ → ℂ := fun p => if hp : p ∈ P then γ p * steinhausX ⟨p, hp⟩ θ else 0
    have hsum_eq : ∑ p : P, γ p * steinhausX p θ = ∑ p ∈ P, f p := by
      rw [← Finset.sum_attach P f]
      refine Finset.sum_congr rfl fun p _ => by simp [f]
    rw [hsum_eq, prime_sum_pow_eq_factorial_mul_sum hP f q (B ^ q) hX]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hsm := (Finset.mem_filter.mp hn).2.1
    have hmp : multPow f n =
        multPow γ n * ∏ p : P, Complex.exp (((n.factorization p : ℝ) * θ p : ℝ) * Complex.I) := by
      unfold multPow
      have h1 : ∏ p ∈ n.primeFactors, f p ^ n.factorization p =
          (∏ p ∈ n.primeFactors, γ p ^ n.factorization p) *
          ∏ p ∈ n.primeFactors,
            (if hpP : p ∈ P then Complex.exp (((n.factorization p : ℝ) * θ ⟨p, hpP⟩ : ℝ) * Complex.I) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpP : p ∈ P := hsm.2 p hp
        simp only [f, hpP, ↓reduceDIte, mul_pow, steinhausX]
        congr 1
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [h1]; congr 1
      have hsub : n.primeFactors ⊆ P := fun p hp => hsm.2 p hp
      rw [Finset.prod_subset hsub (fun p hpP hpnot => by
        have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hpnot (Nat.mem_primeFactors.mpr ⟨hP p hpP, hd, by have := hsm.1; omega⟩))
        simp [hpP, h0])]
      rw [← Finset.prod_attach P]
      refine Finset.prod_congr rfl fun p _ => by simp only [p.2, ↓reduceDIte]
    rw [hmp]; ring
  have hnorm_eq : ∀ θ : P → ℝ,
      ‖∑ p : P, γ p * steinhausX p θ‖ ^ (2 * q) =
        ((Nat.factorial q : ℝ) ^ 2) *
          (∑ n ∈ Sq, ∑ m ∈ Sq,
            (multPow γ n * (multNu n : ℂ) * starRingEnd ℂ (multPow γ m * (multNu m : ℂ))) *
              ∏ p : P, Complex.exp (((((n.factorization p : ℤ) - (m.factorization p : ℤ) : ℤ) : ℝ) * θ p : ℝ) * Complex.I)).re := fun θ => by
    rw [mul_comm 2 q, pow_mul, ← norm_pow, hpow_exp θ, norm_mul, mul_pow, Complex.norm_natCast]
    congr 1
    refine (norm_sum_sq_eq_re_double_sum Sq (fun n => (multPow γ n * (multNu n : ℂ)) *
      ∏ p : P, Complex.exp (((n.factorization p : ℝ) * θ p : ℝ) * Complex.I))).trans ?_
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_prod]
    have hprod_conj : (∏ p : P, Complex.exp (((n.factorization p : ℝ) * θ p : ℝ) * Complex.I)) *
        (∏ p : P, starRingEnd ℂ (Complex.exp (((m.factorization p : ℝ) * θ p : ℝ) * Complex.I))) =
        ∏ p : P, Complex.exp (((((n.factorization p : ℤ) - (m.factorization p : ℤ) : ℤ) : ℝ) * θ p : ℝ) * Complex.I) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc (multPow γ n * (multNu n : ℂ)) * (∏ p : P, Complex.exp (((n.factorization p : ℝ) * θ p : ℝ) * Complex.I)) *
            (starRingEnd ℂ (multPow γ m * (multNu m : ℂ)) *
              ∏ p : P, starRingEnd ℂ (Complex.exp (((m.factorization p : ℝ) * θ p : ℝ) * Complex.I)))
        = (multPow γ n * (multNu n : ℂ) * starRingEnd ℂ (multPow γ m * (multNu m : ℂ))) *
            ((∏ p : P, Complex.exp (((n.factorization p : ℝ) * θ p : ℝ) * Complex.I)) *
              ∏ p : P, starRingEnd ℂ (Complex.exp (((m.factorization p : ℝ) * θ p : ℝ) * Complex.I))) := by ring
      _ = _ := by rw [hprod_conj]
  have hint_prod : ∀ (c : ℂ) (e : P → ℤ),
      Integrable (fun θ : P → ℝ => c * ∏ p : P, Complex.exp (((e p : ℝ) * θ p : ℝ) * Complex.I)) (steinhausMeasure P) := fun c e => by
    have hcont : Continuous (fun θ : P → ℝ => c * ∏ p : P, Complex.exp (((e p : ℝ) * θ p : ℝ) * Complex.I)) := by
      refine continuous_const.mul ?_
      have hprod_cont : ∀ s : Finset P, Continuous (fun θ : P → ℝ => ∏ p ∈ s, Complex.exp (((e p : ℝ) * θ p : ℝ) * Complex.I)) := fun s => by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert p s hps ih =>
          simp_rw [Finset.prod_insert hps]
          exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_apply p))).mul continuous_const)).mul ih
      exact hprod_cont Finset.univ
    refine (integrable_const ‖c‖).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
    rw [norm_mul, norm_prod]
    have h1 : ∏ p : P, ‖Complex.exp (((e p : ℝ) * θ p : ℝ) * Complex.I)‖ = 1 :=
      Finset.prod_eq_one fun p _ => Complex.norm_exp_ofReal_mul_I _
    rw [h1, mul_one]
  have hE_eval : E_rand P (fun θ => ‖∑ p : P, γ p * steinhausX p θ‖ ^ (2 * q)) =
      (Nat.factorial q : ℝ) ^ 2 * ∑ n ∈ Sq, ‖multPow γ n‖ ^ 2 * (multNu n) ^ 2 := by
    unfold E_rand
    simp_rw [hnorm_eq]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hint_dbl : Integrable (fun θ : P → ℝ => ∑ n ∈ Sq, ∑ m ∈ Sq,
        (multPow γ n * (multNu n : ℂ) * starRingEnd ℂ (multPow γ m * (multNu m : ℂ))) *
          ∏ p : P, Complex.exp (((((n.factorization p : ℤ) - (m.factorization p : ℤ) : ℤ) : ℝ) * θ p : ℝ) * Complex.I))
        (steinhausMeasure P) :=
      integrable_finset_sum_aux Sq _ fun n _ => integrable_finset_sum_aux Sq _ fun m _ => hint_prod _ _
    rw [show (∫ θ : P → ℝ, (∑ n ∈ Sq, ∑ m ∈ Sq,
          (multPow γ n * (multNu n : ℂ) * starRingEnd ℂ (multPow γ m * (multNu m : ℂ))) *
            ∏ p : P, Complex.exp (((((n.factorization p : ℤ) - (m.factorization p : ℤ) : ℤ) : ℝ) * θ p : ℝ) * Complex.I)).re
          ∂steinhausMeasure P) =
        (∫ θ : P → ℝ, (∑ n ∈ Sq, ∑ m ∈ Sq,
          (multPow γ n * (multNu n : ℂ) * starRingEnd ℂ (multPow γ m * (multNu m : ℂ))) *
            ∏ p : P, Complex.exp (((((n.factorization p : ℤ) - (m.factorization p : ℤ) : ℤ) : ℝ) * θ p : ℝ) * Complex.I))
          ∂steinhausMeasure P).re from by
        simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_dbl]
    rw [integral_finset_sum_aux Sq _ (fun n _ => integrable_finset_sum_aux Sq _ fun m _ => hint_prod _ _)]
    have hinner : ∀ n ∈ Sq,
        ∫ θ : P → ℝ, (∑ m ∈ Sq,
          (multPow γ n * (multNu n : ℂ) * starRingEnd ℂ (multPow γ m * (multNu m : ℂ))) *
            ∏ p : P, Complex.exp (((((n.factorization p : ℤ) - (m.factorization p : ℤ) : ℤ) : ℝ) * θ p : ℝ) * Complex.I))
          ∂steinhausMeasure P =
        ((‖multPow γ n‖ ^ 2 * (multNu n) ^ 2 : ℝ) : ℂ) := fun n hn => by
      rw [integral_finset_sum_aux Sq _ (fun m _ => hint_prod _ _)]
      have hterm_int : ∀ m ∈ Sq,
          ∫ θ : P → ℝ,
            (multPow γ n * (multNu n : ℂ) * starRingEnd ℂ (multPow γ m * (multNu m : ℂ))) *
              ∏ p : P, Complex.exp (((((n.factorization p : ℤ) - (m.factorization p : ℤ) : ℤ) : ℝ) * θ p : ℝ) * Complex.I)
            ∂steinhausMeasure P =
          if m = n then ((‖multPow γ n‖ ^ 2 * (multNu n) ^ 2 : ℝ) : ℂ) else 0 := fun m hm => by
        rw [MeasureTheory.integral_const_mul]
        have hE := E_rand_prod_exp_int P (fun p => (n.factorization p : ℤ) - (m.factorization p : ℤ))
        unfold E_rand at hE
        rw [hE]
        have hiff : (∀ p : P, (n.factorization p : ℤ) - (m.factorization p : ℤ) = 0) ↔ m = n := by
          constructor
          · intro hall
            have hn0 : n ≠ 0 := by have := (Finset.mem_filter.mp hn).2.1.1; omega
            have hm0 : m ≠ 0 := by have := (Finset.mem_filter.mp hm).2.1.1; omega
            have hfac_eq : n.factorization = m.factorization := by
              ext p
              by_cases hpP : p ∈ P
              · have h1 := hall ⟨p, hpP⟩; dsimp only at h1; omega
              · have h0n : n.factorization p = 0 := by
                  by_contra hne
                  exact hpP ((Finset.mem_filter.mp hn).2.1.2 p (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne))
                have h0m : m.factorization p = 0 := by
                  by_contra hne
                  exact hpP ((Finset.mem_filter.mp hm).2.1.2 p (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne))
                rw [h0n, h0m]
            have hprod_n := Nat.prod_factorization_pow_eq_self hn0
            have hprod_m := Nat.prod_factorization_pow_eq_self hm0
            rw [← hprod_m, ← hprod_n, hfac_eq]
          · rintro rfl p; simp
        by_cases hmn : m = n
        · subst hmn
          simp only [sub_self, implies_true, ↓reduceIte, mul_one]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_of_nonneg (multNu_pos m).le]
        · simp only [show ¬(∀ p : P, (n.factorization p : ℤ) - (m.factorization p : ℤ) = 0) from
            fun h => hmn (hiff.mp h), hmn, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm_int, Finset.sum_ite_eq' Sq n, ite_eq_left hn]
    rw [Finset.sum_congr rfl hinner, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hE_eval, prime_sum_pow_eq_factorial_mul_sum_real hP (fun p => ‖γ p‖ ^ 2) q (B ^ q) hX,
    ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hnu2 : multNu n ^ 2 ≤ multNu n := by nlinarith [multNu_pos n, multNu_le_one n]
  have hmp_sq : ‖multPow γ n‖ ^ 2 = ∏ p ∈ n.primeFactors, (‖γ p‖ ^ 2) ^ n.factorization p := by
    unfold multPow; rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => by rw [norm_pow, ← pow_mul, mul_comm _ 2, pow_mul]
  rw [hmp_sq]
  have hfac_sq : (Nat.factorial q : ℝ) ^ 2 = (Nat.factorial q : ℝ) * (Nat.factorial q : ℝ) := sq _
  rw [hfac_sq]
  calc (Nat.factorial q : ℝ) * (Nat.factorial q : ℝ) *
          ((∏ p ∈ n.primeFactors, (‖γ p‖ ^ 2) ^ n.factorization p) * multNu n ^ 2)
      ≤ (Nat.factorial q : ℝ) * (Nat.factorial q : ℝ) *
          ((∏ p ∈ n.primeFactors, (‖γ p‖ ^ 2) ^ n.factorization p) * multNu n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnu2 (Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)

/-- **BFH Lemma 2.4 (Continuous Homogeneous Prime-Polynomial Moment via MV):** -/
theorem bfh_lemma24_cont_moment :
    ∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ {P : Finset ℕ} (_hP : ∀ p ∈ P, Nat.Prime p) {B q : ℕ} (_hB : 1 ≤ B)
        (_hPB : ∀ p ∈ P, p ≤ B) (c : ℕ → ℂ) {T : ℝ} (_hT : 0 < T),
        E_cont T (fun t => ‖∑ p ∈ P, c p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
          (1 + C_mv * ((B ^ q : ℕ) : ℝ) / T) *
            (Nat.factorial q : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) ^ q := by
  obtain ⟨C_mv, hC_mv, hmv⟩ := cont_dirichletPolyAt_l2_bound
  refine ⟨C_mv, hC_mv, fun {P} hP {B q} hB hPB c {T} hT => ?_⟩
  set X := B ^ q
  have hX1 : 1 ≤ X := one_le_pow₀ hB
  have hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ q → n ≤ X := fun n hsm hlen =>
    smooth_len_le_pow hPB hB hsm hlen
  have heval : ∀ t : ℝ,
      ‖∑ p ∈ P, c p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q) =
        ‖dirichletPolyAt X (blockHomCoeff P q c) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := fun t => by
    rw [dirichletPolyAt_blockHom_eq hP q X c _ hX, norm_pow, ← pow_mul, mul_comm q 2]
  unfold E_cont
  simp_rw [heval]
  have h1 := hmv X (blockHomCoeff P q c) T hX1 hT
  have h2 := dirichletPolyDiag_blockHom_le hP q X c hX
  have hfac : (1 / T) * (T + C_mv * (X : ℝ)) = 1 + C_mv * (X : ℝ) / T := by field_simp [hT.ne']
  calc (1 / T) * ∫ t in Set.Icc T (2 * T),
          ‖dirichletPolyAt X (blockHomCoeff P q c) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ (1 / T) * ((T + C_mv * (X : ℝ)) * dirichletPolyDiag X (blockHomCoeff P q c)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + C_mv * (X : ℝ) / T) * dirichletPolyDiag X (blockHomCoeff P q c) := by rw [← mul_assoc, hfac]
    _ ≤ (1 + C_mv * (X : ℝ) / T) * ((Nat.factorial q : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) ^ q) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **BFH Lemma 2.4 (Continuous Homogeneous Prime-Square Moment via MV):** -/
theorem bfh_lemma24_sq_cont_moment :
    ∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ {P : Finset ℕ} (_hP : ∀ p ∈ P, Nat.Prime p) {B q : ℕ} (_hB : 1 ≤ B)
        (_hPB : ∀ p ∈ P, p ≤ B) (c : ℕ → ℂ) {T : ℝ} (_hT : 0 < T),
        E_cont T (fun t => ‖∑ p ∈ P, c p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
          (1 + C_mv * ((B ^ (2 * q) : ℕ) : ℝ) / T) *
            (Nat.factorial q : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q := by
  obtain ⟨C_mv, hC_mv, hmv⟩ := cont_dirichletPolyAt_l2_bound
  refine ⟨C_mv, hC_mv, fun {P} hP {B q} hB hPB c {T} hT => ?_⟩
  set X := B ^ (2 * q)
  have hX1 : 1 ≤ X := one_le_pow₀ hB
  have hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ q → n ^ 2 ≤ X := fun n hsm hlen => by
    have h1 := smooth_len_le_pow hPB hB hsm hlen
    calc n ^ 2 ≤ (B ^ q) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = B ^ (2 * q) := by rw [← pow_mul, mul_comm]
  have heval : ∀ t : ℝ,
      ‖∑ p ∈ P, c p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q) =
        ‖dirichletPolyAt X (sqHomCoeff P q c) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := fun t => by
    rw [dirichletPolyAt_sqHom_eq hP q X c _ hX, norm_pow, ← pow_mul, mul_comm q 2]
  unfold E_cont
  simp_rw [heval]
  have h1 := hmv X (sqHomCoeff P q c) T hX1 hT
  have h2 := dirichletPolyDiag_sqHom_le hP q X c hX
  have hfac : (1 / T) * (T + C_mv * (X : ℝ)) = 1 + C_mv * (X : ℝ) / T := by field_simp [hT.ne']
  calc (1 / T) * ∫ t in Set.Icc T (2 * T),
          ‖dirichletPolyAt X (sqHomCoeff P q c) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ (1 / T) * ((T + C_mv * (X : ℝ)) * dirichletPolyDiag X (sqHomCoeff P q c)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + C_mv * (X : ℝ) / T) * dirichletPolyDiag X (sqHomCoeff P q c) := by rw [← mul_assoc, hfac]
    _ ≤ (1 + C_mv * (X : ℝ) / T) * ((Nat.factorial q : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_lemma24_steinhaus_moment` on `P = {2, 3}`, `q = 2`. -/
example :
    E_rand ({2, 3} : Finset ℕ) (fun θ => ‖∑ p : ({2, 3} : Finset ℕ), (1 : ℂ) * steinhausX p θ‖ ^ (2 * 2)) ≤
      (Nat.factorial 2 : ℝ) * (∑ _p ∈ ({2, 3} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) ^ 2 := by
  refine bfh_lemma24_steinhaus_moment ?_ (fun _ => 1) 2
  intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

end MicroWindow.SeamC
