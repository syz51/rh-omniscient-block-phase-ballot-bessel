/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.GeneralRoofIBP
import MultiscaleBulk.OptLambda.GenHarperSqMajorant
import MultiscaleBulk.OptLambda.Weight2F1AndVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — Continuous-Abscissa Prime-Sum Variance & `σ`-Shifted Harper Blocks (`SigmaPrimeVar`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. **`prime_sum_c_prime_sigma_sq_le`:** Sharp continuous-abscissa diagonal variance bound:
   for all `1000 ≤ T`, `0 < lam`, `0 < σ ≤ 1/2`, `0 < β`, `2 ≤ T ^ β`:
   `∑_{p ≤ T^β} ‖c_prime (T^β) (sigmaShiftDelta T lam σ β) p‖² / p ≤ log (1 / σ) + 68 + 30 (10 + 2 Z_lam lam)²`!
   Crucially captures the `p^{-2σ}` decay past `p = exp(1 / σ)` so `exp(k² V) ≪ σ^{-k²}` uniformly across
   the entire top sliver `[L₂ - 11 L₃, L₂]`.
2. **`σ`-Shifted Harper Blocks & Prime-Square Majorant Definitions (`sigF`, `sigQ`, `sigExpCoeff`,
   `sigExpAboveCoeff`, `sigSqMajorantAt`, `P_x_eq_sum_sigF`, `norm_Q_sq_sig_tiny_le`,
   `norm_Q_sq_sig_all_le`, `exp_two_mul_P_x_le_sigExp`):**
   Reuses all grid/length/shell definitions from `B25OptLambdaHarper` with `sigmaShiftDelta T lam σ β`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambda
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg Z_lam_anti
   b_delta_prime_mul_rpow b_delta_prime_sq_mul_rpow g_lambda g_lambda_mul_exp_neg
   g_lambda_approx_uniform sum_log_div_prime_le)

namespace BallotBessel.TopSliver

noncomputable section

/-! ## 1. Coefficient Bounds & Continuous-Abscissa Prime-Sum Variance (`≤ log(1/σ) + S_var'`) -/

lemma norm_c_prime_sig_le {T lam σ β M_w : ℝ} {p : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hσ : 0 ≤ σ) (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) (hp : Nat.Prime p) (hpx : (p : ℝ) ≤ T ^ β)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) :
    ‖c_prime (T ^ β) (sigmaShiftDelta T lam σ β) p‖ ≤ M_w := by
  unfold c_prime
  rw [b_delta_prime_mul_rpow hp hpx, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  exact hMw _ _ (lam_le_sigmaShiftDelta_mul_log hT hlam hσ hβ) (div_pos hlp hlogx)
    ((div_le_one hlogx).mpr (Real.log_le_log (by exact_mod_cast hp.pos) hpx))

lemma norm_c_primeSq_sig_le {T lam σ β M_w : ℝ} {p : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hσ : 0 ≤ σ) (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) (hp : Nat.Prime p) (hpx : (p : ℝ) ^ 2 ≤ T ^ β)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) :
    ‖c_primeSq (T ^ β) (sigmaShiftDelta T lam σ β) p‖ ≤ M_w / 2 := by
  unfold c_primeSq
  rw [b_delta_prime_sq_mul_rpow hp hpx, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu1 : 2 * Real.log (p : ℝ) / Real.log (T ^ β) ≤ 1 := by
    rw [div_le_one hlogx]
    have hlog2 := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) 2) hpx
    rw [Real.log_pow] at hlog2; push_cast at hlog2; exact hlog2
  linarith [hMw _ _ (lam_le_sigmaShiftDelta_mul_log hT hlam hσ hβ) (div_pos (by linarith) hlogx) hu1]

lemma norm_c_primeSq_sig_small_le_one {T lam σ β : ℝ} {p : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hσ : 0 ≤ σ) (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) (hp : Nat.Prime p) (hpx : (p : ℝ) ^ 2 ≤ T ^ β)
    (hsmall : (2 * Real.log (p : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1) :
    ‖c_primeSq (T ^ β) (sigmaShiftDelta T lam σ β) p‖ ≤ 1 := by
  unfold c_primeSq
  rw [b_delta_prime_sq_mul_rpow hp hpx, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu1 : 2 * Real.log (p : ℝ) / Real.log (T ^ β) ≤ 1 := by
    rw [div_le_one hlogx]
    have hlog2 := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) 2) hpx
    rw [Real.log_pow] at hlog2; push_cast at hlog2; exact hlog2
  linarith [abs_w_lambda_small_u_le_two hlam (lam_le_sigmaShiftDelta_mul_log hT hlam hσ hβ)
    (div_pos (by linarith) hlogx) hu1 hsmall]

lemma norm_c_prime_sig_small_le_two {T lam σ β : ℝ} {p : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hσ : 0 ≤ σ) (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) (hp : Nat.Prime p) (hpx : (p : ℝ) ≤ T ^ β)
    (hsmall : (Real.log (p : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1) :
    ‖c_prime (T ^ β) (sigmaShiftDelta T lam σ β) p‖ ≤ 2 := by
  unfold c_prime
  rw [b_delta_prime_mul_rpow hp hpx, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  exact abs_w_lambda_small_u_le_two hlam (lam_le_sigmaShiftDelta_mul_log hT hlam hσ hβ)
    (div_pos hlp hlogx) ((div_le_one hlogx).mpr (Real.log_le_log (by exact_mod_cast hp.pos) hpx)) hsmall

set_option maxHeartbeats 400000 in
/-- **Continuous-Abscissa Prime-Sum Variance Bound (`≤ log (1 / σ) + S_var'`):**
Captures the `p^{-2σ}` decay past `p = exp(1 / σ)` using Chebyshev's `sum_log_div_prime_le` on
geometric shells `k ≤ σ log p < k + 1`. -/
theorem prime_sum_c_prime_sigma_sq_le {T lam σ β : ℝ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hσ0 : 0 < σ) (hσ_half : σ ≤ 1 / 2) (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) :
    ∑ p ∈ primeSet (T ^ β), ‖c_prime (T ^ β) (sigmaShiftDelta T lam σ β) p‖ ^ 2 / (p : ℝ) ≤
      Real.log (1 / σ) + (68 + 30 * (10 + 2 * Z_lam lam) ^ 2) := by
  set x : ℝ := T ^ β
  set δ : ℝ := sigmaShiftDelta T lam σ β
  set lam_eff : ℝ := δ * Real.log x
  set K : ℝ := 10 + 2 * Z_lam lam
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hle_lam : lam ≤ lam_eff := lam_le_sigmaShiftDelta_mul_log hT hlam hσ0.le hβ
  have hle0 : 0 < lam_eff := lt_of_lt_of_le hlam hle_lam
  have hK10 : 10 ≤ K := by dsimp only [K]; linarith [Z_lam_nonneg hlam]
  have hσ_le_δ : σ ≤ δ := by
    dsimp only [δ]; unfold sigmaShiftDelta
    have : 0 < Real.log T := Real.log_pos (by linarith)
    linarith [div_pos hlam (mul_pos hβ this)]
  have hterm : ∀ p ∈ primeSet x,
      ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤
        Real.exp (-(2 * σ * Real.log (p : ℝ))) / (p : ℝ) +
        (2 * K + K ^ 2) * (Real.log (p : ℝ) / (Real.log x * (p : ℝ))) := fun p hp => by
    have hpr := primeSet_prime x p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hpx : (p : ℝ) ≤ x :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    set u : ℝ := Real.log (p : ℝ) / Real.log x
    have hu0 : 0 < u := div_pos hlp hlogx
    have hu1 : u ≤ 1 := (div_le_one hlogx).mpr (Real.log_le_log hp_pos hpx)
    have hg := abs_le.mp (g_lambda_approx_uniform hle0 hu0 hu1)
    have hZ := Z_lam_anti hlam hle_lam
    have hZ_nn : 0 ≤ Z_lam lam_eff := Z_lam_nonneg hle0
    have h2uZ_nn : 0 ≤ 2 * u * (1 - u) * Z_lam lam_eff := mul_nonneg (by nlinarith) hZ_nn
    have h2uZ : 2 * u * (1 - u) * Z_lam lam_eff ≤ 2 * u * Z_lam lam :=
      (mul_le_mul_of_nonneg_right (by nlinarith) hZ_nn).trans (mul_le_mul_of_nonneg_left hZ (by positivity))
    have habs_g : |g_lambda lam_eff u| ≤ 1 + u * K := by dsimp only [K]; rw [abs_le]; constructor <;> linarith
    have hlu_eq : lam_eff * u = δ * Real.log (p : ℝ) := by dsimp only [lam_eff, u]; field_simp [hlogx.ne']
    have hexp_le : Real.exp (-(lam_eff * u)) ≤ Real.exp (-(σ * Real.log (p : ℝ))) := by
      rw [hlu_eq]; exact Real.exp_le_exp.mpr (by nlinarith)
    have habs_w : |w_lambda lam_eff u| ≤ (1 + u * K) * Real.exp (-(σ * Real.log (p : ℝ))) := by
      rw [← g_lambda_mul_exp_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul habs_g hexp_le (Real.exp_pos _).le (by positivity)
    have hsq_e : (Real.exp (-(σ * Real.log (p : ℝ)))) ^ 2 = Real.exp (-(2 * σ * Real.log (p : ℝ))) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have he1 : Real.exp (-(2 * σ * Real.log (p : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsq_w : w_lambda lam_eff u ^ 2 ≤ Real.exp (-(2 * σ * Real.log (p : ℝ))) + (2 * K + K ^ 2) * u := by
      have h1 : |w_lambda lam_eff u| ^ 2 ≤ ((1 + u * K) * Real.exp (-(σ * Real.log (p : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_w 2
      rw [sq_abs, mul_pow, hsq_e] at h1
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have h2 : (1 + u * K) ^ 2 ≤ 1 + (2 * K + K ^ 2) * u := by nlinarith [sq_nonneg K]
      have h3 : (1 + (2 * K + K ^ 2) * u) * Real.exp (-(2 * σ * Real.log (p : ℝ))) ≤
          Real.exp (-(2 * σ * Real.log (p : ℝ))) + (2 * K + K ^ 2) * u := by
        have hnn : 0 ≤ (2 * K + K ^ 2) * u := by positivity
        nlinarith
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans h3)
    have hc_sq : ‖c_prime x δ p‖ ^ 2 = w_lambda lam_eff u ^ 2 := by
      unfold c_prime; rw [b_delta_prime_mul_rpow hpr hpx, Complex.norm_real, Real.norm_eq_abs, abs_neg, sq_abs]
    rw [hc_sq]
    have hdiv := div_le_div_of_nonneg_right hsq_w hp_pos.le
    convert hdiv using 1; dsimp only [u]; field_simp [hp_pos.ne', hlogx.ne']
  -- Bound the tail sum `∑_{p ≤ x} exp(-2 σ log p) / p ≤ log (1 / σ) + 68`
  have hmain_sum : ∑ p ∈ primeSet x, Real.exp (-(2 * σ * Real.log (p : ℝ))) / (p : ℝ) ≤
      Real.log (1 / σ) + 68 := by
    set y : ℝ := Real.exp (1 / σ)
    have hy2 : 2 ≤ y := by
      have h1 : (2 : ℝ) ≤ 1 / σ := by rw [le_div_iff₀ hσ0]; linarith
      dsimp only [y]; linarith [Real.add_one_le_exp (1 / σ)]
    rw [← Finset.sum_filter_add_sum_filter_not (primeSet x) (fun p : ℕ => (p : ℝ) ≤ y)]
    -- Part 1: `p ≤ exp(1 / σ)`
    have hlo : ∑ p ∈ (primeSet x).filter (fun p : ℕ => (p : ℝ) ≤ y),
        Real.exp (-(2 * σ * Real.log (p : ℝ))) / (p : ℝ) ≤ Real.log (1 / σ) + 64 := by
      have hsub : (primeSet x).filter (fun p : ℕ => (p : ℝ) ≤ y) ⊆ primeSet y := fun p hp => by
        obtain ⟨hp1, hpy⟩ := Finset.mem_filter.mp hp
        have hpr := primeSet_prime x p hp1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hpy⟩, hpr⟩
      have h1 : ∀ p ∈ (primeSet x).filter (fun p : ℕ => (p : ℝ) ≤ y),
          Real.exp (-(2 * σ * Real.log (p : ℝ))) / (p : ℝ) ≤ (1 : ℝ) / (p : ℝ) := fun p hp => by
        have hpr := primeSet_prime x p (Finset.mem_filter.mp hp).1
        have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
        exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (Nat.cast_nonneg _)
      have hmert := sum_inv_prime_le hy2
      change ∑ p ∈ primeSet y, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log y) + 64 at hmert
      rw [show Real.log y = 1 / σ from Real.log_exp (1 / σ)] at hmert
      exact ((Finset.sum_le_sum h1).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)).trans hmert
    -- Part 2: `p > exp(1 / σ)` via geometric shells `k = ⌊σ log p⌋ ≥ 1`
    have hhi : ∑ p ∈ (primeSet x).filter (fun p : ℕ => ¬((p : ℝ) ≤ y)),
        Real.exp (-(2 * σ * Real.log (p : ℝ))) / (p : ℝ) ≤ 4 := by
      set P_hi := (primeSet x).filter (fun p : ℕ => ¬((p : ℝ) ≤ y))
      set N : ℕ := Nat.floor (σ * Real.log x)
      have hmap : ∀ p ∈ P_hi, Nat.floor (σ * Real.log (p : ℝ)) ∈ Finset.Icc 1 N := fun p hp => by
        obtain ⟨hp1, hgt⟩ := Finset.mem_filter.mp hp
        push Not at hgt
        have hpr := primeSet_prime x p hp1
        have hpx : (p : ℝ) ≤ x :=
          (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
            (Nat.floor_le (by linarith))
        have hlog_gt : 1 / σ < Real.log (p : ℝ) := by
          rw [← Real.log_exp (1 / σ)]; exact Real.log_lt_log (Real.exp_pos _) hgt
        have h1_lt : 1 < σ * Real.log (p : ℝ) := by
          have := mul_lt_mul_of_pos_left hlog_gt hσ0
          rwa [mul_one_div_cancel hσ0.ne'] at this
        have hle_x : σ * Real.log (p : ℝ) ≤ σ * Real.log x :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hpr.pos) hpx) hσ0.le
        exact Finset.mem_Icc.mpr ⟨Nat.le_floor (by norm_num; linarith), Nat.floor_mono hle_x⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      have hshell : ∀ k ∈ Finset.Icc 1 N,
          ∑ p ∈ P_hi.filter (fun p : ℕ => Nat.floor (σ * Real.log (p : ℝ)) = k),
            Real.exp (-(2 * σ * Real.log (p : ℝ))) / (p : ℝ) ≤ 5 * ((1 / 4 : ℝ) ^ k) := fun k hk => by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        set yk : ℝ := Real.exp (((k : ℝ) + 1) / σ)
        have hyk2 : 2 ≤ yk := by
          have h1 : (2 : ℝ) ≤ ((k : ℝ) + 1) / σ := by rw [le_div_iff₀ hσ0]; linarith
          dsimp only [yk]; linarith [Real.add_one_le_exp (((k : ℝ) + 1) / σ)]
        have hsub_k : P_hi.filter (fun p : ℕ => Nat.floor (σ * Real.log (p : ℝ)) = k) ⊆ primeSet yk := fun p hp => by
          obtain ⟨hp_hi, hfl⟩ := Finset.mem_filter.mp hp
          have hpr := primeSet_prime x p (Finset.mem_filter.mp hp_hi).1
          have hlt : σ * Real.log (p : ℝ) < (k : ℝ) + 1 := by
            rw [← hfl]; exact Nat.lt_floor_add_one _
          have hlog_lt : Real.log (p : ℝ) < ((k : ℝ) + 1) / σ := (lt_div_iff₀' hσ0).mpr hlt
          have hple : (p : ℝ) ≤ yk := by
            rw [← Real.exp_log (by exact_mod_cast hpr.pos : (0 : ℝ) < p)]
            exact Real.exp_le_exp.mpr hlog_lt.le
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hple⟩, hpr⟩
        have he2_ge4 : (4 : ℝ) ≤ Real.exp 2 := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have := pow_le_pow_left₀ (by norm_num) he1 2
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        have hterm_k : ∀ p ∈ P_hi.filter (fun p : ℕ => Nat.floor (σ * Real.log (p : ℝ)) = k),
            Real.exp (-(2 * σ * Real.log (p : ℝ))) / (p : ℝ) ≤
              ((1 / 4 : ℝ) ^ k * (σ / (k : ℝ))) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp => by
          obtain ⟨hp_hi, hfl⟩ := Finset.mem_filter.mp hp
          have hpr := primeSet_prime x p (Finset.mem_filter.mp hp_hi).1
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have hk_le : (k : ℝ) ≤ σ * Real.log (p : ℝ) := by
            rw [← hfl]; exact Nat.floor_le (mul_nonneg hσ0.le (Real.log_nonneg (by exact_mod_cast hpr.one_le)))
          have hexp_k : Real.exp (-(2 * σ * Real.log (p : ℝ))) ≤ (1 / 4 : ℝ) ^ k := by
            calc Real.exp (-(2 * σ * Real.log (p : ℝ)))
                ≤ Real.exp (-(2 * (k : ℝ))) := Real.exp_le_exp.mpr (by linarith)
              _ = (Real.exp (-2)) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
              _ ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le (by
                  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he2_ge4) k
          have h1_le : (1 : ℝ) ≤ (σ / (k : ℝ)) * Real.log (p : ℝ) := by
            rw [div_mul_eq_mul_div, one_le_div hk_pos]; exact hk_le
          have hnum : Real.exp (-(2 * σ * Real.log (p : ℝ))) ≤
              ((1 / 4 : ℝ) ^ k * (σ / (k : ℝ))) * Real.log (p : ℝ) := by
            calc Real.exp (-(2 * σ * Real.log (p : ℝ))) ≤ (1 / 4 : ℝ) ^ k * 1 := by linarith
              _ ≤ (1 / 4 : ℝ) ^ k * ((σ / (k : ℝ)) * Real.log (p : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1_le (by positivity)
              _ = _ := by ring
          calc Real.exp (-(2 * σ * Real.log (p : ℝ))) / (p : ℝ)
              ≤ (((1 / 4 : ℝ) ^ k * (σ / (k : ℝ))) * Real.log (p : ℝ)) / (p : ℝ) :=
                div_le_div_of_nonneg_right hnum hp_pos.le
            _ = _ := by ring
        have hcheb := sum_log_div_prime_le hyk2
        rw [show Real.log yk = ((k : ℝ) + 1) / σ from Real.log_exp _] at hcheb
        have hfac_le : (σ / (k : ℝ)) * (((k : ℝ) + 1) / σ + 6) ≤ 5 := by
          have h1 : (σ / (k : ℝ)) * (((k : ℝ) + 1) / σ + 6) = 1 + (1 + 6 * σ) / (k : ℝ) := by
            field_simp [hσ0.ne', hk_pos.ne']; ring
          rw [h1]
          have h2 : (1 + 6 * σ) / (k : ℝ) ≤ 4 := by
            rw [div_le_iff₀ hk_pos]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            nlinarith
          linarith
        calc _ ≤ ∑ p ∈ P_hi.filter (fun p : ℕ => Nat.floor (σ * Real.log (p : ℝ)) = k),
                ((1 / 4 : ℝ) ^ k * (σ / (k : ℝ))) * (Real.log (p : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm_k
          _ = ((1 / 4 : ℝ) ^ k * (σ / (k : ℝ))) *
                ∑ p ∈ P_hi.filter (fun p : ℕ => Nat.floor (σ * Real.log (p : ℝ)) = k), Real.log (p : ℝ) / (p : ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ((1 / 4 : ℝ) ^ k * (σ / (k : ℝ))) * ∑ p ∈ primeSet yk, Real.log (p : ℝ) / (p : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun p hp _ =>
                div_nonneg (Real.log_nonneg (by exact_mod_cast (primeSet_prime yk p hp).one_le)) (Nat.cast_nonneg _))
                (by positivity)
          _ ≤ ((1 / 4 : ℝ) ^ k * (σ / (k : ℝ))) * (((k : ℝ) + 1) / σ + 6) :=
              mul_le_mul_of_nonneg_left hcheb (by positivity)
          _ = (1 / 4 : ℝ) ^ k * ((σ / (k : ℝ)) * (((k : ℝ) + 1) / σ + 6)) := by ring
          _ ≤ (1 / 4 : ℝ) ^ k * 5 := mul_le_mul_of_nonneg_left hfac_le (by positivity)
          _ = 5 * ((1 / 4 : ℝ) ^ k) := by ring
      have hgeom : ∑ k ∈ Finset.Icc 1 N, (1 / 4 : ℝ) ^ k ≤ 1 / 3 := by
        have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
        have hsplit : ∑ k ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ k =
            (1 : ℝ) + ∑ k ∈ Finset.Icc 1 N, (1 / 4 : ℝ) ^ k := by
          have hun : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hun, Finset.sum_insert (by simp), pow_zero]
        have hgs := geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1) (N + 1)
        have hrew : ((1 / 4 : ℝ) ^ (N + 1) - 1) / (1 / 4 - 1) = 4 / 3 - (4 / 3) * (1 / 4 : ℝ) ^ (N + 1) := by ring
        rw [hrew] at hgs
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (N + 1)]
      calc _ ≤ ∑ k ∈ Finset.Icc 1 N, 5 * ((1 / 4 : ℝ) ^ k) := Finset.sum_le_sum hshell
        _ = 5 * ∑ k ∈ Finset.Icc 1 N, (1 / 4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ 5 * (1 / 3) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
        _ ≤ 4 := by norm_num
    linarith
  have hsum2 : ∑ p ∈ primeSet x, Real.log (p : ℝ) / (Real.log x * (p : ℝ)) ≤ 14 := by
    have hrew : ∑ p ∈ primeSet x, Real.log (p : ℝ) / (Real.log x * (p : ℝ)) =
        (1 / Real.log x) * ∑ p ∈ primeSet x, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log x := by linarith [Real.log_le_log (by norm_num) hx2, Real.log_two_gt_d9]
    calc (1 / Real.log x) * ∑ p ∈ primeSet x, Real.log (p : ℝ) / (p : ℝ)
        ≤ (1 / Real.log x) * (Real.log x + 6) := mul_le_mul_of_nonneg_left (sum_log_div_prime_le hx2) (by positivity)
      _ ≤ (1 / Real.log x) * (14 * Real.log x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 14 := by field_simp [hlogx.ne']
  calc ∑ p ∈ primeSet x, ‖c_prime x δ p‖ ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ primeSet x, (Real.exp (-(2 * σ * Real.log (p : ℝ))) / (p : ℝ) +
          (2 * K + K ^ 2) * (Real.log (p : ℝ) / (Real.log x * (p : ℝ)))) := Finset.sum_le_sum hterm
    _ = (∑ p ∈ primeSet x, Real.exp (-(2 * σ * Real.log (p : ℝ))) / (p : ℝ)) +
        (2 * K + K ^ 2) * ∑ p ∈ primeSet x, Real.log (p : ℝ) / (Real.log x * (p : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (Real.log (1 / σ) + 68) + (2 * K + K ^ 2) * 14 :=
        add_le_add hmain_sum (mul_le_mul_of_nonneg_left hsum2 (by positivity))
    _ ≤ Real.log (1 / σ) + (68 + 30 * K ^ 2) := by nlinarith

/-! ## 2. σ-Shifted Harper Definitions & 3-Branch Prime-Square Majorant -/

/-- Block-`i` prime Dirichlet polynomial at cutoff `x_ℓ` and continuous-abscissa shift `δ_σ`. -/
def sigF (β_K r lam σ : ℝ) (K : ℕ) (T : ℝ) (ℓ i : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ genBlock β_K r K T i,
    c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p * (p : ℂ) ^ (-s)

/-- Prime-square dyadic shell `m` at cutoff `x_ℓ` and continuous-abscissa shift `δ_σ`. -/
def sigQ (β_K r lam σ : ℝ) (K : ℕ) (T : ℝ) (ℓ m : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ sqShell (genCutoff β_K r K T ℓ) m,
    c_primeSq (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p *
      ((p ^ 2 : ℕ) : ℂ) ^ (-s)

/-- Multi-block truncated-exponential coefficient sequence at cutoff `x_ℓ` and shift `δ_σ`. -/
def sigExpCoeff (k' β_K r A_step M_w lam σ : ℝ) (K : ℕ) (T : ℝ) (ℓ : ℕ) : ℕ → ℂ :=
  multiExpCoeff (genBlock β_K r K T) k' (genR k' β_K r A_step M_w K)
    (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ))) (ℓ + 1)

/-- Above-shell truncated-exponential coefficient sequence (primes `> 2^{m+1}` in block `0`). -/
def sigExpAboveCoeff (k' β_K r A_step M_w lam σ : ℝ) (K : ℕ) (T : ℝ) (ℓ m : ℕ) : ℕ → ℂ :=
  multiExpCoeff (genBlockAbove β_K r K T m) k' (genR k' β_K r A_step M_w K)
    (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ))) (ℓ + 1)

/-- Unified 3-branch prime-square majorant at cutoff `x_ℓ` and continuous-abscissa shift `δ_σ`. -/
def sigSqMajorantAt (k β_K r A_step M_w lam σ ε : ℝ) (K : ℕ) (T : ℝ) (ℓ : ℕ) (s : ℂ) : ℝ :=
  let x := genCutoff β_K r K T ℓ
  let δ := sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)
  let m₀ := sqStart (3 * k)
  let m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
  let m_max := sqMax x
  Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) *
    ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
      (sigExpCoeff k β_K r A_step M_w lam σ K T ℓ) s‖ ^ 2 +
  ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
    Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
      ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
          (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) s‖ ^ 2 /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) +
  ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
    Real.exp (2 * k * M_w * L_2 T + 1) *
      ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
        (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) s‖ *
      ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
        (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) s‖ /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (genSqLargeR k M_w ε T m)

lemma P_x_eq_sum_sigF {β_K r lam σ T : ℝ} {K : ℕ} (hβ : 0 < β_K) (hr1 : 1 < r)
    (hT : 1 ≤ T) (hx0 : 2 ≤ genCutoff β_K r K T 0) (ℓ : ℕ) (s : ℂ) :
    P_x (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) s =
      ∑ i ∈ Finset.range (ℓ + 1), sigF β_K r lam σ K T ℓ i s := by
  unfold P_x sigF
  have hpart : primeSet (genCutoff β_K r K T ℓ) = (Finset.range (ℓ + 1)).biUnion (genBlock β_K r K T) := by
    have h1 := genBlock_biUnion_eq_primeSet hβ hr1 hT K hx0 ℓ
    exact h1.symm
  rw [hpart, Finset.sum_biUnion]
  intro i _ j _ hij
  exact genBlock_disjoint hβ hr1 hT K i j hij

lemma norm_Q_sq_sig_tiny_le {T lam σ β : ℝ} {m₀ : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hσ : 0 ≤ σ) (hβ : 0 < β) (hx2 : 2 ≤ T ^ β)
    (hsmall : (2 * Real.log ((2 ^ m₀ : ℕ) : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1)
    (t : ℝ) :
    ‖∑ p ∈ (primeSet (Real.sqrt (T ^ β))).filter (fun p => p ≤ 2 ^ m₀),
      c_primeSq (T ^ β) (sigmaShiftDelta T lam σ β) p *
        ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ (m₀ : ℝ) + 64 := by
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hsub : (primeSet (Real.sqrt (T ^ β))).filter (fun p => p ≤ 2 ^ m₀) ⊆
      primeSet (max 2 ((2 ^ m₀ : ℕ) : ℝ)) := fun p hp => by
    obtain ⟨hp1, hple⟩ := Finset.mem_filter.mp hp
    have hpr := primeSet_prime _ p hp1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, ?_⟩, hpr⟩
    exact Nat.le_floor ((by exact_mod_cast hple : (p : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ)).trans (le_max_right _ _))
  have hterm : ∀ p ∈ (primeSet (Real.sqrt (T ^ β))).filter (fun p => p ≤ 2 ^ m₀),
      ‖c_primeSq (T ^ β) (sigmaShiftDelta T lam σ β) p *
        ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ (1 : ℝ) / (p : ℝ) := fun p hp => by
    obtain ⟨hp1, hple⟩ := Finset.mem_filter.mp hp
    have hpr := primeSet_prime _ p hp1
    have hp_sq : (p : ℝ) ^ 2 ≤ T ^ β := by
      have h1 : (p : ℝ) ≤ Real.sqrt (T ^ β) :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2 : (p : ℝ) ≤ (⌊Real.sqrt (T ^ β)⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.sqrt_nonneg _))
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt (T ^ β)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = T ^ β := Real.sq_sqrt (by linarith)
    have hsm : (2 * Real.log (p : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1 := by
      have hlp := Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hple : (p : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ))
      have h1 : 2 * Real.log (p : ℝ) / Real.log (T ^ β) ≤ 2 * Real.log ((2 ^ m₀ : ℕ) : ℝ) / Real.log (T ^ β) :=
        div_le_div_of_nonneg_right (by linarith) hlogx.le
      exact (mul_le_mul_of_nonneg_right h1 (by linarith [Z_lam_nonneg hlam])).trans hsmall
    rw [norm_mul, norm_sq_cpow_half p hpr.one_le t]
    nlinarith [norm_c_primeSq_sig_small_le_one hT hlam hσ hβ hx2 hpr hp_sq hsm,
      show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  have hmert := sum_inv_prime_le (x := max 2 ((2 ^ m₀ : ℕ) : ℝ)) (le_max_left _ _)
  change ∑ p ∈ primeSet (max 2 ((2 ^ m₀ : ℕ) : ℝ)), (1 : ℝ) / (p : ℝ) ≤
    Real.log (Real.log (max 2 ((2 ^ m₀ : ℕ) : ℝ))) + 64 at hmert
  have hll : Real.log (Real.log (max 2 ((2 ^ m₀ : ℕ) : ℝ))) ≤ (m₀ : ℝ) := by
    have hmax : max 2 ((2 ^ m₀ : ℕ) : ℝ) ≤ Real.exp ((m₀ : ℝ) + 1) := by
      apply max_le
      · exact (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m₀]))
      · rw [Nat.cast_pow, Nat.cast_ofNat]
        have h2e := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1) m₀
        rw [← Real.exp_nat_mul, mul_one] at h2e
        exact h2e.trans (Real.exp_le_exp.mpr (by linarith))
    have hlog_le : Real.log (max 2 ((2 ^ m₀ : ℕ) : ℝ)) ≤ (m₀ : ℝ) + 1 :=
      (Real.log_le_log (by positivity) hmax).trans_eq (Real.log_exp _)
    have hlog_pos : 0 < Real.log (max 2 ((2 ^ m₀ : ℕ) : ℝ)) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_left _ _))
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  calc _ ≤ ∑ p ∈ (primeSet (Real.sqrt (T ^ β))).filter (fun p => p ≤ 2 ^ m₀), (1 : ℝ) / (p : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ ∑ p ∈ primeSet (max 2 ((2 ^ m₀ : ℕ) : ℝ)), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (m₀ : ℝ) + 64 := by linarith

lemma norm_Q_sq_sig_all_le {T lam σ β M_w : ℝ} (hT : 1000 ≤ T) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hx4 : 4 ≤ T ^ β) (hL2 : 64 ≤ L_2 T) (hMw1 : 1 ≤ M_w)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) (t : ℝ) :
    ‖Q_sq_x (T ^ β) (sigmaShiftDelta T lam σ β) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M_w * L_2 T := by
  have hx2 : 2 ≤ T ^ β := by linarith
  have hrt2 : 2 ≤ Real.sqrt (T ^ β) := by rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hx4
  have hterm : ∀ p ∈ primeSet (Real.sqrt (T ^ β)),
      ‖c_primeSq (T ^ β) (sigmaShiftDelta T lam σ β) p *
        ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ (M_w / 2) * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
    have hpr := primeSet_prime _ p hp
    have hp_sq : (p : ℝ) ^ 2 ≤ T ^ β := by
      have h1 : (p : ℝ) ≤ Real.sqrt (T ^ β) :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊Real.sqrt (T ^ β)⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.sqrt_nonneg _))
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt (T ^ β)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = T ^ β := Real.sq_sqrt (by linarith)
    rw [norm_mul, norm_sq_cpow_half p hpr.one_le t]
    exact mul_le_mul_of_nonneg_right (norm_c_primeSq_sig_le hT hlam hσ hβ hx2 hpr hp_sq hMw) (by positivity)
  have hmert := sum_inv_prime_le hrt2
  change ∑ p ∈ primeSet (Real.sqrt (T ^ β)), (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (Real.sqrt (T ^ β))) + 64 at hmert
  have hll : Real.log (Real.log (Real.sqrt (T ^ β))) ≤ L_2 T := by
    have h1 : Real.sqrt (T ^ β) ≤ T := by
      have hle : T ^ β ≤ T := (Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1).trans_eq (Real.rpow_one T)
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    exact Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by positivity) h1)
  calc _ ≤ ∑ p ∈ primeSet (Real.sqrt (T ^ β)), (M_w / 2) * ((1 : ℝ) / (p : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (M_w / 2) * ∑ p ∈ primeSet (Real.sqrt (T ^ β)), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (M_w / 2) * (L_2 T + 64) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ M_w * L_2 T := by nlinarith

lemma exp_two_mul_P_x_le_sigExp {k' β_K r A_step M_w lam σ T : ℝ} {K ℓ : ℕ}
    (hk : 0 < k') (hβ : 0 < β_K) (hr1 : 1 < r) (hr2 : r ≤ 2) (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (hT : 1000 ≤ T)
    (hx0 : 2 ≤ genCutoff β_K r K T 0) (hℓ : ℓ ≤ K) (s : ℂ)
    (hgood : ∀ i ≤ ℓ, ‖sigF β_K r lam σ K T ℓ i s‖ ≤ genA β_K r A_step M_w K i) :
    Real.exp (2 * k' * (P_x (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) s).re) ≤
      Real.exp 2 *
        ‖dirichletPolyAt (genExpLen k' β_K r A_step M_w K T ℓ)
          (sigExpCoeff k' β_K r A_step M_w lam σ K T ℓ) s‖ ^ 2 := by
  have hX : ∀ i n, isSmoothOn (genBlock β_K r K T i) n →
      n.primeFactorsList.length ≤ genR k' β_K r A_step M_w K i →
      n ≤ ⌊genCutoff β_K r K T i⌋₊ ^ genR k' β_K r A_step M_w K i :=
    fun i n hsm hlen => genSmooth_le_pow (genBlock_le_cutoff β_K r K T i)
      (Nat.le_floor (by norm_num; exact (by linarith : (1 : ℝ) ≤ genCutoff β_K r K T 0).trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le i)))) hsm hlen
  unfold genExpLen sigExpCoeff
  rw [dirichletPolyAt_multiExp (genBlock_prime β_K r K T) k' _ s hX (ℓ + 1),
    norm_prod, ← Finset.prod_pow, P_x_eq_sum_sigF hβ hr1 (by linarith) hx0 ℓ s,
    Complex.re_sum, Finset.mul_sum, Real.exp_sum]
  have hterm : ∀ i ∈ Finset.range (ℓ + 1),
      Real.exp (2 * k' * (sigF β_K r lam σ K T ℓ i s).re) ≤
        Real.exp (2 * Real.exp (-((genR k' β_K r A_step M_w K i : ℝ) / 2))) *
          ‖truncExp (genR k' β_K r A_step M_w K i)
            ((k' : ℂ) * ∑ p ∈ genBlock β_K r K T i,
              c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p * (p : ℂ) ^ (-s))‖ ^ 2 := by
    intro i hi
    have hiℓ : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hR2 : 2 ≤ genR k' β_K r A_step M_w K i := by unfold genR; omega
    have hz : ‖(k' : ℂ) * sigF β_K r lam σ K T ℓ i s‖ ≤ (genR k' β_K r A_step M_w K i : ℝ) / 10 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
      have h1 : k' * ‖sigF β_K r lam σ K T ℓ i s‖ ≤ k' * genA β_K r A_step M_w K i :=
        mul_le_mul_of_nonneg_left (hgood i hiℓ) hk.le
      have hβi_nn : 0 ≤ genBeta β_K r K i := (genBeta_pos hβ hr1 K i).le
      have hA_nn : 0 ≤ genA β_K r A_step M_w K i := by
        cases i with
        | zero => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _)
        | succ i => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _)
      have hR_ge : 20 * (k' + 1) * genA β_K r A_step M_w K i ≤ (genR k' β_K r A_step M_w K i : ℝ) := by
        unfold genR; have := Nat.le_ceil (20 * (k' + 1) * genA β_K r A_step M_w K i); push_cast; linarith
      nlinarith
    have htr := exp_two_re_le_truncExp_sq hR2 hz
    rw [Complex.re_ofReal_mul, ← mul_assoc] at htr
    rw [← neg_div]; exact htr
  calc ∏ i ∈ Finset.range (ℓ + 1), Real.exp (2 * k' * (sigF β_K r lam σ K T ℓ i s).re)
      ≤ ∏ i ∈ Finset.range (ℓ + 1), _ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hterm
    _ = _ := Finset.prod_mul_distrib
    _ ≤ Real.exp 2 * _ :=
        mul_le_mul_of_nonneg_right (gen_truncExp_prod_err hk hβ hr1 hr2 hA1 hMw1 hβ_small hℓ)
          (Finset.prod_nonneg fun _ _ => sq_nonneg _)


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `prime_sum_c_prime_sigma_sq_le` at `T = 1000, lam = 1, σ = 1/4, β = 1/2`. -/
example :
    ∑ p ∈ primeSet ((1000 : ℝ) ^ (1 / 2 : ℝ)),
      ‖c_prime ((1000 : ℝ) ^ (1 / 2 : ℝ)) (sigmaShiftDelta 1000 1 (1 / 4) (1 / 2)) p‖ ^ 2 / (p : ℝ) ≤
      Real.log (1 / (1 / 4 : ℝ)) + (68 + 30 * (10 + 2 * Z_lam 1) ^ 2) := by
  apply prime_sum_c_prime_sigma_sq_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1000 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 1000 by rw [Real.sqrt_eq_rpow]]
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

end BallotBessel.TopSliver
