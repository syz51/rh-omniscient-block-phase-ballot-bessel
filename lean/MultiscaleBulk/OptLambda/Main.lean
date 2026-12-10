/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.Weight2F1Core
import MultiscaleBulk.OptLambda.Weight2F1AndVariance
import MultiscaleBulk.OptLambda.GenHarperSetup
import MultiscaleBulk.OptLambda.GenHarperBounds
import MultiscaleBulk.OptLambda.GenHarperSqShells
import MultiscaleBulk.OptLambda.GenHarperSqMajorant
import MultiscaleBulk.OptLambda.GenHarperPointwise
import MultiscaleBulk.OptLambda.GenHarperEvalHelpers
import MultiscaleBulk.OptLambda.GenHarperEvalCore
import MultiscaleBulk.OptLambda.GenHarperEvalReg2Branches
import MultiscaleBulk.OptLambda.GenHarperEvalReg2
import MultiscaleBulk.OptLambda.GenHarperEvalReg34
import MultiscaleBulk.OptLambda.GenHarperEval
import MultiscaleBulk.OptLambda.GenHarperDischarge
import MultiscaleBulk.OptLambda.OptLambdaHarperBulk
import MultiscaleBulk.OptLambda.WhitneyJumpHarper

/-!
# Paper B2-5 Wave 2 Track A — Master Barrel (`MultiscaleBulk.OptLambda.Main`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero `native_decide`,
zero analytic-bridge `structure`s, zero proxies) reusable optimal-`λ` & stopped-shift Harper + `BFM`
library for Paper B2-5 (`companion-result` + `companion-result`, `standalone-formalization`) and downstream Paper B2-2 Unified
(`standalone-formalization`):

1. **Exact `${}_2F_1` Weight Closure & Finite `L^1`-Variance `I(λ)`**
   (`Weight2F1Core`, `Weight2F1AndVariance`):
   `w_lambda_eq_2F1`, `w_lambda_bfh_lemma22_exp`, `w_lambda_bfh_lemma22`,
   `I_var_asymptotic`, `abel_mertens_lipschitz`, `prime_sum_w_lambda_sq_le_I_var`,
   `prime_sum_w_lambda_sq_le_I_var_large_x`, `abs_w_lambda_le_uniform`,
   `prime_sum_w_lambda_sq_le_uniform`.
2. **Reusable General-`(k, λ, C₂, M_w, β_K, r, ε)` Harper + `BFM` Engine**
   (`GenHarperSetup` through `GenHarperDischarge`):
   `gen_harper_pointwise_majorant`, `gen_harper_M_hor_subset_bound`,
   `gen_harper_J_neg_subset_bound`, `gen_harper_discharge_uniform_B_Whit`.
3. **Theorem 1(a) (`companion-result` Thm. 1(2)) — Fixed-`C₁` & Shrinking-Window Bulk Closures**
   (`OptLambdaHarperBulk`):
   `f146_M_hor_B_L_bound`, `f146_J_neg_B_L_bound`, `f146_J_neg_B_L_k1_O_T`,
   `f146_J_neg_B_W_bound`.
4. **Theorem 1(b) (`companion-result` Thm. 1(3)) — Optimal-`λ` Polynomial-Wall Closures**
   (`OptLambdaHarperBulk`):
   `f153_opt_lambda_poly_tail2_bound_gt_one`, `f153_opt_lambda_poly_tail2_bound`,
   `f153_opt_lambda_poly_tail2_bound_nonneg`.
5. **Theorem 2 (`companion-result` Thm. 2) — Stopped Harper Linear Whitney-Jump Wall on `B_Whit`**
   (`WhitneyJumpHarper`):
   `C2Lin_div_beta_whit_eq`, `f153_whitney_jump_linear_bound_uniform_T0`,
   `f153_whitney_jump_M_hor_bound_uniform_T0`, `f153_whitney_jump_linear_bound`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptHarper
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open MicroWindow.SeamC (primeSet)

namespace MultiscaleBulk.OptLambda

/-- **Master Wave 2 Track A Bundle (`b25_opt_lambda_harper_master_bundle`):**
Packages the five headline pure-Mathlib deliverables of `MultiscaleBulk.OptLambda`:
1. Exact `I(λ)` asymptotic `|I(λ) - (1/3) (log(1/λ))²| ≤ 19 log(1/λ) + 255` and prime-sum
   variance bound `∑_{p ≤ x} w_λ(log p / log x)² / p ≤ log log x + I(λ) + O(1)`;
2. `companion-result` Thm. 1(2) fixed-`C₁` bulk closure on `B_L(C₀, C₁)` (`M_hor_subset` and `J_neg_subset`);
3. `companion-result` Thm. 1(2) + Thm. 2(2) shrinking-window bulk closure on `B_W(M₀, C₀, C_H / L_2)`;
4. `companion-result` Thm. 1(3) optimal-`λ` polynomial-wall closure on `B_L(C₀, C₁)` for all `C₁ ≥ 2`
   (with `A_Har` strictly independent of `C₁`);
5. `companion-result` Thm. 2 `T₀`-uniform stopped Harper linear Whitney-jump wall on `B_Whit(C₀, C₁_base, B_*)`. -/
theorem b25_opt_lambda_harper_master_bundle {k M₀ C₀ C₁ C_H : ℝ} (hRH : RiemannHypothesis)
    (hk : (1 / 2 : ℝ) ≤ k) (hM₀ : 1 ≤ M₀) (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 < C_H) :
    (∀ {lam : ℝ}, 0 < lam → lam ≤ 1 / 2 →
      |I_var lam - (1 / 3 : ℝ) * (Real.log (1 / lam)) ^ 2| ≤
        19 * Real.log (1 / lam) + 255) ∧
    (∃ C_v : ℝ, 0 < C_v ∧
      ∀ {lam x : ℝ}, 0 < lam → lam ≤ 1 / 2 → 2 ≤ x → (Real.log (1 / lam)) ^ 2 ≤ Real.log x →
        ∑ p ∈ primeSet x, (w_lambda lam (Real.log (p : ℝ) / Real.log x)) ^ 2 / (p : ℝ) ≤
          Real.log (Real.log x) + I_var lam + C_v) ∧
    (∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        M_hor_subset k T (alpha0 T) (B_L T C₀ C₁) ≤ K_Har * T * (L_T T) ^ (1 + k ^ 2) ∧
        J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)) ∧
    (∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        J_neg_subset k T (B_W T M₀ C₀ (C_H / L_2 T)) ≤
          C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)) ∧
    (∃ A_Har : ℝ, 0 < A_Har ∧
      ∀ C₁' : ℝ, 2 ≤ C₁' →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset k T (B_L T C₀ C₁') ≤
            C₀ ^ k * Real.exp (A_Har * C₁' ^ (2 * k) * (Real.log C₁') ^ 8) *
              T * (L_T T) ^ ((k - 1) ^ 2)) ∧
    (∃ c₀ B_crit K₀ T₀ : ℝ, 0 < c₀ ∧ 0 < B_crit ∧ 0 < K₀ ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ B_star : ℝ, B_crit ≤ B_star →
        B_star ≤ c₀ * L_T T / (L_2 T) ^ 2 →
        J_neg_subset k T (B_Whit T C₀ C₁ B_star) ≤
          K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_star ^ (-(k ^ 2)) *
            Real.exp (2 * k * (C₁ + Real.pi) * B_star)) :=
  ⟨fun h0 h1 => I_var_asymptotic h0 h1,
   prime_sum_w_lambda_sq_le_I_var_large_x,
   f146_M_hor_and_J_neg_B_L_bound hRH (by linarith only [hk]) hC₀ hC₁,
   f146_J_neg_B_W_bound hRH (by linarith only [hk]) hM₀ hC₀ hCH,
   f153_opt_lambda_poly_tail2_bound hRH hk hC₀,
   f153_whitney_jump_linear_bound_uniform_T0 hRH (by linarith only [hk]) hC₀ hC₁⟩

/-! ## Master Concrete Non-Vacuity Witness -/

/-- Master non-vacuity witness exercising `w_lambda_eq_2F1`, `I_var_asymptotic`,
`C2Lin_div_beta_whit_eq`, and `b25_opt_lambda_harper_master_bundle` at `k = 1`. -/
example (hRH : RiemannHypothesis) :
    |I_var (1 / 2) - (1 / 3 : ℝ) * (Real.log (1 / (1 / 2 : ℝ))) ^ 2| ≤
      19 * Real.log (1 / (1 / 2 : ℝ)) + 255 ∧
    C2OptLam 10 lamUnit / (lamUnit / (2 * Real.pi * 5)) = (10 + Real.pi) * 5 ∧
    (∃ A_Har : ℝ, 0 < A_Har ∧
      ∀ C₁' : ℝ, 2 ≤ C₁' →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset 1 T (B_L T 200 C₁') ≤
            (200 : ℝ) ^ (1 : ℝ) * Real.exp (A_Har * C₁' ^ (2 * (1 : ℝ)) * (Real.log C₁') ^ 8) *
              T * (L_T T) ^ (((1 : ℝ) - 1) ^ 2)) :=
  let hB := b25_opt_lambda_harper_master_bundle (k := 1) (M₀ := 3) (C₀ := 200) (C₁ := 10) (C_H := 1)
    hRH (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
  ⟨hB.1 (by norm_num) le_rfl, C2Lin_div_beta_whit_eq 10 5, hB.2.2.2.2.1⟩

end MultiscaleBulk.OptLambda
