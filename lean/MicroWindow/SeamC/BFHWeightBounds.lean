/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.F141CoreDefs

/-!
# companion-result Seam (c) — BFH Lemma 2.2: Uniform Weight Formula & Dyadic Bounds (`BFHWeightBounds`)

100% pure-Mathlib proof of `BFH` (`2610.27591v1`) Lemma 2.2:
- `Z_lam`: `log (1 / (1 - exp (-lam)))` and monotonicity / elementary bounds.
- `g_lambda_approx_uniform`: uniform approximation
  `|g_lambda lam u - 1 - 2 u (1 - u) Z_lam lam| ≤ 10 u` for ALL `lam > 0, u ∈ (0, 1]`.
- `abs_b_delta_prime_add_one_le`, `abs_b_delta_prime_sub_le`, `abs_b_delta_prime_sq_le`:
  explicit prime, difference, and prime-square coefficient bounds.
- `sigma_r_sq_le`: dyadic block variance bound `∑_{T^{r/W} < p ≤ T^{(r+1)/W}} ‖c_prime x δ p‖² / p
  ≤ (15 (J - r))² (1/r + 32 W / (r log T))`.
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

/-! ## 1. Auxiliary `Z_lam` Bounds -/

/-- Convenience shorthand `Z_lam lam = log (1 / (1 - exp (-lam)))` for `lam > 0`. -/
def Z_lam (lam : ℝ) : ℝ :=
  Real.log (1 / (1 - Real.exp (-lam)))

lemma Z_lam_nonneg {lam : ℝ} (hlam : 0 < lam) : 0 ≤ Z_lam lam := by
  unfold Z_lam
  have h1m : 0 < 1 - Real.exp (-lam) := one_sub_exp_neg_pos hlam
  exact Real.log_nonneg ((one_le_div h1m).mpr (by linarith [Real.exp_pos (-lam)]))

lemma Z_lam_le_log_one_add_inv {lam : ℝ} (hlam : 0 < lam) :
    Z_lam lam ≤ Real.log (1 + 1 / lam) := by
  unfold Z_lam
  have h1m : 0 < 1 - Real.exp (-lam) := one_sub_exp_neg_pos hlam
  refine Real.log_le_log (one_div_pos.mpr h1m) ?_
  rw [div_le_iff₀ h1m]
  have hexp : 1 + lam ≤ Real.exp lam := by linarith [Real.add_one_le_exp lam]
  have hneg : Real.exp (-lam) ≤ 1 / (1 + lam) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) hexp
  have h1m_ge : lam / (1 + lam) ≤ 1 - Real.exp (-lam) := by
    have hrew : 1 - 1 / (1 + lam) = lam / (1 + lam) := by field_simp [(by linarith : 1 + lam ≠ 0)]; ring
    linarith
  have hprod : (1 + 1 / lam) * (lam / (1 + lam)) = 1 := by
    field_simp [hlam.ne', (by linarith : 1 + lam ≠ 0)]; ring
  nlinarith [show 0 ≤ 1 + 1 / lam by positivity]

lemma Z_lam_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Z_lam b ≤ Z_lam a := by
  unfold Z_lam
  have h1a : 0 < 1 - Real.exp (-a) := one_sub_exp_neg_pos ha
  have h1b : 0 < 1 - Real.exp (-b) := one_sub_exp_neg_pos (lt_of_lt_of_le ha hab)
  refine Real.log_le_log (one_div_pos.mpr h1b) (one_div_le_one_div_of_le h1a ?_)
  linarith [Real.exp_le_exp.mpr (show -b ≤ -a by linarith)]

lemma Z_lam_le_one_of_ge_one {lam : ℝ} (hlam : 1 ≤ lam) : Z_lam lam ≤ 1 := by
  refine (Z_lam_anti zero_lt_one hlam).trans ?_
  unfold Z_lam
  have h1 : 1 / 2 ≤ 1 - Real.exp (-1) := by
    have he : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  have hfrac : 1 / (1 - Real.exp (-1)) ≤ 2 := by
    calc 1 / (1 - Real.exp (-1)) ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) h1
      _ = 2 := by norm_num
  calc Real.log (1 / (1 - Real.exp (-1))) ≤ Real.log 2 :=
        Real.log_le_log (one_div_pos.mpr (one_sub_exp_neg_pos zero_lt_one)) hfrac
    _ ≤ 1 := by linarith [Real.log_two_lt_d9]

/-! ## 2. BFH Lemma 2.2 — Uniform Weight Formula & Coefficient Bounds -/

/-- **BFH Lemma 2.2 (Uniform Weight Formula):**
For EVERY `lam > 0` and `u ∈ (0, 1]`,
`|g_lambda lam u - 1 - 2 * u * (1 - u) * Z_lam lam| ≤ 10 * u`. -/
theorem g_lambda_approx_uniform {lam u : ℝ} (hlam : 0 < lam) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |g_lambda lam u - 1 - 2 * u * (1 - u) * Z_lam lam| ≤ 10 * u := by
  set q : ℝ := Real.exp (-lam)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := exp_neg_lt_one hlam
  have hpow_q : ∀ j : ℕ, Real.exp (-(lam * (j : ℝ))) = q ^ j := fun j => by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsumm := summable_w_lambda_term hlam hu0 hu1
  by_cases hlam1 : 1 ≤ lam
  · have hq_le : q ≤ 1 / 2 := by
      dsimp only [q]
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        _ ≤ Real.exp lam := Real.exp_le_exp.mpr hlam1
    have hsplit : g_lambda lam u = u * w_lambda_term lam u 0 + u * ∑' k : ℕ, w_lambda_term lam u (k + 1) := by
      unfold g_lambda; rw [hsumm.tsum_eq_zero_add, mul_add]
    have h0_eq : u * w_lambda_term lam u 0 - 1 = -(u * Real.exp (-(2 * lam * (1 - u))) / (2 - u)) := by
      unfold w_lambda_term; simp only [Nat.cast_zero, zero_add, mul_zero, neg_zero, Real.exp_zero,
        add_zero, one_mul, mul_one]
      field_simp [hu0.ne', (show 2 - u ≠ 0 by linarith)]; ring
    have h0_abs : |u * w_lambda_term lam u 0 - 1| ≤ u := by
      rw [h0_eq, abs_neg, abs_div, abs_mul, abs_of_pos hu0, abs_of_pos (Real.exp_pos _),
        abs_of_pos (show 0 < 2 - u by linarith)]
      have he1 : Real.exp (-(2 * lam * (1 - u))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hden : (1 : ℝ) ≤ 2 - u := by linarith
      calc u * Real.exp (-(2 * lam * (1 - u))) / (2 - u)
          ≤ u * 1 / 1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he1 hu0.le) one_pos hden
        _ = u := by ring
    have htail_nn : 0 ≤ ∑' k : ℕ, w_lambda_term lam u (k + 1) :=
      tsum_nonneg fun k => w_lambda_term_nonneg hlam hu0 hu1 (k + 1)
    have hdom : HasSum (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ (k + 1)) 2 := by
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 : ℝ)
      convert h using 1
      · ext k; rw [pow_succ']; ring
      · norm_num
    have htail_le : ∑' k : ℕ, w_lambda_term lam u (k + 1) ≤ 2 := by
      rw [← hdom.tsum_eq]
      refine Summable.tsum_le_tsum (fun k => ?_) (hsumm.comp_injective Nat.succ_injective) hdom.summable
      refine (w_lambda_term_le_pos_part hu1 (k + 1)).trans ?_
      have hrat : (((k + 1 : ℕ) : ℝ) + 1) / (u + ((k + 1 : ℕ) : ℝ)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; push_cast; linarith
      exact mul_le_mul hrat (pow_le_pow_left₀ hq0.le hq_le (k + 1)) (pow_nonneg hq0.le _) (by norm_num)
    have hZ_bd : 0 ≤ 2 * u * (1 - u) * Z_lam lam ∧ 2 * u * (1 - u) * Z_lam lam ≤ 2 * u := by
      refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0.le) (by linarith)) (Z_lam_nonneg hlam), ?_⟩
      have hZ1 := Z_lam_le_one_of_ge_one hlam1
      have h1u : 1 - u ≤ 1 := by linarith
      have hZ0 : 0 ≤ Z_lam lam := Z_lam_nonneg hlam
      calc 2 * u * (1 - u) * Z_lam lam ≤ 2 * u * 1 * 1 := by
            nlinarith [mul_nonneg hu0.le (show 0 ≤ 1 - u by linarith)]
        _ = 2 * u := by ring
    rw [hsplit]
    have h1 := (abs_le.mp h0_abs).1
    have h2 := (abs_le.mp h0_abs).2
    rw [abs_le]; constructor <;> nlinarith
  · push Not at hlam1
    let t1 : ℕ → ℝ := fun j => ((j : ℝ) + 1) * q ^ j / (u + (j : ℝ))
    let t2 : ℕ → ℝ := fun j => ((j : ℝ) + 1) * q ^ (j + 2) / ((j : ℝ) + 2 - u)
    have ht1_summ : Summable t1 := by
      refine Summable.of_nonneg_of_le (fun j => by dsimp only [t1]; positivity) (fun j => ?_)
        ((summable_geometric_of_lt_one hq0.le hq1).mul_left (max (1 / u) 2))
      dsimp only [t1]
      rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0.le j)
      cases j with
      | zero => simp
      | succ k =>
        have h2 : (((k + 1 : ℕ) : ℝ) + 1) / (u + ((k + 1 : ℕ) : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; push_cast; linarith
        exact h2.trans (le_max_right _ _)
    have ht2_summ : Summable t2 := by
      refine Summable.of_nonneg_of_le (fun j => by dsimp only [t2]; exact div_nonneg (by positivity) (by linarith))
        (fun j => ?_) ((summable_geometric_of_lt_one hq0.le hq1).mul_left (q ^ 2))
      dsimp only [t2]
      have hrat : ((j : ℝ) + 1) / ((j : ℝ) + 2 - u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc ((j : ℝ) + 1) * q ^ (j + 2) / ((j : ℝ) + 2 - u)
          = (((j : ℝ) + 1) / ((j : ℝ) + 2 - u)) * (q ^ 2 * q ^ j) := by rw [pow_add]; ring
        _ ≤ 1 * (q ^ 2 * q ^ j) := mul_le_mul_of_nonneg_right hrat (by positivity)
        _ = q ^ 2 * q ^ j := one_mul _
    have hw_eq : ∀ j : ℕ, w_lambda_term lam u j = t1 j - Real.exp (2 * lam * u) * t2 j := fun j => by
      unfold w_lambda_term; dsimp only [t1, t2]
      rw [hpow_q j]
      have hexp : q ^ j * Real.exp (-(2 * lam * (1 - u))) = Real.exp (2 * lam * u) * q ^ (j + 2) := by
        dsimp only [q]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; push_cast; ring
      calc ((j : ℝ) + 1) * q ^ j * (1 / (u + (j : ℝ)) - Real.exp (-(2 * lam * (1 - u))) / ((j : ℝ) + 2 - u))
          = ((j : ℝ) + 1) * q ^ j / (u + (j : ℝ)) -
              ((j : ℝ) + 1) * (q ^ j * Real.exp (-(2 * lam * (1 - u)))) / ((j : ℝ) + 2 - u) := by ring
        _ = ((j : ℝ) + 1) * q ^ j / (u + (j : ℝ)) -
              Real.exp (2 * lam * u) * (((j : ℝ) + 1) * q ^ (j + 2) / ((j : ℝ) + 2 - u)) := by
            rw [hexp]; ring
    have htsum_split : ∑' j : ℕ, w_lambda_term lam u j =
        t1 0 + t1 1 + (∑' k : ℕ, (t1 (k + 2) - t2 k)) - (Real.exp (2 * lam * u) - 1) * (∑' j : ℕ, t2 j) := by
      have h1 : ∑' j : ℕ, w_lambda_term lam u j = (∑' j : ℕ, t1 j) - Real.exp (2 * lam * u) * (∑' j : ℕ, t2 j) := by
        rw [tsum_congr hw_eq, ht1_summ.tsum_sub (ht2_summ.mul_left _), tsum_mul_left]
      have h2 : ∑' j : ℕ, t1 j = t1 0 + t1 1 + ∑' k : ℕ, t1 (k + 2) := by
        rw [ht1_summ.tsum_eq_zero_add]
        have hs1 : Summable (fun b : ℕ => t1 (b + 1)) := ht1_summ.comp_injective Nat.succ_injective
        rw [hs1.tsum_eq_zero_add]
        ring
      have h3 : (∑' k : ℕ, t1 (k + 2)) - (∑' k : ℕ, t2 k) = ∑' k : ℕ, (t1 (k + 2) - t2 k) :=
        ((ht1_summ.comp_injective (add_left_injective 2)).tsum_sub ht2_summ).symm
      linarith
    have ht1_0 : u * t1 0 = 1 := by dsimp only [t1]; simp [hu0.ne']
    have ht1_1_bd : 0 ≤ t1 1 ∧ t1 1 ≤ 2 := by
      dsimp only [t1]; refine ⟨by positivity, ?_⟩
      have h1 : (2 : ℝ) * q / (u + 1) ≤ 2 * 1 / 1 :=
        div_le_div₀ (by positivity) (by nlinarith) one_pos (by linarith)
      norm_num; linarith
    have ht2_err_bd : 0 ≤ (Real.exp (2 * lam * u) - 1) * (∑' j : ℕ, t2 j) ∧
        (Real.exp (2 * lam * u) - 1) * (∑' j : ℕ, t2 j) ≤ 2 := by
      have ht2_nn : 0 ≤ ∑' j : ℕ, t2 j :=
        tsum_nonneg fun j => div_nonneg (by positivity) (by linarith)
      have he_nn : 0 ≤ Real.exp (2 * lam * u) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
      refine ⟨mul_nonneg he_nn ht2_nn, ?_⟩
      have ht2_le : ∑' j : ℕ, t2 j ≤ q ^ 2 / (1 - q) := by
        have hg := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (q ^ 2)
        have hle := Summable.tsum_le_tsum (fun j => show t2 j ≤ q ^ 2 * q ^ j by
          dsimp only [t2]
          have hrat : ((j : ℝ) + 1) / ((j : ℝ) + 2 - u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc ((j : ℝ) + 1) * q ^ (j + 2) / ((j : ℝ) + 2 - u)
              = (((j : ℝ) + 1) / ((j : ℝ) + 2 - u)) * (q ^ 2 * q ^ j) := by rw [pow_add]; ring
            _ ≤ 1 * (q ^ 2 * q ^ j) := mul_le_mul_of_nonneg_right hrat (by positivity)
            _ = q ^ 2 * q ^ j := one_mul _) ht2_summ hg.summable
        rwa [hg.tsum_eq, ← div_eq_mul_inv] at hle
      have he_le : Real.exp (2 * lam * u) - 1 ≤ Real.exp (2 * lam) - 1 := by
        linarith [Real.exp_le_exp.mpr (show 2 * lam * u ≤ 2 * lam by nlinarith)]
      have hprod_eq : (Real.exp (2 * lam) - 1) * (q ^ 2 / (1 - q)) = 1 + q := by
        have hq2_eq : Real.exp (2 * lam) * q ^ 2 = 1 := by
          dsimp only [q]; rw [sq, ← Real.exp_add, ← Real.exp_add]
          rw [show 2 * lam + (-lam + -lam) = 0 by ring, Real.exp_zero]
        have h1mq : 1 - q ≠ 0 := by linarith
        field_simp [h1mq]
        nlinarith [hq2_eq]
      calc (Real.exp (2 * lam * u) - 1) * (∑' j : ℕ, t2 j)
          ≤ (Real.exp (2 * lam) - 1) * (q ^ 2 / (1 - q)) := mul_le_mul he_le ht2_le ht2_nn (by linarith)
        _ = 1 + q := hprod_eq
        _ ≤ 2 := by linarith
    let mainTerm : ℕ → ℝ := fun k => 2 * (1 - u) * (q ^ (k + 2) / ((k : ℝ) + 2))
    let remTerm : ℕ → ℝ := fun k => (t1 (k + 2) - t2 k) - mainTerm k
    have hmain_hasSum : HasSum (fun k : ℕ => q ^ (k + 1) / ((k : ℝ) + 1)) (Z_lam lam) := by
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := q) (by rw [abs_of_pos hq0]; exact hq1)
      have hval : -Real.log (1 - q) = Z_lam lam := by
        unfold Z_lam; rw [one_div, Real.log_inv]
      rwa [hval] at h
    have hmain_k2 : HasSum mainTerm (2 * (1 - u) * (Z_lam lam - q)) := by
      have hshift : HasSum (fun k : ℕ => q ^ (k + 2) / ((k : ℝ) + 2)) (Z_lam lam - q) := by
        have h0 := hmain_hasSum.summable.tsum_eq_zero_add
        rw [hmain_hasSum.tsum_eq] at h0
        have h0val : q ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) = q := by simp
        rw [h0val] at h0
        have hs : Summable (fun k : ℕ => q ^ (k + 2) / ((k : ℝ) + 2)) := by
          convert hmain_hasSum.summable.comp_injective Nat.succ_injective using 1
          ext k; simp only [Function.comp_apply, Nat.succ_eq_add_one]; push_cast; ring
        have hts : ∑' k : ℕ, q ^ (k + 2) / ((k : ℝ) + 2) = Z_lam lam - q := by
          have heq : (∑' k : ℕ, q ^ (k + 2) / ((k : ℝ) + 2)) =
              ∑' k : ℕ, q ^ (k + 1 + 1) / (((k + 1 : ℕ) : ℝ) + 1) := by
            refine tsum_congr fun k => ?_; push_cast; ring
          rw [heq]; linarith
        rw [← hts]; exact hs.hasSum
      exact hshift.mul_left (2 * (1 - u))
    have hrem_bd : ∀ k : ℕ, 0 ≤ remTerm k ∧ remTerm k ≤ 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := fun k => by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hden1 : 0 < u + ((k : ℝ) + 2) := by positivity
      have hden2 : 0 < ((k : ℝ) + 2) - u := by linarith
      have halg : t1 (k + 2) - t2 k =
          2 * (1 - u) * (((k : ℝ) + 2) / (((k : ℝ) + 2) ^ 2 - u ^ 2)) * q ^ (k + 2) := by
        dsimp only [t1, t2]; push_cast
        have hsq : ((k : ℝ) + 2) ^ 2 - u ^ 2 = (u + ((k : ℝ) + 2)) * (((k : ℝ) + 2) - u) := by ring
        rw [hsq]
        field_simp [hden1.ne', hden2.ne']
        ring
      have hrem_eq : remTerm k =
          2 * (1 - u) * (u ^ 2 / (((k : ℝ) + 2) * (((k : ℝ) + 2) ^ 2 - u ^ 2))) * q ^ (k + 2) := by
        dsimp only [remTerm, mainTerm]; rw [halg]
        have hsq_pos : 0 < ((k : ℝ) + 2) ^ 2 - u ^ 2 := by nlinarith
        field_simp [hk2.ne', hsq_pos.ne']
        ring
      rw [hrem_eq]
      have hsq_pos : 0 < ((k : ℝ) + 2) ^ 2 - u ^ 2 := by nlinarith
      refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (div_nonneg (sq_nonneg u) (by positivity)))
        (pow_nonneg hq0.le _), ?_⟩
      have h1u : 1 - u ≤ 1 := by linarith
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have hqpow : q ^ (k + 2) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hden_ge : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) * (((k : ℝ) + 2) ^ 2 - u ^ 2) := by
        nlinarith [sq_nonneg (k : ℝ)]
      have hfrac : u ^ 2 / (((k : ℝ) + 2) * (((k : ℝ) + 2) ^ 2 - u ^ 2)) ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
        div_le_div₀ zero_le_one hu2 (by positivity) hden_ge
      have htel : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
        field_simp [hk1.ne', hk2.ne']; ring
      rw [← htel]
      calc 2 * (1 - u) * (u ^ 2 / (((k : ℝ) + 2) * (((k : ℝ) + 2) ^ 2 - u ^ 2))) * q ^ (k + 2)
          ≤ 2 * 1 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * 1 := by
            apply mul_le_mul _ hqpow (pow_nonneg hq0.le _) (by positivity)
            exact mul_le_mul (by linarith) hfrac (by positivity) (by norm_num)
        _ = 2 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by ring
    have htel_hasSum : HasSum (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) 2 := by
      have h1 : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le hk1 (by linarith)
          linarith)]
        have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
            1 - 1 / ((n : ℝ) + 1) := fun n => by
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hpart]
        have hlim : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using hlim
      simpa using h1.mul_left 2
    have hrem_summ : Summable remTerm :=
      Summable.of_nonneg_of_le (fun k => (hrem_bd k).1) (fun k => (hrem_bd k).2) htel_hasSum.summable
    have hrem_sum_bd : 0 ≤ ∑' k : ℕ, remTerm k ∧ ∑' k : ℕ, remTerm k ≤ 2 := by
      refine ⟨tsum_nonneg fun k => (hrem_bd k).1, ?_⟩
      rw [← htel_hasSum.tsum_eq]
      exact Summable.tsum_le_tsum (fun k => (hrem_bd k).2) hrem_summ htel_hasSum.summable
    have hpair_eq : ∑' k : ℕ, (t1 (k + 2) - t2 k) = 2 * (1 - u) * (Z_lam lam - q) + ∑' k : ℕ, remTerm k := by
      have heq : (fun k : ℕ => t1 (k + 2) - t2 k) = fun k => mainTerm k + remTerm k := by
        ext k; dsimp only [remTerm]; ring
      rw [heq, hmain_k2.summable.tsum_add hrem_summ, hmain_k2.tsum_eq]
    have hg_eq : g_lambda lam u - 1 - 2 * u * (1 - u) * Z_lam lam =
        u * (t1 1 + (∑' k : ℕ, remTerm k) - 2 * (1 - u) * q -
          (Real.exp (2 * lam * u) - 1) * (∑' j : ℕ, t2 j)) := by
      unfold g_lambda; rw [htsum_split, hpair_eq]; linear_combination ht1_0
    rw [hg_eq, abs_mul, abs_of_pos hu0]
    have hinner : |t1 1 + (∑' k : ℕ, remTerm k) - 2 * (1 - u) * q -
        (Real.exp (2 * lam * u) - 1) * (∑' j : ℕ, t2 j)| ≤ 10 := by
      have h2q : 0 ≤ 2 * (1 - u) * q ∧ 2 * (1 - u) * q ≤ 2 := ⟨by nlinarith, by nlinarith⟩
      rw [abs_le]; constructor <;> linarith [ht1_1_bd.1, ht1_1_bd.2, hrem_sum_bd.1, hrem_sum_bd.2,
        ht2_err_bd.1, ht2_err_bd.2]
    nlinarith

/-- Uniform upper bound on `g_lambda lam u` for all `lam > 0, u ∈ (0, 1]`. -/
lemma g_lambda_bounds {lam u : ℝ} (hlam : 0 < lam) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ g_lambda lam u ∧ g_lambda lam u ≤ 1 + 10 * u + 2 * u * (1 - u) * Z_lam lam := by
  refine ⟨?_, ?_⟩
  · unfold g_lambda
    exact mul_nonneg hu0.le (tsum_nonneg fun j => w_lambda_term_nonneg hlam hu0 hu1 j)
  · have h := (abs_le.mp (g_lambda_approx_uniform hlam hu0 hu1)).2
    linarith

/-- Uniform upper bound on `w_lambda lam u` for ALL `lam > 0, u ∈ (0, 1]`. -/
lemma w_lambda_le_uniform {lam u : ℝ} (hlam : 0 < lam) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    w_lambda lam u ≤ 1 + 10 * u + 2 * u * (1 - u) * Z_lam lam := by
  rw [← g_lambda_mul_exp_neg]
  have he1 : Real.exp (-(lam * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hg := g_lambda_bounds hlam hu0 hu1
  calc g_lambda lam u * Real.exp (-(lam * u))
      ≤ g_lambda lam u * 1 := mul_le_mul_of_nonneg_left he1 hg.1
    _ = g_lambda lam u := mul_one _
    _ ≤ 1 + 10 * u + 2 * u * (1 - u) * Z_lam lam := hg.2

/-- **BFH Lem. 2.2 Prime Coefficient Bound:**
For prime `p ≤ x`, `δ > 0`, `|b_delta p x δ + 1| ≤ (log p / log x) * (10 + 2 * Z_lam (δ * log x))`
and `|b_delta p x δ| ≤ 1 + 10 u + 2 u (1 - u) Z_lam (δ log x)`. -/
theorem abs_b_delta_prime_add_one_le {p : ℕ} {x δ : ℝ} (hp : Nat.Prime p) (hpx : (p : ℝ) ≤ x) (hδ : 0 < δ) :
    |b_delta p x δ + 1| ≤ (Real.log (p : ℝ) / Real.log x) * (10 + 2 * Z_lam (δ * Real.log x)) ∧
    |b_delta p x δ| ≤ 1 + 10 * (Real.log (p : ℝ) / Real.log x) +
      2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hx_gt1 : 1 < x := lt_of_lt_of_le (by exact_mod_cast hp.one_lt) hpx
  have hL : 0 < Real.log x := Real.log_pos hx_gt1
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < Real.log (p : ℝ) / Real.log x := div_pos hlp hL
  have hu1 : Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one hL).mpr (Real.log_le_log hp_pos hpx)
  have hlam : 0 < δ * Real.log x := mul_pos hδ hL
  have hb_eq : b_delta p x δ = -g_lambda (δ * Real.log x) (Real.log (p : ℝ) / Real.log x) := by
    unfold b_delta a_delta
    have hcond : 2 ≤ p ∧ (p : ℝ) ≤ x := ⟨hp.two_le, hpx⟩
    simp only [hcond, and_self, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hp]
    field_simp [hlp.ne']
  rw [hb_eq]
  have happ := g_lambda_approx_uniform hlam hu0 hu1
  have hgb := g_lambda_bounds hlam hu0 hu1
  set u := Real.log (p : ℝ) / Real.log x
  set Z := Z_lam (δ * Real.log x)
  have hZ0 : 0 ≤ Z := Z_lam_nonneg hlam
  refine ⟨?_, ?_⟩
  · have hrew : -g_lambda (δ * Real.log x) u + 1 =
        -(g_lambda (δ * Real.log x) u - 1 - 2 * u * (1 - u) * Z) - 2 * u * (1 - u) * Z := by ring
    rw [hrew]
    have h1 := (abs_le.mp happ).1
    have h2 := (abs_le.mp happ).2
    have h1u : 0 ≤ 1 - u ∧ 1 - u ≤ 1 := ⟨by linarith, by linarith⟩
    have hterm : 0 ≤ 2 * u * (1 - u) * Z ∧ 2 * u * (1 - u) * Z ≤ 2 * u * Z :=
      ⟨by positivity, by
        have h1 : u * (1 - u) ≤ u := by nlinarith
        nlinarith [mul_nonneg (show 0 ≤ 2 * u by positivity) hZ0]⟩
    rw [abs_le]; constructor <;> nlinarith
  · rw [abs_neg, abs_of_nonneg hgb.1]
    exact hgb.2

/-- **BFH Lem. 2.2 Prime Difference Bound:**
For `p ≤ x ≤ y` and `δ > 0`, `|b_delta p y δ - b_delta p x δ| ≤ (log p / log x) * (20 + 2 Z_x + 2 Z_y)`. -/
theorem abs_b_delta_prime_sub_le {p : ℕ} {x y δ : ℝ} (hp : Nat.Prime p)
    (hpx : (p : ℝ) ≤ x) (hxy : x ≤ y) (hδ : 0 < δ) :
    |b_delta p y δ - b_delta p x δ| ≤
      (Real.log (p : ℝ) / Real.log x) * (20 + 2 * Z_lam (δ * Real.log x) + 2 * Z_lam (δ * Real.log y)) := by
  have hx_gt1 : 1 < x := lt_of_lt_of_le (by exact_mod_cast hp.one_lt) hpx
  have hLx : 0 < Real.log x := Real.log_pos hx_gt1
  have hLy : 0 < Real.log y := Real.log_pos (lt_of_lt_of_le hx_gt1 hxy)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have h1 := (abs_b_delta_prime_add_one_le hp hpx hδ).1
  have h2 := (abs_b_delta_prime_add_one_le hp (hpx.trans hxy) hδ).1
  have hdiv_le : Real.log (p : ℝ) / Real.log y ≤ Real.log (p : ℝ) / Real.log x :=
    div_le_div_of_nonneg_left hlp.le hLx (Real.log_le_log (by linarith) hxy)
  have h2' : |b_delta p y δ + 1| ≤
      (Real.log (p : ℝ) / Real.log x) * (10 + 2 * Z_lam (δ * Real.log y)) :=
    h2.trans (mul_le_mul_of_nonneg_right hdiv_le (by linarith [Z_lam_nonneg (mul_pos hδ hLy)]))
  have htri : |b_delta p y δ - b_delta p x δ| ≤ |b_delta p y δ + 1| + |b_delta p x δ + 1| := by
    have heq : b_delta p y δ - b_delta p x δ = (b_delta p y δ + 1) - (b_delta p x δ + 1) := by ring
    rw [heq]; exact abs_sub _ _
  linarith

/-- **BFH Lem. 2.2 Prime-Square Coefficient Bound:**
For prime `p ≤ √x` and `δ > 0`,
`|b_delta (p²) x δ| ≤ 1/2 + 5 (2 log p / log x) + (2 log p / log x)(1 - 2 log p / log x) Z_lam (δ log x)`. -/
lemma abs_b_delta_prime_sq_le {p : ℕ} {x δ : ℝ} (hp : Nat.Prime p) (hpx : (p : ℝ) ^ 2 ≤ x) (hδ : 0 < δ) :
    |b_delta (p ^ 2) x δ| ≤
      1 / 2 + 5 * (2 * Real.log (p : ℝ) / Real.log x) +
        (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) := by
  have hx_gt1 : 1 < x := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    linarith
  have hL : 0 < Real.log x := Real.log_pos hx_gt1
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2lp : 2 * Real.log (p : ℝ) ≤ Real.log x := by
    rw [show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (pow_pos hp_pos 2) hpx
  have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log x := div_pos (by linarith) hL
  have hu1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one hL).mpr h2lp
  have hb_eq : b_delta (p ^ 2) x δ = -(1 / 2 : ℝ) * g_lambda (δ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) := by
    unfold b_delta a_delta
    have hp2_2 : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
    have hp2_x : ((p ^ 2 : ℕ) : ℝ) ≤ x := by simpa [Nat.cast_pow] using hpx
    have hcond : 2 ≤ p ^ 2 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ x := ⟨hp2_2, hp2_x⟩
    rw [ite_eq_left hcond, ArithmeticFunction.vonMangoldt_apply_pow (by omega : 2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
    push_cast; field_simp [hlp.ne']
  rw [hb_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hgb := g_lambda_bounds (mul_pos hδ hL) hu0 hu1
  rw [abs_of_nonneg hgb.1]; linarith [hgb.2]

/-- **BFH Lem. 2.2 Dyadic Block Coefficient & Variance Bound (`Q_r^{(1)}`):**
On `T^{r/W} < p ≤ T^{(r+1)/W}` (`1 ≤ r < J`, `m = J - r`, `x = T^{J/W}`), if `Z_lam (δ log x) ≤ 2 J`
and `exp 4 ≤ T^{r/W}`, then
`∑_{p ∈ primeIoc (T^{r/W}) (T^{(r+1)/W})} ‖c_prime x δ p‖² / p ≤ (15 m)² * (1 / r + 32 W / (r log T))`. -/
theorem sigma_r_sq_le {T W δ : ℝ} {r J : ℕ} (hT : 1 < T) (hW : 0 < W) (hδ : 0 < δ)
    (hr1 : 1 ≤ r) (hrJ : r < J)
    (hZ : Z_lam (δ * Real.log (T ^ ((J : ℝ) / W))) ≤ 2 * (J : ℝ))
    (hy4 : Real.exp 4 ≤ T ^ ((r : ℝ) / W)) :
    ∑ p ∈ primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W)),
      ‖c_prime (T ^ ((J : ℝ) / W)) δ p‖ ^ 2 / (p : ℝ) ≤
      (15 * ((J - r : ℕ) : ℝ)) ^ 2 * (1 / (r : ℝ) + 32 * W / ((r : ℝ) * Real.log T)) := by
  set x := T ^ ((J : ℝ) / W)
  set y := T ^ ((r : ℝ) / W)
  set z := T ^ (((r + 1 : ℕ) : ℝ) / W)
  have hT_pos : 0 < T := lt_trans zero_lt_one hT
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hyz : y ≤ z := Real.rpow_le_rpow_of_exponent_le hT.le
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hW.le)
  have hzx : z ≤ x := Real.rpow_le_rpow_of_exponent_le hT.le
    (div_le_div_of_nonneg_right (by exact_mod_cast hrJ) hW.le)
  have hLx : Real.log x = ((J : ℝ) / W) * Real.log T := by
    dsimp only [x]; rw [Real.log_rpow hT_pos]
  have hLy : Real.log y = ((r : ℝ) / W) * Real.log T := by
    dsimp only [y]; rw [Real.log_rpow hT_pos]
  have hLz : Real.log z = (((r + 1 : ℕ) : ℝ) / W) * Real.log T := by
    dsimp only [z]; rw [Real.log_rpow hT_pos]
  have hterm : ∀ p ∈ primeIoc y z, ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤
      (15 * ((J - r : ℕ) : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
    have hpr := primeIoc_prime y z p hp
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hpy : y < (p : ℝ) := (Nat.floor_lt (Real.rpow_nonneg hT_pos.le _)).mp hIoc.1
    have hpz : (p : ℝ) ≤ z := le_trans (by exact_mod_cast hIoc.2) (Nat.floor_le (Real.rpow_nonneg hT_pos.le _))
    have hpx : (p : ℝ) ≤ x := hpz.trans hzx
    have hu_gt : (r : ℝ) / (J : ℝ) < Real.log (p : ℝ) / Real.log x := by
      have hlp_gt : Real.log y < Real.log (p : ℝ) := Real.log_lt_log (Real.rpow_pos_of_pos hT_pos _) hpy
      have hLx_pos : 0 < Real.log x := by rw [hLx]; positivity
      rw [div_lt_div_iff₀ hJ_pos hLx_pos, hLx]
      rw [hLy] at hlp_gt
      have hrew : (r : ℝ) * ((J : ℝ) / W * Real.log T) = ((r : ℝ) / W * Real.log T) * (J : ℝ) := by ring
      rw [hrew]; exact mul_lt_mul_of_pos_right hlp_gt hJ_pos
    have h1mu : 1 - Real.log (p : ℝ) / Real.log x ≤ ((J - r : ℕ) : ℝ) / (J : ℝ) := by
      rw [Nat.cast_sub hrJ.le, sub_div, div_self hJ_pos.ne']; linarith
    have hu_le1 : Real.log (p : ℝ) / Real.log x ≤ 1 := by
      have hLx_pos : 0 < Real.log x := by rw [hLx]; positivity
      exact (div_le_one hLx_pos).mpr (Real.log_le_log (by exact_mod_cast hpr.pos) hpx)
    have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ).2
    have hnorm_c : ‖c_prime x δ p‖ ≤ 15 * ((J - r : ℕ) : ℝ) := by
      unfold c_prime
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast hpr.pos) _)]
      have hp_rpow : (p : ℝ) ^ (-δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
      have hm1 : (1 : ℝ) ≤ ((J - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ J - r)
      have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ (by rw [hLx]; positivity))
      have hprod_le : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) *
          Z_lam (δ * Real.log x) ≤ 4 * ((J - r : ℕ) : ℝ) := by
        have h1 : (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤
            1 * (((J - r : ℕ) : ℝ) / (J : ℝ)) :=
          mul_le_mul hu_le1 h1mu (by linarith) zero_le_one
        have h2 : 2 * ((Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x)) *
            Z_lam (δ * Real.log x) ≤ 2 * (((J - r : ℕ) : ℝ) / (J : ℝ)) * (2 * (J : ℝ)) :=
          mul_le_mul (by linarith) hZ hZ_nn (by positivity)
        have h3 : 2 * (((J - r : ℕ) : ℝ) / (J : ℝ)) * (2 * (J : ℝ)) = 4 * ((J - r : ℕ) : ℝ) := by
          field_simp [hJ_pos.ne']; ring
        linarith
      calc |b_delta p x δ| * (p : ℝ) ^ (-δ)
          ≤ |b_delta p x δ| * 1 := mul_le_mul_of_nonneg_left hp_rpow (abs_nonneg _)
        _ = |b_delta p x δ| := mul_one _
        _ ≤ 15 * ((J - r : ℕ) : ℝ) := by linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_c 2
    calc ‖c_prime x δ p‖ ^ 2 / (p : ℝ)
        ≤ (15 * ((J - r : ℕ) : ℝ)) ^ 2 / (p : ℝ) := div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)
      _ = (15 * ((J - r : ℕ) : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ)) := by ring
  have hmert := sum_inv_prime_Ioc_le hy4 hyz
  have hlog_ratio : Real.log (Real.log z / Real.log y) ≤ 1 / (r : ℝ) := by
    have hrat : Real.log z / Real.log y = 1 + 1 / (r : ℝ) := by
      rw [hLz, hLy]; push_cast; field_simp [hW.ne', hlogT.ne', hr_pos.ne']
    rw [hrat]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (r : ℝ) by positivity)]
  have h32 : 32 / Real.log y = 32 * W / ((r : ℝ) * Real.log T) := by
    rw [hLy]; field_simp [hW.ne', hr_pos.ne', hlogT.ne']
  calc ∑ p ∈ primeIoc y z, ‖c_prime x δ p‖ ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ primeIoc y z, (15 * ((J - r : ℕ) : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
    _ = (15 * ((J - r : ℕ) : ℝ)) ^ 2 * ∑ p ∈ primeIoc y z, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (15 * ((J - r : ℕ) : ℝ)) ^ 2 * (Real.log (Real.log z / Real.log y) + 32 / Real.log y) :=
        mul_le_mul_of_nonneg_left hmert (sq_nonneg _)
    _ ≤ (15 * ((J - r : ℕ) : ℝ)) ^ 2 * (1 / (r : ℝ) + 32 * W / ((r : ℝ) * Real.log T)) := by
        rw [h32]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `g_lambda_approx_uniform` at `lam = 1, u = 1/2`. -/
example : |g_lambda 1 (1 / 2) - 1 - 2 * (1 / 2) * (1 - 1 / 2) * Z_lam 1| ≤ 10 * (1 / 2) :=
  g_lambda_approx_uniform one_pos (by norm_num) (by norm_num)

end MicroWindow.SeamC
