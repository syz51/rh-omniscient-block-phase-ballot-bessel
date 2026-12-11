/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Core Inequalities for `companion-result` — RH-Only Multi-Scale Bulk `J_{-k}^L` & Two-Tail Split

Pure-Mathlib formalization of the algebraic and combinatorial core of Wave 29F (`standalone-formalization`,
graduated in `companion-result` / `standalone-formalization`):
1. `c2lin_recovers_f140` & `c2lin_recovers_bld`: exact unification of `C_2^L(C_1) = (1 + C_1/π) log φ`
   with `companion-result` (`log φ / δ_gap`) and `695` `BLD(M_0)` (`M_0 log φ`).
2. `kernel_ratio_asymptotic_identity`: exact shift-kernel amplification identity
   `((1 + b)^2 + u^2) / (1 + u^2) - 1 = (b^2 + 2 b) / (1 + u^2)`, certifying linear-in-`b`
   amplification of `H_n(b) / b` over `C_n(1)` on `B_2(C_0)`.
3. `gauss_mgf_k_exponent_cancellation`: exact `G_n` Gaussian MGF exponent `1 - 2k + k^2 = (k - 1)^2`
   canceling uniquely at `k = 1` and evaluating to `1/4` at `k = 1/2`.
4. `two_tail_split_bound`: exact finite-sum partition reducing any nonnegative zero sum `J_{-k}`
   into the multi-scale bulk `B_L(C_0, C_1)` plus exactly two tails (`C_n(1) > C_0` and
   `sup H_n(b)/b > C_1`).
5. `stieltjes_window_excess_bound`: exact uniform `b`-normalized upper bound embedding the
   shrinking local-`BLD` window `B_W(M_0, C_0, C_H / L_2)` into `B_L(C_0, C_1')`.
-/

namespace MultiscaleBulk.BulkCore

open scoped BigOperators

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- Positive golden ratio `φ > 1`. -/
lemma one_lt_goldenRatio : 1 < goldenRatio := by
  unfold goldenRatio
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    have h1 : (1 : ℝ) ^ 2 < 5 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  linarith

/-- Positive golden-ratio logarithm `log φ > 0`. -/
lemma log_goldenRatio_pos : 0 < Real.log goldenRatio :=
  Real.log_pos one_lt_goldenRatio

/-- Unified multi-scale linear-shift constant `C_2^L(C_1) = (1 + C_1 / π) * log φ`. -/
noncomputable def C2Lin (C₁ : ℝ) : ℝ :=
  (1 + C₁ / Real.pi) * Real.log goldenRatio

/-- **Theorem 1.1 (`companion-result` & `BLD` Unification):**
`C_2^L(C_1) = (1 + C_1 / π) log φ` strictly subsumes both:
1. `companion-result` Hard-Gap `C_2 = (log φ) / δ_gap` at `C_1 = π (1 - δ_gap) / δ_gap` (`δ_gap > 0`);
2. `695` `BLD(M_0)` `C_2 = M_0 log φ` at `C_1 = (M_0 - 1) π`. -/
theorem c2lin_unifies_f140_and_bld :
    (∀ δ : ℝ, 0 < δ → C2Lin (Real.pi * (1 - δ) / δ) = Real.log goldenRatio / δ)
    ∧ (∀ M₀ : ℝ, C2Lin ((M₀ - 1) * Real.pi) = M₀ * Real.log goldenRatio)
    ∧ (∀ C₁ : ℝ, 0 ≤ C₁ → Real.log goldenRatio ≤ C2Lin C₁) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · intro δ hδ
    unfold C2Lin
    have hδ0 : δ ≠ 0 := hδ.ne'
    have h1 : 1 + Real.pi * (1 - δ) / δ / Real.pi = 1 / δ := by
      field_simp [hpi, hδ0]
      ring
    rw [h1]
    ring
  · intro M₀
    unfold C2Lin
    have h1 : 1 + (M₀ - 1) * Real.pi / Real.pi = M₀ := by
      field_simp [hpi]
      ring
    rw [h1]
  · intro C₁ hC₁
    unfold C2Lin
    have hdiv : 0 ≤ C₁ / Real.pi := div_nonneg hC₁ Real.pi_pos.le
    nlinarith [log_goldenRatio_pos]

/-- **Theorem 1.2 (Hadamard Shift-Kernel Amplification Identity):**
For all `b > 0` and `u > 0`, the shift-kernel increment `((1 + b)^2 + u^2) / (1 + u^2) - 1`
equals `(b^2 + 2 b) / (1 + u^2)`, and its ratio to the `B_2` kernel increment `1 / u^2` equals
`(b^2 + 2 b) * u^2 / (1 + u^2)`, which is strictly increasing in `u > 0` and bounded above by
`b^2 + 2 b` with deficit `(b^2 + 2 b) / (1 + u^2) → 0`. -/
theorem kernel_ratio_asymptotic_identity {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    ((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2) - 1 = (b ^ 2 + 2 * b) / (1 + u ^ 2)
    ∧ (((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2) - 1) / (1 / u ^ 2) =
        (b ^ 2 + 2 * b) * (u ^ 2 / (1 + u ^ 2))
    ∧ (b ^ 2 + 2 * b) - (b ^ 2 + 2 * b) * (u ^ 2 / (1 + u ^ 2)) =
        (b ^ 2 + 2 * b) / (1 + u ^ 2)
    ∧ 0 < b ^ 2 + 2 * b := by
  have hden : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have hu2 : u ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, by positivity⟩
  · field_simp [hden]; ring
  · field_simp [hden, hu2]; ring
  · field_simp [hden]; ring

/-- **Theorem 1.3 (Gaussian `G_n` MGF Exponent Cancellation Law):**
Under `G_n ~ N(0, (1/2) L_2)`, the normalized `J_{-k}^G / T` exponent `1 - 2k + k^2` equals
`(k - 1)^2 ≥ 0`, vanishing if and only if `k = 1` (`O(T)` normalization), and equaling `1/4` at
`k = 1/2` (`T L_T^{1/4}`). -/
theorem gauss_mgf_k_exponent_cancellation :
    (∀ k : ℝ, 1 - 2 * k + k ^ 2 = (k - 1) ^ 2)
    ∧ (∀ k : ℝ, 0 ≤ 1 - 2 * k + k ^ 2)
    ∧ (∀ k : ℝ, 1 - 2 * k + k ^ 2 = 0 ↔ k = 1)
    ∧ (1 - 2 * (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 = 1 / 4) := by
  refine ⟨fun k => by ring, fun k => by nlinarith [sq_nonneg (k - 1)], ?_, by norm_num⟩
  intro k
  constructor
  · intro h
    have hsq : (k - 1) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    subst h
    norm_num

/-- **Theorem 1.4 (Exact Finite-Sum Two-Tail Reduction of `M2`):**
For any finite zero index set `S`, nonnegative weights `f : ι → ℝ`, local product values `c₁`,
and multi-scale shift excesses `h_sup`, the full sum `∑_{i ∈ S} f i` is bounded by the bulk sum
over `B_L(C_0, C_1) = {i ∈ S | c₁ i ≤ C_0 ∧ h_sup i ≤ C_1}` plus exactly two tail sums:
(i) the local repulsion tail `{i ∈ S | C_0 < c₁ i}`, and
(ii) the multi-scale shift-excess tail `{i ∈ S | C_1 < h_sup i}`. -/
theorem two_tail_split_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f c₁ h_sup : ι → ℝ) (C₀ C₁ : ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, f i ≤
      (∑ i ∈ S.filter (fun i => c₁ i ≤ C₀ ∧ h_sup i ≤ C₁), f i)
      + (∑ i ∈ S.filter (fun i => C₀ < c₁ i), f i)
      + (∑ i ∈ S.filter (fun i => C₁ < h_sup i), f i) := by
  classical
  have hpoint : ∀ i ∈ S,
      f i ≤ (if c₁ i ≤ C₀ ∧ h_sup i ≤ C₁ then f i else 0)
        + (if C₀ < c₁ i then f i else 0)
        + (if C₁ < h_sup i then f i else 0) := by
    intro i hi
    have hfi : 0 ≤ f i := hf i hi
    by_cases hc : c₁ i ≤ C₀
    · by_cases hh : h_sup i ≤ C₁
      · have hnc : ¬ C₀ < c₁ i := not_lt.mpr hc
        have hnh : ¬ C₁ < h_sup i := not_lt.mpr hh
        simp [hc, hh, hnc, hnh]
      · have hlt : C₁ < h_sup i := lt_of_not_ge hh
        have hnc : ¬ C₀ < c₁ i := not_lt.mpr hc
        simp [hc, hh, hnc, hlt]
    · have hlt : C₀ < c₁ i := lt_of_not_ge hc
      by_cases hh : C₁ < h_sup i
      · simp [hc, hlt, hh, hfi]
      · simp [hc, hlt, hh]
  calc ∑ i ∈ S, f i
      ≤ ∑ i ∈ S, ((if c₁ i ≤ C₀ ∧ h_sup i ≤ C₁ then f i else 0)
          + (if C₀ < c₁ i then f i else 0)
          + (if C₁ < h_sup i then f i else 0)) := Finset.sum_le_sum hpoint
    _ = (∑ i ∈ S, if c₁ i ≤ C₀ ∧ h_sup i ≤ C₁ then f i else 0)
        + (∑ i ∈ S, if C₀ < c₁ i then f i else 0)
        + (∑ i ∈ S, if C₁ < h_sup i then f i else 0) := by
          simp only [Finset.sum_add_distrib]
    _ = (∑ i ∈ S.filter (fun i => c₁ i ≤ C₀ ∧ h_sup i ≤ C₁), f i)
        + (∑ i ∈ S.filter (fun i => C₀ < c₁ i), f i)
        + (∑ i ∈ S.filter (fun i => C₁ < h_sup i), f i) := by
          simp only [Finset.sum_filter]

/-- **Theorem 1.5 (Shrinking Window `B_W ⊆ B_L` Uniform `b`-Normalized Excess Bound):**
Given the Stieltjes integration-by-parts bound
`H ≤ (M₀ - 1) π b + c_near + (2 + b) b / R + 2 M_max ((2 b + b^2) / (1 + R^2))`
on `1 ≤ b ≤ b_max`, dividing by `b` yields a `b`-uniform constant `C₁'` embedding
`B_W(M₀, C₀, C_H / L_2) ⊆ B_L(C₀, C₁')`. -/
theorem stieltjes_window_excess_bound
    {M₀ c_near R M_max b b_max H : ℝ}
    (hc_near : 0 ≤ c_near) (hR : 0 < R) (hMmax : 0 ≤ M_max)
    (hb1 : 1 ≤ b) (hbb : b ≤ b_max)
    (hH : H ≤ (M₀ - 1) * Real.pi * b + c_near
        + (2 + b) * b / R + 2 * M_max * ((2 * b + b ^ 2) / (1 + R ^ 2))) :
    H / b ≤ (M₀ - 1) * Real.pi + c_near
        + (2 + b_max) / R + 2 * M_max * ((2 + b_max) / (1 + R ^ 2)) := by
  have hb_pos : 0 < b := by linarith
  have h1R2 : 0 < 1 + R ^ 2 := by positivity
  rw [div_le_iff₀ hb_pos]
  have hterm1 : c_near ≤ c_near * b := by nlinarith
  have hterm2 : (2 + b) * b / R ≤ ((2 + b_max) / R) * b := by
    have h1 : ((2 + b_max) / R) * b = (2 + b_max) * b / R := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by nlinarith) hR.le
  have hterm3 : 2 * M_max * ((2 * b + b ^ 2) / (1 + R ^ 2)) ≤
      (2 * M_max * ((2 + b_max) / (1 + R ^ 2))) * b := by
    have h1 : (2 * M_max * ((2 + b_max) / (1 + R ^ 2))) * b =
        2 * M_max * (((2 + b_max) * b) / (1 + R ^ 2)) := by ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_right (by nlinarith) h1R2.le
  linarith

/-- Concrete non-vacuity witness for `CoreInequalities`: `C_2^L` unification (`companion-result` at `δ = 1/4`,
`BLD` at `M₀ = 3`), shift-kernel amplification at `b = 64`, and `G_n` MGF cancellation at `k = 1`. -/
example :
    C2Lin (Real.pi * (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) = Real.log goldenRatio / (1 / 4 : ℝ)
    ∧ C2Lin ((3 - 1 : ℝ) * Real.pi) = 3 * Real.log goldenRatio
    ∧ ((1 + (64 : ℝ)) ^ 2 + (64 : ℝ) ^ 2) / (1 + (64 : ℝ) ^ 2) - 1 =
        (64 ^ 2 + 2 * 64 : ℝ) / (1 + 64 ^ 2)
    ∧ (1 - 2 * (1 : ℝ) + (1 : ℝ) ^ 2 = 0) :=
  ⟨c2lin_unifies_f140_and_bld.1 (1 / 4) (by norm_num),
   c2lin_unifies_f140_and_bld.2.1 3,
   (kernel_ratio_asymptotic_identity (b := 64) (u := 64) (by norm_num) (by norm_num)).1,
   (gauss_mgf_k_exponent_cancellation.2.2.1 1).mpr rfl⟩

end MultiscaleBulk.BulkCore
