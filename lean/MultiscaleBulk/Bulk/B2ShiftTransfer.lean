/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.HadamardBridge
import MultiscaleBulk.OptHarper.SpreadAdvAAndB2Collapse

/-!
# Paper B2-5 Multi-Scale Bulk — Universal `B_2(C_0)` Shift-Kernel Transfer (`B2ShiftTransfer`)

Combines `HadamardBridge` with `F153M2Tail2Harper.b2_universal_shift_kernel_bound` to prove
universally on `B_2(C₀)` (under `RiemannHypothesis` alone, ZERO `B_L` or `BLD` hypotheses!):
1. `H_shift_le_universal_B2`: for every `ρ₀ ∈ B_2 T C₀` (`T ≥ 1000`, `C₀ ≥ 1`) and `b ≥ 1`:
   `H_shift T b ρ₀ ≤ (1/2) (b² + 2b) log C₀ + log (1 + b) - π b`.
2. `W_delta_transfer_universal_B2`: pointwise `W_delta` shift transfer on `B_2(C₀)` with
   explicit `13 b α₀ / ρ₀.im²` Stirling remainder.
3. `J_neg_B2_le_M_hor_shift_transfer`: general-`k > 0`, general-`b ≥ 1` discrete-to-horizontal
   transfer on `B_2(C₀)`.
4. `J_neg_one_B2_transfer_to_M_hor_delta1`: `k = 1` transfer at
   `δ₁ = c_δ * L_T^{-1/2} * L_2^{-1}`:
   `J_neg_subset 1 T (B_2 T C₀) ≤ C * C₀ * L_T^{-2} * exp (A₀ * L_T / L_2²) * M_hor_total 1 T δ₁`
   (feeding `W2B` `B25B2Collapse` directly!).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open MicroWindow.SeamC
open MultiscaleBulk.OptHarper

namespace MultiscaleBulk.Bulk

noncomputable section

/-! ## 1. Universal `B_2(C_0)` Shifted Hadamard Bound (Zero `B_L` / `BLD`) -/

/-- **Universal `B_2(C₀)` Shift-Kernel Bound:**
Under `RiemannHypothesis`, for `T ≥ 1000`, `C₀ ≥ 1`, any `ρ₀ ∈ B_2 T C₀` with `T ≤ ρ₀.im`,
and any `b ≥ 1` with `(1 + b) * alpha0 T ≤ 3/2`:
`H_shift T b ρ₀ ≤ (1/2) * (b² + 2 b) * log C₀ + log (1 + b) - π * b`. -/
theorem H_shift_le_universal_B2 (hRH : RiemannHypothesis) {T C₀ b : ℝ}
    (hT : 1000 ≤ T) (hC₀ : 1 ≤ C₀) (hb : 1 ≤ b) (hsum : (1 + b) * alpha0 T ≤ 3 / 2)
    {ρ₀ : ℂ} (hB2 : ρ₀ ∈ B_2 T C₀) (hγ1 : T ≤ ρ₀.im) :
    H_shift T b ρ₀ ≤
      (1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ + Real.log (1 + b) - Real.pi * b := by
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T T := L_T_pos hT_pi
  have hα : 0 < alpha0 T := alpha0_pos hT_pi
  have hC₀_pos : 0 < C₀ := by linarith
  have hb_pos : 0 < b := by linarith
  have hsumm_C1 := (hadamard_star_pointwise_log hRH hT hB2.1 hγ1).1
  have hsumm_H := (hadamard_shift_ratio_exact hRH hT hb_pos hsum hγ1).1
  set ρ₀_sub : Zeta23.zetaZeroConfig.carrier := ⟨ρ₀, hB2.1.1⟩
  let f : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      ((1 / 2 : ℝ) * Real.log ((((1 + b) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) /
        ((alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2)))
  let g : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ) = ρ₀ then (0 : ℝ)
    else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      Real.log (1 + (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2)
  have hpeel : ∑' ρ, f ρ = f ρ₀_sub + ∑' ρ, if ρ = ρ₀_sub then (0 : ℝ) else f ρ :=
    hsumm_H.tsum_eq_add_tsum_ite ρ₀_sub
  have hf_self : f ρ₀_sub = Real.log (1 + b) := by
    dsimp only [f, ρ₀_sub]
    have hm : (Zeta23.zeroMult ρ₀ : ℝ) = 1 := by exact_mod_cast hB2.1.2
    rw [hm, sub_self, zero_pow two_ne_zero, add_zero, add_zero, one_mul]
    have hdiv : ((1 + b) * alpha0 T) ^ 2 / (alpha0 T) ^ 2 = (1 + b) ^ 2 := by
      field_simp [hα.ne']
    rw [hdiv, Real.log_pow, Nat.cast_ofNat]
    ring
  have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ => by
    have hle : alpha0 T ≤ (1 + b) * alpha0 T := by nlinarith
    have hsq : alpha0 T ^ 2 ≤ ((1 + b) * alpha0 T) ^ 2 := pow_le_pow_left₀ hα.le hle 2
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg
      ((one_le_div (by positivity)).mpr (by linarith))))
  have hsumm_rest : Summable (fun ρ => if ρ = ρ₀_sub then (0 : ℝ) else f ρ) :=
    Summable.of_nonneg_of_le (fun ρ => by split_ifs; exact le_rfl; exact hf_nn ρ)
      (fun ρ => by split_ifs; exact hf_nn ρ; exact le_rfl) hsumm_H
  have hsumm_dom : Summable (fun ρ => ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * g ρ) :=
    hsumm_C1.mul_left _
  have hpt : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (if ρ = ρ₀_sub then (0 : ℝ) else f ρ) ≤ ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * g ρ := by
    intro ρ
    by_cases heq : ρ = ρ₀_sub
    · subst heq; simp [g, ρ₀_sub]
    · have hcoe : (ρ : ℂ) ≠ ρ₀ := fun h => heq (Subtype.ext h)
      have him_ne : ρ₀.im - (ρ : ℂ).im ≠ 0 := by
        intro h0
        apply hcoe
        apply Complex.ext
        · rw [riemannHypothesis_imp_nontrivialZero_re_half hRH ρ ρ.2,
              riemannHypothesis_imp_nontrivialZero_re_half hRH ρ₀ hB2.1.1]
        · linarith
      set u : ℝ := unfoldedGap T ρ₀.im (ρ : ℂ).im
      have hu_ne : u ≠ 0 := by
        dsimp only [u]; rw [unfoldedGap_eq_div_alpha0 hT_pi]
        exact div_ne_zero him_ne hα.ne'
      have hkern := b2_universal_shift_kernel_bound hb hu_ne
      have hlhs_eq : (((1 + b) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) /
          ((alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) =
          ((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2) := by
        dsimp only [u]; rw [unfoldedGap_eq_div_alpha0 hT_pi]
        field_simp [hα.ne']
      have hrhs_eq : (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2 = 1 / u ^ 2 :=
        alpha0_div_gap_eq_inv_unfolded hT_pi
      simp only [heq, ite_false, f, g, hcoe]
      rw [hlhs_eq, hrhs_eq]
      have hmul := mul_le_mul_of_nonneg_left hkern (by positivity : 0 ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (1 / 2 : ℝ))
      linarith
  have htsum_le : (∑' ρ, if ρ = ρ₀_sub then (0 : ℝ) else f ρ) ≤
      ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * logC1 T ρ₀ := by
    calc ∑' ρ, (if ρ = ρ₀_sub then (0 : ℝ) else f ρ)
        ≤ ∑' ρ, ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * g ρ :=
          hsumm_rest.tsum_le_tsum hpt hsumm_dom
      _ = ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * ∑' ρ, g ρ := tsum_mul_left
      _ = ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * logC1 T ρ₀ := rfl
  have hlogC : logC1 T ρ₀ ≤ Real.log C₀ := (C1_le_iff_logC1_le hC₀_pos).mp hB2.2
  have hscale : ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * logC1 T ρ₀ ≤
      ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * Real.log C₀ :=
    mul_le_mul_of_nonneg_left hlogC (by positivity)
  have hH_eq : H_shift T b ρ₀ = (∑' ρ, f ρ) - Real.pi * b := rfl
  linarith

/-- **Pointwise Universal `B_2(C₀)` `W_delta` Shift Transfer:**
Under `RiemannHypothesis`, for `T ≥ 1000`, `C₀ ≥ 1`, `ρ₀ ∈ B_2 T C₀` (`T ≤ ρ₀.im`),
`b ≥ 1`, and `(1 + b) * alpha0 T ≤ 3/2`:
`W_delta α₀ γ₀ ≤ W_delta ((1 + b) α₀) γ₀ + (1/2) (b² + 2b) log C₀ + log (1 + b) - π b + 13 b α₀ / γ₀²`. -/
theorem W_delta_transfer_universal_B2 (hRH : RiemannHypothesis) {T C₀ b : ℝ}
    (hT : 1000 ≤ T) (hC₀ : 1 ≤ C₀) (hb : 1 ≤ b) (hsum : (1 + b) * alpha0 T ≤ 3 / 2)
    {ρ₀ : ℂ} (hB2 : ρ₀ ∈ B_2 T C₀) (hγ1 : T ≤ ρ₀.im) :
    W_delta (alpha0 T) ρ₀.im ≤
      W_delta ((1 + b) * alpha0 T) ρ₀.im +
        (1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ + Real.log (1 + b) - Real.pi * b +
        13 * (b * alpha0 T) / ρ₀.im ^ 2 := by
  have h1 := W_delta_shift_le_H_shift hRH hT (by linarith) hsum hγ1
  have h2 := H_shift_le_universal_B2 hRH hT hC₀ hb hsum hB2 hγ1
  linarith

/-! ## 2. General-`k` & `k = 1` `B_2(C_0)` Moment Transfer to `M_{-1}^{hor}(T; δ₁)` -/

/-- **General-`k` Universal `B_2(C₀)` Moment Shift Transfer:**
Under `RiemannHypothesis`, for ALL `k > 0`, `C₀ ≥ 1`, `T ≥ 1000`, `b ≥ 1` with
`(1 + b) * alpha0 T ≤ 3/2`, and ANY subset `S ⊆ B_2 T C₀`:
`J_neg_subset k T S ≤ (2π exp(1 - π))^{2k} * C₀^k * L_T^{-2k} * exp(2k * ((1/2)(b² + 2b) log C₀ + log(1+b) - π b + 1)) * M_hor_subset k T ((1+b) α₀) S`. -/
theorem J_neg_B2_le_M_hor_shift_transfer (hRH : RiemannHypothesis) {k C₀ T b : ℝ}
    (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hT : 1000 ≤ T) (hb : 1 ≤ b)
    (hsum : (1 + b) * alpha0 T ≤ 3 / 2) {S : Set ℂ} (hS : S ⊆ B_2 T C₀) :
    J_neg_subset k T S ≤
      (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) *
        Real.exp (2 * k * ((1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ + Real.log (1 + b) - Real.pi * b + 1)) *
        M_hor_subset k T ((1 + b) * alpha0 T) S := by
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hα : 0 < alpha0 T := alpha0_pos hT_pi
  have hstep1 := J_neg_subset_le_M_hor_B2 hRH hk hC₀ hT hS
  set E : ℝ := (1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ + Real.log (1 + b) - Real.pi * b + 1
  have hM_le : M_hor_subset k T (alpha0 T) S ≤
      Real.exp (2 * k * E) * M_hor_subset k T ((1 + b) * alpha0 T) S := by
    unfold M_hor_subset
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨hZ, hmem⟩ := Finset.mem_filter.mp hρ
    have hγ1 : T ≤ ρ.im := (mem_zerosFinset_iff.mp hZ).2.1.le
    have hζ₀_pos : 0 < ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα (by linarith))
    have hζ₁_pos : 0 < ‖riemannZeta (((1 / 2 + (1 + b) * alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH (by positivity) (by linarith))
    have hW := W_delta_transfer_universal_B2 hRH hT hC₀ hb hsum (hS hmem) hγ1
    have herr : 13 * (b * alpha0 T) / ρ.im ^ 2 ≤ 1 := by
      have hba : b * alpha0 T ≤ 3 / 2 := by nlinarith
      have hγsq : (1000 : ℝ) ≤ ρ.im ^ 2 := by nlinarith
      rw [div_le_one (by positivity)]; nlinarith
    have hlog_le : W_delta (alpha0 T) ρ.im ≤ W_delta ((1 + b) * alpha0 T) ρ.im + E := by
      dsimp only [E]; linarith
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 * k))
    have hlhs_rpow : Real.exp (2 * k * W_delta (alpha0 T) ρ.im) =
        ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) := by
      rw [W_delta_eq_neg_log, Real.rpow_def_of_pos hζ₀_pos]; congr 1; ring
    have hrhs_rpow : Real.exp (2 * k * (W_delta ((1 + b) * alpha0 T) ρ.im + E)) =
        Real.exp (2 * k * E) *
          ‖riemannZeta (((1 / 2 + (1 + b) * alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) := by
      rw [mul_add, Real.exp_add, mul_comm, W_delta_eq_neg_log, Real.rpow_def_of_pos hζ₁_pos]
      congr 2; ring
    rw [hlhs_rpow, hrhs_rpow] at hexp
    have hm := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg (Zeta23.zeroMult ρ))
    linarith
  have hpre_nn : 0 ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg (L_T_pos hT_pi).le _)
  calc J_neg_subset k T S
      ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) *
          M_hor_subset k T (alpha0 T) S := hstep1
    _ ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) *
          (Real.exp (2 * k * E) * M_hor_subset k T ((1 + b) * alpha0 T) S) :=
          mul_le_mul_of_nonneg_left hM_le hpre_nn
    _ = (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) *
          Real.exp (2 * k * E) * M_hor_subset k T ((1 + b) * alpha0 T) S := by ring

/-- Auxiliary: `log (1 + b) ≤ π * b` for all `b ≥ 0`. -/
private lemma log_one_add_le_pi_mul {b : ℝ} (hb : 0 ≤ b) : Real.log (1 + b) ≤ Real.pi * b := by
  have h1 : Real.log (1 + b) ≤ b := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + b)]
  nlinarith [Real.pi_gt_three]

/-- Auxiliary: `L_T T^{1/2} / L_2 T → ∞` as `T → ∞` (for selecting `T₀` in `δ₁` transfer). -/
private lemma tendsto_sqrt_L_T_div_L_2 :
    Filter.Tendsto (fun T : ℝ => Real.sqrt (L_T T) / L_2 T) Filter.atTop Filter.atTop := by
  have hlog_div : Filter.Tendsto (fun u : ℝ => Real.sqrt u / Real.log u) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun u : ℝ => Real.log u / u ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.tendsto_div_nhds_zero
    have hpos : ∀ᶠ u : ℝ in Filter.atTop, 0 < Real.log u / u ^ (1 / 2 : ℝ) := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with u hu
      exact div_pos (Real.log_pos hu) (Real.rpow_pos_of_pos (by linarith) _)
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u _hu
    change (Real.log u / u ^ (1 / 2 : ℝ))⁻¹ = Real.sqrt u / Real.log u
    rw [inv_div, Real.sqrt_eq_rpow]
  have hlogT : Filter.Tendsto (fun T : ℝ => Real.log T) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop
  have hcomp := hlog_div.comp hlogT
  have hhalf : Filter.Tendsto (fun T : ℝ => (1 / 2 : ℝ) * (Real.sqrt (Real.log T) / Real.log (Real.log T)))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hcomp
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hhalf
  filter_upwards [Filter.eventually_ge_atTop (100 : ℝ)] with T hT
  have hL2 : 0 < L_2 T := L_2_pos hT
  have hsqrt : (1 / 2 : ℝ) * Real.sqrt (Real.log T) ≤ Real.sqrt (L_T T) := by
    have h1 := half_log_le_L_T hT
    have h2 : Real.sqrt (Real.log T / 2) ≤ Real.sqrt (L_T T) := Real.sqrt_le_sqrt h1
    have h3 : (1 / 2 : ℝ) * Real.sqrt (Real.log T) ≤ Real.sqrt (Real.log T / 2) := by
      rw [Real.sqrt_div (Real.log_nonneg (by linarith))]
      have h4 : (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
        rw [one_div, inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
        have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 2]
      calc (1 / 2 : ℝ) * Real.sqrt (Real.log T)
          ≤ (Real.sqrt 2)⁻¹ * Real.sqrt (Real.log T) := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
        _ = Real.sqrt (Real.log T) / Real.sqrt 2 := by rw [div_eq_mul_inv, mul_comm]
    linarith
  calc (1 / 2 : ℝ) * (Real.sqrt (Real.log T) / Real.log (Real.log T))
      = ((1 / 2 : ℝ) * Real.sqrt (Real.log T)) / L_2 T := by unfold L_2; ring
    _ ≤ Real.sqrt (L_T T) / L_2 T := div_le_div_of_nonneg_right hsqrt hL2.le

/-- **Headline `k = 1` Universal `B_2(C₀)` Transfer to `M_{-1}^{hor}(T; δ₁)` (`W2B` Input):**
Under `RiemannHypothesis` alone (zero `B_L`, zero `BLD`), for any `C₀ ≥ 1` and `c_δ > 0`,
there exist `C > 0`, `A₀ > 0`, `T₀ ≥ 1000` such that for all `T ≥ T₀`, at
`δ₁ = c_δ * L_T^{-1/2} * L_2^{-1}`:
`J_neg_subset 1 T (B_2 T C₀) ≤ C * C₀ * L_T^{-2} * exp (A₀ * (L_T / L_2²)) * M_hor_total 1 T δ₁`. -/
theorem J_neg_one_B2_transfer_to_M_hor_delta1 {C₀ c_δ : ℝ} (hC₀ : 1 ≤ C₀) (hcδ : 0 < c_δ) :
    ∃ C A₀ T₀ : ℝ, 0 < C ∧ 0 < A₀ ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        let δ₁ : ℝ := c_δ * (L_T T) ^ (-(1 / 2 : ℝ)) * (L_2 T) ^ (-(1 : ℝ))
        J_neg_subset 1 T (B_2 T C₀) ≤
          C * C₀ * (L_T T) ^ (-(2 : ℝ)) *
            Real.exp (A₀ * (L_T T / (L_2 T) ^ 2)) *
            M_hor_total 1 T δ₁ := by
  have hT_big := tendsto_sqrt_L_T_div_L_2.eventually (Filter.eventually_ge_atTop (4 * Real.pi / c_δ))
  have hT_small : ∀ᶠ T : ℝ in Filter.atTop,
      c_δ * (L_T T) ^ (-(1 / 2 : ℝ)) * (L_2 T) ^ (-(1 : ℝ)) ≤ 3 / 2 := by
    have hlt : Filter.Tendsto (fun T : ℝ => L_T T) Filter.atTop Filter.atTop := by
      unfold L_T
      exact Real.tendsto_log_atTop.comp (Filter.Tendsto.atTop_div_const (by positivity) Filter.tendsto_id)
    have hL2 : Filter.Tendsto (fun T : ℝ => L_2 T) Filter.atTop Filter.atTop := by
      unfold L_2
      exact Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    filter_upwards [hlt.eventually (Filter.eventually_ge_atTop (max 1 (c_δ ^ 2))),
      hL2.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with T hLT hL2'
    have hLT_pos : 0 < L_T T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hLT)
    have hL2_pos : 0 < L_2 T := by linarith
    have hc_le : c_δ ≤ Real.sqrt (L_T T) := by
      rw [Real.le_sqrt hcδ.le hLT_pos.le]
      exact le_trans (le_max_right _ _) hLT
    have h1 : c_δ * (L_T T) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hLT_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      exact (div_le_one (Real.sqrt_pos.mpr hLT_pos)).mpr hc_le
    have h2 : (L_2 T) ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ hL2'
    have hnn : 0 ≤ (L_2 T) ^ (-(1 : ℝ)) := Real.rpow_nonneg hL2_pos.le _
    nlinarith
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (hT_big.and hT_small)
  set T₀ : ℝ := max 1000 T₁
  set C : ℝ := (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 : ℝ) * Real.exp 2
  set A₀ : ℝ := (c_δ / (2 * Real.pi)) ^ 2 * max (Real.log C₀) 1
  refine ⟨C, A₀, T₀, by positivity, by positivity, le_max_left _ _, fun {T} hRH hT => ?_⟩
  have hT1000 : 1000 ≤ T := le_trans (le_max_left _ _) hT
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T T := L_T_pos hT_pi
  have hL2 : 0 < L_2 T := L_2_pos (by linarith)
  have hα : 0 < alpha0 T := alpha0_pos hT_pi
  obtain ⟨hbig, hsmall⟩ := hT₁ T (le_trans (le_max_right _ _) hT)
  set δ₁ : ℝ := c_δ * (L_T T) ^ (-(1 / 2 : ℝ)) * (L_2 T) ^ (-(1 : ℝ))
  set b : ℝ := δ₁ / alpha0 T - 1
  have h1b_eq : 1 + b = (c_δ / (2 * Real.pi)) * (Real.sqrt (L_T T) / L_2 T) := by
    dsimp only [b, δ₁]; unfold alpha0
    rw [Real.rpow_neg hLT.le, ← Real.sqrt_eq_rpow, Real.rpow_neg_one]
    have hsq : Real.sqrt (L_T T) ^ 2 = L_T T := Real.sq_sqrt hLT.le
    have hsr : 0 < Real.sqrt (L_T T) := Real.sqrt_pos.mpr hLT
    field_simp [hLT.ne', hL2.ne', Real.pi_pos.ne', hsr.ne']
    nlinarith [hsq]
  have hb_ge1 : 1 ≤ b := by
    have h2 : 2 ≤ 1 + b := by
      rw [h1b_eq]
      have hmul := mul_le_mul_of_nonneg_left hbig (show 0 ≤ c_δ / (2 * Real.pi) by positivity)
      have hsimp : c_δ / (2 * Real.pi) * (4 * Real.pi / c_δ) = 2 := by
        field_simp [hcδ.ne', Real.pi_pos.ne']; ring
      linarith
    linarith
  have hδ₁_eq : (1 + b) * alpha0 T = δ₁ := by
    dsimp only [b]; field_simp [hα.ne']; ring
  have hsum : (1 + b) * alpha0 T ≤ 3 / 2 := by rw [hδ₁_eq]; exact hsmall
  have htr := J_neg_B2_le_M_hor_shift_transfer hRH (k := 1) one_pos hC₀ hT1000 hb_ge1 hsum subset_rfl
  rw [hδ₁_eq] at htr
  -- Bound exponent: `2 * ((1/2)(b²+2b) log C₀ + log(1+b) - π b + 1) ≤ 2 + A₀ * (L_T / L_2²)`
  have hb2_le : b ^ 2 + 2 * b ≤ (1 + b) ^ 2 := by nlinarith
  have h1b_sq : (1 + b) ^ 2 = (c_δ / (2 * Real.pi)) ^ 2 * (L_T T / (L_2 T) ^ 2) := by
    rw [h1b_eq, mul_pow, div_pow, div_pow, Real.sq_sqrt hLT.le]
  have hlogC₀_nn : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have hexp_le : 2 * (1 : ℝ) * ((1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ +
      Real.log (1 + b) - Real.pi * b + 1) ≤ 2 + A₀ * (L_T T / (L_2 T) ^ 2) := by
    have hlogb : Real.log (1 + b) - Real.pi * b ≤ 0 := by
      linarith [log_one_add_le_pi_mul (by linarith : 0 ≤ b)]
    have hterm : (b ^ 2 + 2 * b) * Real.log C₀ ≤ A₀ * (L_T T / (L_2 T) ^ 2) := by
      calc (b ^ 2 + 2 * b) * Real.log C₀
          ≤ (1 + b) ^ 2 * Real.log C₀ := mul_le_mul_of_nonneg_right hb2_le hlogC₀_nn
        _ = (c_δ / (2 * Real.pi)) ^ 2 * Real.log C₀ * (L_T T / (L_2 T) ^ 2) := by rw [h1b_sq]; ring
        _ ≤ A₀ * (L_T T / (L_2 T) ^ 2) := by
            dsimp only [A₀]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
    linarith
  have hexp_mon := Real.exp_le_exp.mpr hexp_le
  rw [Real.exp_add] at hexp_mon
  have hM_mono : M_hor_subset 1 T δ₁ (B_2 T C₀) ≤ M_hor_total 1 T δ₁ :=
    M_hor_subset_mono 1 T δ₁ (Set.subset_univ _)
  have hM_nn : 0 ≤ M_hor_subset 1 T δ₁ (B_2 T C₀) := M_hor_subset_nonneg 1 T δ₁ _
  have hpre_nn : 0 ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * (1 : ℝ)) * C₀ ^ (1 : ℝ) *
      (L_T T) ^ (-(2 * (1 : ℝ))) := by positivity
  calc J_neg_subset 1 T (B_2 T C₀)
      ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * (1 : ℝ)) * C₀ ^ (1 : ℝ) *
          (L_T T) ^ (-(2 * (1 : ℝ))) *
          Real.exp (2 * (1 : ℝ) * ((1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ +
            Real.log (1 + b) - Real.pi * b + 1)) *
          M_hor_subset 1 T δ₁ (B_2 T C₀) := htr
    _ ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * (1 : ℝ)) * C₀ ^ (1 : ℝ) *
          (L_T T) ^ (-(2 * (1 : ℝ))) *
          (Real.exp 2 * Real.exp (A₀ * (L_T T / (L_2 T) ^ 2))) *
          M_hor_total 1 T δ₁ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_mon hpre_nn) hM_mono hM_nn (by positivity)
    _ = C * C₀ * (L_T T) ^ (-(2 : ℝ)) * Real.exp (A₀ * (L_T T / (L_2 T) ^ 2)) *
          M_hor_total 1 T δ₁ := by
          dsimp only [C]; rw [mul_one, Real.rpow_one]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `J_neg_one_B2_transfer_to_M_hor_delta1` instantiates cleanly at
`C₀ = 10, c_δ = 1`. -/
example :
    ∃ C A₀ T₀ : ℝ, 0 < C ∧ 0 < A₀ ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        let δ₁ : ℝ := 1 * (L_T T) ^ (-(1 / 2 : ℝ)) * (L_2 T) ^ (-(1 : ℝ))
        J_neg_subset 1 T (B_2 T 10) ≤
          C * 10 * (L_T T) ^ (-(2 : ℝ)) *
            Real.exp (A₀ * (L_T T / (L_2 T) ^ 2)) *
            M_hor_total 1 T δ₁ :=
  J_neg_one_B2_transfer_to_M_hor_delta1 (by norm_num) one_pos

end MultiscaleBulk.Bulk
