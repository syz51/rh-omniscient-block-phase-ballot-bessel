/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_CutDef
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart1A
import HardGapBarrier1.HadamardBFH.T2A_BFHLemma21

/-!
# Track 3B — Pointwise Hard-Gap Littlewood Bound on `M > T₀^{3/20}` (`T3B_PointwiseLittlewood`)

100% pure-Mathlib proof of the Pointwise Hard-Gap Littlewood bound (Bucket B5, large-`M` branch):
1. `pointwise_littlewood_E_gap`: under `RiemannHypothesis` and `HardGap δ_gap T₀`, for all
   `t ∈ E_gap δ_gap T₀` and `0 ≤ α ≤ 1/2`, applying `hardgap_prime_sum_majorant_E_gap_golden` at
   `x = (log T₀)²` and `abs_ccPrimeSum_le` yields
   `‖ζ(1/2 + α + i t)‖⁻¹ ≤ exp (C_Lit * log T₀ / log (log T₀))`.
2. `pointwise_littlewood_cut_bound`: directly bounds `E_cut m δ_gap β M T₀` for ALL `M > T₀^{3/20}`
   (and in fact all `M ≥ 1`!), closing the super-Comb large-`M` regime with an
   explicit universal threshold `T_lit > exp (exp 1)`. -/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH

namespace HardGapBarrier1.HarperComb

noncomputable section

/-- **Pointwise Hard-Gap Littlewood Bound on `E_gap`:**
Under `RiemannHypothesis` and `HardGap δ_gap T₀` (`T₀ > exp(exp 1)`), for ALL `t ∈ E_gap δ_gap T₀`
and `0 ≤ α ≤ 1/2`, `‖ζ(1/2 + α + i t)‖⁻¹ ≤ exp (C_Lit * log T₀ / log (log T₀))`. -/
theorem pointwise_littlewood_E_gap {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_Lit : ℝ, 1 ≤ C_Lit ∧
      ∀ {T₀ t α : ℝ}, Real.exp (Real.exp 1) < T₀ →
        RiemannHypothesis → HardGap δ_gap T₀ →
        t ∈ E_gap δ_gap T₀ → 0 ≤ α → α ≤ 1 / 2 →
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
          Real.exp (C_Lit * Real.log T₀ / Real.log (Real.log T₀)) := by
  obtain ⟨C_maj, hC_maj, hmaj⟩ := hardgap_prime_sum_majorant_E_gap_golden hδ0 hδ_half
  -- Choose `C_Lit` large enough to absorb BOTH `x = (log T₀)^2` (for `T₀ ≥ exp(exp 2)`)
  -- and the compact range `exp(exp 1) < T₀ < exp(exp 2)` (at `x = 4`)!
  set C_sl : ℝ := Real.log Real.goldenRatio / δ_gap
  have hCsl_pos : 0 < C_sl := by
    dsimp only [C_sl]
    have hφ : 1 < Real.goldenRatio := by
      have : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
      have : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    exact div_pos (Real.log_pos hφ) hδ0
  refine ⟨max 1 (C_sl * 10 + 100 + C_maj), le_max_left _ _, fun {T₀ t α} hT hRH hHG htE hα0 hα_half => ?_⟩
  set C_Lit : ℝ := max 1 (C_sl * 10 + 100 + C_maj)
  have hCL_ge : C_sl * 10 + 100 + C_maj ≤ C_Lit := le_max_right _ _
  have hlogT_gt_e : Real.exp 1 < Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT
  have hll_gt1 : 1 < Real.log (Real.log T₀) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hlogT_gt_e
  have hlogT_pos : 0 < Real.log T₀ := lt_trans (Real.exp_pos 1) hlogT_gt_e
  have hratio_ge1 : 1 ≤ Real.log T₀ / Real.log (Real.log T₀) := by
    rw [one_le_div (by linarith)]
    linarith [Real.log_le_sub_one_of_pos hlogT_pos]
  -- Nonvanishing of `ζ(1/2 + α + i t)` on `E_gap` under RH
  have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · intro h0
      have hd := htE.2.2 t (by simpa using h0)
      rw [sub_self, abs_zero] at hd
      have ht_gt : Real.exp (Real.exp 1) < t := lt_of_lt_of_le hT htE.1
      have hLt_pos : 0 < cutLogT t := cutLogT_pos ht_gt
      have : 0 < (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / cutLogT t) := by positivity
      unfold cutLogT at this; linarith
    · intro h0
      by_cases hre1 : 1 / 2 + α < 1
      · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
          ⟨h0, by simp; linarith, by simp; linarith⟩
        have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
        simp at hre; linarith
      · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hinv_pos : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr hζ_ne)
  -- Helper: log(t / (2π)) ≤ log T₀ since t ≤ 2 T₀ and π > 1
  have hLt_le : Real.log (t / (2 * Real.pi)) ≤ Real.log T₀ := by
    have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
    have ht_pos : 0 < t := lt_of_lt_of_le hT_pos htE.1
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [htE.2.1, Real.pi_gt_three]
  -- Split: `T₀ ≥ exp(exp 2)` (use `x = (log T₀)^2`) vs `exp(exp 1) < T₀ < exp(exp 2)` (use `x = 4`)
  by_cases hbig : Real.exp (Real.exp 2) ≤ T₀
  · set x : ℝ := (Real.log T₀) ^ 2
    have hlogT_ge : Real.exp 2 ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hbig
    have hll_ge2 : 2 ≤ Real.log (Real.log T₀) := by
      rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlogT_ge
    have hlogT_ge7 : 7 ≤ Real.log T₀ := by
      have : (7 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_one_gt_d9]
      linarith
    have hx2 : 2 ≤ x := by dsimp only [x]; nlinarith
    have hx_leT : x ≤ T₀ := by
      -- `(log T₀)^2 ≤ T₀` for all `T₀ > 0` since `log u ≤ u / 2` for `u = √T₀`
      have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
      have hsq : Real.log (Real.sqrt T₀) ≤ Real.sqrt T₀ :=
        le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hT_pos)) (by linarith)
      have hl : Real.log (Real.sqrt T₀) = Real.log T₀ / 2 := by
        rw [Real.log_sqrt hT_pos.le]
      -- Even sharper: `log(T₀^{1/4}) ≤ T₀^{1/4}`, wait `T₀ ≥ exp(exp 2) > 1600`:
      -- `log T₀ / 2 ≤ √T₀` gives `(log T₀)^2 ≤ 4 T₀` (factor 4!), so use `T₀^{1/3}` or `log(u) ≤ u - 1`:
      -- With `u = T₀^{1/4}`: `(1/4) log T₀ ≤ T₀^{1/4} - 1`, wait `4 T₀^{1/4} ≤ √T₀ ↔ 16 ≤ T₀^{1/4} ↔ 16^4 = 65536`!
      -- Easier: `Real.log T₀ ≤ √T₀` for `T₀ ≥ 16`: `log(√T₀ / 2) ≤ √T₀ / 2 - 1` → `log T₀ / 2 ≤ √T₀ / 2 + log 2 - 1 < √T₀ / 2`!
      have h1 : Real.log (Real.sqrt T₀ / 2) ≤ Real.sqrt T₀ / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (Real.sqrt_pos.mpr hT_pos).ne' (by norm_num), Real.log_sqrt hT_pos.le] at h1
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hlog_le_sq : Real.log T₀ ≤ Real.sqrt T₀ := by linarith
      dsimp only [x]
      calc (Real.log T₀) ^ 2 ≤ (Real.sqrt T₀) ^ 2 := pow_le_pow_left₀ hlogT_pos.le hlog_le_sq 2
        _ = T₀ := Real.sq_sqrt hT_pos.le
    have hxt : x ≤ t := hx_leT.trans htE.1
    have hlogx : Real.log x = 2 * Real.log (Real.log T₀) := by
      dsimp only [x]; rw [Real.log_pow]; push_cast; ring
    have hβ32 : α + lambda_unit / Real.log x ≤ 3 / 2 := by
      have hlam_lt1 : lambda_unit < 1 := by
        unfold lambda_unit
        have hφ : Real.goldenRatio < Real.exp (1 / 2) := by
          have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
          have h5 : Real.sqrt 5 < 2.24 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have he : (1.64 : ℝ) < Real.exp (1 / 2) := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
            norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
          linarith
        have hlogφ : Real.log Real.goldenRatio < 1 / 2 := by
          have hφ_pos : 0 < Real.goldenRatio := by
            have : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl; positivity
          calc Real.log Real.goldenRatio < Real.log (Real.exp (1 / 2)) := Real.log_lt_log hφ_pos hφ
            _ = 1 / 2 := Real.log_exp _
        linarith
      have hdiv : lambda_unit / Real.log x ≤ 1 := by
        rw [hlogx, div_le_one (by linarith)]; linarith
      linarith
    have h1 := (hmaj hRH hHG htE hx2 hxt hα0 hβ32).1
    have hlam_ge : lambda_unit ≤ α * Real.log x + lambda_unit := by
      rw [hlogx]; nlinarith
    have hcc : -ccPrimeSum x (α * Real.log x + lambda_unit) t ≤ 23 * Real.log T₀ / Real.log (Real.log T₀) := by
      have hab := (abs_le.mp (abs_ccPrimeSum_le hx2 hlam_ge t)).1
      have hsq : Real.sqrt x = Real.log T₀ := Real.sqrt_sq hlogT_pos.le
      rw [hsq] at hab
      have hrew : 46 * Real.log T₀ / Real.log x = 23 * Real.log T₀ / Real.log (Real.log T₀) := by
        rw [hlogx]; ring
      linarith
    have hslope : C_sl * (Real.log (t / (2 * Real.pi)) / Real.log x) ≤
        C_sl * (Real.log T₀ / Real.log (Real.log T₀)) := by
      refine mul_le_mul_of_nonneg_left ?_ hCsl_pos.le
      rw [hlogx]
      have hdiv : Real.log (t / (2 * Real.pi)) / (2 * Real.log (Real.log T₀)) ≤
          Real.log T₀ / (2 * Real.log (Real.log T₀)) :=
        div_le_div_of_nonneg_right hLt_le (by linarith)
      have hhalf : Real.log T₀ / (2 * Real.log (Real.log T₀)) ≤ Real.log T₀ / Real.log (Real.log T₀) := by
        have hpos : 0 ≤ Real.log T₀ / Real.log (Real.log T₀) := by positivity
        linarith [show Real.log T₀ / (2 * Real.log (Real.log T₀)) = (1 / 2) * (Real.log T₀ / Real.log (Real.log T₀)) by ring]
      linarith
    have hlog_bd : Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
        C_Lit * Real.log T₀ / Real.log (Real.log T₀) := by
      have hrew : C_Lit * Real.log T₀ / Real.log (Real.log T₀) =
          C_Lit * (Real.log T₀ / Real.log (Real.log T₀)) := by ring
      have h23 : 23 * Real.log T₀ / Real.log (Real.log T₀) = 23 * (Real.log T₀ / Real.log (Real.log T₀)) := by ring
      rw [hrew]; nlinarith
    calc ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹
        = Real.exp (Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)) :=
          (Real.exp_log hinv_pos).symm
      _ ≤ Real.exp (C_Lit * Real.log T₀ / Real.log (Real.log T₀)) := Real.exp_le_exp.mpr hlog_bd
  · -- Compact range `exp(exp 1) < T₀ < exp(exp 2)`: use `x = 4`!
    push Not at hbig
    have hx4_le : (4 : ℝ) ≤ t := by
      have h4 : (4 : ℝ) < Real.exp (Real.exp 1) := by
        have he2 : Real.exp 2 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])
        have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_one_gt_d9]
      linarith [htE.1]
    have hlog4 : 1 < Real.log 4 := by
      have : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) this
    have hβ32 : α + lambda_unit / Real.log 4 ≤ 3 / 2 := by
      have hlam_lt1 : lambda_unit < 1 := by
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
        have hlogφ : Real.log Real.goldenRatio < 1 / 2 := by
          calc Real.log Real.goldenRatio < Real.log (Real.exp (1 / 2)) := Real.log_lt_log hφ_pos hφ
            _ = 1 / 2 := Real.log_exp _
        linarith
      have hdiv : lambda_unit / Real.log 4 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have h1 := (hmaj hRH hHG htE (by norm_num) hx4_le hα0 hβ32).1
    have hlam_ge : lambda_unit ≤ α * Real.log 4 + lambda_unit := by nlinarith
    have hcc : -ccPrimeSum 4 (α * Real.log 4 + lambda_unit) t ≤ 92 := by
      have hab := (abs_le.mp (abs_ccPrimeSum_le (by norm_num : (2 : ℝ) ≤ 4) hlam_ge t)).1
      have hsq4 : Real.sqrt 4 = 2 := by norm_num
      rw [hsq4] at hab
      have hdiv : 46 * 2 / Real.log 4 ≤ 92 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have hll_le2 : Real.log (Real.log T₀) ≤ 2 := by
      have hlt : Real.log T₀ < Real.exp 2 := by
        rw [← Real.log_exp (Real.exp 2)]; exact Real.log_lt_log (lt_trans (Real.exp_pos _) hT) hbig
      calc Real.log (Real.log T₀) ≤ Real.log (Real.exp 2) := (Real.log_lt_log hlogT_pos hlt).le
        _ = 2 := Real.log_exp 2
    have hslope : C_sl * (Real.log (t / (2 * Real.pi)) / Real.log 4) ≤
        C_sl * (2 * (Real.log T₀ / Real.log (Real.log T₀))) := by
      refine mul_le_mul_of_nonneg_left ?_ hCsl_pos.le
      have h1' : Real.log (t / (2 * Real.pi)) / Real.log 4 ≤ Real.log T₀ := by
        have := div_le_self (by linarith : 0 ≤ Real.log T₀) hlog4.le
        exact (div_le_div_of_nonneg_right hLt_le (by linarith)).trans this
      have h2' : Real.log T₀ ≤ 2 * (Real.log T₀ / Real.log (Real.log T₀)) := by
        rw [show 2 * (Real.log T₀ / Real.log (Real.log T₀)) = 2 * Real.log T₀ / Real.log (Real.log T₀) by ring,
          le_div_iff₀ (by linarith)]
        nlinarith
      linarith
    have hlog_bd : Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
        C_Lit * Real.log T₀ / Real.log (Real.log T₀) := by
      have hrew : C_Lit * Real.log T₀ / Real.log (Real.log T₀) =
          C_Lit * (Real.log T₀ / Real.log (Real.log T₀)) := by ring
      rw [hrew]; nlinarith
    calc ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹
        = Real.exp (Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)) :=
          (Real.exp_log hinv_pos).symm
      _ ≤ Real.exp (C_Lit * Real.log T₀ / Real.log (Real.log T₀)) := Real.exp_le_exp.mpr hlog_bd

/-- **Pointwise Hard-Gap Littlewood Cut-Sum Ceiling (`pointwise_littlewood_cut_bound`):**
Closes the large-`M` branch (`M > T₀^{3/20}`, in fact all `M ≥ 1`) for `E_cut m δ_gap β M T₀`
with an explicit `M`-independent constant `C_Lit(δ_gap) ≥ 1` and universal threshold `T_lit > exp(exp 1)`. -/
theorem pointwise_littlewood_cut_bound {δ_gap β : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hβ0 : 0 < β) :
    ∃ C_Lit : ℝ, 1 ≤ C_Lit ∧
      ∀ (m : UncorrelatedBlockPhaseModel) (M T₀ : ℝ),
        1 ≤ M → Real.exp (Real.exp 1) < T₀ →
        RiemannHypothesis → HardGap δ_gap T₀ →
        E_cut m δ_gap β M T₀ ≤
          C_Lit * (Real.log T₀ / M) *
            Real.exp (2 * C_Lit * Real.log T₀ / Real.log (Real.log T₀)) := by
  obtain ⟨C_Lit, hCL1, hpt⟩ := pointwise_littlewood_E_gap hδ0 hδ_half
  refine ⟨C_Lit, hCL1, fun m M T₀ hM hT hRH hHG => ?_⟩
  set E_exp : ℝ := Real.exp (C_Lit * Real.log T₀ / Real.log (Real.log T₀))
  have hE_pos : 0 < E_exp := Real.exp_pos _
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hlogT_gt1 : 1 < Real.log T₀ := by
    have : Real.exp 1 < Real.log T₀ := by
      rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT
    linarith [Real.exp_one_gt_d9]
  -- Pointwise bound on `cutShellAmp β T₀ τ` for `τ ∈ E_gap δ_gap T₀`: `≤ (1/4) * E_exp`
  have hAmp_bd : ∀ τ ∈ E_gap δ_gap T₀, (cutShellAmp β T₀ τ) ^ 2 ≤ (1 / 16 : ℝ) * E_exp ^ 2 := by
    intro τ hτ
    have hnn : 0 ≤ cutShellAmp β T₀ τ :=
      setIntegral_nonneg measurableSet_Icc fun α _ =>
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (inv_nonneg.mpr (norm_nonneg _))
    have hle : cutShellAmp β T₀ τ ≤ (1 / 4 : ℝ) * E_exp := by
      unfold cutShellAmp
      have hint_const : IntegrableOn (fun _ : ℝ => E_exp) (Set.Icc (0 : ℝ) (1 / 4)) volume :=
        integrableOn_const (by simp)
      have hpw : ∀ α ∈ Set.Icc (0 : ℝ) (1 / 4),
          (Real.log T₀) ^ (-(β * α)) *
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖⁻¹ ≤ E_exp := by
        intro α hα
        have h1 : (Real.log T₀) ^ (-(β * α)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hlogT_gt1.le (by nlinarith [hα.1])
        have h2 := hpt hT hRH hHG hτ hα.1 (by linarith [hα.2])
        calc _ ≤ 1 * E_exp := mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
          _ = E_exp := one_mul _
      have hint_bound : ∫ α in Set.Icc (0 : ℝ) (1 / 4),
            (Real.log T₀) ^ (-(β * α)) *
              ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖⁻¹ ≤
            ∫ _ in Set.Icc (0 : ℝ) (1 / 4), E_exp := by
        by_cases hi : IntegrableOn (fun α : ℝ => (Real.log T₀) ^ (-(β * α)) *
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖⁻¹) (Set.Icc (0 : ℝ) (1 / 4)) volume
        · exact setIntegral_mono_on hi hint_const measurableSet_Icc hpw
        · rw [integral_undef hi]
          exact setIntegral_nonneg measurableSet_Icc fun _ _ => hE_pos.le
      refine hint_bound.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring
    have hsq := pow_le_pow_left₀ hnn hle 2
    linarith [show ((1 / 4 : ℝ) * E_exp) ^ 2 = (1 / 16 : ℝ) * E_exp ^ 2 by ring]
  -- Bound each cut-window average by `(1 / 16) * E_exp ^ 2`
  have hη : 0 < cutEta T₀ := cutEta_pos hT
  have hcut_bd : ∀ b ∈ cutIndices M T₀,
      (1 / (2 * cutEta T₀)) *
        ∫ τ in Set.Icc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀)
            ((b : ℝ) * cutSpacing M T₀ + cutEta T₀),
          (if τ ∈ E_gap δ_gap T₀ then (cutShellAmp β T₀ τ) ^ 2 else 0) ≤
        (1 / 16 : ℝ) * E_exp ^ 2 := by
    intro b _
    set I_b := Set.Icc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀) ((b : ℝ) * cutSpacing M T₀ + cutEta T₀)
    have hconst : IntegrableOn (fun _ : ℝ => (1 / 16 : ℝ) * E_exp ^ 2) I_b volume :=
      integrableOn_const (by simp [I_b])
    have hint_le : ∫ τ in I_b, (if τ ∈ E_gap δ_gap T₀ then (cutShellAmp β T₀ τ) ^ 2 else 0) ≤
        ∫ _ in I_b, ((1 / 16 : ℝ) * E_exp ^ 2) := by
      by_cases hi : IntegrableOn (fun τ : ℝ => if τ ∈ E_gap δ_gap T₀ then (cutShellAmp β T₀ τ) ^ 2 else 0) I_b volume
      · refine setIntegral_mono_on hi hconst measurableSet_Icc fun τ _ => ?_
        by_cases hτ : τ ∈ E_gap δ_gap T₀
        · simp only [hτ, ↓reduceIte]; exact hAmp_bd τ hτ
        · simp only [hτ, ↓reduceIte]; positivity
      · rw [integral_undef hi]
        exact setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity
    have heval : ∫ _ in I_b, ((1 / 16 : ℝ) * E_exp ^ 2) = (2 * cutEta T₀) * ((1 / 16 : ℝ) * E_exp ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [heval] at hint_le
    calc (1 / (2 * cutEta T₀)) * ∫ τ in I_b, (if τ ∈ E_gap δ_gap T₀ then (cutShellAmp β T₀ τ) ^ 2 else 0)
        ≤ (1 / (2 * cutEta T₀)) * ((2 * cutEta T₀) * ((1 / 16 : ℝ) * E_exp ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (1 / 16 : ℝ) * E_exp ^ 2 := by field_simp [hη.ne']
  -- Combine with `jumpVar m ≤ 8` and `cutIndices_card_le`
  have hsum_le : ∑ b ∈ cutIndices M T₀,
      (1 / (2 * cutEta T₀)) *
        ∫ τ in Set.Icc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀)
            ((b : ℝ) * cutSpacing M T₀ + cutEta T₀),
          (if τ ∈ E_gap δ_gap T₀ then (cutShellAmp β T₀ τ) ^ 2 else 0) ≤
      ((cutIndices M T₀).card : ℝ) * ((1 / 16 : ℝ) * E_exp ^ 2) := by
    calc _ ≤ ∑ _b ∈ cutIndices M T₀, ((1 / 16 : ℝ) * E_exp ^ 2) := Finset.sum_le_sum hcut_bd
      _ = ((cutIndices M T₀).card : ℝ) * ((1 / 16 : ℝ) * E_exp ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((cutIndices M T₀).card : ℝ) ≤ T₀ * Real.log T₀ / M := by
    refine (cutIndices_card_le (by linarith) hT).trans ?_
    have h1 : T₀ * cutLogT T₀ / (Real.pi * M) ≤ T₀ * Real.log T₀ / (Real.pi * M) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cutLogT_le_log hT) hT_pos.le) (by positivity)
    have h2 : T₀ * Real.log T₀ / (Real.pi * M) ≤ T₀ * Real.log T₀ / M :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith [Real.pi_gt_three])
    linarith
  have hE_sq : E_exp ^ 2 = Real.exp (2 * C_Lit * Real.log T₀ / Real.log (Real.log T₀)) := by
    dsimp only [E_exp]; rw [sq, ← Real.exp_add]; congr 1; ring
  unfold E_cut
  calc jumpVar m * ((1 / T₀) * _)
      ≤ 8 * ((1 / T₀) * ((T₀ * Real.log T₀ / M) * ((1 / 16 : ℝ) * E_exp ^ 2))) := by
        refine mul_le_mul (jumpVar_le_eight m) ?_ ?_ (by norm_num)
        · refine mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) (by positivity)
        · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => mul_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_Icc fun τ _ => by split_ifs <;> positivity))
    _ = (1 / 2 : ℝ) * (Real.log T₀ / M) * E_exp ^ 2 := by field_simp [hT_pos.ne']; ring
    _ ≤ C_Lit * (Real.log T₀ / M) * Real.exp (2 * C_Lit * Real.log T₀ / Real.log (Real.log T₀)) := by
        rw [hE_sq]
        have hpos : 0 ≤ (Real.log T₀ / M) * Real.exp (2 * C_Lit * Real.log T₀ / Real.log (Real.log T₀)) := by positivity
        nlinarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `pointwise_littlewood_E_gap` instantiates cleanly at `δ_gap = 1 / 2`. -/
example :
    ∃ C_Lit : ℝ, 1 ≤ C_Lit ∧
      ∀ {T₀ t α : ℝ}, Real.exp (Real.exp 1) < T₀ →
        RiemannHypothesis → HardGap (1 / 2) T₀ →
        t ∈ E_gap (1 / 2) T₀ → 0 ≤ α → α ≤ 1 / 2 →
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
          Real.exp (C_Lit * Real.log T₀ / Real.log (Real.log T₀)) :=
  pointwise_littlewood_E_gap (by norm_num) le_rfl

end HardGapBarrier1.HarperComb
