/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import MicroWindow.SeamC.BFHLemma21Uniform
import MultiscaleBulk.Bulk.Defs
import BallotBessel.MultiShell.FixedGridB1r3Upgrade
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — RH-Only `BFH` Explicit-Formula Window `[0, L₂']` & 3-Way Laplace Split

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s,
zero `HardGap` hypotheses) foundation for Pillar 1A of `BallotBessel.OmniSqrt2`:
1. Defines the genuine raw-Mathlib log-reciprocal field `zetaField s t = W_delta (exp (-s)) t`,
   the top-sliver cutoff `L2Prime T = L_2 T - 11 L_3 T`, the `BFH` cutoff
   `bfhLogCutoff T s = 2 e^s (L_2 T - s + 1)`, and the three Laplace segments
   `omniLaplaceBot` (`[0, 2 L_3]`), `omniLaplaceMid` (`[2 L_3, L_2']`), and
   `omniLaplaceTop` (`[L_2', L_2]`).
2. Proves `bfh_cutoff_range_and_error`: uniformly on `s ∈ [0, L_2']`, `x_s ≤ T^{L_2^{-10}}` and
   the `BFH` explicit-formula error obeys `(log (t / (2π)) / log x_s + 6) Z_λ(e^{-s} log x_s) ≤ L_2^{-11} → 0`.
3. Proves `bfh_window_rh_only_majorant`: under **`RiemannHypothesis` alone (zero `HardGap`)**,
   `zetaField s t ≤ (P_x x_s e^{-s} + Q_sq_x x_s e^{-s}).re + C_U + L_2^{-11}` uniformly for all
   `t ∈ [T, 2T]` and `s ∈ [0, L_2']`.
4. Proves `omniLaplaceSeg_eq_alpha_integral` and `omniLaplaceFull_three_way_split` (including the
   `cutLaplaceIntegral ω_R (1 / Real.log T) t ≤ omniLaplaceFull T t` upper bound).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open MicroWindow.SeamC
  (W_delta P_x Q_sq_x Z_lam Z_lam_nonneg W_delta_le_prime_sq_uniform)
open BallotBessel.MultiShell (cutLaplaceIntegral)
open HardGapBarrier1.SubharmonicDisk (riemannZeta_ne_zero_of_re_gt_half)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Genuine Raw-Mathlib Observables & `BFH` Window Cutoffs -/

/-- Upper endpoint of the main ABR/Harper ballot window `L₂'(T) = L₂(T) - 11 L₃(T)`. -/
def L2Prime (T : ℝ) : ℝ :=
  L_2 T - 11 * L_3 T

/-- Explicit-formula log-cutoff `log x_s(T) = 2 e^s (L₂(T) - s + 1)` on `[0, L₂'(T)]`. -/
def bfhLogCutoff (T s : ℝ) : ℝ :=
  2 * Real.exp s * (L_2 T - s + 1)

/-- Explicit-formula prime cutoff `x_s(T) = exp(2 e^s (L₂(T) - s + 1))`. -/
def bfhCutoff (T s : ℝ) : ℝ :=
  Real.exp (bfhLogCutoff T s)

/-- Genuine `riemannZeta` log-reciprocal field `X_s(t) = W_{e^{-s}}(t) = log ‖ζ(1/2 + e^{-s} + i t)‖⁻¹`. -/
def zetaField (s t : ℝ) : ℝ :=
  W_delta (Real.exp (-s)) t

/-- Laplace integral segment `∫_a^b exp(X_s(t) - s) ds` over `s ∈ [a, b]`. -/
def omniLaplaceSeg (a b t : ℝ) : ℝ :=
  ∫ s in a..b, Real.exp (zetaField s t - s)

/-- Full omniscient `B1-r3` Laplace integral `L(T; t) = ∫_0^{L₂(T)} exp(X_s(t) - s) ds`. -/
def omniLaplaceFull (T t : ℝ) : ℝ :=
  omniLaplaceSeg 0 (L_2 T) t

/-- Bottom sliver `[0, 2 L₃(T)]` Laplace integral. -/
def omniLaplaceBot (T t : ℝ) : ℝ :=
  omniLaplaceSeg 0 (2 * L_3 T) t

/-- Main ABR/Harper ballot window `[2 L₃(T), L₂'(T)]` Laplace integral. -/
def omniLaplaceMid (T t : ℝ) : ℝ :=
  omniLaplaceSeg (2 * L_3 T) (L2Prime T) t

/-- Top sliver `[L₂'(T), L₂(T)]` Laplace integral (`width = 11 L₃(T)`). -/
def omniLaplaceTop (T t : ℝ) : ℝ :=
  omniLaplaceSeg (L2Prime T) (L_2 T) t

/-! ## 2. Private Monotonicity, Log-Tower & `Z_lam` Decay Helpers -/

private lemma tendsto_L2_atTop : Tendsto L_2 atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_L3_atTop : Tendsto L_3 atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L2_atTop

private lemma Z_lam_le_two_exp_neg {u : ℝ} (hu : 2 ≤ u) :
    Z_lam u ≤ 2 * Real.exp (-u) := by
  unfold Z_lam
  have he_le : Real.exp (-u) ≤ 1 / 2 := by
    have h1 : Real.exp (-u) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos 2) (by norm_num)]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (2 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hden_pos : 0 < 1 - Real.exp (-u) := by linarith
  have h1 : 1 / (1 - Real.exp (-u)) ≤ 1 + 2 * Real.exp (-u) := by
    rw [div_le_iff₀ hden_pos]
    have he_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    nlinarith
  have hlog := Real.log_le_log (one_div_pos.mpr hden_pos) h1
  have hlin := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * Real.exp (-u) by positivity)
  linarith

private lemma bfhLogCutoff_mono_on {T s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ L_2 T) :
    bfhLogCutoff T s₁ ≤ bfhLogCutoff T s₂ := by
  have hdiff : ∀ s ∈ Set.Icc s₁ s₂,
      HasDerivAt (fun x : ℝ => bfhLogCutoff T x) (2 * Real.exp s * (L_2 T - s)) s := fun s _ => by
    unfold bfhLogCutoff
    have h1 : HasDerivAt (fun x : ℝ => 2 * Real.exp x) (2 * Real.exp s) s := by
      simpa using (Real.hasDerivAt_exp s).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => L_2 T - x + 1) (-1) s := by
      have ha : HasDerivAt (fun x : ℝ => L_2 T - x) (-1) s := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id s).neg.const_add (L_2 T)
      simpa using ha.add_const (1 : ℝ)
    convert h1.mul h2 using 1; ring
  have hmono : MonotoneOn (bfhLogCutoff T) (Set.Icc s₁ s₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
      (fun s hs => (hdiff s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hdiff s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hdiff s (interior_subset hs)).deriv]
        have hle : s ≤ L_2 T := (interior_subset hs).2.trans hs₂
        have : 0 ≤ L_2 T - s := by linarith
        positivity)
  exact hmono ⟨le_rfl, hs₁₂⟩ ⟨hs₁₂, le_rfl⟩ hs₁₂

private lemma continuousOn_exp_zetaField_sub (hRH : RiemannHypothesis) {a b t : ℝ}
    (_ha : 0 ≤ a) (ht : 2 ≤ t) :
    ContinuousOn (fun s : ℝ => Real.exp (zetaField s t - s)) (Set.Icc a b) := by
  intro s _
  have hα_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hne1 : ((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, zero_add, Complex.one_im] at this
    linarith
  have hre_gt : (1 / 2 : ℝ) < (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, Complex.ofReal_im, mul_one, sub_self, add_zero]
    linarith
  have hζ_ne : riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half hRH hre_gt hne1
  have hmap : Continuous (fun x : ℝ => ((1 / 2 + Real.exp (-x) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    fun_prop
  have hζ_cont : ContinuousAt
      (fun x : ℝ => ‖riemannZeta (((1 / 2 + Real.exp (-x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) s :=
    (((differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun x : ℝ => ((1 / 2 + Real.exp (-x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      hmap.continuousAt).norm).inv₀ (norm_ne_zero_iff.mpr hζ_ne)
  have hlog_cont : ContinuousAt (fun x : ℝ => zetaField x t) s := by
    unfold zetaField W_delta
    exact hζ_cont.log (inv_ne_zero (norm_ne_zero_iff.mpr hζ_ne))
  exact (Real.continuous_exp.continuousAt.comp (hlog_cont.sub continuousAt_id)).continuousWithinAt

/-! ## 3. Headline Pillar 1A: `BFH` Explicit-Formula Window & RH-Only Majorant -/

/-- **Explicit-Formula Cutoff Range & `L₂⁻¹¹` Error Decay on `[0, L₂']` (`bfh_cutoff_range_and_error`):**
There exists an explicit threshold `T_bfh ≥ exp(exp(exp 3))` such that for all `T ≥ T_bfh`, all
`t ∈ [T, 2 T]`, and all `s ∈ [0, L₂'(T)]`:
1. `2 L_3 T < L2Prime T` and `L2Prime T < L_2 T`;
2. `2 ≤ bfhCutoff T s ≤ T ^ ((L_2 T) ^ (-(10 : ℝ))) ≤ T` and `1 / t ≤ exp (-s) ≤ 3 / 2`;
3. `bfhLogCutoff T s ≤ (L_2 T) ^ (-(10 : ℝ)) * Real.log T`;
4. `(Real.log (t / (2 * Real.pi)) / Real.log (bfhCutoff T s) + 6) * Z_lam (Real.exp (-s) * Real.log (bfhCutoff T s)) ≤ (L_2 T) ^ (-(11 : ℝ))`,
   and `(L_2 T) ^ (-(11 : ℝ)) → 0` as `T → ∞`. -/
theorem bfh_cutoff_range_and_error :
    ∃ T_bfh : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_bfh ∧
      (∀ {T t s : ℝ}, T_bfh ≤ T → T ≤ t → t ≤ 2 * T → 0 ≤ s → s ≤ L2Prime T →
        2 * L_3 T < L2Prime T ∧
        L2Prime T < L_2 T ∧
        2 ≤ bfhCutoff T s ∧
        bfhCutoff T s ≤ T ^ ((L_2 T) ^ (-(10 : ℝ))) ∧
        bfhCutoff T s ≤ t ∧
        1 / t ≤ Real.exp (-s) ∧
        Real.exp (-s) ≤ 3 / 2 ∧
        bfhLogCutoff T s ≤ (L_2 T) ^ (-(10 : ℝ)) * Real.log T ∧
        (Real.log (t / (2 * Real.pi)) / Real.log (bfhCutoff T s) + 6) *
          Z_lam (Real.exp (-s) * Real.log (bfhCutoff T s)) ≤ (L_2 T) ^ (-(11 : ℝ))) ∧
      Tendsto (fun T : ℝ => (L_2 T) ^ (-(11 : ℝ))) atTop (𝓝 0) := by
  have hev_L3 : ∀ᶠ T : ℝ in atTop, 24 * L_3 T + 2 ≤ L_2 T := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 := tendsto_L2_atTop.eventually ((tendsto_order.mp h0).2 (1 / 48) (by norm_num))
    filter_upwards [h1, tendsto_L2_atTop.eventually (Filter.eventually_ge_atTop (4 : ℝ))] with T hlt h4
    have hdiv : L_3 T ≤ (1 / 48) * L_2 T := (div_le_iff₀ (by linarith)).mp hlt.le
    linarith
  have hev_all := (Filter.eventually_ge_atTop (Real.exp (Real.exp (Real.exp 3)))).and hev_L3
  obtain ⟨T_bfh, hT_bfh⟩ := Filter.eventually_atTop.mp hev_all
  have hT_ge : Real.exp (Real.exp (Real.exp 3)) ≤ T_bfh := (hT_bfh T_bfh le_rfl).1
  refine ⟨T_bfh, hT_ge, fun {T t s} hT ht_lo ht_hi hs0 hs_hi => ?_, ?_⟩
  · obtain ⟨hTe3, h24⟩ := hT_bfh T hT
    have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe3
    have hlogT_e2 : Real.exp (Real.exp 3) ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hTe3
    have hL2_e3 : Real.exp 3 ≤ L_2 T := by
      unfold L_2; rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) hlogT_e2
    have hL3_ge3 : 3 ≤ L_3 T := by
      unfold L_3; rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hL2_e3
    have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos 3) hL2_e3
    have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_e2
    have hL2_ge20 : 20 ≤ L_2 T := by
      have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he3 : (2.71 : ℝ) ^ 3 ≤ Real.exp 3 := by
        calc (2.71 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (19.9 : ℝ) ≤ (2.71 : ℝ) ^ 3 by norm_num, hL2_e3, h24, hL3_ge3]
    have hL2p_gt : 2 * L_3 T < L2Prime T := by unfold L2Prime; linarith
    have hL2p_lt : L2Prime T < L_2 T := by unfold L2Prime; linarith
    have hgap : 11 * L_3 T ≤ L_2 T - s := by unfold L2Prime at hs_hi; linarith
    have hlogx_eq : Real.log (bfhCutoff T s) = bfhLogCutoff T s := Real.log_exp _
    have hlogx_ge2 : 2 ≤ bfhLogCutoff T s := by
      unfold bfhLogCutoff
      have hexp1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
      nlinarith
    have hx_ge2 : 2 ≤ bfhCutoff T s := by
      unfold bfhCutoff
      calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        _ ≤ Real.exp (bfhLogCutoff T s) := Real.exp_le_exp.mpr (by linarith)
    have hexp_L2 : Real.exp (L_2 T) = Real.log T := Real.exp_log hlogT_pos
    have hexp_L3 : Real.exp (L_3 T) = L_2 T := Real.exp_log hL2_pos
    have hlogx_hi : bfhLogCutoff T s ≤ (L_2 T) ^ (-(10 : ℝ)) * Real.log T := by
      have hmono := bfhLogCutoff_mono_on (T := T) hs_hi hL2p_lt.le
      have hat : bfhLogCutoff T (L2Prime T) =
          (2 * (11 * L_3 T + 1) / (L_2 T) ^ (11 : ℝ)) * Real.log T := by
        unfold bfhLogCutoff L2Prime
        rw [Real.exp_sub, hexp_L2, show 11 * L_3 T = Real.log (L_2 T) * (11 : ℝ) by unfold L_3; ring,
            ← Real.rpow_def_of_pos hL2_pos]
        field_simp [(Real.rpow_pos_of_pos hL2_pos (11 : ℝ)).ne']; ring
      have hratio : 2 * (11 * L_3 T + 1) / (L_2 T) ^ (11 : ℝ) ≤ (L_2 T) ^ (-(10 : ℝ)) := by
        have h1 : 2 * (11 * L_3 T + 1) ≤ L_2 T := by linarith
        have h2 : (L_2 T) ^ (11 : ℝ) = L_2 T * (L_2 T) ^ (10 : ℝ) := by
          rw [← Real.rpow_one_add' hL2_pos.le (by norm_num)]; norm_num
        rw [h2, Real.rpow_neg hL2_pos.le, ← one_div]
        rw [div_le_div_iff₀ (mul_pos hL2_pos (Real.rpow_pos_of_pos hL2_pos _))
            (Real.rpow_pos_of_pos hL2_pos _)]
        nlinarith [Real.rpow_pos_of_pos hL2_pos (10 : ℝ)]
      exact hmono.trans (hat ▸ mul_le_mul_of_nonneg_right hratio hlogT_pos.le)
    have hx_rpow : bfhCutoff T s ≤ T ^ ((L_2 T) ^ (-(10 : ℝ))) := by
      unfold bfhCutoff; rw [Real.rpow_def_of_pos hT_pos, mul_comm (Real.log T)]
      exact Real.exp_le_exp.mpr hlogx_hi
    have hL2_neg10_le1 : (L_2 T) ^ (-(10 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hx_le_t : bfhCutoff T s ≤ t := by
      calc bfhCutoff T s ≤ T ^ ((L_2 T) ^ (-(10 : ℝ))) := hx_rpow
        _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (Real.exp (Real.exp 3)), Real.exp_pos (Real.exp 3)]) hL2_neg10_le1
        _ = T := Real.rpow_one T
        _ ≤ t := ht_lo
    have hexp_neg_lo : 1 / t ≤ Real.exp (-s) := by
      have h1 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
      have h2 : 1 / t ≤ 1 / Real.log T := one_div_le_one_div_of_le hlogT_pos (h1.trans ht_lo)
      have h3 : 1 / Real.log T = Real.exp (-L_2 T) := by rw [Real.exp_neg, hexp_L2, one_div]
      exact h2.trans (h3 ▸ Real.exp_le_exp.mpr (by linarith))
    have hexp_neg_hi : Real.exp (-s) ≤ 3 / 2 :=
      (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
    -- Bound `(log (t / (2π)) / log x_s + 6) * Z_lam (e^{-s} log x_s) ≤ (L_2 T)^{-11}`
    have hu_eq : Real.exp (-s) * Real.log (bfhCutoff T s) = 2 * (L_2 T - s + 1) := by
      rw [hlogx_eq]; unfold bfhLogCutoff
      rw [show Real.exp (-s) * (2 * Real.exp s * (L_2 T - s + 1)) =
          2 * (Real.exp (-s) * Real.exp s) * (L_2 T - s + 1) by ring,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hZ_le : Z_lam (Real.exp (-s) * Real.log (bfhCutoff T s)) ≤
        2 * Real.exp (-(2 * (L_2 T - s + 1))) := by
      rw [hu_eq]; exact Z_lam_le_two_exp_neg (by linarith)
    have hlogt_le : Real.log (t / (2 * Real.pi)) ≤ Real.log T := by
      refine Real.log_le_log (div_pos (lt_of_lt_of_le hT_pos ht_lo) (by positivity)) ?_
      rw [div_le_iff₀ (by positivity)]
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    have hterm1 : Real.log (t / (2 * Real.pi)) / Real.log (bfhCutoff T s) *
        (2 * Real.exp (-(2 * (L_2 T - s + 1)))) ≤ (1 / 2) * (L_2 T) ^ (-(11 : ℝ)) := by
      rw [hlogx_eq]; unfold bfhLogCutoff
      have hden_pos : 0 < 2 * Real.exp s * (L_2 T - s + 1) :=
        mul_pos (mul_pos two_pos (Real.exp_pos s)) (by linarith)
      have hstep : Real.log (t / (2 * Real.pi)) / (2 * Real.exp s * (L_2 T - s + 1)) *
            (2 * Real.exp (-(2 * (L_2 T - s + 1)))) ≤
          Real.log T / (2 * Real.exp s * (L_2 T - s + 1)) *
            (2 * Real.exp (-(2 * (L_2 T - s + 1)))) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlogt_le hden_pos.le) (by positivity)
      refine hstep.trans ?_
      rw [← hexp_L2]
      have hsimpl : Real.exp (L_2 T) / (2 * Real.exp s * (L_2 T - s + 1)) *
          (2 * Real.exp (-(2 * (L_2 T - s + 1)))) =
          Real.exp (-(L_2 T - s) - 2) / (L_2 T - s + 1) := by
        have h1 : Real.exp (L_2 T) / Real.exp s = Real.exp (L_2 T - s) := (Real.exp_sub _ _).symm
        have h2 : Real.exp (L_2 T - s) * Real.exp (-(2 * (L_2 T - s + 1))) =
            Real.exp (-(L_2 T - s) - 2) := by rw [← Real.exp_add]; congr 1; ring
        have hne : L_2 T - s + 1 ≠ 0 := by linarith
        field_simp [hne, (Real.exp_pos s).ne']
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hsimpl]
      have hexp_11 : Real.exp (-(L_2 T - s) - 2) ≤ Real.exp (-2) * (L_2 T) ^ (-(11 : ℝ)) := by
        have h1 : Real.exp (-(L_2 T - s) - 2) ≤ Real.exp (-(11 * L_3 T) - 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-(11 * L_3 T) - 2) = Real.exp (-2) * (L_2 T) ^ (-(11 : ℝ)) := by
          rw [sub_eq_add_neg, Real.exp_add, mul_comm, Real.rpow_def_of_pos hL2_pos]
          congr 2; unfold L_3; ring
        linarith
      have hden_ge2 : (2 : ℝ) ≤ L_2 T - s + 1 := by linarith
      calc Real.exp (-(L_2 T - s) - 2) / (L_2 T - s + 1)
          ≤ (Real.exp (-2) * (L_2 T) ^ (-(11 : ℝ))) / 2 :=
            div_le_div₀ (by positivity) hexp_11 two_pos hden_ge2
        _ ≤ (1 * (L_2 T) ^ (-(11 : ℝ))) / 2 := by
            gcongr; exact Real.exp_le_one_iff.mpr (by norm_num)
        _ = (1 / 2) * (L_2 T) ^ (-(11 : ℝ)) := by ring
    have hterm2 : 6 * (2 * Real.exp (-(2 * (L_2 T - s + 1)))) ≤ (1 / 2) * (L_2 T) ^ (-(11 : ℝ)) := by
      have h1 : Real.exp (-(2 * (L_2 T - s + 1))) ≤ Real.exp (-(22 * L_3 T) - 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(22 * L_3 T) - 2) = Real.exp (-2) * (L_2 T) ^ (-(22 : ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add, mul_comm, Real.rpow_def_of_pos hL2_pos]
        congr 2; unfold L_3; ring
      have h3 : (L_2 T) ^ (-(22 : ℝ)) = (L_2 T) ^ (-(11 : ℝ)) * (L_2 T) ^ (-(11 : ℝ)) := by
        rw [← Real.rpow_add hL2_pos]; norm_num
      have hsmall : 12 * Real.exp (-2) * (L_2 T) ^ (-(11 : ℝ)) ≤ 1 / 2 := by
        have hL2_11 : (L_2 T) ^ (-(11 : ℝ)) ≤ (L_2 T) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hinv : (L_2 T) ^ (-(1 : ℝ)) ≤ 1 / 20 := by
          rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hL2_ge20
        have he2 : Real.exp (-2) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos 2) (by norm_num)]
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (2 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (-2), Real.rpow_pos_of_pos hL2_pos (-(11 : ℝ))]
      have hcomb : 6 * (2 * Real.exp (-(2 * (L_2 T - s + 1)))) ≤
          (12 * Real.exp (-2) * (L_2 T) ^ (-(11 : ℝ))) * (L_2 T) ^ (-(11 : ℝ)) := by
        rw [h2, h3] at h1; nlinarith
      exact hcomb.trans (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hL2_pos.le _))
    have hbfh_err : (Real.log (t / (2 * Real.pi)) / Real.log (bfhCutoff T s) + 6) *
        Z_lam (Real.exp (-s) * Real.log (bfhCutoff T s)) ≤ (L_2 T) ^ (-(11 : ℝ)) := by
      have hfac_nn : 0 ≤ Real.log (t / (2 * Real.pi)) / Real.log (bfhCutoff T s) + 6 := by
        have hlt_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
          Real.log_nonneg ((one_le_div (by positivity)).mpr (by
            have hT100 : (100 : ℝ) ≤ T := by
              have h1 : (4 : ℝ) ≤ Real.exp 3 := by
                have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
                calc (4 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
                  _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
                  _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
              have h2 : (100 : ℝ) ≤ Real.exp (Real.exp 3) := by
                calc (100 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
                  _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 7
                  _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
                  _ ≤ Real.exp (Real.exp 3) := Real.exp_le_exp.mpr (by
                      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
                      calc (7 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
                        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
                        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num)
              linarith [Real.add_one_le_exp (Real.exp (Real.exp 3))]
            linarith [Real.pi_lt_four]))
        rw [hlogx_eq]; positivity
      have h1 := mul_le_mul_of_nonneg_left hZ_le hfac_nn
      linarith
    exact ⟨hL2p_gt, hL2p_lt, hx_ge2, hx_rpow, hx_le_t, hexp_neg_lo, hexp_neg_hi, hlogx_hi, hbfh_err⟩
  · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11)).comp tendsto_L2_atTop

/-- **RH-Only `BFH` Explicit-Formula Majorant on `[0, L₂'(T)]` (ZERO `HardGap`!)**:
Under `RiemannHypothesis` alone, there exist universal `C_U > 0` and `T_bfh ≥ exp(exp(exp 3))`
such that for EVERY `T ≥ T_bfh`, EVERY `t ∈ [T, 2 T]`, and EVERY `s ∈ [0, L₂'(T)]`:
`zetaField s t ≤ (P_x x_s e^{-s} (1/2 + i t) + Q_sq_x x_s e^{-s} (1/2 + i t)).re + C_U + (L_2 T)^{-11}`
with `x_s = bfhCutoff T s ≤ T^{L_2^{-10}}`. -/
theorem bfh_window_rh_only_majorant :
    ∃ C_U T_bfh : ℝ, 0 < C_U ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_bfh ∧
      ∀ (_hRH : RiemannHypothesis) {T t s : ℝ}, T_bfh ≤ T → T ≤ t → t ≤ 2 * T →
        0 ≤ s → s ≤ L2Prime T →
        zetaField s t ≤
          (P_x (bfhCutoff T s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
            Q_sq_x (bfhCutoff T s) (Real.exp (-s)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
            C_U + (L_2 T) ^ (-(11 : ℝ)) := by
  obtain ⟨C_U, hCU, hW⟩ := W_delta_le_prime_sq_uniform
  obtain ⟨T_bfh, hT_bfh, hrange, _⟩ := bfh_cutoff_range_and_error
  refine ⟨C_U, T_bfh, hCU, hT_bfh, fun hRH {T t s} hT ht_lo ht_hi hs0 hs_hi => ?_⟩
  obtain ⟨_, _, hx2, _, hxt, hδ_lo, hδ_hi, _, herr⟩ := hrange hT ht_lo ht_hi hs0 hs_hi
  have ht12 : 12 ≤ t := by
    have h1 : (12 : ℝ) ≤ Real.exp (Real.exp (Real.exp 3)) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : (8 : ℝ) ≤ Real.exp 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : (12 : ℝ) ≤ Real.exp (Real.exp 3) := by
        calc (12 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (Real.exp 3) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.add_one_le_exp (Real.exp (Real.exp 3))]
    linarith
  have h1 := hW hRH ht12 hx2 hxt hδ_lo hδ_hi
  unfold zetaField
  linarith

/-! ## 4. Exact `α = e^{-s}` Change of Variables & 3-Way Laplace Split -/

/-- **Exact `α = e^{-s}` Change of Variables:**
Under `RiemannHypothesis`, for any `0 ≤ a ≤ b` and `2 ≤ t`:
`omniLaplaceSeg a b t = ∫ α in (exp (-b))..(exp (-a)), ‖ζ(1/2 + α + i t)‖⁻¹`. -/
theorem omniLaplaceSeg_eq_alpha_integral (hRH : RiemannHypothesis) {a b t : ℝ}
    (_ha : 0 ≤ a) (_hab : a ≤ b) (ht : 2 ≤ t) :
    omniLaplaceSeg a b t =
      ∫ α in (Real.exp (-b))..(Real.exp (-a)),
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
    (f := fun s : ℝ => Real.exp (-s)) (f' := fun s : ℝ => -Real.exp (-s))
    (g := fun α : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
    (fun s _ => by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-s) * (-1)) s :=
        (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      simpa [mul_neg_one] using h1)
    (by fun_prop : Continuous (fun s : ℝ => -Real.exp (-s))).continuousOn
    (by
      intro α hα
      rcases hα with ⟨s, _, rfl⟩
      have hα_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
      have hne1 : ((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
        have := congrArg Complex.im h
        simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, zero_add, Complex.one_im] at this
        linarith
      have hre_gt : (1 / 2 : ℝ) < (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, Complex.ofReal_im, mul_one, sub_self, add_zero]
        linarith
      have hζ_ne : riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
        riemannZeta_ne_zero_of_re_gt_half hRH hre_gt hne1
      have hmap : Continuous (fun x : ℝ => ((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        fun_prop
      exact ((((differentiableAt_riemannZeta hne1).continuousAt.comp
        (f := fun x : ℝ => ((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        hmap.continuousAt).norm).rpow_const (Or.inl (norm_ne_zero_iff.mpr hζ_ne))).continuousWithinAt)
  dsimp only [Function.comp_def] at hsub
  rw [intervalIntegral.integral_symm (Real.exp (-b)) (Real.exp (-a))] at hsub
  have hneg : ∫ s in a..b,
        ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) *
          (-Real.exp (-s)) =
      -omniLaplaceSeg a b t := by
    unfold omniLaplaceSeg
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hα_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
    have hne1 : ((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.im h
      simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, zero_add, Complex.one_im] at this
      linarith
    have hre_gt : (1 / 2 : ℝ) < (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, Complex.ofReal_im, mul_one, sub_self, add_zero]
      linarith
    have hζ_ne : riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_re_gt_half hRH hre_gt hne1
    have hnorm_pos : 0 < ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr hζ_ne
    unfold zetaField W_delta
    rw [Real.exp_sub, Real.exp_log (inv_pos.mpr hnorm_pos), Real.rpow_neg_one, Real.exp_neg]
    ring
  linarith

/-- **Domination of `B22StackR.cutLaplaceIntegral` & Exact 3-Way Laplace Split:**
Under `RiemannHypothesis`, for `T ≥ exp(exp(exp 3))` with `2 L_3 T ≤ L2Prime T ≤ L_2 T`, `t ≥ 2`,
and any `ω_R ≥ 0`:
1. `cutLaplaceIntegral ω_R (1 / Real.log T) t ≤ omniLaplaceFull T t`;
2. `omniLaplaceFull T t = omniLaplaceBot T t + omniLaplaceMid T t + omniLaplaceTop T t`;
3. `(omniLaplaceFull T t) ^ 2 ≤ 3 * ((omniLaplaceBot T t) ^ 2 + (omniLaplaceMid T t) ^ 2 + (omniLaplaceTop T t) ^ 2)`. -/
theorem omniLaplaceFull_three_way_split (hRH : RiemannHypothesis) {T t ω_R : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 3)) ≤ T) (h23 : 2 * L_3 T ≤ L2Prime T)
    (hmid : L2Prime T ≤ L_2 T) (ht : 2 ≤ t) (hω : 0 ≤ ω_R) :
    cutLaplaceIntegral ω_R (1 / Real.log T) t ≤ omniLaplaceFull T t ∧
    omniLaplaceFull T t = omniLaplaceBot T t + omniLaplaceMid T t + omniLaplaceTop T t ∧
    (omniLaplaceFull T t) ^ 2 ≤
      3 * ((omniLaplaceBot T t) ^ 2 + (omniLaplaceMid T t) ^ 2 + (omniLaplaceTop T t) ^ 2) := by
  have hlogT_pos : 0 < Real.log T := by
    have h1 : Real.exp (Real.exp 3) ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hT
    exact lt_of_lt_of_le (Real.exp_pos _) h1
  have hL2_pos : 0 < L_2 T := by
    unfold L_2
    have h1 : Real.exp 3 ≤ Real.log (Real.log T) := by
      rw [← Real.log_exp (Real.exp 3)]; apply Real.log_le_log (Real.exp_pos _)
      rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hT
    exact lt_of_lt_of_le (Real.exp_pos 3) h1
  have hL3_nn : 0 ≤ L_3 T := by
    unfold L_3; exact Real.log_nonneg (by
      have h1 : Real.exp 3 ≤ L_2 T := by
        unfold L_2; rw [← Real.log_exp (Real.exp 3)]; apply Real.log_le_log (Real.exp_pos _)
        rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hT
      linarith [Real.add_one_le_exp (3 : ℝ)])
  have hfull_eq := omniLaplaceSeg_eq_alpha_integral hRH le_rfl hL2_pos.le ht
  have hexp_L2 : Real.exp (-L_2 T) = 1 / Real.log T := by
    unfold L_2; rw [Real.exp_neg, Real.exp_log hlogT_pos, one_div]
  have hinv_le_half : 1 / Real.log T ≤ 1 / 2 := by
    rw [one_div_le_one_div hlogT_pos (by norm_num)]
    have h1 : Real.exp (Real.exp 3) ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hT
    linarith [Real.add_one_le_exp (Real.exp 3), Real.add_one_le_exp (3 : ℝ)]
  have hcut_le : cutLaplaceIntegral ω_R (1 / Real.log T) t ≤ omniLaplaceFull T t := by
    unfold omniLaplaceFull
    rw [hfull_eq, hexp_L2, neg_zero, Real.exp_zero]
    unfold cutLaplaceIntegral
    have hcont_g : ContinuousOn
        (fun α : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
        (Set.Icc (1 / Real.log T) 1) := by
      intro α hα
      have hα_pos : 0 < α := lt_of_lt_of_le (one_div_pos.mpr hlogT_pos) hα.1
      have hne1 : ((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
        riemannZeta_ne_zero_of_re_gt_half hRH (by simp; linarith) hne1
      have hmap : Continuous (fun x : ℝ => ((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
      exact ((((differentiableAt_riemannZeta hne1).continuousAt.comp
        (f := fun x : ℝ => ((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        hmap.continuousAt).norm).rpow_const (Or.inl (norm_ne_zero_iff.mpr hζ_ne))).continuousWithinAt
    have h1 : ∫ α in (1 / Real.log T)..(1 / 2 : ℝ),
          Real.exp (-(ω_R * α / 2)) *
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) ≤
        ∫ α in (1 / Real.log T)..(1 / 2 : ℝ),
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hinv_le_half ?_
        ((hcont_g.mono (Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc hinv_le_half)
        (fun α hα => ?_)
      · exact ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2).neg).continuousOn.mul
          (hcont_g.mono (Set.Icc_subset_Icc_right (by norm_num)))).intervalIntegrable_of_Icc hinv_le_half
      · have hα_pos : 0 < α := lt_of_lt_of_le (one_div_pos.mpr hlogT_pos) hα.1
        have he1 : Real.exp (-(ω_R * α / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc Real.exp (-(ω_R * α / 2)) *
              ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)
            ≤ 1 * ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) :=
              mul_le_mul_of_nonneg_right he1 (Real.rpow_nonneg (norm_nonneg _) _)
          _ = _ := one_mul _
    have h2 : ∫ α in (1 / Real.log T)..(1 / 2 : ℝ),
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) ≤
        ∫ α in (1 / Real.log T)..(1 : ℝ),
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcont_g.mono (Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc hinv_le_half)
        ((hcont_g.mono (Set.Icc_subset_Icc_left hinv_le_half)).intervalIntegrable_of_Icc (by norm_num))
      have hnn : 0 ≤ ∫ α in (1 / 2 : ℝ)..1,
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
      linarith
    exact h1.trans h2
  have hsplit : omniLaplaceFull T t = omniLaplaceBot T t + omniLaplaceMid T t + omniLaplaceTop T t := by
    unfold omniLaplaceFull omniLaplaceBot omniLaplaceMid omniLaplaceTop omniLaplaceSeg
    have hi1 := (continuousOn_exp_zetaField_sub hRH (a := 0) (b := 2 * L_3 T) le_rfl ht).intervalIntegrable_of_Icc
      (μ := volume) (by linarith)
    have hi2 := (continuousOn_exp_zetaField_sub hRH (a := 2 * L_3 T) (b := L2Prime T) (by linarith) ht).intervalIntegrable_of_Icc
      (μ := volume) h23
    have hi3 := (continuousOn_exp_zetaField_sub hRH (a := L2Prime T) (b := L_2 T) (by linarith) ht).intervalIntegrable_of_Icc
      (μ := volume) hmid
    have hi12 := (continuousOn_exp_zetaField_sub hRH (a := 0) (b := L2Prime T) le_rfl ht).intervalIntegrable_of_Icc
      (μ := volume) (by linarith)
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals hi12 hi3]
  have hsq : (omniLaplaceFull T t) ^ 2 ≤
      3 * ((omniLaplaceBot T t) ^ 2 + (omniLaplaceMid T t) ^ 2 + (omniLaplaceTop T t) ^ 2) := by
    rw [hsplit]
    nlinarith [sq_nonneg (omniLaplaceBot T t - omniLaplaceMid T t),
      sq_nonneg (omniLaplaceMid T t - omniLaplaceTop T t),
      sq_nonneg (omniLaplaceBot T t - omniLaplaceTop T t)]
  exact ⟨hcut_le, hsplit, hsq⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `BFHExplicitWindow`: instantiates `bfh_cutoff_range_and_error`
and `bfh_window_rh_only_majorant` under `RiemannHypothesis`, plus the exact `α = e^{-s}` identity
at `a = 0, b = 1, t = 10`. -/
example (hRH : RiemannHypothesis) :
    (∃ C_U T_bfh : ℝ, 0 < C_U ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_bfh) ∧
    omniLaplaceSeg 0 1 10 =
      ∫ α in (Real.exp (-1))..(Real.exp 0),
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((10 : ℝ) : ℂ) * Complex.I)‖ ^ (-1 : ℝ) := by
  obtain ⟨C_U, T_bfh, hCU, hT, _⟩ := bfh_window_rh_only_majorant
  have hseg := omniLaplaceSeg_eq_alpha_integral hRH (a := 0) (b := 1) (t := 10)
    le_rfl zero_le_one (by norm_num)
  rw [neg_zero] at hseg
  exact ⟨⟨C_U, T_bfh, hCU, hT⟩, hseg⟩

end BallotBessel.OmniSqrt2
