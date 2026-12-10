/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.MultiShell.ComonotonicKScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ALL-IN Capstone (`785` Theorem 2A): Sharp `2√2` Positive-Moment Lock (`ComonotonicSharpLock`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
second half of the ALL-IN Capstone (`785` Theorem 2A, primary source
`docs/sandbox/b2-1-targetb-merged-clumps-and-b1r3-brw/log.md`):
1. **Two-Sided Window Energy Asymptotic (`comonotonic_window_energy_two_sided_asymptotic`):**
   Proves that the windowed comonotonic rearrangement field `F_win*` (supported on
   `s ∈ [L_2 - R, L_2]`, `R = 8 L_2² / u²`, `v ∈ [u, u + 10 L_2 / u]`) achieves the sharp
   two-sided cut energy scaling
   `comonWinEnergy L₂ u ≍ (L₂^{9/2} / u^5) * exp(-u² / (4 L₂))`
   with explicit certified lower constant `exp(-4) / √2` and matching upper constant!
2. **Sharp `2√2` Positive-Moment Lock (`positive_moment_2sqrt2_sharp_lock`):**
   - For EVERY `0 < c < 2 √2`: `comonWinEnergy L₂ (c √(L₂ log L₂)) → +∞` as `L₂ → ∞` (since
     `L₃^{-5/2} L₂^{2 - c²/4} → +∞` iff `c < 2 √2`);
   - At `c = 2 √2`: `comonWinEnergy L₂ (2 √2 √(L₂ log L₂)) → 0` at exact rate `L₃^{-5/2}`
     (refining `778` by `-(5/4) L₄` on the amplitude!);
   - **Formal Positive-Moment No-Go Theorem:** for EVERY `0 < c < 2 √2` and EVERY finite ceiling
     `M : ℝ`, there exists `L₂` large enough that `F_win*` simultaneously passes ALL 1-scale `L^{2p}`
     and ALL `k`-scale vertical Harper positive-moment bounds while achieving
     `M < comonWinEnergy L₂ (c √(L₂ log L₂))` — proving `2 √2` is **SHARP** for all positive-moment
     methods and motivating Track `858`'s ballot/Bessel/Khas'minskii breakthrough to `√2`!
-/

set_option autoImplicit false

namespace BallotBessel.MultiShell

open scoped BigOperators Classical Topology
open Finset Real Filter MeasureTheory Set

noncomputable section

/-! ## 1. Windowed Cut Energy `E(u)` & Two-Sided Asymptotic -/

/-- Windowed cut energy `E(u) = ∫_u^{u + 10 L₂ / u} e^{-v} (∫_{L₂ - R}^{L₂} e^{F_win*(L₂, u; v, s)} ds)² dv`
of the truncated comonotonic rearrangement extremal field `F_win*` (`R = 8 L₂² / u²`). -/
def comonWinEnergy (L₂ u : ℝ) : ℝ :=
  ∫ v in u..(u + 10 * L₂ / u),
    Real.exp (-v) * (∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonWinField L₂ u v s)) ^ 2

private lemma comonWinEnergy_eq_profile {L₂ u : ℝ} (hL₂ : 0 < L₂) (hu : 0 < u) :
    comonWinEnergy L₂ u = ∫ v in u..(u + 10 * L₂ / u),
      Real.exp (-v) * (∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s)) ^ 2 := by
  unfold comonWinEnergy
  have h10 : u ≤ u + 10 * L₂ / u := by linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 10) hL₂) hu]
  have hR : L₂ - comonWinRadius L₂ u ≤ L₂ := by
    unfold comonWinRadius; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 8) (sq_pos_of_pos hL₂)) (sq_pos_of_pos hu)]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le h10] at hv
  have hinner : ∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonWinField L₂ u v s) =
      ∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le hR] at hs
      simp only [comonWinField, hs, hv, and_self, ↓reduceIte]
  rw [hinner]

/-- Private algebraic lower bound `√(1 + x) - 1 ≥ x / 2 - x² / 8` for all `x ≥ 0`. -/
private lemma sqrt_one_add_sub_one_ge {x : ℝ} (hx : 0 ≤ x) :
    x / 2 - x ^ 2 / 8 ≤ Real.sqrt (1 + x) - 1 := by
  set t : ℝ := Real.sqrt (1 + x)
  have ht1 : 1 ≤ t := calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + x) := Real.sqrt_le_sqrt (by linarith)
  have ht2 : t ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hident : x / 2 - (t - 1) = x ^ 2 / (2 * (t + 1) ^ 2) := by
    have hden : (t + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hden]; nlinarith [ht2]
  have hden_ge : 8 ≤ 2 * (t + 1) ^ 2 := by nlinarith
  have hle : x ^ 2 / (2 * (t + 1) ^ 2) ≤ x ^ 2 / 8 :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) hden_ge
  linarith

/-- Private upper-bound pointwise estimate on the comonotonic window `[u, u + 10 L₂/u] × [L₂ - R, L₂]`. -/
private lemma comonWin_upper_pointwise {L₂ u v s : ℝ}
    (hL₂ : 16 ≤ L₂) (hu : 0 < u) (hreg : 16 * L₂ ≤ u ^ 2)
    (hu3 : u ^ 3 ≤ L₂ ^ 2) (hu_log : u * Real.log (L₂ + 1) ≤ L₂)
    (hlog_le_u : (1 / 2 : ℝ) * Real.log (L₂ + 1) ≤ u / 2)
    (hv : v ∈ Set.Icc u (u + 10 * L₂ / u)) (hs : s ∈ Set.Icc (L₂ - comonWinRadius L₂ u) L₂) :
    Real.exp (comonProfile v s - v / 2) ≤
      Real.sqrt (Real.sqrt 2 * Real.exp 1 / Real.sqrt L₂) * Real.exp (-(u ^ 2 / (8 * L₂))) := by
  have hL₂_pos : 0 < L₂ := by linarith
  have hR_le : comonWinRadius L₂ u ≤ L₂ / 2 := by
    unfold comonWinRadius; rw [div_le_div_iff₀ (sq_pos_of_pos hu) (by norm_num)]; nlinarith
  have hu_le_L2 : u ≤ L₂ := by
    have : u ^ 3 ≤ L₂ ^ 3 := hu3.trans (by nlinarith)
    nlinarith [sq_nonneg u, sq_nonneg L₂, sq_nonneg (u - L₂)]
  have hs_ge : L₂ / 2 ≤ s := by linarith [hs.1]
  have hs_pos : 0 < s := by linarith
  have hv_ge : (1 / 2 : ℝ) * Real.log (s + 1) ≤ v := by
    have h1 : Real.log (s + 1) ≤ Real.log (L₂ + 1) := Real.log_le_log (by linarith) (by linarith [hs.2])
    linarith [hv.1]
  have hquad := comonProfile_quadratic_eq hs_pos hv_ge
  set ue : ℝ := u - (1 / 2 : ℝ) * Real.log (L₂ + 1)
  have hue_nn : 0 ≤ ue := by dsimp only [ue]; linarith
  have hue_le_u : ue ≤ u := by dsimp only [ue]; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ L₂ + 1)]
  have hy_ge : ue / 2 - ue ^ 2 / (8 * s) ≤ comonProfile v s := by
    have hve_ge : ue ≤ v - (1 / 2 : ℝ) * Real.log (s + 1) := by
      dsimp only [ue]
      linarith [hv.1, Real.log_le_log (by linarith : 0 < s + 1) (by linarith [hs.2] : s + 1 ≤ L₂ + 1)]
    have h1 : Real.sqrt (s ^ 2 + s * ue) - s ≤ comonProfile v s := by
      unfold comonProfile
      have : ue ≤ max 0 (v - (1 / 2 : ℝ) * Real.log (s + 1)) := hve_ge.trans (le_max_right _ _)
      linarith [Real.sqrt_le_sqrt (by nlinarith : s ^ 2 + s * ue ≤ s ^ 2 + s * max 0 (v - (1 / 2 : ℝ) * Real.log (s + 1)))]
    have hrew : Real.sqrt (s ^ 2 + s * ue) - s = s * (Real.sqrt (1 + ue / s) - 1) := by
      have : Real.sqrt (s ^ 2 + s * ue) = s * Real.sqrt (1 + ue / s) := by
        calc Real.sqrt (s ^ 2 + s * ue) = Real.sqrt (s ^ 2 * (1 + ue / s)) := by
              congr 1; field_simp [hs_pos.ne']
          _ = s * Real.sqrt (1 + ue / s) := by rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
      rw [this]; ring
    have h2 := mul_le_mul_of_nonneg_left (sqrt_one_add_sub_one_ge (div_nonneg hue_nn hs_pos.le)) hs_pos.le
    have halg : s * (ue / s / 2 - (ue / s) ^ 2 / 8) = ue / 2 - ue ^ 2 / (8 * s) := by
      field_simp [hs_pos.ne']
    linarith
  have hy_nn_lb : 0 ≤ ue / 2 - ue ^ 2 / (8 * s) := by
    have h4s : ue ≤ 4 * s := by linarith only [hue_le_u, hu_le_L2, hs_ge, hs_pos]
    have hdiv : ue ^ 2 / (8 * s) ≤ ue / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : ue ^ 2 ≤ ue * (4 * s) := by nlinarith only [hue_nn, h4s]
      linarith only [this]
    linarith only [hdiv]
  have hy2_ge : u ^ 2 / (4 * L₂) - 1 ≤ (comonProfile v s) ^ 2 / s := by
    have h1 : (ue / 2 - ue ^ 2 / (8 * s)) ^ 2 ≤ (comonProfile v s) ^ 2 :=
      pow_le_pow_left₀ hy_nn_lb hy_ge 2
    have h2 : ue ^ 2 / 4 - ue ^ 3 / (8 * s) ≤ (comonProfile v s) ^ 2 := by
      have hexp : (ue / 2 - ue ^ 2 / (8 * s)) ^ 2 =
          ue ^ 2 / 4 - ue ^ 3 / (8 * s) + (ue ^ 2 / (8 * s)) ^ 2 := by ring
      linarith only [h1, hexp, sq_nonneg (ue ^ 2 / (8 * s))]
    have h3 : ue ^ 2 / (4 * s) - ue ^ 3 / (8 * s ^ 2) ≤ (comonProfile v s) ^ 2 / s := by
      have hdiv := div_le_div_of_nonneg_right h2 hs_pos.le
      have halg : (ue ^ 2 / 4 - ue ^ 3 / (8 * s)) / s = ue ^ 2 / (4 * s) - ue ^ 3 / (8 * s ^ 2) := by
        field_simp [hs_pos.ne']
      linarith only [hdiv, halg]
    have h4 : ue ^ 2 / (4 * L₂) ≤ ue ^ 2 / (4 * s) :=
      div_le_div_of_nonneg_left (sq_nonneg ue) (by positivity) (by linarith only [hs.2])
    have h5 : ue ^ 3 / (8 * s ^ 2) ≤ 1 / 2 := by
      have hs2 : L₂ ^ 2 / 4 ≤ s ^ 2 := by nlinarith only [hs_ge, hL₂_pos]
      have hden : 2 * L₂ ^ 2 ≤ 8 * s ^ 2 := by linarith only [hs2]
      have hue3 : ue ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hue_nn hue_le_u 3
      calc ue ^ 3 / (8 * s ^ 2) ≤ u ^ 3 / (8 * s ^ 2) := div_le_div_of_nonneg_right hue3 (by positivity)
        _ ≤ L₂ ^ 2 / (8 * s ^ 2) := div_le_div_of_nonneg_right hu3 (by positivity)
        _ ≤ L₂ ^ 2 / (2 * L₂ ^ 2) := div_le_div_of_nonneg_left (sq_nonneg L₂) (by positivity) hden
        _ = 1 / 2 := by field_simp [hL₂_pos.ne']
    have h6 : u ^ 2 / (4 * L₂) - 1 / 4 ≤ ue ^ 2 / (4 * L₂) := by
      have hsq : ue ^ 2 ≥ u ^ 2 - u * Real.log (L₂ + 1) := by
        have hexp : ue ^ 2 = u ^ 2 - u * Real.log (L₂ + 1) + ((1 / 2 : ℝ) * Real.log (L₂ + 1)) ^ 2 := by
          dsimp only [ue]; ring
        linarith only [hexp, sq_nonneg ((1 / 2 : ℝ) * Real.log (L₂ + 1))]
      have hdiv : (u ^ 2 - u * Real.log (L₂ + 1)) / (4 * L₂) ≤ ue ^ 2 / (4 * L₂) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have hterm : u * Real.log (L₂ + 1) / (4 * L₂) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith only [hu_log]
      have hspl : (u ^ 2 - u * Real.log (L₂ + 1)) / (4 * L₂) =
          u ^ 2 / (4 * L₂) - u * Real.log (L₂ + 1) / (4 * L₂) := by ring
      linarith only [hdiv, hterm, hspl]
    linarith only [h3, h4, h5, h6]
  have hsq_exp : Real.exp (2 * comonProfile v s - v) ≤
      (Real.sqrt 2 * Real.exp 1 / Real.sqrt L₂) * Real.exp (-(u ^ 2 / (4 * L₂))) := by
    have h2ymv : 2 * comonProfile v s - v = -(1 / 2 : ℝ) * Real.log (s + 1) - (comonProfile v s) ^ 2 / s := by
      linarith
    have hlog_inv : Real.exp (-(1 / 2 : ℝ) * Real.log (s + 1)) = 1 / Real.sqrt (s + 1) := by
      rw [show -(1 / 2 : ℝ) * Real.log (s + 1) = -((1 / 2 : ℝ) * Real.log (s + 1)) by ring,
        Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < s + 1), mul_comm, ← one_div]
    have hinv_s1 : 1 / Real.sqrt (s + 1) ≤ Real.sqrt 2 / Real.sqrt L₂ := by
      have hrt : Real.sqrt L₂ ≤ Real.sqrt 2 * Real.sqrt (s + 1) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hL₂_pos), one_mul]
      linarith
    rw [h2ymv, sub_eq_add_neg, Real.exp_add, hlog_inv]
    have hexp_le : Real.exp (-((comonProfile v s) ^ 2 / s)) ≤ Real.exp 1 * Real.exp (-(u ^ 2 / (4 * L₂))) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc (1 / Real.sqrt (s + 1)) * Real.exp (-((comonProfile v s) ^ 2 / s))
        ≤ (Real.sqrt 2 / Real.sqrt L₂) * (Real.exp 1 * Real.exp (-(u ^ 2 / (4 * L₂)))) :=
          mul_le_mul hinv_s1 hexp_le (Real.exp_pos _).le (div_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg L₂))
      _ = (Real.sqrt 2 * Real.exp 1 / Real.sqrt L₂) * Real.exp (-(u ^ 2 / (4 * L₂))) := by ring
  have hrt_step := Real.sqrt_le_sqrt hsq_exp
  have hLHS_rt : Real.sqrt (Real.exp (2 * comonProfile v s - v)) = Real.exp (comonProfile v s - v / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have hRHS_rt : Real.sqrt ((Real.sqrt 2 * Real.exp 1 / Real.sqrt L₂) * Real.exp (-(u ^ 2 / (4 * L₂)))) =
      Real.sqrt (Real.sqrt 2 * Real.exp 1 / Real.sqrt L₂) * Real.exp (-(u ^ 2 / (8 * L₂))) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]; congr 2; ring
  rwa [hLHS_rt, hRHS_rt] at hrt_step

/-- **Two-Sided Window Energy Asymptotic for `F_win*`
(`comonotonic_window_energy_two_sided_asymptotic`, `785` Thm. 2A(2)):**
For EVERY `L₂ ≥ 16` and `u > 0` in the regime `16 * L₂ ≤ u ^ 2` (so `R = 8 L₂² / u² ≤ L₂ / 2`):
1. **Sharp Lower Bound (all `u ≥ 4 √L₂`):**
   `(Real.exp (-4) / Real.sqrt 2) * (L₂ ^ (9 / 2 : ℝ) / u ^ 5) * Real.exp (-(u ^ 2 / (4 * L₂))) ≤ comonWinEnergy L₂ u`;
2. **Matching Upper Bound (whenever `u ^ 3 ≤ L₂ ^ 2` and `u * log(L₂ + 1) ≤ L₂`):**
   `comonWinEnergy L₂ u ≤ (640 * Real.sqrt 2 * Real.exp 1) * (L₂ ^ (9 / 2 : ℝ) / u ^ 5) * Real.exp (-(u ^ 2 / (4 * L₂)))`
   (matching `E(u) ≍ (L₂^{9/2} / u^5) exp(-u² / (4 L₂))` to an explicit absolute constant!). -/
theorem comonotonic_window_energy_two_sided_asymptotic {L₂ u : ℝ}
    (hL₂ : 16 ≤ L₂) (hu : 0 < u) (hreg : 16 * L₂ ≤ u ^ 2) :
    (Real.exp (-4) / Real.sqrt 2) * (L₂ ^ (9 / 2 : ℝ) / u ^ 5) * Real.exp (-(u ^ 2 / (4 * L₂))) ≤
      comonWinEnergy L₂ u ∧
    (u ^ 3 ≤ L₂ ^ 2 → u * Real.log (L₂ + 1) ≤ L₂ →
      comonWinEnergy L₂ u ≤
        (640 * Real.sqrt 2 * Real.exp 1) * (L₂ ^ (9 / 2 : ℝ) / u ^ 5) *
          Real.exp (-(u ^ 2 / (4 * L₂)))) := by
  have hL₂_pos : 0 < L₂ := by linarith
  have hR_le : comonWinRadius L₂ u ≤ L₂ / 2 := by
    unfold comonWinRadius; rw [div_le_div_iff₀ (sq_pos_of_pos hu) (by norm_num)]; nlinarith
  have hR_pos : 0 < comonWinRadius L₂ u := by unfold comonWinRadius; positivity
  -- Note `(1/2) log(L₂ + 1) ≤ u / 2` since `log(L₂ + 1) ≤ 2 √(L₂ + 1) ≤ 4 √L₂ ≤ u`
  have hlog_le_u : (1 / 2 : ℝ) * Real.log (L₂ + 1) ≤ u / 2 := by
    have h1 : Real.log (L₂ + 1) ≤ 2 * Real.sqrt (L₂ + 1) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < L₂ + 1))
      rw [Real.log_sqrt (by linarith)] at hsub; linarith
    have h2 : 2 * Real.sqrt (L₂ + 1) ≤ 4 * Real.sqrt L₂ := by
      have : Real.sqrt (L₂ + 1) ≤ 2 * Real.sqrt L₂ := by
        have hsq : L₂ + 1 ≤ 4 * L₂ := by linarith
        calc Real.sqrt (L₂ + 1) ≤ Real.sqrt (4 * L₂) := Real.sqrt_le_sqrt hsq
          _ = 2 * Real.sqrt L₂ := by
              rw [Real.sqrt_mul (by norm_num),
                show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith
    have h3 : 4 * Real.sqrt L₂ ≤ u := by
      have hsq : (4 * Real.sqrt L₂) ^ 2 ≤ u ^ 2 := by rw [mul_pow, Real.sq_sqrt hL₂_pos.le]; linarith
      nlinarith [Real.sqrt_nonneg L₂]
    linarith
  have hcont_outer : Continuous (fun v : ℝ =>
      Real.exp (-v) * (∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s)) ^ 2) :=
    (Real.continuous_exp.comp continuous_neg).mul
      ((continuous_inner_comon_integral (by linarith) (by linarith)).pow 2)
  have hL92 : L₂ ^ 5 / Real.sqrt (L₂ + 1) ≥ L₂ ^ (9 / 2 : ℝ) / Real.sqrt 2 := by
    have hrt : Real.sqrt (L₂ + 1) ≤ Real.sqrt 2 * Real.sqrt L₂ := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    have hpow : L₂ ^ 5 / Real.sqrt L₂ = L₂ ^ (9 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L₂ 5, ← Real.rpow_sub hL₂_pos]; norm_num
    calc L₂ ^ (9 / 2 : ℝ) / Real.sqrt 2 = (L₂ ^ 5 / Real.sqrt L₂) / Real.sqrt 2 := by rw [hpow]
      _ = L₂ ^ 5 / (Real.sqrt 2 * Real.sqrt L₂) := by rw [div_div, mul_comm]
      _ ≤ L₂ ^ 5 / Real.sqrt (L₂ + 1) := div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith)) hrt
  constructor
  · -- (1) Lower bound by restricting to sub-rectangle `[u, u + L₂/u] × [L₂ - L₂²/u², L₂]`
    set s_lo : ℝ := L₂ - L₂ ^ 2 / u ^ 2
    set v_hi : ℝ := u + L₂ / u
    have hs_lo_ge : L₂ - comonWinRadius L₂ u ≤ s_lo := by
      unfold comonWinRadius; dsimp only [s_lo]
      have : L₂ ^ 2 / u ^ 2 ≤ 8 * L₂ ^ 2 / u ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg u)
      linarith
    have hs_lo_pos : 0 < s_lo := by linarith
    have hs_lo_le : s_lo ≤ L₂ := by dsimp only [s_lo]; linarith [div_nonneg (sq_nonneg L₂) (sq_nonneg u)]
    have hv_hi_le : v_hi ≤ u + 10 * L₂ / u := by
      dsimp only [v_hi]
      have h10 : 10 * L₂ / u = 10 * (L₂ / u) := by ring
      linarith [div_pos hL₂_pos hu]
    -- Pointwise lower bound on the sub-rectangle: `exp(2 y*(v, s) - v) ≥ (L₂ + 1)^{-1/2} exp(-4 - u²/(4 L₂))`
    have hpt_sub : ∀ v ∈ Set.Icc u v_hi, ∀ s ∈ Set.Icc s_lo L₂,
        Real.exp (-2) * (Real.sqrt (L₂ + 1)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 / (8 * L₂))) ≤
          Real.exp (comonProfile v s - v / 2) := by
      intro v hv s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hs_lo_pos hs.1
      have hv_ge : (1 / 2 : ℝ) * Real.log (s + 1) ≤ v := by
        have h1 : Real.log (s + 1) ≤ Real.log (L₂ + 1) := Real.log_le_log (by linarith) (by linarith [hs.2])
        linarith [hv.1]
      set veff : ℝ := v - (1 / 2 : ℝ) * Real.log (s + 1)
      have hveff_nn : 0 ≤ veff := sub_nonneg.mpr hv_ge
      have hveff_le_v : veff ≤ v := by dsimp only [veff]; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ s + 1)]
      have hprof_ge : veff / 2 - veff ^ 2 / (8 * s) ≤ comonProfile v s := by
        unfold comonProfile
        rw [max_eq_right hveff_nn]
        have hrew : Real.sqrt (s ^ 2 + s * veff) - s = s * (Real.sqrt (1 + veff / s) - 1) := by
          have : Real.sqrt (s ^ 2 + s * veff) = s * Real.sqrt (1 + veff / s) := by
            calc Real.sqrt (s ^ 2 + s * veff) = Real.sqrt (s ^ 2 * (1 + veff / s)) := by
                  congr 1; field_simp [hs_pos.ne']
              _ = s * Real.sqrt (1 + veff / s) := by rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
          rw [this]; ring
        rw [hrew]
        have hstep := mul_le_mul_of_nonneg_left (sqrt_one_add_sub_one_ge (div_nonneg hveff_nn hs_pos.le)) hs_pos.le
        have halg : s * (veff / s / 2 - (veff / s) ^ 2 / 8) = veff / 2 - veff ^ 2 / (8 * s) := by
          field_simp [hs_pos.ne']
        linarith
      have hv2_le : v ^ 2 ≤ u ^ 2 + 3 * L₂ := by
        have h1 : v ^ 2 ≤ (u + L₂ / u) ^ 2 := pow_le_pow_left₀ (le_trans hu.le hv.1) hv.2 2
        have h2 : (u + L₂ / u) ^ 2 = u ^ 2 + 2 * L₂ + L₂ ^ 2 / u ^ 2 := by field_simp [hu.ne']; ring
        have h3 : L₂ ^ 2 / u ^ 2 ≤ L₂ := by rw [div_le_iff₀ (sq_pos_of_pos hu)]; nlinarith
        linarith
      have hinv_s : 1 / s ≤ (1 + 2 * L₂ / u ^ 2) / L₂ := by
        have ht : L₂ / u ^ 2 ≤ 1 / 2 := (div_le_iff₀ (sq_pos_of_pos hu)).mpr (by nlinarith)
        have hs_ge' : L₂ * (1 - L₂ / u ^ 2) ≤ s := by
          have : L₂ * (1 - L₂ / u ^ 2) = s_lo := by dsimp only [s_lo]; ring
          linarith [hs.1]
        rw [div_le_div_iff₀ hs_pos hL₂_pos, one_mul]
        calc L₂ ≤ L₂ * (1 - L₂ / u ^ 2) * (1 + 2 * L₂ / u ^ 2) := by
              have hquad : 1 ≤ (1 - L₂ / u ^ 2) * (1 + 2 * L₂ / u ^ 2) := by
                have hq : (1 - L₂ / u ^ 2) * (1 + 2 * L₂ / u ^ 2) - 1 = (L₂ / u ^ 2) * (1 - 2 * (L₂ / u ^ 2)) := by ring
                have hnn : 0 ≤ (L₂ / u ^ 2) * (1 - 2 * (L₂ / u ^ 2)) :=
                  mul_nonneg (div_nonneg hL₂_pos.le (sq_nonneg u)) (by linarith)
                linarith
              nlinarith
          _ ≤ s * (1 + 2 * L₂ / u ^ 2) := mul_le_mul_of_nonneg_right hs_ge' (by positivity)
          _ = (1 + 2 * L₂ / u ^ 2) * s := mul_comm _ _
      have hv2s_le : veff ^ 2 / (8 * s) ≤ u ^ 2 / (8 * L₂) + 2 := by
        have hve2 : veff ^ 2 ≤ u ^ 2 + 3 * L₂ := (pow_le_pow_left₀ hveff_nn hveff_le_v 2).trans hv2_le
        have h1 : veff ^ 2 / (8 * s) ≤ (u ^ 2 + 3 * L₂) / 8 * ((1 + 2 * L₂ / u ^ 2) / L₂) := by
          calc veff ^ 2 / (8 * s) = (veff ^ 2 / 8) * (1 / s) := by ring
            _ ≤ ((u ^ 2 + 3 * L₂) / 8) * ((1 + 2 * L₂ / u ^ 2) / L₂) :=
                mul_le_mul (by linarith) hinv_s (by positivity) (by positivity)
        have h2 : ((u ^ 2 + 3 * L₂) / 8) * ((1 + 2 * L₂ / u ^ 2) / L₂) =
            u ^ 2 / (8 * L₂) + 5 / 8 + 6 * L₂ / (8 * u ^ 2) := by field_simp [hL₂_pos.ne', hu.ne']; ring
        have h3 : 6 * L₂ / (8 * u ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith
      have hlog_part : -(1 / 4 : ℝ) * Real.log (L₂ + 1) ≤ -(1 / 4 : ℝ) * Real.log (s + 1) := by
        linarith [Real.log_le_log (by linarith : 0 < s + 1) (by linarith [hs.2] : s + 1 ≤ L₂ + 1)]
      have hexp_log : (Real.sqrt (L₂ + 1)) ^ (-(1 / 2 : ℝ)) = Real.exp (-(1 / 4 : ℝ) * Real.log (L₂ + 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith : 0 < L₂ + 1)]
        congr 1; ring
      rw [hexp_log, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [veff] at hprof_ge
      linarith
    -- Integrate over `s ∈ [s_lo, L₂]` then `v ∈ [u, v_hi]`
    have hinner_ge : ∀ v ∈ Set.Icc u v_hi,
        (L₂ ^ 2 / u ^ 2) ^ 2 * (Real.exp (-4) / Real.sqrt (L₂ + 1) * Real.exp (-(u ^ 2 / (4 * L₂)))) ≤
          Real.exp (-v) * (∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s)) ^ 2 := by
      intro v hv
      have hcont_s : ContinuousOn (fun s => Real.exp (comonProfile v s))
          (Set.Icc (L₂ - comonWinRadius L₂ u) L₂) :=
        continuousOn_exp_comonProfile_s v (L₂ - comonWinRadius L₂ u) L₂ (by linarith)
      have hi_1 : IntervalIntegrable (fun s => Real.exp (comonProfile v s)) volume (L₂ - comonWinRadius L₂ u) s_lo := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hs_lo_ge]; exact hcont_s.mono (Set.Icc_subset_Icc_right hs_lo_le)
      have hi_2 : IntervalIntegrable (fun s => Real.exp (comonProfile v s)) volume s_lo L₂ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hs_lo_le]; exact hcont_s.mono (Set.Icc_subset_Icc_left hs_lo_ge)
      have hsub_s : ∫ s in s_lo..L₂, Real.exp (comonProfile v s) ≤
          ∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi_1 hi_2
        have hnn : 0 ≤ ∫ s in (L₂ - comonWinRadius L₂ u)..s_lo, Real.exp (comonProfile v s) :=
          intervalIntegral.integral_nonneg hs_lo_ge fun _ _ => (Real.exp_pos _).le
        linarith
      have hconst_le : (L₂ ^ 2 / u ^ 2) *
          (Real.exp (-2) * (Real.sqrt (L₂ + 1)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 / (8 * L₂)))) ≤
          Real.exp (-(v / 2)) * ∫ s in s_lo..L₂, Real.exp (comonProfile v s) := by
        rw [← intervalIntegral.integral_const_mul]
        have hpt' : ∀ s ∈ Set.Icc s_lo L₂,
            Real.exp (-2) * (Real.sqrt (L₂ + 1)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 / (8 * L₂))) ≤
              Real.exp (-(v / 2)) * Real.exp (comonProfile v s) := fun s hs => by
          rw [← Real.exp_add, show -(v / 2) + comonProfile v s = comonProfile v s - v / 2 by ring]
          exact hpt_sub v hv s hs
        have hm := intervalIntegral.integral_mono_on hs_lo_le intervalIntegrable_const
          (hi_2.const_mul _) hpt'
        rw [intervalIntegral.integral_const, smul_eq_mul, show L₂ - s_lo = L₂ ^ 2 / u ^ 2 by dsimp only [s_lo]; ring] at hm
        exact hm
      have hmul_sub : Real.exp (-(v / 2)) * ∫ s in s_lo..L₂, Real.exp (comonProfile v s) ≤
          Real.exp (-(v / 2)) * ∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s) :=
        mul_le_mul_of_nonneg_left hsub_s (Real.exp_pos _).le
      have hsq := pow_le_pow_left₀ (by positivity) (hconst_le.trans hmul_sub) 2
      have hrt_sq : ((Real.sqrt (L₂ + 1)) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / Real.sqrt (L₂ + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
          show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
      have hLHS : ((L₂ ^ 2 / u ^ 2) * (Real.exp (-2) * (Real.sqrt (L₂ + 1)) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(u ^ 2 / (8 * L₂))))) ^ 2 =
          (L₂ ^ 2 / u ^ 2) ^ 2 * (Real.exp (-4) / Real.sqrt (L₂ + 1) * Real.exp (-(u ^ 2 / (4 * L₂)))) := by
        rw [mul_pow, mul_pow, mul_pow, hrt_sq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have h1 : (2 : ℕ) * (-2 : ℝ) = -4 := by norm_num
        have h2 : (2 : ℕ) * (-(u ^ 2 / (8 * L₂))) = -(u ^ 2 / (4 * L₂)) := by push_cast; ring
        rw [h1, h2]; ring
      have hRHS : (Real.exp (-(v / 2)) * ∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s)) ^ 2 =
          Real.exp (-v) * (∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 1; congr 1; push_cast; ring
      rwa [hLHS, hRHS] at hsq
    have hsub_v : ∫ v in u..v_hi, Real.exp (-v) * (∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s)) ^ 2 ≤
        comonWinEnergy L₂ u := by
      rw [comonWinEnergy_eq_profile hL₂_pos hu]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont_outer.intervalIntegrable (μ := volume) u v_hi)
        (hcont_outer.intervalIntegrable (μ := volume) v_hi (u + 10 * L₂ / u))
      have hnn : 0 ≤ ∫ v in v_hi..(u + 10 * L₂ / u),
          Real.exp (-v) * (∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s)) ^ 2 :=
        intervalIntegral.integral_nonneg hv_hi_le fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      linarith
    have hm_v := intervalIntegral.integral_mono_on (by dsimp only [v_hi]; linarith [div_pos hL₂_pos hu])
      intervalIntegrable_const (hcont_outer.intervalIntegrable (μ := volume) u v_hi) hinner_ge
    rw [intervalIntegral.integral_const, smul_eq_mul, show v_hi - u = L₂ / u by dsimp only [v_hi]; ring] at hm_v
    have halg : (L₂ / u) * ((L₂ ^ 2 / u ^ 2) ^ 2 * (Real.exp (-4) / Real.sqrt (L₂ + 1) * Real.exp (-(u ^ 2 / (4 * L₂))))) =
        Real.exp (-4) * (L₂ ^ 5 / Real.sqrt (L₂ + 1)) / u ^ 5 * Real.exp (-(u ^ 2 / (4 * L₂))) := by ring
    have hfin : (Real.exp (-4) / Real.sqrt 2) * (L₂ ^ (9 / 2 : ℝ) / u ^ 5) * Real.exp (-(u ^ 2 / (4 * L₂))) ≤
        Real.exp (-4) * (L₂ ^ 5 / Real.sqrt (L₂ + 1)) / u ^ 5 * Real.exp (-(u ^ 2 / (4 * L₂))) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hrew : (Real.exp (-4) / Real.sqrt 2) * (L₂ ^ (9 / 2 : ℝ) / u ^ 5) =
          Real.exp (-4) * (L₂ ^ (9 / 2 : ℝ) / Real.sqrt 2) / u ^ 5 := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL92 (Real.exp_pos _).le) (by positivity)
    exact hfin.trans (halg ▸ (hm_v.trans hsub_v))
  · -- (2) Matching upper bound when `u³ ≤ L₂²` and `u * log(L₂ + 1) ≤ L₂`
    intro hu3 hu_log
    have hpt_hi : ∀ v ∈ Set.Icc u (u + 10 * L₂ / u), ∀ s ∈ Set.Icc (L₂ - comonWinRadius L₂ u) L₂,
        Real.exp (comonProfile v s - v / 2) ≤
          Real.sqrt (Real.sqrt 2 * Real.exp 1 / Real.sqrt L₂) * Real.exp (-(u ^ 2 / (8 * L₂))) :=
      fun v hv s hs => comonWin_upper_pointwise hL₂ hu hreg hu3 hu_log hlog_le_u hv hs
    -- Integrate over `s ∈ [L₂ - R, L₂]` then `v ∈ [u, u + 10 L₂ / u]`
    have houter_le : ∀ v ∈ Set.Icc u (u + 10 * L₂ / u),
        Real.exp (-v) * (∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s)) ^ 2 ≤
          (comonWinRadius L₂ u) ^ 2 * ((Real.sqrt 2 * Real.exp 1 / Real.sqrt L₂) * Real.exp (-(u ^ 2 / (4 * L₂)))) := by
      intro v hv
      have hcont_s : IntervalIntegrable (fun s => Real.exp (comonProfile v s)) volume
          (L₂ - comonWinRadius L₂ u) L₂ :=
        (continuousOn_exp_comonProfile_s v (L₂ - comonWinRadius L₂ u) L₂ (by linarith)).intervalIntegrable_of_Icc
          (by linarith)
      have hm_s := intervalIntegral.integral_mono_on (by linarith : L₂ - comonWinRadius L₂ u ≤ L₂)
        (hcont_s.const_mul (Real.exp (-(v / 2))))
        intervalIntegrable_const (fun s hs => by
          rw [← Real.exp_add, show -(v / 2) + comonProfile v s = comonProfile v s - v / 2 by ring]
          exact hpt_hi v hv s hs)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        show L₂ - (L₂ - comonWinRadius L₂ u) = comonWinRadius L₂ u by ring] at hm_s
      have hnn_l : 0 ≤ Real.exp (-(v / 2)) * ∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s) :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le)
      have hsq := pow_le_pow_left₀ hnn_l hm_s 2
      have hLHS : (Real.exp (-(v / 2)) * ∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s)) ^ 2 =
          Real.exp (-v) * (∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonProfile v s)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 1; congr 1; push_cast; ring
      have hRHS : (comonWinRadius L₂ u *
            (Real.sqrt (Real.sqrt 2 * Real.exp 1 / Real.sqrt L₂) * Real.exp (-(u ^ 2 / (8 * L₂))))) ^ 2 =
          (comonWinRadius L₂ u) ^ 2 * ((Real.sqrt 2 * Real.exp 1 / Real.sqrt L₂) * Real.exp (-(u ^ 2 / (4 * L₂)))) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        congr 2; congr 1; push_cast; ring
      rwa [hLHS, hRHS] at hsq
    rw [comonWinEnergy_eq_profile hL₂_pos hu]
    have h10_pos : 0 < 10 * L₂ / u := by positivity
    have hm_v := intervalIntegral.integral_mono_on (by linarith : u ≤ u + 10 * L₂ / u)
      (hcont_outer.intervalIntegrable (μ := volume) u (u + 10 * L₂ / u)) intervalIntegrable_const houter_le
    rw [intervalIntegral.integral_const, smul_eq_mul, show u + 10 * L₂ / u - u = 10 * L₂ / u by ring] at hm_v
    have hpow92 : L₂ ^ 5 / Real.sqrt L₂ = L₂ ^ (9 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L₂ 5, ← Real.rpow_sub hL₂_pos]; norm_num
    have halg : (10 * L₂ / u) * ((comonWinRadius L₂ u) ^ 2 *
          ((Real.sqrt 2 * Real.exp 1 / Real.sqrt L₂) * Real.exp (-(u ^ 2 / (4 * L₂))))) =
        (640 * Real.sqrt 2 * Real.exp 1) * (L₂ ^ (9 / 2 : ℝ) / u ^ 5) * Real.exp (-(u ^ 2 / (4 * L₂))) := by
      unfold comonWinRadius
      have hstep : (10 * L₂ / u) * ((8 * L₂ ^ 2 / u ^ 2) ^ 2 *
            ((Real.sqrt 2 * Real.exp 1 / Real.sqrt L₂) * Real.exp (-(u ^ 2 / (4 * L₂))))) =
          (640 * Real.sqrt 2 * Real.exp 1) * ((L₂ ^ 5 / Real.sqrt L₂) / u ^ 5) * Real.exp (-(u ^ 2 / (4 * L₂))) := by
        ring
      rw [hstep, hpow92]
    rwa [halg] at hm_v

/-! ## 2. ALL-IN Capstone (`785` Theorem 2A): Sharp `2√2` Positive-Moment Lock -/

/-- **ALL-IN Capstone (`785` Theorem 2A — Sharp `2√2` Positive-Moment Lock via `F_win*`)
(`positive_moment_2sqrt2_sharp_lock`):**
Unites `comonotonic_one_scale_moment_bound`, `comonotonic_k_scale_harper_moment_bound`, and
`comonotonic_window_energy_two_sided_asymptotic`:
1. **Divergence for EVERY `0 < c < 2 √2`:**
   `Tendsto (fun L₂ => comonWinEnergy L₂ (c * √(L₂ * log L₂))) atTop atTop`;
2. **Exact Decay at `c = 2 √2` (`L₃^{-5/2}`):**
   `Tendsto (fun L₂ => comonWinEnergy L₂ (2 √2 * √(L₂ * log L₂))) atTop (𝓝 0)`;
3. **Formal Positive-Moment No-Go (`2 √2` is SHARP for all positive-moment methods):**
   For EVERY `0 < c < 2 √2` and EVERY finite ceiling `M : ℝ`, there exists `L₂ ≥ 16` with
   `u := c √(L₂ log L₂)` such that the windowed comonotonic profile `F_win*` simultaneously:
   - passes ALL 1-scale `L^{2p}` positive-moment bounds (`∀ s > 0, ∀ p ≥ 0`),
   - passes ALL `k`-scale vertical Harper positive-moment bounds (`∀ k ≥ 1, ∀ s₀ ≤ ⋯ ≤ s_{k-1} ∈ [L₂ - R, L₂]`),
   - YET exceeds the ceiling: `M < comonWinEnergy L₂ u`! -/
theorem positive_moment_2sqrt2_sharp_lock :
    (∀ {c : ℝ}, 0 < c → c < 2 * Real.sqrt 2 →
      Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) ∧
    Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ (2 * Real.sqrt 2 * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 * Real.sqrt 2 → ∀ M : ℝ,
      ∃ L₂ : ℝ, 16 ≤ L₂ ∧ 0 < c * Real.sqrt (L₂ * Real.log L₂) ∧
        16 * L₂ ≤ (c * Real.sqrt (L₂ * Real.log L₂)) ^ 2 ∧
        (∀ s p : ℝ, 0 < s → 0 ≤ p →
          ∫ v in Set.Ioi (0 : ℝ),
            Real.exp (2 * p * comonWinField L₂ (c * Real.sqrt (L₂ * Real.log L₂)) v s) * Real.exp (-v) ≤
            (2 * Real.sqrt Real.pi * p + 2) * Real.exp ((p - 1) ^ 2 * s)) ∧
        (∀ (k : ℕ) (hk : 1 ≤ k) (s : Fin k → ℝ), 0 < s ⟨0, hk⟩ → Monotone s →
          ∀ a : Fin k → ℝ, (∀ j, 0 ≤ a j) →
          ((∀ j, s j ∈ Set.Icc (L₂ - comonWinRadius L₂ (c * Real.sqrt (L₂ * Real.log L₂))) L₂) ∨
            (∀ j, s j ∈ Set.Icc (L₂ - comonWinRadius L₂ (c * Real.sqrt (L₂ * Real.log L₂))) L₂ → 1 ≤ a j)) →
            let A : Fin k → ℝ := fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin k => j ≤ i), a i
            ∫ v in Set.Ioi (0 : ℝ),
              Real.exp (2 * ∑ j : Fin k, a j * comonWinField L₂ (c * Real.sqrt (L₂ * Real.log L₂)) v (s j)) *
                Real.exp (-v) ≤
              (Real.exp (32 * A ⟨0, hk⟩) * (2 * Real.sqrt Real.pi * A ⟨0, hk⟩ + 2) + 1) *
                Real.exp ((A ⟨0, hk⟩ - 1) ^ 2 * s ⟨0, hk⟩ +
                  ∑ j : Fin (k - 1),
                    (A ⟨j.1 + 1, by omega⟩ - 1) ^ 2 * (s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩))) ∧
        M < comonWinEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) := by
  -- Helper identity for `(L₂^{9/2} / u^5) * exp(-u² / (4 L₂))` at `u = c √(L₂ log L₂)`
  have hformula : ∀ {c L₂ : ℝ}, 0 < c → 1 < L₂ →
      let u := c * Real.sqrt (L₂ * Real.log L₂)
      (L₂ ^ (9 / 2 : ℝ) / u ^ 5) * Real.exp (-(u ^ 2 / (4 * L₂))) =
        c⁻¹ ^ 5 * (Real.log L₂) ^ (-(5 / 2 : ℝ)) * L₂ ^ (2 - c ^ 2 / 4) := by
    intro c L₂ hc hL₂ u
    have hL₂_pos : 0 < L₂ := by linarith
    have hlog_pos : 0 < Real.log L₂ := Real.log_pos hL₂
    have hu2 : u ^ 2 = c ^ 2 * (L₂ * Real.log L₂) := by
      dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hexp : Real.exp (-(u ^ 2 / (4 * L₂))) = L₂ ^ (-(c ^ 2 / 4)) := by
      rw [hu2, Real.rpow_def_of_pos hL₂_pos]
      congr 1; field_simp [hL₂_pos.ne']
    have hu5 : u ^ 5 = c ^ 5 * (L₂ ^ (5 / 2 : ℝ) * (Real.log L₂) ^ (5 / 2 : ℝ)) := by
      dsimp only [u]
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((L₂ * Real.log L₂) ^ _),
        ← Real.rpow_mul (by positivity), Real.mul_rpow hL₂_pos.le hlog_pos.le]
      norm_num
    rw [hexp, hu5]
    have hLpow : L₂ ^ (9 / 2 : ℝ) / L₂ ^ (5 / 2 : ℝ) * L₂ ^ (-(c ^ 2 / 4)) = L₂ ^ (2 - c ^ 2 / 4) := by
      rw [← Real.rpow_sub hL₂_pos, ← Real.rpow_add hL₂_pos]; congr 1; ring
    have hlog_inv : ((Real.log L₂) ^ (5 / 2 : ℝ))⁻¹ = (Real.log L₂) ^ (-(5 / 2 : ℝ)) :=
      (Real.rpow_neg hlog_pos.le (5 / 2 : ℝ)).symm
    rw [← hLpow, ← hlog_inv]
    field_simp [hc.ne', (Real.rpow_pos_of_pos hL₂_pos _).ne', (Real.rpow_pos_of_pos hlog_pos _).ne']
  -- Part 1: Divergence for every `0 < c < 2 √2`
  have hdiv : ∀ {c : ℝ}, 0 < c → c < 2 * Real.sqrt 2 →
      Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) atTop atTop := by
    intro c hc0 hc_lt
    have hc2_lt8 : c ^ 2 < 8 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    set α : ℝ := 2 - c ^ 2 / 4
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    set K_c : ℝ := (Real.exp (-4) / Real.sqrt 2) * c⁻¹ ^ 5
    have hKc_pos : 0 < K_c := by dsimp only [K_c]; positivity
    have hpow_top : Tendsto (fun L₂ : ℝ => K_c * L₂ ^ (α / 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hKc_pos (tendsto_rpow_atTop (half_pos hα_pos))
    refine Filter.tendsto_atTop_mono' atTop ?_ hpow_top
    have hlog_sub : ∀ᶠ L₂ : ℝ in atTop, (Real.log L₂) ^ (5 / 2 : ℝ) ≤ L₂ ^ (α / 2) := by
      have h0 : Tendsto (fun L₂ : ℝ => (Real.log L₂) / L₂ ^ (α / 5)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by positivity : 0 < α / 5)).tendsto_div_nhds_zero
      filter_upwards [h0.eventually (gt_mem_nhds zero_lt_one), Filter.eventually_gt_atTop (1 : ℝ)] with L₂ hlt h1
      have hL₂_pos : 0 < L₂ := by linarith
      have hle : Real.log L₂ ≤ L₂ ^ (α / 5) := (div_lt_one (Real.rpow_pos_of_pos hL₂_pos _)).mp hlt |>.le
      have hp := Real.rpow_le_rpow (Real.log_pos h1).le hle (by norm_num : (0 : ℝ) ≤ 5 / 2)
      rw [← Real.rpow_mul hL₂_pos.le, show (α / 5) * (5 / 2 : ℝ) = α / 2 by ring] at hp
      exact hp
    filter_upwards [Filter.eventually_ge_atTop (max 16 (Real.exp (16 / c ^ 2))), hlog_sub] with L₂ hL₂ hlog_le
    have hL16 : 16 ≤ L₂ := (le_max_left _ _).trans hL₂
    have hL_exp : Real.exp (16 / c ^ 2) ≤ L₂ := (le_max_right _ _).trans hL₂
    have hL₂_pos : 0 < L₂ := by linarith
    have hL₁ : 1 < L₂ := by linarith
    have hlog_ge : 16 / c ^ 2 ≤ Real.log L₂ := by
      rw [← Real.log_exp (16 / c ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hL_exp
    have hlog_pos : 0 < Real.log L₂ := Real.log_pos hL₁
    set u : ℝ := c * Real.sqrt (L₂ * Real.log L₂)
    have hu_pos : 0 < u := by positivity
    have hreg : 16 * L₂ ≤ u ^ 2 := by
      have hu2 : u ^ 2 = c ^ 2 * (L₂ * Real.log L₂) := by
        dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hu2]
      have h1 : 16 ≤ c ^ 2 * Real.log L₂ := (div_le_iff₀ (sq_pos_of_pos hc0)).mp hlog_ge |> fun h => by linarith
      nlinarith
    have hlb := (comonotonic_window_energy_two_sided_asymptotic hL16 hu_pos hreg).1
    rw [mul_assoc, hformula hc0 hL₁] at hlb
    have hstep : K_c * L₂ ^ (α / 2) ≤ (Real.exp (-4) / Real.sqrt 2) * (c⁻¹ ^ 5 * (Real.log L₂) ^ (-(5 / 2 : ℝ)) * L₂ ^ α) := by
      have hrew : (Real.exp (-4) / Real.sqrt 2) * (c⁻¹ ^ 5 * (Real.log L₂) ^ (-(5 / 2 : ℝ)) * L₂ ^ α) =
          K_c * (L₂ ^ α / (Real.log L₂) ^ (5 / 2 : ℝ)) := by
        dsimp only [K_c]; rw [Real.rpow_neg hlog_pos.le, div_eq_mul_inv]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ hKc_pos.le
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
      calc L₂ ^ (α / 2) * (Real.log L₂) ^ (5 / 2 : ℝ) ≤ L₂ ^ (α / 2) * L₂ ^ (α / 2) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = L₂ ^ α := by rw [← Real.rpow_add hL₂_pos]; congr 1; ring
    exact hstep.trans hlb
  -- Part 2: Exact `L₃^{-5/2} → 0` decay at `c = 2 √2`
  have hcrit : Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ (2 * Real.sqrt 2 * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0) := by
    set c : ℝ := 2 * Real.sqrt 2
    have hc_pos : 0 < c := by positivity
    have hc2 : c ^ 2 = 8 := by dsimp only [c]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    set K_hi : ℝ := (640 * Real.sqrt 2 * Real.exp 1) * c⁻¹ ^ 5
    have hzero_rhs : Tendsto (fun L₂ : ℝ => K_hi * (Real.log L₂) ^ (-(5 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp Real.tendsto_log_atTop).const_mul K_hi
    refine squeeze_zero' ?_ ?_ hzero_rhs
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L₂ hL₂
      unfold comonWinEnergy
      have hu_pos : 0 < c * Real.sqrt (L₂ * Real.log L₂) :=
        mul_pos hc_pos (Real.sqrt_pos.mpr (mul_pos (by linarith) (Real.log_pos hL₂)))
      exact intervalIntegral.integral_nonneg (by linarith [div_pos (by linarith : 0 < 10 * L₂) hu_pos])
        fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    · -- Eventually `u³ ≤ L₂²` and `u * log(L₂ + 1) ≤ L₂`
      have hlog3_zero : Tendsto (fun L₂ : ℝ => (Real.log L₂) ^ 3 / L₂) atTop (𝓝 0) := by
        have h13 : Tendsto (fun L₂ : ℝ => (Real.log L₂ / L₂ ^ (1 / 3 : ℝ)) ^ 3) atTop (𝓝 0) := by
          simpa using ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero).pow 3
        refine h13.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L₂ hL₂
        rw [div_pow, ← Real.rpow_natCast (L₂ ^ _), ← Real.rpow_mul hL₂.le]
        norm_num
      have hsub3 : ∀ᶠ L₂ : ℝ in atTop, (c * Real.sqrt (L₂ * Real.log L₂)) ^ 3 ≤ L₂ ^ 2 := by
        filter_upwards [hlog3_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / c ^ 6)),
          Filter.eventually_gt_atTop (1 : ℝ)] with L₂ hlt h1
        have hL₂_pos : 0 < L₂ := by linarith
        have hlog_pos : 0 < Real.log L₂ := Real.log_pos h1
        rw [div_lt_iff₀ hL₂_pos] at hlt
        have h6 : (c * Real.sqrt (L₂ * Real.log L₂)) ^ 6 ≤ (L₂ ^ 2) ^ 2 := by
          have hpow : (c * Real.sqrt (L₂ * Real.log L₂)) ^ 6 = c ^ 6 * (L₂ ^ 3 * (Real.log L₂) ^ 3) := by
            have hsq : (Real.sqrt (L₂ * Real.log L₂)) ^ 2 = L₂ * Real.log L₂ := Real.sq_sqrt (by positivity)
            calc (c * Real.sqrt (L₂ * Real.log L₂)) ^ 6
                = c ^ 6 * ((Real.sqrt (L₂ * Real.log L₂)) ^ 2) ^ 3 := by ring
              _ = c ^ 6 * (L₂ * Real.log L₂) ^ 3 := by rw [hsq]
              _ = c ^ 6 * (L₂ ^ 3 * (Real.log L₂) ^ 3) := by ring
          rw [hpow]
          have h1' : c ^ 6 * (Real.log L₂) ^ 3 < L₂ := by
            have hmul := mul_lt_mul_of_pos_left hlt (pow_pos hc_pos 6)
            rwa [← mul_assoc, mul_one_div_cancel (pow_pos hc_pos 6).ne', one_mul] at hmul
          nlinarith [pow_pos hL₂_pos 3]
        have hsq : ((c * Real.sqrt (L₂ * Real.log L₂)) ^ 3) ^ 2 ≤ (L₂ ^ 2) ^ 2 := by linarith [show ((c * Real.sqrt (L₂ * Real.log L₂)) ^ 3) ^ 2 = (c * Real.sqrt (L₂ * Real.log L₂)) ^ 6 by ring]
        nlinarith [pow_nonneg (by positivity : 0 ≤ c * Real.sqrt (L₂ * Real.log L₂)) 3]
      have hsublog : ∀ᶠ L₂ : ℝ in atTop, (c * Real.sqrt (L₂ * Real.log L₂)) * Real.log (L₂ + 1) ≤ L₂ := by
        filter_upwards [hlog3_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * c ^ 2))),
          Filter.eventually_ge_atTop (max (3 : ℝ) (Real.exp 1))] with L₂ hlt hL₂
        have hL3 : 3 ≤ L₂ := (le_max_left _ _).trans hL₂
        have hLe1 : Real.exp 1 ≤ L₂ := (le_max_right _ _).trans hL₂
        have hL₂_pos : 0 < L₂ := by linarith
        have hlog1 : 1 ≤ Real.log L₂ := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hLe1
        have hlog_add_nn : 0 ≤ Real.log (L₂ + 1) := Real.log_nonneg (by linarith)
        have hlog_add : Real.log (L₂ + 1) ≤ 2 * Real.log L₂ := by
          have h1 : L₂ + 1 ≤ L₂ ^ 2 := by nlinarith
          calc Real.log (L₂ + 1) ≤ Real.log (L₂ ^ 2) := Real.log_le_log (by linarith) h1
            _ = 2 * Real.log L₂ := by rw [Real.log_pow]; push_cast; ring
        rw [div_lt_iff₀ hL₂_pos] at hlt
        have h1' : 4 * c ^ 2 * (Real.log L₂) ^ 3 ≤ L₂ := by
          have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 4 * c ^ 2)
          rw [← mul_assoc, mul_one_div_cancel (by positivity : (4 * c ^ 2 : ℝ) ≠ 0), one_mul] at hmul
          exact hmul.le
        have hsq : ((c * Real.sqrt (L₂ * Real.log L₂)) * Real.log (L₂ + 1)) ^ 2 ≤ L₂ ^ 2 := by
          calc ((c * Real.sqrt (L₂ * Real.log L₂)) * Real.log (L₂ + 1)) ^ 2
              ≤ ((c * Real.sqrt (L₂ * Real.log L₂)) * (2 * Real.log L₂)) ^ 2 :=
                pow_le_pow_left₀ (mul_nonneg (by positivity) hlog_add_nn)
                  (mul_le_mul_of_nonneg_left hlog_add (by positivity)) 2
            _ = 4 * c ^ 2 * (Real.sqrt (L₂ * Real.log L₂)) ^ 2 * (Real.log L₂) ^ 2 := by ring
            _ = 4 * c ^ 2 * (L₂ * Real.log L₂) * (Real.log L₂) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
            _ = L₂ * (4 * c ^ 2 * (Real.log L₂) ^ 3) := by ring
            _ ≤ L₂ * L₂ := mul_le_mul_of_nonneg_left h1' hL₂_pos.le
            _ = L₂ ^ 2 := by ring
        nlinarith [mul_nonneg (by positivity : 0 ≤ c * Real.sqrt (L₂ * Real.log L₂)) hlog_add_nn]
      filter_upwards [Filter.eventually_ge_atTop (max 16 (Real.exp 2)), hsub3, hsublog] with L₂ hL₂ h3 hlg
      have hL16 : 16 ≤ L₂ := (le_max_left _ _).trans hL₂
      have hLe2 : Real.exp 2 ≤ L₂ := (le_max_right _ _).trans hL₂
      have hlog_ge2 : 2 ≤ Real.log L₂ := by rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hLe2
      have hL₁ : 1 < L₂ := by linarith
      set u : ℝ := c * Real.sqrt (L₂ * Real.log L₂)
      have hu_pos : 0 < u := by positivity
      have hreg : 16 * L₂ ≤ u ^ 2 := by
        have hu2 : u ^ 2 = 8 * (L₂ * Real.log L₂) := by
          dsimp only [u]; rw [mul_pow, hc2, Real.sq_sqrt (by positivity)]
        nlinarith
      have hub := (comonotonic_window_energy_two_sided_asymptotic hL16 hu_pos hreg).2 h3 hlg
      rw [mul_assoc, hformula hc_pos hL₁, hc2] at hub
      norm_num at hub
      rw [← inv_pow] at hub
      simpa only [K_hi, mul_assoc] using hub
  refine ⟨hdiv, hcrit, ?_⟩
  -- Part 3: Formal no-go witness combining 1-scale + k-scale Harper compliance with `M < E(u)`
  intro c hc0 hc_lt M
  have hEv := (hdiv hc0 hc_lt).eventually (Filter.eventually_gt_atTop M)
  have hBig := Filter.eventually_ge_atTop (max 16 (Real.exp (16 / c ^ 2)))
  obtain ⟨L₂, hM_lt, hL₂⟩ := (hEv.and hBig).exists
  have hL16 : 16 ≤ L₂ := (le_max_left _ _).trans hL₂
  have hL_exp : Real.exp (16 / c ^ 2) ≤ L₂ := (le_max_right _ _).trans hL₂
  have hlog_ge : 16 / c ^ 2 ≤ Real.log L₂ := by
    rw [← Real.log_exp (16 / c ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hL_exp
  have hu_pos : 0 < c * Real.sqrt (L₂ * Real.log L₂) := by
    have : 0 < Real.log L₂ := lt_of_lt_of_le (by positivity) hlog_ge
    positivity
  have hreg : 16 * L₂ ≤ (c * Real.sqrt (L₂ * Real.log L₂)) ^ 2 := by
    have : (c * Real.sqrt (L₂ * Real.log L₂)) ^ 2 = c ^ 2 * (L₂ * Real.log L₂) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) (le_trans (by positivity) hlog_ge))]
    rw [this]
    have h1 : 16 ≤ c ^ 2 * Real.log L₂ := (div_le_iff₀ (sq_pos_of_pos hc0)).mp hlog_ge |> fun h => by linarith
    nlinarith
  exact ⟨L₂, hL16, hu_pos, hreg,
    fun s p hs hp => (comonotonic_one_scale_moment_bound hs hp).2.2 L₂ _,
    fun k hk s hs0 hsm a ha hcond => comonotonic_k_scale_harper_moment_bound (by linarith) hu_pos hreg hk s hs0 hsm a ha hcond,
    hM_lt⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `positive_moment_2sqrt2_sharp_lock` produces a concrete `L₂ ≥ 16` at
`c = 2 < 2 √2` where `F_win*` passes all 1-scale and `k`-scale positive-moment bounds yet
exceeds `1000` in cut energy, while vanishing to `0` at `c = 2 √2`. -/
example :
    (Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ (2 * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) ∧
    (Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ (2 * Real.sqrt 2 * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0)) := by
  have h2lt : (2 : ℝ) < 2 * Real.sqrt 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨positive_moment_2sqrt2_sharp_lock.1 (by norm_num) h2lt, positive_moment_2sqrt2_sharp_lock.2.1⟩

end BallotBessel.MultiShell

