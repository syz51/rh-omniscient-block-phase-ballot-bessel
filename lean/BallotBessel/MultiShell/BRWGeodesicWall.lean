/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace BallotBessel.MultiShell

open scoped BigOperators Classical Topology
open Real Filter MeasureTheory Set

noncomputable section

/-! ## 2. Sharp BRW Geodesic Lower-Bound Wall `exp((2 + o(1)) √(L_2 L_3))` -/

/-- BRW geodesic peak height `y(L₂, u) = √(L₂² + L₂ u) - L₂` solving `2 y + y² / L₂ = u`. -/
def brwGeodesicY (L₂ u : ℝ) : ℝ :=
  Real.sqrt (L₂ ^ 2 + L₂ * u) - L₂

/-- Exact continuous BRW geodesic Laplace integral `L_geo(L₂, y) = ∫_0^{L₂} exp((y / L₂) s) ds`. -/
def brwGeodesicLaplace (L₂ y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L₂, Real.exp ((y / L₂) * s)

/-- BRW geodesic cut energy `E_geo(L₂, u) = exp(-u) * (L_geo(L₂, brwGeodesicY L₂ u))²`. -/
def brwGeodesicEnergy (L₂ u : ℝ) : ℝ :=
  Real.exp (-u) * (brwGeodesicLaplace L₂ (brwGeodesicY L₂ u)) ^ 2

private lemma brwGeodesicLaplace_eq {L₂ y : ℝ} (hL₂ : 0 < L₂) (hy : 0 < y) :
    brwGeodesicLaplace L₂ y = (L₂ / y) * (Real.exp y - 1) := by
  unfold brwGeodesicLaplace
  set a : ℝ := y / L₂
  have ha_ne : a ≠ 0 := (div_pos hy hL₂).ne'
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) L₂,
      HasDerivAt (fun x : ℝ => Real.exp (a * x) / a) (Real.exp (a * s)) s := fun s _ => by
    have hlin : HasDerivAt (fun x : ℝ => a * x) a s := by simpa using (hasDerivAt_id s).const_mul a
    have h1 := (Real.hasDerivAt_exp (a * s)).comp s hlin
    simpa [mul_div_cancel_right₀ _ ha_ne] using h1.div_const a
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (a * x)) volume 0 L₂ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero]
  have haL : a * L₂ = y := by dsimp only [a]; field_simp [hL₂.ne']
  rw [haL]; dsimp only [a]; field_simp [hL₂.ne', hy.ne']

/-- **Sharp BRW Geodesic Wall Dichotomy at `2 √(L_2 L_3)`
(`brw_geodesic_wall_sharp_dichotomy`, `companion-result` Thm. 3(3)):**
1. Exact closed-form geodesic cut energy for all `L₂ > 0, u > 0`:
   `brwGeodesicEnergy L₂ u = (1 - exp(-y))² * (L₂ / y)² * exp(-(y² / L₂))` (`y = brwGeodesicY L₂ u`);
2. For EVERY `0 < c < 2`: `Tendsto (fun L₂ => brwGeodesicEnergy L₂ (c * √(L₂ * log L₂))) atTop atTop`
   (any norm bound below `exp((2 + o(1)) √(L₂ L₃))` blows up on the BRW geodesic!);
3. For EVERY `2 < c`: `Tendsto (fun L₂ => brwGeodesicEnergy L₂ (c * √(L₂ * log L₂))) atTop (𝓝 0)`. -/
theorem brw_geodesic_wall_sharp_dichotomy :
    (∀ {L₂ u : ℝ}, 0 < L₂ → 0 < u →
      let y := brwGeodesicY L₂ u
      brwGeodesicEnergy L₂ u = (1 - Real.exp (-y)) ^ 2 * (L₂ / y) ^ 2 * Real.exp (-(y ^ 2 / L₂))) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 →
      Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) ∧
    (∀ {c : ℝ}, 2 < c →
      Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0)) := by
  have hexact : ∀ {L₂ u : ℝ}, 0 < L₂ → 0 < u →
      let y := brwGeodesicY L₂ u
      brwGeodesicEnergy L₂ u = (1 - Real.exp (-y)) ^ 2 * (L₂ / y) ^ 2 * Real.exp (-(y ^ 2 / L₂)) := by
    intro L₂ u hL₂ hu y
    have hy_pos : 0 < y := by
      dsimp only [y, brwGeodesicY]
      have : L₂ < Real.sqrt (L₂ ^ 2 + L₂ * u) := calc
        L₂ = Real.sqrt (L₂ ^ 2) := (Real.sqrt_sq hL₂.le).symm
        _ < Real.sqrt (L₂ ^ 2 + L₂ * u) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      linarith
    have hquad : 2 * y + y ^ 2 / L₂ = u := by
      have hsq : (y + L₂) ^ 2 = L₂ ^ 2 + L₂ * u := by
        dsimp only [y, brwGeodesicY]; rw [sub_add_cancel, Real.sq_sqrt (by positivity)]
      field_simp [hL₂.ne']; nlinarith
    unfold brwGeodesicEnergy
    rw [brwGeodesicLaplace_eq hL₂ hy_pos, ← hquad]
    have hfac : Real.exp (-(2 * y + y ^ 2 / L₂)) = (Real.exp (-y)) ^ 2 * Real.exp (-(y ^ 2 / L₂)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hexp_mul : Real.exp (-y) * (Real.exp y - 1) = 1 - Real.exp (-y) := by
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hfac, mul_pow]
    calc (Real.exp (-y)) ^ 2 * Real.exp (-(y ^ 2 / L₂)) * ((L₂ / y) ^ 2 * (Real.exp y - 1) ^ 2)
        = (Real.exp (-y) * (Real.exp y - 1)) ^ 2 * (L₂ / y) ^ 2 * Real.exp (-(y ^ 2 / L₂)) := by ring
      _ = (1 - Real.exp (-y)) ^ 2 * (L₂ / y) ^ 2 * Real.exp (-(y ^ 2 / L₂)) := by rw [hexp_mul]
  -- Asymptotic helper: `u / L₂ → 0` for `u = c √(L₂ log L₂)`
  have hratio_zero : ∀ c : ℝ,
      Tendsto (fun L₂ : ℝ => (c * Real.sqrt (L₂ * Real.log L₂)) / L₂) atTop (𝓝 0) := fun c => by
    have h1 : Tendsto (fun L₂ : ℝ => Real.log L₂ / L₂) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun L₂ : ℝ => c * Real.sqrt (Real.log L₂ / L₂)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp h1).const_mul c
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L₂ hL₂
    have hL₂_pos : 0 < L₂ := by linarith
    have hlog_nn : 0 ≤ Real.log L₂ := (Real.log_pos hL₂).le
    rw [Real.sqrt_div hlog_nn, Real.sqrt_mul hL₂_pos.le, mul_div_assoc]
    congr 1; rw [div_eq_div_iff (Real.sqrt_pos.mpr hL₂_pos).ne' hL₂_pos.ne']
    calc Real.sqrt (Real.log L₂) * L₂ = Real.sqrt (Real.log L₂) * (Real.sqrt L₂ * Real.sqrt L₂) := by
          rw [Real.mul_self_sqrt hL₂_pos.le]
      _ = Real.sqrt L₂ * Real.sqrt (Real.log L₂) * Real.sqrt L₂ := by ring
  refine ⟨hexact, ?_, ?_⟩
  · -- (2) `0 < c < 2`: diverges to `+∞`
    intro c hc0 hc2
    set α : ℝ := 1 - c ^ 2 / 4
    have hα_pos : 0 < α := by dsimp only [α]; nlinarith
    have hpow_top : Tendsto (fun L₂ : ℝ => (1 / (c ^ 2)) * (L₂ ^ (α / 2))) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_rpow_atTop (half_pos hα_pos))
    refine Filter.tendsto_atTop_mono' atTop ?_ hpow_top
    have hlog_sub : ∀ᶠ L₂ : ℝ in atTop, Real.log L₂ ≤ L₂ ^ (α / 2) := by
      have h0 : Tendsto (fun L₂ : ℝ => Real.log L₂ / L₂ ^ (α / 2)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (half_pos hα_pos)).tendsto_div_nhds_zero
      filter_upwards [h0.eventually (gt_mem_nhds zero_lt_one), Filter.eventually_gt_atTop (1 : ℝ)] with L₂ hlt h1
      exact (div_lt_one (Real.rpow_pos_of_pos (by linarith) _)).mp hlt |>.le
    have hu_ge2 : ∀ᶠ L₂ : ℝ in atTop, 4 ≤ c * Real.sqrt (L₂ * Real.log L₂) := by
      have htop : Tendsto (fun L₂ : ℝ => c * Real.sqrt (L₂ * Real.log L₂)) atTop atTop := by
        refine Filter.tendsto_atTop_mono' atTop ?_ (Filter.Tendsto.const_mul_atTop hc0 (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
        filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with L₂ hL₂
        have h1 : 1 ≤ Real.log L₂ := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hL₂
        rw [← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [Real.exp_pos 1])) hc0.le
      exact htop.eventually (Filter.eventually_ge_atTop 4)
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1), hlog_sub, hu_ge2] with L₂ hL₂ hlog_le hu4
    have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (Real.exp_pos 1) hL₂
    have hlog_ge1 : 1 ≤ Real.log L₂ := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hL₂
    set u : ℝ := c * Real.sqrt (L₂ * Real.log L₂)
    set y : ℝ := brwGeodesicY L₂ u
    have hu_pos : 0 < u := by linarith
    have hy_le : y ≤ u / 2 := by
      dsimp only [y, brwGeodesicY]
      have hsq : L₂ ^ 2 + L₂ * u ≤ (L₂ + u / 2) ^ 2 := by nlinarith
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by linarith)] at this; linarith
    have hy_pos : 0 < y := by
      dsimp only [y, brwGeodesicY]
      have : L₂ < Real.sqrt (L₂ ^ 2 + L₂ * u) := calc
        L₂ = Real.sqrt (L₂ ^ 2) := (Real.sqrt_sq hL₂_pos.le).symm
        _ < Real.sqrt (L₂ ^ 2 + L₂ * u) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      linarith
    have hy_ge1 : 1 ≤ y := by
      -- Since `u ≥ 4`, `(L₂ + 1)² = L₂² + 2 L₂ + 1 ≤ L₂² + L₂ u` for `L₂ ≥ 1`
      dsimp only [y, brwGeodesicY]
      have hL1 : 1 ≤ L₂ := le_trans (Real.one_le_exp zero_le_one) hL₂
      have hsq : (L₂ + 1) ^ 2 ≤ L₂ ^ 2 + L₂ * u := by nlinarith
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by linarith)] at this; linarith
    have h1me : (1 / 2 : ℝ) ≤ 1 - Real.exp (-y) := by
      have h1 : Real.exp (-y) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
      linarith
    have hsq_1me : (1 / 4 : ℝ) ≤ (1 - Real.exp (-y)) ^ 2 := by nlinarith
    have hL2y : 2 * L₂ / u ≤ L₂ / y := by
      rw [div_le_div_iff₀ hu_pos hy_pos]; nlinarith
    have hL2y_sq : 4 * L₂ / (c ^ 2 * Real.log L₂) ≤ (L₂ / y) ^ 2 := by
      have hu2 : u ^ 2 = c ^ 2 * (L₂ * Real.log L₂) := by
        dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 := pow_le_pow_left₀ (by positivity) hL2y 2
      rw [div_pow, mul_pow, hu2] at h1
      have hsimp : 2 ^ 2 * L₂ ^ 2 / (c ^ 2 * (L₂ * Real.log L₂)) = 4 * L₂ / (c ^ 2 * Real.log L₂) := by
        field_simp [hL₂_pos.ne', hc0.ne', (by linarith : Real.log L₂ ≠ 0)]; ring
      rwa [hsimp] at h1
    have hexp_ge : L₂ ^ (-(c ^ 2 / 4)) ≤ Real.exp (-(y ^ 2 / L₂)) := by
      have h1 : y ^ 2 / L₂ ≤ (c ^ 2 / 4) * Real.log L₂ := by
        have hy2 : y ^ 2 ≤ u ^ 2 / 4 := by nlinarith
        have hu2 : u ^ 2 = c ^ 2 * (L₂ * Real.log L₂) := by
          dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [div_le_iff₀ hL₂_pos]; nlinarith
      rw [Real.rpow_def_of_pos hL₂_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [hexact hL₂_pos hu_pos]
    calc (1 / c ^ 2) * L₂ ^ (α / 2)
        ≤ (1 / c ^ 2) * (L₂ ^ α / Real.log L₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_div_iff₀ (by linarith : 0 < Real.log L₂)]
          calc L₂ ^ (α / 2) * Real.log L₂ ≤ L₂ ^ (α / 2) * L₂ ^ (α / 2) :=
                mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ = L₂ ^ α := by rw [← Real.rpow_add hL₂_pos]; congr 1; ring
      _ = (1 / 4) * (4 * L₂ / (c ^ 2 * Real.log L₂)) * L₂ ^ (-(c ^ 2 / 4)) := by
          have hpow : L₂ * L₂ ^ (-(c ^ 2 / 4)) = L₂ ^ α := calc
            L₂ * L₂ ^ (-(c ^ 2 / 4)) = L₂ ^ (1 : ℝ) * L₂ ^ (-(c ^ 2 / 4)) := by rw [Real.rpow_one]
            _ = L₂ ^ (1 + -(c ^ 2 / 4)) := (Real.rpow_add hL₂_pos _ _).symm
            _ = L₂ ^ α := by rfl
          field_simp [hc0.ne', (by linarith : Real.log L₂ ≠ 0)]
          linarith [hpow]
      _ ≤ (1 - Real.exp (-y)) ^ 2 * (L₂ / y) ^ 2 * Real.exp (-(y ^ 2 / L₂)) :=
          mul_le_mul (mul_le_mul hsq_1me hL2y_sq (by positivity) (by positivity))
            hexp_ge (by positivity) (by positivity)
  · -- (3) `c > 2`: vanishes to `0`
    intro c hc2
    have hc_pos : 0 < c := by linarith
    have hc2_gt4 : 4 < c ^ 2 := by nlinarith
    set κ : ℝ := (1 + c ^ 2 / 4) / 2
    have hκ_gt1 : 1 < κ := by dsimp only [κ]; linarith
    have hκ_lt : κ < c ^ 2 / 4 := by dsimp only [κ]; linarith
    set β : ℝ := κ - 1
    have hβ_pos : 0 < β := by dsimp only [β]; linarith
    -- Choose small `δ > 0` so `(1 / (1 + √(1 + δ)))² * c² ≥ κ`
    set θ_cap : ℝ := c / Real.sqrt κ - 1
    have hθ_gt1 : 1 < θ_cap := by
      dsimp only [θ_cap]
      have : 2 < c / Real.sqrt κ := by
        rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
        have : (2 * Real.sqrt κ) ^ 2 < c ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
        nlinarith [Real.sqrt_nonneg κ]
      linarith
    set δ : ℝ := θ_cap ^ 2 - 1
    have hδ_pos : 0 < δ := by nlinarith
    have hzero_rhs : Tendsto (fun L₂ : ℝ => (4 / κ) * L₂ ^ (-β)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hβ_pos).const_mul (4 / κ)
    refine squeeze_zero' ?_ ?_ hzero_rhs
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L₂ hL₂
      unfold brwGeodesicEnergy; positivity
    · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
        (hratio_zero c).eventually (Iio_mem_nhds hδ_pos)] with L₂ hL₂ hrat_lt
      have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (Real.exp_pos 1) hL₂
      have hlog_ge1 : 1 ≤ Real.log L₂ := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hL₂
      set u : ℝ := c * Real.sqrt (L₂ * Real.log L₂)
      set y : ℝ := brwGeodesicY L₂ u
      have hu_pos : 0 < u := by positivity
      have hy_ge : u / (1 + θ_cap) ≤ y := by
        have hrat_eq : y = u / (1 + Real.sqrt (1 + u / L₂)) := by
          dsimp only [y, brwGeodesicY]
          have hden : 0 < 1 + Real.sqrt (1 + u / L₂) := by positivity
          rw [eq_div_iff hden.ne']
          have hsq : Real.sqrt (L₂ ^ 2 + L₂ * u) = L₂ * Real.sqrt (1 + u / L₂) := calc
            Real.sqrt (L₂ ^ 2 + L₂ * u) = Real.sqrt (L₂ ^ 2 * (1 + u / L₂)) := by
              congr 1; field_simp [hL₂_pos.ne']
            _ = L₂ * Real.sqrt (1 + u / L₂) := by rw [Real.sqrt_mul (sq_nonneg L₂), Real.sqrt_sq hL₂_pos.le]
          rw [hsq]
          have hsq2 : (Real.sqrt (1 + u / L₂)) ^ 2 = 1 + u / L₂ := Real.sq_sqrt (by positivity)
          have hfac : (L₂ * Real.sqrt (1 + u / L₂) - L₂) * (1 + Real.sqrt (1 + u / L₂)) =
              L₂ * ((Real.sqrt (1 + u / L₂)) ^ 2 - 1) := by ring
          rw [hfac, hsq2]; field_simp [hL₂_pos.ne']; ring
        rw [hrat_eq]
        have hsq_le : Real.sqrt (1 + u / L₂) ≤ θ_cap := by
          have : 1 + u / L₂ ≤ θ_cap ^ 2 := by dsimp only [δ] at hrat_lt; linarith
          calc Real.sqrt (1 + u / L₂) ≤ Real.sqrt (θ_cap ^ 2) := Real.sqrt_le_sqrt this
            _ = θ_cap := Real.sqrt_sq (by linarith)
        exact div_le_div_of_nonneg_left hu_pos.le (by positivity) (by linarith)
      have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hu_pos (by linarith)) hy_ge
      have h1pθ : 1 + θ_cap = c / Real.sqrt κ := by dsimp only [θ_cap]; ring
      have hy2_ge : κ * Real.log L₂ ≤ y ^ 2 / L₂ := by
        rw [le_div_iff₀ hL₂_pos]
        have hsq := pow_le_pow_left₀ (by positivity) hy_ge 2
        rw [h1pθ, div_pow, div_pow, Real.sq_sqrt (by linarith)] at hsq
        have hu2 : u ^ 2 = c ^ 2 * (L₂ * Real.log L₂) := by
          dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hu2] at hsq
        have hsimp : c ^ 2 * (L₂ * Real.log L₂) / (c ^ 2 / κ) = κ * Real.log L₂ * L₂ := by
          field_simp [hc_pos.ne', (by linarith : κ ≠ 0)]
        linarith
      have hL2y_le : (L₂ / y) ^ 2 ≤ (4 / κ) * L₂ := by
        have h1 : y ^ 2 ≥ κ * L₂ := by nlinarith [le_div_iff₀ hL₂_pos |>.mp hy2_ge]
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hy_pos)]
        have hstep : L₂ ^ 2 ≤ (4 / κ) * L₂ * (κ * L₂) := by
          have : (4 / κ) * L₂ * (κ * L₂) = 4 * L₂ ^ 2 := by field_simp [(by linarith : κ ≠ 0)]
          nlinarith
        nlinarith [show 0 ≤ (4 / κ) * L₂ by positivity]
      have h1me_le : (1 - Real.exp (-y)) ^ 2 ≤ 1 := by
        have h0 : 0 < Real.exp (-y) := Real.exp_pos _
        have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      have hexp_le : Real.exp (-(y ^ 2 / L₂)) ≤ L₂ ^ (-κ) := by
        rw [Real.rpow_def_of_pos hL₂_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      rw [hexact hL₂_pos hu_pos]
      calc (1 - Real.exp (-y)) ^ 2 * (L₂ / y) ^ 2 * Real.exp (-(y ^ 2 / L₂))
          ≤ 1 * ((4 / κ) * L₂) * L₂ ^ (-κ) :=
            mul_le_mul (mul_le_mul h1me_le hL2y_le (by positivity) zero_le_one)
              hexp_le (Real.exp_pos _).le (by positivity)
        _ = (4 / κ) * (L₂ * L₂ ^ (-κ)) := by ring
        _ = (4 / κ) * L₂ ^ (-β) := by
            congr 1
            calc L₂ * L₂ ^ (-κ) = L₂ ^ (1 : ℝ) * L₂ ^ (-κ) := by rw [Real.rpow_one]
              _ = L₂ ^ (1 + -κ) := (Real.rpow_add hL₂_pos _ _).symm
              _ = L₂ ^ (-β) := by congr 1; dsimp only [β]; ring



end

end BallotBessel.MultiShell
