/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_GonekPart2E_Rect

/-!
# Track 3A — Landau–Gonek Explicit Formula (`BFM` `2310.03949v1` Lem. 3.2)

Unconditional 100%-Pure-Mathlib discrete Landau–Gonek explicit formula on the dyadic zero
window `T₀ < γ ≤ 2 T₀`, plus specializations to `distNearestNat`, integers `k ≥ 2`, and
rationals `m / n` (`1 ≤ n < m`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset Set

namespace HardGapBarrier1.LandauGonek

noncomputable section

private lemma rectangleIntegral'_expand (g : ℂ → ℂ) (a b t₁ t₂ : ℝ) :
    RectangleIntegral' g ((a : ℂ) + (t₁ : ℂ) * I) ((b : ℂ) + (t₂ : ℂ) * I) =
    HIntegral' g a b t₁ - HIntegral' g a b t₂ + VIntegral' g b t₁ t₂ - VIntegral' g a t₁ t₂ := by
  unfold RectangleIntegral' RectangleIntegral HIntegral' VIntegral'
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, smul_eq_mul]
  ring

private lemma gonek_window_shift_bound {x T₀ T₁ T₂ A₀ : ℝ}
    (hx : 1 < x) (hT₀ : 10 ≤ T₀) (hT₁_ge : T₀ ≤ T₁) (hT₁_le : T₁ ≤ T₀ + 2)
    (hT₂_ge : 2 * T₀ ≤ T₂) (hT₂_le : T₂ ≤ 2 * T₀ + 2) (hA₀ : 1 ≤ A₀)
    (hLC : ∀ t : ℝ, (Zeta23.zetaZeroConfig.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    ‖zeroSum T₀ (2 * T₀) (xPow x) - zeroSum T₁ T₂ (xPow x)‖ ≤
      4 * A₀ * x * Real.log (2 * T₀ + 5) := by
  have hxpos : 0 < x := by linarith
  have hshift_eq : zeroSum T₀ (2 * T₀) (xPow x) - zeroSum T₁ T₂ (xPow x) =
      zeroSum T₀ T₁ (xPow x) - zeroSum (2 * T₀) T₂ (xPow x) := by
    have h1 := zeroSum_add hT₁_ge (by linarith : T₁ ≤ 2 * T₀) (xPow x)
    have h2 := zeroSum_add (by linarith : T₁ ≤ 2 * T₀) hT₂_ge (xPow x)
    linear_combination h1 - h2
  have h1 : ‖zeroSum T₀ T₁ (xPow x)‖ ≤ (Zeta23.Ncount T₀ T₁ : ℝ) * x :=
    norm_zeroSum_le_Ncount hxpos.le fun ρ hρ => by
      rw [norm_xPow hxpos]
      exact (Real.rpow_le_rpow_of_exponent_le hx.le hρ.1.2.2.le).trans (by rw [Real.rpow_one])
  have h2 : ‖zeroSum (2 * T₀) T₂ (xPow x)‖ ≤ (Zeta23.Ncount (2 * T₀) T₂ : ℝ) * x :=
    norm_zeroSum_le_Ncount hxpos.le fun ρ hρ => by
      rw [norm_xPow hxpos]
      exact (Real.rpow_le_rpow_of_exponent_le hx.le hρ.1.2.2.le).trans (by rw [Real.rpow_one])
  have hN1 : Zeta23.Ncount T₀ T₁ ≤ Zeta23.Ncount T₀ (T₀ + 2) := Zeta23.Ncount_mono le_rfl hT₁_le
  have hN2 : Zeta23.Ncount (2 * T₀) T₂ ≤ Zeta23.Ncount (2 * T₀) (2 * T₀ + 2) := Zeta23.Ncount_mono le_rfl hT₂_le
  have hN1_bd : (Zeta23.Ncount T₀ (T₀ + 2) : ℝ) ≤ 2 * A₀ * Real.log (2 * T₀ + 5) := by
    rw [Zeta23.Ncount_add (b := T₀ + 1) (by linarith) (by linarith), Nat.cast_add]
    have ha : (Zeta23.Ncount T₀ (T₀ + 1) : ℝ) ≤ A₀ * Real.log (T₀ + 3) := by
      simpa [Zeta23.zetaZeroConfig, Zeta23.zetaZeros_N, abs_of_nonneg (by linarith : 0 ≤ T₀)] using hLC T₀
    have hb : (Zeta23.Ncount (T₀ + 1) (T₀ + 2) : ℝ) ≤ A₀ * Real.log (T₀ + 1 + 3) := by
      simpa [Zeta23.zetaZeroConfig, Zeta23.zetaZeros_N, show T₀ + 1 + 1 = T₀ + 2 by ring,
        abs_of_nonneg (by linarith : 0 ≤ T₀ + 1)] using hLC (T₀ + 1)
    have hlog1 : Real.log (T₀ + 3) ≤ Real.log (2 * T₀ + 5) := Real.log_le_log (by linarith) (by linarith)
    have hlog2 : Real.log (T₀ + 1 + 3) ≤ Real.log (2 * T₀ + 5) := Real.log_le_log (by linarith) (by linarith)
    nlinarith
  have hN2_bd : (Zeta23.Ncount (2 * T₀) (2 * T₀ + 2) : ℝ) ≤ 2 * A₀ * Real.log (2 * T₀ + 5) := by
    rw [Zeta23.Ncount_add (b := 2 * T₀ + 1) (by linarith) (by linarith), Nat.cast_add]
    have ha : (Zeta23.Ncount (2 * T₀) (2 * T₀ + 1) : ℝ) ≤ A₀ * Real.log (2 * T₀ + 3) := by
      simpa [Zeta23.zetaZeroConfig, Zeta23.zetaZeros_N, abs_of_nonneg (by linarith : 0 ≤ 2 * T₀)] using hLC (2 * T₀)
    have hb : (Zeta23.Ncount (2 * T₀ + 1) (2 * T₀ + 2) : ℝ) ≤ A₀ * Real.log (2 * T₀ + 1 + 3) := by
      simpa [Zeta23.zetaZeroConfig, Zeta23.zetaZeros_N, show 2 * T₀ + 1 + 1 = 2 * T₀ + 2 by ring,
        abs_of_nonneg (by linarith : 0 ≤ 2 * T₀ + 1)] using hLC (2 * T₀ + 1)
    have hlog1 : Real.log (2 * T₀ + 3) ≤ Real.log (2 * T₀ + 5) := Real.log_le_log (by linarith) (by linarith)
    have hlog2 : Real.log (2 * T₀ + 1 + 3) ≤ Real.log (2 * T₀ + 5) := Real.log_le_log (by linarith) (by linarith)
    nlinarith
  rw [hshift_eq]
  have htri := norm_sub_le (zeroSum T₀ T₁ (xPow x)) (zeroSum (2 * T₀) T₂ (xPow x))
  have hN1' : (Zeta23.Ncount T₀ T₁ : ℝ) ≤ 2 * A₀ * Real.log (2 * T₀ + 5) := (Nat.cast_le.mpr hN1).trans hN1_bd
  have hN2' : (Zeta23.Ncount (2 * T₀) T₂ : ℝ) ≤ 2 * A₀ * Real.log (2 * T₀ + 5) := (Nat.cast_le.mpr hN2).trans hN2_bd
  nlinarith

private lemma gonek_horiz_scaled {g : ℂ → ℂ} {a b T M : ℝ}
    (h : ‖HIntegral g a b T‖ ≤ M) :
    ‖HIntegral' g a b T‖ ≤ (1 / 6) * M := by
  unfold HIntegral'
  rw [smul_eq_mul, norm_mul]
  have hpi6 : ‖(1 / (2 * Real.pi * I) : ℂ)‖ ≤ 1 / 6 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  exact mul_le_mul hpi6 h (norm_nonneg _) (by norm_num)

private lemma gonek_norm_assemble {Z0 Z1 H1 H2 V1 V2 M0 M1 : ℂ}
    (hrect : Z1 = H1 - H2 + V1 - V2) :
    ‖Z0 + M0‖ ≤ ‖Z0 - Z1‖ + ‖H1‖ + ‖H2‖ + ‖V1 - V2 + M1‖ + ‖M0 - M1‖ := by
  have heq : Z0 + M0 = (Z0 - Z1) + (H1 - H2) + (V1 - V2 + M1) + (M0 - M1) := by
    rw [hrect]; ring
  rw [heq]
  have s1 := norm_add_le ((Z0 - Z1) + (H1 - H2) + (V1 - V2 + M1)) (M0 - M1)
  have s2 := norm_add_le ((Z0 - Z1) + (H1 - H2)) (V1 - V2 + M1)
  have s3 := norm_add_le (Z0 - Z1) (H1 - H2)
  have s4 := norm_sub_le H1 H2
  linarith

/-- **Landau–Gonek Explicit Formula (`BFM` `2310.03949v1` Lem. 3.2)**, unconditional and
100% pure-Mathlib: for all `1 < x` and `10 ≤ T₀`,
`∑_{T₀ < γ ≤ 2 T₀} m_ρ x^ρ = -(T₀ / (2π)) Λ_ℝ(x) + O(x log(2 x T₀) log log(3x) + log x · min(T₀, x / ⟨x⟩) + log(2 T₀) · min(T₀, 1 / log x))`. -/
theorem landau_gonek_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ (x T₀ : ℝ), 1 < x → 10 ≤ T₀ →
      ‖zeroSum T₀ (2 * T₀) (xPow x) + ((T₀ / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ)‖ ≤
        C * (x * Real.log (2 * x * T₀) * Real.log (Real.log (3 * x)) +
          Real.log x * min T₀ (x / distNearestPrimePow x) +
          Real.log (2 * T₀) * min T₀ (1 / Real.log x)) := by
  obtain ⟨Ch, hCh_pos, hHoriz⟩ := horizontal_integral_bound
  obtain ⟨A₀, hA₀_ge, hLC⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  obtain ⟨_, _, hGH⟩ := Zeta23.WeilEF.good_heights_at
  refine ⟨1000000 + Ch + 200 * A₀, by positivity, fun x T₀ hx hT₀ => ?_⟩
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hll_ge : (1 / 15 : ℝ) ≤ Real.log (Real.log (3 * x)) := one_div_fifteen_le_log_log_three_mul hx.le
  have hlog2T₀_ge : (2 : ℝ) ≤ Real.log (2 * T₀) := by
    have h1 : Real.exp 2 ≤ 2 * T₀ := by
      have h2 := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (2 * T₀) := Real.log_le_log (Real.exp_pos 2) h1
  have hlog2xT₀_ge : Real.log (2 * T₀) ≤ Real.log (2 * x * T₀) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog2xT₀_pos : 0 < Real.log (2 * x * T₀) := by linarith
  -- Pick good horizontal heights T₁ ∈ [⌈T₀⌉, ⌈T₀⌉ + 1] and T₂ ∈ [⌈2 T₀⌉, ⌈2 T₀⌉ + 1]
  set j₁ : ℕ := Nat.ceil T₀
  set j₂ : ℕ := Nat.ceil (2 * T₀)
  have hj₁ : 7 ≤ j₁ := by
    have : (10 : ℝ) ≤ (j₁ : ℝ) := hT₀.trans (Nat.le_ceil T₀)
    exact_mod_cast (by linarith : (7 : ℝ) ≤ (j₁ : ℝ))
  have hj₂ : 7 ≤ j₂ := by
    have : (20 : ℝ) ≤ (j₂ : ℝ) := (by linarith : (20 : ℝ) ≤ 2 * T₀).trans (Nat.le_ceil (2 * T₀))
    exact_mod_cast (by linarith : (7 : ℝ) ≤ (j₂ : ℝ))
  obtain ⟨T₁, hT₁_lo, hT₁_hi, hzf₁⟩ := hGH j₁ hj₁
  obtain ⟨T₂, hT₂_lo, hT₂_hi, hzf₂⟩ := hGH j₂ hj₂
  have hT₁_ge : T₀ ≤ T₁ := (Nat.le_ceil T₀).trans hT₁_lo
  have hT₁_le : T₁ ≤ T₀ + 2 := by
    have hceil : (j₁ : ℝ) < T₀ + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hT₂_ge : 2 * T₀ ≤ T₂ := (Nat.le_ceil (2 * T₀)).trans hT₂_lo
  have hT₂_le : T₂ ≤ 2 * T₀ + 2 := by
    have hceil : (j₂ : ℝ) < 2 * T₀ + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hT₁7 : 7 ≤ T₁ := by linarith
  have hT12 : T₁ ≤ T₂ := by linarith
  have hT3 : T₂ ≤ 3 * T₁ := by linarith
  have hTdiff : T₂ - T₁ ≤ 2 * T₀ := by linarith
  have hTdiff_sub : |T₂ - T₁ - T₀| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  -- Contour identity on [1 - c, c] × [T₁, T₂]
  set c := gonekC x
  have hrect := rectangle_zero_sum_eq hx hT₁7 hT12
    (fun s hs h1 h2 => (hzf₁ s hs h1 h2).1) (fun s hs h1 h2 => (hzf₂ s hs h1 h2).1)
  have hshift_bound := gonek_window_shift_bound hx hT₀ hT₁_ge hT₁_le hT₂_ge hT₂_le hA₀_ge hLC
  have hH1 : ‖HIntegral' (fun s => xPow x s * logDeriv completedRiemannZeta s) (1 - c) c T₁‖ ≤
      (1 / 6) * (Ch * x * Real.log (2 * T₀ + 5) * Real.log (Real.log (3 * x))) := by
    refine gonek_horiz_scaled ?_
    have hb := hHoriz x T₁ hx hT₁7 (fun s hs h1 h2 => (hzf₁ s hs h1 h2).1)
    have hlog : Real.log (T₁ + 3) ≤ Real.log (2 * T₀ + 5) := Real.log_le_log (by linarith) (by linarith)
    exact hb.trans (by gcongr)
  have hH2 : ‖HIntegral' (fun s => xPow x s * logDeriv completedRiemannZeta s) (1 - c) c T₂‖ ≤
      (1 / 6) * (Ch * x * Real.log (2 * T₀ + 5) * Real.log (Real.log (3 * x))) := by
    refine gonek_horiz_scaled ?_
    have hb := hHoriz x T₂ hx (by linarith) (fun s hs h1 h2 => (hzf₂ s hs h1 h2).1)
    have hlog : Real.log (T₂ + 3) ≤ Real.log (2 * T₀ + 5) := Real.log_le_log (by linarith) (by linarith)
    exact hb.trans (by gcongr)
  -- Main-term window adjustment: ((T₀ - (T₂ - T₁)) / (2π)) * Λ_ℝ(x)
  have hmain_adj : ‖((T₀ / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ) -
      (((T₂ - T₁ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ)‖ ≤ Real.log x := by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vonMangoldtReal_nonneg x),
      ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_sub_comm]
    have hfrac : |T₂ - T₁ - T₀| / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
    calc _ ≤ 1 * vonMangoldtReal x := mul_le_mul_of_nonneg_right hfrac (vonMangoldtReal_nonneg x)
      _ = vonMangoldtReal x := one_mul _
      _ ≤ Real.log x := vonMangoldtReal_le_log hx.le
  -- Vertical sides
  have hV := rectangle_decomp_vertical hx hT₁7 hT12 hT3
  have hrect_expand := hrect.symm.trans
    (rectangleIntegral'_expand (fun s => xPow x s * logDeriv completedRiemannZeta s) (1 - c) c T₁ T₂)
  -- Domination inequalities for logs and mins
  have hlogT5 : Real.log (2 * T₀ + 5) ≤ 2 * Real.log (2 * T₀) := by
    have hle : 2 * T₀ + 5 ≤ (2 * T₀) ^ (2 : ℕ) := by nlinarith
    calc Real.log (2 * T₀ + 5) ≤ Real.log ((2 * T₀) ^ (2 : ℕ)) := Real.log_le_log (by linarith) hle
      _ = 2 * Real.log (2 * T₀) := by rw [Real.log_pow]; push_cast; ring
  have hlogT₂ : Real.log T₂ ≤ 2 * Real.log (2 * T₀) :=
    (Real.log_le_log (by linarith) (by linarith : T₂ ≤ 2 * T₀ + 5)).trans hlogT5
  have hlog2x : Real.log (2 * x) ≤ Real.log (2 * x * T₀) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h2logx : 2 + Real.log x ≤ 2 * Real.log (2 * x * T₀) := by
    rw [show 2 * x * T₀ = (2 * T₀) * x by ring, Real.log_mul (by linarith) hxpos.ne']
    linarith [hlog2T₀_ge]
  have hmin1 : min (T₂ - T₁) (x / distNearestPrimePow x) ≤ 2 * min T₀ (x / distNearestPrimePow x) := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact min_le_min hTdiff (by linarith [div_nonneg hxpos.le (distNearestPrimePow_pos x).le])
  have hmin2 : min (T₂ - T₁) (1 / Real.log x) ≤ 2 * min T₀ (1 / Real.log x) := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact min_le_min hTdiff (by linarith [div_nonneg zero_le_one hlogx_pos.le])
  -- Let E1, E2, E3 be the three RHS terms
  set E1 := x * Real.log (2 * x * T₀) * Real.log (Real.log (3 * x))
  set E2 := Real.log x * min T₀ (x / distNearestPrimePow x)
  set E3 := Real.log (2 * T₀) * min T₀ (1 / Real.log x)
  have hll_pos : 0 < Real.log (Real.log (3 * x)) := by linarith
  have hE1_pos : 0 < E1 := mul_pos (mul_pos hxpos hlog2xT₀_pos) hll_pos
  have hE2_nn : 0 ≤ E2 := mul_nonneg hlogx_pos.le (le_min (by linarith) (div_nonneg hxpos.le (distNearestPrimePow_pos x).le))
  have hE3_nn : 0 ≤ E3 := mul_nonneg (by linarith) (le_min (by linarith) (div_nonneg zero_le_one hlogx_pos.le))
  have hxlogT : x * Real.log (2 * T₀) ≤ 15 * E1 := by
    have h1 : x * Real.log (2 * T₀) ≤ x * Real.log (2 * x * T₀) := by gcongr
    have h2 : (1 / 15 : ℝ) * (x * Real.log (2 * x * T₀)) ≤ E1 := by
      simpa [E1, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left hll_ge (mul_nonneg hxpos.le hlog2xT₀_pos.le)
    linarith only [h1, h2]
  have h2logx_E1 : x * (2 + Real.log x) ≤ 30 * E1 := by
    have h1 : x * (2 + Real.log x) ≤ 2 * (x * Real.log (2 * x * T₀)) := by nlinarith only [hxpos, h2logx]
    have h2 : (1 / 15 : ℝ) * (x * Real.log (2 * x * T₀)) ≤ E1 := by
      simpa [E1, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left hll_ge (mul_nonneg hxpos.le hlog2xT₀_pos.le)
    linarith only [h1, h2]
  have htri := gonek_norm_assemble (Z0 := zeroSum T₀ (2 * T₀) (xPow x))
    (M0 := ((T₀ / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ))
    (M1 := (((T₂ - T₁ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ)) hrect_expand
  have hH_comb :
      ‖HIntegral' (fun s => xPow x s * logDeriv completedRiemannZeta s) (1 - c) c T₁‖ +
      ‖HIntegral' (fun s => xPow x s * logDeriv completedRiemannZeta s) (1 - c) c T₂‖ ≤ Ch * E1 := by
    have hlog' : Real.log (2 * T₀ + 5) ≤ 2 * Real.log (2 * x * T₀) := hlogT5.trans (by linarith only [hlog2xT₀_ge])
    have h1 : x * Real.log (2 * T₀ + 5) * Real.log (Real.log (3 * x)) ≤ 2 * E1 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog' hxpos.le) hll_pos.le
      linarith only [this]
    have h2 : (1 / 3 : ℝ) * Ch * (x * Real.log (2 * T₀ + 5) * Real.log (Real.log (3 * x))) ≤ (2 / 3 : ℝ) * Ch * E1 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 / 3) * Ch)
      linarith only [this]
    have h3 : (2 / 3 : ℝ) * Ch * E1 ≤ Ch * E1 := by
      have := mul_le_mul_of_nonneg_right (by linarith only [hCh_pos] : (2 / 3 : ℝ) * Ch ≤ Ch) hE1_pos.le
      linarith only [this]
    have hmul_eq : (1 / 6 : ℝ) * (Ch * x * Real.log (2 * T₀ + 5) * Real.log (Real.log (3 * x))) +
        (1 / 6 : ℝ) * (Ch * x * Real.log (2 * T₀ + 5) * Real.log (Real.log (3 * x))) =
        (1 / 3 : ℝ) * Ch * (x * Real.log (2 * T₀ + 5) * Real.log (Real.log (3 * x))) := by ring
    linarith only [hH1, hH2, hmul_eq, h2, h3]
  have hS_comb : ‖zeroSum T₀ (2 * T₀) (xPow x) - zeroSum T₁ T₂ (xPow x)‖ ≤ 120 * A₀ * E1 := by
    have h1 : 4 * A₀ * x * Real.log (2 * T₀ + 5) ≤ 8 * A₀ * (x * Real.log (2 * T₀)) := by
      have := mul_le_mul_of_nonneg_left hlogT5 (by positivity : 0 ≤ 4 * A₀ * x)
      linarith only [this]
    have h2 : 8 * A₀ * (x * Real.log (2 * T₀)) ≤ 120 * A₀ * E1 := by
      have := mul_le_mul_of_nonneg_left hxlogT (by positivity : 0 ≤ 8 * A₀)
      linarith only [this]
    exact hshift_bound.trans (h1.trans h2)
  have hV_comb :
      ‖VIntegral' (fun s => xPow x s * logDeriv completedRiemannZeta s) c T₁ T₂ -
        VIntegral' (fun s => xPow x s * logDeriv completedRiemannZeta s) (1 - c) T₁ T₂ +
        (((T₂ - T₁ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ)‖ ≤
      900000 * E1 + 40000 * E2 + 400 * E3 := by
    have hV1 : x * Real.log (2 * x) * Real.log (Real.log (3 * x)) ≤ E1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2x hxpos.le) hll_pos.le
    have hV2 : Real.log x * min (T₂ - T₁) (x / distNearestPrimePow x) ≤ 2 * E2 := by
      have := mul_le_mul_of_nonneg_left hmin1 hlogx_pos.le; linarith only [this]
    have hV3 : x * Real.log T₂ ≤ 30 * E1 := by
      have := mul_le_mul_of_nonneg_left hlogT₂ hxpos.le; linarith only [this, hxlogT]
    have hV4 : Real.log T₂ * min (T₂ - T₁) (1 / Real.log x) ≤ 4 * E3 := by
      have hm := mul_le_mul hlogT₂ hmin2 (le_min (by linarith) (div_nonneg zero_le_one hlogx_pos.le)) (by linarith)
      linarith only [hm]
    have hV5 : 2 + Real.log x ≤ 30 * E1 := by
      have : 2 + Real.log x ≤ x * (2 + Real.log x) := by nlinarith only [hx, hlogx_pos]
      linarith only [this, h2logx_E1]
    exact hV.trans (by linarith only [hV1, hV2, hV3, hV4, hV5, h2logx_E1, hE1_pos])
  have hM_comb : ‖((T₀ / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ) -
      (((T₂ - T₁ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ)‖ ≤ 30 * E1 := by
    have : Real.log x ≤ x * (2 + Real.log x) := by nlinarith only [hx, hlogx_pos]
    linarith only [hmain_adj, this, h2logx_E1]
  have hfinal_sum : 120 * A₀ * E1 + Ch * E1 + (900000 * E1 + 40000 * E2 + 400 * E3) + 30 * E1 ≤
      (1000000 + Ch + 200 * A₀) * (E1 + E2 + E3) := by
    nlinarith only [hCh_pos, hA₀_ge, hE1_pos, hE2_nn, hE3_nn]
  exact htri.trans (by linarith only [hS_comb, hH_comb, hV_comb, hM_comb, hfinal_sum])

/-! ## 4. Specializations (`distNearestNat`, `x = k ∈ ℕ`, `x = m / n`) -/

/-- Landau–Gonek with `distNearestNat x` in place of `distNearestPrimePow x`. -/
theorem landau_gonek_explicit_formula_natDist :
    ∃ C : ℝ, 0 < C ∧ ∀ (x T₀ : ℝ), 1 < x → 10 ≤ T₀ →
      ‖zeroSum T₀ (2 * T₀) (xPow x) + ((T₀ / (2 * Real.pi) : ℝ) : ℂ) * (vonMangoldtReal x : ℂ)‖ ≤
        C * (x * Real.log (2 * x * T₀) * Real.log (Real.log (3 * x)) +
          Real.log x * min T₀ (x / distNearestNat x) +
          Real.log (2 * T₀) * min T₀ (1 / Real.log x)) := by
  obtain ⟨C, hC, h⟩ := landau_gonek_explicit_formula
  refine ⟨C, hC, fun x T₀ hx hT₀ => (h x T₀ hx hT₀).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hdiv : x / distNearestPrimePow x ≤ x / distNearestNat x :=
    div_le_div_of_nonneg_left (by linarith) (distNearestNat_pos x) (distNearestNat_le_distNearestPrimePow x)
  have hmin : min T₀ (x / distNearestPrimePow x) ≤ min T₀ (x / distNearestNat x) := min_le_min le_rfl hdiv
  have hlog : 0 ≤ Real.log x := (Real.log_pos hx).le
  nlinarith

/-- Integer specialization `x = k ∈ ℕ_{\ge 2}`: `distNearestPrimePow k ≥ 1` and `log k ≥ log 2`,
so the entire error collapses to `O(k log(2 k T₀) log log(3 k))`. -/
theorem landau_gonek_nat :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (T₀ : ℝ), 2 ≤ k → 10 ≤ T₀ →
      ‖zeroSum T₀ (2 * T₀) (fun ρ => (k : ℂ) ^ ρ) +
        ((T₀ / (2 * Real.pi) : ℝ) : ℂ) * (Λ k : ℂ)‖ ≤
        C * ((k : ℝ) * Real.log (2 * (k : ℝ) * T₀) * Real.log (Real.log (3 * (k : ℝ)))) := by
  obtain ⟨C, hC, h⟩ := landau_gonek_explicit_formula_natDist
  refine ⟨100 * C, by positivity, fun k T₀ hk hT₀ => ?_⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) < (k : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hpow : (fun ρ : ℂ => (k : ℂ) ^ ρ) = xPow (k : ℝ) := by
    funext ρ; unfold xPow
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
      Complex.ofReal_log hkpos.le, Complex.ofReal_natCast, mul_comm]
  rw [hpow, ← vonMangoldtReal_natCast k]
  have hbd := h (k : ℝ) T₀ hk1 hT₀
  have hdist1 : (1 : ℝ) ≤ distNearestNat (k : ℝ) := by
    apply le_csInf
    · exact ⟨|(k : ℝ) - ((k + 1 : ℕ) : ℝ)|, k + 1, by push_cast; linarith, rfl⟩
    · rintro d ⟨n, hne, rfl⟩
      have hne' : n ≠ k := fun h => hne (by rw [h])
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · have : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonpos (by linarith)]; linarith
  have hll : (1 / 15 : ℝ) ≤ Real.log (Real.log (3 * (k : ℝ))) := one_div_fifteen_le_log_log_three_mul hk1.le
  set E1 := (k : ℝ) * Real.log (2 * (k : ℝ) * T₀) * Real.log (Real.log (3 * (k : ℝ)))
  have hlog2kT₀_pos : 0 < Real.log (2 * (k : ℝ) * T₀) := Real.log_pos (by nlinarith)
  have hE1_pos : 0 < E1 := mul_pos (mul_pos hkpos hlog2kT₀_pos) (by linarith)
  have h2 : Real.log (k : ℝ) * min T₀ ((k : ℝ) / distNearestNat (k : ℝ)) ≤ 15 * E1 := by
    have hm : min T₀ ((k : ℝ) / distNearestNat (k : ℝ)) ≤ (k : ℝ) :=
      (min_le_right _ _).trans (div_le_self hkpos.le hdist1)
    have hlog : Real.log (k : ℝ) ≤ Real.log (2 * (k : ℝ) * T₀) :=
      Real.log_le_log hkpos (by nlinarith)
    have h1 : Real.log (k : ℝ) * min T₀ ((k : ℝ) / distNearestNat (k : ℝ)) ≤
        (k : ℝ) * Real.log (2 * (k : ℝ) * T₀) := by
      have := mul_le_mul hlog hm (le_min (by linarith) (div_nonneg hkpos.le (distNearestNat_pos _).le))
        hlog2kT₀_pos.le
      linarith
    have hll' : (1 / 15 : ℝ) * ((k : ℝ) * Real.log (2 * (k : ℝ) * T₀)) ≤ E1 := by
      simpa [E1, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left hll (mul_nonneg hkpos.le hlog2kT₀_pos.le)
    linarith
  have h3 : Real.log (2 * T₀) * min T₀ (1 / Real.log (k : ℝ)) ≤ 30 * E1 := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hk2)
    have hm : min T₀ (1 / Real.log (k : ℝ)) ≤ 2 :=
      (min_le_right _ _).trans ((one_div_le_one_div_of_le (by norm_num) hlog2).trans (by norm_num))
    have hlog : Real.log (2 * T₀) ≤ Real.log (2 * (k : ℝ) * T₀) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have h1 : Real.log (2 * T₀) * min T₀ (1 / Real.log (k : ℝ)) ≤
        (k : ℝ) * Real.log (2 * (k : ℝ) * T₀) := by
      have hnn : 0 ≤ Real.log (2 * T₀) := Real.log_nonneg (by linarith)
      have := mul_le_mul_of_nonneg_left hm hnn
      nlinarith
    have hll' : (1 / 15 : ℝ) * ((k : ℝ) * Real.log (2 * (k : ℝ) * T₀)) ≤ E1 := by
      simpa [E1, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left hll (mul_nonneg hkpos.le hlog2kT₀_pos.le)
    linarith
  nlinarith

/-- Rational specialization `x = m / n` (`1 ≤ n < m`) ready for `BFM` Thm. 3.1. -/
theorem landau_gonek_rat :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (T₀ : ℝ), 1 ≤ n → n < m → 10 ≤ T₀ →
      let x : ℝ := (m : ℝ) / (n : ℝ)
      ‖zeroSum T₀ (2 * T₀) (fun ρ => ((m : ℂ) / (n : ℂ)) ^ ρ) +
        ((T₀ / (2 * Real.pi) : ℝ) : ℂ) * ((if n ∣ m then Λ (m / n) else 0 : ℝ) : ℂ)‖ ≤
        C * (x * Real.log (2 * x * T₀) * Real.log (Real.log (3 * x)) +
          Real.log x * min T₀ (x / distNearestPrimePow x) +
          Real.log (2 * T₀) * min T₀ (1 / Real.log x)) := by
  obtain ⟨C, hC, h⟩ := landau_gonek_explicit_formula
  refine ⟨C, hC, fun m n T₀ hn hnm hT₀ => ?_⟩
  intro x
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx1 : 1 < x := (one_lt_div hn_pos).mpr (by exact_mod_cast hnm)
  have hpow : (fun ρ : ℂ => ((m : ℂ) / (n : ℂ)) ^ ρ) = xPow x := by
    funext ρ; unfold xPow
    have hcast : ((m : ℂ) / (n : ℂ)) = (x : ℂ) := by simp [x]
    rw [hcast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
      Complex.ofReal_log (by linarith), mul_comm]
  have hvm : vonMangoldtReal x = if n ∣ m then Λ (m / n) else 0 := by
    by_cases hdvd : n ∣ m
    · obtain ⟨k, rfl⟩ := hdvd
      have hx_eq : x = (k : ℝ) := by simp [x, mul_div_cancel_left₀ _ hn_pos.ne']
      rw [hx_eq, vonMangoldtReal_natCast, ite_eq_left_iff.mpr (fun h => absurd ⟨k, rfl⟩ h),
        Nat.mul_div_cancel_left k (by omega)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hdvd)]
      apply vonMangoldtReal_of_not_nat
      intro k hk
      apply hdvd
      refine ⟨k, ?_⟩
      have hmul : (m : ℝ) = (n : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hn_pos.ne').mp hk.symm; linarith
      exact_mod_cast hmul
  rw [hpow, ← hvm]
  exact h x T₀ hx1 hT₀

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `landau_gonek_nat` yields an unconditional positive constant. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (T₀ : ℝ), 2 ≤ k → 10 ≤ T₀ →
    ‖zeroSum T₀ (2 * T₀) (fun ρ => (k : ℂ) ^ ρ) +
      ((T₀ / (2 * Real.pi) : ℝ) : ℂ) * (Λ k : ℂ)‖ ≤
      C * ((k : ℝ) * Real.log (2 * (k : ℝ) * T₀) * Real.log (Real.log (3 * (k : ℝ)))) :=
  landau_gonek_nat

end HardGapBarrier1.LandauGonek
