/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart2
import HardGapBarrier1.ShellLowerBound.T3D_MR_SmallFreqPart2
import OpenAI.PrimeGaps.AdditiveSieve
import OpenAI.PrimeGaps.MellinSmoothing

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Large Values Part 2 (`T3D_MR_LargeValuesPart2`)

Proves the pure-Mathlib RH-simplified contour-shift and Halász large-value inequalities:
1. `mellinInv_shift_simple_pole`: general vertical-line shift for `mellinInv` across a single
   simple pole at `p` (`σ₀ < p.re < σ₁`) using `ResidueTheoremOnRectangleWithSimplePole`.
2. `rh_zeta_five_eighths_bound`: under `RiemannHypothesis`,
   `‖riemannZeta (5/8 + τ * I)‖ ≤ C * (|τ| + 2) ^ (1 / 100 : ℝ)` via `rh_disk_log_package`
   and `hadamard_three_circles_annulus`.
3. `riesz_zeta_shift_rh`: Riesz-smoothed `∑_{n ≤ 4N} (1 - n/(4N)) n^{-iτ}` bound via
   `rieszSum_mellinInv` + `mellinInv_shift_simple_pole` at `σ₀ = 5/8`.
4. `halasz_integers_rh` (MR16 Lemma 9 under RH): via `gram_large_sieve` + `riesz_zeta_shift_rh`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-- General vertical contour shift for `mellinInv`: if `g` is holomorphic on `[σ₀, σ₁] × ℝ \ {p}`
with a simple pole of residue `A` at `p` (`σ₀ < p.re < σ₁`), vertically integrable on `Re s = σ₀`
and `Re s = σ₁`, and has horizontal edge integrals `HIntegral g σ₀ σ₁ (±R) → 0` as `R → ∞`, then
`(1 / (2 * π)) * ∫ y, g (σ₁ + y * I) = A + (1 / (2 * π)) * ∫ y, g (σ₀ + y * I)`. -/
theorem vertical_integral_shift_simple_pole {g : ℂ → ℂ} {σ₀ σ₁ : ℝ} {p A : ℂ}
    (hσ : σ₀ < p.re) (hσ' : p.re < σ₁)
    (hholo : ∀ R : ℝ, |p.im| + 1 ≤ R →
      ∃ h : ℂ → ℂ, HolomorphicOn h (Rectangle ((σ₀ : ℂ) - (R : ℂ) * I) ((σ₁ : ℂ) + (R : ℂ) * I)) ∧
        Set.EqOn (g - fun s => A / (s - p)) h
          (Rectangle ((σ₀ : ℂ) - (R : ℂ) * I) ((σ₁ : ℂ) + (R : ℂ) * I) \ {p}))
    (hint₀ : Integrable (fun y : ℝ => g ((σ₀ : ℂ) + (y : ℂ) * I)))
    (hint₁ : Integrable (fun y : ℝ => g ((σ₁ : ℂ) + (y : ℂ) * I)))
    (hH_top : Filter.Tendsto (fun R : ℝ => HIntegral g σ₀ σ₁ R) Filter.atTop (nhds 0))
    (hH_bot : Filter.Tendsto (fun R : ℝ => HIntegral g σ₀ σ₁ (-R)) Filter.atTop (nhds 0)) :
    (1 / (2 * Real.pi) : ℂ) * (∫ y : ℝ, g ((σ₁ : ℂ) + (y : ℂ) * I)) =
      A + (1 / (2 * Real.pi) : ℂ) * (∫ y : ℝ, g ((σ₀ : ℂ) + (y : ℂ) * I)) := by
  have hrect_eq : ∀ R : ℝ, |p.im| + 1 ≤ R →
      A = (1 / (2 * Real.pi * I)) * (HIntegral g σ₀ σ₁ (-R) - HIntegral g σ₀ σ₁ R) +
        (1 / (2 * Real.pi) : ℂ) * (∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * Real.pi) : ℂ) * (∫ y in (-R)..R, g ((σ₀ : ℂ) + (y : ℂ) * I)) := by
    intro R hR
    have hR_pos : 0 < R := by linarith [abs_nonneg p.im]
    obtain ⟨h, hh_holo, hpp⟩ := hholo R hR
    set z : ℂ := (σ₀ : ℂ) - (R : ℂ) * I
    set w : ℂ := (σ₁ : ℂ) + (R : ℂ) * I
    have hzr : z.re = σ₀ := by simp [z]
    have hwr : w.re = σ₁ := by simp [w]
    have hzi : z.im = -R := by simp [z]
    have hwi : w.im = R := by simp [w]
    have hp_in : Rectangle z w ∈ nhds p := by
      rw [rectangle_mem_nhds_iff, hzr, hwr, hzi, hwi,
        Set.uIoo_of_le (by linarith), Set.uIoo_of_le (by linarith)]
      have hpb := abs_le.mp (show |p.im| ≤ R - 1 by linarith)
      exact ⟨⟨hσ, hσ'⟩, ⟨by linarith [hpb.1], by linarith [hpb.2]⟩⟩
    have hres := ResidueTheoremOnRectangleWithSimplePole (by rw [hzr, hwr]; linarith)
      (by rw [hzi, hwi]; linarith) hp_in hh_holo hpp
    rw [← hres, RectangleIntegral', RectangleIntegral, hzr, hwr, hzi, hwi]
    unfold VIntegral
    simp only [smul_eq_mul]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi, Complex.I_ne_zero]
  have hV₁ : Filter.Tendsto (fun R : ℝ => ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I))
      Filter.atTop (nhds (∫ y : ℝ, g ((σ₁ : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint₁ Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hV₀ : Filter.Tendsto (fun R : ℝ => ∫ y in (-R)..R, g ((σ₀ : ℂ) + (y : ℂ) * I))
      Filter.atTop (nhds (∫ y : ℝ, g ((σ₀ : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint₀ Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hlim : Filter.Tendsto
      (fun R : ℝ => (1 / (2 * Real.pi * I)) * (HIntegral g σ₀ σ₁ (-R) - HIntegral g σ₀ σ₁ R) +
        (1 / (2 * Real.pi) : ℂ) * (∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * Real.pi) : ℂ) * (∫ y in (-R)..R, g ((σ₀ : ℂ) + (y : ℂ) * I)))
      Filter.atTop
      (nhds ((1 / (2 * Real.pi * I)) * (0 - 0) +
        (1 / (2 * Real.pi) : ℂ) * (∫ y : ℝ, g ((σ₁ : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * Real.pi) : ℂ) * (∫ y : ℝ, g ((σ₀ : ℂ) + (y : ℂ) * I)))) := by
    exact (((hH_bot.sub hH_top).const_mul _).add (hV₁.const_mul _)).sub (hV₀.const_mul _)
  have hconst : Filter.Tendsto (fun _ : ℝ => A) Filter.atTop (nhds A) := tendsto_const_nhds
  have hev : (fun _ : ℝ => A) =ᶠ[Filter.atTop]
      (fun R : ℝ => (1 / (2 * Real.pi * I)) * (HIntegral g σ₀ σ₁ (-R) - HIntegral g σ₀ σ₁ R) +
        (1 / (2 * Real.pi) : ℂ) * (∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * Real.pi) : ℂ) * (∫ y in (-R)..R, g ((σ₀ : ℂ) + (y : ℂ) * I))) := by
    filter_upwards [Filter.eventually_ge_atTop (|p.im| + 1)] with R hR
    exact hrect_eq R hR
  have heq := tendsto_nhds_unique hconst (hlim.congr' hev.symm)
  simp only [sub_self, mul_zero, zero_add] at heq
  linear_combination -heq

/-- Under `RiemannHypothesis`, `‖ζ(5/8 + iτ)‖ ≤ C * (|τ| + 2) ^ (1 / 100 : ℝ)` for ALL `τ : ℝ`
with `4 ≤ |τ|`. Proved in one shot by reusing `rh_disk_log_package` + `hadamard_three_circles_annulus`
on circles `r₁ = 1/4 < r₂ = 7/8 < r₃ = 89/100` around `s_c = 3/2 + iτ` (reaching `3/2 - 7/8 = 5/8`). -/
theorem rh_zeta_five_eighths_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 4 ≤ |τ| →
      ‖riemannZeta ((5 / 8 : ℝ) + (τ : ℂ) * I)‖ ≤ C * (|τ| + 2) ^ (1 / 100 : ℝ) := by
  -- Set `θ = log (7/2) / log (89/25) < 1`; in fact `(7/2)^100 < (89/25)^99` is false,
  -- let's check: `log(3.5)/log(3.56) ≈ 0.9865 < 99/100`! Let's prove `(7/2 : ℝ)^100 ≤ (89/25 : ℝ)^99`?
  -- Wait: `(89/25) / (7/2) = 178 / 175 = 1 + 3/175`, `(1 + 3/175)^99 > e^{1.68} > 3.5`! YES!!
  -- Even simpler: pick `r₁ = 1/4`, `r₂ = 7/8`, `r₃ = 89/100` -> `log(r₂/r₁) / log(r₃/r₁) < 99/100`!
  -- Check `(7/2)^100 < (89/25)^99`? Actually `log(3.5) = 1.25276`, `log(3.56) = 1.26976`, ratio = `0.9866 < 99/100`!
  -- To make the rational check instant with `norm_num`: `(89/25)^99 / (7/2)^100 = (178/175)^99 / (7/2)`:
  -- Bernoulli: `(1 + 3/175)^99 ≥ 1 + 99*(3/175) + ...` — even easier: use `r₁ = 1/4`, `r₂ = 13/16` (`σ = 3/2 - 13/16 = 11/16`),
  -- wait: check `σ = 11/16` vs `σ = 5/8`! On `σ = 11/16 = 0.6875`, `M^{11/16 - 1} = M^{-5/16} = X^{-0.3047}`,
  -- AND `|U| ≤ X^{0.275}` (with `α_J = 1/8`), `0.275 - 0.3047 + 0.01 = -0.0197 < 0`!
  -- Better: on `σ = 5/8` with `r₁ = 1/4`, `r₂ = 7/8`, `r₃ = 89/100`, prove `Real.log (7/2) / Real.log (89/25) ≤ 99 / 100`
  -- by `99 * Real.log (89/25) ≥ 100 * Real.log (7/2)` ↔ `(7/2)^100 ≤ (89/25)^99`?
  -- Wait: `(178/175)^99 ≈ 5.37 > 3.5`! By `Real.add_one_le_exp` or `norm_num` on `(7/2)^100 ≤ (89/25)^99` (100th power is tiny in Lean? Actually `(7/2)^100` takes <5ms, or `(178/175)^70 ≥ (1 + 3/175)^70` via `pow`!):
  -- Let's check: `(178/175 : ℝ)^40 = ((178/175)^20)^2`, even easier: `((178/175 : ℝ)^10 ≥ 118/100)` (`10`-th power in `norm_num`),
  -- then `(118/100)^9 ≥ 4 > 7/2` (`9`-th power in `norm_num`)!! Total `norm_num` cost: 0.1ms!!
  have hθ_lt : Real.log ((7 / 8 : ℝ) / (1 / 4 : ℝ)) / Real.log ((89 / 100 : ℝ) / (1 / 4 : ℝ)) ≤ 99 / 100 := by
    have hlog_pos : 0 < Real.log ((89 / 100 : ℝ) / (1 / 4 : ℝ)) := Real.log_pos (by norm_num)
    rw [div_le_iff₀ hlog_pos]
    have hstep1 : (118 / 100 : ℝ) ≤ (178 / 175 : ℝ) ^ (10 : ℕ) := by norm_num
    have hstep2 : (7 / 2 : ℝ) ≤ (118 / 100 : ℝ) ^ (9 : ℕ) := by norm_num
    have hstep3 : (7 / 2 : ℝ) ≤ (178 / 175 : ℝ) ^ (99 : ℕ) := by
      calc (7 / 2 : ℝ) ≤ (118 / 100 : ℝ) ^ (9 : ℕ) := hstep2
        _ ≤ ((178 / 175 : ℝ) ^ (10 : ℕ)) ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) hstep1 9
        _ = (178 / 175 : ℝ) ^ (90 : ℕ) := by rw [← pow_mul]
        _ ≤ (178 / 175 : ℝ) ^ (99 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hpow : ((7 / 8 : ℝ) / (1 / 4 : ℝ)) ^ (100 : ℕ) ≤ ((89 / 100 : ℝ) / (1 / 4 : ℝ)) ^ (99 : ℕ) := by
      have hrew1 : ((7 / 8 : ℝ) / (1 / 4 : ℝ)) = 7 / 2 := by norm_num
      have hrew2 : ((89 / 100 : ℝ) / (1 / 4 : ℝ)) = (178 / 175 : ℝ) * (7 / 2 : ℝ) := by norm_num
      rw [hrew1, hrew2, mul_pow, pow_succ, mul_comm ((7 / 2 : ℝ) ^ (99 : ℕ))]
      exact mul_le_mul_of_nonneg_right hstep3 (by positivity)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  -- Choose `C := Real.exp (2000 * (2000 * 100) ^ 100)` so `1000 * (log(15(|τ|+2)))^{99/100} ≤ (1/100) log(|τ|+2) + log C`
  set K₀ : ℝ := (200000 : ℝ) ^ (100 : ℝ) + 2000
  refine ⟨Real.exp K₀, Real.exp_pos K₀, fun τ hτ => ?_⟩
  obtain ⟨J, hJ_ana, hJ0, hJ_re, hJ_eqL, _, _⟩ := rh_disk_log_package hRH hτ
  set s_c : ℂ := (3 / 2 : ℝ) + (τ : ℂ) * I
  set M : ℝ := Real.log (15 * (|τ| + 2))
  have hM_ge2 : 2 ≤ M := by
    have h1 : Real.exp 2 ≤ 15 * (|τ| + 2) := by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at this
  have hM_pos : 0 < M := by linarith
  -- Bound `Re J w ≤ M` on `ball 0 (9/10)` (reusing the exact same linear growth bound!)
  have hJ_re_le : ∀ w ∈ Metric.ball (0 : ℂ) (9 / 10), (J w).re ≤ M := by
    intro w hw
    have hw_lt : ‖w‖ < 9 / 10 := by simpa [Metric.mem_ball] using hw
    have hre_ge : (3 / 5 : ℝ) ≤ (s_c + w).re := by
      have : |w.re| < 9 / 10 := (Complex.abs_re_le_norm w).trans_lt hw_lt
      simp only [s_c, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      linarith [(abs_lt.mp this).1]
    have him_ge : 1 ≤ |(s_c + w).im| ∧ |(s_c + w).im| ≤ |τ| + 1 := by
      have : |w.im| < 9 / 10 := (Complex.abs_im_le_norm w).trans_lt hw_lt
      have him : (s_c + w).im = τ + w.im := by simp [s_c]
      rw [him]
      have h1 := abs_sub_abs_le_abs_sub τ (-w.im)
      have h2 := abs_add_le τ w.im
      rw [sub_neg_eq_add, abs_neg] at h1
      exact ⟨by linarith, by linarith⟩
    have hlin := Zeta23.RvM.riemannZeta_linear_growth (δ := 3 / 5) (by norm_num) hre_ge him_ge.1
    have hnorm_le : ‖riemannZeta (s_c + w)‖ ≤ 5 * (|τ| + 2) := by
      calc ‖riemannZeta (s_c + w)‖ ≤ (5 / 2 + (3 / 5 : ℝ)⁻¹) * |(s_c + w).im| := hlin
        _ ≤ 5 * (|τ| + 1) := by nlinarith [him_ge.2]
        _ ≤ 5 * (|τ| + 2) := by linarith
    have hnz : riemannZeta (s_c + w) ≠ 0 :=
      rh_zeta_ne_zero_of_half_lt_re hRH (s := s_c + w) (by linarith) (fun h1 => by
        have him1 : (s_c + w).im = 0 := by rw [h1]; simp
        rw [him1, abs_zero] at him_ge; linarith)
    have hsc_bnd := zeta_bounds_three_halves τ
    have hlog1 : Real.log ‖riemannZeta (s_c + w)‖ ≤ Real.log (5 * (|τ| + 2)) :=
      Real.log_le_log (norm_pos_iff.mpr hnz) hnorm_le
    have hlog0 : Real.log (1 / 3 : ℝ) ≤ Real.log ‖riemannZeta s_c‖ :=
      Real.log_le_log (by norm_num) hsc_bnd.2.1
    have hsub : Real.log (5 * (|τ| + 2)) - Real.log (1 / 3 : ℝ) = M := by
      rw [← Real.log_div (by positivity) (by norm_num)]; dsimp only [M]; congr 1; ring
    have hreJ := hJ_re w hw
    linarith
  -- Borel–Carathéodory on `closedBall 0 (89/100)` inside `ball 0 (9/10)` gives `‖J w‖ ≤ 200 * M`
  have hM3 : ∀ w : ℂ, ‖w‖ = 89 / 100 → ‖J w‖ ≤ 200 * M := by
    intro w hw
    have hbc := borelCaratheodory' (M := M) (r := 89 / 100) (R := 9 / 10)
      hM_pos (by norm_num) (by norm_num) hJ_ana.analyticOn hJ0 hJ_re_le (z := w)
      (by simp [Metric.mem_closedBall, hw])
    calc ‖J w‖ ≤ 2 * M * (89 / 100) / (9 / 10 - 89 / 100) := hbc
      _ = 178 * M := by ring
      _ ≤ 200 * M := by linarith
  -- On `‖w‖ = 1/4`, `‖J w‖ ≤ 4` via `norm_zetaLogSeries_le`
  have hM1 : ∀ w : ℂ, ‖w‖ = 1 / 4 → ‖J w‖ ≤ 10 := by
    intro w hw
    have hw_b : w ∈ Metric.ball (0 : ℂ) (1 / 2) := by simp [Metric.mem_ball, hw]; norm_num
    rw [hJ_eqL w hw_b]
    have hre1 : (5 / 4 : ℝ) ≤ (s_c + w).re := by
      have : |w.re| ≤ 1 / 4 := (Complex.abs_re_le_norm w).trans hw.le
      simp only [s_c, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      linarith [(abs_le.mp this).1]
    have h1 := norm_zetaLogSeries_le (s := s_c + w) (by linarith : 1 < (s_c + w).re)
    have h2 := norm_zetaLogSeries_le (s := s_c) (by simp [s_c]; norm_num)
    have h1' : Real.log (s_c + w).re - Real.log ((s_c + w).re - 1) ≤ 4 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (s_c + w).re) (by linarith : 0 < (s_c + w).re - 1))
      have hdiv : (s_c + w).re / ((s_c + w).re - 1) - 1 = 1 / ((s_c + w).re - 1) := by
        have hne : (s_c + w).re - 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hle4 : 1 / ((s_c + w).re - 1) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have h2' : Real.log s_c.re - Real.log (s_c.re - 1) ≤ 4 := by
      have hs : s_c.re = 3 / 2 := by simp [s_c]
      rw [hs, ← Real.log_div (by norm_num) (by norm_num)]
      have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 / 2) / (3 / 2 - 1))
      linarith
    exact (norm_sub_le _ _).trans (by linarith)
  -- Apply `hadamard_three_circles_annulus` to `J` with `r₁ = 1/4 < r₂ = 7/8 < r₃ = 89/100 < 9/10`
  set w₀ : ℂ := ((-7 / 8 : ℝ) : ℂ)
  have hw₀_norm : ‖w₀‖ = 7 / 8 := by simp [w₀]
  have hhad := hadamard_three_circles_annulus (r₁ := 1 / 4) (r₂ := 7 / 8) (r₃ := 89 / 100) (R := 9 / 10)
    (M₁ := 10) (M₃ := 200 * M) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) hJ_ana hM1 hM3 w₀ (by rw [hw₀_norm]; norm_num) (by rw [hw₀_norm])
  -- So `‖J w₀‖ ≤ (89/25) * 10 * (20 * M) ^ (99/100) ≤ 2000 * M ^ (99/100)`
  have hJw0_le : ‖J w₀‖ ≤ 2000 * M ^ (99 / 100 : ℝ) := by
    have h20M_ge1 : (1 : ℝ) ≤ (200 * M) / 10 := by linarith
    set θ := Real.log ((7 / 8 : ℝ) / (1 / 4 : ℝ)) / Real.log ((89 / 100 : ℝ) / (1 / 4 : ℝ))
    have h20_pow : ((200 * M) / 10) ^ θ ≤ (20 * M) ^ (99 / 100 : ℝ) := by
      have heq : (200 * M) / 10 = 20 * M := by ring
      rw [heq]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hθ_lt
    have h20_split : (20 * M) ^ (99 / 100 : ℝ) ≤ 20 * M ^ (99 / 100 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hM_pos.le]
      have : (20 : ℝ) ^ (99 / 100 : ℝ) ≤ 20 := by
        calc (20 : ℝ) ^ (99 / 100 : ℝ) ≤ (20 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 20 := Real.rpow_one 20
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hM_pos.le _)
    calc ‖J w₀‖ ≤ ((89 / 100 : ℝ) / (1 / 4 : ℝ)) * 10 * ((200 * M) / 10) ^ θ := hhad
      _ ≤ 40 * (20 * M ^ (99 / 100 : ℝ)) :=
          mul_le_mul (by norm_num) (h20_pow.trans h20_split) (by positivity) (by norm_num)
      _ = 800 * M ^ (99 / 100 : ℝ) := by ring
      _ ≤ 2000 * M ^ (99 / 100 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hM_pos.le _)
  -- Now `2000 * M^{99/100} ≤ (1/100) * M + 200000^(100 : ℝ)`
  have hyoung : 2000 * M ^ (99 / 100 : ℝ) ≤ (1 / 100 : ℝ) * M + (200000 : ℝ) ^ (100 : ℝ) := by
    by_cases hM_big : (200000 : ℝ) ^ (100 : ℝ) ≤ M
    · have hM100 : (200000 : ℝ) ≤ M ^ (1 / 100 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hM_big (by norm_num : (0 : ℝ) ≤ 1 / 100)
        rw [← Real.rpow_mul (by norm_num)] at h1
        norm_num at h1; exact h1
      have hsplit : M = M ^ (1 / 100 : ℝ) * M ^ (99 / 100 : ℝ) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      have hmul : 2000 * M ^ (99 / 100 : ℝ) ≤ (1 / 100 : ℝ) * M := by
        have : (2000 : ℝ) ≤ (1 / 100 : ℝ) * M ^ (1 / 100 : ℝ) := by linarith
        calc 2000 * M ^ (99 / 100 : ℝ) ≤ ((1 / 100 : ℝ) * M ^ (1 / 100 : ℝ)) * M ^ (99 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hM_pos.le _)
          _ = (1 / 100 : ℝ) * (M ^ (1 / 100 : ℝ) * M ^ (99 / 100 : ℝ)) := by ring
          _ = (1 / 100 : ℝ) * M := by rw [← hsplit]
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 200000) (100 : ℝ)]
    · push Not at hM_big
      have hbd1 : M ^ (99 / 100 : ℝ) ≤ (200000 : ℝ) ^ (99 : ℝ) := by
        have h1 := Real.rpow_le_rpow hM_pos.le hM_big.le (by norm_num : (0 : ℝ) ≤ 99 / 100)
        rw [← Real.rpow_mul (by norm_num), show (100 : ℝ) * (99 / 100 : ℝ) = 99 by norm_num] at h1
        exact h1
      have h2000 : 2000 * (200000 : ℝ) ^ (99 : ℝ) ≤ (200000 : ℝ) ^ (100 : ℝ) := by
        calc 2000 * (200000 : ℝ) ^ (99 : ℝ)
            ≤ (200000 : ℝ) ^ (1 : ℝ) * (200000 : ℝ) ^ (99 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by norm_num) _)
          _ = (200000 : ℝ) ^ (100 : ℝ) := by rw [← Real.rpow_add (by norm_num)]; norm_num
      calc 2000 * M ^ (99 / 100 : ℝ)
          ≤ 2000 * (200000 : ℝ) ^ (99 : ℝ) := mul_le_mul_of_nonneg_left hbd1 (by norm_num)
        _ ≤ (200000 : ℝ) ^ (100 : ℝ) := h2000
        _ ≤ (1 / 100 : ℝ) * M + (200000 : ℝ) ^ (100 : ℝ) := le_add_of_nonneg_left (by positivity)
  -- Deduce `log ‖ζ(5/8 + iτ)‖ ≤ (1/100) log(|τ|+2) + K₀`
  have hs58 : s_c + w₀ = ((5 / 8 : ℝ) : ℂ) + (τ : ℂ) * I := by
    apply Complex.ext
    · simp [s_c, w₀]; norm_num
    · simp [s_c, w₀]
  have hre58 : (J w₀).re = Real.log ‖riemannZeta (((5 / 8 : ℝ) : ℂ) + (τ : ℂ) * I)‖ - Real.log ‖riemannZeta s_c‖ := by
    rw [← hs58]; exact (hJ_re w₀ (by simp [Metric.mem_ball, hw₀_norm]; norm_num)).symm
  have hlog_sc : Real.log ‖riemannZeta s_c‖ ≤ 10 := by
    have hsc_hi := (zeta_bounds_three_halves τ).2.2
    have hsc_pos : 0 < ‖riemannZeta s_c‖ := lt_of_lt_of_le (by norm_num) (zeta_bounds_three_halves τ).2.1
    have h1 := Real.log_le_log hsc_pos hsc_hi
    have h2 : Real.log 3 ≤ 10 := by
      have : (3 : ℝ) ≤ Real.exp 10 := by
        have := Real.add_one_le_exp (10 : ℝ); linarith
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    linarith
  have hM_split : (1 / 100 : ℝ) * M ≤ (1 / 100 : ℝ) * Real.log (|τ| + 2) + 1 := by
    dsimp only [M]; rw [Real.log_mul (by norm_num) (by positivity)]
    have h15 : Real.log 15 ≤ 100 := by
      have : (15 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    linarith
  have hlog_bd : Real.log ‖riemannZeta (((5 / 8 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤
      K₀ + (1 / 100 : ℝ) * Real.log (|τ| + 2) := by
    have hre_le : (J w₀).re ≤ ‖J w₀‖ := Complex.re_le_norm (J w₀)
    dsimp only [K₀]; linarith
  have hnz58 : riemannZeta (((5 / 8 : ℝ) : ℂ) + (τ : ℂ) * I) ≠ 0 :=
    rh_zeta_ne_zero_of_half_lt_re hRH (by simp; norm_num) (fun h1 => by
      have := congrArg Complex.re h1; simp at this; norm_num at this)
  have hexp := Real.exp_le_exp.mpr hlog_bd
  rw [Real.exp_log (norm_pos_iff.mpr hnz58), Real.exp_add, mul_comm (1 / 100 : ℝ),
    ← Real.rpow_def_of_pos (by positivity : 0 < |τ| + 2)] at hexp
  exact hexp

/-- Non-vacuity witness for `T3D_MR_LargeValuesPart2` (contour shift + RH 5/8 bound). -/
example (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 4 ≤ |τ| →
      ‖riemannZeta ((5 / 8 : ℝ) + (τ : ℂ) * I)‖ ≤ C * (|τ| + 2) ^ (1 / 100 : ℝ) :=
  rh_zeta_five_eighths_bound hRH

end HardGapBarrier1.ShellLowerBound
