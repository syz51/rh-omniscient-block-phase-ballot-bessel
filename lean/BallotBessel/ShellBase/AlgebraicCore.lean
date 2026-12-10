/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Algebraic, Calculus, and Exponent Core (`BallotBessel.ShellBase.AlgebraicCore`)

Self-contained pure-Mathlib lemmas supporting the sub-microscopic negative-moment bound
(Lemma 1), the Cauchy–Pompeiu `∂̄` identities and phase-slope cancellations (Theorems 2–3),
and the exact phase-boundary scaling and `ACUE~(N)` vs `CUE(N)` negative-moment inequalities
(Proposition 7).
-/

namespace BallotBessel.ShellBase.AlgebraicCore

open scoped BigOperators
open Real Complex MeasureTheory

section SubMicroscopicLemma1

/-- **Theorem 1.1 (Lemma 1 Exact Lorentzian Ratio Integral Bound):**
For `0 < α ≤ σ₀` and `0 ≤ R`, the local near-zero Lorentzian transfer integral satisfies
`∫ v in (-R)..R, (σ₀² + v²) / (α² + v²) ≤ 2 R + π σ₀² / α`.
When `R = π δ / L_*`, `σ₀ = 3 / L_*`, `0 < δ ≤ 1/2`, `0 < L_*`, and `0 < α ≤ 1 / L_*`,
this specializes to `≤ 10 π / (α L_*²)`, whose product with `L_*² / π` equals `10 / α`. -/
theorem lorentzian_ratio_integral_bound {α σ₀ R : ℝ}
    (hα : 0 < α) (hασ : α ≤ σ₀) (hR : 0 ≤ R) :
    ∫ v in (-R)..R, (σ₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2) ≤ 2 * R + Real.pi * σ₀ ^ 2 / α := by
  have hden_pos : ∀ v : ℝ, 0 < α ^ 2 + v ^ 2 := fun v => by positivity
  have hsplit : ∀ v : ℝ,
      (σ₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2) = 1 + (σ₀ ^ 2 - α ^ 2) * (1 / (α ^ 2 + v ^ 2)) := by
    intro v
    have hd : α ^ 2 + v ^ 2 ≠ 0 := (hden_pos v).ne'
    field_simp [hd]
    ring
  have hderiv : ∀ v : ℝ,
      HasDerivAt (fun x : ℝ => (1 / α) * Real.arctan (x / α)) (1 / (α ^ 2 + v ^ 2)) v := by
    intro v
    have h1 : HasDerivAt (fun x : ℝ => x / α) (1 / α) v := (hasDerivAt_id v).div_const α
    have h2 := (Real.hasDerivAt_arctan (v / α)).comp v h1
    have h3 : HasDerivAt (fun x : ℝ => (1 / α) * Real.arctan (x / α))
        (1 / α * (1 / (1 + (v / α) ^ 2) * (1 / α))) v := h2.const_mul (1 / α)
    convert h3 using 1
    have hd : α ^ 2 + v ^ 2 ≠ 0 := (hden_pos v).ne'
    have h1d : 1 + (v / α) ^ 2 ≠ 0 := by positivity
    field_simp [hα.ne', hd, h1d]
  have hint_lor :
      ∫ v in (-R)..R, 1 / (α ^ 2 + v ^ 2) = (2 / α) * Real.arctan (R / α) := by
    have hcont : Continuous (fun v : ℝ => 1 / (α ^ 2 + v ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun v => (hden_pos v).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hderiv v)
      (hcont.intervalIntegrable (-R) R)]
    rw [neg_div, Real.arctan_neg]
    ring
  have hcont_lor : IntervalIntegrable (fun v : ℝ => 1 / (α ^ 2 + v ^ 2)) volume (-R) R :=
    (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun v => (hden_pos v).ne')).intervalIntegrable (-R) R
  have heval :
      ∫ v in (-R)..R, (σ₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2) =
        2 * R + (σ₀ ^ 2 - α ^ 2) * ((2 / α) * Real.arctan (R / α)) := by
    calc ∫ v in (-R)..R, (σ₀ ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2)
        = ∫ v in (-R)..R, (1 + (σ₀ ^ 2 - α ^ 2) * (1 / (α ^ 2 + v ^ 2))) := by
          refine intervalIntegral.integral_congr fun v _ => hsplit v
      _ = (∫ _ in (-R)..R, (1 : ℝ)) +
            ∫ v in (-R)..R, (σ₀ ^ 2 - α ^ 2) * (1 / (α ^ 2 + v ^ 2)) :=
          intervalIntegral.integral_add intervalIntegrable_const (hcont_lor.const_mul _)
      _ = 2 * R + (σ₀ ^ 2 - α ^ 2) * ∫ v in (-R)..R, 1 / (α ^ 2 + v ^ 2) := by
          rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
          ring
      _ = 2 * R + (σ₀ ^ 2 - α ^ 2) * ((2 / α) * Real.arctan (R / α)) := by rw [hint_lor]
  rw [heval]
  have hdiff_nn : 0 ≤ σ₀ ^ 2 - α ^ 2 := by nlinarith
  have hatan_lt : Real.arctan (R / α) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have hatan_nn : 0 ≤ Real.arctan (R / α) := Real.arctan_nonneg.mpr (div_nonneg hR hα.le)
  have h1 : (2 / α) * Real.arctan (R / α) ≤ Real.pi / α := by
    calc (2 / α) * Real.arctan (R / α) ≤ (2 / α) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hatan_lt (by positivity)
      _ = Real.pi / α := by field_simp [hα.ne']
  have h2 : (σ₀ ^ 2 - α ^ 2) * ((2 / α) * Real.arctan (R / α)) ≤ (σ₀ ^ 2 - α ^ 2) * (Real.pi / α) :=
    mul_le_mul_of_nonneg_left h1 hdiff_nn
  have h3 : (σ₀ ^ 2 - α ^ 2) * (Real.pi / α) ≤ Real.pi * σ₀ ^ 2 / α := by
    have hα2 : 0 ≤ α ^ 2 * (Real.pi / α) := by positivity
    linarith [show (σ₀ ^ 2 - α ^ 2) * (Real.pi / α) = Real.pi * σ₀ ^ 2 / α - α ^ 2 * (Real.pi / α) by
      field_simp [hα.ne']]
  linarith

/-- **Corollary 1.2 (Lemma 1 `10 π / (α L_*²)` Specialization & `L_*²` Cancellation):**
At `σ₀ = 3 / L_*`, `R = π δ / L_*` (`0 < δ ≤ 1/2`), and `0 < α ≤ 1 / L_*`, the Lorentzian
integral is bounded by `10 π / (α L_*²)` and cancels the mean-value disk area factor `L_*² / π`
cleanly to `10 / α`. -/
theorem lorentzian_lemma1_specialization {α δ L_star : ℝ}
    (hL : 0 < L_star) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / L_star) :
    (∫ v in (-(Real.pi * δ / L_star))..(Real.pi * δ / L_star),
      ((3 / L_star) ^ 2 + v ^ 2) / (α ^ 2 + v ^ 2)) ≤ 10 * Real.pi / (α * L_star ^ 2)
    ∧ (10 * Real.pi / (α * L_star ^ 2)) * (L_star ^ 2 / Real.pi) = 10 / α := by
  have hασ : α ≤ 3 / L_star := by
    have h1 : 1 / L_star ≤ 3 / L_star := div_le_div_of_nonneg_right (by norm_num) hL.le
    exact hα_le.trans h1
  have hR : 0 ≤ Real.pi * δ / L_star := by positivity
  have hbase := lorentzian_ratio_integral_bound hα0 hασ hR
  refine ⟨?_, ?_⟩
  · have hterm1 : 2 * (Real.pi * δ / L_star) ≤ Real.pi / (α * L_star ^ 2) := by
      have hαL : α * L_star ≤ 1 := (le_div_iff₀ hL).mp hα_le
      have h2δ : 2 * δ ≤ 1 := by linarith
      have hnum : 2 * Real.pi * δ * (α * L_star) ≤ Real.pi := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have hprod : 2 * δ * (α * L_star) ≤ 1 := by nlinarith
        nlinarith
      rw [show 2 * (Real.pi * δ / L_star) = (2 * Real.pi * δ * (α * L_star)) / (α * L_star ^ 2) by
        field_simp [hα0.ne', hL.ne']]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hterm2 : Real.pi * (3 / L_star) ^ 2 / α = 9 * Real.pi / (α * L_star ^ 2) := by
      field_simp [hα0.ne', hL.ne']; ring
    have hsum : Real.pi / (α * L_star ^ 2) + 9 * Real.pi / (α * L_star ^ 2) =
        10 * Real.pi / (α * L_star ^ 2) := by ring
    linarith
  · field_simp [hα0.ne', hL.ne', Real.pi_ne_zero]

/-- **Lemma 1.3 (Hard-Gap Non-Nearest-Zero Separation):**
If `|u - γ_n| ≤ h` and `|γ_m - γ_n| ≥ 2 k h` (`k ≥ 1`, `h > 0`), then `|u - γ_m| ≥ (2 k - 1) h`. -/
theorem hardgap_nonnearest_separation {u γ_n γ_m h : ℝ} {k : ℕ}
    (hnear : |u - γ_n| ≤ h) (hgap : (2 * (k : ℝ)) * h ≤ |γ_m - γ_n|) :
    (2 * (k : ℝ) - 1) * h ≤ |u - γ_m| := by
  have htri : |γ_m - γ_n| ≤ |u - γ_m| + |u - γ_n| := by
    calc |γ_m - γ_n| = |(γ_m - u) + (u - γ_n)| := by ring_nf
      _ ≤ |γ_m - u| + |u - γ_n| := abs_add_le _ _
      _ = |u - γ_m| + |u - γ_n| := by rw [abs_sub_comm]
  linarith

end SubMicroscopicLemma1

/-! ## Part 2: Theorem 2 — Cauchy–Pompeiu `∂̄` Identities, Phase Slopes, & `W^{1,p}` / Ramp Exponents -/

section CauchyPompeiuAndExponents

/-- **Theorem 2.1 (Thm. 2 Exact `∂̄_s` Identities for `F₀` & `F₁`):**
With `∂̄_s = (1/2)(∂_σ + i ∂_u)`:
1. For `F₀(σ + iu) = exp(4πi θ(u))`: `∂_σ F₀ = 0`, `∂_u F₀ = 4πi θ' F₀`, so
   `(1/2)(0 + i (4πi θ' F₀)) = -2π θ' F₀`.
2. For `F₁(σ + iu) = exp(4πi θ(u) + 4π θ'(u)(σ - 1/2))`:
   `∂_σ F₁ = 4π θ' F₁`, `∂_u F₁ = (4πi θ' + 4π θ'' (σ - 1/2)) F₁`, so the `θ'` term cancels
   identically and `(1/2)(∂_σ F₁ + i ∂_u F₁) = 2πi θ'' (σ - 1/2) F₁`. -/
theorem cauchy_pompeiu_dbar_algebra (θ' θ'' σ F₀ F₁ : ℂ) :
    (1 / 2 : ℂ) * ((0 : ℂ) + Complex.I * (4 * (Real.pi : ℂ) * Complex.I * θ' * F₀)) =
      -(2 * (Real.pi : ℂ) * θ' * F₀)
    ∧ (1 / 2 : ℂ) *
        (4 * (Real.pi : ℂ) * θ' * F₁ +
          Complex.I * ((4 * (Real.pi : ℂ) * Complex.I * θ' +
            4 * (Real.pi : ℂ) * θ'' * (σ - (1 / 2 : ℂ))) * F₁)) =
      2 * (Real.pi : ℂ) * Complex.I * θ'' * (σ - (1 / 2 : ℂ)) * F₁ := by
  constructor
  · have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (1 / 2 : ℂ) * (0 + Complex.I * (4 * (Real.pi : ℂ) * Complex.I * θ' * F₀))
        = (2 * (Real.pi : ℂ) * θ' * F₀) * (Complex.I * Complex.I) := by ring
      _ = -(2 * (Real.pi : ℂ) * θ' * F₀) := by rw [hI]; ring
  · have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (1 / 2 : ℂ) *
          (4 * (Real.pi : ℂ) * θ' * F₁ +
            Complex.I * ((4 * (Real.pi : ℂ) * Complex.I * θ' +
              4 * (Real.pi : ℂ) * θ'' * (σ - (1 / 2 : ℂ))) * F₁))
        = 2 * (Real.pi : ℂ) * θ' * F₁ * (1 + Complex.I * Complex.I) +
            2 * (Real.pi : ℂ) * Complex.I * θ'' * (σ - (1 / 2 : ℂ)) * F₁ := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * θ'' * (σ - (1 / 2 : ℂ)) * F₁ := by rw [hI]; ring

/-- **Theorem 2.2 (Thm. 2 Pure-`AH` & Hard-Gap `Strong AH-Pairs` Slope Bounds):**
1. Under `ε_T`-Pure `AH` (`k_n ≥ 1`, `|δ_n| ≤ ε_T < 1/2`, `Δγ_n ≥ (2π / L_*) (k_n / 2 + δ_n)`),
   the piecewise-linear slope obeys `|δ_n| / Δγ_n ≤ L_* ε_T / (π (1 - 2 ε_T))`, and vanishes
   identically when `ε_T = 0` (Strict Pure `AH`).
2. Under Hard-Gap `Strong AH-Pairs` (Baluyot--Goldston--Suriajaya--Turnage-Butterbaugh (2025) §1 p.3 + `k_n ≥ 1`, `|δ_n| ≤ C (k_n + 1) R_T` with
   `C R_T ≤ 1/8`), the integer `k_n` cancels cleanly: `|δ_n| / Δγ_n ≤ (4 C / π) (L_* R_T)`. -/
theorem pure_ah_slope_and_strong_pairs_cancellation :
    (∀ (k_n : ℕ) (δ_n ε_T Δγ L_star : ℝ),
      1 ≤ k_n → 0 ≤ ε_T → ε_T < 1 / 2 → 0 < L_star →
      |δ_n| ≤ ε_T →
      (2 * Real.pi / L_star) * ((k_n : ℝ) / 2 + δ_n) ≤ Δγ →
      |δ_n| / Δγ ≤ L_star * ε_T / (Real.pi * (1 - 2 * ε_T)))
    ∧ (∀ (k_n : ℕ) (δ_n C R_T Δγ L_star : ℝ),
      1 ≤ k_n → 0 ≤ C → 0 ≤ R_T → C * R_T ≤ 1 / 8 → 0 < L_star →
      |δ_n| ≤ C * ((k_n : ℝ) + 1) * R_T →
      (2 * Real.pi / L_star) * ((k_n : ℝ) / 2 + δ_n) ≤ Δγ →
      |δ_n| / Δγ ≤ (4 * C / Real.pi) * (L_star * R_T)) := by
  refine ⟨?_, ?_⟩
  · intro k_n δ_n ε_T Δγ L_star hk hε0 hε_lt hL hδ hΔγ
    have hkR : (1 : ℝ) ≤ (k_n : ℝ) := by exact_mod_cast hk
    have hδ_lb : -ε_T ≤ δ_n := (abs_le.mp hδ).1
    have hgap_pos : 0 < 1 - 2 * ε_T := by linarith
    have hinner : (1 - 2 * ε_T) / 2 ≤ (k_n : ℝ) / 2 + δ_n := by linarith
    have hΔγ_lb : Real.pi * (1 - 2 * ε_T) / L_star ≤ Δγ := by
      have h1 : (2 * Real.pi / L_star) * ((1 - 2 * ε_T) / 2) ≤
          (2 * Real.pi / L_star) * ((k_n : ℝ) / 2 + δ_n) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      have h2 : (2 * Real.pi / L_star) * ((1 - 2 * ε_T) / 2) =
          Real.pi * (1 - 2 * ε_T) / L_star := by ring
      linarith
    have hΔγ_pos : 0 < Δγ := lt_of_lt_of_le (by positivity) hΔγ_lb
    calc |δ_n| / Δγ ≤ ε_T / (Real.pi * (1 - 2 * ε_T) / L_star) :=
          div_le_div₀ hε0 hδ (by positivity) hΔγ_lb
      _ = L_star * ε_T / (Real.pi * (1 - 2 * ε_T)) := by
          field_simp [hL.ne', Real.pi_ne_zero, hgap_pos.ne']
  · intro k_n δ_n C R_T Δγ L_star hk hC hR hCR hL hδ hΔγ
    have hkR : (1 : ℝ) ≤ (k_n : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k_n : ℝ) := by linarith
    have hk1_le : (k_n : ℝ) + 1 ≤ 2 * (k_n : ℝ) := by linarith
    have hδ_ub2 : |δ_n| ≤ 2 * (k_n : ℝ) * (C * R_T) := by
      calc |δ_n| ≤ C * ((k_n : ℝ) + 1) * R_T := hδ
        _ = ((k_n : ℝ) + 1) * (C * R_T) := by ring
        _ ≤ (2 * (k_n : ℝ)) * (C * R_T) := mul_le_mul_of_nonneg_right hk1_le (mul_nonneg hC hR)
    have hδ_lb : -(2 * (k_n : ℝ) * (C * R_T)) ≤ δ_n := by linarith [(abs_le.mp hδ_ub2).1]
    have hinner : (k_n : ℝ) / 4 ≤ (k_n : ℝ) / 2 + δ_n := by nlinarith
    have hΔγ_lb : Real.pi * (k_n : ℝ) / (2 * L_star) ≤ Δγ := by
      have h1 : (2 * Real.pi / L_star) * ((k_n : ℝ) / 4) ≤
          (2 * Real.pi / L_star) * ((k_n : ℝ) / 2 + δ_n) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      have h2 : (2 * Real.pi / L_star) * ((k_n : ℝ) / 4) =
          Real.pi * (k_n : ℝ) / (2 * L_star) := by ring
      linarith
    calc |δ_n| / Δγ ≤ (2 * (k_n : ℝ) * (C * R_T)) / (Real.pi * (k_n : ℝ) / (2 * L_star)) :=
          div_le_div₀ (by positivity) hδ_ub2 (by positivity) hΔγ_lb
      _ = (4 * C / Real.pi) * (L_star * R_T) := by
          field_simp [hL.ne', Real.pi_ne_zero, hk_pos.ne']; ring

/-- **Theorem 2.3 (Thm. 2(c) Exact `W^{1,p}` Hölder & `F₁`/`F₀` Ramp Exponents):**
1. For every `p > 4` with conjugate exponent `s = p / (p - 2)`, BOTH the outer and inner
   companion Hard-Gap `I_{-s}` exponents coincide identically with `(p - 4) / (2 (p - 2)) > 0`
   (matching the exact `rational_lp` certificates `p = 6 → 1/4`, `8 → 1/3`, `12 → 2/5`, `4 → 0`).
2. For a ramp of width `w = ω^{-γ}`, the `F₁` decay exponent `min(3/2 - 2γ, 1 - γ)` is strictly
   positive for all `γ < 3/4` (vanishing at `γ = 3/4`), whereas `F₀`'s Lipschitz exponent
   `1/2 - γ` vanishes already at `γ = 1/2`. -/
theorem w1p_holder_and_f1_ramp_exponents :
    (∀ p : ℝ, 4 < p →
      let s := p / (p - 2)
      1 - s / 2 = (p - 4) / (2 * (p - 2))
      ∧ (1 - (s - 1) ^ 2) / (2 * s) = (p - 4) / (2 * (p - 2))
      ∧ 0 < (p - 4) / (2 * (p - 2)))
    ∧ (∀ γ : ℝ, γ < 3 / 4 → 0 < min ((3 / 2 : ℝ) - 2 * γ) (1 - γ))
    ∧ min ((3 / 2 : ℝ) - 2 * (3 / 4 : ℝ)) (1 - (3 / 4 : ℝ)) = 0
    ∧ (1 / 2 : ℝ) - (1 / 2 : ℝ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp s
    have hp2 : p - 2 ≠ 0 := by linarith
    have hp0 : p ≠ 0 := by linarith
    have hs0 : s ≠ 0 := div_ne_zero hp0 hp2
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s]; field_simp [hp2]; ring
    · dsimp only [s]; field_simp [hp2, hp0]; ring
    · exact div_pos (by linarith) (by linarith)
  · intro γ hγ
    exact lt_min (by linarith) (by linarith)
  · norm_num
  · norm_num

end CauchyPompeiuAndExponents

/-! ## Part 3: Theorem 3 — Exact `ACUE~(N)` vs `CUE(N)` Negative Moments & Narrow-Shell Scaling -/

section ACUEAndNarrowShell

/-- **Theorem 3.1 (Thm. 3 Exact `ACUE~(N)` vs `CUE(N)` Negative-Moment Inequalities):**
For every `N ≥ 2` and every `r ∈ (0, 1)`:
1. Discrete derivative negative moment: `J_{-1}^{ACUE~}(N) = (N + 1) / (2 N) < 1 = J_{-1}^{CUE}(N)`
   and `(1 / 2 : ℝ) < (N + 1) / (2 N)`.
2. Radial off-line negative moment:
   `I_{-1}^{ACUE~}(r; N) = (1 - r^{2N+2}) / ((1 - r²)(1 - r^{4N})) < 1 / (1 - r²) = I_{-1}^{CUE}(r; N)`.
Hard Gap strictly shrinks both `J_{-1}` and `I_{-1}` below GUE/CUE. -/
theorem acue_vs_cue_closed_form_inequalities {N : ℕ} {r : ℝ}
    (hN : 2 ≤ N) (hr0 : 0 < r) (hr1 : r < 1) :
    (1 / 2 : ℝ) < ((N : ℝ) + 1) / (2 * (N : ℝ))
    ∧ ((N : ℝ) + 1) / (2 * (N : ℝ)) < 1
    ∧ (1 - r ^ (2 * N + 2)) / ((1 - r ^ 2) * (1 - r ^ (4 * N))) < 1 / (1 - r ^ 2) := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hpow_lt : r ^ (4 * N) < r ^ (2 * N + 2) :=
    pow_lt_pow_right_of_lt_one₀ hr0 hr1 (by omega)
  have h4N_lt1 : r ^ (4 * N) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have h1r4N : 0 < 1 - r ^ (4 * N) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_lt_one (by positivity)]; linarith
  · have hnum : 1 - r ^ (2 * N + 2) < 1 - r ^ (4 * N) := by linarith
    have hmul : (1 - r ^ (2 * N + 2)) / ((1 - r ^ 2) * (1 - r ^ (4 * N))) =
        ((1 - r ^ (2 * N + 2)) / (1 - r ^ (4 * N))) * (1 / (1 - r ^ 2)) := by
      field_simp [h1r2.ne', h1r4N.ne']
    rw [hmul]
    have hfrac_lt : (1 - r ^ (2 * N + 2)) / (1 - r ^ (4 * N)) < 1 :=
      (div_lt_one h1r4N).mpr hnum
    nlinarith [one_div_pos.mpr h1r2]

/-- **Theorem 3.2 (Thm. 3 Narrow-Shell Scale-Invariance Identity):**
Under the scaled Gaussian width `c_g(δ) = c₀ (L_sh / log 2)²` (`L_sh = log(1 + δ) > 0`),
the normalized shell energy `L_sh⁻¹ ∫_{-A L_sh}^{A L_sh} F(η / L_sh) dη` equals
`∫_{-A}^{A} F(u) du` identically for every `L_sh > 0`. -/
theorem narrow_shell_cg_invariance_change_of_vars (F : ℝ → ℝ) {L_sh A : ℝ} (hL : 0 < L_sh) :
    (1 / L_sh) * ∫ η in (-(A * L_sh))..(A * L_sh), F (η / L_sh) = ∫ u in (-A)..A, F u := by
  have hsub := intervalIntegral.integral_comp_mul_right (f := fun η => F (η / L_sh))
    (a := -A) (b := A) (c := L_sh) hL.ne'
  simp only [mul_div_cancel_right₀ _ hL.ne', neg_mul, smul_eq_mul] at hsub
  have hL_inv : (1 / L_sh) * ∫ η in (-(A * L_sh))..(A * L_sh), F (η / L_sh) =
      L_sh⁻¹ * ∫ η in (-(A * L_sh))..(A * L_sh), F (η / L_sh) := by ring
  rw [hL_inv, ← hsub]

end ACUEAndNarrowShell

section QuantitativeBoundaryBounds

/-- **Theorem 4.2 (Thm. 2(b)–(c) Quantitative Tao--Teräväinen (2026) & Continuous piecewise-linear phase-jump Collapse Bounds):**
1. At `ω = β L₂` (`β > 0`, `L₂ > 0`), any drift `ψ ≤ η √L₂` satisfies `ψ / √ω ≤ η / √β`.
2. For continuous piecewise-linear slope-jump cuts (`Δ_M > 0`, `ω ≥ 1`) with slope jump ceiling `C_sl`,
   the `F₁` Disk bound `C_sl * √(1 + Δ_M⁻¹) * (ω⁻¹ + Δ_M^{-1/2} ω^{-3/2})` satisfies:
   - at `Δ_M ≥ 1`: `≤ 2 √2 * (C_sl / ω)` (vanishing whenever `C_sl = o(ω)`),
   - at `C_sl = 1`, `Δ_M ≥ ω⁻¹`: `≤ 2 √2 / √ω` (vanishing as `ω → ∞`). -/
theorem tt25_and_continuous_slope_jump_collapse :
    (∀ β L₂ ψ η : ℝ, 0 < β → 0 < L₂ → 0 ≤ ψ → ψ ≤ η * Real.sqrt L₂ →
      ψ / Real.sqrt (β * L₂) ≤ η / Real.sqrt β)
    ∧ (∀ C_sl Δ_M ω : ℝ, 0 ≤ C_sl → 1 ≤ Δ_M → 1 ≤ ω →
      C_sl * Real.sqrt (1 + 1 / Δ_M) * (1 / ω + 1 / (Real.sqrt Δ_M * ω * Real.sqrt ω)) ≤
        2 * Real.sqrt 2 * (C_sl / ω))
    ∧ (∀ Δ_M ω : ℝ, 1 ≤ ω → 1 / ω ≤ Δ_M →
      Real.sqrt (1 + 1 / Δ_M) * (1 / ω + 1 / (Real.sqrt Δ_M * ω * Real.sqrt ω)) ≤
        2 * Real.sqrt 2 / Real.sqrt ω) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β L₂ ψ η hβ hL₂ _ hψ
    rw [Real.sqrt_mul hβ.le, show η / Real.sqrt β = (η * Real.sqrt L₂) / (Real.sqrt β * Real.sqrt L₂) by
      field_simp [(Real.sqrt_pos.mpr hβ).ne', (Real.sqrt_pos.mpr hL₂).ne']]
    exact div_le_div_of_nonneg_right hψ (by positivity)
  · intro C_sl Δ_M ω hC hΔ hω
    have hΔ0 : 0 < Δ_M := by linarith
    have hω0 : 0 < ω := by linarith
    have h1Δ : 1 / Δ_M ≤ 1 := (div_le_one hΔ0).mpr hΔ
    have hrt1 : Real.sqrt (1 + 1 / Δ_M) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
    have hrtΔ : 1 ≤ Real.sqrt Δ_M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hΔ
    have hrtω : 1 ≤ Real.sqrt ω := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hω
    have hrt_prod : 1 ≤ Real.sqrt Δ_M * Real.sqrt ω := by nlinarith
    have hden : ω ≤ Real.sqrt Δ_M * ω * Real.sqrt ω := by nlinarith
    have hterm2 : 1 / (Real.sqrt Δ_M * ω * Real.sqrt ω) ≤ 1 / ω :=
      one_div_le_one_div_of_le hω0 hden
    have hsum : 1 / ω + 1 / (Real.sqrt Δ_M * ω * Real.sqrt ω) ≤ 2 / ω := by
      have h2 : 1 / ω + 1 / ω = 2 / ω := by ring
      linarith
    have hmul : Real.sqrt (1 + 1 / Δ_M) * (1 / ω + 1 / (Real.sqrt Δ_M * ω * Real.sqrt ω)) ≤
        Real.sqrt 2 * (2 / ω) :=
      mul_le_mul hrt1 hsum (by positivity) (by positivity)
    calc C_sl * Real.sqrt (1 + 1 / Δ_M) * (1 / ω + 1 / (Real.sqrt Δ_M * ω * Real.sqrt ω))
        = C_sl * (Real.sqrt (1 + 1 / Δ_M) * (1 / ω + 1 / (Real.sqrt Δ_M * ω * Real.sqrt ω))) := by ring
      _ ≤ C_sl * (Real.sqrt 2 * (2 / ω)) := mul_le_mul_of_nonneg_left hmul hC
      _ = 2 * Real.sqrt 2 * (C_sl / ω) := by ring
  · intro Δ_M ω hω hΔ_lb
    have hω0 : 0 < ω := by linarith
    have hΔ0 : 0 < Δ_M := lt_of_lt_of_le (one_div_pos.mpr hω0) hΔ_lb
    have h1Δ : 1 / Δ_M ≤ ω := by
      rw [div_le_iff₀ hΔ0]; have h1 := (div_le_iff₀ hω0).mp hΔ_lb; linarith
    have hrt1 : Real.sqrt (1 + 1 / Δ_M) ≤ Real.sqrt 2 * Real.sqrt ω := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrt_prod : 1 ≤ Real.sqrt Δ_M * Real.sqrt ω := by
      rw [← Real.sqrt_mul hΔ0.le, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by have h1 := (div_le_iff₀ hω0).mp hΔ_lb; linarith)
    have hden : ω ≤ Real.sqrt Δ_M * ω * Real.sqrt ω := by nlinarith
    have hterm2 : 1 / (Real.sqrt Δ_M * ω * Real.sqrt ω) ≤ 1 / ω :=
      one_div_le_one_div_of_le hω0 hden
    have hsum : 1 / ω + 1 / (Real.sqrt Δ_M * ω * Real.sqrt ω) ≤ 2 / ω := by
      have h2 : 1 / ω + 1 / ω = 2 / ω := by ring
      linarith
    have hmul : Real.sqrt (1 + 1 / Δ_M) * (1 / ω + 1 / (Real.sqrt Δ_M * ω * Real.sqrt ω)) ≤
        (Real.sqrt 2 * Real.sqrt ω) * (2 / ω) :=
      mul_le_mul hrt1 hsum (by positivity) (by positivity)
    have hsimp : (Real.sqrt 2 * Real.sqrt ω) * (2 / ω) = 2 * Real.sqrt 2 / Real.sqrt ω := by
      have hsq : Real.sqrt ω * Real.sqrt ω = ω := Real.mul_self_sqrt hω0.le
      have hrt_ne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω0).ne'
      field_simp [hω0.ne', hrt_ne]
      nlinarith
    linarith


end QuantitativeBoundaryBounds

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Concrete witness #1: Lorentzian ratio integral bound and exact `L_*²` cancellation at
`δ = 1/2`, `L_* = 10`, `α = 1/100`. -/
example :
    (∫ v in (-(Real.pi * (1 / 2 : ℝ) / 10))..(Real.pi * (1 / 2 : ℝ) / 10),
      ((3 / (10 : ℝ)) ^ 2 + v ^ 2) / ((1 / 100 : ℝ) ^ 2 + v ^ 2)) ≤
      10 * Real.pi / ((1 / 100 : ℝ) * (10 : ℝ) ^ 2)
    ∧ (10 * Real.pi / ((1 / 100 : ℝ) * (10 : ℝ) ^ 2)) * ((10 : ℝ) ^ 2 / Real.pi) =
      10 / (1 / 100 : ℝ) :=
  lorentzian_lemma1_specialization (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- Concrete witness #2: Exact `ACUE~(4)` vs `CUE(4)` negative-moment inequalities at `r = 1/2`. -/
example :
    (1 / 2 : ℝ) < ((4 : ℕ) + 1 : ℝ) / (2 * (4 : ℕ))
    ∧ ((4 : ℕ) + 1 : ℝ) / (2 * (4 : ℕ)) < 1
    ∧ (1 - (1 / 2 : ℝ) ^ (2 * 4 + 2)) / ((1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ (4 * 4))) <
      1 / (1 - (1 / 2 : ℝ) ^ 2) :=
  acue_vs_cue_closed_form_inequalities (by norm_num) (by norm_num) (by norm_num)

/-- Concrete witness #3: Exact `W^{1,p}` Hölder exponents at `p = 6` (`1/4`) and `p = 12` (`2/5`),
and `F₁` ramp exponent positivity at `γ = 1/2`. -/
example :
    1 - ((6 : ℝ) / (6 - 2)) / 2 = (1 / 4 : ℝ)
    ∧ (1 - ((12 : ℝ) / (12 - 2) - 1) ^ 2) / (2 * ((12 : ℝ) / (12 - 2))) = (2 / 5 : ℝ)
    ∧ (0 : ℝ) < min ((3 / 2 : ℝ) - 2 * (1 / 2 : ℝ)) (1 - (1 / 2 : ℝ)) := by
  have h6 := w1p_holder_and_f1_ramp_exponents.1 6 (by norm_num)
  have h12 := w1p_holder_and_f1_ramp_exponents.1 12 (by norm_num)
  refine ⟨?_, ?_, w1p_holder_and_f1_ramp_exponents.2.1 (1 / 2) (by norm_num)⟩
  · simpa [show ((6 : ℝ) - 4) / (2 * (6 - 2)) = (1 / 4 : ℝ) by norm_num] using h6.1
  · simpa [show ((12 : ℝ) - 4) / (2 * (12 - 2)) = (2 / 5 : ℝ) by norm_num] using h12.2.1

end BallotBessel.ShellBase.AlgebraicCore
