/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import SolutionBallotSqrt2
import SolutionBarriers
import SolutionStackR

/-!
# Five-Minute Referee Showcase — Table A Original Flagship Theorems (`Headline.lean`)

Zero-`sorry`, pure-Mathlib showcase of all three Table-A flagship theorems of the companion
manuscript, strictly segregated from formalized classical and external prerequisites (which live
in `BallotBessel/KnownExternalInputs.lean` and Table B of `lean/INDEX.md`).

## Modeling Conventions

Every nontrivial-zero set, multiplicity-weighted zero count, separation hypothesis, and discrete
negative moment on the user-facing statement surface below is stated directly in canonical Mathlib
primitives (`riemannZeta`, `deriv riemannZeta`, `analyticOrderAt`, and `finsum`) with zero custom
zero-sum wrappers:
- Critical-strip nontrivial zeros in `(T₁, T₂]`:
  `{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}`.
- Multiplicity-weighted zero count in `(T₁, T₂]`:
  `∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)`.
- Multiplicity-weighted discrete Gonek–Hejhal negative moment over `(T₀, 2 T₀]`:
  `∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀}, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 : ℝ))`.

## Table-A Exports
1. `headline_thm1_zero_hardgap_full_cut_sqrt2` (**Theorem 1.1**, Zero-Hard-Gap, `RiemannHypothesis` alone);
2. `headline_thm2_positive_moment_lock_and_brw_wall` (**Theorem 1.2**, unconditional sharp `2√2` positive-moment lock & sharp BRW geodesic wall `2`);
3. `headline_thm3_stackr_unit_circle_and_fixed_grid` (**Theorem 1.3**, multi-shell unit-circle lock, mesoscopic valley seal, fixed-grid discontinuous upgrade, and Laplace-cancelled bound, with `HardGap` scope disclosed explicitly on every `HardGap`-scoped clause).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open BallotBessel.PaperDefs
open BallotBessel.Paper

namespace BallotBessel.Headline

noncomputable section

/-- **Theorem 1.1** (re-exported from `SolutionBallotSqrt2`). -/
abbrev headline_thm1_zero_hardgap_full_cut_sqrt2 := @thm1_zero_hardgap_full_cut_sqrt2

/-- **Theorem 1.2** (re-exported from `SolutionBarriers`). -/
abbrev headline_thm2_positive_moment_lock_and_brw_wall := @thm2_positive_moment_lock_and_brw_wall

/-- **Theorem 1.3** (re-exported from `SolutionStackR`). -/
abbrev headline_thm3_stackr_unit_circle_and_fixed_grid := @thm3_stackr_unit_circle_and_fixed_grid

end

/-! ## Concrete Non-Vacuity Witness (Preserving Genuine Quantitative Conclusions) -/

/-- Simultaneously instantiates Theorems 1.1, 1.2, and 1.3 at explicit parameters (`c = 3/2 ∈ (√2, 2)`,
`ε = 1/6`, `δ_gap = 1/4`, `N = 6`, `M = 10`, `ω_R = 16`), preserving substantive quantitative conclusions
from all three theorems. -/
example (hRH : RiemannHypothesis) :
    (∃ C_CCM T_ε : ℝ, 0 < C_CCM ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        ∀ {Δ_M : ℝ} {B : Finset ℝ},
          Real.exp ((3 / 2 : ℝ) * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
          (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (∀ t ∈ B, ∀ R : ℝ, alpha0 T₀ ≤ R → R ≤ 3 * T₀ →
            (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
                t - R < ρ.im ∧ ρ.im ≤ t + R},
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 2 * topSliverM0 T₀ * (R / alpha0 T₀)) →
          (∀ t ∈ B, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
            t - alpha0 T₀ < ρ.im → ρ.im ≤ t + alpha0 T₀ →
            Real.pi / ((topSliverM0 T₀ + 1) * L_T T₀) ≤ |t - ρ.im|) →
          ∀ {ω_R : ℝ}, 0 ≤ ω_R →
            (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 t) ^ 2 < 1 / 6) ∧
    Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ ((3 / 2 : ℝ) * Real.sqrt (L₂ * Real.log L₂))) atTop atTop ∧
    Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ ((3 / 2 : ℝ) * Real.sqrt (L₂ * Real.log L₂))) atTop atTop ∧
    Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ (2 * Real.sqrt 2 * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0) ∧
    Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (3 * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0) ∧
    (‖((1 : ℂ) / (6 : ℂ)) - (1 - Complex.exp ((-(4 * Real.pi * (1 / 8 : ℝ)) : ℝ) * Complex.I)) / (6 : ℂ)‖ ^ 2) /
      (‖((1 : ℂ) / (6 : ℂ))‖ ^ 2) = 1 ∧
    (∃ δ : Fin 10 → Fin 2 → ℝ,
      (∀ b j, |δ b j| ≤ 1 / 4) ∧
      (∀ b : Fin 10,
        minkowskiCellGap (![(1 : ℝ), 1] : Fin 2 → ℝ) = 0 ∧
        ∑ j : Fin 2, ((1 : ℝ) : ℂ) * Complex.exp (((0 - 4 * Real.pi * δ b j : ℝ) : ℂ) * Complex.I) = 0) ∧
      (1 / ((100 : ℝ) * 10)) * ∑ b : Fin 10, ∑ j : Fin 2, (δ b j) ^ 2 ≤ (1 / 2 : ℝ) / (8 * 10)) ∧
    ‖kernelFL 16 0 1‖ ≤ 241 * Real.exp (-(16 * 0 / 2)) / (1 + (16 * 1) ^ 2) := by
  have hc : Real.sqrt 2 < (3 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 := headline_thm1_zero_hardgap_full_cut_sqrt2 hRH (c := 3 / 2) (ε := 1 / 6) hc (by norm_num)
  have h2 := headline_thm2_positive_moment_lock_and_brw_wall
  have h3 := headline_thm3_stackr_unit_circle_and_fixed_grid (δ_gap := 1 / 4) (ε := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_CCM, T_ε, hC, hT, hfull⟩ := h1.1
  have hsep := h1.2.2 (by norm_num)
  have hac := h3.1.2.1 (N := 6) (by decide) (1 / 8)
  have hac_eq :
      (‖((1 : ℂ) / (6 : ℂ)) - (1 - Complex.exp ((-(4 * Real.pi * (1 / 8 : ℝ)) : ℝ) * Complex.I)) / (6 : ℂ)‖ ^ 2) /
        (‖((1 : ℂ) / (6 : ℂ))‖ ^ 2) = 1 := by
    simpa using hac.2.2
  have hval := h3.2.1.2 (T₀ := 100) (L_T := 10) (c_v := 1 / 2) (r₀ := 1) (M := 10)
    (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (fun _ _ => 0)
  exact ⟨⟨C_CCM, T_ε, hC, hT, fun hT₀ => (hfull hT₀).2⟩, hsep.1, hsep.2, h2.1.2.2.1, h2.2.2.2 (by norm_num),
    hac_eq, hval, h3.2.2.1.1 (by norm_num) le_rfl 1⟩

end BallotBessel.Headline
