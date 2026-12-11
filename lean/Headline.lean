/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import SolutionBallotSqrt2
import SolutionBarriers
import SolutionStackR

/-!
# Two-Minute Referee Showcase — Table A Original Flagship Theorems (`Headline.lean`)

Zero-`sorry`, pure-Mathlib showcase of all three Table-A flagship theorems of the companion
manuscript, strictly segregated from formalized classical and external prerequisites (which live
in `BallotBessel/KnownExternalInputs.lean` and Table B of `lean/INDEX.md`).

For immediate readability, this file first states five standalone headline `theorem` declarations
with their full Mathlib types visible inline (each proved by direct 1–3 line projection from the
comparator-verified master bundles `thm1`–`thm3` and independently axiom-audited in
`VerifyAxioms.lean`), followed by the three full comparator re-exports and a simultaneous
non-vacuity `example` witness.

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

## Standalone Readable Headline Theorems
1. `zero_hardgap_full_cut_sqrt2_closure` (**Theorem 1.1(1)**, RH-only Zero-Hard-Gap full-to-zero `[0, 1/2]` adaptive cut closure down to `Δ_M ≥ exp(c √(L₂ L₃))` for every `c > √2`, including arbitrary cuts landing inside Calderón–Zygmund boxes via injective bounded-displacement `safeCut`);
2. `zero_hardgap_top_sliver_moment` (**Theorem 1.1(2)**, RH-only continuous-abscissa top-sliver `s`-moment bound on `[L₂ - 11 L₃, L₂]`, `p ∈ [1, 3/2]`);
3. `comonotonic_positive_moment_lock_2sqrt2` (**Theorem 1.2(1)**, unconditional sharp `2√2` comonotonic rearrangement lock passing all `1`-scale & `k`-scale Harper vertical positive-moment bounds);
4. `brw_geodesic_wall_at_2` (**Theorem 1.2(2)**, unconditional sharp branching-random-walk geodesic wall at `c = 2`);
5. `stackr_unit_circle_and_fixed_grid_upgrade` (**Theorem 1.3(1a,3)**, unconditional `L²_W(ℂ^R)` unit-circle diagonal annihilation identity and fixed-grid discontinuous block-phase upgrade down to `Δ_M ≫ L₂⁻¹` under explicit `RiemannHypothesis → HardGap δ_gap T₀`).

## Full Comparator-Verified Master Bundle Re-Exports
- `headline_thm1_zero_hardgap_full_cut_sqrt2` (**Theorem 1.1**, `StatementBallotSqrt2.lean`);
- `headline_thm2_positive_moment_lock_and_brw_wall` (**Theorem 1.2**, `StatementBarriers.lean`);
- `headline_thm3_stackr_unit_circle_and_fixed_grid` (**Theorem 1.3**, `StatementStackR.lean`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open BallotBessel.PaperDefs
open BallotBessel.Paper

namespace BallotBessel.Headline

noncomputable section

/-! ## Standalone Readable Headline Theorems (Inline Mathlib Types) -/

/-- **Theorem 1.1(1) (Zero-Hard-Gap Full-to-Zero `[0, 1/2]` Adaptive Cut Closure Down to `√2`, RH Alone):**
Under `RiemannHypothesis` alone (zero spacing or simplicity hypotheses), for every `c > √2` and
every `ε > 0`, arbitrary `Δ_M`-separated block cuts `B ⊆ [T₀, 2 T₀]` (`Δ_M ≥ exp(c √(L₂ L₃))`)—including
cuts landing inside high-density Calderón–Zygmund boxes—admit an injective bounded-displacement
reduction `safeCut` whose full-to-zero `[0, 1/2]` cut Laplace energy is `< ε` for all `ω_R ≥ 0`. -/
theorem zero_hardgap_full_cut_sqrt2_closure (hRH : RiemannHypothesis)
    {c ε : ℝ} (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    ∃ C_CCM T_ε : ℝ, 0 < C_CCM ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        ∃ safeCut : ℝ → ℝ,
          ∀ {Δ_M : ℝ} {B : Finset ℝ},
            Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
            (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
            Set.InjOn safeCut (B : Set ℝ) ∧
            (∀ t ∈ B,
              |safeCut t - t| ≤ max (alpha0 T₀) (24 * Real.pi * C_CCM / (topSliverM0 T₀ * L_2 T₀)) ∧
              |safeCut t - t| ≤ Δ_M / 4) ∧
            (∀ {ω_R : ℝ}, 0 ≤ ω_R →
              (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 (safeCut t)) ^ 2 < ε) := by
  obtain ⟨C_CCM, T_ε, hC, hT, hfull⟩ := (thm1_zero_hardgap_full_cut_sqrt2 hRH hc hε).1
  refine ⟨C_CCM, T_ε, hC, hT, fun hT₀ => ?_⟩
  obtain ⟨_, safeCut, _, _, _, _, _, _, hB⟩ := (hfull hT₀).1
  refine ⟨safeCut, fun hΔ hBm hBs => ?_⟩
  have h := hB hΔ hBm hBs
  exact ⟨h.1, h.2.2.1, fun hω => (h.2.2.2.2.2.2 hω).2⟩

/-- **Theorem 1.1(2) (Continuous-Abscissa Top-Sliver `s`-Moment Bound, RH Alone):**
Under `RiemannHypothesis` alone, uniformly over `s ∈ [L₂ - 11 L₃, L₂]` and `p ∈ [1, 3/2]`, the
`-(2p)`-moment of `‖ζ(1/2 + e^{-s} + i t)‖` over density-good heights `t ∈ [T₀, 2 T₀]` satisfies
`≤ exp(A_m L₃^{3/5} L₄⁸) * T₀ * exp(p² s)`. -/
theorem zero_hardgap_top_sliver_moment (hRH : RiemannHypothesis) :
    ∃ A_m T_m : ℝ, 0 < A_m ∧ 10000 ≤ T_m ∧
      ∀ {T₀ s p : ℝ}, T_m ≤ T₀ →
        L_2 T₀ - 11 * L_3 T₀ ≤ s → s ≤ L_2 T₀ →
        1 ≤ p → p ≤ 3 / 2 →
        ∫ t in {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧
          ∀ R : ℝ, alpha0 T₀ ≤ R → R ≤ 3 * T₀ →
            (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
                t - R < ρ.im ∧ ρ.im ≤ t + R},
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 2 * topSliverM0 T₀ * (R / alpha0 T₀)},
          ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * p)) ≤
          Real.exp (A_m * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) * T₀ * Real.exp (p ^ 2 * s) := by
  have hc : Real.sqrt 2 < (2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact (thm1_zero_hardgap_full_cut_sqrt2 hRH hc one_pos).2.1

/-- **Theorem 1.2(1) (Sharp `2√2` Positive-Moment Comonotonic Lock, Unconditional):**
Unconditionally, the truncated comonotonic rearrangement field `comonWinField` diverges in cut
energy to `+∞` for every `0 < c < 2√2`, decays to `0` at `c = 2√2`, and simultaneously satisfies
all `1`-scale `L^{2p}` and all `k`-scale Harper vertical positive-moment bounds while exceeding
any finite cut-energy ceiling `M`. -/
theorem comonotonic_positive_moment_lock_2sqrt2 :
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
        M < comonWinEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) :=
  thm2_positive_moment_lock_and_brw_wall.1.2

/-- **Theorem 1.2(2) (Sharp Branching-Random-Walk Geodesic Wall at `c = 2`, Unconditional):**
Unconditionally, `brwGeodesicEnergy L₂ u` has exact closed form
`(1 - exp(-y))² (L₂ / y)² exp(-y² / L₂)` (`y = brwGeodesicY L₂ u`), diverges to `+∞` for every
`0 < c < 2`, and decays to `0` for every `c > 2`. -/
theorem brw_geodesic_wall_at_2 :
    (∀ {L₂ u : ℝ}, 0 < L₂ → 0 < u →
      let y := brwGeodesicY L₂ u
      brwGeodesicEnergy L₂ u = (1 - Real.exp (-y)) ^ 2 * (L₂ / y) ^ 2 * Real.exp (-(y ^ 2 / L₂))) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 →
      Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) ∧
    (∀ {c : ℝ}, 2 < c →
      Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0)) :=
  thm2_positive_moment_lock_and_brw_wall.2

/-- **Theorem 1.3(1a, 3) (Multi-Shell Unit-Circle Diagonal Annihilation & Fixed-Grid Upgrade):**
Pairs the unconditional `L²_W(ℂ^R)` unit-circle diagonal annihilation identity with the fixed-grid
discontinuous block-phase upgrade down to `Δ_M ≫ L₂⁻¹` (with `RiemannHypothesis → HardGap δ_gap T₀`
disclosed explicitly on the fixed-grid clause). -/
theorem stackr_unit_circle_and_fixed_grid_upgrade {δ_gap : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    (∀ {ι : Type} {R : ℕ} {T₀ : ℝ}, 0 < T₀ →
      ∀ (E : Finset ι) (D : Fin R → ℝ → ℂ) (v : ι → Fin R → ℝ → ℂ)
        (zp : ι → ℂ) (δ : ι → ℝ),
        (∀ r, Continuous (D r)) → (∀ γ ∈ E, ∀ r, Continuous (v γ r)) →
        let c : ι → ℂ := fun γ => (1 - Complex.exp ((-(4 * Real.pi * δ γ) : ℝ) * Complex.I)) / zp γ
        let S_p : Fin R → ℝ → ℂ := fun r t => ∑ γ ∈ E, c γ * v γ r t
        let off₁ : ι → ℂ := fun γ => stackRInner T₀ D (v γ) - (1 / zp γ) * (stackREnergy T₀ (v γ) : ℂ)
        stackREnergy T₀ (fun r t => D r t - S_p r t) =
          stackREnergy T₀ D +
            (∑ γ₁ ∈ E, ∑ γ₂ ∈ E.erase γ₁, c γ₁ * starRingEnd ℂ (c γ₂) * stackRInner T₀ (v γ₁) (v γ₂)).re -
            2 * (∑ γ ∈ E, starRingEnd ℂ (c γ) * off₁ γ).re) ∧
    (∃ (C_δ β c' C' X₀ : ℝ), 0 < C_δ ∧ 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            let ω_R : ℝ := β * Real.log (Real.log X)
            (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω_R) T₀ ∧
            ∀ {Δ_M η : ℝ}, (1 + 24 * Real.pi * C_δ * 241 * 5) / ω_R < Δ_M → Δ_M ≤ T₀ →
              0 < η → η ≤ 1 / 2 → RiemannHypothesis → HardGap δ_gap T₀ →
              (1 / Δ_M) * ∫ t₀ in (0 : ℝ)..Δ_M,
                ((1 / T₀) * ∑ b₁ ∈ Finset.range ⌊T₀ / Δ_M⌋₊, ∑ b₂ ∈ Finset.range ⌊T₀ / Δ_M⌋₊,
                  ‖kernelFL ω_R 0 (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)‖ *
                    cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₁ : ℝ) * Δ_M) *
                    cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₂ : ℝ) * Δ_M)) <
                shellEnergySmooth (Real.exp ω_R) T₀) := by
  have h3 := thm3_stackr_unit_circle_and_fixed_grid hδ0 hδ_half one_pos
  exact ⟨h3.1.1, h3.2.2.1.2⟩

/-! ## Full Comparator-Verified Master Bundle Re-Exports -/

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
