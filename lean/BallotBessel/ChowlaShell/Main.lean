/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.CircleMethodPropC1
import BallotBessel.ChowlaShell.TT25Thm31Mu
import BallotBessel.ChowlaShell.TwoSidedCorollaries

/-!
# Master `B22TT25Chowla` Unconditional Bundle (`Main`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional — zero
`RiemannHypothesis` needed) top-level entry point for Paper B2-2 Unified (`standalone-formalization`,
task `standalone-formalization`), bundling:
1. Signed Pilatte Proposition C.1 (`pilatte_prop_c1_mu_signed`) for `μ` via the circle-method
   fourth moment (`pilatte_lemma_c2_signed`) and `B22TT25ShortExpSum.tt25_short_exp_sum_mu_bvExp`.
2. Logarithmically averaged 2-point Möbius Chowla (`tt25_log_avg_mu_chowla`) and its
   exceptional-set `TT25` Theorem 3.1(ii) form (`tt25_thm31_ii_mu`), combining
   `B22TT25Decoupling.tt25_pilatte_decoupling_thm33_piFinset` and `pilatte_prop_c1_mu_signed`.
3. Simultaneous 2-sided `TT25` Plancherel shell covariance (`tt25_two_sided_shell_covariance`,
   `tt25_two_sided_sharp_shell_covariance`), simultaneous diagonal `11C` lower & upper bounds
   (`tt25_sharp_shell_diag_bounds`), and stacked `R`-shell norm (`tt25_stacked_R_shell_norm`),
   ready for direct import by `B22ShiftedHarper`, `B22StackR`, and `B22UnifiedMain`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-- **Master `B22TT25Chowla` Unconditional Bundle (`b22_tt25_chowla_master_bundle`):**
Combines all 5 headline unconditional exports of `BallotBessel.ChowlaShell`:
1. `tt25_log_avg_mu_chowla` (Export 1: logarithmic-average 2-point Möbius Chowla),
2. `tt25_thm31_ii_mu` (Export 2: `TT25` Theorem 3.1(ii) exceptional-set Chowla for `μ`),
3. `tt25_two_sided_sharp_shell_covariance` (Export 3a: sharp dyadic 2-sided Plancherel covariance),
4. `tt25_sharp_shell_diag_bounds` (Export 3b: simultaneous diagonal `11C` lower & upper bounds),
5. `tt25_stacked_R_shell_norm` specialized to the sharp dyadic shell `a = 1, b = 2, V = 1`
   (Export 3c: stacked `R`-shell norm + pairwise-disjoint orthogonality). -/
theorem b22_tt25_chowla_master_bundle :
    (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ} {h : ℕ}, X₀ ≤ X → 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ c →
        (1 / Real.log X) * ∫ N in Set.Icc (Real.sqrt X) X,
          |(1 / N) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| / N ≤
          C * (Real.log X) ^ (-c)) ∧
    (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C * (Real.log X) ^ (-c) ∧
          ∀ {h : ℕ}, 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ c →
            ∀ {N : ℝ}, N ∈ Set.Icc (Real.sqrt X) X \ E →
              |(1 / N) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
                (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤
                C * (Real.log X) ^ (-c)) ∧
    (∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {ω₁ ω₂ : ℝ},
              ω₁ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
              ω₂ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
                ‖(((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
                    (fejerWindowShifted (t / T₀) : ℂ) *
                      shellPoly (Real.exp ω₁ * T₀ / (2 * Real.pi)) (2 * (Real.exp ω₁ * T₀ / (2 * Real.pi))) t *
                      starRingEnd ℂ (shellPoly (Real.exp ω₂ * T₀ / (2 * Real.pi)) (2 * (Real.exp ω₂ * T₀ / (2 * Real.pi))) t)) -
                  (((6 / Real.pi ^ 2) * max 0 (Real.log 2 - |ω₁ - ω₂|) : ℝ) : ℂ)‖ ≤
                  C' * (Real.log T₀) ^ (-c')) ∧
    (∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {ω : ℝ}, ω ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
              (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
              shellEnergySmooth (Real.exp ω) T₀ ≤ (1 / 2 : ℝ) ∧
              (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀) ∧
    (∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {R : ℕ} {ω : Fin R → ℝ},
              (∀ r : Fin R, ω r ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X))) →
                |((1 / T₀) * ∫ t : ℝ,
                    fejerWindowShifted (t / T₀) *
                      ‖∑ r : Fin R, shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀ t‖ ^ 2) -
                  (6 / Real.pi ^ 2) * ∑ r : Fin R, ∑ s : Fin R, shellInnerProd 1 2 (fun _ => 1) (ω r) (ω s)| ≤
                  C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c') ∧
                ((∀ r s : Fin R, r ≠ s → Real.log (2 / 1) ≤ |ω r - ω s|) →
                  |((1 / T₀) * ∫ t : ℝ,
                      fejerWindowShifted (t / T₀) *
                        ‖∑ r : Fin R, shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀ t‖ ^ 2) -
                    (6 / Real.pi ^ 2) * ∑ r : Fin R, shellInnerProd 1 2 (fun _ => 1) (ω r) (ω r)| ≤
                    C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c'))) :=
  ⟨tt25_log_avg_mu_chowla,
   tt25_thm31_ii_mu,
   tt25_two_sided_sharp_shell_covariance,
   tt25_sharp_shell_diag_bounds,
   tt25_stacked_R_shell_norm (a := 1) (b := 2) (M_V := 1) (L_V := 0) (V := fun _ => 1)
     zero_lt_one (by norm_num) zero_le_one le_rfl continuousOn_const
     (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `b22_tt25_chowla_master_bundle` supplies positive exponents `c, β, c'` and
valid thresholds `X₀ ≥ 16` unconditionally. -/
example :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ} {h : ℕ}, X₀ ≤ X → 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ c →
        (1 / Real.log X) * ∫ N in Set.Icc (Real.sqrt X) X,
          |(1 / N) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| / N ≤
          C * (Real.log X) ^ (-c) :=
  b22_tt25_chowla_master_bundle.1

end BallotBessel.ChowlaShell
