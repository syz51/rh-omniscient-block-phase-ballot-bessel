/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.PaperDefs
import BallotBessel.MultiShell.ComonotonicSharpLock
import BallotBessel.MultiShell.BRWGeodesicWall
import Mathlib.Tactic

/-!
# Verified Proof — Shard 2: Sharp `2√2` Positive-Moment Lock & BRW Wall `2` (`SolutionBarriers`)

Zero-`sorry`, pure-Mathlib proof of Theorem 1.2 (`thm2_positive_moment_lock_and_brw_wall`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Real Finset Filter MeasureTheory Set
open BallotBessel.PaperDefs

namespace BallotBessel.Paper

noncomputable section

theorem thm2_positive_moment_lock_and_brw_wall :
    ((∀ {L₂ u : ℝ}, 16 ≤ L₂ → 0 < u → 16 * L₂ ≤ u ^ 2 →
        (Real.exp (-4) / Real.sqrt 2) * (L₂ ^ (9 / 2 : ℝ) / u ^ 5) * Real.exp (-(u ^ 2 / (4 * L₂))) ≤
          comonWinEnergy L₂ u ∧
        (u ^ 3 ≤ L₂ ^ 2 → u * Real.log (L₂ + 1) ≤ L₂ →
          comonWinEnergy L₂ u ≤
            (640 * Real.sqrt 2 * Real.exp 1) * (L₂ ^ (9 / 2 : ℝ) / u ^ 5) *
              Real.exp (-(u ^ 2 / (4 * L₂))))) ∧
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
          M < comonWinEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂)))) ∧
    ((∀ {L₂ u : ℝ}, 0 < L₂ → 0 < u →
        let y := brwGeodesicY L₂ u
        brwGeodesicEnergy L₂ u = (1 - Real.exp (-y)) ^ 2 * (L₂ / y) ^ 2 * Real.exp (-(y ^ 2 / L₂))) ∧
      (∀ {c : ℝ}, 0 < c → c < 2 →
        Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) ∧
      (∀ {c : ℝ}, 2 < c →
        Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (c * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0))) :=
  ⟨⟨fun hL₂ hu hreg => BallotBessel.MultiShell.comonotonic_window_energy_two_sided_asymptotic hL₂ hu hreg,
    BallotBessel.MultiShell.positive_moment_2sqrt2_sharp_lock⟩,
   BallotBessel.MultiShell.brw_geodesic_wall_sharp_dichotomy⟩

end

end BallotBessel.Paper
