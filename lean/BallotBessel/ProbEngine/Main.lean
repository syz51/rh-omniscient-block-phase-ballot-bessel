/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ProbEngine.BallotDensitySum
import BallotBessel.ProbEngine.BallotIntegration
import BallotBessel.ProbEngine.FullWidthL2

set_option autoImplicit false

/-!
# Master Barrel: Gaussian Walk / Ballot / Williams 3D Bessel / Green / Khas'minskii / Girsanov Engine (`B22BallotBesselKhas`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero proxies, zero analytic-bridge
`structure`s) formalization of the complete `785` Thm. 2B probabilistic engine for Paper B2-2
Unified (`standalone-formalization`, task `standalone-formalization`), exported cleanly for downstream
`785-2B2` (`standalone-formalization`, `B22OmniB1r3Sqrt2`):

1. **Pillar 1 — Gaussian Random Walk & Ballot First-Passage Density:**
   - Exact continuous `erfc` identity (`integral_firstPassageDensity_eq_erfc`) & Mills bound
     (`ballotMaxDensityCont_le`);
   - Discrete-time Gaussian walk cyclic-ballot bound (`discrete_ballot_tail_bound`);
   - Drifted joint first-max bound (`discrete_drifted_first_max_bound`) and summed ballot maximum
     density bound `≤ 256 (√K / y) exp(-2 y - y² / K)` (`discrete_ballot_max_density_sum`,
     `discrete_single_walk_max_density_sum`).
2. **Pillar 2 — Pre-Maximum Williams 3D Bessel Decomposition:**
   - Unit normalization of 3D Bessel radial density (`integral_bessel3Density_eq_one`);
   - Exact continuous first moment `E[L_Bes] = 4` (`williams_bessel_first_moment`) and second
     moment `E[L_Bes²] = 24 ≤ 32` (`williams_bessel_second_moment_exact`,
     `williams_bessel_second_moment_le_32`);
   - Uniform discrete-step pre-maximum conditional second moment `≤ 10^19`
     (`discrete_premax_cond_second_moment_le`).
3. **Pillar 3 — Post-Maximum Green Function, Khas'minskii Lemma, & Girsanov Last-Exit:**
   - Exact continuous killed Green supremum `2 (m + 1)²` (`green_supremum_eq`) & discrete Gaussian
     walk Green potential bound `≤ 4 (m + 5)²` (`discrete_green_potential_le`);
   - Genuine probabilistic Khas'minskii moment lemma `E_x[T_A^n] ≤ n! M_G^n`
     (`khasminskii_moment_bound`) & exponential tail `≤ 2 exp(-T / (2 M_G))`
     (`khasminskii_tail_bound`, `khasminskii_tail_cont_green`, `discrete_khasminskii_tail_bound`);
   - Exact `m = 3` global minimum `3 e³ / (512 π²) > 1 / 100` (`khasminskii_m3_global_min`);
   - Girsanov last-exit drift cancellation `e^s → e^{2(m+1)}` with convergent `∑ s^{-3/2} ≤ 3`
     (`girsanov_last_exit_cancellation`, `girsanov_last_exit_tsum_le`, `summable_inv_three_halves`,
     `girsanov_khasminskii_shell_tail`);
   - Uniform post-maximum conditional `L²` bound `≤ 13` (`discrete_postmax_cond_second_moment_le`)
     and full-width `W_b = L_b / e^{M_b}` `L²` bound `≤ 2 (10^19 + 13)`
     (`discrete_full_width_L2_bound`).
4. **Pillar 4 — Sharp `√2 √(L₂ L₃)` Ballot Integration & 4-Tier Ladder:**
   - Exact sharp threshold `L₂^{1/2 - a²} → 0 ↔ a > 1 / √2` (`ballot_rpow_tendsto_zero_iff`,
     `ballotTailIntegral_tendsto_zero_of_gt`, `ballotTailIntegral_tendsto_atTop_of_lt`);
   - Discrete-bin sum comparison (`discrete_ballot_bin_sum_bound`), omniscient `B1-r3` closure
     (`b1r3_sqrt2_energy_closure`), and 4-tier ladder `4 → 2√2 → 2 → √2` (`b1r3_four_tier_ladder`).
-/

namespace BallotBessel.ProbEngine

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators
open MultiscaleBulk.Obstructions

/-- **Master Bundle (`b22_ballot_bessel_khas_master_bundle`):**
Single-theorem export of the complete `785` Thm. 2B probabilistic engine (Ballot First-Passage,
Williams 3D Bessel, Green / Khas'minskii / Girsanov Last-Exit, and Sharp `√2 √(L₂ L₃)` Ballot
Integration) at `Bucket B = 0` pure Mathlib for downstream `785-2B2` (`standalone-formalization`). -/
theorem b22_ballot_bessel_khas_master_bundle :
    -- Pillar 1: Continuous `erfc` identity + discrete summed ballot maximum density
    (∀ {y L₂ : ℝ}, 0 < y → 0 < L₂ →
      ∫ s in Ioo 0 L₂, firstPassageDensity y s = 2 * stdGaussTail (Real.sqrt 2 * y / Real.sqrt L₂))
    ∧ (∀ {K : ℕ} {y : ℝ}, 1 ≤ K → Real.sqrt (2 * (K : ℝ)) ≤ y →
        ∑ kStar ∈ Finset.Icc 1 K,
          ENNReal.ofReal (Real.exp (kStar : ℝ)) *
            stdWalkMeasure K {z | firstMaxAt 1 z kStar ∧ driftedWalk 1 z kStar ∈ Ico y (y + 1)} ≤
          ENNReal.ofReal (256 * (Real.sqrt (K : ℝ) / y) * Real.exp (-2 * y - y ^ 2 / (K : ℝ))))
    -- Pillar 2: Williams 3D Bessel moments `E[L_Bes] = 4`, `E[L_Bes²] ≤ 32`, discrete pre-max `L² ≤ 10^19`
    ∧ (∫ r in Ioi (0 : ℝ), Real.exp (-r) * bessel3Green0 r = 4)
    ∧ (2 * ∫ r₁ in Ioi (0 : ℝ), Real.exp (-r₁) * bessel3Green0 r₁ *
        (∫ r₂ in Ioi (0 : ℝ), Real.exp (-r₂) * bessel3Green r₁ r₂) ≤ 32)
    ∧ (∀ {kStar : ℕ}, 1 ≤ kStar →
        (∫⁻ z, ({z : Fin kStar → ℝ | ∀ j < kStar, driftedWalk 1 z j < driftedWalk 1 z kStar}).indicator
            (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (kStar + 1),
              Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2)) z
          ∂(stdWalkMeasure kStar)) /
        stdWalkMeasure kStar {z | ∀ j < kStar, driftedWalk 1 z j < driftedWalk 1 z kStar} ≤
          ENNReal.ofReal ((10 : ℝ) ^ 19))
    -- Pillar 3: Green supremum `2(m+1)²`, discrete Khas'minskii tail, `m = 3` min `> 1/100`,
    -- Girsanov last-exit cancellation, and full-width `W_b = L_b / e^{M_b}` `L²` bound
    ∧ (∀ {m : ℝ}, -1 ≤ m →
        sSup ((fun x : ℝ => ∫ y in (-m)..1, killedGreen x y) '' Iic 1) = 2 * (m + 1) ^ 2)
    ∧ (∀ {m : ℝ}, 0 ≤ m → ∀ (N : ℕ) (x T : ℝ),
        stdWalkMeasure N {z | T ≤ killedOccTime (Icc (-m) 1) x N z} ≤
          ENNReal.ofReal (2 * Real.exp (-T / (8 * (m + 5) ^ 2))))
    ∧ ((∀ m : ℕ, 3 * Real.exp 3 / (512 * Real.pi ^ 2) ≤
          3 * Real.exp (m : ℝ) / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 4))
        ∧ (1 / 100 : ℝ) < 3 * Real.exp 3 / (512 * Real.pi ^ 2))
    ∧ (∀ {s : ℕ} {m : ℝ}, 1 ≤ s → 0 ≤ m →
        ENNReal.ofReal (Real.exp (s : ℝ)) *
          stdWalkMeasure s {z | (∀ j ∈ Finset.Icc 1 s, driftedWalk 1 z j < 1) ∧
            driftedWalk 1 z s ∈ Ioc (-(m + 1)) (-m)} ≤
          ENNReal.ofReal (540 * (m + 4) * Real.exp (2 * (m + 1)) / ((s : ℝ) ^ (3 / 2 : ℝ))))
    ∧ (∀ {K kStar : ℕ}, 1 ≤ kStar → kStar ≤ K →
        (∫⁻ z, ({z : Fin K → ℝ | firstMaxAt 1 z kStar}).indicator
            (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range (K + 1),
              Real.exp (driftedWalk 1 z j - driftedWalk 1 z kStar)) ^ 2)) z
          ∂(stdWalkMeasure K)) /
        stdWalkMeasure K {z | firstMaxAt 1 z kStar} ≤
          ENNReal.ofReal (2 * ((10 : ℝ) ^ 19 + 13)))
    -- Pillar 4: Sharp `√2 √(L₂ L₃)` threshold iff `a > 1/√2` & 4-tier ladder `4 → 2√2 → 2 → √2`
    ∧ (∀ a : ℝ, 0 < a →
        (Tendsto (fun L₂ : ℝ => L₂ ^ ((1 / 2 : ℝ) - a ^ 2)) atTop (𝓝 0) ↔ 1 / Real.sqrt 2 < a))
    ∧ (∀ {c : ℝ}, Real.sqrt 2 < c → ∀ C_bulk C_tail : ℝ,
        let a : ℝ := (c + Real.sqrt 2) / 4
        1 / Real.sqrt 2 < a ∧ 2 * a < c
        ∧ Tendsto (fun L₂ : ℝ =>
            C_bulk * Real.exp (-c * Real.sqrt (L₂ * Real.log L₂)) *
              Real.exp (2 * (a * Real.sqrt (L₂ * Real.log L₂)))) atTop (𝓝 0)
        ∧ Tendsto (fun L₂ : ℝ =>
            C_tail * ballotTailIntegral L₂ (a * Real.sqrt (L₂ * Real.log L₂))) atTop (𝓝 0)) :=
  ⟨fun hy hL₂ => integral_firstPassageDensity_eq_erfc hy hL₂,
   fun hK hy => discrete_ballot_max_density_sum hK hy,
   williams_bessel_first_moment,
   williams_bessel_second_moment_le_32,
   fun hk => discrete_premax_cond_second_moment_le hk,
   fun hm => green_supremum_eq hm,
   fun hm N x T => discrete_khasminskii_tail_bound hm N x T,
   khasminskii_m3_global_min,
   fun hs hm => girsanov_last_exit_cancellation hs hm,
   fun hk1 hkK => discrete_full_width_L2_bound hk1 hkK,
   fun _ ha => ballot_rpow_tendsto_zero_iff ha,
   fun hc C_bulk C_tail => b1r3_sqrt2_energy_closure hc C_bulk C_tail⟩

/-- Concrete non-vacuity witness for `Main`: instantiates the master bundle across all four
pillars (exact `erfc` identity at `y = 2, L₂ = 4`, Williams moments `4` and `≤ 32`, Green
supremum `32` at `m = 3`, `m = 3` global min `> 1 / 100`, full-width `L²` bound at `K = 2, k_* = 1`,
and sharp `a > 1/√2` threshold at `a = 1`). -/
example :
    (∫ s in Ioo (0 : ℝ) 4, firstPassageDensity 2 s = 2 * stdGaussTail (Real.sqrt 2 * 2 / Real.sqrt 4))
    ∧ (∫ r in Ioi (0 : ℝ), Real.exp (-r) * bessel3Green0 r = 4)
    ∧ (sSup ((fun x : ℝ => ∫ y in (-(3 : ℝ))..1, killedGreen x y) '' Iic 1) = 32)
    ∧ ((1 / 100 : ℝ) < 3 * Real.exp 3 / (512 * Real.pi ^ 2))
    ∧ ((∫⁻ z, ({z : Fin 2 → ℝ | firstMaxAt 1 z 1}).indicator
          (fun z => ENNReal.ofReal ((∑ j ∈ Finset.range 3,
            Real.exp (driftedWalk 1 z j - driftedWalk 1 z 1)) ^ 2)) z
        ∂(stdWalkMeasure 2)) /
        stdWalkMeasure 2 {z | firstMaxAt 1 z 1} ≤
          ENNReal.ofReal (2 * ((10 : ℝ) ^ 19 + 13)))
    ∧ (Tendsto (fun L₂ : ℝ => L₂ ^ ((1 / 2 : ℝ) - (1 : ℝ) ^ 2)) atTop (𝓝 0) ↔ 1 / Real.sqrt 2 < 1) := by
  have hb := b22_ballot_bessel_khas_master_bundle
  refine ⟨hb.1 (by norm_num) (by norm_num), hb.2.2.1, ?_, hb.2.2.2.2.2.2.2.1.2,
    hb.2.2.2.2.2.2.2.2.2.1 (K := 2) (kStar := 1) le_rfl (by norm_num),
    hb.2.2.2.2.2.2.2.2.2.2.1 1 zero_lt_one⟩
  have hg := hb.2.2.2.2.2.1 (m := (3 : ℝ)) (by norm_num)
  norm_num at hg; exact hg

end BallotBessel.ProbEngine
