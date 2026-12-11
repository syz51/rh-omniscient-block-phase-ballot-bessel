/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Solution

/-!
# Standard-Axiom Audit (`VerifyAxioms.lean`)

Prints the exact axiom footprint of all three Table-A comparator-verified flagship theorems,
their five standalone and three full `Headline.lean` raw-Mathlib exports, and all six strictly
segregated Table-B formalized classical/external prerequisite pillars (17 audited declarations
total; expected subset of `{propext, Classical.choice, Quot.sound}`).
-/

-- Table A — Comparator-Verified Original Flagship Theorems (Shards 1–3)
#print axioms BallotBessel.Paper.thm1_zero_hardgap_full_cut_sqrt2
#print axioms BallotBessel.Paper.thm2_positive_moment_lock_and_brw_wall
#print axioms BallotBessel.Paper.thm3_stackr_unit_circle_and_fixed_grid

-- Table A — Zero-Custom-Def Raw-Mathlib Headline Showcase (5 Standalone Projections + 3 Full Re-Exports)
#print axioms BallotBessel.Headline.zero_hardgap_full_cut_sqrt2_closure
#print axioms BallotBessel.Headline.zero_hardgap_top_sliver_moment
#print axioms BallotBessel.Headline.comonotonic_positive_moment_lock_2sqrt2
#print axioms BallotBessel.Headline.brw_geodesic_wall_at_2
#print axioms BallotBessel.Headline.stackr_unit_circle_and_fixed_grid_upgrade
#print axioms BallotBessel.Headline.headline_thm1_zero_hardgap_full_cut_sqrt2
#print axioms BallotBessel.Headline.headline_thm2_positive_moment_lock_and_brw_wall
#print axioms BallotBessel.Headline.headline_thm3_stackr_unit_circle_and_fixed_grid

-- Table B — Formalized Known Classical & External Prerequisites (strictly excluded from Table A)
#print axioms BallotBessel.KnownExternalInputs.known_ballot_bessel_khas
#print axioms BallotBessel.KnownExternalInputs.known_tt25_chowla_shell_covariance
#print axioms BallotBessel.KnownExternalInputs.known_mrt15_short_exp_sum
#print axioms BallotBessel.KnownExternalInputs.known_pilatte_decoupling
#print axioms BallotBessel.KnownExternalInputs.known_vk_zfr_and_nonpretentious
#print axioms BallotBessel.KnownExternalInputs.known_besicovitch_cz_harper_abr
