# Lean 4 Formalization (`lean/`)

This directory contains the self-contained, pure-Mathlib Lean 4 formalization (`leanprover/lean4:v4.36.0`) accompanying the manuscript [`paper/rh-omniscient-block-phase-ballot-bessel.pdf`](../paper/rh-omniscient-block-phase-ballot-bessel.pdf).

## Where to Start Auditing (5-Minute Entry Points)

1. **[`Headline.lean`](Headline.lean):** Two-minute entry point opening with five standalone readable `theorem` projections (`zero_hardgap_full_cut_sqrt2_closure`, `zero_hardgap_top_sliver_moment`, `comonotonic_positive_moment_lock_2sqrt2`, `brw_geodesic_wall_at_2`, `stackr_unit_circle_and_fixed_grid_upgrade`) whose full Mathlib types are visible inline, followed by all three full Table-A comparator re-exports (`Theorems 1.1–1.3`) stated directly in canonical Mathlib primitives (`riemannZeta`, `deriv riemannZeta`, `analyticOrderAt`, `finsum`) with zero custom zero-sum wrappers and a simultaneous non-vacuity `example` witness.
2. **Proof-free Comparator Specifications (Table A only):**
   - [`StatementBallotSqrt2.lean`](StatementBallotSqrt2.lean) / [`SolutionBallotSqrt2.lean`](SolutionBallotSqrt2.lean) / [`comparator-ballot-sqrt2.json`](comparator-ballot-sqrt2.json) (**Theorem 1.1** — Zero-Hard-Gap, RH-only $\sqrt{2}$ cut-Laplace closure);
   - [`StatementBarriers.lean`](StatementBarriers.lean) / [`SolutionBarriers.lean`](SolutionBarriers.lean) / [`comparator-barriers.json`](comparator-barriers.json) (**Theorem 1.2** — sharp $2\sqrt{2}$ positive-moment comonotonic lock & sharp BRW geodesic wall $2$);
   - [`StatementStackR.lean`](StatementStackR.lean) / [`SolutionStackR.lean`](SolutionStackR.lean) / [`comparator-stackr.json`](comparator-stackr.json) (**Theorem 1.3** — multi-shell unit-circle lock, mesoscopic valley seal, fixed-grid discontinuous upgrade, and Laplace-cancelled bound, with explicit `HardGap` scope disclosure).
3. **[`BallotBessel/PaperDefs.lean`](BallotBessel/PaperDefs.lean):** Shared proof-free statement-surface definitions.
4. **[`BallotBessel/KnownExternalInputs.lean`](BallotBessel/KnownExternalInputs.lean):** Strictly segregated Table-B formalized classical and external prerequisites (excluded from Table A and comparator counts).
5. **[`VerifyAxioms.lean`](VerifyAxioms.lean):** Prints `#print axioms` across all 17 audited declarations (3 Table-A comparator shards, 5 standalone + 3 full `Headline.lean` exports, and 6 Table-B pillars; standard Lean axioms `[propext, Classical.choice, Quot.sound]` only).
6. **[`INDEX.md`](INDEX.md)** and **[`DEPARTURES.md`](DEPARTURES.md):** 1-to-1 manuscript-to-Lean map (two-table Table A / Table B split) and complete representation audit (`Bucket B = 0`).

## Local Verification Commands

```bash
cd lean
lake exe cache get
lake build --wfail
lake env lean VerifyAxioms.lean
lake env leanchecker SolutionBallotSqrt2
lake env leanchecker SolutionBarriers
lake env leanchecker SolutionStackR
lake env leanchecker Headline
lake env leanchecker Solution
```

## Third-Party Licensing and Attributions

See [`NOTICE`](NOTICE) and [`LICENSE-APACHE`](LICENSE-APACHE) for exact commits and Apache-2.0 attributions of all minimal transitive upstream prerequisites (`anthropics/formal-math`, `PrimeNumberTheoremAnd`, `openai/math`, `teorth/expdb`, `google-deepmind/formal-papers`, and `AxiomMath/RiemannJensen`).
