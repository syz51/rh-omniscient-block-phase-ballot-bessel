# Manuscript-to-Lean 4 Cross-Reference Index (`INDEX.md`)

All Lean declarations below are verified end-to-end from Mathlib (`leanprover/lean4:v4.36.0`) using only `[propext, Classical.choice, Quot.sound]`. Following strict originality accounting, **Table A** lists *only* the genuinely new flagship theorems proved in this paper (matching `lean/Statement*.lean`, `lean/comparator-*.json`, and `lean/Headline.lean` 1-to-1), while **Table B** separately catalogues the classical and external prerequisites re-formalized from Mathlib for end-to-end verification completeness.

## Table A — New Main Results (Comparator-Verified Flagship Theorems)

| Paper Result | Lean Declaration | Specification / Proof Shard | Comparator Config | Scope / Hypotheses |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 1.1** (Zero-Hard-Gap full-to-zero `[0, 1/2]` cut-Laplace obstruction down to $c > \sqrt{2}$, CZ-box `safeCut` reduction, top-sliver $s$-moment, strict separation past $2\sqrt{2}$ and $2$) | `BallotBessel.Paper.thm1_zero_hardgap_full_cut_sqrt2` (re-exported as `BallotBessel.Headline.headline_thm1_zero_hardgap_full_cut_sqrt2`) | [`StatementBallotSqrt2.lean`](StatementBallotSqrt2.lean) / [`SolutionBallotSqrt2.lean`](SolutionBallotSqrt2.lean) | [`comparator-ballot-sqrt2.json`](comparator-ballot-sqrt2.json) | **RH alone** (zero spacing/simplicity hypotheses) |
| **Theorem 1.2** (Sharp $2\sqrt{2}$ positive-moment comonotonic rearrangement lock passing all $1$-scale & $k$-scale Harper bounds, and sharp BRW geodesic wall at $2$) | `BallotBessel.Paper.thm2_positive_moment_lock_and_brw_wall` (re-exported as `BallotBessel.Headline.headline_thm2_positive_moment_lock_and_brw_wall`) | [`StatementBarriers.lean`](StatementBarriers.lean) / [`SolutionBarriers.lean`](SolutionBarriers.lean) | [`comparator-barriers.json`](comparator-barriers.json) | **Unconditional** |
| **Theorem 1.3** (Multi-shell $\omega$-projection unit-circle lock on sparse spike defects, Minkowski circle-sum gap & full-budget mesoscopic valley seal, fixed-grid discontinuous block-phase upgrade $\Delta_M \gg L_2^{-1}$, and Laplace-cancelled $\exp(C\sqrt{L_2})$ under $`S = o(1)`$) | `BallotBessel.Paper.thm3_stackr_unit_circle_and_fixed_grid` (re-exported as `BallotBessel.Headline.headline_thm3_stackr_unit_circle_and_fixed_grid`) | [`StatementStackR.lean`](StatementStackR.lean) / [`SolutionStackR.lean`](SolutionStackR.lean) | [`comparator-stackr.json`](comparator-stackr.json) | Unconditional (identities, $`\widetilde{\mathrm{ACUE}}`$, non-adaptive, valley seal, $`\mathcal{K}_{\mathrm{FL}}`$); **RH alone** (bulk $`B_{\mathrm{L}}`$); **RH + `HardGap`** (uniform $J_{-1}$, macro-separated spikes, fixed-grid, Laplace-cancelled — disclosed explicitly) |

*Note:* A strictly dominated Hard-Gap $2\sqrt{2}$ upper bound from intermediate development is intentionally excluded from Table A; $2\sqrt{2}$ appears in Table A solely as the sharp positive-moment barrier of Theorem 1.2.

## Table B — Known / Classical Prerequisites Formalized from Mathlib for Completeness

The following classical and previously published theorems are re-formalized directly from Mathlib inside [`BallotBessel/KnownExternalInputs.lean`](BallotBessel/KnownExternalInputs.lean) and axiom-audited in [`VerifyAxioms.lean`](VerifyAxioms.lean) so that the verification chain is 100% self-contained with zero unformalized analytic axioms. They are **excluded** from Table A, `Statement*.lean`, `comparator-*.json`, and novel theorem counts.

| Table B Pillar | Lean Declaration (`BallotBessel.KnownExternalInputs`) | Classical / Published Reference | Hypotheses |
| :--- | :--- | :--- | :--- |
| **B.1 — Ballot, Williams 3D Bessel, Killed Green, Khas'minskii & Girsanov** | `known_ballot_bessel_khas` | Williams (1974), Khas'minskii (1959), Girsanov (1960) | Unconditional |
| **B.2 — Two-Point Logarithmic Chowla & 2-Sided Plancherel Shell Covariance** | `known_tt25_chowla_shell_covariance` | Tao–Teräväinen (2025, `arXiv:2512.01739v2` Thm. 3.1(ii)); fixed $\omega$ fallback Tao (2016) | Unconditional |
| **B.3 — Short-Interval Exponential Sums for the Möbius Function** | `known_mrt15_short_exp_sum` | Matomäki–Radziwiłł–Tao (2015, 2020) | Unconditional |
| **B.4 — Weighted Ihara–Bass, Schur Inequality & Pilatte Spectral Decoupling** | `known_pilatte_decoupling` | Pilatte (2023, `arXiv:2310.19357v3`); Tao–Teräväinen (2025, Thm. 3.3) | Unconditional |
| **B.5 — Classical & Vinogradov–Korobov Zero-Free Regions & Non-Pretentiousness of $\mu$** | `known_vk_zfr_and_nonpretentious` | Classical / Vinogradov–Korobov (1958) | Unconditional |
| **B.6 — 1D Besicovitch & Calderón–Zygmund Covering, CCM Short-Interval Zero Count, Harper Negative Moments & ABR Gaussian Transfer** | `known_besicovitch_cz_harper_abr` | Besicovitch; Carneiro–Chandee–Milinovich (2013); Harper (2013); Arguin–Belius–Harper (2017) | Mixed (unconditional covering & Gaussian transfer; RH for CCM & Harper) |
