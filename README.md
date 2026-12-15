# Maximum Coherence Length of Piecewise-Rigid Half-Integer Zeta Zero Lattices: Breaking the Positive-Moment and Branching-Random-Walk Walls via Ballot–Bessel Decomposition

[![Verification](https://github.com/syz51/rh-omniscient-block-phase-ballot-bessel/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/rh-omniscient-block-phase-ballot-bessel/actions/workflows/verify.yml) [![FLINT & PDF](https://github.com/syz51/rh-omniscient-block-phase-ballot-bessel/actions/workflows/verify-paper-flint.yml/badge.svg)](https://github.com/syz51/rh-omniscient-block-phase-ballot-bessel/actions/workflows/verify-paper-flint.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076608.svg)](https://doi.org/10.5281/zenodo.25076608) [![Hexagon](https://img.shields.io/badge/Hexagon-2612.02134-0969da.svg)](https://hexagonmath.org/2612.02134) [![License: MIT / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2F%20Apache--2.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/rh-omniscient-block-phase-ballot-bessel.pdf)** · **Hexagon:** [`hexagon:2612.02134`](https://hexagonmath.org/2612.02134) · [Lean 4 Headline Showcase (`lean/Headline.lean`)](lean/Headline.lean) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/StatementBallotSqrt2.lean`](lean/StatementBallotSqrt2.lean)), and 65-/95-digit FLINT/Arb benchmark suite.

---

## Mathematical Overview

Under the Riemann Hypothesis (RH), Montgomery's pair correlation theorem constrains normalized spacings of zeros of $\zeta(s)$ only for test functions supported in $[-1, 1]$, leaving open both the rigid **Alternative Hypothesis** (normalized spacings lying in $\frac{1}{2}\mathbb{Z}$) and Baluyot's smoothly drifting half-integer lattices. Once globally rigid Alternative-Hypothesis zero lattices are refuted Chowla-free and smoothly drifting / Gevrey lattices are constrained by perforated-box and strip shell-energy closures under RH alone ([Zenodo `10.5281/zenodo.25079658`](https://doi.org/10.5281/zenodo.25079658)), a natural quantitative question emerges:

> **How long can local half-integer spacing $\frac{1}{2}\mathbb{Z} + \theta_j$ persist before the zeros of $\zeta(s)$ must break phase, if the phase $\theta_j$ is allowed to jump discontinuously at block endpoints — even when those endpoints are chosen adaptively with full knowledge of all zeros?**

Because an adaptive adversary can place every phase reset precisely where $\lvert \zeta(\tfrac{1}{2} + it) \rvert$ is anomalously small, bounding the boundary reset error becomes an extreme-value problem for the log-correlated field $-\log \lvert \zeta(\tfrac{1}{2} + it) \rvert$. Letting $L_T = \log(T_0 / (2\pi))$ and $L_k = \log_k T_0$, this paper proves three flagship theorems (strictly listed in Table A of [`lean/INDEX.md`](lean/INDEX.md)):

### Theorem 1.1 — Zero-Hard-Gap Ballot–Bessel Obstruction Down to $\sqrt{2}$ (RH Alone)

Under **RH alone** (with zero spacing or simplicity hypotheses), for every $c > \sqrt{2}$ and every $\varepsilon > 0$, the full-to-zero $[0, \tfrac{1}{2}]$ cut Laplace energy vanishes below $\varepsilon$ for arbitrary $\Delta_M$-separated block cuts in $[T_0, 2T_0]$ down to

$$\Delta_M \ge \exp\!\left(c \sqrt{L_2 L_3}\right),$$

including cuts landing inside high-density Calderón–Zygmund boxes (handled via an injective bounded-displacement `safeCut` reduction) and the continuous-abscissa top-sliver $s$-moment on $[L_2 - 11 L_3, L_2]$. In the window $\sqrt{2} < c < 2$, this simultaneously beats both the $2\sqrt{2}$ positive-moment wall and the branching-random-walk geodesic wall $2$.

### Theorem 1.2 — Sharp $2\sqrt{2}$ Positive-Moment Lock and Sharp BRW Geodesic Wall $2$ (Unconditional)

Unconditionally:
- A truncated comonotonic rearrangement field satisfies **all** $1$-scale $L^{2p}$ and **all** $k$-scale Harper vertical positive-moment bounds while its cut energy scales as $(L_2^{9/2} / u^5)\exp(-u^2 / (4 L_2))$, diverging to $+\infty$ for every $0 < c < 2\sqrt{2}$ and decaying to $0$ at $c = 2\sqrt{2}$. Every positive-moment argument is thus sharply locked at $2\sqrt{2}$.
- The continuous branching-random-walk geodesic cut energy diverges for every $0 < c < 2$ and vanishes for every $c > 2$, demonstrating why pathwise Ballot / Williams 3D Bessel / Khas'minskii / Girsanov decompositions are genuinely required to cross both barriers down to $\sqrt{2}$.

### Theorem 1.3 — Multi-Shell Unit-Circle Lock, Mesoscopic Valley Seal, and Fixed-Grid Upgrade

Stacking $R$ well-separated dyadic Möbius Dirichlet shells into $L^2_W([T_0, 2T_0]; \mathbb{C}^R)$ yields:
1. Exact diagonal annihilation on unit-circle phase shifts ($`\lvert 1 - e^{-4\pi i \delta} \rvert^2 - 2\,\mathrm{Re}(1 - e^{-4\pi i \delta}) = 0`$), an exact Parseval residual floor $= 1$ on the finite $N$ Alternative Circular Unitary Ensemble $\widetilde{\mathrm{ACUE}}(N)$, unconditional non-adaptive shattering, RH-only multiscale-bulk $B_{\mathrm{L}}$ shattering, and (under RH + local $\delta$-Hard-Gap) uniform-budget and macro-separated sparse-spike shattering down to $L_T^{-1}\exp(-C\sqrt{L_2})$;
2. An exact Minkowski circle-sum gap and full $\Theta(L_T^{-1})$-budget mesoscopic balanced-pair saddle-valley seal (unconditional);
3. Under RH + local $\delta$-Hard-Gap, a fixed-grid discontinuous block-phase refutation down to $\Delta_M \gg L_2^{-1}$ via smooth $\omega$-averaging of a twice-differentiable Fourier–Laplace kernel;
4. Under RH + local $\delta$-Hard-Gap and an additional small-remainder condition $S = o(1)$, a Laplace-cancelled bound breaking the branching-random-walk barrier down to $\exp(C\sqrt{L_2})$.

All clauses requiring the local $\delta$-Hard-Gap spacing hypothesis are explicitly disclosed in both the manuscript and [`lean/StatementStackR.lean`](lean/StatementStackR.lean).

---

## Companion Preprints in This Series

- **Hard-Gap Gonek–Hejhal Negative Moments, Block-Phase Adjoint Conservation, and a Conditional Spectral-Realization Obstruction:** [Zenodo `10.5281/zenodo.24965521`](https://doi.org/10.5281/zenodo.24965521) · [`PALOMAR-2026-12-10-000026`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000026&version=1)
- **Critical $k = 1/2$ Negative Moments and Endpoint Large Deviations of $\zeta(s)$ Down to the Zero-Spacing Scale Under the Riemann Hypothesis:** [Zenodo `10.5281/zenodo.24990953`](https://doi.org/10.5281/zenodo.24990953) · [`PALOMAR-2026-12-09-000044`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000044&version=1)
- **Optimal-λ $B_2(C_0)$ $O(T)$ Closure, Peeled Shells, Shaved $(\log C_1)^4$ Harper Bounds, and Sharpness Examples for Gonek–Hejhal Negative Moments Under the Riemann Hypothesis:** [Zenodo `10.5281/zenodo.24996920`](https://doi.org/10.5281/zenodo.24996920)
- **Refutation of Rigid Alternative-Hypothesis Zero Lattices and Smooth-Drift Shell Closures Under the Riemann Hypothesis:** [Zenodo `10.5281/zenodo.25079658`](https://doi.org/10.5281/zenodo.25079658) · [GitHub](https://github.com/syz51/rh-zero-hardgap-alternative-hypothesis)

---

## Repository Structure & Multi-Kernel Verification

- **`paper/rh-omniscient-block-phase-ballot-bessel.{tex,pdf}`** & **`paper/references.bib`**: Complete `amsart` manuscript and verified bibliography (primary-source log in [`REFERENCES.md`](REFERENCES.md)).
- **`lean/`**: End-to-end Mathlib-closed Lean 4 library (`leanprover/lean4:v4.36.0`, zero `sorry` outside proof-free `Statement*.lean`, `Bucket B = 0` in [`lean/DEPARTURES.md`](lean/DEPARTURES.md), strict Table A vs. Table B split in [`lean/INDEX.md`](lean/INDEX.md)). Verified in `.github/workflows/verify.yml` across **five independent Lean kernels in three languages**:
  1. Official Lean 4 C++ kernel (`lake comparator` in Linux `bwrap` sandbox + `lake build --wfail` + `leanchecker` / `leanchecker-paranoid`),
  2. Rust `nanoda_bin` (inside sandboxed `lake comparator`),
  3. Rust `leanprover/con-ron` (`--verified`, Aeneas-verified),
  4. Lean `leanprover/con-leche` (`--verified`, formally verified consistency proof),
  5. Lean `digama0/lean4lean` (`--fresh` across all three Table-A `Solution*` shards).
- **`scripts/verify_flint.py`**: 65- and 95-digit FLINT/Arb ball-arithmetic numerical benchmark suite (`cd scripts && uv run python verify_flint.py`).

## Third-Party Licensing & Attributions

Original code is licensed under MIT ([`LICENSE`](LICENSE)); the manuscript PDF/LaTeX is licensed under CC-BY-4.0. Minimal transitive Lean 4 prerequisites under `lean/FormalMath/`, `lean/OpenAI/`, and `lean/PaperLib/` are distributed under Apache-2.0 ([`lean/LICENSE-APACHE`](lean/LICENSE-APACHE), [`lean/NOTICE`](lean/NOTICE)) with full attribution to `anthropics/formal-math`, `PrimeNumberTheoremAnd`, `openai/math` (`3344da59`, Apache-2.0), `teorth/expdb`, `google-deepmind/formal-papers`, and `AxiomMath/RiemannJensen`. Because Zenodo and Citation File Format schemas accept only a single top-level SPDX identifier, `.zenodo.json` and `CITATION.cff` declare `MIT`, while [`LICENSE`](LICENSE) records this composite MIT (code) / CC-BY-4.0 (manuscript) / Apache-2.0 (`lean/NOTICE` third-party modules) split.

## Acknowledgments and Transparency Disclosure

The author is an independent researcher who built and ran the AI-assisted research and formal-verification workflow (Gemini 4 Neon via Antigravity) and takes sole responsibility for this release and its verification pipeline. Large-language-model agents carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across five independent Lean 4 kernels in three programming languages, whose exact theorem statements can be audited directly in the companion Lean 4 specification files (`lean/Headline.lean` and `lean/Statement*.lean`).
