/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Shared Statement-Surface Definitions (`BallotBessel.PaperDefs`)

Zero-local-import, proof-free definitions used on the user-facing statement surface of
`StatementBallotSqrt2.lean`, `StatementBarriers.lean`, `StatementStackR.lean`, and
`Headline.lean`. Every nontrivial-zero set, multiplicity weight, bulk predicate, and spacing
hypothesis is expressed directly via Mathlib's `riemannZeta`, `deriv riemannZeta`,
`analyticOrderAt`, `tsum`, and `finsum`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set

namespace BallotBessel.PaperDefs

noncomputable section

/-- Dyadic-scale zero-density logarithm `L_T(T) = log (T / (2π))`. -/
def L_T (T : ℝ) : ℝ := Real.log (T / (2 * Real.pi))

/-- Double logarithm `L_2(T) = log (log T)`. -/
def L_2 (T : ℝ) : ℝ := Real.log (Real.log T)

/-- Triple logarithm `L_3(T) = log (L_2(T))`. -/
def L_3 (T : ℝ) : ℝ := Real.log (L_2 T)

/-- Quadruple logarithm `L_4(T) = log (L_3(T))`. -/
def L_4 (T : ℝ) : ℝ := Real.log (L_3 T)

/-- Unit mean zero spacing `α₀(T) = 2π / L_T(T)`. -/
def alpha0 (T : ℝ) : ℝ := 2 * Real.pi / L_T T

/-- Multi-scale shift ceiling `b_max(T) = L_T(T) / (2π L_2(T))`. -/
def b_max (T : ℝ) : ℝ := L_T T / (2 * Real.pi * L_2 T)

/-- Raw-Mathlib Hadamard local repulsion log-product
`log C_n(1) = ∑'_{ρ ≠ ρ₀} m_ρ * log (1 + α₀(T)² / (Im ρ₀ - Im ρ)²)`. -/
def logC1 (T : ℝ) (ρ₀ : ℂ) : ℝ :=
  ∑' ρ : ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ),
    if (ρ : ℂ) = ρ₀ then (0 : ℝ)
    else ((analyticOrderAt riemannZeta (ρ : ℂ)).toNat : ℝ) *
      Real.log (1 + (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2)

/-- Raw-Mathlib Hadamard local repulsion product `C_n(1) = exp (log C_n(1))`. -/
def C1 (T : ℝ) (ρ₀ : ℂ) : ℝ := Real.exp (logC1 T ρ₀)

/-- Raw-Mathlib shifted Hadamard log-ratio `H_n(b)`. -/
def H_shift (T b : ℝ) (ρ₀ : ℂ) : ℝ :=
  (∑' ρ : ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ),
    ((analyticOrderAt riemannZeta (ρ : ℂ)).toNat : ℝ) *
      ((1 / 2 : ℝ) * Real.log ((((1 + b) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) /
        ((alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2)))) - Real.pi * b

/-- Raw-Mathlib repulsion-product bulk `B_2(T; C₀) = {simple ρ : C_n(1) ≤ C₀}`. -/
def B_2 (T C₀ : ℝ) : Set ℂ :=
  {ρ | ((riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) ∧
    (analyticOrderAt riemannZeta ρ).toNat = 1) ∧ C1 T ρ ≤ C₀}

/-- Raw-Mathlib multi-scale linear-shift bulk
`B_L(T; C₀, C₁) = {ρ ∈ B_2(T; C₀) : ∀ b ∈ [1, b_max(T)], H_n(b) / b ≤ C₁}`. -/
def B_L (T C₀ C₁ : ℝ) : Set ℂ :=
  {ρ | ρ ∈ B_2 T C₀ ∧ ∀ b : ℝ, 1 ≤ b → b ≤ b_max T → H_shift T b ρ / b ≤ C₁}

/-- Unfolded interval width `(b - a) / α₀(T) = (b - a) L_T(T) / (2π)`. -/
def unfoldedWidth (T a b : ℝ) : ℝ :=
  (b - a) / alpha0 T

/-- Top-sliver Calderón–Zygmund density threshold `M₀(T) = (L_3 T)^{1/5}`. -/
def topSliverM0 (T : ℝ) : ℝ :=
  (L_3 T) ^ (1 / 5 : ℝ)

/-- `ω_R`-damped cut Laplace integral over `α ∈ [η, 1/2]` at height `t`:
`L_η(ω_R; t) := ∫_η^{1/2} exp(-ω_R α / 2) * ‖ζ(1/2 + α + i t)‖^{-1} dα`. -/
def cutLaplaceIntegral (ω_R η t : ℝ) : ℝ :=
  ∫ α in η..(1 / 2 : ℝ),
    Real.exp (-(ω_R * α / 2)) *
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)

/-- Comonotonic rearrangement extremal profile
`y*(v, s) = √(s² + s * max 0 (v - (1/2) log(s + 1))) - s`. -/
def comonProfile (v s : ℝ) : ℝ :=
  Real.sqrt (s ^ 2 + s * max 0 (v - (1 / 2 : ℝ) * Real.log (s + 1))) - s

/-- Window scale width `R(L₂, u) = 8 L₂² / u²` for the truncated comonotonic field `F_com`. -/
def comonWinRadius (L₂ u : ℝ) : ℝ :=
  8 * L₂ ^ 2 / u ^ 2

/-- Truncated comonotonic extremal field `F_com(L₂, u; v, s)` supported on
`s ∈ [L₂ - R, L₂]` (`R = 8 L₂² / u²`) and `v ∈ [u, u + 10 L₂ / u]`. -/
def comonWinField (L₂ u v s : ℝ) : ℝ :=
  if s ∈ Set.Icc (L₂ - comonWinRadius L₂ u) L₂ ∧ v ∈ Set.Icc u (u + 10 * L₂ / u) then
    comonProfile v s
  else 0

/-- Windowed cut energy `E_comon(L₂, u)` of `F_com`. -/
def comonWinEnergy (L₂ u : ℝ) : ℝ :=
  ∫ v in u..(u + 10 * L₂ / u),
    Real.exp (-v) * (∫ s in (L₂ - comonWinRadius L₂ u)..L₂, Real.exp (comonWinField L₂ u v s)) ^ 2

/-- Branching-random-walk geodesic peak height `y(L₂, u) = √(L₂² + L₂ u) - L₂` solving
`2 y + y² / L₂ = u`. -/
def brwGeodesicY (L₂ u : ℝ) : ℝ :=
  Real.sqrt (L₂ ^ 2 + L₂ * u) - L₂

/-- Continuous BRW geodesic Laplace integral `L_geo(L₂, y) = ∫_0^{L₂} exp((y / L₂) s) ds`. -/
def brwGeodesicLaplace (L₂ y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L₂, Real.exp ((y / L₂) * s)

/-- BRW geodesic cut energy `E_geo(L₂, u) = exp(-u) * (L_geo(L₂, brwGeodesicY L₂ u))²`. -/
def brwGeodesicEnergy (L₂ u : ℝ) : ℝ :=
  Real.exp (-u) * (brwGeodesicLaplace L₂ (brwGeodesicY L₂ u)) ^ 2

/-- Elementary nonnegative Fejér triangle window on `[0, 1]` with unit integral and maximum `2`. -/
def fejerWindow (y : ℝ) : ℝ :=
  max 0 (2 - 4 * |y - 1 / 2|)

/-- Shifted Fejér triangle window `W(u) = fejerWindow (u - 1)` supported on `[1, 2]`. -/
def fejerWindowShifted (u : ℝ) : ℝ :=
  fejerWindow (u - 1)

/-- Dyadic shell Möbius Dirichlet polynomial `∑_{X₁ < n ≤ X₂} μ(n) n^{-1/2 - i t}`. -/
def shellPoly (X₁ X₂ t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊X₁⌋₊ ⌊X₂⌋₊,
    (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (n : ℂ) ^ (-(Complex.I * (t : ℂ)))

/-- Weighted shell Möbius Dirichlet polynomial on `(a X₁, b X₁]` (`X₁ = e^ω T₀ / (2π)`). -/
def shellPolyWeight (a b : ℝ) (V : ℝ → ℝ) (ω T₀ t : ℝ) : ℂ :=
  let X₁ : ℝ := Real.exp ω * T₀ / (2 * Real.pi)
  ∑ n ∈ Finset.Ioc ⌊a * X₁⌋₊ ⌊b * X₁⌋₊,
    (ArithmeticFunction.moebius n : ℂ) * ((V ((n : ℝ) / X₁) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (n : ℂ) ^ (-(Complex.I * (t : ℂ)))

/-- Fejér-windowed dyadic shell energy at scale `T₀` with shell parameter `c₀`. -/
def shellEnergySmooth (c₀ T₀ : ℝ) : ℝ :=
  ∫ t in T₀..(2 * T₀),
    (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
      ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2

/-- Stacked `R`-shell Möbius Dirichlet polynomial vector across log-scales `ω : Fin R → ℝ`. -/
def stackRShellVec {R : ℕ} (ω : Fin R → ℝ) (T₀ : ℝ) : Fin R → ℝ → ℂ :=
  fun r t => shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀ t

/-- Fejér-weighted `L²_W(ℂ^R)` squared norm of a stacked `R`-shell vector. -/
def stackREnergy {R : ℕ} (T₀ : ℝ) (f : Fin R → ℝ → ℂ) : ℝ :=
  (1 / T₀) * ∑ r : Fin R, ∫ t : ℝ, fejerWindowShifted (t / T₀) * ‖f r t‖ ^ 2

/-- Fejér-weighted `L²_W(ℂ^R)` sesquilinear inner product. -/
def stackRInner {R : ℕ} (T₀ : ℝ) (f g : Fin R → ℝ → ℂ) : ℂ :=
  ((1 / T₀ : ℝ) : ℂ) * ∑ r : Fin R, ∫ t : ℝ,
    (fejerWindowShifted (t / T₀) : ℂ) * f r t * starRingEnd ℂ (g r t)

/-- Minkowski circle-sum distance to `0` for cell radii `r : Fin m → ℝ`:
`d_B(r) = max(0, 2 max_j r_j - ∑_j r_j)`. -/
def minkowskiCellGap {m : ℕ} (r : Fin m → ℝ) : ℝ :=
  if hm : 0 < m then
    max 0 (2 * ((Finset.univ : Finset (Fin m)).image r).max'
      (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))) -
      ∑ j : Fin m, r j)
  else 0

/-- Smooth `C²` normalized bump on `[1/2, 1]`: `φ_FL(s) = 60 (2s - 1)² (2 - 2s)²`. -/
def phiFL (s : ℝ) : ℝ :=
  60 * (2 * s - 1) ^ 2 * (2 - 2 * s) ^ 2

/-- Smooth `ω`-averaging Fourier–Laplace kernel
`K_FL(ω_R, α, Δ) = ∫_{1/2}^1 φ_FL(s) exp(s ω_R (-α + i Δ)) ds`. -/
def kernelFL (ω_R α Δ : ℝ) : ℂ :=
  ∫ s in (1 / 2 : ℝ)..1,
    (phiFL s : ℂ) * Complex.exp ((s : ℂ) * ((ω_R : ℂ) * (-(α : ℂ) + (Δ : ℂ) * Complex.I)))

/-- The `δ_gap`-Hard-Gap condition on `[T₀ / 2, 3 T₀]`, stated directly in canonical Mathlib
primitives (`analyticOrderAt riemannZeta` and `deriv riemannZeta`): all critical-line zeros of
`riemannZeta` in `[T₀ / 2, 3 T₀]` are simple and pairwise separated by at least
`2π δ_gap / log(γ₂ / (2π))`. -/
def HardGap (δ_gap T₀ : ℝ) : Prop :=
  0 < δ_gap ∧ δ_gap ≤ 1 / 2 ∧ 4 * Real.pi < T₀ ∧
    (∀ γ : ℝ,
      T₀ / 2 ≤ γ → γ ≤ 3 * T₀ →
      riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 →
      (analyticOrderAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)).toNat = 1 ∧
      deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) ≠ 0) ∧
    (∀ γ₁ γ₂ : ℝ,
      T₀ / 2 ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ 3 * T₀ →
      riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I) = 0 →
      riemannZeta ((1 / 2 : ℂ) + (γ₂ : ℂ) * Complex.I) = 0 →
      2 * Real.pi * δ_gap / Real.log (γ₂ / (2 * Real.pi)) ≤ γ₂ - γ₁)

end

end BallotBessel.PaperDefs
