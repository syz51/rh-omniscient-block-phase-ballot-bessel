/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import FormalMath.Zeta23.Statement.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Barrier 1 Hard-Gap Closure — Tier-1 Core Definitions (`T1_Defs`)

Defines the core analytic objects for Wave 23A (`companion-result`) directly against standard Mathlib
definitions (`riemannZeta`, `RiemannHypothesis`, `Zeta23.IsNontrivialZero`, Bochner/interval
integrals, and `tsum`):
- `HardGap` on `[T₀ / 2, 3 * T₀]` and quarter-gap safe set `E_gap`,
- `κ`, `C2`, and the Carneiro–Chandee weight series `w_lambda`,
- `UncorrelatedBlockPhaseModel` (with `supp(ν) ⊆ [-1/4, 1/4]` and `v_max < 1`),
- Negative continuous/discrete moments `I_neg` and `J_neg`,
- The bridge `riemannHypothesis_imp_nontrivialZero_re_half`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set

namespace HardGapBarrier1

noncomputable section

/-! ## 1. Hard-Gap Condition and Safe Set -/

/-- Local mean zero spacing `h_0(t) = 2π / log(t / (2π))` for `t > 2π`. -/
def meanZeroSpacing (t : ℝ) : ℝ :=
  2 * Real.pi / Real.log (t / (2 * Real.pi))

/-- The `δ_gap`-Hard-Gap condition on `[T₀ / 2, 3 * T₀]`: all critical-line zeros
`1/2 + i γ` of `riemannZeta` in `[T₀ / 2, 3 * T₀]` are simple (`zeroMult = 1` and `ζ'(ρ) ≠ 0`),
and any two distinct critical-line zeros `1/2 + i γ₁`, `1/2 + i γ₂` in `[T₀ / 2, 3 * T₀]` are
separated by at least `2π δ_gap / log(γ₂ / (2π))`. -/
def HardGap (δ_gap T₀ : ℝ) : Prop :=
  0 < δ_gap ∧ δ_gap ≤ 1 / 2 ∧ 4 * Real.pi < T₀ ∧
    (∀ γ : ℝ,
      T₀ / 2 ≤ γ → γ ≤ 3 * T₀ →
      riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 →
      Zeta23.zeroMult ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 1 ∧
      deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) ≠ 0) ∧
    (∀ γ₁ γ₂ : ℝ,
      T₀ / 2 ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ 3 * T₀ →
      riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I) = 0 →
      riemannZeta ((1 / 2 : ℂ) + (γ₂ : ℂ) * Complex.I) = 0 →
      2 * Real.pi * δ_gap / Real.log (γ₂ / (2 * Real.pi)) ≤ γ₂ - γ₁)

/-- The quarter-gap safe set `E_gap(δ_gap, T₀) ⊆ [T₀, 2 * T₀]`: ordinates `t` separated from
every critical-line zero ordinate `γ` of `riemannZeta` by at least
`(1 / 4) * (2π δ_gap / log(t / (2π)))`. -/
def E_gap (δ_gap T₀ : ℝ) : Set ℝ :=
  {t : ℝ | T₀ ≤ t ∧ t ≤ 2 * T₀ ∧
    ∀ γ : ℝ, riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 →
      (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / Real.log (t / (2 * Real.pi))) ≤ |t - γ|}

/-! ## 2. Carneiro–Chandee Parameters and Weight Series -/

/-- The Hard-Gap Euler slope parameter `κ(δ_gap) = (1 - δ_gap) / (2 δ_gap)`. -/
def κ (δ_gap : ℝ) : ℝ :=
  (1 - δ_gap) / (2 * δ_gap)

/-- The Hard-Gap Carneiro–Chandee prime-sum constant
`C₂(λ; δ_gap) = κ(δ_gap) * λ + log(1 / (1 - e^{-λ}))`. -/
def C2 (lam δ_gap : ℝ) : ℝ :=
  κ δ_gap * lam + Real.log (1 / (1 - Real.exp (-lam)))

/-- The `j`-th summand of the Carneiro–Chandee weight series `w_λ(u)` prior to the prefactor
`u * e^{-λ u}`. -/
def w_lambda_term (lam u : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * Real.exp (-(lam * (j : ℝ))) *
    (1 / (u + (j : ℝ)) - Real.exp (-(2 * lam * (1 - u))) / ((j : ℝ) + 2 - u))

/-- The Carneiro–Chandee majorant weight
`w_λ(u) = u e^{-λ u} ∑_{j=0}^∞ (j + 1) e^{-λ j} (1 / (u + j) - e^{-2λ(1 - u)} / (j + 2 - u))`. -/
def w_lambda (lam u : ℝ) : ℝ :=
  u * Real.exp (-(lam * u)) * ∑' j : ℕ, w_lambda_term lam u j

/-! ## 3. Uncorrelated Block-Phase Model (`MAJ-1` & `MIN-3`) -/

/-- Characteristic-function variance deficit `v₁(ν; α) = 1 - ‖∫ e^{2π i α θ} dν(θ)‖²`
of a block-phase probability measure `ν` on `ℝ`. -/
def blockPhaseVar (ν : Measure ℝ) (α : ℝ) : ℝ :=
  1 - ‖∫ θ : ℝ, Complex.exp ((2 * Real.pi * α * θ : ℝ) * Complex.I) ∂ν‖ ^ 2

/-- An uncorrelated block-phase `1/2 · ℤ` phase-distribution model (Stage-0 `MAJ-1` & `MIN-3`
compliant, decoupled from block length `M ≥ 1` so `T_eff` is quantified uniformly over all
`M ∈ [1, ∞]`): a probability measure `ν` supported inside `[-1/4, 1/4]`, uniform spectral-gap
ceiling `v_max < 1` on `α ∈ [0, 1]`, and strictly positive jump variance `v₁ = v₁(ν; 1) > 0`. -/
structure UncorrelatedBlockPhaseModel where
  /-- Block-phase probability distribution `ν` on `ℝ`. -/
  ν : Measure ℝ
  /-- `ν` is a probability measure. -/
  hprob : IsProbabilityMeasure ν
  /-- Support containment `supp(ν) ⊆ [-1/4, 1/4]` (`MIN-3`). -/
  hsupp : ν (Set.Icc (-(1 / 4 : ℝ)) (1 / 4))ᶜ = 0
  /-- Uniform upper bound `v_max < 1` on `v₁(ν; α)` for `α ∈ [0, 1]` (excludes `0 ∈ σ_ess(L*)`). -/
  v_max : ℝ
  /-- Strict contraction ceiling `v_max < 1`. -/
  hv_max_lt_one : v_max < 1
  /-- Uniform spectral bound `0 ≤ v₁(ν; α) ≤ v_max` for all `α ∈ [0, 1]`. -/
  hv_alpha_le : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ blockPhaseVar ν α ∧ blockPhaseVar ν α ≤ v_max
  /-- Strictly positive jump variance `v₁ = v₁(ν; 1) > 0`. -/
  hv1_pos : 0 < blockPhaseVar ν 1

/-- Jump variance `v₁ := v₁(ν; 1)` of an `UncorrelatedBlockPhaseModel`. -/
def UncorrelatedBlockPhaseModel.v1 (m : UncorrelatedBlockPhaseModel) : ℝ :=
  blockPhaseVar m.ν 1

lemma UncorrelatedBlockPhaseModel.v1_pos (m : UncorrelatedBlockPhaseModel) : 0 < m.v1 :=
  m.hv1_pos

lemma UncorrelatedBlockPhaseModel.v1_le_vmax (m : UncorrelatedBlockPhaseModel) :
    m.v1 ≤ m.v_max :=
  (m.hv_alpha_le 1 ⟨by norm_num, le_rfl⟩).2

lemma UncorrelatedBlockPhaseModel.v1_lt_one (m : UncorrelatedBlockPhaseModel) : m.v1 < 1 :=
  lt_of_le_of_lt m.v1_le_vmax m.hv_max_lt_one

/-! ## 4. Negative Moments `I_neg` and `J_neg` -/

/-- Continuous shifted negative `2k`-th moment of `ζ` on `[T₀, 2 * T₀]`:
`I_{-k}(α, T₀) = (1 / T₀) ∫_{T₀}^{2 T₀} |ζ(1/2 + α + i t)|^{-2k} dt`. -/
def I_neg (k α T₀ : ℝ) : ℝ :=
  (1 / T₀) * ∫ t in T₀..(2 * T₀),
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k))

/-- Discrete Gonek–Hejhal negative `2k`-th moment of `ζ'` over nontrivial zeros in `(T₀, 2 T₀]`:
`J_{-k}(T₀) = ∑_{T₀ < γ ≤ 2 T₀} |ζ'(ρ)|^{-2k}`. -/
def J_neg (k T₀ : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ Zeta23.zerosIn T₀ (2 * T₀), ‖deriv riemannZeta ρ‖ ^ (-(2 * k))

/-! ## 5. Bridge to Mathlib's `RiemannHypothesis` -/

/-- 1-line bridge from Mathlib's `RiemannHypothesis` to `Zeta23.IsNontrivialZero`:
every nontrivial zero of `riemannZeta` in the critical strip lies on `Re(ρ) = 1/2`. -/
theorem riemannHypothesis_imp_nontrivialZero_re_half :
    RiemannHypothesis → ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → ρ.re = 1 / 2 :=
  fun hRH ρ h => hRH ρ h.1 h.not_trivial.1 h.not_trivial.2

end

/-! ## 6. Concrete Non-Vacuity Witnesses -/

/-- Concrete evaluation witness: `κ(1/2) = 1/2` and `κ(1/4) = 3/2`. -/
example : κ (1 / 2) = 1 / 2 ∧ κ (1 / 4) = 3 / 2 := by
  unfold κ
  norm_num

/-- Concrete bridge witness: `riemannHypothesis_imp_nontrivialZero_re_half` applies to any
critical-strip zero. -/
example (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    ρ.re = 1 / 2 :=
  riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hρ

/-- Concrete `UncorrelatedBlockPhaseModel` witness: symmetric 2-point `BH(1/4)` measure
`ν = (1/2) δ_{-1/8} + (1/2) δ_{+1/8}` supported in `[-1/4, 1/4]` with `v₁(α) = sin²(π α / 4) ≤ 1/2 < 1`. -/
example : Nonempty UncorrelatedBlockPhaseModel := by
  let ν₀ : Measure ℝ :=
    (1 / 2 : ENNReal) • Measure.dirac (-(1 / 8 : ℝ)) + (1 / 2 : ENNReal) • Measure.dirac (1 / 8 : ℝ)
  have hprob : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    simp only [ν₀, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    exact ENNReal.add_halves 1
  have hsupp : ν₀ (Set.Icc (-(1 / 4 : ℝ)) (1 / 4))ᶜ = 0 := by
    simp only [ν₀, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply', measurableSet_Icc.compl, Set.indicator_apply, mem_compl_iff, mem_Icc]
    have h1 : ¬¬(-(1 / 4 : ℝ) ≤ -(1 / 8) ∧ -(1 / 8 : ℝ) ≤ 1 / 4) := by norm_num
    have h2 : ¬¬(-(1 / 4 : ℝ) ≤ 1 / 8 ∧ (1 / 8 : ℝ) ≤ 1 / 4) := by norm_num
    rw [ite_eq_right (by simpa using h1), ite_eq_right (by simpa using h2)]
    simp
  have hint : ∀ α : ℝ,
      ∫ θ : ℝ, Complex.exp ((2 * Real.pi * α * θ : ℝ) * Complex.I) ∂ν₀ =
        (Real.cos (Real.pi * α / 4) : ℂ) := by
    intro α
    have hf : Integrable (fun θ : ℝ => Complex.exp ((2 * Real.pi * α * θ : ℝ) * Complex.I))
        ((1 / 2 : ENNReal) • Measure.dirac (-(1 / 8 : ℝ))) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hg : Integrable (fun θ : ℝ => Complex.exp ((2 * Real.pi * α * θ : ℝ) * Complex.I))
        ((1 / 2 : ENNReal) • Measure.dirac (1 / 8 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [show ν₀ = (1 / 2 : ENNReal) • Measure.dirac (-(1 / 8 : ℝ)) +
        (1 / 2 : ENNReal) • Measure.dirac (1 / 8 : ℝ) from rfl]
    rw [integral_add_measure hf hg, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul,
      Complex.ofReal_cos, Complex.cos]
    have harg1 : (2 * (Real.pi : ℂ) * (α : ℂ) * -(1 / 8 : ℂ)) * Complex.I =
        -((Real.pi : ℂ) * (α : ℂ) / 4) * Complex.I := by ring
    have harg2 : (2 * (Real.pi : ℂ) * (α : ℂ) * (1 / 8 : ℂ)) * Complex.I =
        ((Real.pi : ℂ) * (α : ℂ) / 4) * Complex.I := by ring
    push_cast
    rw [harg1, harg2]
    ring
  have hvar : ∀ α : ℝ, blockPhaseVar ν₀ α = Real.sin (Real.pi * α / 4) ^ 2 := by
    intro α
    rw [blockPhaseVar, hint α, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * α / 4)
    linarith
  refine ⟨⟨ν₀, hprob, hsupp, 3 / 4, by norm_num, ?_, ?_⟩⟩
  · intro α hα
    rw [hvar α]
    refine ⟨sq_nonneg _, ?_⟩
    have h0 : 0 ≤ Real.pi * α / 4 := by positivity [Real.pi_pos, hα.1]
    have h1 : Real.pi * α / 4 ≤ Real.pi / 4 := by
      have := hα.2
      nlinarith [Real.pi_pos]
    have hsin : Real.sin (Real.pi * α / 4) ≤ Real.sin (Real.pi / 4) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · exact h1
    have hsin0 : 0 ≤ Real.sin (Real.pi * α / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    rw [Real.sin_pi_div_four] at hsin
    have hsq : Real.sin (Real.pi * α / 4) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 :=
      pow_le_pow_left₀ hsin0 hsin 2
    have hhalf : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  · rw [hvar 1]
    have hpi4 : Real.pi * 1 / 4 = Real.pi / 4 := by ring
    rw [hpi4, Real.sin_pi_div_four]
    positivity

end HardGapBarrier1
