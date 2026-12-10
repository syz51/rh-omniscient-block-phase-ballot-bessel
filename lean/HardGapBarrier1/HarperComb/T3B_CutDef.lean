/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_CertsAndSeam

/-!
# Track 3B — Literal `11C` Periodic Cut-Sum Energy Definition (`T3B_CutDef`)

Defines the literal `11C` periodic cut-sum energy `E_cut m δ_gap β M T₀` shared between
`T3B_PeriodicComb` (`1 ≤ M ≤ T₀^{3/20}`) and `T3B_PointwiseLittlewood` (`M > T₀^{3/20}`):
- `cutLogT T₀ := log (T₀ / (2 π))`, `cutSpacing M T₀ := 2 π M / cutLogT T₀`, `cutEta T₀ := π / cutLogT T₀`.
- `cutIndices M T₀`: integer cut indices `b ≥ 1` with `T₀ < b * Δ_M ≤ 2 T₀`, with exact cardinality
  bound `cutIndices_card_le` (`≤ T₀ * cutLogT T₀ / (π * M)`) valid for ALL `M ≥ 1`.
- `cutShellAmp β T₀ τ`: `11C` contour-shifted shell amplitude `∫_{0}^{1/4} (log T₀)^{-β α} ‖ζ(1/2 + α + i τ)‖⁻¹ dα`.
- `E_cut m δ_gap β M T₀`: jump-variance weighted `η`-averaged cut sum over `E_gap δ_gap T₀`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1

namespace HardGapBarrier1.HarperComb

noncomputable section

/-- Local log-density `L_{T₀} = log (T₀ / (2 π))`. -/
def cutLogT (T₀ : ℝ) : ℝ :=
  Real.log (T₀ / (2 * Real.pi))

/-- Block cut spacing `Δ_M = 2 π M / L_{T₀}`. -/
def cutSpacing (M T₀ : ℝ) : ℝ :=
  2 * Real.pi * M / cutLogT T₀

/-- Half-width `η = π / L_{T₀}` of the local cut-averaging window (`2 η = Δ_M / M`). -/
def cutEta (T₀ : ℝ) : ℝ :=
  Real.pi / cutLogT T₀

/-- Cut indices `b ≥ 1` whose cut ordinates `t_b = b * Δ_M` lie in `(T₀, 2 T₀]`. -/
def cutIndices (M T₀ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (2 * T₀ / cutSpacing M T₀) + 1)).filter
    (fun b => T₀ < (b : ℝ) * cutSpacing M T₀ ∧ (b : ℝ) * cutSpacing M T₀ ≤ 2 * T₀)

/-- `11C` contour-shifted shell amplitude `A_cut(β, T₀, τ) = ∫_0^{1/4} (log T₀)^{-β α} ‖ζ(1/2 + α + i τ)‖⁻¹ dα`. -/
def cutShellAmp (β T₀ τ : ℝ) : ℝ :=
  ∫ α in Set.Icc (0 : ℝ) (1 / 4),
    (Real.log T₀) ^ (-(β * α)) *
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖⁻¹

/-- Phase-jump variance `𝔼[‖e^{4π i θ₂} - e^{4π i θ₁}‖²]` of an `UncorrelatedBlockPhaseModel`. -/
def jumpVar (m : UncorrelatedBlockPhaseModel) : ℝ :=
  ∫ p : ℝ × ℝ,
    ‖Complex.exp ((4 * Real.pi * p.2 : ℝ) * Complex.I) -
      Complex.exp ((4 * Real.pi * p.1 : ℝ) * Complex.I)‖ ^ 2 ∂(m.ν.prod m.ν)

/-- Literal `11C` cut-sum energy `E_cut(m, δ_gap, β, M, T₀)`:
`jumpVar(m) * (1 / T₀) * ∑_{b ∈ cutIndices(M, T₀)} (1 / (2 η)) ∫_{t_b - η}^{t_b + η} 1_{E_gap}(τ) A_cut(β, T₀, τ)² dτ`. -/
def E_cut (m : UncorrelatedBlockPhaseModel) (δ_gap β M T₀ : ℝ) : ℝ :=
  jumpVar m * ((1 / T₀) *
    ∑ b ∈ cutIndices M T₀,
      (1 / (2 * cutEta T₀)) *
        ∫ τ in Set.Icc ((b : ℝ) * cutSpacing M T₀ - cutEta T₀)
            ((b : ℝ) * cutSpacing M T₀ + cutEta T₀),
          if τ ∈ E_gap δ_gap T₀ then (cutShellAmp β T₀ τ) ^ 2 else 0)

lemma cutLogT_pos {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀) : 0 < cutLogT T₀ := by
  unfold cutLogT
  apply Real.log_pos
  rw [one_lt_div (by positivity)]
  have h1 : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
  have h3 : (8 : ℝ) < Real.exp (Real.exp 1) := by
    have hsq : Real.exp (2.7 : ℝ) ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])
    have he2 : (7.3 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith [Real.exp_one_gt_d9]
    have he07 : (1.7 : ℝ) ≤ Real.exp (0.7 : ℝ) := by linarith [Real.add_one_le_exp (0.7 : ℝ)]
    have hmul : Real.exp 2 * Real.exp (0.7 : ℝ) = Real.exp (2.7 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 2, Real.exp_pos (0.7 : ℝ)]
  linarith

lemma cutLogT_le_log {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀) :
    cutLogT T₀ ≤ Real.log T₀ := by
  unfold cutLogT
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  exact Real.log_le_log (by positivity) (div_le_self hT_pos.le (by linarith [Real.pi_gt_three]))

lemma cutSpacing_pos {M T₀ : ℝ} (hM : 0 < M) (hT : Real.exp (Real.exp 1) < T₀) :
    0 < cutSpacing M T₀ := by
  unfold cutSpacing; exact div_pos (by positivity) (cutLogT_pos hT)

lemma cutEta_pos {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀) : 0 < cutEta T₀ := by
  unfold cutEta; exact div_pos Real.pi_pos (cutLogT_pos hT)

lemma cutIndices_card_le {M T₀ : ℝ} (hM : 0 < M) (hT : Real.exp (Real.exp 1) < T₀) :
    ((cutIndices M T₀).card : ℝ) ≤ T₀ * cutLogT T₀ / (Real.pi * M) := by
  have hΔ : 0 < cutSpacing M T₀ := cutSpacing_pos hM hT
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hsub : cutIndices M T₀ ⊆ Finset.Icc 1 (Nat.floor (2 * T₀ / cutSpacing M T₀)) := fun b hb => by
    have hmem := Finset.mem_filter.mp hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hmem.1).1
    have hb_le : (b : ℝ) ≤ 2 * T₀ / cutSpacing M T₀ := (le_div_iff₀ hΔ).mpr hmem.2.2
    exact Finset.mem_Icc.mpr ⟨hb1, Nat.le_floor hb_le⟩
  have hcard : (cutIndices M T₀).card ≤ Nat.floor (2 * T₀ / cutSpacing M T₀) := by
    calc (cutIndices M T₀).card
        ≤ (Finset.Icc 1 (Nat.floor (2 * T₀ / cutSpacing M T₀))).card := Finset.card_le_card hsub
      _ = Nat.floor (2 * T₀ / cutSpacing M T₀) := by rw [Nat.card_Icc]; omega
  calc ((cutIndices M T₀).card : ℝ)
      ≤ (Nat.floor (2 * T₀ / cutSpacing M T₀) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * T₀ / cutSpacing M T₀ := Nat.floor_le (by positivity)
    _ = T₀ * cutLogT T₀ / (Real.pi * M) := by
        unfold cutSpacing
        have hL : cutLogT T₀ ≠ 0 := (cutLogT_pos hT).ne'
        field_simp [Real.pi_ne_zero, hM.ne', hL]

lemma jumpVar_nonneg (m : UncorrelatedBlockPhaseModel) : 0 ≤ jumpVar m :=
  integral_nonneg fun _ => sq_nonneg _

lemma jumpVar_le_eight_v1 (m : UncorrelatedBlockPhaseModel) : jumpVar m ≤ 8 * m.v1 :=
  @integral_jump_variance_le_eight_v1 m.ν m.hprob

lemma jumpVar_le_eight (m : UncorrelatedBlockPhaseModel) : jumpVar m ≤ 8 := by
  have h1 := jumpVar_le_eight_v1 m
  have h2 := m.v1_lt_one
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `cutIndices_card_le` and `cutLogT_pos` instantiate at `M = 1, T₀ = 100`. -/
example : 0 < cutLogT 100 ∧ ((cutIndices 1 100).card : ℝ) ≤ 100 * cutLogT 100 / (Real.pi * 1) := by
  have hT : Real.exp (Real.exp 1) < 100 := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr he1
    have h27 : Real.exp 3 < 27 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have : (Real.exp 1) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      linarith
    linarith
  exact ⟨cutLogT_pos hT, cutIndices_card_le one_pos hT⟩

end HardGapBarrier1.HarperComb
