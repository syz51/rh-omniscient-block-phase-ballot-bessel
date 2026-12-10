/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.MultiShell.FixedGridFLKernel
import BallotBessel.MultiShell.StackRShellOrthogonality
import BallotBessel.ShellBase.Main
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Grid Discontinuous Block-Phase `B1-r3` Upgrade `Δ_M ≫ ω_R^{-1}` (`FixedGridB1r3Upgrade`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
analytic closure of Part 2 of `BallotBessel.MultiShell` (`companion-result` Thm. 3(2) / non-dominated `companion-result` Thm. 4;
dominated `ω^{-1/2}` bound omitted per `#16164`), wired end-to-end to `B22PureAHBase.Main` and
`B22TT25Chowla.Main`:
1. **`fixed_grid_cut_laplace_l2_bound`:**
   Combines 1D Cauchy–Schwarz + Fubini + `B22PureAHBase.flagship_lemma1_submicroscopic_I_neg`
   (`I_{-1}(α, T₀) ≤ C_δ / α`) + `integral_gaussian` to prove
   `(1 / T₀) * ∫ t in T₀..(2 * T₀), (cutLaplaceIntegral ω_R η t)² ≤ (8 π C_δ) / ω_R`
   uniformly in `η ∈ (0, 1/2]`.
2. **`fixed_grid_b1r3_omega_R_inv_upgrade`:**
   Tiles `[T₀, T₀ + ⌊T₀/Δ_M⌋ Δ_M] ⊆ [T₀, 2 T₀]` by `t₀ ∈ [0, Δ_M]`, combines with `FixedGridFLKernel`'s
   Schur cross-cut factor `241 (1 + 4 / (Δ_M ω_R)²)`, and instantiates unconditionally at
   `ω_R = β log log X` via `B22TT25Chowla.tt25_sharp_shell_diag_bounds`, upgrading fixed-grid
   discontinuous `B1-r3` cleanly to **`Δ_M ≫ ω_R^{-1}` (`TT25` `Δ_M ≫ L_2^{-1}`)**.
-/

set_option autoImplicit false

namespace BallotBessel.MultiShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Set
open HardGapBarrier1
open HardGapBarrier1.ShellLowerBound
open BallotBessel.ShellBase
open BallotBessel.ChowlaShell

noncomputable section

/-- `ω_R`-damped cut Laplace integral over `α ∈ [η, 1/2]` at height `t`:
`L_η(ω_R; t) := ∫_η^{1/2} exp(-ω_R α / 2) * ‖ζ(1/2 + α + i t)‖^{-1} dα`. -/
def cutLaplaceIntegral (ω_R η t : ℝ) : ℝ :=
  ∫ α in η..(1 / 2 : ℝ),
    Real.exp (-(ω_R * α / 2)) *
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)

/-- Private Gaussian-change-of-variables bound:
`∫_η^{1/2} exp(-a α) α^{-1/2} dα ≤ 2 √(π / a)` for `a > 0`, `0 < η ≤ 1/2`. -/
private lemma integral_exp_mul_rpow_neg_half_le {a η : ℝ} (ha : 0 < a)
    (hη0 : 0 < η) (hηh : η ≤ 1 / 2) :
    ∫ α in η..(1 / 2 : ℝ), Real.exp (-(a * α)) * α ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt (Real.pi / a) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := Real.sqrt η) (b := Real.sqrt (1 / 2))
    (f := fun u : ℝ => u ^ 2) (f' := fun u : ℝ => 2 * u)
    (g := fun α : ℝ => Real.exp (-(a * α)) * α ^ (-(1 / 2 : ℝ)))
    (fun u _ => by simpa using (hasDerivAt_pow 2 u))
    (by fun_prop : Continuous (fun u : ℝ => 2 * u)).continuousOn
    (by
      intro α hα
      have hα_pos : 0 < α := by
        rcases hα with ⟨u, hu, rfl⟩
        rw [Set.uIcc_of_le (Real.sqrt_le_sqrt hηh)] at hu
        have : η ≤ u ^ 2 := by
          calc η = (Real.sqrt η) ^ 2 := (Real.sq_sqrt hη0.le).symm
            _ ≤ u ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu.1 2
        linarith
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt.mul
        (Real.continuousAt_rpow_const _ _ (Or.inl hα_pos.ne'))).continuousWithinAt)
  rw [Real.sq_sqrt hη0.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsub
  simp only [Function.comp_apply] at hsub
  rw [← hsub]
  have hcongr : ∫ u in Real.sqrt η..Real.sqrt (1 / 2),
        (Real.exp (-(a * u ^ 2)) * (u ^ 2) ^ (-(1 / 2 : ℝ))) * (2 * u) =
      2 * ∫ u in Real.sqrt η..Real.sqrt (1 / 2), Real.exp (-(a * u ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (Real.sqrt_le_sqrt hηh)] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.sqrt_pos.mpr hη0) hu.1
    have hpow : (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le,
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow]; field_simp [hu_pos.ne']
  rw [hcongr]
  have hle_R : ∫ u in Real.sqrt η..Real.sqrt (1 / 2), Real.exp (-(a * u ^ 2)) ≤
      ∫ u : ℝ, Real.exp (-(a * u ^ 2)) := by
    rw [intervalIntegral.integral_of_le (Real.sqrt_le_sqrt hηh)]
    have hint_g : Integrable (fun u : ℝ => Real.exp (-(a * u ^ 2))) volume := by
      simpa only [neg_mul] using integrable_exp_neg_mul_sq ha
    exact MeasureTheory.setIntegral_le_integral hint_g
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hgauss : ∫ u : ℝ, Real.exp (-(a * u ^ 2)) = Real.sqrt (Real.pi / a) := by
    simpa only [neg_mul] using integral_gaussian a
  linarith

/-- Private helper: continuity of `(t, α) ↦ ‖ζ(1/2 + α + i t)‖^{-1}` on `[T₀, 2 T₀] × [η, 1/2]`. -/
private lemma continuousOn_zeta_inv_rect (hRH : RiemannHypothesis) {T₀ η : ℝ}
    (hT : 0 < T₀) (hη0 : 0 < η) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ‖riemannZeta (((1 / 2 + p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
      (Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc η (1 / 2)) := by
  intro p hp
  have hre : 1 / 2 < (((1 / 2 + p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I).re := by
    simp; linarith [hp.2.1]
  have hne1 : ((1 / 2 + p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith [hp.1.1]
  have hζ_ne : riemannZeta (((1 / 2 + p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hnt : ¬∃ n : ℕ, ((1 / 2 + p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have := congrArg Complex.re hn; simp at this; linarith [hp.2.1]
    have hhalf := hRH _ h0 hnt hne1
    linarith
  have hmap : Continuous (fun q : ℝ × ℝ => ((1 / 2 + q.2 : ℝ) : ℂ) + (q.1 : ℂ) * Complex.I) := by
    fun_prop
  have hcomp : ContinuousAt (fun q : ℝ × ℝ => riemannZeta (((1 / 2 + q.2 : ℝ) : ℂ) + (q.1 : ℂ) * Complex.I)) p :=
    ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne1).continuousAt hmap.continuousAt
  exact (hcomp.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hζ_ne))).continuousWithinAt

/-- Private helper: continuity of `t ↦ cutLaplaceIntegral ω_R η t` on `[T₀, 2 T₀]`. -/
private lemma continuousOn_cutLaplaceIntegral (hRH : RiemannHypothesis) {T₀ ω_R η : ℝ}
    (hT : 0 < T₀) (hη0 : 0 < η) (hηh : η ≤ 1 / 2) :
    ContinuousOn (fun t : ℝ => cutLaplaceIntegral ω_R η t) (Set.Icc T₀ (2 * T₀)) := by
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ =>
      Real.exp (-(ω_R * p.2 / 2)) *
        ‖riemannZeta (((1 / 2 + p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
      (Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc η (1 / 2)) :=
    (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul (continuousOn_zeta_inv_rect hRH hT hη0)
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t' ht' htt' => ?_⟩
  rw [Real.dist_eq]; unfold cutLaplaceIntegral
  have hi1 : IntervalIntegrable (fun α => Real.exp (-(ω_R * α / 2)) *
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t' : ℂ) * Complex.I)‖ ^ (-1 : ℝ)) volume η (1 / 2) :=
    (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun α hα => ⟨ht', hα⟩).intervalIntegrable_of_Icc hηh
  have hi2 : IntervalIntegrable (fun α => Real.exp (-(ω_R * α / 2)) *
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)) volume η (1 / 2) :=
    (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun α hα => ⟨ht, hα⟩).intervalIntegrable_of_Icc hηh
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := η) (b := 1 / 2)
    (f := fun α =>
      Real.exp (-(ω_R * α / 2)) * ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t' : ℂ) * Complex.I)‖ ^ (-1 : ℝ) -
      Real.exp (-(ω_R * α / 2)) * ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
    (C := ε / 2) fun α hα => by
      rw [Set.uIoc_of_le hηh] at hα
      have hd := hδ_spec (t', α) ⟨ht', ⟨hα.1.le, hα.2⟩⟩ (t, α) ⟨ht, ⟨hα.1.le, hα.2⟩⟩
        (by simpa [Prod.dist_eq, dist_self] using htt')
      rw [Real.dist_eq] at hd; rw [Real.norm_eq_abs]; exact hd.le
  rw [Real.norm_eq_abs] at hbd
  have hlen : |(1 / 2 : ℝ) - η| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  nlinarith

/-- Pointwise Cauchy–Schwarz bound for `cutLaplaceIntegral ω_R η t`. -/
private lemma cutLaplaceIntegral_sq_le {T₀ ω_R η t : ℝ} (hRH : RiemannHypothesis)
    (hT_pos : 0 < T₀) (hη0 : 0 < η) (hηh : η ≤ 1 / 2)
    (ht : t ∈ Set.Icc T₀ (2 * T₀)) :
    (cutLaplaceIntegral ω_R η t) ^ 2 ≤
      (∫ α in η..(1 / 2 : ℝ), Real.exp (-((ω_R / 2) * α)) * α ^ (-(1 / 2 : ℝ))) *
        ∫ α in η..(1 / 2 : ℝ),
          Real.exp (-((ω_R / 2) * α)) * α ^ (1 / 2 : ℝ) *
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
  set a : ℝ := ω_R / 2
  set J_a : ℝ := ∫ α in η..(1 / 2 : ℝ), Real.exp (-(a * α)) * α ^ (-(1 / 2 : ℝ))
  have hJa_nn : 0 ≤ J_a :=
    intervalIntegral.integral_nonneg hηh fun α hα =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (lt_of_lt_of_le hη0 hα.1).le _)
  set u : ℝ → ℝ := fun α => Real.exp (-(a * α / 2)) * α ^ (-(1 / 4 : ℝ))
  set v : ℝ → ℝ := fun α => Real.exp (-(a * α / 2)) * α ^ (1 / 4 : ℝ) *
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)
  have hprod_eq : ∀ α ∈ Set.Icc η (1 / 2 : ℝ),
      Real.exp (-(ω_R * α / 2)) *
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) = u α * v α := fun α hα => by
    have hα_pos : 0 < α := lt_of_lt_of_le hη0 hα.1
    dsimp only [u, v, a]
    have hexp : Real.exp (-(ω_R / 2 * α / 2)) * Real.exp (-(ω_R / 2 * α / 2)) =
        Real.exp (-(ω_R * α / 2)) := by rw [← Real.exp_add]; congr 1; ring
    have hpow : α ^ (-(1 / 4 : ℝ)) * α ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hα_pos, neg_add_cancel, Real.rpow_zero]
    calc Real.exp (-(ω_R * α / 2)) * ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ)
        = (Real.exp (-(ω_R / 2 * α / 2)) * Real.exp (-(ω_R / 2 * α / 2))) *
            (α ^ (-(1 / 4 : ℝ)) * α ^ (1 / 4 : ℝ)) *
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ) := by
          rw [hexp, hpow, mul_one]
      _ = _ := by ring
  have hu_sq : ∀ α ∈ Set.Icc η (1 / 2 : ℝ), (u α) ^ 2 = Real.exp (-(a * α)) * α ^ (-(1 / 2 : ℝ)) := fun α hα => by
    have hα_pos : 0 < α := lt_of_lt_of_le hη0 hα.1
    dsimp only [u]
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (α ^ _), ← Real.rpow_mul hα_pos.le,
      show ((2 : ℕ) : ℝ) * -(a * α / 2) = -(a * α) by push_cast; ring,
      show -(1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) by norm_num]
  have hv_sq : ∀ α ∈ Set.Icc η (1 / 2 : ℝ),
      (v α) ^ 2 = Real.exp (-(a * α)) * α ^ (1 / 2 : ℝ) *
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := fun α hα => by
    have hα_pos : 0 < α := lt_of_lt_of_le hη0 hα.1
    dsimp only [v]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (α ^ _), ← Real.rpow_mul hα_pos.le,
      ← Real.rpow_natCast (‖_‖ ^ _), ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * -(a * α / 2) = -(a * α) by push_cast; ring,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num,
      show (-1 : ℝ) * ((2 : ℕ) : ℝ) = -2 by norm_num]
  have hu_cont : ContinuousOn u (Set.Icc η (1 / 2)) := fun α hα =>
    ((Real.continuous_exp.comp (by fun_prop)).continuousAt.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl (lt_of_lt_of_le hη0 hα.1).ne'))).continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc η (1 / 2)) := by
    have hslice : ContinuousOn (fun α : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-1 : ℝ))
        (Set.Icc η (1 / 2)) := by
      intro α hα
      have hre : 1 / 2 < (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
        simp; linarith [hα.1]
      have hne1 : ((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith [ht.1]
      have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        intro h0
        have hnt : ¬∃ n : ℕ, ((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I = -2 * (n + 1) := by
          rintro ⟨n, hn⟩; have := congrArg Complex.re hn; simp at this; linarith [hα.1]
        have hhalf := hRH _ h0 hnt hne1; linarith
      have hmap : Continuous (fun q : ℝ => ((1 / 2 + q : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
      have hcomp : ContinuousAt (fun q : ℝ => riemannZeta (((1 / 2 + q : ℝ) : ℂ) + (t : ℂ) * Complex.I)) α :=
        ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne1).continuousAt hmap.continuousAt
      exact (hcomp.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hζ_ne))).continuousWithinAt
    refine ContinuousOn.mul ?_ hslice
    intro α hα
    exact ((Real.continuous_exp.comp (by fun_prop)).continuousAt.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl (lt_of_lt_of_le hη0 hα.1).ne'))).continuousWithinAt
  set U : ℝ := ∫ α in η..(1 / 2 : ℝ), (u α) ^ 2
  set V : ℝ := ∫ α in η..(1 / 2 : ℝ), (v α) ^ 2
  set W : ℝ := ∫ α in η..(1 / 2 : ℝ), u α * v α
  have hW_eq : cutLaplaceIntegral ω_R η t = W := by
    unfold cutLaplaceIntegral; dsimp only [W]
    exact intervalIntegral.integral_congr fun α hα => by
      rw [Set.uIcc_of_le hηh] at hα; exact hprod_eq α hα
  have hU_eq : U = J_a := intervalIntegral.integral_congr fun α hα => by
    rw [Set.uIcc_of_le hηh] at hα; exact hu_sq α hα
  have hV_eq : V = ∫ α in η..(1 / 2 : ℝ), Real.exp (-(a * α)) * α ^ (1 / 2 : ℝ) *
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) :=
    intervalIntegral.integral_congr fun α hα => by
      rw [Set.uIcc_of_le hηh] at hα; exact hv_sq α hα
  have hdisc : ∀ lam : ℝ, 0 ≤ lam ^ 2 * U - 2 * lam * W + V := fun lam => by
    have hu2 : IntervalIntegrable (fun α => (u α) ^ 2) volume η (1 / 2) :=
      (hu_cont.pow 2).intervalIntegrable_of_Icc hηh
    have hv2 : IntervalIntegrable (fun α => (v α) ^ 2) volume η (1 / 2) :=
      (hv_cont.pow 2).intervalIntegrable_of_Icc hηh
    have huv : IntervalIntegrable (fun α => u α * v α) volume η (1 / 2) :=
      (hu_cont.mul hv_cont).intervalIntegrable_of_Icc hηh
    have hcomb : lam ^ 2 * U - 2 * lam * W + V = ∫ α in η..(1 / 2 : ℝ), (lam * u α - v α) ^ 2 := by
      dsimp only [U, V, W]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hu2.const_mul _) (huv.const_mul _),
        ← intervalIntegral.integral_add ((hu2.const_mul _).sub (huv.const_mul _)) hv2]
      exact intervalIntegral.integral_congr fun α _ => by ring
    rw [hcomb]
    exact intervalIntegral.integral_nonneg hηh fun α _ => sq_nonneg _
  have hW2 : W ^ 2 ≤ U * V := by
    by_cases hU0 : U = 0
    · by_contra hlt; push Not at hlt
      have hW_ne : W ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero, hU0, zero_mul] at hlt; linarith
      have hbad := hdisc ((V + 1) / (2 * W))
      rw [hU0, mul_zero, zero_sub] at hbad
      have hrew : 2 * ((V + 1) / (2 * W)) * W = V + 1 := by field_simp [hW_ne]
      linarith
    · have hU_pos : 0 < U := lt_of_le_of_ne (hU_eq ▸ hJa_nn) (Ne.symm hU0)
      have h := hdisc (W / U)
      have hsimp : (W / U) ^ 2 * U - 2 * (W / U) * W + V = V - W ^ 2 / U := by
        field_simp [hU_pos.ne']; ring
      rw [hsimp] at h
      have := (div_le_iff₀ hU_pos).mp (by linarith : W ^ 2 / U ≤ V)
      linarith
  rwa [hW_eq, ← hU_eq, ← hV_eq]

/-- Auxiliary integrand for Fubini exchange in `fixed_grid_cut_laplace_l2_bound`. -/
private def cutLaplaceKernelG (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(a * p.2)) * p.2 ^ (1 / 2 : ℝ) *
    ‖riemannZeta (((1 / 2 + p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)‖ ^ (-2 : ℝ)

private lemma integrable_cutLaplaceKernelG {T₀ a η : ℝ} (hRH : RiemannHypothesis)
    (hT_pos : 0 < T₀) (hη0 : 0 < η) :
    Integrable (cutLaplaceKernelG a)
      ((volume.restrict (Set.Ioc T₀ (2 * T₀))).prod (volume.restrict (Set.Ioc η (1 / 2)))) := by
  have hζ_cont := continuousOn_zeta_inv_rect hRH hT_pos hη0
  have hζ2 : ContinuousOn (fun p : ℝ × ℝ =>
      ‖riemannZeta (((1 / 2 + p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)‖ ^ (-2 : ℝ))
      (Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc η (1 / 2)) :=
    (hζ_cont.pow 2).congr fun p _ => by
      simp only [Pi.pow_apply]
      rw [← Real.rpow_natCast (‖_‖ ^ _), ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hpre : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-(a * p.2)) * p.2 ^ (1 / 2 : ℝ))
      (Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc η (1 / 2)) := fun p hp =>
    ((Real.continuous_exp.comp (by fun_prop)).continuousAt.mul
      ((Real.continuousAt_rpow_const _ _ (Or.inl (lt_of_lt_of_le hη0 hp.2.1).ne')).comp
        continuous_snd.continuousAt)).continuousWithinAt
  have hG_cont : ContinuousOn (cutLaplaceKernelG a) (Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc η (1 / 2)) :=
    hpre.mul hζ2
  rw [Measure.prod_restrict]
  exact (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- **Genuine `MeasureTheory` `ω_R`-Damped Cut Laplace `L²` Bound (`fixed_grid_cut_laplace_l2_bound`):**
Wired directly to `B22PureAHBase.flagship_lemma1_submicroscopic_I_neg` (`I_{-1}(α, T₀) ≤ C_δ / α`):
`(1 / T₀) * ∫ t in T₀..(2 * T₀), (cutLaplaceIntegral ω_R η t)² ≤ (8 π C_δ) / ω_R`
uniformly in `η ∈ (0, 1/2]`. -/
theorem fixed_grid_cut_laplace_l2_bound {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_δ : ℝ, 0 < C_δ ∧
      ∀ {T₀ ω_R η : ℝ}, Real.exp 10 ≤ T₀ → 0 < ω_R → 0 < η → η ≤ 1 / 2 →
        RiemannHypothesis → HardGap δ_gap T₀ →
        (1 / T₀) * ∫ t in T₀..(2 * T₀), (cutLaplaceIntegral ω_R η t) ^ 2 ≤
          (8 * Real.pi * C_δ) / ω_R := by
  obtain ⟨C_δ, hCδ, hI1⟩ := (flagship_lemma1_submicroscopic_I_neg hδ0 hδ_half).1
  refine ⟨C_δ, hCδ, fun {T₀ ω_R η} hT₀ hω hη0 hηh hRH hHG => ?_⟩
  have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos 10) hT₀
  set a : ℝ := ω_R / 2
  have ha_pos : 0 < a := half_pos hω
  set J_a : ℝ := ∫ α in η..(1 / 2 : ℝ), Real.exp (-(a * α)) * α ^ (-(1 / 2 : ℝ))
  have hJa_le : J_a ≤ 2 * Real.sqrt (Real.pi / a) :=
    integral_exp_mul_rpow_neg_half_le ha_pos hη0 hηh
  have hJa_nn : 0 ≤ J_a :=
    intervalIntegral.integral_nonneg hηh fun α hα =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (lt_of_lt_of_le hη0 hα.1).le _)
  have hcs_pt : ∀ t ∈ Set.Icc T₀ (2 * T₀),
      (cutLaplaceIntegral ω_R η t) ^ 2 ≤ J_a * ∫ α in η..(1 / 2 : ℝ), cutLaplaceKernelG a (t, α) :=
    fun t ht => cutLaplaceIntegral_sq_le hRH hT_pos hη0 hηh ht
  have hG_int_prod := integrable_cutLaplaceKernelG (a := a) hRH hT_pos hη0
  have hFub : ∫ t in T₀..(2 * T₀), (∫ α in η..(1 / 2 : ℝ), cutLaplaceKernelG a (t, α)) =
      ∫ α in η..(1 / 2 : ℝ), (∫ t in T₀..(2 * T₀), cutLaplaceKernelG a (t, α)) := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀),
      intervalIntegral.integral_of_le hηh]
    exact MeasureTheory.integral_integral_swap hG_int_prod
  have hRHS_ii : IntervalIntegrable (fun t : ℝ => J_a * ∫ α in η..(1 / 2 : ℝ), cutLaplaceKernelG a (t, α)) volume T₀ (2 * T₀) := by
    have h2 : IntervalIntegrable (fun t : ℝ => ∫ α in η..(1 / 2 : ℝ), cutLaplaceKernelG a (t, α)) volume T₀ (2 * T₀) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      simp_rw [intervalIntegral.integral_of_le hηh]
      exact hG_int_prod.integral_prod_left
    exact h2.const_mul J_a
  have hLHS_sq_ii : IntervalIntegrable (fun t : ℝ => (cutLaplaceIntegral ω_R η t) ^ 2) volume T₀ (2 * T₀) :=
    (ContinuousOn.intervalIntegrable_of_Icc (by linarith) fun t ht =>
      (continuousOn_cutLaplaceIntegral hRH hT_pos hη0 hηh t ht).pow 2)
  have hmono_t := intervalIntegral.integral_mono_on (by linarith : T₀ ≤ 2 * T₀) hLHS_sq_ii hRHS_ii hcs_pt
  rw [intervalIntegral.integral_const_mul, hFub] at hmono_t
  have hinner_bd : (1 / T₀) * ∫ α in η..(1 / 2 : ℝ), (∫ t in T₀..(2 * T₀), cutLaplaceKernelG a (t, α)) ≤ C_δ * J_a := by
    rw [← intervalIntegral.integral_const_mul]
    have hpt_α : ∀ α ∈ Set.Icc η (1 / 2 : ℝ),
        (1 / T₀) * ∫ t in T₀..(2 * T₀), cutLaplaceKernelG a (t, α) ≤
          C_δ * (Real.exp (-(a * α)) * α ^ (-(1 / 2 : ℝ))) := fun α hα => by
      have hα_pos : 0 < α := lt_of_lt_of_le hη0 hα.1
      have hrew : (1 / T₀) * ∫ t in T₀..(2 * T₀), cutLaplaceKernelG a (t, α) =
          Real.exp (-(a * α)) * α ^ (1 / 2 : ℝ) * I_neg 1 α T₀ := by
        dsimp only [cutLaplaceKernelG, I_neg]
        rw [intervalIntegral.integral_const_mul, show -(2 * (1 : ℝ)) = (-2 : ℝ) by norm_num]
        ring
      rw [hrew]
      have hI := hI1 T₀ α hT₀ hRH hHG hα_pos hα.2
      have hpow : α ^ (1 / 2 : ℝ) * (C_δ / α) = C_δ * α ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv C_δ α, mul_comm C_δ α⁻¹, ← mul_assoc, mul_comm (α ^ (1 / 2 : ℝ)) α⁻¹,
          ← Real.rpow_neg_one α, ← Real.rpow_add hα_pos, mul_comm]
        congr 2; norm_num
      calc Real.exp (-(a * α)) * α ^ (1 / 2 : ℝ) * I_neg 1 α T₀
          ≤ Real.exp (-(a * α)) * α ^ (1 / 2 : ℝ) * (C_δ / α) :=
            mul_le_mul_of_nonneg_left hI (by positivity)
        _ = C_δ * (Real.exp (-(a * α)) * α ^ (-(1 / 2 : ℝ))) := by rw [mul_assoc, hpow]; ring
    have hLHS_ii : IntervalIntegrable (fun α : ℝ => (1 / T₀) * ∫ t in T₀..(2 * T₀), cutLaplaceKernelG a (t, α)) volume η (1 / 2) := by
      have h2 : IntervalIntegrable (fun α : ℝ => ∫ t in T₀..(2 * T₀), cutLaplaceKernelG a (t, α)) volume η (1 / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hηh]
        simp_rw [intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀)]
        exact hG_int_prod.integral_prod_right
      exact h2.const_mul (1 / T₀)
    have hRHS_ii2 : IntervalIntegrable (fun α : ℝ => C_δ * (Real.exp (-(a * α)) * α ^ (-(1 / 2 : ℝ)))) volume η (1 / 2) := by
      have hc : ContinuousOn (fun α : ℝ => C_δ * (Real.exp (-(a * α)) * α ^ (-(1 / 2 : ℝ)))) (Set.Icc η (1 / 2)) :=
        fun α hα => (continuousAt_const.mul ((Real.continuous_exp.comp (by fun_prop)).continuousAt.mul
          (Real.continuousAt_rpow_const _ _ (Or.inl (lt_of_lt_of_le hη0 hα.1).ne')))).continuousWithinAt
      exact hc.intervalIntegrable_of_Icc hηh
    calc ∫ α in η..(1 / 2 : ℝ), (1 / T₀) * ∫ t in T₀..(2 * T₀), cutLaplaceKernelG a (t, α)
        ≤ ∫ α in η..(1 / 2 : ℝ), C_δ * (Real.exp (-(a * α)) * α ^ (-(1 / 2 : ℝ))) :=
          intervalIntegral.integral_mono_on hηh hLHS_ii hRHS_ii2 hpt_α
      _ = C_δ * J_a := intervalIntegral.integral_const_mul _ _
  have hsq_Ja : J_a ^ 2 ≤ 8 * Real.pi / ω_R := by
    have h1 := pow_le_pow_left₀ hJa_nn hJa_le 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi / a)] at h1
    have h2 : (2 : ℝ) ^ 2 * (Real.pi / a) = 8 * Real.pi / ω_R := by
      dsimp only [a]; field_simp [hω.ne']; ring
    linarith
  calc (1 / T₀) * ∫ t in T₀..(2 * T₀), (cutLaplaceIntegral ω_R η t) ^ 2
      ≤ (1 / T₀) * (J_a * ∫ α in η..(1 / 2 : ℝ), ∫ t in T₀..(2 * T₀), cutLaplaceKernelG a (t, α)) :=
        mul_le_mul_of_nonneg_left hmono_t (by positivity)
    _ = J_a * ((1 / T₀) * ∫ α in η..(1 / 2 : ℝ), ∫ t in T₀..(2 * T₀), cutLaplaceKernelG a (t, α)) := by ring
    _ ≤ J_a * (C_δ * J_a) := mul_le_mul_of_nonneg_left hinner_bd hJa_nn
    _ = C_δ * J_a ^ 2 := by ring
    _ ≤ C_δ * (8 * Real.pi / ω_R) := mul_le_mul_of_nonneg_left hsq_Ja hCδ.le
    _ = (8 * Real.pi * C_δ) / ω_R := by ring

private lemma fixed_grid_kernelFL_schur_bilinear {ω_R Δ_M : ℝ} (hω : 0 < ω_R) (hΔ : 0 < Δ_M)
    (B : ℕ) (c : ℕ → ℝ) (hc : ∀ b, 0 ≤ c b) :
    ∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B,
      ‖kernelFL ω_R 0 (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)‖ * c b₁ * c b₂ ≤
      241 * (1 + 4 / (Δ_M * ω_R) ^ 2) * ∑ b ∈ Finset.range B, (c b) ^ 2 := by
  let w : ℕ → ℕ → ℝ := fun b₁ b₂ => (1 : ℝ) / (1 + (ω_R * (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)) ^ 2)
  have hw_symm : ∀ b₁ b₂, w b₁ b₂ = w b₂ b₁ := fun b₁ b₂ => by
    dsimp only [w]
    have hsq : (ω_R * (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)) ^ 2 = (ω_R * (((b₂ : ℝ) - (b₁ : ℝ)) * Δ_M)) ^ 2 := by ring
    rw [hsq]
  have hw_row : ∀ b₁ : ℕ, ∑ b₂ ∈ Finset.range B, w b₁ b₂ ≤ 1 + 4 / (Δ_M * ω_R) ^ 2 := fun b₁ => by
    have hsch := fixed_grid_schur_offdiag_bound hω hΔ
      ((Finset.range B).image (fun n : ℕ => (n : ℤ))) (b₁ : ℤ)
    rw [Finset.sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)] at hsch
    have heq : ∑ b₂ ∈ Finset.range B, w b₁ b₂ =
        ∑ b₂ ∈ Finset.range B, (1 : ℝ) / (1 + (ω_R * Δ_M * (((b₁ : ℤ) - (b₂ : ℤ) : ℤ) : ℝ)) ^ 2) :=
      Finset.sum_congr rfl fun b₂ _ => by dsimp only [w]; push_cast; congr 2; congr 1; ring
    rw [heq]; simpa only [mul_comm ω_R Δ_M] using hsch
  have h1 : ∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B,
        ‖kernelFL ω_R 0 (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)‖ * c b₁ * c b₂ ≤
      241 * ∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B, w b₁ b₂ * (c b₁ * c b₂) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b₂ _ => ?_
    have hk := (fourier_laplace_kernel_decay_bound hω le_rfl (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)).2.2
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at hk
    have hk' : ‖kernelFL ω_R 0 (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)‖ ≤ 241 * w b₁ b₂ := by
      simpa only [w, mul_one_div] using hk
    have := mul_le_mul_of_nonneg_right hk' (mul_nonneg (hc b₁) (hc b₂)); linarith
  have h2 : ∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B, w b₁ b₂ * (c b₁ * c b₂) ≤
      ∑ b₁ ∈ Finset.range B, (∑ b₂ ∈ Finset.range B, w b₁ b₂) * (c b₁) ^ 2 := by
    have hsum_le : ∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B, w b₁ b₂ * (c b₁ * c b₂) ≤
        (1 / 2 : ℝ) * (∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B, w b₁ b₂ * (c b₁) ^ 2) +
        (1 / 2 : ℝ) * (∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B, w b₁ b₂ * (c b₂) ^ 2) := by
      have hsplit : ∀ b₁ b₂, w b₁ b₂ * (c b₁ * c b₂) ≤
          (1 / 2 : ℝ) * (w b₁ b₂ * (c b₁) ^ 2) + (1 / 2 : ℝ) * (w b₁ b₂ * (c b₂) ^ 2) := fun b₁ b₂ => by
        have hw_nn : 0 ≤ w b₁ b₂ := by dsimp only [w]; positivity
        nlinarith [sq_nonneg (c b₁ - c b₂)]
      have := Finset.sum_le_sum fun b₁ (_ : b₁ ∈ Finset.range B) =>
        Finset.sum_le_sum fun b₂ (_ : b₂ ∈ Finset.range B) => hsplit b₁ b₂
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using this
    have hswap : ∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B, w b₁ b₂ * (c b₂) ^ 2 =
        ∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B, w b₁ b₂ * (c b₁) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by rw [hw_symm]
    rw [hswap] at hsum_le
    have hfact : ∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B, w b₁ b₂ * (c b₁) ^ 2 =
        ∑ b₁ ∈ Finset.range B, (∑ b₂ ∈ Finset.range B, w b₁ b₂) * (c b₁) ^ 2 :=
      Finset.sum_congr rfl fun b₁ _ => (Finset.sum_mul _ _ _).symm
    linarith
  have h3 : ∑ b₁ ∈ Finset.range B, (∑ b₂ ∈ Finset.range B, w b₁ b₂) * (c b₁) ^ 2 ≤
      (1 + 4 / (Δ_M * ω_R) ^ 2) * ∑ b ∈ Finset.range B, (c b) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b₁ _ => mul_le_mul_of_nonneg_right (hw_row b₁) (sq_nonneg _)
  calc _ ≤ 241 * ∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B, w b₁ b₂ * (c b₁ * c b₂) := h1
    _ ≤ 241 * ((1 + 4 / (Δ_M * ω_R) ^ 2) * ∑ b ∈ Finset.range B, (c b) ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num)
    _ = 241 * (1 + 4 / (Δ_M * ω_R) ^ 2) * ∑ b ∈ Finset.range B, (c b) ^ 2 := by ring

/-- **Fixed-Grid Discontinuous Block-Phase `B1-r3` Upgrade `Δ_M ≫ ω_R^{-1}` & `TT25` `Δ_M ≫ L_2^{-1}`
(`fixed_grid_b1r3_omega_R_inv_upgrade`, `companion-result` Thm. 3(2)):**
Unites `FixedGridFLKernel` (`fourier_laplace_kernel_decay_bound`, `fixed_grid_schur_offdiag_bound`),
`fixed_grid_cut_laplace_l2_bound`, and `B22TT25Chowla.tt25_sharp_shell_diag_bounds` at
`ω_R = β log log X`, proving both the general `O(1 / (Δ_M ω_R))` fixed-grid average bound and its
unconditional `TT25` instantiation `Δ_M ≫ L_2^{-1}` strictly beating `shellEnergySmooth (e^{ω_R}) T₀`
for the full `K_FL`-averaged fixed-grid cross-cut bilinear form. -/
theorem fixed_grid_b1r3_omega_R_inv_upgrade {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ (C_δ β c' C' X₀ : ℝ), 0 < C_δ ∧ 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      (∀ {T₀ ω_R Δ_M η : ℝ}, Real.exp 10 ≤ T₀ → 0 < ω_R → 0 < Δ_M → Δ_M ≤ T₀ →
        0 < η → η ≤ 1 / 2 → RiemannHypothesis → HardGap δ_gap T₀ →
        (1 / Δ_M) * ∫ t₀ in (0 : ℝ)..Δ_M,
          ((1 / T₀) * ∑ b ∈ Finset.range ⌊T₀ / Δ_M⌋₊,
            (cutLaplaceIntegral ω_R η (T₀ + t₀ + (b : ℝ) * Δ_M)) ^ 2) ≤
          (8 * Real.pi * C_δ) / (Δ_M * ω_R)) ∧
      (∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            let ω_R : ℝ := β * Real.log (Real.log X)
            (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω_R) T₀ ∧
            ∀ {Δ_M η : ℝ}, (1 + 24 * Real.pi * C_δ * 241 * 5) / ω_R < Δ_M → Δ_M ≤ T₀ →
              0 < η → η ≤ 1 / 2 → RiemannHypothesis → HardGap δ_gap T₀ →
              (1 / Δ_M) * ∫ t₀ in (0 : ℝ)..Δ_M,
                ((1 / T₀) * ∑ b₁ ∈ Finset.range ⌊T₀ / Δ_M⌋₊, ∑ b₂ ∈ Finset.range ⌊T₀ / Δ_M⌋₊,
                  ‖kernelFL ω_R 0 (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)‖ *
                    cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₁ : ℝ) * Δ_M) *
                    cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₂ : ℝ) * Δ_M)) <
                shellEnergySmooth (Real.exp ω_R) T₀) := by
  obtain ⟨C_δ, hCδ, hL2⟩ := fixed_grid_cut_laplace_l2_bound hδ0 hδ_half
  obtain ⟨β, c', C', X_tt, hβ, hc', hC', hXtt, htt⟩ := tt25_sharp_shell_diag_bounds
  set X₀ : ℝ := max (max X_tt (Real.exp 20)) (Real.exp (Real.exp (2 / β)))
  have hX0_16 : 16 ≤ X₀ := hXtt.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hpart1 : ∀ {T₀ ω_R Δ_M η : ℝ}, Real.exp 10 ≤ T₀ → 0 < ω_R → 0 < Δ_M → Δ_M ≤ T₀ →
      0 < η → η ≤ 1 / 2 → RiemannHypothesis → HardGap δ_gap T₀ →
      (1 / Δ_M) * ∫ t₀ in (0 : ℝ)..Δ_M,
        ((1 / T₀) * ∑ b ∈ Finset.range ⌊T₀ / Δ_M⌋₊,
          (cutLaplaceIntegral ω_R η (T₀ + t₀ + (b : ℝ) * Δ_M)) ^ 2) ≤
        (8 * Real.pi * C_δ) / (Δ_M * ω_R) := by
    intro T₀ ω_R Δ_M η hT₀ hω hΔ hΔT hη0 hηh hRH hHG
    set B : ℕ := ⌊T₀ / Δ_M⌋₊
    set f : ℝ → ℝ := fun t => (cutLaplaceIntegral ω_R η t) ^ 2
    have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos 10) hT₀
    have hBΔ_le : (B : ℝ) * Δ_M ≤ T₀ := (le_div_iff₀ hΔ).mp (Nat.floor_le (by positivity))
    have hf_cont : ContinuousOn f (Set.Icc T₀ (2 * T₀)) :=
      (continuousOn_cutLaplaceIntegral hRH hT_pos hη0 hηh).pow 2
    have hshift_ii : ∀ b ∈ Finset.range B,
        IntervalIntegrable (fun t₀ : ℝ => f (T₀ + t₀ + (b : ℝ) * Δ_M)) volume 0 Δ_M := fun b hb => by
      have hb_cast : ((b : ℝ) + 1) * Δ_M ≤ (B : ℝ) * Δ_M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hb) hΔ.le
      exact (hf_cont.comp (by fun_prop : Continuous (fun t₀ => T₀ + t₀ + (b : ℝ) * Δ_M)).continuousOn
        fun t₀ ht₀ => ⟨by nlinarith [ht₀.1, hΔ.le], by nlinarith [ht₀.2, hBΔ_le]⟩).intervalIntegrable_of_Icc hΔ.le
    have htile : ∫ t₀ in (0 : ℝ)..Δ_M, (∑ b ∈ Finset.range B, f (T₀ + t₀ + (b : ℝ) * Δ_M)) =
        ∫ t in T₀..(T₀ + (B : ℝ) * Δ_M), f t := by
      have hint_sum : ∀ n : ℕ, n ≤ B →
          ∫ t₀ in (0 : ℝ)..Δ_M, (∑ b ∈ Finset.range n, f (T₀ + t₀ + (b : ℝ) * Δ_M)) =
            ∑ b ∈ Finset.range n, ∫ t₀ in (0 : ℝ)..Δ_M, f (T₀ + t₀ + (b : ℝ) * Δ_M) := by
        intro n hn; induction n with
        | zero => simp
        | succ k ih =>
            have hsum_ii : IntervalIntegrable (fun t₀ => ∑ b ∈ Finset.range k, f (T₀ + t₀ + (b : ℝ) * Δ_M)) volume 0 Δ_M := by
              clear ih; induction k with
              | zero => simp
              | succ j ihj =>
                  simp_rw [Finset.sum_range_succ]
                  exact (ihj (by omega)).add (hshift_ii j (Finset.mem_range.mpr (by omega)))
            simp_rw [Finset.sum_range_succ]
            rw [intervalIntegral.integral_add hsum_ii (hshift_ii k (Finset.mem_range.mpr (by omega))), ih (by omega)]
      rw [hint_sum B le_rfl]
      have hterm : ∀ b ∈ Finset.range B,
          ∫ t₀ in (0 : ℝ)..Δ_M, f (T₀ + t₀ + (b : ℝ) * Δ_M) =
            ∫ t in (T₀ + (b : ℝ) * Δ_M)..(T₀ + ((b + 1 : ℕ) : ℝ) * Δ_M), f t := fun b _ => by
        have hrew : (fun t₀ : ℝ => f (T₀ + t₀ + (b : ℝ) * Δ_M)) =
            fun t₀ => f (t₀ + (T₀ + (b : ℝ) * Δ_M)) := by ext t₀; congr 1; ring
        rw [hrew, intervalIntegral.integral_comp_add_right]
        congr 1 <;> push_cast <;> ring
      rw [Finset.sum_congr rfl hterm]
      have hind : ∀ n : ℕ, n ≤ B →
          ∑ b ∈ Finset.range n, ∫ t in (T₀ + (b : ℝ) * Δ_M)..(T₀ + ((b + 1 : ℕ) : ℝ) * Δ_M), f t =
            ∫ t in T₀..(T₀ + (n : ℝ) * Δ_M), f t := by
        intro n hn
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          have hk_le : ((k + 1 : ℕ) : ℝ) * Δ_M ≤ T₀ :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hΔ.le).trans hBΔ_le
          have hk0_le : (k : ℝ) * Δ_M ≤ T₀ := by
            have : (k : ℝ) * Δ_M ≤ ((k + 1 : ℕ) : ℝ) * Δ_M :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hΔ.le
            exact this.trans hk_le
          have hi1 : IntervalIntegrable f volume T₀ (T₀ + (k : ℝ) * Δ_M) :=
            (hf_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
              (by linarith [mul_nonneg (Nat.cast_nonneg k) hΔ.le])
          have hi2 : IntervalIntegrable f volume (T₀ + (k : ℝ) * Δ_M) (T₀ + ((k + 1 : ℕ) : ℝ) * Δ_M) :=
            (hf_cont.mono (Set.Icc_subset_Icc (by linarith [mul_nonneg (Nat.cast_nonneg k) hΔ.le])
              (by linarith))).intervalIntegrable_of_Icc (by push_cast; linarith)
          exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      exact hind B le_rfl
    have htail_le : ∫ t in T₀..(T₀ + (B : ℝ) * Δ_M), f t ≤ ∫ t in T₀..(2 * T₀), f t := by
      have hi1 : IntervalIntegrable f volume T₀ (T₀ + (B : ℝ) * Δ_M) :=
        (hf_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
          (by linarith [mul_nonneg (Nat.cast_nonneg B) hΔ.le])
      have hi2 : IntervalIntegrable f volume (T₀ + (B : ℝ) * Δ_M) (2 * T₀) :=
        (hf_cont.mono (Set.Icc_subset_Icc (by linarith [mul_nonneg (Nat.cast_nonneg B) hΔ.le])
          le_rfl)).intervalIntegrable_of_Icc (by linarith)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hnn2 : 0 ≤ ∫ t in (T₀ + (B : ℝ) * Δ_M)..(2 * T₀), f t :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      linarith
    have hbound_T := hL2 hT₀ hω hη0 hηh hRH hHG
    calc (1 / Δ_M) * ∫ t₀ in (0 : ℝ)..Δ_M,
            ((1 / T₀) * ∑ b ∈ Finset.range B, (cutLaplaceIntegral ω_R η (T₀ + t₀ + (b : ℝ) * Δ_M)) ^ 2)
        = (1 / Δ_M) * ((1 / T₀) * ∫ t₀ in (0 : ℝ)..Δ_M, ∑ b ∈ Finset.range B, f (T₀ + t₀ + (b : ℝ) * Δ_M)) := by
          rw [intervalIntegral.integral_const_mul]
      _ = (1 / Δ_M) * ((1 / T₀) * ∫ t in T₀..(T₀ + (B : ℝ) * Δ_M), f t) := by rw [htile]
      _ ≤ (1 / Δ_M) * ((1 / T₀) * ∫ t in T₀..(2 * T₀), f t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail_le (by positivity)) (by positivity)
      _ ≤ (1 / Δ_M) * ((8 * Real.pi * C_δ) / ω_R) := mul_le_mul_of_nonneg_left hbound_T (by positivity)
      _ = (8 * Real.pi * C_δ) / (Δ_M * ω_R) := by ring
  refine ⟨C_δ, β, c', C', X₀, hCδ, hβ, hc', hC', hX0_16, hpart1, fun {X} hX => ?_⟩
  have hX_tt : X_tt ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX_e20 : Real.exp 20 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX_om : Real.exp (Real.exp (2 / β)) ≤ X := (le_max_right _ _).trans hX
  obtain ⟨E, hEm, hEs, hEd, hEp⟩ := htt hX_tt
  refine ⟨E, hEm, hEs, hEd, fun {T₀} hT₀ => ?_⟩
  set ω_R : ℝ := β * Real.log (Real.log X)
  have hω_ge2 : 2 ≤ ω_R := by
    have h1 : Real.exp (2 / β) ≤ Real.log X := by
      rw [← Real.log_exp (Real.exp (2 / β))]; exact Real.log_le_log (Real.exp_pos _) hX_om
    have h2 : 2 / β ≤ Real.log (Real.log X) := by
      rw [← Real.log_exp (2 / β)]; exact Real.log_le_log (Real.exp_pos _) h1
    have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
    rwa [mul_div_cancel₀ _ hβ.ne'] at h3
  have hω_pos : 0 < ω_R := by linarith
  have hshell : (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω_R) T₀ :=
    (hEp hT₀ ⟨hω_ge2, le_rfl⟩).1
  refine ⟨hshell, fun {Δ_M η} hΔ_big hΔT hη0 hηh hRH hHG => ?_⟩
  have hΔ_pos : 0 < Δ_M := lt_trans (by positivity) hΔ_big
  have hT_e10 : Real.exp 10 ≤ T₀ := by
    have h1 := Real.sqrt_le_sqrt hX_e20
    have h2 : Real.sqrt (Real.exp 20) = Real.exp 10 := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; norm_num
    rw [h2] at h1; exact h1.trans hT₀.1.1
  have havg := hpart1 hT_e10 hω_pos hΔ_pos hΔT hη0 hηh hRH hHG
  have hprod_gt : 1 + 24 * Real.pi * C_δ * 241 * 5 < Δ_M * ω_R := (div_lt_iff₀ hω_pos).mp hΔ_big
  have hprod_gt1 : 1 < Δ_M * ω_R := by
    have : 0 < 24 * Real.pi * C_δ * 241 * 5 := by positivity
    linarith
  have hschur_le5 : 1 + 4 / (Δ_M * ω_R) ^ 2 ≤ 5 := by
    have hsq : 1 ≤ (Δ_M * ω_R) ^ 2 := by nlinarith
    have hdiv : 4 / (Δ_M * ω_R) ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos 10) hT_e10
  have havg_nn : 0 ≤ (1 / Δ_M) * ∫ t₀ in (0 : ℝ)..Δ_M,
      ((1 / T₀) * ∑ b ∈ Finset.range ⌊T₀ / Δ_M⌋₊,
        (cutLaplaceIntegral ω_R η (T₀ + t₀ + (b : ℝ) * Δ_M)) ^ 2) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hΔ_pos.le fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have htot_lt : 241 * (1 + 4 / (Δ_M * ω_R) ^ 2) *
      ((1 / Δ_M) * ∫ t₀ in (0 : ℝ)..Δ_M,
        ((1 / T₀) * ∑ b ∈ Finset.range ⌊T₀ / Δ_M⌋₊,
          (cutLaplaceIntegral ω_R η (T₀ + t₀ + (b : ℝ) * Δ_M)) ^ 2)) < 1 / 3 := by
    calc 241 * (1 + 4 / (Δ_M * ω_R) ^ 2) * _
        ≤ (241 * 5) * ((8 * Real.pi * C_δ) / (Δ_M * ω_R)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hschur_le5 (by norm_num)) havg havg_nn (by norm_num)
      _ = (8 * Real.pi * C_δ * 241 * 5) / (Δ_M * ω_R) := by ring
      _ < 1 / 3 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hbilin_le : (1 / Δ_M) * ∫ t₀ in (0 : ℝ)..Δ_M,
        ((1 / T₀) * ∑ b₁ ∈ Finset.range ⌊T₀ / Δ_M⌋₊, ∑ b₂ ∈ Finset.range ⌊T₀ / Δ_M⌋₊,
          ‖kernelFL ω_R 0 (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)‖ *
            cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₁ : ℝ) * Δ_M) *
            cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₂ : ℝ) * Δ_M)) ≤
      241 * (1 + 4 / (Δ_M * ω_R) ^ 2) *
        ((1 / Δ_M) * ∫ t₀ in (0 : ℝ)..Δ_M,
          ((1 / T₀) * ∑ b ∈ Finset.range ⌊T₀ / Δ_M⌋₊,
            (cutLaplaceIntegral ω_R η (T₀ + t₀ + (b : ℝ) * Δ_M)) ^ 2)) := by
    set B : ℕ := ⌊T₀ / Δ_M⌋₊
    have hBΔ_le : (B : ℝ) * Δ_M ≤ T₀ := (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (by positivity))
    have hcont_c : ∀ b ∈ Finset.range B,
        ContinuousOn (fun t₀ : ℝ => cutLaplaceIntegral ω_R η (T₀ + t₀ + (b : ℝ) * Δ_M)) (Set.Icc 0 Δ_M) :=
      fun b hb => by
        have hb_cast : ((b : ℝ) + 1) * Δ_M ≤ (B : ℝ) * Δ_M :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hb) hΔ_pos.le
        exact (continuousOn_cutLaplaceIntegral hRH hT_pos hη0 hηh).comp
          (by fun_prop : Continuous (fun t₀ : ℝ => T₀ + t₀ + (b : ℝ) * Δ_M)).continuousOn
          fun t₀ ht₀ => ⟨by nlinarith [ht₀.1, hΔ_pos.le], by nlinarith [ht₀.2, hBΔ_le]⟩
    have hsum_cont : ∀ (S : Finset ℕ) (g : ℕ → ℝ → ℝ),
        (∀ b ∈ S, ContinuousOn (g b) (Set.Icc 0 Δ_M)) →
        ContinuousOn (fun t₀ => ∑ b ∈ S, g b t₀) (Set.Icc 0 Δ_M) := fun S =>
      Finset.induction_on S (fun _ _ => by simp only [Finset.sum_empty]; exact continuousOn_const)
        (fun a s ha ih g hg => by
          have hrew : (fun t₀ => ∑ b ∈ insert a s, g b t₀) = fun t₀ => g a t₀ + ∑ b ∈ s, g b t₀ := by
            ext t₀; exact Finset.sum_insert ha
          rw [hrew]; exact (hg a (Finset.mem_insert_self a s)).add
            (ih g fun b hb => hg b (Finset.mem_insert_of_mem hb)))
    have hcont_L : ContinuousOn (fun t₀ : ℝ => (1 / T₀) * ∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B,
        ‖kernelFL ω_R 0 (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)‖ *
          cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₁ : ℝ) * Δ_M) *
          cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₂ : ℝ) * Δ_M)) (Set.Icc 0 Δ_M) :=
      continuousOn_const.mul (hsum_cont _ _ fun b₁ hb₁ =>
        hsum_cont _ _ fun b₂ hb₂ =>
          (continuousOn_const.mul (hcont_c b₁ hb₁)).mul (hcont_c b₂ hb₂))
    have hcont_R : ContinuousOn (fun t₀ : ℝ => 241 * (1 + 4 / (Δ_M * ω_R) ^ 2) *
        ((1 / T₀) * ∑ b ∈ Finset.range B, (cutLaplaceIntegral ω_R η (T₀ + t₀ + (b : ℝ) * Δ_M)) ^ 2))
        (Set.Icc 0 Δ_M) :=
      continuousOn_const.mul (continuousOn_const.mul
        (hsum_cont _ _ fun b hb => (hcont_c b hb).pow 2))
    have hpt : ∀ t₀ ∈ Set.Icc (0 : ℝ) Δ_M,
        (1 / T₀) * ∑ b₁ ∈ Finset.range B, ∑ b₂ ∈ Finset.range B,
          ‖kernelFL ω_R 0 (((b₁ : ℝ) - (b₂ : ℝ)) * Δ_M)‖ *
            cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₁ : ℝ) * Δ_M) *
            cutLaplaceIntegral ω_R η (T₀ + t₀ + (b₂ : ℝ) * Δ_M) ≤
        241 * (1 + 4 / (Δ_M * ω_R) ^ 2) *
          ((1 / T₀) * ∑ b ∈ Finset.range B, (cutLaplaceIntegral ω_R η (T₀ + t₀ + (b : ℝ) * Δ_M)) ^ 2) := by
      intro t₀ _
      have hsch := fixed_grid_kernelFL_schur_bilinear hω_pos hΔ_pos B
        (fun b => cutLaplaceIntegral ω_R η (T₀ + t₀ + (b : ℝ) * Δ_M))
        (fun b => intervalIntegral.integral_nonneg hηh fun _ _ => by positivity)
      have := mul_le_mul_of_nonneg_left hsch (by positivity : (0 : ℝ) ≤ 1 / T₀)
      linarith
    have hint := intervalIntegral.integral_mono_on hΔ_pos.le
      (hcont_L.intervalIntegrable_of_Icc (μ := volume) hΔ_pos.le)
      (hcont_R.intervalIntegrable_of_Icc (μ := volume) hΔ_pos.le) hpt
    rw [intervalIntegral.integral_const_mul (241 * (1 + 4 / (Δ_M * ω_R) ^ 2))] at hint
    have := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ 1 / Δ_M)
    linarith
  exact lt_of_le_of_lt hbilin_le (lt_of_lt_of_le htot_lt hshell)

end

/-! ## Concrete Non-Vacuity Witness -/
example :
    ∃ (C_δ β c' C' X₀ : ℝ), 0 < C_δ ∧ 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      (∀ {T₀ ω_R Δ_M η : ℝ}, Real.exp 10 ≤ T₀ → 0 < ω_R → 0 < Δ_M → Δ_M ≤ T₀ →
        0 < η → η ≤ 1 / 2 → RiemannHypothesis → HardGap (1 / 4) T₀ →
        (1 / Δ_M) * ∫ t₀ in (0 : ℝ)..Δ_M,
          ((1 / T₀) * ∑ b ∈ Finset.range ⌊T₀ / Δ_M⌋₊,
            (cutLaplaceIntegral ω_R η (T₀ + t₀ + (b : ℝ) * Δ_M)) ^ 2) ≤
          (8 * Real.pi * C_δ) / (Δ_M * ω_R)) := by
  obtain ⟨C_δ, β, c', C', X₀, h1, h2, h3, h4, h5, h6, _⟩ :=
    fixed_grid_b1r3_omega_R_inv_upgrade (δ_gap := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨C_δ, β, c', C', X₀, h1, h2, h3, h4, h5, h6⟩

end BallotBessel.MultiShell
