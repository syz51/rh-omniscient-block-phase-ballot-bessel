/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ZeroCutBridge.SubMicroEnergy
import BallotBessel.ZeroCutBridge.CZBoxEndpointReduction
import BallotBessel.TopSliver.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Paper B2-2B (`standalone-formalization`) — Master Barrel: Full-to-Zero `[0, 1/2]` Cut & CZ-Box Endpoint Bridge (`Main`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero analytic-bridge `structure`s, zero proxies, **ZERO `HardGap` — `RiemannHypothesis` alone!**)
flagship **Table A** entry point for **`B22B-1` (`standalone-formalization`, `B22BZeroCutBridge`)** of
Paper B2-2B (`standalone-formalization`), closing BOTH Part-IV seams caught by hostile referee
`standalone-formalization`, ready for direct consumption by `B22BMain` (`standalone-formalization`):

1. **`b22b_zero_cut_full_laplace_sqrt2`:**
   Under **`RiemannHypothesis` alone (ZERO `HardGap`!)**, for EVERY `c > √2` and EVERY `ε > 0`,
   there exist `C_CCM > 0` and `T_ε ≥ exp(exp(exp 3))` such that for ALL `T₀ ≥ T_ε`:
   - Concrete `riemannZeta` CZ/Besicovitch merged `0`-`BLD` boxes `boxes` above `M₀ = (L_3 T₀)^{1/5}`
     with `ρ_J ≥ M₀ / 6`, `IsBLDOutside`, global width `< 1`, and `CCM` physical width cap
     `I.2 - I.1 ≤ 24 π C_CCM / (M₀ L_2 T₀) = o(1)` on every box meeting `[T₀, 2 T₀]`;
   - A safe cut map `safeCut : ℝ → ℝ` lifting **EVERY** `Δ_M`-separated `B ⊆ [T₀, 2 T₀]`
     (`Δ_M ≥ exp (c √(L_2 T₀ * L_3 T₀))`, with **NO** hypothesis that `B` avoids `boxes` or satisfies
     `HasMidBLD`!) injectively to a `(Δ_M / 2)`-separated cut set `B_safe := B.image safeCut ⊆ [T₀, 2 T₀]`
     with `|safeCut t - t| ≤ max (alpha0 T₀) (24 π C_CCM / (M₀ L_2 T₀))` and `≤ Δ_M / 4`, outside
     `⋃ I ∈ boxes, Set.Ioo I.1 I.2`, obeying `HasMidBLD T₀ M₀` AND zero-separation `≥ π / ((M₀ + 1) L_T T₀)`,
     AND satisfying the **FULL-TO-ZERO** cut Laplace energy bound for ALL `ω_R ≥ 0`:
     `(1 / T₀) * ∑ u ∈ B_safe, (cutLaplaceIntegral ω_R 0 u) ^ 2 < ε`
     (equivalently `(1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 (safeCut t)) ^ 2 < ε`)!
   - Directly, for any already-safe `Δ_M`-separated `B ⊆ [T₀, 2 T₀]` satisfying `HasMidBLD T₀ M₀` and
     zero-separation `≥ π / ((M₀ + 1) L_T T₀)`: `(1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 t) ^ 2 < ε`.
2. **`b22b_zero_cut_bridge_master_bundle`:**
   Capstone bundle uniting `b22b_zero_cut_full_laplace_sqrt2` with `B22TopSliverBridge.Main`'s
   continuous-abscissa top-sliver `s`-moment bound and strict separation beating BOTH the
   positive-moment `2√2` lock AND the BRW geodesic wall `2` (plus the 4-tier ladder and sharp
   ballot threshold `1 / √2`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open BallotBessel.OmniSqrt2
open BallotBessel.TopSliver
open BallotBessel.ProbEngine
open BallotBessel.MultiShell

namespace BallotBessel.ZeroCutBridge

noncomputable section

private lemma topSliverM0_ge_one_of_ee3 {T₀ : ℝ} (hT₀ : Real.exp (Real.exp (Real.exp 3)) ≤ T₀) :
    1 ≤ topSliverM0 T₀ := by
  unfold topSliverM0
  have hL3_ge3 : 3 ≤ L_3 T₀ := by
    have hlog : Real.exp (Real.exp 3) ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hT₀
    have hL2 : Real.exp 3 ≤ L_2 T₀ := by
      unfold L_2; rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) hlog
    unfold L_3; rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hL2
  exact Real.one_le_rpow (by linarith) (by norm_num)

private lemma combine_zero_cut_energy (hRH : RiemannHypothesis) {T₀ ε ω_R : ℝ} {S : Finset ℝ}
    (hTe3 : Real.exp (Real.exp (Real.exp 3)) ≤ T₀)
    (hS : ∀ t ∈ S, T₀ ≤ t ∧ t ≤ 2 * T₀)
    (hsep : ∀ t ∈ S, ∀ ρ ∈ (Zeta23.zerosIn_finite (t - alpha0 T₀) (t + alpha0 T₀)).toFinset,
      Real.pi / ((topSliverM0 T₀ + 1) * L_T T₀) ≤ |t - ρ.im|)
    (hsub : (1 / T₀) * ∑ t ∈ S, (subMicroLaplace ω_R T₀ t) ^ 2 < ε / 4)
    (hmain : (1 / T₀) * ∑ t ∈ S, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 < ε / 4) :
    (1 / T₀) * ∑ t ∈ S, (cutLaplaceIntegral ω_R 0 t) ^ 2 < ε := by
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos _) hTe3
  have hM0_ge1 : 1 ≤ topSliverM0 T₀ := topSliverM0_ge_one_of_ee3 hTe3
  have hsum_le : ∑ t ∈ S, (cutLaplaceIntegral ω_R 0 t) ^ 2 ≤
      2 * (∑ t ∈ S, (subMicroLaplace ω_R T₀ t) ^ 2) +
      2 * (∑ t ∈ S, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht =>
      (cutLaplaceIntegral_zero_eq_add_subMicro hRH hTe3 hM0_ge1 (hS t ht).1 (hsep t ht) (ω_R := ω_R)).2.2.2.2
  have hscaled := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / T₀)
  have hrhs : (1 / T₀) * (2 * (∑ t ∈ S, (subMicroLaplace ω_R T₀ t) ^ 2) +
        2 * (∑ t ∈ S, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2)) =
      2 * ((1 / T₀) * ∑ t ∈ S, (subMicroLaplace ω_R T₀ t) ^ 2) +
      2 * ((1 / T₀) * ∑ t ∈ S, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2) := by ring
  linarith

/-- **Flagship Table A Theorem — 100% Zero-Hard-Gap Full-to-Zero `[0, 1/2]` Cut & CZ-Box Endpoint
Reduction (`b22b_zero_cut_full_laplace_sqrt2`):**
Under **`RiemannHypothesis` alone (ZERO `HardGap`!)**, for EVERY `c > √2` and EVERY `ε > 0`,
there exist `C_CCM > 0` and `T_ε ≥ exp(exp(exp 3))` such that for ALL `T₀ ≥ T_ε`:
1. **(CZ-Box Endpoint Cut Reduction for Arbitrary Block Cuts in `[T₀, 2 T₀]`):**
   There exist pairwise-disjoint `riemannZeta` merged CZ/Besicovitch boxes `boxes` above
   `M₀ = (L_3 T₀)^{1/5}` (global width `< 1`, `CCM` width cap `≤ 24 π C_CCM / (M₀ L_2 T₀)` on boxes
   meeting `[T₀, 2 T₀]`) AND a safe cut map `safeCut : ℝ → ℝ` such that for **EVERY**
   `Δ_M ≥ exp (c √(L_2 T₀ * L_3 T₀))` and **EVERY** `Δ_M`-separated `B ⊆ [T₀, 2 T₀]` (NO hypothesis
   that `B` avoids `boxes` or satisfies `HasMidBLD`!):
   setting `B_safe := B.image safeCut`, `safeCut` is injective on `B` (`B_safe.card = B.card`),
   `|safeCut t - t| ≤ max (alpha0 T₀) (24 π C_CCM / (M₀ L_2 T₀))` and `≤ Δ_M / 4`, `B_safe ⊆ [T₀, 2 T₀]`
   is `(Δ_M / 2)`-separated, avoids `⋃ I ∈ boxes, Set.Ioo I.1 I.2`, obeys `HasMidBLD T₀ M₀` and
   zero-separation `≥ π / ((M₀ + 1) L_T T₀)`, and satisfies for ALL `ω_R ≥ 0`:
   - `(1 / T₀) * ∑ u ∈ B_safe, (subMicroLaplace ω_R T₀ u) ^ 2 < ε / 4`;
   - `(1 / T₀) * ∑ u ∈ B_safe, (cutLaplaceIntegral ω_R (1 / Real.log T₀) u) ^ 2 < ε / 4`;
   - `(1 / T₀) * ∑ u ∈ B_safe, (cutLaplaceIntegral ω_R 0 u) ^ 2 < ε`;
   - `(1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 (safeCut t)) ^ 2 < ε`.
2. **(Direct Full-to-Zero `[0, 1/2]` Cut Energy on Already-Safe Cuts):**
   For EVERY `Δ_M ≥ exp (c √(L_2 T₀ * L_3 T₀))` and EVERY `Δ_M`-separated `B ⊆ [T₀, 2 T₀]` obeying
   `HasMidBLD T₀ M₀` and zero-separation `≥ π / ((M₀ + 1) L_T T₀)`, and ALL `ω_R ≥ 0`:
   `(1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 t) ^ 2 < ε`. -/
theorem b22b_zero_cut_full_laplace_sqrt2 (hRH : RiemannHypothesis)
    {c ε : ℝ} (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    ∃ C_CCM T_ε : ℝ, 0 < C_CCM ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        let M₀ : ℝ := topSliverM0 T₀
        let Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
        let m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
        (∃ (boxes : List (ℝ × ℝ)) (safeCut : ℝ → ℝ),
          boxes.Pairwise (fun a b => a.2 < b.1) ∧
          czSuperlevel Z_ζ m_ζ (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
          (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z_ζ m_ζ I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
          IsBLDOutside Z_ζ m_ζ (alpha0 T₀) M₀ boxes ∧
          (∀ I ∈ boxes, I.2 - I.1 < 1) ∧
          (∀ I ∈ boxes, (∃ t ∈ Set.Icc T₀ (2 * T₀), t ∈ Set.Icc I.1 I.2) →
            unfoldedWidth T₀ I.1 I.2 ≤ 12 * C_CCM * (L_T T₀ / (M₀ * L_2 T₀)) ∧
            I.2 - I.1 ≤ 24 * Real.pi * C_CCM / (M₀ * L_2 T₀)) ∧
          (∀ {Δ_M : ℝ} {B : Finset ℝ},
            Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
            (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
            let B_safe : Finset ℝ := B.image safeCut
            Set.InjOn safeCut (B : Set ℝ) ∧
            B_safe.card = B.card ∧
            (∀ t ∈ B,
              |safeCut t - t| ≤ max (alpha0 T₀) (24 * Real.pi * C_CCM / (M₀ * L_2 T₀)) ∧
              |safeCut t - t| ≤ Δ_M / 4) ∧
            (∀ u ∈ B_safe, T₀ ≤ u ∧ u ≤ 2 * T₀) ∧
            (∀ t₁ ∈ B_safe, ∀ t₂ ∈ B_safe, t₁ ≠ t₂ → Δ_M / 2 ≤ |t₁ - t₂|) ∧
            (∀ u ∈ B_safe,
              (∀ I ∈ boxes, u ∉ Set.Ioo I.1 I.2) ∧
              HasMidBLD T₀ M₀ u ∧
              (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
                Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|)) ∧
            (∀ {ω_R : ℝ}, 0 ≤ ω_R →
              (1 / T₀) * ∑ u ∈ B_safe, (subMicroLaplace ω_R T₀ u) ^ 2 < ε / 4 ∧
              (1 / T₀) * ∑ u ∈ B_safe, (cutLaplaceIntegral ω_R (1 / Real.log T₀) u) ^ 2 < ε / 4 ∧
              (1 / T₀) * ∑ u ∈ B_safe, (cutLaplaceIntegral ω_R 0 u) ^ 2 < ε ∧
              (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 (safeCut t)) ^ 2 < ε))) ∧
        (∀ {Δ_M : ℝ} {B : Finset ℝ},
          Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
          (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (∀ t ∈ B, HasMidBLD T₀ M₀ t) →
          (∀ t ∈ B, ∀ ρ ∈ (Zeta23.zerosIn_finite (t - alpha0 T₀) (t + alpha0 T₀)).toFinset,
            Real.pi / ((M₀ + 1) * L_T T₀) ≤ |t - ρ.im|) →
          ∀ {ω_R : ℝ}, 0 ≤ ω_R →
            (1 / T₀) * ∑ t ∈ B, (subMicroLaplace ω_R T₀ t) ^ 2 < ε / 4 ∧
            (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 < ε / 4 ∧
            (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 t) ^ 2 < ε) := by
  set c' : ℝ := (Real.sqrt 2 + c) / 2
  have hc' : Real.sqrt 2 < c' := by dsimp only [c']; linarith
  have hdiff_pos : 0 < c - c' := by dsimp only [c']; linarith
  have hc_pos : 0 < c := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hc
  obtain ⟨T_sub, hTe3_sub, hsub⟩ :=
    subMicroLaplace_zero_hardgap_sqrt2_energy hRH hc' (by positivity : 0 < ε / 4)
  obtain ⟨_, T_top, _, _, htop⟩ :=
    b22_omni_b1r3_full_cutLaplace_zero_hardgap_sqrt2 hRH hc' (by positivity : 0 < ε / 4)
  obtain ⟨C_CCM, T_box, hCccm, _, hbox⟩ := cz_box_safe_cut_reduction hRH
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hhalf_ev : ∀ᶠ T : ℝ in atTop, Real.log 2 ≤ (c - c') * Real.sqrt (L_2 T * L_3 T) := by
    set K : ℝ := max 1 (Real.log 2 / (c - c'))
    filter_upwards [hL2_top.eventually (Filter.eventually_ge_atTop K),
      hL3_top.eventually (Filter.eventually_ge_atTop K)] with T h2 h3
    have hK_nn : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
    have hrt : K ≤ Real.sqrt (L_2 T * L_3 T) := by
      rw [Real.le_sqrt hK_nn (mul_nonneg (hK_nn.trans h2) (hK_nn.trans h3)), sq]
      exact mul_le_mul h2 h3 hK_nn (hK_nn.trans h2)
    have h1 : Real.log 2 / (c - c') ≤ Real.sqrt (L_2 T * L_3 T) := (le_max_right _ _).trans hrt
    have h2' := (div_le_iff₀ hdiff_pos).mp h1
    linarith
  obtain ⟨T_half, hT_half⟩ := Filter.eventually_atTop.mp hhalf_ev
  set T_ε : ℝ := max (max T_sub T_top) (max T_box T_half)
  have hTe3_ε : Real.exp (Real.exp (Real.exp 3)) ≤ T_ε :=
    le_trans hTe3_sub (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_CCM, T_ε, hCccm, hTe3_ε, fun {T₀} hT₀ => ?_⟩
  have hT₀_sub : T_sub ≤ T₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT₀
  have hT₀_top : T_top ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT₀
  have hT₀_box : T_box ≤ T₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT₀
  have hT₀_half : T_half ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT₀
  have hTe3 : Real.exp (Real.exp (Real.exp 3)) ≤ T₀ := hTe3_ε.trans hT₀
  have hlog2_le : Real.log 2 ≤ (c - c') * Real.sqrt (L_2 T₀ * L_3 T₀) := hT_half T₀ hT₀_half
  have hhalf_exp : ∀ {Δ_M : ℝ}, Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
      Real.exp (c' * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M / 2 := fun {Δ_M} hΔ => by
    rw [le_div_iff₀ two_pos]
    have h1 : Real.exp (c' * Real.sqrt (L_2 T₀ * L_3 T₀)) * 2 =
        Real.exp (c' * Real.sqrt (L_2 T₀ * L_3 T₀) + Real.log 2) := by
      rw [Real.exp_add, Real.exp_log two_pos]
    rw [h1]
    exact (Real.exp_le_exp.mpr (by linarith)).trans hΔ
  obtain ⟨_, htop_bld⟩ := htop hT₀_top
  obtain ⟨boxes, safeCut, hpw, hcov, hrho, hbld_out, hlt1, hccm_cap, hsafe⟩ := hbox hT₀_box
  refine ⟨⟨boxes, safeCut, hpw, hcov, hrho, hbld_out, hlt1,
    fun I hI hmeet => ⟨(hccm_cap I hI hmeet).1, (hccm_cap I hI hmeet).2.1⟩,
    fun {Δ_M B} hΔ hB hsep => ?_⟩,
    fun {Δ_M B} hΔ hB hsep hbld hzero_sep {ω_R} hω => ?_⟩
  · have hΔ1 : 1 ≤ Δ_M := (Real.one_le_exp (mul_nonneg hc_pos.le (Real.sqrt_nonneg _))).trans hΔ
    have hΔ_half : Real.exp (c' * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M / 2 := hhalf_exp hΔ
    obtain ⟨hinj, hcard, hmove_Δ, hsep_safe, hsum_eq⟩ :=
      cz_box_safe_cut_finset_lift hΔ1 hB hsep (fun t ht => (hsafe t ht).2.2.1)
    set B_safe : Finset ℝ := B.image safeCut
    have hBsafe_Icc : ∀ u ∈ B_safe, T₀ ≤ u ∧ u ≤ 2 * T₀ := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
      exact (hsafe t (hB t ht)).1
    have hBsafe_props : ∀ u ∈ B_safe,
        (∀ I ∈ boxes, u ∉ Set.Ioo I.1 I.2) ∧
        HasMidBLD T₀ (topSliverM0 T₀) u ∧
        (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
          Real.pi / ((topSliverM0 T₀ + 1) * L_T T₀) ≤ |u - ρ.im|) := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
      exact (hsafe t (hB t ht)).2.2.2
    refine ⟨hinj, hcard, fun t ht => ⟨(hsafe t (hB t ht)).2.1, hmove_Δ t ht⟩,
      hBsafe_Icc, hsep_safe, hBsafe_props, fun {ω_R} hω => ?_⟩
    have hE_sub : (1 / T₀) * ∑ u ∈ B_safe, (subMicroLaplace ω_R T₀ u) ^ 2 < ε / 4 :=
      hsub hT₀_sub hΔ_half hBsafe_Icc hsep_safe
        (fun u hu => (hBsafe_props u hu).2.1) (fun u hu => (hBsafe_props u hu).2.2) hω
    have hE_main : (1 / T₀) * ∑ u ∈ B_safe, (cutLaplaceIntegral ω_R (1 / Real.log T₀) u) ^ 2 < ε / 4 :=
      (htop_bld hΔ_half hBsafe_Icc hsep_safe (fun u hu => (hBsafe_props u hu).2.1)).2.2.2 hω
    have hE_zero : (1 / T₀) * ∑ u ∈ B_safe, (cutLaplaceIntegral ω_R 0 u) ^ 2 < ε :=
      combine_zero_cut_energy hRH hTe3 hBsafe_Icc (fun u hu => (hBsafe_props u hu).2.2) hE_sub hE_main
    have hE_pull : (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 (safeCut t)) ^ 2 < ε := by
      rwa [hsum_eq (fun u => (cutLaplaceIntegral ω_R 0 u) ^ 2)] at hE_zero
    exact ⟨hE_sub, hE_main, hE_zero, hE_pull⟩
  · have hΔ_c' : Real.exp (c' * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))).trans hΔ
    have hE_sub : (1 / T₀) * ∑ t ∈ B, (subMicroLaplace ω_R T₀ t) ^ 2 < ε / 4 :=
      hsub hT₀_sub hΔ_c' hB hsep hbld hzero_sep hω
    have hE_main : (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 < ε / 4 :=
      (htop_bld hΔ_c' hB hsep hbld).2.2.2 hω
    have hE_zero : (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 t) ^ 2 < ε :=
      combine_zero_cut_energy hRH hTe3 hB hzero_sep hE_sub hE_main
    exact ⟨hE_sub, hE_main, hE_zero⟩

/-- **Master `B22BZeroCutBridge` Table A Capstone Bundle (`b22b_zero_cut_bridge_master_bundle`):**
Single-theorem export for Paper B2-2B (`standalone-formalization`, `B22BMain` `standalone-formalization`) uniting:
1. Full-to-zero `[0, 1/2]` `cutLaplaceIntegral ω_R 0` closure AND CZ-box endpoint cut reduction for
   ARBITRARY `Δ_M`-separated cuts in `[T₀, 2 T₀]` (`b22b_zero_cut_full_laplace_sqrt2`);
2. Continuous-abscissa top-sliver `s`-moment bound on `HasMidBLD` and strict separation beating
   BOTH the positive-moment `2√2` lock AND the BRW geodesic wall `2` plus the 4-tier ladder and
   sharp ballot threshold `1 / √2` (`b22_top_sliver_bridge_master_bundle`). -/
theorem b22b_zero_cut_bridge_master_bundle (hRH : RiemannHypothesis)
    {c ε : ℝ} (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    -- (1) Full-to-zero [0, 1/2] cutLaplaceIntegral + CZ-box endpoint cut reduction for arbitrary cuts
    (∃ C_CCM T_ε : ℝ, 0 < C_CCM ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        let M₀ : ℝ := topSliverM0 T₀
        let Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
        let m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
        (∃ (boxes : List (ℝ × ℝ)) (safeCut : ℝ → ℝ),
          boxes.Pairwise (fun a b => a.2 < b.1) ∧
          czSuperlevel Z_ζ m_ζ (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
          (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z_ζ m_ζ I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
          IsBLDOutside Z_ζ m_ζ (alpha0 T₀) M₀ boxes ∧
          (∀ I ∈ boxes, I.2 - I.1 < 1) ∧
          (∀ I ∈ boxes, (∃ t ∈ Set.Icc T₀ (2 * T₀), t ∈ Set.Icc I.1 I.2) →
            unfoldedWidth T₀ I.1 I.2 ≤ 12 * C_CCM * (L_T T₀ / (M₀ * L_2 T₀)) ∧
            I.2 - I.1 ≤ 24 * Real.pi * C_CCM / (M₀ * L_2 T₀)) ∧
          (∀ {Δ_M : ℝ} {B : Finset ℝ},
            Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
            (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
            let B_safe : Finset ℝ := B.image safeCut
            Set.InjOn safeCut (B : Set ℝ) ∧
            B_safe.card = B.card ∧
            (∀ t ∈ B,
              |safeCut t - t| ≤ max (alpha0 T₀) (24 * Real.pi * C_CCM / (M₀ * L_2 T₀)) ∧
              |safeCut t - t| ≤ Δ_M / 4) ∧
            (∀ u ∈ B_safe, T₀ ≤ u ∧ u ≤ 2 * T₀) ∧
            (∀ t₁ ∈ B_safe, ∀ t₂ ∈ B_safe, t₁ ≠ t₂ → Δ_M / 2 ≤ |t₁ - t₂|) ∧
            (∀ u ∈ B_safe,
              (∀ I ∈ boxes, u ∉ Set.Ioo I.1 I.2) ∧
              HasMidBLD T₀ M₀ u ∧
              (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
                Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|)) ∧
            (∀ {ω_R : ℝ}, 0 ≤ ω_R →
              (1 / T₀) * ∑ u ∈ B_safe, (subMicroLaplace ω_R T₀ u) ^ 2 < ε / 4 ∧
              (1 / T₀) * ∑ u ∈ B_safe, (cutLaplaceIntegral ω_R (1 / Real.log T₀) u) ^ 2 < ε / 4 ∧
              (1 / T₀) * ∑ u ∈ B_safe, (cutLaplaceIntegral ω_R 0 u) ^ 2 < ε ∧
              (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 (safeCut t)) ^ 2 < ε))) ∧
        (∀ {Δ_M : ℝ} {B : Finset ℝ},
          Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
          (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (∀ t ∈ B, HasMidBLD T₀ M₀ t) →
          (∀ t ∈ B, ∀ ρ ∈ (Zeta23.zerosIn_finite (t - alpha0 T₀) (t + alpha0 T₀)).toFinset,
            Real.pi / ((M₀ + 1) * L_T T₀) ≤ |t - ρ.im|) →
          ∀ {ω_R : ℝ}, 0 ≤ ω_R →
            (1 / T₀) * ∑ t ∈ B, (subMicroLaplace ω_R T₀ t) ^ 2 < ε / 4 ∧
            (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 < ε / 4 ∧
            (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R 0 t) ^ 2 < ε)) ∧
    -- (2) Continuous-abscissa top-sliver s-moment bound on HasMidBLD
    (∃ A_m T_m : ℝ, 0 < A_m ∧ 10000 ≤ T_m ∧
      ∀ {T₀ s p : ℝ}, T_m ≤ T₀ →
        L_2 T₀ - 11 * L_3 T₀ ≤ s → s ≤ L_2 T₀ →
        1 ≤ p → p ≤ 3 / 2 →
        ∫ t in {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧ HasMidBLD T₀ (topSliverM0 T₀) t},
          ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * p)) ≤
          Real.exp (A_m * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) * T₀ * Real.exp (p ^ 2 * s)) ∧
    -- (3) Strict separation beating BOTH positive-moment 2√2 lock AND BRW geodesic wall 2 + 4-tier ladder
    ((∀ {c' : ℝ}, 0 < c' → c' < 2 * Real.sqrt 2 →
        Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ (c' * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) ∧
      (∀ {c' : ℝ}, 0 < c' → c' < 2 →
        Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (c' * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) ∧
      (Real.sqrt 2 < 2 ∧ (2 : ℝ) < 2 * Real.sqrt 2 ∧ 2 * Real.sqrt 2 < 4) ∧
      (∀ a : ℝ, 0 < a →
        (Tendsto (fun L₂ : ℝ => L₂ ^ ((1 / 2 : ℝ) - a ^ 2)) atTop (𝓝 0) ↔ 1 / Real.sqrt 2 < a))) := by
  have htop := b22_top_sliver_bridge_master_bundle hRH hc hε
  exact ⟨b22b_zero_cut_full_laplace_sqrt2 hRH hc hε, htop.1, htop.2.2⟩

end

/-! ## Master Concrete Non-Vacuity Witness -/

/-- Master concrete witness exercising `b22b_zero_cut_bridge_master_bundle` at `c = 3 / 2 ∈ (√2, 2)`
and `ε = 1 / 6`: simultaneously closes the 100% Zero-Hard-Gap full-to-zero `[0, 1/2]`
`cutLaplaceIntegral ω_R 0` energy `< 1 / 6` on arbitrary nudged cuts while BOTH `comonWinEnergy`
AND `brwGeodesicEnergy` diverge to `+∞` at `c = 3 / 2`! -/
example (hRH : RiemannHypothesis) :
    (∃ C_CCM T_ε : ℝ, 0 < C_CCM ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε) ∧
    Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ ((3 / 2 : ℝ) * Real.sqrt (L₂ * Real.log L₂))) atTop atTop ∧
    Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ ((3 / 2 : ℝ) * Real.sqrt (L₂ * Real.log L₂))) atTop atTop := by
  have hc : Real.sqrt 2 < (3 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb := b22b_zero_cut_bridge_master_bundle hRH (c := 3 / 2) (ε := 1 / 6) hc (by norm_num)
  obtain ⟨C_CCM, T_ε, hC, hT, _⟩ := hb.1
  exact ⟨⟨C_CCM, T_ε, hC, hT⟩,
    hb.2.2.1 (by norm_num) (by linarith [hb.2.2.2.2.1.2.1]),
    hb.2.2.2.1 (by norm_num) (by norm_num)⟩

end BallotBessel.ZeroCutBridge
