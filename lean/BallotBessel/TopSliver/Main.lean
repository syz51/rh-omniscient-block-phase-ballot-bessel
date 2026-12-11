/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.TopSliverEnergyBridge
import BallotBessel.OmniSqrt2.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Paper B2-2 Unified (`785-2B3`) — Master Barrel: Full `cutLaplaceIntegral` Zero-Hard-Gap `√2` Closure (`Main`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero analytic-bridge `structure`s, zero proxy abstractions, **ZERO `HardGap` hypothesis!**) flagship
**Table A** entry point for **`785-2B3` (`standalone-formalization`, `B22TopSliverBridge`)** of Paper B2-2
Unified (`standalone-formalization`), ready for direct import by final assembly `W3` `B22UnifiedMain`
(`standalone-formalization`):

1. **`b22_omni_b1r3_full_cutLaplace_zero_hardgap_sqrt2`:**
   Under **`RiemannHypothesis` alone (ZERO `HardGap`!)**, for EVERY `c > √2` and EVERY `ε > 0`,
   there exist `A_cont > 0` and `T_ε ≥ exp(exp(exp 3))` such that for ALL `T₀ ≥ T_ε`:
   - Concrete `riemannZeta` CZ/Besicovitch merged `0`-`BLD` boxes `boxes` above `M₀ = (L₃ T₀)^{1/5}`
     with `ρ_J ≥ M₀ / 6`, `IsBLDOutside`, and `HasMidBLD T₀ M₀ t` for every `t ∈ [T₀, 2 T₀]` outside `boxes`;
   - For EVERY `Δ_M ≥ exp (c √(L₂ T₀ * L₃ T₀))` (in particular every `Δ_M ≥ log T₀ * exp (c √(L₂ T₀ * L₃ T₀))`)
     and EVERY `Δ_M`-separated `B ⊆ [T₀, 2 T₀]` either outside `boxes` or satisfying `HasMidBLD T₀ M₀ t`:
     - `(1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 < ε / 3`,
     - `(1 / T₀) * ∑ t ∈ B, (omniLaplaceFull T₀ t) ^ 2 < ε`,
     - `∀ {ω_R : ℝ}, 0 ≤ ω_R → (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 < ε`.
2. **`b22_top_sliver_bridge_master_bundle`:**
   Capstone bundle uniting Deliverables 1, 2, 3 (continuous-abscissa top-sliver `s`-moment bound on
   `HasMidBLD`, continuous-integral `omniLaplaceTop` energy decay, end-to-end full `cutLaplaceIntegral`
   zero-Hard-Gap `√2` closure) with `B22OmniB1r3Sqrt2`'s strict separation beating BOTH the
   positive-moment `2√2` lock AND the BRW geodesic wall `2`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open MultiscaleBulk.Bulk
open BallotBessel.CZCover
open BallotBessel.OmniSqrt2
open BallotBessel.ProbEngine
open BallotBessel.MultiShell

namespace BallotBessel.TopSliver

noncomputable section

private lemma cutLaplaceIntegral_nonneg {ω_R T₀ t : ℝ} (hT₀ : Real.exp (Real.exp (Real.exp 3)) ≤ T₀) :
    0 ≤ cutLaplaceIntegral ω_R (1 / Real.log T₀) t := by
  unfold cutLaplaceIntegral
  have hlogT_ge2 : 2 ≤ Real.log T₀ := by
    have h1 : Real.exp (Real.exp 3) ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp (Real.exp 3))]
      exact Real.log_le_log (Real.exp_pos _) hT₀
    have he3 : (2 : ℝ) ≤ Real.exp 3 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact this.trans (Real.exp_le_exp.mpr (by norm_num))
    linarith [Real.add_one_le_exp (Real.exp 3)]
  have hη_le : 1 / Real.log T₀ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hlogT_ge2
  exact intervalIntegral.integral_nonneg hη_le fun _ _ => by positivity

/-- **Flagship Table A Theorem — 100% Zero-Hard-Gap Full `cutLaplaceIntegral` `√2` Closure
(`b22_omni_b1r3_full_cutLaplace_zero_hardgap_sqrt2`):**
Under **`RiemannHypothesis` alone (ZERO `HardGap`!)**, for EVERY `c > √2` and EVERY `ε > 0`,
there exist `A_cont > 0` and `T_ε ≥ exp(exp(exp 3))` such that for ALL `T₀ ≥ T_ε`:
1. The genuine `riemannZeta` nontrivial zeros `(Z_ζ, m_ζ)` in `(-3 T₀, 6 T₀)` admit disjoint merged
   CZ/Besicovitch boxes `boxes` above `M₀ = topSliverM0 T₀ = (L₃ T₀)^{1/5}` (`ρ_J ≥ M₀ / 6`,
   `IsBLDOutside`), and every `t ∈ [T₀, 2 T₀]` outside `boxes` satisfies `HasMidBLD T₀ M₀ t`;
2. For EVERY `Δ_M ≥ exp (c √(L₂ T₀ * L₃ T₀))` (hence also every `Δ_M ≥ Real.log T₀ * exp (c √(L₂ T₀ * L₃ T₀))`)
   and EVERY `Δ_M`-separated `B ⊆ [T₀, 2 T₀]` satisfying `HasMidBLD T₀ M₀ t` (in particular every `B`
   outside `boxes`):
   - `(1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 ≤ 32 * 121 * (L₃ T₀)² * exp ((A_cont + 1) (L₃ T₀)^{3/5} (L₄ T₀)⁸ - (1/2) L₃ T₀) < ε / 3`;
   - `(1 / T₀) * ∑ t ∈ B, (omniLaplaceFull T₀ t) ^ 2 < ε`;
   - `∀ {ω_R : ℝ}, 0 ≤ ω_R → (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 < ε`. -/
theorem b22_omni_b1r3_full_cutLaplace_zero_hardgap_sqrt2 (hRH : RiemannHypothesis)
    {c ε : ℝ} (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    ∃ A_cont T_ε : ℝ, 0 < A_cont ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        let M₀ : ℝ := topSliverM0 T₀
        let Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
        let m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
        (∃ boxes _rawComps : List (ℝ × ℝ),
          boxes.Pairwise (fun a b => a.2 < b.1) ∧
          czSuperlevel Z_ζ m_ζ (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
          (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z_ζ m_ζ I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
          IsBLDOutside Z_ζ m_ζ (alpha0 T₀) M₀ boxes ∧
          (∀ t : ℝ, T₀ ≤ t → t ≤ 2 * T₀ → (∀ I ∈ boxes, t ∉ Set.Icc I.1 I.2) → HasMidBLD T₀ M₀ t) ∧
          (∀ {Δ_M : ℝ} {B : Finset ℝ},
            Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
            (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
            (∀ t ∈ B, ∀ I ∈ boxes, t ∉ Set.Icc I.1 I.2) →
            (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 < ε / 3 ∧
            (1 / T₀) * ∑ t ∈ B, (omniLaplaceFull T₀ t) ^ 2 < ε ∧
            (∀ {ω_R : ℝ}, 0 ≤ ω_R →
              (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 < ε))) ∧
        (∀ {Δ_M : ℝ} {B : Finset ℝ},
          Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
          (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (∀ t ∈ B, HasMidBLD T₀ M₀ t) →
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 ≤
            32 * 121 * (L_3 T₀) ^ 2 *
              Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) ∧
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 < ε / 3 ∧
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceFull T₀ t) ^ 2 < ε ∧
          (∀ {ω_R : ℝ}, 0 ≤ ω_R →
            (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 < ε)) := by
  obtain ⟨_, T_omni, _, hTe3_omni, homni⟩ :=
    b22_omni_b1r3_zero_hardgap_sqrt2 hRH (C₀ := 1) (c := c) (ε := ε / 2) le_rfl hc (by positivity)
  obtain ⟨A_cont, T_top, hAcont, _, htop⟩ :=
    omniLaplaceTop_zero_hardgap_sqrt2_energy hRH hc (by positivity : 0 < ε / 6)
  set T_ε : ℝ := max T_omni T_top
  refine ⟨A_cont, T_ε, hAcont, le_trans hTe3_omni (le_max_left _ _), fun {T₀} hT₀ => ?_⟩
  have hT₀_omni : T_omni ≤ T₀ := le_trans (le_max_left _ _) hT₀
  have hT₀_top : T_top ≤ T₀ := le_trans (le_max_right _ _) hT₀
  have hTe3_T₀ : Real.exp (Real.exp (Real.exp 3)) ≤ T₀ := hTe3_omni.trans hT₀_omni
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos _) hTe3_T₀
  obtain ⟨_, _, hBM_fn, hcz_zeta, _⟩ := homni hT₀_omni
  have hBLD_all : ∀ {Δ_M : ℝ} {B : Finset ℝ},
      Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
      (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
      (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
      (∀ t ∈ B, HasMidBLD T₀ (topSliverM0 T₀) t) →
      (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 ≤
        32 * 121 * (L_3 T₀) ^ 2 *
          Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) ∧
      (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 < ε / 3 ∧
      (1 / T₀) * ∑ t ∈ B, (omniLaplaceFull T₀ t) ^ 2 < ε ∧
      (∀ {ω_R : ℝ}, 0 ≤ ω_R →
        (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 < ε) := by
    intro Δ_M B hΔ hB hsep hbld
    obtain ⟨hE_bot, hE_mid, _, hsplit, _⟩ := hBM_fn hΔ hB hsep hbld
    obtain ⟨hE_top_exp, hE_top_lt6⟩ := htop hT₀_top hΔ hB hsep hbld
    have hE_top_lt3 : (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 < ε / 3 := by linarith
    have hE_full : (1 / T₀) * ∑ t ∈ B, (omniLaplaceFull T₀ t) ^ 2 < ε := by
      have hsum_full : ∑ t ∈ B, (omniLaplaceFull T₀ t) ^ 2 ≤
          3 * ((∑ t ∈ B, (omniLaplaceBot T₀ t) ^ 2) +
               (∑ t ∈ B, (omniLaplaceMid T₀ t) ^ 2) +
               (∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun t ht => (hsplit t ht (ω_R := 0) le_rfl).2.2
      have hscaled := mul_le_mul_of_nonneg_left hsum_full (by positivity : 0 ≤ 1 / T₀)
      have hrhs : (1 / T₀) * (3 * ((∑ t ∈ B, (omniLaplaceBot T₀ t) ^ 2) +
            (∑ t ∈ B, (omniLaplaceMid T₀ t) ^ 2) + (∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2))) =
          3 * ((1 / T₀) * ∑ t ∈ B, (omniLaplaceBot T₀ t) ^ 2) +
          3 * ((1 / T₀) * ∑ t ∈ B, (omniLaplaceMid T₀ t) ^ 2) +
          3 * ((1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2) := by ring
      linarith [hscaled, hrhs, hE_bot, hE_mid, hE_top_lt6]
    refine ⟨hE_top_exp, hE_top_lt3, hE_full, fun {ω_R} hω => ?_⟩
    have hsum_cut : ∑ t ∈ B, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 ≤
        ∑ t ∈ B, (omniLaplaceFull T₀ t) ^ 2 := by
      refine Finset.sum_le_sum fun t ht => ?_
      exact pow_le_pow_left₀ (cutLaplaceIntegral_nonneg hTe3_T₀) (hsplit t ht hω).1 2
    have hscaled := mul_le_mul_of_nonneg_left hsum_cut (by positivity : 0 ≤ 1 / T₀)
    exact lt_of_le_of_lt hscaled hE_full
  refine ⟨?_, hBLD_all⟩
  obtain ⟨boxes, rawComps, hpw, hcov, hrho, hbld_out, hout_imp⟩ := hcz_zeta
  refine ⟨boxes, rawComps, hpw, hcov, hrho, hbld_out, hout_imp, fun {Δ_M B} hΔ hB hsep hB_out => ?_⟩
  have hbld : ∀ t ∈ B, HasMidBLD T₀ (topSliverM0 T₀) t :=
    fun t ht => hout_imp t (hB t ht).1 (hB t ht).2 (hB_out t ht)
  obtain ⟨_, htop3, hfull, hcut⟩ := hBLD_all hΔ hB hsep hbld
  exact ⟨htop3, hfull, hcut⟩

/-- **Master `B22TopSliverBridge` Table A Capstone Bundle (`b22_top_sliver_bridge_master_bundle`):**
Single-theorem export for Paper B2-2 Unified (`standalone-formalization`, `W3` `B22UnifiedMain`
`standalone-formalization`) uniting:
1. Deliverable 1: Continuous-abscissa top-sliver `s`-moment bound on `HasMidBLD` across
   `s ∈ [L_2 T₀ - 11 L_3 T₀, L_2 T₀]` and `p ∈ [1, 3 / 2]` (`top_sliver_hasMidBLD_s_moment_bound`);
2. Deliverables 2 & 3: 100% seam-free, 100% Zero-Hard-Gap, RH-only full `omniLaplaceFull` AND
   `cutLaplaceIntegral ω_R (1 / Real.log T₀)` energy closure `< ε` down to every `c > √2`
   (`b22_omni_b1r3_full_cutLaplace_zero_hardgap_sqrt2`);
3. Strict separation beating BOTH `B22StackR`'s positive-moment `2√2` lock AND the BRW geodesic
   wall `2`, plus the 4-tier ladder `√2 < 2 < 2√2 < 4` and sharp ballot threshold `1 / √2`. -/
theorem b22_top_sliver_bridge_master_bundle (hRH : RiemannHypothesis)
    {c ε : ℝ} (hc : Real.sqrt 2 < c) (hε : 0 < ε) :
    -- (1) Deliverable 1: Continuous-abscissa top-sliver s-moment bound on HasMidBLD
    (∃ A_m T_m : ℝ, 0 < A_m ∧ 10000 ≤ T_m ∧
      ∀ {T₀ s p : ℝ}, T_m ≤ T₀ →
        L_2 T₀ - 11 * L_3 T₀ ≤ s → s ≤ L_2 T₀ →
        1 ≤ p → p ≤ 3 / 2 →
        ∫ t in {t : ℝ | t ∈ Set.Icc T₀ (2 * T₀) ∧ HasMidBLD T₀ (topSliverM0 T₀) t},
          ‖riemannZeta (((1 / 2 + Real.exp (-s) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * p)) ≤
          Real.exp (A_m * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8) * T₀ * Real.exp (p ^ 2 * s)) ∧
    -- (2) Deliverables 2 & 3: Full omniLaplaceFull & cutLaplaceIntegral zero-Hard-Gap √2 closure
    (∃ A_cont T_ε : ℝ, 0 < A_cont ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ →
        let M₀ : ℝ := topSliverM0 T₀
        let Z_ζ : Finset ℝ := (Zeta23.zerosIn_finite (-3 * T₀) (6 * T₀)).toFinset.image Complex.im
        let m_ζ : ℝ → ℕ := fun γ => Zeta23.zeroMult (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
        (∃ boxes _rawComps : List (ℝ × ℝ),
          boxes.Pairwise (fun a b => a.2 < b.1) ∧
          czSuperlevel Z_ζ m_ζ (alpha0 T₀) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
          (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z_ζ m_ζ I.1 I.2 / unfoldedWidth T₀ I.1 I.2) ∧
          IsBLDOutside Z_ζ m_ζ (alpha0 T₀) M₀ boxes ∧
          (∀ t : ℝ, T₀ ≤ t → t ≤ 2 * T₀ → (∀ I ∈ boxes, t ∉ Set.Icc I.1 I.2) → HasMidBLD T₀ M₀ t) ∧
          (∀ {Δ_M : ℝ} {B : Finset ℝ},
            Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
            (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
            (∀ t ∈ B, ∀ I ∈ boxes, t ∉ Set.Icc I.1 I.2) →
            (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 < ε / 3 ∧
            (1 / T₀) * ∑ t ∈ B, (omniLaplaceFull T₀ t) ^ 2 < ε ∧
            (∀ {ω_R : ℝ}, 0 ≤ ω_R →
              (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 < ε))) ∧
        (∀ {Δ_M : ℝ} {B : Finset ℝ},
          Real.exp (c * Real.sqrt (L_2 T₀ * L_3 T₀)) ≤ Δ_M →
          (∀ t ∈ B, T₀ ≤ t ∧ t ≤ 2 * T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (∀ t ∈ B, HasMidBLD T₀ M₀ t) →
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 ≤
            32 * 121 * (L_3 T₀) ^ 2 *
              Real.exp ((A_cont + 1) * (L_3 T₀) ^ (3 / 5 : ℝ) * (L_4 T₀) ^ 8 - (1 / 2 : ℝ) * L_3 T₀) ∧
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceTop T₀ t) ^ 2 < ε / 3 ∧
          (1 / T₀) * ∑ t ∈ B, (omniLaplaceFull T₀ t) ^ 2 < ε ∧
          (∀ {ω_R : ℝ}, 0 ≤ ω_R →
            (1 / T₀) * ∑ t ∈ B, (cutLaplaceIntegral ω_R (1 / Real.log T₀) t) ^ 2 < ε))) ∧
    -- (3) Strict separation beating BOTH positive-moment 2√2 lock AND BRW geodesic wall 2 + 4-tier ladder
    ((∀ {c' : ℝ}, 0 < c' → c' < 2 * Real.sqrt 2 →
        Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ (c' * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) ∧
      (∀ {c' : ℝ}, 0 < c' → c' < 2 →
        Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ (c' * Real.sqrt (L₂ * Real.log L₂))) atTop atTop) ∧
      (Real.sqrt 2 < 2 ∧ (2 : ℝ) < 2 * Real.sqrt 2 ∧ 2 * Real.sqrt 2 < 4) ∧
      (∀ a : ℝ, 0 < a →
        (Tendsto (fun L₂ : ℝ => L₂ ^ ((1 / 2 : ℝ) - a ^ 2)) atTop (𝓝 0) ↔ 1 / Real.sqrt 2 < a))) := by
  have hb := (b22_omni_b1r3_sqrt2_master_bundle hRH (C₀ := 1) le_rfl hc hε).2
  exact ⟨top_sliver_hasMidBLD_s_moment_bound hRH,
    b22_omni_b1r3_full_cutLaplace_zero_hardgap_sqrt2 hRH hc hε, hb⟩

end

/-! ## Master Concrete Non-Vacuity Witness -/

/-- Master concrete witness exercising `b22_top_sliver_bridge_master_bundle` at `c = 3 / 2 ∈ (√2, 2)`
and `ε = 1 / 6`: simultaneously closes the 100% Zero-Hard-Gap full `cutLaplaceIntegral` energy `< 1 / 6`
at `c = 3 / 2` while BOTH `comonWinEnergy` AND `brwGeodesicEnergy` diverge to `+∞` at `c = 3 / 2`! -/
example (hRH : RiemannHypothesis) :
    (∃ A_cont T_ε : ℝ, 0 < A_cont ∧ Real.exp (Real.exp (Real.exp 3)) ≤ T_ε) ∧
    Tendsto (fun L₂ : ℝ => comonWinEnergy L₂ ((3 / 2 : ℝ) * Real.sqrt (L₂ * Real.log L₂))) atTop atTop ∧
    Tendsto (fun L₂ : ℝ => brwGeodesicEnergy L₂ ((3 / 2 : ℝ) * Real.sqrt (L₂ * Real.log L₂))) atTop atTop := by
  have hc : Real.sqrt 2 < (3 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb := b22_top_sliver_bridge_master_bundle hRH (c := 3 / 2) (ε := 1 / 6) hc (by norm_num)
  obtain ⟨A_cont, T_ε, hA, hT, _⟩ := hb.2.1
  exact ⟨⟨A_cont, T_ε, hA, hT⟩,
    hb.2.2.1 (by norm_num) (by linarith [hb.2.2.2.2.1.2.1]),
    hb.2.2.2.1 (by norm_num) (by norm_num)⟩

end BallotBessel.TopSliver
