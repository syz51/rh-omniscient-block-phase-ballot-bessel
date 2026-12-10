/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.ShellBase.PureAHBaseMain
import BallotBessel.ShellBase.P6A_VitaliBoxExcision
import BallotBessel.ShellBase.P6A2_HLKernelBound
import BallotBessel.ShellBase.P6B_ZeroHardGapBulkShift
import BallotBessel.ShellBase.P6B2_ZeroHardGapINegBulk
import BallotBessel.ShellBase.P6C1_ZeroHardGapNearTransfer
import BallotBessel.ShellBase.P6C2_SubMicroscopicBulkINeg
import BallotBessel.ShellBase.P7A_PerforatedCauchyPompeiu
import BallotBessel.ShellBase.P7B_TinyBoxResidueAndWallCap

/-!
# Paper B2-2 Wave 1A Unified Master Barrel (`BallotBessel.ShellBase.Main`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero new analytic-bridge `structure`s, zero proxy abstractions) Wave-1A foundation for
Paper B2-2 Unified (`standalone-formalization` / `standalone-formalization`), ready for direct import by
Wave 2 (`B22ShiftedHarper`, `B22StackR`) and Wave 3 (`B22UnifiedMain`):

1. **Part 1A (`PureAHBaseMain`):** Complete port of all 21 pure-Mathlib `PureAHCauchyPompeiu`
   modules (`E = ∅` base layer: Lemma 1 sub-microscopic `I_{-1}(α, T₀) ≪_δ α⁻¹`, Theorem 2
   sharp-cutoff Cauchy–Pompeiu `∂̄` shell collapse, Theorem 3 unconditional RH-only refutations,
   Proposition 7 `ACUE~(N)` vs `CUE(N)` & quantitative phase-boundary collapse).
2. **Part 1B Theorem 1 (`P6A`, `P6A2`, `P6B`, `P6B2`, `P6C1`, `P6C2` — `companion-result` Thm. 1):**
   Vitali / Hardy–Littlewood disjoint box excision around arbitrary bad zero sets `E` (zero
   spacing or simplicity assumptions on `E`), bad-zero Hadamard shift-kernel bound, shifted
   and sub-microscopic bulk negative moments `I_{-1}(α; G(λ)) ≪_{δ, λ} α⁻¹` down to `α → 0⁺`,
   and direct surviving-bulk bridge to `B25MultiscaleBulk` and `B25OptLambdaHarper`.
3. **Part 1B Theorem 2 (`P7A`, `P7B` — `companion-result` Thm. 2):**
   Perforated-domain Cauchy–Pompeiu Green identity on `Ω \ ⋃ B_j` with micro-strip & horizontal-neck
   `L²` annihilation (`η → 0⁺`), exact `O(η⁻¹)` pole-residue and `O(η)` horizontal-wall cancellation
   down to `O(η²)` continuously through exact double zeros (`η = 0`), and explicit perforated-wall
   boundary cap `≤ 289 / 256`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Metric Real Set Filter Topology
open HardGapBarrier1
open HardGapBarrier1.HarperComb
open HardGapBarrier1.ShellLowerBound
open HardGapBarrier1.SubharmonicDisk
open MultiscaleBulk.Bulk
open BallotBessel.ShellBase.AlgebraicCore

namespace BallotBessel.ShellBase

noncomputable section

/-- **Wave 1A Part 1B Theorem 1 Bundle (`companion-result` Thm. 1 — Vitali Disjoint Box Excision &
Sub-Microscopic Zero-Hard-Gap Bulk Negative Moments):**
Bundles Vitali disjoint covering (`hl_vitali_disjoint_excision`, `hl_vitali_excision_T_budget`),
bad-zero Hadamard kernel summation (`hl_hadamard_kernel_sum_le_LT`), shifted & `E_good_gap`
bulk Harper bounds (`zero_hardgap_I_neg_subset_shifted`, `zero_hardgap_I_neg_subset_E_good_gap`),
sub-microscopic bulk `I_{-1}(α; G(λ)) ≪_{δ, λ} α⁻¹` down to `α → 0⁺` (`zero_hardgap_submicroscopic_I_neg_on_G`),
and the `B25MultiscaleBulk` / `B25OptLambdaHarper` surviving-bulk bridge (`zero_hardgap_B25_bulk_bridge`). -/
theorem b22_part1b_thm1_vitali_bulk_excision_bundle (hRH : RiemannHypothesis)
    {δ lam : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) :
    (∀ (E : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ E, 1 ≤ m γ) →
      ∀ {τ gap : ℝ}, 0 < τ → 0 ≤ gap →
        ∃ comps : List (ℝ × ℝ),
          (∀ I ∈ comps, I.1 ≤ I.2) ∧
          comps.Pairwise (fun a b => a.2 + gap < b.1) ∧
          (∀ u : ℝ, hlExceeds E m τ u → ∃ I ∈ comps, u ∈ Set.Icc I.1 I.2) ∧
          comps.length ≤ E.card ∧
          (comps.map (fun I => I.2 - I.1)).sum ≤ 3 * totalBadMass E m / τ + gap * (E.card : ℝ) ∧
          MeasureTheory.volume (⋃ I ∈ comps, Set.Icc I.1 I.2) ≤
            ENNReal.ofReal (3 * totalBadMass E m / τ + gap * (E.card : ℝ))) ∧
    (∀ (E : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ E, 1 ≤ m γ) →
      ∀ {T η_e : ℝ}, 2 * Real.pi < T →
        totalBadMass E m ≤ η_e * (T * L_T T / (2 * Real.pi)) →
        ∃ comps : List (ℝ × ℝ),
          (∀ I ∈ comps, I.1 ≤ I.2) ∧
          comps.Pairwise (fun a b => a.2 < b.1) ∧
          (∀ u ∈ hlBadSet E m T lam, ∃ I ∈ comps, u ∈ Set.Icc I.1 I.2) ∧
          comps.length ≤ E.card ∧
          (comps.map (fun I => I.2 - I.1)).sum ≤ (3 * η_e / lam) * T ∧
          MeasureTheory.volume (hlBadSet E m T lam) ≤ ENNReal.ofReal ((3 * η_e / lam) * T)) ∧
    (∀ (E : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ E, 1 ≤ m γ) →
      ∀ {T u α Δ : ℝ}, 2 * Real.pi < T → u ∉ hlBadSet E m T lam → 0 ≤ α → 0 < Δ →
        (∑ γ ∈ E, (m γ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)))) ≤
          (lam / 2) * Δ * L_T T) ∧
    (∀ {k c : ℝ}, 0 < k → 0 < c →
      ∃ C_k : ℝ, 0 < C_k ∧
        ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
          ZeroHardGapSplit δ T₀ E → c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
          I_neg_subset k α T₀ (G_bulk E T₀ lam) ≤ C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) ∧
    (∀ {k : ℝ}, 0 < k →
      ∃ C_k : ℝ, 0 < C_k ∧
        ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
          ZeroHardGapSplit δ T₀ E → 0 ≤ α → α ≤ 1 / 2 →
          I_neg_subset k α T₀ (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E) ≤ C_k * (logScale T₀ α) ^ (k ^ 2)) ∧
    (∃ C_sub : ℝ, 0 < C_sub ∧
      ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp 10 ≤ T₀ →
        ZeroHardGapSplit δ T₀ E → 0 < α → α ≤ 1 / 2 →
        I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_sub / α) ∧
    (∀ {k M₀ C₀ C₁ C_H : ℝ}, 0 < k → 1 ≤ M₀ → 1 ≤ C₀ → 0 ≤ C₁ → 0 < C_H →
      (∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
        ∀ (T : ℝ) (E : Set ℝ), T₀ ≤ T →
          M_hor_subset k T (alpha0 T) (B_L T C₀ C₁ ∩ {ρ : ℂ | ρ.im ∉ E}) ≤
            K_Har * T * (L_T T) ^ (1 + k ^ 2) ∧
          J_neg_subset k T (B_L T C₀ C₁ ∩ {ρ : ℂ | ρ.im ∉ E}) ≤
            C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)) ∧
      (∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
        ∀ (T : ℝ) (E : Set ℝ), T₀ ≤ T →
          J_neg_subset k T (B_W T M₀ C₀ (C_H / L_2 T) ∩ {ρ : ℂ | ρ.im ∉ E}) ≤
            C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2))) := by
  obtain ⟨C_sub, hC_sub, hSub⟩ := zero_hardgap_submicroscopic_I_neg_on_G hδ0 hδ_half hlam
  exact ⟨fun E m hm {_ _} hτ hgap => hl_vitali_disjoint_excision E m hm hτ hgap,
         fun E m hm {_ _} hT hbd => hl_vitali_excision_T_budget E m hm hT hlam hbd,
         fun E m hm {_ _ _ _} hT hgood hα hΔ => hl_hadamard_kernel_sum_le_LT E m hm hT hlam hgood hα hΔ,
         fun {_ _} hk hc => by
           obtain ⟨C_k, hCk, hB⟩ := zero_hardgap_I_neg_subset_shifted hδ0 hδ_half hlam hk hc
           exact ⟨C_k, hCk, fun hT hZ hαc hαh => hB hT hRH hZ hαc hαh⟩,
         fun {_} hk => by
           obtain ⟨C_k, hCk, hB⟩ := zero_hardgap_I_neg_subset_E_good_gap hδ0 hδ_half hlam hk
           exact ⟨C_k, hCk, fun hT hZ hα0 hαh => hB hT hRH hZ hα0 hαh⟩,
         ⟨C_sub, hC_sub, fun hT hZ hα0 hαh => hSub hT hRH hZ hα0 hαh⟩,
         fun hk hM₀ hC₀ hC₁ hCH => zero_hardgap_B25_bulk_bridge hRH hk hM₀ hC₀ hC₁ hCH⟩

/-- **Wave 1A Part 1B Theorem 2 Bundle (`companion-result` Thm. 2 — Perforated Tiny-Box Cauchy–Pompeiu `∂̄`
Annihilation, `O(η²)` Coalescing-Pair Cancellation & Explicit `289/256` Wall Cap):**
Bundles `perforated_cauchy_pompeiu_identity`, `perforated_residual_l2_tendsto_zero`,
`close_pair_individual_residue_blowup`, `close_pair_analytic_residue_cancel_O_sq`,
`tiny_box_pair_contour_O_sq`, and `perforated_wall_boundary_cap_289_256`. -/
theorem b22_part1b_thm2_perforated_cp_bundle (hRH : RiemannHypothesis) :
    (∀ {M_sl X₁ X₂ t η : ℝ} {θ : ℝ → ℝ}, 0 < η → η < 1 / 8 →
      ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ),
        12 ≤ T₁ → PerforatedConfig M_sl θ T₁ T₂ boxes →
        (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, cpIntegrand θ X₁ X₂ t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) =
          (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, cpIntegrand θ X₁ X₂ t ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)) -
          (Complex.I / (2 * Real.pi)) * horCutIntegral θ X₁ X₂ t η T₂ +
          (Complex.I / (2 * Real.pi)) * horCutIntegral θ X₁ X₂ t η T₁ +
          perfDbarIntegral θ X₁ X₂ t η T₁ T₂ boxes +
          perfBoxSum θ X₁ X₂ t boxes +
          perfResidual θ X₁ X₂ t η T₁ T₂ boxes) ∧
    (∀ {T₀ M_sl X₁ X₂ T₁ T₂ : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox},
      0 < T₀ → 12 ≤ T₁ → 0 < X₁ → X₁ ≤ X₂ → PerforatedConfig M_sl θ T₁ T₂ boxes →
      Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀), ‖perfResidual θ X₁ X₂ t η T₁ T₂ boxes‖ ^ 2)
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ {H : ℂ → ℂ} {ρ₀ : ℂ}, ContinuousAt H ρ₀ → H ρ₀ ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, d ≠ 0 → |d| < r →
        ‖H ρ₀‖ / (4 * |d|) ≤ ‖H (ρ₀ + (d : ℂ) * Complex.I) / (2 * (d : ℂ) * Complex.I)‖ ∧
        ‖H ρ₀‖ / (4 * |d|) ≤ ‖H (ρ₀ - (d : ℂ) * Complex.I) / (-(2 * (d : ℂ) * Complex.I))‖) ∧
    (∀ {H : ℂ → ℂ} {ρ₀ : ℂ}, AnalyticAt ℂ H ρ₀ →
      (∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
        ∀ d : ℝ, |d| < r → ‖pairResSum H ρ₀ d - deriv H ρ₀‖ ≤ C * d ^ 2) ∧
      ContinuousAt (pairResSum H ρ₀) 0) ∧
    (∀ {g : ℂ → ℂ} {ρ₀ : ℂ} {α h M_g : ℝ}, 0 < α → 0 < h → 0 ≤ M_g →
      ContinuousOn g (rectC (ρ₀.re - α) (ρ₀.re + α) (ρ₀.im - h) (ρ₀.im + h)) →
      (∀ s : ℂ, s.re ∈ Set.Icc (ρ₀.re - α) (ρ₀.re + α) →
                s.im ∈ Set.Icc (ρ₀.im - h) (ρ₀.im + h) → ‖g s‖ ≤ M_g) →
      let r_w : ℝ := min α h
      ∀ d : ℝ, |d| ≤ r_w / 2 →
        ‖pairBoxContour g ρ₀ α h d - pairBoxContour g ρ₀ α h 0‖ ≤
          (4 / (3 * Real.pi)) * (2 * h + 2 * α) * M_g / r_w ^ 4 * d ^ 2) ∧
    (∀ {L_T η δ_b : ℝ}, 0 < L_T → 0 ≤ η → η ≤ 1 / 2 → 1 ≤ δ_b →
      let α : ℝ := 2 * Real.pi * δ_b / L_T
      let d : ℝ := Real.pi * η / L_T
      (1 + η ^ 2 / (4 * δ_b ^ 2)) ^ 2 ≤ 289 / 256 ∧
      (∀ (s ρ₀ : ℂ), |s.re - ρ₀.re| = α →
        ‖(s - ρ₀) ^ 2‖ ^ 2 ≤ (1 + η ^ 2 / (16 * δ_b ^ 2)) * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2 ∧
        ‖(s - ρ₀) ^ 2‖ ^ 2 ≤ (289 / 256 : ℝ) * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2) ∧
      (∀ (s ρ₀ : ℂ), 2 * α ≤ |s.im - ρ₀.im| →
        ‖(s - ρ₀) ^ 2‖ ^ 2 ≤ (289 / 256 : ℝ) * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2) ∧
      (1 + (1 / 2 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2)) ^ 2 = 289 / 256) :=
  ⟨fun {_ _ _ _ _ _} hη0 hη8 boxes T₁ T₂ h12 hcfg => perforated_cauchy_pompeiu_identity hRH hη0 hη8 boxes T₁ T₂ h12 hcfg,
   fun {_ _ _ _ T₁ T₂ _ boxes} hT₀ h12 hX₁ hX₁₂ hcfg => perforated_residual_l2_tendsto_zero hRH hT₀ hX₁ hX₁₂ boxes T₁ T₂ h12 hcfg,
   fun {_ _} hH hH0 => close_pair_individual_residue_blowup hH hH0,
   fun {_ _} hH => close_pair_analytic_residue_cancel_O_sq hH,
   fun {_ _ _ _ _} hα hh hMg hcont hbd d hd => tiny_box_pair_contour_O_sq hα hh hMg hcont hbd d hd,
   fun {_ _ _} hLT hη0 hη1 hδ => perforated_wall_boundary_cap_289_256 hLT hη0 hη1 hδ⟩

/-- **Unified Wave 1A Master Bundle (`b22_pure_ah_base_master_bundle`):**
Compact top-level summary entry point combining the core headline results from:
1. Part 1A (`PureAHBaseMain`): Lemma 1 sub-microscopic Hard-Gap `I_{-1}(α, T₀) ≪_δ α⁻¹` (`α ∈ (0, 1/2]`),
   Theorem 2 sharp-cutoff Cauchy–Pompeiu shell collapse, and Theorem 3 Strict Pure `AH` (`N̄(t)`) refutation;
2. Part 1B Thm. 1 (`b22_part1b_thm1_vitali_bulk_excision_bundle`): sub-microscopic zero-hard-gap bulk
   `I_{-1}(α; G(λ)) ≪_{δ, λ} α⁻¹` (`α ∈ (0, 1/2]`) and the `(3 η_e / λ) T` Vitali excision budget;
3. Part 1B Thm. 2 (`b22_part1b_thm2_perforated_cp_bundle`): perforated-domain `L²` residual annihilation,
   analytic `O(η²)` close-pair cancellation continuously through `η = 0`, and the explicit `289/256` wall cap.
For the full component-level APIs (including Proposition 7 `ACUE~(N)` vs `CUE(N)`, all 7 Theorem 3
refutations, general-`k` bulk Harper / `B25` bridges, and `perforated_cauchy_pompeiu_identity` /
`tiny_box_pair_contour_O_sq`), import `flagship_*`, `b22_part1b_thm1_vitali_bulk_excision_bundle`,
and `b22_part1b_thm2_perforated_cp_bundle` directly from this module. -/
theorem b22_pure_ah_base_master_bundle (hRH : RiemannHypothesis)
    {δ lam : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) :
    -- (1) Part 1A Flagship Lemma 1 (`α ≤ 1/2`) + Thm 2 + Thm 3 (`N̄(t)`)
    ((∃ C_δ : ℝ, 0 < C_δ ∧
        ∀ T₀ α : ℝ, Real.exp 10 ≤ T₀ →
          RiemannHypothesis → HardGap δ T₀ → 0 < α → α ≤ 1 / 2 → I_neg 1 α T₀ ≤ C_δ / α) ∧
     (∃ C_cp T_cp : ℝ, 0 < C_cp ∧ Real.exp 48 ≤ T_cp ∧
        ∀ {c₀ T₀ M_sl : ℝ} {θ : ℝ → ℝ},
          2 ≤ c₀ → T_cp ≤ T₀ → (2 * Real.pi * c₀) ^ 2 ≤ T₀ →
          RiemannHypothesis → HardGap δ (5 / 8 * T₀) → HardGap δ (5 / 4 * T₀) →
          PhaseInterpolantOn (5 / 8 * T₀) (5 / 2 * T₀) M_sl θ →
          shellEnergyUnweighted c₀ T₀ ≤
            C_cp * (c₀ ^ (-(1 / 2 : ℝ)) + M_sl ^ 2 / Real.log c₀) +
            C_cp * (c₀ ^ 2 + M_sl ^ 2 + 1) / Real.log T₀) ∧
     (∀ T_start : ℝ, ∃ T₀ : ℝ, T_start ≤ T₀ ∧ ¬ StrictPureAH_Nbar (T₀ / 4) (4 * T₀))) ∧
    -- (2) Part 1B Thm 1: sub-microscopic zero-hard-gap `I_{-1}(α; G(λ)) ≪ α⁻¹` + Vitali `(3 η_e / λ) T` budget
    ((∃ C_sub : ℝ, 0 < C_sub ∧
        ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp 10 ≤ T₀ →
          ZeroHardGapSplit δ T₀ E → 0 < α → α ≤ 1 / 2 →
          I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_sub / α) ∧
     (∀ (E : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ E, 1 ≤ m γ) →
        ∀ {T η_e : ℝ}, 2 * Real.pi < T →
          totalBadMass E m ≤ η_e * (T * L_T T / (2 * Real.pi)) →
          ∃ comps : List (ℝ × ℝ),
            (∀ I ∈ comps, I.1 ≤ I.2) ∧
            comps.Pairwise (fun a b => a.2 < b.1) ∧
            (∀ u ∈ hlBadSet E m T lam, ∃ I ∈ comps, u ∈ Set.Icc I.1 I.2) ∧
            comps.length ≤ E.card ∧
            (comps.map (fun I => I.2 - I.1)).sum ≤ (3 * η_e / lam) * T ∧
            MeasureTheory.volume (hlBadSet E m T lam) ≤ ENNReal.ofReal ((3 * η_e / lam) * T))) ∧
    -- (3) Part 1B Thm 2: Perforated CP `L²` annihilation + `O(η²)` cancel + `289/256` wall cap
    ((∀ {T₀ M_sl X₁ X₂ T₁ T₂ : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox},
        0 < T₀ → 12 ≤ T₁ → 0 < X₁ → X₁ ≤ X₂ → PerforatedConfig M_sl θ T₁ T₂ boxes →
        Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀), ‖perfResidual θ X₁ X₂ t η T₁ T₂ boxes‖ ^ 2)
          (𝓝[>] 0) (𝓝 0)) ∧
     (∀ {H : ℂ → ℂ} {ρ₀ : ℂ}, AnalyticAt ℂ H ρ₀ →
        (∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
          ∀ d : ℝ, |d| < r → ‖pairResSum H ρ₀ d - deriv H ρ₀‖ ≤ C * d ^ 2) ∧
        ContinuousAt (pairResSum H ρ₀) 0) ∧
     (∀ {L_T η δ_b : ℝ}, 0 < L_T → 0 ≤ η → η ≤ 1 / 2 → 1 ≤ δ_b →
        let α : ℝ := 2 * Real.pi * δ_b / L_T
        let d : ℝ := Real.pi * η / L_T
        (1 + η ^ 2 / (4 * δ_b ^ 2)) ^ 2 ≤ 289 / 256 ∧
        (∀ (s ρ₀ : ℂ), |s.re - ρ₀.re| = α →
          ‖(s - ρ₀) ^ 2‖ ^ 2 ≤ (1 + η ^ 2 / (16 * δ_b ^ 2)) * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2 ∧
          ‖(s - ρ₀) ^ 2‖ ^ 2 ≤ (289 / 256 : ℝ) * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2) ∧
        (∀ (s ρ₀ : ℂ), 2 * α ≤ |s.im - ρ₀.im| →
          ‖(s - ρ₀) ^ 2‖ ^ 2 ≤ (289 / 256 : ℝ) * ‖(s - ρ₀) ^ 2 + (d : ℂ) ^ 2‖ ^ 2) ∧
        (1 + (1 / 2 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2)) ^ 2 = 289 / 256)) := by
  have h1a_l1 := flagship_lemma1_submicroscopic_I_neg hδ0 hδ_half
  have h1a_t2 := flagship_thm2_cauchy_pompeiu_shell_collapse hδ0 hδ_half
  have h1a_t3 := flagship_thm2_unconditional_rh_refutations hRH
  have h1b_t1 := b22_part1b_thm1_vitali_bulk_excision_bundle hRH hδ0 hδ_half hlam
  have h1b_t2 := b22_part1b_thm2_perforated_cp_bundle hRH
  exact ⟨⟨h1a_l1.1, h1a_t2, h1a_t3.2.1⟩,
         ⟨h1b_t1.2.2.2.2.2.1, h1b_t1.2.1⟩,
         ⟨h1b_t2.2.1, h1b_t2.2.2.2.1, h1b_t2.2.2.2.2.2⟩⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `b22_pure_ah_base_master_bundle` instantiates cleanly at `δ = 1/4, lam = 1/2`,
discharging strict Pure AH in `N̄(t)` past `T = 2026`, sub-microscopic zero-hard-gap bulk `I_{-1}`,
and the exact `289/256` wall cap at `L_T = 20, η = 1/2, δ_b = 1`. -/
example (hRH : RiemannHypothesis) :
    (∃ T₀ : ℝ, 2026 ≤ T₀ ∧ ¬ StrictPureAH_Nbar (T₀ / 4) (4 * T₀)) ∧
    (∃ C_sub : ℝ, 0 < C_sub ∧
      ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp 10 ≤ T₀ →
        ZeroHardGapSplit (1 / 4) T₀ E → 0 < α → α ≤ 1 / 2 →
        I_neg_subset 1 α T₀ (G_bulk E T₀ (1 / 2)) ≤ C_sub / α) ∧
    ((1 + (1 / 2 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2)) ^ 2 = 289 / 256) := by
  have hM := b22_pure_ah_base_master_bundle hRH (δ := 1 / 4) (lam := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hM.1.2.2 2026, hM.2.1.1,
         (hM.2.2.2.2 (by norm_num : (0 : ℝ) < 20) (by norm_num) le_rfl le_rfl).2.2.2⟩

end BallotBessel.ShellBase
