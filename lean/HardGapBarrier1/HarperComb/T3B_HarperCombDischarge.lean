/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_HarperDecomp
import HardGapBarrier1.HarperComb.T3B_PeriodicComb
import HardGapBarrier1.HarperComb.T3B_PointwiseLittlewood

/-!
# Track 3B — Pure-Mathlib Harper & Comb Master Barrel (`T3B_HarperCombDischarge`)

Headline Module 5 (final assembly) of Track 3B (`standalone-formalization`):
exports `hardgap_harper_comb_bundle` uniting all four 100%-Mathlib-only Track-3B theorems for every
`δ_gap ∈ (0, 1/2]` and `β > 0` with `M`-uniform constants `K_Har`, `C_Lit`, `T_har > exp(exp 1)`,
`0` `sorry`, `0` custom axioms, and `0` analytic-bridge structures.
-/

set_option autoImplicit false

open Real
open HardGapBarrier1

namespace HardGapBarrier1.HarperComb

noncomputable section

/-- **Track 3B Master Pure-Mathlib Bundle:**
For every `δ_gap ∈ (0, 1/2]` and `β > 0`, produces `M`-uniform constants `K_Har > 0`, `C_Lit ≥ 1`,
and `T_har > exp(exp 1)` simultaneously witnessing:
1. Sharp continuous negative moment `I_{-k}(α, T₀) ≪ min(log T₀, 1/α)^{k²}` (`∀ k > 0, c > 0`);
2. Sharp discrete Gonek–Hejhal moment `J_{-k}(T₀) ≪ T₀ (log T₀)^{(k-1)²}` (`∀ k > 0`);
3. No-cap `N̄`-periodic `0B` Fejér-comb bound on `1 ≤ M ≤ T₀^{3/20}`;
4. Pointwise Hard-Gap Littlewood ceiling on `M > T₀^{3/20}`. -/
theorem hardgap_harper_comb_bundle {δ_gap β : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hβ0 : 0 < β) :
    ∃ K_Har C_Lit T_har : ℝ,
      0 < K_Har ∧ 1 ≤ C_Lit ∧ Real.exp (Real.exp 1) < T_har ∧
      (∀ k c : ℝ, 0 < k → 0 < c →
        ∃ C_k : ℝ, 0 < C_k ∧
          ∀ T₀ α : ℝ, T_har ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
            c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
            I_neg k α T₀ ≤ C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) ∧
      (∀ k : ℝ, 0 < k →
        ∃ C_k : ℝ, 0 < C_k ∧
          ∀ T₀ : ℝ, T_har ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
            J_neg k T₀ ≤ C_k * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2)) ∧
      (∀ (m : UncorrelatedBlockPhaseModel) (M T₀ : ℝ),
        1 ≤ M → T_har ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        M ≤ T₀ ^ (3 / 20 : ℝ) →
        E_cut m δ_gap β M T₀ ≤
          K_Har * (m.v1 / (β * Real.log (Real.log T₀))) * (1 + Real.log T₀ / M)) ∧
      (∀ (m : UncorrelatedBlockPhaseModel) (M T₀ : ℝ),
        1 ≤ M → T_har ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        T₀ ^ (3 / 20 : ℝ) < M →
        E_cut m δ_gap β M T₀ ≤
          C_Lit * (Real.log T₀ / M) *
            Real.exp (2 * C_Lit * Real.log T₀ / Real.log (Real.log T₀))) := by
  obtain ⟨K_Har, T_comb, hK_pos, hT_comb_gt, hcomb⟩ := comb_cut_bound hδ0 hδ_half hβ0
  obtain ⟨C_Lit, hCL1, hlit⟩ := pointwise_littlewood_cut_bound (β := β) hδ0 hδ_half hβ0
  set T_har : ℝ := max harperT0Min T_comb
  have hT_har_gt : Real.exp (Real.exp 1) < T_har :=
    lt_of_lt_of_le hT_comb_gt (le_max_right _ _)
  have hT_ee2_le : Real.exp (Real.exp 2) + 1 ≤ T_har :=
    le_trans (le_max_left _ _) (le_max_left harperT0Min T_comb)
  refine ⟨K_Har, C_Lit, T_har, hK_pos, hCL1, hT_har_gt, ?_, ?_, ?_, ?_⟩
  · intro k c hk hc
    obtain ⟨C_k, hCk, hI⟩ := hardgap_harper_I_neg_bound hδ0 hδ_half k c hk hc
    exact ⟨C_k, hCk, fun T₀ α hT₀ hRH hHG hαc hα_half =>
      hI T₀ α (le_trans hT_ee2_le hT₀) hRH hHG hαc hα_half⟩
  · intro k hk
    obtain ⟨C_k, hCk, hJ⟩ := hardgap_harper_J_neg_bound hδ0 hδ_half k hk
    exact ⟨C_k, hCk, fun T₀ hT₀ hRH hHG =>
      hJ T₀ (le_trans (le_max_left _ _) hT₀) hRH hHG⟩
  · intro m M T₀ hM1 hT₀ hRH hHG hM_le
    exact hcomb m M T₀ hM1 (le_trans (le_max_right _ _) hT₀) hRH hHG hM_le
  · intro m M T₀ hM1 hT₀ hRH hHG _
    exact hlit m M T₀ hM1 (lt_of_lt_of_le hT_har_gt hT₀) hRH hHG

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `hardgap_harper_comb_bundle` instantiates cleanly at `δ_gap = 1 / 2`,
`β = 1 / 50`. -/
example :
    ∃ K_Har C_Lit T_har : ℝ,
      0 < K_Har ∧ 1 ≤ C_Lit ∧ Real.exp (Real.exp 1) < T_har ∧
      (∀ k c : ℝ, 0 < k → 0 < c →
        ∃ C_k : ℝ, 0 < C_k ∧
          ∀ T₀ α : ℝ, T_har ≤ T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
            c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
            I_neg k α T₀ ≤ C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) ∧
      (∀ k : ℝ, 0 < k →
        ∃ C_k : ℝ, 0 < C_k ∧
          ∀ T₀ : ℝ, T_har ≤ T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
            J_neg k T₀ ≤ C_k * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2)) ∧
      (∀ (m : UncorrelatedBlockPhaseModel) (M T₀ : ℝ),
        1 ≤ M → T_har ≤ T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
        M ≤ T₀ ^ (3 / 20 : ℝ) →
        E_cut m (1 / 2) (1 / 50) M T₀ ≤
          K_Har * (m.v1 / ((1 / 50) * Real.log (Real.log T₀))) * (1 + Real.log T₀ / M)) ∧
      (∀ (m : UncorrelatedBlockPhaseModel) (M T₀ : ℝ),
        1 ≤ M → T_har ≤ T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
        T₀ ^ (3 / 20 : ℝ) < M →
        E_cut m (1 / 2) (1 / 50) M T₀ ≤
          C_Lit * (Real.log T₀ / M) *
            Real.exp (2 * C_Lit * Real.log T₀ / Real.log (Real.log T₀))) :=
  hardgap_harper_comb_bundle (by norm_num) le_rfl (by norm_num)

end HardGapBarrier1.HarperComb
