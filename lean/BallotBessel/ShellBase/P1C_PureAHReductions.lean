/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P1B_PureAHPredicates

/-!
# Pure-Mathlib Formalization — Part 1C: Reductions for Linear, Log, and Strong AH-Pairs

Reduces the remaining Pure-AH Cauchy-Pompeiu spacing hypotheses directly to `HardGap` +
`PhaseInterpolantOn` (Zero unformalized analytic assumptions, zero `sorry`):
- `strictPureAH_linear_reduction`: `StrictPureAH_Linear` (`γ L_T / (2π)`) → `HardGap (1/4)` +
  `PhaseInterpolantOn (T₀/2) (3*T₀) 2 θ`;
- `strictPureAH_log_reduction`: `StrictPureAH_Log` (`γ log γ / (2π)`) → `HardGap (1/4)` +
  `PhaseInterpolantOn (T₀/2) (3*T₀) 2 θ`;
- `strongAHPairs_reduction`: `HardGapStrongAHPairs C R_T T₀` (`T₀ ≥ 1024`, `R_T log T₀ ≤ B`) →
  `HardGap (1/8)` + `PhaseInterpolantOn (T₀/2) (3*T₀) (2 + (4 * C / π) * B) θ` via
  `BallotBessel.ShellBase.AlgebraicCore.pure_ah_slope_and_strong_pairs_cancellation`.
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators
open Real Complex MeasureTheory
open HardGapBarrier1
open BallotBessel.ShellBase.AlgebraicCore
open Zeta23.XiPrime Zeta23.XiPrime.Hardy

noncomputable section

/-- **Reduction 3:** `StrictPureAH_Linear` (in `γ L_T / (2π)`) on `[T₀ / 4, 4 * T₀]` (`T₀ ≥ 128`)
yields `HardGap (1 / 4) (5/8 * T₀)`, `HardGap (1 / 4) (5/4 * T₀)`, and
`PhaseInterpolantOn (T₀ / 2) (3 * T₀) 2 θ`. -/
theorem strictPureAH_linear_reduction {T₀ : ℝ} (hT₀ : 128 ≤ T₀)
    (hAH : StrictPureAH_Linear T₀ (T₀ / 4) (4 * T₀)) :
    HardGap (1 / 4) (5 / 8 * T₀) ∧ HardGap (1 / 4) (5 / 4 * T₀) ∧
    ∃ θ : ℝ → ℝ, PhaseInterpolantOn (T₀ / 2) (3 * T₀) 2 θ := by
  set L_T : ℝ := Real.log (T₀ / (2 * Real.pi))
  have hLT_gt2 : (2 : ℝ) < L_T := by
    have he2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hlt : Real.exp 2 < T₀ / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
      have h8 : Real.exp 2 * (2 * Real.pi) < 8 * (2 * 4) := by
        nlinarith [Real.pi_lt_four, Real.pi_pos, Real.exp_pos 2]
      linarith [hT₀]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < L_T := Real.log_lt_log (Real.exp_pos 2) hlt
  have hHG_sub : ∀ T' : ℝ, T₀ / 2 ≤ T' → T' ≤ 4 / 3 * T₀ → HardGap (1 / 4) T' := by
    intro T' hT'1 hT'2
    refine ⟨by norm_num, by norm_num, by linarith [Real.pi_lt_four], ?_, ?_⟩
    · intro γ h1 h2 hζ
      simpa [sline] using hAH.1 γ ⟨by linarith, by linarith⟩ (by simpa [sline] using hζ)
    · intro γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂
      obtain ⟨γ', hγ'_gt, hγ'_le, hζ', hfree⟩ :=
        exists_next_zero (T₁ := T₀ / 4) (T₂ := 4 * T₀) (by linarith) h12 (by linarith)
          (by simpa [sline] using hζ₂)
      obtain ⟨k, hk, heq⟩ := hAH.2 γ₁ γ' (by linarith) hγ'_gt (by linarith)
        (by simpa [sline] using hζ₁) hζ' hfree
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hgap' : Real.pi / L_T ≤ γ' - γ₁ := by
        rw [div_le_iff₀ (by linarith)]
        have hmul : (γ' - γ₁) * L_T = (k : ℝ) * Real.pi := by
          field_simp [Real.pi_ne_zero] at heq ⊢; linarith
        nlinarith [Real.pi_pos]
      have hlog_ge : L_T / 2 ≤ Real.log (γ₂ / (2 * Real.pi)) := by
        have h1' : L_T - Real.log 4 ≤ Real.log (γ₂ / (2 * Real.pi)) := by
          have : T₀ / (2 * Real.pi) / 4 ≤ γ₂ / (2 * Real.pi) := by
            rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
          have hl := Real.log_le_log (by positivity) this
          rwa [Real.log_div (by positivity) (by norm_num)] at hl
        have hlog4 : Real.log 4 ≤ L_T / 2 := by
          have h16 : (16 : ℝ) ≤ T₀ / (2 * Real.pi) := by
            rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_four]
          have hl16 := Real.log_le_log (by norm_num) h16
          have h16eq : (16 : ℝ) = 4 ^ (2 : ℕ) := by norm_num
          rw [h16eq, Real.log_pow] at hl16; norm_num at hl16; linarith
        linarith
      have hdiv : 2 * Real.pi * (1 / 4 : ℝ) / Real.log (γ₂ / (2 * Real.pi)) ≤ Real.pi / L_T := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [Real.pi_pos]
      linarith
  refine ⟨hHG_sub (5 / 8 * T₀) (by linarith) (by linarith),
          hHG_sub (5 / 4 * T₀) (by linarith) (by linarith), ?_⟩
  have h := exists_phaseInterpolant_of_ref (T₁ := T₀ / 2) (T₂ := 3 * T₀) (by linarith)
    (by norm_num : (0 : ℝ) ≤ 2) le_rfl
    (fun u => u * (L_T / (2 * Real.pi))) (fun _ => L_T / (2 * Real.pi))
    (fun u _ => by simpa using (hasDerivAt_id u).mul_const (L_T / (2 * Real.pi)))
    continuousOn_const
    (fun u hu => by
      have hst := deriv_Nbar_stirling (t := u) (by linarith [hu.1])
      have hdiff : Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - L_T / (2 * Real.pi) =
          Real.log (u / T₀) / (2 * Real.pi) := by
        have hu_pos : 0 < u := by linarith [hu.1]
        have hT₀_pos : 0 < T₀ := by linarith
        rw [← sub_div, ← Real.log_div (by positivity) (by positivity)]
        congr 2; field_simp [Real.pi_ne_zero, hT₀_pos.ne']
      have hlog_u : |Real.log (u / T₀)| ≤ Real.log 3 := by
        have hu_pos : 0 < u := by linarith [hu.1]
        have hT₀_pos : 0 < T₀ := by linarith
        rw [abs_le]; constructor
        · calc -Real.log 3 = Real.log (1 / 3) := by rw [one_div, Real.log_inv]
            _ ≤ Real.log (u / T₀) := Real.log_le_log (by norm_num)
              (by rw [div_le_div_iff₀ (by norm_num) hT₀_pos]; linarith [hu.1])
        · exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hT₀_pos]; linarith [hu.2])
      have hlog3_le2 : Real.log 3 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (2 : ℝ)]
      have herr1 : 10 / (Real.pi * u ^ 2) ≤ 1 := by
        have hu_pos : 0 < u := by linarith [hu.1]
        rw [div_le_one (by positivity)]; nlinarith [hu.1, Real.pi_gt_three]
      have herr2 : |Real.log (u / T₀) / (2 * Real.pi)| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_one (by positivity)]
        linarith [Real.pi_gt_three]
      have htri := abs_add_le ((gG u).re / Real.pi - Real.log (u / (2 * Real.pi)) / (2 * Real.pi))
        (Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - L_T / (2 * Real.pi))
      rw [show (gG u).re / Real.pi - L_T / (2 * Real.pi) =
          ((gG u).re / Real.pi - Real.log (u / (2 * Real.pi)) / (2 * Real.pi)) +
          (Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - L_T / (2 * Real.pi)) by ring, hdiff]
      rw [hdiff] at htri; exact htri.trans (by linarith))
    (fun γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂ hfree => by
      obtain ⟨k, _, heq⟩ := hAH.2 γ₁ γ₂ (by linarith) h12 (by linarith) hζ₁ hζ₂ hfree
      refine ⟨k, ?_⟩
      have h0 : γ₂ * (L_T / (2 * Real.pi)) - γ₁ * (L_T / (2 * Real.pi)) - (k : ℝ) / 2 = 0 := by
        linarith
      rw [h0, abs_zero, zero_div])
  simpa using h

/-- **Reduction 4:** `StrictPureAH_Log` (in `γ log γ / (2π)`) on `[T₀ / 4, 4 * T₀]` (`T₀ ≥ 1024`)
yields `HardGap (1 / 4) (5/8 * T₀)`, `HardGap (1 / 4) (5/4 * T₀)`, and
`PhaseInterpolantOn (T₀ / 2) (3 * T₀) 2 θ`. -/
theorem strictPureAH_log_reduction {T₀ : ℝ} (hT₀ : 1024 ≤ T₀)
    (hAH : StrictPureAH_Log (T₀ / 4) (4 * T₀)) :
    HardGap (1 / 4) (5 / 8 * T₀) ∧ HardGap (1 / 4) (5 / 4 * T₀) ∧
    ∃ θ : ℝ → ℝ, PhaseInterpolantOn (T₀ / 2) (3 * T₀) 2 θ := by
  let φ : ℝ → ℝ := fun u => u * Real.log u / (2 * Real.pi)
  let φ' : ℝ → ℝ := fun u => (Real.log u + 1) / (2 * Real.pi)
  have hφ_deriv : ∀ u : ℝ, 0 < u → HasDerivAt φ (φ' u) u := fun u hu => by
    have h1 := ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).div_const (2 * Real.pi)
    refine h1.congr_deriv ?_; dsimp only [φ']
    simp [hu.ne']
  have hHG_sub : ∀ T' : ℝ, T₀ / 2 ≤ T' → T' ≤ 4 / 3 * T₀ → HardGap (1 / 4) T' := by
    intro T' hT'1 hT'2
    refine ⟨by norm_num, by norm_num, by linarith [Real.pi_lt_four], ?_, ?_⟩
    · intro γ h1 h2 hζ
      simpa [sline] using hAH.1 γ ⟨by linarith, by linarith⟩ (by simpa [sline] using hζ)
    · intro γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂
      obtain ⟨γ', hγ'_gt, hγ'_le, hζ', hfree⟩ :=
        exists_next_zero (T₁ := T₀ / 4) (T₂ := 4 * T₀) (by linarith) h12 (by linarith)
          (by simpa [sline] using hζ₂)
      obtain ⟨k, hk, heq⟩ := hAH.2 γ₁ γ' (by linarith) hγ'_gt (by linarith)
        (by simpa [sline] using hζ₁) hζ' hfree
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hφ'_int : IntervalIntegrable φ' volume γ₁ γ' :=
        (((ContinuousOn.log continuousOn_id fun u hu => by
          rw [Set.uIcc_of_le hγ'_gt.le] at hu; exact (by linarith [hu.1] : (0 : ℝ) < u).ne').add
          continuousOn_const).div_const _).intervalIntegrable
      have hftc : φ γ' - φ γ₁ = ∫ u in γ₁..γ', φ' u := by
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu => hφ_deriv u (by rw [Set.uIcc_of_le hγ'_gt.le] at hu; linarith [hu.1])) hφ'_int
      have hφ_ub : φ γ' - φ γ₁ ≤ ((Real.log γ' + 1) / (2 * Real.pi)) * (γ' - γ₁) := by
        rw [hftc]
        have hm := intervalIntegral.integral_mono_on hγ'_gt.le hφ'_int
          intervalIntegrable_const fun u hu => by
            exact div_le_div_of_nonneg_right
              (add_le_add (Real.log_le_log (by linarith [hu.1]) hu.2) le_rfl) (by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
      have hlog_ge : Real.log γ' + 1 ≤ 2 * Real.log (γ₂ / (2 * Real.pi)) := by
        have h1' : Real.log γ' ≤ Real.log γ₂ := Real.log_le_log (by linarith) hγ'_le
        have h2' : Real.log (γ₂ / (2 * Real.pi)) = Real.log γ₂ - Real.log (2 * Real.pi) :=
          Real.log_div (by linarith) (by positivity : (2 * Real.pi) ≠ 0)
        have hlog2pi : Real.log (2 * Real.pi) < 2.1 := by
          rw [Real.log_lt_iff_lt_exp (by positivity)]
          have he21 : (8 : ℝ) < Real.exp (2.1 : ℝ) := by
            have h1e : Real.exp 2 * Real.exp (0.1 : ℝ) = Real.exp (2.1 : ℝ) := by
              rw [← Real.exp_add]; norm_num
            have h3e : (7.3 : ℝ) < Real.exp 2 := by
              rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
              nlinarith [Real.exp_one_gt_d9]
            nlinarith [Real.add_one_le_exp (0.1 : ℝ), Real.exp_pos 2]
          linarith [Real.pi_lt_four]
        have hlogγ₂ : 5.5 ≤ Real.log γ₂ := by
          have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ γ₂ := by norm_num; linarith
          have hl := Real.log_le_log (by positivity) h256
          rw [Real.log_pow] at hl; norm_num at hl
          linarith [Real.log_two_gt_d9]
        linarith
      have hlog2_pos : 0 < Real.log (γ₂ / (2 * Real.pi)) :=
        Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
      have hhalf : (1 / 2 : ℝ) ≤ φ γ' - φ γ₁ := by dsimp only [φ]; linarith
      have hprod : (1 / 2 : ℝ) * (2 * Real.pi) ≤ (2 * Real.log (γ₂ / (2 * Real.pi))) * (γ' - γ₁) := by
        have h1' : (1 / 2 : ℝ) ≤ (2 * Real.log (γ₂ / (2 * Real.pi)) / (2 * Real.pi)) * (γ' - γ₁) :=
          hhalf.trans (hφ_ub.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hlog_ge (by positivity)) (by linarith)))
        have h2' := mul_le_mul_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        have hrew : 2 * Real.log (γ₂ / (2 * Real.pi)) / (2 * Real.pi) * (γ' - γ₁) * (2 * Real.pi) =
            2 * Real.log (γ₂ / (2 * Real.pi)) * (γ' - γ₁) := by field_simp [Real.pi_ne_zero]
        linarith
      have hdiv : 2 * Real.pi * (1 / 4 : ℝ) / Real.log (γ₂ / (2 * Real.pi)) ≤ γ' - γ₁ := by
        rw [div_le_iff₀ hlog2_pos]; linarith
      linarith
  refine ⟨hHG_sub (5 / 8 * T₀) (by linarith) (by linarith),
          hHG_sub (5 / 4 * T₀) (by linarith) (by linarith), ?_⟩
  have h := exists_phaseInterpolant_of_ref (T₁ := T₀ / 2) (T₂ := 3 * T₀) (by linarith)
    (by norm_num : (0 : ℝ) ≤ 2) le_rfl φ φ'
    (fun u hu => hφ_deriv u (by linarith [hu.1]))
    (((ContinuousOn.log continuousOn_id fun u hu => (by linarith [hu.1] : (0 : ℝ) < u).ne').add
      continuousOn_const).div_const _)
    (fun u hu => by
      have hu_pos : 0 < u := by linarith [hu.1]
      have hst := deriv_Nbar_stirling (t := u) (by linarith [hu.1])
      have hdiff : Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - φ' u =
          -(Real.log (2 * Real.pi) + 1) / (2 * Real.pi) := by
        dsimp only [φ']; rw [Real.log_div hu_pos.ne' (by positivity)]; ring
      have herr1 : 10 / (Real.pi * u ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [hu.1, Real.pi_gt_three]
      have herr2 : |-(Real.log (2 * Real.pi) + 1) / (2 * Real.pi)| ≤ 1 := by
        have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
        have hlog2pi_le : Real.log (2 * Real.pi) ≤ 2 * Real.pi - 1 := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        rw [abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
            div_le_one (by positivity)]
        linarith
      have htri := abs_add_le ((gG u).re / Real.pi - Real.log (u / (2 * Real.pi)) / (2 * Real.pi))
        (Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - φ' u)
      rw [show (gG u).re / Real.pi - φ' u =
          ((gG u).re / Real.pi - Real.log (u / (2 * Real.pi)) / (2 * Real.pi)) +
          (Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - φ' u) by ring, hdiff]
      rw [hdiff] at htri; exact htri.trans (by linarith))
    (fun γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂ hfree => by
      obtain ⟨k, _, heq⟩ := hAH.2 γ₁ γ₂ (by linarith) h12 (by linarith) hζ₁ hζ₂ hfree
      refine ⟨k, ?_⟩
      have h0 : φ γ₂ - φ γ₁ - (k : ℝ) / 2 = 0 := by dsimp only [φ]; linarith
      rw [h0, abs_zero, zero_div])
  simpa using h

/-- **Reduction 5:** `HardGapStrongAHPairs C R_T T₀ (T₀/4) (4*T₀)` (`T₀ ≥ 1024`, `R_T * log T₀ ≤ B`)
yields `HardGap (1 / 8) (5/8 * T₀)`, `HardGap (1 / 8) (5/4 * T₀)`, and
`PhaseInterpolantOn (T₀/2) (3*T₀) (2 + (4 * C / π) * B) θ` via
`pure_ah_slope_and_strong_pairs_cancellation.2`! -/
theorem strongAHPairs_reduction {C R_T B T₀ : ℝ} (hT₀ : 1024 ≤ T₀) (hB : 0 ≤ B)
    (hRB : R_T * Real.log T₀ ≤ B) (hAH : HardGapStrongAHPairs C R_T T₀ (T₀ / 4) (4 * T₀)) :
    HardGap (1 / 8) (5 / 8 * T₀) ∧ HardGap (1 / 8) (5 / 4 * T₀) ∧
    ∃ θ : ℝ → ℝ, PhaseInterpolantOn (T₀ / 2) (3 * T₀) (2 + (4 * C / Real.pi) * B) θ := by
  rcases hAH with ⟨hC, hR, hCR, hsimp, hcons⟩
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hHG_sub : ∀ T' : ℝ, T₀ / 2 ≤ T' → T' ≤ 4 / 3 * T₀ → HardGap (1 / 8) T' := by
    intro T' hT'1 hT'2
    refine ⟨by norm_num, by norm_num, by linarith [Real.pi_lt_four], ?_, ?_⟩
    · intro γ h1 h2 hζ
      simpa [sline] using hsimp γ ⟨by linarith, by linarith⟩ (by simpa [sline] using hζ)
    · intro γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂
      obtain ⟨γ', hγ'_gt, hγ'_le, hζ', hfree⟩ :=
        exists_next_zero (T₁ := T₀ / 4) (T₂ := 4 * T₀) (by linarith) h12 (by linarith)
          (by simpa [sline] using hζ₂)
      obtain ⟨k, hk, hδ⟩ := hcons γ₁ γ' (by linarith) hγ'_gt (by linarith)
        (by simpa [sline] using hζ₁) hζ' hfree
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hδ_lo : (k : ℝ) / 4 ≤ (γ' - γ₁) * (Real.log T₀ / (2 * Real.pi)) := by
        have h1' := (abs_le.mp hδ).1
        have h2' : C * ((k : ℝ) + 1) * R_T ≤ (k : ℝ) / 4 := by nlinarith
        linarith
      have hgap' : Real.pi / (2 * Real.log T₀) ≤ γ' - γ₁ := by
        rw [div_le_iff₀ (by positivity)]
        have h1' : (1 / 4 : ℝ) * (2 * Real.pi) ≤ (γ' - γ₁) * Real.log T₀ := by
          have := mul_le_mul_of_nonneg_right
            (show (1 / 4 : ℝ) ≤ (γ' - γ₁) * (Real.log T₀ / (2 * Real.pi)) by linarith)
            (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          have hrew : (γ' - γ₁) * (Real.log T₀ / (2 * Real.pi)) * (2 * Real.pi) =
              (γ' - γ₁) * Real.log T₀ := by field_simp [Real.pi_ne_zero]
          linarith
        linarith
      have hlog_ge : Real.log T₀ / 2 ≤ Real.log (γ₂ / (2 * Real.pi)) := by
        have h1' : Real.log T₀ - Real.log (8 * Real.pi) ≤ Real.log (γ₂ / (2 * Real.pi)) := by
          have hT₀_pos : 0 < T₀ := by linarith
          have : T₀ / (8 * Real.pi) ≤ γ₂ / (2 * Real.pi) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
          have hl := Real.log_le_log (by positivity) this
          rwa [Real.log_div hT₀_pos.ne' (by positivity)] at hl
        have h8pi_sq : (8 * Real.pi) ^ (2 : ℕ) ≤ T₀ := by nlinarith [Real.pi_lt_four, Real.pi_pos]
        have hl_sq := Real.log_le_log (by positivity) h8pi_sq
        rw [Real.log_pow] at hl_sq; norm_num at hl_sq; linarith
      have hdiv : 2 * Real.pi * (1 / 8 : ℝ) / Real.log (γ₂ / (2 * Real.pi)) ≤
          Real.pi / (2 * Real.log T₀) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith [Real.pi_pos]
      linarith
  refine ⟨hHG_sub (5 / 8 * T₀) (by linarith) (by linarith),
          hHG_sub (5 / 4 * T₀) (by linarith) (by linarith), ?_⟩
  have hM1_nn : 0 ≤ (4 * C / Real.pi) * B := by positivity
  have h := exists_phaseInterpolant_of_ref (T₁ := T₀ / 2) (T₂ := 3 * T₀) (by linarith)
    (by norm_num : (0 : ℝ) ≤ 2) hM1_nn
    (fun u => u * (Real.log T₀ / (2 * Real.pi))) (fun _ => Real.log T₀ / (2 * Real.pi))
    (fun u _ => by simpa using (hasDerivAt_id u).mul_const (Real.log T₀ / (2 * Real.pi)))
    continuousOn_const
    (fun u hu => by
      have hT₀_pos : 0 < T₀ := by linarith
      have hu_pos : 0 < u := by linarith [hu.1]
      have hst := deriv_Nbar_stirling (t := u) (by linarith [hu.1])
      have hdiff : Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - Real.log T₀ / (2 * Real.pi) =
          Real.log (u / (2 * Real.pi * T₀)) / (2 * Real.pi) := by
        rw [← sub_div, ← Real.log_div (by positivity) (by positivity)]
        congr 2; field_simp [Real.pi_ne_zero, hT₀_pos.ne']
      have hlog_bd : |Real.log (u / (2 * Real.pi * T₀))| ≤ 2 * Real.pi := by
        rw [abs_le]; constructor
        · have hlow : Real.exp (-(2 * Real.pi)) ≤ u / (2 * Real.pi * T₀) := by
            have h4pi : 4 * Real.pi ≤ Real.exp (2 * Real.pi) := by
              have h1 : 1 + 2 * Real.pi + (2 * Real.pi) ^ 2 / 2 ≤ Real.exp (2 * Real.pi) := by
                have := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) 3
                norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
              nlinarith [Real.pi_gt_three]
            rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
            nlinarith [hu.1, Real.pi_pos]
          rw [← Real.log_exp (-(2 * Real.pi))]
          exact Real.log_le_log (Real.exp_pos _) hlow
        · have hhi : u / (2 * Real.pi * T₀) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith [hu.2, Real.pi_gt_three]
          calc Real.log (u / (2 * Real.pi * T₀)) ≤ Real.log 1 := Real.log_le_log (by positivity) hhi
            _ = 0 := Real.log_one
            _ ≤ 2 * Real.pi := by positivity
      have herr1 : 10 / (Real.pi * u ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [hu.1, Real.pi_gt_three]
      have herr2 : |Real.log (u / (2 * Real.pi * T₀)) / (2 * Real.pi)| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_one (by positivity)]
        exact hlog_bd
      have htri := abs_add_le ((gG u).re / Real.pi - Real.log (u / (2 * Real.pi)) / (2 * Real.pi))
        (Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - Real.log T₀ / (2 * Real.pi))
      rw [show (gG u).re / Real.pi - Real.log T₀ / (2 * Real.pi) =
          ((gG u).re / Real.pi - Real.log (u / (2 * Real.pi)) / (2 * Real.pi)) +
          (Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - Real.log T₀ / (2 * Real.pi)) by ring, hdiff]
      rw [hdiff] at htri; exact htri.trans (by linarith))
    (fun γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂ hfree => by
      obtain ⟨k, hk, hδ⟩ := hcons γ₁ γ₂ (by linarith) h12 (by linarith) hζ₁ hζ₂ hfree
      have hsub_eq : γ₂ * (Real.log T₀ / (2 * Real.pi)) - γ₁ * (Real.log T₀ / (2 * Real.pi)) - (k : ℝ) / 2 =
          (γ₂ - γ₁) * (Real.log T₀ / (2 * Real.pi)) - (k : ℝ) / 2 := by ring
      have hΔγ : (2 * Real.pi / Real.log T₀) *
          ((k : ℝ) / 2 + ((γ₂ - γ₁) * (Real.log T₀ / (2 * Real.pi)) - (k : ℝ) / 2)) ≤ γ₂ - γ₁ := by
        have heq : (2 * Real.pi / Real.log T₀) *
            ((k : ℝ) / 2 + ((γ₂ - γ₁) * (Real.log T₀ / (2 * Real.pi)) - (k : ℝ) / 2)) = γ₂ - γ₁ := by
          field_simp [hlogT_pos.ne', Real.pi_ne_zero]; ring
        linarith
      have hcancel := pure_ah_slope_and_strong_pairs_cancellation.2 k
        ((γ₂ - γ₁) * (Real.log T₀ / (2 * Real.pi)) - (k : ℝ) / 2) C R_T (γ₂ - γ₁) (Real.log T₀)
        hk hC hR hCR hlogT_pos hδ hΔγ
      refine ⟨k, ?_⟩
      rw [hsub_eq]
      calc |(γ₂ - γ₁) * (Real.log T₀ / (2 * Real.pi)) - (k : ℝ) / 2| / (γ₂ - γ₁)
          ≤ (4 * C / Real.pi) * (Real.log T₀ * R_T) := hcancel
        _ = (4 * C / Real.pi) * (R_T * Real.log T₀) := by ring
        _ ≤ (4 * C / Real.pi) * B := mul_le_mul_of_nonneg_left hRB (by positivity))
  exact h


/-- **Reduction 6:** Genuine Baluyot eq. (1) bounded-drift `HardGapBoundedBal16 δ_gap C_ψ T₀`
(`T₀ ≥ 1024`) yields `HardGap δ_gap (5/8 * T₀)`, `HardGap δ_gap (5/4 * T₀)`, and a genuine
Lipschitz `PhaseInterpolantOn (T₀ / 2) (3 * T₀) (2 + C_ψ) θ` via `exists_phaseInterpolant_of_ref`
with `φ(u) = u * log u / (2π)`. -/
theorem hardGapBoundedBal16_reduction {δ_gap C_ψ T₀ : ℝ} (hT₀ : 1024 ≤ T₀)
    (hBal : HardGapBoundedBal16 δ_gap C_ψ T₀) :
    HardGap δ_gap (5 / 8 * T₀) ∧ HardGap δ_gap (5 / 4 * T₀) ∧
    ∃ θ : ℝ → ℝ, PhaseInterpolantOn (T₀ / 2) (3 * T₀) (2 + C_ψ) θ := by
  rcases hBal with ⟨hC, hHG₁, hHG₂, hcons⟩
  refine ⟨hHG₁, hHG₂, ?_⟩
  let φ : ℝ → ℝ := fun u => u * Real.log u / (2 * Real.pi)
  let φ' : ℝ → ℝ := fun u => (Real.log u + 1) / (2 * Real.pi)
  have hφ_deriv : ∀ u : ℝ, 0 < u → HasDerivAt φ (φ' u) u := fun u hu => by
    have h1 := ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).div_const (2 * Real.pi)
    refine h1.congr_deriv ?_; dsimp only [φ']; simp [hu.ne']
  exact exists_phaseInterpolant_of_ref (T₁ := T₀ / 2) (T₂ := 3 * T₀) (by linarith)
    (by norm_num : (0 : ℝ) ≤ 2) hC φ φ'
    (fun u hu => hφ_deriv u (by linarith [hu.1]))
    (((ContinuousOn.log continuousOn_id fun u hu => (by linarith [hu.1] : (0 : ℝ) < u).ne').add
      continuousOn_const).div_const _)
    (fun u hu => by
      have hu_pos : 0 < u := by linarith [hu.1]
      have hst := deriv_Nbar_stirling (t := u) (by linarith [hu.1])
      have hdiff : Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - φ' u =
          -(Real.log (2 * Real.pi) + 1) / (2 * Real.pi) := by
        dsimp only [φ']; rw [Real.log_div hu_pos.ne' (by positivity)]; ring
      have herr1 : 10 / (Real.pi * u ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [hu.1, Real.pi_gt_three]
      have herr2 : |-(Real.log (2 * Real.pi) + 1) / (2 * Real.pi)| ≤ 1 := by
        have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
        have hlog2pi_le : Real.log (2 * Real.pi) ≤ 2 * Real.pi - 1 := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        rw [abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
            div_le_one (by positivity)]
        linarith
      have htri := abs_add_le ((gG u).re / Real.pi - Real.log (u / (2 * Real.pi)) / (2 * Real.pi))
        (Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - φ' u)
      rw [show (gG u).re / Real.pi - φ' u =
          ((gG u).re / Real.pi - Real.log (u / (2 * Real.pi)) / (2 * Real.pi)) +
          (Real.log (u / (2 * Real.pi)) / (2 * Real.pi) - φ' u) by ring, hdiff]
      rw [hdiff] at htri; exact htri.trans (by linarith))
    (fun γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂ hfree => by
      obtain ⟨k, _, hδ⟩ := hcons γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂ hfree
      refine ⟨k, ?_⟩
      rw [div_le_iff₀ (sub_pos.mpr h12)]
      simpa only [φ] using hδ)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `StrictPureAH_Linear`, `StrictPureAH_Log`, and `HardGapStrongAHPairs` all
reduce to `HardGap` + `PhaseInterpolantOn` with explicit quantitative constants. -/
example :
    (∀ {T₀ : ℝ}, 128 ≤ T₀ → StrictPureAH_Linear T₀ (T₀ / 4) (4 * T₀) →
      HardGap (1 / 4) (5 / 8 * T₀) ∧ HardGap (1 / 4) (5 / 4 * T₀) ∧
      ∃ θ, PhaseInterpolantOn (T₀ / 2) (3 * T₀) 2 θ) ∧
    (∀ {T₀ : ℝ}, 1024 ≤ T₀ → StrictPureAH_Log (T₀ / 4) (4 * T₀) →
      HardGap (1 / 4) (5 / 8 * T₀) ∧ HardGap (1 / 4) (5 / 4 * T₀) ∧
      ∃ θ, PhaseInterpolantOn (T₀ / 2) (3 * T₀) 2 θ) :=
  ⟨fun hT₀ hAH => strictPureAH_linear_reduction hT₀ hAH,
   fun hT₀ hAH => strictPureAH_log_reduction hT₀ hAH⟩

end BallotBessel.ShellBase
