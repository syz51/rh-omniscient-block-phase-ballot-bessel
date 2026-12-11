/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P1C_PureAHReductions
import BallotBessel.ShellBase.P5A_ShellCollapse
import HardGapBarrier1.ShellLowerBound.T3D_ShellDischarge

/-!
# Pure-Mathlib Formalization — Part 5B: Unconditional RH-Only Refutations (Pure-Mathlib!)

Composes Theorem 2(1) (`cauchy_pompeiu_shell_upper_bound`) with the zero-exceptional-set
RH-only dyadic Möbius shell lower bound (`HardGapBarrier1.ShellLowerBound.exists_shell_energy_ge_of_rh`,
`1 / 20 ≤ shellEnergyUnweighted c₀ T₀`) to prove ALL Theorem 2(a)–(c) refutations unconditionally
under `RiemannHypothesis` alone (zero `sorry`, zero custom axioms, zero unformalized analytic assumptions):

1. `rh_refutes_phase_interpolant_global`: master refutation for any `δ_gap ∈ (0, 1/2]` and `M_sl ≥ 0`.
2. `rh_refutes_strict_pure_ah_Nbar`: Theorem 2(a-i) — strict Pure `AH` (`ε_T = 0`) in `N̄(t)`.
3. `rh_refutes_strict_pure_ah_linear`: Theorem 2(a-ii) — strict Pure `AH` in `γ L_T / (2π)`.
4. `rh_refutes_strict_pure_ah_log`: Theorem 2(a-iii) — strict Pure `AH` in `γ log γ / (2π)`.
5. `rh_refutes_hardgap_strong_ah_pairs`: Theorem 2(b) — Hard-Gap `Strong AH-Pairs` (`BGSTB25` + `k_n ≥ 1`)
   at all subcritical error rates `R_T * log T₀ ≤ B`.
6. `rh_refutes_hardgap_bounded_bal16`: Theorem 2(c) — Hard-Gap Bounded `Bal16` (`ψ = O(1)`).
7. `rh_refutes_eps_pure_ah_subcritical`: quantitative `ε_T`-Pure `AH` at all `ε_T * log T₀ ≤ B`.
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open Real Complex MeasureTheory Set
open HardGapBarrier1
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-- **Master Unconditional RH-Only Phase-Interpolant Refutation (Zero Exceptional Set, Zero unformalized analytic assumptions):**
Under `RiemannHypothesis`, for ANY `δ_gap ∈ (0, 1/2]` and ANY `M_sl ≥ 0`, there exist arbitrarily
large dyadic scales `T₀ ≥ T_start` at which `HardGap δ_gap (5/8 * T₀)`, `HardGap δ_gap (5/4 * T₀)`,
and `∃ θ, PhaseInterpolantOn (5/8 * T₀) (5/2 * T₀) M_sl θ` CANNOT simultaneously hold. -/
theorem rh_refutes_phase_interpolant_global {δ_gap M_sl : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (_hM : 0 ≤ M_sl) (hRH : RiemannHypothesis) :
    ∀ T_start : ℝ, ∃ T₀ : ℝ, T_start ≤ T₀ ∧
      ¬ (HardGap δ_gap (5 / 8 * T₀) ∧ HardGap δ_gap (5 / 4 * T₀) ∧
          ∃ θ : ℝ → ℝ, PhaseInterpolantOn (5 / 8 * T₀) (5 / 2 * T₀) M_sl θ) := by
  intro T_start
  obtain ⟨C_cp, T_cp, hC_cp, hT_cp48, hCP⟩ := cauchy_pompeiu_shell_upper_bound hδ0 hδ_half
  -- Choose `c₀ ≥ 2` so that `C_cp * c₀^{-1/2} ≤ 1/80` and `C_cp * M_sl² / log c₀ ≤ 1/80`
  set c₀ : ℝ := max 2 (max ((80 * C_cp) ^ 2) (Real.exp (80 * C_cp * M_sl ^ 2 + 1)))
  have hc₀_ge2 : 2 ≤ c₀ := le_max_left _ _
  have hc₀_pos : 0 < c₀ := by linarith
  have hc₀_ge_sq : (80 * C_cp) ^ 2 ≤ c₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hc₀_ge_exp : Real.exp (80 * C_cp * M_sl ^ 2 + 1) ≤ c₀ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hterm_c1 : C_cp * c₀ ^ (-(1 / 2 : ℝ)) ≤ 1 / 80 := by
    have hsq : 80 * C_cp ≤ Real.sqrt c₀ := by
      have h := Real.sqrt_le_sqrt hc₀_ge_sq
      rwa [Real.sqrt_sq (by positivity)] at h
    rw [Real.rpow_neg hc₀_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.sqrt_pos.mpr hc₀_pos) (by norm_num)]
    linarith
  have hlogc_ge : 80 * C_cp * M_sl ^ 2 + 1 ≤ Real.log c₀ := by
    rw [← Real.log_exp (80 * C_cp * M_sl ^ 2 + 1)]
    exact Real.log_le_log (Real.exp_pos _) hc₀_ge_exp
  have hlogc_pos : 0 < Real.log c₀ := Real.log_pos (by linarith)
  have hterm_c2 : C_cp * (M_sl ^ 2 / Real.log c₀) ≤ 1 / 80 := by
    rw [mul_div_assoc', div_le_div_iff₀ hlogc_pos (by norm_num)]
    nlinarith
  -- Apply the unconditional zero-exceptional-set dyadic Möbius shell lower bound `exists_shell_energy_ge_of_rh`!
  obtain ⟨ω₀, hω₀, hshell⟩ := exists_shell_energy_ge_of_rh hRH (by linarith : 1 ≤ c₀)
  obtain ⟨X₀, _, hX⟩ := hshell ω₀ le_rfl
  set T_min : ℝ := max (max T_start 1024)
    (max T_cp (max ((2 * Real.pi * c₀) ^ 2) (Real.exp (80 * C_cp * (c₀ ^ 2 + M_sl ^ 2 + 1) + 1))))
  set X : ℝ := max X₀ (ω₀ * T_min)
  obtain ⟨T₀, hT₀_mem, _, hE_ge⟩ := hX X (le_max_left _ _)
  have hT_min_le : T_min ≤ T₀ := by
    have hω_pos : 0 < ω₀ := by linarith
    have h1 : T_min ≤ X / ω₀ := by
      rw [le_div_iff₀ hω_pos, mul_comm]; exact le_max_right _ _
    exact h1.trans hT₀_mem.1
  have hT_start : T_start ≤ T₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hT_min_le
  have hT_cp_le : T_cp ≤ T₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_min_le
  have hT_c₀ : (2 * Real.pi * c₀) ^ 2 ≤ T₀ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_min_le
  have hT_exp : Real.exp (80 * C_cp * (c₀ ^ 2 + M_sl ^ 2 + 1) + 1) ≤ T₀ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_min_le
  have hlogT_ge : 80 * C_cp * (c₀ ^ 2 + M_sl ^ 2 + 1) + 1 ≤ Real.log T₀ := by
    rw [← Real.log_exp (80 * C_cp * (c₀ ^ 2 + M_sl ^ 2 + 1) + 1)]
    exact Real.log_le_log (Real.exp_pos _) hT_exp
  have hlogT_pos : 0 < Real.log T₀ := lt_of_lt_of_le (by positivity) hlogT_ge
  have hterm_T : C_cp * (c₀ ^ 2 + M_sl ^ 2 + 1) / Real.log T₀ ≤ 1 / 80 := by
    rw [div_le_div_iff₀ hlogT_pos (by norm_num)]
    nlinarith
  refine ⟨T₀, hT_start, ?_⟩
  rintro ⟨hHG₁, hHG₂, θ, hP⟩
  have hE_le := hCP hc₀_ge2 hT_cp_le hT_c₀ hRH hHG₁ hHG₂ hP
  have hmain_le : C_cp * (c₀ ^ (-(1 / 2 : ℝ)) + M_sl ^ 2 / Real.log c₀) ≤ 1 / 40 := by
    rw [mul_add]; linarith
  linarith

/-- **Theorem 2(a-i) — Unconditional RH-Only Refutation of Strict Pure `AH` in `N̄(t)`:**
Under `RiemannHypothesis`, there exist arbitrarily large dyadic scales `T₀ ≥ T_start` at which
`StrictPureAH_Nbar (T₀ / 4) (4 * T₀)` FAILS! In particular, strict Pure `AH` in `N̄(t)` CANNOT hold
eventually on `[T_start, ∞)`. -/
theorem rh_refutes_strict_pure_ah_Nbar (hRH : RiemannHypothesis) :
    ∀ T_start : ℝ, ∃ T₀ : ℝ, T_start ≤ T₀ ∧ ¬ StrictPureAH_Nbar (T₀ / 4) (4 * T₀) := by
  intro T_start
  obtain ⟨T₀, hT₀, hnot⟩ := rh_refutes_phase_interpolant_global (δ_gap := 1 / 4) (M_sl := 0)
    (by norm_num) (by norm_num) le_rfl hRH (max T_start 128)
  have hT_ge : 128 ≤ T₀ := (le_max_right _ _).trans hT₀
  refine ⟨T₀, (le_max_left _ _).trans hT₀, fun hAH => hnot ?_⟩
  have hsub : ∀ a b : ℝ, T₀ / 4 ≤ a → b ≤ 4 * T₀ → StrictPureAH_Nbar a b := fun a b ha hb =>
    ⟨hAH.1, hAH.2.1,
     fun γ hγ hζ => hAH.2.2.1 γ ⟨ha.trans hγ.1, hγ.2.trans hb⟩ hζ,
     fun γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂ hfree =>
       hAH.2.2.2 γ₁ γ₂ (ha.trans h1) h12 (h2.trans hb) hζ₁ hζ₂ hfree⟩
  have hHG₁ : HardGap (1 / 4) (5 / 8 * T₀) :=
    epsPureAH_imp_hardGap_quarter (by linarith) (hsub _ _ (by linarith) (by linarith))
  have hHG₂ : HardGap (1 / 4) (5 / 4 * T₀) :=
    epsPureAH_imp_hardGap_quarter (by linarith) (hsub _ _ (by linarith) (by linarith))
  obtain ⟨θ, hθ⟩ := strictPureAH_Nbar_phaseInterpolant (by linarith)
    (hsub (5 / 8 * T₀) (5 / 2 * T₀) (by linarith) (by linarith))
  exact ⟨hHG₁, hHG₂, θ, hθ⟩

/-- **Theorem 2(a-ii) — Unconditional RH-Only Refutation of Strict Pure `AH` in `γ L_T / (2π)`:**
Under `RiemannHypothesis`, there exist arbitrarily large dyadic scales `T₀ ≥ T_start` at which
`StrictPureAH_Linear T₀ (T₀ / 4) (4 * T₀)` FAILS! -/
theorem rh_refutes_strict_pure_ah_linear (hRH : RiemannHypothesis) :
    ∀ T_start : ℝ, ∃ T₀ : ℝ, T_start ≤ T₀ ∧ ¬ StrictPureAH_Linear T₀ (T₀ / 4) (4 * T₀) := by
  intro T_start
  obtain ⟨T₀, hT₀, hnot⟩ := rh_refutes_phase_interpolant_global (δ_gap := 1 / 4) (M_sl := 2)
    (by norm_num) (by norm_num) (by norm_num) hRH (max T_start 128)
  have hT_ge : 128 ≤ T₀ := (le_max_right _ _).trans hT₀
  refine ⟨T₀, (le_max_left _ _).trans hT₀, fun hAH => hnot ?_⟩
  obtain ⟨hHG₁, hHG₂, θ, hθ⟩ := strictPureAH_linear_reduction hT_ge hAH
  exact ⟨hHG₁, hHG₂, θ, phaseInterpolantOn_mono (by linarith) (by linarith) hθ⟩

/-- **Theorem 2(a-iii) — Unconditional RH-Only Refutation of Strict Pure `AH` in `γ log γ / (2π)`:**
Under `RiemannHypothesis`, there exist arbitrarily large dyadic scales `T₀ ≥ T_start` at which
`StrictPureAH_Log (T₀ / 4) (4 * T₀)` FAILS! -/
theorem rh_refutes_strict_pure_ah_log (hRH : RiemannHypothesis) :
    ∀ T_start : ℝ, ∃ T₀ : ℝ, T_start ≤ T₀ ∧ ¬ StrictPureAH_Log (T₀ / 4) (4 * T₀) := by
  intro T_start
  obtain ⟨T₀, hT₀, hnot⟩ := rh_refutes_phase_interpolant_global (δ_gap := 1 / 4) (M_sl := 2)
    (by norm_num) (by norm_num) (by norm_num) hRH (max T_start 1024)
  have hT_ge : 1024 ≤ T₀ := (le_max_right _ _).trans hT₀
  refine ⟨T₀, (le_max_left _ _).trans hT₀, fun hAH => hnot ?_⟩
  obtain ⟨hHG₁, hHG₂, θ, hθ⟩ := strictPureAH_log_reduction hT_ge hAH
  exact ⟨hHG₁, hHG₂, θ, phaseInterpolantOn_mono (by linarith) (by linarith) hθ⟩

/-- **Theorem 2(b) — Unconditional RH-Only Refutation of Hard-Gap `Strong AH-Pairs` (`BGSTB25` + `k_n ≥ 1`):**
Under `RiemannHypothesis`, for ANY `C ≥ 0`, `B ≥ 0`, and ANY error schedule `R_T : ℝ → ℝ` satisfying
`R_T(T₀) * log T₀ ≤ B` for all `T₀ ≥ 1024`, there exist arbitrarily large scales `T₀ ≥ T_start` at
which `HardGapStrongAHPairs C (R_T T₀) T₀ (T₀ / 4) (4 * T₀)` FAILS! -/
theorem rh_refutes_hardgap_strong_ah_pairs {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (R_T : ℝ → ℝ) (hRB : ∀ T₀ : ℝ, 1024 ≤ T₀ → R_T T₀ * Real.log T₀ ≤ B)
    (hRH : RiemannHypothesis) :
    ∀ T_start : ℝ, ∃ T₀ : ℝ, T_start ≤ T₀ ∧
      ¬ HardGapStrongAHPairs C (R_T T₀) T₀ (T₀ / 4) (4 * T₀) := by
  intro T_start
  set M_sl : ℝ := 2 + (4 * C / Real.pi) * B
  have hM : 0 ≤ M_sl := by positivity
  obtain ⟨T₀, hT₀, hnot⟩ := rh_refutes_phase_interpolant_global (δ_gap := 1 / 8) (M_sl := M_sl)
    (by norm_num) (by norm_num) hM hRH (max T_start 1024)
  have hT_ge : 1024 ≤ T₀ := (le_max_right _ _).trans hT₀
  refine ⟨T₀, (le_max_left _ _).trans hT₀, fun hAH => hnot ?_⟩
  obtain ⟨hHG₁, hHG₂, θ, hθ⟩ := strongAHPairs_reduction hT_ge hB (hRB T₀ hT_ge) hAH
  exact ⟨hHG₁, hHG₂, θ, phaseInterpolantOn_mono (by linarith) (by linarith) hθ⟩

/-- **Theorem 2(c) — Unconditional RH-Only Refutation of Hard-Gap Bounded `Bal16` (`ψ = O(1)`):**
Under `RiemannHypothesis`, for ANY `δ_gap ∈ (0, 1/2]` and ANY `C_ψ ≥ 0`, there exist arbitrarily
large scales `T₀ ≥ T_start` at which `HardGapBoundedBal16 δ_gap C_ψ T₀` FAILS! -/
theorem rh_refutes_hardgap_bounded_bal16 {δ_gap C_ψ : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hC : 0 ≤ C_ψ) (hRH : RiemannHypothesis) :
    ∀ T_start : ℝ, ∃ T₀ : ℝ, T_start ≤ T₀ ∧ ¬ HardGapBoundedBal16 δ_gap C_ψ T₀ := by
  intro T_start
  obtain ⟨T₀, hT₀, hnot⟩ := rh_refutes_phase_interpolant_global hδ0 hδ_half (by linarith : 0 ≤ 2 + C_ψ) hRH (max T_start 1024)
  have hT_ge : 1024 ≤ T₀ := (le_max_right _ _).trans hT₀
  refine ⟨T₀, (le_max_left _ _).trans hT₀, fun hBal => hnot ?_⟩
  obtain ⟨hHG₁, hHG₂, θ, hθ⟩ := hardGapBoundedBal16_reduction hT_ge hBal
  exact ⟨hHG₁, hHG₂, θ, phaseInterpolantOn_mono (by linarith) (by linarith) hθ⟩

/-- **Quantitative Subcritical `ε_T`-Pure `AH` Refutation (`ε_T * log T₀ ≤ B`):**
Under `RiemannHypothesis`, for ANY `B ≥ 0` and ANY `ε_T : ℝ → ℝ` with `ε_T(T₀) * log T₀ ≤ B` for
`T₀ ≥ 128`, there exist arbitrarily large scales `T₀ ≥ T_start` at which `EpsPureAH (ε_T T₀) (T₀/4) (4*T₀)`
FAILS! -/
theorem rh_refutes_eps_pure_ah_subcritical {B : ℝ} (hB : 0 ≤ B)
    (ε_T : ℝ → ℝ) (hεB : ∀ T₀ : ℝ, 128 ≤ T₀ → ε_T T₀ * Real.log T₀ ≤ B)
    (hRH : RiemannHypothesis) :
    ∀ T_start : ℝ, ∃ T₀ : ℝ, T_start ≤ T₀ ∧ ¬ EpsPureAH (ε_T T₀) (T₀ / 4) (4 * T₀) := by
  intro T_start
  set M_sl : ℝ := 2 * B
  have hM : 0 ≤ M_sl := by positivity
  obtain ⟨T₀, hT₀, hnot⟩ := rh_refutes_phase_interpolant_global (δ_gap := 1 / 4) (M_sl := M_sl)
    (by norm_num) (by norm_num) hM hRH (max T_start 128)
  have hT_ge : 128 ≤ T₀ := (le_max_right _ _).trans hT₀
  refine ⟨T₀, (le_max_left _ _).trans hT₀, fun hAH => hnot ?_⟩
  have hsub : ∀ a b : ℝ, T₀ / 4 ≤ a → b ≤ 4 * T₀ → EpsPureAH (ε_T T₀) a b := fun a b ha hb =>
    ⟨hAH.1, hAH.2.1,
     fun γ hγ hζ => hAH.2.2.1 γ ⟨ha.trans hγ.1, hγ.2.trans hb⟩ hζ,
     fun γ₁ γ₂ h1 h12 h2 hζ₁ hζ₂ hfree =>
       hAH.2.2.2 γ₁ γ₂ (ha.trans h1) h12 (h2.trans hb) hζ₁ hζ₂ hfree⟩
  have hHG₁ : HardGap (1 / 4) (5 / 8 * T₀) :=
    epsPureAH_imp_hardGap_quarter (by linarith) (hsub _ _ (by linarith) (by linarith))
  have hHG₂ : HardGap (1 / 4) (5 / 4 * T₀) :=
    epsPureAH_imp_hardGap_quarter (by linarith) (hsub _ _ (by linarith) (by linarith))
  obtain ⟨θ, hθ⟩ := epsPureAH_exists_phaseInterpolant (by linarith) (by linarith)
    (hsub (5 / 8 * T₀) (5 / 2 * T₀) (by linarith) (by linarith))
  have hslope_le : (11 / 10 : ℝ) * Real.log (5 / 2 * T₀ / (2 * Real.pi)) / Real.pi *
      (ε_T T₀ / (1 - 2 * ε_T T₀)) ≤ M_sl := by
    have hlog_le : Real.log (5 / 2 * T₀ / (2 * Real.pi)) ≤ Real.log T₀ := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hlog_nn : 0 ≤ Real.log (5 / 2 * T₀ / (2 * Real.pi)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith [Real.pi_lt_four]))
    have h1m : 3 / 5 ≤ 1 - 2 * ε_T T₀ := by linarith [hAH.2.1]
    have hε0 : 0 ≤ ε_T T₀ := hAH.1
    have hfrac : ε_T T₀ / (1 - 2 * ε_T T₀) ≤ (5 / 3 : ℝ) * ε_T T₀ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hcoeff : (11 / 10 : ℝ) / Real.pi * (5 / 3 : ℝ) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hlogT_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
    calc (11 / 10 : ℝ) * Real.log (5 / 2 * T₀ / (2 * Real.pi)) / Real.pi * (ε_T T₀ / (1 - 2 * ε_T T₀))
        ≤ (11 / 10 : ℝ) * Real.log T₀ / Real.pi * ((5 / 3 : ℝ) * ε_T T₀) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) Real.pi_pos.le)
            hfrac (div_nonneg hε0 (by linarith)) (by positivity)
      _ = ((11 / 10 : ℝ) / Real.pi * (5 / 3 : ℝ)) * (ε_T T₀ * Real.log T₀) := by ring
      _ ≤ 2 * B := mul_le_mul hcoeff (hεB T₀ hT_ge) (mul_nonneg hε0 (Real.log_nonneg (by linarith))) (by norm_num)
  have hθ' : PhaseInterpolantOn (5 / 8 * T₀) (5 / 2 * T₀) M_sl θ :=
    ⟨hM, hθ.2.1, hθ.2.2.1, fun a b ha hab hb hfree =>
      ⟨fun u hu => ⟨((hθ.2.2.2 a b ha hab hb hfree).1 u hu).1,
        ((hθ.2.2.2 a b ha hab hb hfree).1 u hu).2.trans hslope_le⟩,
       (hθ.2.2.2 a b ha hab hb hfree).2⟩⟩
  exact ⟨hHG₁, hHG₂, θ, hθ'⟩

end

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Concrete witness: under RH, strict Pure `AH` in `N̄(t)` fails at some scale `T₀ ≥ 1000`. -/
example (hRH : RiemannHypothesis) :
    ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ¬ StrictPureAH_Nbar (T₀ / 4) (4 * T₀) :=
  rh_refutes_strict_pure_ah_Nbar hRH 1000

/-- Concrete witness: under RH, Hard-Gap `Strong AH-Pairs` with `C = 1`, `R_T(T) = 1 / log T`
fails at some scale `T₀ ≥ 1000`. -/
example (hRH : RiemannHypothesis) :
    ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ¬ HardGapStrongAHPairs 1 (1 / Real.log T₀) T₀ (T₀ / 4) (4 * T₀) :=
  rh_refutes_hardgap_strong_ah_pairs (C := 1) (B := 1) (by norm_num) (by norm_num)
    (fun T => 1 / Real.log T)
    (fun T hT => by
      have hlog : 0 < Real.log T := Real.log_pos (by linarith)
      rw [one_div_mul_cancel hlog.ne'])
    hRH 1000

/-- Concrete witness: under RH, Hard-Gap Bounded `Bal16` with `δ_gap = 1/4`, `C_ψ = 10`
fails at some scale `T₀ ≥ 1000`. -/
example (hRH : RiemannHypothesis) :
    ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ¬ HardGapBoundedBal16 (1 / 4) 10 T₀ :=
  rh_refutes_hardgap_bounded_bal16 (by norm_num) (by norm_num) (by norm_num) hRH 1000

end BallotBessel.ShellBase
