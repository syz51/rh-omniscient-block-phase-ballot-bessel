/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TwoSidedShellCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Shell Covariance, `11C` Diagonal Bounds & Stacked `R`-Shell Norm (`TwoSidedCorollaries`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) downstream
corollaries of `tt25_two_sided_shell_covariance` for `B22ShiftedHarper`, `B22StackR`, and
`B22UnifiedMain`:
1. `tt25_two_sided_sharp_shell_covariance`: specialization `a = 1, b = 2, V = 1` directly for
   `shellPoly` with exact overlap `max 0 (log 2 - |ω₁ - ω₂|)`.
2. `tt25_sharp_shell_diag_bounds`: simultaneous diagonal `11C` lower & upper bounds
   `1/3 ≤ shellEnergySmooth (e^ω) T₀ ≤ 1/2` and `1/6 ≤ shellEnergyUnweighted (e^ω) T₀`.
3. `tt25_stacked_R_shell_norm`: stacked `R`-shell norm identity
   `|(1/T₀) ∫_ℝ W(t/T₀) ‖∑_r D_sh(t; ω_r)‖² dt - (6/π²) ∑_{r,s} ⟨ΔV_{ω_r}, ΔV_{ω_s}⟩| ≤ C' R² (log T₀)^{-c'}`
   and its pairwise-disjoint specialization `= R * E_d + O(R² (log T₀)^{-c'})`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open HardGapBarrier1.ShellLowerBound

noncomputable section

private lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t => ∑ i ∈ s, f i t) volume ∧
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert i s' his ih =>
      have hfi : Integrable (f i) volume := hf i (Finset.mem_insert_self i s')
      have ih' := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      refine ⟨?_, ?_⟩
      · convert hfi.add ih'.1 using 1; ext t; exact Finset.sum_insert his
      · simp only [Finset.sum_insert his]
        rw [MeasureTheory.integral_add hfi ih'.1, ih'.2]

/-- Exact overlap formula `shellInnerProd 1 2 1 ω₁ ω₂ = max 0 (Real.log 2 - |ω₁ - ω₂|)`. -/
lemma shellInnerProd_sharp_eq (ω₁ ω₂ : ℝ) :
    shellInnerProd 1 2 (fun _ => 1) ω₁ ω₂ = max 0 (Real.log 2 - |ω₁ - ω₂|) := by
  unfold shellInnerProd
  simp only [Real.log_one, zero_add]
  have hdiff : (Real.log 2 + min ω₁ ω₂) - max ω₁ ω₂ = Real.log 2 - |ω₁ - ω₂| := by
    rcases le_total ω₁ ω₂ with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]; ring
  by_cases hle : max ω₁ ω₂ ≤ Real.log 2 + min ω₁ ω₂
  · simp only [hle, ↓reduceIte, mul_one, intervalIntegral.integral_const, smul_eq_mul, hdiff]
    exact (max_eq_right (by linarith)).symm
  · simp only [hle, ↓reduceIte]
    exact (max_eq_left (by linarith)).symm

/-- Exact identity connecting `shellEnergySmooth (Real.exp ω) T₀` to the diagonal 2-sided integral. -/
lemma shellEnergySmooth_eq_two_sided_diag {ω T₀ : ℝ} (hT : 0 < T₀) :
    ((shellEnergySmooth (Real.exp ω) T₀ : ℝ) : ℂ) =
      ((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
        (fejerWindowShifted (t / T₀) : ℂ) *
          shellPolyWeight 1 2 (fun _ => 1) ω T₀ t *
          starRingEnd ℂ (shellPolyWeight 1 2 (fun _ => 1) ω T₀ t) := by
  have hpt : (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) *
        shellPolyWeight 1 2 (fun _ => 1) ω T₀ t *
        starRingEnd ℂ (shellPolyWeight 1 2 (fun _ => 1) ω T₀ t)) =
      fun t => fejerWindowShifted (t / T₀) •
        (((‖shellPoly (Real.exp ω * T₀ / (2 * Real.pi)) (2 * (Real.exp ω * T₀ / (2 * Real.pi))) t‖ ^ 2 : ℝ) : ℂ)) := by
    ext t
    rw [Complex.real_smul, mul_assoc, shellPolyWeight_one_eq_shellPoly, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hcont : Continuous (fun t : ℝ =>
      (((‖shellPoly (Real.exp ω * T₀ / (2 * Real.pi)) (2 * (Real.exp ω * T₀ / (2 * Real.pi))) t‖ ^ 2 : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.comp ((continuous_shellPoly _ _).norm.pow 2)
  rw [hpt, integral_fejerWindowShifted_mul hT hcont]
  have hsmul : (fun t : ℝ => fejerWindow ((t - T₀) / T₀) •
        (((‖shellPoly (Real.exp ω * T₀ / (2 * Real.pi)) (2 * (Real.exp ω * T₀ / (2 * Real.pi))) t‖ ^ 2 : ℝ) : ℂ))) =
      fun t => (((fejerWindow ((t - T₀) / T₀) *
        ‖shellPoly (Real.exp ω * T₀ / (2 * Real.pi)) (2 * (Real.exp ω * T₀ / (2 * Real.pi))) t‖ ^ 2 : ℝ) : ℂ)) := by
    ext t; rw [Complex.real_smul]; push_cast; rfl
  rw [hsmul, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  unfold shellEnergySmooth
  refine intervalIntegral.integral_congr fun t _ => by ring

/-- **Sharp Dyadic Shell 2-Sided Covariance (`tt25_two_sided_sharp_shell_covariance`):**
Unconditional specialization of `tt25_two_sided_shell_covariance` to `a = 1, b = 2, V = 1`
(`shellPoly`), with exact overlap `max 0 (Real.log 2 - |ω₁ - ω₂|)`. -/
theorem tt25_two_sided_sharp_shell_covariance :
    ∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {ω₁ ω₂ : ℝ},
              ω₁ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
              ω₂ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
                ‖(((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
                    (fejerWindowShifted (t / T₀) : ℂ) *
                      shellPoly (Real.exp ω₁ * T₀ / (2 * Real.pi)) (2 * (Real.exp ω₁ * T₀ / (2 * Real.pi))) t *
                      starRingEnd ℂ (shellPoly (Real.exp ω₂ * T₀ / (2 * Real.pi)) (2 * (Real.exp ω₂ * T₀ / (2 * Real.pi))) t)) -
                  (((6 / Real.pi ^ 2) * max 0 (Real.log 2 - |ω₁ - ω₂|) : ℝ) : ℂ)‖ ≤
                  C' * (Real.log T₀) ^ (-c') := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, hmain⟩ :=
    tt25_two_sided_shell_covariance (a := 1) (b := 2) (M_V := 1) (L_V := 0) (V := fun _ => 1)
      zero_lt_one (by norm_num) zero_le_one le_rfl continuousOn_const
      (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
  refine ⟨β, c', C', X₀, hβ, hc', hC', hX₀, fun {X} hX => ?_⟩
  obtain ⟨E, hEm, hEs, hEd, hEp⟩ := hmain hX
  refine ⟨E, hEm, hEs, hEd, fun {T₀} hT₀ {ω₁ ω₂} hω1 hω2 => ?_⟩
  have h := hEp hT₀ hω1 hω2
  simpa only [shellPolyWeight_one_eq_shellPoly, shellInnerProd_sharp_eq] using h

/-- **Simultaneous Diagonal `11C` Lower & Upper Bounds (`tt25_sharp_shell_diag_bounds`):**
Unconditionally (`Bucket B = 0`), there exist `β, c', C' > 0` and `X₀ ≥ 16` such that for all
`X ≥ X₀`, outside one measurable set `E ⊆ [√X, X]` of log density `≤ C' (log X)^{-c'}`,
simultaneously for ALL `ω ∈ [2, β log log X]`:
`1 / 3 ≤ shellEnergySmooth (e^ω) T₀ ≤ 1 / 2` and `1 / 6 ≤ shellEnergyUnweighted (e^ω) T₀`. -/
theorem tt25_sharp_shell_diag_bounds :
    ∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {ω : ℝ}, ω ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
              (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
              shellEnergySmooth (Real.exp ω) T₀ ≤ (1 / 2 : ℝ) ∧
              (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀ := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, hmain⟩ :=
    tt25_two_sided_shell_covariance (a := 1) (b := 2) (M_V := 1) (L_V := 0) (V := fun _ => 1)
      zero_lt_one (by norm_num) zero_le_one le_rfl continuousOn_const
      (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
  -- Require `log (√X) ≥ (20 * C') ^ (1 / c')` so `C' * (log T₀)^{-c'} ≤ 1 / 20`
  set L_cut : ℝ := max 2 ((20 * C') ^ (1 / c'))
  set X₁ : ℝ := max X₀ (Real.exp (2 * L_cut))
  refine ⟨β, c', C', X₁, hβ, hc', hC', hX₀.trans (le_max_left _ _), fun {X} hX => ?_⟩
  obtain ⟨E, hEm, hEs, hEd, hEp⟩ := hmain ((le_max_left _ _).trans hX)
  refine ⟨E, hEm, hEs, hEd, fun {T₀} hT₀ {ω} hω => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) (hX₀.trans ((le_max_left _ _).trans hX))
  have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hT₀.1.1
  have hlogT_ge : L_cut ≤ Real.log T₀ := by
    have hsq_ge : Real.exp L_cut ≤ Real.sqrt X := by
      have h1 : Real.exp (2 * L_cut) ≤ X := (le_max_right _ _).trans hX
      have h2 := Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt (Real.exp (2 * L_cut)) = Real.exp L_cut := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rwa [h3] at h2
    have hlog := Real.log_le_log (Real.exp_pos _) (hsq_ge.trans hT₀.1.1)
    rwa [Real.log_exp] at hlog
  have hlogT_pos : 0 < Real.log T₀ := lt_of_lt_of_le (by linarith [le_max_left (2 : ℝ) ((20 * C') ^ (1 / c'))]) hlogT_ge
  have herr_le : C' * (Real.log T₀) ^ (-c') ≤ 1 / 20 := by
    have hpow : (20 * C') ^ (1 / c') ≤ Real.log T₀ := (le_max_right _ _).trans hlogT_ge
    have hinv : (Real.log T₀) ^ (-c') ≤ ((20 * C') ^ (1 / c')) ^ (-c') :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hpow (by linarith)
    have hsimp : ((20 * C') ^ (1 / c')) ^ (-c') = 1 / (20 * C') := by
      rw [← Real.rpow_mul (by positivity), show (1 / c') * (-c') = -1 by field_simp [hc'.ne'],
        Real.rpow_neg_one, one_div]
    rw [hsimp] at hinv
    calc C' * (Real.log T₀) ^ (-c') ≤ C' * (1 / (20 * C')) := mul_le_mul_of_nonneg_left hinv hC'.le
      _ = 1 / 20 := by field_simp [hC'.ne']
  have hdiag := hEp hT₀ hω hω
  rw [← shellEnergySmooth_eq_two_sided_diag hT_pos, shellInnerProd_sharp_diag,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hdiag
  -- Explicit numerical window `(6 / π²) * log 2 ∈ [0.40, 0.44]`
  have h6pi_lo : (6 / Real.pi ^ 2 : ℝ) * Real.log 2 ≥ 0.40 := by
    have hpi_hi : Real.pi ^ 2 < 9.9 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have hfrac : (6 : ℝ) / 9.9 ≤ 6 / Real.pi ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpi_hi.le
    have hlog2 := Real.log_two_gt_d9
    nlinarith
  have h6pi_hi : (6 / Real.pi ^ 2 : ℝ) * Real.log 2 ≤ 0.44 := by
    have hpi_lo : 9.8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
    have hfrac : 6 / Real.pi ^ 2 ≤ (6 : ℝ) / 9.8 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    have hlog2 := Real.log_two_lt_d9
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hfrac_nn : 0 ≤ 6 / Real.pi ^ 2 := by positivity
    nlinarith only [hfrac, hlog2, hlog2_nn, hfrac_nn]
  have habs : |shellEnergySmooth (Real.exp ω) T₀ - (6 / Real.pi ^ 2) * Real.log 2| ≤ 1 / 20 :=
    hdiag.trans herr_le
  rw [abs_le] at habs
  have hlo : (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ := by linarith
  have hhi : shellEnergySmooth (Real.exp ω) T₀ ≤ (1 / 2 : ℝ) := by linarith
  have hunw : (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀ := by
    linarith [shellEnergySmooth_le_two_mul_unweighted (c₀ := Real.exp ω) hT_pos]
  exact ⟨hlo, hhi, hunw⟩

/-- **Stacked `R`-Shell Norm (`tt25_stacked_R_shell_norm`):**
For any `0 < a < b` and `M_V`-bounded `L_V`-Lipschitz continuous `V` on `[a, b]`, on the same
common exceptional-set complement `T₀ ∈ [√X, X] \ E`, simultaneously for ALL `R : ℕ` and ALL
tuples `ω : Fin R → ℝ` in `[2, β log log X]`:
1. General stacked `R`-shell norm:
   `|(1/T₀) ∫_ℝ W(t/T₀) ‖∑_r D_sh(t; ω r)‖² dt - (6/π²) ∑_{r,s} ⟨ΔV_{ω r}, ΔV_{ω s}⟩| ≤ C' R² (log T₀)^{-c'}`.
2. Pairwise-disjoint (`log(b/a) ≤ |ω r - ω s|` for `r ≠ s`) specialization:
   `|(1/T₀) ∫_ℝ W(t/T₀) ‖∑_r D_sh(t; ω r)‖² dt - (6/π²) ∑_r ⟨ΔV_{ω r}, ΔV_{ω r}⟩| ≤ C' R² (log T₀)^{-c'}`. -/
theorem tt25_stacked_R_shell_norm {a b M_V L_V : ℝ}
    (ha : 0 < a) (hab : a < b) (hMV : 0 ≤ M_V) (hLV : 0 ≤ L_V)
    {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc a b))
    (hV_bd : ∀ x ∈ Set.Icc a b, |V x| ≤ M_V)
    (hV_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |V x - V y| ≤ L_V * |x - y|) :
    ∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {R : ℕ} {ω : Fin R → ℝ},
              (∀ r : Fin R, ω r ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X))) →
                |((1 / T₀) * ∫ t : ℝ,
                    fejerWindowShifted (t / T₀) *
                      ‖∑ r : Fin R, shellPolyWeight a b V (ω r) T₀ t‖ ^ 2) -
                  (6 / Real.pi ^ 2) * ∑ r : Fin R, ∑ s : Fin R, shellInnerProd a b V (ω r) (ω s)| ≤
                  C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c') ∧
                ((∀ r s : Fin R, r ≠ s → Real.log (b / a) ≤ |ω r - ω s|) →
                  |((1 / T₀) * ∫ t : ℝ,
                      fejerWindowShifted (t / T₀) *
                        ‖∑ r : Fin R, shellPolyWeight a b V (ω r) T₀ t‖ ^ 2) -
                    (6 / Real.pi ^ 2) * ∑ r : Fin R, shellInnerProd a b V (ω r) (ω r)| ≤
                    C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c')) := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, hmain⟩ :=
    tt25_two_sided_shell_covariance ha hab hMV hLV hV_cont hV_bd hV_lip
  refine ⟨β, c', C', X₀, hβ, hc', hC', hX₀, fun {X} hX => ?_⟩
  obtain ⟨E, hEm, hEs, hEd, hEp⟩ := hmain hX
  refine ⟨E, hEm, hEs, hEd, fun {T₀} hT₀ {R} {ω} hω => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) (hX₀.trans hX)
  have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hT₀.1.1
  let g : Fin R → Fin R → ℝ → ℂ := fun r s t =>
    (fejerWindowShifted (t / T₀) : ℂ) *
      shellPolyWeight a b V (ω r) T₀ t * starRingEnd ℂ (shellPolyWeight a b V (ω s) T₀ t)
  -- Expand `(1/T₀) ∫_ℝ W(t/T₀) ‖∑_r D_sh(t; ω r)‖² dt` as `∑_{r,s} cov (ω r) (ω s)`
  have hint_pair : ∀ r s : Fin R, Integrable (g r s) volume := fun r s => by
    have hsupp : Function.support (g r s) ⊆ Set.Icc T₀ (2 * T₀) := by
      intro t ht; by_contra hnot
      have hnot12 : t / T₀ ∉ Set.Icc (1 : ℝ) 2 := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot ⊢
        rcases hnot with h1 | h2
        · left; exact (div_lt_one hT_pos).mpr h1
        · right; exact (lt_div_iff₀ hT_pos).mpr (by linarith)
      exact ht (by simp [g, fejerWindowShifted_eq_zero_of_not_mem hnot12])
    have hcont : Continuous (g r s) :=
      ((Complex.continuous_ofReal.comp (continuous_fejerWindow.comp (by fun_prop))).mul
        (continuous_shellPolyWeight a b V (ω r) T₀)).mul
        (Complex.continuous_conj.comp (continuous_shellPolyWeight a b V (ω s) T₀))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  have hint_real : Integrable (fun t : ℝ => fejerWindowShifted (t / T₀) *
      ‖∑ r : Fin R, shellPolyWeight a b V (ω r) T₀ t‖ ^ 2) volume := by
    have hsupp : Function.support (fun t : ℝ => fejerWindowShifted (t / T₀) *
        ‖∑ r : Fin R, shellPolyWeight a b V (ω r) T₀ t‖ ^ 2) ⊆ Set.Icc T₀ (2 * T₀) := by
      intro t ht; by_contra hnot
      have hnot12 : t / T₀ ∉ Set.Icc (1 : ℝ) 2 := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot ⊢
        rcases hnot with h1 | h2
        · left; exact (div_lt_one hT_pos).mpr h1
        · right; exact (lt_div_iff₀ hT_pos).mpr (by linarith)
      exact ht (by simp [fejerWindowShifted_eq_zero_of_not_mem hnot12])
    have hcont_sum : Continuous (fun t : ℝ => ∑ r : Fin R, shellPolyWeight a b V (ω r) T₀ t) := by
      have hgen : ∀ s : Finset (Fin R), Continuous (fun t : ℝ => ∑ r ∈ s, shellPolyWeight a b V (ω r) T₀ t) := fun s =>
        Finset.induction_on s (by simpa using continuous_const) fun r s' hrs ih => by
          have hadd := (continuous_shellPolyWeight a b V (ω r) T₀).add ih
          convert hadd using 1; ext t; exact Finset.sum_insert hrs
      exact hgen Finset.univ
    have hcont : Continuous (fun t : ℝ => fejerWindowShifted (t / T₀) *
        ‖∑ r : Fin R, shellPolyWeight a b V (ω r) T₀ t‖ ^ 2) :=
      (continuous_fejerWindow.comp (by fun_prop)).mul (hcont_sum.norm.pow 2)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  have hexp : (((1 / T₀) * ∫ t : ℝ, fejerWindowShifted (t / T₀) *
        ‖∑ r : Fin R, shellPolyWeight a b V (ω r) T₀ t‖ ^ 2 : ℝ) : ℂ) =
      ∑ r : Fin R, ∑ s : Fin R, (((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ, g r s t) := by
    have hcomm : (((∫ t : ℝ, fejerWindowShifted (t / T₀) *
          ‖∑ r : Fin R, shellPolyWeight a b V (ω r) T₀ t‖ ^ 2) : ℝ) : ℂ) =
        ∫ t : ℝ, ((fejerWindowShifted (t / T₀) *
          ‖∑ r : Fin R, shellPolyWeight a b V (ω r) T₀ t‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hint_real).symm
    rw [Complex.ofReal_mul, hcomm]
    have hpt : (fun t : ℝ => ((fejerWindowShifted (t / T₀) *
          ‖∑ r : Fin R, shellPolyWeight a b V (ω r) T₀ t‖ ^ 2 : ℝ) : ℂ)) =
        fun t => ∑ r : Fin R, ∑ s : Fin R, g r s t := by
      ext t
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by dsimp only [g]; ring
    have hinner := fun r : Fin R =>
      integral_finset_sum_complex (Finset.univ : Finset (Fin R)) (g r) fun s _ => hint_pair r s
    have houter :=
      integral_finset_sum_complex (Finset.univ : Finset (Fin R)) (fun r t => ∑ s : Fin R, g r s t)
        fun r _ => (hinner r).1
    rw [hpt, houter.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(hinner r).2, Finset.mul_sum]
  have hgen : |((1 / T₀) * ∫ t : ℝ, fejerWindowShifted (t / T₀) *
        ‖∑ r : Fin R, shellPolyWeight a b V (ω r) T₀ t‖ ^ 2) -
      (6 / Real.pi ^ 2) * ∑ r : Fin R, ∑ s : Fin R, shellInnerProd a b V (ω r) (ω s)| ≤
      C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c') := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hexp]
    have hrhs : (((6 / Real.pi ^ 2) * ∑ r : Fin R, ∑ s : Fin R, shellInnerProd a b V (ω r) (ω s) : ℝ) : ℂ) =
        ∑ r : Fin R, ∑ s : Fin R, (((6 / Real.pi ^ 2) * shellInnerProd a b V (ω r) (ω s) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum, Complex.ofReal_sum]
    rw [hrhs, ← Finset.sum_sub_distrib]
    calc ‖∑ r : Fin R, ((∑ s : Fin R, _) - (∑ s : Fin R, _))‖
        ≤ ∑ r : Fin R, ‖(∑ s : Fin R, _) - (∑ s : Fin R, _)‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin R, ∑ s : Fin R, ‖(((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ, g r s t) -
            (((6 / Real.pi ^ 2) * shellInnerProd a b V (ω r) (ω s) : ℝ) : ℂ)‖ :=
          Finset.sum_le_sum fun r _ => by rw [← Finset.sum_sub_distrib]; exact norm_sum_le _ _
      _ ≤ ∑ _r : Fin R, ∑ _s : Fin R, (C' * (Real.log T₀) ^ (-c')) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hEp hT₀ (hω r) (hω s)
      _ = C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c') := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  refine ⟨hgen, fun hdisj => ?_⟩
  have hdiag_only : ∑ r : Fin R, ∑ s : Fin R, shellInnerProd a b V (ω r) (ω s) =
      ∑ r : Fin R, shellInnerProd a b V (ω r) (ω r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · intro s _ hne
      have hsep := hdisj r s hne.symm
      unfold shellInnerProd
      have hge : Real.log b + min (ω r) (ω s) ≤ Real.log a + max (ω r) (ω s) := by
        rw [Real.log_div (lt_trans ha hab).ne' ha.ne'] at hsep
        rcases le_total (ω r) (ω s) with h | h
        · rw [min_eq_left h, max_eq_right h]; rw [abs_of_nonpos (by linarith)] at hsep; linarith
        · rw [min_eq_right h, max_eq_left h]; rw [abs_of_nonneg (by linarith)] at hsep; linarith
      by_cases hle : Real.log a + max (ω r) (ω s) ≤ Real.log b + min (ω r) (ω s)
      · simp only [hle, ↓reduceIte]
        rw [show Real.log b + min (ω r) (ω s) = Real.log a + max (ω r) (ω s) by linarith,
          intervalIntegral.integral_same]
      · simp only [hle, ↓reduceIte]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rwa [← hdiag_only]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `shellInnerProd_sharp_eq` at `ω₁ = 2, ω₂ = 2` equals `Real.log 2`. -/
example : shellInnerProd 1 2 (fun _ => 1) 2 2 = max 0 (Real.log 2 - |(2 : ℝ) - 2|) :=
  shellInnerProd_sharp_eq 2 2

end BallotBessel.ChowlaShell
