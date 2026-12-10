/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.Main
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Stack-R` Multi-Shell `ω`-Projection & Unit-Circle Diagonal Annihilation (`StackRShellOrthogonality`)

Pure-Mathlib (`Bucket B = 0`) foundation for Part 1 of `BallotBessel.MultiShell` (`companion-result` Thm. 3(1)):
1. `tt25_stackr_multi_shell_energy_asymptotic`: unconditional `TT25` multi-shell energy & orthogonality
   wired to `B22TT25Chowla` on separated shells `ω₁, …, ω_R ∈ [2, β log log X]` (`|ω_r - ω_s| ≥ log 2`);
2. `stackr_unit_circle_o2_diagonal_annihilation`: exact `L²_W(ℂ^R)` unit-circle diagonal cancellation
   across all `R` shells (`‖z(δ)‖² - 2 Re z(δ) = 0`, kept `private`);
3. `acue_stackr_unit_circle_residual_floor`: finite-`N` `ACUE~(N)` Parseval residual floor `= 1`.
-/

set_option autoImplicit false

namespace BallotBessel.MultiShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open HardGapBarrier1.ShellLowerBound
open BallotBessel.ChowlaShell

noncomputable section

/-! ## 1. Fejér-Weighted `L²_W(ℂ^R)` Stacked Shell Geometry -/

/-- Exact sharp dyadic shell diagonal energy constant `E_d = (6 / π²) log 2`. -/
def sharpShellDiagEnergy : ℝ :=
  (6 / Real.pi ^ 2) * Real.log 2

/-- Stacked `R`-shell Möbius Dirichlet polynomial vector `D_r(t) = shellPolyWeight 1 2 1 (ω r) T₀ t`. -/
def stackRShellVec {R : ℕ} (ω : Fin R → ℝ) (T₀ : ℝ) : Fin R → ℝ → ℂ :=
  fun r t => shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀ t

/-- Fejér-weighted `L²_W(ℂ^R)` squared norm of a stacked `R`-shell vector `f : Fin R → ℝ → ℂ`. -/
def stackREnergy {R : ℕ} (T₀ : ℝ) (f : Fin R → ℝ → ℂ) : ℝ :=
  (1 / T₀) * ∑ r : Fin R, ∫ t : ℝ, fejerWindowShifted (t / T₀) * ‖f r t‖ ^ 2

/-- Fejér-weighted `L²_W(ℂ^R)` sesquilinear inner product `⟨f, g⟩_{L²_W(ℂ^R)}`. -/
def stackRInner {R : ℕ} (T₀ : ℝ) (f g : Fin R → ℝ → ℂ) : ℂ :=
  ((1 / T₀ : ℝ) : ℂ) * ∑ r : Fin R, ∫ t : ℝ,
    (fejerWindowShifted (t / T₀) : ℂ) * f r t * starRingEnd ℂ (g r t)

/-- `697 O2` unit-circle shift multiplier `z(δ) = 1 - e^{-4π i δ}` (kept `private`). -/
private def o2UnitCircleMult (δ : ℝ) : ℂ :=
  1 - Complex.exp ((-(4 * Real.pi * δ) : ℝ) * Complex.I)

/-- Private unit-circle cancellation identity `‖z(δ)‖² - 2 Re(z(δ)) = 0`. -/
private lemma o2UnitCircleMult_diag_cancel (δ : ℝ) :
    ‖o2UnitCircleMult δ‖ ^ 2 - 2 * (o2UnitCircleMult δ).re = 0 := by
  set w : ℂ := Complex.exp ((-(4 * Real.pi * δ) : ℝ) * Complex.I)
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I (-(4 * Real.pi * δ))
  have hw2 : w.re * w.re + w.im * w.im = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hw
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simpa [sq] using h
  change ‖1 - w‖ ^ 2 - 2 * (1 - w).re = 0
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  linarith

/-- Private helper: integrability of compactly supported continuous Fejér-weighted functions. -/
private lemma integrable_fejer_weighted_complex {T₀ : ℝ} (hT : 0 < T₀) {F : ℝ → ℂ}
    (hF : Continuous F) :
    Integrable (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) * F t) volume := by
  have hsupp : Function.support (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) * F t) ⊆
      Set.Icc T₀ (2 * T₀) := by
    intro t ht
    by_contra hnot
    have hnot12 : t / T₀ ∉ Set.Icc (1 : ℝ) 2 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot ⊢
      rcases hnot with h1 | h2
      · left; exact (div_lt_one hT).mpr h1
      · right; exact (lt_div_iff₀ hT).mpr (by linarith)
    exact ht (by simp [fejerWindowShifted_eq_zero_of_not_mem hnot12])
  have hcont : Continuous (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) * F t) :=
    (Complex.continuous_ofReal.comp (continuous_fejerWindow.comp (by fun_prop))).mul hF
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)

/-- Private helper: real integrability of compactly supported continuous Fejér-weighted functions. -/
private lemma integrable_fejer_weighted_real {T₀ : ℝ} (hT : 0 < T₀) {F : ℝ → ℝ}
    (hF : Continuous F) :
    Integrable (fun t : ℝ => fejerWindowShifted (t / T₀) * F t) volume := by
  have hsupp : Function.support (fun t : ℝ => fejerWindowShifted (t / T₀) * F t) ⊆
      Set.Icc T₀ (2 * T₀) := by
    intro t ht
    by_contra hnot
    have hnot12 : t / T₀ ∉ Set.Icc (1 : ℝ) 2 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot ⊢
      rcases hnot with h1 | h2
      · left; exact (div_lt_one hT).mpr h1
      · right; exact (lt_div_iff₀ hT).mpr (by linarith)
    exact ht (by simp [fejerWindowShifted_eq_zero_of_not_mem hnot12])
  have hcont : Continuous (fun t : ℝ => fejerWindowShifted (t / T₀) * F t) :=
    (continuous_fejerWindow.comp (by fun_prop)).mul hF
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)

/-- Private helper: `(stackREnergy T₀ f : ℂ) = stackRInner T₀ f f`. -/
private lemma stackREnergy_ofReal_eq_inner {R : ℕ} {T₀ : ℝ} (hT : 0 < T₀)
    {f : Fin R → ℝ → ℂ} (hf : ∀ r, Continuous (f r)) :
    ((stackREnergy T₀ f : ℝ) : ℂ) = stackRInner T₀ f f := by
  unfold stackREnergy stackRInner
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hint := integrable_fejer_weighted_real hT (by fun_prop : Continuous (fun t => ‖f r t‖ ^ 2))
  rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [Complex.ofRealCLM_apply]
  rw [Complex.ofReal_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Private helper: `stackRInner T₀` is additive in the first argument for continuous vectors. -/
private lemma stackRInner_add_left {R : ℕ} {T₀ : ℝ} (hT : 0 < T₀)
    {f₁ f₂ g : Fin R → ℝ → ℂ} (hf₁ : ∀ r, Continuous (f₁ r))
    (hf₂ : ∀ r, Continuous (f₂ r)) (hg : ∀ r, Continuous (g r)) :
    stackRInner T₀ (fun r t => f₁ r t + f₂ r t) g = stackRInner T₀ f₁ g + stackRInner T₀ f₂ g := by
  unfold stackRInner
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : Integrable (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) * (f₁ r t * starRingEnd ℂ (g r t))) volume :=
    integrable_fejer_weighted_complex hT ((hf₁ r).mul (Complex.continuous_conj.comp (hg r)))
  have h2 : Integrable (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) * (f₂ r t * starRingEnd ℂ (g r t))) volume :=
    integrable_fejer_weighted_complex hT ((hf₂ r).mul (Complex.continuous_conj.comp (hg r)))
  have hpt : (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) * (f₁ r t + f₂ r t) * starRingEnd ℂ (g r t)) =
      fun t => (fejerWindowShifted (t / T₀) : ℂ) * (f₁ r t * starRingEnd ℂ (g r t)) +
        (fejerWindowShifted (t / T₀) : ℂ) * (f₂ r t * starRingEnd ℂ (g r t)) := by
    ext t; ring
  have hpt1 : (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) * f₁ r t * starRingEnd ℂ (g r t)) =
      fun t => (fejerWindowShifted (t / T₀) : ℂ) * (f₁ r t * starRingEnd ℂ (g r t)) := by
    ext t; ring
  have hpt2 : (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) * f₂ r t * starRingEnd ℂ (g r t)) =
      fun t => (fejerWindowShifted (t / T₀) : ℂ) * (f₂ r t * starRingEnd ℂ (g r t)) := by
    ext t; ring
  rw [hpt, MeasureTheory.integral_add h1 h2, ← hpt1, ← hpt2]

/-- Private helper: `stackRInner T₀` is conjugate-symmetric. -/
private lemma stackRInner_conj_symm {R : ℕ} (T₀ : ℝ) (f g : Fin R → ℝ → ℂ) :
    starRingEnd ℂ (stackRInner T₀ f g) = stackRInner T₀ g f := by
  unfold stackRInner
  rw [map_mul, Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← integral_conj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

/-- Private helper: `stackRInner T₀` pulls out scalar multiples on the left. -/
private lemma stackRInner_smul_left {R : ℕ} (T₀ : ℝ) (c : ℂ) (f g : Fin R → ℝ → ℂ) :
    stackRInner T₀ (fun r t => c * f r t) g = c * stackRInner T₀ f g := by
  unfold stackRInner
  have hpt : ∀ r : Fin R, (fun t : ℝ => (fejerWindowShifted (t / T₀) : ℂ) * (c * f r t) * starRingEnd ℂ (g r t)) =
      fun t => c * ((fejerWindowShifted (t / T₀) : ℂ) * f r t * starRingEnd ℂ (g r t)) :=
    fun r => by ext t; ring
  simp_rw [hpt, MeasureTheory.integral_const_mul, ← Finset.mul_sum]
  ring

/-- Private helper: `stackRInner T₀` is finite-sum linear in the first argument. -/
private lemma stackRInner_finset_sum_left {ι : Type*} {R : ℕ} {T₀ : ℝ} (hT : 0 < T₀)
    (s : Finset ι) (f : ι → Fin R → ℝ → ℂ) (g : Fin R → ℝ → ℂ)
    (hf : ∀ i ∈ s, ∀ r, Continuous (f i r)) (hg : ∀ r, Continuous (g r)) :
    stackRInner T₀ (fun r t => ∑ i ∈ s, f i r t) g = ∑ i ∈ s, stackRInner T₀ (f i) g := by
  induction s using Finset.induction_on with
  | empty =>
      unfold stackRInner; simp
  | @insert a s' ha ih =>
      have hcont_sum : ∀ r, Continuous (fun t => ∑ i ∈ s', f i r t) := fun r => by
        have h : ∀ i ∈ s', Continuous (f i r) := fun i hi => hf i (Finset.mem_insert_of_mem hi) r
        clear ih hf ha
        induction s' using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert b t hb iht =>
            have hrew' : (fun x => ∑ i ∈ insert b t, f i r x) = fun x => f b r x + ∑ i ∈ t, f i r x := by
              ext x; exact Finset.sum_insert hb
            rw [hrew']
            exact (h b (Finset.mem_insert_self b t)).add (iht fun i hi => h i (Finset.mem_insert_of_mem hi))
      have hrew : (fun r t => ∑ i ∈ insert a s', f i r t) =
          fun r t => f a r t + ∑ i ∈ s', f i r t := by
        ext r t; exact Finset.sum_insert ha
      rw [hrew, stackRInner_add_left hT (hf a (Finset.mem_insert_self a s')) hcont_sum hg,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Private helper: linearity of complex Bochner integral over finite sums. -/
private lemma integral_finset_sum_complex {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ S, Integrable (F i) volume) :
    Integrable (fun t : ℝ => ∑ i ∈ S, F i t) volume ∧
      ∫ t : ℝ, ∑ i ∈ S, F i t = ∑ i ∈ S, ∫ t : ℝ, F i t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s' ha ih =>
      obtain ⟨hint_s', hsum_s'⟩ := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hrew : (fun t => ∑ i ∈ insert a s', F i t) = fun t => F a t + ∑ i ∈ s', F i t := by
        ext t; exact Finset.sum_insert ha
      have ha_int := hF a (Finset.mem_insert_self a s')
      exact ⟨hrew ▸ ha_int.add hint_s', by
        rw [hrew, MeasureTheory.integral_add ha_int hint_s', hsum_s', Finset.sum_insert ha]⟩

/-! ## 2. Unconditional `TT25` Multi-Shell `Stack-R` Energy & Orthogonality -/

/-- **Unconditional `TT25` Multi-Shell `Stack-R` Energy & Orthogonality Theorem
(`tt25_stackr_multi_shell_energy_asymptotic`):**
Directly from `B22TT25Chowla.tt25_two_sided_sharp_shell_covariance` and
`B22TT25Chowla.tt25_stacked_R_shell_norm` (100% unconditional, zero `RiemannHypothesis`, zero
unformalized `TT25` assumptions), there exist `β, c', C' > 0` and `X₀ ≥ 16` such that for all
`X ≥ X₀`, outside one measurable set `E ⊆ [√X, X]` of logarithmic density `≤ C' (log X)^{-c'}`,
simultaneously for ALL `T₀ ∈ [√X, X] \ E`, ALL `R ≥ 1`, and ALL separated shell tuples
`ω : Fin R → [2, β log log X]` with `|ω r - ω s| ≥ log 2` (`r ≠ s`):
1. Per-shell stacked energy satisfies `|(1 / R) stackREnergy T₀ (stackRShellVec ω T₀) - E_d| ≤ C' (log T₀)^{-c'}`
   and the uniform window `1 / 3 ≤ (1 / R) stackREnergy T₀ (stackRShellVec ω T₀) ≤ 1 / 2`;
2. Coherent-sum stacked norm satisfies
   `|(1/T₀) ∫_ℝ W(t/T₀) ‖∑_r D_r(t)‖² dt - R * E_d| ≤ C' R² (log T₀)^{-c'}`;
3. Every pair of distinct shells (`r ≠ s`) is asymptotically orthogonal:
   `‖(1/T₀) ∫_ℝ W(t/T₀) D_r(t) conj(D_s(t)) dt‖ ≤ C' (log T₀)^{-c'}`. -/
theorem tt25_stackr_multi_shell_energy_asymptotic :
    ∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {R : ℕ} {ω : Fin R → ℝ}, 1 ≤ R →
              (∀ r : Fin R, ω r ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X))) →
              (∀ r s : Fin R, r ≠ s → Real.log 2 ≤ |ω r - ω s|) →
                |(1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀) - sharpShellDiagEnergy| ≤
                    C' * (Real.log T₀) ^ (-c') ∧
                (1 / 3 : ℝ) ≤ (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀) ∧
                (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀) ≤ (1 / 2 : ℝ) ∧
                |((1 / T₀) * ∫ t : ℝ,
                    fejerWindowShifted (t / T₀) *
                      ‖∑ r : Fin R, stackRShellVec ω T₀ r t‖ ^ 2) -
                  (R : ℝ) * sharpShellDiagEnergy| ≤
                    C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c') ∧
                (∀ r s : Fin R, r ≠ s →
                  ‖(((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
                      (fejerWindowShifted (t / T₀) : ℂ) *
                        stackRShellVec ω T₀ r t * starRingEnd ℂ (stackRShellVec ω T₀ s t))‖ ≤
                    C' * (Real.log T₀) ^ (-c')) := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, hcov⟩ :=
    tt25_two_sided_shell_covariance (a := 1) (b := 2) (M_V := 1) (L_V := 0) (V := fun _ => 1)
      zero_lt_one (by norm_num) zero_le_one le_rfl continuousOn_const
      (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
  set L_cut : ℝ := max 2 ((20 * C') ^ (1 / c'))
  set X₁ : ℝ := max X₀ (Real.exp (2 * L_cut))
  refine ⟨β, c', C', X₁, hβ, hc', hC', hX₀.trans (le_max_left _ _), fun {X} hX => ?_⟩
  obtain ⟨E, hEm, hEs, hEd, hEp⟩ := hcov ((le_max_left _ _).trans hX)
  refine ⟨E, hEm, hEs, hEd, fun {T₀} hT₀ {R} {ω} hR hω hsep => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) (hX₀.trans ((le_max_left _ _).trans hX))
  have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hT₀.1.1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  -- Error cap `C' * (log T₀)^{-c'} ≤ 1 / 20`
  have hlogT_ge : L_cut ≤ Real.log T₀ := by
    have hsq : Real.exp L_cut ≤ Real.sqrt X := by
      have h1 : Real.exp (2 * L_cut) ≤ X := (le_max_right _ _).trans hX
      have h2 := Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt (Real.exp (2 * L_cut)) = Real.exp L_cut := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rwa [h3] at h2
    have hlog := Real.log_le_log (Real.exp_pos _) (hsq.trans hT₀.1.1)
    rwa [Real.log_exp] at hlog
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
  -- Per-shell diagonal bound `|(1/T₀) ∫ W(t/T₀) ‖D_r(t)‖² dt - sharpShellDiagEnergy| ≤ C' (log T₀)^{-c'}`
  have hdiag_each : ∀ r : Fin R,
      |((1 / T₀) * ∫ t : ℝ, fejerWindowShifted (t / T₀) * ‖stackRShellVec ω T₀ r t‖ ^ 2) -
        sharpShellDiagEnergy| ≤ C' * (Real.log T₀) ^ (-c') := fun r => by
    have h := hEp hT₀ (hω r) (hω r)
    have hinner : shellInnerProd 1 2 (fun _ => 1) (ω r) (ω r) = Real.log 2 := by
      rw [shellInnerProd_sharp_eq, sub_self, abs_zero, sub_zero,
        max_eq_right (Real.log_nonneg (by norm_num))]
    rw [hinner] at h
    have hreal : (((1 / T₀) * ∫ t : ℝ, fejerWindowShifted (t / T₀) *
          ‖stackRShellVec ω T₀ r t‖ ^ 2 : ℝ) : ℂ) =
        (((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
          (fejerWindowShifted (t / T₀) : ℂ) *
            shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀ t *
            starRingEnd ℂ (shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀ t)) := by
      have hc_r : Continuous (stackRShellVec ω T₀ r) :=
        continuous_shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀
      have hint := integrable_fejer_weighted_real hT_pos (by fun_prop : Continuous (fun t => ‖stackRShellVec ω T₀ r t‖ ^ 2))
      have hint_eq : ((∫ t : ℝ, fejerWindowShifted (t / T₀) * ‖stackRShellVec ω T₀ r t‖ ^ 2 : ℝ) : ℂ) =
          ∫ t : ℝ, ((fejerWindowShifted (t / T₀) * ‖stackRShellVec ω T₀ r t‖ ^ 2 : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hint).symm
      rw [Complex.ofReal_mul, hint_eq]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [stackRShellVec]
      rw [Complex.ofReal_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hreal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    simpa only [sharpShellDiagEnergy] using h
  -- (1) Average over `R` shells
  have havg : |(1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀) - sharpShellDiagEnergy| ≤
      C' * (Real.log T₀) ^ (-c') := by
    have hrew : (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀) - sharpShellDiagEnergy =
        (1 / (R : ℝ)) * ∑ r : Fin R,
          (((1 / T₀) * ∫ t : ℝ, fejerWindowShifted (t / T₀) * ‖stackRShellVec ω T₀ r t‖ ^ 2) -
            sharpShellDiagEnergy) := by
      unfold stackREnergy
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hR_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / (R : ℝ))]
    calc (1 / (R : ℝ)) * |∑ r : Fin R, _|
        ≤ (1 / (R : ℝ)) * ∑ r : Fin R,
            |((1 / T₀) * ∫ t : ℝ, fejerWindowShifted (t / T₀) * ‖stackRShellVec ω T₀ r t‖ ^ 2) -
              sharpShellDiagEnergy| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (R : ℝ)) * ∑ _r : Fin R, (C' * (Real.log T₀) ^ (-c')) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hdiag_each r) (by positivity)
      _ = C' * (Real.log T₀) ^ (-c') := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hR_pos.ne']
  -- Numerical bounds `0.40 ≤ sharpShellDiagEnergy ≤ 0.44`
  have hEd_lo : (0.40 : ℝ) ≤ sharpShellDiagEnergy := by
    unfold sharpShellDiagEnergy
    have hpi_hi : Real.pi ^ 2 < 9.9 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have hfrac : (6 : ℝ) / 9.9 ≤ 6 / Real.pi ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpi_hi.le
    nlinarith [Real.log_two_gt_d9]
  have hEd_hi : sharpShellDiagEnergy ≤ 0.44 := by
    unfold sharpShellDiagEnergy
    have hpi_lo : 9.8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
    have hfrac : 6 / Real.pi ^ 2 ≤ (6 : ℝ) / 9.8 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hfrac_nn : 0 ≤ 6 / Real.pi ^ 2 := by positivity
    nlinarith only [hfrac, Real.log_two_lt_d9, hlog2_nn, hfrac_nn]
  have habs_20 := abs_le.mp (havg.trans herr_le)
  -- (3) Off-diagonal pairwise orthogonality
  have hoff : ∀ r s : Fin R, r ≠ s →
      ‖(((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
          (fejerWindowShifted (t / T₀) : ℂ) *
            stackRShellVec ω T₀ r t * starRingEnd ℂ (stackRShellVec ω T₀ s t))‖ ≤
        C' * (Real.log T₀) ^ (-c') := fun r s hne => by
    have h := hEp hT₀ (hω r) (hω s)
    have hzero : shellInnerProd 1 2 (fun _ => 1) (ω r) (ω s) = 0 := by
      rw [shellInnerProd_sharp_eq, max_eq_left (by linarith [hsep r s hne])]
    rw [hzero, mul_zero, Complex.ofReal_zero, sub_zero] at h
    exact h
  -- (2) Coherent-sum stacked norm by expanding `‖∑_r D_r‖²` via `hcov`
  have hcoh : |((1 / T₀) * ∫ t : ℝ,
        fejerWindowShifted (t / T₀) * ‖∑ r : Fin R, stackRShellVec ω T₀ r t‖ ^ 2) -
      (R : ℝ) * sharpShellDiagEnergy| ≤ C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c') := by
    let g : Fin R → Fin R → ℝ → ℂ := fun r s t =>
      (fejerWindowShifted (t / T₀) : ℂ) *
        stackRShellVec ω T₀ r t * starRingEnd ℂ (stackRShellVec ω T₀ s t)
    have hint_g : ∀ r s, Integrable (g r s) volume := fun r s => by
      have hcont : Continuous (fun t => stackRShellVec ω T₀ r t * starRingEnd ℂ (stackRShellVec ω T₀ s t)) :=
        (continuous_shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀).mul
          (Complex.continuous_conj.comp (continuous_shellPolyWeight 1 2 (fun _ => 1) (ω s) T₀))
      simpa only [g, mul_assoc] using integrable_fejer_weighted_complex hT_pos hcont
    have hcont_sum : Continuous (fun t => ∑ r : Fin R, stackRShellVec ω T₀ r t) := by
      have hc : ∀ r : Fin R, Continuous (stackRShellVec ω T₀ r) :=
        fun r => continuous_shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀
      fun_prop
    have hint_real := integrable_fejer_weighted_real hT_pos (by fun_prop : Continuous (fun t => ‖∑ r : Fin R, stackRShellVec ω T₀ r t‖ ^ 2))
    have hexp : (((1 / T₀) * ∫ t : ℝ,
          fejerWindowShifted (t / T₀) * ‖∑ r : Fin R, stackRShellVec ω T₀ r t‖ ^ 2 : ℝ) : ℂ) =
        ∑ r : Fin R, ∑ s : Fin R, (((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ, g r s t) := by
      have hint_eq : ((∫ t : ℝ, fejerWindowShifted (t / T₀) * ‖∑ r : Fin R, stackRShellVec ω T₀ r t‖ ^ 2 : ℝ) : ℂ) =
          ∫ t : ℝ, ((fejerWindowShifted (t / T₀) * ‖∑ r : Fin R, stackRShellVec ω T₀ r t‖ ^ 2 : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hint_real).symm
      rw [Complex.ofReal_mul, hint_eq]
      have hpt : (fun t : ℝ => ((fejerWindowShifted (t / T₀) *
            ‖∑ r : Fin R, stackRShellVec ω T₀ r t‖ ^ 2 : ℝ) : ℂ)) =
          fun t => ∑ r : Fin R, ∑ s : Fin R, g r s t := by
        ext t
        rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by dsimp only [g]; ring
      have hinner_int : ∀ r : Fin R, Integrable (fun t => ∑ s : Fin R, g r s t) volume :=
        fun r => (integral_finset_sum_complex Finset.univ (g r) fun s _ => hint_g r s).1
      rw [hpt, (integral_finset_sum_complex Finset.univ _ fun r _ => hinner_int r).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [(integral_finset_sum_complex Finset.univ (g r) fun s _ => hint_g r s).2, Finset.mul_sum]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hexp]
    have hrhs : (((R : ℝ) * sharpShellDiagEnergy : ℝ) : ℂ) =
        ∑ r : Fin R, ∑ s : Fin R,
          (((6 / Real.pi ^ 2) * shellInnerProd 1 2 (fun _ => 1) (ω r) (ω s) : ℝ) : ℂ) := by
      have hinner_sum : ∀ r : Fin R,
          ∑ s : Fin R, (((6 / Real.pi ^ 2) * shellInnerProd 1 2 (fun _ => 1) (ω r) (ω s) : ℝ) : ℂ) =
            ((sharpShellDiagEnergy : ℝ) : ℂ) := fun r => by
        rw [Finset.sum_eq_single r]
        · rw [shellInnerProd_sharp_eq, sub_self, abs_zero, sub_zero,
            max_eq_right (Real.log_nonneg (by norm_num))]; rfl
        · intro s _ hne
          rw [shellInnerProd_sharp_eq, max_eq_left (by linarith [hsep r s hne.symm]), mul_zero,
            Complex.ofReal_zero]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      simp_rw [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    rw [hrhs, ← Finset.sum_sub_distrib]
    calc ‖∑ r : Fin R, ((∑ s : Fin R, _) - (∑ s : Fin R, _))‖
        ≤ ∑ r : Fin R, ‖(∑ s : Fin R, _) - (∑ s : Fin R, _)‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin R, ∑ s : Fin R, ‖(((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ, g r s t) -
            (((6 / Real.pi ^ 2) * shellInnerProd 1 2 (fun _ => 1) (ω r) (ω s) : ℝ) : ℂ)‖ :=
          Finset.sum_le_sum fun r _ => by rw [← Finset.sum_sub_distrib]; exact norm_sum_le _ _
      _ ≤ ∑ _r : Fin R, ∑ _s : Fin R, (C' * (Real.log T₀) ^ (-c')) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hEp hT₀ (hω r) (hω s)
      _ = C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c') := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  exact ⟨havg, by linarith, by linarith, hcoh, hoff⟩

/-! ## 3. Exact `L²_W(ℂ^R)` Unit-Circle Lock & `ACUE~(N)` Parseval Residual Floor -/

/-- **General `L²_W(ℂ^R)` `697 O2` Unit-Circle Diagonal Annihilation Theorem
(`stackr_unit_circle_o2_diagonal_annihilation`):**
For any `R ≥ 1`, `T₀ > 0`, continuous stacked shell vector `D`, finite spike set `E`, continuous
basis vectors `v : ι → Fin R → ℝ → ℂ`, non-zero derivative values `zp : ι → ℂ`, and real `697 O2`
shifts `δ : ι → ℝ`:
let `Σ_p(δ) := ∑ γ ∈ E, ((1 - e^{-4π i δ γ}) / zp γ) • v γ`.
Writing the mode inner products as
`⟨D, v γ⟩ = (1 / zp γ) * stackREnergy T₀ (v γ) + off₁ γ`,
the unit-circle identity `‖z(δ)‖² - 2 Re z(δ) = 0` annihilates EVERY diagonal spike term identically
across all `R` shells, yielding the exact residual identity:
```
stackREnergy T₀ (D - Σ_p(δ)) =
  stackREnergy T₀ D
  + (∑ γ₁ ∈ E, ∑ γ₂ ∈ E.erase γ₁,
      ((1 - e^{-4π i δ γ₁}) / zp γ₁) * conj ((1 - e^{-4π i δ γ₂}) / zp γ₂) * ⟨v γ₁, v γ₂⟩).re
  - 2 * (∑ γ ∈ E, conj ((1 - e^{-4π i δ γ}) / zp γ) * off₁ γ).re.
``` -/
theorem stackr_unit_circle_o2_diagonal_annihilation {ι : Type*} {R : ℕ} {T₀ : ℝ} (hT : 0 < T₀)
    (E : Finset ι) (D : Fin R → ℝ → ℂ) (v : ι → Fin R → ℝ → ℂ)
    (zp : ι → ℂ) (δ : ι → ℝ)
    (hD : ∀ r, Continuous (D r)) (hv : ∀ γ ∈ E, ∀ r, Continuous (v γ r)) :
    let c : ι → ℂ := fun γ => o2UnitCircleMult (δ γ) / zp γ
    let S_p : Fin R → ℝ → ℂ := fun r t => ∑ γ ∈ E, c γ * v γ r t
    let off₁ : ι → ℂ := fun γ => stackRInner T₀ D (v γ) - (1 / zp γ) * (stackREnergy T₀ (v γ) : ℂ)
    stackREnergy T₀ (fun r t => D r t - S_p r t) =
      stackREnergy T₀ D +
        (∑ γ₁ ∈ E, ∑ γ₂ ∈ E.erase γ₁, c γ₁ * starRingEnd ℂ (c γ₂) * stackRInner T₀ (v γ₁) (v γ₂)).re -
        2 * (∑ γ ∈ E, starRingEnd ℂ (c γ) * off₁ γ).re := by
  intro c S_p off₁
  have hS_p : ∀ r, Continuous (S_p r) := fun r => by
    have h : ∀ γ ∈ E, Continuous (fun t => c γ * v γ r t) := fun γ hγ => continuous_const.mul (hv γ hγ r)
    clear hD; induction E using Finset.induction_on with
    | empty => simp [S_p, continuous_const]
    | @insert a s' ha ih =>
        have hrew : (fun t => ∑ γ ∈ insert a s', c γ * v γ r t) =
            fun t => c a * v a r t + ∑ γ ∈ s', c γ * v γ r t := by ext t; exact Finset.sum_insert ha
        dsimp only [S_p]; rw [hrew]
        exact (h a (Finset.mem_insert_self a s')).add (ih (fun γ hγ => hv γ (Finset.mem_insert_of_mem hγ))
          (fun γ hγ => h γ (Finset.mem_insert_of_mem hγ)))
  have hneg : ∀ r, Continuous (fun t => -S_p r t) := fun r => (hS_p r).neg
  have hdiff : ∀ r, Continuous (fun t => D r t - S_p r t) := fun r => (hD r).sub (hS_p r)
  -- Step 1: Expand `stackREnergy T₀ (D - S_p)` via `stackRInner`
  have hexp_C : ((stackREnergy T₀ (fun r t => D r t - S_p r t) : ℝ) : ℂ) =
      ((stackREnergy T₀ D : ℝ) : ℂ) - stackRInner T₀ S_p D - stackRInner T₀ D S_p +
        ((stackREnergy T₀ S_p : ℝ) : ℂ) := by
    rw [stackREnergy_ofReal_eq_inner hT hdiff, stackREnergy_ofReal_eq_inner hT hD,
      stackREnergy_ofReal_eq_inner hT hS_p]
    have hadd_cont : ∀ r, Continuous (fun t => D r t + -S_p r t) := fun r => (hD r).add (hneg r)
    have hsub : (fun r t => D r t - S_p r t) = fun r t => D r t + (-S_p r t) := by ext r t; ring
    rw [hsub, stackRInner_add_left hT hD hneg hadd_cont]
    have hneg_l : ∀ g : Fin R → ℝ → ℂ, stackRInner T₀ (fun r t => -S_p r t) g = -stackRInner T₀ S_p g :=
      fun g => by simpa using stackRInner_smul_left T₀ (-1) S_p g
    rw [hneg_l]
    have hright : ∀ f : Fin R → ℝ → ℂ, (∀ r, Continuous (f r)) →
        stackRInner T₀ f (fun r t => D r t + (-S_p r t)) = stackRInner T₀ f D - stackRInner T₀ f S_p := by
      intro f hf
      have h1 := congrArg (starRingEnd ℂ) (stackRInner_add_left hT hD hneg hf)
      rw [stackRInner_conj_symm, map_add, stackRInner_conj_symm, hneg_l, map_neg,
        stackRInner_conj_symm] at h1
      simpa [sub_eq_add_neg] using h1
    rw [hright D hD, hright S_p hS_p]
    ring
  have hreal_exp : stackREnergy T₀ (fun r t => D r t - S_p r t) =
      stackREnergy T₀ D - 2 * (stackRInner T₀ D S_p).re + stackREnergy T₀ S_p := by
    have hre := congrArg Complex.re hexp_C
    have hconj : (stackRInner T₀ S_p D).re = (stackRInner T₀ D S_p).re := by
      rw [← stackRInner_conj_symm T₀ D S_p, Complex.conj_re]
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at hre
    linarith
  -- Step 2: Expand `stackRInner T₀ D S_p` and `stackREnergy T₀ S_p` over `E`
  have hcross : stackRInner T₀ D S_p = ∑ γ ∈ E, starRingEnd ℂ (c γ) * stackRInner T₀ D (v γ) := by
    have h1 := congrArg (starRingEnd ℂ)
      (stackRInner_finset_sum_left hT E (fun γ r t => c γ * v γ r t) D
        (fun γ hγ r => continuous_const.mul (hv γ hγ r)) hD)
    rw [stackRInner_conj_symm, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [stackRInner_smul_left, map_mul, stackRInner_conj_symm]
  have hquad_C : ((stackREnergy T₀ S_p : ℝ) : ℂ) =
      ∑ γ₁ ∈ E, ∑ γ₂ ∈ E, c γ₁ * starRingEnd ℂ (c γ₂) * stackRInner T₀ (v γ₁) (v γ₂) := by
    rw [stackREnergy_ofReal_eq_inner hT hS_p,
      stackRInner_finset_sum_left hT E (fun γ r t => c γ * v γ r t) S_p
        (fun γ hγ r => continuous_const.mul (hv γ hγ r)) hS_p]
    refine Finset.sum_congr rfl fun γ₁ hγ₁ => ?_
    rw [stackRInner_smul_left]
    have hr : stackRInner T₀ (v γ₁) S_p = ∑ γ₂ ∈ E, starRingEnd ℂ (c γ₂) * stackRInner T₀ (v γ₁) (v γ₂) := by
      have h1 := congrArg (starRingEnd ℂ)
        (stackRInner_finset_sum_left hT E (fun γ r t => c γ * v γ r t) (v γ₁)
          (fun γ hγ r => continuous_const.mul (hv γ hγ r)) (hv γ₁ hγ₁))
      rw [stackRInner_conj_symm, map_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun γ₂ _ => ?_
      rw [stackRInner_smul_left, map_mul, stackRInner_conj_symm]
    rw [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ₂ _ => by ring
  -- Step 3: Split `hquad_C` into diagonal (`γ₁ = γ₂`) + off-diagonal (`γ₂ ∈ E.erase γ₁`)
  have hquad_split : stackREnergy T₀ S_p =
      (∑ γ ∈ E, ‖c γ‖ ^ 2 * stackREnergy T₀ (v γ)) +
      (∑ γ₁ ∈ E, ∑ γ₂ ∈ E.erase γ₁, c γ₁ * starRingEnd ℂ (c γ₂) * stackRInner T₀ (v γ₁) (v γ₂)).re := by
    have hre := congrArg Complex.re hquad_C
    rw [Complex.ofReal_re] at hre
    rw [hre]
    have hsplit_C : ∑ γ₁ ∈ E, ∑ γ₂ ∈ E, c γ₁ * starRingEnd ℂ (c γ₂) * stackRInner T₀ (v γ₁) (v γ₂) =
        (∑ γ ∈ E, c γ * starRingEnd ℂ (c γ) * stackRInner T₀ (v γ) (v γ)) +
        (∑ γ₁ ∈ E, ∑ γ₂ ∈ E.erase γ₁, c γ₁ * starRingEnd ℂ (c γ₂) * stackRInner T₀ (v γ₁) (v γ₂)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ₁ hγ₁ => (Finset.add_sum_erase E _ hγ₁).symm
    rw [hsplit_C, Complex.add_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [← stackREnergy_ofReal_eq_inner hT (hv γ hγ), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Step 4: Split `hcross` into diagonal + `off₁`
  have hcross_split : (stackRInner T₀ D S_p).re =
      (∑ γ ∈ E, (starRingEnd ℂ (c γ) * (1 / zp γ)).re * stackREnergy T₀ (v γ)) +
      (∑ γ ∈ E, starRingEnd ℂ (c γ) * off₁ γ).re := by
    have hsum : stackRInner T₀ D S_p =
        (∑ γ ∈ E, starRingEnd ℂ (c γ) * ((1 / zp γ) * (stackREnergy T₀ (v γ) : ℂ))) +
        (∑ γ ∈ E, starRingEnd ℂ (c γ) * off₁ γ) := by
      rw [hcross, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      dsimp only [off₁]; ring
    rw [hsum, Complex.add_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← mul_assoc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  -- Step 5: Unit-circle cancellation kills EVERY diagonal term `γ ∈ E` identically!
  have hdiag_zero : ∀ γ ∈ E,
      ‖c γ‖ ^ 2 * stackREnergy T₀ (v γ) -
        2 * ((starRingEnd ℂ (c γ) * (1 / zp γ)).re * stackREnergy T₀ (v γ)) = 0 := by
    intro γ _
    by_cases hzp : zp γ = 0
    · simp [c, hzp]
    · have hnorm_c : ‖c γ‖ ^ 2 = ‖o2UnitCircleMult (δ γ)‖ ^ 2 / ‖zp γ‖ ^ 2 := by
        dsimp only [c]; rw [norm_div, div_pow]
      have hre_prod : (starRingEnd ℂ (c γ) * (1 / zp γ)).re =
          (o2UnitCircleMult (δ γ)).re / ‖zp γ‖ ^ 2 := by
        dsimp only [c]
        have hrew : starRingEnd ℂ (o2UnitCircleMult (δ γ) / zp γ) * (1 / zp γ) =
            starRingEnd ℂ (o2UnitCircleMult (δ γ)) / (((‖zp γ‖ ^ 2 : ℝ) : ℂ)) := by
          rw [map_div₀, div_mul_div_comm, mul_one, Complex.conj_mul', Complex.ofReal_pow]
        rw [hrew, Complex.div_ofReal_re, Complex.conj_re]
      rw [hnorm_c, hre_prod]
      have huc := o2UnitCircleMult_diag_cancel (δ γ)
      have hfac : ‖o2UnitCircleMult (δ γ)‖ ^ 2 / ‖zp γ‖ ^ 2 * stackREnergy T₀ (v γ) -
          2 * ((o2UnitCircleMult (δ γ)).re / ‖zp γ‖ ^ 2 * stackREnergy T₀ (v γ)) =
          (‖o2UnitCircleMult (δ γ)‖ ^ 2 - 2 * (o2UnitCircleMult (δ γ)).re) *
            (stackREnergy T₀ (v γ) / ‖zp γ‖ ^ 2) := by ring
      rw [hfac, huc, zero_mul]
  have hdiag_sum_zero :
      (∑ γ ∈ E, ‖c γ‖ ^ 2 * stackREnergy T₀ (v γ)) -
        2 * (∑ γ ∈ E, (starRingEnd ℂ (c γ) * (1 / zp γ)).re * stackREnergy T₀ (v γ)) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero hdiag_zero
  rw [hreal_exp, hcross_split, hquad_split]
  linarith

/-- **Exact Finite-`N` `ACUE~(N)` Multi-Shell Parseval Unit-Circle Floor
(`acue_stackr_unit_circle_residual_floor`):**
On the `N`-mode orthonormal Fourier stack over `N`-th roots of unity `ρ_k = e^{2π i k / N}`
(`Z(z) = z^N - 1`, `Z'(ρ_k) = N ρ_k^{N-1}`, stacked modes `v_k^{(m)} = e^{i m θ_k}`, `m ∈ Fin N`):
1. The `N × N` Fourier-stack Gram matrix is exactly orthogonal:
   `∑_{m : Fin N} e^{i m (θ_k - θ_0)} = N · δ_{k, 0}`;
2. The unconstrained projection coefficient on mode `0` recovers `a_0^{true} = 1 / N` identically
   (`0` residual);
3. For EVERY real `697 O2` shift `δ ∈ ℝ`, the unit-circle-constrained coefficient
   `a_0(δ) = (1 - e^{-4π i δ}) / N` yields exact mode-`0` residual ratio `= 1`. -/
theorem acue_stackr_unit_circle_residual_floor {N : ℕ} (hN : 1 ≤ N) (δ : ℝ) :
    let θ : Fin N → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (N : ℝ)
    let aTrue : Fin N → ℂ := fun k => (1 : ℂ) / ((N : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I) ^ (N - 1))
    let gram0 : Fin N → ℂ := fun k => ∑ m : Fin N, Complex.exp (((m : ℝ) * θ k : ℝ) * Complex.I)
    let aOpt0 : ℂ := (∑ k : Fin N, aTrue k * gram0 k) / (N : ℂ)
    let aCirc0 : ℂ := o2UnitCircleMult δ / (N : ℂ)
    (∀ k : Fin N, gram0 k = if k.1 = 0 then (N : ℂ) else 0) ∧
    aOpt0 = (1 : ℂ) / (N : ℂ) ∧
    (‖aTrue ⟨0, hN⟩ - aCirc0‖ ^ 2) / (‖aTrue ⟨0, hN⟩‖ ^ 2) = 1 := by
  intro θ aTrue gram0 aOpt0 aCirc0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_neC : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hgram : ∀ k : Fin N, gram0 k = if k.1 = 0 then (N : ℂ) else 0 := by
    intro k
    dsimp only [gram0]
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceIte]
      have hθ0 : θ k = 0 := by dsimp only [θ]; rw [hk]; simp
      simp [hθ0]
    · simp only [hk, ↓reduceIte]
      set ω : ℂ := Complex.exp ((θ k : ℂ) * Complex.I)
      have hω_pow : ∀ m : ℕ, Complex.exp (((m : ℝ) * θ k : ℝ) * Complex.I) = ω ^ m := fun m => by
        dsimp only [ω]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      have hsum_eq : ∑ m : Fin N, Complex.exp (((m : ℝ) * θ k : ℝ) * Complex.I) =
          ∑ m ∈ Finset.range N, ω ^ m := by
        rw [← Fin.sum_univ_eq_sum_range (fun m => ω ^ m)]
        exact Finset.sum_congr rfl fun m _ => hω_pow m.1
      rw [hsum_eq]
      have hωN : ω ^ N = 1 := by
        rw [← hω_pow N]
        have harg : ((((N : ℝ) * θ k : ℝ) : ℂ) * Complex.I) = (k.1 : ℕ) * (2 * Real.pi * Complex.I) := by
          dsimp only [θ]; push_cast; field_simp [hN_neC]
        rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      have hω_ne1 : ω ≠ 1 := by
        intro h1
        have harg_mem := Complex.exp_eq_one_iff.mp h1
        rcases harg_mem with ⟨n, hn⟩
        have him := congrArg Complex.im hn
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero, Complex.intCast_im,
          zero_mul, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
        have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
        have hdiv : (k.1 : ℝ) / (N : ℝ) = (n : ℝ) := by
          dsimp only [θ] at him
          have h1 : 2 * Real.pi * ((k.1 : ℝ) / (N : ℝ)) = 2 * Real.pi * (k.1 : ℝ) / (N : ℝ) := by ring
          have : 2 * Real.pi * ((k.1 : ℝ) / (N : ℝ)) = 2 * Real.pi * (n : ℝ) := by linarith
          exact mul_left_cancel₀ h2pi_ne this
        have hlt1 : (k.1 : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast k.2)
        have hgt0 : 0 < (k.1 : ℝ) / (N : ℝ) := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hN_pos
        have hn_pos : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
        have hn_lt1 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
        omega
      have hgeom := mul_geom_sum ω N
      rw [hωN, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne1)
  have hzero_val : aTrue ⟨0, hN⟩ = (1 : ℂ) / (N : ℂ) := by
    dsimp only [aTrue, θ]; simp
  have haOpt : aOpt0 = (1 : ℂ) / (N : ℂ) := by
    dsimp only [aOpt0]
    rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
    · rw [hgram ⟨0, hN⟩]; simp only [↓reduceIte, hzero_val]; field_simp [hN_neC]
    · intro k _ hne
      have hk0 : k.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
      rw [hgram k]; simp only [hk0, ↓reduceIte, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hresid : (‖aTrue ⟨0, hN⟩ - aCirc0‖ ^ 2) / (‖aTrue ⟨0, hN⟩‖ ^ 2) = 1 := by
    rw [hzero_val]
    dsimp only [aCirc0, o2UnitCircleMult]
    have hsub : (1 : ℂ) / (N : ℂ) - (1 - Complex.exp ((-(4 * Real.pi * δ) : ℝ) * Complex.I)) / (N : ℂ) =
        Complex.exp ((-(4 * Real.pi * δ) : ℝ) * Complex.I) / (N : ℂ) := by ring
    rw [hsub, norm_div, Complex.norm_exp_ofReal_mul_I, norm_div, norm_one]
    have hnormN : ‖(N : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hN_neC
    field_simp [hnormN]
  exact ⟨hgram, haOpt, hresid⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `ACUE~(6)` 6-mode Fourier-stack Parseval unit-circle floor at `δ = 1/8`
and unconditional `TT25` multi-shell `Stack-R` asymptotic existence. -/
example :
    (‖((1 : ℂ) / (6 : ℂ)) - o2UnitCircleMult (1 / 8) / (6 : ℂ)‖ ^ 2) /
        (‖((1 : ℂ) / (6 : ℂ))‖ ^ 2) = 1 ∧
    (∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {R : ℕ} {ω : Fin R → ℝ}, 1 ≤ R →
              (∀ r : Fin R, ω r ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X))) →
              (∀ r s : Fin R, r ≠ s → Real.log 2 ≤ |ω r - ω s|) →
                (1 / 3 : ℝ) ≤ (1 / (R : ℝ)) * stackREnergy T₀ (stackRShellVec ω T₀)) := by
  have hac := acue_stackr_unit_circle_residual_floor (N := 6) (by decide) (1 / 8)
  have h1 : (‖((1 : ℂ) / (6 : ℂ)) - o2UnitCircleMult (1 / 8) / (6 : ℂ)‖ ^ 2) /
      (‖((1 : ℂ) / (6 : ℂ))‖ ^ 2) = 1 := by
    simpa using hac.2.2
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, hmain⟩ := tt25_stackr_multi_shell_energy_asymptotic
  refine ⟨h1, β, c', C', X₀, hβ, hc', hC', hX₀, fun hX => ?_⟩
  obtain ⟨E, hEm, hEs, hEd, hEp⟩ := hmain hX
  exact ⟨E, hEm, hEs, hEd, fun {T₀} hT₀ {R} {ω} hR hω hsep => (hEp hT₀ hR hω hsep).2.1⟩

end BallotBessel.MultiShell
