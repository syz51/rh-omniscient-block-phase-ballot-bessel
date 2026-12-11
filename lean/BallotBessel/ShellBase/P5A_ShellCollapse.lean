/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P5A3_BulkBounds

/-!
# Pure-Mathlib Formalization — Part 5A: Theorem 2(1) Cauchy–Pompeiu `∂̄` Shell Collapse

Assembles the complete pure-Mathlib proof of Theorem 2(1) (`cauchy_pompeiu_shell_upper_bound`),
completely discharging `the sharp-cutoff Cauchy-Pompeiu bound` (zero `sorry`, zero custom axioms):

Given `δ_gap ∈ (0, 1/2]`, there exist `C_cp > 0` and `T_cp ≥ exp 48` such that whenever `c₀ ≥ 2`,
`T₀ ≥ max T_cp (2π c₀)²`, `RiemannHypothesis`, `HardGap δ_gap (5/8 * T₀)`,
`HardGap δ_gap (5/4 * T₀)`, and `PhaseInterpolantOn (5/8 * T₀) (5/2 * T₀) M_sl θ`, we have:
```
shellEnergyUnweighted c₀ T₀ ≤
  C_cp * (c₀ ^ (-(1/2 : ℝ)) + M_sl ^ 2 / Real.log c₀) +
  C_cp * (c₀ ^ 2 + M_sl ^ 2 + 1) / Real.log T₀.
```
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators Topology
open Real Complex MeasureTheory Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-- Monotonicity of `PhaseInterpolantOn` under subinterval restriction. -/
lemma phaseInterpolantOn_mono {T₁ T₂ T₁' T₂' M_sl : ℝ} {θ : ℝ → ℝ}
    (h1 : T₁ ≤ T₁') (h2 : T₂' ≤ T₂) (hP : PhaseInterpolantOn T₁ T₂ M_sl θ) :
    PhaseInterpolantOn T₁' T₂' M_sl θ :=
  ⟨hP.1,
   hP.2.1.mono fun _ hu => ⟨h1.trans hu.1, hu.2.trans h2⟩,
   fun γ hγ hζ => hP.2.2.1 γ ⟨h1.trans hγ.1, hγ.2.trans h2⟩ hζ,
   fun a b ha hab hb hfree => hP.2.2.2 a b (h1.trans ha) hab (hb.trans h2) hfree⟩

/-- 3-term Cauchy–Schwarz norm-squared inequality in `ℂ`. -/
private lemma norm_add_three_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)) 2).trans
    (by nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)])

/-- 9-term Cauchy–Schwarz norm-squared inequality in `ℂ`. -/
private lemma norm_add_nine_sq_le (z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ : ℂ) :
    ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆ + z₇ + z₈ + z₉‖ ^ 2 ≤
      9 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2 + ‖z₅‖ ^ 2 + ‖z₆‖ ^ 2 + ‖z₇‖ ^ 2 + ‖z₈‖ ^ 2 + ‖z₉‖ ^ 2) := by
  rw [show z₁ + z₂ + z₃ + z₄ + z₅ + z₆ + z₇ + z₈ + z₉ = (z₁ + z₂ + z₃) + (z₄ + z₅ + z₆) + (z₇ + z₈ + z₉) by ring]
  linarith [norm_add_three_sq_le (z₁ + z₂ + z₃) (z₄ + z₅ + z₆) (z₇ + z₈ + z₉),
    norm_add_three_sq_le z₁ z₂ z₃, norm_add_three_sq_le z₄ z₅ z₆, norm_add_three_sq_le z₇ z₈ z₉]

/-- Elementary Taylor-tail bounds for `T₀ ≥ exp 48`:
`T₀ ^ (-(3/8)) ≤ 1 / log T₀` and `(1 + log T₀)² / T₀ ≤ 1 / log T₀`. -/
private lemma rpow_neg_le_inv_log_of_exp48 {T₀ : ℝ} (hT₀ : Real.exp 48 ≤ T₀) :
    T₀ ^ (-(3 / 8 : ℝ)) ≤ 1 / Real.log T₀ ∧
    (1 + Real.log T₀) ^ 2 / T₀ ≤ 1 / Real.log T₀ := by
  have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos 48) hT₀
  have hlog_ge : 48 ≤ Real.log T₀ := by
    rw [← Real.log_exp 48]; exact Real.log_le_log (Real.exp_pos 48) hT₀
  have hlog_pos : 0 < Real.log T₀ := by linarith
  set x : ℝ := Real.log T₀
  have hx_eq : Real.exp x = T₀ := Real.exp_log hT_pos
  constructor
  · -- `x ≤ exp ((3/8) x) = T₀ ^ (3/8)` since `exp y ≥ y² / 2` for `y = (3/8) x ≥ 18`
    have hy : x ≤ T₀ ^ (3 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hT_pos]
      have h2 := Real.pow_div_factorial_le_exp ((3 / 8 : ℝ) * x) (by positivity) 2
      have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hfac] at h2
      have hpoly : x ≤ ((3 / 8 : ℝ) * x) ^ 2 / 2 := by nlinarith
      exact hpoly.trans (by simpa [mul_comm] using h2)
    rw [Real.rpow_neg hT_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le hlog_pos hy
  · -- `x * (1 + x)² ≤ x⁴ / 24 ≤ exp x = T₀` for `x ≥ 48`
    have h4 := Real.pow_div_factorial_le_exp x hlog_pos.le 4
    have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
    rw [hfac, hx_eq] at h4
    have hpoly : x * (1 + x) ^ 2 ≤ x ^ 4 / 24 := by
      have h1 : (1 + x) ^ 2 ≤ 2 * x ^ 2 := by nlinarith
      have h2 : 2 * x ≤ x ^ 2 / 24 := by nlinarith
      have h3 : x * (1 + x) ^ 2 ≤ x * (2 * x ^ 2) := mul_le_mul_of_nonneg_left h1 hlog_pos.le
      have h4' : x * (2 * x ^ 2) ≤ x ^ 4 / 24 := by
        have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
        linarith [show x ^ 2 * (2 * x) = x * (2 * x ^ 2) by ring,
                  show x ^ 2 * (x ^ 2 / 24) = x ^ 4 / 24 by ring]
      exact h3.trans h4'
    rw [div_le_div_iff₀ hT_pos hlog_pos]
    nlinarith

/-- Continuity of `t ↦ shellPoly X₁ X₂ t` (finite sum of continuous exponentials). -/
private lemma continuous_shellPoly (X₁ X₂ : ℝ) : Continuous (shellPoly X₁ X₂) := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ), (∀ n ∈ s, Continuous (f n)) →
      Continuous (fun t => ∑ n ∈ s, f n t) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add (ih fun n hn => hf n (Finset.mem_insert_of_mem hn))
  unfold shellPoly
  refine hsum _ _ fun n _ => ?_
  by_cases hn : n = 0
  · subst hn
    refine (continuous_const (y := (0 : ℂ))).congr fun t => ?_
    simp
  · have hrew : (fun t : ℝ => (ArithmeticFunction.moebius n : ℂ) *
        (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
        fun t : ℝ => (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.log (n : ℂ) * (-(Complex.I * (t : ℂ)))) := by
      ext t; rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
    rw [hrew]; fun_prop

/-- Continuity of `t ↦ ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t (σ + i u)` for continuous `h` on `[T₁, T₂]`. -/
private lemma continuous_vert_psiSharp {X₁ X₂ T₁ T₂ σ : ℝ} (hT : T₁ ≤ T₂)
    {h : ℝ → ℂ} (hh : ContinuousOn h (Set.Icc T₁ T₂)) :
    Continuous (fun t : ℝ => ∫ u in T₁..T₂, h u * psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hMh_nn : 0 ≤ Mh := le_trans (norm_nonneg _) (hMh T₁ ⟨le_rfl, hT⟩)
  set Mψ : ℝ := max (Real.exp ((σ - 1 / 2) * Real.log X₁)) (Real.exp ((σ - 1 / 2) * Real.log X₂)) *
    |Real.log X₂ - Real.log X₁|
  have hψ_bd : ∀ t u : ℝ, ‖psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ Mψ := fun t u => by
    unfold psiSharp
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Complex.norm_exp,
        show (((σ : ℂ) + (u : ℂ) * Complex.I - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)).re =
          (σ - 1 / 2) * x by simp]
    have hmem : x ∈ Set.uIcc (Real.log X₁) (Real.log X₂) := Set.uIoc_subset_uIcc hx
    rcases le_total (Real.log X₁) (Real.log X₂) with hle | hle
    · rw [Set.uIcc_of_le hle] at hmem
      by_cases hσ : 0 ≤ σ - 1 / 2
      · exact (Real.exp_le_exp.mpr (by nlinarith [hmem.2])).trans (le_max_right _ _)
      · push Not at hσ
        exact (Real.exp_le_exp.mpr (by nlinarith [hmem.1])).trans (le_max_left _ _)
    · rw [Set.uIcc_of_ge hle] at hmem
      by_cases hσ : 0 ≤ σ - 1 / 2
      · exact (Real.exp_le_exp.mpr (by nlinarith [hmem.2])).trans (le_max_left _ _)
      · push Not at hσ
        exact (Real.exp_le_exp.mpr (by nlinarith [hmem.1])).trans (le_max_right _ _)
  have hψ_cont : ∀ s : ℂ, Continuous (fun t : ℝ => psiSharp X₁ X₂ t s) := fun s => by
    unfold psiSharp
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun x => Real.exp ((s.re - 1 / 2) * x))
      (fun t => (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun x _ => by
        rw [Complex.norm_exp, show ((s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)).re = (s.re - 1 / 2) * x by simp])
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      (Eventually.of_forall fun x _ => by fun_prop)
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => Mh * Mψ)
    (fun t => ((hh.mul ((differentiable_psiSharp X₁ X₂ t).continuous.continuousOn.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (Set.mapsTo_univ _ _))).mono
      (by rw [Set.uIoc_of_le hT]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
    (fun t => Eventually.of_forall fun u hu => by
      rw [Set.uIoc_of_le hT] at hu
      rw [norm_mul]
      exact mul_le_mul (hMh u (Set.Ioc_subset_Icc_self hu)) (hψ_bd t u) (norm_nonneg _) hMh_nn)
    intervalIntegrable_const
    (Eventually.of_forall fun u _ => continuous_const.mul (hψ_cont _))

set_option maxHeartbeats 3200000 in
/-- **Theorem 2(1) — Unconditional Pure-Mathlib Cauchy–Pompeiu `∂̄` Shell Energy Upper Bound:**
Completely discharges `the sharp-cutoff Cauchy-Pompeiu bound` (zero `sorry`, zero custom axioms). -/
theorem cauchy_pompeiu_shell_upper_bound {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_cp T_cp : ℝ, 0 < C_cp ∧ Real.exp 48 ≤ T_cp ∧
      ∀ {c₀ T₀ M_sl : ℝ} {θ : ℝ → ℝ},
        2 ≤ c₀ → T_cp ≤ T₀ → (2 * Real.pi * c₀) ^ 2 ≤ T₀ →
        RiemannHypothesis →
        HardGap δ_gap (5 / 8 * T₀) →
        HardGap δ_gap (5 / 4 * T₀) →
        PhaseInterpolantOn (5 / 8 * T₀) (5 / 2 * T₀) M_sl θ →
        shellEnergyUnweighted c₀ T₀ ≤
          C_cp * (c₀ ^ (-(1 / 2 : ℝ)) + M_sl ^ 2 / Real.log c₀) +
          C_cp * (c₀ ^ 2 + M_sl ^ 2 + 1) / Real.log T₀ := by
  obtain ⟨C_ext, T_ext, hC_ext, hText10, hI_ext_all⟩ := submicroscopic_I_neg_extended hδ0 hδ_half
  obtain ⟨T_cap, hTcap10, hCap_all⟩ := pointwise_inv_zeta_E_gap_all_strip hδ0 hδ_half
  set T_cp : ℝ := max (Real.exp 48) (max (2 * T_ext) (2 * T_cap))
  set C_cp : ℝ := 9 * (10 ^ 10 + 10 ^ 6 * Real.pi ^ 2 * Real.exp 18 * (C_ext + 1))
  refine ⟨C_cp, T_cp, by positivity, le_max_left _ _,
    fun {c₀ T₀ M_sl θ} hc₀ hT₀ hT_c₀ hRH hHG₁ hHG₂ hP_full => ?_⟩
  have hT48 : Real.exp 48 ≤ T₀ := (le_max_left _ _).trans hT₀
  have hT_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos 48) hT48
  have hT32 : 32 ≤ T₀ := by
    have : (32 : ℝ) ≤ Real.exp 48 := by linarith [Real.add_one_le_exp (48 : ℝ)]
    linarith
  have hT1_ext : T_ext ≤ 5 / 8 * T₀ := by
    have : 2 * T_ext ≤ T₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hT₀)
    have : 0 < T_ext := lt_of_lt_of_le (Real.exp_pos 10) hText10
    linarith
  have hT1_cap : T_cap ≤ 5 / 8 * T₀ := by
    have : 2 * T_cap ≤ T₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hT₀)
    have : 0 < T_cap := lt_of_lt_of_le (Real.exp_pos 10) hTcap10
    linarith
  have hT1_e10 : Real.exp 10 ≤ 5 / 8 * T₀ := hText10.trans hT1_ext
  -- Step 1: Pick good `E_gap` cap heights `T₁ ∈ [5/8 T₀, 3/4 T₀]` and `T₂ ∈ [9/4 T₀, 5/2 T₀]`!
  obtain ⟨T₁, ⟨hT₁_lo, hT₁_hi⟩, hT₁_E⟩ :=
    exists_mem_E_gap_in_subinterval hδ0 hδ_half (T := 5 / 8 * T₀) (a := 5 / 8 * T₀) (b := 3 / 4 * T₀)
      hT1_e10 hRH hHG₁ le_rfl (by linarith) (by linarith)
  obtain ⟨T₂, ⟨hT₂_lo, hT₂_hi⟩, hT₂_E⟩ :=
    exists_mem_E_gap_in_subinterval hδ0 hδ_half (T := 5 / 4 * T₀) (a := 9 / 4 * T₀) (b := 5 / 2 * T₀)
      (by linarith) hRH hHG₂ (by linarith) (by linarith) (by linarith)
  have hT₁₂ : T₁ ≤ T₂ := by linarith
  have h12 : 12 ≤ T₁ := by linarith
  have hP : PhaseInterpolantOn T₁ T₂ M_sl θ := phaseInterpolantOn_mono hT₁_lo hT₂_hi hP_full
  have hsimp : SimpleZerosOn T₁ T₂ := fun γ hγ hζ =>
    hHG₂.2.2.2.1 γ (by linarith [hγ.1]) (by linarith [hγ.2]) (by simpa [sline] using hζ)
  set X₁ : ℝ := c₀ * T₀ / (2 * Real.pi)
  have hX₁_ge2 : 2 ≤ X₁ := by
    dsimp only [X₁]; rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_four]
  have hX₁_pos : 0 < X₁ := by linarith
  have hI_ext : ∀ α : ℝ, 0 < α → α ≤ 3 / 4 →
      I_neg 1 α (5 / 8 * T₀) ≤ C_ext / α ∧ I_neg 1 α (5 / 4 * T₀) ≤ C_ext / α := fun α hα0 hα34 =>
    ⟨hI_ext_all (5 / 8 * T₀) α hT1_ext hRH hHG₁ hα0 hα34,
     hI_ext_all (5 / 4 * T₀) α (by linarith) hRH hHG₂ hα0 hα34⟩
  -- Step 2: Pointwise bounds on Perron error (`B_err`) and horizontal caps (`B_cap`)
  set B_err : ℝ := 11000 * (X₁ ^ (3 / 4 : ℝ) / T₀ + (1 + Real.log T₀) / Real.sqrt X₁)
  set B_cap : ℝ := (1 / (2 * Real.pi)) * (40 * Real.exp 8 * c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(3 / 16 : ℝ)))
  have hBerr_nn : 0 ≤ B_err := by
    have : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith); positivity
  have hBcap_nn : 0 ≤ B_cap := by positivity
  have hcap_bd : ∀ (u t η : ℝ), (u = T₁ ∨ u = T₂) → T₀ ≤ t → t ≤ 2 * T₀ → 0 < η → η < 1 / 8 →
      ‖(Complex.I / (2 * Real.pi)) *
        ((∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) +
         (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)))‖ ≤
      B_cap := by
    intro u t η hu ht₁ ht₂ hη0 hη8
    have hu_lo : 5 / 8 * T₀ ≤ u := by rcases hu with rfl | rfl <;> linarith
    have hu_hi : u ≤ 5 / 2 * T₀ := by rcases hu with rfl | rfl <;> linarith
    have hdist : T₀ / 4 ≤ |u - t| := by
      rcases hu with rfl | rfl
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hζ_u : ∀ α : ℝ, 0 ≤ α → α ≤ 3 / 4 →
        ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤ (5 / 4 * T₀) ^ (1 / 16 : ℝ) := by
      intro α hα0 hα34
      rcases hu with rfl | rfl
      · exact (hCap_all hT1_cap hRH hHG₁ hT₁_E hα0 hα34).trans
          (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
      · exact hCap_all (by linarith) hRH hHG₂ hT₂_E hα0 hα34
    set M_pt : ℝ := 40 * Real.exp 8 * c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(3 / 16 : ℝ))
    have hpt : ∀ σ ∈ Set.Icc (1 / 4 : ℝ) (5 / 4 : ℝ),
        ‖cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M_pt := fun σ hσ =>
      horizontal_cap_pointwise_bound hc₀ hT32 hu_lo hu_hi hdist hσ.1 hσ.2 hζ_u
    have h1 : ‖∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        M_pt * (1 / 4 - η) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_pt)
        (f := fun σ : ℝ => cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I))
        (a := 1 / 4) (b := 1 / 2 - η) fun σ hσ => by
          rw [Set.uIoc_of_le (by linarith)] at hσ
          exact hpt σ ⟨hσ.1.le, by linarith [hσ.2]⟩
      rwa [show |1 / 2 - η - 1 / 4| = 1 / 4 - η by rw [show (1 / 2 : ℝ) - η - 1 / 4 = 1 / 4 - η by ring, abs_of_nonneg (by linarith)]] at h
    have h2 : ‖∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        M_pt * (3 / 4 - η) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_pt)
        (f := fun σ : ℝ => cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I))
        (a := 1 / 2 + η) (b := 5 / 4) fun σ hσ => by
          rw [Set.uIoc_of_le (by linarith)] at hσ
          exact hpt σ ⟨by linarith [hσ.1], hσ.2⟩
      rwa [show |(5 / 4 : ℝ) - (1 / 2 + η)| = 3 / 4 - η by rw [show (5 / 4 : ℝ) - (1 / 2 + η) = 3 / 4 - η by ring, abs_of_nonneg (by linarith)]] at h
    rw [norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hsum_le : ‖(∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) +
        (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I))‖ ≤ M_pt :=
      (norm_add_le _ _).trans (by nlinarith [show 0 ≤ M_pt by positivity])
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  -- Step 3: Name the 6 `t`-integrated pieces and apply the 9-term Cauchy–Schwarz bound for every `η ∈ (0, 1/8)`!
  let R2 : ℝ → ℂ := fun t => (1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂,
    (F0Phase θ u * (chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))) *
      psiSharp X₁ (2 * X₁) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)
  let L1 : ℝ → ℂ := fun t => (1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂,
    (riemannZeta ((1 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
      psiSharp X₁ (2 * X₁) t ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)
  let L2 : ℝ → ℂ := fun t => (1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂,
    (F0Phase θ u * (chiFE ((1 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((1 / 4 : ℂ) + (u : ℂ) * Complex.I))) *
      psiSharp X₁ (2 * X₁) t ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)
  let BL : ℝ → ℝ → ℂ := fun η t => 2 * ∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), ∫ u in T₁..T₂,
    ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
      ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
        psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I))
  let BR : ℝ → ℝ → ℂ := fun η t => 2 * ∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), ∫ u in T₁..T₂,
    ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
      ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
        psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I))
  let Mic : ℝ → ℝ → ℂ := fun η t => (1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂,
    (cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
     cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I))
  -- Main bound for EVERY `η ∈ (0, 1/8)`
  set RHS_main : ℝ :=
    C_cp * (c₀ ^ (-(1 / 2 : ℝ)) + M_sl ^ 2 / Real.log c₀) +
    C_cp * (c₀ ^ 2 + M_sl ^ 2 + 1) / Real.log T₀
  have hmain_eta : ∀ η : ℝ, 0 < η → η < 1 / 8 →
      shellEnergyUnweighted c₀ T₀ ≤
        RHS_main + (9 / T₀) * ∫ t in T₀..(2 * T₀), ‖Mic η t‖ ^ 2 := by
    intro η hη0 hη8
    -- Verify continuity of the 6 integrated pieces in `t` on `[T₀, 2 T₀]`
    have hcont_line_fn : ∀ σ : ℝ, 0 < σ → σ ≠ 1 / 2 →
        ContinuousOn (fun u : ℝ => (riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹) (Set.Icc T₁ T₂) ∧
        ContinuousOn (fun u : ℝ => F0Phase θ u *
          (chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))) (Set.Icc T₁ T₂) := by
      intro σ hσ hne
      have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hχ : ContinuousOn (fun u : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
        ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
          (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt hline.continuousWithinAt
      have hζ : ContinuousOn (fun u : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
        ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
          (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
      have hnz : ∀ u ∈ Set.Icc T₁ T₂, riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun u hu =>
        riemannZeta_ne_zero_off_half hRH (by simp [hσ]) (by simpa using hne) (by simp; linarith [hu.1])
      exact ⟨hζ.inv₀ hnz, (continuousOn_F0Phase hP.2.1).mul ((hχ.pow 2).div hζ hnz)⟩
    have hc_R2 : Continuous R2 := by
      have h := (continuous_const (y := (1 / (2 * Real.pi) : ℂ))).mul
        (continuous_vert_psiSharp (X₁ := X₁) (X₂ := 2 * X₁) (σ := 5 / 4) hT₁₂
          (hcont_line_fn (5 / 4) (by norm_num) (by norm_num)).2)
      rw [show ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) by push_cast; rfl] at h
      exact h
    have hc_L1 : Continuous L1 := by
      have h := (continuous_const (y := (1 / (2 * Real.pi) : ℂ))).mul
        (continuous_vert_psiSharp (X₁ := X₁) (X₂ := 2 * X₁) (σ := 1 / 4) hT₁₂
          (hcont_line_fn (1 / 4) (by norm_num) (by norm_num)).1)
      rw [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by push_cast; rfl] at h
      exact h
    have hc_L2 : Continuous L2 := by
      have h := (continuous_const (y := (1 / (2 * Real.pi) : ℂ))).mul
        (continuous_vert_psiSharp (X₁ := X₁) (X₂ := 2 * X₁) (σ := 1 / 4) hT₁₂
          (hcont_line_fn (1 / 4) (by norm_num) (by norm_num)).2)
      rw [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by push_cast; rfl] at h
      exact h
    -- Pointwise 9-term inequality on `t ∈ [T₀, 2 T₀]`
    have hpt_t : ∀ t ∈ Set.Icc T₀ (2 * T₀),
        ‖shellPoly X₁ (2 * X₁) t‖ ^ 2 ≤
          9 * (B_err ^ 2 + ‖R2 t‖ ^ 2 + ‖L1 t‖ ^ 2 + ‖L2 t‖ ^ 2 + B_cap ^ 2 + B_cap ^ 2 +
               ‖BL η t‖ ^ 2 + ‖BR η t‖ ^ 2 + ‖Mic η t‖ ^ 2) := by
      intro t ht
      have hperr := perron_shellPoly_approx hX₁_ge2 (by linarith) (by linarith) hT₁_hi hT₂_lo hT₂_hi ht.1 ht.2
      have hcp := cauchy_pompeiu_excised_identity hRH (X₁ := X₁) (X₂ := 2 * X₁) (t := t) h12 hT₁₂ hη0 hη8 hP
      -- Split `∫ cpIntegrand(σ+iu)` into `∫ ζ⁻¹ psiSharp - ∫ F₀ (χ²/ζ) psiSharp` at `σ = 5/4` and `1/4`
      have hsplit_v : ∀ σ : ℝ, 0 < σ → σ ≠ 1 / 2 →
          (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) =
            (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, (riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
              psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) -
            (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, (F0Phase θ u *
              (chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))) *
              psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
        intro σ hσ hne
        have h12' := hcont_line_fn σ hσ hne
        have hψc : ContinuousOn (fun u : ℝ => psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) :=
          ((differentiable_psiSharp X₁ (2 * X₁) t).continuous.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn
        have hf : ContinuousOn (fun u : ℝ => (riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
            psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := h12'.1.mul hψc
        have hg : ContinuousOn (fun u : ℝ => (F0Phase θ u *
            (chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))) *
            psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := h12'.2.mul hψc
        have hsub := intervalIntegral.integral_sub
          (hf.intervalIntegrable_of_Icc (μ := volume) hT₁₂)
          (hg.intervalIntegrable_of_Icc (μ := volume) hT₁₂)
        rw [← mul_sub, ← hsub]
        refine congrArg ((1 / (2 * Real.pi) : ℂ) * ·) (intervalIntegral.integral_congr fun u _ => ?_)
        unfold cpIntegrand
        simp only [div_eq_mul_inv, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re]
        ring
      have hsp5 := hsplit_v (5 / 4) (by norm_num) (by norm_num)
      have hsp1 := hsplit_v (1 / 4) (by norm_num) (by norm_num)
      rw [show ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) by push_cast; rfl] at hsp5
      rw [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by push_cast; rfl] at hsp1
      let A_err : ℂ := shellPoly X₁ (2 * X₁) t - (1 / (2 * Real.pi) : ℂ) *
        ∫ u in T₁..T₂, (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          psiSharp X₁ (2 * X₁) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)
      let A_top : ℂ := (Complex.I / (2 * Real.pi)) *
        ((∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (T₂ : ℂ) * Complex.I)) +
         (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (T₂ : ℂ) * Complex.I)))
      let A_bot : ℂ := (Complex.I / (2 * Real.pi)) *
        ((∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (T₁ : ℂ) * Complex.I)) +
         (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (T₁ : ℂ) * Complex.I)))
      have hdecomp : shellPoly X₁ (2 * X₁) t =
          A_err + R2 t + L1 t + (-L2 t) + (-A_top) + A_bot + BL η t + BR η t + Mic η t := by
        dsimp only [A_err, R2, L1, L2, A_top, A_bot, BL, BR, Mic]
        linear_combination hcp - hsp5 + hsp1
      rw [hdecomp]
      have h9 := norm_add_nine_sq_le A_err (R2 t) (L1 t) (-L2 t) (-A_top) A_bot (BL η t) (BR η t) (Mic η t)
      rw [norm_neg, norm_neg] at h9
      have he1 : ‖A_err‖ ^ 2 ≤ B_err ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hperr 2
      have he5 : ‖A_top‖ ^ 2 ≤ B_cap ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hcap_bd T₂ t η (Or.inr rfl) ht.1 ht.2 hη0 hη8) 2
      have he6 : ‖A_bot‖ ^ 2 ≤ B_cap ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hcap_bd T₁ t η (Or.inl rfl) ht.1 ht.2 hη0 hη8) 2
      linarith
    -- Integrability of LHS and the 6 `t`-dependent RHS terms on `[T₀, 2 T₀]`
    have hi_lhs : IntervalIntegrable (fun t => ‖shellPoly X₁ (2 * X₁) t‖ ^ 2) volume T₀ (2 * T₀) :=
      ((continuous_shellPoly X₁ (2 * X₁)).norm.pow 2).intervalIntegrable _ _
    have hi_R2 : IntervalIntegrable (fun t => ‖R2 t‖ ^ 2) volume T₀ (2 * T₀) :=
      (hc_R2.norm.pow 2).intervalIntegrable _ _
    have hi_L1 : IntervalIntegrable (fun t => ‖L1 t‖ ^ 2) volume T₀ (2 * T₀) :=
      (hc_L1.norm.pow 2).intervalIntegrable _ _
    have hi_L2 : IntervalIntegrable (fun t => ‖L2 t‖ ^ 2) volume T₀ (2 * T₀) :=
      (hc_L2.norm.pow 2).intervalIntegrable _ _
    have hi_bulk : ∀ a b : ℝ, 0 < a → a ≤ b → (1 / 2 : ℝ) ∉ Set.Icc a b →
        IntervalIntegrable (fun t => ‖(2 : ℂ) * ∫ σ in a..b, ∫ u in T₁..T₂,
          ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
            ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
              psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2) volume T₀ (2 * T₀) := by
      intro a b ha hab hno
      have hc := continuousOn_bulk_inner hRH (a := a) (b := b) (X₂ := 2 * X₁) (T₀ := T₀)
        ha hab hno h12 hT₁₂ hX₁_pos (by linarith) hP
      have hinner : ContinuousOn (fun t : ℝ => ∫ σ in a..b, ∫ u in T₁..T₂,
          ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
            ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
              psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I))) (Set.Icc T₀ (2 * T₀)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
        refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => M)
          (fun t => ((hc.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ hσ => ⟨Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hab] at hσ), t.2⟩)).aestronglyMeasurable
            measurableSet_uIoc)
          (fun t => Eventually.of_forall fun σ hσ => by
            rw [Set.uIoc_of_le hab] at hσ
            exact hM (σ, t.1) ⟨Set.Ioc_subset_Icc_self hσ, t.2⟩)
          intervalIntegrable_const
          (Eventually.of_forall fun σ hσ => by
            rw [Set.uIoc_of_le hab] at hσ
            exact continuousOn_iff_continuous_domRestrict.mp (hc.comp (continuous_const.prodMk continuous_id).continuousOn
              fun _ ht => ⟨Set.Ioc_subset_Icc_self hσ, ht⟩))
      exact (((continuousOn_const.mul hinner).norm).pow 2).intervalIntegrable_of_Icc (by linarith)
    have hi_BL : IntervalIntegrable (fun t => ‖BL η t‖ ^ 2) volume T₀ (2 * T₀) :=
      hi_bulk (1 / 4) (1 / 2 - η) (by norm_num) (by linarith) (fun h => by linarith [h.2])
    have hi_BR : IntervalIntegrable (fun t => ‖BR η t‖ ^ 2) volume T₀ (2 * T₀) :=
      hi_bulk (1 / 2 + η) (5 / 4) (by linarith) (by linarith) (fun h => by linarith [h.1])
    have hi_Mic : IntervalIntegrable (fun t => ‖Mic η t‖ ^ 2) volume T₀ (2 * T₀) := by
      have hvert : ∀ σ : ℝ, 0 < σ → σ ≠ 1 / 2 →
          Continuous (fun t : ℝ => ∫ u in T₁..T₂, cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
        intro σ hσ hne
        have hc := continuous_vert_psiSharp (X₁ := X₁) (X₂ := 2 * X₁) (σ := σ) hT₁₂
          ((hcont_line_fn σ hσ hne).1.sub (hcont_line_fn σ hσ hne).2)
        refine hc.congr fun t => intervalIntegral.integral_congr fun u _ => ?_
        unfold cpIntegrand
        simp only [Pi.sub_apply, div_eq_mul_inv, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re]
        ring
      have hMic_c : Continuous (Mic η) := by
        refine ((continuous_const (y := (1 / (2 * Real.pi) : ℂ))).mul
          ((hvert (1 / 2 + η) (by linarith) (by linarith)).sub
           (hvert (1 / 2 - η) (by linarith) (by linarith)))).congr fun t => ?_
        dsimp only [Mic]
        exact congrArg ((1 / (2 * Real.pi) : ℂ) * ·) (intervalIntegral.integral_sub
          ((continuousOn_cpIntegrand_vert hRH (X₁ := X₁) (X₂ := 2 * X₁) (t := t)
            (σ := 1 / 2 + η) h12 (by linarith) (by linarith) hP).intervalIntegrable_of_Icc (μ := volume) hT₁₂)
          ((continuousOn_cpIntegrand_vert hRH (X₁ := X₁) (X₂ := 2 * X₁) (t := t)
            (σ := 1 / 2 - η) h12 (by linarith) (by linarith) hP).intervalIntegrable_of_Icc (μ := volume) hT₁₂)).symm
      exact (hMic_c.norm.pow 2).intervalIntegrable _ _
    -- Integrate the 9-term inequality over `t ∈ [T₀, 2 T₀]` and divide by `T₀`!
    have hint_all := intervalIntegral.integral_mono_on (by linarith : T₀ ≤ 2 * T₀) hi_lhs
      (((((((((intervalIntegrable_const.add hi_R2).add hi_L1).add hi_L2).add
        intervalIntegrable_const).add intervalIntegrable_const).add hi_BL).add hi_BR).add hi_Mic).const_mul 9)
      hpt_t
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (((((((intervalIntegrable_const.add hi_R2).add hi_L1).add hi_L2).add
          intervalIntegrable_const).add intervalIntegrable_const).add hi_BL).add hi_BR) hi_Mic,
        intervalIntegral.integral_add ((((((intervalIntegrable_const.add hi_R2).add hi_L1).add hi_L2).add
          intervalIntegrable_const).add intervalIntegrable_const).add hi_BL) hi_BR,
        intervalIntegral.integral_add (((((intervalIntegrable_const.add hi_R2).add hi_L1).add hi_L2).add
          intervalIntegrable_const).add intervalIntegrable_const) hi_BL,
        intervalIntegral.integral_add ((((intervalIntegrable_const.add hi_R2).add hi_L1).add hi_L2).add
          intervalIntegrable_const) intervalIntegrable_const,
        intervalIntegral.integral_add (((intervalIntegrable_const.add hi_R2).add hi_L1).add hi_L2) intervalIntegrable_const,
        intervalIntegral.integral_add ((intervalIntegrable_const.add hi_R2).add hi_L1) hi_L2,
        intervalIntegral.integral_add (intervalIntegrable_const.add hi_R2) hi_L1,
        intervalIntegral.integral_add intervalIntegrable_const hi_R2,
        intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
        show 2 * T₀ - T₀ = T₀ by ring] at hint_all
    -- Apply our 5 already-proved `L²` bounds (`edge_R2`, `edge_L1`, `edge_L2`, `bulk_left`, `bulk_right`)
    have hbd_R2 := edge_R2_l2 hc₀ hT32 hT₁_lo hT₁₂ hT₂_hi hP.2.1
    have hI14 := hI_ext (1 / 4) (by norm_num) (by norm_num)
    have hbd_L1 := edge_L1_l2 hRH hc₀ hT32 hT₁_lo hT₁₂ hT₂_hi (by positivity) hI14.1 hI14.2
    have hbd_L2 := edge_L2_l2 hRH hc₀ hT32 hT₁_lo hT₁₂ hT₂_hi (by positivity) hI14.1 hI14.2 hP.2.1
    have hbd_BL := bulk_left_l2 hRH hc₀ hT32 hT₁_lo hT₁₂ hT₂_hi hC_ext hη0 hη8 hI_ext hP
    have hbd_BR := bulk_right_l2 hRH hc₀ hT32 hT_c₀ hT₁_lo hT₁₂ hT₂_hi hC_ext hη0 hη8 hI_ext hP
    -- Reduce `B_err²`, `B_cap²`, and `edge_R2` RHS into `≪ (c₀² + 1) / log T₀` via `rpow_neg_le_inv_log_of_exp48`!
    obtain ⟨hT38, hTlog⟩ := rpow_neg_le_inv_log_of_exp48 hT48
    have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
    have hlogc_pos : 0 < Real.log c₀ := Real.log_pos (by linarith)
    have hT_rpow_le : ∀ e : ℝ, e ≤ -(3 / 8 : ℝ) → T₀ ^ e ≤ 1 / Real.log T₀ := fun e he =>
      (Real.rpow_le_rpow_of_exponent_le (by linarith) he).trans hT38
    have hc_rpow_le : c₀ ^ (3 / 2 : ℝ) ≤ c₀ ^ 2 := by
      rw [show c₀ ^ 2 = c₀ ^ (2 : ℝ) by norm_cast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hBerr_sq : B_err ^ 2 ≤ 10 ^ 10 * (c₀ ^ 2 + 1) / Real.log T₀ := by
      have h1 : X₁ ^ (3 / 4 : ℝ) / T₀ ≤ c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 / 4 : ℝ)) := by
        have hX_le : X₁ ≤ c₀ * T₀ := by
          dsimp only [X₁]; rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_gt_three, mul_pos (show 0 < c₀ by linarith) hT_pos]
        calc X₁ ^ (3 / 4 : ℝ) / T₀ ≤ (c₀ * T₀) ^ (3 / 4 : ℝ) / T₀ :=
              div_le_div_of_nonneg_right (Real.rpow_le_rpow hX₁_pos.le hX_le (by norm_num)) hT_pos.le
          _ = c₀ ^ (3 / 4 : ℝ) * (T₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 : ℝ))) := by
              rw [Real.mul_rpow (by linarith) hT_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one]; ring
          _ = c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hT_pos]; norm_num
      have h2 : (1 + Real.log T₀) / Real.sqrt X₁ ≤ 3 * ((1 + Real.log T₀) / Real.sqrt T₀) := by
        have hsqX : Real.sqrt T₀ / 3 ≤ Real.sqrt X₁ := by
          have : T₀ / 9 ≤ X₁ := by
            dsimp only [X₁]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith [Real.pi_lt_four]
          have hs := Real.sqrt_le_sqrt this
          rwa [Real.sqrt_div hT_pos.le, show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hs
        have h1' : (1 + Real.log T₀) / Real.sqrt X₁ ≤ (1 + Real.log T₀) / (Real.sqrt T₀ / 3) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hsqX
        exact h1'.trans_eq (by field_simp [(Real.sqrt_pos.mpr hT_pos).ne'])
      have hB : B_err ≤ 11000 * (c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 / 4 : ℝ)) + 3 * ((1 + Real.log T₀) / Real.sqrt T₀)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
      have hsq1 : (c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 / 4 : ℝ))) ^ 2 ≤ c₀ ^ 2 / Real.log T₀ := by
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le,
            show (3 / 4 : ℝ) * (2 : ℕ) = 3 / 2 by norm_num,
            show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num]
        calc c₀ ^ (3 / 2 : ℝ) * T₀ ^ (-(1 / 2 : ℝ))
            ≤ c₀ ^ 2 * (1 / Real.log T₀) :=
              mul_le_mul hc_rpow_le (hT_rpow_le _ (by norm_num)) (by positivity) (by positivity)
          _ = c₀ ^ 2 / Real.log T₀ := by ring
      have hsq2 : ((1 + Real.log T₀) / Real.sqrt T₀) ^ 2 ≤ 1 / Real.log T₀ := by
        rw [div_pow, Real.sq_sqrt hT_pos.le]; exact hTlog
      calc B_err ^ 2 ≤ (11000 * (c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 / 4 : ℝ)) + 3 * ((1 + Real.log T₀) / Real.sqrt T₀))) ^ 2 :=
            pow_le_pow_left₀ hBerr_nn hB 2
        _ ≤ 11000 ^ 2 * (2 * (c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 / 4 : ℝ))) ^ 2 +
              2 * (3 * ((1 + Real.log T₀) / Real.sqrt T₀)) ^ 2) := by
            rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            nlinarith [sq_nonneg (c₀ ^ (3 / 4 : ℝ) * T₀ ^ (-(1 / 4 : ℝ)) - 3 * ((1 + Real.log T₀) / Real.sqrt T₀))]
        _ ≤ 11000 ^ 2 * (2 * (c₀ ^ 2 / Real.log T₀) + 18 * (1 / Real.log T₀)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num); nlinarith
        _ ≤ 10 ^ 10 * (c₀ ^ 2 + 1) / Real.log T₀ := by
            have h1' : 0 ≤ c₀ ^ 2 / Real.log T₀ := by positivity
            have h2' : 0 ≤ 1 / Real.log T₀ := by positivity
            rw [show 10 ^ 10 * (c₀ ^ 2 + 1) / Real.log T₀ = 10 ^ 10 * (c₀ ^ 2 / Real.log T₀) + 10 ^ 10 * (1 / Real.log T₀) by ring]
            linarith
    have hBcap_sq : B_cap ^ 2 ≤ 10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀ := by
      have hpi1 : (1 / (2 * Real.pi)) ^ 2 ≤ 1 := by
        have : 1 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
        nlinarith [show 0 ≤ 1 / (2 * Real.pi) by positivity]
      have hsq_c : (c₀ ^ (3 / 4 : ℝ)) ^ 2 = c₀ ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
      have hsq_T : (T₀ ^ (-(3 / 16 : ℝ))) ^ 2 = T₀ ^ (-(3 / 8 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]; norm_num
      have he16 : (Real.exp 8) ^ 2 ≤ Real.exp 18 := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num)
      calc B_cap ^ 2 = (1 / (2 * Real.pi)) ^ 2 * (1600 * (Real.exp 8) ^ 2 * (c₀ ^ (3 / 4 : ℝ)) ^ 2 * (T₀ ^ (-(3 / 16 : ℝ))) ^ 2) := by
            dsimp only [B_cap]; ring
        _ ≤ 1 * (1600 * Real.exp 18 * c₀ ^ 2 * (1 / Real.log T₀)) := by
            rw [hsq_c, hsq_T]
            refine mul_le_mul hpi1 ?_ (by positivity) zero_le_one
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he16 (by norm_num)) hc_rpow_le (by positivity) (by positivity))
              hT38 (by positivity) (by positivity)
        _ ≤ 10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀ := by
            have hnn : 0 ≤ Real.exp 18 * c₀ ^ 2 / Real.log T₀ := by positivity
            rw [one_mul, show 1600 * Real.exp 18 * c₀ ^ 2 * (1 / Real.log T₀) = 1600 * (Real.exp 18 * c₀ ^ 2 / Real.log T₀) by ring,
                show 10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀ = 10 ^ 5 * (Real.exp 18 * c₀ ^ 2 / Real.log T₀) by ring]
            linarith
    have hR2_le : Real.exp 18 * 1000 * c₀ ^ (3 / 2 : ℝ) * (T₀ / (2 * Real.pi)) ^ (-(3 / 2 : ℝ)) ≤
        10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀ := by
      have h2pi_pow : (T₀ / (2 * Real.pi)) ^ (-(3 / 2 : ℝ)) ≤ 30 * T₀ ^ (-(3 / 2 : ℝ)) := by
        rw [Real.div_rpow hT_pos.le (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity), neg_neg]
        have h2pi32 : (2 * Real.pi) ^ (3 / 2 : ℝ) ≤ 30 := by
          calc (2 * Real.pi) ^ (3 / 2 : ℝ) ≤ (8 : ℝ) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) (by linarith [Real.pi_lt_four]) (by norm_num)
            _ ≤ (9 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            _ = 27 := by rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ 30 := by norm_num
        nlinarith [Real.rpow_nonneg hT_pos.le (-(3 / 2 : ℝ))]
      calc _ ≤ Real.exp 18 * 1000 * c₀ ^ 2 * (30 * (1 / Real.log T₀)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc_rpow_le (by positivity))
              (h2pi_pow.trans (mul_le_mul_of_nonneg_left (hT_rpow_le _ (by norm_num)) (by norm_num)))
              (by positivity) (by positivity)
        _ ≤ 10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀ := by
            have hnn : 0 ≤ Real.exp 18 * c₀ ^ 2 / Real.log T₀ := by positivity
            rw [show Real.exp 18 * 1000 * c₀ ^ 2 * (30 * (1 / Real.log T₀)) = 30000 * (Real.exp 18 * c₀ ^ 2 / Real.log T₀) by ring,
                show 10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀ = 10 ^ 5 * (Real.exp 18 * c₀ ^ 2 / Real.log T₀) by ring]
            linarith
    -- Assemble all 8 non-micro-strip bounds into `RHS_main`!
    unfold shellEnergyUnweighted
    have hmul := mul_le_mul_of_nonneg_left hint_all (show 0 ≤ 1 / T₀ by positivity)
    have hrew_avg : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
        (1 / T₀) * (9 * (T₀ * B_err ^ 2 + a1 + a2 + a3 + T₀ * B_cap ^ 2 + T₀ * B_cap ^ 2 + a4 + a5 + a6)) =
          9 * (B_err ^ 2 + (1 / T₀) * a1 + (1 / T₀) * a2 + (1 / T₀) * a3 +
            2 * B_cap ^ 2 + (1 / T₀) * a4 + (1 / T₀) * a5) + (9 / T₀) * a6 := by
      intro a1 a2 a3 a4 a5 a6; field_simp [hT_pos.ne']; ring
    rw [hrew_avg] at hmul
    -- Compare the sum of the 7 finite bounds with `RHS_main`!
    have hsum7 : 9 * (B_err ^ 2 + (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖R2 t‖ ^ 2) +
          (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖L1 t‖ ^ 2) + (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖L2 t‖ ^ 2) +
          2 * B_cap ^ 2 + (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖BL η t‖ ^ 2) +
          (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖BR η t‖ ^ 2)) ≤ RHS_main := by
      have hbd_R2' : (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖R2 t‖ ^ 2) ≤ 10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀ :=
        hbd_R2.trans hR2_le
      have hbd_L1' : (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖L1 t‖ ^ 2) ≤ 4 * Real.exp 9 * (C_ext / (1 / 4)) * c₀ ^ (-(1 / 2 : ℝ)) :=
        hbd_L1
      have hbd_L2' : (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖L2 t‖ ^ 2) ≤ 4 * Real.exp 9 * (C_ext / (1 / 4)) * c₀ ^ (-(1 / 2 : ℝ)) :=
        hbd_L2
      have hbd_BL' : (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖BL η t‖ ^ 2) ≤ 1024 * Real.pi ^ 2 * Real.exp 9 * C_ext * M_sl ^ 2 / Real.log c₀ :=
        hbd_BL
      have hbd_BR' : (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖BR η t‖ ^ 2) ≤ 32000 * Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀ :=
        hbd_BR
      have h1 : B_err ^ 2 + (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖R2 t‖ ^ 2) +
          (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖L1 t‖ ^ 2) + (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖L2 t‖ ^ 2) +
          2 * B_cap ^ 2 + (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖BL η t‖ ^ 2) +
          (1 / T₀) * (∫ t in T₀..(2 * T₀), ‖BR η t‖ ^ 2) ≤
          10 ^ 10 * (c₀ ^ 2 + 1) / Real.log T₀ +
          10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀ +
          4 * Real.exp 9 * (C_ext / (1 / 4)) * c₀ ^ (-(1 / 2 : ℝ)) +
          4 * Real.exp 9 * (C_ext / (1 / 4)) * c₀ ^ (-(1 / 2 : ℝ)) +
          2 * (10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀) +
          1024 * Real.pi ^ 2 * Real.exp 9 * C_ext * M_sl ^ 2 / Real.log c₀ +
          32000 * Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀ :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hBerr_sq hbd_R2') hbd_L1') hbd_L2')
          (mul_le_mul_of_nonneg_left hBcap_sq (by norm_num))) hbd_BL') hbd_BR'
      have he9 : Real.exp 9 ≤ Real.exp 18 := Real.exp_le_exp.mpr (by norm_num)
      have he17 : Real.exp 17 ≤ Real.exp 18 := Real.exp_le_exp.mpr (by norm_num)
      have hpi2 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      set P : ℝ := Real.pi ^ 2 * Real.exp 18 * (C_ext + 1)
      have hP_nn : 0 ≤ P := by positivity
      have hP1 : Real.exp 18 ≤ P := by
        have h1 : Real.exp 18 ≤ Real.pi ^ 2 * Real.exp 18 := le_mul_of_one_le_left (Real.exp_pos 18).le hpi2
        exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
      have hP2 : Real.pi ^ 2 * Real.exp 18 * C_ext ≤ P := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hP3 : Real.exp 9 * C_ext ≤ P :=
        (mul_le_mul_of_nonneg_right (he9.trans (le_mul_of_one_le_left (Real.exp_pos 18).le hpi2)) hC_ext.le).trans hP2
      have hP4 : Real.pi ^ 2 * Real.exp 9 * C_ext ≤ P :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he9 (sq_nonneg _)) hC_ext.le).trans hP2
      have hP5 : Real.pi ^ 2 * Real.exp 17 * C_ext ≤ P :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he17 (sq_nonneg _)) hC_ext.le).trans hP2
      set K₀ : ℝ := 10 ^ 10 + 10 ^ 6 * Real.pi ^ 2 * Real.exp 18 * (C_ext + 1)
      have hK_eq : K₀ = 10 ^ 10 + 10 ^ 6 * P := by dsimp only [K₀, P]; ring
      have hK_c : 8 * Real.exp 9 * (C_ext / (1 / 4)) ≤ K₀ := by linarith [show 8 * Real.exp 9 * (C_ext / (1 / 4)) = 32 * (Real.exp 9 * C_ext) by ring]
      have hK_M : 1024 * Real.pi ^ 2 * Real.exp 9 * C_ext ≤ K₀ := by linarith [show 1024 * Real.pi ^ 2 * Real.exp 9 * C_ext = 1024 * (Real.pi ^ 2 * Real.exp 9 * C_ext) by ring]
      have hK_T1 : 10 ^ 10 + 3 * 10 ^ 5 * Real.exp 18 ≤ K₀ := by linarith
      have hK_T2 : 32000 * Real.pi ^ 2 * Real.exp 17 * C_ext ≤ K₀ := by linarith [show 32000 * Real.pi ^ 2 * Real.exp 17 * C_ext = 32000 * (Real.pi ^ 2 * Real.exp 17 * C_ext) by ring]
      have hK_T3 : (10 ^ 10 : ℝ) ≤ K₀ := by linarith
      have ht1 := mul_le_mul_of_nonneg_right hK_c (show 0 ≤ c₀ ^ (-(1 / 2 : ℝ)) by positivity)
      have ht2 := mul_le_mul_of_nonneg_right hK_M (show 0 ≤ M_sl ^ 2 / Real.log c₀ by positivity)
      have ht3 := mul_le_mul_of_nonneg_right hK_T1 (show 0 ≤ c₀ ^ 2 / Real.log T₀ by positivity)
      have ht4 := mul_le_mul_of_nonneg_right hK_T2 (show 0 ≤ M_sl ^ 2 / Real.log T₀ by positivity)
      have ht5 := mul_le_mul_of_nonneg_right hK_T3 (show 0 ≤ 1 / Real.log T₀ by positivity)
      have h2 : 10 ^ 10 * (c₀ ^ 2 + 1) / Real.log T₀ + 10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀ +
          4 * Real.exp 9 * (C_ext / (1 / 4)) * c₀ ^ (-(1 / 2 : ℝ)) + 4 * Real.exp 9 * (C_ext / (1 / 4)) * c₀ ^ (-(1 / 2 : ℝ)) +
          2 * (10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀) + 1024 * Real.pi ^ 2 * Real.exp 9 * C_ext * M_sl ^ 2 / Real.log c₀ +
          32000 * Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀ ≤
          K₀ * (c₀ ^ (-(1 / 2 : ℝ)) + M_sl ^ 2 / Real.log c₀) + K₀ * (c₀ ^ 2 + M_sl ^ 2 + 1) / Real.log T₀ := by
        linarith [show 10 ^ 10 * (c₀ ^ 2 + 1) / Real.log T₀ + 10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀ +
            4 * Real.exp 9 * (C_ext / (1 / 4)) * c₀ ^ (-(1 / 2 : ℝ)) + 4 * Real.exp 9 * (C_ext / (1 / 4)) * c₀ ^ (-(1 / 2 : ℝ)) +
            2 * (10 ^ 5 * Real.exp 18 * c₀ ^ 2 / Real.log T₀) + 1024 * Real.pi ^ 2 * Real.exp 9 * C_ext * M_sl ^ 2 / Real.log c₀ +
            32000 * Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀ =
            (8 * Real.exp 9 * (C_ext / (1 / 4))) * c₀ ^ (-(1 / 2 : ℝ)) + (1024 * Real.pi ^ 2 * Real.exp 9 * C_ext) * (M_sl ^ 2 / Real.log c₀) +
            (10 ^ 10 + 3 * 10 ^ 5 * Real.exp 18) * (c₀ ^ 2 / Real.log T₀) + (32000 * Real.pi ^ 2 * Real.exp 17 * C_ext) * (M_sl ^ 2 / Real.log T₀) +
            10 ^ 10 * (1 / Real.log T₀) by ring,
          show K₀ * (c₀ ^ (-(1 / 2 : ℝ)) + M_sl ^ 2 / Real.log c₀) + K₀ * (c₀ ^ 2 + M_sl ^ 2 + 1) / Real.log T₀ =
            K₀ * c₀ ^ (-(1 / 2 : ℝ)) + K₀ * (M_sl ^ 2 / Real.log c₀) + K₀ * (c₀ ^ 2 / Real.log T₀) + K₀ * (M_sl ^ 2 / Real.log T₀) + K₀ * (1 / Real.log T₀) by ring]
      calc _ ≤ 9 * (K₀ * (c₀ ^ (-(1 / 2 : ℝ)) + M_sl ^ 2 / Real.log c₀) +
              K₀ * (c₀ ^ 2 + M_sl ^ 2 + 1) / Real.log T₀) := mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
        _ = RHS_main := by dsimp only [RHS_main, C_cp, K₀]; ring
    exact hmul.trans (add_le_add hsum7 le_rfl)
  -- Step 4: Pass `η → 0⁺` via `cauchy_pompeiu_microstrip_l2_tendsto_zero`!
  have htend_mic : Tendsto (fun η : ℝ => RHS_main + (9 / T₀) * ∫ t in T₀..(2 * T₀), ‖Mic η t‖ ^ 2)
      (𝓝[>] 0) (𝓝 RHS_main) := by
    have h0 := cauchy_pompeiu_microstrip_l2_tendsto_zero (X₂ := 2 * X₁) hRH hT_pos h12 hT₁₂ hX₁_pos (by linarith) hsimp hP
    have h1 : Tendsto (fun η : ℝ => RHS_main + (9 / T₀) * ∫ t in T₀..(2 * T₀), ‖Mic η t‖ ^ 2)
        (𝓝[>] 0) (𝓝 (RHS_main + (9 / T₀) * 0)) := tendsto_const_nhds.add (h0.const_mul (9 / T₀))
    rwa [mul_zero, add_zero] at h1
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      shellEnergyUnweighted c₀ T₀ ≤ RHS_main + (9 / T₀) * ∫ t in T₀..(2 * T₀), ‖Mic η t‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hη
    exact hmain_eta η hη.1 hη.2
  exact ge_of_tendsto htend_mic hev

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `cauchy_pompeiu_shell_upper_bound` instantiates at `δ_gap = 1 / 4`. -/
example :
    ∃ C_cp T_cp : ℝ, 0 < C_cp ∧ Real.exp 48 ≤ T_cp ∧
      ∀ {c₀ T₀ M_sl : ℝ} {θ : ℝ → ℝ},
        2 ≤ c₀ → T_cp ≤ T₀ → (2 * Real.pi * c₀) ^ 2 ≤ T₀ →
        RiemannHypothesis →
        HardGap (1 / 4) (5 / 8 * T₀) →
        HardGap (1 / 4) (5 / 4 * T₀) →
        PhaseInterpolantOn (5 / 8 * T₀) (5 / 2 * T₀) M_sl θ →
        shellEnergyUnweighted c₀ T₀ ≤
          C_cp * (c₀ ^ (-(1 / 2 : ℝ)) + M_sl ^ 2 / Real.log c₀) +
          C_cp * (c₀ ^ 2 + M_sl ^ 2 + 1) / Real.log T₀ :=
  cauchy_pompeiu_shell_upper_bound (by norm_num) (by norm_num)

end BallotBessel.ShellBase
