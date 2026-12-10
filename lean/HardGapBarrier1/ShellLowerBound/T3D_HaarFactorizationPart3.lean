/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.ShellLowerBound.T3D_HaarFactorizationPart2

/-!
# Track 3D — Haar Kernel Approximation, Tail & Diagonal Bounds (`T3D_HaarFactorizationPart3`)

Proves the kernel approximation and the tail/diagonal components of `haar_shell_factorization`:
1. `interior_pairKernel_approx`: `‖∫_{π(n+r)/c₀}^{2π n/c₀} pairKernel T₀ n (n+r) / T₀ dT₀ - offDiagWeight c₀ r‖ ≤ 20 r² / n`.
2. `integral_indicator_Ico_eq`: indicator integral evaluation & `M * log(v / u)` bound.
3. `haar_pointwise_decomp`, `haar_tail_bound`, and `haar_diag_bound`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Finset

namespace HardGapBarrier1.ShellLowerBound

noncomputable section

/-- Continuity of `T ↦ pairKernel T n m`. -/
lemma continuous_pairKernel (n m : ℕ) : Continuous (fun T : ℝ => pairKernel T n m) := by
  unfold pairKernel
  exact (Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
    (continuous_fejerHat.comp (continuous_id.mul continuous_const))

/-- Auxiliary helper: `(μ n : ℝ) ^ 2 ≤ 1` for every `n : ℕ`. -/
lemma sq_moebius_le_one (n : ℕ) : (ArithmeticFunction.moebius n : ℝ) ^ 2 ≤ 1 := by
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num

/-- Auxiliary helper: `|(μ n : ℝ)| ≤ 1` for every `n : ℕ`. -/
lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  have h := sq_moebius_le_one n
  nlinarith [sq_abs (ArithmeticFunction.moebius n : ℝ), abs_nonneg (ArithmeticFunction.moebius n : ℝ)]

/-- Kernel approximation for interior `n` and shift `r`:
`‖(∫_{π(n+r)/c₀}^{2π n/c₀} pairKernel T₀ n (n+r) / T₀ dT₀) - offDiagWeight c₀ r‖ ≤ 20 * r² / n`. -/
lemma interior_pairKernel_approx {c₀ : ℝ} (hc₀ : 1 ≤ c₀) {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n) :
    ‖(∫ T₀ in (Real.pi * ((n + r : ℕ) : ℝ) / c₀)..(2 * Real.pi * (n : ℝ) / c₀),
        pairKernel T₀ n (n + r) / (T₀ : ℂ)) - offDiagWeight c₀ r‖ ≤
      20 * (r : ℝ) ^ 2 / (n : ℝ) := by
  have hc0 : 0 < c₀ := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hnr0 : (0 : ℝ) < ((n + r : ℕ) : ℝ) := by positivity
  set C : ℝ := 2 * Real.pi * (n : ℝ) / c₀
  set b : ℝ := 2 * (n : ℝ) / ((n + r : ℕ) : ℝ)
  have hC : 0 < C := by positivity
  have hb1 : 1 ≤ b := by
    dsimp only [b]; rw [one_le_div hnr0]; push_cast
    have hrn' : (r : ℝ) < (n : ℝ) := by exact_mod_cast hrn
    linarith
  have hb2 : b ≤ 2 := by
    dsimp only [b]; rw [div_le_iff₀ hnr0]; push_cast; linarith
  have hCb : C / b = Real.pi * ((n + r : ℕ) : ℝ) / c₀ := by
    dsimp only [C, b]; field_simp [hc0.ne', hn0.ne', hnr0.ne']
  have hcont_pk_all : Continuous (fun T₀ : ℝ => pairKernel T₀ n (n + r)) := by
    unfold pairKernel
    exact (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
      (continuous_fejerHat.comp (continuous_id.mul continuous_const))
  rw [← hCb, haar_integral_subst hC hb1 hcont_pk_all.continuousOn]
  unfold offDiagWeight
  set g₁ : ℝ → ℂ := fun u => pairKernel (C / u) n (n + r) / (u : ℂ)
  set g₂ : ℝ → ℂ := fun u =>
    Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ)) *
      fejerHat (2 * Real.pi * (r : ℝ) / (c₀ * u)) / (u : ℂ)
  have hg₁_int : IntervalIntegrable g₁ volume 1 b := by
    have hcu : ContinuousOn (fun u : ℝ => C / u) (Set.Icc 1 b) :=
      continuousOn_const.div continuousOn_id (fun u (hu : u ∈ Set.Icc (1 : ℝ) b) =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1))
    exact ((hcont_pk_all.comp_continuousOn hcu).div Complex.continuous_ofReal.continuousOn
      (fun u (hu : u ∈ Set.Icc (1 : ℝ) b) =>
        Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)))).intervalIntegrable_of_Icc hb1
  have hg₂_int : ∀ a₁ a₂ : ℝ, 1 ≤ a₁ → a₁ ≤ a₂ → IntervalIntegrable g₂ volume a₁ a₂ := by
    intro a₁ a₂ ha₁ ha₂
    have hdiv : ContinuousOn (fun u : ℝ => 2 * Real.pi * (r : ℝ) / (c₀ * u)) (Set.Icc a₁ a₂) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun u (hu : u ∈ Set.Icc a₁ a₂) => ne_of_gt (mul_pos hc0 (by linarith [hu.1])))
    have h1 : ContinuousOn (fun u : ℝ => Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ)))
        (Set.Icc a₁ a₂) :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hdiv))
    have h2 : ContinuousOn (fun u : ℝ => fejerHat (2 * Real.pi * (r : ℝ) / (c₀ * u))) (Set.Icc a₁ a₂) :=
      continuous_fejerHat.comp_continuousOn hdiv
    exact ((h1.mul h2).div Complex.continuous_ofReal.continuousOn
      (fun u (hu : u ∈ Set.Icc a₁ a₂) =>
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [hu.1])))).intervalIntegrable_of_Icc ha₂
  have hsplit : (∫ u in (1 : ℝ)..b, g₁ u) - (∫ u in (1 : ℝ)..2, g₂ u) =
      (∫ u in (1 : ℝ)..b, (g₁ u - g₂ u)) - (∫ u in b..2, g₂ u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg₂_int 1 b le_rfl hb1) (hg₂_int b 2 hb1 hb2),
      intervalIntegral.integral_sub hg₁_int (hg₂_int 1 b le_rfl hb1)]; ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have htail : ‖∫ u in b..2, g₂ u‖ ≤ 2 * (r : ℝ) / (n : ℝ) := by
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) (a := b) (b := 2) (f := g₂)
      fun u hu => by
        rw [Set.uIoc_of_le hb2] at hu
        have hu1 : 1 ≤ u := le_trans hb1 hu.1.le
        dsimp only [g₂]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have hexp : ‖Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ))‖ = 1 := by
          rw [show Complex.I * ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ) =
            ((2 * Real.pi * (r : ℝ) / (c₀ * u) : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [hexp, one_mul, div_le_one (by linarith)]
        exact (norm_fejerHat_le_one _).trans hu1
    rw [one_mul, abs_of_nonneg (by linarith)] at hbnd
    refine hbnd.trans ?_
    rw [show 2 - b = 2 * (r : ℝ) / ((n + r : ℕ) : ℝ) by dsimp only [b]; push_cast; field_simp [hnr0.ne']; ring]
    exact div_le_div_of_nonneg_left (by positivity) hn0 (by push_cast; linarith)
  have hmain : ‖∫ u in (1 : ℝ)..b, (g₁ u - g₂ u)‖ ≤ 18 * (r : ℝ) ^ 2 / (n : ℝ) := by
    have hlog := (log_one_add_bounds (x := (r : ℝ) / (n : ℝ)) (by positivity)
      ((div_le_one hn0).mpr (by exact_mod_cast hrn.le))).2
    have hdiv_eq : ((n + r : ℕ) : ℝ) / (n : ℝ) = 1 + (r : ℝ) / (n : ℝ) := by
      push_cast; field_simp [hn0.ne']
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 16 * (r : ℝ) ^ 2 / (n : ℝ))
      (a := (1 : ℝ)) (b := b) (f := fun u => g₁ u - g₂ u) fun u hu => by
      rw [Set.uIoc_of_le hb1] at hu
      have hu1 : 1 ≤ u := hu.1.le
      dsimp only [g₁, g₂, pairKernel]
      rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      set ξ₁ : ℝ := (C / u) * Real.log (((n + r : ℕ) : ℝ) / (n : ℝ))
      set ξ₂ : ℝ := 2 * Real.pi * (r : ℝ) / (c₀ * u)
      have hξ_diff : |ξ₁ - ξ₂| ≤ 8 * (r : ℝ) ^ 2 / (n : ℝ) := by
        have hrew : ξ₁ - ξ₂ = -(2 * Real.pi / (c₀ * u)) * (n : ℝ) *
            ((r : ℝ) / (n : ℝ) - Real.log (1 + (r : ℝ) / (n : ℝ))) := by
          dsimp only [ξ₁, ξ₂, C]; rw [hdiv_eq]; field_simp [hc0.ne', hn0.ne', (show u ≠ 0 by linarith)]; ring
        rw [hrew, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / (c₀ * u)),
          abs_of_nonneg hn0.le]
        have hpi : 2 * Real.pi / (c₀ * u) ≤ 8 := by
          rw [div_le_iff₀ (by positivity)]
          have : 1 ≤ c₀ * u := by nlinarith
          nlinarith [Real.pi_lt_four]
        calc 2 * Real.pi / (c₀ * u) * (n : ℝ) * |(r : ℝ) / (n : ℝ) - Real.log (1 + (r : ℝ) / (n : ℝ))|
            ≤ 8 * (n : ℝ) * ((r : ℝ) / (n : ℝ)) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hpi hn0.le) hlog (abs_nonneg _) (by positivity)
          _ = 8 * (r : ℝ) ^ 2 / (n : ℝ) := by field_simp [hn0.ne']
      have hexp_diff : ‖Complex.exp (Complex.I * (ξ₁ : ℂ)) - Complex.exp (Complex.I * (ξ₂ : ℂ))‖ ≤ |ξ₁ - ξ₂| := by
        have hftc : Complex.exp (Complex.I * (ξ₁ : ℂ)) - Complex.exp (Complex.I * (ξ₂ : ℂ)) =
            ∫ t in ξ₂..ξ₁, Complex.I * Complex.exp (Complex.I * (t : ℂ)) := by
          symm
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
            (fun t _ => by
              have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) (Complex.I * 1) t :=
                (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
              simpa [mul_one, mul_comm] using h1.cexp)
            ((by fun_prop : Continuous _).intervalIntegrable _ _)
        rw [hftc]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := ξ₂) (b := ξ₁)
          (f := fun t : ℝ => Complex.I * Complex.exp (Complex.I * (t : ℂ))) fun t _ => by
            rw [norm_mul, Complex.norm_I, show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
        simpa [one_mul] using hb
      rw [show Complex.I * ((C / u : ℝ) : ℂ) * (Real.log (((n + r : ℕ) : ℝ) / (n : ℝ)) : ℂ) =
          Complex.I * (ξ₁ : ℂ) by dsimp only [ξ₁]; push_cast; ring]
      have hprod_diff : ‖Complex.exp (Complex.I * (ξ₁ : ℂ)) * fejerHat ξ₁ -
          Complex.exp (Complex.I * (ξ₂ : ℂ)) * fejerHat ξ₂‖ ≤ 2 * |ξ₁ - ξ₂| := by
        rw [show Complex.exp (Complex.I * (ξ₁ : ℂ)) * fejerHat ξ₁ -
            Complex.exp (Complex.I * (ξ₂ : ℂ)) * fejerHat ξ₂ =
            (Complex.exp (Complex.I * (ξ₁ : ℂ)) - Complex.exp (Complex.I * (ξ₂ : ℂ))) * fejerHat ξ₁ +
            Complex.exp (Complex.I * (ξ₂ : ℂ)) * (fejerHat ξ₁ - fejerHat ξ₂) by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have he2 : ‖Complex.exp (Complex.I * (ξ₂ : ℂ))‖ = 1 := by
          rw [show Complex.I * (ξ₂ : ℂ) = (ξ₂ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
        have h1 : ‖Complex.exp (Complex.I * (ξ₁ : ℂ)) - Complex.exp (Complex.I * (ξ₂ : ℂ))‖ * ‖fejerHat ξ₁‖ ≤ |ξ₁ - ξ₂| :=
          calc _ ≤ |ξ₁ - ξ₂| * 1 := mul_le_mul hexp_diff (norm_fejerHat_le_one _) (norm_nonneg _) (abs_nonneg _)
            _ = |ξ₁ - ξ₂| := mul_one _
        have h2 : ‖Complex.exp (Complex.I * (ξ₂ : ℂ))‖ * ‖fejerHat ξ₁ - fejerHat ξ₂‖ ≤ |ξ₁ - ξ₂| := by
          rw [he2, one_mul]; exact norm_fejerHat_sub_le ξ₁ ξ₂
        linarith
      calc ‖Complex.exp (Complex.I * (ξ₁ : ℂ)) * fejerHat ξ₁ -
            Complex.exp (Complex.I * (ξ₂ : ℂ)) * fejerHat ξ₂‖ / u
          ≤ (2 * |ξ₁ - ξ₂|) / 1 := div_le_div₀ (by positivity) hprod_diff zero_lt_one hu1
        _ = 2 * |ξ₁ - ξ₂| := div_one _
        _ ≤ 2 * (8 * (r : ℝ) ^ 2 / (n : ℝ)) := by linarith
        _ = 16 * (r : ℝ) ^ 2 / (n : ℝ) := by ring
    have hlen : |b - 1| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hnn : 0 ≤ (r : ℝ) ^ 2 / (n : ℝ) := by positivity
    calc ‖∫ u in (1 : ℝ)..b, (g₁ u - g₂ u)‖
        ≤ 16 * (r : ℝ) ^ 2 / (n : ℝ) * |b - 1| := hbnd
      _ ≤ 16 * (r : ℝ) ^ 2 / (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 16 * ((r : ℝ) ^ 2 / (n : ℝ)) := by ring
      _ ≤ 18 * ((r : ℝ) ^ 2 / (n : ℝ)) := by linarith
      _ = 18 * (r : ℝ) ^ 2 / (n : ℝ) := by ring
  have hr_le_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
    have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    nlinarith
  have h2r : 2 * (r : ℝ) / (n : ℝ) ≤ 2 * (r : ℝ) ^ 2 / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hn0.le
  have hcomb : 18 * (r : ℝ) ^ 2 / (n : ℝ) + 2 * (r : ℝ) ^ 2 / (n : ℝ) = 20 * (r : ℝ) ^ 2 / (n : ℝ) := by ring
  linarith

/-- Indicator integral helper: `∫ t in a..b, indicator (Ico u v) g t` when `a ≤ b`. -/
lemma integral_indicator_Ico_eq {a b u v : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (Set.indicator (Set.Ico u v) g) volume a b ∧
    (a ≤ u → v ≤ b → u ≤ v → ∫ t in a..b, Set.indicator (Set.Ico u v) g t = ∫ t in u..v, g t) ∧
    (v ≤ a ∨ b ≤ u → ∫ t in a..b, Set.indicator (Set.Ico u v) g t = 0) ∧
    (∀ M : ℝ, (∀ t ∈ Set.Icc a b, |g t| ≤ M / t) → 0 < a → 0 < u → u ≤ v →
      |∫ t in a..b, Set.indicator (Set.Ico u v) g t| ≤ M * Real.log (v / u)) := by
  have h_int : IntervalIntegrable (Set.indicator (Set.Ico u v) g) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ico
  refine ⟨h_int, ?_, ?_, ?_⟩
  · intro hau hvb huv
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le huv,
      MeasureTheory.integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
    have hae : (Set.Ico u v ∩ Set.Ioc a b : Set ℝ) =ᵐ[volume] Set.Ioc u v := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u),
        compl_mem_ae_iff.mpr (measure_singleton v)] with t htu htv
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at htu htv
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨lt_of_le_of_ne h1 (Ne.symm htu), h2.le⟩,
        fun ⟨h1, h2⟩ => ⟨⟨h1.le, lt_of_le_of_ne h2 htv⟩, ⟨lt_of_le_of_lt hau h1, h2.trans hvb⟩⟩⟩
    exact MeasureTheory.setIntegral_congr_set hae
  · intro hdisj
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
      Set.indicator_of_notMem (fun hmem => by rcases hdisj with h | h <;> linarith [ht.1, ht.2, hmem.1, hmem.2]) g
  · intro M hM ha0 hu0 huv
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_indicator measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico]
    have hinv_int : IntegrableOn (fun t : ℝ => M / t) (Set.Ico u v ∩ Set.Ioc a b) := by
      have hc : ContinuousOn (fun t : ℝ => M / t) (Set.Icc a b) :=
        continuousOn_const.div continuousOn_id (fun t (ht : t ∈ Set.Icc a b) => ne_of_gt (lt_of_lt_of_le ha0 ht.1))
      exact (hc.integrableOn_Icc).mono_set (Set.inter_subset_right.trans Set.Ioc_subset_Icc_self)
    have hnorm : |∫ t in Set.Ico u v ∩ Set.Ioc a b, g t| ≤ ∫ t in Set.Ico u v ∩ Set.Ioc a b, M / t := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hinv_int ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ico.inter measurableSet_Ioc)] with t ht
      rw [Real.norm_eq_abs]; exact hM t (Set.Ioc_subset_Icc_self ht.2)
    have hMnn : 0 ≤ M := by
      have h1 := hM a ⟨le_rfl, hab⟩
      have h2 := abs_nonneg (g a)
      exact ((div_nonneg_iff.mp (le_trans h2 h1)).resolve_right fun h => by linarith [h.2]).1
    have hinv_uv : IntegrableOn (fun t : ℝ => M / t) (Set.Ioc u v) :=
      ((continuousOn_const.div continuousOn_id (fun t (ht : t ∈ Set.Icc u v) =>
        ne_of_gt (lt_of_lt_of_le hu0 ht.1))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hmono : ∫ t in Set.Ico u v ∩ Set.Ioc a b, M / t ≤ ∫ t in Set.Ioc u v, M / t := by
      have hle_ae : (Set.Ico u v ∩ Set.Ioc a b : Set ℝ) ≤ᵐ[volume] Set.Ioc u v := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u)] with t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
        exact fun hmem => ⟨lt_of_le_of_ne hmem.1.1 (Ne.symm ht), hmem.1.2.le⟩
      exact setIntegral_mono_set hinv_uv
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => div_nonneg hMnn (lt_trans hu0 ht.1).le) hle_ae
    refine hnorm.trans (hmono.trans ?_)
    rw [← intervalIntegral.integral_of_le huv]
    have heq : ∫ t in u..v, M / t = M * Real.log (v / u) := by
      have h1 : (fun t : ℝ => M / t) = fun t : ℝ => M * t⁻¹ := by funext t; rw [div_eq_mul_inv]
      rw [h1, intervalIntegral.integral_const_mul, integral_inv_of_pos hu0 (lt_of_lt_of_le hu0 huv)]
    exact heq.le

/-- Diagonal indicator integrand for the Haar average. -/
def haarDiagFn (c₀ : ℝ) (M : ℕ) (T₀ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M,
    Set.indicator (Set.Ico (Real.pi * (n : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
      (fun T => (((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) / T) T₀

/-- Single-shift `r` indicator integrand for the Haar average. -/
def haarOffFn (c₀ : ℝ) (M r : ℕ) (T₀ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M,
    Set.indicator (Set.Ico (Real.pi * ((n + r : ℕ) : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
      (fun T => ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
        Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T n (n + r)).re / T) T₀

/-- Tail `r > R` indicator integrand for the Haar average. -/
def haarTailFn (c₀ : ℝ) (M R : ℕ) (T₀ : ℝ) : ℝ :=
  2 * ∑ r ∈ Finset.Ioc R M, haarOffFn c₀ M r T₀

/-- Pointwise decomposition of `shellEnergySmooth c₀ T₀ / T₀` on `[X / ω, X]`. -/
lemma haar_pointwise_decomp {c₀ X ω : ℝ} {R : ℕ}
    (hc₀ : 1 ≤ c₀) (hR : 1 ≤ R) (hω : 4 ≤ ω) (hX : 0 < X)
    (hN₁_ge : 4 * ((R : ℝ) + 2) ≤ c₀ * X / (2 * Real.pi * ω)) :
    let M : ℕ := ⌊2 * (c₀ * X / (2 * Real.pi))⌋₊
    ∀ T₀ ∈ Set.Icc (X / ω) X,
      shellEnergySmooth c₀ T₀ / T₀ =
        haarDiagFn c₀ M T₀ + 2 * (∑ r ∈ Finset.Icc 1 R, haarOffFn c₀ M r T₀) + haarTailFn c₀ M R T₀ := by
  intro M T₀ hT₀
  have hc0 : 0 < c₀ := by linarith
  have hω0 : 0 < ω := by linarith
  have hT0 : 0 < T₀ := lt_of_lt_of_le (div_pos hX hω0) hT₀.1
  set N₁ : ℝ := c₀ * X / (2 * Real.pi * ω)
  set N₂ : ℝ := c₀ * X / (2 * Real.pi)
  have hN₁_pos : 0 < N₁ := by dsimp only [N₁]; positivity
  have hN₂_eq : N₂ = N₁ * ω := by dsimp only [N₁, N₂]; field_simp [hω0.ne']
  have hX₁_le_N₂ : c₀ * T₀ / (2 * Real.pi) ≤ c₀ * X / (2 * Real.pi) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT₀.2 hc0.le) (by positivity)
  have hM_ge : ⌊2 * (c₀ * T₀ / (2 * Real.pi))⌋₊ ≤ M := Nat.floor_mono (by linarith)
  have hexp := shellEnergySmooth_expand hT0 hM_ge
  set I := Finset.Ioc ⌊c₀ * T₀ / (2 * Real.pi)⌋₊ ⌊2 * (c₀ * T₀ / (2 * Real.pi))⌋₊
  have hI_iff : ∀ k : ℕ, k ∈ I ↔
      1 ≤ k ∧ k ≤ M ∧ T₀ ∈ Set.Ico (Real.pi * (k : ℝ) / c₀) (2 * Real.pi * (k : ℝ) / c₀) := by
    intro k; simp only [I, Finset.mem_Ioc, Set.mem_Ico]
    constructor
    · intro ⟨hk1, hk2⟩
      have hX₁_nn : 0 ≤ c₀ * T₀ / (2 * Real.pi) := by positivity
      have hk_gt : c₀ * T₀ / (2 * Real.pi) < (k : ℝ) := (Nat.floor_lt hX₁_nn).mp hk1
      have hk_le : (k : ℝ) ≤ 2 * (c₀ * T₀ / (2 * Real.pi)) :=
        le_trans (by exact_mod_cast hk2) (Nat.floor_le (by positivity))
      rw [div_lt_iff₀ (by positivity)] at hk_gt
      rw [show 2 * (c₀ * T₀ / (2 * Real.pi)) = c₀ * T₀ / Real.pi by field_simp [Real.pi_ne_zero],
        le_div_iff₀ Real.pi_pos] at hk_le
      refine ⟨by omega, le_trans hk2 hM_ge, ?_, ?_⟩
      · rw [div_le_iff₀ hc0]; linarith
      · rw [lt_div_iff₀ hc0]; linarith
    · rintro ⟨hk1, _, hlo, hhi⟩
      have hX₁_nn : 0 ≤ c₀ * T₀ / (2 * Real.pi) := by positivity
      have hk_gt : c₀ * T₀ / (2 * Real.pi) < (k : ℝ) := by
        rw [lt_div_iff₀ hc0] at hhi; rw [div_lt_iff₀ (by positivity)]; linarith
      have hk_le : (k : ℝ) ≤ 2 * (c₀ * T₀ / (2 * Real.pi)) := by
        rw [div_le_iff₀ hc0] at hlo
        rw [show 2 * (c₀ * T₀ / (2 * Real.pi)) = c₀ * T₀ / Real.pi by field_simp [Real.pi_ne_zero],
          le_div_iff₀ Real.pi_pos]; linarith
      exact ⟨(Nat.floor_lt hX₁_nn).mpr hk_gt, Nat.le_floor hk_le⟩
  have hsub : I ⊆ Finset.Icc 1 M := fun k hk => by
    rcases (hI_iff k).mp hk with ⟨h1, h2, _⟩; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hdiag_eq : (∑ n ∈ I, ((ArithmeticFunction.moebius n : ℝ) ^ 2) / (n : ℝ)) / T₀ = haarDiagFn c₀ M T₀ := by
    rw [Finset.sum_div]; dsimp only [haarDiagFn]
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun n hn => (Set.indicator_of_mem ((hI_iff n).mp hn).2.2 _).symm
    · intro n hn hnot
      refine Set.indicator_of_notMem (fun hmem => ?_) _
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact hnot ((hI_iff n).mpr ⟨h1, h2, hmem⟩)
  have hpair_eq : ∀ r : ℕ, 1 ≤ r →
      (∑ n ∈ I, if n + r ∈ I then
        ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
          Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T₀ n (n + r)).re
      else 0) / T₀ = haarOffFn c₀ M r T₀ := by
    intro r hr1; rw [Finset.sum_div]; dsimp only [haarOffFn]
    have hcond : ∀ n ∈ Finset.Icc 1 M,
        (n ∈ I ∧ n + r ∈ I) ↔
        T₀ ∈ Set.Ico (Real.pi * ((n + r : ℕ) : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀) := by
      intro n hn; rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
      constructor
      · rintro ⟨hnI, hnrI⟩; exact ⟨((hI_iff (n + r)).mp hnrI).2.2.1, ((hI_iff n).mp hnI).2.2.2⟩
      · intro ⟨hlo, hhi⟩
        have hnI : n ∈ I := (hI_iff n).mpr ⟨hn1, hnM, le_trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n ≤ n + r)) Real.pi_pos.le) hc0.le) hlo, hhi⟩
        have hnr_le : n + r ≤ M := by
          have h1 : ((n + r : ℕ) : ℝ) ≤ 2 * (c₀ * T₀ / (2 * Real.pi)) := by
            rw [div_le_iff₀ hc0] at hlo
            rw [show 2 * (c₀ * T₀ / (2 * Real.pi)) = c₀ * T₀ / Real.pi by field_simp [Real.pi_ne_zero],
              le_div_iff₀ Real.pi_pos]; linarith
          exact le_trans (Nat.le_floor h1) hM_ge
        have hnrI : n + r ∈ I := (hI_iff (n + r)).mpr ⟨by omega, hnr_le, hlo,
          lt_of_lt_of_le hhi (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n ≤ n + r)) (by positivity)) hc0.le)⟩
        exact ⟨hnI, hnrI⟩
    have hrew : ∑ n ∈ I, (if n + r ∈ I then
          ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
            Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T₀ n (n + r)).re else 0) / T₀ =
        ∑ n ∈ Finset.Icc 1 M, if n ∈ I ∧ n + r ∈ I then
          ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
            Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T₀ n (n + r)).re / T₀ else 0 := by
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun n hn => by split_ifs <;> simp_all
      · intro n _ hnot; simp [hnot]
    rw [hrew]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases hc : n ∈ I ∧ n + r ∈ I
    · rw [Set.indicator_of_mem ((hcond n hn).mp hc), ite_eq_left_iff]; intro h; exact absurd hc h
    · rw [Set.indicator_of_notMem (mt (hcond n hn).mpr hc), ite_eq_right_iff]; intro h; exact absurd h hc
  have hR_le_M : R ≤ M := by
    have h1 : (R : ℝ) ≤ N₁ := by linarith
    have h2 : N₁ ≤ 2 * N₂ := by rw [hN₂_eq]; nlinarith
    exact Nat.le_floor (by linarith)
  have hsplit_r : Finset.Icc 1 M = Finset.Icc 1 R ∪ Finset.Ioc R M := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj_r : Disjoint (Finset.Icc 1 R) (Finset.Ioc R M) :=
    Finset.disjoint_left.mpr fun r h1 h2 => by rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
  rw [hexp, add_div, hdiag_eq, mul_div_assoc, Finset.sum_div, hsplit_r, Finset.sum_union hdisj_r]
  have h1 := Finset.sum_congr rfl fun r (hr : r ∈ Finset.Icc 1 R) => hpair_eq r (Finset.mem_Icc.mp hr).1
  have h2 := Finset.sum_congr rfl fun r (hr : r ∈ Finset.Ioc R M) =>
    hpair_eq r (by have := (Finset.mem_Ioc.mp hr).1; omega)
  rw [h1, h2]; dsimp only [haarTailFn]; ring

/-- Tail integral bound `|(1 / log ω) ∫_{X/ω}^X haarTailFn| ≤ 32 c₀² / R`. -/
lemma haar_tail_bound {c₀ X ω : ℝ} {R : ℕ}
    (hc₀ : 1 ≤ c₀) (hR : 1 ≤ R) (hω : 4 ≤ ω) (hX : 0 < X)
    (hN₁_ge : 4 * ((R : ℝ) + 2) ≤ c₀ * X / (2 * Real.pi * ω)) :
    let M : ℕ := ⌊2 * (c₀ * X / (2 * Real.pi))⌋₊
    |(1 / Real.log ω) * ∫ T₀ in (X / ω)..X, haarTailFn c₀ M R T₀| ≤ 32 * c₀ ^ 2 / (R : ℝ) := by
  intro M
  have hc0 : 0 < c₀ := by linarith
  have hω0 : 0 < ω := by linarith
  have hlogω : 0 < Real.log ω := Real.log_pos (by linarith)
  have hXω_pos : 0 < X / ω := div_pos hX hω0
  have hXω_le : X / ω ≤ X := div_le_self hX.le (by linarith)
  set N₁ : ℝ := c₀ * X / (2 * Real.pi * ω)
  have hN₁_pos : 0 < N₁ := by dsimp only [N₁]; positivity
  have hoff_int : ∀ r : ℕ, IntervalIntegrable (haarOffFn c₀ M r) volume (X / ω) X := fun r =>
    intervalIntegrable_finset_sum fun n _ => (integral_indicator_Ico_eq hXω_le
      ((continuousOn_const.mul (Complex.continuous_re.comp (continuous_pairKernel n (n + r))).continuousOn).div
        continuousOn_id (fun T (hT : T ∈ Set.Icc (X / ω) X) => ne_of_gt (lt_of_lt_of_le hXω_pos hT.1)))).1
  have htail_int : IntervalIntegrable (haarTailFn c₀ M R) volume (X / ω) X :=
    (intervalIntegrable_finset_sum fun r _ => hoff_int r).const_mul 2
  have hpt_tail : ∀ T₀ ∈ Set.Icc (X / ω) X, |haarTailFn c₀ M R T₀| ≤ (32 * c₀ ^ 2 / (R : ℝ)) / T₀ := by
    intro T₀ hT₀
    have hT0 : 0 < T₀ := lt_of_lt_of_le hXω_pos hT₀.1
    set X₁ : ℝ := c₀ * T₀ / (2 * Real.pi)
    have hX₁_ge : N₁ ≤ X₁ := by
      dsimp only [N₁, X₁]
      rw [show c₀ * X / (2 * Real.pi * ω) = c₀ * (X / ω) / (2 * Real.pi) by field_simp [hω0.ne', Real.pi_ne_zero]]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT₀.1 hc0.le) (by positivity)
    have hX₁_pos : 0 < X₁ := lt_of_lt_of_le hN₁_pos hX₁_ge
    dsimp only [haarTailFn, haarOffFn]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsum_le : |∑ r ∈ Finset.Ioc R M, ∑ n ∈ Finset.Icc 1 M,
        Set.indicator (Set.Ico (Real.pi * ((n + r : ℕ) : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
          (fun T => ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
            Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T n (n + r)).re / T) T₀| ≤
        ∑ r ∈ Finset.Ioc R M, ((8 * c₀ ^ 2 / (r : ℝ) ^ 2) * (2 / T₀)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
      have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hinner : ∀ n ∈ Finset.Icc 1 M,
          |Set.indicator (Set.Ico (Real.pi * ((n + r : ℕ) : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀))
            (fun T => ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ) /
              Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * (pairKernel T n (n + r)).re / T) T₀| ≤
          if n ∈ Finset.Ioc ⌊X₁⌋₊ ⌊2 * X₁⌋₊ then (8 * c₀ ^ 2 / (r : ℝ) ^ 2) * ((1 / (n : ℝ)) / T₀) else 0 := by
        intro n _
        by_cases hmem : T₀ ∈ Set.Ico (Real.pi * ((n + r : ℕ) : ℝ) / c₀) (2 * Real.pi * (n : ℝ) / c₀)
        · rw [Set.indicator_of_mem hmem]
          have hn_gt : X₁ < (n : ℝ) := by
            have := hmem.2; rw [lt_div_iff₀ hc0] at this; dsimp only [X₁]; rw [div_lt_iff₀ (by positivity)]; linarith
          have hnr_le : ((n + r : ℕ) : ℝ) ≤ 2 * X₁ := by
            have := hmem.1; rw [div_le_iff₀ hc0] at this
            rw [show 2 * X₁ = c₀ * T₀ / Real.pi by dsimp only [X₁]; field_simp [Real.pi_ne_zero],
              le_div_iff₀ Real.pi_pos]; linarith
          have hn_mem : n ∈ Finset.Ioc ⌊X₁⌋₊ ⌊2 * X₁⌋₊ :=
            Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hX₁_pos.le).mpr hn_gt, Nat.le_floor (by push_cast at hnr_le; linarith)⟩
          simp only [hn_mem, ↓reduceIte]
          have hn0 : (0 : ℝ) < (n : ℝ) := lt_trans hX₁_pos hn_gt
          have hlog_ge : (r : ℝ) / (2 * (n : ℝ)) ≤ Real.log (((n + r : ℕ) : ℝ) / (n : ℝ)) := by
            rw [show ((n + r : ℕ) : ℝ) / (n : ℝ) = 1 + (r : ℝ) / (n : ℝ) by push_cast; field_simp [hn0.ne']]
            have h := (log_one_add_bounds (x := (r : ℝ) / (n : ℝ)) (by positivity)
              ((div_le_one hn0).mpr (by push_cast at hnr_le; linarith))).1
            linarith [show (r : ℝ) / (n : ℝ) / 2 = (r : ℝ) / (2 * (n : ℝ)) by ring]
          have hξ_ge : Real.pi * (r : ℝ) / (2 * c₀) ≤ T₀ * Real.log (((n + r : ℕ) : ℝ) / (n : ℝ)) := by
            have hX₂ : (n : ℝ) ≤ c₀ * T₀ / Real.pi := by
              rw [show c₀ * T₀ / Real.pi = 2 * X₁ by dsimp only [X₁]; field_simp [Real.pi_ne_zero]]
              push_cast at hnr_le; linarith
            rw [le_div_iff₀ Real.pi_pos] at hX₂
            have h2 : Real.pi * (r : ℝ) / (2 * c₀) ≤ T₀ * ((r : ℝ) / (2 * (n : ℝ))) := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hr0]
            exact h2.trans (mul_le_mul_of_nonneg_left hlog_ge hT0.le)
          have hξ_pos : 0 < T₀ * Real.log (((n + r : ℕ) : ℝ) / (n : ℝ)) := lt_of_lt_of_le (by positivity) hξ_ge
          have hhat_le : ‖fejerHat (T₀ * Real.log (((n + r : ℕ) : ℝ) / (n : ℝ)))‖ ≤ 8 * c₀ ^ 2 / (r : ℝ) ^ 2 := by
            refine (norm_fejerHat_le_inv_sq hξ_pos.ne').trans ((div_le_div_of_nonneg_left (by norm_num)
              (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) hξ_ge 2)).trans ?_)
            have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
            rw [div_pow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have hscale : (16 : ℝ) * (2 * c₀) ^ 2 * (r : ℝ) ^ 2 = 64 * (c₀ ^ 2 * (r : ℝ) ^ 2) := by ring
            have hrhs_eq : 8 * c₀ ^ 2 * (Real.pi * (r : ℝ)) ^ 2 = 8 * Real.pi ^ 2 * (c₀ ^ 2 * (r : ℝ) ^ 2) := by ring
            rw [hscale, hrhs_eq]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have hpk_le : |(pairKernel T₀ n (n + r)).re| ≤ 8 * c₀ ^ 2 / (r : ℝ) ^ 2 := by
            refine (Complex.abs_re_le_norm _).trans ?_
            unfold pairKernel
            rw [norm_mul, show Complex.I * (T₀ : ℂ) * (Real.log (((n + r : ℕ) : ℝ) / (n : ℝ)) : ℂ) =
              ((T₀ * Real.log (((n + r : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]; exact hhat_le
          have hmu_le : |(ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)| ≤ 1 := by
            rw [abs_mul]; nlinarith [abs_moebius_le_one n, abs_moebius_le_one (n + r),
              abs_nonneg (ArithmeticFunction.moebius n : ℝ)]
          have hsqrt_ge : (n : ℝ) ≤ Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ)) :=
            calc (n : ℝ) = Real.sqrt ((n : ℝ) * (n : ℝ)) := (Real.sqrt_mul_self hn0.le).symm
              _ ≤ Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
                  (show (n : ℝ) ≤ ((n + r : ℕ) : ℝ) by exact_mod_cast (by omega : n ≤ n + r)) hn0.le)
          rw [abs_div, abs_of_pos hT0, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hprod : (|(ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)| /
              Real.sqrt ((n : ℝ) * ((n + r : ℕ) : ℝ))) * |(pairKernel T₀ n (n + r)).re| ≤
              (8 * c₀ ^ 2 / (r : ℝ) ^ 2) * (1 / (n : ℝ)) := by
            rw [mul_comm]
            exact mul_le_mul hpk_le (div_le_div₀ zero_le_one hmu_le hn0 hsqrt_ge) (by positivity) (by positivity)
          calc _ ≤ ((8 * c₀ ^ 2 / (r : ℝ) ^ 2) * (1 / (n : ℝ))) / T₀ := div_le_div_of_nonneg_right hprod hT0.le
            _ = _ := by ring
        · rw [Set.indicator_of_notMem hmem, abs_zero]; split_ifs <;> positivity
      refine (Finset.sum_le_sum hinner).trans ?_
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2)
        fun _ _ _ => by positivity).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinv := sum_Ioc_inv_le_log_any hX₁_pos (by linarith : X₁ ≤ 2 * X₁)
      rw [show (2 * X₁) / X₁ = 2 by field_simp [hX₁_pos.ne']] at hinv
      exact div_le_div_of_nonneg_right (by linarith [Real.log_two_lt_d9]) hT0.le
    have htot : ∑ r ∈ Finset.Ioc R M, ((8 * c₀ ^ 2 / (r : ℝ) ^ 2) * (2 / T₀)) ≤
        (16 * c₀ ^ 2 / (R : ℝ)) / T₀ := by
      have hrew : ∀ r : ℕ, (8 * c₀ ^ 2 / (r : ℝ) ^ 2) * (2 / T₀) =
          (16 * c₀ ^ 2 / T₀) * ((1 : ℝ) / (r : ℝ) ^ 2) := fun r => by ring
      simp_rw [hrew, ← Finset.mul_sum]
      calc (16 * c₀ ^ 2 / T₀) * ∑ r ∈ Finset.Ioc R M, (1 : ℝ) / (r : ℝ) ^ 2
          ≤ (16 * c₀ ^ 2 / T₀) * (1 / (R : ℝ)) := mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hR) (by positivity)
        _ = (16 * c₀ ^ 2 / (R : ℝ)) / T₀ := by ring
    have hmul2 : 2 * ((16 * c₀ ^ 2 / (R : ℝ)) / T₀) = (32 * c₀ ^ 2 / (R : ℝ)) / T₀ := by ring
    linarith
  have hinv_int : IntervalIntegrable (fun T₀ : ℝ => (32 * c₀ ^ 2 / (R : ℝ)) / T₀) volume (X / ω) X :=
    (continuousOn_const.div continuousOn_id (fun T (hT : T ∈ Set.Icc (X / ω) X) =>
      ne_of_gt (lt_of_lt_of_le hXω_pos hT.1))).intervalIntegrable_of_Icc hXω_le
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hlogω)]
  have hnorm : |∫ T₀ in (X / ω)..X, haarTailFn c₀ M R T₀| ≤ ∫ T₀ in (X / ω)..X, (32 * c₀ ^ 2 / (R : ℝ)) / T₀ := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hXω_le).trans ?_
    exact intervalIntegral.integral_mono_on hXω_le htail_int.norm hinv_int fun T₀ hT₀ => by
      rw [Real.norm_eq_abs]; exact hpt_tail T₀ hT₀
  have hval : ∫ T₀ in (X / ω)..X, (32 * c₀ ^ 2 / (R : ℝ)) / T₀ = (32 * c₀ ^ 2 / (R : ℝ)) * Real.log ω := by
    have h1 : (fun T₀ : ℝ => (32 * c₀ ^ 2 / (R : ℝ)) / T₀) = fun T₀ : ℝ => (32 * c₀ ^ 2 / (R : ℝ)) * T₀⁻¹ := by
      funext T₀; rw [div_eq_mul_inv]
    rw [h1, intervalIntegral.integral_const_mul, integral_inv_of_pos hXω_pos hX,
      show X / (X / ω) = ω by field_simp [hX.ne', hω0.ne']]
  calc (1 / Real.log ω) * |∫ T₀ in (X / ω)..X, haarTailFn c₀ M R T₀|
      ≤ (1 / Real.log ω) * ((32 * c₀ ^ 2 / (R : ℝ)) * Real.log ω) :=
        mul_le_mul_of_nonneg_left (hval ▸ hnorm) (by positivity)
    _ = 32 * c₀ ^ 2 / (R : ℝ) := by field_simp [hlogω.ne']

end

/-- Concrete witness: `abs_moebius_le_one` and `interior_pairKernel_approx` instantiate cleanly. -/
example : |(ArithmeticFunction.moebius 6 : ℝ)| ≤ 1 ∧
    ‖(∫ T₀ in (Real.pi * ((10 + 1 : ℕ) : ℝ) / 4)..(2 * Real.pi * (10 : ℝ) / 4),
        pairKernel T₀ 10 (10 + 1) / (T₀ : ℂ)) - offDiagWeight 4 1‖ ≤
      20 * (1 : ℝ) ^ 2 / (10 : ℝ) :=
  ⟨abs_moebius_le_one 6, interior_pairKernel_approx (by norm_num) le_rfl (by omega)⟩

end HardGapBarrier1.ShellLowerBound
