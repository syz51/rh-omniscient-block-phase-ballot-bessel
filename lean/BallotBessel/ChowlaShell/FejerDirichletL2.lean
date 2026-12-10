/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.SquarefreeDiag
import HardGapBarrier1.ShellLowerBound.T3D_HaarFactorizationPart2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fejér-Windowed Dirichlet Polynomial `L²` Bound (`FejerDirichletL2`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional):
- `fejer_dirichlet_l2_bound`: Schur `L²` bound for any Dirichlet polynomial on `Ioc M₁ M₂` against
  `fejerWindow ((t - T₀) / T₀)` with explicit constant `3 + 140 * M₂ / T₀`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-! ## Part 3: Fejér-Windowed Dirichlet Polynomial `L²` Bound (`fejer_dirichlet_l2_bound`) -/

private lemma fejer_pairKernel_integral {T₀ : ℝ} (hT : 0 < T₀) (n m : ℕ) :
    ((1 / T₀ : ℝ) : ℂ) * ∫ t in T₀..(2 * T₀),
        (fejerWindow ((t - T₀) / T₀) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) =
      pairKernel T₀ n m := by
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f := fun t : ℝ => (fejerWindow ((t - T₀) / T₀) : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)))
    (a := (0 : ℝ)) (b := 1) hT.ne' T₀
  have h0 : T₀ * 0 + T₀ = T₀ := by ring
  have h1 : T₀ * 1 + T₀ = 2 * T₀ := by ring
  rw [h0, h1, Complex.real_smul] at hcomp
  have hinv : ((T₀⁻¹ : ℝ) : ℂ) = ((1 / T₀ : ℝ) : ℂ) := by simp [one_div]
  rw [hinv] at hcomp
  rw [← hcomp]; unfold pairKernel fejerHat
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hy : (T₀ * y + T₀ - T₀) / T₀ = y := by field_simp [hT.ne']; ring
  rw [hy]
  have hexp' : Complex.exp (Complex.I * ((T₀ * y + T₀ : ℝ) : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) =
      Complex.exp (Complex.I * (T₀ : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) *
      Complex.exp (Complex.I * ((T₀ * Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * (y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp']; ring

private lemma fejer_dirichlet_norm_sq_eq {T₀ : ℝ} {I : Finset ℕ}
    (hI_pos : ∀ n ∈ I, 1 ≤ n) (a : ℕ → ℂ) (t : ℝ) :
    fejerWindow ((t - T₀) / T₀) *
        ‖∑ n ∈ I, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 =
      ∑ n ∈ I, ∑ m ∈ I,
        (a n * starRingEnd ℂ (a m) *
          ((fejerWindow ((t - T₀) / T₀) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)))).re := by
  have hns : (‖∑ n ∈ I, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 : ℝ) =
      ((∑ n ∈ I, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) *
        starRingEnd ℂ (∑ n ∈ I, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))))).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hns, ← Complex.re_ofReal_mul]
  have hsum : ((fejerWindow ((t - T₀) / T₀) : ℂ) *
        ((∑ n ∈ I, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) *
          starRingEnd ℂ (∑ n ∈ I, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))))) =
      ∑ n ∈ I, ∑ m ∈ I, a n * starRingEnd ℂ (a m) *
        ((fejerWindow ((t - T₀) / T₀) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ))) := by
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hn1 : 1 ≤ n := hI_pos n hn
    have hm1 : 1 ≤ m := hI_pos m hm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hcp_n : (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]; congr 1; ring
    have hcp_m : starRingEnd ℂ ((m : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show m ≠ 0 by omega)),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le, ← Complex.exp_conj]
      congr 1; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [map_mul, hcp_n, hcp_m]
    have hexp_mul : Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) := by
      rw [← Complex.exp_add, Real.log_div hm_pos.ne' hn_pos.ne']; congr 1; push_cast; ring
    calc (fejerWindow ((t - T₀) / T₀) : ℂ) *
          (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) *
            (starRingEnd ℂ (a m) * Complex.exp (Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ))))
        = a n * starRingEnd ℂ (a m) * ((fejerWindow ((t - T₀) / T₀) : ℂ) *
            (Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) *
             Complex.exp (Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hexp_mul]
  rw [hsum, Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ => Complex.re_sum _ _

private lemma re_const_mul_intervalIntegral_eq {T₀ : ℝ} (c : ℂ) (g : ℝ → ℂ)
    (hg : IntervalIntegrable g volume T₀ (2 * T₀))
    (P : ℂ) (hpair : ((1 / T₀ : ℝ) : ℂ) * ∫ t in T₀..(2 * T₀), g t = P) :
    (1 / T₀) * ∫ t in T₀..(2 * T₀), (c * g t).re = (c * P).re := by
  have hfg : IntervalIntegrable (fun t => c * g t) volume T₀ (2 * T₀) := hg.const_mul c
  have hre : ∫ t in T₀..(2 * T₀), (c * g t).re = (∫ t in T₀..(2 * T₀), c * g t).re :=
    Complex.reCLM.intervalIntegral_comp_comm hfg
  rw [hre, intervalIntegral.integral_const_mul, ← Complex.re_ofReal_mul]
  congr 1
  rw [← mul_assoc, mul_comm ((1 / T₀ : ℝ) : ℂ) c, mul_assoc, hpair]

private lemma fejer_dirichlet_l2_term {T₀ : ℝ} (hT : 0 < T₀) (a : ℕ → ℂ) (n m : ℕ) :
    (1 / T₀) * ∫ t in T₀..(2 * T₀),
        (a n * starRingEnd ℂ (a m) *
          ((fejerWindow ((t - T₀) / T₀) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)))).re =
      (a n * starRingEnd ℂ (a m) * pairKernel T₀ n m).re := by
  have hc1 : Continuous (fun t : ℝ => (fejerWindow ((t - T₀) / T₀) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fejerWindow.comp ((continuous_id.sub continuous_const).div_const T₀))
  have hcg : Continuous (fun t : ℝ => (fejerWindow ((t - T₀) / T₀) : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ))) :=
    hc1.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  exact re_const_mul_intervalIntegral_eq (a n * starRingEnd ℂ (a m)) _
    (hcg.intervalIntegrable T₀ (2 * T₀)) (pairKernel T₀ n m) (fejer_pairKernel_integral hT n m)

private lemma fejer_dirichlet_l2_expand {T₀ : ℝ} (hT : 0 < T₀) {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁)
    {I : Finset ℕ} (hI : I ⊆ Finset.Ioc M₁ M₂) (a : ℕ → ℂ) :
    (1 / T₀) * ∫ t in T₀..(2 * T₀),
        fejerWindow ((t - T₀) / T₀) *
          ‖∑ n ∈ I, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 =
      (∑ n ∈ I, ∑ m ∈ I, a n * starRingEnd ℂ (a m) * pairKernel T₀ n m).re := by
  have hI_pos : ∀ n ∈ I, 1 ≤ n := fun n hn => by have := (Finset.mem_Ioc.mp (hI hn)).1; omega
  simp_rw [fejer_dirichlet_norm_sq_eq hI_pos a]
  have hc1 : Continuous (fun t : ℝ => (fejerWindow ((t - T₀) / T₀) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fejerWindow.comp ((continuous_id.sub continuous_const).div_const T₀))
  have hcont_term : ∀ n ∈ I, ∀ m ∈ I, Continuous (fun t : ℝ =>
      (a n * starRingEnd ℂ (a m) * ((fejerWindow ((t - T₀) / T₀) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)))).re) :=
    fun n _ m _ => Complex.continuous_re.comp (continuous_const.mul (hc1.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))))
  rw [intervalIntegral_finset_sum_normed fun n hn =>
    intervalIntegrable_finset_sum_normed fun m hm => (hcont_term n hn m hm).intervalIntegrable _ _,
    Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [intervalIntegral_finset_sum_normed fun m hm => (hcont_term n hn m hm).intervalIntegrable _ _,
    Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun m _ => fejer_dirichlet_l2_term hT a n m

/-- **Schur `L²` Bound for Fejér-Windowed Dirichlet Polynomials (`fejer_dirichlet_l2_bound`):**
For `0 < T₀`, `1 ≤ M₁ ≤ M₂`, `I ⊆ Finset.Ioc M₁ M₂`, and any `a : ℕ → ℂ`:
`(1 / T₀) * ∫ t in T₀..(2 * T₀), fejerWindow ((t - T₀) / T₀) * ‖∑ n ∈ I, a n * (n : ℂ) ^ (-(Complex.I * t))‖ ^ 2 ≤
  (3 + 140 * (M₂ : ℝ) / T₀) * ∑ n ∈ I, ‖a n‖ ^ 2`. -/
theorem fejer_dirichlet_l2_bound {T₀ : ℝ} (hT : 0 < T₀) {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁)
    {I : Finset ℕ} (hI : I ⊆ Finset.Ioc M₁ M₂) (a : ℕ → ℂ) :
    (1 / T₀) * ∫ t in T₀..(2 * T₀),
        fejerWindow ((t - T₀) / T₀) *
          ‖∑ n ∈ I, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
      (3 + 140 * (M₂ : ℝ) / T₀) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hI_pos : ∀ n ∈ I, 1 ≤ n := fun n hn => by have := (Finset.mem_Ioc.mp (hI hn)).1; omega
  have hI_le : ∀ n ∈ I, n ≤ M₂ := fun n hn => (Finset.mem_Ioc.mp (hI hn)).2
  have hexp := fejer_dirichlet_l2_expand hT hM₁ hI a
  -- Step 2: Schur's test + row sum bound `≤ 3 + 140 * M₂ / T₀`
  have hnorm_pair : ∀ n m : ℕ, ‖pairKernel T₀ n m‖ = ‖fejerHat (T₀ * Real.log ((m : ℝ) / (n : ℝ)))‖ := fun n m => by
    unfold pairKernel
    rw [norm_mul, show Complex.I * (T₀ : ℂ) * (Real.log ((m : ℝ) / (n : ℝ)) : ℂ) =
      ((T₀ * Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hnorm_symm : ∀ n ∈ I, ∀ m ∈ I, ‖pairKernel T₀ m n‖ = ‖pairKernel T₀ n m‖ := fun n hn m hm => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hI_pos n hn)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hI_pos m hm)
    rw [hnorm_pair, hnorm_pair, Real.log_div hn_pos.ne' hm_pos.ne', Real.log_div hm_pos.ne' hn_pos.ne',
      show T₀ * (Real.log (n : ℝ) - Real.log (m : ℝ)) = -(T₀ * (Real.log (m : ℝ) - Real.log (n : ℝ))) by ring,
      fejerHat_neg, Complex.norm_conj]
  have hrow : ∀ n ∈ I, ∑ m ∈ I, ‖pairKernel T₀ n m‖ ≤ 3 + 140 * (M₂ : ℝ) / T₀ := fun n hn => by
    set K_cut : ℕ := ⌊2 * (M₂ : ℝ) / T₀⌋₊ + 1
    have hK_ge1 : 1 ≤ K_cut := by omega
    have hK_gt : 2 * (M₂ : ℝ) / T₀ < (K_cut : ℝ) := by
      have := Nat.lt_floor_add_one (2 * (M₂ : ℝ) / T₀); push_cast [K_cut]; linarith
    have hK_le : (K_cut : ℝ) ≤ 2 * (M₂ : ℝ) / T₀ + 1 := by
      have := Nat.floor_le (show 0 ≤ 2 * (M₂ : ℝ) / T₀ by positivity); push_cast [K_cut]; linarith
    let Near := I.filter (fun m => Nat.dist m n < K_cut)
    let Far := I.filter (fun m => K_cut ≤ Nat.dist m n)
    have hpart : ∑ m ∈ I, ‖pairKernel T₀ n m‖ =
        (∑ m ∈ Near, ‖pairKernel T₀ n m‖) + (∑ m ∈ Far, ‖pairKernel T₀ n m‖) := by
      rw [← Finset.sum_filter_add_sum_filter_not I (fun m => Nat.dist m n < K_cut)]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp [Far]
    have hnear_bd : ∑ m ∈ Near, ‖pairKernel T₀ n m‖ ≤ 3 + 4 * (M₂ : ℝ) / T₀ := by
      have hcard_near : Near.card ≤ 2 * K_cut + 1 := by
        have hsub : Near ⊆ Finset.Icc (n - K_cut) (n + K_cut) := fun m hm => by
          have hd := (Finset.mem_filter.mp hm).2
          rw [Nat.dist_eq_max_sub_min] at hd
          refine Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      calc ∑ m ∈ Near, ‖pairKernel T₀ n m‖
          ≤ ∑ _m ∈ Near, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
              rw [hnorm_pair]; exact norm_fejerHat_le_one _
        _ = (Near.card : ℝ) := by simp
        _ ≤ (2 * K_cut + 1 : ℕ) := by exact_mod_cast hcard_near
        _ ≤ 3 + 4 * (M₂ : ℝ) / T₀ := by
            push_cast
            have h4 : 4 * (M₂ : ℝ) / T₀ = 2 * (2 * (M₂ : ℝ) / T₀) := by ring
            linarith
    have hfar_term : ∀ m ∈ Far, ‖pairKernel T₀ n m‖ ≤
        16 * ((M₂ : ℝ) / T₀) ^ 2 * ((1 : ℝ) / ((Nat.dist m n : ℝ) ^ 2)) := fun m hm => by
      have hmI : m ∈ I := (Finset.mem_filter.mp hm).1
      have hdist_ge : K_cut ≤ Nat.dist m n := (Finset.mem_filter.mp hm).2
      have hdist_pos : (0 : ℝ) < (Nat.dist m n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hI_pos n hn)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hI_pos m hmI)
      have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := lt_of_lt_of_le hn_pos (by exact_mod_cast hI_le n hn)
      -- Elementary `|log (m / n)| ≥ |m - n| / M₂`
      have hlog_ge : (Nat.dist m n : ℝ) / (M₂ : ℝ) ≤ |Real.log ((m : ℝ) / (n : ℝ))| := by
        rcases lt_trichotomy m n with hlt | heq | hgt
        · have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
          have hd_eq : (Nat.dist m n : ℝ) = (n : ℝ) - (m : ℝ) := by
            rw [Nat.dist_eq_max_sub_min, max_eq_right hlt.le, min_eq_left hlt.le, Nat.cast_sub hlt.le]
          have h2 : (Nat.dist m n : ℝ) / (n : ℝ) ≤ -Real.log ((m : ℝ) / (n : ℝ)) := by
            rw [hd_eq, sub_div, div_self hn_pos.ne']; linarith
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_pos (by exact_mod_cast hI_le n hn)).trans
            (h2.trans (neg_le_abs _))
        · subst heq; simp only [Nat.dist_self, nonpos_iff_eq_zero] at hdist_ge; omega
        · have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
          have hlog_neg : Real.log ((n : ℝ) / (m : ℝ)) = -Real.log ((m : ℝ) / (n : ℝ)) := by
            rw [Real.log_div hn_pos.ne' hm_pos.ne', Real.log_div hm_pos.ne' hn_pos.ne']; ring
          rw [hlog_neg] at h1
          have hd_eq : (Nat.dist m n : ℝ) = (m : ℝ) - (n : ℝ) := by
            rw [Nat.dist_eq_max_sub_min, max_eq_left hgt.le, min_eq_right hgt.le, Nat.cast_sub hgt.le]
          have h2 : (Nat.dist m n : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
            rw [hd_eq, sub_div, div_self hm_pos.ne']; linarith
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_pos (by exact_mod_cast hI_le m hmI)).trans
            (h2.trans (le_abs_self _))
      have hξ_ge : T₀ * (Nat.dist m n : ℝ) / (M₂ : ℝ) ≤ |T₀ * Real.log ((m : ℝ) / (n : ℝ))| := by
        rw [abs_mul, abs_of_pos hT, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hlog_ge hT.le
      have hξ_ne : T₀ * Real.log ((m : ℝ) / (n : ℝ)) ≠ 0 := by
        have : 0 < |T₀ * Real.log ((m : ℝ) / (n : ℝ))| := lt_of_lt_of_le (by positivity) hξ_ge
        exact abs_pos.mp this
      rw [hnorm_pair]
      calc ‖fejerHat (T₀ * Real.log ((m : ℝ) / (n : ℝ)))‖
          ≤ 16 / (T₀ * Real.log ((m : ℝ) / (n : ℝ))) ^ 2 := norm_fejerHat_le_inv_sq hξ_ne
        _ = 16 / |T₀ * Real.log ((m : ℝ) / (n : ℝ))| ^ 2 := by rw [sq_abs]
        _ ≤ 16 / (T₀ * (Nat.dist m n : ℝ) / (M₂ : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hξ_ge 2)
        _ = 16 * ((M₂ : ℝ) / T₀) ^ 2 * ((1 : ℝ) / ((Nat.dist m n : ℝ) ^ 2)) := by
            field_simp [hT.ne', hM₂_pos.ne', hdist_pos.ne']
    have hfar_bd : ∑ m ∈ Far, ‖pairKernel T₀ n m‖ ≤ 64 * (M₂ : ℝ) / T₀ := by
      have hsum_fib : ∑ m ∈ Far, (1 : ℝ) / (Nat.dist m n : ℝ) ^ 2 ≤
          2 * ∑ r ∈ Finset.Icc K_cut M₂, (1 : ℝ) / (r : ℝ) ^ 2 := by
        have hsub : Far ⊆ (Finset.Icc K_cut M₂).biUnion (fun r => ({n + r, n - r} : Finset ℕ)) := fun m hm => by
          have hmI := (Finset.mem_filter.mp hm).1
          have hge := (Finset.mem_filter.mp hm).2
          have hle : Nat.dist m n ≤ M₂ := by
            have := hI_le n hn; have := hI_le m hmI
            rw [Nat.dist_eq_max_sub_min]; omega
          refine Finset.mem_biUnion.mpr ⟨Nat.dist m n, Finset.mem_Icc.mpr ⟨hge, hle⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rw [Nat.dist_eq_max_sub_min]; omega
        calc ∑ m ∈ Far, (1 : ℝ) / (Nat.dist m n : ℝ) ^ 2
            ≤ ∑ r ∈ Finset.Icc K_cut M₂, ∑ m ∈ ({n + r, n - r} : Finset ℕ),
                (if Nat.dist m n = r then (1 : ℝ) / (r : ℝ) ^ 2 else 0) := by
              -- Split `Far` by `r = Nat.dist m n ∈ Finset.Icc K_cut M₂`
              have hpart_r : Far = (Finset.Icc K_cut M₂).biUnion (fun r => Far.filter (fun m => Nat.dist m n = r)) := by
                ext m; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
                constructor
                · intro hm
                  have hmI := (Finset.mem_filter.mp hm).1
                  have hge := (Finset.mem_filter.mp hm).2
                  have hle : Nat.dist m n ≤ M₂ := by
                    have := hI_le n hn; have := hI_le m hmI; rw [Nat.dist_eq_max_sub_min]; omega
                  exact ⟨Nat.dist m n, ⟨hge, hle⟩, hm, rfl⟩
                · rintro ⟨_, _, hm, _⟩; exact hm
              have hdisj_r : Set.PairwiseDisjoint (Finset.Icc K_cut M₂ : Set ℕ)
                  (fun r => Far.filter (fun m => Nat.dist m n = r)) := fun r₁ _ r₂ _ hne =>
                Finset.disjoint_left.mpr fun m h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
              rw [hpart_r, Finset.sum_biUnion hdisj_r]
              refine Finset.sum_le_sum fun r _ => ?_
              have hsub_r : Far.filter (fun m => Nat.dist m n = r) ⊆ ({n + r, n - r} : Finset ℕ) := fun m hm => by
                have heq := (Finset.mem_filter.mp hm).2
                simp only [Finset.mem_insert, Finset.mem_singleton]; rw [Nat.dist_eq_max_sub_min] at heq; omega
              calc ∑ m ∈ Far.filter (fun m => Nat.dist m n = r), (1 : ℝ) / (Nat.dist m n : ℝ) ^ 2
                  = ∑ m ∈ Far.filter (fun m => Nat.dist m n = r), (if Nat.dist m n = r then (1 : ℝ) / (r : ℝ) ^ 2 else 0) :=
                    Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2]; simp
                _ ≤ ∑ m ∈ ({n + r, n - r} : Finset ℕ), (if Nat.dist m n = r then (1 : ℝ) / (r : ℝ) ^ 2 else 0) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ => by split_ifs <;> positivity
          _ ≤ ∑ r ∈ Finset.Icc K_cut M₂, 2 * ((1 : ℝ) / (r : ℝ) ^ 2) := Finset.sum_le_sum fun r _ => by
              calc _ ≤ ∑ _m ∈ ({n + r, n - r} : Finset ℕ), ((1 : ℝ) / (r : ℝ) ^ 2) :=
                    Finset.sum_le_sum fun _ _ => by split_ifs; exact le_rfl; positivity
                _ = (({n + r, n - r} : Finset ℕ).card : ℝ) * ((1 : ℝ) / (r : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ 2 * ((1 : ℝ) / (r : ℝ) ^ 2) := by
                    have hcard2 : ({n + r, n - r} : Finset ℕ).card ≤ 2 := Finset.card_le_two
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (by positivity)
          _ = 2 * ∑ r ∈ Finset.Icc K_cut M₂, (1 : ℝ) / (r : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      have htail_Icc : ∑ r ∈ Finset.Icc K_cut M₂, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 2 / (K_cut : ℝ) := by
        have hinv2 : Summable (fun r : ℕ => (1 : ℝ) / (r : ℝ) ^ 2) := by
          simp only [one_div]; exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
        have hs : Summable (fun r : ℕ => if K_cut - 1 < r then (1 : ℝ) / (r : ℝ) ^ 2 else 0) :=
          Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity)
            (fun r => by split_ifs; exact le_rfl; positivity) hinv2
        have h1 : ∑ r ∈ Finset.Icc K_cut M₂, (1 : ℝ) / (r : ℝ) ^ 2 =
            ∑ r ∈ Finset.Icc K_cut M₂, (if K_cut - 1 < r then (1 : ℝ) / (r : ℝ) ^ 2 else 0) :=
          Finset.sum_congr rfl fun r hr => by
            have hlt : K_cut - 1 < r := by have := (Finset.mem_Icc.mp hr).1; omega
            simp [hlt]
        rw [h1]
        have h2 := hs.sum_le_tsum (Finset.Icc K_cut M₂) (fun r _ => by split_ifs <;> positivity)
        have h3 := tsum_inv_sq_tail_le (K_cut - 1)
        have hcast : ((K_cut - 1 : ℕ) : ℝ) + 1 = (K_cut : ℝ) := by
          rw [Nat.cast_sub hK_ge1]; push_cast; ring
        rw [hcast] at h3; exact h2.trans h3
      have hM₂_nn : (0 : ℝ) ≤ (M₂ : ℝ) := Nat.cast_nonneg M₂
      calc ∑ m ∈ Far, ‖pairKernel T₀ n m‖
          ≤ ∑ m ∈ Far, 16 * ((M₂ : ℝ) / T₀) ^ 2 * ((1 : ℝ) / (Nat.dist m n : ℝ) ^ 2) :=
            Finset.sum_le_sum hfar_term
        _ = 16 * ((M₂ : ℝ) / T₀) ^ 2 * ∑ m ∈ Far, (1 : ℝ) / (Nat.dist m n : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ 16 * ((M₂ : ℝ) / T₀) ^ 2 * (2 * (2 / (K_cut : ℝ))) :=
            mul_le_mul_of_nonneg_left (hsum_fib.trans (mul_le_mul_of_nonneg_left htail_Icc (by norm_num))) (by positivity)
        _ = 64 * ((M₂ : ℝ) / T₀) ^ 2 / (K_cut : ℝ) := by ring
        _ ≤ 64 * (M₂ : ℝ) / T₀ := by
            by_cases hM0 : (M₂ : ℝ) = 0
            · simp [hM0]
            · have hM_pos : (0 : ℝ) < (M₂ : ℝ) := lt_of_le_of_ne hM₂_nn (Ne.symm hM0)
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K_cut : ℝ))]
              calc 64 * ((M₂ : ℝ) / T₀) ^ 2 = 32 * ((M₂ : ℝ) / T₀) * (2 * (M₂ : ℝ) / T₀) := by ring
                _ ≤ 32 * ((M₂ : ℝ) / T₀) * (K_cut : ℝ) := mul_le_mul_of_nonneg_left hK_gt.le (by positivity)
                _ ≤ 64 * (M₂ : ℝ) / T₀ * (K_cut : ℝ) := by
                    have h32 : 32 * ((M₂ : ℝ) / T₀) ≤ 64 * (M₂ : ℝ) / T₀ := by
                      have h64 : 64 * (M₂ : ℝ) / T₀ = 64 * ((M₂ : ℝ) / T₀) := by ring
                      linarith [show (0 : ℝ) ≤ (M₂ : ℝ) / T₀ by positivity]
                    exact mul_le_mul_of_nonneg_right h32 (by positivity)
    have hnn_mt : (0 : ℝ) ≤ (M₂ : ℝ) / T₀ := by positivity
    linarith [hpart, hnear_bd, hfar_bd,
      show 4 * (M₂ : ℝ) / T₀ = 4 * ((M₂ : ℝ) / T₀) by ring,
      show 64 * (M₂ : ℝ) / T₀ = 64 * ((M₂ : ℝ) / T₀) by ring,
      show 140 * (M₂ : ℝ) / T₀ = 140 * ((M₂ : ℝ) / T₀) by ring]
  rw [hexp]
  calc (∑ n ∈ I, ∑ m ∈ I, a n * starRingEnd ℂ (a m) * pairKernel T₀ n m).re
      ≤ ‖∑ n ∈ I, ∑ m ∈ I, a n * starRingEnd ℂ (a m) * pairKernel T₀ n m‖ := Complex.re_le_norm _
    _ ≤ ∑ n ∈ I, ∑ m ∈ I, ‖a n * starRingEnd ℂ (a m) * pairKernel T₀ n m‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ n ∈ I, ∑ m ∈ I, ((‖a n‖ ^ 2 + ‖a m‖ ^ 2) / 2) * ‖pairKernel T₀ n m‖ :=
        Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => by
          rw [norm_mul, norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖a n‖ - ‖a m‖)]) (norm_nonneg _)
    _ = (1 / 2 : ℝ) * (∑ n ∈ I, ‖a n‖ ^ 2 * ∑ m ∈ I, ‖pairKernel T₀ n m‖) +
        (1 / 2 : ℝ) * (∑ m ∈ I, ‖a m‖ ^ 2 * ∑ n ∈ I, ‖pairKernel T₀ m n‖) := by
        have h1 : ∀ n ∈ I, ∑ m ∈ I, ((‖a n‖ ^ 2 + ‖a m‖ ^ 2) / 2) * ‖pairKernel T₀ n m‖ =
            (1 / 2 : ℝ) * (‖a n‖ ^ 2 * ∑ m ∈ I, ‖pairKernel T₀ n m‖) +
            (1 / 2 : ℝ) * (∑ m ∈ I, ‖a m‖ ^ 2 * ‖pairKernel T₀ n m‖) := fun n _ => by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        congr 2; refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n hn => by rw [hnorm_symm n hn m hm]
    _ ≤ (1 / 2 : ℝ) * (∑ n ∈ I, ‖a n‖ ^ 2 * (3 + 140 * (M₂ : ℝ) / T₀)) +
        (1 / 2 : ℝ) * (∑ m ∈ I, ‖a m‖ ^ 2 * (3 + 140 * (M₂ : ℝ) / T₀)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hrow n hn) (sq_nonneg _)) (by norm_num))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hrow m hm) (sq_nonneg _)) (by norm_num))
    _ = (3 + 140 * (M₂ : ℝ) / T₀) * ∑ n ∈ I, ‖a n‖ ^ 2 := by rw [← Finset.sum_mul]; ring


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `fejer_dirichlet_l2_bound` on empty index set `I = ∅` at `T₀ = 1`. -/
example :
    (1 / (1 : ℝ)) * ∫ t in (1 : ℝ)..(2 * 1),
        fejerWindow ((t - 1) / 1) *
          ‖∑ n ∈ (∅ : Finset ℕ), (1 : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
      (3 + 140 * ((2 : ℕ) : ℝ) / 1) * ∑ _n ∈ (∅ : Finset ℕ), ‖(1 : ℂ)‖ ^ 2 :=
  fejer_dirichlet_l2_bound (by norm_num) (M₁ := 1) (M₂ := 2) (by norm_num) (Finset.empty_subset _) _

end BallotBessel.ChowlaShell
