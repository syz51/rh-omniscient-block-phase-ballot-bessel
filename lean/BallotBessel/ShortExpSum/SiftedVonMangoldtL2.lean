/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HardGapBarrier1.ShellLowerBound.T3D_MR_HalaszMuChiPart1a
import BallotBessel.ShortExpSum.SiftedLSeries

/-!
# Weighted `L²` Bound for Sifted `LSeries (siftedVonMangoldt E · χ)` (`SiftedVonMangoldtL2`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) exact `O(1 / (σ - 1))` weighted
`L²` bound `weighted_sifted_vonMangoldt_l2_bound` for `LSeries (fun n => (siftedVonMangoldt E n : ℂ) * χ n)`
uniformly in `E`, `q`, `χ`, `u`, `K`, via Gallagher + Chebyshev `ψ`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter
open Foundations.LibANTGL1
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

/-- Exact `O(1/(σ-1))` unit-interval `L²` bound for `LSeries (siftedVonMangoldt E · χ)` (`1 < σ ≤ 2`). -/
theorem unit_interval_sifted_vonMangoldt_l2_bound :
    ∃ C_Λ : ℝ, 0 < C_Λ ∧
      ∀ (E : Finset ℕ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ : ℝ),
        1 < σ → σ ≤ 2 → ∀ (t₀ : ℝ),
          ∫ t in Set.Icc (t₀ - 1) (t₀ + 1),
              ‖LSeries (fun n => (siftedVonMangoldt E n : ℂ) * χ n) ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
            C_Λ / (σ - 1) := by
  obtain ⟨c₀, δ, hc₀, hδ, hlow⟩ := Expdb.L2Bump.bumpFourier_lower_bound
  set S : ℝ := 1 / δ
  have hS : 0 < S := one_div_pos.mpr hδ
  have hB_ex : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, |Expdb.L2Bump.bump x| ≤ B := by
    obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := -(1 / 4 : ℝ)) (b := 1 / 4)).exists_bound_of_continuousOn
      Expdb.L2Bump.bump_smooth.continuous.continuousOn
    refine ⟨max B₀ 1, by positivity, fun x => ?_⟩
    by_cases hx : Expdb.L2Bump.bump x = 0
    · rw [hx, abs_zero]; positivity
    · have h1 : |Expdb.L2Bump.bump x| ≤ B₀ := by
        simpa [Real.norm_eq_abs] using hB₀ x (abs_le.mp (Expdb.L2Bump.bump_supp x hx))
      exact h1.trans (le_max_left _ _)
  obtain ⟨B, hB, hB_le⟩ := hB_ex
  set E₀ : ℝ := Real.exp (Real.pi / S)
  set K₀ : ℝ := B * (Real.log 4 + 4) * E₀
  set C_Λ : ℝ := (S / c₀) * K₀ ^ 2 * (S / (4 * Real.pi)) * Real.exp (2 * Real.pi / S)
  refine ⟨C_Λ, by positivity, fun E q _ χ σ hσ1 hσ2 t₀ => ?_⟩
  let a : ℕ → ℂ := fun n => (siftedVonMangoldt E n : ℂ) * χ n
  have ha_sum : LSeriesSummable a (σ : ℂ) := by
    have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ1)
    refine hΛ.norm.of_norm_bounded fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, a, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (siftedVonMangoldt_nonneg E n),
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have h1 : siftedVonMangoldt E n * ‖χ n‖ ≤ ArithmeticFunction.vonMangoldt n :=
        (mul_le_of_le_one_right (siftedVonMangoldt_nonneg E n) (norm_dirichletChar_le_one χ n)).trans (siftedVonMangoldt_le E n)
      exact div_le_div_of_nonneg_right h1 (norm_nonneg _)
  let c : ℕ → ℂ := fun n => a n * (n : ℂ) ^ (-(σ : ℂ) - (t₀ : ℂ) * I)
  have hfin_bd : ∀ N : ℕ, ∫ t in Set.Icc (-1 : ℝ) 1, ‖dirichletPoly N c t‖ ^ 2 ≤ C_Λ / (σ - 1) := by
    intro N
    have hgal := gallagher_smooth_l2_bound hc₀ hδ hlow N zero_lt_one c
    set α : ℝ := 4 * Real.pi * (σ - 1) / S
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    have hpt : ∀ x : ℝ, ‖gallagherSchwartz N S c x‖ ^ 2 ≤
        (Set.Ici (-(1 / 4 : ℝ))).indicator (fun y : ℝ => K₀ ^ 2 * Real.exp (-α * (y - 1 / 4))) x := by
      intro x
      by_cases hx : -(1 / 4 : ℝ) ≤ x
      · rw [Set.indicator_of_mem hx, gallagherSchwartz_apply]
        set A : ℝ := Real.exp ((2 * Real.pi / S) * (x - 1 / 4))
        have hA_pos : 0 < A := Real.exp_pos _
        have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, c n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ)‖ ≤
            K₀ * A ^ (1 - σ) := by
          have htri := norm_sum_le (Finset.Icc 1 N) (fun n => c n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ))
          let act : Finset ℕ := (Finset.Icc 1 N).filter (fun n =>
            Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) ≠ 0)
          have hsub_sum : ∑ n ∈ Finset.Icc 1 N, ‖c n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ)‖ =
              ∑ n ∈ act, ‖c n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ)‖ := by
            rw [← Finset.sum_subset (Finset.filter_subset (fun n : ℕ =>
              Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) ≠ 0) (Finset.Icc 1 N))]
            intro n hn hnot
            have h0 : Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hn, hne⟩)
            simp [h0]
          rw [hsub_sum] at htri
          have hterm_le : ∀ n ∈ act, ‖c n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ)‖ ≤
              B * A ^ (-σ) * ArithmeticFunction.vonMangoldt n := fun n hn => by
            have hm := Finset.mem_filter.mp hn
            have hn_pos_nat : 0 < n := by have := (Finset.mem_Icc.mp hm.1).1; omega
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
            have hsupp := abs_le.mp (Expdb.L2Bump.bump_supp _ hm.2)
            have hA_le_n : A ≤ (n : ℝ) := by
              have hlog_ge : (2 * Real.pi / S) * (x - 1 / 4) ≤ Real.log (n : ℝ) := by
                have h1 : x - 1 / 4 ≤ S * (Real.log (n : ℝ) / (2 * Real.pi)) := by linarith [hsupp.2]
                have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi / S)
                have h3 : 2 * Real.pi / S * (S * (Real.log (n : ℝ) / (2 * Real.pi))) = Real.log (n : ℝ) := by
                  field_simp [hS.ne', Real.pi_ne_zero]
                linarith
              have hexp := Real.exp_le_exp.mpr hlog_ge
              rwa [Real.exp_log hn_pos] at hexp
            have hcn : ‖c n‖ ≤ ArithmeticFunction.vonMangoldt n * A ^ (-σ) := by
              dsimp only [c, a]
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (siftedVonMangoldt_nonneg E n),
                Complex.norm_natCast_cpow_of_pos hn_pos_nat]
              have hre : (-(σ : ℂ) - (t₀ : ℂ) * I).re = -σ := by simp
              rw [hre]
              have hrp : (n : ℝ) ^ (-σ) ≤ A ^ (-σ) := by
                rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hA_pos.le]
                exact inv_anti₀ (Real.rpow_pos_of_pos hA_pos σ) (Real.rpow_le_rpow hA_pos.le hA_le_n (by linarith))
              have h1 : siftedVonMangoldt E n * ‖χ n‖ ≤ ArithmeticFunction.vonMangoldt n :=
                (mul_le_of_le_one_right (siftedVonMangoldt_nonneg E n) (norm_dirichletChar_le_one χ n)).trans (siftedVonMangoldt_le E n)
              exact mul_le_mul h1 hrp (by positivity) ArithmeticFunction.vonMangoldt_nonneg
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc ‖c n‖ * |Expdb.L2Bump.bump _| ≤ (ArithmeticFunction.vonMangoldt n * A ^ (-σ)) * B :=
                  mul_le_mul hcn (hB_le _) (abs_nonneg _) (by positivity)
              _ = B * A ^ (-σ) * ArithmeticFunction.vonMangoldt n := by ring
          have hact_sub : act ⊆ Finset.Icc 0 ⌊E₀ * A⌋₊ := fun n hn => by
            have hm := Finset.mem_filter.mp hn
            have hn_pos_nat : 0 < n := by have := (Finset.mem_Icc.mp hm.1).1; omega
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
            have hsupp := abs_le.mp (Expdb.L2Bump.bump_supp _ hm.2)
            have hn_le_EA : (n : ℝ) ≤ E₀ * A := by
              have hlog_le : Real.log (n : ℝ) ≤ (2 * Real.pi / S) * (x + 1 / 4) := by
                have h1 : S * (Real.log (n : ℝ) / (2 * Real.pi)) ≤ x + 1 / 4 := by linarith [hsupp.1]
                have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi / S)
                have h3 : 2 * Real.pi / S * (S * (Real.log (n : ℝ) / (2 * Real.pi))) = Real.log (n : ℝ) := by
                  field_simp [hS.ne', Real.pi_ne_zero]
                linarith
              have hexp := Real.exp_le_exp.mpr hlog_le
              rw [Real.exp_log hn_pos] at hexp
              have hEA : Real.exp ((2 * Real.pi / S) * (x + 1 / 4)) = E₀ * A := by
                dsimp only [E₀, A]; rw [← Real.exp_add]; congr 1; ring
              linarith
            exact Finset.mem_Icc.mpr ⟨Nat.zero_le n, (Nat.le_floor_iff (by positivity)).mpr hn_le_EA⟩
          have hpsi : ∑ n ∈ act, ArithmeticFunction.vonMangoldt n ≤ (Real.log 4 + 4) * (E₀ * A) := by
            calc ∑ n ∈ act, ArithmeticFunction.vonMangoldt n
                ≤ ∑ n ∈ Finset.Icc 0 ⌊E₀ * A⌋₊, ArithmeticFunction.vonMangoldt n :=
                  Finset.sum_le_sum_of_subset_of_nonneg hact_sub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
              _ = Chebyshev.psi (E₀ * A) := (Chebyshev.psi_eq_sum_Icc (E₀ * A)).symm
              _ ≤ (Real.log 4 + 4) * (E₀ * A) := Chebyshev.psi_le_const_mul_self (by positivity)
          calc ‖∑ n ∈ Finset.Icc 1 N, c n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ)‖
              ≤ ∑ n ∈ act, (B * A ^ (-σ) * ArithmeticFunction.vonMangoldt n) := htri.trans (Finset.sum_le_sum hterm_le)
            _ = B * A ^ (-σ) * ∑ n ∈ act, ArithmeticFunction.vonMangoldt n := (Finset.mul_sum _ _ _).symm
            _ ≤ B * A ^ (-σ) * ((Real.log 4 + 4) * (E₀ * A)) := mul_le_mul_of_nonneg_left hpsi (by positivity)
            _ = K₀ * (A ^ (1 : ℝ) * A ^ (-σ)) := by dsimp only [K₀]; rw [Real.rpow_one]; ring
            _ = K₀ * A ^ (1 - σ) := by rw [← Real.rpow_add hA_pos]; ring_nf
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
        have hexp_eq : (K₀ * A ^ (1 - σ)) ^ 2 = K₀ ^ 2 * Real.exp (-α * (x - 1 / 4)) := by
          rw [mul_pow, ← Real.rpow_natCast (A ^ (1 - σ)) 2, ← Real.rpow_mul hA_pos.le]
          dsimp only [A, α]; rw [← Real.exp_mul]; congr 2; push_cast; ring
        linarith
      · rw [Set.indicator_of_notMem hx, gallagherSchwartz_apply]
        have h0 : ∑ n ∈ Finset.Icc 1 N, c n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
          have hlt : x - S * (Real.log (n : ℝ) / (2 * Real.pi)) < -(1 / 4 : ℝ) := by
            have : 0 ≤ S * (Real.log (n : ℝ) / (2 * Real.pi)) := by positivity
            linarith
          have hb0 : Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) = 0 := by
            by_contra hne; have := (abs_le.mp (Expdb.L2Bump.bump_supp _ hne)).1; linarith
          simp [hb0]
        rw [h0, norm_zero, zero_pow two_ne_zero]
    have hint_lhs : Integrable (fun x : ℝ => ‖gallagherSchwartz N S c x‖ ^ 2) := by
      have hmem := (gallagherSchwartz N S c).memLp 2 volume
      simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    have hint_exp : IntegrableOn (fun y : ℝ => Real.exp (-α * (y - 1 / 4))) (Set.Ici (-(1 / 4 : ℝ))) := by
      have h1 := integrableOn_exp_mul_Ioi (a := -α) (by linarith) (-(1 / 4 : ℝ))
      have h2 := h1.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
      have hrew : (fun y : ℝ => Real.exp (-α * (y - 1 / 4))) = fun y => Real.exp (α / 4) * Real.exp (-α * y) := by
        funext y; rw [← Real.exp_add]; congr 1; ring
      rw [hrew]; exact h2.const_mul _
    have hint_rhs : Integrable (Set.indicator (Set.Ici (-(1 / 4 : ℝ))) (fun y : ℝ => K₀ ^ 2 * Real.exp (-α * (y - 1 / 4)))) :=
      (integrable_indicator_iff measurableSet_Ici).mpr (hint_exp.const_mul _)
    have hval_exp : ∫ y in Set.Ici (-(1 / 4 : ℝ)), Real.exp (-α * (y - 1 / 4)) = Real.exp (α / 2) / α := by
      rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici]
      have hrew : (fun y : ℝ => Real.exp (-α * (y - 1 / 4))) = fun y => Real.exp (α / 4) * Real.exp (-α * y) := by
        funext y; rw [← Real.exp_add]; congr 1; ring
      rw [hrew, integral_const_mul, integral_exp_mul_Ioi (a := -α) (by linarith) (-(1 / 4 : ℝ))]
      have hcalc : Real.exp (α / 4) * (-Real.exp (-α * -(1 / 4 : ℝ)) / -α) =
          (Real.exp (α / 4) * Real.exp (α / 4)) / α := by
        have h1 : -α * -(1 / 4 : ℝ) = α / 4 := by ring
        rw [h1, neg_div_neg_eq]; ring
      rw [hcalc, ← Real.exp_add]; congr 2; ring
    have hexp_le : Real.exp (α / 2) ≤ Real.exp (2 * Real.pi / S) := by
      apply Real.exp_le_exp.mpr; dsimp only [α]
      rw [show 4 * Real.pi * (σ - 1) / S / 2 = (2 * Real.pi / S) * (σ - 1) by ring]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    calc ∫ t in Set.Icc (-1 : ℝ) 1, ‖dirichletPoly N c t‖ ^ 2
        ≤ (S / c₀) * ∫ x : ℝ, ‖gallagherSchwartz N S c x‖ ^ 2 := hgal
      _ ≤ (S / c₀) * ∫ x : ℝ, (Set.Ici (-(1 / 4 : ℝ))).indicator (fun y => K₀ ^ 2 * Real.exp (-α * (y - 1 / 4))) x :=
          mul_le_mul_of_nonneg_left (integral_mono hint_lhs hint_rhs hpt) (by positivity)
      _ = (S / c₀) * (K₀ ^ 2 * (Real.exp (α / 2) / α)) := by
          rw [integral_indicator measurableSet_Ici, integral_const_mul, hval_exp]
      _ ≤ (S / c₀) * (K₀ ^ 2 * (Real.exp (2 * Real.pi / S) / α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_le hα_pos.le) (sq_nonneg K₀)) (by positivity)
      _ = C_Λ / (σ - 1) := by
          dsimp only [C_Λ, α]; field_simp [hS.ne', hc₀.ne', Real.pi_ne_zero, show σ - 1 ≠ 0 by linarith]
  have hshift_L : ∫ t in Set.Icc (t₀ - 1) (t₀ + 1), ‖LSeries a ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      ∫ t in Set.Icc (-1 : ℝ) 1, ‖LSeries a ((σ : ℂ) + ((t₀ + t : ℝ) : ℂ) * I)‖ ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : t₀ - 1 ≤ t₀ + 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun t : ℝ => ‖LSeries a ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) t₀ (a := -1) (b := 1)
    rw [show t₀ + (-1 : ℝ) = t₀ - 1 by ring] at hcomp; rw [← hcomp]
  rw [hshift_L]
  have hlim_int : Filter.Tendsto (fun N : ℕ => ∫ t in Set.Icc (-1 : ℝ) 1, ‖dirichletPoly N c t‖ ^ 2)
      Filter.atTop (nhds (∫ t in Set.Icc (-1 : ℝ) 1, ‖LSeries a ((σ : ℂ) + ((t₀ + t : ℝ) : ℂ) * I)‖ ^ 2)) := by
    let B_tot : ℝ := ∑' n : ℕ, ‖LSeries.term a (σ : ℂ) n‖
    have hB_nn : 0 ≤ B_tot := tsum_nonneg fun _ => norm_nonneg _
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B_tot ^ 2)
      (fun N => ((continuous_dirichletPoly N c).norm.pow 2).aestronglyMeasurable)
      (integrableOn_const (by simp))
      (fun N => Filter.Eventually.of_forall fun t => ?_)
      (Filter.Eventually.of_forall fun t => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      unfold dirichletPoly; refine (norm_sum_le _ _).trans ?_
      have hterm_eq : ∀ n ∈ Finset.Icc 1 N, ‖c n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ = ‖LSeries.term a (σ : ℂ) n‖ := fun n hn => by
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        dsimp only [c]
        rw [LSeries.term_of_ne_zero hn0, norm_mul, norm_mul, norm_div,
          Complex.norm_natCast_cpow_of_pos hn_pos, Complex.norm_natCast_cpow_of_pos hn_pos,
          Complex.norm_natCast_cpow_of_pos hn_pos]
        have hre1 : (-(σ : ℂ) - (t₀ : ℂ) * I).re = -σ := by simp
        have hre2 : (-(I * (t : ℂ))).re = 0 := by simp
        have hre3 : (σ : ℂ).re = σ := by simp
        rw [hre1, hre2, hre3, Real.rpow_zero, mul_one, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      rw [Finset.sum_congr rfl hterm_eq]
      exact ha_sum.norm.sum_le_tsum (Finset.Icc 1 N) (fun _ _ => norm_nonneg _)
    · have hsum_t : HasSum (fun n : ℕ => LSeries.term a ((σ : ℂ) + ((t₀ + t : ℝ) : ℂ) * I) n)
          (LSeries a ((σ : ℂ) + ((t₀ + t : ℝ) : ℂ) * I)) := by
        have hst : LSeriesSummable a ((σ : ℂ) + ((t₀ + t : ℝ) : ℂ) * I) := by
          refine ha_sum.norm.of_norm_bounded fun n => ?_
          by_cases hn : n = 0
          · simp [hn]
          · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
            have : ((σ : ℂ) + ((t₀ + t : ℝ) : ℂ) * I).re = (σ : ℂ).re := by simp
            rw [this]
        exact hst.hasSum
      have hpartial : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
          LSeries.term a ((σ : ℂ) + ((t₀ + t : ℝ) : ℂ) * I) n)
          Filter.atTop (nhds (LSeries a ((σ : ℂ) + ((t₀ + t : ℝ) : ℂ) * I))) :=
        hsum_t.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have heq_dp : ∀ N : ℕ, dirichletPoly N c t =
          ∑ n ∈ Finset.range (N + 1), LSeries.term a ((σ : ℂ) + ((t₀ + t : ℝ) : ℂ) * I) n := fun N => by
        have hsp : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsp, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
        unfold dirichletPoly; refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        rw [LSeries.term_of_ne_zero hn0]; dsimp only [c]
        rw [mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn0),
          show -(σ : ℂ) - (t₀ : ℂ) * I + -(I * (t : ℂ)) = -((σ : ℂ) + ((t₀ + t : ℝ) : ℂ) * I) by push_cast; ring,
          Complex.cpow_neg, div_eq_mul_inv]
      simp_rw [heq_dp]
      exact (hpartial.norm).pow 2
  exact le_of_tendsto hlim_int (Filter.Eventually.of_forall hfin_bd)

/-- **Weighted `O(1/(σ-1))` `L²` bound for `LSeries (siftedVonMangoldt E · χ)` on `[-K, K]`:** -/
theorem weighted_sifted_vonMangoldt_l2_bound :
    ∃ C_ΛW : ℝ, 0 < C_ΛW ∧
      ∀ (E : Finset ℕ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ : ℝ),
        1 < σ → σ ≤ 2 → ∀ (u K : ℝ), 1 ≤ K →
          ∫ t in Set.Icc (-K) K,
              ‖LSeries (fun n => (siftedVonMangoldt E n : ℂ) * χ n)
                ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ 2 / (1 + t ^ 2) ≤
            C_ΛW / (σ - 1) := by
  obtain ⟨C_Λ, hC_Λ, hunit⟩ := unit_interval_sifted_vonMangoldt_l2_bound
  refine ⟨24 * C_Λ, by positivity, fun E q _ χ σ hσ1 hσ2 u K hK => ?_⟩
  let a : ℕ → ℂ := fun n => (siftedVonMangoldt E n : ℂ) * χ n
  have ha_sum : LSeriesSummable a (σ : ℂ) := by
    have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ1)
    refine hΛ.norm.of_norm_bounded fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, a, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (siftedVonMangoldt_nonneg E n),
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have h1 : siftedVonMangoldt E n * ‖χ n‖ ≤ ArithmeticFunction.vonMangoldt n :=
        (mul_le_of_le_one_right (siftedVonMangoldt_nonneg E n) (norm_dirichletChar_le_one χ n)).trans (siftedVonMangoldt_le E n)
      exact div_le_div_of_nonneg_right h1 (norm_nonneg _)
  have hcont : Continuous (fun t : ℝ => ‖LSeries a ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ 2) := by
    have hLcont : Continuous (fun t : ℝ => LSeries a ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)) := by
      refine continuous_tsum (fun n => ?_) ha_sum.norm (fun n t => ?_)
      · by_cases hn : n = 0
        · simp [hn]; exact continuous_const
        · simp only [LSeries.term_of_ne_zero hn]
          exact continuous_const.div
            ((continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)).const_cpow
              (Or.inl (Nat.cast_ne_zero.mpr hn)))
            (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))
      · by_cases hn : n = 0
        · simp [hn]
        · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
          have : ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I).re = (σ : ℂ).re := by simp
          rw [this]
    exact hLcont.norm.pow 2
  have hunit_u : ∀ t₀ : ℝ, ∫ t in Set.Icc (t₀ - 1) (t₀ + 1),
      ‖LSeries a ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ 2 ≤ C_Λ / (σ - 1) := fun t₀ => by
    have hcomp : ∫ t in Set.Icc (t₀ - 1) (t₀ + 1), ‖LSeries a ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ 2 =
        ∫ t in Set.Icc ((u + t₀) - 1) ((u + t₀) + 1), ‖LSeries a ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : t₀ - 1 ≤ t₀ + 1),
        ← intervalIntegral.integral_of_le (by linarith : (u + t₀) - 1 ≤ (u + t₀) + 1)]
      have hc := intervalIntegral.integral_comp_add_left
        (f := fun t : ℝ => ‖LSeries a ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) u (a := t₀ - 1) (b := t₀ + 1)
      rw [show u + (t₀ - 1) = (u + t₀) - 1 by ring, show u + (t₀ + 1) = (u + t₀) + 1 by ring] at hc
      exact hc
    rw [hcomp]; exact hunit E q χ σ hσ1 hσ2 (u + t₀)
  have hbd := weighted_l2_of_unit_interval_bound hcont (fun _ => sq_nonneg _) (by positivity) hunit_u hK
  linarith [show 24 * (C_Λ / (σ - 1)) = 24 * C_Λ / (σ - 1) by ring]

/-- Concrete non-vacuity witness for `SiftedVonMangoldtL2`. -/
example :
    ∃ C_ΛW : ℝ, 0 < C_ΛW ∧
      ∫ t in Set.Icc (-(1 : ℝ)) 1,
        ‖LSeries (fun n => (siftedVonMangoldt {2} n : ℂ) * (1 : DirichletCharacter ℂ 1) n)
          (((2 : ℝ) : ℂ) + ((0 + t : ℝ) : ℂ) * I)‖ ^ 2 / (1 + t ^ 2) ≤ C_ΛW / ((2 : ℝ) - 1) := by
  obtain ⟨C_ΛW, hC, hbd⟩ := weighted_sifted_vonMangoldt_l2_bound
  exact ⟨C_ΛW, hC, hbd {2} 1 1 2 (by norm_num) le_rfl 0 1 le_rfl⟩

end BallotBessel.ShortExpSum
