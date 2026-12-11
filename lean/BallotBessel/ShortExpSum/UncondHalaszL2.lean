/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.Main
import HardGapBarrier1.ShellLowerBound.T3D_MR_HalaszMuChiPart1a
import HardGapBarrier1.ShellLowerBound.T3D_MR_SmallFreqPart1
import BallotBessel.ShortExpSum.SiftedLSeries

/-!
# Unconditional Weighted `L²` Bound for Sifted `LSeries (siftedChi E χ)` (`UncondHalaszL2`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
unconditional weighted `L²` bound `weighted_sifted_invL_l2_bound_uncond` directly from `TT25-A`
(`tt25_mu_uniform_nonpretentious_explicit`) + MRT15 Lemma A.4(i).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter
open BallotBessel.NonPretentious
open Foundations.LibANTGL1
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

private lemma nat_prime_dvd_finset_prod' {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd (Nat.le_of_dvd one_pos hdvd) (not_le_of_gt hp.one_lt)
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a t, h⟩
    · obtain ⟨i, hi, hpi⟩ := ih h; exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- **Unconditional Uniform Weighted `L²` Bound for `LSeries (siftedChi E χ)`:**
Using `TT25-A` (`tt25_mu_uniform_nonpretentious_explicit`) + MRT15 Lemma A.4(i), completely
unconditionally (zero RH!), there exist absolute constants `C_F > 0`, `X₀ ≥ 16` such that for
all `X ≥ X₀`, all `1 ≤ q ≤ (log X)^{1/125}`, all `χ mod q`, all `|u| ≤ X^2 / 2`, and all prime
sets `E ⊆ (Icc 1 ⌊X⌋₊).filter Nat.Prime` (`σ = 1 + 1 / log X`):
`∫ t in Set.Icc (-X) X, ‖LSeries (siftedChi E χ) (σ + i(u + t))‖² / (1 + t²) ≤ C_F * (log X)^{1 - 1/64}`. -/
theorem weighted_sifted_invL_l2_bound_uncond :
    ∃ C_F X₀ : ℝ, 0 < C_F ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ q) (u : ℝ), |u| ≤ X ^ 2 / 2 →
            ∀ (E : Finset ℕ), E ⊆ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime →
              let σ : ℝ := 1 + 1 / Real.log X
              ∫ t in Set.Icc (-X) X,
                  ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ 2 / (1 + t ^ 2) ≤
                C_F * (Real.log X) ^ (1 - 1 / 64 : ℝ) := by
  obtain ⟨C₀, X₀, hC₀, hX₀, hnp⟩ := tt25_mu_uniform_nonpretentious_explicit
  obtain ⟨C_W, hC_W, hW⟩ := weighted_dirichletPoly_l2_bound
  set c : ℝ := 1 / 8
  set α : ℝ := 7 / 8
  set C_sup : ℝ := Real.exp (C₀ / 2 + 120)
  set C_e : ℝ := Real.exp 160
  set C_F : ℝ := C_sup ^ 2 * C_e ^ 2 * C_W * Real.exp 22
  refine ⟨C_F, X₀, by positivity, hX₀, fun X hX q _ hq_le χ u hu E hE_sub => ?_⟩
  intro σ
  have hX16 : 16 ≤ X := hX₀.trans hX
  have hX_pos : 0 < X := by linarith
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX16)
  have hlogX_pos : 0 < Real.log X := by linarith
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX_pos]
  set P : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  set PE : Finset ℕ := P \ E
  have hE_pr : ∀ p ∈ E, p.Prime := fun p hp => (Finset.mem_filter.mp (hE_sub hp)).2
  have hPE_pr : ∀ p ∈ PE, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.sdiff_subset hp)).2
  have hsum_inv_sq_P : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
    have hsub : P ⊆ Finset.Ioc 0 ⌊X⌋₊ := fun p hp => by
      have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩
    calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (1 : ℝ) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 := by
          have hfl1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by linarith : (1 : ℝ) ≤ X)
          have hsp : Finset.Ioc 0 ⌊X⌋₊ = insert 1 (Finset.Ioc 1 ⌊X⌋₊) := by
            ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          have h1 : ∑ n ∈ Finset.Ioc 1 ⌊X⌋₊, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
            simpa using sum_Ioc_inv_sq_le (R := 1) (M := ⌊X⌋₊) le_rfl
          simp only [Nat.cast_one, one_pow, div_one]; linarith
  have hlog_Lsift : ∀ τ : ℝ, 0 < ‖LSeries (siftedChi E χ) ((σ : ℂ) + (τ : ℂ) * I)‖ ∧
      |Real.log ‖LSeries (siftedChi E χ) ((σ : ℂ) + (τ : ℂ) * I)‖ +
        ∑ p ∈ PE, (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ)| ≤ 65 := by
    intro τ
    set s : ℂ := (σ : ℂ) + (τ : ℂ) * I
    have hs1 : 1 < s.re := by simp [s, hσ1]
    have hne1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hL_ne : DirichletCharacter.LFunction χ s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hne1) (by simp [s, hσ1.le])
    have heul := (LSeries_siftedChi_mul_euler hE_pr χ hs1).2
    have hfac_nz : ∀ p ∈ E, 1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := fun p hp => by
      have hpr := hE_pr p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hzn : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpr.pos]
        have hre : (-s).re = -σ := by simp [s]
        rw [hre, Real.rpow_neg (Nat.cast_nonneg p)]
        have hpσ : (2 : ℝ) ≤ (p : ℝ) ^ σ :=
          (Real.rpow_one (2 : ℝ)).symm.trans_le
            ((Real.rpow_le_rpow (by norm_num) hp2 zero_le_one).trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hσ1.le))
        calc ‖χ p‖ * ((p : ℝ) ^ σ)⁻¹ ≤ 1 * (2 : ℝ)⁻¹ :=
              mul_le_mul (norm_dirichletChar_le_one χ p) (inv_anti₀ (by norm_num) hpσ) (by positivity) zero_le_one
          _ = 1 / 2 := by norm_num
      intro h0
      have := norm_sub_norm_le (1 : ℂ) (χ p * (p : ℂ) ^ (-s))
      rw [h0, norm_zero, norm_one] at this; linarith
    have hprod_ne : ∏ p ∈ E, (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac_nz
    have hLs_ne : LSeries (siftedChi E χ) s ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at heul; exact inv_ne_zero hL_ne heul.symm
    refine ⟨norm_pos_iff.mpr hLs_ne, ?_⟩
    have hlog_eq : Real.log ‖LSeries (siftedChi E χ) s‖ =
        -Real.log ‖DirichletCharacter.LFunction χ s‖ - ∑ p ∈ E, Real.log ‖1 - χ p * (p : ℂ) ^ (-s)‖ := by
      have hnorm := congrArg (fun z : ℂ => Real.log ‖z‖) heul
      rw [norm_mul, Real.log_mul (norm_pos_iff.mpr hLs_ne).ne' (norm_pos_iff.mpr hprod_ne).ne',
        norm_inv, Real.log_inv, norm_prod,
        Real.log_prod (fun p hp => (norm_pos_iff.mpr (hfac_nz p hp)).ne')] at hnorm
      linarith
    have hE_approx : |∑ p ∈ E, Real.log ‖1 - χ p * (p : ℂ) ^ (-s)‖ +
        ∑ p ∈ E, (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) ^ σ| ≤ 36 := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ p ∈ E, |Real.log ‖1 - χ p * (p : ℂ) ^ (-s)‖ +
          (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) ^ σ| ≤ 18 / (p : ℝ) ^ 2 := fun p hp => by
        have hpr := hE_pr p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        set z : ℂ := χ p * (p : ℂ) ^ (-s)
        have hzn : ‖z‖ ≤ 1 / (p : ℝ) := by
          dsimp only [z]; rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpr.pos]
          have hre : (-s).re = -σ := by simp [s]
          rw [hre, Real.rpow_neg hp_pos.le, one_div]
          have hpσ : (p : ℝ) ≤ (p : ℝ) ^ σ :=
            (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) hσ1.le)
          exact (mul_le_mul (norm_dirichletChar_le_one χ p) (inv_anti₀ hp_pos hpσ) (by positivity) zero_le_one).trans (by simp)
        have hz_half : ‖z‖ ≤ 1 / 2 := hzn.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hpr.two_le))
        have happ := real_log_norm_one_sub_approx hz_half
        have hz_re : z.re = (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) ^ σ := by
          dsimp only [z]
          have hpow_sp : (p : ℂ) ^ (-s) = (((1 / (p : ℝ) ^ σ : ℝ) : ℂ)) * (p : ℂ) ^ (-(τ : ℂ) * I) := by
            rw [show -s = (-(σ : ℂ)) + (-(τ : ℂ) * I) by dsimp only [s]; ring,
              Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hpr.ne_zero)]
            congr 1; rw [← Complex.ofReal_natCast, Complex.cpow_neg, ← Complex.ofReal_cpow hp_pos.le,
              Complex.ofReal_div, Complex.ofReal_one, one_div]
          rw [hpow_sp, show χ p * (((1 / (p : ℝ) ^ σ : ℝ) : ℂ) * (p : ℂ) ^ (-(τ : ℂ) * I)) =
            (((1 / (p : ℝ) ^ σ : ℝ) : ℂ)) * (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)) by ring, Complex.re_ofReal_mul]; ring
        rw [hz_re] at happ
        have hsq : ‖z‖ ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by simpa [one_div_pow] using pow_le_pow_left₀ (norm_nonneg z) hzn 2
        exact happ.trans (by linarith [show 18 * (1 / (p : ℝ) ^ 2) = 18 / (p : ℝ) ^ 2 by ring])
      calc _ ≤ ∑ p ∈ E, (18 : ℝ) / (p : ℝ) ^ 2 := Finset.sum_le_sum hpt
        _ ≤ ∑ p ∈ P, (18 : ℝ) / (p : ℝ) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun _ _ _ => by positivity
        _ = 18 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 36 := by linarith [hsum_inv_sq_P]
    have hE_head : |∑ p ∈ E, (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) -
        ∑ p ∈ E, (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) ^ σ| ≤ 7 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∑ p ∈ E, |(χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) -
          (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) ^ σ| ≤
          ∑ p ∈ P, |1 / (p : ℝ) - 1 / (p : ℝ) ^ σ| := by
        refine (Finset.sum_le_sum fun p hp => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun _ _ _ => abs_nonneg _)
        have hpr := hE_pr p hp
        have hre1 : |(χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re| ≤ 1 := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpr.pos]
          have hre0 : (-(τ : ℂ) * I).re = 0 := by simp
          rw [hre0, Real.rpow_zero, mul_one]; exact norm_dirichletChar_le_one χ p
        rw [show (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) - (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) ^ σ =
          (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re * (1 / (p : ℝ) - 1 / (p : ℝ) ^ σ) by ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hre1
      exact h1.trans (sum_prime_head_diff_le_seven (by linarith : 4 ≤ X))
    have hchi := prime_sum_chi_eq_log_L χ (by linarith : 4 ≤ X) τ
    have hsplit_P : ∑ p ∈ P, (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) =
        (∑ p ∈ PE, (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ)) +
        ∑ p ∈ E, (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) := by
      dsimp only [PE]; rw [Finset.sum_sdiff hE_sub]
    rw [hlog_eq]; rw [abs_le] at hchi hE_approx hE_head ⊢
    constructor <;> linarith
  -- Step 1: Sup-norm bound on `|τ| ≤ X^2` using `TT25-A` + MRT15 Lemma A.4(i)
  have hsup : ∀ τ : ℝ, |τ| ≤ X ^ 2 →
      ‖LSeries (siftedChi E χ) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C_sup * (Real.log X) ^ (1 - c) := by
    intro τ hτ
    have hD := hnp X hX q (NeZero.pos q) hq_le χ (-τ) (by simpa [abs_neg] using hτ)
    have hD_rew : pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
          (fun n => χ n * (n : ℂ) ^ (((-τ : ℝ) : ℂ) * I)) X =
        ∑ p ∈ P, (1 + (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re) / (p : ℝ) := by
      unfold pretentiousDistSq; refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hμ : (ArithmeticFunction.moebius p : ℂ) = -1 := by rw [ArithmeticFunction.moebius_apply_prime hpr]; norm_num
      have hterm : (-1 * starRingEnd ℂ (χ p * (p : ℂ) ^ (((-τ : ℝ) : ℂ) * I))).re =
          -(χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re := by
        rw [neg_one_mul, Complex.neg_re, Complex.conj_re]; push_cast; rfl
      dsimp only; rw [hμ, hterm]; ring
    have ha4 : (1 / 2 : ℝ) * pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
          (fun n => χ n * (n : ℂ) ^ (((-τ : ℝ) : ℂ) * I)) X ≤
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ PE, (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) := by
      rw [hD_rew, Finset.mul_sum]
      have hsp1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) = (∑ p ∈ PE, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ E, (1 : ℝ) / (p : ℝ) := by
        dsimp only [PE]; rw [Finset.sum_sdiff hE_sub]
      have hsp2 : ∑ p ∈ P, (1 / 2 : ℝ) * ((1 + (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re) / (p : ℝ)) =
          (∑ p ∈ PE, (1 / 2 : ℝ) * ((1 + (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re) / (p : ℝ))) +
          ∑ p ∈ E, (1 / 2 : ℝ) * ((1 + (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re) / (p : ℝ)) := by
        dsimp only [PE]; rw [Finset.sum_sdiff hE_sub]
      rw [hsp1, hsp2, add_right_comm, ← Finset.sum_add_distrib]
      refine add_le_add (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum fun p hp => ?_)
      · have hpr := hPE_pr p hp
        have hre1 : |(χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re| ≤ 1 := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpr.pos]
          have hre0 : (-(τ : ℂ) * I).re = 0 := by simp
          rw [hre0, Real.rpow_zero, mul_one]; exact norm_dirichletChar_le_one χ p
        have hlow := (abs_le.mp hre1).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        rw [← add_div]
        have hnum : (1 / 2 : ℝ) * (1 + (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re) ≤ 1 + (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re := by linarith
        calc (1 / 2 : ℝ) * ((1 + (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re) / (p : ℝ))
            = ((1 / 2 : ℝ) * (1 + (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re)) / (p : ℝ) := by ring
          _ ≤ (1 + (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re) / (p : ℝ) := div_le_div_of_nonneg_right hnum hp_pos.le
      · have hpr := hE_pr p hp
        have hre1 : |(χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re| ≤ 1 := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpr.pos]
          have hre0 : (-(τ : ℂ) * I).re = 0 := by simp
          rw [hre0, Real.rpow_zero, mul_one]; exact norm_dirichletChar_le_one χ p
        have hhi := (abs_le.mp hre1).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        calc (1 / 2 : ℝ) * ((1 + (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re) / (p : ℝ))
            ≤ (1 / 2 : ℝ) * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hp_pos.le) (by norm_num)
          _ = 1 / (p : ℝ) := by ring
    have hm := (abs_le.mp (mertens_second_approx (by linarith : 4 ≤ X))).2
    have hLs := hlog_Lsift τ
    have hlog_bd : Real.log ‖LSeries (siftedChi E χ) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        (C₀ / 2 + 120) + (1 - c) * Real.log (Real.log X) := by
      have h1 := (abs_le.mp hLs.2).2
      dsimp only [c]; linarith
    have hexp := Real.exp_le_exp.mpr hlog_bd
    rw [Real.exp_log hLs.1, Real.exp_add, mul_comm (1 - c), ← Real.rpow_def_of_pos hlogX_pos] at hexp
    exact hexp
  -- Step 2: Finite Euler polynomial `H_α(t) = ∏_{p ∈ P \ E} (1 - α χ p * p^{-(σ + i(u+t))})`
  let f_p : ℕ → ℂ := fun p => -(α : ℂ) * χ p * (p : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))
  let H : ℝ → ℂ := fun t => ∏ p ∈ PE, (1 + f_p p * (p : ℂ) ^ (-(I * (t : ℂ))))
  have hcomp_H : ∀ t : ℝ,
      ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ α ≤ C_e * ‖H t‖ := by
    intro t
    have hLs := hlog_Lsift (u + t)
    have hH_pos : ∀ p ∈ PE, 0 < ‖1 + f_p p * (p : ℂ) ^ (-(I * (t : ℂ)))‖ := fun p hp => by
      have hpr := hPE_pr p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hzn : ‖-(f_p p * (p : ℂ) ^ (-(I * (t : ℂ))))‖ ≤ 1 / 2 := by
        rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by dsimp only [α]; norm_num),
          Complex.norm_natCast_cpow_of_pos hpr.pos, Complex.norm_natCast_cpow_of_pos hpr.pos]
        have hre1 : (-((σ : ℂ) + (u : ℂ) * I)).re = -σ := by simp
        have hre2 : (-(I * (t : ℂ))).re = 0 := by simp
        rw [hre1, hre2, Real.rpow_zero, mul_one, Real.rpow_neg (Nat.cast_nonneg p)]
        have hpσ : (2 : ℝ) ≤ (p : ℝ) ^ σ :=
          (Real.rpow_one 2).symm.trans_le ((Real.rpow_le_rpow (by norm_num) hp2 zero_le_one).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hσ1.le))
        calc α * ‖χ p‖ * ((p : ℝ) ^ σ)⁻¹ ≤ 1 * 1 * (2 : ℝ)⁻¹ :=
              mul_le_mul (mul_le_mul (by dsimp only [α]; norm_num) (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one)
                (inv_anti₀ (by norm_num) hpσ) (by positivity) (by positivity)
          _ = 1 / 2 := by norm_num
      have h := norm_sub_norm_le (1 : ℂ) (-(f_p p * (p : ℂ) ^ (-(I * (t : ℂ)))))
      rw [sub_neg_eq_add, norm_one] at h; linarith
    have hH_norm_pos : 0 < ‖H t‖ := by dsimp only [H]; rw [norm_prod]; exact Finset.prod_pos hH_pos
    have hlogH : Real.log ‖H t‖ = ∑ p ∈ PE, Real.log ‖1 + f_p p * (p : ℂ) ^ (-(I * (t : ℂ)))‖ := by
      dsimp only [H]; rw [norm_prod, Real.log_prod (fun p hp => (hH_pos p hp).ne')]
    have hterm_log : ∀ p ∈ PE,
        -(α * (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ) - 18 / (p : ℝ) ^ 2 ≤
          Real.log ‖1 + f_p p * (p : ℂ) ^ (-(I * (t : ℂ)))‖ := fun p hp => by
      have hpr := hPE_pr p hp
      set z : ℂ := -(f_p p * (p : ℂ) ^ (-(I * (t : ℂ))))
      have hz_eq : z = (α : ℂ) * χ p * (p : ℂ) ^ (-((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)) := by
        dsimp only [z, f_p]
        rw [show -(-(α : ℂ) * χ p * (p : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I)) * (p : ℂ) ^ (-(I * (t : ℂ)))) =
              (α : ℂ) * χ p * ((p : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I)) * (p : ℂ) ^ (-(I * (t : ℂ)))) by ring,
          ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hpr.ne_zero)]
        congr 2; push_cast; ring
      have hz_norm : ‖z‖ ≤ 1 / (p : ℝ) := by
        rw [hz_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [α]; norm_num),
          Complex.norm_natCast_cpow_of_pos hpr.pos]
        have hre : (-((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)).re = -σ := by simp
        rw [hre, Real.rpow_neg (Nat.cast_nonneg p), one_div]
        have hpσ : (p : ℝ) ≤ (p : ℝ) ^ σ :=
          (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) hσ1.le)
        exact (mul_le_mul (mul_le_mul (by dsimp only [α]; norm_num) (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one)
          (inv_anti₀ (by exact_mod_cast hpr.pos) hpσ) (by positivity) (by positivity)).trans (by simp)
      have happ := (abs_le.mp (real_log_norm_one_sub_approx (hz_norm.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hpr.two_le))))).1
      rw [show 1 - z = 1 + f_p p * (p : ℂ) ^ (-(I * (t : ℂ))) by dsimp only [z]; ring] at happ
      have hz_re : z.re = α * (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ := by
        rw [hz_eq]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hpow_sp : (p : ℂ) ^ (-((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)) =
            (((1 / (p : ℝ) ^ σ : ℝ) : ℂ)) * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I) := by
          rw [show -((σ : ℂ) + ((u + t : ℝ) : ℂ) * I) = (-(σ : ℂ)) + (-((u + t : ℝ) : ℂ) * I) by ring,
            Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hpr.ne_zero)]
          congr 1; rw [← Complex.ofReal_natCast, Complex.cpow_neg, ← Complex.ofReal_cpow hp_pos.le,
            Complex.ofReal_div, Complex.ofReal_one, one_div]
        rw [hpow_sp, show (α : ℂ) * χ p * (((1 / (p : ℝ) ^ σ : ℝ) : ℂ) * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)) =
          (((α / (p : ℝ) ^ σ : ℝ) : ℂ)) * (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)) by push_cast; ring,
          Complex.re_ofReal_mul]; ring
      rw [hz_re] at happ
      have hsq : ‖z‖ ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by simpa [one_div_pow] using pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
      linarith [show 18 * (1 / (p : ℝ) ^ 2) = 18 / (p : ℝ) ^ 2 by ring]
    have hPE_head : |∑ p ∈ PE, (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) -
        ∑ p ∈ PE, (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ| ≤ 7 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∑ p ∈ PE, |(χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) -
          (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ| ≤
          ∑ p ∈ P, |1 / (p : ℝ) - 1 / (p : ℝ) ^ σ| := by
        refine (Finset.sum_le_sum fun p hp => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => abs_nonneg _)
        have hpr := hPE_pr p hp
        have hre1 : |(χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re| ≤ 1 := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpr.pos]
          have hre0 : (-((u + t : ℝ) : ℂ) * I).re = 0 := by simp
          rw [hre0, Real.rpow_zero, mul_one]; exact norm_dirichletChar_le_one χ p
        rw [show (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) -
            (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ =
          (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re * (1 / (p : ℝ) - 1 / (p : ℝ) ^ σ) by ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hre1
      exact h1.trans (sum_prime_head_diff_le_seven (by linarith : 4 ≤ X))
    have hsum_log := Finset.sum_le_sum hterm_log
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      show ∑ p ∈ PE, α * (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ =
          α * ∑ p ∈ PE, (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring,
      show ∑ p ∈ PE, (18 : ℝ) / (p : ℝ) ^ 2 = 18 * ∑ p ∈ PE, (1 : ℝ) / (p : ℝ) ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring] at hsum_log
    have hPE_sq : ∑ p ∈ PE, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity).trans hsum_inv_sq_P
    have hlog_ineq : α * Real.log ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ≤ 160 + Real.log ‖H t‖ := by
      rw [hlogH]
      have h1 := (abs_le.mp hLs.2).2
      have h2 := (abs_le.mp hPE_head).1
      dsimp only [α] at hsum_log ⊢; linarith
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    rw [mul_comm α, ← Real.rpow_def_of_pos hLs.1, Real.exp_add, Real.exp_log hH_norm_pos] at hexp
    exact hexp
  -- Step 3: Express `H t` as `dirichletPoly N coeff t` and apply `weighted_dirichletPoly_l2_bound`
  let N : ℕ := ∏ p ∈ PE, p
  have hprod_pos : ∀ A ∈ PE.powerset, 1 ≤ ∏ p ∈ A, p ∧ ∏ p ∈ A, p ≤ N := fun A hA => by
    have hsub : A ⊆ PE := Finset.mem_powerset.mp hA
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => (hPE_pr p (hsub hp)).ne_zero)
    · have hmul : (∏ p ∈ A, p) * (∏ p ∈ PE \ A, p) = N := by dsimp only [N]; rw [mul_comm, Finset.prod_sdiff hsub]
      have hge1 : 1 ≤ ∏ p ∈ PE \ A, p := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
        (hPE_pr p (Finset.sdiff_subset hp)).ne_zero)
      calc ∏ p ∈ A, p = (∏ p ∈ A, p) * 1 := (mul_one _).symm
        _ ≤ (∏ p ∈ A, p) * (∏ p ∈ PE \ A, p) := Nat.mul_le_mul_left _ hge1
        _ = N := hmul
  have hinj_prod : Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (PE.powerset : Set (Finset ℕ)) := by
    intro A hA B hB heq; dsimp only at heq
    have hpf : ∀ U : Finset ℕ, U ∈ PE.powerset → (∏ p ∈ U, p).primeFactors = U := fun U hU => by
      have hUpr : ∀ p ∈ U, p.Prime := fun p hp => hPE_pr p (Finset.mem_powerset.mp hU hp)
      ext p; rw [Nat.mem_primeFactors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hUpr q hq).ne_zero)]
      exact ⟨fun ⟨hp, hdvd⟩ => by
        obtain ⟨q, hqU, hpq⟩ := nat_prime_dvd_finset_prod' hp hdvd
        exact (Nat.prime_dvd_prime_iff_eq hp (hUpr q hqU)).mp hpq ▸ hqU,
        fun hpU => ⟨hUpr p hpU, Finset.dvd_prod_of_mem id hpU⟩⟩
    rw [← hpf A hA, ← hpf B hB, heq]
  let coeff : ℕ → ℂ := fun n =>
    if h : ∃ A ∈ PE.powerset, ∏ p ∈ A, p = n then ∏ p ∈ Classical.choose h, f_p p else 0
  have hcoeff_prod : ∀ A ∈ PE.powerset, coeff (∏ p ∈ A, p) = ∏ p ∈ A, f_p p := fun A hA => by
    have hex : ∃ B ∈ PE.powerset, ∏ p ∈ B, p = ∏ p ∈ A, p := ⟨A, hA, rfl⟩
    dsimp only [coeff]; simp only [hex, ↓reduceDIte]
    rw [hinj_prod (Classical.choose_spec hex).1 hA (Classical.choose_spec hex).2]
  have hH_dp : ∀ t : ℝ, H t = dirichletPoly N coeff t := fun t => by
    dsimp only [H]; rw [Finset.prod_one_add]; unfold dirichletPoly
    have hsub_img : PE.powerset.image (fun A => ∏ p ∈ A, p) ⊆ Finset.Icc 1 N := fun n hn => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hn; exact Finset.mem_Icc.mpr (hprod_pos A hA)
    rw [← Finset.sum_subset hsub_img]
    · rw [Finset.sum_image (fun A hA B hB h => hinj_prod hA hB h)]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [hcoeff_prod A hA, Finset.prod_mul_distrib]; congr 1
      have hpos : ∀ p ∈ A, (0 : ℝ) < (p : ℝ) := fun p hp => Nat.cast_pos.mpr (hPE_pr p (Finset.mem_powerset.mp hA hp)).pos
      have hp_pos : (0 : ℝ) < ((∏ p ∈ A, p : ℕ) : ℝ) := by rw [Nat.cast_prod]; exact Finset.prod_pos hpos
      have h1 : ∀ p ∈ A, (p : ℂ) ^ (-(I * (t : ℂ))) = Complex.exp ((Real.log (p : ℝ) : ℂ) * (-(I * (t : ℂ)))) := fun p hp => by
        rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos p hp).ne'),
          ← Complex.ofReal_log (hpos p hp).le]
      rw [Finset.prod_congr rfl h1, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'), ← Complex.ofReal_log hp_pos.le,
        Nat.cast_prod, Real.log_prod (fun p hp => (hpos p hp).ne'), Complex.ofReal_sum]
    · intro n _ hnot
      have hno : ¬ ∃ A ∈ PE.powerset, ∏ p ∈ A, p = n := fun ⟨A, hA, hEq⟩ => hnot (Finset.mem_image.mpr ⟨A, hA, hEq⟩)
      simp only [coeff, hno, ↓reduceDIte, zero_mul]
  have hcoeff_l2 : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖coeff n‖ ^ 2 ≤ Real.exp 22 * (Real.log X) ^ (α ^ 2) := by
    have hsub_img : PE.powerset.image (fun A => ∏ p ∈ A, p) ⊆ Finset.Icc 1 N := fun n hn => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hn; exact Finset.mem_Icc.mpr (hprod_pos A hA)
    rw [← Finset.sum_subset hsub_img]
    · rw [Finset.sum_image (fun A hA B hB h => hinj_prod hA hB h)]
      have hterm : ∀ A ∈ PE.powerset, ((∏ p ∈ A, p : ℕ) : ℝ) * ‖coeff (∏ p ∈ A, p)‖ ^ 2 ≤
          ∏ p ∈ A, (α ^ 2 / (p : ℝ)) := fun A hA => by
        rw [hcoeff_prod A hA, Nat.cast_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
        have hpr := hPE_pr p (Finset.mem_powerset.mp hA hp)
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        dsimp only [f_p]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [α]; norm_num),
          Complex.norm_natCast_cpow_of_pos hpr.pos]
        have hre : (-((σ : ℂ) + (u : ℂ) * I)).re = -σ := by simp
        rw [hre, mul_pow, mul_pow, Real.rpow_neg hp_pos.le, inv_pow, ← Real.rpow_natCast ((p : ℝ) ^ σ) 2,
          ← Real.rpow_mul hp_pos.le]
        have hp2σ : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (σ * (2 : ℕ)) := by
          rw [← Real.rpow_natCast (p : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) (by push_cast; linarith)
        have hχ2 : ‖χ p‖ ^ 2 ≤ 1 := by have := norm_dirichletChar_le_one χ p; nlinarith [norm_nonneg (χ p)]
        calc (p : ℝ) * (α ^ 2 * ‖χ p‖ ^ 2 * ((p : ℝ) ^ (σ * (2 : ℕ)))⁻¹)
            ≤ (p : ℝ) * (α ^ 2 * 1 * ((p : ℝ) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hχ2 (sq_nonneg α))
                (inv_anti₀ (sq_pos_of_pos hp_pos) hp2σ) (by positivity) (by positivity)) hp_pos.le
          _ = α ^ 2 / (p : ℝ) := by field_simp [hp_pos.ne']
      calc ∑ A ∈ PE.powerset, ((∏ p ∈ A, p : ℕ) : ℝ) * ‖coeff (∏ p ∈ A, p)‖ ^ 2
          ≤ ∑ A ∈ PE.powerset, ∏ p ∈ A, (α ^ 2 / (p : ℝ)) := Finset.sum_le_sum hterm
        _ = ∏ p ∈ PE, (1 + α ^ 2 / (p : ℝ)) := (Finset.prod_one_add _).symm
        _ ≤ ∏ p ∈ PE, Real.exp (α ^ 2 / (p : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp (α ^ 2 / (p : ℝ))])
        _ = Real.exp (α ^ 2 * ∑ p ∈ PE, (1 : ℝ) / (p : ℝ)) := by
            rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ Real.exp (α ^ 2 * (Real.log (Real.log X) + 22)) := by
            apply Real.exp_le_exp.mpr
            have hPE_le : ∑ p ∈ PE, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity
            exact mul_le_mul_of_nonneg_left (hPE_le.trans (by linarith [(abs_le.mp (mertens_second_approx (by linarith : 4 ≤ X))).2]))
              (sq_nonneg α)
        _ = Real.exp (α ^ 2 * 22) * Real.exp (Real.log (Real.log X) * α ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 22 * (Real.log X) ^ (α ^ 2) := by
            rw [← Real.rpow_def_of_pos hlogX_pos]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp only [α]; norm_num)) (by positivity)
    · intro n _ hnot
      have hno : ¬ ∃ A ∈ PE.powerset, ∏ p ∈ A, p = n := fun ⟨A, hA, hEq⟩ => hnot (Finset.mem_image.mpr ⟨A, hA, hEq⟩)
      simp only [coeff, hno, ↓reduceDIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  -- Step 4: Integrate on `[-X, X]`
  have hpt_sq : ∀ t ∈ Set.Icc (-X) X,
      ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ 2 / (1 + t ^ 2) ≤
        (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * (‖dirichletPoly N coeff t‖ ^ 2 / (1 + t ^ 2)) := by
    intro t ht
    have hLs := (hlog_Lsift (u + t)).1
    have hut : |u + t| ≤ X ^ 2 := by
      have ht_abs : |t| ≤ X := abs_le.mpr ht
      calc |u + t| ≤ |u| + |t| := abs_add_le u t
        _ ≤ X ^ 2 / 2 + X := by linarith
        _ ≤ X ^ 2 := by nlinarith
    have h1 := hsup (u + t) hut
    have h2 := hcomp_H t; rw [hH_dp t] at h2
    have hsplit_norm : ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ =
        ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ c *
        ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ α := by
      rw [← Real.rpow_add hLs]; dsimp only [c, α]; norm_num
    have hpow_c : ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ c ≤
        C_sup * (Real.log X) ^ (c * (1 - c)) := by
      calc _ ≤ (C_sup * (Real.log X) ^ (1 - c)) ^ c := Real.rpow_le_rpow hLs.le h1 (by dsimp only [c]; norm_num)
        _ = C_sup ^ c * ((Real.log X) ^ (1 - c)) ^ c := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ C_sup * (Real.log X) ^ (c * (1 - c)) := by
            rw [← Real.rpow_mul hlogX_pos.le, mul_comm (1 - c) c]
            have hCsup1 : 1 ≤ C_sup := Real.one_le_exp (by positivity)
            exact mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le hCsup1 (by dsimp only [c]; norm_num)).trans (Real.rpow_one _).le) (by positivity)
    have hprod_le : ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ≤
        (C_sup * C_e * (Real.log X) ^ (c * (1 - c))) * ‖dirichletPoly N coeff t‖ := by
      rw [hsplit_norm]
      calc _ ≤ (C_sup * (Real.log X) ^ (c * (1 - c))) * (C_e * ‖dirichletPoly N coeff t‖) :=
            mul_le_mul hpow_c h2 (by positivity) (by positivity)
        _ = _ := by ring
    have hsq_le : ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ 2 ≤
        (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * ‖dirichletPoly N coeff t‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ hLs.le hprod_le 2
      rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((Real.log X) ^ (c * (1 - c))) 2,
        ← Real.rpow_mul hlogX_pos.le] at hsq
      have hexp : c * (1 - c) * ((2 : ℕ) : ℝ) = 2 * c * (1 - c) := by push_cast; ring
      rwa [hexp] at hsq
    calc _ ≤ ((C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * ‖dirichletPoly N coeff t‖ ^ 2) / (1 + t ^ 2) :=
          div_le_div_of_nonneg_right hsq_le (by positivity)
      _ = _ := by ring
  have hcont_L : Continuous (fun t : ℝ =>
      ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ 2 / (1 + t ^ 2)) := by
    have hsum_σ : LSeriesSummable (siftedChi E χ) (σ : ℂ) :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_siftedChi_le_one E χ n) (by simpa using hσ1)
    have hLc : Continuous (fun t : ℝ => LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)) := by
      refine continuous_tsum (fun n => ?_) hsum_σ.norm (fun n t => ?_)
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
    exact (hLc.norm.pow 2).div (continuous_const.add (continuous_pow 2)) (fun t => ne_of_gt (by positivity))
  have hcont_dp : Continuous (fun t : ℝ =>
      (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * (‖dirichletPoly N coeff t‖ ^ 2 / (1 + t ^ 2))) :=
    continuous_const.mul (((continuous_dirichletPoly N coeff).norm.pow 2).div
      (continuous_const.add (continuous_pow 2)) (fun t => by change (1 : ℝ) + t ^ 2 ≠ 0; positivity))
  calc ∫ t in Set.Icc (-X) X,
          ‖LSeries (siftedChi E χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ^ 2 / (1 + t ^ 2)
      ≤ ∫ t in Set.Icc (-X) X,
          (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * (‖dirichletPoly N coeff t‖ ^ 2 / (1 + t ^ 2)) :=
        setIntegral_mono_on hcont_L.integrableOn_Icc hcont_dp.integrableOn_Icc measurableSet_Icc hpt_sq
    _ = (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) *
          ∫ t in Set.Icc (-X) X, ‖dirichletPoly N coeff t‖ ^ 2 / (1 + t ^ 2) := integral_const_mul _ _
    _ ≤ (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * (C_W * (Real.exp 22 * (Real.log X) ^ (α ^ 2))) :=
        mul_le_mul_of_nonneg_left ((hW N coeff X (by linarith)).trans (mul_le_mul_of_nonneg_left hcoeff_l2 hC_W.le)) (by positivity)
    _ = C_F * ((Real.log X) ^ (2 * c * (1 - c)) * (Real.log X) ^ (α ^ 2)) := by dsimp only [C_F]; ring
    _ = C_F * (Real.log X) ^ (1 - 1 / 64 : ℝ) := by
        rw [← Real.rpow_add hlogX_pos]; dsimp only [c, α]; congr 2; norm_num

/-- Concrete non-vacuity witness for `UncondHalaszL2`. -/
example :
    ∃ C_F X₀ : ℝ, 0 < C_F ∧ 16 ≤ X₀ ∧
      ∫ t in Set.Icc (-X₀) X₀,
        ‖LSeries (siftedChi ∅ (1 : DirichletCharacter ℂ 1))
          (((1 + 1 / Real.log X₀ : ℝ) : ℂ) + ((0 + t : ℝ) : ℂ) * I)‖ ^ 2 / (1 + t ^ 2) ≤
        C_F * (Real.log X₀) ^ (1 - 1 / 64 : ℝ) := by
  obtain ⟨C_F, X₀, hCF, hX₀, hmain⟩ := weighted_sifted_invL_l2_bound_uncond
  refine ⟨C_F, X₀, hCF, hX₀, hmain X₀ le_rfl 1 ?_ 1 0 (by positivity) ∅ (Finset.empty_subset _)⟩
  have hlog1 : 1 ≤ Real.log X₀ := by
    have he : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he.trans hX₀)
  simpa using Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 1 / 125)

end BallotBessel.ShortExpSum
