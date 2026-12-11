/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_HalaszMuChiPart2a

set_option autoImplicit false

/-!
# Track 3D — Quantitative Halász for `μ · χ` Part 2b (`T3D_MR_HalaszMuChiPart2b`)

Proves `weighted_invL_l2_bound_rh`: weighted `L²` bound `O((log X)^{1 - c^2})` for `1 / L(σ + i(u + t), χ)`
via `rh_mu_chi_nonpretentious` and the finite Euler polynomial `H_α`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter
open Foundations.LibANTGL1

private lemma nat_prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; have := hp.two_le; have := Nat.le_of_dvd one_pos hdvd; omega
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha] at hdvd
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact ⟨a, Finset.mem_insert_self a t, h⟩
      · obtain ⟨i, hi, hpi⟩ := ih h
        exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- **RH Weighted `L²` Bound for `1 / L(σ + i(u + t), χ)` via `H_α` (`weighted_invL_l2_bound_rh`):**
Under `RiemannHypothesis`, for every `q ≥ 1` and `χ : DirichletCharacter ℂ q`, there exist
`c ∈ (0, 1 / 2]` and `C_F > 0` such that for all `X ≥ 16` (`σ = 1 + 1 / log X`) and all `|u| ≤ X²`:
`∫ t in Set.Icc (-X) X, ‖(DirichletCharacter.LFunction χ (σ + i(u + t)))⁻¹‖² / (1 + t²) ≤ C_F * (log X)^{1 - c²}`. -/
theorem weighted_invL_l2_bound_rh (hRH : RiemannHypothesis) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∃ c C_F : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < C_F ∧
      ∀ X : ℝ, 16 ≤ X → ∀ u : ℝ, |u| ≤ X ^ 2 →
        let σ : ℝ := 1 + 1 / Real.log X
        ∫ t in Set.Icc (-X) X,
            ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ^ 2 / (1 + t ^ 2) ≤
          C_F * (Real.log X) ^ (1 - c ^ 2) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hnp⟩ := rh_mu_chi_nonpretentious hRH χ (A := 3) (by norm_num)
  obtain ⟨C_W, hC_W, hW⟩ := weighted_dirichletPoly_l2_bound
  set c : ℝ := min c₀ (1 / 2)
  have hc_pos : 0 < c := lt_min hc₀ (by norm_num)
  have hc_le : c ≤ 1 / 2 := min_le_right _ _
  have hc_le_c0 : c ≤ c₀ := min_le_left _ _
  set α : ℝ := 1 - c
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith
  set C_sup : ℝ := Real.exp (C₀ + 42)
  set C_e : ℝ := Real.exp 100
  set C_F : ℝ := C_sup ^ 2 * C_e ^ 2 * C_W * Real.exp 22
  refine ⟨c, C_F, hc_pos, hc_le, by positivity, fun X hX u hu => ?_⟩
  intro σ
  have hlogX_gt2 : 2 < Real.log X := by
    have h16 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h16 hX)
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogX_ge1 : 1 ≤ Real.log X := by linarith
  have hloglog_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hlogX_ge1
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX_pos]
  let P : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  -- Step 1: Sup-norm bound `‖1 / L(σ + iτ, χ)‖ ≤ C_sup * (log X)^(1 - c)` for all `|τ| ≤ X^3`
  have hsup : ∀ τ : ℝ, |τ| ≤ X ^ 3 →
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I))⁻¹‖ ≤ C_sup * (Real.log X) ^ (1 - c) := by
    intro τ hτ
    have hD := hnp X hX (-τ) (by simpa [abs_neg] using hτ)
    have hne1 : (σ : ℂ) + (τ : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hL_ne : DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hne1) (by simp [hσ1.le])
    have hD_rew : pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
          (fun n => χ n * (n : ℂ) ^ (((-τ : ℝ) : ℂ) * I)) X =
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ P, (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) := by
      unfold pretentiousDistSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hμ : (ArithmeticFunction.moebius p : ℂ) = -1 := by
        rw [ArithmeticFunction.moebius_apply_prime hpr]; norm_num
      have hterm : (-1 * starRingEnd ℂ (χ p * (p : ℂ) ^ (((-τ : ℝ) : ℂ) * I))).re =
          -(χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re := by
        rw [neg_one_mul, Complex.neg_re, Complex.conj_re]; push_cast; rfl
      dsimp only; rw [hμ, hterm]; ring
    have hm := (abs_le.mp (mertens_second_approx (by linarith : 4 ≤ X))).2
    have hchi := (abs_le.mp (prime_sum_chi_eq_log_L χ (by linarith : 4 ≤ X) τ)).2
    have hlog_inv : Real.log ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I))⁻¹‖ ≤
        (C₀ + 42) + (1 - c) * Real.log (Real.log X) := by
      rw [norm_inv, Real.log_inv]
      have hc_mul : c * Real.log (Real.log X) ≤ c₀ * Real.log (Real.log X) :=
        mul_le_mul_of_nonneg_right hc_le_c0 hloglog_nn
      dsimp only [P] at hD_rew
      have hD' : c₀ * Real.log (Real.log X) - C₀ ≤
          (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
            ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (χ p * (p : ℂ) ^ (-(τ : ℂ) * I)).re / (p : ℝ) := by
        rwa [← hD_rew]
      dsimp only [σ]
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_inv
    rw [Real.exp_log (norm_pos_iff.mpr (inv_ne_zero hL_ne)), Real.exp_add,
      mul_comm (1 - c), ← Real.rpow_def_of_pos hlogX_pos] at hexp
    exact hexp
  -- Step 2: Finite Euler polynomial `H_α(t) = ∏_{p ∈ P} (1 - α χ(p) p^{-(σ + i(u + t))})`
  let f_p : ℕ → ℂ := fun p => -(α : ℂ) * χ p * (p : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))
  let H : ℝ → ℂ := fun t => ∏ p ∈ P, (1 + f_p p * (p : ℂ) ^ (-(I * (t : ℂ))))
  have hcomp_H : ∀ t : ℝ,
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ^ α ≤ C_e * ‖H t‖ := by
    intro t
    have hne1 : (σ : ℂ) + ((u + t : ℝ) : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hL_ne : DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hne1) (by simp [hσ1.le])
    have hH_pos : ∀ p ∈ P, 0 < ‖1 + f_p p * (p : ℂ) ^ (-(I * (t : ℂ)))‖ := fun p hp => by
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hzn : ‖-(f_p p * (p : ℂ) ^ (-(I * (t : ℂ))))‖ ≤ 1 / 2 := by
        rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hα_pos.le, Complex.norm_natCast_cpow_of_pos hpr.pos,
          Complex.norm_natCast_cpow_of_pos hpr.pos]
        have hre1 : (-((σ : ℂ) + (u : ℂ) * I)).re = -σ := by simp
        have hre2 : (-(I * (t : ℂ))).re = 0 := by simp
        rw [hre1, hre2, Real.rpow_zero, mul_one, Real.rpow_neg (Nat.cast_nonneg p)]
        have hpσ : (2 : ℝ) ≤ (p : ℝ) ^ σ := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hp_ge2 zero_le_one
            _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ1.le
        have hχ := norm_dirichletChar_le_one χ p
        calc α * ‖χ p‖ * ((p : ℝ) ^ σ)⁻¹ ≤ 1 * 1 * (2 : ℝ)⁻¹ :=
              mul_le_mul (mul_le_mul hα_lt1.le hχ (norm_nonneg _) zero_le_one)
                (inv_anti₀ (by norm_num) hpσ) (by positivity) (by positivity)
          _ = 1 / 2 := by norm_num
      have h := norm_sub_norm_le (1 : ℂ) (-(f_p p * (p : ℂ) ^ (-(I * (t : ℂ)))))
      rw [sub_neg_eq_add, norm_one] at h; linarith
    have hH_norm_pos : 0 < ‖H t‖ := by
      dsimp only [H]; rw [norm_prod]; exact Finset.prod_pos hH_pos
    have hlogH : Real.log ‖H t‖ = ∑ p ∈ P, Real.log ‖1 + f_p p * (p : ℂ) ^ (-(I * (t : ℂ)))‖ := by
      dsimp only [H]; rw [norm_prod, Real.log_prod (fun p hp => (hH_pos p hp).ne')]
    have hterm_log : ∀ p ∈ P,
        -(α * (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ) - 18 / (p : ℝ) ^ 2 ≤
          Real.log ‖1 + f_p p * (p : ℂ) ^ (-(I * (t : ℂ)))‖ := fun p hp => by
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      set z : ℂ := -(f_p p * (p : ℂ) ^ (-(I * (t : ℂ))))
      have hz_eq : z = (α : ℂ) * χ p * (p : ℂ) ^ (-((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)) := by
        dsimp only [z, f_p]
        rw [show -(-(α : ℂ) * χ p * (p : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I)) * (p : ℂ) ^ (-(I * (t : ℂ)))) =
              (α : ℂ) * χ p * ((p : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I)) * (p : ℂ) ^ (-(I * (t : ℂ)))) by ring,
          ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hpr.ne_zero)]
        congr 2; push_cast; ring
      have hz_norm : ‖z‖ ≤ 1 / (p : ℝ) := by
        rw [hz_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
          Complex.norm_natCast_cpow_of_pos hpr.pos]
        have hre : (-((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)).re = -σ := by simp
        rw [hre, Real.rpow_neg (Nat.cast_nonneg p), one_div]
        have hpσ : (p : ℝ) ≤ (p : ℝ) ^ σ := by
          calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ1.le
        calc α * ‖χ p‖ * ((p : ℝ) ^ σ)⁻¹ ≤ 1 * 1 * (p : ℝ)⁻¹ :=
              mul_le_mul (mul_le_mul hα_lt1.le (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one)
                (inv_anti₀ (by linarith) hpσ) (by positivity) (by positivity)
          _ = (p : ℝ)⁻¹ := by ring
      have hz_half : ‖z‖ ≤ 1 / 2 := hz_norm.trans (one_div_le_one_div_of_le (by norm_num) hp_ge2)
      have happ := (abs_le.mp (real_log_norm_one_sub_approx hz_half)).1
      have h1z : 1 - z = 1 + f_p p * (p : ℂ) ^ (-(I * (t : ℂ))) := by dsimp only [z]; ring
      rw [h1z] at happ
      have hz_re : z.re = α * (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ := by
        rw [hz_eq]
        have hpow_split : (p : ℂ) ^ (-((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)) =
            (((1 / (p : ℝ) ^ σ : ℝ) : ℂ)) * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I) := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          rw [show -((σ : ℂ) + ((u + t : ℝ) : ℂ) * I) = (-(σ : ℂ)) + (-((u + t : ℝ) : ℂ) * I) by ring,
            Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hpr.ne_zero)]
          congr 1
          rw [← Complex.ofReal_natCast, Complex.cpow_neg, ← Complex.ofReal_cpow hp_pos.le,
            Complex.ofReal_div, Complex.ofReal_one, one_div]
        rw [hpow_split, show (α : ℂ) * χ p * (((1 / (p : ℝ) ^ σ : ℝ) : ℂ) * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)) =
            (((α / (p : ℝ) ^ σ : ℝ) : ℂ)) * (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)) by push_cast; ring,
          Complex.re_ofReal_mul]
        ring
      have hsq_le : ‖z‖ ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
        rwa [one_div_pow] at this
      rw [hz_re] at happ
      have h18 : 18 * ‖z‖ ^ 2 ≤ 18 / (p : ℝ) ^ 2 := by
        calc 18 * ‖z‖ ^ 2 ≤ 18 * (1 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
          _ = 18 / (p : ℝ) ^ 2 := by ring
      linarith
    have hsum_inv_sq : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
      have hsub : P ⊆ Finset.Ioc 0 ⌊X⌋₊ := fun p hp => by
        have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩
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
    have hhead := sum_prime_head_diff_le_seven (by linarith : 4 ≤ X)
    have hdiff_sum : |∑ p ∈ P, (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) -
        ∑ p ∈ P, (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ| ≤ 7 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun p hp => ?_).trans hhead
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hre_le1 : |(χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re| ≤ 1 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpr.pos]
        have hre0 : (-((u + t : ℝ) : ℂ) * I).re = 0 := by simp
        rw [hre0, Real.rpow_zero, mul_one]; exact norm_dirichletChar_le_one χ p
      rw [show (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) -
            (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ =
          (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re * (1 / (p : ℝ) - 1 / (p : ℝ) ^ σ) by ring,
        abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hre_le1
    have hchi := (abs_le.mp (prime_sum_chi_eq_log_L χ (by linarith : 4 ≤ X) (u + t))).2
    have hsum_log := Finset.sum_le_sum hterm_log
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      show ∑ p ∈ P, α * (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ =
          α * ∑ p ∈ P, (χ p * (p : ℂ) ^ (-((u + t : ℝ) : ℂ) * I)).re / (p : ℝ) ^ σ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring,
      show ∑ p ∈ P, (18 : ℝ) / (p : ℝ) ^ 2 = 18 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring] at hsum_log
    have hlog_ineq : α * Real.log ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ≤
        100 + Real.log ‖H t‖ := by
      rw [norm_inv, Real.log_inv, hlogH]
      have hdiff1 := (abs_le.mp hdiff_sum).1
      nlinarith [hα_pos, hα_lt1, hsum_inv_sq, hchi, hsum_log, hdiff1]
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    rw [mul_comm α, ← Real.rpow_def_of_pos (norm_pos_iff.mpr (inv_ne_zero hL_ne)),
      Real.exp_add, Real.exp_log hH_norm_pos] at hexp
    exact hexp
  -- Step 3: Express `H t` as `dirichletPoly N coeff t` and apply `weighted_dirichletPoly_l2_bound`
  let N : ℕ := ∏ p ∈ P, p
  have hprod_pos : ∀ A ∈ P.powerset, 1 ≤ ∏ p ∈ A, p ∧ ∏ p ∈ A, p ≤ N := fun A hA => by
    have hsub : A ⊆ P := Finset.mem_powerset.mp hA
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
        (Finset.mem_filter.mp (hsub hp)).2.ne_zero)
    · have hmul : (∏ p ∈ A, p) * (∏ p ∈ P \ A, p) = N := by
        dsimp only [N]; rw [mul_comm, Finset.prod_sdiff hsub]
      have hge1 : 1 ≤ ∏ p ∈ P \ A, p := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
        (Finset.mem_filter.mp (Finset.sdiff_subset hp)).2.ne_zero)
      calc ∏ p ∈ A, p = (∏ p ∈ A, p) * 1 := (mul_one _).symm
        _ ≤ (∏ p ∈ A, p) * (∏ p ∈ P \ A, p) := Nat.mul_le_mul_left _ hge1
        _ = N := hmul
  have hinj_prod : Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (P.powerset : Set (Finset ℕ)) := by
    intro A hA B hB heq
    dsimp only at heq
    have hApr : ∀ p ∈ A, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hA hp)).2
    have hBpr : ∀ p ∈ B, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hB hp)).2
    have hpfA : (∏ p ∈ A, p).primeFactors = A := by
      ext p; rw [Nat.mem_primeFactors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hApr q hq).ne_zero)]
      constructor
      · rintro ⟨hp, hdvd⟩
        obtain ⟨q, hqA, hpq⟩ := nat_prime_dvd_finset_prod hp hdvd
        exact (Nat.prime_dvd_prime_iff_eq hp (hApr q hqA)).mp hpq ▸ hqA
      · intro hpA; exact ⟨hApr p hpA, Finset.dvd_prod_of_mem id hpA⟩
    have hpfB : (∏ p ∈ B, p).primeFactors = B := by
      ext p; rw [Nat.mem_primeFactors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hBpr q hq).ne_zero)]
      constructor
      · rintro ⟨hp, hdvd⟩
        obtain ⟨q, hqB, hpq⟩ := nat_prime_dvd_finset_prod hp hdvd
        exact (Nat.prime_dvd_prime_iff_eq hp (hBpr q hqB)).mp hpq ▸ hqB
      · intro hpB; exact ⟨hBpr p hpB, Finset.dvd_prod_of_mem id hpB⟩
    rw [← hpfA, ← hpfB, heq]
  let coeff : ℕ → ℂ := fun n =>
    if h : ∃ A ∈ P.powerset, ∏ p ∈ A, p = n then ∏ p ∈ Classical.choose h, f_p p else 0
  have hcoeff_prod : ∀ A ∈ P.powerset, coeff (∏ p ∈ A, p) = ∏ p ∈ A, f_p p := fun A hA => by
    have hex : ∃ B ∈ P.powerset, ∏ p ∈ B, p = ∏ p ∈ A, p := ⟨A, hA, rfl⟩
    dsimp only [coeff]; simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    rw [hinj_prod hspec.1 hA hspec.2]
  have hH_dp : ∀ t : ℝ, H t = dirichletPoly N coeff t := by
    intro t
    dsimp only [H]; rw [Finset.prod_one_add]
    unfold dirichletPoly
    have hmaps : ∀ A ∈ P.powerset, (∏ p ∈ A, p) ∈ Finset.Icc 1 N := fun A hA =>
      Finset.mem_Icc.mpr (hprod_pos A hA)
    have hsub_img : P.powerset.image (fun A => ∏ p ∈ A, p) ⊆ Finset.Icc 1 N := fun n hn => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hn; exact hmaps A hA
    rw [← Finset.sum_subset hsub_img]
    · rw [Finset.sum_image (fun A hA B hB h => hinj_prod hA hB h)]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [hcoeff_prod A hA, Finset.prod_mul_distrib]
      congr 1
      have hpos : ∀ p ∈ A, (0 : ℝ) < (p : ℝ) := fun p hp =>
        Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_powerset.mp hA hp)).2.pos
      have hp_pos : (0 : ℝ) < ((∏ p ∈ A, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod]; exact Finset.prod_pos hpos
      have h1 : ∀ p ∈ A, (p : ℂ) ^ (-(I * (t : ℂ))) =
          Complex.exp ((Real.log (p : ℝ) : ℂ) * (-(I * (t : ℂ)))) := fun p hp => by
        rw [← Complex.ofReal_natCast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos p hp).ne'),
          ← Complex.ofReal_log (hpos p hp).le]
      have hlog_eq : Real.log ((∏ p ∈ A, p : ℕ) : ℝ) = ∑ p ∈ A, Real.log (p : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod (fun p hp => (hpos p hp).ne')]
      rw [Finset.prod_congr rfl h1, ← Complex.exp_sum, ← Finset.sum_mul,
        ← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
        ← Complex.ofReal_log hp_pos.le, hlog_eq, Complex.ofReal_sum]
    · intro n _ hnot
      have hno : ¬ ∃ A ∈ P.powerset, ∏ p ∈ A, p = n := fun ⟨A, hA, hEq⟩ =>
        hnot (Finset.mem_image.mpr ⟨A, hA, hEq⟩)
      simp only [coeff, hno, ↓reduceDIte, zero_mul]
  have hcoeff_l2 : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖coeff n‖ ^ 2 ≤ Real.exp 22 * (Real.log X) ^ (α ^ 2) := by
    have hsub_img : P.powerset.image (fun A => ∏ p ∈ A, p) ⊆ Finset.Icc 1 N := fun n hn => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hn; exact Finset.mem_Icc.mpr (hprod_pos A hA)
    rw [← Finset.sum_subset hsub_img]
    · rw [Finset.sum_image (fun A hA B hB h => hinj_prod hA hB h)]
      have hterm : ∀ A ∈ P.powerset, ((∏ p ∈ A, p : ℕ) : ℝ) * ‖coeff (∏ p ∈ A, p)‖ ^ 2 ≤
          ∏ p ∈ A, (α ^ 2 / (p : ℝ)) := fun A hA => by
        rw [hcoeff_prod A hA, Nat.cast_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
        have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_powerset.mp hA hp)).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        dsimp only [f_p]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
          Complex.norm_natCast_cpow_of_pos hpr.pos]
        have hre : (-((σ : ℂ) + (u : ℂ) * I)).re = -σ := by simp
        rw [hre, mul_pow, mul_pow, Real.rpow_neg hp_pos.le, inv_pow, ← Real.rpow_natCast ((p : ℝ) ^ σ) 2,
          ← Real.rpow_mul hp_pos.le]
        have hp2σ : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (σ * (2 : ℕ)) := by
          rw [← Real.rpow_natCast (p : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) (by push_cast; linarith)
        have hχ2 : ‖χ p‖ ^ 2 ≤ 1 := by
          have := norm_dirichletChar_le_one χ p; nlinarith [norm_nonneg (χ p)]
        calc (p : ℝ) * (α ^ 2 * ‖χ p‖ ^ 2 * ((p : ℝ) ^ (σ * (2 : ℕ)))⁻¹)
            ≤ (p : ℝ) * (α ^ 2 * 1 * ((p : ℝ) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hχ2 (sq_nonneg α))
                (inv_anti₀ (sq_pos_of_pos hp_pos) hp2σ) (by positivity) (by positivity)) hp_pos.le
          _ = α ^ 2 / (p : ℝ) := by field_simp [hp_pos.ne']
      calc ∑ A ∈ P.powerset, ((∏ p ∈ A, p : ℕ) : ℝ) * ‖coeff (∏ p ∈ A, p)‖ ^ 2
          ≤ ∑ A ∈ P.powerset, ∏ p ∈ A, (α ^ 2 / (p : ℝ)) := Finset.sum_le_sum hterm
        _ = ∏ p ∈ P, (1 + α ^ 2 / (p : ℝ)) := (Finset.prod_one_add _).symm
        _ ≤ ∏ p ∈ P, Real.exp (α ^ 2 / (p : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp (α ^ 2 / (p : ℝ))])
        _ = Real.exp (∑ p ∈ P, α ^ 2 / (p : ℝ)) := (Real.exp_sum _ _).symm
        _ = Real.exp (α ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ Real.exp (α ^ 2 * (Real.log (Real.log X) + 22)) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (mertens_second_approx (by linarith : 4 ≤ X))).2])
              (sq_nonneg α)
        _ = Real.exp (α ^ 2 * 22) * Real.exp (Real.log (Real.log X) * α ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 22 * (Real.log X) ^ (α ^ 2) := by
            rw [← Real.rpow_def_of_pos hlogX_pos]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hα_pos, hα_lt1])) (by positivity)
    · intro n _ hnot
      have hno : ¬ ∃ A ∈ P.powerset, ∏ p ∈ A, p = n := fun ⟨A, hA, hEq⟩ =>
        hnot (Finset.mem_image.mpr ⟨A, hA, hEq⟩)
      simp only [coeff, hno, ↓reduceDIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
  -- Step 4: Pointwise `‖1/L‖² = (‖1/L‖^c)² * (‖1/L‖^α)² ≤ ... * ‖H t‖²`, then integrate on `[-X, X]`
  have hpt_sq : ∀ t ∈ Set.Icc (-X) X,
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ^ 2 / (1 + t ^ 2) ≤
        (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * (‖dirichletPoly N coeff t‖ ^ 2 / (1 + t ^ 2)) := by
    intro t ht
    have hne1 : (σ : ℂ) + ((u + t : ℝ) : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hL_ne : DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hne1) (by simp [hσ1.le])
    have hpos_L : 0 < ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ :=
      norm_pos_iff.mpr (inv_ne_zero hL_ne)
    have hut : |u + t| ≤ X ^ 3 := by
      have ht_abs : |t| ≤ X := abs_le.mpr ht
      calc |u + t| ≤ |u| + |t| := abs_add_le u t
        _ ≤ X ^ 2 + X := by linarith
        _ ≤ X ^ 3 := by nlinarith
    have h1 := hsup (u + t) hut
    have h2 := hcomp_H t
    rw [hH_dp t] at h2
    have hsplit_norm : ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ =
        ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ^ c *
        ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ^ α := by
      rw [← Real.rpow_add hpos_L]; dsimp only [α]; ring_nf; exact (Real.rpow_one _).symm
    have hpow_c : ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ^ c ≤
        C_sup * (Real.log X) ^ (c * (1 - c)) := by
      calc ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ^ c
          ≤ (C_sup * (Real.log X) ^ (1 - c)) ^ c := Real.rpow_le_rpow hpos_L.le h1 hc_pos.le
        _ = C_sup ^ c * ((Real.log X) ^ (1 - c)) ^ c := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ C_sup * (Real.log X) ^ (c * (1 - c)) := by
            rw [← Real.rpow_mul hlogX_pos.le, mul_comm (1 - c) c]
            have hCsup1 : 1 ≤ C_sup := Real.one_le_exp (by positivity)
            exact mul_le_mul_of_nonneg_right
              (by calc C_sup ^ c ≤ C_sup ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hCsup1 (by linarith)
                  _ = C_sup := Real.rpow_one _) (by positivity)
    have hprod_le : ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ≤
        (C_sup * C_e * (Real.log X) ^ (c * (1 - c))) * ‖dirichletPoly N coeff t‖ := by
      rw [hsplit_norm]
      calc _ ≤ (C_sup * (Real.log X) ^ (c * (1 - c))) * (C_e * ‖dirichletPoly N coeff t‖) :=
            mul_le_mul hpow_c h2 (by positivity) (by positivity)
        _ = (C_sup * C_e * (Real.log X) ^ (c * (1 - c))) * ‖dirichletPoly N coeff t‖ := by ring
    have hsq_le : ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ^ 2 ≤
        (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * ‖dirichletPoly N coeff t‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ hpos_L.le hprod_le 2
      rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((Real.log X) ^ (c * (1 - c))) 2,
        ← Real.rpow_mul hlogX_pos.le] at hsq
      have hexp : c * (1 - c) * ((2 : ℕ) : ℝ) = 2 * c * (1 - c) := by push_cast; ring
      rwa [hexp] at hsq
    calc ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ^ 2 / (1 + t ^ 2)
        ≤ ((C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * ‖dirichletPoly N coeff t‖ ^ 2) / (1 + t ^ 2) :=
          div_le_div_of_nonneg_right hsq_le (by positivity)
      _ = (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * (‖dirichletPoly N coeff t‖ ^ 2 / (1 + t ^ 2)) := by ring
  have hcont_L : Continuous (fun t : ℝ =>
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ^ 2 / (1 + t ^ 2)) := by
    have hL_cont : Continuous (fun t : ℝ => (DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hne1 : (σ : ℂ) + ((u + t : ℝ) : ℂ) * I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hnz : DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hne1) (by simp [hσ1.le])
      have hd : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I) :=
        DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hne1)
      have hmap : Continuous (fun s : ℝ => (σ : ℂ) + ((u + s : ℝ) : ℂ) * I) :=
        continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)
      exact (ContinuousAt.comp (g := DirichletCharacter.LFunction χ)
        (f := fun s : ℝ => (σ : ℂ) + ((u + s : ℝ) : ℂ) * I) hd.continuousAt hmap.continuousAt).inv₀ hnz
    exact (hL_cont.norm.pow 2).div (continuous_const.add (continuous_pow 2))
      (fun t => ne_of_gt (show (0 : ℝ) < 1 + t ^ 2 by positivity))
  have hcont_dp : Continuous (fun t : ℝ =>
      (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * (‖dirichletPoly N coeff t‖ ^ 2 / (1 + t ^ 2))) :=
    continuous_const.mul (((continuous_dirichletPoly N coeff).norm.pow 2).div
      (continuous_const.add (continuous_pow 2))
      (fun t => ne_of_gt (show (0 : ℝ) < 1 + t ^ 2 by positivity)))
  calc ∫ t in Set.Icc (-X) X,
          ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I))⁻¹‖ ^ 2 / (1 + t ^ 2)
      ≤ ∫ t in Set.Icc (-X) X,
          (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) * (‖dirichletPoly N coeff t‖ ^ 2 / (1 + t ^ 2)) :=
        setIntegral_mono_on hcont_L.integrableOn_Icc hcont_dp.integrableOn_Icc measurableSet_Icc hpt_sq
    _ = (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) *
          ∫ t in Set.Icc (-X) X, ‖dirichletPoly N coeff t‖ ^ 2 / (1 + t ^ 2) := integral_const_mul _ _
    _ ≤ (C_sup ^ 2 * C_e ^ 2 * (Real.log X) ^ (2 * c * (1 - c))) *
          (C_W * (Real.exp 22 * (Real.log X) ^ (α ^ 2))) :=
        mul_le_mul_of_nonneg_left ((hW N coeff X (by linarith)).trans (mul_le_mul_of_nonneg_left hcoeff_l2 hC_W.le))
          (by positivity)
    _ = C_F * ((Real.log X) ^ (2 * c * (1 - c)) * (Real.log X) ^ (α ^ 2)) := by dsimp only [C_F]; ring
    _ = C_F * (Real.log X) ^ (1 - c ^ 2) := by
        rw [← Real.rpow_add hlogX_pos]; dsimp only [α]; congr 2; ring

/-- Non-vacuity witness for `T3D_MR_HalaszMuChiPart2b`. -/
example : |Real.log ‖(1 : ℂ) - 0‖ + (0 : ℂ).re| ≤ 18 * ‖(0 : ℂ)‖ ^ 2 :=
  real_log_norm_one_sub_approx (by simp)

end HardGapBarrier1.ShellLowerBound
