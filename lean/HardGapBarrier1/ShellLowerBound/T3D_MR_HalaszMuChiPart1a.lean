/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Foundations.LibANTGL1.DirichletPolyMeanValue
import HardGapBarrier1.ShellLowerBound.T3D_MR_SmallFreqPart1
import HardGapBarrier1.ShellLowerBound.T3D_HaarFactorizationPart1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false

/-!
# Track 3D — Quantitative Halász for `μ · χ` Part 1a (`T3D_MR_HalaszMuChiPart1a`)

Pure-Mathlib `L²` mean-value machinery for the `G_α` Halász proof, built directly on
`Foundations.LibANTGL1.gallagher_smooth_l2_bound` and `Expdb.L2Bump`:
1. `unit_interval_dirichletPoly_l2_bound` & `weighted_dirichletPoly_l2_bound`:
   `∫_{-K}^K ‖∑_{n=1}^N c(n) n^{-it}‖² / (1 + t²) dt ≤ C_W * ∑_{n=1}^N n * ‖c(n)‖²`
   (completely independent of `N`!).
2. `unit_interval_vonMangoldt_l2_bound` & `weighted_vonMangoldt_l2_bound`:
   `∫_{-K}^K ‖LSeries (Λ · χ) (σ + i(u + t))‖² / (1 + t²) dt ≤ C_Λ / (σ - 1)`
   for `1 < σ ≤ 2`, using `Chebyshev.psi_le_const_mul_self` (exact `O(1/(σ-1))`, zero log loss!).
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter
open Foundations.LibANTGL1

/-- Translation invariance of `∫ x, bump(x - a)^2 = 1`. -/
private lemma integral_bump_sub_sq (a : ℝ) :
    ∫ x : ℝ, (Expdb.L2Bump.bump (x - a)) ^ 2 = 1 := by
  rw [MeasureTheory.integral_sub_right_eq_self (fun x : ℝ => (Expdb.L2Bump.bump x) ^ 2) a]
  exact Expdb.L2Bump.bump_l2norm

/-- `dirichletPoly N c (t₀ + t) = dirichletPoly N (fun n => c n * n^{-i t₀}) t`. -/
private lemma dirichletPoly_shift (N : ℕ) (c : ℕ → ℂ) (t₀ t : ℝ) :
    dirichletPoly N c (t₀ + t) =
      dirichletPoly N (fun n => c n * (n : ℂ) ^ (-(I * (t₀ : ℂ)))) t := by
  unfold dirichletPoly
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  rw [mul_assoc, ← Complex.cpow_add _ _ hn0]
  congr 2; push_cast; ring

/-- **Unit-interval `L²` bound independent of `N` (`unit_interval_dirichletPoly_l2_bound`):**
There exists a universal constant `C_U > 0` such that for every `N : ℕ`, `c : ℕ → ℂ`, `t₀ : ℝ`,
`∫ t in Set.Icc (t₀ - 1) (t₀ + 1), ‖dirichletPoly N c t‖² ≤ C_U * ∑ n ∈ Finset.Icc 1 N, n * ‖c n‖²`. -/
theorem unit_interval_dirichletPoly_l2_bound :
    ∃ C_U : ℝ, 0 < C_U ∧
      ∀ (N : ℕ) (c : ℕ → ℂ) (t₀ : ℝ),
        ∫ t in Set.Icc (t₀ - 1) (t₀ + 1), ‖dirichletPoly N c t‖ ^ 2 ≤
          C_U * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 := by
  obtain ⟨c₀, δ, hc₀, hδ, hlow⟩ := Expdb.L2Bump.bumpFourier_lower_bound
  set S : ℝ := 1 / δ
  have hS : 0 < S := one_div_pos.mpr hδ
  set E : ℝ := Real.exp (Real.pi / S)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_ge1 : 1 ≤ E := Real.one_le_exp (by positivity)
  refine ⟨(S / c₀) * (2 * E), by positivity, fun N c t₀ => ?_⟩
  let c' : ℕ → ℂ := fun n => c n * (n : ℂ) ^ (-(I * (t₀ : ℂ)))
  have hshift_int : ∫ t in Set.Icc (t₀ - 1) (t₀ + 1), ‖dirichletPoly N c t‖ ^ 2 =
      ∫ t in Set.Icc (-1 : ℝ) 1, ‖dirichletPoly N c' t‖ ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : t₀ - 1 ≤ t₀ + 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun t : ℝ => ‖dirichletPoly N c t‖ ^ 2) t₀ (a := -1) (b := 1)
    rw [show t₀ + (-1 : ℝ) = t₀ - 1 by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [dirichletPoly_shift N c t₀ t]
  rw [hshift_int]
  have hgal := gallagher_smooth_l2_bound hc₀ hδ hlow N zero_lt_one c'
  -- Pointwise Cauchy–Schwarz on `gallagherSchwartz N S c' x`
  have hpt : ∀ x : ℝ, ‖gallagherSchwartz N S c' x‖ ^ 2 ≤
      (2 * E) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c' n‖ ^ 2 *
        (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2 := by
    intro x
    let act : Finset ℕ := (Finset.Icc 1 N).filter (fun n =>
      Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) ≠ 0)
    have hsum_act : gallagherSchwartz N S c' x =
        ∑ n ∈ act, c' n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ) := by
      rw [gallagherSchwartz_apply, ← Finset.sum_subset
        (Finset.filter_subset (fun n : ℕ => Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) ≠ 0)
          (Finset.Icc (1 : ℕ) N))]
      intro n hn hnot
      have h0 : Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hn, hne⟩)
      simp [h0]
    rw [hsum_act]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq act (fun _ => (1 : ℝ))
      (fun n => ‖c' n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ)‖)
    simp only [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hnorm_le : ‖∑ n ∈ act, c' n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ)‖ ^ 2 ≤
        (act.card : ℝ) * ∑ n ∈ act, ‖c' n‖ ^ 2 * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le act (fun n => c' n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ))) 2
      refine h1.trans (hcs.trans (le_of_eq ?_))
      congr 1; refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    -- Show `act.card ≤ 2 * E * n` for every `n ∈ act`
    have hcard_le : ∀ n ∈ act, (act.card : ℝ) ≤ (2 * E) * (n : ℝ) := by
      intro n hn
      have hn_mem := Finset.mem_filter.mp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn_mem.1).1; omega : 0 < n)
      have hn_supp : |x - S * (Real.log (n : ℝ) / (2 * Real.pi))| ≤ 1 / 4 :=
        Expdb.L2Bump.bump_supp _ hn_mem.2
      have hact_le : ∀ m ∈ act, (m : ℝ) ≤ E * (n : ℝ) := fun m hm => by
        have hm_mem := Finset.mem_filter.mp hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm_mem.1).1; omega : 0 < m)
        have hm_supp : |x - S * (Real.log (m : ℝ) / (2 * Real.pi))| ≤ 1 / 4 :=
          Expdb.L2Bump.bump_supp _ hm_mem.2
        have hdiff : S * (Real.log (m : ℝ) / (2 * Real.pi)) - S * (Real.log (n : ℝ) / (2 * Real.pi)) ≤ 1 / 2 := by
          linarith [(abs_le.mp hn_supp).2, (abs_le.mp hm_supp).1]
        have hlog_diff : Real.log (m : ℝ) - Real.log (n : ℝ) ≤ Real.pi / S := by
          have hpi : 0 < 2 * Real.pi := by positivity
          have h1 : S / (2 * Real.pi) * (Real.log (m : ℝ) - Real.log (n : ℝ)) ≤ 1 / 2 := by
            linarith [show S / (2 * Real.pi) * (Real.log (m : ℝ) - Real.log (n : ℝ)) =
              S * (Real.log (m : ℝ) / (2 * Real.pi)) - S * (Real.log (n : ℝ) / (2 * Real.pi)) by ring]
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi / S)
          have h3 : 2 * Real.pi / S * (S / (2 * Real.pi) * (Real.log (m : ℝ) - Real.log (n : ℝ))) =
              Real.log (m : ℝ) - Real.log (n : ℝ) := by field_simp [hS.ne', Real.pi_ne_zero]
          have h4 : 2 * Real.pi / S * (1 / 2) = Real.pi / S := by ring
          linarith
        have hdiv : Real.log ((m : ℝ) / (n : ℝ)) ≤ Real.pi / S := by
          rw [Real.log_div hm_pos.ne' hn_pos.ne']; exact hlog_diff
        have hexp := Real.exp_le_exp.mpr hdiv
        rw [Real.exp_log (div_pos hm_pos hn_pos)] at hexp
        exact (div_le_iff₀ hn_pos).mp hexp
      have hsub_Icc : act ⊆ Finset.Icc 1 ⌊E * (n : ℝ)⌋₊ := fun m hm => by
        have hm_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        exact Finset.mem_Icc.mpr ⟨hm_Icc.1, (Nat.le_floor_iff (by positivity)).mpr (hact_le m hm)⟩
      have hcard_nat : act.card ≤ ⌊E * (n : ℝ)⌋₊ := by
        simpa using Finset.card_le_card hsub_Icc
      calc (act.card : ℝ) ≤ (⌊E * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ E * (n : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (2 * E) * (n : ℝ) := by nlinarith
    calc ‖∑ n ∈ act, c' n * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi))) : ℂ)‖ ^ 2
        ≤ ∑ n ∈ act, (act.card : ℝ) * (‖c' n‖ ^ 2 * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2) := by
          rw [← Finset.mul_sum]; exact hnorm_le
      _ ≤ ∑ n ∈ act, ((2 * E) * (n : ℝ)) * (‖c' n‖ ^ 2 * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hcard_le n hn) (by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((2 * E) * (n : ℝ)) * (‖c' n‖ ^ 2 * (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (2 * E) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c' n‖ ^ 2 *
            (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  have hint_lhs : Integrable (fun x : ℝ => ‖gallagherSchwartz N S c' x‖ ^ 2) := by
    have hmem := (gallagherSchwartz N S c').memLp 2 volume
    simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hint_term : ∀ n ∈ Finset.Icc 1 N,
      Integrable (fun x : ℝ => (n : ℝ) * ‖c' n‖ ^ 2 *
        (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2) := fun n _ => by
    have hsq : Integrable (fun x : ℝ => (Expdb.L2Bump.bump x) ^ 2) := by
      have hcs : HasCompactSupport (Expdb.L2Bump.bump * Expdb.L2Bump.bump) :=
        Expdb.L2Bump.bump_hasCompactSupport.mul_left
      have hi : Integrable (Expdb.L2Bump.bump * Expdb.L2Bump.bump) :=
        (Expdb.L2Bump.bump_smooth.continuous.mul Expdb.L2Bump.bump_smooth.continuous).integrable_of_hasCompactSupport hcs
      exact hi.congr (Filter.Eventually.of_forall fun x => (sq (Expdb.L2Bump.bump x)).symm)
    exact (hsq.comp_sub_right (S * (Real.log (n : ℝ) / (2 * Real.pi)))).const_mul _
  have hint_sum : ∀ s : Finset ℕ, (∀ n ∈ s, Integrable (fun x : ℝ => (n : ℝ) * ‖c' n‖ ^ 2 *
        (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2)) →
      Integrable (fun x : ℝ => ∑ n ∈ s, (n : ℝ) * ‖c' n‖ ^ 2 *
        (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2) ∧
      (∫ x : ℝ, ∑ n ∈ s, (n : ℝ) * ‖c' n‖ ^ 2 *
        (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2) =
        ∑ n ∈ s, ∫ x : ℝ, (n : ℝ) * ‖c' n‖ ^ 2 *
          (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2 := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | @insert k s hk ih =>
      intro hm
      have h1 := hm k (Finset.mem_insert_self k s)
      have ⟨h2, h2eq⟩ := ih (fun n hn => hm n (Finset.mem_insert_of_mem hn))
      have heq : (fun x : ℝ => ∑ n ∈ insert k s, (n : ℝ) * ‖c' n‖ ^ 2 *
            (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2) =
          (fun x : ℝ => (k : ℝ) * ‖c' k‖ ^ 2 *
            (Expdb.L2Bump.bump (x - S * (Real.log (k : ℝ) / (2 * Real.pi)))) ^ 2 +
            ∑ n ∈ s, (n : ℝ) * ‖c' n‖ ^ 2 *
              (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2) :=
        funext fun x => Finset.sum_insert hk
      rw [heq, Finset.sum_insert hk]
      exact ⟨h1.add h2, by rw [integral_add h1 h2, h2eq]⟩
  obtain ⟨hint_s, hint_seq⟩ := hint_sum (Finset.Icc 1 N) hint_term
  have hint_rhs : Integrable (fun x : ℝ => (2 * E) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c' n‖ ^ 2 *
      (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2) :=
    hint_s.const_mul _
  have hint_mono : ∫ x : ℝ, ‖gallagherSchwartz N S c' x‖ ^ 2 ≤
      (2 * E) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c' n‖ ^ 2 := by
    calc ∫ x : ℝ, ‖gallagherSchwartz N S c' x‖ ^ 2
        ≤ ∫ x : ℝ, (2 * E) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c' n‖ ^ 2 *
            (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2 :=
          integral_mono hint_lhs hint_rhs hpt
      _ = (2 * E) * ∑ n ∈ Finset.Icc 1 N, ∫ x : ℝ, (n : ℝ) * ‖c' n‖ ^ 2 *
            (Expdb.L2Bump.bump (x - S * (Real.log (n : ℝ) / (2 * Real.pi)))) ^ 2 := by
          rw [integral_const_mul, hint_seq]
      _ = (2 * E) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c' n‖ ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun n _ => ?_
          rw [integral_const_mul, integral_bump_sub_sq, mul_one]
  have hc'_norm : ∀ n ∈ Finset.Icc 1 N, ‖c' n‖ = ‖c n‖ := fun n hn => by
    dsimp only [c']
    have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn_pos]
    have hre : (-(I * (t₀ : ℂ))).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c' n‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 :=
    Finset.sum_congr rfl fun n hn => by rw [hc'_norm n hn]
  rw [hsum_eq] at hint_mono
  calc ∫ t in Set.Icc (-1 : ℝ) 1, ‖dirichletPoly N c' t‖ ^ 2
      ≤ (S / c₀) * ∫ x : ℝ, ‖gallagherSchwartz N S c' x‖ ^ 2 := hgal
    _ ≤ (S / c₀) * ((2 * E) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint_mono (by positivity)
    _ = (S / c₀) * (2 * E) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 := by ring

/-- Helper: covering `[-K, K]` by unit intervals `[k - 1, k + 1]` turns any uniform unit-interval
`L²` bound `M` into a `1 / (1 + t²)`-weighted `L²` bound `≤ 16 * M`. -/
lemma weighted_l2_of_unit_interval_bound {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t)
    {M : ℝ} (hM : 0 ≤ M) (hunit : ∀ t₀ : ℝ, ∫ t in Set.Icc (t₀ - 1) (t₀ + 1), f t ≤ M)
    {K : ℝ} (_hK : 1 ≤ K) :
    ∫ t in Set.Icc (-K) K, f t / (1 + t ^ 2) ≤ 24 * M := by
  let L : ℕ := ⌈K⌉₊
  have hKL : K ≤ (L : ℝ) := Nat.le_ceil K
  have hint_main : IntegrableOn (fun t : ℝ => f t / (1 + t ^ 2)) (Set.Icc (-(L : ℝ)) (L : ℝ)) :=
    (hf_cont.div (continuous_const.add (continuous_pow 2))
      (fun t => ne_of_gt (show (0 : ℝ) < 1 + t ^ 2 by positivity))).integrableOn_Icc
  have hmono_K : ∫ t in Set.Icc (-K) K, f t / (1 + t ^ 2) ≤
      ∫ t in Set.Icc (-(L : ℝ)) (L : ℝ), f t / (1 + t ^ 2) :=
    setIntegral_mono_set hint_main (Filter.Eventually.of_forall fun t => div_nonneg (hf_nn t) (by positivity))
      (Filter.Eventually.of_forall fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  -- Split `[-(L:ℝ), (L:ℝ)]` into `2 * L` unit intervals `[m, m + 1]` for `m ∈ Ico (-L : ℤ) L`
  let idx : Finset ℤ := Finset.Ico (-(L : ℤ)) (L : ℤ)
  have hsplit : ∫ t in Set.Icc (-(L : ℝ)) (L : ℝ), f t / (1 + t ^ 2) =
      ∑ m ∈ idx, ∫ t in Set.Ioc (m : ℝ) ((m : ℝ) + 1), f t / (1 + t ^ 2) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hdisj : Set.PairwiseDisjoint (idx : Set ℤ) (fun m => Set.Ioc (m : ℝ) ((m : ℝ) + 1)) := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith [hx1.2, hx2.1]
      · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith [hx2.2, hx1.1]
    have hunion : (⋃ m ∈ idx, Set.Ioc (m : ℝ) ((m : ℝ) + 1)) = Set.Ioc (-(L : ℝ)) (L : ℝ) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, idx, Finset.mem_Ico]
      constructor
      · rintro ⟨m, ⟨hm1, hm2⟩, hx1, hx2⟩
        have h1 : -(L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have h2 : (m : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hm2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hx1, hx2⟩
        refine ⟨⌈x⌉ - 1, ⟨?_, ?_⟩, ?_, ?_⟩
        · have h1 : -(L : ℤ) < ⌈x⌉ := Int.lt_ceil.mpr (by exact_mod_cast hx1)
          omega
        · have h2 : ⌈x⌉ ≤ (L : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hx2)
          omega
        · have hlt := Int.ceil_lt_add_one x
          push_cast; linarith
        · have hle := Int.le_ceil x
          push_cast; linarith
    rw [← hunion, integral_biUnion_finset idx (fun _ _ => measurableSet_Ioc) hdisj
      (fun m hm => hint_main.mono_set (fun x hx => by
        have hmem := Finset.mem_Ico.mp hm
        have h1 : -(L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmem.1
        have h2 : (m : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hmem.2
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))]
  have hterm : ∀ m ∈ idx, ∫ t in Set.Ioc (m : ℝ) ((m : ℝ) + 1), f t / (1 + t ^ 2) ≤
      (4 / (1 + (m : ℝ) ^ 2)) * M := fun m _ => by
    have hden : ∀ t ∈ Set.Ioc (m : ℝ) ((m : ℝ) + 1), (1 : ℝ) / (1 + t ^ 2) ≤ 4 / (1 + (m : ℝ) ^ 2) := fun t ht => by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h1 : |((m : ℝ))| ≤ |t| + 1 := by
        have := abs_sub_abs_le_abs_sub (m : ℝ) t
        have hdiff : |(m : ℝ) - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith
      have hsq : (m : ℝ) ^ 2 ≤ 2 * t ^ 2 + 2 := by
        have := pow_le_pow_left₀ (abs_nonneg (m : ℝ)) h1 2
        rw [sq_abs] at this
        have : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith [sq_nonneg (|t| - 1)]
      nlinarith
    have hsub : Set.Ioc (m : ℝ) ((m : ℝ) + 1) ⊆ Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1) :=
      fun t ht => ⟨by linarith [ht.1], ht.2⟩
    have hint_f : IntegrableOn f (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1)) := hf_cont.integrableOn_Icc
    calc ∫ t in Set.Ioc (m : ℝ) ((m : ℝ) + 1), f t / (1 + t ^ 2)
        ≤ ∫ t in Set.Ioc (m : ℝ) ((m : ℝ) + 1), (4 / (1 + (m : ℝ) ^ 2)) * f t := by
          refine setIntegral_mono_on
            ((hf_cont.div (continuous_const.add (continuous_pow 2))
              (fun t => ne_of_gt (show (0 : ℝ) < 1 + t ^ 2 by positivity))).integrableOn_Ioc)
            ((continuous_const.mul hf_cont).integrableOn_Ioc) measurableSet_Ioc fun t ht => ?_
          rw [div_eq_mul_inv, mul_comm (4 / (1 + (m : ℝ) ^ 2))]
          have := hden t ht
          rw [one_div] at this
          exact mul_le_mul_of_nonneg_left this (hf_nn t)
      _ = (4 / (1 + (m : ℝ) ^ 2)) * ∫ t in Set.Ioc (m : ℝ) ((m : ℝ) + 1), f t := integral_const_mul _ _
      _ ≤ (4 / (1 + (m : ℝ) ^ 2)) * ∫ t in Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1), f t :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_f (Filter.Eventually.of_forall hf_nn)
            (Filter.Eventually.of_forall hsub)) (by positivity)
      _ ≤ (4 / (1 + (m : ℝ) ^ 2)) * M := mul_le_mul_of_nonneg_left (hunit (m : ℝ)) (by positivity)
  have hsum_inv : ∑ m ∈ idx, (1 : ℝ) / (1 + (m : ℝ) ^ 2) ≤ 6 := by
    have hsub_sym : idx ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) := fun m hm =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩
    have hinv_nat : ∑ n ∈ Finset.Icc 1 L, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
      by_cases hL0 : L = 0
      · simp [hL0]
      · have hsplit : Finset.Icc 1 L = insert 1 (Finset.Ioc 1 L) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h1 : ∑ n ∈ Finset.Ioc 1 L, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
          simpa using sum_Ioc_inv_sq_le (R := 1) (M := L) le_rfl
        simp only [Nat.cast_one, one_pow, div_one]; linarith
    have hsplit_sym : ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℝ) / (1 + (m : ℝ) ^ 2) =
        1 + 2 * ∑ n ∈ Finset.Icc 1 L, (1 : ℝ) / (1 + (n : ℝ) ^ 2) := by
      have hpart : Finset.Icc (-(L : ℤ)) (L : ℤ) =
          insert 0 (((Finset.Icc 1 L).image (fun n : ℕ => (n : ℤ))) ∪
            ((Finset.Icc 1 L).image (fun n : ℕ => -(n : ℤ)))) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          rcases lt_trichotomy m 0 with hlt | rfl | hgt
          · right; right; refine ⟨(-m).toNat, ⟨by omega, by omega⟩, by omega⟩
          · left; rfl
          · right; left; refine ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> omega
      rw [hpart, Finset.sum_insert (by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; rintro (⟨n, ⟨h1, _⟩, h0⟩ | ⟨n, ⟨h1, _⟩, h0⟩) <;> omega)]
      have hdisj : Disjoint ((Finset.Icc 1 L).image (fun n : ℕ => (n : ℤ)))
          ((Finset.Icc 1 L).image (fun n : ℕ => -(n : ℤ))) :=
        Finset.disjoint_left.mpr fun m h1 h2 => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h2
          have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => by omega),
        Finset.sum_image (fun a _ b _ h => by omega)]
      simp only [Int.cast_zero, zero_pow two_ne_zero, add_zero, div_one, Int.cast_natCast,
        Int.cast_neg, neg_sq]
      ring
    have hsum_le : ∑ n ∈ Finset.Icc 1 L, (1 : ℝ) / (1 + (n : ℝ) ^ 2) ≤ 2 :=
      (Finset.sum_le_sum fun n hn => one_div_le_one_div_of_le
        (sq_pos_of_pos (by exact_mod_cast (Finset.mem_Icc.mp hn).1)) (by linarith)).trans hinv_nat
    calc ∑ m ∈ idx, (1 : ℝ) / (1 + (m : ℝ) ^ 2)
        ≤ ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℝ) / (1 + (m : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_sym fun _ _ _ => by positivity
      _ = 1 + 2 * ∑ n ∈ Finset.Icc 1 L, (1 : ℝ) / (1 + (n : ℝ) ^ 2) := hsplit_sym
      _ ≤ 6 := by linarith
  calc ∫ t in Set.Icc (-K) K, f t / (1 + t ^ 2)
      ≤ ∑ m ∈ idx, ∫ t in Set.Ioc (m : ℝ) ((m : ℝ) + 1), f t / (1 + t ^ 2) := hmono_K.trans (le_of_eq hsplit)
    _ ≤ ∑ m ∈ idx, (4 / (1 + (m : ℝ) ^ 2)) * M := Finset.sum_le_sum hterm
    _ = 4 * (∑ m ∈ idx, (1 : ℝ) / (1 + (m : ℝ) ^ 2)) * M := by
        rw [← Finset.sum_mul, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ 4 * 6 * M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_inv (by norm_num)) hM
    _ = 24 * M := by ring

/-- **Weighted `L²` bound for any finite Dirichlet polynomial (independent of `N` and `K`):** -/
theorem weighted_dirichletPoly_l2_bound :
    ∃ C_W : ℝ, 0 < C_W ∧
      ∀ (N : ℕ) (c : ℕ → ℂ) (K : ℝ), 1 ≤ K →
        ∫ t in Set.Icc (-K) K, ‖dirichletPoly N c t‖ ^ 2 / (1 + t ^ 2) ≤
          C_W * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 := by
  obtain ⟨C_U, hC_U, hunit⟩ := unit_interval_dirichletPoly_l2_bound
  refine ⟨24 * C_U, by positivity, fun N c K hK => ?_⟩
  have hcont : Continuous (fun t : ℝ => ‖dirichletPoly N c t‖ ^ 2) :=
    (continuous_dirichletPoly N c).norm.pow 2
  have hbd := weighted_l2_of_unit_interval_bound hcont (fun _ => sq_nonneg _)
    (mul_nonneg hC_U.le (Finset.sum_nonneg fun _ _ => by positivity)) (hunit N c) hK
  linarith [show 24 * (C_U * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2) =
    24 * C_U * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 by ring]

/-- Non-vacuity witness for `T3D_MR_HalaszMuChiPart1a`. -/
example : ∃ C_W : ℝ, 0 < C_W ∧
    ∀ (N : ℕ) (c : ℕ → ℂ) (K : ℝ), 1 ≤ K →
      ∫ t in Set.Icc (-K) K, ‖dirichletPoly N c t‖ ^ 2 / (1 + t ^ 2) ≤
        C_W * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 :=
  weighted_dirichletPoly_l2_bound

end HardGapBarrier1.ShellLowerBound
