/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P1_DefsAndTheta
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Pure-Mathlib Formalization — Part 3A: Sharp-Cutoff Kernel `psiSharp` & Möbius Inverse

Proves (100% pure-Mathlib, zero `sorry`, zero unformalized analytic assumptions):
1. Entire sharp-cutoff kernel
   `psiSharp X₁ X₂ t s = ∫ x in log X₁..log X₂, exp ((s - 1/2 - i t) x)`,
   with `psiSharp_eq_div`, `norm_psiSharp_le_div`, `norm_psiSharp_le_length`, `differentiable_psiSharp`.
2. Möbius Dirichlet inverse `(riemannZeta s)⁻¹ = ∑' n, μ(n) n^{-s}` for `1 < s.re`,
   and `norm_inv_riemannZeta_le_five` (`‖(riemannZeta s)⁻¹‖ ≤ 5` for `5/4 ≤ s.re`).
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators ArithmeticFunction Topology
open Real Complex MeasureTheory Set Filter

noncomputable section

/-! ## 1. Entire Sharp-Cutoff Kernel `psiSharp` -/

/-- Entire sharp-cutoff Mellin/Perron kernel
`Ψ_{X₁, X₂, t}(s) = ∫_{log X₁}^{log X₂} exp ((s - 1/2 - i t) x) dx`. -/
def psiSharp (X₁ X₂ t : ℝ) (s : ℂ) : ℂ :=
  ∫ x in (Real.log X₁)..(Real.log X₂),
    Complex.exp ((s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ))

lemma psiSharp_eq_div {X₁ X₂ t : ℝ} (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) {s : ℂ}
    (hw : s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I ≠ 0) :
    psiSharp X₁ X₂ t s =
      ((X₂ : ℂ) ^ (s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) -
       (X₁ : ℂ) ^ (s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I)) /
        (s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) := by
  unfold psiSharp
  rw [integral_exp_mul_complex hw]
  have hcpow : ∀ {X : ℝ}, 0 < X →
      Complex.exp ((s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (Real.log X : ℂ)) =
        (X : ℂ) ^ (s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) := fun {X} hX => by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
        ← Complex.ofReal_log hX.le, mul_comm]
  rw [hcpow hX₂, hcpow hX₁]

lemma norm_psiSharp_le_div {X₁ X₂ t : ℝ} (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) {s : ℂ} (hne : s.im ≠ t) :
    ‖psiSharp X₁ X₂ t s‖ ≤ (X₂ ^ (s.re - 1 / 2) + X₁ ^ (s.re - 1 / 2)) / |s.im - t| := by
  set w : ℂ := s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I
  have hw_im : w.im = s.im - t := by simp [w]
  have hw_re : w.re = s.re - 1 / 2 := by simp [w]
  have hw_ne : w ≠ 0 := by intro h; apply hne; have := congrArg Complex.im h; simp [w] at this; linarith
  rw [psiSharp_eq_div hX₁ hX₂ hw_ne, norm_div]
  have hnum : ‖(X₂ : ℂ) ^ w - (X₁ : ℂ) ^ w‖ ≤ X₂ ^ (s.re - 1 / 2) + X₁ ^ (s.re - 1 / 2) := by
    calc ‖(X₂ : ℂ) ^ w - (X₁ : ℂ) ^ w‖
        ≤ ‖(X₂ : ℂ) ^ w‖ + ‖(X₁ : ℂ) ^ w‖ := norm_sub_le _ _
      _ = X₂ ^ w.re + X₁ ^ w.re := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hX₂, Complex.norm_cpow_eq_rpow_re_of_pos hX₁]
      _ = X₂ ^ (s.re - 1 / 2) + X₁ ^ (s.re - 1 / 2) := by rw [hw_re]
  have hden : |s.im - t| ≤ ‖w‖ := by rw [← hw_im]; exact Complex.abs_im_le_norm w
  exact div_le_div₀ (by positivity) hnum (abs_pos.mpr (sub_ne_zero.mpr hne)) hden

lemma norm_psiSharp_le_length {X₁ X₂ t : ℝ} (hX₁ : 0 < X₁) (h12 : X₁ ≤ X₂) (s : ℂ) :
    ‖psiSharp X₁ X₂ t s‖ ≤ max (X₁ ^ (s.re - 1 / 2)) (X₂ ^ (s.re - 1 / 2)) * Real.log (X₂ / X₁) := by
  have hlog_le : Real.log X₁ ≤ Real.log X₂ := Real.log_le_log hX₁ h12
  unfold psiSharp
  calc ‖∫ x in (Real.log X₁)..(Real.log X₂),
        Complex.exp ((s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ))‖
      ≤ max (X₁ ^ (s.re - 1 / 2)) (X₂ ^ (s.re - 1 / 2)) * |Real.log X₂ - Real.log X₁| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [Set.uIoc_of_le hlog_le] at hx
        rw [Complex.norm_exp]
        have hre : ((s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)).re = (s.re - 1 / 2) * x := by
          simp
        rw [hre]
        by_cases hs : 0 ≤ s.re - 1 / 2
        · calc Real.exp ((s.re - 1 / 2) * x)
              ≤ Real.exp ((s.re - 1 / 2) * Real.log X₂) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hs)
            _ = X₂ ^ (s.re - 1 / 2) := by rw [Real.rpow_def_of_pos (lt_of_lt_of_le hX₁ h12)]; ring_nf
            _ ≤ max _ _ := le_max_right _ _
        · push Not at hs
          calc Real.exp ((s.re - 1 / 2) * x)
              ≤ Real.exp ((s.re - 1 / 2) * Real.log X₁) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1.le hs.le)
            _ = X₁ ^ (s.re - 1 / 2) := by rw [Real.rpow_def_of_pos hX₁]; ring_nf
            _ ≤ max _ _ := le_max_left _ _
    _ = max (X₁ ^ (s.re - 1 / 2)) (X₂ ^ (s.re - 1 / 2)) * Real.log (X₂ / X₁) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hlog_le), Real.log_div (lt_of_lt_of_le hX₁ h12).ne' hX₁.ne']

/-- `psiSharp X₁ X₂ t` is entire in `s : ℂ`. -/
lemma differentiable_psiSharp (X₁ X₂ t : ℝ) : Differentiable ℂ (psiSharp X₁ X₂ t) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s x => Complex.exp ((s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s x => (x : ℂ) * F s x
  set M : ℝ := max |Real.log X₁| |Real.log X₂|
  set B : ℝ := M * Real.exp ((|s₀.re - 1 / 2| + 1) * M)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (a := Real.log X₁) (b := Real.log X₂)
    (F := F) (F' := F') (x₀ := s₀) (s := Metric.ball s₀ 1)
    (bound := fun _ => B)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s =>
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
    ((Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x hx s hs => by
      have hxM : |x| ≤ M := by
        have hxI : x ∈ Set.uIcc (Real.log X₁) (Real.log X₂) := Set.uIoc_subset_uIcc hx
        rw [Set.mem_uIcc] at hxI
        rcases hxI with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log X₁), le_max_left |Real.log X₁| |Real.log X₂|],
                            by linarith [le_abs_self (Real.log X₂), le_max_right |Real.log X₁| |Real.log X₂|]⟩
        · exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log X₂), le_max_right |Real.log X₁| |Real.log X₂|],
                            by linarith [le_abs_self (Real.log X₁), le_max_left |Real.log X₁| |Real.log X₂|]⟩
      have hsre : |s.re - 1 / 2| ≤ |s₀.re - 1 / 2| + 1 := by
        have hd : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre := (Complex.abs_re_le_norm (s - s₀)).trans hd.le
        simp only [Complex.sub_re] at hre
        have htri := abs_add_le (s.re - s₀.re) (s₀.re - 1 / 2)
        rw [show (s.re - s₀.re) + (s₀.re - 1 / 2) = s.re - 1 / 2 by ring] at htri
        linarith
      dsimp only [F', F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre_eq : ((s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)).re = (s.re - 1 / 2) * x := by
        simp
      rw [hre_eq]
      have hprod : (s.re - 1 / 2) * x ≤ (|s₀.re - 1 / 2| + 1) * M := by
        calc (s.re - 1 / 2) * x ≤ |(s.re - 1 / 2) * x| := le_abs_self _
          _ = |s.re - 1 / 2| * |x| := abs_mul _ _
          _ ≤ (|s₀.re - 1 / 2| + 1) * M := mul_le_mul hsre hxM (abs_nonneg _) (by positivity)
      exact mul_le_mul hxM (Real.exp_le_exp.mpr hprod) (Real.exp_pos _).le (le_trans (abs_nonneg _) hxM))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ s _ => by
      dsimp only [F', F]
      have h1 : HasDerivAt (fun z : ℂ => (z - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)) (x : ℂ) s := by
        simpa using (((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).sub_const ((t : ℂ) * Complex.I)).mul_const (x : ℂ)
      exact ((Complex.hasDerivAt_exp _).comp s h1).congr_deriv (mul_comm _ _))
  exact hmain.2.differentiableAt

/-! ## 2. Möbius Dirichlet Series for `(riemannZeta s)⁻¹` on `Re s > 1` -/

lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

lemma summable_nat_rpow_inv_five_fourths :
    Summable (fun n : ℕ => ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
  Real.summable_nat_rpow_inv.mpr (by norm_num)

lemma tsum_nat_rpow_inv_five_fourths_le_five :
    ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ ≤ 5 := by
  have hsum := summable_nat_rpow_inv_five_fourths
  refine hsum.tsum_le_of_sum_range_le fun N => ?_
  rcases N with _ | _ | k
  · simp
  · simp [Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
  · have h1 : Finset.range (k + 2) = {0, 1} ∪ Finset.Ico 2 (k + 2) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico]; omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (k + 2)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2; omega
    rw [h1, Finset.sum_union hdisj]
    have h01 : ∑ x ∈ ({0, 1} : Finset ℕ), ((x : ℝ) ^ (5 / 4 : ℝ))⁻¹ = 1 := by
      simp [Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    rw [h01]
    set N : ℕ := k + 2
    have hanti : AntitoneOn (fun x : ℝ => (x ^ (5 / 4 : ℝ))⁻¹) (Set.Icc (1 : ℝ) (N : ℝ)) := by
      intro x hx y hy hxy
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [hx.1]) _)
        (Real.rpow_le_rpow (by linarith [hx.1]) hxy (by norm_num))
    have hcomp : ∑ n ∈ Finset.Ico 2 N, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ ≤
        ∫ x in (1 : ℝ)..(N : ℝ), (x ^ (5 / 4 : ℝ))⁻¹ := by
      have hsub := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => (x ^ (5 / 4 : ℝ))⁻¹)
        (a := 1) (b := N) (by omega) (by simpa using hanti)
      have hshift : ∑ j ∈ Finset.Ico 1 N, (((j + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹ =
          ∑ n ∈ Finset.Ico 2 (N + 1), ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
        rw [Finset.sum_Ico_add' (f := fun n : ℕ => ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) 1 N 1]
      have hle : ∑ n ∈ Finset.Ico 2 N, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ ≤
          ∑ n ∈ Finset.Ico 2 (N + 1), ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ N))
          (fun _ _ _ => by positivity)
      exact hle.trans (hshift ▸ hsub)
    have hint : ∫ x in (1 : ℝ)..(N : ℝ), (x ^ (5 / 4 : ℝ))⁻¹ ≤ 4 := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hcon : ∫ x in (1 : ℝ)..(N : ℝ), (x ^ (5 / 4 : ℝ))⁻¹ =
          ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-(5 / 4 : ℝ)) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [Set.uIcc_of_le h1N] at hx
          exact (Real.rpow_neg (by linarith [hx.1] : (0 : ℝ) ≤ x) (5 / 4 : ℝ)).symm
      have hnot0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (N : ℝ) := fun h => by
        rw [Set.uIcc_of_le h1N] at h; linarith [h.1]
      rw [hcon, integral_rpow (Or.inr ⟨by norm_num, hnot0⟩), Real.one_rpow]
      have hN_nn : 0 ≤ (N : ℝ) ^ (-(5 / 4 : ℝ) + 1) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hdiv : ((N : ℝ) ^ (-(5 / 4 : ℝ) + 1) - 1) / (-(5 / 4 : ℝ) + 1) =
          4 - 4 * (N : ℝ) ^ (-(5 / 4 : ℝ) + 1) := by ring
      rw [hdiv]; linarith
    linarith

lemma summable_moebius_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)) := by
  refine Summable.of_norm_bounded (Real.summable_nat_rpow_inv.mpr hs) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : s.re ≠ 0)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp only [Complex.neg_re, Real.rpow_neg hn_pos.le]
  exact mul_le_of_le_one_left (by positivity) (norm_moebius_le_one n)

/-- Exact Möbius inversion Dirichlet series `(riemannZeta s)⁻¹ = ∑' n, μ(n) n^{-s}` for `Re s > 1`. -/
theorem inv_riemannZeta_eq_tsum_moebius {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = ∑' n : ℕ, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s) := by
  apply inv_eq_of_mul_eq_one_left
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  have hf : Summable (fun a : ℕ => ‖(ArithmeticFunction.moebius a : ℂ) * (a : ℂ) ^ (-s)‖) :=
    (summable_moebius_cpow hs).norm
  have hg : Summable (fun b : ℕ => ‖(1 : ℂ) / (b : ℂ) ^ s‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
      (Real.summable_nat_rpow_inv.mpr hs)
    rcases eq_or_ne b 0 with rfl | hb
    · simp [Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this; linarith),
            Real.zero_rpow (by linarith : s.re ≠ 0)]
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hb), one_div]
  have hprod := tsum_mul_tsum_of_summable_norm hf hg
  rw [hprod]
  have hsum_pair : Summable (fun p : ℕ × ℕ =>
      (ArithmeticFunction.moebius p.1 : ℂ) * (p.1 : ℂ) ^ (-s) * (1 / (p.2 : ℂ) ^ s)) :=
    Summable.of_norm ((hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun p => by
      simp)
  rw [← (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)).tsum_eq
    (f := fun p : ℕ × ℕ => (ArithmeticFunction.moebius p.1 : ℂ) * (p.1 : ℂ) ^ (-s) * (1 / (p.2 : ℂ) ^ s))]
  have hsum_sig : Summable (fun c : (n : ℕ) × {p : ℕ × ℕ // p.1 * p.2 = n} =>
      (ArithmeticFunction.moebius c.2.1.1 : ℂ) * (c.2.1.1 : ℂ) ^ (-s) * (1 / (c.2.1.2 : ℂ) ^ s)) :=
    hsum_pair.comp_injective (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)).injective
  have hrew_sig : (∑' c : (n : ℕ) × {p : ℕ × ℕ // p.1 * p.2 = n},
      (ArithmeticFunction.moebius c.2.1.1 : ℂ) * (c.2.1.1 : ℂ) ^ (-s) * (1 / (c.2.1.2 : ℂ) ^ s)) =
      ∑' n : ℕ, ∑' x : {p : ℕ × ℕ // p.1 * p.2 = n},
        (ArithmeticFunction.moebius x.1.1 : ℂ) * (x.1.1 : ℂ) ^ (-s) * (1 / (x.1.2 : ℂ) ^ s) :=
    Summable.tsum_sigma' (fun n => hsum_sig.comp_injective (sigma_mk_injective (i := n))) hsum_sig
  change (∑' c : (n : ℕ) × {p : ℕ × ℕ // p.1 * p.2 = n},
      (ArithmeticFunction.moebius c.2.1.1 : ℂ) * (c.2.1.1 : ℂ) ^ (-s) * (1 / (c.2.1.2 : ℂ) ^ s)) = 1
  rw [hrew_sig]
  rw [tsum_eq_single (1 : ℕ)]
  · have hfib : ∀ x : {p : ℕ × ℕ // p.1 * p.2 = 1}, x = ⟨(1, 1), rfl⟩ := by
      rintro ⟨⟨a, b⟩, hab⟩
      obtain ⟨rfl, rfl⟩ := mul_eq_one.mp hab
      rfl
    rw [tsum_eq_single ⟨(1, 1), rfl⟩ (fun x hx => absurd (hfib x) hx)]
    simp
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · have hzero : (fun x : {p : ℕ × ℕ // p.1 * p.2 = 0} =>
          (ArithmeticFunction.moebius x.1.1 : ℂ) * (x.1.1 : ℂ) ^ (-s) * (1 / (x.1.2 : ℂ) ^ s)) =
          fun _ => 0 := by
        funext ⟨⟨a, b⟩, hab⟩
        rcases Nat.mul_eq_zero.mp hab with rfl | rfl
        · simp
        · simp [Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this; linarith)]
      rw [hzero]; exact tsum_zero
    · let emb : {p // p ∈ n.divisorsAntidiagonal} ↪ {p : ℕ × ℕ // p.1 * p.2 = n} :=
        ⟨fun x => ⟨x.1, (Nat.mem_divisorsAntidiagonal.mp x.2).1⟩,
         fun _ _ h => Subtype.ext (congrArg (fun z : {p : ℕ × ℕ // p.1 * p.2 = n} => z.1) h)⟩
      rw [tsum_eq_sum (s := n.divisorsAntidiagonal.attach.map emb) fun x hx => ?_]
      · rw [Finset.sum_map]
        have hterm : ∀ x ∈ n.divisorsAntidiagonal.attach,
            (ArithmeticFunction.moebius (emb x).1.1 : ℂ) * ((emb x).1.1 : ℂ) ^ (-s) * (1 / ((emb x).1.2 : ℂ) ^ s) =
            (ArithmeticFunction.moebius x.1.1 : ℂ) * (n : ℂ) ^ (-s) := fun x _ => by
          obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp x.2
          have hcp : (n : ℂ) ^ (-s) = (x.1.1 : ℂ) ^ (-s) * (x.1.2 : ℂ) ^ (-s) := by
            have hn_eq : (n : ℂ) = ((x.1.1 : ℝ) : ℂ) * ((x.1.2 : ℝ) : ℂ) := by
              calc (n : ℂ) = ((x.1.1 * x.1.2 : ℕ) : ℂ) := by exact_mod_cast hmul.symm
                _ = ((x.1.1 : ℝ) : ℂ) * ((x.1.2 : ℝ) : ℂ) := by simp [Nat.cast_mul]
            rw [hn_eq, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            simp
          change (ArithmeticFunction.moebius x.1.1 : ℂ) * (x.1.1 : ℂ) ^ (-s) * (1 / (x.1.2 : ℂ) ^ s) = _
          rw [hcp, Complex.cpow_neg (x.1.2 : ℂ) s, one_div]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_attach
          (f := fun p : ℕ × ℕ => (ArithmeticFunction.moebius p.1 : ℂ)),
          Nat.sum_divisorsAntidiagonal (f := fun a _ => (ArithmeticFunction.moebius a : ℂ))]
        have hconv := congrArg (fun f : ArithmeticFunction ℂ => f n) (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, hn, ↓reduceIte] at hconv
        have hconv2 : ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℂ) = 0 := by
          rw [← hconv]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp2 : p.2 ≠ 0 := by
            intro h0
            have := (Nat.mem_divisorsAntidiagonal.mp hp).1
            rw [h0, mul_zero] at this
            exact hn0 this.symm
          simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hp2]
        rw [Nat.sum_divisorsAntidiagonal (f := fun a _ => (ArithmeticFunction.moebius a : ℂ))] at hconv2
        rw [hconv2, zero_mul]
      · exfalso; apply hx
        refine Finset.mem_map.mpr ⟨⟨x.1, Nat.mem_divisorsAntidiagonal.mpr ⟨x.2, hn0⟩⟩, Finset.mem_attach _ _, rfl⟩

lemma norm_inv_riemannZeta_le_five {s : ℂ} (hs : 5 / 4 ≤ s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ 5 := by
  rw [inv_riemannZeta_eq_tsum_moebius (by linarith)]
  have hsum := summable_moebius_cpow (by linarith : 1 < s.re)
  calc ‖∑' n : ℕ, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)‖
      ≤ ∑' n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
        refine hsum.norm.tsum_le_tsum (fun n => ?_) summable_nat_rpow_inv_five_fourths
        rcases eq_or_ne n 0 with rfl | hn
        · simp [Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        simp only [Complex.neg_re, Real.rpow_neg hn_pos.le]
        calc ‖(ArithmeticFunction.moebius n : ℂ)‖ * ((n : ℝ) ^ s.re)⁻¹
            ≤ 1 * ((n : ℝ) ^ s.re)⁻¹ := mul_le_mul_of_nonneg_right (norm_moebius_le_one n) (by positivity)
          _ = ((n : ℝ) ^ s.re)⁻¹ := one_mul _
          _ ≤ ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_le_rpow_of_exponent_le hn_ge1 hs)
    _ ≤ 5 := tsum_nat_rpow_inv_five_fourths_le_five

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `psiSharp` is entire and `‖(riemannZeta (5/4))⁻¹‖ ≤ 5`. -/
example : Differentiable ℂ (psiSharp 2 4 10) ∧ ‖(riemannZeta (5 / 4 : ℂ))⁻¹‖ ≤ 5 :=
  ⟨differentiable_psiSharp 2 4 10, norm_inv_riemannZeta_le_five (by simp)⟩

end BallotBessel.ShellBase
