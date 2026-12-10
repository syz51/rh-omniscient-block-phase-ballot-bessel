/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HadamardBFH.T2A_CCKernelPart1
import FormalMath.Zeta23.ExplicitFormula.Part1
import FormalMath.Zeta23.GammaFacts.Complete
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Track 2A — Carneiro–Chandee Series Link & Modulated Fourier Transform (`T2A_CCKernelPart2`)

Continues `T2A_CCKernelPart1` with:
1. `two_mul_ccK0_eq_w_lambda_sub`: exact term-by-term identity
   `2 * ccK0 α c₀ L u = (1 / u) * w_lambda (α * L) (u / L) - (1 / u) * w_lambda (c₀ * L) (u / L)`
   for all `0 < α ≤ c₀`, `0 < u ≤ L`.
2. `paperFT_ccK0_mod`: exact modulated Fourier transform
   `paperFT (fun u => exp (-I * t * u) * ccK0 α c₀ L u) r = ccG α c₀ L (t - r)`.
-/

set_option autoImplicit false

open scoped BigOperators Pointwise
open Complex MeasureTheory Set Filter Topology

namespace HardGapBarrier1.HadamardBFH

noncomputable section

lemma hasSum_nat_add_one_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * q ^ j) ((1 - q)⁻¹ ^ 2) := by
  have h1 : HasSum (fun j : ℕ => q ^ j) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0 hq1
  have hnorm : Summable (fun j : ℕ => ‖q ^ j‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 _)] using h1.summable
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hnorm hnorm
  rw [h1.tsum_eq, ← sq] at hcauchy
  refine hcauchy.congr_fun fun j => ?_
  have : ∀ k ∈ Finset.range (j + 1), q ^ k * q ^ (j - k) = q ^ j := fun k hk => by
    rw [← pow_add, add_tsub_cancel_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- Exact series identity linking `ccK0` to `w_lambda` on `0 < u ≤ L`:
`2 * ccK0 α c₀ L u = (1 / u) * w_lambda (α * L) (u / L) - (1 / u) * w_lambda (c₀ * L) (u / L)`. -/
theorem two_mul_ccK0_eq_w_lambda_sub {α c₀ L u : ℝ}
    (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) (hu0 : 0 < u) (huL : u ≤ L) :
    2 * ccK0 α c₀ L u =
      (1 / u) * w_lambda (α * L) (u / L) - (1 / u) * w_lambda (c₀ * L) (u / L) := by
  let g : ℕ → ℝ → ℝ := fun j a =>
    ((j : ℝ) + 1) * (Real.exp (-(a * (u + (j : ℝ) * L))) -
      Real.exp (-(a * (((j : ℝ) + 2) * L - u))))
  have hpoint : ∀ a ∈ Set.Icc α c₀, HasSum (fun j => g j a) (2 * ccKernelAtom a L u) := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le hα ha.1
    rw [ccKernelAtom_eq_exp_form ha_pos hL (by rwa [abs_of_pos hu0]), abs_of_pos hu0]
    have hq0 : 0 ≤ Real.exp (-(a * L)) := (Real.exp_pos _).le
    have hq1 : Real.exp (-(a * L)) < 1 := exp_neg_lt_one (mul_pos ha_pos hL)
    have hs := (hasSum_nat_add_one_mul_pow hq0 hq1).mul_left
      (Real.exp (-(a * u)) - Real.exp (a * u - 2 * a * L))
    have hrhs : (Real.exp (-(a * u)) - Real.exp (a * u - 2 * a * L)) * (1 - Real.exp (-(a * L)))⁻¹ ^ 2 =
        2 * ((Real.exp (-(a * u)) - Real.exp (a * u - 2 * a * L)) /
          (2 * (1 - Real.exp (-(a * L))) ^ 2)) := by
      have hne : 1 - Real.exp (-(a * L)) ≠ 0 := (one_sub_exp_neg_pos (mul_pos ha_pos hL)).ne'
      field_simp [hne]
    rw [hrhs] at hs
    refine hs.congr_fun fun j => ?_
    dsimp only [g]
    rw [← Real.exp_nat_mul]
    have he1 : Real.exp (-(a * u)) * Real.exp ((j : ℝ) * -(a * L)) =
        Real.exp (-(a * (u + (j : ℝ) * L))) := by rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (a * u - 2 * a * L) * Real.exp ((j : ℝ) * -(a * L)) =
        Real.exp (-(a * (((j : ℝ) + 2) * L - u))) := by rw [← Real.exp_add]; congr 1; ring
    have hfactor : (Real.exp (-(a * u)) - Real.exp (a * u - 2 * a * L)) *
        (((j : ℝ) + 1) * Real.exp ((j : ℝ) * -(a * L))) =
        ((j : ℝ) + 1) * (Real.exp (-(a * u)) * Real.exp ((j : ℝ) * -(a * L)) -
          Real.exp (a * u - 2 * a * L) * Real.exp ((j : ℝ) * -(a * L))) := by ring
    rw [hfactor, he1, he2]
  have hnorm_bd : ∀ j : ℕ, ∀ a ∈ Set.Icc α c₀,
      ‖g j a‖ ≤ 2 * (((j : ℝ) + 1) * Real.exp (-(α * L)) ^ j) := by
    intro j a ha
    have ha_pos : 0 < a := lt_of_lt_of_le hα ha.1
    have hjL_nn : 0 ≤ (j : ℝ) * L := by positivity
    have hαa : α * ((j : ℝ) * L) ≤ a * ((j : ℝ) * L) := mul_le_mul_of_nonneg_right ha.1 hjL_nn
    have h1 : Real.exp (-(a * (u + (j : ℝ) * L))) ≤ Real.exp (-(α * L)) ^ j := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have : 0 ≤ a * u := mul_nonneg ha_pos.le hu0.le
      linarith [show a * (u + (j : ℝ) * L) = a * u + a * ((j : ℝ) * L) by ring,
                show (j : ℝ) * -(α * L) = -(α * ((j : ℝ) * L)) by ring]
    have h2 : Real.exp (-(a * (((j : ℝ) + 2) * L - u))) ≤ Real.exp (-(α * L)) ^ j := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hpos2 : 0 ≤ a * (2 * L - u) := mul_nonneg ha_pos.le (by linarith)
      linarith [show a * (((j : ℝ) + 2) * L - u) = a * (2 * L - u) + a * ((j : ℝ) * L) by ring,
                show (j : ℝ) * -(α * L) = -(α * ((j : ℝ) * L)) by ring]
    have hdiff_nn : 0 ≤ Real.exp (-(a * (u + (j : ℝ) * L))) - Real.exp (-(a * (((j : ℝ) + 2) * L - u))) := by
      apply sub_nonneg.mpr; apply Real.exp_le_exp.mpr
      have : 0 ≤ a * (2 * L - 2 * u) := mul_nonneg ha_pos.le (by linarith)
      linarith [show a * (((j : ℝ) + 2) * L - u) - a * (u + (j : ℝ) * L) = a * (2 * L - 2 * u) by ring]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hdiff_nn)]
    have h3 : Real.exp (-(a * (u + (j : ℝ) * L))) - Real.exp (-(a * (((j : ℝ) + 2) * L - u))) ≤
        2 * Real.exp (-(α * L)) ^ j := by linarith [Real.exp_pos (-(a * (((j : ℝ) + 2) * L - u)))]
    nlinarith [show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity]
  have hbound_summ : Summable (fun j : ℕ => 2 * (((j : ℝ) + 1) * Real.exp (-(α * L)) ^ j)) :=
    ((hasSum_nat_add_one_mul_pow (Real.exp_pos _).le (exp_neg_lt_one (mul_pos hα hL))).summable).mul_left 2
  have hcont_exp_mul : ∀ A : ℝ, Continuous (fun a : ℝ => Real.exp (-(a * A))) := fun A =>
    Real.continuous_exp.comp (Continuous.neg (continuous_id.mul continuous_const))
  have hint_g : ∀ j : ℕ, IntegrableOn (g j) (Set.Ioc α c₀) volume := fun j =>
    ((continuous_const.mul ((hcont_exp_mul _).sub (hcont_exp_mul _))).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have htsum_int : ∫ a in Set.Ioc α c₀, ∑' j, g j a = ∑' j, ∫ a in Set.Ioc α c₀, g j a := by
    symm
    refine MeasureTheory.integral_tsum_of_summable_integral_norm hint_g ?_
    have hvol : (volume (Set.Ioc α c₀)).toReal = c₀ - α := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hαc)]
    refine Summable.of_nonneg_of_le (fun j => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) (hbound_summ.mul_left (c₀ - α))
    calc ∫ a in Set.Ioc α c₀, ‖g j a‖
        ≤ ∫ _ in Set.Ioc α c₀, (2 * (((j : ℝ) + 1) * Real.exp (-(α * L)) ^ j)) :=
          MeasureTheory.setIntegral_mono_on (hint_g j).norm
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            (fun a ha => hnorm_bd j a ⟨ha.1.le, ha.2⟩)
      _ = (c₀ - α) * (2 * (((j : ℝ) + 1) * Real.exp (-(α * L)) ^ j)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol]
  have hlhs : 2 * ccK0 α c₀ L u = ∑' j, ∫ a in α..c₀, g j a := by
    unfold ccK0
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hαc]
    have hcongr : ∫ a in Set.Ioc α c₀, 2 * ccKernelAtom a L u = ∫ a in Set.Ioc α c₀, ∑' j, g j a :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun a ha =>
        ((hpoint a ⟨ha.1.le, ha.2⟩).tsum_eq).symm
    rw [hcongr, htsum_int]
    exact tsum_congr fun j => (intervalIntegral.integral_of_le hαc).symm
  have heval_j : ∀ j : ℕ, ∫ a in α..c₀, g j a =
      (1 / L) * Real.exp (-(α * L * (u / L))) * w_lambda_term (α * L) (u / L) j -
      (1 / L) * Real.exp (-(c₀ * L * (u / L))) * w_lambda_term (c₀ * L) (u / L) j := by
    intro j
    have hA1 : 0 < u + (j : ℝ) * L := by positivity
    have hA2 : 0 < ((j : ℝ) + 2) * L - u := by nlinarith
    have hint_exp : ∀ A : ℝ, 0 < A →
        ∫ a in α..c₀, Real.exp (-(a * A)) = (Real.exp (-(α * A)) - Real.exp (-(c₀ * A))) / A := by
      intro A hA
      have hd : ∀ a ∈ Set.uIcc α c₀,
          HasDerivAt (fun x => -Real.exp (-(x * A)) / A) (Real.exp (-(a * A))) a := fun a _ => by
        have hlin : HasDerivAt (fun x => -(x * A)) (-A) a := by
          simpa using ((hasDerivAt_id a).mul_const A).fun_neg
        convert ((hlin.exp).fun_neg).div_const A using 1; field_simp [hA.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hcont_exp_mul A).intervalIntegrable α c₀)]
      ring
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub
          ((hcont_exp_mul _).intervalIntegrable α c₀)
          ((hcont_exp_mul _).intervalIntegrable α c₀),
        hint_exp _ hA1, hint_exp _ hA2]
    have hpart : ∀ r : ℝ,
        (1 / L) * Real.exp (-(r * L * (u / L))) * w_lambda_term (r * L) (u / L) j =
        ((j : ℝ) + 1) * (Real.exp (-(r * (u + (j : ℝ) * L))) / (u + (j : ℝ) * L) -
          Real.exp (-(r * (((j : ℝ) + 2) * L - u))) / (((j : ℝ) + 2) * L - u)) := fun r => by
      unfold w_lambda_term
      have hre1 : Real.exp (-(r * L * (u / L))) * Real.exp (-(r * L * (j : ℝ))) =
          Real.exp (-(r * (u + (j : ℝ) * L))) := by
        rw [← Real.exp_add]; congr 1; field_simp [hL.ne']; ring
      have hre2 : Real.exp (-(r * L * (u / L))) * Real.exp (-(r * L * (j : ℝ))) *
            Real.exp (-(2 * (r * L) * (1 - u / L))) =
          Real.exp (-(r * (((j : ℝ) + 2) * L - u))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hL.ne']; ring
      have hd1 : u / L + (j : ℝ) = (u + (j : ℝ) * L) / L := by field_simp [hL.ne']
      have hd2 : (j : ℝ) + 2 - u / L = (((j : ℝ) + 2) * L - u) / L := by field_simp [hL.ne']
      rw [hd1, hd2]
      calc (1 / L) * Real.exp (-(r * L * (u / L))) *
              (((j : ℝ) + 1) * Real.exp (-(r * L * (j : ℝ))) *
                (1 / ((u + (j : ℝ) * L) / L) -
                 Real.exp (-(2 * (r * L) * (1 - u / L))) / ((((j : ℝ) + 2) * L - u) / L)))
          = ((j : ℝ) + 1) *
              ((Real.exp (-(r * L * (u / L))) * Real.exp (-(r * L * (j : ℝ)))) / (u + (j : ℝ) * L) -
               (Real.exp (-(r * L * (u / L))) * Real.exp (-(r * L * (j : ℝ))) *
                 Real.exp (-(2 * (r * L) * (1 - u / L)))) / (((j : ℝ) + 2) * L - u)) := by
            field_simp [hL.ne', hA1.ne', hA2.ne']
        _ = ((j : ℝ) + 1) * (Real.exp (-(r * (u + (j : ℝ) * L))) / (u + (j : ℝ) * L) -
              Real.exp (-(r * (((j : ℝ) + 2) * L - u))) / (((j : ℝ) + 2) * L - u)) := by
            rw [hre2, hre1]
    rw [hpart α, hpart c₀]; ring
  have hs1 : Summable (w_lambda_term (α * L) (u / L)) :=
    summable_w_lambda_term (mul_pos hα hL) (div_pos hu0 hL) (by rwa [div_le_one hL])
  have hs2 : Summable (w_lambda_term (c₀ * L) (u / L)) :=
    summable_w_lambda_term (mul_pos (lt_of_lt_of_le hα hαc) hL) (div_pos hu0 hL) (by rwa [div_le_one hL])
  rw [hlhs, tsum_congr heval_j,
      Summable.tsum_sub (hs1.mul_left _) (hs2.mul_left _),
      tsum_mul_left, tsum_mul_left]
  unfold w_lambda
  have h1 : (1 / u) * (u / L * Real.exp (-(α * L * (u / L))) * ∑' j, w_lambda_term (α * L) (u / L) j) =
      (1 / L) * Real.exp (-(α * L * (u / L))) * ∑' j, w_lambda_term (α * L) (u / L) j := by
    field_simp [hu0.ne', hL.ne']
  have h2 : (1 / u) * (u / L * Real.exp (-(c₀ * L * (u / L))) * ∑' j, w_lambda_term (c₀ * L) (u / L) j) =
      (1 / L) * Real.exp (-(c₀ * L * (u / L))) * ∑' j, w_lambda_term (c₀ * L) (u / L) j := by
    field_simp [hu0.ne', hL.ne']
  linarith

/-- Exact modulated Fourier transform of `ccK0`:
`paperFT (fun u => exp (-I * t * u) * ccK0 α c₀ L u) r = ccG α c₀ L (t - r)`. -/
theorem paperFT_ccK0_mod {α c₀ L : ℝ} (hα : 0 < α) (hαc : α ≤ c₀) (hL : 0 < L) (t r : ℝ) :
    Zeta23.paperFT (fun u => Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * (ccK0 α c₀ L u : ℂ)) (r : ℂ) =
      (ccG α c₀ L (t - r) : ℂ) := by
  unfold Zeta23.paperFT ccK0 ccG
  have hsupp : ∀ u, u ∉ Set.Icc (-L) L →
      Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * ((∫ a in α..c₀, ccKernelAtom a L u : ℝ) : ℂ) *
        Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) = 0 := by
    intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    have habs : L < |u| := by
      rcases hu with h | h
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
      · exact lt_of_lt_of_le h (le_abs_self u)
    have h0 : ∫ a in α..c₀, ccKernelAtom a L u = 0 := by
      rw [intervalIntegral.integral_congr fun a _ => ccKernelAtom_eq_zero_of_abs_gt habs]; simp
    rw [h0]; simp
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hstep1 : ∀ u : ℝ,
      Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * ((∫ a in α..c₀, ccKernelAtom a L u : ℝ) : ℂ) *
        Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) =
      ∫ a in Set.Ioc α c₀, (ccKernelAtom a L u : ℂ) * Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (u : ℂ)) := by
    intro u
    rw [intervalIntegral.integral_of_le hαc]
    have hcoe : ((∫ a in Set.Ioc α c₀, ccKernelAtom a L u : ℝ) : ℂ) =
        ∫ a in Set.Ioc α c₀, (ccKernelAtom a L u : ℂ) := (integral_ofReal (f := fun a => ccKernelAtom a L u)).symm
    rw [hcoe]
    have hexp : Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) =
        Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * (∫ a in Set.Ioc α c₀, (ccKernelAtom a L u : ℂ)) *
            Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))
        = (∫ a in Set.Ioc α c₀, (ccKernelAtom a L u : ℂ)) *
            (Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) := by ring
      _ = (∫ a in Set.Ioc α c₀, (ccKernelAtom a L u : ℂ)) *
            Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (u : ℂ)) := by rw [hexp]
      _ = ∫ a in Set.Ioc α c₀, (ccKernelAtom a L u : ℂ) *
            Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (u : ℂ)) :=
          (MeasureTheory.integral_mul_const _ _).symm
  simp_rw [hstep1]
  have hfub_int : Integrable (Function.uncurry fun u a : ℝ =>
      (ccKernelAtom a L u : ℂ) * Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (u : ℂ)))
      ((volume.restrict (Set.Icc (-L) L)).prod (volume.restrict (Set.Ioc α c₀))) := by
    have hk : ContinuousOn (fun p : ℝ × ℝ => ccKernelAtom p.2 L p.1) (Set.Icc (-L) L ×ˢ Set.Icc α c₀) :=
      (continuous_ccKernelAtom_joint (c₀ := c₀) hα hL).comp
        (f := fun p : ℝ × ℝ => (p.2, p.1)) (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp => ⟨hp.2, Set.mem_univ _⟩
    have hexp_c : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (p.1 : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        (ccKernelAtom p.2 L p.1 : ℂ) * Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (p.1 : ℂ)))
        (Set.Icc (-L) L ×ˢ Set.Icc α c₀) :=
      (Complex.continuous_ofReal.comp_continuousOn hk).mul hexp_c.continuousOn
    have hcomp : IsCompact (Set.Icc (-L) L ×ˢ Set.Icc α c₀) := isCompact_Icc.prod isCompact_Icc
    have hint_prod := hcont.integrableOn_compact hcomp (μ := volume.prod volume)
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
    exact hint_prod.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
  rw [MeasureTheory.integral_integral_swap hfub_int]
  have hinner : ∀ a ∈ Set.Ioc α c₀,
      ∫ u in Set.Icc (-L) L, (ccKernelAtom a L u : ℂ) * Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (u : ℂ)) =
        (ccPoissonMajorant a L (t - r) : ℂ) := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le hα ha.1.le
    have hsupp_a : ∀ u, u ∉ Set.Icc (-L) L →
        (ccKernelAtom a L u : ℂ) * Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (u : ℂ)) = 0 := by
      intro u hu
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      have habs : L < |u| := by
        rcases hu with h | h
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
        · exact lt_of_lt_of_le h (le_abs_self u)
      rw [ccKernelAtom_eq_zero_of_abs_gt habs]; simp
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_a]
    have hft := paperFT_ccKernelAtom ha_pos hL (r - t)
    unfold Zeta23.paperFT at hft
    rw [hft, show r - t = -(t - r) by ring, ccPoissonMajorant_even]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner]
  exact (integral_ofReal (f := fun a => ccPoissonMajorant a L (t - r))).trans
    (congrArg Complex.ofReal (intervalIntegral.integral_of_le hαc).symm)

/-! ## Unconditional Growth Bound on `gammaBracket` & Integrability -/

/-- Unconditional growth bound on `Zeta23.EF.gammaBracket`:
there exists `C_Γ > 0` such that `|gammaBracket r| ≤ C_Γ * (1 + √(|r|))` for all `r : ℝ`. -/
lemma abs_gammaBracket_le :
    ∃ C_Γ : ℝ, 0 < C_Γ ∧ ∀ r : ℝ, |Zeta23.EF.gammaBracket r| ≤ C_Γ * (1 + Real.sqrt |r|) := by
  obtain ⟨C_st, hst⟩ := Zeta23.gammaFacts.stirling
  have hμ0 : -1 < Zeta23.mu 0 := Zeta23.gammaFacts.neg_one_lt_mu_zero
  set M₀ : ℝ := max 1 (|Zeta23.mu 1| + 1)
  set C : ℝ := 2 * Real.pi * (M₀ + |C_st| + 1) + 10
  refine ⟨C, by positivity, fun r => ?_⟩
  have hgb_eq : Zeta23.EF.gammaBracket r = 2 * Real.pi * Zeta23.mu r := by
    unfold Zeta23.EF.gammaBracket Zeta23.mu
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  rw [hgb_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  by_cases hr : 1 ≤ |r|
  · have hs := hst r hr
    have habs_mu : |Zeta23.mu r| ≤ (1 / (2 * Real.pi)) * |Real.log (|r| / (2 * Real.pi))| + |C_st| := by
      have htri : |Zeta23.mu r| ≤ |Zeta23.mu r - (1 / (2 * Real.pi)) * Real.log (|r| / (2 * Real.pi))| +
          |(1 / (2 * Real.pi)) * Real.log (|r| / (2 * Real.pi))| := by
        simpa [sub_add_cancel] using abs_add_le
          (Zeta23.mu r - (1 / (2 * Real.pi)) * Real.log (|r| / (2 * Real.pi)))
          ((1 / (2 * Real.pi)) * Real.log (|r| / (2 * Real.pi)))
      have hr2 : (1 : ℝ) ≤ r ^ 2 := by
        rw [← sq_abs]
        exact le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1) (by rw [sq]; exact mul_le_mul hr hr zero_le_one (by linarith))
      have hdiv : C_st / r ^ 2 ≤ |C_st| := by
        calc C_st / r ^ 2 ≤ |C_st| / r ^ 2 := div_le_div_of_nonneg_right (le_abs_self C_st) (sq_nonneg r)
          _ ≤ |C_st| / 1 := div_le_div_of_nonneg_left (abs_nonneg C_st) one_pos hr2
          _ = |C_st| := div_one _
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))] at htri
      linarith
    have hlog_bd : |Real.log (|r| / (2 * Real.pi))| ≤ 2 * Real.sqrt |r| + Real.log (2 * Real.pi) := by
      rw [Real.log_div (by linarith) (by positivity)]
      have hlogr_nn : 0 ≤ Real.log |r| := Real.log_nonneg hr
      have hlogr_le : Real.log |r| ≤ 2 * Real.sqrt |r| := by
        have hsq_pos : 0 < Real.sqrt |r| := Real.sqrt_pos.mpr (by linarith)
        have h1 : Real.log |r| = 2 * Real.log (Real.sqrt |r|) := by
          conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ |r|)]
          rw [Real.log_pow]; push_cast; ring
        have h2 := Real.log_le_sub_one_of_pos hsq_pos
        linarith
      have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      rw [abs_le]; constructor <;> linarith
    have hlog2pi_le : Real.log (2 * Real.pi) ≤ 2 * Real.pi :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    have h1 : 2 * Real.pi * |Zeta23.mu r| ≤ |Real.log (|r| / (2 * Real.pi))| + 2 * Real.pi * |C_st| := by
      have hm := mul_le_mul_of_nonneg_left habs_mu (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have hcancel : 2 * Real.pi * ((1 / (2 * Real.pi)) * |Real.log (|r| / (2 * Real.pi))|) =
          |Real.log (|r| / (2 * Real.pi))| := by field_simp [Real.pi_pos.ne']
      linarith [show 2 * Real.pi * ((1 / (2 * Real.pi)) * |Real.log (|r| / (2 * Real.pi))| + |C_st|) =
        |Real.log (|r| / (2 * Real.pi))| + 2 * Real.pi * |C_st| by rw [mul_add, hcancel]]
    have hsqrt_nn : 0 ≤ Real.sqrt |r| := Real.sqrt_nonneg _
    have hC_ge : 2 ≤ C := by dsimp only [C]; nlinarith [Real.pi_gt_three, le_max_left 1 (|Zeta23.mu 1| + 1), abs_nonneg C_st]
    have hC_ge2 : Real.log (2 * Real.pi) + 2 * Real.pi * |C_st| ≤ C := by
      dsimp only [C]; nlinarith [Real.pi_gt_three, le_max_left 1 (|Zeta23.mu 1| + 1), hlog2pi_le]
    nlinarith
  · have hlt : |r| ≤ 1 := (not_le.mp hr).le
    have hlo : -1 ≤ Zeta23.mu r := le_trans hμ0.le (Zeta23.gammaFacts.mu_zero_le r)
    have hhi : Zeta23.mu r ≤ Zeta23.mu 1 := by
      have hev : Zeta23.mu r = Zeta23.mu |r| := by
        rcases le_or_gt 0 r with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Zeta23.gammaFacts.even]
      rw [hev]
      exact Zeta23.gammaFacts.monotoneOn (Set.mem_Ici.mpr (abs_nonneg r)) (Set.mem_Ici.mpr zero_le_one) hlt
    have habs : |Zeta23.mu r| ≤ M₀ := by
      rw [abs_le]; constructor
      · linarith [le_max_left (1 : ℝ) (|Zeta23.mu 1| + 1)]
      · linarith [le_max_right (1 : ℝ) (|Zeta23.mu 1| + 1), le_abs_self (Zeta23.mu 1)]
    have hsqrt_nn : 0 ≤ Real.sqrt |r| := Real.sqrt_nonneg _
    have hC_ge : 2 * Real.pi * M₀ ≤ C := by dsimp only [C]; nlinarith [Real.pi_pos, abs_nonneg C_st]
    have hC_pos : 0 ≤ C := le_trans (by positivity) hC_ge
    nlinarith [mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ 2 * Real.pi), hC_pos]

lemma integrable_inv_add_sq_mul_gammaBracket (t : ℝ) :
    Integrable (fun r : ℝ => (1 / (1 + (t - r) ^ 2)) * |Zeta23.EF.gammaBracket r|) := by
  obtain ⟨C_Γ, hC_Γ, hgb⟩ := abs_gammaBracket_le
  have hmeas : AEStronglyMeasurable (fun r : ℝ => (1 / (1 + (t - r) ^ 2)) * |Zeta23.EF.gammaBracket r|) volume := by
    have hcont_gb : Continuous Zeta23.EF.gammaBracket := by
      have heq : Zeta23.EF.gammaBracket = fun r => 2 * Real.pi * Zeta23.mu r := by
        ext r; unfold Zeta23.EF.gammaBracket Zeta23.mu; field_simp [Real.pi_pos.ne']
      rw [heq]; exact continuous_const.mul Zeta23.gammaFacts.smooth.continuous
    have h1 : Continuous (fun r : ℝ => 1 / (1 + (t - r) ^ 2)) :=
      continuous_const.div (continuous_const.add ((continuous_const.sub continuous_id).pow 2))
        fun r => (by positivity : (0 : ℝ) < 1 + (t - r) ^ 2).ne'
    exact (h1.mul hcont_gb.abs).aestronglyMeasurable
  have hint_shift : Integrable (fun v : ℝ => (1 + Real.sqrt |t| + Real.sqrt |v|) / (1 + v ^ 2)) := by
    have h1 : Integrable (fun v : ℝ => (1 + Real.sqrt |t|) * (1 + v ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    have h2 : Integrable (fun v : ℝ => Real.sqrt |v| / (1 + v ^ 2)) := by
      have hcont : Continuous (fun v : ℝ => Real.sqrt |v| / (1 + v ^ 2)) :=
        (Real.continuous_sqrt.comp continuous_abs).div (continuous_const.add (continuous_id.pow 2))
          fun v => (by positivity : (0 : ℝ) < 1 + v ^ 2).ne'
      have h_Ioi : IntegrableOn (fun v : ℝ => Real.sqrt |v| / (1 + v ^ 2)) (Set.Ioi 1) volume := by
        refine (integrableOn_Ioi_rpow_of_lt (show (-3 / 2 : ℝ) < -1 by norm_num) zero_lt_one).mono'
          hcont.aestronglyMeasurable.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_)
        have hv1 : (1 : ℝ) < v := hv
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (by linarith),
            Real.sqrt_eq_rpow]
        have hsq_ge : v ^ 2 ≤ 1 + v ^ 2 := by linarith
        calc v ^ ((1 : ℝ) / 2) / (1 + v ^ 2)
            ≤ v ^ ((1 : ℝ) / 2) / v ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
          _ = v ^ (-3 / 2 : ℝ) := by
              rw [show v ^ 2 = v ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub (by linarith)]
              norm_num
      have h_Iio : IntegrableOn (fun v : ℝ => Real.sqrt |v| / (1 + v ^ 2)) (Set.Iio (-1)) volume := by
        have hcomp := h_Ioi.comp_neg
        have heq : -(Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
          ext v; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
        rw [heq] at hcomp
        exact hcomp.congr_fun (fun v _ => by simp [abs_neg]) measurableSet_Iio
      have h_Icc : IntegrableOn (fun v : ℝ => Real.sqrt |v| / (1 + v ^ 2)) (Set.Icc (-1) 1) volume :=
        hcont.continuousOn.integrableOn_Icc
      have hunion : (Set.univ : Set ℝ) = Set.Iio (-1) ∪ (Set.Icc (-1) 1 ∪ Set.Ioi 1) := by
        ext v; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
        rcases lt_or_ge v (-1) with h | h
        · exact Or.inl h
        · rcases le_or_gt v 1 with h2 | h2
          · exact Or.inr (Or.inl ⟨h, h2⟩)
          · exact Or.inr (Or.inr h2)
      rw [← integrableOn_univ, hunion]
      exact h_Iio.union (h_Icc.union h_Ioi)
    refine (h1.add h2).congr (ae_of_all _ fun v => ?_)
    simp only [Pi.add_apply]; field_simp [(by positivity : 0 < 1 + v ^ 2).ne']
  have hint_dom : Integrable (fun r : ℝ => C_Γ * ((1 + Real.sqrt |t| + Real.sqrt |t - r|) / (1 + (t - r) ^ 2))) :=
    (hint_shift.comp_sub_left t).const_mul C_Γ
  refine hint_dom.mono' hmeas (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
  have hsqrt_tri : Real.sqrt |r| ≤ Real.sqrt |t| + Real.sqrt |t - r| := by
    have h1 : |r| ≤ |t| + |t - r| := by
      have := abs_add_le t (r - t)
      rw [add_sub_cancel, abs_sub_comm] at this; exact this
    calc Real.sqrt |r| ≤ Real.sqrt (|t| + |t - r|) := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt |t| + Real.sqrt |t - r| := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt |t| + Real.sqrt |t - r|)]
          apply Real.sqrt_le_sqrt
          nlinarith [Real.sq_sqrt (abs_nonneg t), Real.sq_sqrt (abs_nonneg (t - r)),
            Real.sqrt_nonneg |t|, Real.sqrt_nonneg |t - r|]
  have hgb_r := hgb r
  calc 1 / (1 + (t - r) ^ 2) * |Zeta23.EF.gammaBracket r|
      ≤ 1 / (1 + (t - r) ^ 2) * (C_Γ * (1 + Real.sqrt |r|)) :=
        mul_le_mul_of_nonneg_left hgb_r (by positivity)
    _ ≤ 1 / (1 + (t - r) ^ 2) * (C_Γ * (1 + Real.sqrt |t| + Real.sqrt |t - r|)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [hC_Γ, hsqrt_tri]
    _ = C_Γ * ((1 + Real.sqrt |t| + Real.sqrt |t - r|) / (1 + (t - r) ^ 2)) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `two_mul_ccK0_eq_w_lambda_sub` at `α = 1, c₀ = 2, L = 1, u = 1`. -/
example :
    2 * ccK0 1 2 1 1 =
      (1 / 1) * w_lambda (1 * 1) (1 / 1) - (1 / 1) * w_lambda (2 * 1) (1 / 1) :=
  two_mul_ccK0_eq_w_lambda_sub one_pos (by norm_num) one_pos one_pos le_rfl

end HardGapBarrier1.HadamardBFH
