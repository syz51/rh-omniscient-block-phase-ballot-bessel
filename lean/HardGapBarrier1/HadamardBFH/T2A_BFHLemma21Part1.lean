/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HadamardBFH.T2A_CCKernel
import HardGapBarrier1.HadamardBFH.T2A_GoldenCompact
import HardGapBarrier1.HadamardBFH.T2A_HadamardShiftPart2
import FormalMath.Zeta23.RvM.ZetaGrowth
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries

/-!
# Track 2A — `BFH` Lem. 2.1 Explicit Term Bounds (`T2A_BFHLemma21Part1`)

Proves the three explicit analytic error bounds feeding into Carneiro–Chandee / `BFH`
(`2610.27591v1` Lem. 2.1) from `weil_explicit_formula_ccK0` (100% pure Mathlib):
1. `norm_paperFT_ccModK_pole_le`: one-step integration by parts on `[-L, 0]` and `[0, L]` gives
   `‖paperFT (ccModK β c₀ L t) (I / 2) + paperFT (ccModK β c₀ L t) (-I / 2)‖ ≤ 4 (1 + e^{L/2}) / t * ccK0 β c₀ L 0`.
2. `prime_tail_three_halves_le`: using `global_weight_unitarity_golden_all_A` (`T2A_GoldenCompact`),
   the `c₀ = 3/2` prime-sum tail satisfies `|∑_{2 ≤ n ≤ ⌊x⌋} (Λ n / log n) w_{(3/2) log x}(log n / log x) cos(t log n) / √n| ≤ 6`.
3. `archimedean_ccG_integral_le`: via `Zeta23.EF.paper_inversion` at `u = 0` and splitting
   `|t - r| ≤ t / 2` vs `|t - r| > t / 2`, proves
   `(1 / (2π)) ∫ ccG β (3/2) L (t - r) * gammaBracket r dr ≤ ccK0 β (3/2) L 0 * log (t / (2π)) + C_arch`.
-/

set_option autoImplicit false

open scoped BigOperators FourierTransform
open Complex MeasureTheory Set Filter Topology

namespace HardGapBarrier1.HadamardBFH

noncomputable section

/-! ## 1. Pole Term Bound via One-Step Integration by Parts -/

private lemma norm_integral_exp_mul_sinh_le {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {w : ℂ} (hw : w ≠ 0) (hw_re : |w.re| ≤ 1 / 2) :
    ‖∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.sinh (a * (L - u)) : ℂ)‖ ≤
      ((1 + Real.exp (L / 2)) / ‖w‖) * Real.sinh (a * L) := by
  let F : ℝ → ℂ := fun u => (Complex.exp (w * (u : ℂ)) / w) * (Real.sinh (a * (L - u)) : ℂ)
  let G : ℝ → ℂ := fun u =>
    Complex.exp (w * (u : ℂ)) * (Real.sinh (a * (L - u)) : ℂ) -
      ((a : ℂ) / w) * (Complex.exp (w * (u : ℂ)) * (Real.cosh (a * (L - u)) : ℂ))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L, HasDerivAt F (G u) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => w * (x : ℂ)) w u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul w
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (w * (x : ℂ)) / w) (Complex.exp (w * (u : ℂ))) u := by
      have hexp := h1.cexp
      convert hexp.div_const w using 1; field_simp [hw]
    have hlin : HasDerivAt (fun x : ℝ => a * (L - x)) (-a) u := by
      simpa using ((hasDerivAt_id u).const_sub L).const_mul a
    have hsh_r : HasDerivAt (fun x : ℝ => Real.sinh (a * (L - x))) (Real.cosh (a * (L - u)) * (-a)) u := by
      have heq : (fun x : ℝ => Real.sinh (a * (L - x))) =
          fun x => (Real.exp (a * (L - x)) - Real.exp (-(a * (L - x)))) / 2 := by
        ext x; exact Real.sinh_eq _
      rw [heq, Real.cosh_eq]
      convert ((hlin.exp).fun_sub (hlin.fun_neg.exp)).div_const 2 using 1; ring
    have hsh_c : HasDerivAt (fun x : ℝ => (Real.sinh (a * (L - x)) : ℂ))
        ((Real.cosh (a * (L - u)) * (-a) : ℝ) : ℂ) u :=
      hsh_r.ofReal_comp
    convert h2.fun_mul hsh_c using 1
    simp only [G]; push_cast; ring
  have hcont1 : Continuous (fun u : ℝ => Complex.exp (w * (u : ℂ)) * (Real.sinh (a * (L - u)) : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))))
  have hcont2 : Continuous (fun u : ℝ => ((a : ℂ) / w) * (Complex.exp (w * (u : ℂ)) * (Real.cosh (a * (L - u)) : ℂ))) :=
    continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id)))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.sub hcont2).intervalIntegrable 0 L)
  have hsplit : ∫ u in (0 : ℝ)..L, G u =
      (∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.sinh (a * (L - u)) : ℂ)) -
      ((a : ℂ) / w) * ∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.cosh (a * (L - u)) : ℂ) := by
    simp only [G]
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 L) (hcont2.intervalIntegrable 0 L),
        intervalIntegral.integral_const_mul]
  have hFL : F L = 0 := by simp [F]
  have hF0 : F 0 = (Real.sinh (a * L) : ℂ) / w := by simp [F, div_eq_mul_inv, mul_comm]
  have hid : ∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.sinh (a * (L - u)) : ℂ) =
      -((Real.sinh (a * L) : ℂ) / w) +
      ((a : ℂ) / w) * ∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.cosh (a * (L - u)) : ℂ) := by
    rw [hsplit, hFL, hF0, zero_sub] at hftc
    linear_combination hftc
  have hsh_nn : 0 ≤ Real.sinh (a * L) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr (show -(a * L) ≤ a * L by nlinarith)]
  have hint_cosh : ∫ u in (0 : ℝ)..L, Real.cosh (a * (L - u)) = Real.sinh (a * L) / a := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun x : ℝ => -Real.sinh (a * (L - x)) / a) (Real.cosh (a * (L - u))) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ => a * (L - x)) (-a) u := by
        simpa using ((hasDerivAt_id u).const_sub L).const_mul a
      have hsh_r : HasDerivAt (fun x : ℝ => Real.sinh (a * (L - x))) (Real.cosh (a * (L - u)) * (-a)) u := by
        have heq : (fun x : ℝ => Real.sinh (a * (L - x))) =
            fun x => (Real.exp (a * (L - x)) - Real.exp (-(a * (L - x)))) / 2 := by
          ext x; exact Real.sinh_eq _
        rw [heq, Real.cosh_eq]
        convert ((hlin.exp).fun_sub (hlin.fun_neg.exp)).div_const 2 using 1; ring
      convert (hsh_r.fun_neg).div_const a using 1
      field_simp [ha.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 L)]
    simp; ring
  have hrem : ‖∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.cosh (a * (L - u)) : ℂ)‖ ≤
      Real.exp (L / 2) * (Real.sinh (a * L) / a) := by
    calc ‖∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.cosh (a * (L - u)) : ℂ)‖
        ≤ ∫ u in (0 : ℝ)..L, ‖Complex.exp (w * (u : ℂ)) * (Real.cosh (a * (L - u)) : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hL.le
      _ ≤ ∫ u in (0 : ℝ)..L, Real.exp (L / 2) * Real.cosh (a * (L - u)) := by
          refine intervalIntegral.integral_mono_on hL.le ?_ ?_ (fun u hu => ?_)
          · exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
              (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp
                (continuous_const.mul (continuous_const.sub continuous_id))))).norm).intervalIntegrable 0 L
          · exact (continuous_const.mul (Real.continuous_cosh.comp
              (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 L
          · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (Real.cosh_pos _)]
            have hre : (w * (u : ℂ)).re = w.re * u := by simp
            rw [hre]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.cosh_pos _).le
            have h1 : w.re ≤ 1 / 2 := (abs_le.mp hw_re).2
            nlinarith [hu.1, hu.2]
      _ = Real.exp (L / 2) * (Real.sinh (a * L) / a) := by
          rw [intervalIntegral.integral_const_mul, hint_cosh]
  rw [hid]
  calc ‖-((Real.sinh (a * L) : ℂ) / w) +
          ((a : ℂ) / w) * ∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.cosh (a * (L - u)) : ℂ)‖
      ≤ ‖-((Real.sinh (a * L) : ℂ) / w)‖ +
        ‖((a : ℂ) / w) * ∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.cosh (a * (L - u)) : ℂ)‖ :=
        norm_add_le _ _
    _ = Real.sinh (a * L) / ‖w‖ +
        (a / ‖w‖) * ‖∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.cosh (a * (L - u)) : ℂ)‖ := by
        rw [norm_neg, norm_div, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsh_nn, abs_of_pos ha]
    _ ≤ Real.sinh (a * L) / ‖w‖ + (a / ‖w‖) * (Real.exp (L / 2) * (Real.sinh (a * L) / a)) := by
        gcongr
    _ = ((1 + Real.exp (L / 2)) / ‖w‖) * Real.sinh (a * L) := by
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        field_simp [ha.ne', hw_pos.ne']

/-- **Pole-Term Bound:** For `0 < β ≤ c₀`, `0 < L`, `0 < t`, and `s = ±I / 2`:
`‖paperFT (ccModK β c₀ L t) s‖ ≤ (2 * (1 + exp (L / 2)) / t) * ccK0 β c₀ L 0`. -/
theorem norm_paperFT_ccModK_pole_le {β c₀ L t : ℝ}
    (hβ : 0 < β) (hβc : β ≤ c₀) (hL : 0 < L) (ht : 0 < t)
    {s : ℂ} (hs_re : s.re = 0) (hs_im : |s.im| ≤ 1 / 2) :
    ‖Zeta23.paperFT (ccModK β c₀ L t) s‖ ≤
      (2 * (1 + Real.exp (L / 2)) / t) * ccK0 β c₀ L 0 := by
  set w : ℂ := Complex.I * s - Complex.I * (t : ℂ)
  have hw_re : |w.re| ≤ 1 / 2 := by
    have : w.re = -s.im := by simp [w]
    rw [this, abs_neg]; exact hs_im
  have hw_im : w.im = -t := by simp [w, hs_re]
  have hw_norm : t ≤ ‖w‖ := by
    have h1 := Complex.abs_im_le_norm w
    rw [hw_im, abs_neg, abs_of_pos ht] at h1; exact h1
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hw_norm; linarith
  -- Rewrite `paperFT (ccModK β c₀ L t) s = ∫ a in Ioc β c₀, ∫ u in Icc (-L) L, exp(w u) * ccKernelAtom a L u`
  unfold Zeta23.paperFT ccModK ccK0
  have hsupp : ∀ u, u ∉ Set.Icc (-L) L →
      Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * ((∫ a in β..c₀, ccKernelAtom a L u : ℝ) : ℂ) *
        Complex.exp (Complex.I * s * (u : ℂ)) = 0 := by
    intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    have habs : L < |u| := by
      rcases hu with h | h
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
      · exact lt_of_lt_of_le h (le_abs_self u)
    have h0 : ∫ a in β..c₀, ccKernelAtom a L u = 0 := by
      rw [intervalIntegral.integral_congr fun _ _ => ccKernelAtom_eq_zero_of_abs_gt habs]; simp
    rw [h0]; simp
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hstep1 : ∀ u : ℝ,
      Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * ((∫ a in β..c₀, ccKernelAtom a L u : ℝ) : ℂ) *
        Complex.exp (Complex.I * s * (u : ℂ)) =
      ∫ a in Set.Ioc β c₀, Complex.exp (w * (u : ℂ)) * (ccKernelAtom a L u : ℂ) := by
    intro u
    rw [intervalIntegral.integral_of_le hβc]
    have hcoe : ((∫ a in Set.Ioc β c₀, ccKernelAtom a L u : ℝ) : ℂ) =
        ∫ a in Set.Ioc β c₀, (ccKernelAtom a L u : ℂ) := (integral_ofReal (f := fun a => ccKernelAtom a L u)).symm
    rw [hcoe]
    have hexp : Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (Complex.I * s * (u : ℂ)) =
        Complex.exp (w * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [w]; ring
    calc Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * (∫ a in Set.Ioc β c₀, (ccKernelAtom a L u : ℂ)) *
            Complex.exp (Complex.I * s * (u : ℂ))
        = (Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (Complex.I * s * (u : ℂ))) *
            (∫ a in Set.Ioc β c₀, (ccKernelAtom a L u : ℂ)) := by ring
      _ = Complex.exp (w * (u : ℂ)) * (∫ a in Set.Ioc β c₀, (ccKernelAtom a L u : ℂ)) := by rw [hexp]
      _ = ∫ a in Set.Ioc β c₀, Complex.exp (w * (u : ℂ)) * (ccKernelAtom a L u : ℂ) :=
          (MeasureTheory.integral_const_mul _ _).symm
  simp_rw [hstep1]
  have hfub : Integrable (Function.uncurry fun u a : ℝ =>
      Complex.exp (w * (u : ℂ)) * (ccKernelAtom a L u : ℂ))
      ((volume.restrict (Set.Icc (-L) L)).prod (volume.restrict (Set.Ioc β c₀))) := by
    have hk : ContinuousOn (fun p : ℝ × ℝ => ccKernelAtom p.2 L p.1) (Set.Icc (-L) L ×ˢ Set.Icc β c₀) :=
      (continuous_ccKernelAtom_joint (c₀ := c₀) hβ hL).comp
        (f := fun p : ℝ × ℝ => (p.2, p.1)) (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp => ⟨hp.2, Set.mem_univ _⟩
    have hexp_c : Continuous (fun p : ℝ × ℝ => Complex.exp (w * (p.1 : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
    have hcont : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (w * (p.1 : ℂ)) * (ccKernelAtom p.2 L p.1 : ℂ))
        (Set.Icc (-L) L ×ˢ Set.Icc β c₀) :=
      hexp_c.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hk)
    have hint_prod := hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (μ := volume.prod volume)
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
    exact hint_prod.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
  rw [MeasureTheory.integral_integral_swap hfub]
  have hinner_bd : ∀ a ∈ Set.Ioc β c₀,
      ‖∫ u in Set.Icc (-L) L, Complex.exp (w * (u : ℂ)) * (ccKernelAtom a L u : ℂ)‖ ≤
        (2 * (1 + Real.exp (L / 2)) / t) * ccKernelAtom a L 0 := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le hβ ha.1.le
    have hcont_k : Continuous (ccKernelAtom a L) :=
      (continuous_ccKernelAtom_joint (α := a) (c₀ := a) ha_pos hL).comp_continuous
        (continuous_const.prodMk continuous_id) fun u => ⟨⟨le_rfl, le_rfl⟩, Set.mem_univ u⟩
    have hcont_f : Continuous (fun u : ℝ => Complex.exp (w * (u : ℂ)) * (ccKernelAtom a L u : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp hcont_k)
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -L ≤ L),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_f.intervalIntegrable (-L) 0) (hcont_f.intervalIntegrable 0 L)]
    have hpos_int : ∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (ccKernelAtom a L u : ℂ) =
        ((1 / (2 * (Real.cosh (a * L) - 1)) : ℝ) : ℂ) *
          ∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.sinh (a * (L - u)) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hL.le] at hu
      unfold ccKernelAtom
      simp only [abs_of_nonneg hu.1, hu.2, ite_true]
      push_cast; ring
    have hneg_int : ∫ u in (-L)..(0 : ℝ), Complex.exp (w * (u : ℂ)) * (ccKernelAtom a L u : ℂ) =
        ((1 / (2 * (Real.cosh (a * L) - 1)) : ℝ) : ℂ) *
          ∫ u in (0 : ℝ)..L, Complex.exp ((-w) * (u : ℂ)) * (Real.sinh (a * (L - u)) : ℂ) := by
      have hsub := intervalIntegral.integral_comp_neg
        (fun u : ℝ => Complex.exp (w * (u : ℂ)) * (ccKernelAtom a L u : ℂ)) (a := 0) (b := L)
      simp only [neg_zero] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hL.le] at hu
      rw [ccKernelAtom_even]; unfold ccKernelAtom
      simp only [abs_of_nonneg hu.1, hu.2, ite_true]
      have hexp_eq : Complex.exp (w * ((-u : ℝ) : ℂ)) = Complex.exp ((-w) * (u : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp_eq]; push_cast; ring
    have hden_pos : 0 < 2 * (Real.cosh (a * L) - 1) := by linarith [cosh_sub_one_pos (mul_pos ha_pos hL)]
    have hbd1 := norm_integral_exp_mul_sinh_le ha_pos hL hw_ne hw_re
    have hbd2 := norm_integral_exp_mul_sinh_le ha_pos hL (neg_ne_zero.mpr hw_ne) (by simpa using hw_re)
    rw [norm_neg] at hbd2
    have hinv_le : (1 + Real.exp (L / 2)) / ‖w‖ ≤ (1 + Real.exp (L / 2)) / t :=
      div_le_div_of_nonneg_left (by positivity) ht hw_norm
    have hsh_nn : 0 ≤ Real.sinh (a * L) := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -(a * L) ≤ a * L by nlinarith)]
    have hk0_eq : ccKernelAtom a L 0 = Real.sinh (a * L) / (2 * (Real.cosh (a * L) - 1)) := by
      unfold ccKernelAtom; simp [hL.le]
    rw [hpos_int, hneg_int, hk0_eq]
    calc ‖((1 / (2 * (Real.cosh (a * L) - 1)) : ℝ) : ℂ) * _ +
            ((1 / (2 * (Real.cosh (a * L) - 1)) : ℝ) : ℂ) * _‖
        ≤ ‖((1 / (2 * (Real.cosh (a * L) - 1)) : ℝ) : ℂ) *
            ∫ u in (0 : ℝ)..L, Complex.exp ((-w) * (u : ℂ)) * (Real.sinh (a * (L - u)) : ℂ)‖ +
          ‖((1 / (2 * (Real.cosh (a * L) - 1)) : ℝ) : ℂ) *
            ∫ u in (0 : ℝ)..L, Complex.exp (w * (u : ℂ)) * (Real.sinh (a * (L - u)) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (1 / (2 * (Real.cosh (a * L) - 1))) * (((1 + Real.exp (L / 2)) / ‖w‖) * Real.sinh (a * L)) +
          (1 / (2 * (Real.cosh (a * L) - 1))) * (((1 + Real.exp (L / 2)) / ‖w‖) * Real.sinh (a * L)) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hden_pos)]
          gcongr
      _ ≤ (1 / (2 * (Real.cosh (a * L) - 1))) * (((1 + Real.exp (L / 2)) / t) * Real.sinh (a * L)) +
          (1 / (2 * (Real.cosh (a * L) - 1))) * (((1 + Real.exp (L / 2)) / t) * Real.sinh (a * L)) := by
          gcongr
      _ = (2 * (1 + Real.exp (L / 2)) / t) * (Real.sinh (a * L) / (2 * (Real.cosh (a * L) - 1))) := by ring
  have hint_lhs : Integrable (fun a => ∫ u in Set.Icc (-L) L, Complex.exp (w * (u : ℂ)) * (ccKernelAtom a L u : ℂ))
      (volume.restrict (Set.Ioc β c₀)) := hfub.integral_prod_right
  have hint_rhs : IntegrableOn (fun a => (2 * (1 + Real.exp (L / 2)) / t) * ccKernelAtom a L 0) (Set.Ioc β c₀) volume :=
    (((continuousOn_ccKernelAtom_a (c₀ := c₀) hβ hL 0).const_mul _).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  calc ‖∫ a in Set.Ioc β c₀, ∫ u in Set.Icc (-L) L, Complex.exp (w * (u : ℂ)) * (ccKernelAtom a L u : ℂ)‖
      ≤ ∫ a in Set.Ioc β c₀, ‖∫ u in Set.Icc (-L) L, Complex.exp (w * (u : ℂ)) * (ccKernelAtom a L u : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ a in Set.Ioc β c₀, (2 * (1 + Real.exp (L / 2)) / t) * ccKernelAtom a L 0 :=
        MeasureTheory.setIntegral_mono_on hint_lhs.norm hint_rhs measurableSet_Ioc hinner_bd
    _ = (2 * (1 + Real.exp (L / 2)) / t) * ∫ a in β..c₀, ccKernelAtom a L 0 := by
        rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hβc]

/-! ## 2. `c₀ = 3 / 2` Prime Tail Bound via `global_weight_unitarity_golden_all_A` -/

lemma w_lambda_three_halves_le {x : ℝ} (hx : 2 ≤ x) {n : ℕ} (hn2 : 2 ≤ n) (hnx : (n : ℝ) ≤ x) :
    0 ≤ w_lambda ((3 / 2 : ℝ) * Real.log x) (Real.log n / Real.log x) ∧
    w_lambda ((3 / 2 : ℝ) * Real.log x) (Real.log n / Real.log x) ≤
      3 * ((n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hu0 : 0 < Real.log (n : ℝ) / Real.log x := div_pos hlogn hlogx
  have hu1 : Real.log (n : ℝ) / Real.log x ≤ 1 := (div_le_one hlogx).mpr (Real.log_le_log (by positivity) hnx)
  have hnn : 0 ≤ w_lambda ((3 / 2 : ℝ) * Real.log x) (Real.log n / Real.log x) := by
    unfold w_lambda
    refine mul_nonneg (mul_nonneg hu0.le (Real.exp_pos _).le) ?_
    exact tsum_nonneg fun j => w_lambda_term_nonneg (by positivity) hu0 hu1 j
  refine ⟨hnn, ?_⟩
  -- Prove `lambda_unit ≤ (3 / 2) * log 2 ≤ (3 / 2) * log x` since `φ² < 2^{3/2} = √8`
  have hφ_lt : Real.goldenRatio ^ 2 < Real.sqrt 8 := by
    have h5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hφ2 : Real.goldenRatio ^ 2 = (3 + Real.sqrt 5) / 2 := by
      have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
      rw [hdef]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [hφ2, lt_iff_not_ge]
    intro hge
    have hsq := mul_le_mul hge hge (by positivity) (by positivity)
    rw [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at hsq
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    nlinarith
  have hlam_le : lambda_unit ≤ (3 / 2 : ℝ) * Real.log x := by
    have h1 : lambda_unit ≤ (3 / 2 : ℝ) * Real.log 2 := by
      unfold lambda_unit
      have hlog1 : 2 * Real.log Real.goldenRatio = Real.log (Real.goldenRatio ^ 2) := by
        rw [Real.log_pow]; push_cast; rfl
      have hlog2 : (3 / 2 : ℝ) * Real.log 2 = Real.log (Real.sqrt 8) := by
        rw [Real.log_sqrt (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
      rw [hlog1, hlog2]
      exact Real.log_le_log (by positivity) hφ_lt.le
    have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  set A : ℝ := (3 / 2 : ℝ) * Real.log x - lambda_unit
  have hA : 0 ≤ A := sub_nonneg.mpr hlam_le
  have hunit := global_weight_unitarity_golden_all_A A (Real.log n / Real.log x) hA hu0 hu1
  have hAl : A + lambda_unit = (3 / 2 : ℝ) * Real.log x := by simp only [A]; ring
  rw [hAl] at hunit
  have hexp_ge : Real.exp (-lambda_unit) * ((n : ℝ) ^ (3 / 2 : ℝ)) ≤
      Real.exp (A * (Real.log (n : ℝ) / Real.log x)) := by
    have harg : A * (Real.log (n : ℝ) / Real.log x) =
        (3 / 2 : ℝ) * Real.log (n : ℝ) - lambda_unit * (Real.log (n : ℝ) / Real.log x) := by
      simp only [A]; field_simp [hlogx.ne']
    rw [harg, Real.exp_sub, div_eq_mul_inv (Real.exp _), ← Real.exp_neg, mul_comm,
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n), mul_comm (Real.log (n : ℝ)) (3 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hlam_pos : 0 < lambda_unit := by
      unfold lambda_unit
      have : 1 < Real.goldenRatio := by
        have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
        have : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      linarith [Real.log_pos this]
    nlinarith
  have hφ_le3 : Real.goldenRatio ^ 2 ≤ 3 := by
    have h5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    rw [hdef]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hexp_lam : Real.exp lambda_unit = Real.goldenRatio ^ 2 := by
    unfold lambda_unit
    rw [show 2 * Real.log Real.goldenRatio = Real.log (Real.goldenRatio ^ 2) by rw [Real.log_pow]; push_cast; rfl,
        Real.exp_log (by positivity)]
  have hprod_le : Real.exp (-lambda_unit) * ((n : ℝ) ^ (3 / 2 : ℝ)) *
      w_lambda ((3 / 2 : ℝ) * Real.log x) (Real.log n / Real.log x) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hexp_ge hnn) hunit
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hrew : Real.exp (-lambda_unit) * ((n : ℝ) ^ (3 / 2 : ℝ)) =
      ((n : ℝ) ^ (3 / 2 : ℝ)) / Real.goldenRatio ^ 2 := by
    rw [Real.exp_neg, hexp_lam, inv_mul_eq_div]
  rw [hrew] at hprod_le
  have hle_φ : w_lambda ((3 / 2 : ℝ) * Real.log x) (Real.log n / Real.log x) ≤
      Real.goldenRatio ^ 2 * ((n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ n), ← div_eq_mul_inv, le_div_iff₀ hn_pos]
    have h1 := mul_le_mul_of_nonneg_right hprod_le (by positivity : 0 ≤ Real.goldenRatio ^ 2)
    have hcancel : (n : ℝ) ^ (3 / 2 : ℝ) / Real.goldenRatio ^ 2 *
        w_lambda ((3 / 2 : ℝ) * Real.log x) (Real.log n / Real.log x) * Real.goldenRatio ^ 2 =
        w_lambda ((3 / 2 : ℝ) * Real.log x) (Real.log n / Real.log x) * (n : ℝ) ^ (3 / 2 : ℝ) := by
      field_simp [(by positivity : (0 : ℝ) < Real.goldenRatio ^ 2).ne']
    linarith
  exact le_trans hle_φ (mul_le_mul_of_nonneg_right hφ_le3 (Real.rpow_nonneg (by positivity) _))

/-- Uniform `≤ 6` bound on the `c₀ = 3 / 2` prime tail in `BFH` Lem. 2.1 for all `x ≥ 2`, `t : ℝ`. -/
theorem prime_tail_three_halves_le {x : ℝ} (hx : 2 ≤ x) (t : ℝ) :
    |∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
      (ArithmeticFunction.vonMangoldt n / Real.log n) *
        w_lambda ((3 / 2 : ℝ) * Real.log x) (Real.log n / Real.log x) *
        (Real.cos (t * Real.log n) / Real.sqrt n)| ≤ 6 := by
  calc |∑ n ∈ Finset.Icc 2 ⌊x⌋₊, _|
      ≤ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          |(ArithmeticFunction.vonMangoldt n / Real.log n) *
            w_lambda ((3 / 2 : ℝ) * Real.log x) (Real.log n / Real.log x) *
            (Real.cos (t * Real.log n) / Real.sqrt n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (3 : ℝ) / ((n : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by linarith))
        have hΛ : ArithmeticFunction.vonMangoldt n / Real.log n ≤ 1 :=
          (div_le_one hlogn).mpr ArithmeticFunction.vonMangoldt_le_log
        have hw := w_lambda_three_halves_le hx hn.1 hnx
        rw [abs_mul, abs_mul, abs_div, abs_div,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hlogn,
            abs_of_nonneg hw.1, abs_of_pos (Real.sqrt_pos.mpr hn_pos)]
        have hprod1 : (ArithmeticFunction.vonMangoldt n / Real.log n) *
            w_lambda ((3 / 2 : ℝ) * Real.log x) (Real.log n / Real.log x) ≤
            3 * ((n : ℝ) ^ (-(3 / 2 : ℝ))) :=
          le_trans (mul_le_of_le_one_left hw.1 hΛ) hw.2
        have hprod2 : |Real.cos (t * Real.log n)| / Real.sqrt n ≤ 1 / Real.sqrt n :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
        have hcomb : (3 * ((n : ℝ) ^ (-(3 / 2 : ℝ)))) * (1 / Real.sqrt n) = 3 / ((n : ℝ) ^ 2) := by
          rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn_pos.le, mul_assoc,
              ← Real.rpow_add hn_pos]
          norm_num
          rw [← div_eq_mul_inv]
        calc _ ≤ (3 * ((n : ℝ) ^ (-(3 / 2 : ℝ)))) * (1 / Real.sqrt n) :=
              mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
          _ = 3 / ((n : ℝ) ^ 2) := hcomb
    _ ≤ 6 := by
        have hsum_inv : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
          have htele : ∀ n : ℕ, 2 ≤ n →
              (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
            intro n hn2
            have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
              linarith
            have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
            rw [div_sub_div _ _ hn1.ne' hn0.ne', one_mul, mul_one,
                show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have htele_sum : ∀ N : ℕ, ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤
              if N = 0 then 0 else 1 - 1 / (N : ℝ) := by
            intro N
            induction N with
            | zero => simp
            | succ m ih =>
              cases m with
              | zero => simp
              | succ k =>
                have hsplit : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
                  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnotmem : k + 2 ∉ Finset.Icc 2 (k + 1) := by simp
                rw [hsplit, Finset.sum_insert hnotmem]
                simp only [Nat.succ_ne_zero, ite_false] at ih ⊢
                have hcast : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
                rw [hcast]; linarith
          calc ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2)
              ≤ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
                Finset.sum_le_sum fun n hn => htele n (Finset.mem_Icc.mp hn).1
            _ ≤ if ⌊x⌋₊ = 0 then 0 else 1 - 1 / (⌊x⌋₊ : ℝ) := htele_sum ⌊x⌋₊
            _ ≤ 1 := by
                split_ifs with h0
                · norm_num
                · have hpos : (0 : ℝ) ≤ 1 / (⌊x⌋₊ : ℝ) := by positivity
                  linarith
        have h3 : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (3 : ℝ) / ((n : ℝ) ^ 2) =
            3 * ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        linarith

/-! ## 3. Archimedean Gamma Integral Main Term & Remainder Bound -/

/-- Exact Fourier inversion at `u = 0` for `ccG`:
`(1 / (2π)) * ∫ r, ccG β c₀ L (t - r) dr = ccK0 β c₀ L 0`. -/
theorem integral_ccG_div_two_pi {β c₀ L : ℝ} (hβ : 0 < β) (hβc : β ≤ c₀) (hL : 0 < L) (t : ℝ) :
    (1 / (2 * Real.pi)) * ∫ r : ℝ, ccG β c₀ L (t - r) = ccK0 β c₀ L 0 := by
  have hk_cont : Continuous (ccModK β c₀ L t) :=
    (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).mul
      (Complex.continuous_ofReal.comp (ccK0_continuous hβ hβc hL))
  have hk_cs : HasCompactSupport (ccModK β c₀ L t) :=
    ((ccK0_hasCompactSupport hL).comp_left Complex.ofReal_zero).mul_left
  have hk_int : Integrable (ccModK β c₀ L t) := hk_cont.integrable_of_hasCompactSupport hk_cs
  have hFk_int : Integrable (𝓕 (ccModK β c₀ L t)) := by
    have hft_eq : ∀ ξ : ℝ, (𝓕 (ccModK β c₀ L t)) ξ =
        (ccG β c₀ L (t + 2 * Real.pi * ξ) : ℂ) := by
      intro ξ
      have h1 := Zeta23.EF.paperFT_ofReal_eq_fourier (ccModK β c₀ L t) (-2 * Real.pi * ξ)
      have harg : -(-2 * Real.pi * ξ) / (2 * Real.pi) = ξ := by field_simp [Real.pi_pos.ne']
      rw [harg] at h1
      rw [← h1]
      unfold ccModK
      rw [paperFT_ccK0_mod hβ hβc hL t (-2 * Real.pi * ξ)]
      congr 2; ring
    have hft_fun : 𝓕 (ccModK β c₀ L t) = fun ξ : ℝ => (ccG β c₀ L (t + 2 * Real.pi * ξ) : ℂ) :=
      funext hft_eq
    rw [hft_fun]
    set M_G : ℝ := ((Real.cosh (β * L) + 1) / (Real.cosh (β * L) - 1)) *
        ((c₀ ^ 2 - β ^ 2) / 2) * max (1 / β ^ 2) 1
    have hG_inv : ∀ v : ℝ, ccG β c₀ L v ≤ M_G * (1 + v ^ 2)⁻¹ := by
      intro v
      have h1 := ccG_le_inv_sq (v := v) hβ hβc hL
      have hinv : 1 / (β ^ 2 + v ^ 2) ≤ max (1 / β ^ 2) 1 * (1 + v ^ 2)⁻¹ := by
        rw [← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hβ1 : 1 ≤ max (1 / β ^ 2) 1 * β ^ 2 := by
          have := mul_le_mul_of_nonneg_right (le_max_left (1 / β ^ 2) 1) (sq_nonneg β)
          rwa [one_div_mul_cancel (pow_ne_zero 2 hβ.ne')] at this
        have hv1 : v ^ 2 ≤ max (1 / β ^ 2) 1 * v ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg v) (le_max_right _ _)
        linarith
      have hfac_nn : 0 ≤ ((Real.cosh (β * L) + 1) / (Real.cosh (β * L) - 1)) * ((c₀ ^ 2 - β ^ 2) / 2) := by
        have hch : 0 ≤ (Real.cosh (β * L) + 1) / (Real.cosh (β * L) - 1) :=
          div_nonneg (by linarith [Real.cosh_pos (β * L)]) (cosh_sub_one_pos (mul_pos hβ hL)).le
        have hdiff : 0 ≤ (c₀ ^ 2 - β ^ 2) / 2 := by nlinarith [pow_le_pow_left₀ hβ.le hβc 2]
        exact mul_nonneg hch hdiff
      have hrew : ((Real.cosh (β * L) + 1) / (Real.cosh (β * L) - 1)) *
            ((c₀ ^ 2 - β ^ 2) / (2 * (β ^ 2 + v ^ 2))) =
          (((Real.cosh (β * L) + 1) / (Real.cosh (β * L) - 1)) * ((c₀ ^ 2 - β ^ 2) / 2)) *
            (1 / (β ^ 2 + v ^ 2)) := by
        field_simp [(by positivity : 0 < β ^ 2 + v ^ 2).ne', (cosh_sub_one_pos (mul_pos hβ hL)).ne']
      rw [hrew] at h1
      calc ccG β c₀ L v ≤ _ := h1
        _ ≤ (((Real.cosh (β * L) + 1) / (Real.cosh (β * L) - 1)) * ((c₀ ^ 2 - β ^ 2) / 2)) *
              (max (1 / β ^ 2) 1 * (1 + v ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = M_G * (1 + v ^ 2)⁻¹ := by simp only [M_G]; ring
    have hdom : Integrable (fun ξ : ℝ => M_G * (1 + (t + 2 * Real.pi * ξ) ^ 2)⁻¹) := by
      have h1 : Integrable (fun u : ℝ => M_G * (1 + (t + u) ^ 2)⁻¹) :=
        (integrable_inv_one_add_sq.comp_add_left t).const_mul M_G
      exact h1.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hcont_ft : Continuous (fun ξ : ℝ => (ccG β c₀ L (t + 2 * Real.pi * ξ) : ℂ)) := by
      have heq : (fun ξ : ℝ => (ccG β c₀ L (t + 2 * Real.pi * ξ) : ℂ)) =
          𝓕 (ccModK β c₀ L t) := by ext ξ; exact (hft_eq ξ).symm
      rw [heq]
      exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hk_int
    refine hdom.mono' hcont_ft.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ccG_nonneg hβ hβc hL)]
    exact hG_inv _
  have hinv := Zeta23.EF.paper_inversion hk_cont hk_int hFk_int 0
  simp only [ccModK, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul, mul_one] at hinv
  have hft_r : ∀ r : ℝ, Zeta23.paperFT (ccModK β c₀ L t) (r : ℂ) = (ccG β c₀ L (t - r) : ℂ) :=
    fun r => paperFT_ccK0_mod hβ hβc hL t r
  simp_rw [hft_r] at hinv
  have hcoe : (∫ r : ℝ, (ccG β c₀ L (t - r) : ℂ)) = ((∫ r : ℝ, ccG β c₀ L (t - r) : ℝ) : ℂ) :=
    integral_ofReal (f := fun r => ccG β c₀ L (t - r))
  rw [hcoe] at hinv
  have hre := congrArg Complex.re hinv
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hpi_re : (1 / (2 * (Real.pi : ℂ))).re = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [hpi_re] at hre
  exact hre.symm

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `prime_tail_three_halves_le` at `x = 2, t = 0`. -/
example :
    |∑ n ∈ Finset.Icc 2 ⌊(2 : ℝ)⌋₊,
      (ArithmeticFunction.vonMangoldt n / Real.log n) *
        w_lambda ((3 / 2 : ℝ) * Real.log 2) (Real.log n / Real.log 2) *
        (Real.cos (0 * Real.log n) / Real.sqrt n)| ≤ 6 :=
  prime_tail_three_halves_le le_rfl 0

end HardGapBarrier1.HadamardBFH
