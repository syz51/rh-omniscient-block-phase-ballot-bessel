/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.BFHMomentsDiscAndReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# companion-result Seam (c) — Uniform Carneiro–Chandee Kernel & Archimedean Remainder (`BFHArchimedeanUniform`)

Removes the `lam_min` restriction from `HardGapBarrier1.HadamardBFH.archimedean_ccG_integral_le`:
1. `ccG_le_log_three_div_two_mul`: `ccG β (3/2) L v ≤ log (3 / (2 β))` for ALL `v ∈ ℝ`.
2. `ccG_le_div_sq_uniform`: `ccG β (3/2) L v ≤ (2 + (4 / L²) * log (3 / (2 β))) / v²` for `v ≠ 0`.
3. `ccG_le_eighty_log_div_one_add_sq`: `ccG β (3/2) (log x) v ≤ (80 * log t) / (1 + v²)` for ALL `v ∈ ℝ`.
4. `archimedean_ccG_integral_uniform_le`: universal constant `C_arch > 0` (NO `lam_min`!) for
   `12 ≤ t`, `2 ≤ x ≤ t`, `1 / t ≤ β ≤ 3 / 2`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MicroWindow.SeamC

noncomputable section

/-! ## 1. Elementary Inequalities & Uniform Pointwise `ccG` Bounds -/

private lemma cosh_sub_one_ge_half_sq {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 / 2 ≤ Real.cosh y - 1 := by
  have hsinh : ∀ u : ℝ, 0 ≤ u → u ≤ Real.sinh u := fun u hu => by
    rw [Real.sinh_eq]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun x : ℝ => Real.exp x - Real.exp (-x) - 2 * x)
          (Real.exp s + Real.exp (-s) - 2) s := fun s _ => by
      have hd1 : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp s) s := Real.hasDerivAt_exp s
      have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      have hd3 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      convert (hd1.fun_sub hd2).fun_sub hd3 using 1; ring
    have hcont : Continuous (fun s : ℝ => Real.exp s + Real.exp (-s) - 2) :=
      (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)).sub continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 u)
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..u, (Real.exp s + Real.exp (-s) - 2) :=
      intervalIntegral.integral_nonneg hu fun s _ => by
        have hsq : 0 ≤ (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 := sq_nonneg _
        have he1 : Real.exp (s / 2) ^ 2 = Real.exp s := by rw [sq, ← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-(s / 2)) ^ 2 = Real.exp (-s) := by rw [sq, ← Real.exp_add]; congr 1; ring
        have he3 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
    simp only [neg_zero, Real.exp_zero, sub_self, mul_zero, sub_zero] at hftc
    linarith
  have hderiv2 : ∀ s ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun x : ℝ => Real.cosh x - 1 - x ^ 2 / 2) (Real.sinh s - s) s := fun s _ => by
    have hd1 : HasDerivAt (fun x : ℝ => Real.cosh x) (Real.sinh s) s := by
      have heq : (fun x : ℝ => Real.cosh x) = fun x => (Real.exp x + Real.exp (-x)) / 2 := by
        ext x; exact Real.cosh_eq x
      rw [heq, Real.sinh_eq]
      have hda : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp s) s := Real.hasDerivAt_exp s
      have hdb : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      convert (hda.fun_add hdb).div_const 2 using 1
    have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
      convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
    exact (hd1.sub_const 1).fun_sub hd2
  have hcont2 : Continuous (fun s : ℝ => Real.sinh s - s) := Real.continuous_sinh.sub continuous_id
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 (hcont2.intervalIntegrable 0 y)
  have hnn2 : 0 ≤ ∫ s in (0 : ℝ)..y, (Real.sinh s - s) :=
    intervalIntegral.integral_nonneg hy fun s hs => sub_nonneg.mpr (hsinh s hs.1)
  simp only [Real.cosh_zero, sub_self, zero_pow two_ne_zero, zero_div, sub_zero] at hftc2
  linarith

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  suffices h : ∀ u : ℝ, 0 ≤ u → 1 - Real.cos u ≤ u ^ 2 / 2 by
    rcases le_total 0 θ with hθ | hθ
    · exact h θ hθ
    · have := h (-θ) (by linarith)
      rwa [Real.cos_neg, neg_sq] at this
  intro u hu
  have hsin : ∀ s : ℝ, 0 ≤ s → Real.sin s ≤ s := fun s hs => by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) s, HasDerivAt (fun t : ℝ => t - Real.sin t) (1 - Real.cos x) x :=
      fun x _ => (hasDerivAt_id x).fun_sub (Real.hasDerivAt_sin x)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub Real.continuous_cos).intervalIntegrable 0 s)
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..s, (1 - Real.cos x) :=
      intervalIntegral.integral_nonneg hs fun x _ => sub_nonneg.mpr (Real.cos_le_one x)
    simp only [Real.sin_zero, sub_self, sub_zero] at hftc
    linarith
  have hd2 : ∀ x ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun t : ℝ => t ^ 2 / 2 - (1 - Real.cos t)) (x - Real.sin x) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x) using 1; ring
    exact h1.fun_sub h2
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
    ((continuous_id.sub Real.continuous_sin).intervalIntegrable 0 u)
  have hnn2 : 0 ≤ ∫ x in (0 : ℝ)..u, (x - Real.sin x) :=
    intervalIntegral.integral_nonneg hu fun x hx => sub_nonneg.mpr (hsin x hx.1)
  simp only [zero_pow two_ne_zero, zero_div, Real.cos_zero, sub_self, sub_zero] at hftc2
  linarith

/-- Uniform pointwise bound on `ccPoissonMajorant`: `≤ 1 / a` for ALL `a > 0, L > 0, v ∈ ℝ`. -/
lemma ccPoissonMajorant_le_inv {a L v : ℝ} (ha : 0 < a) (hL : 0 < L) :
    ccPoissonMajorant a L v ≤ 1 / a := by
  unfold ccPoissonMajorant
  have hden : 0 < Real.cosh (a * L) - 1 := cosh_sub_one_pos (mul_pos ha hL)
  have hcosh_ge : (a * L) ^ 2 / 2 ≤ Real.cosh (a * L) - 1 := cosh_sub_one_ge_half_sq (mul_pos ha hL).le
  have hcos_le : 1 - Real.cos (v * L) ≤ (v * L) ^ 2 / 2 := one_sub_cos_le_half_sq (v * L)
  have hnum_eq : (Real.cosh (a * L) - Real.cos (v * L)) / (Real.cosh (a * L) - 1) =
      1 + (1 - Real.cos (v * L)) / (Real.cosh (a * L) - 1) := by
    field_simp [hden.ne']; ring
  rw [hnum_eq]
  have hfrac_le : (1 - Real.cos (v * L)) / (Real.cosh (a * L) - 1) ≤ v ^ 2 / a ^ 2 := by
    calc (1 - Real.cos (v * L)) / (Real.cosh (a * L) - 1)
        ≤ ((v * L) ^ 2 / 2) / ((a * L) ^ 2 / 2) :=
          div_le_div₀ (by positivity) hcos_le (by positivity) hcosh_ge
      _ = v ^ 2 / a ^ 2 := by field_simp [ha.ne', hL.ne']
  have h1 : 1 + (1 - Real.cos (v * L)) / (Real.cosh (a * L) - 1) ≤ (a ^ 2 + v ^ 2) / a ^ 2 := by
    have : 1 + v ^ 2 / a ^ 2 = (a ^ 2 + v ^ 2) / a ^ 2 := by field_simp [ha.ne']
    linarith
  calc (a / (a ^ 2 + v ^ 2)) * (1 + (1 - Real.cos (v * L)) / (Real.cosh (a * L) - 1))
      ≤ (a / (a ^ 2 + v ^ 2)) * ((a ^ 2 + v ^ 2) / a ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg ha.le (by positivity))
    _ = 1 / a := by field_simp [ha.ne', (by positivity : (0 : ℝ) < a ^ 2 + v ^ 2).ne']

/-- Uniform pointwise decay on `ccPoissonMajorant`: `≤ (a + 4 / (a L²)) / v²` for `v ≠ 0`. -/
lemma ccPoissonMajorant_le_div_sq {a L v : ℝ} (ha : 0 < a) (hL : 0 < L) (hv : v ≠ 0) :
    ccPoissonMajorant a L v ≤ (a + 4 / (a * L ^ 2)) / v ^ 2 := by
  unfold ccPoissonMajorant
  have hden : 0 < Real.cosh (a * L) - 1 := cosh_sub_one_pos (mul_pos ha hL)
  have hcosh_ge : (a * L) ^ 2 / 2 ≤ Real.cosh (a * L) - 1 := cosh_sub_one_ge_half_sq (mul_pos ha hL).le
  have hnum_eq : (Real.cosh (a * L) - Real.cos (v * L)) / (Real.cosh (a * L) - 1) =
      1 + (1 - Real.cos (v * L)) / (Real.cosh (a * L) - 1) := by
    field_simp [hden.ne']; ring
  rw [hnum_eq]
  have hfrac_le : (1 - Real.cos (v * L)) / (Real.cosh (a * L) - 1) ≤ 4 / (a * L) ^ 2 := by
    calc (1 - Real.cos (v * L)) / (Real.cosh (a * L) - 1)
        ≤ 2 / ((a * L) ^ 2 / 2) :=
          div_le_div₀ (by norm_num) (by linarith [Real.neg_one_le_cos (v * L)]) (by positivity) hcosh_ge
      _ = 4 / (a * L) ^ 2 := by field_simp [(mul_pos ha hL).ne']; ring
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have h1 : a / (a ^ 2 + v ^ 2) ≤ a / v ^ 2 :=
    div_le_div_of_nonneg_left ha.le hv2 (by linarith [sq_nonneg a])
  have hfac_nn : 0 ≤ 1 + (1 - Real.cos (v * L)) / (Real.cosh (a * L) - 1) :=
    add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) hden.le)
  calc (a / (a ^ 2 + v ^ 2)) * (1 + (1 - Real.cos (v * L)) / (Real.cosh (a * L) - 1))
      ≤ (a / v ^ 2) * (1 + 4 / (a * L) ^ 2) :=
        mul_le_mul h1 (by linarith) hfac_nn (by positivity)
    _ = (a + 4 / (a * L ^ 2)) / v ^ 2 := by field_simp [ha.ne', hL.ne', hv2.ne']

private lemma continuousOn_ccPoissonMajorant_a {β L v : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    ContinuousOn (fun a : ℝ => ccPoissonMajorant a L v) (Set.Icc β (3 / 2)) := by
  unfold ccPoissonMajorant
  refine ContinuousOn.mul ?_ ?_
  · refine continuousOn_id.div (continuousOn_id.pow 2 |>.add continuousOn_const) fun a ha => ?_
    have ha_pos : 0 < a := lt_of_lt_of_le hβ ha.1
    exact (by positivity : (0 : ℝ) < a ^ 2 + v ^ 2).ne'
  · refine ((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousOn.div
      ((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousOn fun a ha => ?_
    exact (cosh_sub_one_pos (mul_pos (lt_of_lt_of_le hβ ha.1) hL)).ne'

/-- **Uniform Pointwise Bound 1 on `ccG`:** `ccG β (3/2) L v ≤ log (3 / (2 β))` for ALL `v ∈ ℝ`. -/
lemma ccG_le_log_three_div_two_mul {β L v : ℝ} (hβ : 0 < β) (hβ32 : β ≤ 3 / 2) (hL : 0 < L) :
    ccG β (3 / 2) L v ≤ Real.log (3 / (2 * β)) := by
  unfold ccG
  have hint1 : IntervalIntegrable (fun a : ℝ => ccPoissonMajorant a L v) volume β (3 / 2) :=
    (continuousOn_ccPoissonMajorant_a hβ hL).intervalIntegrable_of_Icc hβ32
  have hcont_inv : ContinuousOn (fun a : ℝ => (1 : ℝ) / a) (Set.Icc β (3 / 2)) :=
    continuousOn_const.div continuousOn_id fun a ha => (lt_of_lt_of_le hβ ha.1).ne'
  have hint2 : IntervalIntegrable (fun a : ℝ => (1 : ℝ) / a) volume β (3 / 2) :=
    hcont_inv.intervalIntegrable_of_Icc hβ32
  have hle := intervalIntegral.integral_mono_on hβ32 hint1 hint2 fun a ha =>
    ccPoissonMajorant_le_inv (lt_of_lt_of_le hβ ha.1) hL
  have heval : ∫ a in β..(3 / 2 : ℝ), (1 : ℝ) / a = Real.log (3 / (2 * β)) := by
    have hd : ∀ a ∈ Set.uIcc β (3 / 2 : ℝ), HasDerivAt Real.log ((1 : ℝ) / a) a := fun a ha => by
      rw [Set.uIcc_of_le hβ32] at ha
      simpa [one_div] using Real.hasDerivAt_log (lt_of_lt_of_le hβ ha.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2,
      ← Real.log_div (by norm_num) hβ.ne']
    congr 1; ring
  linarith

/-- **Uniform Pointwise Bound 2 on `ccG`:**
`ccG β (3/2) L v ≤ (2 + (4 / L²) * log (3 / (2 β))) / v²` for all `v ≠ 0`. -/
lemma ccG_le_div_sq_uniform {β L v : ℝ} (hβ : 0 < β) (hβ32 : β ≤ 3 / 2) (hL : 0 < L) (hv : v ≠ 0) :
    ccG β (3 / 2) L v ≤ (2 + (4 / L ^ 2) * Real.log (3 / (2 * β))) / v ^ 2 := by
  unfold ccG
  have hint1 : IntervalIntegrable (fun a : ℝ => ccPoissonMajorant a L v) volume β (3 / 2) :=
    (continuousOn_ccPoissonMajorant_a hβ hL).intervalIntegrable_of_Icc hβ32
  have hint_a : IntervalIntegrable (fun a : ℝ => a) volume β (3 / 2) := continuous_id.intervalIntegrable _ _
  have hcont_inv : ContinuousOn (fun a : ℝ => (1 : ℝ) / a) (Set.Icc β (3 / 2)) :=
    continuousOn_const.div continuousOn_id fun a ha => (lt_of_lt_of_le hβ ha.1).ne'
  have hint_inv : IntervalIntegrable (fun a : ℝ => (1 : ℝ) / a) volume β (3 / 2) :=
    hcont_inv.intervalIntegrable_of_Icc hβ32
  have hint2 : IntervalIntegrable (fun a : ℝ => (a + 4 / (a * L ^ 2)) / v ^ 2) volume β (3 / 2) := by
    have heq : (fun a : ℝ => (a + 4 / (a * L ^ 2)) / v ^ 2) =
        fun a => (1 / v ^ 2) * (a + (4 / L ^ 2) * (1 / a)) := by ext a; ring
    rw [heq]; exact (hint_a.add (hint_inv.const_mul _)).const_mul _
  have hle := intervalIntegral.integral_mono_on hβ32 hint1 hint2 fun a ha =>
    ccPoissonMajorant_le_div_sq (lt_of_lt_of_le hβ ha.1) hL hv
  have heval_a : ∫ a in β..(3 / 2 : ℝ), a = ((3 / 2 : ℝ) ^ 2 - β ^ 2) / 2 := by
    have hd : ∀ a ∈ Set.uIcc β (3 / 2 : ℝ), HasDerivAt (fun x : ℝ => x ^ 2 / 2) a a := fun a _ => by
      convert (hasDerivAt_pow 2 a).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_a]; ring
  have heval_inv : ∫ a in β..(3 / 2 : ℝ), (1 : ℝ) / a = Real.log (3 / (2 * β)) := by
    have hd : ∀ a ∈ Set.uIcc β (3 / 2 : ℝ), HasDerivAt Real.log ((1 : ℝ) / a) a := fun a ha => by
      rw [Set.uIcc_of_le hβ32] at ha
      simpa [one_div] using Real.hasDerivAt_log (lt_of_lt_of_le hβ ha.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_inv,
      ← Real.log_div (by norm_num) hβ.ne']
    congr 1; ring
  have h2_eq : ∫ a in β..(3 / 2 : ℝ), (a + 4 / (a * L ^ 2)) / v ^ 2 =
      ((((3 / 2 : ℝ) ^ 2 - β ^ 2) / 2) + (4 / L ^ 2) * Real.log (3 / (2 * β))) / v ^ 2 := by
    have heq : (fun a : ℝ => (a + 4 / (a * L ^ 2)) / v ^ 2) =
        fun a => (1 / v ^ 2) * (a + (4 / L ^ 2) * (1 / a)) := by ext a; ring
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_a (hint_inv.const_mul _),
      intervalIntegral.integral_const_mul, heval_a, heval_inv]
    ring
  rw [h2_eq] at hle
  have h98 : ((3 / 2 : ℝ) ^ 2 - β ^ 2) / 2 ≤ 2 := by nlinarith [sq_nonneg β]
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  exact hle.trans (div_le_div_of_nonneg_right (by linarith) hv2.le)

/-- Combined uniform bound on `ccG β (3/2) L v` for `12 ≤ t`, `2 ≤ x`, `1/t ≤ β ≤ 3/2`:
`ccG β (3/2) (log x) v ≤ (80 * log t) / (1 + v²)` for ALL `v ∈ ℝ`, and `≤ (40 * log t) / v²` for `v ≠ 0`. -/
lemma ccG_le_eighty_log_div_one_add_sq {t x β : ℝ}
    (ht : 12 ≤ t) (hx : 2 ≤ x) (hβ_lb : 1 / t ≤ β) (hβ32 : β ≤ 3 / 2) :
    (∀ v : ℝ, v ≠ 0 → ccG β (3 / 2) (Real.log x) v ≤ (40 * Real.log t) / v ^ 2) ∧
    (∀ v : ℝ, ccG β (3 / 2) (Real.log x) v ≤ (80 * Real.log t) / (1 + v ^ 2)) := by
  have ht_pos : 0 < t := by linarith
  have hβ : 0 < β := lt_of_lt_of_le (one_div_pos.mpr ht_pos) hβ_lb
  have hL_ge : (1 / 2 : ℝ) ≤ Real.log x := by
    have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith [Real.log_two_gt_d9]
  have hL : 0 < Real.log x := by linarith
  have hlogt_ge2 : 2 ≤ Real.log t := by
    have h1 : Real.exp 2 ≤ 12 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos 1]
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hlog_beta_le : Real.log (3 / (2 * β)) ≤ 2 * Real.log t := by
    have h1 : 3 / (2 * β) ≤ t ^ 2 := by
      have h2 : 1 / β ≤ t := (div_le_iff₀ hβ).mpr (by have := (div_le_iff₀ ht_pos).mp hβ_lb; linarith)
      have h3 : 3 / (2 * β) = (3 / 2) * (1 / β) := by ring
      nlinarith
    calc Real.log (3 / (2 * β)) ≤ Real.log (t ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log t := by rw [Real.log_pow]; push_cast; ring
  have hM_le : 2 + (4 / (Real.log x) ^ 2) * Real.log (3 / (2 * β)) ≤ 40 * Real.log t := by
    have hL2 : (1 / 4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
    have h4L2 : 4 / (Real.log x) ^ 2 ≤ 16 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hnn : 0 ≤ Real.log (3 / (2 * β)) := Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
    nlinarith
  have hbd_ne : ∀ v : ℝ, v ≠ 0 → ccG β (3 / 2) (Real.log x) v ≤ (40 * Real.log t) / v ^ 2 := fun v hv =>
    (ccG_le_div_sq_uniform hβ hβ32 hL hv).trans (div_le_div_of_nonneg_right hM_le (sq_nonneg v))
  refine ⟨hbd_ne, fun v => ?_⟩
  by_cases hv : |v| ≤ 1
  · have hv2 : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
    have h1 := (ccG_le_log_three_div_two_mul (v := v) hβ hβ32 hL).trans hlog_beta_le
    have h2 : 40 * Real.log t ≤ (80 * Real.log t) / (1 + v ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  · push Not at hv
    have hne : v ≠ 0 := fun h => by subst h; simp at hv; linarith
    have hv2 : 1 ≤ v ^ 2 := by nlinarith [sq_abs v, abs_nonneg v]
    have h1 := hbd_ne v hne
    have h2 : 1 / v ^ 2 ≤ 2 / (1 + v ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc ccG β (3 / 2) (Real.log x) v ≤ (40 * Real.log t) * (1 / v ^ 2) := by simpa [div_eq_mul_inv] using h1
      _ ≤ (40 * Real.log t) * (2 / (1 + v ^ 2)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (80 * Real.log t) / (1 + v ^ 2) := by ring

/-! ## 2. Uniform Archimedean Remainder Bound (NO `lam_min`!) -/

/-- Elementary `log u ≤ 2 √u` for all `u > 0`. -/
lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)
  have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by rw [Real.log_sqrt hu.le]; ring
  linarith

private lemma abs_log_one_sub_le_u {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |Real.log (1 - s)| ≤ 2 * |s| := by
  have hlo : 1 / 2 ≤ 1 - s := by linarith [(abs_le.mp hs).2]
  have hpos : 0 < 1 - s := by linarith
  rw [abs_le]; constructor
  · have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
    rw [one_div, Real.log_inv] at h1
    have h2 : (1 - s)⁻¹ - 1 = s / (1 - s) := by field_simp [hpos.ne']; ring
    rw [h2] at h1
    have h3 : s / (1 - s) ≤ |s| / (1 / 2) :=
      div_le_div₀ (abs_nonneg s) (le_abs_self s) (by norm_num) hlo
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hpos
    linarith [neg_abs_le s, abs_nonneg s]

private lemma integral_inv_one_add_sq_le (R : ℝ) :
    ∫ v in (-R)..R, (1 : ℝ) / (1 + v ^ 2) ≤ Real.pi := by
  have hderiv : ∀ v ∈ Set.uIcc (-R) R, HasDerivAt Real.arctan (1 / (1 + v ^ 2)) v := fun v _ => by
    simpa [one_div] using Real.hasDerivAt_arctan v
  have hcont : Continuous (fun v : ℝ => (1 : ℝ) / (1 + v ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun v =>
      (by positivity : (0 : ℝ) < 1 + v ^ 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-R) R)]
  linarith [Real.arctan_lt_pi_div_two R, Real.neg_pi_div_two_lt_arctan (-R)]

private lemma integral_abs_div_one_add_sq_eq {R : ℝ} (hR : 0 ≤ R) :
    ∫ v in (-R)..R, |v| / (1 + v ^ 2) = Real.log (1 + R ^ 2) := by
  have hcont : Continuous (fun v : ℝ => |v| / (1 + v ^ 2)) :=
    continuous_abs.div (continuous_const.add (continuous_id.pow 2)) fun v =>
      (by positivity : (0 : ℝ) < 1 + v ^ 2).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
  have hleft : ∫ v in (-R)..(0 : ℝ), |v| / (1 + v ^ 2) = ∫ v in (0 : ℝ)..R, |v| / (1 + v ^ 2) := by
    have h := intervalIntegral.integral_comp_neg (fun v : ℝ => |v| / (1 + v ^ 2)) (a := -R) (b := 0)
    simp only [neg_zero, neg_neg] at h
    rw [← h]; refine intervalIntegral.integral_congr fun v _ => by simp [abs_neg]
  rw [hleft, ← two_mul]
  have hpos_int : ∫ v in (0 : ℝ)..R, |v| / (1 + v ^ 2) = ∫ v in (0 : ℝ)..R, v / (1 + v ^ 2) :=
    intervalIntegral.integral_congr fun v hv => by rw [Set.uIcc_of_le hR] at hv; rw [abs_of_nonneg hv.1]
  rw [hpos_int]
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log (1 + y ^ 2)) (v / (1 + v ^ 2)) v := fun v _ => by
    have hsq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).const_add (1 : ℝ)
    convert (hsq.log (by positivity : (0 : ℝ) < 1 + v ^ 2).ne').const_mul (1 / 2 : ℝ) using 1; ring
  have hcont2 : Continuous (fun v : ℝ => v / (1 + v ^ 2)) :=
    continuous_id.div (continuous_const.add (continuous_id.pow 2)) fun v =>
      (by positivity : (0 : ℝ) < 1 + v ^ 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont2.intervalIntegrable 0 R)]
  simp only [zero_pow two_ne_zero, add_zero, Real.log_one, mul_zero, sub_zero]; ring

/-- **Uniform Archimedean Integral Bound (NO `lam_min`!):**
There exists a universal `C_arch > 0` such that for ALL `12 ≤ t`, `2 ≤ x ≤ t`, `1 / t ≤ β ≤ 3 / 2`:
`(1 / (2π)) ∫ ccG β (3/2) (log x) (t - r) * gammaBracket r dr ≤ ccK0 β (3/2) (log x) 0 * log (t / (2π)) + C_arch`. -/
theorem archimedean_ccG_integral_uniform_le :
    ∃ C_arch : ℝ, 0 < C_arch ∧
      ∀ {t x β : ℝ}, 12 ≤ t → 2 ≤ x → x ≤ t → 1 / t ≤ β → β ≤ 3 / 2 →
        (1 / (2 * Real.pi)) * ∫ r : ℝ, ccG β (3 / 2) (Real.log x) (t - r) * Zeta23.EF.gammaBracket r ≤
          ccK0 β (3 / 2) (Real.log x) 0 * Real.log (t / (2 * Real.pi)) + C_arch := by
  obtain ⟨C_st, hst⟩ := Zeta23.gammaFacts.stirling
  obtain ⟨C_Γ, hC_Γ, hgb⟩ := abs_gammaBracket_le
  set C_arch : ℝ := 1000 * |C_st| + 2000 * C_Γ + 4000
  refine ⟨C_arch, by positivity, fun {t x β} ht hx _hxt hβ_lb hβ32 => ?_⟩
  set L : ℝ := Real.log x
  set Lt : ℝ := Real.log (t / (2 * Real.pi))
  set R : ℝ := t / 2
  have ht_pos : 0 < t := by linarith
  have hβ : 0 < β := lt_of_lt_of_le (one_div_pos.mpr ht_pos) hβ_lb
  have hL : 0 < L := Real.log_pos (by linarith)
  have hlogt_ge2 : 2 ≤ Real.log t := by
    have h1 : Real.exp 2 ≤ 12 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos 1]
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hlogt_pos : 0 < Real.log t := by linarith
  have hlogt_sq : (Real.log t) ^ 2 ≤ 4 * t := by
    have h1 := log_le_two_sqrt ht_pos
    have h2 := pow_le_pow_left₀ hlogt_pos.le h1 2
    rw [mul_pow, Real.sq_sqrt ht_pos.le] at h2; linarith
  have hlogt_div_t : Real.log t / t ≤ 1 := by
    rw [div_le_one ht_pos]; exact (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
  obtain ⟨hG_ne, hG_inv1⟩ := ccG_le_eighty_log_div_one_add_sq ht hx hβ_lb hβ32
  have hG_cont : Continuous (fun v : ℝ => ccG β (3 / 2) L v) := by
    have hk_cont : Continuous (ccModK β (3 / 2) L 0) :=
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).mul
        (Complex.continuous_ofReal.comp (ccK0_continuous hβ hβ32 hL))
    have hk_int : Integrable (ccModK β (3 / 2) L 0) :=
      hk_cont.integrable_of_hasCompactSupport (((ccK0_hasCompactSupport hL).comp_left Complex.ofReal_zero).mul_left)
    have hfc : Continuous (fun r : ℝ => Zeta23.paperFT (ccModK β (3 / 2) L 0) (r : ℂ)) := by
      have heq : (fun r : ℝ => Zeta23.paperFT (ccModK β (3 / 2) L 0) (r : ℂ)) =
          fun r => (FourierTransform.fourier (ccModK β (3 / 2) L 0)) (-r / (2 * Real.pi)) := by
        ext r; exact Zeta23.EF.paperFT_ofReal_eq_fourier _ r
      rw [heq]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hk_int).comp
        (continuous_id.neg.div_const _)
    have heq2 : (fun v : ℝ => ccG β (3 / 2) L v) =
        fun v => (Zeta23.paperFT (ccModK β (3 / 2) L 0) ((-v : ℝ) : ℂ)).re := by
      ext v; unfold ccModK; rw [paperFT_ccK0_mod hβ hβ32 hL 0 (-v), zero_sub, neg_neg, Complex.ofReal_re]
    rw [heq2]; exact Complex.continuous_re.comp (hfc.comp continuous_neg)
  have hcont_gb : Continuous Zeta23.EF.gammaBracket := by
    have heq : Zeta23.EF.gammaBracket = fun r => 2 * Real.pi * Zeta23.mu r := by
      ext r; unfold Zeta23.EF.gammaBracket Zeta23.mu; field_simp [Real.pi_pos.ne']
    rw [heq]; exact continuous_const.mul Zeta23.gammaFacts.smooth.continuous
  have hint_G : Integrable (fun r : ℝ => ccG β (3 / 2) L (t - r)) := by
    refine ((integrable_inv_one_add_sq.comp_sub_left t).const_mul (80 * Real.log t)).mono'
      (hG_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ccG_nonneg hβ hβ32 hL), ← div_eq_mul_inv]
    exact hG_inv1 (t - r)
  have hint_Ggb : Integrable (fun r : ℝ => ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r) := by
    refine ((integrable_inv_add_sq_mul_gammaBracket t).const_mul (80 * Real.log t)).mono'
      ((hG_cont.comp (continuous_const.sub continuous_id)).mul hcont_gb).aestronglyMeasurable
      (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ccG_nonneg hβ hβ32 hL)]
    calc ccG β (3 / 2) L (t - r) * |Zeta23.EF.gammaBracket r|
        ≤ ((80 * Real.log t) / (1 + (t - r) ^ 2)) * |Zeta23.EF.gammaBracket r| :=
          mul_le_mul_of_nonneg_right (hG_inv1 (t - r)) (abs_nonneg _)
      _ = _ := by ring
  set F : ℝ → ℝ := fun v => ccG β (3 / 2) L v * |Zeta23.EF.gammaBracket (t - v) - Lt|
  have hF_int : Integrable F := by
    have hsub : Integrable (fun r : ℝ => ccG β (3 / 2) L (t - r) * (Zeta23.EF.gammaBracket r - Lt)) := by
      have heq : (fun r : ℝ => ccG β (3 / 2) L (t - r) * (Zeta23.EF.gammaBracket r - Lt)) =
          fun r => ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r - Lt * ccG β (3 / 2) L (t - r) := by
        ext r; ring
      rw [heq]; exact hint_Ggb.sub (hint_G.const_mul Lt)
    have hnorm := (hsub.comp_sub_left t).norm
    refine hnorm.congr (ae_of_all _ fun v => ?_)
    simp only [F, sub_sub_cancel, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ccG_nonneg hβ hβ32 hL)]
  have hmain_eq : (1 / (2 * Real.pi)) * (∫ r : ℝ, ccG β (3 / 2) L (t - r) * Lt) = ccK0 β (3 / 2) L 0 * Lt := by
    rw [integral_mul_const, ← mul_assoc, integral_ccG_div_two_pi hβ hβ32 hL t]
  have hle_F : (1 / (2 * Real.pi)) * (∫ r : ℝ, ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r) -
      (1 / (2 * Real.pi)) * (∫ r : ℝ, ccG β (3 / 2) L (t - r) * Lt) ≤ (1 / (2 * Real.pi)) * ∫ v : ℝ, F v := by
    rw [← mul_sub, ← integral_sub hint_Ggb (hint_G.mul_const Lt)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub_eq : ∫ r : ℝ, (ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r - ccG β (3 / 2) L (t - r) * Lt) =
        ∫ v : ℝ, ccG β (3 / 2) L v * (Zeta23.EF.gammaBracket (t - v) - Lt) := by
      have h := MeasureTheory.integral_sub_left_eq_self
        (fun r : ℝ => ccG β (3 / 2) L (t - r) * (Zeta23.EF.gammaBracket r - Lt)) volume t
      simpa [sub_sub_cancel, mul_sub] using h.symm
    rw [hsub_eq]
    refine integral_mono ?_ hF_int fun v => ?_
    · have h1 : Integrable (fun r : ℝ => ccG β (3 / 2) L (t - r) * (Zeta23.EF.gammaBracket r - Lt)) := by
        have heq : (fun r : ℝ => ccG β (3 / 2) L (t - r) * (Zeta23.EF.gammaBracket r - Lt)) =
            fun r => ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r - ccG β (3 / 2) L (t - r) * Lt := by
          ext r; ring
        rw [heq]; exact hint_Ggb.sub (hint_G.mul_const Lt)
      simpa [sub_sub_cancel] using h1.comp_sub_left t
    · exact mul_le_mul_of_nonneg_left (le_abs_self _) (ccG_nonneg hβ hβ32 hL)
  have hF_split : ∫ v : ℝ, F v =
      (∫ v in Set.Icc (-R) R, F v) + (∫ v in Set.Ioi R, F v) + (∫ v in Set.Iio (-R), F v) := by
    have hu1 : (Set.Icc (-R) R ∪ Set.Ioi R) ∪ Set.Iio (-R) = Set.univ := by
      ext v; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, Set.mem_univ, iff_true]
      by_cases h1 : v < -R; · exact Or.inr h1
      · by_cases h2 : v ≤ R; · exact Or.inl (Or.inl ⟨by linarith, h2⟩)
        · exact Or.inl (Or.inr (by linarith))
    have hd1 : Disjoint (Set.Icc (-R) R) (Set.Ioi R) := Set.disjoint_left.mpr fun v h1 h2 => by
      simp only [Set.mem_Icc] at h1; simp only [Set.mem_Ioi] at h2; linarith
    have hd2 : Disjoint (Set.Icc (-R) R ∪ Set.Ioi R) (Set.Iio (-R)) := Set.disjoint_left.mpr fun v h1 h2 => by
      simp only [Set.mem_Iio] at h2
      rcases h1 with h1 | h1
      · simp only [Set.mem_Icc] at h1; linarith
      · simp only [Set.mem_Ioi] at h1; dsimp only [R] at h1 h2; linarith
    rw [← MeasureTheory.setIntegral_univ, ← hu1,
        MeasureTheory.setIntegral_union hd2 measurableSet_Iio hF_int.integrableOn hF_int.integrableOn,
        MeasureTheory.setIntegral_union hd1 measurableSet_Ioi hF_int.integrableOn hF_int.integrableOn]
  have hRegA : (1 / (2 * Real.pi)) * ∫ v in Set.Icc (-R) R, F v ≤ 1000 * |C_st| + 1500 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by dsimp only [R]; linarith : -R ≤ R)]
    have hpt : ∀ v ∈ Set.Icc (-R) R,
        F v ≤ (80 * Real.log t * (8 * Real.pi * |C_st| / t ^ 2)) * (1 / (1 + v ^ 2)) +
              (160 * Real.log t / t) * (|v| / (1 + v ^ 2)) := fun v hv => by
      have htv_ge : t / 2 ≤ t - v := by dsimp only [R] at hv; linarith [hv.2]
      have htv_pos : 0 < t - v := by linarith
      have hgb_eq : Zeta23.EF.gammaBracket (t - v) = 2 * Real.pi * Zeta23.mu (t - v) := by
        unfold Zeta23.EF.gammaBracket Zeta23.mu; field_simp [Real.pi_pos.ne']
      have hst_v := hst (t - v) (by rw [abs_of_pos htv_pos]; linarith)
      rw [abs_of_pos htv_pos] at hst_v
      have hst_gb : |Zeta23.EF.gammaBracket (t - v) - Real.log ((t - v) / (2 * Real.pi))| ≤
          8 * Real.pi * |C_st| / t ^ 2 := by
        rw [hgb_eq]
        have hrew : 2 * Real.pi * Zeta23.mu (t - v) - Real.log ((t - v) / (2 * Real.pi)) =
            (2 * Real.pi) * (Zeta23.mu (t - v) - (1 / (2 * Real.pi)) * Real.log ((t - v) / (2 * Real.pi))) := by
          field_simp [Real.pi_pos.ne']
        rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have hsq : (t / 2) ^ 2 ≤ (t - v) ^ 2 := pow_le_pow_left₀ (by linarith) htv_ge 2
        have hdiv : C_st / (t - v) ^ 2 ≤ 4 * |C_st| / t ^ 2 := by
          calc C_st / (t - v) ^ 2 ≤ |C_st| / (t - v) ^ 2 := div_le_div_of_nonneg_right (le_abs_self C_st) (sq_nonneg _)
            _ ≤ |C_st| / (t / 2) ^ 2 := div_le_div_of_nonneg_left (abs_nonneg C_st) (by positivity) hsq
            _ = 4 * |C_st| / t ^ 2 := by field_simp [ht_pos.ne']; ring
        calc 2 * Real.pi * |Zeta23.mu (t - v) - 1 / (2 * Real.pi) * Real.log ((t - v) / (2 * Real.pi))|
            ≤ 2 * Real.pi * (C_st / (t - v) ^ 2) := mul_le_mul_of_nonneg_left hst_v (by positivity)
          _ ≤ 2 * Real.pi * (4 * |C_st| / t ^ 2) := mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = 8 * Real.pi * |C_st| / t ^ 2 := by ring
      have hlog_diff : |Real.log ((t - v) / (2 * Real.pi)) - Lt| ≤ 2 * |v| / t := by
        have hratio : (t - v) / (2 * Real.pi) / (t / (2 * Real.pi)) = 1 - v / t := by
          field_simp [Real.pi_pos.ne', ht_pos.ne']
        have hsub : Real.log ((t - v) / (2 * Real.pi)) - Lt = Real.log (1 - v / t) := by
          dsimp only [Lt]; rw [← Real.log_div (by positivity) (by positivity), hratio]
        rw [hsub]
        have hs : |v / t| ≤ 1 / 2 := by
          dsimp only [R] at hv
          rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos, abs_le]; constructor <;> linarith [hv.1, hv.2]
        have h1 := abs_log_one_sub_le_u hs
        rw [abs_div, abs_of_pos ht_pos] at h1
        linarith [show 2 * (|v| / t) = 2 * |v| / t by ring]
      have htri : |Zeta23.EF.gammaBracket (t - v) - Lt| ≤ 8 * Real.pi * |C_st| / t ^ 2 + 2 * |v| / t := by
        have := abs_add_le (Zeta23.EF.gammaBracket (t - v) - Real.log ((t - v) / (2 * Real.pi)))
          (Real.log ((t - v) / (2 * Real.pi)) - Lt)
        have hsum : (Zeta23.EF.gammaBracket (t - v) - Real.log ((t - v) / (2 * Real.pi))) +
            (Real.log ((t - v) / (2 * Real.pi)) - Lt) = Zeta23.EF.gammaBracket (t - v) - Lt := by ring
        rw [hsum] at this; linarith
      calc F v ≤ ((80 * Real.log t) / (1 + v ^ 2)) * (8 * Real.pi * |C_st| / t ^ 2 + 2 * |v| / t) :=
            mul_le_mul (hG_inv1 v) htri (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hc1 : Continuous (fun v : ℝ => (1 : ℝ) / (1 + v ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun v =>
        (by positivity : (0 : ℝ) < 1 + v ^ 2).ne'
    have hc2 : Continuous (fun v : ℝ => |v| / (1 + v ^ 2)) :=
      continuous_abs.div (continuous_const.add (continuous_id.pow 2)) fun v =>
        (by positivity : (0 : ℝ) < 1 + v ^ 2).ne'
    have hint_rhs : IntervalIntegrable (fun v : ℝ =>
        (80 * Real.log t * (8 * Real.pi * |C_st| / t ^ 2)) * (1 / (1 + v ^ 2)) +
        (160 * Real.log t / t) * (|v| / (1 + v ^ 2))) volume (-R) R :=
      ((hc1.const_mul _).add (hc2.const_mul _)).intervalIntegrable (-R) R
    have hmono := intervalIntegral.integral_mono_on (by dsimp only [R]; linarith)
      hF_int.intervalIntegrable hint_rhs hpt
    rw [intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _) ((hc2.const_mul _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_abs_div_one_add_sq_eq (by dsimp only [R]; linarith)] at hmono
    have h1_le : (80 * Real.log t * (8 * Real.pi * |C_st| / t ^ 2)) * ∫ v in (-R)..R, 1 / (1 + v ^ 2) ≤
        (2 * Real.pi) * (1000 * |C_st|) := by
      have hi := integral_inv_one_add_sq_le R
      have h12 : Real.log t / t ^ 2 ≤ 1 / 12 := by
        calc Real.log t / t ^ 2 = (Real.log t / t) * (1 / t) := by ring
          _ ≤ 1 * (1 / 12) := mul_le_mul hlogt_div_t (one_div_le_one_div_of_le (by norm_num) ht) (by positivity) zero_le_one
          _ = 1 / 12 := one_mul _
      have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
      calc (80 * Real.log t * (8 * Real.pi * |C_st| / t ^ 2)) * ∫ v in (-R)..R, 1 / (1 + v ^ 2)
          ≤ (80 * Real.log t * (8 * Real.pi * |C_st| / t ^ 2)) * Real.pi :=
            mul_le_mul_of_nonneg_left hi (by positivity)
        _ = (2 * Real.pi) * ((320 * Real.pi * |C_st|) * (Real.log t / t ^ 2)) := by ring
        _ ≤ (2 * Real.pi) * ((320 * 4 * |C_st|) * (1 / 12)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ h12 (by positivity) (by positivity)) (by positivity)
            nlinarith [abs_nonneg C_st]
        _ ≤ (2 * Real.pi) * (1000 * |C_st|) := by nlinarith [Real.pi_pos, abs_nonneg C_st]
    have h2_le : (160 * Real.log t / t) * Real.log (1 + R ^ 2) ≤ (2 * Real.pi) * 1500 := by
      have hlogR : Real.log (1 + R ^ 2) ≤ 2 * Real.log t := by
        have h1 : 1 + R ^ 2 ≤ t ^ 2 := by dsimp only [R]; nlinarith
        calc Real.log (1 + R ^ 2) ≤ Real.log (t ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * Real.log t := by rw [Real.log_pow]; push_cast; ring
      have hprod : (160 * Real.log t / t) * Real.log (1 + R ^ 2) ≤ 1280 := by
        calc (160 * Real.log t / t) * Real.log (1 + R ^ 2)
            ≤ (160 * Real.log t / t) * (2 * Real.log t) := mul_le_mul_of_nonneg_left hlogR (by positivity)
          _ = 320 * ((Real.log t) ^ 2 / t) := by ring
          _ ≤ 320 * 4 := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht_pos).mpr (by linarith)) (by norm_num)
          _ = 1280 := by norm_num
      have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    have hsum_le : ∫ v in (-R)..R, F v ≤ (2 * Real.pi) * (1000 * |C_st| + 1500) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    have hsimp : 1 / (2 * Real.pi) * ((2 * Real.pi) * (1000 * |C_st| + 1500)) = 1000 * |C_st| + 1500 := by
      field_simp [Real.pi_pos.ne']
    linarith
  -- Region B: `|v| > R = t / 2` using `|gammaBracket (t - v)| ≤ C_Γ * (1 + √|t - v|)`
  have hTail : ∀ v : ℝ, R < |v| →
      F v ≤ (40 * Real.log t * ((C_Γ + 1) * Real.log t)) * |v| ^ (-2 : ℝ) +
            (160 * Real.log t * C_Γ) * |v| ^ (-(3 / 2 : ℝ)) := fun v hv => by
    have hv_pos : 0 < |v| := lt_trans (by dsimp only [R]; linarith) hv
    have hv_ne : v ≠ 0 := abs_pos.mp hv_pos
    have hG_v := hG_ne v hv_ne
    have htv : |t - v| ≤ 3 * |v| := by
      have h1 : t ≤ 2 * |v| := by dsimp only [R] at hv; linarith
      calc |t - v| ≤ |t| + |v| := abs_sub t v
        _ = t + |v| := by rw [abs_of_pos ht_pos]
        _ ≤ 3 * |v| := by linarith
    have hsqrt_tv : Real.sqrt |t - v| ≤ 4 * Real.sqrt |v| := by
      calc Real.sqrt |t - v| ≤ Real.sqrt (3 * |v|) := Real.sqrt_le_sqrt htv
        _ = Real.sqrt 3 * Real.sqrt |v| := Real.sqrt_mul (by norm_num) _
        _ ≤ 4 * Real.sqrt |v| := mul_le_mul_of_nonneg_right
              (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.sqrt_nonneg _)
    have hLt_le : 0 ≤ Lt ∧ Lt ≤ Real.log t := by
      refine ⟨Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four])), ?_⟩
      exact Real.log_le_log (by positivity) (div_le_self ht_pos.le (by linarith [Real.pi_gt_three]))
    have hgb_tv : |Zeta23.EF.gammaBracket (t - v) - Lt| ≤ (C_Γ + 1) * Real.log t + 4 * C_Γ * Real.sqrt |v| := by
      have h1 : |Zeta23.EF.gammaBracket (t - v) - Lt| ≤ |Zeta23.EF.gammaBracket (t - v)| + |Lt| := abs_sub _ _
      have h2 := hgb (t - v)
      rw [abs_of_nonneg hLt_le.1] at h1
      nlinarith
    have hpow2 : 1 / v ^ 2 = |v| ^ (-2 : ℝ) := by
      rw [← sq_abs, Real.rpow_neg hv_pos.le, show |v| ^ (2 : ℝ) = |v| ^ 2 by norm_cast, one_div]
    have hpow32 : Real.sqrt |v| / v ^ 2 = |v| ^ (-(3 / 2 : ℝ)) := by
      rw [← sq_abs, Real.sqrt_eq_rpow, show |v| ^ 2 = |v| ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hv_pos]
      norm_num
    calc F v ≤ ((40 * Real.log t) / v ^ 2) * ((C_Γ + 1) * Real.log t + 4 * C_Γ * Real.sqrt |v|) :=
          mul_le_mul hG_v hgb_tv (abs_nonneg _) (by positivity)
      _ = (40 * Real.log t * ((C_Γ + 1) * Real.log t)) * (1 / v ^ 2) +
            (160 * Real.log t * C_Γ) * (Real.sqrt |v| / v ^ 2) := by ring
      _ = _ := by rw [hpow2, hpow32]
  have hTail_gen : ∀ g : ℝ → ℝ, IntegrableOn g (Set.Ioi R) volume →
      (∀ v ∈ Set.Ioi R, g v ≤ (40 * Real.log t * ((C_Γ + 1) * Real.log t)) * v ^ (-2 : ℝ) +
        (160 * Real.log t * C_Γ) * v ^ (-(3 / 2 : ℝ))) →
      ∫ v in Set.Ioi R, g v ≤ 320 * (C_Γ + 1) + 1280 * C_Γ := by
    intro g hg_int hg_bd
    have hi2 : IntegrableOn (fun v : ℝ => v ^ (-2 : ℝ)) (Set.Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by dsimp only [R]; linarith)
    have hi32 : IntegrableOn (fun v : ℝ => v ^ (-(3 / 2 : ℝ))) (Set.Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by dsimp only [R]; linarith)
    have hmono := MeasureTheory.setIntegral_mono_on hg_int
      ((hi2.const_mul _).add (hi32.const_mul _)) measurableSet_Ioi hg_bd
    have hrhs_eq : ∫ v in Set.Ioi R,
          ((fun x => (40 * Real.log t * ((C_Γ + 1) * Real.log t)) * x ^ (-2 : ℝ)) +
            fun x => (160 * Real.log t * C_Γ) * x ^ (-(3 / 2 : ℝ))) v =
        (40 * Real.log t * ((C_Γ + 1) * Real.log t)) * (∫ v in Set.Ioi R, v ^ (-2 : ℝ)) +
        (160 * Real.log t * C_Γ) * (∫ v in Set.Ioi R, v ^ (-(3 / 2 : ℝ))) := by
      simp only [Pi.add_apply]
      rw [MeasureTheory.integral_add (hi2.const_mul _) (hi32.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [hrhs_eq, integral_Ioi_rpow_of_lt (by norm_num) (by dsimp only [R]; linarith),
        integral_Ioi_rpow_of_lt (by norm_num) (by dsimp only [R]; linarith)] at hmono
    have heval1 : -R ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = 2 / t := by
      norm_num; rw [Real.rpow_neg_one]; dsimp only [R]; field_simp [ht_pos.ne']
    have heval2 : -R ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1) ≤ 4 / Real.sqrt t := by
      have h1 : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
      rw [h1, Real.rpow_neg (by dsimp only [R]; linarith), ← Real.sqrt_eq_rpow]
      have hsqrt : Real.sqrt t / 2 ≤ Real.sqrt R := by
        dsimp only [R]; rw [Real.sqrt_div ht_pos.le]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg t) (Real.sqrt_pos.mpr (by norm_num))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
      have hinv : (Real.sqrt R)⁻¹ ≤ 2 / Real.sqrt t := by
        rw [← one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by dsimp only [R]; linarith)) (Real.sqrt_pos.mpr ht_pos)]
        linarith
      rw [show -(Real.sqrt R)⁻¹ / -(1 / 2 : ℝ) = 2 * (Real.sqrt R)⁻¹ by ring]
      calc 2 * (Real.sqrt R)⁻¹ ≤ 2 * (2 / Real.sqrt t) := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = 4 / Real.sqrt t := by ring
    rw [heval1] at hmono
    have ht1 : 40 * Real.log t * ((C_Γ + 1) * Real.log t) * (2 / t) ≤ 320 * (C_Γ + 1) := by
      have hrew : 40 * Real.log t * ((C_Γ + 1) * Real.log t) * (2 / t) =
          80 * (C_Γ + 1) * ((Real.log t) ^ 2 / t) := by ring
      rw [hrew]
      have hdiv : (Real.log t) ^ 2 / t ≤ 4 := (div_le_iff₀ ht_pos).mpr (by linarith only [hlogt_sq])
      nlinarith only [hdiv, hC_Γ]
    have ht2 : (160 * Real.log t * C_Γ) * (-R ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1)) ≤ 1280 * C_Γ := by
      have h1 := mul_le_mul_of_nonneg_left heval2 (show 0 ≤ 160 * Real.log t * C_Γ by positivity)
      have h2 : (160 * Real.log t * C_Γ) * (4 / Real.sqrt t) = 640 * C_Γ * (Real.log t / Real.sqrt t) := by ring
      have h3 : Real.log t / Real.sqrt t ≤ 2 := (div_le_iff₀ (Real.sqrt_pos.mpr ht_pos)).mpr (log_le_two_sqrt ht_pos)
      rw [h2] at h1; nlinarith only [h1, h3, hC_Γ]
    linarith only [hmono, ht1, ht2]
  have hInt_Ioi : ∫ v in Set.Ioi R, F v ≤ 320 * (C_Γ + 1) + 1280 * C_Γ :=
    hTail_gen F hF_int.integrableOn fun v hv => by
      rw [Set.mem_Ioi] at hv
      have hvp : 0 < v := lt_trans (by dsimp only [R]; linarith) hv
      simpa [abs_of_pos hvp] using hTail v (by rwa [abs_of_pos hvp])
  have hInt_Iio : ∫ v in Set.Iio (-R), F v ≤ 320 * (C_Γ + 1) + 1280 * C_Γ := by
    have hcomp : ∫ v in Set.Iio (-R), F v = ∫ v in Set.Ioi R, F (-v) := by
      have hneg := MeasureTheory.integral_neg_eq_self (fun v => Set.indicator (Set.Iio (-R)) F v) volume
      rw [MeasureTheory.integral_indicator measurableSet_Iio] at hneg
      have hind : (fun v => Set.indicator (Set.Iio (-R)) F (-v)) = Set.indicator (Set.Ioi R) (fun v => F (-v)) := by
        ext v; simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi]
        by_cases h1 : -v < -R
        · have h2 : R < v := by linarith
          simp only [h1, h2, ite_true]
        · have h2 : ¬ R < v := by linarith
          simp only [h1, h2, ite_false]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi] at hneg
      exact hneg.symm
    rw [hcomp]
    exact hTail_gen (fun v => F (-v)) (hF_int.comp_neg).integrableOn fun v hv => by
      rw [Set.mem_Ioi] at hv
      have hvp : 0 < v := lt_trans (by dsimp only [R]; linarith) hv
      simpa [abs_neg, abs_of_pos hvp] using hTail (-v) (by rwa [abs_neg, abs_of_pos hvp])
  have hTail_tot : (1 / (2 * Real.pi)) * (∫ v in Set.Ioi R, F v) +
      (1 / (2 * Real.pi)) * (∫ v in Set.Iio (-R), F v) ≤ 2000 * C_Γ + 2500 := by
    have hinv : 1 / (2 * Real.pi) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    have hnn : 0 ≤ (∫ v in Set.Ioi R, F v) + (∫ v in Set.Iio (-R), F v) :=
      add_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v _ => mul_nonneg (ccG_nonneg hβ hβ32 hL) (abs_nonneg _))
        (MeasureTheory.setIntegral_nonneg measurableSet_Iio fun v _ => mul_nonneg (ccG_nonneg hβ hβ32 hL) (abs_nonneg _))
    have hsum : (∫ v in Set.Ioi R, F v) + (∫ v in Set.Iio (-R), F v) ≤ 640 * (C_Γ + 1) + 2560 * C_Γ := by
      linarith only [hInt_Ioi, hInt_Iio]
    have hmul := mul_le_mul hinv hsum hnn (by norm_num)
    linarith only [hmul, hC_Γ]
  have htot : (1 / (2 * Real.pi)) * ∫ v : ℝ, F v ≤ C_arch := by
    rw [hF_split, mul_add, mul_add]; dsimp only [C_arch]; linarith only [hRegA, hTail_tot]
  linarith only [hmain_eq, hle_F, htot]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `ccG_le_log_three_div_two_mul` at `β = 1/2, L = 1, v = 0`. -/
example : ccG (1 / 2) (3 / 2) 1 0 ≤ Real.log (3 / (2 * (1 / 2))) :=
  ccG_le_log_three_div_two_mul (by norm_num) (by norm_num) one_pos

end MicroWindow.SeamC
