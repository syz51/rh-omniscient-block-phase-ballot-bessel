/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Paper B2-5 Multi-Scale Bulk — Shift-Kernel Calculus & Discrete Stieltjes IBP (`ShiftKernelIBP`)

Pure-Mathlib analytic helpers for the shrinking-window embedding `B_W(M₀, C₀, C_H / L_2) ⊆ B_L(C₀, C₁')`:
1. `shiftKernel` calculus: `shiftKernel_le_quad`, `shiftKernel_antitoneOn`, `hasDerivAt_shiftKernel`,
   exact primitive `hasDerivAt_shiftKernelPrim`, global integral bound `integral_shiftKernel_le_half_pi_mul`,
   and tail integral `integral_shiftKernel_tail_le`.
2. `stieltjes_ibp_right` & `stieltjes_ibp_left`: exact finite-sum Stieltjes integration by parts
   on `(γ₀ + R α, γ₀ + U α]` and `(γ₀ - U α, γ₀ - R α]` via FTC and `Zeta23.Ncount`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter Topology

namespace MultiscaleBulk.Bulk

noncomputable section

/-! ## 1. Shift-Kernel Calculus (`shiftKernel b u`) -/

/-- Negative derivative of `shiftKernel b u`: `ψ_b(u) = u * (2b + b²) / ((1 + u²)((1 + b)² + u²))`. -/
def shiftKernelNegDeriv (b u : ℝ) : ℝ :=
  u * (2 * b + b ^ 2) / ((1 + u ^ 2) * ((1 + b) ^ 2 + u ^ 2))

/-- Exact primitive of `shiftKernel b u` vanishing at `u = 0`. -/
def shiftKernelPrim (b u : ℝ) : ℝ :=
  u * shiftKernel b u + (1 + b) * Real.arctan (u / (1 + b)) - Real.arctan u

lemma shiftKernelNegDeriv_nonneg {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    0 ≤ shiftKernelNegDeriv b u := by
  unfold shiftKernelNegDeriv; positivity

lemma shiftKernel_le_quad {b : ℝ} (hb : 0 ≤ b) (u : ℝ) :
    shiftKernel b u ≤ (2 * b + b ^ 2) / (2 * (1 + u ^ 2)) := by
  unfold shiftKernel
  have hden : 0 < 1 + u ^ 2 := by positivity
  have hrew : ((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2) = 1 + (2 * b + b ^ 2) / (1 + u ^ 2) := by
    field_simp [hden.ne']; ring
  rw [hrew]
  have hpos : (0 : ℝ) < 1 + (2 * b + b ^ 2) / (1 + u ^ 2) := by
    have : 0 ≤ (2 * b + b ^ 2) / (1 + u ^ 2) := by positivity
    linarith
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hrew2 : (1 / 2 : ℝ) * ((2 * b + b ^ 2) / (1 + u ^ 2)) = (2 * b + b ^ 2) / (2 * (1 + u ^ 2)) := by
    field_simp [hden.ne']
  linarith

lemma shiftKernel_antitoneOn {b : ℝ} (hb : 0 ≤ b) :
    AntitoneOn (shiftKernel b) (Set.Ici 0) := by
  intro u hu v hv huv
  unfold shiftKernel
  have hden_u : 0 < 1 + u ^ 2 := by positivity
  have hden_v : 0 < 1 + v ^ 2 := by positivity
  have hrew_u : ((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2) = 1 + (2 * b + b ^ 2) / (1 + u ^ 2) := by
    field_simp [hden_u.ne']; ring
  have hrew_v : ((1 + b) ^ 2 + v ^ 2) / (1 + v ^ 2) = 1 + (2 * b + b ^ 2) / (1 + v ^ 2) := by
    field_simp [hden_v.ne']; ring
  rw [hrew_u, hrew_v]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
  have hsq : 1 + u ^ 2 ≤ 1 + v ^ 2 := by nlinarith [Set.mem_Ici.mp hu, Set.mem_Ici.mp hv]
  linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * b + b ^ 2) hden_u hsq]

lemma hasDerivAt_shiftKernel {b : ℝ} (hb : 0 ≤ b) (u : ℝ) :
    HasDerivAt (shiftKernel b) (-shiftKernelNegDeriv b u) u := by
  have hd_sq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hd1 : HasDerivAt (fun x : ℝ => (1 + b) ^ 2 + x ^ 2) (2 * u) u := hd_sq.const_add ((1 + b) ^ 2)
  have hd2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := hd_sq.const_add (1 : ℝ)
  have h1p : (1 + b) ^ 2 + u ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < (1 + b) ^ 2 + u ^ 2).ne'
  have h2p : 1 + u ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + u ^ 2).ne'
  have hlog : HasDerivAt (fun x : ℝ => Real.log (((1 + b) ^ 2 + x ^ 2) / (1 + x ^ 2)))
      ((2 * u) / ((1 + b) ^ 2 + u ^ 2) - (2 * u) / (1 + u ^ 2)) u := by
    have hsub := (hd1.log h1p).sub (hd2.log h2p)
    refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    exact Real.log_div (by positivity : (0 : ℝ) < (1 + b) ^ 2 + x ^ 2).ne'
      (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
  have hmul : HasDerivAt (shiftKernel b) ((1 / 2 : ℝ) * ((2 * u) / ((1 + b) ^ 2 + u ^ 2) - (2 * u) / (1 + u ^ 2))) u :=
    hlog.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * ((2 * u) / ((1 + b) ^ 2 + u ^ 2) - (2 * u) / (1 + u ^ 2)) =
      -shiftKernelNegDeriv b u := by
    unfold shiftKernelNegDeriv
    field_simp [h1p, h2p]; ring
  rwa [hval] at hmul

lemma continuous_shiftKernel {b : ℝ} (hb : 0 ≤ b) : Continuous (shiftKernel b) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_shiftKernel hb u).continuousAt

lemma continuous_shiftKernelNegDeriv {b : ℝ} (hb : 0 ≤ b) : Continuous (shiftKernelNegDeriv b) := by
  unfold shiftKernelNegDeriv
  refine (continuous_id.mul continuous_const).div
    ((continuous_const.add (continuous_id.pow 2)).mul (continuous_const.add (continuous_id.pow 2)))
    fun u => (by positivity : (0 : ℝ) < (1 + u ^ 2) * ((1 + b) ^ 2 + u ^ 2)).ne'

lemma hasDerivAt_shiftKernelPrim {b : ℝ} (hb : 0 ≤ b) (u : ℝ) :
    HasDerivAt (shiftKernelPrim b) (shiftKernel b u) u := by
  have h1b : (0 : ℝ) < 1 + b := by linarith
  have h1p : (1 + b) ^ 2 + u ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < (1 + b) ^ 2 + u ^ 2).ne'
  have h2p : 1 + u ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + u ^ 2).ne'
  have hd_prod : HasDerivAt (fun x : ℝ => x * shiftKernel b x)
      (1 * shiftKernel b u + u * (-shiftKernelNegDeriv b u)) u :=
    (hasDerivAt_id u).mul (hasDerivAt_shiftKernel hb u)
  have hd_atan1 : HasDerivAt (fun x : ℝ => (1 + b) * Real.arctan (x / (1 + b)))
      ((1 + b) ^ 2 / ((1 + b) ^ 2 + u ^ 2)) u := by
    have hdiv : HasDerivAt (fun x : ℝ => x / (1 + b)) (1 / (1 + b)) u := by
      simpa using (hasDerivAt_id u).div_const (1 + b)
    have hc : HasDerivAt (fun x : ℝ => (1 + b) * Real.arctan (x / (1 + b)))
        ((1 + b) * ((1 / (1 + b)) / (1 + (u / (1 + b)) ^ 2))) u := by
      have ha : HasDerivAt (fun x : ℝ => Real.arctan (x / (1 + b)))
          ((1 / (1 + b)) / (1 + (u / (1 + b)) ^ 2)) u := by
        simpa [div_eq_mul_inv, mul_comm] using hdiv.arctan
      exact ha.const_mul (1 + b)
    have hval1 : (1 + b) * ((1 / (1 + b)) / (1 + (u / (1 + b)) ^ 2)) =
        (1 + b) ^ 2 / ((1 + b) ^ 2 + u ^ 2) := by
      have hden : 1 + (u / (1 + b)) ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + (u / (1 + b)) ^ 2).ne'
      field_simp [h1b.ne', h1p, hden]
    rwa [hval1] at hc
  have hd_atan2 : HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := Real.hasDerivAt_arctan u
  have hd_all := (hd_prod.add hd_atan1).sub hd_atan2
  have hval : (1 * shiftKernel b u + u * (-shiftKernelNegDeriv b u)) +
      (1 + b) ^ 2 / ((1 + b) ^ 2 + u ^ 2) - 1 / (1 + u ^ 2) = shiftKernel b u := by
    unfold shiftKernelNegDeriv
    field_simp [h1p, h2p]; ring
  rwa [hval] at hd_all

/-- Global integral upper bound: `∫ u in 0..U, shiftKernel b u ≤ (π / 2) * b` for all `b, U ≥ 0`. -/
lemma integral_shiftKernel_le_half_pi_mul {b U : ℝ} (hb : 0 ≤ b) (hU : 0 ≤ U) :
    ∫ u in (0 : ℝ)..U, shiftKernel b u ≤ (Real.pi / 2) * b := by
  have hint : IntervalIntegrable (shiftKernel b) volume 0 U :=
    (continuous_shiftKernel hb).intervalIntegrable 0 U
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_shiftKernelPrim hb u) hint]
  have h0 : shiftKernelPrim b 0 = 0 := by unfold shiftKernelPrim; simp
  rw [h0, sub_zero]
  have hmono : MonotoneOn (shiftKernelPrim b) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_shiftKernelPrim hb u).continuousAt).continuousOn
      (fun u _ => (hasDerivAt_shiftKernelPrim hb u).differentiableAt.differentiableWithinAt)
      (fun u _ => by rw [(hasDerivAt_shiftKernelPrim hb u).deriv]; exact shiftKernel_nonneg hb u)
  have htend : Tendsto (shiftKernelPrim b) atTop (𝓝 ((Real.pi / 2) * b)) := by
    have ht1 : Tendsto (fun u : ℝ => u * shiftKernel b u) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun u : ℝ => (2 * b + b ^ 2) / (2 * u)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (shiftKernel_nonneg hb u))]
        calc u * shiftKernel b u ≤ u * ((2 * b + b ^ 2) / (2 * (1 + u ^ 2))) :=
              mul_le_mul_of_nonneg_left (shiftKernel_le_quad hb u) (by linarith)
          _ ≤ u * ((2 * b + b ^ 2) / (2 * u ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) (by linarith)
          _ = (2 * b + b ^ 2) / (2 * u) := by field_simp [(by linarith : u ≠ 0)]
      · have h := (tendsto_const_nhds (x := (2 * b + b ^ 2) / 2)).mul tendsto_inv_atTop_zero
        simp only [mul_zero] at h
        refine h.congr fun u => ?_
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have ht2 : Tendsto (fun u : ℝ => (1 + b) * Real.arctan (u / (1 + b))) atTop (𝓝 ((1 + b) * (Real.pi / 2))) := by
      have hdiv : Tendsto (fun u : ℝ => u / (1 + b)) atTop atTop :=
        Filter.Tendsto.atTop_div_const (by linarith : 0 < 1 + b) tendsto_id
      exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv).const_mul (1 + b)
    have ht3 : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have hcomb := (ht1.add ht2).sub ht3
    have hlim : (0 + (1 + b) * (Real.pi / 2)) - Real.pi / 2 = (Real.pi / 2) * b := by ring
    rw [hlim] at hcomb
    exact hcomb
  exact ge_of_tendsto htend (by
    filter_upwards [eventually_ge_atTop U] with x hx
    exact hmono (Set.mem_Ici.mpr hU) (Set.mem_Ici.mpr (le_trans hU hx)) hx)

/-- Tail integral bound: `∫ u in R..U, shiftKernel b u ≤ (2 + b) * b / (2 * R)` for `0 < R ≤ U`. -/
lemma integral_shiftKernel_tail_le {b R U : ℝ} (hb : 0 ≤ b) (hR : 0 < R) (hRU : R ≤ U) :
    ∫ u in R..U, shiftKernel b u ≤ (2 + b) * b / (2 * R) := by
  have hint1 : IntervalIntegrable (shiftKernel b) volume R U :=
    (continuous_shiftKernel hb).intervalIntegrable R U
  have hint2 : IntervalIntegrable (fun u : ℝ => ((2 * b + b ^ 2) / 2) * (u ^ 2)⁻¹) volume R U := by
    have hc : ContinuousOn (fun u : ℝ => ((2 * b + b ^ 2) / 2) * (u ^ 2)⁻¹) (Set.uIcc R U) := by
      rw [Set.uIcc_of_le hRU]
      intro u hu
      exact (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀
        (pow_ne_zero 2 (lt_of_lt_of_le hR hu.1).ne'))).continuousWithinAt
    exact hc.intervalIntegrable
  have hmono : ∫ u in R..U, shiftKernel b u ≤ ∫ u in R..U, ((2 * b + b ^ 2) / 2) * (u ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on hRU hint1 hint2 fun u hu => ?_
    have hu_pos : 0 < u := lt_of_lt_of_le hR hu.1
    calc shiftKernel b u ≤ (2 * b + b ^ 2) / (2 * (1 + u ^ 2)) := shiftKernel_le_quad hb u
      _ ≤ (2 * b + b ^ 2) / (2 * u ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = ((2 * b + b ^ 2) / 2) * (u ^ 2)⁻¹ := by ring
  have heval : ∫ u in R..U, ((2 * b + b ^ 2) / 2) * (u ^ 2)⁻¹ =
      ((2 * b + b ^ 2) / 2) * (R⁻¹ - U⁻¹) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => -u⁻¹) (f' := fun u : ℝ => (u ^ 2)⁻¹) (a := R) (b := U)
      (fun u hu => by
        rw [Set.uIcc_of_le hRU] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hR hu.1).ne'
        convert (hasDerivAt_inv hu0).neg using 1; ring)
      (by
        have hc : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Set.uIcc R U) := by
          rw [Set.uIcc_of_le hRU]
          intro u hu
          exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (lt_of_lt_of_le hR hu.1).ne')).continuousWithinAt
        exact hc.intervalIntegrable)
    linarith
  have hU_pos : 0 < U := lt_of_lt_of_le hR hRU
  have hinv_le : R⁻¹ - U⁻¹ ≤ R⁻¹ := by linarith [inv_pos.mpr hU_pos]
  calc ∫ u in R..U, shiftKernel b u
      ≤ ((2 * b + b ^ 2) / 2) * (R⁻¹ - U⁻¹) := by linarith
    _ ≤ ((2 * b + b ^ 2) / 2) * R⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = (2 + b) * b / (2 * R) := by field_simp [hR.ne']

/-! ## 2. Exact Discrete Stieltjes IBP on Right & Left Outer Windows -/

/-- Finite-sum integrability & linearity over `volume.restrict s`. -/
private lemma integrable_and_integral_finset_sum {ι : Type*} (S : Finset ι) {s : Set ℝ}
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ S, IntegrableOn (g i) s) :
    IntegrableOn (fun u => ∑ i ∈ S, g i u) s ∧
    (∫ u in s, ∑ i ∈ S, g i u) = ∑ i ∈ S, ∫ u in s, g i u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hga : IntegrableOn (g a) s := hg a (Finset.mem_insert_self a t)
    have ⟨hgt, hsum⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hadd : IntegrableOn (fun u => g a u + ∑ i ∈ t, g i u) s := hga.add hgt
    refine ⟨?_, ?_⟩
    · refine hadd.congr (ae_of_all _ fun u => ?_)
      simp [Finset.sum_insert ha]
    · have hpt : (fun u => ∑ i ∈ insert a t, g i u) = fun u => g a u + ∑ i ∈ t, g i u := by
        ext u; simp [Finset.sum_insert ha]
      rw [hpt, integral_add hga hgt, hsum, Finset.sum_insert ha]

/-- Exact IBP identity for `((u - R) + M_max) * shiftKernelNegDeriv b u` on `[R, U]`. -/
private lemma ibp_shiftKernel_linear {b R U M_max : ℝ} (hb : 0 ≤ b) :
    ∫ u in R..U, ((u - R) + M_max) * shiftKernelNegDeriv b u =
      (∫ u in R..U, shiftKernel b u) - ((U - R) + M_max) * shiftKernel b U + M_max * shiftKernel b R := by
  have hdG : ∀ u ∈ Set.uIcc R U,
      HasDerivAt (fun x : ℝ => ((x - R) + M_max) * shiftKernel b x)
        (shiftKernel b u - ((u - R) + M_max) * shiftKernelNegDeriv b u) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => (x - R) + M_max) 1 u := by
      simpa using ((hasDerivAt_id u).sub_const R).add_const M_max
    have hp := h1.mul (hasDerivAt_shiftKernel hb u)
    have hval : 1 * shiftKernel b u + ((u - R) + M_max) * (-shiftKernelNegDeriv b u) =
        shiftKernel b u - ((u - R) + M_max) * shiftKernelNegDeriv b u := by ring
    rwa [hval] at hp
  have hint_phi := (continuous_shiftKernel hb).intervalIntegrable (μ := volume) R U
  have hint_psi : IntervalIntegrable (fun u : ℝ => ((u - R) + M_max) * shiftKernelNegDeriv b u) volume R U :=
    (((continuous_id.sub continuous_const).add continuous_const).mul
      (continuous_shiftKernelNegDeriv hb)).intervalIntegrable R U
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdG (hint_phi.sub hint_psi)
  have hsub := intervalIntegral.integral_sub hint_phi hint_psi
  linarith [show ((R - R) + M_max) * shiftKernel b R = M_max * shiftKernel b R by ring]

/-- Right-side discrete Stieltjes IBP on `(γ₀ + R α, γ₀ + U α]`:
if `N(γ₀ + R α, γ₀ + u α) ≤ (u - R) + M_max` for all `u ∈ [R, U]`, then
`∑_{γ₀ + R α < γ ≤ γ₀ + U α} m_ρ φ_b((γ - γ₀) / α) ≤ (2 + b) b / (2 R) + M_max (2b + b²) / (2(1 + R²))`. -/
lemma stieltjes_ibp_right {γ₀ α R U b M_max : ℝ} (hα : 0 < α) (hR : 0 < R) (hRU : R ≤ U)
    (hb : 0 ≤ b) (hM : 0 ≤ M_max)
    (hcnt : ∀ u : ℝ, R ≤ u → u ≤ U →
      (Zeta23.Ncount (γ₀ + R * α) (γ₀ + u * α) : ℝ) ≤ (u - R) + M_max) :
    (∑ ρ ∈ (Zeta23.zerosIn_finite (γ₀ + R * α) (γ₀ + U * α)).toFinset,
      (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α)) ≤
      (2 + b) * b / (2 * R) + M_max * ((2 * b + b ^ 2) / (2 * (1 + R ^ 2))) := by
  let S : Finset ℂ := (Zeta23.zerosIn_finite (γ₀ + R * α) (γ₀ + U * α)).toFinset
  have hpt : ∀ ρ ∈ S,
      shiftKernel b ((ρ.im - γ₀) / α) =
        shiftKernel b U +
          ∫ u in Set.Ioc R U,
            (if (ρ.im - γ₀) / α ≤ u then (1 : ℝ) else 0) * shiftKernelNegDeriv b u := by
    intro ρ hρ
    have hm := (Zeta23.zerosIn_finite (γ₀ + R * α) (γ₀ + U * α)).mem_toFinset.mp hρ
    set uρ : ℝ := (ρ.im - γ₀) / α
    have huR : R < uρ := (lt_div_iff₀ hα).mpr (by linarith [hm.2.1])
    have huU : uρ ≤ U := (div_le_iff₀ hα).mpr (by linarith [hm.2.2])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => -shiftKernel b u) (f' := shiftKernelNegDeriv b) (a := uρ) (b := U)
      (fun u _ => by
        have hd := (hasDerivAt_shiftKernel hb u).neg
        rwa [neg_neg] at hd)
      ((continuous_shiftKernelNegDeriv hb).intervalIntegrable uρ U)
    rw [intervalIntegral.integral_of_le huU] at hftc
    have hind : ∫ u in Set.Ioc R U, (if uρ ≤ u then (1 : ℝ) else 0) * shiftKernelNegDeriv b u =
        ∫ u in Set.Ioc uρ U, shiftKernelNegDeriv b u := by
      have hsub : Set.Ioc uρ U ⊆ Set.Ioc R U := fun x hx => ⟨lt_trans huR hx.1, hx.2⟩
      have h1 : ∫ x in Set.Ioc R U, (Set.Ioc uρ U).indicator (shiftKernelNegDeriv b) x =
          ∫ x in Set.Ioc uρ U, shiftKernelNegDeriv b x := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
      rw [← h1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ x ∂volume, x ≠ uρ := by
        have : volume ({uρ} : Set ℝ) = 0 := Real.volume_singleton
        rw [ae_iff]; simp
      filter_upwards [hne] with x hx hmem
      by_cases hle : uρ ≤ x
      · have hlt : uρ < x := lt_of_le_of_ne hle hx.symm
        simp only [hle, ite_true, one_mul]
        rw [Set.indicator_of_mem (show x ∈ Set.Ioc uρ U from ⟨hlt, hmem.2⟩)]
      · simp only [hle, ite_false, zero_mul]
        rw [Set.indicator_of_notMem (fun (hm' : x ∈ Set.Ioc uρ U) => hle hm'.1.le)]
    rw [hind]; linarith
  have hint_term : ∀ ρ ∈ S, IntegrableOn
      (fun u : ℝ => (Zeta23.zeroMult ρ : ℝ) * ((if (ρ.im - γ₀) / α ≤ u then (1 : ℝ) else 0) * shiftKernelNegDeriv b u))
      (Set.Ioc R U) := by
    intro ρ _
    have hbase : IntegrableOn (shiftKernelNegDeriv b) (Set.Ioc R U) :=
      (continuous_shiftKernelNegDeriv hb).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
        Set.Ioc_subset_Icc_self
    have hmeas : Measurable (fun u : ℝ => if (ρ.im - γ₀) / α ≤ u then (1 : ℝ) else (0 : ℝ)) :=
      Measurable.ite (measurableSet_Ici) measurable_const measurable_const
    refine (hbase.const_mul (Zeta23.zeroMult ρ : ℝ)).mono'
      ((measurable_const.mul (hmeas.mul (continuous_shiftKernelNegDeriv hb).measurable)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    have hnn := shiftKernelNegDeriv_nonneg hb (le_trans hR.le hu.1.le)
    split_ifs <;> simp [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn),
      mul_nonneg (Nat.cast_nonneg _) hnn]
  obtain ⟨hint_sum, hsum_int⟩ := integrable_and_integral_finset_sum S _ hint_term
  have hsum_eq : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α) =
      (Zeta23.Ncount (γ₀ + R * α) (γ₀ + U * α) : ℝ) * shiftKernel b U +
        ∫ u in Set.Ioc R U,
          (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (ρ.im - γ₀) / α ≤ u then (1 : ℝ) else 0)) *
            shiftKernelNegDeriv b u := by
    have h1 : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α) =
        (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel b U) +
        ∑ ρ ∈ S, ∫ u in Set.Ioc R U,
          (Zeta23.zeroMult ρ : ℝ) * ((if (ρ.im - γ₀) / α ≤ u then (1 : ℝ) else 0) * shiftKernelNegDeriv b u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [hpt ρ hρ, mul_add, integral_const_mul]
    rw [h1, ← Finset.sum_mul, ← hsum_int]
    congr 1
    · congr 1
      rw [← Nat.cast_sum]; congr 1
      unfold Zeta23.Ncount
      rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite (γ₀ + R * α) (γ₀ + U * α))]
    · refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ρ _ => by ring
  have hcount_u : ∀ u ∈ Set.Ioc R U,
      (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (ρ.im - γ₀) / α ≤ u then (1 : ℝ) else 0)) ≤
        (u - R) + M_max := by
    intro u hu
    have hfilt : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (ρ.im - γ₀) / α ≤ u then (1 : ℝ) else 0) =
        (Zeta23.Ncount (γ₀ + R * α) (γ₀ + u * α) : ℝ) := by
      have hite : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (ρ.im - γ₀) / α ≤ u then (1 : ℝ) else 0) =
          ∑ ρ ∈ S.filter (fun ρ => (ρ.im - γ₀) / α ≤ u), (Zeta23.zeroMult ρ : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
      rw [hite, ← Nat.cast_sum]; congr 1
      unfold Zeta23.Ncount
      rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite (γ₀ + R * α) (γ₀ + u * α))]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ρ
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Zeta23.zerosIn, Set.mem_ofPred_eq, S]
      constructor
      · rintro ⟨⟨hnt, hlo, _⟩, hle⟩
        exact ⟨hnt, hlo, by linarith [(div_le_iff₀ hα).mp hle]⟩
      · rintro ⟨hnt, hlo, hhi⟩
        exact ⟨⟨hnt, hlo, by nlinarith [hu.2]⟩, (div_le_iff₀ hα).mpr (by linarith)⟩
    rw [hfilt]; exact hcnt u hu.1.le hu.2
  have hint_dom : IntegrableOn (fun u : ℝ => ((u - R) + M_max) * shiftKernelNegDeriv b u) (Set.Ioc R U) :=
    (((continuous_id.sub continuous_const).add continuous_const).mul
      (continuous_shiftKernelNegDeriv hb)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      Set.Ioc_subset_Icc_self
  have hint_lhs : IntegrableOn
      (fun u : ℝ => (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (ρ.im - γ₀) / α ≤ u then (1 : ℝ) else 0)) *
        shiftKernelNegDeriv b u) (Set.Ioc R U) := by
    refine hint_sum.congr (ae_of_all _ fun u => ?_)
    dsimp only
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ρ _ => by ring
  have hint_mono : ∫ u in Set.Ioc R U,
      (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (ρ.im - γ₀) / α ≤ u then (1 : ℝ) else 0)) *
        shiftKernelNegDeriv b u ≤
      ∫ u in R..U, ((u - R) + M_max) * shiftKernelNegDeriv b u := by
    rw [intervalIntegral.integral_of_le hRU]
    refine setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioc fun u hu => ?_
    exact mul_le_mul_of_nonneg_right (hcount_u u hu) (shiftKernelNegDeriv_nonneg hb (le_trans hR.le hu.1.le))
  have hibp := ibp_shiftKernel_linear (R := R) (U := U) (M_max := M_max) hb
  have hU_cnt : (Zeta23.Ncount (γ₀ + R * α) (γ₀ + U * α) : ℝ) * shiftKernel b U ≤
      ((U - R) + M_max) * shiftKernel b U :=
    mul_le_mul_of_nonneg_right (hcnt U hRU le_rfl) (shiftKernel_nonneg hb U)
  have htail := integral_shiftKernel_tail_le hb hR hRU
  have hM_term : M_max * shiftKernel b R ≤ M_max * ((2 * b + b ^ 2) / (2 * (1 + R ^ 2))) :=
    mul_le_mul_of_nonneg_left (shiftKernel_le_quad hb R) hM
  linarith

/-- Left-side discrete Stieltjes IBP on `(γ₀ - U α, γ₀ - R α]`:
if `N(γ₀ - u α, γ₀ - R α) ≤ (u - R) + M_max` for all `u ∈ [R, U]`, then
`∑_{γ₀ - U α < γ ≤ γ₀ - R α} m_ρ φ_b((γ - γ₀) / α) ≤ (2 + b) b / (2 R) + M_max (2b + b²) / (2(1 + R²))`. -/
lemma stieltjes_ibp_left {γ₀ α R U b M_max : ℝ} (hα : 0 < α) (hR : 0 < R) (hRU : R ≤ U)
    (hb : 0 ≤ b) (hM : 0 ≤ M_max)
    (hcnt : ∀ u : ℝ, R ≤ u → u ≤ U →
      (Zeta23.Ncount (γ₀ - u * α) (γ₀ - R * α) : ℝ) ≤ (u - R) + M_max) :
    (∑ ρ ∈ (Zeta23.zerosIn_finite (γ₀ - U * α) (γ₀ - R * α)).toFinset,
      (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α)) ≤
      (2 + b) * b / (2 * R) + M_max * ((2 * b + b ^ 2) / (2 * (1 + R ^ 2))) := by
  let S : Finset ℂ := (Zeta23.zerosIn_finite (γ₀ - U * α) (γ₀ - R * α)).toFinset
  have hpt : ∀ ρ ∈ S,
      shiftKernel b ((ρ.im - γ₀) / α) =
        shiftKernel b U +
          ∫ u in Set.Ioc R U,
            (if (γ₀ - ρ.im) / α < u then (1 : ℝ) else 0) * shiftKernelNegDeriv b u := by
    intro ρ hρ
    have hm := (Zeta23.zerosIn_finite (γ₀ - U * α) (γ₀ - R * α)).mem_toFinset.mp hρ
    set uρ : ℝ := (γ₀ - ρ.im) / α
    have heven : shiftKernel b ((ρ.im - γ₀) / α) = shiftKernel b uρ := by
      rw [show (ρ.im - γ₀) / α = -uρ by dsimp only [uρ]; ring, shiftKernel_even]
    rw [heven]
    have huR : R ≤ uρ := (le_div_iff₀ hα).mpr (by linarith [hm.2.2])
    have huU : uρ < U := (div_lt_iff₀ hα).mpr (by linarith [hm.2.1])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => -shiftKernel b u) (f' := shiftKernelNegDeriv b) (a := uρ) (b := U)
      (fun u _ => by
        have hd := (hasDerivAt_shiftKernel hb u).neg
        rwa [neg_neg] at hd)
      ((continuous_shiftKernelNegDeriv hb).intervalIntegrable uρ U)
    rw [intervalIntegral.integral_of_le huU.le] at hftc
    have hind : ∫ u in Set.Ioc R U, (if uρ < u then (1 : ℝ) else 0) * shiftKernelNegDeriv b u =
        ∫ u in Set.Ioc uρ U, shiftKernelNegDeriv b u := by
      have hsub : Set.Ioc uρ U ⊆ Set.Ioc R U := fun x hx => ⟨lt_of_le_of_lt huR hx.1, hx.2⟩
      have h1 : ∫ x in Set.Ioc R U, (Set.Ioc uρ U).indicator (shiftKernelNegDeriv b) x =
          ∫ x in Set.Ioc uρ U, shiftKernelNegDeriv b x := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      by_cases hlt : uρ < x
      · simp only [hlt, ite_true, one_mul]
        rw [Set.indicator_of_mem (show x ∈ Set.Ioc uρ U from ⟨hlt, hx.2⟩)]
      · simp only [hlt, ite_false, zero_mul]
        rw [Set.indicator_of_notMem (fun (hm' : x ∈ Set.Ioc uρ U) => hlt hm'.1)]
    rw [hind]; linarith
  have hint_term : ∀ ρ ∈ S, IntegrableOn
      (fun u : ℝ => (Zeta23.zeroMult ρ : ℝ) * ((if (γ₀ - ρ.im) / α < u then (1 : ℝ) else 0) * shiftKernelNegDeriv b u))
      (Set.Ioc R U) := by
    intro ρ _
    have hbase : IntegrableOn (shiftKernelNegDeriv b) (Set.Ioc R U) :=
      (continuous_shiftKernelNegDeriv hb).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
        Set.Ioc_subset_Icc_self
    have hmeas : Measurable (fun u : ℝ => if (γ₀ - ρ.im) / α < u then (1 : ℝ) else (0 : ℝ)) :=
      Measurable.ite (measurableSet_Ioi) measurable_const measurable_const
    refine (hbase.const_mul (Zeta23.zeroMult ρ : ℝ)).mono'
      ((measurable_const.mul (hmeas.mul (continuous_shiftKernelNegDeriv hb).measurable)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    have hnn := shiftKernelNegDeriv_nonneg hb (le_trans hR.le hu.1.le)
    split_ifs <;> simp [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn),
      mul_nonneg (Nat.cast_nonneg _) hnn]
  obtain ⟨hint_sum, hsum_int⟩ := integrable_and_integral_finset_sum S _ hint_term
  have hsum_eq : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α) =
      (Zeta23.Ncount (γ₀ - U * α) (γ₀ - R * α) : ℝ) * shiftKernel b U +
        ∫ u in Set.Ioc R U,
          (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (γ₀ - ρ.im) / α < u then (1 : ℝ) else 0)) *
            shiftKernelNegDeriv b u := by
    have h1 : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α) =
        (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * shiftKernel b U) +
        ∑ ρ ∈ S, ∫ u in Set.Ioc R U,
          (Zeta23.zeroMult ρ : ℝ) * ((if (γ₀ - ρ.im) / α < u then (1 : ℝ) else 0) * shiftKernelNegDeriv b u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [hpt ρ hρ, mul_add, integral_const_mul]
    rw [h1, ← Finset.sum_mul, ← hsum_int]
    congr 1
    · congr 1
      rw [← Nat.cast_sum]; congr 1
      unfold Zeta23.Ncount
      rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite (γ₀ - U * α) (γ₀ - R * α))]
    · refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ρ _ => by ring
  have hcount_u : ∀ u ∈ Set.Ioc R U,
      (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (γ₀ - ρ.im) / α < u then (1 : ℝ) else 0)) ≤
        (u - R) + M_max := by
    intro u hu
    have hfilt : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (γ₀ - ρ.im) / α < u then (1 : ℝ) else 0) =
        (Zeta23.Ncount (γ₀ - u * α) (γ₀ - R * α) : ℝ) := by
      have hite : ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (γ₀ - ρ.im) / α < u then (1 : ℝ) else 0) =
          ∑ ρ ∈ S.filter (fun ρ => (γ₀ - ρ.im) / α < u), (Zeta23.zeroMult ρ : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
      rw [hite, ← Nat.cast_sum]; congr 1
      unfold Zeta23.Ncount
      rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite (γ₀ - u * α) (γ₀ - R * α))]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ρ
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Zeta23.zerosIn, Set.mem_ofPred_eq, S]
      constructor
      · rintro ⟨⟨hnt, _, hhi⟩, hlt⟩
        exact ⟨hnt, by linarith [(div_lt_iff₀ hα).mp hlt], hhi⟩
      · rintro ⟨hnt, hlo, hhi⟩
        exact ⟨⟨hnt, by nlinarith [hu.2], hhi⟩, (div_lt_iff₀ hα).mpr (by linarith)⟩
    rw [hfilt]; exact hcnt u hu.1.le hu.2
  have hint_dom : IntegrableOn (fun u : ℝ => ((u - R) + M_max) * shiftKernelNegDeriv b u) (Set.Ioc R U) :=
    (((continuous_id.sub continuous_const).add continuous_const).mul
      (continuous_shiftKernelNegDeriv hb)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      Set.Ioc_subset_Icc_self
  have hint_lhs : IntegrableOn
      (fun u : ℝ => (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (γ₀ - ρ.im) / α < u then (1 : ℝ) else 0)) *
        shiftKernelNegDeriv b u) (Set.Ioc R U) := by
    refine hint_sum.congr (ae_of_all _ fun u => ?_)
    dsimp only
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ρ _ => by ring
  have hint_mono : ∫ u in Set.Ioc R U,
      (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * (if (γ₀ - ρ.im) / α < u then (1 : ℝ) else 0)) *
        shiftKernelNegDeriv b u ≤
      ∫ u in R..U, ((u - R) + M_max) * shiftKernelNegDeriv b u := by
    rw [intervalIntegral.integral_of_le hRU]
    refine setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioc fun u hu => ?_
    exact mul_le_mul_of_nonneg_right (hcount_u u hu) (shiftKernelNegDeriv_nonneg hb (le_trans hR.le hu.1.le))
  have hibp := ibp_shiftKernel_linear (R := R) (U := U) (M_max := M_max) hb
  have hU_cnt : (Zeta23.Ncount (γ₀ - U * α) (γ₀ - R * α) : ℝ) * shiftKernel b U ≤
      ((U - R) + M_max) * shiftKernel b U :=
    mul_le_mul_of_nonneg_right (hcnt U hRU le_rfl) (shiftKernel_nonneg hb U)
  have htail := integral_shiftKernel_tail_le hb hR hRU
  have hM_term : M_max * shiftKernel b R ≤ M_max * ((2 * b + b ^ 2) / (2 * (1 + R ^ 2))) :=
    mul_le_mul_of_nonneg_left (shiftKernel_le_quad hb R) hM
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `shiftKernel_le_quad` and `integral_shiftKernel_le_half_pi_mul` at `b = 1, U = 1`. -/
example :
    shiftKernel 1 1 ≤ (2 * 1 + 1 ^ 2) / (2 * (1 + 1 ^ 2)) ∧
    ∫ u in (0 : ℝ)..1, shiftKernel 1 u ≤ (Real.pi / 2) * 1 :=
  ⟨shiftKernel_le_quad zero_le_one 1, integral_shiftKernel_le_half_pi_mul zero_le_one zero_le_one⟩

end MultiscaleBulk.Bulk
