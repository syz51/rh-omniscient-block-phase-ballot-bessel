/-
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`zeta23/Zeta23/WeilEF/Effective.lean`).
SPDX-License-Identifier: Apache-2.0
Local modifications: split under `FormalMath.Zeta23.WeilEF.Effective` to stay under 700 lines for Lean `v4.36.0`.
-/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/Effective.lean — effective-EF extractions: explicit numeric constants for the
three remaining existential links in the EF pipeline.

E1. zeta_growth_quarter_explicit : ∀ s, 1/4 ≤ re ≤ 2 → 1 ≤ |im| → ‖ζ s‖ ≤ C₁ * |im| ^ 1
    with a named rational C₁ (the Euler–Maclaurin riemannZeta0
    pieces are all explicitly bounded inside).
E2. zeta_local_zero_count_explicit : N(t,t+1] ≤ A₀ * log(|t|+3) with named A₀
    (ZerosBound at radii (0.84, 0.95)-ish × the B from E1).
E3. mu_increment_explicit : |μ(t+r) − μ(t)| ≤ K(|r| + r²)/t with named K (from
    digamma_stirling's ≤ 3/im² remainder + the explicit main-term derivative).
-/
import FormalMath.Zeta23.WeilEF.EffectivePart1

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory Real Set

namespace Zeta23
namespace WeilEF

/-! ## E2(iii) brick 1: the Gamma-norm bound -/

/-- |Γ(z)| ≤ Γ(Re z) for Re z > 0 (integral representation + pointwise norm). -/
theorem norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  calc ‖∫ x in Set.Ioi (0:ℝ), ((-x).exp : ℂ) * (x:ℂ) ^ (z - 1)‖
      ≤ ∫ x in Set.Ioi (0:ℝ), ‖((-x).exp : ℂ) * (x:ℂ) ^ (z - 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ioi (0:ℝ), Real.exp (-x) * x ^ (z.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
        have hx0 : (0:ℝ) < x := hx
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        simp

/-- ξ(s) := s(s−1)/2·Λ₀(s) + 1/2 — ENTIRE by construction (Λ₀ = completedRiemannZeta₀),
and equal to s(s−1)/2·Λ(s) away from {0, 1} (algebra with Λ = Λ₀ − 1/s − 1/(1−s)). -/
noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) / 2 * completedRiemannZeta₀ s + 1/2

theorem xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).div_const 2).mul
    differentiable_completedZeta₀).add_const _

theorem xi_eq (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  unfold xi
  rw [completedRiemannZeta_eq]
  have h1s : (1:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

/-- The ξ functional equation ξ(1−s) = ξ(s). -/
theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem xi_two : xi 2 = (Real.pi : ℂ) / 6 := by
  rw [xi_eq 2 (by norm_num) (by norm_num)]
  have hΓ : Complex.Gammaℝ 2 ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ ?_
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by
        exact_mod_cast Real.pi_ne_zero))
    · rw [show (2:ℂ)/2 = 1 by norm_num, Complex.Gamma_one]
      norm_num
  have hz : riemannZeta 2 = completedRiemannZeta 2 / Complex.Gammaℝ 2 :=
    riemannZeta_def_of_ne_zero (by norm_num)
  have hΛ2 : completedRiemannZeta 2 = Complex.Gammaℝ 2 * riemannZeta 2 := by
    rw [hz]
    field_simp
  rw [hΛ2]
  have hΓval : Complex.Gammaℝ 2 = 1 / (Real.pi : ℂ) := by
    rw [Complex.Gammaℝ_def, show (2:ℂ)/2 = 1 by norm_num, Complex.Gamma_one, mul_one,
      show (-(2:ℂ))/2 = -1 by norm_num]
    rw [Complex.cpow_neg_one]
    norm_num
  have hζ2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
  rw [hΓval, hζ2]
  field_simp
  ring

/-- Γ(x) ≤ 24 on [1/4, 5] (recurrence to [2,4] + monotonicity on [2,∞) + Γ(4) = 6, Γ(5) = 24). -/
theorem Real_Gamma_le_24 {x : ℝ} (hx1 : (1/4 : ℝ) ≤ x) (hx2 : x ≤ 5) :
    Real.Gamma x ≤ 24 := by
  have hΓ4 : Real.Gamma 4 = 6 := by
    rw [show (4:ℝ) = (3:ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hΓ5 : Real.Gamma 5 = 24 := by
    rw [show (5:ℝ) = (4:ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rcases le_or_gt 2 x with h2 | h2
  · -- monotone branch
    calc Real.Gamma x ≤ Real.Gamma 5 :=
          Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr h2)
            (Set.mem_Ici.mpr (by norm_num)) hx2
      _ = 24 := hΓ5
  · -- recurrence branch: Γ(x) = Γ(x+2)/(x(x+1)), x+2 ∈ [9/4, 4)
    have hx0 : (0:ℝ) < x := by linarith
    have hrec : Real.Gamma (x + 2) = (x + 1) * x * Real.Gamma x := by
      rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
        Real.Gamma_add_one (by linarith)]
      ring
    have hG2 : Real.Gamma (x + 2) ≤ 6 := by
      rcases le_or_gt 2 (x + 2) with h | h
      · calc Real.Gamma (x + 2) ≤ Real.Gamma 4 :=
            Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr h)
              (Set.mem_Ici.mpr (by norm_num)) (by linarith)
          _ = 6 := hΓ4
      · linarith
    have hge : (1/4 : ℝ) * (5/4) ≤ x * (x + 1) := by nlinarith
    have hΓpos : (0:ℝ) < Real.Gamma x := Real.Gamma_pos_of_pos hx0
    have h6 : (x + 1) * x * Real.Gamma x ≤ 6 := by
      rw [← hrec]
      exact hG2
    nlinarith

/-- Pointwise bound for ξ on the right half-strip of the disk: for 1/2 ≤ Re s ≤ 10, s ≠ 1,
‖ξ(s)‖ ≤ ‖s‖/2·24·(‖s−1‖·(1/2 + ‖s‖/Re s) + 1). -/
theorem xi_norm_le_right {s : ℂ} (hre : (1/2 : ℝ) ≤ s.re) (hs1 : s ≠ 1)
    (hup : s.re ≤ 10) :
    ‖xi s‖ ≤ ‖s‖ / 2 * 24 * (‖s - 1‖ * (1/2 + ‖s‖ / s.re) + 1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hrepos : (0:ℝ) < s.re := by linarith
  rw [xi_eq s hs0 hs1]
  have hζ := Zeta23.RvM.norm_riemannZeta_le_of_re_pos hrepos hs1
  have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hrepos
  have hΛ : completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s := by
    have h := riemannZeta_def_of_ne_zero hs0
    rw [h]
    field_simp
  have hΓnorm : ‖Complex.Gammaℝ s‖ ≤ 24 := by
    rw [Complex.Gammaℝ_def, norm_mul]
    have h1 : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hexp : (-s / 2).re = -(s.re / 2) := by
        simp
        ring
      rw [hexp, Real.rpow_neg Real.pi_pos.le]
      have hππ : (1:ℝ) ≤ Real.pi ^ (s.re / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by linarith)
      rw [inv_le_one_iff₀]
      right
      exact hππ
    have h2 : ‖Complex.Gamma (s / 2)‖ ≤ 24 := by
      have hre2 : (0:ℝ) < (s / 2).re := by
        have : (s / 2).re = s.re / 2 := by
          rw [Complex.div_ofNat_re]
        rw [this]
        linarith
      calc ‖Complex.Gamma (s / 2)‖ ≤ Real.Gamma ((s / 2).re) := norm_Gamma_le_Gamma_re hre2
        _ ≤ 24 := by
            have heq : (s / 2).re = s.re / 2 := by
              rw [Complex.div_ofNat_re]
            refine Real_Gamma_le_24 ?_ ?_
            · rw [heq]
              linarith
            · rw [heq]
              linarith
    calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ ≤ 1 * 24 := by
          exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = 24 := by norm_num
  have hprod : ‖(s - 1) * riemannZeta s‖ ≤ ‖s - 1‖ * (1/2 + ‖s‖ / s.re) + 1 := by
    rw [norm_mul]
    have h1 : ‖s - 1‖ * ‖riemannZeta s‖
        ≤ ‖s - 1‖ * (1/2 + 1 / ‖1 - s‖ + ‖s‖ / s.re) :=
      mul_le_mul_of_nonneg_left hζ (norm_nonneg _)
    have h2 : ‖s - 1‖ * (1 / ‖1 - s‖) ≤ 1 := by
      rw [norm_sub_rev]
      rcases eq_or_ne (‖(1:ℂ) - s‖) 0 with h | h
      · rw [h]
        norm_num
      · rw [mul_one_div, div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]
    nlinarith [norm_nonneg (s - 1), norm_nonneg s, norm_nonneg (riemannZeta s),
      div_nonneg (norm_nonneg s) hrepos.le]
  calc ‖s * (s - 1) / 2 * completedRiemannZeta s‖
      = ‖s‖ / 2 * (‖Complex.Gammaℝ s‖ * ‖(s - 1) * riemannZeta s‖) := by
        rw [hΛ]
        rw [show s * (s - 1) / 2 * (Complex.Gammaℝ s * riemannZeta s)
          = s / 2 * (Complex.Gammaℝ s * ((s - 1) * riemannZeta s)) by ring]
        rw [norm_mul, norm_mul, norm_div]
        simp
    _ ≤ ‖s‖ / 2 * (24 * (‖s - 1‖ * (1/2 + ‖s‖ / s.re) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul hΓnorm hprod (norm_nonneg _) (by norm_num)
    _ = ‖s‖ / 2 * 24 * (‖s - 1‖ * (1/2 + ‖s‖ / s.re) + 1) := by ring

/-- Numeric ξ-bound on the counting disk: ‖ξ(s)‖ ≤ 32000 for ‖s − 2‖ ≤ 1992/250 (= 7.968). -/
theorem xi_norm_le_ball {s : ℂ} (hs : ‖s - (2:ℂ)‖ ≤ 1992/250) : ‖xi s‖ ≤ 32000 := by
  have hnorm_s : ‖s‖ ≤ 2 + 1992/250 := by
    calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
      _ ≤ ‖s - (2:ℂ)‖ + ‖(2:ℂ)‖ := norm_add_le _ _
      _ ≤ 1992/250 + 2 := by
          have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
          linarith [h2 ▸ le_refl (‖(2:ℂ)‖)]
      _ = 2 + 1992/250 := by ring
  have hre_bounds : -6 ≤ s.re ∧ s.re ≤ 10 := by
    have h := Complex.abs_re_le_norm (s - 2)
    have hre2 : (s - 2).re = s.re - 2 := by simp
    rw [hre2] at h
    have := abs_le.mp (h.trans hs)
    constructor <;> linarith [this.1, this.2]
  rcases le_or_gt (1/2 : ℝ) s.re with hgt | hlt
  · -- right branch
    rcases eq_or_ne s 1 with rfl | hs1
    · -- ξ(1) = 1/2
      have : xi 1 = 1/2 := by
        unfold xi
        norm_num
      rw [this]
      rw [show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
      norm_num
    · have h := xi_norm_le_right hgt hs1 hre_bounds.2
      have hs1n : ‖s - 1‖ ≤ 1 + 1992/250 := by
        calc ‖s - 1‖ = ‖(s - 2) + 1‖ := by ring_nf
          _ ≤ ‖s - (2:ℂ)‖ + ‖(1:ℂ)‖ := norm_add_le _ _
          _ ≤ 1992/250 + 1 := by
              have h1 : ‖(1:ℂ)‖ = 1 := by norm_num
              linarith [h1 ▸ le_refl (‖(1:ℂ)‖)]
          _ = 1 + 1992/250 := by ring
      have hdiv : ‖s‖ / s.re ≤ (2 + 1992/250) / (1/2) := by
        have h1 : ‖s‖ / s.re ≤ ‖s‖ / (1/2) := by
          gcongr
        refine h1.trans ?_
        gcongr
      refine h.trans ?_
      calc ‖s‖ / 2 * 24 * (‖s - 1‖ * (1/2 + ‖s‖ / s.re) + 1)
          ≤ (2 + 1992/250) / 2 * 24
            * ((1 + 1992/250) * (1/2 + (2 + 1992/250) / (1/2)) + 1) := by
            gcongr
        _ ≤ 32000 := by norm_num
  · -- left branch: reflect through the functional equation
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [← xi_one_sub 0]
      have h1 : (1:ℂ) - 0 = 1 := by norm_num
      rw [h1]
      have : xi 1 = 1/2 := by
        unfold xi
        norm_num
      rw [this, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
      norm_num
    · rw [← xi_one_sub s]
      have hwre : (1/2 : ℝ) ≤ (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have hwre10 : (1 - s).re ≤ 10 := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith [hre_bounds.1]
      have hw1 : (1 : ℂ) - s ≠ 1 := by
        intro h
        exact hs0 (by linear_combination -h)
      have h := xi_norm_le_right hwre hw1 hwre10
      have hns : ‖s‖ ≤ 2 + 1992/250 := hnorm_s
      have hn1s : ‖(1:ℂ) - s‖ ≤ 3 + 1992/250 := by
        calc ‖(1:ℂ) - s‖ ≤ ‖(1:ℂ)‖ + ‖s‖ := norm_sub_le _ _
          _ ≤ 1 + (2 + 1992/250) := by
              have h1 : ‖(1:ℂ)‖ = 1 := by norm_num
              linarith [h1 ▸ le_refl (‖(1:ℂ)‖)]
          _ = 3 + 1992/250 := by ring
      have hmid : ‖(1:ℂ) - s - 1‖ = ‖s‖ := by
        rw [show (1:ℂ) - s - 1 = -s by ring, norm_neg]
      have hdivw : ‖(1:ℂ) - s‖ / (1 - s).re ≤ (3 + 1992/250) / (1/2) := by
        have h1 : ‖(1:ℂ) - s‖ / (1 - s).re ≤ ‖(1:ℂ) - s‖ / (1/2) := by
          gcongr
        refine h1.trans ?_
        gcongr
      refine h.trans ?_
      rw [hmid]
      calc ‖(1:ℂ) - s‖ / 2 * 24 * (‖s‖ * (1/2 + ‖(1:ℂ) - s‖ / (1 - s).re) + 1)
          ≤ (3 + 1992/250) / 2 * 24
            * ((2 + 1992/250) * (1/2 + (3 + 1992/250) / (1/2)) + 1) := by
            gcongr
        _ ≤ 32000 := by norm_num

set_option maxHeartbeats 1600000 in
/-- **E2(ii): the small-box count.**  For |t + 1/2| < 6, N(t, t+1] ≤ 144 (Jensen/Landau disk
for ξ at centre 2, radius 83/10, with the numeric ball bound ‖ξ‖ ≤ 32000 = 62000·‖ξ(2)‖·…). -/
theorem zeta_local_count_box (t : ℝ) (hc : |t + 1/2| < 6) :
    (Zeta23.Ncount t (t + 1) : ℝ) ≤ 144 := by
  have hfa : AnalyticOnNhd ℂ xi (Metric.closedBall (2:ℂ) (83/10)) := fun s _ =>
    xi_differentiable.analyticAt s
  have hxi2 : xi 2 ≠ 0 := by
    rw [xi_two]
    simp only [ne_eq, div_eq_zero_iff]
    push Not
    constructor
    · exact_mod_cast Real.pi_ne_zero
    · norm_num
  have hxi2norm : ‖xi 2‖ = Real.pi / 6 := by
    rw [xi_two]
    rw [show ((Real.pi : ℂ) / 6) = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hB2 : (2:ℝ) ≤ 62000 := by norm_num
  have hfB : ∀ w ∈ Metric.closedBall (2:ℂ) (24/25 * (83/10)), ‖xi w‖ ≤ 62000 * ‖xi 2‖ := by
    intro w hw
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    have hw' : ‖w - (2:ℂ)‖ ≤ 1992/250 := le_trans hw (by norm_num)
    calc ‖xi w‖ ≤ 32000 := xi_norm_le_ball hw'
      _ ≤ 62000 * (Real.pi / 6) := by nlinarith [Real.pi_gt_d2]
      _ = 62000 * ‖xi 2‖ := by rw [hxi2norm]
  obtain ⟨Z, hZset, hZcount, -⟩ := Zeta23.WeilEF.logDeriv_partial_fraction_disk
    (f := xi) (by norm_num : (0:ℝ) < 83/10) hfa hxi2 hB2 hfB
  -- the window sits inside the zero-ball
  have hhalfwin : Zeta23.zetaZeroConfig.window t (t + 1) ⊆ (Z : Set ℂ) := by
    rintro ρ ⟨hcar, him1, him2⟩
    rw [hZset]
    have hnz : Zeta23.IsNontrivialZero ρ := hcar
    have hre0 : 0 < ρ.re := hnz.2.1
    have hre1 : ρ.re < 1 := hnz.2.2
    have hΛ0 : completedRiemannZeta ρ = 0 :=
      (Zeta23.RvM.completedRiemannZeta_eq_zero_iff_of_re_pos hre0).mpr hnz.1
    have hρ0 : ρ ≠ 0 := by
      intro h
      rw [h] at hre0
      norm_num at hre0
    have hρ1 : ρ ≠ 1 := by
      intro h
      rw [h] at hre1
      norm_num at hre1
    refine ⟨?_, ?_⟩
    · -- ball membership: |im ρ| ≤ 13/2 and re ∈ (0,1): distance to 2 ≤ sqrt(4 + 42.25) ≤ 7.3
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have him : |ρ.im| ≤ 13/2 := by
        rw [abs_le]
        have h1 := abs_lt.mp hc
        constructor <;> linarith
      have hnormsq : ‖ρ - (2:ℂ)‖ ^ 2 = (ρ.re - 2) ^ 2 + ρ.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have h1 : (ρ - (2:ℂ)).re = ρ.re - 2 := by simp
        have h2 : (ρ - (2:ℂ)).im = ρ.im := by simp
        rw [h1, h2]
        ring
      have hsq : ‖ρ - (2:ℂ)‖ ^ 2 ≤ (22/25 * (83/10)) ^ 2 := by
        rw [hnormsq]
        have ha := abs_le.mp him
        nlinarith
      nlinarith [norm_nonneg (ρ - (2:ℂ))]
    · -- xi ρ = 0
      rw [xi_eq ρ hρ0 hρ1, hΛ0]
      ring
  -- orders: ord_xi = zeroMult on the window
  have hord : ∀ ρ ∈ Zeta23.zetaZeroConfig.window t (t + 1),
      (Zeta23.zetaZeroConfig.mult ρ : ℝ) ≤ (analyticOrderNatAt xi ρ : ℝ) := by
    intro ρ hρ
    obtain ⟨hcar, -, -⟩ := hρ
    have hnz : Zeta23.IsNontrivialZero ρ := hcar
    have hre0 : 0 < ρ.re := hnz.2.1
    have hre1 : ρ.re < 1 := hnz.2.2
    have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hre0; norm_num at hre0
    have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hre1; norm_num at hre1
    have hcongr : analyticOrderNatAt xi ρ = analyticOrderNatAt completedRiemannZeta ρ := by
      have hopen : IsOpen {s : ℂ | s ≠ 0 ∧ s ≠ 1} := by
        rw [Set.ofPred_and]
        exact isOpen_compl_singleton.inter isOpen_compl_singleton
      have hmem : ρ ∈ {s : ℂ | s ≠ 0 ∧ s ≠ 1} := ⟨hρ0, hρ1⟩
      have hev : xi =ᶠ[nhds ρ] (fun s => s * (s - 1) / 2) * completedRiemannZeta := by
        refine Filter.eventually_of_mem (hopen.mem_nhds hmem) (fun s hs => ?_)
        exact xi_eq s hs.1 hs.2
      have hpre : AnalyticAt ℂ (fun s : ℂ => s * (s - 1) / 2) ρ := by
        apply Differentiable.analyticAt
        exact (differentiable_id.mul (differentiable_id.sub_const 1)).div_const 2
      have hΛa : AnalyticAt ℂ completedRiemannZeta ρ :=
        Zeta23.RvM.analyticAt_completedRiemannZeta hρ0 hρ1
      have hpre0 : analyticOrderAt (fun s : ℂ => s * (s - 1) / 2) ρ = 0 := by
        rw [hpre.analyticOrderAt_eq_zero]
        intro h
        have h2 : ρ * (ρ - 1) = 0 := by
          field_simp at h
          simpa using h
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact hρ0 h3
        · exact hρ1 (by linear_combination h3)
      unfold analyticOrderNatAt
      rw [analyticOrderAt_congr hev, analyticOrderAt_mul hpre hΛa, hpre0, zero_add]
    rw [hcongr, Zeta23.RvM.analyticOrderNatAt_completedRiemannZeta hre0 hρ1]
    exact le_refl _
  -- assemble
  have hWfin : (Zeta23.zetaZeroConfig.window t (t + 1)).Finite :=
    Zeta23.zetaZeroConfig.window_finite t (t + 1)
  have hNle : (Zeta23.Ncount t (t + 1) : ℝ) = (Zeta23.zetaZeroConfig.N t (t + 1) : ℝ) := by
    rw [Zeta23.zetaZeroConfig_N]
  rw [hNle]
  have hsum : (Zeta23.zetaZeroConfig.N t (t + 1) : ℝ)
      ≤ ∑ ρ ∈ Z, (analyticOrderNatAt xi ρ : ℝ) := by
    have hN : (Zeta23.zetaZeroConfig.N t (t + 1) : ℝ)
        = ∑ ρ ∈ hWfin.toFinset, (Zeta23.zetaZeroConfig.mult ρ : ℝ) := by
      have h1 : Zeta23.zetaZeroConfig.N t (t + 1)
          = ∑ ρ ∈ hWfin.toFinset, Zeta23.zetaZeroConfig.mult ρ := by
        rw [ZeroConfig.N, finsum_mem_eq_finite_toFinset_sum _ hWfin]
      rw [h1]
      push_cast
      rfl
    rw [hN]
    have hsub2 : hWfin.toFinset ⊆ Z := by
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      exact Finset.mem_coe.mp (hhalfwin hρ)
    calc ∑ ρ ∈ hWfin.toFinset, (Zeta23.zetaZeroConfig.mult ρ : ℝ)
        ≤ ∑ ρ ∈ hWfin.toFinset, (analyticOrderNatAt xi ρ : ℝ) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          rw [Set.Finite.mem_toFinset] at hρ
          exact hord ρ hρ
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt xi ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun ρ _ _ => by positivity)
  refine hsum.trans ?_
  refine hZcount.trans ?_
  -- 12·log 62000 ≤ 144
  have hlp : (0:ℝ) < Real.log ((24/25 : ℝ)/(22/25)) := by
    rw [show ((24/25 : ℝ))/(22/25) = 12/11 by norm_num]
    exact Real.log_pos (by norm_num)
  have hlog1211 : (1:ℝ)/12 ≤ Real.log ((24/25 : ℝ)/(22/25)) := by
    rw [show ((24/25 : ℝ))/(22/25) = 12/11 by norm_num]
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 11/12 by norm_num)
    rw [show (11/12:ℝ) = (12/11)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have hlogB : Real.log 62000 ≤ 12 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have h12 : (2.7182818283:ℝ) ^ (12:ℕ) ≤ Real.exp 12 := by
      have : Real.exp 12 = (Real.exp 1) ^ (12:ℕ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [this]
      gcongr
    calc (62000:ℝ) ≤ 2.7182818283 ^ (12:ℕ) := by norm_num
      _ ≤ Real.exp 12 := h12
  have hlogBnn : (0:ℝ) ≤ Real.log 62000 := Real.log_nonneg (by norm_num)
  calc 1 / Real.log ((24/25 : ℝ)/(22/25)) * Real.log 62000
      ≤ 12 * Real.log 62000 := by
        refine mul_le_mul_of_nonneg_right ?_ hlogBnn
        rw [div_le_iff₀ hlp]
        linarith
    _ ≤ 12 * 12 := by linarith
    _ = 144 := by norm_num

/-- **E2 — the fully explicit local zero count**:
N(t, t+1] ≤ 540000000·log(|t|+3) for every t ∈ ℝ, unconditionally. -/
theorem zeta_local_zero_count_explicit (t : ℝ) :
    (Zeta23.Ncount t (t + 1) : ℝ) ≤ 540000000 * Real.log (|t| + 3) := by
  rcases le_or_gt 6 (|t + 1/2|) with h | h
  · exact zeta_local_count_explicit_large t h
  · refine (zeta_local_count_box t h).trans ?_
    have h1 : (1:ℝ) ≤ Real.log (|t| + 3) := by
      rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg t])]
      have := Real.exp_one_lt_d9
      linarith [abs_nonneg t]
    nlinarith

end WeilEF
end Zeta23

/-- Module export witness: `Zeta23.WeilEF.zeta_local_zero_count_explicit` is well-typed in the ported environment. -/
example := @Zeta23.WeilEF.zeta_local_zero_count_explicit
