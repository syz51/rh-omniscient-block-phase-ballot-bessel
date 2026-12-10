/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_GonekPart2A_Detour

/-!
# Track 3A — Landau–Gonek Part 2B: Sharp Horizontal Contour Bound

Assembles the horizontal contour bound `horizontal_integral_bound` from
`T3A_GonekPart2A_Detour` (`pole_horiz_integral_le`, `close_zeros_reflect_eq`,
`horiz_regular_part_bound`) and `Zeta23.WeilEF.zeta_logDeriv_partial_fraction`:
for `x > 1`, `c = gonekC x`, and any zero-free height `T ≥ 7`,
`‖HIntegral (fun s => xPow x s * logDeriv completedRiemannZeta s) (1 - c) c T‖
  ≤ C * x * log (T + 3) * log (log (3 * x))`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set

namespace HardGapBarrier1.LandauGonek

noncomputable section

private lemma log_eight_le_three : Real.log (2 / (1 / 4 : ℝ)) ≤ 3 := by
  rw [show (2 : ℝ) / (1 / 4 : ℝ) = 8 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

private lemma log_forty_le_four : Real.log (2 / (1 / 20 : ℝ)) ≤ 4 := by
  rw [show (2 : ℝ) / (1 / 20 : ℝ) = 40 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsq : (7 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have h4 : Real.exp 4 = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  nlinarith

/-- Helper: every zero `ρ` in a partial-fraction ball around `2 ± i T` has `ρ.im ≠ ±T`
when `ζ` is zero-free on `[1/2, 2] × {±T}`. -/
private lemma zero_im_ne_of_zero_free {T y : ℝ} (hy : y = T ∨ y = -T)
    (hzf : ∀ s : ℂ, (s.im = T ∨ s.im = -T) → 1 / 2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0)
    {ρ : ℂ} (hnt : Zeta23.IsNontrivialZero ρ) : ρ.im ≠ y := by
  intro him
  rcases le_or_gt (1 / 2 : ℝ) ρ.re with hge | hlt
  · exact hzf ρ (by rcases hy with rfl | rfl <;> [exact Or.inl him; exact Or.inr him])
      hge (by linarith [hnt.2.2]) hnt.1
  · have hne1 : ρ ≠ 1 := hnt.not_trivial.2
    have hne_nat : ∀ n : ℕ, ρ ≠ -n := fun n h => by
      have := hnt.2.1; rw [h] at this; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1z : riemannZeta (1 - ρ) = 0 := by
      rw [riemannZeta_one_sub hne_nat hne1, hnt.1, mul_zero]
    have him' : (1 - ρ).im = T ∨ (1 - ρ).im = -T := by
      simp only [Complex.sub_im, Complex.one_im, zero_sub]
      rcases hy with rfl | rfl
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    exact hzf (1 - ρ) him' (by simp; linarith) (by simp; linarith [hnt.2.1]) h1z

/-- Helper: continuity of `u ↦ x^s Λ'/Λ(s)` along a zero-free horizontal segment `[1 - c, c]`. -/
private lemma continuousAt_horiz_integrand {x T c : ℝ} (hc2 : c < 3 / 2) (hT : 7 ≤ T)
    (hzf : ∀ s : ℂ, (s.im = T ∨ s.im = -T) → 1 / 2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0)
    {σ : ℝ} (hσ1 : 1 - c ≤ σ) (hσ2 : σ ≤ c) :
    ContinuousAt (fun u : ℝ => xPow x ((u : ℂ) + (T : ℂ) * I) *
      logDeriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * I)) σ := by
  set s : ℂ := (σ : ℂ) + (T : ℂ) * I
  have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
  have hΛne : completedRiemannZeta s ≠ 0 := by
    rcases le_or_gt (1 / 2 : ℝ) σ with hge | hlt
    · have hζ := hzf s (Or.inl (by simp [s])) (by simp [s]; linarith) (by simp [s]; linarith)
      exact ((Zeta23.RvM.completedRiemannZeta_eq_zero_iff_of_re_pos (by simp [s]; linarith)).not).mpr hζ
    · set s' : ℂ := ((1 - σ : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I
      have hs'eq : 1 - s' = s := by simp only [s, s']; push_cast; ring
      rw [← hs'eq, completedRiemannZeta_one_sub]
      have hζ := hzf s' (Or.inr (by simp [s'])) (by simp [s']; linarith) (by simp [s']; linarith)
      exact ((Zeta23.RvM.completedRiemannZeta_eq_zero_iff_of_re_pos (by simp [s']; linarith)).not).mpr hζ
  have hΛan := Zeta23.RvM.analyticAt_completedRiemannZeta hs0 hs1
  have hld : ContinuousAt (fun z => deriv completedRiemannZeta z / completedRiemannZeta z) s :=
    hΛan.deriv.continuousAt.div hΛan.continuousAt hΛne
  have hline_c : Continuous (fun u : ℝ => (u : ℂ) + (T : ℂ) * I) :=
    Complex.continuous_ofReal.add continuous_const
  have h1 : ContinuousAt (fun u : ℝ => xPow x ((u : ℂ) + (T : ℂ) * I)) σ :=
    ((differentiable_xPow x).continuous.comp hline_c).continuousAt
  have h2 : ContinuousAt (fun u : ℝ => deriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * I) /
      completedRiemannZeta ((u : ℂ) + (T : ℂ) * I)) σ :=
    ContinuousAt.comp_of_eq hld hline_c.continuousAt rfl
  exact (h1.mul h2).congr (Filter.Eventually.of_forall fun v => by simp [logDeriv_apply])

/-- Helper: split `HIntegral` on `[1 - c, c]` at `1/2` and reflect the left half onto `[1/2, c]`. -/
private lemma hIntegral_split_reflect {x T c : ℝ} (hc1 : 1 < c) (hc2 : c < 3 / 2) (hT : 7 ≤ T)
    (hzf : ∀ s : ℂ, (s.im = T ∨ s.im = -T) → 1 / 2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0) :
    HIntegral (fun s => xPow x s * logDeriv completedRiemannZeta s) (1 - c) c T =
      (∫ u in (1 / 2 : ℝ)..c, xPow x ((u : ℂ) + (T : ℂ) * I) *
        logDeriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * I))
      - ∫ u in (1 / 2 : ℝ)..c, xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) *
        logDeriv completedRiemannZeta ((u : ℂ) + ((-T : ℝ) : ℂ) * I) := by
  unfold HIntegral
  have hi1 : IntervalIntegrable (fun u : ℝ => xPow x ((u : ℂ) + (T : ℂ) * I) *
      logDeriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * I)) volume (1 - c) (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact (continuousAt_horiz_integrand hc2 hT hzf hu.1 (by linarith [hu.2])).continuousWithinAt
  have hi2 : IntervalIntegrable (fun u : ℝ => xPow x ((u : ℂ) + (T : ℂ) * I) *
      logDeriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * I)) volume (1 / 2) c := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact (continuousAt_horiz_integrand hc2 hT hzf (by linarith [hu.1]) hu.2).continuousWithinAt
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hrefl : (∫ u in (1 - c)..(1 / 2 : ℝ), xPow x ((u : ℂ) + (T : ℂ) * I) *
      logDeriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * I)) =
      -(∫ u in (1 / 2 : ℝ)..c, xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) *
        logDeriv completedRiemannZeta ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => xPow x ((u : ℂ) + (T : ℂ) * I) *
        logDeriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * I)) (1 : ℝ) (a := 1 / 2) (b := c)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    set s' : ℂ := (u : ℂ) + ((-T : ℝ) : ℂ) * I
    have hs'0 : s' ≠ 0 := fun h => by have := congrArg Complex.im h; simp [s'] at this; linarith
    have hs'1 : s' ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s'] at this; linarith
    have heq : ((1 - u : ℝ) : ℂ) + (T : ℂ) * I = 1 - s' := by simp only [s']; push_cast; ring
    rw [heq, Zeta23.WeilEF.logDeriv_completedZeta_one_sub s' hs'0 hs'1]
    ring
  rw [hrefl]; ring

/-- Helper: split an integral of `w(u + i y) * Λ'/Λ(u + i y)` on `[1/2, c]` into regular part +
finite pole sum. -/
private lemma half_integral_split_poles {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    {y c : ℝ} {Z : Finset ℂ}
    (hI : IntervalIntegrable (fun u : ℝ => w ((u : ℂ) + (y : ℂ) * I) *
      logDeriv completedRiemannZeta ((u : ℂ) + (y : ℂ) * I)) volume (1 / 2) c)
    (hZim : ∀ ρ ∈ Z, ρ.im ≠ y) :
    (∫ u in (1 / 2 : ℝ)..c, w ((u : ℂ) + (y : ℂ) * I) *
      logDeriv completedRiemannZeta ((u : ℂ) + (y : ℂ) * I)) =
      (∫ u in (1 / 2 : ℝ)..c, w ((u : ℂ) + (y : ℂ) * I) *
        (logDeriv completedRiemannZeta ((u : ℂ) + (y : ℂ) * I) -
          ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + (y : ℂ) * I - ρ))) +
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
        ∫ u in (1 / 2 : ℝ)..c, w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - ρ) := by
  have hpole_int : ∀ ρ ∈ Z, IntervalIntegrable
      (fun u : ℝ => (analyticOrderNatAt riemannZeta ρ : ℂ) *
        (w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - ρ))) volume (1 / 2) c := by
    intro ρ hρ
    have hline : Continuous (fun u : ℝ => (u : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hnum : Continuous (fun u : ℝ => w ((u : ℂ) + (y : ℂ) * I)) := hw.continuous.comp hline
    have hden : Continuous (fun u : ℝ => (u : ℂ) + (y : ℂ) * I - ρ) := hline.sub continuous_const
    have hcont : Continuous (fun u : ℝ => (analyticOrderNatAt riemannZeta ρ : ℂ) *
        (w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - ρ))) :=
      continuous_const.mul (hnum.div hden fun u h0 => by
        have := congrArg Complex.im h0; simp at this
        exact hZim ρ hρ (sub_eq_zero.mp this).symm)
    exact hcont.intervalIntegrable _ _
  have hsum_int : ∀ S : Finset ℂ, (∀ ρ ∈ S, IntervalIntegrable
      (fun u : ℝ => (analyticOrderNatAt riemannZeta ρ : ℂ) *
        (w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - ρ))) volume (1 / 2) c) →
      IntervalIntegrable (fun u : ℝ => ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℂ) *
        (w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - ρ))) volume (1 / 2) c ∧
      (∫ u in (1 / 2 : ℝ)..c, ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℂ) *
        (w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - ρ))) =
      ∑ ρ ∈ S, ∫ u in (1 / 2 : ℝ)..c, (analyticOrderNatAt riemannZeta ρ : ℂ) *
        (w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - ρ)) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | @insert a s has ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih fun ρ hρ => hS ρ (Finset.mem_insert_of_mem hρ)
      have ha_int := hS a (Finset.mem_insert_self a s)
      have hfun : (fun u : ℝ => ∑ ρ ∈ insert a s, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - ρ))) =
          fun u : ℝ => (analyticOrderNatAt riemannZeta a : ℂ) *
            (w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - a)) +
            ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℂ) *
              (w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - ρ)) := by
        funext u; exact Finset.sum_insert has
      rw [hfun]
      refine ⟨ha_int.add hs_int, ?_⟩
      rw [intervalIntegral.integral_add ha_int hs_int, hs_eq, Finset.sum_insert has]
  obtain ⟨hI_sum, hI_sum_eq⟩ := hsum_int Z hpole_int
  have hR_eq : (fun u : ℝ => w ((u : ℂ) + (y : ℂ) * I) *
      (logDeriv completedRiemannZeta ((u : ℂ) + (y : ℂ) * I) -
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + (y : ℂ) * I - ρ))) =
      fun u : ℝ => w ((u : ℂ) + (y : ℂ) * I) * logDeriv completedRiemannZeta ((u : ℂ) + (y : ℂ) * I) -
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - ρ)) := by
    funext u; rw [mul_sub, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hR_int : IntervalIntegrable (fun u : ℝ => w ((u : ℂ) + (y : ℂ) * I) *
      (logDeriv completedRiemannZeta ((u : ℂ) + (y : ℂ) * I) -
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + (y : ℂ) * I - ρ)))
      volume (1 / 2) c := hR_eq ▸ hI.sub hI_sum
  have heq : (fun u : ℝ => w ((u : ℂ) + (y : ℂ) * I) *
      logDeriv completedRiemannZeta ((u : ℂ) + (y : ℂ) * I)) =
      fun u : ℝ => w ((u : ℂ) + (y : ℂ) * I) *
        (logDeriv completedRiemannZeta ((u : ℂ) + (y : ℂ) * I) -
          ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + (y : ℂ) * I - ρ)) +
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
        (w ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - ρ)) := by
    funext u; rw [congrFun hR_eq u]; ring
  rw [heq, intervalIntegral.integral_add hR_int hI_sum, hI_sum_eq]
  congr 1
  exact Finset.sum_congr rfl fun ρ _ => intervalIntegral.integral_const_mul _ _

/-- **Sharp horizontal contour bound (`O(x log(T + 3) log log(3x))`):**
for all `x > 1`, `c = gonekC x`, and any height `T ≥ 7` on which `ζ(σ ± i T) ≠ 0` for
`σ ∈ [1/2, 2]`, the horizontal integral of `x^s Λ'/Λ(s)` over `[1 - c, c]` is bounded by
`C * x * log (T + 3) * log (log (3 * x))`. -/
theorem horizontal_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (x T : ℝ), 1 < x → 7 ≤ T →
      (∀ s : ℂ, (s.im = T ∨ s.im = -T) → 1 / 2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0) →
      ‖HIntegral (fun s => xPow x s * logDeriv completedRiemannZeta s)
          (1 - gonekC x) (gonekC x) T‖ ≤
        C * x * Real.log (T + 3) * Real.log (Real.log (3 * x)) := by
  obtain ⟨Cpf, hCpf, hpf⟩ := Zeta23.WeilEF.zeta_logDeriv_partial_fraction
  obtain ⟨Cψ, hCψ, hψ⟩ := Zeta23.WeilEF.digamma_growth_strip
  set Kreg : ℝ := Real.log Real.pi / 2 + Cψ + Cpf
  have hlogπ : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hKreg_pos : 0 < Kreg := by positivity
  refine ⟨1000 * Real.exp 1 * (Kreg + Cpf * 100), by positivity, fun x T hx hT hzf => ?_⟩
  set c : ℝ := gonekC x
  have hc1 : 1 < c := gonekC_gt_one hx
  have hc2 : c < 3 / 2 := gonekC_lt_three_halves hx
  have hxpos : 0 < x := by linarith
  have hxc : x ^ c ≤ Real.exp 1 * x := rpow_gonekC_le hx
  have hll : (1 / 15 : ℝ) ≤ Real.log (Real.log (3 * x)) := one_div_fifteen_le_log_log_three_mul hx.le
  have hlogc : Real.log (2 / (c - 1)) ≤ 40 * Real.log (Real.log (3 * x)) :=
    log_two_div_gonekC_sub_one_le hx
  have hlogT1 : (1 : ℝ) ≤ Real.log (T + 3) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  rw [hIntegral_split_reflect hc1 hc2 hT hzf]
  obtain ⟨Zp, hZp_set, hZp_cnt, hZp_pf⟩ := hpf T (by rw [abs_of_nonneg (by linarith)]; linarith)
  obtain ⟨Zm, hZm_set, hZm_cnt, hZm_pf⟩ := hpf (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
  rw [abs_of_nonneg (by linarith)] at hZp_cnt hZp_pf
  rw [abs_neg, abs_of_nonneg (by linarith)] at hZm_cnt hZm_pf
  set Sp : Finset ℂ := Zp.filter (isCloseZero T)
  set Sm : Finset ℂ := Zm.filter (isCloseZero (-T))
  have hSm_eq : Sm = Sp.image (fun ρ => 1 - ρ) := close_zeros_reflect_eq hZp_set hZm_set
  have hZp_zero : ∀ ρ ∈ Zp, Zeta23.IsNontrivialZero ρ := fun ρ hρ => by
    have hm : ρ ∈ (Zp : Set ℂ) := hρ; rw [hZp_set] at hm
    exact Zeta23.WeilEF.isNontrivialZero_of_mem_closedBall (by norm_num) hm.1 hm.2
  have hZm_zero : ∀ ρ ∈ Zm, Zeta23.IsNontrivialZero ρ := fun ρ hρ => by
    have hm : ρ ∈ (Zm : Set ℂ) := hρ; rw [hZm_set] at hm
    exact Zeta23.WeilEF.isNontrivialZero_of_mem_closedBall (by norm_num) hm.1 hm.2
  have hZp_im : ∀ ρ ∈ Zp, ρ.im ≠ T := fun ρ hρ => zero_im_ne_of_zero_free (Or.inl rfl) hzf (hZp_zero ρ hρ)
  have hZm_im : ∀ ρ ∈ Zm, ρ.im ≠ -T := fun ρ hρ => zero_im_ne_of_zero_free (Or.inr rfl) hzf (hZm_zero ρ hρ)
  have hIp : IntervalIntegrable (fun u : ℝ => xPow x ((u : ℂ) + (T : ℂ) * I) *
      logDeriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * I)) volume (1 / 2) c := by
    apply ContinuousOn.intervalIntegrable
    intro u hu; rw [Set.uIcc_of_le (by linarith)] at hu
    exact (continuousAt_horiz_integrand hc2 hT hzf (by linarith [hu.1]) hu.2).continuousWithinAt
  have hIm : IntervalIntegrable (fun u : ℝ => xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) *
      logDeriv completedRiemannZeta ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) volume (1 / 2) c := by
    apply ContinuousOn.intervalIntegrable
    intro u hu; rw [Set.uIcc_of_le (by linarith)] at hu
    set s' : ℂ := (u : ℂ) + ((-T : ℝ) : ℂ) * I
    have hs'0 : s' ≠ 0 := fun h => by have := congrArg Complex.im h; simp [s'] at this; linarith
    have hs'1 : s' ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s'] at this; linarith
    have hζ := hzf s' (Or.inr (by simp [s'])) (by simp [s']; linarith [hu.1]) (by simp [s']; linarith [hu.2])
    have hΛne : completedRiemannZeta s' ≠ 0 :=
      ((Zeta23.RvM.completedRiemannZeta_eq_zero_iff_of_re_pos (by simp [s']; linarith [hu.1])).not).mpr hζ
    have hΛan := Zeta23.RvM.analyticAt_completedRiemannZeta hs'0 hs'1
    have hld : ContinuousAt (fun z => deriv completedRiemannZeta z / completedRiemannZeta z) s' :=
      hΛan.deriv.continuousAt.div hΛan.continuousAt hΛne
    have hline_c : Continuous (fun v : ℝ => (v : ℂ) + ((-T : ℝ) : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    have h1 : ContinuousAt (fun v : ℝ => xPow x (1 - ((v : ℂ) + ((-T : ℝ) : ℂ) * I))) u :=
      ((differentiable_xPow x).continuous.comp (continuous_const.sub hline_c)).continuousAt
    have h2 : ContinuousAt (fun v : ℝ => deriv completedRiemannZeta ((v : ℂ) + ((-T : ℝ) : ℂ) * I) /
        completedRiemannZeta ((v : ℂ) + ((-T : ℝ) : ℂ) * I)) u :=
      ContinuousAt.comp_of_eq hld hline_c.continuousAt rfl
    have hmul : ContinuousAt (fun v : ℝ => xPow x (1 - ((v : ℂ) + ((-T : ℝ) : ℂ) * I)) *
        logDeriv completedRiemannZeta ((v : ℂ) + ((-T : ℝ) : ℂ) * I)) u :=
      (h1.mul h2).congr (Filter.Eventually.of_forall fun v => by simp [logDeriv_apply])
    exact hmul.continuousWithinAt
  have hw_refl_diff : Differentiable ℂ (fun s => xPow x (1 - s)) :=
    (differentiable_xPow x).comp ((differentiable_const 1).sub differentiable_id)
  rw [half_integral_split_poles (differentiable_xPow x) hIp hZp_im,
    half_integral_split_poles hw_refl_diff hIm hZm_im]
  -- Glue Sp and Sm poles into full [1 - c, c] integrals
  have hglue : (∑ ρ ∈ Sp, (analyticOrderNatAt riemannZeta ρ : ℂ) *
        ∫ u in (1 / 2 : ℝ)..c, xPow x ((u : ℂ) + (T : ℂ) * I) / ((u : ℂ) + (T : ℂ) * I - ρ)) -
      (∑ ρ ∈ Sm, (analyticOrderNatAt riemannZeta ρ : ℂ) *
        ∫ u in (1 / 2 : ℝ)..c, xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) /
          ((u : ℂ) + ((-T : ℝ) : ℂ) * I - ρ)) =
      ∑ ρ ∈ Sp, (analyticOrderNatAt riemannZeta ρ : ℂ) *
        ∫ σ in (1 - c)..c, xPow x ((σ : ℂ) + (T : ℂ) * I) / ((σ : ℂ) + (T : ℂ) * I - ρ) := by
    rw [hSm_eq, Finset.sum_image (fun a _ b _ h => by linear_combination -h), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hnt := hZp_zero ρ (Finset.mem_filter.mp hρ).1
    have hord : analyticOrderNatAt riemannZeta (1 - ρ) = analyticOrderNatAt riemannZeta ρ := by
      simp only [analyticOrderNatAt, Zeta23.analyticOrderAt_zeta_one_sub hnt.2.1 hnt.2.2]
    rw [hord, ← mul_sub]
    congr 1
    have hrefl_ρ : -(∫ u in (1 / 2 : ℝ)..c, xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) /
          ((u : ℂ) + ((-T : ℝ) : ℂ) * I - (1 - ρ))) =
        ∫ σ in (1 - c)..(1 / 2 : ℝ), xPow x ((σ : ℂ) + (T : ℂ) * I) / ((σ : ℂ) + (T : ℂ) * I - ρ) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun σ : ℝ => xPow x ((σ : ℂ) + (T : ℂ) * I) / ((σ : ℂ) + (T : ℂ) * I - ρ))
        (1 : ℝ) (a := 1 / 2) (b := c)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
      rw [← hsub, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have h1 : ((1 - u : ℝ) : ℂ) + (T : ℂ) * I = 1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I) := by
        push_cast; ring
      have h2 : 1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I) - ρ = -(((u : ℂ) + ((-T : ℝ) : ℂ) * I) - (1 - ρ)) := by
        ring
      rw [h1, h2, div_neg]
    have hi_fn : ∀ a b : ℝ, IntervalIntegrable (fun σ : ℝ => xPow x ((σ : ℂ) + (T : ℂ) * I) /
          ((σ : ℂ) + (T : ℂ) * I - ρ)) volume a b := fun a b => by
      have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) :=
        Complex.continuous_ofReal.add continuous_const
      have hnum : Continuous (fun σ : ℝ => xPow x ((σ : ℂ) + (T : ℂ) * I)) :=
        (differentiable_xPow x).continuous.comp hline
      have hden : Continuous (fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I - ρ) :=
        hline.sub continuous_const
      have hcont : Continuous (fun σ : ℝ => xPow x ((σ : ℂ) + (T : ℂ) * I) /
          ((σ : ℂ) + (T : ℂ) * I - ρ)) :=
        hnum.div hden fun u h0 => by
          have := congrArg Complex.im h0; simp at this
          exact hZp_im ρ (Finset.mem_filter.mp hρ).1 (sub_eq_zero.mp this).symm
      exact hcont.intervalIntegrable a b
    rw [sub_eq_add_neg, hrefl_ρ, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hi_fn (1 - c) (1 / 2)) (hi_fn (1 / 2) c)]
  -- Split Zp = Sp ∪ (Zp \ Sp) and Zm = Sm ∪ (Zm \ Sm)
  have hZp_s := (Finset.sum_sdiff (f := fun ρ : ℂ => (analyticOrderNatAt riemannZeta ρ : ℂ) *
      ∫ u in (1 / 2 : ℝ)..c, xPow x ((u : ℂ) + (T : ℂ) * I) / ((u : ℂ) + (T : ℂ) * I - ρ))
    (Finset.filter_subset (isCloseZero T) Zp)).symm
  have hZm_s := (Finset.sum_sdiff (f := fun ρ : ℂ => (analyticOrderNatAt riemannZeta ρ : ℂ) *
      ∫ u in (1 / 2 : ℝ)..c, xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) /
        ((u : ℂ) + ((-T : ℝ) : ℂ) * I - ρ))
    (Finset.filter_subset (isCloseZero (-T)) Zm)).symm
  -- Bound each of the 5 pieces
  have hRp_le : ‖∫ u in (1 / 2 : ℝ)..c, xPow x ((u : ℂ) + (T : ℂ) * I) *
      (logDeriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * I) -
        ∑ ρ ∈ Zp, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + (T : ℂ) * I - ρ))‖ ≤
      Real.exp 1 * x * Kreg * Real.log (T + 3) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := c)
      (f := fun u : ℝ => xPow x ((u : ℂ) + (T : ℂ) * I) *
        (logDeriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * I) -
          ∑ ρ ∈ Zp, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + (T : ℂ) * I - ρ)))
      (C := Real.exp 1 * x * (Kreg * Real.log (T + 3))) fun u hu => by
        rw [Set.uIoc_of_le (by linarith)] at hu
        rw [norm_mul, norm_xPow hxpos]
        have hxu : x ^ (((u : ℂ) + (T : ℂ) * I).re) ≤ Real.exp 1 * x := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact (Real.rpow_le_rpow_of_exponent_le hx.le hu.2).trans hxc
        exact mul_le_mul hxu
          (horiz_regular_part_bound hT hc2 hCψ hψ hzf (Or.inl rfl) hZp_pf hu.1.le hu.2)
          (norm_nonneg _) (by positivity)
    rw [abs_of_nonneg (by linarith)] at h
    calc _ ≤ Real.exp 1 * x * (Kreg * Real.log (T + 3)) * (c - 1 / 2) := h
      _ ≤ Real.exp 1 * x * (Kreg * Real.log (T + 3)) * 1 := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Real.exp 1 * x * Kreg * Real.log (T + 3) := by ring
  have hRm_le : ‖∫ u in (1 / 2 : ℝ)..c, xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) *
      (logDeriv completedRiemannZeta ((u : ℂ) + ((-T : ℝ) : ℂ) * I) -
        ∑ ρ ∈ Zm, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + ((-T : ℝ) : ℂ) * I - ρ))‖ ≤
      Real.exp 1 * x * Kreg * Real.log (T + 3) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := c)
      (f := fun u : ℝ => xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) *
        (logDeriv completedRiemannZeta ((u : ℂ) + ((-T : ℝ) : ℂ) * I) -
          ∑ ρ ∈ Zm, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + ((-T : ℝ) : ℂ) * I - ρ)))
      (C := Real.exp 1 * x * (Kreg * Real.log (T + 3))) fun u hu => by
        rw [Set.uIoc_of_le (by linarith)] at hu
        rw [norm_mul, norm_xPow hxpos]
        have hxu : x ^ ((1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)).re) ≤ Real.exp 1 * x := by
          simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_self, add_zero]
          exact (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [hu.1])).trans hxc
        exact mul_le_mul hxu
          (horiz_regular_part_bound hT hc2 hCψ hψ hzf (Or.inr rfl)
            (fun s hs => by simpa [Complex.ofReal_neg] using hZm_pf s (by simpa [Complex.ofReal_neg] using hs))
            hu.1.le hu.2)
          (norm_nonneg _) (by positivity)
    rw [abs_of_nonneg (by linarith)] at h
    calc _ ≤ Real.exp 1 * x * (Kreg * Real.log (T + 3)) * (c - 1 / 2) := h
      _ ≤ Real.exp 1 * x * (Kreg * Real.log (T + 3)) * 1 := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Real.exp 1 * x * Kreg * Real.log (T + 3) := by ring
  have hSp_le : ‖∑ ρ ∈ Sp, (analyticOrderNatAt riemannZeta ρ : ℂ) *
      ∫ σ in (1 - c)..c, xPow x ((σ : ℂ) + (T : ℂ) * I) / ((σ : ℂ) + (T : ℂ) * I - ρ)‖ ≤
      (Cpf * Real.log (T + 3)) * (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) := by
    have hper : ∀ ρ ∈ Sp, ‖∫ σ in (1 - c)..c, xPow x ((σ : ℂ) + (T : ℂ) * I) /
        ((σ : ℂ) + (T : ℂ) * I - ρ)‖ ≤ Real.exp 1 * x * 250 * Real.log (Real.log (3 * x)) := by
      intro ρ hρ
      obtain ⟨hρZp, hre, _⟩ := Finset.mem_filter.mp hρ
      rw [abs_le] at hre
      have hpole := pole_horiz_integral_le (w := xPow x) (differentiable_xPow x)
        (a := 1 - c) (b := c) (T := T) (M := Real.exp 1 * x) (δa := 1 / 4) (δb := 1 / 4)
        (by linarith) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun σ t _ hσb _ => by
          rw [norm_xPow hxpos]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact (Real.rpow_le_rpow_of_exponent_le hx.le hσb).trans hxc)
        (hZp_im ρ hρZp)
        (le_max_of_le_left (by rw [abs_of_nonneg (by linarith)]; linarith))
        (le_max_of_le_left (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith))
      have hfac : (c - (1 - c)) + 2 * Real.log (2 / (1 / 4 : ℝ)) + 2 * Real.log (2 / (1 / 4 : ℝ)) ≤
          250 * Real.log (Real.log (3 * x)) := by linarith [log_eight_le_three]
      calc _ ≤ Real.exp 1 * x * ((c - (1 - c)) + 2 * Real.log (2 / (1 / 4 : ℝ)) +
              2 * Real.log (2 / (1 / 4 : ℝ))) := hpole
        _ ≤ Real.exp 1 * x * (250 * Real.log (Real.log (3 * x))) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = Real.exp 1 * x * 250 * Real.log (Real.log (3 * x)) := by ring
    calc _ ≤ (∑ ρ ∈ Sp, (analyticOrderNatAt riemannZeta ρ : ℝ)) *
            (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) := by
          rw [Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hper ρ hρ) (Nat.cast_nonneg _)
      _ ≤ (Cpf * Real.log (T + 3)) * (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Nat.cast_nonneg _).trans hZp_cnt
  have hZp_diff_le : ‖∑ ρ ∈ Zp \ Sp, (analyticOrderNatAt riemannZeta ρ : ℂ) *
      ∫ u in (1 / 2 : ℝ)..c, xPow x ((u : ℂ) + (T : ℂ) * I) / ((u : ℂ) + (T : ℂ) * I - ρ)‖ ≤
      (Cpf * Real.log (T + 3)) * (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) := by
    have hper : ∀ ρ ∈ Zp \ Sp, ‖∫ u in (1 / 2 : ℝ)..c, xPow x ((u : ℂ) + (T : ℂ) * I) /
        ((u : ℂ) + (T : ℂ) * I - ρ)‖ ≤ Real.exp 1 * x * 250 * Real.log (Real.log (3 * x)) := by
      intro ρ hρ
      obtain ⟨hρZp, hnotSp⟩ := Finset.mem_sdiff.mp hρ
      have hnt := hZp_zero ρ hρZp
      have hfar : (1 / 20 : ℝ) ≤ max |ρ.re - 1 / 2| |ρ.im - T| := by
        by_contra hlt; push Not at hlt
        exact hnotSp (Finset.mem_filter.mpr ⟨hρZp, (lt_of_le_of_lt (le_max_left _ _) hlt).le,
          (lt_trans (lt_of_le_of_lt (le_max_right _ _) hlt) (by norm_num)).le⟩)
      have hpole := pole_horiz_integral_le (w := xPow x) (differentiable_xPow x)
        (a := 1 / 2) (b := c) (T := T) (M := Real.exp 1 * x) (δa := 1 / 20) (δb := c - 1)
        (by linarith) (by positivity) (by norm_num) (by norm_num) (by linarith) (by linarith)
        (fun σ t _ hσb _ => by
          rw [norm_xPow hxpos]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact (Real.rpow_le_rpow_of_exponent_le hx.le hσb).trans hxc)
        (hZp_im ρ hρZp) hfar
        (le_max_of_le_left (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hnt.2.2])]; linarith [hnt.2.2]))
      have hfac : (c - 1 / 2) + 2 * Real.log (2 / (1 / 20 : ℝ)) + 2 * Real.log (2 / (c - 1)) ≤
          250 * Real.log (Real.log (3 * x)) := by linarith [log_forty_le_four]
      calc _ ≤ Real.exp 1 * x * ((c - 1 / 2) + 2 * Real.log (2 / (1 / 20 : ℝ)) +
              2 * Real.log (2 / (c - 1))) := hpole
        _ ≤ Real.exp 1 * x * (250 * Real.log (Real.log (3 * x))) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = Real.exp 1 * x * 250 * Real.log (Real.log (3 * x)) := by ring
    calc _ ≤ (∑ ρ ∈ Zp \ Sp, (analyticOrderNatAt riemannZeta ρ : ℝ)) *
            (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) := by
          rw [Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hper ρ hρ) (Nat.cast_nonneg _)
      _ ≤ (Cpf * Real.log (T + 3)) * (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun _ _ _ => Nat.cast_nonneg _).trans hZp_cnt
  have hZm_diff_le : ‖∑ ρ ∈ Zm \ Sm, (analyticOrderNatAt riemannZeta ρ : ℂ) *
      ∫ u in (1 / 2 : ℝ)..c, xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) /
        ((u : ℂ) + ((-T : ℝ) : ℂ) * I - ρ)‖ ≤
      (Cpf * Real.log (T + 3)) * (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) := by
    have hper : ∀ ρ ∈ Zm \ Sm, ‖∫ u in (1 / 2 : ℝ)..c, xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) /
        ((u : ℂ) + ((-T : ℝ) : ℂ) * I - ρ)‖ ≤ Real.exp 1 * x * 250 * Real.log (Real.log (3 * x)) := by
      intro ρ hρ
      obtain ⟨hρZm, hnotSm⟩ := Finset.mem_sdiff.mp hρ
      have hnt := hZm_zero ρ hρZm
      have hfar : (1 / 20 : ℝ) ≤ max |ρ.re - 1 / 2| |ρ.im - (-T)| := by
        by_contra hlt; push Not at hlt
        exact hnotSm (Finset.mem_filter.mpr ⟨hρZm, (lt_of_le_of_lt (le_max_left _ _) hlt).le,
          (lt_trans (lt_of_le_of_lt (le_max_right _ _) hlt) (by norm_num)).le⟩)
      have hpole := pole_horiz_integral_le (w := fun s => xPow x (1 - s)) hw_refl_diff
        (a := 1 / 2) (b := c) (T := -T) (M := Real.exp 1 * x) (δa := 1 / 20) (δb := c - 1)
        (by linarith) (by positivity) (by norm_num) (by norm_num) (by linarith) (by linarith)
        (fun σ t hσa _ _ => by
          rw [norm_xPow hxpos]
          simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_self, add_zero]
          exact (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)).trans hxc)
        (hZm_im ρ hρZm) hfar
        (le_max_of_le_left (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hnt.2.2])]; linarith [hnt.2.2]))
      have hfac : (c - 1 / 2) + 2 * Real.log (2 / (1 / 20 : ℝ)) + 2 * Real.log (2 / (c - 1)) ≤
          250 * Real.log (Real.log (3 * x)) := by linarith [log_forty_le_four]
      calc _ ≤ Real.exp 1 * x * ((c - 1 / 2) + 2 * Real.log (2 / (1 / 20 : ℝ)) +
              2 * Real.log (2 / (c - 1))) := hpole
        _ ≤ Real.exp 1 * x * (250 * Real.log (Real.log (3 * x))) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = Real.exp 1 * x * 250 * Real.log (Real.log (3 * x)) := by ring
    calc _ ≤ (∑ ρ ∈ Zm \ Sm, (analyticOrderNatAt riemannZeta ρ : ℝ)) *
            (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) := by
          rw [Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hper ρ hρ) (Nat.cast_nonneg _)
      _ ≤ (Cpf * Real.log (T + 3)) * (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun _ _ _ => Nat.cast_nonneg _).trans hZm_cnt
  -- Assemble via triangle inequality
  set A1 := ∫ u in (1 / 2 : ℝ)..c, xPow x ((u : ℂ) + (T : ℂ) * I) *
      (logDeriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * I) -
        ∑ ρ ∈ Zp, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + (T : ℂ) * I - ρ))
  set A2 := ∫ u in (1 / 2 : ℝ)..c, xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) *
      (logDeriv completedRiemannZeta ((u : ℂ) + ((-T : ℝ) : ℂ) * I) -
        ∑ ρ ∈ Zm, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + ((-T : ℝ) : ℂ) * I - ρ))
  set B1 := ∑ ρ ∈ Sp, (analyticOrderNatAt riemannZeta ρ : ℂ) *
      ∫ σ in (1 - c)..c, xPow x ((σ : ℂ) + (T : ℂ) * I) / ((σ : ℂ) + (T : ℂ) * I - ρ)
  set B2 := ∑ ρ ∈ Zp \ Sp, (analyticOrderNatAt riemannZeta ρ : ℂ) *
      ∫ u in (1 / 2 : ℝ)..c, xPow x ((u : ℂ) + (T : ℂ) * I) / ((u : ℂ) + (T : ℂ) * I - ρ)
  set B3 := ∑ ρ ∈ Zm \ Sm, (analyticOrderNatAt riemannZeta ρ : ℂ) *
      ∫ u in (1 / 2 : ℝ)..c, xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) /
        ((u : ℂ) + ((-T : ℝ) : ℂ) * I - ρ)
  have hrearr :
      (A1 + ∑ ρ ∈ Zp, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          ∫ u in (1 / 2 : ℝ)..c, xPow x ((u : ℂ) + (T : ℂ) * I) / ((u : ℂ) + (T : ℂ) * I - ρ)) -
      (A2 + ∑ ρ ∈ Zm, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          ∫ u in (1 / 2 : ℝ)..c, xPow x (1 - ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) /
            ((u : ℂ) + ((-T : ℝ) : ℂ) * I - ρ)) = A1 - A2 + B1 + B2 - B3 := by
    rw [hZp_s, hZm_s]
    linear_combination hglue
  rw [hrearr]
  have htri : ‖A1 - A2 + B1 + B2 - B3‖ ≤ ‖A1‖ + ‖A2‖ + ‖B1‖ + ‖B2‖ + ‖B3‖ := by
    have s1 := norm_sub_le (A1 - A2 + B1 + B2) B3
    have s2 := norm_add_le (A1 - A2 + B1) B2
    have s3 := norm_add_le (A1 - A2) B1
    have s4 := norm_sub_le A1 A2
    linarith
  have hreg_ll : 2 * (Real.exp 1 * x * Kreg * Real.log (T + 3)) ≤
      30 * Real.exp 1 * Kreg * x * Real.log (T + 3) * Real.log (Real.log (3 * x)) := by
    have hpos : 0 ≤ Real.exp 1 * x * Kreg * Real.log (T + 3) := by positivity
    nlinarith [hll]
  have hpoles_le : (Cpf * Real.log (T + 3)) * (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) +
      (Cpf * Real.log (T + 3)) * (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) +
      (Cpf * Real.log (T + 3)) * (Real.exp 1 * x * 250 * Real.log (Real.log (3 * x))) =
      750 * Real.exp 1 * Cpf * x * Real.log (T + 3) * Real.log (Real.log (3 * x)) := by ring
  have hfinal : 30 * Real.exp 1 * Kreg * x * Real.log (T + 3) * Real.log (Real.log (3 * x)) +
      750 * Real.exp 1 * Cpf * x * Real.log (T + 3) * Real.log (Real.log (3 * x)) ≤
      1000 * Real.exp 1 * (Kreg + Cpf * 100) * x * Real.log (T + 3) * Real.log (Real.log (3 * x)) := by
    have hpos : 0 ≤ Real.exp 1 * x * Real.log (T + 3) * Real.log (Real.log (3 * x)) := by positivity
    nlinarith [hKreg_pos, hCpf]
  linarith [htri, hRp_le, hRm_le, hSp_le, hZp_diff_le, hZm_diff_le, hreg_ll, hpoles_le, hfinal]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `horizontal_integral_bound` provides an unconditional positive constant. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ (x T : ℝ), 1 < x → 7 ≤ T →
    (∀ s : ℂ, (s.im = T ∨ s.im = -T) → 1 / 2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0) →
    ‖HIntegral (fun s => xPow x s * logDeriv completedRiemannZeta s)
        (1 - gonekC x) (gonekC x) T‖ ≤
      C * x * Real.log (T + 3) * Real.log (Real.log (3 * x)) :=
  horizontal_integral_bound

end HardGapBarrier1.LandauGonek
