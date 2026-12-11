/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P1B_PureAHPredicates
import BallotBessel.ShellBase.P3A_KernelAndMoebius
import HardGapBarrier1.T1_Defs

/-!
# Pure-Mathlib Formalization — Part 4A: Cauchy–Pompeiu Green Identity on Rectangles

Proves (100% pure-Mathlib, zero `sorry`, zero unformalized analytic assumptions):
1. `F0Phase`, `cpIntegrand`, and `riemannZeta_ne_zero_off_half`.
2. `cauchy_pompeiu_rect_holo_phase`: Green / Cauchy–Pompeiu identity on any zero-free rectangle
   `[a, b] × [c, d]` for `g(s) = H(s) - exp(4π i θ(Im s)) K(s)` with `H, K` holomorphic and
   `θ` continuous on `[c, d]`, `C¹` with `|θ'| ≤ M_sl` on `(c, d)`.
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators Topology
open Real Complex MeasureTheory Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1

noncomputable section

/-- Unimodular phase factor `F₀(θ; u) = exp(4π i θ(u))`. -/
def F0Phase (θ : ℝ → ℝ) (u : ℝ) : ℂ :=
  Complex.exp (((4 * Real.pi * θ u : ℝ) : ℂ) * Complex.I)

lemma norm_F0Phase (θ : ℝ → ℝ) (u : ℝ) : ‖F0Phase θ u‖ = 1 := by
  unfold F0Phase
  rw [Complex.norm_exp]; simp

lemma continuousOn_F0Phase {θ : ℝ → ℝ} {s : Set ℝ} (hθ : ContinuousOn θ s) :
    ContinuousOn (F0Phase θ) s := by
  unfold F0Phase
  exact Complex.continuous_exp.comp_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hθ)).mul continuousOn_const)

lemma hasDerivAt_F0Phase {θ : ℝ → ℝ} {u θ' : ℝ} (hθ : HasDerivAt θ θ' u) :
    HasDerivAt (F0Phase θ) (((4 * Real.pi * θ' : ℝ) : ℂ) * Complex.I * F0Phase θ u) u := by
  unfold F0Phase
  have h1 : HasDerivAt (fun x : ℝ => 4 * Real.pi * θ x) (4 * Real.pi * θ') u := hθ.const_mul _
  have h2 : HasDerivAt (fun x : ℝ => ((4 * Real.pi * θ x : ℝ) : ℂ)) ((4 * Real.pi * θ' : ℝ) : ℂ) u :=
    h1.ofReal_comp
  have h3 : HasDerivAt (fun x : ℝ => ((4 * Real.pi * θ x : ℝ) : ℂ) * Complex.I)
      (((4 * Real.pi * θ' : ℝ) : ℂ) * Complex.I) u := h2.mul_const Complex.I
  exact ((Complex.hasDerivAt_exp _).comp u h3).congr_deriv (mul_comm _ _)

/-- Cauchy–Pompeiu integrand `g(θ, X₁, X₂, t; s) = ((1 - F₀(Im s) χ(s)²) / ζ(s)) * psiSharp(s)`. -/
def cpIntegrand (θ : ℝ → ℝ) (X₁ X₂ t : ℝ) (s : ℂ) : ℂ :=
  ((1 - F0Phase θ s.im * chiFE s ^ 2) / riemannZeta s) * psiSharp X₁ X₂ t s

/-! ## 1. Green / Cauchy–Pompeiu Identity on a Zero-Free Rectangle -/

/-- Under `RiemannHypothesis`, `riemannZeta s ≠ 0` whenever `s.re > 0`, `s.re ≠ 1/2`, and `s.im ≠ 0`. -/
lemma riemannZeta_ne_zero_off_half (hRH : RiemannHypothesis) {s : ℂ}
    (hre_pos : 0 < s.re) (hre_ne : s.re ≠ 1 / 2) (him_ne : s.im ≠ 0) :
    riemannZeta s ≠ 0 := by
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  · push Not at h1
    intro hζ
    have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne1 : s ≠ 1 := fun h => him_ne (by rw [h]; simp)
    exact hre_ne (hRH s hζ htriv hne1)

private lemma continuousOn_slice_fst {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {F : X × Y → Z} {s : Set X} {t : Set Y}
    (hF : ContinuousOn F (s ×ˢ t)) {y : Y} (hy : y ∈ t) :
    ContinuousOn (fun x => F (x, y)) s :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _x hx => ⟨hx, hy⟩

private lemma continuousOn_slice_snd {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {F : X × Y → Z} {s : Set X} {t : Set Y}
    (hF : ContinuousOn F (s ×ˢ t)) {x : X} (hx : x ∈ s) :
    ContinuousOn (fun y => F (x, y)) t :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _y hy => ⟨hx, hy⟩

private lemma hasDerivAt_comp_hor {F : ℂ → ℂ} {σ u : ℝ}
    (hF : AnalyticAt ℂ F ((σ : ℂ) + (u : ℂ) * Complex.I)) :
    HasDerivAt (fun x : ℝ => F ((x : ℂ) + (u : ℂ) * Complex.I))
      (deriv F ((σ : ℂ) + (u : ℂ) * Complex.I)) σ := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (u : ℂ) * Complex.I) 1 σ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := σ)).add_const ((u : ℂ) * Complex.I)
  have h2 := (hF.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt σ h1
  exact h2.congr_deriv (by simp [smul_eq_mul])

private lemma hasDerivAt_comp_vert {F : ℂ → ℂ} {σ u : ℝ}
    (hF : AnalyticAt ℂ F ((σ : ℂ) + (u : ℂ) * Complex.I)) :
    HasDerivAt (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * Complex.I))
      (Complex.I * deriv F ((σ : ℂ) + (u : ℂ) * Complex.I)) u := by
  have h1 : HasDerivAt (fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) Complex.I u := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I).const_add (σ : ℂ)
  have h2 := (hF.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u h1
  exact h2.congr_deriv (by simp [smul_eq_mul])

set_option maxHeartbeats 400000 in
/-- Elementary 1D FTC + Fubini Green identity on a compact `C¹` rectangle `[a, b] × [c, d]` for
`g(σ + i u) = H(σ + i u) - F₀(u) * K(σ + i u)` with `H, K` analytic on `[a, b] × [c, d]` and
`θ` `C¹` on `[c, d]`. -/
private lemma cauchy_pompeiu_rect_C1 {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {H K : ℂ → ℂ} {θ : ℝ → ℝ}
    (hH : ∀ σ ∈ Set.Icc a b, ∀ u ∈ Set.Icc c d, AnalyticAt ℂ H ((σ : ℂ) + (u : ℂ) * Complex.I))
    (hK : ∀ σ ∈ Set.Icc a b, ∀ u ∈ Set.Icc c d, AnalyticAt ℂ K ((σ : ℂ) + (u : ℂ) * Complex.I))
    (hθ_diff : ∀ u ∈ Set.Icc c d, DifferentiableAt ℝ θ u)
    (hθ'_cont : ContinuousOn (deriv θ) (Set.Icc c d)) :
    let g : ℂ → ℂ := fun s => H s - F0Phase θ s.im * K s
    (∫ u in c..d, g ((b : ℂ) + (u : ℂ) * Complex.I)) -
    (∫ u in c..d, g ((a : ℂ) + (u : ℂ) * Complex.I)) +
    Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (d : ℂ) * Complex.I)) -
    Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (c : ℂ) * Complex.I)) =
    ∫ σ in a..b, ∫ u in c..d,
      ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) := by
  intro g
  let gσ : ℝ → ℝ → ℂ := fun σ u =>
    deriv H ((σ : ℂ) + (u : ℂ) * Complex.I) - F0Phase θ u * deriv K ((σ : ℂ) + (u : ℂ) * Complex.I)
  let gu : ℝ → ℝ → ℂ := fun σ u =>
    Complex.I * deriv H ((σ : ℂ) + (u : ℂ) * Complex.I) -
      ((((4 * Real.pi * deriv θ u : ℝ) : ℂ) * Complex.I * F0Phase θ u) * K ((σ : ℂ) + (u : ℂ) * Complex.I) +
        F0Phase θ u * (Complex.I * deriv K ((σ : ℂ) + (u : ℂ) * Complex.I)))
  have hθ_cont : ContinuousOn θ (Set.Icc c d) := fun u hu => (hθ_diff u hu).continuousAt.continuousWithinAt
  have hmap_cont : Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ => H ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc c d) :=
    fun p hp => ContinuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (g := H)
      (hH p.1 hp.1 p.2 hp.2).continuousAt hmap_cont.continuousWithinAt
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ => K ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc c d) :=
    fun p hp => ContinuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (g := K)
      (hK p.1 hp.1 p.2 hp.2).continuousAt hmap_cont.continuousWithinAt
  have hdH_cont : ContinuousOn (fun p : ℝ × ℝ => deriv H ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc c d) :=
    fun p hp => ContinuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (g := deriv H)
      (hH p.1 hp.1 p.2 hp.2).deriv.continuousAt hmap_cont.continuousWithinAt
  have hdK_cont : ContinuousOn (fun p : ℝ × ℝ => deriv K ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc c d) :=
    fun p hp => ContinuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (g := deriv K)
      (hK p.1 hp.1 p.2 hp.2).deriv.continuousAt hmap_cont.continuousWithinAt
  have hF0_cont : ContinuousOn (fun p : ℝ × ℝ => F0Phase θ p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (continuousOn_F0Phase hθ_cont).comp continuous_snd.continuousOn fun _ hp => hp.2
  have hgσ_cont : ContinuousOn (fun p : ℝ × ℝ => gσ p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    hdH_cont.sub (hF0_cont.mul hdK_cont)
  have hgu_cont : ContinuousOn (fun p : ℝ × ℝ => gu p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) := by
    have hθ'2 : ContinuousOn (fun p : ℝ × ℝ => ((4 * Real.pi * deriv θ p.2 : ℝ) : ℂ)) (Set.Icc a b ×ˢ Set.Icc c d) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (hθ'_cont.comp continuous_snd.continuousOn fun _ hp => hp.2))
    exact (continuousOn_const.mul hdH_cont).sub
      ((((hθ'2.mul continuousOn_const).mul hF0_cont).mul hK_cont).add (hF0_cont.mul (continuousOn_const.mul hdK_cont)))
  -- Partial derivative in `σ` for fixed `u ∈ [c, d]`
  have hftc_σ : ∀ u ∈ Set.Icc c d,
      g ((b : ℂ) + (u : ℂ) * Complex.I) - g ((a : ℂ) + (u : ℂ) * Complex.I) = ∫ σ in a..b, gσ σ u := by
    intro u hu
    symm
    have hder : ∀ σ ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => g ((x : ℂ) + (u : ℂ) * Complex.I)) (gσ σ u) σ := fun σ hσ => by
      rw [Set.uIcc_of_le hab] at hσ
      have hH' := hasDerivAt_comp_hor (hH σ hσ u hu)
      have hK' := hasDerivAt_comp_hor (hK σ hσ u hu)
      have hrew : (fun x : ℝ => g ((x : ℂ) + (u : ℂ) * Complex.I)) =
          fun x : ℝ => H ((x : ℂ) + (u : ℂ) * Complex.I) - F0Phase θ u * K ((x : ℂ) + (u : ℂ) * Complex.I) := by
        funext x; dsimp only [g]; simp
      rw [hrew]
      exact hH'.sub (hK'.const_mul (F0Phase θ u))
    have hint : IntervalIntegrable (fun σ => gσ σ u) volume a b := by
      have hc : ContinuousOn (fun σ : ℝ => gσ σ u) (Set.Icc a b) :=
        continuousOn_slice_fst hgσ_cont hu
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc.integrableOn_Icc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  -- Partial derivative in `u` for fixed `σ ∈ [a, b]`
  have hftc_u : ∀ σ ∈ Set.Icc a b,
      g ((σ : ℂ) + (d : ℂ) * Complex.I) - g ((σ : ℂ) + (c : ℂ) * Complex.I) = ∫ u in c..d, gu σ u := by
    intro σ hσ
    symm
    have hder : ∀ u ∈ Set.uIcc c d,
        HasDerivAt (fun y : ℝ => g ((σ : ℂ) + (y : ℂ) * Complex.I)) (gu σ u) u := fun u hu => by
      rw [Set.uIcc_of_le hcd] at hu
      have hH' := hasDerivAt_comp_vert (hH σ hσ u hu)
      have hK' := hasDerivAt_comp_vert (hK σ hσ u hu)
      have hF' := hasDerivAt_F0Phase (hθ_diff u hu).hasDerivAt
      have hrew : (fun y : ℝ => g ((σ : ℂ) + (y : ℂ) * Complex.I)) =
          fun y : ℝ => H ((σ : ℂ) + (y : ℂ) * Complex.I) - F0Phase θ y * K ((σ : ℂ) + (y : ℂ) * Complex.I) := by
        funext y; dsimp only [g]; simp
      rw [hrew]
      exact hH'.sub (hF'.mul hK')
    have hint : IntervalIntegrable (fun u => gu σ u) volume c d := by
      have hc : ContinuousOn (fun u : ℝ => gu σ u) (Set.Icc c d) :=
        continuousOn_slice_snd hgu_cont hσ
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr hc.integrableOn_Icc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  -- Integrate `hftc_σ` in `u` and swap by Fubini!
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ => g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (hH_cont.sub (hF0_cont.mul hK_cont)).congr fun p _ => by simp [g]
  have hint_g_b : IntervalIntegrable (fun u => g ((b : ℂ) + (u : ℂ) * Complex.I)) volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (continuousOn_slice_snd hg_cont ⟨hab, le_rfl⟩).integrableOn_Icc
  have hint_g_a : IntervalIntegrable (fun u => g ((a : ℂ) + (u : ℂ) * Complex.I)) volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (continuousOn_slice_snd hg_cont ⟨le_rfl, hab⟩).integrableOn_Icc
  have hint_g_d : IntervalIntegrable (fun σ => g ((σ : ℂ) + (d : ℂ) * Complex.I)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (continuousOn_slice_fst hg_cont ⟨hcd, le_rfl⟩).integrableOn_Icc
  have hint_g_c : IntervalIntegrable (fun σ => g ((σ : ℂ) + (c : ℂ) * Complex.I)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (continuousOn_slice_fst hg_cont ⟨le_rfl, hcd⟩).integrableOn_Icc
  have h1 : (∫ u in c..d, g ((b : ℂ) + (u : ℂ) * Complex.I)) -
      (∫ u in c..d, g ((a : ℂ) + (u : ℂ) * Complex.I)) =
      ∫ σ in a..b, ∫ u in c..d, gσ σ u := by
    rw [← intervalIntegral.integral_sub hint_g_b hint_g_a]
    have hcon : ∫ u in c..d, (g ((b : ℂ) + (u : ℂ) * Complex.I) - g ((a : ℂ) + (u : ℂ) * Complex.I)) =
        ∫ u in c..d, ∫ σ in a..b, gσ σ u :=
      intervalIntegral.integral_congr fun u hu => by rw [Set.uIcc_of_le hcd] at hu; exact hftc_σ u hu
    rw [hcon]
    symm
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    exact MeasureTheory.integral_integral_swap (by
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hgσ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  have h2 : Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (d : ℂ) * Complex.I)) -
      Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (c : ℂ) * Complex.I)) =
      ∫ σ in a..b, ∫ u in c..d, Complex.I * gu σ u := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_g_d hint_g_c, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le hab] at hσ
    rw [hftc_u σ hσ, ← intervalIntegral.integral_const_mul]
  have hadd_outer : (∫ σ in a..b, ∫ u in c..d, gσ σ u) + (∫ σ in a..b, ∫ u in c..d, Complex.I * gu σ u) =
      ∫ σ in a..b, ∫ u in c..d, (gσ σ u + Complex.I * gu σ u) := by
    have hI1 : IntervalIntegrable (fun σ => ∫ u in c..d, gσ σ u) volume a b := by
      have hp : Integrable (fun p : ℝ × ℝ => gσ p.1 p.2) ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) := by
        rw [MeasureTheory.Measure.prod_restrict]; exact hgσ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (MeasureTheory.IntegrableOn.congr_fun hp.integral_prod_left (fun σ _ => by
          rw [intervalIntegral.integral_of_le hcd, ← MeasureTheory.integral_Icc_eq_integral_Ioc]) measurableSet_Icc)
    have hI2 : IntervalIntegrable (fun σ => ∫ u in c..d, Complex.I * gu σ u) volume a b := by
      have hp : Integrable (fun p : ℝ × ℝ => Complex.I * gu p.1 p.2) ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) := by
        rw [MeasureTheory.Measure.prod_restrict]
        exact (continuousOn_const.mul hgu_cont).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (MeasureTheory.IntegrableOn.congr_fun hp.integral_prod_left (fun σ _ => by
          rw [intervalIntegral.integral_of_le hcd, ← MeasureTheory.integral_Icc_eq_integral_Ioc]) measurableSet_Icc)
    rw [← intervalIntegral.integral_add hI1 hI2]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le hab] at hσ
    have hc1 : IntervalIntegrable (fun u => gσ σ u) volume c d :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
        (continuousOn_slice_snd hgσ_cont hσ).integrableOn_Icc
    have hc2 : IntervalIntegrable (fun u => Complex.I * gu σ u) volume c d :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
        (continuousOn_slice_snd (continuousOn_const.mul hgu_cont) hσ).integrableOn_Icc
    exact (intervalIntegral.integral_add hc1 hc2).symm
  -- Exact Cauchy–Riemann cancellation `gσ + I * gu = 4π θ'(u) F₀(u) K(σ + i u)`!
  have hcr : ∀ σ u : ℝ, gσ σ u + Complex.I * gu σ u =
      ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) := fun σ u => by
    dsimp only [gσ, gu]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (deriv H ((σ : ℂ) + (u : ℂ) * Complex.I) -
        ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) -
        F0Phase θ u * deriv K ((σ : ℂ) + (u : ℂ) * Complex.I)) * hI2
  calc (∫ u in c..d, g ((b : ℂ) + (u : ℂ) * Complex.I)) -
        (∫ u in c..d, g ((a : ℂ) + (u : ℂ) * Complex.I)) +
        Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (d : ℂ) * Complex.I)) -
        Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (c : ℂ) * Complex.I))
      = ((∫ u in c..d, g ((b : ℂ) + (u : ℂ) * Complex.I)) -
          (∫ u in c..d, g ((a : ℂ) + (u : ℂ) * Complex.I))) +
        (Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (d : ℂ) * Complex.I)) -
          Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (c : ℂ) * Complex.I))) := by ring
    _ = (∫ σ in a..b, ∫ u in c..d, gσ σ u) + (∫ σ in a..b, ∫ u in c..d, Complex.I * gu σ u) := by
        rw [h1, h2]
    _ = ∫ σ in a..b, ∫ u in c..d, (gσ σ u + Complex.I * gu σ u) := hadd_outer
    _ = _ := by
        refine intervalIntegral.integral_congr fun σ _ => intervalIntegral.integral_congr fun u _ => hcr σ u

set_option maxHeartbeats 600000 in
/-- Extension of `cauchy_pompeiu_rect_C1` to `θ` continuous on `[c, d]` and `C¹` with `|θ'| ≤ M_sl`
on the OPEN interval `(c, d)` (shrinking `[c + ε, d - ε]` and passing `ε → 0⁺`). -/
theorem cauchy_pompeiu_rect_holo_phase {a b c d M_sl : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hM : 0 ≤ M_sl)
    {H K : ℂ → ℂ} {θ : ℝ → ℝ}
    (hH : ∀ σ ∈ Set.Icc a b, ∀ u ∈ Set.Icc c d, AnalyticAt ℂ H ((σ : ℂ) + (u : ℂ) * Complex.I))
    (hK : ∀ σ ∈ Set.Icc a b, ∀ u ∈ Set.Icc c d, AnalyticAt ℂ K ((σ : ℂ) + (u : ℂ) * Complex.I))
    (hθ_cont : ContinuousOn θ (Set.Icc c d))
    (hθ_open : ∀ u ∈ Set.Ioo c d, DifferentiableAt ℝ θ u ∧ |deriv θ u| ≤ M_sl)
    (hθ'_open : ContinuousOn (deriv θ) (Set.Ioo c d)) :
    let g : ℂ → ℂ := fun s => H s - F0Phase θ s.im * K s
    (∫ u in c..d, g ((b : ℂ) + (u : ℂ) * Complex.I)) -
    (∫ u in c..d, g ((a : ℂ) + (u : ℂ) * Complex.I)) +
    Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (d : ℂ) * Complex.I)) -
    Complex.I * (∫ σ in a..b, g ((σ : ℂ) + (c : ℂ) * Complex.I)) =
    ∫ σ in a..b, ∫ u in c..d,
      ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) := by
  intro g
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp
  have hmap_cont : Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ => H ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc c d) :=
    fun p hp => ContinuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (g := H)
      (hH p.1 hp.1 p.2 hp.2).continuousAt hmap_cont.continuousWithinAt
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ => K ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc c d) :=
    fun p hp => ContinuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (g := K)
      (hK p.1 hp.1 p.2 hp.2).continuousAt hmap_cont.continuousWithinAt
  have hF0_cont : ContinuousOn (fun p : ℝ × ℝ => F0Phase θ p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (continuousOn_F0Phase hθ_cont).comp continuous_snd.continuousOn fun _ hp => hp.2
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ => g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (hH_cont.sub (hF0_cont.mul hK_cont)).congr fun p _ => by simp [g]
  obtain ⟨M_K, hM_K⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
  have hMK_nn : 0 ≤ M_K := le_trans (norm_nonneg _) (hM_K (a, c) ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩)
  obtain ⟨M_g, hM_g⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_cont
  let LHS : ℝ → ℂ := fun ε =>
    (∫ u in (c + ε)..(d - ε), g ((b : ℂ) + (u : ℂ) * Complex.I)) -
    (∫ u in (c + ε)..(d - ε), g ((a : ℂ) + (u : ℂ) * Complex.I)) +
    Complex.I * (∫ σ in a..b, g ((σ : ℂ) + ((d - ε : ℝ) : ℂ) * Complex.I)) -
    Complex.I * (∫ σ in a..b, g ((σ : ℂ) + ((c + ε : ℝ) : ℂ) * Complex.I))
  let RHS : ℝ → ℂ := fun ε =>
    ∫ σ in a..b, ∫ u in (c + ε)..(d - ε),
      ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I)
  have heq_ev : LHS =ᶠ[𝓝[>] (0 : ℝ)] RHS := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (d - c) / 2 by linarith)] with ε hε
    exact cauchy_pompeiu_rect_C1 hab (by linarith [hε.2])
      (fun σ hσ u hu => hH σ hσ u ⟨by linarith [hu.1, hε.1], by linarith [hu.2, hε.1]⟩)
      (fun σ hσ u hu => hK σ hσ u ⟨by linarith [hu.1, hε.1], by linarith [hu.2, hε.1]⟩)
      (fun u hu => (hθ_open u ⟨by linarith [hu.1, hε.1], by linarith [hu.2, hε.1]⟩).1)
      (hθ'_open.mono fun u hu => ⟨by linarith [hu.1, hε.1], by linarith [hu.2, hε.1]⟩)
  have hLHS_tend : Tendsto LHS (𝓝[>] 0) (𝓝 (LHS 0)) := by
    have hV : ∀ σ ∈ Set.Icc a b,
        Tendsto (fun ε : ℝ => ∫ u in (c + ε)..(d - ε), g ((σ : ℂ) + (u : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 (∫ u in c..d, g ((σ : ℂ) + (u : ℂ) * Complex.I))) := fun σ hσ => by
      have hc_u : ContinuousOn (fun u : ℝ => g ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc c d) :=
        continuousOn_slice_snd hg_cont hσ
      have hprim : ContinuousOn (fun x => ∫ u in c..x, g ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc c d) :=
        (intervalIntegral.continuousOn_primitive_interval'
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr hc_u.integrableOn_Icc)
          Set.left_mem_uIcc).mono (by rw [Set.uIcc_of_le hcd])
      have h1 : Tendsto (fun ε : ℝ => ∫ u in c..(d - ε), g ((σ : ℂ) + (u : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 (∫ u in c..d, g ((σ : ℂ) + (u : ℂ) * Complex.I))) := by
        have ht : Tendsto (fun ε : ℝ => d - ε) (𝓝[>] 0) (𝓝[Set.Icc c d] d) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa [sub_zero, id_eq] using (tendsto_const_nhds (x := d)).sub ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))))
            (by filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d - c by linarith)] with ε hε; exact ⟨by linarith [hε.2], by linarith [hε.1]⟩)
        exact (hprim d (Set.right_mem_Icc.mpr hcd)).tendsto.comp ht
      have h2 : Tendsto (fun ε : ℝ => ∫ u in c..(c + ε), g ((σ : ℂ) + (u : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 0) := by
        have ht : Tendsto (fun ε : ℝ => c + ε) (𝓝[>] 0) (𝓝[Set.Icc c d] c) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa [add_zero, id_eq] using (tendsto_const_nhds (x := c)).add ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))))
            (by filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d - c by linarith)] with ε hε; exact ⟨by linarith [hε.1], by linarith [hε.2]⟩)
        simpa [Function.comp_def] using (hprim c (Set.left_mem_Icc.mpr hcd)).tendsto.comp ht
      have hrew : (fun ε : ℝ => ∫ u in (c + ε)..(d - ε), g ((σ : ℂ) + (u : ℂ) * Complex.I)) =ᶠ[𝓝[>] 0]
          fun ε => (∫ u in c..(d - ε), g ((σ : ℂ) + (u : ℂ) * Complex.I)) -
            (∫ u in c..(c + ε), g ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (d - c) / 2 by linarith)] with ε hε
        have hi1 : IntervalIntegrable (fun u => g ((σ : ℂ) + (u : ℂ) * Complex.I)) volume c (c + ε) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hε.1])).mpr
            (hc_u.mono (show Set.Icc c (c + ε) ⊆ Set.Icc c d from fun u hu => ⟨hu.1, by linarith [hu.2, hε.2]⟩)).integrableOn_Icc
        have hi2 : IntervalIntegrable (fun u => g ((σ : ℂ) + (u : ℂ) * Complex.I)) volume (c + ε) (d - ε) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hε.2])).mpr
            (hc_u.mono (show Set.Icc (c + ε) (d - ε) ⊆ Set.Icc c d from fun u hu => ⟨by linarith [hu.1, hε.1], by linarith [hu.2, hε.1]⟩)).integrableOn_Icc
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        linear_combination hadd
      exact ((h1.sub h2).congr' hrew.symm).trans (by simp)
    have hH_top : Tendsto (fun ε : ℝ => ∫ σ in a..b, g ((σ : ℂ) + ((d - ε : ℝ) : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (∫ σ in a..b, g ((σ : ℂ) + (d : ℂ) * Complex.I))) := by
      simp_rw [intervalIntegral.integral_of_le hab]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => M_g) ?_ ?_
        (integrableOn_const (by simp [Real.volume_Ioc])) ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d - c by linarith)] with ε hε
        exact ((continuousOn_slice_fst hg_cont ⟨by linarith [hε.2], by linarith [hε.1]⟩).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d - c by linarith)] with ε hε
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
        exact hM_g (σ, d - ε) ⟨Set.Ioc_subset_Icc_self hσ, ⟨by linarith [hε.2], by linarith [hε.1]⟩⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
        have ht : Tendsto (fun ε : ℝ => d - ε) (𝓝[>] 0) (𝓝[Set.Icc c d] d) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa [sub_zero, id_eq] using (tendsto_const_nhds (x := d)).sub ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))))
            (by filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d - c by linarith)] with ε hε
                exact ⟨by linarith [hε.2], by linarith [hε.1]⟩)
        exact (continuousOn_slice_snd hg_cont (Set.Ioc_subset_Icc_self hσ) d (Set.right_mem_Icc.mpr hcd)).tendsto.comp ht
    have hH_bot : Tendsto (fun ε : ℝ => ∫ σ in a..b, g ((σ : ℂ) + ((c + ε : ℝ) : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (∫ σ in a..b, g ((σ : ℂ) + (c : ℂ) * Complex.I))) := by
      simp_rw [intervalIntegral.integral_of_le hab]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => M_g) ?_ ?_
        (integrableOn_const (by simp [Real.volume_Ioc])) ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d - c by linarith)] with ε hε
        exact ((continuousOn_slice_fst hg_cont ⟨by linarith [hε.1], by linarith [hε.2]⟩).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d - c by linarith)] with ε hε
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
        exact hM_g (σ, c + ε) ⟨Set.Ioc_subset_Icc_self hσ, ⟨by linarith [hε.1], by linarith [hε.2]⟩⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
        have ht : Tendsto (fun ε : ℝ => c + ε) (𝓝[>] 0) (𝓝[Set.Icc c d] c) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa [add_zero, id_eq] using (tendsto_const_nhds (x := c)).add ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))))
            (by filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d - c by linarith)] with ε hε
                exact ⟨by linarith [hε.1], by linarith [hε.2]⟩)
        exact (continuousOn_slice_snd hg_cont (Set.Ioc_subset_Icc_self hσ) c (Set.left_mem_Icc.mpr hcd)).tendsto.comp ht
    simpa [LHS] using (((hV b ⟨hab, le_rfl⟩).sub (hV a ⟨le_rfl, hab⟩)).add (hH_top.const_mul Complex.I)).sub
      (hH_bot.const_mul Complex.I)
  have hRHS_tend : Tendsto RHS (𝓝[>] 0) (𝓝 (RHS 0)) := by
    set B : ℝ := 4 * Real.pi * M_sl * M_K
    have hB_nn : 0 ≤ B := by positivity
    have hinner_pt : ∀ σ ∈ Set.Icc a b,
        Tendsto (fun ε : ℝ => ∫ u in (c + ε)..(d - ε),
            ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I))
          (𝓝[>] 0)
          (𝓝 (∫ u in c..d,
            ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I))) := by
      intro σ hσ
      let q : ℝ → ℂ := fun u =>
        ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I)
      have hq_cont : ContinuousOn q (Set.Ioo c d) :=
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hθ'_open)).mul
          (continuousOn_F0Phase (hθ_cont.mono Set.Ioo_subset_Icc_self))).mul
          ((continuousOn_slice_snd hK_cont hσ).mono Set.Ioo_subset_Icc_self)
      have hq_bd : ∀ u ∈ Set.Ioo c d, ‖q u‖ ≤ B := fun u hu => by
        dsimp only [q, B]
        rw [norm_mul, norm_mul, norm_F0Phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hθ_open u hu).2 (by positivity))
          (hM_K (σ, u) ⟨hσ, Set.Ioo_subset_Icc_self hu⟩) (norm_nonneg _) (by positivity)
      have heq_Ioo : ∫ u in c..d, q u = ∫ u in Set.Ioo c d, q u := by
        rw [intervalIntegral.integral_of_le hcd, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [heq_Ioo]
      have hrew_ε : (fun ε : ℝ => ∫ u in (c + ε)..(d - ε), q u) =ᶠ[𝓝[>] 0]
          fun ε => ∫ u in Set.Ioo c d, (Set.Ioc (c + ε) (d - ε)).indicator q u := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (d - c) / 2 by linarith)] with ε hε
        rw [intervalIntegral.integral_of_le (by linarith [hε.2]),
            MeasureTheory.setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (show Set.Ioc (c + ε) (d - ε) ⊆ Set.Ioo c d from fun u hu => ⟨by linarith [hu.1, hε.1], by linarith [hu.2, hε.1]⟩)]
      refine Filter.Tendsto.congr' hrew_ε.symm ?_
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
        (integrableOn_const (by simp [Real.volume_Ioo])) ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (d - c) / 2 by linarith)] with ε _
        exact (hq_cont.aestronglyMeasurable measurableSet_Ioo).indicator measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (d - c) / 2 by linarith)] with ε _
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        by_cases hmem : u ∈ Set.Ioc (c + ε) (d - ε)
        · rw [Set.indicator_of_mem hmem]; exact hq_bd u hu
        · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hB_nn
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2))] with ε hε
        have h1 : ε < u - c := lt_of_lt_of_le hε.2 (min_le_left _ _)
        have h2 : ε < d - u := lt_of_lt_of_le hε.2 (min_le_right _ _)
        exact (Set.indicator_of_mem (show u ∈ Set.Ioc (c + ε) (d - ε) from ⟨by linarith, by linarith⟩) q).symm
    dsimp only [RHS]
    simp_rw [intervalIntegral.integral_of_le hab, add_zero, sub_zero]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B * (d - c)) ?_ ?_
      (integrableOn_const (by simp [Real.volume_Ioc])) ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (d - c) / 2 by linarith)] with ε hε
      have hcdε : c + ε ≤ d - ε := by linarith [hε.2]
      have hcont2 : ContinuousOn (fun p : ℝ × ℝ =>
          ((4 * Real.pi * deriv θ p.2 : ℝ) : ℂ) * F0Phase θ p.2 * K ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
          (Set.Icc a b ×ˢ Set.Icc (c + ε) (d - ε)) :=
        ((Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_const.mul (hθ'_open.comp (continuous_snd.continuousOn (s := Set.Icc a b ×ˢ Set.Icc (c + ε) (d - ε)))
              fun _ hp => ⟨by linarith [hp.2.1, hε.1], by linarith [hp.2.2, hε.1]⟩))).mul
          (hF0_cont.mono fun _ hp => ⟨hp.1, ⟨by linarith [hp.2.1, hε.1], by linarith [hp.2.2, hε.1]⟩⟩)).mul
          (hK_cont.mono fun _ hp => ⟨hp.1, ⟨by linarith [hp.2.1, hε.1], by linarith [hp.2.2, hε.1]⟩⟩)
      have hp : Integrable (fun p : ℝ × ℝ =>
          ((4 * Real.pi * deriv θ p.2 : ℝ) : ℂ) * F0Phase θ p.2 * K ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
          ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc (c + ε) (d - ε)))) := by
        rw [MeasureTheory.Measure.prod_restrict]
        exact hcont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact (MeasureTheory.IntegrableOn.congr_fun hp.integral_prod_left (fun σ _ => by
        rw [intervalIntegral.integral_of_le hcdε, ← MeasureTheory.integral_Icc_eq_integral_Ioc]) measurableSet_Icc).mono_set
        Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (d - c) / 2 by linarith)] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      have hcdε : c + ε ≤ d - ε := by linarith [hε.2]
      calc ‖∫ u in (c + ε)..(d - ε),
            ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I)‖
          ≤ B * |(d - ε) - (c + ε)| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
            rw [Set.uIoc_of_le hcdε] at hu
            have huo : u ∈ Set.Ioo c d := ⟨by linarith [hu.1, hε.1], by linarith [hu.2, hε.1]⟩
            rw [norm_mul, norm_mul, norm_F0Phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hθ_open u huo).2 (by positivity))
              (hM_K (σ, u) ⟨Set.Ioc_subset_Icc_self hσ, Set.Ioo_subset_Icc_self huo⟩) (norm_nonneg _) (by positivity)
        _ ≤ B * (d - c) := by
            rw [abs_of_nonneg (by linarith [hε.2])]; exact mul_le_mul_of_nonneg_left (by linarith [hε.1]) hB_nn
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      exact hinner_pt σ (Set.Ioc_subset_Icc_self hσ)
  have heq0 : LHS 0 = RHS 0 := tendsto_nhds_unique hLHS_tend (hRHS_tend.congr' heq_ev.symm)
  simpa [LHS, RHS] using heq0

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `F0Phase` has unit modulus everywhere. -/
example (u : ℝ) : ‖F0Phase (fun _ => 0) u‖ = 1 := norm_F0Phase _ u

end BallotBessel.ShellBase
