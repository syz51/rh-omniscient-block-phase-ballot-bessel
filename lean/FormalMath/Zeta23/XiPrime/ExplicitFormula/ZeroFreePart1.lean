/-
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`zeta23/Zeta23/XiPrime/ExplicitFormula/ZeroFree.lean`).
SPDX-License-Identifier: Apache-2.0
Local modifications: relocated under `FormalMath.Zeta23.XiPrime.ExplicitFormula.ZeroFreePart1` for Lean `v4.36.0` (eliminating
`Foo.lean`/`Foo/` prefix collisions per standalone-formalization and reusing Wave-1 modules).
-/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ExplicitFormula/ZeroFree.lean — (F2): every zero of ξ′ lies in the open critical strip.

TARGETS (interface: Zeta23/XiPrime/ExplicitFormula.lean §2):
  re_logDeriv_xi_pos            : 1 ≤ Re s → 0 < Re ξ′/ξ(s)
  xiDeriv_ne_zero_of_one_le_re  : 1 ≤ Re s → ξ′(s) ≠ 0
  xiDeriv_ne_zero_of_re_nonpos  : Re s ≤ 0 → ξ′(s) ≠ 0
  xiDerivZerosInStrip_holds     : XiDerivZerosInStrip
all four in namespace Zeta23.XiPrime; every auxiliary statement lives in Zeta23.XiPrime.ZeroFree.

ROUTE (Hadamard-free; no product formula for ξ is used).  Fix s with ξ(s) ≠ 0, put s′ := reflect s
= 1 − s̄ and the weight  wt s w := 1/(s − w) − 1/(s′ − w)  (two simple poles, O(|w|⁻²) at ∞).
(1) Weighted argument principle with a MEROMORPHIC weight (generic, on top of
    Zeta23.Analytic.residueTheorem_finset): (1/2πi)∮ g·f′/f = Σ_{zeros ρ} ord_ρ(f) g(ρ) + Σ_{poles q of g} r_q f′/f(q).
(2) Applied to f = ξ (entire; zeros = nontrivial zeros of ζ with the same order) and g = wt s on the
    SQUARE [1 − R, R] × [−R, R] at a good height R = R_j of Zeta23.WeilEF.good_heights:
      (1/2πi)∮ = Σ_{|γ_ρ|<R} m_ρ wt s ρ − ξ′/ξ(s) + ξ′/ξ(s′).
(3) The whole border integral → 0 as j → ∞: on the border |wt s| ≤ 4|s − s′|/R² while
    |ξ′/ξ| ≤ C(log²(j+10) + log(2+R)) (good heights + Γℝ′/Γℝ growth in the strip; Stirling for ψ and
    |ζ′/ζ| bounded to the right of 3/2; the functional equation ξ′/ξ(1−w) = −ξ′/ξ(w) to the left),
    and the perimeter is 8R − 2: total O(log²j / j).  [Growing the square kills the vertical sides
    directly, so no full-line integrals are needed, as opposed to sending R → ∞ at fixed width and
    then the width → ∞.]
    The finite zero sums → the tsum over Zeta23.zetaZeroConfig (|wt s ρ| ≤ C_s/(1+|γ_ρ|²) and
    Zeta23.WeilEF.zero_sum_inv_sq).  Hence  ξ′/ξ(s) − ξ′/ξ(s′) = Σ'_ρ m_ρ wt s ρ.
(4) Symmetry: ξ′/ξ(s′) = −conj ξ′/ξ(s), so the left side is 2 Re ξ′/ξ(s); and
    Re wt s ρ = Re 1/(s−ρ) + Re 1/(s − reflect ρ), so reindexing by the involution ρ ↦ reflect ρ of the
    zero set gives  Re ξ′/ξ(s) = Σ'_ρ m_ρ (σ − β)/|s − ρ|²  (re_logDeriv_xi_eq_tsum).
(5) For σ ≥ 1 every term is > 0 (β < 1) and a zero exists (Riemann–von Mangoldt), so Re ξ′/ξ(s) > 0 and
    ξ′(s) = ξ(s)·ξ′/ξ(s) ≠ 0; σ ≤ 0 follows from ξ′(1−s) = −ξ′(s) (Seam.xiDeriv_one_sub).
-/
import FormalMath.Zeta23.XiPrime.ExplicitFormula.Core
import FormalMath.Zeta23.WeilEF.ZeroSumLimit
import FormalMath.Zeta23.GammaFacts.StirlingVert
import FormalMath.Zeta23.GammaFacts.Series
import FormalMath.Zeta23.GammaFacts.Complete
import FormalMath.Zeta23.RvM.Statement
import FormalMath.Zeta23.Support.AssemblyHelpers

open scoped BigOperators ComplexConjugate
open Complex MeasureTheory Set Filter Topology Asymptotics

noncomputable section

namespace Zeta23
namespace XiPrime
namespace ZeroFree

/-! ## §A. Generic residue calculus: a meromorphic weight against f′/f; an ML bound -/

/-- Near a zero ρ of finite order of an analytic f, with a weight g analytic at ρ:
g·f′/f − ord_ρ(f)·g(ρ)/(· − ρ) is bounded on a punctured neighbourhood of ρ. -/
theorem isBigO_mul_logDeriv_near_zero {f g : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hord : analyticOrderAt f ρ ≠ ⊤) (hg : AnalyticAt ℂ g ρ) :
    ((fun s => g s * logDeriv f s) - fun s => (analyticOrderNatAt f ρ : ℂ) * g ρ / (s - ρ))
      =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := by
  obtain ⟨h, hh, hh0, hfh⟩ := hf.analyticOrderAt_ne_top.mp hord
  have hh_ne : ∀ᶠ s in 𝓝 ρ, h s ≠ 0 := hh.continuousAt.eventually_ne hh0
  have h2 : ∀ᶠ s in 𝓝 ρ, f =ᶠ[𝓝 s] (fun s => (s - ρ) ^ analyticOrderNatAt f ρ • h s) :=
    hfh.eventually_nhds
  have h3 : ∀ᶠ s in 𝓝 ρ, AnalyticAt ℂ h s := hh.eventually_analyticAt
  have hexp : ∀ᶠ s in 𝓝[≠] ρ,
      (analyticOrderNatAt f ρ : ℂ) * ((g s - g ρ) / (s - ρ)) + g s * logDeriv h s
        = ((fun s => g s * logDeriv f s) - fun s =>
            (analyticOrderNatAt f ρ : ℂ) * g ρ / (s - ρ)) s := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2,
      mem_nhdsWithin_of_mem_nhds hh_ne, mem_nhdsWithin_of_mem_nhds h3]
      with s hs hfs hhs hhas
    have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
    have hld : logDeriv f s = (analyticOrderNatAt f ρ : ℂ) / (s - ρ) + logDeriv h s := by
      have e1 : logDeriv f s = logDeriv (fun s => (s - ρ) ^ analyticOrderNatAt f ρ * h s) s := by
        simp only [logDeriv_apply, hfs.deriv_eq, hfs.self_of_nhds, smul_eq_mul]
      rw [e1, logDeriv_fun_mul (f := fun s : ℂ => (s - ρ) ^ analyticOrderNatAt f ρ) (g := h) s
        (pow_ne_zero _ hsρ) hhs (by fun_prop) hhas.differentiableAt]
      have e2 : logDeriv (fun s : ℂ => (s - ρ) ^ analyticOrderNatAt f ρ) s
          = (analyticOrderNatAt f ρ : ℂ) / (s - ρ) := by
        rw [show (fun s : ℂ => (s - ρ) ^ analyticOrderNatAt f ρ)
            = (fun x : ℂ => x ^ analyticOrderNatAt f ρ) ∘ (fun s => s - ρ) from rfl,
          logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
        simp
      rw [e2]
    simp only [Pi.sub_apply, hld]
    ring
  have hslope : Tendsto (fun s => (g s - g ρ) / (s - ρ)) (𝓝[≠] ρ) (𝓝 (deriv g ρ)) := by
    have := hasDerivAt_iff_tendsto_slope.mp hg.differentiableAt.hasDerivAt
    simpa only [slope_fun_def_field] using this
  have hcont : Tendsto (fun s => g s * logDeriv h s) (𝓝[≠] ρ) (𝓝 (g ρ * logDeriv h ρ)) := by
    have : ContinuousAt (fun s => g s * logDeriv h s) ρ := by
      show ContinuousAt (fun s => g s * (deriv h s / h s)) ρ
      exact hg.continuousAt.mul (hh.deriv.continuousAt.div hh.continuousAt hh0)
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have hO : (fun s => (analyticOrderNatAt f ρ : ℂ) * ((g s - g ρ) / (s - ρ))
      + g s * logDeriv h s) =O[𝓝[≠] ρ] (1 : ℂ → ℂ) :=
    ((hslope.const_mul (analyticOrderNatAt f ρ : ℂ)).add hcont).isBigO_one ℂ
  exact hO.congr' hexp EventuallyEq.rfl

/-- Near a simple pole q of the weight g (principal part r/(· − q)), with F differentiable at q:
g·F − r·F(q)/(· − q) is bounded on a punctured neighbourhood of q. -/
theorem isBigO_mul_near_weightPole {F g : ℂ → ℂ} {q r : ℂ} (hF : DifferentiableAt ℂ F q)
    (hg : (g - fun s => r / (s - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ)) :
    ((fun s => g s * F s) - fun s => r * F q / (s - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
  have hFc : Tendsto F (𝓝[≠] q) (𝓝 (F q)) := hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hFO : F =O[𝓝[≠] q] (1 : ℂ → ℂ) := hFc.isBigO_one ℂ
  have hslope : Tendsto (fun s => (F s - F q) / (s - q)) (𝓝[≠] q) (𝓝 (deriv F q)) := by
    have := hasDerivAt_iff_tendsto_slope.mp hF.hasDerivAt
    simpa only [slope_fun_def_field] using this
  have h1 : (fun s => (g - fun s => r / (s - q)) s * F s) =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
    have := hg.mul hFO
    simpa only [Pi.one_apply, mul_one, Pi.one_def] using this
  have h2 : (fun s => r * ((F s - F q) / (s - q))) =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
    (hslope.const_mul r).isBigO_one ℂ
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsq : s - q ≠ 0 := sub_ne_zero.mpr hs
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- **Weighted argument principle with a meromorphic weight.**  f analytic on a neighbourhood of
every point of the closed rectangle and nonvanishing on its border, Z its (finite) zero set there;
g analytic on the rectangle off a finite set Q of interior points, disjoint from Z, with principal
part r q/(· − q) at q ∈ Q.  Then
(1/2πi)∮ g·f′/f = Σ_{ρ∈Z} ord_ρ(f)·g(ρ) + Σ_{q∈Q} r q·(f′/f)(q). -/
theorem rectangleIntegral'_mul_logDeriv_weightPoles {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (Z Q : Finset ℂ) (hZQ : Disjoint Z Q)
    (hQint : ∀ q ∈ Q, Rectangle z w ∈ 𝓝 q)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w))
    (hg : ∀ p ∈ Rectangle z w \ (Q : Set ℂ), AnalyticAt ℂ g p)
    (hborder : ∀ p ∈ RectangleBorder z w, f p ≠ 0)
    (hZ : ∀ p ∈ Rectangle z w, f p = 0 ↔ p ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w)
    (r : ℂ → ℂ) (hnear : ∀ q ∈ Q, (g - fun s => r q / (s - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ)) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ + ∑ q ∈ Q, r q * logDeriv f q := by
  classical
  have hZnotQ : ∀ ρ ∈ Z, ρ ∉ Q := fun ρ hρ hρQ => Finset.disjoint_left.mp hZQ hρ hρQ
  have hQnotZ : ∀ q ∈ Q, q ∉ Z := fun q hq hqZ => Finset.disjoint_left.mp hZQ hqZ hq
  -- a border point where f ≠ 0, hence all orders in the (preconnected) rectangle are finite
  have hzB : z ∈ RectangleBorder z w := Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc, rfl⟩))
  have hz0 : f z ≠ 0 := hborder z hzB
  have hzR : z ∈ Rectangle z w := rectangleBorder_subset_rectangle z w hzB
  -- (IsPreconnected via a Mathlib-elaborated Convex term: a locally elaborated type ascription
  -- Convex ℝ (Rectangle z w) picks an SMul ℝ ℂ instance for which ContinuousSMul is not found here.)
  have hpre : IsPreconnected (Rectangle z w) := by
    rw [rectangle_eq_convexHull]; exact (convex_convexHull ℝ _).isPreconnected
  have hordz : analyticOrderAt f z ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hz0)]
    exact ENat.zero_ne_top
  have hord : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤ := fun ρ hρ =>
    hf.analyticOrderAt_ne_top_of_isPreconnected hpre hzR (hZsub hρ) hordz
  -- zeros are interior points
  have hZint : ∀ ρ ∈ Z, Rectangle z w ∈ 𝓝 ρ := by
    intro ρ hρ
    have hρR : ρ ∈ Rectangle z w := hZsub hρ
    have hρB : ρ ∉ RectangleBorder z w := fun h => hborder ρ h ((hZ ρ hρR).mpr hρ)
    obtain ⟨h1, h2⟩ := hρR
    have h1' : z.re ≤ ρ.re ∧ ρ.re ≤ w.re := by simpa [uIcc_of_le hre] using h1
    have h2' : z.im ≤ ρ.im ∧ ρ.im ≤ w.im := by simpa [uIcc_of_le him] using h2
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, not_or] at hρB
    obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hρB
    rw [rectangle_mem_nhds_iff, mem_reProdIm, uIoo_of_le hre, uIoo_of_le him]
    refine ⟨⟨lt_of_le_of_ne h1'.1 (fun h => hb2 ⟨h.symm, h2⟩),
      lt_of_le_of_ne h1'.2 (fun h => hb4 ⟨h, h2⟩)⟩,
      ⟨lt_of_le_of_ne h2'.1 (fun h => hb1 ⟨h1, h.symm⟩),
      lt_of_le_of_ne h2'.2 (fun h => hb3 ⟨h1, h⟩)⟩⟩
  -- residues: ord·g at zeros of f, r·f′/f at poles of g
  let A : ℂ → ℂ := fun p => if p ∈ Q then r p * logDeriv f p else (analyticOrderNatAt f p : ℂ) * g p
  have hint : ∀ p ∈ Z ∪ Q, Rectangle z w ∈ 𝓝 p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    exacts [hZint p hp, hQint p hp]
  have key := Zeta23.Analytic.residueTheorem_finset (f := fun s => g s * logDeriv f s) hre him
    (Z ∪ Q) A hint ?holo ?near
  · rw [key, Finset.sum_union hZQ]
    have hZsum : ∑ p ∈ Z, A p = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ :=
      Finset.sum_congr rfl (fun p hp => by simp [A, hZnotQ p hp])
    have hQsum : ∑ p ∈ Q, A p = ∑ q ∈ Q, r q * logDeriv f q :=
      Finset.sum_congr rfl (fun p hp => by simp [A, hp])
    rw [hZsum, hQsum]
  case holo =>
    intro s hs
    have hsQ : s ∉ Q := fun h => hs.2 (by simp [h])
    have hsZ : s ∉ Z := fun h => hs.2 (by simp [h])
    have hfs : f s ≠ 0 := fun h => hsZ ((hZ s hs.1).mp h)
    have hfa := hf s hs.1
    have hga := hg s ⟨hs.1, by simpa using hsQ⟩
    apply DifferentiableAt.differentiableWithinAt
    show DifferentiableAt ℂ (fun s => g s * (deriv f s / f s)) s
    exact hga.differentiableAt.mul (hfa.deriv.differentiableAt.div hfa.differentiableAt hfs)
  case near =>
    intro p hp
    rcases Finset.mem_union.mp hp with hρ | hq
    · have hA : A p = (analyticOrderNatAt f p : ℂ) * g p := by simp [A, hZnotQ p hρ]
      have hga := hg p ⟨hZsub hρ, by simpa using hZnotQ p hρ⟩
      rw [hA]
      exact isBigO_mul_logDeriv_near_zero (hf p (hZsub hρ)) (hord p hρ) hga
    · have hA : A p = r p * logDeriv f p := by simp [A, hq]
      have hpR : p ∈ Rectangle z w := mem_of_mem_nhds (hQint p hq)
      have hfp : f p ≠ 0 := fun h => hQnotZ p hq ((hZ p hpR).mp h)
      have hfa := hf p hpR
      have hF : DifferentiableAt ℂ (logDeriv f) p := by
        have : logDeriv f = fun s => deriv f s / f s := by funext s; exact logDeriv_apply f s
        rw [this]
        exact hfa.deriv.differentiableAt.div hfa.differentiableAt hfp
      rw [hA]
      exact isBigO_mul_near_weightPole (F := logDeriv f) hF (hnear p hq)

/-- **ML bound** for a rectangle integral: ‖∮ f‖ ≤ (sup_border ‖f‖) · (perimeter). -/
theorem norm_rectangleIntegral_le {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    {M : ℝ} (hf : ∀ p ∈ RectangleBorder z w, ‖f p‖ ≤ M) :
    ‖RectangleIntegral f z w‖ ≤ M * (2 * (w.re - z.re) + 2 * (w.im - z.im)) := by
  have hH : ∀ y : ℝ, (∀ x ∈ Set.uIcc z.re w.re, ((x : ℂ) + y * I) ∈ RectangleBorder z w) →
      ‖HIntegral f z.re w.re y‖ ≤ M * (w.re - z.re) := by
    intro y hy
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := z.re) (b := w.re) (C := M)
      (f := fun x : ℝ => f (x + y * I)) (fun x hx => hf _ (hy x (Set.uIoc_subset_uIcc hx)))
    rw [abs_of_nonneg (by linarith)] at this
    exact this
  have hV : ∀ x : ℝ, (∀ y ∈ Set.uIcc z.im w.im, ((x : ℂ) + y * I) ∈ RectangleBorder z w) →
      ‖VIntegral f x z.im w.im‖ ≤ M * (w.im - z.im) := by
    intro x hx
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := z.im) (b := w.im) (C := M)
      (f := fun y : ℝ => f (x + y * I)) (fun y hy => hf _ (hx y (Set.uIoc_subset_uIcc hy)))
    rw [abs_of_nonneg (by linarith)] at this
    rw [VIntegral, norm_smul, Complex.norm_I, one_mul]
    exact this
  have h1 := hH z.im (fun x hx => mapsTo_rectangleBorder_left_im z w hx)
  have h2 := hH w.im (fun x hx => mapsTo_rectangleBorder_right_im z w hx)
  have h3 := hV w.re (fun y hy => mapsTo_rectangleBorder_right_re z w hy)
  have h4 := hV z.re (fun y hy => mapsTo_rectangleBorder_left_re z w hy)
  unfold RectangleIntegral
  calc ‖HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im
        + VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im‖
      ≤ ‖HIntegral f z.re w.re z.im‖ + ‖HIntegral f z.re w.re w.im‖
        + ‖VIntegral f w.re z.im w.im‖ + ‖VIntegral f z.re z.im w.im‖ := by
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl
    _ ≤ M * (2 * (w.re - z.re) + 2 * (w.im - z.im)) := by linarith

/-! ## §B. Facts about ξ: zeros, orders, symmetries of ξ′/ξ -/

/-- The zeros of ξ are exactly the nontrivial zeros of ζ (ξ(0) = ξ(1) = 1/2; off {0,1},
ξ = s(s−1)/2·Λ and the zeros of Λ are the nontrivial zeros of ζ). -/
theorem xi_eq_zero_iff (s : ℂ) : xi s = 0 ↔ IsNontrivialZero s := by
  by_cases h0 : s = 0
  · subst h0
    have : xi 0 = 1 / 2 := by simp [xi]
    rw [this]
    constructor
    · intro h; norm_num at h
    · rintro ⟨_, h, _⟩; simp at h
  by_cases h1 : s = 1
  · subst h1
    have : xi 1 = 1 / 2 := by simp [xi]
    rw [this]
    constructor
    · intro h; norm_num at h
    · rintro ⟨_, _, h⟩; simp at h
  rw [xi_eq s h0 h1, mul_eq_zero, ← Zeta23.RvM.completedRiemannZeta_eq_zero_iff]
  have : s * (s - 1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero
  simp [this]

theorem xi_eventuallyEq {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    xi =ᶠ[𝓝 ρ] fun s => s * (s - 1) / 2 * completedRiemannZeta s := by
  filter_upwards [isOpen_compl_singleton.mem_nhds h0, isOpen_compl_singleton.mem_nhds h1]
    with s hs0 hs1
  exact xi_eq s (by simpa using hs0) (by simpa using hs1)

/-- At a nontrivial zero, ord(ξ) = ord(Λ) = ord(ζ) = zeroMult. -/
theorem analyticOrderNatAt_xi {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    analyticOrderNatAt xi ρ = zeroMult ρ := by
  have h0 : ρ ≠ 0 := fun h => by have := hρ.2.1; simp [h] at this
  have h1 : ρ ≠ 1 := fun h => by have := hρ.2.2; simp [h] at this
  have hev := xi_eventuallyEq h0 h1
  have hΛ := Zeta23.RvM.analyticAt_completedRiemannZeta h0 h1
  have hp : AnalyticAt ℂ (fun s : ℂ => s * (s - 1) / 2) ρ :=
    (by fun_prop : Differentiable ℂ (fun s : ℂ => s * (s - 1) / 2)).analyticAt ρ
  have hp0 : analyticOrderAt (fun s : ℂ => s * (s - 1) / 2) ρ = 0 :=
    hp.analyticOrderAt_eq_zero.mpr (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero)
  have hmul := analyticOrderAt_mul hp hΛ
  rw [show ((fun s : ℂ => s * (s - 1) / 2) * completedRiemannZeta)
      = fun s => s * (s - 1) / 2 * completedRiemannZeta s from rfl] at hmul
  rw [← Zeta23.RvM.analyticOrderNatAt_completedRiemannZeta hρ.2.1 h1]
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr hev, hmul, hp0, zero_add]

/-- ξ′/ξ(1 − s) = −ξ′/ξ(s). -/
theorem logDeriv_xi_one_sub (s : ℂ) : logDeriv xi (1 - s) = -logDeriv xi s := by
  have hcomp : xi = xi ∘ (fun u : ℂ => 1 - u) := by
    funext u; simp [xi_one_sub]
  have hd : DifferentiableAt ℂ xi (1 - s) := xi_differentiable _
  have hg : DifferentiableAt ℂ (fun u : ℂ => 1 - u) s :=
    (differentiableAt_const _).sub differentiableAt_id
  have key := logDeriv_comp (x := s) hd hg
  rw [← hcomp] at key
  have hderiv : deriv (fun u : ℂ => 1 - u) s = -1 := by
    rw [deriv_const_sub, deriv_id'']
  rw [key, hderiv]
  ring

/-- ξ′/ξ(s̄) = conj ξ′/ξ(s). -/
theorem logDeriv_xi_conj (s : ℂ) : logDeriv xi (conj s) = conj (logDeriv xi s) := by
  rw [logDeriv_apply, logDeriv_apply, show deriv xi = xiDeriv from rfl, xiDeriv_conj, xi_conj,
    ← map_div₀]

/-- ξ(1 − s̄) = conj ξ(s). -/
theorem xi_reflect (s : ℂ) : xi (reflect s) = conj (xi s) := by
  show xi (1 - conj s) = _
  rw [xi_one_sub, xi_conj]

/-- ξ′/ξ(1 − s̄) = −conj ξ′/ξ(s). -/
theorem logDeriv_xi_reflect (s : ℂ) : logDeriv xi (reflect s) = -conj (logDeriv xi s) := by
  show logDeriv xi (1 - conj s) = _
  rw [logDeriv_xi_one_sub, logDeriv_xi_conj]

/-! ## §C. Growth of ξ′/ξ on the contour -/

/-- ψ is differentiable (in particular continuous) on the open right half-plane
(Γ analytic and nonvanishing there; as in Zeta23.WeilEF.digamma_growth_strip). -/
theorem differentiableAt_digamma {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.digamma s := by
  have hzero : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m h
    rw [h] at hs
    simp only [Complex.neg_re, Complex.natCast_re] at hs
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hΓan : AnalyticAt ℂ Complex.Gamma s := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hopen.mem_nhds hs] with w hw
    refine Complex.differentiableAt_Gamma w fun m => ?_
    intro h
    rw [h] at hw
    simp only [Complex.neg_re, Complex.natCast_re] at hw
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hzero
  have hψan : AnalyticAt ℂ Complex.digamma s := by
    have h1 : AnalyticAt ℂ (deriv Complex.Gamma) s := hΓan.deriv
    have h2 := h1.div hΓan hΓne
    exact h2.congr (by
      filter_upwards with w
      rw [Complex.digamma_def, logDeriv_apply]
      rfl)
  exact hψan.differentiableAt

/-- iterated functional equation: ψ(z + n) = ψ(z) + Σ_{k<n} 1/(z + k)  (Re z > 0). -/
theorem digamma_add_nat {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Complex.digamma (z + n) = Complex.digamma z + ∑ k ∈ Finset.range n, 1 / (z + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : ∀ m : ℕ, z + n ≠ -(m : ℂ) := by
      intro m h
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.neg_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_succ, ← add_assoc, Complex.digamma_apply_add_one _ hne, ih, Finset.sum_range_succ,
      one_div]
    ring

/-- ψ grows logarithmically on Re z ≥ 1/2: Stirling (Zeta23.StirlingVert.digamma_stirling) for
|Im z| ≥ 1/2; for |Im z| < 1/2 shift z back into the compact box [1/2,3/2] × [−1/2,1/2] with the
functional equation and bound the harmonic-type sum by 2(1 + log n). -/
theorem norm_digamma_le : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 2 ≤ z.re →
    ‖Complex.digamma z‖ ≤ C * Real.log (2 + ‖z‖) := by
  -- the compact box
  have hK : IsCompact (Set.Icc (1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn Complex.digamma (Set.Icc (1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    intro s hs
    have : 1 / 2 ≤ s.re := (Complex.mem_reProdIm.mp hs).1.1
    exact (differentiableAt_digamma (by linarith)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (by
    rw [Complex.mem_reProdIm, Complex.one_re, Complex.one_im, Set.mem_Icc, Set.mem_Icc]; norm_num))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set K₀ : ℝ := 14 + Real.pi + Real.log 4 with hK₀
  have hK₀0 : 0 ≤ K₀ := by have := Real.pi_pos; rw [hK₀]; linarith
  refine ⟨(K₀ + M + 4) / Real.log 2 + 2, by positivity, fun z hz => ?_⟩
  have hL : Real.log 2 ≤ Real.log (2 + ‖z‖) :=
    Real.log_le_log two_pos (by linarith [norm_nonneg z])
  have hL0 : 0 < Real.log (2 + ‖z‖) := hlog2.trans_le hL
  suffices h : ‖Complex.digamma z‖ ≤ 2 * Real.log (2 + ‖z‖) + (K₀ + M + 4) by
    calc ‖Complex.digamma z‖ ≤ 2 * Real.log (2 + ‖z‖) + (K₀ + M + 4) := h
      _ = 2 * Real.log (2 + ‖z‖) + ((K₀ + M + 4) / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ 2 * Real.log (2 + ‖z‖) + ((K₀ + M + 4) / Real.log 2) * Real.log (2 + ‖z‖) := by
          have : 0 ≤ (K₀ + M + 4) / Real.log 2 := by positivity
          nlinarith
      _ = ((K₀ + M + 4) / Real.log 2 + 2) * Real.log (2 + ‖z‖) := by ring
  have hzre0 : 0 < z.re := by linarith
  have hnorm_lo : 1 / 2 ≤ ‖z‖ := le_trans hz (le_trans (le_abs_self _) (Complex.abs_re_le_norm z))
  have hnorm0 : 0 < ‖z‖ := by linarith
  rcases le_or_gt (1 / 2 : ℝ) |z.im| with him | him
  · -- Stirling: ‖ψ‖ ≤ ‖ψ − log z + (1/2)/z‖ + ‖log z‖ + ‖(1/2)/z‖ ≤ 12 + (log 4 + log(2+|z|) + π) + 2
    have hst := Zeta23.StirlingVert.digamma_stirling (w := z) hzre0 him
    have hlog_s : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
      calc ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ |Real.log ‖z‖| + Real.pi := by
            rw [Complex.log_re, Complex.log_im]
            have := Complex.abs_arg_le_pi z
            linarith
    have hlog_abs : |Real.log ‖z‖| ≤ Real.log 4 + Real.log (2 + ‖z‖) := by
      rcases le_or_gt (Real.log ‖z‖) 0 with hneg | hpos
      · have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖z‖ := Real.log_le_log (by norm_num) (by linarith)
        have h2 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
          rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]
        rw [abs_of_nonpos hneg]
        linarith
      · rw [abs_of_pos hpos]
        have h1 : Real.log ‖z‖ ≤ Real.log (2 + ‖z‖) := Real.log_le_log hnorm0 (by linarith)
        linarith
    have hinv : ‖(1 / 2 : ℂ) / z‖ ≤ 2 := by
      rw [norm_div, div_le_iff₀ hnorm0]
      have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num)]
      rw [h1]; linarith
    have him2 : 3 / z.im ^ 2 ≤ 12 := by
      have h1 : (1 / 4 : ℝ) ≤ z.im ^ 2 := by nlinarith [abs_nonneg z.im, sq_abs z.im]
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    have hsplit : ‖Complex.digamma z‖
        ≤ ‖Complex.digamma z - Complex.log z + (1 / 2 : ℂ) / z‖ + ‖Complex.log z‖
          + ‖(1 / 2 : ℂ) / z‖ := by
      have h2 : Complex.digamma z = (Complex.digamma z - Complex.log z + (1 / 2 : ℂ) / z)
          + Complex.log z - (1 / 2 : ℂ) / z := by ring
      calc ‖Complex.digamma z‖
          = ‖(Complex.digamma z - Complex.log z + (1 / 2 : ℂ) / z) + Complex.log z
              - (1 / 2 : ℂ) / z‖ := by rw [← h2]
        _ ≤ ‖(Complex.digamma z - Complex.log z + (1 / 2 : ℂ) / z) + Complex.log z‖
            + ‖(1 / 2 : ℂ) / z‖ := norm_sub_le _ _
        _ ≤ _ := by
            have := norm_add_le (Complex.digamma z - Complex.log z + (1 / 2 : ℂ) / z) (Complex.log z)
            linarith
    rw [hK₀]
    linarith [hL0]
  · -- near the real axis: z = z₀ + n with z₀ in the box
    set n : ℕ := ⌊z.re - 1 / 2⌋₊ with hn
    set z₀ : ℂ := z - n with hz₀
    have hfl : (n : ℝ) ≤ z.re - 1 / 2 := Nat.floor_le (by linarith)
    have hfl2 : z.re - 1 / 2 < n + 1 := Nat.lt_floor_add_one (z.re - 1 / 2)
    have hz₀re : z₀.re = z.re - n := by simp [hz₀]
    have hz₀im : z₀.im = z.im := by simp [hz₀]
    have hz₀B : z₀ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
      rw [Complex.mem_reProdIm, hz₀re, hz₀im, Set.mem_Icc, Set.mem_Icc]
      have := abs_lt.mp him
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hz₀pos : 0 < z₀.re := by rw [hz₀re]; linarith
    have hzeq : z = z₀ + n := by simp [hz₀]
    have hψ : Complex.digamma z = Complex.digamma z₀ + ∑ k ∈ Finset.range n, 1 / (z₀ + k) := by
      rw [hzeq]; exact digamma_add_nat hz₀pos n
    have hterm : ∀ k ∈ Finset.range n, ‖1 / (z₀ + (k : ℂ))‖ ≤ 2 * (1 / ((k : ℝ) + 1)) := by
      intro k _
      have hre : (z₀ + (k : ℂ)).re = z₀.re + k := by simp
      have hpos : 0 < z₀.re + k := by positivity
      have hnk : z₀.re + k ≤ ‖z₀ + (k : ℂ)‖ := by
        calc z₀.re + k = |(z₀ + (k : ℂ)).re| := by rw [hre, abs_of_pos hpos]
          _ ≤ ‖z₀ + (k : ℂ)‖ := Complex.abs_re_le_norm _
      rw [norm_div, norm_one]
      calc 1 / ‖z₀ + (k : ℂ)‖ ≤ 1 / (z₀.re + k) := one_div_le_one_div_of_le hpos hnk
        _ ≤ 1 / (1 / 2 + k) := one_div_le_one_div_of_le (by positivity) (by linarith [hz₀B.1.1])
        _ ≤ 2 * (1 / ((k : ℝ) + 1)) := by
            rw [div_le_iff₀ (by positivity)]
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            field_simp
            nlinarith
    have hlogn : Real.log n ≤ Real.log (2 + ‖z‖) := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]; exact hL0.le
      · apply Real.log_le_log (by exact_mod_cast hpos)
        have : z.re ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
        linarith
    have hsum : ‖∑ k ∈ Finset.range n, 1 / (z₀ + (k : ℂ))‖ ≤ 2 * (1 + Real.log (2 + ‖z‖)) := by
      calc ‖∑ k ∈ Finset.range n, 1 / (z₀ + (k : ℂ))‖
          ≤ ∑ k ∈ Finset.range n, ‖1 / (z₀ + (k : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range n, 2 * (1 / ((k : ℝ) + 1)) := Finset.sum_le_sum hterm
        _ = 2 * ((harmonic n : ℚ) : ℝ) := by
            rw [← Finset.mul_sum, Zeta23.DigammaSeries.harmonic_cast_eq]
        _ ≤ 2 * (1 + Real.log n) := by
            have := harmonic_le_one_add_log n
            linarith
        _ ≤ 2 * (1 + Real.log (2 + ‖z‖)) := by linarith
    calc ‖Complex.digamma z‖ = ‖Complex.digamma z₀ + ∑ k ∈ Finset.range n, 1 / (z₀ + (k : ℂ))‖ := by
          rw [hψ]
      _ ≤ ‖Complex.digamma z₀‖ + ‖∑ k ∈ Finset.range n, 1 / (z₀ + (k : ℂ))‖ := norm_add_le _ _
      _ ≤ M + 2 * (1 + Real.log (2 + ‖z‖)) := add_le_add (hM z₀ hz₀B) hsum
      _ ≤ 2 * Real.log (2 + ‖z‖) + (K₀ + M + 4) := by linarith

/-- ‖Γℝ′/Γℝ(w)‖ ≤ C log(2 + |w|) for Re w ≥ 1. -/
theorem norm_logDeriv_Gammaℝ_le_far : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 1 ≤ w.re →
    ‖logDeriv Complex.Gammaℝ w‖ ≤ C * Real.log (2 + ‖w‖) := by
  obtain ⟨C, hC, hψ⟩ := norm_digamma_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogπ : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  refine ⟨Real.log Real.pi / (2 * Real.log 2) + C / 2, by positivity, fun w hw => ?_⟩
  have hL : Real.log 2 ≤ Real.log (2 + ‖w‖) :=
    Real.log_le_log two_pos (by linarith [norm_nonneg w])
  rw [Zeta23.RvM.logDeriv_Gammaℝ (by linarith)]
  have h1 : ‖-(Real.log Real.pi : ℂ) / 2‖ = Real.log Real.pi / 2 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogπ,
      Complex.norm_ofNat]
  have h2 : ‖(1 / 2 : ℂ) * Complex.digamma (w / 2)‖ ≤ C / 2 * Real.log (2 + ‖w‖) := by
    rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hw2 : 1 / 2 ≤ (w / 2).re := by simp; linarith
    have h3 := hψ (w / 2) hw2
    have h4 : Real.log (2 + ‖w / 2‖) ≤ Real.log (2 + ‖w‖) := by
      apply Real.log_le_log (by positivity)
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_nonneg w]
    calc 1 / 2 * ‖Complex.digamma (w / 2)‖ ≤ 1 / 2 * (C * Real.log (2 + ‖w‖)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact h3.trans (mul_le_mul_of_nonneg_left h4 hC.le)
      _ = C / 2 * Real.log (2 + ‖w‖) := by ring
  calc ‖-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (w / 2)‖
      ≤ ‖-(Real.log Real.pi : ℂ) / 2‖ + ‖(1 / 2 : ℂ) * Complex.digamma (w / 2)‖ := norm_add_le _ _
    _ ≤ Real.log Real.pi / 2 + C / 2 * Real.log (2 + ‖w‖) := by rw [h1]; linarith
    _ = Real.log Real.pi / (2 * Real.log 2) * Real.log 2 + C / 2 * Real.log (2 + ‖w‖) := by
        field_simp
    _ ≤ Real.log Real.pi / (2 * Real.log 2) * Real.log (2 + ‖w‖) + C / 2 * Real.log (2 + ‖w‖) := by
        have : 0 ≤ Real.log Real.pi / (2 * Real.log 2) := by positivity
        nlinarith
    _ = (Real.log Real.pi / (2 * Real.log 2) + C / 2) * Real.log (2 + ‖w‖) := by ring

/-- ‖ζ′/ζ(w)‖ ≤ Σ Λ(n) n^{−3/2} for Re w ≥ 3/2. -/
theorem norm_logDeriv_zeta_le_far : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 3 / 2 ≤ w.re →
    ‖logDeriv riemannZeta w‖ ≤ M := by
  set a : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) with ha
  have hsum : Summable (fun n : ℕ => ‖LSeries.term a ((3 / 2 : ℝ) : ℂ) n‖) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((3 / 2 : ℝ) : ℂ))
      (by simp only [Complex.ofReal_re]; norm_num)
    exact summable_norm_iff.mpr h
  refine ⟨∑' n : ℕ, ‖LSeries.term a ((3 / 2 : ℝ) : ℂ) n‖, tsum_nonneg fun _ => norm_nonneg _,
    fun w hw => ?_⟩
  have hre1 : 1 < w.re := by linarith
  have h1 : logDeriv riemannZeta w = -LSeries a w := by
    have h2 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre1
    rw [logDeriv, Pi.div_apply, ha, h2]; ring
  have hle : ∀ n : ℕ, ‖LSeries.term a w n‖ ≤ ‖LSeries.term a ((3 / 2 : ℝ) : ℂ) n‖ := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · simp [h0, LSeries.term_zero]
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp only [hn.ne', ite_false, Complex.ofReal_re]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hw
  have hsum' : Summable (fun n : ℕ => ‖LSeries.term a w n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum
  rw [h1, norm_neg, LSeries]
  calc ‖∑' n, LSeries.term a w n‖ ≤ ∑' n, ‖LSeries.term a w n‖ := norm_tsum_le_tsum_norm hsum'
    _ ≤ ∑' n, ‖LSeries.term a ((3 / 2 : ℝ) : ℂ) n‖ := hsum'.tsum_le_tsum hle hsum


end ZeroFree
end XiPrime
end Zeta23

/-- Module export witness: `Zeta23.XiPrime.ZeroFree.norm_logDeriv_zeta_le_far` is well-typed in the ported environment. -/
example := @Zeta23.XiPrime.ZeroFree.norm_logDeriv_zeta_le_far
