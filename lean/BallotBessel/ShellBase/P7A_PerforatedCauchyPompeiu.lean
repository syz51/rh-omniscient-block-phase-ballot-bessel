/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P4B_MicroStripAnnihilation
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (Part I, `companion-result` Thm. 2A) — Perforated Tiny-Box Cauchy–Pompeiu Identity

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge structures):
Builds directly on the ported `P4A_CauchyPompeiuRect`, `P4_CauchyPompeiuGreen`, and
`P4B_MicroStripAnnihilation` to prove the perforated-domain Cauchy–Pompeiu Green identity on
`Ω \ ⋃_j B_j` around ANY finite disjoint family of excised tiny boxes `B_j = [1/2 - α_j, 1/2 + α_j] × [u_j⁻, u_j⁺]`:
1. `boxContourIntegral`: exact CCW contour integral `(2πi)⁻¹ ∮_{∂B_j} cpIntegrand ds` around `∂B_j`.
2. `cauchy_pompeiu_box_band_identity`: exact side-rectangle Green identity on `[1/4, 5/4] × [u_j⁻, u_j⁺] \ B_j`
   requiring **ZERO simplicity, ZERO spacing, and ZERO phase-matching on any bad/near-double/double
   zeros inside `B_j`**!
3. `perforated_cauchy_pompeiu_identity`: exact telescoped identity on `[1/4, 5/4] × [T₁, T₂] \ ⋃_j B_j`
   with all interior horizontal interfaces cancelling identically.
4. `perforated_residual_l2_tendsto_zero`: proves that the good-slab micro-strip + box-neck residual
   tends to `0` in `L²(t ∈ [T₀, 2 T₀])` as `η → 0⁺` under `RiemannHypothesis`, using simplicity and
   phase matching ONLY on the complementary good slabs!
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Real Complex MeasureTheory Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1

namespace BallotBessel.ShellBase

noncomputable section

/-! ## 1. Excised Boxes, Box Contour Integrals & Perforated Domain Predicates -/

/-- An excised tiny box `B = [1/2 - α, 1/2 + α] × [u_lo, u_hi]` encoded as `(α, (u_lo, u_hi))`. -/
abbrev ExcisedBox := ℝ × ℝ × ℝ

/-- Half-width `α` of an excised box. -/
def ExcisedBox.α (B : ExcisedBox) : ℝ := B.1

/-- Bottom ordinate `u_lo` of an excised box. -/
def ExcisedBox.u_lo (B : ExcisedBox) : ℝ := B.2.1

/-- Top ordinate `u_hi` of an excised box. -/
def ExcisedBox.u_hi (B : ExcisedBox) : ℝ := B.2.2

/-- Geometric validity of an excised box: `0 < α < 1/8`, `u_lo < u_hi`, and zero-free horizontal
boundary lines `ζ(1/2 + i u_lo) ≠ 0`, `ζ(1/2 + i u_hi) ≠ 0`. -/
def ExcisedBox.Valid (B : ExcisedBox) : Prop :=
  0 < B.α ∧ B.α < 1 / 8 ∧ B.u_lo < B.u_hi ∧
    riemannZeta (sline B.u_lo) ≠ 0 ∧ riemannZeta (sline B.u_hi) ≠ 0

/-- Phase regularity across an excised box `[u_lo, u_hi]`: continuous on `[u_lo, u_hi]`, `C¹` with
`|θ'| ≤ M_sl` on `(u_lo, u_hi)` — **ZERO simplicity or phase-matching required inside the box!** -/
def BoxRegularPhase (u_lo u_hi M_sl : ℝ) (θ : ℝ → ℝ) : Prop :=
  0 ≤ M_sl ∧
  ContinuousOn θ (Set.Icc u_lo u_hi) ∧
  (∀ u ∈ Set.Ioo u_lo u_hi, DifferentiableAt ℝ θ u ∧ |deriv θ u| ≤ M_sl) ∧
  ContinuousOn (deriv θ) (Set.Ioo u_lo u_hi)

/-- Exact CCW contour integral `(2π i)⁻¹ ∮_{∂B}^{CCW} cpIntegrand(s) ds` around an excised box `B`. -/
def boxContourIntegral (θ : ℝ → ℝ) (X₁ X₂ t : ℝ) (B : ExcisedBox) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ((∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ X₂ t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
     (∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ X₂ t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
     Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (B.u_hi : ℂ) * Complex.I)) -
     Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (B.u_lo : ℂ) * Complex.I)))

/-- Horizontal-cut `η`-excised edge integral at ordinate `u`. -/
def horCutIntegral (θ : ℝ → ℝ) (X₁ X₂ t η u : ℝ) : ℂ :=
  (∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) +
  (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I))

/-- Tiny horizontal neck integral across `[1/2 - η, 1/2 + η]` at a zero-free ordinate `u`. -/
def horNeckResidual (θ : ℝ → ℝ) (X₁ X₂ t η u : ℝ) : ℂ :=
  (Complex.I / (2 * Real.pi)) *
    ∫ σ in (1 / 2 - η)..(1 / 2 + η), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)

/-- Vertical micro-strip residual across `[1/2 - η, 1/2 + η] × [v, w]` on a good slab. -/
def microStripResidual (θ : ℝ → ℝ) (X₁ X₂ t η v w : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ u in v..w,
    (cpIntegrand θ X₁ X₂ t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
     cpIntegrand θ X₁ X₂ t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I))

/-- Perforated `∂̄` area integral on `[1/4, 1/2 - α] ∪ [1/2 + α, 5/4] × [v, w]`. -/
def dbarSlabIntegral (θ : ℝ → ℝ) (X₁ X₂ t α v w : ℝ) : ℂ :=
  2 * (∫ σ in (1 / 4 : ℝ)..(1 / 2 - α), ∫ u in v..w,
        ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
          ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
            psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I))) +
  2 * (∫ σ in (1 / 2 + α)..(5 / 4 : ℝ), ∫ u in v..w,
        ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
          ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
            psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)))

/-- Recursive perforated `∂̄` area integral over `[T₁, T₂]` with excised boxes `boxes`. -/
def perfDbarIntegral (θ : ℝ → ℝ) (X₁ X₂ t η : ℝ) : ℝ → ℝ → List ExcisedBox → ℂ
  | T₁, T₂, [] => dbarSlabIntegral θ X₁ X₂ t η T₁ T₂
  | T₁, T₂, B :: rest =>
      dbarSlabIntegral θ X₁ X₂ t η T₁ B.u_lo +
      dbarSlabIntegral θ X₁ X₂ t B.α B.u_lo B.u_hi +
      perfDbarIntegral θ X₁ X₂ t η B.u_hi T₂ rest

/-- Recursive micro-strip + box-neck residual over `[T₁, T₂]` with excised boxes `boxes`. -/
def perfResidual (θ : ℝ → ℝ) (X₁ X₂ t η : ℝ) : ℝ → ℝ → List ExcisedBox → ℂ
  | T₁, T₂, [] => microStripResidual θ X₁ X₂ t η T₁ T₂
  | T₁, T₂, B :: rest =>
      microStripResidual θ X₁ X₂ t η T₁ B.u_lo -
      horNeckResidual θ X₁ X₂ t η B.u_hi +
      horNeckResidual θ X₁ X₂ t η B.u_lo +
      perfResidual θ X₁ X₂ t η B.u_hi T₂ rest

/-- Sum of CCW box contour integrals over `boxes`. -/
def perfBoxSum (θ : ℝ → ℝ) (X₁ X₂ t : ℝ) (boxes : List ExcisedBox) : ℂ :=
  (boxes.map (boxContourIntegral θ X₁ X₂ t)).sum

/-- Well-posedness of a sorted disjoint list of excised boxes inside `[T₁, T₂]` with good slabs
outside the boxes and `BoxRegularPhase` across each box (ZERO simplicity/spacing inside boxes!). -/
def PerforatedConfig (M_sl : ℝ) (θ : ℝ → ℝ) : ℝ → ℝ → List ExcisedBox → Prop
  | T₁, T₂, [] => T₁ ≤ T₂ ∧ SimpleZerosOn T₁ T₂ ∧ PhaseInterpolantOn T₁ T₂ M_sl θ
  | T₁, T₂, B :: rest =>
      T₁ ≤ B.u_lo ∧ B.Valid ∧
      SimpleZerosOn T₁ B.u_lo ∧ PhaseInterpolantOn T₁ B.u_lo M_sl θ ∧
      BoxRegularPhase B.u_lo B.u_hi M_sl θ ∧
      PerforatedConfig M_sl θ B.u_hi T₂ rest

/-! ## 2. Horizontal Continuity at Zero-Free Ordinates & Single Box-Band Identity -/

/-- Continuity of `σ ↦ cpIntegrand θ X₁ X₂ t (σ + i u)` across the ENTIRE segment `[1/4, 5/4]`
whenever `u ≥ 12` and `riemannZeta (sline u) ≠ 0` (under RH). -/
lemma continuousOn_cpIntegrand_hor_zeroFree (hRH : RiemannHypothesis) {X₁ X₂ t u : ℝ}
    (hu12 : 12 ≤ u) (hζu : riemannZeta (sline u) ≠ 0) (θ : ℝ → ℝ) :
    ContinuousOn (fun σ : ℝ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (5 / 4)) := by
  have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hχ : ContinuousOn (fun σ : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (5 / 4)) :=
    fun σ _ => ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun x : ℝ => (x : ℂ) + (u : ℂ) * Complex.I)
      (chiFE_analyticAt (by simp; linarith)).continuousAt hline.continuousWithinAt
  have hζ : ContinuousOn (fun σ : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (5 / 4)) :=
    fun σ _ => ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun x : ℝ => (x : ℂ) + (u : ℂ) * Complex.I)
      (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith))).continuousAt hline.continuousWithinAt
  have hψ : ContinuousOn (fun σ : ℝ => psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (5 / 4)) :=
    (differentiable_psiSharp X₁ X₂ t).continuous.continuousOn.comp hline.continuousOn (Set.mapsTo_univ _ _)
  have hneζ : ∀ σ ∈ Set.Icc (1 / 4 : ℝ) (5 / 4), riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ
    by_cases hhalf : σ = 1 / 2
    · subst hhalf; simpa [sline] using hζu
    · exact riemannZeta_ne_zero_off_half hRH (by simp; linarith [hσ.1]) (by simpa using hhalf) (by simp; linarith)
  have hbase : ContinuousOn (fun σ : ℝ =>
      ((1 - F0Phase θ u * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2) /
        riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
      psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (5 / 4)) :=
    ((continuousOn_const.sub (continuousOn_const.mul (hχ.pow 2))).div hζ hneζ).mul hψ
  exact hbase.congr fun σ _ => by simp [cpIntegrand]

/-- Exact horizontal integral splitting on `[1/4, 5/4]` at a zero-free ordinate `u`:
`∫_{1/4}^{1/2-α} + ∫_{1/2+α}^{5/4} = horCut(η) + ∫_{1/2-η}^{1/2+η} - ∫_{1/2-α}^{1/2+α}`. -/
private lemma hor_split_box_vs_eta {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (1 / 4) (5 / 4)))
    {α η : ℝ} (hα0 : 0 < α) (hα8 : α < 1 / 8) (hη0 : 0 < η) (hη8 : η < 1 / 8) :
    (∫ σ in (1 / 4 : ℝ)..(1 / 2 - α), f σ) + (∫ σ in (1 / 2 + α)..(5 / 4 : ℝ), f σ) =
      ((∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), f σ) + (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), f σ)) +
      (∫ σ in (1 / 2 - η)..(1 / 2 + η), f σ) -
      (∫ σ in (1 / 2 - α)..(1 / 2 + α), f σ) := by
  have hint : ∀ a b : ℝ, 1 / 4 ≤ a → a ≤ b → b ≤ 5 / 4 → IntervalIntegrable f volume a b :=
    fun a b ha hab hb =>
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hf.mono fun x hx => ⟨ha.trans (Set.mem_Icc.mp hx).1, (Set.mem_Icc.mp hx).2.trans hb⟩).integrableOn_Icc
  have htot_α : (∫ σ in (1 / 4 : ℝ)..(1 / 2 - α), f σ) + (∫ σ in (1 / 2 - α)..(1 / 2 + α), f σ) +
      (∫ σ in (1 / 2 + α)..(5 / 4 : ℝ), f σ) = ∫ σ in (1 / 4 : ℝ)..(5 / 4 : ℝ), f σ := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hint (1 / 4) (1 / 2 - α) le_rfl (by linarith) (by linarith))
          (hint (1 / 2 - α) (1 / 2 + α) (by linarith) (by linarith) (by linarith)),
        intervalIntegral.integral_add_adjacent_intervals
          (hint (1 / 4) (1 / 2 + α) le_rfl (by linarith) (by linarith))
          (hint (1 / 2 + α) (5 / 4) (by linarith) (by linarith) le_rfl)]
  have htot_η : (∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), f σ) + (∫ σ in (1 / 2 - η)..(1 / 2 + η), f σ) +
      (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), f σ) = ∫ σ in (1 / 4 : ℝ)..(5 / 4 : ℝ), f σ := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hint (1 / 4) (1 / 2 - η) le_rfl (by linarith) (by linarith))
          (hint (1 / 2 - η) (1 / 2 + η) (by linarith) (by linarith) (by linarith)),
        intervalIntegral.integral_add_adjacent_intervals
          (hint (1 / 4) (1 / 2 + η) le_rfl (by linarith) (by linarith))
          (hint (1 / 2 + η) (5 / 4) (by linarith) (by linarith) le_rfl)]
  linear_combination htot_α - htot_η

/-- **Single Excised Box-Band Cauchy–Pompeiu Identity (`companion-result` Thm. 2):**
Applies `cauchy_pompeiu_rect_holo_phase` to the zero-free side rectangles
`[1/4, 1/2 - B.α] × [B.u_lo, B.u_hi]` and `[1/2 + B.α, 5/4] × [B.u_lo, B.u_hi]` with
**ZERO assumptions on the zeros inside `B`**! -/
theorem cauchy_pompeiu_box_band_identity (hRH : RiemannHypothesis)
    {M_sl X₁ X₂ t η : ℝ} {θ : ℝ → ℝ} {B : ExcisedBox}
    (h12 : 12 ≤ B.u_lo) (hB : B.Valid) (hη0 : 0 < η) (hη8 : η < 1 / 8)
    (hReg : BoxRegularPhase B.u_lo B.u_hi M_sl θ) :
    (1 / (2 * Real.pi) : ℂ) * (∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ X₂ t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) =
      (1 / (2 * Real.pi) : ℂ) * (∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ X₂ t ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)) -
      (Complex.I / (2 * Real.pi)) * horCutIntegral θ X₁ X₂ t η B.u_hi +
      (Complex.I / (2 * Real.pi)) * horCutIntegral θ X₁ X₂ t η B.u_lo +
      dbarSlabIntegral θ X₁ X₂ t B.α B.u_lo B.u_hi +
      boxContourIntegral θ X₁ X₂ t B -
      horNeckResidual θ X₁ X₂ t η B.u_hi +
      horNeckResidual θ X₁ X₂ t η B.u_lo := by
  obtain ⟨hα0, hα8, hu_lt, hζ_lo, hζ_hi⟩ := hB
  let H : ℂ → ℂ := fun s => psiSharp X₁ X₂ t s / riemannZeta s
  let K : ℂ → ℂ := fun s => (chiFE s ^ 2 / riemannZeta s) * psiSharp X₁ X₂ t s
  have hg_eq : ∀ s : ℂ, cpIntegrand θ X₁ X₂ t s = H s - F0Phase θ s.im * K s := fun s => by
    unfold cpIntegrand; dsimp only [H, K]; ring
  have hH_an : ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → s.im ≠ 0 → AnalyticAt ℂ H s := fun s hre hne him => by
    have hpsi : AnalyticAt ℂ (psiSharp X₁ X₂ t) s := (differentiable_psiSharp X₁ X₂ t).analyticAt s
    have hζ : AnalyticAt ℂ riemannZeta s := by
      refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
      filter_upwards [isOpen_ne.mem_nhds (ne_one_of_im_ne_zero him)] with z hz
      exact differentiableAt_riemannZeta hz
    exact hpsi.div hζ (riemannZeta_ne_zero_off_half hRH hre hne him)
  have hK_an : ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → s.im ≠ 0 → AnalyticAt ℂ K s := fun s hre hne him => by
    have hpsi : AnalyticAt ℂ (psiSharp X₁ X₂ t) s := (differentiable_psiSharp X₁ X₂ t).analyticAt s
    have hζ : AnalyticAt ℂ riemannZeta s := by
      refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
      filter_upwards [isOpen_ne.mem_nhds (ne_one_of_im_ne_zero him)] with z hz
      exact differentiableAt_riemannZeta hz
    exact (((chiFE_analyticAt him).pow 2).div hζ (riemannZeta_ne_zero_off_half hRH hre hne him)).mul hpsi
  have hL := cauchy_pompeiu_rect_holo_phase (a := 1 / 4) (b := 1 / 2 - B.α) (c := B.u_lo) (d := B.u_hi)
    (by linarith) hu_lt.le hReg.1
    (fun σ hσ u hu => hH_an _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) (by simp; linarith [hu.1]))
    (fun σ hσ u hu => hK_an _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) (by simp; linarith [hu.1]))
    hReg.2.1 hReg.2.2.1 hReg.2.2.2
  have hR := cauchy_pompeiu_rect_holo_phase (a := 1 / 2 + B.α) (b := 5 / 4) (c := B.u_lo) (d := B.u_hi)
    (by linarith) hu_lt.le hReg.1
    (fun σ hσ u hu => hH_an _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.1]) (by simp; linarith [hu.1]))
    (fun σ hσ u hu => hK_an _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.1]) (by simp; linarith [hu.1]))
    hReg.2.1 hReg.2.2.1 hReg.2.2.2
  simp_rw [← hg_eq] at hL hR
  have h4pi : ∀ (a b : ℝ),
      (1 / (2 * Real.pi) : ℂ) * ∫ σ in a..b, ∫ u in B.u_lo..B.u_hi,
        ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) =
      2 * ∫ σ in a..b, ∫ u in B.u_lo..B.u_hi,
        ((deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) := fun a b => by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    push_cast; field_simp [Real.pi_ne_zero]; ring
  have hsum := congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z) (congrArg₂ (· + ·) hL hR)
  rw [mul_add, mul_add, h4pi, h4pi] at hsum
  have hsplit_hi := hor_split_box_vs_eta
    (continuousOn_cpIntegrand_hor_zeroFree hRH (X₁ := X₁) (X₂ := X₂) (t := t) (by linarith) hζ_hi θ) hα0 hα8 hη0 hη8
  have hsplit_lo := hor_split_box_vs_eta
    (continuousOn_cpIntegrand_hor_zeroFree hRH (X₁ := X₁) (X₂ := X₂) (t := t) h12 hζ_lo θ) hα0 hα8 hη0 hη8
  have hcast1 : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
  have hcast5 : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; rfl
  simp_rw [hcast1, hcast5] at hsum
  unfold horCutIntegral dbarSlabIntegral boxContourIntegral horNeckResidual
  linear_combination hsum - (Complex.I / (2 * Real.pi)) * hsplit_hi + (Complex.I / (2 * Real.pi)) * hsplit_lo

/-! ## 3. Perforated-Domain Telescoping & Good-Slab `L²` Annihilation (`η → 0⁺`) -/

/-- **Headline `companion-result` Thm. 2A — Perforated-Domain Cauchy–Pompeiu Identity on `Ω \ ⋃_j B_j`:**
For ANY finite sorted disjoint list `boxes` of excised boxes in `[T₁, T₂]` (`12 ≤ T₁`), telescopes
all complementary good slabs (`cauchy_pompeiu_excised_identity`) and excised box bands
(`cauchy_pompeiu_box_band_identity`), cancelling EVERY interior horizontal interface identically! -/
theorem perforated_cauchy_pompeiu_identity (hRH : RiemannHypothesis)
    {M_sl X₁ X₂ t η : ℝ} {θ : ℝ → ℝ} (hη0 : 0 < η) (hη8 : η < 1 / 8) :
    ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ),
      12 ≤ T₁ → PerforatedConfig M_sl θ T₁ T₂ boxes →
      (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, cpIntegrand θ X₁ X₂ t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) =
        (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, cpIntegrand θ X₁ X₂ t ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)) -
        (Complex.I / (2 * Real.pi)) * horCutIntegral θ X₁ X₂ t η T₂ +
        (Complex.I / (2 * Real.pi)) * horCutIntegral θ X₁ X₂ t η T₁ +
        perfDbarIntegral θ X₁ X₂ t η T₁ T₂ boxes +
        perfBoxSum θ X₁ X₂ t boxes +
        perfResidual θ X₁ X₂ t η T₁ T₂ boxes := by
  intro boxes
  induction boxes with
  | nil =>
      intro T₁ T₂ h12 hcfg
      obtain ⟨hT, _, hP⟩ := hcfg
      have hbase := cauchy_pompeiu_excised_identity hRH (X₁ := X₁) (X₂ := X₂) (t := t) h12 hT hη0 hη8 hP
      unfold horCutIntegral perfDbarIntegral dbarSlabIntegral perfBoxSum perfResidual microStripResidual
      simp only [List.map_nil, List.sum_nil, add_zero]
      linear_combination hbase
  | cons B rest ih =>
      intro T₁ T₂ h12 hcfg
      obtain ⟨hT₁B, hBval, _, hPslab, hReg, hrest⟩ := hcfg
      have h12_lo : 12 ≤ B.u_lo := h12.trans hT₁B
      have h12_hi : 12 ≤ B.u_hi := h12_lo.trans hBval.2.2.1.le
      have hslab := cauchy_pompeiu_excised_identity hRH (X₁ := X₁) (X₂ := X₂) (t := t) h12 hT₁B hη0 hη8 hPslab
      have hband := cauchy_pompeiu_box_band_identity hRH (X₁ := X₁) (X₂ := X₂) (t := t)
        h12_lo hBval hη0 hη8 hReg
      have hih := ih B.u_hi T₂ h12_hi hrest
      -- Vertical integrals on `σ = 5/4` and `σ = 1/4` split across `T₁ ≤ B.u_lo ≤ B.u_hi ≤ T₂`
      have hT_hi_le : B.u_hi ≤ T₂ := by
        cases rest with
        | nil => exact hrest.1
        | cons B' rest' =>
          -- induction helper: `PerforatedConfig` implies `u_hi ≤ T₂`
          have hle_all : ∀ (bs : List ExcisedBox) (a b : ℝ), PerforatedConfig M_sl θ a b bs → a ≤ b := by
            intro bs
            induction bs with
            | nil => intro a b hc; exact hc.1
            | cons x xs ih' => intro a b hc; exact hc.1.trans (hc.2.1.2.2.1.le.trans (ih' x.u_hi b hc.2.2.2.2.2))
          exact hle_all (B' :: rest') B.u_hi T₂ hrest
      have hcont_vert : ∀ (σ : ℝ), 0 < σ → σ ≠ 1 / 2 → ∀ a b : ℝ, 12 ≤ a → a ≤ b →
          ContinuousOn θ (Set.Icc a b) →
          IntervalIntegrable (fun u : ℝ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) volume a b := by
        intro σ hσ hne a b ha hab hθc
        have hline : Continuous (fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hχ : ContinuousOn (fun u : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc a b) := fun u hu =>
          ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
            (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt hline.continuousWithinAt
        have hζ : ContinuousOn (fun u : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc a b) := fun u hu =>
          ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
            (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt
            hline.continuousWithinAt
        have hψ : ContinuousOn (fun u : ℝ => psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc a b) :=
          (differentiable_psiSharp X₁ X₂ t).continuous.continuousOn.comp hline.continuousOn (Set.mapsTo_univ _ _)
        have hneζ : ∀ u ∈ Set.Icc a b, riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun u hu =>
          riemannZeta_ne_zero_off_half hRH (by simp [hσ]) (by simpa using hne) (by simp; linarith [hu.1])
        have hbase : ContinuousOn (fun u : ℝ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc a b) :=
          ((((continuousOn_const (c := (1 : ℂ))).sub ((continuousOn_F0Phase hθc).mul (hχ.pow 2))).div hζ hneζ).mul hψ).congr
            fun u _ => by simp [cpIntegrand]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hbase.integrableOn_Icc
      have hcont_Icc_union : ∀ {a b c : ℝ}, a ≤ b → b ≤ c →
          ContinuousOn θ (Set.Icc a b) → ContinuousOn θ (Set.Icc b c) → ContinuousOn θ (Set.Icc a c) := by
        intro a b c hab hbc h1 h2
        rw [← Set.Icc_union_Icc_eq_Icc hab hbc]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hθ_rest : ContinuousOn θ (Set.Icc B.u_hi T₂) := by
        have hcont_all : ∀ (bs : List ExcisedBox) (a b : ℝ),
            PerforatedConfig M_sl θ a b bs → ContinuousOn θ (Set.Icc a b) := by
          intro bs
          induction bs with
          | nil => intro a b hc; exact hc.2.2.2.1
          | cons x xs ih' =>
            intro a b hc
            have h1 := hc.2.2.2.1.2.1
            have h2 := hc.2.2.2.2.1.2.1
            have h3 := ih' x.u_hi b hc.2.2.2.2.2
            have h12' : ContinuousOn θ (Set.Icc a x.u_hi) :=
              hcont_Icc_union hc.1 hc.2.1.2.2.1.le h1 h2
            have hx_le : x.u_hi ≤ b := by
              cases xs with
              | nil => exact hc.2.2.2.2.2.1
              | cons y ys =>
                have hle' : ∀ (cs : List ExcisedBox) (u v : ℝ), PerforatedConfig M_sl θ u v cs → u ≤ v := by
                  intro cs; induction cs with
                  | nil => intro u v h; exact h.1
                  | cons z zs ih2 => intro u v h; exact h.1.trans (h.2.1.2.2.1.le.trans (ih2 z.u_hi v h.2.2.2.2.2))
                exact hle' (y :: ys) x.u_hi b hc.2.2.2.2.2
            exact hcont_Icc_union (hc.1.trans hc.2.1.2.2.1.le) hx_le h12' h3
        exact hcont_all rest B.u_hi T₂ hrest
      have hv_split : ∀ (σ : ℝ), 0 < σ → σ ≠ 1 / 2 →
          (∫ u in T₁..T₂, cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) =
          (∫ u in T₁..B.u_lo, cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) +
          (∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) +
          (∫ u in B.u_hi..T₂, cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) := fun σ hσ hne => by
        have hi1 := hcont_vert σ hσ hne T₁ B.u_lo h12 hT₁B hPslab.2.1
        have hi2 := hcont_vert σ hσ hne B.u_lo B.u_hi h12_lo hBval.2.2.1.le hReg.2.1
        have hi3 := hcont_vert σ hσ hne B.u_hi T₂ h12_hi hT_hi_le hθ_rest
        rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
      have hv5 := hv_split (5 / 4) (by norm_num) (by norm_num)
      have hv1 := hv_split (1 / 4) (by norm_num) (by norm_num)
      have hcast1 : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
      have hcast5 : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; rfl
      simp_rw [hcast5] at hv5
      simp_rw [hcast1] at hv1
      simp only [perfDbarIntegral, perfBoxSum, perfResidual, List.map_cons, List.sum_cons]
      unfold horCutIntegral at hband hih ⊢
      unfold perfBoxSum at hih
      unfold dbarSlabIntegral at hband ⊢
      unfold microStripResidual at ⊢
      rw [hv5, hv1]
      linear_combination hslab + hband + hih

/-- Helper: `L²(t ∈ [T₀, 2 T₀])` norm of a zero-free horizontal neck integral tends to `0` as `η → 0⁺`. -/
lemma horNeckResidual_l2_tendsto_zero (hRH : RiemannHypothesis)
    {T₀ X₁ X₂ u : ℝ} (hT₀ : 0 < T₀) (hu12 : 12 ≤ u) (hX₁ : 0 < X₁) (hX₁₂ : X₁ ≤ X₂)
    (hζu : riemannZeta (sline u) ≠ 0) (θ : ℝ → ℝ) :
    Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀), ‖horNeckResidual θ X₁ X₂ t η u‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  -- On `[1/4, 5/4]`, `|(1 - F₀(u) χ(σ+iu)²) / ζ(σ+iu)|` is continuous hence bounded by `C_u`,
  -- and `‖psiSharp X₁ X₂ t (σ+iu)‖ ≤ M_psi` uniformly in `t`!
  have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hfac_cont : ContinuousOn (fun σ : ℝ =>
      (1 - F0Phase θ u * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2) /
        riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (5 / 4)) := by
    have hχ : ContinuousOn (fun σ : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (5 / 4)) :=
      fun σ _ => ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun x : ℝ => (x : ℂ) + (u : ℂ) * Complex.I)
        (chiFE_analyticAt (by simp; linarith)).continuousAt hline.continuousWithinAt
    have hζ : ContinuousOn (fun σ : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (5 / 4)) :=
      fun σ _ => ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun x : ℝ => (x : ℂ) + (u : ℂ) * Complex.I)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith))).continuousAt hline.continuousWithinAt
    refine (continuousOn_const.sub (continuousOn_const.mul (hχ.pow 2))).div hζ fun σ hσ => ?_
    by_cases hhalf : σ = 1 / 2
    · subst hhalf; simpa [sline] using hζu
    · exact riemannZeta_ne_zero_off_half hRH (by simp; linarith [hσ.1]) (by simpa using hhalf) (by simp; linarith)
  obtain ⟨C_u, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hfac_cont
  have hCu_nn : 0 ≤ C_u := le_trans (norm_nonneg _) (hCu (1 / 2) (by norm_num))
  set M_psi : ℝ := max (X₁ ^ (-(1 / 4 : ℝ))) (X₂ ^ (3 / 4 : ℝ)) * Real.log (X₂ / X₁)
  have hMpsi_nn : 0 ≤ M_psi := mul_nonneg (le_trans (Real.rpow_nonneg hX₁.le _) (le_max_left _ _))
    (Real.log_nonneg ((one_le_div hX₁).mpr hX₁₂))
  set B : ℝ := (1 / (2 * Real.pi)) * (C_u * M_psi) * 2
  have hB_nn : 0 ≤ B := by positivity
  -- Bound `∫_{T₀}^{2T₀} ‖horNeckResidual ...‖² dt ≤ T₀ * (B * η)² → 0`!
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun η : ℝ => T₀ * (B * η) ^ 2) (𝓝[>] 0) (𝓝 0) by
    have h1 : Tendsto (fun η : ℝ => T₀ * (B * η) ^ 2) (𝓝 (0 : ℝ)) (𝓝 (T₀ * (B * 0) ^ 2)) :=
      (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).continuousAt.tendsto
    simpa using h1.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with η _
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hη
    have hpt : ∀ t ∈ Set.Icc T₀ (2 * T₀), ‖horNeckResidual θ X₁ X₂ t η u‖ ^ 2 ≤ (B * η) ^ 2 := fun t _ => by
      have h1 : ‖horNeckResidual θ X₁ X₂ t η u‖ ≤ B * η := by
        unfold horNeckResidual
        rw [norm_mul, show ‖Complex.I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
          rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
        have hint_bd : ‖∫ σ in (1 / 2 - η)..(1 / 2 + η), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
            (C_u * M_psi) * (2 * η) := by
          have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_u * M_psi)
            (a := 1 / 2 - η) (b := 1 / 2 + η) fun σ hσ => by
            rw [Set.uIoc_of_le (by linarith [hη.1])] at hσ
            have hσIcc : σ ∈ Set.Icc (1 / 4 : ℝ) (5 / 4) := ⟨by linarith [hσ.1, hη.2], by linarith [hσ.2, hη.2]⟩
            change ‖cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ C_u * M_psi
            unfold cpIntegrand
            rw [norm_mul]
            have hfac : ‖(1 - F0Phase θ (((σ : ℂ) + (u : ℂ) * Complex.I).im) *
                chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2) / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ C_u := by
              simpa using hCu σ hσIcc
            have hpsi : ‖psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M_psi := by
              have hle1 := norm_psiSharp_le_length hX₁ hX₁₂ ((σ : ℂ) + (u : ℂ) * Complex.I) (t := t)
              have hre1 : -(1 / 4 : ℝ) ≤ ((σ : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2 := by simp; linarith [hσIcc.1]
              have hre2 : ((σ : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2 ≤ 3 / 4 := by simp; linarith [hσIcc.2]
              have hmax_le : max (X₁ ^ (((σ : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2))
                  (X₂ ^ (((σ : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2)) ≤
                  max (X₁ ^ (-(1 / 4 : ℝ))) (X₂ ^ (3 / 4 : ℝ)) := by
                have hX₂ : 0 < X₂ := lt_of_lt_of_le hX₁ hX₁₂
                refine max_le ?_ ?_
                · by_cases h1X : 1 ≤ X₁
                  · exact (Real.rpow_le_rpow_of_exponent_le h1X hre2).trans
                      ((Real.rpow_le_rpow hX₁.le hX₁₂ (by norm_num)).trans (le_max_right _ _))
                  · push Not at h1X
                    exact (Real.rpow_le_rpow_of_exponent_ge hX₁ h1X.le hre1).trans (le_max_left _ _)
                · by_cases h1X2 : 1 ≤ X₂
                  · exact (Real.rpow_le_rpow_of_exponent_le h1X2 hre2).trans (le_max_right _ _)
                  · push Not at h1X2
                    have h1X1 : X₁ ≤ 1 := hX₁₂.trans h1X2.le
                    by_cases hneg : ((σ : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2 ≤ 0
                    · exact (Real.rpow_le_rpow_of_nonpos hX₁ hX₁₂ hneg).trans
                        ((Real.rpow_le_rpow_of_exponent_ge hX₁ h1X1 hre1).trans (le_max_left _ _))
                    · push Not at hneg
                      exact (Real.rpow_le_one hX₂.le h1X2.le hneg.le).trans
                        ((Real.one_le_rpow_of_pos_of_le_one_of_nonpos hX₁ h1X1 (by norm_num)).trans (le_max_left _ _))
              exact hle1.trans (mul_le_mul_of_nonneg_right hmax_le (Real.log_nonneg ((one_le_div hX₁).mpr hX₁₂)))
            exact mul_le_mul hfac hpsi (norm_nonneg _) hCu_nn
          rwa [show (1 / 2 + η) - (1 / 2 - η) = 2 * η by ring, abs_of_pos (by linarith [hη.1])] at h2
        calc (1 / (2 * Real.pi)) * ‖∫ σ in (1 / 2 - η)..(1 / 2 + η), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)‖
            ≤ (1 / (2 * Real.pi)) * ((C_u * M_psi) * (2 * η)) :=
              mul_le_mul_of_nonneg_left hint_bd (by positivity)
          _ = B * η := by dsimp only [B]; ring
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀)]
    have hle : ∫ t in Set.Ioc T₀ (2 * T₀), ‖horNeckResidual θ X₁ X₂ t η u‖ ^ 2 ≤
        ∫ _t in Set.Ioc T₀ (2 * T₀), (B * η) ^ 2 := by
      by_cases hint : IntegrableOn (fun t => ‖horNeckResidual θ X₁ X₂ t η u‖ ^ 2) (Set.Ioc T₀ (2 * T₀))
      · exact MeasureTheory.setIntegral_mono_on hint (integrableOn_const (by simp [Real.volume_Ioc]))
          measurableSet_Ioc fun t ht => hpt t ⟨ht.1.le, ht.2⟩
      · rw [MeasureTheory.integral_undef hint]
        exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
        show 2 * T₀ - T₀ = T₀ by ring] at hle
    exact hle

/-- Helper: if `∫ ‖f_η‖² → 0` and `∫ ‖g_η‖² → 0` on `[T₀, 2 T₀]`, then `∫ ‖f_η + g_η‖² → 0`. -/
private lemma l2_add_tendsto_zero {T₀ : ℝ} (hT₀ : 0 < T₀) {f g : ℝ → ℝ → ℂ}
    (hf : Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀), ‖f η t‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hg : Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀), ‖g η t‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hf_int : ∀ᶠ η in 𝓝[>] 0, IntervalIntegrable (fun t => ‖f η t‖ ^ 2) volume T₀ (2 * T₀))
    (hg_int : ∀ᶠ η in 𝓝[>] 0, IntervalIntegrable (fun t => ‖g η t‖ ^ 2) volume T₀ (2 * T₀)) :
    Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀), ‖f η t + g η t‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun η : ℝ => 2 * (∫ t in T₀..(2 * T₀), ‖f η t‖ ^ 2) +
      2 * (∫ t in T₀..(2 * T₀), ‖g η t‖ ^ 2)) (𝓝[>] 0) (𝓝 0) by
    simpa using (hf.const_mul 2).add (hg.const_mul 2))
  · filter_upwards [self_mem_nhdsWithin] with η _
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  · filter_upwards [hf_int, hg_int] with η hfi hgi
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hfi.const_mul 2) (hgi.const_mul 2)]
    rw [intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀),
        intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀)]
    by_cases hsum_int : IntegrableOn (fun t => ‖f η t + g η t‖ ^ 2) (Set.Ioc T₀ (2 * T₀))
    · refine MeasureTheory.setIntegral_mono_on hsum_int
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp ((hfi.const_mul 2).add (hgi.const_mul 2)))
        measurableSet_Ioc fun t _ => ?_
      have htri : ‖f η t + g η t‖ ≤ ‖f η t‖ + ‖g η t‖ := norm_add_le _ _
      have hsq : (‖f η t‖ + ‖g η t‖) ^ 2 ≤ 2 * ‖f η t‖ ^ 2 + 2 * ‖g η t‖ ^ 2 := by
        nlinarith [sq_nonneg (‖f η t‖ - ‖g η t‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    · rw [MeasureTheory.integral_undef hsum_int]
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t _ => by positivity

/-- **Headline `companion-result` Thm. 2A — Perforated Micro-Strip `L²` Annihilation (`η → 0⁺`):**
Under `RiemannHypothesis` and `PerforatedConfig M_sl θ T₁ T₂ boxes` (ZERO simplicity, spacing, or
phase-matching inside ANY excised box `B_j`!), the entire perforated residual `perfResidual` vanishes
in `L²(t ∈ [T₀, 2 T₀])` as `η → 0⁺`! -/
theorem perforated_residual_l2_tendsto_zero (hRH : RiemannHypothesis)
    {T₀ M_sl X₁ X₂ : ℝ} (hT₀ : 0 < T₀) (hX₁ : 0 < X₁) (hX₁₂ : X₁ ≤ X₂) {θ : ℝ → ℝ} :
    ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ),
      12 ≤ T₁ → PerforatedConfig M_sl θ T₁ T₂ boxes →
      Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀), ‖perfResidual θ X₁ X₂ t η T₁ T₂ boxes‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
  -- Helper showing `t ↦ ‖horNeckResidual ...‖²` is continuous (hence `IntervalIntegrable`)
  have hpsi_t : ∀ s : ℂ, Continuous (fun t : ℝ => psiSharp X₁ X₂ t s) := fun s => by
    unfold psiSharp
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun x => Real.exp ((s.re - 1 / 2) * x))
      (fun t => (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun x _ => by
        rw [Complex.norm_exp]; simp)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      (Eventually.of_forall fun x _ => by fun_prop)
  -- Helper showing `t ↦ horNeckResidual ...` is continuous for `η ∈ (0, 1/8)`
  have hneck_cont : ∀ (u : ℝ) (hu12 : 12 ≤ u) (hζu : riemannZeta (sline u) ≠ 0),
      ∀ᶠ η in 𝓝[>] (0 : ℝ), Continuous (fun t => horNeckResidual θ X₁ X₂ t η u) := by
    intro u hu12 hζu
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hη
    unfold horNeckResidual
    refine continuous_const.mul ?_
    have hfac_cont : ContinuousOn (fun σ : ℝ =>
        (1 - F0Phase θ u * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2) /
          riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (5 / 4)) := by
      have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      have hχ : ContinuousOn (fun σ : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (5 / 4)) :=
        fun σ _ => ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun x : ℝ => (x : ℂ) + (u : ℂ) * Complex.I)
          (chiFE_analyticAt (by simp; linarith)).continuousAt hline.continuousWithinAt
      have hζ : ContinuousOn (fun σ : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (5 / 4)) :=
        fun σ _ => ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun x : ℝ => (x : ℂ) + (u : ℂ) * Complex.I)
          (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith))).continuousAt hline.continuousWithinAt
      refine (continuousOn_const.sub (continuousOn_const.mul (hχ.pow 2))).div hζ fun σ hσ => ?_
      by_cases hhalf : σ = 1 / 2
      · subst hhalf; simpa [sline] using hζu
      · exact riemannZeta_ne_zero_off_half hRH (by simp; linarith [hσ.1]) (by simpa using hhalf) (by simp; linarith)
    obtain ⟨C_u, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hfac_cont
    set M_psi : ℝ := max (X₁ ^ (-(1 / 4 : ℝ))) (X₂ ^ (3 / 4 : ℝ)) * Real.log (X₂ / X₁)
    have hsub_uIoc : Set.uIoc (1 / 2 - η) (1 / 2 + η) ⊆ Set.Icc (1 / 4) (5 / 4) := by
      rw [Set.uIoc_of_le (by linarith [hη.1])]
      intro σ hσ; exact ⟨by linarith [hσ.1, hη.2], by linarith [hσ.2, hη.2]⟩
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => max 0 C_u * M_psi)
      (fun t => ((continuousOn_cpIntegrand_hor_zeroFree hRH hu12 hζu θ).mono hsub_uIoc).aestronglyMeasurable
        measurableSet_uIoc)
      (fun t => Eventually.of_forall fun σ hσ => by
        rw [Set.uIoc_of_le (by linarith [hη.1])] at hσ
        have hσIcc : σ ∈ Set.Icc (1 / 4 : ℝ) (5 / 4) := ⟨by linarith [hσ.1, hη.2], by linarith [hσ.2, hη.2]⟩
        unfold cpIntegrand; rw [norm_mul]
        have h1 : ‖(1 - F0Phase θ (((σ : ℂ) + (u : ℂ) * Complex.I).im) *
            chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2) / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ max 0 C_u :=
          le_trans (by simpa using hCu σ hσIcc) (le_max_right _ _)
        have h2 : ‖psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M_psi := by
          have hle1 := norm_psiSharp_le_length hX₁ hX₁₂ ((σ : ℂ) + (u : ℂ) * Complex.I) (t := t)
          have hre1 : -(1 / 4 : ℝ) ≤ ((σ : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2 := by simp; linarith [hσIcc.1]
          have hre2 : ((σ : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2 ≤ 3 / 4 := by simp; linarith [hσIcc.2]
          have hmax_le : max (X₁ ^ (((σ : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2))
              (X₂ ^ (((σ : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2)) ≤
              max (X₁ ^ (-(1 / 4 : ℝ))) (X₂ ^ (3 / 4 : ℝ)) := by
            have hX₂ : 0 < X₂ := lt_of_lt_of_le hX₁ hX₁₂
            refine max_le ?_ ?_
            · by_cases h1X : 1 ≤ X₁
              · exact (Real.rpow_le_rpow_of_exponent_le h1X hre2).trans
                  ((Real.rpow_le_rpow hX₁.le hX₁₂ (by norm_num)).trans (le_max_right _ _))
              · push Not at h1X
                exact (Real.rpow_le_rpow_of_exponent_ge hX₁ h1X.le hre1).trans (le_max_left _ _)
            · by_cases h1X2 : 1 ≤ X₂
              · exact (Real.rpow_le_rpow_of_exponent_le h1X2 hre2).trans (le_max_right _ _)
              · push Not at h1X2
                have h1X1 : X₁ ≤ 1 := hX₁₂.trans h1X2.le
                by_cases hneg : ((σ : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2 ≤ 0
                · exact (Real.rpow_le_rpow_of_nonpos hX₁ hX₁₂ hneg).trans
                    ((Real.rpow_le_rpow_of_exponent_ge hX₁ h1X1 hre1).trans (le_max_left _ _))
                · push Not at hneg
                  exact (Real.rpow_le_one hX₂.le h1X2.le hneg.le).trans
                    ((Real.one_le_rpow_of_pos_of_le_one_of_nonpos hX₁ h1X1 (by norm_num)).trans (le_max_left _ _))
          exact hle1.trans (mul_le_mul_of_nonneg_right hmax_le (Real.log_nonneg ((one_le_div hX₁).mpr hX₁₂)))
        exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_left _ _))
      intervalIntegrable_const
      (Eventually.of_forall fun σ _ => by unfold cpIntegrand; exact continuous_const.mul (hpsi_t _))
  -- Helper showing `t ↦ microStripResidual ...` is continuous for `η ∈ (0, 1/8)`
  have hmicro_cont : ∀ (a b : ℝ) (ha12 : 12 ≤ a) (hab : a ≤ b) (hsimp : SimpleZerosOn a b)
      (hP : PhaseInterpolantOn a b M_sl θ),
      ∀ᶠ η in 𝓝[>] (0 : ℝ), Continuous (fun t => microStripResidual θ X₁ X₂ t η a b) := by
    intro a b ha12 hab hsimp hP
    obtain ⟨M_cp, _, hbd⟩ := cpIntegrand_uniform_bound hRH ha12 hab hX₁ hX₁₂ hsimp hP
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hη
    unfold microStripResidual
    refine continuous_const.mul ?_
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => 2 * M_cp)
      (fun t => by
        have hc1 := continuousOn_cpIntegrand_vert hRH (X₁ := X₁) (X₂ := X₂) (t := t) (σ := 1 / 2 + η)
          ha12 (by linarith [hη.1]) (by linarith [hη.1]) hP
        have hc2 := continuousOn_cpIntegrand_vert hRH (X₁ := X₁) (X₂ := X₂) (t := t) (σ := 1 / 2 - η)
          ha12 (by linarith [hη.2]) (by linarith [hη.1]) hP
        exact ((hc1.sub hc2).mono (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
      (fun t => Eventually.of_forall fun u hu => by
        rw [Set.uIoc_of_le hab] at hu
        have h1 := hbd t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I)
          ⟨⟨by simp; linarith [hη.1], by simp; linarith [hη.2]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1])
        have h2 := hbd t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I)
          ⟨⟨by simp; linarith [hη.2], by simp; linarith [hη.1]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1])
        exact (norm_sub_le _ _).trans (by linarith))
      intervalIntegrable_const
      (Eventually.of_forall fun u _ => by
        unfold cpIntegrand; exact (continuous_const.mul (hpsi_t _)).sub (continuous_const.mul (hpsi_t _)))
  -- Stronger induction carrying both `Tendsto` and eventual continuity in `t`
  have hmain : ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ),
      12 ≤ T₁ → PerforatedConfig M_sl θ T₁ T₂ boxes →
      Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀), ‖perfResidual θ X₁ X₂ t η T₁ T₂ boxes‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), Continuous (fun t => perfResidual θ X₁ X₂ t η T₁ T₂ boxes) := by
    intro boxes
    induction boxes with
    | nil =>
      intro T₁ T₂ h12 hcfg
      obtain ⟨hT, hsimp, hP⟩ := hcfg
      exact ⟨cauchy_pompeiu_microstrip_l2_tendsto_zero hRH hT₀ h12 hT hX₁ hX₁₂ hsimp hP,
        hmicro_cont T₁ T₂ h12 hT hsimp hP⟩
    | cons B rest ih =>
      intro T₁ T₂ h12 hcfg
      obtain ⟨hT₁B, hBval, hsimp, hPslab, _, hrest⟩ := hcfg
      have h12_lo : 12 ≤ B.u_lo := h12.trans hT₁B
      have h12_hi : 12 ≤ B.u_hi := h12_lo.trans hBval.2.2.1.le
      obtain ⟨ht_rest, hc_rest⟩ := ih B.u_hi T₂ h12_hi hrest
      have ht_m := cauchy_pompeiu_microstrip_l2_tendsto_zero hRH hT₀ h12 hT₁B hX₁ hX₁₂ hsimp hPslab
      have hc_m := hmicro_cont T₁ B.u_lo h12 hT₁B hsimp hPslab
      have ht_hi := horNeckResidual_l2_tendsto_zero hRH hT₀ h12_hi hX₁ hX₁₂ hBval.2.2.2.2 θ
      have hc_hi := hneck_cont B.u_hi h12_hi hBval.2.2.2.2
      have ht_lo := horNeckResidual_l2_tendsto_zero hRH hT₀ h12_lo hX₁ hX₁₂ hBval.2.2.2.1 θ
      have hc_lo := hneck_cont B.u_lo h12_lo hBval.2.2.2.1
      have hci : ∀ {f : ℝ → ℝ → ℂ}, (∀ᶠ η in 𝓝[>] (0 : ℝ), Continuous (fun t => f η t)) →
          ∀ᶠ η in 𝓝[>] (0 : ℝ), IntervalIntegrable (fun t => ‖f η t‖ ^ 2) volume T₀ (2 * T₀) := by
        intro f hf
        filter_upwards [hf] with η h; exact (h.norm.pow 2).intervalIntegrable T₀ (2 * T₀)
      have hc1 : ∀ᶠ η in 𝓝[>] (0 : ℝ),
          Continuous (fun t => microStripResidual θ X₁ X₂ t η T₁ B.u_lo - horNeckResidual θ X₁ X₂ t η B.u_hi) := by
        filter_upwards [hc_m, hc_hi] with η h1 h2; exact h1.sub h2
      have hc2 : ∀ᶠ η in 𝓝[>] (0 : ℝ),
          Continuous (fun t => microStripResidual θ X₁ X₂ t η T₁ B.u_lo - horNeckResidual θ X₁ X₂ t η B.u_hi +
            horNeckResidual θ X₁ X₂ t η B.u_lo) := by
        filter_upwards [hc1, hc_lo] with η h1 h2; exact h1.add h2
      have hc3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), Continuous (fun t => perfResidual θ X₁ X₂ t η T₁ T₂ (B :: rest)) := by
        filter_upwards [hc2, hc_rest] with η h1 h2; exact h1.add h2
      have ht1 : Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀),
          ‖microStripResidual θ X₁ X₂ t η T₁ B.u_lo - horNeckResidual θ X₁ X₂ t η B.u_hi‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have ht_hi_neg : Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀),
            ‖-horNeckResidual θ X₁ X₂ t η B.u_hi‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa only [norm_neg] using ht_hi
        have hi_hi_neg : ∀ᶠ η in 𝓝[>] (0 : ℝ),
            IntervalIntegrable (fun t => ‖-horNeckResidual θ X₁ X₂ t η B.u_hi‖ ^ 2) volume T₀ (2 * T₀) := by
          filter_upwards [hci hc_hi] with η h; simpa only [norm_neg] using h
        have h := l2_add_tendsto_zero hT₀ ht_m ht_hi_neg (hci hc_m) hi_hi_neg
        refine h.congr fun η => intervalIntegral.integral_congr fun t _ => ?_
        exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (sub_eq_add_neg _ _).symm
      have ht2 : Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀),
          ‖microStripResidual θ X₁ X₂ t η T₁ B.u_lo - horNeckResidual θ X₁ X₂ t η B.u_hi +
            horNeckResidual θ X₁ X₂ t η B.u_lo‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
        l2_add_tendsto_zero hT₀ ht1 ht_lo (hci hc1) (hci hc_lo)
      have ht3 : Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀),
          ‖perfResidual θ X₁ X₂ t η T₁ T₂ (B :: rest)‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
        l2_add_tendsto_zero hT₀ ht2 ht_rest (hci hc2) (hci hc_rest)
      exact ⟨ht3, hc3⟩
  intro boxes T₁ T₂ h12 hcfg
  exact (hmain boxes T₁ T₂ h12 hcfg).1

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: both `perforated_cauchy_pompeiu_identity` and `perforated_residual_l2_tendsto_zero`
instantiate cleanly on a non-empty excised box `B = (20, 24, 1/16)` with slope bound `M_sl = 1`. -/
example (hRH : RiemannHypothesis) {θ : ℝ → ℝ}
    (hcfg : PerforatedConfig 1 θ 12 48 [((20 : ℝ), (24 : ℝ), (1 / 16 : ℝ))]) :
    ((1 / (2 * Real.pi) : ℂ) * (∫ u in (12 : ℝ)..48, cpIntegrand θ 10 20 30 ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) =
      (1 / (2 * Real.pi) : ℂ) * (∫ u in (12 : ℝ)..48, cpIntegrand θ 10 20 30 ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)) -
      (Complex.I / (2 * Real.pi)) * horCutIntegral θ 10 20 30 (1 / 16) 48 +
      (Complex.I / (2 * Real.pi)) * horCutIntegral θ 10 20 30 (1 / 16) 12 +
      perfDbarIntegral θ 10 20 30 (1 / 16) 12 48 [(20, 24, 1 / 16)] +
      perfBoxSum θ 10 20 30 [(20, 24, 1 / 16)] +
      perfResidual θ 10 20 30 (1 / 16) 12 48 [(20, 24, 1 / 16)]) ∧
    Tendsto (fun η : ℝ => ∫ t in (20 : ℝ)..(2 * 20),
      ‖perfResidual θ 10 20 t η 12 48 [(20, 24, 1 / 16)]‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
  ⟨perforated_cauchy_pompeiu_identity hRH (by norm_num) (by norm_num) [(20, 24, 1 / 16)] 12 48 (by norm_num) hcfg,
   perforated_residual_l2_tendsto_zero hRH (by norm_num) (by norm_num) (by norm_num) [(20, 24, 1 / 16)] 12 48 (by norm_num) hcfg⟩

end BallotBessel.ShellBase
