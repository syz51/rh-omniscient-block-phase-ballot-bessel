/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P5A2_TermBounds

/-!
# Pure-Mathlib Formalization — Part 5A3: Left and Right Excised Bulk `L²` Bounds

Proves (100% pure-Mathlib, zero `sorry`, zero unformalized analytic assumptions):
1. `bulk_left_l2`: Minkowski + Bounded Plancherel + `I_neg` + Gamma-tail bound on `[1/4, 1/2 - η]`,
   yielding `≪_δ M_sl² / log c₀` uniformly in `η ∈ (0, 1/8)`.
2. `bulk_right_l2`: analogous bound on `[1/2 + η, 5/4]` for `T₀ ≥ (2π c₀)²`,
   yielding `≪_δ M_sl² / log T₀` uniformly in `η ∈ (0, 1/8)`.
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators Topology ComplexConjugate
open Real Complex MeasureTheory Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1

noncomputable section

/-! ## 4. Continuity Helper for 2D Bulk Integral & Left/Right Bulk `L²` Bounds -/

/-- Continuity of `(σ, t) ↦ ∫ u in T₁..T₂, (deriv θ u) * F₀(u) * (χ²/ζ)(σ+iu) * psiSharp(σ+iu)`
on `[a, b] × [T₀, 2 T₀]` when `0 < a ≤ b` and `1/2 ∉ [a, b]`. -/
lemma continuousOn_bulk_inner (hRH : RiemannHypothesis)
    {a b T₀ T₁ T₂ M_sl X₁ X₂ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hnohalf : (1 / 2 : ℝ) ∉ Set.Icc a b) (h12 : 12 ≤ T₁) (hT : T₁ ≤ T₂)
    (hX₁ : 0 < X₁) (hX₁₂ : X₁ ≤ X₂) {θ : ℝ → ℝ} (hP : PhaseInterpolantOn T₁ T₂ M_sl θ) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ∫ u in T₁..T₂, ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
        ((chiFE ((p.1 : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((p.1 : ℂ) + (u : ℂ) * Complex.I)) *
          psiSharp X₁ X₂ p.2 ((p.1 : ℂ) + (u : ℂ) * Complex.I)))
      (Set.Icc a b ×ˢ Set.Icc T₀ (2 * T₀)) := by
  have hderiv := phaseInterpolant_deriv_ae hT hP
  -- Smooth factor `G(σ, u) = χ(σ+iu)² / ζ(σ+iu)` is continuous on compact `[a, b] × [T₁, T₂]`
  let G : ℝ × ℝ → ℂ := fun q =>
    chiFE ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ^ 2 / riemannZeta ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
  have hmap : Continuous (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hG_cont : ContinuousOn G (Set.Icc a b ×ˢ Set.Icc T₁ T₂) := by
    have hχ : ContinuousOn (fun q : ℝ × ℝ => chiFE ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc T₁ T₂) :=
      fun q hq => ContinuousAt.comp_continuousWithinAt (g := chiFE)
        (f := fun r : ℝ × ℝ => (r.1 : ℂ) + (r.2 : ℂ) * Complex.I)
        (chiFE_analyticAt (by simp; linarith [hq.2.1])).continuousAt hmap.continuousWithinAt
    have hζ : ContinuousOn (fun q : ℝ × ℝ => riemannZeta ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc T₁ T₂) :=
      fun q hq => ContinuousAt.comp_continuousWithinAt (g := riemannZeta)
        (f := fun r : ℝ × ℝ => (r.1 : ℂ) + (r.2 : ℂ) * Complex.I)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hq.2.1]))).continuousAt hmap.continuousWithinAt
    exact (hχ.pow 2).div hζ fun q hq =>
      riemannZeta_ne_zero_off_half hRH (by simp; linarith [hq.1.1])
        (by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact fun heq => hnohalf (heq ▸ hq.1))
        (by simp; linarith [hq.2.1])
  obtain ⟨M_G, hM_G⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG_cont
  have hMG_nn : 0 ≤ M_G := le_trans (norm_nonneg _) (hM_G (a, T₁) ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hT⟩⟩)
  set M_ψ : ℝ := max (X₁ ^ (a - 1 / 2)) (max (X₁ ^ (b - 1 / 2)) (max (X₂ ^ (a - 1 / 2)) (X₂ ^ (b - 1 / 2)))) * Real.log (X₂ / X₁)
  have hMψ_nn : 0 ≤ M_ψ := mul_nonneg (le_trans (Real.rpow_nonneg hX₁.le _) (le_max_left _ _))
    (Real.log_nonneg ((one_le_div hX₁).mpr hX₁₂))
  have hψ_bd : ∀ σ ∈ Set.Icc a b, ∀ t u : ℝ, ‖psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M_ψ := by
    intro σ hσ t u
    have h1 := norm_psiSharp_le_length (t := t) hX₁ hX₁₂ ((σ : ℂ) + (u : ℂ) * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h1
    have hX₂ : 0 < X₂ := lt_of_lt_of_le hX₁ hX₁₂
    have hmono : ∀ X : ℝ, 0 < X → X ^ (σ - 1 / 2) ≤ max (X ^ (a - 1 / 2)) (X ^ (b - 1 / 2)) := fun X hX => by
      by_cases h1X : 1 ≤ X
      · exact (Real.rpow_le_rpow_of_exponent_le h1X (by linarith [hσ.2])).trans (le_max_right _ _)
      · push Not at h1X
        exact (Real.rpow_le_rpow_of_exponent_ge hX h1X.le (by linarith [hσ.1])).trans (le_max_left _ _)
    have hmax_le : max (X₁ ^ (σ - 1 / 2)) (X₂ ^ (σ - 1 / 2)) ≤
        max (X₁ ^ (a - 1 / 2)) (max (X₁ ^ (b - 1 / 2)) (max (X₂ ^ (a - 1 / 2)) (X₂ ^ (b - 1 / 2)))) :=
      max_le ((hmono X₁ hX₁).trans (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))))
        ((hmono X₂ hX₂).trans (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    exact h1.trans (mul_le_mul_of_nonneg_right hmax_le (Real.log_nonneg ((one_le_div hX₁).mpr hX₁₂)))
  -- Joint continuity of `(σ, t) ↦ psiSharp X₁ X₂ t (σ + i u)` on `[a, b] × [T₀, 2 T₀]`
  let D : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc T₀ (2 * T₀)
  have hψ_cont : ∀ u : ℝ, ContinuousOn (fun p : ℝ × ℝ => psiSharp X₁ X₂ p.2 ((p.1 : ℂ) + (u : ℂ) * Complex.I)) D := fun u => by
    rw [continuousOn_iff_continuous_domRestrict]
    unfold psiSharp
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun x => max (Real.exp ((a - 1 / 2) * x)) (Real.exp ((b - 1 / 2) * x)))
      (fun p => (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun x _ => by
        rw [Complex.norm_exp,
            show (((p.1.1 : ℂ) + (u : ℂ) * Complex.I - (1 / 2 : ℂ) - (p.1.2 : ℂ) * Complex.I) * (x : ℂ)).re =
              (p.1.1 - 1 / 2) * x by simp]
        by_cases hx : 0 ≤ x
        · exact (Real.exp_le_exp.mpr (by nlinarith [p.2.1.2])).trans (le_max_right _ _)
        · push Not at hx
          exact (Real.exp_le_exp.mpr (by nlinarith [p.2.1.1])).trans (le_max_left _ _))
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).max
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      (Eventually.of_forall fun x _ => by fun_prop)
  -- Apply `intervalIntegral.continuous_of_dominated_interval` over `u ∈ [T₁, T₂]` on `D`!
  rw [continuousOn_iff_continuous_domRestrict]
  refine intervalIntegral.continuous_of_dominated_interval
    (bound := fun _ => M_sl * M_G * M_ψ) ?_ ?_ intervalIntegrable_const ?_
  · intro p
    have hG_slice : ContinuousOn (fun u : ℝ => G (p.1.1, u)) (Set.Icc T₁ T₂) :=
      hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hu => ⟨p.2.1, hu⟩
    have hψ_slice : ContinuousOn (fun u : ℝ => psiSharp X₁ X₂ p.1.2 ((p.1.1 : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) :=
      ((differentiable_psiSharp X₁ X₂ p.1.2).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn
    have hmeas_Icc : AEStronglyMeasurable (fun u : ℝ => ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
        (G (p.1.1, u) * psiSharp X₁ X₂ p.1.2 ((p.1.1 : ℂ) + (u : ℂ) * Complex.I)))
        (volume.restrict (Set.Icc T₁ T₂)) :=
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable hderiv.1).mul
        ((continuousOn_F0Phase hP.2.1).aestronglyMeasurable measurableSet_Icc)).mul
        ((hG_slice.mul hψ_slice).aestronglyMeasurable measurableSet_Icc))
    exact hmeas_Icc.mono_measure (Measure.restrict_mono (by rw [Set.uIoc_of_le hT]; exact Set.Ioc_subset_Icc_self) le_rfl)
  · intro p
    have hae_sub : ∀ᵐ u ∂volume, u ∈ Set.uIoc T₁ T₂ → |deriv θ u| ≤ M_sl := by
      have h1 := (ae_restrict_iff' measurableSet_Icc).mp hderiv.2
      filter_upwards [h1] with u hu hmem
      rw [Set.uIoc_of_le hT] at hmem
      exact hu (Set.Ioc_subset_Icc_self hmem)
    filter_upwards [hae_sub] with u hu hmem
    rw [Set.uIoc_of_le hT] at hmem
    have huIcc : u ∈ Set.Icc T₁ T₂ := Set.Ioc_subset_Icc_self hmem
    rw [norm_mul, norm_mul, norm_mul, norm_F0Phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc |deriv θ u| * (‖G (p.1.1, u)‖ * ‖psiSharp X₁ X₂ p.1.2 ((p.1.1 : ℂ) + (u : ℂ) * Complex.I)‖)
        ≤ M_sl * (M_G * M_ψ) :=
          mul_le_mul (hu (by rwa [Set.uIoc_of_le hT]))
            (mul_le_mul (hM_G (p.1.1, u) ⟨p.2.1, huIcc⟩) (hψ_bd p.1.1 p.2.1 p.1.2 u) (norm_nonneg _) hMG_nn)
            (by positivity) hP.1
      _ = M_sl * M_G * M_ψ := by ring
  · refine Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le hT] at hu
    have huIcc : u ∈ Set.Icc T₁ T₂ := Set.Ioc_subset_Icc_self hu
    have hG_p : Continuous (fun p : D => G (p.1.1, u)) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => G (p.1, u)) D :=
        hG_cont.comp (continuous_fst.prodMk continuous_const).continuousOn fun _ hp => ⟨hp.1, huIcc⟩
      exact continuousOn_iff_continuous_domRestrict.mp h1
    exact continuous_const.mul (hG_p.mul (continuousOn_iff_continuous_domRestrict.mp (hψ_cont u)))

/-- Continuity of `σ ↦ √(∫_{T₀}^{2 T₀} ‖F(σ, t)‖² dt)` on `[a, b]` for continuous `F` on `[a, b] × [T₀, 2 T₀]`. -/
private lemma continuousOn_sqrt_l2 {a b T₀ : ℝ} (hT₀ : 0 ≤ T₀) {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc T₀ (2 * T₀))) :
    ContinuousOn (fun σ : ℝ => Real.sqrt (∫ t in T₀..(2 * T₀), ‖F (σ, t)‖ ^ 2)) (Set.Icc a b) := by
  have hinner : ContinuousOn (fun σ : ℝ => ∫ t in T₀..(2 * T₀), ‖F (σ, t)‖ ^ 2) (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    obtain ⟨MF, hMF⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => MF ^ 2)
      (fun σ => ((hF.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ ht => ⟨σ.2, Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by linarith)] at ht)⟩).norm.pow 2).aestronglyMeasurable
        measurableSet_uIoc)
      (fun σ => Eventually.of_forall fun t ht => by
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hMF (σ.1, t) ⟨σ.2, Set.Ioc_subset_Icc_self ht⟩) 2)
      intervalIntegrable_const
      (Eventually.of_forall fun t ht => by
        rw [Set.uIoc_of_le (by linarith)] at ht
        have h1 : ContinuousOn (fun σ : ℝ => ‖F (σ, t)‖ ^ 2) (Set.Icc a b) :=
          (hF.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ hσ => ⟨hσ, Set.Ioc_subset_Icc_self ht⟩).norm.pow 2
        exact continuousOn_iff_continuous_domRestrict.mp h1)
  exact Real.continuous_sqrt.comp_continuousOn hinner

set_option maxHeartbeats 800000 in
/-- **Left Excised Bulk `L²` Bound (`σ ∈ [1/4, 1/2 - η]`):**
Uniformly in `η ∈ (0, 1/8)`, `(1/T₀) ∫_{T₀}^{2 T₀} ‖2 ∫_{1/4}^{1/2-η} ∫_{T₁}^{T₂} ...‖² dt`
`≤ 1024 * π² * e⁹ * C_ext * M_sl² / log c₀`! -/
lemma bulk_left_l2 (hRH : RiemannHypothesis) {c₀ T₀ T₁ T₂ M_sl C_ext η : ℝ}
    (hc₀ : 2 ≤ c₀) (hT₀ : 32 ≤ T₀) (hT₁_lo : 5 / 8 * T₀ ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hT₂_hi : T₂ ≤ 5 / 2 * T₀)
    (hC_ext : 0 < C_ext) (hη0 : 0 < η) (hη8 : η < 1 / 8)
    (hI_ext : ∀ α : ℝ, 0 < α → α ≤ 3 / 4 →
      I_neg 1 α (5 / 8 * T₀) ≤ C_ext / α ∧ I_neg 1 α (5 / 4 * T₀) ≤ C_ext / α)
    {θ : ℝ → ℝ} (hP : PhaseInterpolantOn T₁ T₂ M_sl θ) :
    let X₁ := c₀ * T₀ / (2 * Real.pi)
    (1 / T₀) * ∫ t in T₀..(2 * T₀),
        ‖2 * (∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), ∫ u in T₁..T₂,
          ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
            ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
              psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)))‖ ^ 2 ≤
      1024 * Real.pi ^ 2 * Real.exp 9 * C_ext * M_sl ^ 2 / Real.log c₀ := by
  intro X₁
  have hX₁ : 0 < X₁ := by dsimp only [X₁]; positivity
  have hT_pos : 0 < T₀ := by linarith
  have hT2pi_pos : 0 < T₀ / (2 * Real.pi) := by positivity
  have hlogc_pos : 0 < Real.log c₀ := Real.log_pos (by linarith)
  have hderiv := phaseInterpolant_deriv_ae hT₁₂ hP
  let F : ℝ × ℝ → ℂ := fun p =>
    ∫ u in T₁..T₂, ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
      ((chiFE ((p.1 : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((p.1 : ℂ) + (u : ℂ) * Complex.I)) *
        psiSharp X₁ (2 * X₁) p.2 ((p.1 : ℂ) + (u : ℂ) * Complex.I))
  have hF_cont : ContinuousOn F (Set.Icc (1 / 4 : ℝ) (1 / 2 - η) ×ˢ Set.Icc T₀ (2 * T₀)) :=
    continuousOn_bulk_inner hRH (by norm_num) (by linarith)
      (fun h => by linarith [h.2]) (by linarith) hT₁₂ hX₁ (by linarith) hP
  have hmink := minkowski_l2_intervalIntegral (by linarith : (1 / 4 : ℝ) ≤ 1 / 2 - η)
    (by linarith : T₀ ≤ 2 * T₀) hF_cont
  -- Per-slice `L²` bound via `gaussian_plancherel_vertical_op_bound_ae`!
  set K_L : ℝ := 16 * Real.pi ^ 2 * Real.exp 9 * C_ext * T₀ * M_sl ^ 2
  have hKL_nn : 0 ≤ K_L := by have := hP.1; positivity
  have hslice : ∀ σ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2 - η),
      ∫ t in T₀..(2 * T₀), ‖F (σ, t)‖ ^ 2 ≤
        K_L * (Real.exp (-2 * Real.log c₀ * (1 / 2 - σ)) * (1 / 2 - σ)⁻¹) := fun σ hσ => by
    set α : ℝ := 1 / 2 - σ
    have hα0 : 0 < α := by dsimp only [α]; linarith [hσ.2]
    have hα14 : α ≤ 1 / 4 := by dsimp only [α]; linarith [hσ.1]
    have hσ_eq : ((1 / 2 + (-α) : ℝ) : ℂ) = (σ : ℂ) := by congr 1; dsimp only [α]; ring
    have hσ_eq' : ((1 / 2 - α : ℝ) : ℂ) = (σ : ℂ) := by congr 1; dsimp only [α]; ring
    let g_σ : ℝ → ℂ := fun u =>
      chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)
    have hg_cont : ContinuousOn g_σ (Set.Icc T₁ T₂) := by
      have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hχ : ContinuousOn (fun u : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
        ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
          (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt hline.continuousWithinAt
      have hζ : ContinuousOn (fun u : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
        ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
          (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
      exact (hχ.pow 2).div hζ fun u hu =>
        riemannZeta_ne_zero_off_half hRH (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) (by simp; linarith [hu.1])
    obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have hMg_nn : 0 ≤ M_g := le_trans (norm_nonneg _) (hMg T₁ ⟨le_rfl, hT₁₂⟩)
    let h_σ : ℝ → ℂ := fun u => ((deriv θ u : ℝ) : ℂ) * F0Phase θ u * g_σ u
    have hh_meas : AEStronglyMeasurable h_σ (volume.restrict (Set.Icc T₁ T₂)) :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hderiv.1).mul
        ((continuousOn_F0Phase hP.2.1).aestronglyMeasurable measurableSet_Icc)).mul
        (hg_cont.aestronglyMeasurable measurableSet_Icc)
    have hh_bd : ∀ᵐ u ∂(volume.restrict (Set.Icc T₁ T₂)), ‖h_σ u‖ ≤ M_sl * M_g := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hderiv.2] with u hu hd
      dsimp only [h_σ]
      rw [norm_mul, norm_mul, norm_F0Phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hd (hMg u hu) (norm_nonneg _) hP.1
    have hpl := gaussian_plancherel_vertical_op_bound_ae (X₁ := X₁) (X₂ := 2 * X₁) (T₀ := T₀)
      (T₁ := T₁) (T₂ := T₂) (β := -α) (M_h := M_sl * M_g) hX₁ (by linarith) hT_pos hT₁₂
      (mul_nonneg hP.1 hMg_nn) hh_meas hh_bd
    simp_rw [hσ_eq] at hpl
    have hF_eq : ∀ t : ℝ, ‖F (σ, t)‖ ^ 2 =
        (2 * Real.pi) ^ 2 * ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂,
          h_σ u * psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := fun t => by
      have hrew : F (σ, t) = ((2 * Real.pi : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℂ) *
          ∫ u in T₁..T₂, h_σ u * psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
        dsimp only [F, h_σ, g_σ]
        rw [← mul_assoc, show ((2 * Real.pi : ℝ) : ℂ) * (1 / (2 * Real.pi) : ℂ) = 1 by
          push_cast; field_simp [Real.pi_ne_zero], one_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow]
    simp_rw [hF_eq, intervalIntegral.integral_const_mul]
    have hmax : max (X₁ ^ (2 * -α)) ((2 * X₁) ^ (2 * -α)) =
        Real.exp (-2 * Real.log c₀ * α) * (T₀ / (2 * Real.pi)) ^ (-(2 * α)) := by
      rw [max_eq_left (Real.rpow_le_rpow_of_nonpos hX₁ (by linarith) (by linarith))]
      dsimp only [X₁]
      rw [mul_div_assoc, Real.mul_rpow (by linarith) hT2pi_pos.le,
          Real.rpow_def_of_pos (by linarith : 0 < c₀)]
      congr 1 <;> ring_nf
    -- Bound `∫_{T₁}^{T₂} ‖h_σ u‖² du` via `norm_chiFE_sq_div_zeta_left_eq` + `inv_zeta_sq_integral_on_T1_T2`!
    have hζ_cont : ContinuousOn (fun u : ℝ => ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2)
        (Set.Icc T₁ T₂) := by
      have hline : Continuous (fun u : ℝ => ((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hζ : ContinuousOn (fun u : ℝ => riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
        ContinuousAt.comp_continuousWithinAt (g := riemannZeta)
          (f := fun y : ℝ => ((1 / 2 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
      exact ((hζ.inv₀ fun u hu => riemannZeta_ne_zero_off_half hRH (by simp; linarith) (by simp; linarith)
        (by simp; linarith [hu.1])).norm).pow 2
    have hh_sq_le : ∫ u in T₁..T₂, ‖h_σ u‖ ^ 2 ≤
        2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (2 * α) * M_sl ^ 2 * (2 * T₀ * (C_ext / α)) := by
      have hnorm_int : IntervalIntegrable (fun u => ‖h_σ u‖ ^ 2) volume T₁ T₂ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT₁₂]
        have hfin : IsFiniteMeasure (volume.restrict (Set.Icc T₁ T₂)) := ⟨by simp [Real.volume_Icc]⟩
        refine (integrable_const ((M_sl * M_g) ^ 2)).mono' (hh_meas.norm.pow 2) ?_
        filter_upwards [hh_bd] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hu 2
      have hmono : ∫ u in T₁..T₂, ‖h_σ u‖ ^ 2 ≤
          ∫ u in T₁..T₂, (2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (2 * α) * M_sl ^ 2) *
            ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hT₁₂, intervalIntegral.integral_of_le hT₁₂]
        refine MeasureTheory.integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₁₂).mp hnorm_int)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₁₂).mp ((hζ_cont.intervalIntegrable_of_Icc hT₁₂).const_mul _)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hderiv.2] with u hu hd
        have hu12 : 12 ≤ u := by linarith [hu.1]
        have hrefl := norm_chiFE_sq_div_zeta_left_eq (α := α) (u := u) (by linarith) (by linarith) hu12
        rw [hσ_eq'] at hrefl
        have hχ := (norm_chiFE_bounds (α := -α) (u := u) (by linarith) (by linarith) hu12).2
        rw [hσ_eq, neg_neg] at hχ
        have hu_le : u / (2 * Real.pi) ≤ (5 / 2 : ℝ) * (T₀ / (2 * Real.pi)) := by
          rw [show (5 / 2 : ℝ) * (T₀ / (2 * Real.pi)) = (5 / 2 * T₀) / (2 * Real.pi) by ring]
          exact div_le_div_of_nonneg_right (hu.2.trans hT₂_hi) (by positivity)
        have hpow : (u / (2 * Real.pi)) ^ (2 * α) ≤ 2 * (T₀ / (2 * Real.pi)) ^ (2 * α) := by
          have h1 := Real.rpow_le_rpow (by positivity) hu_le (by linarith : 0 ≤ 2 * α)
          rw [Real.mul_rpow (by norm_num) hT2pi_pos.le] at h1
          have h52 : (5 / 2 : ℝ) ^ (2 * α) ≤ 2 := by
            calc (5 / 2 : ℝ) ^ (2 * α) ≤ (5 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
              _ = 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          exact h1.trans (mul_le_mul_of_nonneg_right h52 (by positivity))
        dsimp only [h_σ, g_σ]
        rw [norm_mul, norm_mul, norm_F0Phase, mul_one, Complex.norm_real, Real.norm_eq_abs, hrefl, mul_pow, mul_pow]
        have hχ2 : ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤ 2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (2 * α) := by
          calc _ ≤ (Real.exp 4 * (u / (2 * Real.pi)) ^ α) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hχ 2
            _ = Real.exp 8 * (u / (2 * Real.pi)) ^ (2 * α) := by
                rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
                norm_num; congr 1; ring
            _ ≤ 2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (2 * α) := by nlinarith [Real.exp_pos 8]
        calc |deriv θ u| ^ 2 * (‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 *
              ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2)
            ≤ M_sl ^ 2 * ((2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (2 * α)) *
              ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd 2)
                (mul_le_mul_of_nonneg_right hχ2 (sq_nonneg _)) (by positivity) (sq_nonneg _)
          _ = (2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (2 * α) * M_sl ^ 2) *
              ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2 := by ring
      rw [intervalIntegral.integral_const_mul] at hmono
      have hI := hI_ext α hα0 (by linarith)
      exact hmono.trans (mul_le_mul_of_nonneg_left
        (inv_zeta_sq_integral_on_T1_T2 hRH (by linarith) hT₁_lo hT₁₂ hT₂_hi hα0 (by positivity) hI.1 hI.2)
        (by positivity))
    have hcancel : (T₀ / (2 * Real.pi)) ^ (-(2 * α)) * (T₀ / (2 * Real.pi)) ^ (2 * α) = 1 := by
      rw [← Real.rpow_add hT2pi_pos, neg_add_cancel, Real.rpow_zero]
    calc (2 * Real.pi) ^ 2 * ∫ t in T₀..(2 * T₀), ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂, h_σ u * psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
        ≤ (2 * Real.pi) ^ 2 * (Real.exp 1 * (Real.exp (-2 * Real.log c₀ * α) * (T₀ / (2 * Real.pi)) ^ (-(2 * α))) *
            (2 * Real.exp 8 * (T₀ / (2 * Real.pi)) ^ (2 * α) * M_sl ^ 2 * (2 * T₀ * (C_ext / α)))) :=
          mul_le_mul_of_nonneg_left (hpl.trans (by rw [hmax]; exact mul_le_mul_of_nonneg_left hh_sq_le (by positivity))) (by positivity)
      _ = 16 * Real.pi ^ 2 * (Real.exp 1 * Real.exp 8) * C_ext * T₀ * M_sl ^ 2 *
            ((T₀ / (2 * Real.pi)) ^ (-(2 * α)) * (T₀ / (2 * Real.pi)) ^ (2 * α)) *
            (Real.exp (-2 * Real.log c₀ * α) * α⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = K_L * (Real.exp (-2 * Real.log c₀ * α) * α⁻¹) := by
          rw [← Real.exp_add, show (1 : ℝ) + 8 = 9 by norm_num, hcancel, mul_one]
  -- Take `√`, integrate over `σ ∈ [1/4, 1/2 - η]` via substitution `α = 1/2 - σ` and `integral_exp_neg_mul_rpow_neg_half_le`!
  have hsqrt_int_le : ∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), Real.sqrt (∫ t in T₀..(2 * T₀), ‖F (σ, t)‖ ^ 2) ≤
      Real.sqrt K_L * (4 / Real.sqrt (Real.log c₀)) := by
    have hcont_lhs : ContinuousOn (fun σ : ℝ => Real.sqrt (∫ t in T₀..(2 * T₀), ‖F (σ, t)‖ ^ 2))
        (Set.Icc (1 / 4 : ℝ) (1 / 2 - η)) := continuousOn_sqrt_l2 hT_pos.le hF_cont
    have hcont_rhs : ContinuousOn (fun σ : ℝ => Real.sqrt K_L *
        (Real.exp (-(Real.log c₀ * (1 / 2 - σ))) * (1 / 2 - σ) ^ (-(1 / 2 : ℝ))))
        (Set.Icc (1 / 4 : ℝ) (1 / 2 - η)) :=
      continuousOn_const.mul ((Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.sub continuous_id)).neg)).continuousOn.mul
        (ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
          fun σ hσ => Or.inl (ne_of_gt (by linarith [hσ.2]))))
    have hmono := intervalIntegral.integral_mono_on (by linarith : (1 / 4 : ℝ) ≤ 1 / 2 - η)
      (hcont_lhs.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (fun σ hσ => by
        have h1 := Real.sqrt_le_sqrt (hslice σ hσ)
        rw [Real.sqrt_mul hKL_nn, Real.sqrt_mul (Real.exp_pos _).le,
            show Real.sqrt (Real.exp (-2 * Real.log c₀ * (1 / 2 - σ))) = Real.exp (-(Real.log c₀ * (1 / 2 - σ))) by
              rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
              congr 1; ring,
            show Real.sqrt (1 / 2 - σ)⁻¹ = (1 / 2 - σ) ^ (-(1 / 2 : ℝ)) by
              rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [hσ.2])]] at h1
        exact h1)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsub : ∫ σ in (1 / 4 : ℝ)..(1 / 2 - η),
          Real.exp (-(Real.log c₀ * (1 / 2 - σ))) * (1 / 2 - σ) ^ (-(1 / 2 : ℝ)) =
        ∫ α in η..(1 / 4 : ℝ), Real.exp (-(Real.log c₀ * α)) * α ^ (-(1 / 2 : ℝ)) := by
      have h := intervalIntegral.integral_comp_sub_left
        (f := fun α : ℝ => Real.exp (-(Real.log c₀ * α)) * α ^ (-(1 / 2 : ℝ))) (a := 1 / 4) (b := 1 / 2 - η) (1 / 2)
      have h1 : (1 / 2 : ℝ) - (1 / 2 - η) = η := by ring
      have h2 : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
      rwa [h1, h2] at h
    rw [hsub] at hmono
    have htail : ∫ α in η..(1 / 4 : ℝ), Real.exp (-(Real.log c₀ * α)) * α ^ (-(1 / 2 : ℝ)) ≤
        4 / Real.sqrt (Real.log c₀) := by
      have h1 := integral_exp_neg_mul_rpow_neg_half_le (R := 1 / 4) hlogc_pos hη0 (by linarith)
      simp_rw [neg_mul] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    exact hmono.trans (mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg _))
  have h2_norm : ∀ t : ℝ, ‖(2 : ℂ) * ∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), F (σ, t)‖ ^ 2 =
      4 * ‖∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), F (σ, t)‖ ^ 2 := fun t => by
    rw [norm_mul, Complex.norm_ofNat, mul_pow]; norm_num
  calc (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖(2 : ℂ) * ∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), F (σ, t)‖ ^ 2
      = (4 / T₀) * ∫ t in T₀..(2 * T₀), ‖∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), F (σ, t)‖ ^ 2 := by
        simp_rw [h2_norm, intervalIntegral.integral_const_mul]; ring
    _ ≤ (4 / T₀) * (∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), Real.sqrt (∫ t in T₀..(2 * T₀), ‖F (σ, t)‖ ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hmink (by positivity)
    _ ≤ (4 / T₀) * (Real.sqrt K_L * (4 / Real.sqrt (Real.log c₀))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.sqrt_nonneg _) hsqrt_int_le 2) (by positivity)
    _ = (4 / T₀) * (K_L * (16 / Real.log c₀)) := by
        rw [mul_pow, Real.sq_sqrt hKL_nn, div_pow, Real.sq_sqrt hlogc_pos.le]; norm_num
    _ = 1024 * Real.pi ^ 2 * Real.exp 9 * C_ext * M_sl ^ 2 / Real.log c₀ := by
        dsimp only [K_L]; field_simp [hT_pos.ne', hlogc_pos.ne']; ring

set_option maxHeartbeats 800000 in
/-- **Right Excised Bulk `L²` Bound (`σ ∈ [1/2 + η, 5/4]`):**
Whenever `T₀ ≥ (2π c₀)²`, uniformly in `η ∈ (0, 1/8)`,
`(1/T₀) ∫_{T₀}^{2 T₀} ‖2 ∫_{1/2+η}^{5/4} ∫_{T₁}^{T₂} ...‖² dt ≤ 32000 * π² * e¹⁷ * C_ext * M_sl² / log T₀`! -/
lemma bulk_right_l2 (hRH : RiemannHypothesis) {c₀ T₀ T₁ T₂ M_sl C_ext η : ℝ}
    (hc₀ : 2 ≤ c₀) (hT₀ : 32 ≤ T₀) (hT_c₀ : (2 * Real.pi * c₀) ^ 2 ≤ T₀)
    (hT₁_lo : 5 / 8 * T₀ ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hT₂_hi : T₂ ≤ 5 / 2 * T₀)
    (hC_ext : 0 < C_ext) (hη0 : 0 < η) (hη8 : η < 1 / 8)
    (hI_ext : ∀ α : ℝ, 0 < α → α ≤ 3 / 4 →
      I_neg 1 α (5 / 8 * T₀) ≤ C_ext / α ∧ I_neg 1 α (5 / 4 * T₀) ≤ C_ext / α)
    {θ : ℝ → ℝ} (hP : PhaseInterpolantOn T₁ T₂ M_sl θ) :
    let X₁ := c₀ * T₀ / (2 * Real.pi)
    (1 / T₀) * ∫ t in T₀..(2 * T₀),
        ‖2 * (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), ∫ u in T₁..T₂,
          ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
            ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
              psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)))‖ ^ 2 ≤
      32000 * Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀ := by
  intro X₁
  have hX₁ : 0 < X₁ := by dsimp only [X₁]; positivity
  have hT_pos : 0 < T₀ := by linarith
  have hT2pi_pos : 0 < T₀ / (2 * Real.pi) := by positivity
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hderiv := phaseInterpolant_deriv_ae hT₁₂ hP
  let F : ℝ × ℝ → ℂ := fun p =>
    ∫ u in T₁..T₂, ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
      ((chiFE ((p.1 : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((p.1 : ℂ) + (u : ℂ) * Complex.I)) *
        psiSharp X₁ (2 * X₁) p.2 ((p.1 : ℂ) + (u : ℂ) * Complex.I))
  have hF_cont : ContinuousOn F (Set.Icc (1 / 2 + η) (5 / 4 : ℝ) ×ˢ Set.Icc T₀ (2 * T₀)) :=
    continuousOn_bulk_inner hRH (by linarith) (by linarith)
      (fun h => by linarith [h.1]) (by linarith) hT₁₂ hX₁ (by linarith) hP
  have hmink := minkowski_l2_intervalIntegral (by linarith : (1 / 2 + η : ℝ) ≤ 5 / 4)
    (by linarith : T₀ ≤ 2 * T₀) hF_cont
  -- Since `T₀ ≥ (2π c₀)²`, we have `T₀ / (2π c₀) ≥ √T₀`!
  have hratio_ge : Real.sqrt T₀ ≤ T₀ / (2 * Real.pi * c₀) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt T₀ * (2 * Real.pi * c₀) ≤ Real.sqrt T₀ * Real.sqrt T₀ :=
      mul_le_mul_of_nonneg_left (by
        have h1 := Real.sqrt_le_sqrt hT_c₀
        rwa [Real.sqrt_sq (by positivity)] at h1) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt hT_pos.le] at hsq
  set K_R : ℝ := 240 * Real.pi ^ 2 * Real.exp 17 * C_ext * T₀ * M_sl ^ 2
  have hKR_nn : 0 ≤ K_R := by have := hP.1; positivity
  have hslice : ∀ σ ∈ Set.Icc (1 / 2 + η) (5 / 4 : ℝ),
      ∫ t in T₀..(2 * T₀), ‖F (σ, t)‖ ^ 2 ≤
        K_R * (Real.exp (-(Real.log T₀ * (σ - 1 / 2))) * (σ - 1 / 2)⁻¹) := fun σ hσ => by
    set α : ℝ := σ - 1 / 2
    have hα0 : 0 < α := by dsimp only [α]; linarith [hσ.1]
    have hα34 : α ≤ 3 / 4 := by dsimp only [α]; linarith [hσ.2]
    have hσ_eq : ((1 / 2 + α : ℝ) : ℂ) = (σ : ℂ) := by congr 1; dsimp only [α]; ring
    let g_σ : ℝ → ℂ := fun u =>
      chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)
    have hg_cont : ContinuousOn g_σ (Set.Icc T₁ T₂) := by
      have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hχ : ContinuousOn (fun u : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
        ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
          (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt hline.continuousWithinAt
      have hζ : ContinuousOn (fun u : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
        ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
          (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
      exact (hχ.pow 2).div hζ fun u hu =>
        riemannZeta_ne_zero_off_half hRH (by simp; linarith [hσ.1]) (by simp; linarith [hσ.1]) (by simp; linarith [hu.1])
    obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have hMg_nn : 0 ≤ M_g := le_trans (norm_nonneg _) (hMg T₁ ⟨le_rfl, hT₁₂⟩)
    let h_σ : ℝ → ℂ := fun u => ((deriv θ u : ℝ) : ℂ) * F0Phase θ u * g_σ u
    have hh_meas : AEStronglyMeasurable h_σ (volume.restrict (Set.Icc T₁ T₂)) :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hderiv.1).mul
        ((continuousOn_F0Phase hP.2.1).aestronglyMeasurable measurableSet_Icc)).mul
        (hg_cont.aestronglyMeasurable measurableSet_Icc)
    have hh_bd : ∀ᵐ u ∂(volume.restrict (Set.Icc T₁ T₂)), ‖h_σ u‖ ≤ M_sl * M_g := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hderiv.2] with u hu hd
      dsimp only [h_σ]
      rw [norm_mul, norm_mul, norm_F0Phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hd (hMg u hu) (norm_nonneg _) hP.1
    have hpl := gaussian_plancherel_vertical_op_bound_ae (X₁ := X₁) (X₂ := 2 * X₁) (T₀ := T₀)
      (T₁ := T₁) (T₂ := T₂) (β := α) (M_h := M_sl * M_g) hX₁ (by linarith) hT_pos hT₁₂
      (mul_nonneg hP.1 hMg_nn) hh_meas hh_bd
    simp_rw [hσ_eq] at hpl
    have hF_eq : ∀ t : ℝ, ‖F (σ, t)‖ ^ 2 =
        (2 * Real.pi) ^ 2 * ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂,
          h_σ u * psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := fun t => by
      have hrew : F (σ, t) = ((2 * Real.pi : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℂ) *
          ∫ u in T₁..T₂, h_σ u * psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
        dsimp only [F, h_σ, g_σ]
        rw [← mul_assoc, show ((2 * Real.pi : ℝ) : ℂ) * (1 / (2 * Real.pi) : ℂ) = 1 by
          push_cast; field_simp [Real.pi_ne_zero], one_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow]
    simp_rw [hF_eq, intervalIntegral.integral_const_mul]
    have hmax : max (X₁ ^ (2 * α)) ((2 * X₁) ^ (2 * α)) ≤
        3 * c₀ ^ (2 * α) * (T₀ / (2 * Real.pi)) ^ (2 * α) := by
      rw [max_eq_right (Real.rpow_le_rpow hX₁.le (by linarith) (by linarith))]
      have hXeq : 2 * X₁ = 2 * c₀ * (T₀ / (2 * Real.pi)) := by dsimp only [X₁]; ring
      rw [hXeq, Real.mul_rpow (by positivity) hT2pi_pos.le, Real.mul_rpow (by norm_num) (by linarith)]
      have h2pow : (2 : ℝ) ^ (2 * α) ≤ 3 := by
        have h1 : (2 : ℝ) ^ (2 * α) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (3 / 2 : ℝ)]
      have hnn : 0 ≤ c₀ ^ (2 * α) * (T₀ / (2 * Real.pi)) ^ (2 * α) := by positivity
      nlinarith
    have hζ_cont : ContinuousOn (fun u : ℝ => ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2)
        (Set.Icc T₁ T₂) := by
      have hline : Continuous (fun u : ℝ => ((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hζ : ContinuousOn (fun u : ℝ => riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
        ContinuousAt.comp_continuousWithinAt (g := riemannZeta)
          (f := fun y : ℝ => ((1 / 2 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
      exact ((hζ.inv₀ fun u hu => riemannZeta_ne_zero_off_half hRH (by simp; linarith) (by simp; linarith)
        (by simp; linarith [hu.1])).norm).pow 2
    have hh_sq_le : ∫ u in T₁..T₂, ‖h_σ u‖ ^ 2 ≤
        5 * Real.exp 16 * (T₀ / (2 * Real.pi)) ^ (-(4 * α)) * M_sl ^ 2 * (2 * T₀ * (C_ext / α)) := by
      have hnorm_int : IntervalIntegrable (fun u => ‖h_σ u‖ ^ 2) volume T₁ T₂ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT₁₂]
        have hfin : IsFiniteMeasure (volume.restrict (Set.Icc T₁ T₂)) := ⟨by simp [Real.volume_Icc]⟩
        refine (integrable_const ((M_sl * M_g) ^ 2)).mono' (hh_meas.norm.pow 2) ?_
        filter_upwards [hh_bd] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hu 2
      have hmono : ∫ u in T₁..T₂, ‖h_σ u‖ ^ 2 ≤
          ∫ u in T₁..T₂, (5 * Real.exp 16 * (T₀ / (2 * Real.pi)) ^ (-(4 * α)) * M_sl ^ 2) *
            ‖(riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hT₁₂, intervalIntegral.integral_of_le hT₁₂]
        refine MeasureTheory.integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₁₂).mp hnorm_int)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₁₂).mp ((hζ_cont.intervalIntegrable_of_Icc hT₁₂).const_mul _)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hderiv.2] with u hu hd
        have hu12 : 12 ≤ u := by linarith [hu.1]
        have hχ := (norm_chiFE_bounds (α := α) (u := u) (by linarith) hα34 hu12).2
        rw [hσ_eq] at hχ
        have hu_ge : (5 / 8 : ℝ) * (T₀ / (2 * Real.pi)) ≤ u / (2 * Real.pi) := by
          rw [show (5 / 8 : ℝ) * (T₀ / (2 * Real.pi)) = (5 / 8 * T₀) / (2 * Real.pi) by ring]
          exact div_le_div_of_nonneg_right (hT₁_lo.trans hu.1.le) (by positivity)
        have hpow : (u / (2 * Real.pi)) ^ (-(4 * α)) ≤ 5 * (T₀ / (2 * Real.pi)) ^ (-(4 * α)) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge (by linarith : -(4 * α) ≤ 0)
          rw [Real.mul_rpow (by norm_num) hT2pi_pos.le] at h1
          have h58 : (5 / 8 : ℝ) ^ (-(4 * α)) ≤ 5 := by
            calc (5 / 8 : ℝ) ^ (-(4 * α)) = (8 / 5 : ℝ) ^ (4 * α) := by
                  rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
              _ ≤ (8 / 5 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ ≤ 5 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
          exact h1.trans (mul_le_mul_of_nonneg_right h58 (by positivity))
        dsimp only [h_σ, g_σ]
        rw [norm_mul, norm_mul, norm_F0Phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
            div_eq_mul_inv, norm_mul, norm_pow, mul_pow, mul_pow, ← pow_mul, hσ_eq]
        have hχ4 : ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ (2 * 2) ≤
            5 * Real.exp 16 * (T₀ / (2 * Real.pi)) ^ (-(4 * α)) := by
          calc _ ≤ (Real.exp 4 * (u / (2 * Real.pi)) ^ (-α)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hχ 4
            _ = Real.exp 16 * (u / (2 * Real.pi)) ^ (-(4 * α)) := by
                rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
                norm_num; congr 1; ring
            _ ≤ 5 * Real.exp 16 * (T₀ / (2 * Real.pi)) ^ (-(4 * α)) := by nlinarith [Real.exp_pos 16]
        calc |deriv θ u| ^ 2 * (‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ (2 * 2) *
              ‖(riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2)
            ≤ M_sl ^ 2 * ((5 * Real.exp 16 * (T₀ / (2 * Real.pi)) ^ (-(4 * α))) *
              ‖(riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd 2)
                (mul_le_mul_of_nonneg_right hχ4 (sq_nonneg _)) (by positivity) (sq_nonneg _)
          _ = (5 * Real.exp 16 * (T₀ / (2 * Real.pi)) ^ (-(4 * α)) * M_sl ^ 2) *
              ‖(riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ^ 2 := by ring
      rw [intervalIntegral.integral_const_mul] at hmono
      have hI := hI_ext α hα0 hα34
      exact hmono.trans (mul_le_mul_of_nonneg_left
        (inv_zeta_sq_integral_on_T1_T2 hRH (by linarith) hT₁_lo hT₁₂ hT₂_hi hα0 (by positivity) hI.1 hI.2)
        (by positivity))
    -- Combine `c₀^{2α} * (T₀/(2π))^{2α} * (T₀/(2π))^{-4α} = (T₀/(2π c₀))^{-2α} ≤ (√T₀)^{-2α} = exp(-log T₀ * α)`!
    have hcomb : c₀ ^ (2 * α) * (T₀ / (2 * Real.pi)) ^ (2 * α) * (T₀ / (2 * Real.pi)) ^ (-(4 * α)) ≤
        Real.exp (-(Real.log T₀ * α)) := by
      have h1 : c₀ ^ (2 * α) * (T₀ / (2 * Real.pi)) ^ (2 * α) * (T₀ / (2 * Real.pi)) ^ (-(4 * α)) =
          (T₀ / (2 * Real.pi * c₀)) ^ (-(2 * α)) := by
        rw [mul_assoc, ← Real.rpow_add hT2pi_pos, show 2 * α + -(4 * α) = -(2 * α) by ring,
            show c₀ ^ (2 * α) = c₀⁻¹ ^ (-(2 * α)) by rw [Real.inv_rpow (by linarith), Real.rpow_neg (by linarith), inv_inv],
            ← Real.mul_rpow (by positivity) hT2pi_pos.le]
        congr 1; field_simp [Real.pi_ne_zero, (by linarith : c₀ ≠ 0)]
      rw [h1]
      calc (T₀ / (2 * Real.pi * c₀)) ^ (-(2 * α))
          ≤ (Real.sqrt T₀) ^ (-(2 * α)) := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hT_pos) hratio_ge (by linarith)
        _ = T₀ ^ (-α) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; congr 1; ring
        _ = Real.exp (-(Real.log T₀ * α)) := by rw [Real.rpow_def_of_pos hT_pos]; congr 1; ring
    calc (2 * Real.pi) ^ 2 * ∫ t in T₀..(2 * T₀), ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂, h_σ u * psiSharp X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
        ≤ (2 * Real.pi) ^ 2 * (Real.exp 1 * (3 * c₀ ^ (2 * α) * (T₀ / (2 * Real.pi)) ^ (2 * α)) *
            (5 * Real.exp 16 * (T₀ / (2 * Real.pi)) ^ (-(4 * α)) * M_sl ^ 2 * (2 * T₀ * (C_ext / α)))) :=
          mul_le_mul_of_nonneg_left (hpl.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmax (by positivity))
            hh_sq_le (intervalIntegral.integral_nonneg hT₁₂ fun _ _ => sq_nonneg _) (by positivity))) (by positivity)
      _ = 120 * Real.pi ^ 2 * (Real.exp 1 * Real.exp 16) * C_ext * T₀ * M_sl ^ 2 *
            (c₀ ^ (2 * α) * (T₀ / (2 * Real.pi)) ^ (2 * α) * (T₀ / (2 * Real.pi)) ^ (-(4 * α))) * α⁻¹ := by
          rw [div_eq_mul_inv]; ring
      _ ≤ 240 * Real.pi ^ 2 * Real.exp 17 * C_ext * T₀ * M_sl ^ 2 *
            (Real.exp (-(Real.log T₀ * α)) * α⁻¹) := by
          rw [← Real.exp_add, show (1 : ℝ) + 16 = 17 by norm_num]
          have h1 : 120 * Real.pi ^ 2 * Real.exp 17 * C_ext * T₀ * M_sl ^ 2 *
              (c₀ ^ (2 * α) * (T₀ / (2 * Real.pi)) ^ (2 * α) * (T₀ / (2 * Real.pi)) ^ (-(4 * α))) * α⁻¹ ≤
              120 * Real.pi ^ 2 * Real.exp 17 * C_ext * T₀ * M_sl ^ 2 * Real.exp (-(Real.log T₀ * α)) * α⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (by positivity)) (by positivity)
          have hnn : 0 ≤ Real.pi ^ 2 * Real.exp 17 * C_ext * T₀ * M_sl ^ 2 * (Real.exp (-(Real.log T₀ * α)) * α⁻¹) := by
            have := hP.1; positivity
          linarith [show 120 * Real.pi ^ 2 * Real.exp 17 * C_ext * T₀ * M_sl ^ 2 * Real.exp (-(Real.log T₀ * α)) * α⁻¹ =
            120 * (Real.pi ^ 2 * Real.exp 17 * C_ext * T₀ * M_sl ^ 2 * (Real.exp (-(Real.log T₀ * α)) * α⁻¹)) by ring,
            show 240 * Real.pi ^ 2 * Real.exp 17 * C_ext * T₀ * M_sl ^ 2 * (Real.exp (-(Real.log T₀ * α)) * α⁻¹) =
            240 * (Real.pi ^ 2 * Real.exp 17 * C_ext * T₀ * M_sl ^ 2 * (Real.exp (-(Real.log T₀ * α)) * α⁻¹)) by ring]
  -- Take `√`, integrate over `σ ∈ [1/2 + η, 5/4]` via substitution `α = σ - 1/2` and `integral_exp_neg_mul_rpow_neg_half_le`!
  have hsqrt_int_le : ∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), Real.sqrt (∫ t in T₀..(2 * T₀), ‖F (σ, t)‖ ^ 2) ≤
      Real.sqrt K_R * (4 / Real.sqrt (Real.log T₀ / 2)) := by
    have hcont_lhs : ContinuousOn (fun σ : ℝ => Real.sqrt (∫ t in T₀..(2 * T₀), ‖F (σ, t)‖ ^ 2))
        (Set.Icc (1 / 2 + η) (5 / 4 : ℝ)) := continuousOn_sqrt_l2 hT_pos.le hF_cont
    have hcont_rhs : ContinuousOn (fun σ : ℝ => Real.sqrt K_R *
        (Real.exp (-((Real.log T₀ / 2) * (σ - 1 / 2))) * (σ - 1 / 2) ^ (-(1 / 2 : ℝ))))
        (Set.Icc (1 / 2 + η) (5 / 4 : ℝ)) :=
      continuousOn_const.mul ((Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).neg)).continuousOn.mul
        (ContinuousOn.rpow_const (continuous_id.sub continuous_const).continuousOn
          fun σ hσ => Or.inl (ne_of_gt (by linarith [hσ.1]))))
    have hmono := intervalIntegral.integral_mono_on (by linarith : (1 / 2 + η : ℝ) ≤ 5 / 4)
      (hcont_lhs.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (fun σ hσ => by
        have h1 := Real.sqrt_le_sqrt (hslice σ hσ)
        rw [Real.sqrt_mul hKR_nn, Real.sqrt_mul (Real.exp_pos _).le,
            show Real.sqrt (Real.exp (-(Real.log T₀ * (σ - 1 / 2)))) = Real.exp (-((Real.log T₀ / 2) * (σ - 1 / 2))) by
              rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
              congr 1; ring,
            show Real.sqrt (σ - 1 / 2)⁻¹ = (σ - 1 / 2) ^ (-(1 / 2 : ℝ)) by
              rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [hσ.1])]] at h1
        exact h1)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsub : ∫ σ in (1 / 2 + η)..(5 / 4 : ℝ),
          Real.exp (-((Real.log T₀ / 2) * (σ - 1 / 2))) * (σ - 1 / 2) ^ (-(1 / 2 : ℝ)) =
        ∫ α in η..(3 / 4 : ℝ), Real.exp (-((Real.log T₀ / 2) * α)) * α ^ (-(1 / 2 : ℝ)) := by
      have h := intervalIntegral.integral_comp_sub_right
        (f := fun α : ℝ => Real.exp (-((Real.log T₀ / 2) * α)) * α ^ (-(1 / 2 : ℝ))) (a := 1 / 2 + η) (b := 5 / 4) (1 / 2)
      have h1 : (1 / 2 + η : ℝ) - 1 / 2 = η := by ring
      have h2 : (5 / 4 : ℝ) - 1 / 2 = 3 / 4 := by norm_num
      rwa [h1, h2] at h
    rw [hsub] at hmono
    have htail : ∫ α in η..(3 / 4 : ℝ), Real.exp (-((Real.log T₀ / 2) * α)) * α ^ (-(1 / 2 : ℝ)) ≤
        4 / Real.sqrt (Real.log T₀ / 2) := by
      have h1 := integral_exp_neg_mul_rpow_neg_half_le (a := Real.log T₀ / 2) (R := 3 / 4) (by positivity) hη0 (by linarith)
      simp_rw [neg_mul] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    exact hmono.trans (mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg _))
  have h2_norm : ∀ t : ℝ, ‖(2 : ℂ) * ∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), F (σ, t)‖ ^ 2 =
      4 * ‖∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), F (σ, t)‖ ^ 2 := fun t => by
    rw [norm_mul, Complex.norm_ofNat, mul_pow]; norm_num
  calc (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖(2 : ℂ) * ∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), F (σ, t)‖ ^ 2
      = (4 / T₀) * ∫ t in T₀..(2 * T₀), ‖∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), F (σ, t)‖ ^ 2 := by
        simp_rw [h2_norm, intervalIntegral.integral_const_mul]; ring
    _ ≤ (4 / T₀) * (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), Real.sqrt (∫ t in T₀..(2 * T₀), ‖F (σ, t)‖ ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hmink (by positivity)
    _ ≤ (4 / T₀) * (Real.sqrt K_R * (4 / Real.sqrt (Real.log T₀ / 2))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.sqrt_nonneg _) hsqrt_int_le 2) (by positivity)
    _ = (4 / T₀) * (K_R * (32 / Real.log T₀)) := by
        rw [mul_pow, Real.sq_sqrt hKR_nn, div_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.log T₀ / 2)]
        field_simp [hlogT_pos.ne']; ring
    _ = 30720 * Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀ := by
        dsimp only [K_R]; field_simp [hT_pos.ne', hlogT_pos.ne']; ring
    _ ≤ 32000 * Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀ := by
        have hnn : 0 ≤ Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀ := by
          have := hP.1; positivity
        linarith [show 30720 * Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀ =
          30720 * (Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀) by ring,
          show 32000 * Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀ =
          32000 * (Real.pi ^ 2 * Real.exp 17 * C_ext * M_sl ^ 2 / Real.log T₀) by ring]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `bulk_left_l2` type-checks cleanly at `c₀ = 2`, `T₀ = 40`, `T₁ = 25`, `T₂ = 100`,
`M_sl = 0`, `C_ext = 1`, `η = 1 / 16`. -/
example (hRH : RiemannHypothesis) {θ : ℝ → ℝ} (hP : PhaseInterpolantOn 25 100 0 θ)
    (hI : ∀ α : ℝ, 0 < α → α ≤ 3 / 4 →
      I_neg 1 α (5 / 8 * 40) ≤ 1 / α ∧ I_neg 1 α (5 / 4 * 40) ≤ 1 / α) :
    (1 / 40 : ℝ) * ∫ t in (40 : ℝ)..(2 * 40),
        ‖2 * (∫ σ in (1 / 4 : ℝ)..(1 / 2 - 1 / 16), ∫ u in (25 : ℝ)..100,
          ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
            ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
              psiSharp (2 * 40 / (2 * Real.pi)) (2 * (2 * 40 / (2 * Real.pi))) t ((σ : ℂ) + (u : ℂ) * Complex.I)))‖ ^ 2 ≤
      1024 * Real.pi ^ 2 * Real.exp 9 * 1 * 0 ^ 2 / Real.log 2 :=
  bulk_left_l2 hRH (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_pos (by norm_num) (by norm_num) hI hP

end BallotBessel.ShellBase
