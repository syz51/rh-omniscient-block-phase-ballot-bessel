/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart3a

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Large Values Part 3b (`T3D_MR_LargeValuesPart3b`)

Proves `rieszSum_vonMangoldt_shift_bound_rh`: contour shift of `∑ Λ(n) (1 - n/X) n^{-iu}`
from `σ = 2` to `σ = 3/4` under `RiemannHypothesis`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical Topology
open Complex Real MeasureTheory Filter
open OpenAI.PrimeGaps

lemma rh_zeta_logderiv_three_quarters_all (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ,
      ‖-deriv riemannZeta ((3 / 4 : ℝ) + (τ : ℂ) * I) / riemannZeta ((3 / 4 : ℝ) + (τ : ℂ) * I)‖ ≤
        C * Real.log (|τ| + 2) := by
  have hcont : ContinuousOn
      (fun τ : ℝ => -deriv riemannZeta ((3 / 4 : ℝ) + (τ : ℂ) * I) / riemannZeta ((3 / 4 : ℝ) + (τ : ℂ) * I))
      (Set.Icc (-4) 4) := by
    intro τ _
    set s₀ : ℂ := ((3 / 4 : ℝ) : ℂ) + (τ : ℂ) * I
    have hne1 : s₀ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₀] at this; norm_num at this
    have hnz : riemannZeta s₀ ≠ 0 := rh_zeta_ne_zero_of_half_lt_re hRH (by simp [s₀]; norm_num) hne1
    have hana : AnalyticAt ℂ riemannZeta s₀ :=
      (differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds hne1))
    have hcd : ContinuousAt (fun z : ℂ => -deriv riemannZeta z / riemannZeta z) s₀ :=
      (hana.deriv.continuousAt.neg).div hana.continuousAt hnz
    have hmap : Continuous (fun t : ℝ => ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (ContinuousAt.comp (g := fun z : ℂ => -deriv riemannZeta z / riemannZeta z)
      (f := fun t : ℝ => ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) hcd hmap.continuousAt).continuousWithinAt
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 40000 (max (2 * C₂) 1), by positivity, fun τ => ?_⟩
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (|τ| + 2) := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1' : Real.exp (1 / 2 : ℝ) ≤ |τ| + 2 := h1.trans (by linarith [abs_nonneg τ])
    have h2 := Real.log_le_log (Real.exp_pos _) h1'
    rwa [Real.log_exp] at h2
  by_cases hτ : 4 ≤ |τ|
  · have hb := rh_zeta_logderiv_bound hRH (σ := 3 / 4) (τ := τ) (by norm_num) (by norm_num) hτ
    rw [neg_div, norm_neg]
    have h15 : Real.log (15 * (|τ| + 2)) ≤ 9 * Real.log (|τ| + 2) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have hlog15 : Real.log 15 ≤ 4 := by
        have h15_le : (15 : ℝ) ≤ Real.exp 4 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h4 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
          rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith
        have hlg := Real.log_le_log (by norm_num) h15_le
        rwa [Real.log_exp] at hlg
      linarith
    calc ‖deriv riemannZeta ((3 / 4 : ℝ) + (τ : ℂ) * I) / riemannZeta ((3 / 4 : ℝ) + (τ : ℂ) * I)‖
        ≤ 4000 * Real.log (15 * (|τ| + 2)) := hb
      _ ≤ 40000 * Real.log (|τ| + 2) := by linarith
      _ ≤ max 40000 (max (2 * C₂) 1) * Real.log (|τ| + 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · push Not at hτ
    have hbd := hC₂ τ (abs_le.mp hτ.le)
    calc ‖-deriv riemannZeta ((3 / 4 : ℝ) + (τ : ℂ) * I) / riemannZeta ((3 / 4 : ℝ) + (τ : ℂ) * I)‖
        ≤ C₂ := hbd
      _ ≤ (2 * C₂) * (1 / 2) := by linarith
      _ ≤ max 40000 (max (2 * C₂) 1) * Real.log (|τ| + 2) := by
          have h1 : 2 * C₂ ≤ max 40000 (max (2 * C₂) 1) := le_trans (le_max_left _ _) (le_max_right _ _)
          have hnn : 0 ≤ max 40000 (max (2 * C₂) 1) := by positivity
          calc (2 * C₂) * (1 / 2) ≤ max 40000 (max (2 * C₂) 1) * (1 / 2) :=
                mul_le_mul_of_nonneg_right h1 (by norm_num)
            _ ≤ max 40000 (max (2 * C₂) 1) * Real.log (|τ| + 2) :=
                mul_le_mul_of_nonneg_left hlog_ge hnn

/-- Simple-pole residue of `-ζ'/ζ` at `s = 1`: `(s - 1) * (-ζ'(s) / ζ(s)) → 1` as `s →[≠] 1`. -/
lemma tendsto_neg_zeta_logderiv_residue_one :
    Filter.Tendsto (fun s : ℂ => (s - 1) * (-deriv riemannZeta s / riemannZeta s))
      (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)) := by
  let h : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
  have hh_diff : Differentiable ℂ h := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hh_eq : ∀ s : ℂ, s ≠ 1 → h s = (s - 1) * riemannZeta s := fun s hs => by
    simp only [h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
      DirichletCharacter.LFunction_modOne_eq]
  have hh_deriv_eq : ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      deriv h s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hloc : h =ᶠ[𝓝 s] fun z : ℂ => (z - 1) * riemannZeta z := by
      filter_upwards [isOpen_ne.mem_nhds hs] with z hz
      exact hh_eq z hz
    rw [hloc.deriv_eq]
    have hd1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hd2 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs).hasDerivAt
    have hmul := (hd1.mul hd2).deriv
    change deriv (fun z : ℂ => (z - 1) * riemannZeta z) s = riemannZeta s + (s - 1) * deriv riemannZeta s
    simpa [Pi.mul_def, one_mul] using hmul
  have hcont_dh : ContinuousAt (deriv h) 1 :=
    (hh_diff.analyticAt 1).deriv.continuousAt
  have hl1 : Filter.Tendsto (fun s : ℂ => (s - 1) * deriv h s) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun s : ℂ => (s - 1) * deriv h s) (𝓝 (1 : ℂ)) (𝓝 ((1 - 1) * deriv h 1)) :=
      (continuousAt_id.sub continuousAt_const).mul hcont_dh
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hl_sq : Filter.Tendsto (fun s : ℂ => -(s - 1) ^ 2 * deriv riemannZeta s)
      (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
    have hsub := riemannZeta_residue_one.sub hl1
    simp only [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hh_deriv_eq] with s hs
    rw [hs]; ring
  have hquot := hl_sq.div riemannZeta_residue_one one_ne_zero
  simp only [div_one] at hquot
  refine hquot.congr' ?_
  have hnz_ev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (s - 1) * riemannZeta s ≠ 0 :=
    riemannZeta_residue_one.eventually (isOpen_ne.mem_nhds one_ne_zero)
  filter_upwards [self_mem_nhdsWithin, hnz_ev] with s hs hnz
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hzr : riemannZeta s ≠ 0 := fun h0 => hnz (by simp [h0])
  simp only [Pi.div_apply]
  field_simp [hsm1, hzr]

/-- Helper: removable-singularity witness for `g(s) = X^s (-ζ'/ζ)(s + iu) / (s (s + 1))` at `p = 1 - iu`. -/
private lemma rieszLogDeriv_hol_rem (hRH : RiemannHypothesis) {X u : ℝ} (hX_pos : 0 < X) (R : ℝ) :
    let g : ℂ → ℂ := fun s => (X : ℂ) ^ s * ((-deriv riemannZeta (s + (u : ℂ) * I) / riemannZeta (s + (u : ℂ) * I)) / (s * (s + 1)))
    let p : ℂ := 1 - (u : ℂ) * I
    let A : ℂ := (X : ℂ) ^ p / (p * (p + 1))
    ∃ h : ℂ → ℂ,
      HolomorphicOn h (Rectangle (((3 / 4 : ℝ) : ℂ) - (R : ℂ) * I) (((2 : ℝ) : ℂ) + (R : ℂ) * I)) ∧
      Set.EqOn (g - fun s => A / (s - p)) h
        (Rectangle (((3 / 4 : ℝ) : ℂ) - (R : ℂ) * I) (((2 : ℝ) : ℂ) + (R : ℂ) * I) \ {p}) := by
  intro g p A
  let U : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re}
  let φ : ℂ → ℂ := fun z => (X : ℂ) ^ z / (z * (z + 1))
  let ψ : ℂ → ℂ := fun z => DirichletCharacter.LFunctionTrivChar₁ 1 (z + (u : ℂ) * I)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hp_in_U : p ∈ U := by change (1 / 2 : ℝ) < p.re; simp [p]; norm_num
  have hφ_diff : DifferentiableOn ℂ φ U := fun z hz => by
    have hz_pos : (1 / 2 : ℝ) < z.re := hz
    have hz0 : z ≠ 0 := fun h => by subst h; simp at hz_pos; norm_num at hz_pos
    have hz1 : z + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    exact ((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))).div
      (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1)))
      (mul_ne_zero hz0 hz1)).differentiableWithinAt
  have hψ_diff : Differentiable ℂ ψ := fun z =>
    DifferentiableAt.comp (g := DirichletCharacter.LFunctionTrivChar₁ 1) (f := fun w : ℂ => w + (u : ℂ) * I) z
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1 _) (differentiableAt_id.add (differentiableAt_const _))
  have hψ_nz : ∀ z ∈ U, ψ z ≠ 0 := fun z hz => by
    have hz_re : (1 / 2 : ℝ) < z.re := hz
    by_cases hzp : z = p
    · subst hzp
      have hp1 : p + (u : ℂ) * I = 1 := by simp [p]
      simp only [ψ, hp1, DirichletCharacter.LFunctionTrivChar₁, Function.update_self,
        Nat.primeFactors_one, Finset.prod_empty]
      exact one_ne_zero
    · have hne1 : z + (u : ℂ) * I ≠ 1 := fun h => hzp (by dsimp only [p]; linear_combination h)
      simp only [ψ, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne1,
        DirichletCharacter.LFunction_modOne_eq]
      exact mul_ne_zero (sub_ne_zero.mpr hne1)
        (rh_zeta_ne_zero_of_half_lt_re hRH (by simp; linarith) hne1)
  let h : ℂ → ℂ := fun z => dslope φ p z - φ z * (deriv ψ z / ψ z)
  have hh_diff : DifferentiableOn ℂ h U := by
    have h1 : DifferentiableOn ℂ (dslope φ p) U :=
      (Complex.differentiableOn_dslope (hU_open.mem_nhds hp_in_U)).mpr hφ_diff
    have h2 : DifferentiableOn ℂ (fun z => deriv ψ z / ψ z) U := fun z hz =>
      ((hψ_diff.analyticAt z).deriv.differentiableAt.div (hψ_diff z) (hψ_nz z hz)).differentiableWithinAt
    exact h1.sub (hφ_diff.mul h2)
  have hrect_sub : Rectangle (((3 / 4 : ℝ) : ℂ) - (R : ℂ) * I) (((2 : ℝ) : ℂ) + (R : ℂ) * I) ⊆ U := fun s hs => by
    have h1 := hs.1
    have hre1 : (((3 / 4 : ℝ) : ℂ) - (R : ℂ) * I).re = 3 / 4 := by simp
    have hre2 : (((2 : ℝ) : ℂ) + (R : ℂ) * I).re = 2 := by simp
    rw [hre1, hre2, Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 2)] at h1
    change (1 / 2 : ℝ) < s.re; linarith [h1.1]
  refine ⟨h, hh_diff.mono hrect_sub, fun s hs => ?_⟩
  have hsp : s ≠ p := fun h => hs.2 h
  have hne1 : s + (u : ℂ) * I ≠ 1 := fun h => hsp (by dsimp only [p]; linear_combination h)
  have hψ_loc : ψ =ᶠ[𝓝 s] fun z : ℂ => (z - p) * riemannZeta (z + (u : ℂ) * I) := by
    filter_upwards [isOpen_ne.mem_nhds hsp] with z hz
    have hzne1 : z + (u : ℂ) * I ≠ 1 := fun h => hz (by dsimp only [p]; linear_combination h)
    have hzsp : z - p = (z + (u : ℂ) * I) - 1 := by simp [p]; ring
    simp only [ψ, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hzne1,
      DirichletCharacter.LFunction_modOne_eq, hzsp]
  have hderiv_ψ : deriv ψ s = riemannZeta (s + (u : ℂ) * I) + (s - p) * deriv riemannZeta (s + (u : ℂ) * I) := by
    rw [hψ_loc.deriv_eq]
    have hd1 : HasDerivAt (fun z : ℂ => z - p) 1 s := (hasDerivAt_id s).sub_const p
    have hd2 : HasDerivAt (fun z : ℂ => riemannZeta (z + (u : ℂ) * I)) (deriv riemannZeta (s + (u : ℂ) * I)) s := by
      have h1 : HasDerivAt (riemannZeta ∘ fun z : ℂ => z + (u : ℂ) * I)
          (deriv riemannZeta (s + (u : ℂ) * I) * 1) s :=
        (differentiableAt_riemannZeta hne1).hasDerivAt.comp s ((hasDerivAt_id s).add_const ((u : ℂ) * I))
      simpa only [Function.comp_def, mul_one] using h1
    have hmul := (hd1.mul hd2).deriv
    change deriv (fun z : ℂ => (z - p) * riemannZeta (z + (u : ℂ) * I)) s = _
    simpa only [Pi.mul_def, one_mul] using hmul
  have hψ_s : ψ s = (s - p) * riemannZeta (s + (u : ℂ) * I) := hψ_loc.self_of_nhds
  have hsp_ne : s - p ≠ 0 := sub_ne_zero.mpr hsp
  have hs_re : (1 / 2 : ℝ) < s.re := hrect_sub hs.1
  have hζ_ne : riemannZeta (s + (u : ℂ) * I) ≠ 0 :=
    rh_zeta_ne_zero_of_half_lt_re hRH (by simp; linarith) hne1
  change g s - A / (s - p) = dslope φ p s - φ s * (deriv ψ s / ψ s)
  rw [dslope_of_ne φ hsp, slope_def_field, hderiv_ψ, hψ_s]
  dsimp only [g, φ, A]
  field_simp [hsp_ne, hζ_ne]
  ring

/-- Helper: differentiability of `g(s) = X^s (-ζ'/ζ)(s + iu) / (s (s + 1))` away from `0, -1, 1 - iu`. -/
private lemma differentiableAt_rieszLogDeriv (hRH : RiemannHypothesis) {X u : ℝ} (hX_pos : 0 < X)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (hs_re : (1 / 2 : ℝ) < s.re) (hne1 : s + (u : ℂ) * I ≠ 1) :
    DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z *
      ((-deriv riemannZeta (z + (u : ℂ) * I) / riemannZeta (z + (u : ℂ) * I)) / (z * (z + 1)))) s := by
  have hnz : riemannZeta (s + (u : ℂ) * I) ≠ 0 :=
    rh_zeta_ne_zero_of_half_lt_re hRH (by simp; linarith) hne1
  have hana := differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds hne1)
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))
  have hd2_base : DifferentiableAt ℂ (fun w : ℂ => -deriv riemannZeta w / riemannZeta w) (s + (u : ℂ) * I) :=
    (hana.deriv.differentiableAt.neg).div hana.differentiableAt hnz
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => -deriv riemannZeta (z + (u : ℂ) * I) / riemannZeta (z + (u : ℂ) * I)) s :=
    DifferentiableAt.comp (g := fun w : ℂ => -deriv riemannZeta w / riemannZeta w)
      (f := fun z : ℂ => z + (u : ℂ) * I) s hd2_base (differentiableAt_id.add (differentiableAt_const _))
  have hd3 : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
  exact hd1.mul (hd2.div hd3 (mul_ne_zero hs0 hs1))

/-- **RH Contour-Shifted Riesz-Mellin Bound for `vonMangoldt` (`σ = 3/4`):**
Under `RiemannHypothesis`, `‖∑_{n ≤ X} Λ(n) (1 - n/X) n^{-iu}‖ ≤ C * (X / (1 + u^2) + X^{3/4} * log(|u| + 2))`. -/
theorem rieszSum_vonMangoldt_shift_bound_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ℝ,
      ‖rieszSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)) X‖ ≤
        C * (X / (1 + u ^ 2) + X ^ (3 / 4 : ℝ) * Real.log (|u| + 2)) := by
  obtain ⟨Cld, hCld, hld34⟩ := rh_zeta_logderiv_three_quarters_all hRH
  have hI_int : Integrable (fun y : ℝ => (1 + Real.log (|y| + 2)) / ((3 / 4 : ℝ) ^ 2 + y ^ 2)) := by
    have hdom : ∀ y : ℝ, (1 + Real.log (|y| + 2)) / ((3 / 4 : ℝ) ^ 2 + y ^ 2) ≤
        40 * decayMajorant y := fun y => by
      have hlog_le : 1 + Real.log (|y| + 2) ≤ 5 * (1 + |y|) ^ (1 / 2 : ℝ) := by
        have h1 : Real.log (|y| + 2) ≤ 2 * (|y| + 2) ^ (1 / 2 : ℝ) := by
          have hp : 0 < (|y| + 2) ^ (1 / 2 : ℝ) := by positivity
          have hl := Real.log_le_sub_one_of_pos hp
          rw [Real.log_rpow (by positivity)] at hl; linarith
        have h2 : (|y| + 2) ^ (1 / 2 : ℝ) ≤ 2 * (1 + |y|) ^ (1 / 2 : ℝ) := by
          calc (|y| + 2) ^ (1 / 2 : ℝ) ≤ (2 * (1 + |y|)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg y]) (by norm_num)
            _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (1 + |y|) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ 2 * (1 + |y|) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right
                (by calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    _ = 2 := Real.rpow_one 2) (by positivity)
        have h3 : (1 : ℝ) ≤ (1 + |y|) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg y]) (by norm_num)
        linarith
      have h2 : (1 / 8 : ℝ) * (1 + |y|) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 + y ^ 2 := by
        have : |y| ^ 2 = y ^ 2 := sq_abs y
        nlinarith [sq_nonneg (|y| - 1), abs_nonneg y]
      have h3 : 40 * decayMajorant y = 5 * (1 + |y|) ^ (1 / 2 : ℝ) / ((1 / 8 : ℝ) * (1 + |y|) ^ 2) := by
        dsimp only [decayMajorant]
        have hp : 0 < 1 + |y| := by positivity
        symm
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_natCast (1 + |y|) 2, ← Real.rpow_neg hp.le]
        push_cast
        rw [show 5 * (1 + |y|) ^ (1 / 2 : ℝ) * ((1 / 8 : ℝ)⁻¹ * (1 + |y|) ^ (-(2 : ℝ))) =
            40 * ((1 + |y|) ^ (1 / 2 : ℝ) * (1 + |y|) ^ (-(2 : ℝ))) by norm_num; ring,
          ← Real.rpow_add hp]
        norm_num
      rw [h3]
      exact div_le_div₀ (by positivity) hlog_le (by positivity) h2
    refine (decayMajorant_integrable.const_mul 40).mono'
      (((continuous_const.add ((continuous_abs.add continuous_const).log
        (fun y => ne_of_gt (show (0 : ℝ) < |y| + 2 by positivity))))).div
        (continuous_const.add (continuous_pow 2))
        (fun y => ne_of_gt (show (0 : ℝ) < (3 / 4 : ℝ) ^ 2 + y ^ 2 by positivity))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (by linarith [Real.log_nonneg (by linarith [abs_nonneg y] : (1 : ℝ) ≤ |y| + 2)]) (by positivity))]
    exact hdom y
  set I₀ : ℝ := ∫ y : ℝ, (1 + Real.log (|y| + 2)) / ((3 / 4 : ℝ) ^ 2 + y ^ 2)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun y =>
    div_nonneg (by linarith [Real.log_nonneg (by linarith [abs_nonneg y] : (1 : ℝ) ≤ |y| + 2)]) (by positivity)
  refine ⟨1 + 2 * Cld * (I₀ + 1), by positivity, fun X hX u => ?_⟩
  have hX_pos : 0 < X := by linarith
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)
  have ha_sum : LSeriesSummable a (2 : ℂ) := by
    have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by simp)
    refine hΛ.norm.of_norm_bounded fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, a, norm_div, norm_mul, Complex.norm_real,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hre : (-(u : ℂ) * I).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
  have hL_eq : ∀ s : ℂ, 1 < s.re → LSeries a s = -deriv riemannZeta (s + (u : ℂ) * I) / riemannZeta (s + (u : ℂ) * I) := by
    intro s hs
    have hre_sh : 1 < (s + (u : ℂ) * I).re := by simp [hs]
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre_sh]
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, a]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
        show -(u : ℂ) * I = -((u : ℂ) * I) by ring, Complex.cpow_neg]
      ring
  have hm := rieszSum_mellinInv (σ := 2) (x := X) (by norm_num) hX_pos a ha_sum
  rw [← hm, mellinInv_inv_eq hX_pos]
  let g : ℂ → ℂ := fun s => (X : ℂ) ^ s * ((-deriv riemannZeta (s + (u : ℂ) * I) / riemannZeta (s + (u : ℂ) * I)) / (s * (s + 1)))
  have hrew_int : ∫ y : ℝ, (X : ℂ) ^ (((2 : ℝ) : ℂ) + (y : ℂ) * I) *
        (LSeries a (((2 : ℝ) : ℂ) + (y : ℂ) * I) / ((((2 : ℝ) : ℂ) + (y : ℂ) * I) * (((2 : ℝ) : ℂ) + (y : ℂ) * I + 1))) =
      ∫ y : ℝ, g (((2 : ℝ) : ℂ) + (y : ℂ) * I) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by
      dsimp only [g]; rw [hL_eq _ (by simp)])
  rw [hrew_int]
  let p : ℂ := 1 - (u : ℂ) * I
  let A : ℂ := (X : ℂ) ^ p / (p * (p + 1))
  have hp_re : 3 / 4 < p.re ∧ p.re < 2 := by simp [p]; norm_num
  have hhol_rem : ∀ R : ℝ, |p.im| + 1 ≤ R →
      ∃ h : ℂ → ℂ,
        HolomorphicOn h (Rectangle (((3 / 4 : ℝ) : ℂ) - (R : ℂ) * I) (((2 : ℝ) : ℂ) + (R : ℂ) * I)) ∧
        Set.EqOn (g - fun s => A / (s - p)) h
          (Rectangle (((3 / 4 : ℝ) : ℂ) - (R : ℂ) * I) (((2 : ℝ) : ℂ) + (R : ℂ) * I) \ {p}) :=
    fun R _ => rieszLogDeriv_hol_rem hRH hX_pos R
  have hint2 : Integrable (fun y : ℝ => g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hcont : Continuous (fun y : ℝ => g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      set s₀ : ℂ := ((2 : ℝ) : ℂ) + (y : ℂ) * I
      have hne1 : s₀ + (u : ℂ) * I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp [s₀] at this
      have hne0 : s₀ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₀] at this
      have hne1' : s₀ + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₀] at this; norm_num at this
      have hdg : DifferentiableAt ℂ g s₀ :=
        differentiableAt_rieszLogDeriv hRH hX_pos hne0 hne1' (by simp [s₀]; norm_num) hne1
      have hmap : Continuous (fun t : ℝ => ((2 : ℝ) : ℂ) + (t : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ContinuousAt.comp (g := g) (f := fun t : ℝ => ((2 : ℝ) : ℂ) + (t : ℂ) * I) hdg.continuousAt hmap.continuousAt
    let B₂ : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖
    refine ((rieszDenominator_verticalIntegrable (σ := 2) (by norm_num)).norm.const_mul (X ^ 2 * B₂)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [g]
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre2 : (((2 : ℝ) : ℂ) + (y : ℂ) * I).re = 2 := by simp
    have hld2 : ‖-deriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I) / riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I)‖ ≤ B₂ := by
      rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp)]
      have hs2 := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I) (by simp)
      refine (norm_tsum_le_tsum_norm hs2.norm).trans (le_of_eq ?_)
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        have : (((2 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I).re = (2 : ℂ).re := by simp
        rw [this]
    rw [hre2, Real.rpow_two]
    calc X ^ 2 * (‖-deriv riemannZeta _ / riemannZeta _‖ / _)
        ≤ X ^ 2 * (B₂ / _) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hld2 (norm_nonneg _)) (sq_nonneg X)
      _ = X ^ 2 * B₂ * ‖1 / ((((2 : ℝ) : ℂ) + (y : ℂ) * I) * (((2 : ℝ) : ℂ) + (y : ℂ) * I + 1))‖ := by
          rw [norm_div, norm_one]; ring
  have h34_pt : ∀ y : ℝ, ‖g (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      2 * Cld * X ^ (3 / 4 : ℝ) * Real.log (|u| + 2) *
        ((1 + Real.log (|y| + 2)) / ((3 / 4 : ℝ) ^ 2 + y ^ 2)) := fun y => by
    dsimp only [g]
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre : (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I).re = 3 / 4 := by simp
    rw [hre, show ((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I + (u : ℂ) * I = ((3 / 4 : ℝ) : ℂ) + ((y + u : ℝ) : ℂ) * I by push_cast; ring]
    have hld := hld34 (y + u)
    have hlog_sub : Real.log (|y + u| + 2) ≤ 2 * Real.log (|u| + 2) * (1 + Real.log (|y| + 2)) := by
      have hprod : |y + u| + 2 ≤ (|u| + 2) * (|y| + 2) := by nlinarith [abs_add_le y u, abs_nonneg y, abs_nonneg u]
      have hl1 : Real.log (|y + u| + 2) ≤ Real.log (|u| + 2) + Real.log (|y| + 2) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) hprod
      have hlu : (1 / 2 : ℝ) ≤ Real.log (|u| + 2) := by
        have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have := Real.exp_one_lt_d9
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have h1' : Real.exp (1 / 2 : ℝ) ≤ |u| + 2 := h1.trans (by linarith [abs_nonneg u])
        have h2 := Real.log_le_log (Real.exp_pos _) h1'
        rwa [Real.log_exp] at h2
      have hly : 0 ≤ Real.log (|y| + 2) := Real.log_nonneg (by linarith [abs_nonneg y])
      nlinarith
    have hlu_nn : 0 ≤ Real.log (|u| + 2) := Real.log_nonneg (by linarith [abs_nonneg u])
    have hly_nn : 0 ≤ Real.log (|y| + 2) := Real.log_nonneg (by linarith [abs_nonneg y])
    have hden := norm_s_mul_s_add_one_ge (σ := 3 / 4) (y := y) (by norm_num)
    calc X ^ (3 / 4 : ℝ) * (‖-deriv riemannZeta _ / riemannZeta _‖ / _)
        ≤ X ^ (3 / 4 : ℝ) * ((Cld * (2 * Real.log (|u| + 2) * (1 + Real.log (|y| + 2)))) / ((3 / 4 : ℝ) ^ 2 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (hld.trans (mul_le_mul_of_nonneg_left hlog_sub hCld.le))
            (by positivity) hden) (by positivity)
      _ = 2 * Cld * X ^ (3 / 4 : ℝ) * Real.log (|u| + 2) *
            ((1 + Real.log (|y| + 2)) / ((3 / 4 : ℝ) ^ 2 + y ^ 2)) := by ring
  have hint34 : Integrable (fun y : ℝ => g (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hcont : Continuous (fun y : ℝ => g (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      set s₀ : ℂ := ((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I
      have hne1 : s₀ + (u : ℂ) * I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp [s₀] at this; norm_num at this
      have hne0 : s₀ ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [s₀] at this
      have hne1' : s₀ + 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [s₀] at this; norm_num at this
      have hdg : DifferentiableAt ℂ g s₀ :=
        differentiableAt_rieszLogDeriv hRH hX_pos hne0 hne1' (by simp [s₀]; norm_num) hne1
      have hmap : Continuous (fun t : ℝ => ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ContinuousAt.comp (g := g) (f := fun t : ℝ => ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) hdg.continuousAt hmap.continuousAt
    exact (hI_int.const_mul _).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall h34_pt)
  have hH_zero : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Filter.Tendsto (fun R : ℝ => HIntegral g (3 / 4) 2 (sgn * R)) Filter.atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun R : ℝ => 400000 * X ^ 2 / R) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (|u| + 6)] with R hR
      have hR_pos : 0 < R := by linarith [abs_nonneg u]
      have hpt : ∀ x ∈ Set.uIcc (3 / 4 : ℝ) 2, ‖g ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 200000 * X ^ 2 / R := by
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 2)] at hx
        dsimp only [g]
        rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
        have hre : ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I).re = x := by simp
        have hsabs : |sgn * R| = R := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR_pos]
        have habs_im : 4 ≤ |sgn * R + u| ∧ |sgn * R + u| ≤ 2 * R := by
          have h1 := abs_sub_abs_le_abs_sub (sgn * R) (-u)
          rw [sub_neg_eq_add, abs_neg, hsabs] at h1
          have h2 := abs_add_le (sgn * R) u
          rw [hsabs] at h2
          exact ⟨by linarith, by linarith⟩
        rw [show (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + (u : ℂ) * I = (x : ℂ) + ((sgn * R + u : ℝ) : ℂ) * I by push_cast; ring,
          neg_div, norm_neg]
        have hld_b := rh_zeta_logderiv_bound hRH hx.1 hx.2 habs_im.1
        have hlog_R : Real.log (15 * (|sgn * R + u| + 2)) ≤ 50 * R := by
          have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 15 * (|sgn * R + u| + 2))
          linarith [habs_im.2]
        have hden : R ^ 2 ≤ ‖((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) * ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + 1)‖ := by
          have h1 : R ≤ ‖(x : ℂ) + ((sgn * R : ℝ) : ℂ) * I‖ := by
            have := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)
            simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at this
            linarith
          have h2 : R ≤ ‖(x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + 1‖ := by
            have := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I + 1)
            simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add, one_im] at this
            linarith
          rw [norm_mul, sq]; exact mul_le_mul h1 h2 hR_pos.le (norm_nonneg _)
        have hX_pow : X ^ x ≤ X ^ 2 := by
          calc X ^ x ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hx.2
            _ = X ^ 2 := Real.rpow_two X
        rw [hre]
        calc X ^ x * (‖deriv riemannZeta _ / riemannZeta _‖ / _)
            ≤ X ^ 2 * ((4000 * (50 * R)) / R ^ 2) :=
              mul_le_mul hX_pow (div_le_div₀ (by positivity) (hld_b.trans (by linarith)) (sq_pos_of_pos hR_pos) hden)
                (by positivity) (sq_nonneg X)
          _ = 200000 * X ^ 2 / R := by field_simp [hR_pos.ne']; ring
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hpt x (Set.uIoc_subset_uIcc hx))
      dsimp only [HIntegral]
      calc ‖∫ x in (3 / 4 : ℝ)..(2 : ℝ), g ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖
          ≤ (200000 * X ^ 2 / R) * |(2 : ℝ) - 3 / 4| := hbd
        _ ≤ (200000 * X ^ 2 / R) * 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [abs_of_nonneg (by norm_num)]; norm_num
        _ = 400000 * X ^ 2 / R := by ring
    · have h0 := tendsto_inv_atTop_zero.const_mul (400000 * X ^ 2)
      simpa [div_eq_mul_inv] using h0
  have hshift := vertical_integral_shift_simple_pole (g := g) (σ₀ := 3 / 4) (σ₁ := 2) (p := p) (A := A)
    hp_re.1 hp_re.2 hhol_rem hint34 hint2 (by simpa using hH_zero 1 (Or.inl rfl))
    (by simpa using hH_zero (-1) (Or.inr rfl))
  rw [hshift]
  have hA_norm : ‖A‖ ≤ X / (1 + u ^ 2) := by
    dsimp only [A]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hpre : p.re = 1 := by simp [p]
    have hden : 1 + u ^ 2 ≤ ‖p * (p + 1)‖ := by
      have hp_eq : p = ((1 : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * I := by simp [p]; ring
      rw [hp_eq]
      simpa [neg_sq] using norm_s_mul_s_add_one_ge (σ := 1) (y := -u) zero_lt_one
    rw [hpre, Real.rpow_one]
    exact div_le_div_of_nonneg_left hX_pos.le (by positivity) hden
  have h34_int : ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, g (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      2 * Cld * I₀ * X ^ (3 / 4 : ℝ) * Real.log (|u| + 2) := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hinv_le1 : 1 / (2 * Real.pi) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
    have hint_le : ‖∫ y : ℝ, g (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        2 * Cld * X ^ (3 / 4 : ℝ) * Real.log (|u| + 2) * I₀ := by
      calc ‖∫ y : ℝ, g (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖
          ≤ ∫ y : ℝ, ‖g (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, 2 * Cld * X ^ (3 / 4 : ℝ) * Real.log (|u| + 2) *
              ((1 + Real.log (|y| + 2)) / ((3 / 4 : ℝ) ^ 2 + y ^ 2)) :=
            integral_mono hint34.norm (hI_int.const_mul _) h34_pt
        _ = 2 * Cld * X ^ (3 / 4 : ℝ) * Real.log (|u| + 2) * I₀ := integral_const_mul _ _
    calc 1 / (2 * Real.pi) * ‖∫ y : ℝ, g (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ 1 * (2 * Cld * X ^ (3 / 4 : ℝ) * Real.log (|u| + 2) * I₀) :=
          mul_le_mul hinv_le1 hint_le (norm_nonneg _) zero_le_one
      _ = 2 * Cld * I₀ * X ^ (3 / 4 : ℝ) * Real.log (|u| + 2) := by ring
  calc ‖A + (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, g (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖
      ≤ ‖A‖ + ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, g (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ := norm_add_le _ _
    _ ≤ X / (1 + u ^ 2) + 2 * Cld * I₀ * X ^ (3 / 4 : ℝ) * Real.log (|u| + 2) := by linarith
    _ ≤ (1 + 2 * Cld * (I₀ + 1)) * (X / (1 + u ^ 2) + X ^ (3 / 4 : ℝ) * Real.log (|u| + 2)) := by
        have h1 : 0 ≤ X / (1 + u ^ 2) := by positivity
        have h2 : 0 ≤ X ^ (3 / 4 : ℝ) * Real.log (|u| + 2) :=
          mul_nonneg (by positivity) (Real.log_nonneg (by linarith [abs_nonneg u]))
        have hp1 : 0 ≤ (2 * Cld * (I₀ + 1)) * (X / (1 + u ^ 2)) := mul_nonneg (by positivity) h1
        have hp2 : 0 ≤ (1 + 2 * Cld) * (X ^ (3 / 4 : ℝ) * Real.log (|u| + 2)) := mul_nonneg (by positivity) h2
        linarith

/-- Non-vacuity witness for `T3D_MR_LargeValuesPart3b`. -/
example : ∑ t ∈ ({0, 1, 2} : Finset ℝ), (1 : ℝ) / (1 + (t - 0) ^ 2) ≤ 10 :=
  sum_inv_one_add_sq_well_spaced {0, 1, 2} 0 (by
    intro t₁ ht₁ t₂ ht₂ hne
    simp at ht₁ ht₂
    rcases ht₁ with rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | norm_num)

end HardGapBarrier1.ShellLowerBound
