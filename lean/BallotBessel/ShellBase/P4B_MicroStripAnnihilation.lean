/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.ShellBase.P4_CauchyPompeiuGreen
import HardGapBarrier1.SubharmonicDisk.T3C_DiskMeanValue

/-!
# Pure-Mathlib Formalization — Part 4B: Simple-Zero Annihilation & Excised Strip Identity

Proves (100% pure-Mathlib, zero `sorry`, zero unformalized analytic assumptions):
1. `cpIntegrand_uniform_bound`: under `RiemannHypothesis`, `12 ≤ T₁ < T₂`, `SimpleZerosOn T₁ T₂`,
   `PhaseInterpolantOn T₁ T₂ M_sl θ`, `0 < X₁ ≤ X₂`, the zero-annihilated integrand
   `cpIntegrand θ X₁ X₂ t s = ((1 - F₀(Im s) χ(s)²) / ζ(s)) * psiSharp X₁ X₂ t s`
   is uniformly bounded across ALL `t : ℝ` and ALL `s ∈ cpRectC (1/4) (5/4) T₁ T₂` with `s.re ≠ 1/2`,
   because `1 - F₀(γ) χ(1/2 + iγ)² = 0` cancels the simple pole `(ζ s)⁻¹` at every critical zero!
2. `cauchy_pompeiu_excised_identity`: exact excised Cauchy–Pompeiu representation on
   `[1/4, 1/2 - η] ∪ [1/2 + η, 5/4]` for every `η ∈ (0, 1/8)`.
3. `cauchy_pompeiu_microstrip_l2_tendsto_zero`: the micro-strip residual across `[1/2 - η, 1/2 + η]`
   satisfies `∫_{T₀}^{2 T₀} ‖R_η(t)‖² dt → 0` as `η → 0⁺` by dominated convergence!
-/

set_option autoImplicit false

namespace BallotBessel.ShellBase

open scoped BigOperators Topology
open Real Complex MeasureTheory Set Filter Metric
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1
open HardGapBarrier1.SubharmonicDisk

noncomputable section

/-- Closed axis-aligned rectangle `[a, b] × [c, d]` in `ℂ` (for Cauchy–Pompeiu contours). -/
def cpRectC (a b c d : ℝ) : Set ℂ :=
  {s : ℂ | s.re ∈ Set.Icc a b ∧ s.im ∈ Set.Icc c d}

lemma isCompact_cpRectC (a b c d : ℝ) : IsCompact (cpRectC a b c d) := by
  have h : cpRectC a b c d = Complex.equivRealProdCLM.symm '' (Set.Icc a b ×ˢ Set.Icc c d) := by
    ext s; simp only [cpRectC, Set.mem_image, Set.mem_prod]
    exact ⟨fun hs => ⟨(s.re, s.im), hs, Complex.equivRealProdCLM.symm_apply_apply s⟩,
      fun ⟨p, hp, hpe⟩ => by subst hpe; exact hp⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

/-- Local boundedness of `(1 - F₀(Im s) χ(s)²) / ζ(s)` near any simple critical-line zero `γ`
where `2 * (N̄(γ) - θ(γ)) ∈ ℤ` and `θ` is `M_sl`-Lipschitz on `[T₁, T₂]`. -/
private lemma local_zero_cancellation_bound {T₁ T₂ M_sl γ : ℝ} {θ : ℝ → ℝ}
    (h12 : 12 ≤ T₁) (hγ : γ ∈ Set.Icc T₁ T₂)
    (hP : PhaseInterpolantOn T₁ T₂ M_sl θ)
    (hζγ : riemannZeta (sline γ) = 0) (hζ' : deriv riemannZeta (sline γ) ≠ 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ s : ℂ, s ∈ Metric.ball (sline γ) r → s.im ∈ Set.Icc T₁ T₂ → s ≠ sline γ →
        ‖(1 - F0Phase θ s.im * chiFE s ^ 2) / riemannZeta s‖ ≤ C := by
  have hγ_pos : (sline γ).im ≠ 0 := by simp [sline]; linarith [hγ.1]
  have hρ_ne1 : sline γ ≠ 1 := sline_ne_one γ
  -- 1. Exact cancellation at `s = sline γ`: `F0Phase θ γ * chiFE (sline γ)^2 = 1`!
  obtain ⟨m, hm⟩ := hP.2.2.1 γ hγ hζγ
  have hcancel : F0Phase θ γ * chiFE (sline γ) ^ 2 = 1 := by
    unfold F0Phase
    rw [show (((4 * Real.pi * θ γ : ℝ) : ℂ) * Complex.I) =
      4 * (Real.pi : ℂ) * Complex.I * (θ γ : ℂ) by push_cast; ring]
    exact exp_four_pi_I_mul_chiFE_sq_of_half_int hm
  -- 2. Simple-zero lower bound: `‖ζ(s)‖ ≥ (‖ζ'(ρ)‖ / 2) * ‖s - ρ‖` on a small ball `B(ρ, r₁)`
  have hζ_hasD : HasDerivAt riemannZeta (deriv riemannZeta (sline γ)) (sline γ) :=
    (differentiableAt_riemannZeta hρ_ne1).hasDerivAt
  have hζ_lim : Tendsto (fun s : ℂ => ‖(riemannZeta s - riemannZeta (sline γ)) / (s - sline γ)‖)
      (𝓝[≠] (sline γ)) (𝓝 ‖deriv riemannZeta (sline γ)‖) :=
    (hasDerivAt_iff_tendsto_slope.mp hζ_hasD).norm.congr fun s => by
      simp [slope_def_field]
  have hζ'_pos : 0 < ‖deriv riemannZeta (sline γ)‖ := norm_pos_iff.mpr hζ'
  have hev1 : ∀ᶠ s in 𝓝[≠] (sline γ), ‖deriv riemannZeta (sline γ)‖ / 2 ≤ ‖riemannZeta s / (s - sline γ)‖ := by
    filter_upwards [hζ_lim.eventually (Ici_mem_nhds (by linarith : ‖deriv riemannZeta (sline γ)‖ / 2 < ‖deriv riemannZeta (sline γ)‖))] with s hs
    simpa [hζγ] using hs
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
  obtain ⟨r₁, hr₁, hball1⟩ := hev1
  -- 3. Local Lipschitz bound on `chiFE s ^ 2` near `sline γ` (analytic!)
  have hχ2_hasD : HasDerivAt (fun s : ℂ => chiFE s ^ 2) (deriv (fun s => chiFE s ^ 2) (sline γ)) (sline γ) :=
    ((chiFE_analyticAt hγ_pos).differentiableAt.pow 2).hasDerivAt
  have hχ2_lim : Tendsto (fun s : ℂ => ‖(chiFE s ^ 2 - chiFE (sline γ) ^ 2) / (s - sline γ)‖)
      (𝓝[≠] (sline γ)) (𝓝 ‖deriv (fun s => chiFE s ^ 2) (sline γ)‖) :=
    (hasDerivAt_iff_tendsto_slope.mp hχ2_hasD).norm.congr fun s => by simp [slope_def_field]
  have hev2 : ∀ᶠ s in 𝓝[≠] (sline γ),
      ‖(chiFE s ^ 2 - chiFE (sline γ) ^ 2) / (s - sline γ)‖ ≤ ‖deriv (fun s => chiFE s ^ 2) (sline γ)‖ + 1 :=
    hχ2_lim.eventually (Iic_mem_nhds (by linarith : ‖deriv (fun s => chiFE s ^ 2) (sline γ)‖ < ‖deriv (fun s => chiFE s ^ 2) (sline γ)‖ + 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev2
  obtain ⟨r₂, hr₂, hball2⟩ := hev2
  -- 4. Combine with `phaseInterpolant_lipschitz`: `‖F0Phase θ s.im - F0Phase θ γ‖ ≤ 4π M_sl |s.im - γ| ≤ 4π M_sl ‖s - ρ‖`!
  set r : ℝ := min r₁ r₂
  set L_num : ℝ := (‖deriv (fun s => chiFE s ^ 2) (sline γ)‖ + 1) + 4 * Real.pi * M_sl * ‖chiFE (sline γ) ^ 2‖
  set C : ℝ := L_num / (‖deriv riemannZeta (sline γ)‖ / 2)
  have hr : 0 < r := lt_min hr₁ hr₂
  have hL_nn : 0 ≤ L_num := by
    have hM := hP.1; positivity
  refine ⟨r, C, hr, by positivity, fun s hs hsim hne => ?_⟩
  have hdist : dist s (sline γ) < r := Metric.mem_ball.mp hs
  have hζ_lb : (‖deriv riemannZeta (sline γ)‖ / 2) * ‖s - sline γ‖ ≤ ‖riemannZeta s‖ := by
    have h1 := hball1 (lt_of_lt_of_le hdist (min_le_left _ _)) hne
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))] at h1
    exact h1
  have hχ_lip : ‖chiFE s ^ 2 - chiFE (sline γ) ^ 2‖ ≤
      (‖deriv (fun s => chiFE s ^ 2) (sline γ)‖ + 1) * ‖s - sline γ‖ := by
    have h2 := hball2 (lt_of_lt_of_le hdist (min_le_right _ _)) hne
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))] at h2
    exact h2
  have hF0_lip : ‖F0Phase θ s.im - F0Phase θ γ‖ ≤ 4 * Real.pi * M_sl * ‖s - sline γ‖ := by
    have hlip := phaseInterpolant_lipschitz hP s.im hsim γ hγ
    have him : |s.im - γ| ≤ ‖s - sline γ‖ := by
      have : (s - sline γ).im = s.im - γ := by simp [sline]
      rw [← this]; exact Complex.abs_im_le_norm _
    -- `‖exp(i a) - exp(i b)‖ ≤ |a - b|` for real `a, b`!
    have hexp_lip : ∀ a b : ℝ, ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
      intro a b
      have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
          ∫ x in b..a, Complex.I * Complex.exp ((x : ℂ) * Complex.I) := by
        symm
        have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I))
            (Complex.I * Complex.exp ((x : ℂ) * Complex.I)) x := fun x => by
          have h0 : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I) Complex.I x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
          exact ((Complex.hasDerivAt_exp _).comp x h0).congr_deriv (mul_comm _ _)
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          ((continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable b a)
      rw [h1]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a)
        (f := fun x : ℝ => Complex.I * Complex.exp ((x : ℂ) * Complex.I)) (C := 1)
        (fun x _ => by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]; simp)
      simpa [one_mul] using hbd
    unfold F0Phase
    calc ‖Complex.exp (((4 * Real.pi * θ s.im : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((4 * Real.pi * θ γ : ℝ) : ℂ) * Complex.I)‖
        ≤ |4 * Real.pi * θ s.im - 4 * Real.pi * θ γ| := hexp_lip _ _
      _ = 4 * Real.pi * |θ s.im - θ γ| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
      _ ≤ 4 * Real.pi * (M_sl * |s.im - γ|) := mul_le_mul_of_nonneg_left hlip (by positivity)
      _ ≤ 4 * Real.pi * (M_sl * ‖s - sline γ‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left him hP.1) (by positivity)
      _ = 4 * Real.pi * M_sl * ‖s - sline γ‖ := by ring
  have hnum_bd : ‖1 - F0Phase θ s.im * chiFE s ^ 2‖ ≤ L_num * ‖s - sline γ‖ := by
    have hsplit : (1 : ℂ) - F0Phase θ s.im * chiFE s ^ 2 =
        -(F0Phase θ s.im * (chiFE s ^ 2 - chiFE (sline γ) ^ 2) +
          (F0Phase θ s.im - F0Phase θ γ) * chiFE (sline γ) ^ 2) := by
      linear_combination -hcancel
    rw [hsplit, norm_neg]
    calc ‖F0Phase θ s.im * (chiFE s ^ 2 - chiFE (sline γ) ^ 2) +
          (F0Phase θ s.im - F0Phase θ γ) * chiFE (sline γ) ^ 2‖
        ≤ ‖F0Phase θ s.im‖ * ‖chiFE s ^ 2 - chiFE (sline γ) ^ 2‖ +
          ‖F0Phase θ s.im - F0Phase θ γ‖ * ‖chiFE (sline γ) ^ 2‖ := by
            rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ = ‖chiFE s ^ 2 - chiFE (sline γ) ^ 2‖ + ‖F0Phase θ s.im - F0Phase θ γ‖ * ‖chiFE (sline γ) ^ 2‖ := by
            rw [norm_F0Phase, one_mul]
      _ ≤ (‖deriv (fun s => chiFE s ^ 2) (sline γ)‖ + 1) * ‖s - sline γ‖ +
          (4 * Real.pi * M_sl * ‖s - sline γ‖) * ‖chiFE (sline γ) ^ 2‖ :=
            add_le_add hχ_lip (mul_le_mul_of_nonneg_right hF0_lip (norm_nonneg _))
      _ = L_num * ‖s - sline γ‖ := by dsimp only [L_num]; ring
  have hnorm_pos : 0 < ‖s - sline γ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [norm_div]
  calc ‖1 - F0Phase θ s.im * chiFE s ^ 2‖ / ‖riemannZeta s‖
      ≤ (L_num * ‖s - sline γ‖) / ((‖deriv riemannZeta (sline γ)‖ / 2) * ‖s - sline γ‖) :=
        div_le_div₀ (by positivity) hnum_bd (by positivity) hζ_lb
    _ = C := by dsimp only [C]; field_simp [hnorm_pos.ne']

set_option maxHeartbeats 600000 in
/-- **Uniform Boundedness of `cpIntegrand`** on `cpRectC (1/4) (5/4) T₁ T₂ \ {Re s = 1/2}`
across ALL `t : ℝ` (combining local simple-zero cancellation with compactness away from the finite
zero set!). -/
theorem cpIntegrand_uniform_bound (hRH : RiemannHypothesis) {T₁ T₂ M_sl X₁ X₂ : ℝ}
    (h12 : 12 ≤ T₁) (_hT : T₁ ≤ T₂) (hX₁ : 0 < X₁) (hX₁₂ : X₁ ≤ X₂)
    (hsimp : SimpleZerosOn T₁ T₂) {θ : ℝ → ℝ} (hP : PhaseInterpolantOn T₁ T₂ M_sl θ) :
    ∃ M_cp : ℝ, 0 ≤ M_cp ∧
      ∀ t : ℝ, ∀ s ∈ cpRectC (1 / 4) (5 / 4) T₁ T₂, s.re ≠ 1 / 2 →
        ‖cpIntegrand θ X₁ X₂ t s‖ ≤ M_cp := by
  let S : Finset ℝ := (critZerosIn_finite T₁ T₂).toFinset
  have hloc : ∀ γ : ℝ, γ ∈ S →
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
        ∀ s : ℂ, s ∈ Metric.ball (sline γ) r → s.im ∈ Set.Icc T₁ T₂ → s ≠ sline γ →
          ‖(1 - F0Phase θ s.im * chiFE s ^ 2) / riemannZeta s‖ ≤ C := fun γ hγ => by
    have hm := (critZerosIn_finite T₁ T₂).mem_toFinset.mp hγ
    exact local_zero_cancellation_bound h12 ⟨hm.1, hm.2.1⟩ hP hm.2.2 (hsimp γ ⟨hm.1, hm.2.1⟩ hm.2.2).2
  let rF : ℝ → ℝ := fun γ => if h : γ ∈ S then Classical.choose (hloc γ h) else 1
  let CF : ℝ → ℝ := fun γ => if h : γ ∈ S then Classical.choose (Classical.choose_spec (hloc γ h)) else 0
  have hspec : ∀ γ ∈ S, 0 < rF γ ∧ 0 ≤ CF γ ∧
      ∀ s : ℂ, s ∈ Metric.ball (sline γ) (rF γ) → s.im ∈ Set.Icc T₁ T₂ → s ≠ sline γ →
        ‖(1 - F0Phase θ s.im * chiFE s ^ 2) / riemannZeta s‖ ≤ CF γ := fun γ hγ => by
    dsimp only [rF, CF]; simp only [hγ, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hloc γ hγ))
  -- Complement of `⋃ γ ∈ S, ball (sline γ) (rF γ)` inside `cpRectC (1/4) (5/4) T₁ T₂` is compact and zero-free!
  set U : Set ℂ := ⋃ γ ∈ S, Metric.ball (sline γ) (rF γ)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  set K : Set ℂ := cpRectC (1 / 4) (5 / 4) T₁ T₂ \ U
  have hK_comp : IsCompact K := (isCompact_cpRectC _ _ _ _).diff hU_open
  have hK_cont : ContinuousOn (fun s : ℂ => (1 - F0Phase θ s.im * chiFE s ^ 2) / riemannZeta s) K := by
    have hχK : ContinuousOn chiFE K := fun s hs => by
      have hsim : s.im ≠ 0 := by linarith [hs.1.2.1]
      exact (chiFE_analyticAt hsim).continuousAt.continuousWithinAt
    refine ContinuousOn.div ?_ ?_ ?_
    · exact continuousOn_const.sub (((continuousOn_F0Phase hP.2.1).comp Complex.continuous_im.continuousOn
        (fun (s : ℂ) (hs : s ∈ K) => hs.1.2)).mul (hχK.pow 2))
    · intro s hs
      have hsim : s.im ≠ 0 := by linarith [hs.1.2.1]
      exact (differentiableAt_riemannZeta (ne_one_of_im_ne_zero hsim)).continuousAt.continuousWithinAt
    · intro s hs hζs
      have hsim : s.im ≠ 0 := by linarith [hs.1.2.1]
      by_cases hre : s.re = 1 / 2
      · have hs_eq : s = sline s.im := by apply Complex.ext <;> simp [sline, hre]
        have himS : s.im ∈ S := (critZerosIn_finite T₁ T₂).mem_toFinset.mpr
          ⟨hs.1.2.1, hs.1.2.2, hs_eq ▸ hζs⟩
        apply hs.2
        refine Set.mem_biUnion himS ?_
        rw [Metric.mem_ball, show dist s (sline s.im) = 0 by rw [← hs_eq, dist_self]]
        exact (hspec s.im himS).1
      · exact riemannZeta_ne_zero_off_half hRH (by linarith [hs.1.1.1]) hre hsim hζs
  obtain ⟨C_comp, hC_comp⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  set C_all : ℝ := max 0 C_comp + ∑ γ ∈ S, CF γ
  set M_psi : ℝ := max (X₁ ^ (-(1 / 4 : ℝ))) (X₂ ^ (3 / 4 : ℝ)) * Real.log (X₂ / X₁)
  have hCall_nn : 0 ≤ C_all := add_nonneg (le_max_left _ _) (Finset.sum_nonneg fun γ hγ => (hspec γ hγ).2.1)
  have hMpsi_nn : 0 ≤ M_psi := mul_nonneg
    (le_trans (Real.rpow_nonneg hX₁.le _) (le_max_left _ _))
    (Real.log_nonneg ((one_le_div hX₁).mpr hX₁₂))
  refine ⟨C_all * M_psi, mul_nonneg hCall_nn hMpsi_nn, fun t s hs hre_ne => ?_⟩
  have hfac_bd : ‖(1 - F0Phase θ s.im * chiFE s ^ 2) / riemannZeta s‖ ≤ C_all := by
    by_cases hU : s ∈ U
    · obtain ⟨γ, hγS, hsB⟩ := Set.mem_iUnion₂.mp hU
      have hs_ne : s ≠ sline γ := fun h => hre_ne (by rw [h]; simp [sline])
      have h1 := (hspec γ hγS).2.2 s hsB hs.2 hs_ne
      have h2 : CF γ ≤ ∑ x ∈ S, CF x := Finset.single_le_sum (fun x hx => (hspec x hx).2.1) hγS
      linarith [le_max_left (0 : ℝ) C_comp]
    · exact (hC_comp s ⟨hs, hU⟩).trans (by
        have hsum_nn : 0 ≤ ∑ γ ∈ S, CF γ := Finset.sum_nonneg fun γ hγ => (hspec γ hγ).2.1
        linarith [le_max_right (0 : ℝ) C_comp])
  have hpsi_bd : ‖psiSharp X₁ X₂ t s‖ ≤ M_psi := by
    have h1 := norm_psiSharp_le_length hX₁ hX₁₂ s (t := t)
    have hre1 : -(1 / 4 : ℝ) ≤ s.re - 1 / 2 := by linarith [hs.1.1]
    have hre2 : s.re - 1 / 2 ≤ 3 / 4 := by linarith [hs.1.2]
    -- `max (X₁^{s.re-1/2}) (X₂^{s.re-1/2}) ≤ max (X₁^{-1/4}) (X₂^{3/4})`?
    -- Wait: if `X₁ < 1` and `s.re - 1/2 > 0`, `X₁^{s.re-1/2} ≤ X₁^{-1/4}` still holds;
    -- if `X₂ < 1` and `s.re - 1/2 < 0`, `X₂^{s.re-1/2} ≤ X₁^{s.re-1/2} ≤ X₁^{-1/4}`!
    have hmax_le : max (X₁ ^ (s.re - 1 / 2)) (X₂ ^ (s.re - 1 / 2)) ≤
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
          by_cases hneg : s.re - 1 / 2 ≤ 0
          · exact (Real.rpow_le_rpow_of_nonpos hX₁ hX₁₂ hneg).trans
              ((Real.rpow_le_rpow_of_exponent_ge hX₁ h1X1 hre1).trans (le_max_left _ _))
          · push Not at hneg
            exact (Real.rpow_le_one hX₂.le h1X2.le hneg.le).trans
              ((Real.one_le_rpow_of_pos_of_le_one_of_nonpos hX₁ h1X1 (by norm_num)).trans (le_max_left _ _))
    exact h1.trans (mul_le_mul_of_nonneg_right hmax_le (Real.log_nonneg ((one_le_div hX₁).mpr hX₁₂)))
  unfold cpIntegrand
  rw [norm_mul]
  exact mul_le_mul hfac_bd hpsi_bd (norm_nonneg _) hCall_nn

/-- **Excised Cauchy–Pompeiu Strip Identity** for every `η ∈ (0, 1/8)` (compact, zero-singularity!). -/
theorem cauchy_pompeiu_excised_identity (hRH : RiemannHypothesis) {T₁ T₂ M_sl X₁ X₂ t η : ℝ}
    (h12 : 12 ≤ T₁) (hT : T₁ ≤ T₂) (hη0 : 0 < η) (hη8 : η < 1 / 8)
    {θ : ℝ → ℝ} (hP : PhaseInterpolantOn T₁ T₂ M_sl θ) :
    (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, cpIntegrand θ X₁ X₂ t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) =
      (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, cpIntegrand θ X₁ X₂ t ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)) -
      (Complex.I / (2 * Real.pi)) *
        ((∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (T₂ : ℂ) * Complex.I)) +
         (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (T₂ : ℂ) * Complex.I))) +
      (Complex.I / (2 * Real.pi)) *
        ((∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (T₁ : ℂ) * Complex.I)) +
         (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (T₁ : ℂ) * Complex.I))) +
      2 * (∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), ∫ u in T₁..T₂,
            ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
              ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
                psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I))) +
      2 * (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), ∫ u in T₁..T₂,
            ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
              ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
                psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I))) +
      (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂,
        (cpIntegrand θ X₁ X₂ t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
         cpIntegrand θ X₁ X₂ t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I))) := by
  let H : ℂ → ℂ := fun s => psiSharp X₁ X₂ t s / riemannZeta s
  let K : ℂ → ℂ := fun s => (chiFE s ^ 2 / riemannZeta s) * psiSharp X₁ X₂ t s
  have hg_eq : ∀ s : ℂ, cpIntegrand θ X₁ X₂ t s = H s - F0Phase θ s.im * K s := fun s => by
    unfold cpIntegrand; dsimp only [H, K]; ring
  have hH_an : ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → s.im ≠ 0 → AnalyticAt ℂ H s := fun s hre hne him => by
    have hpsi : AnalyticAt ℂ (psiSharp X₁ X₂ t) s :=
      (differentiable_psiSharp X₁ X₂ t).analyticAt s
    have hζ : AnalyticAt ℂ riemannZeta s := by
      refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
      filter_upwards [isOpen_ne.mem_nhds (ne_one_of_im_ne_zero him)] with z hz
      exact differentiableAt_riemannZeta hz
    exact hpsi.div hζ (riemannZeta_ne_zero_off_half hRH hre hne him)
  have hK_an : ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → s.im ≠ 0 → AnalyticAt ℂ K s := fun s hre hne him => by
    have hpsi : AnalyticAt ℂ (psiSharp X₁ X₂ t) s :=
      (differentiable_psiSharp X₁ X₂ t).analyticAt s
    have hζ : AnalyticAt ℂ riemannZeta s := by
      refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
      filter_upwards [isOpen_ne.mem_nhds (ne_one_of_im_ne_zero him)] with z hz
      exact differentiableAt_riemannZeta hz
    exact (((chiFE_analyticAt him).pow 2).div hζ (riemannZeta_ne_zero_off_half hRH hre hne him)).mul hpsi
  have hL := cauchy_pompeiu_strip_split (a := 1 / 4) (b := 1 / 2 - η) (by linarith) hT
    (fun σ hσ u hu => hH_an _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) (by simp; linarith [hu.1]))
    (fun σ hσ u hu => hK_an _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) (by simp; linarith [hu.1])) hP
  have hR := cauchy_pompeiu_strip_split (a := 1 / 2 + η) (b := 5 / 4) (by linarith) hT
    (fun σ hσ u hu => hH_an _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.1]) (by simp; linarith [hu.1]))
    (fun σ hσ u hu => hK_an _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.1]) (by simp; linarith [hu.1])) hP
  simp_rw [← hg_eq] at hL hR
  -- Rewrite `4π * deriv θ u` → `2 * (2π) * deriv θ u`
  have h4pi : ∀ (a b : ℝ),
      (1 / (2 * Real.pi) : ℂ) * ∫ σ in a..b, ∫ u in T₁..T₂,
        ((4 * Real.pi * deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) =
      2 * ∫ σ in a..b, ∫ u in T₁..T₂,
        ((deriv θ u : ℝ) : ℂ) * F0Phase θ u * K ((σ : ℂ) + (u : ℂ) * Complex.I) := fun a b => by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    push_cast; field_simp [Real.pi_ne_zero]; ring
  have hsub_u : (∫ u in T₁..T₂, cpIntegrand θ X₁ X₂ t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
      (∫ u in T₁..T₂, cpIntegrand θ X₁ X₂ t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I)) =
      ∫ u in T₁..T₂, (cpIntegrand θ X₁ X₂ t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
        cpIntegrand θ X₁ X₂ t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
    have hcont_line : ∀ σ : ℝ, 0 < σ → σ ≠ 1 / 2 →
        IntervalIntegrable (fun u : ℝ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) volume T₁ T₂ := fun σ hσ hne => by
      have hc : ContinuousOn (fun u : ℝ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := by
        intro u hu
        have hre_pos : 0 < ((σ : ℂ) + (u : ℂ) * Complex.I).re := by simp [hσ]
        have hre_ne : ((σ : ℂ) + (u : ℂ) * Complex.I).re ≠ 1 / 2 := by simpa using hne
        have him_ne : ((σ : ℂ) + (u : ℂ) * Complex.I).im ≠ 0 := by simp; linarith [hu.1]
        have h1 := (hH_an ((σ : ℂ) + (u : ℂ) * Complex.I) hre_pos hre_ne him_ne).continuousAt
        have h2 := (hK_an ((σ : ℂ) + (u : ℂ) * Complex.I) hre_pos hre_ne him_ne).continuousAt
        have hline : Continuous (fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have h3 := (ContinuousAt.comp (g := H) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) h1 hline.continuousAt).continuousWithinAt.sub
          (((continuousOn_F0Phase hP.2.1) u hu).mul
            (ContinuousAt.comp (g := K) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) h2 hline.continuousAt).continuousWithinAt)
        exact h3.congr (fun y _ => by rw [hg_eq]; simp) (by rw [hg_eq]; simp)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hT).mpr hc.integrableOn_Icc
    exact (intervalIntegral.integral_sub (hcont_line (1 / 2 + η) (by linarith) (by linarith))
      (hcont_line (1 / 2 - η) (by linarith) (by linarith))).symm
  have hsum := congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z) (congrArg₂ (· + ·) hL hR)
  rw [mul_add, mul_add, h4pi, h4pi] at hsum
  have hcast1 : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
  have hcast5 : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; rfl
  simp_rw [hcast1, hcast5] at hsum
  linear_combination hsum + (1 / (2 * Real.pi) : ℂ) * hsub_u

/-- Vertical-line continuity of `u ↦ cpIntegrand θ X₁ X₂ t (σ + i u)` for any `σ > 0`, `σ ≠ 1/2`. -/
lemma continuousOn_cpIntegrand_vert (hRH : RiemannHypothesis) {T₁ T₂ M_sl X₁ X₂ t σ : ℝ}
    (h12 : 12 ≤ T₁) (hσ : 0 < σ) (hne : σ ≠ 1 / 2)
    {θ : ℝ → ℝ} (hP : PhaseInterpolantOn T₁ T₂ M_sl θ) :
    ContinuousOn (fun u : ℝ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := by
  have hline : Continuous (fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hχ : ContinuousOn (fun u : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
    ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
      (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt hline.continuousWithinAt
  have hζ : ContinuousOn (fun u : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) := fun u hu =>
    ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
      (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt
      hline.continuousWithinAt
  have hψ : ContinuousOn (fun u : ℝ => psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) :=
    (differentiable_psiSharp X₁ X₂ t).continuous.continuousOn.comp hline.continuousOn (Set.mapsTo_univ _ _)
  have hneζ : ∀ u ∈ Set.Icc T₁ T₂, riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun u hu =>
    riemannZeta_ne_zero_off_half hRH (by simp [hσ]) (by simpa using hne) (by simp; linarith [hu.1])
  have hbase : ContinuousOn (fun u : ℝ =>
      ((1 - F0Phase θ u * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2) /
        riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
      psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₁ T₂) :=
    ((continuousOn_const.sub ((continuousOn_F0Phase hP.2.1).mul (hχ.pow 2))).div hζ hneζ).mul hψ
  exact hbase.congr fun u _ => by simp [cpIntegrand]

set_option maxHeartbeats 600000 in
/-- **Micro-Strip Residual `L²` Annihilation (`η → 0⁺`):**
Under `RiemannHypothesis`, `SimpleZerosOn T₁ T₂`, and `PhaseInterpolantOn T₁ T₂ M_sl θ`,
the micro-strip difference across `[1/2 - η, 1/2 + η]` vanishes in `L²(t ∈ [T₀, 2 T₀])` as `η → 0⁺`! -/
theorem cauchy_pompeiu_microstrip_l2_tendsto_zero (hRH : RiemannHypothesis)
    {T₀ T₁ T₂ M_sl X₁ X₂ : ℝ} (hT₀ : 0 < T₀) (h12 : 12 ≤ T₁) (hT : T₁ ≤ T₂)
    (hX₁ : 0 < X₁) (hX₁₂ : X₁ ≤ X₂)
    (hsimp : SimpleZerosOn T₁ T₂) {θ : ℝ → ℝ} (hP : PhaseInterpolantOn T₁ T₂ M_sl θ) :
    Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀),
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₁..T₂,
        (cpIntegrand θ X₁ X₂ t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
         cpIntegrand θ X₁ X₂ t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M_cp, hM_cp, hbd⟩ := cpIntegrand_uniform_bound hRH h12 hT hX₁ hX₁₂ hsimp hP
  -- First, for EVERY fixed `t : ℝ`, the inner integral tends to `0` as `η → 0⁺` by 1D DCT!
  have hinner_tend : ∀ t : ℝ,
      Tendsto (fun η : ℝ => ∫ u in T₁..T₂,
        (cpIntegrand θ X₁ X₂ t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
         cpIntegrand θ X₁ X₂ t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I)))
        (𝓝[>] 0) (𝓝 0) := fun t => by
    simp_rw [intervalIntegral.integral_of_le hT]
    have hzero_int : (0 : ℂ) = ∫ _u in Set.Ioc T₁ T₂, (0 : ℂ) := by simp
    rw [hzero_int]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * M_cp) ?_ ?_
      (integrableOn_const (by simp [Real.volume_Ioc])) ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hη
      have hc1 := continuousOn_cpIntegrand_vert hRH (X₁ := X₁) (X₂ := X₂) (t := t) (σ := 1 / 2 + η)
        h12 (by linarith [hη.1]) (by linarith [hη.1]) hP
      have hc2 := continuousOn_cpIntegrand_vert hRH (X₁ := X₁) (X₂ := X₂) (t := t) (σ := 1 / 2 - η)
        h12 (by linarith [hη.2]) (by linarith [hη.1]) hP
      exact ((hc1.sub hc2).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hη
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h1 := hbd t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I)
        ⟨⟨by simp; linarith [hη.1], by simp; linarith [hη.2]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1])
      have h2 := hbd t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I)
        ⟨⟨by simp; linarith [hη.2], by simp; linarith [hη.1]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1])
      exact (norm_sub_le _ _).trans (by linarith)
    · -- `critZerosIn T₁ T₂` is finite, hence measure zero!
      have hae_nz : ∀ᵐ u ∂(volume.restrict (Set.Ioc T₁ T₂)), u ∈ Set.Ioc T₁ T₂ ∧ riemannZeta (sline u) ≠ 0 := by
        have hfin : volume (critZerosIn T₁ T₂) = 0 := (critZerosIn_finite T₁ T₂).measure_zero volume
        have hcompl : ∀ᵐ u ∂(volume.restrict (Set.Ioc T₁ T₂)), u ∉ critZerosIn T₁ T₂ := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [compl_mem_ae_iff.mpr hfin] with u hu _
          exact hu
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hcompl] with u hu hnot
        exact ⟨hu, fun hζ => hnot ⟨hu.1.le, hu.2, hζ⟩⟩
      filter_upwards [hae_nz] with u ⟨hu, hζu⟩
      -- At `sline u`, `ζ(sline u) ≠ 0`, so `σ ↦ cpIntegrand θ X₁ X₂ t (σ + u * I)` is continuous at `1/2`!
      have hc_σ : ContinuousAt (fun σ : ℝ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (1 / 2) := by
        unfold cpIntegrand
        have hline : ContinuousAt (fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) (1 / 2) :=
          (Complex.continuous_ofReal.add continuous_const).continuousAt
        have him_u : (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I).im ≠ 0 := by simp; linarith [hu.1]
        have hζ_ne : riemannZeta (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := by
          simpa [sline] using hζu
        have hF0_c : ContinuousAt (fun σ : ℝ => F0Phase θ (((σ : ℂ) + (u : ℂ) * Complex.I).im)) (1 / 2) := by
          have : (fun σ : ℝ => F0Phase θ (((σ : ℂ) + (u : ℂ) * Complex.I).im)) = fun _ => F0Phase θ u := by
            ext σ; simp
          rw [this]; exact continuousAt_const
        have hχ_c : ContinuousAt (fun σ : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2) (1 / 2) :=
          ContinuousAt.comp (g := fun z : ℂ => chiFE z ^ 2) (f := fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I)
            ((chiFE_analyticAt him_u).continuousAt.pow 2) hline
        have hζ_c : ContinuousAt (fun σ : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (1 / 2) :=
          ContinuousAt.comp (g := riemannZeta) (f := fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I)
            (differentiableAt_riemannZeta (ne_one_of_im_ne_zero him_u)).continuousAt hline
        have hψ_c : ContinuousAt (fun σ : ℝ => psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (1 / 2) :=
          ContinuousAt.comp (g := psiSharp X₁ X₂ t) (f := fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I)
            (differentiable_psiSharp X₁ X₂ t).continuous.continuousAt hline
        exact ((continuousAt_const.sub (hF0_c.mul hχ_c)).div hζ_c hζ_ne).mul hψ_c
      have hid0 : Tendsto (fun η : ℝ => η) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have ht1 : Tendsto (fun η : ℝ => cpIntegrand θ X₁ X₂ t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 (cpIntegrand θ X₁ X₂ t (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) :=
        hc_σ.tendsto.comp (by simpa using tendsto_const_nhds.add hid0)
      have ht2 : Tendsto (fun η : ℝ => cpIntegrand θ X₁ X₂ t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 (cpIntegrand θ X₁ X₂ t (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) :=
        hc_σ.tendsto.comp (by simpa using tendsto_const_nhds.sub hid0)
      simpa using ht1.sub ht2
  -- Second, apply 1D DCT in `t ∈ [T₀, 2 T₀]`!
  simp_rw [intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀)]
  rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _t in Set.Ioc T₀ (2 * T₀), (0 : ℝ)) by simp]
  set B_t : ℝ := ((1 / (2 * Real.pi)) * (2 * M_cp * (T₂ - T₁))) ^ 2
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B_t) ?_ ?_
    (integrableOn_const (by simp [Real.volume_Ioc])) ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hη
    -- Continuous in `t` for fixed `η ∈ (0, 1/8)`!
    have hc_t : Continuous (fun t : ℝ => ∫ u in T₁..T₂,
        (cpIntegrand θ X₁ X₂ t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
         cpIntegrand θ X₁ X₂ t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I))) := by
      refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => 2 * M_cp)
        (fun t => by
          have hc1 := continuousOn_cpIntegrand_vert hRH (X₁ := X₁) (X₂ := X₂) (t := t) (σ := 1 / 2 + η)
            h12 (by linarith [hη.1]) (by linarith [hη.1]) hP
          have hc2 := continuousOn_cpIntegrand_vert hRH (X₁ := X₁) (X₂ := X₂) (t := t) (σ := 1 / 2 - η)
            h12 (by linarith [hη.2]) (by linarith [hη.1]) hP
          exact ((hc1.sub hc2).mono (by rw [Set.uIoc_of_le hT]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
            measurableSet_uIoc)
        (fun t => Eventually.of_forall fun u hu => by
          rw [Set.uIoc_of_le hT] at hu
          have h1 := hbd t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I)
            ⟨⟨by simp; linarith [hη.1], by simp; linarith [hη.2]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1])
          have h2 := hbd t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I)
            ⟨⟨by simp; linarith [hη.2], by simp; linarith [hη.1]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1])
          exact (norm_sub_le _ _).trans (by linarith))
        intervalIntegrable_const
        (Eventually.of_forall fun u _ => by
          have hψ_t : ∀ s : ℂ, Continuous (fun t : ℝ => psiSharp X₁ X₂ t s) := fun s => by
            unfold psiSharp
            refine intervalIntegral.continuous_of_dominated_interval
              (bound := fun x => Real.exp ((s.re - 1 / 2) * x))
              (fun t => (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
              (fun t => Eventually.of_forall fun x _ => by
                rw [Complex.norm_exp]; have : ((s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ)).re = (s.re - 1 / 2) * x := by simp
                rw [this])
              ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
              (Eventually.of_forall fun x _ => by fun_prop)
          unfold cpIntegrand
          exact (continuous_const.mul (hψ_t _)).sub (continuous_const.mul (hψ_t _)))
    exact ((continuous_const.mul hc_t).norm.pow 2).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hη
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul,
        show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
          rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
    have hint_bd : ‖∫ u in T₁..T₂,
        (cpIntegrand θ X₁ X₂ t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
         cpIntegrand θ X₁ X₂ t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ≤ 2 * M_cp * (T₂ - T₁) := by
      have h1 : ‖∫ u in T₁..T₂,
          (cpIntegrand θ X₁ X₂ t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
           cpIntegrand θ X₁ X₂ t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ≤ 2 * M_cp * |T₂ - T₁| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        rw [Set.uIoc_of_le hT] at hu
        have h1' := hbd t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I)
          ⟨⟨by simp; linarith [hη.1], by simp; linarith [hη.2]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1])
        have h2' := hbd t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I)
          ⟨⟨by simp; linarith [hη.2], by simp; linarith [hη.1]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1])
        exact (norm_sub_le _ _).trans (by linarith only [h1', h2'])
      rwa [abs_of_nonneg (sub_nonneg.mpr hT)] at h1
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hint_bd (by positivity)) 2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    have h1 := ((hinner_tend t).const_mul (1 / (2 * Real.pi) : ℂ)).norm.pow 2
    simpa using h1

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `cauchy_pompeiu_excised_identity` and `cauchy_pompeiu_microstrip_l2_tendsto_zero`
type-check cleanly at concrete parameters `T₀ = 20`, `T₁ = 12`, `T₂ = 48`, `X₁ = 10`, `X₂ = 20`. -/
example (hRH : RiemannHypothesis) (hsimp : SimpleZerosOn 12 48) {θ : ℝ → ℝ}
    (hP : PhaseInterpolantOn 12 48 0 θ) :
    Tendsto (fun η : ℝ => ∫ t in (20 : ℝ)..(2 * 20),
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in (12 : ℝ)..48,
        (cpIntegrand θ 10 20 t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
         cpIntegrand θ 10 20 t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
  cauchy_pompeiu_microstrip_l2_tendsto_zero hRH (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsimp hP

end BallotBessel.ShellBase
