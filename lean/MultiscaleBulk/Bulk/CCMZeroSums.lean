/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.HadamardBridge
import MultiscaleBulk.Bulk.CCMWeilHelpers
import FormalMath.Zeta23.WeilEF.Main

/-!
# Paper B2-5 Multi-Scale Bulk — RH Weil Explicit Formula Zero Sums (`CCMZeroSums`)

Two pure-Mathlib RH Weil-explicit-formula zero-sum estimates feeding `CCMShortInterval`:
1. `zero_sum_ccG_unit_le`: edge kernel zero sum `∑'_ρ m_ρ ccG (1/L) (2/L) L (t - γ_ρ) ≪ L_T / L + e^L`
   via `weil_explicit_formula_ccK0` and `CCMWeilHelpers`.
2. `G_conv_tail_le` & `zero_sum_G_conv_diff_le`: smooth-indicator zero sum asymptotic
   `|∑'_ρ m_ρ G_conv L r₀ (γ_ρ - t₀) - (2 r₀ / (2π)) L_T| ≪ L_T / L + L e^L`
   via `Zeta23.WeilEF.EF_lit_zetaZeroConfig` on `k_main L r₀ t₀`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open HardGapBarrier1.HadamardBFH

attribute [-instance] LieAlgebra.ofAssociativeAlgebra

namespace MultiscaleBulk.Bulk

noncomputable section

/-! ## 1. Edge-Kernel Zero Sum Bound (`ccG (1/L) (2/L) L`) -/

/-- Under RH, the unit-scale Carneiro–Chandee edge-kernel zero sum satisfies
`∑'_ρ m_ρ ccG (1/L) (2/L) L (t - γ_ρ) ≤ C_cc * (L_T T / L + e^L)`
for `T ≥ 1000`, `t ∈ [T / 2, 4 * T]`, and `1 ≤ L ≤ L_T T`. -/
theorem zero_sum_ccG_unit_le :
    ∃ C_cc : ℝ, 0 < C_cc ∧
      ∀ (_hRH : RiemannHypothesis) {T t L : ℝ},
        1000 ≤ T → T / 2 ≤ t → t ≤ 4 * T → 1 ≤ L → L ≤ L_T T →
        Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (t - (ρ : ℂ).im)) ∧
        (∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (t - (ρ : ℂ).im)) ≤
          C_cc * (L_T T / L + Real.exp L) := by
  obtain ⟨C_mu, hC_mu, hmu⟩ := mu_near_bound
  obtain ⟨C_Γ, hC_Γ, hmu_gb⟩ := mu_global_sqrt_bound
  refine ⟨100 + 20 * C_mu + 400 * C_Γ, by positivity, fun hRH {T t L} hT ht1 ht2 hL hLT => ?_⟩
  have hL_pos : 0 < L := by linarith
  have hLT5 : 5 ≤ L_T T := five_le_L_T hT
  have ha : 0 < 1 / L := one_div_pos.mpr hL_pos
  have hab : 1 / L ≤ 2 / L := div_le_div_of_nonneg_right (by norm_num) hL_pos.le
  obtain ⟨hsumm_c, hwef⟩ := weil_explicit_formula_ccK0 hRH ha hab hL_pos t
  have hsumm_r : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (t - (ρ : ℂ).im)) := by
    refine (Complex.reCLM.summable hsumm_c).congr fun ρ => ?_
    change ((Zeta23.zeroMult (ρ : ℂ) : ℂ) * (ccG (1 / L) (2 / L) L (t - (ρ : ℂ).im) : ℂ)).re = _
    simp
  refine ⟨hsumm_r, ?_⟩
  have htsum_eq :
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (t - (ρ : ℂ).im)) =
      (Zeta23.paperFT (ccModK (1 / L) (2 / L) L t) (Complex.I / 2)).re +
      (Zeta23.paperFT (ccModK (1 / L) (2 / L) L t) (-Complex.I / 2)).re -
      (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (ccModK (1 / L) (2 / L) L t (Real.log n) + ccModK (1 / L) (2 / L) L t (-Real.log n))).re +
      ∫ r : ℝ, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r := by
    have h1 : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG (1 / L) (2 / L) L (t - (ρ : ℂ).im)) =
        (∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℂ) * (ccG (1 / L) (2 / L) L (t - (ρ : ℂ).im) : ℂ)).re := by
      rw [Complex.re_tsum hsumm_c]; congr 1; ext ρ; simp
    rw [h1, hwef]; unfold Zeta23.EF.literatureRHS
    rw [Complex.add_re, Complex.sub_re, Complex.add_re]
    congr 1
    rw [← Zeta23.EF.cintegral_const_mul]
    have hpt : ∀ r : ℝ, (1 / (2 * Real.pi) : ℂ) *
        (Zeta23.paperFT (ccModK (1 / L) (2 / L) L t) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ)) =
        ((ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r : ℝ) : ℂ) := fun r => by
      have hmu_eq : Zeta23.EF.gammaBracket r / (2 * Real.pi) = Zeta23.mu r := by
        unfold Zeta23.EF.gammaBracket Zeta23.mu; field_simp [Real.pi_pos.ne']
      unfold ccModK; rw [paperFT_ccK0_mod ha hab hL_pos t r, ← hmu_eq]; push_cast; ring
    simp_rw [hpt]
    have hio : ∫ r : ℝ, ((ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r : ℝ) : ℂ) =
        ((∫ r : ℝ, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r : ℝ) : ℂ) := integral_ofReal
    rw [hio, Complex.ofReal_re]
  -- Bound `ccK0 (1/L) (2/L) L 0 ≤ 2 / L`
  have hk0_le : ccK0 (1 / L) (2 / L) L 0 ≤ 2 / L := by
    rw [ccK0_zero ha hab hL_pos, div_mul_cancel₀ 2 hL_pos.ne', one_div_mul_cancel hL_pos.ne']
    have h1m1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hlog_le : Real.log ((1 - Real.exp (-2)) / (1 - Real.exp (-1))) ≤ 1 := by
      have hsq : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; norm_num
      have hrat : (1 - Real.exp (-2)) / (1 - Real.exp (-1)) = 1 + Real.exp (-1) := by
        rw [hsq]; field_simp [h1m1.ne']; ring
      rw [hrat]
      have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (-1))
      have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hL_pos.le)
    linarith
  -- 1. Pole bound
  have hpole : (Zeta23.paperFT (ccModK (1 / L) (2 / L) L t) (Complex.I / 2)).re +
      (Zeta23.paperFT (ccModK (1 / L) (2 / L) L t) (-Complex.I / 2)).re ≤ 10 * Real.exp L := by
    have hp1 := (Complex.abs_re_le_norm _).trans
      (norm_paperFT_ccModK_pole_le ha hab hL_pos (by linarith : 0 < t) (s := Complex.I / 2) (by simp) (by simp))
    have hp2 := (Complex.abs_re_le_norm _).trans
      (norm_paperFT_ccModK_pole_le ha hab hL_pos (by linarith : 0 < t) (s := -Complex.I / 2) (by simp) (by simp; norm_num))
    have he_le : 1 + Real.exp (L / 2) ≤ 2 * Real.exp L := by
      linarith [Real.one_le_exp (by linarith : 0 ≤ L), Real.exp_le_exp.mpr (by linarith : L / 2 ≤ L)]
    have h2 : ccK0 (1 / L) (2 / L) L 0 ≤ 2 := hk0_le.trans (div_le_self (by norm_num) hL)
    have h3 : 0 ≤ ccK0 (1 / L) (2 / L) L 0 := ccK0_nonneg ha hab hL_pos 0
    have h1' : 2 * (1 + Real.exp (L / 2)) / t ≤ Real.exp L := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [Real.exp_pos L]
    have hbd : (2 * (1 + Real.exp (L / 2)) / t) * ccK0 (1 / L) (2 / L) L 0 ≤ 5 * Real.exp L := by
      nlinarith [Real.exp_pos L]
    linarith [(abs_le.mp hp1).2, (abs_le.mp hp2).2]
  -- 2. Prime bound
  have hprime : -(∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (ccModK (1 / L) (2 / L) L t (Real.log n) + ccModK (1 / L) (2 / L) L t (-Real.log n))).re ≤
      4 * Real.exp L := by
    have hbd_k : ∀ u : ℝ, ‖ccModK (1 / L) (2 / L) L t u‖ ≤ 2 / L := fun u => by
      unfold ccModK
      rw [norm_mul, Complex.norm_exp]
      simp only [neg_re, mul_re, I_re, zero_mul, ofReal_re, I_im, ofReal_im, mul_zero, sub_self,
        mul_im, one_mul, neg_zero, Real.exp_zero, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (ccK0_nonneg ha hab hL_pos u)]
      exact (ccK0_le_zero ha hab hL_pos u).trans hk0_le
    have hsupp_k : ∀ u : ℝ, L < |u| → ccModK (1 / L) (2 / L) L t u = 0 := fun u hu => by
      unfold ccModK; rw [ccK0_eq_zero_of_abs_gt hu]; simp
    have hp := (Complex.abs_re_le_norm _).trans (prime_sum_compact_le hL (by positivity) hsupp_k hbd_k)
    have hrew : 2 * (2 / L) * L * Real.exp L = 4 * Real.exp L := by field_simp [hL_pos.ne']; ring
    linarith [(abs_le.mp hp).1, hrew]
  -- 3. Gamma term bound
  have hgam : ∫ r : ℝ, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r ≤
      (20 + 20 * C_mu + 400 * C_Γ) * (L_T T / L) := by
    have hint_all : Integrable (fun r : ℝ => ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r) := by
      have hdom := (integrable_inv_add_sq_mul_sqrt_abs t).const_mul (18 * C_Γ)
      have hcG : Continuous (fun r : ℝ => ccG (1 / L) (2 / L) L (t - r)) :=
        (continuous_ccG_of_pos ha hab hL_pos).comp (continuous_const.sub continuous_id)
      refine hdom.mono' (hcG.mul Zeta23.mu_smooth.continuous).aestronglyMeasurable (ae_of_all _ fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ccG_nonneg ha hab hL_pos)]
      have h1 : ccG (1 / L) (2 / L) L (t - r) ≤ 18 * (1 / (1 + (t - r) ^ 2)) := by
        have hL2 : 1 ≤ L ^ 2 := by nlinarith
        have hsq : 1 + (t - r) ^ 2 ≤ 1 + (L * (t - r)) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg (t - r)]
        have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 18) (by positivity) hsq
        linarith [ccG_unit_le hL_pos (t - r), show 18 * (1 / (1 + (t - r) ^ 2)) = 18 / (1 + (t - r) ^ 2) by ring]
      calc ccG (1 / L) (2 / L) L (t - r) * |Zeta23.mu r|
          ≤ (18 * (1 / (1 + (t - r) ^ 2))) * (C_Γ * (1 + Real.sqrt |r|)) :=
            mul_le_mul h1 (hmu_gb r) (abs_nonneg _) (by positivity)
        _ = 18 * C_Γ * ((1 / (1 + (t - r) ^ 2)) * (1 + Real.sqrt |r|)) := by ring
    set S_near : Set ℝ := {r : ℝ | |r - t| ≤ t / 2}
    set S_far : Set ℝ := {r : ℝ | t / 2 < |r - t|}
    have hmeas_near : MeasurableSet S_near :=
      measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const
    have hmeas_far : MeasurableSet S_far :=
      measurableSet_lt measurable_const (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
    have hsplit : ∫ r : ℝ, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r =
        (∫ r in S_near, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r) +
        ∫ r in S_far, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r := by
      have hdisj : Disjoint S_near S_far := Set.disjoint_left.mpr fun r h1 h2 =>
        not_lt.mpr (show |r - t| ≤ t / 2 from h1) (show t / 2 < |r - t| from h2)
      have hunion : S_near ∪ S_far = Set.univ := by
        ext r; simp only [S_near, S_far, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_or_gt |r - t| (t / 2)
      rw [← setIntegral_union hdisj hmeas_far hint_all.integrableOn hint_all.integrableOn,
          hunion, setIntegral_univ]
    rw [hsplit]
    -- Near piece
    have hnear_dom : Integrable (fun r : ℝ => (18 * (L_T T / (2 * Real.pi) + C_mu)) * (1 + (L * (t - r)) ^ 2)⁻¹) := by
      simpa [Function.comp_def] using ((integrable_inv_one_add_sq.comp_mul_left' hL_pos.ne').comp_sub_left t).const_mul _
    have hnear_int : ∫ r : ℝ, (1 + (L * (t - r)) ^ 2)⁻¹ = Real.pi / L := by
      rw [show (fun r : ℝ => (1 + (L * (t - r)) ^ 2)⁻¹) = fun r => (fun v => (1 + (L * v) ^ 2)⁻¹) (t - r) from rfl,
          MeasureTheory.integral_sub_left_eq_self (fun v => (1 + (L * v) ^ 2)⁻¹) volume t,
          Measure.integral_comp_mul_left (fun w => (1 + w ^ 2)⁻¹) L, abs_of_pos (inv_pos.mpr hL_pos),
          smul_eq_mul, integral_univ_inv_one_add_sq, inv_mul_eq_div]
    have hnear_le : ∫ r in S_near, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r ≤
        (10 + 18 * C_mu) * (L_T T / L) := by
      have hle1 : ∫ r in S_near, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r ≤
          ∫ r in S_near, (18 * (L_T T / (2 * Real.pi) + C_mu)) * (1 + (L * (t - r)) ^ 2)⁻¹ := by
        refine setIntegral_mono_on hint_all.integrableOn hnear_dom.integrableOn hmeas_near fun r hr => ?_
        have hrt := abs_le.mp (show |r - t| ≤ t / 2 from hr)
        have hmu_r := hmu (T := T) (τ := r) (by linarith) (by linarith) (by linarith)
        have hmu_hi : Zeta23.mu r ≤ L_T T / (2 * Real.pi) + C_mu := by
          linarith [(abs_le.mp hmu_r).2, show (1 / (2 * Real.pi)) * L_T T = L_T T / (2 * Real.pi) by ring]
        calc ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r
            ≤ ccG (1 / L) (2 / L) L (t - r) * (L_T T / (2 * Real.pi) + C_mu) :=
              mul_le_mul_of_nonneg_left hmu_hi (ccG_nonneg ha hab hL_pos)
          _ ≤ (18 / (1 + (L * (t - r)) ^ 2)) * (L_T T / (2 * Real.pi) + C_mu) :=
              mul_le_mul_of_nonneg_right (ccG_unit_le hL_pos (t - r)) (by positivity)
          _ = (18 * (L_T T / (2 * Real.pi) + C_mu)) * (1 + (L * (t - r)) ^ 2)⁻¹ := by ring
      have hle2 : ∫ r in S_near, (18 * (L_T T / (2 * Real.pi) + C_mu)) * (1 + (L * (t - r)) ^ 2)⁻¹ ≤
          18 * (L_T T / (2 * Real.pi) + C_mu) * (Real.pi / L) := by
        calc ∫ r in S_near, (18 * (L_T T / (2 * Real.pi) + C_mu)) * (1 + (L * (t - r)) ^ 2)⁻¹
            ≤ ∫ r : ℝ, (18 * (L_T T / (2 * Real.pi) + C_mu)) * (1 + (L * (t - r)) ^ 2)⁻¹ :=
              setIntegral_le_integral (s := S_near) hnear_dom (ae_of_all _ fun _ => by positivity)
          _ = 18 * (L_T T / (2 * Real.pi) + C_mu) * (Real.pi / L) := by
              rw [integral_const_mul, hnear_int]
      have h1 : 18 * (L_T T / (2 * Real.pi)) * (Real.pi / L) = 9 * (L_T T / L) := by
        field_simp [Real.pi_pos.ne', hL_pos.ne']; ring
      have h2 : 18 * C_mu * (Real.pi / L) ≤ 18 * C_mu * (L_T T / L) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hL_pos.le) (by positivity)
      have h3 : 18 * (L_T T / (2 * Real.pi) + C_mu) * (Real.pi / L) =
          18 * (L_T T / (2 * Real.pi)) * (Real.pi / L) + 18 * C_mu * (Real.pi / L) := by ring
      linarith [show (0 : ℝ) ≤ L_T T / L by positivity]
    -- Far piece via `integral_tail_inv_sq_le`
    have hfar_le : ∫ r in S_far, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r ≤
        360 * C_Γ * (L_T T / L) := by
      have hdom_far : IntegrableOn
          (fun r : ℝ => (18 / L ^ 2) * ((1 / (r - t) ^ 2) * (C_Γ + C_Γ * Real.sqrt |r|))) S_far := by
        refine (((integrable_inv_add_sq_mul_sqrt_abs t).const_mul ((18 / L ^ 2) * (2 * C_Γ))).integrableOn
          (s := S_far)).mono' ?_ (ae_restrict_of_forall_mem hmeas_far fun r hr => ?_)
        · have hcont : ContinuousOn
              (fun r : ℝ => (18 / L ^ 2) * ((1 / (r - t) ^ 2) * (C_Γ + C_Γ * Real.sqrt |r|))) S_far := by
            intro r hr
            have hne : (r - t) ^ 2 ≠ 0 := by
              rw [← sq_abs]; exact (sq_pos_of_pos (lt_trans (by linarith) (show t / 2 < |r - t| from hr))).ne'
            exact (ContinuousAt.mul continuousAt_const (ContinuousAt.mul
              (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 2) hne)
              (continuousAt_const.add (continuousAt_const.mul
                (Real.continuous_sqrt.continuousAt.comp continuous_abs.continuousAt))))).continuousWithinAt
          exact hcont.aestronglyMeasurable hmeas_far
        · rw [Real.norm_of_nonneg (by positivity)]
          have hrt2 : (1 : ℝ) ≤ (r - t) ^ 2 := by
            have : (1 : ℝ) ≤ |r - t| := by linarith [show t / 2 < |r - t| from hr]
            rw [← sq_abs]; nlinarith
          have hcomp : 1 / (r - t) ^ 2 ≤ 2 * (1 / (1 + (t - r) ^ 2)) := by
            rw [show (t - r) ^ 2 = (r - t) ^ 2 by ring,
                show 2 * (1 / (1 + (r - t) ^ 2)) = 2 / (1 + (r - t) ^ 2) by ring,
                div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          have hmul := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcomp (show 0 ≤ C_Γ + C_Γ * Real.sqrt |r| by positivity))
            (show 0 ≤ 18 / L ^ 2 by positivity)
          linarith [show (18 / L ^ 2) * (2 * (1 / (1 + (t - r) ^ 2)) * (C_Γ + C_Γ * Real.sqrt |r|)) =
            (18 / L ^ 2) * (2 * C_Γ) * ((1 / (1 + (t - r) ^ 2)) * (1 + Real.sqrt |r|)) by ring]
      have hle_far : ∫ r in S_far, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r ≤
          ∫ r in S_far, (18 / L ^ 2) * ((1 / (r - t) ^ 2) * (C_Γ + C_Γ * Real.sqrt |r|)) := by
        refine setIntegral_mono_on hint_all.integrableOn hdom_far hmeas_far fun r hr => ?_
        have hrt_pos : 0 < (r - t) ^ 2 := by
          rw [← sq_abs]; exact sq_pos_of_pos (lt_trans (by linarith) (show t / 2 < |r - t| from hr))
        have hcc_le : ccG (1 / L) (2 / L) L (t - r) ≤ (18 / L ^ 2) * (1 / (r - t) ^ 2) := by
          have hLrt_pos : 0 < (L * (t - r)) ^ 2 := by
            rw [show (L * (t - r)) ^ 2 = L ^ 2 * (r - t) ^ 2 by ring]; exact mul_pos (pow_pos hL_pos 2) hrt_pos
          have h2 : 18 / (1 + (L * (t - r)) ^ 2) ≤ 18 / (L * (t - r)) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) hLrt_pos (by linarith)
          have h3 : 18 / (L * (t - r)) ^ 2 = (18 / L ^ 2) * (1 / (r - t) ^ 2) := by
            field_simp [hL_pos.ne', hrt_pos.ne']; ring
          linarith [ccG_unit_le hL_pos (t - r)]
        calc ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r
            ≤ ccG (1 / L) (2 / L) L (t - r) * (C_Γ + C_Γ * Real.sqrt |r|) :=
              mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hmu_gb r)).2]) (ccG_nonneg ha hab hL_pos)
          _ ≤ (18 / L ^ 2) * (1 / (r - t) ^ 2) * (C_Γ + C_Γ * Real.sqrt |r|) :=
              mul_le_mul_of_nonneg_right hcc_le (by positivity)
          _ = (18 / L ^ 2) * ((1 / (r - t) ^ 2) * (C_Γ + C_Γ * Real.sqrt |r|)) := by ring
      rw [integral_const_mul] at hle_far
      have htail := integral_tail_inv_sq_le (t₀ := t) (A := C_Γ) (B := C_Γ) (by linarith) hC_Γ.le hC_Γ.le
      have htail_le : 4 * C_Γ / t + 12 * C_Γ / Real.sqrt t ≤ 16 * C_Γ := by
        have hsr1 : 1 ≤ Real.sqrt t := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
        linarith [div_le_self (by positivity : 0 ≤ 4 * C_Γ) (by linarith : 1 ≤ t),
                  div_le_self (by positivity : 0 ≤ 12 * C_Γ) hsr1]
      have hmul := mul_le_mul_of_nonneg_left (htail.trans htail_le) (show 0 ≤ 18 / L ^ 2 by positivity)
      have h1 : 1 / L ^ 2 ≤ L_T T / L := by
        rw [div_le_div_iff₀ (pow_pos hL_pos 2) hL_pos]; nlinarith
      have h288 : (18 / L ^ 2) * (16 * C_Γ) = 288 * C_Γ * (1 / L ^ 2) := by ring
      calc ∫ r in S_far, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r
          ≤ 288 * C_Γ * (1 / L ^ 2) := by linarith
        _ ≤ 288 * C_Γ * (L_T T / L) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 360 * C_Γ * (L_T T / L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (∫ r in S_near, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r) +
          ∫ r in S_far, ccG (1 / L) (2 / L) L (t - r) * Zeta23.mu r
        ≤ (10 + 18 * C_mu) * (L_T T / L) + 360 * C_Γ * (L_T T / L) := add_le_add hnear_le hfar_le
      _ = (10 + 18 * C_mu + 360 * C_Γ) * (L_T T / L) := by ring
      _ ≤ (20 + 20 * C_mu + 400 * C_Γ) * (L_T T / L) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h14 : 14 * Real.exp L ≤ (100 + 20 * C_mu + 400 * C_Γ) * Real.exp L :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos L).le
  have hgam' : (20 + 20 * C_mu + 400 * C_Γ) * (L_T T / L) ≤ (100 + 20 * C_mu + 400 * C_Γ) * (L_T T / L) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith [htsum_eq]

/-! ## 2. Smooth Indicator Zero Sum Asymptotic (`G_conv`) -/

/-- Tail bound on `G_conv L r₀ v` for `|v| ≥ 2` and `0 ≤ r₀ ≤ 1`:
`G_conv L r₀ v ≤ (2 * π * C_K_bump / L²) * (1 / v²)`. -/
lemma G_conv_tail_le {L r₀ v : ℝ} (hL : 0 < L) (hr₀ : 0 ≤ r₀) (hr₀1 : r₀ ≤ 1) (hv : 2 ≤ |v|) :
    G_conv L r₀ v ≤ (2 * Real.pi * C_K_bump / L ^ 2) * (1 / v ^ 2) := by
  have hK := C_K_bump_pos
  have hv_pos : 0 < |v| := by linarith
  have hv2_pos : 0 < v ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hv_pos
  rw [G_conv_eq_K_bump_Ioc hL hr₀]
  have hbase : ∀ x : ℝ, 0 < x → (Real.pi * C_K_bump / 2) / (1 + (L * x) ^ 2) ≤
      (Real.pi * C_K_bump / (2 * L ^ 2)) * (1 / x ^ 2) := fun x hx => by
    have h1 : (Real.pi * C_K_bump / 2) / (1 + (L * x) ^ 2) ≤ (Real.pi * C_K_bump / 2) / (L * x) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : (Real.pi * C_K_bump / 2) / (L * x) ^ 2 = (Real.pi * C_K_bump / (2 * L ^ 2)) * (1 / x ^ 2) := by
      field_simp [hL.ne', hx.ne']
    linarith
  rcases le_abs.mp hv with hpos | hneg
  · have hlo : L * (v / 2) ≤ L * (v - r₀) := by nlinarith
    have hle1 : ∫ w in Set.Ioc (L * (v - r₀)) (L * (v + r₀)), K_bump w ≤
        ∫ w in Set.Ioi (L * (v / 2)), K_bump w :=
      setIntegral_mono_set integrable_K_bump.integrableOn (ae_of_all _ K_bump_nonneg)
        (Eventually.of_forall fun w hw => lt_of_le_of_lt hlo hw.1)
    have hle2 := integral_K_bump_Ioi_le (mul_nonneg hL.le (by linarith : 0 ≤ v / 2))
    have hle3 := hbase (v / 2) (by linarith)
    have hrew : (Real.pi * C_K_bump / (2 * L ^ 2)) * (1 / (v / 2) ^ 2) =
        (2 * Real.pi * C_K_bump / L ^ 2) * (1 / v ^ 2) := by
      field_simp [hL.ne', hv2_pos.ne']
    linarith
  · have hhi : L * (v + r₀) ≤ -(L * ((-v) / 2)) := by nlinarith
    have hle1 : ∫ w in Set.Ioc (L * (v - r₀)) (L * (v + r₀)), K_bump w ≤
        ∫ w in Set.Iic (-(L * ((-v) / 2))), K_bump w :=
      setIntegral_mono_set integrable_K_bump.integrableOn (ae_of_all _ K_bump_nonneg)
        (Eventually.of_forall fun w hw => hw.2.trans hhi)
    rw [integral_Iic_eq_integral_Iio (μ := volume)] at hle1
    have hle2 := integral_K_bump_Iio_le (mul_nonneg hL.le (by linarith : 0 ≤ (-v) / 2))
    have hle3 := hbase ((-v) / 2) (by linarith)
    have hrew : (Real.pi * C_K_bump / (2 * L ^ 2)) * (1 / ((-v) / 2) ^ 2) =
        (2 * Real.pi * C_K_bump / L ^ 2) * (1 / v ^ 2) := by
      field_simp [hL.ne', hv2_pos.ne']
    linarith

/-- Under RH, the smooth-indicator zero sum matches the Riemann–von Mangoldt main term:
`|∑'_ρ m_ρ G_conv L r₀ (γ_ρ - t₀) - (2 r₀ / (2π)) * L_T T| ≤ C_G * (L_T T / L + L * e^L)`
for `T ≥ 1000`, `t₀ ∈ [T / 2, 4 * T]`, `0 ≤ r₀ ≤ 1`, and `1 ≤ L ≤ L_T T`. -/
theorem zero_sum_G_conv_diff_le :
    ∃ C_G : ℝ, 0 < C_G ∧
      ∀ (_hRH : RiemannHypothesis) {T t₀ r₀ L : ℝ},
        1000 ≤ T → T / 2 ≤ t₀ → t₀ ≤ 4 * T → 0 ≤ r₀ → r₀ ≤ 1 → 1 ≤ L → L ≤ L_T T →
        Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) * G_conv L r₀ ((ρ : ℂ).im - t₀)) ∧
        |(∑' ρ : Zeta23.zetaZeroConfig.carrier,
            (Zeta23.zeroMult (ρ : ℂ) : ℝ) * G_conv L r₀ ((ρ : ℂ).im - t₀)) -
          (2 * r₀ / (2 * Real.pi)) * L_T T| ≤
          C_G * (L_T T / L + L * Real.exp L) := by
  obtain ⟨C_mu, hC_mu, hmu⟩ := mu_near_bound
  obtain ⟨C_Γ, hC_Γ, hmu_gb⟩ := mu_global_sqrt_bound
  have hK := C_K_bump_pos
  set C_G : ℝ := 20 + 2 * C_mu + 128 * Real.pi * C_K_bump * (C_Γ + 1)
  refine ⟨C_G, by positivity, fun hRH {T t₀ r₀ L} hT ht1 ht2 hr₀ hr₀1 hL hLT => ?_⟩
  have hL_pos : 0 < L := by linarith
  have hLT5 : 5 ≤ L_T T := five_le_L_T hT
  obtain ⟨hsumm_ef, heq_ef⟩ := Zeta23.WeilEF.EF_lit_zetaZeroConfig (k_main L r₀ t₀)
    (contDiff_k_main hL_pos hr₀ t₀) (hasCompactSupport_k_main hL_pos r₀ t₀)
  have hgamma_eq : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      Zeta23.paperFT (k_main L r₀ t₀) (Zeta23.gammaOf (ρ : ℂ)) =
        ((G_conv L r₀ ((ρ : ℂ).im - t₀) : ℝ) : ℂ) := fun ρ => by
    have hre : (ρ : ℂ).re = 1 / 2 := by
      have hnt := ρ.2
      exact hRH (ρ : ℂ) hnt.1 (Zeta23.IsNontrivialZero.not_trivial hnt).1
        (Zeta23.IsNontrivialZero.not_trivial hnt).2
    have hgam : Zeta23.gammaOf (ρ : ℂ) = (((ρ : ℂ).im : ℝ) : ℂ) := by
      unfold Zeta23.gammaOf
      have hsub : (ρ : ℂ) - 1 / 2 = Complex.I * (((ρ : ℂ).im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hre]
      rw [hsub]
      exact mul_div_cancel_left₀ _ Complex.I_ne_zero
    rw [hgam, paperFT_k_main_eq hL_pos hr₀ t₀ (ρ : ℂ).im]
  have hsumm_r : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * G_conv L r₀ ((ρ : ℂ).im - t₀)) := by
    refine (Complex.reCLM.summable hsumm_ef).congr fun ρ => ?_
    change ((Zeta23.zetaZeroConfig.mult (ρ : ℂ) : ℂ) *
      Zeta23.paperFT (k_main L r₀ t₀) (Zeta23.gammaOf (ρ : ℂ))).re = _
    rw [hgamma_eq ρ]; simp [Zeta23.zetaZeroConfig]
  refine ⟨hsumm_r, ?_⟩
  have htsum_eq :
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * G_conv L r₀ ((ρ : ℂ).im - t₀)) =
      (Zeta23.paperFT (k_main L r₀ t₀) (Complex.I / 2)).re +
      (Zeta23.paperFT (k_main L r₀ t₀) (-Complex.I / 2)).re -
      (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (k_main L r₀ t₀ (Real.log n) + k_main L r₀ t₀ (-Real.log n))).re +
      ∫ r : ℝ, G_conv L r₀ (r - t₀) * Zeta23.mu r := by
    have h1 : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * G_conv L r₀ ((ρ : ℂ).im - t₀)) =
        (∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zetaZeroConfig.mult (ρ : ℂ) : ℂ) *
            Zeta23.paperFT (k_main L r₀ t₀) (Zeta23.gammaOf (ρ : ℂ))).re := by
      rw [Complex.re_tsum hsumm_ef]; congr 1; ext ρ; rw [hgamma_eq ρ]; simp [Zeta23.zetaZeroConfig]
    rw [h1, heq_ef]; unfold Zeta23.EF.literatureRHS
    rw [Complex.add_re, Complex.sub_re, Complex.add_re]
    congr 1
    rw [← Zeta23.EF.cintegral_const_mul]
    have hpt : ∀ r : ℝ, (1 / (2 * Real.pi) : ℂ) *
        (Zeta23.paperFT (k_main L r₀ t₀) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ)) =
        ((G_conv L r₀ (r - t₀) * Zeta23.mu r : ℝ) : ℂ) := fun r => by
      have hmu_eq : Zeta23.EF.gammaBracket r / (2 * Real.pi) = Zeta23.mu r := by
        unfold Zeta23.EF.gammaBracket Zeta23.mu; field_simp [Real.pi_pos.ne']
      rw [paperFT_k_main_eq hL_pos hr₀ t₀ r, ← hmu_eq]; push_cast; ring
    simp_rw [hpt]
    have hio : ∫ r : ℝ, ((G_conv L r₀ (r - t₀) * Zeta23.mu r : ℝ) : ℂ) =
        ((∫ r : ℝ, G_conv L r₀ (r - t₀) * Zeta23.mu r : ℝ) : ℂ) := integral_ofReal
    rw [hio, Complex.ofReal_re]
  -- 1. Pole bound
  have hpole_pt : ∀ s : ℂ, s = Complex.I / 2 ∨ s = -Complex.I / 2 →
      |(Zeta23.paperFT (k_main L r₀ t₀) s).re| ≤ 2 * L * Real.exp L := fun s hs => by
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold Zeta23.paperFT
    have hsupp : ∀ u, u ∉ Set.Icc (-L) L →
        k_main L r₀ t₀ u * Complex.exp (Complex.I * s * (u : ℂ)) = 0 := fun u hu => by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      have habs : L < |u| := by
        rcases hu with h | h
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
        · exact lt_of_lt_of_le h (le_abs_self u)
      rw [k_main_eq_zero_of_abs_gt hL_pos r₀ t₀ habs, zero_mul]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hbd : ∀ u ∈ Set.Icc (-L) L, ‖k_main L r₀ t₀ u * Complex.exp (Complex.I * s * (u : ℂ))‖ ≤ Real.exp L := by
      intro u hu
      rw [norm_mul, Complex.norm_exp]
      have hk1 : ‖k_main L r₀ t₀ u‖ ≤ 1 := (norm_k_main_le hr₀ L t₀ u).trans
        (by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three])
      have hexp : Real.exp (Complex.I * s * (u : ℂ)).re ≤ Real.exp L := by
        apply Real.exp_le_exp.mpr
        rcases hs with rfl | rfl <;> simp <;> linarith [hu.1, hu.2]
      calc ‖k_main L r₀ t₀ u‖ * Real.exp (Complex.I * s * (u : ℂ)).re
          ≤ 1 * Real.exp L := mul_le_mul hk1 hexp (Real.exp_pos _).le zero_le_one
        _ = Real.exp L := one_mul _
    calc ‖∫ u in Set.Icc (-L) L, k_main L r₀ t₀ u * Complex.exp (Complex.I * s * (u : ℂ))‖
        ≤ Real.exp L * (volume (Set.Icc (-L) L)).toReal :=
          norm_setIntegral_le_of_norm_le_const (μ := volume) (by simp) hbd
      _ = 2 * L * Real.exp L := by
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hpole : |(Zeta23.paperFT (k_main L r₀ t₀) (Complex.I / 2)).re +
      (Zeta23.paperFT (k_main L r₀ t₀) (-Complex.I / 2)).re| ≤ 4 * L * Real.exp L :=
    (abs_add_le _ _).trans (by linarith [hpole_pt _ (Or.inl rfl), hpole_pt _ (Or.inr rfl)])
  -- 2. Prime bound
  have hprime : |(∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (k_main L r₀ t₀ (Real.log n) + k_main L r₀ t₀ (-Real.log n))).re| ≤ 2 * L * Real.exp L := by
    have hbd_k : ∀ u : ℝ, ‖k_main L r₀ t₀ u‖ ≤ 1 := fun u =>
      (norm_k_main_le hr₀ L t₀ u).trans (by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three])
    have hp := (Complex.abs_re_le_norm _).trans
      (prime_sum_compact_le hL zero_le_one (fun u hu => k_main_eq_zero_of_abs_gt hL_pos r₀ t₀ hu) hbd_k)
    linarith
  -- 3. Gamma difference bound
  have hgam_diff : |(∫ r : ℝ, G_conv L r₀ (r - t₀) * Zeta23.mu r) - (2 * r₀ / (2 * Real.pi)) * L_T T| ≤
      (2 * C_mu + 128 * Real.pi * C_K_bump * (C_Γ + 1)) * (L_T T / L) := by
    have hG_cont : Continuous (fun r : ℝ => G_conv L r₀ (r - t₀)) := by
      have hc : Continuous (fun r : ℝ => ((G_conv L r₀ (r - t₀) : ℝ) : ℂ)) := by
        have heq : (fun r : ℝ => ((G_conv L r₀ (r - t₀) : ℝ) : ℂ)) =
            fun r => FourierTransform.fourier (k_main L r₀ t₀) (-r / (2 * Real.pi)) := by
          ext r; rw [← paperFT_k_main_eq hL_pos hr₀ t₀ r, Zeta23.EF.paperFT_ofReal_eq_fourier]
        rw [heq]
        have hint_k : Integrable (k_main L r₀ t₀) :=
          (contDiff_k_main hL_pos hr₀ t₀).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_k_main hL_pos r₀ t₀)
        exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hint_k).comp
          (continuous_id.neg.div_const _)
      exact Complex.continuous_re.comp hc
    have hG_inv_bd : ∀ r : ℝ, G_conv L r₀ (r - t₀) ≤ (5 + 4 * Real.pi * C_K_bump) * (1 / (1 + (t₀ - r) ^ 2)) := by
      intro r
      by_cases hv : |r - t₀| < 2
      · have hsq : 1 + (t₀ - r) ^ 2 ≤ 5 := by have := abs_lt.mp hv; nlinarith
        have h1 : (1 : ℝ) ≤ 5 * (1 / (1 + (t₀ - r) ^ 2)) := by
          rw [show 5 * (1 / (1 + (t₀ - r) ^ 2)) = 5 / (1 + (t₀ - r) ^ 2) by ring,
              le_div_iff₀ (by positivity)]; linarith
        have h2 : 5 * (1 / (1 + (t₀ - r) ^ 2)) ≤ (5 + 4 * Real.pi * C_K_bump) * (1 / (1 + (t₀ - r) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith [mul_pos Real.pi_pos hK]) (by positivity)
        linarith [G_conv_le_one hL_pos hr₀ (r - t₀)]
      · push Not at hv
        have ht := G_conv_tail_le hL_pos hr₀ hr₀1 hv
        have hsq : 1 + (t₀ - r) ^ 2 ≤ 2 * (r - t₀) ^ 2 := by
          have h1 : (4 : ℝ) ≤ (r - t₀) ^ 2 := by rw [← sq_abs]; nlinarith
          nlinarith [show (t₀ - r) ^ 2 = (r - t₀) ^ 2 by ring]
        have hdiv : 1 / (r - t₀) ^ 2 ≤ 2 * (1 / (1 + (t₀ - r) ^ 2)) := by
          rw [show 2 * (1 / (1 + (t₀ - r) ^ 2)) = 2 / (1 + (t₀ - r) ^ 2) by ring,
              div_le_div_iff₀ (by rw [← sq_abs]; exact sq_pos_of_pos (by linarith)) (by positivity)]
          linarith
        have hL2 : 2 * Real.pi * C_K_bump / L ^ 2 ≤ 2 * Real.pi * C_K_bump :=
          div_le_self (by positivity) (by nlinarith)
        calc G_conv L r₀ (r - t₀)
            ≤ (2 * Real.pi * C_K_bump) * (2 * (1 / (1 + (t₀ - r) ^ 2))) :=
              ht.trans (mul_le_mul hL2 hdiv (by positivity) (by positivity))
          _ ≤ (5 + 4 * Real.pi * C_K_bump) * (1 / (1 + (t₀ - r) ^ 2)) := by
              have : 0 ≤ 1 / (1 + (t₀ - r) ^ 2) := by positivity
              nlinarith
    have hint_G : Integrable (fun r : ℝ => G_conv L r₀ (r - t₀)) := by
      have hdom := (integrable_inv_one_add_sq.comp_sub_left t₀).const_mul (5 + 4 * Real.pi * C_K_bump)
      refine hdom.mono' hG_cont.aestronglyMeasurable (ae_of_all _ fun r => ?_)
      rw [Real.norm_of_nonneg (G_conv_nonneg hL_pos hr₀ _)]
      simpa [one_div] using hG_inv_bd r
    have hint_Gmu : Integrable (fun r : ℝ => G_conv L r₀ (r - t₀) * Zeta23.mu r) := by
      have hdom := (integrable_inv_add_sq_mul_sqrt_abs t₀).const_mul ((5 + 4 * Real.pi * C_K_bump) * C_Γ)
      refine hdom.mono' (hG_cont.mul Zeta23.mu_smooth.continuous).aestronglyMeasurable (ae_of_all _ fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G_conv_nonneg hL_pos hr₀ _)]
      calc G_conv L r₀ (r - t₀) * |Zeta23.mu r|
          ≤ ((5 + 4 * Real.pi * C_K_bump) * (1 / (1 + (t₀ - r) ^ 2))) * (C_Γ * (1 + Real.sqrt |r|)) :=
            mul_le_mul (hG_inv_bd r) (hmu_gb r) (abs_nonneg _) (by positivity)
        _ = (5 + 4 * Real.pi * C_K_bump) * C_Γ * ((1 / (1 + (t₀ - r) ^ 2)) * (1 + Real.sqrt |r|)) := by ring
    have hint_sub : Integrable (fun r : ℝ => G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)) :=
      (hint_Gmu.sub (hint_G.mul_const ((1 / (2 * Real.pi)) * L_T T))).congr
        (ae_of_all _ fun r => by dsimp only [Pi.sub_apply]; ring)
    have hmain_int : ∫ r : ℝ, G_conv L r₀ (r - t₀) = 2 * r₀ := by
      rw [MeasureTheory.integral_sub_right_eq_self (G_conv L r₀) t₀, integral_G_conv hL_pos hr₀]
    have hdiff_eq : (∫ r : ℝ, G_conv L r₀ (r - t₀) * Zeta23.mu r) - (2 * r₀ / (2 * Real.pi)) * L_T T =
        ∫ r : ℝ, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T) := by
      have h1 : (2 * r₀ / (2 * Real.pi)) * L_T T =
          ∫ r : ℝ, G_conv L r₀ (r - t₀) * ((1 / (2 * Real.pi)) * L_T T) := by
        rw [integral_mul_const, hmain_int]; ring
      rw [h1, ← integral_sub hint_Gmu (hint_G.mul_const _)]
      congr 1; ext r; ring
    rw [hdiff_eq]
    set S_near : Set ℝ := {r : ℝ | |r - t₀| ≤ t₀ / 2}
    set S_far : Set ℝ := {r : ℝ | t₀ / 2 < |r - t₀|}
    have hmeas_near : MeasurableSet S_near :=
      measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const
    have hmeas_far : MeasurableSet S_far :=
      measurableSet_lt measurable_const (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
    have hsplit : ∫ r : ℝ, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T) =
        (∫ r in S_near, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)) +
        ∫ r in S_far, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T) := by
      have hdisj : Disjoint S_near S_far := Set.disjoint_left.mpr fun r h1 h2 =>
        not_lt.mpr (show |r - t₀| ≤ t₀ / 2 from h1) (show t₀ / 2 < |r - t₀| from h2)
      have hunion : S_near ∪ S_far = Set.univ := by
        ext r; simp only [S_near, S_far, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_or_gt |r - t₀| (t₀ / 2)
      rw [← setIntegral_union hdisj hmeas_far hint_sub.integrableOn hint_sub.integrableOn,
          hunion, setIntegral_univ]
    rw [hsplit]
    have hnear_abs : |∫ r in S_near, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)| ≤
        2 * C_mu * (L_T T / L) := by
      calc |∫ r in S_near, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)|
          ≤ ∫ r in S_near, |G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ r in S_near, G_conv L r₀ (r - t₀) * C_mu := by
            refine setIntegral_mono_on hint_sub.norm.integrableOn (hint_G.mul_const C_mu).integrableOn hmeas_near
              fun r hr => ?_
            have hrt := abs_le.mp (show |r - t₀| ≤ t₀ / 2 from hr)
            rw [abs_mul, abs_of_nonneg (G_conv_nonneg hL_pos hr₀ _)]
            exact mul_le_mul_of_nonneg_left
              (hmu (T := T) (τ := r) (by linarith) (by linarith) (by linarith))
              (G_conv_nonneg hL_pos hr₀ _)
        _ ≤ ∫ r : ℝ, G_conv L r₀ (r - t₀) * C_mu :=
            setIntegral_le_integral (hint_G.mul_const C_mu)
              (ae_of_all _ fun r => mul_nonneg (G_conv_nonneg hL_pos hr₀ _) hC_mu.le)
        _ = 2 * r₀ * C_mu := by rw [integral_mul_const, hmain_int]
        _ ≤ 2 * C_mu := by nlinarith
        _ ≤ 2 * C_mu * (L_T T / L) := by
            have h1 : 1 ≤ L_T T / L := (one_le_div hL_pos).mpr hLT
            nlinarith
    have hfar_abs : |∫ r in S_far, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)| ≤
        128 * Real.pi * C_K_bump * (C_Γ + 1) * (L_T T / L) := by
      set A_f : ℝ := C_Γ + L_T T
      have hdom_f : IntegrableOn
          (fun r : ℝ => (2 * Real.pi * C_K_bump / L ^ 2) * ((1 / (r - t₀) ^ 2) * (A_f + C_Γ * Real.sqrt |r|))) S_far := by
        refine (((integrable_inv_add_sq_mul_sqrt_abs t₀).const_mul
            ((2 * Real.pi * C_K_bump / L ^ 2) * (2 * (A_f + C_Γ)))).integrableOn (s := S_far)).mono' ?_
          (ae_restrict_of_forall_mem hmeas_far fun r hr => ?_)
        · have hcont : ContinuousOn
              (fun r : ℝ => (2 * Real.pi * C_K_bump / L ^ 2) * ((1 / (r - t₀) ^ 2) * (A_f + C_Γ * Real.sqrt |r|))) S_far := by
            intro r hr
            have hne : (r - t₀) ^ 2 ≠ 0 := by
              rw [← sq_abs]; exact (sq_pos_of_pos (lt_trans (by linarith) (show t₀ / 2 < |r - t₀| from hr))).ne'
            exact (ContinuousAt.mul continuousAt_const (ContinuousAt.mul
              (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 2) hne)
              (continuousAt_const.add (continuousAt_const.mul
                (Real.continuous_sqrt.continuousAt.comp continuous_abs.continuousAt))))).continuousWithinAt
          exact hcont.aestronglyMeasurable hmeas_far
        · rw [Real.norm_of_nonneg (by positivity)]
          have hrt2 : (1 : ℝ) ≤ (r - t₀) ^ 2 := by
            have : (1 : ℝ) ≤ |r - t₀| := by linarith [show t₀ / 2 < |r - t₀| from hr]
            rw [← sq_abs]; nlinarith
          have hcomp : 1 / (r - t₀) ^ 2 ≤ 2 * (1 / (1 + (t₀ - r) ^ 2)) := by
            rw [show (t₀ - r) ^ 2 = (r - t₀) ^ 2 by ring,
                show 2 * (1 / (1 + (r - t₀) ^ 2)) = 2 / (1 + (r - t₀) ^ 2) by ring,
                div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          have hlin : A_f + C_Γ * Real.sqrt |r| ≤ (A_f + C_Γ) * (1 + Real.sqrt |r|) := by
            nlinarith [Real.sqrt_nonneg |r|]
          have h1 := mul_le_mul hcomp hlin (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi * C_K_bump / L ^ 2)
          linarith [show (2 * Real.pi * C_K_bump / L ^ 2) * (2 * (1 / (1 + (t₀ - r) ^ 2)) * ((A_f + C_Γ) * (1 + Real.sqrt |r|))) =
            (2 * Real.pi * C_K_bump / L ^ 2) * (2 * (A_f + C_Γ)) * ((1 / (1 + (t₀ - r) ^ 2)) * (1 + Real.sqrt |r|)) by ring]
      have hle_f : |∫ r in S_far, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)| ≤
          ∫ r in S_far, (2 * Real.pi * C_K_bump / L ^ 2) * ((1 / (r - t₀) ^ 2) * (A_f + C_Γ * Real.sqrt |r|)) := by
        refine abs_integral_le_integral_abs.trans
          (setIntegral_mono_on hint_sub.norm.integrableOn hdom_f hmeas_far fun r hr => ?_)
        rw [abs_mul, abs_of_nonneg (G_conv_nonneg hL_pos hr₀ _)]
        have hv2 : 2 ≤ |r - t₀| := by linarith [show t₀ / 2 < |r - t₀| from hr]
        have hG_t := G_conv_tail_le hL_pos hr₀ hr₀1 hv2
        have hmu_d : |Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T| ≤ A_f + C_Γ * Real.sqrt |r| := by
          have htri := abs_sub (Zeta23.mu r) ((1 / (2 * Real.pi)) * L_T T)
          have h2pi : (1 / (2 * Real.pi)) * L_T T ≤ L_T T := by
            rw [one_div, inv_mul_eq_div]; exact div_le_self (by linarith) (by linarith [Real.pi_gt_three])
          have habs2 : |(1 / (2 * Real.pi)) * L_T T| = (1 / (2 * Real.pi)) * L_T T := abs_of_nonneg (by positivity)
          rw [habs2] at htri
          linarith only [htri, h2pi, hmu_gb r]
        calc G_conv L r₀ (r - t₀) * |Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T|
            ≤ ((2 * Real.pi * C_K_bump / L ^ 2) * (1 / (r - t₀) ^ 2)) * (A_f + C_Γ * Real.sqrt |r|) :=
              mul_le_mul hG_t hmu_d (abs_nonneg _) (by positivity)
          _ = (2 * Real.pi * C_K_bump / L ^ 2) * ((1 / (r - t₀) ^ 2) * (A_f + C_Γ * Real.sqrt |r|)) := by ring
      rw [integral_const_mul] at hle_f
      have htail := integral_tail_inv_sq_le (t₀ := t₀) (A := A_f) (B := C_Γ) (by linarith) (by positivity) hC_Γ.le
      have htail_le : 4 * A_f / t₀ + 12 * C_Γ / Real.sqrt t₀ ≤ 16 * (C_Γ + 1) * L_T T := by
        have hsr1 : 1 ≤ Real.sqrt t₀ := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
        have h1 : 4 * A_f / t₀ ≤ 4 * A_f := div_le_self (by positivity) (by linarith)
        have h2 : 12 * C_Γ / Real.sqrt t₀ ≤ 12 * C_Γ := div_le_self (by positivity) hsr1
        have hA : A_f ≤ (C_Γ + 1) * L_T T := by dsimp only [A_f]; nlinarith only [hC_Γ, hLT5]
        have hC1 : C_Γ ≤ (C_Γ + 1) * L_T T := by nlinarith only [hC_Γ, hLT5]
        linarith only [h1, h2, hA, hC1]
      have hL2 : 1 / L ^ 2 ≤ 1 / L := div_le_div_of_nonneg_left zero_le_one hL_pos (by nlinarith)
      calc |∫ r in S_far, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)|
          ≤ (2 * Real.pi * C_K_bump / L ^ 2) * (16 * (C_Γ + 1) * L_T T) :=
            hle_f.trans (mul_le_mul_of_nonneg_left (htail.trans htail_le) (by positivity))
        _ = 32 * Real.pi * C_K_bump * (C_Γ + 1) * L_T T * (1 / L ^ 2) := by ring
        _ ≤ 32 * Real.pi * C_K_bump * (C_Γ + 1) * L_T T * (1 / L) :=
            mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ ≤ 128 * Real.pi * C_K_bump * (C_Γ + 1) * (L_T T / L) := by
            rw [show 32 * Real.pi * C_K_bump * (C_Γ + 1) * L_T T * (1 / L) =
              32 * Real.pi * C_K_bump * (C_Γ + 1) * (L_T T / L) by ring]
            have hpos : 0 ≤ Real.pi * C_K_bump * (C_Γ + 1) := by positivity
            exact mul_le_mul_of_nonneg_right (by linarith only [hpos]) (by positivity)
    calc |(∫ r in S_near, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)) +
          ∫ r in S_far, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)|
        ≤ |∫ r in S_near, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)| +
          |∫ r in S_far, G_conv L r₀ (r - t₀) * (Zeta23.mu r - (1 / (2 * Real.pi)) * L_T T)| :=
          abs_add_le _ _
      _ ≤ 2 * C_mu * (L_T T / L) + 128 * Real.pi * C_K_bump * (C_Γ + 1) * (L_T T / L) :=
          add_le_add hnear_abs hfar_abs
      _ = (2 * C_mu + 128 * Real.pi * C_K_bump * (C_Γ + 1)) * (L_T T / L) := by ring
  -- Assemble all three bounds
  rw [htsum_eq]
  set xP : ℝ := (Zeta23.paperFT (k_main L r₀ t₀) (Complex.I / 2)).re +
      (Zeta23.paperFT (k_main L r₀ t₀) (-Complex.I / 2)).re
  set xPr : ℝ := (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (k_main L r₀ t₀ (Real.log n) + k_main L r₀ t₀ (-Real.log n))).re
  set xG : ℝ := (∫ r : ℝ, G_conv L r₀ (r - t₀) * Zeta23.mu r) - (2 * r₀ / (2 * Real.pi)) * L_T T
  have hrearr : xP - xPr + (∫ r : ℝ, G_conv L r₀ (r - t₀) * Zeta23.mu r) - (2 * r₀ / (2 * Real.pi)) * L_T T =
      (xP + (-xPr)) + xG := by dsimp only [xG]; ring
  rw [hrearr]
  have htri : |(xP + (-xPr)) + xG| ≤ |xP| + |xPr| + |xG| := by
    calc |(xP + (-xPr)) + xG| ≤ |xP + (-xPr)| + |xG| := abs_add_le _ _
      _ ≤ |xP| + |-xPr| + |xG| := by linarith [abs_add_le xP (-xPr)]
      _ = |xP| + |xPr| + |xG| := by rw [abs_neg]
  have hC1 : 6 * L * Real.exp L ≤ C_G * (L * Real.exp L) := by
    rw [show 6 * L * Real.exp L = 6 * (L * Real.exp L) by ring]
    have hpos : 0 ≤ 2 * C_mu + 128 * Real.pi * C_K_bump * (C_Γ + 1) := by positivity
    exact mul_le_mul_of_nonneg_right (by dsimp only [C_G]; linarith only [hpos]) (by positivity)
  have hC2 : (2 * C_mu + 128 * Real.pi * C_K_bump * (C_Γ + 1)) * (L_T T / L) ≤ C_G * (L_T T / L) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_G]; linarith only []) (by positivity)
  linarith only [htri, hpole, hprime, hgam_diff, hC1, hC2]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `G_conv_tail_le` at `L = 1, r₀ = 1/2, v = 2`. -/
example : G_conv 1 (1 / 2) 2 ≤ (2 * Real.pi * C_K_bump / 1 ^ 2) * (1 / 2 ^ 2) :=
  G_conv_tail_le one_pos (by norm_num) (by norm_num) (by norm_num)

end MultiscaleBulk.Bulk
