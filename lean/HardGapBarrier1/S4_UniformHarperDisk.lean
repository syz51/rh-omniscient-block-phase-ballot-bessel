/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_HarperDecomp
import HardGapBarrier1.SubharmonicDisk.T3C_Loss2Cap

/-!
# Stage 4 — `[1, 2]`-Uniform Harper `I_{-k}` & Unconditional Subharmonic Disk Cap (`S4_UniformHarperDisk`)

100% pure-Mathlib Stage-4 assembly module (`0` `sorry`, `0` custom axioms, `0` analytic-bridge structures):
1. Proves monotonicity of Track 3B's `HarperLargeT` and `harperMasterConst` in `k`
   (`HarperLargeT 2 → HarperLargeT k` on `k ∈ [1, 2]`), deriving the `[1, 2]`-uniform Harper
   negative moment bound `hardgap_harper_I_neg_bound_uniform_Icc_one_two`.
2. Directly instantiates Track 3C's theorems (`T3C_Loss2Cap`) with Track 3B's proved `I_neg` bounds,
   yielding ZERO-external-hypothesis theorems (ONLY `RiemannHypothesis` + `HardGap δ_gap T₀`):
   - `subharmonic_disk_adversarial_bound_uncond` (Theorem 4.1(a)),
   - `subharmonic_disk_loss2_cap_fixed_lambda` (Theorem 4.1(b)),
   - `subharmonic_disk_loss2_cap_uniform` (Theorem 4.1(c), uniform down to
     `M ≥ (log T₀) exp(4 √(log₂ T₀ log₃ T₀))`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.SubharmonicDisk

namespace HardGapBarrier1

noncomputable section

/-! ## 1. Monotonicity of Track-3B Harper Thresholds & Master Constant in `k` -/

private lemma harperBetaMax_antitone {k₁ k₂ C_sl : ℝ}
    (hk₁ : 0 < k₁) (hk12 : k₁ ≤ k₂) (hCsl : 1 ≤ C_sl) :
    harperBetaMax k₂ C_sl ≤ harperBetaMax k₁ C_sl := by
  unfold harperBetaMax
  refine min_le_min ?_ ?_
  · exact Real.exp_le_exp.mpr (by nlinarith)
  · refine pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ 4
    exact one_div_le_one_div_of_le (by linarith) (by nlinarith)

private lemma harperI_mono_beta {β₁ β₂ T₀ : ℝ}
    (hβ₁ : 0 < β₁) (hβ12 : β₁ ≤ β₂) (hll_pos : 0 < Real.log (Real.log T₀)) :
    harperI β₁ T₀ ≤ harperI β₂ T₀ := by
  unfold harperI
  refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num : (1 : ℝ) < 20)).le
  exact Real.log_le_log (mul_pos hβ₁ (sq_pos_of_pos hll_pos))
    (mul_le_mul_of_nonneg_right hβ12 (sq_nonneg _))

private lemma sqStart_mono {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk12 : k₁ ≤ k₂) :
    sqStart k₁ ≤ sqStart k₂ := by
  unfold sqStart
  refine max_le_max_left 8 (Nat.mul_le_mul_left 8 (Nat.ceil_mono ?_))
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  exact Real.log_le_log (by linarith) (by linarith)

private lemma s0V0_antitone {k₁ k₂ T₀ : ℝ} (hk₁ : 0 < k₁) (hk12 : k₁ ≤ k₂) :
    s0V0 k₂ T₀ ≤ s0V0 k₁ T₀ := by
  unfold s0V0
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- Monotonicity of `HarperLargeT` in `k`: for `1 ≤ C_sl`, `0 < k₁ ≤ k₂`,
`HarperLargeT k₂ C_sl C_maj T₀` implies `HarperLargeT k₁ C_sl C_maj T₀`. -/
theorem harperLargeT_of_le {k₁ k₂ C_sl C_maj T₀ : ℝ}
    (hk₁ : 0 < k₁) (hk12 : k₁ ≤ k₂) (hCsl : 1 ≤ C_sl)
    (hL : HarperLargeT k₂ C_sl C_maj T₀) :
    HarperLargeT k₁ C_sl C_maj T₀ := by
  have hk₂ : 0 < k₂ := lt_of_lt_of_le hk₁ hk12
  have hll_pos : 0 < Real.log (Real.log T₀) := by linarith [hL.hll_ge2]
  have hbm_le : harperBetaMax k₂ C_sl ≤ harperBetaMax k₁ C_sl :=
    harperBetaMax_antitone hk₁ hk12 hCsl
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log T₀ := by
    have h1 : Real.exp 2 ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hL.hT_ee2
    have h2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    linarith
  exact
    { hT_ee2 := hL.hT_ee2
      hbm_ll := hL.hbm_ll.trans (mul_le_mul_of_nonneg_right hbm_le (sq_nonneg _))
      hI_ge2 := hL.hI_ge2.trans (harperI_mono_beta (harperBetaMax_pos hk₂) hbm_le hll_pos)
      hx0_e8 := hL.hx0_e8
      hsq_lt_x0 := hL.hsq_lt_x0
      hm0_lt := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (sqStart_mono hk₁.le hk12)).trans hL.hm0_lt
      hll_big_sq := (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by nlinarith : k₁ ^ 2 + k₁ + 10 ≤ k₂ ^ 2 + k₂ + 10) 2)
        (Real.exp_pos 100).le).trans hL.hll_big_sq
      hll_big_s0 := (mul_le_mul (by linarith : 200 * (k₁ + 1) ≤ 200 * (k₂ + 1))
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)).trans hL.hll_big_s0
      hll3_logT := hL.hll3_logT
      hT_pow_sq := (Real.rpow_le_rpow_of_exponent_le hlogT_ge1
        (by nlinarith : 100 * (k₁ ^ 2 + k₁ + 10) ≤ 100 * (k₂ ^ 2 + k₂ + 10))).trans hL.hT_pow_sq
      hCmaj_log := hL.hCmaj_log
      hV0_big := hL.hV0_big.trans (div_le_div_of_nonneg_right (s0V0_antitone hk₁ hk12) (by norm_num))
      hV0_cut := (div_le_div_of_nonneg_right (by nlinarith : 1600 * (k₁ + 1) * C_sl ≤ 1600 * (k₂ + 1) * C_sl)
        (sq_nonneg _)).trans hL.hV0_cut
      hVmax_cut := hL.hVmax_cut
      hX_bfm := hL.hX_bfm }

/-- Monotonicity of `harperMasterConst` in `k`: for `1 ≤ C_sl`, `0 < C_maj`, `0 < k₁ ≤ k₂`,
`harperMasterConst k₁ C_sl C_maj ≤ harperMasterConst k₂ C_sl C_maj`. -/
theorem harperMasterConst_mono {k₁ k₂ C_sl C_maj : ℝ}
    (hk₁ : 0 < k₁) (hk12 : k₁ ≤ k₂) (hCsl : 1 ≤ C_sl) (hCmaj : 0 < C_maj) :
    harperMasterConst k₁ C_sl C_maj ≤ harperMasterConst k₂ C_sl C_maj := by
  have hk₂ : 0 < k₂ := lt_of_lt_of_le hk₁ hk12
  have hbm_pos2 : 0 < harperBetaMax k₂ C_sl := harperBetaMax_pos hk₂
  have hbm_le : harperBetaMax k₂ C_sl ≤ harperBetaMax k₁ C_sl :=
    harperBetaMax_antitone hk₁ hk12 hCsl
  have hdiv_le : 20 * C_sl / harperBetaMax k₁ C_sl ≤ 20 * C_sl / harperBetaMax k₂ C_sl :=
    div_le_div_of_nonneg_left (by positivity) hbm_pos2 hbm_le
  have hsq_le : (sqStart k₁ : ℝ) ≤ (sqStart k₂ : ℝ) := by
    exact_mod_cast sqStart_mono hk₁.le hk12
  have h1 : Real.exp (2 * k₁ * (6 + C_maj + 20 * C_sl / harperBetaMax k₁ C_sl)) ≤
      Real.exp (2 * k₂ * (6 + C_maj + 20 * C_sl / harperBetaMax k₂ C_sl)) := by
    refine Real.exp_le_exp.mpr ?_
    have hnn1 : 0 ≤ 6 + C_maj + 20 * C_sl / harperBetaMax k₁ C_sl := by
      have := harperBetaMax_pos (C_sl := C_sl) hk₁; positivity
    exact mul_le_mul (by linarith) (by linarith) hnn1 (by linarith)
  have h2 : Real.exp (2 * k₁ * (6 + C_maj)) ≤ Real.exp (2 * k₂ * (6 + C_maj)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : 2 * Real.exp (2 * k₁ * ((sqStart k₁ : ℝ) + 80) + 2 + 90 * k₁ ^ 2) ≤
      2 * Real.exp (2 * k₂ * ((sqStart k₂ : ℝ) + 80) + 2 + 90 * k₂ ^ 2) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hprod : 2 * k₁ * ((sqStart k₁ : ℝ) + 80) ≤ 2 * k₂ * ((sqStart k₂ : ℝ) + 80) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    nlinarith
  have h4 : Real.exp (180 * k₁ ^ 2 + 120 * k₁ + 1) ≤ Real.exp (180 * k₂ ^ 2 + 120 * k₂ + 1) :=
    Real.exp_le_exp.mpr (by nlinarith)
  unfold harperMasterConst
  exact add_le_add (mul_le_mul (add_le_add h1 h2) (add_le_add h3 h4) (by positivity) (by positivity)) le_rfl

/-! ## 2. `[1, 2]`-Uniform Harper Continuous Negative Moment `I_{-k}` -/

/-- **`[1, 2]`-Uniform Hard-Gap Harper Continuous Negative Moment Bound:**
For every `δ_gap ∈ (0, 1/2]` and `c > 0`, there exists a single constant `C_unif > 0`
(uniform over all `k ∈ [1, 2]`, `T₀ ≥ exp(exp 2) + 1`, and `c / log T₀ ≤ α ≤ 1/2`) such that
under `RiemannHypothesis` and `HardGap δ_gap T₀`:
`I_neg k α T₀ ≤ C_unif * (min (log T₀) (1 / α)) ^ (k ^ 2)`. -/
theorem hardgap_harper_I_neg_bound_uniform_Icc_one_two
    {δ_gap c : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hc : 0 < c) :
    ∃ C_unif : ℝ, 0 < C_unif ∧
      ∀ k ∈ Set.Icc (1 : ℝ) 2, ∀ T₀ α : ℝ, Real.exp (Real.exp 2) + 1 ≤ T₀ →
        RiemannHypothesis → HardGap δ_gap T₀ →
        c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
        I_neg k α T₀ ≤ C_unif * (min (Real.log T₀) (1 / α)) ^ (k ^ 2) := by
  obtain ⟨C_maj0, hC_maj0, hmaj⟩ := hardgap_prime_sum_majorant_shifted hδ0 hδ_half lambda_unit_pos
  obtain ⟨C_mv, hC_mv, hmv⟩ := cont_dirichletPolyAt_l2_bound
  set C_sl : ℝ := max 1 (C2 lambda_unit δ_gap)
  have hCsl1 : 1 ≤ C_sl := le_max_left _ _
  have h1m_pos : 0 < 1 - Real.exp (-(c / δ_gap)) := by
    have : Real.exp (-(c / δ_gap)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hc hδ0))
    linarith
  have hlogc_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-(c / δ_gap)))) :=
    Real.log_nonneg ((one_le_div h1m_pos).mpr (by linarith [Real.exp_pos (-(c / δ_gap))]))
  set C_maj : ℝ := Real.log (1 / (1 - Real.exp (-(c / δ_gap)))) + C_maj0
  have hCmaj_pos : 0 < C_maj := by linarith
  obtain ⟨T_thr, _, hL2_of⟩ := exists_HarperLargeT (k := (2 : ℝ)) (by norm_num) hCsl1 hCmaj_pos
  have hlogT_thr_nn : 0 ≤ Real.log T_thr :=
    Real.log_nonneg (by
      have : (1 : ℝ) < Real.exp (Real.exp 2) := Real.one_lt_exp_iff.mpr (Real.exp_pos 2)
      linarith [(hL2_of T_thr le_rfl).hT_ee2])
  set C_asymp2 : ℝ := harperMasterConst 2 C_sl C_maj * (1 + C_mv)
  set C_comp2 : ℝ := Real.exp (2 * 2 * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj))
  refine ⟨max C_asymp2 C_comp2, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun k hk T₀ α hT₀ hRH hHG hαc hα_half => ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk.1
  have hk2 : k ≤ 2 := hk.2
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := by linarith
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT_ee2
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans exp_two_le_exp_exp_two hT_ee2.le
  have hT_e1 : Real.exp 1 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by norm_num)) hT_e2
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith [exp_exp_two_gt_four])
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hc hlogT_pos) hαc
  rw [← logScale_eq_min hT_e1 hα_pos]
  have hI_eq : I_neg k α T₀ = (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀),
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) := by
    unfold I_neg
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hI_eq]
  have hpoint : ∀ t ∈ Set.Icc T₀ (2 * T₀), ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → α + lambda_unit / Real.log x ≤ 3 / 2 →
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
      Real.exp (2 * k * (-ccPrimeSum x (α * Real.log x + lambda_unit) t +
        C_sl * (Real.log T₀ / Real.log x) + C_maj)) := by
    intro t ht x hx2 hxT hβ32
    have h1 := hmaj hRH hHG ht.1 ht.2 hx2 (hxT.trans ht.1) hc hαc hβ32
    have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      by_cases hre1 : 1 / 2 + α < 1
      · have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ ⟨h0, by simp; linarith, by simp; linarith⟩
        simp at hre; linarith
      · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    have hnorm_pos : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζ_ne
    have hrew : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
        Real.exp (2 * k * Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)) := by
      rw [Real.rpow_def_of_pos hnorm_pos, Real.log_inv]; congr 1; ring
    rw [hrew]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity))
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogt := log_t_div_two_pi_le_log hT_ee2 ht.1 ht.2
    have hlogt_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [hHG.2.2.1, ht.1]))
    have hslope : C2 lambda_unit δ_gap * (Real.log (t / (2 * Real.pi)) / Real.log x) ≤
        C_sl * (Real.log T₀ / Real.log x) :=
      mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right hlogt hlogx.le)
        (div_nonneg hlogt_nn hlogx.le) (by linarith)
    dsimp only [C_maj]; linarith
  have hf_nn : ∀ t ∈ Set.Icc T₀ (2 * T₀),
      0 ≤ ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) :=
    fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  by_cases hbig : T_thr ≤ T₀
  · have hL : HarperLargeT k C_sl C_maj T₀ :=
      harperLargeT_of_le hk_pos hk2 hCsl1 (hL2_of T₀ hbig)
    let M := HarperMeasureModel.ofContinuous hk_pos hL hC_mv (fun X a hX => hmv X a T₀ hX hT_pos)
    have hpt : ∀ t ∈ Set.Icc T₀ (2 * T₀),
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
        harperMajorantTotal k C_sl C_maj T₀ α t :=
      fun t ht => harper_pointwise_majorant hk_pos hCsl1 hL hα_pos.le hα_half (hpoint t ht)
    have hint := setIntegral_le_of_nonneg_of_le measurableSet_Icc hf_nn hpt
      (continuous_harperMajorantTotal k C_sl C_maj T₀ α).continuousOn.integrableOn_Icc
    have hmast := harper_master_integral_bound hk_pos hCsl1 hL hα_pos.le hα_half M
    have hconst_le : harperMasterConst k C_sl C_maj * (1 + C_mv) ≤ C_asymp2 :=
      mul_le_mul_of_nonneg_right (harperMasterConst_mono hk_pos hk2 hCsl1 hCmaj_pos) (by positivity)
    have hfin : (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀),
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
        C_asymp2 * (logScale T₀ α) ^ (k ^ 2) := by
      have h1 : (1 / T₀) * (harperMasterConst k C_sl C_maj * (1 + C_mv) * T₀ * (logScale T₀ α) ^ (k ^ 2)) =
          harperMasterConst k C_sl C_maj * (1 + C_mv) * (logScale T₀ α) ^ (k ^ 2) := by
        field_simp [hT_pos.ne']
      calc (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀), _
          ≤ (1 / T₀) * (harperMasterConst k C_sl C_maj * (1 + C_mv) * T₀ * (logScale T₀ α) ^ (k ^ 2)) :=
            mul_le_mul_of_nonneg_left (hint.trans (by simpa [M, HarperMeasureModel.ofContinuous,
              HarperMeasureModel.ofUnweighted, mul_assoc] using hmast)) (by positivity)
        _ = harperMasterConst k C_sl C_maj * (1 + C_mv) * (logScale T₀ α) ^ (k ^ 2) := h1
        _ ≤ C_asymp2 * (logScale T₀ α) ^ (k ^ 2) :=
            mul_le_mul_of_nonneg_right hconst_le (by linarith [one_le_logScale_rpow (k := k) hT_e2 hα_half])
    exact hfin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [one_le_logScale_rpow (k := k) hT_e2 hα_half]))
  · push Not at hbig
    have h4T : (4 : ℝ) ≤ T₀ := (exp_exp_two_gt_four.trans hT_ee2).le
    have hβ4 : α + lambda_unit / Real.log 4 ≤ 3 / 2 := by linarith [lambda_unit_div_log_four_le_one]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hpt : ∀ t ∈ Set.Icc T₀ (2 * T₀),
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤ C_comp2 := by
      intro t ht
      refine (hpoint t ht 4 (by norm_num) h4T hβ4).trans (Real.exp_le_exp.mpr ?_)
      have hcc := (abs_le.mp (abs_ccPrimeSum_le (x := 4) (lam := α * Real.log 4 + lambda_unit)
        (by norm_num) (by linarith [mul_nonneg hα_pos.le hlog4_pos.le]) t)).1
      rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at hcc
      have h92 : 46 * 2 / Real.log 4 = 92 / Real.log 4 := by ring
      have hlogT_le : Real.log T₀ ≤ Real.log T_thr := Real.log_le_log hT_pos hbig.le
      have h1 : C_sl * (Real.log T₀ / Real.log 4) ≤ C_sl * (Real.log T_thr / Real.log 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogT_le hlog4_pos.le) (by linarith)
      have hinner_nn : 0 ≤ 92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj := by positivity
      calc 2 * k * (-ccPrimeSum 4 (α * Real.log 4 + lambda_unit) t +
              C_sl * (Real.log T₀ / Real.log 4) + C_maj)
          ≤ 2 * k * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 2 * 2 * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj) :=
            mul_le_mul_of_nonneg_right (by linarith) hinner_nn
    have hint := setIntegral_le_of_nonneg_of_le measurableSet_Icc hf_nn hpt
      (continuous_const (y := C_comp2)).continuousOn.integrableOn_Icc
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith), show 2 * T₀ - T₀ = T₀ by ring] at hint
    calc (1 / T₀) * ∫ t in Set.Icc T₀ (2 * T₀),
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k))
        ≤ (1 / T₀) * (T₀ * C_comp2) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = C_comp2 := by field_simp [hT_pos.ne']
      _ ≤ max C_asymp2 C_comp2 * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max C_asymp2 C_comp2 * (logScale T₀ α) ^ (k ^ 2) :=
          mul_le_mul_of_nonneg_left (one_le_logScale_rpow hT_e2 hα_half)
            (le_trans (Real.exp_pos _).le (le_max_right _ _))

/-! ## 3. Unconditional Subharmonic Disk Theorems (Zero External Hypotheses) -/

private lemma exp_exp_one_lt_exp_exp_two_add_one :
    Real.exp (Real.exp 1) < Real.exp (Real.exp 2) + 1 := by
  have h1 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  linarith [Real.exp_lt_exp.mpr h1]

/-- **Theorem 4.1(a) — Unconditional Subharmonic Disk Adversarial-Boundary Inequality:**
For every `δ_gap ∈ (0, 1/2]`, with ZERO external hypotheses (only `RiemannHypothesis` and
`HardGap δ_gap T₀`), any `Δ_M`-separated `B ⊆ E_gap δ_gap T₀` satisfies the subharmonic disk sum bound. -/
theorem subharmonic_disk_adversarial_bound_uncond {δ_gap : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_disk T_disk : ℝ, 0 < C_disk ∧ Real.exp (Real.exp 1) < T_disk ∧
      ∀ T₀ Δ_M α : ℝ, T_disk ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        0 < Δ_M → 1 / Real.log T₀ ≤ α → α ≤ 1 / 2 →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (1 / T₀) * (∑ t ∈ B,
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
            C_disk * max (1 / α ^ 2) (2 / (α * Δ_M)) :=
  subharmonic_disk_adversarial_bound_of_I_neg hδ0 hδ_half exp_exp_one_lt_exp_exp_two_add_one
    (hardgap_harper_I_neg_bound hδ0 hδ_half)

/-- **Theorem 4.1(b) — Unconditional Subharmonic Disk Loss-`#2` Cap (Fixed `λ > 0`):**
For every `δ_gap ∈ (0, 1/2]`, `λ > 0`, and `ε > 0`, under `RiemannHypothesis` and `HardGap δ_gap T₀`
alone, `loss2BoundaryEnergy B T₀ < ε` for all sufficiently large `T₀` and any `(log T₀)^λ`-separated
`B ⊆ E_gap δ_gap T₀`. -/
theorem subharmonic_disk_loss2_cap_fixed_lambda {δ_gap lam ε : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ T_ε : ℝ, Real.exp (Real.exp 1) < T_ε ∧
      ∀ {T₀ : ℝ}, T_ε ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → (Real.log T₀) ^ lam ≤ |t₁ - t₂|) →
          loss2BoundaryEnergy B T₀ < ε :=
  subharmonic_disk_loss2_cap_of_I_neg hδ0 hδ_half exp_exp_one_lt_exp_exp_two_add_one hlam hε
    (hardgap_harper_I_neg_bound hδ0 hδ_half)

/-- **Theorem 4.1(c) — Unconditional Uniform Subharmonic Disk Loss-`#2` Cap:**
For every `δ_gap ∈ (0, 1/2]` and `ε > 0`, under `RiemannHypothesis` and `HardGap δ_gap T₀` alone,
`loss2BoundaryEnergy B T₀ < ε` uniformly across ALL
`M ≥ (log T₀) * exp(4 * √(log₂ T₀ * log₃ T₀))` and ANY `(M / log T₀)`-separated `B ⊆ E_gap δ_gap T₀`. -/
theorem subharmonic_disk_loss2_cap_uniform {δ_gap ε : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hε : 0 < ε) :
    ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 1)) < T_ε ∧
      ∀ {T₀ M : ℝ}, T_ε ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        Real.log T₀ * Real.exp (4 * Real.sqrt (Real.log (Real.log T₀) * Real.log (Real.log (Real.log T₀)))) ≤ M →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → M / Real.log T₀ ≤ |t₁ - t₂|) →
          loss2BoundaryEnergy B T₀ < ε := by
  obtain ⟨C_unif, hC_unif, hI_unif⟩ :=
    hardgap_harper_I_neg_bound_uniform_Icc_one_two hδ0 hδ_half (by norm_num : (0 : ℝ) < 1 / 2)
  exact subharmonic_disk_loss2_cap_uniform_of_I_neg hδ0 hδ_half exp_exp_one_lt_exp_exp_two_add_one
    hC_unif hε hI_unif

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: all three unconditional Theorem 4.1 Subharmonic Disk bounds instantiate
cleanly at `δ_gap = 1 / 2`, `λ = 1`, `ε = 1 / 10` with ZERO external hypotheses. -/
example :
    (∃ C_disk T_disk : ℝ, 0 < C_disk ∧ Real.exp (Real.exp 1) < T_disk ∧
      ∀ T₀ Δ_M α : ℝ, T_disk ≤ T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
        0 < Δ_M → 1 / Real.log T₀ ≤ α → α ≤ 1 / 2 →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap (1 / 2) T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (1 / T₀) * (∑ t ∈ B,
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
            C_disk * max (1 / α ^ 2) (2 / (α * Δ_M))) ∧
    (∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 1)) < T_ε ∧
      ∀ {T₀ M : ℝ}, T_ε ≤ T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
        Real.log T₀ * Real.exp (4 * Real.sqrt (Real.log (Real.log T₀) * Real.log (Real.log (Real.log T₀)))) ≤ M →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap (1 / 2) T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → M / Real.log T₀ ≤ |t₁ - t₂|) →
          loss2BoundaryEnergy B T₀ < 1 / 10) :=
  ⟨subharmonic_disk_adversarial_bound_uncond (by norm_num) le_rfl,
   subharmonic_disk_loss2_cap_uniform (by norm_num) le_rfl (by norm_num)⟩

end HardGapBarrier1
