/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_GoldenUnitarity
import HardGapBarrier1.HadamardBFH.T2A_BFHLemma21

/-!
# Track 3C — Near-`1` Right-Strip Shift & `E_gap` Boundary Overhang Ceiling (`T3C_RightStripNearAndBdy`)

100% pure-Mathlib bounds from Track 2A (`T2A_HadamardShiftPart2` & `T2A_BFHLemma21`):
1. `I_neg_two_right_near_one`: under `RiemannHypothesis` and `12 ≤ T₀`, for all
   `σ ∈ [1/2, 1/2 + 1 / log T₀]`, `I_neg 2 σ T₀ ≤ exp 6 * I_neg 2 (1 / 2) T₀`.
2. `zeta_inv_sq_le_rpow_quarter_on_E_gap`: under `RiemannHypothesis` and `HardGap δ_gap T₀`
   for `T₀ ≥ T_bdy(δ_gap)`, every `t ∈ E_gap δ_gap T₀` and `0 ≤ α ≤ 1/2` satisfies
   `‖ζ(1/2 + α + i t)‖⁻² ≤ T₀^{1/4}`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set

namespace HardGapBarrier1.SubharmonicDisk

noncomputable section

/-- Under `RiemannHypothesis` and `12 ≤ T₀`, for all `1/2 ≤ σ ≤ 1/2 + 1 / log T₀`:
`I_neg 2 σ T₀ ≤ exp 6 * I_neg 2 (1 / 2) T₀`. -/
theorem I_neg_two_right_near_one (hRH : RiemannHypothesis) {T₀ σ : ℝ}
    (hT₀ : 12 ≤ T₀) (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 1 / 2 + 1 / Real.log T₀) :
    I_neg 2 σ T₀ ≤ Real.exp 6 * I_neg 2 (1 / 2) T₀ := by
  have hT₀_pos : 0 < T₀ := by linarith
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  rcases eq_or_lt_of_le hσ_lo with rfl | hσ_gt
  · have hge1 : (1 : ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
    have hnn : 0 ≤ I_neg 2 (1 / 2) T₀ := by
      unfold I_neg
      exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    nlinarith
  · set d : ℝ := σ - 1 / 2
    have hd_pos : 0 < d := sub_pos.mpr hσ_gt
    have hd_le : d ≤ 1 / Real.log T₀ := by dsimp only [d]; linarith
    have hlogT_gt1 : 1 < Real.log T₀ := by
      have : Real.exp 1 < T₀ := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hT₀
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) this
    have hsum_le : (1 / 2 : ℝ) + d ≤ 3 / 2 := by
      have : 1 / Real.log T₀ < 1 := (div_lt_one hlogT_pos).mpr hlogT_gt1
      linarith
    have hpt : ∀ u ∈ Set.Icc T₀ (2 * T₀),
        ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))) ≤
          Real.exp 6 * ‖riemannZeta (((1 / 2 + 1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))) := by
      intro u hu
      have hu_ge1 : 1 ≤ u := by linarith [hu.1]
      have hζ1_ne : riemannZeta (((1 / 2 + 1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp; norm_num)
      have hζ2_ne : riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
      obtain ⟨_, hst⟩ := HadamardBFH.hadamard_zeta_ratio_stirling hRH hu_ge1 (by norm_num) hd_pos
        hsum_le hζ1_ne
      have hst_lo := (abs_le.mp hst).1
      have htsum_nn : 0 ≤ ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
            ((1 / 2 : ℝ) * Real.log ((((1 / 2 : ℝ) + d) ^ 2 + (u - (ρ : ℂ).im) ^ 2) /
              ((1 / 2 : ℝ) ^ 2 + (u - (ρ : ℂ).im) ^ 2))) :=
        tsum_nonneg fun ρ => mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith))))
      have hu_le : u / (2 * Real.pi) ≤ T₀ := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [hu.2, Real.pi_gt_three]
      have hlogu_le : Real.log (u / (2 * Real.pi)) ≤ Real.log T₀ :=
        Real.log_le_log (by positivity) hu_le
      have hdlog : (d / 2) * Real.log (u / (2 * Real.pi)) ≤ 1 / 2 := by
        have h1 : d * Real.log (u / (2 * Real.pi)) ≤ d * Real.log T₀ :=
          mul_le_mul_of_nonneg_left hlogu_le hd_pos.le
        have h2 : d * Real.log T₀ ≤ 1 := by
          calc d * Real.log T₀ ≤ (1 / Real.log T₀) * Real.log T₀ :=
                mul_le_mul_of_nonneg_right hd_le hlogT_pos.le
            _ = 1 := one_div_mul_cancel hlogT_pos.ne'
        linarith
      have herr : 13 * d / u ^ 2 ≤ 1 := by
        have hd1 : d ≤ 1 := by linarith
        rw [div_le_one (by positivity)]; nlinarith [hu.1, hT₀]
      have hcast : (1 / 2 + 1 / 2 + d : ℝ) = 1 / 2 + σ := by dsimp only [d]; ring
      rw [hcast] at hst_lo
      have hlog_ge : -(3 / 2 : ℝ) ≤
          Real.log (‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                    ‖riemannZeta (((1 / 2 + 1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) := by
        linarith
      have h1_pos : 0 < ‖riemannZeta (((1 / 2 + 1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
        norm_pos_iff.mpr hζ1_ne
      have h2_pos : 0 < ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
        norm_pos_iff.mpr hζ2_ne
      have hrat : Real.exp (-(3 / 2 : ℝ)) ≤
          ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
          ‖riemannZeta (((1 / 2 + 1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
        rw [← Real.exp_log (div_pos h2_pos h1_pos)]
        exact Real.exp_le_exp.mpr hlog_ge
      have hmul : ‖riemannZeta (((1 / 2 + 1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          Real.exp (3 / 2 : ℝ) * ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
        have h := (le_div_iff₀ h1_pos).mp hrat
        have hmul2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (3 / 2 : ℝ)).le
        rw [← mul_assoc, ← Real.exp_add, show (3 / 2 : ℝ) + -(3 / 2 : ℝ) = 0 by ring,
            Real.exp_zero, one_mul] at hmul2
        exact hmul2
      have hpow4 := pow_le_pow_left₀ h1_pos.le hmul 4
      rw [mul_pow, ← Real.exp_nat_mul] at hpow4
      have hinv4 : ∀ x : ℝ, 0 < x → x ^ (-(2 * (2 : ℝ))) = (x ^ 4)⁻¹ := fun x hx => by
        rw [show -(2 * (2 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
      rw [hinv4 _ h2_pos, hinv4 _ h1_pos, inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (pow_pos h2_pos 4) (pow_pos h1_pos 4)]
      have h6 : (4 : ℕ) * (3 / 2 : ℝ) = 6 := by norm_num
      rw [h6] at hpow4
      linarith
    have hcont : ∀ s_re : ℝ, 1 ≤ s_re →
        ContinuousOn (fun u : ℝ => ‖riemannZeta ((s_re : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))
          (Set.Icc T₀ (2 * T₀)) := by
      intro s_re hs_re u hu
      have hs : (s_re : ℂ) + (u : ℂ) * Complex.I ≠ 1 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith [hu.1]
      have hne : riemannZeta ((s_re : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp; exact hs_re)
      have hline : Continuous (fun x : ℝ => (s_re : ℂ) + (x : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ((((differentiableAt_riemannZeta hs).continuousAt.comp
        (f := fun x : ℝ => (s_re : ℂ) + (x : ℂ) * Complex.I) hline.continuousAt).norm).rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hne))).continuousWithinAt
    have hint1 : IntervalIntegrable
        (fun u : ℝ => ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))
        volume T₀ (2 * T₀) :=
      (hcont (1 / 2 + σ) (by linarith)).intervalIntegrable_of_Icc (by linarith)
    have hint2 : IntervalIntegrable
        (fun u : ℝ => Real.exp 6 * ‖riemannZeta (((1 / 2 + 1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (2 : ℝ))))
        volume T₀ (2 * T₀) :=
      ((hcont (1 / 2 + 1 / 2) (by norm_num)).intervalIntegrable_of_Icc (by linarith)).const_mul _
    unfold I_neg
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint1 hint2 hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / T₀)
    linarith

/-- **Pointwise `E_gap` Boundary Overhang Ceiling:**
For any `δ_gap ∈ (0, 1/2]`, there exists `T_bdy > exp(exp 1)` such that under `RiemannHypothesis`
and `HardGap δ_gap T₀` with `T_bdy ≤ T₀`, every `t ∈ E_gap δ_gap T₀` and `0 ≤ α ≤ 1/2` satisfies
`‖ζ(1/2 + α + i t)‖⁻² ≤ T₀^{1/4}`. -/
theorem zeta_inv_sq_le_rpow_quarter_on_E_gap {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ T_bdy : ℝ, Real.exp (Real.exp 1) < T_bdy ∧
      ∀ {T₀ t α : ℝ}, T_bdy ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        t ∈ E_gap δ_gap T₀ → 0 ≤ α → α ≤ 1 / 2 →
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤ T₀ ^ (1 / 4 : ℝ) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨C_maj, hC_maj, hmaj⟩ := HadamardBFH.hardgap_prime_sum_majorant_E_gap hδ0 hδ_half hlog3_pos
  have hC2_pos : 0 < C2 (Real.log 3) δ_gap := by
    unfold C2 κ
    have h1 : 0 ≤ (1 - δ_gap) / (2 * δ_gap) * Real.log 3 := by
      have : 0 ≤ 1 - δ_gap := by linarith
      positivity
    have h2 : 0 < Real.log (1 / (1 - Real.exp (-Real.log 3))) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      apply Real.log_pos; norm_num
    linarith
  set M₀ : ℝ := max (max 100 (32 * C2 (Real.log 3) δ_gap)) (32 * C_maj)
  set T_bdy : ℝ := Real.exp (Real.exp M₀)
  have hM₀_ge : (100 : ℝ) ≤ M₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT_bdy_gt : Real.exp (Real.exp 1) < T_bdy :=
    Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by linarith))
  refine ⟨T_bdy, hT_bdy_gt, fun {T₀ t α} hT₀ hRH hHG htE hα0 hα_half => ?_⟩
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (Real.exp_pos _) hT₀
  have hlogT_ge : Real.exp M₀ ≤ Real.log T₀ := by
    rw [← Real.log_exp (Real.exp M₀)]; exact Real.log_le_log (Real.exp_pos _) hT₀
  have hlog2_ge : M₀ ≤ Real.log (Real.log T₀) := by
    rw [← Real.log_exp M₀]; exact Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hlog2_pos : 0 < Real.log (Real.log T₀) := by linarith
  have hlogT_pos : 0 < Real.log T₀ := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge
  have hlogT_ge_400 : (400 : ℝ) ≤ Real.log T₀ := by
    have h1 : (400 : ℝ) ≤ Real.exp 100 := by
      have h50 : (51 : ℝ) ≤ Real.exp 50 := by linarith [Real.add_one_le_exp (50 : ℝ)]
      have hsq := pow_le_pow_left₀ (by norm_num) h50 2
      rw [← Real.exp_nat_mul] at hsq
      have : (2 : ℕ) * (50 : ℝ) = 100 := by norm_num
      rw [this] at hsq; linarith
    exact h1.trans ((Real.exp_le_exp.mpr hM₀_ge).trans hlogT_ge)
  set x : ℝ := Real.sqrt (Real.log T₀)
  have hx_ge2 : 2 ≤ x := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_le_sqrt (by linarith)
  have hx_le_t : x ≤ t := by
    have h1 : x ≤ Real.log T₀ := Real.sqrt_le_iff.mpr ⟨hlogT_pos.le, by nlinarith⟩
    have h2 : Real.log T₀ ≤ T₀ := by linarith [Real.log_le_sub_one_of_pos hT₀_pos]
    exact h1.trans (h2.trans htE.1)
  have hlogx : Real.log x = (1 / 2 : ℝ) * Real.log (Real.log T₀) := by
    dsimp only [x]; rw [Real.log_sqrt hlogT_pos.le]; ring
  have hlogx_pos : 0 < Real.log x := by rw [hlogx]; positivity
  have hα_sum : α + Real.log 3 / Real.log x ≤ 3 / 2 := by
    have h1 : Real.log 3 / Real.log x ≤ 1 := by
      rw [div_le_one hlogx_pos, hlogx]
      have : Real.log 3 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq := pow_le_pow_left₀ (by norm_num) this 2
        rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
      linarith
    linarith
  have hbound := hmaj hRH hHG htE hx_ge2 hx_le_t hα0 hα_sum
  have hprime_le : -HadamardBFH.ccPrimeSum x (α * Real.log x + Real.log 3) t ≤ x := by
    have habs : |HadamardBFH.ccPrimeSum x (α * Real.log x + Real.log 3) t| ≤ x := by
      unfold HadamardBFH.ccPrimeSum
      calc |∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
              (ArithmeticFunction.vonMangoldt n / Real.log n) *
                w_lambda (α * Real.log x + Real.log 3) (Real.log n / Real.log x) *
                (Real.cos (t * Real.log n) / Real.sqrt n)|
          ≤ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
              |(ArithmeticFunction.vonMangoldt n / Real.log n) *
                w_lambda (α * Real.log x + Real.log 3) (Real.log n / Real.log x) *
                (Real.cos (t * Real.log n) / Real.sqrt n)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 2 ⌊x⌋₊, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
            have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le (by linarith))
            have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            have hu_pos : 0 < Real.log (n : ℝ) / Real.log x := div_pos hlogn_pos hlogx_pos
            have hu_le1 : Real.log (n : ℝ) / Real.log x ≤ 1 :=
              (div_le_one hlogx_pos).mpr (Real.log_le_log (by positivity) hnx)
            have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogn_pos.le
            have hvm_le1 : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
              (div_le_one hlogn_pos).mpr ArithmeticFunction.vonMangoldt_le_log
            have hw_nn : 0 ≤ w_lambda (α * Real.log x + Real.log 3) (Real.log n / Real.log x) :=
              w_lambda_nonneg (by positivity) hu_pos hu_le1
            have hw_le1 : w_lambda (α * Real.log x + Real.log 3) (Real.log n / Real.log x) ≤ 1 := by
              have hunit := global_weight_unitarity_log3 (A := α * Real.log x) (u := Real.log n / Real.log x)
                (by positivity) hu_pos hu_le1
              have hexp1 : 1 ≤ Real.exp (α * Real.log x * (Real.log n / Real.log x)) :=
                Real.one_le_exp (by positivity)
              nlinarith
            have hcos_le : |Real.cos (t * Real.log n) / Real.sqrt n| ≤ 1 := by
              rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
              exact (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr
                ((Real.abs_cos_le_one _).trans (by
                  rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; exact_mod_cast (by omega : 1 ≤ n)))
            rw [abs_mul, abs_mul, abs_of_nonneg hvm_nn, abs_of_nonneg hw_nn]
            have h12 : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) *
                w_lambda (α * Real.log x + Real.log 3) (Real.log n / Real.log x) ≤ 1 := by nlinarith
            nlinarith [abs_nonneg (Real.cos (t * Real.log n) / Real.sqrt n)]
        _ ≤ x := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
            have hle : (⌊x⌋₊ + 1 - 2 : ℕ) ≤ ⌊x⌋₊ := by omega
            exact (by exact_mod_cast hle : ((⌊x⌋₊ + 1 - 2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    linarith [(abs_le.mp habs).1]
  have hx_le_log : x ≤ (1 / 20 : ℝ) * Real.log T₀ := by
    have hsq : (20 : ℝ) ≤ x := by
      have h400 : Real.sqrt 400 = 20 := by
        rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h400]
      exact Real.sqrt_le_sqrt hlogT_ge_400
    have hxx : x * x = Real.log T₀ := Real.mul_self_sqrt hlogT_pos.le
    nlinarith
  have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos htE.1
  have hlogt_le : Real.log (t / (2 * Real.pi)) ≤ Real.log T₀ := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [htE.2.1, Real.pi_gt_three]
  have hC2_term : C2 (Real.log 3) δ_gap * (Real.log (t / (2 * Real.pi)) / Real.log x) ≤
      (1 / 16 : ℝ) * Real.log T₀ := by
    have h1 : Real.log (t / (2 * Real.pi)) / Real.log x ≤
        2 * Real.log T₀ / Real.log (Real.log T₀) := by
      rw [hlogx, show 2 * Real.log T₀ / Real.log (Real.log T₀) = Real.log T₀ / ((1 / 2 : ℝ) * Real.log (Real.log T₀)) by ring]
      exact div_le_div_of_nonneg_right hlogt_le (by positivity)
    have h2 : C2 (Real.log 3) δ_gap * (2 * Real.log T₀ / Real.log (Real.log T₀)) ≤
        (1 / 16 : ℝ) * Real.log T₀ := by
      have hM1 : 32 * C2 (Real.log 3) δ_gap ≤ Real.log (Real.log T₀) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlog2_ge
      rw [mul_div_assoc', div_le_iff₀ hlog2_pos]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hC2_pos.le).trans h2
  have hCmaj_le : C_maj ≤ (1 / 80 : ℝ) * Real.log T₀ := by
    have hexp_sq : M₀ ^ 2 / 4 ≤ Real.exp M₀ := by
      have h1 : 1 + M₀ / 2 ≤ Real.exp (M₀ / 2) := by linarith [Real.add_one_le_exp (M₀ / 2)]
      have hsq := pow_le_pow_left₀ (by linarith) h1 2
      rw [← Real.exp_nat_mul] at hsq
      have : (2 : ℕ) * (M₀ / 2) = M₀ := by push_cast; ring
      rw [this] at hsq; nlinarith
    have hM2' : 32 * C_maj ≤ M₀ := le_max_right _ _
    nlinarith
  have hlog_inv_le : Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
      (1 / 8 : ℝ) * Real.log T₀ := by
    linarith [hbound, hprime_le, hx_le_log, hC2_term, hCmaj_le]
  have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · intro h0
      have hd := htE.2.2 t (by simpa using h0)
      rw [sub_self, abs_zero] at hd
      have hlt_pos : 0 < Real.log (t / (2 * Real.pi)) := by
        apply Real.log_pos; rw [one_lt_div (by positivity)]; linarith [htE.1, hHG.2.2.1]
      have : 0 < (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / Real.log (t / (2 * Real.pi))) := by positivity
      linarith
    · intro h0
      by_cases h1 : 1 / 2 + α < 1
      · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
          ⟨h0, by simp; linarith, by simp; linarith⟩
        have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
        simp at hre; linarith
      · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hnorm_pos : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr hζ_ne
  have hinv_le : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
      Real.exp ((1 / 8 : ℝ) * Real.log T₀) := by
    rw [← Real.exp_log (inv_pos.mpr hnorm_pos)]
    exact Real.exp_le_exp.mpr hlog_inv_le
  have hsq := pow_le_pow_left₀ (inv_pos.mpr hnorm_pos).le hinv_le 2
  rw [← Real.exp_nat_mul] at hsq
  have hlhs : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) =
      (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ^ 2 := by
    rw [Real.rpow_neg hnorm_pos.le, Real.rpow_two, inv_pow]
  have hrhs : Real.exp ((2 : ℕ) * ((1 / 8 : ℝ) * Real.log T₀)) = T₀ ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hT₀_pos]; congr 1; push_cast; ring
  rw [hlhs, ← hrhs]
  exact hsq

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `zeta_inv_sq_le_rpow_quarter_on_E_gap` instantiates at `δ_gap = 1 / 2`. -/
example :
    ∃ T_bdy : ℝ, Real.exp (Real.exp 1) < T_bdy ∧
      ∀ {T₀ t α : ℝ}, T_bdy ≤ T₀ → RiemannHypothesis → HardGap (1 / 2) T₀ →
        t ∈ E_gap (1 / 2) T₀ → 0 ≤ α → α ≤ 1 / 2 →
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤ T₀ ^ (1 / 4 : ℝ) :=
  zeta_inv_sq_le_rpow_quarter_on_E_gap (by norm_num) le_rfl

end HardGapBarrier1.SubharmonicDisk
