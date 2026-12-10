/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.BFHArchimedeanUniform

/-!
# companion-result Seam (c) — Uniform BFH Lemma 2.1 & Higher-Power Split (`BFHLemma21Uniform`)

Completes the uniform (NO `lam_min`!) BFH Lemma 2.1 and prime-power decomposition:
1. `bfh_lemma21_uniform`: universal `C_BFH > 0` under `RiemannHypothesis` for ALL
   `12 ≤ t`, `2 ≤ x ≤ t`, `1 / t ≤ β ≤ 3 / 2`.
2. `neg_ccPrimeSum_le_uniform`: for ALL `2 ≤ x`, `0 < δ`, `t : ℝ`,
   `-ccPrimeSum x (δ log x) t ≤ (P_x x δ t + Q_sq_x x δ t).re + 66 + 6 * Z_lam (δ log x)`.
3. `W_delta_le_prime_sq_uniform`: master pointwise majorant
   `W_delta δ t ≤ (P_x x δ t + Q_sq_x x δ t).re + (log (t / (2π)) / log x + 6) * Z_lam (δ log x) + C_U`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MicroWindow.SeamC

noncomputable section

/-- **Uniform BFH Lemma 2.1 (NO `lam_min`!):**
There exists a universal `C_BFH > 0` such that under `RiemannHypothesis`, for ALL
`12 ≤ t`, `2 ≤ x ≤ t`, and `1 / t ≤ β ≤ 3 / 2`:
`W_delta β t ≤ -ccPrimeSum x (β * log x) t + (log (t / (2π)) / log x) * Z_lam (β * log x) + C_BFH`. -/
theorem bfh_lemma21_uniform :
    ∃ C_BFH : ℝ, 0 < C_BFH ∧
      ∀ {t x β : ℝ}, RiemannHypothesis →
        12 ≤ t → 2 ≤ x → x ≤ t → 1 / t ≤ β → β ≤ 3 / 2 →
        W_delta β t ≤
          -ccPrimeSum x (β * Real.log x) t +
            (Real.log (t / (2 * Real.pi)) / Real.log x) * Z_lam (β * Real.log x) + C_BFH := by
  obtain ⟨C_arch, hC_arch, harch⟩ := archimedean_ccG_integral_uniform_le
  refine ⟨Real.log 3 + 20 + 160 + 6 + C_arch, by positivity,
    fun {t x β} hRH ht hx hxt hβ_lb hβ32 => ?_⟩
  unfold W_delta
  set L : ℝ := Real.log x
  set Lt : ℝ := Real.log (t / (2 * Real.pi))
  have ht_pos : 0 < t := by linarith
  have hβ : 0 < β := lt_of_lt_of_le (one_div_pos.mpr ht_pos) hβ_lb
  have hL : 0 < L := Real.log_pos (by linarith)
  have hL_ge : (1 / 2 : ℝ) ≤ L := by linarith [Real.log_le_log (by norm_num) hx, Real.log_two_gt_d9]
  have hLt_nn : 0 ≤ Lt := Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
  have h1mβ_pos : 0 < 1 - Real.exp (-(β * L)) := one_sub_exp_neg_pos (mul_pos hβ hL)
  have hZ_nn : 0 ≤ Z_lam (β * L) := Z_lam_nonneg (mul_pos hβ hL)
  have hζ2_lb : (1 / 3 : ℝ) ≤ ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := Zeta23.RvM.zeta_lower_bound_two t
  have hlogζ2 : Real.log (‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤ Real.log 3 := by
    rw [Real.log_inv]
    have h1 : Real.log (1 / 3 : ℝ) ≤ Real.log ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
      Real.log_le_log (by norm_num) hζ2_lb
    rw [one_div, Real.log_inv] at h1; linarith
  rcases eq_or_lt_of_le hβ32 with rfl | hβ_lt
  · have hcast2 : (((1 / 2 + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = (2 : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcast2]
    have htail := prime_tail_three_halves_le hx t
    have hprime_lb : -6 ≤ -ccPrimeSum x ((3 / 2 : ℝ) * Real.log x) t := by
      unfold ccPrimeSum; linarith [(abs_le.mp htail).2]
    have hmain_nn : 0 ≤ (Lt / L) * Z_lam (3 / 2 * L) := mul_nonneg (div_nonneg hLt_nn hL.le) hZ_nn
    linarith
  · set δ' : ℝ := 3 / 2 - β
    have hδ' : 0 < δ' := sub_pos.mpr hβ_lt
    have hζβ_ne : riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      by_cases hre1 : 1 / 2 + β < 1
      · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
          ⟨h0, by simp; linarith, by simp; linarith⟩
        have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
        simp at hre; linarith
      · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    obtain ⟨hsumm_had, hst⟩ := hadamard_zeta_ratio_stirling hRH (by linarith) hβ.le hδ'
      (by dsimp only [δ']; linarith) hζβ_ne
    have hst_hi := (abs_le.mp hst).2
    have hcast2 : (((1 / 2 + β + δ' : ℝ) : ℂ) + (t : ℂ) * Complex.I) = (2 : ℂ) + (t : ℂ) * Complex.I := by
      dsimp only [δ']; push_cast; ring
    rw [hcast2] at hst_hi
    have hlog_inv_eq : Real.log (‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) =
        Real.log (‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) +
        Real.log (‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) := by
      have h1 : 0 < ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := lt_of_lt_of_le (by norm_num) hζ2_lb
      have h2 : 0 < ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζβ_ne
      rw [Real.log_div h1.ne' h2.ne', Real.log_inv, Real.log_inv]; ring
    have herr_st : 13 * δ' / t ^ 2 ≤ 20 := by
      have htsq : (1 : ℝ) ≤ t ^ 2 := by nlinarith
      have : 13 * δ' / t ^ 2 ≤ 13 * (3 / 2) / 1 :=
        div_le_div₀ (by positivity) (by dsimp only [δ']; linarith) one_pos htsq
      linarith
    obtain ⟨hwef_summ, hwef_eq⟩ := weil_explicit_formula_ccK0 hRH hβ hβ32 hL t
    have hG_summ_real : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG β (3 / 2) L (t - (ρ : ℂ).im)) := by
      refine (Complex.reCLM.summable hwef_summ).congr fun ρ => by simp [Complex.reCLM_apply]
    have hzero_le : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((β + δ') ^ 2 + (t - (ρ : ℂ).im) ^ 2) / (β ^ 2 + (t - (ρ : ℂ).im) ^ 2)))) ≤
        ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG β (3 / 2) L (t - (ρ : ℂ).im) := by
      refine hsumm_had.tsum_le_tsum (fun ρ => ?_) hG_summ_real
      rw [show β + δ' = 3 / 2 by dsimp only [δ']; ring]
      exact mul_le_mul_of_nonneg_left (ccG_ge_log_ratio hβ hβ32 hL) (Nat.cast_nonneg _)
    have hwef_re : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG β (3 / 2) L (t - (ρ : ℂ).im)) =
        (Zeta23.paperFT (ccModK β (3 / 2) L t) (Complex.I / 2)).re +
        (Zeta23.paperFT (ccModK β (3 / 2) L t) (-Complex.I / 2)).re -
        (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
          (ccModK β (3 / 2) L t (Real.log n) + ccModK β (3 / 2) L t (-Real.log n))).re +
        (1 / (2 * Real.pi)) * ∫ r : ℝ, ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r := by
      have h1 := congrArg Complex.re hwef_eq
      have hlhs_re : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℂ) * (ccG β (3 / 2) L (t - (ρ : ℂ).im) : ℂ)).re =
          ∑' ρ : Zeta23.zetaZeroConfig.carrier,
            (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG β (3 / 2) L (t - (ρ : ℂ).im) := by
        rw [Complex.re_tsum hwef_summ]; exact tsum_congr fun ρ => by simp
      rw [hlhs_re] at h1; rw [h1]
      unfold Zeta23.EF.literatureRHS; simp only [Complex.add_re, Complex.sub_re]
      have hgamma_re : ((1 / (2 * (Real.pi : ℂ))) *
          ∫ r : ℝ, Zeta23.paperFT (ccModK β (3 / 2) L t) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ)).re =
          (1 / (2 * Real.pi)) * ∫ r : ℝ, ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r := by
        have hft_r : ∀ r : ℝ, Zeta23.paperFT (ccModK β (3 / 2) L t) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ) =
            ((ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r : ℝ) : ℂ) := fun r => by
          unfold ccModK; rw [paperFT_ccK0_mod hβ hβ32 hL t r]; push_cast; rfl
        simp_rw [hft_r]
        have hint_ofReal : (∫ r : ℝ, ((ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r : ℝ) : ℂ)) =
            ((∫ r : ℝ, ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r : ℝ) : ℂ) := integral_ofReal
        rw [hint_ofReal, show (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hgamma_re]
    have hk0_le_Z : ccK0 β (3 / 2) L 0 ≤ 3 / 4 + (1 / L) * Z_lam (β * L) := by
      rw [ccK0_zero hβ hβ32 hL]
      have h1m32 : 1 - Real.exp (-(3 / 2 * L)) ≤ 1 := by linarith [Real.exp_pos (-(3 / 2 * L))]
      have hlog_le : Real.log ((1 - Real.exp (-(3 / 2 * L))) / (1 - Real.exp (-(β * L)))) ≤ Z_lam (β * L) := by
        unfold Z_lam
        exact Real.log_le_log (div_pos (one_sub_exp_neg_pos (by positivity)) h1mβ_pos)
          (div_le_div_of_nonneg_right h1m32 h1mβ_pos.le)
      have h2 := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 1 / L by positivity)
      linarith
    have hpole_le : (Zeta23.paperFT (ccModK β (3 / 2) L t) (Complex.I / 2)).re +
        (Zeta23.paperFT (ccModK β (3 / 2) L t) (-Complex.I / 2)).re ≤ 160 := by
      have hp1 := norm_paperFT_ccModK_pole_le hβ hβ32 hL ht_pos (s := Complex.I / 2) (by simp) (by simp)
      have hp2 := norm_paperFT_ccModK_pole_le hβ hβ32 hL ht_pos (s := -Complex.I / 2) (by simp) (by simp; norm_num)
      have hexp_le : Real.exp (L / 2) ≤ Real.sqrt t := by
        have hsq : Real.exp (L / 2) = Real.sqrt x := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < x)]; congr 1; dsimp only [L]; ring
        rw [hsq]; exact Real.sqrt_le_sqrt hxt
      have hfrac_le : 2 * (1 + Real.exp (L / 2)) / t ≤ 4 / Real.sqrt t := by
        have h1 : 1 ≤ Real.sqrt t := by rw [Real.le_sqrt zero_le_one ht_pos.le]; linarith
        have h2 : 2 * (1 + Real.exp (L / 2)) ≤ 4 * Real.sqrt t := by linarith
        have h3 : 4 * Real.sqrt t / t = 4 / Real.sqrt t := by
          field_simp [ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
          exact Real.sq_sqrt ht_pos.le
        rw [← h3]; exact div_le_div_of_nonneg_right h2 ht_pos.le
      have hZ_sqrt : Z_lam (β * L) ≤ 6 * Real.sqrt t := by
        have hbl : 1 / (2 * t) ≤ β * L := by
          have := mul_le_mul hβ_lb hL_ge (by norm_num) (by positivity)
          linarith [show 1 / t * (1 / 2) = 1 / (2 * t) by ring]
        have h1 := (Z_lam_anti (by positivity) hbl).trans (Z_lam_le_log_one_add_inv (by positivity))
        have hinv : 1 + 1 / (1 / (2 * t)) = 1 + 2 * t := by field_simp [ht_pos.ne']
        rw [hinv] at h1
        have h2 : 1 + 2 * t ≤ 3 * t := by linarith
        have h3 := (h1.trans (Real.log_le_log (by positivity) h2)).trans (log_le_two_sqrt (by positivity))
        have h4 : Real.sqrt (3 * t) ≤ 3 * Real.sqrt t := by
          rw [Real.sqrt_mul (by norm_num)]
          exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.sqrt_nonneg t)
        linarith
      have hk0_sqrt : ccK0 β (3 / 2) L 0 ≤ 20 * Real.sqrt t := by
        have h1L : 1 / L ≤ 2 := (div_le_iff₀ hL).mpr (by linarith)
        have h1 : (1 / L) * Z_lam (β * L) ≤ 2 * (6 * Real.sqrt t) := mul_le_mul h1L hZ_sqrt hZ_nn (by norm_num)
        have hsq1 : 1 ≤ Real.sqrt t := by rw [Real.le_sqrt zero_le_one ht_pos.le]; linarith
        linarith
      have hk0_nn : 0 ≤ ccK0 β (3 / 2) L 0 := ccK0_nonneg hβ hβ32 hL 0
      have hprod_le : (2 * (1 + Real.exp (L / 2)) / t) * ccK0 β (3 / 2) L 0 ≤ 80 := by
        calc (2 * (1 + Real.exp (L / 2)) / t) * ccK0 β (3 / 2) L 0
            ≤ (4 / Real.sqrt t) * (20 * Real.sqrt t) := mul_le_mul hfrac_le hk0_sqrt hk0_nn (by positivity)
          _ = 80 := by field_simp [(Real.sqrt_pos.mpr ht_pos).ne']; ring
      have hb1 := (Complex.re_le_norm _).trans (hp1.trans hprod_le)
      have hb2 := (Complex.re_le_norm _).trans (hp2.trans hprod_le)
      linarith
    have hprime_eval : (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
          (ccModK β (3 / 2) L t (Real.log n) + ccModK β (3 / 2) L t (-Real.log n))).re =
        ccPrimeSum x (β * L) t - ccPrimeSum x ((3 / 2 : ℝ) * L) t := by
      have hvan : ∀ n : ℕ, n ∉ Finset.Icc 2 ⌊x⌋₊ →
          ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
            (ccModK β (3 / 2) L t (Real.log n) + ccModK β (3 / 2) L t (-Real.log n)) = 0 := by
        intro n hn
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with hlt2 | hgt
        · interval_cases n <;> simp [ArithmeticFunction.vonMangoldt_apply_one]
        · have hnx : x < (n : ℝ) := (Nat.floor_lt (by linarith)).mp hgt
          have hlog_gt : L < Real.log (n : ℝ) := Real.log_lt_log (by linarith) hnx
          have h1 : ccK0 β (3 / 2) L (Real.log n) = 0 :=
            ccK0_eq_zero_of_abs_gt (lt_of_lt_of_le hlog_gt (le_abs_self _))
          have h2 : ccK0 β (3 / 2) L (-Real.log n) = 0 :=
            ccK0_eq_zero_of_abs_gt (by rw [abs_neg]; exact lt_of_lt_of_le hlog_gt (le_abs_self _))
          simp [ccModK, h1, h2]
      rw [tsum_eq_sum hvan, Complex.re_sum]
      unfold ccPrimeSum; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by linarith))
      have hlogn_le : Real.log (n : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hnx
      have hsum_k : ccModK β (3 / 2) L t (Real.log n) + ccModK β (3 / 2) L t (-Real.log n) =
          ((Real.cos (t * Real.log n) * (2 * ccK0 β (3 / 2) L (Real.log n)) : ℝ) : ℂ) := by
        unfold ccModK; rw [ccK0_even]
        have he1 : Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) +
            Complex.exp (-(Complex.I * (t : ℂ) * ((-Real.log n : ℝ) : ℂ))) =
            ((2 * Real.cos (t * Real.log n) : ℝ) : ℂ) := by
          have ha : -(Complex.I * (t : ℂ) * (Real.log n : ℂ)) = (-((t * Real.log n : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          have hb : -(Complex.I * (t : ℂ) * ((-Real.log n : ℝ) : ℂ)) = ((t * Real.log n : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
          push_cast; ring
        calc Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) * (ccK0 β (3 / 2) L (Real.log n) : ℂ) +
              Complex.exp (-(Complex.I * (t : ℂ) * ((-Real.log n : ℝ) : ℂ))) * (ccK0 β (3 / 2) L (Real.log n) : ℂ)
            = (Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) +
                Complex.exp (-(Complex.I * (t : ℂ) * ((-Real.log n : ℝ) : ℂ)))) * (ccK0 β (3 / 2) L (Real.log n) : ℂ) := by ring
          _ = ((2 * Real.cos (t * Real.log n) : ℝ) : ℂ) * (ccK0 β (3 / 2) L (Real.log n) : ℂ) := by rw [he1]
          _ = _ := by push_cast; ring
      rw [hsum_k, ← Complex.ofReal_mul, Complex.ofReal_re, two_mul_ccK0_eq_w_lambda_sub hβ hβ32 hL hlogn hlogn_le]
      ring
    have htail32 : ccPrimeSum x ((3 / 2 : ℝ) * L) t ≤ 6 := (abs_le.mp (prime_tail_three_halves_le hx t)).2
    have harch_bd := harch ht hx hxt hβ_lb hβ32
    have hmain_cancel : ccK0 β (3 / 2) L 0 * Lt - (δ' / 2) * Lt ≤ (Lt / L) * Z_lam (β * L) := by
      rw [ccK0_zero hβ hβ32 hL]
      have h1m32 : 1 - Real.exp (-(3 / 2 * L)) ≤ 1 := by linarith [Real.exp_pos (-(3 / 2 * L))]
      have hlog_le : Real.log ((1 - Real.exp (-(3 / 2 * L))) / (1 - Real.exp (-(β * L)))) ≤ Z_lam (β * L) := by
        unfold Z_lam
        exact Real.log_le_log (div_pos (one_sub_exp_neg_pos (by positivity)) h1mβ_pos)
          (div_le_div_of_nonneg_right h1m32 h1mβ_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ Lt / L by positivity)
      dsimp only [δ']; linarith [show (1 / L) * Real.log ((1 - Real.exp (-(3 / 2 * L))) / (1 - Real.exp (-(β * L)))) * Lt =
        (Lt / L) * Real.log ((1 - Real.exp (-(3 / 2 * L))) / (1 - Real.exp (-(β * L)))) by ring]
    linarith only [hlog_inv_eq, hst_hi, hlogζ2, herr_st, hzero_le, hwef_re, hpole_le, hprime_eval, htail32, harch_bd, hmain_cancel]

/-- **Uniform Higher-Prime-Power Split (ALL `δ > 0`, NO `lambda_unit` floor!):**
For all `2 ≤ x`, `0 < δ`, and `t : ℝ`:
`-ccPrimeSum x (δ * log x) t ≤ (P_x x δ (1/2 + i t) + Q_sq_x x δ (1/2 + i t)).re + 66 + 6 * Z_lam (δ * log x)`. -/
theorem neg_ccPrimeSum_le_uniform {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) (t : ℝ) :
    -ccPrimeSum x (δ * Real.log x) t ≤
      (P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
        66 + 6 * Z_lam (δ * Real.log x) := by
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlam : 0 < δ * Real.log x := mul_pos hδ hL
  set lam := δ * Real.log x
  unfold ccPrimeSum
  rw [← Finset.sum_neg_distrib]
  set f : ℕ → ℝ := fun n =>
    -((Λ n / Real.log (n : ℝ)) * w_lambda lam (Real.log (n : ℝ) / Real.log x) *
      (Real.cos (t * Real.log (n : ℝ)) / Real.sqrt (n : ℝ)))
  have hpp_only : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, f n = ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter IsPrimePow, f n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 ⌊x⌋₊) IsPrimePow]
    have h0 : ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun n => ¬IsPrimePow n), f n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        simp [f, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2]
    rw [h0, add_zero]
  rw [hpp_only]
  set P1 := (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime
  set P2 := ((Finset.Icc 2 ⌊x⌋₊).filter IsPrimePow).filter (fun n => ¬Nat.Prime n ∧ ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2)
  set P3 := (Finset.Icc 2 ⌊x⌋₊).filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n ∧ ∀ p : ℕ, Nat.Prime p → n ≠ p ^ 2)
  have hpart : (Finset.Icc 2 ⌊x⌋₊).filter IsPrimePow = P1 ∪ (P2 ∪ P3) := by
    ext n; simp only [P1, P2, P3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hIcc, hpp⟩
      by_cases hpr : Nat.Prime n
      · exact Or.inl ⟨hIcc, hpr⟩
      · by_cases hsq : ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2
        · exact Or.inr (Or.inl ⟨⟨hIcc, hpp⟩, hpr, hsq⟩)
        · push Not at hsq; exact Or.inr (Or.inr ⟨hIcc, hpp, hpr, hsq⟩)
    · rintro (⟨hIcc, hpr⟩ | ⟨⟨hIcc, hpp⟩, _, _⟩ | ⟨hIcc, hpp, _, _⟩)
      · exact ⟨hIcc, hpr.isPrimePow⟩
      · exact ⟨hIcc, hpp⟩
      · exact ⟨hIcc, hpp⟩
  have hdisj1 : Disjoint P1 (P2 ∪ P3) := Finset.disjoint_left.mpr fun n h1 h2 => by
    have hpr := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h2 | h3
    · exact (Finset.mem_filter.mp h2).2.1 hpr
    · exact (Finset.mem_filter.mp h3).2.2.1 hpr
  have hdisj2 : Disjoint P2 P3 := Finset.disjoint_left.mpr fun n h2 h3 => by
    obtain ⟨p, hp, rfl⟩ := (Finset.mem_filter.mp h2).2.2
    exact (Finset.mem_filter.mp h3).2.2.2 p hp rfl
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hsum1 : ∑ n ∈ P1, f n = (P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by
    rw [P_x_eq_ccPrimePoly hx (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I), ccPrimePoly, Complex.re_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
    simp only [f, ArithmeticFunction.vonMangoldt_apply_prime hpr, div_self hlogp, one_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_natCast_cpow_neg_half_add_I p hpr.pos t]
    ring
  have hsum2 : ∑ n ∈ P2, f n = (Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by
    rw [Q_sq_x_eq_ccPrimeSqPoly hx (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I), ccPrimeSqPoly, Complex.re_sum]
    have hsqrt_sq : ∀ p : ℕ, Nat.sqrt (p ^ 2) = p := fun p => by rw [sq, Nat.sqrt_eq]
    refine Finset.sum_bij (fun n _ => Nat.sqrt n) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hmem, _, p, hp, rfl⟩ := Finset.mem_filter.mp hn
      have hIcc := (Finset.mem_filter.mp hmem).1
      rw [hsqrt_sq]
      have hp2x : ((p ^ 2 : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hIcc).2) (Nat.floor_le (by linarith))
      have hpsq : (p : ℝ) ≤ Real.sqrt x := by
        rw [Real.le_sqrt (Nat.cast_nonneg p) (by linarith)]; simpa [Nat.cast_pow] using hp2x
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_floor hpsq⟩, hp⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      obtain ⟨_, _, p₁, _, rfl⟩ := Finset.mem_filter.mp hn₁
      obtain ⟨_, _, p₂, _, rfl⟩ := Finset.mem_filter.mp hn₂
      rw [hsqrt_sq, hsqrt_sq] at heq; rw [heq]
    · intro p hp
      obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
      have hpsq : (p : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hIcc).2) (Nat.floor_le (by positivity))
      have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ x := by
        have := (Real.le_sqrt (Nat.cast_nonneg p) (by linarith)).mp hpsq
        simpa [Nat.cast_pow] using this
      refine ⟨p ^ 2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by nlinarith [hpr.two_le], Nat.le_floor hp2_le⟩, hpr.isPrimePow.pow (by omega)⟩,
        Nat.Prime.not_prime_pow (by omega), p, hpr, rfl⟩, hsqrt_sq p⟩
    · intro n hn
      obtain ⟨_, _, p, hp, rfl⟩ := Finset.mem_filter.mp hn
      rw [hsqrt_sq]
      have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        re_natCast_cpow_neg_half_add_I (p ^ 2) (Nat.pow_pos hp.pos) t]
      simp only [f, ArithmeticFunction.vonMangoldt_apply_pow (by omega : 2 ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
      dsimp only [lam]; push_cast; field_simp [hlogp]
  have hsum3 : ∑ n ∈ P3, f n ≤ 66 + 6 * Z_lam lam := by
    have hZ0 : 0 ≤ Z_lam lam := Z_lam_nonneg hlam
    have hterm : ∀ n ∈ P3, f n ≤ (11 + Z_lam lam) * ((Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := fun n hn => by
      have hIcc := (Finset.mem_filter.mp hn).1
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hIcc).1
      have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hIcc).2) (Nat.floor_le (by linarith))
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hu0 : 0 < Real.log (n : ℝ) / Real.log x := div_pos hlogn hL
      have hu1 : Real.log (n : ℝ) / Real.log x ≤ 1 := (div_le_one hL).mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hnx)
      have hw_nn : 0 ≤ w_lambda lam (Real.log (n : ℝ) / Real.log x) := by
        rw [← g_lambda_mul_exp_neg]
        exact mul_nonneg (g_lambda_bounds hlam hu0 hu1).1 (Real.exp_pos _).le
      have hw_le : w_lambda lam (Real.log (n : ℝ) / Real.log x) ≤ 11 + Z_lam lam := by
        have h1 := w_lambda_le_uniform hlam hu0 hu1
        have h2 : 2 * (Real.log (n : ℝ) / Real.log x) * (1 - Real.log (n : ℝ) / Real.log x) ≤ 1 := by
          nlinarith [sq_nonneg (Real.log (n : ℝ) / Real.log x - 1 / 2)]
        nlinarith
      have hcos : -Real.cos (t * Real.log (n : ℝ)) ≤ 1 := by linarith [Real.neg_one_le_cos (t * Real.log (n : ℝ))]
      dsimp only [f]
      have hrew : -((Λ n / Real.log (n : ℝ)) * w_lambda lam (Real.log (n : ℝ) / Real.log x) *
          (Real.cos (t * Real.log (n : ℝ)) / Real.sqrt (n : ℝ))) =
          ((Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) *
            (w_lambda lam (Real.log (n : ℝ) / Real.log x) * (-Real.cos (t * Real.log (n : ℝ)))) := by ring
      rw [hrew]
      have hbase_nn : 0 ≤ (Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) :=
        div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogn.le) (Real.sqrt_nonneg _)
      calc ((Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) *
              (w_lambda lam (Real.log (n : ℝ) / Real.log x) * (-Real.cos (t * Real.log (n : ℝ))))
          ≤ ((Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) * (w_lambda lam (Real.log (n : ℝ) / Real.log x) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos hw_nn) hbase_nn
        _ ≤ ((Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) * (11 + Z_lam lam) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hw_le hbase_nn
        _ = (11 + Z_lam lam) * ((Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := mul_comm _ _
    calc ∑ n ∈ P3, f n
        ≤ ∑ n ∈ P3, (11 + Z_lam lam) * ((Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := Finset.sum_le_sum hterm
      _ = (11 + Z_lam lam) * ∑ n ∈ P3, (Λ n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (11 + Z_lam lam) * 6 := mul_le_mul_of_nonneg_left (sum_higher_primePow_le ⌊x⌋₊) (by linarith)
      _ = 66 + 6 * Z_lam lam := by ring
  rw [hsum1, hsum2, Complex.add_re]; linarith

/-- **Master Uniform Pointwise `W_delta` Bound (combining BFH Lem. 2.1 + Prime-Power Split):**
Under `RiemannHypothesis`, for ALL `12 ≤ t`, `2 ≤ x ≤ t`, `1 / t ≤ δ ≤ 3 / 2`:
`W_delta δ t ≤ (P_x x δ (1/2 + i t) + Q_sq_x x δ (1/2 + i t)).re + (log (t / (2π)) / log x + 6) * Z_lam (δ log x) + C_U`. -/
theorem W_delta_le_prime_sq_uniform :
    ∃ C_U : ℝ, 0 < C_U ∧
      ∀ {t x δ : ℝ}, RiemannHypothesis →
        12 ≤ t → 2 ≤ x → x ≤ t → 1 / t ≤ δ → δ ≤ 3 / 2 →
        W_delta δ t ≤
          (P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
            Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
            (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) + C_U := by
  obtain ⟨C_BFH, hC_BFH, hbfh⟩ := bfh_lemma21_uniform
  refine ⟨C_BFH + 66, by positivity, fun {t x δ} hRH ht hx hxt hδ_lb hδ32 => ?_⟩
  have hδ : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hδ_lb
  have h1 := hbfh hRH ht hx hxt hδ_lb hδ32
  have h2 := neg_ccPrimeSum_le_uniform hx hδ t
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `neg_ccPrimeSum_le_uniform` at `x = 2, δ = 1, t = 0`. -/
example : -ccPrimeSum 2 (1 * Real.log 2) 0 ≤
    (P_x 2 1 (((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) +
      Q_sq_x 2 1 (((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re +
      66 + 6 * Z_lam (1 * Real.log 2) :=
  neg_ccPrimeSum_le_uniform le_rfl one_pos 0

end MicroWindow.SeamC
