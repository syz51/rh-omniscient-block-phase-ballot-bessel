/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HadamardBFH.T2A_BFHLemma21Part2
import HardGapBarrier1.HadamardBFH.T2A_HadamardShift

/-!
# Track 2A — `BFH` Lem. 2.1 & Hard-Gap Prime-Sum Majorants (`T2A_BFHLemma21`)

Assembles the Track 2A headline theorems in 100% pure Mathlib (`0` `sorry`, standard axioms only):
1. `bfh_lemma21`: explicit Carneiro–Chandee / `BFH` (`2610.27591v1` Lem. 2.1) prime-sum upper
   bound on `log ‖ζ(1/2 + β + i t)‖⁻¹` directly from `RiemannHypothesis` for `t ≥ 12`,
   `2 ≤ x ≤ t`, `0 < β ≤ 3 / 2`, `lam_min ≤ β * log x`.
2. `hardgap_prime_sum_majorant_E_gap`: Hard-Gap prime-sum majorant on `E_gap δ_gap T₀` with
   slope `C2 lam₀ δ_gap` (and unitarity corollaries at `lam₀ = lambda_unit` and `lam₀ = log 3`).
3. `hardgap_prime_sum_majorant_shifted`: Hard-Gap prime-sum majorant on `[T₀, 2 T₀]` for
   `c / log T₀ ≤ α` with explicit `log (1 / (1 - exp (-(c / δ_gap))))` ceiling.
4. `hardgap_prime_sum_majorant_simple_zero`: Hard-Gap discrete prime-sum majorant on
   `log (log(γ₀ / (2π)) / ‖ζ'(1/2 + i γ₀)‖)` at simple zeros `ρ = 1/2 + i γ₀` in `[T₀, 2 T₀]`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Filter Topology

namespace HardGapBarrier1.HadamardBFH

noncomputable section

/-- The explicit Carneiro–Chandee Dirichlet polynomial
`P(x, λ, t) = ∑_{2 ≤ n ≤ ⌊x⌋} (Λ n / log n) * w_λ(log n / log x) * cos(t log n) / √n`. -/
def ccPrimeSum (x lam t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
    (ArithmeticFunction.vonMangoldt n / Real.log n) *
      w_lambda lam (Real.log n / Real.log x) *
      (Real.cos (t * Real.log n) / Real.sqrt n)

/-- **Carneiro–Chandee / `BFH` (`2610.27591v1`) Lemma 2.1:**
For any `lam_min > 0`, there exists `C_BFH > 0` such that under `RiemannHypothesis`,
for all `t ≥ 12`, `2 ≤ x ≤ t`, `0 < β ≤ 3 / 2`, and `lam_min ≤ β * log x`:
`log ‖ζ(1/2 + β + i t)‖⁻¹ ≤ -ccPrimeSum x (β * log x) t + (log (t / (2π)) / log x) * log (1 / (1 - x^{-β})) + C_BFH`. -/
theorem bfh_lemma21 {lam_min : ℝ} (hlam : 0 < lam_min) :
    ∃ C_BFH : ℝ, 0 < C_BFH ∧
      ∀ {t x β : ℝ}, RiemannHypothesis →
        12 ≤ t → 2 ≤ x → x ≤ t → 0 < β → β ≤ 3 / 2 → lam_min ≤ β * Real.log x →
        Real.log (‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
          -ccPrimeSum x (β * Real.log x) t +
            (Real.log (t / (2 * Real.pi)) / Real.log x) *
              Real.log (1 / (1 - Real.exp (-(β * Real.log x)))) + C_BFH := by
  obtain ⟨C_arch, hC_arch, harch⟩ := archimedean_ccG_integral_le hlam
  have h1m_pos : 0 < 1 - Real.exp (-lam_min) := one_sub_exp_neg_pos hlam
  have hlog_lam_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-lam_min))) :=
    Real.log_nonneg ((one_le_div h1m_pos).mpr (by linarith [Real.exp_pos (-lam_min)]))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set K₀ : ℝ := 3 / 4 + (1 / Real.log 2) * Real.log (1 / (1 - Real.exp (-lam_min)))
  refine ⟨Real.log 3 + 20 + 8 * K₀ + 6 + C_arch, by positivity,
    fun {t x β} hRH ht hx hxt hβ hβ32 hβL => ?_⟩
  set L : ℝ := Real.log x
  set Lt : ℝ := Real.log (t / (2 * Real.pi))
  have hL : 0 < L := Real.log_pos (by linarith)
  have hLt_nn : 0 ≤ Lt := Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
  have h1mβ_pos : 0 < 1 - Real.exp (-(β * L)) := one_sub_exp_neg_pos (mul_pos hβ hL)
  have hlogβ_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-(β * L)))) :=
    Real.log_nonneg ((one_le_div h1mβ_pos).mpr (by linarith [Real.exp_pos (-(β * L))]))
  have hζ2_lb : (1 / 3 : ℝ) ≤ ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
    Zeta23.RvM.zeta_lower_bound_two t
  have hlogζ2 : Real.log (‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤ Real.log 3 := by
    rw [Real.log_inv]
    have h1 : Real.log (1 / 3 : ℝ) ≤ Real.log ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
      Real.log_le_log (by norm_num) hζ2_lb
    rw [one_div, Real.log_inv] at h1
    linarith
  rcases eq_or_lt_of_le hβ32 with rfl | hβ_lt
  · -- Endpoint `β = 3 / 2`: direct from `zeta_lower_bound_two` + `prime_tail_three_halves_le`
    have hcast2 : (((1 / 2 + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = (2 : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcast2]
    have htail := prime_tail_three_halves_le hx t
    have hprime_lb : -6 ≤ -ccPrimeSum x ((3 / 2 : ℝ) * Real.log x) t := by
      unfold ccPrimeSum; linarith [(abs_le.mp htail).2]
    have hmain_nn : 0 ≤ (Lt / L) * Real.log (1 / (1 - Real.exp (-(3 / 2 * L)))) :=
      mul_nonneg (div_nonneg hLt_nn hL.le) hlogβ_nn
    have hK₀_nn : 0 ≤ K₀ := by dsimp only [K₀]; positivity
    linarith [hlogζ2, hprime_lb, hmain_nn, hK₀_nn, hC_arch]
  · -- Interior `0 < β < 3 / 2`: Hadamard shift to `Re = 2` + `weil_explicit_formula_ccK0`
    set δ' : ℝ := 3 / 2 - β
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
      have htsq : (1 : ℝ) ≤ t ^ 2 := by
        have h1 : (1 : ℝ) ≤ t := by linarith
        rw [sq]; exact le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1) (mul_le_mul h1 h1 zero_le_one (by linarith))
      have : 13 * δ' / t ^ 2 ≤ 13 * (3 / 2) / 1 :=
        div_le_div₀ (by positivity) (by dsimp only [δ']; linarith) one_pos htsq
      linarith
    -- Majorize the Hadamard zero sum by `∑'_ρ m_ρ ccG β (3/2) L (t - ρ.im)`
    obtain ⟨hwef_summ, hwef_eq⟩ := weil_explicit_formula_ccK0 hRH hβ hβ32 hL t
    have hG_summ_real : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG β (3 / 2) L (t - (ρ : ℂ).im)) := by
      have hre := Complex.reCLM.summable hwef_summ
      refine hre.congr fun ρ => ?_
      simp [Complex.reCLM_apply]
    have hzero_le : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((β + δ') ^ 2 + (t - (ρ : ℂ).im) ^ 2) / (β ^ 2 + (t - (ρ : ℂ).im) ^ 2)))) ≤
        ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ccG β (3 / 2) L (t - (ρ : ℂ).im) := by
      refine hsumm_had.tsum_le_tsum (fun ρ => ?_) hG_summ_real
      have hbd : β + δ' = 3 / 2 := by dsimp only [δ']; ring
      rw [hbd]
      exact mul_le_mul_of_nonneg_left (ccG_ge_log_ratio hβ hβ32 hL) (Nat.cast_nonneg _)
    -- Take real parts of `hwef_eq`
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
        rw [Complex.re_tsum hwef_summ]
        exact tsum_congr fun ρ => by simp
      rw [hlhs_re] at h1
      rw [h1]
      unfold Zeta23.EF.literatureRHS
      simp only [Complex.add_re, Complex.sub_re]
      have hgamma_re : ((1 / (2 * (Real.pi : ℂ))) *
          ∫ r : ℝ, Zeta23.paperFT (ccModK β (3 / 2) L t) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ)).re =
          (1 / (2 * Real.pi)) * ∫ r : ℝ, ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r := by
        have hft_r : ∀ r : ℝ, Zeta23.paperFT (ccModK β (3 / 2) L t) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ) =
            ((ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r : ℝ) : ℂ) := fun r => by
          unfold ccModK; rw [paperFT_ccK0_mod hβ hβ32 hL t r]; push_cast; rfl
        simp_rw [hft_r]
        have hint_ofReal : (∫ r : ℝ, ((ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r : ℝ) : ℂ)) =
            ((∫ r : ℝ, ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r : ℝ) : ℂ) :=
          integral_ofReal
        rw [hint_ofReal, show (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hgamma_re]
    -- Bound Pole Term via `norm_paperFT_ccModK_pole_le`
    have hk0_le_K₀ : ccK0 β (3 / 2) L 0 ≤ K₀ := by
      rw [ccK0_zero hβ hβ32 hL]
      have h1 : (3 / 2 - β) / 2 ≤ 3 / 4 := by linarith
      have hlogL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx
      have hinvL : 1 / L ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hlog2_pos hlogL
      have h1m32 : 1 - Real.exp (-(3 / 2 * L)) ≤ 1 := by linarith [Real.exp_pos (-(3 / 2 * L))]
      have h1m_le : 1 - Real.exp (-lam_min) ≤ 1 - Real.exp (-(β * L)) := by
        linarith [Real.exp_le_exp.mpr (show -(β * L) ≤ -lam_min by linarith)]
      have hrat : (1 - Real.exp (-(3 / 2 * L))) / (1 - Real.exp (-(β * L))) ≤ 1 / (1 - Real.exp (-lam_min)) :=
        div_le_div₀ zero_le_one h1m32 h1m_pos h1m_le
      have hlog_le : Real.log ((1 - Real.exp (-(3 / 2 * L))) / (1 - Real.exp (-(β * L)))) ≤
          Real.log (1 / (1 - Real.exp (-lam_min))) :=
        Real.log_le_log (div_pos (one_sub_exp_neg_pos (by positivity)) h1mβ_pos) hrat
      have hterm2 : (1 / L) * Real.log ((1 - Real.exp (-(3 / 2 * L))) / (1 - Real.exp (-(β * L)))) ≤
          (1 / Real.log 2) * Real.log (1 / (1 - Real.exp (-lam_min))) := by
        calc (1 / L) * Real.log ((1 - Real.exp (-(3 / 2 * L))) / (1 - Real.exp (-(β * L))))
            ≤ (1 / L) * Real.log (1 / (1 - Real.exp (-lam_min))) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ ≤ (1 / Real.log 2) * Real.log (1 / (1 - Real.exp (-lam_min))) :=
              mul_le_mul_of_nonneg_right hinvL hlog_lam_nn
      dsimp only [K₀]; linarith
    have hpole_le : (Zeta23.paperFT (ccModK β (3 / 2) L t) (Complex.I / 2)).re +
        (Zeta23.paperFT (ccModK β (3 / 2) L t) (-Complex.I / 2)).re ≤ 8 * K₀ := by
      have hp1 := norm_paperFT_ccModK_pole_le hβ hβ32 hL (by linarith : 0 < t)
        (s := Complex.I / 2) (by simp) (by simp)
      have hp2 := norm_paperFT_ccModK_pole_le hβ hβ32 hL (by linarith : 0 < t)
        (s := -Complex.I / 2) (by simp) (by simp; norm_num)
      have hexp_le : Real.exp (L / 2) ≤ t := by
        have hsq : Real.exp (L / 2) = Real.sqrt x := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < x)]; congr 1; dsimp only [L]; ring
        rw [hsq]
        have hsqrt_le : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        exact le_trans hsqrt_le hxt
      have hfrac_le : 2 * (1 + Real.exp (L / 2)) / t ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hk0_nn : 0 ≤ ccK0 β (3 / 2) L 0 := ccK0_nonneg hβ hβ32 hL 0
      have hb1 : (Zeta23.paperFT (ccModK β (3 / 2) L t) (Complex.I / 2)).re ≤ 4 * K₀ :=
        le_trans (Complex.re_le_norm _) (le_trans hp1 (mul_le_mul hfrac_le hk0_le_K₀ hk0_nn (by norm_num)))
      have hb2 : (Zeta23.paperFT (ccModK β (3 / 2) L t) (-Complex.I / 2)).re ≤ 4 * K₀ :=
        le_trans (Complex.re_le_norm _) (le_trans hp2 (mul_le_mul hfrac_le hk0_le_K₀ hk0_nn (by norm_num)))
      linarith
    -- Evaluate Prime Sum via `two_mul_ccK0_eq_w_lambda_sub` + `prime_tail_three_halves_le`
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
      unfold ccPrimeSum
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by linarith))
      have hlogn_le : Real.log (n : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hnx
      have hsum_k : ccModK β (3 / 2) L t (Real.log n) + ccModK β (3 / 2) L t (-Real.log n) =
          ((Real.cos (t * Real.log n) * (2 * ccK0 β (3 / 2) L (Real.log n)) : ℝ) : ℂ) := by
        unfold ccModK
        rw [ccK0_even]
        have he1 : Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) +
            Complex.exp (-(Complex.I * (t : ℂ) * ((-Real.log n : ℝ) : ℂ))) =
            ((2 * Real.cos (t * Real.log n) : ℝ) : ℂ) := by
          have ha : -(Complex.I * (t : ℂ) * (Real.log n : ℂ)) = (-((t * Real.log n : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          have hb : -(Complex.I * (t : ℂ) * ((-Real.log n : ℝ) : ℂ)) = ((t * Real.log n : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
              ← Complex.ofReal_cos]
          push_cast; ring
        calc Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) * (ccK0 β (3 / 2) L (Real.log n) : ℂ) +
              Complex.exp (-(Complex.I * (t : ℂ) * ((-Real.log n : ℝ) : ℂ))) * (ccK0 β (3 / 2) L (Real.log n) : ℂ)
            = (Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) +
                Complex.exp (-(Complex.I * (t : ℂ) * ((-Real.log n : ℝ) : ℂ)))) * (ccK0 β (3 / 2) L (Real.log n) : ℂ) := by ring
          _ = ((2 * Real.cos (t * Real.log n) : ℝ) : ℂ) * (ccK0 β (3 / 2) L (Real.log n) : ℂ) := by rw [he1]
          _ = ((Real.cos (t * Real.log n) * (2 * ccK0 β (3 / 2) L (Real.log n)) : ℝ) : ℂ) := by push_cast; ring
      rw [hsum_k, ← Complex.ofReal_mul, Complex.ofReal_re,
          two_mul_ccK0_eq_w_lambda_sub hβ hβ32 hL hlogn hlogn_le]
      ring
    have htail_le : ccPrimeSum x ((3 / 2 : ℝ) * L) t ≤ 6 :=
      (abs_le.mp (prime_tail_three_halves_le hx t)).2
    -- Archimedean Gamma term + exact cancellation of `((3/2 - β) / 2) * Lt`
    have harch_bd : (1 / (2 * Real.pi)) * ∫ r : ℝ, ccG β (3 / 2) L (t - r) * Zeta23.EF.gammaBracket r ≤
        ccK0 β (3 / 2) L 0 * Lt + C_arch := harch ht hx hxt hβ hβ32 hβL
    have hst_hi' : Real.log (‖riemannZeta (2 + (t : ℂ) * Complex.I)‖ /
          ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) -
        ((∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult ρ : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((β + δ') ^ 2 + (t - (ρ : ℂ).im) ^ 2) / (β ^ 2 + (t - (ρ : ℂ).im) ^ 2)))) -
          (δ' / 2) * Lt) ≤ 13 * δ' / t ^ 2 := hst_hi
    have hgamma_cancel : ccK0 β (3 / 2) L 0 * Lt - (δ' / 2) * Lt ≤
        (Lt / L) * Real.log (1 / (1 - Real.exp (-(β * L)))) := by
      rw [ccK0_zero hβ hβ32 hL]
      have h1 : (3 / 2 - β) / 2 = δ' / 2 := rfl
      rw [h1]
      have hlog_le : Real.log ((1 - Real.exp (-(3 / 2 * L))) / (1 - Real.exp (-(β * L)))) ≤
          Real.log (1 / (1 - Real.exp (-(β * L)))) :=
        Real.log_le_log (div_pos (one_sub_exp_neg_pos (by positivity)) h1mβ_pos)
          (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(3 / 2 * L))]) h1mβ_pos.le)
      have halg : (δ' / 2 + (1 / L) * Real.log ((1 - Real.exp (-(3 / 2 * L))) / (1 - Real.exp (-(β * L))))) * Lt -
          (δ' / 2) * Lt = (Lt / L) * Real.log ((1 - Real.exp (-(3 / 2 * L))) / (1 - Real.exp (-(β * L)))) := by ring
      rw [halg]
      exact mul_le_mul_of_nonneg_left hlog_le (div_nonneg hLt_nn hL.le)
    linarith [hlog_inv_eq, hlogζ2, hst_hi', herr_st, hzero_le, hwef_re, hpole_le, hprime_eval,
      htail_le, harch_bd, hgamma_cancel]

/-! ## Headline Hard-Gap Prime-Sum Majorant Theorems -/

/-- **Hard-Gap Prime-Sum Majorant 1 (`E_gap`):**
Under `RiemannHypothesis` and `HardGap δ_gap T₀`, for any `lam₀ > 0`, `t ∈ E_gap δ_gap T₀`,
`2 ≤ x ≤ t`, `0 ≤ α`, and `α + lam₀ / log x ≤ 3 / 2`:
`log ‖ζ(1/2 + α + i t)‖⁻¹ ≤ -ccPrimeSum x (α * log x + lam₀) t + C2 lam₀ δ_gap * (log(t/(2π)) / log x) + C_maj`. -/
theorem hardgap_prime_sum_majorant_E_gap {δ_gap lam₀ : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hlam₀ : 0 < lam₀) :
    ∃ C_maj : ℝ, 0 < C_maj ∧
      ∀ {T₀ t x α : ℝ}, RiemannHypothesis → HardGap δ_gap T₀ →
        t ∈ E_gap δ_gap T₀ → 2 ≤ x → x ≤ t → 0 ≤ α → α + lam₀ / Real.log x ≤ 3 / 2 →
        Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
          -ccPrimeSum x (α * Real.log x + lam₀) t +
            C2 lam₀ δ_gap * (Real.log (t / (2 * Real.pi)) / Real.log x) + C_maj := by
  obtain ⟨C_gap, hC_gap, hshift⟩ := hardgap_vertical_shift_E_gap hδ0 hδ_half
  obtain ⟨C_BFH, hC_BFH, hbfh⟩ := bfh_lemma21 hlam₀
  refine ⟨C_gap + C_BFH, by positivity, fun {T₀ t x α} hRH hHG htE hx hxt hα hβ32 => ?_⟩
  set L : ℝ := Real.log x
  set δ : ℝ := lam₀ / L
  set β : ℝ := α + δ
  have hL : 0 < L := Real.log_pos (by linarith)
  have hδ : 0 < δ := div_pos hlam₀ hL
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβL_eq : β * L = α * L + lam₀ := by dsimp only [β, δ]; field_simp [hL.ne']
  have hβL_ge : lam₀ ≤ β * L := by rw [hβL_eq]; linarith [mul_nonneg hα hL.le]
  have ht_ge12 : 12 ≤ t := by linarith [htE.1, hHG.2.2.1, Real.pi_gt_three]
  have h1 := hshift hRH hHG htE hα hδ hβ32
  have h2 := hbfh hRH ht_ge12 hx hxt hβ_pos hβ32 hβL_ge
  rw [hβL_eq] at h2
  have hζβ_ne : riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    by_cases hre1 : 1 / 2 + β < 1
    · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
        ⟨h0, by simp; linarith, by simp; linarith⟩
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
      simp at hre; linarith
    · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hζα_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · intro h0
      have hd := htE.2.2 t (by simpa using h0)
      rw [sub_self, abs_zero] at hd
      have hLt_pos : 0 < Real.log (t / (2 * Real.pi)) :=
        Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
      have : 0 < (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / Real.log (t / (2 * Real.pi))) := by positivity
      linarith
    · intro h0
      by_cases hre1 : 1 / 2 + α < 1
      · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
          ⟨h0, by simp; linarith, by simp; linarith⟩
        have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
        simp at hre; linarith
      · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hsplit_log : Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) =
      Real.log (‖riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) +
      Real.log (‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) := by
    have ha : (1 / 2 + α + δ : ℝ) = 1 / 2 + β := by dsimp only [β]; ring
    rw [ha, Real.log_div (norm_pos_iff.mpr hζβ_ne).ne' (norm_pos_iff.mpr hζα_ne).ne',
        Real.log_inv, Real.log_inv]; ring
  have hlog_mono : Real.log (1 / (1 - Real.exp (-(α * L + lam₀)))) ≤ Real.log (1 / (1 - Real.exp (-lam₀))) := by
    have h1m_pos : 0 < 1 - Real.exp (-lam₀) := one_sub_exp_neg_pos hlam₀
    have h1m_le : 1 - Real.exp (-lam₀) ≤ 1 - Real.exp (-(α * L + lam₀)) := by
      linarith [Real.exp_le_exp.mpr (show -(α * L + lam₀) ≤ -lam₀ by linarith [mul_nonneg hα hL.le])]
    exact Real.log_le_log (one_div_pos.mpr (by linarith)) (one_div_le_one_div_of_le h1m_pos h1m_le)
  have hLt_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
  have hC2_comb : κ δ_gap * δ * Real.log (t / (2 * Real.pi)) +
      (Real.log (t / (2 * Real.pi)) / L) * Real.log (1 / (1 - Real.exp (-(α * L + lam₀)))) ≤
      C2 lam₀ δ_gap * (Real.log (t / (2 * Real.pi)) / L) := by
    unfold C2
    have h1 : κ δ_gap * δ * Real.log (t / (2 * Real.pi)) =
        κ δ_gap * lam₀ * (Real.log (t / (2 * Real.pi)) / L) := by dsimp only [δ]; ring
    have h2 : (Real.log (t / (2 * Real.pi)) / L) * Real.log (1 / (1 - Real.exp (-(α * L + lam₀)))) ≤
        (Real.log (t / (2 * Real.pi)) / L) * Real.log (1 / (1 - Real.exp (-lam₀))) :=
      mul_le_mul_of_nonneg_left hlog_mono (div_nonneg hLt_nn hL.le)
    linarith
  linarith [hsplit_log, h1, h2, hC2_comb]

/-- **Golden-Ratio Unitary Corollary on `E_gap`:**
At `lam₀ = lambda_unit = 2 log φ`, the slope equals `log φ / δ_gap` AND every prime weight
satisfies global unitarity `exp (α * log n) * w_{α log x + lambda_unit}(log n / log x) ≤ 1`. -/
theorem hardgap_prime_sum_majorant_E_gap_golden {δ_gap : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_maj : ℝ, 0 < C_maj ∧
      ∀ {T₀ t x α : ℝ}, RiemannHypothesis → HardGap δ_gap T₀ →
        t ∈ E_gap δ_gap T₀ → 2 ≤ x → x ≤ t → 0 ≤ α → α + lambda_unit / Real.log x ≤ 3 / 2 →
        (Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
          -ccPrimeSum x (α * Real.log x + lambda_unit) t +
            (Real.log Real.goldenRatio / δ_gap) * (Real.log (t / (2 * Real.pi)) / Real.log x) + C_maj) ∧
        (∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
          Real.exp (α * Real.log n) *
            w_lambda (α * Real.log x + lambda_unit) (Real.log n / Real.log x) ≤ 1) := by
  have hlam_pos : 0 < lambda_unit := by
    unfold lambda_unit
    have hφ : 1 < Real.goldenRatio := by
      have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
      have h5 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    linarith [Real.log_pos hφ]
  obtain ⟨C_maj, hC_maj, hmaj⟩ := hardgap_prime_sum_majorant_E_gap hδ0 hδ_half hlam_pos
  refine ⟨C_maj, hC_maj, fun {T₀ t x α} hRH hHG htE hx hxt hα hβ32 => ⟨?_, fun n hn => ?_⟩⟩
  · have h := hmaj hRH hHG htE hx hxt hα hβ32
    rwa [C2_at_lambda_unit hδ0] at h
  · rw [Finset.mem_Icc] at hn
    have hL : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by linarith))
    have hu0 : 0 < Real.log (n : ℝ) / Real.log x := div_pos hlogn hL
    have hu1 : Real.log (n : ℝ) / Real.log x ≤ 1 :=
      (div_le_one hL).mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hnx)
    have hunit := global_weight_unitarity_golden_all_A (α * Real.log x) (Real.log n / Real.log x)
      (mul_nonneg hα hL.le) hu0 hu1
    have harg : α * Real.log x * (Real.log (n : ℝ) / Real.log x) = α * Real.log (n : ℝ) := by
      field_simp [hL.ne']
    rwa [harg] at hunit

/-- **Hard-Gap Prime-Sum Majorant 2 (Shifted `α ≥ c / log T₀` on `[T₀, 2 T₀]`):** -/
theorem hardgap_prime_sum_majorant_shifted {δ_gap lam₀ : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hlam₀ : 0 < lam₀) :
    ∃ C_maj : ℝ, 0 < C_maj ∧
      ∀ {T₀ t x α c : ℝ}, RiemannHypothesis → HardGap δ_gap T₀ →
        T₀ ≤ t → t ≤ 2 * T₀ → 2 ≤ x → x ≤ t →
        0 < c → c / Real.log T₀ ≤ α → α + lam₀ / Real.log x ≤ 3 / 2 →
        Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
          -ccPrimeSum x (α * Real.log x + lam₀) t +
            C2 lam₀ δ_gap * (Real.log (t / (2 * Real.pi)) / Real.log x) +
            Real.log (1 / (1 - Real.exp (-(c / δ_gap)))) + C_maj := by
  obtain ⟨C_shift, hC_shift, hshift⟩ := hardgap_vertical_shift_shifted hδ0 hδ_half
  obtain ⟨C_BFH, hC_BFH, hbfh⟩ := bfh_lemma21 hlam₀
  refine ⟨C_shift + C_BFH, by positivity, fun {T₀ t x α c} hRH hHG ht1 ht2 hx hxt hc hαc hβ32 => ?_⟩
  set L : ℝ := Real.log x
  set δ : ℝ := lam₀ / L
  set β : ℝ := α + δ
  have hL : 0 < L := Real.log_pos (by linarith)
  have hδ : 0 < δ := div_pos hlam₀ hL
  have hT₀_gt12 : (12 : ℝ) < T₀ := by linarith [hHG.2.2.1, Real.pi_gt_three]
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hc (Real.log_pos (by linarith))) hαc
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβL_eq : β * L = α * L + lam₀ := by dsimp only [β, δ]; field_simp [hL.ne']
  have hβL_ge : lam₀ ≤ β * L := by rw [hβL_eq]; linarith [mul_nonneg hα_pos.le hL.le]
  have h1 := hshift hRH hHG ht1 ht2 hc hαc hδ hβ32
  have h2 := hbfh hRH (by linarith) hx hxt hβ_pos hβ32 hβL_ge
  rw [hβL_eq] at h2
  have hζ_ne : ∀ u : ℝ, 0 < u → riemannZeta (((1 / 2 + u : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro u hu h0
    by_cases hre1 : 1 / 2 + u < 1
    · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + u : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
        ⟨h0, by simp; linarith, by simp; linarith⟩
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
      simp at hre; linarith
    · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hsplit_log : Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) =
      Real.log (‖riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) +
      Real.log (‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) := by
    have ha : (1 / 2 + α + δ : ℝ) = 1 / 2 + β := by dsimp only [β]; ring
    rw [ha, Real.log_div (norm_pos_iff.mpr (hζ_ne β hβ_pos)).ne' (norm_pos_iff.mpr (hζ_ne α hα_pos)).ne',
        Real.log_inv, Real.log_inv]; ring
  have hlog_mono : Real.log (1 / (1 - Real.exp (-(α * L + lam₀)))) ≤ Real.log (1 / (1 - Real.exp (-lam₀))) := by
    have h1m_pos : 0 < 1 - Real.exp (-lam₀) := one_sub_exp_neg_pos hlam₀
    have h1m_le : 1 - Real.exp (-lam₀) ≤ 1 - Real.exp (-(α * L + lam₀)) := by
      linarith [Real.exp_le_exp.mpr (show -(α * L + lam₀) ≤ -lam₀ by linarith [mul_nonneg hα_pos.le hL.le])]
    exact Real.log_le_log (one_div_pos.mpr (by linarith)) (one_div_le_one_div_of_le h1m_pos h1m_le)
  have hLt_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
  have hC2_comb : κ δ_gap * δ * Real.log (t / (2 * Real.pi)) +
      (Real.log (t / (2 * Real.pi)) / L) * Real.log (1 / (1 - Real.exp (-(α * L + lam₀)))) ≤
      C2 lam₀ δ_gap * (Real.log (t / (2 * Real.pi)) / L) := by
    unfold C2
    have h1 : κ δ_gap * δ * Real.log (t / (2 * Real.pi)) =
        κ δ_gap * lam₀ * (Real.log (t / (2 * Real.pi)) / L) := by dsimp only [δ]; ring
    have h2 : (Real.log (t / (2 * Real.pi)) / L) * Real.log (1 / (1 - Real.exp (-(α * L + lam₀)))) ≤
        (Real.log (t / (2 * Real.pi)) / L) * Real.log (1 / (1 - Real.exp (-lam₀))) :=
      mul_le_mul_of_nonneg_left hlog_mono (div_nonneg hLt_nn hL.le)
    linarith
  linarith [hsplit_log, h1, h2, hC2_comb]

/-- **Hard-Gap Prime-Sum Majorant 3 (Discrete Simple Zeros `ρ = 1/2 + i γ₀` in `[T₀, 2 T₀]`):** -/
theorem hardgap_prime_sum_majorant_simple_zero {δ_gap lam₀ : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) (hlam₀ : 0 < lam₀) :
    ∃ C_maj : ℝ, 0 < C_maj ∧
      ∀ {T₀ γ₀ x : ℝ}, RiemannHypothesis → HardGap δ_gap T₀ →
        T₀ ≤ γ₀ → γ₀ ≤ 2 * T₀ →
        riemannZeta ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I) = 0 →
        2 ≤ x → x ≤ γ₀ → lam₀ / Real.log x ≤ 3 / 2 →
        Real.log (Real.log (γ₀ / (2 * Real.pi)) /
            ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I)‖) ≤
          -ccPrimeSum x lam₀ γ₀ +
            C2 lam₀ δ_gap * (Real.log (γ₀ / (2 * Real.pi)) / Real.log x) - Real.log 2 + C_maj := by
  obtain ⟨C_zero, hC_zero, hshift⟩ := hardgap_vertical_shift_simple_zero hδ0 hδ_half
  obtain ⟨C_BFH, hC_BFH, hbfh⟩ := bfh_lemma21 hlam₀
  refine ⟨C_zero + C_BFH, by positivity, fun {T₀ γ₀ x} hRH hHG hγ1 hγ2 hζ0 hx hxγ hδ32 => ?_⟩
  set L : ℝ := Real.log x
  set δ : ℝ := lam₀ / L
  have hL : 0 < L := Real.log_pos (by linarith)
  have hδ : 0 < δ := div_pos hlam₀ hL
  have hδL : δ * L = lam₀ := by dsimp only [δ]; field_simp [hL.ne']
  have hγ_ge12 : 12 ≤ γ₀ := by linarith [hHG.2.2.1, Real.pi_gt_three]
  have h1 := hshift hRH hHG hγ1 hγ2 hζ0 hδ hδ32
  have h2 := hbfh hRH hγ_ge12 hx hxγ hδ hδ32 (by rw [hδL])
  rw [hδL] at h2
  have hζδ_ne : riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    by_cases hre1 : 1 / 2 + δ < 1
    · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I) :=
        ⟨h0, by simp; linarith, by simp; linarith⟩
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
      simp at hre; linarith
    · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hζ'_ne : deriv riemannZeta ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I) ≠ 0 :=
    (hHG.2.2.2.1 γ₀ (by linarith) (by linarith) hζ0).2
  have hLt_pos : 0 < Real.log (γ₀ / (2 * Real.pi)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
  have hsplit_log : Real.log (Real.log (γ₀ / (2 * Real.pi)) /
        ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I)‖) =
      Real.log (Real.log (γ₀ / (2 * Real.pi)) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ /
          ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I)‖) +
      Real.log (‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖⁻¹) := by
    have hnorm1 : 0 < ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζδ_ne
    have hnorm2 : 0 < ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζ'_ne
    rw [Real.log_div hLt_pos.ne' hnorm2.ne',
        Real.log_div (mul_pos hLt_pos hnorm1).ne' hnorm2.ne',
        Real.log_mul hLt_pos.ne' hnorm1.ne', Real.log_inv]; ring
  have hC2_eq : κ δ_gap * δ * Real.log (γ₀ / (2 * Real.pi)) +
      (Real.log (γ₀ / (2 * Real.pi)) / L) * Real.log (1 / (1 - Real.exp (-lam₀))) =
      C2 lam₀ δ_gap * (Real.log (γ₀ / (2 * Real.pi)) / L) := by
    unfold C2; dsimp only [δ]; ring
  linarith [hsplit_log, h1, h2, hC2_eq]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `bfh_lemma21` and `hardgap_prime_sum_majorant_E_gap_golden` instantiate
cleanly at `lam_min = Real.log 3`, `δ_gap = 1 / 2`. -/
example :
    (∃ C_BFH : ℝ, 0 < C_BFH ∧
      ∀ {t x β : ℝ}, RiemannHypothesis → 12 ≤ t → 2 ≤ x → x ≤ t → 0 < β → β ≤ 3 / 2 →
        Real.log 3 ≤ β * Real.log x →
        Real.log (‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
          -ccPrimeSum x (β * Real.log x) t +
            (Real.log (t / (2 * Real.pi)) / Real.log x) *
              Real.log (1 / (1 - Real.exp (-(β * Real.log x)))) + C_BFH) ∧
    (∃ C_maj : ℝ, 0 < C_maj ∧
      ∀ {T₀ t x α : ℝ}, RiemannHypothesis → HardGap (1 / 2) T₀ →
        t ∈ E_gap (1 / 2) T₀ → 2 ≤ x → x ≤ t → 0 ≤ α → α + lambda_unit / Real.log x ≤ 3 / 2 →
        (Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
          -ccPrimeSum x (α * Real.log x + lambda_unit) t +
            (Real.log Real.goldenRatio / (1 / 2)) * (Real.log (t / (2 * Real.pi)) / Real.log x) + C_maj) ∧
        (∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
          Real.exp (α * Real.log n) *
            w_lambda (α * Real.log x + lambda_unit) (Real.log n / Real.log x) ≤ 1)) :=
  ⟨bfh_lemma21 (Real.log_pos (by norm_num)),
   hardgap_prime_sum_majorant_E_gap_golden (by norm_num) le_rfl⟩

end HardGapBarrier1.HadamardBFH
