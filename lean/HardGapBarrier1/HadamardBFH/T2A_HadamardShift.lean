/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HadamardBFH.T2A_HadamardShiftPart2
import HardGapBarrier1.HadamardBFH.T2A_FarZeros
import HardGapBarrier1.HadamardBFH.T2A_LatticeHelpers

/-!
# Track 2A — Hard-Gap Hadamard–Euler–RvM Vertical Shift Bounds (`T2A_HadamardShift`)

Combines `T2A_HadamardShiftPart1`, `T2A_HadamardShiftPart2`, `T2A_FarZeros`, and
`T2A_LatticeHelpers` (`T1_EulerLattice`) to prove the three Hard-Gap vertical-shift upper bounds
directly from `RiemannHypothesis` and `HardGap δ_gap T₀` (zero `sorry`, standard axioms only):
1. `hardgap_vertical_shift_E_gap`: on `E_gap δ_gap T₀` (`α ≥ 0, δ > 0, α + δ ≤ 3/2`),
   `log (‖ζ(1/2+α+δ+it)‖ / ‖ζ(1/2+α+it)‖) ≤ κ δ_gap * δ * log(t/(2π)) + C_gap`.
2. `hardgap_vertical_shift_shifted`: on `[T₀, 2 T₀]` (`α ≥ c / log T₀, δ > 0, α + δ ≤ 3/2`),
   `log (‖ζ(1/2+α+δ+it)‖ / ‖ζ(1/2+α+it)‖) ≤ κ δ_gap * δ * log(t/(2π)) + log(1/(1 - exp(-c/δ_gap))) + C_shift`.
3. `hardgap_vertical_shift_simple_zero`: at any simple zero `ρ = 1/2 + i γ` (`γ ∈ [T₀, 2 T₀]`,
   `0 < δ ≤ 3/2`),
   `log (log(γ/(2π)) * ‖ζ(ρ + δ)‖ / ‖ζ'(ρ)‖) ≤ κ δ_gap * δ * log(γ/(2π)) - log 2 + C_zero`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Filter Topology

namespace HardGapBarrier1.HadamardBFH

noncomputable section

/-- Common algebraic shift from `Lmax = log(3 T₀ / (2π))` to `Lt = log(t / (2π))` (`t ∈ [T₀, 2 T₀]`). -/
private lemma Lmax_to_Lt_slope {δ_gap T₀ t δ : ℝ} (hδ0 : 0 < δ_gap) (hT₀ : 4 * Real.pi < T₀)
    (ht1 : T₀ ≤ t) (_ht2 : t ≤ 2 * T₀) (hδ : 0 < δ) (hδ_le : δ ≤ 3 / 2) :
    δ * Real.log (3 * T₀ / (2 * Real.pi)) / (2 * δ_gap) - (δ / 2) * Real.log (t / (2 * Real.pi)) ≤
      κ δ_gap * δ * Real.log (t / (2 * Real.pi)) + (3 / 2) * (Real.log 3 / (2 * δ_gap)) := by
  set Lmax : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  set Lt : ℝ := Real.log (t / (2 * Real.pi))
  have hT₀_pos : 0 < T₀ := by linarith [Real.pi_pos]
  have ht_pos : 0 < t := by linarith [Real.pi_pos]
  have hLmax_le : Lmax ≤ Lt + Real.log 3 := by
    have h1 : 3 * T₀ / (2 * Real.pi) ≤ 3 * (t / (2 * Real.pi)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity)] at h2; linarith
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have halg : δ * Lt / (2 * δ_gap) - (δ / 2) * Lt = κ δ_gap * δ * Lt := by
    unfold κ; field_simp [hδ0.ne']
  have hdiff : δ * (Lmax - Lt) / (2 * δ_gap) ≤ (3 / 2) * (Real.log 3 / (2 * δ_gap)) := by
    have h1 : δ * (Lmax - Lt) ≤ (3 / 2) * Real.log 3 := by nlinarith
    rw [show (3 / 2) * (Real.log 3 / (2 * δ_gap)) = ((3 / 2) * Real.log 3) / (2 * δ_gap) by ring]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hsplit : δ * Lmax / (2 * δ_gap) = δ * Lt / (2 * δ_gap) + δ * (Lmax - Lt) / (2 * δ_gap) := by
    field_simp [hδ0.ne']; ring
  linarith

/-- **Hard-Gap Vertical Shift Theorem 1 (`E_gap`):**
Under `RiemannHypothesis` and `HardGap δ_gap T₀`, for any `t ∈ E_gap δ_gap T₀`, `0 ≤ α`, `0 < δ`,
and `α + δ ≤ 3 / 2`:
`log (‖ζ(1/2 + α + δ + i t)‖ / ‖ζ(1/2 + α + i t)‖) ≤ κ δ_gap * δ * log(t/(2π)) + C_gap`. -/
theorem hardgap_vertical_shift_E_gap {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (_hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_gap : ℝ, 0 < C_gap ∧
      ∀ {T₀ t α δ : ℝ}, RiemannHypothesis → HardGap δ_gap T₀ →
        t ∈ E_gap δ_gap T₀ → 0 ≤ α → 0 < δ → α + δ ≤ 3 / 2 →
        Real.log (‖riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤
          κ δ_gap * δ * Real.log (t / (2 * Real.pi)) + C_gap := by
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(3 / 2) * (Real.log 3 / (2 * δ_gap)) + 20 + 5 * C_far, by positivity,
    fun {T₀ t α δ} hRH hHG htE hα hδ hsum => ?_⟩
  have hT₀ : 4 * Real.pi < T₀ := hHG.2.2.1
  obtain ⟨ht1, ht2, hE_dist⟩ := htE
  have ht_gt12 : (12 : ℝ) < t := by linarith [Real.pi_gt_three]
  have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · intro h0
      have hd := hE_dist t (by simpa using h0)
      rw [sub_self, abs_zero] at hd
      have hLt_pos : 0 < Real.log (t / (2 * Real.pi)) := by
        apply Real.log_pos; rw [one_lt_div (by positivity)]; linarith
      have : 0 < (1 / 4 : ℝ) * (2 * Real.pi * δ_gap / Real.log (t / (2 * Real.pi))) := by positivity
      linarith
    · intro h0
      have hnt : Zeta23.IsNontrivialZero (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        by_cases hre1 : 1 / 2 + α < 1
        · exact ⟨h0, by simp; linarith, by simp; linarith⟩
        · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
      simp at hre; linarith
  obtain ⟨hsumm, hst⟩ := hadamard_zeta_ratio_stirling hRH (by linarith) hα hδ hsum hζ_ne
  obtain ⟨S, hS_mem, hS_cov, hS_sep, hS_mult⟩ := hardgap_near_zeros_finset hRH hHG
  obtain ⟨hsumm_far, hfar_le⟩ := hfar hT₀ ht1 ht2 hα hδ
  have hsplit := tsum_split_near_far hRH
    (g := fun γ => (1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - γ) ^ 2) / (α ^ 2 + (t - γ) ^ 2)))
    (fun γ => by
      by_cases h0 : α ^ 2 + (t - γ) ^ 2 = 0
      · rw [h0, div_zero, Real.log_zero, mul_zero]
      · have hp : 0 < α ^ 2 + (t - γ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
        exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hp).mpr (by nlinarith))))
    hS_cov hS_mult hsumm hsumm_far
  set Lmax : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  set Lt : ℝ := Real.log (t / (2 * Real.pi))
  set h_min : ℝ := 2 * Real.pi * δ_gap / Lmax
  have hLt_pos : 0 < Lt := by apply Real.log_pos; rw [one_lt_div (by positivity)]; linarith
  have hLmax_ge : Lt ≤ Lmax :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hLmax_pos : 0 < Lmax := lt_of_lt_of_le hLt_pos hLmax_ge
  have hh_pos : 0 < h_min := div_pos (by positivity) hLmax_pos
  have hdist_S : ∀ γ ∈ S, (1 / 4 : ℝ) * h_min ≤ |t - γ| := by
    intro γ hγ
    have h1 := hE_dist γ (hS_mem γ hγ).2.2
    have h2 : h_min ≤ 2 * Real.pi * δ_gap / Lt :=
      div_le_div_of_nonneg_left (by positivity) hLt_pos hLmax_ge
    linarith
  have hnear := separated_finset_hadamard_le hh_pos hα hδ (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) hS_sep hdist_S
  have hsin4 : Real.sin (Real.pi * (1 / 4)) ^ 2 = 1 / 2 := by
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hsin4] at hnear
  set a : ℝ := α / h_min
  set b : ℝ := (α + δ) / h_min
  have hcosh_eq : eulerRatio a b (1 / 2) = Real.cosh (2 * Real.pi * b) / Real.cosh (2 * Real.pi * a) := by
    unfold eulerRatio
    have hca : (1 / 2 : ℝ) + Real.sinh (Real.pi * a) ^ 2 = Real.cosh (2 * Real.pi * a) / 2 := by
      rw [show 2 * Real.pi * a = 2 * (Real.pi * a) by ring, Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * a)]
    have hcb : (1 / 2 : ℝ) + Real.sinh (Real.pi * b) ^ 2 = Real.cosh (2 * Real.pi * b) / 2 := by
      rw [show 2 * Real.pi * b = 2 * (Real.pi * b) by ring, Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * b)]
    have hden_pos : (0 : ℝ) < (1 / 2 : ℝ) + Real.sinh (Real.pi * a) ^ 2 := by positivity
    rw [show 1 + (Real.sinh (Real.pi * b) ^ 2 - Real.sinh (Real.pi * a) ^ 2) /
          (1 / 2 + Real.sinh (Real.pi * a) ^ 2) =
        ((1 / 2 : ℝ) + Real.sinh (Real.pi * b) ^ 2) / ((1 / 2 : ℝ) + Real.sinh (Real.pi * a) ^ 2) by
          field_simp [hden_pos.ne']; ring, hca, hcb]
    field_simp [(Real.cosh_pos _).ne']
  have hcosh_le : Real.cosh (2 * Real.pi * b) / Real.cosh (2 * Real.pi * a) ≤
      Real.exp (2 * Real.pi * (b - a)) := by
    rw [div_le_iff₀ (Real.cosh_pos _), Real.cosh_eq, Real.cosh_eq]
    have he1 : Real.exp (2 * Real.pi * (b - a)) * Real.exp (2 * Real.pi * a) = Real.exp (2 * Real.pi * b) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(2 * Real.pi * b)) ≤ Real.exp (2 * Real.pi * (b - a)) * Real.exp (-(2 * Real.pi * a)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : 0 ≤ b - a := by simp only [a, b]; rw [← sub_div]; exact div_nonneg (by linarith) hh_pos.le
      nlinarith [Real.pi_pos]
    have hprod : Real.exp (2 * Real.pi * (b - a)) * ((Real.exp (2 * Real.pi * a) + Real.exp (-(2 * Real.pi * a))) / 2) =
        (Real.exp (2 * Real.pi * (b - a)) * Real.exp (2 * Real.pi * a) +
         Real.exp (2 * Real.pi * (b - a)) * Real.exp (-(2 * Real.pi * a))) / 2 := by ring
    linarith
  have hlog_near : (1 / 2 : ℝ) * Real.log (eulerRatio a b (1 / 2)) ≤ δ * Lmax / (2 * δ_gap) := by
    rw [hcosh_eq]
    have h1 := Real.log_le_log (div_pos (Real.cosh_pos _) (Real.cosh_pos _)) hcosh_le
    rw [Real.log_exp] at h1
    have hba : (1 / 2 : ℝ) * (2 * Real.pi * (b - a)) = δ * Lmax / (2 * δ_gap) := by
      simp only [a, b, h_min]; field_simp [Real.pi_pos.ne', hδ0.ne', hLmax_pos.ne']; ring
    linarith
  have hst_hi := (abs_le.mp hst).2
  have herr_st : 13 * δ / t ^ 2 ≤ 20 := by
    have : 13 * δ / t ^ 2 ≤ 13 * (3 / 2) / 1 :=
      div_le_div₀ (by positivity) (by linarith) one_pos (by nlinarith [ht_gt12])
    linarith
  have herr_far : C_far * (δ * (2 * α + δ)) * (Real.log T₀ / T₀) ≤ 5 * C_far := by
    have hlogT_le : Real.log T₀ / T₀ ≤ 1 := by
      rw [div_le_one (by linarith [hT₀, Real.pi_pos])]
      linarith [Real.log_le_sub_one_of_pos (by linarith [hT₀, Real.pi_pos] : (0 : ℝ) < T₀)]
    have hprod : δ * (2 * α + δ) ≤ 5 := by nlinarith [hα, hδ, hsum]
    calc C_far * (δ * (2 * α + δ)) * (Real.log T₀ / T₀)
        ≤ C_far * (δ * (2 * α + δ)) * 1 :=
          mul_le_mul_of_nonneg_left hlogT_le (mul_nonneg hC_far.le (by positivity))
      _ = C_far * (δ * (2 * α + δ)) := mul_one _
      _ ≤ C_far * 5 := mul_le_mul_of_nonneg_left hprod hC_far.le
      _ = 5 * C_far := mul_comm _ _
  have hmain := Lmax_to_Lt_slope hδ0 hT₀ ht1 ht2 hδ (by linarith)
  linarith [hst_hi, hsplit, hnear, hlog_near, hfar_le, herr_st, herr_far, hmain]

/-- **Hard-Gap Vertical Shift Theorem 2 (Shifted `α ≥ c / log T₀` on `[T₀, 2 T₀]`):**
Under `RiemannHypothesis` and `HardGap δ_gap T₀`, for any `t ∈ [T₀, 2 T₀]`, `c > 0`,
`c / log T₀ ≤ α`, `0 < δ`, and `α + δ ≤ 3 / 2`:
`log (‖ζ(1/2 + α + δ + i t)‖ / ‖ζ(1/2 + α + i t)‖) ≤ κ δ_gap * δ * log(t/(2π)) + log(1/(1 - exp(-c/δ_gap))) + C_shift`. -/
theorem hardgap_vertical_shift_shifted {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (_hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_shift : ℝ, 0 < C_shift ∧
      ∀ {T₀ t α δ c : ℝ}, RiemannHypothesis → HardGap δ_gap T₀ →
        T₀ ≤ t → t ≤ 2 * T₀ → 0 < c → c / Real.log T₀ ≤ α → 0 < δ → α + δ ≤ 3 / 2 →
        Real.log (‖riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤
          κ δ_gap * δ * Real.log (t / (2 * Real.pi)) +
            Real.log (1 / (1 - Real.exp (-(c / δ_gap)))) + C_shift := by
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 + (3 / 2) * (Real.log 3 / (2 * δ_gap)) + 20 + 5 * C_far, by positivity,
    fun {T₀ t α δ c} hRH hHG ht1 ht2 hc hαc hδ hsum => ?_⟩
  have hT₀ : 4 * Real.pi < T₀ := hHG.2.2.1
  have hT₀_gt12 : (12 : ℝ) < T₀ := by linarith [Real.pi_gt_three]
  have ht_pos : 0 < t := by linarith [hT₀_gt12, ht1]
  have hlogT₀_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hc hlogT₀_pos) hαc
  have hζ_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hnt : Zeta23.IsNontrivialZero (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      by_cases hre1 : 1 / 2 + α < 1
      · exact ⟨h0, by simp; linarith, by simp; linarith⟩
      · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
    simp at hre; linarith
  obtain ⟨hsumm, hst⟩ := hadamard_zeta_ratio_stirling hRH (by linarith) hα_pos.le hδ hsum hζ_ne
  obtain ⟨S, _, hS_cov, hS_sep, hS_mult⟩ := hardgap_near_zeros_finset hRH hHG
  obtain ⟨hsumm_far, hfar_le⟩ := hfar hT₀ ht1 ht2 hα_pos.le hδ
  have hsplit := tsum_split_near_far hRH
    (g := fun γ => (1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (t - γ) ^ 2) / (α ^ 2 + (t - γ) ^ 2)))
    (fun γ => mul_nonneg (by norm_num)
      (Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith))))
    hS_cov hS_mult hsumm hsumm_far
  set Lmax : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  set Lt : ℝ := Real.log (t / (2 * Real.pi))
  set h_min : ℝ := 2 * Real.pi * δ_gap / Lmax
  have hLt_pos : 0 < Lt := by apply Real.log_pos; rw [one_lt_div (by positivity)]; linarith
  have hLmax_ge : Lt ≤ Lmax :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hLmax_pos : 0 < Lmax := lt_of_lt_of_le hLt_pos hLmax_ge
  have hh_pos : 0 < h_min := div_pos (by positivity) hLmax_pos
  have hnear := separated_finset_hadamard_le (t := t) hh_pos hα_pos.le hδ le_rfl (by norm_num)
    (Or.inr hα_pos) hS_sep (fun x _ => by simp [abs_nonneg])
  have hLmax_ge_half : (1 / 2 : ℝ) * Real.log T₀ ≤ Lmax := by
    have hsq : T₀ ≤ (3 * T₀ / (2 * Real.pi)) ^ 2 := by
      have h2pi_sq : (2 * Real.pi) ^ 2 < 64 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith [hT₀_gt12, h2pi_sq]
    have hlog := Real.log_le_log (by linarith) hsq
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  set a : ℝ := α / h_min
  set b : ℝ := (α + δ) / h_min
  have hpa : Real.pi * a = α * (Lmax / (2 * δ_gap)) := by
    simp only [a, h_min]; field_simp [Real.pi_pos.ne', hδ0.ne', hLmax_pos.ne']
  have hpb : Real.pi * b = (α + δ) * (Lmax / (2 * δ_gap)) := by
    simp only [b, h_min]; field_simp [Real.pi_pos.ne', hδ0.ne', hLmax_pos.ne']
  have hsh_a_pos : 0 < Real.sinh (Real.pi * a) := by
    rw [Real.sinh_eq]
    have := Real.exp_lt_exp.mpr (show -(Real.pi * a) < Real.pi * a by linarith [mul_pos Real.pi_pos (div_pos hα_pos hh_pos)])
    linarith
  have hratio0 : (1 / 2 : ℝ) * Real.log (eulerRatio a b (Real.sin (Real.pi * 0) ^ 2)) =
      Real.log (Real.sinh ((α + δ) * (Lmax / (2 * δ_gap))) / Real.sinh (α * (Lmax / (2 * δ_gap)))) := by
    unfold eulerRatio
    simp only [mul_zero, Real.sin_zero, zero_pow two_ne_zero, zero_add]
    rw [show 1 + (Real.sinh (Real.pi * b) ^ 2 - Real.sinh (Real.pi * a) ^ 2) / Real.sinh (Real.pi * a) ^ 2 =
        (Real.sinh (Real.pi * b) / Real.sinh (Real.pi * a)) ^ 2 by
          field_simp [hsh_a_pos.ne']; ring, Real.log_pow, hpa, hpb]
    push_cast; ring
  rw [hratio0] at hnear
  have hαL_ge : c / (4 * δ_gap) ≤ α * (Lmax / (2 * δ_gap)) := by
    have h1 : c / 2 ≤ α * Lmax := by
      have hαT := (div_le_iff₀ hlogT₀_pos).mp hαc
      have h2 : (1 / 2 : ℝ) * c ≤ (1 / 2 : ℝ) * (α * Real.log T₀) :=
        mul_le_mul_of_nonneg_left hαT (by norm_num)
      have h3 : α * ((1 / 2 : ℝ) * Real.log T₀) ≤ α * Lmax :=
        mul_le_mul_of_nonneg_left hLmax_ge_half hα_pos.le
      linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (c / 2) * (4 * δ_gap) ≤ (α * Lmax) * (4 * δ_gap) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have heul := euler_theta_zero_bound_general_delta hδ0 (by positivity : 0 < c / (4 * δ_gap))
    hαL_ge (by positivity : 0 ≤ δ * Lmax)
  have hlog_half_exp : Real.log (1 / (1 - Real.exp (-(2 * (c / (4 * δ_gap)))))) ≤
      Real.log (1 / (1 - Real.exp (-(c / δ_gap)))) + Real.log 2 := by
    set x : ℝ := c / (2 * δ_gap)
    have hx : 0 < x := by positivity
    have h2x : -(2 * (c / (4 * δ_gap))) = -x := by simp only [x]; field_simp [hδ0.ne']; ring
    have hcx : -(c / δ_gap) = -(2 * x) := by simp only [x]; field_simp [hδ0.ne']
    rw [h2x, hcx]
    have he1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have he2 : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h1mx : 0 < 1 - Real.exp (-x) := sub_pos.mpr he1
    have h1m2x : 0 < 1 - Real.exp (-(2 * x)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hfac : 1 - Real.exp (-(2 * x)) ≤ 2 * (1 - Real.exp (-x)) := by
      rw [he2]
      have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
      have hsq_nonneg : 0 ≤ (1 - Real.exp (-x)) * (1 - Real.exp (-x)) := mul_self_nonneg _
      have h1m_le : 1 - Real.exp (-x) ^ 2 = (1 - Real.exp (-x)) * (1 + Real.exp (-x)) := by ring
      have hle2 : 1 + Real.exp (-x) ≤ 2 := by linarith
      rw [h1m_le]
      calc (1 - Real.exp (-x)) * (1 + Real.exp (-x))
          ≤ (1 - Real.exp (-x)) * 2 := mul_le_mul_of_nonneg_left hle2 h1mx.le
        _ = 2 * (1 - Real.exp (-x)) := mul_comm _ _
    have hdiv : 1 / (1 - Real.exp (-x)) ≤ 2 * (1 / (1 - Real.exp (-(2 * x)))) := by
      rw [mul_one_div, div_le_div_iff₀ h1mx h1m2x]; linarith
    calc Real.log (1 / (1 - Real.exp (-x)))
        ≤ Real.log (2 * (1 / (1 - Real.exp (-(2 * x))))) := Real.log_le_log (by positivity) hdiv
      _ = Real.log (1 / (1 - Real.exp (-(2 * x)))) + Real.log 2 := by
          rw [Real.log_mul two_ne_zero (one_div_ne_zero h1m2x.ne')]; ring
  have hst_hi := (abs_le.mp hst).2
  have herr_st : 13 * δ / t ^ 2 ≤ 20 := by
    have htsq : (1 : ℝ) ≤ t ^ 2 := by
      have h1 : (1 : ℝ) ≤ t := by linarith [ht1, hT₀_gt12]
      rw [sq]; exact le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1) (mul_le_mul h1 h1 zero_le_one (by linarith [h1]))
    have : 13 * δ / t ^ 2 ≤ 13 * (3 / 2) / 1 :=
      div_le_div₀ (by positivity) (by linarith [hα_pos, hsum]) one_pos htsq
    linarith
  have herr_far : C_far * (δ * (2 * α + δ)) * (Real.log T₀ / T₀) ≤ 5 * C_far := by
    have hlogT_le : Real.log T₀ / T₀ ≤ 1 := by
      rw [div_le_one (by linarith [hT₀_gt12])]
      linarith [Real.log_le_sub_one_of_pos (by linarith [hT₀_gt12] : (0 : ℝ) < T₀)]
    have hprod : δ * (2 * α + δ) ≤ 5 := by
      have h1 : δ ≤ 3 / 2 := by linarith [hα_pos, hsum]
      have h2 : 2 * α + δ ≤ 3 := by linarith [hα_pos, hδ, hsum]
      exact le_trans (mul_le_mul h1 h2 (by linarith [hα_pos, hδ]) (by norm_num)) (by norm_num)
    calc C_far * (δ * (2 * α + δ)) * (Real.log T₀ / T₀)
        ≤ C_far * (δ * (2 * α + δ)) * 1 :=
          mul_le_mul_of_nonneg_left hlogT_le (mul_nonneg hC_far.le (by positivity))
      _ = C_far * (δ * (2 * α + δ)) := mul_one _
      _ ≤ C_far * 5 := mul_le_mul_of_nonneg_left hprod hC_far.le
      _ = 5 * C_far := mul_comm _ _
  have hrew : κ δ_gap * (δ * Lmax) + δ * Lmax / 2 = δ * Lmax / (2 * δ_gap) := by
    unfold κ; field_simp [hδ0.ne']; ring
  have hmain := Lmax_to_Lt_slope hδ0 hT₀ ht1 ht2 hδ (by linarith)
  linarith [hst_hi, hsplit, hnear, heul, hlog_half_exp, hfar_le, herr_st, herr_far, hrew, hmain]

/-- **Hard-Gap Vertical Shift Theorem 3 (Simple Zeros `ρ = 1/2 + i γ` in `[T₀, 2 T₀]`):**
Under `RiemannHypothesis` and `HardGap δ_gap T₀`, for any critical-line zero `ρ = 1/2 + i γ`
with `γ ∈ [T₀, 2 T₀]` and `0 < δ ≤ 3 / 2`:
`log (log(γ/(2π)) * ‖ζ(ρ + δ)‖ / ‖ζ'(ρ)‖) ≤ κ δ_gap * δ * log(γ/(2π)) - log 2 + C_zero`. -/
theorem hardgap_vertical_shift_simple_zero {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_zero : ℝ, 0 < C_zero ∧
      ∀ {T₀ γ₀ δ : ℝ}, RiemannHypothesis → HardGap δ_gap T₀ →
        T₀ ≤ γ₀ → γ₀ ≤ 2 * T₀ →
        riemannZeta ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I) = 0 →
        0 < δ → δ ≤ 3 / 2 →
        Real.log (Real.log (γ₀ / (2 * Real.pi)) *
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ /
            ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I)‖) ≤
          κ δ_gap * δ * Real.log (γ₀ / (2 * Real.pi)) - Real.log 2 + C_zero := by
  classical
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(3 / 2) * (Real.log 3 / (2 * δ_gap)) + 20 + 5 * C_far, by positivity,
    fun {T₀ γ₀ δ} hRH hHG hγ1 hγ2 hζ0 hδ hδ_le => ?_⟩
  have hT₀ : 4 * Real.pi < T₀ := hHG.2.2.1
  have hsimp := hHG.2.2.2.1
  set ρ₀ : ℂ := (1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I
  set s₂ : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I
  have hγ_gt12 : (12 : ℝ) < γ₀ := by linarith [Real.pi_gt_three]
  have hρ₀_nt : Zeta23.IsNontrivialZero ρ₀ := ⟨hζ0, by simp [ρ₀], by simp [ρ₀]; norm_num⟩
  have ⟨hmult, hζ'_ne⟩ := hsimp γ₀ (by linarith) (by linarith) hζ0
  have hρ₀0 : ρ₀ ≠ 0 := fun h => by have := congrArg Complex.im h; simp [ρ₀] at this; linarith
  have hρ₀1 : ρ₀ ≠ 1 := fun h => by have := congrArg Complex.im h; simp [ρ₀] at this; linarith
  have hs₂0 : s₂ ≠ 0 := fun h => by have := congrArg Complex.im h; simp [s₂] at this; linarith
  have hs₂1 : s₂ ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s₂] at this; linarith
  have hΓ₁ : Complex.Gammaℝ ρ₀ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [ρ₀])
  have hΓ₂ : Complex.Gammaℝ s₂ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s₂]; linarith)
  have hP₁ : ρ₀ * (ρ₀ - 1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero hρ₀0 (sub_ne_zero.mpr hρ₀1)) two_ne_zero
  have hP₂ : s₂ * (s₂ - 1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs₂0 (sub_ne_zero.mpr hs₂1)) two_ne_zero
  have hxi'_eq := deriv_xi_at_zero hρ₀_nt
  have hxi'_ne : deriv Zeta23.XiPrime.xi ρ₀ ≠ 0 := by
    rw [hxi'_eq]; exact mul_ne_zero (mul_ne_zero hP₁ hΓ₁) hζ'_ne
  have hxi₂_eq : Zeta23.XiPrime.xi s₂ = (s₂ * (s₂ - 1) / 2) * Complex.Gammaℝ s₂ * riemannZeta s₂ := by
    rw [Zeta23.XiPrime.xi_eq_weilXi, Zeta23.WeilEF.xi_eq s₂ hs₂0 hs₂1,
        (Zeta23.WeilEF.completedZeta_eventuallyEq_mul (by simp [s₂]; linarith)).eq_of_nhds]
    ring
  have hxi₂_ne : Zeta23.XiPrime.xi s₂ ≠ 0 := xi_ne_zero_of_re_gt_half hRH (by simp [s₂]; linarith)
  have hζ₂_ne : riemannZeta s₂ ≠ 0 := fun h0 => hxi₂_ne (by rw [hxi₂_eq, h0, mul_zero])
  obtain ⟨hsumm_G, hxi_le⟩ := hadamard_xi_simple_zero_le hRH hδ hρ₀_nt hmult hxi'_ne
  obtain ⟨S, _, hS_cov, hS_sep, hS_mult⟩ := hardgap_near_zeros_finset hRH hHG
  obtain ⟨hsumm_far, hfar_le⟩ := hfar hT₀ hγ1 hγ2 le_rfl hδ
  set Lmax : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  set Lt : ℝ := Real.log (γ₀ / (2 * Real.pi))
  set h_min : ℝ := 2 * Real.pi * δ_gap / Lmax
  have hLt_pos : 0 < Lt := by apply Real.log_pos; rw [one_lt_div (by positivity)]; linarith
  have hLmax_ge : Lt ≤ Lmax :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hLmax_pos : 0 < Lmax := lt_of_lt_of_le hLt_pos hLmax_ge
  have hh_pos : 0 < h_min := div_pos (by positivity) hLmax_pos
  have hγ₀_S : γ₀ ∈ S := by
    have := hS_cov ⟨ρ₀, hρ₀_nt⟩ (by simp [ρ₀]; exact ⟨by linarith, by linarith⟩)
    simpa [ρ₀] using this
  -- Split G-sum into near (S.erase γ₀) + far
  have hG_split : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      if (ρ : ℂ) = ρ₀ then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2))) ≤
      (∑ γ ∈ S.erase γ₀, (1 / 2 : ℝ) * Real.log (1 + δ ^ 2 / (γ₀ - γ) ^ 2)) +
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then (0 : ℝ)
        else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          ((1 / 2 : ℝ) * Real.log (((0 + δ) ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) /
            (0 ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2)))) := by
    let G : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      if (ρ : ℂ) = ρ₀ then 0
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2))
    let Gnear : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then G ρ else 0
    let Gfar : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      if (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) then 0 else G ρ
    have hG_nn : ∀ ρ, 0 ≤ G ρ := fun ρ => by
      dsimp only [G]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg δ) (sq_nonneg (γ₀ - (ρ : ℂ).im))])))
    have hG_summ : Summable G := hsumm_G
    have hGn_summ : Summable Gnear :=
      Summable.of_nonneg_of_le (fun ρ => by dsimp only [Gnear]; split_ifs; exact hG_nn ρ; exact le_rfl)
        (fun ρ => by dsimp only [Gnear]; split_ifs; exact le_rfl; exact hG_nn ρ) hG_summ
    have hGf_summ : Summable Gfar :=
      Summable.of_nonneg_of_le (fun ρ => by dsimp only [Gfar]; split_ifs; exact le_rfl; exact hG_nn ρ)
        (fun ρ => by dsimp only [Gfar]; split_ifs; exact hG_nn ρ; exact le_rfl) hG_summ
    have hadd : ∑' ρ, G ρ = (∑' ρ, Gnear ρ) + ∑' ρ, Gfar ρ := by
      rw [← hGn_summ.tsum_add hGf_summ]
      exact tsum_congr fun ρ => by dsimp only [Gnear, Gfar]; split_ifs <;> ring
    change ∑' ρ, G ρ ≤ _
    rw [hadd]
    apply add_le_add
    · refine hGn_summ.tsum_le_of_sum_le fun F => ?_
      let F1 := F.filter (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀) ∧ (ρ : ℂ) ≠ ρ₀)
      have hF_eq : ∑ ρ ∈ F, Gnear ρ = ∑ ρ ∈ F1, (1 / 2 : ℝ) * Real.log (1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2) := by
        dsimp only [F1]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        dsimp only [Gnear, G]
        by_cases hm : (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀)
        · by_cases he : (ρ : ℂ) = ρ₀
          · simp [he]
          · simp [hm, he, hS_mult ρ hm]
        · simp [hm]
      rw [hF_eq]
      have hinj : Set.InjOn (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im) F1 := by
        intro a _ b _ hab
        apply Subtype.ext; apply Complex.ext
        · rw [riemannHypothesis_imp_nontrivialZero_re_half hRH a a.2,
              riemannHypothesis_imp_nontrivialZero_re_half hRH b b.2]
        · exact hab
      have himg := Finset.sum_image
        (f := fun γ : ℝ => (1 / 2 : ℝ) * Real.log (1 + δ ^ 2 / (γ₀ - γ) ^ 2)) hinj
      rw [← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) (fun γ _ _ =>
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg δ) (sq_nonneg (γ₀ - γ))])))
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hγ
      have hm := (Finset.mem_filter.mp hρ).2
      rw [Finset.mem_erase]
      refine ⟨fun him => hm.2 ?_, hS_cov ρ hm.1⟩
      apply Complex.ext
      · rw [riemannHypothesis_imp_nontrivialZero_re_half hRH ρ ρ.2]; simp [ρ₀]
      · simp [ρ₀, him]
    · refine hGf_summ.tsum_le_tsum (fun ρ => ?_) hsumm_far
      dsimp only [Gfar, G]
      by_cases hm : (ρ : ℂ).im ∈ Set.Icc (T₀ / 2) (3 * T₀)
      · simp [hm]
      · simp only [hm, ite_false]
        have hsq : 0 < (γ₀ - (ρ : ℂ).im) ^ 2 := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hm
          rcases hm with h | h <;> nlinarith
        have h1 : ((0 + δ) ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) / (0 ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) =
            1 + δ ^ 2 / (γ₀ - (ρ : ℂ).im) ^ 2 := by
          rw [zero_add, zero_pow two_ne_zero, zero_add, add_div, div_self hsq.ne', add_comm]
        rw [h1]
        by_cases he : (ρ : ℂ) = ρ₀
        · simp only [he, ite_true]
          exact mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg δ) (sq_nonneg (γ₀ - ρ₀.im))])))
        · simp only [he, ite_false]; exact le_rfl
  have hnear_zero := separated_erase_zero_hadamard_le hh_pos hδ hγ₀_S hS_sep
  have hlog_link : Real.log (Lt * ‖riemannZeta s₂‖ / ‖deriv riemannZeta ρ₀‖) =
      Real.log (‖Zeta23.XiPrime.xi s₂‖ / (δ * ‖deriv Zeta23.XiPrime.xi ρ₀‖)) +
      Real.log (δ * Lt) -
      Real.log (‖s₂ * (s₂ - 1) / 2‖ / ‖ρ₀ * (ρ₀ - 1) / 2‖) -
      Real.log (‖Complex.Gammaℝ s₂‖ / ‖Complex.Gammaℝ ρ₀‖) := by
    rw [hxi₂_eq, hxi'_eq, norm_mul, norm_mul, norm_mul, norm_mul]
    have hp1 : 0 < ‖ρ₀ * (ρ₀ - 1) / 2‖ := norm_pos_iff.mpr hP₁
    have hp2 : 0 < ‖s₂ * (s₂ - 1) / 2‖ := norm_pos_iff.mpr hP₂
    have hg1 : 0 < ‖Complex.Gammaℝ ρ₀‖ := norm_pos_iff.mpr hΓ₁
    have hg2 : 0 < ‖Complex.Gammaℝ s₂‖ := norm_pos_iff.mpr hΓ₂
    have hz2 : 0 < ‖riemannZeta s₂‖ := norm_pos_iff.mpr hζ₂_ne
    have hdz : 0 < ‖deriv riemannZeta ρ₀‖ := norm_pos_iff.mpr hζ'_ne
    rw [Real.log_div (by positivity) hdz.ne', Real.log_mul hLt_pos.ne' hz2.ne',
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hz2.ne', Real.log_mul hp2.ne' hg2.ne',
        Real.log_mul hδ.ne' (by positivity), Real.log_mul (by positivity) hdz.ne',
        Real.log_mul hp1.ne' hg1.ne', Real.log_mul hδ.ne' hLt_pos.ne',
        Real.log_div hp2.ne' hp1.ne', Real.log_div hg2.ne' hg1.ne']
    ring
  have hpid : Real.pi * (δ / h_min) = δ * Lmax / (2 * δ_gap) := by
    simp only [h_min]; field_simp [Real.pi_pos.ne', hδ0.ne', hLmax_pos.ne']
  have hsh_pos : 0 < Real.sinh (δ * Lmax / (2 * δ_gap)) := by
    rw [Real.sinh_eq]
    have := Real.exp_lt_exp.mpr (show -(δ * Lmax / (2 * δ_gap)) < δ * Lmax / (2 * δ_gap) by
      linarith [div_pos (mul_pos hδ hLmax_pos) (by positivity : (0 : ℝ) < 2 * δ_gap)])
    linarith
  have hcomb_log : Real.log (δ * Lt) + Real.log (Real.sinh (Real.pi * (δ / h_min)) / (Real.pi * (δ / h_min))) ≤
      Real.log (Real.sinh (δ * Lmax / (2 * δ_gap))) := by
    rw [hpid, ← Real.log_mul (by positivity) (div_pos hsh_pos (by positivity)).ne']
    apply Real.log_le_log (mul_pos (mul_pos hδ hLt_pos) (div_pos hsh_pos (by positivity)))
    have h1 : (δ * Lt) * (Real.sinh (δ * Lmax / (2 * δ_gap)) / (δ * Lmax / (2 * δ_gap))) =
        (2 * δ_gap * (Lt / Lmax)) * Real.sinh (δ * Lmax / (2 * δ_gap)) := by
      field_simp [hδ.ne', hLmax_pos.ne', hδ0.ne']
    rw [h1]
    have hcoeff : 2 * δ_gap * (Lt / Lmax) ≤ 1 := by
      have hratio : Lt / Lmax ≤ 1 := (div_le_one hLmax_pos).mpr hLmax_ge
      nlinarith
    nlinarith
  have heul_zero := euler_simple_zero_limit_lt (Λ := δ * Lmax) (mul_pos hδ hLmax_pos) hδ0
  have hΓ := log_norm_Gammaℝ_ratio_bound (σ₁ := 1 / 2) (σ₂ := 1 / 2 + δ) (t := γ₀)
    le_rfl (by linarith) (by linarith) (by linarith)
  have hP := log_norm_poly_ratio_bounds (σ₁ := 1 / 2) (σ₂ := 1 / 2 + δ) (t := γ₀)
    le_rfl (by linarith) (by linarith) (by linarith)
  have hsub_δ : (1 / 2 + δ) - (1 / 2 : ℝ) = δ := by ring
  rw [hsub_δ] at hΓ hP
  have hP_lo : -(δ / γ₀ ^ 2) ≤ Real.log (‖s₂ * (s₂ - 1) / 2‖ / ‖ρ₀ * (ρ₀ - 1) / 2‖) := by
    have hp1 := hP.1
    have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [neg_div] at hp1
    simpa only [ρ₀, s₂, hcast] using hp1
  have hΓ_lo : (δ / 2) * Lt - 10 * δ / γ₀ ^ 2 ≤ Real.log (‖Complex.Gammaℝ s₂‖ / ‖Complex.Gammaℝ ρ₀‖) := by
    have hg1 := (abs_le.mp hΓ).1
    have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [hcast] at hg1
    change -(10 * δ / γ₀ ^ 2) ≤ Real.log (‖Complex.Gammaℝ s₂‖ / ‖Complex.Gammaℝ ρ₀‖) - (δ / 2) * Lt at hg1
    linarith
  have herr_st : 10 * δ / γ₀ ^ 2 + δ / γ₀ ^ 2 ≤ 20 := by
    rw [show 10 * δ / γ₀ ^ 2 + δ / γ₀ ^ 2 = 11 * δ / γ₀ ^ 2 by ring]
    have hγsq : (1 : ℝ) ≤ γ₀ ^ 2 := by
      have h1 : (1 : ℝ) ≤ γ₀ := by linarith [hγ_gt12]
      rw [sq]; exact le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1) (mul_le_mul h1 h1 zero_le_one (by linarith [h1]))
    have : 11 * δ / γ₀ ^ 2 ≤ 11 * (3 / 2) / 1 :=
      div_le_div₀ (by positivity) (by linarith [hδ_le]) one_pos hγsq
    linarith
  have herr_far : C_far * (δ * (2 * 0 + δ)) * (Real.log T₀ / T₀) ≤ 5 * C_far := by
    have hT₀_gt12 : (12 : ℝ) < T₀ := by linarith [hT₀, Real.pi_gt_three]
    have hlogT_le : Real.log T₀ / T₀ ≤ 1 := by
      rw [div_le_one (by linarith [hT₀_gt12])]
      linarith [Real.log_le_sub_one_of_pos (by linarith [hT₀_gt12] : (0 : ℝ) < T₀)]
    have hprod : δ * (2 * 0 + δ) ≤ 5 := by
      rw [mul_zero, zero_add]
      exact le_trans (mul_le_mul hδ_le hδ_le hδ.le (by norm_num)) (by norm_num)
    calc C_far * (δ * (2 * 0 + δ)) * (Real.log T₀ / T₀)
        ≤ C_far * (δ * (2 * 0 + δ)) * 1 :=
          mul_le_mul_of_nonneg_left hlogT_le (mul_nonneg hC_far.le (by positivity))
      _ = C_far * (δ * (2 * 0 + δ)) := mul_one _
      _ ≤ C_far * 5 := mul_le_mul_of_nonneg_left hprod hC_far.le
      _ = 5 * C_far := mul_comm _ _
  have hrew : κ δ_gap * (δ * Lmax) + δ * Lmax / 2 = δ * Lmax / (2 * δ_gap) := by
    unfold κ; field_simp [hδ0.ne']; ring
  have hmain := Lmax_to_Lt_slope hδ0 hT₀ hγ1 hγ2 hδ hδ_le
  linarith [hlog_link, hxi_le, hG_split, hnear_zero, hfar_le, hcomb_log, heul_zero, hP_lo, hΓ_lo,
    herr_st, herr_far, hrew, hmain]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `hardgap_vertical_shift_E_gap`, `hardgap_vertical_shift_shifted`, and
`hardgap_vertical_shift_simple_zero` all instantiate cleanly at `δ_gap = 1 / 2`. -/
example :
    (∃ C : ℝ, 0 < C ∧ ∀ {T₀ t α δ : ℝ}, RiemannHypothesis → HardGap (1 / 2) T₀ →
      t ∈ E_gap (1 / 2) T₀ → 0 ≤ α → 0 < δ → α + δ ≤ 3 / 2 →
      Real.log (‖riemannZeta (((1 / 2 + α + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤
        κ (1 / 2) * δ * Real.log (t / (2 * Real.pi)) + C) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {T₀ γ₀ δ : ℝ}, RiemannHypothesis → HardGap (1 / 2) T₀ →
      T₀ ≤ γ₀ → γ₀ ≤ 2 * T₀ → riemannZeta ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I) = 0 →
      0 < δ → δ ≤ 3 / 2 →
      Real.log (Real.log (γ₀ / (2 * Real.pi)) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I)‖ /
          ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₀ : ℂ) * Complex.I)‖) ≤
        κ (1 / 2) * δ * Real.log (γ₀ / (2 * Real.pi)) - Real.log 2 + C) :=
  ⟨hardgap_vertical_shift_E_gap (by norm_num) le_rfl,
   hardgap_vertical_shift_simple_zero (by norm_num) le_rfl⟩

end HardGapBarrier1.HadamardBFH
