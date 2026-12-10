/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HadamardBFH.T2A_HadamardShift
import HardGapBarrier1.HadamardBFH.T2A_BFHLemma21
import HardGapBarrier1.HarperComb.T3B_HarperCombDischarge
import HardGapBarrier1.SubharmonicDisk.T3C_DiskMeanValue

/-!
# Pure-AH Cauchy-Pompeiu — Lemma 1 Part A: Near-Zero Hadamard–Euler Transfer & Shifted Ceiling

Pure-Mathlib analytic prerequisites for `P2B_SubMicroscopicINeg` (`0` `sorry`, standard axioms):
1. `Lstar_bounds`: elementary bounds `4 < L_*`, `(1/2) log T₀ ≤ L_* < log T₀`, and
   `L_* ≤ 2 log(T₀ / (2π))` for `T₀ ≥ exp(exp 2) + 1`.
2. `hadamard_euler_near_zero_ratio`: on `J_γ = [γ - π δ_gap / L_*, γ + π δ_gap / L_*]`, proves
   `‖ζ(1/2 + α + i u)‖⁻² ≤ C_had(δ) * ((σ₀² + (u - γ)²) / (α² + (u - γ)²)) * ‖ζ(1/2 + σ₀ + i u)‖⁻²`
   using `hadamard_zeta_ratio_stirling`, `separated_finset_hadamard_le` on `S.erase γ` with
   `d_min = 1 / 2` (yielding `cosh²(3 / (2 δ_gap))`), and `far_zeros_log_sum_le`.
3. `pointwise_shifted_littlewood_bound`: bounds `‖ζ(1/2 + 3 / L_* + i u)‖⁻² ≤ C_bdy * √T₀`
   uniformly on `u ∈ [T₀, 2 T₀]` via `hardgap_prime_sum_majorant_shifted`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Metric Real Set Filter Topology
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.SubharmonicDisk

namespace BallotBessel.ShellBase

noncomputable section

/-- Elementary bounds on `L_* = log(3 T₀ / (2π))` for `T₀ ≥ exp(exp 2) + 1`. -/
lemma Lstar_bounds {T₀ : ℝ} (hT₀ : Real.exp (Real.exp 2) + 1 ≤ T₀) :
    4 < Real.log (3 * T₀ / (2 * Real.pi)) ∧
    (1 / 2 : ℝ) * Real.log T₀ ≤ Real.log (3 * T₀ / (2 * Real.pi)) ∧
    Real.log (3 * T₀ / (2 * Real.pi)) < Real.log T₀ ∧
    Real.log (3 * T₀ / (2 * Real.pi)) ≤ 2 * Real.log (T₀ / (2 * Real.pi)) := by
  have he2_gt7 : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_one_gt_d9]
  have hT_pos : 0 < T₀ := by linarith [Real.exp_pos (Real.exp 2)]
  have hlogT_gt7 : (7 : ℝ) < Real.log T₀ := by
    have h1 : Real.exp 7 < T₀ := lt_of_lt_of_le (Real.exp_lt_exp.mpr he2_gt7) (by linarith)
    rw [← Real.log_exp 7]; exact Real.log_lt_log (Real.exp_pos 7) h1
  have h2pi_lt8 : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
  have h2pi_gt6 : 6 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlog_2pi3_lt1 : Real.log (2 * Real.pi / 3) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have h1 : 2 * Real.pi / 3 < 8 / 3 := by linarith
    linarith [Real.exp_one_gt_d9]
  have hlog_2pi_lt2 : Real.log (2 * Real.pi) < 2.1 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have he21 : (8 : ℝ) < Real.exp (2.1 : ℝ) := by
      have h1 : Real.exp 2 * Real.exp (0.1 : ℝ) = Real.exp (2.1 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      have h2 : (1.1 : ℝ) ≤ Real.exp (0.1 : ℝ) := by linarith [Real.add_one_le_exp (0.1 : ℝ)]
      have h3 : (7.3 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_one_gt_d9]
      nlinarith [Real.exp_pos 2]
    linarith
  have hLstar_eq : Real.log (3 * T₀ / (2 * Real.pi)) = Real.log T₀ - Real.log (2 * Real.pi / 3) := by
    rw [show 3 * T₀ / (2 * Real.pi) = T₀ / (2 * Real.pi / 3) by field_simp [Real.pi_ne_zero],
        Real.log_div hT_pos.ne' (by positivity)]
  have hLT_eq : Real.log (T₀ / (2 * Real.pi)) = Real.log T₀ - Real.log (2 * Real.pi) :=
    Real.log_div hT_pos.ne' (by positivity)
  have hlog_2pi3_pos : 0 < Real.log (2 * Real.pi / 3) :=
    Real.log_pos (by rw [one_lt_div (by norm_num)]; linarith)
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [he2_gt7]
  have hLstar_add : Real.log (3 * T₀ / (2 * Real.pi)) = Real.log (T₀ / (2 * Real.pi)) + Real.log 3 := by
    rw [show 3 * T₀ / (2 * Real.pi) = (T₀ / (2 * Real.pi)) * 3 by ring,
        Real.log_mul (by positivity) (by norm_num)]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 400000 in
/-- **Near-Zero Hadamard–Euler Transfer Ratio on `J_γ`:**
For any `γ ∈ [T₀/2, 3 T₀]` with `ζ(1/2 + i γ) = 0`, any `α ∈ (0, 1 / L_*]`, and any
`u ∈ [T₀, 2 T₀]` with `|u - γ| ≤ π δ_gap / L_*` (`σ₀ := 3 / L_*`),
`‖ζ(1/2 + α + i u)‖⁻² ≤ C_had(δ_gap) * ((σ₀² + (u - γ)²) / (α² + (u - γ)²)) * ‖ζ(1/2 + σ₀ + i u)‖⁻²`. -/
theorem hadamard_euler_near_zero_ratio {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (_hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_had : ℝ, 0 < C_had ∧
      ∀ {T₀ α γ u : ℝ}, RiemannHypothesis → HardGap δ_gap T₀ →
        Real.exp (Real.exp 2) + 1 ≤ T₀ →
        0 < α → α ≤ 1 / Real.log (3 * T₀ / (2 * Real.pi)) →
        T₀ ≤ u → u ≤ 2 * T₀ →
        T₀ / 2 ≤ γ → γ ≤ 3 * T₀ →
        riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 →
        |u - γ| ≤ Real.pi * δ_gap / Real.log (3 * T₀ / (2 * Real.pi)) →
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
          C_had * (((3 / Real.log (3 * T₀ / (2 * Real.pi))) ^ 2 + (u - γ) ^ 2) /
            (α ^ 2 + (u - γ) ^ 2)) *
          ‖riemannZeta (((1 / 2 + 3 / Real.log (3 * T₀ / (2 * Real.pi)) : ℝ) : ℂ) +
            (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  set C_had : ℝ := Real.cosh (3 / (2 * δ_gap)) ^ 2 * Real.exp (40 + 10 * C_far)
  refine ⟨C_had, by positivity, fun {T₀ α γ u} hRH hHG hT₀ hα0 hα_le hu1 hu2 hγ1 hγ2 hζγ hnear => ?_⟩
  set Lstar : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  set σ₀ : ℝ := 3 / Lstar
  set δ : ℝ := σ₀ - α
  set h_min : ℝ := 2 * Real.pi * δ_gap / Lstar
  have hL := Lstar_bounds hT₀
  have hL_gt4 : 4 < Lstar := hL.1
  have hL_pos : 0 < Lstar := by linarith
  have hh_pos : 0 < h_min := by dsimp only [h_min]; positivity
  have hσ₀_le : σ₀ ≤ 3 / 4 := by dsimp only [σ₀]; rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith
  have hδ_pos : 0 < δ := by
    dsimp only [δ, σ₀]
    have h1 : 1 / Lstar < 3 / Lstar := div_lt_div_of_pos_right (by norm_num) hL_pos
    linarith
  have hα_add_δ : α + δ = σ₀ := by dsimp only [δ]; ring
  have hsum : α + δ ≤ 3 / 2 := by linarith
  have hT₀_4pi : 4 * Real.pi < T₀ := hHG.2.2.1
  have hu_gt12 : 12 < u := by linarith [Real.pi_gt_three]
  have hζα_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half hRH (by simp; linarith) (fun h => by
      have := congrArg Complex.im h; simp at this; linarith)
  have hζσ_ne : riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half hRH (by simp; positivity) (fun h => by
      have := congrArg Complex.im h; simp at this; linarith)
  obtain ⟨hsumm, hst⟩ := hadamard_zeta_ratio_stirling hRH (by linarith) hα0.le hδ_pos hsum hζα_ne
  obtain ⟨S, _, hS_cov, hS_sep, hS_mult⟩ := hardgap_near_zeros_finset hRH hHG
  obtain ⟨hsumm_far, hfar_le⟩ := hfar hT₀_4pi hu1 hu2 hα0.le hδ_pos
  have hsplit := tsum_split_near_far hRH
    (g := fun x => (1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (u - x) ^ 2) / (α ^ 2 + (u - x) ^ 2)))
    (fun x => mul_nonneg (by norm_num)
      (Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith))))
    hS_cov hS_mult hsumm hsumm_far
  have hγ_nt : Zeta23.IsNontrivialZero ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) :=
    ⟨hζγ, by simp, by simp; norm_num⟩
  have hγ_S : γ ∈ S := by
    have := hS_cov ⟨(1 / 2 : ℂ) + (γ : ℂ) * Complex.I, hγ_nt⟩ (by simp; exact ⟨hγ1, hγ2⟩)
    simpa using this
  have hS_split : (∑ x ∈ S, (1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (u - x) ^ 2) / (α ^ 2 + (u - x) ^ 2))) =
      (1 / 2 : ℝ) * Real.log ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) +
      ∑ x ∈ S.erase γ, (1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (u - x) ^ 2) / (α ^ 2 + (u - x) ^ 2)) := by
    rw [← Finset.add_sum_erase _ _ hγ_S, hα_add_δ]
  have hsep' : ∀ x ∈ S.erase γ, ∀ y ∈ S.erase γ, x < y → h_min ≤ y - x :=
    fun x hx y hy hxy => hS_sep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
  have hdist' : ∀ x ∈ S.erase γ, (1 / 2 : ℝ) * h_min ≤ |u - x| := by
    intro x hx
    have hx_ne : x ≠ γ := (Finset.mem_erase.mp hx).1
    have hx_S : x ∈ S := Finset.mem_of_mem_erase hx
    have hgap_x : h_min ≤ |x - γ| := by
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact hS_sep x hx_S γ hγ_S hlt
      · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hS_sep γ hγ_S x hx_S hgt
    have htri : |x - γ| ≤ |u - x| + |u - γ| := by
      calc |x - γ| = |(x - u) + (u - γ)| := by ring_nf
        _ ≤ |x - u| + |u - γ| := abs_add_le _ _
        _ = |u - x| + |u - γ| := by rw [abs_sub_comm]
    have hh2 : (1 / 2 : ℝ) * h_min = Real.pi * δ_gap / Lstar := by dsimp only [h_min]; ring
    linarith
  have hnear_bd := separated_finset_hadamard_le hh_pos hα0.le hδ_pos (by norm_num) le_rfl
    (Or.inl (by norm_num)) hsep' hdist'
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_pow] at hnear_bd
  have heul_cosh : (1 / 2 : ℝ) * Real.log (eulerRatio (α / h_min) ((α + δ) / h_min) 1) ≤
      Real.log (Real.cosh (3 / (2 * δ_gap))) := by
    unfold eulerRatio
    set a : ℝ := α / h_min
    set b : ℝ := (α + δ) / h_min
    have hpb : Real.pi * b = 3 / (2 * δ_gap) := by
      dsimp only [b, h_min]; rw [hα_add_δ]; dsimp only [σ₀]
      field_simp [Real.pi_pos.ne', hδ0.ne', hL_pos.ne']
    have hca : 1 + Real.sinh (Real.pi * a) ^ 2 = Real.cosh (Real.pi * a) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * a)]
    have hrew : 1 + (Real.sinh (Real.pi * b) ^ 2 - Real.sinh (Real.pi * a) ^ 2) /
          (1 + Real.sinh (Real.pi * a) ^ 2) =
        Real.cosh (Real.pi * b) ^ 2 / Real.cosh (Real.pi * a) ^ 2 := by
      rw [hca]
      have hpos : Real.cosh (Real.pi * a) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
      field_simp [hpos]; linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * a), Real.cosh_sq_sub_sinh_sq (Real.pi * b)]
    rw [hrew]
    have hge1 : (1 : ℝ) ≤ Real.cosh (Real.pi * a) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * a), sq_nonneg (Real.sinh (Real.pi * a))]
    have hdiv_le : Real.cosh (Real.pi * b) ^ 2 / Real.cosh (Real.pi * a) ^ 2 ≤ Real.cosh (Real.pi * b) ^ 2 :=
      div_le_self (sq_nonneg _) hge1
    have hlog := Real.log_le_log (div_pos (sq_pos_of_pos (Real.cosh_pos _)) (sq_pos_of_pos (Real.cosh_pos _))) hdiv_le
    rw [Real.log_pow] at hlog
    have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast2, hpb] at hlog
    rw [hpb]
    linarith only [hlog]
  have hst_hi := (abs_le.mp hst).2
  have hlog_u_nn : 0 ≤ (δ / 2) * Real.log (u / (2 * Real.pi)) :=
    mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four])))
  have herr_st : 13 * δ / u ^ 2 ≤ 20 := by
    have : 13 * δ / u ^ 2 ≤ 13 * (3 / 2) / 1 :=
      div_le_div₀ (by positivity) (by linarith) one_pos (by nlinarith [hu_gt12])
    linarith
  have herr_far : C_far * (δ * (2 * α + δ)) * (Real.log T₀ / T₀) ≤ 5 * C_far := by
    have hT_pos : 0 < T₀ := by linarith [hT₀_4pi, Real.pi_pos]
    have hlogT_le : Real.log T₀ / T₀ ≤ 1 := by
      rw [div_le_one hT_pos]; linarith [Real.log_le_sub_one_of_pos hT_pos]
    have hprod : δ * (2 * α + δ) ≤ 5 := by nlinarith
    calc C_far * (δ * (2 * α + δ)) * (Real.log T₀ / T₀)
        ≤ C_far * (δ * (2 * α + δ)) * 1 := mul_le_mul_of_nonneg_left hlogT_le (by positivity)
      _ = C_far * (δ * (2 * α + δ)) := mul_one _
      _ ≤ C_far * 5 := mul_le_mul_of_nonneg_left hprod hC_far.le
      _ = 5 * C_far := mul_comm _ _
  have hlog_tot : Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) ≤
      (1 / 2 : ℝ) * Real.log ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) +
        Real.log (Real.cosh (3 / (2 * δ_gap))) + 20 + 5 * C_far := by
    rw [show (1 / 2 + α + δ : ℝ) = 1 / 2 + σ₀ by linarith] at hst_hi
    linarith only [hst_hi, hsplit, hS_split, hnear_bd, heul_cosh, hfar_le, hlog_u_nn, herr_st, herr_far]
  have h1_pos : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζα_ne
  have h2_pos : 0 < ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζσ_ne
  have hlor_pos : 0 < (σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2) := by positivity
  have hexp_lhs : Real.exp (2 * Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖)) =
      ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by
    set q : ℝ := ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖
    have hq_pos : 0 < q := div_pos h2_pos h1_pos
    have hlog2 : 2 * Real.log q = Real.log (q ^ (2 : ℕ)) := by rw [Real.log_pow]; push_cast; ring
    rw [hlog2, Real.exp_log (sq_pos_of_pos hq_pos), div_pow]
  have hexp_rhs : Real.exp (2 * ((1 / 2 : ℝ) * Real.log ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) +
      Real.log (Real.cosh (3 / (2 * δ_gap))) + 20 + 5 * C_far)) =
      C_had * ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) := by
    have harg : 2 * ((1 / 2 : ℝ) * Real.log ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) +
        Real.log (Real.cosh (3 / (2 * δ_gap))) + 20 + 5 * C_far) =
        Real.log ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) +
        Real.log (Real.cosh (3 / (2 * δ_gap)) ^ (2 : ℕ)) + (40 + 10 * C_far) := by
      rw [Real.log_pow]; push_cast; ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_log hlor_pos,
        Real.exp_log (sq_pos_of_pos (Real.cosh_pos _))]
    dsimp only [C_had]; ring
  have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_tot (by norm_num : (0 : ℝ) ≤ 2))
  rw [hexp_lhs, hexp_rhs] at hexp_le
  have hinv_eq : ∀ x : ℝ, 0 < x → x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := fun x hx => by
    rw [Real.rpow_neg hx.le, Real.rpow_two]
  rw [hinv_eq _ h1_pos, hinv_eq _ h2_pos, inv_eq_one_div, inv_eq_one_div]
  have hcross := (div_le_iff₀ (sq_pos_of_pos h1_pos)).mp hexp_le
  rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos h1_pos) (sq_pos_of_pos h2_pos)]
  nlinarith

set_option maxHeartbeats 400000 in
/-- Pointwise shifted Littlewood bound at `σ₀ = 3 / L_*` for all `u ∈ [T₀, 2 T₀]`. -/
theorem pointwise_shifted_littlewood_bound {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2) :
    ∃ C_bdy : ℝ, 0 < C_bdy ∧
      ∀ {T₀ u : ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        T₀ ≤ u → u ≤ 2 * T₀ →
        ‖riemannZeta (((1 / 2 + 3 / Real.log (3 * T₀ / (2 * Real.pi)) : ℝ) : ℂ) +
          (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤ C_bdy * Real.sqrt T₀ := by
  obtain ⟨C_maj0, hC_maj0, hmaj⟩ := hardgap_prime_sum_majorant_shifted hδ0 hδ_half HardGapBarrier1.lambda_unit_pos
  have h1m_pos : 0 < 1 - Real.exp (-(3 / δ_gap)) := by
    have : Real.exp (-(3 / δ_gap)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    linarith
  set C_sl : ℝ := C2 lambda_unit δ_gap
  have hφ_gt1 : (1 : ℝ) < Real.goldenRatio := by
    have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    have h5 : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hCsl_pos : 0 < C_sl := by
    rw [show C_sl = Real.log Real.goldenRatio / δ_gap from C2_at_lambda_unit hδ0]
    exact div_pos (Real.log_pos hφ_gt1) hδ0
  set C_maj : ℝ := Real.log (1 / (1 - Real.exp (-(3 / δ_gap)))) + C_maj0
  have hCmaj_nn : 0 ≤ C_maj := add_nonneg (Real.log_nonneg ((one_le_div h1m_pos).mpr
    (by linarith [Real.exp_pos (-(3 / δ_gap))]))) hC_maj0.le
  set K : ℝ := 23 + C_sl / 2 + C_maj + 1
  set T_thr : ℝ := Real.exp (Real.exp (4 * K))
  set C_comp : ℝ := Real.exp (2 * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj))
  refine ⟨max 1 C_comp, by positivity, fun {T₀ u} hT₀ hRH hHG hu1 hu2 => ?_⟩
  set Lstar : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  set σ₀ : ℝ := 3 / Lstar
  have hL := Lstar_bounds hT₀
  have hL_pos : 0 < Lstar := by linarith [hL.1]
  have hT_pos : 0 < T₀ := by linarith [Real.exp_pos (Real.exp 2)]
  have hlogT_pos : 0 < Real.log T₀ := lt_trans hL_pos hL.2.2.1
  have hσ_lo : 3 / Real.log T₀ ≤ σ₀ := div_le_div_of_nonneg_left (by norm_num) hL_pos hL.2.2.1.le
  have hσ_le : σ₀ ≤ 3 / 4 := by dsimp only [σ₀]; rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith [hL.1]
  have hζ_ne : riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half hRH (by simp; dsimp only [σ₀]; positivity) (fun h => by
      have := congrArg Complex.im h; simp at this; linarith [hHG.2.2.1, Real.pi_pos])
  have hnorm_pos : 0 < ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζ_ne
  have hrew : ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ) =
      Real.exp (2 * Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹)) := by
    rw [Real.rpow_def_of_pos hnorm_pos, Real.log_inv]; congr 1; ring
  have hlog_u_le : Real.log (u / (2 * Real.pi)) ≤ Real.log T₀ :=
    Real.log_le_log (div_pos (by linarith) (by positivity))
      (by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three])
  have hlam_lt1 : lambda_unit < 1 := by
    unfold lambda_unit
    have hφ : Real.goldenRatio < Real.exp (1 / 2) := by
      have h5 : Real.sqrt 5 < 2.24 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have he : (1.64 : ℝ) < Real.exp (1 / 2) := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
      linarith
    have hlogφ : Real.log Real.goldenRatio < 1 / 2 := by
      calc Real.log Real.goldenRatio < Real.log (Real.exp (1 / 2)) :=
            Real.log_lt_log Real.goldenRatio_pos hφ
        _ = 1 / 2 := Real.log_exp _
    linarith
  rw [hrew]
  by_cases hbig : T_thr ≤ T₀
  · set x : ℝ := (Real.log T₀) ^ 2
    have hlogT_ge : Real.exp (4 * K) ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp (4 * K))]; exact Real.log_le_log (Real.exp_pos _) hbig
    have hll_ge : 4 * K ≤ Real.log (Real.log T₀) := by
      rw [← Real.log_exp (4 * K)]; exact Real.log_le_log (Real.exp_pos _) hlogT_ge
    have hK_ge1 : (1 : ℝ) ≤ K := by dsimp only [K]; linarith
    have hll_pos : 0 < Real.log (Real.log T₀) := by linarith
    have hlogT_ge7 : 7 ≤ Real.log T₀ := by
      have : (7 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith [Real.exp_one_gt_d9]
      exact this.trans (by
        have h1 : Real.exp (Real.exp 2) < T₀ := by linarith
        rw [← Real.log_exp (Real.exp 2)]; exact (Real.log_lt_log (Real.exp_pos _) h1).le)
    have hx2 : 2 ≤ x := by dsimp only [x]; nlinarith
    have hxT : x ≤ T₀ := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Real.sqrt T₀ / 2)
      rw [Real.log_div (Real.sqrt_pos.mpr hT_pos).ne' (by norm_num), Real.log_sqrt hT_pos.le] at h1
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hsq : Real.log T₀ ≤ Real.sqrt T₀ := by linarith
      dsimp only [x]; calc (Real.log T₀) ^ 2 ≤ (Real.sqrt T₀) ^ 2 := pow_le_pow_left₀ hlogT_pos.le hsq 2
        _ = T₀ := Real.sq_sqrt hT_pos.le
    have hlogx : Real.log x = 2 * Real.log (Real.log T₀) := by dsimp only [x]; rw [Real.log_pow]; push_cast; ring
    have hβ32 : σ₀ + lambda_unit / Real.log x ≤ 3 / 2 := by
      have hdiv : lambda_unit / Real.log x ≤ 3 / 4 := by
        rw [hlogx, div_le_iff₀ (by linarith)]; linarith
      linarith
    have h1 := hmaj hRH hHG hu1 hu2 hx2 (hxT.trans hu1) (by norm_num : (0 : ℝ) < 3) hσ_lo hβ32
    have hcc : -ccPrimeSum x (σ₀ * Real.log x + lambda_unit) u ≤ 23 * Real.log T₀ / Real.log (Real.log T₀) := by
      have hlam_ge : lambda_unit ≤ σ₀ * Real.log x + lambda_unit :=
        le_add_of_nonneg_left (mul_nonneg (by dsimp only [σ₀]; positivity) (by rw [hlogx]; positivity))
      have hab := (abs_le.mp (abs_ccPrimeSum_le hx2 hlam_ge u)).1
      have hsq : Real.sqrt x = Real.log T₀ := Real.sqrt_sq hlogT_pos.le
      rw [hsq] at hab
      have hrew2 : 46 * Real.log T₀ / Real.log x = 23 * Real.log T₀ / Real.log (Real.log T₀) := by rw [hlogx]; ring
      linarith
    have hlog_bd : Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ≤
        Real.log T₀ / 4 := by
      have hsl : C_sl * (Real.log (u / (2 * Real.pi)) / Real.log x) ≤
          (C_sl / 2) * (Real.log T₀ / Real.log (Real.log T₀)) := by
        rw [hlogx]
        have : Real.log (u / (2 * Real.pi)) / (2 * Real.log (Real.log T₀)) ≤
            Real.log T₀ / (2 * Real.log (Real.log T₀)) :=
          div_le_div_of_nonneg_right hlog_u_le (by linarith)
        have heq : C_sl * (Real.log T₀ / (2 * Real.log (Real.log T₀))) =
            (C_sl / 2) * (Real.log T₀ / Real.log (Real.log T₀)) := by ring
        nlinarith
      have hrat_ge1 : 1 ≤ Real.log T₀ / Real.log (Real.log T₀) := by
        rw [one_le_div hll_pos]; linarith [Real.log_le_sub_one_of_pos hlogT_pos]
      have hCmaj_le : C_maj ≤ C_maj * (Real.log T₀ / Real.log (Real.log T₀)) :=
        le_mul_of_one_le_right hCmaj_nn hrat_ge1
      have h23 : 23 * Real.log T₀ / Real.log (Real.log T₀) =
          23 * (Real.log T₀ / Real.log (Real.log T₀)) := by ring
      have h1' : Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ≤
          -ccPrimeSum x (σ₀ * Real.log x + lambda_unit) u +
            C_sl * (Real.log (u / (2 * Real.pi)) / Real.log x) + C_maj := by
        dsimp only [C_maj]; linarith only [h1]
      have htot : Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ≤
          K * (Real.log T₀ / Real.log (Real.log T₀)) := by
        have hKeq : K * (Real.log T₀ / Real.log (Real.log T₀)) =
            23 * (Real.log T₀ / Real.log (Real.log T₀)) +
            (C_sl / 2) * (Real.log T₀ / Real.log (Real.log T₀)) +
            C_maj * (Real.log T₀ / Real.log (Real.log T₀)) +
            1 * (Real.log T₀ / Real.log (Real.log T₀)) := by dsimp only [K]; ring
        linarith only [h1', hcc, hsl, hCmaj_le, h23, hrat_ge1, hKeq]
      have hK_le : K * (Real.log T₀ / Real.log (Real.log T₀)) ≤ Real.log T₀ / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ hll_pos (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_left hll_ge hlogT_pos.le
        linarith only [hmul]
      exact htot.trans hK_le
    have hsqrt_eq : Real.sqrt T₀ = Real.exp (Real.log T₀ / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hT_pos]; congr 1; ring
    calc Real.exp (2 * Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹))
        ≤ Real.exp (Real.log T₀ / 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 * Real.sqrt T₀ := by rw [one_mul, hsqrt_eq]
      _ ≤ max 1 C_comp * Real.sqrt T₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · push Not at hbig
    have hlog4_ge : 4 / 3 ≤ Real.log 4 := by
      have h2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; norm_num; linarith
    have hβ32 : σ₀ + lambda_unit / Real.log 4 ≤ 3 / 2 := by
      have hdiv : lambda_unit / Real.log 4 ≤ 3 / 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hx4 : (4 : ℝ) ≤ T₀ := by
      have h1 : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h2 : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith [Real.exp_one_gt_d9]
      have h3 : Real.exp 2 < Real.exp (Real.exp 2) := Real.exp_lt_exp.mpr h1
      linarith
    have h1 := hmaj hRH hHG hu1 hu2 (by norm_num : (2 : ℝ) ≤ 4) (hx4.trans hu1)
      (by norm_num : (0 : ℝ) < 3) hσ_lo hβ32
    have hlam4 : lambda_unit ≤ σ₀ * Real.log 4 + lambda_unit :=
      le_add_of_nonneg_left (mul_nonneg (by dsimp only [σ₀]; positivity) (by linarith))
    have hcc := (abs_le.mp (abs_ccPrimeSum_le (x := 4) (lam := σ₀ * Real.log 4 + lambda_unit)
      (by norm_num) hlam4 u)).1
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4] at hcc
    have hlogT_le : Real.log T₀ ≤ Real.log T_thr := Real.log_le_log hT_pos hbig.le
    have hsl : C_sl * (Real.log (u / (2 * Real.pi)) / Real.log 4) ≤ C_sl * (Real.log T_thr / Real.log 4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hlog_u_le.trans hlogT_le) (by linarith)) hCsl_pos.le
    have hsqrt_ge1 : 1 ≤ Real.sqrt T₀ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h1' : Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ≤
        -ccPrimeSum 4 (σ₀ * Real.log 4 + lambda_unit) u +
          C_sl * (Real.log (u / (2 * Real.pi)) / Real.log 4) + C_maj := by
      dsimp only [C_maj]; linarith only [h1]
    have hleC : Real.exp (2 * Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹)) ≤ C_comp := by
      dsimp only [C_comp]
      apply Real.exp_le_exp.mpr
      have h92 : 46 * 2 / Real.log 4 = 92 / Real.log 4 := by ring
      linarith only [h1', hcc, h92, hsl]
    calc _ ≤ C_comp * 1 := by rw [mul_one]; exact hleC
      _ ≤ max 1 C_comp * Real.sqrt T₀ := mul_le_mul (le_max_right _ _) hsqrt_ge1 zero_le_one (by positivity)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `hadamard_euler_near_zero_ratio` and `pointwise_shifted_littlewood_bound`
instantiate cleanly at `δ_gap = 1 / 2`. -/
example :
    (∃ C : ℝ, 0 < C ∧ ∀ {T₀ u : ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
      RiemannHypothesis → HardGap (1 / 2) T₀ → T₀ ≤ u → u ≤ 2 * T₀ →
      ‖riemannZeta (((1 / 2 + 3 / Real.log (3 * T₀ / (2 * Real.pi)) : ℝ) : ℂ) +
        (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤ C * Real.sqrt T₀) :=
  pointwise_shifted_littlewood_bound (by norm_num) le_rfl

end BallotBessel.ShellBase
