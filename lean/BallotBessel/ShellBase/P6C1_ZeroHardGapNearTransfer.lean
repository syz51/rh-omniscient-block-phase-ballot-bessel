/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.ShellBase.P2A_NearZeroTransfer
import BallotBessel.ShellBase.P6B2_ZeroHardGapINegBulk
import HardGapBarrier1.SubharmonicDisk.T3C_OverlapAndHolder

/-!
# Paper B2-2 Wave 1A — Zero-Hard-Gap Near-Zero Transfer & Shifted Ceiling (`companion-result` Thm. 1(2) Part A)

Pure-Mathlib analytic prerequisites for `P6C2_SubMicroscopicBulkINeg` (`0` `sorry`, standard axioms,
zero analytic-bridge structures, zero spacing or simplicity assumptions on the bad zero set `E`):
1. `zero_hardgap_hadamard_euler_near_zero_ratio`: for `u ∈ G_bulk E T₀ lam ∩ [γ - π δ / L_*, γ + π δ / L_*]`
   around any good zero `γ ∈ S_good`, with `r := 1 / (4 * max 1 lam * L_*)` and `σ₀ := 3 * r`,
   proves `‖ζ(1/2 + α + i u)‖⁻² ≤ C_had(δ, lam) * ((σ₀² + (u - γ)²) / (α² + (u - γ)²)) * ‖ζ(1/2 + σ₀ + i u)‖⁻²`
   by combining `tsum_split_good_bad_far`, `separated_finset_hadamard_le` on `S_good.erase γ`,
   `hl_hadamard_kernel_sum_le_LT` on `E` (bounded by `3 / 8`!), and `far_zeros_log_sum_le`.
2. `zero_hardgap_pointwise_shifted_littlewood_bound`: bounds `‖ζ(1/2 + σ₀ + i u)‖⁻² ≤ C_bdy(δ, lam) * √T₀`
   uniformly on `u ∈ G_bulk E T₀ lam` via `zero_hardgap_vertical_shift_shifted` + `bfh_lemma21`.
3. `setIntegral_rectC_eq_iterated_integrable`: measurable/integrable 2D Fubini identity on `rectC`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Metric Real Set Filter Topology
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.SubharmonicDisk
open MultiscaleBulk.Bulk

namespace BallotBessel.ShellBase

noncomputable section

/-- Measurable / integrable 2D Fubini identity on `rectC a b c d`. -/
lemma setIntegral_rectC_eq_iterated_integrable {h : ℂ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hh : IntegrableOn h (rectC a b c d)) :
    ∫ z in rectC a b c d, h z =
      ∫ x in a..b, ∫ y in c..d, h ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' rectC a b c d =
      Set.Icc a b ×ˢ Set.Icc c d := by
    ext ⟨x, y⟩; simp [rectC]; tauto
  have hmap : ∫ z in rectC a b c d, h z =
      ∫ p in Set.Icc a b ×ˢ Set.Icc c d, h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have h1 := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding
      h (rectC a b c d)
    rw [hpre] at h1
    rw [← h1]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ => ?_
    congr 1; apply Complex.ext <;> simp
  have hf_int : IntegrableOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc a b ×ˢ Set.Icc c d) := by
    have h1 := (hmp.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.symm.measurableEmbedding (s := rectC a b c d) (f := h)).mpr hh
    rw [hpre] at h1
    refine h1.congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
    dsimp only [Function.comp_apply]
    congr 1; apply Complex.ext <;> simp
  rw [hmap, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hf_int]
  simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
  rw [← intervalIntegral.integral_of_le hab]

set_option maxHeartbeats 500000 in
/-- **Zero-Hard-Gap Near-Zero Hadamard–Euler Transfer Ratio on `G_bulk E T₀ lam ∩ J_γ`:**
For any good zero `γ ∈ [T₀/2, 3 T₀] \ E`, `u ∈ G_bulk E T₀ lam` with `|u - γ| ≤ π δ / L_*`,
`0 < α ≤ 1 / (4 * max 1 lam * L_*)`, and `σ₀ := 3 / (4 * max 1 lam * L_*)`:
`‖ζ(1/2 + α + i u)‖⁻² ≤ C_had(δ, lam) * ((σ₀² + (u - γ)²) / (α² + (u - γ)²)) * ‖ζ(1/2 + σ₀ + i u)‖⁻²`. -/
theorem zero_hardgap_hadamard_euler_near_zero_ratio {δ lam : ℝ}
    (hδ0 : 0 < δ) (_hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) :
    ∃ C_had : ℝ, 0 < C_had ∧
      ∀ {T₀ α γ u : ℝ} {E : Finset ℝ},
        RiemannHypothesis → ZeroHardGapSplit δ T₀ E →
        Real.exp (Real.exp 2) + 1 ≤ T₀ →
        0 < α → α ≤ 1 / (4 * max 1 lam * Real.log (3 * T₀ / (2 * Real.pi))) →
        u ∈ G_bulk E T₀ lam →
        T₀ / 2 ≤ γ → γ ≤ 3 * T₀ →
        riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 → γ ∉ E →
        |u - γ| ≤ Real.pi * δ / Real.log (3 * T₀ / (2 * Real.pi)) →
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
          C_had *
            (((3 / (4 * max 1 lam * Real.log (3 * T₀ / (2 * Real.pi)))) ^ 2 + (u - γ) ^ 2) /
              (α ^ 2 + (u - γ) ^ 2)) *
          ‖riemannZeta (((1 / 2 + 3 / (4 * max 1 lam * Real.log (3 * T₀ / (2 * Real.pi))) : ℝ) : ℂ) +
            (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ) := by
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  set M_lam : ℝ := max 1 lam
  have hM1 : 1 ≤ M_lam := le_max_left 1 lam
  have hMlam : lam ≤ M_lam := le_max_right 1 lam
  have hM_pos : 0 < M_lam := lt_of_lt_of_le one_pos hM1
  set C_had : ℝ := Real.cosh (3 / (8 * M_lam * δ)) ^ 2 * Real.exp (41 + 10 * C_far)
  refine ⟨C_had, by positivity, fun {T₀ α γ u E} hRH hZ hT₀ hα0 hα_le huG hγ1 hγ2 hζγ hγE hnear => ?_⟩
  set Lstar : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  set σ₀ : ℝ := 3 / (4 * M_lam * Lstar)
  set Δ : ℝ := σ₀ - α
  set h_min : ℝ := 2 * Real.pi * δ / Lstar
  have hL := Lstar_bounds hT₀
  have hL_gt4 : 4 < Lstar := hL.1
  have hL_pos : 0 < Lstar := by linarith
  have hh_pos : 0 < h_min := by dsimp only [h_min]; positivity
  have hT₀_4pi : 4 * Real.pi < T₀ := hZ.2.2.1
  have hT₀_2pi : 2 * Real.pi < T₀ := by linarith [Real.pi_pos]
  have hu1 : T₀ ≤ u := huG.1.1
  have hu2 : u ≤ 2 * T₀ := huG.1.2
  have hu_gt12 : 12 < u := by linarith [Real.pi_gt_three]
  have hσ₀_le : σ₀ ≤ 3 / 16 := by
    dsimp only [σ₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hM1, hL_gt4]
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ, σ₀]
    have h1 : 1 / (4 * M_lam * Lstar) < 3 / (4 * M_lam * Lstar) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  have hα_add_Δ : α + Δ = σ₀ := by dsimp only [Δ]; ring
  have hsum : α + Δ ≤ 3 / 2 := by linarith
  have hζα_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half hRH (by simp; linarith) (fun h => by
      have := congrArg Complex.im h; simp at this; linarith)
  have hζσ_ne : riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half hRH (by simp; dsimp only [σ₀]; positivity) (fun h => by
      have := congrArg Complex.im h; simp at this; linarith)
  obtain ⟨hsumm, hst⟩ := hadamard_zeta_ratio_stirling hRH (by linarith) hα0.le hΔ_pos hsum hζα_ne
  obtain ⟨S_good, _, hS_cov, hS_sep, hS_mult⟩ := zero_hardgap_near_zeros_finset hRH hZ
  obtain ⟨hsumm_far, hfar_le⟩ := hfar hT₀_4pi hu1 hu2 hα0.le hΔ_pos
  have hsplit := tsum_split_good_bad_far hRH
    (g := fun x => (1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - x) ^ 2) / (α ^ 2 + (u - x) ^ 2)))
    (fun x => mul_nonneg (by norm_num)
      (Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith))))
    hS_cov hS_mult hsumm hsumm_far
  have hγ_nt : Zeta23.IsNontrivialZero ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) :=
    ⟨hζγ, by simp, by simp; norm_num⟩
  have hγ_S : γ ∈ S_good := by
    have hcov := hS_cov ⟨(1 / 2 : ℂ) + (γ : ℂ) * Complex.I, hγ_nt⟩ (by simp; exact ⟨hγ1, hγ2⟩)
    simp only at hcov
    rcases hcov with h | h
    · simpa using h
    · exfalso; exact hγE (by simpa using h)
  have hS_split : (∑ x ∈ S_good, (1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - x) ^ 2) / (α ^ 2 + (u - x) ^ 2))) =
      (1 / 2 : ℝ) * Real.log ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) +
      ∑ x ∈ S_good.erase γ, (1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - x) ^ 2) / (α ^ 2 + (u - x) ^ 2)) := by
    rw [← Finset.add_sum_erase _ _ hγ_S, hα_add_Δ]
  have hsep' : ∀ x ∈ S_good.erase γ, ∀ y ∈ S_good.erase γ, x < y → h_min ≤ y - x :=
    fun x hx y hy hxy => hS_sep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
  have hdist' : ∀ x ∈ S_good.erase γ, (1 / 2 : ℝ) * h_min ≤ |u - x| := by
    intro x hx
    have hx_ne : x ≠ γ := (Finset.mem_erase.mp hx).1
    have hx_S : x ∈ S_good := Finset.mem_of_mem_erase hx
    have hgap_x : h_min ≤ |x - γ| := by
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact hS_sep x hx_S γ hγ_S hlt
      · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hS_sep γ hγ_S x hx_S hgt
    have htri : |x - γ| ≤ |u - x| + |u - γ| := by
      calc |x - γ| = |(x - u) + (u - γ)| := by ring_nf
        _ ≤ |x - u| + |u - γ| := abs_add_le _ _
        _ = |u - x| + |u - γ| := by rw [abs_sub_comm]
    have hh2 : (1 / 2 : ℝ) * h_min = Real.pi * δ / Lstar := by dsimp only [h_min]; ring
    linarith
  have hnear_bd := separated_finset_hadamard_le hh_pos hα0.le hΔ_pos (by norm_num) le_rfl
    (Or.inl (by norm_num)) hsep' hdist'
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_pow] at hnear_bd
  have heul_cosh : (1 / 2 : ℝ) * Real.log (eulerRatio (α / h_min) ((α + Δ) / h_min) 1) ≤
      Real.log (Real.cosh (3 / (8 * M_lam * δ))) := by
    unfold eulerRatio
    set a : ℝ := α / h_min
    set b : ℝ := (α + Δ) / h_min
    have hpb : Real.pi * b = 3 / (8 * M_lam * δ) := by
      dsimp only [b, h_min]; rw [hα_add_Δ]; dsimp only [σ₀]
      field_simp [Real.pi_pos.ne', hδ0.ne', hM_pos.ne', hL_pos.ne']; ring
    have hca : 1 + Real.sinh (Real.pi * a) ^ 2 = Real.cosh (Real.pi * a) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * a)]
    have hrew : 1 + (Real.sinh (Real.pi * b) ^ 2 - Real.sinh (Real.pi * a) ^ 2) /
          (1 + Real.sinh (Real.pi * a) ^ 2) =
        Real.cosh (Real.pi * b) ^ 2 / Real.cosh (Real.pi * a) ^ 2 := by
      rw [hca]
      have hpos : Real.cosh (Real.pi * a) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
      field_simp [hpos]
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * a), Real.cosh_sq_sub_sinh_sq (Real.pi * b)]
    rw [hrew]
    have hge1 : (1 : ℝ) ≤ Real.cosh (Real.pi * a) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * a), sq_nonneg (Real.sinh (Real.pi * a))]
    have hdiv_le : Real.cosh (Real.pi * b) ^ 2 / Real.cosh (Real.pi * a) ^ 2 ≤ Real.cosh (Real.pi * b) ^ 2 :=
      div_le_self (sq_nonneg _) hge1
    have hlog := Real.log_le_log (div_pos (sq_pos_of_pos (Real.cosh_pos _)) (sq_pos_of_pos (Real.cosh_pos _))) hdiv_le
    rw [Real.log_pow] at hlog
    have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast2, hpb] at hlog
    rw [hpb]; linarith only [hlog]
  -- Bad zero sum bounded by `3 / 8` via `hl_hadamard_kernel_sum_le_LT`!
  have hbad_bd : (∑ x ∈ E, (zeroMultAt x : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - x) ^ 2) / (α ^ 2 + (u - x) ^ 2)))) ≤ 1 / 2 := by
    have h1 := hl_hadamard_kernel_sum_le_LT E zeroMultAt (zero_hardgap_bad_mult_ge_one hZ)
      hT₀_2pi hlam huG.2 hα0.le hΔ_pos
    have hLT_le : L_T T₀ ≤ Lstar := by
      unfold L_T
      exact Real.log_le_log (div_pos (by linarith [Real.pi_pos]) (by positivity))
        (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity))
    have hΔ_le : Δ ≤ 3 / (4 * M_lam * Lstar) := by dsimp only [Δ, σ₀]; linarith
    have hprod : (lam / 2) * Δ * L_T T₀ ≤ 3 / 8 := by
      calc (lam / 2) * Δ * L_T T₀
          ≤ (M_lam / 2) * (3 / (4 * M_lam * Lstar)) * Lstar := by
            have h1' : (lam / 2) * Δ ≤ (M_lam / 2) * (3 / (4 * M_lam * Lstar)) :=
              mul_le_mul (by linarith) hΔ_le hΔ_pos.le (by positivity)
            exact mul_le_mul h1' hLT_le (L_T_pos hT₀_2pi).le (by positivity)
        _ = 3 / 8 := by field_simp [hM_pos.ne', hL_pos.ne']; ring
    linarith
  have hst_hi := (abs_le.mp hst).2
  have hlog_u_nn : 0 ≤ (Δ / 2) * Real.log (u / (2 * Real.pi)) :=
    mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four])))
  have herr_st : 13 * Δ / u ^ 2 ≤ 20 := by
    have : 13 * Δ / u ^ 2 ≤ 13 * (3 / 2) / 1 :=
      div_le_div₀ (by positivity) (by linarith) one_pos (by nlinarith [hu_gt12])
    linarith
  have herr_far : C_far * (Δ * (2 * α + Δ)) * (Real.log T₀ / T₀) ≤ 5 * C_far := by
    have hT_pos : 0 < T₀ := by linarith [hT₀_4pi, Real.pi_pos]
    have hlogT_le : Real.log T₀ / T₀ ≤ 1 := by
      rw [div_le_one hT_pos]; linarith [Real.log_le_sub_one_of_pos hT_pos]
    have hprod : Δ * (2 * α + Δ) ≤ 5 := by nlinarith
    calc C_far * (Δ * (2 * α + Δ)) * (Real.log T₀ / T₀)
        ≤ C_far * (Δ * (2 * α + Δ)) * 1 := mul_le_mul_of_nonneg_left hlogT_le (by positivity)
      _ = C_far * (Δ * (2 * α + Δ)) := mul_one _
      _ ≤ C_far * 5 := mul_le_mul_of_nonneg_left hprod hC_far.le
      _ = 5 * C_far := mul_comm _ _
  have hlog_tot : Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) ≤
      (1 / 2 : ℝ) * Real.log ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) +
        Real.log (Real.cosh (3 / (8 * M_lam * δ))) + (20.5 : ℝ) + 5 * C_far := by
    rw [show (1 / 2 + α + Δ : ℝ) = 1 / 2 + σ₀ by linarith] at hst_hi
    linarith only [hst_hi, hsplit, hS_split, hnear_bd, heul_cosh, hbad_bd, hfar_le, hlog_u_nn, herr_st, herr_far]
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
      Real.log (Real.cosh (3 / (8 * M_lam * δ))) + (20.5 : ℝ) + 5 * C_far)) =
      C_had * ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) := by
    have harg : 2 * ((1 / 2 : ℝ) * Real.log ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) +
        Real.log (Real.cosh (3 / (8 * M_lam * δ))) + (20.5 : ℝ) + 5 * C_far) =
        Real.log ((σ₀ ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)) +
        Real.log (Real.cosh (3 / (8 * M_lam * δ)) ^ (2 : ℕ)) + (41 + 10 * C_far) := by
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

set_option maxHeartbeats 500000 in
/-- **Zero-Hard-Gap Pointwise Shifted Littlewood Bound on `G_bulk E T₀ lam`:**
For `u ∈ G_bulk E T₀ lam` and `σ₀ := 3 / (4 * max 1 lam * L_*)`:
`‖ζ(1/2 + σ₀ + i u)‖⁻² ≤ C_bdy(δ, lam) * √T₀`. -/
theorem zero_hardgap_pointwise_shifted_littlewood_bound {δ lam : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) :
    ∃ C_bdy : ℝ, 0 < C_bdy ∧
      ∀ {T₀ u : ℝ} {E : Finset ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
        RiemannHypothesis → ZeroHardGapSplit δ T₀ E →
        u ∈ G_bulk E T₀ lam →
        ‖riemannZeta (((1 / 2 + 3 / (4 * max 1 lam * Real.log (3 * T₀ / (2 * Real.pi))) : ℝ) : ℂ) +
          (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤ C_bdy * Real.sqrt T₀ := by
  set M_lam : ℝ := max 1 lam
  have hM1 : 1 ≤ M_lam := le_max_left 1 lam
  have hM_pos : 0 < M_lam := lt_of_lt_of_le one_pos hM1
  set c_sh : ℝ := 3 / (4 * M_lam)
  have hc_pos : 0 < c_sh := by positivity
  obtain ⟨C_bfh, hC_bfh, hbfh⟩ := bfh_lemma21 HardGapBarrier1.lambda_unit_pos
  obtain ⟨C_sh, hC_sh, hsh⟩ := zero_hardgap_vertical_shift_shifted hδ0 hδ_half
  have h1m_lu : 0 < 1 - Real.exp (-lambda_unit) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos]))
  have h1m_c : 0 < 1 - Real.exp (-(c_sh / δ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hc_pos hδ0)))
  set C_sl : ℝ := max 1 ((κ δ + lam / 2) * lambda_unit + Real.log (1 / (1 - Real.exp (-lambda_unit))))
  set C_maj : ℝ := Real.log (1 / (1 - Real.exp (-(c_sh / δ)))) + C_sh + C_bfh
  have hCsl1 : 1 ≤ C_sl := le_max_left _ _
  have hlogc_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-(c_sh / δ)))) :=
    Real.log_nonneg ((one_le_div h1m_c).mpr (by linarith [Real.exp_pos (-(c_sh / δ))]))
  have hCmaj_nn : 0 ≤ C_maj := by linarith
  set K : ℝ := 23 + C_sl / 2 + C_maj + 1
  set T_thr : ℝ := Real.exp (Real.exp (4 * K))
  set C_comp : ℝ := Real.exp (2 * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj))
  refine ⟨max 1 C_comp, by positivity, fun {T₀ u E} hT₀ hRH hZ huG => ?_⟩
  set Lstar : ℝ := Real.log (3 * T₀ / (2 * Real.pi))
  set σ₀ : ℝ := 3 / (4 * M_lam * Lstar)
  have hL := Lstar_bounds hT₀
  have hL_pos : 0 < Lstar := by linarith [hL.1]
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := by linarith
  have hT_pos : 0 < T₀ := by linarith [Real.exp_pos (Real.exp 2)]
  have hlogT_pos : 0 < Real.log T₀ := lt_trans hL_pos hL.2.2.1
  have hu1 : T₀ ≤ u := huG.1.1
  have hu2 : u ≤ 2 * T₀ := huG.1.2
  have hσ_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ_lo : c_sh / Real.log T₀ ≤ σ₀ := by
    have h1 : c_sh / Lstar = σ₀ := by dsimp only [c_sh, σ₀]; field_simp [hM_pos.ne', hL_pos.ne']
    rw [← h1]
    exact div_le_div_of_nonneg_left hc_pos.le hL_pos hL.2.2.1.le
  have hσ_le : σ₀ ≤ 3 / 16 := by
    dsimp only [σ₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hM1, hL.1]
  have hζ_ne : riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half_RH hRH hσ_pos (by linarith [hZ.2.2.1, Real.pi_pos])
  have hnorm_pos : 0 < ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζ_ne
  have hrew : ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ) =
      Real.exp (2 * Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹)) := by
    rw [Real.rpow_def_of_pos hnorm_pos, Real.log_inv]; congr 1; ring
  have hpt_x : ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → σ₀ + lambda_unit / Real.log x ≤ 3 / 2 →
      Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ≤
        -ccPrimeSum x (σ₀ * Real.log x + lambda_unit) u + C_sl * (Real.log T₀ / Real.log x) + C_maj := by
    intro x hx2 hxT hβ32
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hΔ : 0 < lambda_unit / Real.log x := div_pos HardGapBarrier1.lambda_unit_pos hlogx
    have hβ_pos : 0 < σ₀ + lambda_unit / Real.log x := by linarith
    have hu_ge12 : 12 ≤ u := by linarith [hu1, hZ.2.2.1, Real.pi_gt_three]
    have hβL_eq : (σ₀ + lambda_unit / Real.log x) * Real.log x = σ₀ * Real.log x + lambda_unit := by
      field_simp [hlogx.ne']
    have hβL_ge : lambda_unit ≤ (σ₀ + lambda_unit / Real.log x) * Real.log x := by
      rw [hβL_eq]; linarith [mul_nonneg hσ_pos.le hlogx.le]
    have hshift := hsh hRH hZ hlam huG hc_pos hσ_lo hΔ hβ32
    have hbfh_u := hbfh hRH hu_ge12 hx2 (hxT.trans hu1) hβ_pos hβ32 hβL_ge
    have hζβ_ne : riemannZeta (((1 / 2 + (σ₀ + lambda_unit / Real.log x) : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_re_gt_half_RH hRH hβ_pos (by linarith)
    have hnormβ : 0 < ‖riemannZeta (((1 / 2 + (σ₀ + lambda_unit / Real.log x) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr hζβ_ne
    have hlog_split : Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) =
        Real.log (‖riemannZeta (((1 / 2 + σ₀ + lambda_unit / Real.log x : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) +
        Real.log (‖riemannZeta (((1 / 2 + (σ₀ + lambda_unit / Real.log x) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) := by
      have hadd : (1 / 2 + σ₀ + lambda_unit / Real.log x : ℝ) = 1 / 2 + (σ₀ + lambda_unit / Real.log x) := by ring
      rw [hadd, Real.log_div hnormβ.ne' hnorm_pos.ne', Real.log_inv, Real.log_inv]; ring
    have h1mβ_pos : 0 < 1 - Real.exp (-((σ₀ + lambda_unit / Real.log x) * Real.log x)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos]))
    have h1mβ_le : 1 - Real.exp (-lambda_unit) ≤ 1 - Real.exp (-((σ₀ + lambda_unit / Real.log x) * Real.log x)) := by
      linarith [Real.exp_le_exp.mpr (show -((σ₀ + lambda_unit / Real.log x) * Real.log x) ≤ -lambda_unit by linarith)]
    have hlog_mono : Real.log (1 / (1 - Real.exp (-((σ₀ + lambda_unit / Real.log x) * Real.log x)))) ≤
        Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
      Real.log_le_log (one_div_pos.mpr h1mβ_pos) (one_div_le_one_div_of_le h1m_lu h1mβ_le)
    have hlogu_nn : 0 ≤ Real.log (u / (2 * Real.pi)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [hu1, hZ.2.2.1, Real.pi_pos]))
    have hlogu_le : Real.log (u / (2 * Real.pi)) ≤ Real.log T₀ :=
      log_t_div_two_pi_le_log hT_ee2 hu1 hu2
    have hslope_le : ((κ δ + lam / 2) * lambda_unit + Real.log (1 / (1 - Real.exp (-lambda_unit)))) *
        (Real.log (u / (2 * Real.pi)) / Real.log x) ≤ C_sl * (Real.log T₀ / Real.log x) :=
      mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right hlogu_le hlogx.le)
        (div_nonneg hlogu_nn hlogx.le) (by linarith)
    rw [hβL_eq] at hbfh_u
    have hmul : (Real.log (u / (2 * Real.pi)) / Real.log x) *
        Real.log (1 / (1 - Real.exp (-(σ₀ * Real.log x + lambda_unit)))) ≤
        (Real.log (u / (2 * Real.pi)) / Real.log x) * Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
      mul_le_mul_of_nonneg_left (by rwa [hβL_eq] at hlog_mono) (div_nonneg hlogu_nn hlogx.le)
    have hsh_rew : (κ δ + lam / 2) * (lambda_unit / Real.log x) * Real.log (u / (2 * Real.pi)) =
        (κ δ + lam / 2) * lambda_unit * (Real.log (u / (2 * Real.pi)) / Real.log x) := by ring
    dsimp only [C_maj]
    linarith [hlog_split, hshift, hbfh_u, hmul, hsh_rew, hslope_le]
  have hlam_lt1 : lambda_unit < 1 := by
    unfold lambda_unit
    have hφ : Real.goldenRatio < Real.exp (1 / 2) := by
      have h5 : Real.sqrt 5 < 2.24 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have he : (1.64 : ℝ) < Real.exp (1 / 2) := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
      linarith
    have hlogφ : Real.log Real.goldenRatio < 1 / 2 :=
      (Real.log_lt_log Real.goldenRatio_pos hφ).trans_eq (Real.log_exp _)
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
        rw [← Real.log_exp (Real.exp 2)]; exact (Real.log_lt_log (Real.exp_pos _) hT_ee2).le)
    have hx2 : 2 ≤ x := by dsimp only [x]; nlinarith
    have hxT : x ≤ T₀ := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Real.sqrt T₀ / 2)
      rw [Real.log_div (Real.sqrt_pos.mpr hT_pos).ne' (by norm_num), Real.log_sqrt hT_pos.le] at h1
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hsq : Real.log T₀ ≤ Real.sqrt T₀ := by linarith
      dsimp only [x]
      calc (Real.log T₀) ^ 2 ≤ (Real.sqrt T₀) ^ 2 := pow_le_pow_left₀ hlogT_pos.le hsq 2
        _ = T₀ := Real.sq_sqrt hT_pos.le
    have hlogx : Real.log x = 2 * Real.log (Real.log T₀) := by
      dsimp only [x]; rw [Real.log_pow]; push_cast; ring
    have hβ32 : σ₀ + lambda_unit / Real.log x ≤ 3 / 2 := by
      have hdiv : lambda_unit / Real.log x ≤ 3 / 4 := by
        rw [hlogx, div_le_iff₀ (by linarith)]; linarith
      linarith
    have h1 := hpt_x x hx2 hxT hβ32
    have hcc : -ccPrimeSum x (σ₀ * Real.log x + lambda_unit) u ≤ 23 * Real.log T₀ / Real.log (Real.log T₀) := by
      have hlam_ge : lambda_unit ≤ σ₀ * Real.log x + lambda_unit :=
        le_add_of_nonneg_left (mul_nonneg hσ_pos.le (by rw [hlogx]; positivity))
      have hab := (abs_le.mp (abs_ccPrimeSum_le hx2 hlam_ge u)).1
      have hsq : Real.sqrt x = Real.log T₀ := Real.sqrt_sq hlogT_pos.le
      rw [hsq] at hab
      have hrew2 : 46 * Real.log T₀ / Real.log x = 23 * Real.log T₀ / Real.log (Real.log T₀) := by
        rw [hlogx]; ring
      linarith
    have hlog_bd : Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ≤
        Real.log T₀ / 4 := by
      have hcm_le : C_maj ≤ C_maj * (Real.log T₀ / Real.log (Real.log T₀)) :=
        le_mul_of_one_le_right hCmaj_nn ((one_le_div hll_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hlogT_pos]))
      have hdiv_K : K / Real.log (Real.log T₀) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hll_pos (by norm_num)]; linarith
      have htot : (23 + C_sl / 2 + C_maj) * (Real.log T₀ / Real.log (Real.log T₀)) ≤ Real.log T₀ / 4 := by
        have hK_le : 23 + C_sl / 2 + C_maj ≤ K := by dsimp only [K]; linarith
        calc (23 + C_sl / 2 + C_maj) * (Real.log T₀ / Real.log (Real.log T₀))
            ≤ K * (Real.log T₀ / Real.log (Real.log T₀)) := mul_le_mul_of_nonneg_right hK_le (by positivity)
          _ = (K / Real.log (Real.log T₀)) * Real.log T₀ := by ring
          _ ≤ (1 / 4) * Real.log T₀ := mul_le_mul_of_nonneg_right hdiv_K hlogT_pos.le
          _ = Real.log T₀ / 4 := by ring
      have hsl_eq : C_sl * (Real.log T₀ / Real.log x) = (C_sl / 2) * (Real.log T₀ / Real.log (Real.log T₀)) := by
        rw [hlogx]; ring
      have h23 : 23 * Real.log T₀ / Real.log (Real.log T₀) = 23 * (Real.log T₀ / Real.log (Real.log T₀)) := by ring
      linarith [h1, hcc, h23, hsl_eq, hcm_le, htot]
    have hexp_sqrt : Real.exp (2 * (Real.log T₀ / 4)) = Real.sqrt T₀ := by
      rw [show 2 * (Real.log T₀ / 4) = Real.log (Real.sqrt T₀) by rw [Real.log_sqrt hT_pos.le]; ring,
          Real.exp_log (Real.sqrt_pos.mpr hT_pos)]
    calc Real.exp (2 * Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹))
        ≤ Real.exp (2 * (Real.log T₀ / 4)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 * Real.sqrt T₀ := by rw [hexp_sqrt, one_mul]
      _ ≤ max 1 C_comp * Real.sqrt T₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · push Not at hbig
    have h4T : (4 : ℝ) ≤ T₀ := (exp_exp_two_gt_four.trans hT_ee2).le
    have hβ4 : σ₀ + lambda_unit / Real.log 4 ≤ 3 / 2 := by
      linarith [lambda_unit_div_log_four_le_one]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h1 := hpt_x 4 (by norm_num) h4T hβ4
    have hcc : -ccPrimeSum 4 (σ₀ * Real.log 4 + lambda_unit) u ≤ 92 / Real.log 4 := by
      have hlam_ge : lambda_unit ≤ σ₀ * Real.log 4 + lambda_unit :=
        le_add_of_nonneg_left (mul_nonneg hσ_pos.le hlog4_pos.le)
      have hab := (abs_le.mp (abs_ccPrimeSum_le (x := 4) (by norm_num) hlam_ge u)).1
      have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4] at hab; linarith
    have hlog_le : Real.log T₀ ≤ Real.log T_thr := (Real.log_lt_log hT_pos hbig).le
    have hcomb : Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ≤
        92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj := by
      have hsl : C_sl * (Real.log T₀ / Real.log 4) ≤ C_sl * (Real.log T_thr / Real.log 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hlog4_pos.le) (by linarith)
      linarith [h1, hcc, hsl]
    have hsqrt_ge1 : 1 ≤ Real.sqrt T₀ := by rw [Real.le_sqrt (by norm_num) hT_pos.le]; linarith
    calc Real.exp (2 * Real.log (‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹))
        ≤ C_comp := Real.exp_le_exp.mpr (by linarith)
      _ ≤ max 1 C_comp := le_max_right _ _
      _ ≤ max 1 C_comp * Real.sqrt T₀ := le_mul_of_one_le_right (by positivity) hsqrt_ge1

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `zero_hardgap_hadamard_euler_near_zero_ratio` and
`zero_hardgap_pointwise_shifted_littlewood_bound` instantiate cleanly at `δ = 1/4, lam = 1/2`. -/
example :
    (∃ C_had : ℝ, 0 < C_had ∧
      ∀ {T₀ α γ u : ℝ} {E : Finset ℝ},
        RiemannHypothesis → ZeroHardGapSplit (1 / 4) T₀ E →
        Real.exp (Real.exp 2) + 1 ≤ T₀ →
        0 < α → α ≤ 1 / (4 * max 1 (1 / 2) * Real.log (3 * T₀ / (2 * Real.pi))) →
        u ∈ G_bulk E T₀ (1 / 2) →
        T₀ / 2 ≤ γ → γ ≤ 3 * T₀ →
        riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 → γ ∉ E →
        |u - γ| ≤ Real.pi * (1 / 4) / Real.log (3 * T₀ / (2 * Real.pi)) →
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤
          C_had *
            (((3 / (4 * max 1 (1 / 2) * Real.log (3 * T₀ / (2 * Real.pi)))) ^ 2 + (u - γ) ^ 2) /
              (α ^ 2 + (u - γ) ^ 2)) *
          ‖riemannZeta (((1 / 2 + 3 / (4 * max 1 (1 / 2) * Real.log (3 * T₀ / (2 * Real.pi))) : ℝ) : ℂ) +
            (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ∧
    (∃ C_bdy : ℝ, 0 < C_bdy ∧
      ∀ {T₀ u : ℝ} {E : Finset ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
        RiemannHypothesis → ZeroHardGapSplit (1 / 4) T₀ E →
        u ∈ G_bulk E T₀ (1 / 2) →
        ‖riemannZeta (((1 / 2 + 3 / (4 * max 1 (1 / 2) * Real.log (3 * T₀ / (2 * Real.pi))) : ℝ) : ℂ) +
          (u : ℂ) * Complex.I)‖ ^ (-2 : ℝ) ≤ C_bdy * Real.sqrt T₀) :=
  ⟨zero_hardgap_hadamard_euler_near_zero_ratio (by norm_num) (by norm_num) (by norm_num),
   zero_hardgap_pointwise_shifted_littlewood_bound (by norm_num) (by norm_num) (by norm_num)⟩

end BallotBessel.ShellBase
