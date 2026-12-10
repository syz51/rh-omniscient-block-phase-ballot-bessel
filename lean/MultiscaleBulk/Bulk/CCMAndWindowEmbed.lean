/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.CCMShortInterval
import MultiscaleBulk.Bulk.WindowShellBounds
import MultiscaleBulk.BulkCore.CoreInequalities

/-!
# Paper B2-5 Multi-Scale Bulk — Shrinking-Window Embedding `B_W ⊆ B_L` & Exact Two-Tail Split

Pure-Mathlib formalization of `companion-result` Theorem 2(2) and Theorem 3 (`CCMAndWindowEmbed`):
1. `B_W_subset_B_L`: under RH, for any `M₀ ≥ 1` and `C_H > 0`, there exist `T_W ≥ 1000` and
   `C₁' > 0` (independent of `T`, `C₀`, `ρ₀`, `b`) such that every zero in `zerosFinset T`
   lying in the shrinking local-`BLD` window bulk `B_W(M₀, C₀, C_H / L_2 T)` lies in `B_L(C₀, C₁')`.
   Combines `CCMShortInterval.rh_ccm_short_interval_upper`, `ShiftKernelIBP.{stieltjes_ibp_right,
   stieltjes_ibp_left}`, `WindowShellBounds.{near_window_sum_le, medium_shell_sum_le}`,
   `T2A_FarZeros.far_zeros_log_sum_le`, and `MultiscaleBulk.BulkCore.stieltjes_window_excess_bound`.
2. `J_neg_B_W_le_J_neg_B_L`: monotone negative-moment embedding `J_{-k}(B_W) ≤ J_{-k}(B_L)`.
3. `exact_two_tail_split_J_neg_eq`, `exact_two_tail_split_J_neg`, and `exact_two_tail_split_M_hor_eq`:
   exact partition of `J_{-k}(T)` and `M_{-k}^{hor}(T; δ)` on `zerosFinset T` into `B_L(C₀, C₁)`
   plus `tail1_loc(C₀)` and `tail2_shift(C₀, C₁)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Set
open HardGapBarrier1.HadamardBFH

namespace MultiscaleBulk.Bulk

noncomputable section

/-! ## 1. Shrinking-Window Stieltjes IBP Embedding `B_W(M₀, C₀, C_H / L_2) ⊆ B_L(C₀, C₁')` -/

/-- Elementary linear-plus-log bound: for `0 < ε ≤ 1` and `0 ≤ b`, `log (1 + b) ≤ ε * b + log (1 / ε)`. -/
private lemma log_one_add_le_linear {ε b : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b) :
    Real.log (1 + b) ≤ ε * b + Real.log (1 / ε) := by
  have h1 : ε * (1 + b) ≤ Real.exp (ε * b) := by
    have h2 : 1 + ε * b ≤ Real.exp (ε * b) := by linarith [Real.add_one_le_exp (ε * b)]
    nlinarith
  have hlog := Real.log_le_log (mul_pos hε0 (by linarith)) h1
  rw [Real.log_mul hε0.ne' (by linarith), Real.log_exp] at hlog
  rw [one_div, Real.log_inv]
  linarith

/-- Pure algebraic combination of the four shell estimates with `MultiscaleBulk.BulkCore.stieltjes_window_excess_bound`. -/
private lemma b_w_stieltjes_combine {T M₀ C_H C_CCM c_near R M_max b : ℝ}
    (hCH : 0 < C_H) (hR_pos : 0 < R) (hM_max_nn : 0 ≤ M_max) (hc_near_nn : 0 ≤ c_near)
    (hbmax_ge1 : 1 ≤ b_max T) (hb1 : 1 ≤ b) (hbm : b ≤ b_max T)
    (hR_eq : R = C_H * b_max T) (hM_eq : M_max = 2 * Real.pi * C_CCM * b_max T)
    {ρ₀ : ℂ}
    (hH_le : H_shift T b ρ₀ ≤
      ((M₀ + 3 / (2 * Real.pi)) - 1) * Real.pi * b + c_near +
        (2 + b) * b / R + 2 * M_max * ((2 * b + b ^ 2) / (1 + R ^ 2))) :
    H_shift T b ρ₀ / b ≤
      (M₀ - 1) * Real.pi + 3 / 2 + c_near + 3 / C_H +
        12 * Real.pi * C_CCM / C_H ^ 2 := by
  have hstielt := MultiscaleBulk.BulkCore.stieltjes_window_excess_bound
    hc_near_nn hR_pos hM_max_nn hb1 hbm hH_le
  have hbmax_ne : b_max T ≠ 0 := (by linarith only [hbmax_ge1] : 0 < b_max T).ne'
  have hterm1 : (2 + b_max T) / R ≤ 3 / C_H := by
    rw [hR_eq]
    calc (2 + b_max T) / (C_H * b_max T)
        ≤ (3 * b_max T) / (C_H * b_max T) :=
          div_le_div_of_nonneg_right (by linarith only [hbmax_ge1]) (by positivity)
      _ = 3 / C_H := by field_simp [hCH.ne', hbmax_ne]
  have hterm2 : 2 * M_max * ((2 + b_max T) / (1 + R ^ 2)) ≤ 12 * Real.pi * C_CCM / C_H ^ 2 := by
    have h1 : (2 + b_max T) / (1 + R ^ 2) ≤ (3 * b_max T) / R ^ 2 := by
      calc (2 + b_max T) / (1 + R ^ 2) ≤ (2 + b_max T) / R ^ 2 :=
            div_le_div_of_nonneg_left (by linarith only [hbmax_ge1]) (by positivity) (by linarith only [])
        _ ≤ (3 * b_max T) / R ^ 2 :=
            div_le_div_of_nonneg_right (by linarith only [hbmax_ge1]) (by positivity)
    calc 2 * M_max * ((2 + b_max T) / (1 + R ^ 2))
        ≤ 2 * M_max * ((3 * b_max T) / R ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hM_max_nn)
      _ = 12 * Real.pi * C_CCM / C_H ^ 2 := by
          rw [hM_eq, hR_eq]; field_simp [hCH.ne', hbmax_ne]; ring
  have hpi_simp : ((M₀ + 3 / (2 * Real.pi)) - 1) * Real.pi = (M₀ - 1) * Real.pi + 3 / 2 := by
    field_simp [Real.pi_pos.ne']; ring
  linarith only [hstielt, hterm1, hterm2, hpi_simp]

/-- **Headline Embedding Theorem (`companion-result` Thm. 2(2), pure Mathlib):**
Under `RiemannHypothesis`, for any `M₀ ≥ 1` and `C_H > 0`, there exist `T_W ≥ 1000` and `C₁' > 0`
(depending only on `M₀, C_H`) such that for all `T ≥ T_W`, `C₀ : ℝ`, and `ρ₀ ∈ zerosFinset T`,
`ρ₀ ∈ B_W T M₀ C₀ (C_H / L_2 T) → ρ₀ ∈ B_L T C₀ C₁'`. -/
theorem B_W_subset_B_L {M₀ C_H : ℝ} (hM₀ : 1 ≤ M₀) (hCH : 0 < C_H) :
    ∃ T_W C₁' : ℝ, 1000 ≤ T_W ∧ 0 < C₁' ∧
      ∀ (_hRH : RiemannHypothesis) {T C₀ : ℝ},
        T_W ≤ T →
        ∀ ρ₀ ∈ zerosFinset T,
          ρ₀ ∈ B_W T M₀ C₀ (C_H / L_2 T) → ρ₀ ∈ B_L T C₀ C₁' := by
  obtain ⟨T₀, C_CCM, hT₀, hC_CCM, hccm⟩ := rh_ccm_short_interval_upper
  obtain ⟨C_med, hC_med, hmed⟩ := medium_shell_sum_le
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  set K₂ : ℝ := max (2 * C_H) (max (2 * C_med) 6)
  set K_LT : ℝ := max ((16 * Real.pi / C_H) ^ 2) ((8 * Real.pi) ^ 2)
  set T_W : ℝ := max T₀ (max (24 * Real.pi * C_far)
    (max (Real.exp (Real.exp K₂)) (2 * Real.pi * Real.exp K_LT)))
  set c_near : ℝ := 4 * M₀ * Real.log (8 * M₀)
  set C₁' : ℝ := (M₀ - 1) * Real.pi + 3 / 2 + c_near + 3 / C_H + 12 * Real.pi * C_CCM / C_H ^ 2
  have hc_near_nn : 0 ≤ c_near :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hC₁'_pos : 0 < C₁' := by
    dsimp only [C₁']
    have h1 : 0 ≤ (M₀ - 1) * Real.pi := mul_nonneg (by linarith) Real.pi_pos.le
    have h2 : 0 < 3 / C_H := by positivity
    have h3 : 0 < 12 * Real.pi * C_CCM / C_H ^ 2 := by positivity
    linarith
  refine ⟨T_W, C₁', le_trans hT₀ (le_max_left _ _), hC₁'_pos, fun hRH {T C₀} hT ρ₀ hρ₀ hBW => ?_⟩
  refine ⟨hBW.1, fun b hb1 hbm => ?_⟩
  have hT₀_le : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT1000 : 1000 ≤ T := le_trans hT₀ hT₀_le
  have hT_far : 24 * Real.pi * C_far ≤ T :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT_K₂ : Real.exp (Real.exp K₂) ≤ T :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hT
  have hT_KLT : 2 * Real.pi * Real.exp K_LT ≤ T :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hT
  have hL2_ge : K₂ ≤ L_2 T := by
    unfold L_2
    have h1 : Real.exp K₂ ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp K₂)]; exact Real.log_le_log (Real.exp_pos _) hT_K₂
    rw [← Real.log_exp K₂]; exact Real.log_le_log (Real.exp_pos _) h1
  have hL2_2CH : 2 * C_H ≤ L_2 T := le_trans (le_max_left _ _) hL2_ge
  have hL2_2med : 2 * C_med ≤ L_2 T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_ge
  have hL2_6 : 6 ≤ L_2 T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2_ge
  have hL2_pos : 0 < L_2 T := by linarith
  have hLT_ge : K_LT ≤ L_T T := by
    unfold L_T
    have hdiv : Real.exp K_LT ≤ T / (2 * Real.pi) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [← Real.log_exp K_LT]; exact Real.log_le_log (Real.exp_pos _) hdiv
  have hLT_pos : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hLT5 : 5 ≤ L_T T := five_le_L_T hT1000
  have hL2_le_sqrt : L_2 T ≤ 4 * Real.sqrt (L_T T) := by
    have hlogT_le : Real.log T ≤ 2 * L_T T := by linarith [half_log_le_L_T (by linarith : 100 ≤ T)]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hL2_le : L_2 T ≤ Real.log (L_T T) + 1 := by
      unfold L_2
      have h1 : Real.log (Real.log T) ≤ Real.log (2 * L_T T) :=
        Real.log_le_log (Real.log_pos (by linarith)) hlogT_le
      rw [Real.log_mul (by norm_num) hLT_pos.ne'] at h1; linarith
    have hlog_sq : Real.log (L_T T) ≤ 2 * Real.sqrt (L_T T) - 2 := by
      have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hLT_pos)
      rw [Real.log_sqrt hLT_pos.le] at hs; linarith
    linarith [Real.sqrt_nonneg (L_T T)]
  have hsqrt_CH : 16 * Real.pi / C_H ≤ Real.sqrt (L_T T) := by
    have h1 : (16 * Real.pi / C_H) ^ 2 ≤ L_T T := le_trans (le_max_left _ _) hLT_ge
    rw [Real.le_sqrt (by positivity) hLT_pos.le]; exact h1
  have hsqrt_8pi : 8 * Real.pi ≤ Real.sqrt (L_T T) := by
    have h1 : (8 * Real.pi) ^ 2 ≤ L_T T := le_trans (le_max_right _ _) hLT_ge
    rw [Real.le_sqrt (by positivity) hLT_pos.le]; exact h1
  set α : ℝ := alpha0 T
  set H : ℝ := C_H / L_2 T
  set R : ℝ := H / α
  set U : ℝ := 1 / α
  set γ₀ : ℝ := ρ₀.im
  have hα_pos : 0 < α := alpha0_pos (by linarith [Real.pi_lt_four])
  have hH_le_half : H ≤ 1 / 2 := by
    dsimp only [H]; rw [div_le_iff₀ hL2_pos]; linarith
  have h2α_le_H : 2 * α ≤ H := by
    dsimp only [α, H]; unfold alpha0
    rw [show 2 * (2 * Real.pi / L_T T) = 4 * Real.pi / L_T T by ring,
        div_le_div_iff₀ hLT_pos hL2_pos]
    have h1 : 4 * Real.pi * L_2 T ≤ 16 * Real.pi * Real.sqrt (L_T T) := by nlinarith [Real.pi_pos]
    have h2 : 16 * Real.pi ≤ C_H * Real.sqrt (L_T T) := by
      have := (div_le_iff₀ hCH).mp hsqrt_CH; linarith
    have hsq : Real.sqrt (L_T T) * Real.sqrt (L_T T) = L_T T := Real.mul_self_sqrt hLT_pos.le
    nlinarith [Real.sqrt_nonneg (L_T T)]
  have hR_ge2 : 2 ≤ R := (le_div_iff₀ hα_pos).mpr (by linarith)
  have hR_pos : 0 < R := by linarith
  have hRU : R ≤ U := div_le_div_of_nonneg_right (by linarith) hα_pos.le
  have hR_eq : R = C_H * b_max T := by
    dsimp only [R, H, α]; unfold alpha0 b_max
    field_simp [hL2_pos.ne', hLT_pos.ne', Real.pi_pos.ne']
  have hbmax_ge1 : 1 ≤ b_max T := by
    unfold b_max; rw [one_le_div (by positivity)]
    have hsq : Real.sqrt (L_T T) * Real.sqrt (L_T T) = L_T T := Real.mul_self_sqrt hLT_pos.le
    nlinarith [Real.pi_pos, Real.sqrt_nonneg (L_T T)]
  obtain ⟨_, hγ1, hγ2⟩ := mem_zerosFinset_iff.mp hρ₀
  -- Decompose `H_shift T b ρ₀` into far zeros (`γ ∉ [T/2, 3T]`) + interior zeros (`γ ∈ [T/2, 3T]`)
  have hH_unf := H_shift_eq_unfolded (T := T) (by linarith [Real.pi_lt_four]) b ρ₀
  have hkern_eq : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * shiftKernel b (unfoldedGap T γ₀ (ρ : ℂ).im) =
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * shiftKernel b (((ρ : ℂ).im - γ₀) / α) := fun ρ => by
    rw [unfoldedGap_eq_div_alpha0 (by linarith [Real.pi_lt_four]),
        show (γ₀ - (ρ : ℂ).im) / α = -(((ρ : ℂ).im - γ₀) / α) by ring, shiftKernel_even]
  -- Shell 4: far zeros `γ ∉ [T/2, 3T]` via `far_zeros_log_sum_le`
  obtain ⟨hs_far_raw, hfar_bd_raw⟩ := hfar (T₀ := T) (t := γ₀) (α := α) (δ := b * α)
    (by linarith [Real.pi_lt_four]) hγ1.le hγ2 hα_pos.le (by positivity)
  have hfar_term_eq : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (if (ρ : ℂ).im ∈ Set.Icc (T / 2) (3 * T) then (0 : ℝ)
       else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
         ((1 / 2 : ℝ) * Real.log (((α + b * α) ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2) /
           (α ^ 2 + (γ₀ - (ρ : ℂ).im) ^ 2)))) =
      (if (ρ : ℂ).im ∈ Set.Icc (T / 2) (3 * T) then (0 : ℝ)
       else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * shiftKernel b (((ρ : ℂ).im - γ₀) / α)) := fun ρ => by
    split_ifs with hmem
    · rfl
    · congr 1; unfold shiftKernel; congr 2
      have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα_pos.ne'
      field_simp [hα_pos.ne', hα2]; ring
  let g_far : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T / 2) (3 * T) then (0 : ℝ)
    else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * shiftKernel b (((ρ : ℂ).im - γ₀) / α)
  let g_in : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ).im ∈ Set.Icc (T / 2) (3 * T) then
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * shiftKernel b (((ρ : ℂ).im - γ₀) / α)
    else 0
  have hs_far : Summable g_far := hs_far_raw.congr hfar_term_eq
  have hfar_le : ∑' ρ, g_far ρ ≤ (1 / 2) * b := by
    have h1 : ∑' ρ, g_far ρ ≤ C_far * (b * α * (2 * α + b * α)) * (Real.log T / T) := by
      simpa only [g_far, hfar_term_eq] using hfar_bd_raw
    have hprod_eq : L_T T * α ^ 2 * b_max T = 2 * Real.pi / L_2 T := by
      dsimp only [α]; unfold alpha0 b_max
      field_simp [hLT_pos.ne', Real.pi_pos.ne', hL2_pos.ne']
    have hlogT : Real.log T ≤ 2 * L_T T := by linarith [half_log_le_L_T (by linarith : 100 ≤ T)]
    have h2b : 2 + b ≤ 3 * b_max T := by linarith
    have hstep : C_far * (b * α * (2 * α + b * α)) * (Real.log T / T) ≤
        (12 * Real.pi * C_far / T) * b := by
      calc C_far * (b * α * (2 * α + b * α)) * (Real.log T / T)
          = (C_far * b / T) * (α ^ 2 * (2 + b) * Real.log T) := by ring
        _ ≤ (C_far * b / T) * (α ^ 2 * (3 * b_max T) * (2 * L_T T)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h2b (by positivity))
              hlogT (Real.log_nonneg (by linarith)) (by positivity)) (by positivity)
        _ = (6 * C_far * b / T) * (L_T T * α ^ 2 * b_max T) := by ring
        _ = (6 * C_far * b / T) * (2 * Real.pi / L_2 T) := by rw [hprod_eq]
        _ ≤ (6 * C_far * b / T) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by linarith)) (by positivity)
        _ = (12 * Real.pi * C_far / T) * b := by ring
    have hhalf : 12 * Real.pi * C_far / T ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact h1.trans (hstep.trans (mul_le_mul_of_nonneg_right hhalf (by linarith)))
  -- Interior finite set `S_in := (zerosIn_finite (T / 2 - 1) (3 * T)).toFinset`
  let S_in : Finset ℂ := (Zeta23.zerosIn_finite (T / 2 - 1) (3 * T)).toFinset
  let S_in' : Finset Zeta23.zetaZeroConfig.carrier :=
    S_in.attach.map ⟨fun (ρ : {x // x ∈ S_in}) => ⟨ρ.1, ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp ρ.2).1⟩,
      fun x y h => Subtype.ext (congrArg (fun z : Zeta23.zetaZeroConfig.carrier => z.1) h)⟩
  have hzero_in : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ρ ∉ S_in' → g_in ρ = 0 := by
    intro ρ hρ
    dsimp only [g_in]
    split_ifs with hmem
    · exfalso; apply hρ
      have hmS : (ρ : ℂ) ∈ S_in :=
        (Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨ρ.2, by linarith [hmem.1], hmem.2⟩
      exact Finset.mem_map.mpr ⟨⟨(ρ : ℂ), hmS⟩, Finset.mem_attach S_in _, rfl⟩
    · rfl
  have hs_in : Summable g_in := summable_of_ne_finset_zero hzero_in
  have hin_le_fin : ∑' ρ, g_in ρ ≤
      ∑ ρ ∈ S_in, (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α) := by
    rw [tsum_eq_sum hzero_in, Finset.sum_map]
    calc ∑ x ∈ S_in.attach, g_in ⟨x.1, ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp x.2).1⟩
        ≤ ∑ x ∈ S_in.attach, (Zeta23.zeroMult x.1 : ℝ) * shiftKernel b ((x.1.im - γ₀) / α) := by
          refine Finset.sum_le_sum fun x _ => ?_
          dsimp only [g_in]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (Nat.cast_nonneg _) (shiftKernel_nonneg (by linarith) _)
      _ = ∑ ρ ∈ S_in, (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α) :=
          Finset.sum_attach S_in (fun ρ => (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α))
  -- Partition `S_in` into 4 shells: near `(γ₀ - H, γ₀ + H]`, right `(γ₀ + H, γ₀ + 1]`,
  -- left `(γ₀ - 1, γ₀ - H]`, and medium `γ₀ + 1 < γ ∨ γ ≤ γ₀ - 1`.
  let S_near := (Zeta23.zerosIn_finite (γ₀ - H) (γ₀ + H)).toFinset
  let S_r := (Zeta23.zerosIn_finite (γ₀ + R * α) (γ₀ + U * α)).toFinset
  let S_l := (Zeta23.zerosIn_finite (γ₀ - U * α) (γ₀ - R * α)).toFinset
  let S_med := S_in.filter (fun ρ => γ₀ + 1 < ρ.im ∨ ρ.im ≤ γ₀ - 1)
  have hRα : R * α = H := div_mul_cancel₀ H hα_pos.ne'
  have hUα : U * α = 1 := one_div_mul_cancel hα_pos.ne'
  have hcover_in : S_in ⊆ S_near ∪ S_r ∪ S_l ∪ S_med := by
    intro ρ hρ
    have hm := (Zeta23.zerosIn_finite _ _).mem_toFinset.mp hρ
    by_cases hout : γ₀ + 1 < ρ.im ∨ ρ.im ≤ γ₀ - 1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, hout⟩)
    · push Not at hout
      by_cases h1 : ρ.im ≤ γ₀ - H
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, by linarith [hUα, hout.2], by linarith [hRα]⟩))
      · by_cases h2 : ρ.im ≤ γ₀ + H
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            ((Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, by linarith, h2⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            ((Zeta23.zerosIn_finite _ _).mem_toFinset.mpr ⟨hm.1, by linarith [hRα], by linarith [hUα, hout.1]⟩)))
  let f : ℂ → ℝ := fun ρ => (Zeta23.zeroMult ρ : ℝ) * shiftKernel b ((ρ.im - γ₀) / α)
  have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ => mul_nonneg (Nat.cast_nonneg _) (shiftKernel_nonneg (by linarith) _)
  have hSin_split : ∑ ρ ∈ S_in, f ρ ≤
      (∑ ρ ∈ S_near, f ρ) + (∑ ρ ∈ S_r, f ρ) + (∑ ρ ∈ S_l, f ρ) + ∑ ρ ∈ S_med, f ρ := by
    calc ∑ ρ ∈ S_in, f ρ ≤ ∑ ρ ∈ S_near ∪ S_r ∪ S_l ∪ S_med, f ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover_in (fun ρ _ _ => hf_nn ρ)
      _ ≤ (∑ ρ ∈ S_near ∪ S_r ∪ S_l, f ρ) + ∑ ρ ∈ S_med, f ρ := finset_sum_union_le fun ρ _ => hf_nn ρ
      _ ≤ (∑ ρ ∈ S_near ∪ S_r, f ρ) + (∑ ρ ∈ S_l, f ρ) + ∑ ρ ∈ S_med, f ρ := by
            linarith [finset_sum_union_le (s₁ := S_near ∪ S_r) (s₂ := S_l) (fun ρ _ => hf_nn ρ)]
      _ ≤ (∑ ρ ∈ S_near, f ρ) + (∑ ρ ∈ S_r, f ρ) + (∑ ρ ∈ S_l, f ρ) + ∑ ρ ∈ S_med, f ρ := by
            linarith [finset_sum_union_le (s₁ := S_near) (s₂ := S_r) (fun ρ _ => hf_nn ρ)]
  -- Bound each of the 4 interior shells
  -- 1. Near window `(γ₀ - H, γ₀ + H]`
  have hnear_bd : ∑ ρ ∈ S_near, f ρ ≤ M₀ * Real.pi * b + (1 / 2) * b + c_near := by
    have h1 := near_window_sum_le (H := H) (b := b) hT1000 (by linarith only [hM₀]) h2α_le_H
      (by linarith only [hb1]) hBW.2
    have hlog := log_one_add_le_linear (ε := 1 / (8 * M₀)) (b := b)
      (by positivity) (by rw [div_le_one (by positivity)]; linarith only [hM₀]) (by linarith only [hb1])
    rw [one_div_one_div] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * M₀ by linarith only [hM₀])
    have h4 : 4 * M₀ * ((1 / (8 * M₀)) * b + Real.log (8 * M₀)) = (1 / 2) * b + c_near := by
      dsimp only [c_near]; field_simp [(by linarith only [hM₀] : M₀ ≠ 0)]; ring
    linarith only [h1, hmul, h4]
  -- 2 & 3. Right & Left Stieltjes IBP shells using `rh_ccm_short_interval_upper`
  set M_max : ℝ := C_CCM * (L_T T / L_2 T)
  have hM_max_nn : 0 ≤ M_max := by positivity
  have hright_bd : ∑ ρ ∈ S_r, f ρ ≤
      (2 + b) * b / (2 * R) + M_max * ((2 * b + b ^ 2) / (2 * (1 + R ^ 2))) := by
    refine stieltjes_ibp_right hα_pos hR_pos hRU (by linarith) hM_max_nn fun u huR huU => ?_
    have hlen_nn : 0 ≤ (u - R) * α := mul_nonneg (by linarith) hα_pos.le
    have hlen_le1 : (u - R) * α ≤ 1 := by
      calc (u - R) * α ≤ U * α := mul_le_mul_of_nonneg_right (by linarith) hα_pos.le
        _ = 1 := hUα
    have hbase := hccm hRH hT₀_le (t := γ₀ + R * α) (h := (u - R) * α)
      (by linarith [hRα]) (by linarith [hRα]) hlen_nn hlen_le1
    have hpt1 : γ₀ + R * α + (u - R) * α = γ₀ + u * α := by ring
    have hpt2 : ((u - R) * α / (2 * Real.pi)) * L_T T = u - R := by
      dsimp only [α]; unfold alpha0; field_simp [Real.pi_pos.ne', hLT_pos.ne']
    rw [hpt1, hpt2] at hbase; exact hbase
  have hleft_bd : ∑ ρ ∈ S_l, f ρ ≤
      (2 + b) * b / (2 * R) + M_max * ((2 * b + b ^ 2) / (2 * (1 + R ^ 2))) := by
    refine stieltjes_ibp_left hα_pos hR_pos hRU (by linarith) hM_max_nn fun u huR huU => ?_
    have hlen_nn : 0 ≤ (u - R) * α := mul_nonneg (by linarith) hα_pos.le
    have hlen_le1 : (u - R) * α ≤ 1 := by
      calc (u - R) * α ≤ U * α := mul_le_mul_of_nonneg_right (by linarith) hα_pos.le
        _ = 1 := hUα
    have huα1 : u * α ≤ 1 := by
      calc u * α ≤ U * α := mul_le_mul_of_nonneg_right huU hα_pos.le
        _ = 1 := hUα
    have hbase := hccm hRH hT₀_le (t := γ₀ - u * α) (h := (u - R) * α)
      (by linarith)
      (by linarith [mul_nonneg (le_trans hR_pos.le huR) hα_pos.le]) hlen_nn hlen_le1
    have hpt1 : γ₀ - u * α + (u - R) * α = γ₀ - R * α := by ring
    have hpt2 : ((u - R) * α / (2 * Real.pi)) * L_T T = u - R := by
      dsimp only [α]; unfold alpha0; field_simp [Real.pi_pos.ne', hLT_pos.ne']
    rw [hpt1, hpt2] at hbase; exact hbase
  -- 4. Medium-far shell via `medium_shell_sum_le`
  have hmed_bd : ∑ ρ ∈ S_med, f ρ ≤ (1 / 2) * b := by
    have h1 := hmed hT1000 hγ1 hγ2 hb1 hbm
    have hdiv : C_med / L_2 T ≤ 1 / 2 := (div_le_iff₀ hL2_pos).mpr (by linarith)
    calc ∑ ρ ∈ S_med, f ρ ≤ C_med * (b / L_2 T) := h1
      _ = (C_med / L_2 T) * b := by ring
      _ ≤ (1 / 2) * b := mul_le_mul_of_nonneg_right hdiv (by linarith)
  -- Combine all 5 shells into `H_shift T b ρ₀` and apply `MultiscaleBulk.BulkCore.stieltjes_window_excess_bound`
  have htsum_tot : (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * shiftKernel b (unfoldedGap T γ₀ (ρ : ℂ).im)) =
      (∑' ρ, g_in ρ) + ∑' ρ, g_far ρ := by
    rw [← hs_in.tsum_add hs_far]
    refine tsum_congr fun ρ => ?_
    rw [hkern_eq ρ]; dsimp only [g_in, g_far]
    split_ifs <;> ring
  have hH_le : H_shift T b ρ₀ ≤
      ((M₀ + 3 / (2 * Real.pi)) - 1) * Real.pi * b + c_near +
        (2 + b) * b / R + 2 * M_max * ((2 * b + b ^ 2) / (1 + R ^ 2)) := by
    have hlin_pi : ((M₀ + 3 / (2 * Real.pi)) - 1) * Real.pi * b =
        (M₀ - 1) * Real.pi * b + (3 / 2) * b := by
      field_simp [Real.pi_pos.ne']; ring
    have hM_nonneg : 0 ≤ M_max * ((2 * b + b ^ 2) / (1 + R ^ 2)) := by positivity
    have hR2 : (2 + b) * b / (2 * R) + (2 + b) * b / (2 * R) = (2 + b) * b / R := by
      field_simp [hR_pos.ne']; ring
    have hM2 : M_max * ((2 * b + b ^ 2) / (2 * (1 + R ^ 2))) +
        M_max * ((2 * b + b ^ 2) / (2 * (1 + R ^ 2))) =
        M_max * ((2 * b + b ^ 2) / (1 + R ^ 2)) := by
      field_simp [(by positivity : (0 : ℝ) < 1 + R ^ 2).ne']; ring
    rw [hH_unf, htsum_tot, hlin_pi]
    linarith only [hin_le_fin, hSin_split, hnear_bd, hright_bd, hleft_bd, hmed_bd, hfar_le, hR2, hM2, hM_nonneg]
  have hM_eq : M_max = 2 * Real.pi * C_CCM * b_max T := by
    dsimp only [M_max]; unfold b_max
    field_simp [Real.pi_pos.ne', hL2_pos.ne']
  exact b_w_stieltjes_combine hCH hR_pos hM_max_nn hc_near_nn hbmax_ge1 hb1 hbm hR_eq hM_eq hH_le

/-- Monotone negative-moment embedding `J_{-k}(B_W(M₀, C₀, C_H / L_2)) ≤ J_{-k}(B_L(C₀, C₁'))`. -/
theorem J_neg_B_W_le_J_neg_B_L {M₀ C_H : ℝ} (hM₀ : 1 ≤ M₀) (hCH : 0 < C_H) :
    ∃ T_W C₁' : ℝ, 1000 ≤ T_W ∧ 0 < C₁' ∧
      ∀ (_hRH : RiemannHypothesis) {k T C₀ : ℝ},
        T_W ≤ T →
        J_neg_subset k T (B_W T M₀ C₀ (C_H / L_2 T)) ≤
          J_neg_subset k T (B_L T C₀ C₁') := by
  obtain ⟨T_W, C₁', hTW, hC₁', hemb⟩ := B_W_subset_B_L hM₀ hCH
  refine ⟨T_W, C₁', hTW, hC₁', fun hRH {k T C₀} hT => ?_⟩
  unfold J_neg_subset
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ρ _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  intro ρ hρ
  obtain ⟨hmem, hBW⟩ := Finset.mem_filter.mp hρ
  exact Finset.mem_filter.mpr ⟨hmem, hemb hRH hT ρ hmem hBW⟩

/-! ## 2. Exact Two-Tail Split on `Zeta23.zerosIn_finite T (2 * T)` -/

/-- Shared weight-parameterized disjoint two-tail partition on `(zerosFinset T).filter (· ∈ S)`. -/
private lemma exact_two_tail_split_weighted (T C₀ C₁ : ℝ) (S : Set ℂ) (w : ℂ → ℝ) :
    (∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S), w ρ) =
      (∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S ∩ B_L T C₀ C₁), w ρ) +
      (∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S ∩ tail1_loc T C₀), w ρ) +
      (∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S ∩ tail2_shift T C₀ C₁), w ρ) := by
  let F : Finset ℂ := (zerosFinset T).filter (fun ρ => ρ ∈ S)
  let F_L : Finset ℂ := (zerosFinset T).filter (fun ρ => ρ ∈ S ∩ B_L T C₀ C₁)
  let F_1 : Finset ℂ := (zerosFinset T).filter (fun ρ => ρ ∈ S ∩ tail1_loc T C₀)
  let F_2 : Finset ℂ := (zerosFinset T).filter (fun ρ => ρ ∈ S ∩ tail2_shift T C₀ C₁)
  have hdisj_L1 : Disjoint F_L F_1 := Finset.disjoint_left.mpr fun ρ hL h1 =>
    (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp hL).2.2.1
  have hdisj_L1_2 : Disjoint (F_L ∪ F_1) F_2 := Finset.disjoint_left.mpr fun ρ hL1 h2 => by
    have h2' := (Finset.mem_filter.mp h2).2.2
    rcases Finset.mem_union.mp hL1 with hL | h1
    · obtain ⟨b, hb1, hbm, hgt⟩ := h2'.2
      exact not_lt.mpr ((Finset.mem_filter.mp hL).2.2.2 b hb1 hbm) hgt
    · exact (Finset.mem_filter.mp h1).2.2 h2'.1
  have hunion : F = (F_L ∪ F_1) ∪ F_2 := by
    ext ρ
    simp only [F, F_L, F_1, F_2, Finset.mem_union, Finset.mem_filter, Set.mem_inter_iff]
    constructor
    · rintro ⟨hmem, hS⟩
      by_cases hB2 : ρ ∈ B_2 T C₀
      · by_cases hBL : ∀ b : ℝ, 1 ≤ b → b ≤ b_max T → H_shift T b ρ / b ≤ C₁
        · exact Or.inl (Or.inl ⟨hmem, hS, hB2, hBL⟩)
        · push Not at hBL
          exact Or.inr ⟨hmem, hS, hB2, hBL⟩
      · exact Or.inl (Or.inr ⟨hmem, hS, hB2⟩)
    · rintro ((⟨hmem, hS, _⟩ | ⟨hmem, hS, _⟩) | ⟨hmem, hS, _⟩) <;> exact ⟨hmem, hS⟩
  show ∑ ρ ∈ F, w ρ = (∑ ρ ∈ F_L, w ρ) + (∑ ρ ∈ F_1, w ρ) + ∑ ρ ∈ F_2, w ρ
  rw [hunion, Finset.sum_union hdisj_L1_2, Finset.sum_union hdisj_L1]

/-- Exact disjoint partition of `J_{-k}(T; S)` into `B_L(C₀, C₁)`, `tail1_loc(C₀)`, and `tail2_shift(C₀, C₁)`. -/
theorem exact_two_tail_split_J_neg_subset_eq (k T C₀ C₁ : ℝ) (S : Set ℂ) :
    J_neg_subset k T S =
      J_neg_subset k T (S ∩ B_L T C₀ C₁) +
      J_neg_subset k T (S ∩ tail1_loc T C₀) +
      J_neg_subset k T (S ∩ tail2_shift T C₀ C₁) := by
  unfold J_neg_subset
  convert exact_two_tail_split_weighted T C₀ C₁ S
    (fun ρ => (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)))

/-- **Headline Exact Two-Tail Split (`companion-result` Thm. 3) on `zerosFinset T`:**
`J_{-k}(T) = J_{-k}(B_L(C₀, C₁)) + J_{-k}(tail1_loc(C₀)) + J_{-k}(tail2_shift(C₀, C₁))`. -/
theorem exact_two_tail_split_J_neg_eq (k T C₀ C₁ : ℝ) :
    J_neg_total k T =
      J_neg_subset k T (B_L T C₀ C₁) +
      J_neg_subset k T (tail1_loc T C₀) +
      J_neg_subset k T (tail2_shift T C₀ C₁) := by
  simpa [J_neg_total] using exact_two_tail_split_J_neg_subset_eq k T C₀ C₁ Set.univ

/-- Inequality form of the two-tail split directly matching `MultiscaleBulk.BulkCore.two_tail_split_bound`. -/
theorem exact_two_tail_split_J_neg (k T C₀ C₁ : ℝ) :
    J_neg_total k T ≤
      J_neg_subset k T (B_L T C₀ C₁) +
      J_neg_subset k T (tail1_loc T C₀) +
      J_neg_subset k T (tail2_shift T C₀ C₁) :=
  (exact_two_tail_split_J_neg_eq k T C₀ C₁).le

/-- Exact disjoint partition of `M_{-k}^{hor}(T; δ, S)` into `B_L(C₀, C₁)`, `tail1_loc(C₀)`, and `tail2_shift(C₀, C₁)`. -/
theorem exact_two_tail_split_M_hor_subset_eq (k T δ C₀ C₁ : ℝ) (S : Set ℂ) :
    M_hor_subset k T δ S =
      M_hor_subset k T δ (S ∩ B_L T C₀ C₁) +
      M_hor_subset k T δ (S ∩ tail1_loc T C₀) +
      M_hor_subset k T δ (S ∩ tail2_shift T C₀ C₁) := by
  unfold M_hor_subset
  convert exact_two_tail_split_weighted T C₀ C₁ S
    (fun ρ => (Zeta23.zeroMult ρ : ℝ) *
      ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)))

/-- Exact disjoint two-tail partition for the discrete horizontal shifted moment `M_{-k}^{hor}(T; δ)`. -/
theorem exact_two_tail_split_M_hor_eq (k T δ C₀ C₁ : ℝ) :
    M_hor_total k T δ =
      M_hor_subset k T δ (B_L T C₀ C₁) +
      M_hor_subset k T δ (tail1_loc T C₀) +
      M_hor_subset k T δ (tail2_shift T C₀ C₁) := by
  simpa [M_hor_total] using exact_two_tail_split_M_hor_subset_eq k T δ C₀ C₁ Set.univ

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: exact two-tail split of `J_{-1}(1000)` and `M_{-1}^{hor}(1000; 1/2)` at
`C₀ = 200, C₁ = 1`. -/
example :
    J_neg_total 1 1000 =
      J_neg_subset 1 1000 (B_L 1000 200 1) +
      J_neg_subset 1 1000 (tail1_loc 1000 200) +
      J_neg_subset 1 1000 (tail2_shift 1000 200 1) ∧
    M_hor_total 1 1000 (1 / 2) =
      M_hor_subset 1 1000 (1 / 2) (B_L 1000 200 1) +
      M_hor_subset 1 1000 (1 / 2) (tail1_loc 1000 200) +
      M_hor_subset 1 1000 (1 / 2) (tail2_shift 1000 200 1) :=
  ⟨exact_two_tail_split_J_neg_eq 1 1000 200 1,
   exact_two_tail_split_M_hor_eq 1 1000 (1 / 2) 200 1⟩

end MultiscaleBulk.Bulk
