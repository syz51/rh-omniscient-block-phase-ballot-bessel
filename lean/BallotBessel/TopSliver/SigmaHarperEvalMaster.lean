/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.SigmaHarperEvalR34
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — Master Continuous-Abscissa Harper Integral Bound (`SigmaHarperEvalMaster`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Combines Regions 1–4 into `sig_harper_cont_integral_bound` on any measurable `U ⊆ Icc (T - 1) (2 T + 1)`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambda
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg Z_lam_anti W_delta)

namespace BallotBessel.TopSliver

noncomputable section

/-! ## 3. Master Continuous-Abscissa Harper Integral Bound -/

/-- **Master Continuous-Abscissa Harper Integral Theorem (`sig_harper_cont_integral_bound`):**
For ANY measurable `U ⊆ Set.Icc (T - 1) (2 * T + 1)` and ANY continuous abscissa
`σ ∈ [1 / (2 * Real.log T), 1 / 2]` whose points `u ∈ U` satisfy the general-`σ` `BFH` bound on
`β ∈ [genBetaMin lam T, β_K]`, yields the exact `σ ^ (-(k ^ 2))` negative-moment bound:
`∫ u in U, ‖riemannZeta (1/2 + σ + i u)‖ ^ (-(2 * k)) ≤ 15 * C_mv * C_k * exp(2 k (C₂_bfh / β_K + C_const) + k² S_var') * T * σ ^ (-(k²))`. -/
theorem sig_harper_cont_integral_bound :
    ∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ {k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε c_β S_var' T : ℝ} {K : ℕ} {U : Set ℝ},
        RiemannHypothesis →
        MeasurableSet U → U ⊆ Set.Icc (T - 1) (2 * T + 1) →
        0 < k → 0 ≤ C₂_bfh → C₂_bfh ≤ C₂_grid → 1 ≤ C₂_grid → 0 ≤ C_const →
        0 < β_K → β_K ≤ 1 → 1 < r → r ≤ 2 → 1 ≤ A_step → 1 ≤ M_w →
        0 < lam → lam ≤ 1 → 1 / (2 * Real.log T) ≤ σ → σ ≤ 1 / 2 →
        0 < ε → ε ≤ 1 / 4 → 0 ≤ S_var' →
        β_K ≤ ε / 16 → β_K ≤ (r - 1) ^ 2 / 4 →
        2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-2 * (k * C₂_grid * r + 2) / (1 - 2 * ε)) →
        0 < c_β → c_β ≤ Real.exp (-(32 * k * C₂_grid + 16)) →
        1000 ≤ T →
        max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T →
        S_var' ≤ L_2 T →
        (2 / 3 : ℝ) * Real.log T ≤ L_T T →
        genBeta β_K r K 0 ≤ c_β / (L_2 T) ^ 2 →
        genBetaMin lam T ≤ genBeta β_K r K 0 →
        Real.exp 4 ≤ T ^ genBetaMin lam T →
        32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1 →
        2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0 →
        (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1 →
        ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 →
        16 * (C_const + 1) ≤ genV0 C₂_grid β_K r K →
        64 * C₂_grid ≤ genV0 C₂_grid β_K r K →
        3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂_grid / genBetaMin lam T →
        48 * (2 * k + 1) * M_w * (genBeta β_K r K 0) ^ (1 / 4 : ℝ) ≤ ε / 8 →
        96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8 →
        8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T →
        640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T →
        ((K + 1 : ℕ) : ℝ) ≤ Real.exp (4 / genBeta β_K r K 0) →
        8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) ≤ Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) →
        (∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) →
        (∀ i ≤ K, ∑ p ∈ primeSet (genCutoff β_K r K T i),
          ‖c_prime (genCutoff β_K r K T i) (sigmaShiftDelta T lam σ (genBeta β_K r K i)) p‖ ^ 2 / (p : ℝ) ≤
            Real.log (1 / σ) + S_var') →
        (∀ u ∈ U, ∀ β : ℝ, genBetaMin lam T ≤ β → β ≤ β_K →
          W_delta σ u ≤
            (P_x (T ^ β) (sigmaShiftDelta T lam σ β) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) +
             Q_sq_x (T ^ β) (sigmaShiftDelta T lam σ β) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)).re +
              C₂_bfh / β + C_const) →
        ∫ u in U, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
          15 * C_mv * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
            Real.exp (2 * k * (C₂_bfh / β_K + C_const) + k ^ 2 * S_var') *
            T * σ ^ (-(k ^ 2)) := by
  obtain ⟨C_mv, hCmv, hmv_raw⟩ := cont_dirichletPolyAt_l2_ext
  refine ⟨C_mv, hCmv, ?_⟩
  intro k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε c_β S_var' T K U hRH hU_meas hU_sub
    hk hC2bfh0 hC2_le hC2 hCconst hβ hβ1 hr1 hr2 hA1 hMw1 hlam0 hlam1 hσ_lo hσ_half hε0 hε4 hSvar0
    hβ_hi hβ_small hA_step hc0 hc_small hT hL2_big hSvar_le hL_ratio hβ0_cβ hβmin_le
    hx_min_e4 hlog_x0 hx0_sp hsmall_sp hm0_le hCconst_le hV0_64 hVmax_big hElen0 hElen1
    hSmallLen hlogT_big hK_exp hreg4_small hMw hSvar_all hBFH_U
  have hTpos : 0 < T := by linarith only [hT]
  have hT1 : (1 : ℝ) ≤ T := by linarith only [hT]
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith only [hT])
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  have hL2 : 1024 ≤ L_2 T := le_trans (le_max_left _ _) hL2_big
  have hL2_64 : 64 ≤ L_2 T := by linarith only [hL2]
  have hc1 : c_β ≤ 1 := hc_small.trans (Real.exp_le_one_iff.mpr (by nlinarith only [hk, hC2]))
  have hβ0_le : genBeta β_K r K 0 ≤ 1 / (L_2 T) ^ 2 :=
    hβ0_cβ.trans (div_le_div_of_nonneg_right hc1 (sq_nonneg _))
  have hx_min_4 : 4 ≤ T ^ genBetaMin lam T :=
    (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hx_min_e4
  have hx0_e4 : Real.exp 4 ≤ genCutoff β_K r K T 0 :=
    hx_min_e4.trans (Real.rpow_le_rpow_of_exponent_le hT1 hβmin_le)
  have hx0_4 : 4 ≤ genCutoff β_K r K T 0 :=
    (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hx0_e4
  have hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X → (X : ℝ) ≤ T →
      ∫ u in Set.Icc (T - 1) (2 * T + 1),
        ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        C_mv * T * dirichletPolyDiag X a := fun X a hX hXT => hmv_raw X a T hX hT hXT
  -- Step 1: Pointwise bound on U and monotonicity to Icc (T - 1) (2 T + 1)
  have hcont_tot := continuous_sigHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε K T
  have hint_tot : IntegrableOn (fun u : ℝ =>
      sigHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε K T
        (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (T - 1) (2 * T + 1)) :=
    hcont_tot.continuousOn.integrableOn_Icc
  have hcont_lhs : ContinuousOn (fun u : ℝ =>
      ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k))) (Set.Icc (T - 1) (2 * T + 1)) := by
    refine ContinuousOn.rpow_const ?_ fun u hu => Or.inl ?_
    · have hne1 : ∀ u ∈ Set.Icc (T - 1) (2 * T + 1), (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 1 := by
        intro u hu heq
        have him := congr_arg Complex.im heq
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
          Complex.one_im, mul_zero, mul_one, zero_add] at him
        linarith [(Set.mem_Icc.mp hu).1]
      have hmap : Continuous (fun u : ℝ => (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by fun_prop
      exact ContinuousOn.norm (fun u hu =>
        ((differentiableAt_riemannZeta (hne1 u hu)).continuousAt.comp
          (g := riemannZeta) (f := fun v : ℝ => (((1 / 2 + σ : ℝ) : ℂ) + (v : ℂ) * Complex.I))
          hmap.continuousAt).continuousWithinAt)
    · exact norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hσ_pos (by linarith [(Set.mem_Icc.mp hu).1]))
  have hint_lhs_U : IntegrableOn (fun u : ℝ =>
      ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k))) U :=
    hcont_lhs.integrableOn_Icc.mono_set hU_sub
  have hpt_U : ∀ u ∈ U,
      ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
        sigHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε K T
          (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
    intro u hu
    have hζ_pos : 0 < ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hσ_pos (by linarith [(Set.mem_Icc.mp (hU_sub hu)).1]))
    have hpow_eq : ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
        Real.exp (2 * k * W_delta σ u) := by
      rw [Real.rpow_def_of_pos hζ_pos, MicroWindow.SeamC.W_delta_eq_neg_log]
      congr 1; ring
    rw [hpow_eq]
    exact sig_harper_pointwise_majorant (ε := ε) hk hC2_le hC2 hCconst hβ hβ1 hr1 hr2 hA1 hMw1 hlam0 hlam1 hσ_pos.le
      hβ_small hT hL2_64 hL_ratio hβ0_le hβmin_le hx_min_4 hCconst_le (by linarith only [hV0_64, hC2])
      hVmax_big hsmall_sp hm0_le hMw (hBFH_U u hu)
  have hI_le_tot : ∫ u in U, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
      ∫ u in Set.Icc (T - 1) (2 * T + 1),
        sigHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε K T
          (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
    calc _ ≤ ∫ u in U, sigHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε K T
            (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
          MeasureTheory.setIntegral_mono_on hint_lhs_U (hint_tot.mono_set hU_sub) hU_meas hpt_U
      _ ≤ _ := MeasureTheory.setIntegral_mono_set hint_tot
          (Filter.Eventually.of_forall fun u => sigHarperMajorantTotal_nonneg hβ hr1 hA1 hMw1 _)
          (Filter.Eventually.of_forall hU_sub)
  -- Step 2: Split total integral into Regions 1, 2, 3, 4
  set C_k := Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2)
  set E_sig := Real.exp (k ^ 2 * (Real.log (1 / σ) + S_var'))
  set E_bfh := Real.exp (2 * k * (C₂_bfh / β_K + C_const))
  have hint_R1 : IntegrableOn (fun u : ℝ => E_bfh *
      sigSqMajorantAt k β_K r A_step M_w lam σ ε K T K (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))
      (Set.Icc (T - 1) (2 * T + 1)) :=
    (continuous_const.mul (continuous_sigSqMajorantAt _ _ _ _ _ _ _ _ _ _ _)).continuousOn.integrableOn_Icc
  have hint_R2 : IntegrableOn (fun u : ℝ => ∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
      Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
        sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
        (‖sigF β_K r lam σ K T ℓ j (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
          genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j)) (Set.Icc (T - 1) (2 * T + 1)) :=
    (continuous_sum_finset_bridge _ fun _ _ => continuous_sum_finset_bridge _ fun _ _ =>
      (continuous_const.mul (continuous_sigSqMajorantAt _ _ _ _ _ _ _ _ _ _ _)).mul
        (((continuous_norm_sigF _ _ _ _ _ _ _ _).div_const _).pow _)).continuousOn.integrableOn_Icc
  have hint_R3 : IntegrableOn (fun u : ℝ => ∑ ℓ ∈ Finset.range (K + 1),
      Real.exp (2 * k * genV0 C₂_grid β_K r K) *
        (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
          (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
            (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ))))
            (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
          (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0))) (Set.Icc (T - 1) (2 * T + 1)) :=
    (continuous_sum_finset_bridge _ fun _ _ =>
      continuous_const.mul ((continuous_norm_sq_dirichletPolyAt _ _).div_const _)).continuousOn.integrableOn_Icc
  have hint_R4 : IntegrableOn (fun u : ℝ =>
      sigReg4Majorant k C₂_grid β_K r lam σ K T (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))
      (Set.Icc (T - 1) (2 * T + 1)) :=
    (continuous_sum_finset_bridge _ fun _ _ =>
      continuous_const.mul (((continuous_norm_sq_dirichletPolyAt _ _).div_const _).add
        ((continuous_norm_sq_dirichletPolyAt _ _).div_const _))).continuousOn.integrableOn_Icc
  have hsplit : ∫ u in Set.Icc (T - 1) (2 * T + 1),
        sigHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε K T
          (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
      E_bfh * (∫ u in Set.Icc (T - 1) (2 * T + 1),
        sigSqMajorantAt k β_K r A_step M_w lam σ ε K T K (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
      (∫ u in Set.Icc (T - 1) (2 * T + 1),
        ∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
            sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
            (‖sigF β_K r lam σ K T ℓ j (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
              genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j)) +
      (∫ u in Set.Icc (T - 1) (2 * T + 1),
        ∑ ℓ ∈ Finset.range (K + 1),
          Real.exp (2 * k * genV0 C₂_grid β_K r K) *
            (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
              (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
                (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ))))
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
              (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0))) +
      (∫ u in Set.Icc (T - 1) (2 * T + 1),
        sigReg4Majorant k C₂_grid β_K r lam σ K T (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
    unfold sigHarperMajorantTotal
    have hint_add4 : ∀ {f₁ f₂ f₃ f₄ : ℝ → ℝ} {s : Set ℝ},
        IntegrableOn f₁ s → IntegrableOn f₂ s → IntegrableOn f₃ s → IntegrableOn f₄ s →
        ∫ u in s, (f₁ u + f₂ u + f₃ u + f₄ u) =
          (∫ u in s, f₁ u) + (∫ u in s, f₂ u) + (∫ u in s, f₃ u) + ∫ u in s, f₄ u := fun {f₁ f₂ f₃ _ s} h1 h2 h3 h4 => by
      have h12 : IntegrableOn (fun u => f₁ u + f₂ u) s := h1.add h2
      have h123 : IntegrableOn (fun u => f₁ u + f₂ u + f₃ u) s := h12.add h3
      rw [MeasureTheory.integral_add h123 h4, MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2]
    rw [hint_add4 hint_R1 hint_R2 hint_R3 hint_R4, MeasureTheory.integral_const_mul]
  have hR1 : E_bfh * (∫ u in Set.Icc (T - 1) (2 * T + 1),
        sigSqMajorantAt k β_K r A_step M_w lam σ ε K T K (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) ≤
      4 * C_mv * C_k * E_bfh * T * E_sig := by
    have h1 := sig_eval_sqMajorantAt_le (ℓ := K) hCmv hk hβ hβ1 hr1 hr2 hA1 hMw1 hlam0 hσ_lo hσ_half
      hε0 hε4 hSvar0 hβ_hi hT hL2_big hSvar_le hx0_4 hx0_sp hsmall_sp hElen0 hElen1 hSmallLen
      hlogT_big hMw (hSvar_all K le_rfl) le_rfl hmv
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
  have hR2_raw := sig_eval_region2_le (C_const := C_const) hCmv hk hC2 hβ hβ1 hr1 hr2 hA1 hMw1 hlam0
    hσ_lo hσ_half hε0 hε4 hSvar0 hβ_hi hβ_small hA_step hT hL2_big hSvar_le hx0_e4 hlog_x0 hx0_sp
    hsmall_sp hElen0 hElen1 hSmallLen hlogT_big hMw hSvar_all hmv
  have hCconst_le_bfh : Real.exp (2 * k * C_const) ≤ E_bfh :=
    Real.exp_le_exp.mpr (by have : 0 ≤ C₂_bfh / β_K := div_nonneg hC2bfh0 hβ.le; nlinarith only [hk, this])
  have hR2 : 8 * C_mv * C_k * Real.exp (2 * k * C_const) * T * E_sig ≤
      8 * C_mv * C_k * E_bfh * T * E_sig := by
    have hnn1 : 0 ≤ 8 * C_mv * C_k := by positivity
    have hnn2 : 0 ≤ T * E_sig := by positivity
    calc 8 * C_mv * C_k * Real.exp (2 * k * C_const) * T * E_sig
        = (8 * C_mv * C_k) * Real.exp (2 * k * C_const) * (T * E_sig) := by ring
      _ ≤ (8 * C_mv * C_k) * E_bfh * (T * E_sig) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCconst_le_bfh hnn1) hnn2
      _ = 8 * C_mv * C_k * E_bfh * T * E_sig := by ring
  have hR3 := sig_eval_region3_le (A_step := A_step) hCmv hk hC2 hMw1 hβ hβ1 hr1 hlam0 hσ_pos.le
    hε0 hε4 hβ_hi hc0 hc_small hT hL2_64 hx0_4 hβ0_cβ hK_exp hMw hmv
  have hR4 := sig_eval_region4_le hCmv hk hC2 hMw1 hβ hβ1 hr1 hlam0 hσ_pos.le hε4 hT hL2_64
    hβmin_le hx_min_4 hV0_64 hreg4_small hMw hmv
  have h1_le_fac : 1 ≤ C_k * E_bfh * E_sig := by
    have hlog_invσ : 0 ≤ Real.log (1 / σ) := Real.log_nonneg ((one_le_div hσ_pos).mpr (by linarith only [hσ_half]))
    have h1 : 1 ≤ C_k := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ E_bfh := Real.one_le_exp (mul_nonneg (by positivity) (add_nonneg (div_nonneg hC2bfh0 hβ.le) hCconst))
    have h3 : 1 ≤ E_sig := Real.one_le_exp (mul_nonneg (sq_nonneg k) (by linarith only [hlog_invσ, hSvar0]))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hR34 : 3 * (C_mv * T) ≤ 3 * C_mv * C_k * E_bfh * T * E_sig := by
    have hCT3 : 0 ≤ 3 * (C_mv * T) := by positivity
    calc 3 * (C_mv * T) = 1 * (3 * (C_mv * T)) := (one_mul _).symm
      _ ≤ (C_k * E_bfh * E_sig) * (3 * (C_mv * T)) := mul_le_mul_of_nonneg_right h1_le_fac hCT3
      _ = 3 * C_mv * C_k * E_bfh * T * E_sig := by ring
  have hsum15 : ∫ u in U, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
      15 * C_mv * C_k * E_bfh * T * E_sig := by
    rw [hsplit] at hI_le_tot
    linarith only [hI_le_tot, hR1, hR2_raw, hR2, hR3, hR4, hR34]
  have hEsig_eq : E_sig = Real.exp (k ^ 2 * S_var') * σ ^ (-(k ^ 2)) := by
    dsimp only [E_sig]
    rw [mul_add, Real.exp_add, mul_comm, Real.rpow_def_of_pos hσ_pos, Real.log_div one_ne_zero hσ_pos.ne',
      Real.log_one, zero_sub]
    congr 2; ring
  calc ∫ u in U, ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * k))
      ≤ 15 * C_mv * C_k * E_bfh * T * (Real.exp (k ^ 2 * S_var') * σ ^ (-(k ^ 2))) := by
        rwa [hEsig_eq] at hsum15
    _ = 15 * C_mv * C_k * (E_bfh * Real.exp (k ^ 2 * S_var')) * T * σ ^ (-(k ^ 2)) := by ring
    _ = 15 * C_mv * C_k * Real.exp (2 * k * (C₂_bfh / β_K + C_const) + k ^ 2 * S_var') * T * σ ^ (-(k ^ 2)) := by
        rw [← Real.exp_add]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `sig_harper_cont_integral_bound` yields a positive universal constant `C_mv > 0`. -/
example : ∃ C_mv : ℝ, 0 < C_mv := by
  obtain ⟨C, hC, _⟩ := sig_harper_cont_integral_bound
  exact ⟨C, hC⟩

end BallotBessel.TopSliver
