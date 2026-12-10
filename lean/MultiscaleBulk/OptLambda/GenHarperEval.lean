/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperEvalReg34
import MultiscaleBulk.Bulk.HadamardBridge

/-!
# Paper B2-5 Wave 2A — Master General-`(k, λ, C₂, M_w, β_K, r, ε)` Harper + `BFM` Engine (`GenHarperEval`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) master reusable
`M_hor_subset` and `J_neg_subset` closure theorems for ANY subset `S ⊆ B_2 T C_0` whose zeros
satisfy a general-`λ` `BFH` prime+prime-square bound on `β ∈ [genBetaMin lam T, β_K]`:
1. `gen_harper_M_hor_subset_bound`: master explicit-`T` bound on `M_hor_subset k T (alpha0 T) S`
   with universal constant `C_bfm` and exact `exp(2 k (C₂_bfh / β_K + C_const) + k² S_var) * (2 β_K)^{k²}`.
2. `gen_harper_J_neg_subset_bound`: master explicit-`T` bound on `J_neg_subset k T S` via
   `B25MultiscaleBulk.J_neg_subset_le_M_hor_B2`, yielding `T * (L_T T)^{(k - 1)²}`.

Designed for direct reuse by `OptLambdaHarperBulk`, `WhitneyJumpHarper`, Wave 3 (`B25Main`),
and Paper B2-2 Unified (`standalone-formalization`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open MultiscaleBulk.Bulk
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg Z_lam_anti W_delta)

namespace MultiscaleBulk.OptLambda

noncomputable section

/-- **Master General-`(k, λ, C₂, M_w, β_K, r, ε)` Horizontal Moment Theorem (`gen_harper_M_hor_subset_bound`):**
For ANY subset `S : Set ℂ` whose zeros in `(T, 2T]` satisfy a general-`λ` `BFH` bound on
`β ∈ [genBetaMin lam T, β_K]`, bounds `M_hor_subset k T (alpha0 T) S` with a UNIVERSAL constant
`C_bfm > 0` and exact `exp(2 k (C₂_bfh / β_K + C_const) + k² S_var) * (2 β_K)^{k²} * T * (L_T T)^{1 + k²}`! -/
theorem gen_harper_M_hor_subset_bound :
    ∃ C_bfm T_bfm : ℝ, 0 < C_bfm ∧ 1000 ≤ T_bfm ∧
      ∀ {k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε c_β S_var T : ℝ} {K : ℕ} {S : Set ℂ},
        RiemannHypothesis →
        0 < k → 0 ≤ C₂_bfh → C₂_bfh ≤ C₂_grid → 1 ≤ C₂_grid → 0 ≤ C_const →
        0 < β_K → β_K ≤ 1 → 1 < r → r ≤ 2 → 1 ≤ A_step → 1 ≤ M_w →
        0 < lam → lam ≤ 1 → 0 < ε → ε ≤ 1 / 4 → 0 ≤ S_var →
        β_K ≤ ε / 16 → β_K ≤ (r - 1) ^ 2 / 4 →
        2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-2 * (k * C₂_grid * r + 2) / (1 - 2 * ε)) →
        0 < c_β → c_β ≤ Real.exp (-(32 * k * C₂_grid + 16)) →
        T_bfm ≤ T →
        max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T →
        S_var ≤ L_2 T →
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
        2 * L_2 T + 4 ≤ (ε / 2) * Real.log T →
        4 * k * M_w * β_K ≤ 1 →
        (2 * k * M_w) * (Real.log 4 + 4) + 100 * (2 * k * M_w) ^ 2 * Real.exp (k * M_w) ≤ (1 / 2) * Real.log T →
        ((K + 1 : ℕ) : ℝ) ≤ Real.exp (4 / genBeta β_K r K 0) →
        8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) ≤ Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) →
        (∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) →
        (∀ i ≤ K, ∑ p ∈ primeSet (genCutoff β_K r K T i),
          ‖c_prime (genCutoff β_K r K T i) (shiftDelta T lam (genBeta β_K r K i)) p‖ ^ 2 / (p : ℝ) ≤
            Real.log (Real.log (genCutoff β_K r K T i)) + S_var) →
        (∀ ρ ∈ zerosFinset T, ρ ∈ S → ∀ β : ℝ, genBetaMin lam T ≤ β → β ≤ β_K →
          W_delta (alpha0 T) ρ.im ≤
            (P_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) +
             Q_sq_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)).re +
              C₂_bfh / β + C_const) →
        M_hor_subset k T (alpha0 T) S ≤
          15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
            Real.exp (2 * k * (C₂_bfh / β_K + C_const) + k ^ 2 * S_var) *
            (2 * β_K) ^ (k ^ 2) * T * (L_T T) ^ (1 + k ^ 2) := by
  obtain ⟨C₁, T₁, hC₁, hT₁, hBFM_raw⟩ := disc_harper_moment_asymp
  obtain ⟨C₂, T₂, hC₂, hT₂, hHom_raw⟩ := disc_hom_moment_asymp
  refine ⟨max C₁ C₂, max T₁ T₂, lt_of_lt_of_le hC₁ (le_max_left _ _), le_trans hT₁ (le_max_left _ _), ?_⟩
  intro k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε c_β S_var T K S hRH
    hk hC2bfh0 hC2_le hC2 hCconst hβ hβ1 hr1 hr2 hA1 hMw1 hlam0 hlam1 hε0 hε4 hSvar0
    hβ_hi hβ_small hA_step hc0 hc_small hT hL2_big hSvar_le hL_ratio hβ0_cβ hβmin_le
    hx_min_e4 hlog_x0 hx0_sp hsmall_sp hm0_le hCconst_le hV0_64 hVmax_big hElen0 hElen1
    hSmallLen hlogT_big hXlen_T hkeff_prod hkeff_logT hK_exp hreg4_small hMw hSvar_all hBFH_S
  set C_bfm := max C₁ C₂
  have hCbfm : 0 < C_bfm := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hT1000 : 1000 ≤ T := le_trans (le_trans hT₁ (le_max_left _ _)) hT
  have hT1 : (1 : ℝ) ≤ T := by linarith only [hT1000]
  have hTpos : 0 < T := by linarith only [hT1000]
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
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
  have hBFM : ∀ (X : ℕ) (B k_eff : ℝ) (a : ℕ → ℂ),
      2 ≤ X → 1 ≤ B → B ≤ T → 0 ≤ k_eff →
      (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ Real.log T →
      (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) →
      (∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
        ‖a (p ^ r * n)‖ ≤ k_eff ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a := fun X B k_eff a hX hB1 hBT hk' hXl hke hsm hrec =>
    (hBFM_raw hRH X T B k_eff a hX (le_trans (le_max_left _ _) hT) hB1 hBT hk' hXl hke hsm hrec).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left C₁ C₂) hTpos.le) hLT.le) (dirichletPolyDiag_nonneg X a))
  have hHom : ∀ (X m : ℕ) (a : ℕ → ℂ),
      2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a := fun X m a hX hXl hhom =>
    (hHom_raw hRH X m T a hX (le_trans (le_max_right _ _) hT) hXl hhom).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right C₁ C₂) hTpos.le) hLT.le) (dirichletPolyDiag_nonneg X a))
  -- Step 1: Bound `M_hor_subset` pointwise by `genHarperMajorantTotal ... ρ` and extend sum to `zerosFinset T`
  have hM_le_tot : M_hor_subset k T (alpha0 T) S ≤
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        genHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε K T ρ := by
    unfold M_hor_subset
    have hpt : ∀ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S),
        (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
        (Zeta23.zeroMult ρ : ℝ) *
          genHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε K T ρ := by
      intro ρ hρ
      obtain ⟨hZ, hmem⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hnt, hγ_gt, _⟩ := mem_zerosFinset_iff.mp hZ
      have hα_pos : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
      have hζ_pos : 0 < ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ :=
        norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith only [hγ_gt, hTpos]))
      have hpow_eq : ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
          Real.exp (2 * k * W_delta (alpha0 T) ρ.im) := by
        rw [Real.rpow_def_of_pos hζ_pos, MicroWindow.SeamC.W_delta_eq_neg_log]
        congr 1; ring
      have hρ_eq : (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ := by
        have h := eq_half_add_im_I_of_RH hRH hnt
        have hc : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
        rw [hc]; exact h.symm
      have hpt_bd := gen_harper_pointwise_majorant (ε := ε) hk hC2_le hC2 hCconst hβ hβ1 hr1 hr2 hA1 hMw1 hlam0 hlam1
        hβ_small hT1000 hL2_64 hL_ratio hβ0_le hβmin_le hx_min_4 hCconst_le (by linarith only [hV0_64, hC2]) hVmax_big
        hsmall_sp hm0_le hMw (hBFH_S ρ hZ hmem)
      rw [hρ_eq] at hpt_bd
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_left hpt_bd (Nat.cast_nonneg _)
    exact (Finset.sum_le_sum hpt).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ρ _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (genHarperMajorantTotal_nonneg hβ hr1 hA1 hMw1 ρ))
  -- Step 2: Split total majorant sum into Regions 1, 2, 3, 4
  set C_k := Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2)
  set E_K := Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + S_var))
  set E_bfh := Real.exp (2 * k * (C₂_bfh / β_K + C_const))
  have hsplit : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        genHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε K T ρ =
      E_bfh * (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        genSqMajorantAt k β_K r A_step M_w lam ε K T K ρ) +
      (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
            genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ρ *
            (‖genF β_K r lam K T ℓ j ρ‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j))) +
      (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ ℓ ∈ Finset.range (K + 1),
          Real.exp (2 * k * genV0 C₂_grid β_K r K) *
            (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
              (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
                (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) ρ‖ ^ 2 /
              (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0)))) +
      (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        genReg4Majorant k C₂_grid β_K r lam K T ρ) := by
    have hpt : ∀ ρ ∈ zerosFinset T,
        (Zeta23.zeroMult ρ : ℝ) * genHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε K T ρ =
        E_bfh * ((Zeta23.zeroMult ρ : ℝ) * genSqMajorantAt k β_K r A_step M_w lam ε K T K ρ) +
        (Zeta23.zeroMult ρ : ℝ) * (∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
            genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ρ *
            (‖genF β_K r lam K T ℓ j ρ‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j)) +
        (Zeta23.zeroMult ρ : ℝ) * (∑ ℓ ∈ Finset.range (K + 1),
          Real.exp (2 * k * genV0 C₂_grid β_K r K) *
            (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
              (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
                (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) ρ‖ ^ 2 /
              (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0))) +
        (Zeta23.zeroMult ρ : ℝ) * genReg4Majorant k C₂_grid β_K r lam K T ρ := fun ρ _ => by
      dsimp only [genHarperMajorantTotal, E_bfh]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hR1 : E_bfh * (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        genSqMajorantAt k β_K r A_step M_w lam ε K T K ρ) ≤
      4 * C_bfm * C_k * E_bfh * T * L_T T * E_K := by
    have h1 := gen_eval_sqMajorantAt_le (ℓ := K) hCbfm hk hβ hβ1 hr1 hr2 hA1 hMw1 hlam0 hε0 hε4 hSvar0 hβ_hi
      hT1000 hL2_big hSvar_le hx0_4 hx0_sp hsmall_sp hElen0 hElen1 hSmallLen hlogT_big hXlen_T hkeff_prod
      hkeff_logT hMw (hSvar_all K le_rfl) le_rfl hBFM hHom
    rw [genCutoff, genBeta_last] at h1
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
  have hR2_raw := gen_eval_region2_le (C_const := C_const) hCbfm hk hC2 hβ hβ1 hr1 hr2 hA1 hMw1 hlam0 hε0 hε4 hSvar0 hβ_hi hβ_small
    hA_step hT1000 hL2_big hSvar_le hx0_e4 hlog_x0 hx0_sp hsmall_sp hElen0 hElen1 hSmallLen hlogT_big hXlen_T
    hkeff_prod hkeff_logT hMw hSvar_all hBFM hHom
  have hCconst_le_bfh : Real.exp (2 * k * C_const) ≤ E_bfh :=
    Real.exp_le_exp.mpr (by have : 0 ≤ C₂_bfh / β_K := div_nonneg hC2bfh0 hβ.le; nlinarith only [hk, this])
  have hR2 : 8 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T * E_K ≤
      8 * C_bfm * C_k * E_bfh * T * L_T T * E_K := by
    have hnn1 : 0 ≤ 8 * C_bfm * C_k := mul_nonneg (mul_nonneg (by norm_num) hCbfm.le) (Real.exp_pos _).le
    have hnn2 : 0 ≤ T * L_T T * E_K := mul_nonneg (mul_nonneg hTpos.le hLT.le) (Real.exp_pos _).le
    calc 8 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T * E_K
        = (8 * C_bfm * C_k) * Real.exp (2 * k * C_const) * (T * L_T T * E_K) := by ring
      _ ≤ (8 * C_bfm * C_k) * E_bfh * (T * L_T T * E_K) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCconst_le_bfh hnn1) hnn2
      _ = 8 * C_bfm * C_k * E_bfh * T * L_T T * E_K := by ring
  have hR3 := gen_eval_region3_le (A_step := A_step) hCbfm hk hC2 hMw1 hβ hβ1 hr1 hlam0 hε0 hε4 hβ_hi
    hc0 hc_small hT1000 hL2_64 hx0_4 hβ0_cβ hXlen_T hK_exp hMw hHom
  have hR4 := gen_eval_region4_le hCbfm hk hC2 hMw1 hβ hβ1 hr1 hlam0 hε0 hε4 hT1000 hL2_64
    hβmin_le hx_min_4 hV0_64 hXlen_T hreg4_small hMw hHom
  have h1_le_fac : 1 ≤ C_k * E_bfh * E_K := by
    have hxK4 : 4 ≤ T ^ β_K := hx0_4.trans (Real.rpow_le_rpow_of_exponent_le hT1 (genBeta_le_top hβ hr1 K 0))
    have hll_pos : 0 < Real.log (Real.log (T ^ β_K)) := Real.log_pos (by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hxK4)
      rwa [Real.log_exp] at h2)
    have h1 : 1 ≤ C_k := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ E_bfh := Real.one_le_exp (mul_nonneg (by positivity) (add_nonneg (div_nonneg hC2bfh0 hβ.le) hCconst))
    have h3 : 1 ≤ E_K := Real.one_le_exp (mul_nonneg (sq_nonneg k) (by linarith only [hll_pos, hSvar0]))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hR34 : 3 * (C_bfm * T * L_T T) ≤ 3 * C_bfm * C_k * E_bfh * T * L_T T * E_K := by
    have hCTL3 : 0 ≤ 3 * (C_bfm * T * L_T T) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hCbfm.le hTpos.le) hLT.le)
    calc 3 * (C_bfm * T * L_T T) = 1 * (3 * (C_bfm * T * L_T T)) := (one_mul _).symm
      _ ≤ (C_k * E_bfh * E_K) * (3 * (C_bfm * T * L_T T)) := mul_le_mul_of_nonneg_right h1_le_fac hCTL3
      _ = 3 * C_bfm * C_k * E_bfh * T * L_T T * E_K := by ring
  have hsum15 : M_hor_subset k T (alpha0 T) S ≤ 15 * C_bfm * C_k * E_bfh * T * L_T T * E_K := by
    rw [hsplit] at hM_le_tot
    linarith only [hM_le_tot, hR1, hR2_raw, hR2, hR3, hR4, hR34]
  have hEK_le : E_K ≤ Real.exp (k ^ 2 * S_var) * (2 * β_K) ^ (k ^ 2) * (L_T T) ^ (k ^ 2) := by
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith only [hT1000])
    have hlog_xK : Real.log (T ^ β_K) = β_K * Real.log T := Real.log_rpow hTpos β_K
    have hlog_le : Real.log T ≤ 2 * L_T T := by linarith [half_log_le_L_T (by linarith only [hT1000] : 100 ≤ T)]
    have hprod_le : β_K * Real.log T ≤ (2 * β_K) * L_T T := by nlinarith only [hβ, hlog_le]
    have hEK_split : E_K = Real.exp (k ^ 2 * S_var) * (β_K * Real.log T) ^ (k ^ 2) := by
      dsimp only [E_K]
      rw [hlog_xK, mul_add, Real.exp_add, mul_comm, Real.rpow_def_of_pos (mul_pos hβ hlogT_pos)]
      congr 2; ring
    rw [hEK_split, mul_assoc, ← Real.mul_rpow (by linarith only [hβ]) hLT.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos hβ hlogT_pos).le hprod_le (sq_nonneg k)) (Real.exp_pos _).le
  have hLT_pow : L_T T * (L_T T) ^ (k ^ 2) = (L_T T) ^ (1 + k ^ 2) := by
    rw [Real.rpow_add hLT, Real.rpow_one]
  have hpre15_nn : 0 ≤ 15 * C_bfm * C_k * E_bfh * T * L_T T :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbfm.le) (Real.exp_pos _).le)
      (Real.exp_pos _).le) hTpos.le) hLT.le
  calc M_hor_subset k T (alpha0 T) S
      ≤ (15 * C_bfm * C_k * E_bfh * T * L_T T) * E_K := hsum15
    _ ≤ (15 * C_bfm * C_k * E_bfh * T * L_T T) * (Real.exp (k ^ 2 * S_var) * (2 * β_K) ^ (k ^ 2) * (L_T T) ^ (k ^ 2)) :=
        mul_le_mul_of_nonneg_left hEK_le hpre15_nn
    _ = 15 * C_bfm * C_k * (E_bfh * Real.exp (k ^ 2 * S_var)) * (2 * β_K) ^ (k ^ 2) * T * (L_T T * (L_T T) ^ (k ^ 2)) := by ring
    _ = 15 * C_bfm * C_k * Real.exp (2 * k * (C₂_bfh / β_K + C_const) + k ^ 2 * S_var) *
          (2 * β_K) ^ (k ^ 2) * T * (L_T T) ^ (1 + k ^ 2) := by rw [← Real.exp_add, hLT_pow]

/-- **Master General-`(k, λ, C₂, M_w, β_K, r, ε)` Negative Moment Theorem (`gen_harper_J_neg_subset_bound`):**
Composes `B25MultiscaleBulk.J_neg_subset_le_M_hor_B2` with `gen_harper_M_hor_subset_bound` to bound
`J_neg_subset k T S` for ANY subset `S ⊆ B_2 T C_0` with the exact `(L_T T)^{(k - 1)²}` power! -/
theorem gen_harper_J_neg_subset_bound :
    ∃ C_bfm T_bfm : ℝ, 0 < C_bfm ∧ 1000 ≤ T_bfm ∧
      ∀ {k C₀ C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε c_β S_var T : ℝ} {K : ℕ} {S : Set ℂ},
        RiemannHypothesis →
        0 < k → 1 ≤ C₀ → S ⊆ B_2 T C₀ →
        0 ≤ C₂_bfh → C₂_bfh ≤ C₂_grid → 1 ≤ C₂_grid → 0 ≤ C_const →
        0 < β_K → β_K ≤ 1 → 1 < r → r ≤ 2 → 1 ≤ A_step → 1 ≤ M_w →
        0 < lam → lam ≤ 1 → 0 < ε → ε ≤ 1 / 4 → 0 ≤ S_var →
        β_K ≤ ε / 16 → β_K ≤ (r - 1) ^ 2 / 4 →
        2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-2 * (k * C₂_grid * r + 2) / (1 - 2 * ε)) →
        0 < c_β → c_β ≤ Real.exp (-(32 * k * C₂_grid + 16)) →
        T_bfm ≤ T →
        max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T →
        S_var ≤ L_2 T →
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
        2 * L_2 T + 4 ≤ (ε / 2) * Real.log T →
        4 * k * M_w * β_K ≤ 1 →
        (2 * k * M_w) * (Real.log 4 + 4) + 100 * (2 * k * M_w) ^ 2 * Real.exp (k * M_w) ≤ (1 / 2) * Real.log T →
        ((K + 1 : ℕ) : ℝ) ≤ Real.exp (4 / genBeta β_K r K 0) →
        8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) ≤ Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) →
        (∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) →
        (∀ i ≤ K, ∑ p ∈ primeSet (genCutoff β_K r K T i),
          ‖c_prime (genCutoff β_K r K T i) (shiftDelta T lam (genBeta β_K r K i)) p‖ ^ 2 / (p : ℝ) ≤
            Real.log (Real.log (genCutoff β_K r K T i)) + S_var) →
        (∀ ρ ∈ zerosFinset T, ρ ∈ S → ∀ β : ℝ, genBetaMin lam T ≤ β → β ≤ β_K →
          W_delta (alpha0 T) ρ.im ≤
            (P_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) +
             Q_sq_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)).re +
              C₂_bfh / β + C_const) →
        J_neg_subset k T S ≤
          (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
            (15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
              Real.exp (2 * k * (C₂_bfh / β_K + C_const) + k ^ 2 * S_var) *
              (2 * β_K) ^ (k ^ 2)) * T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨C_bfm, T_bfm, hCbfm, hTbfm, hM⟩ := gen_harper_M_hor_subset_bound
  refine ⟨C_bfm, T_bfm, hCbfm, hTbfm, ?_⟩
  intro k C₀ C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε c_β S_var T K S hRH
    hk hC₀ hSB2 hC2bfh0 hC2_le hC2 hCconst hβ hβ1 hr1 hr2 hA1 hMw1 hlam0 hlam1 hε0 hε4 hSvar0
    hβ_hi hβ_small hA_step hc0 hc_small hT hL2_big hSvar_le hL_ratio hβ0_cβ hβmin_le
    hx_min_e4 hlog_x0 hx0_sp hsmall_sp hm0_le hCconst_le hV0_64 hVmax_big hElen0 hElen1
    hSmallLen hlogT_big hXlen_T hkeff_prod hkeff_logT hK_exp hreg4_small hMw hSvar_all hBFH_S
  have hT1000 : 1000 ≤ T := le_trans hTbfm hT
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hJ := J_neg_subset_le_M_hor_B2 hRH hk hC₀ hT1000 hSB2
  have hMb := hM hRH hk hC2bfh0 hC2_le hC2 hCconst hβ hβ1 hr1 hr2 hA1 hMw1 hlam0 hlam1 hε0 hε4 hSvar0
    hβ_hi hβ_small hA_step hc0 hc_small hT hL2_big hSvar_le hL_ratio hβ0_cβ hβmin_le
    hx_min_e4 hlog_x0 hx0_sp hsmall_sp hm0_le hCconst_le hV0_64 hVmax_big hElen0 hElen1
    hSmallLen hlogT_big hXlen_T hkeff_prod hkeff_logT hK_exp hreg4_small hMw hSvar_all hBFH_S
  have hLT_comb : (L_T T) ^ (-(2 * k)) * (L_T T) ^ (1 + k ^ 2) = (L_T T) ^ ((k - 1) ^ 2) := by
    rw [← Real.rpow_add hLT]; congr 1; ring
  have hpre_nn : 0 ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith only [hC₀]) _))
      (Real.rpow_nonneg hLT.le _)
  calc J_neg_subset k T S
      ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) *
          M_hor_subset k T (alpha0 T) S := hJ
    _ ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) *
          (15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
            Real.exp (2 * k * (C₂_bfh / β_K + C_const) + k ^ 2 * S_var) *
            (2 * β_K) ^ (k ^ 2) * T * (L_T T) ^ (1 + k ^ 2)) :=
        mul_le_mul_of_nonneg_left hMb hpre_nn
    _ = (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
          (15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
            Real.exp (2 * k * (C₂_bfh / β_K + C_const) + k ^ 2 * S_var) *
            (2 * β_K) ^ (k ^ 2)) * T * ((L_T T) ^ (-(2 * k)) * (L_T T) ^ (1 + k ^ 2)) := by ring
    _ = _ := by rw [hLT_comb]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: universal `(C_bfm, T_bfm)` exist with `0 < C_bfm` and `1000 ≤ T_bfm`. -/
example : ∃ C_bfm T_bfm : ℝ, 0 < C_bfm ∧ 1000 ≤ T_bfm := by
  obtain ⟨C, T, hC, hT, _⟩ := gen_harper_J_neg_subset_bound
  exact ⟨C, T, hC, hT⟩

end MultiscaleBulk.OptLambda
