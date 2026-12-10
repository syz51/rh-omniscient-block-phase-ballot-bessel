/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperEvalReg2

/-!
# Paper B2-5 Wave 2A — Regions 3 & 4 (`S(0)`) Homogeneous Evaluations & Large-`T` Helper (`GenHarperEvalReg34`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) homogeneous `BFM`
evaluations for Region 3 (`S(0)` small-`G`, `gen_eval_region3_le`) and Region 4 (`S(0)` large-`G`,
`gen_eval_region4_le`), plus `genHarperMajorantTotal_nonneg` and the reusable asymptotic threshold
extractor `exists_large_T_for_harper`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg Z_lam_anti W_delta)

namespace MultiscaleBulk.OptLambda

noncomputable section

/-! ## 1. Region 3 (`S(0)` Small-`G`) Evaluation -/

/-- **Region 3 (`S(0)` Small-`G`) Evaluation (`gen_eval_region3_le`):**
Purely homogeneous `blockHomCoeff` evaluation over `ℓ ∈ range (K + 1)`. -/
theorem gen_eval_region3_le
    {C_bfm k C₂_grid M_w β_K r ε A_step c_β lam T : ℝ} {K : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hC2 : 1 ≤ C₂_grid) (hMw1 : 1 ≤ M_w)
    (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hlam : 0 < lam)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hβ_hi : β_K ≤ ε / 16)
    (hc0 : 0 < c_β) (hc_small : c_β ≤ Real.exp (-(32 * k * C₂_grid + 16)))
    (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T) (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hβ0_le : genBeta β_K r K 0 ≤ c_β / (L_2 T) ^ 2)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hK_exp : ((K + 1 : ℕ) : ℝ) ≤ Real.exp (4 / genBeta β_K r K 0))
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hHom : ∀ (X m : ℕ) (a : ℕ → ℂ),
      2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a) :
    ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ ℓ ∈ Finset.range (K + 1),
          Real.exp (2 * k * genV0 C₂_grid β_K r K) *
            (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
              (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
                (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) ρ‖ ^ 2 /
              (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0))) ≤
      C_bfm * T * L_T T := by
  set m_0 := genM β_K r ε K 0
  set X_0 := ⌊genCutoff β_K r K T 0⌋₊ ^ m_0
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hβ0_pos : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
  have hA0_eq : genA β_K r A_step M_w K 0 = genA β_K r 1 M_w K 0 := rfl
  have hA0_pos : 0 < genA β_K r A_step M_w K 0 := by dsimp only [genA]; positivity
  have hm0_ge1 : 1 ≤ m_0 := by
    dsimp only [m_0, genM]
    have hβ0_le16 : genBeta β_K r K 0 ≤ 1 / 64 := (genBeta_le_top hβ hr1 K 0).trans (by linarith)
    exact Nat.le_floor ((one_le_div hβ0_pos).mpr (by linarith))
  have hX0_2 : 2 ≤ X_0 := by
    have hfl : 4 ≤ ⌊genCutoff β_K r K T 0⌋₊ := Nat.le_floor (by norm_num; linarith)
    calc 2 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m_0 := Nat.pow_le_pow_right (by norm_num) hm0_ge1
      _ ≤ ⌊genCutoff β_K r K T 0⌋₊ ^ m_0 := Nat.pow_le_pow_left hfl m_0
  have hX0_le : (X_0 : ℝ) ≤ T ^ (1 - ε / 2) :=
    (genBlock_hom_len_le hβ hr1 hε4 hT).trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))
  have hX0_l := bfm_Xlen_of_rpow (by omega) hT hε0 hε4 hX0_le hXlen_T
  have hswap : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ ℓ ∈ Finset.range (K + 1),
          Real.exp (2 * k * genV0 C₂_grid β_K r K) *
            (‖dirichletPolyAt X_0 (blockHomCoeff (genBlock β_K r K T 0) m_0
              (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) ρ‖ ^ 2 /
              (genA β_K r A_step M_w K 0) ^ (2 * m_0))) =
      ∑ ℓ ∈ Finset.range (K + 1),
        Real.exp (2 * k * genV0 C₂_grid β_K r K) / (genA β_K r A_step M_w K 0) ^ (2 * m_0) *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt X_0 (blockHomCoeff (genBlock β_K r K T 0) m_0
              (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) ρ‖ ^ 2 := by
    calc _ = ∑ ρ ∈ zerosFinset T, ∑ ℓ ∈ Finset.range (K + 1),
            (Zeta23.zeroMult ρ : ℝ) * (Real.exp (2 * k * genV0 C₂_grid β_K r K) *
              (‖dirichletPolyAt X_0 (blockHomCoeff (genBlock β_K r K T 0) m_0
                (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) ρ‖ ^ 2 /
                (genA β_K r A_step M_w K 0) ^ (2 * m_0))) :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ ℓ ∈ Finset.range (K + 1), ∑ ρ ∈ zerosFinset T, _ := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [hswap]
  have hterm : ∀ ℓ ∈ Finset.range (K + 1),
      Real.exp (2 * k * genV0 C₂_grid β_K r K) / (genA β_K r A_step M_w K 0) ^ (2 * m_0) *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt X_0 (blockHomCoeff (genBlock β_K r K T 0) m_0
            (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) ρ‖ ^ 2 ≤
      C_bfm * T * L_T T * Real.exp (-4 / genBeta β_K r K 0) := by
    intro ℓ _
    have hbfm := hHom X_0 m_0
      (blockHomCoeff (genBlock β_K r K T 0) m_0
        (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ))))
      hX0_2 hX0_l (fun n hne => by unfold blockHomCoeff; simp [hne])
    have hdiag1 := dirichletPolyDiag_blockHom_le (P := genBlock β_K r K T 0) (genBlock_prime β_K r K T 0)
      m_0 X_0 (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))
      (genBlock_smooth_trunc hβ hr1 hT K hx0 (fun _ => m_0) 0)
    have hvar := genBlock0_diag_le (ℓ := ℓ) hβ hβ1 hr1 hlam hMw1 hT hL2 (by linarith) hMw
    have hfac : (Nat.factorial m_0 : ℝ) ≤ (m_0 : ℝ) ^ m_0 := by exact_mod_cast Nat.factorial_le_pow m_0
    have hsum_nn : 0 ≤ ∑ p ∈ genBlock β_K r K T 0,
        ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hdiag_le : dirichletPolyDiag X_0 (blockHomCoeff (genBlock β_K r K T 0) m_0
          (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) ≤
        ((m_0 : ℝ) * (2 * M_w ^ 2 * L_2 T)) ^ m_0 := by
      rw [mul_pow]
      exact hdiag1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn hvar m_0)
        (pow_nonneg hsum_nn m_0) (pow_nonneg (Nat.cast_nonneg _) m_0))
    have hdec := gen_block0_chebyshev_decay_le hk hC2 hMw1 hβ hr1 hε0 hε4 hβ_hi hc0 hc_small hT hβ0_le
    have hV0_eq : 2 * k * genV0 C₂_grid β_K r K = 8 * k * C₂_grid / genBeta β_K r K 0 := by
      unfold genV0; ring
    have hpre_nn : 0 ≤ Real.exp (2 * k * genV0 C₂_grid β_K r K) / (genA β_K r A_step M_w K 0) ^ (2 * m_0) :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg hA0_pos.le _)
    have hCTL_nn : 0 ≤ C_bfm * T * L_T T := mul_nonneg (mul_nonneg hCbfm.le hTpos.le) hLT.le
    calc _ ≤ (Real.exp (2 * k * genV0 C₂_grid β_K r K) / (genA β_K r A_step M_w K 0) ^ (2 * m_0)) *
          (C_bfm * T * L_T T * ((m_0 : ℝ) * (2 * M_w ^ 2 * L_2 T)) ^ m_0) :=
          mul_le_mul_of_nonneg_left (hbfm.trans (mul_le_mul_of_nonneg_left hdiag_le hCTL_nn)) hpre_nn
      _ = (C_bfm * T * L_T T) * (Real.exp (8 * k * C₂_grid / genBeta β_K r K 0) *
          (((m_0 : ℝ) * (2 * M_w ^ 2 * L_2 T)) / (genA β_K r 1 M_w K 0) ^ 2) ^ m_0) := by
          rw [hV0_eq, hA0_eq, div_pow, ← pow_mul]; ring
      _ ≤ (C_bfm * T * L_T T) * Real.exp (-4 / genBeta β_K r K 0) :=
          mul_le_mul_of_nonneg_left hdec hCTL_nn
  have hK_prod : ((K + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K 0) ≤ 1 := by
    calc ((K + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K 0)
        ≤ Real.exp (4 / genBeta β_K r K 0) * Real.exp (-4 / genBeta β_K r K 0) :=
          mul_le_mul_of_nonneg_right hK_exp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show 4 / genBeta β_K r K 0 + -4 / genBeta β_K r K 0 = 0 by ring, Real.exp_zero]
  have hCTL_nn : 0 ≤ C_bfm * T * L_T T := mul_nonneg (mul_nonneg hCbfm.le hTpos.le) hLT.le
  calc _ ≤ ∑ _ℓ ∈ Finset.range (K + 1), C_bfm * T * L_T T * Real.exp (-4 / genBeta β_K r K 0) :=
        Finset.sum_le_sum hterm
    _ = ((K + 1 : ℕ) : ℝ) * (C_bfm * T * L_T T * Real.exp (-4 / genBeta β_K r K 0)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (C_bfm * T * L_T T) * (((K + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K 0)) := by ring
    _ ≤ (C_bfm * T * L_T T) * 1 := mul_le_mul_of_nonneg_left hK_prod hCTL_nn
    _ = C_bfm * T * L_T T := mul_one _

/-! ## 2. Region 4 (`S(0)` Large-`G`) Evaluation -/

/-- Helper: per-slice `n` bound for Region 4 (`P` + `Q` homogeneous terms). -/
private lemma gen_eval_reg4_slice
    {C_bfm k C₂_grid M_w β_K r ε lam T : ℝ} {K n : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hC2 : 1 ≤ C₂_grid) (hMw1 : 1 ≤ M_w)
    (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hlam : 0 < lam)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hβmin_le : genBetaMin lam T ≤ genBeta β_K r K 0)
    (hx_min : 4 ≤ T ^ genBetaMin lam T)
    (hV0_ge : 64 * C₂_grid ≤ genV0 C₂_grid β_K r K)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hreg4_small : 8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) ≤
      Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)))
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hn : n ∈ Finset.Icc (Nat.floor (genV0 C₂_grid β_K r K)) (Nat.ceil (genVMax C₂_grid lam T)))
    (hHom : ∀ (X m : ℕ) (a : ℕ → ℂ),
      2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a) :
    let βn := genReg4Beta C₂_grid n
    let xn := T ^ βn
    let δn := shiftDelta T lam βn
    let mp := genReg4MP C₂_grid n
    let mq := genReg4MQ C₂_grid n
    Real.exp (2 * k * ((n : ℝ) + 1)) *
      ((∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) ρ‖ ^ 2) /
          ((n : ℝ) / 4) ^ (2 * mp) +
       (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) ρ‖ ^ 2) /
          ((n : ℝ) / 4) ^ (2 * mq)) ≤
      2 * C_bfm * T * L_T T * Real.exp (-(n : ℝ)) := by
  intro βn xn δn mp mq
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
  have hTpos : 0 < T := by linarith only [hT]
  have hT1 : (1 : ℝ) ≤ T := by linarith only [hT]
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hβmin_pos : 0 < genBetaMin lam T := genBetaMin_pos hlam hT
  have hCTL_nn : 0 ≤ C_bfm * T * L_T T := mul_nonneg (mul_nonneg hCbfm.le hTpos.le) hLT.le
  have hn_ge_half : genV0 C₂_grid β_K r K / 2 ≤ (n : ℝ) := by
    have h1 : genV0 C₂_grid β_K r K - 1 ≤ (Nat.floor (genV0 C₂_grid β_K r K) : ℝ) := (Nat.sub_one_lt_floor _).le
    have h2 : (Nat.floor (genV0 C₂_grid β_K r K) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
    linarith only [h1, h2, hV0_ge, hC2]
  have hn_32 : 32 * C₂_grid ≤ (n : ℝ) := by linarith only [hn_ge_half, hV0_ge]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_32, hC2]
  have hβn_pos : 0 < βn := div_pos (by linarith only [hC2]) (by linarith only [hn_pos])
  have hβn_le1 : βn ≤ 1 := (div_le_one (by linarith only [hn_pos])).mpr (by linarith only [hn_32, hC2])
  have hβmin_le_βn : genBetaMin lam T ≤ βn := by
    have hVmax_ge2 : 2 ≤ genVMax C₂_grid lam T := by
      unfold genVMax
      have h1 : genBetaMin lam T ≤ 1 := hβmin_le.trans ((genBeta_le_top hβ hr1 K 0).trans hβ1)
      rw [le_div_iff₀ hβmin_pos]; linarith only [h1, hC2]
    have hn_le_max : (n : ℝ) ≤ genVMax C₂_grid lam T + 1 := by
      have h1 : (n : ℝ) ≤ (Nat.ceil (genVMax C₂_grid lam T) : ℝ) := by exact_mod_cast hn_hi
      have h2 : (Nat.ceil (genVMax C₂_grid lam T) : ℝ) < genVMax C₂_grid lam T + 1 :=
        Nat.ceil_lt_add_one (by linarith only [hVmax_ge2])
      linarith only [h1, h2]
    have h3 : ((n : ℝ) + 1) / 2 ≤ 2 * C₂_grid / genBetaMin lam T := by
      unfold genVMax at hVmax_ge2 hn_le_max; linarith only [hVmax_ge2, hn_le_max]
    have h4 := (le_div_iff₀ hβmin_pos).mp h3
    dsimp only [βn]; unfold genReg4Beta; rw [le_div_iff₀ (by linarith only [hn_pos])]; linarith only [h4]
  have hxn4 : 4 ≤ xn := hx_min.trans (Real.rpow_le_rpow_of_exponent_le hT1 hβmin_le_βn)
  have hxn_leT : xn ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 hβn_le1).trans_eq (Real.rpow_one T)
  have hmp_ge : (n : ℝ) / (16 * C₂_grid) ≤ (mp : ℝ) := by
    dsimp only [mp, genReg4MP]
    have h1 := (Nat.sub_one_lt_floor ((n : ℝ) / (8 * C₂_grid))).le
    have h2 : (2 : ℝ) ≤ (n : ℝ) / (16 * C₂_grid) := (le_div_iff₀ (by linarith only [hC2])).mpr (by linarith only [hn_32])
    have hrew : (n : ℝ) / (8 * C₂_grid) = 2 * ((n : ℝ) / (16 * C₂_grid)) := by ring
    linarith only [h1, h2, hrew]
  have hmq_ge : (n : ℝ) / (32 * C₂_grid) ≤ (mq : ℝ) := by
    dsimp only [mq, genReg4MQ]
    have h1 := (Nat.sub_one_lt_floor ((n : ℝ) / (16 * C₂_grid))).le
    have h2 : (1 : ℝ) ≤ (n : ℝ) / (32 * C₂_grid) := (le_div_iff₀ (by linarith only [hC2])).mpr (by linarith only [hn_32])
    have hrew : (n : ℝ) / (16 * C₂_grid) = 2 * ((n : ℝ) / (32 * C₂_grid)) := by ring
    linarith only [h1, h2, hrew]
  have hmp_le : (mp : ℝ) ≤ (n : ℝ) / (8 * C₂_grid) := Nat.floor_le (div_nonneg hn_pos.le (by linarith only [hC2]))
  have hmq_le : (mq : ℝ) ≤ (n : ℝ) / (16 * C₂_grid) := Nat.floor_le (div_nonneg hn_pos.le (by linarith only [hC2]))
  have hmp1 : 1 ≤ mp := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) / (16 * C₂_grid) := (le_div_iff₀ (by linarith only [hC2])).mpr (by linarith only [hn_32])
    exact_mod_cast (by linarith only [hmp_ge, h2] : (1 : ℝ) ≤ (mp : ℝ))
  have hmq1 : 1 ≤ mq := by
    have h2 : (1 : ℝ) ≤ (n : ℝ) / (32 * C₂_grid) := (le_div_iff₀ (by linarith only [hC2])).mpr (by linarith only [hn_32])
    exact_mod_cast (by linarith only [hmq_ge, h2] : (1 : ℝ) ≤ (mq : ℝ))
  have hfl4 : 4 ≤ ⌊xn⌋₊ := Nat.le_floor (by norm_num; linarith only [hxn4])
  have hXp_2 : 2 ≤ ⌊xn⌋₊ ^ mp :=
    le_trans (by norm_num : 2 ≤ 4 ^ 1) ((Nat.pow_le_pow_right (by norm_num) hmp1).trans (Nat.pow_le_pow_left hfl4 mp))
  have hXq_2 : 2 ≤ ⌊xn⌋₊ ^ mq :=
    le_trans (by norm_num : 2 ≤ 4 ^ 1) ((Nat.pow_le_pow_right (by norm_num) hmq1).trans (Nat.pow_le_pow_left hfl4 mq))
  have hXp_le : ((⌊xn⌋₊ ^ mp : ℕ) : ℝ) ≤ T ^ (1 - ε / 2) := by
    rw [Nat.cast_pow]
    calc (⌊xn⌋₊ : ℝ) ^ mp ≤ xn ^ mp := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith only [hxn4])) mp
      _ = T ^ (βn * (mp : ℝ)) := by dsimp only [xn]; rw [Real.rpow_mul hTpos.le, Real.rpow_natCast]
      _ ≤ T ^ (1 - ε / 2) := by
          apply Real.rpow_le_rpow_of_exponent_le hT1
          have h1 := mul_le_mul_of_nonneg_left hmp_le hβn_pos.le
          have h2 : βn * ((n : ℝ) / (8 * C₂_grid)) = (n : ℝ) / (2 * ((n : ℝ) + 1)) := by
            dsimp only [βn]; unfold genReg4Beta
            field_simp [(show C₂_grid ≠ 0 by linarith only [hC2]), (show (n : ℝ) + 1 ≠ 0 by linarith only [hn_pos])]; ring
          have h3 : (n : ℝ) / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by linarith only [hn_pos]) two_pos]; linarith only [hn_pos]
          linarith only [h1, h2, h3, hε4]
  have hXq_le : ((⌊xn⌋₊ ^ mq : ℕ) : ℝ) ≤ T ^ (1 - ε / 2) := by
    have hmq_le_mp : mq ≤ mp := Nat.floor_mono (div_le_div_of_nonneg_left hn_pos.le (by linarith only [hC2]) (by linarith only [hC2]))
    exact (by exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ ⌊xn⌋₊) hmq_le_mp :
      ((⌊xn⌋₊ ^ mq : ℕ) : ℝ) ≤ ((⌊xn⌋₊ ^ mp : ℕ) : ℝ)).trans hXp_le
  have hP_bfm := hHom _ mp (blockHomCoeff (primeSet xn) mp (c_prime xn δn))
    hXp_2 (bfm_Xlen_of_rpow (by omega) hT hε0 hε4 hXp_le hXlen_T)
    (fun m hne => by unfold blockHomCoeff; simp [hne])
  have hQ_bfm := hHom _ (2 * mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn))
    hXq_2 (bfm_Xlen_of_rpow (by omega) hT hε0 hε4 hXq_le hXlen_T) sqHomCoeff_homogeneous
  have hP_var : ∑ p ∈ primeSet xn, ‖c_prime xn δn p‖ ^ 2 / (p : ℝ) ≤ 2 * M_w ^ 2 * L_2 T := by
    have hterm_p : ∀ p ∈ primeSet xn, ‖c_prime xn δn p‖ ^ 2 / (p : ℝ) ≤ M_w ^ 2 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime xn p hp
      have hpx : (p : ℝ) ≤ xn :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊xn⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith only [hxn4]))
      have hc := norm_c_prime_le hT hlam hβn_pos (by linarith only [hxn4]) hpr hpx hMw
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (Nat.cast_nonneg _)
    have hmert := sum_inv_prime_le (by linarith only [hxn4] : 2 ≤ xn)
    change ∑ p ∈ primeSet xn, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log xn) + 64 at hmert
    have hll : Real.log (Real.log xn) ≤ L_2 T :=
      Real.log_le_log (Real.log_pos (by linarith only [hxn4])) (Real.log_le_log (by linarith only [hxn4]) hxn_leT)
    calc _ ≤ ∑ p ∈ primeSet xn, M_w ^ 2 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm_p
      _ = M_w ^ 2 * ∑ p ∈ primeSet xn, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ M_w ^ 2 * (L_2 T + 64) := mul_le_mul_of_nonneg_left (by linarith only [hmert, hll]) (sq_nonneg _)
      _ ≤ 2 * M_w ^ 2 * L_2 T := by nlinarith only [hL2, sq_nonneg M_w]
  have hQ_var : ∑ p ∈ primeSet (Real.sqrt xn), ‖c_primeSq xn δn p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 2 * M_w ^ 2 * L_2 T := by
    have hterm_q : ∀ p ∈ primeSet (Real.sqrt xn),
        ‖c_primeSq xn δn p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ M_w ^ 2 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hpx : (p : ℝ) ^ 2 ≤ xn := by
        have h1 : (p : ℝ) ≤ Real.sqrt xn :=
          (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊Real.sqrt xn⌋₊ : ℝ)).trans
            (Nat.floor_le (Real.sqrt_nonneg _))
        calc (p : ℝ) ^ 2 ≤ (Real.sqrt xn) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          _ = xn := Real.sq_sqrt (by linarith only [hxn4])
      have hc : ‖c_primeSq xn δn p‖ ≤ M_w :=
        (norm_c_primeSq_le hT hlam hβn_pos (by linarith only [hxn4]) hpr hpx hMw).trans (by linarith only [hMw1])
      have hp_le_sq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
        nlinarith only [this]
      rw [mul_one_div]
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hc 2) (by exact_mod_cast hpr.pos) hp_le_sq
    have hsqrt_ge2 : 2 ≤ Real.sqrt xn := by rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hxn4
    have hsqrt_leT : Real.sqrt xn ≤ T :=
      (by rw [Real.sqrt_le_left (by linarith only [hxn4])]; nlinarith only [hxn4] : Real.sqrt xn ≤ xn).trans hxn_leT
    have hmert := sum_inv_prime_le hsqrt_ge2
    change ∑ p ∈ primeSet (Real.sqrt xn), (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (Real.sqrt xn)) + 64 at hmert
    have hll : Real.log (Real.log (Real.sqrt xn)) ≤ L_2 T :=
      Real.log_le_log (Real.log_pos (by linarith only [hsqrt_ge2])) (Real.log_le_log (by linarith only [hsqrt_ge2]) hsqrt_leT)
    calc _ ≤ ∑ p ∈ primeSet (Real.sqrt xn), M_w ^ 2 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm_q
      _ = M_w ^ 2 * ∑ p ∈ primeSet (Real.sqrt xn), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ M_w ^ 2 * (L_2 T + 64) := mul_le_mul_of_nonneg_left (by linarith only [hmert, hll]) (sq_nonneg _)
      _ ≤ 2 * M_w ^ 2 * L_2 T := by nlinarith only [hL2, sq_nonneg M_w]
  have hML2_nn : 0 ≤ 2 * M_w ^ 2 * L_2 T := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (by linarith only [hL2])
  have hbase_small : 4 * M_w ^ 2 * L_2 T / (C₂_grid * (n : ℝ)) ≤ Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) := by
    have h1 : C₂_grid * (genV0 C₂_grid β_K r K / 2) ≤ C₂_grid * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hn_ge_half (by linarith only [hC2])
    have hrew : 4 * M_w ^ 2 * L_2 T / (C₂_grid * (genV0 C₂_grid β_K r K / 2)) =
        8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) := by
      field_simp [(show C₂_grid ≠ 0 by linarith only [hC2]), (show genV0 C₂_grid β_K r K ≠ 0 by linarith only [hV0_ge, hC2])]; ring
    have h2 : 4 * M_w ^ 2 * L_2 T / (C₂_grid * (n : ℝ)) ≤ 8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) := by
      rw [← hrew]
      exact div_le_div_of_nonneg_left (by linarith only [hML2_nn])
        (mul_pos (by linarith only [hC2]) (by linarith only [hV0_ge, hC2])) h1
    exact h2.trans hreg4_small
  have hn4_pos : (0 : ℝ) < (n : ℝ) / 4 := div_pos hn_pos (by norm_num)
  have hP_term : Real.exp (2 * k * ((n : ℝ) + 1)) *
        ((∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) ρ‖ ^ 2) /
            ((n : ℝ) / 4) ^ (2 * mp)) ≤
      C_bfm * T * L_T T * Real.exp (-(n : ℝ)) := by
    have hdiag1 := dirichletPolyDiag_blockHom_le (P := primeSet xn) (primeSet_prime xn) mp (⌊xn⌋₊ ^ mp)
      (c_prime xn δn) (fun m hsm hlen => genSmooth_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (by omega) hsm hlen)
    have hfac : (Nat.factorial mp : ℝ) ≤ (mp : ℝ) ^ mp := by exact_mod_cast Nat.factorial_le_pow mp
    have hsum_nn : 0 ≤ ∑ p ∈ primeSet xn, ‖c_prime xn δn p‖ ^ 2 / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hdiag_le : dirichletPolyDiag (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) ≤
        ((mp : ℝ) * (2 * M_w ^ 2 * L_2 T)) ^ mp := by
      rw [mul_pow]
      exact hdiag1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn hP_var mp)
        (pow_nonneg hsum_nn mp) (pow_nonneg (Nat.cast_nonneg _) mp))
    have hbase_P : ((mp : ℝ) * (2 * M_w ^ 2 * L_2 T)) / ((n : ℝ) / 4) ^ 2 ≤
        Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) := by
      have h1 := mul_le_mul_of_nonneg_right hmp_le hML2_nn
      have h2 : (((n : ℝ) / (8 * C₂_grid)) * (2 * M_w ^ 2 * L_2 T)) / ((n : ℝ) / 4) ^ 2 =
          4 * M_w ^ 2 * L_2 T / (C₂_grid * (n : ℝ)) := by
        field_simp [hn_pos.ne', (show C₂_grid ≠ 0 by linarith only [hC2])]; ring
      exact ((div_le_div_of_nonneg_right h1 (sq_nonneg _)).trans_eq h2).trans hbase_small
    have hpow_P : (((mp : ℝ) * (2 * M_w ^ 2 * L_2 T)) / ((n : ℝ) / 4) ^ 2) ^ mp ≤
        Real.exp (-(6 * k * (n : ℝ) + 4 * (n : ℝ))) := by
      refine (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hML2_nn) (sq_nonneg _)) hbase_P mp).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hc_nn : 0 ≤ 96 * k * C₂_grid + 64 * C₂_grid := by nlinarith only [hk, hC2]
      have hmul := mul_le_mul_of_nonneg_right hmp_ge hc_nn
      have hrew : (n : ℝ) / (16 * C₂_grid) * (96 * k * C₂_grid + 64 * C₂_grid) = 6 * k * (n : ℝ) + 4 * (n : ℝ) := by
        field_simp [(show C₂_grid ≠ 0 by linarith only [hC2])]; ring
      have hneg : (mp : ℝ) * -(96 * k * C₂_grid + 64 * C₂_grid) = -((mp : ℝ) * (96 * k * C₂_grid + 64 * C₂_grid)) := by ring
      linarith only [hmul, hrew, hneg]
    have hexp_P : Real.exp (2 * k * ((n : ℝ) + 1)) * Real.exp (-(6 * k * (n : ℝ) + 4 * (n : ℝ))) ≤
        Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith only [hk, hn_32, hC2]
    calc _ ≤ Real.exp (2 * k * ((n : ℝ) + 1)) *
          ((C_bfm * T * L_T T * ((mp : ℝ) * (2 * M_w ^ 2 * L_2 T)) ^ mp) / ((n : ℝ) / 4) ^ (2 * mp)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (hP_bfm.trans (mul_le_mul_of_nonneg_left hdiag_le hCTL_nn)) (pow_nonneg hn4_pos.le _)) (Real.exp_pos _).le
      _ = (C_bfm * T * L_T T) * (Real.exp (2 * k * ((n : ℝ) + 1)) *
          (((mp : ℝ) * (2 * M_w ^ 2 * L_2 T)) / ((n : ℝ) / 4) ^ 2) ^ mp) := by
          rw [div_pow ((mp : ℝ) * (2 * M_w ^ 2 * L_2 T)), ← pow_mul]; ring
      _ ≤ (C_bfm * T * L_T T) * (Real.exp (2 * k * ((n : ℝ) + 1)) * Real.exp (-(6 * k * (n : ℝ) + 4 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_P (Real.exp_pos _).le) hCTL_nn
      _ ≤ (C_bfm * T * L_T T) * Real.exp (-(n : ℝ)) := mul_le_mul_of_nonneg_left hexp_P hCTL_nn
  have hQ_term : Real.exp (2 * k * ((n : ℝ) + 1)) *
        ((∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) ρ‖ ^ 2) /
            ((n : ℝ) / 4) ^ (2 * mq)) ≤
      C_bfm * T * L_T T * Real.exp (-(n : ℝ)) := by
    have hXq : ∀ q, isSmoothOn (primeSet (Real.sqrt xn)) q → q.primeFactorsList.length ≤ mq → q ^ 2 ≤ ⌊xn⌋₊ ^ mq := by
      intro q hsm hlen
      have hsq_ge2 : 2 ≤ Real.sqrt xn := by rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hxn4
      have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.le_floor (show (1 : ℝ) ≤ Real.sqrt xn by linarith only [hsq_ge2])) hsm hlen
      have hsq : ⌊Real.sqrt xn⌋₊ ^ 2 ≤ ⌊xn⌋₊ := by
        have h1 : (⌊Real.sqrt xn⌋₊ : ℝ) ^ 2 ≤ xn :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq (Real.sq_sqrt (by linarith only [hxn4]))
        exact Nat.le_floor (by exact_mod_cast h1)
      calc q ^ 2 ≤ (⌊Real.sqrt xn⌋₊ ^ mq) ^ 2 := Nat.pow_le_pow_left hq 2
        _ = (⌊Real.sqrt xn⌋₊ ^ 2) ^ mq := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ⌊xn⌋₊ ^ mq := Nat.pow_le_pow_left hsq mq
    have hdiag1 := dirichletPolyDiag_sqHom_le (P := primeSet (Real.sqrt xn)) (primeSet_prime _) mq (⌊xn⌋₊ ^ mq)
      (c_primeSq xn δn) hXq
    have hfac : (Nat.factorial mq : ℝ) ≤ (mq : ℝ) ^ mq := by exact_mod_cast Nat.factorial_le_pow mq
    have hsum_nn : 0 ≤ ∑ p ∈ primeSet (Real.sqrt xn), ‖c_primeSq xn δn p‖ ^ 2 / ((p : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hdiag_le : dirichletPolyDiag (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) ≤
        ((mq : ℝ) * (2 * M_w ^ 2 * L_2 T)) ^ mq := by
      rw [mul_pow]
      exact hdiag1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn hQ_var mq)
        (pow_nonneg hsum_nn mq) (pow_nonneg (Nat.cast_nonneg _) mq))
    have hbase_Q : ((mq : ℝ) * (2 * M_w ^ 2 * L_2 T)) / ((n : ℝ) / 4) ^ 2 ≤
        Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) := by
      have h1 := mul_le_mul_of_nonneg_right hmq_le hML2_nn
      have h2 : (((n : ℝ) / (16 * C₂_grid)) * (2 * M_w ^ 2 * L_2 T)) / ((n : ℝ) / 4) ^ 2 =
          2 * M_w ^ 2 * L_2 T / (C₂_grid * (n : ℝ)) := by
        field_simp [hn_pos.ne', (show C₂_grid ≠ 0 by linarith only [hC2])]; ring
      have h3 : 2 * M_w ^ 2 * L_2 T / (C₂_grid * (n : ℝ)) ≤ 4 * M_w ^ 2 * L_2 T / (C₂_grid * (n : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith only [hML2_nn]) (mul_nonneg (by linarith only [hC2]) hn_pos.le)
      exact (((div_le_div_of_nonneg_right h1 (sq_nonneg _)).trans_eq h2).trans h3).trans hbase_small
    have hpow_Q : (((mq : ℝ) * (2 * M_w ^ 2 * L_2 T)) / ((n : ℝ) / 4) ^ 2) ^ mq ≤
        Real.exp (-(3 * k * (n : ℝ) + 2 * (n : ℝ))) := by
      refine (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hML2_nn) (sq_nonneg _)) hbase_Q mq).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hc_nn : 0 ≤ 96 * k * C₂_grid + 64 * C₂_grid := by nlinarith only [hk, hC2]
      have hmul := mul_le_mul_of_nonneg_right hmq_ge hc_nn
      have hrew : (n : ℝ) / (32 * C₂_grid) * (96 * k * C₂_grid + 64 * C₂_grid) = 3 * k * (n : ℝ) + 2 * (n : ℝ) := by
        field_simp [(show C₂_grid ≠ 0 by linarith only [hC2])]; ring
      have hneg : (mq : ℝ) * -(96 * k * C₂_grid + 64 * C₂_grid) = -((mq : ℝ) * (96 * k * C₂_grid + 64 * C₂_grid)) := by ring
      linarith only [hmul, hrew, hneg]
    have hexp_Q : Real.exp (2 * k * ((n : ℝ) + 1)) * Real.exp (-(3 * k * (n : ℝ) + 2 * (n : ℝ))) ≤
        Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith only [hk, hn_32, hC2]
    calc _ ≤ Real.exp (2 * k * ((n : ℝ) + 1)) *
          ((C_bfm * T * L_T T * ((mq : ℝ) * (2 * M_w ^ 2 * L_2 T)) ^ mq) / ((n : ℝ) / 4) ^ (2 * mq)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (hQ_bfm.trans (mul_le_mul_of_nonneg_left hdiag_le hCTL_nn)) (pow_nonneg hn4_pos.le _)) (Real.exp_pos _).le
      _ = (C_bfm * T * L_T T) * (Real.exp (2 * k * ((n : ℝ) + 1)) *
          (((mq : ℝ) * (2 * M_w ^ 2 * L_2 T)) / ((n : ℝ) / 4) ^ 2) ^ mq) := by
          rw [div_pow ((mq : ℝ) * (2 * M_w ^ 2 * L_2 T)), ← pow_mul]; ring
      _ ≤ (C_bfm * T * L_T T) * (Real.exp (2 * k * ((n : ℝ) + 1)) * Real.exp (-(3 * k * (n : ℝ) + 2 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_Q (Real.exp_pos _).le) hCTL_nn
      _ ≤ (C_bfm * T * L_T T) * Real.exp (-(n : ℝ)) := mul_le_mul_of_nonneg_left hexp_Q hCTL_nn
  rw [mul_add]; linarith only [hP_term, hQ_term]

/-- **Region 4 (`S(0)` Large-`G`) Evaluation (`gen_eval_region4_le`):**
Purely homogeneous `blockHomCoeff` + `sqHomCoeff` evaluation over `n ∈ Icc ⌊V_0⌋ ⌈V_max⌉`. -/
theorem gen_eval_region4_le
    {C_bfm k C₂_grid M_w β_K r ε lam T : ℝ} {K : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hC2 : 1 ≤ C₂_grid) (hMw1 : 1 ≤ M_w)
    (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hlam : 0 < lam)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hβmin_le : genBetaMin lam T ≤ genBeta β_K r K 0)
    (hx_min : 4 ≤ T ^ genBetaMin lam T)
    (hV0_ge : 64 * C₂_grid ≤ genV0 C₂_grid β_K r K)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hreg4_small : 8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) ≤
      Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)))
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hHom : ∀ (X m : ℕ) (a : ℕ → ℂ),
      2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a) :
    ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        genReg4Majorant k C₂_grid β_K r lam K T ρ ≤
      2 * C_bfm * T * L_T T := by
  have hTpos : 0 < T := by linarith only [hT]
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hCTL_nn : 0 ≤ C_bfm * T * L_T T := mul_nonneg (mul_nonneg hCbfm.le hTpos.le) hLT.le
  set lo := Nat.floor (genV0 C₂_grid β_K r K)
  set hi := Nat.ceil (genVMax C₂_grid lam T)
  have hswap : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * genReg4Majorant k C₂_grid β_K r lam K T ρ =
      ∑ n ∈ Finset.Icc lo hi,
        let βn := genReg4Beta C₂_grid n
        let xn := T ^ βn
        let δn := shiftDelta T lam βn
        let mp := genReg4MP C₂_grid n
        let mq := genReg4MQ C₂_grid n
        Real.exp (2 * k * ((n : ℝ) + 1)) *
          ((∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              ‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) ρ‖ ^ 2) /
              ((n : ℝ) / 4) ^ (2 * mp) +
           (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) ρ‖ ^ 2) /
              ((n : ℝ) / 4) ^ (2 * mq)) := by
    unfold genReg4Majorant
    rw [Finset.sum_congr rfl fun ρ _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [hswap]
  have hlo1 : 1 ≤ lo := Nat.le_floor (by norm_num; linarith only [hV0_ge, hC2])
  calc _ ≤ ∑ n ∈ Finset.Icc lo hi, 2 * C_bfm * T * L_T T * Real.exp (-(n : ℝ)) :=
        Finset.sum_le_sum fun n hn => gen_eval_reg4_slice hCbfm hk hC2 hMw1 hβ hβ1 hr1 hlam hε0 hε4
          hT hL2 hβmin_le hx_min hV0_ge hXlen_T hreg4_small hMw hn hHom
    _ = (2 * C_bfm * T * L_T T) * ∑ n ∈ Finset.Icc lo hi, Real.exp (-(n : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * C_bfm * T * L_T T) * 1 :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_Icc_le_one hlo1)
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCbfm.le) hTpos.le) hLT.le)
    _ = 2 * C_bfm * T * L_T T := mul_one _

/-! ## 3. Nonnegativity & Asymptotic Large-`T` Threshold Helper -/

/-- Nonnegativity of `genHarperMajorantTotal` at any `s : ℂ`. -/
lemma genHarperMajorantTotal_nonneg {k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε T : ℝ}
    {K : ℕ} (hβ : 0 < β_K) (hr1 : 1 < r) (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (s : ℂ) :
    0 ≤ genHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε K T s := by
  have hsq_nn : ∀ ℓ, 0 ≤ genSqMajorantAt k β_K r A_step M_w lam ε K T ℓ s := fun ℓ => by
    unfold genSqMajorantAt
    refine add_nonneg (add_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => div_nonneg
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (sq_nonneg _))
        (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)))
      (Finset.sum_nonneg fun _ _ => div_nonneg
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (norm_nonneg _))
        (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _))
  have hA_nn : ∀ j, 0 ≤ genA β_K r A_step M_w K j := fun j => by
    cases j with
    | zero => dsimp only [genA]; exact mul_nonneg (by linarith only [hMw1]) (Real.rpow_nonneg (genBeta_pos hβ hr1 K 0).le _)
    | succ j => dsimp only [genA]; exact mul_nonneg (by linarith only [hA1]) (Real.rpow_nonneg (genBeta_pos hβ hr1 K _).le _)
  unfold genHarperMajorantTotal
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Real.exp_pos _).le (hsq_nn K))
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (hsq_nn _))
        (pow_nonneg (div_nonneg (norm_nonneg _) (hA_nn j)) _)))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (pow_nonneg (hA_nn 0) _)))) ?_
  unfold genReg4Majorant
  exact Finset.sum_nonneg fun n _ => mul_nonneg (Real.exp_pos _).le
    (add_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) _))
      (div_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) _)))

/-- **Asymptotic Large-`T` Threshold Helper (`exists_large_T_for_harper`):**
For any `T_min`, `M_L2`, `M_log`, `c_pos > 0`, yields `T₀ ≥ max 1000 T_min` such that for ALL `T ≥ T₀`:
`M_L2 ≤ L_2 T`, `M_log ≤ Real.log T`, `(2 / 3) * Real.log T ≤ L_T T`, and
`(L_2 T) ^ 4 ≤ c_pos * (Real.log T) ^ (1 / 4 : ℝ)`. -/
theorem exists_large_T_for_harper (T_min M_L2 M_log c_pos : ℝ) (hc : 0 < c_pos) :
    ∃ T₀ : ℝ, max 1000 T_min ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        M_L2 ≤ L_2 T ∧ M_log ≤ Real.log T ∧
        (2 / 3 : ℝ) * Real.log T ≤ L_T T ∧
        (L_2 T) ^ 4 ≤ c_pos * (Real.log T) ^ (1 / 4 : ℝ) := by
  have h1 : ∀ᶠ T : ℝ in atTop, M_L2 ≤ L_2 T := by
    have h := tendsto_log_atTop.comp tendsto_log_atTop
    exact (h.eventually (eventually_ge_atTop M_L2)).mono fun T hT => hT
  have h2 : ∀ᶠ T : ℝ in atTop, M_log ≤ Real.log T :=
    tendsto_log_atTop.eventually (eventually_ge_atTop M_log)
  have h3 : ∀ᶠ T : ℝ in atTop, (2 / 3 : ℝ) * Real.log T ≤ L_T T := by
    refine (tendsto_log_atTop.eventually (eventually_ge_atTop (3 * Real.log (2 * Real.pi)))).and
      (eventually_ge_atTop 1000) |>.mono fun T ⟨hlog, hT1000⟩ => ?_
    unfold L_T
    rw [Real.log_div (by linarith) (by positivity)]
    linarith
  have h4 : ∀ᶠ T : ℝ in atTop, (L_2 T) ^ 4 ≤ c_pos * (Real.log T) ^ (1 / 4 : ℝ) := by
    have hpow := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 16 by norm_num)
    have h_ev := hpow.bound (show (0 : ℝ) < c_pos ^ (1 / 4 : ℝ) by positivity)
    have h_comp := tendsto_log_atTop.eventually (h_ev.and (eventually_ge_atTop (Real.exp 1)))
    refine h_comp.mono fun T ⟨hb, hge⟩ => ?_
    have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 1) hge
    have hL2_nn : 0 ≤ L_2 T := Real.log_nonneg ((Real.one_le_exp (by norm_num)).trans hge)
    have h1' : L_2 T ≤ c_pos ^ (1 / 4 : ℝ) * (Real.log T) ^ (1 / 16 : ℝ) := by
      have hnorm : ‖Real.log (Real.log T)‖ = L_2 T := Real.norm_of_nonneg hL2_nn
      have hnorm2 : ‖(Real.log T) ^ (1 / 16 : ℝ)‖ = (Real.log T) ^ (1 / 16 : ℝ) :=
        Real.norm_of_nonneg (Real.rpow_nonneg hlogT_pos.le _)
      rwa [hnorm, hnorm2] at hb
    have hpow4 := pow_le_pow_left₀ hL2_nn h1' 4
    rw [mul_pow, ← Real.rpow_natCast (c_pos ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hc.le,
      ← Real.rpow_natCast ((Real.log T) ^ (1 / 16 : ℝ)) 4, ← Real.rpow_mul hlogT_pos.le] at hpow4
    norm_num at hpow4
    exact hpow4
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max 1000 T_min)).and (h1.and (h2.and (h3.and h4))))
  exact ⟨max T₀ (max 1000 T_min), le_max_right _ _, fun T hT =>
    let ⟨_, a, b, c, d⟩ := hT₀ T (le_trans (le_max_left _ _) hT)
    ⟨a, b, c, d⟩⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `exists_large_T_for_harper` produces a concrete `T₀ ≥ 1000`. -/
example : ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T ≥ T₀, (64 : ℝ) ≤ L_2 T ∧ (2 / 3 : ℝ) * Real.log T ≤ L_T T := by
  obtain ⟨T₀, hT₀, h⟩ := exists_large_T_for_harper 1000 64 100 (1 / 100) (by norm_num)
  exact ⟨T₀, le_trans (le_max_left _ _) hT₀, fun T hT => ⟨(h T hT).1, (h T hT).2.2.1⟩⟩

end MultiscaleBulk.OptLambda
