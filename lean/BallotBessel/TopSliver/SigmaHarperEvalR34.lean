/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.SigmaHarperEvalR2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — Continuous-Abscissa Harper Evaluation: Regions 3 & 4 (`SigmaHarperEvalR34`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. **`sig_eval_region3_le`:** Region 3 (`S(0)` small-`G`) continuous `L²` bound `≤ C_mv * T`.
2. **`sig_eval_region4_le`:** Region 4 (`S(0)` large-`G`) continuous `L²` bound `≤ 2 * C_mv * T`.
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

/-! ## 1. Region 3 (`S(0)` Small-`G`) Continuous `L²` Evaluation -/

/-- **Region 3 (`S(0)` Small-`G`) Continuous Evaluation (`sig_eval_region3_le`):** -/
theorem sig_eval_region3_le
    {C_mv k C₂_grid M_w β_K r ε A_step c_β lam σ T : ℝ} {K : ℕ}
    (hCmv : 0 < C_mv) (hk : 0 < k) (hC2 : 1 ≤ C₂_grid) (hMw1 : 1 ≤ M_w)
    (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hβ_hi : β_K ≤ ε / 16)
    (hc0 : 0 < c_β) (hc_small : c_β ≤ Real.exp (-(32 * k * C₂_grid + 16)))
    (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T) (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hβ0_le : genBeta β_K r K 0 ≤ c_β / (L_2 T) ^ 2)
    (hK_exp : ((K + 1 : ℕ) : ℝ) ≤ Real.exp (4 / genBeta β_K r K 0))
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X → (X : ℝ) ≤ T →
      ∫ u in Set.Icc (T - 1) (2 * T + 1),
        ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        C_mv * T * dirichletPolyDiag X a) :
    ∫ u in Set.Icc (T - 1) (2 * T + 1),
      (∑ ℓ ∈ Finset.range (K + 1),
        Real.exp (2 * k * genV0 C₂_grid β_K r K) *
          (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
            (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
              (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ))))
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
            (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0))) ≤
      C_mv * T := by
  set m_0 := genM β_K r ε K 0
  set X_0 := ⌊genCutoff β_K r K T 0⌋₊ ^ m_0
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hβ0_pos : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
  have hA0_eq : genA β_K r A_step M_w K 0 = genA β_K r 1 M_w K 0 := rfl
  have hA0_pos : 0 < genA β_K r A_step M_w K 0 := by dsimp only [genA]; positivity
  have hm0_ge1 : 1 ≤ m_0 := by
    dsimp only [m_0, genM]
    have hβ0_le16 : genBeta β_K r K 0 ≤ 1 / 64 := (genBeta_le_top hβ hr1 K 0).trans (by linarith)
    exact Nat.le_floor ((one_le_div hβ0_pos).mpr (by linarith))
  have hX0_1 : 1 ≤ X_0 := by
    have hfl : 4 ≤ ⌊genCutoff β_K r K T 0⌋₊ := Nat.le_floor (by norm_num; linarith)
    calc 1 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m_0 := Nat.pow_le_pow_right (by norm_num) hm0_ge1
      _ ≤ ⌊genCutoff β_K r K T 0⌋₊ ^ m_0 := Nat.pow_le_pow_left hfl m_0
  have hX0_le : (X_0 : ℝ) ≤ T :=
    (genBlock_hom_len_le hβ hr1 hε4 hT).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)).trans_eq (Real.rpow_one T))
  have hint : ∀ ℓ ∈ Finset.range (K + 1), IntegrableOn (fun u : ℝ =>
      Real.exp (2 * k * genV0 C₂_grid β_K r K) *
        (‖dirichletPolyAt X_0 (blockHomCoeff (genBlock β_K r K T 0) m_0
          (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ))))
            (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
          (genA β_K r A_step M_w K 0) ^ (2 * m_0))) (Set.Icc (T - 1) (2 * T + 1)) := fun _ _ =>
    (continuous_const.mul ((continuous_norm_sq_dirichletPolyAt _ _).div_const _)).continuousOn.integrableOn_Icc
  rw [MeasureTheory.integral_finsetSum _ hint]
  have hterm : ∀ ℓ ∈ Finset.range (K + 1),
      ∫ u in Set.Icc (T - 1) (2 * T + 1),
        Real.exp (2 * k * genV0 C₂_grid β_K r K) *
          (‖dirichletPolyAt X_0 (blockHomCoeff (genBlock β_K r K T 0) m_0
            (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ))))
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
            (genA β_K r A_step M_w K 0) ^ (2 * m_0)) ≤
        C_mv * T * Real.exp (-4 / genBeta β_K r K 0) := by
    intro ℓ _
    have hrew : (fun u : ℝ => Real.exp (2 * k * genV0 C₂_grid β_K r K) *
          (‖dirichletPolyAt X_0 (blockHomCoeff (genBlock β_K r K T 0) m_0
            (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ))))
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 /
            (genA β_K r A_step M_w K 0) ^ (2 * m_0))) =
        fun u : ℝ => (Real.exp (2 * k * genV0 C₂_grid β_K r K) / (genA β_K r A_step M_w K 0) ^ (2 * m_0)) *
          ‖dirichletPolyAt X_0 (blockHomCoeff (genBlock β_K r K T 0) m_0
            (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ))))
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by ext u; ring
    rw [hrew, MeasureTheory.integral_const_mul]
    have hmv_ℓ := hmv X_0 (blockHomCoeff (genBlock β_K r K T 0) m_0
      (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))) hX0_1 hX0_le
    have hdiag1 := dirichletPolyDiag_blockHom_le (P := genBlock β_K r K T 0) (genBlock_prime β_K r K T 0)
      m_0 X_0 (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))
      (genBlock_smooth_trunc hβ hr1 hT K hx0 (fun _ => m_0) 0)
    have hvar := sigBlock0_diag_le (ℓ := ℓ) hβ hβ1 hr1 hlam hσ hT hL2 (by linarith) hMw
    have hfac : (Nat.factorial m_0 : ℝ) ≤ (m_0 : ℝ) ^ m_0 := by exact_mod_cast Nat.factorial_le_pow m_0
    have hsum_nn : 0 ≤ ∑ p ∈ genBlock β_K r K T 0,
        ‖c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hdiag_le : dirichletPolyDiag X_0 (blockHomCoeff (genBlock β_K r K T 0) m_0
          (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))) ≤
        ((m_0 : ℝ) * (2 * M_w ^ 2 * L_2 T)) ^ m_0 := by
      rw [mul_pow]
      exact hdiag1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn hvar m_0)
        (pow_nonneg hsum_nn m_0) (pow_nonneg (Nat.cast_nonneg _) m_0))
    have hdec := gen_block0_chebyshev_decay_le hk hC2 hMw1 hβ hr1 hε0 hε4 hβ_hi hc0 hc_small hT hβ0_le
    have hV0_eq : 2 * k * genV0 C₂_grid β_K r K = 8 * k * C₂_grid / genBeta β_K r K 0 := by unfold genV0; ring
    have hpre_nn : 0 ≤ Real.exp (2 * k * genV0 C₂_grid β_K r K) / (genA β_K r A_step M_w K 0) ^ (2 * m_0) :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg hA0_pos.le _)
    have hCT_nn : 0 ≤ C_mv * T := mul_nonneg hCmv.le hTpos.le
    calc _ ≤ (Real.exp (2 * k * genV0 C₂_grid β_K r K) / (genA β_K r A_step M_w K 0) ^ (2 * m_0)) *
          (C_mv * T * ((m_0 : ℝ) * (2 * M_w ^ 2 * L_2 T)) ^ m_0) :=
          mul_le_mul_of_nonneg_left (hmv_ℓ.trans (mul_le_mul_of_nonneg_left hdiag_le hCT_nn)) hpre_nn
      _ = (C_mv * T) * (Real.exp (8 * k * C₂_grid / genBeta β_K r K 0) *
          (((m_0 : ℝ) * (2 * M_w ^ 2 * L_2 T)) / (genA β_K r 1 M_w K 0) ^ 2) ^ m_0) := by
          rw [hV0_eq, hA0_eq, div_pow, ← pow_mul]; ring
      _ ≤ (C_mv * T) * Real.exp (-4 / genBeta β_K r K 0) := mul_le_mul_of_nonneg_left hdec hCT_nn
  have hK_prod : ((K + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K 0) ≤ 1 := by
    calc ((K + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K 0)
        ≤ Real.exp (4 / genBeta β_K r K 0) * Real.exp (-4 / genBeta β_K r K 0) :=
          mul_le_mul_of_nonneg_right hK_exp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show 4 / genBeta β_K r K 0 + -4 / genBeta β_K r K 0 = 0 by ring, Real.exp_zero]
  have hCT_nn : 0 ≤ C_mv * T := mul_nonneg hCmv.le hTpos.le
  calc _ ≤ ∑ _ℓ ∈ Finset.range (K + 1), C_mv * T * Real.exp (-4 / genBeta β_K r K 0) := Finset.sum_le_sum hterm
    _ = ((K + 1 : ℕ) : ℝ) * (C_mv * T * Real.exp (-4 / genBeta β_K r K 0)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (C_mv * T) * (((K + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K 0)) := by ring
    _ ≤ (C_mv * T) * 1 := mul_le_mul_of_nonneg_left hK_prod hCT_nn
    _ = C_mv * T := mul_one _

/-! ## 2. Region 4 (`S(0)` Large-`G`) Continuous `L²` Evaluation -/

private lemma sig_eval_reg4_slice
    {C_mv k C₂_grid M_w β_K r ε lam σ T : ℝ} {K n : ℕ}
    (hCmv : 0 < C_mv) (hk : 0 < k) (hC2 : 1 ≤ C₂_grid) (hMw1 : 1 ≤ M_w)
    (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (_hε4 : ε ≤ 1 / 4) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hβmin_le : genBetaMin lam T ≤ genBeta β_K r K 0)
    (hx_min : 4 ≤ T ^ genBetaMin lam T)
    (hV0_ge : 64 * C₂_grid ≤ genV0 C₂_grid β_K r K)
    (hreg4_small : 8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) ≤
      Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)))
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hn : n ∈ Finset.Icc (Nat.floor (genV0 C₂_grid β_K r K)) (Nat.ceil (genVMax C₂_grid lam T)))
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X → (X : ℝ) ≤ T →
      ∫ u in Set.Icc (T - 1) (2 * T + 1),
        ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        C_mv * T * dirichletPolyDiag X a) :
    let βn := genReg4Beta C₂_grid n
    let xn := T ^ βn
    let δn := sigmaShiftDelta T lam σ βn
    let mp := genReg4MP C₂_grid n
    let mq := genReg4MQ C₂_grid n
    ∫ u in Set.Icc (T - 1) (2 * T + 1),
      Real.exp (2 * k * ((n : ℝ) + 1)) *
        (‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn))
            (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 / ((n : ℝ) / 4) ^ (2 * mp) +
         ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn))
            (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 / ((n : ℝ) / 4) ^ (2 * mq)) ≤
      2 * C_mv * T * Real.exp (-(n : ℝ)) := by
  intro βn xn δn mp mq
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
  have hTpos : 0 < T := by linarith only [hT]
  have hT1 : (1 : ℝ) ≤ T := by linarith only [hT]
  have hβmin_pos : 0 < genBetaMin lam T := genBetaMin_pos hlam hT
  have hCT_nn : 0 ≤ C_mv * T := mul_nonneg hCmv.le hTpos.le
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
  have hXp_1 : 1 ≤ ⌊xn⌋₊ ^ mp :=
    le_trans (by norm_num : 1 ≤ 4 ^ 1) ((Nat.pow_le_pow_right (by norm_num) hmp1).trans (Nat.pow_le_pow_left hfl4 mp))
  have hXq_1 : 1 ≤ ⌊xn⌋₊ ^ mq :=
    le_trans (by norm_num : 1 ≤ 4 ^ 1) ((Nat.pow_le_pow_right (by norm_num) hmq1).trans (Nat.pow_le_pow_left hfl4 mq))
  have hXp_le : ((⌊xn⌋₊ ^ mp : ℕ) : ℝ) ≤ T := by
    rw [Nat.cast_pow]
    calc (⌊xn⌋₊ : ℝ) ^ mp ≤ xn ^ mp := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith only [hxn4])) mp
      _ = T ^ (βn * (mp : ℝ)) := by dsimp only [xn]; rw [Real.rpow_mul hTpos.le, Real.rpow_natCast]
      _ ≤ T ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hT1
          have h1 := mul_le_mul_of_nonneg_left hmp_le hβn_pos.le
          have h2 : βn * ((n : ℝ) / (8 * C₂_grid)) = (n : ℝ) / (2 * ((n : ℝ) + 1)) := by
            dsimp only [βn]; unfold genReg4Beta
            field_simp [(show C₂_grid ≠ 0 by linarith only [hC2]), (show (n : ℝ) + 1 ≠ 0 by linarith only [hn_pos])]; ring
          have h3 : (n : ℝ) / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by linarith only [hn_pos]) two_pos]; linarith only [hn_pos]
          linarith only [h1, h2, h3]
      _ = T := Real.rpow_one T
  have hXq_le : ((⌊xn⌋₊ ^ mq : ℕ) : ℝ) ≤ T := by
    have hmq_le_mp : mq ≤ mp := Nat.floor_mono (div_le_div_of_nonneg_left hn_pos.le (by linarith only [hC2]) (by linarith only [hC2]))
    exact (by exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ ⌊xn⌋₊) hmq_le_mp :
      ((⌊xn⌋₊ ^ mq : ℕ) : ℝ) ≤ ((⌊xn⌋₊ ^ mp : ℕ) : ℝ)).trans hXp_le
  have hP_mv := hmv _ (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) hXp_1 hXp_le
  have hQ_mv := hmv _ (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) hXq_1 hXq_le
  have hP_var : ∑ p ∈ primeSet xn, ‖c_prime xn δn p‖ ^ 2 / (p : ℝ) ≤ 2 * M_w ^ 2 * L_2 T := by
    have hterm_p : ∀ p ∈ primeSet xn, ‖c_prime xn δn p‖ ^ 2 / (p : ℝ) ≤ M_w ^ 2 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime xn p hp
      have hpx : (p : ℝ) ≤ xn :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊xn⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith only [hxn4]))
      have hc := norm_c_prime_sig_le hT hlam hσ hβn_pos (by linarith only [hxn4]) hpr hpx hMw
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
        (norm_c_primeSq_sig_le hT hlam hσ hβn_pos (by linarith only [hxn4]) hpr hpx hMw).trans (by linarith only [hMw1])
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
  have hsplit : ∫ u in Set.Icc (T - 1) (2 * T + 1),
        Real.exp (2 * k * ((n : ℝ) + 1)) *
          (‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn))
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 / ((n : ℝ) / 4) ^ (2 * mp) +
           ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn))
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 / ((n : ℝ) / 4) ^ (2 * mq)) =
      Real.exp (2 * k * ((n : ℝ) + 1)) *
        ((∫ u in Set.Icc (T - 1) (2 * T + 1),
            ‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn))
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) / ((n : ℝ) / 4) ^ (2 * mp) +
         (∫ u in Set.Icc (T - 1) (2 * T + 1),
            ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn))
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) / ((n : ℝ) / 4) ^ (2 * mq)) := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add
        ((continuous_norm_sq_dirichletPolyAt _ _).div_const _).continuousOn.integrableOn_Icc
        ((continuous_norm_sq_dirichletPolyAt _ _).div_const _).continuousOn.integrableOn_Icc,
      MeasureTheory.integral_div, MeasureTheory.integral_div]
  rw [hsplit]
  have hP_term : Real.exp (2 * k * ((n : ℝ) + 1)) *
        ((∫ u in Set.Icc (T - 1) (2 * T + 1),
            ‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn))
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) / ((n : ℝ) / 4) ^ (2 * mp)) ≤
      C_mv * T * Real.exp (-(n : ℝ)) := by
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
          ((C_mv * T * ((mp : ℝ) * (2 * M_w ^ 2 * L_2 T)) ^ mp) / ((n : ℝ) / 4) ^ (2 * mp)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (hP_mv.trans (mul_le_mul_of_nonneg_left hdiag_le hCT_nn)) (pow_nonneg hn4_pos.le _)) (Real.exp_pos _).le
      _ = (C_mv * T) * (Real.exp (2 * k * ((n : ℝ) + 1)) *
          (((mp : ℝ) * (2 * M_w ^ 2 * L_2 T)) / ((n : ℝ) / 4) ^ 2) ^ mp) := by
          rw [div_pow ((mp : ℝ) * (2 * M_w ^ 2 * L_2 T)), ← pow_mul]; ring
      _ ≤ (C_mv * T) * (Real.exp (2 * k * ((n : ℝ) + 1)) * Real.exp (-(6 * k * (n : ℝ) + 4 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_P (Real.exp_pos _).le) hCT_nn
      _ ≤ (C_mv * T) * Real.exp (-(n : ℝ)) := mul_le_mul_of_nonneg_left hexp_P hCT_nn
  have hQ_term : Real.exp (2 * k * ((n : ℝ) + 1)) *
        ((∫ u in Set.Icc (T - 1) (2 * T + 1),
            ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn))
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) / ((n : ℝ) / 4) ^ (2 * mq)) ≤
      C_mv * T * Real.exp (-(n : ℝ)) := by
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
          ((C_mv * T * ((mq : ℝ) * (2 * M_w ^ 2 * L_2 T)) ^ mq) / ((n : ℝ) / 4) ^ (2 * mq)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (hQ_mv.trans (mul_le_mul_of_nonneg_left hdiag_le hCT_nn)) (pow_nonneg hn4_pos.le _)) (Real.exp_pos _).le
      _ = (C_mv * T) * (Real.exp (2 * k * ((n : ℝ) + 1)) *
          (((mq : ℝ) * (2 * M_w ^ 2 * L_2 T)) / ((n : ℝ) / 4) ^ 2) ^ mq) := by
          rw [div_pow ((mq : ℝ) * (2 * M_w ^ 2 * L_2 T)), ← pow_mul]; ring
      _ ≤ (C_mv * T) * (Real.exp (2 * k * ((n : ℝ) + 1)) * Real.exp (-(3 * k * (n : ℝ) + 2 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_Q (Real.exp_pos _).le) hCT_nn
      _ ≤ (C_mv * T) * Real.exp (-(n : ℝ)) := mul_le_mul_of_nonneg_left hexp_Q hCT_nn
  rw [mul_add]; linarith only [hP_term, hQ_term]

/-- **Region 4 (`S(0)` Large-`G`) Continuous Evaluation (`sig_eval_region4_le`):** -/
theorem sig_eval_region4_le
    {C_mv k C₂_grid M_w β_K r ε lam σ T : ℝ} {K : ℕ}
    (hCmv : 0 < C_mv) (hk : 0 < k) (hC2 : 1 ≤ C₂_grid) (hMw1 : 1 ≤ M_w)
    (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (_hε4 : ε ≤ 1 / 4) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hβmin_le : genBetaMin lam T ≤ genBeta β_K r K 0)
    (hx_min : 4 ≤ T ^ genBetaMin lam T)
    (hV0_ge : 64 * C₂_grid ≤ genV0 C₂_grid β_K r K)
    (hreg4_small : 8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) ≤
      Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)))
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X → (X : ℝ) ≤ T →
      ∫ u in Set.Icc (T - 1) (2 * T + 1),
        ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        C_mv * T * dirichletPolyDiag X a) :
    ∫ u in Set.Icc (T - 1) (2 * T + 1),
      sigReg4Majorant k C₂_grid β_K r lam σ K T (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≤
      2 * C_mv * T := by
  have hTpos : 0 < T := by linarith only [hT]
  set lo := Nat.floor (genV0 C₂_grid β_K r K)
  set hi := Nat.ceil (genVMax C₂_grid lam T)
  unfold sigReg4Majorant
  have hint : ∀ n ∈ Finset.Icc lo hi, IntegrableOn (fun u : ℝ =>
      let βn := genReg4Beta C₂_grid n
      let xn := T ^ βn
      let δn := sigmaShiftDelta T lam σ βn
      let mp := genReg4MP C₂_grid n
      let mq := genReg4MQ C₂_grid n
      Real.exp (2 * k * ((n : ℝ) + 1)) *
        (‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn))
            (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 / ((n : ℝ) / 4) ^ (2 * mp) +
         ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn))
            (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 / ((n : ℝ) / 4) ^ (2 * mq)))
      (Set.Icc (T - 1) (2 * T + 1)) := fun _ _ =>
    (continuous_const.mul (((continuous_norm_sq_dirichletPolyAt _ _).div_const _).add
      ((continuous_norm_sq_dirichletPolyAt _ _).div_const _))).continuousOn.integrableOn_Icc
  rw [MeasureTheory.integral_finsetSum _ hint]
  have hlo1 : 1 ≤ lo := Nat.le_floor (by norm_num; linarith only [hV0_ge, hC2])
  calc _ ≤ ∑ n ∈ Finset.Icc lo hi, 2 * C_mv * T * Real.exp (-(n : ℝ)) :=
        Finset.sum_le_sum fun n hn => sig_eval_reg4_slice hCmv hk hC2 hMw1 hβ hβ1 hr1 hlam hσ _hε4
          hT hL2 hβmin_le hx_min hV0_ge hreg4_small hMw hn hmv
    _ = (2 * C_mv * T) * ∑ n ∈ Finset.Icc lo hi, Real.exp (-(n : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * C_mv * T) * 1 :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_Icc_le_one hlo1) (by positivity)
    _ = 2 * C_mv * T := mul_one _

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `sig_eval_region4_le` is instantiated and `sigReg4Majorant ≥ 0` at `s = 1/2`. -/
example : (∃ C_mv : ℝ, 0 < C_mv) ∧
    0 ≤ sigReg4Majorant 1 2 (1 / 16) 2 1 (1 / 4) 0 1000 (1 / 2) := by
  have _ := @sig_eval_region4_le
  obtain ⟨C_mv, hC, _⟩ := cont_dirichletPolyAt_l2_ext
  exact ⟨⟨C_mv, hC⟩, Finset.sum_nonneg fun _ _ => by positivity⟩

end BallotBessel.TopSliver
