/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.SigmaSqMajorant
import MultiscaleBulk.OptLambda.GenHarperPointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — Continuous-Abscissa 4-Region Pointwise Harper Majorant (`SigmaPointwise`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. **`sigReg4Majorant` & `sigHarperMajorantTotal`:** 4-region continuous-abscissa pointwise majorant
   (`T_hol`, `S_hol`, `S(0)` small-`G`, `S(0)` large-`G`) matching `B25OptLambdaHarper.GenHarperPointwise`
   with `sigmaShiftDelta T lam σ β`.
2. **`sig_harper_pointwise_majorant`:** Exhaustive 4-region pointwise domination
   `exp(2 k W_delta σ γ) ≤ sigHarperMajorantTotal ... (1/2 + i γ)`.
3. **`sigHarperMajorantTotal_nonneg` & `continuous_sigHarperMajorantTotal`:** Nonnegativity and
   continuity on `ℝ` for Lebesgue integrability on `[T - 1, 2 T + 1]`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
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

/-! ## 1. Region 4 Majorant & Master 4-Region Majorant for Continuous Abscissa `σ` -/

/-- Region 4 (`S(0)` large-`G`) homogeneous majorant at continuous abscissa `σ`. -/
def sigReg4Majorant (k C₂_grid β_K r lam σ : ℝ) (K : ℕ) (T : ℝ) (s : ℂ) : ℝ :=
  ∑ n ∈ Finset.Icc (Nat.floor (genV0 C₂_grid β_K r K)) (Nat.ceil (genVMax C₂_grid lam T)),
    let βn := genReg4Beta C₂_grid n
    let xn := T ^ βn
    let δn := sigmaShiftDelta T lam σ βn
    let mp := genReg4MP C₂_grid n
    let mq := genReg4MQ C₂_grid n
    Real.exp (2 * k * ((n : ℝ) + 1)) *
      (‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s‖ ^ 2 /
          ((n : ℝ) / 4) ^ (2 * mp) +
        ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s‖ ^ 2 /
          ((n : ℝ) / 4) ^ (2 * mq))

/-- Master 4-region pointwise majorant at continuous abscissa `σ`. -/
def sigHarperMajorantTotal (k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε : ℝ) (K : ℕ) (T : ℝ)
    (s : ℂ) : ℝ :=
  Real.exp (2 * k * (C₂_bfh / β_K + C_const)) *
    sigSqMajorantAt k β_K r A_step M_w lam σ ε K T K s +
  ∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
    Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
      sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) s *
      (‖sigF β_K r lam σ K T ℓ j s‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) +
  ∑ ℓ ∈ Finset.range (K + 1),
    Real.exp (2 * k * genV0 C₂_grid β_K r K) *
      (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
        (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
          (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))) s‖ ^ 2 /
        (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0)) +
  sigReg4Majorant k C₂_grid β_K r lam σ K T s

private lemma sig_W_delta_le_genVMax {lam σ C₂_bfh C₂_grid M_w C_const T γ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hσ : 0 ≤ σ) (hC2_le : C₂_bfh ≤ C₂_grid) (_hC2 : 1 ≤ C₂_grid)
    (hMw1 : 1 ≤ M_w) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hx_min : 4 ≤ T ^ genBetaMin lam T)
    (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hbig : 3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂_grid / genBetaMin lam T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hBFH_min : W_delta σ γ ≤
      (P_x (T ^ genBetaMin lam T) (sigmaShiftDelta T lam σ (genBetaMin lam T))
          (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) +
       Q_sq_x (T ^ genBetaMin lam T) (sigmaShiftDelta T lam σ (genBetaMin lam T))
          (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).re +
        C₂_bfh / genBetaMin lam T + C_const) :
    W_delta σ γ ≤ genVMax C₂_grid lam T := by
  set βm := genBetaMin lam T
  set xm := T ^ βm
  set δm := sigmaShiftDelta T lam σ βm
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  have hβm_pos : 0 < βm := genBetaMin_pos hlam0 hT
  have hTpos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hLT_pos : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hβm_le1 : βm ≤ 1 := by
    have hL2_le : L_2 T ≤ Real.log T / 2 := by
      unfold L_2
      have hsq : Real.log (Real.log T) ≤ 2 * Real.sqrt (Real.log T) := by
        have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogT_pos)
        rw [Real.log_sqrt hlogT_pos.le] at this; linarith
      have h4 : 4 ≤ Real.sqrt (Real.log T) := by
        rw [Real.le_sqrt (by norm_num) hlogT_pos.le]
        have := Real.log_le_sub_one_of_pos hlogT_pos; unfold L_2 at hL2; linarith
      have hsq' : (Real.sqrt (Real.log T)) ^ 2 = Real.log T := Real.sq_sqrt hlogT_pos.le
      nlinarith
    exact (div_le_one hLT_pos).mpr (by nlinarith)
  have hP_bd : ‖P_x xm δm s‖ ≤ 2 * M_w * Real.sqrt xm := by
    unfold P_x
    have hterm : ∀ p ∈ primeSet xm, ‖c_prime xm δm p * (p : ℂ) ^ (-s)‖ ≤ M_w * ((1 : ℝ) / Real.sqrt (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hpx : (p : ℝ) ≤ xm :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊xm⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      rw [norm_mul, norm_prime_cpow_half p hpr.one_le γ]
      exact mul_le_mul_of_nonneg_right (norm_c_prime_sig_le hT hlam0 hσ hβm_pos (by linarith) hpr hpx hMw) (by positivity)
    calc ‖∑ p ∈ primeSet xm, c_prime xm δm p * (p : ℂ) ^ (-s)‖
        ≤ M_w * ∑ p ∈ primeSet xm, (1 : ℝ) / Real.sqrt (p : ℝ) := by
          rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ M_w * (2 * Real.sqrt xm) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_prime_le (by linarith)) (by positivity)
      _ = 2 * M_w * Real.sqrt xm := by ring
  have hsqrt_xm : Real.sqrt xm ≤ (Real.log T) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le, Real.rpow_def_of_pos hTpos, Real.rpow_def_of_pos hlogT_pos]
    apply Real.exp_le_exp.mpr
    have hratio : Real.log T / L_T T ≤ 3 / 2 := by rw [div_le_iff₀ hLT_pos]; linarith
    have hexp : βm * (1 / 2) * Real.log T = (lam / 2) * (Real.log T / L_T T) * L_2 T := by
      dsimp only [βm]; unfold genBetaMin; ring
    rw [mul_comm (Real.log T), hexp]
    have hcoef : (lam / 2) * (Real.log T / L_T T) ≤ 3 / 4 := by nlinarith
    have hL2_nn : 0 ≤ L_2 T := by linarith
    unfold L_2 at hL2_nn ⊢; nlinarith
  have hQ_bd : ‖Q_sq_x xm δm s‖ ≤ M_w * (Real.log T) ^ (3 / 4 : ℝ) := by
    have h1 := norm_Q_sq_sig_all_le hT hlam0 hσ hβm_pos hβm_le1 hx_min hL2 hMw1 hMw γ
    have hL2_le : L_2 T ≤ (Real.log T) ^ (3 / 4 : ℝ) := by
      unfold L_2
      have hpos4 : 0 < (Real.log T) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlogT_pos _
      have hlog4 := Real.log_le_sub_one_of_pos hpos4
      rw [Real.log_rpow hlogT_pos] at hlog4
      have hge4 : 4 ≤ (Real.log T) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hlogT_pos.le]
        have := Real.log_le_sub_one_of_pos hlogT_pos; unfold L_2 at hL2; linarith
      have hmul : 4 * (Real.log T) ^ (1 / 4 : ℝ) ≤ (Real.log T) ^ (3 / 4 : ℝ) := by
        calc 4 * (Real.log T) ^ (1 / 4 : ℝ) ≤ (Real.log T) ^ (1 / 2 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hge4 hpos4.le
          _ = (Real.log T) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hlogT_pos]; norm_num
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hL2_le (by positivity))
  have hre : (P_x xm δm s + Q_sq_x xm δm s).re ≤ 3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) := by
    rw [Complex.add_re]
    have h1 := (Complex.re_le_norm (P_x xm δm s)).trans (hP_bd.trans (mul_le_mul_of_nonneg_left hsqrt_xm (by positivity)))
    have h2 := (Complex.re_le_norm (Q_sq_x xm δm s)).trans hQ_bd
    linarith
  have hC2_div : C₂_bfh / βm ≤ C₂_grid / βm := div_le_div_of_nonneg_right hC2_le hβm_pos.le
  unfold genVMax
  have hrew : 2 * C₂_grid / βm = C₂_grid / βm + C₂_grid / βm := by ring
  linarith

/-! ## 2. Master 4-Region Pointwise Majorant Theorem -/

/-- **Master Continuous-Abscissa 4-Region Pointwise Harper Majorant (`sig_harper_pointwise_majorant`):** -/
theorem sig_harper_pointwise_majorant
    {k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε T γ : ℝ} {K : ℕ}
    (hk : 0 < k) (hC2_le : C₂_bfh ≤ C₂_grid) (hC2 : 1 ≤ C₂_grid) (hCconst : 0 ≤ C_const)
    (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hσ : 0 ≤ σ)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hβ0_le : genBeta β_K r K 0 ≤ 1 / (L_2 T) ^ 2)
    (hβmin_le : genBetaMin lam T ≤ genBeta β_K r K 0)
    (hx_min : 4 ≤ T ^ genBetaMin lam T)
    (hCconst_le : 16 * (C_const + 1) ≤ genV0 C₂_grid β_K r K)
    (_hV0_big : 16 * C₂_grid ≤ genV0 C₂_grid β_K r K)
    (hVmax_big : 3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂_grid / genBetaMin lam T)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) *
      (10 + 2 * Z_lam lam) ≤ 1)
    (hm0_le : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hBFH : ∀ β : ℝ, genBetaMin lam T ≤ β → β ≤ β_K →
      W_delta σ γ ≤
        (P_x (T ^ β) (sigmaShiftDelta T lam σ β) (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) +
         Q_sq_x (T ^ β) (sigmaShiftDelta T lam σ β) (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).re +
          C₂_bfh / β + C_const) :
    Real.exp (2 * k * W_delta σ γ) ≤
      sigHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε K T
        (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  have hβmin_pos : 0 < genBetaMin lam T := genBetaMin_pos hlam0 hT
  have hx0_ge4 : 4 ≤ genCutoff β_K r K T 0 :=
    hx_min.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hβmin_le)
  have hβ_in : ∀ i : ℕ, genBetaMin lam T ≤ genBeta β_K r K i ∧ genBeta β_K r K i ≤ β_K := fun i =>
    ⟨hβmin_le.trans (genBeta_mono hβ hr1 K (Nat.zero_le i)), genBeta_le_top hβ hr1 K i⟩
  have hsq_nn_all : ∀ ℓ : ℕ, 0 ≤ sigSqMajorantAt k β_K r A_step M_w lam σ ε K T ℓ s := fun ℓ => by
    unfold sigSqMajorantAt
    exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hnn1 : 0 ≤ Real.exp (2 * k * (C₂_bfh / β_K + C_const)) *
      sigSqMajorantAt k β_K r A_step M_w lam σ ε K T K s :=
    mul_nonneg (Real.exp_pos _).le (hsq_nn_all K)
  have hnn2 : 0 ≤ ∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
      Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
        sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) s *
        (‖sigF β_K r lam σ K T ℓ j s‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) := by
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun ℓ _ => ?_
    have hβj_nn : 0 ≤ genBeta β_K r K j := (genBeta_pos hβ hr1 K j).le
    have hA_nn : 0 ≤ genA β_K r A_step M_w K j := by
      cases j with
      | zero => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβj_nn _)
      | succ j => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβj_nn _)
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hsq_nn_all (j - 1))) (pow_nonneg (div_nonneg (norm_nonneg _) hA_nn) _)
  have hA0_pos : 0 < genA β_K r A_step M_w K 0 := by
    dsimp only [genA]; have := genBeta_pos hβ hr1 K 0; positivity
  have hnn3 : 0 ≤ ∑ ℓ ∈ Finset.range (K + 1),
      Real.exp (2 * k * genV0 C₂_grid β_K r K) *
        (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
          (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
            (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))) s‖ ^ 2 /
          (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (pow_nonneg hA0_pos.le _))
  have hnn4 : 0 ≤ sigReg4Majorant k C₂_grid β_K r lam σ K T s := by
    unfold sigReg4Majorant; exact Finset.sum_nonneg fun _ _ => by positivity
  by_cases hS0 : ∃ ℓ ≤ K, genA β_K r A_step M_w K 0 < ‖sigF β_K r lam σ K T ℓ 0 s‖
  · by_cases hW_le : W_delta σ γ ≤ genV0 C₂_grid β_K r K
    · obtain ⟨ℓ, hℓK, hfail0⟩ := hS0
      have heval0 : dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
          (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
            (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))) s =
          (sigF β_K r lam σ K T ℓ 0 s) ^ genM β_K r ε K 0 := by
        have hX : ∀ n : ℕ, isSmoothOn (genBlock β_K r K T 0) n →
            n.primeFactorsList.length ≤ genM β_K r ε K 0 →
            n ≤ ⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0 := fun n hsm hlen =>
          genSmooth_le_pow (genBlock_le_cutoff β_K r K T 0) (Nat.le_floor (by norm_num; linarith only [hx0_ge4])) hsm hlen
        simpa [sigF] using dirichletPolyAt_blockHom_eq (genBlock_prime β_K r K T 0) (genM β_K r ε K 0)
          (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0) _ s hX
      have hrat : 1 ≤ ‖sigF β_K r lam σ K T ℓ 0 s‖ ^ (2 * genM β_K r ε K 0) /
          (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0) := by
        rw [one_le_div (pow_pos hA0_pos _)]; exact pow_le_pow_left₀ hA0_pos.le hfail0.le _
      have hterm : Real.exp (2 * k * W_delta σ γ) ≤
          Real.exp (2 * k * genV0 C₂_grid β_K r K) *
            (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
              (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
                (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))) s‖ ^ 2 /
              (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0)) := by
        rw [heval0, norm_pow, ← pow_mul, mul_comm (genM β_K r ε K 0) 2]
        calc Real.exp (2 * k * W_delta σ γ)
            ≤ Real.exp (2 * k * genV0 C₂_grid β_K r K) * 1 := by
              rw [mul_one]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hW_le (by positivity))
          _ ≤ _ := mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le
      have hle_sum := Finset.single_le_sum
        (f := fun ℓ => Real.exp (2 * k * genV0 C₂_grid β_K r K) *
          (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
            (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
              (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))) s‖ ^ 2 /
            (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0)))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : ℓ < K + 1))
      unfold sigHarperMajorantTotal; linarith
    · push Not at hW_le
      have hW_le_max : W_delta σ γ ≤ genVMax C₂_grid lam T :=
        sig_W_delta_le_genVMax hlam0 hlam1 hσ hC2_le hC2 hMw1 hT hL2 hx_min hL_ratio hVmax_big hMw
          (hBFH _ le_rfl (hβmin_le.trans (genBeta_le_top hβ hr1 K 0)))
      set n := Nat.floor (W_delta σ γ)
      have hV0_pos : 0 < genV0 C₂_grid β_K r K := by linarith
      have hn_in : n ∈ Finset.Icc (Nat.floor (genV0 C₂_grid β_K r K)) (Nat.ceil (genVMax C₂_grid lam T)) :=
        Finset.mem_Icc.mpr ⟨Nat.floor_mono hW_le.le, (Nat.floor_le_ceil _).trans (Nat.ceil_mono hW_le_max)⟩
      have hn_ge_half : genV0 C₂_grid β_K r K / 2 ≤ (n : ℝ) := by linarith [(Nat.sub_one_lt_floor (W_delta σ γ)).le]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hW_lt_n1 : W_delta σ γ ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      have hn_le_W : (n : ℝ) ≤ W_delta σ γ := Nat.floor_le (by linarith)
      set βn := genReg4Beta C₂_grid n
      have hβn_hi : βn ≤ β_K := by
        have h1 : βn ≤ genBeta β_K r K 0 := by
          unfold βn genReg4Beta
          have hβ0_pos : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
          rw [div_le_iff₀ (by linarith)]
          have hV0_lt : genV0 C₂_grid β_K r K < (n : ℝ) + 1 := lt_trans hW_le (Nat.lt_floor_add_one _)
          unfold genV0 at hV0_lt
          linarith [(div_lt_iff₀ hβ0_pos).mp hV0_lt]
        exact h1.trans (genBeta_le_top hβ hr1 K 0)
      have hβn_lo : genBetaMin lam T ≤ βn := by
        unfold βn genReg4Beta; rw [le_div_iff₀ (by linarith)]
        have h3 : (n : ℝ) ≤ 2 * C₂_grid / genBetaMin lam T := hn_le_W.trans hW_le_max
        have h2 := (le_div_iff₀ hβmin_pos).mp (show ((n : ℝ) + 1) / 2 ≤ 2 * C₂_grid / genBetaMin lam T by linarith)
        linarith
      have hbfh_n := hBFH βn hβn_lo hβn_hi
      have hC2n : C₂_bfh / βn ≤ (n : ℝ) / 4 + 1 / 4 := by
        unfold βn genReg4Beta
        have h1 := div_le_div_of_nonneg_right hC2_le (by positivity : 0 ≤ 4 * C₂_grid / ((n : ℝ) + 1))
        have h2 : C₂_grid / (4 * C₂_grid / ((n : ℝ) + 1)) = ((n : ℝ) + 1) / 4 := by
          field_simp [(show C₂_grid ≠ 0 by linarith), (show (n : ℝ) + 1 ≠ 0 by linarith)]
        linarith
      have hPQ_big : (n : ℝ) / 2 ≤ (P_x (T ^ βn) (sigmaShiftDelta T lam σ βn) s +
          Q_sq_x (T ^ βn) (sigmaShiftDelta T lam σ βn) s).re := by linarith
      have hdisj : (n : ℝ) / 4 ≤ ‖P_x (T ^ βn) (sigmaShiftDelta T lam σ βn) s‖ ∨
          (n : ℝ) / 4 ≤ ‖Q_sq_x (T ^ βn) (sigmaShiftDelta T lam σ βn) s‖ := by
        by_contra hnot; push Not at hnot
        have h1 := (Complex.re_le_norm (P_x (T ^ βn) (sigmaShiftDelta T lam σ βn) s)).trans_lt hnot.1
        have h2 := (Complex.re_le_norm (Q_sq_x (T ^ βn) (sigmaShiftDelta T lam σ βn) s)).trans_lt hnot.2
        rw [Complex.add_re] at hPQ_big; linarith only [h1, h2, hPQ_big]
      set xn := T ^ βn; set δn := sigmaShiftDelta T lam σ βn
      set mp := genReg4MP C₂_grid n; set mq := genReg4MQ C₂_grid n
      have hbr : 1 ≤ ‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s‖ ^ 2 /
            ((n : ℝ) / 4) ^ (2 * mp) +
          ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s‖ ^ 2 /
            ((n : ℝ) / 4) ^ (2 * mq) := by
        rcases hdisj with hP | hQ
        · have hev : dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s = (P_x xn δn s) ^ mp := by
            have hxn4 : 4 ≤ xn := hx_min.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT]) hβn_lo)
            have hX : ∀ m : ℕ, isSmoothOn (primeSet xn) m → m.primeFactorsList.length ≤ mp → m ≤ ⌊xn⌋₊ ^ mp :=
              fun m hsm hlen => genSmooth_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
                (Nat.le_floor (by norm_num; linarith only [hxn4])) hsm hlen
            simpa [P_x] using dirichletPolyAt_blockHom_eq (primeSet_prime xn) mp (⌊xn⌋₊ ^ mp) _ s hX
          rw [hev, norm_pow, ← pow_mul, mul_comm mp 2]
          have h1 : 1 ≤ ‖P_x xn δn s‖ ^ (2 * mp) / ((n : ℝ) / 4) ^ (2 * mp) := by
            rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ (by positivity) hP _
          have h2 : 0 ≤ ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s‖ ^ 2 /
              ((n : ℝ) / 4) ^ (2 * mq) := by positivity
          linarith
        · have hev : dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s =
              (Q_sq_x xn δn s) ^ mq := by
            have hX : ∀ q, isSmoothOn (primeSet (Real.sqrt xn)) q → q.primeFactorsList.length ≤ mq → q ^ 2 ≤ ⌊xn⌋₊ ^ mq := fun q hsm hlen => by
              have hxn4 : 4 ≤ xn := hx_min.trans (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T) hβn_lo)
              have hq : q ≤ ⌊Real.sqrt xn⌋₊ ^ mq :=
                genSmooth_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
                  (Nat.le_floor (by
                    have : (2 : ℝ) ≤ Real.sqrt xn := by rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hxn4
                    norm_num; linarith)) hsm hlen
              have hsq : ⌊Real.sqrt xn⌋₊ ^ 2 ≤ ⌊xn⌋₊ := Nat.le_floor (by
                have h1 : (⌊Real.sqrt xn⌋₊ : ℝ) ^ 2 ≤ xn :=
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
                    (Real.sq_sqrt (Real.rpow_nonneg (by linarith) _))
                exact_mod_cast h1)
              calc q ^ 2 ≤ (⌊Real.sqrt xn⌋₊ ^ mq) ^ 2 := Nat.pow_le_pow_left hq 2
                _ = (⌊Real.sqrt xn⌋₊ ^ 2) ^ mq := by rw [← pow_mul, ← pow_mul, mul_comm]
                _ ≤ ⌊xn⌋₊ ^ mq := Nat.pow_le_pow_left hsq mq
            simpa [Q_sq_x] using dirichletPolyAt_sqHom_eq (primeSet_prime (Real.sqrt xn)) mq (⌊xn⌋₊ ^ mq) _ s hX
          rw [hev, norm_pow, ← pow_mul, mul_comm mq 2]
          have h1 : 1 ≤ ‖Q_sq_x xn δn s‖ ^ (2 * mq) / ((n : ℝ) / 4) ^ (2 * mq) := by
            rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ (by positivity) hQ _
          have h2 : 0 ≤ ‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s‖ ^ 2 /
              ((n : ℝ) / 4) ^ (2 * mp) := by positivity
          linarith
      have hterm : Real.exp (2 * k * W_delta σ γ) ≤
          Real.exp (2 * k * ((n : ℝ) + 1)) *
            (‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s‖ ^ 2 / ((n : ℝ) / 4) ^ (2 * mp) +
             ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s‖ ^ 2 / ((n : ℝ) / 4) ^ (2 * mq)) :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hW_lt_n1 (by positivity))).trans
          (le_mul_of_one_le_right (Real.exp_pos _).le hbr)
      have hle4 : Real.exp (2 * k * W_delta σ γ) ≤ sigReg4Majorant k C₂_grid β_K r lam σ K T s :=
        hterm.trans (Finset.single_le_sum (f := fun m : ℕ =>
          let βm := genReg4Beta C₂_grid m; let xm := T ^ βm; let δm := sigmaShiftDelta T lam σ βm
          let m_p := genReg4MP C₂_grid m; let m_q := genReg4MQ C₂_grid m
          Real.exp (2 * k * ((m : ℝ) + 1)) *
            (‖dirichletPolyAt (⌊xm⌋₊ ^ m_p) (blockHomCoeff (primeSet xm) m_p (c_prime xm δm)) s‖ ^ 2 / ((m : ℝ) / 4) ^ (2 * m_p) +
             ‖dirichletPolyAt (⌊xm⌋₊ ^ m_q) (sqHomCoeff (primeSet (Real.sqrt xm)) m_q (c_primeSq xm δm)) s‖ ^ 2 / ((m : ℝ) / 4) ^ (2 * m_q)))
          (fun _ _ => by positivity) hn_in)
      unfold sigHarperMajorantTotal; linarith
  · push Not at hS0
    by_cases hAll : ∀ i ≤ K, ∀ ℓ : ℕ, i ≤ ℓ → ℓ ≤ K → ‖sigF β_K r lam σ K T ℓ i s‖ ≤ genA β_K r A_step M_w K i
    · have hbfhK := hBFH (genBeta β_K r K K) (hβ_in K).1 (hβ_in K).2
      rw [genBeta_last] at hbfhK
      have hsqK := sig_sq_majorant_pointwise (ε := ε) hk hβ hβ1 hr1 hr2 hA1 hMw1 hlam0 hσ hβ_small hT hL2
        hβ0_le hx0_ge4 hsmall_sp hm0_le hMw le_rfl γ (fun i hi => hAll i hi K hi le_rfl)
      have hR1 : Real.exp (2 * k * W_delta σ γ) ≤
          Real.exp (2 * k * (C₂_bfh / β_K + C_const)) * sigSqMajorantAt k β_K r A_step M_w lam σ ε K T K s := by
        have h1 : Real.exp (2 * k * W_delta σ γ) ≤
            Real.exp (2 * k * (P_x (T ^ β_K) (sigmaShiftDelta T lam σ β_K) s +
              Q_sq_x (T ^ β_K) (sigmaShiftDelta T lam σ β_K) s).re) *
            Real.exp (2 * k * (C₂_bfh / β_K + C_const)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        rw [genCutoff, genBeta_last] at hsqK
        calc Real.exp (2 * k * W_delta σ γ)
            ≤ sigSqMajorantAt k β_K r A_step M_w lam σ ε K T K s * Real.exp (2 * k * (C₂_bfh / β_K + C_const)) :=
              h1.trans (mul_le_mul_of_nonneg_right hsqK (Real.exp_pos _).le)
          _ = _ := mul_comm _ _
      unfold sigHarperMajorantTotal; linarith
    · push Not at hAll
      set BadJ : Finset ℕ := (Finset.Icc 1 K).filter (fun j => ∃ ℓ ∈ Finset.Icc j K,
        genA β_K r A_step M_w K j < ‖sigF β_K r lam σ K T ℓ j s‖)
      have hBad_ne : BadJ.Nonempty := by
        obtain ⟨i, hiK, ℓ, hiℓ, hℓK, hgt⟩ := hAll
        have hi1 : 1 ≤ i := by
          by_contra h0; have : i = 0 := by omega
          subst this; linarith [hS0 ℓ hℓK]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hiK⟩, ⟨ℓ, Finset.mem_Icc.mpr ⟨hiℓ, hℓK⟩, hgt⟩⟩⟩
      set j := BadJ.min' hBad_ne
      have hj_mem : j ∈ BadJ := Finset.min'_mem BadJ hBad_ne
      have hj_Icc : j ∈ Finset.Icc 1 K := (Finset.mem_filter.mp hj_mem).1
      obtain ⟨ℓ, hℓ_Icc, hfail⟩ := (Finset.mem_filter.mp hj_mem).2
      have hgood_prev : ∀ i ≤ j - 1, ‖sigF β_K r lam σ K T (j - 1) i s‖ ≤ genA β_K r A_step M_w K i := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0; exact hS0 (j - 1) (by have := (Finset.mem_Icc.mp hj_Icc).2; omega)
        · by_contra hgt; push Not at hgt
          have hiBad : i ∈ BadJ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hj_Icc).2; omega⟩,
            ⟨j - 1, Finset.mem_Icc.mpr ⟨hi, by have := (Finset.mem_Icc.mp hj_Icc).2; omega⟩, hgt⟩⟩
          have := Finset.min'_le BadJ i hiBad
          have := (Finset.mem_Icc.mp hj_Icc).1; omega
      have hbfh_p := hBFH (genBeta β_K r K (j - 1)) (hβ_in (j - 1)).1 (hβ_in (j - 1)).2
      have hsq_p := sig_sq_majorant_pointwise (ε := ε) hk hβ hβ1 hr1 hr2 hA1 hMw1 hlam0 hσ hβ_small hT hL2
        hβ0_le hx0_ge4 hsmall_sp hm0_le hMw (by have := (Finset.mem_Icc.mp hj_Icc).2; omega) γ hgood_prev
      have hAj_pos : 0 < genA β_K r A_step M_w K j := by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_Icc).1
        cases j with | zero => omega | succ j' => dsimp only [genA]; have := genBeta_pos hβ hr1 K (j' + 1); positivity
      have hrat : 1 ≤ (‖sigF β_K r lam σ K T ℓ j s‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) :=
        one_le_pow₀ ((one_le_div hAj_pos).mpr hfail.le)
      have hC2_p : C₂_bfh / genBeta β_K r K (j - 1) ≤ C₂_grid / genBeta β_K r K (j - 1) :=
        div_le_div_of_nonneg_right hC2_le (genBeta_pos hβ hr1 K (j - 1)).le
      have hterm : Real.exp (2 * k * W_delta σ γ) ≤
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
            sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) s *
            (‖sigF β_K r lam σ K T ℓ j s‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) := by
        have h1 : Real.exp (2 * k * W_delta σ γ) ≤
            Real.exp (2 * k * (P_x (genCutoff β_K r K T (j - 1)) (sigmaShiftDelta T lam σ (genBeta β_K r K (j - 1))) s +
              Q_sq_x (genCutoff β_K r K T (j - 1)) (sigmaShiftDelta T lam σ (genBeta β_K r K (j - 1))) s).re) *
            Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) := by
          rw [← Real.exp_add]
          unfold genCutoff
          exact Real.exp_le_exp.mpr (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have h2 : Real.exp (2 * k * W_delta σ γ) ≤
            Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
              sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) s :=
          (h1.trans (mul_le_mul_of_nonneg_right hsq_p (Real.exp_pos _).le)).trans_eq (mul_comm _ _)
        exact h2.trans (le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le (hsq_nn_all (j - 1))) hrat)
      have hinner := Finset.single_le_sum (f := fun ℓ' =>
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
            sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) s *
            (‖sigF β_K r lam σ K T ℓ' j s‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j))
        (fun _ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (hsq_nn_all (j - 1)))
          (pow_nonneg (div_nonneg (norm_nonneg _) hAj_pos.le) _)) hℓ_Icc
      have houter := Finset.single_le_sum (f := fun j' => ∑ ℓ' ∈ Finset.Icc j' K,
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j' - 1) + C_const)) *
            sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j' - 1) s *
            (‖sigF β_K r lam σ K T ℓ' j' s‖ / genA β_K r A_step M_w K j') ^ (2 * genM β_K r ε K j'))
        (fun j' _ => Finset.sum_nonneg fun _ _ => by
          have hβj'_nn : 0 ≤ genBeta β_K r K j' := (genBeta_pos hβ hr1 K j').le
          have hAj'_nn : 0 ≤ genA β_K r A_step M_w K j' := by
            cases j' with
            | zero => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβj'_nn _)
            | succ j'' => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβj'_nn _)
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hsq_nn_all (j' - 1)))
            (pow_nonneg (div_nonneg (norm_nonneg _) hAj'_nn) _)) hj_Icc
      unfold sigHarperMajorantTotal; linarith

/-! ## 3. Nonnegativity & Continuity of `sigHarperMajorantTotal` -/

lemma sigHarperMajorantTotal_nonneg {k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε T : ℝ} {K : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (s : ℂ) :
    0 ≤ sigHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε K T s := by
  have hsq : ∀ ℓ, 0 ≤ sigSqMajorantAt k β_K r A_step M_w lam σ ε K T ℓ s := fun _ => by
    unfold sigSqMajorantAt
    exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hA : ∀ j, 0 ≤ genA β_K r A_step M_w K j := fun j => by
    have hβj : 0 ≤ genBeta β_K r K j := (genBeta_pos hβ hr1 K j).le
    cases j with
    | zero => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβj _)
    | succ j => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβj _)
  unfold sigHarperMajorantTotal sigReg4Majorant
  exact add_nonneg
    (add_nonneg
      (add_nonneg (mul_nonneg (Real.exp_pos _).le (hsq K))
        (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (hsq (j - 1))) (pow_nonneg (div_nonneg (norm_nonneg _) (hA j)) _)))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (pow_nonneg (hA 0) _))))
    (Finset.sum_nonneg fun _ _ => by positivity)

lemma continuous_sum_finset_bridge {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun u => ∑ i ∈ s, f i u) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_norm_dirichletPolyAt (X : ℕ) (a : ℕ → ℂ) :
    Continuous (fun u : ℝ => ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) := by
  have hsq := continuous_norm_sq_dirichletPolyAt X a
  have heq : (fun u : ℝ => ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) =
      fun u : ℝ => Real.sqrt (‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) := by
    ext u; exact (Real.sqrt_sq (norm_nonneg _)).symm
  rw [heq]; exact Real.continuous_sqrt.comp hsq

lemma continuous_norm_sigF (β_K r lam σ : ℝ) (K : ℕ) (T : ℝ) (ℓ j : ℕ) :
    Continuous (fun u : ℝ => ‖sigF β_K r lam σ K T ℓ j (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) := by
  unfold sigF
  refine Continuous.norm (continuous_sum_finset_bridge _ fun p hp => ?_)
  have hpr := genBlock_prime β_K r K T j p hp
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
  refine continuous_const.mul ?_
  have hmap : Continuous (fun u : ℝ => -(((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by fun_prop
  exact (Complex.continuous_exp.comp ((continuous_const (y := Complex.log (p : ℂ))).mul hmap)).congr fun u => by
    simp [Complex.cpow_def_of_ne_zero hp_ne]

lemma continuous_sigSqMajorantAt (k β_K r A_step M_w lam σ ε : ℝ) (K : ℕ) (T : ℝ) (ℓ : ℕ) :
    Continuous (fun u : ℝ =>
      sigSqMajorantAt k β_K r A_step M_w lam σ ε K T ℓ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
  unfold sigSqMajorantAt
  refine ((continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).add
    (continuous_sum_finset_bridge _ fun _ _ =>
      (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _)).add
    (continuous_sum_finset_bridge _ fun _ _ =>
      ((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul
        (continuous_norm_dirichletPolyAt _ _)).div_const _)

lemma continuous_sigHarperMajorantTotal (k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε : ℝ)
    (K : ℕ) (T : ℝ) :
    Continuous (fun u : ℝ =>
      sigHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam σ ε K T
        (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
  unfold sigHarperMajorantTotal sigReg4Majorant
  refine (((continuous_const.mul (continuous_sigSqMajorantAt _ _ _ _ _ _ _ _ _ _ _)).add
    (continuous_sum_finset_bridge _ fun _ _ => continuous_sum_finset_bridge _ fun _ _ =>
      (continuous_const.mul (continuous_sigSqMajorantAt _ _ _ _ _ _ _ _ _ _ _)).mul
        (((continuous_norm_sigF _ _ _ _ _ _ _ _).div_const _).pow _))).add
    (continuous_sum_finset_bridge _ fun _ _ =>
      continuous_const.mul ((continuous_norm_sq_dirichletPolyAt _ _).div_const _))).add
    (continuous_sum_finset_bridge _ fun _ _ =>
      continuous_const.mul (((continuous_norm_sq_dirichletPolyAt _ _).div_const _).add
        ((continuous_norm_sq_dirichletPolyAt _ _).div_const _)))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: nonnegativity of `sigHarperMajorantTotal` at `k = 1, β_K = 1/16, r = 2, T = 1000`. -/
example :
    0 ≤ sigHarperMajorantTotal 1 2 2 1 (1 / 16) 2 2 2 1 (1 / 4) (1 / 4) 1 1000
      (((1 / 2 : ℝ) : ℂ) + ((1000 : ℝ) : ℂ) * Complex.I) :=
  sigHarperMajorantTotal_nonneg (by norm_num) one_lt_two (by norm_num) (by norm_num) _

end BallotBessel.TopSliver
