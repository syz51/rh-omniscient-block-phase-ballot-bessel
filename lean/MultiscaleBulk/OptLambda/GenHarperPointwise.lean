/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperSqMajorant

/-!
# Paper B2-5 Wave 2A — General-`(λ, C₂, β_K, r, ε)` 4-Region Pointwise Majorant (`GenHarperPointwise`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) 4-region pointwise
Harper majorant on any zero `ρ` satisfying a general-`λ` `BFH` prime+prime-square bound on
`β ∈ [genBetaMin lam T, β_K]` (works uniformly for BOTH `B_L` and `B_Whit`, and both `K = 0`
and `K ≥ 1`!):
1. `genBetaMin`, `genV0`, `genVMax`, `genReg4Majorant` & `gen_W_delta_le_genVMax`: Region 4
   (`S(0)` large-`G`) homogeneous `blockHomCoeff` + `sqHomCoeff` majorant.
2. `genHarperMajorantTotal` & `gen_harper_pointwise_majorant`: exhaustive 4-region decomposition
   (`T_hol`, `S_hol(j, ℓ)`, `S(0)` small-`G`, `S(0)` large-`G`) with exact `exp(2 k C₂_bfh / β_K)`
   in Region 1.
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

/-! ## 1. Region 4 (`S(0)` Large-`G`) Definitions & `W_delta` Ceiling -/

/-- Minimum shift exponent `β_min(λ, T) = λ L_2(T) / L_T(T)` where `b = λ / (2π β_min) = b_max(T)`. -/
def genBetaMin (lam T : ℝ) : ℝ :=
  lam * L_2 T / L_T T

/-- Region 3 / Region 4 split threshold `V_0 = 4 C₂_grid / β_0`. -/
def genV0 (C₂_grid β_K r : ℝ) (K : ℕ) : ℝ :=
  4 * C₂_grid / genBeta β_K r K 0

/-- Upper bound `V_max = 2 C₂_grid / β_min` on `W_delta (alpha0 T) γ` over `B_Whit` / `B_L`. -/
def genVMax (C₂_grid lam T : ℝ) : ℝ :=
  2 * C₂_grid / genBetaMin lam T

/-- Region 4 slice exponent `β_n = 4 C₂_grid / (n + 1)` (guarantees `β_n ≤ β_0` for all `n ≥ ⌊V_0⌋`). -/
def genReg4Beta (C₂_grid : ℝ) (n : ℕ) : ℝ :=
  4 * C₂_grid / ((n : ℝ) + 1)

/-- Region 4 homogeneous power for `P_{x_n}`: `m_P = ⌊n / (8 C₂_grid)⌋` (`m_P * β_n ≤ 1/2`). -/
def genReg4MP (C₂_grid : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) / (8 * C₂_grid))

/-- Region 4 homogeneous power for `Q_{sq, x_n}`: `m_Q = ⌊n / (16 C₂_grid)⌋` (`2 m_Q * β_n ≤ 1/2`). -/
def genReg4MQ (C₂_grid : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) / (16 * C₂_grid))

/-- Region 4 (`S(0)` large-`G`) purely homogeneous majorant (`blockHomCoeff` + `sqHomCoeff`). -/
def genReg4Majorant (k C₂_grid β_K r lam : ℝ) (K : ℕ) (T : ℝ) (s : ℂ) : ℝ :=
  ∑ n ∈ Finset.Icc (Nat.floor (genV0 C₂_grid β_K r K)) (Nat.ceil (genVMax C₂_grid lam T)),
    let βn := genReg4Beta C₂_grid n
    let xn := T ^ βn
    let δn := shiftDelta T lam βn
    let mp := genReg4MP C₂_grid n
    let mq := genReg4MQ C₂_grid n
    Real.exp (2 * k * ((n : ℝ) + 1)) *
      (‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s‖ ^ 2 /
          ((n : ℝ) / 4) ^ (2 * mp) +
        ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s‖ ^ 2 /
          ((n : ℝ) / 4) ^ (2 * mq))

/-- Exact identity `lam / (2π * genBetaMin lam T) = b_max T`. -/
lemma div_genBetaMin_eq_b_max {lam T : ℝ} (hlam : 0 < lam) (hT : 1000 ≤ T) :
    lam / (2 * Real.pi * genBetaMin lam T) = b_max T := by
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2 : 0 < L_2 T := L_2_pos (by linarith)
  unfold genBetaMin b_max
  field_simp [hlam.ne', Real.pi_pos.ne', hLT.ne', hL2.ne']

lemma genBetaMin_pos {lam T : ℝ} (hlam : 0 < lam) (hT : 1000 ≤ T) :
    0 < genBetaMin lam T := by
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2 : 0 < L_2 T := L_2_pos (by linarith)
  unfold genBetaMin; positivity

/-- Trivial upper bound `W_delta (alpha0 T) γ ≤ genVMax C₂_grid lam T` from `hBFH` at `β = genBetaMin lam T`. -/
lemma gen_W_delta_le_genVMax {lam C₂_bfh C₂_grid M_w C_const T γ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hC2_le : C₂_bfh ≤ C₂_grid) (_hC2 : 1 ≤ C₂_grid)
    (hMw1 : 1 ≤ M_w) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hx_min : 4 ≤ T ^ genBetaMin lam T)
    (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hbig : 3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂_grid / genBetaMin lam T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hBFH_min : W_delta (alpha0 T) γ ≤
      (P_x (T ^ genBetaMin lam T) (shiftDelta T lam (genBetaMin lam T))
          (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) +
       Q_sq_x (T ^ genBetaMin lam T) (shiftDelta T lam (genBetaMin lam T))
          (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).re +
        C₂_bfh / genBetaMin lam T + C_const) :
    W_delta (alpha0 T) γ ≤ genVMax C₂_grid lam T := by
  set βm := genBetaMin lam T
  set xm := T ^ βm
  set δm := shiftDelta T lam βm
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  have hβm_pos : 0 < βm := genBetaMin_pos hlam0 hT
  have hTpos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hLT_pos : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hβm_le1 : βm ≤ 1 := by
    have h1 : lam * L_2 T ≤ L_T T := by
      have hL2_le : L_2 T ≤ Real.log T / 2 := by
        unfold L_2
        have hsq : Real.log (Real.log T) ≤ 2 * Real.sqrt (Real.log T) := by
          have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogT_pos)
          rw [Real.log_sqrt hlogT_pos.le] at this; linarith
        have h4 : 4 ≤ Real.sqrt (Real.log T) := by
          rw [Real.le_sqrt (by norm_num) hlogT_pos.le]
          have : 64 ≤ Real.log (Real.log T) := hL2
          have := Real.log_le_sub_one_of_pos hlogT_pos; linarith
        have : 2 * Real.sqrt (Real.log T) ≤ Real.log T / 2 := by
          have hsq' : (Real.sqrt (Real.log T)) ^ 2 = Real.log T := Real.sq_sqrt hlogT_pos.le
          nlinarith
        linarith
      nlinarith
    exact (div_le_one hLT_pos).mpr h1
  -- Bound `‖P_{x_m}‖ ≤ 2 M_w √x_m`
  have hP_bd : ‖P_x xm δm s‖ ≤ 2 * M_w * Real.sqrt xm := by
    unfold P_x
    have hterm : ∀ p ∈ primeSet xm, ‖c_prime xm δm p * (p : ℂ) ^ (-s)‖ ≤ M_w * ((1 : ℝ) / Real.sqrt (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hpx : (p : ℝ) ≤ xm :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊xm⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      rw [norm_mul, norm_prime_cpow_half p hpr.one_le γ]
      exact mul_le_mul_of_nonneg_right (norm_c_prime_le hT hlam0 hβm_pos (by linarith) hpr hpx hMw) (by positivity)
    calc ‖∑ p ∈ primeSet xm, c_prime xm δm p * (p : ℂ) ^ (-s)‖
        ≤ ∑ p ∈ primeSet xm, M_w * ((1 : ℝ) / Real.sqrt (p : ℝ)) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = M_w * ∑ p ∈ primeSet xm, (1 : ℝ) / Real.sqrt (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ M_w * (2 * Real.sqrt xm) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_prime_le (by linarith)) (by positivity)
      _ = 2 * M_w * Real.sqrt xm := by ring
  -- Bound `√x_m ≤ (log T)^{3/4}`
  have hsqrt_xm : Real.sqrt xm ≤ (Real.log T) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le, Real.rpow_def_of_pos hTpos,
      Real.rpow_def_of_pos hlogT_pos]
    apply Real.exp_le_exp.mpr
    have hratio : Real.log T / L_T T ≤ 3 / 2 := by rw [div_le_iff₀ hLT_pos]; linarith
    have hexp : βm * (1 / 2) * Real.log T = (lam / 2) * (Real.log T / L_T T) * L_2 T := by
      dsimp only [βm]; unfold genBetaMin; ring
    rw [mul_comm (Real.log T), hexp]
    have hcoef : (lam / 2) * (Real.log T / L_T T) ≤ 3 / 4 := by nlinarith
    have hL2_nn : 0 ≤ L_2 T := by linarith
    unfold L_2 at hL2_nn ⊢; nlinarith
  -- Bound `‖Q_{sq, x_m}‖ ≤ M_w * L_2 T ≤ M_w * (log T)^{3/4}`
  have hQ_bd : ‖Q_sq_x xm δm s‖ ≤ M_w * (Real.log T) ^ (3 / 4 : ℝ) := by
    have h1 := norm_Q_sq_all_le hT hlam0 hβm_pos hβm_le1 hx_min hL2 hMw1 hMw γ
    have hL2_le : L_2 T ≤ (Real.log T) ^ (3 / 4 : ℝ) := by
      unfold L_2
      have hpos4 : 0 < (Real.log T) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlogT_pos _
      have hlog4 := Real.log_le_sub_one_of_pos hpos4
      rw [Real.log_rpow hlogT_pos] at hlog4
      have hge4 : 4 ≤ (Real.log T) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hlogT_pos.le]
        have h1 : 64 ≤ Real.log (Real.log T) := hL2
        have h2 := Real.log_le_sub_one_of_pos hlogT_pos; linarith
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

/-! ## 2. Master 4-Region Pointwise Majorant `genHarperMajorantTotal` -/

/-- Master 4-region pointwise majorant (`T_hol` + `S_hol` + `S(0)` small-`G` + `S(0)` large-`G`). -/
def genHarperMajorantTotal (k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε : ℝ) (K : ℕ) (T : ℝ)
    (s : ℂ) : ℝ :=
  -- Region 1 (`T_hol`): exact `C₂_bfh / β_K`!
  Real.exp (2 * k * (C₂_bfh / β_K + C_const)) *
    genSqMajorantAt k β_K r A_step M_w lam ε K T K s +
  -- Region 2 (`S_hol(j, ℓ)` for `1 ≤ j ≤ K`, `j ≤ ℓ ≤ K`)
  ∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
    Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
      genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) s *
      (‖genF β_K r lam K T ℓ j s‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) +
  -- Region 3 (`S(0)` small-`G`)
  ∑ ℓ ∈ Finset.range (K + 1),
    Real.exp (2 * k * genV0 C₂_grid β_K r K) *
      (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
        (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
          (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) s‖ ^ 2 /
        (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0)) +
  -- Region 4 (`S(0)` large-`G`)
  genReg4Majorant k C₂_grid β_K r lam K T s

/-- **Master 4-Region Pointwise Harper Majorant (`gen_harper_pointwise_majorant`):**
Under a general-`λ` `BFH` prime+prime-square bound valid on `β ∈ [genBetaMin lam T, β_K]`,
`exp(2 k W_delta (alpha0 T) γ) ≤ genHarperMajorantTotal ... (1/2 + i γ)`. -/
theorem gen_harper_pointwise_majorant
    {k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε T γ : ℝ} {K : ℕ}
    (hk : 0 < k) (hC2_le : C₂_bfh ≤ C₂_grid) (hC2 : 1 ≤ C₂_grid) (hCconst : 0 ≤ C_const)
    (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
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
      W_delta (alpha0 T) γ ≤
        (P_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) +
         Q_sq_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).re +
          C₂_bfh / β + C_const) :
    Real.exp (2 * k * W_delta (alpha0 T) γ) ≤
      genHarperMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε K T
        (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  have hβmin_pos : 0 < genBetaMin lam T := genBetaMin_pos hlam0 hT
  have hx0_ge4 : 4 ≤ genCutoff β_K r K T 0 :=
    hx_min.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hβmin_le)
  have hβ_in : ∀ i : ℕ, genBetaMin lam T ≤ genBeta β_K r K i ∧ genBeta β_K r K i ≤ β_K := fun i =>
    ⟨hβmin_le.trans (genBeta_mono hβ hr1 K (Nat.zero_le i)), genBeta_le_top hβ hr1 K i⟩
  -- Helper: nonnegativity of the 4 regions
  have hnn1 : 0 ≤ Real.exp (2 * k * (C₂_bfh / β_K + C_const)) *
      genSqMajorantAt k β_K r A_step M_w lam ε K T K s := by
    apply mul_nonneg (Real.exp_pos _).le; unfold genSqMajorantAt
    exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hnn2 : 0 ≤ ∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
      Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
        genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) s *
        (‖genF β_K r lam K T ℓ j s‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) := by
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun ℓ _ => ?_
    have hsq_nn : 0 ≤ genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) s := by
      unfold genSqMajorantAt
      exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
        (Finset.sum_nonneg fun _ _ => by positivity)
    have hβj_nn : 0 ≤ genBeta β_K r K j := (genBeta_pos hβ hr1 K j).le
    have hA_nn : 0 ≤ genA β_K r A_step M_w K j := by
      cases j with
      | zero => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβj_nn _)
      | succ j => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβj_nn _)
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hsq_nn) (pow_nonneg (div_nonneg (norm_nonneg _) hA_nn) _)
  have hA0_pos : 0 < genA β_K r A_step M_w K 0 := by
    dsimp only [genA]; have := genBeta_pos hβ hr1 K 0; positivity
  have hnn3 : 0 ≤ ∑ ℓ ∈ Finset.range (K + 1),
      Real.exp (2 * k * genV0 C₂_grid β_K r K) *
        (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
          (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
            (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) s‖ ^ 2 /
          (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (pow_nonneg hA0_pos.le _))
  have hnn4 : 0 ≤ genReg4Majorant k C₂_grid β_K r lam K T s := by
    unfold genReg4Majorant; exact Finset.sum_nonneg fun _ _ => by positivity
  -- Check whether `S(0)` holds (`∃ ℓ ≤ K, ‖F_{ℓ, 0}(s)‖ > A_0`)
  by_cases hS0 : ∃ ℓ ≤ K, genA β_K r A_step M_w K 0 < ‖genF β_K r lam K T ℓ 0 s‖
  · -- Regions 3 & 4 (`S(0)`)
    by_cases hW_le : W_delta (alpha0 T) γ ≤ genV0 C₂_grid β_K r K
    · -- Region 3: `W_delta ≤ V_0`
      obtain ⟨ℓ, hℓK, hfail0⟩ := hS0
      have heval0 : dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
          (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
            (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) s =
          (genF β_K r lam K T ℓ 0 s) ^ genM β_K r ε K 0 := by
        have hX : ∀ n : ℕ, isSmoothOn (genBlock β_K r K T 0) n →
            n.primeFactorsList.length ≤ genM β_K r ε K 0 →
            n ≤ ⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0 := fun n hsm hlen =>
          genSmooth_le_pow (genBlock_le_cutoff β_K r K T 0) (Nat.le_floor (by norm_num; linarith only [hx0_ge4])) hsm hlen
        simpa [genF] using dirichletPolyAt_blockHom_eq (genBlock_prime β_K r K T 0) (genM β_K r ε K 0)
          (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0) _ s hX
      have hrat : 1 ≤ ‖genF β_K r lam K T ℓ 0 s‖ ^ (2 * genM β_K r ε K 0) /
          (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0) := by
        rw [one_le_div (pow_pos hA0_pos _)]
        exact pow_le_pow_left₀ hA0_pos.le hfail0.le _
      have hterm : Real.exp (2 * k * W_delta (alpha0 T) γ) ≤
          Real.exp (2 * k * genV0 C₂_grid β_K r K) *
            (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
              (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
                (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) s‖ ^ 2 /
              (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0)) := by
        rw [heval0, norm_pow, ← pow_mul, mul_comm (genM β_K r ε K 0) 2]
        calc Real.exp (2 * k * W_delta (alpha0 T) γ)
            ≤ Real.exp (2 * k * genV0 C₂_grid β_K r K) * 1 := by
              rw [mul_one]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hW_le (by positivity))
          _ ≤ _ := mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le
      have hle_sum := Finset.single_le_sum
        (f := fun ℓ => Real.exp (2 * k * genV0 C₂_grid β_K r K) *
          (‖dirichletPolyAt (⌊genCutoff β_K r K T 0⌋₊ ^ genM β_K r ε K 0)
            (blockHomCoeff (genBlock β_K r K T 0) (genM β_K r ε K 0)
              (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) s‖ ^ 2 /
            (genA β_K r A_step M_w K 0) ^ (2 * genM β_K r ε K 0)))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : ℓ < K + 1))
      unfold genHarperMajorantTotal; linarith
    · -- Region 4: `W_delta > V_0`
      push Not at hW_le
      have hW_le_max : W_delta (alpha0 T) γ ≤ genVMax C₂_grid lam T :=
        gen_W_delta_le_genVMax hlam0 hlam1 hC2_le hC2 hMw1 hT hL2 hx_min hL_ratio hVmax_big hMw
          (hBFH _ le_rfl (hβmin_le.trans (genBeta_le_top hβ hr1 K 0)))
      set n := Nat.floor (W_delta (alpha0 T) γ)
      have hV0_pos : 0 < genV0 C₂_grid β_K r K := by linarith
      have hn_lo : Nat.floor (genV0 C₂_grid β_K r K) ≤ n := Nat.floor_mono hW_le.le
      have hn_hi : n ≤ Nat.ceil (genVMax C₂_grid lam T) :=
        (Nat.floor_le_ceil _).trans (Nat.ceil_mono hW_le_max)
      have hn_in : n ∈ Finset.Icc (Nat.floor (genV0 C₂_grid β_K r K)) (Nat.ceil (genVMax C₂_grid lam T)) :=
        Finset.mem_Icc.mpr ⟨hn_lo, hn_hi⟩
      have hn_ge_half : genV0 C₂_grid β_K r K / 2 ≤ (n : ℝ) := by
        have h1 : W_delta (alpha0 T) γ - 1 ≤ (n : ℝ) := (Nat.sub_one_lt_floor _).le
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hW_lt_n1 : W_delta (alpha0 T) γ ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      have hn_le_W : (n : ℝ) ≤ W_delta (alpha0 T) γ := Nat.floor_le (by linarith)
      set βn := genReg4Beta C₂_grid n
      have hβn_hi : βn ≤ β_K := by
        have h1 : βn ≤ genBeta β_K r K 0 := by
          unfold βn genReg4Beta
          have hβ0_pos : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
          rw [div_le_iff₀ (by linarith)]
          have hV0_lt : genV0 C₂_grid β_K r K < (n : ℝ) + 1 :=
            lt_trans hW_le (Nat.lt_floor_add_one _)
          unfold genV0 at hV0_lt
          have := (div_lt_iff₀ hβ0_pos).mp hV0_lt
          linarith
        exact h1.trans (genBeta_le_top hβ hr1 K 0)
      have hβn_lo : genBetaMin lam T ≤ βn := by
        unfold βn genReg4Beta
        rw [le_div_iff₀ (by linarith)]
        have h1 : (n : ℝ) + 1 ≤ 2 * (2 * C₂_grid / genBetaMin lam T) := by
          have h2 : (1 : ℝ) ≤ 2 * C₂_grid / genBetaMin lam T := by
            have h3 : (n : ℝ) ≤ 2 * C₂_grid / genBetaMin lam T := hn_le_W.trans hW_le_max
            linarith
          have h3 : (n : ℝ) ≤ 2 * C₂_grid / genBetaMin lam T := hn_le_W.trans hW_le_max
          linarith
        have h2 := (le_div_iff₀ hβmin_pos).mp (show ((n : ℝ) + 1) / 2 ≤ 2 * C₂_grid / genBetaMin lam T by linarith)
        linarith
      have hbfh_n := hBFH βn hβn_lo hβn_hi
      have hC2n : C₂_bfh / βn ≤ (n : ℝ) / 4 + 1 / 4 := by
        unfold βn genReg4Beta
        have h1 : C₂_bfh / (4 * C₂_grid / ((n : ℝ) + 1)) ≤ C₂_grid / (4 * C₂_grid / ((n : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hC2_le (by positivity)
        have h2 : C₂_grid / (4 * C₂_grid / ((n : ℝ) + 1)) = ((n : ℝ) + 1) / 4 := by
          field_simp [(show C₂_grid ≠ 0 by linarith), (show (n : ℝ) + 1 ≠ 0 by linarith)]
        linarith
      have hPQ_big : (n : ℝ) / 2 ≤ (P_x (T ^ βn) (shiftDelta T lam βn) s + Q_sq_x (T ^ βn) (shiftDelta T lam βn) s).re := by
        have hCc : C_const + 1 / 4 ≤ (n : ℝ) / 4 := by linarith
        linarith
      -- Either `‖P‖ ≥ n / 4` or `‖Q‖ ≥ n / 4`
      have hdisj : (n : ℝ) / 4 ≤ ‖P_x (T ^ βn) (shiftDelta T lam βn) s‖ ∨
          (n : ℝ) / 4 ≤ ‖Q_sq_x (T ^ βn) (shiftDelta T lam βn) s‖ := by
        by_contra hnot; push Not at hnot
        have h1 := (Complex.re_le_norm (P_x (T ^ βn) (shiftDelta T lam βn) s)).trans_lt hnot.1
        have h2 := (Complex.re_le_norm (Q_sq_x (T ^ βn) (shiftDelta T lam βn) s)).trans_lt hnot.2
        rw [Complex.add_re] at hPQ_big; linarith only [h1, h2, hPQ_big]
      set xn := T ^ βn; set δn := shiftDelta T lam βn
      set mp := genReg4MP C₂_grid n; set mq := genReg4MQ C₂_grid n
      have hbr : 1 ≤ ‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s‖ ^ 2 /
            ((n : ℝ) / 4) ^ (2 * mp) +
          ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s‖ ^ 2 /
            ((n : ℝ) / 4) ^ (2 * mq) := by
        rcases hdisj with hP | hQ
        · have hev : dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s =
              (P_x xn δn s) ^ mp := by
            have hxn4 : 4 ≤ xn := hx_min.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT]) hβn_lo)
            have hX : ∀ m : ℕ, isSmoothOn (primeSet xn) m → m.primeFactorsList.length ≤ mp → m ≤ ⌊xn⌋₊ ^ mp :=
              fun m hsm hlen => genSmooth_le_pow
                (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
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
            have hX : ∀ q, isSmoothOn (primeSet (Real.sqrt xn)) q → q.primeFactorsList.length ≤ mq →
                q ^ 2 ≤ ⌊xn⌋₊ ^ mq := fun q hsm hlen => by
              have hq : q ≤ ⌊Real.sqrt xn⌋₊ ^ mq :=
                genSmooth_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
                  (Nat.le_floor (by
                    have hxn4 : 4 ≤ xn := hx_min.trans (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T) hβn_lo)
                    have : (2 : ℝ) ≤ Real.sqrt xn := by
                      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hxn4
                    norm_num; linarith)) hsm hlen
              have hsq : ⌊Real.sqrt xn⌋₊ ^ 2 ≤ ⌊xn⌋₊ := by
                have h1 : (⌊Real.sqrt xn⌋₊ : ℝ) ^ 2 ≤ xn := by
                  calc (⌊Real.sqrt xn⌋₊ : ℝ) ^ 2 ≤ (Real.sqrt xn) ^ 2 :=
                        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2
                    _ = xn := Real.sq_sqrt (Real.rpow_nonneg (by linarith) _)
                exact Nat.le_floor (by exact_mod_cast h1)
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
      have hterm : Real.exp (2 * k * W_delta (alpha0 T) γ) ≤
          Real.exp (2 * k * ((n : ℝ) + 1)) *
            (‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s‖ ^ 2 /
                ((n : ℝ) / 4) ^ (2 * mp) +
              ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s‖ ^ 2 /
                ((n : ℝ) / 4) ^ (2 * mq)) :=
        calc Real.exp (2 * k * W_delta (alpha0 T) γ)
            ≤ Real.exp (2 * k * ((n : ℝ) + 1)) * 1 := by
              rw [mul_one]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hW_lt_n1 (by positivity))
          _ ≤ _ := mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le
      have hle_sum := Finset.single_le_sum
        (f := fun m : ℕ => Real.exp (2 * k * ((m : ℝ) + 1)) *
          (‖dirichletPolyAt (⌊T ^ genReg4Beta C₂_grid m⌋₊ ^ genReg4MP C₂_grid m)
              (blockHomCoeff (primeSet (T ^ genReg4Beta C₂_grid m)) (genReg4MP C₂_grid m)
                (c_prime (T ^ genReg4Beta C₂_grid m) (shiftDelta T lam (genReg4Beta C₂_grid m)))) s‖ ^ 2 /
              ((m : ℝ) / 4) ^ (2 * genReg4MP C₂_grid m) +
            ‖dirichletPolyAt (⌊T ^ genReg4Beta C₂_grid m⌋₊ ^ genReg4MQ C₂_grid m)
              (sqHomCoeff (primeSet (Real.sqrt (T ^ genReg4Beta C₂_grid m))) (genReg4MQ C₂_grid m)
                (c_primeSq (T ^ genReg4Beta C₂_grid m) (shiftDelta T lam (genReg4Beta C₂_grid m)))) s‖ ^ 2 /
              ((m : ℝ) / 4) ^ (2 * genReg4MQ C₂_grid m)))
        (fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg (div_nonneg (sq_nonneg _) (by positivity))
          (div_nonneg (sq_nonneg _) (by positivity)))) hn_in
      unfold genHarperMajorantTotal genReg4Majorant; linarith
  · -- `¬S(0)`: every `ℓ ≤ K` satisfies `‖F_{ℓ, 0}(s)‖ ≤ A_0`
    push Not at hS0
    by_cases hThol : ∀ i ≤ K, ∀ ℓ, i ≤ ℓ → ℓ ≤ K → ‖genF β_K r lam K T ℓ i s‖ ≤ genA β_K r A_step M_w K i
    · -- Region 1 (`T_hol`)
      have hbfh_K := hBFH β_K (hβmin_le.trans (genBeta_le_top hβ hr1 K 0)) le_rfl
      have hsq_K := gen_sq_majorant_pointwise (k := k) (β_K := β_K) (r := r) (A_step := A_step)
        (M_w := M_w) (lam := lam) (ε := ε) (K := K) (ℓ := K) hk hβ hβ1 hr1 hr2 hA1 hMw1 hlam0
        hβ_small hT hL2 hβ0_le hx0_ge4 hsmall_sp hm0_le hMw le_rfl γ
        (fun i hi => hThol i hi K hi le_rfl)
      have hsq_K' : Real.exp (2 * k * (P_x (T ^ β_K) (shiftDelta T lam β_K) s +
          Q_sq_x (T ^ β_K) (shiftDelta T lam β_K) s).re) ≤
        genSqMajorantAt k β_K r A_step M_w lam ε K T K s := by
        rwa [genCutoff, genBeta_last] at hsq_K
      have h1 : Real.exp (2 * k * W_delta (alpha0 T) γ) ≤
          Real.exp (2 * k * (C₂_bfh / β_K + C_const)) *
            genSqMajorantAt k β_K r A_step M_w lam ε K T K s := by
        calc Real.exp (2 * k * W_delta (alpha0 T) γ)
            ≤ Real.exp (2 * k * ((P_x (T ^ β_K) (shiftDelta T lam β_K) s +
                Q_sq_x (T ^ β_K) (shiftDelta T lam β_K) s).re + C₂_bfh / β_K + C_const)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbfh_K (by positivity))
          _ = Real.exp (2 * k * (C₂_bfh / β_K + C_const)) *
              Real.exp (2 * k * (P_x (T ^ β_K) (shiftDelta T lam β_K) s +
                Q_sq_x (T ^ β_K) (shiftDelta T lam β_K) s).re) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (2 * k * (C₂_bfh / β_K + C_const)) *
              genSqMajorantAt k β_K r A_step M_w lam ε K T K s :=
            mul_le_mul_of_nonneg_left hsq_K' (Real.exp_pos _).le
      unfold genHarperMajorantTotal; linarith only [h1, hnn2, hnn3, hnn4]
    · -- Region 2 (`S_hol(j, ℓ)`): pick minimal `j` where `∃ ℓ ∈ [j, K], ‖F_{ℓ, j}‖ > A_j`
      push Not at hThol
      have hex : ∃ j : ℕ, j ≤ K ∧ ∃ ℓ, j ≤ ℓ ∧ ℓ ≤ K ∧ genA β_K r A_step M_w K j < ‖genF β_K r lam K T ℓ j s‖ := by
        obtain ⟨j, hj, ℓ, h1, h2, h3⟩ := hThol; exact ⟨j, hj, ℓ, h1, h2, h3⟩
      set j := Nat.find hex
      obtain ⟨hjK, ℓ, hjℓ, hℓK, hfail_j⟩ := Nat.find_spec hex
      have hj1 : 1 ≤ j := by
        by_contra h0; push Not at h0
        have hj0 : Nat.find hex = 0 := by omega
        rw [hj0] at hfail_j
        exact absurd hfail_j (not_lt.mpr (hS0 ℓ hℓK))
      have hgood_prev : ∀ i ≤ j - 1, ‖genF β_K r lam K T (j - 1) i s‖ ≤ genA β_K r A_step M_w K i := by
        intro i hi
        by_contra hgt; push Not at hgt
        exact Nat.find_min hex (by omega : i < j) ⟨by omega, j - 1, hi, by omega, hgt⟩
      have hbfh_prev : W_delta (alpha0 T) γ ≤
          (P_x (genCutoff β_K r K T (j - 1)) (shiftDelta T lam (genBeta β_K r K (j - 1))) s +
           Q_sq_x (genCutoff β_K r K T (j - 1)) (shiftDelta T lam (genBeta β_K r K (j - 1))) s).re +
            C₂_bfh / genBeta β_K r K (j - 1) + C_const :=
        hBFH (genBeta β_K r K (j - 1)) (hβ_in (j - 1)).1 (hβ_in (j - 1)).2
      have hsq_prev := gen_sq_majorant_pointwise (k := k) (β_K := β_K) (r := r) (A_step := A_step)
        (M_w := M_w) (lam := lam) (ε := ε) (K := K) (ℓ := j - 1) hk hβ hβ1 hr1 hr2 hA1 hMw1 hlam0
        hβ_small hT hL2 hβ0_le hx0_ge4 hsmall_sp hm0_le hMw (by omega) γ hgood_prev
      have hAj_pos : 0 < genA β_K r A_step M_w K j := by
        cases j with | zero => omega | succ j' => dsimp only [genA]; have := genBeta_pos hβ hr1 K (j' + 1); positivity
      have hrat : 1 ≤ (‖genF β_K r lam K T ℓ j s‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) :=
        one_le_pow₀ ((one_le_div hAj_pos).mpr hfail_j.le)
      have hC2_div : C₂_bfh / genBeta β_K r K (j - 1) ≤ C₂_grid / genBeta β_K r K (j - 1) :=
        div_le_div_of_nonneg_right hC2_le (genBeta_pos hβ hr1 K (j - 1)).le
      have hsingle : Real.exp (2 * k * W_delta (alpha0 T) γ) ≤
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
            genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) s *
            (‖genF β_K r lam K T ℓ j s‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) := by
        have hstep1 : Real.exp (2 * k * W_delta (alpha0 T) γ) ≤
            Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
              genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) s := by
          calc Real.exp (2 * k * W_delta (alpha0 T) γ)
              ≤ Real.exp (2 * k * ((P_x (genCutoff β_K r K T (j - 1))
                    (shiftDelta T lam (genBeta β_K r K (j - 1))) s +
                  Q_sq_x (genCutoff β_K r K T (j - 1))
                    (shiftDelta T lam (genBeta β_K r K (j - 1))) s).re +
                  C₂_grid / genBeta β_K r K (j - 1) + C_const)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            _ = Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
                Real.exp (2 * k * (P_x (genCutoff β_K r K T (j - 1))
                    (shiftDelta T lam (genBeta β_K r K (j - 1))) s +
                  Q_sq_x (genCutoff β_K r K T (j - 1))
                    (shiftDelta T lam (genBeta β_K r K (j - 1))) s).re) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hsq_prev (Real.exp_pos _).le
        have hsq_nn : 0 ≤ genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) s := by
          unfold genSqMajorantAt
          exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
            (Finset.sum_nonneg fun _ _ => by positivity)
        calc Real.exp (2 * k * W_delta (alpha0 T) γ)
            ≤ Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
                genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) s * 1 := by linarith only [hstep1]
          _ ≤ _ := mul_le_mul_of_nonneg_left hrat (mul_nonneg (Real.exp_pos _).le hsq_nn)
      have hle_inner := Finset.single_le_sum
        (f := fun ℓ' => Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
          genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) s *
          (‖genF β_K r lam K T ℓ' j s‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j))
        (fun _ _ => by
          have hsq_nn : 0 ≤ genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) s := by
            unfold genSqMajorantAt
            exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
              (Finset.sum_nonneg fun _ _ => by positivity)
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hsq_nn)
            (pow_nonneg (div_nonneg (norm_nonneg _) hAj_pos.le) _))
        (Finset.mem_Icc.mpr ⟨hjℓ, hℓK⟩)
      have hle_outer := Finset.single_le_sum
        (f := fun j' => ∑ ℓ' ∈ Finset.Icc j' K,
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j' - 1) + C_const)) *
            genSqMajorantAt k β_K r A_step M_w lam ε K T (j' - 1) s *
            (‖genF β_K r lam K T ℓ' j' s‖ / genA β_K r A_step M_w K j') ^ (2 * genM β_K r ε K j'))
        (fun j' _ => Finset.sum_nonneg fun _ _ => by
          have hsq_nn : 0 ≤ genSqMajorantAt k β_K r A_step M_w lam ε K T (j' - 1) s := by
            unfold genSqMajorantAt
            exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
              (Finset.sum_nonneg fun _ _ => by positivity)
          have hβj_nn : 0 ≤ genBeta β_K r K j' := (genBeta_pos hβ hr1 K j').le
          have hA_nn : 0 ≤ genA β_K r A_step M_w K j' := by
            cases j' with
            | zero => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβj_nn _)
            | succ j' => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβj_nn _)
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hsq_nn)
            (pow_nonneg (div_nonneg (norm_nonneg _) hA_nn) _))
        (Finset.mem_Icc.mpr ⟨hj1, hjK⟩)
      unfold genHarperMajorantTotal; linarith only [hsingle, hle_inner, hle_outer, hnn1, hnn3, hnn4]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `genBetaMin` hits `b_max T` exactly. -/
example : (1 / 2 : ℝ) / (2 * Real.pi * genBetaMin (1 / 2) 10000) = b_max 10000 :=
  div_genBetaMin_eq_b_max (by norm_num) (by norm_num)

end MultiscaleBulk.OptLambda
