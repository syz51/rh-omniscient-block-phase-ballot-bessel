/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperEvalReg2Branches

/-!
# Paper B2-5 Wave 2A — General Harper `BFM` Evaluation for Region 2 (`S_hol`) (`GenHarperEvalReg2`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) master Region-2
(`S_hol(j, ℓ)` for `1 ≤ j ≤ ℓ ≤ K`) evaluation theorem `gen_eval_region2_le`, assembling Branch 1
(`gen_eval_reg2_b1`), Branch 2 (`gen_eval_reg2_b2`), Branch 3 (`gen_eval_reg2_b3`), and the
geometric sum `gen_region2_geom_sum_le`.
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

/-- Branch 1 helper for Region 2: `E_{j-1}(k) * b_j`. -/
private lemma gen_eval_reg2_b1
    {C_bfm k C₂_grid β_K r A_step M_w lam ε S_var T : ℝ} {K j ℓ : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hElen_k : (genExpLen k β_K r A_step M_w K T (j - 1) : ℝ) ≤ T ^ (ε / 4))
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hkeff_k : (k * M_w) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (k * M_w) ^ 2 * Real.exp ((k * M_w) / 2) ≤ Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hSvar_p : ∑ p ∈ primeSet (genCutoff β_K r K T (j - 1)),
      ‖c_prime (genCutoff β_K r K T (j - 1)) (shiftDelta T lam (genBeta β_K r K (j - 1))) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (Real.log (genCutoff β_K r K T (j - 1))) + S_var)
    (hj1 : 1 ≤ j)
    (hdec_B : Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) *
      (dirichletPolyDiag (⌊genCutoff β_K r K T j⌋₊ ^ genM β_K r ε K j)
        (blockHomCoeff (genBlock β_K r K T j) (genM β_K r ε K j)
          (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) /
        (genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j)) ≤
      Real.exp (-4 / genBeta β_K r K j))
    (hBFM : ∀ (X : ℕ) (B k_eff : ℝ) (a : ℕ → ℂ),
      2 ≤ X → 1 ≤ B → B ≤ T → 0 ≤ k_eff →
      (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ Real.log T →
      (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) →
      (∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
        ‖a (p ^ r * n)‖ ≤ k_eff ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a) :
    let m₀ := sqStart (3 * k)
    let C_k := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
    let m_j := genM β_K r ε K j
    let X_B := ⌊genCutoff β_K r K T j⌋₊ ^ m_j
    let b_j := blockHomCoeff (genBlock β_K r K T j) m_j
      (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))
    Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
      (C_k * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T (j - 1) * X_B)
          (dirichletConv (genExpCoeff k β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖ ^ 2) ≤
      C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + S_var)) *
        Real.exp (-4 / genBeta β_K r K j) := by
  intro m₀ C_k m_j X_B b_j
  set x_p := genCutoff β_K r K T (j - 1)
  set δ_p := shiftDelta T lam (genBeta β_K r K (j - 1))
  set E_K := Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + S_var))
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hxK1 : 1 ≤ T ^ β_K := Real.one_le_rpow hT1 hβ.le
  have hxK_leT : T ^ β_K ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 hβ1).trans_eq (Real.rpow_one T)
  have hX1_2 := two_le_genExpLen (k' := k) (A_step := A_step) (M_w := M_w) (ℓ := j - 1) hβ hr1 hT hx0
  have hXB_ge1 : 1 ≤ X_B := one_le_pow₀ (Nat.le_floor (by
    have := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le j)); norm_num; linarith))
  have hX_2 : 2 ≤ genExpLen k β_K r A_step M_w K T (j - 1) * X_B := by nlinarith
  have hX_le : ((genExpLen k β_K r A_step M_w K T (j - 1) * X_B : ℕ) : ℝ) ≤ T ^ (1 - ε / 2) := by
    rw [Nat.cast_mul]
    calc _ ≤ T ^ (ε / 4) * T ^ (1 - ε) := mul_le_mul hElen_k (genBlock_hom_len_le hβ hr1 hε4 hT)
          (Nat.cast_nonneg _) (Real.rpow_nonneg hTpos.le _)
      _ = T ^ (1 - 3 * ε / 4) := by rw [← Real.rpow_add hTpos]; congr 1; ring
      _ ≤ T ^ (1 - ε / 2) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hXl := bfm_Xlen_of_rpow (by omega) hT hε0 hε4 hX_le hXlen_T
  have hdj : Disjoint ((Finset.range (j - 1 + 1)).biUnion (genBlock β_K r K T)) (genBlock β_K r K T j) := by
    rw [Finset.disjoint_biUnion_left]
    intro i hi; exact genBlock_disjoint hβ hr1 hT1 K i j (by have := Finset.mem_range.mp hi; omega)
  have hB_un : ∀ p ∈ ((Finset.range (j - 1 + 1)).biUnion (genBlock β_K r K T)) ∪ genBlock β_K r K T j,
      (p : ℝ) ≤ T ^ β_K := fun p hp => by
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact genBlock_biUnion_le_xK hβ hr1 hT hx0 p hp1
    · exact genBlock_biUnion_le_xK (ℓ := j) hβ hr1 hT hx0 p
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), hp2⟩)
  have hrec_B : ∀ p r' n, Nat.Prime p → 1 ≤ r' → 1 ≤ n → b_j n ≠ 0 →
      ‖b_j (p ^ r' * n)‖ ≤ (k * M_w) ^ r' / (Nat.factorial r' : ℝ) * ‖b_j n‖ :=
    fun p r' n hp hr' hn han => by
      dsimp only [b_j] at han ⊢
      rw [blockHomCoeff_prime_pow_zero p r' n hp hr' hn han, norm_zero]; positivity
  have hB_trunc : ∀ n, X_B < n → b_j n = 0 := genBlock_hom_trunc hβ hr1 hT hx0 _
  have hbfm := hBFM _ (T ^ β_K) (k * M_w)
    (dirichletConv (genExpCoeff k β_K r A_step M_w lam K T (j - 1)) b_j)
    hX_2 hxK1 hxK_leT (by positivity) hXl hkeff_k
    (vanish_of_smoothOn_le hB_un (dirichletConv_smooth (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1)) (gen_blockHomCoeff_smooth _ _ _)))
    (dirichletConv_prime_pow_rec hdj (by positivity) (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1))
      (gen_blockHomCoeff_smooth _ _ _) (genExpCoeff_prime_pow_rec hk hβ hr1 hMw1 hlam hT hx0 hMw) hrec_B)
  have hdiag_eq := dirichletPolyDiag_dirichletConv hdj
    (X₁ := genExpLen k β_K r A_step M_w K T (j - 1)) (X₂ := X_B)
    (X := genExpLen k β_K r A_step M_w K T (j - 1) * X_B) le_rfl
    (a := genExpCoeff k β_K r A_step M_w lam K T (j - 1)) (b := b_j)
    (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1)) (gen_blockHomCoeff_smooth _ _ _)
    (multiExpCoeff_trunc k (R := genR k β_K r A_step M_w K)
      (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i)
      (c_prime x_p δ_p) (genBlock_smooth_trunc hβ hr1 hT K hx0 _) (j - 1 + 1)) hB_trunc
  rw [hdiag_eq] at hbfm
  have hEp_le_EK : Real.exp (k ^ 2 * (Real.log (Real.log x_p) + S_var)) ≤ E_K := by
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
    have hxp4 : 4 ≤ x_p := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le _))
    have hle : x_p ≤ T ^ β_K := Real.rpow_le_rpow_of_exponent_le hT1 (genBeta_le_top hβ hr1 K (j - 1))
    linarith [Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hle)]
  have hdiag_E := (genExpCoeff_diag_le (k' := k) (A_step := A_step) (M_w := M_w) (S_var := S_var)
    hβ hr1 hT hx0 hSvar_p).trans hEp_le_EK
  have hAj_pos : 0 < genA β_K r A_step M_w K j := by
    cases j with | zero => omega | succ j' => dsimp only [genA]; have := genBeta_pos hβ hr1 K (j' + 1); positivity
  have hpre_nn : 0 ≤ Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) :=
    div_nonneg (Real.exp_pos _).le (pow_nonneg hAj_pos.le _)
  have hCTL_nn : 0 ≤ C_bfm * T * L_T T := mul_nonneg (mul_nonneg hCbfm.le hTpos.le) hLT.le
  have hstep := hbfm.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hdiag_E (dirichletPolyDiag_nonneg _ _)) hCTL_nn)
  calc _ ≤ (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j)) *
        (C_k * (C_bfm * T * L_T T * (E_K * dirichletPolyDiag X_B b_j))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le) hpre_nn
    _ = (C_bfm * C_k * T * L_T T * E_K) *
        (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) *
          (dirichletPolyDiag X_B b_j / (genA β_K r A_step M_w K j) ^ (2 * m_j))) := by ring
    _ ≤ (C_bfm * C_k * T * L_T T * E_K) * Real.exp (-4 / genBeta β_K r K j) :=
        mul_le_mul_of_nonneg_left hdec_B
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCbfm.le (Real.exp_pos _).le) hTpos.le) hLT.le) (Real.exp_pos _).le)

/-- **Region 2 (`S_hol(j, ℓ)`) Evaluation (`gen_eval_region2_le`):**
Evaluates the double sum over `j ∈ Icc 1 K`, `ℓ ∈ Icc j K` in `genHarperMajorantTotal` over
`zerosFinset T`, yielding `≤ 8 * C_bfm * exp(2 k (m₀ + 80) + 2) * exp(2 k C_const) * T * L_T T * exp(k² (log log x_K + S_var))`. -/
theorem gen_eval_region2_le
    {C_bfm k C₂_grid C_const β_K r A_step M_w lam ε S_var T : ℝ} {K : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hC2 : 1 ≤ C₂_grid) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hSvar0 : 0 ≤ S_var)
    (hβ_hi : β_K ≤ ε / 16) (hβ_small : β_K ≤ (r - 1) ^ 2 / 4)
    (hA_step : 2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-2 * (k * C₂_grid * r + 2) / (1 - 2 * ε)))
    (hT : 1000 ≤ T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hSvar_le : S_var ≤ L_2 T)
    (hx0_e4 : Real.exp 4 ≤ genCutoff β_K r K T 0)
    (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
    (hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) *
      (10 + 2 * Z_lam lam) ≤ 1)
    (hElen0 : 48 * (2 * k + 1) * M_w * (genBeta β_K r K 0) ^ (1 / 4 : ℝ) ≤ ε / 8)
    (hElen1 : 96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8)
    (hSmallLen : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T)
    (hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hkeff_prod : 4 * k * M_w * β_K ≤ 1)
    (hkeff_logT : (2 * k * M_w) * (Real.log 4 + 4) +
      100 * (2 * k * M_w) ^ 2 * Real.exp (k * M_w) ≤ (1 / 2) * Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hSvar_all : ∀ i ≤ K, ∑ p ∈ primeSet (genCutoff β_K r K T i),
      ‖c_prime (genCutoff β_K r K T i) (shiftDelta T lam (genBeta β_K r K i)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (Real.log (genCutoff β_K r K T i)) + S_var)
    (hBFM : ∀ (X : ℕ) (B k_eff : ℝ) (a : ℕ → ℂ),
      2 ≤ X → 1 ≤ B → B ≤ T → 0 ≤ k_eff →
      (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ Real.log T →
      (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) →
      (∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
        ‖a (p ^ r * n)‖ ≤ k_eff ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a)
    (hHom : ∀ (X m : ℕ) (a : ℕ → ℂ),
      2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a) :
    ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
            genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ρ *
            (‖genF β_K r lam K T ℓ j ρ‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j)) ≤
      8 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
        Real.exp (2 * k * C_const) * T * L_T T *
        Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + S_var)) := by
  set m₀ := sqStart (3 * k)
  set C_k := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
  set E_K := Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + S_var))
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2 : 1024 ≤ L_2 T := le_trans (le_max_left _ _) hL2_big
  have hx0 : 4 ≤ genCutoff β_K r K T 0 := by
    have : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    linarith
  have hkeff_k : (k * M_w) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (k * M_w) ^ 2 * Real.exp ((k * M_w) / 2) ≤ Real.log T := by
    apply bfm_keff_of_beta hT hβ (by positivity) (by linarith)
    have h1 : (k * M_w) * (Real.log 4 + 4) ≤ (2 * k * M_w) * (Real.log 4 + 4) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hk, hMw1]) (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
    have h2 : 100 * (k * M_w) ^ 2 * Real.exp ((k * M_w) / 2) ≤ 100 * (2 * k * M_w) ^ 2 * Real.exp (k * M_w) :=
      mul_le_mul (by nlinarith only [hk, hMw1]) (Real.exp_le_exp.mpr (by nlinarith only [hk, hMw1]))
        (Real.exp_pos _).le (by positivity)
    linarith
  have hkeff_2k : (2 * k * M_w) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (2 * k * M_w) ^ 2 * Real.exp ((2 * k * M_w) / 2) ≤ Real.log T := by
    apply bfm_keff_of_beta hT hβ (by positivity) (by linarith)
    simpa [show (2 * k * M_w) / 2 = k * M_w by ring] using hkeff_logT
  have hswap : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
            genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ρ *
            (‖genF β_K r lam K T ℓ j ρ‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j)) =
      ∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K, Real.exp (2 * k * C_const) *
        (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            (genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ρ *
              ‖genF β_K r lam K T ℓ j ρ‖ ^ (2 * genM β_K r ε K j))) := by
    calc _ = ∑ ρ ∈ zerosFinset T, ∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
            (Zeta23.zeroMult ρ : ℝ) *
              (Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
                genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ρ *
                (‖genF β_K r lam K T ℓ j ρ‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j)) := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ j ∈ Finset.Icc 1 K, ∑ ρ ∈ zerosFinset T, ∑ ℓ ∈ Finset.Icc j K, _ := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K, ∑ ρ ∈ zerosFinset T, _ :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [div_pow, show 2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) =
              2 * k * C_const + 2 * k * C₂_grid / genBeta β_K r K (j - 1) by ring, Real.exp_add]
            ring
  rw [hswap]
  have hpair : ∀ j ∈ Finset.Icc 1 K, ∀ ℓ ∈ Finset.Icc j K,
      Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ρ *
            ‖genF β_K r lam K T ℓ j ρ‖ ^ (2 * genM β_K r ε K j)) ≤
      4 * C_bfm * C_k * T * L_T T * E_K * Real.exp (-4 / genBeta β_K r K j) := by
    intro j hj ℓ hℓ
    obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hjℓ, hℓK⟩ := Finset.mem_Icc.mp hℓ
    set x_p := genCutoff β_K r K T (j - 1)
    set δ_p := shiftDelta T lam (genBeta β_K r K (j - 1))
    set m_j := genM β_K r ε K j
    set X_B := ⌊genCutoff β_K r K T j⌋₊ ^ m_j
    set b_j := blockHomCoeff (genBlock β_K r K T j) m_j
      (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))
    have hElen_k : (genExpLen k β_K r A_step M_w K T (j - 1) : ℝ) ≤ T ^ (ε / 4) := by
      have h0 : 48 * (k + 1) * M_w * (genBeta β_K r K 0) ^ (1 / 4 : ℝ) ≤ ε / 8 :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hk]) (by linarith only [hMw1]))
          (Real.rpow_nonneg (genBeta_pos hβ hr1 K 0).le _)) hElen0
      have h1 : 96 * (k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8 :=
        le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hk]) (by linarith only [hA1])) (by linarith only [hr1])) (Real.sqrt_nonneg _)) hElen1
      exact genExpLen_le hk hβ hβ1 hr1 hr2 hA1 hMw1 hT (by omega) h0 h1
    have hElen_2k : (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) : ℝ) ≤ T ^ (ε / 4) :=
      genExpLen_le (by positivity) hβ hβ1 hr1 hr2 hA1 hMw1 hT (by omega) hElen0 hElen1
    have hdec_B := genBlock_hom_diag_decay hk hC2 hMw1 hβ hr1 hlam hε0 hε4 hβ_hi hA1 hA_step hT hx0_e4 hlog_x0 hMw hj1 hjℓ hℓK
    have hB_trunc : ∀ n, X_B < n → b_j n = 0 := genBlock_hom_trunc hβ hr1 hT hx0 _
    have hF_eval : ∀ ρ : ℂ, ‖genF β_K r lam K T ℓ j ρ‖ ^ (2 * m_j) = ‖dirichletPolyAt X_B b_j ρ‖ ^ 2 := fun ρ => by
      have hev : dirichletPolyAt X_B b_j ρ = (genF β_K r lam K T ℓ j ρ) ^ m_j := by
        simpa [genF, b_j, X_B] using dirichletPolyAt_blockHom_eq (genBlock_prime β_K r K T j) m_j X_B
          (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ))) ρ
          (genBlock_smooth_trunc hβ hr1 hT K hx0 (fun _ => m_j) j)
      rw [hev, norm_pow, ← pow_mul, mul_comm m_j 2]
    have hpt_split : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ρ * ‖genF β_K r lam K T ℓ j ρ‖ ^ (2 * m_j)) =
        C_k * (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T (j - 1) * X_B)
            (dirichletConv (genExpCoeff k β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖ ^ 2) +
        (∑ m ∈ Finset.Icc m₀ (min (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊) (sqMax x_p)),
          C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
            ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              ‖dirichletPolyAt ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
                (dirichletConv (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T (j - 1) m)
                  (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j) ρ‖ ^ 2) +
        (∑ m ∈ Finset.Icc (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊ + 1) (sqMax x_p),
          Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
            ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
                  (dirichletConv (genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖ *
               ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m * X_B)
                  (dirichletConv (sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p)) b_j) ρ‖)) := by
      have hE_tr : ∀ n, genExpLen k β_K r A_step M_w K T (j - 1) < n →
          genExpCoeff k β_K r A_step M_w lam K T (j - 1) n = 0 :=
        multiExpCoeff_trunc k (R := genR k β_K r A_step M_w K)
          (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i)
          (c_prime x_p δ_p) (genBlock_smooth_trunc hβ hr1 hT K hx0 _) (j - 1 + 1)
      have hE2_tr : ∀ n, genExpLen (2 * k) β_K r A_step M_w K T (j - 1) < n →
          genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1) n = 0 :=
        multiExpCoeff_trunc (2 * k) (R := genR (2 * k) β_K r A_step M_w K)
          (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR (2 * k) β_K r A_step M_w K i)
          (c_prime x_p δ_p) (genBlock_smooth_trunc hβ hr1 hT K hx0 _) (j - 1 + 1)
      have hpt : ∀ ρ ∈ zerosFinset T,
          (Zeta23.zeroMult ρ : ℝ) *
            (genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ρ * ‖genF β_K r lam K T ℓ j ρ‖ ^ (2 * m_j)) =
          C_k * ((Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T (j - 1) * X_B)
              (dirichletConv (genExpCoeff k β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖ ^ 2) +
          (∑ m ∈ Finset.Icc m₀ (min (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊) (sqMax x_p)),
            C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
              ((Zeta23.zeroMult ρ : ℝ) *
                ‖dirichletPolyAt ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
                  (dirichletConv (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T (j - 1) m)
                    (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j) ρ‖ ^ 2)) +
          (∑ m ∈ Finset.Icc (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊ + 1) (sqMax x_p),
            Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
              ((Zeta23.zeroMult ρ : ℝ) *
                (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
                    (dirichletConv (genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖ *
                 ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m * X_B)
                    (dirichletConv (sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p)) b_j) ρ‖))) := by
        intro ρ _
        rw [hF_eval ρ]
        dsimp only [genSqMajorantAt, C_k, m₀, x_p, δ_p]
        rw [add_mul, add_mul, mul_add, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · congr 1
          · rw [dirichletPolyAt_dirichletConv le_rfl hE_tr hB_trunc ρ, norm_mul, mul_pow]; ring
          · refine Finset.sum_congr rfl fun m _ => ?_
            have hEa_tr : ∀ n, genExpLen k β_K r A_step M_w K T (j - 1) < n →
                genExpAboveCoeff k β_K r A_step M_w lam K T (j - 1) m n = 0 :=
              multiExpCoeff_trunc k (R := genR k β_K r A_step M_w K)
                (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i)
                (c_prime x_p δ_p) (genBlockAbove_smooth_trunc hβ hr1 hT K m hx0 _) (j - 1 + 1)
            have hQs_tr : ∀ n, (2 ^ (2 * (m + 1))) ^ sqSmallR m < n →
                sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p) n = 0 := fun n hgt => by
              unfold sqHomCoeff
              have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x_p m) q ∧ q.primeFactorsList.length = sqSmallR m := by
                rintro ⟨q, rfl, hsm, hlen⟩
                have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
                  (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen.le
                have hq2 : q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m :=
                  (Nat.pow_le_pow_left hq 2).trans_eq (by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring)
                omega
              simp [hnot]
            have hc := dirichletPolyAt_dirichletConv le_rfl (dirichletConv_trunc hEa_tr hQs_tr) hB_trunc ρ
            rw [hc, norm_mul, mul_pow]; ring
        · refine Finset.sum_congr rfl fun m _ => ?_
          have hQl_tr : ∀ n, (2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m < n →
              sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p) n = 0 := fun n hgt => by
            unfold sqHomCoeff
            have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x_p m) q ∧ q.primeFactorsList.length = genSqLargeR k M_w ε T m := by
              rintro ⟨q, rfl, hsm, hlen⟩
              have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
                (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen.le
              have hq2 : q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m :=
                (Nat.pow_le_pow_left hq 2).trans_eq (by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring)
              omega
            simp [hnot]
          have hc1 := dirichletPolyAt_dirichletConv le_rfl hE2_tr hB_trunc ρ
          have hc2 := dirichletPolyAt_dirichletConv le_rfl hQl_tr hB_trunc ρ
          rw [hc1, hc2, norm_mul, norm_mul]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hpt_split, mul_add, mul_add]
    have hEp_le_EK : Real.exp (k ^ 2 * (Real.log (Real.log x_p) + S_var)) ≤ E_K := by
      apply Real.exp_le_exp.mpr
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
      have hxp4 : 4 ≤ x_p := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le _))
      have hle : x_p ≤ T ^ β_K := Real.rpow_le_rpow_of_exponent_le hT1 (genBeta_le_top hβ hr1 K (j - 1))
      linarith only [Real.log_le_log (Real.log_pos (by linarith only [hxp4])) (Real.log_le_log (by linarith only [hxp4]) hle)]
    have hB1 := gen_eval_reg2_b1 hCbfm hk hβ hβ1 hr1 hA1 hMw1 hlam hε0 hε4 hT hx0
      hElen_k hXlen_T hkeff_k hMw (hSvar_all (j - 1) (by omega)) hj1 hdec_B hBFM
    have hB2_raw := gen_eval_reg2_b2 hCbfm hk hC2 hβ hβ1 hr1 hA1 hMw1 hlam hε0 hε4 hT hL2 hx0 hx0_sp hsmall_sp
      hElen_k hSmallLen hXlen_T hkeff_k hMw (hSvar_all (j - 1) (by omega)) hj1 hjK hdec_B hBFM
    have hB2 : C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log x_p) + S_var)) *
          Real.exp (-4 / genBeta β_K r K j) ≤
        C_bfm * C_k * T * L_T T * E_K * Real.exp (-4 / genBeta β_K r K j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEp_le_EK
        (mul_nonneg (mul_nonneg (mul_nonneg hCbfm.le (Real.exp_pos _).le) hTpos.le) hLT.le)) (Real.exp_pos _).le
    have hB3_raw := gen_eval_reg2_b3 hCbfm hk hβ hβ1 hr1 hA1 hMw1 hlam hε0 hε4 hβ_hi hT hL2_big hSvar_le hx0
      hElen_2k hlogT_big hXlen_T hkeff_2k hMw (hSvar_all (j - 1) (by omega)) hj1 hdec_B hBFM hHom
    have hB3 : 2 * C_bfm * T * L_T T * Real.exp (-4 / genBeta β_K r K j) ≤
        2 * C_bfm * C_k * T * L_T T * E_K * Real.exp (-4 / genBeta β_K r K j) := by
      have hxK4 : 4 ≤ T ^ β_K := hx0.trans (Real.rpow_le_rpow_of_exponent_le hT1 (genBeta_le_top hβ hr1 K 0))
      have hll_pos : 0 < Real.log (Real.log (T ^ β_K)) := Real.log_pos (by
        have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hxK4)
        rwa [Real.log_exp] at h2)
      have hce : 1 ≤ C_k * E_K :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
          (Real.one_le_exp (mul_nonneg (sq_nonneg k) (by linarith only [hll_pos, hSvar0])))
      have hnn : 0 ≤ 2 * C_bfm * T * L_T T * Real.exp (-4 / genBeta β_K r K j) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCbfm.le) hTpos.le) hLT.le) (Real.exp_pos _).le
      calc 2 * C_bfm * T * L_T T * Real.exp (-4 / genBeta β_K r K j)
          = 1 * (2 * C_bfm * T * L_T T * Real.exp (-4 / genBeta β_K r K j)) := (one_mul _).symm
        _ ≤ (C_k * E_K) * (2 * C_bfm * T * L_T T * Real.exp (-4 / genBeta β_K r K j)) :=
            mul_le_mul_of_nonneg_right hce hnn
        _ = 2 * C_bfm * C_k * T * L_T T * E_K * Real.exp (-4 / genBeta β_K r K j) := by ring
    linarith only [hB1, hB2_raw, hB2, hB3_raw, hB3]
  have houter : ∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K, Real.exp (2 * k * C_const) *
        (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            (genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ρ *
              ‖genF β_K r lam K T ℓ j ρ‖ ^ (2 * genM β_K r ε K j))) ≤
      (∑ j ∈ Finset.Icc 1 K, ((K - j + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K j)) *
        (4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T * E_K) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    have hinner : ∑ ℓ ∈ Finset.Icc j K, Real.exp (2 * k * C_const) *
          (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) *
            ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              (genSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ρ *
                ‖genF β_K r lam K T ℓ j ρ‖ ^ (2 * genM β_K r ε K j))) ≤
        ∑ _ℓ ∈ Finset.Icc j K, Real.exp (2 * k * C_const) *
          (4 * C_bfm * C_k * T * L_T T * E_K * Real.exp (-4 / genBeta β_K r K j)) :=
      Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (hpair j hj ℓ hℓ) (Real.exp_pos _).le
    refine hinner.trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show K + 1 - j = K - j + 1 by omega]
    ring
  have hgeom := gen_region2_geom_sum_le hβ hr1 hr2 hβ_small K
  have hfac_nn : 0 ≤ 4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T * E_K :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCbfm.le)
      (Real.exp_pos _).le) (Real.exp_pos _).le) hTpos.le) hLT.le) (Real.exp_pos _).le
  calc _ ≤ (∑ j ∈ Finset.Icc 1 K, ((K - j + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K j)) *
          (4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T * E_K) := houter
    _ ≤ 2 * (4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T * E_K) :=
        mul_le_mul_of_nonneg_right hgeom hfac_nn
    _ = 8 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T * E_K := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `gen_eval_region2_le` specializes cleanly to `k = 1, r = 2, ε = 1/4, M_w = 1`. -/
example :
    ∀ {C_bfm C₂_grid C_const β_K A_step lam S_var T : ℝ} {K : ℕ},
      0 < C_bfm → 1 ≤ C₂_grid → 0 < β_K → β_K ≤ 1 → 1 ≤ A_step → 0 < lam → 0 ≤ S_var →
      β_K ≤ (1 / 4 : ℝ) / 16 → β_K ≤ ((2 : ℝ) - 1) ^ 2 / 4 →
      2 * (1 : ℝ) ^ 2 * ((2 : ℝ) - 1) / A_step ^ 2 ≤ Real.exp (-2 * (1 * C₂_grid * 2 + 2) / (1 - 2 * (1 / 4 : ℝ))) →
      1000 ≤ T → max 1024 ((41 * ((1 : ℝ) ^ 2 + 1 + 10) * 1 ^ 3) ^ 5) ≤ L_2 T → S_var ≤ L_2 T →
      Real.exp 4 ≤ genCutoff β_K 2 K T 0 → 32 / Real.log (genCutoff β_K 2 K T 0) ≤ (2 : ℝ) - 1 →
      2 * (L_2 T) ^ 2 ≤ genCutoff β_K 2 K T 0 →
      (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K 2 K T 0)) * (10 + 2 * Z_lam lam) ≤ 1 →
      48 * (2 * (1 : ℝ) + 1) * 1 * (genBeta β_K 2 K 0) ^ (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) / 8 →
      96 * (2 * (1 : ℝ) + 1) * A_step / ((2 : ℝ) - 1) * Real.sqrt β_K ≤ (1 / 4 : ℝ) / 8 →
      8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ ((1 / 4 : ℝ) / 4) * Real.log T →
      640 * (20 * ((1 : ℝ) ^ 2 + 1 + 10) * 1 * L_2 T + L_2 T + 2) ≤ (1 / 4 : ℝ) * Real.log T →
      2 * L_2 T + 4 ≤ ((1 / 4 : ℝ) / 2) * Real.log T → 4 * (1 : ℝ) * 1 * β_K ≤ 1 →
      (2 * (1 : ℝ) * 1) * (Real.log 4 + 4) + 100 * (2 * (1 : ℝ) * 1) ^ 2 * Real.exp ((1 : ℝ) * 1) ≤ (1 / 2) * Real.log T →
      (∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ 1) →
      (∀ i ≤ K, ∑ p ∈ primeSet (genCutoff β_K 2 K T i),
        ‖c_prime (genCutoff β_K 2 K T i) (shiftDelta T lam (genBeta β_K 2 K i)) p‖ ^ 2 / (p : ℝ) ≤
          Real.log (Real.log (genCutoff β_K 2 K T i)) + S_var) →
      (∀ (X : ℕ) (B k_eff : ℝ) (a : ℕ → ℂ),
        2 ≤ X → 1 ≤ B → B ≤ T → 0 ≤ k_eff → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
        k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ Real.log T →
        (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) →
        (∀ p r' n : ℕ, Nat.Prime p → 1 ≤ r' → 1 ≤ n → a n ≠ 0 → ‖a (p ^ r' * n)‖ ≤ k_eff ^ r' / (Nat.factorial r' : ℝ) * ‖a n‖) →
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤ C_bfm * T * L_T T * dirichletPolyDiag X a) →
      (∀ (X m : ℕ) (a : ℕ → ℂ), 2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
        (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤ C_bfm * T * L_T T * dirichletPolyDiag X a) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
            Real.exp (2 * 1 * (C₂_grid / genBeta β_K 2 K (j - 1) + C_const)) *
              genSqMajorantAt 1 β_K 2 A_step 1 lam (1 / 4) K T (j - 1) ρ *
              (‖genF β_K 2 lam K T ℓ j ρ‖ / genA β_K 2 A_step 1 K j) ^ (2 * genM β_K 2 (1 / 4) K j)) ≤
        8 * C_bfm * Real.exp (2 * 1 * ((sqStart (3 * 1) : ℝ) + 80) + 2) * Real.exp (2 * 1 * C_const) *
          T * L_T T * Real.exp ((1 : ℝ) ^ 2 * (Real.log (Real.log (T ^ β_K)) + S_var)) :=
  fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 =>
    gen_eval_region2_le h1 zero_lt_one h2 h3 h4 one_lt_two le_rfl h5 le_rfl h6 (by norm_num) le_rfl h7 h8 h9 h10 h11 h12 h13
      h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28

end MultiscaleBulk.OptLambda
