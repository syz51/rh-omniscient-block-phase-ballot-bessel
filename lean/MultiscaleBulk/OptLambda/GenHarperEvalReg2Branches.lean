/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperEvalCore

/-!
# Paper B2-5 Wave 2A — Region 2 (`S_hol`) Prime-Square Branch Evaluators (`GenHarperEvalReg2Branches`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) per-branch `BFM`
evaluation helpers for Region 2 (`S_hol(j, ℓ)`), using block-`j` homogeneous helpers from
`GenHarperEvalHelpers`:
1. `gen_eval_reg2_b2`: Branch 2 (small prime-square shells convolved with `b_j`).
2. `gen_eval_reg2_b3`: Branch 3 (large prime-square shells Cauchy-Schwarz convolved with `b_j`).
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

/-! ## 1. Region-2 Branch 2 (Small Prime-Square Shells) & Branch 3 (Large Prime-Square Shells) -/

theorem gen_eval_reg2_b2
    {C_bfm k C₂_grid β_K r A_step M_w lam ε S_var T : ℝ} {K j ℓ : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (_hC2 : 1 ≤ C₂_grid) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hT : 1000 ≤ T) (hL2 : 1024 ≤ L_2 T) (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) *
      (10 + 2 * Z_lam lam) ≤ 1)
    (hElen_k : (genExpLen k β_K r A_step M_w K T (j - 1) : ℝ) ≤ T ^ (ε / 4))
    (hSmallLen : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hkeff_k : (k * M_w) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (k * M_w) ^ 2 * Real.exp ((k * M_w) / 2) ≤ Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hSvar_p : ∑ p ∈ primeSet (genCutoff β_K r K T (j - 1)),
      ‖c_prime (genCutoff β_K r K T (j - 1)) (shiftDelta T lam (genBeta β_K r K (j - 1))) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (Real.log (genCutoff β_K r K T (j - 1))) + S_var)
    (hj1 : 1 ≤ j) (_hjK : j ≤ K)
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
    let x_p := genCutoff β_K r K T (j - 1)
    let δ_p := shiftDelta T lam (genBeta β_K r K (j - 1))
    let m₀ := sqStart (3 * k)
    let C_k := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
    let m_j := genM β_K r ε K j
    let X_B := ⌊genCutoff β_K r K T j⌋₊ ^ m_j
    let b_j := blockHomCoeff (genBlock β_K r K T j) m_j
      (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))
    Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
      ∑ m ∈ Finset.Icc m₀ (min (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊) (sqMax x_p)),
        C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
              (dirichletConv (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T (j - 1) m)
                (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j) ρ‖ ^ 2 ≤
      C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log x_p) + S_var)) *
        Real.exp (-4 / genBeta β_K r K j) := by
  intro x_p δ_p m₀ C_k m_j X_B b_j
  set m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
  set m_max := sqMax x_p
  set E_diag := Real.exp (k ^ 2 * (Real.log (Real.log x_p) + S_var))
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hβp_pos : 0 < genBeta β_K r K (j - 1) := genBeta_pos hβ hr1 K (j - 1)
  have hxp4 : 4 ≤ x_p := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le _))
  have hxK1 : 1 ≤ T ^ β_K := Real.one_le_rpow hT1 hβ.le
  have hxK_leT : T ^ β_K ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 hβ1).trans_eq (Real.rpow_one T)
  have hXB_ge1 : 1 ≤ X_B := one_le_pow₀ (Nat.le_floor (by
    have := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le j)); norm_num; linarith))
  have hXB_le : (X_B : ℝ) ≤ T ^ (1 - ε) := genBlock_hom_len_le hβ hr1 hε4 hT
  have hrec_B : ∀ p r' n, Nat.Prime p → 1 ≤ r' → 1 ≤ n → b_j n ≠ 0 →
      ‖b_j (p ^ r' * n)‖ ≤ (k * M_w) ^ r' / (Nat.factorial r' : ℝ) * ‖b_j n‖ :=
    fun p r' n hp hr' hn han => by
      dsimp only [b_j] at han ⊢
      rw [blockHomCoeff_prime_pow_zero p r' n hp hr' hn han, norm_zero]; positivity
  have hB_trunc : ∀ n, X_B < n → b_j n = 0 := genBlock_hom_trunc hβ hr1 hT hx0 _
  have hAj_pos : 0 < genA β_K r A_step M_w K j := by
    cases j with | zero => omega | succ j' => dsimp only [genA]; have := genBeta_pos hβ hr1 K (j' + 1); positivity
  have hterm : ∀ m ∈ Finset.Icc m₀ (min m_sp m_max),
      C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
            (dirichletConv (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T (j - 1) m)
              (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j) ρ‖ ^ 2 ≤
        (2 : ℝ) ^ (-(m : ℝ)) * (C_bfm * C_k * T * L_T T * E_diag * dirichletPolyDiag X_B b_j) := by
    intro m hm
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
    have hm_sp : m ≤ m_sp := hm_hi.trans (min_le_left _ _)
    have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ (L_2 T) ^ 2 := by
      have hnz : ⌊(L_2 T) ^ 2⌋₊ ≠ 0 := by
        have : 1 ≤ ⌊(L_2 T) ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith only [hL2])
        omega
      exact (by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hm_sp).trans (Nat.pow_log_le_self 2 hnz) :
        ((2 ^ m : ℕ) : ℝ) ≤ (⌊(L_2 T) ^ 2⌋₊ : ℝ)).trans (Nat.floor_le (sq_nonneg _))
    have h2m1_le : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; linarith
    have h2m1_cut : 2 ^ (m + 1) ≤ ⌊genCutoff β_K r K T 0⌋₊ := Nat.le_floor (h2m1_le.trans hx0_sp)
    have hX1_2 : 2 ≤ genExpLen k β_K r A_step M_w K T (j - 1) := two_le_genExpLen hβ hr1 hT hx0
    have hX2_1 : 1 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hX12_2 : 2 ≤ genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m := by nlinarith
    have hX_2 : 2 ≤ (genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B := by nlinarith
    have hX2_le : (((2 ^ (2 * (m + 1))) ^ sqSmallR m : ℕ) : ℝ) ≤ T ^ (ε / 4) :=
      genSqSmallLen_le hT h2m_le (by linarith) hSmallLen
    have hX_le : (((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B : ℕ) : ℝ) ≤
        T ^ (1 - ε / 2) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have h12 : (genExpLen k β_K r A_step M_w K T (j - 1) : ℝ) * (((2 ^ (2 * (m + 1))) ^ sqSmallR m : ℕ) : ℝ) ≤
          T ^ (ε / 2) := by
        calc _ ≤ T ^ (ε / 4) * T ^ (ε / 4) := mul_le_mul hElen_k hX2_le (Nat.cast_nonneg _) (Real.rpow_nonneg hTpos.le _)
          _ = T ^ (ε / 2) := by rw [← Real.rpow_add hTpos]; congr 1; ring
      calc _ ≤ T ^ (ε / 2) * T ^ (1 - ε) := mul_le_mul h12 hXB_le (Nat.cast_nonneg _) (Real.rpow_nonneg hTpos.le _)
        _ = T ^ (1 - ε / 2) := by rw [← Real.rpow_add hTpos]; congr 1; ring
    have hXl := bfm_Xlen_of_rpow (by omega) hT hε0 hε4 hX_le hXlen_T
    have hdj1 : Disjoint ((Finset.range (j - 1 + 1)).biUnion (genBlockAbove β_K r K T m)) (sqShell x_p m) := by
      rw [Finset.disjoint_biUnion_left]
      intro i _; exact genBlockAbove_disjoint_sqShell hβ hr1 hT1 K m h2m1_cut x_p i
    have hdj2 : Disjoint (((Finset.range (j - 1 + 1)).biUnion (genBlockAbove β_K r K T m)) ∪ sqShell x_p m)
        (genBlock β_K r K T j) := by
      rw [Finset.disjoint_union_left]
      refine ⟨?_, genSqShell_disjoint_genBlock hβ hr1 hT hx0 hj1⟩
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      have hne : i ≠ j := by have := Finset.mem_range.mp hi; omega
      exact (genBlock_disjoint hβ hr1 hT1 K i j hne).mono_left (genBlockAbove_subset β_K r K T m i)
    have hB_tot : ∀ p ∈ (((Finset.range (j - 1 + 1)).biUnion (genBlockAbove β_K r K T m)) ∪ sqShell x_p m) ∪
        genBlock β_K r K T j, (p : ℝ) ≤ T ^ β_K := fun p hp => by
      rcases Finset.mem_union.mp hp with hp12 | hp3
      · rcases Finset.mem_union.mp hp12 with hp1 | hp2
        · obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp1
          exact genBlock_biUnion_le_xK hβ hr1 hT hx0 p
            (Finset.mem_biUnion.mpr ⟨i, hi, genBlockAbove_subset β_K r K T m i hpi⟩)
        · exact genSqShell_le_xK hβ hr1 hT hx0 p hp2
      · exact genBlock_biUnion_le_xK (ℓ := j) hβ hr1 hT hx0 p
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), hp3⟩)
    have hrec_E := genExpAboveCoeff_prime_pow_rec (k' := k) (A_step := A_step) (m := m) (ℓ := j - 1)
      hk hβ hr1 hMw1 hlam hT hx0 hMw
    have hrec_Q : ∀ p r' n, Nat.Prime p → 1 ≤ r' → 1 ≤ n →
        sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p) n ≠ 0 →
        ‖sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p) (p ^ r' * n)‖ ≤
          (k * M_w) ^ r' / (Nat.factorial r' : ℝ) * ‖sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p) n‖ :=
      fun p r' n hp hr' hn han => by rw [sqHomCoeff_prime_pow_zero p r' n hp hr' hn han, norm_zero]; positivity
    have hsm_EQ := dirichletConv_smooth
      (P₁ := (Finset.range (j - 1 + 1)).biUnion (genBlockAbove β_K r K T m)) (P₂ := sqShell x_p m)
      (a := genExpAboveCoeff k β_K r A_step M_w lam K T (j - 1) m)
      (b := sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))
      (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1)) (gen_sqHomCoeff_smooth _ _ _)
    have hrec_EQ := dirichletConv_prime_pow_rec hdj1 (by positivity)
      (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1)) (gen_sqHomCoeff_smooth _ _ _) hrec_E hrec_Q
    have hbfm := hBFM _ (T ^ β_K) (k * M_w)
      (dirichletConv (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T (j - 1) m)
        (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j)
      hX_2 hxK1 hxK_leT (by positivity) hXl hkeff_k
      (vanish_of_smoothOn_le hB_tot (dirichletConv_smooth hsm_EQ (gen_blockHomCoeff_smooth _ _ _)))
      (dirichletConv_prime_pow_rec hdj2 (by positivity) hsm_EQ (gen_blockHomCoeff_smooth _ _ _) hrec_EQ hrec_B)
    have hXq : ∀ q, isSmoothOn (sqShell x_p m) q → q.primeFactorsList.length ≤ sqSmallR m →
        q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m := fun q hsm hlen => by
      have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
        (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
      calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ sqSmallR m) ^ 2 := Nat.pow_le_pow_left hq 2
        _ = (2 ^ (2 * (m + 1))) ^ sqSmallR m := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hQ_trunc : ∀ n, (2 ^ (2 * (m + 1))) ^ sqSmallR m < n →
        sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p) n = 0 := fun n hgt => by
      unfold sqHomCoeff
      have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x_p m) q ∧ q.primeFactorsList.length = sqSmallR m := by
        rintro ⟨q, rfl, hsm, hlen⟩; have := hXq q hsm hlen.le; omega
      simp [hnot]
    have hE_trunc := multiExpCoeff_trunc k (R := genR k β_K r A_step M_w K)
      (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i)
      (c_prime x_p δ_p) (genBlockAbove_smooth_trunc hβ hr1 hT K m hx0 _) (j - 1 + 1)
    have hdiag_outer := dirichletPolyDiag_dirichletConv hdj2
      (X₁ := genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
      (X₂ := X_B) (X := (genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B) le_rfl
      (a := dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T (j - 1) m)
        (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p)))
      (b := b_j) hsm_EQ (gen_blockHomCoeff_smooth _ _ _)
      (dirichletConv_trunc hE_trunc hQ_trunc) hB_trunc
    have hdiag_inner := dirichletPolyDiag_dirichletConv hdj1
      (X₁ := genExpLen k β_K r A_step M_w K T (j - 1)) (X₂ := (2 ^ (2 * (m + 1))) ^ sqSmallR m)
      (X := genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) le_rfl
      (a := genExpAboveCoeff k β_K r A_step M_w lam K T (j - 1) m)
      (b := sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))
      (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1)) (gen_sqHomCoeff_smooth _ _ _) hE_trunc hQ_trunc
    have hdiag_E := genExpAboveCoeff_diag_le (k' := k) (A_step := A_step) (M_w := M_w) (S_var := S_var) (m := m)
      hβ hr1 hT hx0 hSvar_p
    have hsm_cond : (2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log x_p) * (10 + 2 * Z_lam lam) ≤ 1 := by
      have h1 : Real.log ((2 ^ (m + 1) : ℕ) : ℝ) ≤ Real.log (2 * (L_2 T) ^ 2) :=
        Real.log_le_log (by positivity) h2m1_le
      have h2 : Real.log (genCutoff β_K r K T 0) ≤ Real.log x_p :=
        Real.log_le_log (by linarith) (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le _))
      have h3 : 2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log x_p ≤
          2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0) :=
        div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by nlinarith only [hL2])))
          (by linarith) (Real.log_pos (by linarith)) h2
      exact (mul_le_mul_of_nonneg_right h3 (by linarith [Z_lam_nonneg hlam])).trans hsmall_sp
    have hdiag_Q : dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ sqSmallR m)
          (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p)) ≤
        ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m := by
      have h1 := dirichletPolyDiag_sqHom_le (P := sqShell x_p m) (fun _ hp => (Finset.mem_filter.mp hp).2)
        (sqSmallR m) ((2 ^ (2 * (m + 1))) ^ sqSmallR m) (c_primeSq x_p δ_p) hXq
      have hx2' : 2 ≤ T ^ genBeta β_K r K (j - 1) := by dsimp only [x_p, genCutoff] at hxp4; linarith
      have h2' : ∑ p ∈ sqShell x_p m, ‖c_primeSq x_p δ_p p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
        simpa only [x_p, δ_p, genCutoff, Nat.cast_pow] using genSqShell_small_diag_le (m := m) hT hlam hβp_pos hx2' hsm_cond
      have hfac : (Nat.factorial (sqSmallR m) : ℝ) ≤ (sqSmallR m : ℝ) ^ sqSmallR m := by
        exact_mod_cast Nat.factorial_le_pow (sqSmallR m)
      have hsum_nn : 0 ≤ ∑ p ∈ sqShell x_p m, ‖c_primeSq x_p δ_p p‖ ^ 2 / ((p : ℝ) ^ 2) :=
        Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [mul_pow]
      exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn h2' _)
        (pow_nonneg hsum_nn _) (pow_nonneg (Nat.cast_nonneg _) _))
    have hdec := sqSmall_decay_le (k := 3 * k) (by positivity) hm_lo
    rw [show 8 * (3 * k) = 24 * k by ring] at hdec
    have hmul_diag : dirichletPolyDiag ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
          (dirichletConv (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T (j - 1) m)
            (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j) ≤
        E_diag * ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m * dirichletPolyDiag X_B b_j := by
      rw [hdiag_outer, hdiag_inner]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hdiag_E hdiag_Q (dirichletPolyDiag_nonneg _ _) (Real.exp_pos _).le)
        (dirichletPolyDiag_nonneg _ _)
    have hpow_rew : ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) =
        (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m := by
      rw [div_pow, ← pow_mul]
    have hCTL_nn : 0 ≤ C_bfm * T * L_T T := mul_nonneg (mul_nonneg hCbfm.le hTpos.le) hLT.le
    have hcoef_nn : 0 ≤ C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
    have hrhs_nn : 0 ≤ C_bfm * C_k * T * L_T T * E_diag * dirichletPolyDiag X_B b_j :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCbfm.le (Real.exp_pos _).le) hTpos.le) hLT.le)
        (Real.exp_pos _).le) (dirichletPolyDiag_nonneg _ _)
    calc _ ≤ C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
          (C_bfm * T * L_T T * (E_diag * ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m * dirichletPolyDiag X_B b_j)) :=
          mul_le_mul_of_nonneg_left (hbfm.trans (mul_le_mul_of_nonneg_left hmul_diag hCTL_nn)) hcoef_nn
      _ = (Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            ((((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m)) *
          (C_bfm * C_k * T * L_T T * E_diag * dirichletPolyDiag X_B b_j) := by rw [← hpow_rew]; ring
      _ ≤ (2 : ℝ) ^ (-(m : ℝ)) * (C_bfm * C_k * T * L_T T * E_diag * dirichletPolyDiag X_B b_j) :=
          mul_le_mul_of_nonneg_right hdec hrhs_nn
  have hm0_ge1 : 1 ≤ m₀ := by dsimp only [m₀]; unfold sqStart; omega
  have hsum_le : ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
        C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
              (dirichletConv (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T (j - 1) m)
                (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j) ρ‖ ^ 2 ≤
      C_bfm * C_k * T * L_T T * E_diag * dirichletPolyDiag X_B b_j := by
    have hrhs_nn : 0 ≤ C_bfm * C_k * T * L_T T * E_diag * dirichletPolyDiag X_B b_j :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCbfm.le (Real.exp_pos _).le) hTpos.le) hLT.le)
        (Real.exp_pos _).le) (dirichletPolyDiag_nonneg _ _)
    calc _ ≤ ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
            (2 : ℝ) ^ (-(m : ℝ)) * (C_bfm * C_k * T * L_T T * E_diag * dirichletPolyDiag X_B b_j) :=
          Finset.sum_le_sum hterm
      _ = (∑ m ∈ Finset.Icc m₀ (min m_sp m_max), (2 : ℝ) ^ (-(m : ℝ))) *
            (C_bfm * C_k * T * L_T T * E_diag * dirichletPolyDiag X_B b_j) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (C_bfm * C_k * T * L_T T * E_diag * dirichletPolyDiag X_B b_j) :=
          mul_le_mul_of_nonneg_right (sum_two_pow_neg_Icc_le_one hm0_ge1) hrhs_nn
      _ = C_bfm * C_k * T * L_T T * E_diag * dirichletPolyDiag X_B b_j := one_mul _
  have hpre_nn : 0 ≤ Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) :=
    div_nonneg (Real.exp_pos _).le (pow_nonneg hAj_pos.le _)
  have hbase_nn : 0 ≤ C_bfm * C_k * T * L_T T * E_diag :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCbfm.le (Real.exp_pos _).le) hTpos.le) hLT.le) (Real.exp_pos _).le
  calc _ ≤ (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j)) *
          (C_bfm * C_k * T * L_T T * E_diag * dirichletPolyDiag X_B b_j) :=
        mul_le_mul_of_nonneg_left hsum_le hpre_nn
    _ = (C_bfm * C_k * T * L_T T * E_diag) *
          (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) *
            (dirichletPolyDiag X_B b_j / (genA β_K r A_step M_w K j) ^ (2 * m_j))) := by ring
    _ ≤ (C_bfm * C_k * T * L_T T * E_diag) * Real.exp (-4 / genBeta β_K r K j) :=
        mul_le_mul_of_nonneg_left hdec_B hbase_nn

theorem gen_eval_reg2_b3
    {C_bfm k C₂_grid β_K r A_step M_w lam ε S_var T : ℝ} {K j ℓ : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hβ_hi : β_K ≤ ε / 16) (hT : 1000 ≤ T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hSvar_le : S_var ≤ L_2 T) (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hElen_2k : (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) : ℝ) ≤ T ^ (ε / 4))
    (hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hkeff_2k : (2 * k * M_w) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (2 * k * M_w) ^ 2 * Real.exp ((2 * k * M_w) / 2) ≤ Real.log T)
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
        C_bfm * T * L_T T * dirichletPolyDiag X a)
    (hHom : ∀ (X m : ℕ) (a : ℕ → ℂ),
      2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a) :
    let x_p := genCutoff β_K r K T (j - 1)
    let δ_p := shiftDelta T lam (genBeta β_K r K (j - 1))
    let m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
    let m_j := genM β_K r ε K j
    let X_B := ⌊genCutoff β_K r K T j⌋₊ ^ m_j
    let b_j := blockHomCoeff (genBlock β_K r K T j) m_j
      (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))
    Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
      ∑ m ∈ Finset.Icc (m_sp + 1) (sqMax x_p),
        Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
                (dirichletConv (genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖ *
             ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m * X_B)
                (dirichletConv (sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p)) b_j) ρ‖) ≤
      2 * C_bfm * T * L_T T * Real.exp (-4 / genBeta β_K r K j) := by
  intro x_p δ_p m_sp m_j X_B b_j
  set m_max := sqMax x_p
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2 : 1024 ≤ L_2 T := le_trans (le_max_left _ _) hL2_big
  have hβp_pos : 0 < genBeta β_K r K (j - 1) := genBeta_pos hβ hr1 K (j - 1)
  have hβp_le : genBeta β_K r K (j - 1) ≤ β_K := genBeta_le_top hβ hr1 K (j - 1)
  have hxp4 : 4 ≤ x_p := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le _))
  have hxK1 : 1 ≤ T ^ β_K := Real.one_le_rpow hT1 hβ.le
  have hxK_leT : T ^ β_K ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 hβ1).trans_eq (Real.rpow_one T)
  have hxp_leT : x_p ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 hβp_le).trans hxK_leT
  have hll_le : Real.log (Real.log x_p) ≤ L_2 T :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hxp_leT)
  have hXB_ge1 : 1 ≤ X_B := one_le_pow₀ (Nat.le_floor (by
    have := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le j)); norm_num; linarith))
  have hXB_le : (X_B : ℝ) ≤ T ^ (1 - ε) := genBlock_hom_len_le hβ hr1 hε4 hT
  have hB_trunc : ∀ n, X_B < n → b_j n = 0 := genBlock_hom_trunc hβ hr1 hT hx0 _
  have hB_hom : ∀ n, n.primeFactorsList.length ≠ m_j → b_j n = 0 := fun n hne => by
    unfold b_j blockHomCoeff; simp [hne]
  have hCTL_nn : 0 ≤ C_bfm * T * L_T T := mul_nonneg (mul_nonneg hCbfm.le hTpos.le) hLT.le
  have hdiagB_nn : 0 ≤ dirichletPolyDiag X_B b_j := dirichletPolyDiag_nonneg _ _
  have hAj_pos : 0 < genA β_K r A_step M_w K j := by
    cases j with | zero => omega | succ j' => dsimp only [genA]; have := genBeta_pos hβ hr1 K (j' + 1); positivity
  have hE2kB_bfm : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
          (dirichletConv (genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖ ^ 2 ≤
      C_bfm * T * L_T T * (Real.exp ((2 * k) ^ 2 * (Real.log (Real.log x_p) + S_var)) * dirichletPolyDiag X_B b_j) := by
    have hX1_2 := two_le_genExpLen (k' := 2 * k) (A_step := A_step) (M_w := M_w) (ℓ := j - 1) hβ hr1 hT hx0
    have hX_2 : 2 ≤ genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B := by nlinarith
    have hX_le : ((genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B : ℕ) : ℝ) ≤ T ^ (1 - ε / 2) := by
      rw [Nat.cast_mul]
      calc _ ≤ T ^ (ε / 4) * T ^ (1 - ε) := mul_le_mul hElen_2k hXB_le (Nat.cast_nonneg _) (Real.rpow_nonneg hTpos.le _)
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
    have hrec_B2 : ∀ p r' n, Nat.Prime p → 1 ≤ r' → 1 ≤ n → b_j n ≠ 0 →
        ‖b_j (p ^ r' * n)‖ ≤ (2 * k * M_w) ^ r' / (Nat.factorial r' : ℝ) * ‖b_j n‖ :=
      fun p r' n hp hr' hn han => by
        dsimp only [b_j] at han ⊢
        rw [blockHomCoeff_prime_pow_zero p r' n hp hr' hn han, norm_zero]; positivity
    have hbfm := hBFM _ (T ^ β_K) (2 * k * M_w)
      (dirichletConv (genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1)) b_j)
      hX_2 hxK1 hxK_leT (by positivity) hXl hkeff_2k
      (vanish_of_smoothOn_le hB_un (dirichletConv_smooth (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1)) (gen_blockHomCoeff_smooth _ _ _)))
      (dirichletConv_prime_pow_rec hdj (by positivity) (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1))
        (gen_blockHomCoeff_smooth _ _ _) (genExpCoeff_prime_pow_rec (by positivity) hβ hr1 hMw1 hlam hT hx0 hMw) hrec_B2)
    have hdiag_eq := dirichletPolyDiag_dirichletConv hdj
      (X₁ := genExpLen (2 * k) β_K r A_step M_w K T (j - 1)) (X₂ := X_B)
      (X := genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B) le_rfl
      (a := genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1)) (b := b_j)
      (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1)) (gen_blockHomCoeff_smooth _ _ _)
      (multiExpCoeff_trunc (2 * k) (R := genR (2 * k) β_K r A_step M_w K)
        (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR (2 * k) β_K r A_step M_w K i)
        (c_prime x_p δ_p) (genBlock_smooth_trunc hβ hr1 hT K hx0 _) (j - 1 + 1)) hB_trunc
    rw [hdiag_eq] at hbfm
    exact hbfm.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (genExpCoeff_diag_le (k' := 2 * k) (A_step := A_step) (M_w := M_w) (S_var := S_var)
        hβ hr1 hT hx0 hSvar_p) hdiagB_nn) hCTL_nn)
  have hterm : ∀ m ∈ Finset.Icc (m_sp + 1) m_max,
      Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
              (dirichletConv (genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖ *
           ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m * X_B)
              (dirichletConv (sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p)) b_j) ρ‖) ≤
        ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) := by
    intro m hm
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
    set r_m := genSqLargeR k M_w ε T m
    have hm_gt : (L_2 T) ^ 2 < ((2 ^ m : ℕ) : ℝ) := by
      have h1 : ⌊(L_2 T) ^ 2⌋₊ < 2 ^ m :=
        (Nat.lt_pow_succ_log_self one_lt_two _).trans_le (Nat.pow_le_pow_right (by norm_num) hm_lo)
      have h2 : (L_2 T) ^ 2 < (⌊(L_2 T) ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (⌊(L_2 T) ^ 2⌋₊ : ℝ) + 1 ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hrm_ge1 : 1 ≤ r_m := by
      unfold r_m genSqLargeR
      refine le_min (Nat.one_le_iff_ne_zero.mpr (by positivity)) ?_
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hm_log_le : (m : ℝ) * Real.log 2 ≤ (genBeta β_K r K (j - 1) / 2) * Real.log T := by
        have h2m_le : (2 : ℝ) ^ m ≤ Real.sqrt x_p := by
          have hnz : ⌊Real.sqrt x_p⌋₊ ≠ 0 := by
            have : (2 : ℝ) ≤ Real.sqrt x_p := by
              rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hxp4
            have : 2 ≤ ⌊Real.sqrt x_p⌋₊ := Nat.le_floor (by norm_num; linarith)
            omega
          exact (by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hm_hi).trans (Nat.pow_log_le_self 2 hnz) :
            (2 : ℝ) ^ m ≤ (⌊Real.sqrt x_p⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
        have hlog := Real.log_le_log (by positivity) h2m_le
        dsimp only [x_p, genCutoff] at hlog
        rw [Real.log_pow, Real.log_sqrt (Real.rpow_nonneg hTpos.le _), Real.log_rpow hTpos] at hlog
        linarith
      have hβp_ε : genBeta β_K r K (j - 1) / 2 ≤ ε / 32 := by linarith [hβp_le.trans hβ_hi]
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      have hML : 1024 ≤ M_w * L_2 T := by nlinarith only [hMw1, hL2]
      have hk_ge : 10 ≤ k ^ 2 + k + 10 := by linarith only [hk, sq_nonneg k]
      have h0 : (1280 : ℝ) ≤ ε * Real.log T := by
        have hprod : 10240 ≤ (k ^ 2 + k + 10) * (M_w * L_2 T) := by nlinarith only [hk_ge, hML]
        linarith only [hlogT_big, hL2, hprod]
      have h1 : Real.log 2 ≤ (ε / 16) * Real.log T := by linarith only [hlog2, h0]
      have h2 := mul_le_mul_of_nonneg_right hβp_ε hlogT_nn
      have hm1_le : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ (ε / 8) * Real.log T := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith only [hm_log_le, h2, h1, h0]
      exact Nat.le_floor ((one_le_div (by positivity)).mpr hm1_le)
    have hXQ_2 : 2 ≤ (2 ^ (2 * (m + 1))) ^ r_m :=
      le_trans (by norm_num : 2 ≤ 2 ^ 2)
        ((Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ 2 * (m + 1))).trans
          (Nat.le_self_pow (by omega : r_m ≠ 0) _))
    have hXQB_2 : 2 ≤ (2 ^ (2 * (m + 1))) ^ r_m * X_B := by nlinarith
    have hXQB_le : (((2 ^ (2 * (m + 1))) ^ r_m * X_B : ℕ) : ℝ) ≤ T ^ (1 - ε / 2) := by
      rw [Nat.cast_mul]
      calc _ ≤ T ^ (ε / 4) * T ^ (1 - ε) := mul_le_mul (genSqLargeLen_le hε0 hT m) hXB_le (Nat.cast_nonneg _) (Real.rpow_nonneg hTpos.le _)
        _ = T ^ (1 - 3 * ε / 4) := by rw [← Real.rpow_add hTpos]; congr 1; ring
        _ ≤ T ^ (1 - ε / 2) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have hXQB_l := bfm_Xlen_of_rpow (by omega) hT hε0 hε4 hXQB_le hXlen_T
    have hQB_bfm := hHom _ (2 * r_m + m_j)
      (dirichletConv (sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p)) b_j)
      hXQB_2 hXQB_l (dirichletConv_homogeneous sqHomCoeff_homogeneous hB_hom)
    have hXq : ∀ q, isSmoothOn (sqShell x_p m) q → q.primeFactorsList.length ≤ r_m →
        q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r_m := fun q hsm hlen => by
      have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
        (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
      calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r_m) ^ 2 := Nat.pow_le_pow_left hq 2
        _ = (2 ^ (2 * (m + 1))) ^ r_m := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hQ_trunc : ∀ n, (2 ^ (2 * (m + 1))) ^ r_m < n →
        sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p) n = 0 := fun n hgt => by
      unfold sqHomCoeff
      have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x_p m) q ∧ q.primeFactorsList.length = r_m := by
        rintro ⟨q, rfl, hsm, hlen⟩; have := hXq q hsm hlen.le; omega
      simp [hnot]
    have hdiag_QB := dirichletPolyDiag_dirichletConv (genSqShell_disjoint_genBlock hβ hr1 hT hx0 hj1)
      (X₁ := (2 ^ (2 * (m + 1))) ^ r_m) (X₂ := X_B) (X := (2 ^ (2 * (m + 1))) ^ r_m * X_B) le_rfl
      (a := sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p)) (b := b_j)
      (gen_sqHomCoeff_smooth _ _ _) (gen_blockHomCoeff_smooth _ _ _) hQ_trunc hB_trunc
    have hQ_diag : dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ r_m) (sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p)) ≤
        ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m := by
      have h1 := dirichletPolyDiag_sqHom_le (P := sqShell x_p m) (fun _ hp => (Finset.mem_filter.mp hp).2) r_m
        ((2 ^ (2 * (m + 1))) ^ r_m) (c_primeSq x_p δ_p) hXq
      have hx2' : 2 ≤ T ^ genBeta β_K r K (j - 1) := by dsimp only [x_p, genCutoff] at hxp4; linarith
      have h2' : ∑ p ∈ sqShell x_p m, ‖c_primeSq x_p δ_p p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)) := by
        simpa only [x_p, δ_p, genCutoff, Nat.cast_pow] using genSqShell_large_diag_le (m := m) hT hlam hβp_pos hx2' hMw1 hMw
      have hfac : (Nat.factorial r_m : ℝ) ≤ (r_m : ℝ) ^ r_m := by exact_mod_cast Nat.factorial_le_pow r_m
      have hsum_nn : 0 ≤ ∑ p ∈ sqShell x_p m, ‖c_primeSq x_p δ_p p‖ ^ 2 / ((p : ℝ) ^ 2) :=
        Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [mul_pow]
      exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn h2' _)
        (pow_nonneg hsum_nn _) (pow_nonneg (Nat.cast_nonneg _) _))
    have hden_pos : 0 < ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
    have hbase_nn : 0 ≤ (r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ))) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by norm_num) _))
    have hCS := weighted_cauchy_schwarz (zerosFinset T)
      (fun ρ => (Zeta23.zeroMult ρ : ℝ))
      (fun ρ => ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
        (dirichletConv (genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖)
      (fun ρ => ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m * X_B)
        (dirichletConv (sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p)) b_j) ρ‖)
      (fun _ _ => Nat.cast_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    have hCTLB_nn : 0 ≤ C_bfm * T * L_T T * dirichletPolyDiag X_B b_j := mul_nonneg hCTL_nn hdiagB_nn
    have hsqrt_E : Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
            (dirichletConv (genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖ ^ 2) ≤
        Real.sqrt (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) * Real.exp (2 * k ^ 2 * (L_2 T + S_var)) := by
      have hrew : C_bfm * T * L_T T * (Real.exp ((2 * k) ^ 2 * (Real.log (Real.log x_p) + S_var)) * dirichletPolyDiag X_B b_j) =
          (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) * Real.exp ((2 * k) ^ 2 * (Real.log (Real.log x_p) + S_var)) := by ring
      rw [hrew] at hE2kB_bfm
      refine (Real.sqrt_le_sqrt hE2kB_bfm).trans ?_
      rw [Real.sqrt_mul hCTLB_nn, ← Real.exp_half]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [hll_le, sq_nonneg k])) (Real.sqrt_nonneg _)
    have hsqrt_Q : Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m * X_B)
            (dirichletConv (sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p)) b_j) ρ‖ ^ 2) /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m ≤
        Real.sqrt (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) *
          (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) *
            Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)) := by
      have h1 : Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m * X_B)
              (dirichletConv (sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p)) b_j) ρ‖ ^ 2) ≤
          Real.sqrt (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) *
            Real.sqrt (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) := by
        rw [hdiag_QB] at hQB_bfm
        have hstep : C_bfm * T * L_T T *
            (dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ r_m) (sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p)) *
              dirichletPolyDiag X_B b_j) ≤
            (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) *
              ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_diag hdiagB_nn) hCTL_nn
          linarith only [this, show C_bfm * T * L_T T * (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m *
            dirichletPolyDiag X_B b_j) = (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) *
            ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m by ring]
        exact (Real.sqrt_le_sqrt (hQB_bfm.trans hstep)).trans_eq (Real.sqrt_mul hCTLB_nn _)
      have hdiv : Real.sqrt (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m =
          Real.sqrt ((((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r_m) := by
        rw [← Real.sqrt_sq hden_pos.le, ← Real.sqrt_div (pow_nonneg hbase_nn _), ← pow_mul, mul_comm r_m 2, pow_mul, div_pow]
      have hdec := genSqLarge_decay_le hk hMw1 hε0 hβp_pos (hβp_le.trans hβ_hi) hT hm_gt hm_hi hL2_big hlogT_big
      calc _ ≤ Real.sqrt (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) *
            (Real.sqrt (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) /
              ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hden_pos.le
        _ = Real.sqrt (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) *
            Real.sqrt ((((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) /
              ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r_m) := by rw [hdiv]
        _ ≤ _ := mul_le_mul_of_nonneg_left hdec (Real.sqrt_nonneg _)
    have hexp_kill : Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (L_2 T + S_var)) *
        Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      have hLS : L_2 T + S_var ≤ 2 * M_w * L_2 T := by nlinarith only [hSvar_le, hMw1, hL2]
      have h1 : 2 * k ^ 2 * (L_2 T + S_var) ≤ 4 * k ^ 2 * M_w * L_2 T := by
        calc 2 * k ^ 2 * (L_2 T + S_var) ≤ 2 * k ^ 2 * (2 * M_w * L_2 T) :=
              mul_le_mul_of_nonneg_left hLS (mul_nonneg zero_le_two (sq_nonneg k))
          _ = 4 * k ^ 2 * M_w * L_2 T := by ring
      have hML : 1024 ≤ M_w * L_2 T := by nlinarith only [hMw1, hL2]
      have hk2ML : 0 ≤ k ^ 2 * (M_w * L_2 T) := mul_nonneg (sq_nonneg k) (by linarith only [hML])
      have hkML : 0 ≤ k * (M_w * L_2 T) := mul_nonneg hk.le (by linarith only [hML])
      linarith only [h1, hML, hk2ML, hkML]
    have hprod_sqrt : Real.sqrt (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) *
        Real.sqrt (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) = C_bfm * T * L_T T * dirichletPolyDiag X_B b_j :=
      Real.mul_self_sqrt hCTLB_nn
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have hcoef_nn : 0 ≤ ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) :=
      mul_nonneg (add_nonneg (Real.rpow_nonneg (by norm_num) _) (div_nonneg zero_le_one (by linarith))) hCTLB_nn
    calc _ ≤ Real.exp (2 * k * M_w * L_2 T + 1) *
            (Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
                (dirichletConv (genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖ ^ 2) *
            (Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m * X_B)
                (dirichletConv (sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p)) b_j) ρ‖ ^ 2) /
              ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m)) := by
            rw [div_mul_eq_mul_div, mul_div_assoc, ← mul_div_assoc (Real.sqrt _)]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCS hden_pos.le) (Real.exp_pos _).le
      _ ≤ Real.exp (2 * k * M_w * L_2 T + 1) *
            ((Real.sqrt (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) * Real.exp (2 * k ^ 2 * (L_2 T + S_var))) *
             (Real.sqrt (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) *
              (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) *
                Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsqrt_E hsqrt_Q (div_nonneg (Real.sqrt_nonneg _) hden_pos.le)
                (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
              (Real.exp_pos _).le
      _ = (Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (L_2 T + S_var)) *
            Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)) *
          (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) *
            (Real.sqrt (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) *
             Real.sqrt (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j))) := by ring
      _ ≤ 1 * (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j)) := by
            rw [hprod_sqrt]; exact mul_le_mul_of_nonneg_right hexp_kill hcoef_nn
      _ = ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) := one_mul _
  have hsum_coef : ∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) ≤ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 := sum_two_pow_neg_Icc_le_one (a := m_sp + 1) (b := m_max) (by omega)
    have hcard : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) ≤ Real.log T := by
      have hc : (Finset.Icc (m_sp + 1) m_max).card ≤ m_max := by rw [Nat.card_Icc]; omega
      exact (by exact_mod_cast hc : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) ≤ (m_max : ℝ)).trans
        (sqMax_le_logT hT (hβp_le.trans hβ1))
    have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
    have h2 : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (1 / (2 * Real.log T)) ≤ 1 / 2 := by
      calc _ ≤ Real.log T * (1 / (2 * Real.log T)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 1 / 2 := by field_simp [hlogT.ne']
    linarith
  have hsum_le : ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
        Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
                (dirichletConv (genExpCoeff (2 * k) β_K r A_step M_w lam K T (j - 1)) b_j) ρ‖ *
             ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m * X_B)
                (dirichletConv (sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p)) b_j) ρ‖) ≤
      2 * (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) := by
    calc _ ≤ ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
            ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) :=
          Finset.sum_le_sum hterm
      _ = (∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T))) *
            (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j) :=
          mul_le_mul_of_nonneg_right hsum_coef (mul_nonneg hCTL_nn hdiagB_nn)
  have hpre_nn : 0 ≤ Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) :=
    div_nonneg (Real.exp_pos _).le (pow_nonneg hAj_pos.le _)
  have h2CTL_nn : 0 ≤ 2 * C_bfm * T * L_T T := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCbfm.le) hTpos.le) hLT.le
  calc _ ≤ (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j)) *
          (2 * (C_bfm * T * L_T T * dirichletPolyDiag X_B b_j)) := mul_le_mul_of_nonneg_left hsum_le hpre_nn
    _ = (2 * C_bfm * T * L_T T) *
          (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) *
            (dirichletPolyDiag X_B b_j / (genA β_K r A_step M_w K j) ^ (2 * m_j))) := by ring
    _ ≤ (2 * C_bfm * T * L_T T) * Real.exp (-4 / genBeta β_K r K j) :=
        mul_le_mul_of_nonneg_left hdec_B h2CTL_nn

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `gen_eval_reg2_b2` specializes cleanly at `k = 1, r = 2, ε = 1/4, M_w = 1`. -/
example {C_bfm C₂_grid β_K A_step lam S_var T : ℝ} {K j ℓ : ℕ}
    (h1 : 0 < C_bfm) (h2 : 1 ≤ C₂_grid) (h3 : 0 < β_K) (h4 : β_K ≤ 1) (h5 : 1 ≤ A_step) (h6 : 0 < lam)
    (h7 : 1000 ≤ T) (h8 : 1024 ≤ L_2 T) (h9 : 4 ≤ genCutoff β_K 2 K T 0) (h10 : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K 2 K T 0)
    (h11 : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K 2 K T 0)) * (10 + 2 * Z_lam lam) ≤ 1)
    (h12 : (genExpLen 1 β_K 2 A_step 1 K T (j - 1) : ℝ) ≤ T ^ ((1 / 4 : ℝ) / 4))
    (h13 : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ ((1 / 4 : ℝ) / 4) * Real.log T)
    (h14 : 2 * L_2 T + 4 ≤ ((1 / 4 : ℝ) / 2) * Real.log T)
    (h15 : ((1 : ℝ) * 1) * (Real.log (T ^ β_K) + Real.log 4 + 4) + 100 * ((1 : ℝ) * 1) ^ 2 * Real.exp (((1 : ℝ) * 1) / 2) ≤ Real.log T)
    (h16 : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ 1)
    (h17 : ∑ p ∈ primeSet (genCutoff β_K 2 K T (j - 1)), ‖c_prime (genCutoff β_K 2 K T (j - 1)) (shiftDelta T lam (genBeta β_K 2 K (j - 1))) p‖ ^ 2 / (p : ℝ) ≤ Real.log (Real.log (genCutoff β_K 2 K T (j - 1))) + S_var)
    (h18 : 1 ≤ j) (h19 : j ≤ K)
    (h20 : Real.exp (2 * 1 * C₂_grid / genBeta β_K 2 K (j - 1)) * (dirichletPolyDiag (⌊genCutoff β_K 2 K T j⌋₊ ^ genM β_K 2 (1 / 4) K j) (blockHomCoeff (genBlock β_K 2 K T j) (genM β_K 2 (1 / 4) K j) (c_prime (genCutoff β_K 2 K T ℓ) (shiftDelta T lam (genBeta β_K 2 K ℓ)))) / (genA β_K 2 A_step 1 K j) ^ (2 * genM β_K 2 (1 / 4) K j)) ≤ Real.exp (-4 / genBeta β_K 2 K j))
    (h21 : ∀ (X : ℕ) (B k_eff : ℝ) (a : ℕ → ℂ), 2 ≤ X → 1 ≤ B → B ≤ T → 0 ≤ k_eff → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T → k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ Real.log T → (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) → (∀ p r' n : ℕ, Nat.Prime p → 1 ≤ r' → 1 ≤ n → a n ≠ 0 → ‖a (p ^ r' * n)‖ ≤ k_eff ^ r' / (Nat.factorial r' : ℝ) * ‖a n‖) → ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤ C_bfm * T * L_T T * dirichletPolyDiag X a) :
    Real.exp (2 * 1 * C₂_grid / genBeta β_K 2 K (j - 1)) / (genA β_K 2 A_step 1 K j) ^ (2 * genM β_K 2 (1 / 4) K j) *
      ∑ m ∈ Finset.Icc (sqStart (3 * 1)) (min (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊) (sqMax (genCutoff β_K 2 K T (j - 1)))),
        Real.exp (2 * 1 * ((sqStart (3 * 1) : ℝ) + 80) + 2) * Real.exp (24 * 1 * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt ((genExpLen 1 β_K 2 A_step 1 K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * (⌊genCutoff β_K 2 K T j⌋₊ ^ genM β_K 2 (1 / 4) K j))
              (dirichletConv (dirichletConv (genExpAboveCoeff 1 β_K 2 A_step 1 lam K T (j - 1) m) (sqHomCoeff (sqShell (genCutoff β_K 2 K T (j - 1)) m) (sqSmallR m) (c_primeSq (genCutoff β_K 2 K T (j - 1)) (shiftDelta T lam (genBeta β_K 2 K (j - 1)))))) (blockHomCoeff (genBlock β_K 2 K T j) (genM β_K 2 (1 / 4) K j) (c_prime (genCutoff β_K 2 K T ℓ) (shiftDelta T lam (genBeta β_K 2 K ℓ))))) ρ‖ ^ 2 ≤
      C_bfm * Real.exp (2 * 1 * ((sqStart (3 * 1) : ℝ) + 80) + 2) * T * L_T T * Real.exp ((1 : ℝ) ^ 2 * (Real.log (Real.log (genCutoff β_K 2 K T (j - 1))) + S_var)) * Real.exp (-4 / genBeta β_K 2 K j) :=
  gen_eval_reg2_b2 h1 zero_lt_one h2 h3 h4 one_lt_two h5 le_rfl h6 (by norm_num) le_rfl h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21

end MultiscaleBulk.OptLambda
