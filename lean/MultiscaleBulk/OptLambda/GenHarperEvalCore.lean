/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperEvalHelpers

/-!
# Paper B2-5 Wave 2A — General Harper `BFM` Evaluation Core (Region 1 `T_hol`) (`GenHarperEvalCore`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) 3-branch `BFM`
evaluation of `genSqMajorantAt` over `zerosFinset T` (`gen_eval_sqMajorantAt_le`), with
per-branch prime-square helpers `gen_eval_sqMaj_b2` and `gen_eval_sqMaj_b3`.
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

/-- Helper for Branch 2 (small prime-square shells) of `gen_eval_sqMajorantAt_le`. -/
private lemma gen_eval_sqMaj_b2
    {C_bfm k β_K r A_step M_w lam ε S_var T : ℝ} {K ℓ : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r)
    (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hT : 1000 ≤ T) (hL2 : 1024 ≤ L_2 T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0) (hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) *
      (10 + 2 * Z_lam lam) ≤ 1)
    (hElen_k : (genExpLen k β_K r A_step M_w K T ℓ : ℝ) ≤ T ^ (ε / 4))
    (hSmallLen : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hkeff_k : (k * M_w) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (k * M_w) ^ 2 * Real.exp ((k * M_w) / 2) ≤ Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hSvar_ℓ : ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (Real.log (genCutoff β_K r K T ℓ)) + S_var)
    (hBFM : ∀ (X : ℕ) (B k_eff : ℝ) (a : ℕ → ℂ),
      2 ≤ X → 1 ≤ B → B ≤ T → 0 ≤ k_eff →
      (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ Real.log T →
      (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) →
      (∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
        ‖a (p ^ r * n)‖ ≤ k_eff ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a) :
    let x := genCutoff β_K r K T ℓ
    let δ := shiftDelta T lam (genBeta β_K r K ℓ)
    let m₀ := sqStart (3 * k)
    let C_k := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
    ∑ m ∈ Finset.Icc m₀ (min (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊) (sqMax x)),
      C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) ρ‖ ^ 2 ≤
      C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log x) + S_var)) := by
  intro x δ m₀ C_k
  set m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
  set m_max := sqMax x
  set E_diag := Real.exp (k ^ 2 * (Real.log (Real.log x) + S_var))
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hβℓ_pos : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hxK1 : 1 ≤ T ^ β_K := Real.one_le_rpow hT1 hβ.le
  have hxK_leT : T ^ β_K ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 hβ1).trans_eq (Real.rpow_one T)
  have hterm : ∀ m ∈ Finset.Icc m₀ (min m_sp m_max),
      C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) ρ‖ ^ 2 ≤
        (2 : ℝ) ^ (-(m : ℝ)) * (C_bfm * C_k * T * L_T T * E_diag) := by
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
    have h2m1_cut : 2 ^ (m + 1) ≤ ⌊genCutoff β_K r K T 0⌋₊ :=
      Nat.le_floor (h2m1_le.trans hx0_sp)
    have hX1_2 : 2 ≤ genExpLen k β_K r A_step M_w K T ℓ := two_le_genExpLen hβ hr1 hT hx0
    have hX2_1 : 1 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hX_2 : 2 ≤ genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m := by nlinarith
    have hX2_le : (((2 ^ (2 * (m + 1))) ^ sqSmallR m : ℕ) : ℝ) ≤ T ^ (ε / 4) :=
      genSqSmallLen_le hT h2m_le (by linarith) hSmallLen
    have hX_le : ((genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m : ℕ) : ℝ) ≤ T ^ (1 - ε / 2) := by
      rw [Nat.cast_mul]
      calc _ ≤ T ^ (ε / 4) * T ^ (ε / 4) := mul_le_mul hElen_k hX2_le (Nat.cast_nonneg _) (Real.rpow_nonneg hTpos.le _)
        _ = T ^ (ε / 2) := by rw [← Real.rpow_add hTpos]; congr 1; ring
        _ ≤ T ^ (1 - ε / 2) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have hXl := bfm_Xlen_of_rpow (by omega) hT hε0 hε4 hX_le hXlen_T
    have hdj : Disjoint ((Finset.range (ℓ + 1)).biUnion (genBlockAbove β_K r K T m)) (sqShell x m) := by
      rw [Finset.disjoint_biUnion_left]
      intro i _; exact genBlockAbove_disjoint_sqShell hβ hr1 hT1 K m h2m1_cut x i
    have hB_union : ∀ p ∈ ((Finset.range (ℓ + 1)).biUnion (genBlockAbove β_K r K T m)) ∪ sqShell x m,
        (p : ℝ) ≤ T ^ β_K := fun p hp => by
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp1
        exact genBlock_biUnion_le_xK hβ hr1 hT hx0 p
          (Finset.mem_biUnion.mpr ⟨i, hi, genBlockAbove_subset β_K r K T m i hpi⟩)
      · exact genSqShell_le_xK hβ hr1 hT hx0 p hp2
    have hrec_E := genExpAboveCoeff_prime_pow_rec (k' := k) (A_step := A_step) (m := m) (ℓ := ℓ)
      hk hβ hr1 hMw1 hlam hT hx0 hMw
    have hrec_Q : ∀ p r' n, Nat.Prime p → 1 ≤ r' → 1 ≤ n →
        sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ) n ≠ 0 →
        ‖sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ) (p ^ r' * n)‖ ≤
          (k * M_w) ^ r' / (Nat.factorial r' : ℝ) * ‖sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ) n‖ :=
      fun p r' n hp hr' hn han => by
        rw [sqHomCoeff_prime_pow_zero p r' n hp hr' hn han, norm_zero]; positivity
    have hbfm := hBFM _ (T ^ β_K) (k * M_w) _ hX_2 hxK1 hxK_leT (by positivity) hXl hkeff_k
      (vanish_of_smoothOn_le hB_union (dirichletConv_smooth (multiExpCoeff_smooth _ _ _ _ (ℓ + 1)) (gen_sqHomCoeff_smooth _ _ _)))
      (dirichletConv_prime_pow_rec hdj (by positivity) (multiExpCoeff_smooth _ _ _ _ (ℓ + 1))
        (gen_sqHomCoeff_smooth _ _ _) hrec_E hrec_Q)
    have hXq : ∀ q, isSmoothOn (sqShell x m) q → q.primeFactorsList.length ≤ sqSmallR m →
        q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m := fun q hsm hlen => by
      have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
        (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
      calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ sqSmallR m) ^ 2 := Nat.pow_le_pow_left hq 2
        _ = (2 ^ (2 * (m + 1))) ^ sqSmallR m := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hQ_trunc : ∀ n, (2 ^ (2 * (m + 1))) ^ sqSmallR m < n →
        sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ) n = 0 := fun n hgt => by
      unfold sqHomCoeff
      have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x m) q ∧ q.primeFactorsList.length = sqSmallR m := by
        rintro ⟨q, rfl, hsm, hlen⟩; have := hXq q hsm hlen.le; omega
      simp [hnot]
    have hdiag_eq := dirichletPolyDiag_dirichletConv hdj
      (X₁ := genExpLen k β_K r A_step M_w K T ℓ) (X₂ := (2 ^ (2 * (m + 1))) ^ sqSmallR m)
      (X := genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m) le_rfl
      (a := genExpAboveCoeff k β_K r A_step M_w lam K T ℓ m)
      (b := sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))
      (multiExpCoeff_smooth _ _ _ _ (ℓ + 1)) (gen_sqHomCoeff_smooth _ _ _)
      (multiExpCoeff_trunc k (R := genR k β_K r A_step M_w K)
        (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i)
        (c_prime x δ) (genBlockAbove_smooth_trunc hβ hr1 hT K m hx0 _) (ℓ + 1)) hQ_trunc
    have hdiag_E := genExpAboveCoeff_diag_le (k' := k) (A_step := A_step) (M_w := M_w) (S_var := S_var) (m := m) hβ hr1 hT hx0 hSvar_ℓ
    have hsm_cond : (2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log x) * (10 + 2 * Z_lam lam) ≤ 1 := by
      have h1 : Real.log ((2 ^ (m + 1) : ℕ) : ℝ) ≤ Real.log (2 * (L_2 T) ^ 2) :=
        Real.log_le_log (by positivity) h2m1_le
      have h2 : Real.log (genCutoff β_K r K T 0) ≤ Real.log x :=
        Real.log_le_log (by linarith) (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
      have h3 : 2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log x ≤
          2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0) :=
        div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by nlinarith only [hL2])))
          (by linarith) (Real.log_pos (by linarith)) h2
      exact (mul_le_mul_of_nonneg_right h3 (by linarith [Z_lam_nonneg hlam])).trans hsmall_sp
    have hdiag_Q : dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ sqSmallR m)
          (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ)) ≤
        ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m := by
      have h1 := dirichletPolyDiag_sqHom_le (P := sqShell x m) (fun _ hp => (Finset.mem_filter.mp hp).2)
        (sqSmallR m) ((2 ^ (2 * (m + 1))) ^ sqSmallR m) (c_primeSq x δ) hXq
      have hx2' : 2 ≤ T ^ genBeta β_K r K ℓ := by dsimp only [x, genCutoff] at hx4; linarith
      have h2 := genSqShell_small_diag_le (m := m) hT hlam hβℓ_pos hx2' hsm_cond
      have h2' : ∑ p ∈ sqShell x m, ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
        simpa only [x, δ, genCutoff, Nat.cast_pow] using h2
      have hfac : (Nat.factorial (sqSmallR m) : ℝ) ≤ (sqSmallR m : ℝ) ^ sqSmallR m := by
        exact_mod_cast Nat.factorial_le_pow (sqSmallR m)
      have hsum_nn : 0 ≤ ∑ p ∈ sqShell x m, ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) :=
        Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [mul_pow]
      exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn h2' _)
        (pow_nonneg hsum_nn _) (pow_nonneg (Nat.cast_nonneg _) _))
    have hdec := sqSmall_decay_le (k := 3 * k) (by positivity) hm_lo
    rw [show 8 * (3 * k) = 24 * k by ring] at hdec
    have hcomb : C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
          (C_bfm * T * L_T T * dirichletPolyDiag (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ)))) ≤
        (2 : ℝ) ^ (-(m : ℝ)) * (C_bfm * C_k * T * L_T T * E_diag) := by
      rw [hdiag_eq]
      have hmul_diag := mul_le_mul hdiag_E hdiag_Q (dirichletPolyDiag_nonneg _ _) (Real.exp_pos _).le
      have hpow_rew : ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) =
          (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m := by
        rw [div_pow, ← pow_mul]
      calc _ ≤ C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
            (C_bfm * T * L_T T * (E_diag * ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul_diag (by positivity)) (by positivity)
        _ = (Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
              ((((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m)) *
            (C_bfm * C_k * T * L_T T * E_diag) := by rw [← hpow_rew]; ring
        _ ≤ (2 : ℝ) ^ (-(m : ℝ)) * (C_bfm * C_k * T * L_T T * E_diag) :=
            mul_le_mul_of_nonneg_right hdec (by positivity)
    exact (mul_le_mul_of_nonneg_left hbfm (by positivity)).trans hcomb
  have hm0_ge1 : 1 ≤ m₀ := by dsimp only [m₀]; unfold sqStart; omega
  calc _ ≤ ∑ m ∈ Finset.Icc m₀ (min m_sp m_max), (2 : ℝ) ^ (-(m : ℝ)) * (C_bfm * C_k * T * L_T T * E_diag) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.Icc m₀ (min m_sp m_max), (2 : ℝ) ^ (-(m : ℝ))) * (C_bfm * C_k * T * L_T T * E_diag) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (C_bfm * C_k * T * L_T T * E_diag) :=
        mul_le_mul_of_nonneg_right (sum_two_pow_neg_Icc_le_one hm0_ge1) (by positivity)
    _ = C_bfm * C_k * T * L_T T * E_diag := one_mul _

/-- Helper for Branch 3 (large prime-square shells) of `gen_eval_sqMajorantAt_le`. -/
private lemma gen_eval_sqMaj_b3
    {C_bfm k β_K r A_step M_w lam ε S_var T : ℝ} {K ℓ : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r)
    (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hSvar0 : 0 ≤ S_var) (hβ_hi : β_K ≤ ε / 16) (hT : 1000 ≤ T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hSvar_le : S_var ≤ L_2 T) (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hElen_2k : (genExpLen (2 * k) β_K r A_step M_w K T ℓ : ℝ) ≤ T ^ (ε / 4))
    (hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hkeff_2k : (2 * k * M_w) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (2 * k * M_w) ^ 2 * Real.exp ((2 * k * M_w) / 2) ≤ Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hSvar_ℓ : ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (Real.log (genCutoff β_K r K T ℓ)) + S_var)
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
    let x := genCutoff β_K r K T ℓ
    let δ := shiftDelta T lam (genBeta β_K r K ℓ)
    let m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
    ∑ m ∈ Finset.Icc (m_sp + 1) (sqMax x),
      Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
              (genExpCoeff (2 * k) β_K r A_step M_w lam K T ℓ) ρ‖ *
           ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
              (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) ρ‖) ≤
      2 * C_bfm * T * L_T T := by
  intro x δ m_sp
  set m_max := sqMax x
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2 : 1024 ≤ L_2 T := le_trans (le_max_left _ _) hL2_big
  have hβℓ_pos : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
  have hβℓ_le : genBeta β_K r K ℓ ≤ β_K := genBeta_le_top hβ hr1 K ℓ
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hxK1 : 1 ≤ T ^ β_K := Real.one_le_rpow hT1 hβ.le
  have hxK_leT : T ^ β_K ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 hβ1).trans_eq (Real.rpow_one T)
  have hx_leT : x ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 hβℓ_le).trans hxK_leT
  have hll_le : Real.log (Real.log x) ≤ L_2 T :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hx_leT)
  have hE2k_bfm : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
          (genExpCoeff (2 * k) β_K r A_step M_w lam K T ℓ) ρ‖ ^ 2 ≤
      C_bfm * T * L_T T * Real.exp ((2 * k) ^ 2 * (Real.log (Real.log x) + S_var)) := by
    have hX2 := two_le_genExpLen (k' := 2 * k) (A_step := A_step) (M_w := M_w) (ℓ := ℓ) hβ hr1 hT hx0
    have hXl := bfm_Xlen_of_rpow (by omega) hT hε0 hε4
      (hElen_2k.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))) hXlen_T
    exact (hBFM _ (T ^ β_K) (2 * k * M_w) _ hX2 hxK1 hxK_leT (by positivity) hXl hkeff_2k
      (vanish_of_smoothOn_le (genBlock_biUnion_le_xK hβ hr1 hT hx0) (multiExpCoeff_smooth _ _ _ _ (ℓ + 1)))
      (genExpCoeff_prime_pow_rec (by positivity) hβ hr1 hMw1 hlam hT hx0 hMw)).trans
      (mul_le_mul_of_nonneg_left (genExpCoeff_diag_le (k' := 2 * k) (S_var := S_var) hβ hr1 hT hx0 hSvar_ℓ)
        (by positivity))
  have hterm : ∀ m ∈ Finset.Icc (m_sp + 1) m_max,
      Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
              (genExpCoeff (2 * k) β_K r A_step M_w lam K T ℓ) ρ‖ *
           ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
              (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) ρ‖) ≤
        ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T) := by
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
      have hm_log_le : (m : ℝ) * Real.log 2 ≤ (genBeta β_K r K ℓ / 2) * Real.log T := by
        have h2m_le : (2 : ℝ) ^ m ≤ Real.sqrt x := by
          have hnz : ⌊Real.sqrt x⌋₊ ≠ 0 := by
            have : (2 : ℝ) ≤ Real.sqrt x := by
              rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hx4
            have : 2 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor (by norm_num; linarith)
            omega
          exact (by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hm_hi).trans (Nat.pow_log_le_self 2 hnz) :
            (2 : ℝ) ^ m ≤ (⌊Real.sqrt x⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
        have hlog := Real.log_le_log (by positivity) h2m_le
        dsimp only [x, genCutoff] at hlog
        rw [Real.log_pow, Real.log_sqrt (Real.rpow_nonneg hTpos.le _), Real.log_rpow hTpos] at hlog
        linarith
      have hβℓ_ε : genBeta β_K r K ℓ ≤ ε / 16 := hβℓ_le.trans hβ_hi
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      have h1 : Real.log 2 ≤ (ε / 16) * Real.log T := by
        have h0 : (1280 : ℝ) ≤ ε * Real.log T := by nlinarith [sq_nonneg k]
        linarith
      have hm1_le : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ (ε / 8) * Real.log T := by push_cast; nlinarith
      exact Nat.le_floor ((one_le_div (by positivity)).mpr hm1_le)
    have hXQ_2 : 2 ≤ (2 ^ (2 * (m + 1))) ^ r_m :=
      le_trans (by norm_num : 2 ≤ 2 ^ 2)
        ((Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ 2 * (m + 1))).trans
          (Nat.le_self_pow (by omega : r_m ≠ 0) _))
    have hXQ_le : (((2 ^ (2 * (m + 1))) ^ r_m : ℕ) : ℝ) ≤ T ^ (ε / 4) := genSqLargeLen_le hε0 hT m
    have hXQ_l := bfm_Xlen_of_rpow (by omega) hT hε0 hε4
      (hXQ_le.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))) hXlen_T
    have hQ_bfm := hHom _ (2 * r_m) (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) hXQ_2 hXQ_l sqHomCoeff_homogeneous
    have hXq : ∀ q, isSmoothOn (sqShell x m) q → q.primeFactorsList.length ≤ r_m →
        q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r_m := fun q hsm hlen => by
      have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
        (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
      calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r_m) ^ 2 := Nat.pow_le_pow_left hq 2
        _ = (2 ^ (2 * (m + 1))) ^ r_m := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hQ_diag : dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ r_m) (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ≤
        ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m := by
      have h1 := dirichletPolyDiag_sqHom_le (P := sqShell x m) (fun _ hp => (Finset.mem_filter.mp hp).2) r_m
        ((2 ^ (2 * (m + 1))) ^ r_m) (c_primeSq x δ) hXq
      have hx2' : 2 ≤ T ^ genBeta β_K r K ℓ := by dsimp only [x, genCutoff] at hx4; linarith
      have h2 := genSqShell_large_diag_le (m := m) hT hlam hβℓ_pos hx2' hMw1 hMw
      have h2' : ∑ p ∈ sqShell x m, ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)) := by
        simpa only [x, δ, genCutoff, Nat.cast_pow] using h2
      have hfac : (Nat.factorial r_m : ℝ) ≤ (r_m : ℝ) ^ r_m := by exact_mod_cast Nat.factorial_le_pow r_m
      have hsum_nn : 0 ≤ ∑ p ∈ sqShell x m, ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) :=
        Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [mul_pow]
      exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn h2' _)
        (pow_nonneg hsum_nn _) (pow_nonneg (Nat.cast_nonneg _) _))
    have hCTL_nn : 0 ≤ C_bfm * T * L_T T := mul_nonneg (mul_nonneg hCbfm.le hTpos.le) hLT.le
    have hden_pos : 0 < ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
    have hbase_nn : 0 ≤ (r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ))) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by norm_num) _))
    have hCS := weighted_cauchy_schwarz (zerosFinset T)
      (fun ρ => (Zeta23.zeroMult ρ : ℝ))
      (fun ρ => ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
        (genExpCoeff (2 * k) β_K r A_step M_w lam K T ℓ) ρ‖)
      (fun ρ => ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
        (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ρ‖)
      (fun _ _ => Nat.cast_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    have hsqrt_E : Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
            (genExpCoeff (2 * k) β_K r A_step M_w lam K T ℓ) ρ‖ ^ 2) ≤
        Real.sqrt (C_bfm * T * L_T T) * Real.exp (2 * k ^ 2 * (L_2 T + S_var)) := by
      refine (Real.sqrt_le_sqrt hE2k_bfm).trans ?_
      rw [Real.sqrt_mul hCTL_nn, ← Real.exp_half]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [hll_le, sq_nonneg k])) (Real.sqrt_nonneg _)
    have hsqrt_Q : Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
            (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ρ‖ ^ 2) /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m ≤
        Real.sqrt (C_bfm * T * L_T T) *
          (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) *
            Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)) := by
      have h1 : Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
              (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ρ‖ ^ 2) ≤
          Real.sqrt (C_bfm * T * L_T T) *
            Real.sqrt (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) := by
        refine (Real.sqrt_le_sqrt (hQ_bfm.trans (mul_le_mul_of_nonneg_left hQ_diag hCTL_nn))).trans_eq ?_
        rw [Real.sqrt_mul hCTL_nn]
      have hdiv : Real.sqrt (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m =
          Real.sqrt ((((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r_m) := by
        rw [← Real.sqrt_sq hden_pos.le, ← Real.sqrt_div (pow_nonneg hbase_nn _), ← pow_mul, mul_comm r_m 2, pow_mul, div_pow]
      have hdec := genSqLarge_decay_le hk hMw1 hε0 hβℓ_pos (hβℓ_le.trans hβ_hi) hT hm_gt hm_hi hL2_big hlogT_big
      calc _ ≤ Real.sqrt (C_bfm * T * L_T T) *
            (Real.sqrt (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) /
              ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hden_pos.le
        _ = Real.sqrt (C_bfm * T * L_T T) *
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
    have hprod_sqrt : Real.sqrt (C_bfm * T * L_T T) * Real.sqrt (C_bfm * T * L_T T) = C_bfm * T * L_T T :=
      Real.mul_self_sqrt hCTL_nn
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have hcoef_nn : 0 ≤ ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T) :=
      mul_nonneg (add_nonneg (Real.rpow_nonneg (by norm_num) _) (div_nonneg zero_le_one (by linarith))) hCTL_nn
    calc _ ≤ Real.exp (2 * k * M_w * L_2 T + 1) *
            (Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
                (genExpCoeff (2 * k) β_K r A_step M_w lam K T ℓ) ρ‖ ^ 2) *
            (Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
                (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ρ‖ ^ 2) /
              ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m)) := by
            rw [div_mul_eq_mul_div, mul_div_assoc, ← mul_div_assoc (Real.sqrt _)]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCS hden_pos.le) (Real.exp_pos _).le
      _ ≤ Real.exp (2 * k * M_w * L_2 T + 1) *
            ((Real.sqrt (C_bfm * T * L_T T) * Real.exp (2 * k ^ 2 * (L_2 T + S_var))) *
             (Real.sqrt (C_bfm * T * L_T T) *
              (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) *
                Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsqrt_E hsqrt_Q (div_nonneg (Real.sqrt_nonneg _) hden_pos.le)
                (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
              (Real.exp_pos _).le
      _ = (Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (L_2 T + S_var)) *
            Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)) *
          (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (Real.sqrt (C_bfm * T * L_T T) * Real.sqrt (C_bfm * T * L_T T))) := by ring
      _ ≤ 1 * (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T)) := by
            rw [hprod_sqrt]; exact mul_le_mul_of_nonneg_right hexp_kill hcoef_nn
      _ = ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T) := one_mul _
  have hsum_coef : ∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) ≤ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 := sum_two_pow_neg_Icc_le_one (a := m_sp + 1) (b := m_max) (by omega)
    have hcard : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) ≤ Real.log T := by
      have hc : (Finset.Icc (m_sp + 1) m_max).card ≤ m_max := by rw [Nat.card_Icc]; omega
      exact (by exact_mod_cast hc : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) ≤ (m_max : ℝ)).trans
        (sqMax_le_logT hT (hβℓ_le.trans hβ1))
    have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
    have h2 : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (1 / (2 * Real.log T)) ≤ 1 / 2 := by
      calc _ ≤ Real.log T * (1 / (2 * Real.log T)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 1 / 2 := by field_simp [hlogT.ne']
    linarith
  calc _ ≤ ∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T))) * (C_bfm * T * L_T T) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * (C_bfm * T * L_T T) := mul_le_mul_of_nonneg_right hsum_coef (by positivity)
    _ = 2 * C_bfm * T * L_T T := by ring

/-- **Unified 3-Branch `BFM` Evaluation (`gen_eval_sqMajorantAt_le`):**
Evaluates `∑_{ρ ∈ zerosFinset T} m_ρ * genSqMajorantAt ... ℓ ρ` for any `ℓ ≤ K`. -/
theorem gen_eval_sqMajorantAt_le
    {C_bfm k β_K r A_step M_w lam ε S_var T : ℝ} {K ℓ : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hSvar0 : 0 ≤ S_var) (hβ_hi : β_K ≤ ε / 16) (hT : 1000 ≤ T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hSvar_le : S_var ≤ L_2 T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0) (hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0)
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
    (hSvar_ℓ : ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (Real.log (genCutoff β_K r K T ℓ)) + S_var)
    (hℓ : ℓ ≤ K)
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
        genSqMajorantAt k β_K r A_step M_w lam ε K T ℓ ρ ≤
      4 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) * T * L_T T *
        Real.exp (k ^ 2 * (Real.log (Real.log (genCutoff β_K r K T ℓ)) + S_var)) := by
  set x := genCutoff β_K r K T ℓ
  set m₀ := sqStart (3 * k)
  set E_diag := Real.exp (k ^ 2 * (Real.log (Real.log x) + S_var))
  set C_k := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2 : 1024 ≤ L_2 T := le_trans (le_max_left _ _) hL2_big
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hxK1 : 1 ≤ T ^ β_K := Real.one_le_rpow hT1 hβ.le
  have hxK_leT : T ^ β_K ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 hβ1).trans_eq (Real.rpow_one T)
  have hElen_k : (genExpLen k β_K r A_step M_w K T ℓ : ℝ) ≤ T ^ (ε / 4) := by
    have h0 : 48 * (k + 1) * M_w * (genBeta β_K r K 0) ^ (1 / 4 : ℝ) ≤ ε / 8 :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (Real.rpow_nonneg (genBeta_pos hβ hr1 K 0).le _)) hElen0
    have h1 : 96 * (k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8 :=
      le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)) (Real.sqrt_nonneg _)) hElen1
    exact genExpLen_le hk hβ hβ1 hr1 hr2 hA1 hMw1 hT hℓ h0 h1
  have hElen_2k : (genExpLen (2 * k) β_K r A_step M_w K T ℓ : ℝ) ≤ T ^ (ε / 4) :=
    genExpLen_le (by positivity) hβ hβ1 hr1 hr2 hA1 hMw1 hT hℓ hElen0 hElen1
  have hkeff_k : (k * M_w) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (k * M_w) ^ 2 * Real.exp ((k * M_w) / 2) ≤ Real.log T := by
    apply bfm_keff_of_beta hT hβ (by positivity) (by linarith)
    have h1 : (k * M_w) * (Real.log 4 + 4) ≤ (2 * k * M_w) * (Real.log 4 + 4) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hk.le (show 0 ≤ M_w by linarith)])
        (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
    have h2 : 100 * (k * M_w) ^ 2 * Real.exp ((k * M_w) / 2) ≤ 100 * (2 * k * M_w) ^ 2 * Real.exp (k * M_w) :=
      mul_le_mul (by nlinarith [mul_nonneg hk.le (show 0 ≤ M_w by linarith)])
        (Real.exp_le_exp.mpr (by linarith [mul_nonneg hk.le (show 0 ≤ M_w by linarith)]))
        (Real.exp_pos _).le (by positivity)
    linarith
  have hkeff_2k : (2 * k * M_w) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (2 * k * M_w) ^ 2 * Real.exp ((2 * k * M_w) / 2) ≤ Real.log T := by
    apply bfm_keff_of_beta hT hβ (by positivity) (by linarith)
    simpa [show (2 * k * M_w) / 2 = k * M_w by ring] using hkeff_logT
  -- Split sum into 3 branches
  have hsplit : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * genSqMajorantAt k β_K r A_step M_w lam ε K T ℓ ρ =
      C_k * (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
          (genExpCoeff k β_K r A_step M_w lam K T ℓ) ρ‖ ^ 2) +
      (∑ m ∈ Finset.Icc m₀ (min (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊) (sqMax x)),
        C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T ℓ m)
                (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x (shiftDelta T lam (genBeta β_K r K ℓ))))) ρ‖ ^ 2) +
      (∑ m ∈ Finset.Icc (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊ + 1) (sqMax x),
        Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
                (genExpCoeff (2 * k) β_K r A_step M_w lam K T ℓ) ρ‖ *
             ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
                (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x (shiftDelta T lam (genBeta β_K r K ℓ)))) ρ‖)) := by
    have hpt : ∀ ρ ∈ zerosFinset T,
        (Zeta23.zeroMult ρ : ℝ) * genSqMajorantAt k β_K r A_step M_w lam ε K T ℓ ρ =
        C_k * ((Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
            (genExpCoeff k β_K r A_step M_w lam K T ℓ) ρ‖ ^ 2) +
        (∑ m ∈ Finset.Icc m₀ (min (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊) (sqMax x)),
          C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
            ((Zeta23.zeroMult ρ : ℝ) *
              ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
                (dirichletConv (genExpAboveCoeff k β_K r A_step M_w lam K T ℓ m)
                  (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x (shiftDelta T lam (genBeta β_K r K ℓ))))) ρ‖ ^ 2)) +
        (∑ m ∈ Finset.Icc (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊ + 1) (sqMax x),
          Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
            ((Zeta23.zeroMult ρ : ℝ) *
              (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
                  (genExpCoeff (2 * k) β_K r A_step M_w lam K T ℓ) ρ‖ *
               ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
                  (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x (shiftDelta T lam (genBeta β_K r K ℓ)))) ρ‖))) := by
      intro ρ _
      dsimp only [genSqMajorantAt, C_k, m₀, x]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · refine Finset.sum_congr rfl fun _ _ => by ring
      · refine Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hsplit]
  have hB1 : C_k * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
          (genExpCoeff k β_K r A_step M_w lam K T ℓ) ρ‖ ^ 2 ≤
      C_bfm * C_k * T * L_T T * E_diag := by
    have hX2 : 2 ≤ genExpLen k β_K r A_step M_w K T ℓ := two_le_genExpLen hβ hr1 hT hx0
    have hXl := bfm_Xlen_of_rpow (by omega) hT hε0 hε4
      (hElen_k.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))) hXlen_T
    have hbfm := hBFM _ (T ^ β_K) (k * M_w) (genExpCoeff k β_K r A_step M_w lam K T ℓ)
      hX2 hxK1 hxK_leT (by positivity) hXl hkeff_k
      (vanish_of_smoothOn_le (genBlock_biUnion_le_xK hβ hr1 hT hx0) (multiExpCoeff_smooth _ _ _ _ (ℓ + 1)))
      (genExpCoeff_prime_pow_rec hk hβ hr1 hMw1 hlam hT hx0 hMw)
    have hdiag := genExpCoeff_diag_le (k' := k) (A_step := A_step) (M_w := M_w) (S_var := S_var) hβ hr1 hT hx0 hSvar_ℓ
    have htot := hbfm.trans (mul_le_mul_of_nonneg_left hdiag (by positivity))
    have hmul := mul_le_mul_of_nonneg_left htot (Real.exp_pos (2 * k * ((m₀ : ℝ) + 80) + 2)).le
    exact hmul.trans_eq (by ring)
  have hB2 := gen_eval_sqMaj_b2 hCbfm hk hβ hβ1 hr1 hMw1 hlam hε0 hε4 hT hL2 hx0 hx0_sp hsmall_sp
    hElen_k hSmallLen hXlen_T hkeff_k hMw hSvar_ℓ hBFM
  have hB3_raw := gen_eval_sqMaj_b3 hCbfm hk hβ hβ1 hr1 hMw1 hlam hε0 hε4 hSvar0 hβ_hi hT hL2_big
    hSvar_le hx0 hElen_2k hlogT_big hXlen_T hkeff_2k hMw hSvar_ℓ hBFM hHom
  have hB3 : 2 * C_bfm * T * L_T T ≤ 2 * C_bfm * C_k * T * L_T T * E_diag := by
    have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos (by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx4)
      rwa [Real.log_exp] at h2)
    have hce : 1 ≤ C_k * E_diag :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
        (Real.one_le_exp (mul_nonneg (sq_nonneg k) (by linarith)))
    calc 2 * C_bfm * T * L_T T = 1 * (2 * C_bfm * T * L_T T) := (one_mul _).symm
      _ ≤ (C_k * E_diag) * (2 * C_bfm * T * L_T T) := mul_le_mul_of_nonneg_right hce (by positivity)
      _ = 2 * C_bfm * C_k * T * L_T T * E_diag := by ring
  linarith only [hB1, hB2, hB3_raw, hB3]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `gen_eval_sqMajorantAt_le` specializes cleanly to `k = 1, r = 2, ε = 1/4, M_w = 1`. -/
example :
    ∀ {C_bfm β_K A_step lam S_var T : ℝ} {K ℓ : ℕ},
      0 < C_bfm → 0 < β_K → β_K ≤ 1 → 1 ≤ A_step → 0 < lam → 0 ≤ S_var →
      β_K ≤ (1 / 4 : ℝ) / 16 → 1000 ≤ T →
      max 1024 ((41 * ((1 : ℝ) ^ 2 + 1 + 10) * 1 ^ 3) ^ 5) ≤ L_2 T → S_var ≤ L_2 T →
      4 ≤ genCutoff β_K 2 K T 0 → 2 * (L_2 T) ^ 2 ≤ genCutoff β_K 2 K T 0 →
      (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K 2 K T 0)) * (10 + 2 * Z_lam lam) ≤ 1 →
      48 * (2 * (1 : ℝ) + 1) * 1 * (genBeta β_K 2 K 0) ^ (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) / 8 →
      96 * (2 * (1 : ℝ) + 1) * A_step / ((2 : ℝ) - 1) * Real.sqrt β_K ≤ (1 / 4 : ℝ) / 8 →
      8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ ((1 / 4 : ℝ) / 4) * Real.log T →
      640 * (20 * ((1 : ℝ) ^ 2 + 1 + 10) * 1 * L_2 T + L_2 T + 2) ≤ (1 / 4 : ℝ) * Real.log T →
      2 * L_2 T + 4 ≤ ((1 / 4 : ℝ) / 2) * Real.log T →
      4 * (1 : ℝ) * 1 * β_K ≤ 1 →
      (2 * (1 : ℝ) * 1) * (Real.log 4 + 4) + 100 * (2 * (1 : ℝ) * 1) ^ 2 * Real.exp ((1 : ℝ) * 1) ≤ (1 / 2) * Real.log T →
      (∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ 1) →
      (∑ p ∈ primeSet (genCutoff β_K 2 K T ℓ),
        ‖c_prime (genCutoff β_K 2 K T ℓ) (shiftDelta T lam (genBeta β_K 2 K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
          Real.log (Real.log (genCutoff β_K 2 K T ℓ)) + S_var) →
      ℓ ≤ K →
      (∀ (X : ℕ) (B k_eff : ℝ) (a : ℕ → ℂ),
        2 ≤ X → 1 ≤ B → B ≤ T → 0 ≤ k_eff →
        (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
        k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ Real.log T →
        (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) →
        (∀ p r' n : ℕ, Nat.Prime p → 1 ≤ r' → 1 ≤ n → a n ≠ 0 →
          ‖a (p ^ r' * n)‖ ≤ k_eff ^ r' / (Nat.factorial r' : ℝ) * ‖a n‖) →
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
          C_bfm * T * L_T T * dirichletPolyDiag X a) →
      (∀ (X m : ℕ) (a : ℕ → ℂ),
        2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
        (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
          C_bfm * T * L_T T * dirichletPolyDiag X a) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          genSqMajorantAt 1 β_K 2 A_step 1 lam (1 / 4) K T ℓ ρ ≤
        4 * C_bfm * Real.exp (2 * 1 * ((sqStart (3 * 1) : ℝ) + 80) + 2) * T * L_T T *
          Real.exp ((1 : ℝ) ^ 2 * (Real.log (Real.log (genCutoff β_K 2 K T ℓ)) + S_var)) :=
  fun hCbfm hβ hβ1 hA1 hlam hSvar0 hβ_hi hT hL2 hSvar_le hx0 hx0_sp hsp hE0 hE1 hSm hlg hXl hkp hkl hMw hSv hℓK hBFM hHom =>
    gen_eval_sqMajorantAt_le hCbfm zero_lt_one hβ hβ1 one_lt_two le_rfl hA1 le_rfl hlam (by norm_num) le_rfl hSvar0
      hβ_hi hT hL2 hSvar_le hx0 hx0_sp hsp hE0 hE1 hSm hlg hXl hkp hkl hMw hSv hℓK hBFM hHom

end MultiscaleBulk.OptLambda
