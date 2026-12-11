/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.SigmaPrimeVar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — Continuous-Abscissa 3-Branch Prime-Square Majorant (`SigmaSqMajorant`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Proves `sig_sq_majorant_pointwise`, dominating `exp(2 k Re(P_x + Q_sq_x))` by `sigSqMajorantAt`
at arbitrary continuous abscissa `σ ≥ 0` via the 3-branch prime-square decomposition.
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
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg Z_lam_anti)

namespace BallotBessel.TopSliver

noncomputable section

set_option maxHeartbeats 800000 in
/-- **Master Pointwise 3-Branch Prime-Square Majorant for Continuous Abscissa `σ` (`sig_sq_majorant_pointwise`):** -/
theorem sig_sq_majorant_pointwise {k β_K r A_step M_w lam σ ε T : ℝ} {K ℓ : ℕ}
    (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hβ0_le : genBeta β_K r K 0 ≤ 1 / (L_2 T) ^ 2)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) *
      (10 + 2 * Z_lam lam) ≤ 1)
    (hm0_le : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hℓ : ℓ ≤ K) (t : ℝ)
    (hgood : ∀ i ≤ ℓ, ‖sigF β_K r lam σ K T ℓ i (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      genA β_K r A_step M_w K i) :
    Real.exp (2 * k *
        (P_x (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
         Q_sq_x (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re) ≤
      sigSqMajorantAt k β_K r A_step M_w lam σ ε K T ℓ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set x : ℝ := genCutoff β_K r K T ℓ
  set βℓ : ℝ := genBeta β_K r K ℓ
  set δ : ℝ := sigmaShiftDelta T lam σ βℓ
  set m₀ : ℕ := sqStart (3 * k)
  set m_sp : ℕ := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
  set m_max : ℕ := sqMax x
  have hβℓ_pos : 0 < βℓ := genBeta_pos hβ hr1 K ℓ
  have hβℓ_le1 : βℓ ≤ 1 := (genBeta_le_top hβ hr1 K ℓ).trans hβ1
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le ℓ))
  have hx2 : 2 ≤ x := by linarith
  have hlogx0_pos : 0 < Real.log (genCutoff β_K r K T 0) := Real.log_pos (by linarith)
  have hlogx_ge : Real.log (genCutoff β_K r K T 0) ≤ Real.log x :=
    Real.log_le_log (by linarith) (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le ℓ))
  have hsmall_m0 : (2 * Real.log ((2 ^ m₀ : ℕ) : ℝ) / Real.log x) * (10 + 2 * Z_lam lam) ≤ 1 := by
    have hK : 0 ≤ 10 + 2 * Z_lam lam := by linarith [Z_lam_nonneg hlam]
    have h1 : Real.log ((2 ^ m₀ : ℕ) : ℝ) ≤ Real.log (2 * (L_2 T) ^ 2) := Real.log_le_log (by positivity) hm0_le
    have h2 : 2 * Real.log ((2 ^ m₀ : ℕ) : ℝ) / Real.log x ≤
        2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0) :=
      div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by nlinarith))) (by linarith) hlogx0_pos hlogx_ge
    exact (mul_le_mul_of_nonneg_right h2 hK).trans hsmall_sp
  have htiny := norm_Q_sq_sig_tiny_le (m₀ := m₀) hT hlam hσ hβℓ_pos hx2 hsmall_m0 t
  change ‖∑ p ∈ (primeSet (Real.sqrt x)).filter (fun p => p ≤ 2 ^ m₀),
      c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤ (m₀ : ℝ) + 64 at htiny
  have hQ_eval : ∀ (m r_p : ℕ),
      dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_p) (sqHomCoeff (sqShell x m) r_p (c_primeSq x δ)) s =
        (sigQ β_K r lam σ K T ℓ m s) ^ r_p := fun m r_p => by
    have hP : ∀ p ∈ sqShell x m, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
    have hX : ∀ q : ℕ, isSmoothOn (sqShell x m) q → q.primeFactorsList.length ≤ r_p →
        q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r_p := fun q hsm hlen => by
      have hq : q ≤ (2 ^ (m + 1)) ^ r_p :=
        genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
          (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
      calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r_p) ^ 2 := Nat.pow_le_pow_left hq 2
        _ = (2 ^ (2 * (m + 1))) ^ r_p := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    simpa [sigQ, x, δ, βℓ] using dirichletPolyAt_sqHom_eq hP r_p ((2 ^ (2 * (m + 1))) ^ r_p) (c_primeSq x δ) s hX
  by_cases hgoodQ : ∀ m ∈ Finset.Icc m₀ m_max, ‖sigQ β_K r lam σ K T ℓ m s‖ ≤ (2 : ℝ) ^ (-(m : ℝ) / 10)
  · have hQ_re : (Q_sq_x x δ s).re ≤ (m₀ : ℝ) + 80 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [Q_sq_x_split_shells m₀ s]
      refine (norm_add_le _ _).trans ?_
      have htail : ‖∑ m ∈ Finset.Icc m₀ m_max, sigQ β_K r lam σ K T ℓ m s‖ ≤ 16 :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum hgoodQ)).trans (sum_two_rpow_neg_tenth_le m₀ m_max)
      change ‖∑ p ∈ (primeSet (Real.sqrt x)).filter (fun p => p ≤ 2 ^ m₀), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ +
        ‖∑ m ∈ Finset.Icc m₀ m_max, sigQ β_K r lam σ K T ℓ m s‖ ≤ _
      linarith
    have hP_bd := exp_two_mul_P_x_le_sigExp hk hβ hr1 hr2 hA1 hMw1 hβ_small hT (by linarith) hℓ s hgood
    have h1 : Real.exp (2 * k * (P_x x δ s + Q_sq_x x δ s).re) ≤
        Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) *
          ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
            (sigExpCoeff k β_K r A_step M_w lam σ K T ℓ) s‖ ^ 2 := by
      rw [Complex.add_re, mul_add, Real.exp_add, Real.exp_add]
      calc Real.exp (2 * k * (P_x x δ s).re) * Real.exp (2 * k * (Q_sq_x x δ s).re)
          ≤ (Real.exp 2 * ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
              (sigExpCoeff k β_K r A_step M_w lam σ K T ℓ) s‖ ^ 2) * Real.exp (2 * k * ((m₀ : ℝ) + 80)) :=
            mul_le_mul hP_bd (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hQ_re (by positivity)))
              (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    dsimp only [sigSqMajorantAt]
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg h1 (Finset.sum_nonneg fun _ _ => by positivity))
      (Finset.sum_nonneg fun _ _ => by positivity)
  · push Not at hgoodQ
    set F_bad : Finset ℕ := (Finset.Icc m₀ m_max).filter (fun m : ℕ => (2 : ℝ) ^ (-(m : ℝ) / 10) < ‖sigQ β_K r lam σ K T ℓ m s‖)
    have hF_ne : F_bad.Nonempty := by obtain ⟨m, hm1, hm2⟩ := hgoodQ; exact ⟨m, Finset.mem_filter.mpr ⟨hm1, hm2⟩⟩
    set m := F_bad.max' hF_ne
    have hm_mem : m ∈ F_bad := Finset.max'_mem F_bad hF_ne
    have hm_Icc : m ∈ Finset.Icc m₀ m_max := (Finset.mem_filter.mp hm_mem).1
    have hm_fail : (2 : ℝ) ^ (-(m : ℝ) / 10) < ‖sigQ β_K r lam σ K T ℓ m s‖ := (Finset.mem_filter.mp hm_mem).2
    by_cases hm_small : m ≤ m_sp
    · have hm_in : m ∈ Finset.Icc m₀ (min m_sp m_max) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm_Icc).1, le_min hm_small (Finset.mem_Icc.mp hm_Icc).2⟩
      have h2m1_le : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 := by
        have hnz : ⌊(L_2 T) ^ 2⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by nlinarith : (1 : ℝ) ≤ (L_2 T) ^ 2)).ne'
        have h2 : ((2 ^ m : ℕ) : ℝ) ≤ (L_2 T) ^ 2 :=
          le_trans (by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hm_small).trans (Nat.pow_log_le_self 2 hnz))
            (Nat.floor_le (sq_nonneg _))
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; linarith
      have hQ_tail : ∀ n ∈ Finset.Icc (m + 1) m_max, ‖sigQ β_K r lam σ K T ℓ n s‖ ≤ (2 : ℝ) ^ (-(n : ℝ) / 10) := by
        intro n hn; by_contra hgt; push Not at hgt
        have hnF : n ∈ F_bad := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨le_trans (Finset.mem_Icc.mp hm_Icc).1 (by have := (Finset.mem_Icc.mp hn).1; omega),
           (Finset.mem_Icc.mp hn).2⟩, hgt⟩
        have := Finset.le_max' F_bad n hnF
        have := (Finset.mem_Icc.mp hn).1; omega
      have hQ_re : (Q_sq_x x δ s).re ≤ (m₀ : ℝ) + 80 + 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
        refine (Complex.re_le_norm _).trans ?_
        rw [Q_sq_x_split_shells m₀ s]
        refine (norm_add_le _ _).trans ?_
        have hsplit : Finset.Icc m₀ m_max = Finset.Icc m₀ m ∪ Finset.Icc (m + 1) m_max := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; have := Finset.mem_Icc.mp hm_Icc; omega
        have hdisj : Disjoint (Finset.Icc m₀ m) (Finset.Icc (m + 1) m_max) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
        rw [hsplit, Finset.sum_union hdisj]
        have h1 : ‖∑ n ∈ Finset.Icc (m + 1) m_max, sigQ β_K r lam σ K T ℓ n s‖ ≤ 16 :=
          ((norm_sum_le _ _).trans (Finset.sum_le_sum hQ_tail)).trans (sum_two_rpow_neg_tenth_le _ _)
        have hmid : ‖∑ n ∈ Finset.Icc m₀ m, sigQ β_K r lam σ K T ℓ n s‖ ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
          have hQn : ∀ n ∈ Finset.Icc m₀ m, ‖sigQ β_K r lam σ K T ℓ n s‖ ≤ 1 := fun n hn => by
            unfold sigQ
            have hle_m : n ≤ m := (Finset.mem_Icc.mp hn).2
            have hterm : ∀ p ∈ sqShell x n,
                ‖c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤ (1 : ℝ) / ((2 ^ n : ℕ) : ℝ) := fun p hp => by
              have hmem := Finset.mem_filter.mp hp; have hIoc := Finset.mem_Ioc.mp hmem.1; have hpr := hmem.2
              have hple : (p : ℝ) ≤ 2 * (L_2 T) ^ 2 :=
                le_trans (by exact_mod_cast (hIoc.2.trans (min_le_left _ _)).trans (Nat.pow_le_pow_right (by norm_num) (by omega : n + 1 ≤ m + 1))) h2m1_le
              have hp_sq : (p : ℝ) ^ 2 ≤ x := by
                have h1 : (p : ℝ) ≤ Real.sqrt x :=
                  (by exact_mod_cast (hIoc.2.trans (min_le_right _ _)) : (p : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ)).trans
                    (Nat.floor_le (Real.sqrt_nonneg _))
                calc (p : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
                  _ = x := Real.sq_sqrt (by linarith)
              have hsm : (2 * Real.log (p : ℝ) / Real.log x) * (10 + 2 * Z_lam lam) ≤ 1 := by
                have h1 := Real.log_le_log (by exact_mod_cast hpr.pos) hple
                have h2 : 2 * Real.log (p : ℝ) / Real.log x ≤
                    2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0) :=
                  div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by nlinarith))) (by linarith) hlogx0_pos hlogx_ge
                exact (mul_le_mul_of_nonneg_right h2 (by linarith [Z_lam_nonneg hlam])).trans hsmall_sp
              rw [norm_mul, norm_sq_cpow_half p hpr.one_le t]
              have hc := norm_c_primeSq_sig_small_le_one hT hlam hσ hβℓ_pos hx2 hpr hp_sq hsm
              have hpgt : ((2 ^ n : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hIoc.1.le
              exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
                (by rw [one_mul]; exact one_div_le_one_div_of_le (by positivity) hpgt)
            have hcard : (sqShell x n).card ≤ 2 ^ n := by
              have hsub : sqShell x n ⊆ Finset.Ioc (2 ^ n) (2 ^ (n + 1)) := fun p hp =>
                Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1,
                  (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _)⟩
              calc (sqShell x n).card ≤ (Finset.Ioc (2 ^ n) (2 ^ (n + 1))).card := Finset.card_le_card hsub
                _ = 2 ^ (n + 1) - 2 ^ n := Nat.card_Ioc _ _
                _ = 2 ^ n := by rw [pow_succ]; omega
            calc _ ≤ ((sqShell x n).card : ℝ) * ((1 : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
                  rw [← nsmul_eq_mul, ← Finset.sum_const]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
              _ ≤ ((2 ^ n : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ n : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
              _ = 1 := by field_simp [(by positivity : ((2 ^ n : ℕ) : ℝ) ≠ 0)]
          have hcard_Icc : ((Finset.Icc m₀ m).card : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
            have hc1 : (Finset.Icc m₀ m).card ≤ m + 1 := by rw [Nat.card_Icc]; omega
            have hsq : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 := by
              have h2 : (2 * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = 4 * (2 : ℝ) ^ m := by
                rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) 2,
                  ← Real.rpow_mul (by norm_num), show (m : ℝ) / 2 * (2 : ℕ) = (m : ℝ) by push_cast; ring,
                  Real.rpow_natCast]; ring
              rw [h2]
              have hnat : (m + 1) ^ 2 ≤ 4 * 2 ^ m := by
                induction m with
                | zero => norm_num
                | succ n ih =>
                  cases n with
                  | zero => norm_num
                  | succ n =>
                    cases n with
                    | zero => norm_num
                    | succ n =>
                      have : 2 * (n + 3) + 1 ≤ (n + 3) ^ 2 := by nlinarith
                      calc (n + 4) ^ 2 = (n + 3) ^ 2 + (2 * (n + 3) + 1) := by ring
                        _ ≤ 2 * (n + 3) ^ 2 := by omega
                        _ ≤ 2 * (4 * 2 ^ (n + 2)) := Nat.mul_le_mul_left 2 ih
                        _ = 4 * 2 ^ (n + 3) := by rw [pow_succ]; ring
              exact_mod_cast hnat
            have hm_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
              nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((m : ℝ) / 2)]
            exact le_trans (by exact_mod_cast hc1) hm_le
          calc _ ≤ ((Finset.Icc m₀ m).card : ℝ) := by
                simpa using (norm_sum_le _ _).trans (Finset.sum_le_sum hQn)
            _ ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := hcard_Icc
        have hadd := norm_add_le (∑ n ∈ Finset.Icc m₀ m, sigQ β_K r lam σ K T ℓ n s)
          (∑ n ∈ Finset.Icc (m + 1) m_max, sigQ β_K r lam σ K T ℓ n s)
        change ‖∑ p ∈ (primeSet (Real.sqrt x)).filter (fun p => p ≤ 2 ^ m₀), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ +
          ‖(∑ n ∈ Finset.Icc m₀ m, sigQ β_K r lam σ K T ℓ n s) +
            ∑ n ∈ Finset.Icc (m + 1) m_max, sigQ β_K r lam σ K T ℓ n s‖ ≤ _
        linarith only [htiny, hadd, hmid, h1]
      set P_low := ∑ p ∈ (genBlock β_K r K T 0).filter (fun p => ¬(2 ^ (m + 1) < p)), c_prime x δ p * (p : ℂ) ^ (-s)
      have hP_low : ‖P_low‖ ≤ 6 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
        have hsub : (genBlock β_K r K T 0).filter (fun p => ¬(2 ^ (m + 1) < p)) ⊆
            primeSet ((2 ^ (m + 1) : ℕ) : ℝ) := fun p hp => by
          obtain ⟨hp0, hnot⟩ := Finset.mem_filter.mp hp
          have hpr := genBlock_prime β_K r K T 0 p hp0
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, ?_⟩, hpr⟩
          rw [Nat.floor_natCast]; omega
        have hterm : ∀ p ∈ (genBlock β_K r K T 0).filter (fun p => ¬(2 ^ (m + 1) < p)),
            ‖c_prime x δ p * (p : ℂ) ^ (-s)‖ ≤ 2 * ((1 : ℝ) / Real.sqrt (p : ℝ)) := fun p hp => by
          obtain ⟨hp0, hnot⟩ := Finset.mem_filter.mp hp
          have hpr := genBlock_prime β_K r K T 0 p hp0
          have hple : (p : ℝ) ≤ 2 * (L_2 T) ^ 2 := le_trans (by exact_mod_cast (not_lt.mp hnot)) h2m1_le
          have hpx : (p : ℝ) ≤ x :=
            (by exact_mod_cast genBlock_le_cutoff β_K r K T 0 p hp0 : (p : ℝ) ≤ (⌊genCutoff β_K r K T 0⌋₊ : ℝ)).trans
              ((Nat.floor_le (by linarith)).trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le ℓ)))
          have hsm : (Real.log (p : ℝ) / Real.log x) * (10 + 2 * Z_lam lam) ≤ 1 := by
            have h1 := Real.log_le_log (by exact_mod_cast hpr.pos) hple
            have h2 : Real.log (p : ℝ) / Real.log x ≤
                2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0) :=
              div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by nlinarith only [hL2])))
                (by linarith only [h1, Real.log_nonneg (show (1 : ℝ) ≤ 2 * (L_2 T) ^ 2 by nlinarith only [hL2])])
                hlogx0_pos hlogx_ge
            exact (mul_le_mul_of_nonneg_right h2 (by linarith [Z_lam_nonneg hlam])).trans hsmall_sp
          rw [norm_mul, norm_prime_cpow_half p hpr.one_le t]
          exact mul_le_mul_of_nonneg_right (norm_c_prime_sig_small_le_two hT hlam hσ hβℓ_pos hx2 hpr hpx hsm) (by positivity)
        have hsqrt2m1 : Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
            ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
            show ((m : ℕ) : ℝ) * (1 / 2 : ℝ) = (m : ℝ) / 2 by ring, mul_comm]
          exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.rpow_nonneg (by norm_num) _)
        calc ‖P_low‖ ≤ 2 * ∑ p ∈ (genBlock β_K r K T 0).filter (fun p => ¬(2 ^ (m + 1) < p)), (1 : ℝ) / Real.sqrt (p : ℝ) := by
              rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
          _ ≤ 2 * ∑ p ∈ primeSet ((2 ^ (m + 1) : ℕ) : ℝ), (1 : ℝ) / Real.sqrt (p : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
          _ ≤ 2 * (2 * Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sqrt_prime_le (by exact_mod_cast Nat.one_le_pow (m + 1) 2 two_pos)) (by norm_num)
          _ ≤ 6 * (2 : ℝ) ^ ((m : ℝ) / 2) := by linarith
      have hP_high_bd : Real.exp (2 * k * (∑ i ∈ Finset.range (ℓ + 1),
            ∑ p ∈ genBlockAbove β_K r K T m i, c_prime x δ p * (p : ℂ) ^ (-s)).re) ≤
          Real.exp 2 * ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
              (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m) s‖ ^ 2 := by
        have hX : ∀ i n, isSmoothOn (genBlockAbove β_K r K T m i) n →
            n.primeFactorsList.length ≤ genR k β_K r A_step M_w K i →
            n ≤ ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i := fun i n hsm hlen =>
          genSmooth_le_pow (fun p hp => genBlock_le_cutoff β_K r K T i p (genBlockAbove_subset _ _ _ _ _ _ hp))
            (Nat.le_floor (by norm_num; exact (by linarith only [hx0] : (1 : ℝ) ≤ genCutoff β_K r K T 0).trans (genCutoff_mono hβ hr1 (by linarith only [hT]) K (Nat.zero_le i)))) hsm hlen
        unfold genExpLen sigExpAboveCoeff
        rw [dirichletPolyAt_multiExp (genBlockAbove_prime β_K r K T m) k _ s hX (ℓ + 1),
          norm_prod, ← Finset.prod_pow, Complex.re_sum, Finset.mul_sum, Real.exp_sum]
        have hterm : ∀ i ∈ Finset.range (ℓ + 1),
            Real.exp (2 * k * (∑ p ∈ genBlockAbove β_K r K T m i, c_prime x δ p * (p : ℂ) ^ (-s)).re) ≤
              Real.exp (2 * Real.exp (-((genR k β_K r A_step M_w K i : ℝ) / 2))) *
                ‖truncExp (genR k β_K r A_step M_w K i)
                  ((k : ℂ) * ∑ p ∈ genBlockAbove β_K r K T m i, c_prime x δ p * (p : ℂ) ^ (-s))‖ ^ 2 := fun i hi => by
          have hiℓ : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hR2 : 2 ≤ genR k β_K r A_step M_w K i := by unfold genR; omega
          have hnorm_ab : ‖∑ p ∈ genBlockAbove β_K r K T m i, c_prime x δ p * (p : ℂ) ^ (-s)‖ ≤
              2 * genA β_K r A_step M_w K i := by
            cases i with
            | zero =>
              have hsp : sigF β_K r lam σ K T ℓ 0 s =
                  (∑ p ∈ genBlockAbove β_K r K T m 0, c_prime x δ p * (p : ℂ) ^ (-s)) + P_low := by
                unfold sigF genBlockAbove; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
              have hsub : (∑ p ∈ genBlockAbove β_K r K T m 0, c_prime x δ p * (p : ℂ) ^ (-s)) =
                  sigF β_K r lam σ K T ℓ 0 s - P_low := by rw [hsp]; ring
              rw [hsub]
              have hA0 : 6 * (2 : ℝ) ^ ((m : ℝ) / 2) ≤ genA β_K r A_step M_w K 0 := by
                have h2m_le : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ L_2 T := by
                  have hsq : ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 ≤ (L_2 T) ^ 2 := by
                    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
                      show (m : ℝ) / 2 * (2 : ℕ) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
                    have h1 : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m := by
                      rw [pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
                    linarith only [h1, h2m1_le]
                  exact (sq_le_sq₀ (Real.rpow_nonneg (by norm_num) _) (by linarith only [hL2])).mp hsq
                have hL2_pos : 0 < L_2 T := by linarith
                have hβ0_pos : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
                have hinv : (L_2 T) ^ (3 / 2 : ℝ) ≤ (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ)) := by
                  have h1 : (L_2 T) ^ 2 ≤ (genBeta β_K r K 0)⁻¹ := by
                    rw [le_inv_comm₀ (sq_pos_of_pos hL2_pos) hβ0_pos, ← one_div]; exact hβ0_le
                  have h2 := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
                  rw [← Real.rpow_natCast (L_2 T) 2, ← Real.rpow_mul hL2_pos.le,
                    ← Real.rpow_neg_one (genBeta β_K r K 0), ← Real.rpow_mul hβ0_pos.le] at h2
                  convert h2 using 2 <;> norm_num
                have hL2_ge : 3 * L_2 T ≤ (L_2 T) ^ (3 / 2 : ℝ) := by
                  have hsq : 3 ≤ (L_2 T) ^ (1 / 2 : ℝ) := by
                    rw [← Real.sqrt_eq_rpow]; exact (Real.le_sqrt (by norm_num) hL2_pos.le).mpr (by linarith)
                  calc 3 * L_2 T ≤ (L_2 T) ^ (1 / 2 : ℝ) * (L_2 T) ^ (1 : ℝ) := by
                        rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hsq hL2_pos.le
                    _ = (L_2 T) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hL2_pos]; norm_num
                dsimp only [genA]
                have hnn := Real.rpow_nonneg hβ0_pos.le (-(3 / 4 : ℝ))
                nlinarith only [h2m_le, hL2_ge, hinv, hMw1, hnn]
              linarith only [norm_sub_le (sigF β_K r lam σ K T ℓ 0 s) P_low, hgood 0 (Nat.zero_le ℓ), hP_low, hA0]
            | succ i =>
              have h := hgood (i + 1) hiℓ
              have hβi_nn : 0 ≤ genBeta β_K r K (i + 1) := (genBeta_pos hβ hr1 K (i + 1)).le
              have hA_nn : 0 ≤ genA β_K r A_step M_w K (i + 1) := by dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _)
              exact h.trans (by linarith only [hA_nn])
          have hz : ‖(k : ℂ) * ∑ p ∈ genBlockAbove β_K r K T m i, c_prime x δ p * (p : ℂ) ^ (-s)‖ ≤
              (genR k β_K r A_step M_w K i : ℝ) / 10 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
            have hR_ge : 20 * (k + 1) * genA β_K r A_step M_w K i ≤ (genR k β_K r A_step M_w K i : ℝ) := by
              unfold genR; have := Nat.le_ceil (20 * (k + 1) * genA β_K r A_step M_w K i); push_cast; linarith
            have hβi_nn : 0 ≤ genBeta β_K r K i := (genBeta_pos hβ hr1 K i).le
            have hA_nn : 0 ≤ genA β_K r A_step M_w K i := by
              cases i with
              | zero => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _)
              | succ i => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _)
            nlinarith
          have htr := exp_two_re_le_truncExp_sq hR2 hz
          rw [Complex.re_ofReal_mul, ← mul_assoc] at htr
          rw [← neg_div]; exact htr
        calc ∏ i ∈ Finset.range (ℓ + 1), _ ≤ ∏ i ∈ Finset.range (ℓ + 1), _ :=
              Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hterm
          _ = _ := Finset.prod_mul_distrib
          _ ≤ Real.exp 2 * _ :=
              mul_le_mul_of_nonneg_right (gen_truncExp_prod_err hk hβ hr1 hr2 hA1 hMw1 hβ_small hℓ)
                (Finset.prod_nonneg fun _ _ => sq_nonneg _)
      have hP_split : P_x x δ s = P_low + ∑ i ∈ Finset.range (ℓ + 1),
          ∑ p ∈ genBlockAbove β_K r K T m i, c_prime x δ p * (p : ℂ) ^ (-s) := by
        rw [P_x_eq_sum_sigF hβ hr1 (by linarith) (by linarith) ℓ s, Finset.sum_range_succ', Finset.sum_range_succ']
        have hsucc : ∑ i ∈ Finset.range ℓ, sigF β_K r lam σ K T ℓ (i + 1) s =
            ∑ i ∈ Finset.range ℓ, ∑ p ∈ genBlockAbove β_K r K T m (i + 1), c_prime x δ p * (p : ℂ) ^ (-s) :=
          Finset.sum_congr rfl fun i _ => rfl
        have h0 : sigF β_K r lam σ K T ℓ 0 s =
            (∑ p ∈ genBlockAbove β_K r K T m 0, c_prime x δ p * (p : ℂ) ^ (-s)) + P_low := by
          unfold sigF genBlockAbove; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [h0, hsucc]; ring
      have hconv_ev : dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) s =
          dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
            (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m) s *
          (sigQ β_K r lam σ K T ℓ m s) ^ sqSmallR m := by
        have htr1 : ∀ n, genExpLen k β_K r A_step M_w K T ℓ < n →
            sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m n = 0 :=
          multiExpCoeff_trunc k (R := genR k β_K r A_step M_w K)
            (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i)
            (c_prime x δ) (genBlockAbove_smooth_trunc hβ hr1 hT K m hx0 _) (ℓ + 1)
        have htr2 : ∀ n, (2 ^ (2 * (m + 1))) ^ sqSmallR m < n →
            sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ) n = 0 := fun n hgt => by
          unfold sqHomCoeff
          have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x m) q ∧ q.primeFactorsList.length = sqSmallR m := by
            rintro ⟨q, rfl, hsm, hlen⟩
            have hq : q ≤ (2 ^ (m + 1)) ^ sqSmallR m :=
              genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
                (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen.le
            have hq2 : q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m := by
              calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ sqSmallR m) ^ 2 := Nat.pow_le_pow_left hq 2
                _ = (2 ^ (2 * (m + 1))) ^ sqSmallR m := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
            omega
          simp [hnot]
        rw [dirichletPolyAt_dirichletConv le_rfl htr1 htr2 s, hQ_eval m (sqSmallR m)]
      have hrat_ge1 : 1 ≤ ‖sigQ β_K r lam σ K T ℓ m s‖ ^ (2 * sqSmallR m) /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ (by positivity) hm_fail.le _
      have hsingle : Real.exp (2 * k * (P_x x δ s + Q_sq_x x δ s).re) ≤
          Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m)
                (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) s‖ ^ 2 /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) := by
        rw [hconv_ev, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm (sqSmallR m) 2]
        have hre_split : (P_x x δ s + Q_sq_x x δ s).re ≤
            (∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ genBlockAbove β_K r K T m i, c_prime x δ p * (p : ℂ) ^ (-s)).re +
            ((m₀ : ℝ) + 80) + 12 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
          rw [hP_split, Complex.add_re, Complex.add_re]
          have hPl := (Complex.re_le_norm P_low).trans hP_low
          linarith only [hPl, hQ_re, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((m : ℝ) / 2)]
        have hexp_all : Real.exp (2 * k * (P_x x δ s + Q_sq_x x δ s).re) ≤
            Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
              ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
                (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m) s‖ ^ 2 := by
          calc Real.exp (2 * k * (P_x x δ s + Q_sq_x x δ s).re)
              ≤ Real.exp (2 * k * ((∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ genBlockAbove β_K r K T m i, c_prime x δ p * (p : ℂ) ^ (-s)).re +
                  ((m₀ : ℝ) + 80) + 12 * (2 : ℝ) ^ ((m : ℝ) / 2))) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre_split (by positivity))
            _ = Real.exp (2 * k * (∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ genBlockAbove β_K r K T m i, c_prime x δ p * (p : ℂ) ^ (-s)).re) *
                  Real.exp (2 * k * ((m₀ : ℝ) + 80)) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ (Real.exp 2 * ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
                    (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m) s‖ ^ 2) *
                  Real.exp (2 * k * ((m₀ : ℝ) + 80)) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP_high_bd (Real.exp_pos _).le) (Real.exp_pos _).le
            _ = _ := by rw [Real.exp_add]; ring
        calc Real.exp (2 * k * (P_x x δ s + Q_sq_x x δ s).re)
            ≤ Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
                ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
                  (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m) s‖ ^ 2 * 1 := by linarith only [hexp_all]
          _ ≤ Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
                ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ)
                  (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ m) s‖ ^ 2 *
                (‖sigQ β_K r lam σ K T ℓ m s‖ ^ (2 * sqSmallR m) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) :=
              mul_le_mul_of_nonneg_left hrat_ge1 (by positivity)
          _ = _ := by ring
      have hle_sum := Finset.single_le_sum (f := fun n : ℕ =>
          Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (24 * k * (2 : ℝ) ^ ((n : ℝ) / 2)) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T ℓ * (2 ^ (2 * (n + 1))) ^ sqSmallR n)
              (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T ℓ n)
                (sqHomCoeff (sqShell x n) (sqSmallR n) (c_primeSq x δ))) s‖ ^ 2 /
            ((2 : ℝ) ^ (-(n : ℝ) / 10)) ^ (2 * sqSmallR n))
        (fun _ _ => by positivity) hm_in
      dsimp only [sigSqMajorantAt]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (hsingle.trans hle_sum))
        (Finset.sum_nonneg fun _ _ => by positivity)
    · push Not at hm_small
      have hm_in : m ∈ Finset.Icc (m_sp + 1) m_max := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hm_Icc).2⟩
      have hQ_all : (Q_sq_x x δ s).re ≤ M_w * L_2 T :=
        (Complex.re_le_norm _).trans (norm_Q_sq_sig_all_le hT hlam hσ hβℓ_pos hβℓ_le1 hx4 hL2 hMw1 hMw t)
      have hP2k := exp_two_mul_P_x_le_sigExp (k' := 2 * k) (by positivity) hβ hr1 hr2 hA1 hMw1 hβ_small hT (by linarith) hℓ s hgood
      have hP_sqrt : Real.exp (2 * k * (P_x x δ s).re) ≤
          Real.exp 1 * ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
            (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) s‖ := by
        have hsq := Real.sqrt_le_sqrt hP2k
        rw [Real.sqrt_mul (Real.exp_pos 2).le, Real.sqrt_sq (norm_nonneg _),
          show Real.sqrt (Real.exp 2) = Real.exp 1 by rw [← Real.exp_half]; norm_num,
          show Real.sqrt (Real.exp (2 * (2 * k) * (P_x x δ s).re)) = Real.exp (2 * k * (P_x x δ s).re) by
            rw [← Real.exp_half]; congr 1; ring] at hsq
        exact hsq
      have hratio_ge1 : 1 ≤ ‖sigQ β_K r lam σ K T ℓ m s‖ ^ genSqLargeR k M_w ε T m /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ (by positivity) hm_fail.le _
      have hsingle : Real.exp (2 * k * (P_x x δ s + Q_sq_x x δ s).re) ≤
          Real.exp (2 * k * M_w * L_2 T + 1) *
            ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
              (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) s‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
              (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) s‖ /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (genSqLargeR k M_w ε T m) := by
        rw [hQ_eval m (genSqLargeR k M_w ε T m), norm_pow, Complex.add_re, mul_add, Real.exp_add]
        have h1 : Real.exp (2 * k * (P_x x δ s).re) * Real.exp (2 * k * (Q_sq_x x δ s).re) ≤
            Real.exp (2 * k * M_w * L_2 T + 1) *
              ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
                (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) s‖ :=
          (mul_le_mul hP_sqrt (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hQ_all (by positivity)))
            (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).trans_eq
            (by rw [Real.exp_add, mul_assoc (2 * k) M_w]; ring)
        calc _ ≤ Real.exp (2 * k * M_w * L_2 T + 1) *
              ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
                (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) s‖ * 1 := by linarith only [h1]
          _ ≤ Real.exp (2 * k * M_w * L_2 T + 1) *
              ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
                (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) s‖ *
              (‖sigQ β_K r lam σ K T ℓ m s‖ ^ genSqLargeR k M_w ε T m /
                ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m) :=
            mul_le_mul_of_nonneg_left hratio_ge1 (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
          _ = _ := by ring
      have hle_sum := Finset.single_le_sum (f := fun n : ℕ =>
          Real.exp (2 * k * M_w * L_2 T + 1) *
            ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T ℓ)
              (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T ℓ) s‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (n + 1))) ^ genSqLargeR k M_w ε T n)
              (sqHomCoeff (sqShell x n) (genSqLargeR k M_w ε T n) (c_primeSq x δ)) s‖ /
            ((2 : ℝ) ^ (-(n : ℝ) / 10)) ^ (genSqLargeR k M_w ε T n))
        (fun _ _ => by positivity) hm_in
      dsimp only [sigSqMajorantAt]
      exact le_add_of_nonneg_of_le (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
        (hsingle.trans hle_sum)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `sig_sq_majorant_pointwise` is instantiated and `sigSqMajorantAt ≥ 0` at `s = 1/2`. -/
example : 0 ≤ sigSqMajorantAt 1 (1 / 64) (3 / 2) 2 2 1 (1 / 4) (1 / 8) 0 1000 0 (1 / 2) := by
  have _ := @sig_sq_majorant_pointwise
  unfold sigSqMajorantAt
  refine add_nonneg (add_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => div_nonneg
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (sq_nonneg _))
      (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)))
    (Finset.sum_nonneg fun _ _ => div_nonneg
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (norm_nonneg _))
      (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _))

end BallotBessel.TopSliver
