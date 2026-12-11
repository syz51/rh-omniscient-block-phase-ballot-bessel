/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.TopSliver.SigmaHarperEvalR1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B3`) — Continuous-Abscissa Harper Evaluation: Region 2 (`SigmaHarperEvalR2`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
Proves `sig_eval_region2_le`, evaluating the Region 2 (`S_hol(j, ℓ)`) continuous `L²` integral
on `[T - 1, 2 T + 1]` via `cont_dirichletPolyAt_l2_ext` and `cont_cauchy_schwarz_Icc`.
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
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg Z_lam_anti)

namespace BallotBessel.TopSliver

noncomputable section

/-! ## 3. Region 2 (`S_hol(j, ℓ)`) Continuous `L²` Evaluation -/

set_option maxHeartbeats 800000 in
/-- **Region 2 (`S_hol(j, ℓ)`) Continuous Evaluation (`sig_eval_region2_le`):** -/
theorem sig_eval_region2_le
    {C_mv k C₂_grid C_const β_K r A_step M_w lam σ ε S_var' T : ℝ} {K : ℕ}
    (hCmv : 0 < C_mv) (hk : 0 < k) (hC2 : 1 ≤ C₂_grid) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam)
    (hσ_lo : 1 / (2 * Real.log T) ≤ σ) (hσ_half : σ ≤ 1 / 2)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hSvar0 : 0 ≤ S_var')
    (hβ_hi : β_K ≤ ε / 16) (hβ_small : β_K ≤ (r - 1) ^ 2 / 4)
    (hA_step : 2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-2 * (k * C₂_grid * r + 2) / (1 - 2 * ε)))
    (hT : 1000 ≤ T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hSvar_le : S_var' ≤ L_2 T)
    (hx0_e4 : Real.exp 4 ≤ genCutoff β_K r K T 0)
    (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
    (hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1)
    (hElen0 : 48 * (2 * k + 1) * M_w * (genBeta β_K r K 0) ^ (1 / 4 : ℝ) ≤ ε / 8)
    (hElen1 : 96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8)
    (hSmallLen : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T)
    (hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hSvar_all : ∀ i ≤ K, ∑ p ∈ primeSet (genCutoff β_K r K T i),
      ‖c_prime (genCutoff β_K r K T i) (sigmaShiftDelta T lam σ (genBeta β_K r K i)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (1 / σ) + S_var')
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X → (X : ℝ) ≤ T →
      ∫ u in Set.Icc (T - 1) (2 * T + 1),
        ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        C_mv * T * dirichletPolyDiag X a) :
    let m₀ := sqStart (3 * k)
    let C_k := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
    ∫ u in Set.Icc (T - 1) (2 * T + 1),
      (∑ j ∈ Finset.Icc 1 K, ∑ ℓ ∈ Finset.Icc j K,
        Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
          sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
          (‖sigF β_K r lam σ K T ℓ j (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
            genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j)) ≤
      8 * C_mv * C_k * Real.exp (2 * k * C_const) * T * Real.exp (k ^ 2 * (Real.log (1 / σ) + S_var')) := by
  intro m₀ C_k
  set E_sig := Real.exp (k ^ 2 * (Real.log (1 / σ) + S_var'))
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hL2 : 1024 ≤ L_2 T := le_trans (le_max_left _ _) hL2_big
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_lo
  have hx0_4 : 4 ≤ genCutoff β_K r K T 0 := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hx0_e4
  have hT_rpow_le : ∀ a : ℝ, a ≤ 1 → T ^ a ≤ T := fun a ha => (Real.rpow_le_rpow_of_exponent_le hT1 ha).trans_eq (Real.rpow_one T)
  have hint_pair : ∀ j ∈ Finset.Icc 1 K, ∀ ℓ ∈ Finset.Icc j K, IntegrableOn (fun u : ℝ =>
      Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
        sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
        (‖sigF β_K r lam σ K T ℓ j (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j))
      (Set.Icc (T - 1) (2 * T + 1)) := fun _ _ _ _ =>
    (((continuous_const.mul (continuous_sigSqMajorantAt _ _ _ _ _ _ _ _ _ _ _)).mul
      (((continuous_norm_sigF _ _ _ _ _ _ _ _).div_const _).pow _))).continuousOn.integrableOn_Icc
  rw [MeasureTheory.integral_finsetSum _ fun j hj => MeasureTheory.integrable_finsetSum _ (hint_pair j hj)]
  have hterm_jℓ : ∀ j ∈ Finset.Icc 1 K, ∀ ℓ ∈ Finset.Icc j K, ∫ u in Set.Icc (T - 1) (2 * T + 1),
        Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
          sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
          (‖sigF β_K r lam σ K T ℓ j (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) ≤
        4 * C_mv * C_k * Real.exp (2 * k * C_const) * T * E_sig * Real.exp (-4 / genBeta β_K r K j) := by
    intro j hj ℓ hℓ; obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj; obtain ⟨hjℓ, hℓK⟩ := Finset.mem_Icc.mp hℓ
    set x_p := genCutoff β_K r K T (j - 1); set δ_p := sigmaShiftDelta T lam σ (genBeta β_K r K (j - 1))
    set m_j := genM β_K r ε K j; set X_B := ⌊genCutoff β_K r K T j⌋₊ ^ m_j
    set b_j := blockHomCoeff (genBlock β_K r K T j) m_j (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))
    set m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊; set m_max := sqMax x_p
    have hAj_pos : 0 < genA β_K r A_step M_w K j := by
      cases j with | zero => omega | succ j' => dsimp only [genA]; have := genBeta_pos hβ hr1 K (j' + 1); positivity
    have hB_ev : ∀ s : ℂ, ‖sigF β_K r lam σ K T ℓ j s‖ ^ (2 * m_j) = ‖dirichletPolyAt X_B b_j s‖ ^ 2 := fun s => by
      have hev : dirichletPolyAt X_B b_j s = (sigF β_K r lam σ K T ℓ j s) ^ m_j := by
        simpa [sigF] using dirichletPolyAt_blockHom_eq (genBlock_prime β_K r K T j) m_j X_B _ s
          (genBlock_smooth_trunc hβ hr1 hT K hx0_4 (fun _ => m_j) j)
      rw [hev, norm_pow, ← pow_mul, mul_comm m_j 2]
    have hB_trunc : ∀ n, X_B < n → b_j n = 0 := genBlock_hom_trunc hβ hr1 hT hx0_4 _
    have hXB_ge1 : 1 ≤ X_B := one_le_pow₀ (Nat.le_floor (by
      have := hx0_4.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le j)); norm_num; linarith))
    have hXB_le : (X_B : ℝ) ≤ T ^ (1 - ε) := genBlock_hom_len_le hβ hr1 hε4 hT
    have hB_diag : dirichletPolyDiag X_B b_j ≤ ((m_j : ℝ) * (2 * M_w ^ 2 * (r - 1))) ^ m_j := by
      have h1 := dirichletPolyDiag_blockHom_le (genBlock_prime β_K r K T j) m_j X_B
        (c_prime (genCutoff β_K r K T ℓ) (sigmaShiftDelta T lam σ (genBeta β_K r K ℓ)))
        (genBlock_smooth_trunc hβ hr1 hT K hx0_4 (fun _ => m_j) j)
      have h2 := sigBlock_step_diag_le hβ hr1 hlam hσ_pos.le hT hx0_e4 hlog_x0 hMw hj1 hjℓ hℓK
      have hfac : (Nat.factorial m_j : ℝ) ≤ (m_j : ℝ) ^ m_j := by exact_mod_cast Nat.factorial_le_pow m_j
      rw [mul_pow]
      exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) h2 _)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) _) (pow_nonneg (Nat.cast_nonneg _) _))
    have hdec_B : Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) *
          (dirichletPolyDiag X_B b_j / (genA β_K r A_step M_w K j) ^ (2 * m_j)) ≤
        Real.exp (-4 / genBeta β_K r K j) := by
      have h1 := gen_step_chebyshev_decay_le hk hC2 hMw1 hβ hr1 hε0 hε4 hβ_hi hA1 hA_step hj1 hjK
      have hpow_eq : ((m_j : ℝ) * (2 * M_w ^ 2 * (r - 1))) ^ m_j / (genA β_K r A_step M_w K j) ^ (2 * m_j) =
          (((m_j : ℝ) * (2 * M_w ^ 2 * (r - 1))) / (genA β_K r A_step M_w K j) ^ 2) ^ m_j := by
        rw [div_pow, ← pow_mul, mul_comm 2 m_j]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB_diag (pow_nonneg hAj_pos.le _)) (Real.exp_pos _).le).trans
        (hpow_eq ▸ h1)
    have hElen_k : (genExpLen k β_K r A_step M_w K T (j - 1) : ℝ) ≤ T ^ (ε / 4) :=
      genExpLen_le hk hβ hβ1 hr1 hr2 hA1 hMw1 hT (by omega)
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (Real.rpow_nonneg (genBeta_pos hβ hr1 K 0).le _)).trans hElen0)
        ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)) (Real.sqrt_nonneg _)).trans hElen1)
    have hElen_2k : (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) : ℝ) ≤ T ^ (ε / 4) :=
      genExpLen_le (by positivity) hβ hβ1 hr1 hr2 hA1 hMw1 hT (by omega) hElen0 hElen1
    have hdj1 : Disjoint ((Finset.range (j - 1 + 1)).biUnion (genBlock β_K r K T)) (genBlock β_K r K T j) := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi; exact genBlock_disjoint hβ hr1 hT1 K i j (by have := Finset.mem_range.mp hi; omega)
    have hpre_split : Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) =
        Real.exp (2 * k * C_const) * Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    -- Rewrite integrand into 3 branches multiplied by `b_j`
    have hrew_pt : ∀ u : ℝ,
        Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
          sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
          (‖sigF β_K r lam σ K T ℓ j (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
            genA β_K r A_step M_w K j) ^ (2 * m_j) =
        Real.exp (2 * k * C_const) * (
          (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j)) *
            (C_k * ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T (j - 1) * X_B)
              (dirichletConv (sigExpCoeff k β_K r A_step M_w lam σ K T (j - 1)) b_j)
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) +
          ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
            (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
              C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) *
              ‖dirichletPolyAt ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
                (dirichletConv (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
                  (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j)
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 +
          ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
            (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
              Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (genSqLargeR k M_w ε T m)) *
              (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
                (dirichletConv (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T (j - 1)) b_j)
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
               ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m * X_B)
                (dirichletConv (sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p)) b_j)
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖)) := fun u => by
      set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I
      have htr_E1 : ∀ n, genExpLen k β_K r A_step M_w K T (j - 1) < n →
          sigExpCoeff k β_K r A_step M_w lam σ K T (j - 1) n = 0 :=
        multiExpCoeff_trunc k (R := genR k β_K r A_step M_w K)
          (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i)
          (c_prime x_p δ_p) (genBlock_smooth_trunc hβ hr1 hT K hx0_4 _) (j - 1 + 1)
      have htr_E2 : ∀ n, genExpLen (2 * k) β_K r A_step M_w K T (j - 1) < n →
          sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T (j - 1) n = 0 :=
        multiExpCoeff_trunc (2 * k) (R := genR (2 * k) β_K r A_step M_w K)
          (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR (2 * k) β_K r A_step M_w K i)
          (c_prime x_p δ_p) (genBlock_smooth_trunc hβ hr1 hT K hx0_4 _) (j - 1 + 1)
      have hc1 : ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T (j - 1) * X_B)
            (dirichletConv (sigExpCoeff k β_K r A_step M_w lam σ K T (j - 1)) b_j) s‖ ^ 2 =
          ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T (j - 1))
            (sigExpCoeff k β_K r A_step M_w lam σ K T (j - 1)) s‖ ^ 2 * ‖dirichletPolyAt X_B b_j s‖ ^ 2 := by
        rw [dirichletPolyAt_dirichletConv le_rfl htr_E1 hB_trunc s, norm_mul, mul_pow]
      have hc2 : ∀ m, ‖dirichletPolyAt ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
            (dirichletConv (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
              (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j) s‖ ^ 2 =
          ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
              (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) s‖ ^ 2 * ‖dirichletPolyAt X_B b_j s‖ ^ 2 := fun m => by
        have htr_ab : ∀ n, genExpLen k β_K r A_step M_w K T (j - 1) < n →
            sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m n = 0 :=
          multiExpCoeff_trunc k (R := genR k β_K r A_step M_w K)
            (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i)
            (c_prime x_p δ_p) (genBlockAbove_smooth_trunc hβ hr1 hT K m hx0_4 _) (j - 1 + 1)
        have htr_Q : ∀ n, (2 ^ (2 * (m + 1))) ^ sqSmallR m < n →
            sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p) n = 0 := fun n hgt => by
          unfold sqHomCoeff
          have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x_p m) q ∧ q.primeFactorsList.length = sqSmallR m := by
            rintro ⟨q, rfl, hsm, hlen⟩
            have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
              (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen.le
            have : q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m := by
              calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ sqSmallR m) ^ 2 := Nat.pow_le_pow_left hq 2
                _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
            omega
          simp [hnot]
        have htr_conv : ∀ n, genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m < n →
            dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
              (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p)) n = 0 := fun n hgt => by
          unfold dirichletConv; refine Finset.sum_eq_zero fun d hd => ?_
          obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
          by_cases h1 : genExpLen k β_K r A_step M_w K T (j - 1) < d
          · rw [htr_ab d h1, zero_mul]
          · push Not at h1
            have h2 : (2 ^ (2 * (m + 1))) ^ sqSmallR m < n / d := by
              by_contra hle; push Not at hle
              have : n ≤ genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m := by
                rw [← Nat.mul_div_cancel' hdvd]; exact Nat.mul_le_mul h1 hle
              omega
            rw [htr_Q _ h2, mul_zero]
        rw [dirichletPolyAt_dirichletConv le_rfl htr_conv hB_trunc s, norm_mul, mul_pow]
      have hc3 : ∀ m, ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
              (dirichletConv (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T (j - 1)) b_j) s‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m * X_B)
              (dirichletConv (sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p)) b_j) s‖ =
          ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1))
              (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T (j - 1)) s‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
              (sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p)) s‖ *
            ‖dirichletPolyAt X_B b_j s‖ ^ 2 := fun m => by
        have htr_Q : ∀ n, (2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m < n →
            sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p) n = 0 := fun n hgt => by
          unfold sqHomCoeff
          have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x_p m) q ∧ q.primeFactorsList.length = genSqLargeR k M_w ε T m := by
            rintro ⟨q, rfl, hsm, hlen⟩
            have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
              (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen.le
            have : q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m := by
              calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ genSqLargeR k M_w ε T m) ^ 2 := Nat.pow_le_pow_left hq 2
                _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
            omega
          simp [hnot]
        rw [dirichletPolyAt_dirichletConv le_rfl htr_E2 hB_trunc s, dirichletPolyAt_dirichletConv le_rfl htr_Q hB_trunc s, norm_mul, norm_mul]; ring
      set M_sq := sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) s
      rw [div_pow, hB_ev s, hpre_split]
      calc Real.exp (2 * k * C_const) * Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) * M_sq *
              (‖dirichletPolyAt X_B b_j s‖ ^ 2 / genA β_K r A_step M_w K j ^ (2 * m_j))
          = Real.exp (2 * k * C_const) * ((Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) /
              genA β_K r A_step M_w K j ^ (2 * m_j) * ‖dirichletPolyAt X_B b_j s‖ ^ 2) * M_sq) := by ring
        _ = _ := by
          congr 1; dsimp only [M_sq, sigSqMajorantAt]; simp_rw [hc1, hc2, hc3]
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ => by ring))
            (Finset.sum_congr rfl fun _ _ => by ring)
    simp_rw [hrew_pt]
    rw [integral_const_mul]
    have hi1 : IntegrableOn (fun u : ℝ =>
        (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j)) *
          (C_k * ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T (j - 1) * X_B)
            (dirichletConv (sigExpCoeff k β_K r A_step M_w lam σ K T (j - 1)) b_j)
            (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2)) (Set.Icc (T - 1) (2 * T + 1)) :=
      (continuous_const.mul (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _))).continuousOn.integrableOn_Icc
    have hi2 : ∀ m ∈ Finset.Icc m₀ (min m_sp m_max), IntegrableOn (fun u : ℝ =>
        (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
          C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) *
          ‖dirichletPolyAt ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
            (dirichletConv (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
              (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j)
            (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) (Set.Icc (T - 1) (2 * T + 1)) := fun _ _ =>
      (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).continuousOn.integrableOn_Icc
    have hi3 : ∀ m ∈ Finset.Icc (m_sp + 1) m_max, IntegrableOn (fun u : ℝ =>
        (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
          Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (genSqLargeR k M_w ε T m)) *
          (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
            (dirichletConv (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T (j - 1)) b_j)
            (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
           ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m * X_B)
            (dirichletConv (sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p)) b_j)
            (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖)) (Set.Icc (T - 1) (2 * T + 1)) := fun _ _ =>
      (continuous_const.mul ((continuous_norm_dirichletPolyAt _ _).mul
        (continuous_norm_dirichletPolyAt _ _))).continuousOn.integrableOn_Icc
    have hi2_sum := MeasureTheory.integrable_finsetSum _ hi2
    have hi3_sum := MeasureTheory.integrable_finsetSum _ hi3
    have hint_add3 : ∀ {f g h : ℝ → ℝ} {s : Set ℝ}, IntegrableOn f s → IntegrableOn g s → IntegrableOn h s →
        ∫ u in s, (f u + g u + h u) = (∫ u in s, f u) + (∫ u in s, g u) + ∫ u in s, h u := fun {f g _ s} hf hg hh => by
      have hfg : IntegrableOn (fun u => f u + g u) s := hf.add hg
      rw [MeasureTheory.integral_add hfg hh, MeasureTheory.integral_add hf hg]
    rw [hint_add3 hi1 hi2_sum hi3_sum, MeasureTheory.integral_finsetSum _ hi2, MeasureTheory.integral_finsetSum _ hi3]
    -- Bound each of the 3 branches by `C_mv * C_k * T * E_sig * exp(-4/β_j)` (1 + 1 + 2 = 4)
    have hR2_b1 : ∫ u in Set.Icc (T - 1) (2 * T + 1),
          (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j)) *
            (C_k * ‖dirichletPolyAt (genExpLen k β_K r A_step M_w K T (j - 1) * X_B)
              (dirichletConv (sigExpCoeff k β_K r A_step M_w lam σ K T (j - 1)) b_j)
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) ≤
        C_mv * C_k * T * E_sig * Real.exp (-4 / genBeta β_K r K j) := by
      rw [integral_const_mul, integral_const_mul]
      have hX_1 : 1 ≤ genExpLen k β_K r A_step M_w K T (j - 1) * X_B :=
        Nat.mul_pos (lt_of_lt_of_le (by norm_num) (two_le_genExpLen hβ hr1 hT hx0_4)) hXB_ge1
      have hX_le : ((genExpLen k β_K r A_step M_w K T (j - 1) * X_B : ℕ) : ℝ) ≤ T := by
        rw [Nat.cast_mul]
        calc _ ≤ T ^ (ε / 4) * T ^ (1 - ε) := mul_le_mul hElen_k hXB_le (Nat.cast_nonneg _) (Real.rpow_nonneg hTpos.le _)
          _ = T ^ (1 - 3 * ε / 4) := by rw [← Real.rpow_add hTpos]; congr 1; ring
          _ ≤ T := hT_rpow_le _ (by linarith)
      have hmv1 := hmv (genExpLen k β_K r A_step M_w K T (j - 1) * X_B)
        (dirichletConv (sigExpCoeff k β_K r A_step M_w lam σ K T (j - 1)) b_j) hX_1 hX_le
      have hdiag_eq := dirichletPolyDiag_dirichletConv hdj1 le_rfl (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1))
        (gen_blockHomCoeff_smooth _ _ _) (multiExpCoeff_trunc k (R := genR k β_K r A_step M_w K)
          (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i)
          (c_prime x_p δ_p) (genBlock_smooth_trunc hβ hr1 hT K hx0_4 _) (j - 1 + 1)) hB_trunc
      have hdiag_eq' : dirichletPolyDiag (genExpLen k β_K r A_step M_w K T (j - 1) * X_B)
            (dirichletConv (sigExpCoeff k β_K r A_step M_w lam σ K T (j - 1)) b_j) =
          dirichletPolyDiag (genExpLen k β_K r A_step M_w K T (j - 1))
            (sigExpCoeff k β_K r A_step M_w lam σ K T (j - 1)) * dirichletPolyDiag X_B b_j := hdiag_eq
      rw [hdiag_eq'] at hmv1
      have hdiag_E := sigExpCoeff_diag_le (k' := k) (A_step := A_step) (M_w := M_w) (S_var' := S_var') hβ hr1 hT hx0_4 (hSvar_all (j - 1) (by omega))
      calc _ ≤ (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j)) *
            (C_k * (C_mv * T * (E_sig * dirichletPolyDiag X_B b_j))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hmv1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiag_E (dirichletPolyDiag_nonneg _ _)) (by positivity)))
              (Real.exp_pos _).le) (by positivity)
        _ = (C_mv * C_k * T * E_sig) * (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) *
              (dirichletPolyDiag X_B b_j / (genA β_K r A_step M_w K j) ^ (2 * m_j))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdec_B (by positivity)
    have hR2_b2 : ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
          ∫ u in Set.Icc (T - 1) (2 * T + 1),
            (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
              C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) *
              ‖dirichletPolyAt ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
                (dirichletConv (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
                  (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j)
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        C_mv * C_k * T * E_sig * Real.exp (-4 / genBeta β_K r K j) := by
      have hterm : ∀ m ∈ Finset.Icc m₀ (min m_sp m_max),
          ∫ u in Set.Icc (T - 1) (2 * T + 1),
            (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
              C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) *
              ‖dirichletPolyAt ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
                (dirichletConv (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
                  (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j)
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
            (2 : ℝ) ^ (-(m : ℝ)) * (C_mv * C_k * T * E_sig * Real.exp (-4 / genBeta β_K r K j)) := fun m hm => by
        obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
        rw [integral_const_mul]
        have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ (L_2 T) ^ 2 := by
          have hnz : ⌊(L_2 T) ^ 2⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by nlinarith : (1 : ℝ) ≤ (L_2 T) ^ 2)).ne'
          exact (by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (hm_hi.trans (min_le_left _ _))).trans (Nat.pow_log_le_self 2 hnz) :
            ((2 ^ m : ℕ) : ℝ) ≤ (⌊(L_2 T) ^ 2⌋₊ : ℝ)).trans (Nat.floor_le (sq_nonneg _))
        have h2m1_le : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 := by rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; linarith
        have hX_1 : 1 ≤ (genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (le_trans (by norm_num) (two_le_genExpLen hβ hr1 hT hx0_4))
              (one_le_pow₀ (one_le_pow₀ (by norm_num)))) hXB_ge1
        have hX_le : (((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B : ℕ) : ℝ) ≤ T := by
          rw [Nat.cast_mul, Nat.cast_mul]
          have h2 := genSqSmallLen_le hT h2m_le (by linarith) hSmallLen
          calc _ ≤ (T ^ (ε / 4) * T ^ (ε / 4)) * T ^ (1 - ε) :=
                mul_le_mul (mul_le_mul hElen_k h2 (Nat.cast_nonneg _) (Real.rpow_nonneg hTpos.le _)) hXB_le
                  (Nat.cast_nonneg _) (by positivity)
            _ = T ^ (1 - ε / 2) := by rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]; congr 1; ring
            _ ≤ T := hT_rpow_le _ (by linarith)
        have hmv2 := hmv ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
          (dirichletConv (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
            (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j) hX_1 hX_le
        have hdj_ab : Disjoint ((Finset.range (j - 1 + 1)).biUnion (genBlockAbove β_K r K T m)) (sqShell x_p m) := by
          rw [Finset.disjoint_biUnion_left]
          intro i _; exact genBlockAbove_disjoint_sqShell hβ hr1 hT1 K m (Nat.le_floor (h2m1_le.trans hx0_sp)) x_p i
        have hdj_B : Disjoint (((Finset.range (j - 1 + 1)).biUnion (genBlockAbove β_K r K T m)) ∪ sqShell x_p m) (genBlock β_K r K T j) := by
          rw [Finset.disjoint_union_left]
          refine ⟨by rw [Finset.disjoint_biUnion_left]; intro i hi; exact
            Disjoint.mono_left (genBlockAbove_subset β_K r K T m i) (genBlock_disjoint hβ hr1 hT1 K i j (by have := Finset.mem_range.mp hi; omega)), ?_⟩
          rw [Finset.disjoint_left]; intro p hp1 hp2
          have h1 : (p : ℝ) ≤ genCutoff β_K r K T 0 :=
            (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2.trans (min_le_left _ _) : (p : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ)).trans
              (h2m1_le.trans hx0_sp)
          have h2 : ⌊genCutoff β_K r K T (j - 1)⌋₊ < p := by
            cases j with | zero => omega | succ j' => exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
          have h3 : ⌊genCutoff β_K r K T 0⌋₊ ≤ ⌊genCutoff β_K r K T (j - 1)⌋₊ :=
            Nat.floor_mono (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le _))
          have h4 : p ≤ ⌊genCutoff β_K r K T 0⌋₊ := Nat.le_floor h1
          omega
        have hXq : ∀ q, isSmoothOn (sqShell x_p m) q → q.primeFactorsList.length ≤ sqSmallR m → q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m :=
          fun q hsm hlen => by
            have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
              (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
            calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ sqSmallR m) ^ 2 := Nat.pow_le_pow_left hq 2
              _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
        have hQ_tr : ∀ n, (2 ^ (2 * (m + 1))) ^ sqSmallR m < n → sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p) n = 0 := fun n hgt => by
          unfold sqHomCoeff
          have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x_p m) q ∧ q.primeFactorsList.length = sqSmallR m := by
            rintro ⟨q, rfl, hsm, hlen⟩; have := hXq q hsm hlen.le; omega
          simp [hnot]
        have htr_ab := multiExpCoeff_trunc k (R := genR k β_K r A_step M_w K)
          (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i)
          (c_prime x_p δ_p) (genBlockAbove_smooth_trunc hβ hr1 hT K m hx0_4 _) (j - 1 + 1)
        have htr_conv : ∀ n, genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m < n →
            dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
              (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p)) n = 0 := fun n hgt => by
          unfold dirichletConv; refine Finset.sum_eq_zero fun d hd => ?_
          obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
          by_cases h1 : genExpLen k β_K r A_step M_w K T (j - 1) < d
          · rw [sigExpAboveCoeff, htr_ab d h1, zero_mul]
          · push Not at h1
            have h2 : (2 ^ (2 * (m + 1))) ^ sqSmallR m < n / d := by
              by_contra hle; push Not at hle
              have : n ≤ genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m := by
                rw [← Nat.mul_div_cancel' hdvd]; exact Nat.mul_le_mul h1 hle
              omega
            rw [hQ_tr _ h2, mul_zero]
        have hdiag_eq1 := dirichletPolyDiag_dirichletConv hdj_B le_rfl
          (dirichletConv_smooth (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1)) (gen_sqHomCoeff_smooth _ _ _))
          (gen_blockHomCoeff_smooth _ _ _) htr_conv hB_trunc
        have hdiag_eq2 := dirichletPolyDiag_dirichletConv hdj_ab le_rfl
          (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1)) (gen_sqHomCoeff_smooth _ _ _) htr_ab hQ_tr
        have hdiag_eq1' : dirichletPolyDiag ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
              (dirichletConv (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
                (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j) =
            dirichletPolyDiag (genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
                (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) * dirichletPolyDiag X_B b_j := hdiag_eq1
        have hdiag_eq2' : dirichletPolyDiag (genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
                (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) =
            dirichletPolyDiag (genExpLen k β_K r A_step M_w K T (j - 1))
              (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m) *
            dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p)) := hdiag_eq2
        rw [hdiag_eq1', hdiag_eq2'] at hmv2
        have hdiag_E := sigExpAboveCoeff_diag_le (k' := k) (A_step := A_step) (M_w := M_w) (S_var' := S_var') (m := m) hβ hr1 hT hx0_4 (hSvar_all (j - 1) (by omega))
        have hsm_cond : (2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log x_p) * (10 + 2 * Z_lam lam) ≤ 1 := by
          have h1 := Real.log_le_log (by positivity) h2m1_le
          have h2 := Real.log_le_log (by linarith) (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le (j - 1)))
          exact (mul_le_mul_of_nonneg_right (div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by nlinarith only [hL2])))
            (by linarith) (Real.log_pos (by linarith)) h2) (by linarith [Z_lam_nonneg hlam])).trans hsmall_sp
        have hxp4 : 4 ≤ x_p := hx0_4.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le _))
        have hdiag_Q : dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p)) ≤
            ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m := by
          have h1 := dirichletPolyDiag_sqHom_le (fun _ hp => (Finset.mem_filter.mp hp).2) (sqSmallR m) _ (c_primeSq x_p δ_p) hXq
          have h2 := sigSqShell_small_diag_le (m := m) hT hlam hσ_pos.le (genBeta_pos hβ hr1 K (j - 1))
            (by dsimp only [x_p, genCutoff] at hxp4; linarith) hsm_cond
          have hfac : (Nat.factorial (sqSmallR m) : ℝ) ≤ (sqSmallR m : ℝ) ^ sqSmallR m := by exact_mod_cast Nat.factorial_le_pow (sqSmallR m)
          rw [mul_pow]
          exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) h2 _)
            (pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) _) (pow_nonneg (Nat.cast_nonneg _) _))
        have hdec := sqSmall_decay_le (k := 3 * k) (by positivity) hm_lo
        rw [show 8 * (3 * k) = 24 * k by ring] at hdec
        have hpow_rew : ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) =
            (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m := by
          rw [div_pow, ← pow_mul]
        have hmul_d : dirichletPolyDiag (genExpLen k β_K r A_step M_w K T (j - 1))
              (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m) *
              dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ sqSmallR m)
                (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p)) *
              dirichletPolyDiag X_B b_j ≤
            E_sig * ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m * dirichletPolyDiag X_B b_j :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hdiag_E hdiag_Q (dirichletPolyDiag_nonneg _ _) (Real.exp_pos _).le)
            (dirichletPolyDiag_nonneg X_B b_j)
        have hmv2' : ∫ u in Set.Icc (T - 1) (2 * T + 1),
              ‖dirichletPolyAt ((genExpLen k β_K r A_step M_w K T (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * X_B)
                (dirichletConv (dirichletConv (sigExpAboveCoeff k β_K r A_step M_w lam σ K T (j - 1) m)
                  (sqHomCoeff (sqShell x_p m) (sqSmallR m) (c_primeSq x_p δ_p))) b_j)
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
            C_mv * T * (E_sig * ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m * dirichletPolyDiag X_B b_j) :=
          hmv2.trans (mul_le_mul_of_nonneg_left hmul_d (by positivity))
        calc _ ≤ (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
                C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) *
              (C_mv * T * (E_sig * ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m * dirichletPolyDiag X_B b_j)) :=
              mul_le_mul_of_nonneg_left hmv2' (by positivity)
          _ = (Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
                ((((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m)) *
              (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) *
                (dirichletPolyDiag X_B b_j / (genA β_K r A_step M_w K j) ^ (2 * m_j))) *
              (C_mv * C_k * T * E_sig) := by rw [← hpow_rew]; ring
          _ ≤ (2 : ℝ) ^ (-(m : ℝ)) * Real.exp (-4 / genBeta β_K r K j) * (C_mv * C_k * T * E_sig) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hdec hdec_B
                (mul_nonneg (Real.exp_pos _).le (div_nonneg (dirichletPolyDiag_nonneg _ _) (pow_nonneg hAj_pos.le _)))
                (by positivity)) (by positivity)
          _ = _ := by ring
      have hm0_ge1 : 1 ≤ m₀ := by dsimp only [m₀]; unfold sqStart; omega
      calc _ ≤ (∑ m ∈ Finset.Icc m₀ (min m_sp m_max), (2 : ℝ) ^ (-(m : ℝ))) *
              (C_mv * C_k * T * E_sig * Real.exp (-4 / genBeta β_K r K j)) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (sum_two_pow_neg_Icc_le_one hm0_ge1) (by positivity)
        _ = _ := one_mul _
    have hR2_b3 : ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
          ∫ u in Set.Icc (T - 1) (2 * T + 1),
            (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
              Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (genSqLargeR k M_w ε T m)) *
              (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
                (dirichletConv (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T (j - 1)) b_j)
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
               ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m * X_B)
                (dirichletConv (sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p)) b_j)
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) ≤
        2 * C_mv * T * Real.exp (-4 / genBeta β_K r K j) := by
      have hlog_sig_le : Real.log (1 / σ) ≤ L_2 T + 1 := by
        have h1 : 1 / σ ≤ 2 * Real.log T := by rw [div_le_iff₀ hσ_pos]; linarith [(div_le_iff₀ (by positivity : 0 < 2 * Real.log T)).mp hσ_lo]
        calc Real.log (1 / σ) ≤ Real.log (2 * Real.log T) := Real.log_le_log (by positivity) h1
          _ = Real.log 2 + L_2 T := by rw [Real.log_mul two_ne_zero hlogT.ne']; rfl
          _ ≤ L_2 T + 1 := by linarith [Real.log_two_lt_d9]
      have hE2k_mv : ∫ u in Set.Icc (T - 1) (2 * T + 1),
            ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
              (dirichletConv (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T (j - 1)) b_j)
              (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
          C_mv * T * (Real.exp ((2 * k) ^ 2 * (Real.log (1 / σ) + S_var')) * dirichletPolyDiag X_B b_j) := by
        have hX1 : 1 ≤ genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B :=
          Nat.mul_pos (lt_of_lt_of_le (by norm_num) (two_le_genExpLen hβ hr1 hT hx0_4)) hXB_ge1
        have hX_le : ((genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B : ℕ) : ℝ) ≤ T := by
          rw [Nat.cast_mul]
          calc _ ≤ T ^ (ε / 4) * T ^ (1 - ε) := mul_le_mul hElen_2k hXB_le (Nat.cast_nonneg _) (Real.rpow_nonneg hTpos.le _)
            _ = T ^ (1 - 3 * ε / 4) := by rw [← Real.rpow_add hTpos]; congr 1; ring
            _ ≤ T := hT_rpow_le _ (by linarith)
        have hdiag_eq := dirichletPolyDiag_dirichletConv hdj1 le_rfl (multiExpCoeff_smooth _ _ _ _ (j - 1 + 1))
          (gen_blockHomCoeff_smooth _ _ _) (multiExpCoeff_trunc (2 * k) (R := genR (2 * k) β_K r A_step M_w K)
            (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR (2 * k) β_K r A_step M_w K i)
            (c_prime x_p δ_p) (genBlock_smooth_trunc hβ hr1 hT K hx0_4 _) (j - 1 + 1)) hB_trunc
        exact (hmv _ _ hX1 hX_le).trans (hdiag_eq ▸ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (sigExpCoeff_diag_le (k' := 2 * k) (A_step := A_step) (M_w := M_w) (S_var' := S_var') hβ hr1 hT hx0_4 (hSvar_all (j - 1) (by omega)))
            (dirichletPolyDiag_nonneg _ _)) (by positivity))
      have hxp4 : 4 ≤ x_p := hx0_4.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le _))
      have hterm : ∀ m ∈ Finset.Icc (m_sp + 1) m_max,
          ∫ u in Set.Icc (T - 1) (2 * T + 1),
            (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
              Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (genSqLargeR k M_w ε T m)) *
              (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
                (dirichletConv (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T (j - 1)) b_j)
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
               ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m * X_B)
                (dirichletConv (sqHomCoeff (sqShell x_p m) (genSqLargeR k M_w ε T m) (c_primeSq x_p δ_p)) b_j)
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) ≤
            ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_mv * T * Real.exp (-4 / genBeta β_K r K j)) := fun m hm => by
        obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
        set r_m := genSqLargeR k M_w ε T m
        rw [integral_const_mul]
        have hm_gt : (L_2 T) ^ 2 < ((2 ^ m : ℕ) : ℝ) := by
          have h1 : ⌊(L_2 T) ^ 2⌋₊ < 2 ^ m := (Nat.lt_pow_succ_log_self one_lt_two _).trans_le (Nat.pow_le_pow_right (by norm_num) hm_lo)
          have h2 : (L_2 T) ^ 2 < (⌊(L_2 T) ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h3 : (⌊(L_2 T) ^ 2⌋₊ : ℝ) + 1 ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        have hdj_QB : Disjoint (sqShell x_p m) (genBlock β_K r K T j) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          have h1 : p ≤ ⌊Real.sqrt x_p⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2.trans (min_le_right _ _)
          have h2 : ⌊x_p⌋₊ < p := by cases j with | zero => omega | succ j' => exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
          have h3 : ⌊Real.sqrt x_p⌋₊ ≤ ⌊x_p⌋₊ := Nat.floor_mono (by rw [Real.sqrt_le_left (by linarith)]; nlinarith)
          omega
        have hQ_mv : ∫ u in Set.Icc (T - 1) (2 * T + 1),
              ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m * X_B)
                (dirichletConv (sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p)) b_j)
                (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
            C_mv * T * (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m * dirichletPolyDiag X_B b_j) := by
          have hX1 : 1 ≤ (2 ^ (2 * (m + 1))) ^ r_m * X_B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num))) hXB_ge1
          have hX_le : (((2 ^ (2 * (m + 1))) ^ r_m * X_B : ℕ) : ℝ) ≤ T := by
            rw [Nat.cast_mul]
            calc _ ≤ T ^ (ε / 4) * T ^ (1 - ε) := mul_le_mul (genSqLargeLen_le hε0 hT m) hXB_le (Nat.cast_nonneg _) (Real.rpow_nonneg hTpos.le _)
              _ = T ^ (1 - 3 * ε / 4) := by rw [← Real.rpow_add hTpos]; congr 1; ring
              _ ≤ T := hT_rpow_le _ (by linarith)
          have hXq : ∀ q, isSmoothOn (sqShell x_p m) q → q.primeFactorsList.length ≤ r_m → q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r_m :=
            fun q hsm hlen => by
              have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
                (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
              calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r_m) ^ 2 := Nat.pow_le_pow_left hq 2
                _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
          have hQ_tr : ∀ n, (2 ^ (2 * (m + 1))) ^ r_m < n → sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p) n = 0 := fun n hgt => by
            unfold sqHomCoeff
            have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x_p m) q ∧ q.primeFactorsList.length = r_m := by
              rintro ⟨q, rfl, hsm, hlen⟩; have := hXq q hsm hlen.le; omega
            simp [hnot]
          have hdiag_eq := dirichletPolyDiag_dirichletConv hdj_QB le_rfl (gen_sqHomCoeff_smooth _ _ _) (gen_blockHomCoeff_smooth _ _ _) hQ_tr hB_trunc
          have hdiag_Q : dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ r_m) (sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p)) ≤
              ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m := by
            have h1 := dirichletPolyDiag_sqHom_le (fun _ hp => (Finset.mem_filter.mp hp).2) r_m _ (c_primeSq x_p δ_p) hXq
            have h2 := sigSqShell_large_diag_le (m := m) hT hlam hσ_pos.le (genBeta_pos hβ hr1 K (j - 1))
              (by dsimp only [x_p, genCutoff] at hxp4; linarith) hMw1 hMw
            have hfac : (Nat.factorial r_m : ℝ) ≤ (r_m : ℝ) ^ r_m := by exact_mod_cast Nat.factorial_le_pow r_m
            rw [mul_pow]
            exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) h2 _)
              (pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) _) (pow_nonneg (Nat.cast_nonneg _) _))
          exact (hmv _ _ hX1 hX_le).trans (hdiag_eq ▸ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiag_Q (dirichletPolyDiag_nonneg _ _)) (by positivity))
        have hCS := cont_cauchy_schwarz_Icc (by linarith : T - 1 ≤ 2 * T + 1)
          (continuous_norm_dirichletPolyAt (genExpLen (2 * k) β_K r A_step M_w K T (j - 1) * X_B)
            (dirichletConv (sigExpCoeff (2 * k) β_K r A_step M_w lam σ K T (j - 1)) b_j))
          (continuous_norm_dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m * X_B)
            (dirichletConv (sqHomCoeff (sqShell x_p m) r_m (c_primeSq x_p δ_p)) b_j))
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        have hdec := genSqLarge_decay_le hk hMw1 hε0 (genBeta_pos hβ hr1 K (j - 1))
          ((genBeta_le_top hβ hr1 K (j - 1)).trans hβ_hi) hT hm_gt hm_hi hL2_big hlogT_big
        have hden_pos : 0 < ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
        have hprod_sr : Real.sqrt (C_mv * T * (Real.exp ((2 * k) ^ 2 * (Real.log (1 / σ) + S_var')) * dirichletPolyDiag X_B b_j)) *
              Real.sqrt (C_mv * T * (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m * dirichletPolyDiag X_B b_j)) /
              ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m =
            (C_mv * T * dirichletPolyDiag X_B b_j) * Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var')) *
              Real.sqrt ((((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r_m) := by
          rw [Real.sqrt_mul (show 0 ≤ C_mv * T by positivity) (Real.exp _ * dirichletPolyDiag X_B b_j),
            Real.sqrt_mul (show 0 ≤ C_mv * T by positivity) ((((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) * dirichletPolyDiag X_B b_j),
            Real.sqrt_mul (Real.exp_pos _).le (dirichletPolyDiag X_B b_j),
            Real.sqrt_mul (show 0 ≤ ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m by positivity) (dirichletPolyDiag X_B b_j),
            show Real.sqrt (Real.exp ((2 * k) ^ 2 * (Real.log (1 / σ) + S_var'))) =
                Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var')) by rw [← Real.exp_half]; congr 1; ring,
            div_pow, ← pow_mul, mul_comm 2 r_m, pow_mul, Real.sqrt_div (by positivity), Real.sqrt_sq hden_pos.le]
          have hCT : Real.sqrt (C_mv * T) * Real.sqrt (C_mv * T) = C_mv * T := Real.mul_self_sqrt (by positivity)
          have hDB : Real.sqrt (dirichletPolyDiag X_B b_j) * Real.sqrt (dirichletPolyDiag X_B b_j) = dirichletPolyDiag X_B b_j :=
            Real.mul_self_sqrt (dirichletPolyDiag_nonneg _ _)
          calc _ = ((Real.sqrt (C_mv * T) * Real.sqrt (C_mv * T)) *
                (Real.sqrt (dirichletPolyDiag X_B b_j) * Real.sqrt (dirichletPolyDiag X_B b_j))) *
                Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var')) *
                (Real.sqrt (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m) := by ring
            _ = _ := by rw [hCT, hDB]
        have hkill : Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var')) *
              Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T) ≤ 1 := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
          have h2 : 2 * k ^ 2 * (Real.log (1 / σ) + S_var') ≤ 2 * k ^ 2 * (2 * L_2 T + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h3 : 2 * k ^ 2 * (2 * L_2 T + 1) ≤ 6 * k ^ 2 * M_w * L_2 T := by
            have hML : 2 * L_2 T + 1 ≤ 3 * M_w * L_2 T := by nlinarith only [hMw1, hL2]
            nlinarith only [hML, sq_nonneg k]
          nlinarith only [hk, hMw1, hL2, h2, h3, (by nlinarith only [hMw1, hL2] : 1 ≤ M_w * L_2 T), sq_nonneg k]
        calc _ ≤ (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
                Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m) *
                (Real.sqrt (C_mv * T * (Real.exp ((2 * k) ^ 2 * (Real.log (1 / σ) + S_var')) * dirichletPolyDiag X_B b_j)) *
                 Real.sqrt (C_mv * T * (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m * dirichletPolyDiag X_B b_j))) :=
              mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hE2k_mv) (Real.sqrt_le_sqrt hQ_mv)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity)
          _ = (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) * (dirichletPolyDiag X_B b_j / (genA β_K r A_step M_w K j) ^ (2 * m_j))) *
                (C_mv * T) * (Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var'))) *
                Real.sqrt ((((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r_m) := by
              rw [show Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j) *
                  Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m *
                  (Real.sqrt (C_mv * T * (Real.exp ((2 * k) ^ 2 * (Real.log (1 / σ) + S_var')) * dirichletPolyDiag X_B b_j)) *
                   Real.sqrt (C_mv * T * (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m * dirichletPolyDiag X_B b_j))) =
                (Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) / (genA β_K r A_step M_w K j) ^ (2 * m_j)) *
                  Real.exp (2 * k * M_w * L_2 T + 1) *
                  (Real.sqrt (C_mv * T * (Real.exp ((2 * k) ^ 2 * (Real.log (1 / σ) + S_var')) * dirichletPolyDiag X_B b_j)) *
                   Real.sqrt (C_mv * T * (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m * dirichletPolyDiag X_B b_j)) /
                   ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m) by ring, hprod_sr]; ring
          _ ≤ Real.exp (-4 / genBeta β_K r K j) * (C_mv * T) *
                (Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var'))) *
                (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdec_B (by positivity)) (by positivity))
                hdec (Real.sqrt_nonneg _) (by positivity)
          _ = (Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (Real.log (1 / σ) + S_var')) *
                Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)) *
                (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_mv * T * Real.exp (-4 / genBeta β_K r K j))) := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hkill (by positivity)
          _ = _ := one_mul _
      have hsum_coef : ∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) ≤ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have h1 := sum_two_pow_neg_Icc_le_one (a := m_sp + 1) (b := m_max) (by omega)
        have h2 : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (1 / (2 * Real.log T)) ≤ 1 := by
          have hc : (Finset.Icc (m_sp + 1) m_max).card ≤ m_max := by rw [Nat.card_Icc]; omega
          have hmax_le : (m_max : ℝ) ≤ 2 * Real.log T :=
            (sqMax_le_logT hT ((genBeta_le_top hβ hr1 K (j - 1)).trans hβ1)).trans (by linarith)
          calc _ ≤ (2 * Real.log T) * (1 / (2 * Real.log T)) := mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast hc) hmax_le) (by positivity)
            _ = 1 := by field_simp [hlogT.ne']
        linarith
      calc _ ≤ (∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T))) *
              (C_mv * T * Real.exp (-4 / genBeta β_K r K j)) := by rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
        _ ≤ 2 * (C_mv * T * Real.exp (-4 / genBeta β_K r K j)) := mul_le_mul_of_nonneg_right hsum_coef (by positivity)
        _ = _ := by ring
    have h1_le_CE : 1 ≤ C_k * E_sig := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_exp (mul_nonneg (sq_nonneg k) (add_nonneg (Real.log_nonneg ((one_le_div hσ_pos).mpr (by linarith))) hSvar0)))
    have hR2_b3' : 2 * C_mv * T * Real.exp (-4 / genBeta β_K r K j) ≤ 2 * C_mv * C_k * T * E_sig * Real.exp (-4 / genBeta β_K r K j) := by
      have h := mul_le_mul_of_nonneg_left h1_le_CE (by positivity : 0 ≤ 2 * C_mv * T * Real.exp (-4 / genBeta β_K r K j))
      linarith [show 2 * C_mv * T * Real.exp (-4 / genBeta β_K r K j) * (C_k * E_sig) = 2 * C_mv * C_k * T * E_sig * Real.exp (-4 / genBeta β_K r K j) by ring]
    calc Real.exp (2 * k * C_const) * (_ + _ + _) ≤ Real.exp (2 * k * C_const) * (4 * C_mv * C_k * T * E_sig * Real.exp (-4 / genBeta β_K r K j)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by ring
  have hsum_j : ∀ j ∈ Finset.Icc 1 K, ∫ u in Set.Icc (T - 1) (2 * T + 1),
        ∑ ℓ ∈ Finset.Icc j K, Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const)) *
          sigSqMajorantAt k β_K r A_step M_w lam σ ε K T (j - 1) (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
          (‖sigF β_K r lam σ K T ℓ j (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / genA β_K r A_step M_w K j) ^ (2 * genM β_K r ε K j) ≤
        (4 * C_mv * C_k * Real.exp (2 * k * C_const) * T * E_sig) * (((K - j + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K j)) := fun j hj => by
    rw [MeasureTheory.integral_finsetSum _ (hint_pair j hj)]
    calc _ ≤ ∑ _ℓ ∈ Finset.Icc j K, 4 * C_mv * C_k * Real.exp (2 * k * C_const) * T * E_sig * Real.exp (-4 / genBeta β_K r K j) := Finset.sum_le_sum (hterm_jℓ j hj)
      _ = ((Finset.Icc j K).card : ℝ) * (4 * C_mv * C_k * Real.exp (2 * k * C_const) * T * E_sig * Real.exp (-4 / genBeta β_K r K j)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [Nat.card_Icc]; have := (Finset.mem_Icc.mp hj).2; rw [show K + 1 - j = K - j + 1 by omega]; ring
  calc _ ≤ (4 * C_mv * C_k * Real.exp (2 * k * C_const) * T * E_sig) * ∑ j ∈ Finset.Icc 1 K, ((K - j + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K j) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hsum_j
    _ ≤ (4 * C_mv * C_k * Real.exp (2 * k * C_const) * T * E_sig) * 2 := mul_le_mul_of_nonneg_left (gen_region2_geom_sum_le hβ hr1 hr2 hβ_small K) (by positivity)
    _ = _ := by ring

end

/-- Concrete witness: `sig_eval_region2_le` is instantiated alongside `cont_dirichletPolyAt_l2_ext`. -/
example : ∃ C_mv : ℝ, 0 < C_mv := by
  have _ := @sig_eval_region2_le; obtain ⟨C_mv, hC, _⟩ := cont_dirichletPolyAt_l2_ext; exact ⟨C_mv, hC⟩

end BallotBessel.TopSliver
