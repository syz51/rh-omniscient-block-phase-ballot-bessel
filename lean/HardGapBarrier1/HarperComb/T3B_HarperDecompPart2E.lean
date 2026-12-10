/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart2D

/-!
# Track 3B — Harper Region 2 (`S_hol(j, ℓ)`) Bound (`T3B_HarperDecompPart2E`)

Proves the integral/sum bound for Region 2 (`S_hol(j, ℓ)`) of `harperMajorantTotal` under any
`HarperMeasureModel k C_sl T₀`:
1. `harperF_pow_eq_dirichletPolyAt`: exact `dirichletPolyAt` evaluation of `(harperF _ _ ℓ j s)^m`.
2. `harper_region2_term_bound`: single `(j, ℓ_bad)` term bound across all 3 prime-square branches
   (using Chebyshev decay at `c_mul = 1` for branches 1–2 and `c_mul = 2` + Cauchy-Schwarz for branch 3).
3. `harper_region2_bound`: double sum over `1 ≤ j ≤ ℓ_bad < I`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

lemma harperF_pow_eq_dirichletPolyAt {T₀ α : ℝ} {j ℓ_bad : ℕ}
    (hx2 : 2 ≤ harperCutoff T₀ j) (m : ℕ) (s : ℂ) :
    dirichletPolyAt (⌊harperCutoff T₀ j⌋₊ ^ m)
      (blockHomCoeff (harperBlock T₀ j) m (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)) s =
      (harperF T₀ α ℓ_bad j s) ^ m := by
  have h1 : 1 ≤ ⌊harperCutoff T₀ j⌋₊ := Nat.le_floor (by norm_num; linarith)
  refine (dirichletPolyAt_blockHom_eq (harperBlock_prime T₀ j) m (⌊harperCutoff T₀ j⌋₊ ^ m)
    (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α) s ?_).trans rfl
  intro n hsm hlen
  refine smooth_len_le_pow (fun p hp => ?_) h1 hsm hlen
  cases j with
  | zero => exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  | succ j' => exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2

private lemma harper_region2_branch3_E2kF {k C_sl C_maj T₀ α : ℝ} (hk : 0 < k) (hCsl : 1 ≤ C_sl)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (M : HarperMeasureModel k C_sl T₀) {j ℓ_bad : ℕ}
    (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ_bad) (hℓ_bad : ℓ_bad < harperI (harperBetaMax k C_sl) T₀) :
    Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * harperM T₀ j) *
      Real.sqrt (M.eval_unw (fun t : ℝ =>
        ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ (j - 1) * ⌊harperCutoff T₀ j⌋₊ ^ (2 * harperM T₀ j))
          (dirichletConv (harperExpCoeff (2 * k) T₀ α (j - 1))
            (blockHomCoeff (harperBlock T₀ j) (2 * harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) ≤
      Real.sqrt (M.C_mom * M.W) * Real.exp (180 * k ^ 2) * (Real.log T₀) ^ (2 * k ^ 2) *
        Real.exp (-5 / harperBeta T₀ j) := by
  have hT := hL.hT_ee1
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hT.le
  have hlogT_ge1 : 1 ≤ Real.log T₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans (Real.exp_le_exp.mpr (by norm_num)) hT_e2)
  have hj_lt : j < harperI (harperBetaMax k C_sl) T₀ := lt_of_le_of_lt hjℓ hℓ_bad
  have hjm1_lt : j - 1 < harperI (harperBetaMax k C_sl) T₀ := lt_of_le_of_lt (Nat.sub_le j 1) hj_lt
  have hA_pos : 0 < harperA T₀ j := Real.rpow_pos_of_pos (harperBeta_pos hT j) _
  let mj := harperM T₀ j
  let X₁ := harperExpTotalLen (2 * k) T₀ (j - 1)
  let X₂ := ⌊harperCutoff T₀ j⌋₊ ^ (2 * mj)
  let a12 := dirichletConv (harperExpCoeff (2 * k) T₀ α (j - 1))
    (blockHomCoeff (harperBlock T₀ j) (2 * mj) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α))
  have hX12 : 2 ≤ X₁ * X₂ := nat_mul_ge2 (harperExpTotalLen_ge2 hL (2 * k) (j - 1))
    (Nat.one_le_pow _ _ (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 j])))
  have hlen12 : ((X₁ * X₂ : ℕ) : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) := by
    rw [Nat.cast_mul]
    calc (X₁ : ℝ) * (X₂ : ℝ)
        ≤ T₀ ^ (1 / 100 : ℝ) * T₀ ^ (1 / 20 : ℝ) :=
          mul_le_mul (harper_multiExpLen_2k_le hk hL hjm1_lt) (harper_homLen_le hT j)
            (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
      _ = T₀ ^ ((1 / 100 : ℝ) + 1 / 20) := (Real.rpow_add hT_pos _ _).symm
      _ ≤ T₀ ^ (3 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hjm1_add : j - 1 + 1 = j := by omega
  have hdj : Disjoint ((Finset.range (j - 1 + 1)).biUnion (harperBlock T₀)) (harperBlock T₀ j) := by
    rw [hjm1_add]; exact harper_prev_disjoint_block hL hj1
  have hsm1 : ∀ n, ¬isSmoothOn ((Finset.range (j - 1 + 1)).biUnion (harperBlock T₀)) n →
      harperExpCoeff (2 * k) T₀ α (j - 1) n = 0 :=
    multiExpCoeff_smooth (harperBlock T₀) (2 * k) (harperR (2 * k) T₀)
      (ccPrimeCoeff (harperCutoff T₀ (j - 1)) α) (j - 1 + 1)
  have hsm2 := blockHomCoeff_smooth (harperBlock T₀ j) (2 * mj) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)
  have hsmT : ∀ n, (∃ p, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) → a12 n = 0 := by
    rintro n ⟨p, hp, hpn, hpT⟩
    refine dirichletConv_smooth hsm1 hsm2 n fun hsm => ?_
    have hp_u := hsm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := hsm.1; omega⟩)
    have hp_in : p ∈ (Finset.range (j + 1)).biUnion (harperBlock T₀) := by
      rcases Finset.mem_union.mp hp_u with h1 | h2
      · obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp h1
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), hpi⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), h2⟩
    rw [harperBlock_biUnion_eq hT j] at hp_in
    have hple : (p : ℝ) ≤ harperCutoff T₀ j :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_in).1).2 : (p : ℝ) ≤ _).trans
        (Nat.floor_le (by linarith [hL.hcutoff_ge2 j]))
    linarith [hL.hcutoff_le_T hk hj_lt]
  have hrec := dirichletConv_prime_pow_rec hdj (by positivity : 0 ≤ 2 * k) hsm1 hsm2
    (harper_subblock_multiExp_rec hL hα0 (by positivity) le_rfl (j - 1) fun _ => Subset.rfl)
    (fun p r n hp hr hn han => by rw [blockHomCoeff_prime_pow_zero p r n hp hr hn han, norm_zero]; positivity)
  have hpoly := M.eval_unw_poly (X₁ * X₂) a12 hX12 hlen12 hsmT hrec
  have htr1 : ∀ n, X₁ < n → harperExpCoeff (2 * k) T₀ α (j - 1) n = 0 :=
    harper_subblock_multiExp_trunc hL (2 * k) α (j - 1) fun _ => Subset.rfl
  have htr2 := harper_badBlock_trunc j (hL.hcutoff_ge2 j) (2 * mj) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)
  have hdiag_eq := dirichletPolyDiag_dirichletConv hdj (le_rfl : X₁ * X₂ ≤ X₁ * X₂) hsm1 hsm2 htr1 htr2
  have hd1 : dirichletPolyDiag X₁ (harperExpCoeff (2 * k) T₀ α (j - 1)) ≤
      Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2) := by
    have h1 := harper_subblock_multiExp_diag_le hk hL hα0 hα_half hjm1_lt (k' := 2 * k) fun _ => Subset.rfl
    have hls_pos : 0 < logScale T₀ α := lt_of_lt_of_le (by norm_num) (logScale_ge_two hT_e2 hα_half)
    refine h1.trans ?_
    rw [show (2 * k) ^ 2 * (Real.log (logScale T₀ α) + 90) = 360 * k ^ 2 + Real.log (logScale T₀ α) * (4 * k ^ 2) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos hls_pos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hls_pos.le logScale_le_log (by positivity)) (Real.exp_pos _).le
  have hd2 := badBlock_diag_hom_le hL hα0 hj1 hjℓ (2 * mj)
  have hCM := M.hC_mom_pos; have hW := M.hW_pos
  have hW_le : M.C_mom * M.W_unw ≤ M.C_mom * M.W := mul_le_mul_of_nonneg_left M.hW_le M.hC_mom_pos.le
  have hcheb2 : Real.exp (80 * k * C_sl / harperBeta T₀ j) *
      ((Nat.factorial (2 * mj) : ℝ) * (10 : ℝ) ^ (2 * mj) / (harperA T₀ j) ^ (4 * mj)) ≤
      Real.exp (-10 / harperBeta T₀ j) := by
    have hfac : (Nat.factorial (2 * mj) : ℝ) ≤ ((2 * mj : ℕ) : ℝ) ^ (2 * mj) := by
      exact_mod_cast Nat.factorial_le_pow (2 * mj)
    have hd := harper_chebyshev_decay_le hk hCsl hT hL.hbm_ll hj_lt (c_mul := 2) (by norm_num) le_rfl
    have hrew80 : 40 * ((2 : ℕ) : ℝ) * k * C_sl / harperBeta T₀ j = 80 * k * C_sl / harperBeta T₀ j := by
      push_cast; ring
    rw [hrew80] at hd
    have hrew_p : (((2 * mj : ℕ) : ℝ) ^ (2 * mj) * (10 : ℝ) ^ (2 * mj) / (harperA T₀ j) ^ (4 * mj)) =
        (((2 * mj : ℕ) : ℝ) * 10 / (harperA T₀ j) ^ 2) ^ (2 * mj) := by
      rw [← mul_pow, show 4 * mj = 2 * (2 * mj) by ring, pow_mul (harperA T₀ j) 2 (2 * mj), ← div_pow]
    calc Real.exp (80 * k * C_sl / harperBeta T₀ j) *
          ((Nat.factorial (2 * mj) : ℝ) * (10 : ℝ) ^ (2 * mj) / (harperA T₀ j) ^ (4 * mj))
        ≤ Real.exp (80 * k * C_sl / harperBeta T₀ j) *
            (((2 * mj : ℕ) : ℝ) ^ (2 * mj) * (10 : ℝ) ^ (2 * mj) / (harperA T₀ j) ^ (4 * mj)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity))
            (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (80 * k * C_sl / harperBeta T₀ j) *
            (((2 * mj : ℕ) : ℝ) * 10 / (harperA T₀ j) ^ 2) ^ (2 * mj) := by rw [hrew_p]
      _ ≤ Real.exp (-10 / harperBeta T₀ j) := hd
  have hsq_in : (Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj)) ^ 2 *
      M.eval_unw (fun t : ℝ => ‖dirichletPolyAt (X₁ * X₂) a12 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      (M.C_mom * M.W) * (Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2)) *
        Real.exp (-10 / harperBeta T₀ j) := by
    have hpow_sq : (Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj)) ^ 2 =
        Real.exp (80 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (4 * mj) := by
      rw [div_pow, ← Real.exp_nat_mul, ← pow_mul]; congr 1
      · congr 1; push_cast; ring
      · congr 1; ring
    rw [hpow_sq]
    have hlogT_pos : 0 < Real.log T₀ := by linarith
    calc _ ≤ (Real.exp (80 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (4 * mj)) *
          (M.C_mom * M.W * (dirichletPolyDiag X₁ _ * dirichletPolyDiag X₂ _)) := by
            refine mul_le_mul_of_nonneg_left (hpoly.trans ?_) (by positivity)
            rw [hdiag_eq]
            exact mul_le_mul_of_nonneg_right hW_le (mul_nonneg (dirichletPolyDiag_nonneg _ _) (dirichletPolyDiag_nonneg _ _))
      _ ≤ (Real.exp (80 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (4 * mj)) *
          (M.C_mom * M.W * ((Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2)) *
            ((Nat.factorial (2 * mj) : ℝ) * (10 : ℝ) ^ (2 * mj)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul hd1 hd2 (dirichletPolyDiag_nonneg _ _) (by positivity)) (by positivity)) (by positivity)
      _ = (M.C_mom * M.W) * (Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2)) *
          (Real.exp (80 * k * C_sl / harperBeta T₀ j) *
            ((Nat.factorial (2 * mj) : ℝ) * (10 : ℝ) ^ (2 * mj) / (harperA T₀ j) ^ (4 * mj))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcheb2 (by positivity)
  have hfactor_pos : 0 ≤ Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj) := by positivity
  calc Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj) * Real.sqrt (M.eval_unw _)
      = Real.sqrt ((Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj)) ^ 2 *
          M.eval_unw _) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfactor_pos]
    _ ≤ Real.sqrt ((M.C_mom * M.W) * (Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2)) *
          Real.exp (-10 / harperBeta T₀ j)) := Real.sqrt_le_sqrt hsq_in
    _ = Real.sqrt (M.C_mom * M.W) * Real.exp (180 * k ^ 2) * (Real.log T₀) ^ (2 * k ^ 2) *
          Real.exp (-5 / harperBeta T₀ j) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.exp_pos _).le,
          Real.sqrt_eq_rpow (Real.exp (360 * k ^ 2)), ← Real.exp_mul,
          Real.sqrt_eq_rpow ((Real.log T₀) ^ (4 * k ^ 2)), ← Real.rpow_mul (by linarith),
          Real.sqrt_eq_rpow (Real.exp (-10 / harperBeta T₀ j)), ← Real.exp_mul]
        have h180 : 360 * k ^ 2 * (1 / 2 : ℝ) = 180 * k ^ 2 := by ring
        have h2k2 : 4 * k ^ 2 * (1 / 2 : ℝ) = 2 * k ^ 2 := by ring
        have h5 : -10 / harperBeta T₀ j * (1 / 2 : ℝ) = -5 / harperBeta T₀ j := by ring
        rw [h180, h2k2, h5]; ring

private lemma harper_region2_term_bound {k C_sl C_maj T₀ α : ℝ} (hk : 0 < k) (hCsl : 1 ≤ C_sl)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (M : HarperMeasureModel k C_sl T₀) {j ℓ_bad : ℕ}
    (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ_bad) (hℓ_bad : ℓ_bad < harperI (harperBetaMax k C_sl) T₀) :
    M.eval (fun t : ℝ =>
      Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
        (‖harperF T₀ α ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
          (harperA T₀ j) ^ (2 * harperM T₀ j)) *
        harperSqMajorantAt k T₀ α (j - 1) t) ≤
      Real.exp (2 * k * (6 + C_maj)) *
        (2 * Real.exp (2 * k * ((sqStart k : ℝ) + 80) + 2 + 90 * k ^ 2) +
         Real.exp (180 * k ^ 2 + 120 * k + 1)) *
        M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) * Real.exp (-5 / harperBeta T₀ j) := by
  have hT := hL.hT_ee1
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hT.le
  have hlogT_ge1 : 1 ≤ Real.log T₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans (Real.exp_le_exp.mpr (by norm_num)) hT_e2)
  have hj_lt : j < harperI (harperBetaMax k C_sl) T₀ := lt_of_le_of_lt hjℓ hℓ_bad
  have hjm1_lt : j - 1 < harperI (harperBetaMax k C_sl) T₀ := lt_of_le_of_lt (Nat.sub_le j 1) hj_lt
  have hA_pos : 0 < harperA T₀ j := Real.rpow_pos_of_pos (harperBeta_pos hT j) _
  have hβ_inv := harperBeta_sub_one_inv hT hj1
  have hexp_split : Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) =
      Real.exp (2 * k * (6 + C_maj)) * Real.exp (40 * k * C_sl / harperBeta T₀ j) := by
    rw [← Real.exp_add]; congr 1
    have h1 : C_sl / harperBeta T₀ (j - 1) = 20 * C_sl / harperBeta T₀ j := by
      calc C_sl / harperBeta T₀ (j - 1) = C_sl * (1 / harperBeta T₀ (j - 1)) := by ring
        _ = C_sl * (20 / harperBeta T₀ j) := by rw [hβ_inv]
        _ = 20 * C_sl / harperBeta T₀ j := by ring
    rw [h1]; ring
  set x := harperCutoff T₀ (j - 1)
  set m₀ := sqStart k
  set m_sp := sqSplitIdx T₀
  set m_max := sqMax x
  set C_sm := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
  set mj := harperM T₀ j
  set E_pref := Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1)))
  have hCM := M.hC_mom_pos; have hW := M.hW_pos
  have hcheb1 : Real.exp (40 * k * C_sl / harperBeta T₀ j) *
      ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj / (harperA T₀ j) ^ (2 * mj)) ≤
      Real.exp (-5 / harperBeta T₀ j) := by
    have hfac : (Nat.factorial mj : ℝ) ≤ (mj : ℝ) ^ mj := by exact_mod_cast Nat.factorial_le_pow mj
    have hd := harper_chebyshev_decay_le hk hCsl hT hL.hbm_ll hj_lt (c_mul := 1) le_rfl (by norm_num)
    simp only [Nat.cast_one, mul_one, one_mul] at hd
    have hrew : ((mj : ℝ) ^ mj * (10 : ℝ) ^ mj / (harperA T₀ j) ^ (2 * mj)) =
        ((mj : ℝ) * 10 / (harperA T₀ j) ^ 2) ^ mj := by rw [← mul_pow, pow_mul, ← div_pow]
    have h10_5 : Real.exp (-10 / harperBeta T₀ j) ≤ Real.exp (-5 / harperBeta T₀ j) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (harperBeta_pos hT j).le)
    calc Real.exp (40 * k * C_sl / harperBeta T₀ j) * ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj / (harperA T₀ j) ^ (2 * mj))
        ≤ Real.exp (40 * k * C_sl / harperBeta T₀ j) * ((mj : ℝ) ^ mj * (10 : ℝ) ^ mj / (harperA T₀ j) ^ (2 * mj)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity))
            (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (40 * k * C_sl / harperBeta T₀ j) * ((mj : ℝ) * 10 / (harperA T₀ j) ^ 2) ^ mj := by rw [hrew]
      _ ≤ Real.exp (-10 / harperBeta T₀ j) := hd
      _ ≤ Real.exp (-5 / harperBeta T₀ j) := h10_5
  let Fw : ℝ → ℝ := fun t => E_pref *
    (‖harperF T₀ α ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * mj) / (harperA T₀ j) ^ (2 * mj))
  have hcont_Fw : Continuous Fw :=
    continuous_const.mul (((continuous_harperF_norm T₀ α ℓ_bad j).pow _).div_const _)
  let g1 : ℝ → ℝ := fun t => Fw t * (C_sm * ‖dirichletPolyAt (harperExpTotalLen k T₀ (j - 1))
    (harperExpCoeff k T₀ α (j - 1)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
  let g2 : ℝ → ℝ := fun t => ∑ m ∈ Finset.Icc m₀ (min m_sp m_max), Fw t *
    (C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
      ‖dirichletPolyAt (harperExpTotalLen k T₀ (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        (dirichletConv (harperExpAboveCoeff k T₀ α (j - 1) m)
          (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α)))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m))
  let g3 : ℝ → ℝ := fun t => ∑ m ∈ Finset.Icc (m_sp + 1) m_max, Fw t *
    (Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
      ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ (j - 1)) (harperExpCoeff (2 * k) T₀ α (j - 1))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
      ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
        (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m)
  have hcont_g1 : Continuous g1 := hcont_Fw.mul (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _))
  have hcont_g2 : Continuous g2 := continuous_finset_sum_real _ _ fun _ _ =>
    hcont_Fw.mul ((continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _)
  have hcont_g3 : Continuous g3 := continuous_finset_sum_real _ _ fun _ _ =>
    hcont_Fw.mul (((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul
      (continuous_norm_dirichletPolyAt _ _)).div_const _)
  have hfun_eq : (fun t : ℝ => Fw t * harperSqMajorantAt k T₀ α (j - 1) t) = (fun t => g1 t + g2 t + g3 t) := by
    ext t; unfold harperSqMajorantAt; dsimp only [g1, g2, g3]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hsplit : M.eval (fun t : ℝ => Fw t * harperSqMajorantAt k T₀ α (j - 1) t) ≤
      M.eval g1 + M.eval g2 + M.eval g3 := by
    rw [hfun_eq]
    exact M.eval_add3 hcont_g1 hcont_g2 hcont_g3
  -- Branch 1: `g1`
  have hb1 : M.eval g1 ≤ Real.exp (2 * k * (6 + C_maj)) *
      Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) *
      Real.exp (-5 / harperBeta T₀ j) := by
    have hg1_eq : g1 = (fun t : ℝ => (E_pref * C_sm / (harperA T₀ j) ^ (2 * mj)) *
        ‖dirichletPolyAt (harperExpTotalLen k T₀ (j - 1) * ⌊harperCutoff T₀ j⌋₊ ^ mj)
          (dirichletConv (harperExpCoeff k T₀ α (j - 1))
            (blockHomCoeff (harperBlock T₀ j) mj (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
      ext t; dsimp only [g1, Fw]
      have htr1 : ∀ n, harperExpTotalLen k T₀ (j - 1) < n → harperExpCoeff k T₀ α (j - 1) n = 0 :=
        harper_subblock_multiExp_trunc hL k α (j - 1) fun _ => Subset.rfl
      rw [dirichletPolyAt_dirichletConv le_rfl htr1 (harper_badBlock_trunc j (hL.hcutoff_ge2 j) mj _),
        harperF_pow_eq_dirichletPolyAt (hL.hcutoff_ge2 j) mj, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm mj 2]
      ring
    rw [hg1_eq]
    calc M.eval _ ≤ (E_pref * C_sm / (harperA T₀ j) ^ (2 * mj)) * M.eval _ :=
          M.eval_smul _ _ (by positivity) (continuous_norm_sq_dirichletPolyAt _ _)
      _ ≤ (E_pref * C_sm / (harperA T₀ j) ^ (2 * mj)) *
            (M.C_mom * M.W * Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
              ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj)) :=
          mul_le_mul_of_nonneg_left (M.eval_exp_bad_poly α hα0 hα_half j ℓ_bad hj1 hjℓ hℓ_bad) (by positivity)
      _ = (Real.exp (2 * k * (6 + C_maj)) * Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) *
            M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2)) *
            (Real.exp (40 * k * C_sl / harperBeta T₀ j) *
              ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj / (harperA T₀ j) ^ (2 * mj))) := by
          rw [exp_k2_logScale hT_e2 hα_half, hexp_split]; dsimp only [C_sm]
          rw [Real.exp_add (2 * k * ((m₀ : ℝ) + 80) + 2) (90 * k ^ 2)]; ring
      _ ≤ _ := by
          have hls_nn : 0 ≤ (logScale T₀ α) ^ (k ^ 2) := by linarith [one_le_logScale_rpow (k := k) hT_e2 hα_half]
          exact mul_le_mul_of_nonneg_left hcheb1 (by positivity)
  -- Branch 2: `g2`
  have hb2 : M.eval g2 ≤ Real.exp (2 * k * (6 + C_maj)) *
      Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) *
      Real.exp (-5 / harperBeta T₀ j) := by
    refine (M.eval_finset_sum _ _ fun _ _ =>
      hcont_Fw.mul ((continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _)).trans ?_
    have hterm : ∀ m ∈ Finset.Icc m₀ (min m_sp m_max),
        M.eval (fun t : ℝ => Fw t * (C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
          ‖dirichletPolyAt (harperExpTotalLen k T₀ (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (harperExpAboveCoeff k T₀ α (j - 1) m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α)))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m))) ≤
        (Real.exp (2 * k * (6 + C_maj)) * Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) *
          M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) * Real.exp (-5 / harperBeta T₀ j)) * (2 : ℝ) ^ (-(m : ℝ)) := by
      intro m hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
      set c_m : ℝ := E_pref * C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) /
        ((harperA T₀ j) ^ (2 * mj) * ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m))
      have hrew : (fun t : ℝ => Fw t * (C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
          ‖dirichletPolyAt (harperExpTotalLen k T₀ (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (harperExpAboveCoeff k T₀ α (j - 1) m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α)))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m))) =
          (fun t : ℝ => c_m * ‖dirichletPolyAt
            ((harperExpTotalLen k T₀ (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m) * ⌊harperCutoff T₀ j⌋₊ ^ mj)
            (dirichletConv (dirichletConv (harperExpAboveCoeff k T₀ α (j - 1) m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α)))
              (blockHomCoeff (harperBlock T₀ j) mj (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
        ext t; dsimp only [Fw, c_m]
        have htr1 : ∀ n, harperExpTotalLen k T₀ (j - 1) < n → harperExpAboveCoeff k T₀ α (j - 1) m n = 0 :=
          harper_subblock_multiExp_trunc hL k α (j - 1) (B := harperBlockAbove T₀ (2 ^ (m + 1))) fun _ => Finset.filter_subset _ _
        have htr12 := dirichletConv_trunc htr1 (harper_sqShell_trunc x m (sqSmallR m) (ccPrimeSqCoeff x α))
        rw [dirichletPolyAt_dirichletConv le_rfl htr12 (harper_badBlock_trunc j (hL.hcutoff_ge2 j) mj _),
          harperF_pow_eq_dirichletPolyAt (hL.hcutoff_ge2 j) mj, norm_mul, norm_pow, mul_pow,
          ← pow_mul (‖harperF T₀ α ℓ_bad j _‖) mj 2, mul_comm mj 2]
        ring
      rw [hrew]
      have hfac_sq : (Nat.factorial (sqSmallR m) : ℝ) ≤ (sqSmallR m : ℝ) ^ sqSmallR m := by
        exact_mod_cast Nat.factorial_le_pow (sqSmallR m)
      have hdec_sq := sqSmall_decay_le hk hm_lo
      have hpow_eq : ((sqSmallR m : ℝ) ^ sqSmallR m * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m) /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) =
          (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m := by
        rw [← mul_pow, pow_mul, ← div_pow]
      calc M.eval _ ≤ c_m * M.eval _ := M.eval_smul _ _ (by positivity) (continuous_norm_sq_dirichletPolyAt _ _)
        _ ≤ c_m * (M.C_mom * M.W * Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
              ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m) *
              ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj)) :=
            mul_le_mul_of_nonneg_left (M.eval_exp_bad_sq_poly α hα0 hα_half j ℓ_bad hj1 hjℓ hℓ_bad m hm_lo hm_hi)
              (by positivity)
        _ ≤ c_m * (M.C_mom * M.W * Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
              ((sqSmallR m : ℝ) ^ sqSmallR m * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m) *
              ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac_sq (by positivity)) (by positivity))
              (by positivity)) (by positivity)
        _ = (Real.exp (2 * k * (6 + C_maj)) * Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) *
              M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2)) *
              (Real.exp (40 * k * C_sl / harperBeta T₀ j) *
                ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj / (harperA T₀ j) ^ (2 * mj))) *
              (Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
                (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m) := by
            rw [← hpow_eq, exp_k2_logScale hT_e2 hα_half]; dsimp only [c_m, C_sm]
            rw [hexp_split, Real.exp_add (2 * k * ((m₀ : ℝ) + 80) + 2) (90 * k ^ 2)]; ring
        _ ≤ (Real.exp (2 * k * (6 + C_maj)) * Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) *
              M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2)) *
              Real.exp (-5 / harperBeta T₀ j) * (2 : ℝ) ^ (-(m : ℝ)) := by
            have hls_nn : 0 ≤ (logScale T₀ α) ^ (k ^ 2) := by linarith [one_le_logScale_rpow (k := k) hT_e2 hα_half]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hcheb1 (by positivity)) hdec_sq (by positivity) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsum1 : ∑ m ∈ Finset.Icc m₀ (min m_sp m_max), (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 :=
      sum_two_rpow_neg_Icc_le_one (a := m₀) (b := min m_sp m_max) (le_trans (by norm_num) (le_max_left 8 _))
    have hcoeff_nn : 0 ≤ Real.exp (2 * k * (6 + C_maj)) * Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) *
        M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) * Real.exp (-5 / harperBeta T₀ j) := by
      have := one_le_logScale_rpow (k := k) hT_e2 hα_half; positivity
    nlinarith
  -- Branch 3: `g3`
  have hb3 : M.eval g3 ≤ Real.exp (2 * k * (6 + C_maj)) *
      Real.exp (180 * k ^ 2 + 120 * k + 1) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) *
      Real.exp (-5 / harperBeta T₀ j) := by
    refine (M.eval_finset_sum _ _ fun _ _ =>
      hcont_Fw.mul (((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul
        (continuous_norm_dirichletPolyAt _ _)).div_const _)).trans ?_
    let X₁ := harperExpTotalLen (2 * k) T₀ (j - 1)
    let X₂ := ⌊harperCutoff T₀ j⌋₊ ^ (2 * mj)
    let a12 := dirichletConv (harperExpCoeff (2 * k) T₀ α (j - 1))
      (blockHomCoeff (harperBlock T₀ j) (2 * mj) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α))
    have hE2kF := harper_region2_branch3_E2kF hk hCsl hL hα0 hα_half M hj1 hjℓ hℓ_bad
    have hterm : ∀ m ∈ Finset.Icc (m_sp + 1) m_max,
        M.eval (fun t : ℝ => Fw t * (Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
          ‖dirichletPolyAt X₁ (harperExpCoeff (2 * k) T₀ α (j - 1)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m)) ≤
        Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
          M.C_mom * M.W * Real.exp (-5 / harperBeta T₀ j) * (Real.log T₀) ^ (-1 : ℝ) := by
      intro m hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
      set c_m : ℝ := E_pref * Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) /
        ((harperA T₀ j) ^ (2 * mj) * ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m)
      have hrew : (fun t : ℝ => Fw t * (Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
          ‖dirichletPolyAt X₁ (harperExpCoeff (2 * k) T₀ α (j - 1)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m)) =
          (fun t : ℝ => c_m * (‖dirichletPolyAt (X₁ * X₂) a12 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
              (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)) := by
        ext t; dsimp only [Fw, c_m, a12, X₁, X₂]
        have htr1 : ∀ n, harperExpTotalLen (2 * k) T₀ (j - 1) < n → harperExpCoeff (2 * k) T₀ α (j - 1) n = 0 :=
          harper_subblock_multiExp_trunc hL (2 * k) α (j - 1) fun _ => Subset.rfl
        rw [dirichletPolyAt_dirichletConv le_rfl htr1 (harper_badBlock_trunc j (hL.hcutoff_ge2 j) (2 * mj) _),
          harperF_pow_eq_dirichletPolyAt (hL.hcutoff_ge2 j) (2 * mj), norm_mul, norm_pow]
        ring
      rw [hrew]
      have hcont_fg : Continuous (fun t : ℝ =>
          ‖dirichletPolyAt (X₁ * X₂) a12 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) :=
        (continuous_norm_dirichletPolyAt (X₁ * X₂) a12).mul
          (continuous_norm_dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α)))
      have hsmul := M.eval_smul c_m _ (by positivity) hcont_fg
      have hlog_unw := M.eval_le_log_unw _ hcont_fg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hcs := M.eval_unw_cs
        (fun t : ℝ => ‖dirichletPolyAt (X₁ * X₂) a12 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        (fun t : ℝ => ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
          (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        (continuous_norm_dirichletPolyAt _ _) (continuous_norm_dirichletPolyAt _ _)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hsq_dec := harper_sqLarge_sqrt_decay hk hL hα0 M hjm1_lt (by omega) hm_hi
      have hlog_pow : Real.log T₀ * (Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) *
          (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))) ≤ (Real.log T₀) ^ (-1 : ℝ) := by
        have hpos : 0 < Real.log T₀ := by linarith
        calc Real.log T₀ * (Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) *
              (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10)))
            = (Real.log T₀) ^ (1 : ℝ) * (Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) *
              (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))) := by rw [Real.rpow_one]
          _ = (Real.log T₀) ^ (1 + 2 * k + 2 * k ^ 2 + -(50 * (k ^ 2 + k + 10))) := by
              rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
          _ ≤ (Real.log T₀) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogT_ge1 (by nlinarith [sq_nonneg k])
      set S₁ : ℝ := Real.sqrt (M.eval_unw (fun t : ℝ =>
        ‖dirichletPolyAt (X₁ * X₂) a12 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2))
      set S₂ : ℝ := Real.sqrt (M.eval_unw (fun t : ℝ =>
        ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
          (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2))
      calc M.eval _ ≤ c_m * (Real.log T₀ * (S₁ * S₂)) :=
            hsmul.trans (mul_le_mul_of_nonneg_left (hlog_unw.trans (mul_le_mul_of_nonneg_left hcs (by linarith))) (by positivity))
        _ = Real.exp (2 * k * (6 + C_maj)) * Real.exp (120 * k + 1) * Real.log T₀ * (Real.log T₀) ^ (2 * k) *
              (Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj) * S₁) *
              (S₂ / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m) := by
            dsimp only [c_m]; rw [hexp_split]; ring
        _ ≤ Real.exp (2 * k * (6 + C_maj)) * Real.exp (120 * k + 1) * Real.log T₀ * (Real.log T₀) ^ (2 * k) *
              (Real.sqrt (M.C_mom * M.W) * Real.exp (180 * k ^ 2) * (Real.log T₀) ^ (2 * k ^ 2) *
                Real.exp (-5 / harperBeta T₀ j)) *
              (Real.sqrt (M.C_mom * M.W) * (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE2kF (by positivity)) hsq_dec (by positivity) (by positivity)
        _ = Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
              (Real.sqrt (M.C_mom * M.W) * Real.sqrt (M.C_mom * M.W)) * Real.exp (-5 / harperBeta T₀ j) *
              (Real.log T₀ * (Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) *
                (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10)))) := by
            rw [show 180 * k ^ 2 + 120 * k + 1 = (120 * k + 1) + 180 * k ^ 2 by ring,
              Real.exp_add (120 * k + 1) (180 * k ^ 2)]; ring
        _ = Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
              (M.C_mom * M.W) * Real.exp (-5 / harperBeta T₀ j) *
              (Real.log T₀ * (Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) *
                (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10)))) := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ ≤ Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
              (M.C_mom * M.W) * Real.exp (-5 / harperBeta T₀ j) * (Real.log T₀) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_pow (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := sqMax_card_le_log hk hL hjm1_lt (m_sp + 1)
    have hprod1 : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀) ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one]
      calc ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀)⁻¹
          ≤ Real.log T₀ * (Real.log T₀)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 1 := mul_inv_cancel₀ (by linarith)
    calc ((Finset.Icc (m_sp + 1) m_max).card : ℝ) *
          (Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
            M.C_mom * M.W * Real.exp (-5 / harperBeta T₀ j) * (Real.log T₀) ^ (-1 : ℝ))
        = Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
            M.C_mom * M.W * Real.exp (-5 / harperBeta T₀ j) *
            (((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀) ^ (-1 : ℝ)) := by ring
      _ ≤ Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
            M.C_mom * M.W * Real.exp (-5 / harperBeta T₀ j) * 1 :=
          mul_le_mul_of_nonneg_left hprod1 (by positivity)
      _ ≤ Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
            M.C_mom * M.W * Real.exp (-5 / harperBeta T₀ j) * (logScale T₀ α) ^ (k ^ 2) :=
          mul_le_mul_of_nonneg_left (one_le_logScale_rpow hT_e2 hα_half) (by positivity)
      _ = _ := by ring
  linarith

/-- Region 2 (`S_hol(j, ℓ)`) total bound. -/
theorem harper_region2_bound {k C_sl C_maj T₀ α : ℝ} (hk : 0 < k) (hCsl : 1 ≤ C_sl)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (M : HarperMeasureModel k C_sl T₀) :
    M.eval (fun t : ℝ =>
      ∑ j ∈ Finset.Ico 1 (harperI (harperBetaMax k C_sl) T₀),
        ∑ ℓ_bad ∈ Finset.Ico j (harperI (harperBetaMax k C_sl) T₀),
          Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
            (‖harperF T₀ α ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
              (harperA T₀ j) ^ (2 * harperM T₀ j)) *
            harperSqMajorantAt k T₀ α (j - 1) t) ≤
      Real.exp (2 * k * (6 + C_maj)) *
        (2 * Real.exp (2 * k * ((sqStart k : ℝ) + 80) + 2 + 90 * k ^ 2) +
         Real.exp (180 * k ^ 2 + 120 * k + 1)) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) := by
  set I := harperI (harperBetaMax k C_sl) T₀
  set C₂ : ℝ := Real.exp (2 * k * (6 + C_maj)) *
    (2 * Real.exp (2 * k * ((sqStart k : ℝ) + 80) + 2 + 90 * k ^ 2) +
     Real.exp (180 * k ^ 2 + 120 * k + 1)) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2)
  have hC2_nn : 0 ≤ C₂ := by
    have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hL.hT_ee1.le
    have := one_le_logScale_rpow (k := k) hT_e2 hα_half
    have := M.hC_mom_pos; have := M.hW_pos; positivity
  have h1 := M.eval_finset_sum (Finset.Ico 1 I)
    (fun j (t : ℝ) => ∑ ℓ_bad ∈ Finset.Ico j I,
      Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
        (‖harperF T₀ α ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
          (harperA T₀ j) ^ (2 * harperM T₀ j)) *
        harperSqMajorantAt k T₀ α (j - 1) t)
    fun j _ => continuous_finset_sum_real _ _ fun ℓ _ =>
      (continuous_const.mul (((continuous_harperF_norm T₀ α ℓ j).pow _).div_const _)).mul
        (continuous_harperSqMajorantAt k T₀ α _)
  refine h1.trans ?_
  have hinner : ∀ j ∈ Finset.Ico 1 I,
      M.eval (fun t : ℝ => ∑ ℓ_bad ∈ Finset.Ico j I,
        Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
          (‖harperF T₀ α ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
            (harperA T₀ j) ^ (2 * harperM T₀ j)) *
          harperSqMajorantAt k T₀ α (j - 1) t) ≤
      ∑ _ℓ_bad ∈ Finset.Ico j I, C₂ * Real.exp (-5 / harperBeta T₀ j) := fun j hj => by
    have hsum := M.eval_finset_sum (Finset.Ico j I)
      (fun ℓ_bad (t : ℝ) => Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
        (‖harperF T₀ α ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
          (harperA T₀ j) ^ (2 * harperM T₀ j)) *
        harperSqMajorantAt k T₀ α (j - 1) t)
      fun ℓ _ => (continuous_const.mul (((continuous_harperF_norm T₀ α ℓ j).pow _).div_const _)).mul
        (continuous_harperSqMajorantAt k T₀ α _)
    refine hsum.trans (Finset.sum_le_sum fun ℓ_bad hℓ => ?_)
    exact harper_region2_term_bound hk hCsl hL hα0 hα_half M (Finset.mem_Ico.mp hj).1
      (Finset.mem_Ico.mp hℓ).1 (Finset.mem_Ico.mp hℓ).2
  calc ∑ j ∈ Finset.Ico 1 I, M.eval _
      ≤ ∑ j ∈ Finset.Ico 1 I, ∑ _ℓ_bad ∈ Finset.Ico j I, C₂ * Real.exp (-5 / harperBeta T₀ j) :=
        Finset.sum_le_sum hinner
    _ = C₂ * ∑ j ∈ Finset.Ico 1 I, ∑ _ℓ_bad ∈ Finset.Ico j I, Real.exp (-5 / harperBeta T₀ j) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left (harper_double_sum_exp_decay hk hL) hC2_nn
    _ = C₂ := mul_one _

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `harperF_pow_eq_dirichletPolyAt` instantiates at `m = 0`. -/
example (T₀ α : ℝ) (j ℓ : ℕ) (hx2 : 2 ≤ harperCutoff T₀ j) (s : ℂ) :
    dirichletPolyAt (⌊harperCutoff T₀ j⌋₊ ^ 0)
      (blockHomCoeff (harperBlock T₀ j) 0 (ccPrimeCoeff (harperCutoff T₀ ℓ) α)) s =
      (harperF T₀ α ℓ j s) ^ 0 :=
  harperF_pow_eq_dirichletPolyAt hx2 0 s

end HardGapBarrier1.HarperComb
