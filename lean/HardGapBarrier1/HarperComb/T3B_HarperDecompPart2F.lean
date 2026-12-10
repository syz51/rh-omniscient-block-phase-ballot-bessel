/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart2E

/-!
# Track 3B — Harper Regions 3–4 (`S(0)`) & Master Integral Bound (`T3B_HarperDecompPart2F`)

Completes the abstract Harper integral bound under any `HarperMeasureModel k C_sl T₀`:
1. `harper_region3_bound`: `S(0)` small-`G` region (using `s0_small_decay_le`).
2. `harper_region4_bound`: `S(0)` large-`G` Soundararajan `V`-slices (using `s0_large_decay_le`).
3. `harperMasterConst` & `harper_master_integral_bound`: unified bound
   `M.eval (harperMajorantTotal k C_sl C_maj T₀ α) ≤ harperMasterConst k C_sl C_maj * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2)`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-- Prime diagonal bound for any `x ∈ [2, T₀]`: `∑_{p ≤ x} ‖c_p‖² / p ≤ 2 log log T₀`. -/
private lemma prime_diag_le_two_ll {k C_sl C_maj T₀ α x : ℝ}
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hx2 : 2 ≤ x) (hxT : x ≤ T₀)
    {y : ℝ} (hy2 : 2 ≤ y) (hxy : x ≤ y) :
    ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, ‖ccPrimeCoeff y α p‖ ^ 2 / (p : ℝ) ≤
      2 * Real.log (Real.log T₀) := by
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ Real.log T₀ := Real.log_le_log (by linarith) hxT
  have hll_le : Real.log (Real.log x) ≤ Real.log (Real.log T₀) := Real.log_le_log hlogx_pos hlogx_le
  have h64 : 64 ≤ Real.log (Real.log T₀) := by
    have h1 := hL.hll_big_sq
    have h2 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have h3 : (1 : ℝ) ≤ (k ^ 2 + k + 10) ^ 2 := by nlinarith [sq_nonneg (k + 1 / 2)]
    nlinarith
  have hterm : ∀ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
      ‖ccPrimeCoeff y α p‖ ^ 2 / (p : ℝ) ≤ (1 : ℝ) / (p : ℝ) := fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    have hIcc := Finset.mem_Icc.mp hmem.1
    have hp_y : p ≤ ⌊y⌋₊ := hIcc.2.trans (Nat.floor_mono hxy)
    have hc1 := norm_ccPrimeCoeff_le_one hy2 hα0 hmem.2.two_le hp_y
    have hc2 : ‖ccPrimeCoeff y α p‖ ^ 2 ≤ 1 := by have := norm_nonneg (ccPrimeCoeff y α p); nlinarith
    exact div_le_div_of_nonneg_right hc2 (Nat.cast_nonneg p)
  exact ((Finset.sum_le_sum hterm).trans (sum_inv_prime_le hx2)).trans (by linarith)

/-- Region 3 (`S(0)` small-`G`) bound. -/
theorem harper_region3_bound {k C_sl C_maj T₀ α : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (M : HarperMeasureModel k C_sl T₀) :
    M.eval (fun t : ℝ =>
      Real.exp (2 * k * s0V0 k T₀) *
        ∑ ℓ ∈ Finset.range (harperI (harperBetaMax k C_sl) T₀),
          ‖harperF T₀ α ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ 0) /
            (harperA T₀ 0) ^ (2 * harperM T₀ 0)) ≤
      M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) := by
  have hT := hL.hT_ee1
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hT.le
  set I := harperI (harperBetaMax k C_sl) T₀
  set m0 := harperM T₀ 0
  have hCM := M.hC_mom_pos; have hW := M.hW_pos
  have hI0 : 0 < I := lt_of_lt_of_le (by norm_num) hL.hI_ge2
  have hsmul := M.eval_smul (Real.exp (2 * k * s0V0 k T₀))
    (fun t : ℝ => ∑ ℓ ∈ Finset.range I,
      ‖harperF T₀ α ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * m0) / (harperA T₀ 0) ^ (2 * m0))
    (Real.exp_pos _).le
    (continuous_finset_sum_real _ _ fun ℓ _ => ((continuous_harperF_norm T₀ α ℓ 0).pow _).div_const _)
  have hsum := M.eval_finset_sum (Finset.range I)
    (fun ℓ (t : ℝ) => ‖harperF T₀ α ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * m0) / (harperA T₀ 0) ^ (2 * m0))
    fun ℓ _ => ((continuous_harperF_norm T₀ α ℓ 0).pow _).div_const _
  have hterm : ∀ ℓ ∈ Finset.range I,
      M.eval (fun t : ℝ => ‖harperF T₀ α ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * m0) /
        (harperA T₀ 0) ^ (2 * m0)) ≤
      Real.log T₀ * (M.C_mom * M.W) *
        (((m0 : ℝ) * (2 * Real.log (Real.log T₀))) / (harperA T₀ 0) ^ 2) ^ m0 := by
    intro ℓ hℓ
    let X := ⌊harperCutoff T₀ 0⌋₊ ^ m0
    let a := blockHomCoeff (harperBlock T₀ 0) m0 (ccPrimeCoeff (harperCutoff T₀ ℓ) α)
    have hrew : (fun t : ℝ => ‖harperF T₀ α ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * m0) /
        (harperA T₀ 0) ^ (2 * m0)) =
        (fun t : ℝ => ((harperA T₀ 0) ^ (2 * m0))⁻¹ *
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
      ext t; rw [harperF_pow_eq_dirichletPolyAt (hL.hcutoff_ge2 0) m0, norm_pow, ← pow_mul, mul_comm m0 2]; ring
    rw [hrew]
    have hm0_pos : 1 ≤ m0 := by
      have hβ0 : harperBeta T₀ 0 ≤ (1 : ℝ) / 10 ^ 10 :=
        (harperBeta_le_max (harperBetaMax_pos hk) hT hL.hbm_ll hI0).trans (harperBetaMax_le_small hk)
      have hβ0_pos : 0 < harperBeta T₀ 0 := harperBeta_pos hT 0
      unfold m0 harperM
      exact Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; norm_num; linarith)
    have hX2 : 2 ≤ X := le_trans (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 0])) (Nat.le_self_pow (by omega) _)
    have hXlen : (X : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) :=
      (harper_badBlock_len_le hT 0 (hL.hcutoff_ge2 0)).trans (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
    have hsmT : ∀ n, (∃ p, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) → a n = 0 := by
      rintro n ⟨p, hp, hpn, hpT⟩
      refine blockHomCoeff_smooth _ _ _ n fun hsm => ?_
      have hp_mem := hsm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := hsm.1; omega⟩)
      have hple : (p : ℝ) ≤ harperCutoff T₀ 0 :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2 : (p : ℝ) ≤ _).trans
          (Nat.floor_le (by linarith [hL.hcutoff_ge2 0]))
      linarith [hL.hcutoff_le_T hk hI0]
    have hpoly := M.eval_unw_poly X a hX2 hXlen hsmT
      (fun p r n hp hr hn han => by dsimp only [a] at han ⊢; rw [blockHomCoeff_prime_pow_zero p r n hp hr hn han, norm_zero]; positivity)
    have hXhom : ∀ n, isSmoothOn (harperBlock T₀ 0) n → n.primeFactorsList.length ≤ m0 → n ≤ X :=
      fun n hsm hlen => smooth_len_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 0])) hsm hlen
    have hdiag : dirichletPolyDiag X a ≤ (Nat.factorial m0 : ℝ) * (2 * Real.log (Real.log T₀)) ^ m0 :=
      (dirichletPolyDiag_blockHom_le (harperBlock_prime T₀ 0) m0 X _ hXhom).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
          (prime_diag_le_two_ll hL hα0 (hL.hcutoff_ge2 0) (hL.hcutoff_le_T hk hI0)
            (hL.hcutoff_ge2 ℓ) (harperCutoff_mono hT (Nat.zero_le ℓ))) _) (by positivity))
    have hfac : (Nat.factorial m0 : ℝ) ≤ (m0 : ℝ) ^ m0 := by exact_mod_cast Nat.factorial_le_pow m0
    have hA_pos : 0 < harperA T₀ 0 := Real.rpow_pos_of_pos (harperBeta_pos hT 0) _
    have hll_pos : 0 < Real.log (Real.log T₀) := by linarith [hL.hll_ge2]
    have hW_le : M.C_mom * M.W_unw ≤ M.C_mom * M.W := mul_le_mul_of_nonneg_left M.hW_le M.hC_mom_pos.le
    have hlog_pos : 0 ≤ Real.log T₀ := Real.log_nonneg hT1
    have hstep := (M.eval_smul (((harperA T₀ 0) ^ (2 * m0))⁻¹) _ (by positivity) (continuous_norm_sq_dirichletPolyAt X a)).trans
      (mul_le_mul_of_nonneg_left ((M.eval_le_log_unw _ (continuous_norm_sq_dirichletPolyAt X a)
        (fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hpoly hlog_pos)) (by positivity))
    calc M.eval _ ≤ ((harperA T₀ 0) ^ (2 * m0))⁻¹ * (Real.log T₀ * (M.C_mom * M.W_unw * dirichletPolyDiag X a)) := hstep
      _ ≤ ((harperA T₀ 0) ^ (2 * m0))⁻¹ * (Real.log T₀ * (M.C_mom * M.W * ((m0 : ℝ) ^ m0 * (2 * Real.log (Real.log T₀)) ^ m0))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul hW_le (hdiag.trans (mul_le_mul_of_nonneg_right hfac (by positivity)))
              (dirichletPolyDiag_nonneg _ _) (by positivity)) hlog_pos) (by positivity)
      _ = Real.log T₀ * (M.C_mom * M.W) * (((m0 : ℝ) * (2 * Real.log (Real.log T₀))) / (harperA T₀ 0) ^ 2) ^ m0 := by
          rw [div_pow, mul_pow, pow_mul]; ring
  have hll_1000 : 1000 * (k + 1) ≤ Real.log (Real.log T₀) := by
    have h1 := hL.hll_big_sq
    have h2 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have h3 : 10 * (k + 1) ≤ (k ^ 2 + k + 10) ^ 2 := by nlinarith [sq_nonneg k]
    nlinarith
  have hdec := s0_small_decay_le hk hT hll_1000 hL.hbm_ll
  calc M.eval _ ≤ Real.exp (2 * k * s0V0 k T₀) * ∑ ℓ ∈ Finset.range I, M.eval _ :=
        hsmul.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)
    _ ≤ Real.exp (2 * k * s0V0 k T₀) *
          ∑ _ℓ ∈ Finset.range I, Real.log T₀ * (M.C_mom * M.W) *
            (((m0 : ℝ) * (2 * Real.log (Real.log T₀))) / (harperA T₀ 0) ^ 2) ^ m0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Real.exp_pos _).le
    _ = M.C_mom * M.W * (Real.log T₀ * Real.exp (2 * k * s0V0 k T₀) * (I : ℝ) *
          (((m0 : ℝ) * (2 * Real.log (Real.log T₀))) / (harperA T₀ 0) ^ 2) ^ m0) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ M.C_mom * M.W * 1 := mul_le_mul_of_nonneg_left hdec (by positivity)
    _ ≤ M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) :=
        mul_le_mul_of_nonneg_left (one_le_logScale_rpow hT_e2 hα_half) (by positivity)

/-- Region 4 (`S(0)` large-`G` Soundararajan `V`-slices) bound. -/
theorem harper_region4_bound {k C_sl C_maj T₀ α : ℝ} (hk : 0 < k) (hCsl : 1 ≤ C_sl)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (M : HarperMeasureModel k C_sl T₀) :
    M.eval (fun t : ℝ =>
      ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
        Real.exp (2 * k * ((V : ℝ) + 1)) *
          (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
              (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeCoeff (s0Cutoff C_sl T₀ V) α))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
           ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
              (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V))) ≤
      2 * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) := by
  have hT := hL.hT_ee1
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hT.le
  have hlogT_nn : 0 ≤ Real.log T₀ := Real.log_nonneg hT1
  have hCM := M.hC_mom_pos; have hW := M.hW_pos
  have hV0_ge2000 : 2000 ≤ s0V0 k T₀ := by linarith [le_max_left 1000 (max (4 * (6 + C_maj)) (160 * C_sl)), hL.hV0_big]
  have hfl_ge1 : 1 ≤ ⌊s0V0 k T₀⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsum := M.eval_finset_sum (Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊)
    (fun V (t : ℝ) => Real.exp (2 * k * ((V : ℝ) + 1)) *
      (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeCoeff (s0Cutoff C_sl T₀ V) α))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
       ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V)))
    fun V _ => continuous_const.mul (((continuous_norm_sq_dirichletPolyAt _ _).div_const _).add
      ((continuous_norm_sq_dirichletPolyAt _ _).div_const _))
  refine hsum.trans ?_
  have hterm : ∀ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
      M.eval (fun t : ℝ => Real.exp (2 * k * ((V : ℝ) + 1)) *
        (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
            (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeCoeff (s0Cutoff C_sl T₀ V) α))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
         ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
            (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V))) ≤
      (2 * M.C_mom * M.W) * Real.exp (-(V : ℝ)) := by
    intro V hV
    obtain ⟨hV_lo, hV_hi⟩ := Finset.mem_Icc.mp hV
    have hV_ge_half : s0V0 k T₀ / 2 ≤ (V : ℝ) := by
      have h1 : s0V0 k T₀ - 1 < (⌊s0V0 k T₀⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (s0V0 k T₀)]
      have h2 : (⌊s0V0 k T₀⌋₊ : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_lo
      linarith
    have hV_160 : 160 * C_sl ≤ (V : ℝ) := by
      have := le_trans (le_max_right (4 * (6 + C_maj)) (160 * C_sl)) (le_max_right 1000 _)
      linarith [hL.hV0_big]
    have hV1 : 1 ≤ V := le_trans hfl_ge1 hV_lo
    have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV1
    have hV_le_max : (V : ℝ) ≤ s0VMax C_sl T₀ + 1 := by
      have h1 : (V : ℝ) ≤ (⌈s0VMax C_sl T₀⌉₊ : ℝ) := by exact_mod_cast hV_hi
      have h2 : (⌈s0VMax C_sl T₀⌉₊ : ℝ) < s0VMax C_sl T₀ + 1 := Nat.ceil_lt_add_one (by
        unfold s0VMax; have := hL.hll_ge2; positivity)
      linarith
    have hxV_e4 : Real.exp 4 ≤ s0Cutoff C_sl T₀ V := by
      unfold s0Cutoff; rw [Real.rpow_def_of_pos hT_pos]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 4 * C_sl * Real.log T₀ / (s0VMax C_sl T₀ + 2) ≤ 4 * C_sl / (V : ℝ) * Real.log T₀ := by
        rw [show 4 * C_sl / (V : ℝ) * Real.log T₀ = 4 * C_sl * Real.log T₀ / (V : ℝ) by ring]
        exact div_le_div_of_nonneg_left (by positivity) hV_pos (by linarith)
      linarith [hL.hVmax_cut]
    have hxV2 : 2 ≤ s0Cutoff C_sl T₀ V := by
      have : (2 : ℝ) ≤ Real.exp 4 := by
        calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hxV_le_T : s0Cutoff C_sl T₀ V ≤ T₀ := by
      unfold s0Cutoff
      calc T₀ ^ (4 * C_sl / (V : ℝ)) ≤ T₀ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hT1 ((div_le_one hV_pos).mpr (by linarith))
        _ = T₀ := Real.rpow_one T₀
    let rV := s0Power C_sl V
    let XV := ⌊s0Cutoff C_sl T₀ V⌋₊ ^ rV
    have hrV_ge1 : 1 ≤ rV := Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; norm_num; linarith)
    have hX2 : 2 ≤ XV := le_trans (Nat.le_floor (by norm_num; linarith)) (Nat.le_self_pow (by omega) _)
    have hXlen : (XV : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) :=
      (s0Len_le (by linarith) hT hV1).trans (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
    let aP := blockHomCoeff (s0PrimeBlock C_sl T₀ V) rV (ccPrimeCoeff (s0Cutoff C_sl T₀ V) α)
    let aQ := sqHomCoeff (s0SqTailBlock C_sl T₀ V) rV (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α)
    have hsmP : ∀ n, (∃ p, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) → aP n = 0 := by
      rintro n ⟨p, hp, hpn, hpT⟩
      refine blockHomCoeff_smooth _ _ _ n fun hsm => ?_
      have hp_mem := hsm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := hsm.1; omega⟩)
      have hple : (p : ℝ) ≤ s0Cutoff C_sl T₀ V :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2 : (p : ℝ) ≤ _).trans
          (Nat.floor_le (by linarith))
      linarith
    have hsmQ : ∀ n, (∃ p, Nat.Prime p ∧ p ∣ n ∧ T₀ < (p : ℝ)) → aQ n = 0 := by
      rintro n ⟨p, hp, hpn, hpT⟩
      refine sqHomCoeff_smooth _ _ _ n fun hsm => ?_
      have hp_mem := hsm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := hsm.1; omega⟩)
      have hp_sq : p ≤ ⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).2
      have hsqrt_le : Real.sqrt (s0Cutoff C_sl T₀ V) ≤ s0Cutoff C_sl T₀ V := by
        have : (1 : ℝ) ≤ Real.sqrt (s0Cutoff C_sl T₀ V) := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ s0Cutoff C_sl T₀ V)]
      have hple : (p : ℝ) ≤ s0Cutoff C_sl T₀ V :=
        ((by exact_mod_cast hp_sq : (p : ℝ) ≤ _).trans (Nat.floor_le (Real.sqrt_nonneg _))).trans hsqrt_le
      linarith
    have hpolyP := M.eval_unw_poly XV aP hX2 hXlen hsmP
      (fun p s n hp hs hn han => by dsimp only [aP] at han ⊢; rw [blockHomCoeff_prime_pow_zero p s n hp hs hn han, norm_zero]; positivity)
    have hpolyQ := M.eval_unw_poly XV aQ hX2 hXlen hsmQ
      (fun p s n hp hs hn han => by dsimp only [aQ] at han ⊢; rw [sqHomCoeff_prime_pow_zero p s n hp hs hn han, norm_zero]; positivity)
    have hXP : ∀ n, isSmoothOn (s0PrimeBlock C_sl T₀ V) n → n.primeFactorsList.length ≤ rV → n ≤ XV :=
      fun n hsm hlen => smooth_len_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.le_floor (by norm_num; linarith)) hsm hlen
    have hXQ : ∀ q, isSmoothOn (s0SqTailBlock C_sl T₀ V) q → q.primeFactorsList.length ≤ rV → q ^ 2 ≤ XV := by
      intro q hsm hlen
      have hsq_le : ⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊ ^ 2 ≤ ⌊s0Cutoff C_sl T₀ V⌋₊ := by
        refine Nat.le_floor ?_; push_cast
        calc (⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊ : ℝ) ^ 2 ≤ (Real.sqrt (s0Cutoff C_sl T₀ V)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2
          _ = s0Cutoff C_sl T₀ V := Real.sq_sqrt (by linarith)
      have hsqrt1 : 1 ≤ ⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊ := by
        have : (1 : ℝ) ≤ Real.sqrt (s0Cutoff C_sl T₀ V) := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
        exact Nat.le_floor (by simpa using this)
      have hq := smooth_len_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) hsqrt1 hsm hlen
      calc q ^ 2 ≤ (⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊ ^ rV) ^ 2 := Nat.pow_le_pow_left hq 2
        _ = (⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊ ^ 2) ^ rV := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ XV := Nat.pow_le_pow_left hsq_le rV
    have hll_pos : 0 < Real.log (Real.log T₀) := by linarith [hL.hll_ge2]
    have hdP : dirichletPolyDiag XV aP ≤ (rV : ℝ) ^ rV * (2 * Real.log (Real.log T₀)) ^ rV := by
      have hfac : (Nat.factorial rV : ℝ) ≤ (rV : ℝ) ^ rV := by exact_mod_cast Nat.factorial_le_pow rV
      exact (dirichletPolyDiag_blockHom_le (s0PrimeBlock_prime C_sl T₀ V) rV XV _ hXP).trans
        (mul_le_mul hfac (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
          (prime_diag_le_two_ll hL hα0 hxV2 hxV_le_T hxV2 le_rfl) _) (by positivity) (by positivity))
    have hdQ : dirichletPolyDiag XV aQ ≤ (rV : ℝ) ^ rV * (1 / (V : ℝ) ^ 2) ^ rV := by
      have hfac : (Nat.factorial rV : ℝ) ≤ (rV : ℝ) ^ rV := by exact_mod_cast Nat.factorial_le_pow rV
      have hsq_sum : ∑ p ∈ s0SqTailBlock C_sl T₀ V, ‖ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α p‖ ^ 2 / (p : ℝ) ^ 2 ≤
          1 / (V : ℝ) ^ 2 := by
        have hterm_q : ∀ p ∈ s0SqTailBlock C_sl T₀ V,
            ‖ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α p‖ ^ 2 / (p : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (1 / (p : ℝ) ^ 2) := fun p hp => by
          have hmem := Finset.mem_filter.mp hp
          have hc := norm_ccPrimeSqCoeff_le hxV2 hα0 hmem.2.two_le (Finset.mem_Ioc.mp hmem.1).2
          have hc2 : ‖ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α p‖ ^ 2 ≤ 1 / 4 := by
            have := norm_nonneg (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α p); nlinarith
          rw [show (1 / 4 : ℝ) * (1 / (p : ℝ) ^ 2) = (1 / 4) / (p : ℝ) ^ 2 by ring]
          exact div_le_div_of_nonneg_right hc2 (sq_nonneg _)
        have hsub : s0SqTailBlock C_sl T₀ V ⊆ Finset.Ioc (V ^ 2) ⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊ :=
          Finset.filter_subset _ _
        have hIoc := sum_inv_sq_Ioc_le (a := V ^ 2) (b := ⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊) (by nlinarith)
        calc ∑ p ∈ s0SqTailBlock C_sl T₀ V, _ ≤ ∑ p ∈ s0SqTailBlock C_sl T₀ V, (1 / 4 : ℝ) * (1 / (p : ℝ) ^ 2) :=
              Finset.sum_le_sum hterm_q
          _ = (1 / 4 : ℝ) * ∑ p ∈ s0SqTailBlock C_sl T₀ V, 1 / (p : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ (1 / 4 : ℝ) * ∑ p ∈ Finset.Ioc (V ^ 2) ⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊, 1 / (p : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
          _ ≤ (1 / 4 : ℝ) * (1 / ((V ^ 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hIoc (by norm_num)
          _ ≤ 1 / (V : ℝ) ^ 2 := by rw [Nat.cast_pow]; have : 0 < (V : ℝ) ^ 2 := by positivity
                                    rw [show (1 / 4 : ℝ) * (1 / (V : ℝ) ^ 2) = (1 / 4) / (V : ℝ) ^ 2 by ring]
                                    exact div_le_div_of_nonneg_right (by norm_num) this.le
      exact (dirichletPolyDiag_sqHom_le (s0SqTailBlock_prime C_sl T₀ V) rV XV _ hXQ).trans
        (mul_le_mul hfac (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsq_sum _)
          (by positivity) (by positivity))
    have hW_le : M.C_mom * M.W_unw ≤ M.C_mom * M.W := mul_le_mul_of_nonneg_left M.hW_le M.hC_mom_pos.le
    let fP : ℝ → ℝ := fun t => ‖dirichletPolyAt XV aP (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
      ((V : ℝ) / 4) ^ (2 * rV)
    let fQ : ℝ → ℝ := fun t => ‖dirichletPolyAt XV aQ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
      ((V : ℝ) / 8) ^ (2 * rV)
    have hcontP : Continuous fP := (continuous_norm_sq_dirichletPolyAt XV aP).div_const _
    have hcontQ : Continuous fQ := (continuous_norm_sq_dirichletPolyAt XV aQ).div_const _
    have hsmul := M.eval_smul (Real.exp (2 * k * ((V : ℝ) + 1))) (fun t => fP t + fQ t)
      (Real.exp_pos _).le (hcontP.add hcontQ)
    have hadd := M.eval_add fP fQ hcontP hcontQ
    have hP_eval : M.eval fP ≤
        Real.log T₀ * (M.C_mom * M.W) * (((rV : ℝ) * (2 * Real.log (Real.log T₀))) / ((V : ℝ) / 4) ^ 2) ^ rV := by
      have hrew : fP = (fun t : ℝ => (((V : ℝ) / 4) ^ (2 * rV))⁻¹ *
          ‖dirichletPolyAt XV aP (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
        ext t; dsimp only [fP]; ring
      rw [hrew]
      have h1 := (M.eval_smul ((((V : ℝ) / 4) ^ (2 * rV))⁻¹) _ (by positivity) (continuous_norm_sq_dirichletPolyAt XV aP)).trans
        (mul_le_mul_of_nonneg_left ((M.eval_le_log_unw _ (continuous_norm_sq_dirichletPolyAt XV aP) (fun _ => sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hpolyP.trans (mul_le_mul hW_le hdP (dirichletPolyDiag_nonneg _ _) (by positivity))) hlogT_nn))
          (by positivity))
      refine h1.trans_eq ?_
      rw [div_pow ((rV : ℝ) * (2 * Real.log (Real.log T₀))) (((V : ℝ) / 4) ^ 2), mul_pow, ← pow_mul ((V : ℝ) / 4) 2 rV]; ring
    have hQ_eval : M.eval fQ ≤
        Real.log T₀ * (M.C_mom * M.W) * (((rV : ℝ) * (1 / (V : ℝ) ^ 2)) / ((V : ℝ) / 8) ^ 2) ^ rV := by
      have hrew : fQ = (fun t : ℝ => (((V : ℝ) / 8) ^ (2 * rV))⁻¹ *
          ‖dirichletPolyAt XV aQ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
        ext t; dsimp only [fQ]; ring
      rw [hrew]
      have h1 := (M.eval_smul ((((V : ℝ) / 8) ^ (2 * rV))⁻¹) _ (by positivity) (continuous_norm_sq_dirichletPolyAt XV aQ)).trans
        (mul_le_mul_of_nonneg_left ((M.eval_le_log_unw _ (continuous_norm_sq_dirichletPolyAt XV aQ) (fun _ => sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hpolyQ.trans (mul_le_mul hW_le hdQ (dirichletPolyDiag_nonneg _ _) (by positivity))) hlogT_nn))
          (by positivity))
      refine h1.trans_eq ?_
      rw [div_pow ((rV : ℝ) * (1 / (V : ℝ) ^ 2)) (((V : ℝ) / 8) ^ 2), mul_pow, ← pow_mul ((V : ℝ) / 8) 2 rV]; ring
    have hdec := s0_large_decay_le hk hCsl hT hL.hll_big_s0 hV_ge_half hV_160
    calc M.eval (fun t : ℝ => Real.exp (2 * k * ((V : ℝ) + 1)) * (fP t + fQ t))
        ≤ Real.exp (2 * k * ((V : ℝ) + 1)) * (M.eval fP + M.eval fQ) :=
          hsmul.trans (mul_le_mul_of_nonneg_left hadd (Real.exp_pos _).le)
      _ ≤ Real.exp (2 * k * ((V : ℝ) + 1)) *
            (Real.log T₀ * (M.C_mom * M.W) * (((rV : ℝ) * (2 * Real.log (Real.log T₀))) / ((V : ℝ) / 4) ^ 2) ^ rV +
             Real.log T₀ * (M.C_mom * M.W) * (((rV : ℝ) * (1 / (V : ℝ) ^ 2)) / ((V : ℝ) / 8) ^ 2) ^ rV) :=
          mul_le_mul_of_nonneg_left (add_le_add hP_eval hQ_eval) (Real.exp_pos _).le
      _ = (M.C_mom * M.W) * (Real.log T₀ * Real.exp (2 * k * ((V : ℝ) + 1)) *
            ((((rV : ℝ) * (2 * Real.log (Real.log T₀))) / ((V : ℝ) / 4) ^ 2) ^ rV +
             (((rV : ℝ) * (1 / (V : ℝ) ^ 2)) / ((V : ℝ) / 8) ^ 2) ^ rV)) := by ring
      _ ≤ (M.C_mom * M.W) * (2 * Real.exp (-(V : ℝ))) := mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = (2 * M.C_mom * M.W) * Real.exp (-(V : ℝ)) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hsum_exp : ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊, Real.exp (-(V : ℝ)) ≤ 1 :=
    sum_exp_neg_Icc_le_one (a := ⌊s0V0 k T₀⌋₊) (b := ⌈s0VMax C_sl T₀⌉₊) hfl_ge1
  calc (2 * M.C_mom * M.W) * ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊, Real.exp (-(V : ℝ))
      ≤ (2 * M.C_mom * M.W) * 1 := mul_le_mul_of_nonneg_left hsum_exp (by positivity)
    _ ≤ (2 * M.C_mom * M.W) * (logScale T₀ α) ^ (k ^ 2) :=
        mul_le_mul_of_nonneg_left (one_le_logScale_rpow hT_e2 hα_half) (by positivity)

/-! ## Master Harper Integral Bound -/

/-- Explicit positive constant `harperMasterConst k C_sl C_maj` (independent of `T₀` and `α`). -/
def harperMasterConst (k C_sl C_maj : ℝ) : ℝ :=
  (Real.exp (2 * k * (6 + C_maj + 20 * C_sl / harperBetaMax k C_sl)) + Real.exp (2 * k * (6 + C_maj))) *
    (2 * Real.exp (2 * k * ((sqStart k : ℝ) + 80) + 2 + 90 * k ^ 2) +
     Real.exp (180 * k ^ 2 + 120 * k + 1)) + 3

lemma harperMasterConst_pos (k C_sl C_maj : ℝ) : 0 < harperMasterConst k C_sl C_maj := by
  unfold harperMasterConst; positivity

/-- **Master Harper + Soundararajan Integral Bound:**
For ANY `HarperMeasureModel k C_sl T₀` (continuous `L²`, discrete RH zero sum, or periodic comb),
`M.eval (harperMajorantTotal k C_sl C_maj T₀ α) ≤ harperMasterConst k C_sl C_maj * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2)`. -/
theorem harper_master_integral_bound {k C_sl C_maj T₀ α : ℝ} (hk : 0 < k) (hCsl : 1 ≤ C_sl)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (M : HarperMeasureModel k C_sl T₀) :
    M.eval (harperMajorantTotal k C_sl C_maj T₀ α) ≤
      harperMasterConst k C_sl C_maj * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) := by
  have hc1 : Continuous (fun t : ℝ =>
      Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (harperI (harperBetaMax k C_sl) T₀ - 1))) *
        harperSqMajorantAt k T₀ α (harperI (harperBetaMax k C_sl) T₀ - 1) t) :=
    continuous_const.mul (continuous_harperSqMajorantAt _ _ _ _)
  have hc2 : Continuous (fun t : ℝ =>
      ∑ j ∈ Finset.Ico 1 (harperI (harperBetaMax k C_sl) T₀),
        ∑ ℓ_bad ∈ Finset.Ico j (harperI (harperBetaMax k C_sl) T₀),
          Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
            (‖harperF T₀ α ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
              (harperA T₀ j) ^ (2 * harperM T₀ j)) *
            harperSqMajorantAt k T₀ α (j - 1) t) :=
    continuous_finset_sum_real _ _ fun j _ => continuous_finset_sum_real _ _ fun ℓ _ =>
      (continuous_const.mul (((continuous_harperF_norm T₀ α ℓ j).pow _).div_const _)).mul
        (continuous_harperSqMajorantAt _ _ _ _)
  have hc3 : Continuous (fun t : ℝ =>
      Real.exp (2 * k * s0V0 k T₀) *
        ∑ ℓ ∈ Finset.range (harperI (harperBetaMax k C_sl) T₀),
          ‖harperF T₀ α ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ 0) /
            (harperA T₀ 0) ^ (2 * harperM T₀ 0)) :=
    continuous_const.mul (continuous_finset_sum_real (Finset.range (harperI (harperBetaMax k C_sl) T₀))
      (fun ℓ (t : ℝ) => ‖harperF T₀ α ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ 0) /
        (harperA T₀ 0) ^ (2 * harperM T₀ 0))
      fun ℓ _ => ((continuous_harperF_norm T₀ α ℓ 0).pow _).div_const _)
  have hc4 : Continuous (fun t : ℝ =>
      ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
        Real.exp (2 * k * ((V : ℝ) + 1)) *
          (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
              (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeCoeff (s0Cutoff C_sl T₀ V) α))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
           ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
              (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V))) :=
    continuous_finset_sum_real _ _ fun _ _ =>
      continuous_const.mul (((continuous_norm_sq_dirichletPolyAt _ _).div_const _).add
        ((continuous_norm_sq_dirichletPolyAt _ _).div_const _))
  have hsplit : M.eval (harperMajorantTotal k C_sl C_maj T₀ α) ≤
      M.eval (fun t : ℝ => Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (harperI (harperBetaMax k C_sl) T₀ - 1))) *
        harperSqMajorantAt k T₀ α (harperI (harperBetaMax k C_sl) T₀ - 1) t) +
      M.eval (fun t : ℝ => ∑ j ∈ Finset.Ico 1 (harperI (harperBetaMax k C_sl) T₀),
        ∑ ℓ_bad ∈ Finset.Ico j (harperI (harperBetaMax k C_sl) T₀),
          Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
            (‖harperF T₀ α ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
              (harperA T₀ j) ^ (2 * harperM T₀ j)) *
            harperSqMajorantAt k T₀ α (j - 1) t) +
      M.eval (fun t : ℝ => Real.exp (2 * k * s0V0 k T₀) *
        ∑ ℓ ∈ Finset.range (harperI (harperBetaMax k C_sl) T₀),
          ‖harperF T₀ α ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ 0) /
            (harperA T₀ 0) ^ (2 * harperM T₀ 0)) +
      M.eval (fun t : ℝ => ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
        Real.exp (2 * k * ((V : ℝ) + 1)) *
          (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
              (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeCoeff (s0Cutoff C_sl T₀ V) α))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
           ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
              (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V))) := by
    have hfun : harperMajorantTotal k C_sl C_maj T₀ α = fun t : ℝ =>
        ((Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (harperI (harperBetaMax k C_sl) T₀ - 1))) *
          harperSqMajorantAt k T₀ α (harperI (harperBetaMax k C_sl) T₀ - 1) t +
        ∑ j ∈ Finset.Ico 1 (harperI (harperBetaMax k C_sl) T₀),
          ∑ ℓ_bad ∈ Finset.Ico j (harperI (harperBetaMax k C_sl) T₀),
            Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
              (‖harperF T₀ α ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
                (harperA T₀ j) ^ (2 * harperM T₀ j)) *
              harperSqMajorantAt k T₀ α (j - 1) t) +
        Real.exp (2 * k * s0V0 k T₀) *
          ∑ ℓ ∈ Finset.range (harperI (harperBetaMax k C_sl) T₀),
            ‖harperF T₀ α ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ 0) /
              (harperA T₀ 0) ^ (2 * harperM T₀ 0)) +
        ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
          Real.exp (2 * k * ((V : ℝ) + 1)) *
            (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
                (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeCoeff (s0Cutoff C_sl T₀ V) α))
                (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
             ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
                (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α))
                (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V)) := rfl
    rw [hfun]
    exact M.eval_add4 hc1 hc2 hc3 hc4
  have hr1 := harper_region1_bound hk hCsl hL hα0 hα_half M
  have hr2 := harper_region2_bound hk hCsl hL hα0 hα_half M
  have hr3 := harper_region3_bound hk hL hα0 hα_half M
  have hr4 := harper_region4_bound hk hCsl hL hα0 hα_half M
  unfold harperMasterConst
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `harperMasterConst` is strictly positive at `k = 1, C_sl = 1, C_maj = 1`. -/
example : 0 < harperMasterConst 1 1 1 := harperMasterConst_pos 1 1 1

end HardGapBarrier1.HarperComb
