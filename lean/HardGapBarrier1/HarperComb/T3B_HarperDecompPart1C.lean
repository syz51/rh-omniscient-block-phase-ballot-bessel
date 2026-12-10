/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart1B

/-!
# Track 3B — Full 4-Region Pointwise Harper Majorant (`T3B_HarperDecompPart1C`)

Defines `harperMajorantTotal` (continuous, nonnegative) and proves the master pointwise inequality
`harper_pointwise_majorant` covering `T_hol`, `S_hol(j, ℓ)`, and `S(0)` (both small-`G` and
Soundararajan `V`-slices).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 2. Full 4-Region Continuous Pointwise Harper Majorant `harperMajorantTotal` -/

/-- Full 4-region continuous nonnegative pointwise Harper + Soundararajan majorant covering
`T_hol`, `S_hol(j, ℓ)`, `S(0)` small-`G`, and `S(0)` Soundararajan `V`-slices. -/
def harperMajorantTotal (k C_sl C_maj T₀ α : ℝ) (t : ℝ) : ℝ :=
  let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let I := harperI (harperBetaMax k C_sl) T₀
  Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (I - 1))) *
    harperSqMajorantAt k T₀ α (I - 1) t +
  ∑ j ∈ Finset.Ico 1 I, ∑ ℓ_bad ∈ Finset.Ico j I,
    Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
      (‖harperF T₀ α ℓ_bad j s‖ ^ (2 * harperM T₀ j) / (harperA T₀ j) ^ (2 * harperM T₀ j)) *
      harperSqMajorantAt k T₀ α (j - 1) t +
  Real.exp (2 * k * s0V0 k T₀) *
    ∑ ℓ ∈ Finset.range I,
      ‖harperF T₀ α ℓ 0 s‖ ^ (2 * harperM T₀ 0) / (harperA T₀ 0) ^ (2 * harperM T₀ 0) +
  ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
    Real.exp (2 * k * ((V : ℝ) + 1)) *
      (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeCoeff (s0Cutoff C_sl T₀ V) α)) s‖ ^ 2 /
          ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
       ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α)) s‖ ^ 2 /
          ((V : ℝ) / 8) ^ (2 * s0Power C_sl V))

lemma harperMajorantTotal_nonneg {k C_sl C_maj T₀ α : ℝ} (hT : 1 ≤ T₀) (t : ℝ) :
    0 ≤ harperMajorantTotal k C_sl C_maj T₀ α t := by
  unfold harperMajorantTotal
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact mul_nonneg (Real.exp_pos _).le (harperSqMajorantAt_nonneg hT _ t)
  · refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun ℓ _ => ?_
    have hA_sq : 0 ≤ (harperA T₀ j) ^ (2 * harperM T₀ j) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (norm_nonneg _) _) hA_sq))
      (harperSqMajorantAt_nonneg hT _ t)
  · refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => ?_)
    have hA_sq : 0 ≤ (harperA T₀ 0) ^ (2 * harperM T₀ 0) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    exact div_nonneg (pow_nonneg (norm_nonneg _) _) hA_sq
  · refine Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg ?_ ?_)
    · exact div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    · exact div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)

lemma continuous_harperF_norm (T₀ α : ℝ) (ℓ i : ℕ) :
    Continuous (fun t : ℝ => ‖harperF T₀ α ℓ i (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := by
  have heq : ∀ t : ℝ, harperF T₀ α ℓ i (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ∑ p ∈ harperBlock T₀ i, (ccPrimeCoeff (harperCutoff T₀ ℓ) α p *
        ((Real.sqrt (p : ℝ) : ℂ)⁻¹)) * (p : ℂ) ^ (-(Complex.I * (t : ℂ))) := fun t => by
    unfold harperF; refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr := harperBlock_prime T₀ i p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
    have hsplit : (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * (p : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
      rw [show -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          (-(1 / 2 : ℝ) : ℂ) + -(Complex.I * (t : ℂ)) by push_cast; ring, Complex.cpow_add _ _ hne]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hne, show (p : ℂ) = ((p : ℝ) : ℂ) by simp,
        ← Complex.ofReal_log hp_pos.le, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, ← Complex.ofReal_inv]
      congr 1; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos, ← Real.exp_neg]; congr 1; ring
    rw [hsplit]; ring
  simp_rw [heq]
  refine Continuous.norm ?_
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, (p : ℂ) ≠ 0) →
      Continuous (fun t : ℝ => ∑ p ∈ S, (ccPrimeCoeff (harperCutoff T₀ ℓ) α p *
        ((Real.sqrt (p : ℝ) : ℂ)⁻¹)) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp [continuous_const]
    | insert p s hp ih =>
      intro hne
      simp_rw [Finset.sum_insert hp]
      refine Continuous.add ?_ (ih fun q hq => hne q (Finset.mem_insert_of_mem hq))
      refine continuous_const.mul ?_
      have hp0 : (p : ℂ) ≠ 0 := hne p (Finset.mem_insert_self p s)
      simp_rw [Complex.cpow_def_of_ne_zero hp0]
      exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).neg)
  exact hgen _ fun p hp => Nat.cast_ne_zero.mpr (harperBlock_prime T₀ i p hp).ne_zero

lemma continuous_harperMajorantTotal (k C_sl C_maj T₀ α : ℝ) :
    Continuous (harperMajorantTotal k C_sl C_maj T₀ α) := by
  unfold harperMajorantTotal
  refine (((continuous_const.mul (continuous_harperSqMajorantAt k T₀ α _)).add
    (continuous_finset_sum_real _ _ fun j _ =>
      continuous_finset_sum_real _ _ fun ℓ _ =>
        (continuous_const.mul (((continuous_harperF_norm T₀ α ℓ j).pow _).div_const _)).mul
          (continuous_harperSqMajorantAt k T₀ α _))).add
    (continuous_const.mul (continuous_finset_sum_real _ _ fun ℓ _ =>
      ((continuous_harperF_norm T₀ α ℓ 0).pow _).div_const _))).add
    (continuous_finset_sum_real _ _ fun V _ =>
      continuous_const.mul (((continuous_norm_sq_dirichletPolyAt _ _).div_const _).add
        ((continuous_norm_sq_dirichletPolyAt _ _).div_const _)))

/-- **Pointwise Harper Master Majorant Theorem:**
For ANY `G ≥ 0` satisfying the BFH prime-sum majorant on `x ∈ [2, T₀]`,
`G ≤ harperMajorantTotal k C_sl C_maj T₀ α t`. -/
theorem harper_pointwise_majorant {k C_sl C_maj T₀ α t G : ℝ}
    (hk : 0 < k) (hCsl : 1 ≤ C_sl) (hL : HarperLargeT k C_sl C_maj T₀)
    (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (hBFH : ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → α + lambda_unit / Real.log x ≤ 3 / 2 →
      G ≤ Real.exp (2 * k * (-ccPrimeSum x (α * Real.log x + lambda_unit) t +
        C_sl * (Real.log T₀ / Real.log x) + C_maj))) :
    G ≤ harperMajorantTotal k C_sl C_maj T₀ α t := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set I := harperI (harperBetaMax k C_sl) T₀
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hL.hT_ee1
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1), hL.hT_ee1]
  have hI2 : 2 ≤ I := hL.hI_ge2
  -- Helper: `α + lambda_unit / log x ≤ 3 / 2` whenever `exp 4 ≤ x`
  have hβ32_of_e4 : ∀ x : ℝ, Real.exp 4 ≤ x → α + lambda_unit / Real.log x ≤ 3 / 2 := fun x hx => by
    have hlogx : 4 ≤ Real.log x := by rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hx
    have hlam1 : lambda_unit < 1 := by
      unfold lambda_unit
      have hφ : Real.goldenRatio < Real.exp (1 / 2) := by
        have hdef : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
        have h5 : Real.sqrt 5 < 2.24 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have he : (1.64 : ℝ) < Real.exp (1 / 2) := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
          norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
        linarith
      have hφ_pos : 0 < Real.goldenRatio := by have : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl; positivity
      have : Real.log Real.goldenRatio < 1 / 2 := by
        calc Real.log Real.goldenRatio < Real.log (Real.exp (1 / 2)) := Real.log_lt_log hφ_pos hφ
          _ = 1 / 2 := Real.log_exp _
      linarith
    have hdiv : lambda_unit / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  -- Helper: from `hBFH` at `x_ℓ` (`ℓ < I`), extract `G ≤ exp(2 k (6 + C_maj + C_sl / β_ℓ)) * harperSqMajorantAt`
  have hBFH_at_ℓ : ∀ ℓ < I, (∀ i ≤ ℓ, ‖harperF T₀ α ℓ i s‖ ≤ harperA T₀ i) →
      G ≤ Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ ℓ)) * harperSqMajorantAt k T₀ α ℓ t := by
    intro ℓ hℓ hgood
    have hx_e8 : Real.exp 8 ≤ harperCutoff T₀ ℓ :=
      hL.hx0_e8.trans (harperCutoff_mono hL.hT_ee1 (Nat.zero_le ℓ))
    have hx_e4 : Real.exp 4 ≤ harperCutoff T₀ ℓ := le_trans (Real.exp_le_exp.mpr (by norm_num)) hx_e8
    have hx2 : 2 ≤ harperCutoff T₀ ℓ := hL.hcutoff_ge2 ℓ
    have hxT : harperCutoff T₀ ℓ ≤ T₀ := hL.hcutoff_le_T hk hℓ
    have h1 := hBFH (harperCutoff T₀ ℓ) hx2 hxT (hβ32_of_e4 _ hx_e4)
    have hlam_ge : lambda_unit ≤ α * Real.log (harperCutoff T₀ ℓ) + lambda_unit :=
      by linarith [mul_nonneg hα0 (Real.log_pos (by linarith : 1 < harperCutoff T₀ ℓ)).le]
    have hneg := neg_ccPrimeSum_le hx2 hlam_ge t
    have hlog_eq : Real.log T₀ / Real.log (harperCutoff T₀ ℓ) = 1 / harperBeta T₀ ℓ := by
      unfold harperCutoff; rw [Real.log_rpow hT_pos]
      have hlogT_ne : Real.log T₀ ≠ 0 := (Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hL.hT_ee1)).ne'
      have hβ_ne : harperBeta T₀ ℓ ≠ 0 := (harperBeta_pos hL.hT_ee1 ℓ).ne'
      field_simp [hlogT_ne, hβ_ne]
    rw [hlog_eq, mul_one_div] at h1
    have hsq_m := harper_block_sq_majorant hk hL hℓ hα0 hgood
    calc G ≤ Real.exp (2 * k * ((ccPrimePoly (harperCutoff T₀ ℓ) (α * Real.log (harperCutoff T₀ ℓ) + lambda_unit) s).re +
              (ccPrimeSqPoly (harperCutoff T₀ ℓ) (α * Real.log (harperCutoff T₀ ℓ) + lambda_unit) s).re + 6 +
              C_sl / harperBeta T₀ ℓ + C_maj)) := h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      _ = Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ ℓ)) *
            Real.exp (2 * k * ((ccPrimePoly (harperCutoff T₀ ℓ) (α * Real.log (harperCutoff T₀ ℓ) + lambda_unit) s).re +
              (ccPrimeSqPoly (harperCutoff T₀ ℓ) (α * Real.log (harperCutoff T₀ ℓ) + lambda_unit) s).re)) := by
            rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq_m (Real.exp_pos _).le
  -- Nonnegativity of all 4 blocks of `harperMajorantTotal`
  have hnn1 : 0 ≤ Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (I - 1))) *
      harperSqMajorantAt k T₀ α (I - 1) t :=
    mul_nonneg (Real.exp_pos _).le (harperSqMajorantAt_nonneg hT1 _ t)
  have hnn2 : 0 ≤ ∑ j ∈ Finset.Ico 1 I, ∑ ℓ_bad ∈ Finset.Ico j I,
      Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
        (‖harperF T₀ α ℓ_bad j s‖ ^ (2 * harperM T₀ j) / (harperA T₀ j) ^ (2 * harperM T₀ j)) *
        harperSqMajorantAt k T₀ α (j - 1) t :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (norm_nonneg _) _)
        (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))) (harperSqMajorantAt_nonneg hT1 _ t)
  have hnn3 : 0 ≤ Real.exp (2 * k * s0V0 k T₀) * ∑ ℓ ∈ Finset.range I,
      ‖harperF T₀ α ℓ 0 s‖ ^ (2 * harperM T₀ 0) / (harperA T₀ 0) ^ (2 * harperM T₀ 0) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ =>
      div_nonneg (pow_nonneg (norm_nonneg _) _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))
  have hnn4 : 0 ≤ ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
      Real.exp (2 * k * ((V : ℝ) + 1)) *
        (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
            (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeCoeff (s0Cutoff C_sl T₀ V) α)) s‖ ^ 2 /
            ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
         ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
            (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α)) s‖ ^ 2 /
            ((V : ℝ) / 8) ^ (2 * s0Power C_sl V)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le
      (add_nonneg (div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))
        (div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)))
  -- Split: all blocks good (`T_hol`) vs minimal failing block `j < I`!
  by_cases hAllGood : ∀ ℓ < I, ∀ i ≤ ℓ, ‖harperF T₀ α ℓ i s‖ ≤ harperA T₀ i
  · have h1 := hBFH_at_ℓ (I - 1) (by omega) (hAllGood (I - 1) (by omega))
    unfold harperMajorantTotal; linarith
  · push Not at hAllGood
    set BadJ : Finset ℕ := (Finset.range I).filter (fun i : ℕ => ∃ ℓ ∈ Finset.Ico i I, harperA T₀ i < ‖harperF T₀ α ℓ i s‖)
    have hBadJ_ne : BadJ.Nonempty := by
      obtain ⟨ℓ, hℓ, i, hi, hfail⟩ := hAllGood
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ℓ, Finset.mem_Ico.mpr ⟨hi, hℓ⟩, hfail⟩⟩
    set j : ℕ := BadJ.min' hBadJ_ne
    have hj_mem : j ∈ BadJ := Finset.min'_mem BadJ hBadJ_ne
    have hj_lt : j < I := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    obtain ⟨ℓ_bad, hℓ_bad, hfail_j⟩ := (Finset.mem_filter.mp hj_mem).2
    by_cases hj0 : j = 0
    · -- `j = 0`: `S(0)`! Split on `G ≤ exp(2 k V₀)` vs `G > exp(2 k V₀)`!
      rw [hj0] at hfail_j hℓ_bad
      by_cases hGsm : G ≤ Real.exp (2 * k * s0V0 k T₀)
      · have hA_pos : 0 < harperA T₀ 0 := Real.rpow_pos_of_pos (harperBeta_pos hL.hT_ee1 0) _
        have hrat : 1 ≤ ‖harperF T₀ α ℓ_bad 0 s‖ ^ (2 * harperM T₀ 0) / (harperA T₀ 0) ^ (2 * harperM T₀ 0) :=
          (one_le_div (pow_pos hA_pos _)).mpr (pow_le_pow_left₀ hA_pos.le hfail_j.le _)
        have hℓ_in : ℓ_bad ∈ Finset.range I := Finset.mem_range.mpr (Finset.mem_Ico.mp hℓ_bad).2
        have hsingle := Finset.single_le_sum (f := fun ℓ =>
          ‖harperF T₀ α ℓ 0 s‖ ^ (2 * harperM T₀ 0) / (harperA T₀ 0) ^ (2 * harperM T₀ 0))
          (fun _ _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)) hℓ_in
        have h3 : G ≤ Real.exp (2 * k * s0V0 k T₀) * ∑ ℓ ∈ Finset.range I,
            ‖harperF T₀ α ℓ 0 s‖ ^ (2 * harperM T₀ 0) / (harperA T₀ 0) ^ (2 * harperM T₀ 0) := by
          calc G ≤ Real.exp (2 * k * s0V0 k T₀) * 1 := by rw [mul_one]; exact hGsm
            _ ≤ _ := mul_le_mul_of_nonneg_left (hrat.trans hsingle) (Real.exp_pos _).le
        unfold harperMajorantTotal; linarith
      · -- Soundararajan `V`-slice!
        push Not at hGsm
        have hG_pos : 0 < G := lt_trans (Real.exp_pos _) hGsm
        have hlogT_ge : Real.exp 2 ≤ Real.log T₀ := by
          rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hL.hT_ee2
        have hll_ge2 := hL.hll_ge2
        have hxsq_e4 : Real.exp 4 ≤ (Real.log T₀) ^ 2 := by
          have : Real.exp 4 = (Real.exp 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 2).le hlogT_ge 2
        have hxsq_2 : 2 ≤ (Real.log T₀) ^ 2 := by
          have : (2 : ℝ) ≤ Real.exp 4 := by
            calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
          linarith
        have hxsq_T : (Real.log T₀) ^ 2 ≤ T₀ := by
          have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt T₀ / 2 by positivity)
          rw [Real.log_div (Real.sqrt_pos.mpr hT_pos).ne' (by norm_num), Real.log_sqrt hT_pos.le] at h1
          have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have hlog_sq : Real.log T₀ ≤ Real.sqrt T₀ := by linarith
          calc (Real.log T₀) ^ 2 ≤ (Real.sqrt T₀) ^ 2 :=
                pow_le_pow_left₀ (Real.log_nonneg hT1) hlog_sq 2
            _ = T₀ := Real.sq_sqrt hT_pos.le
        have hG_Vmax : G ≤ Real.exp (2 * k * s0VMax C_sl T₀) :=
          s0_pointwise_G_le_VMax hk (by linarith) hL.hT_ee2 hL.hCmaj_log hα0
            (hBFH ((Real.log T₀) ^ 2) hxsq_2 hxsq_T (hβ32_of_e4 _ hxsq_e4))
        set V : ℕ := Nat.floor (Real.log G / (2 * k))
        have hV0_lt : s0V0 k T₀ < Real.log G / (2 * k) := by
          rw [lt_div_iff₀ (by positivity)]
          have := Real.log_lt_log (Real.exp_pos _) hGsm
          rwa [Real.log_exp, mul_comm] at this
        have hVmax_ge : Real.log G / (2 * k) ≤ s0VMax C_sl T₀ := by
          rw [div_le_iff₀ (by positivity)]
          have := Real.log_le_log hG_pos hG_Vmax
          rwa [Real.log_exp, mul_comm] at this
        have hV_in : V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊ :=
          Finset.mem_Icc.mpr ⟨Nat.floor_mono hV0_lt.le,
            (Nat.floor_mono hVmax_ge).trans (Nat.floor_le_ceil _)⟩
        have hG_lo : Real.exp (2 * k * (V : ℝ)) ≤ G := by
          have h1 : (V : ℝ) ≤ Real.log G / (2 * k) := Nat.floor_le (by
            have : 0 ≤ s0V0 k T₀ := by unfold s0V0; positivity
            linarith)
          have h2 : 2 * k * (V : ℝ) ≤ Real.log G := by
            have := (le_div_iff₀ (by positivity : 0 < 2 * k)).mp h1; linarith
          calc Real.exp (2 * k * (V : ℝ)) ≤ Real.exp (Real.log G) := Real.exp_le_exp.mpr h2
            _ = G := Real.exp_log hG_pos
        have hG_hi : G ≤ Real.exp (2 * k * ((V : ℝ) + 1)) := by
          have h1 : Real.log G / (2 * k) < (V : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : Real.log G ≤ 2 * k * ((V : ℝ) + 1) := by
            have := (div_lt_iff₀ (by positivity : 0 < 2 * k)).mp h1; linarith
          calc G = Real.exp (Real.log G) := (Real.exp_log hG_pos).symm
            _ ≤ Real.exp (2 * k * ((V : ℝ) + 1)) := Real.exp_le_exp.mpr h2
        have hV_ge_half : s0V0 k T₀ / 2 ≤ (V : ℝ) := by
          have h1 : s0V0 k T₀ < (V : ℝ) + 1 := hV0_lt.trans (Nat.lt_floor_add_one _)
          have h2 : (1000 : ℝ) ≤ s0V0 k T₀ / 2 := le_trans (le_max_left _ _) hL.hV0_big
          linarith
        have hV_ge_all : max 1000 (4 * (6 + C_maj)) ≤ (V : ℝ) :=
          le_trans (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hL.hV0_big.trans hV_ge_half)
        have hV_160 : 160 * C_sl ≤ (V : ℝ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hL.hV0_big.trans hV_ge_half)
        have hxV_e4 : Real.exp 4 ≤ s0Cutoff C_sl T₀ V := by
          unfold s0Cutoff
          rw [Real.rpow_def_of_pos hT_pos]
          apply Real.exp_le_exp.mpr
          have hV_le : (V : ℝ) ≤ s0VMax C_sl T₀ + 2 := by
            have h1 : (V : ℝ) ≤ Real.log G / (2 * k) := Nat.floor_le (by linarith [show 0 ≤ s0V0 k T₀ by unfold s0V0; positivity])
            linarith
          have hV_pos : (0 : ℝ) < (V : ℝ) := by linarith
          have hlogT_nn : 0 ≤ Real.log T₀ := Real.log_nonneg hT1
          have hstep : 4 * C_sl * Real.log T₀ / (s0VMax C_sl T₀ + 2) ≤ 4 * C_sl * Real.log T₀ / (V : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hV_pos hV_le
          have hrew : Real.log T₀ * (4 * C_sl / (V : ℝ)) = 4 * C_sl * Real.log T₀ / (V : ℝ) := by ring
          linarith [hL.hVmax_cut]
        have hxV_2 : 2 ≤ s0Cutoff C_sl T₀ V := by
          have : (2 : ℝ) ≤ Real.exp 4 := by
            calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
          linarith
        have hxV_T : s0Cutoff C_sl T₀ V ≤ T₀ := by
          unfold s0Cutoff
          have h1 : 4 * C_sl / (V : ℝ) ≤ 1 := by
            have hV_pos : (0 : ℝ) < (V : ℝ) := by linarith
            rw [div_le_one hV_pos]; linarith
          calc T₀ ^ (4 * C_sl / (V : ℝ)) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 h1
            _ = T₀ := Real.rpow_one T₀
        have hs0_pt := s0_large_pointwise hk hCsl hL.hT_ee1 hV_ge_all hV_160 hxV_2 hxV_T hα0 hG_lo hG_hi
          (hBFH (s0Cutoff C_sl T₀ V) hxV_2 hxV_T (hβ32_of_e4 _ hxV_e4))
        have hsingle := Finset.single_le_sum (f := fun W : ℕ =>
          Real.exp (2 * k * ((W : ℝ) + 1)) *
            (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ W⌋₊ ^ s0Power C_sl W)
                (blockHomCoeff (s0PrimeBlock C_sl T₀ W) (s0Power C_sl W) (ccPrimeCoeff (s0Cutoff C_sl T₀ W) α)) s‖ ^ 2 /
                ((W : ℝ) / 4) ^ (2 * s0Power C_sl W) +
             ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ W⌋₊ ^ s0Power C_sl W)
                (sqHomCoeff (s0SqTailBlock C_sl T₀ W) (s0Power C_sl W) (ccPrimeSqCoeff (s0Cutoff C_sl T₀ W) α)) s‖ ^ 2 /
                ((W : ℝ) / 8) ^ (2 * s0Power C_sl W)))
          (fun _ _ => mul_nonneg (Real.exp_pos _).le
            (add_nonneg (div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))
              (div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)))) hV_in
        unfold harperMajorantTotal; linarith
    · -- `1 ≤ j < I`: `S_hol(j, ℓ_bad)`! Every `i ≤ j - 1` is good at `ℓ = j - 1`!
      have hj1 : 1 ≤ j := by omega
      have hgood_prev : ∀ i ≤ j - 1, ‖harperF T₀ α (j - 1) i s‖ ≤ harperA T₀ i := by
        intro i hi; by_contra hgt; push Not at hgt
        have hi_mem : i ∈ BadJ := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), j - 1, Finset.mem_Ico.mpr ⟨hi, by omega⟩, hgt⟩
        have hmin := Finset.min'_le BadJ i hi_mem
        omega
      have h1 := hBFH_at_ℓ (j - 1) (by omega) hgood_prev
      have hA_pos : 0 < harperA T₀ j := Real.rpow_pos_of_pos (harperBeta_pos hL.hT_ee1 j) _
      have hrat : 1 ≤ ‖harperF T₀ α ℓ_bad j s‖ ^ (2 * harperM T₀ j) / (harperA T₀ j) ^ (2 * harperM T₀ j) :=
        (one_le_div (pow_pos hA_pos _)).mpr (pow_le_pow_left₀ hA_pos.le hfail_j.le _)
      have hterm_j : G ≤ Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
          (‖harperF T₀ α ℓ_bad j s‖ ^ (2 * harperM T₀ j) / (harperA T₀ j) ^ (2 * harperM T₀ j)) *
          harperSqMajorantAt k T₀ α (j - 1) t := by
        calc G ≤ Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) * 1 *
              harperSqMajorantAt k T₀ α (j - 1) t := by rw [mul_one]; exact h1
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le)
              (harperSqMajorantAt_nonneg hT1 _ t)
      have hinner := Finset.single_le_sum (f := fun ℓ =>
        Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
          (‖harperF T₀ α ℓ j s‖ ^ (2 * harperM T₀ j) / (harperA T₀ j) ^ (2 * harperM T₀ j)) *
          harperSqMajorantAt k T₀ α (j - 1) t)
        (fun _ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (norm_nonneg _) _)
          (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))) (harperSqMajorantAt_nonneg hT1 _ t)) hℓ_bad
      have houter := Finset.single_le_sum (f := fun j' => ∑ ℓ ∈ Finset.Ico j' I,
        Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j' - 1))) *
          (‖harperF T₀ α ℓ j' s‖ ^ (2 * harperM T₀ j') / (harperA T₀ j') ^ (2 * harperM T₀ j')) *
          harperSqMajorantAt k T₀ α (j' - 1) t)
        (fun j' _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (div_nonneg (pow_nonneg (norm_nonneg _) _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)))
          (harperSqMajorantAt_nonneg hT1 _ t)) (Finset.mem_Ico.mpr ⟨hj1, hj_lt⟩)
      unfold harperMajorantTotal; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `harperMajorantTotal` is continuous and nonnegative for `T₀ = exp (exp 2)`. -/
example :
    Continuous (harperMajorantTotal 1 1 1 (Real.exp (Real.exp 2)) 0) ∧
    0 ≤ harperMajorantTotal 1 1 1 (Real.exp (Real.exp 2)) 0 0 :=
  ⟨continuous_harperMajorantTotal 1 1 1 _ 0,
   harperMajorantTotal_nonneg (by
     have : (1 : ℝ) < Real.exp (Real.exp 2) := Real.one_lt_exp_iff.mpr (Real.exp_pos 2)
     linarith) 0⟩

end HardGapBarrier1.HarperComb
