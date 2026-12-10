/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PeriodicCombPart1D
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart2F
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Track 3B — Comb `HarperMeasureModel` & Contour-Shift Integral (`T3B_PeriodicCombPart2`)

1. `HarperMeasureModel.ofComb`: instantiates the abstract `HarperMeasureModel 1 C_sl T₀` for the
   no-cap `N̄`-periodic Fejér comb functional
   `f ↦ ∫_{T₀}^{2 T₀} (L_{T₀} / M) Φ_K(ξ, t) f(t) dt` uniformly over all `1 ≤ M ≤ T₀^{3/20}` and
   `T₀ ≥ combMinT0` satisfying `HarperLargeT 1 C_sl C_maj T₀`.
2. `harper_comb_majorant_bound`: applies `harper_master_integral_bound` to `HarperMeasureModel.ofComb`.
3. `integral_contour_weight_le`: exact contour-shift integral
   `∫_{0}^{1/4} (log T₀)^{-β α} α^{-1/2} dα ≤ √(π / (β log log T₀))` via Mathlib's
   `integral_gaussian_Ioi` and `integral_comp_rpow_Ioi_of_pos`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1 HardGapBarrier1.LandauGonek
  Foundations.LibANTGL1

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Helper Bounds for `harperM` and `sqSmallR` -/

private lemma harperM_le_block_prime {C_sl C_maj T₀ : ℝ} (hL : HarperLargeT 1 C_sl C_maj T₀)
    {j : ℕ} (hj1 : 1 ≤ j) {p : ℕ} (hp : p ∈ harperBlock T₀ j) :
    (harperM T₀ j : ℝ) ≤ (p : ℝ) := by
  have hT := hL.hT_ee1
  have hll_pos : 0 < Real.log (Real.log T₀) := by linarith [hL.hll_ge2]
  have hβ_ge : harperBeta T₀ 0 ≤ harperBeta T₀ j := by
    unfold harperBeta
    have hpow : (1 : ℝ) ≤ (20 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have : (20 : ℝ) ^ (0 : ℕ) = 1 := pow_zero _
    rw [this]; exact div_le_div_of_nonneg_right hpow (by positivity)
  have hM_le : (harperM T₀ j : ℝ) ≤ (Real.log (Real.log T₀)) ^ 2 / 40 := by
    unfold harperM
    refine (Nat.floor_le (div_nonneg zero_le_one (mul_nonneg (by norm_num) (harperBeta_pos hT j).le))).trans ?_
    calc 1 / (40 * harperBeta T₀ j) ≤ 1 / (40 * harperBeta T₀ 0) :=
          one_div_le_one_div_of_le (by linarith [harperBeta_pos hT 0]) (by linarith)
      _ = (Real.log (Real.log T₀)) ^ 2 / 40 := by unfold harperBeta; simp; ring
  have hx_le : harperCutoff T₀ 0 ≤ harperCutoff T₀ (j - 1) := harperCutoff_mono hT (Nat.zero_le _)
  have hp_gt : ⌊harperCutoff T₀ (j - 1)⌋₊ < p := by
    cases j with
    | zero => omega
    | succ j' =>
      simp only [harperBlock, Finset.mem_filter, Finset.mem_Ioc, Nat.add_sub_cancel] at hp ⊢
      exact hp.1.1
  have hp_ge : harperCutoff T₀ (j - 1) ≤ (p : ℝ) := by
    have hlt := Nat.lt_floor_add_one (harperCutoff T₀ (j - 1))
    have h1 : (⌊harperCutoff T₀ (j - 1)⌋₊ + 1 : ℕ) ≤ p := hp_gt
    have h2 : (⌊harperCutoff T₀ (j - 1)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
    linarith
  have hll_sq : 0 ≤ (Real.log (Real.log T₀)) ^ 2 := sq_nonneg _
  linarith [hL.hsq_lt_x0]

private lemma sqSmallR_le_two_pow {m : ℕ} (hm : sqStart 1 ≤ m) :
    (sqSmallR m : ℝ) ≤ (2 : ℝ) ^ m := by
  have hm8 : 8 ≤ m := le_trans (le_max_left _ _) hm
  have hm_r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
  have h1 : (sqSmallR m : ℝ) ≤ 2 * (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8) := by
    unfold sqSmallR
    have hlt := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8))).le
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8) := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  calc (sqSmallR m : ℝ) ≤ 2 * (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8) := h1
    _ = (2 : ℝ) ^ (1 + (5 : ℝ) * (m : ℝ) / 8) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2 : ℝ) ^ m := Real.rpow_natCast 2 m

private lemma harper_subblock_hasComb {C_sl C_maj T₀ α : ℝ} (hL : HarperLargeT 1 C_sl C_maj T₀)
    (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2) {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax 1 C_sl) T₀)
    {B : ℕ → Finset ℕ} (hBsub : ∀ i, B i ⊆ harperBlock T₀ i) :
    HasCombResonantBound (harperExpTotalLen 1 T₀ ℓ)
      (multiExpCoeff B 1 (harperR 1 T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1))
      (Real.exp (Real.log (logScale T₀ α) + 90)) := by
  have hT := hL.hT_ee1
  let B' : ℕ → Finset ℕ := fun i => if i < ℓ + 1 then B i else ∅
  have hB'_sub : ∀ i, B' i ⊆ harperBlock T₀ i := fun i => by
    dsimp only [B']; split_ifs
    · exact hBsub i
    · exact Finset.empty_subset _
  have hdj : ∀ i j, i ≠ j → Disjoint (B' i) (B' j) := fun i j hij =>
    (harperBlock_disjoint hT i j hij).mono (hB'_sub i) (hB'_sub j)
  have hc : ∀ i, ∀ p ∈ B' i, ‖ccPrimeCoeff (harperCutoff T₀ ℓ) α p‖ ≤ 1 := fun i p hp => by
    dsimp only [B'] at hp
    split_ifs at hp with hi
    · have hp_in : p ∈ (Finset.range (ℓ + 1)).biUnion (harperBlock T₀) :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hBsub i hp⟩
      rw [harperBlock_biUnion_eq hT ℓ] at hp_in
      have hmem := Finset.mem_filter.mp hp_in
      exact (norm_ccPrimeCoeff_le (hL.hcutoff_ge2 ℓ) hα0 hmem.2.two_le
        (Finset.mem_Icc.mp hmem.1).2).trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hmem.2.one_le) (by linarith))
    · exact absurd hp (Finset.notMem_empty _)
  have hXb : ∀ i n, isSmoothOn (B' i) n → n.primeFactorsList.length ≤ harperR 1 T₀ i →
      n ≤ harperExpBlockLen 1 T₀ i := fun i n hsm hlen => by
    have hsm' : isSmoothOn (harperBlock T₀ i) n := ⟨hsm.1, fun p hp => hB'_sub i (hsm.2 p hp)⟩
    have hn0 : n ≠ 0 := by have := hsm.1; omega
    have hmem : ∀ p ∈ n.primeFactorsList, p ≤ ⌊harperCutoff T₀ i⌋₊ := fun p hp => by
      have hpB := hsm'.2 p (List.mem_toFinset.mpr hp)
      have hp_in : p ∈ (Finset.range (i + 1)).biUnion (harperBlock T₀) :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hpB⟩
      rw [harperBlock_biUnion_eq hT i] at hp_in
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_in).1).2
    have hlist : ∀ l : List ℕ, (∀ p ∈ l, p ≤ ⌊harperCutoff T₀ i⌋₊) → l.prod ≤ ⌊harperCutoff T₀ i⌋₊ ^ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.prod_cons, List.length_cons, pow_succ']
        exact Nat.mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (by simp [hp]))
    have hle := hlist n.primeFactorsList hmem
    rw [Nat.prod_primeFactorsList hn0] at hle
    exact hle.trans (Nat.pow_le_pow_right (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 i])) hlen)
  have hbase := hasCombResonantBound_multiExpCoeff_one hdj hc hXb (ℓ + 1)
  have hcongr : multiExpCoeff B' 1 (harperR 1 T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1) =
      multiExpCoeff B 1 (harperR 1 T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1) :=
    multiExpCoeff_congr_lt 1 (harperR 1 T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α)
      (ℓ + 1) fun i hi => by simp only [B', hi, ↓reduceIte]
  rw [hcongr] at hbase
  have hd := harper_subblock_multiExp_diag_le one_pos hL hα0 hα_half hℓ (k' := 1) hBsub
  have hd' : dirichletPolyDiag (harperExpTotalLen 1 T₀ ℓ)
      (multiExpCoeff B 1 (harperR 1 T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1)) ≤
      Real.exp (Real.log (logScale T₀ α) + 90) := by
    simpa [harperExpTotalLen] using hd
  exact hbase.mono hd'

/-! ## 2. Comb `HarperMeasureModel` Constructor (`k = 1`) -/

/-- Instantiates `HarperMeasureModel 1 C_sl T₀` for the no-cap `N̄`-periodic Fejér comb integral
`f ↦ ∫_{T₀}^{2 T₀} (L_{T₀} / M) Φ_K(ξ, t) f(t) dt` uniformly over `1 ≤ M ≤ T₀^{3/20}`. -/
def HarperMeasureModel.ofComb {C_sl C_maj T₀ M C_mv : ℝ}
    (hT_comb : combMinT0 ≤ T₀) (hL : HarperLargeT 1 C_sl C_maj T₀)
    (hM1 : 1 ≤ M) (hM_le : M ≤ T₀ ^ (3 / 20 : ℝ))
    (hC_mv : 0 < C_mv)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ) (T : ℝ), 1 ≤ X → 0 < T →
      ∫ t in Set.Icc T (2 * T), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (T + C_mv * (X : ℝ)) * dirichletPolyDiag X a) :
    HarperMeasureModel 1 C_sl T₀ where
  eval := fun f => ∫ t in Set.Icc T₀ (2 * T₀),
    (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t * f t
  eval_unw := fun f => ∫ t in Set.Icc T₀ (2 * T₀), f t
  W := T₀ * (1 + Real.log T₀ / M)
  hW_pos := by
    have hTpos : 0 < T₀ := lt_trans (Real.exp_pos _) hL.hT_ee1
    have hlog_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1), hL.hT_ee1])
    positivity
  W_unw := T₀
  hW_unw_pos := lt_trans (Real.exp_pos _) hL.hT_ee1
  hW_le := by
    have hTpos : 0 < T₀ := lt_trans (Real.exp_pos _) hL.hT_ee1
    have hlog_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1), hL.hT_ee1])
    have : 0 ≤ Real.log T₀ / M := div_nonneg hlog_nn (by linarith)
    nlinarith
  C_mom := max 2880 (1 + C_mv)
  hC_mom_pos := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  eval_nonneg := fun f _ hf =>
    MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t _ =>
      mul_nonneg (mul_nonneg (div_nonneg (cutLogT_pos hL.hT_ee1).le (by linarith))
        (fejerComb_nonneg _ _ t)) (hf t)
  eval_unw_nonneg := fun f _ hf => MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t _ => hf t
  eval_mono := fun f g hf hg hfg => by
    have hw_cont : Continuous (fun t => (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t) :=
      continuous_const.mul (continuous_fejerComb _ _)
    exact MeasureTheory.setIntegral_mono_on (hw_cont.mul hf).continuousOn.integrableOn_Icc
      (hw_cont.mul hg).continuousOn.integrableOn_Icc measurableSet_Icc fun t _ =>
      mul_le_mul_of_nonneg_left (hfg t) (mul_nonneg (div_nonneg (cutLogT_pos hL.hT_ee1).le (by linarith))
        (fejerComb_nonneg _ _ t))
  eval_add := fun f g hf hg => by
    have hw_cont : Continuous (fun t => (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t) :=
      continuous_const.mul (continuous_fejerComb _ _)
    have hf' : IntegrableOn (fun t => (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t * f t)
        (Set.Icc T₀ (2 * T₀)) := (hw_cont.mul hf).continuousOn.integrableOn_Icc
    have hg' : IntegrableOn (fun t => (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t * g t)
        (Set.Icc T₀ (2 * T₀)) := (hw_cont.mul hg).continuousOn.integrableOn_Icc
    have heq : (fun t => (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t * (f t + g t)) =
        (fun t => (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t * f t +
          (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t * g t) := funext fun t => by ring
    rw [heq, MeasureTheory.integral_add hf' hg']
  eval_smul := fun c f _ _ => by
    have heq : (fun t => (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t * (c * f t)) =
        (fun t => c * ((cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t * f t)) :=
      funext fun t => by ring
    rw [heq, MeasureTheory.integral_const_mul]
  eval_le_log_unw := fun f hf hf_nn => by
    have hw_cont : Continuous (fun t => (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t) :=
      continuous_const.mul (continuous_fejerComb _ _)
    have hw_le : ∀ t, (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t ≤ Real.log T₀ := fun t => by
      have hK1 := combOrder_pos M
      have hK_le := combOrder_le hM1
      calc (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t
          ≤ (cutLogT T₀ / M) * (combOrder M : ℝ) :=
            mul_le_mul_of_nonneg_left (fejerComb_le hK1 _ t) (div_nonneg (cutLogT_pos hL.hT_ee1).le (by linarith))
        _ ≤ (cutLogT T₀ / M) * M :=
            mul_le_mul_of_nonneg_left hK_le (div_nonneg (cutLogT_pos hL.hT_ee1).le (by linarith))
        _ = cutLogT T₀ := div_mul_cancel₀ _ (by linarith)
        _ ≤ Real.log T₀ := cutLogT_le_log hL.hT_ee1
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_mono_on (hw_cont.mul hf).continuousOn.integrableOn_Icc
      (continuous_const.mul hf).continuousOn.integrableOn_Icc measurableSet_Icc fun t _ =>
      mul_le_mul_of_nonneg_right (hw_le t) (hf_nn t)
  eval_unw_cs := fun f g hf hg hf_nn hg_nn =>
    integral_mul_le_sqrt_mul_sqrt measurableSet_Icc (fun t _ => hf_nn t) (fun t _ => hg_nn t)
      ((hf.pow 2).continuousOn.integrableOn_Icc) ((hg.pow 2).continuousOn.integrableOn_Icc)
      ((hf.mul hg).continuousOn.integrableOn_Icc)
  eval_unw_poly := fun X a hX hXlen _ _ => by
    have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hL.hT_ee1
    have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1), hL.hT_ee1]
    have hXT : (X : ℝ) ≤ T₀ := hXlen.trans (by
      calc T₀ ^ (3 / 20 : ℝ) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
        _ = T₀ := Real.rpow_one T₀)
    calc ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
        ≤ (T₀ + C_mv * (X : ℝ)) * dirichletPolyDiag X a := hmv X a T₀ (by omega) hT_pos
      _ ≤ ((1 + C_mv) * T₀) * dirichletPolyDiag X a :=
          mul_le_mul_of_nonneg_right (by nlinarith) (dirichletPolyDiag_nonneg X a)
      _ ≤ max 2880 (1 + C_mv) * T₀ * dirichletPolyDiag X a := by
          refine mul_le_mul_of_nonneg_right ?_ (dirichletPolyDiag_nonneg X a)
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hT_pos.le
  eval_exp_poly := fun α hα0 hα_half ℓ hℓ => by
    have hT := hL.hT_ee1
    have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
    have hlen : (harperExpTotalLen 1 T₀ ℓ : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) :=
      (harper_multiExpLen_le one_pos hT hL.hbm_ll hℓ).trans
        (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
    have hres : HasCombResonantBound (harperExpTotalLen 1 T₀ ℓ) (harperExpCoeff 1 T₀ α ℓ)
        (Real.exp (Real.log (logScale T₀ α) + 90)) :=
      harper_subblock_hasComb hL hα0 hα_half hℓ (fun _ => Finset.Subset.rfl)
    have hmv_comb := comb_weighted_dirichlet_moment hT_comb hM1 hM_le hlen hres
    have hW_nn : 0 ≤ T₀ * (1 + Real.log T₀ / M) := by
      have hTpos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
      have hlog_nn : 0 ≤ Real.log T₀ := Real.log_nonneg hT1
      positivity
    refine hmv_comb.trans ?_
    rw [one_pow, one_mul, mul_assoc (2880 : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn) (Real.exp_pos _).le
  eval_exp_sq_poly := fun α hα0 hα_half ℓ hℓ m hm_lo hm_hi => by
    have hT := hL.hT_ee1
    have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
    have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
    have hm_split : m ≤ sqSplitIdx T₀ := hm_hi.trans (min_le_left _ _)
    have hm8 : 8 ≤ m := le_trans (le_max_left _ _) hm_lo
    let X₁ := harperExpTotalLen 1 T₀ ℓ
    let X₂ := (2 ^ (2 * (m + 1))) ^ sqSmallR m
    have hlen : ((X₁ * X₂ : ℕ) : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) := by
      rw [Nat.cast_mul]
      calc (X₁ : ℝ) * (X₂ : ℝ) ≤ T₀ ^ (1 / 100 : ℝ) * T₀ ^ (1 / 25 : ℝ) :=
            mul_le_mul (harper_multiExpLen_le one_pos hT hL.hbm_ll hℓ)
              (sqSmallLen_le hT hL.hll3_logT hm8 (pow_two_le_ll_sq_of_le_split hL hm_split))
              (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
        _ = T₀ ^ ((1 / 100 : ℝ) + 1 / 25) := (Real.rpow_add hT_pos _ _).symm
        _ ≤ T₀ ^ (3 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    have hBsub : ∀ i, harperBlockAbove T₀ (2 ^ (m + 1)) i ⊆ harperBlock T₀ i := fun _ => Finset.filter_subset _ _
    have hdj : Disjoint ((Finset.range (ℓ + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1))))
        (sqShell (harperCutoff T₀ ℓ) m) :=
      harperBlockAbove_disjoint_sqShell T₀ (harperCutoff T₀ ℓ) ℓ m
    have hsm1 : ∀ n, ¬isSmoothOn ((Finset.range (ℓ + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1)))) n →
        harperExpAboveCoeff 1 T₀ α ℓ m n = 0 :=
      multiExpCoeff_smooth (harperBlockAbove T₀ (2 ^ (m + 1))) 1 (harperR 1 T₀)
        (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1)
    have hsm2 := sqHomCoeff_smooth (sqShell (harperCutoff T₀ ℓ) m) (sqSmallR m)
      (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α)
    have htr1 : ∀ n, X₁ < n → harperExpAboveCoeff 1 T₀ α ℓ m n = 0 :=
      harper_subblock_multiExp_trunc hL 1 α ℓ hBsub
    have htr2 := harper_sqShell_trunc (harperCutoff T₀ ℓ) m (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α)
    have hres1 := harper_subblock_hasComb hL hα0 hα_half hℓ hBsub
    have hres2 : HasCombResonantBound X₂
        (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α))
        ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m) := by
      refine hasCombResonantBound_sqHomCoeff (fun p hp => (Finset.mem_filter.mp hp).2) ?_ ?_
        (sqSmallR_le_two_pow hm_lo) ?_ (sqShell_diag_le (hL.hcutoff_ge2 ℓ) hα0 m)
      · intro q hq hql
        have hq0 : q ≠ 0 := by have := hq.1; omega
        have hlist : ∀ l : List ℕ, (∀ p ∈ l, p ≤ 2 ^ (m + 1)) → l.prod ≤ (2 ^ (m + 1)) ^ l.length := by
          intro l hl; induction l with
          | nil => simp
          | cons a t ih => rw [List.prod_cons, List.length_cons, pow_succ']; exact Nat.mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (by simp [hp]))
        have hle := hlist q.primeFactorsList fun p hp =>
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hq.2 p (List.mem_toFinset.mpr hp))).1).2.trans (min_le_left _ _)
        rw [Nat.prod_primeFactorsList hq0] at hle
        have hqle : q ≤ (2 ^ (m + 1)) ^ sqSmallR m := hle.trans (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by norm_num)) hql)
        calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ sqSmallR m) ^ 2 := Nat.pow_le_pow_left hqle 2
          _ = X₂ := by simp only [X₂, ← pow_mul]; congr 1; ring
      · intro p hp
        have hmem := Finset.mem_filter.mp hp
        exact (norm_ccPrimeSqCoeff_le (hL.hcutoff_ge2 ℓ) hα0 hmem.2.two_le
          ((Finset.mem_Ioc.mp hmem.1).2.trans (min_le_right _ _))).trans (by norm_num)
      · intro p hp; exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
    have hconv := hasCombResonantBound_dirichletConv hdj hsm1 hsm2 htr1 htr2 hres1 hres2
    have hmv_comb := comb_weighted_dirichlet_moment hT_comb hM1 hM_le hlen hconv
    have hW_nn : 0 ≤ T₀ * (1 + Real.log T₀ / M) := by
      have hlog_nn : 0 ≤ Real.log T₀ := Real.log_nonneg hT1; positivity
    refine hmv_comb.trans ?_
    have h1 : 2880 * T₀ * (1 + Real.log T₀ / M) *
        (Real.exp (Real.log (logScale T₀ α) + 90) *
          ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) ≤
        max 2880 (1 + C_mv) * (T₀ * (1 + Real.log T₀ / M)) *
          (Real.exp (Real.log (logScale T₀ α) + 90) *
            ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) := by
      rw [mul_assoc (2880 : ℝ) T₀]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn) (by positivity)
    exact h1.trans_eq (by rw [one_pow, one_mul]; ring)
  eval_exp_bad_poly := fun α hα0 hα_half j ℓ_bad hj1 hjℓ hℓ_bad => by
    have hT := hL.hT_ee1
    have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
    have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
    have hj_lt : j < harperI (harperBetaMax 1 C_sl) T₀ := lt_of_le_of_lt hjℓ hℓ_bad
    have hjm1_lt : j - 1 < harperI (harperBetaMax 1 C_sl) T₀ := lt_of_le_of_lt (Nat.sub_le j 1) hj_lt
    let X₁ := harperExpTotalLen 1 T₀ (j - 1)
    let X₂ := ⌊harperCutoff T₀ j⌋₊ ^ harperM T₀ j
    have hlen : ((X₁ * X₂ : ℕ) : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) := by
      rw [Nat.cast_mul]
      calc (X₁ : ℝ) * (X₂ : ℝ) ≤ T₀ ^ (1 / 100 : ℝ) * T₀ ^ (1 / 20 : ℝ) :=
            mul_le_mul (harper_multiExpLen_le one_pos hT hL.hbm_ll hjm1_lt)
              (harper_badBlock_len_le hT j (hL.hcutoff_ge2 j))
              (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
        _ = T₀ ^ ((1 / 100 : ℝ) + 1 / 20) := (Real.rpow_add hT_pos _ _).symm
        _ ≤ T₀ ^ (3 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    have hdj : Disjoint ((Finset.range (j - 1 + 1)).biUnion (harperBlock T₀)) (harperBlock T₀ j) := by
      rw [show j - 1 + 1 = j by omega]; exact harper_prev_disjoint_block hL hj1
    have hsm1 : ∀ n, ¬isSmoothOn ((Finset.range (j - 1 + 1)).biUnion (harperBlock T₀)) n →
        harperExpCoeff 1 T₀ α (j - 1) n = 0 :=
      multiExpCoeff_smooth (harperBlock T₀) 1 (harperR 1 T₀) (ccPrimeCoeff (harperCutoff T₀ (j - 1)) α) (j - 1 + 1)
    have hsm2 := blockHomCoeff_smooth (harperBlock T₀ j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)
    have htr1 : ∀ n, X₁ < n → harperExpCoeff 1 T₀ α (j - 1) n = 0 :=
      harper_subblock_multiExp_trunc hL 1 α (j - 1) fun _ => Finset.Subset.rfl
    have htr2 := harper_badBlock_trunc j (hL.hcutoff_ge2 j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)
    have hres1 := harper_subblock_hasComb hL hα0 hα_half hjm1_lt (fun _ => Finset.Subset.rfl)
    have hres2 : HasCombResonantBound X₂
        (blockHomCoeff (harperBlock T₀ j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α))
        ((Nat.factorial (harperM T₀ j) : ℝ) * (10 : ℝ) ^ harperM T₀ j) := by
      refine hasCombResonantBound_blockHomCoeff (harperBlock_prime T₀ j) (by norm_num : (1 : ℝ) ≤ 10) ?_ ?_
        (fun p hp => harperM_le_block_prime hL hj1 hp)
        (harper_block_diag_single_le hT hL.hx0_e8 hα0 hj1 hjℓ)
      · intro n hn hlen
        have hn0 : n ≠ 0 := by have := hn.1; omega
        have hlist : ∀ l : List ℕ, (∀ p ∈ l, p ≤ ⌊harperCutoff T₀ j⌋₊) → l.prod ≤ ⌊harperCutoff T₀ j⌋₊ ^ l.length := by
          intro l hl; induction l with
          | nil => simp
          | cons a t ih => rw [List.prod_cons, List.length_cons, pow_succ']; exact Nat.mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (by simp [hp]))
        have hle := hlist n.primeFactorsList fun p hp => by
          have hp_in : p ∈ (Finset.range (j + 1)).biUnion (harperBlock T₀) :=
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), hn.2 p (List.mem_toFinset.mpr hp)⟩
          rw [harperBlock_biUnion_eq hT j] at hp_in
          exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_in).1).2
        rw [Nat.prod_primeFactorsList hn0] at hle
        exact hle.trans (Nat.pow_le_pow_right (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 j])) hlen)
      · intro p hp
        have hp_in : p ∈ (Finset.range (ℓ_bad + 1)).biUnion (harperBlock T₀) :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hp⟩
        rw [harperBlock_biUnion_eq hT ℓ_bad] at hp_in
        have hmem := Finset.mem_filter.mp hp_in
        exact (norm_ccPrimeCoeff_le (hL.hcutoff_ge2 ℓ_bad) hα0 hmem.2.two_le
          (Finset.mem_Icc.mp hmem.1).2).trans
          (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hmem.2.one_le) (by linarith))
    have hconv := hasCombResonantBound_dirichletConv hdj hsm1 hsm2 htr1 htr2 hres1 hres2
    have hmv_comb := comb_weighted_dirichlet_moment hT_comb hM1 hM_le hlen hconv
    have hW_nn : 0 ≤ T₀ * (1 + Real.log T₀ / M) := by
      have hlog_nn : 0 ≤ Real.log T₀ := Real.log_nonneg hT1; positivity
    refine hmv_comb.trans ?_
    have h1 : 2880 * T₀ * (1 + Real.log T₀ / M) *
        (Real.exp (Real.log (logScale T₀ α) + 90) *
          ((Nat.factorial (harperM T₀ j) : ℝ) * (10 : ℝ) ^ harperM T₀ j)) ≤
        max 2880 (1 + C_mv) * (T₀ * (1 + Real.log T₀ / M)) *
          (Real.exp (Real.log (logScale T₀ α) + 90) *
            ((Nat.factorial (harperM T₀ j) : ℝ) * (10 : ℝ) ^ harperM T₀ j)) := by
      rw [mul_assoc (2880 : ℝ) T₀]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn) (by positivity)
    exact h1.trans_eq (by rw [one_pow, one_mul]; ring)
  eval_exp_bad_sq_poly := fun α hα0 hα_half j ℓ_bad hj1 hjℓ hℓ_bad m hm_lo hm_hi => by
    have hT := hL.hT_ee1
    have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
    have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
    have hj_lt : j < harperI (harperBetaMax 1 C_sl) T₀ := lt_of_le_of_lt hjℓ hℓ_bad
    have hjm1_lt : j - 1 < harperI (harperBetaMax 1 C_sl) T₀ := lt_of_le_of_lt (Nat.sub_le j 1) hj_lt
    have hm_split : m ≤ sqSplitIdx T₀ := hm_hi.trans (min_le_left _ _)
    have hm8 : 8 ≤ m := le_trans (le_max_left _ _) hm_lo
    let X₁ := harperExpTotalLen 1 T₀ (j - 1)
    let X₂ := (2 ^ (2 * (m + 1))) ^ sqSmallR m
    let X₃ := ⌊harperCutoff T₀ j⌋₊ ^ harperM T₀ j
    have hlen : (((X₁ * X₂) * X₃ : ℕ) : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) := by
      rw [nat_cast_mul3]
      calc (X₁ : ℝ) * (X₂ : ℝ) * (X₃ : ℝ)
          ≤ T₀ ^ (1 / 100 : ℝ) * T₀ ^ (1 / 25 : ℝ) * T₀ ^ (1 / 20 : ℝ) :=
            mul_le_mul (mul_le_mul (harper_multiExpLen_le one_pos hT hL.hbm_ll hjm1_lt)
                (sqSmallLen_le hT hL.hll3_logT hm8 (pow_two_le_ll_sq_of_le_split hL hm_split))
                (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _))
              (harper_badBlock_len_le hT j (hL.hcutoff_ge2 j))
              (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg hT_pos.le _))
        _ = T₀ ^ ((1 / 100 : ℝ) + 1 / 25 + 1 / 20) := by
            rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
        _ ≤ T₀ ^ (3 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    have hBsub : ∀ i, harperBlockAbove T₀ (2 ^ (m + 1)) i ⊆ harperBlock T₀ i := fun _ => Finset.filter_subset _ _
    have hdj12 := harperBlockAbove_disjoint_sqShell T₀ (harperCutoff T₀ (j - 1)) (j - 1) m
    have hdj13 : Disjoint ((Finset.range (j - 1 + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1)))) (harperBlock T₀ j) := by
      rw [show j - 1 + 1 = j by omega]
      refine Disjoint.mono_left ?_ (harper_prev_disjoint_block hL hj1)
      intro p hp; obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨i, hi, hBsub i hpi⟩
    have hdj123 : Disjoint (((Finset.range (j - 1 + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1)))) ∪
        sqShell (harperCutoff T₀ (j - 1)) m) (harperBlock T₀ j) :=
      Finset.disjoint_union_left.mpr ⟨hdj13, harper_sqShell_disjoint_block hL hj1 hm_split _⟩
    have hsm1 : ∀ n, ¬isSmoothOn ((Finset.range (j - 1 + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1)))) n →
        harperExpAboveCoeff 1 T₀ α (j - 1) m n = 0 :=
      multiExpCoeff_smooth (harperBlockAbove T₀ (2 ^ (m + 1))) 1 (harperR 1 T₀)
        (ccPrimeCoeff (harperCutoff T₀ (j - 1)) α) (j - 1 + 1)
    have hsm2 := sqHomCoeff_smooth (sqShell (harperCutoff T₀ (j - 1)) m) (sqSmallR m)
      (ccPrimeSqCoeff (harperCutoff T₀ (j - 1)) α)
    have hsm12 := dirichletConv_smooth hsm1 hsm2
    have hsm3 := blockHomCoeff_smooth (harperBlock T₀ j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)
    have htr1 : ∀ n, X₁ < n → harperExpAboveCoeff 1 T₀ α (j - 1) m n = 0 :=
      harper_subblock_multiExp_trunc hL 1 α (j - 1) hBsub
    have htr2 := harper_sqShell_trunc (harperCutoff T₀ (j - 1)) m (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ (j - 1)) α)
    have htr3 := harper_badBlock_trunc j (hL.hcutoff_ge2 j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α)
    have hres1 := harper_subblock_hasComb hL hα0 hα_half hjm1_lt hBsub
    have hres2 : HasCombResonantBound X₂
        (sqHomCoeff (sqShell (harperCutoff T₀ (j - 1)) m) (sqSmallR m) (ccPrimeSqCoeff (harperCutoff T₀ (j - 1)) α))
        ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m) := by
      refine hasCombResonantBound_sqHomCoeff (fun p hp => (Finset.mem_filter.mp hp).2) ?_ ?_
        (sqSmallR_le_two_pow hm_lo) ?_ (sqShell_diag_le (hL.hcutoff_ge2 (j - 1)) hα0 m)
      · intro q hq hql
        have hq0 : q ≠ 0 := by have := hq.1; omega
        have hlist : ∀ l : List ℕ, (∀ p ∈ l, p ≤ 2 ^ (m + 1)) → l.prod ≤ (2 ^ (m + 1)) ^ l.length := by
          intro l hl; induction l with
          | nil => simp
          | cons a t ih => rw [List.prod_cons, List.length_cons, pow_succ']; exact Nat.mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (by simp [hp]))
        have hle := hlist q.primeFactorsList fun p hp =>
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hq.2 p (List.mem_toFinset.mpr hp))).1).2.trans (min_le_left _ _)
        rw [Nat.prod_primeFactorsList hq0] at hle
        have hqle : q ≤ (2 ^ (m + 1)) ^ sqSmallR m := hle.trans (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by norm_num)) hql)
        calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ sqSmallR m) ^ 2 := Nat.pow_le_pow_left hqle 2
          _ = X₂ := by simp only [X₂, ← pow_mul]; congr 1; ring
      · intro p hp
        have hmem := Finset.mem_filter.mp hp
        exact (norm_ccPrimeSqCoeff_le (hL.hcutoff_ge2 (j - 1)) hα0 hmem.2.two_le
          ((Finset.mem_Ioc.mp hmem.1).2.trans (min_le_right _ _))).trans (by norm_num)
      · intro p hp; exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
    have hres3 : HasCombResonantBound X₃
        (blockHomCoeff (harperBlock T₀ j) (harperM T₀ j) (ccPrimeCoeff (harperCutoff T₀ ℓ_bad) α))
        ((Nat.factorial (harperM T₀ j) : ℝ) * (10 : ℝ) ^ harperM T₀ j) := by
      refine hasCombResonantBound_blockHomCoeff (harperBlock_prime T₀ j) (by norm_num : (1 : ℝ) ≤ 10) ?_ ?_
        (fun p hp => harperM_le_block_prime hL hj1 hp)
        (harper_block_diag_single_le hT hL.hx0_e8 hα0 hj1 hjℓ)
      · intro n hn hlen
        have hn0 : n ≠ 0 := by have := hn.1; omega
        have hlist : ∀ l : List ℕ, (∀ p ∈ l, p ≤ ⌊harperCutoff T₀ j⌋₊) → l.prod ≤ ⌊harperCutoff T₀ j⌋₊ ^ l.length := by
          intro l hl; induction l with
          | nil => simp
          | cons a t ih => rw [List.prod_cons, List.length_cons, pow_succ']; exact Nat.mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (by simp [hp]))
        have hle := hlist n.primeFactorsList fun p hp => by
          have hp_in : p ∈ (Finset.range (j + 1)).biUnion (harperBlock T₀) :=
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), hn.2 p (List.mem_toFinset.mpr hp)⟩
          rw [harperBlock_biUnion_eq hT j] at hp_in
          exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_in).1).2
        rw [Nat.prod_primeFactorsList hn0] at hle
        exact hle.trans (Nat.pow_le_pow_right (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 j])) hlen)
      · intro p hp
        have hp_in : p ∈ (Finset.range (ℓ_bad + 1)).biUnion (harperBlock T₀) :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hp⟩
        rw [harperBlock_biUnion_eq hT ℓ_bad] at hp_in
        have hmem := Finset.mem_filter.mp hp_in
        exact (norm_ccPrimeCoeff_le (hL.hcutoff_ge2 ℓ_bad) hα0 hmem.2.two_le
          (Finset.mem_Icc.mp hmem.1).2).trans
          (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hmem.2.one_le) (by linarith))
    have hconv12 := hasCombResonantBound_dirichletConv hdj12 hsm1 hsm2 htr1 htr2 hres1 hres2
    have hconv123 := hasCombResonantBound_dirichletConv hdj123 hsm12 hsm3 (dirichletConv_trunc htr1 htr2) htr3 hconv12 hres3
    have hmv_comb := comb_weighted_dirichlet_moment hT_comb hM1 hM_le hlen hconv123
    have hW_nn : 0 ≤ T₀ * (1 + Real.log T₀ / M) := by
      have hlog_nn : 0 ≤ Real.log T₀ := Real.log_nonneg hT1; positivity
    refine hmv_comb.trans ?_
    have h1 : 2880 * T₀ * (1 + Real.log T₀ / M) *
        ((Real.exp (Real.log (logScale T₀ α) + 90) *
          ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) *
          ((Nat.factorial (harperM T₀ j) : ℝ) * (10 : ℝ) ^ harperM T₀ j)) ≤
        max 2880 (1 + C_mv) * (T₀ * (1 + Real.log T₀ / M)) *
          ((Real.exp (Real.log (logScale T₀ α) + 90) *
            ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) *
            ((Nat.factorial (harperM T₀ j) : ℝ) * (10 : ℝ) ^ harperM T₀ j)) := by
      rw [mul_assoc (2880 : ℝ) T₀]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn) (by positivity)
    exact h1.trans_eq (by rw [one_pow, one_mul]; ring)

/-! ## 3. Comb Majorant Bound & Exact Contour-Shift Integral -/

/-- Comb-weighted Harper master bound (`k = 1`) for `α ∈ [0, 1/2]` and `1 ≤ M ≤ T₀^{3/20}`. -/
theorem harper_comb_majorant_bound {C_sl C_maj T₀ M C_mv α : ℝ}
    (hCsl1 : 1 ≤ C_sl) (hT_comb : combMinT0 ≤ T₀)
    (hL : HarperLargeT 1 C_sl C_maj T₀) (hM1 : 1 ≤ M) (hM_le : M ≤ T₀ ^ (3 / 20 : ℝ))
    (hC_mv : 0 < C_mv)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ) (T : ℝ), 1 ≤ X → 0 < T →
      ∫ t in Set.Icc T (2 * T), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (T + C_mv * (X : ℝ)) * dirichletPolyDiag X a)
    (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2) :
    ∫ t in Set.Icc T₀ (2 * T₀),
        (cutLogT T₀ / M) * fejerComb (combOrder M) (combFreq M T₀) t *
          harperMajorantTotal 1 C_sl C_maj T₀ α t ≤
      harperMasterConst 1 C_sl C_maj * max 2880 (1 + C_mv) *
        (T₀ * (1 + Real.log T₀ / M)) * logScale T₀ α := by
  have h := harper_master_integral_bound one_pos hCsl1 hL hα0 hα_half
    (HarperMeasureModel.ofComb hT_comb hL hM1 hM_le hC_mv hmv)
  simpa [HarperMeasureModel.ofComb, one_pow, Real.rpow_one] using h

/-- Exact contour-shift / Cauchy-Schwarz integral bound:
`∫_{0}^{1/4} (log T₀)^{-β α} α^{-1/2} dα ≤ √(π / (β log log T₀))`. -/
theorem integral_contour_weight_le {β T₀ : ℝ} (hβ : 0 < β) (hT : Real.exp (Real.exp 1) < T₀) :
    ∫ α in Set.Icc (0 : ℝ) (1 / 4),
        (Real.log T₀) ^ (-(β * α)) * α ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt (Real.pi / (β * Real.log (Real.log T₀))) := by
  have hlogT_gt : Real.exp 1 < Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T₀ := lt_trans (Real.exp_pos 1) hlogT_gt
  have hll_pos : 0 < Real.log (Real.log T₀) := by
    have : 1 < Real.log (Real.log T₀) := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hlogT_gt
    linarith
  set b := β * Real.log (Real.log T₀)
  have hb : 0 < b := mul_pos hβ hll_pos
  have heq_Ioi : ∀ α ∈ Set.Ioi (0 : ℝ),
      (Real.log T₀) ^ (-(β * α)) * α ^ (-(1 / 2 : ℝ)) = Real.exp (-b * α) * α ^ (-(1 / 2 : ℝ)) := by
    intro α _
    rw [Real.rpow_def_of_pos hlogT_pos]; congr 1; congr 1; simp only [b]; ring
  have hint_Ioi : IntegrableOn (fun α : ℝ => Real.exp (-b * α) * α ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ)) (b := b) (by norm_num) one_pos hb
    refine h1.congr_fun (fun α _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, mul_comm]
  have hval_Ioi : ∫ α in Set.Ioi (0 : ℝ), Real.exp (-b * α) * α ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (Real.pi / b) := by
    have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos (p := 2) zero_lt_two
      (g := fun α : ℝ => Real.exp (-b * α) * α ^ (-(1 / 2 : ℝ)))
    rw [← hsub]
    have hcongr : ∫ x in Set.Ioi (0 : ℝ),
        ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • (Real.exp (-b * x ^ (2 : ℝ)) * (x ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ))) =
        2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * x ^ 2) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx_pos : 0 < x := hx
      simp only [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
      have hinv : x * (x ^ 2) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]
        have : ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -1 := by norm_num
        rw [this, Real.rpow_neg_one, mul_inv_cancel₀ hx_pos.ne']
      calc 2 * x * (Real.exp (-b * x ^ 2) * (x ^ 2) ^ (-(1 / 2 : ℝ)))
          = 2 * Real.exp (-b * x ^ 2) * (x * (x ^ 2) ^ (-(1 / 2 : ℝ))) := by ring
        _ = 2 * Real.exp (-b * x ^ 2) := by rw [hinv, mul_one]
    rw [hcongr, integral_gaussian_Ioi b]; ring
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  have heq_Ioc : ∫ α in Set.Ioc (0 : ℝ) (1 / 4), (Real.log T₀) ^ (-(β * α)) * α ^ (-(1 / 2 : ℝ)) =
      ∫ α in Set.Ioc (0 : ℝ) (1 / 4), Real.exp (-b * α) * α ^ (-(1 / 2 : ℝ)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun α hα => heq_Ioi α hα.1
  rw [heq_Ioc, ← hval_Ioi]
  exact MeasureTheory.setIntegral_mono_set hint_Ioi
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun α hα =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hα) _))
    (Filter.Eventually.of_forall fun α hα => hα.1)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `integral_contour_weight_le` instantiates at `β = 1 / 50, T₀ = 100`. -/
example :
    ∫ α in Set.Icc (0 : ℝ) (1 / 4),
        (Real.log 100) ^ (-((1 / 50 : ℝ) * α)) * α ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt (Real.pi / ((1 / 50 : ℝ) * Real.log (Real.log 100))) := by
  have hT : Real.exp (Real.exp 1) < 100 := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr he1
    have h27 : Real.exp 3 < 27 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have : (Real.exp 1) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      linarith
    linarith
  exact integral_contour_weight_le (by norm_num) hT

end HardGapBarrier1.HarperComb
