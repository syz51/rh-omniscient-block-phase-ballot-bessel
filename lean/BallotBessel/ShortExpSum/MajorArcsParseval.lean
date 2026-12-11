/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HardGapBarrier1.ShellLowerBound.T3D_MR_ParsevalPart4
import BallotBessel.ShortExpSum.QuantProp1

/-!
# Unconditional Quantitative Short-Interval `L²` Parseval Theorem (`MajorArcsParseval`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
unconditional quantitative Matomäki–Radziwiłł short-interval `L²` theorem for the sifted
Möbius–character function `a n = 1_{goodPred (log X)}(n) μ(n) χ(n)`:

`tt25_mr_short_interval_sifted_uncond`:
There exists an absolute `X₀ ≥ 100` such that for all `X ≥ X₀`, all `X' ∈ [X^{3/10}, X]`,
all `H' ∈ [exp((1/2) (log X)^{1/40000}), exp((log X)^{1/40000})]`, all `1 ≤ q ≤ (log X)^{1/10000}`,
and all `χ : DirichletCharacter ℂ q`:
`(1 / X') * ∫ x in Set.Icc X' (2 * X'), ‖(1 / H') * ∑_{x < n ≤ x + H'} 1_{goodPred (log X)}(n) μ(n) χ(n)‖² ≤ (log X)^{-1/2000}`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Filter MeasureTheory
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

private lemma norm_moebius_le_one_map (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

/-- Frequency-split bound on the Gaussian-weighted sifted Dirichlet polynomial integral. -/
private lemma sifted_parseval_fourier_block_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (G : ℕ → Prop) {X σ K T_lo ε_blk : ℝ} (hX : 16 ≤ X) (hσ : 0 < σ) (hK : 1 ≤ K) (hT_lo : K / σ ≤ T_lo)
    (_hε_blk : 0 < ε_blk)
    (hp1 : ∫ t in Set.Icc (-T_lo) T_lo, ‖siftedMuChiPoly χ G X t‖ ^ 2 ≤ ε_blk / 4)
    (hp2 : ∫ t in Set.Icc (-(2 * T_lo)) (2 * T_lo), ‖siftedMuChiPoly χ G (2 * X) t‖ ^ 2 ≤ ε_blk / 4)
    (hhigh : ∫ t in {t : ℝ | K / σ < |t|}, Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) *
      ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊,
        ((if G n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤ ε_blk) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) *
      ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊,
        ((if G n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤ ε_blk := by
  set S : Finset ℕ := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  let c : ℕ → ℂ := fun n => (if G n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) / (n : ℂ)
  let g_t : ℝ → ℝ := fun t => Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) * ‖∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
  have hS_split : ∀ t : ℝ, ∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I) =
      siftedMuChiPoly χ G X t + siftedMuChiPoly χ G (2 * X) t := fun t => by
    unfold siftedMuChiPoly
    have hdisj : Disjoint (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) (Finset.Ioc ⌊2 * X⌋₊ ⌊2 * (2 * X)⌋₊) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hun : Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ∪ Finset.Ioc ⌊2 * X⌋₊ ⌊2 * (2 * X)⌋₊ = S := by
      ext n; simp only [S, Finset.mem_union, Finset.mem_Ioc, show 2 * (2 * X) = 4 * X by ring]
      have h1 : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
      have h2 : ⌊2 * X⌋₊ ≤ ⌊4 * X⌋₊ := Nat.floor_mono (by linarith)
      omega
    have hfilt : ∀ A B : ℕ, ∑ n ∈ Finset.Ioc A B, c n * (n : ℂ) ^ (-(t : ℂ) * I) =
        ∑ n ∈ (Finset.Ioc A B).filter (fun n => G n), ((ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) :=
      fun A B => by rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => by dsimp only [c]; split_ifs <;> simp
    rw [← hun, Finset.sum_union hdisj, hfilt, hfilt]
  have hg_cont : Continuous g_t := by
    have hsum_c : Continuous (fun t : ℝ => ∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)) := by
      simp_rw [hS_split]; exact (continuous_siftedMuChiPoly χ G X).add (continuous_siftedMuChiPoly χ G (2 * X))
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul (hsum_c.norm.pow 2)
  have hg_int : Integrable g_t := by
    set C_F : ℝ := (S.card : ℝ)
    have hF_bd : ∀ t : ℝ, ‖∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ C_F := fun t => by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]))
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; have : 16 ≤ ⌊X⌋₊ := Nat.le_floor hX; omega
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn_pos, show (-(t : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one]
      dsimp only [c]; rw [norm_div, Complex.norm_natCast]
      have hnum : ‖if G n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0‖ ≤ 1 := by
        split_ifs
        · rw [norm_mul]; exact (mul_le_mul (norm_moebius_le_one_map n) (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
        · simp
      exact div_le_one_of_le₀ (hnum.trans (by exact_mod_cast hn_pos)) (Nat.cast_nonneg n)
    refine ((integrable_exp_neg_mul_sq (show 0 < σ ^ 2 / (2 * Real.pi) by positivity)).const_mul (C_F ^ 2)).mono'
      hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [g_t]; rw [Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF_bd t) 2) (Real.exp_pos _).le
  set A_lo : Set ℝ := Set.Icc (-(K / σ)) (K / σ)
  set A_hi : Set ℝ := {t : ℝ | K / σ < |t|}
  have hcompl : A_loᶜ = A_hi := by
    ext t; simp only [A_lo, A_hi, Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, not_and_or, not_le, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl h; exact Or.inr h; exact Or.inl (by linarith)]
  have hsplit : ∫ t : ℝ, g_t t = (∫ t in A_lo, g_t t) + ∫ t in A_hi, g_t t := by
    rw [← hcompl]; exact (MeasureTheory.integral_add_compl measurableSet_Icc hg_int).symm
  have hlo_le : ∫ t in A_lo, g_t t ≤ ε_blk := by
    have hpt : ∀ t ∈ A_lo, g_t t ≤ 2 * ‖siftedMuChiPoly χ G X t‖ ^ 2 + 2 * ‖siftedMuChiPoly χ G (2 * X) t‖ ^ 2 := fun t _ => by
      dsimp only [g_t]; rw [hS_split t]
      have hexp : Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [show 0 < σ ^ 2 / (2 * Real.pi) by positivity, sq_nonneg t])
      have h1 : ‖siftedMuChiPoly χ G X t + siftedMuChiPoly χ G (2 * X) t‖ ^ 2 ≤
          2 * ‖siftedMuChiPoly χ G X t‖ ^ 2 + 2 * ‖siftedMuChiPoly χ G (2 * X) t‖ ^ 2 := by
        have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (siftedMuChiPoly χ G X t) (siftedMuChiPoly χ G (2 * X) t)) 2
        nlinarith [sq_nonneg (‖siftedMuChiPoly χ G X t‖ - ‖siftedMuChiPoly χ G (2 * X) t‖)]
      calc _ ≤ 1 * ‖siftedMuChiPoly χ G X t + siftedMuChiPoly χ G (2 * X) t‖ ^ 2 := mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
        _ = ‖siftedMuChiPoly χ G X t + siftedMuChiPoly χ G (2 * X) t‖ ^ 2 := one_mul _
        _ ≤ _ := h1
    have hsub1 : A_lo ⊆ Set.Icc (-T_lo) T_lo := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub2 : A_lo ⊆ Set.Icc (-(2 * T_lo)) (2 * T_lo) := fun t ht =>
      ⟨by linarith [ht.1, show 0 < K / σ by positivity], by linarith [ht.2, show 0 < K / σ by positivity]⟩
    have hc1 := (continuous_siftedMuChiPoly χ G X).norm.pow 2
    have hc2 := (continuous_siftedMuChiPoly χ G (2 * X)).norm.pow 2
    have h1 := setIntegral_mono_on hg_int.integrableOn ((hc1.const_mul 2).integrableOn_Icc.add (hc2.const_mul 2).integrableOn_Icc) measurableSet_Icc hpt
    simp only [Pi.add_apply] at h1
    rw [integral_add (hc1.const_mul 2).integrableOn_Icc (hc2.const_mul 2).integrableOn_Icc, integral_const_mul, integral_const_mul] at h1
    have hi1 : ∫ t in A_lo, ‖siftedMuChiPoly χ G X t‖ ^ 2 ≤ ε_blk / 4 :=
      (setIntegral_mono_set hc1.integrableOn_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub1)).trans hp1
    have hi2 : ∫ t in A_lo, ‖siftedMuChiPoly χ G (2 * X) t‖ ^ 2 ≤ ε_blk / 4 :=
      (setIntegral_mono_set hc2.integrableOn_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub2)).trans hp2
    simp only [Pi.pow_apply] at h1
    dsimp only [A_lo] at hi1 hi2 ⊢
    linarith only [h1, hi1, hi2]
  have hpi : 1 / (2 * Real.pi) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Real.pi_gt_three])
  have htot : ∫ t : ℝ, g_t t ≤ 2 * ε_blk := by rw [hsplit]; linarith
  calc (1 / (2 * Real.pi)) * ∫ t : ℝ, g_t t ≤ (1 / 2) * (2 * ε_blk) :=
        mul_le_mul hpi htot (integral_nonneg fun _ => by dsimp only [g_t]; positivity) (by norm_num)
    _ = ε_blk := by ring

/-- Single-subinterval block bound for `1_{G} * μ * χ` (identical to `mr_parseval_single_block`,
specialized to any sifted predicate `G : ℕ → Prop`). -/
private lemma sifted_parseval_single_block {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (G : ℕ → Prop) {ε sε η ε_blk K H X Xm C_tail : ℝ} {M : ℕ}
    (hε : 0 < ε) (hsε_pos : 0 < sε) (hsε_sq : sε ^ 2 = ε / 100)
    (hM_ge1 : 1 ≤ M) (hM40 : 40 / sε ≤ (M : ℝ))
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 10) (hη_le_sε : 80 * η ≤ sε / 10)
    (hε_blk_eq : ε_blk = ε / (64 * (M : ℝ))) (hK_ge1 : 1 ≤ K)
    (hK_tail : C_tail * Real.exp (-K ^ 2 / (2 * Real.pi)) ≤ ε_blk)
    (hH_ge4 : 4 ≤ H) (hH_sε : 100 / sε ≤ H) (hH_η : 400 / η ≤ H)
    (hX_ge16 : 16 ≤ X) (hX_sε : 200 * H / sε ≤ X) (h16H_le_X : 16 * H ≤ X)
    (hXm_lo : X ≤ Xm) (hXm_hi : Xm + X / (M : ℝ) ≤ 2 * X)
    (hf_on : IntegrableOn (fun x : ℝ => ‖((1 / H : ℝ) : ℂ) *
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, (if G n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0)‖ ^ 2)
      (Set.Icc Xm (Xm + X / (M : ℝ))) volume)
    (hp1 : ∫ t in Set.Icc (-(X / (H / (2 * K / η)))) (X / (H / (2 * K / η))), ‖siftedMuChiPoly χ G X t‖ ^ 2 ≤ ε_blk / 4)
    (hp2 : ∫ t in Set.Icc (-((2 * X) / (H / (2 * K / η)))) ((2 * X) / (H / (2 * K / η))), ‖siftedMuChiPoly χ G (2 * X) t‖ ^ 2 ≤ ε_blk / 4)
    (htail_bd : ∀ X' σ' K' : ℝ, ∀ c' : ℕ → ℂ, 16 ≤ X' → 0 < σ' → 2 ≤ σ' * X' → 1 ≤ K' →
      (∀ n ∈ Finset.Ioc ⌊X'⌋₊ ⌊4 * X'⌋₊, ‖c' n‖ ≤ 1 / (n : ℝ)) →
      ∫ t in {t : ℝ | K' / σ' < |t|}, Real.exp (-(σ' ^ 2 / (2 * Real.pi)) * t ^ 2) *
        ‖∑ n ∈ Finset.Ioc ⌊X'⌋₊ ⌊4 * X'⌋₊, c' n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        C_tail * Real.exp (-K' ^ 2 / (2 * Real.pi))) :
    ∫ x in Set.Icc Xm (Xm + X / (M : ℝ)),
      ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊,
        (if G n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0)‖ ^ 2 ≤
      (ε / (M : ℝ)) * X := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hH_pos : 0 < H := by linarith
  have hX_pos : 0 < X := by linarith
  have hK_pos : 0 < K := by linarith
  have hε_blk_pos : 0 < ε_blk := by rw [hε_blk_eq]; positivity
  have hXm_pos : 0 < Xm := by linarith
  have hXm_le2X : Xm ≤ 2 * X := by linarith [show 0 ≤ X / (M : ℝ) by positivity]
  have hXm1_pos : 0 < Xm + X / (M : ℝ) := by linarith [show 0 ≤ X / (M : ℝ) by positivity]
  let a : ℕ → ℂ := fun n => if G n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0
  have ha_le1 : ∀ n : ℕ, ‖a n‖ ≤ 1 := fun n => by
    dsimp only [a]; split_ifs
    · rw [norm_mul]; exact (mul_le_mul (norm_moebius_le_one_map n) (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
    · simp
  let c : ℕ → ℂ := fun n => a n / (n : ℂ)
  set S : Finset ℕ := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  set δ : ℝ := H / Xm
  set σ : ℝ := η * δ
  have hδ_pos : 0 < δ := div_pos hH_pos hXm_pos
  have hδ_le : δ ≤ 1 / 16 := by dsimp only [δ]; rw [div_le_iff₀ hXm_pos]; linarith
  have hσ_pos : 0 < σ := mul_pos hη_pos hδ_pos
  have hσ_le : σ ≤ δ := mul_le_of_le_one_left hδ_pos.le (by linarith)
  have hδX : H / 2 ≤ δ * X := by dsimp only [δ]; rw [div_mul_eq_mul_div, le_div_iff₀ hXm_pos]; nlinarith
  have hσX_ge2 : 2 ≤ σ * X := by
    have h1 : η * (H / 2) ≤ σ * X := (mul_le_mul_of_nonneg_left hδX hη_pos.le).trans_eq (by dsimp only [σ]; ring)
    have h2 : 400 ≤ η * H := ((div_le_iff₀ hη_pos).mp hH_η).trans_eq (mul_comm _ _)
    linarith only [h1, h2]
  let G_box : ℝ → ℂ := fun v => ∑ n ∈ S, c n * (boxGaussKer δ σ (Real.log (n : ℝ) - v) : ℂ)
  have hpt_x : ∀ x ∈ Set.Icc Xm (Xm + X / (M : ℝ)),
      ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n‖ ^ 2 ≤
        2 * ‖G_box (Real.log x)‖ ^ 2 + 2 * sε ^ 2 := fun x hx => by
    have hx_pos : 0 < x := by linarith [hx.1]
    have hv_lo : Real.log X ≤ Real.log x := Real.log_le_log hX_pos (by linarith [hx.1])
    have hv_hi : Real.log x ≤ Real.log (2 * X) := Real.log_le_log hx_pos (by linarith [hx.2])
    have herr1 := additive_to_mult_block_err a hX_ge16 hH_ge4 h16H_le_X hM_ge1 hXm_lo hXm_hi hx.1 hx.2 ha_le1
    have herr2 : ‖(∑ n ∈ S, (a n / (n : ℂ)) * (boxInd δ (Real.log (n : ℝ) - Real.log x) : ℂ)) - G_box (Real.log x)‖ ≤
        80 * (σ / δ) + 16 / (δ * X) := by
      dsimp only [G_box, c]; rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ S, ‖(a n / (n : ℂ)) * (boxInd δ (Real.log (n : ℝ) - Real.log x) : ℂ) -
          (a n / (n : ℂ)) * (boxGaussKer δ σ (Real.log (n : ℝ) - Real.log x) : ℂ)‖ ≤
          (1 / (n : ℝ)) * |boxInd δ (Real.log (n : ℝ) - Real.log x) - boxGaussKer δ σ (Real.log (n : ℝ) - Real.log x)| := fun n _ => by
        rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (ha_le1 n) (Nat.cast_nonneg n)) (abs_nonneg _)
      exact (Finset.sum_le_sum hterm).trans (box_smooth_err_le hX_ge16 hδ_pos (by linarith) hσ_pos hσ_le hv_lo hv_hi)
    have htot_err : 4 / (M : ℝ) + 16 * H / X + 1 / H + (80 * (σ / δ) + 16 / (δ * X)) ≤ sε := by
      have h1 : 4 / (M : ℝ) ≤ sε / 10 := by rw [div_le_iff₀ hM_pos]; have := (div_le_iff₀ hsε_pos).mp hM40; linarith only [this]
      have h2 : 16 * H / X ≤ sε / 10 := by rw [div_le_iff₀ hX_pos]; have := (div_le_iff₀ hsε_pos).mp hX_sε; linarith only [this, hH_pos]
      have h3 : 1 / H ≤ sε / 10 := by rw [div_le_iff₀ hH_pos]; have := (div_le_iff₀ hsε_pos).mp hH_sε; linarith only [this]
      have h4 : 80 * (σ / δ) ≤ sε / 10 := by rw [mul_div_cancel_right₀ η hδ_pos.ne']; exact hη_le_sε
      have h5 : 16 / (δ * X) ≤ sε / 2 := by
        calc 16 / (δ * X) ≤ 16 / (H / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hδX
          _ = 32 / H := by ring
          _ ≤ sε / 2 := by rw [div_le_iff₀ hH_pos]; have := (div_le_iff₀ hsε_pos).mp hH_sε; linarith only [this]
      linarith only [h1, h2, h3, h4, h5, hsε_pos]
    have hnorm_tot : ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n‖ ≤ ‖G_box (Real.log x)‖ + sε := by
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n)
        (∑ n ∈ S, (a n / (n : ℂ)) * (boxInd δ (Real.log (n : ℝ) - Real.log x) : ℂ)) (G_box (Real.log x))
      have hnt := norm_le_norm_add_norm_sub' (((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n) (G_box (Real.log x))
      linarith only [htri, herr1, herr2, htot_err, hnt]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_tot 2
    nlinarith only [hsq, sq_nonneg (‖G_box (Real.log x)‖ - sε)]
  obtain ⟨hG_cont, hG_int_all⟩ := continuous_and_integrable_boxGaussDirSum S c hδ_pos hσ_pos
  have hG_on : IntegrableOn (fun x : ℝ => ‖G_box (Real.log x)‖ ^ 2) (Set.Icc Xm (Xm + X / (M : ℝ))) volume :=
    (hG_cont.comp_continuousOn (Real.continuousOn_log.mono fun (x : ℝ) (hx : x ∈ Set.Icc Xm (Xm + X / (M : ℝ))) =>
      (lt_of_lt_of_le hXm_pos hx.1).ne')).integrableOn_Icc
  have hGx_int : IntegrableOn (fun x : ℝ => 2 * ‖G_box (Real.log x)‖ ^ 2 + 2 * sε ^ 2) (Set.Icc Xm (Xm + X / (M : ℝ))) volume :=
    (hG_on.const_mul 2).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hint_le : ∫ x in Set.Icc Xm (Xm + X / (M : ℝ)),
      ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n‖ ^ 2 ≤
      2 * (∫ x in Set.Icc Xm (Xm + X / (M : ℝ)), ‖G_box (Real.log x)‖ ^ 2) + 2 * sε ^ 2 * (X / (M : ℝ)) := by
    have h1 := setIntegral_mono_on hf_on hGx_int measurableSet_Icc hpt_x
    rw [integral_add (hG_on.const_mul 2) (integrableOn_const (hs := measure_Icc_lt_top.ne)),
      integral_const_mul, setIntegral_const, Measure.real_def, Real.volume_Icc,
      show Xm + X / (M : ℝ) - Xm = X / (M : ℝ) by ring, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h1
    linarith only [h1]
  have hchg_x : ∫ x in Set.Icc Xm (Xm + X / (M : ℝ)), ‖G_box (Real.log x)‖ ^ 2 ≤ 2 * X * ∫ v : ℝ, ‖G_box v‖ ^ 2 := by
    have hle_exp : ∫ x in Set.Icc Xm (Xm + X / (M : ℝ)), ‖G_box (Real.log x)‖ ^ 2 =
        ∫ v in Set.Icc (Real.log Xm) (Real.log (Xm + X / (M : ℝ))), Real.exp v * ‖G_box v‖ ^ 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [show 0 ≤ X / (M : ℝ) by positivity]),
        ← intervalIntegral.integral_of_le (Real.log_le_log hXm_pos (by linarith [show 0 ≤ X / (M : ℝ) by positivity]))]
      have hcomp := intervalIntegral.integral_comp_mul_deriv (a := Real.log Xm) (b := Real.log (Xm + X / (M : ℝ)))
        (f := Real.exp) (f' := Real.exp) (g := fun x => ‖G_box (Real.log (max x (Xm / 2)))‖ ^ 2)
        (fun v _ => Real.hasDerivAt_exp v) (Real.continuous_exp.continuousOn)
        (hG_cont.comp (Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const) fun x =>
          (lt_of_lt_of_le (by positivity : 0 < Xm / 2) (le_max_right x _)).ne'))
      rw [Real.exp_log hXm_pos, Real.exp_log hXm1_pos] at hcomp
      have hL : ∫ x in Xm..(Xm + X / (M : ℝ)), ‖G_box (Real.log x)‖ ^ 2 =
          ∫ x in Xm..(Xm + X / (M : ℝ)), ‖G_box (Real.log (max x (Xm / 2)))‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by linarith [show 0 ≤ X / (M : ℝ) by positivity])] at hx
        rw [max_eq_left (by linarith [hx.1])]
      rw [hL, ← hcomp]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (Real.log_le_log hXm_pos (by linarith [show 0 ≤ X / (M : ℝ) by positivity]))] at hv
      have hexp_ge : Xm / 2 ≤ Real.exp v := by
        have := (Real.exp_log hXm_pos).symm.trans_le (Real.exp_le_exp.mpr hv.1); linarith
      simp only [Function.comp_apply, max_eq_left hexp_ge, Real.log_exp]; ring
    rw [hle_exp]
    calc _ ≤ ∫ v in Set.Icc (Real.log Xm) (Real.log (Xm + X / (M : ℝ))), (2 * X) * ‖G_box v‖ ^ 2 :=
          setIntegral_mono_on (Real.continuous_exp.mul hG_cont).integrableOn_Icc
            (continuous_const.mul hG_cont).integrableOn_Icc measurableSet_Icc fun v hv =>
              mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hv.2).trans_eq (Real.exp_log hXm1_pos) |>.trans hXm_hi) (sq_nonneg _)
      _ = 2 * X * ∫ v in Set.Icc (Real.log Xm) (Real.log (Xm + X / (M : ℝ))), ‖G_box v‖ ^ 2 := integral_const_mul _ _
      _ ≤ 2 * X * ∫ v : ℝ, ‖G_box v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hG_int_all (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)
  have hparseval := gauss_box_l2_le_fourier (S := S) (fun n hn => by
    have := (Finset.mem_Ioc.mp hn).1; have : 16 ≤ ⌊X⌋₊ := Nat.le_floor hX_ge16; omega) c hδ_pos hσ_pos
  have hT_le1 : K / σ ≤ X / (H / (2 * K / η)) := by
    dsimp only [σ, δ]; rw [div_div_eq_mul_div]
    have h1 : K / (η * (H / Xm)) = (K * Xm) / (η * H) := by field_simp [hη_pos.ne', hH_pos.ne', hXm_pos.ne']
    have h2 : X * (2 * K / η) / H = (K * (2 * X)) / (η * H) := by field_simp [hη_pos.ne', hH_pos.ne']
    rw [h1, h2]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXm_le2X hK_pos.le) (by positivity)
  have hhigh_t : ∫ t in {t : ℝ | K / σ < |t|}, Real.exp (-(σ ^ 2 / (2 * Real.pi)) * t ^ 2) *
      ‖∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤ ε_blk :=
    (htail_bd X σ K c hX_ge16 hσ_pos hσX_ge2 hK_ge1 fun n _ => by
      dsimp only [c]; rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (ha_le1 n) (Nat.cast_nonneg n)).trans hK_tail
  have hp2_eq : 2 * (X / (H / (2 * K / η))) = (2 * X) / (H / (2 * K / η)) := by ring
  have hfour_bd := sifted_parseval_fourier_block_bound χ G hX_ge16 hσ_pos hK_ge1 hT_le1 hε_blk_pos
    hp1 (by rw [hp2_eq]; exact hp2) hhigh_t
  have hcomb : ∫ x in Set.Icc Xm (Xm + X / (M : ℝ)),
      ‖((1 / H : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, a n‖ ^ 2 ≤
      4 * X * ε_blk + 2 * sε ^ 2 * (X / (M : ℝ)) := by
    have h1 : ∫ v : ℝ, ‖G_box v‖ ^ 2 ≤ ε_blk := hparseval.trans hfour_bd
    nlinarith only [hint_le, hchg_x, h1, hX_pos]
  have hε_eq : 4 * X * ε_blk + 2 * sε ^ 2 * (X / (M : ℝ)) ≤ (ε / (M : ℝ)) * X := by
    rw [hsε_sq, hε_blk_eq]
    have hrew : 4 * X * (ε / (64 * (M : ℝ))) + 2 * (ε / 100) * (X / (M : ℝ)) =
        (4 / 64 + 2 / 100 : ℝ) * ((ε / (M : ℝ)) * X) := by field_simp [hM_pos.ne']
    rw [hrew]; nlinarith only [show 0 < (ε / (M : ℝ)) * X by positivity]
  exact hcomb.trans hε_eq

set_option maxHeartbeats 800000 in
/-- **Headline Unconditional Quantitative Short-Interval `L²` Theorem (`tt25_mr_short_interval_sifted_uncond`):**
Completely unconditional (zero `RiemannHypothesis`!), uniform over `X' ∈ [X^{3/10}, X]`,
`H' ∈ [exp((1/2) (log X)^{1/40000}), exp((log X)^{1/40000})]`, `1 ≤ q ≤ (log X)^{1/10000}`, `χ mod q`:
`(1 / X') * ∫ x in Set.Icc X' (2 * X'), ‖(1 / H') * ∑_{x < n ≤ x + H'} 1_{goodPred (log X)}(n) μ(n) χ(n)‖² ≤ (log X)^{-1/2000}`. -/
theorem tt25_mr_short_interval_sifted_uncond :
    ∃ X₀ : ℝ, 100 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        ∀ X' : ℝ, X ^ (3 / 10 : ℝ) ≤ X' → X' ≤ X →
          ∀ H' : ℝ, Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ (1 / 40000 : ℝ)) ≤ H' →
            H' ≤ Real.exp ((Real.log X) ^ (1 / 40000 : ℝ)) →
            ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log X) ^ (1 / 10000 : ℝ) →
              ∀ χ : DirichletCharacter ℂ q,
                (1 / X') * ∫ x in Set.Icc X' (2 * X'),
                  ‖((1 / H' : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H'⌋₊,
                    (if goodPred (Real.log X) n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0)‖ ^ 2 ≤
                  (Real.log X) ^ (-(1 / 2000 : ℝ)) := by
  obtain ⟨C_tail, hCtail, htail_bd⟩ := high_freq_gauss_tail_le
  obtain ⟨C_P, X_P, hCP, hXP, hprop1⟩ := tt25_mr_prop1_sifted_uncond
  -- Asymptotic threshold on `L = Real.log X`
  have hev : ∀ᶠ L : ℝ in atTop,
      10000 ≤ L ∧
      (4 * C_P * L ^ (-(1 / 1000 : ℝ)) ≤ L ^ (-(1 / 2000 : ℝ)) / (64 * ((⌈40 / Real.sqrt (L ^ (-(1 / 2000 : ℝ)) / 100)⌉₊ + 2 : ℕ) : ℝ))) ∧
      (400 / min (Real.sqrt (L ^ (-(1 / 2000 : ℝ)) / 100) / 800) (1 / 10) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ))) ∧
      (2 * max 1 (Real.sqrt (2 * Real.pi * (Real.log (C_tail / (L ^ (-(1 / 2000 : ℝ)) / (64 * ((⌈40 / Real.sqrt (L ^ (-(1 / 2000 : ℝ)) / 100)⌉₊ + 2 : ℕ) : ℝ)))) + 2))) /
        min (Real.sqrt (L ^ (-(1 / 2000 : ℝ)) / 100) / 800) (1 / 10) ≤
        Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ))) ∧
      (200 * Real.exp (L ^ (1 / 40000 : ℝ)) / Real.sqrt (L ^ (-(1 / 2000 : ℝ)) / 100) ≤ Real.exp ((3 / 10 : ℝ) * L)) := by
    filter_upwards [
      eventually_rpow_le_mul_rpow (a := 1 / 4000) (b := 1 / 2000) (c := 1 / (10 ^ 8 * max C_P 1)) (by norm_num) (by positivity),
      eventually_rpow_mul_exp_neg_rpow_le_one (A := 2) (a := 1 / 40000) (c := 1 / 8) (by norm_num) (by norm_num),
      eventually_rpow_le_mul_rpow (a := 1 / 40000) (b := 1) (c := 1 / 10) (by norm_num) (by norm_num),
      eventually_ge_atTop (max 1000000 (C_tail + 1000))] with L hcmp1 hdec hL40 hLbig
    have hL10k : 1000000 ≤ L := (le_max_left _ _).trans hLbig
    have hL_pos : 0 < L := by linarith
    set ε : ℝ := L ^ (-(1 / 2000 : ℝ))
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hL_pos _
    set sε : ℝ := Real.sqrt (ε / 100)
    have hsε_eq : sε = L ^ (-(1 / 4000 : ℝ)) / 10 := by
      dsimp only [sε, ε]
      rw [Real.sqrt_div (by positivity), show Real.sqrt 100 = 10 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
    have hsε_pos : 0 < sε := by rw [hsε_eq]; positivity
    have hsε_le : sε ≤ 1 / 10 := by
      rw [hsε_eq]; refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : -(1 / 4000 : ℝ) ≤ 0)).trans (Real.rpow_zero L).le
    have hmin_eq : min (sε / 800) (1 / 10) = sε / 800 := min_eq_left (by linarith)
    set M : ℕ := ⌈40 / sε⌉₊ + 2
    have hM_le : (M : ℝ) ≤ 1000 * L ^ (1 / 4000 : ℝ) := by
      have h40 : 40 / sε = 400 * L ^ (1 / 4000 : ℝ) := by
        rw [hsε_eq, div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, neg_neg]; ring
      have hge1 : (1 : ℝ) ≤ L ^ (1 / 4000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hcl := (Nat.ceil_lt_add_one (show 0 ≤ 40 / sε by positivity)).le
      dsimp only [M]; push_cast; linarith
    have h1 : 4 * C_P * L ^ (-(1 / 1000 : ℝ)) ≤ ε / (64 * (M : ℝ)) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
      rw [le_div_iff₀ (by positivity)]
      have hmul_le : 4 * C_P * L ^ (-(1 / 1000 : ℝ)) * (64 * (M : ℝ)) ≤
          256000 * max C_P 1 * (L ^ (-(1 / 1000 : ℝ)) * L ^ (1 / 4000 : ℝ)) := by
        have hC : C_P ≤ max C_P 1 := le_max_left _ _
        calc _ ≤ 4 * max C_P 1 * L ^ (-(1 / 1000 : ℝ)) * (64 * (1000 * L ^ (1 / 4000 : ℝ))) := by gcongr
          _ = _ := by ring
      have hpow_add : L ^ (-(1 / 1000 : ℝ)) * L ^ (1 / 4000 : ℝ) = L ^ (-(1 / 2000 : ℝ)) * (L ^ (1 / 4000 : ℝ) / L ^ (1 / 2000 : ℝ)) := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_sub hL_pos, ← Real.rpow_add hL_pos]; congr 1; norm_num
      have hrat : L ^ (1 / 4000 : ℝ) / L ^ (1 / 2000 : ℝ) ≤ 1 / (10 ^ 8 * max C_P 1) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)).mpr hcmp1
      refine hmul_le.trans ?_
      rw [hpow_add]
      calc 256000 * max C_P 1 * (ε * (L ^ (1 / 4000 : ℝ) / L ^ (1 / 2000 : ℝ)))
          ≤ 256000 * max C_P 1 * (ε * (1 / (10 ^ 8 * max C_P 1))) := by gcongr
        _ = (256000 / 10 ^ 8 : ℝ) * ε := by field_simp [(lt_of_lt_of_le zero_lt_one (le_max_right C_P 1)).ne']
        _ ≤ ε := by nlinarith
    have hL2_exp : L ^ (2 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hdec (Real.exp_pos ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ))).le
      rw [mul_assoc, ← Real.exp_add, show -(1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ) + (1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ) = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at hmul; exact hmul
    have h2 : 400 / min (sε / 800) (1 / 10) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
      rw [hmin_eq, hsε_eq]
      have hrw : 400 / (L ^ (-(1 / 4000 : ℝ)) / 10 / 800) = 3200000 * L ^ (1 / 4000 : ℝ) := by
        rw [div_div, div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, neg_neg]; ring
      rw [hrw]
      have h32 : (3200000 : ℝ) * L ^ (1 / 4000 : ℝ) ≤ L ^ (2 : ℝ) := by
        have h1 : (3200000 : ℝ) ≤ L ^ (7 / 4 : ℝ) := by
          have h10k : (10000 : ℝ) ^ (7 / 4 : ℝ) ≤ L ^ (7 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
          have hnum : (3200000 : ℝ) ≤ (10000 : ℝ) ^ (7 / 4 : ℝ) := by
            rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show ((4 : ℕ) : ℝ) * (7 / 4 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
          exact hnum.trans h10k
        have h2 : L ^ (1 / 4000 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        calc 3200000 * L ^ (1 / 4000 : ℝ) ≤ L ^ (7 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = L ^ (2 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
      exact (h32.trans hL2_exp).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
    have h3 : 2 * max 1 (Real.sqrt (2 * Real.pi * (Real.log (C_tail / (ε / (64 * (M : ℝ)))) + 2))) /
        min (sε / 800) (1 / 10) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
      rw [hmin_eq, hsε_eq]
      have hK_le : max 1 (Real.sqrt (2 * Real.pi * (Real.log (C_tail / (ε / (64 * (M : ℝ)))) + 2))) ≤ 10 * L := by
        refine max_le (by linarith) ?_
        have harg : 2 * Real.pi * (Real.log (C_tail / (ε / (64 * (M : ℝ)))) + 2) ≤ (10 * L) ^ 2 := by
          have hct_le : C_tail / (ε / (64 * (M : ℝ))) ≤ L ^ (4 : ℝ) := by
            have hct : C_tail ≤ L := by linarith [(le_max_right _ _).trans hLbig]
            have h64M : 64 * (M : ℝ) ≤ 64000 * L ^ (1 / 4000 : ℝ) := by linarith
            have h1 : C_tail / (ε / (64 * (M : ℝ))) = C_tail * (64 * (M : ℝ)) * L ^ (1 / 2000 : ℝ) := by
              dsimp only [ε]; rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, neg_neg]
            rw [h1]
            have h64k : (64000 : ℝ) ≤ L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
            calc _ ≤ L * (64000 * L ^ (1 / 4000 : ℝ)) * L ^ (1 / 2000 : ℝ) := by gcongr
              _ ≤ L * (L ^ (2 : ℝ) * L ^ (1 / 4 : ℝ)) * L ^ (1 / 4 : ℝ) := by
                  have ha : L ^ (1 / 4000 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                  have hb : L ^ (1 / 2000 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                  gcongr
              _ = L ^ (1 + 2 + 1 / 4 + 1 / 4 : ℝ) := by
                  calc L * (L ^ (2 : ℝ) * L ^ (1 / 4 : ℝ)) * L ^ (1 / 4 : ℝ)
                      = L ^ (1 : ℝ) * L ^ (2 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]; ring
                    _ = L ^ (1 + 2 + 1 / 4 + 1 / 4 : ℝ) := by rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
              _ ≤ L ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have hlog_le : Real.log (C_tail / (ε / (64 * (M : ℝ)))) ≤ 4 * L := by
            have h1 := Real.log_le_log (by positivity) hct_le
            rw [Real.log_rpow hL_pos] at h1
            have hll : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
            linarith
          have hmul_pi : 2 * Real.pi * (Real.log (C_tail / (ε / (64 * (M : ℝ)))) + 2) ≤ 2 * Real.pi * (4 * L + 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hlog_le]) (by positivity)
          nlinarith only [hmul_pi, Real.pi_lt_four, hL10k]
        exact (Real.sqrt_le_sqrt harg).trans_eq (Real.sqrt_sq (by linarith))
      have hden : 2 / (L ^ (-(1 / 4000 : ℝ)) / 10 / 800) = 16000 * L ^ (1 / 4000 : ℝ) := by
        rw [div_div, div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, neg_neg]; ring
      calc 2 * max 1 _ / (L ^ (-(1 / 4000 : ℝ)) / 10 / 800)
          = (2 / (L ^ (-(1 / 4000 : ℝ)) / 10 / 800)) * max 1 _ := by ring
        _ ≤ (16000 * L ^ (1 / 4000 : ℝ)) * (10 * L) := by rw [hden]; exact mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ ≤ L ^ (4 : ℝ) := by
            have h160k : (160000 : ℝ) ≤ L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith only [hL10k]
            have h14 : L ^ (1 / 4000 : ℝ) ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10k]) (by norm_num)).trans (Real.rpow_one L).le
            have hL4 : L ^ (2 : ℝ) * L * L = L ^ (4 : ℝ) := by
              calc L ^ (2 : ℝ) * L * L = L ^ (2 : ℝ) * L ^ (1 : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = L ^ (4 : ℝ) := by rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
            calc (16000 * L ^ (1 / 4000 : ℝ)) * (10 * L) = 160000 * L ^ (1 / 4000 : ℝ) * L := by ring
              _ ≤ L ^ (2 : ℝ) * L * L := by gcongr
              _ = L ^ (4 : ℝ) := hL4
        _ = (L ^ (2 : ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
        _ ≤ (Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) hL2_exp 2
        _ = Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h4 : 200 * Real.exp (L ^ (1 / 40000 : ℝ)) / sε ≤ Real.exp ((3 / 10 : ℝ) * L) := by
      rw [hsε_eq, div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, neg_neg]
      have h2000 : 2000 * L ^ (1 / 4000 : ℝ) ≤ Real.exp (L / 10) := by
        have h1 : L ^ (1 / 4000 : ℝ) ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10k]) (by norm_num)).trans (Real.rpow_one L).le
        have h2 : 2000 * L ≤ (L / 10) ^ 2 / 2 := by nlinarith only [hL10k]
        have h3 : (L / 10) ^ 2 / 2 ≤ Real.exp (L / 10) := by
          have := Real.sum_le_exp_of_nonneg (show 0 ≤ L / 10 by positivity) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
            pow_zero, pow_one, div_one, zero_add] at this
          nlinarith only [this, hL_pos]
        linarith only [h1, h2, h3]
      rw [Real.rpow_one] at hL40
      calc 200 * Real.exp (L ^ (1 / 40000 : ℝ)) * 10 * L ^ (1 / 4000 : ℝ)
          = (2000 * L ^ (1 / 4000 : ℝ)) * Real.exp (L ^ (1 / 40000 : ℝ)) := by ring
        _ ≤ Real.exp (L / 10) * Real.exp (L / 10) := mul_le_mul h2000 (Real.exp_le_exp.mpr (by linarith only [hL40])) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp ((2 / 10 : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((3 / 10 : ℝ) * L) := Real.exp_le_exp.mpr (by linarith only [hL_pos])
    exact ⟨by linarith only [hL10k], h1, h2, h3, h4⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L₀, hL₀⟩ := hev
  refine ⟨max X_P (max 100 (Real.exp L₀)), (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro X hX X' hX'_lo hX'_hi H' hH'_lo hH'_hi q _ hq_le χ
  set L : ℝ := Real.log X
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) (((le_max_left _ _).trans (le_max_right _ _)).trans hX)
  have hL_ge : L₀ ≤ L := by
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
  obtain ⟨hL10k, hblk_cmp, hHη_cmp, hfac_cmp, hXsε_cmp⟩ := hL₀ L hL_ge
  have hL_pos : 0 < L := by linarith
  have hX'_pos : 0 < X' := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hX'_lo
  set ε : ℝ := L ^ (-(1 / 2000 : ℝ))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hL_pos _
  set sε : ℝ := Real.sqrt (ε / 100)
  have hsε_pos : 0 < sε := Real.sqrt_pos.mpr (by positivity)
  have hsε_sq : sε ^ 2 = ε / 100 := Real.sq_sqrt (by positivity)
  set M : ℕ := ⌈40 / sε⌉₊ + 2
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hM40 : 40 / sε ≤ (M : ℝ) := by dsimp only [M]; push_cast; linarith [Nat.le_ceil (40 / sε)]
  set η : ℝ := min (sε / 800) (1 / 10)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 10 := min_le_right _ _
  have hη_le_sε : 80 * η ≤ sε / 10 := by have := min_le_left (sε / 800) (1 / 10); linarith
  set ε_blk : ℝ := ε / (64 * (M : ℝ))
  have hε_blk_pos : 0 < ε_blk := by positivity
  set K : ℝ := max 1 (Real.sqrt (2 * Real.pi * (Real.log (C_tail / ε_blk) + 2)))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_tail : C_tail * Real.exp (-K ^ 2 / (2 * Real.pi)) ≤ ε_blk := by
    have hsq : 2 * Real.pi * (Real.log (C_tail / ε_blk) + 2) ≤ K ^ 2 := by
      have h1 : Real.sqrt (2 * Real.pi * (Real.log (C_tail / ε_blk) + 2)) ≤ K := le_max_right _ _
      by_cases hnn : 0 ≤ 2 * Real.pi * (Real.log (C_tail / ε_blk) + 2)
      · exact (Real.sq_sqrt hnn).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2)
      · linarith [sq_nonneg K]
    have hdiv : Real.log (C_tail / ε_blk) ≤ K ^ 2 / (2 * Real.pi) := by rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hexp : Real.exp (-K ^ 2 / (2 * Real.pi)) ≤ ε_blk / C_tail := by
      rw [show -K ^ 2 / (2 * Real.pi) = -(K ^ 2 / (2 * Real.pi)) by ring, Real.exp_neg,
        show ε_blk / C_tail = (C_tail / ε_blk)⁻¹ by field_simp [hCtail.ne', hε_blk_pos.ne']]
      exact inv_anti₀ (by positivity) ((Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hdiv))
    exact (mul_le_mul_of_nonneg_left hexp hCtail.le).trans_eq (mul_div_cancel₀ ε_blk hCtail.ne')
  have hH_η : 400 / η ≤ H' := hHη_cmp.trans hH'_lo
  have hH_ge4 : 4 ≤ H' := (show (4 : ℝ) ≤ 400 / η by rw [le_div_iff₀ hη_pos]; linarith).trans hH_η
  have hH_sε : 100 / sε ≤ H' := (show 100 / sε ≤ 400 / η by
    have h1 : η ≤ sε / 800 := min_le_left _ _
    rw [div_le_div_iff₀ hsε_pos hη_pos]; linarith).trans hH_η
  have hX'_ge_exp : Real.exp ((3 / 10 : ℝ) * L) ≤ X' := by
    have h1 : X ^ (3 / 10 : ℝ) = Real.exp ((3 / 10 : ℝ) * L) := by rw [Real.rpow_def_of_pos hX_pos]; dsimp only [L]; ring_nf
    linarith
  have hX_sε : 200 * H' / sε ≤ X' :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH'_hi (by norm_num)) hsε_pos.le).trans (hXsε_cmp.trans hX'_ge_exp)
  have h16H_le_X' : 16 * H' ≤ X' := by
    have hsε1 : sε ≤ 1 := by
      have : sε ^ 2 ≤ 1 := by rw [hsε_sq]; exact (div_le_one (by norm_num)).mpr ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : -(1 / 2000 : ℝ) ≤ 0)).trans (by norm_num))
      nlinarith
    have : 16 * H' ≤ 200 * H' / sε := (le_div_iff₀ hsε_pos).mpr (by nlinarith)
    exact this.trans hX_sε
  have hX'_ge16 : 16 ≤ X' := by linarith
  -- Apply `tt25_mr_prop1_sifted_uncond` at `X'` and `2 * X'`!
  have hT_ok : ∀ Y : ℝ, X' ≤ Y → Y ≤ 2 * X' →
      1 ≤ Y / (H' / (2 * K / η)) ∧ Y / (H' / (2 * K / η)) ≤ Y / Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := fun Y hYlo _ => by
    have hY_pos : 0 < Y := by linarith
    have h1 : Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ H' / (2 * K / η) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) * Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) =
          Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      exact (mul_le_mul_of_nonneg_left hfac_cmp (Real.exp_pos _).le).trans (hsq.le.trans hH'_lo)
    refine ⟨(one_le_div (by positivity)).mpr ?_, div_le_div_of_nonneg_left hY_pos.le (Real.exp_pos _) h1⟩
    have hdiv_le : H' / (2 * K / η) ≤ H' := div_le_self (by linarith) (by rw [le_div_iff₀ hη_pos]; linarith)
    exact hdiv_le.trans (by linarith)
  have hX'_14 : X ^ (1 / 4 : ℝ) ≤ X' := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 10)).trans hX'_lo
  have h2X'_14 : X ^ (1 / 4 : ℝ) ≤ 2 * X' := hX'_14.trans (by linarith)
  have hp1 : ∫ t in Set.Icc (-(X' / (H' / (2 * K / η)))) (X' / (H' / (2 * K / η))), ‖siftedMuChiPoly χ (goodPred L) X' t‖ ^ 2 ≤ ε_blk / 4 := by
    have ht := hT_ok X' le_rfl (by linarith)
    have h := hprop1 X ((le_max_left _ _).trans hX) X' hX'_14 (by linarith) q hq_le χ (X' / (H' / (2 * K / η))) ht.1 ht.2
    linarith [hblk_cmp]
  have hp2 : ∫ t in Set.Icc (-((2 * X') / (H' / (2 * K / η)))) ((2 * X') / (H' / (2 * K / η))), ‖siftedMuChiPoly χ (goodPred L) (2 * X') t‖ ^ 2 ≤ ε_blk / 4 := by
    have ht := hT_ok (2 * X') (by linarith) le_rfl
    have h := hprop1 X ((le_max_left _ _).trans hX) (2 * X') h2X'_14 (by linarith) q hq_le χ ((2 * X') / (H' / (2 * K / η))) ht.1 ht.2
    linarith [hblk_cmp]
  -- Partition `[X', 2 * X']` into `M` subintervals `[X' + m * X'/M, X' + (m+1) * X'/M]`
  let f : ℝ → ℝ := fun x => ‖((1 / H' : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H'⌋₊,
    (if goodPred L n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0)‖ ^ 2
  have hf_int_all : IntegrableOn f (Set.Icc X' (2 * X')) volume := by
    have hf_meas : Measurable f := by
      have hm1 : Measurable (fun x : ℝ => ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H'⌋₊,
          (if goodPred L n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0)) := by
        have hfl1 : Measurable (fun x : ℝ => ⌊x⌋₊) := Nat.measurable_floor
        have hfl2 : Measurable (fun x : ℝ => ⌊x + H'⌋₊) := Nat.measurable_floor.comp (measurable_id.add measurable_const)
        exact Measurable.comp (g := fun p : ℕ × ℕ => ∑ n ∈ Finset.Ioc p.1 p.2,
          (if goodPred L n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0))
          (measurable_of_countable _) (hfl1.prodMk hfl2)
      exact ((measurable_const.mul hm1).norm).pow_const 2
    have hf_bd : ∀ x ∈ Set.Icc X' (2 * X'), ‖f x‖ ≤ 4 := fun x hx => by
      dsimp only [f]; rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsum : ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H'⌋₊, (if goodPred L n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0)‖ ≤ H' + 1 := by
        have h1 : ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H'⌋₊, (if goodPred L n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0)‖ ≤
            ((Finset.Ioc ⌊x⌋₊ ⌊x + H'⌋₊).card : ℝ) := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]))
          split_ifs
          · rw [norm_mul]; exact (mul_le_mul (norm_moebius_le_one_map n) (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
          · simp
        have h2 : ((Finset.Ioc ⌊x⌋₊ ⌊x + H'⌋₊).card : ℝ) ≤ H' + 1 := by
          rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
          linarith [Nat.floor_le (show 0 ≤ x + H' by linarith [hx.1]), Nat.lt_floor_add_one x]
        exact h1.trans h2
      have hdiv : (1 / H') * ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H'⌋₊, (if goodPred L n then (ArithmeticFunction.moebius n : ℂ) * χ n else 0)‖ ≤ 2 := by
        calc _ ≤ (1 / H') * (H' + 1) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 + 1 / H' := by field_simp [(by linarith : H' ≠ 0)]
          _ ≤ 2 := by have : 1 / H' ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith); linarith
      nlinarith [pow_le_pow_left₀ (by positivity) hdiv 2]
    exact (integrableOn_const (C := (4 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hf_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc hf_bd)
  let pt : ℕ → ℝ := fun m => X' + (m : ℝ) * (X' / (M : ℝ))
  have hpart : ∫ x in Set.Icc X' (2 * X'), f x = ∑ m ∈ Finset.range M, ∫ x in Set.Icc (pt m) (pt (m + 1)), f x := by
    have hpt0 : pt 0 = X' := by simp [pt]
    have hptM : pt M = 2 * X' := by dsimp only [pt]; field_simp [hM_pos.ne']; ring
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : X' ≤ 2 * X'), ← hptM, ← hpt0,
      ← intervalIntegral.sum_integral_adjacent_intervals fun m hm => ?_]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_of_le (by dsimp only [pt]; push_cast; nlinarith [div_nonneg hX'_pos.le hM_pos.le]),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    · have hmM : m + 1 ≤ M := hm
      have hsub : Set.uIcc (pt m) (pt (m + 1)) ⊆ Set.Icc X' (2 * X') := by
        rw [Set.uIcc_of_le (by dsimp only [pt]; push_cast; nlinarith [div_nonneg hX'_pos.le hM_pos.le])]
        intro x hx; refine ⟨by dsimp only [pt] at hx; nlinarith [hx.1, div_nonneg hX'_pos.le hM_pos.le], ?_⟩
        have h1 : pt (m + 1) ≤ pt M := by
          dsimp only [pt]; gcongr
        linarith [hx.2]
      exact (hf_int_all.mono_set hsub).intervalIntegrable
  have hblock : ∀ m ∈ Finset.range M, ∫ x in Set.Icc (pt m) (pt (m + 1)), f x ≤ (ε / (M : ℝ)) * X' := fun m hm => by
    have hpt_next : pt (m + 1) = pt m + X' / (M : ℝ) := by dsimp only [pt]; push_cast; ring
    have hlo : X' ≤ pt m := by dsimp only [pt]; linarith [mul_nonneg (Nat.cast_nonneg m) (div_nonneg hX'_pos.le hM_pos.le)]
    have hhi : pt m + X' / (M : ℝ) ≤ 2 * X' := by
      rw [← hpt_next]; dsimp only [pt]
      have h1 : ((m + 1 : ℕ) : ℝ) * (X' / (M : ℝ)) ≤ (M : ℝ) * (X' / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hm : m + 1 ≤ M)) (div_nonneg hX'_pos.le hM_pos.le)
      have h2 : (M : ℝ) * (X' / (M : ℝ)) = X' := mul_div_cancel₀ X' hM_pos.ne'
      linarith
    have hsub : Set.Icc (pt m) (pt m + X' / (M : ℝ)) ⊆ Set.Icc X' (2 * X') := fun x hx => ⟨hlo.trans hx.1, hx.2.trans hhi⟩
    rw [hpt_next]
    exact sifted_parseval_single_block χ (goodPred L) hε_pos hsε_pos hsε_sq hM_ge1 hM40 hη_pos hη_le hη_le_sε
      rfl hK_ge1 hK_tail hH_ge4 hH_sε hH_η hX'_ge16 hX_sε h16H_le_X' hlo hhi (hf_int_all.mono_set hsub) hp1 hp2 htail_bd
  calc (1 / X') * ∫ x in Set.Icc X' (2 * X'), f x
      = (1 / X') * ∑ m ∈ Finset.range M, ∫ x in Set.Icc (pt m) (pt (m + 1)), f x := by rw [hpart]
    _ ≤ (1 / X') * ∑ _m ∈ Finset.range M, ((ε / (M : ℝ)) * X') := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hblock) (by positivity)
    _ = (1 / X') * ((M : ℝ) * ((ε / (M : ℝ)) * X')) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ε := by field_simp [hX'_pos.ne', hM_pos.ne']

/-- Concrete non-vacuity witness for `MajorArcsParseval`. -/
example :
    ∃ X₀ : ℝ, 100 ≤ X₀ ∧
      (1 / X₀) * ∫ x in Set.Icc X₀ (2 * X₀),
        ‖((1 / Real.exp ((Real.log X₀) ^ (1 / 40000 : ℝ)) : ℝ) : ℂ) *
          ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + Real.exp ((Real.log X₀) ^ (1 / 40000 : ℝ))⌋₊,
            (if goodPred (Real.log X₀) n then (ArithmeticFunction.moebius n : ℂ) * (1 : DirichletCharacter ℂ 1) n else 0)‖ ^ 2 ≤
        (Real.log X₀) ^ (-(1 / 2000 : ℝ)) := by
  obtain ⟨X₀, hX₀, hmain⟩ := tt25_mr_short_interval_sifted_uncond
  refine ⟨max X₀ (Real.exp 100), hX₀.trans (le_max_left _ _), ?_⟩
  set X₁ := max X₀ (Real.exp 100)
  have hX1_ge : X₀ ≤ X₁ := le_max_left _ _
  have hX1_310 : X₁ ^ (3 / 10 : ℝ) ≤ X₁ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one X₁).le
  have hlogX1 : 100 ≤ Real.log X₁ := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 100) (le_max_right X₀ _)
  have hH_le : Real.exp ((1 / 2 : ℝ) * (Real.log X₁) ^ (1 / 40000 : ℝ)) ≤ Real.exp ((Real.log X₁) ^ (1 / 40000 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg (show 0 ≤ Real.log X₁ by linarith) (1 / 40000 : ℝ)])
  have h1q : ((1 : ℕ) : ℝ) ≤ (Real.log X₁) ^ (1 / 10000 : ℝ) := by
    simpa using Real.one_le_rpow (by linarith : (1 : ℝ) ≤ Real.log X₁) (by norm_num : (0 : ℝ) ≤ 1 / 10000)
  exact hmain X₁ hX1_ge X₁ hX1_310 le_rfl (Real.exp ((Real.log X₁) ^ (1 / 40000 : ℝ))) hH_le le_rfl 1 h1q 1

end BallotBessel.ShortExpSum
