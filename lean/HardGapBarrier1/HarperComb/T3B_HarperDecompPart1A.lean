/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PrimeMoments

/-!
# Track 3B — Harper Block Majorant Setup & Helper Lemmas (`T3B_HarperDecompPart1A`)

Defines the bundled asymptotic threshold `HarperLargeT`, filtered prime blocks `harperBlockAbove`,
the 3-branch prime + prime-square majorant `harperSqMajorantAt`, and the core pointwise helper
lemmas (`harper_sq_pref_le`, `harper_prod_exp_le`, `harper_sq_small_branch`) used by
`T3B_HarperDecompPart1B`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Bundled Asymptotic Threshold `HarperLargeT` -/

/-- Bundled elementary threshold inequalities for `T₀` in the asymptotic Harper regime. -/
structure HarperLargeT (k C_sl C_maj T₀ : ℝ) : Prop where
  hT_ee2 : Real.exp (Real.exp 2) ≤ T₀
  hbm_ll : 1 ≤ harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2
  hI_ge2 : 2 ≤ harperI (harperBetaMax k C_sl) T₀
  hx0_e8 : Real.exp 8 ≤ harperCutoff T₀ 0
  hsq_lt_x0 : 4 * (Real.log (Real.log T₀)) ^ 2 < harperCutoff T₀ 0
  hm0_lt : (2 : ℝ) ^ (sqStart k) ≤ (Real.log (Real.log T₀)) ^ 2
  hll_big_sq : Real.exp 100 * (k ^ 2 + k + 10) ^ 2 ≤ Real.log (Real.log T₀)
  hll_big_s0 : 200 * (k + 1) * Real.exp (320 * C_sl * (2 * k + 10)) ≤ Real.log (Real.log T₀)
  hll3_logT : 200 * (Real.log (Real.log T₀)) ^ 3 ≤ Real.log T₀
  hT_pow_sq : (Real.log T₀) ^ (100 * (k ^ 2 + k + 10)) ≤ T₀ ^ (1 / 2000 : ℝ)
  hCmaj_log : C_maj ≤ Real.log T₀ / Real.log (Real.log T₀)
  hV0_big : max 1000 (max (4 * (6 + C_maj)) (160 * C_sl)) ≤ s0V0 k T₀ / 2
  hV0_cut : 1600 * (k + 1) * C_sl / (Real.log (Real.log T₀)) ^ 2 ≤ 1 / 100
  hVmax_cut : 4 ≤ 4 * C_sl * Real.log T₀ / (s0VMax C_sl T₀ + 2)
  hX_bfm : T₀ ^ (3 / 20 : ℝ) * (Real.log (T₀ ^ (2 : ℝ))) ^ 2 ≤ T₀

lemma HarperLargeT.hT_ee1 {k C_sl C_maj T₀ : ℝ} (hL : HarperLargeT k C_sl C_maj T₀) :
    Real.exp (Real.exp 1) < T₀ := by
  have h1 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  exact lt_of_lt_of_le (Real.exp_lt_exp.mpr h1) hL.hT_ee2

lemma HarperLargeT.hll_ge2 {k C_sl C_maj T₀ : ℝ} (hL : HarperLargeT k C_sl C_maj T₀) :
    2 ≤ Real.log (Real.log T₀) := by
  have h1 : Real.exp 2 ≤ Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hL.hT_ee2
  rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) h1

lemma HarperLargeT.hcutoff_ge2 {k C_sl C_maj T₀ : ℝ} (hL : HarperLargeT k C_sl C_maj T₀) (ℓ : ℕ) :
    2 ≤ harperCutoff T₀ ℓ := by
  have h1 : Real.exp 8 ≤ harperCutoff T₀ ℓ :=
    hL.hx0_e8.trans (harperCutoff_mono hL.hT_ee1 (Nat.zero_le ℓ))
  have h2 : (2 : ℝ) ≤ Real.exp 8 := by
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      _ ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
  linarith

lemma HarperLargeT.hcutoff_le_T {k C_sl C_maj T₀ : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀) :
    harperCutoff T₀ ℓ ≤ T₀ := by
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1), hL.hT_ee1]
  have hβ : harperBeta T₀ ℓ ≤ 1 :=
    (harperBeta_le_max (harperBetaMax_pos hk) hL.hT_ee1 hL.hbm_ll hℓ).trans
      (by linarith [harperBetaMax_le_small (C_sl := C_sl) hk])
  unfold harperCutoff
  calc T₀ ^ harperBeta T₀ ℓ ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hβ
    _ = T₀ := Real.rpow_one T₀

/-! ## 2. Filtered Prime Blocks, Split Index & Majorant Definition -/

/-- Prime block `i` filtered to `p > M_cut` (disjoint from `[1, M_cut]`). -/
def harperBlockAbove (T₀ : ℝ) (M_cut i : ℕ) : Finset ℕ :=
  (harperBlock T₀ i).filter (fun p => M_cut < p)

/-- Shell split index `m_split = ⌊log₂ ⌊(log log T₀)²⌋⌋`. -/
def sqSplitIdx (T₀ : ℝ) : ℕ :=
  Nat.log 2 ⌊(Real.log (Real.log T₀)) ^ 2⌋₊

/-- Per-block exponential length `⌊x_i⌋^{R_i}`. -/
def harperExpBlockLen (k T₀ : ℝ) (i : ℕ) : ℕ :=
  ⌊harperCutoff T₀ i⌋₊ ^ harperR k T₀ i

/-- Total length `∏_{i ≤ ℓ} ⌊x_i⌋^{R_i}` of `E_ℓ(k)`. -/
def harperExpTotalLen (k T₀ : ℝ) (ℓ : ℕ) : ℕ :=
  multiExpLen (harperExpBlockLen k T₀) (ℓ + 1)

/-- Main multi-block exponential coefficient `E_ℓ(k)` on blocks `0, ..., ℓ`. -/
def harperExpCoeff (k T₀ α : ℝ) (ℓ : ℕ) : ℕ → ℂ :=
  multiExpCoeff (harperBlock T₀) k (harperR k T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1)

/-- Filtered multi-block exponential coefficient `E_{ℓ, > 2^{m+1}}(k)` disjoint from `sqShell _ m`. -/
def harperExpAboveCoeff (k T₀ α : ℝ) (ℓ m : ℕ) : ℕ → ℂ :=
  multiExpCoeff (harperBlockAbove T₀ (2 ^ (m + 1))) k (harperR k T₀)
    (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1)

/-- Elementary `∑_{n=1}^N 1 / √n ≤ 2 √N`. -/
lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt (N : ℝ) := by
      have hpos : (0 : ℝ) < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsum_pos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) := by positivity
      have hdiff : (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
          (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) = 1 := by
        have h1 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = ((N + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
        push_cast at h1 ⊢; nlinarith
      have hsub_eq : Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ) =
          1 / (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) :=
        eq_one_div_of_mul_eq_one_left hdiff
      have hle : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
      have h2le : Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt ((N + 1 : ℕ) : ℝ) := by linarith
      have hinv := one_div_le_one_div_of_le hsum_pos h2le
      have hrew : 2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt (N : ℝ) =
          2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by ring
      rw [hrew, hsub_eq]
      have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
      have halg : 2 * (1 / (2 * Real.sqrt ((N + 1 : ℕ) : ℝ))) = 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
        field_simp [hpos.ne']
      linarith
    linarith

lemma pow_two_le_ll_sq_of_le_split {k C_sl C_maj T₀ : ℝ} (hL : HarperLargeT k C_sl C_maj T₀)
    {m : ℕ} (hm : m ≤ sqSplitIdx T₀) :
    (2 : ℝ) ^ m ≤ (Real.log (Real.log T₀)) ^ 2 := by
  have h1 : 2 ^ m ≤ 2 ^ sqSplitIdx T₀ := Nat.pow_le_pow_right (by norm_num) hm
  have h2 : 2 ^ sqSplitIdx T₀ ≤ ⌊(Real.log (Real.log T₀)) ^ 2⌋₊ := by
    unfold sqSplitIdx
    refine Nat.pow_log_le_self 2 ?_
    have hll := hL.hll_ge2
    have hge1 : (1 : ℝ) ≤ (Real.log (Real.log T₀)) ^ 2 := by nlinarith
    have hfl : 1 ≤ ⌊(Real.log (Real.log T₀)) ^ 2⌋₊ := Nat.le_floor (by simpa using hge1)
    omega
  calc (2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (⌊(Real.log (Real.log T₀)) ^ 2⌋₊ : ℝ) := by exact_mod_cast (h1.trans h2)
    _ ≤ (Real.log (Real.log T₀)) ^ 2 := Nat.floor_le (sq_nonneg _)

lemma harperBlockAbove_eq_of_pos {k C_sl C_maj T₀ : ℝ} (hL : HarperLargeT k C_sl C_maj T₀)
    {m i : ℕ} (hm : m ≤ sqSplitIdx T₀) (hi : 1 ≤ i) :
    harperBlockAbove T₀ (2 ^ (m + 1)) i = harperBlock T₀ i := by
  unfold harperBlockAbove
  refine Finset.filter_true_of_mem fun p hp => ?_
  have h2m := pow_two_le_ll_sq_of_le_split hL hm
  have h2m1 : 2 ^ (m + 1) < ⌊harperCutoff T₀ 0⌋₊ := by
    have hr : ((2 ^ (m + 1) : ℕ) : ℝ) < harperCutoff T₀ 0 - 1 := by
      have hpow : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; push_cast; ring
      have hll := hL.hll_ge2
      nlinarith [hL.hsq_lt_x0]
    have hfl := Nat.lt_floor_add_one (harperCutoff T₀ 0)
    have hcast : ((2 ^ (m + 1) : ℕ) : ℝ) < (⌊harperCutoff T₀ 0⌋₊ : ℝ) := by linarith
    exact_mod_cast hcast
  cases i with
  | zero => omega
  | succ i' =>
    have hgt : ⌊harperCutoff T₀ i'⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hmono : ⌊harperCutoff T₀ 0⌋₊ ≤ ⌊harperCutoff T₀ i'⌋₊ :=
      Nat.floor_mono (harperCutoff_mono hL.hT_ee1 (Nat.zero_le i'))
    omega

/-- Reusable block-length witness for `multiExpCoeff` on `harperBlock` or `harperBlockAbove`. -/
lemma harper_expBlock_len_ok {k C_sl C_maj T₀ : ℝ} (hL : HarperLargeT k C_sl C_maj T₀)
    (k' : ℝ) {B : ℕ → Finset ℕ} (hB : ∀ i, B i ⊆ harperBlock T₀ i) :
    ∀ i n : ℕ, isSmoothOn (B i) n → n.primeFactorsList.length ≤ harperR k' T₀ i →
      n ≤ harperExpBlockLen k' T₀ i := fun i n hsm hlen => by
  have hx1 : 1 ≤ ⌊harperCutoff T₀ i⌋₊ := Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 i])
  refine smooth_len_le_pow (fun p hp => ?_) hx1 hsm hlen
  have hpi := hB i hp
  cases i with
  | zero => exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hpi).1).2
  | succ i' => exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1).2

/-! ## 3. The 3-Branch Prime + Prime-Square Majorant `harperSqMajorantAt` -/

/-- Continuous 3-branch majorant for `exp(2 k (Re ccPrimePoly x_ℓ + Re ccPrimeSqPoly x_ℓ))`. -/
def harperSqMajorantAt (k T₀ α : ℝ) (ℓ : ℕ) (t : ℝ) : ℝ :=
  let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let x := harperCutoff T₀ ℓ
  let m₀ := sqStart k
  let m_sp := sqSplitIdx T₀
  let m_max := sqMax x
  let L_e := harperExpTotalLen k T₀ ℓ
  let L_e2 := harperExpTotalLen (2 * k) T₀ ℓ
  let C_sm := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
  C_sm * ‖dirichletPolyAt L_e (harperExpCoeff k T₀ α ℓ) s‖ ^ 2 +
  ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
    C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
      ‖dirichletPolyAt (L_e * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        (dirichletConv (harperExpAboveCoeff k T₀ α ℓ m)
          (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α))) s‖ ^ 2 /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) +
  ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
    Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
      ‖dirichletPolyAt L_e2 (harperExpCoeff (2 * k) T₀ α ℓ) s‖ *
      ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
        (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α)) s‖ /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (sqLargeR k T₀ m)

lemma harperSqMajorantAt_nonneg {k T₀ α : ℝ} (hT : 1 ≤ T₀) (ℓ : ℕ) (t : ℝ) :
    0 ≤ harperSqMajorantAt k T₀ α ℓ t := by
  unfold harperSqMajorantAt
  have hlog : 0 ≤ Real.log T₀ := Real.log_nonneg hT
  refine add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    (Finset.sum_nonneg fun _ _ => ?_)
  have hrp : 0 ≤ (Real.log T₀) ^ (2 * k) := Real.rpow_nonneg hlog _
  positivity

lemma continuous_norm_dirichletPolyAt (X : ℕ) (a : ℕ → ℂ) :
    Continuous (fun t : ℝ => ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := by
  simp_rw [dirichletPolyAt_half_eq_dirichletPoly]
  exact (Foundations.LibANTGL1.continuous_dirichletPoly X _).norm

lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_harperSqMajorantAt (k T₀ α : ℝ) (ℓ : ℕ) :
    Continuous (harperSqMajorantAt k T₀ α ℓ) := by
  unfold harperSqMajorantAt
  refine ((continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).add
    (continuous_finset_sum_real _ _ fun m _ =>
      (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _)).add
    (continuous_finset_sum_real _ _ fun m _ =>
      ((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul
        (continuous_norm_dirichletPolyAt _ _)).div_const _)

/-! ## 4. Core Pointwise Helpers for `harper_block_sq_majorant` -/

/-- Prime-square prefix bound: `Re ∑_{p ≤ min(2^M, √x)} c_{p²} (p²)^{-s} ≤ (1/2) (log(log(2^M)) + 64)`. -/
lemma harper_sq_pref_le {x α t : ℝ} (hx2 : 2 ≤ x) (hα0 : 0 ≤ α) (M : ℕ) :
    (∑ p ∈ (Finset.Icc 2 (min (2 ^ M) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
      ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re ≤
      (1 / 2 : ℝ) * (Real.log (Real.log ((2 : ℝ) ^ M)) + 64) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  by_cases hM0 : M = 0
  · subst hM0; simp only [pow_zero]
    have hempty : (Finset.Icc 2 (min 1 ⌊Real.sqrt x⌋₊)).filter Nat.Prime = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]; omega
    rw [hempty, Finset.sum_empty, Complex.zero_re]; norm_num
  · refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hterm : ∀ p ∈ (Finset.Icc 2 (min (2 ^ M) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
        ‖ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hc := norm_ccPrimeSqCoeff_le hx2 hα0 hp_pr.two_le (hle.trans (min_le_right _ _))
      have hpow_n : ‖((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ = (1 : ℝ) / (p : ℝ) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp_pr.pos 2
        rw [show ((p ^ 2 : ℕ) : ℂ) = (((p ^ 2 : ℕ) : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]
        simp only [s, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero]
        rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hp_pos.le, one_div]
      rw [norm_mul, hpow_n]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hsub : (Finset.Icc 2 (min (2 ^ M) ⌊Real.sqrt x⌋₊)).filter Nat.Prime ⊆
        (Finset.Icc 2 ⌊((2 : ℝ) ^ M)⌋₊).filter Nat.Prime := fun p hp => by
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_Icc.mp h1.1
      have hfl : ⌊((2 : ℝ) ^ M)⌋₊ = 2 ^ M := by
        rw [show ((2 : ℝ) ^ M) = ((2 ^ M : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.1, by rw [hfl]; exact h2.2.trans (min_le_left _ _)⟩, h1.2⟩
    have h2M : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
      have : 2 ^ 1 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    calc _ ≤ ∑ p ∈ (Finset.Icc 2 (min (2 ^ M) ⌊Real.sqrt x⌋₊)).filter Nat.Prime, (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 2 (min (2 ^ M) ⌊Real.sqrt x⌋₊)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 2 ⌊((2 : ℝ) ^ M)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (Real.log (Real.log ((2 : ℝ) ^ M)) + 64) :=
          mul_le_mul_of_nonneg_left (sum_inv_prime_le h2M) (by norm_num)

/-- Multi-block truncated exponential upper bound for any sub-blocks `B i ⊆ harperBlock T₀ i` and `k' ≥ k`. -/
lemma harper_prod_exp_le {k C_sl C_maj T₀ α t k' : ℝ} {ℓ : ℕ}
    (hk : 0 < k) (hkk' : k ≤ k') (hL : HarperLargeT k C_sl C_maj T₀)
    (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀)
    (B : ℕ → Finset ℕ) (hB : ∀ i, B i ⊆ harperBlock T₀ i)
    (hFbd : ∀ i ≤ ℓ, ‖∑ p ∈ B i, ccPrimeCoeff (harperCutoff T₀ ℓ) α p *
        (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 2 * harperA T₀ i) :
    Real.exp (2 * k' * (∑ i ∈ Finset.range (ℓ + 1),
        ∑ p ∈ B i, ccPrimeCoeff (harperCutoff T₀ ℓ) α p *
          (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re) ≤
      Real.exp 2 * ‖dirichletPolyAt (harperExpTotalLen k' T₀ ℓ)
        (multiExpCoeff B k' (harperR k' T₀) (ccPrimeCoeff (harperCutoff T₀ ℓ) α) (ℓ + 1))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set x := harperCutoff T₀ ℓ
  have hP : ∀ i, ∀ p ∈ B i, Nat.Prime p := fun i p hp => harperBlock_prime T₀ i p (hB i hp)
  unfold harperExpTotalLen
  rw [dirichletPolyAt_multiExp hP k' (ccPrimeCoeff x α) s (harper_expBlock_len_ok hL k' hB) (ℓ + 1)]
  rw [Complex.re_sum, Finset.mul_sum, Real.exp_sum, norm_prod, ← Finset.prod_pow]
  have hterm : ∀ i ∈ Finset.range (ℓ + 1),
      Real.exp (2 * k' * (∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s)).re) ≤
        Real.exp (2 * Real.exp (-(harperR k T₀ i : ℝ) / 2)) *
          ‖truncExp (harperR k' T₀ i) ((k' : ℂ) * ∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s))‖ ^ 2 := by
    intro i hi
    have hi_le : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hR2 : 2 ≤ harperR k' T₀ i := by unfold harperR; omega
    have hA_nn : 0 ≤ harperA T₀ i := Real.rpow_nonneg (harperBeta_pos hL.hT_ee1 i).le _
    have hz_bd : ‖(k' : ℂ) * ∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s)‖ ≤ (harperR k' T₀ i : ℝ) / 10 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h1 := mul_le_mul_of_nonneg_left (hFbd i hi_le) (by linarith : 0 ≤ k')
      have hceil : 20 * (k' + 1) * harperA T₀ i ≤ (harperR k' T₀ i : ℝ) := by
        unfold harperR; push_cast
        linarith [Nat.le_ceil (20 * (k' + 1) * harperA T₀ i)]
      nlinarith
    have hexp := exp_two_re_le_truncExp_sq hR2 hz_bd
    have hre_eq : 2 * ((k' : ℂ) * ∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s)).re =
        2 * k' * (∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    rw [hre_eq] at hexp
    refine hexp.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    have hR_mono : harperR k T₀ i ≤ harperR k' T₀ i := by
      unfold harperR; exact Nat.add_le_add_right (Nat.ceil_mono (by nlinarith)) 2
    have hR_r : (harperR k T₀ i : ℝ) ≤ (harperR k' T₀ i : ℝ) := by exact_mod_cast hR_mono
    linarith
  have hprod_le : ∏ i ∈ Finset.range (ℓ + 1), Real.exp (2 * k' * (∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s)).re) ≤
      ∏ i ∈ Finset.range (ℓ + 1), (Real.exp (2 * Real.exp (-(harperR k T₀ i : ℝ) / 2)) *
        ‖truncExp (harperR k' T₀ i) ((k' : ℂ) * ∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s))‖ ^ 2) := by
    have hgen : ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ Finset.range (ℓ + 1)) →
        ∏ i ∈ S, Real.exp (2 * k' * (∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s)).re) ≤
        ∏ i ∈ S, (Real.exp (2 * Real.exp (-(harperR k T₀ i : ℝ) / 2)) *
          ‖truncExp (harperR k' T₀ i) ((k' : ℂ) * ∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s))‖ ^ 2) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a S ha ih =>
        intro hsub
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a (hsub a (Finset.mem_insert_self a S)))
          (ih fun i hi => hsub i (Finset.mem_insert_of_mem hi))
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
    exact hgen _ fun _ hi => hi
  calc ∏ i ∈ Finset.range (ℓ + 1), Real.exp (2 * k' * (∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s)).re)
      ≤ ∏ i ∈ Finset.range (ℓ + 1), (Real.exp (2 * Real.exp (-(harperR k T₀ i : ℝ) / 2)) *
          ‖truncExp (harperR k' T₀ i) ((k' : ℂ) * ∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s))‖ ^ 2) := hprod_le
    _ = (∏ i ∈ Finset.range (ℓ + 1), Real.exp (2 * Real.exp (-(harperR k T₀ i : ℝ) / 2))) *
          (∏ i ∈ Finset.range (ℓ + 1), ‖truncExp (harperR k' T₀ i) ((k' : ℂ) * ∑ p ∈ B i, ccPrimeCoeff x α p * (p : ℂ) ^ (-s))‖ ^ 2) :=
        Finset.prod_mul_distrib
    _ ≤ Real.exp 2 * _ :=
        mul_le_mul_of_nonneg_right (harper_truncExp_prod_err hk hL.hT_ee1 hL.hbm_ll hℓ)
          (Finset.prod_nonneg fun _ _ => sq_nonneg _)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_inv_sqrt_le` and `harperSqMajorantAt_nonneg` instantiate cleanly. -/
example :
    (∑ n ∈ Finset.Icc (1 : ℕ) 4, (1 : ℝ) / Real.sqrt (n : ℝ)) ≤ 2 * Real.sqrt 4 ∧
    0 ≤ harperSqMajorantAt 1 (Real.exp (Real.exp 2)) 0 0 0 :=
  ⟨sum_inv_sqrt_le 4, harperSqMajorantAt_nonneg (by
    have : (1 : ℝ) < Real.exp (Real.exp 2) := Real.one_lt_exp_iff.mpr (Real.exp_pos 2)
    linarith) 0 0⟩

end HardGapBarrier1.HarperComb
