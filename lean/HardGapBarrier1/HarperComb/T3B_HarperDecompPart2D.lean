/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart2C

/-!
# Track 3B — Harper Regions 1 (`T_hol`) & 2 (`S_hol(j, ℓ)`) Integral Bounds (`T3B_HarperDecompPart2D`)

Proves the integral/sum bounds for Regions 1 & 2 of `harperMajorantTotal` under any
`HarperMeasureModel k C_sl T₀`:
1. `harper_sqLarge_sqrt_decay`: square-root probability decay for large prime-square shells.
2. `harper_eval_sqMajorantAt_le`: Region 1 (`T_hol`) bound on `harperSqMajorantAt`.
3. `harper_region1_bound` & `harper_region2_bound`: complete Regions 1 & 2 bounds with
   `∑_{1 ≤ j ≤ ℓ < I} exp(-5 / β_j) ≤ 1`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Elementary Exponential & Large-Shell Helpers -/

lemma exp_k2_logScale {k T₀ α : ℝ} (hT : Real.exp 2 ≤ T₀) (hα_half : α ≤ 1 / 2) :
    Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) =
      Real.exp (90 * k ^ 2) * (logScale T₀ α) ^ (k ^ 2) := by
  have hls : 0 < logScale T₀ α := lt_of_lt_of_le (by norm_num) (logScale_ge_two hT hα_half)
  rw [mul_add, Real.exp_add, mul_comm (k ^ 2) (Real.log _), ← Real.rpow_def_of_pos hls, mul_comm (k ^ 2) 90,
    mul_comm]

lemma one_le_logScale_rpow {k T₀ α : ℝ} (hT : Real.exp 2 ≤ T₀) (hα_half : α ≤ 1 / 2) :
    (1 : ℝ) ≤ (logScale T₀ α) ^ (k ^ 2) :=
  Real.one_le_rpow (by linarith [logScale_ge_two hT hα_half]) (sq_nonneg k)

lemma logScale_le_log {T₀ α : ℝ} : logScale T₀ α ≤ Real.log T₀ := min_le_left _ _

lemma harperBeta_sub_one_inv {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀) {j : ℕ} (hj1 : 1 ≤ j) :
    1 / harperBeta T₀ (j - 1) = 20 / harperBeta T₀ j := by
  have hβ_pos : 0 < harperBeta T₀ j := harperBeta_pos hT j
  have hrat := harperBeta_ratio (T₀ := T₀) (Nat.sub_le j 1)
  have hsub : j - (j - 1) = 1 := by omega
  rw [hsub, pow_one] at hrat
  rw [hrat]; field_simp [hβ_pos.ne']

lemma pow_twenty_ge_add_one (d : ℕ) : (d : ℝ) + 1 ≤ (20 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]; push_cast; linarith

/-- Double-sum Chebyshev decay: `∑_{1 ≤ j < I} ∑_{j ≤ ℓ < I} exp(-5 / β_j) ≤ 1`. -/
lemma harper_double_sum_exp_decay {k C_sl C_maj T₀ : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) :
    ∑ j ∈ Finset.Ico 1 (harperI (harperBetaMax k C_sl) T₀),
      ∑ _ℓ ∈ Finset.Ico j (harperI (harperBetaMax k C_sl) T₀),
        Real.exp (-5 / harperBeta T₀ j) ≤ 1 := by
  set I := harperI (harperBetaMax k C_sl) T₀
  have hβ_max_pos : 0 < harperBetaMax k C_sl := harperBetaMax_pos hk
  have hI2 : 2 ≤ I := hL.hI_ge2
  have hterm : ∀ j ∈ Finset.Ico 1 I,
      ∑ _ℓ ∈ Finset.Ico j I, Real.exp (-5 / harperBeta T₀ j) ≤ Real.exp (-((I - j : ℕ) : ℝ)) := by
    intro j hj
    have hj_lt : j < I := (Finset.mem_Ico.mp hj).2
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    set d : ℕ := I - 1 - j
    have hd_eq : I - j = d + 1 := by omega
    have hβ_last : harperBeta T₀ (I - 1) ≤ (1 : ℝ) / 10 ^ 10 :=
      (harperBeta_le_max hβ_max_pos hL.hT_ee1 hL.hbm_ll (by omega)).trans (harperBetaMax_le_small hk)
    have hβj_pos : 0 < harperBeta T₀ j := harperBeta_pos hL.hT_ee1 j
    have hβj_eq : harperBeta T₀ j = harperBeta T₀ (I - 1) * (1 / 20 : ℝ) ^ d :=
      harperBeta_ratio (Nat.le_sub_one_of_lt hj_lt)
    have h20d := pow_twenty_ge_add_one d
    have hβj_le : harperBeta T₀ j ≤ 1 / (2 * ((I - j : ℕ) : ℝ)) := by
      rw [hβj_eq, hd_eq, one_div, inv_pow]
      have hpos : (0 : ℝ) < (20 : ℝ) ^ d := by positivity
      have h1 : harperBeta T₀ (I - 1) * ((20 : ℝ) ^ d)⁻¹ ≤ (1 / 2) * (((d : ℝ) + 1))⁻¹ := by
        refine mul_le_mul (by linarith) (inv_anti₀ (by positivity) h20d) (by positivity) (by norm_num)
      push_cast; rw [one_div, mul_inv]; linarith
    have hinv_ge : 2 * ((I - j : ℕ) : ℝ) ≤ 1 / harperBeta T₀ j := by
      have hpos : (0 : ℝ) < ((I - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < I - j)
      rw [le_div_iff₀ hβj_pos]
      have := (le_div_iff₀ (by positivity : 0 < 2 * ((I - j : ℕ) : ℝ))).mp hβj_le
      linarith
    have hexp_le : Real.exp (-5 / harperBeta T₀ j) ≤
        Real.exp (-((I - j : ℕ) : ℝ)) * Real.exp (-((I - j : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h5 : -5 / harperBeta T₀ j = -5 * (1 / harperBeta T₀ j) := by ring
      linarith
    have hxe : ((I - j : ℕ) : ℝ) * Real.exp (-((I - j : ℕ) : ℝ)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp ((I - j : ℕ) : ℝ)]
    calc ((I - j : ℕ) : ℝ) * Real.exp (-5 / harperBeta T₀ j)
        ≤ ((I - j : ℕ) : ℝ) * (Real.exp (-((I - j : ℕ) : ℝ)) * Real.exp (-((I - j : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
      _ = (((I - j : ℕ) : ℝ) * Real.exp (-((I - j : ℕ) : ℝ))) * Real.exp (-((I - j : ℕ) : ℝ)) := by ring
      _ ≤ 1 * Real.exp (-((I - j : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hxe (Real.exp_pos _).le
      _ = Real.exp (-((I - j : ℕ) : ℝ)) := one_mul _
  refine (Finset.sum_le_sum hterm).trans ?_
  have hinj : Set.InjOn (fun j : ℕ => I - j) ((Finset.Ico 1 I : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha' := Finset.mem_Ico.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_Ico.mp (Finset.mem_coe.mp hb)
    omega
  have himg : (Finset.Ico 1 I).image (fun j : ℕ => I - j) ⊆ Finset.Icc 1 I := by
    intro r hr; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    have hj' := Finset.mem_Ico.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc ∑ j ∈ Finset.Ico 1 I, Real.exp (-((I - j : ℕ) : ℝ))
      = ∑ r ∈ (Finset.Ico 1 I).image (fun j : ℕ => I - j), Real.exp (-(r : ℝ)) :=
        (Finset.sum_image (f := fun r : ℕ => Real.exp (-(r : ℝ))) hinj).symm
    _ ≤ ∑ r ∈ Finset.Icc 1 I, Real.exp (-(r : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => (Real.exp_pos _).le
    _ ≤ 1 := sum_exp_neg_Icc_le_one (a := 1) (b := I) le_rfl

/-- Large-shell square-root bound: for `m_sp < m ≤ m_max`, `eval_unw` of `‖Q_m^{r_m}‖²` divided by
`(2^{-m/10})^{r_m}` satisfies `√(eval_unw) / (2^{-m/10})^{r_m} ≤ √(C_mom * W) * (log T₀)^{-50(k²+k+10)}`. -/
lemma harper_sqLarge_sqrt_decay {k C_sl C_maj T₀ α : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (M : HarperMeasureModel k C_sl T₀)
    {ℓ m : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀)
    (hm_lo : sqSplitIdx T₀ < m) (hm_hi : m ≤ sqMax (harperCutoff T₀ ℓ)) :
    Real.sqrt (M.eval_unw (fun t =>
      ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
        (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) (sqLargeR k T₀ m) (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m ≤
      Real.sqrt (M.C_mom * M.W) * (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))) := by
  have hT := hL.hT_ee1
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT)
  have hm_r_hi := harper_sqLarge_hm_hi hk hL hℓ hm_hi
  have hm_2_gt : (Real.log (Real.log T₀)) ^ 2 < (2 : ℝ) ^ m := by
    have h1 : ⌊(Real.log (Real.log T₀)) ^ 2⌋₊ < 2 ^ (sqSplitIdx T₀ + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 2 ^ (sqSplitIdx T₀ + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_lo
    have h3 : (Real.log (Real.log T₀)) ^ 2 < (⌊(Real.log (Real.log T₀)) ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4 : (⌊(Real.log (Real.log T₀)) ^ 2⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
      have : ⌊(Real.log (Real.log T₀)) ^ 2⌋₊ + 1 ≤ 2 ^ m := by omega
      exact_mod_cast this
    linarith
  have hm8 : 8 ≤ m := by
    have hlt : (2 : ℝ) ^ sqStart k < (2 : ℝ) ^ m := lt_of_le_of_lt hL.hm0_lt hm_2_gt
    have hnat : sqStart k < m := by
      by_contra hle; push Not at hle
      have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ sqStart k := pow_le_pow_right₀ (by norm_num) hle
      linarith
    have := le_max_left 8 (8 * Nat.ceil (Real.log (1000 * (k + 1)) / Real.log 2))
    unfold sqStart at hnat; omega
  have hr1 : 1 ≤ sqLargeR k T₀ m := by
    unfold sqLargeR
    refine le_min (Nat.ceil_pos.mpr (by have := hL.hll_ge2; positivity)) (Nat.le_floor ?_)
    have hden_pos : 0 < ((m + 1 : ℕ) : ℝ) * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
    rw [le_div_iff₀ hden_pos]; push_cast at hm_r_hi ⊢; linarith
  let r := sqLargeR k T₀ m
  let X := (2 ^ (2 * (m + 1))) ^ r
  have hX2 : 2 ≤ X := by
    have hbase : 2 ≤ 2 ^ (2 * (m + 1)) := Nat.le_self_pow (by omega) 2
    exact le_trans hbase (Nat.le_self_pow (by omega) _)
  have hXlen : (X : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) :=
    (sqLargeLen_le hT m).trans (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
  have hpoly := M.eval_unw_poly X
    (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) r (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α))
    hX2 hXlen (harper_sqShell_smooth_T hk hL hℓ m r _)
    (fun p s n hp hs hn han => by rw [sqHomCoeff_prime_pow_zero p s n hp hs hn han, norm_zero]; positivity)
  have hdiag : dirichletPolyDiag X _ ≤ (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ r :=
    sqShell_diag_hom_le hL hα0 ℓ m r
  have hfac : (Nat.factorial r : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hW_le : M.C_mom * M.W_unw ≤ M.C_mom * M.W := mul_le_mul_of_nonneg_left M.hW_le M.hC_mom_pos.le
  have heval_le : M.eval_unw (fun t : ℝ =>
      ‖dirichletPolyAt X (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) r (ccPrimeSqCoeff (harperCutoff T₀ ℓ) α))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      (M.C_mom * M.W) * (((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ r) := by
    have hCM := M.hC_mom_pos; have hW := M.hW_pos
    calc M.eval_unw _ ≤ M.C_mom * M.W_unw * dirichletPolyDiag X _ := hpoly
      _ ≤ M.C_mom * M.W * ((Nat.factorial r : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ r) :=
          mul_le_mul hW_le hdiag (dirichletPolyDiag_nonneg _ _) (by positivity)
      _ ≤ M.C_mom * M.W * ((r : ℝ) ^ r * ((2 : ℝ) ^ (-(m : ℝ))) ^ r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)
      _ = M.C_mom * M.W * (((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ r) := by rw [mul_pow]
  have hden_pos : 0 < ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r := by positivity
  have hdec := sqLarge_decay_le hk hT hL.hll_big_sq hL.hT_pow_sq hm8 hm_2_gt hm_r_hi
  have hCM := M.hC_mom_pos; have hW := M.hW_pos
  have hdiv_sqrt : Real.sqrt (((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ r) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r =
      Real.sqrt ((((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r) := by
    rw [div_pow, Real.sqrt_div (by positivity), pow_right_comm ((2 : ℝ) ^ (-(m : ℝ) / 10)) 2 r,
      Real.sqrt_sq hden_pos.le]
  calc Real.sqrt (M.eval_unw _) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r
      ≤ Real.sqrt (M.C_mom * M.W * (((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ r)) /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt heval_le) hden_pos.le
    _ = Real.sqrt (M.C_mom * M.W) *
          (Real.sqrt (((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ r) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r) := by
        rw [Real.sqrt_mul (by positivity), mul_div_assoc]
    _ = Real.sqrt (M.C_mom * M.W) *
          Real.sqrt ((((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r) := by
        rw [hdiv_sqrt]
    _ ≤ Real.sqrt (M.C_mom * M.W) * Real.sqrt ((Real.log T₀) ^ (-(100 * (k ^ 2 + k + 10)))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdec) (Real.sqrt_nonneg _)
    _ = Real.sqrt (M.C_mom * M.W) * (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))) := by
        rw [Real.sqrt_eq_rpow ((Real.log T₀) ^ _), ← Real.rpow_mul hlogT_pos.le]; congr 2; ring

lemma sqMax_card_le_log {k C_sl C_maj T₀ : ℝ} (hk : 0 < k) (hL : HarperLargeT k C_sl C_maj T₀)
    {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀) (a : ℕ) :
    ((Finset.Icc a (sqMax (harperCutoff T₀ ℓ))).card : ℝ) ≤ Real.log T₀ := by
  have h1 : (Finset.Icc a (sqMax (harperCutoff T₀ ℓ))).card ≤ sqMax (harperCutoff T₀ ℓ) + 1 := by
    rw [Nat.card_Icc]; omega
  have h2 := harper_sqLarge_hm_hi hk hL hℓ (m := sqMax (harperCutoff T₀ ℓ)) le_rfl
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogT_pos : 0 < Real.log T₀ :=
    Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hL.hT_ee1)
  calc ((Finset.Icc a (sqMax (harperCutoff T₀ ℓ))).card : ℝ)
      ≤ ((sqMax (harperCutoff T₀ ℓ) + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ 2 * (((sqMax (harperCutoff T₀ ℓ) + 1 : ℕ) : ℝ) * Real.log 2) := by nlinarith
    _ ≤ Real.log T₀ := by linarith

/-! ## 2. Region 1 (`T_hol`) Bound -/

lemma HarperMeasureModel.eval_add3 {k C_sl T₀ : ℝ} (M : HarperMeasureModel k C_sl T₀)
    {f₁ f₂ f₃ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    M.eval (fun t => f₁ t + f₂ t + f₃ t) ≤ M.eval f₁ + M.eval f₂ + M.eval f₃ := by
  have ha := M.eval_add (fun t => f₁ t + f₂ t) f₃ (h₁.add h₂) h₃
  have hb := M.eval_add f₁ f₂ h₁ h₂
  linarith

lemma HarperMeasureModel.eval_add4 {k C_sl T₀ : ℝ} (M : HarperMeasureModel k C_sl T₀)
    {f₁ f₂ f₃ f₄ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃)
    (h₄ : Continuous f₄) :
    M.eval (fun t => f₁ t + f₂ t + f₃ t + f₄ t) ≤ M.eval f₁ + M.eval f₂ + M.eval f₃ + M.eval f₄ := by
  have ha := M.eval_add (fun t => f₁ t + f₂ t + f₃ t) f₄ ((h₁.add h₂).add h₃) h₄
  have hb := M.eval_add3 h₁ h₂ h₃
  linarith

/-- Bound on `M.eval (harperSqMajorantAt k T₀ α ℓ)` for any `ℓ < I`. -/
theorem harper_eval_sqMajorantAt_le {k C_sl C_maj T₀ α : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (M : HarperMeasureModel k C_sl T₀)
    {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀) :
    M.eval (harperSqMajorantAt k T₀ α ℓ) ≤
      (2 * Real.exp (2 * k * ((sqStart k : ℝ) + 80) + 2 + 90 * k ^ 2) +
       Real.exp (180 * k ^ 2 + 120 * k + 1)) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) := by
  have hT := hL.hT_ee1
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hT.le
  have hlogT_ge1 : 1 ≤ Real.log T₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans (Real.exp_le_exp.mpr (by norm_num)) hT_e2)
  set x := harperCutoff T₀ ℓ
  set m₀ := sqStart k
  set m_sp := sqSplitIdx T₀
  set m_max := sqMax x
  set C_sm := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
  -- Split `harperSqMajorantAt` into its 3 summands via `M.eval_add`
  have hcont1 : Continuous (fun t : ℝ => C_sm * ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ)
      (harperExpCoeff k T₀ α ℓ) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) :=
    continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)
  have hcont2 : Continuous (fun t : ℝ => ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
      C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
        ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
          (dirichletConv (harperExpAboveCoeff k T₀ α ℓ m)
            (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α)))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) :=
    continuous_finset_sum_real _ _ fun _ _ => (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _
  have hcont3 : Continuous (fun t : ℝ => ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
      Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
        ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (harperExpCoeff (2 * k) T₀ α ℓ)
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
          (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m) :=
    continuous_finset_sum_real _ _ fun _ _ =>
      ((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul (continuous_norm_dirichletPolyAt _ _)).div_const _
  have hCM := M.hC_mom_pos; have hW := M.hW_pos
  have hsplit : M.eval (harperSqMajorantAt k T₀ α ℓ) ≤
      M.eval (fun t : ℝ => C_sm * ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ)
        (harperExpCoeff k T₀ α ℓ) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) +
      M.eval (fun t : ℝ => ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
        C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
          ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (harperExpAboveCoeff k T₀ α ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α)))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) +
      M.eval (fun t : ℝ => ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
        Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
          ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (harperExpCoeff (2 * k) T₀ α ℓ)
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m) := by
    have hfun : harperSqMajorantAt k T₀ α ℓ = fun t : ℝ =>
        (C_sm * ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ) (harperExpCoeff k T₀ α ℓ)
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 +
        ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
          C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (harperExpAboveCoeff k T₀ α ℓ m)
                (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α)))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) +
        ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
          Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
            ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (harperExpCoeff (2 * k) T₀ α ℓ)
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
              (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m := rfl
    rw [hfun]
    exact M.eval_add3 hcont1 hcont2 hcont3
  -- Branch 1: main truncated exponential
  have hb1 : M.eval (fun t : ℝ => C_sm * ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ)
      (harperExpCoeff k T₀ α ℓ) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) := by
    calc _ ≤ C_sm * M.eval (fun t : ℝ => ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ)
            (harperExpCoeff k T₀ α ℓ) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) :=
          M.eval_smul C_sm _ (Real.exp_pos _).le (continuous_norm_sq_dirichletPolyAt _ _)
      _ ≤ C_sm * (M.C_mom * M.W * Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90))) :=
          mul_le_mul_of_nonneg_left (M.eval_exp_poly α hα0 hα_half ℓ hℓ) (Real.exp_pos _).le
      _ = _ := by
          rw [exp_k2_logScale hT_e2 hα_half]; dsimp only [C_sm]
          rw [Real.exp_add (2 * k * ((m₀ : ℝ) + 80) + 2) (90 * k ^ 2)]; ring
  -- Branch 2: small prime-square shells (`m₀ ≤ m ≤ min m_sp m_max`)
  have hb2 : M.eval (fun t : ℝ => ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
      C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
        ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
          (dirichletConv (harperExpAboveCoeff k T₀ α ℓ m)
            (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α)))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) ≤
      Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) := by
    refine (M.eval_finset_sum _ _ fun _ _ => (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _).trans ?_
    have hterm : ∀ m ∈ Finset.Icc m₀ (min m_sp m_max),
        M.eval (fun t : ℝ => C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
          ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (harperExpAboveCoeff k T₀ α ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α)))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) ≤
        (Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2)) *
          (2 : ℝ) ^ (-(m : ℝ)) := by
      intro m hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
      set c_m : ℝ := C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)
      have hrew : (fun t : ℝ => C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
          ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (harperExpAboveCoeff k T₀ α ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α)))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) =
          (fun t : ℝ => c_m * ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (harperExpAboveCoeff k T₀ α ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (ccPrimeSqCoeff x α)))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by ext t; dsimp only [c_m]; ring
      rw [hrew]
      have hfac : (Nat.factorial (sqSmallR m) : ℝ) ≤ (sqSmallR m : ℝ) ^ sqSmallR m := by
        exact_mod_cast Nat.factorial_le_pow (sqSmallR m)
      have hdec := sqSmall_decay_le hk hm_lo
      have hpow_eq : ((sqSmallR m : ℝ) ^ sqSmallR m * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m) /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) =
          (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m := by
        rw [← mul_pow, pow_mul, ← div_pow]
      calc M.eval _ ≤ c_m * M.eval _ := M.eval_smul _ _ (by positivity) (continuous_norm_sq_dirichletPolyAt _ _)
        _ ≤ c_m * (M.C_mom * M.W * Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
              ((Nat.factorial (sqSmallR m) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) :=
            mul_le_mul_of_nonneg_left (M.eval_exp_sq_poly α hα0 hα_half ℓ hℓ m hm_lo hm_hi) (by positivity)
        _ ≤ c_m * (M.C_mom * M.W * Real.exp (k ^ 2 * (Real.log (logScale T₀ α) + 90)) *
              ((sqSmallR m : ℝ) ^ sqSmallR m * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)) (by positivity)
        _ = (Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2)) *
              (Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
                (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m) := by
            rw [← hpow_eq, exp_k2_logScale hT_e2 hα_half]; dsimp only [c_m, C_sm]
            rw [Real.exp_add (2 * k * ((m₀ : ℝ) + 80) + 2) (90 * k ^ 2)]; ring
        _ ≤ _ := by
            have hls_nn : 0 ≤ (logScale T₀ α) ^ (k ^ 2) := by linarith [one_le_logScale_rpow (k := k) hT_e2 hα_half]
            exact mul_le_mul_of_nonneg_left hdec (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsum1 : ∑ m ∈ Finset.Icc m₀ (min m_sp m_max), (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 :=
      sum_two_rpow_neg_Icc_le_one (a := m₀) (b := min m_sp m_max) (le_trans (by norm_num) (le_max_left 8 _))
    have hcoeff_nn : 0 ≤ Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + 90 * k ^ 2) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) := by
      have := one_le_logScale_rpow (k := k) hT_e2 hα_half; positivity
    nlinarith
  -- Branch 3: large prime-square shells (`m_sp < m ≤ m_max`) via `eval_le_log_unw` + `eval_unw_cs`
  have hb3 : M.eval (fun t : ℝ => ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
      Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
        ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (harperExpCoeff (2 * k) T₀ α ℓ)
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
          (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m) ≤
      Real.exp (180 * k ^ 2 + 120 * k + 1) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) := by
    refine (M.eval_finset_sum _ _ fun _ _ =>
      ((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul
        (continuous_norm_dirichletPolyAt _ _)).div_const _).trans ?_
    have hE2k_unw : Real.sqrt (M.eval_unw (fun t : ℝ =>
        ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (harperExpCoeff (2 * k) T₀ α ℓ)
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) ≤
        Real.sqrt (M.C_mom * M.W) * Real.exp (180 * k ^ 2) * (Real.log T₀) ^ (2 * k ^ 2) := by
      have hlen2k : (harperExpTotalLen (2 * k) T₀ ℓ : ℝ) ≤ T₀ ^ (3 / 20 : ℝ) :=
        (harper_multiExpLen_2k_le hk hL hℓ).trans (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
      have h1 := M.eval_unw_poly (harperExpTotalLen (2 * k) T₀ ℓ) (harperExpCoeff (2 * k) T₀ α ℓ)
        (harperExpTotalLen_ge2 hL (2 * k) ℓ) hlen2k
        (harper_subblock_multiExp_smooth_T hk hL hℓ fun _ => Subset.rfl)
        (harper_subblock_multiExp_rec hL hα0 (by positivity) le_rfl ℓ fun _ => Subset.rfl)
      have hdiag := harper_subblock_multiExp_diag_le hk hL hα0 hα_half hℓ (k' := 2 * k) fun _ => Subset.rfl
      have hdiag2 : Real.exp ((2 * k) ^ 2 * (Real.log (logScale T₀ α) + 90)) ≤
          Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2) := by
        have hls_pos : 0 < logScale T₀ α := lt_of_lt_of_le (by norm_num) (logScale_ge_two hT_e2 hα_half)
        rw [show (2 * k) ^ 2 * (Real.log (logScale T₀ α) + 90) = 360 * k ^ 2 + Real.log (logScale T₀ α) * (4 * k ^ 2) by ring,
          Real.exp_add, ← Real.rpow_def_of_pos hls_pos]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hls_pos.le logScale_le_log (by positivity)) (Real.exp_pos _).le
      have hW_le : M.C_mom * M.W_unw ≤ M.C_mom * M.W := mul_le_mul_of_nonneg_left M.hW_le M.hC_mom_pos.le
      have hbound : M.eval_unw _ ≤ (M.C_mom * M.W) * (Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2)) :=
        h1.trans (mul_le_mul hW_le (hdiag.trans hdiag2) (dirichletPolyDiag_nonneg _ _) (by positivity))
      refine (Real.sqrt_le_sqrt hbound).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.exp_pos _).le,
        Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul, Real.sqrt_eq_rpow ((Real.log T₀) ^ _),
        ← Real.rpow_mul (by linarith)]
      have h180 : 360 * k ^ 2 * (1 / 2 : ℝ) = 180 * k ^ 2 := by ring
      have h2k2 : 4 * k ^ 2 * (1 / 2 : ℝ) = 2 * k ^ 2 := by ring
      rw [h180, h2k2, mul_assoc]
    have hterm : ∀ m ∈ Finset.Icc (m_sp + 1) m_max,
        M.eval (fun t : ℝ => Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
          ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (harperExpCoeff (2 * k) T₀ α ℓ)
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m) ≤
        Real.exp (180 * k ^ 2 + 120 * k + 1) * M.C_mom * M.W * (Real.log T₀) ^ (-1 : ℝ) := by
      intro m hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
      set c_m : ℝ := Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m
      have hrew : (fun t : ℝ => Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
          ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (harperExpCoeff (2 * k) T₀ α ℓ)
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m) =
          (fun t : ℝ => c_m * (‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (harperExpCoeff (2 * k) T₀ α ℓ)
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)) := by ext t; dsimp only [c_m]; ring
      rw [hrew]
      have hcont_fg : Continuous (fun t : ℝ => ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ)
          (harperExpCoeff (2 * k) T₀ α ℓ) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
          (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) :=
        (continuous_norm_dirichletPolyAt _ _).mul (continuous_norm_dirichletPolyAt _ _)
      have hsmul := M.eval_smul c_m _ (by positivity) hcont_fg
      have hlog_unw := M.eval_le_log_unw _ hcont_fg (fun _ => by positivity)
      have hcs := M.eval_unw_cs
        (fun t : ℝ => ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (harperExpCoeff (2 * k) T₀ α ℓ)
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        (fun t : ℝ => ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
          (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        (continuous_norm_dirichletPolyAt _ _) (continuous_norm_dirichletPolyAt _ _)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hsq_dec := harper_sqLarge_sqrt_decay hk hL hα0 M hℓ (by omega) hm_hi
      have hden_pos : 0 < ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m := by positivity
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
        ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (harperExpCoeff (2 * k) T₀ α ℓ)
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2))
      set S₂ : ℝ := Real.sqrt (M.eval_unw (fun t : ℝ =>
        ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
          (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (ccPrimeSqCoeff x α))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2))
      calc M.eval _ ≤ c_m * (Real.log T₀ * (S₁ * S₂)) :=
            hsmul.trans (mul_le_mul_of_nonneg_left (hlog_unw.trans (mul_le_mul_of_nonneg_left hcs (by linarith))) (by positivity))
        _ = Real.exp (120 * k + 1) * Real.log T₀ * (Real.log T₀) ^ (2 * k) *
              S₁ * (S₂ / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m) := by
            dsimp only [c_m]; ring
        _ ≤ Real.exp (120 * k + 1) * Real.log T₀ * (Real.log T₀) ^ (2 * k) *
              (Real.sqrt (M.C_mom * M.W) * Real.exp (180 * k ^ 2) * (Real.log T₀) ^ (2 * k ^ 2)) *
              (Real.sqrt (M.C_mom * M.W) * (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10)))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hE2k_unw (by positivity)) hsq_dec
              (by positivity) (by positivity)
        _ = Real.exp (180 * k ^ 2 + 120 * k + 1) * (Real.sqrt (M.C_mom * M.W) * Real.sqrt (M.C_mom * M.W)) *
              (Real.log T₀ * (Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) *
                (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10)))) := by
            rw [show 180 * k ^ 2 + 120 * k + 1 = (120 * k + 1) + 180 * k ^ 2 by ring,
              Real.exp_add (120 * k + 1) (180 * k ^ 2)]; ring
        _ = Real.exp (180 * k ^ 2 + 120 * k + 1) * (M.C_mom * M.W) *
              (Real.log T₀ * (Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) *
                (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10)))) := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ ≤ Real.exp (180 * k ^ 2 + 120 * k + 1) * (M.C_mom * M.W) * (Real.log T₀) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_pow (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := sqMax_card_le_log hk hL hℓ (m_sp + 1)
    have hprod1 : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀) ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one]
      calc ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀)⁻¹
          ≤ Real.log T₀ * (Real.log T₀)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 1 := mul_inv_cancel₀ (by linarith)
    calc ((Finset.Icc (m_sp + 1) m_max).card : ℝ) *
          (Real.exp (180 * k ^ 2 + 120 * k + 1) * M.C_mom * M.W * (Real.log T₀) ^ (-1 : ℝ))
        = Real.exp (180 * k ^ 2 + 120 * k + 1) * M.C_mom * M.W *
            (((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀) ^ (-1 : ℝ)) := by ring
      _ ≤ Real.exp (180 * k ^ 2 + 120 * k + 1) * M.C_mom * M.W * 1 :=
          mul_le_mul_of_nonneg_left hprod1 (by positivity)
      _ ≤ Real.exp (180 * k ^ 2 + 120 * k + 1) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) :=
          mul_le_mul_of_nonneg_left (one_le_logScale_rpow hT_e2 hα_half) (by positivity)
  linarith

/-- Region 1 (`T_hol`) bound. -/
theorem harper_region1_bound {k C_sl C_maj T₀ α : ℝ} (hk : 0 < k) (hCsl : 1 ≤ C_sl)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (M : HarperMeasureModel k C_sl T₀) :
    M.eval (fun t =>
      Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (harperI (harperBetaMax k C_sl) T₀ - 1))) *
        harperSqMajorantAt k T₀ α (harperI (harperBetaMax k C_sl) T₀ - 1) t) ≤
      Real.exp (2 * k * (6 + C_maj + 20 * C_sl / harperBetaMax k C_sl)) *
        (2 * Real.exp (2 * k * ((sqStart k : ℝ) + 80) + 2 + 90 * k ^ 2) +
         Real.exp (180 * k ^ 2 + 120 * k + 1)) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2) := by
  have hI2 : 2 ≤ harperI (harperBetaMax k C_sl) T₀ := hL.hI_ge2
  have hbm_pos : 0 < harperBetaMax k C_sl := harperBetaMax_pos hk
  have hlast := harperBeta_last_gt hbm_pos hL.hT_ee1 hL.hbm_ll
  have hinv : C_sl / harperBeta T₀ (harperI (harperBetaMax k C_sl) T₀ - 1) ≤
      20 * C_sl / harperBetaMax k C_sl := by
    have h1 : 1 / harperBeta T₀ (harperI (harperBetaMax k C_sl) T₀ - 1) ≤ 20 / harperBetaMax k C_sl := by
      rw [div_le_div_iff₀ (harperBeta_pos hL.hT_ee1 _) hbm_pos]
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 20)).mp hlast; linarith
    calc C_sl / harperBeta T₀ (harperI (harperBetaMax k C_sl) T₀ - 1)
        = C_sl * (1 / harperBeta T₀ (harperI (harperBetaMax k C_sl) T₀ - 1)) := by ring
      _ ≤ C_sl * (20 / harperBetaMax k C_sl) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 20 * C_sl / harperBetaMax k C_sl := by ring
  have hexp_le : Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (harperI (harperBetaMax k C_sl) T₀ - 1))) ≤
      Real.exp (2 * k * (6 + C_maj + 20 * C_sl / harperBetaMax k C_sl)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hsq := harper_eval_sqMajorantAt_le hk hL hα0 hα_half M (ℓ := harperI (harperBetaMax k C_sl) T₀ - 1) (by omega)
  have hsmul := M.eval_smul
    (Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (harperI (harperBetaMax k C_sl) T₀ - 1))))
    (harperSqMajorantAt k T₀ α (harperI (harperBetaMax k C_sl) T₀ - 1))
    (Real.exp_pos _).le (continuous_harperSqMajorantAt k T₀ α _)
  have hnonneg : 0 ≤ M.eval (harperSqMajorantAt k T₀ α (harperI (harperBetaMax k C_sl) T₀ - 1)) :=
    M.eval_nonneg _ (continuous_harperSqMajorantAt _ _ _ _)
      (harperSqMajorantAt_nonneg (by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1), hL.hT_ee1]) _)
  calc M.eval _ ≤ Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (harperI (harperBetaMax k C_sl) T₀ - 1))) *
        M.eval (harperSqMajorantAt k T₀ α (harperI (harperBetaMax k C_sl) T₀ - 1)) := hsmul
    _ ≤ Real.exp (2 * k * (6 + C_maj + 20 * C_sl / harperBetaMax k C_sl)) *
        ((2 * Real.exp (2 * k * ((sqStart k : ℝ) + 80) + 2 + 90 * k ^ 2) +
          Real.exp (180 * k ^ 2 + 120 * k + 1)) * M.C_mom * M.W * (logScale T₀ α) ^ (k ^ 2)) :=
        mul_le_mul hexp_le hsq hnonneg (Real.exp_pos _).le
    _ = _ := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `pow_twenty_ge_add_one` instantiates at `d = 3`. -/
example : (3 : ℝ) + 1 ≤ (20 : ℝ) ^ (3 : ℕ) := pow_twenty_ge_add_one 3

end HardGapBarrier1.HarperComb
