/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.BFHVarianceAndMoments

/-!
# companion-result Seam (c) — BFH Lemma 2.4 Discrete Moments & Lemma 2.5 Real-Part Moments

100% pure-Mathlib proofs of:
1. **BFH Lemma 2.4 (Discrete RH BFM Thm. 3.1 Homogeneous Moments):**
   - `bfh_lemma24_disc_moment`: `E_disc T (‖∑_{p ∈ P} c_p p^{-(1/2+it)}‖^{2q}) ≤ C_d q! (∑ ‖c_p‖²/p)^q`.
   - `bfh_lemma24_sq_disc_moment`: prime-square discrete `2q`-th moment.
2. **BFH Lemma 2.5 (Continuous & Discrete `4^q q! σ^{2q}` Real-Part Moments):**
   - `abs_re_add_pow_two_mul_le`: pointwise `|(z₁ + z₂).re|^{2q} ≤ 4^q (‖z₁‖^{2q} + ‖z₂‖^{2q})`.
   - `bfh_lemma25_cont_moment`: continuous `E_cont` real prime + prime-square moment.
   - `bfh_lemma25_disc_moment`: discrete `E_disc` real prime + prime-square moment under `RiemannHypothesis`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MicroWindow.SeamC

noncomputable section

/-! ## 1. BFH Lemma 2.4 — Discrete Homogeneous Moments under RH -/

/-- **BFH Lemma 2.4 (Discrete Homogeneous Prime-Polynomial Moment under RH via BFM Thm. 3.1):**
Under `RiemannHypothesis`, for `2 ≤ X = B^q`, `T_d ≤ T`, `X * (log(X T))² ≤ T`:
`E_disc T (fun t => ‖∑_{p ∈ P} c p p^{-(1/2+it)}‖ ^ (2 * q)) ≤ C_d * q! * (∑_{p ∈ P} ‖c p‖² / p) ^ q`. -/
theorem bfh_lemma24_disc_moment :
    ∃ C_d T_d : ℝ, 0 < C_d ∧ 100 ≤ T_d ∧
      (RiemannHypothesis → ∀ {P : Finset ℕ} (_hP : ∀ p ∈ P, Nat.Prime p) {B q : ℕ}
        (_hB : 1 ≤ B) (_hPB : ∀ p ∈ P, p ≤ B) (c : ℕ → ℂ) {T : ℝ},
        T_d ≤ T → 2 ≤ B ^ q →
        ((B ^ q : ℕ) : ℝ) * (Real.log (((B ^ q : ℕ) : ℝ) * T)) ^ 2 ≤ T →
        E_disc T (fun t => ‖∑ p ∈ P, c p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
          C_d * (Nat.factorial q : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) ^ q) := by
  obtain ⟨C1, hC1, hHom⟩ := bfm_homogeneous_moment
  obtain ⟨T_N, hTN100, hTN⟩ := Ncount_lower_bound_of_RvM
  refine ⟨C1 * 20 + 2, T_N, by positivity, hTN100,
    fun hRH {P} hP {B q} hB hPB c {T} hT hX2 hXlen => ?_⟩
  have hT100 : 100 ≤ T := hTN100.trans hT
  have hlogT_ge1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hN_ge : T * Real.log T / 20 ≤ (Zeta23.Ncount T (2 * T) : ℝ) := hTN hT
  have hN_pos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  set X := B ^ q
  have hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ q → n ≤ X := fun n hsm hlen =>
    smooth_len_le_pow hPB hB hsm hlen
  have hhom : ∀ n : ℕ, n.primeFactorsList.length ≠ q → blockHomCoeff P q c n = 0 := fun n hne => by
    unfold blockHomCoeff; simp [hne]
  have hbfm := (abs_le.mp (hHom hRH X q T (blockHomCoeff P q c) hX2 (by linarith) hhom)).2
  have hdiag := dirichletPolyDiag_blockHom_le hP q X c hX
  have hsum_eq : ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) *
          ‖∑ p ∈ P, c p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I))‖ ^ (2 * q) =
      ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X (blockHomCoeff P q c) ρ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hnt : Zeta23.IsNontrivialZero ρ := ((Zeta23.zerosIn_finite T (2 * T)).mem_toFinset.mp hρ).1
    have hre : ρ.re = 1 / 2 := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hnt
    have hρ_eq : ρ = (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [hre]
    congr 1
    rw [dirichletPolyAt_blockHom_eq hP q X c ρ hX, norm_pow, ← pow_mul, mul_comm q 2, ← hρ_eq]
  unfold E_disc
  rw [hsum_eq, div_le_iff₀ hN_pos]
  have herr_le : C1 * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ C1 * 20 * (Zeta23.Ncount T (2 * T) : ℝ) := by
    have h2 : T ≤ 20 * (Zeta23.Ncount T (2 * T) : ℝ) := by nlinarith
    nlinarith
  have hS_nn : 0 ≤ dirichletPolyDiag X (blockHomCoeff P q c) := dirichletPolyDiag_nonneg X _
  calc ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X (blockHomCoeff P q c) ρ‖ ^ 2
      ≤ (Zeta23.Ncount T (2 * T) : ℝ) * dirichletPolyDiag X (blockHomCoeff P q c) +
          C1 * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X (blockHomCoeff P q c) := by linarith
    _ ≤ ((Zeta23.Ncount T (2 * T) : ℝ) + C1 * 20 * (Zeta23.Ncount T (2 * T) : ℝ)) *
          dirichletPolyDiag X (blockHomCoeff P q c) := by nlinarith
    _ ≤ (C1 * 20 + 2) * (Zeta23.Ncount T (2 * T) : ℝ) *
          ((Nat.factorial q : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) ^ q) := by
        refine mul_le_mul (by nlinarith) hdiag hS_nn (by positivity)
    _ = _ := by ring

/-- **BFH Lemma 2.4 (Discrete Homogeneous Prime-Square Moment under RH via BFM Thm. 3.1):** -/
theorem bfh_lemma24_sq_disc_moment :
    ∃ C_d T_d : ℝ, 0 < C_d ∧ 100 ≤ T_d ∧
      (RiemannHypothesis → ∀ {P : Finset ℕ} (_hP : ∀ p ∈ P, Nat.Prime p) {B q : ℕ}
        (_hB : 1 ≤ B) (_hPB : ∀ p ∈ P, p ≤ B) (c : ℕ → ℂ) {T : ℝ},
        T_d ≤ T → 2 ≤ B ^ (2 * q) →
        ((B ^ (2 * q) : ℕ) : ℝ) * (Real.log (((B ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ T →
        E_disc T (fun t => ‖∑ p ∈ P, c p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
          C_d * (Nat.factorial q : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) := by
  obtain ⟨C1, hC1, hHom⟩ := bfm_homogeneous_moment
  obtain ⟨T_N, hTN100, hTN⟩ := Ncount_lower_bound_of_RvM
  refine ⟨C1 * 20 + 2, T_N, by positivity, hTN100,
    fun hRH {P} hP {B q} hB hPB c {T} hT hX2 hXlen => ?_⟩
  have hT100 : 100 ≤ T := hTN100.trans hT
  have hlogT_ge1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hN_ge : T * Real.log T / 20 ≤ (Zeta23.Ncount T (2 * T) : ℝ) := hTN hT
  have hN_pos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  set X := B ^ (2 * q)
  have hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ q → n ^ 2 ≤ X := fun n hsm hlen => by
    have h1 := smooth_len_le_pow hPB hB hsm hlen
    calc n ^ 2 ≤ (B ^ q) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = B ^ (2 * q) := by rw [← pow_mul, mul_comm]
  have hbfm := (abs_le.mp (hHom hRH X (2 * q) T (sqHomCoeff P q c) hX2 (by linarith)
    sqHomCoeff_homogeneous)).2
  have hdiag := dirichletPolyDiag_sqHom_le hP q X c hX
  have hsum_eq : ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) *
          ‖∑ p ∈ P, c p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I))‖ ^ (2 * q) =
      ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X (sqHomCoeff P q c) ρ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hnt : Zeta23.IsNontrivialZero ρ := ((Zeta23.zerosIn_finite T (2 * T)).mem_toFinset.mp hρ).1
    have hre : ρ.re = 1 / 2 := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hnt
    have hρ_eq : ρ = (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [hre]
    congr 1
    rw [dirichletPolyAt_sqHom_eq hP q X c ρ hX, norm_pow, ← pow_mul, mul_comm q 2, ← hρ_eq]
  unfold E_disc
  rw [hsum_eq, div_le_iff₀ hN_pos]
  have herr_le : C1 * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ C1 * 20 * (Zeta23.Ncount T (2 * T) : ℝ) := by
    have h2 : T ≤ 20 * (Zeta23.Ncount T (2 * T) : ℝ) := by nlinarith
    nlinarith
  have hS_nn : 0 ≤ dirichletPolyDiag X (sqHomCoeff P q c) := dirichletPolyDiag_nonneg X _
  calc ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X (sqHomCoeff P q c) ρ‖ ^ 2
      ≤ (Zeta23.Ncount T (2 * T) : ℝ) * dirichletPolyDiag X (sqHomCoeff P q c) +
          C1 * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X (sqHomCoeff P q c) := by linarith
    _ ≤ ((Zeta23.Ncount T (2 * T) : ℝ) + C1 * 20 * (Zeta23.Ncount T (2 * T) : ℝ)) *
          dirichletPolyDiag X (sqHomCoeff P q c) := by nlinarith
    _ ≤ (C1 * 20 + 2) * (Zeta23.Ncount T (2 * T) : ℝ) *
          ((Nat.factorial q : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) := by
        refine mul_le_mul (by nlinarith) hdiag hS_nn (by positivity)
    _ = _ := by ring

/-! ## 2. BFH Lemma 2.5 — Real Prime + Prime-Square `2q`-th Moment -/

/-- Elementary `2q`-th power split `|(z₁ + z₂).re|^{2q} ≤ 4^q (‖z₁‖^{2q} + ‖z₂‖^{2q})`. -/
lemma abs_re_add_pow_two_mul_le (z₁ z₂ : ℂ) (q : ℕ) :
    |(z₁ + z₂).re| ^ (2 * q) ≤ (4 : ℝ) ^ q * (‖z₁‖ ^ (2 * q) + ‖z₂‖ ^ (2 * q)) := by
  have hre : |(z₁ + z₂).re| ≤ ‖z₁‖ + ‖z₂‖ :=
    (Complex.abs_re_le_norm _).trans (norm_add_le z₁ z₂)
  have hpow : |(z₁ + z₂).re| ^ (2 * q) ≤ (‖z₁‖ + ‖z₂‖) ^ (2 * q) :=
    pow_le_pow_left₀ (abs_nonneg _) hre _
  have h4 : (4 : ℝ) ^ q = (2 : ℝ) ^ (2 * q) := by rw [pow_mul]; norm_num
  rw [h4]
  have hmax : (‖z₁‖ + ‖z₂‖) ^ (2 * q) ≤ (2 : ℝ) ^ (2 * q) * (‖z₁‖ ^ (2 * q) + ‖z₂‖ ^ (2 * q)) := by
    have hle : ‖z₁‖ + ‖z₂‖ ≤ 2 * max ‖z₁‖ ‖z₂‖ := by
      linarith [le_max_left ‖z₁‖ ‖z₂‖, le_max_right ‖z₁‖ ‖z₂‖]
    have h1 : (‖z₁‖ + ‖z₂‖) ^ (2 * q) ≤ (2 * max ‖z₁‖ ‖z₂‖) ^ (2 * q) :=
      pow_le_pow_left₀ (by positivity) hle _
    rw [mul_pow] at h1
    have h2 : (max ‖z₁‖ ‖z₂‖) ^ (2 * q) ≤ ‖z₁‖ ^ (2 * q) + ‖z₂‖ ^ (2 * q) := by
      rcases le_total ‖z₁‖ ‖z₂‖ with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg z₁) (2 * q)]
      · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg z₂) (2 * q)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact hpow.trans hmax

/-- **BFH Lemma 2.5 (Continuous `4^q q! σ^{2q}` Real-Part High Moment):** -/
theorem bfh_lemma25_cont_moment :
    ∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ {P₁ P₂ : Finset ℕ} (_hP₁ : ∀ p ∈ P₁, Nat.Prime p) (_hP₂ : ∀ p ∈ P₂, Nat.Prime p)
        {B q : ℕ} (_hB : 1 ≤ B) (_hPB₁ : ∀ p ∈ P₁, p ≤ B) (_hPB₂ : ∀ p ∈ P₂, p ≤ B)
        (c₁ c₂ : ℕ → ℂ) {T : ℝ} (_hT : 0 < T) (_hBT : ((B ^ (2 * q) : ℕ) : ℝ) ≤ T),
        E_cont T (fun t =>
          |((∑ p ∈ P₁, c₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
            (∑ p ∈ P₂, c₂ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))).re| ^ (2 * q)) ≤
          2 * (1 + C_mv) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) *
            ((∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + ∑ p ∈ P₂, ‖c₂ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q := by
  obtain ⟨C1, hC1, h1⟩ := bfh_lemma24_cont_moment
  obtain ⟨C2, hC2, h2⟩ := bfh_lemma24_sq_cont_moment
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _),
    fun {P₁ P₂} hP₁ hP₂ {B q} hB hPB₁ hPB₂ c₁ c₂ {T} hT hBT => ?_⟩
  set C := max C1 C2
  set F₁ : ℝ → ℂ := fun t => ∑ p ∈ P₁, c₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  set F₂ : ℝ → ℂ := fun t => ∑ p ∈ P₂, c₂ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  have hcont1 : Continuous (fun t : ℝ => ‖F₁ t‖ ^ (2 * q)) := by
    have heq : (fun t : ℝ => ‖F₁ t‖ ^ (2 * q)) =
        fun t : ℝ => ‖dirichletPolyAt (B ^ q) (blockHomCoeff P₁ q c₁) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      ext t
      have hX : ∀ n : ℕ, isSmoothOn P₁ n → n.primeFactorsList.length ≤ q → n ≤ B ^ q := fun n hs hl =>
        smooth_len_le_pow hPB₁ hB hs hl
      rw [dirichletPolyAt_blockHom_eq hP₁ q (B ^ q) c₁ _ hX, norm_pow, ← pow_mul, mul_comm q 2]
    rw [heq]; exact continuous_norm_sq_dirichletPolyAt _ _
  have hcont2 : Continuous (fun t : ℝ => ‖F₂ t‖ ^ (2 * q)) := by
    have heq : (fun t : ℝ => ‖F₂ t‖ ^ (2 * q)) =
        fun t : ℝ => ‖dirichletPolyAt (B ^ (2 * q)) (sqHomCoeff P₂ q c₂) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      ext t
      have hX : ∀ n : ℕ, isSmoothOn P₂ n → n.primeFactorsList.length ≤ q → n ^ 2 ≤ B ^ (2 * q) := fun n hs hl => by
        calc n ^ 2 ≤ (B ^ q) ^ 2 := Nat.pow_le_pow_left (smooth_len_le_pow hPB₂ hB hs hl) 2
          _ = B ^ (2 * q) := by rw [← pow_mul, mul_comm]
      rw [dirichletPolyAt_sqHom_eq hP₂ q (B ^ (2 * q)) c₂ _ hX, norm_pow, ← pow_mul, mul_comm q 2]
    rw [heq]; exact continuous_norm_sq_dirichletPolyAt _ _
  have hcont_lhs : Continuous (fun t : ℝ => |(F₁ t + F₂ t).re| ^ (2 * q)) := by
    have hcTerm : ∀ (a : ℂ) (m : ℕ), 1 ≤ m →
        Continuous (fun t : ℝ => a * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
      intro a m hm
      have hne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (fun t : ℝ => a * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
          fun t : ℝ => a * Complex.exp (Complex.log (m : ℂ) * (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
        ext t; rw [Complex.cpow_def_of_ne_zero hne]
      rw [heq]
      exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg)))
    have hcF : ∀ (S : Finset ℕ) (g : ℕ → ℂ) (k : ℕ → ℕ), (∀ p ∈ S, 1 ≤ k p) →
        Continuous (fun t : ℝ => ∑ p ∈ S, g p * (k p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
      intro S g k hS
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert p s hps ih =>
        simp_rw [Finset.sum_insert hps]
        exact (hcTerm (g p) (k p) (hS p (Finset.mem_insert_self p s))).add
          (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
    have hc1 : Continuous F₁ := hcF P₁ c₁ id fun p hp => (hP₁ p hp).pos
    have hc2 : Continuous F₂ := hcF P₂ c₂ (fun p => p ^ 2) fun p hp => Nat.pow_pos (hP₂ p hp).pos
    exact ((Complex.continuous_re.comp (hc1.add hc2)).abs).pow _
  have hpt : ∀ t ∈ Set.Icc T (2 * T),
      |(F₁ t + F₂ t).re| ^ (2 * q) ≤ (4 : ℝ) ^ q * (‖F₁ t‖ ^ (2 * q) + ‖F₂ t‖ ^ (2 * q)) :=
    fun t _ => abs_re_add_pow_two_mul_le (F₁ t) (F₂ t) q
  have hE_split : E_cont T (fun t => |(F₁ t + F₂ t).re| ^ (2 * q)) ≤
      (4 : ℝ) ^ q * (E_cont T (fun t => ‖F₁ t‖ ^ (2 * q)) + E_cont T (fun t => ‖F₂ t‖ ^ (2 * q))) := by
    unfold E_cont
    have hint_rhs : IntegrableOn (fun t : ℝ => (4 : ℝ) ^ q * (‖F₁ t‖ ^ (2 * q) + ‖F₂ t‖ ^ (2 * q)))
        (Set.Icc T (2 * T)) volume :=
      (continuous_const.mul (hcont1.add hcont2)).continuousOn.integrableOn_Icc
    have hle := setIntegral_mono_on hcont_lhs.continuousOn.integrableOn_Icc hint_rhs measurableSet_Icc hpt
    rw [integral_const_mul, integral_add hcont1.continuousOn.integrableOn_Icc hcont2.continuousOn.integrableOn_Icc] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / T)
    linarith
  have hBq_le : ((B ^ q : ℕ) : ℝ) ≤ T := by
    have hle : B ^ q ≤ B ^ (2 * q) := Nat.pow_le_pow_right hB (by omega)
    exact (by exact_mod_cast hle : ((B ^ q : ℕ) : ℝ) ≤ ((B ^ (2 * q) : ℕ) : ℝ)).trans hBT
  have hm1 := h1 (q := q) hP₁ hB hPB₁ c₁ hT
  have hm2 := h2 (q := q) hP₂ hB hPB₂ c₂ hT
  have hfac1 : 1 + C1 * ((B ^ q : ℕ) : ℝ) / T ≤ 1 + C := by
    have : C1 * ((B ^ q : ℕ) : ℝ) / T ≤ C * 1 := by
      rw [mul_one, div_le_iff₀ hT]; exact mul_le_mul (le_max_left _ _) hBq_le (Nat.cast_nonneg _) (by positivity)
    linarith
  have hfac2 : 1 + C2 * ((B ^ (2 * q) : ℕ) : ℝ) / T ≤ 1 + C := by
    have : C2 * ((B ^ (2 * q) : ℕ) : ℝ) / T ≤ C * 1 := by
      rw [mul_one, div_le_iff₀ hT]; exact mul_le_mul (le_max_right _ _) hBT (Nat.cast_nonneg _) (by positivity)
    linarith
  set s₁ := ∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)
  set s₂ := ∑ p ∈ P₂, ‖c₂ p‖ ^ 2 / ((p : ℝ) ^ 2)
  have hs1 : 0 ≤ s₁ := Finset.sum_nonneg fun _ _ => by positivity
  have hs2 : 0 ≤ s₂ := Finset.sum_nonneg fun _ _ => by positivity
  have hs1_le : s₁ ^ q ≤ (s₁ + s₂) ^ q := pow_le_pow_left₀ hs1 (by linarith) q
  have hs2_le : s₂ ^ q ≤ (s₁ + s₂) ^ q := pow_le_pow_left₀ hs2 (by linarith) q
  have hE1 : E_cont T (fun t => ‖F₁ t‖ ^ (2 * q)) ≤ (1 + C) * (Nat.factorial q : ℝ) * (s₁ + s₂) ^ q := by
    calc _ ≤ (1 + C1 * ((B ^ q : ℕ) : ℝ) / T) * (Nat.factorial q : ℝ) * s₁ ^ q := hm1
      _ ≤ (1 + C) * (Nat.factorial q : ℝ) * (s₁ + s₂) ^ q :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac1 (Nat.cast_nonneg _)) hs1_le (pow_nonneg hs1 q) (by positivity)
  have hE2 : E_cont T (fun t => ‖F₂ t‖ ^ (2 * q)) ≤ (1 + C) * (Nat.factorial q : ℝ) * (s₁ + s₂) ^ q := by
    calc _ ≤ (1 + C2 * ((B ^ (2 * q) : ℕ) : ℝ) / T) * (Nat.factorial q : ℝ) * s₂ ^ q := hm2
      _ ≤ (1 + C) * (Nat.factorial q : ℝ) * (s₁ + s₂) ^ q :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac2 (Nat.cast_nonneg _)) hs2_le (pow_nonneg hs2 q) (by positivity)
  calc E_cont T (fun t => |(F₁ t + F₂ t).re| ^ (2 * q))
      ≤ (4 : ℝ) ^ q * (E_cont T (fun t => ‖F₁ t‖ ^ (2 * q)) + E_cont T (fun t => ‖F₂ t‖ ^ (2 * q))) := hE_split
    _ ≤ (4 : ℝ) ^ q * ((1 + C) * (Nat.factorial q : ℝ) * (s₁ + s₂) ^ q +
          (1 + C) * (Nat.factorial q : ℝ) * (s₁ + s₂) ^ q) :=
        mul_le_mul_of_nonneg_left (add_le_add hE1 hE2) (by positivity)
    _ = 2 * (1 + C) * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (s₁ + s₂) ^ q := by ring

/-- **BFH Lemma 2.5 (Discrete `4^q q! σ^{2q}` Real-Part High Moment under RH):** -/
theorem bfh_lemma25_disc_moment :
    ∃ C_d T_d : ℝ, 0 < C_d ∧ 100 ≤ T_d ∧
      (RiemannHypothesis → ∀ {P₁ P₂ : Finset ℕ}
        (_hP₁ : ∀ p ∈ P₁, Nat.Prime p) (_hP₂ : ∀ p ∈ P₂, Nat.Prime p)
        {B q : ℕ} (_hB : 1 ≤ B) (_hPB₁ : ∀ p ∈ P₁, p ≤ B) (_hPB₂ : ∀ p ∈ P₂, p ≤ B)
        (c₁ c₂ : ℕ → ℂ) {T : ℝ},
        T_d ≤ T → 2 ≤ B ^ q →
        ((B ^ (2 * q) : ℕ) : ℝ) * (Real.log (((B ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ T →
        E_disc T (fun t =>
          |((∑ p ∈ P₁, c₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
            (∑ p ∈ P₂, c₂ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))).re| ^ (2 * q)) ≤
          C_d * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) *
            ((∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + ∑ p ∈ P₂, ‖c₂ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) := by
  obtain ⟨C1, T1, hC1, hT1, h1⟩ := bfh_lemma24_disc_moment
  obtain ⟨C2, T2, hC2, hT2, h2⟩ := bfh_lemma24_sq_disc_moment
  refine ⟨2 * max C1 C2, max T1 T2, by positivity, le_trans hT1 (le_max_left _ _),
    fun hRH {P₁ P₂} hP₁ hP₂ {B q} hB hPB₁ hPB₂ c₁ c₂ {T} hT hBq2 hB2len => ?_⟩
  have hT1_le : T1 ≤ T := le_trans (le_max_left _ _) hT
  have hT2_le : T2 ≤ T := le_trans (le_max_right _ _) hT
  have hBq_le_B2q : B ^ q ≤ B ^ (2 * q) := Nat.pow_le_pow_right hB (by omega)
  have hB2q2 : 2 ≤ B ^ (2 * q) := hBq2.trans hBq_le_B2q
  have hBqlen : ((B ^ q : ℕ) : ℝ) * (Real.log (((B ^ q : ℕ) : ℝ) * T)) ^ 2 ≤ T := by
    have hleR : ((B ^ q : ℕ) : ℝ) ≤ ((B ^ (2 * q) : ℕ) : ℝ) := by exact_mod_cast hBq_le_B2q
    have hpos1 : (1 : ℝ) ≤ ((B ^ q : ℕ) : ℝ) * T := by
      have : (2 : ℝ) ≤ ((B ^ q : ℕ) : ℝ) := by exact_mod_cast hBq2
      nlinarith
    have hlog_le : Real.log (((B ^ q : ℕ) : ℝ) * T) ≤ Real.log (((B ^ (2 * q) : ℕ) : ℝ) * T) :=
      Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right hleR (by linarith))
    have hlog_nn : 0 ≤ Real.log (((B ^ q : ℕ) : ℝ) * T) := Real.log_nonneg hpos1
    exact (mul_le_mul hleR (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _) (Nat.cast_nonneg _)).trans hB2len
  set F₁ : ℝ → ℂ := fun t => ∑ p ∈ P₁, c₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  set F₂ : ℝ → ℂ := fun t => ∑ p ∈ P₂, c₂ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  have hE_split : E_disc T (fun t => |(F₁ t + F₂ t).re| ^ (2 * q)) ≤
      (4 : ℝ) ^ q * (E_disc T (fun t => ‖F₁ t‖ ^ (2 * q)) + E_disc T (fun t => ‖F₂ t‖ ^ (2 * q))) := by
    unfold E_disc
    rw [← add_div, mul_div_assoc', ← Finset.sum_add_distrib, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ρ _ => ?_) (Nat.cast_nonneg _)
    have hpt := abs_re_add_pow_two_mul_le (F₁ ρ.im) (F₂ ρ.im) q
    have hmul := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg (Zeta23.zeroMult ρ))
    linarith
  have hm1 := h1 hRH hP₁ hB hPB₁ c₁ hT1_le hBq2 hBqlen
  have hm2 := h2 hRH hP₂ hB hPB₂ c₂ hT2_le hB2q2 hB2len
  set s₁ := ∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)
  set s₂ := ∑ p ∈ P₂, ‖c₂ p‖ ^ 2 / ((p : ℝ) ^ 2)
  have hs1 : 0 ≤ s₁ := Finset.sum_nonneg fun _ _ => by positivity
  have hs2 : 0 ≤ s₂ := Finset.sum_nonneg fun _ _ => by positivity
  have hs1_le : s₁ ^ q ≤ (s₁ + s₂) ^ q := pow_le_pow_left₀ hs1 (by linarith) q
  have hs2_le : s₂ ^ q ≤ (s₁ + s₂) ^ q := pow_le_pow_left₀ hs2 (by linarith) q
  calc E_disc T (fun t => |(F₁ t + F₂ t).re| ^ (2 * q))
      ≤ (4 : ℝ) ^ q * (C1 * (Nat.factorial q : ℝ) * s₁ ^ q + C2 * (Nat.factorial q : ℝ) * s₂ ^ q) :=
        hE_split.trans (mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (by positivity))
    _ ≤ (4 : ℝ) ^ q * (max C1 C2 * (Nat.factorial q : ℝ) * (s₁ + s₂) ^ q +
          max C1 C2 * (Nat.factorial q : ℝ) * (s₁ + s₂) ^ q) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hs1_le (pow_nonneg hs1 q) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) hs2_le (pow_nonneg hs2 q) (by positivity)
    _ = 2 * max C1 C2 * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (s₁ + s₂) ^ q := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `abs_re_add_pow_two_mul_le` at `z₁ = 1, z₂ = I, q = 2`. -/
example : |((1 : ℂ) + Complex.I).re| ^ (2 * 2) ≤ (4 : ℝ) ^ 2 * (‖(1 : ℂ)‖ ^ (2 * 2) + ‖Complex.I‖ ^ (2 * 2)) :=
  abs_re_add_pow_two_mul_le 1 Complex.I 2

end MicroWindow.SeamC
