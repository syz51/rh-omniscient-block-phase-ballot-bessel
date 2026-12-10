/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart2A

/-!
# Track 3B — Block Dirichlet Polynomials & Sharp Diagonal Norms (`T3B_PrimeMomentsPart2B`)

Pure-Mathlib block Dirichlet-polynomial evaluations and sharp diagonal mean-square bounds:
1. `blockExpCoeff`, `blockHomCoeff`, `sqHomCoeff` and exact `dirichletPolyAt` evaluations.
2. Sharp diagonal bounds:
   - `dirichletPolyDiag_blockExp_le`: `≤ exp (k² ∑_{p ∈ P} ‖c p‖² / p)`
   - `dirichletPolyDiag_blockHom_le`: `≤ m! * (∑_{p ∈ P} ‖c p‖² / p)^m`
   - `dirichletPolyDiag_sqHom_le`: `≤ m! * (∑_{p ∈ P} ‖c p‖² / p²)^m`
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Block Coefficient Definitions & Exact `dirichletPolyAt` Identities -/

/-- Coefficients of the truncated exponential `E_R(k * ∑_{p ∈ P} c p * p^{-s})`. -/
def blockExpCoeff (P : Finset ℕ) (k : ℝ) (R : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  if isSmoothOn P n ∧ n.primeFactorsList.length ≤ R then
    ((k : ℂ) ^ n.primeFactorsList.length) * multPow c n * (multNu n : ℂ)
  else 0

/-- Coefficients of the homogeneous power `(∑_{p ∈ P} c p * p^{-s})^m`. -/
def blockHomCoeff (P : Finset ℕ) (m : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  if isSmoothOn P n ∧ n.primeFactorsList.length = m then
    (Nat.factorial m : ℂ) * multPow c n * (multNu n : ℂ)
  else 0

/-- Coefficients of the homogeneous prime-square power `(∑_{p ∈ P} c p * (p^2)^{-s})^m`. -/
def sqHomCoeff (P : Finset ℕ) (m : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  if ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m then
    (Nat.factorial m : ℂ) * multPow c (Nat.sqrt n) * (multNu (Nat.sqrt n) : ℂ)
  else 0

/-- Exact evaluation of `blockHomCoeff` as `(∑_{p ∈ P} c p * p^{-s})^m`. -/
theorem dirichletPolyAt_blockHom_eq {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (m X : ℕ) (c : ℕ → ℂ) (s : ℂ)
    (hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ m → n ≤ X) :
    dirichletPolyAt X (blockHomCoeff P m c) s = (∑ p ∈ P, c p * (p : ℂ) ^ (-s)) ^ m := by
  rw [prime_sum_pow_eq_factorial_mul_sum hP (fun p => c p * (p : ℂ) ^ (-s)) m X hX]
  unfold dirichletPolyAt blockHomCoeff
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
    (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = m)]
  have h0 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬(isSmoothOn P n ∧ n.primeFactorsList.length = m)),
      (if isSmoothOn P n ∧ n.primeFactorsList.length = m then
        (Nat.factorial m : ℂ) * multPow c n * (multNu n : ℂ) else 0) * (n : ℂ) ^ (-s) = 0 :=
    Finset.sum_eq_zero fun n hn => by
      have h := (Finset.mem_filter.mp hn).2; simp [h]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hcond := (Finset.mem_filter.mp hn).2
  simp only [hcond, and_self, ↓reduceIte]
  rw [multPow_mul_cpow c s hcond.1.1]; ring

/-- Exact evaluation of `blockExpCoeff` as `truncExp R (k * ∑_{p ∈ P} c p * p^{-s})`. -/
theorem dirichletPolyAt_blockExp_eq {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (k : ℝ) (R X : ℕ) (c : ℕ → ℂ) (s : ℂ)
    (hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ R → n ≤ X) :
    dirichletPolyAt X (blockExpCoeff P k R c) s =
      truncExp R ((k : ℂ) * ∑ p ∈ P, c p * (p : ℂ) ^ (-s)) := by
  unfold truncExp
  have hterm : ∀ d ∈ Finset.range (R + 1),
      ((k : ℂ) * ∑ p ∈ P, c p * (p : ℂ) ^ (-s)) ^ d / (Nat.factorial d : ℂ) =
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = d),
        ((k : ℂ) ^ d * multPow c n * (multNu n : ℂ)) * (n : ℂ) ^ (-s) := fun d hd => by
    have hdR : d ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [mul_pow, prime_sum_pow_eq_factorial_mul_sum hP (fun p => c p * (p : ℂ) ^ (-s)) d X
      (fun n hn hlen => hX n hn (hlen.trans hdR))]
    have hfac_ne : (Nat.factorial d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [← mul_assoc, mul_comm ((k : ℂ) ^ d), mul_assoc, mul_div_cancel_left₀ _ hfac_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [multPow_mul_cpow c s (Finset.mem_filter.mp hn).2.1.1]; ring
  rw [Finset.sum_congr rfl hterm]
  unfold dirichletPolyAt blockExpCoeff
  set S := (Finset.Icc 1 X).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length ≤ R)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
    (fun n => isSmoothOn P n ∧ n.primeFactorsList.length ≤ R)]
  have h0 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬(isSmoothOn P n ∧ n.primeFactorsList.length ≤ R)),
      (if isSmoothOn P n ∧ n.primeFactorsList.length ≤ R then
        (k : ℂ) ^ n.primeFactorsList.length * multPow c n * (multNu n : ℂ) else 0) * (n : ℂ) ^ (-s) = 0 :=
    Finset.sum_eq_zero fun n hn => by
      have h := (Finset.mem_filter.mp hn).2; simp [h]
  rw [h0, add_zero]
  have hmaps : ∀ n ∈ S, n.primeFactorsList.length ∈ Finset.range (R + 1) := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hn).2.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdR : d ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hfeq : S.filter (fun n => n.primeFactorsList.length = d) =
      (Finset.Icc 1 X).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = d) := by
    ext n; simp only [S, Finset.mem_filter]; constructor
    · rintro ⟨⟨hIcc, hsm, _⟩, rfl⟩; exact ⟨hIcc, hsm, rfl⟩
    · rintro ⟨hIcc, hsm, hlen⟩; exact ⟨⟨hIcc, hsm, hlen.le.trans hdR⟩, hlen⟩
  rw [hfeq]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨_, hsm, hlen⟩ := Finset.mem_filter.mp hn
  have hcond : isSmoothOn P n ∧ n.primeFactorsList.length ≤ R := ⟨hsm, hlen.le.trans hdR⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [hlen]

/-- Exact evaluation of `sqHomCoeff` as `(∑_{p ∈ P} c p * (p^2)^{-s})^m`. -/
theorem dirichletPolyAt_sqHom_eq {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (m X : ℕ) (c : ℕ → ℂ) (s : ℂ)
    (hX : ∀ q : ℕ, isSmoothOn P q → q.primeFactorsList.length ≤ m → q ^ 2 ≤ X) :
    dirichletPolyAt X (sqHomCoeff P m c) s = (∑ p ∈ P, c p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) ^ m := by
  have hqX : ∀ q : ℕ, isSmoothOn P q → q.primeFactorsList.length ≤ m → q ≤ X := fun q hq hlen =>
    le_trans (Nat.le_self_pow (by omega : 2 ≠ 0) q) (hX q hq hlen)
  have hcpow2 : ∀ a : ℕ, 1 ≤ a → ((a ^ 2 : ℕ) : ℂ) ^ (-s) = (a : ℂ) ^ (-(2 * s)) := fun a ha => by
    rw [sq, natCast_mul_cpow ha ha (-s), ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega))]
    congr 1; ring
  have hsum_eq : ∑ p ∈ P, c p * ((p ^ 2 : ℕ) : ℂ) ^ (-s) = ∑ p ∈ P, c p * (p : ℂ) ^ (-(2 * s)) :=
    Finset.sum_congr rfl fun p hp => by rw [hcpow2 p (hP p hp).pos]
  rw [hsum_eq, prime_sum_pow_eq_factorial_mul_sum hP (fun p => c p * (p : ℂ) ^ (-(2 * s))) m X hqX]
  unfold dirichletPolyAt sqHomCoeff
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
    (fun n => ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m)]
  have h0 : ∑ n ∈ (Finset.Icc 1 X).filter
      (fun n => ¬∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m),
      (if ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m then
        (Nat.factorial m : ℂ) * multPow c (Nat.sqrt n) * (multNu (Nat.sqrt n) : ℂ) else 0) * (n : ℂ) ^ (-s) = 0 :=
    Finset.sum_eq_zero fun n hn => by
      have h := (Finset.mem_filter.mp hn).2; simp [h]
  rw [h0, add_zero]
  symm
  refine Finset.sum_bij (fun q _ => q ^ 2) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨_, hsm, hlen⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨one_le_pow₀ hsm.1, hX q hsm hlen.le⟩, q, rfl, hsm, hlen⟩
  · intro q₁ _ q₂ _ heq; exact Nat.pow_left_injective (by omega : 2 ≠ 0) heq
  · intro n hn
    obtain ⟨_, q, rfl, hsm, hlen⟩ := Finset.mem_filter.mp hn
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsm.1, hqX q hsm hlen.le⟩, hsm, hlen⟩, rfl⟩
  · intro q hq
    obtain ⟨_, hsm, hlen⟩ := Finset.mem_filter.mp hq
    have hex : ∃ q' : ℕ, q ^ 2 = q' ^ 2 ∧ isSmoothOn P q' ∧ q'.primeFactorsList.length = m :=
      ⟨q, rfl, hsm, hlen⟩
    simp only [hex, ↓reduceIte]
    rw [show Nat.sqrt (q ^ 2) = q by rw [sq]; exact Nat.sqrt_eq q,
      multPow_mul_cpow c (2 * s) hsm.1, hcpow2 q hsm.1]
    ring

/-! ## 2. Sharp Diagonal Mean-Square Bounds -/

/-- Helper: `‖multPow c n‖² / n = ∏_{p ∈ n.primeFactors} (‖c p‖² / p) ^ (n.factorization p)`. -/
lemma norm_multPow_sq_div_eq (c : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖multPow c n‖ ^ 2 / (n : ℝ) =
      ∏ p ∈ n.primeFactors, (‖c p‖ ^ 2 / (p : ℝ)) ^ (n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    have h0 : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      simpa [Finsupp.prod, Nat.support_factorization] using h
    have h := congrArg (Nat.cast (R := ℝ)) h0
    simpa [Nat.cast_prod, Nat.cast_pow] using h.symm
  unfold multPow
  rw [norm_prod, ← Finset.prod_pow, hfac, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm (n.factorization p) 2, pow_mul, div_pow]

/-- Sharp diagonal bound for `blockHomCoeff`: `diag ≤ m! * (∑_{p ∈ P} ‖c p‖² / p)^m`. -/
theorem dirichletPolyDiag_blockHom_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (m X : ℕ) (c : ℕ → ℂ)
    (hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ m → n ≤ X) :
    dirichletPolyDiag X (blockHomCoeff P m c) ≤
      (Nat.factorial m : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) ^ m := by
  unfold dirichletPolyDiag blockHomCoeff
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
    (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = m)]
  have h0 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬(isSmoothOn P n ∧ n.primeFactorsList.length = m)),
      ‖if isSmoothOn P n ∧ n.primeFactorsList.length = m then
        (Nat.factorial m : ℂ) * multPow c n * (multNu n : ℂ) else 0‖ ^ 2 / (n : ℝ) = 0 :=
    Finset.sum_eq_zero fun n hn => by
      have h := (Finset.mem_filter.mp hn).2; simp [h]
  rw [h0, add_zero]
  rw [prime_sum_pow_eq_factorial_mul_sum_real hP (fun p => ‖c p‖ ^ 2 / (p : ℝ)) m X hX,
    ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hcond := (Finset.mem_filter.mp hn).2
  simp only [hcond, and_self, ↓reduceIte]
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (multNu_pos n).le, mul_pow, mul_pow]
  have hnu2 : multNu n ^ 2 ≤ multNu n := by nlinarith [multNu_pos n, multNu_le_one n]
  calc (Nat.factorial m : ℝ) ^ 2 * ‖multPow c n‖ ^ 2 * multNu n ^ 2 / (n : ℝ)
      = (Nat.factorial m : ℝ) * (Nat.factorial m : ℝ) * (‖multPow c n‖ ^ 2 / (n : ℝ)) * multNu n ^ 2 := by ring
    _ ≤ (Nat.factorial m : ℝ) * (Nat.factorial m : ℝ) * (‖multPow c n‖ ^ 2 / (n : ℝ)) * multNu n :=
        mul_le_mul_of_nonneg_left hnu2 (by positivity)
    _ = (Nat.factorial m : ℝ) * (Nat.factorial m : ℝ) *
          ((∏ p ∈ n.primeFactors, (‖c p‖ ^ 2 / (p : ℝ)) ^ (n.factorization p)) * multNu n) := by
        rw [norm_multPow_sq_div_eq c hcond.1.1]; ring

/-- Sharp diagonal bound for `blockExpCoeff`: `diag ≤ exp (k² ∑_{p ∈ P} ‖c p‖² / p)`. -/
theorem dirichletPolyDiag_blockExp_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (k : ℝ) (R X : ℕ) (c : ℕ → ℂ)
    (hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ R → n ≤ X) :
    dirichletPolyDiag X (blockExpCoeff P k R c) ≤
      Real.exp (k ^ 2 * ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) := by
  unfold dirichletPolyDiag blockExpCoeff
  set S := (Finset.Icc 1 X).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length ≤ R)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
    (fun n => isSmoothOn P n ∧ n.primeFactorsList.length ≤ R)]
  have h0 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬(isSmoothOn P n ∧ n.primeFactorsList.length ≤ R)),
      ‖if isSmoothOn P n ∧ n.primeFactorsList.length ≤ R then
        (k : ℂ) ^ n.primeFactorsList.length * multPow c n * (multNu n : ℂ) else 0‖ ^ 2 / (n : ℝ) = 0 :=
    Finset.sum_eq_zero fun n hn => by
      have h := (Finset.mem_filter.mp hn).2; simp [h]
  rw [h0, add_zero]
  have hmaps : ∀ n ∈ S, n.primeFactorsList.length ∈ Finset.range (R + 1) := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hn).2.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hV_nn : 0 ≤ ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ d ∈ Finset.range (R + 1),
        ∑ n ∈ S.filter (fun n => n.primeFactorsList.length = d),
          ‖if isSmoothOn P n ∧ n.primeFactorsList.length ≤ R then
            (k : ℂ) ^ n.primeFactorsList.length * multPow c n * (multNu n : ℂ) else 0‖ ^ 2 / (n : ℝ)
      ≤ ∑ d ∈ Finset.range (R + 1), (k ^ 2 * ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) ^ d / (Nat.factorial d : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdR : d ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hfeq : S.filter (fun n => n.primeFactorsList.length = d) =
            (Finset.Icc 1 X).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = d) := by
          ext n; simp only [S, Finset.mem_filter]; constructor
          · rintro ⟨⟨hIcc, hsm, _⟩, rfl⟩; exact ⟨hIcc, hsm, rfl⟩
          · rintro ⟨hIcc, hsm, hlen⟩; exact ⟨⟨hIcc, hsm, hlen.le.trans hdR⟩, hlen⟩
        rw [hfeq, mul_pow, prime_sum_pow_eq_factorial_mul_sum_real hP (fun p => ‖c p‖ ^ 2 / (p : ℝ)) d X
          (fun n hn hlen => hX n hn (hlen.trans hdR))]
        have hfac_ne : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        rw [← mul_assoc, mul_comm ((k ^ 2) ^ d), mul_assoc, mul_div_cancel_left₀ _ hfac_ne, Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨_, hsm, hlen⟩ := Finset.mem_filter.mp hn
        have hcond : isSmoothOn P n ∧ n.primeFactorsList.length ≤ R := ⟨hsm, hlen.le.trans hdR⟩
        simp only [hcond, and_self, ↓reduceIte]
        rw [hlen]
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (multNu_pos n).le, mul_pow, mul_pow]
        have hk2d : (‖k‖ ^ d) ^ 2 = (k ^ 2) ^ d := by
          rw [Real.norm_eq_abs, ← pow_mul, mul_comm d 2, pow_mul, sq_abs]
        rw [hk2d]
        have hnu2 : multNu n ^ 2 ≤ multNu n := by nlinarith [multNu_pos n, multNu_le_one n]
        calc (k ^ 2) ^ d * ‖multPow c n‖ ^ 2 * multNu n ^ 2 / (n : ℝ)
            = (k ^ 2) ^ d * (‖multPow c n‖ ^ 2 / (n : ℝ)) * multNu n ^ 2 := by ring
          _ ≤ (k ^ 2) ^ d * (‖multPow c n‖ ^ 2 / (n : ℝ)) * multNu n :=
              mul_le_mul_of_nonneg_left hnu2 (by positivity)
          _ = (k ^ 2) ^ d * ((∏ p ∈ n.primeFactors, (‖c p‖ ^ 2 / (p : ℝ)) ^ (n.factorization p)) * multNu n) := by
              rw [norm_multPow_sq_div_eq c hsm.1]; ring
    _ ≤ Real.exp (k ^ 2 * ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) :=
        Real.sum_le_exp_of_nonneg (mul_nonneg (sq_nonneg k) hV_nn) (R + 1)

/-- Sharp diagonal bound for `sqHomCoeff`: `diag ≤ m! * (∑_{p ∈ P} ‖c p‖² / p²)^m`. -/
theorem dirichletPolyDiag_sqHom_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (m X : ℕ) (c : ℕ → ℂ)
    (hX : ∀ q : ℕ, isSmoothOn P q → q.primeFactorsList.length ≤ m → q ^ 2 ≤ X) :
    dirichletPolyDiag X (sqHomCoeff P m c) ≤
      (Nat.factorial m : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ m := by
  have hqX : ∀ q : ℕ, isSmoothOn P q → q.primeFactorsList.length ≤ m → q ≤ X := fun q hq hlen =>
    le_trans (Nat.le_self_pow (by omega : 2 ≠ 0) q) (hX q hq hlen)
  unfold dirichletPolyDiag sqHomCoeff
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
    (fun n => ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m)]
  have h0 : ∑ n ∈ (Finset.Icc 1 X).filter
      (fun n => ¬∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m),
      ‖if ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m then
        (Nat.factorial m : ℂ) * multPow c (Nat.sqrt n) * (multNu (Nat.sqrt n) : ℂ) else 0‖ ^ 2 / (n : ℝ) = 0 :=
    Finset.sum_eq_zero fun n hn => by
      have h := (Finset.mem_filter.mp hn).2; simp [h]
  rw [h0, add_zero]
  rw [prime_sum_pow_eq_factorial_mul_sum_real hP (fun p => ‖c p‖ ^ 2 / ((p : ℝ) ^ 2)) m X hqX,
    ← mul_assoc, Finset.mul_sum]
  have hbij : ∑ n ∈ (Finset.Icc 1 X).filter
        (fun n => ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m),
        ‖if ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m then
          (Nat.factorial m : ℂ) * multPow c (Nat.sqrt n) * (multNu (Nat.sqrt n) : ℂ) else 0‖ ^ 2 / (n : ℝ) =
      ∑ q ∈ (Finset.Icc 1 X).filter (fun q => isSmoothOn P q ∧ q.primeFactorsList.length = m),
        ‖(Nat.factorial m : ℂ) * multPow c q * (multNu q : ℂ)‖ ^ 2 / ((q : ℝ) ^ 2) := by
    symm
    refine Finset.sum_bij (fun q _ => q ^ 2) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨_, hsm, hlen⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨one_le_pow₀ hsm.1, hX q hsm hlen.le⟩, q, rfl, hsm, hlen⟩
    · intro q₁ _ q₂ _ heq; exact Nat.pow_left_injective (by omega : 2 ≠ 0) heq
    · intro n hn
      obtain ⟨_, q, rfl, hsm, hlen⟩ := Finset.mem_filter.mp hn
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsm.1, hqX q hsm hlen.le⟩, hsm, hlen⟩, rfl⟩
    · intro q hq
      obtain ⟨_, hsm, hlen⟩ := Finset.mem_filter.mp hq
      have hex : ∃ q' : ℕ, q ^ 2 = q' ^ 2 ∧ isSmoothOn P q' ∧ q'.primeFactorsList.length = m :=
        ⟨q, rfl, hsm, hlen⟩
      simp only [hex, ↓reduceIte]
      rw [show Nat.sqrt (q ^ 2) = q by rw [sq]; exact Nat.sqrt_eq q, Nat.cast_pow]
  rw [hbij]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨_, hsm, _⟩ := Finset.mem_filter.mp hq
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (multNu_pos q).le, mul_pow, mul_pow]
  have hnu2 : multNu q ^ 2 ≤ multNu q := by nlinarith [multNu_pos q, multNu_le_one q]
  have hprod_sq : ‖multPow c q‖ ^ 2 / ((q : ℝ) ^ 2) =
      ∏ p ∈ q.primeFactors, (‖c p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ (q.factorization p) := by
    have hq1 : 1 ≤ q := hsm.1
    have hq0 : q ≠ 0 := by omega
    have hfac : ((q : ℝ) ^ 2) = ∏ p ∈ q.primeFactors, ((p : ℝ) ^ 2) ^ (q.factorization p) := by
      have h0' : ∏ p ∈ q.primeFactors, p ^ q.factorization p = q := by
        have h := Nat.prod_factorization_pow_eq_self hq0
        simpa [Finsupp.prod, Nat.support_factorization] using h
      have h := congrArg (Nat.cast (R := ℝ)) h0'
      have h2 : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) ^ (q.factorization p) := by
        simpa [Nat.cast_prod, Nat.cast_pow] using h.symm
      rw [h2, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm _ 2, pow_mul]
    unfold multPow
    rw [norm_prod, ← Finset.prod_pow, hfac, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [norm_pow, ← pow_mul, mul_comm (q.factorization p) 2, pow_mul, div_pow]
  calc (Nat.factorial m : ℝ) ^ 2 * ‖multPow c q‖ ^ 2 * multNu q ^ 2 / ((q : ℝ) ^ 2)
      = (Nat.factorial m : ℝ) * (Nat.factorial m : ℝ) * (‖multPow c q‖ ^ 2 / ((q : ℝ) ^ 2)) * multNu q ^ 2 := by ring
    _ ≤ (Nat.factorial m : ℝ) * (Nat.factorial m : ℝ) * (‖multPow c q‖ ^ 2 / ((q : ℝ) ^ 2)) * multNu q :=
        mul_le_mul_of_nonneg_left hnu2 (by positivity)
    _ = (Nat.factorial m : ℝ) * (Nat.factorial m : ℝ) *
          ((∏ p ∈ q.primeFactors, (‖c p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ (q.factorization p)) * multNu q) := by
        rw [hprod_sq]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `dirichletPolyDiag_blockExp_le` on `P = {2, 3}`, `k = 1`, `R = 2`, `X = 9`. -/
example :
    dirichletPolyDiag 9 (blockExpCoeff {2, 3} 1 2 (fun _ => 1)) ≤
      Real.exp (1 ^ 2 * ∑ p ∈ ({2, 3} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2 / (p : ℝ)) := by
  refine dirichletPolyDiag_blockExp_le ?_ 1 2 9 (fun _ => 1) ?_
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  · intro n hn hlen
    have hn1 : 1 ≤ n := hn.1
    have hn0 : n ≠ 0 := by omega
    have hprod := Nat.prod_primeFactorsList hn0
    have hlist : ∀ l : List ℕ, (∀ p ∈ l, p ≤ 3) → l.prod ≤ 3 ^ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.prod_cons, List.length_cons, pow_succ']
        exact Nat.mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (by simp [hp]))
    have hmem : ∀ p ∈ n.primeFactorsList, p ≤ 3 := fun p hp => by
      have hp' : p ∈ ({2, 3} : Finset ℕ) := hn.2 p (List.mem_toFinset.mpr hp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp'; omega
    have hle := hlist n.primeFactorsList hmem
    rw [hprod] at hle
    exact hle.trans (Nat.pow_le_pow_right (by norm_num) hlen)

end HardGapBarrier1.HarperComb
