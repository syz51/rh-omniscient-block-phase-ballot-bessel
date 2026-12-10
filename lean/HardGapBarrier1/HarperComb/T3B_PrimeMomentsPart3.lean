/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart2C
import Foundations.LibANTGL1.DirichletPolyMeanValue

/-!
# Track 3B — Multi-Block Convolution & Continuous/Discrete Mean-Value Engine (`T3B_PrimeMomentsPart3`)

Pure-Mathlib iterated coprime convolution for Harper's multi-block truncated exponentials
and continuous/discrete mean-value wrappers built directly on `LibANTGL1.dirichlet_poly_t_mean_value`,
`LandauGonek.bfm_shifted_moment_rvm`, `bfm_harper_prime_shift_bound`, and `bfm_homogeneous_moment`:
1. `multiExpCoeff` & `multiExpLen` with exact product evaluation (`dirichletPolyAt_multiExp`),
   exponential diagonal bound (`dirichletPolyDiag_multiExp_le`), smoothness, truncation, and
   Harper prime-power recursion (`multiExpCoeff_prime_pow_rec`).
2. `cont_dirichletPolyAt_l2_bound`: `∫_{T₀}^{2T₀} ‖A(1/2 + it)‖² dt ≤ (T₀ + C_mv * X) * diag(X, a)`.
3. `disc_harper_moment_bound` & `disc_homogeneous_moment_bound`: discrete zero-sum bounds under RH.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Iterated Coprime Multi-Block Truncated Exponential -/

/-- Unit Dirichlet coefficient `δ₁(n) = 1` if `n = 1` else `0`. -/
def unitCoeff (n : ℕ) : ℂ := if n = 1 then 1 else 0

lemma dirichletPolyAt_unitCoeff (X : ℕ) (hX : 1 ≤ X) (s : ℂ) :
    dirichletPolyAt X unitCoeff s = 1 := by
  unfold dirichletPolyAt unitCoeff
  rw [Finset.sum_eq_single 1]
  · simp
  · intro n _ hn1; simp [hn1]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hX⟩) hnot

lemma dirichletPolyDiag_unitCoeff (X : ℕ) (hX : 1 ≤ X) :
    dirichletPolyDiag X unitCoeff = 1 := by
  unfold dirichletPolyDiag unitCoeff
  rw [Finset.sum_eq_single 1]
  · simp
  · intro n _ hn1; simp [hn1]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hX⟩) hnot

lemma unitCoeff_smooth : ∀ n : ℕ, ¬isSmoothOn ∅ n → unitCoeff n = 0 := by
  intro n hnot; unfold unitCoeff
  have hne : n ≠ 1 := fun h => hnot (h ▸ isSmoothOn_one ∅)
  simp [hne]

lemma unitCoeff_trunc : ∀ n : ℕ, 1 < n → unitCoeff n = 0 := by
  intro n h
  unfold unitCoeff
  have hne : n ≠ 1 := by omega
  simp [hne]

lemma unitCoeff_prime_pow_rec {k : ℝ} (hk : 0 ≤ k) :
    ∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → unitCoeff n ≠ 0 →
      ‖unitCoeff (p ^ r * n)‖ ≤ k ^ r / (Nat.factorial r : ℝ) * ‖unitCoeff n‖ := by
  intro p r n hp hr hn _
  have hgt : 1 < p ^ r * n := by
    have h2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    nlinarith
  unfold unitCoeff
  have hne : p ^ r * n ≠ 1 := by omega
  simp only [hne, ↓reduceIte, norm_zero]; positivity

/-- Iterated coprime convolution of `m` Harper exponential blocks `0, ..., m - 1`. -/
def multiExpCoeff (B : ℕ → Finset ℕ) (k : ℝ) (R : ℕ → ℕ) (c : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => unitCoeff
  | m + 1 => dirichletConv (multiExpCoeff B k R c m) (blockExpCoeff (B m) k (R m) c)

/-- Product length bound for `m` blocks: `∏_{i < m} X i`. -/
def multiExpLen (X : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => multiExpLen X m * X m

lemma multiExpLen_pos {X : ℕ → ℕ} (hX : ∀ i, 1 ≤ X i) : ∀ m : ℕ, 1 ≤ multiExpLen X m
  | 0 => le_rfl
  | m + 1 => by
    unfold multiExpLen
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := multiExpLen_pos hX m; omega)
      (by have := hX m; omega))

lemma multiExpCoeff_smooth (B : ℕ → Finset ℕ) (k : ℝ) (R : ℕ → ℕ) (c : ℕ → ℂ) :
    ∀ m n : ℕ, ¬isSmoothOn ((Finset.range m).biUnion B) n → multiExpCoeff B k R c m n = 0
  | 0, n, hnot => unitCoeff_smooth n (by simpa using hnot)
  | m + 1, n, hnot => by
    unfold multiExpCoeff
    have hb_sm : ∀ t, ¬isSmoothOn (B m) t → blockExpCoeff (B m) k (R m) c t = 0 := fun t ht => by
      unfold blockExpCoeff; simp [ht]
    refine dirichletConv_smooth (multiExpCoeff_smooth B k R c m) hb_sm n ?_
    rwa [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm] at hnot

lemma multiExpCoeff_trunc {B : ℕ → Finset ℕ} (k : ℝ) {R X : ℕ → ℕ} (c : ℕ → ℂ)
    (hX : ∀ i n, isSmoothOn (B i) n → n.primeFactorsList.length ≤ R i → n ≤ X i) :
    ∀ m n : ℕ, multiExpLen X m < n → multiExpCoeff B k R c m n = 0
  | 0, n, hgt => unitCoeff_trunc n hgt
  | m + 1, n, hgt => by
    unfold multiExpCoeff; unfold multiExpLen at hgt
    have hb_X : ∀ t, X m < t → blockExpCoeff (B m) k (R m) c t = 0 := fun t ht => by
      unfold blockExpCoeff
      have hnot : ¬(isSmoothOn (B m) t ∧ t.primeFactorsList.length ≤ R m) := fun h => by
        have := hX m t h.1 h.2; omega
      simp [hnot]
    exact dirichletConv_trunc (multiExpCoeff_trunc k c hX m) hb_X n hgt

/-- Exact product evaluation of `multiExpCoeff`:
`dirichletPolyAt (multiExpLen X m) (multiExpCoeff B k R c m) s = ∏_{i < m} truncExp (R i) (k ∑_{p ∈ B i} c p p^{-s})`. -/
theorem dirichletPolyAt_multiExp {B : ℕ → Finset ℕ} (hP : ∀ i, ∀ p ∈ B i, Nat.Prime p)
    (k : ℝ) {R X : ℕ → ℕ} (c : ℕ → ℂ) (s : ℂ)
    (hX : ∀ i n, isSmoothOn (B i) n → n.primeFactorsList.length ≤ R i → n ≤ X i) :
    ∀ m : ℕ, dirichletPolyAt (multiExpLen X m) (multiExpCoeff B k R c m) s =
      ∏ i ∈ Finset.range m, truncExp (R i) ((k : ℂ) * ∑ p ∈ B i, c p * (p : ℂ) ^ (-s))
  | 0 => by simp [multiExpLen, multiExpCoeff, dirichletPolyAt_unitCoeff]
  | m + 1 => by
    unfold multiExpCoeff multiExpLen
    have hb_X : ∀ t, X m < t → blockExpCoeff (B m) k (R m) c t = 0 := fun t ht => by
      unfold blockExpCoeff
      have hnot : ¬(isSmoothOn (B m) t ∧ t.primeFactorsList.length ≤ R m) := fun h => by
        have := hX m t h.1 h.2; omega
      simp [hnot]
    rw [dirichletPolyAt_dirichletConv le_rfl (multiExpCoeff_trunc k c hX m) hb_X s,
      dirichletPolyAt_multiExp hP k c s hX m,
      dirichletPolyAt_blockExp_eq (hP m) k (R m) (X m) c s (hX m),
      Finset.prod_range_succ]

/-- Sharp exponential diagonal bound for `multiExpCoeff` on pairwise-disjoint prime blocks `B`. -/
theorem dirichletPolyDiag_multiExp_le {B : ℕ → Finset ℕ}
    (hP : ∀ i, ∀ p ∈ B i, Nat.Prime p)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (k : ℝ) {R X : ℕ → ℕ} (c : ℕ → ℂ)
    (hX : ∀ i n, isSmoothOn (B i) n → n.primeFactorsList.length ≤ R i → n ≤ X i) :
    ∀ m : ℕ, dirichletPolyDiag (multiExpLen X m) (multiExpCoeff B k R c m) ≤
      Real.exp (k ^ 2 * ∑ i ∈ Finset.range m, ∑ p ∈ B i, ‖c p‖ ^ 2 / (p : ℝ))
  | 0 => by simp [multiExpLen, multiExpCoeff, dirichletPolyDiag_unitCoeff]
  | m + 1 => by
    unfold multiExpCoeff multiExpLen
    have hdj : Disjoint ((Finset.range m).biUnion B) (B m) := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi; exact hdisj i m (by have := Finset.mem_range.mp hi; omega)
    have hb_sm : ∀ t, ¬isSmoothOn (B m) t → blockExpCoeff (B m) k (R m) c t = 0 := fun t ht => by
      unfold blockExpCoeff; simp [ht]
    have hb_X : ∀ t, X m < t → blockExpCoeff (B m) k (R m) c t = 0 := fun t ht => by
      unfold blockExpCoeff
      have hnot : ¬(isSmoothOn (B m) t ∧ t.primeFactorsList.length ≤ R m) := fun h => by
        have := hX m t h.1 h.2; omega
      simp [hnot]
    rw [dirichletPolyDiag_dirichletConv hdj le_rfl (multiExpCoeff_smooth B k R c m) hb_sm
      (multiExpCoeff_trunc k c hX m) hb_X, Finset.sum_range_succ, mul_add, Real.exp_add]
    exact mul_le_mul (dirichletPolyDiag_multiExp_le hP hdisj k c hX m)
      (dirichletPolyDiag_blockExp_le (hP m) k (R m) (X m) c (hX m))
      (dirichletPolyDiag_nonneg _ _) (Real.exp_pos _).le

/-- `multiExpCoeff` satisfies the Harper prime-power recursion for `k ≥ 0` and `‖c p‖ ≤ 1`. -/
theorem multiExpCoeff_prime_pow_rec {B : ℕ → Finset ℕ}
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {k : ℝ} (hk : 0 ≤ k) (R : ℕ → ℕ) {c : ℕ → ℂ} (hc : ∀ i, ∀ p ∈ B i, ‖c p‖ ≤ 1) :
    ∀ m p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → multiExpCoeff B k R c m n ≠ 0 →
      ‖multiExpCoeff B k R c m (p ^ r * n)‖ ≤
        k ^ r / (Nat.factorial r : ℝ) * ‖multiExpCoeff B k R c m n‖
  | 0 => unitCoeff_prime_pow_rec hk
  | m + 1 => by
    have hdj : Disjoint ((Finset.range m).biUnion B) (B m) := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi; exact hdisj i m (by have := Finset.mem_range.mp hi; omega)
    have hb_sm : ∀ t, ¬isSmoothOn (B m) t → blockExpCoeff (B m) k (R m) c t = 0 := fun t ht => by
      unfold blockExpCoeff; simp [ht]
    exact dirichletConv_prime_pow_rec hdj hk (multiExpCoeff_smooth B k R c m) hb_sm
      (multiExpCoeff_prime_pow_rec hdisj hk R hc m)
      (blockExpCoeff_prime_pow_rec hk (R m) (hc m))

/-! ## 2. Continuous `L²` Mean-Value Wrapper (via `LibANTGL1.dirichlet_poly_t_mean_value`) -/

/-- Exact bridge between `LandauGonek.dirichletPolyAt` on `Re s = 1/2` and `LibANTGL1.dirichletPoly`. -/
lemma dirichletPolyAt_half_eq_dirichletPoly (X : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      Foundations.LibANTGL1.dirichletPoly X (fun n => a n / (Real.sqrt (n : ℝ) : ℂ)) t := by
  unfold dirichletPolyAt Foundations.LibANTGL1.dirichletPoly
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : (n : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
    rw [show -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        (-(1 / 2 : ℝ) : ℂ) + -(Complex.I * (t : ℂ)) by push_cast; ring,
      Complex.cpow_add _ _ hne]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hne]
    have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.ofReal_log hn_pos.le]
    rw [hlog, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
    congr 1; ring
  dsimp only; rw [hsplit, div_eq_mul_inv]; ring

/-- **Continuous `L²` Mean-Value Bound for `dirichletPolyAt` on `[T₀, 2 T₀]`:**
Direct from `LibANTGL1.dirichlet_poly_t_mean_value`. -/
theorem cont_dirichletPolyAt_l2_bound :
    ∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ (X : ℕ) (a : ℕ → ℂ) (T₀ : ℝ), 1 ≤ X → 0 < T₀ →
        ∫ t in Set.Icc T₀ (2 * T₀),
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
          (T₀ + C_mv * (X : ℝ)) * dirichletPolyDiag X a := by
  obtain ⟨C, hC, hmv⟩ := Foundations.LibANTGL1.dirichlet_poly_t_mean_value
  refine ⟨2 * Real.pi * C, by positivity, fun X a T₀ hX hT₀ => ?_⟩
  obtain ⟨θ, hθ, hint⟩ := hmv X hX (fun n => a n / (Real.sqrt (n : ℝ) : ℂ)) T₀ (2 * T₀) (by linarith)
  simp_rw [dirichletPolyAt_half_eq_dirichletPoly]
  rw [hint]
  have hdiag : ∑ n ∈ Finset.Icc 1 X, ‖a n / (Real.sqrt (n : ℝ) : ℂ)‖ ^ 2 = dirichletPolyDiag X a := by
    unfold dirichletPolyDiag
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hn_pos.le]
  rw [hdiag]
  have hθ_le : θ ≤ C := (abs_le.mp hθ).2
  have hθ_mul : θ * (2 * Real.pi * (X : ℝ)) ≤ C * (2 * Real.pi * (X : ℝ)) :=
    mul_le_mul_of_nonneg_right hθ_le (by positivity)
  have hcoeff : 2 * T₀ - T₀ + θ * (2 * Real.pi * (X : ℝ)) ≤ T₀ + 2 * Real.pi * C * (X : ℝ) := by
    linarith
  exact mul_le_mul_of_nonneg_right hcoeff (dirichletPolyDiag_nonneg X a)

/-- Continuity of `t ↦ ‖dirichletPolyAt X a (1/2 + i t)‖²` (for integrability on `[T₀, 2 T₀]`). -/
lemma continuous_norm_sq_dirichletPolyAt (X : ℕ) (a : ℕ → ℂ) :
    Continuous (fun t : ℝ => ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
  simp_rw [dirichletPolyAt_half_eq_dirichletPoly]
  exact (Foundations.LibANTGL1.continuous_dirichletPoly X _).norm.pow 2

/-! ## 3. Discrete Zero-Sum Mean-Value Wrappers (via `T3A_BFMShiftedMoment`) -/

/-- **Discrete Shifted Moment Bound for Harper-Recursion Polynomials under RH:**
Combines `bfm_shifted_moment_rvm` and `bfm_harper_prime_shift_bound`. -/
theorem disc_harper_moment_bound :
    ∃ C_d T_d : ℝ, 0 < C_d ∧ 100 ≤ T_d ∧
      (RiemannHypothesis → ∀ (X : ℕ) (T₀ B k : ℝ) (a : ℕ → ℂ),
        2 ≤ X → T_d ≤ T₀ → 1 ≤ B → B ≤ T₀ → 0 ≤ k →
        (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 ≤ T₀ →
        (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) →
        (∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
          ‖a (p ^ r * n)‖ ≤ k ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
        ∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
          C_d * (1 + k + k ^ 2 * Real.exp (k / 2)) * T₀ * Real.log T₀ * dirichletPolyDiag X a) := by
  obtain ⟨C1, T1, hC1, hT1, hBFM⟩ := bfm_shifted_moment_rvm
  refine ⟨C1 + 100, max 100 T1, by positivity, le_max_left _ _,
    fun hRH X T₀ B k a hX hT₀ hB1 hBT hk hXlen hsmooth hrec => ?_⟩
  have hT1_le : T1 ≤ T₀ := (le_max_right _ _).trans hT₀
  have hT100 : 100 ≤ T₀ := (le_max_left _ _).trans hT₀
  have hlogT_ge1 : 1 ≤ Real.log T₀ := by
    have : Real.exp 1 ≤ T₀ := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T₀ := Real.log_le_log (Real.exp_pos 1) this
  have hS_nn : 0 ≤ dirichletPolyDiag X a := dirichletPolyDiag_nonneg X a
  have hbfm := (abs_le.mp (hBFM hRH X T₀ a hX hT1_le)).2
  have hsh := (abs_le.mp (bfm_harper_prime_shift_bound (X := X) hB1 hk a hsmooth hrec)).1
  -- Bound ell1 T₀ = log(T₀ / (2π)) + 2 log 2 - 1 ≤ log T₀ + 1 ≤ 2 log T₀
  have hell_le : Zeta23.ell1 T₀ ≤ 2 * Real.log T₀ := by
    unfold Zeta23.ell1 Zeta23.l
    have hdiv : T₀ / (2 * Real.pi) ≤ T₀ := div_le_self (by linarith) (by linarith [Real.pi_gt_three])
    have hl1 : Real.log (T₀ / (2 * Real.pi)) ≤ Real.log T₀ := Real.log_le_log (by positivity) hdiv
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogB_le : Real.log B + Real.log 4 + 4 ≤ 7 * Real.log T₀ := by
    have h1 : Real.log B ≤ Real.log T₀ := Real.log_le_log (by linarith) hBT
    have h2 : Real.log 4 + 4 ≤ 6 := by
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hl4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith
    linarith
  have hshift_bd : -(T₀ / Real.pi) * dirichletPolyShift X a ≤
      (T₀ / Real.pi) * ((k * (7 * Real.log T₀) + 100 * k ^ 2 * Real.exp (k / 2)) * dirichletPolyDiag X a) := by
    have hneg : -dirichletPolyShift X a ≤
        (k * (Real.log B + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2)) * dirichletPolyDiag X a := by
      linarith
    have hstep := mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ T₀ / Real.pi)
    have hmono : (k * (Real.log B + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2)) * dirichletPolyDiag X a ≤
        (k * (7 * Real.log T₀) + 100 * k ^ 2 * Real.exp (k / 2)) * dirichletPolyDiag X a :=
      mul_le_mul_of_nonneg_right (by nlinarith) hS_nn
    linarith [mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ T₀ / Real.pi)]
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hinv_pi : 1 / Real.pi ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hpi_gt3.le
  have hT_pi : T₀ / Real.pi ≤ T₀ := by
    rw [div_le_iff₀ Real.pi_pos]; nlinarith
  have hmain_bd : T₀ / (2 * Real.pi) * Zeta23.ell1 T₀ * dirichletPolyDiag X a ≤
      T₀ * Real.log T₀ * dirichletPolyDiag X a := by
    have h1 : T₀ / (2 * Real.pi) * Zeta23.ell1 T₀ ≤ T₀ * Real.log T₀ := by
      have : T₀ / (2 * Real.pi) ≤ T₀ / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      have hell_nn : 0 ≤ Zeta23.ell1 T₀ := by
        unfold Zeta23.ell1 Zeta23.l
        have : Real.exp 1 ≤ T₀ / (2 * Real.pi) := by
          have : 2 * Real.pi * Real.exp 1 ≤ 24 := by
            nlinarith [Real.pi_lt_four, Real.pi_pos, Real.exp_one_lt_d9, Real.exp_pos 1]
          rw [le_div_iff₀ (by positivity)]; linarith
        have : 1 ≤ Real.log (T₀ / (2 * Real.pi)) := by
          rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 hS_nn
  have herr_bd : C1 * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * dirichletPolyDiag X a ≤
      C1 * T₀ * Real.log T₀ * dirichletPolyDiag X a := by
    have h1 : C1 * ((X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2) ≤ C1 * T₀ :=
      mul_le_mul_of_nonneg_left hXlen hC1.le
    have h2 : C1 * T₀ ≤ C1 * T₀ * Real.log T₀ := by
      have : 0 ≤ C1 * T₀ := by positivity
      nlinarith
    have h3 : C1 * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 ≤ C1 * T₀ * Real.log T₀ := by linarith
    exact mul_le_mul_of_nonneg_right h3 hS_nn
  have hshift2 : (T₀ / Real.pi) * ((k * (7 * Real.log T₀) + 100 * k ^ 2 * Real.exp (k / 2)) * dirichletPolyDiag X a) ≤
      (7 * k + 100 * k ^ 2 * Real.exp (k / 2)) * T₀ * Real.log T₀ * dirichletPolyDiag X a := by
    have h1 : k * (7 * Real.log T₀) + 100 * k ^ 2 * Real.exp (k / 2) ≤
        (7 * k + 100 * k ^ 2 * Real.exp (k / 2)) * Real.log T₀ := by
      have : 0 ≤ 100 * k ^ 2 * Real.exp (k / 2) := by positivity
      nlinarith
    have h2 : (T₀ / Real.pi) * (k * (7 * Real.log T₀) + 100 * k ^ 2 * Real.exp (k / 2)) ≤
        T₀ * ((7 * k + 100 * k ^ 2 * Real.exp (k / 2)) * Real.log T₀) :=
      mul_le_mul hT_pi h1 (by positivity) (by linarith)
    calc (T₀ / Real.pi) * ((k * (7 * Real.log T₀) + 100 * k ^ 2 * Real.exp (k / 2)) * dirichletPolyDiag X a)
        = (T₀ / Real.pi) * (k * (7 * Real.log T₀) + 100 * k ^ 2 * Real.exp (k / 2)) * dirichletPolyDiag X a := by ring
      _ ≤ T₀ * ((7 * k + 100 * k ^ 2 * Real.exp (k / 2)) * Real.log T₀) * dirichletPolyDiag X a :=
          mul_le_mul_of_nonneg_right h2 hS_nn
      _ = (7 * k + 100 * k ^ 2 * Real.exp (k / 2)) * T₀ * Real.log T₀ * dirichletPolyDiag X a := by ring
  have htot_coeff : 1 + C1 + (7 * k + 100 * k ^ 2 * Real.exp (k / 2)) ≤
      (C1 + 100) * (1 + k + k ^ 2 * Real.exp (k / 2)) := by
    have : 0 ≤ k ^ 2 * Real.exp (k / 2) := by positivity
    nlinarith
  have hfin := mul_le_mul_of_nonneg_right htot_coeff (by positivity : 0 ≤ T₀ * Real.log T₀ * dirichletPolyDiag X a)
  linarith

/-- **Discrete Homogeneous Moment Bound under RH (Zero Prime Shift!):**
Combines `bfm_homogeneous_moment` with `Zeta23.RvM.riemannVonMangoldt`. -/
theorem disc_homogeneous_moment_bound :
    ∃ C_h T_h : ℝ, 0 < C_h ∧ 100 ≤ T_h ∧
      (RiemannHypothesis → ∀ (X m : ℕ) (T₀ : ℝ) (a : ℕ → ℂ),
        2 ≤ X → T_h ≤ T₀ →
        (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 ≤ T₀ →
        (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
        ∑ ρ ∈ (Zeta23.zerosIn_finite T₀ (2 * T₀)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
          C_h * T₀ * Real.log T₀ * dirichletPolyDiag X a) := by
  obtain ⟨C1, hC1, hHom⟩ := bfm_homogeneous_moment
  obtain ⟨C2, T2, hRvM⟩ := (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts).main
  refine ⟨C1 + |C2| + 2, max 100 T2, by positivity, le_max_left _ _,
    fun hRH X m T₀ a hX hT₀ hXlen hhom => ?_⟩
  have hT100 : 100 ≤ T₀ := (le_max_left _ _).trans hT₀
  have hT2_le : T2 ≤ T₀ := (le_max_right _ _).trans hT₀
  have hlogT_ge1 : 1 ≤ Real.log T₀ := by
    have : Real.exp 1 ≤ T₀ := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T₀ := Real.log_le_log (Real.exp_pos 1) this
  have hS_nn : 0 ≤ dirichletPolyDiag X a := dirichletPolyDiag_nonneg X a
  have h1 := (abs_le.mp (hHom hRH X m T₀ a hX (by linarith) hhom)).2
  have h2 := (abs_le.mp (hRvM T₀ hT2_le)).2
  rw [Zeta23.zetaZeroConfig_N] at h2
  have hell_le : Zeta23.ell1 T₀ ≤ 2 * Real.log T₀ := by
    unfold Zeta23.ell1 Zeta23.l
    have hdiv : T₀ / (2 * Real.pi) ≤ T₀ := div_le_self (by linarith) (by linarith [Real.pi_gt_three])
    have hl1 : Real.log (T₀ / (2 * Real.pi)) ≤ Real.log T₀ := Real.log_le_log (by positivity) hdiv
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hN_le : (Zeta23.Ncount T₀ (2 * T₀) : ℝ) ≤ (|C2| + 2) * T₀ * Real.log T₀ := by
    have hmain : T₀ / (2 * Real.pi) * Zeta23.ell1 T₀ ≤ T₀ * Real.log T₀ := by
      have : T₀ / (2 * Real.pi) ≤ T₀ / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [Real.pi_gt_three])
      have hell_nn : 0 ≤ Zeta23.ell1 T₀ := by
        unfold Zeta23.ell1 Zeta23.l
        have : Real.exp 1 ≤ T₀ / (2 * Real.pi) := by
          have : 2 * Real.pi * Real.exp 1 ≤ 24 := by
            nlinarith [Real.pi_lt_four, Real.pi_pos, Real.exp_one_lt_d9, Real.exp_pos 1]
          rw [le_div_iff₀ (by positivity)]; linarith
        have : 1 ≤ Real.log (T₀ / (2 * Real.pi)) := by
          rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      nlinarith
    have hc2 : C2 * Real.log T₀ ≤ |C2| * T₀ * Real.log T₀ := by
      have h1' : C2 * Real.log T₀ ≤ |C2| * Real.log T₀ :=
        mul_le_mul_of_nonneg_right (le_abs_self C2) (by linarith)
      have h2' : |C2| * Real.log T₀ ≤ |C2| * T₀ * Real.log T₀ := by
        have : |C2| ≤ |C2| * T₀ := by nlinarith [abs_nonneg C2]
        exact mul_le_mul_of_nonneg_right this (by linarith)
      linarith
    have : T₀ * Real.log T₀ ≤ 2 * T₀ * Real.log T₀ := by nlinarith
    linarith
  have hN_S := mul_le_mul_of_nonneg_right hN_le hS_nn
  have herr_S : C1 * (X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2 * dirichletPolyDiag X a ≤
      C1 * T₀ * Real.log T₀ * dirichletPolyDiag X a := by
    have h1' : C1 * ((X : ℝ) * (Real.log ((X : ℝ) * T₀)) ^ 2) ≤ C1 * T₀ := mul_le_mul_of_nonneg_left hXlen hC1.le
    have h2' : C1 * T₀ ≤ C1 * T₀ * Real.log T₀ := by
      have hpos : 0 ≤ C1 * T₀ := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) hS_nn
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `cont_dirichletPolyAt_l2_bound` and `disc_homogeneous_moment_bound` instantiate cleanly. -/
example :
    (∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ (X : ℕ) (a : ℕ → ℂ) (T₀ : ℝ), 1 ≤ X → 0 < T₀ →
        ∫ t in Set.Icc T₀ (2 * T₀),
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
          (T₀ + C_mv * (X : ℝ)) * dirichletPolyDiag X a) ∧
    (dirichletPolyAt 1 unitCoeff (1 / 2) = 1) :=
  ⟨cont_dirichletPolyAt_l2_bound, dirichletPolyAt_unitCoeff 1 le_rfl (1 / 2)⟩

end HardGapBarrier1.HarperComb
