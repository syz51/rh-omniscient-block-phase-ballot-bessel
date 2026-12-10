/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.Weight2F1AndVariance
import MultiscaleBulk.Bulk.GeneralLambdaBFH
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart5
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart2A

/-!
# Paper B2-5 Wave 2A — General-`(λ, C₂, β_K, r, ε)` Harper + `BFM` Setup (`GenHarperSetup`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) foundation for our
reusable general-`C₂` / general-`λ` / stopped-`β_K` Harper + `BFM` shifted-moment engine
(designed for direct reuse by Wave 3 `B25Main` AND Paper B2-2 Unified `standalone-formalization`):
1. `shiftDelta` & `lam_le_shiftDelta_mul_log`: links `B25MultiscaleBulk` shift `δ₁` to `λ_eff ≥ λ`.
2. Downward-anchored grid `genK`, `genBeta`, `genCutoff`, `genBlock`, `genBlockAbove` hitting
   `β_K` **exactly** at `i = K` (handling both `K ≥ 1` and `K = 0` uniformly for `B_Whit`).
3. Scaled prime-power recursion `multiExpCoeff_prime_pow_rec_scaled` for `‖c p‖ ≤ M_w` (`M_w ≥ 1`).
4. Absolute-constant asymptotic `BFM` wrappers `disc_harper_moment_asymp` and `disc_hom_moment_asymp`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg Z_lam_anti
   b_delta_prime_mul_rpow b_delta_prime_sq_mul_rpow)

namespace MultiscaleBulk.OptLambda

noncomputable section

/-! ## 1. Shift Parameter `shiftDelta` & Effective `λ_eff ≥ λ` -/

/-- Effective horizontal shift `δ₁(T, λ, β) = (1 + λ / (2π β)) α₀(T)` matching `GeneralLambdaBFH`. -/
def shiftDelta (T lam β : ℝ) : ℝ :=
  (1 + lam / (2 * Real.pi * β)) * alpha0 T

lemma shiftDelta_pos {T lam β : ℝ} (hT : 1000 ≤ T) (hlam : 0 < lam) (hβ : 0 < β) :
    0 < shiftDelta T lam β := by
  unfold shiftDelta
  have hα : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
  positivity

lemma lam_le_shiftDelta_mul_log {T lam β : ℝ} (hT : 1000 ≤ T) (hlam : 0 < lam) (hβ : 0 < β) :
    lam ≤ shiftDelta T lam β * Real.log (T ^ β) := by
  have hTpos : 0 < T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hLT_le : L_T T ≤ Real.log T := L_T_le_log hTpos
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hα : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
  rw [Real.log_rpow hTpos β]
  unfold shiftDelta
  have h1 : (lam / (2 * Real.pi * β)) * alpha0 T * (β * L_T T) = lam := by
    unfold alpha0; field_simp [hLT.ne', Real.pi_pos.ne', hβ.ne']
  have h2 : (lam / (2 * Real.pi * β)) * alpha0 T * (β * L_T T) ≤
      (lam / (2 * Real.pi * β)) * alpha0 T * (β * Real.log T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLT_le hβ.le) (by positivity)
  have h3 : (lam / (2 * Real.pi * β)) * alpha0 T * (β * Real.log T) ≤
      (1 + lam / (2 * Real.pi * β)) * alpha0 T * (β * Real.log T) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hβ.le hlogT_nn)
  linarith

lemma norm_c_prime_le {T lam β M_w : ℝ} {p : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) (hp : Nat.Prime p) (hpx : (p : ℝ) ≤ T ^ β)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) :
    ‖c_prime (T ^ β) (shiftDelta T lam β) p‖ ≤ M_w := by
  unfold c_prime
  rw [b_delta_prime_mul_rpow hp hpx, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < Real.log (p : ℝ) / Real.log (T ^ β) := div_pos hlp hlogx
  have hu1 : Real.log (p : ℝ) / Real.log (T ^ β) ≤ 1 :=
    (div_le_one hlogx).mpr (Real.log_le_log (by exact_mod_cast hp.pos) hpx)
  exact hMw _ _ (lam_le_shiftDelta_mul_log hT hlam hβ) hu0 hu1

lemma norm_c_primeSq_le {T lam β M_w : ℝ} {p : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) (hp : Nat.Prime p) (hpx : (p : ℝ) ^ 2 ≤ T ^ β)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) :
    ‖c_primeSq (T ^ β) (shiftDelta T lam β) p‖ ≤ M_w / 2 := by
  unfold c_primeSq
  rw [b_delta_prime_sq_mul_rpow hp hpx, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log (T ^ β) := div_pos (by linarith) hlogx
  have hu1 : 2 * Real.log (p : ℝ) / Real.log (T ^ β) ≤ 1 := by
    rw [div_le_one hlogx]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlog2 := Real.log_le_log (pow_pos hp_pos 2) hpx
    rw [Real.log_pow] at hlog2; push_cast at hlog2; exact hlog2
  have hw := hMw _ _ (lam_le_shiftDelta_mul_log hT hlam hβ) hu0 hu1
  linarith

lemma norm_c_primeSq_small_le_one {T lam β : ℝ} {p : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) (hp : Nat.Prime p) (hpx : (p : ℝ) ^ 2 ≤ T ^ β)
    (hsmall : (2 * Real.log (p : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1) :
    ‖c_primeSq (T ^ β) (shiftDelta T lam β) p‖ ≤ 1 := by
  unfold c_primeSq
  rw [b_delta_prime_sq_mul_rpow hp hpx, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log (T ^ β) := div_pos (by linarith) hlogx
  have hu1 : 2 * Real.log (p : ℝ) / Real.log (T ^ β) ≤ 1 := by
    rw [div_le_one hlogx]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlog2 := Real.log_le_log (pow_pos hp_pos 2) hpx
    rw [Real.log_pow] at hlog2; push_cast at hlog2; exact hlog2
  have hw := abs_w_lambda_small_u_le_two hlam (lam_le_shiftDelta_mul_log hT hlam hβ) hu0 hu1 hsmall
  linarith

lemma norm_c_prime_small_le_two {T lam β : ℝ} {p : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) (hp : Nat.Prime p) (hpx : (p : ℝ) ≤ T ^ β)
    (hsmall : (Real.log (p : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1) :
    ‖c_prime (T ^ β) (shiftDelta T lam β) p‖ ≤ 2 := by
  unfold c_prime
  rw [b_delta_prime_mul_rpow hp hpx, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < Real.log (p : ℝ) / Real.log (T ^ β) := div_pos hlp hlogx
  have hu1 : Real.log (p : ℝ) / Real.log (T ^ β) ≤ 1 :=
    (div_le_one hlogx).mpr (Real.log_le_log (by exact_mod_cast hp.pos) hpx)
  exact abs_w_lambda_small_u_le_two hlam (lam_le_shiftDelta_mul_log hT hlam hβ) hu0 hu1 hsmall

/-! ## 2. Downward-Anchored General Harper Grid (`genK`, `genBeta`, `genBlock`) -/

/-- Number of steps `K` below `β_K` down to `c_β / (L_2 T)²` with ratio `r > 1` (`K = 0` when `β_K ≤ c_β / (L_2 T)²`). -/
def genK (β_K r c_β T : ℝ) : ℕ :=
  if β_K ≤ c_β / (L_2 T) ^ 2 then 0
  else Nat.ceil (Real.log (β_K * (L_2 T) ^ 2 / c_β) / Real.log r)

/-- Downward-anchored exponent `β_i = β_K * r^{-(K - i)}` for `0 ≤ i ≤ K`, hitting `β_K` **exact** at `i = K`. -/
def genBeta (β_K r : ℝ) (K i : ℕ) : ℝ :=
  β_K * r ^ (-((K - i : ℕ) : ℝ))

/-- Block cutoff `x_i = T^{β_i}`. -/
def genCutoff (β_K r : ℝ) (K : ℕ) (T : ℝ) (i : ℕ) : ℝ :=
  T ^ (genBeta β_K r K i)

/-- Prime block `B_i`: primes in `[2, ⌊x_0⌋]` for `i = 0`, and `(⌊x_{i-1}⌋, ⌊x_i⌋]` for `i ≥ 1`. -/
def genBlock (β_K r : ℝ) (K : ℕ) (T : ℝ) : ℕ → Finset ℕ
  | 0 => (Finset.Icc 2 ⌊genCutoff β_K r K T 0⌋₊).filter Nat.Prime
  | i + 1 => (Finset.Ioc ⌊genCutoff β_K r K T i⌋₊ ⌊genCutoff β_K r K T (i + 1)⌋₊).filter Nat.Prime

/-- Above-shell prime block: filters block `0` to primes `p > 2^{m+1}` (disjoint from `sqShell x m`). -/
def genBlockAbove (β_K r : ℝ) (K : ℕ) (T : ℝ) (m : ℕ) : ℕ → Finset ℕ
  | 0 => (genBlock β_K r K T 0).filter (fun p => 2 ^ (m + 1) < p)
  | i + 1 => genBlock β_K r K T (i + 1)

/-- Block-`i` prime Dirichlet polynomial at cutoff `x_ℓ` and shift `δ_ℓ`. -/
def genF (β_K r lam : ℝ) (K : ℕ) (T : ℝ) (ℓ i : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ genBlock β_K r K T i,
    c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p * (p : ℂ) ^ (-s)

/-- Prime-square shell polynomial `Q_m(s)` at cutoff `x_ℓ` and shift `δ_ℓ`. -/
def genQ (β_K r lam : ℝ) (K : ℕ) (T : ℝ) (ℓ m : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ sqShell (genCutoff β_K r K T ℓ) m,
    c_primeSq (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)

/-- Block amplitude threshold: `A_0 = 2 M_w β_0^{-3/4}` and `A_i = A_step β_i^{-1/2}` (`i ≥ 1`). -/
def genA (β_K r A_step M_w : ℝ) (K : ℕ) : ℕ → ℝ
  | 0 => 2 * M_w * (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ))
  | i + 1 => A_step * (genBeta β_K r K (i + 1)) ^ (-(1 / 2 : ℝ))

/-- Truncation degree `R_i = ⌈20 (k + 1) A_i⌉ + 2`. -/
def genR (k β_K r A_step M_w : ℝ) (K i : ℕ) : ℕ :=
  Nat.ceil (20 * (k + 1) * genA β_K r A_step M_w K i) + 2

/-- Homogeneous Chebyshev power `m_j = ⌊(1 - ε) / β_j⌋`. -/
def genM (β_K r ε : ℝ) (K j : ℕ) : ℕ :=
  Nat.floor ((1 - ε) / genBeta β_K r K j)

/-- Large prime-square shell power tailored to general `(k, M_w, ε)` (length `≤ T^{ε / 4}`). -/
def genSqLargeR (k M_w ε T : ℝ) (m : ℕ) : ℕ :=
  min (Nat.ceil (40 * (k ^ 2 + k + 10) * M_w * L_2 T))
      (Nat.floor ((ε / 8) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2)))

/-- Multi-block exponential coefficient `E_ℓ(k)` up to block `ℓ`. -/
def genExpCoeff (k β_K r A_step M_w lam : ℝ) (K : ℕ) (T : ℝ) (ℓ : ℕ) : ℕ → ℂ :=
  multiExpCoeff (genBlock β_K r K T) k (genR k β_K r A_step M_w K)
    (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ))) (ℓ + 1)

/-- Above-shell multi-block exponential coefficient `E_ℓ^{>m}(k)` (disjoint from `sqShell x_ℓ m`). -/
def genExpAboveCoeff (k β_K r A_step M_w lam : ℝ) (K : ℕ) (T : ℝ) (ℓ m : ℕ) : ℕ → ℂ :=
  multiExpCoeff (genBlockAbove β_K r K T m) k (genR k β_K r A_step M_w K)
    (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ))) (ℓ + 1)

/-- Product length bound for `E_ℓ(k)`. -/
def genExpLen (k β_K r A_step M_w : ℝ) (K : ℕ) (T : ℝ) (ℓ : ℕ) : ℕ :=
  multiExpLen (fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k β_K r A_step M_w K i) (ℓ + 1)

/-! ### Grid Algebra & Block Partition Lemmas -/

lemma genBeta_last (β_K r : ℝ) (K : ℕ) : genBeta β_K r K K = β_K := by
  unfold genBeta; simp

lemma genBeta_pos {β_K r : ℝ} (hβ : 0 < β_K) (hr : 1 < r) (K i : ℕ) :
    0 < genBeta β_K r K i := by
  unfold genBeta; positivity

lemma genBeta_eq_div {β_K r : ℝ} (hr : 0 < r) (K i : ℕ) :
    genBeta β_K r K i = β_K / r ^ (K - i) := by
  unfold genBeta
  rw [Real.rpow_neg hr.le, Real.rpow_natCast, div_eq_mul_inv]

lemma genBeta_le_top {β_K r : ℝ} (hβ : 0 < β_K) (hr : 1 < r) (K i : ℕ) :
    genBeta β_K r K i ≤ β_K := by
  rw [genBeta_eq_div (by linarith)]
  exact div_le_self hβ.le (one_le_pow₀ hr.le)

lemma genBeta_mono {β_K r : ℝ} (hβ : 0 < β_K) (hr : 1 < r) (K : ℕ) {i j : ℕ} (hij : i ≤ j) :
    genBeta β_K r K i ≤ genBeta β_K r K j := by
  rw [genBeta_eq_div (by linarith), genBeta_eq_div (by linarith)]
  have hsub : K - j ≤ K - i := Nat.sub_le_sub_left hij K
  exact div_le_div_of_nonneg_left hβ.le (pow_pos (by linarith) _) (pow_le_pow_right₀ hr.le hsub)

lemma genBeta_succ {β_K r : ℝ} (hr : 1 < r) {K i : ℕ} (hi : i < K) :
    genBeta β_K r K (i + 1) = r * genBeta β_K r K i := by
  rw [genBeta_eq_div (by linarith), genBeta_eq_div (by linarith)]
  have hsub : K - i = (K - (i + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  have h1 : r ≠ 0 := by linarith
  have h2 : r ^ (K - (i + 1)) ≠ 0 := pow_ne_zero _ h1
  field_simp [h1, h2]

lemma genBeta_ratio {β_K r : ℝ} (hr : 1 < r) {K i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    genBeta β_K r K i = genBeta β_K r K j * r ^ (-((j - i : ℕ) : ℝ)) := by
  rw [genBeta_eq_div (by linarith), genBeta_eq_div (by linarith),
    Real.rpow_neg (by linarith), Real.rpow_natCast]
  have hsub : K - i = (K - j) + (j - i) := by omega
  rw [hsub, pow_add]; field_simp [pow_ne_zero _ (show r ≠ 0 by linarith)]

lemma genBeta_zero_le {β_K r c_β T : ℝ} (hβ : 0 < β_K) (hr : 1 < r) (hc : 0 < c_β) (hT : 100 ≤ T) :
    genBeta β_K r (genK β_K r c_β T) 0 ≤ c_β / (L_2 T) ^ 2 := by
  have hL2 : 0 < L_2 T := L_2_pos hT
  unfold genK
  split_ifs with hle
  · simpa [genBeta_last] using hle
  · push Not at hle
    set u := Real.log (β_K * (L_2 T) ^ 2 / c_β) / Real.log r
    rw [genBeta_eq_div (by linarith), Nat.sub_zero, div_le_div_iff₀ (pow_pos (by linarith) _) (sq_pos_of_pos hL2)]
    have hgt1 : 1 < β_K * (L_2 T) ^ 2 / c_β := by
      rw [one_lt_div hc, ← div_lt_iff₀ (sq_pos_of_pos hL2)]; exact hle
    have hceil : u ≤ (Nat.ceil u : ℝ) := Nat.le_ceil u
    have hpow : β_K * (L_2 T) ^ 2 / c_β ≤ r ^ Nat.ceil u := by
      rw [← Real.rpow_natCast r (Nat.ceil u), Real.rpow_def_of_pos (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left hceil (Real.log_pos hr).le
      have hrew : Real.log r * u = Real.log (β_K * (L_2 T) ^ 2 / c_β) := by
        dsimp only [u]; field_simp [(Real.log_pos hr).ne']
      rw [hrew] at hmul
      calc β_K * (L_2 T) ^ 2 / c_β = Real.exp (Real.log (β_K * (L_2 T) ^ 2 / c_β)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log r * (Nat.ceil u : ℝ)) := Real.exp_le_exp.mpr hmul
    have := (div_le_iff₀ hc).mp hpow
    linarith

lemma genBeta_zero_ge_min {β_K r c_β T : ℝ} (hβ : 0 < β_K) (hr : 1 < r) (hc : 0 < c_β) (hT : 100 ≤ T) :
    min β_K (c_β / (r * (L_2 T) ^ 2)) ≤ genBeta β_K r (genK β_K r c_β T) 0 := by
  have hL2 : 0 < L_2 T := L_2_pos hT
  unfold genK
  split_ifs with hle
  · rw [genBeta_last]; exact min_le_left _ _
  · push Not at hle
    refine (min_le_right _ _).trans ?_
    set u := Real.log (β_K * (L_2 T) ^ 2 / c_β) / Real.log r
    have hgt1 : 1 < β_K * (L_2 T) ^ 2 / c_β := by
      rw [one_lt_div hc, ← div_lt_iff₀ (sq_pos_of_pos hL2)]; exact hle
    have hu_pos : 0 < u := div_pos (Real.log_pos hgt1) (Real.log_pos hr)
    have hceil_lt : (Nat.ceil u : ℝ) < u + 1 := Nat.ceil_lt_add_one hu_pos.le
    have hpow : r ^ Nat.ceil u < r * (β_K * (L_2 T) ^ 2 / c_β) := by
      rw [← Real.rpow_natCast r (Nat.ceil u), Real.rpow_def_of_pos (by linarith)]
      have hmul := mul_lt_mul_of_pos_left hceil_lt (Real.log_pos hr)
      have hrew : Real.log r * (u + 1) = Real.log (r * (β_K * (L_2 T) ^ 2 / c_β)) := by
        rw [Real.log_mul (by linarith) (by positivity)]
        dsimp only [u]; field_simp [(Real.log_pos hr).ne']; ring
      rw [hrew] at hmul
      calc Real.exp (Real.log r * (Nat.ceil u : ℝ))
          < Real.exp (Real.log (r * (β_K * (L_2 T) ^ 2 / c_β))) := Real.exp_lt_exp.mpr hmul
        _ = r * (β_K * (L_2 T) ^ 2 / c_β) := Real.exp_log (by positivity)
    rw [genBeta_eq_div (by linarith), Nat.sub_zero,
      div_le_div_iff₀ (by positivity) (pow_pos (by linarith) _)]
    have h1 : c_β * r ^ Nat.ceil u < c_β * (r * (β_K * (L_2 T) ^ 2 / c_β)) :=
      mul_lt_mul_of_pos_left hpow hc
    have h2 : c_β * (r * (β_K * (L_2 T) ^ 2 / c_β)) = β_K * (r * (L_2 T) ^ 2) := by
      field_simp [hc.ne']
    linarith

lemma genK_le_max_bound {β_K r c_β T : ℝ} (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr : 1 < r)
    (hc : 0 < c_β) (hc_le : c_β ≤ (L_2 T) ^ 2) (hT : 100 ≤ T) :
    (genK β_K r c_β T : ℝ) ≤ Real.log ((L_2 T) ^ 2 / c_β) / Real.log r + 1 := by
  have hL2 : 0 < L_2 T := L_2_pos hT
  have hge1 : 1 ≤ (L_2 T) ^ 2 / c_β := (one_le_div hc).mpr hc_le
  have hnn : 0 ≤ Real.log ((L_2 T) ^ 2 / c_β) / Real.log r :=
    div_nonneg (Real.log_nonneg hge1) (Real.log_pos hr).le
  unfold genK
  split_ifs with hle
  · push_cast; linarith
  · push Not at hle
    set u := Real.log (β_K * (L_2 T) ^ 2 / c_β) / Real.log r
    have hgt1 : 1 < β_K * (L_2 T) ^ 2 / c_β := by
      rw [one_lt_div hc, ← div_lt_iff₀ (sq_pos_of_pos hL2)]; exact hle
    have hu_pos : 0 < u := div_pos (Real.log_pos hgt1) (Real.log_pos hr)
    have hceil : (Nat.ceil u : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one hu_pos.le).le
    have hule : u ≤ Real.log ((L_2 T) ^ 2 / c_β) / Real.log r := by
      apply div_le_div_of_nonneg_right _ (Real.log_pos hr).le
      apply Real.log_le_log (by positivity)
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (L_2 T)]) hc.le
    linarith

lemma genCutoff_mono {β_K r T : ℝ} (hβ : 0 < β_K) (hr : 1 < r) (hT : 1 ≤ T) (K : ℕ) :
    Monotone (genCutoff β_K r K T) := fun _ _ hij =>
  Real.rpow_le_rpow_of_exponent_le hT (genBeta_mono hβ hr K hij)

lemma genBlock_prime (β_K r : ℝ) (K : ℕ) (T : ℝ) (i : ℕ) :
    ∀ p ∈ genBlock β_K r K T i, Nat.Prime p := by
  cases i with
  | zero => intro p hp; exact (Finset.mem_filter.mp hp).2
  | succ i => intro p hp; exact (Finset.mem_filter.mp hp).2

lemma genBlockAbove_subset (β_K r : ℝ) (K : ℕ) (T : ℝ) (m i : ℕ) :
    genBlockAbove β_K r K T m i ⊆ genBlock β_K r K T i := by
  cases i with
  | zero => exact Finset.filter_subset _ _
  | succ i => exact Finset.Subset.rfl

lemma genBlockAbove_prime (β_K r : ℝ) (K : ℕ) (T : ℝ) (m i : ℕ) :
    ∀ p ∈ genBlockAbove β_K r K T m i, Nat.Prime p :=
  fun p hp => genBlock_prime β_K r K T i p (genBlockAbove_subset β_K r K T m i hp)

lemma genBlock_disjoint {β_K r T : ℝ} (hβ : 0 < β_K) (hr : 1 < r) (hT : 1 ≤ T) (K : ℕ) :
    ∀ i j : ℕ, i ≠ j → Disjoint (genBlock β_K r K T i) (genBlock β_K r K T j) := by
  have hle : ∀ a b : ℕ, a < b → Disjoint (genBlock β_K r K T a) (genBlock β_K r K T b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p hpa hpb
    cases b with
    | zero => omega
    | succ b =>
      have hgt : ⌊genCutoff β_K r K T b⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpb).1).1
      have hcut : ⌊genCutoff β_K r K T a⌋₊ ≤ ⌊genCutoff β_K r K T b⌋₊ :=
        Nat.floor_mono (genCutoff_mono hβ hr hT K (by omega))
      cases a with
      | zero =>
        have hpa' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpa).1).2
        omega
      | succ a =>
        have hpa' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpa).1).2
        omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hle i j hlt
  · exact (hle j i hgt).symm

lemma genBlockAbove_disjoint {β_K r T : ℝ} (hβ : 0 < β_K) (hr : 1 < r) (hT : 1 ≤ T) (K m : ℕ) :
    ∀ i j : ℕ, i ≠ j → Disjoint (genBlockAbove β_K r K T m i) (genBlockAbove β_K r K T m j) :=
  fun i j hij =>
    (genBlock_disjoint hβ hr hT K i j hij).mono
      (genBlockAbove_subset β_K r K T m i) (genBlockAbove_subset β_K r K T m j)

lemma genBlockAbove_disjoint_sqShell {β_K r T : ℝ} (hβ : 0 < β_K) (hr : 1 < r) (hT : 1 ≤ T)
    (K m : ℕ) (hm_cut : 2 ^ (m + 1) ≤ ⌊genCutoff β_K r K T 0⌋₊) (x : ℝ) (i : ℕ) :
    Disjoint (genBlockAbove β_K r K T m i) (sqShell x m) := by
  rw [Finset.disjoint_left]
  intro p hpi hps
  have hple : p ≤ 2 ^ (m + 1) :=
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hps).1).2.trans (min_le_left _ _)
  cases i with
  | zero =>
    have hgt : 2 ^ (m + 1) < p := (Finset.mem_filter.mp hpi).2
    omega
  | succ i =>
    have hgt : ⌊genCutoff β_K r K T i⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1).1
    have hcut : ⌊genCutoff β_K r K T 0⌋₊ ≤ ⌊genCutoff β_K r K T i⌋₊ :=
      Nat.floor_mono (genCutoff_mono hβ hr hT K (Nat.zero_le i))
    omega

lemma genBlock_le_cutoff (β_K r : ℝ) (K : ℕ) (T : ℝ) (i : ℕ) :
    ∀ p ∈ genBlock β_K r K T i, p ≤ ⌊genCutoff β_K r K T i⌋₊ := by
  cases i with
  | zero => intro p hp; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  | succ i => intro p hp; exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2

lemma genBlock_biUnion_eq_primeSet {β_K r T : ℝ} (hβ : 0 < β_K) (hr : 1 < r) (hT : 1 ≤ T)
    (K : ℕ) (hx0 : 2 ≤ genCutoff β_K r K T 0) :
    ∀ ℓ : ℕ, (Finset.range (ℓ + 1)).biUnion (genBlock β_K r K T) =
      primeSet (genCutoff β_K r K T ℓ) := by
  intro ℓ; induction ℓ with
  | zero => simp [genBlock, primeSet]
  | succ ℓ ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    ext p
    simp only [Finset.mem_union, primeSet, genBlock, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    have hmono : ⌊genCutoff β_K r K T ℓ⌋₊ ≤ ⌊genCutoff β_K r K T (ℓ + 1)⌋₊ :=
      Nat.floor_mono (genCutoff_mono hβ hr hT K (Nat.le_succ ℓ))
    have h2 : 2 ≤ ⌊genCutoff β_K r K T ℓ⌋₊ :=
      (Nat.le_floor hx0).trans (Nat.floor_mono (genCutoff_mono hβ hr hT K (Nat.zero_le ℓ)))
    constructor
    · rintro (⟨⟨h1, h2'⟩, hpr⟩ | ⟨⟨h1, h2'⟩, hpr⟩) <;> exact ⟨⟨by omega, by omega⟩, hpr⟩
    · rintro ⟨⟨h1, h2'⟩, hpr⟩
      by_cases h : p ≤ ⌊genCutoff β_K r K T ℓ⌋₊
      · exact Or.inr ⟨⟨h1, h⟩, hpr⟩
      · exact Or.inl ⟨⟨by omega, h2'⟩, hpr⟩

lemma P_x_eq_sum_genF {β_K r lam T : ℝ} (hβ : 0 < β_K) (hr : 1 < r) (hT : 1 ≤ T)
    (K : ℕ) (hx0 : 2 ≤ genCutoff β_K r K T 0) (ℓ : ℕ) (s : ℂ) :
    P_x (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) s =
      ∑ i ∈ Finset.range (ℓ + 1), genF β_K r lam K T ℓ i s := by
  unfold P_x genF
  rw [← genBlock_biUnion_eq_primeSet hβ hr hT K hx0 ℓ]
  refine Finset.sum_biUnion fun i _ j _ hij => ?_
  exact genBlock_disjoint hβ hr hT K i j hij

/-! ## 3. Scaled Multi-Block Prime-Power Recursion (`‖c p‖ ≤ M_w`) -/

lemma multPow_div_const (c : ℕ → ℂ) (M : ℝ) (hM : M ≠ 0) :
    ∀ n : ℕ, 1 ≤ n →
      multPow (fun p => c p / (M : ℂ)) n = multPow c n / (M : ℂ) ^ n.primeFactorsList.length := by
  intro n
  refine Nat.strong_induction_on n fun n ih hn1 => ?_
  by_cases h1 : n = 1
  · subst h1; simp [multPow]
  · set p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime h1
    have hdvd : p ∣ n := Nat.minFac_dvd n
    set m := n / p
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
    have hmlt : m < n := Nat.div_lt_self (by omega) hp.one_lt
    have hmul : p * m = n := Nat.mul_div_cancel' hdvd
    have hlen : n.primeFactorsList.length = 1 + m.primeFactorsList.length := by
      have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero (by omega : m ≠ 0)
      rw [hmul] at hperm
      have hpl : p.primeFactorsList.length = 1 := by rw [Nat.primeFactorsList_prime hp]; simp
      simpa [List.length_append, hpl] using hperm.length_eq
    have hmp1 := multPow_prime_pow_mul (fun q => c q / (M : ℂ)) (r := 1) hp hm1
    have hmp2 := multPow_prime_pow_mul c (r := 1) hp hm1
    simp only [pow_one, hmul] at hmp1 hmp2
    rw [hmp1, hmp2, ih m hmlt hm1, hlen, pow_add, pow_one]
    have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
    field_simp [hMc, pow_ne_zero _ hMc]

lemma blockExpCoeff_scaled (P : Finset ℕ) (k M : ℝ) (hM : M ≠ 0) (R : ℕ) (c : ℕ → ℂ) :
    blockExpCoeff P k R c = blockExpCoeff P (k * M) R (fun p => c p / (M : ℂ)) := by
  funext n
  unfold blockExpCoeff
  split_ifs with h
  · rw [multPow_div_const c M hM n h.1.1]
    have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
    push_cast; rw [mul_pow]; field_simp [pow_ne_zero _ hMc]
  · rfl

lemma multiExpCoeff_scaled (B : ℕ → Finset ℕ) (k M : ℝ) (hM : M ≠ 0) (R : ℕ → ℕ) (c : ℕ → ℂ) :
    ∀ m : ℕ, multiExpCoeff B k R c m = multiExpCoeff B (k * M) R (fun p => c p / (M : ℂ)) m
  | 0 => rfl
  | m + 1 => by
    unfold multiExpCoeff
    rw [multiExpCoeff_scaled B k M hM R c m, blockExpCoeff_scaled (B m) k M hM (R m) c]

/-- Scaled Harper prime-power recursion for `multiExpCoeff` with `‖c p‖ ≤ M_w` (`M_w > 0`). -/
theorem multiExpCoeff_prime_pow_rec_scaled {B : ℕ → Finset ℕ}
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {k M_w : ℝ} (hk : 0 ≤ k) (hMw : 0 < M_w) (R : ℕ → ℕ) {c : ℕ → ℂ}
    (hc : ∀ i, ∀ p ∈ B i, ‖c p‖ ≤ M_w) :
    ∀ m p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → multiExpCoeff B k R c m n ≠ 0 →
      ‖multiExpCoeff B k R c m (p ^ r * n)‖ ≤
        (k * M_w) ^ r / (Nat.factorial r : ℝ) * ‖multiExpCoeff B k R c m n‖ := by
  intro m
  rw [multiExpCoeff_scaled B k M_w hMw.ne' R c m]
  refine multiExpCoeff_prime_pow_rec hdisj (mul_nonneg hk hMw.le) R (fun i p hp => ?_) m
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hMw.le]
  exact (div_le_one hMw).mpr (hc i p hp)

/-! ## 4. Absolute-Constant Asymptotic `BFM` Moment Wrappers -/

/-- **Absolute-Constant Asymptotic `BFM` Wrapper (`disc_harper_moment_asymp`):**
Requiring `k_eff * (log B + log 4 + 4) + 100 * k_eff² * exp(k_eff / 2) ≤ log T` yields a
universal constant `C_bfm > 0` independent of `k_eff`, `B`, `C₁`, and `B_*`! -/
theorem disc_harper_moment_asymp :
    ∃ C_bfm T_bfm : ℝ, 0 < C_bfm ∧ 1000 ≤ T_bfm ∧
      (RiemannHypothesis → ∀ (X : ℕ) (T B k_eff : ℝ) (a : ℕ → ℂ),
        2 ≤ X → T_bfm ≤ T → 1 ≤ B → B ≤ T → 0 ≤ k_eff →
        (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
        k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ Real.log T →
        (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) →
        (∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
          ‖a (p ^ r * n)‖ ≤ k_eff ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
        ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
          C_bfm * T * L_T T * dirichletPolyDiag X a) := by
  obtain ⟨C_rvm, T_rvm, hCrvm, _, hBFM⟩ := bfm_shifted_moment_rvm
  refine ⟨C_rvm + 4, max 1000 T_rvm, by positivity, le_max_left _ _,
    fun hRH X T B k_eff a hX hT hB1 _hBT hk hXlen hkeff hsm hrec => ?_⟩
  have hT1000 : 1000 ≤ T := le_trans (le_max_left _ _) hT
  have hTrvm : T_rvm ≤ T := le_trans (le_max_right _ _) hT
  have hS_nn : 0 ≤ dirichletPolyDiag X a := dirichletPolyDiag_nonneg X a
  have hmain := (abs_le.mp (hBFM hRH X T a hX hTrvm)).2
  have hshift := (abs_le.mp (bfm_harper_prime_shift_bound (X := X) hB1 hk a hsm hrec)).1
  have hLT1 : 1 ≤ L_T T := one_le_L_T (by linarith)
  have hLT_half : Real.log T / 2 ≤ L_T T := half_log_le_L_T (by linarith)
  have hTpos : 0 < T := by linarith
  have hell : Zeta23.ell1 T ≤ 2 * L_T T := by
    unfold Zeta23.ell1 Zeta23.l L_T at *
    linarith [Real.log_two_lt_d9]
  have hterm1 : T / (2 * Real.pi) * Zeta23.ell1 T ≤ T * L_T T := by
    have h1 : T / (2 * Real.pi) * Zeta23.ell1 T ≤ T / (2 * Real.pi) * (2 * L_T T) :=
      mul_le_mul_of_nonneg_left hell (by positivity)
    have h2 : T / (2 * Real.pi) * (2 * L_T T) = (1 / Real.pi) * (T * L_T T) := by
      field_simp [Real.pi_pos.ne']
    have h3 : 1 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    nlinarith [mul_nonneg hTpos.le (show 0 ≤ L_T T by linarith)]
  have hterm2 : -(T / Real.pi) * dirichletPolyShift X a ≤ T * L_T T * dirichletPolyDiag X a := by
    have hneg : -dirichletPolyShift X a ≤ Real.log T * dirichletPolyDiag X a := by
      calc -dirichletPolyShift X a
          ≤ (k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2)) *
              dirichletPolyDiag X a := by linarith
        _ ≤ Real.log T * dirichletPolyDiag X a := mul_le_mul_of_nonneg_right hkeff hS_nn
    calc -(T / Real.pi) * dirichletPolyShift X a
        = (T / Real.pi) * (-dirichletPolyShift X a) := by ring
      _ ≤ (T / Real.pi) * (Real.log T * dirichletPolyDiag X a) :=
          mul_le_mul_of_nonneg_left hneg (by positivity)
      _ ≤ (T / 2) * (2 * L_T T * dirichletPolyDiag X a) := by
          have hpi2 : T / Real.pi ≤ T / 2 :=
            div_le_div_of_nonneg_left hTpos.le two_pos (by linarith [Real.pi_gt_three])
          exact mul_le_mul hpi2 (mul_le_mul_of_nonneg_right (by linarith) hS_nn)
            (mul_nonneg (Real.log_nonneg (by linarith)) hS_nn) (by positivity)
      _ = T * L_T T * dirichletPolyDiag X a := by ring
  have hterm3 : C_rvm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a ≤
      C_rvm * T * L_T T * dirichletPolyDiag X a := by
    have h1 : (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T * L_T T := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hCrvm.le
    calc C_rvm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a
        = (C_rvm * ((X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2)) * dirichletPolyDiag X a := by ring
      _ ≤ (C_rvm * (T * L_T T)) * dirichletPolyDiag X a := mul_le_mul_of_nonneg_right h2 hS_nn
      _ = C_rvm * T * L_T T * dirichletPolyDiag X a := by ring
  have hterm1S := mul_le_mul_of_nonneg_right hterm1 hS_nn
  have hTL_nn : 0 ≤ T * L_T T * dirichletPolyDiag X a := by positivity
  linarith

/-- Absolute-constant `BFM` wrapper for homogeneous degree-`m` polynomials (zero prime shift!). -/
theorem disc_hom_moment_asymp :
    ∃ C_bfm T_bfm : ℝ, 0 < C_bfm ∧ 1000 ≤ T_bfm ∧
      (RiemannHypothesis → ∀ (X m : ℕ) (T : ℝ) (a : ℕ → ℂ),
        2 ≤ X → T_bfm ≤ T →
        (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
        (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
        ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
          C_bfm * T * L_T T * dirichletPolyDiag X a) := by
  obtain ⟨C_rvm, T_rvm, hCrvm, _, hBFM⟩ := bfm_shifted_moment_rvm
  refine ⟨C_rvm + 4, max 1000 T_rvm, by positivity, le_max_left _ _,
    fun hRH X m T a hX hT hXlen hhom => ?_⟩
  have hT1000 : 1000 ≤ T := le_trans (le_max_left _ _) hT
  have hTrvm : T_rvm ≤ T := le_trans (le_max_right _ _) hT
  have hS_nn : 0 ≤ dirichletPolyDiag X a := dirichletPolyDiag_nonneg X a
  have hmain := (abs_le.mp (hBFM hRH X T a hX hTrvm)).2
  rw [bfm_homogeneous_shift_eq_zero a hhom, mul_zero, sub_zero] at hmain
  have hLT1 : 1 ≤ L_T T := one_le_L_T (by linarith)
  have hTpos : 0 < T := by linarith
  have hell : Zeta23.ell1 T ≤ 2 * L_T T := by
    unfold Zeta23.ell1 Zeta23.l L_T at *
    linarith [Real.log_two_lt_d9]
  have hterm1 : T / (2 * Real.pi) * Zeta23.ell1 T ≤ T * L_T T := by
    have h1 : T / (2 * Real.pi) * Zeta23.ell1 T ≤ T / (2 * Real.pi) * (2 * L_T T) :=
      mul_le_mul_of_nonneg_left hell (by positivity)
    have h2 : T / (2 * Real.pi) * (2 * L_T T) = (1 / Real.pi) * (T * L_T T) := by
      field_simp [Real.pi_pos.ne']
    have h3 : 1 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    nlinarith [mul_nonneg hTpos.le (show 0 ≤ L_T T by linarith)]
  have hterm3 : C_rvm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a ≤
      C_rvm * T * L_T T * dirichletPolyDiag X a := by
    have h1 : (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T * L_T T := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hCrvm.le
    calc C_rvm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a
        = (C_rvm * ((X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2)) * dirichletPolyDiag X a := by ring
      _ ≤ (C_rvm * (T * L_T T)) * dirichletPolyDiag X a := mul_le_mul_of_nonneg_right h2 hS_nn
      _ = C_rvm * T * L_T T * dirichletPolyDiag X a := by ring
  have hterm1S := mul_le_mul_of_nonneg_right hterm1 hS_nn
  have hTL_nn : 0 ≤ T * L_T T * dirichletPolyDiag X a := by positivity
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: downward-anchored grid hits `β_K` exactly at `i = K`. -/
example : genBeta (1 / 100 : ℝ) 2 5 5 = 1 / 100 :=
  genBeta_last (1 / 100) 2 5

end MultiscaleBulk.OptLambda
