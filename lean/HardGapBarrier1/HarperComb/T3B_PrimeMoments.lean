/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart5

/-!
# Track 3B — Holomorphic Prime Moments & Soundararajan `S(0)` Homogeneous Tail (`T3B_PrimeMoments`)

Headline module for Track 3B prime-moment & large-deviation infrastructure (transitively re-exporting
`T3B_PrimeMomentsPart1A`–`Part5`):
1. Soundararajan `S(0)` parameters: `s0V0`, `s0VMax`, `s0Cutoff`, `s0Power`, `s0PrimeBlock`,
   `s0SqTailBlock`.
2. Pointwise ceiling `s0_pointwise_G_le_VMax` via `abs_ccPrimeSum_le` at `x = (log T₀)²`.
3. Homogeneous pointwise majorant `s0_large_pointwise` (purely `blockHomCoeff` + `sqHomCoeff`,
   length `≤ T₀^{1/20}`, zero prime shift!).
4. Super-logarithmic exponential decay bounds `s0_small_decay_le` and `s0_large_decay_le` (including
   the `log T₀` factor so `M`-independent `(L_{T₀} / M) Φ_K ≤ L_{T₀}` closes `S(0)` in `T3B_PeriodicComb`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-! ## 1. Soundararajan `S(0)` Parameters & Cutoff Bounds -/

/-- Lower threshold `V₀(k, T₀) = (log log T₀)² / (200 (k + 1))` separating small-`G` and
Soundararajan large-deviation slices on `S(0)`. -/
def s0V0 (k T₀ : ℝ) : ℝ :=
  (Real.log (Real.log T₀)) ^ 2 / (200 * (k + 1))

/-- Pointwise Littlewood ceiling `V_max(C_sl, T₀) = (C_sl + 50) * log T₀ / log log T₀`. -/
def s0VMax (C_sl T₀ : ℝ) : ℝ :=
  (C_sl + 50) * Real.log T₀ / Real.log (Real.log T₀)

/-- Soundararajan dyadic cutoff `x_V = T₀^{4 C_sl / V}`. -/
def s0Cutoff (C_sl T₀ : ℝ) (V : ℕ) : ℝ :=
  T₀ ^ (4 * C_sl / (V : ℝ))

/-- Homogeneous moment degree `r_V = ⌊V / (80 C_sl)⌋`. -/
def s0Power (C_sl : ℝ) (V : ℕ) : ℕ :=
  Nat.floor ((V : ℝ) / (80 * C_sl))

/-- Prime set `p ≤ x_V` for the Soundararajan `V`-slice. -/
def s0PrimeBlock (C_sl T₀ : ℝ) (V : ℕ) : Finset ℕ :=
  (Finset.Icc 2 ⌊s0Cutoff C_sl T₀ V⌋₊).filter Nat.Prime

/-- Tail prime-square set `V² < p ≤ √x_V` for the Soundararajan `V`-slice. -/
def s0SqTailBlock (C_sl T₀ : ℝ) (V : ℕ) : Finset ℕ :=
  (Finset.Ioc (V ^ 2) ⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊).filter Nat.Prime

lemma s0PrimeBlock_prime (C_sl T₀ : ℝ) (V : ℕ) : ∀ p ∈ s0PrimeBlock C_sl T₀ V, Nat.Prime p :=
  fun _ hp => (Finset.mem_filter.mp hp).2

lemma s0SqTailBlock_prime (C_sl T₀ : ℝ) (V : ℕ) : ∀ p ∈ s0SqTailBlock C_sl T₀ V, Nat.Prime p :=
  fun _ hp => (Finset.mem_filter.mp hp).2

lemma s0Len_le {C_sl T₀ : ℝ} (hCsl : 0 < C_sl) (hT : Real.exp (Real.exp 1) < T₀) {V : ℕ} (hV : 1 ≤ V) :
    ((⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V : ℕ) : ℝ) ≤ T₀ ^ (1 / 20 : ℝ) := by
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT_gt1 : 1 < T₀ := lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  rw [Nat.cast_pow]
  calc (⌊s0Cutoff C_sl T₀ V⌋₊ : ℝ) ^ s0Power C_sl V
      ≤ (s0Cutoff C_sl T₀ V) ^ s0Power C_sl V :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hT_pos.le _)) _
    _ = T₀ ^ ((4 * C_sl / (V : ℝ)) * (s0Power C_sl V : ℝ)) := by
        unfold s0Cutoff; rw [Real.rpow_mul hT_pos.le, Real.rpow_natCast]
    _ ≤ T₀ ^ (1 / 20 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le hT_gt1.le ?_
        have hr : (s0Power C_sl V : ℝ) ≤ (V : ℝ) / (80 * C_sl) := Nat.floor_le (by positivity)
        have h1 : (4 * C_sl / (V : ℝ)) * (s0Power C_sl V : ℝ) ≤ (4 * C_sl / (V : ℝ)) * ((V : ℝ) / (80 * C_sl)) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
        have h2 : (4 * C_sl / (V : ℝ)) * ((V : ℝ) / (80 * C_sl)) = 1 / 20 := by
          field_simp [hV_pos.ne', hCsl.ne']; ring
        linarith

/-- Pointwise ceiling `G ≤ exp(2 k * s0VMax C_sl T₀)` directly from the BFH majorant at `x = (log T₀)²`
and `abs_ccPrimeSum_le`. -/
theorem s0_pointwise_G_le_VMax {k C_sl C_maj T₀ α t G : ℝ}
    (hk : 0 < k) (hCsl : 0 ≤ C_sl) (hT : Real.exp (Real.exp 2) ≤ T₀)
    (hCmaj : C_maj ≤ Real.log T₀ / Real.log (Real.log T₀))
    (hα0 : 0 ≤ α)
    (hG : G ≤ Real.exp (2 * k * (-ccPrimeSum ((Real.log T₀) ^ 2)
      (α * Real.log ((Real.log T₀) ^ 2) + lambda_unit) t +
      C_sl * (Real.log T₀ / Real.log ((Real.log T₀) ^ 2)) + C_maj))) :
    G ≤ Real.exp (2 * k * s0VMax C_sl T₀) := by
  have hlogT_ge : Real.exp 2 ≤ Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hT
  have hll_ge2 : 2 ≤ Real.log (Real.log T₀) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlogT_ge
  have hlogT_ge2 : 2 ≤ Real.log T₀ := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hx2 : 2 ≤ (Real.log T₀) ^ 2 := by nlinarith
  have hlogx : Real.log ((Real.log T₀) ^ 2) = 2 * Real.log (Real.log T₀) := by
    rw [Real.log_pow]; push_cast; ring
  have hlam : lambda_unit ≤ α * Real.log ((Real.log T₀) ^ 2) + lambda_unit := by
    rw [hlogx]; nlinarith
  have hcc : -ccPrimeSum ((Real.log T₀) ^ 2) (α * Real.log ((Real.log T₀) ^ 2) + lambda_unit) t ≤
      23 * Real.log T₀ / Real.log (Real.log T₀) := by
    have hab := (abs_le.mp (abs_ccPrimeSum_le hx2 hlam t)).1
    rw [Real.sqrt_sq (by linarith)] at hab
    have hrew : 46 * Real.log T₀ / Real.log ((Real.log T₀) ^ 2) = 23 * Real.log T₀ / Real.log (Real.log T₀) := by
      rw [hlogx]; ring
    linarith
  refine hG.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  unfold s0VMax
  have hdiv : C_sl * (Real.log T₀ / Real.log ((Real.log T₀) ^ 2)) =
      (C_sl / 2) * (Real.log T₀ / Real.log (Real.log T₀)) := by rw [hlogx]; ring
  have hpos : 0 ≤ Real.log T₀ / Real.log (Real.log T₀) := by positivity
  have hrew1 : (C_sl + 50) * Real.log T₀ / Real.log (Real.log T₀) =
      C_sl * (Real.log T₀ / Real.log (Real.log T₀)) + 50 * (Real.log T₀ / Real.log (Real.log T₀)) := by ring
  have hrew2 : 23 * Real.log T₀ / Real.log (Real.log T₀) = 23 * (Real.log T₀ / Real.log (Real.log T₀)) := by ring
  rw [hdiv, hrew1]
  have h1 : (C_sl / 2) * (Real.log T₀ / Real.log (Real.log T₀)) ≤ C_sl * (Real.log T₀ / Real.log (Real.log T₀)) := by
    nlinarith
  linarith

/-- Smooth length bound: if every prime in `P` is `≤ B` (`1 ≤ B`), `isSmoothOn P n`, and `Ω(n) ≤ m`,
then `n ≤ B ^ m`. -/
lemma smooth_len_le_pow {P : Finset ℕ} {B m n : ℕ}
    (hB : ∀ p ∈ P, p ≤ B) (hB1 : 1 ≤ B) (hsm : isSmoothOn P n) (hlen : n.primeFactorsList.length ≤ m) :
    n ≤ B ^ m := by
  have hn0 : n ≠ 0 := by have := hsm.1; omega
  have hle_list : ∀ l : List ℕ, (∀ p ∈ l, p ≤ B) → l.prod ≤ B ^ l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hall; simp only [List.prod_cons, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (hall a List.mem_cons_self) (ih fun b hb => hall b (List.mem_cons_of_mem a hb))
  calc n = n.primeFactorsList.prod := (Nat.prod_primeFactorsList hn0).symm
    _ ≤ B ^ n.primeFactorsList.length := hle_list _ fun p hp => by
        have hmem := (Nat.mem_primeFactorsList hn0).mp hp
        exact hB p (hsm.2 p (Nat.mem_primeFactors.mpr ⟨hmem.1, hmem.2, hn0⟩))
    _ ≤ B ^ m := Nat.pow_le_pow_right hB1 hlen

/-! ## 2. Soundararajan `S(0)` Pointwise Homogeneous Majorant -/

/-- Pointwise homogeneous majorant on the `V`-slice `exp(2 k V) ≤ G ≤ exp(2 k (V + 1))`. -/
theorem s0_large_pointwise {k C_sl C_maj T₀ α t G : ℝ} {V : ℕ}
    (hk : 0 < k) (hCsl : 1 ≤ C_sl) (hT : Real.exp (Real.exp 1) < T₀)
    (hV_ge : max 1000 (4 * (6 + C_maj)) ≤ (V : ℝ))
    (hV_lo : 160 * C_sl ≤ (V : ℝ))
    (hx_ge2 : 2 ≤ s0Cutoff C_sl T₀ V) (_hx_leT : s0Cutoff C_sl T₀ V ≤ T₀)
    (hα0 : 0 ≤ α)
    (hG_lo : Real.exp (2 * k * (V : ℝ)) ≤ G) (hG_hi : G ≤ Real.exp (2 * k * ((V : ℝ) + 1)))
    (hBFH : G ≤ Real.exp (2 * k * (-ccPrimeSum (s0Cutoff C_sl T₀ V)
      (α * Real.log (s0Cutoff C_sl T₀ V) + lambda_unit) t +
      C_sl * (Real.log T₀ / Real.log (s0Cutoff C_sl T₀ V)) + C_maj))) :
    G ≤ Real.exp (2 * k * ((V : ℝ) + 1)) *
      (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeCoeff (s0Cutoff C_sl T₀ V) α))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
       ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (ccPrimeSqCoeff (s0Cutoff C_sl T₀ V) α))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V)) := by
  set x := s0Cutoff C_sl T₀ V
  set r := s0Power C_sl V
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hV_pos : (0 : ℝ) < (V : ℝ) := by linarith [le_max_left 1000 (4 * (6 + C_maj))]
  have hV1000 : (1000 : ℝ) ≤ (V : ℝ) := le_trans (le_max_left _ _) hV_ge
  have hV_cmaj : 4 * (6 + C_maj) ≤ (V : ℝ) := le_trans (le_max_right _ _) hV_ge
  have hCsl_ne : C_sl ≠ 0 := by linarith
  have hlogx : Real.log x = 4 * C_sl * Real.log T₀ / (V : ℝ) := by
    dsimp only [x, s0Cutoff]; rw [Real.log_rpow hT_pos]; ring
  have hslope : C_sl * (Real.log T₀ / Real.log x) = (V : ℝ) / 4 := by
    rw [hlogx]
    have hlogT_ne : Real.log T₀ ≠ 0 := (Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT)).ne'
    field_simp [hCsl_ne, hlogT_ne, hV_pos.ne']
  -- Extract `(V : ℝ) / 2 ≤ (ccPrimePoly x ... s).re + (ccPrimeSqPoly x ... s).re`
  have hlog_in : (V : ℝ) ≤ -ccPrimeSum x (α * Real.log x + lambda_unit) t + (V : ℝ) / 4 + C_maj := by
    have hle := Real.exp_le_exp.mp (hG_lo.trans hBFH)
    rw [hslope] at hle
    have h1 := le_of_mul_le_mul_left hle (by positivity : (0 : ℝ) < 2 * k)
    linarith
  have hlam_ge : lambda_unit ≤ α * Real.log x + lambda_unit := by
    linarith [mul_nonneg hα0 (Real.log_pos (by linarith : 1 < x)).le]
  have hneg := neg_ccPrimeSum_le hx_ge2 hlam_ge t
  have hsum_ge : (V : ℝ) / 2 ≤ (ccPrimePoly x (α * Real.log x + lambda_unit) s).re +
      (ccPrimeSqPoly x (α * Real.log x + lambda_unit) s).re := by linarith
  -- Split `ccPrimeSqPoly` at `V^2`: small part `p ≤ V^2` has norm `≤ V / 8`
  have hsq_split : ccPrimeSqPoly x (α * Real.log x + lambda_unit) s =
      (∑ p ∈ (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
        ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) +
      (∑ p ∈ s0SqTailBlock C_sl T₀ V, ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) := by
    unfold ccPrimeSqPoly ccPrimeSqCoeff s0SqTailBlock
    have hdisj : Disjoint ((Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime)
        ((Finset.Ioc (V ^ 2) ⌊Real.sqrt x⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : p ≤ V ^ 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2.trans (min_le_left _ _)
      have h2 : V ^ 2 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, le_min_iff]
    constructor
    · intro ⟨⟨h2, hle⟩, hp⟩
      by_cases h : p ≤ V ^ 2
      · exact Or.inl ⟨⟨h2, h, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
    · rintro (⟨⟨h2, _, hle⟩, hp⟩ | ⟨⟨_, hle⟩, hp⟩)
      · exact ⟨⟨h2, hle⟩, hp⟩
      · exact ⟨⟨hp.two_le, hle⟩, hp⟩
  have hsq_small_re : (∑ p ∈ (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
      ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)).re ≤ (V : ℝ) / 8 := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hterm : ∀ p ∈ (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
        ‖ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hc := norm_ccPrimeSqCoeff_le hx_ge2 hα0 hp_pr.two_le (hle.trans (min_le_right _ _))
      have hpow_norm : ‖((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ = (1 : ℝ) / (p : ℝ) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp_pr.pos 2
        rw [show ((p ^ 2 : ℕ) : ℂ) = (((p ^ 2 : ℕ) : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]
        simp only [s, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero]
        rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hp_pos.le, one_div]
      rw [norm_mul, hpow_norm]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hsub : (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime ⊆
        (Finset.Icc 2 ⌊((V : ℝ) ^ 2)⌋₊).filter Nat.Prime := fun p hp => by
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_Icc.mp h1.1
      have hfl : ⌊((V : ℝ) ^ 2)⌋₊ = V ^ 2 := by
        rw [show ((V : ℝ) ^ 2) = ((V ^ 2 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.1, by rw [hfl]; exact h2.2.trans (min_le_left _ _)⟩, h1.2⟩
    have hsum1 : ∑ p ∈ (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
        ‖ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤
        (1 / 2 : ℝ) * (Real.log (Real.log ((V : ℝ) ^ 2)) + 64) := by
      calc _ ≤ ∑ p ∈ (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime, (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 2 ⌊((V : ℝ) ^ 2)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (Real.log (Real.log ((V : ℝ) ^ 2)) + 64) :=
            mul_le_mul_of_nonneg_left (sum_inv_prime_le (by nlinarith)) (by norm_num)
    have hll_V : Real.log (Real.log ((V : ℝ) ^ 2)) ≤ 2 * Real.log (V : ℝ) := by
      have h1 : Real.log ((V : ℝ) ^ 2) = 2 * Real.log (V : ℝ) := by rw [Real.log_pow]; push_cast; ring
      rw [h1]
      have hpos : 0 < 2 * Real.log (V : ℝ) := mul_pos two_pos (Real.log_pos (by linarith))
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hlogV_le : Real.log (V : ℝ) ≤ (V : ℝ) / 16 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (V : ℝ) / 16 by positivity)
      rw [Real.log_div hV_pos.ne' (by norm_num)] at h
      have hl16 : Real.log 16 ≤ 4 := by
        have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
        linarith
      -- Wait: `log V ≤ V/16 + log 16 - 1 ≤ V/16 + 3`, use `V/32 + 4` instead!
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (V : ℝ) / 32 by positivity)
      rw [Real.log_div hV_pos.ne' (by norm_num)] at h2
      have hl32 : Real.log 32 ≤ 5 := by
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have : Real.log 32 = 5 * Real.log 2 := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
        linarith
      linarith
    linarith
  -- Now either `‖P‖ ≥ V / 4` or `‖Q_tail‖ ≥ V / 8`!
  set P_val : ℂ := ccPrimePoly x (α * Real.log x + lambda_unit) s
  set Q_val : ℂ := ∑ p ∈ s0SqTailBlock C_sl T₀ V, ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)
  have hQ_re : (ccPrimeSqPoly x (α * Real.log x + lambda_unit) s).re ≤ (V : ℝ) / 8 + Q_val.re := by
    rw [hsq_split, Complex.add_re]; linarith
  have hor : (V : ℝ) / 4 ≤ ‖P_val‖ ∨ (V : ℝ) / 8 ≤ ‖Q_val‖ := by
    by_contra hnot; push Not at hnot
    have h1 : P_val.re < (V : ℝ) / 4 := lt_of_le_of_lt (Complex.re_le_norm _) hnot.1
    have h2 : Q_val.re < (V : ℝ) / 8 := lt_of_le_of_lt (Complex.re_le_norm _) hnot.2
    linarith
  -- Express `P_val^r` and `Q_val^r` via `dirichletPolyAt`
  have hx_fl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hP_eval : dirichletPolyAt (⌊x⌋₊ ^ r) (blockHomCoeff (s0PrimeBlock C_sl T₀ V) r (ccPrimeCoeff x α)) s = P_val ^ r := by
    refine (dirichletPolyAt_blockHom_eq (s0PrimeBlock_prime C_sl T₀ V) r (⌊x⌋₊ ^ r) (ccPrimeCoeff x α) s ?_).trans rfl
    intro n hsm hlen
    exact smooth_len_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) hx_fl1 hsm hlen
  have hQ_eval : dirichletPolyAt (⌊x⌋₊ ^ r) (sqHomCoeff (s0SqTailBlock C_sl T₀ V) r (ccPrimeSqCoeff x α)) s = Q_val ^ r := by
    refine (dirichletPolyAt_sqHom_eq (s0SqTailBlock_prime C_sl T₀ V) r (⌊x⌋₊ ^ r) (ccPrimeSqCoeff x α) s ?_).trans rfl
    intro q hsm hlen
    have hsq_le : ⌊Real.sqrt x⌋₊ ^ 2 ≤ ⌊x⌋₊ := by
      refine Nat.le_floor ?_; push_cast
      calc (⌊Real.sqrt x⌋₊ : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2
        _ = x := Real.sq_sqrt (by linarith)
    have hsqrt_fl1 : 1 ≤ ⌊Real.sqrt x⌋₊ := by
      have h1 : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
      exact Nat.le_floor (by simpa using h1)
    have hq_le : q ≤ ⌊Real.sqrt x⌋₊ ^ r :=
      smooth_len_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) hsqrt_fl1 hsm hlen
    calc q ^ 2 ≤ (⌊Real.sqrt x⌋₊ ^ r) ^ 2 := Nat.pow_le_pow_left hq_le 2
      _ = (⌊Real.sqrt x⌋₊ ^ 2) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ ⌊x⌋₊ ^ r := Nat.pow_le_pow_left hsq_le r
  rw [hP_eval, hQ_eval, norm_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm r 2]
  have hge1 : 1 ≤ ‖P_val‖ ^ (2 * r) / ((V : ℝ) / 4) ^ (2 * r) + ‖Q_val‖ ^ (2 * r) / ((V : ℝ) / 8) ^ (2 * r) := by
    rcases hor with hP | hQ
    · have h1 : 1 ≤ ‖P_val‖ ^ (2 * r) / ((V : ℝ) / 4) ^ (2 * r) :=
        (one_le_div (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hP _)
      have h2 : 0 ≤ ‖Q_val‖ ^ (2 * r) / ((V : ℝ) / 8) ^ (2 * r) := by positivity
      linarith
    · have h1 : 0 ≤ ‖P_val‖ ^ (2 * r) / ((V : ℝ) / 4) ^ (2 * r) := by positivity
      have h2 : 1 ≤ ‖Q_val‖ ^ (2 * r) / ((V : ℝ) / 8) ^ (2 * r) :=
        (one_le_div (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hQ _)
      linarith
  calc G ≤ Real.exp (2 * k * ((V : ℝ) + 1)) * 1 := by rw [mul_one]; exact hG_hi
    _ ≤ _ := mul_le_mul_of_nonneg_left hge1 (Real.exp_pos _).le

/-! ## 3. Soundararajan `S(0)` Exponential Tail Decay Bounds -/

/-- Small-`G` region of `S(0)` decay (including the `log T₀` factor for the periodic comb!):
`log T₀ * exp(2 k V₀) * I * ((m₀ * 2 log₂ T₀) / A₀²)^{m₀} ≤ 1`. -/
theorem s0_small_decay_le {k C_sl T₀ : ℝ} (hk : 0 < k) (hT : Real.exp (Real.exp 1) < T₀)
    (hll_big : 1000 * (k + 1) ≤ Real.log (Real.log T₀))
    (h1 : 1 ≤ harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2) :
    Real.log T₀ * Real.exp (2 * k * s0V0 k T₀) * (harperI (harperBetaMax k C_sl) T₀ : ℝ) *
      (((harperM T₀ 0 : ℝ) * (2 * Real.log (Real.log T₀))) / (harperA T₀ 0) ^ 2) ^ (harperM T₀ 0) ≤ 1 := by
  have hll_pos : 0 < Real.log (Real.log T₀) := by linarith
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT)
  have hβ0 : harperBeta T₀ 0 = 1 / (Real.log (Real.log T₀)) ^ 2 := by unfold harperBeta; simp
  have hA0_sq : (harperA T₀ 0) ^ 2 = (Real.log (Real.log T₀)) ^ 3 := by
    unfold harperA
    rw [hβ0, one_div, Real.inv_rpow (sq_nonneg _), Real.rpow_neg (sq_nonneg _), inv_inv,
      ← Real.rpow_natCast (Real.log (Real.log T₀)) 2, ← Real.rpow_mul hll_pos.le,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hll_pos.le]
    norm_num
  have h40_eq : 1 / (40 * (1 / (Real.log (Real.log T₀)) ^ 2)) = (Real.log (Real.log T₀)) ^ 2 / 40 := by
    field_simp [hll_pos.ne']
  have hm0_le : (harperM T₀ 0 : ℝ) ≤ (Real.log (Real.log T₀)) ^ 2 / 40 := by
    unfold harperM; rw [hβ0, h40_eq]; exact Nat.floor_le (by positivity)
  have hm0_ge : (Real.log (Real.log T₀)) ^ 2 / 80 ≤ (harperM T₀ 0 : ℝ) := by
    unfold harperM; rw [hβ0, h40_eq]
    have hlt := Nat.lt_floor_add_one ((Real.log (Real.log T₀)) ^ 2 / 40)
    have hbig : (80 : ℝ) ≤ (Real.log (Real.log T₀)) ^ 2 := by nlinarith
    linarith
  have hbase_le : ((harperM T₀ 0 : ℝ) * (2 * Real.log (Real.log T₀))) / (harperA T₀ 0) ^ 2 ≤ Real.exp (-2) := by
    rw [hA0_sq]
    have hnum : (harperM T₀ 0 : ℝ) * (2 * Real.log (Real.log T₀)) ≤ (Real.log (Real.log T₀)) ^ 3 / 20 := by
      calc (harperM T₀ 0 : ℝ) * (2 * Real.log (Real.log T₀))
          ≤ ((Real.log (Real.log T₀)) ^ 2 / 40) * (2 * Real.log (Real.log T₀)) :=
            mul_le_mul_of_nonneg_right hm0_le (by positivity)
        _ = (Real.log (Real.log T₀)) ^ 3 / 20 := by ring
    have h120 : ((Real.log (Real.log T₀)) ^ 3 / 20) / (Real.log (Real.log T₀)) ^ 3 = 1 / 20 := by
      have hne : (Real.log (Real.log T₀)) ^ 3 ≠ 0 := by positivity
      field_simp [hne]
    have he2 : (1 / 20 : ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 2)]
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
        _ ≤ 20 := by norm_num
    calc _ ≤ ((Real.log (Real.log T₀)) ^ 3 / 20) / (Real.log (Real.log T₀)) ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / 20 := h120
      _ ≤ Real.exp (-2) := he2
  -- Bound `harperI ≤ exp (ll)` (in fact `≤ 2 * ll`!)
  have hI_le : (harperI (harperBetaMax k C_sl) T₀ : ℝ) ≤ Real.exp (Real.log (Real.log T₀)) := by
    unfold harperI
    have hbm_le1 : harperBetaMax k C_sl ≤ 1 := by linarith [harperBetaMax_le_small (C_sl := C_sl) hk]
    have hu_le : Real.log (harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2) / Real.log 20 ≤
        Real.log (Real.log T₀) := by
      have hl20 : 1 ≤ Real.log 20 := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      have hnum : Real.log (harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2) ≤
          2 * Real.log (Real.log (Real.log T₀)) := by
        have hle : harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2 ≤ (Real.log (Real.log T₀)) ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) hbm_le1
        have hpos : 0 < harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2 :=
          mul_pos (harperBetaMax_pos hk) (sq_pos_of_pos hll_pos)
        calc _ ≤ Real.log ((Real.log (Real.log T₀)) ^ 2) := Real.log_le_log hpos hle
          _ = 2 * Real.log (Real.log (Real.log T₀)) := by rw [Real.log_pow]; push_cast; ring
      have hll_le : Real.log (Real.log (Real.log T₀)) ≤ Real.log (Real.log T₀) / 4 := by
        have h := Real.log_le_sub_one_of_pos (show 0 < Real.log (Real.log T₀) / 8 by positivity)
        rw [Real.log_div hll_pos.ne' (by norm_num)] at h
        have hl8 : Real.log 8 ≤ 3 := by
          have : Real.log 8 = 3 * Real.log 2 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
          linarith [Real.log_two_lt_d9]
        linarith
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    have hfl : (Nat.floor (Real.log (harperBetaMax k C_sl * (Real.log (Real.log T₀)) ^ 2) / Real.log 20) : ℝ) ≤
        Real.log (Real.log T₀) :=
      (Nat.floor_le (div_nonneg (Real.log_nonneg h1) (Real.log_pos (by norm_num)).le)).trans hu_le
    push_cast
    linarith [Real.add_one_le_exp (Real.log (Real.log T₀))]
  have hlogT_eq : Real.log T₀ = Real.exp (Real.log (Real.log T₀)) := (Real.exp_log hlogT_pos).symm
  have h2kV0 : 2 * k * s0V0 k T₀ ≤ (Real.log (Real.log T₀)) ^ 2 / 100 := by
    unfold s0V0
    have hfrac : 2 * k / (200 * (k + 1)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc 2 * k * ((Real.log (Real.log T₀)) ^ 2 / (200 * (k + 1)))
        = (2 * k / (200 * (k + 1))) * (Real.log (Real.log T₀)) ^ 2 := by ring
      _ ≤ (1 / 100) * (Real.log (Real.log T₀)) ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
      _ = (Real.log (Real.log T₀)) ^ 2 / 100 := by ring
  have hstep_m : Real.log T₀ * Real.exp (2 * k * s0V0 k T₀) * (harperI (harperBetaMax k C_sl) T₀ : ℝ) ≤
      Real.exp (Real.log (Real.log T₀)) * Real.exp ((Real.log (Real.log T₀)) ^ 2 / 100) *
        Real.exp (Real.log (Real.log T₀)) := by
    have h1' : Real.log T₀ * Real.exp (2 * k * s0V0 k T₀) ≤
        Real.exp (Real.log (Real.log T₀)) * Real.exp ((Real.log (Real.log T₀)) ^ 2 / 100) := by
      calc Real.log T₀ * Real.exp (2 * k * s0V0 k T₀)
          = Real.exp (Real.log (Real.log T₀)) * Real.exp (2 * k * s0V0 k T₀) := by rw [← hlogT_eq]
        _ ≤ Real.exp (Real.log (Real.log T₀)) * Real.exp ((Real.log (Real.log T₀)) ^ 2 / 100) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2kV0) (Real.exp_pos _).le
    exact mul_le_mul h1' hI_le (Nat.cast_nonneg _) (by positivity)
  calc Real.log T₀ * Real.exp (2 * k * s0V0 k T₀) * (harperI (harperBetaMax k C_sl) T₀ : ℝ) *
        (((harperM T₀ 0 : ℝ) * (2 * Real.log (Real.log T₀))) / (harperA T₀ 0) ^ 2) ^ (harperM T₀ 0)
      ≤ (Real.exp (Real.log (Real.log T₀)) * Real.exp ((Real.log (Real.log T₀)) ^ 2 / 100) *
        Real.exp (Real.log (Real.log T₀))) * (Real.exp (-2)) ^ (harperM T₀ 0) :=
        mul_le_mul hstep_m (pow_le_pow_left₀ (by positivity) hbase_le _) (by positivity) (by positivity)
    _ = Real.exp (2 * Real.log (Real.log T₀) + (Real.log (Real.log T₀)) ^ 2 / 100 - 2 * (harperM T₀ 0 : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.mpr
        nlinarith [hll_big, hm0_ge]
    _ = 1 := Real.exp_zero

/-- Large-`G` region of `S(0)` decay per integer slice `V` (including `log T₀` factor for comb):
`log T₀ * exp(2 k (V + 1)) * (((r_V * 2 log₂ T₀) / (V/4)²)^{r_V} + ((r_V / V²) / (V/8)²)^{r_V}) ≤ 2 exp(-V)`. -/
theorem s0_large_decay_le {k C_sl T₀ : ℝ} {V : ℕ}
    (hk : 0 < k) (hCsl : 1 ≤ C_sl) (hT : Real.exp (Real.exp 1) < T₀)
    (hll_big : 200 * (k + 1) * Real.exp (320 * C_sl * (2 * k + 10)) ≤ Real.log (Real.log T₀))
    (hV_ge : s0V0 k T₀ / 2 ≤ (V : ℝ)) (hV_160 : 160 * C_sl ≤ (V : ℝ)) :
    Real.log T₀ * Real.exp (2 * k * ((V : ℝ) + 1)) *
      ((((s0Power C_sl V : ℝ) * (2 * Real.log (Real.log T₀))) / ((V : ℝ) / 4) ^ 2) ^ (s0Power C_sl V) +
       (((s0Power C_sl V : ℝ) * (1 / (V : ℝ) ^ 2)) / ((V : ℝ) / 8) ^ 2) ^ (s0Power C_sl V)) ≤
      2 * Real.exp (-(V : ℝ)) := by
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT)
  have hll_ge1 : 1 ≤ Real.log (Real.log T₀) := by
    have : 1 < Real.log (Real.log T₀) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by
        rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT)
    linarith
  have hV_pos : (0 : ℝ) < (V : ℝ) := by linarith
  have hr_le : (s0Power C_sl V : ℝ) ≤ (V : ℝ) / (80 * C_sl) := Nat.floor_le (by positivity)
  have hr_ge : (V : ℝ) / (160 * C_sl) ≤ (s0Power C_sl V : ℝ) := by
    unfold s0Power
    have hlt := Nat.lt_floor_add_one ((V : ℝ) / (80 * C_sl))
    have hge2 : (2 : ℝ) ≤ (V : ℝ) / (80 * C_sl) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hhalf : (V : ℝ) / (160 * C_sl) = (1 / 2) * ((V : ℝ) / (80 * C_sl)) := by ring
    linarith
  set E : ℝ := 320 * C_sl * (2 * k + 10)
  have hE_pos : 0 < E := by positivity
  have hCsl_ne : C_sl ≠ 0 := by linarith
  have hV_ll : (Real.log (Real.log T₀)) ^ 2 / (400 * (k + 1)) ≤ (V : ℝ) := by
    have hrew : s0V0 k T₀ / 2 = (Real.log (Real.log T₀)) ^ 2 / (400 * (k + 1)) := by
      unfold s0V0; have hk1 : k + 1 ≠ 0 := by positivity
      field_simp [hk1]; ring
    linarith
  have hll_2V : Real.log (Real.log T₀) / (2 * (V : ℝ)) ≤ Real.exp (-E) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos E), one_mul]
    have h200 : 200 * (k + 1) ≠ 0 := by positivity
    calc Real.log (Real.log T₀) * Real.exp E
        = (200 * (k + 1) * Real.exp E) * (Real.log (Real.log T₀) / (200 * (k + 1))) := by
          field_simp [h200]
      _ ≤ Real.log (Real.log T₀) * (Real.log (Real.log T₀) / (200 * (k + 1))) :=
          mul_le_mul_of_nonneg_right hll_big (by positivity)
      _ = 2 * ((Real.log (Real.log T₀)) ^ 2 / (400 * (k + 1))) := by field_simp [h200]; ring
      _ ≤ 2 * (V : ℝ) := by linarith
  -- Both bases are `≤ exp (-E)`!
  have hbase1 : ((s0Power C_sl V : ℝ) * (2 * Real.log (Real.log T₀))) / ((V : ℝ) / 4) ^ 2 ≤ Real.exp (-E) := by
    have hstep1 : ((s0Power C_sl V : ℝ) * (2 * Real.log (Real.log T₀))) / ((V : ℝ) / 4) ^ 2 ≤
        Real.log (Real.log T₀) / (2 * (V : ℝ)) := by
      have hnum : (s0Power C_sl V : ℝ) * (2 * Real.log (Real.log T₀)) ≤ ((V : ℝ) / (80 * C_sl)) * (2 * Real.log (Real.log T₀)) :=
        mul_le_mul_of_nonneg_right hr_le (by positivity)
      calc _ ≤ (((V : ℝ) / (80 * C_sl)) * (2 * Real.log (Real.log T₀))) / ((V : ℝ) / 4) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (2 / (5 * C_sl)) * (Real.log (Real.log T₀) / (V : ℝ)) := by
            field_simp [hCsl_ne, hV_pos.ne']; ring
        _ ≤ (1 / 2) * (Real.log (Real.log T₀) / (V : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        _ = Real.log (Real.log T₀) / (2 * (V : ℝ)) := by ring
    exact hstep1.trans hll_2V
  have hbase2 : ((s0Power C_sl V : ℝ) * (1 / (V : ℝ) ^ 2)) / ((V : ℝ) / 8) ^ 2 ≤ Real.exp (-E) := by
    have hstep : ((s0Power C_sl V : ℝ) * (1 / (V : ℝ) ^ 2)) / ((V : ℝ) / 8) ^ 2 ≤
        Real.log (Real.log T₀) / (2 * (V : ℝ)) := by
      have hnum : (s0Power C_sl V : ℝ) * (1 / (V : ℝ) ^ 2) ≤ ((V : ℝ) / (80 * C_sl)) * (1 / (V : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hr_le (by positivity)
      calc _ ≤ (((V : ℝ) / (80 * C_sl)) * (1 / (V : ℝ) ^ 2)) / ((V : ℝ) / 8) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (4 / (5 * C_sl)) * (1 / (V : ℝ) ^ 3) := by field_simp [hCsl_ne, hV_pos.ne']; ring
        _ ≤ 1 / (2 * (V : ℝ)) := by
            have h1 : 4 / (5 * C_sl) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            have h2 : 1 / (V : ℝ) ^ 3 ≤ 1 / (2 * (V : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) (by nlinarith)
            calc (4 / (5 * C_sl)) * (1 / (V : ℝ) ^ 3) ≤ 1 * (1 / (2 * (V : ℝ))) :=
                  mul_le_mul h1 h2 (by positivity) zero_le_one
              _ = 1 / (2 * (V : ℝ)) := one_mul _
        _ ≤ Real.log (Real.log T₀) / (2 * (V : ℝ)) := div_le_div_of_nonneg_right hll_ge1 (by positivity)
    exact hstep.trans hll_2V
  have hpow : ∀ b : ℝ, 0 ≤ b → b ≤ Real.exp (-E) → b ^ (s0Power C_sl V) ≤ Real.exp (-((2 * k + 10) * (V : ℝ))) := by
    intro b hb0 hble
    calc b ^ (s0Power C_sl V) ≤ (Real.exp (-E)) ^ (s0Power C_sl V) := pow_le_pow_left₀ hb0 hble _
      _ = Real.exp (-((s0Power C_sl V : ℝ) * E)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((2 * k + 10) * (V : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have h1 : ((V : ℝ) / (160 * C_sl)) * E ≤ (s0Power C_sl V : ℝ) * E :=
            mul_le_mul_of_nonneg_right hr_ge hE_pos.le
          have h2 : ((V : ℝ) / (160 * C_sl)) * E = 2 * (2 * k + 10) * (V : ℝ) := by
            dsimp only [E]; field_simp [hCsl_ne]; ring
          nlinarith
  have hsum_p := add_le_add (hpow _ (by positivity) hbase1) (hpow _ (by positivity) hbase2)
  have hlogT_eq : Real.log T₀ = Real.exp (Real.log (Real.log T₀)) := (Real.exp_log hlogT_pos).symm
  -- Show `log₂ T₀ + 2 k ≤ 9 V` (from `V ≥ ll^2 / (400 (k+1))` and `ll ≥ 200 (k+1) exp E`)
  have hll_vs_V : Real.log (Real.log T₀) + 2 * k ≤ 9 * (V : ℝ) := by
    have heE : (40 : ℝ) ≤ Real.exp E := by
      have : (10 : ℝ) ≤ E := by dsimp only [E]; nlinarith
      calc (40 : ℝ) ≤ Real.exp 10 := by
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            calc (40 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
              _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he2 10
              _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp E := Real.exp_le_exp.mpr this
    have hll_big2 : 8000 * (k + 1) ≤ Real.log (Real.log T₀) := by nlinarith
    have h1 : 20 * Real.log (Real.log T₀) ≤ (Real.log (Real.log T₀)) ^ 2 / (400 * (k + 1)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h2 : 2 * k ≤ 8000 * (k + 1) := by linarith
    linarith
  set S_sum := (((s0Power C_sl V : ℝ) * (2 * Real.log (Real.log T₀))) / ((V : ℝ) / 4) ^ 2) ^ (s0Power C_sl V) +
       (((s0Power C_sl V : ℝ) * (1 / (V : ℝ) ^ 2)) / ((V : ℝ) / 8) ^ 2) ^ (s0Power C_sl V)
  have hS_le : S_sum ≤ 2 * Real.exp (-((2 * k + 10) * (V : ℝ))) := by
    dsimp only [S_sum]; linarith [hsum_p]
  have hpref_eq : Real.log T₀ * Real.exp (2 * k * ((V : ℝ) + 1)) =
      Real.exp (Real.log (Real.log T₀)) * Real.exp (2 * k * ((V : ℝ) + 1)) := by
    rw [← hlogT_eq]
  calc Real.log T₀ * Real.exp (2 * k * ((V : ℝ) + 1)) * S_sum
      = Real.exp (Real.log (Real.log T₀)) * Real.exp (2 * k * ((V : ℝ) + 1)) * S_sum := by rw [hpref_eq]
    _ ≤ Real.exp (Real.log (Real.log T₀)) * Real.exp (2 * k * ((V : ℝ) + 1)) *
        (2 * Real.exp (-((2 * k + 10) * (V : ℝ)))) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
    _ = 2 * Real.exp (Real.log (Real.log T₀) + 2 * k * ((V : ℝ) + 1) - (2 * k + 10) * (V : ℝ)) := by
        rw [show Real.exp (Real.log (Real.log T₀)) * Real.exp (2 * k * ((V : ℝ) + 1)) *
            (2 * Real.exp (-((2 * k + 10) * (V : ℝ)))) =
            2 * (Real.exp (Real.log (Real.log T₀)) * Real.exp (2 * k * ((V : ℝ) + 1)) *
              Real.exp (-((2 * k + 10) * (V : ℝ)))) by ring,
          ← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ 2 * Real.exp (-(V : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `s0V0`, `s0VMax`, and `s0Len_le` instantiate cleanly. -/
example : 0 < s0V0 1 (Real.exp (Real.exp 2)) ∧ 0 < s0VMax 1 (Real.exp (Real.exp 2)) := by
  unfold s0V0 s0VMax
  rw [Real.log_exp, Real.log_exp]
  constructor <;> positivity

end HardGapBarrier1.HarperComb
