/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OpenAI.PrimeGaps.ZeroFreeBounds
import BallotBessel.NonPretentious.BilinearWeyl
import BallotBessel.NonPretentious.KorobovExpSum
import BallotBessel.NonPretentious.KusminLandau

set_option autoImplicit false

/-!
# Richert-Type Upper Bound for `L(σ + it, χ)` (`RichertBound`)

Pure-Mathlib deduction of Richert's `(1 - σ)^(3/2)` upper bound for `DirichletCharacter.LFunction`
from our Korobov–Vinogradov exponential-sum bound (`KorobovExpSum.korobov_vinogradov_shifted_exp_sum`),
Kusmin–Landau bound (`KusminLandau.kusmin_landau_shifted_exp_sum`), discrete partial summation,
residue-class splitting mod `q`, and the `OpenAI.PrimeGaps` regular-series cutoff:

- `richert_LFunction_bound`: for every `q ≥ 1` (`[NeZero q]`), every `χ : DirichletCharacter ℂ q`,
  every `σ ∈ [3/4, 2]`, and every `|t| ≥ 4`:
  `‖χ.LFunction (σ + t * I)‖ ≤ 100 * Real.exp 80 * (q : ℝ) * (|t| + 2) ^ (10000 * (max 0 (1 - σ)) ^ (3 / 2 : ℝ)) * Real.log (|t| + 2)`.
-/

namespace BallotBessel.NonPretentious

open Complex Real Finset OpenAI.PrimeGaps

/-- Elementary 4-line optimization: for `x ≥ 0`, `u ≥ 0`, `L > 0`,
`u * x - (1 / 10^8) * x^3 / L^2 ≤ 10000 * u^(3/2) * L`. -/
lemma richert_exponent_opt {x u L : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hL : 0 < L) :
    u * x - (1 / (10 : ℝ) ^ 8) * x ^ 3 / L ^ 2 ≤ 10000 * u ^ (3 / 2 : ℝ) * L := by
  by_cases hcut : x ≤ 10000 * u ^ (1 / 2 : ℝ) * L
  · have h1 : u * x ≤ 10000 * u ^ (3 / 2 : ℝ) * L := by
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp
      · calc u * x ≤ u * (10000 * u ^ (1 / 2 : ℝ) * L) := mul_le_mul_of_nonneg_left hcut hu
          _ = 10000 * (u ^ (1 : ℝ) * u ^ (1 / 2 : ℝ)) * L := by rw [Real.rpow_one]; ring
          _ = 10000 * u ^ (3 / 2 : ℝ) * L := by rw [← Real.rpow_add hu_pos]; norm_num
    have h2 : 0 ≤ (1 / (10 : ℝ) ^ 8) * x ^ 3 / L ^ 2 := by positivity
    linarith
  · push Not at hcut
    have hsq : (10000 * u ^ (1 / 2 : ℝ) * L) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcut.le 2
    have hsq_eval : (10000 * u ^ (1 / 2 : ℝ) * L) ^ 2 = (10 : ℝ) ^ 8 * u * L ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu]; norm_num
    rw [hsq_eval] at hsq
    have hdiv : u ≤ (1 / (10 : ℝ) ^ 8) * x ^ 2 / L ^ 2 := by
      rw [le_div_iff₀ (pow_pos hL 2)]; linarith
    have hmul : u * x ≤ (1 / (10 : ℝ) ^ 8) * x ^ 3 / L ^ 2 := by
      have := mul_le_mul_of_nonneg_right hdiv hx
      linarith [show (1 / (10 : ℝ) ^ 8) * x ^ 2 / L ^ 2 * x = (1 / (10 : ℝ) ^ 8) * x ^ 3 / L ^ 2 by ring]
    have hnn : 0 ≤ 10000 * u ^ (3 / 2 : ℝ) * L := by positivity
    linarith

/-- Uniform dyadic block bound on `∑_{M < n ≤ M+N} (n + θ)^{-(σ + t I)}` for ALL `1 ≤ M ≤ 13 * (|t| + 2)^2`. -/
lemma dyadic_shifted_zeta_bound {M N : ℕ} (hM : 1 ≤ M) (hN1 : 1 ≤ N) (hNM : N ≤ M)
    {σ t θ : ℝ} (hσ_lo : 3 / 4 ≤ σ) (ht : 4 ≤ |t|) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hM_hi : (M : ℝ) ≤ 13 * (|t| + 2) ^ 2) :
    ‖∑ n ∈ Finset.Ioc M (M + N), (((n : ℝ) + θ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      2 * Real.exp 80 * (|t| + 2) ^ (10000 * (max 0 (1 - σ)) ^ (3 / 2 : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have ht_pos : 0 < |t| := by linarith
  set u : ℝ := max 0 (1 - σ)
  have hu0 : 0 ≤ u := le_max_left _ _
  have h1σ_le : 1 - σ ≤ u := le_max_right _ _
  by_cases hshort : (M : ℝ) ≤ 4 * |t|
  · -- Korobov–Vinogradov range `M ≤ 4 * |t|`!
    set B : ℝ := Real.exp 80 * (M : ℝ) *
      Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2)
    have hps := partial_summation_shifted_cpow (σ := σ) (B := B) hM hN1 (by linarith) hθ0 (by positivity)
      (fun K hK1 hKN => korobov_vinogradov_shifted_exp_sum hM hK1 (hKN.trans hNM) ht hθ0 hθ1 hshort)
    have hlogt_pos : 0 < Real.log |t| := Real.log_pos (by linarith)
    have hopt := richert_exponent_opt (Real.log_nonneg hM_ge1) hu0 hlogt_pos
    have hM_comb : (M : ℝ) ^ (-σ) * (M : ℝ) = (M : ℝ) ^ (1 - σ) := by
      nth_rw 2 [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    have hM_exp : (M : ℝ) ^ (1 - σ) *
        Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2) ≤
        (|t| + 2) ^ (10000 * u ^ (3 / 2 : ℝ)) := by
      calc (M : ℝ) ^ (1 - σ) * Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2)
          ≤ (M : ℝ) ^ u * Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM_ge1 h1σ_le) (by positivity)
        _ = Real.exp (u * Real.log (M : ℝ) - (1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2) := by
            rw [Real.rpow_def_of_pos hM_pos, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (10000 * u ^ (3 / 2 : ℝ) * Real.log |t|) := Real.exp_le_exp.mpr hopt
        _ = |t| ^ (10000 * u ^ (3 / 2 : ℝ)) := by rw [Real.rpow_def_of_pos ht_pos, mul_comm]
        _ ≤ (|t| + 2) ^ (10000 * u ^ (3 / 2 : ℝ)) :=
            Real.rpow_le_rpow ht_pos.le (by linarith) (by positivity)
    have hps_rew : 2 * (M : ℝ) ^ (-σ) * B =
        2 * Real.exp 80 * ((M : ℝ) ^ (1 - σ) *
          Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2)) := by
      dsimp only [B]
      calc 2 * (M : ℝ) ^ (-σ) * (Real.exp 80 * (M : ℝ) *
              Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2))
          = 2 * Real.exp 80 * (((M : ℝ) ^ (-σ) * (M : ℝ)) *
              Real.exp (-(1 / (10 : ℝ) ^ 8) * (Real.log (M : ℝ)) ^ 3 / (Real.log |t|) ^ 2)) := by ring
        _ = _ := by rw [hM_comb]
    exact hps.trans (hps_rew.le.trans (mul_le_mul_of_nonneg_left hM_exp (by positivity)))
  · -- Kusmin–Landau range `4 * |t| < M ≤ 13 * (|t| + 2)^2`!
    push Not at hshort
    have hps := partial_summation_shifted_cpow (σ := σ) hM hN1 (by linarith) hθ0 (by positivity)
      (fun K hK1 hKN => kusmin_landau_shifted_exp_sum hM hK1 (hKN.trans hNM) ht hθ0 hθ1 hshort.le)
    have hM_comb : (M : ℝ) ^ (-σ) * (M : ℝ) = (M : ℝ) ^ (1 - σ) := by
      nth_rw 2 [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    have hM14 : (M : ℝ) ^ (1 - σ) ≤ 4 * (|t| + 2) ^ (1 / 2 : ℝ) := by
      calc (M : ℝ) ^ (1 - σ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
        _ ≤ (13 * (|t| + 2) ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hM_pos.le hM_hi (by norm_num)
        _ = (13 : ℝ) ^ (1 / 4 : ℝ) * ((|t| + 2) ^ 2) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 * (|t| + 2) ^ (1 / 2 : ℝ) := by
            have h13 : (13 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
              have h256 : (13 : ℝ) ≤ (4 : ℝ) ^ (4 : ℕ) := by norm_num
              have h := Real.rpow_le_rpow (by norm_num) h256 (by norm_num : (0 : ℝ) ≤ 1 / 4)
              rwa [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num),
                show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
            have ht12 : ((|t| + 2) ^ 2) ^ (1 / 4 : ℝ) = (|t| + 2) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast (|t| + 2) 2, ← Real.rpow_mul (by positivity)]; norm_num
            rw [ht12]; exact mul_le_mul_of_nonneg_right h13 (by positivity)
    have hdiv_le : 128 * (M : ℝ) ^ (1 - σ) / |t| ≤ 2 * Real.exp 80 := by
      have hratio : (|t| + 2) ^ (1 / 2 : ℝ) / |t| ≤ 1 := by
        rw [div_le_one ht_pos]
        have h1 : (|t| + 2) ≤ |t| ^ 2 := by nlinarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← Real.rpow_natCast |t| 2, ← Real.rpow_mul ht_pos.le,
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      have h512 : (512 : ℝ) ≤ 2 * Real.exp 80 :=
        (by linarith only [exp_eight_ge] : (512 : ℝ) ≤ 2 * Real.exp 8).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num))
      calc 128 * (M : ℝ) ^ (1 - σ) / |t|
          ≤ 128 * (4 * (|t| + 2) ^ (1 / 2 : ℝ)) / |t| :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM14 (by norm_num)) ht_pos.le
        _ = 512 * ((|t| + 2) ^ (1 / 2 : ℝ) / |t|) := by ring
        _ ≤ 512 * 1 := mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ ≤ 2 * Real.exp 80 := by linarith
    have hge1 : 1 ≤ (|t| + 2) ^ (10000 * u ^ (3 / 2 : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    calc _ ≤ 2 * (M : ℝ) ^ (-σ) * (64 * (M : ℝ) / |t|) := hps
      _ = 128 * ((M : ℝ) ^ (-σ) * (M : ℝ)) / |t| := by ring
      _ = 128 * (M : ℝ) ^ (1 - σ) / |t| := by rw [hM_comb]
      _ ≤ 2 * Real.exp 80 := hdiv_le
      _ ≤ 2 * Real.exp 80 * (|t| + 2) ^ (10000 * u ^ (3 / 2 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hge1

/-- Summing a shifted zeta Dirichlet polynomial `∑_{1 ≤ m ≤ K} (m + θ)^{-s}` by dyadic splitting! -/
lemma sum_Icc_shifted_zeta_bound {K : ℕ} {σ t θ : ℝ}
    (hσ_lo : 3 / 4 ≤ σ) (ht : 4 ≤ |t|) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hK_hi : (K : ℝ) ≤ 13 * (|t| + 2) ^ 2) :
    ‖∑ m ∈ Finset.Icc 1 K, (((m : ℝ) + θ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      48 * Real.exp 80 * (|t| + 2) ^ (10000 * (max 0 (1 - σ)) ^ (3 / 2 : ℝ)) * Real.log (|t| + 2) := by
  set B : ℝ := 2 * Real.exp 80 * (|t| + 2) ^ (10000 * (max 0 (1 - σ)) ^ (3 / 2 : ℝ))
  have hB_ge1 : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ Real.exp 80 := Real.one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ (|t| + 2) ^ (10000 * (max 0 (1 - σ)) ^ (3 / 2 : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    dsimp only [B]; nlinarith
  -- Prove by strong induction on `K` that for `K ≤ 13 * (|t|+2)^2`, `‖∑_{1 ≤ m ≤ K}‖ ≤ 2 * (Nat.log 2 K + 1) * B`!
  have hind : ∀ K : ℕ, (K : ℝ) ≤ 13 * (|t| + 2) ^ 2 →
      ‖∑ m ∈ Finset.Icc 1 K, (((m : ℝ) + θ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
        2 * ((Nat.log 2 K + 1 : ℕ) : ℝ) * B := by
    intro K
    induction K using Nat.strong_induction_on with
    | ind K ih =>
      intro hK
      by_cases hK1 : K ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK1 with rfl | rfl
        · simp; positivity
        · rw [Finset.Icc_self, Finset.sum_singleton]
          have hpos : (0 : ℝ) < (1 : ℝ) + θ := by linarith
          rw [Nat.cast_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
          have hre : (-((σ : ℂ) + (t : ℂ) * I)).re = -σ := by simp
          rw [hre]
          have hle1 : ((1 : ℝ) + θ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          simp only [Nat.log_one_right, zero_add, Nat.cast_one]
          linarith
      · push Not at hK1
        set M : ℕ := K / 2
        have hM1 : 1 ≤ M := by omega
        have hMK : M < K := Nat.div_lt_self (by omega) (by norm_num)
        have h2M_le : 2 * M ≤ K := by omega
        have hM_hi : (M : ℝ) ≤ 13 * (|t| + 2) ^ 2 :=
          (by exact_mod_cast hMK.le : (M : ℝ) ≤ (K : ℝ)).trans hK
        have h1 := ih M hMK hM_hi
        have h2 := dyadic_shifted_zeta_bound (N := M) hM1 hM1 le_rfl hσ_lo ht hθ0 hθ1 hM_hi
        have hlog : Nat.log 2 M + 1 ≤ Nat.log 2 K := by
          have hpow := Nat.pow_log_le_self 2 (by omega : M ≠ 0)
          have h2pow : 2 ^ (Nat.log 2 M + 1) ≤ K := by rw [pow_succ]; omega
          exact Nat.le_log_of_pow_le (by norm_num) h2pow
        have hlogR : ((Nat.log 2 M + 1 : ℕ) : ℝ) + 1 ≤ ((Nat.log 2 K + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : Nat.log 2 M + 2 ≤ Nat.log 2 K + 1)
        have hsplit2M : Finset.Icc 1 (2 * M) = Finset.Icc 1 M ∪ Finset.Ioc M (M + M) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj2M : Disjoint (Finset.Icc 1 M) (Finset.Ioc M (M + M)) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
        have h2M_bnd : ‖∑ m ∈ Finset.Icc 1 (2 * M), (((m : ℝ) + θ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
            2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) * B + B := by
          rw [hsplit2M, Finset.sum_union hdisj2M]
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
        rcases eq_or_lt_of_le h2M_le with heq | hlt
        · rw [← heq] at hlogR ⊢
          exact h2M_bnd.trans (by nlinarith only [hlogR, hB_ge1])
        · have hK_eq : K = 2 * M + 1 := by omega
          have hsplitK : Finset.Icc 1 K = insert K (Finset.Icc 1 (2 * M)) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : K ∉ Finset.Icc 1 (2 * M) := by rw [Finset.mem_Icc]; omega
          rw [hsplitK, Finset.sum_insert hnotmem]
          have hK_term : ‖(((K : ℝ) + θ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ B := by
            have hpos : (0 : ℝ) < (K : ℝ) + θ := by positivity
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
            have hre : (-((σ : ℂ) + (t : ℂ) * I)).re = -σ := by simp
            rw [hre]
            have hge1 : (1 : ℝ) ≤ (K : ℝ) + θ := by
              have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
              linarith
            exact (Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)).trans hB_ge1
          exact (norm_add_le _ _).trans ((add_le_add hK_term h2M_bnd).trans (by nlinarith [hB_ge1]))
  have hbound := hind K hK_hi
  -- Bound `(Nat.log 2 K + 1 : ℝ) ≤ 12 * Real.log (|t| + 2)`!
  have hlogK : ((Nat.log 2 K + 1 : ℕ) : ℝ) ≤ 12 * Real.log (|t| + 2) := by
    have hlogt2 : 1 ≤ Real.log (|t| + 2) := by
      have he : Real.exp 1 ≤ |t| + 2 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
    by_cases hK0 : K = 0
    · subst hK0; simp; linarith
    · have hpow : (2 : ℝ) ^ Nat.log 2 K ≤ (K : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hK0
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
      have h1 : (Nat.log 2 K : ℝ) * Real.log 2 ≤ Real.log (13 * (|t| + 2) ^ 2) := by
        have h := Real.log_le_log (by positivity) (hpow.trans hK_hi)
        rwa [Real.log_pow] at h
      have h2 : Real.log (13 * (|t| + 2) ^ 2) ≤ 3 + 2 * Real.log (|t| + 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have h13 : Real.log 13 ≤ 3 := by
          simpa [Real.log_exp] using Real.log_le_log (by norm_num) (by linarith only [exp_three_ge] : (13 : ℝ) ≤ Real.exp 3)
        push_cast; linarith
      push_cast
      nlinarith only [h1, h2, hlog2, hlogt2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 K)]
  calc _ ≤ 2 * ((Nat.log 2 K + 1 : ℕ) : ℝ) * B := hbound
    _ ≤ 2 * (12 * Real.log (|t| + 2)) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogK (by norm_num)) (by positivity)
    _ = 48 * Real.exp 80 * (|t| + 2) ^ (10000 * (max 0 (1 - σ)) ^ (3 / 2 : ℝ)) * Real.log (|t| + 2) := by
        dsimp only [B]; ring

/-- Analytic continuation of `LFunction_regularSeries_characterMean` to ALL `s` with `0 < s.re` and `s.im ≠ 0`. -/
lemma LFunction_eq_characterRegular_add_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hre : 0 < s.re) (him : s.im ≠ 0) :
    χ.LFunction s = characterRegular χ s + characterMean χ / (s - 1) := by
  let f : ℂ → ℂ := fun z => χ.LFunction z
  let g : ℂ → ℂ := fun z => characterRegular χ z + characterMean χ / (z - 1)
  have hdiff : ∀ z : ℂ, 0 < z.re → z.im ≠ 0 → DifferentiableAt ℂ f z ∧ DifferentiableAt ℂ g z := by
    intro z hzre hzim
    have hz1 : z ≠ 1 := fun h => hzim (by simp [h])
    constructor
    · exact χ.differentiableAt_LFunction z (Or.inl hz1)
    · have hreg : DifferentiableAt ℂ (characterRegular χ) z :=
        regularSeries_differentiableAt (by positivity : (0 : ℝ) ≤ 2 * q + 3)
          (fun t ht => discrepancy_characterMean_bound χ ht.le) hzre
      exact hreg.add ((differentiableAt_const (characterMean χ)).div
        (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hz1))
  -- Work on the open convex quadrant `{z | 0 < z.re ∧ 0 < z.im}` (if `s.im > 0`) or `{z | 0 < z.re ∧ z.im < 0}`!
  have hquad : ∀ sign : ℝ, sign = 1 ∨ sign = -1 → 0 < sign * s.im → f s = g s := by
    intro sign hsign hpos
    let U : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < sign * z.im}
    have hU_open : IsOpen U := by
      have h1 : IsOpen {z : ℂ | (0 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2 : IsOpen {z : ℂ | (0 : ℝ) < sign * z.im} :=
        isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
      exact h1.inter h2
    have hU_conv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      constructor
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simp [hy.1]
        · nlinarith [hx.1, hy.1]
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        have hrew : sign * (a * x.im + b * y.im) = a * (sign * x.im) + b * (sign * y.im) := by ring
        rw [hrew]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simp [hy.2]
        · nlinarith [hx.2, hy.2]
    have hfa : AnalyticOnNhd ℂ f U := fun z hz => by
      have hdiffU : DifferentiableOn ℂ f U := fun w hw =>
        (hdiff w hw.1 (fun h0 => by have := hw.2; rw [h0, mul_zero] at this; exact lt_irrefl 0 this)).1.differentiableWithinAt
      exact hdiffU.analyticAt (hU_open.mem_nhds hz)
    have hga : AnalyticOnNhd ℂ g U := fun z hz => by
      have hdiffU : DifferentiableOn ℂ g U := fun w hw =>
        (hdiff w hw.1 (fun h0 => by have := hw.2; rw [h0, mul_zero] at this; exact lt_irrefl 0 this)).2.differentiableWithinAt
      exact hdiffU.analyticAt (hU_open.mem_nhds hz)
    let z₀ : ℂ := 2 + (sign : ℂ) * I
    have hz₀U : z₀ ∈ U := by
      refine ⟨by simp [z₀], ?_⟩
      simp only [z₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      rcases hsign with rfl | rfl <;> norm_num
    have hev : f =ᶠ[nhds z₀] g := by
      have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hz₀1 : z₀ ∈ {z : ℂ | 1 < z.re} := by simp [z₀]
      filter_upwards [hopen1.mem_nhds hz₀1] with z hz
      exact LFunction_regularSeries_characterMean χ hz
    exact hfa.eqOn_of_preconnected_of_eventuallyEq hga hU_conv.isPreconnected hz₀U hev ⟨hre, hpos⟩
  rcases lt_or_gt_of_ne him with hneg | hpos
  · exact hquad (-1) (Or.inr rfl) (by linarith)
  · exact hquad 1 (Or.inl rfl) (by linarith)

/-- Finite Dirichlet-polynomial Richert bound via residue-class splitting mod `q`. -/
private lemma dirichlet_poly_richert_bound {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ t : ℝ} (hσ_lo : 3 / 4 ≤ σ) (ht : 4 ≤ |t|) (hN_le : (N : ℝ) ≤ 13 * (q : ℝ) * (|t| + 2) ^ 2) :
    ‖∑ n ∈ Finset.Icc 1 N, positiveCoefficients (fun n => χ (n : ZMod q)) n * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      50 * Real.exp 80 * (q : ℝ) * (|t| + 2) ^ (10000 * (max 0 (1 - σ)) ^ (3 / 2 : ℝ)) * Real.log (|t| + 2) := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set P_rich : ℝ := (|t| + 2) ^ (10000 * (max 0 (1 - σ)) ^ (3 / 2 : ℝ))
  have hP_ge1 : 1 ≤ P_rich := Real.one_le_rpow (by linarith) (by positivity)
  have hlogt2_ge1 : 1 ≤ Real.log (|t| + 2) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ |t| + 2)
  have hrew_pos : ∑ n ∈ Finset.Icc 1 N, positiveCoefficients (fun n => χ (n : ZMod q)) n * (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (n : ℂ) ^ (-s) :=
    Finset.sum_congr rfl fun n hn => by
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [positiveCoefficients, hn0]
  rw [hrew_pos]
  have hfib : ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (n : ℂ) ^ (-s) =
      ∑ r ∈ Finset.range q, χ (r : ZMod q) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), (n : ℂ) ^ (-s) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % q) (t := Finset.range q)
      (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n (NeZero.pos q)))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmod : n % q = r := (Finset.mem_filter.mp hn).2
    have h1 : n = q * (n / q) + r := by rw [← hmod, Nat.div_add_mod]
    have hZ : (n : ZMod q) = (r : ZMod q) := by conv_lhs => rw [h1]; simp
    rw [hZ]
  rw [hfib]
  refine (norm_sum_le _ _).trans ?_
  have hper_r : ∀ r ∈ Finset.range q,
      ‖χ (r : ZMod q) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), (n : ℂ) ^ (-s)‖ ≤
        50 * Real.exp 80 * P_rich * Real.log (|t| + 2) := by
    intro r hr
    have hrq : r < q := Finset.mem_range.mp hr
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans ?_
    rw [one_mul]
    set K : ℕ := (N - r) / q
    have hK_hi : (K : ℝ) ≤ 13 * (|t| + 2) ^ 2 := by
      have hdiv : ((N - r) / q : ℕ) ≤ N / q := Nat.div_le_div_right (Nat.sub_le N r)
      have h1 : (K : ℝ) ≤ (N : ℝ) / (q : ℝ) :=
        (by exact_mod_cast hdiv : (K : ℝ) ≤ ((N / q : ℕ) : ℝ)).trans Nat.cast_div_le
      exact h1.trans ((div_le_iff₀ hq_pos).mpr (by linarith))
    set θ : ℝ := (r : ℝ) / (q : ℝ)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hrq)
    have hsplit_r : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), (n : ℂ) ^ (-s) =
        (if 1 ≤ r ∧ r ≤ N then (r : ℂ) ^ (-s) else 0) +
        (q : ℂ) ^ (-s) * ∑ m ∈ Finset.Icc 1 K, (((m : ℝ) + θ : ℝ) : ℂ) ^ (-s) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 N).filter (fun n => n % q = r))
        (fun n => n / q = 0) (fun n => (n : ℂ) ^ (-s))]
      congr 1
      · split_ifs with hcond
        · have hS0 : ((Finset.Icc 1 N).filter (fun n => n % q = r)).filter (fun n => n / q = 0) = {r} := by
            ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, hmod⟩, hdiv⟩
              have hdm := Nat.div_add_mod n q; rw [hdiv, mul_zero, zero_add, hmod] at hdm; exact hdm.symm
            · rintro rfl; exact ⟨⟨hcond, Nat.mod_eq_of_lt hrq⟩, Nat.div_eq_of_lt hrq⟩
          rw [hS0, Finset.sum_singleton]
        · have hS0 : ((Finset.Icc 1 N).filter (fun n => n % q = r)).filter (fun n => n / q = 0) = ∅ := by
            ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
            rintro ⟨⟨⟨hn1, hnN⟩, hmod⟩, hdiv⟩
            have hdm := Nat.div_add_mod n q; rw [hdiv, mul_zero, zero_add, hmod] at hdm
            exact hcond ⟨by omega, by omega⟩
          rw [hS0, Finset.sum_empty]
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ => n / q) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn
          have hdm := Nat.div_add_mod n q
          have hdiv_pos : 1 ≤ n / q := Nat.one_le_iff_ne_zero.mpr hn.2
          refine Finset.mem_Icc.mpr ⟨hdiv_pos, ?_⟩
          have : (n / q) * q ≤ N - r := by rw [mul_comm]; omega
          exact (Nat.le_div_iff_mul_le (NeZero.pos q)).mpr this
        · intro a ha b hb h
          simp only [Finset.mem_filter] at ha hb
          have ha' := Nat.div_add_mod a q; have hb' := Nat.div_add_mod b q
          rw [ha.1.2] at ha'; rw [hb.1.2, ← h] at hb'; omega
        · intro m hm
          rw [Finset.mem_Icc] at hm
          have hqm : q * m ≤ N - r := mul_comm m q ▸ (Nat.le_div_iff_mul_le (NeZero.pos q)).mp hm.2
          have hrN : r ≤ N := by
            by_contra hlt; push Not at hlt
            have h0 : K = 0 := by dsimp only [K]; rw [Nat.sub_eq_zero_of_le hlt.le]; simp
            omega
          refine ⟨q * m + r, ?_, by rw [Nat.mul_add_div (NeZero.pos q), Nat.div_eq_of_lt hrq, add_zero]⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨⟨by nlinarith [NeZero.pos q], by omega⟩, ?_⟩, ?_⟩
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrq]
          · rw [Nat.mul_add_div (NeZero.pos q), Nat.div_eq_of_lt hrq, add_zero]; omega
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn
          have hnat : n = q * (n / q) + r := by rw [← hn.1.2, Nat.div_add_mod]
          have hnq : (n : ℝ) = (q : ℝ) * (((n / q : ℕ) : ℝ) + θ) := by
            have hcast : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hnat
            dsimp only [θ]; field_simp [hq_pos.ne']; linarith
          have hm_pos : (0 : ℝ) < ((n / q : ℕ) : ℝ) + θ := by
            have : (1 : ℝ) ≤ ((n / q : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn.2)
            linarith
          have hcastC : (n : ℂ) = ((q : ℝ) : ℂ) * ((((n / q : ℕ) : ℝ) + θ : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, hnq, Complex.ofReal_mul]
          rw [hcastC, Complex.mul_cpow_ofReal_nonneg hq_pos.le hm_pos.le]; simp [s]
    rw [hsplit_r]
    have hterm0 : ‖if 1 ≤ r ∧ r ≤ N then (r : ℂ) ^ (-s) else 0‖ ≤ 1 := by
      split_ifs with hcond
      · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, Complex.neg_re]
        simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hcond.1) (by linarith)
      · simp
    have hq_pow : ‖(q : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos, Complex.neg_re]
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos hqR (by linarith)
    have hsumK := sum_Icc_shifted_zeta_bound hσ_lo ht hθ0 hθ1 hK_hi
    have h12 : 1 ≤ Real.exp 80 * P_rich := by nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 80)]
    have h1_le : 1 ≤ Real.exp 80 * P_rich * Real.log (|t| + 2) := by nlinarith
    calc ‖(if 1 ≤ r ∧ r ≤ N then (r : ℂ) ^ (-s) else 0) +
          (q : ℂ) ^ (-s) * ∑ m ∈ Finset.Icc 1 K, (((m : ℝ) + θ : ℝ) : ℂ) ^ (-s)‖
        ≤ 1 + 1 * (48 * Real.exp 80 * P_rich * Real.log (|t| + 2)) :=
          (norm_add_le _ _).trans (add_le_add hterm0 (by
            rw [norm_mul]; exact mul_le_mul hq_pow hsumK (norm_nonneg _) zero_le_one))
      _ ≤ 50 * Real.exp 80 * P_rich * Real.log (|t| + 2) := by linarith
  calc ∑ r ∈ Finset.range q, ‖χ (r : ZMod q) * _‖
      ≤ ∑ _r ∈ Finset.range q, (50 * Real.exp 80 * P_rich * Real.log (|t| + 2)) := Finset.sum_le_sum hper_r
    _ = 50 * Real.exp 80 * (q : ℝ) * P_rich * Real.log (|t| + 2) := by simp; ring

/-- **Richert-Type Upper Bound for `L(σ + it, χ)` (`richert_LFunction_bound`):**
For every `q ≥ 1` (`[NeZero q]`), every `χ : DirichletCharacter ℂ q`, every `σ ∈ [3/4, 2]`,
and every `|t| ≥ 4`:
`‖χ.LFunction (σ + t * I)‖ ≤`
`100 * Real.exp 80 * (q : ℝ) * (|t| + 2) ^ (10000 * (max 0 (1 - σ)) ^ (3 / 2 : ℝ)) * Real.log (|t| + 2)`. -/
theorem richert_LFunction_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ t : ℝ} (hσ_lo : 3 / 4 ≤ σ) (hσ_hi : σ ≤ 2) (ht : 4 ≤ |t|) :
    ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      100 * Real.exp 80 * (q : ℝ) *
        (|t| + 2) ^ (10000 * (max 0 (1 - σ)) ^ (3 / 2 : ℝ)) * Real.log (|t| + 2) := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have ht_pos : 0 < |t| := by linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_re_pos : 0 < s.re := by linarith
  have hs_im_ne : s.im ≠ 0 := by rw [hs_im]; intro h0; rw [h0, abs_zero] at ht; linarith
  set N : ℕ := Nat.ceil (4 * ((q : ℝ) + 2) * (|t| + 2) ^ 2)
  have hN_ge : 4 * ((q : ℝ) + 2) * (|t| + 2) ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 4 * ((q : ℝ) + 2) * (|t| + 2) ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hN13 : (N : ℝ) ≤ 13 * (q : ℝ) * (|t| + 2) ^ 2 := by nlinarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by nlinarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hL_eq := LFunction_eq_characterRegular_add_pole χ hs_re_pos hs_im_ne
  have hcut := regularSeries_cutoff (f := positiveCoefficients (fun n => χ (n : ZMod q)))
    (c := characterMean χ) (D := 2 * (q : ℝ) + 3)
    (positiveCoefficients_zero _) (by positivity)
    (fun u hu => discrepancy_characterMean_bound χ hu.le) hN1 hs_re_pos
  set P_rich : ℝ := (|t| + 2) ^ (10000 * (max 0 (1 - σ)) ^ (3 / 2 : ℝ))
  have hP_ge1 : 1 ≤ P_rich := Real.one_le_rpow (by linarith) (by positivity)
  have hlogt2_ge1 : 1 ≤ Real.log (|t| + 2) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ |t| + 2)
  have hdir_sum : ‖∑ n ∈ Finset.Icc 1 N, positiveCoefficients (fun n => χ (n : ZMod q)) n * (n : ℂ) ^ (-s)‖ ≤
      50 * Real.exp 80 * (q : ℝ) * P_rich * Real.log (|t| + 2) :=
    dirichlet_poly_richert_bound χ hσ_lo ht hN13
  -- Step 2: Bound the 4 tail / pole pieces by `50 * q`!
  have hpole : ‖characterMean χ / (s - 1)‖ ≤ 1 := by
    rw [norm_div]
    have hden : 4 ≤ ‖s - 1‖ := by
      have him_eq : |(s - 1).im| = |t| := by simp [s]
      exact (by linarith : 4 ≤ |(s - 1).im|).trans (Complex.abs_im_le_norm (s - 1))
    exact (div_le_one (by linarith)).mpr ((characterMean_norm_le χ).trans (by linarith))
  have hbdry : ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) N * (N : ℂ) ^ (-s)‖ ≤
      5 * (q : ℝ) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re, hs_re]
    have hD := discrepancy_characterMean_bound χ hN_ge1
    have hNpow : (N : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
    calc _ ≤ (2 * (q : ℝ) + 3) * 1 := mul_le_mul hD hNpow (by positivity) (by positivity)
      _ ≤ 5 * (q : ℝ) := by linarith
  have htail_bnd : ‖s * discrepancyTail (seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)) N s‖ ≤
      10 * (q : ℝ) := by
    have hdt := discrepancyTail_norm_le hN_pos (by positivity : (0 : ℝ) ≤ 2 * q + 3)
      (measurable_seriesDiscrepancy _ _) (fun u hu => discrepancy_characterMean_bound χ (hN_ge1.trans hu.le)) hs_re_pos
    rw [hs_re] at hdt
    have hs_norm : ‖s‖ ≤ |t| + 2 := by
      have h1 : ‖s‖ ≤ |σ| + |t| := by
        calc ‖(σ : ℂ) + (t : ℂ) * I‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
          _ = |σ| + |t| := by rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      rw [abs_of_pos (by linarith : 0 < σ)] at h1; linarith
    have hNpow : (N : ℝ) ^ (-σ) ≤ (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
      calc (N : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ ≤ ((|t| + 2) ^ 2) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
        _ = (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast (|t| + 2) 2, ← Real.rpow_mul (by positivity)]; norm_num
    have hprod_t : (|t| + 2) * (|t| + 2) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
      nth_rw 1 [← Real.rpow_one (|t| + 2)]
      rw [← Real.rpow_add (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [norm_mul]
    calc ‖s‖ * ‖discrepancyTail _ N s‖
        ≤ (|t| + 2) * ((2 * (q : ℝ) + 3) * (N : ℝ) ^ (-σ) / σ) :=
          mul_le_mul hs_norm hdt (norm_nonneg _) (by positivity)
      _ ≤ (|t| + 2) * ((2 * (q : ℝ) + 3) * (|t| + 2) ^ (-(3 / 2 : ℝ)) / (3 / 4)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNpow (by positivity)) (by norm_num) hσ_lo)
            (by positivity)
      _ = ((4 / 3 : ℝ) * (2 * (q : ℝ) + 3)) * ((|t| + 2) * (|t| + 2) ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ ((4 / 3 : ℝ) * (2 * (q : ℝ) + 3)) * 1 := mul_le_mul_of_nonneg_left hprod_t (by positivity)
      _ ≤ 10 * (q : ℝ) := by linarith
  have hint_bnd : ‖characterMean χ * ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (-s)‖ ≤ 5 * (q : ℝ) := by
    have h1s_ne : (1 : ℂ) - s ≠ 0 := fun h => hs_im_ne (by
      have := congrArg Complex.im h; simp at this; exact this)
    have hint_eq : ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (-s) = ((N : ℂ) ^ (1 - s) - 1) / (1 - s) := by
      have hc := cpow_sub_eq_mul_intervalIntegral hN_ge1 s
      simp only [Complex.ofReal_natCast] at hc
      exact (eq_div_iff_mul_eq h1s_ne).mpr (by rw [mul_comm, ← hc])
    rw [norm_mul, hint_eq, norm_div]
    have hden : |t| ≤ ‖(1 : ℂ) - s‖ := by
      have him_eq : |((1 : ℂ) - s).im| = |t| := by simp [s]
      exact him_eq ▸ Complex.abs_im_le_norm (1 - s)
    have hN14 : (N : ℝ) ^ (1 - σ) ≤ 4 * (q : ℝ) * |t| := by
      have h13_le : (13 : ℝ) * (q : ℝ) * (|t| + 2) ^ 2 ≤ (4 * (q : ℝ) * |t|) ^ 4 := by
        have h1 : (|t| + 2) ^ 2 ≤ 4 * |t| ^ 2 := by nlinarith only [ht]
        have hq4 : (q : ℝ) ≤ (q : ℝ) ^ 4 := by
          have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR]
          nlinarith only [hqR, hq2]
        have ht4 : |t| ^ 2 ≤ |t| ^ 4 := by
          have ht2 : 1 ≤ |t| ^ 2 := by nlinarith only [ht]
          have hid : |t| ^ 4 = |t| ^ 2 * |t| ^ 2 := by ring
          nlinarith only [ht2, hid]
        have h2 : 13 * (q : ℝ) * (4 * |t| ^ 2) ≤ 256 * (q : ℝ) ^ 4 * |t| ^ 4 := by
          have hqnn : 0 ≤ (q : ℝ) := by linarith only [hqR]
          have ht2nn : 0 ≤ |t| ^ 2 := by positivity
          have hprod : (q : ℝ) * |t| ^ 2 ≤ (q : ℝ) ^ 4 * |t| ^ 4 := mul_le_mul hq4 ht4 ht2nn (by positivity)
          have hnn : 0 ≤ (q : ℝ) * |t| ^ 2 := mul_nonneg hqnn ht2nn
          linarith only [hprod, hnn]
        have h3 : (4 * (q : ℝ) * |t|) ^ 4 = 256 * (q : ℝ) ^ 4 * |t| ^ 4 := by ring
        have h13q : 0 ≤ 13 * (q : ℝ) := by linarith only [hqR]
        nlinarith only [h1, h2, h3, h13q]
      calc (N : ℝ) ^ (1 - σ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hσ_lo])
        _ ≤ ((4 * (q : ℝ) * |t|) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hN_pos.le (hN13.trans h13_le) (by norm_num)
        _ = 4 * (q : ℝ) * |t| := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hnum : ‖(N : ℂ) ^ (1 - s) - 1‖ ≤ 4 * (q : ℝ) * |t| + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (by simp))
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
      have hre : (1 - s).re = 1 - σ := by simp [s]
      rw [hre]; exact hN14
    calc ‖characterMean χ‖ * (‖(N : ℂ) ^ (1 - s) - 1‖ / ‖(1 : ℂ) - s‖)
        ≤ 1 * ((4 * (q : ℝ) * |t| + 1) / |t|) :=
          mul_le_mul (characterMean_norm_le χ) (div_le_div₀ (by positivity) hnum ht_pos hden) (by positivity) zero_le_one
      _ = 4 * (q : ℝ) + 1 / |t| := by field_simp [ht_pos.ne']
      _ ≤ 5 * (q : ℝ) := by
          have : 1 / |t| ≤ 1 := (div_le_one ht_pos).mpr (by linarith)
          linarith
  -- Combine everything!
  have hreg_eq : characterRegular χ s =
      (∑ n ∈ Finset.Icc 1 N, positiveCoefficients (fun n => χ (n : ZMod q)) n * (n : ℂ) ^ (-s)) -
      seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) N * (N : ℂ) ^ (-s) +
      s * discrepancyTail (seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)) N s -
      characterMean χ * ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (-s) := hcut
  rw [hL_eq, hreg_eq]
  have htri : ‖((∑ n ∈ Finset.Icc 1 N, positiveCoefficients (fun n => χ (n : ZMod q)) n * (n : ℂ) ^ (-s)) -
      seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) N * (N : ℂ) ^ (-s) +
      s * discrepancyTail (seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)) N s -
      characterMean χ * ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (-s)) + characterMean χ / (s - 1)‖ ≤
      50 * Real.exp 80 * (q : ℝ) * P_rich * Real.log (|t| + 2) + 21 * (q : ℝ) := by
    have h1 := norm_add_le
      ((∑ n ∈ Finset.Icc 1 N, positiveCoefficients (fun n => χ (n : ZMod q)) n * (n : ℂ) ^ (-s)) -
        seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) N * (N : ℂ) ^ (-s) +
        s * discrepancyTail (seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)) N s -
        characterMean χ * ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (-s)) (characterMean χ / (s - 1))
    have h2 := norm_sub_le
      ((∑ n ∈ Finset.Icc 1 N, positiveCoefficients (fun n => χ (n : ZMod q)) n * (n : ℂ) ^ (-s)) -
        seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) N * (N : ℂ) ^ (-s) +
        s * discrepancyTail (seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)) N s)
      (characterMean χ * ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (-s))
    have h3 := norm_add_le
      ((∑ n ∈ Finset.Icc 1 N, positiveCoefficients (fun n => χ (n : ZMod q)) n * (n : ℂ) ^ (-s)) -
        seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) N * (N : ℂ) ^ (-s))
      (s * discrepancyTail (seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)) N s)
    have h4 := norm_sub_le
      (∑ n ∈ Finset.Icc 1 N, positiveCoefficients (fun n => χ (n : ZMod q)) n * (n : ℂ) ^ (-s))
      (seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) N * (N : ℂ) ^ (-s))
    linarith
  have h21 : 21 * (q : ℝ) ≤ 50 * Real.exp 80 * (q : ℝ) * P_rich * Real.log (|t| + 2) := by
    have he80 : (1 : ℝ) ≤ Real.exp 80 := Real.one_le_exp (by norm_num)
    have h12 : 1 ≤ Real.exp 80 * P_rich := by nlinarith only [he80, hP_ge1]
    have hprod1 : 1 ≤ Real.exp 80 * P_rich * Real.log (|t| + 2) := by nlinarith only [h12, hlogt2_ge1]
    nlinarith only [hprod1, hqR]
  linarith only [htri, h21]

/-- Non-vacuity witness for `RichertBound`. -/
example :
    ‖(1 : DirichletCharacter ℂ 1).LFunction ((1 : ℂ) + (4 : ℂ) * I)‖ ≤
      100 * Real.exp 80 * (1 : ℝ) *
        (|(4 : ℝ)| + 2) ^ (10000 * (max 0 (1 - (1 : ℝ))) ^ (3 / 2 : ℝ)) * Real.log (|(4 : ℝ)| + 2) := by
  simpa using richert_LFunction_bound (1 : DirichletCharacter ℂ 1)
    (σ := 1) (t := 4) (by norm_num) (by norm_num) (by norm_num)

end BallotBessel.NonPretentious
