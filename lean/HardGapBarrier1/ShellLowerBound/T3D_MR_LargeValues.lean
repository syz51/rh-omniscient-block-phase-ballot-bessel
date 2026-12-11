/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart1
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart3b
import OpenAI.PrimeGaps.AdditiveSieve
import Mathlib.NumberTheory.Chebyshev

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Large Values (`T3D_MR_LargeValues`)

Combines the RH Riesz-Mellin contour shifts (`T3D_MR_LargeValuesPart3`) with `gram_large_sieve`
to prove:
1. `halasz_integers_rh` (MR16 Lemma 9 under RH, `σ = 5/8`).
2. `halasz_primes_rh` (MR16 Lemma 11 under RH, `σ = 3/4`, saving `1 / log N₁` automatically
   via `vonMangoldt` weighting — zero Selberg sieve!).
3. `prime_inv_sq_sum_le`: Chebyshev `∑_{p ∈ [N₁, N₂]} 1 / p^2 ≤ C * N₂ / (N₁^2 * log N₁)`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real
open OpenAI.PrimeGaps

/-- Conjugate of `(n : ℂ) ^ ((t : ℂ) * I)` equals `(n : ℂ) ^ (-(t : ℂ) * I)` for `n ≥ 1`. -/
private lemma conj_natCast_cpow_mul_I {n : ℕ} (hn : 0 < n) (t : ℝ) :
    starRingEnd ℂ ((n : ℂ) ^ ((t : ℂ) * I)) = (n : ℂ) ^ (-(t : ℂ) * I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    ← Complex.ofReal_log hn_pos.le, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Product `(n : ℂ) ^ (-(t₁ : ℂ) * I) * (n : ℂ) ^ ((t₂ : ℂ) * I) = (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)`. -/
private lemma natCast_cpow_neg_mul_pos {n : ℕ} (hn : 0 < n) (t₁ t₂ : ℝ) :
    (n : ℂ) ^ (-(t₁ : ℂ) * I) * (n : ℂ) ^ ((t₂ : ℂ) * I) = (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I) := by
  rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
  congr 1; push_cast; ring

/-- Helper: sum over `i : Fin (M + 1)` with `i.1 = 0` term zero equals sum over `Finset.Ioc 0 M`. -/
private lemma sum_fin_succ_eq_sum_Ioc {M : ℕ} (f : ℕ → ℂ) (hf0 : f 0 = 0) :
    ∑ i : Fin (M + 1), f i.1 = ∑ n ∈ Finset.Ioc 0 M, f n := by
  rw [Fin.sum_univ_eq_sum_range (fun n => f n) (M + 1)]
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ioc 0 M) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp), hf0, zero_add]

/-- **MR16 Lemma 9 under RH (`halasz_integers_rh`):**
For any `1 ≤ N₁ ≤ N₂`, any coefficients `a : ℕ → ℂ`, any `T ≥ 0`, and any `1`-separated
`𝒯 ⊆ [-T, T]`:
`∑ t ∈ 𝒯, ‖∑ n ∈ Icc N₁ N₂, a n * n^{-it}‖^2 ≤ C₉ * (N₂ + |𝒯| * N₂^{5/8} * (T + 2)^{1/100}) * ∑ n ∈ Icc N₁ N₂, ‖a n‖^2`. -/
theorem halasz_integers_rh (hRH : RiemannHypothesis) :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ (N₁ N₂ : ℕ), 1 ≤ N₁ → N₁ ≤ N₂ →
        ∀ (a : ℕ → ℂ) (T : ℝ), 0 ≤ T →
          ∀ (𝒯 : Finset ℝ),
            (∀ t ∈ 𝒯, |t| ≤ T) →
            (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
            ∑ t ∈ 𝒯, ‖∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
              C₉ * ((N₂ : ℝ) + (𝒯.card : ℝ) * (N₂ : ℝ) ^ (5 / 8 : ℝ) * (T + 2) ^ (1 / 100 : ℝ)) *
                ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hriesz⟩ := rieszSum_one_shift_bound_rh hRH
  refine ⟨40 * C * 2, by positivity, fun N₁ N₂ hN₁ hN₁₂ a T hT 𝒯 h𝒯_bd h𝒯_sep => ?_⟩
  have hN₂ : 1 ≤ N₂ := le_trans hN₁ hN₁₂
  let M : ℕ := 2 * N₂
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N₂)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  let w : ℕ → ℝ := fun n => 1 - (n : ℝ) / (M : ℝ)
  have hw_nn : ∀ n : ℕ, n ≤ M → 0 ≤ w n := fun n hn => by
    dsimp only [w]; linarith [(div_le_one hM_pos).mpr (by exact_mod_cast hn : (n : ℝ) ≤ (M : ℝ))]
  have hw_half : ∀ n : ℕ, n ≤ N₂ → (1 / 2 : ℝ) ≤ w n := fun n hn => by
    dsimp only [w, M]
    have h1 : (n : ℝ) / ((2 * N₂ : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; linarith [show (n : ℝ) ≤ (N₂ : ℝ) by exact_mod_cast hn]
    linarith
  let E := EuclideanSpace ℂ (Fin (M + 1))
  let v : ℝ → E := fun t => WithLp.toLp 2 (fun i : Fin (M + 1) =>
    if i.1 = 0 then 0 else ((Real.sqrt (w i.1) : ℝ) : ℂ) * (i.1 : ℂ) ^ ((t : ℂ) * I))
  let x : E := WithLp.toLp 2 (fun i : Fin (M + 1) =>
    if N₁ ≤ i.1 ∧ i.1 ≤ N₂ then a i.1 / ((Real.sqrt (w i.1) : ℝ) : ℂ) else 0)
  have hinner_x : ∀ t : ℝ, inner ℂ (v t) x = ∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I) := by
    intro t
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have hrew : ∑ i : Fin (M + 1), x i * star (v t i) =
        ∑ i : Fin (M + 1), (if N₁ ≤ i.1 ∧ i.1 ≤ N₂ then a i.1 * (i.1 : ℂ) ^ (-(t : ℂ) * I) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [v, x]
      by_cases hmem : N₁ ≤ i.1 ∧ i.1 ≤ N₂
      · have hi0 : i.1 ≠ 0 := by omega
        have hw_pos : 0 < w i.1 := lt_of_lt_of_le (by norm_num) (hw_half i.1 hmem.2)
        have hsq_ne : ((Real.sqrt (w i.1) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw_pos).ne'
        simp only [hmem, and_self, ↓reduceIte, hi0, star_mul', RCLike.star_def,
          Complex.conj_ofReal, conj_natCast_cpow_mul_I (Nat.pos_of_ne_zero hi0) t]
        field_simp [hsq_ne]
      · simp [hmem]
    rw [hrew, sum_fin_succ_eq_sum_Ioc (fun n => if N₁ ≤ n ∧ n ≤ N₂ then a n * (n : ℂ) ^ (-(t : ℂ) * I) else 0) (by simp; omega)]
    have hsub : Finset.Icc N₁ N₂ ⊆ Finset.Ioc 0 M := fun n hn => by
      have h := Finset.mem_Icc.mp hn; exact Finset.mem_Ioc.mpr ⟨by omega, by dsimp only [M]; omega⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => by simp [Finset.mem_Icc.mp hn]
    · intro n _ hnot; have : ¬ (N₁ ≤ n ∧ n ≤ N₂) := fun h => hnot (Finset.mem_Icc.mpr h); simp [this]
  have hnorm_x : ‖x‖ ^ 2 ≤ 2 * ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrew : ∑ i : Fin (M + 1), ‖x i‖ ^ 2 =
        ∑ i : Fin (M + 1), (if N₁ ≤ i.1 ∧ i.1 ≤ N₂ then ‖a i.1‖ ^ 2 / w i.1 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x]
      by_cases hmem : N₁ ≤ i.1 ∧ i.1 ≤ N₂
      · have hw_pos : 0 < w i.1 := lt_of_lt_of_le (by norm_num) (hw_half i.1 hmem.2)
        simp only [hmem, and_self, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hw_pos.le]
      · simp [hmem]
    rw [hrew]
    have hcast : ∑ i : Fin (M + 1), (if N₁ ≤ i.1 ∧ i.1 ≤ N₂ then ‖a i.1‖ ^ 2 / w i.1 else 0) =
        ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 / w n := by
      rw [Fin.sum_univ_eq_sum_range (fun n => if N₁ ≤ n ∧ n ≤ N₂ then ‖a n‖ ^ 2 / w n else 0) (M + 1)]
      have hsub : Finset.Icc N₁ N₂ ⊆ Finset.range (M + 1) := fun n hn => by
        have h := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by dsimp only [M]; omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => by simp [Finset.mem_Icc.mp hn]
      · intro n _ hnot; have : ¬ (N₁ ≤ n ∧ n ≤ N₂) := fun h => hnot (Finset.mem_Icc.mpr h); simp [this]
    rw [hcast, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hwh := hw_half n (Finset.mem_Icc.mp hn).2
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg ‖a n‖]
  have hgram : ∀ t₁ t₂ : ℝ, inner ℂ (v t₁) (v t₂) =
      rieszSum (fun n => (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) (M : ℝ) := by
    intro t₁ t₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have hrew : ∑ i : Fin (M + 1), v t₂ i * star (v t₁ i) =
        ∑ i : Fin (M + 1), (if i.1 = 0 then 0 else ((w i.1 : ℝ) : ℂ) * (i.1 : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [v]
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · have hwi : 0 ≤ w i.1 := hw_nn i.1 (Nat.lt_succ_iff.mp i.2)
        simp only [hi0, ↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal,
          conj_natCast_cpow_mul_I (Nat.pos_of_ne_zero hi0) t₁]
        have hsq : ((Real.sqrt (w i.1) : ℝ) : ℂ) * ((Real.sqrt (w i.1) : ℝ) : ℂ) = (w i.1 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hwi]
        calc ((Real.sqrt (w i.1) : ℂ) * (i.1 : ℂ) ^ ((t₂ : ℂ) * I)) *
              ((Real.sqrt (w i.1) : ℂ) * (i.1 : ℂ) ^ (-(t₁ : ℂ) * I))
            = ((Real.sqrt (w i.1) : ℂ) * (Real.sqrt (w i.1) : ℂ)) *
                ((i.1 : ℂ) ^ (-(t₁ : ℂ) * I) * (i.1 : ℂ) ^ ((t₂ : ℂ) * I)) := by ring
          _ = (w i.1 : ℂ) * (i.1 : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I) := by
                rw [hsq, natCast_cpow_neg_mul_pos (Nat.pos_of_ne_zero hi0) t₁ t₂]
    rw [hrew, sum_fin_succ_eq_sum_Ioc (fun n => if n = 0 then 0 else ((w n : ℝ) : ℂ) * (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) (by simp)]
    unfold rieszSum
    rw [Nat.floor_natCast M]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    simp only [hn0, ↓reduceIte, w, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_natCast]
    ring
  let B : ℝ := 40 * C * ((N₂ : ℝ) + (𝒯.card : ℝ) * (N₂ : ℝ) ^ (5 / 8 : ℝ) * (T + 2) ^ (1 / 100 : ℝ))
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hrows : ∀ t₁ ∈ 𝒯, (∑ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖) ≤ B := by
    intro t₁ ht₁
    have hpt : ∀ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖ ≤
        C * ((M : ℝ) / (1 + (t₂ - t₁) ^ 2) + (M : ℝ) ^ (5 / 8 : ℝ) * (2 * T + 2) ^ (1 / 100 : ℝ)) := fun t₂ ht₂ => by
      rw [hgram t₁ t₂]
      refine (hriesz (M : ℝ) hM_ge2 (t₁ - t₂)).trans ?_
      have hsq_eq : (t₁ - t₂) ^ 2 = (t₂ - t₁) ^ 2 := by ring
      have habs_le : |t₁ - t₂| ≤ 2 * T := by
        have h1 := h𝒯_bd t₁ ht₁; have h2 := h𝒯_bd t₂ ht₂
        exact (abs_sub t₁ t₂).trans (by linarith)
      have hpow_le : (|t₁ - t₂| + 2) ^ (1 / 100 : ℝ) ≤ (2 * T + 2) ^ (1 / 100 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      rw [hsq_eq]
      gcongr
    calc ∑ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖
        ≤ ∑ t₂ ∈ 𝒯, C * ((M : ℝ) / (1 + (t₂ - t₁) ^ 2) + (M : ℝ) ^ (5 / 8 : ℝ) * (2 * T + 2) ^ (1 / 100 : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = C * ((M : ℝ) * (∑ t₂ ∈ 𝒯, (1 : ℝ) / (1 + (t₂ - t₁) ^ 2)) +
            (𝒯.card : ℝ) * ((M : ℝ) ^ (5 / 8 : ℝ) * (2 * T + 2) ^ (1 / 100 : ℝ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₂ _ => by ring
      _ ≤ C * ((M : ℝ) * 10 + (𝒯.card : ℝ) * ((2 * (N₂ : ℝ) ^ (5 / 8 : ℝ)) * (2 * (T + 2) ^ (1 / 100 : ℝ)))) := by
          have hsep := sum_inv_one_add_sq_well_spaced 𝒯 t₁ h𝒯_sep
          have hM58 : (M : ℝ) ^ (5 / 8 : ℝ) ≤ 2 * (N₂ : ℝ) ^ (5 / 8 : ℝ) := by
            have hMc : (M : ℝ) = 2 * (N₂ : ℝ) := by dsimp only [M]; push_cast; rfl
            rw [hMc, Real.mul_rpow (by norm_num) (Nat.cast_nonneg N₂)]
            exact mul_le_mul_of_nonneg_right
              (by calc (2 : ℝ) ^ (5 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2) (by positivity)
          have hT100 : (2 * T + 2) ^ (1 / 100 : ℝ) ≤ 2 * (T + 2) ^ (1 / 100 : ℝ) := by
            calc (2 * T + 2) ^ (1 / 100 : ℝ) ≤ (2 * (T + 2)) ^ (1 / 100 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
              _ = (2 : ℝ) ^ (1 / 100 : ℝ) * (T + 2) ^ (1 / 100 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
              _ ≤ 2 * (T + 2) ^ (1 / 100 : ℝ) := mul_le_mul_of_nonneg_right
                  (by calc (2 : ℝ) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                      _ = 2 := Real.rpow_one 2) (by positivity)
          exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsep hM_pos.le)
            (mul_le_mul_of_nonneg_left (mul_le_mul hM58 hT100 (by positivity) (by positivity)) (Nat.cast_nonneg _))) hC.le
      _ ≤ B := by
          have hMc : (M : ℝ) = 2 * (N₂ : ℝ) := by dsimp only [M]; push_cast; rfl
          dsimp only [B]; rw [hMc]
          have h1 : 0 ≤ (N₂ : ℝ) := Nat.cast_nonneg N₂
          have h2 : 0 ≤ (𝒯.card : ℝ) * (N₂ : ℝ) ^ (5 / 8 : ℝ) * (T + 2) ^ (1 / 100 : ℝ) := by positivity
          nlinarith [hC]
  have hgs := gram_large_sieve 𝒯 v hB_nn hrows x
  simp_rw [hinner_x] at hgs
  calc ∑ t ∈ 𝒯, ‖∑ n ∈ Finset.Icc N₁ N₂, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
      ≤ B * ‖x‖ ^ 2 := hgs
    _ ≤ B * (2 * ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_x hB_nn
    _ = 40 * C * 2 * ((N₂ : ℝ) + (𝒯.card : ℝ) * (N₂ : ℝ) ^ (5 / 8 : ℝ) * (T + 2) ^ (1 / 100 : ℝ)) *
          ∑ n ∈ Finset.Icc N₁ N₂, ‖a n‖ ^ 2 := by dsimp only [B]; ring

/-- **MR16 Lemma 11 under RH (`halasz_primes_rh`):**
Saves `1 / log N₁` automatically via `vonMangoldt` Gram weighting (zero Selberg sieve!):
for any prime set `S ⊆ Icc N₁ N₂` (`2 ≤ N₁ ≤ N₂`), any `a : ℕ → ℂ`, any `T ≥ 0`, and any
`1`-separated `𝒯 ⊆ [-T, T]`:
`∑ t ∈ 𝒯, ‖∑ p ∈ S, a p * p^{-it}‖^2 ≤ C₁₁ * (N₂ / log N₁ + |𝒯| * N₂^{3/4} * log(T + 2) / log N₁) * ∑ p ∈ S, ‖a p‖^2`. -/
theorem halasz_primes_rh (hRH : RiemannHypothesis) :
    ∃ C₁₁ : ℝ, 0 < C₁₁ ∧
      ∀ (N₁ N₂ : ℕ), 2 ≤ N₁ → N₁ ≤ N₂ →
        ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → S ⊆ Finset.Icc N₁ N₂ →
          ∀ (a : ℕ → ℂ) (T : ℝ), 0 ≤ T →
            ∀ (𝒯 : Finset ℝ),
              (∀ t ∈ 𝒯, |t| ≤ T) →
              (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
              ∑ t ∈ 𝒯, ‖∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
                C₁₁ * ((N₂ : ℝ) / Real.log (N₁ : ℝ) +
                  (𝒯.card : ℝ) * (N₂ : ℝ) ^ (3 / 4 : ℝ) * Real.log (T + 2) / Real.log (N₁ : ℝ)) *
                  ∑ p ∈ S, ‖a p‖ ^ 2 := by
  obtain ⟨C, hC, hriesz⟩ := rieszSum_vonMangoldt_shift_bound_rh hRH
  refine ⟨40 * C * 2, by positivity, fun N₁ N₂ hN₁ hN₁₂ S hS_pr hS_sub a T hT 𝒯 h𝒯_bd h𝒯_sep => ?_⟩
  have hlogN1_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  let M : ℕ := 2 * N₂
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N₂)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  let w : ℕ → ℝ := fun n => 1 - (n : ℝ) / (M : ℝ)
  have hw_nn : ∀ n : ℕ, n ≤ M → 0 ≤ w n := fun n hn => by
    dsimp only [w]; linarith [(div_le_one hM_pos).mpr (by exact_mod_cast hn : (n : ℝ) ≤ (M : ℝ))]
  have hw_half : ∀ n : ℕ, n ≤ N₂ → (1 / 2 : ℝ) ≤ w n := fun n hn => by
    dsimp only [w, M]
    have h1 : (n : ℝ) / ((2 * N₂ : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; linarith [show (n : ℝ) ≤ (N₂ : ℝ) by exact_mod_cast hn]
    linarith
  let E := EuclideanSpace ℂ (Fin (M + 1))
  let v : ℝ → E := fun t => WithLp.toLp 2 (fun i : Fin (M + 1) =>
    if i.1 = 0 then 0 else
      ((Real.sqrt (ArithmeticFunction.vonMangoldt i.1 * w i.1) : ℝ) : ℂ) * (i.1 : ℂ) ^ ((t : ℂ) * I))
  let x : E := WithLp.toLp 2 (fun i : Fin (M + 1) =>
    if i.1 ∈ S then a i.1 / ((Real.sqrt (Real.log (i.1 : ℝ) * w i.1) : ℝ) : ℂ) else 0)
  have hinner_x : ∀ t : ℝ, inner ℂ (v t) x = ∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I) := by
    intro t
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have hrew : ∑ i : Fin (M + 1), x i * star (v t i) =
        ∑ i : Fin (M + 1), (if i.1 ∈ S then a i.1 * (i.1 : ℂ) ^ (-(t : ℂ) * I) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [v, x]
      by_cases hmem : i.1 ∈ S
      · have hpr : i.1.Prime := hS_pr i.1 hmem
        have hIcc := Finset.mem_Icc.mp (hS_sub hmem)
        have hi0 : i.1 ≠ 0 := hpr.ne_zero
        have hΛ : ArithmeticFunction.vonMangoldt i.1 = Real.log (i.1 : ℝ) :=
          ArithmeticFunction.vonMangoldt_apply_prime hpr
        have hlogp : 0 < Real.log (i.1 : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
        have hw_pos : 0 < w i.1 := lt_of_lt_of_le (by norm_num) (hw_half i.1 hIcc.2)
        have hsq_ne : ((Real.sqrt (Real.log (i.1 : ℝ) * w i.1) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hlogp hw_pos)).ne'
        simp only [hmem, ↓reduceIte, hi0, hΛ, star_mul', RCLike.star_def,
          Complex.conj_ofReal, conj_natCast_cpow_mul_I (Nat.pos_of_ne_zero hi0) t]
        field_simp [hsq_ne]
      · simp [hmem]
    rw [hrew, sum_fin_succ_eq_sum_Ioc (fun n => if n ∈ S then a n * (n : ℂ) ^ (-(t : ℂ) * I) else 0) (by
      have h0 : 0 ∉ S := fun h => (hS_pr 0 h).ne_zero rfl
      simp [h0])]
    have hsub : S ⊆ Finset.Ioc 0 M := fun p hp => by
      have h := Finset.mem_Icc.mp (hS_sub hp); exact Finset.mem_Ioc.mpr ⟨by omega, by dsimp only [M]; omega⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => by simp [hp]
    · intro n _ hnot; simp [hnot]
  have hnorm_x : ‖x‖ ^ 2 ≤ (2 / Real.log (N₁ : ℝ)) * ∑ p ∈ S, ‖a p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrew : ∑ i : Fin (M + 1), ‖x i‖ ^ 2 =
        ∑ i : Fin (M + 1), (if i.1 ∈ S then ‖a i.1‖ ^ 2 / (Real.log (i.1 : ℝ) * w i.1) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x]
      by_cases hmem : i.1 ∈ S
      · have hpr : i.1.Prime := hS_pr i.1 hmem
        have hIcc := Finset.mem_Icc.mp (hS_sub hmem)
        have hlogp : 0 < Real.log (i.1 : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
        have hw_pos : 0 < w i.1 := lt_of_lt_of_le (by norm_num) (hw_half i.1 hIcc.2)
        simp only [hmem, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (mul_pos hlogp hw_pos).le]
      · simp [hmem]
    rw [hrew]
    have hcast : ∑ i : Fin (M + 1), (if i.1 ∈ S then ‖a i.1‖ ^ 2 / (Real.log (i.1 : ℝ) * w i.1) else 0) =
        ∑ p ∈ S, ‖a p‖ ^ 2 / (Real.log (p : ℝ) * w p) := by
      rw [Fin.sum_univ_eq_sum_range (fun n => if n ∈ S then ‖a n‖ ^ 2 / (Real.log (n : ℝ) * w n) else 0) (M + 1)]
      have hsub : S ⊆ Finset.range (M + 1) := fun p hp => by
        have h := Finset.mem_Icc.mp (hS_sub hp); exact Finset.mem_range.mpr (by dsimp only [M]; omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => by simp [hp]
      · intro n _ hnot; simp [hnot]
    rw [hcast, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hIcc := Finset.mem_Icc.mp (hS_sub hp)
    have hwh := hw_half p hIcc.2
    have hlog_ge : Real.log (N₁ : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N₁)) (by exact_mod_cast hIcc.1)
    have hden_ge : (1 / 2 : ℝ) * Real.log (N₁ : ℝ) ≤ Real.log (p : ℝ) * w p := by
      nlinarith [hlogN1_pos]
    calc ‖a p‖ ^ 2 / (Real.log (p : ℝ) * w p)
        ≤ ‖a p‖ ^ 2 / ((1 / 2 : ℝ) * Real.log (N₁ : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge
      _ = (2 / Real.log (N₁ : ℝ)) * ‖a p‖ ^ 2 := by ring
  have hgram : ∀ t₁ t₂ : ℝ, inner ℂ (v t₁) (v t₂) =
      rieszSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) (M : ℝ) := by
    intro t₁ t₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have hrew : ∑ i : Fin (M + 1), v t₂ i * star (v t₁ i) =
        ∑ i : Fin (M + 1), (if i.1 = 0 then 0 else
          ((ArithmeticFunction.vonMangoldt i.1 * w i.1 : ℝ) : ℂ) * (i.1 : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [v]
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · have hprod_nn : 0 ≤ ArithmeticFunction.vonMangoldt i.1 * w i.1 :=
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hw_nn i.1 (Nat.lt_succ_iff.mp i.2))
        simp only [hi0, ↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal,
          conj_natCast_cpow_mul_I (Nat.pos_of_ne_zero hi0) t₁]
        have hsq : ((Real.sqrt (ArithmeticFunction.vonMangoldt i.1 * w i.1) : ℝ) : ℂ) *
              ((Real.sqrt (ArithmeticFunction.vonMangoldt i.1 * w i.1) : ℝ) : ℂ) =
            ((ArithmeticFunction.vonMangoldt i.1 * w i.1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hprod_nn]
        calc ((Real.sqrt (ArithmeticFunction.vonMangoldt i.1 * w i.1) : ℂ) * (i.1 : ℂ) ^ ((t₂ : ℂ) * I)) *
              ((Real.sqrt (ArithmeticFunction.vonMangoldt i.1 * w i.1) : ℂ) * (i.1 : ℂ) ^ (-(t₁ : ℂ) * I))
            = ((Real.sqrt (ArithmeticFunction.vonMangoldt i.1 * w i.1) : ℂ) *
                (Real.sqrt (ArithmeticFunction.vonMangoldt i.1 * w i.1) : ℂ)) *
                ((i.1 : ℂ) ^ (-(t₁ : ℂ) * I) * (i.1 : ℂ) ^ ((t₂ : ℂ) * I)) := by ring
          _ = ((ArithmeticFunction.vonMangoldt i.1 * w i.1 : ℝ) : ℂ) * (i.1 : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I) := by
                rw [hsq, natCast_cpow_neg_mul_pos (Nat.pos_of_ne_zero hi0) t₁ t₂]
    rw [hrew, sum_fin_succ_eq_sum_Ioc (fun n => if n = 0 then 0 else
      ((ArithmeticFunction.vonMangoldt n * w n : ℝ) : ℂ) * (n : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) (by simp)]
    unfold rieszSum
    rw [Nat.floor_natCast M]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    simp only [hn0, ↓reduceIte, w, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  let B : ℝ := 40 * C * ((N₂ : ℝ) + (𝒯.card : ℝ) * (N₂ : ℝ) ^ (3 / 4 : ℝ) * Real.log (T + 2))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have hlogT : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    positivity
  have hrows : ∀ t₁ ∈ 𝒯, (∑ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖) ≤ B := by
    intro t₁ ht₁
    have hpt : ∀ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖ ≤
        C * ((M : ℝ) / (1 + (t₂ - t₁) ^ 2) + (M : ℝ) ^ (3 / 4 : ℝ) * Real.log (2 * (T + 2))) := fun t₂ ht₂ => by
      rw [hgram t₁ t₂]
      refine (hriesz (M : ℝ) hM_ge2 (t₁ - t₂)).trans ?_
      have hsq_eq : (t₁ - t₂) ^ 2 = (t₂ - t₁) ^ 2 := by ring
      have habs_le : |t₁ - t₂| ≤ 2 * T := (abs_sub t₁ t₂).trans (by linarith [h𝒯_bd t₁ ht₁, h𝒯_bd t₂ ht₂])
      have hlog_le : Real.log (|t₁ - t₂| + 2) ≤ Real.log (2 * (T + 2)) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [hsq_eq]
      gcongr
    calc ∑ t₂ ∈ 𝒯, ‖inner ℂ (v t₁) (v t₂)‖
        ≤ ∑ t₂ ∈ 𝒯, C * ((M : ℝ) / (1 + (t₂ - t₁) ^ 2) + (M : ℝ) ^ (3 / 4 : ℝ) * Real.log (2 * (T + 2))) :=
          Finset.sum_le_sum hpt
      _ = C * ((M : ℝ) * (∑ t₂ ∈ 𝒯, (1 : ℝ) / (1 + (t₂ - t₁) ^ 2)) +
            (𝒯.card : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * Real.log (2 * (T + 2)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₂ _ => by ring
      _ ≤ C * ((M : ℝ) * 10 + (𝒯.card : ℝ) * ((2 * (N₂ : ℝ) ^ (3 / 4 : ℝ)) * (2 * Real.log (T + 2)))) := by
          have hsep := sum_inv_one_add_sq_well_spaced 𝒯 t₁ h𝒯_sep
          have hM34 : (M : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (N₂ : ℝ) ^ (3 / 4 : ℝ) := by
            have hMc : (M : ℝ) = 2 * (N₂ : ℝ) := by dsimp only [M]; push_cast; rfl
            rw [hMc, Real.mul_rpow (by norm_num) (Nat.cast_nonneg N₂)]
            exact mul_le_mul_of_nonneg_right
              (by calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2) (by positivity)
          have hlog2 : Real.log (2 * (T + 2)) ≤ 2 * Real.log (T + 2) := by
            rw [Real.log_mul (by norm_num) (by positivity)]
            have hle : Real.log 2 ≤ Real.log (T + 2) := Real.log_le_log (by norm_num) (by linarith)
            linarith
          have hlog2_nn : 0 ≤ Real.log (2 * (T + 2)) := Real.log_nonneg (by linarith)
          exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsep hM_pos.le)
            (mul_le_mul_of_nonneg_left (mul_le_mul hM34 hlog2 hlog2_nn (by positivity)) (Nat.cast_nonneg _))) hC.le
      _ ≤ B := by
          have hMc : (M : ℝ) = 2 * (N₂ : ℝ) := by dsimp only [M]; push_cast; rfl
          dsimp only [B]; rw [hMc]
          have h1 : 0 ≤ (N₂ : ℝ) := Nat.cast_nonneg N₂
          have h2 : 0 ≤ (𝒯.card : ℝ) * (N₂ : ℝ) ^ (3 / 4 : ℝ) * Real.log (T + 2) :=
            mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
          nlinarith [hC]
  have hgs := gram_large_sieve 𝒯 v hB_nn hrows x
  simp_rw [hinner_x] at hgs
  calc ∑ t ∈ 𝒯, ‖∑ p ∈ S, a p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
      ≤ B * ‖x‖ ^ 2 := hgs
    _ ≤ B * ((2 / Real.log (N₁ : ℝ)) * ∑ p ∈ S, ‖a p‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_x hB_nn
    _ = 40 * C * 2 * ((N₂ : ℝ) / Real.log (N₁ : ℝ) +
          (𝒯.card : ℝ) * (N₂ : ℝ) ^ (3 / 4 : ℝ) * Real.log (T + 2) / Real.log (N₁ : ℝ)) *
          ∑ p ∈ S, ‖a p‖ ^ 2 := by dsimp only [B]; ring

/-- Elementary Chebyshev prime `L²` weight bound:
`∑_{p ∈ [N₁, N₂]} 1 / p^2 ≤ (Real.log 4 + 4) * N₂ / (N₁^2 * log N₁)` for `2 ≤ N₁ ≤ N₂`. -/
lemma prime_inv_sq_sum_le {N₁ N₂ : ℕ} (hN₁ : 2 ≤ N₁) (_hN₁₂ : N₁ ≤ N₂) :
    ∑ p ∈ (Finset.Icc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      (Real.log 4 + 4) * (N₂ : ℝ) / ((N₁ : ℝ) ^ 2 * Real.log (N₁ : ℝ)) := by
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hlogN1_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  have hden_pos : 0 < (N₁ : ℝ) ^ 2 * Real.log (N₁ : ℝ) := by positivity
  have hstep1 : ∑ p ∈ (Finset.Icc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      (1 / ((N₁ : ℝ) ^ 2 * Real.log (N₁ : ℝ))) *
        ∑ p ∈ (Finset.Icc N₁ N₂).filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, one_div_mul_eq_div]
    have hp_ge : (N₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hIcc.1
    have hlog_ge : Real.log (N₁ : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hN1_pos hp_ge
    have hsq_ge : (N₁ : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ hN1_pos.le hp_ge 2
    rw [div_le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le hN1_pos hp_ge)) hden_pos, one_mul]
    nlinarith [hlogN1_pos, sq_nonneg (N₁ : ℝ)]
  have hsub : (Finset.Icc N₁ N₂).filter Nat.Prime ⊆ Finset.Icc 0 N₂ := fun p hp => by
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  have hstep2 : ∑ p ∈ (Finset.Icc N₁ N₂).filter Nat.Prime, ArithmeticFunction.vonMangoldt p ≤
      Chebyshev.psi (N₂ : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast N₂]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hcheb := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) N₂)
  calc ∑ p ∈ (Finset.Icc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ (1 / ((N₁ : ℝ) ^ 2 * Real.log (N₁ : ℝ))) * ((Real.log 4 + 4) * (N₂ : ℝ)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hcheb) (by positivity))
    _ = (Real.log 4 + 4) * (N₂ : ℝ) / ((N₁ : ℝ) ^ 2 * Real.log (N₁ : ℝ)) := by ring

/-- Non-vacuity witness for `T3D_MR_LargeValues`. -/
example : ∑ p ∈ (Finset.Icc 2 5).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
    (Real.log 4 + 4) * (5 : ℝ) / ((2 : ℝ) ^ 2 * Real.log (2 : ℝ)) :=
  prime_inv_sq_sum_le (by omega) (by omega)

end HardGapBarrier1.ShellLowerBound
