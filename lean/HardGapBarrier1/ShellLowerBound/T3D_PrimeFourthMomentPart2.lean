/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_PrimeFourthMoment
import HardGapBarrier1.ShellLowerBound.T3D_TotientSecondMoment

set_option autoImplicit false

/-!
# Track 3D — Prime Fourth Moment & Tao15 Lemma 3.7 Part 2 (`T3D_PrimeFourthMomentPart2`)

Completes Tao's 2015 prime-restriction fourth-moment estimate (arXiv:1509.05422, Lemma 3.7):
1. `goldbach_pair_count_le`: `#{p ∈ P_set : p ≤ m ∧ m - p ∈ P_set} ≤ 256 * (m / φ(m)) * N / (log N)²`.
2. `prime_fourth_moment_bound`: discrete Parseval fourth-moment bound
   `∑ k < H, ‖∑ p ∈ P_H, (c p / p) bvExp(k p / H)‖⁴ ≤ 16 * 256² * exp 16 / (δ * (log (δ H))⁴)`.
3. `card_large_prime_exp_sum_le` (Tao15 Lemma 3.7):
   `#{ξ < H : η / log H ≤ ‖S_H(-r ξ / H)‖} ≤ 256 * 256² * exp 16 * r / (δ * η⁴)`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real
open OpenAI.PrimeGaps
open Foundations.LibANTGL1

/-- **Goldbach Pair Count Upper Bound (`goldbach_pair_count_le`):**
If `N ≥ 64`, `m ≥ 2` is even, and `P_set` consists of primes `p` with `⌊(N : ℝ)^(1/3)⌋₊ < p ≤ N`,
then `#{p ∈ P_set : p ≤ m ∧ m - p ∈ P_set} ≤ 256 * (m / φ(m)) * N / (log N)²`. -/
theorem goldbach_pair_count_le {N m : ℕ} (hN : 64 ≤ N) (hm : Even m) (hm_pos : 0 < m)
    (P_set : Finset ℕ)
    (hP : ∀ p ∈ P_set, p.Prime ∧ ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p ∧ p ≤ N) :
    ((P_set.filter (fun p => p ≤ m ∧ m - p ∈ P_set)).card : ℝ) ≤
      256 * ((m : ℝ) / (m.totient : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  set Q : ℕ := ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN64 : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN13_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h64 : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
      have : (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h64]; exact Real.rpow_le_rpow (by norm_num) hN64 (by norm_num)
  have hQ_ge4 : 4 ≤ Q := Nat.le_floor hN13_ge4
  have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hQ_gt : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (Q : ℝ) := by
    set x : ℝ := (N : ℝ) ^ (1 / 12 : ℝ)
    have hx_pos : 0 < x := by positivity
    have hx_sq : (2 : ℝ) ≤ x ^ 2 := by
      have h1 : x ^ 2 = (N : ℝ) ^ (1 / 6 : ℝ) := by
        dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      have h64 : (64 : ℝ) ^ (1 / 6 : ℝ) = 2 := by
        have : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h1, ← h64]; exact Real.rpow_le_rpow (by norm_num) hN64 (by norm_num)
    have hx3 : x ^ 3 = (N : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    have hx4 : x ^ 4 = (N : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    have hdiff : 1 ≤ x ^ 4 - x ^ 3 := by
      have h1 : (4 : ℝ) ≤ x ^ 4 := by
        have : x ^ 4 = (x ^ 2) ^ 2 := by ring
        rw [this]; nlinarith
      have hx_ge : (1 : ℝ) ≤ x := by nlinarith
      have h2 : (3 / 2 : ℝ) ≤ x + 1 := by nlinarith
      -- `x^4 - x^3 = x^2 * x * (x - 1)`; check `(x^2 - 2) ≥ 0` ⇒ `x ≥ 7/5`
      have hx75 : (7 / 5 : ℝ) ≤ x := by nlinarith [sq_nonneg (x - 7 / 5)]
      have h3 : (2 / 5 : ℝ) ≤ x - 1 := by linarith
      have hx3_ge : (14 / 5 : ℝ) ≤ x ^ 3 := by nlinarith
      nlinarith [show x ^ 4 - x ^ 3 = x ^ 3 * (x - 1) by ring]
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 3 : ℝ))
    linarith [hx3, hx4]
  have hlogQ_ge : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Q : ℝ) := by
    calc (1 / 4 : ℝ) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [Real.log_rpow hN_pos]
      _ ≤ Real.log (Q : ℝ) := Real.log_le_log (by positivity) hQ_gt
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  set A : Finset ℕ := P_set.filter (fun p => p ≤ m ∧ m - p ∈ P_set)
  have hA_sub : A ⊆ Finset.Ioc 0 (0 + N) := fun p hp => by
    have hP_p := hP p (Finset.mem_filter.mp hp).1
    exact Finset.mem_Ioc.mpr ⟨hP_p.1.pos, by omega⟩
  have havoid : ∀ q, q.Prime → q ≤ Q → ∀ p ∈ A, p % q ∉ bad2 m q := fun q hq hqQ p hp => by
    have ⟨hpP, hpm, hmpP⟩ := Finset.mem_filter.mp hp
    have ⟨hp_pr, hp_gtQ, _⟩ := hP p hpP
    have ⟨hmp_pr, hmp_gtQ, _⟩ := hP (m - p) hmpP
    intro hmem
    unfold bad2 at hmem
    rcases Finset.mem_insert.mp hmem with h0 | h2
    · have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
      have hle : q ≤ p := Nat.le_of_dvd hp_pr.pos hdvd
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hdvd
      omega
    · have hmod : p % q = m % q := Finset.mem_singleton.mp h2
      have hdvd : q ∣ (m - p) := (Nat.modEq_iff_dvd' hpm).mp hmod
      have heq : q = m - p := (Nat.prime_dvd_prime_iff_eq hq hmp_pr).mp hdvd
      omega
  have hls := large_sieve_squarefree_avoid 0 N Q (by omega) A hA_sub (bad2 m)
    (fun q hq _ => (bad2_props hm hq).1)
    (fun q hq _ => (bad2_props hm hq).2.2)
    havoid
  have hL_ge := lower_bound_L_two_class hm hm_pos (by omega : 1 ≤ Q)
  have hL_ge2 : (1 / 64 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
      ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ d.primeFactors, ((bad2 m p).card : ℝ) / ((p - (bad2 m p).card : ℕ) : ℝ) := by
    have hsq : ((1 / 4 : ℝ) * Real.log (N : ℝ)) ^ 2 ≤ (Real.log (Q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogQ_ge 2
    have htot_nn : 0 ≤ (m.totient : ℝ) / (m : ℝ) := by positivity
    calc (1 / 64 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) * (Real.log (N : ℝ)) ^ 2
        = (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) * ((1 / 4 : ℝ) * Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) * (Real.log (Q : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ _ := hL_ge
  have hhar_le : (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) ≤ 3 * (N : ℝ) := by
    have hQ2_pos : 1 ≤ Q ^ 2 := by nlinarith
    have hh1 : (harmonic (Q ^ 2) : ℝ) ≤ 1 + Real.log ((Q ^ 2 : ℕ) : ℝ) := harmonic_le_one_add_log hQ2_pos
    have hQ2_le : ((Q ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Nat.cast_pow]
      calc (Q : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
        _ = (N : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    have hlog_le : 1 + Real.log ((Q ^ 2 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : Real.log ((Q ^ 2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hQ2_pos) (hQ2_le.trans (by
          calc (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _))
      have h2 : Real.log (N : ℝ) = 3 * Real.log ((N : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [Real.log_rpow hN_pos]; ring
      have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ) ^ (1 / 3 : ℝ))
      linarith
    calc (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)
        ≤ (N : ℝ) ^ (2 / 3 : ℝ) * (3 * (N : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul (by simpa [Nat.cast_pow] using hQ2_le) (hh1.trans hlog_le)
            (by exact_mod_cast (show (0 : ℚ) ≤ harmonic (Q ^ 2) by unfold harmonic; positivity)) (by positivity)
      _ = 3 * ((N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = 3 * (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hprod_le : (1 / 64 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) * (Real.log (N : ℝ)) ^ 2 * (A.card : ℝ) ≤
      4 * (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hL_ge2 (Nat.cast_nonneg A.card)
    linarith [h1.trans hls, hhar_le]
  have htot_pos : (0 : ℝ) < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hden_pos : 0 < (1 / 64 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by positivity
  calc (A.card : ℝ) ≤ (4 * (N : ℝ)) / ((1 / 64 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) * (Real.log (N : ℝ)) ^ 2) :=
        (le_div_iff₀' hden_pos).mpr hprod_le
    _ = 256 * ((m : ℝ) / (m.totient : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
        field_simp [htot_pos.ne', hm_rpos.ne', hlogN_pos.ne']; ring

/-- **Prime Fourth Moment Bound (`prime_fourth_moment_bound`):**
For `H ≥ 1`, `δ ∈ (0, 1/8]` with `64 ≤ δ * H`, `P_H = primes in [⌈δ H⌉₊, ⌊2 δ H⌋₊]`,
and any `c : ℕ → ℂ` with `‖c p‖ ≤ 1`:
`∑ k ∈ Finset.range H, ‖∑ p ∈ P_H, (c p / p) * bvExp(k * p / H)‖⁴ ≤ 16 * 256² * exp 16 / (δ * (log (δ H))⁴)`. -/
theorem prime_fourth_moment_bound {H : ℕ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    (hδH : 64 ≤ δ * (H : ℝ)) (c : ℕ → ℂ)
    (hc : ∀ p ∈ (Finset.Icc ⌈δ * (H : ℝ)⌉₊ ⌊2 * δ * (H : ℝ)⌋₊).filter Nat.Prime, ‖c p‖ ≤ 1) :
    let P_H := (Finset.Icc ⌈δ * (H : ℝ)⌉₊ ⌊2 * δ * (H : ℝ)⌋₊).filter Nat.Prime
    ∑ k ∈ Finset.range H,
        ‖∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp (((k : ℝ) * (p : ℝ)) / (H : ℝ))‖ ^ 4 ≤
      16 * 256 ^ 2 * Real.exp 16 / (δ * (Real.log (δ * (H : ℝ))) ^ 4) := by
  intro P_H
  have hH_pos : 0 < H := by
    by_contra h0
    have hHz : H = 0 := by omega
    subst hHz; simp at hδH; linarith
  have hHr_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
  set N : ℕ := ⌊2 * δ * (H : ℝ)⌋₊
  have hN_ge128 : 128 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hN_le : (N : ℝ) ≤ 2 * δ * (H : ℝ) := Nat.floor_le (by positivity)
  have h2N_lt_H : 2 * N < H := by
    have : (2 * N : ℝ) ≤ 4 * δ * (H : ℝ) := by linarith
    have h4δ : 4 * δ * (H : ℝ) ≤ (1 / 2 : ℝ) * (H : ℝ) := by nlinarith
    have : ((2 * N : ℕ) : ℝ) < (H : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hP_props : ∀ p ∈ P_H, p.Prime ∧ ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p ∧ p ≤ N := fun p hp => by
    have ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    have hp_ge : δ * (H : ℝ) ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlo)
    have hQ_lt : (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) < (p : ℝ) := by
      have h1 : (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have h2 : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
      have h3 : (N : ℝ) < (δ * (H : ℝ)) ^ 3 := by
        have hsq : 64 * 64 ≤ (δ * (H : ℝ)) ^ 2 := by nlinarith
        nlinarith [hδH, hN_le, hsq]
      have h4 : (N : ℝ) ^ (1 / 3 : ℝ) < δ * (H : ℝ) := by
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ (by positivity) hge 3
        linarith
      linarith
    exact ⟨hpr, by exact_mod_cast hQ_lt, hhi⟩
  -- Rewrite `S(k/H)^2` as `∑ m ∈ Icc 1 (2 * N), w m * bvExp(k * m / H)`
  let w : ℕ → ℂ := fun m =>
    ∑ p ∈ P_H.filter (fun p => p ≤ m ∧ m - p ∈ P_H), (c p / (p : ℂ)) * (c (m - p) / ((m - p : ℕ) : ℂ))
  have hsq_eq : ∀ k : ℕ,
      (∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp (((k : ℝ) * (p : ℝ)) / (H : ℝ))) ^ 2 =
        ∑ m ∈ Finset.Icc 1 (2 * N), w m * bvExp (((k : ℝ) * (m : ℝ)) / (H : ℝ)) := fun k => by
    rw [sq, Finset.sum_mul]
    have hprod : ∑ p₁ ∈ P_H, (c p₁ / (p₁ : ℂ)) * bvExp (((k : ℝ) * (p₁ : ℝ)) / (H : ℝ)) *
          (∑ p₂ ∈ P_H, (c p₂ / (p₂ : ℂ)) * bvExp (((k : ℝ) * (p₂ : ℝ)) / (H : ℝ))) =
        ∑ p ∈ P_H ×ˢ P_H, ((c p.1 / (p.1 : ℂ)) * (c p.2 / (p.2 : ℂ))) *
          bvExp (((k : ℝ) * ((p.1 + p.2 : ℕ) : ℝ)) / (H : ℝ)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => ?_
      have harg : ((k : ℝ) * (p₁ : ℝ)) / (H : ℝ) + ((k : ℝ) * (p₂ : ℝ)) / (H : ℝ) =
          ((k : ℝ) * ((p₁ + p₂ : ℕ) : ℝ)) / (H : ℝ) := by push_cast; ring
      calc (c p₁ / (p₁ : ℂ)) * bvExp (((k : ℝ) * (p₁ : ℝ)) / (H : ℝ)) *
            ((c p₂ / (p₂ : ℂ)) * bvExp (((k : ℝ) * (p₂ : ℝ)) / (H : ℝ)))
          = ((c p₁ / (p₁ : ℂ)) * (c p₂ / (p₂ : ℂ))) *
              (bvExp (((k : ℝ) * (p₁ : ℝ)) / (H : ℝ)) * bvExp (((k : ℝ) * (p₂ : ℝ)) / (H : ℝ))) := by ring
        _ = _ := by rw [← bvExp_add, harg]
    rw [hprod]
    have hmaps : ∀ p ∈ P_H ×ˢ P_H, p.1 + p.2 ∈ Finset.Icc 1 (2 * N) := by
      rintro ⟨p₁, p₂⟩ hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have hp1 := hP_props p₁ h1; have hp2 := hP_props p₂ h2
      exact Finset.mem_Icc.mpr ⟨by have := hp1.1.pos; omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [w]; rw [Finset.sum_mul]
    refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
    · rintro ⟨p₁, p₂⟩ hp
      have ⟨hprod, hsum⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      have hm12 : m - p₁ = p₂ := by omega
      exact Finset.mem_filter.mpr ⟨h1, by omega, by simpa [hm12] using h2⟩
    · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      dsimp only at heq
      have hs1 := (Finset.mem_filter.mp h1).2
      have hs2 := (Finset.mem_filter.mp h2).2
      exact Prod.ext heq (by omega)
    · intro p₁ hp₁
      have ⟨h1, hle, h2⟩ := Finset.mem_filter.mp hp₁
      exact ⟨(p₁, m - p₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, by omega⟩, rfl⟩
    · rintro ⟨p₁, p₂⟩ hp
      have hsum : p₁ + p₂ = m := (Finset.mem_filter.mp hp).2
      have hsub : m - p₁ = p₂ := by omega
      rw [hsum, hsub]
  -- Discrete Parseval on `Finset.range H` for `m ∈ Icc 1 (2 * N)` (since `2 * N < H`, no wraparound!)
  have hparseval : ∑ k ∈ Finset.range H,
        ‖∑ m ∈ Finset.Icc 1 (2 * N), w m * bvExp (((k : ℝ) * (m : ℝ)) / (H : ℝ))‖ ^ 2 =
      (H : ℝ) * ∑ m ∈ Finset.Icc 1 (2 * N), ‖w m‖ ^ 2 := by
    have hcomplex : ((∑ k ∈ Finset.range H,
          ‖∑ m ∈ Finset.Icc 1 (2 * N), w m * bvExp (((k : ℝ) * (m : ℝ)) / (H : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        (((H : ℝ) * ∑ m ∈ Finset.Icc 1 (2 * N), ‖w m‖ ^ 2 : ℝ) : ℂ) := by
      have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
      simp_rw [hsq]
      have hlhs : ∑ k ∈ Finset.range H,
            (∑ m₁ ∈ Finset.Icc 1 (2 * N), w m₁ * bvExp (((k : ℝ) * (m₁ : ℝ)) / (H : ℝ))) *
              starRingEnd ℂ (∑ m₂ ∈ Finset.Icc 1 (2 * N), w m₂ * bvExp (((k : ℝ) * (m₂ : ℝ)) / (H : ℝ))) =
          ∑ m₁ ∈ Finset.Icc 1 (2 * N), ∑ m₂ ∈ Finset.Icc 1 (2 * N),
            w m₁ * starRingEnd ℂ (w m₂) *
              ∑ k ∈ Finset.range H, bvExp ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * ((k : ℝ) / (H : ℝ))) := by
        have hinner : ∀ k ∈ Finset.range H,
            (∑ m₁ ∈ Finset.Icc 1 (2 * N), w m₁ * bvExp (((k : ℝ) * (m₁ : ℝ)) / (H : ℝ))) *
              starRingEnd ℂ (∑ m₂ ∈ Finset.Icc 1 (2 * N), w m₂ * bvExp (((k : ℝ) * (m₂ : ℝ)) / (H : ℝ))) =
            ∑ m₁ ∈ Finset.Icc 1 (2 * N), ∑ m₂ ∈ Finset.Icc 1 (2 * N),
              w m₁ * starRingEnd ℂ (w m₂) *
                bvExp ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * ((k : ℝ) / (H : ℝ))) := fun k _ => by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₂ _ => ?_
          rw [map_mul]
          have hconj : starRingEnd ℂ (bvExp (((k : ℝ) * (m₂ : ℝ)) / (H : ℝ))) =
              bvExp (-(((k : ℝ) * (m₂ : ℝ)) / (H : ℝ))) := by
            unfold bvExp; rw [← Complex.exp_conj]; congr 1
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
          rw [hconj, show w m₁ * bvExp (((k : ℝ) * (m₁ : ℝ)) / (H : ℝ)) *
                (starRingEnd ℂ (w m₂) * bvExp (-(((k : ℝ) * (m₂ : ℝ)) / (H : ℝ)))) =
              w m₁ * starRingEnd ℂ (w m₂) *
                (bvExp (((k : ℝ) * (m₁ : ℝ)) / (H : ℝ)) * bvExp (-(((k : ℝ) * (m₂ : ℝ)) / (H : ℝ)))) by ring,
            ← bvExp_add]
          congr 2; push_cast; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₂ _ => (Finset.mul_sum _ _ _).symm
      rw [hlhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
      have hterm : ∀ m₂ ∈ Finset.Icc 1 (2 * N),
          w m₁ * starRingEnd ℂ (w m₂) *
              ∑ k ∈ Finset.range H, bvExp ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * ((k : ℝ) / (H : ℝ))) =
            if m₂ = m₁ then (H : ℂ) * (w m₁ * starRingEnd ℂ (w m₁)) else 0 := fun m₂ hm₂ => by
        rw [sum_bvExp_range_eq hH_pos ((m₁ : ℤ) - (m₂ : ℤ))]
        have hI1 := Finset.mem_Icc.mp hm₁; have hI2 := Finset.mem_Icc.mp hm₂
        have hiff : (H : ℤ) ∣ ((m₁ : ℤ) - (m₂ : ℤ)) ↔ m₂ = m₁ := by
          constructor
          · rintro ⟨q, hq⟩
            have hlt : |(m₁ : ℤ) - (m₂ : ℤ)| < (H : ℤ) := by
              rw [abs_lt]; constructor <;> omega
            have hq0 : q = 0 := by
              by_contra hqne
              have h1 : (H : ℤ) ≤ |(H : ℤ) * q| := by
                rw [abs_mul, abs_of_pos (by exact_mod_cast hH_pos)]
                have : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
                nlinarith
              rw [← hq] at h1; omega
            subst hq0; omega
          · rintro rfl; simp
        by_cases heq : m₂ = m₁
        · subst heq; simp only [hiff, ↓reduceIte]; ring
        · simp only [hiff, heq, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 (2 * N)) m₁]
      simp only [hm₁, ↓reduceIte]
    exact_mod_cast hcomplex
  -- Bound `‖w m‖` for each `m ∈ Icc 1 (2 * N)`
  have hw_bd : ∀ m ∈ Finset.Icc 1 (2 * N),
      ‖w m‖ ^ 2 ≤ (256 * ((m : ℝ) / (m.totient : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ 2 /
        (δ * (H : ℝ)) ^ 4 := fun m hm => by
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
    have hnorm : ‖w m‖ ≤ ((P_H.filter (fun p => p ≤ m ∧ m - p ∈ P_H)).card : ℝ) / (δ * (H : ℝ)) ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ p ∈ P_H.filter (fun p => p ≤ m ∧ m - p ∈ P_H),
          ‖(c p / (p : ℂ)) * (c (m - p) / ((m - p : ℕ) : ℂ))‖ ≤ 1 / (δ * (H : ℝ)) ^ 2 := fun p hp => by
        have ⟨hp1, _, hp2⟩ := Finset.mem_filter.mp hp
        have hp1_ge : δ * (H : ℝ) ≤ (p : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1)
        have hp2_ge : δ * (H : ℝ) ≤ ((m - p : ℕ) : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1)
        rw [norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        calc ‖c p‖ / (p : ℝ) * (‖c (m - p)‖ / ((m - p : ℕ) : ℝ))
            ≤ (1 / (δ * (H : ℝ))) * (1 / (δ * (H : ℝ))) :=
              mul_le_mul (div_le_div₀ zero_le_one (hc p hp1) (by positivity) hp1_ge)
                (div_le_div₀ zero_le_one (hc (m - p) hp2) (by positivity) hp2_ge) (by positivity) (by positivity)
          _ = 1 / (δ * (H : ℝ)) ^ 2 := by ring
      calc ∑ p ∈ P_H.filter (fun p => p ≤ m ∧ m - p ∈ P_H), _
          ≤ ∑ _p ∈ P_H.filter (fun p => p ≤ m ∧ m - p ∈ P_H), (1 / (δ * (H : ℝ)) ^ 2) := Finset.sum_le_sum hpt
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hcard_le : ((P_H.filter (fun p => p ≤ m ∧ m - p ∈ P_H)).card : ℝ) ≤
        256 * ((m : ℝ) / (m.totient : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      by_cases hev : Even m
      · exact goldbach_pair_count_le (by omega) hev hm_pos P_H hP_props
      · have hemp : P_H.filter (fun p => p ≤ m ∧ m - p ∈ P_H) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hp1 hle hp2
          have hp1_odd : Odd p := ((hP_props p hp1).1).odd_of_ne_two (by
            have : (64 : ℝ) ≤ (p : ℝ) := hδH.trans ((Nat.le_ceil _).trans
              (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1))
            have : 64 ≤ p := by exact_mod_cast this
            omega)
          have hp2_odd : Odd (m - p) := ((hP_props (m - p) hp2).1).odd_of_ne_two (by
            have : (64 : ℝ) ≤ ((m - p : ℕ) : ℝ) := hδH.trans ((Nat.le_ceil _).trans
              (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1))
            have : 64 ≤ m - p := by exact_mod_cast this
            omega)
          have hm_ev : Even m := by
            rw [show m = p + (m - p) by omega]; exact hp1_odd.add_odd hp2_odd
          exact hev hm_ev
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    have hnorm2 := hnorm.trans (div_le_div_of_nonneg_right hcard_le (by positivity))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm2 2
    rwa [div_pow, ← pow_mul] at hsq
  have h4th_eq : ∑ k ∈ Finset.range H,
        ‖∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp (((k : ℝ) * (p : ℝ)) / (H : ℝ))‖ ^ 4 =
      (H : ℝ) * ∑ m ∈ Finset.Icc 1 (2 * N), ‖w m‖ ^ 2 := by
    rw [← hparseval]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hsq_eq k, norm_pow, ← pow_mul]
  rw [h4th_eq]
  have hsum_w : ∑ m ∈ Finset.Icc 1 (2 * N), ‖w m‖ ^ 2 ≤
      2 * 256 ^ 2 * Real.exp 16 * (N : ℝ) ^ 3 / ((Real.log (N : ℝ)) ^ 4 * (δ * (H : ℝ)) ^ 4) := by
    calc ∑ m ∈ Finset.Icc 1 (2 * N), ‖w m‖ ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 (2 * N),
            (256 * ((m : ℝ) / (m.totient : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ 2 / (δ * (H : ℝ)) ^ 4 :=
          Finset.sum_le_sum hw_bd
      _ = (256 ^ 2 * (N : ℝ) ^ 2 / ((Real.log (N : ℝ)) ^ 4 * (δ * (H : ℝ)) ^ 4)) *
            ∑ m ∈ Finset.Icc 1 (2 * N), ((m : ℝ) / (m.totient : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (256 ^ 2 * (N : ℝ) ^ 2 / ((Real.log (N : ℝ)) ^ 4 * (δ * (H : ℝ)) ^ 4)) *
            (Real.exp 16 * ((2 * N : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_div_totient_sq_le (2 * N)) (by positivity)
      _ = 2 * 256 ^ 2 * Real.exp 16 * (N : ℝ) ^ 3 / ((Real.log (N : ℝ)) ^ 4 * (δ * (H : ℝ)) ^ 4) := by
          push_cast; ring
  have hlogN_ge : Real.log (δ * (H : ℝ)) ≤ Real.log (N : ℝ) := by
    have hN_ge : δ * (H : ℝ) ≤ (N : ℝ) := by
      have h1 := Nat.lt_floor_add_one (2 * δ * (H : ℝ)); linarith
    exact Real.log_le_log (by positivity) hN_ge
  have hlog_pos : 0 < Real.log (δ * (H : ℝ)) := Real.log_pos (by linarith)
  have hlog4_le : (Real.log (δ * (H : ℝ))) ^ 4 ≤ (Real.log (N : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlog_pos.le hlogN_ge 4
  have hN3_le : (N : ℝ) ^ 3 ≤ 8 * (δ * (H : ℝ)) ^ 3 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 3; linarith
  calc (H : ℝ) * ∑ m ∈ Finset.Icc 1 (2 * N), ‖w m‖ ^ 2
      ≤ (H : ℝ) * (2 * 256 ^ 2 * Real.exp 16 * (N : ℝ) ^ 3 / ((Real.log (N : ℝ)) ^ 4 * (δ * (H : ℝ)) ^ 4)) :=
        mul_le_mul_of_nonneg_left hsum_w hHr_pos.le
    _ ≤ (H : ℝ) * (2 * 256 ^ 2 * Real.exp 16 * (8 * (δ * (H : ℝ)) ^ 3) /
          ((Real.log (δ * (H : ℝ))) ^ 4 * (δ * (H : ℝ)) ^ 4)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hN3_le (by positivity)) (by positivity)
          (mul_le_mul_of_nonneg_right hlog4_le (by positivity))) hHr_pos.le
    _ = 16 * 256 ^ 2 * Real.exp 16 / (δ * (Real.log (δ * (H : ℝ))) ^ 4) := by
        field_simp [hδ_pos.ne', hHr_pos.ne', hlog_pos.ne']; ring

/-- **Tao15 Lemma 3.7 (`card_large_prime_exp_sum_le`):**
For `r ≥ 1`, `δ ∈ (0, 1/8]`, `η > 0`, `H ≥ 1` with `64 ≤ δ * H` and `1 ≤ δ² * H`
(so `log (δ H) ≥ (1/2) log H`), and any `c : ℕ → ℂ` with `‖c p‖ ≤ 1`:
`#{ξ ∈ range H : η / log H ≤ ‖∑ p ∈ P_H, (c p / p) * bvExp(-r ξ p / H)‖} ≤ 256 * 256² * exp 16 * r / (δ * η⁴)`. -/
theorem card_large_prime_exp_sum_le {H r : ℕ} {δ η : ℝ} (hr : 1 ≤ r)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8) (hη_pos : 0 < η)
    (hδH : 64 ≤ δ * (H : ℝ)) (hH_sq : 1 ≤ δ ^ 2 * (H : ℝ)) (c : ℕ → ℂ)
    (hc : ∀ p ∈ (Finset.Icc ⌈δ * (H : ℝ)⌉₊ ⌊2 * δ * (H : ℝ)⌋₊).filter Nat.Prime, ‖c p‖ ≤ 1) :
    let P_H := (Finset.Icc ⌈δ * (H : ℝ)⌉₊ ⌊2 * δ * (H : ℝ)⌋₊).filter Nat.Prime
    let Ξ_H := (Finset.range H).filter (fun (ξ : ℕ) =>
      η / Real.log (H : ℝ) ≤
        ‖∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))‖)
    (Ξ_H.card : ℝ) ≤ 256 * 256 ^ 2 * Real.exp 16 * (r : ℝ) / (δ * η ^ 4) := by
  intro P_H Ξ_H
  have hH_pos : 0 < H := Nat.pos_of_ne_zero fun hHz => by subst hHz; norm_num at hδH
  have hHr_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
  have hH_ge64 : (64 : ℝ) ≤ (H : ℝ) := by nlinarith
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hlog_half : (1 / 2 : ℝ) * Real.log (H : ℝ) ≤ Real.log (δ * (H : ℝ)) := by
    have hsq : (H : ℝ) ≤ (δ * (H : ℝ)) ^ 2 := by nlinarith
    have h1 := Real.log_le_log hHr_pos hsq
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  -- Map `ξ ↦ (H - (r * ξ) % H) % H` from `range H` to `range H`, at most `r`-to-1
  let ψ : ℕ → ℕ := fun ξ => (H - (r * ξ) % H) % H
  have hψ_maps : ∀ ξ ∈ Finset.range H, ψ ξ ∈ Finset.range H := fun ξ _ =>
    Finset.mem_range.mpr (Nat.mod_lt _ hH_pos)
  have hψ_norm : ∀ ξ : ℕ,
      ‖∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))‖ =
        ‖∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp ((((ψ ξ : ℕ) : ℝ) * (p : ℝ)) / (H : ℝ))‖ := fun ξ => by
    have hsum_eq : ∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ))) =
        ∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp ((((ψ ξ : ℕ) : ℝ) * (p : ℝ)) / (H : ℝ)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hmod_add : (r * ξ + ψ ξ) % H = 0 := by
        dsimp only [ψ]
        by_cases h0 : (r * ξ) % H = 0
        · simp [h0]
        · have hlt : (r * ξ) % H < H := Nat.mod_lt _ hH_pos
          have hsub_lt : H - (r * ξ) % H < H := by omega
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt hsub_lt, Nat.add_sub_cancel' hlt.le, Nat.mod_self]
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod_add
      have harg : -(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)) =
          (((ψ ξ : ℕ) : ℝ) * (p : ℝ)) / (H : ℝ) + ((-((m * p : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hm_r : (r : ℝ) * (ξ : ℝ) + (ψ ξ : ℝ) = (H : ℝ) * (m : ℝ) := by exact_mod_cast hm
        push_cast; field_simp [hHr_pos.ne']; nlinarith
      rw [harg, bvExp_add_int]
    rw [hsum_eq]
  have hfiber_le : ∀ k ∈ Finset.range H, ((Finset.range H).filter (fun ξ => ψ ξ = k)).card ≤ r := fun k _ => by
    let Fk := (Finset.range H).filter (fun ξ => ψ ξ = k)
    have hq_maps : ∀ ξ ∈ Fk, (r * ξ) / H ∈ Finset.range r := fun ξ hξ => by
      have hlt : ξ < H := Finset.mem_range.mp (Finset.mem_filter.mp hξ).1
      exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by nlinarith))
    have hq_inj : Set.InjOn (fun ξ => (r * ξ) / H) (Fk : Set ℕ) := by
      intro ξ₁ h1 ξ₂ h2 hq
      have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
      have h2' := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
      have hmod_eq : (r * ξ₁) % H = (r * ξ₂) % H := by
        have hψeq : ψ ξ₁ = ψ ξ₂ := h1'.2.trans h2'.2.symm
        dsimp only [ψ] at hψeq
        have hl1 := Nat.mod_lt (r * ξ₁) hH_pos
        have hl2 := Nat.mod_lt (r * ξ₂) hH_pos
        by_cases hz1 : (r * ξ₁) % H = 0 <;> by_cases hz2 : (r * ξ₂) % H = 0
        · omega
        · rw [hz1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hψeq; omega
        · rw [hz2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hψeq; omega
        · have hs1 : H - (r * ξ₁) % H < H := by omega
          have hs2 : H - (r * ξ₂) % H < H := by omega
          rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at hψeq; omega
      have hmul_eq : r * ξ₁ = r * ξ₂ := by
        dsimp only at hq
        rw [← Nat.div_add_mod (r * ξ₁) H, ← Nat.div_add_mod (r * ξ₂) H, hq, hmod_eq]
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
    calc Fk.card = (Fk.image (fun ξ => (r * ξ) / H)).card := (Finset.card_image_of_injOn hq_inj).symm
      _ ≤ (Finset.range r).card := Finset.card_le_card (fun q hq => by
          obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hq; exact hq_maps ξ hξ)
      _ = r := Finset.card_range r
  have hmarkov : (Ξ_H.card : ℝ) * (η / Real.log (H : ℝ)) ^ 4 ≤
      (r : ℝ) * ∑ k ∈ Finset.range H,
        ‖∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp (((k : ℝ) * (p : ℝ)) / (H : ℝ))‖ ^ 4 := by
    calc (Ξ_H.card : ℝ) * (η / Real.log (H : ℝ)) ^ 4
        = ∑ _ξ ∈ Ξ_H, (η / Real.log (H : ℝ)) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ξ ∈ Ξ_H,
            ‖∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))‖ ^ 4 :=
          Finset.sum_le_sum fun ξ hξ => pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hξ).2 4
      _ ≤ ∑ ξ ∈ Finset.range H,
            ‖∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp ((((ψ ξ : ℕ) : ℝ) * (p : ℝ)) / (H : ℝ))‖ ^ 4 := by
          simp_rw [hψ_norm]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = ∑ k ∈ Finset.range H, ∑ ξ ∈ (Finset.range H).filter (fun ξ => ψ ξ = k),
            ‖∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp ((((ψ ξ : ℕ) : ℝ) * (p : ℝ)) / (H : ℝ))‖ ^ 4 :=
          (Finset.sum_fiberwise_of_maps_to hψ_maps _).symm
      _ ≤ ∑ k ∈ Finset.range H, (r : ℝ) *
            ‖∑ p ∈ P_H, (c p / (p : ℂ)) * bvExp (((k : ℝ) * (p : ℝ)) / (H : ℝ))‖ ^ 4 := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.sum_congr rfl (fun ξ hξ => by rw [(Finset.mem_filter.mp hξ).2]),
            Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_le k hk) (by positivity)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have h4th := prime_fourth_moment_bound hδ_pos hδ_le hδH c hc
  have hlog4_ge : (1 / 16 : ℝ) * (Real.log (H : ℝ)) ^ 4 ≤ (Real.log (δ * (H : ℝ))) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hlog_half 4; linarith
  have hcomb : (Ξ_H.card : ℝ) * (η / Real.log (H : ℝ)) ^ 4 ≤
      (r : ℝ) * (16 * 256 ^ 2 * Real.exp 16 / (δ * ((1 / 16 : ℝ) * (Real.log (H : ℝ)) ^ 4))) :=
    hmarkov.trans (mul_le_mul_of_nonneg_left (h4th.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hlog4_ge hδ_pos.le))) (Nat.cast_nonneg r))
  calc (Ξ_H.card : ℝ) ≤
        ((r : ℝ) * (16 * 256 ^ 2 * Real.exp 16 / (δ * ((1 / 16 : ℝ) * (Real.log (H : ℝ)) ^ 4)))) /
          (η / Real.log (H : ℝ)) ^ 4 := (le_div_iff₀ (by positivity)).mpr hcomb
    _ = 256 * 256 ^ 2 * Real.exp 16 * (r : ℝ) / (δ * η ^ 4) := by
        field_simp [hδ_pos.ne', hη_pos.ne', hlogH_pos.ne']; ring

/-- Non-vacuity witness for `T3D_PrimeFourthMomentPart2`. -/
example :
    let P_H := (Finset.Icc ⌈(1 / 8 : ℝ) * ((512 : ℕ) : ℝ)⌉₊ ⌊2 * (1 / 8 : ℝ) * ((512 : ℕ) : ℝ)⌋₊).filter Nat.Prime
    let Ξ_H := (Finset.range 512).filter (fun (ξ : ℕ) =>
      (1 : ℝ) / Real.log ((512 : ℕ) : ℝ) ≤
        ‖∑ p ∈ P_H, ((1 : ℂ) / (p : ℂ)) * bvExp (-((((1 : ℕ) : ℝ) * (ξ : ℝ) * (p : ℝ)) / ((512 : ℕ) : ℝ)))‖)
    (Ξ_H.card : ℝ) ≤ 256 * 256 ^ 2 * Real.exp 16 * ((1 : ℕ) : ℝ) / ((1 / 8 : ℝ) * (1 : ℝ) ^ 4) :=
  card_large_prime_exp_sum_le (H := 512) (r := 1) (δ := 1 / 8) (η := 1)
    le_rfl (by norm_num) le_rfl zero_lt_one (by norm_num) (by norm_num) (fun _ => 1) (fun _ _ => by simp)

end HardGapBarrier1.ShellLowerBound
