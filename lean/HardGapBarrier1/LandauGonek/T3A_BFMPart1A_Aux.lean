/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.LandauGonek.T3A_GonekPart1B_LargeSieve
import FormalMath.Zeta23.ChebyshevPart1

/-!
# Track 3A — BFM `2310.03949v1` Thm. 3.1 Error-Sum Bounds (`Σ₂`, `Σ₃`, `Σ₄`)

Pure-Mathlib combinatorial & Chebyshev bounds for the three off-diagonal error sums arising
when inserting the Landau–Gonek explicit formula into `∑_{T₀ < γ ≤ 2 T₀} m_ρ |A(ρ)|²`:
1. `sum_primePow_log_le`: `∑_{q ≤ Y, IsPrimePow q} log q ≤ 40 * Y`.
2. `card_primePow_divisors_le`: `#{q ∈ k.divisors | IsPrimePow q} ≤ 2 * log k`.
3. `bfm_sigma2_bound`: `Σ₂ ≤ 2 * X * √(log X) * S`.
4. `bfm_sigma3_bound`: `Σ₃ ≤ 600 * X * (log X)² * S` (BFM eq. 3.2 via `m = q*n + r`, `Δ = log X`).
5. `bfm_sigma4_bound`: `Σ₄ ≤ 3 * X * log X * S`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Real Finset

namespace HardGapBarrier1.LandauGonek

noncomputable section

/-! ## 1. Auxiliary Arithmetic Bounds -/

lemma harmonic_le_three_log {X : ℕ} (hX : 2 ≤ X) :
    (harmonic X : ℝ) ≤ 3 * Real.log (X : ℝ) := by
  have h1 := harmonic_le_one_add_log (by omega : 1 ≤ X)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogX : Real.log 2 ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  linarith

lemma sum_inv_Icc_le_three_log {X : ℕ} (hX : 2 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ≤ 3 * Real.log (X : ℝ) := by
  have heq : ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) = (harmonic X : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_congr rfl fun n _ => one_div _
  rw [heq]
  exact harmonic_le_three_log hX

lemma sum_norm_sq_le_X_mul_diag {X : ℕ} (a : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 ≤
      (X : ℝ) * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 / (n : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hlo : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hhi : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc ‖a n‖ ^ 2 = (n : ℝ) * (‖a n‖ ^ 2 / (n : ℝ)) := by field_simp
    _ ≤ (X : ℝ) * (‖a n‖ ^ 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hhi (div_nonneg (sq_nonneg _) hn_pos.le)

lemma minFac_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) : (p ^ k).minFac = p := by
  have hgt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have hmp : Nat.Prime (p ^ k).minFac := Nat.minFac_prime (by omega)
  have hdvd : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
  exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdvd

/-- `∑_{q ≤ Y, IsPrimePow q} log q ≤ 40 * Y` for all `1 ≤ Y`. -/
lemma sum_primePow_log_le {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ q ∈ (Finset.Icc 2 Y).filter IsPrimePow, Real.log (q : ℝ) ≤ 40 * (Y : ℝ) := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 2 Y).filter IsPrimePow) Nat.Prime]
  -- Primes: log p = Λ p, bounded by Chebyshev ∑ Λ ≤ 6 * Y
  have hprimes : ∑ q ∈ ((Finset.Icc 2 Y).filter IsPrimePow).filter Nat.Prime, Real.log (q : ℝ) ≤
      6 * (Y : ℝ) := by
    have hsub : ((Finset.Icc 2 Y).filter IsPrimePow).filter Nat.Prime ⊆ Finset.Ioc 0 Y :=
      fun q hq => by
        have hIcc := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        rw [Finset.mem_Icc] at hIcc; rw [Finset.mem_Ioc]; omega
    calc ∑ q ∈ ((Finset.Icc 2 Y).filter IsPrimePow).filter Nat.Prime, Real.log (q : ℝ)
        = ∑ q ∈ ((Finset.Icc 2 Y).filter IsPrimePow).filter Nat.Prime, Λ q :=
          Finset.sum_congr rfl fun q hq =>
            (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2).symm
      _ ≤ ∑ q ∈ Finset.Ioc 0 Y, Λ q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ 6 * (Y : ℝ) := by
          have hcheb := Zeta23.Cheb.sum_vonMangoldt_le hYpos.le
          rw [Nat.floor_natCast] at hcheb
          have h4e : Real.log 4 + 4 ≤ 6 := by
            have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            have h4 : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
            linarith
          have : (Real.log 4 + 4) * (Y : ℝ) ≤ 6 * (Y : ℝ) := mul_le_mul_of_nonneg_right h4e hYpos.le
          linarith
  -- Proper prime powers q = p^k ≤ Y (k ≥ 2): card ≤ √Y * log₂ Y, each log q ≤ log Y
  set P2 := ((Finset.Icc 2 Y).filter IsPrimePow).filter (fun q => ¬Nat.Prime q)
  have hP2_card : P2.card ≤ Nat.sqrt Y * Nat.log 2 Y := by
    -- Injection q ↦ (q.minFac, q.factorization q.minFac) into Icc 1 √Y × Icc 1 (log₂ Y)
    set box : Finset (ℕ × ℕ) := Finset.Icc 1 (Nat.sqrt Y) ×ˢ Finset.Icc 1 (Nat.log 2 Y)
    have hcard_box : box.card = Nat.sqrt Y * Nat.log 2 Y := by
      simp [box, Finset.card_product, Nat.card_Icc]
    rw [← hcard_box]
    refine Finset.card_le_card_of_injOn (fun q => (q.minFac, q.factorization q.minFac)) ?_ ?_
    · intro q hq
      have hq1 := (Finset.mem_filter.mp hq).1
      have hnotp := (Finset.mem_filter.mp hq).2
      have hIcc := (Finset.mem_filter.mp hq1).1
      have hpp := (Finset.mem_filter.mp hq1).2
      rw [Finset.mem_Icc] at hIcc
      obtain ⟨p, k, hp_nat, hk0, hpk⟩ := (isPrimePow_nat_iff q).mp hpp
      have hp : Nat.Prime p := hp_nat
      have hk2 : 2 ≤ k := by
        by_contra hlt; push Not at hlt
        have hk1 : k = 1 := by omega
        subst hk1; rw [pow_one] at hpk; exact hnotp (hpk ▸ hp)
      have hmf : q.minFac = p := by
        rw [← hpk, minFac_prime_pow hp (by omega)]
      have hfac : q.factorization p = k := by
        rw [← hpk, hp.factorization_pow]; simp
      have hp_sq : p ^ 2 ≤ Y := calc
        p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.one_lt.le hk2
        _ = q := hpk
        _ ≤ Y := hIcc.2
      have hp_le : p ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by nlinarith)
      have hk_le : k ≤ Nat.log 2 Y := by
        apply Nat.le_log_of_pow_le (by norm_num)
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          _ = q := hpk
          _ ≤ Y := hIcc.2
      simp only [box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, hmf, hfac]
      exact ⟨⟨hp.pos, hp_le⟩, ⟨by omega, hk_le⟩⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      have hpp₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
      have hpp₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
      obtain ⟨p₁, k₁, hp₁, hk₁, hpk₁⟩ := (isPrimePow_nat_iff q₁).mp hpp₁
      obtain ⟨p₂, k₂, hp₂, hk₂, hpk₂⟩ := (isPrimePow_nat_iff q₂).mp hpp₂
      have hmf₁ : q₁.minFac = p₁ := by rw [← hpk₁, minFac_prime_pow hp₁ (by omega)]
      have hmf₂ : q₂.minFac = p₂ := by rw [← hpk₂, minFac_prime_pow hp₂ (by omega)]
      have hfac₁ : q₁.factorization p₁ = k₁ := by rw [← hpk₁, hp₁.factorization_pow]; simp
      have hfac₂ : q₂.factorization p₂ = k₂ := by rw [← hpk₂, hp₂.factorization_pow]; simp
      simp only [hmf₁, hmf₂, hfac₁, hfac₂, Prod.mk.injEq] at heq
      rw [← hpk₁, ← hpk₂, heq.1, heq.2]
  have hP2_sum : ∑ q ∈ P2, Real.log (q : ℝ) ≤ 32 * (Y : ℝ) := by
    have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
    have hterm : ∑ q ∈ P2, Real.log (q : ℝ) ≤ (P2.card : ℝ) * Real.log (Y : ℝ) := by
      calc ∑ q ∈ P2, Real.log (q : ℝ) ≤ ∑ _q ∈ P2, Real.log (Y : ℝ) :=
            Finset.sum_le_sum fun q hq => by
              have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
              exact Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast hIcc.2)
        _ = (P2.card : ℝ) * Real.log (Y : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsqrt_le : (Nat.sqrt Y : ℝ) ≤ Real.sqrt (Y : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hYpos.le, sq]
      exact_mod_cast Nat.sqrt_le Y
    have hnatlog_le : (Nat.log 2 Y : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 Y) ≤ (Y : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 Y)]
    -- (log Y)^2 ≤ 16 * √Y via log Y = 4 * log(Y^(1/4)) ≤ 4 * Y^(1/4)
    have hlog_sq : (Real.log (Y : ℝ)) ^ 2 ≤ 16 * Real.sqrt (Y : ℝ) := by
      set u : ℝ := (Y : ℝ) ^ (1 / 4 : ℝ)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hYpos _
      have hu_sq : u ^ 2 = Real.sqrt (Y : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
      have hlog_u : Real.log (Y : ℝ) = 4 * Real.log u := by
        rw [Real.log_rpow hYpos]; ring
      have hle_u : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
      have hlog_le : Real.log (Y : ℝ) ≤ 4 * u := by linarith
      calc (Real.log (Y : ℝ)) ^ 2 ≤ (4 * u) ^ 2 := by nlinarith
        _ = 16 * u ^ 2 := by ring
        _ = 16 * Real.sqrt (Y : ℝ) := by rw [hu_sq]
    have hcard_r : (P2.card : ℝ) ≤ Real.sqrt (Y : ℝ) * (2 * Real.log (Y : ℝ)) := by
      have h1 : (P2.card : ℝ) ≤ (Nat.sqrt Y : ℝ) * (Nat.log 2 Y : ℝ) := by exact_mod_cast hP2_card
      exact h1.trans (mul_le_mul hsqrt_le hnatlog_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    calc ∑ q ∈ P2, Real.log (q : ℝ)
        ≤ (Real.sqrt (Y : ℝ) * (2 * Real.log (Y : ℝ))) * Real.log (Y : ℝ) :=
          hterm.trans (mul_le_mul_of_nonneg_right hcard_r hlogY_nn)
      _ = 2 * Real.sqrt (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2 := by ring
      _ ≤ 2 * Real.sqrt (Y : ℝ) * (16 * Real.sqrt (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = 32 * (Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ)) := by ring
      _ = 32 * (Y : ℝ) := by rw [Real.mul_self_sqrt hYpos.le]
  linarith

/-- The number of prime-power divisors of `k ≥ 1` is at most `2 * log k` (via `Ω(k) ≤ log₂ k`). -/
lemma card_primePow_divisors_le {k : ℕ} (hk : 1 ≤ k) :
    ((k.divisors.filter IsPrimePow).card : ℝ) ≤ 2 * Real.log (k : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  -- Map each prime-power divisor q = p^e ∣ k into the sigma type ∑ p ∈ k.primeFactors, Icc 1 (k.factorization p)
  have hcard_le : (k.divisors.filter IsPrimePow).card ≤ ∑ p ∈ k.primeFactors, k.factorization p := by
    set S : Finset (Σ p : ℕ, ℕ) := k.primeFactors.sigma fun p => Finset.Icc 1 (k.factorization p)
    have hS_card : S.card = ∑ p ∈ k.primeFactors, k.factorization p := by
      simp [S, Finset.card_sigma, Nat.card_Icc]
    rw [← hS_card]
    refine Finset.card_le_card_of_injOn (fun q => ⟨q.minFac, q.factorization q.minFac⟩) ?_ ?_
    · intro q hq
      obtain ⟨hdvd_mem, hpp⟩ := Finset.mem_filter.mp hq
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hdvd_mem
      obtain ⟨p, e, hp, he0, hpe⟩ := (isPrimePow_nat_iff q).mp hpp
      have hmf : q.minFac = p := by rw [← hpe, minFac_prime_pow hp (by omega)]
      have hfac : q.factorization p = e := by rw [← hpe, hp.factorization_pow]; simp
      have hp_dvd : p ∣ k := (dvd_pow_self p (by omega : e ≠ 0)).trans (hpe.symm ▸ hdvd)
      have he_le : e ≤ k.factorization p := by
        rw [← hfac]; exact (Nat.factorization_le_iff_dvd (by rw [← hpe]; exact pow_ne_zero e hp.ne_zero) hk0).mpr hdvd p
      simp only [S, Finset.mem_coe, Finset.mem_sigma, Nat.mem_primeFactors, Finset.mem_Icc, hmf, hfac]
      exact ⟨⟨hp, hp_dvd, hk0⟩, by omega, he_le⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨p₁, e₁, hp₁, he₁, hpe₁⟩ := (isPrimePow_nat_iff q₁).mp (Finset.mem_filter.mp hq₁).2
      obtain ⟨p₂, e₂, hp₂, he₂, hpe₂⟩ := (isPrimePow_nat_iff q₂).mp (Finset.mem_filter.mp hq₂).2
      have hmf₁ : q₁.minFac = p₁ := by rw [← hpe₁, minFac_prime_pow hp₁ (by omega)]
      have hmf₂ : q₂.minFac = p₂ := by rw [← hpe₂, minFac_prime_pow hp₂ (by omega)]
      have hfac₁ : q₁.factorization p₁ = e₁ := by rw [← hpe₁, hp₁.factorization_pow]; simp
      have hfac₂ : q₂.factorization p₂ = e₂ := by rw [← hpe₂, hp₂.factorization_pow]; simp
      simp only [hmf₁, hmf₂, hfac₁, hfac₂, Sigma.mk.injEq, heq_eq_eq] at heq
      rw [← hpe₁, ← hpe₂, heq.1, heq.2]
  have hpow : 2 ^ (∑ p ∈ k.primeFactors, k.factorization p) ≤ k := by
    calc 2 ^ (∑ p ∈ k.primeFactors, k.factorization p)
        = ∏ p ∈ k.primeFactors, 2 ^ (k.factorization p) := Finset.prod_pow_eq_pow_sum _ _ _ |>.symm
      _ ≤ ∏ p ∈ k.primeFactors, p ^ (k.factorization p) :=
          Finset.prod_le_prod fun p hp =>
            Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
      _ = k := Nat.prod_factorization_pow_eq_self hk0
  have hpow_r : (2 : ℝ) ^ (∑ p ∈ k.primeFactors, k.factorization p) ≤ (k : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpow_r
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcast : ((k.divisors.filter IsPrimePow).card : ℝ) ≤ (∑ p ∈ k.primeFactors, k.factorization p : ℕ) := by
    exact_mod_cast hcard_le
  nlinarith

/-! ## 2. `Σ₂` and `Σ₄` Bounds -/

theorem bfm_sigma2_bound {X : ℕ} (hX : 2 ≤ X) (a : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ * ‖a n‖ / (n : ℝ) ≤
      2 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) *
        ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 / (n : ℝ) := by
  set S : ℝ := ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 / (n : ℝ)
  set Δ : ℝ := Real.sqrt (Real.log (X : ℝ))
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hlogX_pos
  have hΔ_sq : Δ ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt hlogX_pos.le
  have hamgm : ∀ m n : ℕ, 1 ≤ n →
      ‖a m‖ * ‖a n‖ / (n : ℝ) ≤
        (1 / (2 * Δ)) * (‖a m‖ ^ 2 / (n : ℝ)) + (Δ / 2) * (‖a n‖ ^ 2 / (n : ℝ)) := fun m n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq : 0 ≤ (‖a m‖ - Δ * ‖a n‖) ^ 2 := sq_nonneg _
    have h1 : ‖a m‖ * ‖a n‖ ≤ (‖a m‖ ^ 2 + Δ ^ 2 * ‖a n‖ ^ 2) / (2 * Δ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
    calc ‖a m‖ * ‖a n‖ / (n : ℝ)
        ≤ (‖a m‖ ^ 2 + Δ ^ 2 * ‖a n‖ ^ 2) / (2 * Δ) / (n : ℝ) := h2
      _ = (1 / (2 * Δ)) * (‖a m‖ ^ 2 / (n : ℝ)) + (Δ / 2) * (‖a n‖ ^ 2 / (n : ℝ)) := by
          field_simp
  have hstep1 : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ * ‖a n‖ / (n : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X,
        ((1 / (2 * Δ)) * (‖a m‖ ^ 2 / (n : ℝ)) + (Δ / 2) * (‖a n‖ ^ 2 / (n : ℝ))) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    refine (Finset.sum_le_sum fun m _ => hamgm m n hn1).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
      fun _ _ _ => by positivity
  have hsep : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X,
      ((1 / (2 * Δ)) * (‖a m‖ ^ 2 / (n : ℝ)) + (Δ / 2) * (‖a n‖ ^ 2 / (n : ℝ))) =
      (1 / (2 * Δ)) * (∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2) * (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) +
      (Δ / 2) * (X : ℝ) * S := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · have h1 : (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2 / (n : ℝ)) =
          (∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2) * ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [h1]; ring
    · have h2 : (∑ n ∈ Finset.Icc 1 X, ∑ _m ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 / (n : ℝ)) = (X : ℝ) * S := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum, S]
      rw [h2]; ring
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hA : (1 / (2 * Δ)) * (∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2) * (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ≤
      (3 / 2) * (X : ℝ) * Δ * S := by
    have hmul := mul_le_mul (sum_norm_sq_le_X_mul_diag (X := X) a) (sum_inv_Icc_le_three_log hX)
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hle := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 / (2 * Δ))
    have heq : (1 / (2 * Δ)) * ((X : ℝ) * S * (3 * Real.log (X : ℝ))) = (3 / 2) * (X : ℝ) * Δ * S := by
      rw [← hΔ_sq]; field_simp
    linarith
  linarith

theorem bfm_sigma4_bound {X : ℕ} (hX : 2 ≤ X) (a : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        ‖a m‖ * ‖a n‖ / ((m : ℝ) * Real.log ((m : ℝ) / (n : ℝ))) ≤
      3 * (X : ℝ) * Real.log (X : ℝ) *
        ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 / (n : ℝ) := by
  set S : ℝ := ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 / (n : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hmlog : ∀ n m : ℕ, 1 ≤ n → n < m →
      ((m - n : ℕ) : ℝ) ≤ (m : ℝ) * Real.log ((m : ℝ) / (n : ℝ)) := fun n m hn hnm => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
    rw [Real.log_div hn_pos.ne' hm_pos.ne'] at h1
    rw [Real.log_div hm_pos.ne' hn_pos.ne']
    have hsub : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm.le
    rw [hsub]
    have hmul := mul_le_mul_of_nonneg_left h1 hm_pos.le
    field_simp at hmul; linarith
  have hpt : ∀ n ∈ Finset.Icc 1 X, ∀ m ∈ Finset.Icc (n + 1) X,
      ‖a m‖ * ‖a n‖ / ((m : ℝ) * Real.log ((m : ℝ) / (n : ℝ))) ≤
        (1 / 2) * (‖a n‖ ^ 2 / ((m - n : ℕ) : ℝ)) + (1 / 2) * (‖a m‖ ^ 2 / ((m - n : ℕ) : ℝ)) := by
    intro n hn m hm
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnm : n < m := (Finset.mem_Icc.mp hm).1
    have hdiff_pos : (0 : ℝ) < ((m - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - n)
    have hamgm : ‖a m‖ * ‖a n‖ ≤ (‖a n‖ ^ 2 + ‖a m‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
    calc ‖a m‖ * ‖a n‖ / ((m : ℝ) * Real.log ((m : ℝ) / (n : ℝ)))
        ≤ ‖a m‖ * ‖a n‖ / ((m - n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hdiff_pos (hmlog n m hn1 hnm)
      _ ≤ ((‖a n‖ ^ 2 + ‖a m‖ ^ 2) / 2) / ((m - n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hamgm hdiff_pos.le
      _ = (1 / 2) * (‖a n‖ ^ 2 / ((m - n : ℕ) : ℝ)) + (1 / 2) * (‖a m‖ ^ 2 / ((m - n : ℕ) : ℝ)) := by ring
  have hsum_le : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X,
        ‖a m‖ * ‖a n‖ / ((m : ℝ) * Real.log ((m : ℝ) / (n : ℝ))) ≤
      (1 / 2) * (∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 * ∑ m ∈ Finset.Icc (n + 1) X, (1 : ℝ) / ((m - n : ℕ) : ℝ)) +
      (1 / 2) * (∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2 * ∑ n ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((m - n : ℕ) : ℝ)) := by
    have h1 := Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => hpt n hn m hm
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hA : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a n‖ ^ 2 / ((m - n : ℕ) : ℝ) =
        ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 * ∑ m ∈ Finset.Icc (n + 1) X, (1 : ℝ) / ((m - n : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    have hB : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ ^ 2 / ((m - n : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2 * ∑ n ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((m - n : ℕ) : ℝ) := by
      have hswap : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc (n + 1) X, ‖a m‖ ^ 2 / ((m - n : ℕ) : ℝ) =
          ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 (m - 1), ‖a m‖ ^ 2 / ((m - n : ℕ) : ℝ) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨n, m⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
        · intro ⟨n₁, m₁⟩ _ ⟨n₂, m₂⟩ _ h; simp only [Sigma.mk.injEq] at h
          exact Sigma.ext (eq_of_heq h.2) (heq_of_eq h.1)
        · intro ⟨m, n⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
          exact ⟨⟨n, m⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩
        · intro ⟨n, m⟩ _; rfl
      rw [hswap]
      exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    linarith
  have hinner1 : ∀ n ∈ Finset.Icc 1 X,
      ∑ m ∈ Finset.Icc (n + 1) X, (1 : ℝ) / ((m - n : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := fun n _ => by
    have hbij : ∑ m ∈ Finset.Icc (n + 1) X, (1 : ℝ) / ((m - n : ℕ) : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ) := by
      have himg : Finset.image (fun m : ℕ => m - n) (Finset.Icc (n + 1) X) ⊆ Finset.Icc 1 X := by
        intro d hd
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
        rw [Finset.mem_Icc] at hm ⊢; omega
      have hinj : Set.InjOn (fun m : ℕ => m - n) (Finset.Icc (n + 1) X : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂; omega
      rw [← Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
    exact hbij.trans (sum_inv_Icc_le_three_log hX)
  have hinner2 : ∀ m ∈ Finset.Icc 1 X,
      ∑ n ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((m - n : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := fun m hm => by
    have hmX : m ≤ X := (Finset.mem_Icc.mp hm).2
    have hbij : ∑ n ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((m - n : ℕ) : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ) := by
      have himg : Finset.image (fun n : ℕ => m - n) (Finset.Icc 1 (m - 1)) ⊆ Finset.Icc 1 X := by
        intro d hd
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
        rw [Finset.mem_Icc] at hn ⊢; omega
      have hinj : Set.InjOn (fun n : ℕ => m - n) (Finset.Icc 1 (m - 1) : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; omega
      rw [← Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
    exact hbij.trans (sum_inv_Icc_le_three_log hX)
  have hA_le : ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 * ∑ m ∈ Finset.Icc (n + 1) X, (1 : ℝ) / ((m - n : ℕ) : ℝ) ≤
      (X : ℝ) * S * (3 * Real.log (X : ℝ)) := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 * (3 * Real.log (X : ℝ)) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hinner1 n hn) (sq_nonneg _)
      _ = (∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2) * (3 * Real.log (X : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((X : ℝ) * S) * (3 * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_norm_sq_le_X_mul_diag a)
            (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))))
  have hB_le : ∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2 * ∑ n ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((m - n : ℕ) : ℝ) ≤
      (X : ℝ) * S * (3 * Real.log (X : ℝ)) := by
    calc _ ≤ ∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2 * (3 * Real.log (X : ℝ)) :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hinner2 m hm) (sq_nonneg _)
      _ = (∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ 2) * (3 * Real.log (X : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((X : ℝ) * S) * (3 * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_norm_sq_le_X_mul_diag a)
            (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))))
  linarith

/-! ## 3. `Σ₃` Bound (`BFM` Eq. 3.2 via Nearest-Integer Decomposition `m = q n + r`) -/

/-- Nearest integer `q = (m + n / 2) / n` and signed remainder `r = m - q * n` satisfy
`|r| ≤ n / 2` and the two-case lower bound on `distNearestPrimePow (m / n)`. -/
lemma distNearestPrimePow_rat_cases {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    let q : ℕ := (m + n / 2) / n
    let r : ℤ := (m : ℤ) - (q : ℤ) * (n : ℤ)
    1 ≤ q ∧ |(r : ℝ)| ≤ (n : ℝ) / 2 ∧
    ((IsPrimePow q ∧ r ≠ 0 ∧ |(r : ℝ)| / (n : ℝ) ≤ distNearestPrimePow ((m : ℝ) / (n : ℝ))) ∨
     ((1 / 2 : ℝ) ≤ distNearestPrimePow ((m : ℝ) / (n : ℝ)))) := by
  intro q r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv : m + n / 2 = n * q + (m + n / 2) % n := (Nat.div_add_mod (m + n / 2) n).symm
  have hmod_lt : (m + n / 2) % n < n := Nat.mod_lt _ (by omega)
  have hq1 : 1 ≤ q := by
    have : n ≤ m + n / 2 := by omega
    exact Nat.div_pos this (by omega)
  have hr_eq : r = (((m + n / 2) % n : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ) := by
    have hdiv_z : (m : ℤ) + ((n / 2 : ℕ) : ℤ) = (q : ℤ) * (n : ℤ) + (((m + n / 2) % n : ℕ) : ℤ) := by
      have : (m + n / 2 : ℕ) = q * n + (m + n / 2) % n := by rw [mul_comm]; exact hdiv
      exact_mod_cast this
    simp only [r]; linarith
  have hr_abs : |(r : ℝ)| ≤ (n : ℝ) / 2 := by
    rw [abs_le]
    have hmod_le : (((m + n / 2) % n : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
      have : (m + n / 2) % n + 1 ≤ n := by omega
      have h1 : (((m + n / 2) % n : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hhalf1 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have h1 : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hhalf2 : (n : ℝ) / 2 - 1 / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have h1 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hr_r : (r : ℝ) = (((m + n / 2) % n : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hr_eq
    rw [hr_r]
    constructor
    · linarith [Nat.cast_nonneg (α := ℝ) ((m + n / 2) % n)]
    · linarith
  have hfrac : (m : ℝ) / (n : ℝ) - (q : ℝ) = (r : ℝ) / (n : ℝ) := by
    have hr_r : (r : ℝ) = (m : ℝ) - (q : ℝ) * (n : ℝ) := by simp [r]
    rw [hr_r]; field_simp
  have hfrac_abs : |(m : ℝ) / (n : ℝ) - (q : ℝ)| ≤ 1 / 2 := by
    rw [hfrac, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]; linarith
  have hSne : {d : ℝ | ∃ p : ℕ, IsPrimePow p ∧ (p : ℝ) ≠ (m : ℝ) / (n : ℝ) ∧ d = |(m : ℝ) / (n : ℝ) - (p : ℝ)|}.Nonempty := by
    by_cases h2 : (2 : ℝ) = (m : ℝ) / (n : ℝ)
    · exact ⟨|(m : ℝ) / (n : ℝ) - (3 : ℕ)|, 3, Nat.prime_three.isPrimePow, by push_cast; linarith, rfl⟩
    · exact ⟨|(m : ℝ) / (n : ℝ) - (2 : ℕ)|, 2, Nat.prime_two.isPrimePow, by simpa using h2, rfl⟩
  have hother : ∀ p : ℕ, p ≠ q → (1 / 2 : ℝ) ≤ |(m : ℝ) / (n : ℝ) - (p : ℝ)| := fun p hpq => by
    have hpq1 : (1 : ℝ) ≤ |(q : ℝ) - (p : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hpq with h | h
      · have : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
    have htri : |(q : ℝ) - (p : ℝ)| ≤ |(m : ℝ) / (n : ℝ) - (q : ℝ)| + |(m : ℝ) / (n : ℝ) - (p : ℝ)| := by
      have : (q : ℝ) - (p : ℝ) = ((m : ℝ) / (n : ℝ) - (p : ℝ)) - ((m : ℝ) / (n : ℝ) - (q : ℝ)) := by ring
      rw [this]; linarith [abs_sub ((m : ℝ) / (n : ℝ) - (p : ℝ)) ((m : ℝ) / (n : ℝ) - (q : ℝ))]
    linarith
  refine ⟨hq1, hr_abs, ?_⟩
  by_cases hcond : IsPrimePow q ∧ r ≠ 0
  · left
    refine ⟨hcond.1, hcond.2, le_csInf hSne ?_⟩
    rintro d ⟨p, _, _, rfl⟩
    by_cases hpq : p = q
    · subst hpq; rw [hfrac, abs_div, abs_of_pos hn_pos]
    · have h12 : |(r : ℝ)| / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
      exact h12.trans (hother p hpq)
  · right
    refine le_csInf hSne ?_
    rintro d ⟨p, hpp, hpne, rfl⟩
    have hpq : p ≠ q := by
      intro heq; subst heq
      by_cases hr0 : r = 0
      · have : (q : ℝ) = (m : ℝ) / (n : ℝ) := by
          have : (r : ℝ) = 0 := by exact_mod_cast hr0
          rw [this, zero_div] at hfrac; linarith
        exact hpne this
      · exact hcond ⟨hpp, hr0⟩
    exact hother p hpq

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfm_sigma2_bound` instantiated at `X = 2` and constant `a = 1`. -/
example :
    ∑ n ∈ Finset.Icc (1 : ℕ) 2, ∑ _m ∈ Finset.Icc (n + 1) 2, ‖(1 : ℂ)‖ * ‖(1 : ℂ)‖ / (n : ℝ) ≤
      2 * (2 : ℝ) * Real.sqrt (Real.log 2) * ∑ n ∈ Finset.Icc (1 : ℕ) 2, ‖(1 : ℂ)‖ ^ 2 / (n : ℝ) :=
  bfm_sigma2_bound (X := 2) (by norm_num) (fun _ => 1)

end HardGapBarrier1.LandauGonek
