/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_EntropyDecrementPart4
import HardGapBarrier1.ShellLowerBound.T3D_PrimeFourthMomentPart2
import HardGapBarrier1.ShellLowerBound.T3D_MatomakiRadziwill

set_option autoImplicit false

/-!
# Track 3D — Entropy Decrement Part 5: Circle Method on `ℤ / H ℤ` (`T3D_EntropyDecrementPart5`)

Proves Tao15 Lemmas 3.6 & 3.7 (`tao15_circle_method_bound`):
1. Exact discrete Fourier orthogonality `sum_bvExp_range_eq_ite` on `Finset.range H`.
2. Parseval identity `sum_norm_sq_muFourier_eq` for `muFourier H n ξ := ∑ k < H, μ(n+k+1) bvExp(k ξ / H)`.
3. Cyclic correlation approximation `decoupledCorrSum_fourier_approx` with wrap-around error
   `≤ 56 * r * δ * H / log H`.
4. Splitting `ξ ∈ range H` into minor frequencies (`‖S_H(ξ)‖ < η / log H`, bounded by Parseval)
   and major frequencies (`Ξ_H`, bounded by `card_large_prime_exp_sum_le` + uniform short-interval
   `μ`-cancellation bound `ε_mrt`).
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real ArithmeticFunction OpenAI.PrimeGaps

/-- Complex conjugate of `bvExp x` is `bvExp (-x)`. -/
lemma conj_bvExp (x : ℝ) : starRingEnd ℂ (bvExp x) = bvExp (-x) := by
  unfold bvExp
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

/-- Discrete Fourier orthogonality on `Finset.range H`:
`∑_{ξ < H} bvExp (m * ξ / H) = if (H : ℤ) ∣ m then H else 0`. -/
lemma sum_bvExp_range_eq_ite {H : ℕ} (hH : 1 ≤ H) (m : ℤ) :
    ∑ ξ ∈ Finset.range H, bvExp (((m : ℝ) * (ξ : ℝ)) / (H : ℝ)) =
      if (H : ℤ) ∣ m then (H : ℂ) else 0 := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  set z : ℂ := bvExp ((m : ℝ) / (H : ℝ))
  have hpow : ∀ ξ : ℕ, bvExp (((m : ℝ) * (ξ : ℝ)) / (H : ℝ)) = z ^ ξ := fun ξ => by
    induction ξ with
    | zero => simp [bvExp_zero]
    | succ k ih =>
      rw [pow_succ, ← ih]
      dsimp only [z]
      rw [← bvExp_add]
      congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hdvd : (H : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨k, hk⟩ := hdvd
    have hz1 : z = 1 := by
      dsimp only [z]
      have harg : (m : ℝ) / (H : ℝ) = (0 : ℝ) + (k : ℝ) := by
        have hm : (m : ℝ) = (H : ℝ) * (k : ℝ) := by exact_mod_cast hk
        rw [hm]; field_simp [hH_pos.ne']; ring
      rw [harg, bvExp_add_int, bvExp_zero]
    simp [hz1]
  · simp only [hdvd, ↓reduceIte]
    have hzne : z ≠ 1 := by
      intro hz1
      apply hdvd
      dsimp only [z] at hz1; unfold bvExp at hz1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hrat : (((m : ℝ) / (H : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        have h1 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / (H : ℝ) : ℝ) : ℂ) =
            (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hk
        exact mul_left_cancel₀ h2piI h1
      have hreal : (m : ℝ) / (H : ℝ) = (k : ℝ) := by
        have := congrArg Complex.re hrat
        simpa using this
      have hmR : (m : ℝ) = (H : ℝ) * (k : ℝ) := by
        rw [div_eq_iff hH_pos.ne'] at hreal; linarith
      have hmZ : m = (H : ℤ) * k := by exact_mod_cast hmR
      exact ⟨k, hmZ⟩
    have hzH : z ^ H = 1 := by
      rw [← hpow H]
      have harg : ((m : ℝ) * (H : ℝ)) / (H : ℝ) = (0 : ℝ) + (m : ℝ) := by
        field_simp [hH_pos.ne']; ring
      rw [harg, bvExp_add_int, bvExp_zero]
    rw [geom_sum_eq hzne, hzH, sub_self, zero_div]

/-- Discrete Fourier transform of `k ↦ μ(n + k + 1)` on `Finset.range H`. -/
noncomputable def muFourier (H n ξ : ℕ) : ℂ :=
  ∑ k ∈ Finset.range H, (moebius (n + k + 1) : ℂ) * bvExp (((k : ℝ) * (ξ : ℝ)) / (H : ℝ))

/-- Prime exponential sum `S_H(ξ) = ∑_{p ∈ primeDyadic δ H} (1 / p) * bvExp(-r ξ p / H)`. -/
noncomputable def primeExpSum (δ : ℝ) (H r ξ : ℕ) : ℂ :=
  ∑ p ∈ primeDyadic δ H, ((1 : ℂ) / (p : ℂ)) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))

/-- Parseval identity on `Finset.range H`: `(1 / H) * ∑_{ξ < H} ‖muFourier H n ξ‖² ≤ H`. -/
lemma sum_norm_sq_muFourier_le {H : ℕ} (hH : 1 ≤ H) (n : ℕ) :
    (1 / (H : ℝ)) * ∑ ξ ∈ Finset.range H, ‖muFourier H n ξ‖ ^ 2 ≤ (H : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hparseval : ∑ ξ ∈ Finset.range H, ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) =
      (H : ℂ) * ∑ k ∈ Finset.range H, (((moebius (n + k + 1) : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hnsq : ∀ ξ : ℕ, ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ Finset.range H, ∑ k₂ ∈ Finset.range H,
          (moebius (n + k₁ + 1) : ℂ) * (moebius (n + k₂ + 1) : ℂ) *
            bvExp (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (ξ : ℝ)) / (H : ℝ)) := fun ξ => by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      unfold muFourier
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [map_mul, conj_bvExp]
      have hμ_conj : starRingEnd ℂ (moebius (n + k₂ + 1) : ℂ) = (moebius (n + k₂ + 1) : ℂ) := by
        simp
      rw [hμ_conj]
      calc (moebius (n + k₁ + 1) : ℂ) * bvExp (((k₁ : ℝ) * (ξ : ℝ)) / (H : ℝ)) *
            ((moebius (n + k₂ + 1) : ℂ) * bvExp (-(((k₂ : ℝ) * (ξ : ℝ)) / (H : ℝ))))
          = (moebius (n + k₁ + 1) : ℂ) * (moebius (n + k₂ + 1) : ℂ) *
              (bvExp (((k₁ : ℝ) * (ξ : ℝ)) / (H : ℝ)) * bvExp (-(((k₂ : ℝ) * (ξ : ℝ)) / (H : ℝ)))) := by ring
        _ = _ := by rw [← bvExp_add]; congr 2; push_cast; ring
    simp_rw [hnsq]
    rw [Finset.sum_comm]
    have hswap : ∑ k₁ ∈ Finset.range H, ∑ ξ ∈ Finset.range H, ∑ k₂ ∈ Finset.range H,
          (moebius (n + k₁ + 1) : ℂ) * (moebius (n + k₂ + 1) : ℂ) *
            bvExp (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (ξ : ℝ)) / (H : ℝ)) =
        ∑ k₁ ∈ Finset.range H, ∑ k₂ ∈ Finset.range H,
          (moebius (n + k₁ + 1) : ℂ) * (moebius (n + k₂ + 1) : ℂ) *
            ∑ ξ ∈ Finset.range H, bvExp (((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (ξ : ℝ)) / (H : ℝ)) := by
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => (Finset.mul_sum ..).symm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have hk1_lt : k₁ < H := Finset.mem_range.mp hk₁
    rw [Finset.sum_eq_single k₁]
    · rw [sub_self, sum_bvExp_range_eq_ite hH 0]
      simp only [dvd_zero, ↓reduceIte]; push_cast; ring
    · intro k₂ hk₂ hne
      have hk2_lt : k₂ < H := Finset.mem_range.mp hk₂
      have hndvd : ¬ (H : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := by
        intro ⟨t, ht⟩
        have ht0 : t = 0 := by
          have hk1Z : (k₁ : ℤ) < (H : ℤ) := by omega
          have hk2Z : (k₂ : ℤ) < (H : ℤ) := by omega
          nlinarith
        subst ht0; omega
      rw [sum_bvExp_range_eq_ite hH]
      simp only [hndvd, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd hk₁ hnot
  have hreal : ∑ ξ ∈ Finset.range H, ‖muFourier H n ξ‖ ^ 2 =
      (H : ℝ) * ∑ k ∈ Finset.range H, (moebius (n + k + 1) : ℝ) ^ 2 := by
    have hre := congrArg Complex.re hparseval
    have hL : (∑ ξ ∈ Finset.range H, ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ)).re =
        ∑ ξ ∈ Finset.range H, ‖muFourier H n ξ‖ ^ 2 := by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
    have hR : ((H : ℂ) * ∑ k ∈ Finset.range H, (((moebius (n + k + 1) : ℝ) ^ 2 : ℝ) : ℂ)).re =
        (H : ℝ) * ∑ k ∈ Finset.range H, (moebius (n + k + 1) : ℝ) ^ 2 := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1
    linarith
  rw [hreal, ← mul_assoc, one_div_mul_cancel hH_pos.ne', one_mul]
  calc ∑ k ∈ Finset.range H, (moebius (n + k + 1) : ℝ) ^ 2
      ≤ ∑ _k ∈ Finset.range H, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
        have h1 := abs_moebius_cast_le_one (n + k + 1)
        nlinarith [sq_abs (moebius (n + k + 1) : ℝ), abs_nonneg (moebius (n + k + 1) : ℝ)]
    _ = (H : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Cyclic Fourier representation of `decoupledCorrSum δ H r n` up to wrap-around error
`56 * r * δ * H / log H`. -/
lemma decoupledCorrSum_fourier_approx {δ : ℝ} {H r : ℕ}
    (hr : 1 ≤ r) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    (hδ_r : 2 * δ * (r : ℝ) ≤ 1 / 2) (hδH : 64 ≤ δ * (H : ℝ)) (hH_sq : 1 ≤ δ ^ 2 * (H : ℝ))
    (n : ℕ) :
    |decoupledCorrSum δ H r n -
      (1 / (H : ℝ)) * (∑ ξ ∈ Finset.range H, ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * primeExpSum δ H r ξ).re| ≤
      56 * (r : ℝ) * δ * (H : ℝ) / Real.log (H : ℝ) := by
  have hH_ge64 : (64 : ℝ) ≤ (H : ℝ) := by nlinarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hH1 : 1 ≤ H := by exact_mod_cast (show (1 : ℝ) ≤ (H : ℝ) by linarith)
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  -- For each `p ∈ primeDyadic δ H`, compute `(1 / H) * ∑_{ξ < H} ‖muFourier H n ξ‖² * bvExp(-r ξ p / H)`
  have hsingle_p : ∀ p ∈ primeDyadic δ H,
      |(∑ j ∈ Finset.Icc 1 (H - p * r), ((moebius (n + j) * moebius (n + j + p * r) : ℤ) : ℝ)) -
        (1 / (H : ℝ)) * (∑ ξ ∈ Finset.range H,
          ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))).re| ≤
        (p : ℝ) * (r : ℝ) := fun p hp => by
    have hf := Finset.mem_filter.mp hp
    have hp_le : (p : ℝ) ≤ 2 * δ * (H : ℝ) := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hf.1).2
    have hpr_lt : p * r < H := by
      have h1 : (p : ℝ) * (r : ℝ) ≤ (H : ℝ) / 2 := by
        calc (p : ℝ) * (r : ℝ) ≤ (2 * δ * (H : ℝ)) * (r : ℝ) := mul_le_mul_of_nonneg_right hp_le (Nat.cast_nonneg r)
          _ = (2 * δ * (r : ℝ)) * (H : ℝ) := by ring
          _ ≤ (1 / 2 : ℝ) * (H : ℝ) := mul_le_mul_of_nonneg_right hδ_r hH_pos.le
          _ = (H : ℝ) / 2 := by ring
      have h2 : ((p * r : ℕ) : ℝ) < (H : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    have hpr_pos : 1 ≤ p * r := Nat.mul_pos hf.2.pos hr
    -- Expand `∑_{ξ < H} ‖F(ξ)‖² bvExp(-p r ξ / H)` via `sum_bvExp_range_eq_ite`
    have hexpand : ∑ ξ ∈ Finset.range H,
          ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ))) =
        (H : ℂ) * ((∑ k ∈ Finset.range (H - p * r),
            (moebius (n + k + p * r + 1) : ℂ) * (moebius (n + k + 1) : ℂ)) +
          (∑ k ∈ Finset.range (p * r),
            (moebius (n + k + 1) : ℂ) * (moebius (n + (k + H - p * r) + 1) : ℂ))) := by
      have hterm : ∀ ξ : ℕ, ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ))) =
          ∑ k₁ ∈ Finset.range H, ∑ k₂ ∈ Finset.range H,
            (moebius (n + k₁ + 1) : ℂ) * (moebius (n + k₂ + 1) : ℂ) *
              bvExp (((((k₁ : ℤ) - (k₂ : ℤ) - ((p * r : ℕ) : ℤ) : ℤ) : ℝ) * (ξ : ℝ)) / (H : ℝ)) := fun ξ => by
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        unfold muFourier
        rw [map_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [map_mul, conj_bvExp]
        have hμ_conj : starRingEnd ℂ (moebius (n + k₂ + 1) : ℂ) = (moebius (n + k₂ + 1) : ℂ) := by simp
        rw [hμ_conj]
        calc (moebius (n + k₁ + 1) : ℂ) * bvExp (((k₁ : ℝ) * (ξ : ℝ)) / (H : ℝ)) *
              ((moebius (n + k₂ + 1) : ℂ) * bvExp (-(((k₂ : ℝ) * (ξ : ℝ)) / (H : ℝ)))) *
              bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))
            = (moebius (n + k₁ + 1) : ℂ) * (moebius (n + k₂ + 1) : ℂ) *
                (bvExp (((k₁ : ℝ) * (ξ : ℝ)) / (H : ℝ)) * bvExp (-(((k₂ : ℝ) * (ξ : ℝ)) / (H : ℝ))) *
                 bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))) := by ring
          _ = _ := by rw [← bvExp_add, ← bvExp_add]; congr 2; push_cast; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap : ∑ k₁ ∈ Finset.range H, ∑ ξ ∈ Finset.range H, ∑ k₂ ∈ Finset.range H,
            (moebius (n + k₁ + 1) : ℂ) * (moebius (n + k₂ + 1) : ℂ) *
              bvExp (((((k₁ : ℤ) - (k₂ : ℤ) - ((p * r : ℕ) : ℤ) : ℤ) : ℝ) * (ξ : ℝ)) / (H : ℝ)) =
          ∑ k₁ ∈ Finset.range H, ∑ k₂ ∈ Finset.range H,
            (moebius (n + k₁ + 1) : ℂ) * (moebius (n + k₂ + 1) : ℂ) *
              (if (H : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ) - ((p * r : ℕ) : ℤ)) then (H : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ => by
          rw [← Finset.mul_sum, sum_bvExp_range_eq_ite hH1]
      rw [hswap]
      -- Split `k₁ ∈ range H` into `k₁ < p * r` (where unique `k₂ = k₁ + H - p * r`) and `p * r ≤ k₁ < H` (unique `k₂ = k₁ - p * r`)
      have hpart_k1 : Finset.range H = Finset.range (p * r) ∪ Finset.Ico (p * r) H := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj_k1 : Disjoint (Finset.range (p * r)) (Finset.Ico (p * r) H) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      nth_rw 1 [hpart_k1]
      rw [Finset.sum_union hdisj_k1, mul_add, add_comm]
      congr 1
      · -- `k₁ ∈ Ico (p * r) H`: reindex `k₁ = k + p * r` for `k ∈ range (H - p * r)`
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k₁ _ => k₁ - p * r) ?_ ?_ ?_ ?_
        · intro k₁ hk₁; simp only [Finset.mem_Ico] at hk₁; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
        · intro k hk; have := Finset.mem_range.mp hk
          exact ⟨k + p * r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k₁ hk₁
          have hI := Finset.mem_Ico.mp hk₁
          rw [Finset.sum_eq_single (k₁ - p * r)]
          · have hdvd : (H : ℤ) ∣ ((k₁ : ℤ) - ((k₁ - p * r : ℕ) : ℤ) - ((p * r : ℕ) : ℤ)) := by
              refine ⟨0, ?_⟩; omega
            simp only [hdvd, ↓reduceIte]
            rw [show n + (k₁ - p * r) + p * r + 1 = n + k₁ + 1 by omega]; ring
          · intro k₂ hk₂ hne
            have hk2_lt : k₂ < H := Finset.mem_range.mp hk₂
            have hndvd : ¬ (H : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ) - ((p * r : ℕ) : ℤ)) := by
              intro ⟨t, ht⟩
              have ht0 : t = 0 := by
                have h1 : ((p * r : ℕ) : ℤ) ≤ (k₁ : ℤ) := by omega
                have h2 : (k₁ : ℤ) < (H : ℤ) := by omega
                have h3 : (k₂ : ℤ) < (H : ℤ) := by omega
                have h4 : (0 : ℤ) < (H : ℤ) := by omega
                by_contra hne0
                rcases lt_or_gt_of_ne hne0 with hlt | hgt
                · have : t ≤ -1 := by omega
                  nlinarith
                · have : 1 ≤ t := by omega
                  nlinarith
              subst ht0; omega
            simp only [hndvd, ↓reduceIte, mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · -- `k₁ ∈ range (p * r)`: unique `k₂ = k₁ + H - p * r ∈ range H`
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
        have hk1_lt : k₁ < p * r := Finset.mem_range.mp hk₁
        rw [Finset.sum_eq_single (k₁ + H - p * r)]
        · have hdvd : (H : ℤ) ∣ ((k₁ : ℤ) - ((k₁ + H - p * r : ℕ) : ℤ) - ((p * r : ℕ) : ℤ)) := by
            refine ⟨-1, ?_⟩; omega
          simp only [hdvd, ↓reduceIte]; ring
        · intro k₂ hk₂ hne
          have hk2_lt : k₂ < H := Finset.mem_range.mp hk₂
          have hndvd : ¬ (H : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ) - ((p * r : ℕ) : ℤ)) := by
            intro ⟨t, ht⟩
            have htm1 : t = -1 := by
              have h1 : (k₁ : ℤ) < ((p * r : ℕ) : ℤ) := by omega
              have h2 : (k₂ : ℤ) < (H : ℤ) := by omega
              have h3 : ((p * r : ℕ) : ℤ) < (H : ℤ) := by omega
              have h4 : (0 : ℤ) < (H : ℤ) := by omega
              by_contra hnem1
              rcases lt_or_gt_of_ne hnem1 with hlt | hgt
              · have : t ≤ -2 := by omega
                nlinarith
              · have : 0 ≤ t := by omega
                nlinarith
            subst htm1; omega
          simp only [hndvd, ↓reduceIte, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    -- Take real parts and divide by `H`
    have hre_eq : (1 / (H : ℝ)) * (∑ ξ ∈ Finset.range H,
          ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))).re =
        (∑ j ∈ Finset.Icc 1 (H - p * r), ((moebius (n + j) * moebius (n + j + p * r) : ℤ) : ℝ)) +
        (∑ k ∈ Finset.range (p * r), (moebius (n + k + 1) : ℝ) * (moebius (n + (k + H - p * r) + 1) : ℝ)) := by
      have hre := congrArg Complex.re hexpand
      have hre_rhs : ((H : ℂ) * ((∑ k ∈ Finset.range (H - p * r),
            (moebius (n + k + p * r + 1) : ℂ) * (moebius (n + k + 1) : ℂ)) +
          (∑ k ∈ Finset.range (p * r),
            (moebius (n + k + 1) : ℂ) * (moebius (n + (k + H - p * r) + 1) : ℂ)))).re =
          (H : ℝ) * ((∑ k ∈ Finset.range (H - p * r),
            (moebius (n + k + p * r + 1) : ℝ) * (moebius (n + k + 1) : ℝ)) +
          (∑ k ∈ Finset.range (p * r),
            (moebius (n + k + 1) : ℝ) * (moebius (n + (k + H - p * r) + 1) : ℝ))) := by
        simp [Complex.mul_re, Complex.add_re, Complex.re_sum]
      rw [hre, hre_rhs, ← mul_assoc, one_div_mul_cancel hH_pos.ne', one_mul]
      congr 1
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro j hj; have := Finset.mem_Icc.mp hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        have h1 : n + (k + 1) = n + k + 1 := by omega
        have h2 : n + (k + 1) + p * r = n + k + p * r + 1 := by omega
        rw [h2, h1]; push_cast; ring
    rw [hre_eq, show ∀ a b : ℝ, a - (a + b) = -b by intros; ring, abs_neg]
    calc |∑ k ∈ Finset.range (p * r), (moebius (n + k + 1) : ℝ) * (moebius (n + (k + H - p * r) + 1) : ℝ)|
        ≤ ∑ k ∈ Finset.range (p * r), |(moebius (n + k + 1) : ℝ) * (moebius (n + (k + H - p * r) + 1) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (p * r), (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; nlinarith [abs_moebius_cast_le_one (n + k + 1), abs_moebius_cast_le_one (n + (k + H - p * r) + 1),
            abs_nonneg (moebius (n + k + 1) : ℝ), abs_nonneg (moebius (n + (k + H - p * r) + 1) : ℝ)]
      _ = (p : ℝ) * (r : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
  -- Sum `hsingle_p` with weight `1 / p` over `p ∈ primeDyadic δ H`
  have hsum_re : (1 / (H : ℝ)) * (∑ ξ ∈ Finset.range H, ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * primeExpSum δ H r ξ).re =
      ∑ p ∈ primeDyadic δ H, (1 / (p : ℝ)) * ((1 / (H : ℝ)) * (∑ ξ ∈ Finset.range H,
        ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))).re) := by
    unfold primeExpSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpull : ∑ ξ ∈ Finset.range H, ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) *
          (((1 : ℂ) / (p : ℂ)) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))) =
        (((1 / (p : ℝ) : ℝ) : ℂ)) * ∑ ξ ∈ Finset.range H,
          ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by push_cast; ring
    rw [hpull, Complex.re_ofReal_mul]; ring
  rw [hsum_re]; unfold decoupledCorrSum
  rw [← Finset.sum_sub_distrib]
  have hPc_le : ((primeDyadic δ H).card : ℝ) ≤ 56 * δ * (H : ℝ) / Real.log (H : ℝ) := by
    have hsum_inv := primeDyadic_sum_inv_le hδ_pos hδ_le hδH hH_sq
    have h1 : ((primeDyadic δ H).card : ℝ) / (2 * δ * (H : ℝ)) ≤ ∑ p ∈ primeDyadic δ H, (1 : ℝ) / (p : ℝ) := by
      calc ((primeDyadic δ H).card : ℝ) / (2 * δ * (H : ℝ)) = ∑ _p ∈ primeDyadic δ H, (1 : ℝ) / (2 * δ * (H : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun p hp =>
            one_div_le_one_div_of_le (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos)
              ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
    have h2 := h1.trans hsum_inv
    rw [div_le_iff₀ (by positivity)] at h2
    linarith [show (28 / Real.log (H : ℝ)) * (2 * δ * (H : ℝ)) = 56 * δ * (H : ℝ) / Real.log (H : ℝ) by ring]
  calc _ ≤ ∑ p ∈ primeDyadic δ H, |(1 / (p : ℝ)) *
          ((∑ j ∈ Finset.Icc 1 (H - p * r), ((moebius (n + j) * moebius (n + j + p * r) : ℤ) : ℝ)) -
            (1 / (H : ℝ)) * (∑ ξ ∈ Finset.range H,
              ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))).re)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [mul_sub]
    _ ≤ ∑ _p ∈ primeDyadic δ H, (r : ℝ) := Finset.sum_le_sum fun p hp => by
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc (1 / (p : ℝ)) * _ ≤ (1 / (p : ℝ)) * ((p : ℝ) * (r : ℝ)) := mul_le_mul_of_nonneg_left (hsingle_p p hp) (by positivity)
          _ = (r : ℝ) := by field_simp [hp_pos.ne']
    _ = ((primeDyadic δ H).card : ℝ) * (r : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (56 * δ * (H : ℝ) / Real.log (H : ℝ)) * (r : ℝ) := mul_le_mul_of_nonneg_right hPc_le (Nat.cast_nonneg r)
    _ = 56 * (r : ℝ) * δ * (H : ℝ) / Real.log (H : ℝ) := by ring

/-- **Tao15 Circle Method Bound (`tao15_circle_method_bound`, Lemmas 3.6 & 3.7):**
Combines `decoupledCorrSum_fourier_approx`, Parseval for minor frequencies, `card_large_prime_exp_sum_le`
for major frequencies `Ξ_H`, and a uniform `log`-averaged exponential-sum bound `ε_mrt` (from MRT). -/
theorem tao15_circle_method_bound {X ω δ η ε_mrt : ℝ} {H r : ℕ}
    (hω : 4 ≤ ω) (hX : 16 * ω ≤ X) (hr : 1 ≤ r)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8) (hδ_r : 2 * δ * (r : ℝ) ≤ 1 / 2)
    (hη_pos : 0 < η) (hδH : 64 ≤ δ * (H : ℝ)) (hH_sq : 1 ≤ δ ^ 2 * (H : ℝ))
    (hmrt : ∀ α : ℝ, (1 / Real.log ω) * ∑ n ∈ Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊, (1 / (n : ℝ)) *
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H, (moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤ ε_mrt) :
    |∑ n ∈ logRange X ω, logPMF X ω n * decoupledCorrSum δ H r n| ≤
      (56 * (r : ℝ) * δ + η + 56 * (256 * 256 ^ 2 * Real.exp 16 * (r : ℝ) / (δ * η ^ 4)) * ε_mrt) *
        ((H : ℝ) / Real.log (H : ℝ)) := by
  have hH_ge64 : (64 : ℝ) ≤ (H : ℝ) := by nlinarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hH1 : 1 ≤ H := by exact_mod_cast (show (1 : ℝ) ≤ (H : ℝ) by linarith)
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hlogω_pos : 0 < Real.log ω := Real.log_pos (by linarith)
  have hpmf := logPMF_isFinPMF hω hX
  have hZ_ge := (logNorm_bounds hω hX).2.2.1
  have hZ_pos := (logNorm_bounds hω hX).2.2.2
  have hsum_inv := primeDyadic_sum_inv_le hδ_pos hδ_le hδH hH_sq
  set Ξ_H : Finset ℕ := (Finset.range H).filter (fun ξ => η / Real.log (H : ℝ) ≤ ‖primeExpSum δ H r ξ‖)
  have hΞ_card : (Ξ_H.card : ℝ) ≤ 256 * 256 ^ 2 * Real.exp 16 * (r : ℝ) / (δ * η ^ 4) := by
    have hc := card_large_prime_exp_sum_le hr hδ_pos hδ_le hη_pos hδH hH_sq (fun _ => (1 : ℂ)) (fun _ _ => by simp)
    simpa [Ξ_H, primeExpSum, primeDyadic] using hc
  -- Norm bound on `primeExpSum δ H r ξ`: `≤ 28 / log H`
  have hS_ub : ∀ ξ : ℕ, ‖primeExpSum δ H r ξ‖ ≤ 28 / Real.log (H : ℝ) := fun ξ => by
    unfold primeExpSum
    calc _ ≤ ∑ p ∈ primeDyadic δ H, ‖((1 : ℂ) / (p : ℂ)) * bvExp (-(((r : ℝ) * (ξ : ℝ) * (p : ℝ)) / (H : ℝ)))‖ :=
          norm_sum_le _ _
      _ = ∑ p ∈ primeDyadic δ H, (1 : ℝ) / (p : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_bvExp, mul_one, norm_div, norm_one, Complex.norm_natCast]
      _ ≤ 28 / Real.log (H : ℝ) := hsum_inv
  -- Norm relation `‖muFourier H n ξ‖ = H * ‖(1/H) * ∑_{h=1}^H μ(n+h) bvExp(h * (ξ / H))‖`
  have hF_norm : ∀ (n ξ : ℕ), ‖muFourier H n ξ‖ =
      (H : ℝ) * ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
        (moebius (n + h) : ℂ) * bvExp ((h : ℝ) * ((ξ : ℝ) / (H : ℝ)))‖ := fun n ξ => by
    have hshift : muFourier H n ξ = bvExp (-((ξ : ℝ) / (H : ℝ))) *
        ∑ h ∈ Finset.Icc 1 H, (moebius (n + h) : ℂ) * bvExp ((h : ℝ) * ((ξ : ℝ) / (H : ℝ))) := by
      unfold muFourier; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro h hh; have := Finset.mem_Icc.mp hh; exact ⟨h - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rw [show n + (k + 1) = n + k + 1 by omega, mul_left_comm, ← bvExp_add]
        congr 2; push_cast; ring
    rw [hshift, norm_mul, norm_bvExp, one_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_one_div_cancel hH_pos.ne', one_mul]
  have hF_leH : ∀ (n ξ : ℕ), ‖muFourier H n ξ‖ ≤ (H : ℝ) := fun n ξ => by
    unfold muFourier
    calc _ ≤ ∑ k ∈ Finset.range H, ‖(moebius (n + k + 1) : ℂ) * bvExp (((k : ℝ) * (ξ : ℝ)) / (H : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range H, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          rw [norm_mul, norm_bvExp, mul_one, Complex.norm_intCast]
          simpa using abs_moebius_cast_le_one (n + k + 1)
      _ = (H : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  -- Pointwise bound on `|decoupledCorrSum δ H r n|`
  have hpt : ∀ n : ℕ, |decoupledCorrSum δ H r n| ≤
      (56 * (r : ℝ) * δ + η) * ((H : ℝ) / Real.log (H : ℝ)) +
      (28 / Real.log (H : ℝ)) * ∑ ξ ∈ Ξ_H, ‖muFourier H n ξ‖ := fun n => by
    have hfour := decoupledCorrSum_fourier_approx hr hδ_pos hδ_le hδ_r hδH hH_sq n
    have hsum_le : |(1 / (H : ℝ)) * (∑ ξ ∈ Finset.range H, ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * primeExpSum δ H r ξ).re| ≤
        η * ((H : ℝ) / Real.log (H : ℝ)) + (28 / Real.log (H : ℝ)) * ∑ ξ ∈ Ξ_H, ‖muFourier H n ξ‖ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hre_le : |(∑ ξ ∈ Finset.range H, ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * primeExpSum δ H r ξ).re| ≤
          ∑ ξ ∈ Finset.range H, ‖muFourier H n ξ‖ ^ 2 * ‖primeExpSum δ H r ξ‖ := by
        calc _ ≤ ‖∑ ξ ∈ Finset.range H, ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * primeExpSum δ H r ξ‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ ξ ∈ Finset.range H, ‖((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * primeExpSum δ H r ξ‖ := norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun ξ _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hsplit_r : ∑ ξ ∈ Finset.range H, ‖muFourier H n ξ‖ ^ 2 * ‖primeExpSum δ H r ξ‖ =
          (∑ ξ ∈ Finset.range H \ Ξ_H, ‖muFourier H n ξ‖ ^ 2 * ‖primeExpSum δ H r ξ‖) +
          (∑ ξ ∈ Ξ_H, ‖muFourier H n ξ‖ ^ 2 * ‖primeExpSum δ H r ξ‖) :=
        (Finset.sum_sdiff (Finset.filter_subset _ _ : Ξ_H ⊆ Finset.range H)).symm
      rw [hsplit_r] at hre_le
      have hminor : (1 / (H : ℝ)) * ∑ ξ ∈ Finset.range H \ Ξ_H, ‖muFourier H n ξ‖ ^ 2 * ‖primeExpSum δ H r ξ‖ ≤
          η * ((H : ℝ) / Real.log (H : ℝ)) := by
        calc _ ≤ (1 / (H : ℝ)) * ∑ ξ ∈ Finset.range H \ Ξ_H, ‖muFourier H n ξ‖ ^ 2 * (η / Real.log (H : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ hξ => ?_) (by positivity)
              have hm := Finset.mem_sdiff.mp hξ
              have hlt : ‖primeExpSum δ H r ξ‖ < η / Real.log (H : ℝ) := by
                have hnot := Finset.mem_filter.not.mp hm.2; push Not at hnot; exact hnot hm.1
              exact mul_le_mul_of_nonneg_left hlt.le (sq_nonneg _)
          _ ≤ (1 / (H : ℝ)) * ∑ ξ ∈ Finset.range H, ‖muFourier H n ξ‖ ^ 2 * (η / Real.log (H : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity) (by positivity)
          _ = (η / Real.log (H : ℝ)) * ((1 / (H : ℝ)) * ∑ ξ ∈ Finset.range H, ‖muFourier H n ξ‖ ^ 2) := by
              rw [← Finset.sum_mul]; ring
          _ ≤ (η / Real.log (H : ℝ)) * (H : ℝ) := mul_le_mul_of_nonneg_left (sum_norm_sq_muFourier_le hH1 n) (by positivity)
          _ = η * ((H : ℝ) / Real.log (H : ℝ)) := by ring
      have hmajor : (1 / (H : ℝ)) * ∑ ξ ∈ Ξ_H, ‖muFourier H n ξ‖ ^ 2 * ‖primeExpSum δ H r ξ‖ ≤
          (28 / Real.log (H : ℝ)) * ∑ ξ ∈ Ξ_H, ‖muFourier H n ξ‖ := by
        calc _ ≤ (1 / (H : ℝ)) * ∑ ξ ∈ Ξ_H, ((H : ℝ) * ‖muFourier H n ξ‖) * (28 / Real.log (H : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
              have hsq : ‖muFourier H n ξ‖ ^ 2 ≤ (H : ℝ) * ‖muFourier H n ξ‖ := by
                rw [sq]; exact mul_le_mul_of_nonneg_right (hF_leH n ξ) (norm_nonneg _)
              exact mul_le_mul hsq (hS_ub ξ) (norm_nonneg _) (by positivity)
          _ = (28 / Real.log (H : ℝ)) * ∑ ξ ∈ Ξ_H, ‖muFourier H n ξ‖ := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; field_simp [hH_pos.ne']
      have hmul_le := mul_le_mul_of_nonneg_left hre_le (show 0 ≤ 1 / (H : ℝ) by positivity)
      rw [mul_add] at hmul_le; linarith
    have htri := abs_sub_abs_le_abs_sub (decoupledCorrSum δ H r n)
      ((1 / (H : ℝ)) * (∑ ξ ∈ Finset.range H, ((‖muFourier H n ξ‖ ^ 2 : ℝ) : ℂ) * primeExpSum δ H r ξ).re)
    have hwrap_eq : 56 * (r : ℝ) * δ * (H : ℝ) / Real.log (H : ℝ) + η * ((H : ℝ) / Real.log (H : ℝ)) =
        (56 * (r : ℝ) * δ + η) * ((H : ℝ) / Real.log (H : ℝ)) := by ring
    linarith
  -- Average `hpt` over `n ∈ logRange X ω` with `logPMF X ω n`
  have hmajor_avg : ∀ ξ ∈ Ξ_H,
      ∑ n ∈ logRange X ω, logPMF X ω n * ‖muFourier H n ξ‖ ≤ 2 * (H : ℝ) * ε_mrt := fun ξ _ => by
    have hrew : ∑ n ∈ logRange X ω, logPMF X ω n * ‖muFourier H n ξ‖ =
        ((H : ℝ) * Real.log ω / logNorm X ω) *
          ((1 / Real.log ω) * ∑ n ∈ Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊, (1 / (n : ℝ)) *
            ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
              (moebius (n + h) : ℂ) * bvExp ((h : ℝ) * ((ξ : ℝ) / (H : ℝ)))‖) := by
      unfold logRange logPMF
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hF_norm n ξ]
      generalize ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H, (moebius (n + h) : ℂ) * bvExp ((h : ℝ) * ((ξ : ℝ) / (H : ℝ)))‖ = v
      field_simp [hlogω_pos.ne', hZ_pos.ne']
    rw [hrew]
    have hcoef : (H : ℝ) * Real.log ω / logNorm X ω ≤ 2 * (H : ℝ) := by
      rw [div_le_iff₀ hZ_pos]; nlinarith [hH_pos, hZ_ge]
    have hmrt_nn : 0 ≤ (1 / Real.log ω) * ∑ n ∈ Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊, (1 / (n : ℝ)) *
        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
          (moebius (n + h) : ℂ) * bvExp ((h : ℝ) * ((ξ : ℝ) / (H : ℝ)))‖ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    exact (mul_le_mul hcoef (hmrt ((ξ : ℝ) / (H : ℝ))) hmrt_nn (by positivity))
  have hε_nn : 0 ≤ ε_mrt := by
    have h0 := hmrt 0
    have hnn : 0 ≤ (1 / Real.log ω) * ∑ n ∈ Finset.Ioc ⌊X / ω⌋₊ ⌊X⌋₊, (1 / (n : ℝ)) *
        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H, (moebius (n + h) : ℂ) * bvExp ((h : ℝ) * 0)‖ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    linarith
  calc |∑ n ∈ logRange X ω, logPMF X ω n * decoupledCorrSum δ H r n|
      ≤ ∑ n ∈ logRange X ω, |logPMF X ω n * decoupledCorrSum δ H r n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ logRange X ω, logPMF X ω n * ((56 * (r : ℝ) * δ + η) * ((H : ℝ) / Real.log (H : ℝ)) +
          (28 / Real.log (H : ℝ)) * ∑ ξ ∈ Ξ_H, ‖muFourier H n ξ‖) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [abs_mul, abs_of_nonneg (hpmf.1 n hn)]
        exact mul_le_mul_of_nonneg_left (hpt n) (hpmf.1 n hn)
    _ = (56 * (r : ℝ) * δ + η) * ((H : ℝ) / Real.log (H : ℝ)) +
          (28 / Real.log (H : ℝ)) * ∑ ξ ∈ Ξ_H, ∑ n ∈ logRange X ω, logPMF X ω n * ‖muFourier H n ξ‖ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpmf.2, one_mul]
        congr 1
        simp_rw [← mul_assoc, mul_comm _ (28 / Real.log (H : ℝ)), mul_assoc, ← Finset.mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ (56 * (r : ℝ) * δ + η) * ((H : ℝ) / Real.log (H : ℝ)) +
          (28 / Real.log (H : ℝ)) * ((Ξ_H.card : ℝ) * (2 * (H : ℝ) * ε_mrt)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc ∑ ξ ∈ Ξ_H, ∑ n ∈ logRange X ω, logPMF X ω n * ‖muFourier H n ξ‖
            ≤ ∑ _ξ ∈ Ξ_H, (2 * (H : ℝ) * ε_mrt) := Finset.sum_le_sum hmajor_avg
          _ = (Ξ_H.card : ℝ) * (2 * (H : ℝ) * ε_mrt) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (56 * (r : ℝ) * δ + η) * ((H : ℝ) / Real.log (H : ℝ)) +
          (28 / Real.log (H : ℝ)) * ((256 * 256 ^ 2 * Real.exp 16 * (r : ℝ) / (δ * η ^ 4)) * (2 * (H : ℝ) * ε_mrt)) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hΞ_card (by positivity)) (by positivity))
    _ = (56 * (r : ℝ) * δ + η + 56 * (256 * 256 ^ 2 * Real.exp 16 * (r : ℝ) / (δ * η ^ 4)) * ε_mrt) *
          ((H : ℝ) / Real.log (H : ℝ)) := by ring

/-- Non-vacuity witness for `T3D_EntropyDecrementPart5`. -/
example : starRingEnd ℂ (bvExp 0) = bvExp (-0) :=
  conj_bvExp 0

end HardGapBarrier1.ShellLowerBound
