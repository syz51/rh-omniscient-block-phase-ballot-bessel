/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperBounds

/-!
# Paper B2-5 Wave 2A — General-`λ` Prime-Square Shell Bounds (`GenHarperSqShells`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) 3-branch prime-square
shell decomposition and diagonal/tail bounds for general `(k, λ, M_w, β_K, r, ε)`:
1. `Q_sq_x_split_shells`, `norm_Q_sq_tiny_le`, and `norm_Q_sq_all_le`: exact dyadic shell partition
   and `M_w * L_2 T` ceiling.
2. `genSqShell_small_diag_le` (`≤ 2^{-m}`, independent of `M_w` via `abs_w_lambda_small_u_le_two`)
   and `genSqShell_large_diag_le` (`≤ M_w² 2^{-m}`).
3. `genSqSmallLen_le` & `genSqLargeLen_le` (both `≤ T^{ε / 4}`), `genSqLarge_decay_le`, and
   `genSmooth_le_pow` (feeding `GenHarperSqMajorant.gen_sq_majorant_pointwise`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open MultiscaleBulk.Bulk
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg Z_lam_anti)

namespace MultiscaleBulk.OptLambda

noncomputable section

/-! ## 1. Prime-Square Dyadic Shell Partition & Uniform Ceilings -/

lemma Q_sq_x_split_shells {x δ : ℝ} (m₀ : ℕ) (s : ℂ) :
    Q_sq_x x δ s =
      (∑ p ∈ (primeSet (Real.sqrt x)).filter (fun p => p ≤ 2 ^ m₀),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) +
      ∑ m ∈ Finset.Icc m₀ (sqMax x),
        ∑ p ∈ sqShell x m, c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s) := by
  unfold Q_sq_x
  rw [← Finset.sum_filter_add_sum_filter_not (primeSet (Real.sqrt x)) (fun p => p ≤ 2 ^ m₀)]
  congr 1
  have hdisj : ∀ m₁ ∈ Finset.Icc m₀ (sqMax x), ∀ m₂ ∈ Finset.Icc m₀ (sqMax x),
      m₁ ≠ m₂ → Disjoint (sqShell x m₁) (sqShell x m₂) := by
    intro m₁ _ m₂ _ hne
    rw [Finset.disjoint_left]; intro p h1 h2
    have h1' := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1
    have h2' := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1
    have h1u : p ≤ 2 ^ (m₁ + 1) := h1'.2.trans (min_le_left _ _)
    have h2u : p ≤ 2 ^ (m₂ + 1) := h2'.2.trans (min_le_left _ _)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, primeSet, Finset.mem_Icc, Finset.mem_biUnion, sqShell, Finset.mem_Ioc,
    not_le, le_min_iff]
  constructor
  · rintro ⟨⟨⟨hp2, hp_sq⟩, hpr⟩, hgt⟩
    have hp_pos : 0 < p := hpr.pos
    have hm_lt : p ≤ 2 ^ (Nat.log 2 (p - 1) + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1); omega
    have hm_le : 2 ^ Nat.log 2 (p - 1) ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
    have hm_ge : m₀ ≤ Nat.log 2 (p - 1) := by
      by_contra hlt; push Not at hlt
      have : 2 ^ (Nat.log 2 (p - 1) + 1) ≤ 2 ^ m₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hm_hi : Nat.log 2 (p - 1) ≤ sqMax x := by
      unfold sqMax; exact Nat.log_mono_right (by omega)
    exact ⟨Nat.log 2 (p - 1), ⟨hm_ge, hm_hi⟩, ⟨⟨by omega, by omega, hp_sq⟩, hpr⟩⟩
  · rintro ⟨m, ⟨hm0, _⟩, ⟨⟨hgt, _, hp_sq⟩, hpr⟩⟩
    have hpow : 2 ^ m₀ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm0
    exact ⟨⟨⟨hpr.two_le, hp_sq⟩, hpr⟩, by omega⟩

lemma norm_sq_cpow_half (p : ℕ) (hp : 1 ≤ p) (t : ℝ) :
    ‖((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = (1 : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by positivity
  rw [show (((p ^ 2 : ℕ) : ℂ)) = ((((p ^ 2 : ℕ) : ℝ) : ℂ)) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  norm_num

lemma norm_prime_cpow_half (p : ℕ) (hp : 1 ≤ p) (t : ℝ) :
    ‖(p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = (1 : ℝ) / Real.sqrt (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, one_div]

lemma norm_Q_sq_tiny_le {T lam β : ℝ} {m₀ : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam) (hβ : 0 < β)
    (hx2 : 2 ≤ T ^ β)
    (hsmall : (2 * Real.log ((2 ^ m₀ : ℕ) : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1)
    (t : ℝ) :
    ‖∑ p ∈ (primeSet (Real.sqrt (T ^ β))).filter (fun p => p ≤ 2 ^ m₀),
      c_primeSq (T ^ β) (shiftDelta T lam β) p *
        ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ (m₀ : ℝ) + 64 := by
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hsub : (primeSet (Real.sqrt (T ^ β))).filter (fun p => p ≤ 2 ^ m₀) ⊆
      primeSet (max 2 ((2 ^ m₀ : ℕ) : ℝ)) := fun p hp => by
    obtain ⟨hp1, hple⟩ := Finset.mem_filter.mp hp
    have hpr := primeSet_prime _ p hp1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, ?_⟩, hpr⟩
    exact Nat.le_floor ((by exact_mod_cast hple : (p : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ)).trans (le_max_right _ _))
  have hterm : ∀ p ∈ (primeSet (Real.sqrt (T ^ β))).filter (fun p => p ≤ 2 ^ m₀),
      ‖c_primeSq (T ^ β) (shiftDelta T lam β) p *
        ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ (1 : ℝ) / (p : ℝ) := fun p hp => by
    obtain ⟨hp1, hple⟩ := Finset.mem_filter.mp hp
    have hpr := primeSet_prime _ p hp1
    have hp_sq : (p : ℝ) ^ 2 ≤ T ^ β := by
      have h1 : (p : ℝ) ≤ Real.sqrt (T ^ β) :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2 : (p : ℝ) ≤ (⌊Real.sqrt (T ^ β)⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.sqrt_nonneg _))
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt (T ^ β)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = T ^ β := Real.sq_sqrt (by linarith)
    have hsm : (2 * Real.log (p : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1 := by
      have hlp : Real.log (p : ℝ) ≤ Real.log ((2 ^ m₀ : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hple)
      have hK : 0 ≤ 10 + 2 * Z_lam lam := by linarith [Z_lam_nonneg hlam]
      have h1 : 2 * Real.log (p : ℝ) / Real.log (T ^ β) ≤ 2 * Real.log ((2 ^ m₀ : ℕ) : ℝ) / Real.log (T ^ β) :=
        div_le_div_of_nonneg_right (by linarith) hlogx.le
      exact (mul_le_mul_of_nonneg_right h1 hK).trans hsmall
    rw [norm_mul, norm_sq_cpow_half p hpr.one_le t]
    have hc := norm_c_primeSq_small_le_one hT hlam hβ hx2 hpr hp_sq hsm
    nlinarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  have hmert := sum_inv_prime_le (x := max 2 ((2 ^ m₀ : ℕ) : ℝ)) (le_max_left _ _)
  change ∑ p ∈ primeSet (max 2 ((2 ^ m₀ : ℕ) : ℝ)), (1 : ℝ) / (p : ℝ) ≤
    Real.log (Real.log (max 2 ((2 ^ m₀ : ℕ) : ℝ))) + 64 at hmert
  have hll : Real.log (Real.log (max 2 ((2 ^ m₀ : ℕ) : ℝ))) ≤ (m₀ : ℝ) := by
    have hlog_le : Real.log (max 2 ((2 ^ m₀ : ℕ) : ℝ)) ≤ (m₀ : ℝ) + 1 := by
      have hmax : max 2 ((2 ^ m₀ : ℕ) : ℝ) ≤ Real.exp ((m₀ : ℝ) + 1) := by
        apply max_le
        · have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          exact this.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m₀]))
        · rw [Nat.cast_pow, Nat.cast_ofNat]
          have h2e : (2 : ℝ) ^ m₀ ≤ (Real.exp 1) ^ m₀ :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) m₀
          rw [← Real.exp_nat_mul, mul_one] at h2e
          exact h2e.trans (Real.exp_le_exp.mpr (by linarith))
      exact (Real.log_le_log (by positivity) hmax).trans_eq (Real.log_exp _)
    have hlog_pos : 0 < Real.log (max 2 ((2 ^ m₀ : ℕ) : ℝ)) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_left _ _))
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  calc _ ≤ ∑ p ∈ (primeSet (Real.sqrt (T ^ β))).filter (fun p => p ≤ 2 ^ m₀),
          ‖c_primeSq (T ^ β) (shiftDelta T lam β) p *
            ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ (primeSet (Real.sqrt (T ^ β))).filter (fun p => p ≤ 2 ^ m₀), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ primeSet (max 2 ((2 ^ m₀ : ℕ) : ℝ)), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (m₀ : ℝ) + 64 := by linarith

lemma norm_Q_sq_all_le {T lam β M_w : ℝ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hx2 : 4 ≤ T ^ β) (hL2 : 64 ≤ L_2 T) (hMw1 : 1 ≤ M_w)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) (t : ℝ) :
    ‖Q_sq_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M_w * L_2 T := by
  unfold Q_sq_x
  have hsq2 : 2 ≤ Real.sqrt (T ^ β) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hx2
  have hsqT : Real.sqrt (T ^ β) ≤ T := by
    have h1 : T ^ β ≤ T := by
      calc T ^ β ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
        _ = T := Real.rpow_one T
    calc Real.sqrt (T ^ β) ≤ Real.sqrt T := Real.sqrt_le_sqrt h1
      _ ≤ T := by
          have : T ≤ T ^ 2 := by nlinarith
          exact (Real.sqrt_le_iff).mpr ⟨by linarith, this⟩
  have hterm : ∀ p ∈ primeSet (Real.sqrt (T ^ β)),
      ‖c_primeSq (T ^ β) (shiftDelta T lam β) p *
        ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        (M_w / 2) * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
    have hpr := primeSet_prime _ p hp
    have hp_sq : (p : ℝ) ^ 2 ≤ T ^ β := by
      have h1 : (p : ℝ) ≤ Real.sqrt (T ^ β) :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊Real.sqrt (T ^ β)⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.sqrt_nonneg _))
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt (T ^ β)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = T ^ β := Real.sq_sqrt (by linarith)
    rw [norm_mul, norm_sq_cpow_half p hpr.one_le t]
    exact mul_le_mul_of_nonneg_right (norm_c_primeSq_le hT hlam hβ0 (by linarith) hpr hp_sq hMw) (by positivity)
  have hmert := sum_inv_prime_le hsq2
  change ∑ p ∈ primeSet (Real.sqrt (T ^ β)), (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (Real.sqrt (T ^ β))) + 64 at hmert
  have hll : Real.log (Real.log (Real.sqrt (T ^ β))) ≤ L_2 T :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by positivity) hsqT)
  calc _ ≤ ∑ p ∈ primeSet (Real.sqrt (T ^ β)), (M_w / 2) * ((1 : ℝ) / (p : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (M_w / 2) * ∑ p ∈ primeSet (Real.sqrt (T ^ β)), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (M_w / 2) * (L_2 T + 64) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ M_w * L_2 T := by nlinarith

/-! ## 2. Small & Large Prime-Square Shell Diagonal, Length & Decay Bounds -/

lemma genSqShell_small_diag_le {T lam β : ℝ} {m : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hβ : 0 < β) (hx2 : 2 ≤ T ^ β)
    (hsmall : (2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1) :
    ∑ p ∈ sqShell (T ^ β) m,
      ‖c_primeSq (T ^ β) (shiftDelta T lam β) p‖ ^ 2 / ((p ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hterm : ∀ p ∈ sqShell (T ^ β) m,
      ‖c_primeSq (T ^ β) (shiftDelta T lam β) p‖ ^ 2 / ((p ^ 2 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((2 : ℝ) ^ m) ^ 2 := fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    have hIoc := Finset.mem_Ioc.mp hmem.1
    have hpr := hmem.2
    have hple : p ≤ 2 ^ (m + 1) := hIoc.2.trans (min_le_left _ _)
    have hp_sq : (p : ℝ) ^ 2 ≤ T ^ β := by
      have h1 : (p : ℝ) ≤ Real.sqrt (T ^ β) :=
        (by exact_mod_cast (hIoc.2.trans (min_le_right _ _)) : (p : ℝ) ≤ (⌊Real.sqrt (T ^ β)⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.sqrt_nonneg _))
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt (T ^ β)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = T ^ β := Real.sq_sqrt (by linarith)
    have hsm : (2 * Real.log (p : ℝ) / Real.log (T ^ β)) * (10 + 2 * Z_lam lam) ≤ 1 := by
      have hlp : Real.log (p : ℝ) ≤ Real.log ((2 ^ (m + 1) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hple)
      have hK : 0 ≤ 10 + 2 * Z_lam lam := by linarith [Z_lam_nonneg hlam]
      have h1 : 2 * Real.log (p : ℝ) / Real.log (T ^ β) ≤ 2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log (T ^ β) :=
        div_le_div_of_nonneg_right (by linarith) hlogx.le
      exact (mul_le_mul_of_nonneg_right h1 hK).trans hsmall
    have hc := norm_c_primeSq_small_le_one hT hlam hβ hx2 hpr hp_sq hsm
    have hc2 : ‖c_primeSq (T ^ β) (shiftDelta T lam β) p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (c_primeSq (T ^ β) (shiftDelta T lam β) p)]
    have hpgt : (2 : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast hIoc.1.le
    have hp2 : ((2 : ℝ) ^ m) ^ 2 ≤ ((p ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hpgt 2
    exact div_le_div₀ zero_le_one hc2 (by positivity) hp2
  have hcard : (sqShell (T ^ β) m).card ≤ 2 ^ m := by
    have hsub : sqShell (T ^ β) m ⊆ Finset.Ioc (2 ^ m) (2 ^ (m + 1)) := fun p hp => by
      have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨hIoc.1, hIoc.2.trans (min_le_left _ _)⟩
    calc (sqShell (T ^ β) m).card ≤ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).card := Finset.card_le_card hsub
      _ = 2 ^ (m + 1) - 2 ^ m := Nat.card_Ioc _ _
      _ = 2 ^ m := by rw [pow_succ]; omega
  calc ∑ p ∈ sqShell (T ^ β) m, ‖c_primeSq (T ^ β) (shiftDelta T lam β) p‖ ^ 2 / ((p ^ 2 : ℕ) : ℝ)
      ≤ ∑ _p ∈ sqShell (T ^ β) m, (1 : ℝ) / ((2 : ℝ) ^ m) ^ 2 := Finset.sum_le_sum hterm
    _ = ((sqShell (T ^ β) m).card : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ m) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ m) * ((1 : ℝ) / ((2 : ℝ) ^ m) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ((2 : ℝ) ^ m)⁻¹ := by field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]
    _ = (2 : ℝ) ^ (-(m : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

lemma genSqShell_large_diag_le {T lam β M_w : ℝ} {m : ℕ} (hT : 1000 ≤ T) (hlam : 0 < lam)
    (hβ : 0 < β) (hx2 : 2 ≤ T ^ β) (hMw1 : 1 ≤ M_w)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) :
    ∑ p ∈ sqShell (T ^ β) m,
      ‖c_primeSq (T ^ β) (shiftDelta T lam β) p‖ ^ 2 / ((p ^ 2 : ℕ) : ℝ) ≤
        M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)) := by
  have hterm : ∀ p ∈ sqShell (T ^ β) m,
      ‖c_primeSq (T ^ β) (shiftDelta T lam β) p‖ ^ 2 / ((p ^ 2 : ℕ) : ℝ) ≤
        M_w ^ 2 / ((2 : ℝ) ^ m) ^ 2 := fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    have hIoc := Finset.mem_Ioc.mp hmem.1
    have hpr := hmem.2
    have hp_sq : (p : ℝ) ^ 2 ≤ T ^ β := by
      have h1 : (p : ℝ) ≤ Real.sqrt (T ^ β) :=
        (by exact_mod_cast (hIoc.2.trans (min_le_right _ _)) : (p : ℝ) ≤ (⌊Real.sqrt (T ^ β)⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.sqrt_nonneg _))
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt (T ^ β)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = T ^ β := Real.sq_sqrt (by linarith)
    have hc := norm_c_primeSq_le hT hlam hβ hx2 hpr hp_sq hMw
    have hc2 : ‖c_primeSq (T ^ β) (shiftDelta T lam β) p‖ ^ 2 ≤ M_w ^ 2 := by
      nlinarith [norm_nonneg (c_primeSq (T ^ β) (shiftDelta T lam β) p)]
    have hpgt : (2 : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast hIoc.1.le
    have hp2 : ((2 : ℝ) ^ m) ^ 2 ≤ ((p ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hpgt 2
    exact div_le_div₀ (sq_nonneg _) hc2 (by positivity) hp2
  have hcard : (sqShell (T ^ β) m).card ≤ 2 ^ m := by
    have hsub : sqShell (T ^ β) m ⊆ Finset.Ioc (2 ^ m) (2 ^ (m + 1)) := fun p hp => by
      have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨hIoc.1, hIoc.2.trans (min_le_left _ _)⟩
    calc (sqShell (T ^ β) m).card ≤ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).card := Finset.card_le_card hsub
      _ = 2 ^ (m + 1) - 2 ^ m := Nat.card_Ioc _ _
      _ = 2 ^ m := by rw [pow_succ]; omega
  calc ∑ p ∈ sqShell (T ^ β) m, ‖c_primeSq (T ^ β) (shiftDelta T lam β) p‖ ^ 2 / ((p ^ 2 : ℕ) : ℝ)
      ≤ ∑ _p ∈ sqShell (T ^ β) m, M_w ^ 2 / ((2 : ℝ) ^ m) ^ 2 := Finset.sum_le_sum hterm
    _ = ((sqShell (T ^ β) m).card : ℝ) * (M_w ^ 2 / ((2 : ℝ) ^ m) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ m) * (M_w ^ 2 / ((2 : ℝ) ^ m) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = M_w ^ 2 * ((2 : ℝ) ^ m)⁻¹ := by field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]
    _ = M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

lemma genSqLargeLen_le {k M_w ε T : ℝ} (hε : 0 < ε) (hT : 1000 ≤ T) (m : ℕ) :
    (((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m : ℕ) : ℝ) ≤ T ^ (ε / 4) := by
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set r_m := genSqLargeR k M_w ε T m
  have hr_le : (r_m : ℝ) ≤ (ε / 8) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2) := by
    have hmin : r_m ≤ Nat.floor ((ε / 8) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2)) := min_le_right _ _
    exact le_trans (by exact_mod_cast hmin) (Nat.floor_le (by positivity))
  have hexp_le : (2 * ((m + 1 : ℕ) : ℝ) * (r_m : ℝ)) * Real.log 2 ≤ (ε / 4) * Real.log T := by
    have hmul := mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) * Real.log 2)
    have hrew : 2 * ((m + 1 : ℕ) : ℝ) * Real.log 2 * ((ε / 8) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2)) =
        (ε / 4) * Real.log T := by field_simp [hm1_pos.ne', hlog2.ne']; ring
    linarith
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hTpos]
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  linarith

lemma genSqSmallLen_le {ε T : ℝ} {m : ℕ} (hT : 1000 ≤ T)
    (hm : ((2 ^ m : ℕ) : ℝ) ≤ (L_2 T) ^ 2)
    (hL2 : 10 ≤ L_2 T)
    (hbig : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T) :
    (((2 ^ (2 * (m + 1))) ^ sqSmallR m : ℕ) : ℝ) ≤ T ^ (ε / 4) := by
  have hTpos : 0 < T := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hr_le : (sqSmallR m : ℝ) ≤ 2 * (L_2 T) ^ 2 := by
    unfold sqSmallR
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8))).le
    have h2 : (2 : ℝ) ^ ((5 : ℝ) * (m : ℝ) / 8) ≤ (2 : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [Real.rpow_natCast] at h2
    have hm' : (2 : ℝ) ^ m ≤ (L_2 T) ^ 2 := by simpa using hm
    nlinarith
  have hm1_log2 : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * (L_2 T) ^ 2) := by
    have h2m1 : (2 : ℝ) ^ (m + 1) ≤ 2 * (L_2 T) ^ 2 := by
      have hm' : (2 : ℝ) ^ m ≤ (L_2 T) ^ 2 := by simpa using hm
      rw [pow_succ]; linarith
    have hlog := Real.log_le_log (by positivity) h2m1
    rw [Real.log_pow] at hlog; exact hlog
  have hexp_le : (2 * ((m + 1 : ℕ) : ℝ) * (sqSmallR m : ℝ)) * Real.log 2 ≤ (ε / 4) * Real.log T := by
    calc (2 * ((m + 1 : ℕ) : ℝ) * (sqSmallR m : ℝ)) * Real.log 2
        = 2 * (sqSmallR m : ℝ) * (((m + 1 : ℕ) : ℝ) * Real.log 2) := by ring
      _ ≤ 2 * (2 * (L_2 T) ^ 2) * Real.log (2 * (L_2 T) ^ 2) :=
          mul_le_mul (by linarith) hm1_log2 (by positivity) (by positivity)
      _ ≤ 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) := by
          have hlog_nn : 0 ≤ Real.log (2 * (L_2 T) ^ 2) := Real.log_nonneg (by nlinarith)
          nlinarith
      _ ≤ (ε / 4) * Real.log T := hbig
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hTpos]
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Large prime-square shell Cauchy-Schwarz decay bound (uniform in `β_K ≤ ε / 16`). -/
lemma genSqLarge_decay_le {k M_w ε β T : ℝ} {m : ℕ}
    (hk : 0 < k) (hMw1 : 1 ≤ M_w) (hε0 : 0 < ε) (_hβ0 : 0 < β) (hβ_hi : β ≤ ε / 16)
    (hT : 1000 ≤ T)
    (hm_lo : (L_2 T) ^ 2 < ((2 ^ m : ℕ) : ℝ))
    (hm_hi : m ≤ sqMax (T ^ β))
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T) :
    Real.sqrt ((((genSqLargeR k M_w ε T m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ genSqLargeR k M_w ε T m) ≤
      ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) *
        Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T) := by
  have hL2_1024 : 1024 ≤ L_2 T := le_trans (le_max_left _ _) hL2_big
  have hL2_pos : 0 < L_2 T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set r_m := genSqLargeR k M_w ε T m
  set r_cap := Nat.ceil (40 * (k ^ 2 + k + 10) * M_w * L_2 T)
  set r_len := Nat.floor ((ε / 8) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2))
  have hm20 : 20 ≤ m := by
    by_contra hlt; push Not at hlt
    have hpow : (2 ^ m : ℕ) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : ((2 ^ m : ℕ) : ℝ) ≤ (2 ^ 19 : ℕ) := by exact_mod_cast hpow
    have h2 : ((2 ^ 19 : ℕ) : ℝ) ≤ 1024 ^ 2 := by norm_num
    nlinarith
  have hm_r : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm20
  have hprod_ge10 : 10 ≤ (k ^ 2 + k + 10) * M_w * L_2 T := by
    have h1 : 10 ≤ (k ^ 2 + k + 10) * M_w := by nlinarith
    nlinarith
  -- Step 1: base ratio `≤ 2^{-m/5}`
  have hbase_le : ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2 ≤
      (2 : ℝ) ^ (-(m : ℝ) / 5) := by
    have hsq : ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2 = (2 : ℝ) ^ (-(m : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hsq, div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    have hpow_comb : (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(-(m : ℝ) / 5)) =
        (2 : ℝ) ^ (-(3 : ℝ) * (m : ℝ) / 5) * (2 : ℝ) ^ (-(m : ℝ) / 5) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    have hrm_le : (r_m : ℝ) ≤ 41 * (k ^ 2 + k + 10) * M_w * L_2 T := by
      have h1 : r_m ≤ r_cap := min_le_left _ _
      have h2 : (r_cap : ℝ) ≤ 40 * (k ^ 2 + k + 10) * M_w * L_2 T + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h3 : (r_m : ℝ) ≤ (r_cap : ℝ) := by exact_mod_cast h1
      nlinarith
    have h2m_big : (L_2 T) ^ (6 / 5 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) * (m : ℝ) / 5) := by
      have hm_lt' : (L_2 T) ^ 2 ≤ (2 : ℝ) ^ m := by
        have : (L_2 T) ^ 2 ≤ ((2 ^ m : ℕ) : ℝ) := hm_lo.le
        simpa using this
      have hpow := Real.rpow_le_rpow (sq_nonneg _) hm_lt' (by norm_num : (0 : ℝ) ≤ 3 / 5)
      rw [← Real.rpow_natCast (L_2 T) 2, ← Real.rpow_mul hL2_pos.le,
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)] at hpow
      convert hpow using 2; norm_num; ring
    have hcoeff_le1 : (r_m : ℝ) * M_w ^ 2 ≤ (2 : ℝ) ^ ((3 : ℝ) * (m : ℝ) / 5) := by
      have hL2_5 : 41 * (k ^ 2 + k + 10) * M_w ^ 3 ≤ (L_2 T) ^ (1 / 5 : ℝ) := by
        have h1 : (41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ (5 : ℕ) ≤ L_2 T := le_trans (le_max_right _ _) hL2_big
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      have hmul : 41 * (k ^ 2 + k + 10) * M_w ^ 3 * L_2 T ≤ (L_2 T) ^ (6 / 5 : ℝ) := by
        calc 41 * (k ^ 2 + k + 10) * M_w ^ 3 * L_2 T
            ≤ (L_2 T) ^ (1 / 5 : ℝ) * (L_2 T) ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hL2_5 hL2_pos.le
          _ = (L_2 T) ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add hL2_pos]; norm_num
      calc (r_m : ℝ) * M_w ^ 2 ≤ (41 * (k ^ 2 + k + 10) * M_w * L_2 T) * M_w ^ 2 :=
            mul_le_mul_of_nonneg_right hrm_le (sq_nonneg _)
        _ = 41 * (k ^ 2 + k + 10) * M_w ^ 3 * L_2 T := by ring
        _ ≤ (L_2 T) ^ (6 / 5 : ℝ) := hmul
        _ ≤ (2 : ℝ) ^ ((3 : ℝ) * (m : ℝ) / 5) := h2m_big
    have hprod1 : (r_m : ℝ) * M_w ^ 2 * (2 : ℝ) ^ (-(3 : ℝ) * (m : ℝ) / 5) ≤ 1 := by
      rw [show -(3 : ℝ) * (m : ℝ) / 5 = -((3 : ℝ) * (m : ℝ) / 5) by ring, Real.rpow_neg (by norm_num),
        ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos (by norm_num) _)]
      exact hcoeff_le1
    calc (r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ))) * (2 : ℝ) ^ (-(-(m : ℝ) / 5))
        = (r_m : ℝ) * M_w ^ 2 * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(-(m : ℝ) / 5))) := by ring
      _ = ((r_m : ℝ) * M_w ^ 2 * (2 : ℝ) ^ (-(3 : ℝ) * (m : ℝ) / 5)) * (2 : ℝ) ^ (-(m : ℝ) / 5) := by
          rw [hpow_comb]; ring
      _ ≤ 1 * (2 : ℝ) ^ (-(m : ℝ) / 5) := mul_le_mul_of_nonneg_right hprod1 (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-(m : ℝ) / 5) := one_mul _
  -- Step 2: `sqrt ((2^{-m/5})^{r_m}) = exp(-(m * r_m * log 2) / 10)`
  have hsqrt_le : Real.sqrt ((((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r_m) ≤
      Real.exp (-((m : ℝ) * (r_m : ℝ) * Real.log 2 / 10)) := by
    have h1 := Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hbase_le r_m)
    refine h1.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1; ring
  refine hsqrt_le.trans ?_
  -- Step 3: Split on `r_m = r_cap` vs `r_m = r_len`
  rcases min_cases r_cap r_len with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · -- Branch `r_m = r_cap ≥ 40 (k^2 + k + 10) M_w L_2 T`
    have hr_ge : 40 * (k ^ 2 + k + 10) * M_w * L_2 T ≤ (r_m : ℝ) := by
      dsimp only [r_m]; unfold genSqLargeR; rw [hmin]; exact Nat.le_ceil _
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (m : ℝ) * Real.log 2 + 20 * (k ^ 2 + k + 10) * M_w * L_2 T ≤
        (m : ℝ) * (r_m : ℝ) * Real.log 2 / 10 := by
      have ha : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * (r_m : ℝ) * Real.log 2 / 20 := by
        have hr20 : 20 ≤ (r_m : ℝ) := by nlinarith
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) by linarith) hlog2_pos.le]
      have hb : 20 * (k ^ 2 + k + 10) * M_w * L_2 T ≤ (m : ℝ) * (r_m : ℝ) * Real.log 2 / 20 := by
        have hmr : 20 * (r_m : ℝ) ≤ (m : ℝ) * (r_m : ℝ) := by nlinarith
        have hmr2 : 10 * (r_m : ℝ) ≤ (m : ℝ) * (r_m : ℝ) * Real.log 2 := by
          calc 10 * (r_m : ℝ) = (20 * (r_m : ℝ)) * (1 / 2) := by ring
            _ ≤ ((m : ℝ) * (r_m : ℝ)) * Real.log 2 := mul_le_mul hmr hlog2_half (by norm_num) (by positivity)
        linarith
      linarith
    have hexp_split : Real.exp (-((m : ℝ) * (r_m : ℝ) * Real.log 2 / 10)) ≤
        (2 : ℝ) ^ (-(m : ℝ)) * Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
      apply Real.exp_le_exp.mpr; linarith
    have hpos_add : 0 ≤ (1 / (2 * Real.log T)) * Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T) := by positivity
    linarith
  · -- Branch `r_m = r_len = ⌊(ε / 8) log T / ((m + 1) log 2)⌋`
    have hm_log_le : (m : ℝ) * Real.log 2 ≤ (β / 2) * Real.log T := by
      have h2m_le : (2 : ℝ) ^ m ≤ Real.sqrt (T ^ β) := by
        have h1 : 2 ^ m ≤ ⌊Real.sqrt (T ^ β)⌋₊ := by
          have hnz : ⌊Real.sqrt (T ^ β)⌋₊ ≠ 0 := by
            intro h0; unfold sqMax at hm_hi; rw [h0, Nat.log_zero_right] at hm_hi; omega
          exact (Nat.pow_le_pow_right (by norm_num) hm_hi).trans (Nat.pow_log_le_self 2 hnz)
        exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.sqrt_nonneg _))
      have hlog := Real.log_le_log (by positivity) h2m_le
      rw [Real.log_pow, Real.log_sqrt (Real.rpow_nonneg (by linarith) _),
        Real.log_rpow (by linarith)] at hlog
      linarith
    have hm1_log_le : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ (ε / 16) * Real.log T := by
      have hlog2_small : Real.log 2 ≤ (ε / 32) * Real.log T := by
        have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have h2 : (1280 : ℝ) ≤ ε * Real.log T := by linarith
        linarith
      push_cast; nlinarith
    have hq_ge2 : 2 ≤ (ε / 8) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hr_ge : (ε / 16) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2) ≤ (r_m : ℝ) := by
      dsimp only [r_m]; unfold genSqLargeR; rw [hmin]; dsimp only [r_len]
      have hf := (Nat.sub_one_lt_floor ((ε / 8) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2))).le
      have hhalf : (ε / 16) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2) =
          ((ε / 8) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2)) / 2 := by ring
      linarith
    have hratio : (1 / 2 : ℝ) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; push_cast; linarith
    have hexp_ge : (ε / 320) * Real.log T ≤ (m : ℝ) * (r_m : ℝ) * Real.log 2 / 10 := by
      have h1 : (m : ℝ) * ((ε / 16) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2)) * Real.log 2 / 10 =
          ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((ε / 160) * Real.log T) := by
        field_simp [hlog2_pos.ne', (show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity)]; ring
      have h2 : (m : ℝ) * ((ε / 16) * Real.log T / (((m + 1 : ℕ) : ℝ) * Real.log 2)) * Real.log 2 / 10 ≤
          (m : ℝ) * (r_m : ℝ) * Real.log 2 / 10 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_ge (by linarith)) hlog2_pos.le
      have h3 : (ε / 320) * Real.log T ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((ε / 160) * Real.log T) := by
        have := mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ (ε / 160) * Real.log T)
        linarith
      linarith
    have hlog2T : Real.log (2 * Real.log T) ≤ L_2 T + 2 := by
      rw [Real.log_mul (by norm_num) hlogT_pos.ne']; unfold L_2; linarith [Real.log_two_lt_d9]
    have hbig_div : 20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2 ≤ (ε / 320) * Real.log T := by
      linarith
    have hexp_main : Real.exp (-((m : ℝ) * (r_m : ℝ) * Real.log 2 / 10)) ≤
        (1 / (2 * Real.log T)) * Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T) := by
      rw [show (1 / (2 * Real.log T)) = Real.exp (-Real.log (2 * Real.log T)) by
            rw [Real.exp_neg, Real.exp_log (by positivity), one_div],
        ← Real.exp_add]
      apply Real.exp_le_exp.mpr; linarith
    have hpos_add : 0 ≤ (2 : ℝ) ^ (-(m : ℝ)) * Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T) := by positivity
    linarith

/-- If `n` is `P`-smooth with every `p ∈ P` bounded by `B ≥ 1` and `Ω(n) ≤ m`, then `n ≤ B ^ m`. -/
lemma genSmooth_le_pow {P : Finset ℕ} {B m n : ℕ}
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

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `genSqLargeLen_le` yields `≤ T^{ε/4}` for concrete parameters. -/
example :
    (((2 ^ (2 * (10 + 1))) ^ genSqLargeR 1 1 (1 / 4) 10000 10 : ℕ) : ℝ) ≤ (10000 : ℝ) ^ ((1 / 4 : ℝ) / 4) :=
  genSqLargeLen_le (by norm_num) (by norm_num) 10

end MultiscaleBulk.OptLambda
