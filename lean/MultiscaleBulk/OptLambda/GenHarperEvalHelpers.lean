/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperPointwise

/-!
# Paper B2-5 Wave 2A — General Harper `BFM` Evaluation Helpers (`GenHarperEvalHelpers`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) reusable evaluation
helpers shared across Regions 1–4 of the general-`(k, λ, C₂, M_w, β_K, r, ε)` Harper engine:
1. Weighted discrete Cauchy-Schwarz (`weighted_cauchy_schwarz`), convolution homogeneity
   (`dirichletConv_homogeneous`), and smooth-support vanishing (`vanish_of_smoothOn_le`).
2. `BFM` length & prime-shift helpers (`bfm_Xlen_of_rpow`, `bfm_keff_of_beta`), geometric sums
   (`sum_two_pow_neg_Icc_le_one`, `gen_region2_geom_sum_le`), and `sqMax_le_logT`.
3. `genExpCoeff` / `genExpAboveCoeff` length, truncation, diagonal, and prime-power recursion
   lemmas (`two_le_genExpLen`, `genExpCoeff_diag_le`, `genExpAboveCoeff_diag_le`,
   `genExpCoeff_prime_pow_rec`, `genExpAboveCoeff_prime_pow_rec`).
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
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg Z_lam_anti W_delta)

namespace MultiscaleBulk.OptLambda

noncomputable section

/-! ## 1. Discrete Cauchy-Schwarz, Homogeneity & `BFM` Condition Helpers -/

/-- Weighted discrete Cauchy-Schwarz inequality over a finite set of zeros. -/
lemma weighted_cauchy_schwarz {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x) :
    ∑ x ∈ s, w x * (a x * b x) ≤
      Real.sqrt (∑ x ∈ s, w x * a x ^ 2) * Real.sqrt (∑ x ∈ s, w x * b x ^ 2) := by
  have h1 : (∑ x ∈ s, (Real.sqrt (w x) * a x) * (Real.sqrt (w x) * b x)) ^ 2 ≤
      (∑ x ∈ s, (Real.sqrt (w x) * a x) ^ 2) * (∑ x ∈ s, (Real.sqrt (w x) * b x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun x => Real.sqrt (w x) * a x) (fun x => Real.sqrt (w x) * b x)
  have hlhs : ∑ x ∈ s, (Real.sqrt (w x) * a x) * (Real.sqrt (w x) * b x) =
      ∑ x ∈ s, w x * (a x * b x) :=
    Finset.sum_congr rfl fun x hx => by
      calc (Real.sqrt (w x) * a x) * (Real.sqrt (w x) * b x)
          = (Real.sqrt (w x) * Real.sqrt (w x)) * (a x * b x) := by ring
        _ = w x * (a x * b x) := by rw [Real.mul_self_sqrt (hw x hx)]
  have hrhs1 : ∑ x ∈ s, (Real.sqrt (w x) * a x) ^ 2 = ∑ x ∈ s, w x * a x ^ 2 :=
    Finset.sum_congr rfl fun x hx => by rw [mul_pow, Real.sq_sqrt (hw x hx)]
  have hrhs2 : ∑ x ∈ s, (Real.sqrt (w x) * b x) ^ 2 = ∑ x ∈ s, w x * b x ^ 2 :=
    Finset.sum_congr rfl fun x hx => by rw [mul_pow, Real.sq_sqrt (hw x hx)]
  rw [hlhs, hrhs1, hrhs2] at h1
  have hnn : 0 ≤ ∑ x ∈ s, w x * (a x * b x) :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (mul_nonneg (ha x hx) (hb x hx))
  have hnn1 : 0 ≤ ∑ x ∈ s, w x * a x ^ 2 :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  have hsq := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq hnn, Real.sqrt_mul hnn1] at hsq

/-- Convolution of two homogeneous sequences (`Ω = m₁` and `Ω = m₂`) is homogeneous of degree `m₁ + m₂`. -/
lemma dirichletConv_homogeneous {a b : ℕ → ℂ} {m₁ m₂ : ℕ}
    (ha : ∀ n, n.primeFactorsList.length ≠ m₁ → a n = 0)
    (hb : ∀ n, n.primeFactorsList.length ≠ m₂ → b n = 0) :
    ∀ n : ℕ, n.primeFactorsList.length ≠ m₁ + m₂ → dirichletConv a b n = 0 := by
  intro n hne
  unfold dirichletConv
  refine Finset.sum_eq_zero fun d hd => ?_
  by_cases h1 : d.primeFactorsList.length = m₁
  · by_cases h2 : (n / d).primeFactorsList.length = m₂
    · exfalso
      obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hd0 : d ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact hn0 hmul.symm
      have hq0 : n / d ≠ 0 := fun h => by rw [h, mul_zero] at hmul; exact hn0 hmul.symm
      have hperm := Nat.perm_primeFactorsList_mul hd0 hq0
      rw [hmul] at hperm
      have hlen := hperm.length_eq
      rw [List.length_append, h1, h2] at hlen
      exact hne hlen
    · rw [hb _ h2, mul_zero]
  · rw [ha _ h1, zero_mul]

/-- Smooth support of `blockHomCoeff P m c`. -/
lemma gen_blockHomCoeff_smooth (P : Finset ℕ) (m : ℕ) (c : ℕ → ℂ) :
    ∀ n : ℕ, ¬isSmoothOn P n → blockHomCoeff P m c n = 0 := fun n hnot => by
  unfold blockHomCoeff; simp [hnot]

/-- Smooth support of `sqHomCoeff P m c`. -/
lemma gen_sqHomCoeff_smooth (P : Finset ℕ) (m : ℕ) (c : ℕ → ℂ) :
    ∀ n : ℕ, ¬isSmoothOn P n → sqHomCoeff P m c n = 0 := fun n hnot => by
  unfold sqHomCoeff
  have h : ¬∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m := by
    rintro ⟨q, rfl, hsm, _⟩
    exact hnot (by rw [sq]; simpa [Finset.union_idempotent] using isSmoothOn_mul hsm hsm)
  simp [h]

/-- Smooth support on a prime set bounded by `B` implies vanishing when a prime `> B` divides `n`. -/
lemma vanish_of_smoothOn_le {P : Finset ℕ} {B : ℝ} {a : ℕ → ℂ}
    (hB : ∀ p ∈ P, (p : ℝ) ≤ B) (hsm : ∀ n, ¬isSmoothOn P n → a n = 0) :
    ∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0 := by
  intro n ⟨p, hp, hpd, hgt⟩
  by_cases hn0 : n = 0
  · subst hn0; exact hsm 0 (fun h => by have := h.1; omega)
  · apply hsm n; intro h
    have hmem : p ∈ P := h.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩)
    linarith [hB p hmem]

/-- Length condition `(X : ℝ) * (log (X * T))² ≤ T` from `X ≤ T^{1 - ε/2}` and `2 L_2 T + 4 ≤ (ε/2) log T`. -/
lemma bfm_Xlen_of_rpow {X : ℕ} {T ε : ℝ} (hX1 : 1 ≤ X) (hT : 1000 ≤ T) (hε0 : 0 < ε) (_hε4 : ε ≤ 1 / 4)
    (hX_le : (X : ℝ) ≤ T ^ (1 - ε / 2))
    (hT_big : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T) :
    (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T := by
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hXT_le : (X : ℝ) * T ≤ T ^ (2 : ℕ) := by
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have h1 : (X : ℝ) ≤ T := by
      calc (X : ℝ) ≤ T ^ (1 - ε / 2) := hX_le
        _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
        _ = T := Real.rpow_one T
    rw [sq]; exact mul_le_mul_of_nonneg_right h1 hTpos.le
  have hlogXT : Real.log ((X : ℝ) * T) ≤ 2 * Real.log T := by
    calc Real.log ((X : ℝ) * T) ≤ Real.log (T ^ (2 : ℕ)) := Real.log_le_log (by positivity) hXT_le
      _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring
  have hlogXT_nn : 0 ≤ Real.log ((X : ℝ) * T) := by
    have hX1' : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    exact Real.log_nonneg (by nlinarith)
  have hsq : (Real.log ((X : ℝ) * T)) ^ 2 ≤ T ^ (ε / 2) := by
    have h1 : (Real.log ((X : ℝ) * T)) ^ 2 ≤ 4 * (Real.log T) ^ 2 := by
      have := pow_le_pow_left₀ hlogXT_nn hlogXT 2; linarith
    have h4 : 4 * (Real.log T) ^ 2 ≤ Real.exp (2 * L_2 T + 4) := by
      rw [Real.exp_add, show 2 * L_2 T = Real.log ((Real.log T) ^ 2) by
        unfold L_2; rw [Real.log_pow]; push_cast; ring, Real.exp_log (sq_pos_of_pos hlogT)]
      have he4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      nlinarith [sq_nonneg (Real.log T)]
    have h2 : Real.exp (2 * L_2 T + 4) ≤ T ^ (ε / 2) := by
      rw [Real.rpow_def_of_pos hTpos, mul_comm (Real.log T)]
      exact Real.exp_le_exp.mpr hT_big
    linarith
  calc (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2
      ≤ T ^ (1 - ε / 2) * T ^ (ε / 2) := mul_le_mul hX_le hsq (sq_nonneg _) (Real.rpow_nonneg hTpos.le _)
    _ = T ^ ((1 - ε / 2) + ε / 2) := (Real.rpow_add hTpos _ _).symm
    _ = T := by norm_num

/-- `k_eff` prime-shift condition at `B = T^{β_K}` from `2 * k_eff * β_K ≤ 1` and large `log T`. -/
lemma bfm_keff_of_beta {T β_K k_eff : ℝ} (hT : 1000 ≤ T) (_hβ0 : 0 < β_K) (_hk : 0 ≤ k_eff)
    (hprod : 2 * k_eff * β_K ≤ 1)
    (hlogT : k_eff * (Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ (1 / 2) * Real.log T) :
    k_eff * (Real.log (T ^ β_K) + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤
      Real.log T := by
  have hTpos : 0 < T := by linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  rw [Real.log_rpow hTpos]
  have h1 : k_eff * (β_K * Real.log T) ≤ (1 / 2) * Real.log T := by
    calc k_eff * (β_K * Real.log T) = (k_eff * β_K) * Real.log T := by ring
      _ ≤ (1 / 2) * Real.log T := mul_le_mul_of_nonneg_right (by linarith) hlogT_nn
  linarith

/-- Geometric sum `∑ m ∈ Icc a b, 2^{-m} ≤ 1` whenever `1 ≤ a`. -/
lemma sum_two_pow_neg_Icc_le_one {a b : ℕ} (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Icc a b, (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 := by
  have hsub : Finset.Icc a b ⊆ (Finset.range (b + 1)).image (fun d => d + 1) := by
    intro m hm; obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hle : ∑ m ∈ Finset.Icc a b, (2 : ℝ) ^ (-(m : ℝ)) ≤
      ∑ d ∈ Finset.range (b + 1), (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d) := by
    have hinj : Set.InjOn (fun d : ℕ => d + 1) ((Finset.range (b + 1)) : Set ℕ) :=
      fun _ _ _ _ h => by dsimp only at h; omega
    have heq : ∑ d ∈ Finset.range (b + 1), (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d) =
        ∑ m ∈ (Finset.range (b + 1)).image (fun d : ℕ => d + 1), (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [Finset.sum_image (f := fun m : ℕ => (2 : ℝ) ^ (-(m : ℝ))) hinj]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, pow_succ', mul_inv]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (by norm_num) _
  have hgeom : ∑ d ∈ Finset.range (b + 1), (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d) ≤ 1 := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (b + 1) := by positivity
    have hrew : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (b + 1) - 1) / ((1 / 2 : ℝ) - 1)) =
        1 - (1 / 2 : ℝ) ^ (b + 1) := by ring
    linarith
  exact hle.trans hgeom

/-- Helper: `sqMax (T ^ β) ≤ Real.log T` for `β ≤ 1` and `T ≥ 1000`. -/
lemma sqMax_le_logT {T β : ℝ} (hT : 1000 ≤ T) (hβ1 : β ≤ 1) :
    (sqMax (T ^ β) : ℝ) ≤ Real.log T := by
  unfold sqMax
  by_cases h0 : ⌊Real.sqrt (T ^ β)⌋₊ = 0
  · rw [h0, Nat.log_zero_right, Nat.cast_zero]; exact Real.log_nonneg (by linarith)
  · have hpow : (2 : ℝ) ^ Nat.log 2 ⌊Real.sqrt (T ^ β)⌋₊ ≤ Real.sqrt (T ^ β) :=
      (by exact_mod_cast Nat.pow_log_le_self 2 h0 : (2 : ℝ) ^ Nat.log 2 ⌊Real.sqrt (T ^ β)⌋₊ ≤ (⌊Real.sqrt (T ^ β)⌋₊ : ℝ)).trans
        (Nat.floor_le (Real.sqrt_nonneg _))
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_sqrt (Real.rpow_nonneg (by linarith) _),
      Real.log_rpow (by linarith)] at hlog
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊Real.sqrt (T ^ β)⌋₊)]

/-- Geometric sum helper for Region 2: `∑_{j=1}^K (K - j + 1) * exp(-4 / β_j) ≤ 2`. -/
lemma gen_region2_geom_sum_le {β_K r : ℝ} (hβ : 0 < β_K) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((K - j + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K j) ≤ 2 := by
  have hterm : ∀ j ∈ Finset.Icc 1 K,
      ((K - j + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K j) ≤
        Real.exp (-((K - j : ℕ) : ℝ)) := by
    intro j hj
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    set d := K - j
    have hinv_β : (1 + (d : ℝ) * (r - 1)) / β_K ≤ 1 / genBeta β_K r K j := by
      unfold genBeta
      have hr_pow : 1 + (d : ℝ) * (r - 1) ≤ r ^ d := by
        simpa [sub_add_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) d
      have h1 : 1 / (β_K * r ^ (-(d : ℝ))) = r ^ d / β_K := by
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
        field_simp [hβ.ne', pow_ne_zero d (by linarith : r ≠ 0)]
      rw [h1]; exact div_le_div_of_nonneg_right hr_pow hβ.le
    have h4_le : 4 / β_K + 16 * (d : ℝ) ≤ 4 / genBeta β_K r K j := by
      have h1 : 4 * ((1 + (d : ℝ) * (r - 1)) / β_K) = 4 / β_K + (d : ℝ) * (4 * (r - 1) / β_K) := by ring
      have h2 : 4 * (1 / genBeta β_K r K j) = 4 / genBeta β_K r K j := by ring
      have h3 := mul_le_mul_of_nonneg_left hinv_β (by norm_num : (0 : ℝ) ≤ 4)
      have h4 : 16 ≤ 4 * (r - 1) / β_K := by
        rw [le_div_iff₀ hβ]
        have : β_K ≤ (r - 1) / 4 := by nlinarith
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ Real.exp ((d : ℝ)) := by
      push_cast; exact Real.add_one_le_exp (d : ℝ)
    have hneg_le : -4 / genBeta β_K r K j ≤ -(4 / β_K + 16 * (d : ℝ)) := by
      rw [neg_div]; linarith
    calc ((d + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K j)
        ≤ Real.exp (d : ℝ) * Real.exp (-(4 / β_K + 16 * (d : ℝ))) :=
          mul_le_mul hd1_le (Real.exp_le_exp.mpr hneg_le) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((d : ℝ) - 4 / β_K - 16 * (d : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(d : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hβ, Nat.cast_nonneg (α := ℝ) d])
  have hinj : ∑ j ∈ Finset.Icc 1 K, Real.exp (-((K - j : ℕ) : ℝ)) ≤ ∑ d ∈ Finset.range K, Real.exp (-(d : ℝ)) := by
    have hsub : (Finset.Icc 1 K).image (fun j => K - j) ⊆ Finset.range K := by
      intro d hd; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      have := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega)
    have hinj' : Set.InjOn (fun j => K - j) ((Finset.Icc 1 K) : Set ℕ) := fun j₁ hj₁ j₂ hj₂ heq => by
      dsimp only at heq
      have h1 := Finset.mem_Icc.mp hj₁; have h2 := Finset.mem_Icc.mp hj₂; omega
    rw [← Finset.sum_image (f := fun d : ℕ => Real.exp (-(d : ℝ))) hinj']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
  have hgeom : ∑ d ∈ Finset.range K, Real.exp (-(d : ℝ)) ≤ 2 := by
    have heq : ∑ d ∈ Finset.range K, Real.exp (-(d : ℝ)) = ∑ d ∈ Finset.range K, (Real.exp (-1)) ^ d :=
      Finset.sum_congr rfl fun d _ => by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq, geom_sum_eq (ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num)))]
    have he1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hnn : 0 ≤ Real.exp (-1) ^ K := pow_nonneg (Real.exp_pos _).le K
    have hrew : (Real.exp (-1) ^ K - 1) / (Real.exp (-1) - 1) = (1 - Real.exp (-1) ^ K) / (1 - Real.exp (-1)) := by
      have h1 : Real.exp (-1) - 1 ≠ 0 := by linarith
      have h2 : 1 - Real.exp (-1) ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    rw [hrew]
    calc (1 - Real.exp (-1) ^ K) / (1 - Real.exp (-1))
        ≤ 1 / (1 / 2) := div_le_div₀ zero_le_one (by linarith) (by norm_num) (by linarith)
      _ = 2 := by norm_num
  exact (Finset.sum_le_sum hterm).trans (hinj.trans hgeom)

/-! ## 2. `genExpCoeff` / `genExpAboveCoeff` Structural, Diagonal & Recursion Lemmas -/

/-- `2 ≤ genExpLen k' β_K r A_step M_w K T ℓ` whenever `4 ≤ x_0`. -/
lemma two_le_genExpLen {k' β_K r A_step M_w T : ℝ} {K ℓ : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0) :
    2 ≤ genExpLen k' β_K r A_step M_w K T ℓ := by
  have hge1 : ∀ i, 1 ≤ ⌊genCutoff β_K r K T i⌋₊ ^ genR k' β_K r A_step M_w K i := fun i =>
    one_le_pow₀ (Nat.le_floor (by
      have h := hx0.trans (genCutoff_mono hβ hr1 (by linarith : (1 : ℝ) ≤ T) K (Nat.zero_le i))
      norm_num; linarith))
  have h0 : 2 ≤ ⌊genCutoff β_K r K T 0⌋₊ ^ genR k' β_K r A_step M_w K 0 := by
    have hfl : 4 ≤ ⌊genCutoff β_K r K T 0⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hR : 2 ≤ genR k' β_K r A_step M_w K 0 := by unfold genR; omega
    calc 2 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ genR k' β_K r A_step M_w K 0 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ ⌊genCutoff β_K r K T 0⌋₊ ^ genR k' β_K r A_step M_w K 0 := Nat.pow_le_pow_left hfl _
  unfold genExpLen
  induction ℓ with
  | zero => simpa [multiExpLen] using h0
  | succ ℓ ih =>
    unfold multiExpLen
    have h1 := hge1 (ℓ + 1)
    nlinarith

lemma genBlock_smooth_trunc {β_K r T : ℝ} (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T)
    (K : ℕ) (hx0 : 4 ≤ genCutoff β_K r K T 0) (R : ℕ → ℕ) :
    ∀ i n, isSmoothOn (genBlock β_K r K T i) n → n.primeFactorsList.length ≤ R i →
      n ≤ ⌊genCutoff β_K r K T i⌋₊ ^ R i := fun i n hsm hlen =>
  genSmooth_le_pow (genBlock_le_cutoff β_K r K T i)
    (Nat.le_floor (by
      have h := hx0.trans (genCutoff_mono hβ hr1 (by linarith : (1 : ℝ) ≤ T) K (Nat.zero_le i))
      norm_num; linarith)) hsm hlen

lemma genBlockAbove_smooth_trunc {β_K r T : ℝ} (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T)
    (K m : ℕ) (hx0 : 4 ≤ genCutoff β_K r K T 0) (R : ℕ → ℕ) :
    ∀ i n, isSmoothOn (genBlockAbove β_K r K T m i) n → n.primeFactorsList.length ≤ R i →
      n ≤ ⌊genCutoff β_K r K T i⌋₊ ^ R i := fun i n hsm hlen =>
  genSmooth_le_pow (fun p hp => genBlock_le_cutoff β_K r K T i p (genBlockAbove_subset β_K r K T m i hp))
    (Nat.le_floor (by
      have h := hx0.trans (genCutoff_mono hβ hr1 (by linarith : (1 : ℝ) ≤ T) K (Nat.zero_le i))
      norm_num; linarith)) hsm hlen

/-- Every prime in `(range (ℓ + 1)).biUnion (genBlock ...)` is `≤ T^{β_K}`. -/
lemma genBlock_biUnion_le_xK {β_K r T : ℝ} {K ℓ : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0) :
    ∀ p ∈ (Finset.range (ℓ + 1)).biUnion (genBlock β_K r K T), (p : ℝ) ≤ T ^ β_K := by
  intro p hp
  obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hxi_nn : 0 ≤ genCutoff β_K r K T i :=
    le_trans (by norm_num : (0 : ℝ) ≤ 4) (hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le i)))
  have hpxi : (p : ℝ) ≤ genCutoff β_K r K T i :=
    (by exact_mod_cast genBlock_le_cutoff β_K r K T i p hpi : (p : ℝ) ≤ (⌊genCutoff β_K r K T i⌋₊ : ℝ)).trans
      (Nat.floor_le hxi_nn)
  exact hpxi.trans (Real.rpow_le_rpow_of_exponent_le hT1 (genBeta_le_top hβ hr1 K i))

/-- Every prime in `sqShell (genCutoff ... ℓ) m` is `≤ T^{β_K}`. -/
lemma genSqShell_le_xK {β_K r T : ℝ} {K ℓ m : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0) :
    ∀ p ∈ sqShell (genCutoff β_K r K T ℓ) m, (p : ℝ) ≤ T ^ β_K := by
  intro p hp
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hx4 : 4 ≤ genCutoff β_K r K T ℓ := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have h1 : (p : ℝ) ≤ Real.sqrt (genCutoff β_K r K T ℓ) :=
    (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_right _ _) :
      (p : ℝ) ≤ (⌊Real.sqrt (genCutoff β_K r K T ℓ)⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have h2 : Real.sqrt (genCutoff β_K r K T ℓ) ≤ genCutoff β_K r K T ℓ := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  exact (h1.trans h2).trans (Real.rpow_le_rpow_of_exponent_le hT1 (genBeta_le_top hβ hr1 K ℓ))

/-- Diagonal bound for `genExpCoeff` from the variance hypothesis `hSvar_ℓ`. -/
lemma genExpCoeff_diag_le {k' β_K r A_step M_w lam S_var T : ℝ} {K ℓ : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hSvar_ℓ : ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (Real.log (genCutoff β_K r K T ℓ)) + S_var) :
    dirichletPolyDiag (genExpLen k' β_K r A_step M_w K T ℓ)
      (genExpCoeff k' β_K r A_step M_w lam K T ℓ) ≤
      Real.exp (k' ^ 2 * (Real.log (Real.log (genCutoff β_K r K T ℓ)) + S_var)) := by
  unfold genExpLen genExpCoeff
  have h1 := dirichletPolyDiag_multiExp_le (genBlock_prime β_K r K T)
    (genBlock_disjoint hβ hr1 (by linarith : (1 : ℝ) ≤ T) K) k'
    (R := genR k' β_K r A_step M_w K)
    (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k' β_K r A_step M_w K i)
    (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))
    (genBlock_smooth_trunc hβ hr1 hT K hx0 _) (ℓ + 1)
  have hsum : ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ genBlock β_K r K T i,
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) =
      ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
        ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) := by
    rw [← Finset.sum_biUnion (fun i _ j _ hij => genBlock_disjoint hβ hr1 (by linarith : (1 : ℝ) ≤ T) K i j hij),
      genBlock_biUnion_eq_primeSet hβ hr1 (by linarith : (1 : ℝ) ≤ T) K (by linarith) ℓ]
  rw [hsum] at h1
  exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSvar_ℓ (sq_nonneg _)))

/-- Diagonal bound for `genExpAboveCoeff` from `hSvar_ℓ`. -/
lemma genExpAboveCoeff_diag_le {k' β_K r A_step M_w lam S_var T : ℝ} {K ℓ m : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hSvar_ℓ : ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (Real.log (genCutoff β_K r K T ℓ)) + S_var) :
    dirichletPolyDiag (genExpLen k' β_K r A_step M_w K T ℓ)
      (genExpAboveCoeff k' β_K r A_step M_w lam K T ℓ m) ≤
      Real.exp (k' ^ 2 * (Real.log (Real.log (genCutoff β_K r K T ℓ)) + S_var)) := by
  unfold genExpLen genExpAboveCoeff
  have h1 := dirichletPolyDiag_multiExp_le (genBlockAbove_prime β_K r K T m)
    (genBlockAbove_disjoint hβ hr1 (by linarith : (1 : ℝ) ≤ T) K m) k'
    (R := genR k' β_K r A_step M_w K)
    (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k' β_K r A_step M_w K i)
    (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))
    (genBlockAbove_smooth_trunc hβ hr1 hT K m hx0 _) (ℓ + 1)
  have hsub : ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ genBlockAbove β_K r K T m i,
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
      ∑ p ∈ primeSet (genCutoff β_K r K T ℓ),
        ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) := by
    have hle : ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ genBlockAbove β_K r K T m i,
        ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
        ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ genBlock β_K r K T i,
          ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) :=
      Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (genBlockAbove_subset β_K r K T m i) fun _ _ _ => by positivity
    rwa [← Finset.sum_biUnion (fun i _ j _ hij => genBlock_disjoint hβ hr1 (by linarith : (1 : ℝ) ≤ T) K i j hij),
      genBlock_biUnion_eq_primeSet hβ hr1 (by linarith : (1 : ℝ) ≤ T) K (by linarith) ℓ] at hle
  exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsub.trans hSvar_ℓ) (sq_nonneg _)))

/-- Congruence of `multiExpCoeff B k R c m` depending only on `B i` for `i < m`. -/
lemma gen_multiExpCoeff_congr_lt {B₁ B₂ : ℕ → Finset ℕ} (k : ℝ) (R : ℕ → ℕ) (c : ℕ → ℂ) :
    ∀ m : ℕ, (∀ i < m, B₁ i = B₂ i) → multiExpCoeff B₁ k R c m = multiExpCoeff B₂ k R c m
  | 0, _ => rfl
  | m + 1, h => by
    unfold multiExpCoeff
    rw [gen_multiExpCoeff_congr_lt k R c m (fun i hi => h i (by omega)), h m (Nat.lt_succ_self m)]

/-- Prime-power recursion for `genExpCoeff` with `k_eff = k' * M_w`. -/
lemma genExpCoeff_prime_pow_rec {k' β_K r A_step M_w lam T : ℝ} {K ℓ : ℕ}
    (hk : 0 < k') (hβ : 0 < β_K) (hr1 : 1 < r) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hT : 1000 ≤ T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) :
    ∀ p r' n, Nat.Prime p → 1 ≤ r' → 1 ≤ n →
      genExpCoeff k' β_K r A_step M_w lam K T ℓ n ≠ 0 →
      ‖genExpCoeff k' β_K r A_step M_w lam K T ℓ (p ^ r' * n)‖ ≤
        (k' * M_w) ^ r' / (Nat.factorial r' : ℝ) * ‖genExpCoeff k' β_K r A_step M_w lam K T ℓ n‖ := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hβℓ : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
  have hxℓ4 : 4 ≤ T ^ genBeta β_K r K ℓ := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hc_bd : ∀ i, ∀ p ∈ (if i ≤ ℓ then genBlock β_K r K T i else ∅),
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ≤ M_w := by
    intro i p hp
    split_ifs at hp with hi
    · have hpr := genBlock_prime β_K r K T i p hp
      have hxi_nn : 0 ≤ genCutoff β_K r K T i :=
        le_trans (by norm_num : (0 : ℝ) ≤ 4) (hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le i)))
      have hpx : (p : ℝ) ≤ T ^ genBeta β_K r K ℓ :=
        (by exact_mod_cast genBlock_le_cutoff β_K r K T i p hp : (p : ℝ) ≤ (⌊genCutoff β_K r K T i⌋₊ : ℝ)).trans
          ((Nat.floor_le hxi_nn).trans (genCutoff_mono hβ hr1 hT1 K hi))
      exact norm_c_prime_le hT hlam hβℓ (by linarith) hpr hpx hMw
    · simp at hp
  have hcongr : genExpCoeff k' β_K r A_step M_w lam K T ℓ =
      multiExpCoeff (fun i => if i ≤ ℓ then genBlock β_K r K T i else ∅) k'
        (genR k' β_K r A_step M_w K) (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ))) (ℓ + 1) :=
    gen_multiExpCoeff_congr_lt k' _ _ (ℓ + 1) (fun i hi => by simp [Nat.lt_succ_iff.mp hi])
  rw [hcongr]
  exact multiExpCoeff_prime_pow_rec_scaled
    (fun i j hij => by split_ifs <;> simp [genBlock_disjoint hβ hr1 hT1 K i j hij])
    hk.le (by linarith) (genR k' β_K r A_step M_w K) hc_bd (ℓ + 1)

/-- Prime-power recursion for `genExpAboveCoeff` with `k_eff = k' * M_w`. -/
lemma genExpAboveCoeff_prime_pow_rec {k' β_K r A_step M_w lam T : ℝ} {K ℓ m : ℕ}
    (hk : 0 < k') (hβ : 0 < β_K) (hr1 : 1 < r) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hT : 1000 ≤ T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) :
    ∀ p r' n, Nat.Prime p → 1 ≤ r' → 1 ≤ n →
      genExpAboveCoeff k' β_K r A_step M_w lam K T ℓ m n ≠ 0 →
      ‖genExpAboveCoeff k' β_K r A_step M_w lam K T ℓ m (p ^ r' * n)‖ ≤
        (k' * M_w) ^ r' / (Nat.factorial r' : ℝ) * ‖genExpAboveCoeff k' β_K r A_step M_w lam K T ℓ m n‖ := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hβℓ : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
  have hxℓ4 : 4 ≤ T ^ genBeta β_K r K ℓ := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hc_bd : ∀ i, ∀ p ∈ (if i ≤ ℓ then genBlockAbove β_K r K T m i else ∅),
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ≤ M_w := by
    intro i p hp
    split_ifs at hp with hi
    · have hp' := genBlockAbove_subset β_K r K T m i hp
      have hpr := genBlock_prime β_K r K T i p hp'
      have hxi_nn : 0 ≤ genCutoff β_K r K T i :=
        le_trans (by norm_num : (0 : ℝ) ≤ 4) (hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le i)))
      have hpx : (p : ℝ) ≤ T ^ genBeta β_K r K ℓ :=
        (by exact_mod_cast genBlock_le_cutoff β_K r K T i p hp' : (p : ℝ) ≤ (⌊genCutoff β_K r K T i⌋₊ : ℝ)).trans
          ((Nat.floor_le hxi_nn).trans (genCutoff_mono hβ hr1 hT1 K hi))
      exact norm_c_prime_le hT hlam hβℓ (by linarith) hpr hpx hMw
    · simp at hp
  have hcongr : genExpAboveCoeff k' β_K r A_step M_w lam K T ℓ m =
      multiExpCoeff (fun i => if i ≤ ℓ then genBlockAbove β_K r K T m i else ∅) k'
        (genR k' β_K r A_step M_w K) (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ))) (ℓ + 1) :=
    gen_multiExpCoeff_congr_lt k' _ _ (ℓ + 1) (fun i hi => by simp [Nat.lt_succ_iff.mp hi])
  rw [hcongr]
  exact multiExpCoeff_prime_pow_rec_scaled
    (fun i j hij => by split_ifs <;> simp [genBlockAbove_disjoint hβ hr1 hT1 K m i j hij])
    hk.le (by linarith) (genR k' β_K r A_step M_w K) hc_bd (ℓ + 1)

/-! ## 3. Block-`j` Homogeneous Factor Helpers (Regions 2 & 3) -/

lemma genBlock_hom_trunc {β_K r ε T : ℝ} {K j : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0) (c : ℕ → ℂ) :
    ∀ n : ℕ, ⌊genCutoff β_K r K T j⌋₊ ^ genM β_K r ε K j < n →
      blockHomCoeff (genBlock β_K r K T j) (genM β_K r ε K j) c n = 0 := by
  intro n hgt
  unfold blockHomCoeff
  have hnot : ¬(isSmoothOn (genBlock β_K r K T j) n ∧ n.primeFactorsList.length = genM β_K r ε K j) := by
    rintro ⟨hsm, hlen⟩
    have hle := genBlock_smooth_trunc hβ hr1 hT K hx0 (fun _ => genM β_K r ε K j) j n hsm hlen.le
    omega
  simp [hnot]

lemma genBlock_hom_len_le {β_K r ε T : ℝ} {K j : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hε4 : ε ≤ 1 / 4) (hT : 1000 ≤ T) :
    ((⌊genCutoff β_K r K T j⌋₊ ^ genM β_K r ε K j : ℕ) : ℝ) ≤ T ^ (1 - ε) := by
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hβj : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
  rw [Nat.cast_pow]
  calc (⌊genCutoff β_K r K T j⌋₊ : ℝ) ^ genM β_K r ε K j
      ≤ (genCutoff β_K r K T j) ^ genM β_K r ε K j :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hTpos.le _)) _
    _ = T ^ (genBeta β_K r K j * (genM β_K r ε K j : ℝ)) := by
        unfold genCutoff; rw [Real.rpow_mul hTpos.le, Real.rpow_natCast]
    _ ≤ T ^ (1 - ε) := by
        apply Real.rpow_le_rpow_of_exponent_le hT1
        have hm : (genM β_K r ε K j : ℝ) ≤ (1 - ε) / genBeta β_K r K j :=
          Nat.floor_le (div_nonneg (by linarith) hβj.le)
        calc genBeta β_K r K j * (genM β_K r ε K j : ℝ)
            ≤ genBeta β_K r K j * ((1 - ε) / genBeta β_K r K j) := mul_le_mul_of_nonneg_left hm hβj.le
          _ = 1 - ε := mul_div_cancel₀ _ hβj.ne'

lemma genSqShell_disjoint_genBlock {β_K r T : ℝ} {K j m : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0) (hj1 : 1 ≤ j) :
    Disjoint (sqShell (genCutoff β_K r K T (j - 1)) m) (genBlock β_K r K T j) := by
  cases j with
  | zero => omega
  | succ j' =>
    rw [Finset.disjoint_left]
    intro p hpq hpb
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have hxj4 : 4 ≤ genCutoff β_K r K T j' := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le j'))
    have h1 : p ≤ ⌊Real.sqrt (genCutoff β_K r K T j')⌋₊ :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpq).1).2.trans (min_le_right _ _)
    have h2 : ⌊Real.sqrt (genCutoff β_K r K T j')⌋₊ ≤ ⌊genCutoff β_K r K T j'⌋₊ :=
      Nat.floor_mono (by rw [Real.sqrt_le_left (by linarith)]; nlinarith)
    have h3 : ⌊genCutoff β_K r K T j'⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpb).1).1
    omega

lemma genBlock_hom_diag_decay {k C₂_grid M_w β_K r ε A_step lam T : ℝ} {K j ℓ : ℕ}
    (hk : 0 < k) (hC2 : 1 ≤ C₂_grid) (hMw1 : 1 ≤ M_w) (hβ : 0 < β_K) (hr1 : 1 < r)
    (hlam : 0 < lam) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hβ_hi : β_K ≤ ε / 16) (hA1 : 1 ≤ A_step)
    (hA_step : 2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-2 * (k * C₂_grid * r + 2) / (1 - 2 * ε)))
    (hT : 1000 ≤ T) (hx0_e4 : Real.exp 4 ≤ genCutoff β_K r K T 0)
    (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) (hℓK : ℓ ≤ K) :
    let m_j := genM β_K r ε K j
    Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) *
      (dirichletPolyDiag (⌊genCutoff β_K r K T j⌋₊ ^ m_j)
        (blockHomCoeff (genBlock β_K r K T j) m_j
          (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) /
        (genA β_K r A_step M_w K j) ^ (2 * m_j)) ≤
      Real.exp (-4 / genBeta β_K r K j) := by
  intro m_j
  have hx0_4 : 4 ≤ genCutoff β_K r K T 0 := by
    have : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    linarith
  have hdiag1 := dirichletPolyDiag_blockHom_le (P := genBlock β_K r K T j) (genBlock_prime β_K r K T j)
    m_j (⌊genCutoff β_K r K T j⌋₊ ^ m_j)
    (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))
    (genBlock_smooth_trunc hβ hr1 hT K hx0_4 (fun _ => m_j) j)
  have hvar := genBlock_step_diag_le hβ hr1 hlam hMw1 hT hx0_e4 hlog_x0 hMw hj1 hjℓ hℓK
  have hfac : (Nat.factorial m_j : ℝ) ≤ (m_j : ℝ) ^ m_j := by exact_mod_cast Nat.factorial_le_pow m_j
  have hsum_nn : 0 ≤ ∑ p ∈ genBlock β_K r K T j,
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hdiag_le : dirichletPolyDiag (⌊genCutoff β_K r K T j⌋₊ ^ m_j)
        (blockHomCoeff (genBlock β_K r K T j) m_j
          (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) ≤
      ((m_j : ℝ) * (2 * M_w ^ 2 * (r - 1))) ^ m_j := by
    rw [mul_pow]
    exact hdiag1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn hvar m_j)
      (pow_nonneg hsum_nn m_j) (pow_nonneg (Nat.cast_nonneg _) m_j))
  have hAj_pos : 0 < genA β_K r A_step M_w K j := by
    cases j with | zero => omega | succ j' => dsimp only [genA]; have := genBeta_pos hβ hr1 K (j' + 1); positivity
  have hdiv_le : dirichletPolyDiag (⌊genCutoff β_K r K T j⌋₊ ^ m_j)
        (blockHomCoeff (genBlock β_K r K T j) m_j
          (c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) /
        (genA β_K r A_step M_w K j) ^ (2 * m_j) ≤
      (((m_j : ℝ) * (2 * M_w ^ 2 * (r - 1))) / (genA β_K r A_step M_w K j) ^ 2) ^ m_j := by
    rw [div_pow, ← pow_mul]
    exact div_le_div_of_nonneg_right hdiag_le (pow_nonneg hAj_pos.le _)
  exact (mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos _).le).trans
    (gen_step_chebyshev_decay_le hk hC2 hMw1 hβ hr1 hε0 hε4 hβ_hi hA1 hA_step hj1 (hjℓ.trans hℓK))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Region 2 geometric sum bound at `β_K = 1/4, r = 2, K = 5`. -/
example : ∑ j ∈ Finset.Icc 1 5, ((5 - j + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta (1 / 4) 2 5 j) ≤ 2 :=
  gen_region2_geom_sum_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) 5

end MultiscaleBulk.OptLambda
