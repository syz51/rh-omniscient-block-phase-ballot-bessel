/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambda.GenHarperSetup

/-!
# Paper B2-5 Wave 2A — Deterministic Harper Length, Variance & Decay Bounds (`GenHarperBounds`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero analytic-bridge `structure`s) deterministic bounds
for the general-`(k, λ, C₂, M_w, β_K, r, ε)` Harper engine:
1. `sum_inv_sqrt_prime_le`, `sum_rpow_neg_half_le`.
2. `genExpLen_le` (`≤ T^{ε / 4}`) and `gen_truncExp_prod_err` (`≤ exp 2`).
3. Block variance bounds `genBlock_step_diag_le` (`σ_j² ≤ 2 M_w² (r - 1)`) and `genBlock0_diag_le` (`≤ 2 M_w² L_2 T`).
4. Chebyshev decay lemmas `gen_step_chebyshev_decay_le` (Region 2) and `gen_block0_chebyshev_decay_le` (Region 3).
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

/-! ## 1. Elementary Prime-Reciprocal & Geometric Sums -/

/-- Elementary `∑_{p ≤ x} 1 / √p ≤ 2 √x` via telescoping `1 / √n ≤ 2 (√n - √(n - 1))`. -/
lemma sum_inv_sqrt_prime_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ primeSet x, (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt x := by
  have hsub : primeSet x ⊆ Finset.Icc 1 ⌊x⌋₊ := fun p hp => by
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := fun n hn => by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hdiff : Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) =
        1 / (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
      have hne : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := by
        linarith [Real.sqrt_nonneg ((n - 1 : ℕ) : ℝ)]
      rw [eq_div_iff hne]
      have hmul : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) =
          Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 := by ring
      rw [hmul, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub hn1]; push_cast; ring
    rw [hdiff]
    have hle : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
      linarith
    have hdiv := one_div_le_one_div_of_le (by positivity : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) hle
    have hrew : (1 : ℝ) / Real.sqrt (n : ℝ) = 2 * (1 / (2 * Real.sqrt (n : ℝ))) := by ring
    linarith
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) =
      Real.sqrt (N : ℝ) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]; simp
  calc ∑ p ∈ primeSet x, (1 : ℝ) / Real.sqrt (p : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * Real.sqrt (⌊x⌋₊ : ℝ) := by rw [htel]
    _ ≤ 2 * Real.sqrt x := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le (by linarith))) (by norm_num)

/-- Geometric series bound for `r^{-1/2}` (`1 < r ≤ 2`): `∑_{d < K} (r^{-1/2})^d ≤ 4 / (r - 1)`. -/
lemma sum_rpow_neg_half_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (m : ℕ) :
    ∑ d ∈ Finset.range m, (r ^ (-(1 / 2 : ℝ))) ^ d ≤ 4 / (r - 1) := by
  set q := r ^ (-(1 / 2 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have hq_lt1 : q < 1 := by
    dsimp only [q]; rw [Real.rpow_neg (by linarith), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow hr1 (by norm_num))
  rw [geom_sum_eq hq_lt1.ne]
  have hrew : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
    have h1 : q - 1 ≠ 0 := by linarith
    have h2 : 1 - q ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  rw [hrew]
  have h1mq : (r - 1) / 4 ≤ 1 - q := by
    have hsq : r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) = r := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hq_mul : q * r ^ (1 / 2 : ℝ) = 1 := by
      dsimp only [q]; rw [← Real.rpow_add (by linarith)]; norm_num
    have hprod : (1 - q) * (r + r ^ (1 / 2 : ℝ)) = r - 1 := by
      have h1 : q * r = r ^ (1 / 2 : ℝ) := by
        calc q * r = q * (r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) := by rw [hsq]
          _ = (q * r ^ (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ) := by ring
          _ = r ^ (1 / 2 : ℝ) := by rw [hq_mul, one_mul]
      nlinarith [hq_mul, h1]
    have hsr2 : r ^ (1 / 2 : ℝ) ≤ 2 := by
      have : r ^ (1 / 2 : ℝ) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1.le (by norm_num)
      rw [Real.rpow_one] at this; linarith
    have hsum4 : r + r ^ (1 / 2 : ℝ) ≤ 4 := by linarith
    have h1mq0 : 0 ≤ 1 - q := by linarith
    nlinarith
  have hnum : 1 - q ^ m ≤ 1 := by linarith [pow_nonneg hq_pos.le m]
  calc (1 - q ^ m) / (1 - q)
      ≤ 1 / ((r - 1) / 4) := div_le_div₀ zero_le_one hnum (by positivity) h1mq
    _ = 4 / (r - 1) := by field_simp [(show r - 1 ≠ 0 by linarith)]

/-! ## 2. Multi-Block Length & Truncated-Exponential Error Product -/

/-- Total multi-block length bound: `genExpLen k' ≤ T^{ε / 4}` whenever
`48 (k' + 1) M_w β_0^{1/4} ≤ ε / 8` and `96 (k' + 1) A_step / (r - 1) * √β_K ≤ ε / 8`. -/
theorem genExpLen_le {k' β_K r A_step M_w ε T : ℝ} {K ℓ : ℕ}
    (hk : 0 < k') (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hT : 1000 ≤ T) (hℓ : ℓ ≤ K)
    (h0 : 48 * (k' + 1) * M_w * (genBeta β_K r K 0) ^ (1 / 4 : ℝ) ≤ ε / 8)
    (h1 : 96 * (k' + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8) :
    (genExpLen k' β_K r A_step M_w K T ℓ : ℝ) ≤ T ^ (ε / 4) := by
  have hT_pos : 0 < T := by linarith
  have hlen : ∀ m : ℕ, (multiExpLen (fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k' β_K r A_step M_w K i) m : ℝ) ≤
      T ^ (∑ i ∈ Finset.range m, genBeta β_K r K i * (genR k' β_K r A_step M_w K i : ℝ)) := by
    intro m; induction m with
    | zero => simp [multiExpLen]
    | succ m ih =>
      unfold multiExpLen
      rw [Nat.cast_mul, Finset.sum_range_succ, Real.rpow_add hT_pos]
      have hfac : ((⌊genCutoff β_K r K T m⌋₊ ^ genR k' β_K r A_step M_w K m : ℕ) : ℝ) ≤
          T ^ (genBeta β_K r K m * (genR k' β_K r A_step M_w K m : ℝ)) := by
        rw [Nat.cast_pow, Real.rpow_mul hT_pos.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hT_pos.le _)) _
      exact mul_le_mul ih hfac (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
  unfold genExpLen
  refine (hlen (ℓ + 1)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
  rw [Finset.sum_range_succ']
  have hβ0_pos : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
  have hβ0_le1 : genBeta β_K r K 0 ≤ 1 := (genBeta_le_top hβ hr1 K 0).trans hβ1
  have hA0_ge1 : 1 ≤ genA β_K r A_step M_w K 0 := by
    dsimp only [genA]
    have : 1 ≤ (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hβ0_pos hβ0_le1 (by norm_num)
    nlinarith
  have hR0 : (genR k' β_K r A_step M_w K 0 : ℝ) ≤ 24 * (k' + 1) * genA β_K r A_step M_w K 0 := by
    unfold genR
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * (k' + 1) * genA β_K r A_step M_w K 0)).le
    push_cast; nlinarith
  have hterm0 : genBeta β_K r K 0 * (genR k' β_K r A_step M_w K 0 : ℝ) ≤ ε / 8 := by
    have hprod : genBeta β_K r K 0 * (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ)) = (genBeta β_K r K 0) ^ (1 / 4 : ℝ) := by
      calc genBeta β_K r K 0 * (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ))
          = (genBeta β_K r K 0) ^ (1 : ℝ) * (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = (genBeta β_K r K 0) ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add hβ0_pos _ _).symm
        _ = (genBeta β_K r K 0) ^ (1 / 4 : ℝ) := by norm_num
    calc genBeta β_K r K 0 * (genR k' β_K r A_step M_w K 0 : ℝ)
        ≤ genBeta β_K r K 0 * (24 * (k' + 1) * (2 * M_w * (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hR0 hβ0_pos.le
      _ = 48 * (k' + 1) * M_w * (genBeta β_K r K 0 * (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ))) := by ring
      _ = 48 * (k' + 1) * M_w * (genBeta β_K r K 0) ^ (1 / 4 : ℝ) := by rw [hprod]
      _ ≤ ε / 8 := h0
  have hterm_pos : ∑ i ∈ Finset.range ℓ,
      genBeta β_K r K (i + 1) * (genR k' β_K r A_step M_w K (i + 1) : ℝ) ≤ ε / 8 := by
    have hstep : ∀ i ∈ Finset.range ℓ,
        genBeta β_K r K (i + 1) * (genR k' β_K r A_step M_w K (i + 1) : ℝ) ≤
          24 * (k' + 1) * A_step * Real.sqrt β_K * (r ^ (-(1 / 2 : ℝ))) ^ (K - (i + 1)) := fun i hi => by
      have hi_lt : i + 1 ≤ K := by have := Finset.mem_range.mp hi; omega
      have hβi_pos : 0 < genBeta β_K r K (i + 1) := genBeta_pos hβ hr1 K (i + 1)
      have hβi_le1 : genBeta β_K r K (i + 1) ≤ 1 := (genBeta_le_top hβ hr1 K (i + 1)).trans hβ1
      have hAi_ge1 : 1 ≤ genA β_K r A_step M_w K (i + 1) := by
        dsimp only [genA]
        have : 1 ≤ (genBeta β_K r K (i + 1)) ^ (-(1 / 2 : ℝ)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hβi_pos hβi_le1 (by norm_num)
        nlinarith
      have hRi : (genR k' β_K r A_step M_w K (i + 1) : ℝ) ≤
          24 * (k' + 1) * genA β_K r A_step M_w K (i + 1) := by
        unfold genR
        have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * (k' + 1) * genA β_K r A_step M_w K (i + 1))).le
        push_cast; nlinarith
      have hprod : genBeta β_K r K (i + 1) * (genBeta β_K r K (i + 1)) ^ (-(1 / 2 : ℝ)) =
          Real.sqrt β_K * (r ^ (-(1 / 2 : ℝ))) ^ (K - (i + 1)) := by
        calc genBeta β_K r K (i + 1) * (genBeta β_K r K (i + 1)) ^ (-(1 / 2 : ℝ))
            = (genBeta β_K r K (i + 1)) ^ (1 : ℝ) * (genBeta β_K r K (i + 1)) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = (genBeta β_K r K (i + 1)) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hβi_pos _ _).symm
          _ = (genBeta β_K r K (i + 1)) ^ (1 / 2 : ℝ) := by norm_num
          _ = Real.sqrt β_K * (r ^ (-(1 / 2 : ℝ))) ^ (K - (i + 1)) := by
              unfold genBeta
              rw [Real.mul_rpow hβ.le (Real.rpow_nonneg (by linarith) _), Real.sqrt_eq_rpow]
              congr 1
              rw [← Real.rpow_mul (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
              congr 1; ring
      calc genBeta β_K r K (i + 1) * (genR k' β_K r A_step M_w K (i + 1) : ℝ)
          ≤ genBeta β_K r K (i + 1) * (24 * (k' + 1) * (A_step * (genBeta β_K r K (i + 1)) ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hRi hβi_pos.le
        _ = 24 * (k' + 1) * A_step * (genBeta β_K r K (i + 1) * (genBeta β_K r K (i + 1)) ^ (-(1 / 2 : ℝ))) := by ring
        _ = 24 * (k' + 1) * A_step * Real.sqrt β_K * (r ^ (-(1 / 2 : ℝ))) ^ (K - (i + 1)) := by rw [hprod]; ring
    have hinj : ∑ i ∈ Finset.range ℓ, (r ^ (-(1 / 2 : ℝ))) ^ (K - (i + 1)) ≤
        ∑ d ∈ Finset.range K, (r ^ (-(1 / 2 : ℝ))) ^ d := by
      have hsub : (Finset.range ℓ).image (fun i => K - (i + 1)) ⊆ Finset.range K := by
        intro d hd; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
        have := Finset.mem_range.mp hi; exact Finset.mem_range.mpr (by omega)
      have hinj' : Set.InjOn (fun i => K - (i + 1)) ((Finset.range ℓ) : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq => by
        dsimp only at heq
        have h1 := Finset.mem_range.mp hi₁; have h2 := Finset.mem_range.mp hi₂; omega
      rw [← Finset.sum_image (f := fun d => (r ^ (-(1 / 2 : ℝ))) ^ d) hinj']
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    calc ∑ i ∈ Finset.range ℓ, genBeta β_K r K (i + 1) * (genR k' β_K r A_step M_w K (i + 1) : ℝ)
        ≤ ∑ i ∈ Finset.range ℓ, 24 * (k' + 1) * A_step * Real.sqrt β_K * (r ^ (-(1 / 2 : ℝ))) ^ (K - (i + 1)) :=
          Finset.sum_le_sum hstep
      _ = 24 * (k' + 1) * A_step * Real.sqrt β_K * ∑ i ∈ Finset.range ℓ, (r ^ (-(1 / 2 : ℝ))) ^ (K - (i + 1)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 24 * (k' + 1) * A_step * Real.sqrt β_K * (4 / (r - 1)) :=
          mul_le_mul_of_nonneg_left (hinj.trans (sum_rpow_neg_half_le hr1 hr2 K)) (by positivity)
      _ = 96 * (k' + 1) * A_step / (r - 1) * Real.sqrt β_K := by ring
      _ ≤ ε / 8 := h1
  linarith

/-- Truncation error product bound: `∏_{i ≤ ℓ} exp(2 exp(-R_i / 2)) ≤ exp 2`. -/
lemma gen_truncExp_prod_err {k' β_K r A_step M_w : ℝ} {K ℓ : ℕ}
    (hk : 0 < k') (hβ : 0 < β_K) (hr1 : 1 < r) (hr2 : r ≤ 2) (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (hℓ : ℓ ≤ K) :
    ∏ i ∈ Finset.range (ℓ + 1), Real.exp (2 * Real.exp (-((genR k' β_K r A_step M_w K i : ℝ) / 2))) ≤
      Real.exp 2 := by
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  have hβ1 : β_K ≤ 1 := hβ_small.trans (by nlinarith)
  have hterm : ∀ i ∈ Finset.range (ℓ + 1),
      Real.exp (-((genR k' β_K r A_step M_w K i : ℝ) / 2)) ≤ Real.exp (-((K - i + 1 : ℕ) : ℝ)) := fun i hi => by
    have hiK : i ≤ K := by have := Finset.mem_range.mp hi; omega
    have hβi_pos : 0 < genBeta β_K r K i := genBeta_pos hβ hr1 K i
    have hβi_le1 : genBeta β_K r K i ≤ 1 := (genBeta_le_top hβ hr1 K i).trans hβ1
    have hA_ge : (genBeta β_K r K i) ^ (-(1 / 2 : ℝ)) ≤ genA β_K r A_step M_w K i := by
      cases i with
      | zero =>
        dsimp only [genA]
        have h1 : (genBeta β_K r K 0) ^ (-(1 / 2 : ℝ)) ≤ (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ)) := by
          rw [Real.rpow_neg hβi_pos.le, Real.rpow_neg hβi_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hβi_pos _)
            (Real.rpow_le_rpow_of_exponent_ge hβi_pos hβi_le1 (by norm_num))
        nlinarith [Real.rpow_nonneg hβi_pos.le (-(3 / 4 : ℝ))]
      | succ i =>
        dsimp only [genA]; nlinarith [Real.rpow_nonneg hβi_pos.le (-(1 / 2 : ℝ))]
    have hinv_sqrt : ((K - i + 1 : ℕ) : ℝ) ≤ 10 * genA β_K r A_step M_w K i := by
      have hsr : 2 / (r - 1) ≤ β_K ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hβ.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hβ _)]
        have hsq : β_K ^ (1 / 2 : ℝ) ≤ (r - 1) / 2 := by
          rw [← Real.sqrt_eq_rpow]
          calc Real.sqrt β_K ≤ Real.sqrt ((r - 1) ^ 2 / 4) := Real.sqrt_le_sqrt hβ_small
            _ = (r - 1) / 2 := by
                rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith), show Real.sqrt 4 = 2 by norm_num]
        have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 / (r - 1))
        have hne : r - 1 ≠ 0 := by linarith
        rwa [show (2 / (r - 1)) * ((r - 1) / 2) = 1 by field_simp [hne]] at h1
      have hr_half : 1 + (r - 1) / 4 ≤ r ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt (by linarith) (by linarith)).mpr (by nlinarith)
      have hbern : 1 + ((K - i : ℕ) : ℝ) * ((r - 1) / 4) ≤ (r ^ (1 / 2 : ℝ)) ^ (K - i) :=
        (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (r - 1) / 4) (K - i)).trans
          (pow_le_pow_left₀ (by linarith) hr_half (K - i))
      have hβi_pow : (genBeta β_K r K i) ^ (-(1 / 2 : ℝ)) =
          β_K ^ (-(1 / 2 : ℝ)) * (r ^ (1 / 2 : ℝ)) ^ (K - i) := by
        unfold genBeta
        rw [Real.mul_rpow hβ.le (Real.rpow_nonneg (by linarith) _),
          ← Real.rpow_mul (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 2; ring
      have hprod : (2 / (r - 1)) * (1 + ((K - i : ℕ) : ℝ) * ((r - 1) / 4)) =
          2 / (r - 1) + ((K - i : ℕ) : ℝ) / 2 := by
        have hne : r - 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hge_half : ((K - i + 1 : ℕ) : ℝ) / 2 ≤ (genBeta β_K r K i) ^ (-(1 / 2 : ℝ)) := by
        rw [hβi_pow]
        have h1 : (2 / (r - 1)) * (1 + ((K - i : ℕ) : ℝ) * ((r - 1) / 4)) ≤
            β_K ^ (-(1 / 2 : ℝ)) * (r ^ (1 / 2 : ℝ)) ^ (K - i) :=
          mul_le_mul hsr hbern (by positivity) (Real.rpow_nonneg hβ.le _)
        have h2 : (1 : ℝ) ≤ 2 / (r - 1) := (one_le_div (by linarith)).mpr (by linarith)
        push_cast; linarith
      linarith
    have hR_ge : 20 * genA β_K r A_step M_w K i ≤ (genR k' β_K r A_step M_w K i : ℝ) := by
      unfold genR
      have h1 : 20 * (k' + 1) * genA β_K r A_step M_w K i ≤ (Nat.ceil (20 * (k' + 1) * genA β_K r A_step M_w K i) : ℝ) :=
        Nat.le_ceil _
      have hAnn : 0 ≤ genA β_K r A_step M_w K i := le_trans (Real.rpow_nonneg hβi_pos.le _) hA_ge
      push_cast; nlinarith
    apply Real.exp_le_exp.mpr; linarith
  have hinj : ∑ i ∈ Finset.range (ℓ + 1), Real.exp (-((K - i + 1 : ℕ) : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 (K + 1), Real.exp (-(n : ℝ)) := by
    have hsub : (Finset.range (ℓ + 1)).image (fun i => K - i + 1) ⊆ Finset.Icc 1 (K + 1) := by
      intro n hn; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      have := Finset.mem_range.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj' : Set.InjOn (fun i => K - i + 1) ((Finset.range (ℓ + 1)) : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq => by
      dsimp only at heq
      have h1 := Finset.mem_range.mp hi₁; have h2 := Finset.mem_range.mp hi₂; omega
    have heq : ∑ i ∈ Finset.range (ℓ + 1), Real.exp (-((K - i + 1 : ℕ) : ℝ)) =
        ∑ n ∈ (Finset.range (ℓ + 1)).image (fun i => K - i + 1), Real.exp (-(n : ℝ)) :=
      (Finset.sum_image (f := fun n : ℕ => Real.exp (-(n : ℝ))) hinj').symm
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
  have hsum1 := sum_exp_neg_Icc_le_one (a := 1) (b := K + 1) le_rfl
  have htot := (Finset.sum_le_sum hterm).trans (hinj.trans hsum1)
  linarith

/-! ## 3. Block Variance & Chebyshev Decay Lemmas (Regions 2 & 3) -/

/-- Step-block variance bound (`j ≥ 1`): `∑_{p ∈ B_j} ‖c_p‖² / p ≤ 2 M_w² (r - 1)` once `32 / log x_0 ≤ r - 1`. -/
lemma genBlock_step_diag_le {β_K r lam M_w T : ℝ} {K j ℓ : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hlam : 0 < lam) (_hMw1 : 1 ≤ M_w) (hT : 1000 ≤ T)
    (hx0 : Real.exp 4 ≤ genCutoff β_K r K T 0) (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) (hℓK : ℓ ≤ K) :
    ∑ p ∈ genBlock β_K r K T j,
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
      2 * M_w ^ 2 * (r - 1) := by
  cases j with
  | zero => omega
  | succ j =>
    have hx0_2 : 2 ≤ genCutoff β_K r K T 0 := by
      have : (2 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp (4 : ℝ); linarith
      linarith
    have hβℓ : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
    have hxℓ2 : 2 ≤ genCutoff β_K r K T ℓ := hx0_2.trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le ℓ))
    have hxj4 : Real.exp 4 ≤ genCutoff β_K r K T j := hx0.trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le j))
    have hxj_le : genCutoff β_K r K T j ≤ genCutoff β_K r K T (j + 1) :=
      genCutoff_mono hβ hr1 (by linarith) K (Nat.le_succ j)
    have hterm : ∀ p ∈ genBlock β_K r K T (j + 1),
        ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
          M_w ^ 2 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := genBlock_prime β_K r K T (j + 1) p hp
      have hpx : (p : ℝ) ≤ genCutoff β_K r K T ℓ :=
        (by exact_mod_cast genBlock_le_cutoff β_K r K T (j + 1) p hp : (p : ℝ) ≤ (⌊genCutoff β_K r K T (j + 1)⌋₊ : ℝ)).trans
          ((Nat.floor_le (by linarith [Real.exp_pos 4])).trans (genCutoff_mono hβ hr1 (by linarith) K hjℓ))
      have hc := norm_c_prime_le hT hlam hβℓ hxℓ2 hpr hpx hMw
      have hc2 : ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 ≤ M_w ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hc 2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hc2 (Nat.cast_nonneg _)
    have hmert := sum_inv_prime_Ioc_le hxj4 hxj_le
    change ∑ p ∈ genBlock β_K r K T (j + 1), (1 : ℝ) / (p : ℝ) ≤ _ at hmert
    have hratio : Real.log (genCutoff β_K r K T (j + 1)) / Real.log (genCutoff β_K r K T j) = r := by
      unfold genCutoff
      rw [Real.log_rpow (by linarith), Real.log_rpow (by linarith), genBeta_succ hr1 (by omega)]
      field_simp [(genBeta_pos hβ hr1 K j).ne', (Real.log_pos (by linarith : (1 : ℝ) < T)).ne']
    rw [hratio] at hmert
    have hlogr : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h32 : 32 / Real.log (genCutoff β_K r K T j) ≤ r - 1 := by
      have hmono : Real.log (genCutoff β_K r K T 0) ≤ Real.log (genCutoff β_K r K T j) :=
        Real.log_le_log (by linarith) (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le j))
      exact (div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by linarith)) hmono).trans hlog_x0
    calc _ ≤ ∑ p ∈ genBlock β_K r K T (j + 1), M_w ^ 2 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
      _ = M_w ^ 2 * ∑ p ∈ genBlock β_K r K T (j + 1), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ M_w ^ 2 * (Real.log r + 32 / Real.log (genCutoff β_K r K T j)) :=
          mul_le_mul_of_nonneg_left hmert (sq_nonneg _)
      _ ≤ M_w ^ 2 * ((r - 1) + (r - 1)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 2 * M_w ^ 2 * (r - 1) := by ring

/-- Block-0 variance bound: `∑_{p ∈ B_0} ‖c_p‖² / p ≤ 2 M_w² L_2 T` once `64 ≤ L_2 T`. -/
lemma genBlock0_diag_le {β_K r lam M_w T : ℝ} {K ℓ : ℕ}
    (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hlam : 0 < lam) (_hMw1 : 1 ≤ M_w)
    (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T) (hx0 : 2 ≤ genCutoff β_K r K T 0)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) :
    ∑ p ∈ genBlock β_K r K T 0,
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
      2 * M_w ^ 2 * L_2 T := by
  have hβℓ : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
  have hxℓ2 : 2 ≤ genCutoff β_K r K T ℓ := hx0.trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le ℓ))
  have hx0_leT : genCutoff β_K r K T 0 ≤ T := by
    unfold genCutoff
    calc T ^ genBeta β_K r K 0 ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) ((genBeta_le_top hβ hr1 K 0).trans hβ1)
      _ = T := Real.rpow_one T
  have hterm : ∀ p ∈ genBlock β_K r K T 0,
      ‖c_prime (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p‖ ^ 2 / (p : ℝ) ≤
        M_w ^ 2 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
    have hpr := genBlock_prime β_K r K T 0 p hp
    have hpx : (p : ℝ) ≤ genCutoff β_K r K T ℓ :=
      (by exact_mod_cast genBlock_le_cutoff β_K r K T 0 p hp : (p : ℝ) ≤ (⌊genCutoff β_K r K T 0⌋₊ : ℝ)).trans
        ((Nat.floor_le (by linarith)).trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le ℓ)))
    have hc := norm_c_prime_le hT hlam hβℓ hxℓ2 hpr hpx hMw
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (Nat.cast_nonneg _)
  have hmert := sum_inv_prime_le hx0
  change ∑ p ∈ genBlock β_K r K T 0, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (genCutoff β_K r K T 0)) + 64 at hmert
  have hll : Real.log (Real.log (genCutoff β_K r K T 0)) ≤ L_2 T :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hx0_leT)
  calc _ ≤ ∑ p ∈ genBlock β_K r K T 0, M_w ^ 2 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
    _ = M_w ^ 2 * ∑ p ∈ genBlock β_K r K T 0, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ M_w ^ 2 * (L_2 T + 64) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ 2 * M_w ^ 2 * L_2 T := by nlinarith [sq_nonneg M_w]

/-- **Region 2 Chebyshev Decay (`j ≥ 1`):**
When `2 M_w² (r - 1) / A_step² ≤ exp(-2 (k C₂_grid r + 2) / (1 - 2 ε))` and `β_K ≤ ε / 16`:
`exp(2 k C₂_grid / β_{j-1}) * ((m_j * (2 M_w² (r - 1))) / A_j²)^{m_j} ≤ exp(-4 / β_j)`. -/
lemma gen_step_chebyshev_decay_le {k C₂_grid M_w β_K r ε A_step : ℝ} {K j : ℕ}
    (hk : 0 < k) (hC2 : 1 ≤ C₂_grid) (hMw1 : 1 ≤ M_w) (hβ : 0 < β_K) (hr1 : 1 < r)
    (_hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hβ_hi : β_K ≤ ε / 16) (hA1 : 1 ≤ A_step)
    (hA_step : 2 * M_w ^ 2 * (r - 1) / A_step ^ 2 ≤ Real.exp (-2 * (k * C₂_grid * r + 2) / (1 - 2 * ε)))
    (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    let m_j := genM β_K r ε K j
    Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1)) *
      (((m_j : ℝ) * (2 * M_w ^ 2 * (r - 1))) / (genA β_K r A_step M_w K j) ^ 2) ^ m_j ≤
      Real.exp (-4 / genBeta β_K r K j) := by
  intro m_j
  cases j with
  | zero => omega
  | succ j =>
    have hβj_pos : 0 < genBeta β_K r K (j + 1) := genBeta_pos hβ hr1 K (j + 1)
    have hβj_le : genBeta β_K r K (j + 1) ≤ ε := (genBeta_le_top hβ hr1 K (j + 1)).trans (by linarith)
    have hm_le : (m_j : ℝ) ≤ 1 / genBeta β_K r K (j + 1) := by
      have h1 : (m_j : ℝ) ≤ (1 - ε) / genBeta β_K r K (j + 1) := Nat.floor_le (div_nonneg (by linarith) hβj_pos.le)
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) hβj_pos.le)
    have hm_ge : (1 - 2 * ε) / genBeta β_K r K (j + 1) ≤ (m_j : ℝ) := by
      dsimp only [m_j, genM]
      have hf := (Nat.sub_one_lt_floor ((1 - ε) / genBeta β_K r K (j + 1))).le
      have h1 : (1 : ℝ) ≤ ε / genBeta β_K r K (j + 1) := (one_le_div hβj_pos).mpr hβj_le
      have hrew : (1 - ε) / genBeta β_K r K (j + 1) - ε / genBeta β_K r K (j + 1) =
          (1 - 2 * ε) / genBeta β_K r K (j + 1) := by ring
      linarith
    have hAsq : (genA β_K r A_step M_w K (j + 1)) ^ 2 = A_step ^ 2 / genBeta β_K r K (j + 1) := by
      dsimp only [genA]
      rw [mul_pow, ← Real.rpow_natCast ((genBeta β_K r K (j + 1)) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul hβj_pos.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by push_cast; ring,
        Real.rpow_neg_one, div_eq_mul_inv]
    have hbase : ((m_j : ℝ) * (2 * M_w ^ 2 * (r - 1))) / (genA β_K r A_step M_w K (j + 1)) ^ 2 ≤
        Real.exp (-2 * (k * C₂_grid * r + 2) / (1 - 2 * ε)) := by
      rw [hAsq]
      have h1 : (m_j : ℝ) * (2 * M_w ^ 2 * (r - 1)) ≤ (1 / genBeta β_K r K (j + 1)) * (2 * M_w ^ 2 * (r - 1)) :=
        mul_le_mul_of_nonneg_right hm_le (by positivity)
      have h2 : ((1 / genBeta β_K r K (j + 1)) * (2 * M_w ^ 2 * (r - 1))) / (A_step ^ 2 / genBeta β_K r K (j + 1)) =
          2 * M_w ^ 2 * (r - 1) / A_step ^ 2 := by
        field_simp [hβj_pos.ne', (show A_step ≠ 0 by linarith)]
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (h2.symm ▸ hA_step)
    have hpow : (((m_j : ℝ) * (2 * M_w ^ 2 * (r - 1))) / (genA β_K r A_step M_w K (j + 1)) ^ 2) ^ m_j ≤
        Real.exp (-2 * (k * C₂_grid * r + 2) / genBeta β_K r K (j + 1)) := by
      refine (pow_le_pow_left₀ (by positivity) hbase m_j).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hneg : 0 ≤ 2 * (k * C₂_grid * r + 2) / (1 - 2 * ε) := div_nonneg (by positivity) (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hm_ge hneg
      have hrew : (1 - 2 * ε) / genBeta β_K r K (j + 1) * (2 * (k * C₂_grid * r + 2) / (1 - 2 * ε)) =
          2 * (k * C₂_grid * r + 2) / genBeta β_K r K (j + 1) := by
        field_simp [(show 1 - 2 * ε ≠ 0 by linarith), hβj_pos.ne']
      have heq1 : (m_j : ℝ) * (-2 * (k * C₂_grid * r + 2) / (1 - 2 * ε)) =
          -((m_j : ℝ) * (2 * (k * C₂_grid * r + 2) / (1 - 2 * ε))) := by ring
      have heq2 : -2 * (k * C₂_grid * r + 2) / genBeta β_K r K (j + 1) =
          -(2 * (k * C₂_grid * r + 2) / genBeta β_K r K (j + 1)) := by ring
      linarith
    have hprev : 2 * k * C₂_grid / genBeta β_K r K j = 2 * k * C₂_grid * r / genBeta β_K r K (j + 1) := by
      rw [genBeta_succ hr1 (by omega)]
      have hβp : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
      field_simp [hβp.ne', (show r ≠ 0 by linarith)]
    simp only [Nat.add_sub_cancel]
    calc Real.exp (2 * k * C₂_grid / genBeta β_K r K j) * _
        ≤ Real.exp (2 * k * C₂_grid * r / genBeta β_K r K (j + 1)) *
          Real.exp (-2 * (k * C₂_grid * r + 2) / genBeta β_K r K (j + 1)) := by
            rw [hprev]; exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-4 / genBeta β_K r K (j + 1)) := by rw [← Real.exp_add]; congr 1; ring

/-- **Region 3 Chebyshev Decay (`j = 0`):**
When `c_β ≤ exp(-(32 k C₂_grid + 16))` and `β_0 ≤ c_β / (L_2 T)²`:
`exp(8 k C₂_grid / β_0) * ((m_0 * (2 M_w² L_2 T)) / A_0²)^{m_0} ≤ exp(-4 / β_0)`. -/
lemma gen_block0_chebyshev_decay_le {k C₂_grid M_w β_K r ε c_β T : ℝ} {K : ℕ}
    (hk : 0 < k) (hC2 : 1 ≤ C₂_grid) (hMw1 : 1 ≤ M_w) (hβ : 0 < β_K) (hr1 : 1 < r)
    (_hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hβ_hi : β_K ≤ ε / 16)
    (hc0 : 0 < c_β) (hc_small : c_β ≤ Real.exp (-(32 * k * C₂_grid + 16)))
    (hT : 1000 ≤ T) (hβ0_le : genBeta β_K r K 0 ≤ c_β / (L_2 T) ^ 2) :
    let m_0 := genM β_K r ε K 0
    Real.exp (8 * k * C₂_grid / genBeta β_K r K 0) *
      (((m_0 : ℝ) * (2 * M_w ^ 2 * L_2 T)) / (genA β_K r 1 M_w K 0) ^ 2) ^ m_0 ≤
      Real.exp (-4 / genBeta β_K r K 0) := by
  intro m_0
  have hL2 : 0 < L_2 T := L_2_pos (by linarith)
  have hβ0_pos : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
  have hβ0_eps : genBeta β_K r K 0 ≤ ε := (genBeta_le_top hβ hr1 K 0).trans (by linarith)
  have hm_le : (m_0 : ℝ) ≤ 1 / genBeta β_K r K 0 := by
    have h1 : (m_0 : ℝ) ≤ (1 - ε) / genBeta β_K r K 0 := Nat.floor_le (div_nonneg (by linarith) hβ0_pos.le)
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) hβ0_pos.le)
  have hm_ge : (1 / 2 : ℝ) / genBeta β_K r K 0 ≤ (m_0 : ℝ) := by
    dsimp only [m_0, genM]
    have hf := (Nat.sub_one_lt_floor ((1 - ε) / genBeta β_K r K 0)).le
    have h1 : (1 : ℝ) ≤ ε / genBeta β_K r K 0 := (one_le_div hβ0_pos).mpr hβ0_eps
    have h2 : (1 / 2 : ℝ) ≤ 1 - 2 * ε := by linarith
    have h3 : (1 / 2 : ℝ) / genBeta β_K r K 0 ≤ (1 - 2 * ε) / genBeta β_K r K 0 :=
      div_le_div_of_nonneg_right h2 hβ0_pos.le
    have hrew : (1 - ε) / genBeta β_K r K 0 - ε / genBeta β_K r K 0 = (1 - 2 * ε) / genBeta β_K r K 0 := by ring
    linarith
  have hA0_sq : (genA β_K r 1 M_w K 0) ^ 2 = 4 * M_w ^ 2 * (genBeta β_K r K 0) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [genA]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((genBeta β_K r K 0) ^ (-(3 / 4 : ℝ))) 2,
      ← Real.rpow_mul hβ0_pos.le]
    norm_num
  have hsr_le : Real.sqrt (genBeta β_K r K 0) * L_2 T ≤ Real.sqrt c_β := by
    have h1 := Real.sqrt_le_sqrt hβ0_le
    rw [Real.sqrt_div hc0.le, Real.sqrt_sq hL2.le] at h1
    exact (mul_le_mul_of_nonneg_right h1 hL2.le).trans_eq (div_mul_cancel₀ _ hL2.ne')
  have hbase : ((m_0 : ℝ) * (2 * M_w ^ 2 * L_2 T)) / (genA β_K r 1 M_w K 0) ^ 2 ≤
      Real.exp (-(16 * k * C₂_grid + 8)) := by
    rw [hA0_sq]
    have h1 : (m_0 : ℝ) * (2 * M_w ^ 2 * L_2 T) ≤ (1 / genBeta β_K r K 0) * (2 * M_w ^ 2 * L_2 T) :=
      mul_le_mul_of_nonneg_right hm_le (by positivity)
    have hratio : ((1 / genBeta β_K r K 0) * (2 * M_w ^ 2 * L_2 T)) /
        (4 * M_w ^ 2 * (genBeta β_K r K 0) ^ (-(3 / 2 : ℝ))) =
        (1 / 2) * (Real.sqrt (genBeta β_K r K 0) * L_2 T) := by
      have hpow : (genBeta β_K r K 0)⁻¹ / (genBeta β_K r K 0) ^ (-(3 / 2 : ℝ)) = Real.sqrt (genBeta β_K r K 0) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_sub hβ0_pos, Real.sqrt_eq_rpow]; congr 1; norm_num
      have hMw_ne : M_w ^ 2 ≠ 0 := by positivity
      calc ((1 / genBeta β_K r K 0) * (2 * M_w ^ 2 * L_2 T)) /
            (4 * M_w ^ 2 * (genBeta β_K r K 0) ^ (-(3 / 2 : ℝ)))
          = (1 / 2) * ((genBeta β_K r K 0)⁻¹ / (genBeta β_K r K 0) ^ (-(3 / 2 : ℝ))) * L_2 T := by
            field_simp [hMw_ne, hβ0_pos.ne', (Real.rpow_pos_of_pos hβ0_pos _).ne']; ring
        _ = (1 / 2) * (Real.sqrt (genBeta β_K r K 0) * L_2 T) := by rw [hpow]; ring
    have hsqrt_c : Real.sqrt c_β ≤ Real.exp (-(16 * k * C₂_grid + 8)) := by
      calc Real.sqrt c_β ≤ Real.sqrt (Real.exp (-(32 * k * C₂_grid + 16))) := Real.sqrt_le_sqrt hc_small
        _ = Real.exp (-(16 * k * C₂_grid + 8)) := by rw [← Real.exp_half]; congr 1; ring
    have hstep := (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq hratio
    linarith [Real.exp_pos (-(16 * k * C₂_grid + 8))]
  have hpow : (((m_0 : ℝ) * (2 * M_w ^ 2 * L_2 T)) / (genA β_K r 1 M_w K 0) ^ 2) ^ m_0 ≤
      Real.exp (-(8 * k * C₂_grid + 4) / genBeta β_K r K 0) := by
    refine (pow_le_pow_left₀ (by positivity) hbase m_0).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hm_ge (by positivity : 0 ≤ 16 * k * C₂_grid + 8)
    have hrew : (1 / 2 : ℝ) / genBeta β_K r K 0 * (16 * k * C₂_grid + 8) =
        (8 * k * C₂_grid + 4) / genBeta β_K r K 0 := by ring
    have heq1 : (m_0 : ℝ) * -(16 * k * C₂_grid + 8) = -((m_0 : ℝ) * (16 * k * C₂_grid + 8)) := by ring
    have heq2 : -(8 * k * C₂_grid + 4) / genBeta β_K r K 0 = -((8 * k * C₂_grid + 4) / genBeta β_K r K 0) := by ring
    linarith
  calc Real.exp (8 * k * C₂_grid / genBeta β_K r K 0) * _
      ≤ Real.exp (8 * k * C₂_grid / genBeta β_K r K 0) *
        Real.exp (-(8 * k * C₂_grid + 4) / genBeta β_K r K 0) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (-4 / genBeta β_K r K 0) := by rw [← Real.exp_add]; congr 1; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: geometric series bound `sum_rpow_neg_half_le` at `r = 2, m = 4`. -/
example : ∑ d ∈ Finset.range 4, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ d ≤ 4 / ((2 : ℝ) - 1) :=
  sum_rpow_neg_half_le (by norm_num) (by norm_num) 4

end MultiscaleBulk.OptLambda
