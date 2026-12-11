/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part1

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Part 2a: Ramaré Buckets & Expansion Identity)

Defines multiplicative prime buckets (`bucketLeft`, `bucketCount`, `primeBucket`,
`primeBucketPoly`, `cofactorBucketPoly`, `muChiSubPoly`, `ramareProdCoeff`, `ramareErrCoeff`)
and proves:
1. `primeBucket_partition`: exact partition of primes in `[P, Q]` into `bucketCount P Q Δ` buckets.
2. `sum_primes_inv_sq_tail_le`: `∑_{p ∈ [P, Q]} 1 / p² ≤ 2 / P`.
3. `ramare_diff_eq`: exact Dirichlet-polynomial expansion of
   `muChiSubPoly χ S t - ∑ r < R, primeBucketPoly * cofactorBucketPoly`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real

/-- Left endpoint `v_r = P * exp(r / Δ)` of the `r`-th multiplicative prime bucket. -/
noncomputable def bucketLeft (P Δ r : ℕ) : ℝ :=
  (P : ℝ) * Real.exp ((r : ℝ) / (Δ : ℝ))

/-- Number of multiplicative buckets covering `[P, Q]` with step `exp(1 / Δ)`. -/
noncomputable def bucketCount (P Q Δ : ℕ) : ℕ :=
  ⌈(Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ))⌉₊ + 1

/-- Primes in `[P, Q]` falling in the `r`-th multiplicative bucket `[v_r, v_{r+1})`. -/
noncomputable def primeBucket (P Q Δ r : ℕ) : Finset ℕ :=
  (Finset.Icc P Q).filter (fun p =>
    p.Prime ∧ bucketLeft P Δ r ≤ (p : ℝ) ∧ (p : ℝ) < bucketLeft P Δ (r + 1))

/-- Prime bucket Dirichlet polynomial `∑_{p ∈ primeBucket} (μ(p) χ(p) / p) * p^{-it}`. -/
noncomputable def primeBucketPoly {q : ℕ} (χ : DirichletCharacter ℂ q) (P Q Δ r : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ primeBucket P Q Δ r,
    ((ArithmeticFunction.moebius p : ℂ) * χ p / (p : ℂ)) * (p : ℂ) ^ (-(t : ℂ) * I)

/-- Ramaré cofactor Dirichlet polynomial for the `r`-th bucket with multiplicity cap `< D`. -/
noncomputable def cofactorBucketPoly {q : ℕ} (χ : DirichletCharacter ℂ q)
    (P Q D : ℕ) (X : ℝ) (Δ r : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter
      (fun m => omegaIcc P Q m < D),
    ((ArithmeticFunction.moebius m : ℂ) * χ m /
      (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * I)

/-- Subset Dirichlet polynomial `∑_{n ∈ S} (μ(n) χ(n) / n) * n^{-it}`. -/
noncomputable def muChiSubPoly {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)

/-- Coefficient of `n^{-1-it}` in `∑_{r < R} primeBucketPoly * cofactorBucketPoly`. -/
noncomputable def ramareProdCoeff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (P Q D Δ : ℕ) (X : ℝ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (bucketCount P Q Δ),
    ∑ p ∈ primeBucket P Q Δ r,
      if p ∣ n ∧ n / p ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter
          (fun m => omegaIcc P Q m < D)
      then ((ArithmeticFunction.moebius p : ℂ) * χ p) *
          ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
            (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))
      else 0

/-- Error coefficient of `n^{-it}` in `muChiSubPoly χ S t - ∑_r P_r(t) Q_r(t)`. -/
noncomputable def ramareErrCoeff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (P Q D Δ : ℕ) (X : ℝ) (n : ℕ) : ℂ :=
  let S := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun k => 1 ≤ omegaIcc P Q k ∧ omegaIcc P Q k ≤ D)
  ((if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) -
    ramareProdCoeff χ P Q D Δ X n) / (n : ℂ)

/-- Every prime `p ∈ [P, Q]` lies in a unique `primeBucket P Q Δ r` for `r < bucketCount P Q Δ`. -/
lemma primeBucket_partition {P Q Δ : ℕ} (hP : 2 ≤ P) (_hPQ : P ≤ Q) (hΔ : 1 ≤ Δ) :
    ((Finset.range (bucketCount P Q Δ)).biUnion (primeBucket P Q Δ) =
      (Finset.Icc P Q).filter Nat.Prime) ∧
    ((Finset.range (bucketCount P Q Δ) : Set ℕ).PairwiseDisjoint (primeBucket P Q Δ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  constructor
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, primeBucket, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨r, _, hIcc, hpr, _, _⟩; exact ⟨hIcc, hpr⟩
    · rintro ⟨⟨hPp, hpQ⟩, hpr⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hratio_ge1 : (1 : ℝ) ≤ (p : ℝ) / (P : ℝ) :=
        (one_le_div hP_pos).mpr (by exact_mod_cast hPp)
      have hlog_nn : 0 ≤ Real.log ((p : ℝ) / (P : ℝ)) := Real.log_nonneg hratio_ge1
      let r : ℕ := ⌊(Δ : ℝ) * Real.log ((p : ℝ) / (P : ℝ))⌋₊
      have hr_le : (r : ℝ) ≤ (Δ : ℝ) * Real.log ((p : ℝ) / (P : ℝ)) := Nat.floor_le (by positivity)
      have hr_lt : (Δ : ℝ) * Real.log ((p : ℝ) / (P : ℝ)) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have hr_lt_cnt : r < bucketCount P Q Δ := by
        unfold bucketCount
        have hlog_le : Real.log ((p : ℝ) / (P : ℝ)) ≤ Real.log ((Q : ℝ) / (P : ℝ)) :=
          Real.log_le_log (div_pos hp_pos hP_pos)
            (div_le_div_of_nonneg_right (by exact_mod_cast hpQ) hP_pos.le)
        have h1 : (r : ℝ) ≤ (Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ)) :=
          hr_le.trans (mul_le_mul_of_nonneg_left hlog_le hΔ_pos.le)
        have h2 : (r : ℝ) ≤ (⌈(Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ))⌉₊ : ℝ) :=
          h1.trans (Nat.le_ceil _)
        have h3 : r ≤ ⌈(Δ : ℝ) * Real.log ((Q : ℝ) / (P : ℝ))⌉₊ := by exact_mod_cast h2
        omega
      refine ⟨r, hr_lt_cnt, ⟨hPp, hpQ⟩, hpr, ?_, ?_⟩
      · unfold bucketLeft
        have hdiv : (r : ℝ) / (Δ : ℝ) ≤ Real.log ((p : ℝ) / (P : ℝ)) := (div_le_iff₀ hΔ_pos).mpr (by linarith)
        have hexp := Real.exp_le_exp.mpr hdiv
        rw [Real.exp_log (div_pos hp_pos hP_pos)] at hexp
        exact (le_div_iff₀' hP_pos).mp hexp |>.trans_eq (by ring)
      · unfold bucketLeft
        have hdiv : Real.log ((p : ℝ) / (P : ℝ)) < ((r + 1 : ℕ) : ℝ) / (Δ : ℝ) := by
          rw [lt_div_iff₀ hΔ_pos]; push_cast; linarith
        have hexp := Real.exp_lt_exp.mpr hdiv
        rw [Real.exp_log (div_pos hp_pos hP_pos)] at hexp
        have hmul := (div_lt_iff₀' hP_pos).mp hexp
        linarith
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    have h1 := (Finset.mem_filter.mp hp₁).2.2
    have h2 := (Finset.mem_filter.mp hp₂).2.2
    have hmono : ∀ a b : ℕ, a ≤ b → bucketLeft P Δ a ≤ bucketLeft P Δ b := fun a b hab => by
      unfold bucketLeft
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by exact_mod_cast hab) hΔ_pos.le)) hP_pos.le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono (r₁ + 1) r₂ (by omega); linarith [h1.2, h2.1]
    · have := hmono (r₂ + 1) r₁ (by omega); linarith [h2.2, h1.1]

/-- Elementary telescoping tail bound `∑_{p ∈ [P, Q]} 1 / p² ≤ 2 / P` for `2 ≤ P`. -/
lemma sum_primes_inv_sq_tail_le {P Q : ℕ} (hP : 2 ≤ P) :
    ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / (P : ℝ) := by
  have hsub : (Finset.Icc P Q).filter Nat.Prime ⊆ Finset.Icc P Q := Finset.filter_subset _ _
  have h1 : ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Icc P Q, (1 : ℝ) / (n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have htele : ∑ n ∈ Finset.Icc P Q, (1 : ℝ) / (n : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Icc P Q, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hP (Finset.mem_Icc.mp hn).1
    have hdiff : (1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
      field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  by_cases hPQ : P ≤ Q
  · have hsum_tele : ∑ n ∈ Finset.Icc P Q, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ)) =
        (1 : ℝ) / ((P : ℝ) - 1) - (1 : ℝ) / (Q : ℝ) := by
      set k := Q - P
      have hQ : Q = P + k := by omega
      rw [hQ]
      clear hQ
      induction k with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.Icc P (P + (m + 1)) = insert (P + (m + 1)) (Finset.Icc P (P + m)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : P + (m + 1) ∉ Finset.Icc P (P + m) := by simp
        rw [hsplit, Finset.sum_insert hnot, ih]
        push_cast; ring
    have hP2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have hPm1 : (1 : ℝ) / ((P : ℝ) - 1) ≤ 2 / (P : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hQ_nn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc P Q = ∅ := Finset.Icc_eq_empty hPQ
    rw [hemp, Finset.filter_empty, Finset.sum_empty]
    positivity

/-- Exact Dirichlet-polynomial expansion of `muChiSubPoly χ S t - ∑_r P_r(t) Q_r(t)` over `Icc (⌊X⌋₊ + 1) ⌊6 * X⌋₊`. -/
lemma ramare_diff_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {P Q D Δ : ℕ} {X : ℝ} (hP : 2 ≤ P) (hΔ : 1 ≤ Δ) (hX : 16 ≤ X) (t : ℝ) :
    let S := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => 1 ≤ omegaIcc P Q n ∧ omegaIcc P Q n ≤ D)
    muChiSubPoly χ S t -
        ∑ r ∈ Finset.range (bucketCount P Q Δ),
          primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t =
      ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊6 * X⌋₊,
        ramareErrCoeff χ P Q D Δ X n * (n : ℂ) ^ (-(t : ℂ) * I) := by
  intro S
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hX_pos : 0 < X := by linarith
  have hexp_le : Real.exp (1 / (Δ : ℝ)) ≤ 3 := by
    have h1 : (1 : ℝ) / (Δ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hΔ) hΔ_pos.le
    calc Real.exp (1 / (Δ : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  set N₁ : ℕ := ⌊X⌋₊ + 1
  set N₂ : ℕ := ⌊6 * X⌋₊
  have hS_sub : S ⊆ Finset.Icc N₁ N₂ := fun n hn => by
    have hm := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨by omega, le_trans hm.2 (Nat.floor_mono (by linarith))⟩
  have hmu_eq : muChiSubPoly χ S t =
      ∑ n ∈ Finset.Icc N₁ N₂,
        ((if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) / (n : ℂ)) *
          (n : ℂ) ^ (-(t : ℂ) * I) := by
    unfold muChiSubPoly
    rw [← Finset.sum_subset hS_sub]
    · exact Finset.sum_congr rfl fun n hn => by simp [hn]
    · intro n _ hnot; simp [hnot]
  have hprod_eq : ∑ r ∈ Finset.range (bucketCount P Q Δ),
        primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t =
      ∑ n ∈ Finset.Icc N₁ N₂, (ramareProdCoeff χ P Q D Δ X n / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) := by
    have hterm : ∀ r ∈ Finset.range (bucketCount P Q Δ),
        primeBucketPoly χ P Q Δ r t * cofactorBucketPoly χ P Q D X Δ r t =
        ∑ n ∈ Finset.Icc N₁ N₂,
          ((∑ p ∈ primeBucket P Q Δ r,
            if p ∣ n ∧ n / p ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter
                (fun m => omegaIcc P Q m < D)
            then ((ArithmeticFunction.moebius p : ℂ) * χ p) *
                ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
                  (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))
            else 0) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) := fun r _ => by
      unfold primeBucketPoly cofactorBucketPoly
      rw [Finset.sum_mul]
      have hstep1 : ∀ p ∈ primeBucket P Q Δ r,
          ((ArithmeticFunction.moebius p : ℂ) * χ p / (p : ℂ)) * (p : ℂ) ^ (-(t : ℂ) * I) *
            ∑ m ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter
              (fun m => omegaIcc P Q m < D),
              ((ArithmeticFunction.moebius m : ℂ) * χ m /
                (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * I) =
          ∑ n ∈ Finset.Icc N₁ N₂,
            ((if p ∣ n ∧ n / p ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter
                (fun m => omegaIcc P Q m < D)
              then ((ArithmeticFunction.moebius p : ℂ) * χ p) *
                  ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
                    (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))
              else 0) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) := fun p hp => by
        rw [Finset.mul_sum]
        have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
        have hp_b : bucketLeft P Δ r ≤ (p : ℝ) ∧ (p : ℝ) < bucketLeft P Δ (r + 1) :=
          (Finset.mem_filter.mp hp).2.2
        have hv_pos : 0 < bucketLeft P Δ r := by unfold bucketLeft; positivity
        have hv_ratio : bucketLeft P Δ (r + 1) = bucketLeft P Δ r * Real.exp (1 / (Δ : ℝ)) := by
          unfold bucketLeft; rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]; ring
        set Mset := (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter
          (fun m => omegaIcc P Q m < D)
        have hfilter : ∑ n ∈ Finset.Icc N₁ N₂,
              ((if p ∣ n ∧ n / p ∈ Mset
                then ((ArithmeticFunction.moebius p : ℂ) * χ p) *
                    ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
                      (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))
                else 0) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) =
            ∑ n ∈ (Finset.Icc N₁ N₂).filter (fun n => p ∣ n ∧ n / p ∈ Mset),
              (((ArithmeticFunction.moebius p : ℂ) * χ p) *
                ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
                  (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ)) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc N₁ N₂) (fun n => p ∣ n ∧ n / p ∈ Mset)]
          have h0 : ∑ n ∈ (Finset.Icc N₁ N₂).filter (fun n => ¬(p ∣ n ∧ n / p ∈ Mset)),
              ((if p ∣ n ∧ n / p ∈ Mset then
                ((ArithmeticFunction.moebius p : ℂ) * χ p) *
                  ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
                    (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))
              else 0) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) = 0 :=
            Finset.sum_eq_zero fun n hn => by
              have hnot := (Finset.mem_filter.mp hn).2; simp [hnot]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun n hn => by
            have hin := (Finset.mem_filter.mp hn).2; simp [hin]
        rw [hfilter]
        refine Finset.sum_nbij (fun m => p * m) ?_ ?_ ?_ ?_
        · intro m hm
          have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
          have hm_gt : X / bucketLeft P Δ r < (m : ℝ) := by
            have h1 : X / bucketLeft P Δ r < (⌊X / bucketLeft P Δ r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2 : (⌊X / bucketLeft P Δ r⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hIoc.1
            linarith
          have hm_le : (m : ℝ) ≤ 2 * X / bucketLeft P Δ r :=
            (Nat.le_floor_iff (by positivity)).mp hIoc.2
          have hpm_gt : X < ((p * m : ℕ) : ℝ) := by
            rw [Nat.cast_mul]
            have h1 : X = bucketLeft P Δ r * (X / bucketLeft P Δ r) := by field_simp [hv_pos.ne']
            nlinarith [hp_b.1, hm_gt]
          have hpm_le : ((p * m : ℕ) : ℝ) ≤ 6 * X := by
            rw [Nat.cast_mul]
            have h1 : (p : ℝ) * (m : ℝ) ≤ (bucketLeft P Δ r * Real.exp (1 / (Δ : ℝ))) * (2 * X / bucketLeft P Δ r) :=
              mul_le_mul (by linarith [hp_b.2, hv_ratio]) hm_le (Nat.cast_nonneg m) (by positivity)
            have h2 : (bucketLeft P Δ r * Real.exp (1 / (Δ : ℝ))) * (2 * X / bucketLeft P Δ r) =
                2 * Real.exp (1 / (Δ : ℝ)) * X := by field_simp [hv_pos.ne']
            nlinarith [h1, h2, hexp_le]
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.le_floor hpm_le⟩,
            dvd_mul_right p m, by rwa [Nat.mul_div_cancel_left m hp_pr.pos]⟩
          have hlt : ⌊X⌋₊ < p * m := (Nat.floor_lt hX_pos.le).mpr hpm_gt
          omega
        · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hp_pr.pos h
        · intro n hn
          have ⟨hdvd, hm_in⟩ := (Finset.mem_filter.mp hn).2
          exact ⟨n / p, hm_in, Nat.mul_div_cancel' hdvd⟩
        · intro m hm
          have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
          rw [Nat.mul_div_cancel_left m hp_pr.pos]
          have hpow : (p : ℂ) ^ (-(t : ℂ) * I) * (m : ℂ) ^ (-(t : ℂ) * I) =
              ((p * m : ℕ) : ℂ) ^ (-(t : ℂ) * I) := by
            have h1 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            have h2 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h2.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by rw [Nat.cast_mul]; positivity)),
              ← Complex.ofReal_log h1.le, ← Complex.ofReal_log h2.le,
              ← Complex.ofReal_log (Nat.cast_nonneg (p * m)), ← Complex.exp_add, ← add_mul,
              ← Complex.ofReal_add, ← Real.log_mul h1.ne' h2.ne', ← Nat.cast_mul]
          rw [Nat.cast_mul]
          have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
          have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          calc ((ArithmeticFunction.moebius p : ℂ) * χ p / (p : ℂ)) * (p : ℂ) ^ (-(t : ℂ) * I) *
                (((ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ)) *
                  (m : ℂ) ^ (-(t : ℂ) * I))
              = (((ArithmeticFunction.moebius p : ℂ) * χ p) *
                  ((ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ)) /
                  ((p : ℂ) * (m : ℂ))) * ((p : ℂ) ^ (-(t : ℂ) * I) * (m : ℂ) ^ (-(t : ℂ) * I)) := by
                field_simp [hp_ne, hm_ne]
            _ = _ := by rw [hpow, Nat.cast_mul]
      rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => by simp only [ramareProdCoeff, Finset.sum_div, Finset.sum_mul]
  rw [hmu_eq, hprod_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => by unfold ramareErrCoeff; ring

/-- Non-vacuity witness for `T3D_MR_Prop1Part2a`. -/
example : bucketLeft 2 1 0 = 2 := by
  simp [bucketLeft]

end HardGapBarrier1.ShellLowerBound
