/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.ShortExpSum.CofactorHalasz
import BallotBessel.ShortExpSum.LargeValuesInt
import BallotBessel.ShortExpSum.LargeValuesPrimes
import BallotBessel.ShortExpSum.SiftedRamareSmall

/-!
# Unconditional Final-Interval `𝒰` Bounds (`QuantProp1Last`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
unconditional MR16 §8.3 bounds for the final interval `[P_*, Q_*]`:
1. `siftedCofactorPoly_halasz_uncond`: inclusion-exclusion over a finite family of prime sets `E`
   disjoint from `[P_*, Q_*]` + Abel summation + `cofactor_ramare_halasz_uncond`.
2. `small_last_interval_l2_bound_uncond`: `𝒯_S` bound when all buckets on `[P_*, Q_*]` are `≤ V_*`
   and `|𝒯_S| ≤ K_card`, via `halasz_integers_uncond` (`LargeValuesInt`).
3. `large_last_interval_l2_bound_uncond`: `𝒯_L` bound when every `t ∈ 𝒯_L` has a bucket `> V_*`
   and `‖siftedCofactorPoly‖ ≤ E_cof`, via `prime_dirichlet_large_values` + `halasz_primes_uncond`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

private lemma norm_moebius_le_one_qpl (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

/-- Pointwise inclusion-exclusion over a finite family `I` of prime sets `E j`:
`1_{∀ j ∈ I, ∃ p ∈ E j, p ∣ m} = ∑_{F ⊆ I} (-1)^{|F|} 1_{∀ p ∈ ⋃_{j ∈ F} E j, ¬ p ∣ m}`. -/
lemma inclusion_exclusion_prime_sets (I : Finset ℕ) (E : ℕ → Finset ℕ) (m : ℕ) :
    (if ∀ j ∈ I, ∃ p ∈ E j, p ∣ m then (1 : ℂ) else 0) =
      ∑ F ∈ I.powerset, ((-1 : ℂ) ^ F.card) *
        (if ∀ p ∈ F.biUnion E, ¬ p ∣ m then (1 : ℂ) else 0) := by
  set B : Finset ℕ := I.filter (fun j => ∀ p ∈ E j, ¬ p ∣ m)
  have hiff : ∀ F ∈ I.powerset, (∀ p ∈ F.biUnion E, ¬ p ∣ m) ↔ F ⊆ B := fun F hF => by
    constructor
    · intro h j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hF hj, fun p hp => h p (Finset.mem_biUnion.mpr ⟨j, hj, hp⟩)⟩
    · intro hFB p hp
      obtain ⟨j, hjF, hpEj⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp (hFB hjF)).2 p hpEj
  have hrhs : ∑ F ∈ I.powerset, ((-1 : ℂ) ^ F.card) *
        (if ∀ p ∈ F.biUnion E, ¬ p ∣ m then (1 : ℂ) else 0) =
      ∑ F ∈ B.powerset, (-1 : ℂ) ^ F.card := by
    have hsub : B.powerset ⊆ I.powerset := Finset.powerset_mono.mpr (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun F hF => ?_
      have hFB : F ⊆ B := Finset.mem_powerset.mp hF
      have h1 : ∀ p ∈ F.biUnion E, ¬ p ∣ m := (hiff F (hsub hF)).mpr hFB
      rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim), mul_one]
    · intro F hFI hnotB
      have hnot : ¬ ∀ p ∈ F.biUnion E, ¬ p ∣ m := fun h => hnotB (Finset.mem_powerset.mpr ((hiff F hFI).mp h))
      rw [ite_eq_right_iff.mpr (fun hp => (hnot hp).elim), mul_zero]
  rw [hrhs]
  have hbin : ∑ F ∈ B.powerset, (-1 : ℂ) ^ F.card = (1 + (-1 : ℂ)) ^ B.card := by
    have h := Finset.sum_powerset_apply_card (x := B) (f := fun k => (-1 : ℂ) ^ k)
    have h2 := add_pow (-1 : ℂ) 1 B.card
    simp only [one_pow, mul_one] at h2
    rw [h, show (1 + (-1 : ℂ)) = (-1 : ℂ) + 1 by ring, h2]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hbin, add_neg_cancel]
  by_cases hB : B = ∅
  · have hall : ∀ j ∈ I, ∃ p ∈ E j, p ∣ m := fun j hj => by
      by_contra hnone; push Not at hnone
      exact Finset.notMem_empty j (hB ▸ Finset.mem_filter.mpr ⟨hj, hnone⟩)
    rw [ite_eq_left_iff.mpr (fun hn => (hn hall).elim), hB, Finset.card_empty, pow_zero]
  · have hcard : B.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
    have hnot : ¬ ∀ j ∈ I, ∃ p ∈ E j, p ∣ m := by
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hB
      intro hall
      obtain ⟨p, hp, hdvd⟩ := hall j (Finset.mem_filter.mp hj).1
      exact (Finset.mem_filter.mp hj).2 p hp hdvd
    simp [hnot, zero_pow hcard]

/-- Elementary Abel summation by parts removing `1 / (m : ℂ)` on `Ioc A B` (`1 ≤ A ≤ B`):
if `‖∑ m ∈ Ioc A k, c m‖ ≤ H` for all `k ∈ Icc A B`, then
`‖∑ m ∈ Ioc A B, c m / (m : ℂ)‖ ≤ H / ((A + 1 : ℕ) : ℝ)`. -/
lemma abel_div_nat_bound {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (c : ℕ → ℂ) {H : ℝ} (hH : 0 ≤ H)
    (hpref : ∀ k : ℕ, A ≤ k → k ≤ B → ‖∑ m ∈ Finset.Ioc A k, c m‖ ≤ H) :
    ‖∑ m ∈ Finset.Ioc A B, c m / (m : ℂ)‖ ≤ H / ((A + 1 : ℕ) : ℝ) := by
  by_cases heq : A = B
  · subst heq; simp only [Finset.Ioc_self, Finset.sum_empty, norm_zero]; positivity
  have hlt : A < B := lt_of_le_of_ne hAB heq
  let S : ℕ → ℂ := fun k => ∑ m ∈ Finset.Ioc A k, c m
  have hS_step : ∀ m : ℕ, A + 1 ≤ m → c m = S m - S (m - 1) := fun m hm => by
    dsimp only [S]
    have hI : Finset.Ioc A m = insert m (Finset.Ioc A (m - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp; omega)]; ring
  have hsum_id : ∑ m ∈ Finset.Ioc A B, c m / (m : ℂ) =
      S B / (B : ℂ) + ∑ k ∈ Finset.Ioc A (B - 1), S k * (1 / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ)) := by
    have hrew : ∑ m ∈ Finset.Ioc A B, c m / (m : ℂ) =
        (∑ m ∈ Finset.Ioc A B, S m / (m : ℂ)) - ∑ m ∈ Finset.Ioc A B, S (m - 1) / (m : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hS_step m (by have := (Finset.mem_Ioc.mp hm).1; omega), sub_div]
    rw [hrew]
    have h1 : ∑ m ∈ Finset.Ioc A B, S m / (m : ℂ) =
        S B / (B : ℂ) + ∑ k ∈ Finset.Ioc A (B - 1), S k / (k : ℂ) := by
      have hI : Finset.Ioc A B = insert B (Finset.Ioc A (B - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp; omega)]
    have h2 : ∑ m ∈ Finset.Ioc A B, S (m - 1) / (m : ℂ) =
        ∑ k ∈ Finset.Ioc A (B - 1), S k / ((k + 1 : ℕ) : ℂ) := by
      have hI : Finset.Ioc A B = insert (A + 1) (Finset.Ioc (A + 1) B) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), show A + 1 - 1 = A by omega]
      have hSA : S A = 0 := by simp [S]
      rw [hSA, zero_div, zero_add]
      refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; have h := Finset.mem_Ioc.mp hm; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro m₁ h1 m₂ h2 heq; dsimp only at heq; have := (Finset.mem_Ioc.mp h1).1; have := (Finset.mem_Ioc.mp h2).1; omega
      · intro k hk; have h := Finset.mem_Ioc.mp hk; exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro m hm; have := (Finset.mem_Ioc.mp hm).1; rw [show m - 1 + 1 = m by omega]
    rw [h1, h2, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum_id]
  have h1 : ‖S B / (B : ℂ)‖ ≤ H / (B : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hpref B hAB le_rfl) (Nat.cast_nonneg B)
  have h2 : ‖∑ k ∈ Finset.Ioc A (B - 1), S k * (1 / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ))‖ ≤
      H * (1 / ((A + 1 : ℕ) : ℝ) - 1 / (B : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ k ∈ Finset.Ioc A (B - 1),
        ‖S k * (1 / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ))‖ ≤ H * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := fun k hk => by
      have hkI := Finset.mem_Ioc.mp hk
      rw [norm_mul]
      have hdiff_r : (1 : ℂ) / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ) = ((1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      have hdiff_nn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := sub_nonneg.mpr
        (one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k))
      rw [hdiff_r, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_right (hpref k (by omega) (by omega)) hdiff_nn
    have htele : ∑ k ∈ Finset.Ioc A (B - 1), ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
        1 / ((A + 1 : ℕ) : ℝ) - 1 / (B : ℝ) := by
      have hrange : ∑ k ∈ Finset.Ioc A (B - 1), ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
          ∑ i ∈ Finset.range (B - 1 - A), ((1 : ℝ) / (((A + 1 + i : ℕ) : ℝ)) - 1 / (((A + 1 + (i + 1) : ℕ) : ℝ))) := by
        refine Finset.sum_nbij (fun k => k - (A + 1)) ?_ ?_ ?_ ?_
        · intro k hk; have := Finset.mem_Ioc.mp hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ h1 k₂ h2 heq; dsimp only at heq; have := (Finset.mem_Ioc.mp h1).1; have := (Finset.mem_Ioc.mp h2).1; omega
        · intro i hi; have := Finset.mem_range.mp hi; exact ⟨A + 1 + i, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro k hk; have := (Finset.mem_Ioc.mp hk).1
          rw [show A + 1 + (k - (A + 1)) = k by omega, show A + 1 + (k - (A + 1) + 1) = k + 1 by omega]
      rw [hrange]
      have hts := Finset.sum_range_sub' (fun i => (1 : ℝ) / ((A + 1 + i : ℕ) : ℝ)) (B - 1 - A)
      rw [hts, add_zero, show A + 1 + (B - 1 - A) = B by omega]
    calc _ ≤ ∑ k ∈ Finset.Ioc A (B - 1), H * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hpt
      _ = H * ∑ k ∈ Finset.Ioc A (B - 1), (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ = H * (1 / ((A + 1 : ℕ) : ℝ) - 1 / (B : ℝ)) := by rw [htele]
  refine (norm_add_le _ _).trans ?_
  linarith [show H / (B : ℝ) + H * (1 / ((A + 1 : ℕ) : ℝ) - 1 / (B : ℝ)) = H / ((A + 1 : ℕ) : ℝ) by ring]

/-- **Unconditional Sifted Cofactor Halász Bound (`siftedCofactorPoly_halasz_uncond`):**
For any finite family `I` of prime sets `E j` disjoint from `[P, Q]` with all primes `≤ ⌊M^{3/4}⌋₊`,
letting `G_base m := ∀ j ∈ I, ∃ p ∈ E j, p ∣ m` and `M := X / bucketLeft P Δ r`:
`‖siftedCofactorPoly χ G_base P Q X Δ r t‖ ≤ 2 ^ I.card * C_cof * ((log Q / log P) * (log M)^{-1/256} + (log Q / log P)^3 * exp(-log M / (4 * log Q)))`. -/
theorem siftedCofactorPoly_halasz_uncond :
    ∃ C_cof M₀ : ℝ, 0 < C_cof ∧ 256 ≤ M₀ ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
        (I : Finset ℕ) (E : ℕ → Finset ℕ) (P Q Δ r : ℕ) (X t : ℝ),
        let M : ℝ := X / bucketLeft P Δ r
        M₀ ≤ M →
        (q : ℝ) ≤ (Real.log (M ^ (3 / 4 : ℝ))) ^ (1 / 125 : ℝ) →
        |t| ≤ M ^ (3 / 2 : ℝ) / 2 →
        5 ≤ P → P ≤ Q → (Q : ℝ) ≤ M ^ (3 / 4 : ℝ) →
        (∀ j ∈ I, ∀ p ∈ E j, p.Prime ∧ p ≤ ⌊M ^ (3 / 4 : ℝ)⌋₊ ∧ p ∉ (Finset.Icc P Q).filter Nat.Prime) →
        ‖siftedCofactorPoly χ (fun m => ∀ j ∈ I, ∃ p ∈ E j, p ∣ m) P Q X Δ r t‖ ≤
          (2 : ℝ) ^ I.card * C_cof *
            ((Real.log (Q : ℝ) / Real.log (P : ℝ)) * (Real.log M) ^ (-(1 / 256 : ℝ)) +
              (Real.log (Q : ℝ) / Real.log (P : ℝ)) ^ 3 * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ)))) := by
  obtain ⟨C_cof, M₀, hC_cof, hM₀, hcrh⟩ := cofactor_ramare_halasz_uncond
  refine ⟨C_cof, M₀, hC_cof, hM₀, fun {q} _ χ I E P Q Δ r X t => ?_⟩
  intro M hM hq ht hP hPQ hQM hE
  have hM256 : 256 ≤ M := hM₀.trans hM
  have hM_pos : 0 < M := by linarith
  set S := (Finset.Icc P Q).filter Nat.Prime
  set H_bd : ℝ := C_cof * M *
    ((Real.log (Q : ℝ) / Real.log (P : ℝ)) * (Real.log M) ^ (-(1 / 256 : ℝ)) +
      (Real.log (Q : ℝ) / Real.log (P : ℝ)) ^ 3 * Real.exp (-Real.log M / (4 * Real.log (Q : ℝ))))
  have hH_nn : 0 ≤ H_bd := by
    have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
    have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
    have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
    dsimp only [H_bd]; positivity
  -- Rewrite `siftedCofactorPoly` by inclusion-exclusion
  have hie : siftedCofactorPoly χ (fun m => ∀ j ∈ I, ∃ p ∈ E j, p ∣ m) P Q X Δ r t =
      ∑ F ∈ I.powerset, ((-1 : ℂ) ^ F.card) *
        ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ((siftedChi (F.biUnion E) χ m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) / (m : ℂ) := by
    unfold siftedCofactorPoly
    rw [show 2 * X / bucketLeft P Δ r = 2 * M by dsimp only [M]; ring, Finset.sum_filter]
    have hpt : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
        (if ∀ j ∈ I, ∃ p ∈ E j, p ∣ m then
          ((ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)
        else 0) =
        ∑ F ∈ I.powerset, ((-1 : ℂ) ^ F.card) *
          (((siftedChi (F.biUnion E) χ m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) / (m : ℂ)) := fun m _ => by
      have hω_eq : ((1 + omegaIcc P Q m : ℕ) : ℝ) = (((S.filter (· ∣ m)).card + 1 : ℕ) : ℝ) := by
        have hc : omegaIcc P Q m = (S.filter (· ∣ m)).card := by
          unfold omegaIcc; congr 1; ext p; simp only [S, Finset.mem_filter]; tauto
        rw [hc, Nat.add_comm]
      have hinc := inclusion_exclusion_prime_sets I E m
      have hmul : (if ∀ j ∈ I, ∃ p ∈ E j, p ∣ m then
            ((ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)
          else 0) =
          (if ∀ j ∈ I, ∃ p ∈ E j, p ∣ m then (1 : ℂ) else 0) *
            (((ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
        split_ifs <;> simp
      rw [hmul, hinc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [hω_eq]; simp only [Complex.ofReal_natCast, siftedChi, siftedMoebius]
      split_ifs <;> ring
    calc _ = ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ F ∈ I.powerset, ((-1 : ℂ) ^ F.card) *
            (((siftedChi (F.biUnion E) χ m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) / (m : ℂ)) :=
          Finset.sum_congr rfl fun m hm => by convert hpt m hm
      _ = ∑ F ∈ I.powerset, ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ((-1 : ℂ) ^ F.card) *
            (((siftedChi (F.biUnion E) χ m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) / (m : ℂ)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun F _ => (Finset.mul_sum _ _ _).symm
  rw [hie]
  refine (norm_sum_le _ _).trans ?_
  have hperF : ∀ F ∈ I.powerset,
      ‖((-1 : ℂ) ^ F.card) * ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
        ((siftedChi (F.biUnion E) χ m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) / (m : ℂ)‖ ≤
      H_bd / M := fun F hF => by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hFI : F ⊆ I := Finset.mem_powerset.mp hF
    have hEF_pr : ∀ p ∈ F.biUnion E, p.Prime := fun p hp => by
      obtain ⟨j, hjF, hpEj⟩ := Finset.mem_biUnion.mp hp; exact (hE j (hFI hjF) p hpEj).1
    have hEF_le : ∀ p ∈ F.biUnion E, p ≤ ⌊M ^ (3 / 4 : ℝ)⌋₊ := fun p hp => by
      obtain ⟨j, hjF, hpEj⟩ := Finset.mem_biUnion.mp hp; exact (hE j (hFI hjF) p hpEj).2.1
    have hEF_disj : Disjoint (F.biUnion E) S := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      obtain ⟨j, hjF, hpEj⟩ := Finset.mem_biUnion.mp hp1; exact (hE j (hFI hjF) p hpEj).2.2 hp2
    have hA1 : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hAB : ⌊M⌋₊ ≤ ⌊2 * M⌋₊ := Nat.floor_mono (by linarith)
    have hpref : ∀ k : ℕ, ⌊M⌋₊ ≤ k → k ≤ ⌊2 * M⌋₊ →
        ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ k, (siftedChi (F.biUnion E) χ m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ H_bd := by
      intro k hk1 hk2
      by_cases hkeq : k = ⌊M⌋₊
      · subst hkeq; simp [hH_nn]
      have hk_gt : M ≤ (k : ℝ) := by
        have hlt : ⌊M⌋₊ + 1 ≤ k := by omega
        have : (⌊M⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        linarith [Nat.lt_floor_add_one M]
      have hk_le : (k : ℝ) ≤ 2 * M := (Nat.cast_le.mpr hk2).trans (Nat.floor_le (by linarith))
      have hcr := hcrh M hM q hq χ t ht P Q hP hPQ hQM (F.biUnion E) hEF_pr hEF_le hEF_disj M (k : ℝ) le_rfl hk_gt hk_le
      rwa [Nat.floor_natCast] at hcr
    have hab := abel_div_nat_bound hA1 hAB
      (fun m => (siftedChi (F.biUnion E) χ m / (((S.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I))
      hH_nn hpref
    have hM_lt : M ≤ ((⌊M⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.lt_floor_add_one M]
    exact hab.trans (div_le_div_of_nonneg_left hH_nn hM_pos hM_lt)
  calc ∑ F ∈ I.powerset, _ ≤ ∑ _F ∈ I.powerset, (H_bd / M) := Finset.sum_le_sum hperF
    _ = ((I.powerset.card : ℕ) : ℝ) * (H_bd / M) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ I.card * (H_bd / M) := by rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    _ = _ := by dsimp only [H_bd]; field_simp [hM_pos.ne']

/-- **Unconditional Small-Last-Interval Regime `𝒯_S` (`small_last_interval_l2_bound_uncond`):**
When all buckets on `[P, Q]` satisfy `‖P_r(t)‖ ≤ V` on `𝒯_S`, uses `halasz_integers_uncond`. -/
theorem small_last_interval_l2_bound_uncond :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (G : ℕ → Prop)
        (P Q Δ : ℕ) (X T V : ℝ),
        2 ≤ P → P ≤ Q → 1 ≤ Δ → 16 ≤ X → 16 * (3 * (Q : ℝ)) ≤ X → 0 ≤ T → 0 ≤ V →
        ∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) →
          (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
          (∀ t ∈ 𝒯, ∀ r ∈ Finset.range (bucketCount P Q Δ), ‖primeBucketPoly χ P Q Δ r t‖ ≤ V) →
          ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range (bucketCount P Q Δ),
              primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 ≤
            4 * C₉ * ((bucketCount P Q Δ : ℝ) ^ 2) * V ^ 2 *
              (1 + (𝒯.card : ℝ) * (X / (3 * (Q : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) *
                (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) := by
  obtain ⟨C₉, hC₉, hhal⟩ := halasz_integers_uncond
  refine ⟨C₉, hC₉, fun {q} _ χ G P Q Δ X T V hP hPQ hΔ hX hQX hT hV 𝒯 h𝒯_bd h𝒯_sep hsmall => ?_⟩
  set R := bucketCount P Q Δ
  have hX_pos : 0 < X := by linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcs : ∀ t ∈ 𝒯,
      ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 ≤
        (R : ℝ) * V ^ 2 * ∑ r ∈ Finset.range R, ‖siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 := fun t ht => by
    have h1 : ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ≤
        ∑ r ∈ Finset.range R, V * ‖siftedCofactorPoly χ G P Q X Δ r t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr =>
        (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hsmall t ht r hr) (norm_nonneg _)))
    have h2 : (∑ r ∈ Finset.range R, V * ‖siftedCofactorPoly χ G P Q X Δ r t‖) ^ 2 ≤
        (R : ℝ) * ∑ r ∈ Finset.range R, (V * ‖siftedCofactorPoly χ G P Q X Δ r t‖) ^ 2 := by
      simpa [Finset.card_range] using sq_sum_le_card_mul_sum_sq (s := Finset.range R)
        (f := fun r => V * ‖siftedCofactorPoly χ G P Q X Δ r t‖)
    refine ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2).trans_eq ?_
    simp_rw [mul_pow, ← Finset.mul_sum]; ring
  have hper_r : ∀ r ∈ Finset.range R,
      ∑ t ∈ 𝒯, ‖siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 ≤
        4 * C₉ * (1 + (𝒯.card : ℝ) * (X / (3 * (Q : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) *
          (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) := fun r hr => by
    set L := bucketLeft P Δ r
    have hL_pos : 0 < L := by unfold L bucketLeft; positivity
    have hL_le3Q : L ≤ 3 * (Q : ℝ) := bucketLeft_le_three_mul hP hPQ hΔ (Finset.mem_range.mp hr)
    set M : ℝ := X / L
    have hM_ge_XQ : X / (3 * (Q : ℝ)) ≤ M := div_le_div_of_nonneg_left hX_pos.le hL_pos hL_le3Q
    have hM_ge16 : 16 ≤ M := (le_div_iff₀ (by positivity)).mpr (by linarith) |>.trans hM_ge_XQ
    have hM_pos : 0 < M := by linarith
    set M₁ : ℕ := ⌊M⌋₊ + 1
    set M₂ : ℕ := ⌊2 * M⌋₊
    have hM1_ge1 : 1 ≤ M₁ := by omega
    have hM1_le_M2 : M₁ ≤ M₂ := by
      have h1 : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM_pos.le
      have h2 : 2 * M < (⌊2 * M⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
      exact_mod_cast (show (M₁ : ℝ) ≤ (M₂ : ℝ) by dsimp only [M₁, M₂]; push_cast; linarith)
    let b : ℕ → ℂ := fun m =>
      if G m then (ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ) else 0
    have hpoly : ∀ t : ℝ, siftedCofactorPoly χ G P Q X Δ r t = ∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I) := fun t => by
      unfold siftedCofactorPoly
      rw [show 2 * X / bucketLeft P Δ r = 2 * M by dsimp only [M, L]; ring]
      have hsub : (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun m => G m) ⊆ Finset.Icc M₁ M₂ := fun m hm => by
        have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1; exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun m hm => by simp [b, (Finset.mem_filter.mp hm).2]
      · intro m hm hnot
        have hng : ¬ G m := fun h => hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩, h⟩)
        simp [b, hng]
    simp_rw [hpoly]
    have hmv := hhal M₁ M₂ hM1_ge1 hM1_le_M2 b T hT 𝒯 h𝒯_bd h𝒯_sep
    have hl2 : ∑ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ^ 2 ≤ 2 / M := by
      have hpt : ∀ m ∈ Finset.Icc M₁ M₂, ‖b m‖ ^ 2 ≤ 1 / M ^ 2 := fun m hm => by
        have hm_gt : M < (m : ℝ) := by
          have : (⌊M⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          linarith [Nat.lt_floor_add_one M]
        dsimp only [b]; split_ifs
        · rw [norm_div, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have h1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖χ m‖ / ((1 + omegaIcc P Q m : ℕ) : ℝ) ≤ 1 :=
            (div_le_one (by positivity)).mpr (((mul_le_mul (norm_moebius_le_one_qpl m) (norm_dirichletChar_le_one χ m)
              (norm_nonneg _) zero_le_one).trans (by norm_num : (1 : ℝ) * 1 ≤ 1)).trans
              (by exact_mod_cast (by omega : 1 ≤ 1 + omegaIcc P Q m) : (1 : ℝ) ≤ ((1 + omegaIcc P Q m : ℕ) : ℝ)))
          calc _ ≤ (1 / M) ^ 2 := pow_le_pow_left₀ (by positivity) (div_le_div₀ zero_le_one h1 hM_pos hm_gt.le) 2
            _ = 1 / M ^ 2 := by ring
        · simp; positivity
      calc _ ≤ ((Finset.Icc M₁ M₂).card : ℝ) * (1 / M ^ 2) := (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (2 * M) * (1 / M ^ 2) := mul_le_mul_of_nonneg_right (by
            rw [Nat.card_Icc]; exact (Nat.cast_le.mpr (by omega : M₂ + 1 - M₁ ≤ M₂)).trans (Nat.floor_le (by positivity))) (by positivity)
        _ = 2 / M := by field_simp [hM_pos.ne']
    have hM2_le : (M₂ : ℝ) ≤ 2 * M := Nat.floor_le (by positivity)
    have hM2_pow : (M₂ : ℝ) ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) / M ≤ 2 * (X / (3 * (Q : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) := by
      have h1 : (M₂ : ℝ) ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) ≤ (2 * M) ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg M₂) hM2_le (by norm_num)
      have h2 : (2 * M) ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) ≤ 2 * M ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hM_pos.le]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 2).le) (by positivity)
      have h3 : M ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) / M = M ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hM_pos, Real.rpow_one]; field_simp [hM_pos.ne']
      have h4 : M ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) ≤ (X / (3 * (Q : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) := by
        rw [Real.rpow_neg hM_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) hM_ge_XQ (by norm_num))
      calc (M₂ : ℝ) ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) / M ≤ (2 * M ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ)) / M :=
            div_le_div_of_nonneg_right (h1.trans h2) hM_pos.le
        _ = 2 * (M ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) / M) := by ring
        _ = 2 * M ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) := by rw [h3]
        _ ≤ 2 * (X / (3 * (Q : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) := mul_le_mul_of_nonneg_left h4 (by norm_num)
    calc ∑ t ∈ 𝒯, ‖∑ m ∈ Finset.Icc M₁ M₂, b m * (m : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
        ≤ C₉ * ((M₂ : ℝ) + (𝒯.card : ℝ) * (M₂ : ℝ) ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) * (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) * (2 / M) :=
          hmv.trans (mul_le_mul_of_nonneg_left hl2 (by positivity))
      _ = 2 * C₉ * ((M₂ : ℝ) / M + (𝒯.card : ℝ) * ((M₂ : ℝ) ^ (1 - 1 / (10 : ℝ) ^ 10 : ℝ) / M) * (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) := by ring
      _ ≤ 2 * C₉ * (2 + (𝒯.card : ℝ) * (2 * (X / (3 * (Q : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ))) * (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) := by
          gcongr
          exact (div_le_iff₀ hM_pos).mpr hM2_le
      _ = 4 * C₉ * (1 + (𝒯.card : ℝ) * (X / (3 * (Q : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) * (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) := by ring
  calc ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2
      ≤ ∑ t ∈ 𝒯, ((R : ℝ) * V ^ 2 * ∑ r ∈ Finset.range R, ‖siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2) := Finset.sum_le_sum hcs
    _ = (R : ℝ) * V ^ 2 * ∑ r ∈ Finset.range R, ∑ t ∈ 𝒯, ‖siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (R : ℝ) * V ^ 2 * ∑ _r ∈ Finset.range R, (4 * C₉ * (1 + (𝒯.card : ℝ) * (X / (3 * (Q : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) *
          (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ))) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_r) (by positivity)
    _ = 4 * C₉ * ((R : ℝ) ^ 2) * V ^ 2 * (1 + (𝒯.card : ℝ) * (X / (3 * (Q : ℝ))) ^ (-(1 / (10 : ℝ) ^ 10 : ℝ)) *
          (T + 2) ^ (2 / (10 : ℝ) ^ 11 : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Unconditional Large-Last-Interval Regime `𝒯_L` (`large_last_interval_l2_bound_uncond`):**
Given uniform cofactor bound `‖siftedCofactorPoly‖ ≤ E_cof` on `𝒯_L`, uses `halasz_primes_uncond`
to bound `∑_{t ∈ 𝒯_L} ‖∑_{r < R} P_r(t) Q_{G, r}(t)‖^2` in terms of `|𝒯_L|` and `E_cof`. -/
theorem large_last_interval_l2_bound_uncond :
    ∃ c_V C_L : ℝ, 0 < c_V ∧ 0 < C_L ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (G : ℕ → Prop)
        (P Q Δ : ℕ) (X T E_cof : ℝ),
        4 ≤ P → P ≤ Q → 1 ≤ Δ → 0 ≤ T → 0 ≤ E_cof →
        ∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) →
          (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
          (∀ t ∈ 𝒯, ∀ r ∈ Finset.range (bucketCount P Q Δ), ‖siftedCofactorPoly χ G P Q X Δ r t‖ ≤ E_cof) →
          ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range (bucketCount P Q Δ),
              primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 ≤
            C_L * ((bucketCount P Q Δ : ℝ) ^ 2) * E_cof ^ 2 *
              (1 / (Real.log (P : ℝ)) ^ 2 +
                (𝒯.card : ℝ) * Real.exp (-c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
                  (Real.log (9 * (Q : ℝ) + T + 16)) ^ 2 / (Real.log (P : ℝ)) ^ 2) := by
  obtain ⟨c_V, C₁₁, hcV, hC₁₁, hhp⟩ := halasz_primes_uncond
  refine ⟨c_V, 200 * C₁₁, hcV, by positivity, fun {q} _ χ G P Q Δ X T E_cof hP hPQ hΔ hT hEc 𝒯 h𝒯_bd h𝒯_sep hcof => ?_⟩
  set R := bucketCount P Q Δ
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hcs : ∀ t ∈ 𝒯,
      ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 ≤
        (R : ℝ) * E_cof ^ 2 * ∑ r ∈ Finset.range R, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 := fun t ht => by
    have h1 : ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ≤
        ∑ r ∈ Finset.range R, E_cof * ‖primeBucketPoly χ P Q Δ r t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hcof t ht r hr) (norm_nonneg _))
    have h2 : (∑ r ∈ Finset.range R, E_cof * ‖primeBucketPoly χ P Q Δ r t‖) ^ 2 ≤
        (R : ℝ) * ∑ r ∈ Finset.range R, (E_cof * ‖primeBucketPoly χ P Q Δ r t‖) ^ 2 := by
      simpa [Finset.card_range] using sq_sum_le_card_mul_sum_sq (s := Finset.range R)
        (f := fun r => E_cof * ‖primeBucketPoly χ P Q Δ r t‖)
    refine ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2).trans_eq ?_
    simp_rw [mul_pow, ← Finset.mul_sum]; ring
  have hper_r : ∀ r ∈ Finset.range R,
      ∑ t ∈ 𝒯, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 ≤
        200 * C₁₁ * (1 / (Real.log (P : ℝ)) ^ 2 +
          (𝒯.card : ℝ) * Real.exp (-c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
            (Real.log (9 * (Q : ℝ) + T + 16)) ^ 2 / (Real.log (P : ℝ)) ^ 2) := fun r hr => by
    by_cases hemp : (primeBucket P Q Δ r).Nonempty
    · set L := bucketLeft P Δ r
      have hL_geP : (P : ℝ) ≤ L := by unfold L bucketLeft; exact le_mul_of_one_le_right hP_pos.le (Real.one_le_exp (by positivity))
      have hL_le3Q : L ≤ 3 * (Q : ℝ) := bucketLeft_le_three_mul (by omega) hPQ hΔ (Finset.mem_range.mp hr)
      have hL_pos : 0 < L := lt_of_lt_of_le hP_pos hL_geP
      set N₁ : ℕ := ⌈L⌉₊
      set N₂ : ℕ := ⌊Real.exp (1 / (Δ : ℝ)) * L⌋₊
      have hN1_geP : (P : ℝ) ≤ (N₁ : ℝ) := hL_geP.trans (Nat.le_ceil L)
      have hN1_ge2 : 2 ≤ N₁ := by exact_mod_cast (show (2 : ℝ) ≤ (N₁ : ℝ) by linarith [show (4 : ℝ) ≤ (P : ℝ) by exact_mod_cast hP])
      have hN1_le_N2 : N₁ ≤ N₂ := by
        obtain ⟨p, hp⟩ := hemp; have hI := Finset.mem_Icc.mp (primeBucket_subset_Icc (by omega) hp); exact hI.1.trans hI.2
      have hN2_le : (N₂ : ℝ) ≤ 3 * L := by
        have h1 := Nat.floor_le (show 0 ≤ Real.exp (1 / (Δ : ℝ)) * L by positivity)
        have h2 : Real.exp (1 / (Δ : ℝ)) ≤ 3 :=
          (Real.exp_le_exp.mpr (div_le_one_of_le₀ (by exact_mod_cast hΔ) (by positivity))).trans (by linarith [Real.exp_one_lt_d9])
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hL_pos.le)
      have hN2_le9Q : (N₂ : ℝ) ≤ 9 * (Q : ℝ) := hN2_le.trans (by linarith)
      let a : ℕ → ℂ := fun p => (ArithmeticFunction.moebius p : ℂ) * χ p / (p : ℂ)
      have hhp_r := hhp N₁ N₂ hN1_ge2 hN1_le_N2 (primeBucket P Q Δ r)
        (fun p hp => (Finset.mem_filter.mp hp).2.1) (primeBucket_subset_Icc (by omega)) a T hT 𝒯 h𝒯_bd h𝒯_sep
      have hl2 : ∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2 ≤ 20 / (L * Real.log (P : ℝ)) := by
        have hpt : ∀ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2 ≤ (1 : ℝ) / (p : ℝ) ^ 2 := fun p _ => by
          dsimp only [a]; rw [norm_div, norm_mul, Complex.norm_natCast, div_pow]
          have h1 : ‖(ArithmeticFunction.moebius p : ℂ)‖ * ‖χ p‖ ≤ 1 :=
            (mul_le_mul (norm_moebius_le_one_qpl p) (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans (by norm_num)
          exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (by positivity) h1 2).trans (by norm_num)) (sq_nonneg _)
        have hsub : primeBucket P Q Δ r ⊆ (Finset.Icc N₁ N₂).filter Nat.Prime := fun p hp =>
          Finset.mem_filter.mpr ⟨primeBucket_subset_Icc (by omega) hp, (Finset.mem_filter.mp hp).2.1⟩
        have hcheb := prime_inv_sq_sum_le hN1_ge2 hN1_le_N2
        have hlog4 : Real.log 4 + 4 ≤ 6 := by
          have : Real.log 4 ≤ 2 := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hN1_geL : L ≤ (N₁ : ℝ) := Nat.le_ceil L
        have hlogN1_geP : Real.log (P : ℝ) ≤ Real.log (N₁ : ℝ) := Real.log_le_log hP_pos hN1_geP
        calc ∑ p ∈ primeBucket P Q Δ r, ‖a p‖ ^ 2
            ≤ ∑ p ∈ (Finset.Icc N₁ N₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 :=
              (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          _ ≤ (Real.log 4 + 4) * (N₂ : ℝ) / ((N₁ : ℝ) ^ 2 * Real.log (N₁ : ℝ)) := hcheb
          _ ≤ 6 * (3 * L) / (L ^ 2 * Real.log (P : ℝ)) :=
              div_le_div₀ (by positivity) (mul_le_mul hlog4 hN2_le (Nat.cast_nonneg _) (by norm_num))
                (by positivity) (mul_le_mul (pow_le_pow_left₀ hL_pos.le hN1_geL 2) hlogN1_geP hlogP_pos.le (sq_nonneg _))
          _ = 18 / (L * Real.log (P : ℝ)) := by field_simp [hL_pos.ne', hlogP_pos.ne']; ring
          _ ≤ 20 / (L * Real.log (P : ℝ)) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hlogN1_geP : Real.log (P : ℝ) ≤ Real.log (N₁ : ℝ) := Real.log_le_log hP_pos hN1_geP
      have hlogN2_geP : Real.log (P : ℝ) ≤ Real.log (N₂ : ℝ) :=
        Real.log_le_log hP_pos (hN1_geP.trans (by exact_mod_cast hN1_le_N2))
      have hlogT_le : Real.log ((N₂ : ℝ) + T + 16) ≤ Real.log (9 * (Q : ℝ) + T + 16) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlogT_pos : 0 < Real.log ((N₂ : ℝ) + T + 16) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N₂])
      have hexp_le : Real.exp (-c_V * Real.log (N₂ : ℝ) / (Real.log ((N₂ : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) ≤
          Real.exp (-c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos_div : c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ) ≤
            c_V * Real.log (N₂ : ℝ) / (Real.log ((N₂ : ℝ) + T + 16)) ^ (3 / 4 : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogN2_geP hcV.le)
            (Real.rpow_pos_of_pos hlogT_pos _) (Real.rpow_le_rpow hlogT_pos.le hlogT_le (by norm_num))
        linarith [show -c_V * Real.log (N₂ : ℝ) / (Real.log ((N₂ : ℝ) + T + 16)) ^ (3 / 4 : ℝ) =
            -(c_V * Real.log (N₂ : ℝ) / (Real.log ((N₂ : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) by ring,
          show -c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ) =
            -(c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) by ring]
      have hlog_sq_le : (Real.log ((N₂ : ℝ) + T + 16)) ^ 2 ≤ (Real.log (9 * (Q : ℝ) + T + 16)) ^ 2 :=
        pow_le_pow_left₀ hlogT_pos.le hlogT_le 2
      have hprod_bd : ((N₂ : ℝ) / Real.log (N₁ : ℝ) +
            (𝒯.card : ℝ) * (N₂ : ℝ) *
              Real.exp (-c_V * Real.log (N₂ : ℝ) / (Real.log ((N₂ : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
              (Real.log ((N₂ : ℝ) + T + 16)) ^ 2 / Real.log (N₁ : ℝ)) *
            (20 / (L * Real.log (P : ℝ))) ≤
          60 * (1 / (Real.log (P : ℝ)) ^ 2 +
            (𝒯.card : ℝ) * Real.exp (-c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
              (Real.log (9 * (Q : ℝ) + T + 16)) ^ 2 / (Real.log (P : ℝ)) ^ 2) := by
        have hN2L : (N₂ : ℝ) / L ≤ 3 := (div_le_iff₀ hL_pos).mpr hN2_le
        have hinv_log : 1 / Real.log (N₁ : ℝ) ≤ 1 / Real.log (P : ℝ) := one_div_le_one_div_of_le hlogP_pos hlogN1_geP
        have ht1 : ((N₂ : ℝ) / Real.log (N₁ : ℝ)) * (20 / (L * Real.log (P : ℝ))) ≤ 60 * (1 / (Real.log (P : ℝ)) ^ 2) := by
          have hr : ((N₂ : ℝ) / Real.log (N₁ : ℝ)) * (20 / (L * Real.log (P : ℝ))) =
              20 * ((N₂ : ℝ) / L) * (1 / Real.log (N₁ : ℝ)) * (1 / Real.log (P : ℝ)) := by ring
          rw [hr]
          calc _ ≤ 20 * 3 * (1 / Real.log (P : ℝ)) * (1 / Real.log (P : ℝ)) := by gcongr
            _ = 60 * (1 / (Real.log (P : ℝ)) ^ 2) := by ring
        have ht2 : ((𝒯.card : ℝ) * (N₂ : ℝ) *
              Real.exp (-c_V * Real.log (N₂ : ℝ) / (Real.log ((N₂ : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
              (Real.log ((N₂ : ℝ) + T + 16)) ^ 2 / Real.log (N₁ : ℝ)) * (20 / (L * Real.log (P : ℝ))) ≤
            60 * ((𝒯.card : ℝ) * Real.exp (-c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
              (Real.log (9 * (Q : ℝ) + T + 16)) ^ 2 / (Real.log (P : ℝ)) ^ 2) := by
          have hr : ((𝒯.card : ℝ) * (N₂ : ℝ) *
                Real.exp (-c_V * Real.log (N₂ : ℝ) / (Real.log ((N₂ : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
                (Real.log ((N₂ : ℝ) + T + 16)) ^ 2 / Real.log (N₁ : ℝ)) * (20 / (L * Real.log (P : ℝ))) =
              20 * ((N₂ : ℝ) / L) * (𝒯.card : ℝ) *
                Real.exp (-c_V * Real.log (N₂ : ℝ) / (Real.log ((N₂ : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
                (Real.log ((N₂ : ℝ) + T + 16)) ^ 2 * (1 / Real.log (N₁ : ℝ)) * (1 / Real.log (P : ℝ)) := by ring
          rw [hr]
          calc _ ≤ 20 * 3 * (𝒯.card : ℝ) *
                Real.exp (-c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
                (Real.log (9 * (Q : ℝ) + T + 16)) ^ 2 * (1 / Real.log (P : ℝ)) * (1 / Real.log (P : ℝ)) := by gcongr
            _ = _ := by ring
        linarith [show ((N₂ : ℝ) / Real.log (N₁ : ℝ) +
              (𝒯.card : ℝ) * (N₂ : ℝ) *
                Real.exp (-c_V * Real.log (N₂ : ℝ) / (Real.log ((N₂ : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
                (Real.log ((N₂ : ℝ) + T + 16)) ^ 2 / Real.log (N₁ : ℝ)) * (20 / (L * Real.log (P : ℝ))) =
            ((N₂ : ℝ) / Real.log (N₁ : ℝ)) * (20 / (L * Real.log (P : ℝ))) +
              ((𝒯.card : ℝ) * (N₂ : ℝ) *
                Real.exp (-c_V * Real.log (N₂ : ℝ) / (Real.log ((N₂ : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
                (Real.log ((N₂ : ℝ) + T + 16)) ^ 2 / Real.log (N₁ : ℝ)) * (20 / (L * Real.log (P : ℝ))) by ring]
      have h1 : ∑ t ∈ 𝒯, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 ≤
          C₁₁ * (60 * (1 / (Real.log (P : ℝ)) ^ 2 +
            (𝒯.card : ℝ) * Real.exp (-c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
              (Real.log (9 * (Q : ℝ) + T + 16)) ^ 2 / (Real.log (P : ℝ)) ^ 2)) := by
        refine (hhp_r.trans (mul_le_mul_of_nonneg_left hl2 (by positivity))).trans ?_
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_bd hC₁₁.le
      have hnn : 0 ≤ C₁₁ * (1 / (Real.log (P : ℝ)) ^ 2 +
          (𝒯.card : ℝ) * Real.exp (-c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
            (Real.log (9 * (Q : ℝ) + T + 16)) ^ 2 / (Real.log (P : ℝ)) ^ 2) := by positivity
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hz : ∀ t ∈ 𝒯, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 = 0 := fun t _ => by unfold primeBucketPoly; rw [hemp]; simp
      rw [Finset.sum_eq_zero hz]; positivity
  calc ∑ t ∈ 𝒯, ‖∑ r ∈ Finset.range R, primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2
      ≤ ∑ t ∈ 𝒯, ((R : ℝ) * E_cof ^ 2 * ∑ r ∈ Finset.range R, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2) := Finset.sum_le_sum hcs
    _ = (R : ℝ) * E_cof ^ 2 * ∑ r ∈ Finset.range R, ∑ t ∈ 𝒯, ‖primeBucketPoly χ P Q Δ r t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (R : ℝ) * E_cof ^ 2 * ∑ _r ∈ Finset.range R, (200 * C₁₁ * (1 / (Real.log (P : ℝ)) ^ 2 +
          (𝒯.card : ℝ) * Real.exp (-c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
            (Real.log (9 * (Q : ℝ) + T + 16)) ^ 2 / (Real.log (P : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_r) (by positivity)
    _ = 200 * C₁₁ * ((R : ℝ) ^ 2) * E_cof ^ 2 * (1 / (Real.log (P : ℝ)) ^ 2 +
          (𝒯.card : ℝ) * Real.exp (-c_V * Real.log (P : ℝ) / (Real.log (9 * (Q : ℝ) + T + 16)) ^ (3 / 4 : ℝ)) *
            (Real.log (9 * (Q : ℝ) + T + 16)) ^ 2 / (Real.log (P : ℝ)) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Concrete non-vacuity witness for `QuantProp1Last`. -/
example :
    (if ∀ j ∈ (∅ : Finset ℕ), ∃ p ∈ ({2} : Finset ℕ), p ∣ 1 then (1 : ℂ) else 0) =
      ∑ F ∈ (∅ : Finset ℕ).powerset, ((-1 : ℂ) ^ F.card) *
        (if ∀ p ∈ F.biUnion (fun _ => ({2} : Finset ℕ)), ¬ p ∣ 1 then (1 : ℂ) else 0) :=
  by convert inclusion_exclusion_prime_sets ∅ (fun _ => {2}) 1

end BallotBessel.ShortExpSum
