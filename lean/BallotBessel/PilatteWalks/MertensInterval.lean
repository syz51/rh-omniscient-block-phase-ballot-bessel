/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import FormalMath.Zeta23.FromPNTPlus.Mertens
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp Mertens' Second Estimate on Intervals

Pure-Mathlib (`Bucket B = 0`) proof of the quantitative Mertens second estimate on intervals
`(a, b]` with `O(1 / log a)` error, derived via discrete Abel summation from
`Mertens.sum_mangoldt_div_eq_log` (`∑_{d ≤ x} Λ(d)/d = log x + O(1)`).

Main results:
- `mertens_second_Ioc`: for `4 ≤ A ≤ B`,
  `|∑_{p ∈ Ioc A B, p prime} 1/p - (log(log B) - log(log A))| ≤ 25 / log A`.
- `mertens_second_interval`: for `exp 2 ≤ a ≤ b`,
  `|∑_{p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, p prime} 1/p - (log(log b) - log(log a))| ≤ 30 / log a`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Finset Real ArithmeticFunction

namespace BallotBessel.PilatteWalks

/-- Discrete Abel summation identity on `Ioc A B`. -/
lemma abel_summation_Ioc (S f : ℕ → ℝ) {A B : ℕ} (hAB : A < B) :
    ∑ n ∈ Ioc A B, (S n - S (n - 1)) * f n =
      S B * f B - S A * f (A + 1) +
        ∑ n ∈ Ico (A + 1) B, S n * (f n - f (n + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    have h1 : Ioc A (A + 1) = {A + 1} := by ext x; simp only [mem_Ioc, mem_singleton]; omega
    have h2 : Ico (A + 1) (A + 1) = ∅ := by simp
    rw [h1, h2, sum_singleton, sum_empty]; simp only [Nat.add_sub_cancel]; ring
  | succ k hk ih =>
    have h1 : Ioc A (k + 1) = insert (k + 1) (Ioc A k) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have h2 : k + 1 ∉ Ioc A k := by simp
    have h3 : Ico (A + 1) (k + 1) = insert k (Ico (A + 1) k) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have h4 : k ∉ Ico (A + 1) k := by simp
    rw [h1, sum_insert h2, ih, h3, sum_insert h4]
    simp only [Nat.add_sub_cancel]; ring

/-- Telescoping sum `∑_{m ∈ Ioc k M} (f (m - 1) - f m) = f k - f M`. -/
lemma sum_Ioc_sub_telescope (f : ℕ → ℝ) {k M : ℕ} (hkM : k ≤ M) :
    ∑ m ∈ Ioc k M, (f (m - 1) - f m) = f k - f M := by
  induction M, hkM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : Ioc k (m + 1) = insert (m + 1) (Ioc k m) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have h2 : m + 1 ∉ Ioc k m := by simp
    rw [h1, sum_insert h2, ih]; simp only [Nat.add_sub_cancel]; ring

/-- Telescoping sum `∑_{m ∈ Ico a b} (f m - f (m + 1)) = f a - f b`. -/
lemma sum_Ico_sub_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Ico a b, (f m - f (m + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : Ico a (m + 1) = insert m (Ico a m) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have h2 : m ∉ Ico a m := by simp
    rw [h1, sum_insert h2, ih]; ring

/-- Reciprocal square tail `∑_{m ∈ Ioc k M} 1/m^2 ≤ 1/k` for `1 ≤ k`. -/
lemma sum_inv_sq_Ioc_le {k M : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Ioc k M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (k : ℝ) := by
  by_cases hM : M ≤ k
  · have : Ioc k M = ∅ := by ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
    rw [this, sum_empty]; positivity
  push Not at hM
  calc ∑ m ∈ Ioc k M, (1 : ℝ) / (m : ℝ) ^ 2
      ≤ ∑ m ∈ Ioc k M, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        refine sum_le_sum fun m hm => ?_
        have hm1 : 1 < m := by simp only [mem_Ioc] at hm; omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
          have : 0 < m - 1 := by omega
          positivity
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne', hcast]
        have hnum : (m : ℝ) - ((m : ℝ) - 1) = 1 := by ring
        rw [one_mul, mul_one, hnum]
        exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    _ = 1 / (k : ℝ) - 1 / (M : ℝ) :=
        sum_Ioc_sub_telescope (fun m => (1 : ℝ) / (m : ℝ)) hM.le
    _ ≤ 1 / (k : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
        linarith

/-- Elementary inequality `Real.log x ≤ 2 * Real.sqrt x` for all `x > 0`. -/
lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.sq_sqrt hx.le, Real.log_pow]; norm_num
  linarith

/-- Geometric sum bound `∑_{k ∈ Icc k₀ K} (1 / p)^k ≤ 2 / p^k₀` for `p ≥ 2`. -/
lemma geom_inv_prime_tail_le {p : ℕ} (hp : 2 ≤ p) (k₀ K : ℕ) :
    ∑ k ∈ Icc k₀ K, ((1 : ℝ) / (p : ℝ)) ^ k ≤ 2 / (p : ℝ) ^ k₀ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hr_lt : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp_pos (by positivity)]; linarith
  by_cases hK : K < k₀
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  push Not at hK
  have hsum : ∑ k ∈ Icc k₀ K, ((1 : ℝ) / (p : ℝ)) ^ k =
      ((1 : ℝ) / (p : ℝ)) ^ k₀ * ∑ j ∈ range (K - k₀ + 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
    rw [mul_sum]
    refine Finset.sum_bij (fun k _ => k - k₀) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [mem_Icc] at hk₁ hk₂; omega
    · intro j hj; simp only [mem_range] at hj
      exact ⟨j + k₀, by simp only [mem_Icc]; omega, by omega⟩
    · intro k hk; simp only [mem_Icc] at hk
      rw [← pow_add, show k₀ + (k - k₀) = k by omega]
  rw [hsum]
  have hgeom : ∑ j ∈ range (K - k₀ + 1), ((1 : ℝ) / (p : ℝ)) ^ j ≤ 2 := by
    have hne : (1 : ℝ) / (p : ℝ) ≠ 1 := by linarith
    rw [geom_sum_eq hne]
    have h1 : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (K - k₀ + 1) := by positivity
    rw [show (((1 : ℝ) / (p : ℝ)) ^ (K - k₀ + 1) - 1) / (1 / (p : ℝ) - 1) =
        (1 - ((1 : ℝ) / (p : ℝ)) ^ (K - k₀ + 1)) / (1 - 1 / (p : ℝ)) by
          rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ) (1 / (p : ℝ)), neg_div_neg_eq]]
    rw [div_le_iff₀ (by linarith)]; linarith
  calc ((1 : ℝ) / (p : ℝ)) ^ k₀ * ∑ j ∈ range (K - k₀ + 1), ((1 : ℝ) / (p : ℝ)) ^ j
      ≤ ((1 : ℝ) / (p : ℝ)) ^ k₀ * 2 := by gcongr
    _ = 2 / (p : ℝ) ^ k₀ := by rw [one_div, inv_pow]; ring

private lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : (p ^ k).minFac = p := by
  have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd _
  have hmf_p : (p ^ k).minFac.Prime := Nat.minFac_prime (by
    have h1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega); omega)
  exact (Nat.prime_dvd_prime_iff_eq hmf_p hp).mp (hmf_p.dvd_of_dvd_pow hdvd)

/-- Prime-power (`k ≥ 2`) contribution to `∑_{n ∈ Ioc A B} Λ(n) / (n log n)` is `≤ 6 / √A`. -/
lemma vonMangoldt_primePower_tail_le {A B : ℕ} (hA : 4 ≤ A) :
    ∑ n ∈ (Ioc A B).filter (fun n => ¬ n.Prime),
      (Λ n / (n : ℝ)) / Real.log (n : ℝ) ≤ 6 / Real.sqrt (A : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  have hsqrtA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_pos
  set S := (Ioc A B).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hS_eq : ∑ n ∈ (Ioc A B).filter (fun n => ¬ n.Prime),
      (Λ n / (n : ℝ)) / Real.log (n : ℝ) =
      ∑ n ∈ S, (Λ n / (n : ℝ)) / Real.log (n : ℝ) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro n hn; simp only [S, mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    · intro n hn hnot
      simp only [mem_filter] at hn
      simp only [S, mem_filter, not_and] at hnot
      rw [vonMangoldt_eq_zero_iff.mpr (hnot hn.1 hn.2)]; simp
  rw [hS_eq]
  have hle_inv : ∑ n ∈ S, (Λ n / (n : ℝ)) / Real.log (n : ℝ) ≤ ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := by
    refine sum_le_sum fun n hn => ?_
    simp only [S, mem_filter, mem_Ioc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hΛ_le : Λ n ≤ Real.log (n : ℝ) := vonMangoldt_le_log
    rw [div_div, div_le_div_iff₀ (mul_pos hn_pos hlog_pos) hn_pos]
    nlinarith
  set M := Nat.sqrt A
  have hM_ge2 : 2 ≤ M := Nat.le_sqrt.mpr (by omega)
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (A : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hsq : M * M ≤ A := Nat.sqrt_le A
    have hsqR : (M : ℝ) * (M : ℝ) ≤ (A : ℝ) := by exact_mod_cast hsq
    nlinarith
  have hsqrt_lt : Real.sqrt (A : ℝ) < (M : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hlt := Nat.lt_succ_sqrt A
    have hltR : (A : ℝ) < ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hltR; nlinarith
  set S_small := S.filter (fun n => n.minFac ≤ M)
  set S_large := S.filter (fun n => M < n.minFac)
  have hsplit : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) =
      (∑ n ∈ S_small, (1 : ℝ) / (n : ℝ)) + ∑ n ∈ S_large, (1 : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n.minFac ≤ M)]
    congr 1; apply sum_congr _ (fun _ _ => rfl); ext n; simp [S_large]
  have hS_pow : ∀ n ∈ S, ∃ k ≥ 2, n = n.minFac ^ k ∧ n.minFac.Prime := by
    intro n hn
    simp only [S, mem_filter, mem_Ioc] at hn
    obtain ⟨p, k, hp, hk, rfl⟩ := hn.2.2
    have hp_nat : p.Prime := hp.nat_prime
    have hmf : (p ^ k).minFac = p := minFac_prime_pow hp_nat hk
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hn; exact hn.2.1 hp_nat
    exact ⟨k, hk2, by rw [hmf], by rw [hmf]; exact hp_nat⟩
  have hfiber_sum_pow : ∀ (F : Finset ℕ) (p : ℕ), 2 ≤ p →
      (∀ n ∈ F, n ∈ S ∧ n.minFac = p) →
      ∑ n ∈ F, (1 : ℝ) / (n : ℝ) =
        ∑ k ∈ F.image (fun n => Nat.log p n), ((1 : ℝ) / (p : ℝ)) ^ k := by
    intro F p hp hF
    rw [Finset.sum_image]
    · refine sum_congr rfl fun n hn => ?_
      obtain ⟨k, _, hneq, _⟩ := hS_pow n (hF n hn).1
      rw [(hF n hn).2] at hneq
      rw [hneq, Nat.log_pow (by omega : 1 < p)]
      simp [one_div, inv_pow]
    · intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      obtain ⟨k₁, _, h1, _⟩ := hS_pow n₁ (hF n₁ hn₁).1
      obtain ⟨k₂, _, h2, _⟩ := hS_pow n₂ (hF n₂ hn₂).1
      rw [(hF n₁ hn₁).2] at h1; rw [(hF n₂ hn₂).2] at h2
      rw [h1, h2, Nat.log_pow (by omega : 1 < p), Nat.log_pow (by omega : 1 < p)] at heq
      rw [h1, h2, heq]
  have hsmall_le : ∑ n ∈ S_small, (1 : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt (A : ℝ) := by
    have hfiber : ∑ n ∈ S_small, (1 : ℝ) / (n : ℝ) =
        ∑ p ∈ Icc 2 M, ∑ n ∈ S_small.filter (fun n => n.minFac = p), (1 : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac)]
      intro n hn
      simp only [S_small, mem_filter] at hn
      obtain ⟨_, _, _, hpr⟩ := hS_pow n hn.1
      exact mem_Icc.mpr ⟨hpr.two_le, hn.2⟩
    rw [hfiber]
    calc ∑ p ∈ Icc 2 M, ∑ n ∈ S_small.filter (fun n => n.minFac = p), (1 : ℝ) / (n : ℝ)
        ≤ ∑ _p ∈ Icc 2 M, (2 : ℝ) / (A : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          simp only [mem_Icc] at hp
          by_cases hne : (S_small.filter (fun n => n.minFac = p)).Nonempty
          · set F := S_small.filter (fun n => n.minFac = p)
            set n₀ := F.min' hne
            have hn₀_mem : n₀ ∈ F := Finset.min'_mem F hne
            have hn₀_S : n₀ ∈ S := (mem_filter.mp (mem_filter.mp hn₀_mem).1).1
            have hn₀_mf : n₀.minFac = p := (mem_filter.mp hn₀_mem).2
            obtain ⟨k₀, _, hn₀_eq, _⟩ := hS_pow n₀ hn₀_S
            rw [hn₀_mf] at hn₀_eq
            have hn₀_gtA : A < p ^ k₀ := by
              rw [← hn₀_eq]; exact (mem_Ioc.mp (mem_filter.mp hn₀_S).1).1
            have hF : ∀ n ∈ F, n ∈ S ∧ n.minFac = p := fun n hn =>
              ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
            rw [hfiber_sum_pow F p hp.1 hF]
            have hsub : F.image (fun n => Nat.log p n) ⊆ Icc k₀ B := by
              intro k hk
              obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
              obtain ⟨k', _, hneq, _⟩ := hS_pow n (hF n hn).1
              rw [(hF n hn).2] at hneq
              rw [hneq, Nat.log_pow (by omega : 1 < p)]
              refine mem_Icc.mpr ⟨?_, ?_⟩
              · have hle : p ^ k₀ ≤ p ^ k' := by
                  rw [← hn₀_eq, ← hneq]; exact Finset.min'_le F n hn
                exact (Nat.pow_le_pow_iff_right (by omega : 1 < p)).mp hle
              · have hleB : p ^ k' ≤ B := by
                  rw [← hneq]; exact (mem_Ioc.mp (mem_filter.mp (hF n hn).1).1).2
                have hlt : k' < 2 ^ k' := Nat.lt_two_pow_self
                have h2p : 2 ^ k' ≤ p ^ k' := Nat.pow_le_pow_left hp.1 k'
                omega
            calc ∑ k ∈ F.image (fun n => Nat.log p n), ((1 : ℝ) / (p : ℝ)) ^ k
                ≤ ∑ k ∈ Icc k₀ B, ((1 : ℝ) / (p : ℝ)) ^ k :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
              _ ≤ 2 / (p : ℝ) ^ k₀ := geom_inv_prime_tail_le hp.1 k₀ B
              _ ≤ 2 / (A : ℝ) := by
                  refine div_le_div_of_nonneg_left (by norm_num) hA_pos ?_
                  exact_mod_cast hn₀_gtA.le
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; positivity
      _ = ((Icc 2 M).card : ℝ) * (2 / (A : ℝ)) := by simp
      _ ≤ (M : ℝ) * (2 / (A : ℝ)) := by
          have : (Icc 2 M).card ≤ M := by rw [Nat.card_Icc]; omega
          gcongr
      _ ≤ Real.sqrt (A : ℝ) * (2 / (A : ℝ)) := by gcongr
      _ = 2 / Real.sqrt (A : ℝ) := by
          rw [mul_div_assoc', div_eq_div_iff hA_pos.ne' hsqrtA_pos.ne']
          have hsq := Real.mul_self_sqrt hA_pos.le
          nlinarith
  have hlarge_le : ∑ n ∈ S_large, (1 : ℝ) / (n : ℝ) ≤ 4 / Real.sqrt (A : ℝ) := by
    have hfiber : ∑ n ∈ S_large, (1 : ℝ) / (n : ℝ) =
        ∑ p ∈ Ioc M B, ∑ n ∈ S_large.filter (fun n => n.minFac = p), (1 : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac)]
      intro n hn
      simp only [S_large, mem_filter] at hn
      have hnB : n ≤ B := (mem_Ioc.mp (mem_filter.mp hn.1).1).2
      have hmf_le : n.minFac ≤ n := Nat.minFac_le (by
        have := (mem_Ioc.mp (mem_filter.mp hn.1).1).1; omega)
      exact mem_Ioc.mpr ⟨hn.2, le_trans hmf_le hnB⟩
    rw [hfiber]
    calc ∑ p ∈ Ioc M B, ∑ n ∈ S_large.filter (fun n => n.minFac = p), (1 : ℝ) / (n : ℝ)
        ≤ ∑ p ∈ Ioc M B, 2 / (p : ℝ) ^ 2 := by
          refine sum_le_sum fun p hp => ?_
          simp only [mem_Ioc] at hp
          have hp2 : 2 ≤ p := by omega
          set F := S_large.filter (fun n => n.minFac = p)
          have hF : ∀ n ∈ F, n ∈ S ∧ n.minFac = p := fun n hn =>
            ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
          rw [hfiber_sum_pow F p hp2 hF]
          have hsub : F.image (fun n => Nat.log p n) ⊆ Icc 2 B := by
            intro k hk
            obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
            obtain ⟨k', hk'2, hneq, _⟩ := hS_pow n (hF n hn).1
            rw [(hF n hn).2] at hneq
            rw [hneq, Nat.log_pow (by omega : 1 < p)]
            refine mem_Icc.mpr ⟨hk'2, ?_⟩
            have hleB : p ^ k' ≤ B := by
              rw [← hneq]; exact (mem_Ioc.mp (mem_filter.mp (hF n hn).1).1).2
            have hlt : k' < 2 ^ k' := Nat.lt_two_pow_self
            have h2p : 2 ^ k' ≤ p ^ k' := Nat.pow_le_pow_left hp2 k'
            omega
          calc ∑ k ∈ F.image (fun n => Nat.log p n), ((1 : ℝ) / (p : ℝ)) ^ k
              ≤ ∑ k ∈ Icc 2 B, ((1 : ℝ) / (p : ℝ)) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ ≤ 2 / (p : ℝ) ^ 2 := geom_inv_prime_tail_le hp2 2 B
      _ = 2 * ∑ p ∈ Ioc M B, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (1 / (M : ℝ)) := by gcongr; exact sum_inv_sq_Ioc_le (by omega)
      _ ≤ 4 / Real.sqrt (A : ℝ) := by
          have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
          have h2M : Real.sqrt (A : ℝ) ≤ 2 * (M : ℝ) := by
            have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
            linarith
          rw [show 2 * (1 / (M : ℝ)) = 2 / (M : ℝ) by ring]
          rw [div_le_div_iff₀ hM_pos hsqrtA_pos]; linarith
  have h6 : 2 / Real.sqrt (A : ℝ) + 4 / Real.sqrt (A : ℝ) = 6 / Real.sqrt (A : ℝ) := by ring
  linarith

/-- Sharp Mertens' second estimate on integer intervals `Ioc A B` (`4 ≤ A ≤ B`):
`|∑_{p ∈ Ioc A B, p prime} 1/p - (log(log B) - log(log A))| ≤ 25 / log A`. -/
theorem mertens_second_Ioc {A B : ℕ} (hA : 4 ≤ A) (hAB : A ≤ B) :
    |(∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤
      25 / Real.log (A : ℝ) := by
  have hlogA_gt1 : 1 < Real.log (A : ℝ) := by
    have hA4 : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have h1 : Real.exp 1 < (A : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · simp; positivity
  let S : ℕ → ℝ := fun n => ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)
  let E : ℕ → ℝ := fun n => S n - Real.log (n : ℝ)
  have hE_bd : ∀ n : ℕ, 1 ≤ n → |E n| ≤ 6 := by
    intro n hn
    have h1 := Mertens.sum_mangoldt_div_eq_log (x := (n : ℝ)) (by exact_mod_cast hn)
    rw [Nat.floor_natCast] at h1
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h4
    exact le_trans h1 (by linarith)
  have hS_diff : ∀ n ∈ Ioc A B, S n - S (n - 1) = Λ n / (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := by simp only [mem_Ioc] at hn; omega
    have hIoc : Ioc 0 n = insert n (Ioc 0 (n - 1)) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hnot : n ∉ Ioc 0 (n - 1) := by simp only [mem_Ioc]; omega
    simp only [S, hIoc, sum_insert hnot]; ring
  have hsplit_Λ : ∑ n ∈ Ioc A B, (Λ n / (n : ℝ)) / Real.log (n : ℝ) =
      (∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        ∑ n ∈ (Ioc A B).filter (fun n => ¬ n.Prime), (Λ n / (n : ℝ)) / Real.log (n : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Ioc A B) Nat.Prime]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    simp only [mem_filter] at hp
    rw [vonMangoldt_apply_prime hp.2]
    have hlp : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hp.2.one_lt)).ne'
    field_simp
  have habel : ∑ n ∈ Ioc A B, (Λ n / (n : ℝ)) / Real.log (n : ℝ) =
      S B / Real.log (B : ℝ) - S A / Real.log ((A + 1 : ℕ) : ℝ) +
        ∑ n ∈ Ico (A + 1) B, S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    have h1 := abel_summation_Ioc S (fun n => 1 / Real.log (n : ℝ)) hlt
    have hlhs : ∑ n ∈ Ioc A B, (S n - S (n - 1)) * (1 / Real.log (n : ℝ)) =
        ∑ n ∈ Ioc A B, (Λ n / (n : ℝ)) / Real.log (n : ℝ) := by
      refine sum_congr rfl fun n hn => by rw [hS_diff n hn, mul_one_div]
    rw [hlhs] at h1
    simpa only [mul_one_div] using h1
  have hmain_err : ∑ n ∈ Ioc A B, (Λ n / (n : ℝ)) / Real.log (n : ℝ) =
      (∑ n ∈ Ico A B, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
          Real.log ((n + 1 : ℕ) : ℝ)) +
        (E B / Real.log (B : ℝ) - E A / Real.log ((A + 1 : ℕ) : ℝ) +
          ∑ n ∈ Ico (A + 1) B, E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
    rw [habel]
    have hS_eq : ∀ n, S n = Real.log (n : ℝ) + E n := fun n => by simp [E]
    have hlog_part :
        Real.log (B : ℝ) / Real.log (B : ℝ) - Real.log (A : ℝ) / Real.log ((A + 1 : ℕ) : ℝ) +
          ∑ n ∈ Ico (A + 1) B,
            Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        ∑ n ∈ Ico A B,
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) := by
      have hIco : Ico A B = insert A (Ico (A + 1) B) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      have hnotA : A ∉ Ico (A + 1) B := by simp
      rw [hIco, sum_insert hnotA]
      have hlogB_ne : Real.log (B : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < B))).ne'
      have hlogA1_ne : Real.log ((A + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < A + 1))).ne'
      rw [div_self hlogB_ne]
      have hfirst : (1 : ℝ) - Real.log (A : ℝ) / Real.log ((A + 1 : ℕ) : ℝ) =
          (Real.log ((A + 1 : ℕ) : ℝ) - Real.log (A : ℝ)) / Real.log ((A + 1 : ℕ) : ℝ) := by
        field_simp
      rw [hfirst]; congr 1
      refine sum_congr rfl fun n hn => ?_
      have hn1 : 1 < n := by simp only [mem_Ico] at hn; omega
      have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn1)).ne'
      have hln1 : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
      field_simp
    have hsum_add :
        ∑ n ∈ Ico (A + 1) B, S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Ico (A + 1) B,
          Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
        ∑ n ∈ Ico (A + 1) B, E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => by rw [hS_eq n]; ring
    rw [hS_eq B, hS_eq A, hsum_add, add_div, add_div]
    linarith [hlog_part]
  have hE_term_bd : |E B / Real.log (B : ℝ) - E A / Real.log ((A + 1 : ℕ) : ℝ) +
      ∑ n ∈ Ico (A + 1) B, E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
      12 / Real.log (A : ℝ) := by
    have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    have hlogA1_pos : 0 < Real.log ((A + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < A + 1))
    have hlogA_le_A1 : Real.log (A : ℝ) ≤ Real.log ((A + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : A ≤ A + 1))
    have hsum_bd : |∑ n ∈ Ico (A + 1) B,
        E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
        6 * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) := by
      calc |∑ n ∈ Ico (A + 1) B,
            E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))|
          ≤ ∑ n ∈ Ico (A + 1) B,
              |E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Ico (A + 1) B,
              6 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            refine sum_le_sum fun n hn => ?_
            have hn1 : 1 < n := by simp only [mem_Ico] at hn; omega
            have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
            have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ n + 1))
            have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
              have := one_div_le_one_div_of_le hln_pos hln_le; linarith
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            gcongr; exact hE_bd n (by omega)
        _ = 6 * ∑ n ∈ Ico (A + 1) B,
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by rw [← mul_sum]
        _ = 6 * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) := by
            rw [sum_Ico_sub_telescope (fun n => 1 / Real.log (n : ℝ)) (by omega)]
    have h1 : |E B / Real.log (B : ℝ)| ≤ 6 / Real.log (B : ℝ) := by
      rw [abs_div, abs_of_pos hlogB_pos]; gcongr; exact hE_bd B (by omega)
    have h2 : |E A / Real.log ((A + 1 : ℕ) : ℝ)| ≤ 6 / Real.log ((A + 1 : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos hlogA1_pos]; gcongr; exact hE_bd A (by omega)
    have htri := abs_add_le (E B / Real.log (B : ℝ) - E A / Real.log ((A + 1 : ℕ) : ℝ))
      (∑ n ∈ Ico (A + 1) B, E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
    have htri2 := abs_sub (E B / Real.log (B : ℝ)) (E A / Real.log ((A + 1 : ℕ) : ℝ))
    have hinv : 12 / Real.log ((A + 1 : ℕ) : ℝ) ≤ 12 / Real.log (A : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hlogA_pos hlogA_le_A1
    have h6 : 6 * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) =
        6 / Real.log ((A + 1 : ℕ) : ℝ) - 6 / Real.log (B : ℝ) := by ring
    have h12 : 6 / Real.log ((A + 1 : ℕ) : ℝ) + 6 / Real.log ((A + 1 : ℕ) : ℝ) =
        12 / Real.log ((A + 1 : ℕ) : ℝ) := by ring
    linarith
  have hlog_sum_bd : |(∑ n ∈ Ico A B,
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ)) -
      (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤ 1 / Real.log (A : ℝ) := by
    have htel : Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) =
        ∑ n ∈ Ico A B,
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) := by
      have h := sum_Ico_sub_telescope (fun n => -Real.log (Real.log (n : ℝ))) hlt.le
      simp only [sub_neg_eq_add] at h
      have hrewrite : ∑ n ∈ Ico A B, (-Real.log (Real.log (n : ℝ)) + Real.log (Real.log ((n + 1 : ℕ) : ℝ))) =
          ∑ n ∈ Ico A B, (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) :=
        sum_congr rfl fun _ _ => by ring
      linarith
    rw [htel, ← sum_sub_distrib]
    have hterm : ∀ n ∈ Ico A B,
        0 ≤ (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ∧
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ≤
            1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
      intro n hn
      have hn4 : 4 ≤ n := by simp only [mem_Ico] at hn; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
      have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
      have hdiff_le1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 := by
        rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
        have h1 : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp; ring
        have h3 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
        linarith
      have hlo : (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ≤
          Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
        rw [← Real.log_div hln1_pos.ne' hln_pos.ne']
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hln1_pos hln_pos)
        rw [inv_div] at h
        have heq : 1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) =
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) := by
          field_simp
        linarith
      have hhi : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
        rw [← Real.log_div hln1_pos.ne' hln_pos.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hln1_pos hln_pos)
        have heq : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 =
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
          field_simp
        linarith
      constructor
      · linarith
      · have hgap : (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) -
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) =
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
        have hinv_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
          have := one_div_le_one_div_of_le hln_pos hln_le; linarith
        nlinarith
    have hnonpos : ∑ n ∈ Ico A B,
        ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) -
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) ≤ 0 :=
      sum_nonpos fun n hn => by linarith [(hterm n hn).1]
    rw [abs_of_nonpos hnonpos, ← sum_neg_distrib]
    calc ∑ n ∈ Ico A B, -((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
            Real.log ((n + 1 : ℕ) : ℝ) -
            (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))
        ≤ ∑ n ∈ Ico A B, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
          sum_le_sum fun n hn => by linarith [(hterm n hn).2]
      _ = 1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) :=
          sum_Ico_sub_telescope (fun n => 1 / Real.log (n : ℝ)) hlt.le
      _ ≤ 1 / Real.log (A : ℝ) := by
          have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
          have : 0 ≤ 1 / Real.log (B : ℝ) := by positivity
          linarith
  have hpp_nn : 0 ≤ ∑ n ∈ (Ioc A B).filter (fun n => ¬ n.Prime),
      (Λ n / (n : ℝ)) / Real.log (n : ℝ) := by
    refine sum_nonneg fun n hn => ?_
    have hn1 : 1 < n := by simp only [mem_filter, mem_Ioc] at hn; omega
    have hln : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast hn1)).le
    have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
    positivity
  have hpp_bd : ∑ n ∈ (Ioc A B).filter (fun n => ¬ n.Prime),
      (Λ n / (n : ℝ)) / Real.log (n : ℝ) ≤ 12 / Real.log (A : ℝ) := by
    have h1 := vonMangoldt_primePower_tail_le (B := B) hA
    have h2 : 6 / Real.sqrt (A : ℝ) ≤ 12 / Real.log (A : ℝ) := by
      have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
      have hs_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_pos
      rw [div_le_div_iff₀ hs_pos hlogA_pos]
      linarith [log_le_two_sqrt hA_pos]
    linarith
  have h25_sum : 12 / Real.log (A : ℝ) + 1 / Real.log (A : ℝ) + 12 / Real.log (A : ℝ) =
      25 / Real.log (A : ℝ) := by ring
  rw [abs_le] at hE_term_bd hlog_sum_bd ⊢
  constructor <;> linarith

/-- Sharp Mertens' second estimate on real intervals `(a, b]` for `exp 2 ≤ a ≤ b`:
`|∑_{p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, p prime} 1/p - (log(log b) - log(log a))| ≤ 30 / log a`. -/
theorem mertens_second_interval {a b : ℝ} (ha : Real.exp 2 ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log b) - Real.log (Real.log a))| ≤
      30 / Real.log a := by
  have ha_ge7 : 7 ≤ a := by
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hA_ge4 : 4 ≤ ⌊a⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hAB : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hlog_a_ge2 : 2 ≤ Real.log a := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) ha
  have hlog_a_pos : 0 < Real.log a := by linarith
  have hfloor_gap : ∀ {x : ℝ}, 7 ≤ x →
      0 ≤ Real.log (Real.log x) - Real.log (Real.log (⌊x⌋₊ : ℝ)) ∧
      Real.log (Real.log x) - Real.log (Real.log (⌊x⌋₊ : ℝ)) ≤ 1 / Real.log x := by
    intro x hx
    have hfx_ge6 : (6 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast (Nat.le_floor (by norm_num; linarith) : 6 ≤ ⌊x⌋₊)
    have hfx_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
    have hfx_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hlogfx_pos : 0 < Real.log (⌊x⌋₊ : ℝ) := Real.log_pos (by linarith)
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hfx_pos hfx_le
    constructor
    · linarith [Real.log_le_log hlogfx_pos hlog_le]
    · rw [← Real.log_div hlogx_pos.ne' hlogfx_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlogx_pos hlogfx_pos)
      have h2 : Real.log x - Real.log (⌊x⌋₊ : ℝ) ≤ 1 / (⌊x⌋₊ : ℝ) := by
        rw [← Real.log_div (by linarith) hfx_pos.ne']
        have h' := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x) hfx_pos)
        have h'' : x / (⌊x⌋₊ : ℝ) - 1 < 1 / (⌊x⌋₊ : ℝ) := by
          rw [sub_lt_iff_lt_add, show (1 : ℝ) / (⌊x⌋₊ : ℝ) + 1 = (1 + (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) by
            field_simp]
          exact div_lt_div_of_pos_right (by linarith) hfx_pos
        linarith
      have h3 : Real.log x / Real.log (⌊x⌋₊ : ℝ) - 1 =
          (Real.log x - Real.log (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ) := by field_simp
      have h4 : (Real.log x - Real.log (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ) ≤
          (1 / (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ) := div_le_div_of_nonneg_right h2 hlogfx_pos.le
      have h5 : Real.log x ≤ (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) := by
        have hlogx_le : Real.log x ≤ Real.log (⌊x⌋₊ : ℝ) + 1 := by
          have : 1 / (⌊x⌋₊ : ℝ) ≤ 1 := by rw [div_le_one hfx_pos]; linarith
          linarith
        have hlogfx_ge1 : 1 ≤ Real.log (⌊x⌋₊ : ℝ) := by
          have : Real.exp 1 < (⌊x⌋₊ : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
          simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1) this).le
        nlinarith
      have h6 : (1 / (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ) ≤ 1 / Real.log x := by
        rw [div_div, div_le_div_iff₀ (mul_pos hfx_pos hlogfx_pos) hlogx_pos]; linarith
      linarith
  have hm := mertens_second_Ioc hA_ge4 hAB
  have hlogA_ge : (11 / 12 : ℝ) * Real.log a ≤ Real.log (⌊a⌋₊ : ℝ) := by
    have hA_ge6 : (6 : ℝ) ≤ (⌊a⌋₊ : ℝ) := by
      exact_mod_cast (Nat.le_floor (by norm_num; linarith) : 6 ≤ ⌊a⌋₊)
    have hA_pos : (0 : ℝ) < (⌊a⌋₊ : ℝ) := by linarith
    have ha_lt_A1 : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
    have hgap : Real.log a - Real.log (⌊a⌋₊ : ℝ) ≤ 1 / 6 := by
      rw [← Real.log_div (by linarith) hA_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < a) hA_pos)
      have h2 : a / (⌊a⌋₊ : ℝ) - 1 < 1 / (⌊a⌋₊ : ℝ) := by
        rw [sub_lt_iff_lt_add, show (1 : ℝ) / (⌊a⌋₊ : ℝ) + 1 = (1 + (⌊a⌋₊ : ℝ)) / (⌊a⌋₊ : ℝ) by
          field_simp]
        exact div_lt_div_of_pos_right (by linarith) hA_pos
      have h3 : 1 / (⌊a⌋₊ : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hA_ge6
      linarith
    linarith
  have hlogA_pos : 0 < Real.log (⌊a⌋₊ : ℝ) := by linarith
  have h25 : 25 / Real.log (⌊a⌋₊ : ℝ) ≤ 28 / Real.log a := by
    rw [div_le_div_iff₀ hlogA_pos hlog_a_pos]; nlinarith
  have hga := hfloor_gap ha_ge7
  have hgb := hfloor_gap (le_trans ha_ge7 hab)
  have hlogb_inv : 1 / Real.log b ≤ 1 / Real.log a :=
    one_div_le_one_div_of_le hlog_a_pos (Real.log_le_log (by linarith) hab)
  have h30 : 28 / Real.log a + 1 / Real.log a + 1 / Real.log a = 30 / Real.log a := by ring
  rw [abs_le] at hm ⊢
  constructor <;> linarith

/-- Concrete non-vacuity witness for `mertens_second_Ioc` at `A = 4, B = 10`. -/
example :
    |(∑ p ∈ (Ioc 4 10).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log (10 : ℝ)) - Real.log (Real.log (4 : ℝ)))| ≤
      25 / Real.log (4 : ℝ) :=
  mertens_second_Ioc (by norm_num) (by norm_num)

end BallotBessel.PilatteWalks
