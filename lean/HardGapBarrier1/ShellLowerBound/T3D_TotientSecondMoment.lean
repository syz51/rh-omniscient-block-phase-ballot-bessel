/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotientBounds

set_option autoImplicit false

/-!
# Track 3D — Totient-Ratio Second Moment (`T3D_TotientSecondMoment`)

Proves the elementary second-moment bound `∑_{m=1}^M (m / φ(m))² ≤ exp 16 * M` directly from
`PaperLib.SmoothNumbers.Nat.{div_totient_eq_prod_primeFactors, prod_primeFactors_one_add_div_eq_sum_filter_squarefree}`,
kept in a compact helper module so `T3D_PrimeFourthMoment` stays well under the 600-line cap.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Real

/-- Elementary telescoping bound `∑ n ∈ Finset.Ioc 0 M, 1 / n² ≤ 2`. -/
lemma sum_Ioc_zero_inv_sq_le_two (M : ℕ) :
    ∑ n ∈ Finset.Ioc 0 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  induction M with
  | zero => simp
  | succ k _ =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have htele : ∀ n : ℕ, 1 ≤ n →
            ∑ j ∈ Finset.Ioc 1 n, ((1 : ℝ) / ((j : ℝ) - 1) - (1 : ℝ) / (j : ℝ)) = 1 - 1 / (n : ℝ) := by
          intro n hn; induction n with
          | zero => omega
          | succ m ihm =>
              by_cases hm0 : m = 0
              · subst hm0; simp
              · have hsp : Finset.Ioc 1 (m + 1) = insert (m + 1) (Finset.Ioc 1 m) := by
                  ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                rw [hsp, Finset.sum_insert (by simp), ihm (by omega)]; push_cast; ring
        have hsp : Finset.Ioc 0 (k + 1) = insert 1 (Finset.Ioc 1 (k + 1)) := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hbd : ∑ j ∈ Finset.Ioc 1 (k + 1), (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 := by
          have h1 : ∑ j ∈ Finset.Ioc 1 (k + 1), (1 : ℝ) / (j : ℝ) ^ 2 ≤
              ∑ j ∈ Finset.Ioc 1 (k + 1), ((1 : ℝ) / ((j : ℝ) - 1) - (1 : ℝ) / (j : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 ≤ j by have := (Finset.mem_Ioc.mp hj).1; omega)
            rw [div_sub_div _ _ (by linarith) (by linarith), one_mul, mul_one,
              div_le_div_iff₀ (by positivity) (by nlinarith)]
            nlinarith
          rw [htele (k + 1) (by omega)] at h1
          linarith [show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]
        simp only [Nat.cast_one, one_pow, div_one]; linarith

/-- Second moment of `m / φ(m)` on `Icc 1 M`: `∑_{m=1}^M (m / φ(m))² ≤ exp 16 * M`. -/
theorem sum_div_totient_sq_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) / (m.totient : ℝ)) ^ 2 ≤ Real.exp 16 * (M : ℝ) := by
  have hstep1 : ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) / (m.totient : ℝ)) ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 M, ∑ a ∈ m.divisors.filter Squarefree, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_ne : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [PaperLib.SmoothNumbers.Nat.div_totient_eq_prod_primeFactors hm_ne, ← Finset.prod_pow]
    calc ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2
        ≤ ∏ p ∈ m.primeFactors, (1 + 8 / (p : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun p _ => sq_nonneg _) fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          rw [div_pow, one_add_div hp_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hp1_pos) hp_pos]
          nlinarith [sq_nonneg ((p : ℝ) - 2)]
      _ = ∑ a ∈ m.divisors.filter Squarefree, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) :=
          PaperLib.SmoothNumbers.Nat.prod_primeFactors_one_add_div_eq_sum_filter_squarefree 8 hm_ne
  have hswap : ∑ m ∈ Finset.Icc 1 M, ∑ a ∈ m.divisors.filter Squarefree, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) ≤
      (M : ℝ) * ∑ a ∈ (Finset.Icc 1 M).filter Squarefree, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2 := by
    have hrew : ∀ m ∈ Finset.Icc 1 M,
        ∑ a ∈ m.divisors.filter Squarefree, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) =
          ∑ a ∈ (Finset.Icc 1 M).filter Squarefree,
            if a ∣ m then (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) else 0 := fun m hm => by
      have hmI := Finset.mem_Icc.mp hm
      have hsub : m.divisors.filter Squarefree ⊆ (Finset.Icc 1 M).filter Squarefree := fun a ha => by
        have ⟨hd, hsq⟩ := Finset.mem_filter.mp ha
        have ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hdvd (by omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, (Nat.le_of_dvd (by omega) hdvd).trans hmI.2⟩, hsq⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun a ha => by
          have hdvd : a ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
          simp [hdvd]
      · intro a ha hnot
        have hndvd : ¬ a ∣ m := fun hdvd => hnot (Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, (Finset.mem_filter.mp ha).2⟩)
        simp [hndvd]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha_pos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 1 M).filter (fun m => a ∣ m)).card ≤ M / a := by
      have hinj : Set.InjOn (fun m => m / a) (((Finset.Icc 1 M).filter (fun m => a ∣ m) : Finset ℕ) : Set ℕ) := by
        intro m₁ h1 m₂ h2 hdiv
        dsimp only at hdiv
        rw [← Nat.div_mul_cancel (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2,
          ← Nat.div_mul_cancel (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2, hdiv]
      have hsub : ((Finset.Icc 1 M).filter (fun m => a ∣ m)).image (fun m => m / a) ⊆ Finset.Icc 1 (M / a) := fun k hk => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Finset.mem_filter.mp hm).2) ha_pos,
          Nat.div_le_div_right hI.2⟩
      calc _ = (((Finset.Icc 1 M).filter (fun m => a ∣ m)).image (fun m => m / a)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (M / a)).card := Finset.card_le_card hsub
        _ = M / a := by simp
    have hle_r : (((Finset.Icc 1 M).filter (fun m => a ∣ m)).card : ℝ) ≤ (M : ℝ) / (a : ℝ) :=
      (Nat.cast_le.mpr hcard).trans ((le_div_iff₀ (Nat.cast_pos.mpr ha_pos)).mpr (by exact_mod_cast Nat.div_mul_le_self M a))
    calc (((Finset.Icc 1 M).filter (fun m => a ∣ m)).card : ℝ) * ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ))
        ≤ ((M : ℝ) / (a : ℝ)) * ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) :=
          mul_le_mul_of_nonneg_right hle_r (by positivity)
      _ = (M : ℝ) * ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2) := by ring
  have heuler : ∑ a ∈ (Finset.Icc 1 M).filter Squarefree, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2 ≤
      Real.exp 16 := by
    let P := (Finset.Icc 1 M).filter Nat.Prime
    have hsub : ((Finset.Icc 1 M).filter Squarefree).image Nat.primeFactors ⊆ P.powerset := fun s hs => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      refine Finset.mem_powerset.mpr fun p hp => Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
          (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans haI.2⟩,
         Nat.prime_of_mem_primeFactors hp⟩
    have hinj : Set.InjOn Nat.primeFactors (((Finset.Icc 1 M).filter Squarefree : Finset ℕ) : Set ℕ) := by
      intro a₁ h1 a₂ h2 heq
      rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2, heq]
    have hterm : ∀ a ∈ (Finset.Icc 1 M).filter Squarefree,
        (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2 = ∏ p ∈ a.primeFactors, ((8 : ℝ) / (p : ℝ) ^ 2) := fun a ha => by
      have hprod := Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow, ← Nat.cast_prod, hprod]
    have hinv_sq : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
      have hP_sub : P ⊆ Finset.Ioc 0 M := fun p hp => by
        have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩
      calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ n ∈ Finset.Ioc 0 M, (1 : ℝ) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => by positivity
        _ ≤ 2 := sum_Ioc_zero_inv_sq_le_two M
    calc ∑ a ∈ (Finset.Icc 1 M).filter Squarefree, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2
        = ∑ a ∈ (Finset.Icc 1 M).filter Squarefree, ∏ p ∈ a.primeFactors, ((8 : ℝ) / (p : ℝ) ^ 2) :=
          Finset.sum_congr rfl hterm
      _ = ∑ s ∈ ((Finset.Icc 1 M).filter Squarefree).image Nat.primeFactors, ∏ p ∈ s, ((8 : ℝ) / (p : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun s : Finset ℕ => ∏ p ∈ s, ((8 : ℝ) / (p : ℝ) ^ 2)) hinj).symm
      _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, ((8 : ℝ) / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ p ∈ P, (1 + (8 : ℝ) / (p : ℝ) ^ 2) := (Finset.prod_one_add _).symm
      _ ≤ ∏ p ∈ P, Real.exp ((8 : ℝ) / (p : ℝ) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by linarith [Real.add_one_le_exp ((8 : ℝ) / (p : ℝ) ^ 2)]
      _ = Real.exp (8 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) := by
          rw [← Real.exp_sum, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Real.exp 16 := Real.exp_le_exp.mpr (by linarith)
  calc ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) / (m.totient : ℝ)) ^ 2
      ≤ (M : ℝ) * ∑ a ∈ (Finset.Icc 1 M).filter Squarefree, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2 :=
        hstep1.trans hswap
    _ ≤ (M : ℝ) * Real.exp 16 := mul_le_mul_of_nonneg_left heuler (Nat.cast_nonneg M)
    _ = Real.exp 16 * (M : ℝ) := by ring

/-- Non-vacuity witness for `T3D_TotientSecondMoment`. -/
example : ∑ m ∈ Finset.Icc (1 : ℕ) 1, ((m : ℝ) / (m.totient : ℝ)) ^ 2 ≤ Real.exp 16 * 1 :=
  (sum_div_totient_sq_le 1).trans_eq (by ring)

end HardGapBarrier1.ShellLowerBound
