/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.SingleLitUnlit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §8.2 (Lemma 8.7) & §10.1 (Lemma 10.1): Unlit-Index Saving and Trivial Walk Bound

This file formalizes:
1. `prime_mult_prod_bound`: Pilatte's prime-multiplicity inequality
   `(∏_{p | d_{L ∪ S₁}} 1/p) * (∏_{(i,j) ∈ U ∪ (S \ S₁)} 1/d_{ij}) ≤ (∏_{p | d_*} 1/p) * H₀^{-|U|/2}`.
2. `abs_innerSumSLU_le`: pointwise bound on `|innerSumSLU P L a b Lset U d|`.
3. **Pilatte Lemma 10.1** (`pilatte_lemma_10_1`):
   `E_{S,L,U,r} ≤ 2 * |Icc a b| * 2^|S| * ∑_{d ∈ D_{S,L,r}} ∏_{p | d_*} 1/p`.
4. **Pilatte Lemma 8.7** (`pilatte_lemma_8_7`):
   `E_{S,L,U,r} ≤ 2 * |Icc a b| * 2^|S| * 2^(2K) * (2K J')^(2K J') * (max 1 V)^(2K J') * H₀^{-|U|/2}`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-- Prime-multiplicity product inequality (Pilatte §8.2, lines 2425–2469):
For `d ∈ D_{S,L,r}` with `S ⊔ Lset ⊔ U = univ`, `S₁ ⊆ S`, and `1 ≤ H₀`:
`(∏_{p ∈ dSet(Lset ∪ S₁)} 1/p) * (∏_{ij ∈ U ∪ (S \ S₁)} 1/d_{ij}) ≤ (∏_{p ∈ dStarSet P d} 1/p) * H₀^{-|U|/2}`. -/
lemma prime_mult_prod_bound {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀)
    {S Lset U : Finset (Fin (2 * K) × Fin J')} (hpart : IsPartition3 S Lset U)
    {d : Fin (2 * K) → ℤ} (hd : ∀ i, d i ∈ signedPrimeProducts P)
    (hS : singleIndices P d = S) {S₁ : Finset (Fin (2 * K) × Fin J')} (_hS₁ : S₁ ⊆ S) :
    (∏ p ∈ (Lset ∪ S₁).image (fun ij => dPrime P (d ij.1) ij.2), (1 / (p : ℝ))) *
      (∏ ij ∈ U ∪ (S \ S₁), (1 / (dPrime P (d ij.1) ij.2 : ℝ))) ≤
    (∏ p ∈ dStarSet P d, (1 / (p : ℝ))) * H₀ ^ (-(U.card : ℝ) / 2) := by
  classical
  have hH₀_pos : 0 < H₀ := by linarith
  let f : Fin (2 * K) × Fin J' → ℕ := fun ij => dPrime P (d ij.1) ij.2
  have hP2_group : ∏ ij ∈ U ∪ (S \ S₁), (1 / (f ij : ℝ)) =
      ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ^ ((U ∪ (S \ S₁)).filter (fun ij => f ij = p)).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := dStarSet P d) (g := f)
      (fun ij _ => dPrime_mem_dStarSet P d ij.1 ij.2)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Finset.prod_congr rfl (fun ij hij => by rw [(Finset.mem_filter.mp hij).2]), Finset.prod_const]
  have hLS_sub : (Lset ∪ S₁).image f ⊆ dStarSet P d := fun p hp => by
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hp; exact dPrime_mem_dStarSet P d ij.1 ij.2
  have hP1_eq : ∏ p ∈ (Lset ∪ S₁).image f, (1 / (p : ℝ)) =
      ∏ p ∈ dStarSet P d, (if p ∈ (Lset ∪ S₁).image f then 1 / (p : ℝ) else 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hLS_sub h, h⟩, fun h => h.2⟩
  have hU_card_sum : (U.card : ℝ) = ∑ p ∈ dStarSet P d, ((U.filter (fun ij => f ij = p)).card : ℝ) := by
    have hnat : U.card = ∑ p ∈ dStarSet P d, (U.filter (fun ij => f ij = p)).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := U) (t := dStarSet P d)
        (fun ij _ => dPrime_mem_dStarSet P d ij.1 ij.2))
    exact_mod_cast hnat
  have hH0_prod : H₀ ^ (-(U.card : ℝ) / 2) =
      ∏ p ∈ dStarSet P d, H₀ ^ (-((U.filter (fun ij => f ij = p)).card : ℝ) / 2) := by
    rw [← Real.rpow_sum_of_pos hH₀_pos, hU_card_sum]
    congr 1
    simp only [div_eq_mul_inv, Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [hP1_eq, hP2_group, hH0_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  suffices hper : ∀ p ∈ dStarSet P d,
      (if p ∈ (Lset ∪ S₁).image f then 1 / (p : ℝ) else 1) *
        (1 / (p : ℝ)) ^ ((U ∪ (S \ S₁)).filter (fun ij => f ij = p)).card ≤
      (1 / (p : ℝ)) * H₀ ^ (-((U.filter (fun ij => f ij = p)).card : ℝ) / 2) by
    have hgen : ∀ t : Finset ℕ, (∀ p ∈ t,
        (if p ∈ (Lset ∪ S₁).image f then 1 / (p : ℝ) else 1) *
          (1 / (p : ℝ)) ^ ((U ∪ (S \ S₁)).filter (fun ij => f ij = p)).card ≤
        (1 / (p : ℝ)) * H₀ ^ (-((U.filter (fun ij => f ij = p)).card : ℝ) / 2)) →
        ∏ p ∈ t, (if p ∈ (Lset ∪ S₁).image f then 1 / (p : ℝ) else 1) *
          (1 / (p : ℝ)) ^ ((U ∪ (S \ S₁)).filter (fun ij => f ij = p)).card ≤
        ∏ p ∈ t, (1 / (p : ℝ)) * H₀ ^ (-((U.filter (fun ij => f ij = p)).card : ℝ) / 2) := by
      intro t; induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro ht
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (ht a (Finset.mem_insert_self a s))
          (ih fun x hx => ht x (Finset.mem_insert_of_mem hx))
          (Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity)
          (by positivity)
    exact hgen (dStarSet P d) hper
  intro p hp
  obtain ⟨⟨ip, jp⟩, _, rfl⟩ := Finset.mem_image.mp hp
  set p := f (ip, jp)
  have hp_gt : H₀ < (p : ℝ) := (hP.1 jp _ (prime_dvd_natAbs_unique hP (hd ip) jp).1).2.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans hH₀_pos hp_gt
  set cU := (U.filter (fun ij => f ij = p)).card
  set c2 := ((U ∪ (S \ S₁)).filter (fun ij => f ij = p)).card
  have hcU_le_c2 : cU ≤ c2 :=
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
  have hexp_ineq : (1 : ℝ) + (cU : ℝ) / 2 ≤
      (if p ∈ (Lset ∪ S₁).image f then (1 : ℝ) else 0) + (c2 : ℝ) := by
    by_cases hmem : p ∈ (Lset ∪ S₁).image f
    · rw [ite_eq_left hmem]
      have : (cU : ℝ) ≤ (c2 : ℝ) := by exact_mod_cast hcU_le_c2
      linarith
    · rw [ite_eq_right hmem, zero_add]
      by_cases hsing : (ip, jp) ∈ S
      · have hcU0 : cU = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ij hij hfeq
          have h1 := (Finset.mem_filter.mp (show (ip, jp) ∈ singleIndices P d from hS.symm ▸ hsing)).2 ij hfeq
          subst h1; exact Finset.disjoint_left.mp hpart.2.1 hsing hij
        have hin_S2 : (ip, jp) ∈ S \ S₁ := Finset.mem_sdiff.mpr ⟨hsing, fun h =>
          hmem (Finset.mem_image.mpr ⟨(ip, jp), Finset.mem_union_right _ h, rfl⟩)⟩
        have hc2_pos : 1 ≤ c2 := Finset.card_pos.mpr
          ⟨(ip, jp), Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hin_S2, rfl⟩⟩
        rw [hcU0]; simp; exact_mod_cast hc2_pos
      · have hnot_sing : (ip, jp) ∉ singleIndices P d := hS.symm ▸ hsing
        simp only [singleIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_sing
        push Not at hnot_sing
        obtain ⟨ij', hfeq', hne'⟩ := hnot_sing
        have hboth_U : ∀ x : Fin (2 * K) × Fin J', f x = p → x ∈ U := by
          intro x hfx
          have hmemU : x ∈ S ∪ Lset ∪ U := by rw [hpart.2.2.2]; exact Finset.mem_univ x
          simp only [Finset.mem_union] at hmemU
          rcases hmemU with (hxS | hxL) | hxU
          · have hx_sing := (Finset.mem_filter.mp (show x ∈ singleIndices P d from hS.symm ▸ hxS)).2
            have he1 := hx_sing (ip, jp) hfx.symm
            subst he1; exact False.elim (hsing hxS)
          · exact False.elim (hmem (Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hxL, hfx⟩))
          · exact hxU
        have hpair_sub : ({(ip, jp), ij'} : Finset _) ⊆ U.filter (fun ij => f ij = p) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hboth_U (ip, jp) rfl, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hboth_U x hfeq', hfeq'⟩
        have hcU_ge2 : 2 ≤ cU := by
          have := Finset.card_le_card hpair_sub
          rwa [Finset.card_pair (Ne.symm hne')] at this
        have h1 : (2 : ℝ) ≤ (cU : ℝ) := by exact_mod_cast hcU_ge2
        have h2 : (cU : ℝ) ≤ (c2 : ℝ) := by exact_mod_cast hcU_le_c2
        linarith
  have hLHS_rpow : (if p ∈ (Lset ∪ S₁).image f then 1 / (p : ℝ) else 1) * (1 / (p : ℝ)) ^ c2 =
      (p : ℝ) ^ (-((if p ∈ (Lset ∪ S₁).image f then (1 : ℝ) else 0) + (c2 : ℝ))) := by
    have h1 : (1 / (p : ℝ)) ^ c2 = (p : ℝ) ^ (-(c2 : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hp_pos.le]
    rw [h1]
    by_cases hmem : p ∈ (Lset ∪ S₁).image f
    · rw [ite_eq_left hmem, ite_eq_left hmem, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
      congr 1; ring
    · rw [ite_eq_right hmem, ite_eq_right hmem, one_mul, zero_add]
  have hRHS_rpow : (p : ℝ) ^ (-((1 : ℝ) + (cU : ℝ) / 2)) ≤ (1 / (p : ℝ)) * H₀ ^ (-(cU : ℝ) / 2) := by
    have h1 : (p : ℝ) ^ (-((1 : ℝ) + (cU : ℝ) / 2)) = (1 / (p : ℝ)) * (p : ℝ) ^ (-(cU : ℝ) / 2) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show -(cU : ℝ) / 2 = -((cU : ℝ) / 2) by ring, Real.rpow_neg hp_pos.le, Real.rpow_neg hH₀_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hH₀_pos _)
      (Real.rpow_le_rpow hH₀_pos.le (le_of_lt hp_gt) (by positivity))
  rw [hLHS_rpow]
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hexp_ineq)) hRHS_rpow

/-- **Pointwise inner-sum bound (giving both Pilatte Lemma 8.7 and Pilatte Lemma 10.1):**
For any `d` with `singleIndices P d = S`, `S ⊔ Lset ⊔ U = univ`, `1 ≤ H₀`, and interval `Icc a b`
whose size `N = (Icc a b).card` dominates `∏_{p ∈ dStarSet P d} p`:
`|innerSumSLU P L a b Lset U d| ≤ 2 * N * 2^|S| * H₀^{-|U|/2} * ∏_{p ∈ dStarSet P d} 1/p`. -/
theorem abs_innerSumSLU_le {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀) (L : ℕ) (a b : ℤ)
    {S Lset U : Finset (Fin (2 * K) × Fin J')} (hpart : IsPartition3 S Lset U)
    {d : Fin (2 * K) → ℤ} (hd : ∀ i, d i ∈ signedPrimeProducts P)
    (hS : singleIndices P d = S)
    (hN_ge : ∏ p ∈ dStarSet P d, p ≤ (Finset.Icc a b).card) :
    |innerSumSLU P L a b Lset U d| ≤
      2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card *
        H₀ ^ (-(U.card : ℝ) / 2) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
  classical
  set I := Finset.Icc a b
  set Dom := I.filter fun n =>
    (∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L) ∧
    (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
    (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))
  let f : Fin (2 * K) × Fin J' → ℕ := fun ij => dPrime P (d ij.1) ij.2
  have hprod_split : ∀ n ∈ Dom,
      (∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)) =
        (∏ ij ∈ S, centeredFactor (f ij) (n + partialSum d ij.1.succ)) *
        (∏ ij ∈ Lset, (1 - 1 / (f ij : ℝ))) *
        (∏ ij ∈ U, (-(1 / (f ij : ℝ)))) := by
    intro n hn
    have hnL := (Finset.mem_filter.mp hn).2.2.1
    have hnU := (Finset.mem_filter.mp hn).2.2.2
    rw [← Fintype.prod_prod_type', ← hpart.2.2.2,
        Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hpart.2.1, hpart.2.2.1⟩),
        Finset.prod_union hpart.1]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun ij hij => ?_
      simp only [centeredFactor, f, ite_eq_left (hnL ij hij)]
    · refine Finset.prod_congr rfl fun ij hij => ?_
      simp only [centeredFactor, f, ite_eq_right (hnU ij hij), zero_sub]
  have hS_expand : ∀ n : ℤ,
      (∏ ij ∈ S, centeredFactor (f ij) (n + partialSum d ij.1.succ)) =
        ∑ S₁ ∈ S.powerset,
          (∏ ij ∈ S₁, if ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) *
          (∏ ij ∈ S \ S₁, (-(1 / (f ij : ℝ)))) := by
    intro n
    have hcf : ∀ ij : Fin (2 * K) × Fin J',
        centeredFactor (f ij) (n + partialSum d ij.1.succ) =
          (if ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) +
          (-(1 / (f ij : ℝ))) := fun ij => by
      simp only [centeredFactor]; split_ifs <;> ring
    simp_rw [hcf]
    rw [Finset.prod_add]
  have hL_le1 : |∏ ij ∈ Lset, (1 - 1 / (f ij : ℝ))| ≤ 1 := by
    rw [Finset.abs_prod]
    calc ∏ ij ∈ Lset, |1 - 1 / (f ij : ℝ)|
        ≤ ∏ _ij ∈ Lset, (1 : ℝ) := by
          gcongr with ij _
          have hgt : (1 : ℝ) < (f ij : ℝ) := lt_of_le_of_lt hH₀
            (hP.1 ij.2 _ (prime_dvd_natAbs_unique hP (hd ij.1) ij.2).1).2.1
          have hinv_le : 1 / (f ij : ℝ) ≤ 1 := div_le_one_of_le₀ (le_of_lt hgt) (by linarith)
          have hinv_nn : (0 : ℝ) ≤ 1 / (f ij : ℝ) := by positivity
          rw [abs_of_nonneg (by linarith)]; linarith
      _ = 1 := by simp
  have hU_abs : |∏ ij ∈ U, (-(1 / (f ij : ℝ)))| = ∏ ij ∈ U, (1 / (f ij : ℝ)) := by
    rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun ij _ => ?_
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have hinner_align : innerSumSLU P L a b Lset U d =
      ∑ n ∈ Dom, ∏ i : Fin (2 * K), ∏ j : Fin J',
        centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ) := by
    unfold innerSumSLU
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Dom, I, Finset.mem_filter]
  have hsum_eq : innerSumSLU P L a b Lset U d =
      (∏ ij ∈ Lset, (1 - 1 / (f ij : ℝ))) * (∏ ij ∈ U, (-(1 / (f ij : ℝ)))) *
      ∑ S₁ ∈ S.powerset, (∏ ij ∈ S \ S₁, (-(1 / (f ij : ℝ)))) *
        ∑ n ∈ Dom, ∏ ij ∈ S₁, if ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0 := by
    rw [hinner_align, Finset.sum_congr rfl hprod_split]
    have h1 : ∑ n ∈ Dom, (∏ ij ∈ S, centeredFactor (f ij) (n + partialSum d ij.1.succ)) *
          (∏ ij ∈ Lset, (1 - 1 / (f ij : ℝ))) * (∏ ij ∈ U, (-(1 / (f ij : ℝ)))) =
        (∏ ij ∈ Lset, (1 - 1 / (f ij : ℝ))) * (∏ ij ∈ U, (-(1 / (f ij : ℝ)))) *
          ∑ n ∈ Dom, ∏ ij ∈ S, centeredFactor (f ij) (n + partialSum d ij.1.succ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [h1]; congr 1
    simp_rw [hS_expand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsum_eq, abs_mul, abs_mul, hU_abs]
  have hS1_bound : ∀ S₁ ∈ S.powerset,
      |(∏ ij ∈ S \ S₁, (-(1 / (f ij : ℝ)))) *
        ∑ n ∈ Dom, ∏ ij ∈ S₁, if ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0| *
      (∏ ij ∈ U, (1 / (f ij : ℝ))) ≤
      2 * (I.card : ℝ) * H₀ ^ (-(U.card : ℝ) / 2) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
    intro S₁ hS₁p
    have hS₁ : S₁ ⊆ S := Finset.mem_powerset.mp hS₁p
    have hS2_abs : |∏ ij ∈ S \ S₁, (-(1 / (f ij : ℝ)))| = ∏ ij ∈ S \ S₁, (1 / (f ij : ℝ)) := by
      rw [Finset.abs_prod]
      refine Finset.prod_congr rfl fun ij _ => by rw [abs_neg, abs_of_nonneg (by positivity)]
    set Hit := Dom.filter fun n => ∀ ij ∈ S₁, ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ
    have hinner_eq : ∑ n ∈ Dom,
          ∏ ij ∈ S₁, (if ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) =
        (Hit.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Dom (fun n => ∀ ij ∈ S₁, ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ)]
      have h1 : ∑ n ∈ Hit, ∏ ij ∈ S₁, (if ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) =
          (Hit.card : ℝ) := by
        have h1' : ∀ n ∈ Hit,
            ∏ ij ∈ S₁, (if ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) = 1 :=
          fun n hn => Finset.prod_eq_one fun ij hij => ite_eq_left ((Finset.mem_filter.mp hn).2 ij hij)
        rw [Finset.sum_congr rfl h1']; simp
      have h2 : ∑ n ∈ Dom.filter (fun n => ¬ ∀ ij ∈ S₁, ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ),
            ∏ ij ∈ S₁, (if ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnot := (Finset.mem_filter.mp hn).2; push Not at hnot
        obtain ⟨ij, hij, hnd⟩ := hnot
        exact Finset.prod_eq_zero hij (ite_eq_right hnd)
      rw [h1, h2, add_zero]
    rw [abs_mul, hS2_abs, hinner_eq, abs_of_nonneg (Nat.cast_nonneg _)]
    set Pset := (Lset ∪ S₁).image f
    have hHit_bound : (Hit.card : ℝ) ≤ 2 * (I.card : ℝ) * ∏ p ∈ Pset, (1 / (p : ℝ)) := by
      by_cases hHne : Hit.Nonempty
      · obtain ⟨n₀, hn₀⟩ := hHne
        set Q : ℕ := ∏ p ∈ Pset, p
        have hPset_prime : ∀ p ∈ Pset, Nat.Prime p := fun p hp => by
          obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hp; exact dPrime_prime hP (hd ij.1) ij.2
        have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hPset_prime p hp).pos
        let AP : ℕ × ℕ := ((n₀ % (Q : ℤ)).toNat, Q)
        have hAP : IsCanonAP AP := ⟨hQ_pos, by
          have hQZ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
          have := Int.emod_nonneg n₀ hQZ.ne'; have := Int.emod_lt_of_pos n₀ hQZ
          dsimp only [AP]; omega⟩
        have hHit_sub : Hit ⊆ I.filter (fun n => apMem AP n) := by
          intro n hn
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1, ?_⟩
          rw [apMem_iff_dvd hAP]
          have hQZ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
          have hcast : (((n₀ % (Q : ℤ)).toNat : ℕ) : ℤ) = n₀ % (Q : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg n₀ hQZ.ne')
          dsimp only [AP]; rw [hcast]
          have hrem : (Q : ℤ) ∣ (n₀ - n₀ % (Q : ℤ)) :=
            ⟨n₀ / (Q : ℤ), by have := Int.mul_ediv_add_emod n₀ (Q : ℤ); linarith⟩
          suffices hdiff : (Q : ℤ) ∣ (n - n₀) by
            convert dvd_add hdiff hrem using 1; ring
          have hp_dvd : ∀ p ∈ Pset, (p : ℤ) ∣ (n - n₀) := by
            intro p hp
            obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hp
            rcases Finset.mem_union.mp hij with hL | hS1
            · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2.1 ij hL
              have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₀).1).2.2.1 ij hL
              convert dvd_sub h1 h2 using 1; ring
            · have h1 := (Finset.mem_filter.mp hn).2 ij hS1
              have h2 := (Finset.mem_filter.mp hn₀).2 ij hS1
              convert dvd_sub h1 h2 using 1; ring
          have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
              (∀ p ∈ s, (p : ℤ) ∣ (n - n₀)) → ((∏ p ∈ s, p : ℕ) : ℤ) ∣ (n - n₀) := by
            intro s hs hds; induction s using Finset.induction_on with
            | empty => simp
            | insert p s hp ih =>
              rw [Finset.prod_insert hp]
              have hpp := hs p (Finset.mem_insert_self p s)
              have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
                rw [hpp.coprime_iff_not_dvd]; intro hdvd
                obtain ⟨q, hqs, hpq⟩ := natPrime_dvd_finset_prod hpp hdvd
                have heq := (Nat.prime_dvd_prime_iff_eq hpp (hs q (Finset.mem_insert_of_mem hqs))).mp hpq
                exact hp (heq ▸ hqs)
              exact Int.ofNat_dvd_left.mpr (hcop.mul_dvd_of_dvd_of_dvd
                (Int.ofNat_dvd_left.mp (hds p (Finset.mem_insert_self p s)))
                (Int.ofNat_dvd_left.mp (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
                  (fun q hq => hds q (Finset.mem_insert_of_mem hq)))))
          exact hprod_dvd Pset hPset_prime hp_dvd
        have hcnt := ap_card_Icc_le_real hAP a b
        have hle_cnt : (Hit.card : ℝ) ≤ (I.card : ℝ) / (Q : ℝ) + 1 :=
          le_trans (by exact_mod_cast Finset.card_le_card hHit_sub) hcnt
        have hQ_le_N : Q ≤ I.card := le_trans (Finset.prod_le_prod_of_subset_of_one_le
          (fun p hp => by obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hp; exact dPrime_mem_dStarSet P d ij.1 ij.2)
          (fun p hp _ => ((mem_dStarSet_iff_dvd hP hd p).mp hp).1.one_le)) hN_ge
        have h1_le : (1 : ℝ) ≤ (I.card : ℝ) / (Q : ℝ) :=
          (one_le_div (by exact_mod_cast hQ_pos)).mpr (by exact_mod_cast hQ_le_N)
        have hinv_eq : (I.card : ℝ) / (Q : ℝ) = (I.card : ℝ) * ∏ p ∈ Pset, (1 / (p : ℝ)) := by
          simp only [Q, Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib, one_mul]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hHne, Finset.card_empty]; simp; positivity
    have hdisj_U_S2 : Disjoint U (S \ S₁) :=
      Disjoint.mono_right Finset.sdiff_subset hpart.2.1.symm
    have hpm := prime_mult_prod_bound hP hH₀ hpart hd hS hS₁
    rw [Finset.prod_union hdisj_U_S2] at hpm
    calc (∏ ij ∈ S \ S₁, (1 / (f ij : ℝ))) * (Hit.card : ℝ) * (∏ ij ∈ U, (1 / (f ij : ℝ)))
        ≤ (∏ ij ∈ S \ S₁, (1 / (f ij : ℝ))) * (2 * (I.card : ℝ) * ∏ p ∈ Pset, (1 / (p : ℝ))) *
            (∏ ij ∈ U, (1 / (f ij : ℝ))) := by gcongr
      _ = 2 * (I.card : ℝ) *
            ((∏ p ∈ Pset, (1 / (p : ℝ))) *
              ((∏ ij ∈ U, (1 / (f ij : ℝ))) * (∏ ij ∈ S \ S₁, (1 / (f ij : ℝ))))) := by ring
      _ ≤ 2 * (I.card : ℝ) * ((∏ p ∈ dStarSet P d, (1 / (p : ℝ))) * H₀ ^ (-(U.card : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hpm (by positivity)
      _ = 2 * (I.card : ℝ) * H₀ ^ (-(U.card : ℝ) / 2) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by ring
  calc |∏ ij ∈ Lset, (1 - 1 / (f ij : ℝ))| * (∏ ij ∈ U, (1 / (f ij : ℝ))) *
        |∑ S₁ ∈ S.powerset, (∏ ij ∈ S \ S₁, (-(1 / (f ij : ℝ)))) *
          ∑ n ∈ Dom, ∏ ij ∈ S₁, if ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0|
      ≤ 1 * (∏ ij ∈ U, (1 / (f ij : ℝ))) *
        ∑ S₁ ∈ S.powerset, |(∏ ij ∈ S \ S₁, (-(1 / (f ij : ℝ)))) *
          ∑ n ∈ Dom, ∏ ij ∈ S₁, if ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S₁ ∈ S.powerset, |(∏ ij ∈ S \ S₁, (-(1 / (f ij : ℝ)))) *
          ∑ n ∈ Dom, ∏ ij ∈ S₁, if ((f ij : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0| *
        (∏ ij ∈ U, (1 / (f ij : ℝ))) := by
        rw [one_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _S₁ ∈ S.powerset,
          2 * (I.card : ℝ) * H₀ ^ (-(U.card : ℝ) / 2) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) :=
        Finset.sum_le_sum hS1_bound
    _ = 2 * (I.card : ℝ) * (2 : ℝ) ^ S.card *
          H₀ ^ (-(U.card : ℝ) / 2) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

/-- **Pilatte Lemma 10.1:** For any partition `S ⊔ Lset ⊔ U = univ`, `1 ≤ H₀`, and interval `Icc a b`
dominating all `∏_{p ∈ dStarSet P d} p` for `d ∈ D_{S,L,r}`:
`E_{S,L,U,r} ≤ 2 * |(Icc a b)| * 2^|S| * ∑_{d ∈ D_{S,L,r}} ∏_{p ∈ dStarSet P d} 1/p`. -/
theorem pilatte_lemma_10_1 {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀) (L : ℕ) (a b : ℤ)
    {S Lset U : Finset (Fin (2 * K) × Fin J')} (hpart : IsPartition3 S Lset U) (r : ℕ)
    (hN_ge : ∀ d ∈ D_SLr P L K S Lset r, ∏ p ∈ dStarSet P d, p ≤ (Finset.Icc a b).card) :
    E_SLUr P L a b S Lset U r ≤
      2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card *
        ∑ d ∈ D_SLr P L K S Lset r, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
  have hH0_le1 : H₀ ^ (-(U.card : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hH₀ (by linarith [Nat.cast_nonneg (α := ℝ) U.card])
  calc E_SLUr P L a b S Lset U r
      ≤ ∑ d ∈ D_SLr P L K S Lset r,
          2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card *
            H₀ ^ (-(U.card : ℝ) / 2) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hD := (mem_D_SLr_iff P L K S Lset r d).mp hd
        exact abs_innerSumSLU_le hP hH₀ L a b hpart hD.1 hD.2.1 (hN_ge d hd)
    _ ≤ ∑ d ∈ D_SLr P L K S Lset r,
          2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card *
            ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun d _ => ?_
        have hnn : 0 ≤ ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
        nlinarith [mul_nonneg (show 0 ≤ 2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card by positivity) hnn]
    _ = 2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card *
          ∑ d ∈ D_SLr P L K S Lset r, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by rw [← Finset.mul_sum]

/-- **Pilatte Lemma 8.7:** Walks with many unlit indices `U` enjoy an `H₀^{-|U|/2}` saving:
`E_{S,L,U,r} ≤ 2 * |(Icc a b)| * 2^|S| * 2^(2K) * (2K * J')^(2K * J') * (max 1 V)^(2K * J') * H₀^{-|U|/2}`. -/
theorem pilatte_lemma_8_7 {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀) (L : ℕ) (a b : ℤ)
    {S Lset U : Finset (Fin (2 * K) × Fin J')} (hpart : IsPartition3 S Lset U) (r : ℕ)
    (hN_ge : ∀ d ∈ D_SLr P L K S Lset r, ∏ p ∈ dStarSet P d, p ≤ (Finset.Icc a b).card) :
    E_SLUr P L a b S Lset U r ≤
      2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card *
        (2 : ℝ) ^ (2 * K) * ((2 * K * J' : ℕ) : ℝ) ^ (2 * K * J') *
        (max 1 V) ^ (2 * K * J') * H₀ ^ (-(U.card : ℝ) / 2) := by
  have hsub : D_SLr P L K S Lset r ⊆ Fintype.piFinset (fun _ : Fin (2 * K) => signedPrimeProducts P) :=
    fun d hd => Fintype.mem_piFinset.mpr ((mem_D_SLr_iff P L K S Lset r d).mp hd).1
  have h88 := pilatte_lemma_8_8 (R := 2 * K) hP
  have hsum_le : ∑ d ∈ D_SLr P L K S Lset r, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ (2 * K) * ((2 * K * J' : ℕ) : ℝ) ^ (2 * K * J') * (max 1 V) ^ (2 * K * J') :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity) h88
  calc E_SLUr P L a b S Lset U r
      ≤ ∑ d ∈ D_SLr P L K S Lset r,
          2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card *
            H₀ ^ (-(U.card : ℝ) / 2) * ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hD := (mem_D_SLr_iff P L K S Lset r d).mp hd
        exact abs_innerSumSLU_le hP hH₀ L a b hpart hD.1 hD.2.1 (hN_ge d hd)
    _ = (2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card * H₀ ^ (-(U.card : ℝ) / 2)) *
          ∑ d ∈ D_SLr P L K S Lset r, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ (2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card * H₀ ^ (-(U.card : ℝ) / 2)) *
          ((2 : ℝ) ^ (2 * K) * ((2 * K * J' : ℕ) : ℝ) ^ (2 * K * J') * (max 1 V) ^ (2 * K * J')) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * ((Finset.Icc a b).card : ℝ) * (2 : ℝ) ^ S.card *
          (2 : ℝ) ^ (2 * K) * ((2 * K * J' : ℕ) : ℝ) ^ (2 * K * J') *
          (max 1 V) ^ (2 * K * J') * H₀ ^ (-(U.card : ℝ) / 2) := by ring

/-- Concrete non-vacuity witness for `pilatte_lemma_8_7` at `J' = 1, P = {3}, K = 1, U = univ`. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3}
    E_SLUr (K := 1) P 2 1 10 ∅ ∅ Finset.univ 1 ≤
      2 * ((Finset.Icc (1 : ℤ) 10).card : ℝ) * (2 : ℝ) ^ (0 : ℕ) *
        (2 : ℝ) ^ (2 * 1) * ((2 * 1 * 1 : ℕ) : ℝ) ^ (2 * 1 * 1) *
        (max 1 (1 : ℝ)) ^ (2 * 1 * 1) *
        (2 : ℝ) ^ (-((Finset.univ : Finset (Fin 2 × Fin 1)).card : ℝ) / 2) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3} : Finset ℕ)) 2 5 1 :=
    ⟨fun _ p hp => by simp at hp; subst hp; exact ⟨by decide, by norm_num, by norm_num⟩,
     fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
     fun _ => by simp; norm_num⟩
  have hpart : IsPartition3 (∅ : Finset (Fin 2 × Fin 1)) ∅ Finset.univ :=
    ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, by simp⟩
  refine pilatte_lemma_8_7 hP (by norm_num) 2 1 10 hpart 1 fun d hd => ?_
  have hmem := ((mem_D_SLr_iff _ 2 1 ∅ ∅ 1 d).mp hd).1
  have hsub : dStarSet (J' := 1) (fun _ => {3}) d ⊆ {3} := by
    intro p hp; obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact (prime_dvd_natAbs_unique hP (hmem i) j).1
  calc ∏ p ∈ dStarSet (J' := 1) (fun _ => {3}) d, p
      ≤ ∏ p ∈ ({3} : Finset ℕ), p :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => by simp at hp; subst hp; decide
    _ = 3 := by simp
    _ ≤ (Finset.Icc (1 : ℤ) 10).card := by decide

end

end BallotBessel.PilatteWalks
