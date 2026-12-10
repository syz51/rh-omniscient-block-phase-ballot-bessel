/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.ProhibitedDensity
import BallotBessel.PilatteWalks.SieveConcat
import BallotBessel.PilatteWalks.SieveRank
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §13.2 (Part 3): Sieve-Boundary Triangular Systems (`Lemma 13.6`)

This file formalizes **Pilatte Lemma 13.6** (`pilatte_lemma_13_6`):
given `d ∈ D_{S,L,r}` with `Fin (2*K) × Fin J' = S ⊔ Lset ⊔ U`, `(L : ℝ) < H₀`, `10 * |U| ≤ T`,
non-decreasing `k : Fin T → Fin (2*K + 1)`, primitive prohibited sequences `dseq t` with
non-redundant moduli whose shifted progressions intersect `A_{L,d}` nonemptily, the concatenation
`sieveConcat d ℓ dseq` satisfies a zero-shift (`B = 0`) triangular system of `T / 10` constraints.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-- **Pilatte Lemma 13.6:** The concatenation `sieveConcat d ℓ dseq` satisfies a zero-shift
triangular system of `T / 10` constraints. -/
theorem pilatte_lemma_13_6 {J' K T : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} (hLH₀ : (L : ℝ) < H₀)
    {S Lset U : Finset (Fin (2 * K) × Fin J')} (hpart : IsPartition3 S Lset U) {r : ℕ}
    {d : Fin (2 * K) → ℤ} (hd : InDSLr P L K S Lset r d)
    (hUT : 10 * U.card ≤ T)
    (k : Fin T → Fin (2 * K + 1)) (hk_mono : Monotone k)
    (ℓ : Fin T → ℕ) (dseq : ∀ t : Fin T, Fin (ℓ t) → ℤ)
    (hprim : ∀ t : Fin T, IsPrimitiveProhibited P L (dseq t))
    (hnonred : ∀ t : Fin T,
      ¬ ((prohibitedAP P (dseq t)).2 ∣
          optAPMod (litAP P Lset d) * ∏ s ∈ Finset.univ.erase t, (prohibitedAP P (dseq s)).2))
    (n : ℤ)
    (hn_proh : ∀ t : Fin T, apMem (prohibitedAP P (dseq t)) (n + partialSum d (k t))) :
    SatisfiesTriangularSystem P (sieveConcat d ℓ dseq) (T / 10) 0 := by
  classical
  set v := sieveConcat d ℓ dseq
  set m := T / 10
  by_cases hm0 : m = 0
  · rw [hm0]
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, le_rfl, le_rfl,
      fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r,
      fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  obtain ⟨Q_L, hQL, _, hQL_sf, hQL_pf, _⟩ := litAP_spec_of_inDSLr hP hd
  have hQ_spec : ∀ t : Fin T, IsCanonAP (prohibitedAP P (dseq t)) ∧
      (prohibitedAP P (dseq t)).2 = ∏ p ∈ dStarSet P (dseq t), p ∧
      Squarefree (prohibitedAP P (dseq t)).2 ∧
      ∀ z : ℤ, apMem (prohibitedAP P (dseq t)) z ↔
        ∀ i : Fin (ℓ t), ((dseq t i).natAbs : ℤ) ∣ (z + partialSum (dseq t) i.castSucc) := fun t =>
    prohibitedAP_spec hP (hprim t).1.1 (hprim t).1.2.2.2.2.1
  have hp_dvd_Q_iff : ∀ (t : Fin T) (p : ℕ), Nat.Prime p →
      (p ∣ (prohibitedAP P (dseq t)).2 ↔ p ∈ dStarSet P (dseq t)) := by
    intro t p hp; rw [(hQ_spec t).2.1]; constructor
    · intro hdvd; obtain ⟨q, hq, hpq⟩ := natPrime_dvd_finset_prod hp hdvd
      have hq_pr := ((mem_dStarSet_iff_dvd hP (hprim t).1.1 q).mp hq).1
      rwa [(Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq]
    · intro hmem; exact Finset.dvd_prod_of_mem _ hmem
  -- Step 1: Pick a unique prime `pOf t ∈ dStarSet P (dseq t)` not dividing `Q_L.2 * ∏_{s ≠ t} Q_s.2`
  have hp_ex : ∀ t : Fin T, ∃ p ∈ dStarSet P (dseq t), Nat.Prime p ∧
      ¬ (p ∣ Q_L.2) ∧ ∀ s : Fin T, s ≠ t → p ∉ dStarSet P (dseq s) := by
    intro t
    have hnr := hnonred t; rw [hQL] at hnr; dsimp only [optAPMod] at hnr
    rw [← Nat.prod_primeFactors_of_squarefree (hQ_spec t).2.2.1] at hnr
    have hex_p : ∃ p ∈ (prohibitedAP P (dseq t)).2.primeFactors,
        ¬ (p ∣ Q_L.2 * ∏ s ∈ Finset.univ.erase t, (prohibitedAP P (dseq s)).2) := by
      by_contra hall; push Not at hall; apply hnr
      have hcop_prod : ∀ (A : Finset ℕ),
          (∀ p ∈ A, Nat.Prime p ∧ p ∣ Q_L.2 * ∏ s ∈ Finset.univ.erase t, (prohibitedAP P (dseq s)).2) →
          (∏ p ∈ A, p) ∣ Q_L.2 * ∏ s ∈ Finset.univ.erase t, (prohibitedAP P (dseq s)).2 := by
        intro A; induction A using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hA; rw [Finset.prod_insert ha]
          have h1 := hA a (Finset.mem_insert_self a s)
          have h2 := ih fun b hb => hA b (Finset.mem_insert_of_mem hb)
          have hcop : Nat.Coprime a (∏ b ∈ s, b) := by
            rw [h1.1.coprime_iff_not_dvd]; intro hdvd
            obtain ⟨b, hbs, hab⟩ := natPrime_dvd_finset_prod h1.1 hdvd
            exact ha (((Nat.prime_dvd_prime_iff_eq h1.1 (hA b (Finset.mem_insert_of_mem hbs)).1).mp hab) ▸ hbs)
          exact hcop.mul_dvd_of_dvd_of_dvd h1.2 h2
      exact hcop_prod _ fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hall p hp⟩
    obtain ⟨p, hp_pf, hp_ndvd⟩ := hex_p
    have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
    refine ⟨p, (hp_dvd_Q_iff t p hp_pr).mp (Nat.dvd_of_mem_primeFactors hp_pf), hp_pr,
      fun h => hp_ndvd (dvd_mul_of_dvd_left h _), fun s hne hps => ?_⟩
    exact hp_ndvd (dvd_mul_of_dvd_right (dvd_trans ((hp_dvd_Q_iff s p hp_pr).mpr hps)
      (Finset.dvd_prod_of_mem (fun u => (prohibitedAP P (dseq u)).2)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s⟩))) _)
  let pOf : Fin T → ℕ := fun t => Classical.choose (hp_ex t)
  have hpOf_spec : ∀ t : Fin T, pOf t ∈ dStarSet P (dseq t) ∧ Nat.Prime (pOf t) ∧
      ¬ (pOf t ∣ Q_L.2) ∧ ∀ s : Fin T, s ≠ t → pOf t ∉ dStarSet P (dseq s) := fun t =>
    Classical.choose_spec (hp_ex t)
  have hpOf_inj : Function.Injective pOf := fun t₁ t₂ heq => by
    by_contra hne; exact (hpOf_spec t₁).2.2.2 t₂ (Ne.symm hne) (heq ▸ (hpOf_spec t₂).1)
  -- Helper: lift a single-block constraint from `dseq t` to `v`
  have hlift_block : ∀ (t : Fin T) (I : Finset (Fin (ℓ t))) (i₀ : Fin (ℓ t)) (j₀ : Fin J') (p : ℕ),
      IsUnionOfIntervals 1 I → ConstraintHolds P (dseq t) I i₀ j₀ 0 →
      PrimeInvolved P (dseq t) I i₀ j₀ p →
      ∃ (Iv : Finset (Fin (sieveConcatLen K ℓ))) (iv₀ : Fin (sieveConcatLen K ℓ)),
        IsUnionOfIntervals 10 Iv ∧ ConstraintHolds P v Iv iv₀ j₀ 0 ∧ PrimeInvolved P v Iv iv₀ j₀ p ∧
        ∀ q : ℕ, Nat.Prime q → q ∉ dStarSet P (dseq t) → PrimeAbsent P v Iv iv₀ j₀ q := by
    intro t I i₀ j₀ p hI hC hInv
    have hsum := lift_sum_and_filter (posIdx (K := K) ℓ t) (posIdx_inj ℓ t) (dseq t) v
      (sieveConcat_posIdx d ℓ dseq t) I p
    have hv_i₀ : v (posIdx ℓ t i₀) = dseq t i₀ := sieveConcat_posIdx d ℓ dseq t i₀
    refine ⟨liftPosSet (K := K) ℓ t I, posIdx ℓ t i₀,
      isUnionOfIntervals_mono (by decide : 1 ≤ 10)
        (lift_isUnionOfIntervals (posIdx ℓ t) (fun _ => rfl)
          (by have := lenOffset_add_le (sieveBlkLen K ℓ) (blkPos t); rw [sieveBlkLen_pos] at this; unfold sieveConcatLen; omega) hI),
      ?_, ?_, ?_⟩
    · unfold ConstraintHolds at hC ⊢; dsimp only [liftPosSet]; rw [hv_i₀, hsum.1]; exact hC
    · unfold PrimeInvolved at hInv ⊢; dsimp only [liftPosSet]; rw [hv_i₀, hsum.2]; exact hInv
    · intro q hq_pr hq_not
      refine ⟨fun heq => hq_not (by rw [hv_i₀] at heq; exact heq ▸ dPrime_mem_dStarSet P (dseq t) i₀ j₀),
        fun x hx hq_dvd => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [v] at hq_dvd; rw [sieveConcat_posIdx] at hq_dvd
      exact hq_not ((mem_dStarSet_iff_dvd hP (hprim t).1.1 q).mpr ⟨hq_pr, i, hq_dvd⟩)
  -- Step 2: Sets `B_left` and `B_right`
  let HasLeft : Fin T → Prop := fun t =>
    ∃ (I : Finset (Fin (ℓ t))) (i₀ : Fin (ℓ t)) (j₀ : Fin J') (p : ℕ),
      Nat.Prime p ∧ IsUnionOfIntervals 1 I ∧ ConstraintHolds P (dseq t) I i₀ j₀ 0 ∧
      PrimeInvolved P (dseq t) I i₀ j₀ p ∧ ∀ s : Fin T, s < t → p ∉ dStarSet P (dseq s)
  let HasRight : Fin T → Prop := fun t =>
    ∃ (I : Finset (Fin (ℓ t))) (i₀ : Fin (ℓ t)) (j₀ : Fin J') (p : ℕ),
      Nat.Prime p ∧ IsUnionOfIntervals 1 I ∧ ConstraintHolds P (dseq t) I i₀ j₀ 0 ∧
      PrimeInvolved P (dseq t) I i₀ j₀ p ∧ ∀ s : Fin T, t < s → p ∉ dStarSet P (dseq s)
  let B_left := Finset.univ.filter HasLeft
  let B_right := Finset.univ.filter HasRight
  -- Case 1: `m ≤ B_left.card`
  by_cases hBL : m ≤ B_left.card
  · let emb := B_left.orderEmbOfFin rfl
    let tOf : Fin m → Fin T := fun a => emb ⟨a.1, by omega⟩
    have htOf_mem : ∀ a : Fin m, HasLeft (tOf a) := fun a =>
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem B_left rfl ⟨a.1, by omega⟩)).2
    have htOf_mono : StrictMono tOf := fun a b hab => emb.strictMono hab
    have hdat : ∀ a : Fin m, ∃ (Iv : Finset (Fin (sieveConcatLen K ℓ))) (iv₀ : Fin (sieveConcatLen K ℓ))
        (j₀ : Fin J') (p : ℕ),
        IsUnionOfIntervals 10 Iv ∧ ConstraintHolds P v Iv iv₀ j₀ 0 ∧ PrimeInvolved P v Iv iv₀ j₀ p ∧
        Nat.Prime p ∧ (∀ s : Fin T, s < tOf a → p ∉ dStarSet P (dseq s)) ∧
        (∀ q : ℕ, Nat.Prime q → q ∉ dStarSet P (dseq (tOf a)) → PrimeAbsent P v Iv iv₀ j₀ q) := by
      intro a
      obtain ⟨I, i₀, j₀, p, hp_pr, hI, hC, hInv, hlt⟩ := htOf_mem a
      obtain ⟨Iv, iv₀, h10, hCv, hInvv, habs⟩ := hlift_block (tOf a) I i₀ j₀ p hI hC hInv
      exact ⟨Iv, iv₀, j₀, p, h10, hCv, hInvv, hp_pr, hlt, habs⟩
    refine ⟨0, fun a => (Classical.choose (hdat a)),
      fun a => Classical.choose (Classical.choose_spec (hdat a)),
      fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (hdat a))),
      fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a)))),
      le_rfl, le_rfl,
      fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a))))).1,
      fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a))))).2.1,
      fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a))))).2.2.2.1,
      fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a))))).2.2.1,
      fun a b hab => ?_⟩
    have ha := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a))))
    have hb := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat b))))
    exact ha.2.2.2.2.2 _ hb.2.2.2.1 (hb.2.2.2.2.1 (tOf a) (htOf_mono hab))
  -- Case 2: `m ≤ B_right.card`
  · by_cases hBR : m ≤ B_right.card
    · let emb := B_right.orderEmbOfFin rfl
      let tOf : Fin m → Fin T := fun a => emb ⟨B_right.card - 1 - a.1, by have := a.2; omega⟩
      have htOf_mem : ∀ a : Fin m, HasRight (tOf a) := fun a =>
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem B_right rfl ⟨B_right.card - 1 - a.1, by have := a.2; omega⟩)).2
      have htOf_anti : ∀ {a b : Fin m}, a < b → tOf b < tOf a := fun {a b} hab =>
        emb.strictMono (show B_right.card - 1 - b.1 < B_right.card - 1 - a.1 by have := a.2; have := b.2; omega)
      have hdat : ∀ a : Fin m, ∃ (Iv : Finset (Fin (sieveConcatLen K ℓ))) (iv₀ : Fin (sieveConcatLen K ℓ))
          (j₀ : Fin J') (p : ℕ),
          IsUnionOfIntervals 10 Iv ∧ ConstraintHolds P v Iv iv₀ j₀ 0 ∧ PrimeInvolved P v Iv iv₀ j₀ p ∧
          Nat.Prime p ∧ (∀ s : Fin T, tOf a < s → p ∉ dStarSet P (dseq s)) ∧
          (∀ q : ℕ, Nat.Prime q → q ∉ dStarSet P (dseq (tOf a)) → PrimeAbsent P v Iv iv₀ j₀ q) := by
        intro a
        obtain ⟨I, i₀, j₀, p, hp_pr, hI, hC, hInv, hgt⟩ := htOf_mem a
        obtain ⟨Iv, iv₀, h10, hCv, hInvv, habs⟩ := hlift_block (tOf a) I i₀ j₀ p hI hC hInv
        exact ⟨Iv, iv₀, j₀, p, h10, hCv, hInvv, hp_pr, hgt, habs⟩
      refine ⟨0, fun a => Classical.choose (hdat a),
        fun a => Classical.choose (Classical.choose_spec (hdat a)),
        fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (hdat a))),
        fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a)))),
        le_rfl, le_rfl,
        fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a))))).1,
        fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a))))).2.1,
        fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a))))).2.2.2.1,
        fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a))))).2.2.1,
        fun a b hab => ?_⟩
      have ha := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a))))
      have hb := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat b))))
      exact ha.2.2.2.2.2 _ hb.2.2.2.1 (hb.2.2.2.2.1 (tOf a) (htOf_anti hab))
    -- Case 3: Both `B_left.card < m` and `B_right.card < m`
    · push Not at hBL hBR
      let I₂ := (Finset.univ : Finset (Fin T)) \ (B_left ∪ B_right)
      let PU := U.image fun ij => dPrime P (d ij.1) ij.2
      let I₃ := I₂.filter fun t => pOf t ∉ PU
      have hI₃_card : 2 * m ≤ I₃.card := by
        have hI₂ : T - (B_left.card + B_right.card) ≤ I₂.card := by
          have h1 : I₂.card + ((Finset.univ : Finset (Fin T)) ∩ (B_left ∪ B_right)).card =
              (Finset.univ : Finset (Fin T)).card :=
            Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin T)) (B_left ∪ B_right)
          have h2 : ((Finset.univ : Finset (Fin T)) ∩ (B_left ∪ B_right)).card ≤ B_left.card + B_right.card :=
            le_trans (Finset.card_le_card Finset.inter_subset_right) (Finset.card_union_le _ _)
          have h3 : (Finset.univ : Finset (Fin T)).card = T := by simp
          omega
        have hrem : (I₂.filter fun t => pOf t ∈ PU).card ≤ U.card := by
          calc (I₂.filter fun t => pOf t ∈ PU).card
              = ((I₂.filter fun t => pOf t ∈ PU).image pOf).card :=
                  (Finset.card_image_of_injective _ hpOf_inj).symm
            _ ≤ PU.card := Finset.card_le_card fun p hp => by
                  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp ht).2
            _ ≤ U.card := Finset.card_image_le
        have hsplit : (I₂.filter fun t => pOf t ∈ PU).card + I₃.card = I₂.card := by
          have hun : (I₂.filter fun t => pOf t ∈ PU) ∪ I₃ = I₂ := by
            ext t; simp only [I₃, Finset.mem_union, Finset.mem_filter]; tauto
          have hdisj : Disjoint (I₂.filter fun t => pOf t ∈ PU) I₃ := by
            rw [Finset.disjoint_left]; intro t ht1 ht2
            exact (Finset.mem_filter.mp ht2).2 (Finset.mem_filter.mp ht1).2
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        have hUm : U.card ≤ m := by omega
        have hTm : 10 * m ≤ T := Nat.mul_div_le T 10
        omega
      -- Every `t ∈ I₃` avoids `Lset ∪ U`, so `pOf t` appears at most once in `d`, hence lies in `I₄ ∪ I₅`
      let I₄ := I₃.filter fun t => ∀ i : Fin (2 * K), i.1 < (k t).1 → ¬ (pOf t ∣ (d i).natAbs)
      let I₅ := I₃.filter fun t => ∀ i : Fin (2 * K), (k t).1 ≤ i.1 → ¬ (pOf t ∣ (d i).natAbs)
      have hI₃_sub : I₃ ⊆ I₄ ∪ I₅ := by
        intro t ht; rw [Finset.mem_union]
        by_cases h4 : ∀ i : Fin (2 * K), i.1 < (k t).1 → ¬ (pOf t ∣ (d i).natAbs)
        · exact Or.inl (Finset.mem_filter.mpr ⟨ht, h4⟩)
        · right; refine Finset.mem_filter.mpr ⟨ht, fun i₂ hi₂ hdiv₂ => ?_⟩
          push Not at h4; obtain ⟨i₁, hi₁, hdiv₁⟩ := h4
          have hne_i : i₁ ≠ i₂ := fun h => by subst h; omega
          obtain ⟨j₁, hj₁⟩ := (prime_dvd_signed_iff hP (hd.1 i₁) (hpOf_spec t).2.1).mp (Int.ofNat_dvd_left.mpr hdiv₁)
          obtain ⟨j₂, hj₂⟩ := (prime_dvd_signed_iff hP (hd.1 i₂) (hpOf_spec t).2.1).mp (Int.ofNat_dvd_left.mpr hdiv₂)
          have hnotS : (i₁, j₁) ∉ S := by
            intro hS
            have hsing : (i₁, j₁) ∈ singleIndices P d := hd.2.1.symm ▸ hS
            have heq := (Finset.mem_filter.mp hsing).2 (i₂, j₂) (hj₂.trans hj₁.symm)
            exact hne_i (congrArg Prod.fst heq).symm
          have huniv : (i₁, j₁) ∈ S ∪ Lset ∪ U := hpart.2.2.2.symm ▸ Finset.mem_univ _
          rcases Finset.mem_union.mp huniv with hSL | hU
          · rcases Finset.mem_union.mp hSL with hS | hL
            · exact hnotS hS
            · have hpL : pOf t ∈ Q_L.2.primeFactors := by
                rw [hQL_pf]; exact Finset.mem_image.mpr ⟨(i₁, j₁), hL, hj₁⟩
              exact (hpOf_spec t).2.2.1 (Nat.dvd_of_mem_primeFactors hpL)
          · exact (Finset.mem_filter.mp ht).2 (Finset.mem_image.mpr ⟨(i₁, j₁), hU, hj₁⟩)
      -- For every `t ∈ I₂`, Lemma 13.1 gives Case 2 with `q_t`, `idx_t`, `s₁ < t < s₂`
      have hL13_1 : ∀ t ∈ I₂, ∃ (q : ℕ) (idx : Fin (ℓ t)) (s₁ s₂ : Fin T)
          (idx₁ : Fin (ℓ s₁)) (idx₂ : Fin (ℓ s₂)),
          Nat.Prime q ∧ q ∣ (dseq t idx).natAbs ∧
          ¬ ((q : ℤ) ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin (ℓ t) => i.1 < idx.1 ∧ pOf t ∣ (dseq t i).natAbs), dseq t i) ∧
          s₁ < t ∧ t < s₂ ∧ q ∣ (dseq s₁ idx₁).natAbs ∧ q ∣ (dseq s₂ idx₂).natAbs := by
        intro t ht
        have hnotL : ¬ HasLeft t := fun h =>
          (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hnotR : ¬ HasRight t := fun h =>
          (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        rcases pilatte_lemma_13_1 hP hLH₀ (hprim t) (hpOf_spec t).1 with
          ⟨I, i₀, j₀, hI, hC, hInv⟩ | ⟨q, I, i₀, j₀, idx, hq_pr, hI, hC, hInv, hq_dvd, hq_ndvd⟩
        · exact False.elim (hnotL ⟨I, i₀, j₀, pOf t, (hpOf_spec t).2.1, hI, hC, hInv,
            fun s hlt => (hpOf_spec t).2.2.2 s (ne_of_lt hlt)⟩)
        · have hex1 : ∃ s₁ : Fin T, s₁ < t ∧ q ∈ dStarSet P (dseq s₁) := by
            by_contra hnone; push Not at hnone
            exact hnotL ⟨I, i₀, j₀, q, hq_pr, hI, hC, hInv, hnone⟩
          have hex2 : ∃ s₂ : Fin T, t < s₂ ∧ q ∈ dStarSet P (dseq s₂) := by
            by_contra hnone; push Not at hnone
            exact hnotR ⟨I, i₀, j₀, q, hq_pr, hI, hC, hInv, hnone⟩
          obtain ⟨s₁, hs₁_lt, hqs₁⟩ := hex1
          obtain ⟨s₂, hs₂_gt, hqs₂⟩ := hex2
          obtain ⟨_, idx₁, hq₁⟩ := (mem_dStarSet_iff_dvd hP (hprim s₁).1.1 q).mp hqs₁
          obtain ⟨_, idx₂, hq₂⟩ := (mem_dStarSet_iff_dvd hP (hprim s₂).1.1 q).mp hqs₂
          exact ⟨q, idx, s₁, s₂, idx₁, idx₂, hq_pr, hq_dvd, hq_ndvd, hs₁_lt, hs₂_gt, hq₁, hq₂⟩
      -- Either `m ≤ I₄.card` or `m ≤ I₅.card`
      have h45 : m ≤ I₄.card ∨ m ≤ I₅.card := by
        have hle : I₃.card ≤ I₄.card + I₅.card := le_trans (Finset.card_le_card hI₃_sub) (Finset.card_union_le _ _)
        omega
      -- Helper for block index bounds in `sieveConcat`
      have hzero_rng : ∀ (I : Finset (Fin (2 * K))) x, x ∈ liftZeroSet ℓ I →
          lenOffset (sieveBlkLen K ℓ) (blkZero T) ≤ x.1 ∧
          x.1 < lenOffset (sieveBlkLen K ℓ) (blkZero T) + sieveBlkLen K ℓ (blkZero T) := by
        intro I x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [sieveBlkLen_zero]; dsimp [zeroIdx]; have := i.2; omega
      have hpos_rng : ∀ (t : Fin T) (I : Finset (Fin (ℓ t))) x, x ∈ liftPosSet (K := K) ℓ t I →
          lenOffset (sieveBlkLen K ℓ) (blkPos t) ≤ x.1 ∧
          x.1 < lenOffset (sieveBlkLen K ℓ) (blkPos t) + sieveBlkLen K ℓ (blkPos t) := by
        intro t I x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [sieveBlkLen_pos]; dsimp [posIdx]; have := i.2; omega
      have hneg_rng : ∀ (t : Fin T) (I : Finset (Fin (ℓ t))) x, x ∈ liftNegSet (K := K) ℓ t I →
          lenOffset (sieveBlkLen K ℓ) (blkNeg t) ≤ x.1 ∧
          x.1 < lenOffset (sieveBlkLen K ℓ) (blkNeg t) + sieveBlkLen K ℓ (blkNeg t) := by
        intro t I x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [sieveBlkLen_neg]; dsimp [negIdx]; have := i.2; omega
      rcases h45 with hI₄ | hI₅
      · -- Subcase 3a: `m ≤ I₄.card` (ordered ascending)
        let emb := I₄.orderEmbOfFin rfl
        let tOf : Fin m → Fin T := fun a => emb ⟨a.1, by omega⟩
        have htOf_I₄ : ∀ a : Fin m, tOf a ∈ I₄ := fun a =>
          Finset.orderEmbOfFin_mem I₄ rfl ⟨a.1, by omega⟩
        have htOf_mono : StrictMono tOf := fun a b hab => emb.strictMono hab
        have hdat : ∀ a : Fin m, ∃ (Iv : Finset (Fin (sieveConcatLen K ℓ))) (iv₀ : Fin (sieveConcatLen K ℓ))
            (j₀ : Fin J'),
            IsUnionOfIntervals 10 Iv ∧ ConstraintHolds P v Iv iv₀ j₀ 0 ∧
            PrimeInvolved P v Iv iv₀ j₀ (pOf (tOf a)) ∧
            ∀ b : Fin m, a < b → PrimeAbsent P v Iv iv₀ j₀ (pOf (tOf b)) := by
          intro a
          set t := tOf a
          have ht_I₄ : t ∈ I₄ := htOf_I₄ a
          have ht_I₂ : t ∈ I₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp ht_I₄).1).1
          have ht_avoid : ∀ i : Fin (2 * K), i.1 < (k t).1 → ¬ (pOf t ∣ (d i).natAbs) := (Finset.mem_filter.mp ht_I₄).2
          obtain ⟨q, idx, s₁, _, idx₁, _, hq_pr, hq_dvd, hq_ndvd, hs₁_lt, _, hq₁, _⟩ := hL13_1 t ht_I₂
          obtain ⟨j₀, hj₀⟩ := (prime_dvd_signed_iff hP ((hprim t).1.1 idx) hq_pr).mp (Int.ofNat_dvd_left.mpr hq_dvd)
          let Iz0 : Finset (Fin (2 * K)) := Finset.univ.filter fun i : Fin (2 * K) => (k s₁).1 ≤ i.1 ∧ i.1 < (k t).1
          let Ip0 : Finset (Fin (ℓ t)) := Finset.univ.filter fun i : Fin (ℓ t) => i.1 < idx.1
          let In0 : Finset (Fin (ℓ s₁)) := Finset.univ.filter fun i : Fin (ℓ s₁) => i.1 < idx₁.1
          let Iz := liftZeroSet ℓ Iz0
          let Ip := liftPosSet (K := K) ℓ t Ip0
          let In_ := liftNegSet (K := K) ℓ s₁ In0
          let Iv := (Iz ∪ Ip) ∪ In_
          let iv₀ := posIdx (K := K) ℓ t idx
          have hv_i₀ : v iv₀ = dseq t idx := sieveConcat_posIdx d ℓ dseq t idx
          have hd_zp : Disjoint Iz Ip := lift_disjoint_of_blk_lt ℓ (show blkZero T < blkPos t by change 0 < 1 + t.1; omega)
            (hzero_rng Iz0) (hpos_rng t Ip0)
          have hd_zn : Disjoint Iz In_ := lift_disjoint_of_blk_lt ℓ (show blkZero T < blkNeg s₁ by change 0 < 1 + T + s₁.1; omega)
            (hzero_rng Iz0) (hneg_rng s₁ In0)
          have hd_pn : Disjoint Ip In_ := lift_disjoint_of_blk_lt ℓ
            (show blkPos t < blkNeg s₁ by change 1 + t.1 < 1 + T + s₁.1; have := t.2; omega)
            (hpos_rng t Ip0) (hneg_rng s₁ In0)
          have hd_zpn : Disjoint (Iz ∪ Ip) In_ := Finset.disjoint_union_left.mpr ⟨hd_zn, hd_pn⟩
          have hIz_int : IsUnionOfIntervals 1 Iz :=
            lift_isUnionOfIntervals (zeroIdx ℓ) (fun _ => rfl)
              (by have := lenOffset_add_le (sieveBlkLen K ℓ) (blkZero T); rw [sieveBlkLen_zero] at this; unfold sieveConcatLen; omega)
              (isUnionOfIntervals_one_interval (k s₁).1 (k t).1 (Nat.le_of_lt_succ (k t).2))
          have hIp_int : IsUnionOfIntervals 1 Ip :=
            lift_isUnionOfIntervals (posIdx ℓ t) (fun _ => rfl)
              (by have := lenOffset_add_le (sieveBlkLen K ℓ) (blkPos t); rw [sieveBlkLen_pos] at this; unfold sieveConcatLen; omega)
              (by have : Ip0 = Finset.univ.filter fun i : Fin (ℓ t) => 0 ≤ i.1 ∧ i.1 < idx.1 := by ext i; simp [Ip0]
                  rw [this]; exact isUnionOfIntervals_one_interval 0 idx.1 idx.2.le)
          have hIn_int : IsUnionOfIntervals 1 In_ :=
            lift_isUnionOfIntervals (negIdx ℓ s₁) (fun _ => rfl)
              (by have := lenOffset_add_le (sieveBlkLen K ℓ) (blkNeg s₁); rw [sieveBlkLen_neg] at this; unfold sieveConcatLen; omega)
              (by have : In0 = Finset.univ.filter fun i : Fin (ℓ s₁) => 0 ≤ i.1 ∧ i.1 < idx₁.1 := by ext i; simp [In0]
                  rw [this]; exact isUnionOfIntervals_one_interval 0 idx₁.1 idx₁.2.le)
          refine ⟨Iv, iv₀, j₀,
            isUnionOfIntervals_mono (by decide : 1 + 1 + 1 ≤ 10)
              (isUnionOfIntervals_add (isUnionOfIntervals_add hIz_int hIp_int) hIn_int), ?_, ?_, ?_⟩
          · -- `ConstraintHolds`
            unfold ConstraintHolds; rw [hv_i₀, hj₀, add_zero]
            rw [Finset.sum_union hd_zpn, Finset.sum_union hd_zp]
            dsimp only [Iz, Ip, In_, liftZeroSet, liftPosSet, liftNegSet]
            rw [(lift_sum_and_filter (zeroIdx ℓ) (zeroIdx_inj ℓ) d v (sieveConcat_zeroIdx d ℓ dseq) Iz0 0).1,
                (lift_sum_and_filter (posIdx ℓ t) (posIdx_inj ℓ t) (dseq t) v (sieveConcat_posIdx d ℓ dseq t) Ip0 0).1,
                (lift_sum_and_filter (negIdx ℓ s₁) (negIdx_inj ℓ s₁) (fun i => -dseq s₁ i) v
                  (sieveConcat_negIdx d ℓ dseq s₁) In0 0).1,
                Finset.sum_neg_distrib]
            have h1 : (q : ℤ) ∣ (n + partialSum d (k t) + partialSum (dseq t) idx.castSucc) :=
              dvd_trans (Int.ofNat_dvd.mpr hq_dvd) (((hQ_spec t).2.2.2 _).mp (hn_proh t) idx)
            have h2 : (q : ℤ) ∣ (n + partialSum d (k s₁) + partialSum (dseq s₁) idx₁.castSucc) :=
              dvd_trans (Int.ofNat_dvd.mpr hq₁) (((hQ_spec s₁).2.2.2 _).mp (hn_proh s₁) idx₁)
            have hsub := dvd_sub h1 h2
            have hps_d : partialSum d (k t) - partialSum d (k s₁) = ∑ i ∈ Iz0, d i :=
              partialSum_sub_eq_sum d (hk_mono hs₁_lt.le)
            have hps_t : partialSum (dseq t) idx.castSucc = ∑ i ∈ Ip0, dseq t i := rfl
            have hps_s1 : partialSum (dseq s₁) idx₁.castSucc = ∑ i ∈ In0, dseq s₁ i := rfl
            convert hsub using 1; linarith
          · -- `PrimeInvolved`
            unfold PrimeInvolved; rw [hv_i₀, hj₀]
            rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd_zpn),
                Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd_zp)]
            dsimp only [Iz, Ip, In_, liftZeroSet, liftPosSet, liftNegSet]
            rw [(lift_sum_and_filter (zeroIdx ℓ) (zeroIdx_inj ℓ) d v (sieveConcat_zeroIdx d ℓ dseq) Iz0 (pOf t)).2,
                (lift_sum_and_filter (posIdx ℓ t) (posIdx_inj ℓ t) (dseq t) v (sieveConcat_posIdx d ℓ dseq t) Ip0 (pOf t)).2,
                (lift_sum_and_filter (negIdx ℓ s₁) (negIdx_inj ℓ s₁) (fun i => -dseq s₁ i) v
                  (sieveConcat_negIdx d ℓ dseq s₁) In0 (pOf t)).2]
            have hz0 : Iz0.filter (fun i => pOf t ∣ (d i).natAbs) = ∅ := by
              ext i; simp only [Iz0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨⟨_, hlt⟩, hdiv⟩; exact ht_avoid i hlt hdiv
            have hn0 : In0.filter (fun i => pOf t ∣ (-dseq s₁ i).natAbs) = ∅ := by
              ext i; simp only [In0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, Int.natAbs_neg]
              rintro ⟨_, hdiv⟩
              exact (hpOf_spec t).2.2.2 s₁ (ne_of_lt hs₁_lt)
                ((mem_dStarSet_iff_dvd hP (hprim s₁).1.1 (pOf t)).mpr ⟨(hpOf_spec t).2.1, i, hdiv⟩)
            rw [hz0, hn0, Finset.sum_empty, Finset.sum_empty, zero_add, add_zero]
            have hfilt_eq : Ip0.filter (fun i => pOf t ∣ (dseq t i).natAbs) =
                Finset.univ.filter fun i : Fin (ℓ t) => i.1 < idx.1 ∧ pOf t ∣ (dseq t i).natAbs := by
              ext i; simp [Ip0]
            rw [hfilt_eq]; exact hq_ndvd
          · -- `PrimeAbsent` for `a < b`
            intro b hab
            set t₂ := tOf b
            have ht_lt : t < t₂ := htOf_mono hab
            have ht₂_avoid : ∀ i : Fin (2 * K), i.1 < (k t₂).1 → ¬ (pOf t₂ ∣ (d i).natAbs) :=
              (Finset.mem_filter.mp (htOf_I₄ b)).2
            refine ⟨fun heq => (hpOf_spec t₂).2.2.2 t (ne_of_lt ht_lt)
              (by rw [hv_i₀] at heq; exact heq ▸ dPrime_mem_dStarSet P (dseq t) idx j₀), fun x hx hdiv => ?_⟩
            rcases Finset.mem_union.mp hx with hzp | hn_
            · rcases Finset.mem_union.mp hzp with hz | hp_
              · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
                dsimp only [v] at hdiv; rw [sieveConcat_zeroIdx] at hdiv
                have hlt1 : i.1 < (k t).1 := (Finset.mem_filter.mp hi).2.2
                have hle2 : (k t).1 ≤ (k t₂).1 := hk_mono ht_lt.le
                exact ht₂_avoid i (lt_of_lt_of_le hlt1 hle2) hdiv
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp_
                dsimp only [v] at hdiv; rw [sieveConcat_posIdx] at hdiv
                exact (hpOf_spec t₂).2.2.2 t (ne_of_lt ht_lt)
                  ((mem_dStarSet_iff_dvd hP (hprim t).1.1 (pOf t₂)).mpr ⟨(hpOf_spec t₂).2.1, i, hdiv⟩)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn_
              dsimp only [v] at hdiv; rw [sieveConcat_negIdx, Int.natAbs_neg] at hdiv
              exact (hpOf_spec t₂).2.2.2 s₁ (ne_of_lt (lt_trans hs₁_lt ht_lt))
                ((mem_dStarSet_iff_dvd hP (hprim s₁).1.1 (pOf t₂)).mpr ⟨(hpOf_spec t₂).2.1, i, hdiv⟩)
        exact ⟨0, fun a => Classical.choose (hdat a),
          fun a => Classical.choose (Classical.choose_spec (hdat a)),
          fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (hdat a))),
          fun a => pOf (tOf a), le_rfl, le_rfl,
          fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a)))).1,
          fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a)))).2.1,
          fun a => (hpOf_spec (tOf a)).2.1,
          fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a)))).2.2.1,
          fun a b hab => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a)))).2.2.2 b hab⟩
      · -- Subcase 3b: `m ≤ I₅.card` (ordered descending)
        let emb := I₅.orderEmbOfFin rfl
        let tOf : Fin m → Fin T := fun a => emb ⟨I₅.card - 1 - a.1, by have := a.2; omega⟩
        have htOf_I₅ : ∀ a : Fin m, tOf a ∈ I₅ := fun a =>
          Finset.orderEmbOfFin_mem I₅ rfl ⟨I₅.card - 1 - a.1, by have := a.2; omega⟩
        have htOf_anti : ∀ {a b : Fin m}, a < b → tOf b < tOf a := fun {a b} hab =>
          emb.strictMono (show I₅.card - 1 - b.1 < I₅.card - 1 - a.1 by have := a.2; have := b.2; omega)
        have hdat : ∀ a : Fin m, ∃ (Iv : Finset (Fin (sieveConcatLen K ℓ))) (iv₀ : Fin (sieveConcatLen K ℓ))
            (j₀ : Fin J'),
            IsUnionOfIntervals 10 Iv ∧ ConstraintHolds P v Iv iv₀ j₀ 0 ∧
            PrimeInvolved P v Iv iv₀ j₀ (pOf (tOf a)) ∧
            ∀ b : Fin m, a < b → PrimeAbsent P v Iv iv₀ j₀ (pOf (tOf b)) := by
          intro a
          set t := tOf a
          have ht_I₅ : t ∈ I₅ := htOf_I₅ a
          have ht_I₂ : t ∈ I₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp ht_I₅).1).1
          have ht_avoid : ∀ i : Fin (2 * K), (k t).1 ≤ i.1 → ¬ (pOf t ∣ (d i).natAbs) := (Finset.mem_filter.mp ht_I₅).2
          obtain ⟨q, idx, _, s₂, _, idx₂, hq_pr, hq_dvd, hq_ndvd, _, hs₂_gt, _, hq₂⟩ := hL13_1 t ht_I₂
          obtain ⟨j₀, hj₀⟩ := (prime_dvd_signed_iff hP ((hprim t).1.1 idx) hq_pr).mp (Int.ofNat_dvd_left.mpr hq_dvd)
          let Iz0 : Finset (Fin (2 * K)) := Finset.univ.filter fun i : Fin (2 * K) => (k t).1 ≤ i.1 ∧ i.1 < (k s₂).1
          let Ip0 : Finset (Fin (ℓ s₂)) := Finset.univ.filter fun i : Fin (ℓ s₂) => i.1 < idx₂.1
          let In0 : Finset (Fin (ℓ t)) := Finset.univ.filter fun i : Fin (ℓ t) => i.1 < idx.1
          let Iz := liftZeroSet ℓ Iz0
          let Ip := liftPosSet (K := K) ℓ s₂ Ip0
          let In_ := liftNegSet (K := K) ℓ t In0
          let Iv := (Iz ∪ Ip) ∪ In_
          let iv₀ := negIdx (K := K) ℓ t idx
          have hv_i₀ : v iv₀ = -dseq t idx := sieveConcat_negIdx d ℓ dseq t idx
          have hd_zp : Disjoint Iz Ip := lift_disjoint_of_blk_lt ℓ (show blkZero T < blkPos s₂ by change 0 < 1 + s₂.1; omega)
            (hzero_rng Iz0) (hpos_rng s₂ Ip0)
          have hd_zn : Disjoint Iz In_ := lift_disjoint_of_blk_lt ℓ (show blkZero T < blkNeg t by change 0 < 1 + T + t.1; omega)
            (hzero_rng Iz0) (hneg_rng t In0)
          have hd_pn : Disjoint Ip In_ := lift_disjoint_of_blk_lt ℓ
            (show blkPos s₂ < blkNeg t by change 1 + s₂.1 < 1 + T + t.1; have := s₂.2; omega)
            (hpos_rng s₂ Ip0) (hneg_rng t In0)
          have hd_zpn : Disjoint (Iz ∪ Ip) In_ := Finset.disjoint_union_left.mpr ⟨hd_zn, hd_pn⟩
          have hIz_int : IsUnionOfIntervals 1 Iz :=
            lift_isUnionOfIntervals (zeroIdx ℓ) (fun _ => rfl)
              (by have := lenOffset_add_le (sieveBlkLen K ℓ) (blkZero T); rw [sieveBlkLen_zero] at this; unfold sieveConcatLen; omega)
              (isUnionOfIntervals_one_interval (k t).1 (k s₂).1 (Nat.le_of_lt_succ (k s₂).2))
          have hIp_int : IsUnionOfIntervals 1 Ip :=
            lift_isUnionOfIntervals (posIdx ℓ s₂) (fun _ => rfl)
              (by have := lenOffset_add_le (sieveBlkLen K ℓ) (blkPos s₂); rw [sieveBlkLen_pos] at this; unfold sieveConcatLen; omega)
              (by have : Ip0 = Finset.univ.filter fun i : Fin (ℓ s₂) => 0 ≤ i.1 ∧ i.1 < idx₂.1 := by ext i; simp [Ip0]
                  rw [this]; exact isUnionOfIntervals_one_interval 0 idx₂.1 idx₂.2.le)
          have hIn_int : IsUnionOfIntervals 1 In_ :=
            lift_isUnionOfIntervals (negIdx ℓ t) (fun _ => rfl)
              (by have := lenOffset_add_le (sieveBlkLen K ℓ) (blkNeg t); rw [sieveBlkLen_neg] at this; unfold sieveConcatLen; omega)
              (by have : In0 = Finset.univ.filter fun i : Fin (ℓ t) => 0 ≤ i.1 ∧ i.1 < idx.1 := by ext i; simp [In0]
                  rw [this]; exact isUnionOfIntervals_one_interval 0 idx.1 idx.2.le)
          refine ⟨Iv, iv₀, j₀,
            isUnionOfIntervals_mono (by decide : 1 + 1 + 1 ≤ 10)
              (isUnionOfIntervals_add (isUnionOfIntervals_add hIz_int hIp_int) hIn_int), ?_, ?_, ?_⟩
          · unfold ConstraintHolds; rw [hv_i₀, dPrime_neg, hj₀, add_zero]
            rw [Finset.sum_union hd_zpn, Finset.sum_union hd_zp]
            dsimp only [Iz, Ip, In_, liftZeroSet, liftPosSet, liftNegSet]
            rw [(lift_sum_and_filter (zeroIdx ℓ) (zeroIdx_inj ℓ) d v (sieveConcat_zeroIdx d ℓ dseq) Iz0 0).1,
                (lift_sum_and_filter (posIdx ℓ s₂) (posIdx_inj ℓ s₂) (dseq s₂) v (sieveConcat_posIdx d ℓ dseq s₂) Ip0 0).1,
                (lift_sum_and_filter (negIdx ℓ t) (negIdx_inj ℓ t) (fun i => -dseq t i) v
                  (sieveConcat_negIdx d ℓ dseq t) In0 0).1,
                Finset.sum_neg_distrib]
            have h1 : (q : ℤ) ∣ (n + partialSum d (k s₂) + partialSum (dseq s₂) idx₂.castSucc) :=
              dvd_trans (Int.ofNat_dvd.mpr hq₂) (((hQ_spec s₂).2.2.2 _).mp (hn_proh s₂) idx₂)
            have h2 : (q : ℤ) ∣ (n + partialSum d (k t) + partialSum (dseq t) idx.castSucc) :=
              dvd_trans (Int.ofNat_dvd.mpr hq_dvd) (((hQ_spec t).2.2.2 _).mp (hn_proh t) idx)
            have hsub := dvd_sub h1 h2
            have hps_d : partialSum d (k s₂) - partialSum d (k t) = ∑ i ∈ Iz0, d i :=
              partialSum_sub_eq_sum d (hk_mono hs₂_gt.le)
            have hps_s2 : partialSum (dseq s₂) idx₂.castSucc = ∑ i ∈ Ip0, dseq s₂ i := rfl
            have hps_t : partialSum (dseq t) idx.castSucc = ∑ i ∈ In0, dseq t i := rfl
            convert hsub using 1; linarith
          · unfold PrimeInvolved; rw [hv_i₀, dPrime_neg, hj₀]
            rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd_zpn),
                Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd_zp)]
            dsimp only [Iz, Ip, In_, liftZeroSet, liftPosSet, liftNegSet]
            rw [(lift_sum_and_filter (zeroIdx ℓ) (zeroIdx_inj ℓ) d v (sieveConcat_zeroIdx d ℓ dseq) Iz0 (pOf t)).2,
                (lift_sum_and_filter (posIdx ℓ s₂) (posIdx_inj ℓ s₂) (dseq s₂) v (sieveConcat_posIdx d ℓ dseq s₂) Ip0 (pOf t)).2,
                (lift_sum_and_filter (negIdx ℓ t) (negIdx_inj ℓ t) (fun i => -dseq t i) v
                  (sieveConcat_negIdx d ℓ dseq t) In0 (pOf t)).2]
            have hz0 : Iz0.filter (fun i => pOf t ∣ (d i).natAbs) = ∅ := by
              ext i; simp only [Iz0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨⟨hle, _⟩, hdiv⟩; exact ht_avoid i hle hdiv
            have hp0 : Ip0.filter (fun i => pOf t ∣ (dseq s₂ i).natAbs) = ∅ := by
              ext i; simp only [Ip0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨_, hdiv⟩
              exact (hpOf_spec t).2.2.2 s₂ (ne_of_gt hs₂_gt)
                ((mem_dStarSet_iff_dvd hP (hprim s₂).1.1 (pOf t)).mpr ⟨(hpOf_spec t).2.1, i, hdiv⟩)
            rw [hz0, hp0, Finset.sum_empty, Finset.sum_empty, zero_add, zero_add, Finset.sum_neg_distrib, dvd_neg]
            have hfilt_eq : In0.filter (fun i => pOf t ∣ (-dseq t i).natAbs) =
                Finset.univ.filter fun i : Fin (ℓ t) => i.1 < idx.1 ∧ pOf t ∣ (dseq t i).natAbs := by
              ext i; simp [In0, Int.natAbs_neg]
            rw [hfilt_eq]; exact hq_ndvd
          · intro b hab
            set t₂ := tOf b
            have ht_gt : t₂ < t := htOf_anti hab
            have ht₂_avoid : ∀ i : Fin (2 * K), (k t₂).1 ≤ i.1 → ¬ (pOf t₂ ∣ (d i).natAbs) :=
              (Finset.mem_filter.mp (htOf_I₅ b)).2
            refine ⟨fun heq => (hpOf_spec t₂).2.2.2 t (ne_of_gt ht_gt)
              (by rw [hv_i₀, dPrime_neg] at heq; exact heq ▸ dPrime_mem_dStarSet P (dseq t) idx j₀),
              fun x hx hdiv => ?_⟩
            rcases Finset.mem_union.mp hx with hzp | hn_
            · rcases Finset.mem_union.mp hzp with hz | hp_
              · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
                dsimp only [v] at hdiv; rw [sieveConcat_zeroIdx] at hdiv
                have hle1 : (k t).1 ≤ i.1 := (Finset.mem_filter.mp hi).2.1
                have hle2 : (k t₂).1 ≤ (k t).1 := hk_mono ht_gt.le
                exact ht₂_avoid i (le_trans hle2 hle1) hdiv
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp_
                dsimp only [v] at hdiv; rw [sieveConcat_posIdx] at hdiv
                exact (hpOf_spec t₂).2.2.2 s₂ (ne_of_gt (lt_trans ht_gt hs₂_gt))
                  ((mem_dStarSet_iff_dvd hP (hprim s₂).1.1 (pOf t₂)).mpr ⟨(hpOf_spec t₂).2.1, i, hdiv⟩)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn_
              dsimp only [v] at hdiv; rw [sieveConcat_negIdx, Int.natAbs_neg] at hdiv
              exact (hpOf_spec t₂).2.2.2 t (ne_of_gt ht_gt)
                ((mem_dStarSet_iff_dvd hP (hprim t).1.1 (pOf t₂)).mpr ⟨(hpOf_spec t₂).2.1, i, hdiv⟩)
        exact ⟨0, fun a => Classical.choose (hdat a),
          fun a => Classical.choose (Classical.choose_spec (hdat a)),
          fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (hdat a))),
          fun a => pOf (tOf a), le_rfl, le_rfl,
          fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a)))).1,
          fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a)))).2.1,
          fun a => (hpOf_spec (tOf a)).2.1,
          fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a)))).2.2.1,
          fun a b hab => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdat a)))).2.2.2 b hab⟩

/-- Concrete non-vacuity witness for `pilatte_lemma_13_6`:
for `K = 1, J' = 1, T = 0`, `sieveConcat ![3, -3] Fin.elim0 Fin.elim0` satisfies a zero-shift
triangular system of `0 / 10 = 0` constraints. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3}
    SatisfiesTriangularSystem P (sieveConcat (K := 1) (T := 0) ![3, -3] Fin.elim0 (fun t => Fin.elim0 t)) (0 / 10) 0 := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3} : Finset ℕ)) (5 / 2) 5 1 := by
    refine ⟨fun _ p hp => ?_, fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
      fun _ => by simp; norm_num⟩
    simp at hp; subst hp; exact ⟨by decide, by norm_num, by norm_num⟩
  have hmem : ∀ i : Fin 2, (![(3 : ℤ), -3] i) ∈ signedPrimeProducts (J' := 1) (fun _ => {3}) := by
    intro i; fin_cases i <;>
      (rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 3, fun _ => by simp, by simp⟩)
  have h3_0 : dPrime (J' := 1) (fun _ => {3}) 3 0 = 3 :=
    ((prime_dvd_natAbs_unique hP (hmem 0) 0).2.2 3 (by simp) (by decide)).symm
  have h3_1 : dPrime (J' := 1) (fun _ => {3}) (-3) 0 = 3 :=
    ((prime_dvd_natAbs_unique hP (hmem 1) 0).2.2 3 (by simp) (by decide)).symm
  have hd : InDSLr (J' := 1) (fun _ => {3}) 2 1 ∅ Finset.univ 1 ![3, -3] := by
    refine ⟨hmem, ?_, ?_, ⟨le_rfl, le_rfl, fun m => by fin_cases m; decide⟩,
      ⟨fun i hi => by fin_cases i; simp at hi, fun _ len hb _ => ⟨fun h => by have := h.2.2.1; omega, fun h => by have := h.2.2.1; omega⟩⟩,
      ⟨fun i hi => by fin_cases i; simp at hi, fun _ len hb _ => ⟨fun h => by have := h.2.2.1; omega, fun h => by have := h.2.2.1; omega⟩⟩,
      fun _ => ⟨fun i => Fin.elim0 i, fun _ len hb _ => ⟨fun h => by have := h.2.2.1; omega, fun h => by have := h.2.2.1; omega⟩⟩⟩
    · ext ⟨i, j⟩; simp only [singleIndices, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_forall]
      fin_cases i <;> fin_cases j
      · exact ⟨(1, 0), by simp [h3_0, h3_1], by decide⟩
      · exact ⟨(0, 0), by simp [h3_0, h3_1], by decide⟩
    · intro i i' j _ _ hlt _
      fin_cases i <;> fin_cases i' <;> fin_cases j
      · exact False.elim (lt_irrefl _ hlt)
      · have hfilt : (Finset.univ.filter fun k : Fin 2 => (0 : ℕ) < k.1 ∧ k.1 < 1) = ∅ := by decide
        rw [hfilt, Finset.sum_empty]; exact dvd_zero _
      · exact False.elim (by simp at hlt)
      · exact False.elim (lt_irrefl _ hlt)
  have hpart : IsPartition3 (∅ : Finset (Fin 2 × Fin 1)) Finset.univ ∅ :=
    ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_right _, by simp⟩
  exact pilatte_lemma_13_6 hP (by norm_num) hpart hd (by simp) Fin.elim0 (fun a => Fin.elim0 a)
    Fin.elim0 (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) 0 (fun t => Fin.elim0 t)

end

end BallotBessel.PilatteWalks
