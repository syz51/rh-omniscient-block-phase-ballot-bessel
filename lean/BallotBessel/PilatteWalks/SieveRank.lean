/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.CombinatorialSieve
import BallotBessel.PilatteWalks.ProhibitedSeq
import BallotBessel.PilatteWalks.SingleLitUnlit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §13.2 (Part 1): `A_{L,d}`, `rank_d`, Lemma 13.4, and Lemma 9.4(1)–(3)

This file formalizes:
- `litElemAP`, `litAP` (`A_{L,d}`), `shiftedProgs` (`𝒴 - b`), `interClosure` (`(𝒴 - b)^∩`),
- `litAP_spec_of_inDSLr`, `shiftedProgs_spec`,
- `nonRedundantFamilies`, `rankD` (Pilatte Definition 13.3), `Xd`, `boundaryXd` (`∂X_d`),
- **Pilatte Lemma 13.4** (`pilatte_lemma_13_4`): representation of `R ∩ A_{L,d}` by `≤ rank_d(R)` progressions,
- **Pilatte Lemma 9.4(1)–(2)** (`pilatte_lemma_9_4_1_2`): bounds on `ω_S(q_R)` and `ω(q_R)`,
- **Pilatte Lemma 9.4(3)** (`pilatte_lemma_9_4_3`): combinatorial sieve decomposition on `Y_L ∩ A_{L,d}`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-- Canonical AP `{n : ℤ | dPrime P (d i) j ∣ n + partialSum d i.succ}` for one lit index `(i, j)`. -/
def litElemAP {J' K : ℕ} (P : Fin J' → Finset ℕ) (d : Fin (2 * K) → ℤ)
    (ij : Fin (2 * K) × Fin J') : ℕ × ℕ :=
  let p := dPrime P (d ij.1) ij.2
  (((-partialSum d ij.1.succ) % (p : ℤ)).toNat, p)

/-- **Pilatte Definition 13.3 (`A_{L,d}`):** Intersection of the lit congruence APs for `Lset`. -/
def litAP {J' K : ℕ} (P : Fin J' → Finset ℕ) (Lset : Finset (Fin (2 * K) × Fin J'))
    (d : Fin (2 * K) → ℤ) : Option (ℕ × ℕ) :=
  interAPFinset (Lset.image (litElemAP P d))

/-- Shifted prohibited progressions `𝒴 - b = {Q - b_i : Q ∈ 𝒴, i ∈ Fin (2K + 1)}`. -/
def shiftedProgs {J' K : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ) (d : Fin (2 * K) → ℤ) :
    Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin (2 * K + 1))).biUnion fun i =>
    (prohibitedProgs P L).image fun Q => apShift Q (partialSum d i)

/-- Intersection closure `(𝒴 - b)^∩`. -/
def interClosure {J' K : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ) (d : Fin (2 * K) → ℤ) :
    Finset (Option (ℕ × ℕ)) :=
  (shiftedProgs P L d).powerset.image interAPFinset

/-- For `d ∈ D_{S,L,r}`, `A_{L,d} = litAP P Lset d` is a nonempty canonical squarefree AP whose
prime divisors are precisely `{d_{ij} : (i, j) ∈ Lset}`. -/
lemma litAP_spec_of_inDSLr {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} {S Lset : Finset (Fin (2 * K) × Fin J')} {r : ℕ}
    {d : Fin (2 * K) → ℤ} (hd : InDSLr P L K S Lset r d) :
    ∃ Q_L : ℕ × ℕ, litAP P Lset d = some Q_L ∧ IsCanonAP Q_L ∧ Squarefree Q_L.2 ∧
      Q_L.2.primeFactors = Lset.image (fun ij => dPrime P (d ij.1) ij.2) ∧
      ∀ n : ℤ, apMem Q_L n ↔
        ∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ (n + partialSum d ij.1.succ) := by
  classical
  have hmem := hd.1
  have hlit_cong := hd.2.2.1
  have hElem_spec : ∀ ij ∈ Lset, IsCanonAP (litElemAP P d ij) ∧ Squarefree (litElemAP P d ij).2 ∧
      ∀ n : ℤ, apMem (litElemAP P d ij) n ↔
        ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ (n + partialSum d ij.1.succ) := by
    intro ij _
    set p := dPrime P (d ij.1) ij.2
    have hp_pr : Nat.Prime p := dPrime_prime hP (hmem ij.1) ij.2
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pr.pos
    have hnn := Int.emod_nonneg (-partialSum d ij.1.succ) hpZ.ne'
    have hlt := Int.emod_lt_of_pos (-partialSum d ij.1.succ) hpZ
    have hcan : IsCanonAP (litElemAP P d ij) := by
      change 0 < p ∧ ((-partialSum d ij.1.succ) % (p : ℤ)).toNat < p
      exact ⟨hp_pr.pos, by omega⟩
    refine ⟨hcan, hp_pr.squarefree, fun n => ?_⟩
    rw [apMem_iff_dvd hcan]; dsimp only [litElemAP]
    rw [Int.toNat_of_nonneg hnn]
    have hrem : (p : ℤ) ∣ (-partialSum d ij.1.succ - (-partialSum d ij.1.succ) % (p : ℤ)) :=
      ⟨(-partialSum d ij.1.succ) / (p : ℤ), by have := Int.mul_ediv_add_emod (-partialSum d ij.1.succ) (p : ℤ); linarith⟩
    constructor
    · intro h; convert dvd_sub h hrem using 1; ring
    · intro h; convert dvd_add h hrem using 1; ring
  let PL := Lset.image (fun ij => dPrime P (d ij.1) ij.2)
  have hPL_pr : ∀ p ∈ PL, Nat.Prime p := by
    intro p hp; obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hp; exact dPrime_prime hP (hmem ij.1) ij.2
  let res : ℕ → ℤ := fun p =>
    if h : ∃ ij ∈ Lset, dPrime P (d ij.1) ij.2 = p then -partialSum d (Classical.choose h).1.succ else 0
  obtain ⟨Q₀, hQ₀_can, _, _, hQ₀_iff⟩ := exists_ap_of_prime_congruences PL hPL_pr res
  have hn₀ : ∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ ((Q₀.1 : ℤ) + partialSum d ij.1.succ) := by
    intro ij hij
    set p := dPrime P (d ij.1) ij.2
    have hp_mem : p ∈ PL := Finset.mem_image_of_mem _ hij
    have hex : ∃ ab ∈ Lset, dPrime P (d ab.1) ab.2 = p := ⟨ij, hij, rfl⟩
    have hdiv := (hQ₀_iff Q₀.1).mp (apMem_self hQ₀_can) p hp_mem
    simp only [res, dite_eq_left hex] at hdiv
    set ab := Classical.choose hex
    have hab_L : ab ∈ Lset := (Classical.choose_spec hex).1
    have hab_p : dPrime P (d ab.1) ab.2 = p := (Classical.choose_spec hex).2
    have hj_eq : ab.2 = ij.2 := by
      have h1 : p ∈ P ab.2 := hab_p ▸ (prime_dvd_natAbs_unique hP (hmem ab.1) ab.2).1
      have h2 : p ∈ P ij.2 := (prime_dvd_natAbs_unique hP (hmem ij.1) ij.2).1
      by_contra hne; exact Finset.disjoint_left.mp (hP.2.1 ab.2 ij.2 hne) h1 h2
    have hdiff : (p : ℤ) ∣ (partialSum d ij.1.succ - partialSum d ab.1.succ) := by
      rcases lt_trichotomy ab.1 ij.1 with hlt | heq | hgt
      · have hps := partialSum_sub_eq_sum d (Fin.succ_le_succ_iff.mpr hlt.le)
        have hpart : (Finset.univ.filter fun k : Fin (2 * K) => ab.1.succ.1 ≤ k.1 ∧ k.1 < ij.1.succ.1) =
            insert ij.1 (Finset.univ.filter fun k : Fin (2 * K) => ab.1.1 < k.1 ∧ k.1 < ij.1.1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.val_succ, Fin.ext_iff]; omega
        have hnot : ij.1 ∉ Finset.univ.filter (fun k : Fin (2 * K) => ab.1.1 < k.1 ∧ k.1 < ij.1.1) := by simp
        rw [hps, hpart, Finset.sum_insert hnot]
        apply dvd_add
        · exact Int.ofNat_dvd_left.mpr (prime_dvd_natAbs_unique hP (hmem ij.1) ij.2).2.1
        · have hab_L' : (ab.1, ij.2) ∈ Lset := hj_eq ▸ hab_L
          have hab_p' : dPrime P (d ab.1) ij.2 = p := hj_eq ▸ hab_p
          have hc := hlit_cong ab.1 ij.1 ij.2 hab_L' hij hlt hab_p'
          rwa [hab_p'] at hc
      · rw [heq, sub_self]; exact dvd_zero _
      · rw [← dvd_neg, neg_sub]
        have hps := partialSum_sub_eq_sum d (Fin.succ_le_succ_iff.mpr hgt.le)
        have hpart : (Finset.univ.filter fun k : Fin (2 * K) => ij.1.succ.1 ≤ k.1 ∧ k.1 < ab.1.succ.1) =
            insert ab.1 (Finset.univ.filter fun k : Fin (2 * K) => ij.1.1 < k.1 ∧ k.1 < ab.1.1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.val_succ, Fin.ext_iff]; omega
        have hnot : ab.1 ∉ Finset.univ.filter (fun k : Fin (2 * K) => ij.1.1 < k.1 ∧ k.1 < ab.1.1) := by simp
        rw [hps, hpart, Finset.sum_insert hnot]
        apply dvd_add
        · exact Int.ofNat_dvd_left.mpr (hab_p ▸ (prime_dvd_natAbs_unique hP (hmem ab.1) ab.2).2.1)
        · have hab_L' : (ab.1, ij.2) ∈ Lset := hj_eq ▸ hab_L
          have hab_p' : dPrime P (d ab.1) ij.2 = p := hj_eq ▸ hab_p
          exact hlit_cong ij.1 ab.1 ij.2 hij hab_L' hgt hab_p'.symm
    have hadd := dvd_add hdiv hdiff
    convert hadd using 1; ring
  have hS_can : ∀ Q ∈ Lset.image (litElemAP P d), IsCanonAP Q := by
    intro Q hQ; obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hQ; exact (hElem_spec ij hij).1
  have hS_sf : ∀ Q ∈ Lset.image (litElemAP P d), Squarefree Q.2 := by
    intro Q hQ; obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hQ; exact (hElem_spec ij hij).2.1
  have hne : litAP P Lset d ≠ none := by
    unfold litAP; rw [ne_eq, interAPFinset_eq_none_iff hS_can]; push Not
    refine ⟨Q₀.1, fun Q hQ => ?_⟩
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hQ
    exact ((hElem_spec ij hij).2.2 Q₀.1).mpr (hn₀ ij hij)
  obtain ⟨Q_L, hQL⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hQL_can, hQL_lcm, hQL_sf_fn, hQL_mem⟩ := interAPFinset_eq_some_spec hS_can hQL
  have hQL_sf : Squarefree Q_L.2 := hQL_sf_fn hS_sf
  refine ⟨Q_L, hQL, hQL_can, hQL_sf, ?_, fun n => ?_⟩
  · ext p; rw [Nat.mem_primeFactors]; simp only [Finset.mem_image]
    constructor
    · rintro ⟨hp_pr, hp_dvd, _⟩
      rw [hQL_lcm] at hp_dvd
      obtain ⟨Q, hQ, hpQ⟩ := natPrime_dvd_finset_lcm hp_pr hp_dvd
      obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hQ
      have hpr := dPrime_prime hP (hmem ij.1) ij.2
      exact ⟨ij, hij, ((Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp hpQ).symm⟩
    · rintro ⟨ij, hij, rfl⟩
      refine ⟨dPrime_prime hP (hmem ij.1) ij.2, ?_, hQL_sf.ne_zero⟩
      rw [hQL_lcm]
      exact Finset.dvd_lcm (Finset.mem_image_of_mem (litElemAP P d) hij)
  · rw [hQL_mem]
    constructor
    · intro h ij hij; exact ((hElem_spec ij hij).2.2 n).mp (h _ (Finset.mem_image_of_mem _ hij))
    · intro h Q hQ; obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hQ
      exact ((hElem_spec ij hij).2.2 n).mpr (h ij hij)

lemma shiftedProgs_spec {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (L : ℕ) (d : Fin (2 * K) → ℤ)
    {Q : ℕ × ℕ} (hQ : Q ∈ shiftedProgs P L d) :
    IsCanonAP Q ∧ Squarefree Q.2 ∧ Q.2.primeFactors.card ≤ J' * L := by
  unfold shiftedProgs at hQ
  obtain ⟨i, _, hQi⟩ := Finset.mem_biUnion.mp hQ
  obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hQi
  obtain ⟨ℓ, hℓ, d', hd', rfl⟩ := (mem_prohibitedProgs_iff P L Q₀).mp hQ₀
  have hℓL : ℓ ≤ L := (Finset.mem_Ioc.mp hℓ).2
  have hd'_mem := (mem_primProhibitedOfLen_iff P L ℓ d').mp hd'
  have hspec := prohibitedAP_spec hP hd'_mem.1 hd'_mem.2.1.2.2.2.2.1
  refine ⟨isCanonAP_apShift hspec.1 _, hspec.2.2.1, ?_⟩
  have hmod : (apShift (prohibitedAP P d') (partialSum d i)).2 = ∏ p ∈ dStarSet P d', p := hspec.2.1
  have hpf_sub : (apShift (prohibitedAP P d') (partialSum d i)).2.primeFactors ⊆ dStarSet P d' := by
    intro p hp
    have ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    rw [hmod] at hp_dvd
    obtain ⟨q, hq, hpq⟩ := natPrime_dvd_finset_prod hp_pr hp_dvd
    have hq_pr := ((mem_dStarSet_iff_dvd hP hd'_mem.1 q).mp hq).1
    rwa [(Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hpq]
  have hstar_card : (dStarSet P d').card ≤ ℓ * J' := by
    unfold dStarSet
    exact le_trans Finset.card_image_le (by simp)
  calc (apShift (prohibitedAP P d') (partialSum d i)).2.primeFactors.card
      ≤ (dStarSet P d').card := Finset.card_le_card hpf_sub
    _ ≤ ℓ * J' := hstar_card
    _ ≤ L * J' := Nat.mul_le_mul_right J' hℓL
    _ = J' * L := Nat.mul_comm L J'

/-- Non-redundant families of progressions in `𝒴 - b` containing `R` (Pilatte Definition 13.3). -/
def nonRedundantFamilies {J' K : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ)
    (Lset : Finset (Fin (2 * K) × Fin J')) (d : Fin (2 * K) → ℤ)
    (R : Option (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) :=
  open Classical in
  (shiftedProgs P L d).powerset.filter fun F =>
    (∀ Q ∈ F, optAPSub R (some Q)) ∧
    ∀ Q ∈ F, ¬ (Q.2 ∣ optAPMod (litAP P Lset d) * ∏ Q' ∈ F.erase Q, Q'.2)

lemma mem_nonRedundantFamilies_iff {J' K : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ)
    (Lset : Finset (Fin (2 * K) × Fin J')) (d : Fin (2 * K) → ℤ)
    (R : Option (ℕ × ℕ)) (F : Finset (ℕ × ℕ)) :
    F ∈ nonRedundantFamilies P L Lset d R ↔
      F ⊆ shiftedProgs P L d ∧
      (∀ Q ∈ F, optAPSub R (some Q)) ∧
      ∀ Q ∈ F, ¬ (Q.2 ∣ optAPMod (litAP P Lset d) * ∏ Q' ∈ F.erase Q, Q'.2) := by
  unfold nonRedundantFamilies
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- **Pilatte Definition 13.3 (`rank_d`):** `⊤` if `R ∩ A_{L,d} = ∅`, else the maximum size of a
non-redundant family `F ⊆ 𝒴 - b` containing `R`. -/
def rankD {J' K : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ)
    (Lset : Finset (Fin (2 * K) × Fin J')) (d : Fin (2 * K) → ℤ)
    (R : Option (ℕ × ℕ)) : WithTop ℕ :=
  if optAPInter R (litAP P Lset d) = none then ⊤
  else ((nonRedundantFamilies P L Lset d R).sup Finset.card : ℕ)

/-- **Pilatte Lemma 9.4 (`X_d`):** `{R ∈ (𝒴 - b)^∩ : rank_d(R) < T_cut}`. -/
def Xd {J' K : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ)
    (Lset : Finset (Fin (2 * K) × Fin J')) (d : Fin (2 * K) → ℤ) (T_cut : ℕ) :
    Finset (Option (ℕ × ℕ)) :=
  open Classical in
  (interClosure P L d).filter fun R => rankD P L Lset d R < (T_cut : WithTop ℕ)

lemma mem_Xd_iff {J' K : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ)
    (Lset : Finset (Fin (2 * K) × Fin J')) (d : Fin (2 * K) → ℤ) (T_cut : ℕ)
    (R : Option (ℕ × ℕ)) :
    R ∈ Xd P L Lset d T_cut ↔ R ∈ interClosure P L d ∧ rankD P L Lset d R < (T_cut : WithTop ℕ) := by
  unfold Xd; simp only [Finset.mem_filter]

/-- **Pilatte Lemma 9.4 (`∂X_d`):** Boundary of `X_d` in `(𝒴 - b)^∩`. -/
def boundaryXd {J' K : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ)
    (Lset : Finset (Fin (2 * K) × Fin J')) (d : Fin (2 * K) → ℤ) (T_cut : ℕ) :
    Finset (Option (ℕ × ℕ)) :=
  sieveBoundary (shiftedProgs P L d) (Xd P L Lset d T_cut)

lemma rankD_anti {J' K : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ)
    (Lset : Finset (Fin (2 * K) × Fin J')) (d : Fin (2 * K) → ℤ)
    {R₁ R₂ : Option (ℕ × ℕ)}
    (h1 : ∀ Q, R₁ = some Q → IsCanonAP Q) (h2 : ∀ Q, R₂ = some Q → IsCanonAP Q)
    (hL : ∀ Q, litAP P Lset d = some Q → IsCanonAP Q)
    (hsub : optAPSub R₁ R₂) :
    rankD P L Lset d R₂ ≤ rankD P L Lset d R₁ := by
  unfold rankD
  split_ifs with h2n h1n h1n
  · exact le_rfl
  · exfalso
    obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp h1n
    have hQcan : IsCanonAP Q := by
      cases R₁ with
      | none => simp [optAPInter] at hQ
      | some Q₁ =>
        cases hL' : litAP P Lset d with
        | none => rw [hL'] at hQ; simp [optAPInter] at hQ
        | some QL =>
          rw [hL'] at hQ; exact (apInter_eq_some_spec (h1 Q₁ rfl) (hL QL hL') hQ).1
    have hm1 : optAPMem (optAPInter R₁ (litAP P Lset d)) Q.1 := by rw [hQ]; exact apMem_self hQcan
    have hm2 : optAPMem (optAPInter R₂ (litAP P Lset d)) Q.1 := by
      rw [optAPInter_mem_iff h2 hL]
      rw [optAPInter_mem_iff h1 hL] at hm1
      exact ⟨hsub Q.1 hm1.1, hm1.2⟩
    rw [h2n] at hm2; exact hm2
  · exact le_top
  · norm_cast
    apply Finset.sup_mono
    intro F hF
    rw [mem_nonRedundantFamilies_iff] at hF ⊢
    exact ⟨hF.1, fun Q hQ n hn => hF.2.1 Q hQ n (hsub n hn), hF.2.2⟩

/-- **Pilatte Lemma 13.4:** If `R ∈ (𝒴 - b)^∩` has `rank_d(R) = T < ⊤`, there exists a non-redundant
subset `I₀ ⊆ 𝒴 - b` with `I₀.card ≤ T` such that `R ∩ A_{L,d} = (⋂_{Q ∈ I₀} Q) ∩ A_{L,d}`. -/
theorem pilatte_lemma_13_4 {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} {S Lset : Finset (Fin (2 * K) × Fin J')} {r : ℕ}
    {d : Fin (2 * K) → ℤ} (hd : InDSLr P L K S Lset r d)
    {R : Option (ℕ × ℕ)} (hR_mem : R ∈ interClosure P L d)
    {T : ℕ} (hrank : rankD P L Lset d R = (T : WithTop ℕ)) :
    ∃ I₀ ⊆ shiftedProgs P L d, I₀.card ≤ T ∧
      optAPInter (interAPFinset I₀) (litAP P Lset d) = optAPInter R (litAP P Lset d) ∧
      optAPInter R (litAP P Lset d) ≠ none := by
  classical
  obtain ⟨Q_L, hQL, hQL_can, hQL_sf, _, _⟩ := litAP_spec_of_inDSLr hP hd
  have hY_spec : ∀ Q ∈ shiftedProgs P L d, IsCanonAP Q ∧ Squarefree Q.2 := fun Q hQ =>
    ⟨(shiftedProgs_spec hP L d hQ).1, (shiftedProgs_spec hP L d hQ).2.1⟩
  have hne : optAPInter R (litAP P Lset d) ≠ none := by
    intro h0; unfold rankD at hrank; rw [ite_eq_left h0] at hrank; exact WithTop.top_ne_coe hrank
  obtain ⟨S₀, hS₀Y, hS₀R⟩ := Finset.mem_image.mp hR_mem
  have hS₀Y' := Finset.mem_powerset.mp hS₀Y
  let valid := S₀.powerset.filter fun I =>
    optAPInter (interAPFinset I) (litAP P Lset d) = optAPInter R (litAP P Lset d)
  have hval_ne : valid.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, by rw [hS₀R]⟩⟩
  obtain ⟨I₀, hI₀_mem, hI₀_min⟩ := Finset.exists_min_image valid Finset.card hval_ne
  have hI₀_sub_S₀ : I₀ ⊆ S₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hI₀_mem).1
  have hI₀_eq : optAPInter (interAPFinset I₀) (litAP P Lset d) = optAPInter R (litAP P Lset d) :=
    (Finset.mem_filter.mp hI₀_mem).2
  have hI₀_Y : I₀ ⊆ shiftedProgs P L d := hI₀_sub_S₀.trans hS₀Y'
  have hI₀_nr : I₀ ∈ nonRedundantFamilies P L Lset d R := by
    rw [mem_nonRedundantFamilies_iff]
    refine ⟨hI₀_Y, ?_, ?_⟩
    · intro Q hQ n hn
      rw [← hS₀R, optAPMem_interAPFinset_iff fun A hA => (hY_spec A (hS₀Y' hA)).1] at hn
      exact hn Q (hI₀_sub_S₀ hQ)
    · intro Q₀ hQ₀ hdvd
      let I₁ := I₀.erase Q₀
      have hI₁_Y : I₁ ⊆ shiftedProgs P L d := (Finset.erase_subset Q₀ I₀).trans hI₀_Y
      have hI₁_can : ∀ A ∈ I₁, IsCanonAP A := fun A hA => (hY_spec A (hI₁_Y hA)).1
      have hI₀_can : ∀ A ∈ I₀, IsCanonAP A := fun A hA => (hY_spec A (hI₀_Y hA)).1
      have hQL_opt : ∀ Q, litAP P Lset d = some Q → IsCanonAP Q := fun Q h => by
        rw [hQL] at h; injection h with h'; exact h' ▸ hQL_can
      obtain ⟨M₀, hM₀⟩ := Option.ne_none_iff_exists'.mp (hI₀_eq.symm ▸ hne)
      obtain ⟨A₀, hA₀⟩ : ∃ A₀, interAPFinset I₀ = some A₀ := by
        cases h : interAPFinset I₀ with
        | none => rw [h] at hM₀; simp [optAPInter] at hM₀
        | some A₀ => exact ⟨A₀, rfl⟩
      obtain ⟨hA₀_can, hA₀_lcm, hA₀_sf_fn, hA₀_mem⟩ := interAPFinset_eq_some_spec hI₀_can hA₀
      rw [hA₀, hQL] at hM₀
      obtain ⟨hM₀_can, hM₀_mod, hM₀_mem⟩ := apInter_eq_some_spec hA₀_can hQL_can hM₀
      have hM₁_ne : optAPInter (interAPFinset I₁) (litAP P Lset d) ≠ none := by
        intro h0
        have hm := (hM₀_mem M₀.1).mp (apMem_self hM₀_can)
        have hm1 : optAPMem (optAPInter (interAPFinset I₁) (litAP P Lset d)) M₀.1 := by
          rw [optAPInter_mem_iff (fun Q h => (interAPFinset_eq_some_spec hI₁_can h).1) hQL_opt,
            optAPMem_interAPFinset_iff hI₁_can, hQL]
          exact ⟨fun A hA => (hA₀_mem M₀.1).mp hm.1 A (Finset.mem_erase.mp hA).2, hm.2⟩
        rw [h0] at hm1; exact hm1
      obtain ⟨M₁, hM₁⟩ := Option.ne_none_iff_exists'.mp hM₁_ne
      obtain ⟨A₁, hA₁⟩ : ∃ A₁, interAPFinset I₁ = some A₁ := by
        cases h : interAPFinset I₁ with
        | none => rw [h] at hM₁; simp [optAPInter] at hM₁
        | some A₁ => exact ⟨A₁, rfl⟩
      obtain ⟨hA₁_can, hA₁_lcm, hA₁_sf_fn, hA₁_mem⟩ := interAPFinset_eq_some_spec hI₁_can hA₁
      rw [hA₁, hQL] at hM₁
      obtain ⟨hM₁_can, hM₁_mod, hM₁_mem⟩ := apInter_eq_some_spec hA₁_can hQL_can hM₁
      have hM₀_sf : Squarefree M₀.2 := apInter_squarefree hA₀_can hQL_can
        (hA₀_sf_fn fun A hA => (hY_spec A (hI₀_Y hA)).2) hQL_sf hM₀
      have hM₁_sf : Squarefree M₁.2 := apInter_squarefree hA₁_can hQL_can
        (hA₁_sf_fn fun A hA => (hY_spec A (hI₁_Y hA)).2) hQL_sf hM₁
      have hsub_M : ∀ n, apMem M₀ n → apMem M₁ n := fun n hn => by
        have h := (hM₀_mem n).mp hn
        exact (hM₁_mem n).mpr ⟨(hA₁_mem n).mpr fun A hA => (hA₀_mem n).mp h.1 A (Finset.mem_erase.mp hA).2, h.2⟩
      have hM₁_dvd_M₀ : M₁.2 ∣ M₀.2 := ((ap_subset_iff hM₀_can hM₁_can).mp hsub_M).1
      have hM₀_dvd_M₁ : M₀.2 ∣ M₁.2 := by
        rw [← Nat.prod_primeFactors_of_squarefree hM₀_sf, ← Nat.prod_primeFactors_of_squarefree hM₁_sf]
        apply Finset.prod_dvd_prod_of_subset _ _ id
        intro p hp
        have ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
        refine Nat.mem_primeFactors.mpr ⟨hp_pr, ?_, hM₁_sf.ne_zero⟩
        rw [hM₀_mod] at hp_dvd
        rcases (natPrime_dvd_lcm_iff hp_pr).mp hp_dvd with hpA₀ | hpQL
        · rw [hA₀_lcm, ← Finset.insert_erase hQ₀, Finset.lcm_insert] at hpA₀
          rcases (natPrime_dvd_lcm_iff hp_pr).mp hpA₀ with hpQ₀ | hpI₁
          · rw [hQL] at hdvd; dsimp only [optAPMod] at hdvd
            have hp_prod : p ∣ Q_L.2 * ∏ Q' ∈ I₁, Q'.2 := dvd_trans hpQ₀ hdvd
            rcases hp_pr.dvd_mul.mp hp_prod with h1 | h2
            · exact dvd_trans h1 (hM₁_mod ▸ Nat.dvd_lcm_right _ _)
            · obtain ⟨Q', hQ'I₁, hpQ'⟩ := natPrime_dvd_finset_prod hp_pr h2
              exact dvd_trans hpQ' (dvd_trans (hA₁_lcm ▸ Finset.dvd_lcm hQ'I₁) (hM₁_mod ▸ Nat.dvd_lcm_left _ _))
          · exact dvd_trans hpI₁ (hM₁_mod ▸ hA₁_lcm ▸ Nat.dvd_lcm_left _ _)
        · exact dvd_trans hpQL (hM₁_mod ▸ Nat.dvd_lcm_right _ _)
      have hM_eq : M₁ = M₀ := ap_eq_of_superset_mod_eq hM₀_can hM₁_can hM₀_can hsub_M (fun _ h => h)
        (Nat.dvd_antisymm hM₁_dvd_M₀ hM₀_dvd_M₁)
      have hI₁_val : I₁ ∈ valid := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset Q₀ I₀).trans hI₀_sub_S₀), by
          rw [hA₁, hQL, hM₁, hM_eq, ← hM₀, ← hA₀, ← hQL, hI₀_eq]⟩
      have hle := hI₀_min I₁ hI₁_val
      have hlt : I₁.card < I₀.card := Finset.card_erase_lt_of_mem hQ₀
      omega
  have hcard_le : I₀.card ≤ T := by
    unfold rankD at hrank
    rw [ite_eq_right hne] at hrank
    have hT_eq : (nonRedundantFamilies P L Lset d R).sup Finset.card = T := WithTop.coe_eq_coe.mp hrank
    rw [← hT_eq]
    exact Finset.le_sup (f := Finset.card) hI₀_nr
  exact ⟨I₀, hI₀_Y, hcard_le, hI₀_eq, hne⟩

/-- **Pilatte Lemma 9.4(1) & (2):** For `R = some Q ∈ (𝒴 - b)^∩` with `rank_d(R) = T < ⊤`:
(1) `|{p ∈ Q.2.primeFactors | p ∈ d_S}| ≤ J' * L * T`;
(2) `ω(Q.2) ≤ 2 * K * J' + J' * L * T`. -/
theorem pilatte_lemma_9_4_1_2 {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} {S Lset : Finset (Fin (2 * K) × Fin J')} {r : ℕ}
    (hSL_disj : Disjoint S Lset)
    {d : Fin (2 * K) → ℤ} (hd : InDSLr P L K S Lset r d)
    {Q : ℕ × ℕ} (hR_mem : some Q ∈ interClosure P L d)
    {T : ℕ} (hrank : rankD P L Lset d (some Q) = (T : WithTop ℕ)) :
    (Q.2.primeFactors.filter (fun p => p ∈ S.image (fun ij => dPrime P (d ij.1) ij.2))).card ≤ J' * L * T ∧
    Q.2.primeFactors.card ≤ 2 * K * J' + J' * L * T := by
  classical
  obtain ⟨Q_L, hQL, hQL_can, hQL_sf, hQL_pf, _⟩ := litAP_spec_of_inDSLr hP hd
  obtain ⟨I₀, hI₀_Y, hI₀_card, hI₀_eq, hne⟩ := pilatte_lemma_13_4 hP hd hR_mem hrank
  obtain ⟨S₀, hS₀Y, hS₀Q⟩ := Finset.mem_image.mp hR_mem
  have hQ_spec := interAPFinset_eq_some_spec (fun A hA => (shiftedProgs_spec hP L d (Finset.mem_powerset.mp hS₀Y hA)).1) hS₀Q
  obtain ⟨M, hM⟩ := Option.ne_none_iff_exists'.mp hne
  have hM_left : apInter Q Q_L = some M := by rw [hQL] at hM; exact hM
  obtain ⟨_, hM_mod, _⟩ := apInter_eq_some_spec hQ_spec.1 hQL_can hM_left
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, interAPFinset I₀ = some A₀ := by
    cases h : interAPFinset I₀ with
    | none => rw [h] at hI₀_eq; simp [optAPInter] at hI₀_eq; exact False.elim (hne hI₀_eq.symm)
    | some A₀ => exact ⟨A₀, rfl⟩
  have hA₀_spec := interAPFinset_eq_some_spec (fun A hA => (shiftedProgs_spec hP L d (hI₀_Y hA)).1) hA₀
  have hM_right : apInter A₀ Q_L = some M := by rw [← hM, ← hI₀_eq, hA₀, hQL]; rfl
  obtain ⟨_, hM_mod2, _⟩ := apInter_eq_some_spec hA₀_spec.1 hQL_can hM_right
  have hQ_pf_sub : Q.2.primeFactors ⊆ Q_L.2.primeFactors ∪ I₀.biUnion (fun B => B.2.primeFactors) := by
    intro p hp
    have ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp_M : p ∣ M.2 := dvd_trans hp_dvd (hM_mod ▸ Nat.dvd_lcm_left _ _)
    rw [hM_mod2] at hp_M
    rcases (natPrime_dvd_lcm_iff hp_pr).mp hp_M with hpA₀ | hpQL
    · rw [Finset.mem_union]; right
      rw [hA₀_spec.2.1] at hpA₀
      obtain ⟨B, hBI₀, hpB⟩ := natPrime_dvd_finset_lcm hp_pr hpA₀
      exact Finset.mem_biUnion.mpr ⟨B, hBI₀, Nat.mem_primeFactors.mpr
        ⟨hp_pr, hpB, (shiftedProgs_spec hP L d (hI₀_Y hBI₀)).2.1.ne_zero⟩⟩
    · rw [Finset.mem_union]; left
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpQL, hQL_sf.ne_zero⟩
  have hI₀_pf_card : (I₀.biUnion (fun B => B.2.primeFactors)).card ≤ J' * L * T := by
    calc (I₀.biUnion (fun B => B.2.primeFactors)).card
        ≤ ∑ B ∈ I₀, B.2.primeFactors.card := Finset.card_biUnion_le
      _ ≤ ∑ _B ∈ I₀, (J' * L) := Finset.sum_le_sum fun B hB => (shiftedProgs_spec hP L d (hI₀_Y hB)).2.2
      _ = I₀.card * (J' * L) := by simp
      _ ≤ T * (J' * L) := Nat.mul_le_mul_right _ hI₀_card
      _ = J' * L * T := Nat.mul_comm _ _
  constructor
  · have hsub1 : Q.2.primeFactors.filter (fun p => p ∈ S.image (fun ij => dPrime P (d ij.1) ij.2)) ⊆
        I₀.biUnion (fun B => B.2.primeFactors) := by
      intro p hp
      obtain ⟨hpQ, hpS⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_union.mp (hQ_pf_sub hpQ) with hpL | hpI
      · exfalso
        rw [hQL_pf] at hpL
        obtain ⟨ijL, hijL, hpeqL⟩ := Finset.mem_image.mp hpL
        obtain ⟨ijS, hijS, hpeqS⟩ := Finset.mem_image.mp hpS
        have hijS_s : ijS ∈ singleIndices P d := hd.2.1.symm ▸ hijS
        have heq_idx := (Finset.mem_filter.mp hijS_s).2 ijL (hpeqL.trans hpeqS.symm)
        exact Finset.disjoint_left.mp hSL_disj hijS (heq_idx ▸ hijL)
      · exact hpI
    exact le_trans (Finset.card_le_card hsub1) hI₀_pf_card
  · have hQL_card : Q_L.2.primeFactors.card ≤ 2 * K * J' := by
      rw [hQL_pf]
      exact le_trans Finset.card_image_le (le_trans (Finset.card_le_univ _) (by simp))
    calc Q.2.primeFactors.card
        ≤ (Q_L.2.primeFactors ∪ I₀.biUnion (fun B => B.2.primeFactors)).card := Finset.card_le_card hQ_pf_sub
      _ ≤ Q_L.2.primeFactors.card + (I₀.biUnion (fun B => B.2.primeFactors)).card := Finset.card_union_le _ _
      _ ≤ 2 * K * J' + J' * L * T := Nat.add_le_add hQL_card hI₀_pf_card

/-- **Pilatte Lemma 9.4(3) (Combinatorial sieve decomposition on `Y_L` and `A_{L,d}`):**
For `d ∈ D_{S,L,r}`, `1 ≤ T_cut`, and any `n : ℤ` with `n ∈ A_{L,d}`:
`|(1_{∀ i, n + b_i ∈ Y_L}) - ∑_{some Q ∈ X_d} c_{Q,d} 1_{n ∈ Q}| ≤ ∑_{some Q ∈ ∂X_d, Q ∩ A_{L,d} ≠ ∅} 3^{ω(Q.2)} 1_{n ∈ Q}`. -/
theorem pilatte_lemma_9_4_3 {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} {S Lset : Finset (Fin (2 * K) × Fin J')} {r : ℕ}
    {d : Fin (2 * K) → ℤ} (hd : InDSLr P L K S Lset r d)
    {T_cut : ℕ} (hT : 1 ≤ T_cut) (n : ℤ)
    (hnL : ∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ (n + partialSum d ij.1.succ)) :
    |(if ∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L then (1 : ℝ) else 0) -
      (∑ R ∈ Xd P L Lset d T_cut, match R with
        | none => 0
        | some Q => sieveCoeff (shiftedProgs P L d) Q * (if apMem Q n then 1 else 0))| ≤
    ∑ R ∈ (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none),
      match R with
        | none => 0
        | some Q => (3 : ℝ) ^ Q.2.primeFactors.card * (if apMem Q n then 1 else 0) := by
  classical
  obtain ⟨Q_L, hQL, hQL_can, _, _, hQL_mem⟩ := litAP_spec_of_inDSLr hP hd
  have hY : ∀ Q ∈ shiftedProgs P L d, IsCanonAP Q ∧ Squarefree Q.2 := fun Q hQ =>
    ⟨(shiftedProgs_spec hP L d hQ).1, (shiftedProgs_spec hP L d hQ).2.1⟩
  have hX_sub : Xd P L Lset d T_cut ⊆ (shiftedProgs P L d).powerset.image interAPFinset :=
    fun R hR => (mem_Xd_iff P L Lset d T_cut R).mp hR |>.1
  have huniv_rank : rankD P L Lset d (some apUniv) = (0 : WithTop ℕ) := by
    unfold rankD
    have hne : optAPInter (some apUniv) (litAP P Lset d) ≠ none := by
      rw [hQL]; simp only [optAPInter]; rw [ne_eq, apInter_eq_none_iff isCanonAP_apUniv hQL_can]
      push Not; exact ⟨Q_L.1, apMem_apUniv _, apMem_self hQL_can⟩
    rw [ite_eq_right hne]; norm_cast
    apply Nat.eq_zero_of_le_zero
    rw [Finset.sup_le_iff]; intro F hF
    rw [mem_nonRedundantFamilies_iff] at hF
    by_cases hFe : F = ∅
    · simp [hFe]
    · exfalso
      obtain ⟨Q, hQF⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
      have hQcan := (hY Q (hF.1 hQF)).1
      have hQ1 : Q.2 = 1 := Nat.dvd_one.mp ((ap_subset_iff isCanonAP_apUniv hQcan).mp (hF.2.1 Q hQF)).1
      exact hF.2.2 Q hQF (hQ1 ▸ one_dvd _)
  have hX_ne : (Xd P L Lset d T_cut).Nonempty := by
    refine ⟨some apUniv, (mem_Xd_iff P L Lset d T_cut _).mpr ⟨Finset.mem_image.mpr
      ⟨∅, Finset.empty_mem_powerset _, interAPFinset_empty⟩, ?_⟩⟩
    rw [huniv_rank]; exact WithTop.coe_lt_coe.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hX_up : ∀ R ∈ Xd P L Lset d T_cut, ∀ R' ∈ (shiftedProgs P L d).powerset.image interAPFinset,
      optAPSub R R' → R' ∈ Xd P L Lset d T_cut := by
    intro R hR R' hR' hsub
    rw [mem_Xd_iff] at hR ⊢
    refine ⟨hR', lt_of_le_of_lt ?_ hR.2⟩
    apply rankD_anti P L Lset d
    · intro Q hQ; obtain ⟨S', hS', hIQ⟩ := Finset.mem_image.mp hR.1
      exact (interAPFinset_eq_some_spec (fun A hA => (hY A (Finset.mem_powerset.mp hS' hA)).1) (hIQ.trans hQ)).1
    · intro Q hQ; obtain ⟨S', hS', hIQ⟩ := Finset.mem_image.mp hR'
      exact (interAPFinset_eq_some_spec (fun A hA => (hY A (Finset.mem_powerset.mp hS' hA)).1) (hIQ.trans hQ)).1
    · intro Q hQ; rw [hQL] at hQ; injection hQ with h'; exact h' ▸ hQL_can
    · exact hsub
  have hYL_iff : (∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L) ↔
      (∀ Q ∈ shiftedProgs P L d, ¬ apMem Q n) := by
    constructor
    · intro hall Q hQ hmem
      obtain ⟨i, _, hQi⟩ := Finset.mem_biUnion.mp hQ
      obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hQi
      obtain ⟨ℓ, _, d', hd', rfl⟩ := (mem_prohibitedProgs_iff P L Q₀).mp hQ₀
      have hcan := (prohibitedAP_spec hP ((mem_primProhibitedOfLen_iff P L ℓ d').mp hd').1
        ((mem_primProhibitedOfLen_iff P L ℓ d').mp hd').2.1.2.2.2.2.1).1
      exact hall i (prohibitedAP P d') hQ₀ ((apMem_apShift_iff hcan (partialSum d i) n).mp hmem)
    · intro hall i Q₀ hQ₀ hmem
      obtain ⟨ℓ, _, d', hd', rfl⟩ := (mem_prohibitedProgs_iff P L Q₀).mp hQ₀
      have hcan := (prohibitedAP_spec hP ((mem_primProhibitedOfLen_iff P L ℓ d').mp hd').1
        ((mem_primProhibitedOfLen_iff P L ℓ d').mp hd').2.1.2.2.2.2.1).1
      exact hall (apShift (prohibitedAP P d') (partialSum d i))
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hQ₀⟩)
        ((apMem_apShift_iff hcan (partialSum d i) n).mpr hmem)
  have hB3 := pilatte_prop_B_3 hY (Xd P L Lset d T_cut) hX_sub hX_ne hX_up n
  rw [if_congr hYL_iff rfl rfl]
  refine le_trans hB3 (le_of_eq ?_)
  symm; apply Finset.sum_subset (Finset.filter_subset _ _)
  intro R hR hRnot
  cases R with
  | none => rfl
  | some Q =>
    dsimp only
    have hdisj : optAPInter (some Q) (litAP P Lset d) = none := by
      by_contra hne; exact hRnot (Finset.mem_filter.mpr ⟨hR, hne⟩)
    have hQcan : IsCanonAP Q := by
      obtain ⟨S', hS', hIQ⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR).1
      exact (interAPFinset_eq_some_spec (fun A hA => (hY A (Finset.mem_powerset.mp hS' hA)).1) hIQ).1
    have hnot : ¬ apMem Q n := fun hQn => by
      rw [hQL] at hdisj
      exact (apInter_eq_none_iff hQcan hQL_can).mp hdisj n ⟨hQn, (hQL_mem n).mpr hnL⟩
    rw [ite_eq_right hnot, mul_zero]

/-- Concrete non-vacuity witness for `pilatte_lemma_9_4_3`:
for `K = 1, J' = 1, P = {3}, L = 2` (so `𝒴 = ∅`), `d = (3, -3) ∈ D_{∅, univ, 1}` gives exact
agreement `|1 - 1| ≤ 0` on `n = 0`. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3}
    let d : Fin (2 * 1) → ℤ := ![3, -3]
    |(if ∀ i : Fin (2 * 1 + 1), (0 : ℤ) + partialSum d i ∈ typicalSetYL P 2 then (1 : ℝ) else 0) -
      (∑ R ∈ Xd P 2 Finset.univ d 1, match R with
        | none => 0
        | some Q => sieveCoeff (shiftedProgs P 2 d) Q * (if apMem Q 0 then 1 else 0))| ≤
    ∑ R ∈ (boundaryXd P 2 Finset.univ d 1).filter (fun R => optAPInter R (litAP P Finset.univ d) ≠ none),
      match R with
        | none => 0
        | some Q => (3 : ℝ) ^ Q.2.primeFactors.card * (if apMem Q 0 then 1 else 0) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3} : Finset ℕ)) 2 5 1 := by
    refine ⟨fun _ p hp => ?_, fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
      fun _ => by simp; norm_num⟩
    simp at hp; subst hp; exact ⟨by decide, by norm_num, by norm_num⟩
  have hmem : ∀ i : Fin 2, (![(3 : ℤ), -3] i) ∈ signedPrimeProducts (J' := 1) (fun _ => {3}) := by
    intro i; fin_cases i
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 3, fun _ => by simp, by simp⟩
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 3, fun _ => by simp, by simp⟩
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
  exact pilatte_lemma_9_4_3 hP hd le_rfl 0 (by
    intro ⟨i, j⟩ _; fin_cases i <;> fin_cases j
    · have hps1 : partialSum (![(3 : ℤ), -3]) 1 = 3 := by decide
      simp [h3_0, hps1]
    · have hps2 : partialSum (![(3 : ℤ), -3]) 2 = 0 := by decide
      simp [h3_1, hps2])

end

end BallotBessel.PilatteWalks
