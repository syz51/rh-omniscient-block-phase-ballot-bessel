/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.PilatteWalks.SieveTemplateCount
import BallotBessel.PilatteWalks.SieveTriangular
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Pilatte §13.2: Sieve Remainder Term Bound (Lemma 9.4(4))

This module completes **Pilatte Lemma 9.4(4)** (`arXiv:2310.19357`, §13.2):
for `S ⊔ Lset ⊔ U = Fin (2 * K) × Fin J'` with `10 * U.card ≤ T_cut`, `1 ≤ T_cut`, and `L < H₀`,
we prove an explicit pure-Mathlib upper bound on the boundary sieve sum
$$
  \sum_{d \in D_{S, L, r}}
    \sum_{\substack{R \in \partial X_d \\ R \cap A_{L, d} \neq \emptyset}}
      \prod_{p \mid q_R d_*} \frac{1}{p}.
$$

## Proof Architecture
1. Every `R = some Q ∈ ∂X_d` with `R ∩ A_{L,d} ≠ ∅` satisfies `T_cut ≤ rankD d R < ⊤`, so it
   admits a non-redundant `T_cut`-element family `F₀ ⊆ shiftedProgs P L d` containing `R`.
2. Sorting `F₀` by its walk shift indices `k : Fin T_cut → Fin (2 * K + 1)` (`Monotone k`) yields
   primitive prohibited sequences `(dseq t)_{t < T_cut}` whose concatenation
   `v = sieveConcat d ℓ dseq` satisfies `SatisfiesTriangularSystem P v (T_cut / 10) 0` by
   `pilatte_lemma_13_6`, with `dStarSet P v ⊆ Q.2.primeFactors ∪ dStarSet P d`.
3. Splitting `∏_{p ∈ Q.2.primeFactors ∪ dStarSet P d} 1/p = (∏_{p ∈ dStarSet P v} 1/p) *
   (∏_{p ∈ Q.2.primeFactors \ dStarSet P v} 1/p)`, the inner sum over `R ∈ ∂X_d` is controlled by
   `pilatte_lemma_13_5`, and the outer sum over `v` is controlled by `pilatte_lemma_11_6` (and
   `pilatte_lemma_11_6_sqrt`).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

noncomputable section

private lemma card_dStarSet_le {J' R : ℕ} (P : Fin J' → Finset ℕ) (u : Fin R → ℤ) :
    (dStarSet P u).card ≤ R * J' := by
  unfold dStarSet
  calc (Finset.univ.image fun ij : Fin R × Fin J' => dPrime P (u ij.1) ij.2).card
      ≤ (Finset.univ : Finset (Fin R × Fin J')).card := Finset.card_image_le
    _ = R * J' := by simp [Fintype.card_prod]

private lemma prod_inv_split_of_subset {A B : Finset ℕ} (hsub : B ⊆ A) :
    ∏ p ∈ A, (1 / (p : ℝ)) =
      (∏ p ∈ B, (1 / (p : ℝ))) * (∏ p ∈ A \ B, (1 / (p : ℝ))) := by
  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]

private lemma sdiff_union_eq_sdiff_of_subset {A B C : Finset ℕ} (hBA : B ⊆ A) :
    (C ∪ B) \ A = C \ A := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨hCB, hpA⟩ => ⟨hCB.resolve_right (fun hpB => hpA (hBA hpB)), hpA⟩,
    fun ⟨hpC, hpA⟩ => ⟨Or.inl hpC, hpA⟩⟩

private lemma prod_inv_nonneg (A : Finset ℕ) :
    0 ≤ ∏ p ∈ A, (1 / (p : ℝ)) :=
  Finset.prod_nonneg fun p _ => by positivity

private lemma lemma_11_6_rhs_mono {J' T : ℕ} {H₀ H V : ℝ}
    (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H) {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    (2 : ℝ) ^ R₁ * ((R₁ * J' : ℕ) : ℝ) ^ (R₁ * J') *
      ((((R₁ + 1 : ℕ) : ℝ) ^ 20 * ((R₁ * J' : ℕ) : ℝ) ^ 2) ^ T) *
      ((2 * 0 + 1 : ℕ) : ℝ) * (max 1 V) ^ (R₁ * J') * ((2 + Real.log H) / H₀) ^ T ≤
    (2 : ℝ) ^ R₂ * ((R₂ * J' : ℕ) : ℝ) ^ (R₂ * J') *
      ((((R₂ + 1 : ℕ) : ℝ) ^ 20 * ((R₂ * J' : ℕ) : ℝ) ^ 2) ^ T) *
      (max 1 V) ^ (R₂ * J') * ((2 + Real.log H) / H₀) ^ T := by
  have hlog : 0 ≤ Real.log H := Real.log_nonneg hH
  have hfrac : 0 ≤ (2 + Real.log H) / H₀ := by positivity
  have hmax1 : (1 : ℝ) ≤ max 1 V := le_max_left 1 V
  have h1 : (2 : ℝ) ^ R₁ ≤ (2 : ℝ) ^ R₂ := by gcongr; norm_num
  have hRJ : R₁ * J' ≤ R₂ * J' := Nat.mul_le_mul_right J' hR
  have h2 : ((R₁ * J' : ℕ) : ℝ) ^ (R₁ * J') ≤ ((R₂ * J' : ℕ) : ℝ) ^ (R₂ * J') := by
    by_cases h0 : R₁ * J' = 0
    · rw [h0]; simp only [Nat.cast_zero, pow_zero]
      by_cases h02 : R₂ * J' = 0
      · rw [h02]; simp
      · have h1le : (1 : ℝ) ≤ ((R₂ * J' : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h02
        exact one_le_pow₀ h1le
    · have h1le : (1 : ℝ) ≤ ((R₂ * J' : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Nat.one_le_iff_ne_zero.mpr h0) hRJ
      calc ((R₁ * J' : ℕ) : ℝ) ^ (R₁ * J')
          ≤ ((R₂ * J' : ℕ) : ℝ) ^ (R₁ * J') := by gcongr
        _ ≤ ((R₂ * J' : ℕ) : ℝ) ^ (R₂ * J') := pow_le_pow_right₀ h1le hRJ
  have h3 : ((((R₁ + 1 : ℕ) : ℝ) ^ 20 * ((R₁ * J' : ℕ) : ℝ) ^ 2) ^ T) ≤
      ((((R₂ + 1 : ℕ) : ℝ) ^ 20 * ((R₂ * J' : ℕ) : ℝ) ^ 2) ^ T) := by gcongr
  have h4 : (max 1 V) ^ (R₁ * J') ≤ (max 1 V) ^ (R₂ * J') := pow_le_pow_right₀ hmax1 hRJ
  have h5 : ((2 * 0 + 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h5, mul_one]
  gcongr

private lemma extract_boundary_tuple {J' K T_cut : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} {S Lset : Finset (Fin (2 * K) × Fin J')} {r : ℕ}
    {d : Fin (2 * K) → ℤ} (hd : InDSLr P L K S Lset r d)
    (hT : 1 ≤ T_cut) {R : Option (ℕ × ℕ)}
    (hR_bd : R ∈ boundaryXd P L Lset d T_cut)
    (hR_ne : optAPInter R (litAP P Lset d) ≠ none) :
    ∃ (Q : ℕ × ℕ) (k : Fin T_cut → Fin (2 * K + 1)) (ℓ : Fin T_cut → Fin (L + 1))
      (dseq : ∀ t : Fin T_cut, Fin (ℓ t).1 → ℤ),
      R = some Q ∧
      Monotone k ∧
      (∀ t, IsPrimitiveProhibited P L (dseq t)) ∧
      (∀ t, ¬ ((prohibitedAP P (dseq t)).2 ∣
        optAPMod (litAP P Lset d) * ∏ s ∈ Finset.univ.erase t, (prohibitedAP P (dseq s)).2)) ∧
      (∃ n : ℤ, ∀ t, apMem (prohibitedAP P (dseq t)) (n + partialSum d (k t))) ∧
      dStarSet P (sieveConcat d (fun t => (ℓ t).1) dseq) ⊆ Q.2.primeFactors ∪ dStarSet P d := by
  classical
  obtain ⟨Q_L, hQL, hQL_can, _, _, _⟩ := litAP_spec_of_inDSLr hP hd
  have hR_ic : R ∈ interClosure P L d := (Finset.mem_filter.mp hR_bd).1
  have hR_notX : R ∉ Xd P L Lset d T_cut := (Finset.mem_filter.mp hR_bd).2.1
  have hR_ge : ¬ (rankD P L Lset d R < (T_cut : WithTop ℕ)) := fun hlt =>
    hR_notX ((mem_Xd_iff P L Lset d T_cut R).mpr ⟨hR_ic, hlt⟩)
  cases R with
  | none => exact False.elim (hR_ne (by simp [optAPInter]))
  | some Q =>
    -- Canonicality and squarefreeness of `Q`
    have hY_can : ∀ P' ∈ shiftedProgs P L d, IsCanonAP P' := fun P' hP' =>
      (shiftedProgs_spec hP L d hP').1
    obtain ⟨A, hA_sub, hA_eq⟩ := Finset.mem_image.mp hR_ic
    have hA_can : ∀ P' ∈ A, IsCanonAP P' := fun P' hP' => hY_can P' (Finset.mem_powerset.mp hA_sub hP')
    have hQ_can : IsCanonAP Q := (interAPFinset_eq_some_spec hA_can hA_eq).1
    -- Extract a non-redundant family `F` of size ≥ `T_cut`, then trim to size `T_cut`
    have hrank_eq : rankD P L Lset d (some Q) =
        ((nonRedundantFamilies P L Lset d (some Q)).sup Finset.card : ℕ) := by
      unfold rankD; simp [hR_ne]
    rw [hrank_eq] at hR_ge
    have hsup_ge : T_cut ≤ (nonRedundantFamilies P L Lset d (some Q)).sup Finset.card := by
      by_contra hlt; push Not at hlt; exact hR_ge (WithTop.coe_lt_coe.mpr hlt)
    have hNR_ne : (nonRedundantFamilies P L Lset d (some Q)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sup_empty] at hsup_ge
      simp only [Nat.bot_eq_zero] at hsup_ge; omega
    obtain ⟨F, hF_mem, hF_eq⟩ := Finset.exists_mem_eq_sup _ hNR_ne Finset.card
    have hF_card : T_cut ≤ F.card := hF_eq ▸ hsup_ge
    obtain ⟨F₀, hF₀_sub, hF₀_card⟩ := Finset.exists_subset_card_eq hF_card
    obtain ⟨hF_sh, hF_sup, hF_nr⟩ := (mem_nonRedundantFamilies_iff P L Lset d (some Q) F).mp hF_mem
    have hF₀_sh : F₀ ⊆ shiftedProgs P L d := hF₀_sub.trans hF_sh
    have hF₀_sup : ∀ Q' ∈ F₀, optAPSub (some Q) (some Q') := fun Q' hQ' => hF_sup Q' (hF₀_sub hQ')
    have hF₀_nr : ∀ Q' ∈ F₀, ¬ (Q'.2 ∣ optAPMod (litAP P Lset d) * ∏ Q'' ∈ F₀.erase Q', Q''.2) := by
      intro Q' hQ' hdvd
      refine hF_nr Q' (hF₀_sub hQ') (dvd_trans hdvd (mul_dvd_mul_left _ ?_))
      exact Finset.prod_dvd_prod_of_subset (F₀.erase Q') (F.erase Q') Prod.snd
        (Finset.erase_subset_erase Q' hF₀_sub)
    -- Enumerate `F₀` and extract `(kRaw, ℓRaw, dseqRaw)` for each element
    have heq_e : F₀.card = T_cut := hF₀_card
    let e : Fin T_cut ≃ F₀ := (Fintype.equivFinOfCardEq (by simp [heq_e])).symm
    have hshift_ex : ∀ t : Fin T_cut, ∃ (k' : Fin (2 * K + 1)) (ℓ' : Fin (L + 1))
        (d' : Fin ℓ'.1 → ℤ), IsPrimitiveProhibited P L d' ∧
        (e t : ℕ × ℕ) = apShift (prohibitedAP P d') (partialSum d k') := by
      intro t
      have hmem := hF₀_sh (e t).2
      unfold shiftedProgs at hmem
      obtain ⟨k', _, hmem'⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨Q₀, hQ₀, heqQ⟩ := Finset.mem_image.mp hmem'
      obtain ⟨ℓ₀, hℓ₀, d', hd', rfl⟩ := (mem_prohibitedProgs_iff P L Q₀).mp hQ₀
      have hℓL : ℓ₀ ≤ L := (Finset.mem_Ioc.mp hℓ₀).2
      have hprim := (mem_primProhibitedOfLen_iff P L ℓ₀ d').mp hd'
      exact ⟨k', ⟨ℓ₀, by omega⟩, d', hprim.2, heqQ.symm⟩
    let kRaw : Fin T_cut → Fin (2 * K + 1) := fun t => Classical.choose (hshift_ex t)
    let σ : Equiv.Perm (Fin T_cut) := Tuple.sort kRaw
    let k : Fin T_cut → Fin (2 * K + 1) := kRaw ∘ σ
    let ℓ : Fin T_cut → Fin (L + 1) := fun t => Classical.choose (Classical.choose_spec (hshift_ex (σ t)))
    let dseq : ∀ t : Fin T_cut, Fin (ℓ t).1 → ℤ :=
      fun t => Classical.choose (Classical.choose_spec (Classical.choose_spec (hshift_ex (σ t))))
    have hspec_t : ∀ t : Fin T_cut, IsPrimitiveProhibited P L (dseq t) ∧
        (e (σ t) : ℕ × ℕ) = apShift (prohibitedAP P (dseq t)) (partialSum d (k t)) := fun t =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hshift_ex (σ t))))
    have hmod_eq : ∀ t : Fin T_cut, (prohibitedAP P (dseq t)).2 = (e (σ t) : ℕ × ℕ).2 := fun t => by
      rw [(hspec_t t).2]; rfl
    -- Witness integer `n ∈ Q ∩ A_{L,d}`
    obtain ⟨I_Q, hI_Q⟩ := Option.ne_none_iff_exists'.mp hR_ne
    have hI_can : IsCanonAP I_Q :=
      (apInter_eq_some_spec hQ_can hQL_can (by simpa [optAPInter, hQL] using hI_Q)).1
    let n₀ : ℤ := (I_Q.1 : ℤ)
    have hn₀_mem : optAPMem (optAPInter (some Q) (litAP P Lset d)) n₀ := by
      rw [hI_Q]; exact apMem_self hI_can
    have hn₀_Q : apMem Q n₀ :=
      ((optAPInter_mem_iff (fun _ h => Option.some.inj h ▸ hQ_can)
        (fun _ h => Option.some.inj (hQL.symm.trans h) ▸ hQL_can) n₀).mp hn₀_mem).1
    refine ⟨Q, k, ℓ, dseq, rfl, Tuple.monotone_sort kRaw, fun t => (hspec_t t).1, ?_, ⟨n₀, ?_⟩, ?_⟩
    · -- Non-redundancy
      intro t hdvd
      have hprod_eq : ∏ s ∈ Finset.univ.erase t, (prohibitedAP P (dseq s)).2 =
          ∏ Q'' ∈ F₀.erase (e (σ t) : ℕ × ℕ), Q''.2 := by
        refine Finset.prod_bij (fun s _ => (e (σ s) : ℕ × ℕ)) ?_ ?_ ?_ ?_
        · intro s hs
          refine Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hs).1 ?_, (e (σ s)).2⟩
          exact σ.injective (e.injective (Subtype.ext heq))
        · intro s₁ _ s₂ _ heq; exact σ.injective (e.injective (Subtype.ext heq))
        · intro Q'' hQ''
          obtain ⟨hneq, hmem''⟩ := Finset.mem_erase.mp hQ''
          refine ⟨σ.symm (e.symm ⟨Q'', hmem''⟩), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
          intro heq; apply hneq; rw [← heq]; simp
        · intro s _; exact hmod_eq s
      rw [hmod_eq t, hprod_eq] at hdvd
      exact hF₀_nr (e (σ t) : ℕ × ℕ) (e (σ t)).2 hdvd
    · -- `n₀ + partialSum d (k t) ∈ prohibitedAP P (dseq t)`
      intro t
      have hmem_sh : apMem (e (σ t) : ℕ × ℕ) n₀ := hF₀_sup _ (e (σ t)).2 n₀ hn₀_Q
      rw [(hspec_t t).2] at hmem_sh
      have hpr_can : IsCanonAP (prohibitedAP P (dseq t)) :=
        (prohibitedAP_spec hP (hspec_t t).1.1.1 (hspec_t t).1.1.2.2.2.2.1).1
      exact (apMem_apShift_iff hpr_can (partialSum d (k t)) n₀).mp hmem_sh
    · -- `dStarSet P (sieveConcat d ℓ dseq) ⊆ Q.2.primeFactors ∪ dStarSet P d`
      rw [dStarSet_sieveConcat]
      intro p hp
      rcases Finset.mem_union.mp hp with hp_d | hp_bi
      · exact Finset.mem_union_right _ hp_d
      · obtain ⟨t, _, hp_t⟩ := Finset.mem_biUnion.mp hp_bi
        refine Finset.mem_union_left _ ?_
        have hpspec := prohibitedAP_spec hP (hspec_t t).1.1.1 (hspec_t t).1.1.2.2.2.2.1
        have hp_pr : Nat.Prime p := ((mem_dStarSet_iff_dvd hP (hspec_t t).1.1.1 p).mp hp_t).1
        have hp_dvd_t : p ∣ (e (σ t) : ℕ × ℕ).2 := by
          rw [← hmod_eq t, hpspec.2.1]; exact Finset.dvd_prod_of_mem id hp_t
        have hQt_can : IsCanonAP (e (σ t) : ℕ × ℕ) := (shiftedProgs_spec hP L d (hF₀_sh (e (σ t)).2)).1
        have hdvd_Q : (e (σ t) : ℕ × ℕ).2 ∣ Q.2 :=
          ((ap_subset_iff hQ_can hQt_can).mp (hF₀_sup _ (e (σ t)).2)).1
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_dvd_t hdvd_Q, hQ_can.1.ne'⟩

/-- Explicit upper bound constant for **Pilatte Lemma 9.4(4)**. -/
def sieveRemainderBound (J' K L T_cut : ℕ) (H₀ H V : ℝ) : ℝ :=
  let R_max := 2 * K + 2 * T_cut * L
  let M_p := 2 * K * J' + T_cut * L * J'
  (((2 * K + 1 : ℕ) : ℝ) ^ T_cut * ((L + 1 : ℕ) : ℝ) ^ T_cut) *
    ((2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
      (((2 * K + 1 : ℕ) : ℝ) ^ T_cut * ((L + 1 : ℕ) : ℝ) ^ T_cut *
        (2 : ℝ) ^ (T_cut * L) * ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
        (2 : ℝ) ^ (T_cut * L * J') * ((M_p + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
        (max 1 V) ^ (T_cut * L * J'))) *
    ((2 : ℝ) ^ R_max * ((R_max * J' : ℕ) : ℝ) ^ (R_max * J') *
      ((((R_max + 1 : ℕ) : ℝ) ^ 20 * ((R_max * J' : ℕ) : ℝ) ^ 2) ^ (T_cut / 10)) *
      (max 1 V) ^ (R_max * J') * ((2 + Real.log H) / H₀) ^ (T_cut / 10))

/-- **Pilatte Lemma 9.4(4) (`arXiv:2310.19357`, §13.2):**
When `S ⊔ Lset ⊔ U = Fin (2 * K) × Fin J'`, `1 ≤ T_cut`, `10 * U.card ≤ T_cut`, and `L < H₀`,
the boundary sieve remainder sum over `d ∈ D_{S,L,r}` and `R ∈ ∂X_d` with `R ∩ A_{L,d} ≠ ∅`
is bounded by `sieveRemainderBound J' K L T_cut H₀ H V` (which is `≪ 1` in Pilatte's regime). -/
theorem pilatte_lemma_9_4_4 {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H)
    {L : ℕ} (hLH₀ : (L : ℝ) < H₀)
    {S Lset U : Finset (Fin (2 * K) × Fin J')} (hpart : IsPartition3 S Lset U) {r : ℕ}
    {T_cut : ℕ} (hT : 1 ≤ T_cut) (hUT : 10 * U.card ≤ T_cut) :
    ∑ d ∈ D_SLr P L K S Lset r,
      ∑ R ∈ (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none),
        (match R with
         | none => (0 : ℝ)
         | some Q => ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ))) ≤
      sieveRemainderBound J' K L T_cut H₀ H V := by
  classical
  let B_d : (Fin (2 * K) → ℤ) → Finset (Option (ℕ × ℕ)) := fun d =>
    (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none)
  let Pairs := (D_SLr P L K S Lset r).sigma B_d
  let w : (Σ _ : Fin (2 * K) → ℤ, Option (ℕ × ℕ)) → ℝ := fun p =>
    match p.2 with
    | none => 0
    | some Q => ∏ q ∈ Q.2.primeFactors ∪ dStarSet P p.1, (1 / (q : ℝ))
  have hLHS_eq :
      ∑ d ∈ D_SLr P L K S Lset r, ∑ R ∈ B_d d, w ⟨d, R⟩ =
      ∑ p ∈ Pairs, w p := (Finset.sum_sigma (D_SLr P L K S Lset r) B_d (fun p => w p)).symm
  change ∑ d ∈ D_SLr P L K S Lset r, ∑ R ∈ B_d d, w ⟨d, R⟩ ≤ _
  rw [hLHS_eq]
  -- Extract a sorted tuple `(k, ℓ, dseq)` for each `p ∈ Pairs`
  let Key := (Fin T_cut → Fin (2 * K + 1)) × (Fin T_cut → Fin (L + 1))
  have hex : ∀ p ∈ Pairs, ∃ (Q : ℕ × ℕ) (k : Fin T_cut → Fin (2 * K + 1))
      (ℓ : Fin T_cut → Fin (L + 1)) (dseq : ∀ t : Fin T_cut, Fin (ℓ t).1 → ℤ),
      p.2 = some Q ∧ Monotone k ∧
      (∀ t, IsPrimitiveProhibited P L (dseq t)) ∧
      (∀ t, ¬ ((prohibitedAP P (dseq t)).2 ∣
        optAPMod (litAP P Lset p.1) * ∏ s ∈ Finset.univ.erase t, (prohibitedAP P (dseq s)).2)) ∧
      (∃ n : ℤ, ∀ t, apMem (prohibitedAP P (dseq t)) (n + partialSum p.1 (k t))) ∧
      dStarSet P (sieveConcat p.1 (fun t => (ℓ t).1) dseq) ⊆ Q.2.primeFactors ∪ dStarSet P p.1 := by
    intro p hp
    obtain ⟨hd, hR⟩ := Finset.mem_sigma.mp hp
    have hd_in := (mem_D_SLr_iff P L K S Lset r p.1).mp hd
    obtain ⟨hR_bd, hR_ne⟩ := Finset.mem_filter.mp hR
    exact extract_boundary_tuple hP hd_in hT hR_bd hR_ne
  -- Key function on `Pairs`
  let keyOf : (Σ _ : Fin (2 * K) → ℤ, Option (ℕ × ℕ)) → Key := fun p =>
    if h : p ∈ Pairs then
      (Classical.choose (Classical.choose_spec (hex p h)),
       Classical.choose (Classical.choose_spec (Classical.choose_spec (hex p h))))
    else (fun _ => 0, fun _ => 0)
  -- Constants matching `sieveRemainderBound`
  let R_max := 2 * K + 2 * T_cut * L
  let M_p := 2 * K * J' + T_cut * L * J'
  let C_13_5 : ℝ :=
    (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
      (((2 * K + 1 : ℕ) : ℝ) ^ T_cut * ((L + 1 : ℕ) : ℝ) ^ T_cut *
        (2 : ℝ) ^ (T_cut * L) * ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
        (2 : ℝ) ^ (T_cut * L * J') * ((M_p + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
        (max 1 V) ^ (T_cut * L * J'))
  let C_11_6 : ℝ :=
    (2 : ℝ) ^ R_max * ((R_max * J' : ℕ) : ℝ) ^ (R_max * J') *
      ((((R_max + 1 : ℕ) : ℝ) ^ 20 * ((R_max * J' : ℕ) : ℝ) ^ 2) ^ (T_cut / 10)) *
      (max 1 V) ^ (R_max * J') * ((2 + Real.log H) / H₀) ^ (T_cut / 10)
  have hC13_nn : 0 ≤ C_13_5 := by
    have : (0 : ℝ) ≤ max 1 V := le_trans zero_le_one (le_max_left 1 V)
    positivity
  -- Partition `Pairs` by `key : Key`
  have hpart_key : ∑ p ∈ Pairs, w p =
      ∑ key : Key, ∑ p ∈ Pairs.filter (fun p => keyOf p = key), w p := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hpart_key]
  -- Bound each `key = (k₀, ℓ₀)` fiber by `C_13_5 * C_11_6`
  have hkey_le : ∀ key : Key,
      ∑ p ∈ Pairs.filter (fun p => keyOf p = key), w p ≤ C_13_5 * C_11_6 := by
    intro ⟨k₀, ℓ₀⟩
    set Fk := Pairs.filter (fun p => keyOf p = (k₀, ℓ₀))
    let ℓNat : Fin T_cut → ℕ := fun t => (ℓ₀ t).1
    let R_len := sieveConcatLen K ℓNat
    -- Map each `p ∈ Fk` to its concatenated vector `vOf p : Fin R_len → ℤ`
    have hv_ex : ∀ p ∈ Fk, ∃ (Q : ℕ × ℕ) (v : Fin R_len → ℤ),
        p.2 = some Q ∧
        (∀ i : Fin (2 * K), v (zeroIdx ℓNat i) = p.1 i) ∧
        (∀ i : Fin R_len, v i ∈ signedPrimeProducts P) ∧
        SatisfiesTriangularSystem P v (T_cut / 10) 0 ∧
        dStarSet P p.1 ⊆ dStarSet P v ∧
        dStarSet P v ⊆ Q.2.primeFactors ∪ dStarSet P p.1 ∧
        (dStarSet P v).card ≤ M_p := by
      intro p hp
      obtain ⟨hpP, hkey_eq⟩ := Finset.mem_filter.mp hp
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex p hpP))))
      set Q := Classical.choose (hex p hpP)
      set k := Classical.choose (Classical.choose_spec (hex p hpP))
      set ℓ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hex p hpP)))
      set dseq := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex p hpP))))
      have hkeq : k = k₀ ∧ ℓ = ℓ₀ := Prod.mk.inj (by
        dsimp only [keyOf] at hkey_eq; rw [dite_eq_left hpP] at hkey_eq; exact hkey_eq)
      rcases hkeq with ⟨rfl, rfl⟩
      obtain ⟨hp2, hk_mono, hprim, hnr, ⟨n₀, hn₀⟩, hsub_dstar⟩ := hspec
      have hd_in : InDSLr P L K S Lset r p.1 :=
        (mem_D_SLr_iff P L K S Lset r p.1).mp (Finset.mem_sigma.mp hpP).1
      let v : Fin R_len → ℤ := sieveConcat p.1 ℓNat dseq
      refine ⟨Q, v, hp2, sieveConcat_zeroIdx p.1 ℓNat dseq,
        sieveConcat_mem hd_in.1 (fun t => (hprim t).1.1),
        pilatte_lemma_13_6 hP hLH₀ hpart hd_in hUT k hk_mono ℓNat dseq hprim hnr n₀ hn₀,
        ?_, hsub_dstar, ?_⟩
      · rw [dStarSet_sieveConcat]; exact Finset.subset_union_left
      · rw [dStarSet_sieveConcat]
        calc (dStarSet P p.1 ∪ Finset.univ.biUnion fun t => dStarSet P (dseq t)).card
            ≤ (dStarSet P p.1).card + (Finset.univ.biUnion fun t => dStarSet P (dseq t)).card :=
                Finset.card_union_le _ _
          _ ≤ 2 * K * J' + ∑ t : Fin T_cut, (dStarSet P (dseq t)).card :=
                Nat.add_le_add (card_dStarSet_le P p.1) Finset.card_biUnion_le
          _ ≤ 2 * K * J' + ∑ _t : Fin T_cut, L * J' := by
                refine Nat.add_le_add_left (Finset.sum_le_sum fun t _ => ?_) _
                exact le_trans (card_dStarSet_le P (dseq t))
                  (Nat.mul_le_mul_right J' (Nat.le_of_lt_succ (ℓ t).2))
          _ = M_p := by simp [M_p, mul_assoc]
    let vOf : (Σ _ : Fin (2 * K) → ℤ, Option (ℕ × ℕ)) → (Fin R_len → ℤ) := fun p =>
      if h : p ∈ Fk then Classical.choose (Classical.choose_spec (hv_ex p h))
      else fun _ => 0
    let 𝒯 : Finset (Fin R_len → ℤ) := Fk.image vOf
    -- Partition `Fk` by `v ∈ 𝒯`
    rw [← Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem vOf hp)]
    -- Bound each `v ∈ 𝒯` fiber by `(∏ p ∈ dStarSet P v, 1/p) * C_13_5`
    have hv_le : ∀ v ∈ 𝒯,
        ∑ p ∈ Fk.filter (fun p => vOf p = v), w p ≤
          (∏ q ∈ dStarSet P v, (1 / (q : ℝ))) * C_13_5 := by
      intro v hv
      obtain ⟨p₀, hp₀_Fk, hv₀_eq⟩ := Finset.mem_image.mp hv
      have hp₀_P : p₀ ∈ Pairs := (Finset.mem_filter.mp hp₀_Fk).1
      have hd₀_in : InDSLr P L K S Lset r p₀.1 :=
        (mem_D_SLr_iff P L K S Lset r p₀.1).mp (Finset.mem_sigma.mp hp₀_P).1
      have hspec₀ := Classical.choose_spec (Classical.choose_spec (hv_ex p₀ hp₀_Fk))
      have hv_eq_ch : v = Classical.choose (Classical.choose_spec (hv_ex p₀ hp₀_Fk)) := by
        simpa [vOf, hp₀_Fk] using hv₀_eq.symm
      rw [← hv_eq_ch] at hspec₀
      obtain ⟨_, hv_zero, _, _, hd_sub_v, _, hv_card⟩ := hspec₀
      -- Every `p` in the fiber has `p.1 = p₀.1` and `p.2 ∈ B_d p₀.1`
      let fR : Option (ℕ × ℕ) → ℝ := fun R =>
        match R with
        | none => 0
        | some Q => ∏ q ∈ Q.2.primeFactors \ dStarSet P v, (1 / (q : ℝ))
      have hterm_eq : ∀ p ∈ Fk.filter (fun p => vOf p = v),
          w p = (∏ q ∈ dStarSet P v, (1 / (q : ℝ))) * fR p.2 := by
        intro p hp
        obtain ⟨hp_Fk, hv_p⟩ := Finset.mem_filter.mp hp
        have hsp := Classical.choose_spec (Classical.choose_spec (hv_ex p hp_Fk))
        have hveq : v = Classical.choose (Classical.choose_spec (hv_ex p hp_Fk)) := by
          simpa [vOf, hp_Fk] using hv_p.symm
        rw [← hveq] at hsp
        obtain ⟨hp2, _, _, _, hd_sub_vp, hv_sub_Q, _⟩ := hsp
        dsimp only [w, fR]; rw [hp2]; dsimp only
        rw [prod_inv_split_of_subset hv_sub_Q, sdiff_union_eq_sdiff_of_subset hd_sub_vp]
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (prod_inv_nonneg _)
      -- Inject fiber into `B_d p₀.1` via `p ↦ p.2`
      have hsum_le : ∑ p ∈ Fk.filter (fun p => vOf p = v), fR p.2 ≤ ∑ R ∈ B_d p₀.1, fR R := by
        have hinj : Set.InjOn (fun p : Σ _ : Fin (2 * K) → ℤ, Option (ℕ × ℕ) => p.2)
            ↑(Fk.filter (fun p => vOf p = v)) := by
          intro p₁ hp₁ p₂ hp₂ heq2
          have hp₁_Fk := (Finset.mem_filter.mp hp₁).1
          have hp₂_Fk := (Finset.mem_filter.mp hp₂).1
          have h1 := (Classical.choose_spec (Classical.choose_spec (hv_ex p₁ hp₁_Fk))).2.1
          have h2 := (Classical.choose_spec (Classical.choose_spec (hv_ex p₂ hp₂_Fk))).2.1
          have hv1 : v = Classical.choose (Classical.choose_spec (hv_ex p₁ hp₁_Fk)) := by
            simpa [vOf, hp₁_Fk] using (Finset.mem_filter.mp hp₁).2.symm
          have hv2 : v = Classical.choose (Classical.choose_spec (hv_ex p₂ hp₂_Fk)) := by
            simpa [vOf, hp₂_Fk] using (Finset.mem_filter.mp hp₂).2.symm
          rw [← hv1] at h1; rw [← hv2] at h2
          have heq1 : p₁.1 = p₂.1 := funext fun i => (h1 i).symm.trans (h2 i)
          cases p₁; cases p₂; dsimp at heq1 heq2; subst heq1; subst heq2; rfl
        rw [← Finset.sum_image hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun R _ _ => by
          cases R with | none => simp [fR] | some Q => exact prod_inv_nonneg _)
        intro R hR
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hR
        obtain ⟨hp_Fk, hvp⟩ := Finset.mem_filter.mp hp
        have h1 := (Classical.choose_spec (Classical.choose_spec (hv_ex p hp_Fk))).2.1
        have hv1 : v = Classical.choose (Classical.choose_spec (hv_ex p hp_Fk)) := by
          simpa [vOf, hp_Fk] using hvp.symm
        rw [← hv1] at h1
        have heq1 : p.1 = p₀.1 := funext fun i => (h1 i).symm.trans (hv_zero i)
        rw [← heq1]; exact (Finset.mem_sigma.mp (Finset.mem_filter.mp hp_Fk).1).2
      refine hsum_le.trans ?_
      -- Apply `pilatte_lemma_13_5` with `P' = dStarSet P v`
      have hP'_L : ∀ ij ∈ Lset, dPrime P (p₀.1 ij.1) ij.2 ∈ dStarSet P v := fun ij _ =>
        hd_sub_v (dPrime_mem_dStarSet P p₀.1 ij.1 ij.2)
      have h13_5 := pilatte_lemma_13_5 hP hd₀_in hT (dStarSet P v) hP'_L
      refine h13_5.trans ?_
      dsimp only [C_13_5]
      have hcard_le : (((dStarSet P v).card + 1 : ℕ) : ℝ) ≤ ((M_p + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hv_card 1
      have hmax_nn : (0 : ℝ) ≤ max 1 V := le_trans zero_le_one (le_max_left 1 V)
      have hpow_le : (((dStarSet P v).card + 1 : ℕ) : ℝ) ^ (T_cut * L * J') ≤
          ((M_p + 1 : ℕ) : ℝ) ^ (T_cut * L * J') :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le _
      have hleft_nn : (0 : ℝ) ≤
          ((2 * K + 1 : ℕ) : ℝ) ^ T_cut * ((L + 1 : ℕ) : ℝ) ^ T_cut *
          (2 : ℝ) ^ (T_cut * L) * ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
          (2 : ℝ) ^ (T_cut * L * J') :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
          (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg (by norm_num) _))
          (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg (by norm_num) _)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le hleft_nn)
          (pow_nonneg hmax_nn _))
        (pow_nonneg (by norm_num) _)
    -- Sum over `v ∈ 𝒯` and apply `pilatte_lemma_11_6`
    calc ∑ v ∈ 𝒯, ∑ p ∈ Fk.filter (fun p => vOf p = v), w p
        ≤ ∑ v ∈ 𝒯, (∏ q ∈ dStarSet P v, (1 / (q : ℝ))) * C_13_5 := Finset.sum_le_sum hv_le
      _ = C_13_5 * ∑ v ∈ 𝒯, ∏ q ∈ dStarSet P v, (1 / (q : ℝ)) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ C_13_5 * C_11_6 := by
          refine mul_le_mul_of_nonneg_left ?_ hC13_nn
          have h𝒯_mem : ∀ v ∈ 𝒯, ∀ i, v i ∈ signedPrimeProducts P := by
            intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
            dsimp only [vOf]; rw [dite_eq_left hp]
            exact (Classical.choose_spec (Classical.choose_spec (hv_ex p hp))).2.2.1
          have h𝒯_tri : ∀ v ∈ 𝒯, SatisfiesTriangularSystem P v (T_cut / 10) 0 := by
            intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
            dsimp only [vOf]; rw [dite_eq_left hp]
            exact (Classical.choose_spec (Classical.choose_spec (hv_ex p hp))).2.2.2.1
          have h11_6 := pilatte_lemma_11_6 hP hH₀ hH 𝒯 h𝒯_mem h𝒯_tri
          have hR_le : R_len ≤ R_max := by
            dsimp only [R_len, R_max]
            rw [sieveConcatLen_eq]
            have hsum_le : ∑ t : Fin T_cut, ℓNat t ≤ T_cut * L := by
              calc ∑ t : Fin T_cut, (ℓ₀ t).1
                  ≤ ∑ _t : Fin T_cut, L := Finset.sum_le_sum fun t _ => Nat.le_of_lt_succ (ℓ₀ t).2
                _ = T_cut * L := by simp
            have hmul : 2 * ∑ t : Fin T_cut, ℓNat t ≤ 2 * T_cut * L := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hsum_le
            omega
          exact h11_6.trans (lemma_11_6_rhs_mono hH₀ hH hR_le)
  calc ∑ key : Key, ∑ p ∈ Pairs.filter (fun p => keyOf p = key), w p
      ≤ ∑ _key : Key, C_13_5 * C_11_6 := Finset.sum_le_sum fun key _ => hkey_le key
    _ = ((Fintype.card Key : ℕ) : ℝ) * (C_13_5 * C_11_6) := by simp
    _ = sieveRemainderBound J' K L T_cut H₀ H V := by
        dsimp only [Key, sieveRemainderBound, C_13_5, C_11_6, R_max, M_p]
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, Fintype.card_fin]
        push_cast; ring

/-- Square-root decay corollary of **Pilatte Lemma 9.4(4)** when `2 + log H ≤ √H₀`:
replaces `((2 + log H) / H₀)^(T_cut / 10)` by `H₀ ^ (-(T_cut / 10) / 2)`. -/
theorem pilatte_lemma_9_4_4_sqrt {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H)
    (hlog : 2 + Real.log H ≤ Real.sqrt H₀)
    {L : ℕ} (hLH₀ : (L : ℝ) < H₀)
    {S Lset U : Finset (Fin (2 * K) × Fin J')} (hpart : IsPartition3 S Lset U) {r : ℕ}
    {T_cut : ℕ} (hT : 1 ≤ T_cut) (hUT : 10 * U.card ≤ T_cut) :
    ∑ d ∈ D_SLr P L K S Lset r,
      ∑ R ∈ (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none),
        (match R with
         | none => (0 : ℝ)
         | some Q => ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ))) ≤
      let R_max := 2 * K + 2 * T_cut * L
      let M_p := 2 * K * J' + T_cut * L * J'
      (((2 * K + 1 : ℕ) : ℝ) ^ T_cut * ((L + 1 : ℕ) : ℝ) ^ T_cut) *
        ((2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
          (((2 * K + 1 : ℕ) : ℝ) ^ T_cut * ((L + 1 : ℕ) : ℝ) ^ T_cut *
            (2 : ℝ) ^ (T_cut * L) * ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
            (2 : ℝ) ^ (T_cut * L * J') * ((M_p + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
            (max 1 V) ^ (T_cut * L * J'))) *
        ((2 : ℝ) ^ R_max * ((R_max * J' : ℕ) : ℝ) ^ (R_max * J') *
          ((((R_max + 1 : ℕ) : ℝ) ^ 20 * ((R_max * J' : ℕ) : ℝ) ^ 2) ^ (T_cut / 10)) *
          (max 1 V) ^ (R_max * J') * H₀ ^ (-((T_cut / 10 : ℕ) : ℝ) / 2)) := by
  have hH₀_pos : 0 < H₀ := by linarith
  have hbase := pilatte_lemma_9_4_4 hP hH₀ hH hLH₀ hpart (r := r) hT hUT
  have hfrac : (2 + Real.log H) / H₀ ≤ H₀ ^ (-(1 / 2 : ℝ)) := by
    have hsqrt_eq : Real.sqrt H₀ / H₀ = H₀ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hH₀_pos.ne']
      norm_num
    rw [← hsqrt_eq]
    exact div_le_div_of_nonneg_right hlog hH₀_pos.le
  have hpow : ((2 + Real.log H) / H₀) ^ (T_cut / 10) ≤ H₀ ^ (-((T_cut / 10 : ℕ) : ℝ) / 2) := by
    have hnn : 0 ≤ (2 + Real.log H) / H₀ := by
      have : 0 ≤ Real.log H := Real.log_nonneg hH; positivity
    calc ((2 + Real.log H) / H₀) ^ (T_cut / 10)
        ≤ (H₀ ^ (-(1 / 2 : ℝ))) ^ (T_cut / 10) := pow_le_pow_left₀ hnn hfrac _
      _ = H₀ ^ (-((T_cut / 10 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hH₀_pos.le]; congr 1; ring
  refine hbase.trans ?_
  unfold sieveRemainderBound
  dsimp only
  have hmax_nn : (0 : ℝ) ≤ max 1 V := le_trans zero_le_one (le_max_left 1 V)
  gcongr

/-- Concrete non-vacuity witness for `pilatte_lemma_9_4_4`:
for `J' = 1, K = 1, P = {3}, L = 2, T_cut = 1, S = ∅, Lset = univ, U = ∅`,
the boundary sieve remainder sum is bounded by `sieveRemainderBound 1 1 2 1 (5/2) 5 1`. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3}
    ∑ d ∈ D_SLr P 2 1 ∅ Finset.univ 1,
      ∑ R ∈ (boundaryXd P 2 Finset.univ d 1).filter (fun R => optAPInter R (litAP P Finset.univ d) ≠ none),
        (match R with
         | none => (0 : ℝ)
         | some Q => ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ))) ≤
      sieveRemainderBound 1 1 2 1 (5 / 2) 5 1 := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3} : Finset ℕ)) (5 / 2) 5 1 := by
    refine ⟨fun _ p hp => ?_, fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
      fun _ => by simp; norm_num⟩
    simp at hp; subst hp; exact ⟨by decide, by norm_num, by norm_num⟩
  have hpart : IsPartition3 (∅ : Finset (Fin 2 × Fin 1)) Finset.univ ∅ :=
    ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_right _, by simp⟩
  exact pilatte_lemma_9_4_4 hP (by norm_num) (by norm_num) (by norm_num) hpart (r := 1)
    (by decide) (by simp)

end

end BallotBessel.PilatteWalks
