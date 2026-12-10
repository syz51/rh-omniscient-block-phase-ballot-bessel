/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.ConcatSeqs
import BallotBessel.PilatteWalks.SieveRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §13.2 (Part 2): Boundary Template Counting (`Lemma 13.5`)

This file formalizes **Pilatte Lemma 13.5** (`pilatte_lemma_13_5`):
for any `d ∈ D_{S,L,r}`, cutoff `1 ≤ T_cut`, and prime set `P'` containing all prime divisors of
`A_{L,d}`, we prove the explicit template-counting bound on
`∑_{R ∈ ∂X_d, R ∩ A_{L,d} ≠ ∅} ∏_{p ∣ q_R, p ∉ P'} (1 / p)`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-- **Pilatte Lemma 13.5:** For `d ∈ D_{S,L,r}`, `1 ≤ T_cut`, and any finite set `P'` containing
all prime divisors of `A_{L,d}`, the boundary reciprocal-prime sum over `R ∈ ∂X_d` with
`R ∩ A_{L,d} ≠ ∅` satisfies an explicit template-counting bound. -/
theorem pilatte_lemma_13_5 {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} {S Lset : Finset (Fin (2 * K) × Fin J')} {r : ℕ}
    {d : Fin (2 * K) → ℤ} (hd : InDSLr P L K S Lset r d)
    {T_cut : ℕ} (hT : 1 ≤ T_cut)
    (P' : Finset ℕ) (hP'_L : ∀ ij ∈ Lset, dPrime P (d ij.1) ij.2 ∈ P') :
    ∑ R ∈ (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none),
      (match R with | none => (0 : ℝ) | some Q => ∏ p ∈ Q.2.primeFactors \ P', (1 / (p : ℝ))) ≤
      (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
      (((2 * K + 1 : ℕ) : ℝ) ^ T_cut * ((L + 1 : ℕ) : ℝ) ^ T_cut *
        (2 : ℝ) ^ (T_cut * L) * ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
        (2 : ℝ) ^ (T_cut * L * J') * ((P'.card + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
        (max 1 V) ^ (T_cut * L * J')) := by
  classical
  obtain ⟨Q_L, hQL, hQL_can, hQL_sf, hQL_pf, _⟩ := litAP_spec_of_inDSLr hP hd
  have hQL_sub_P' : Q_L.2.primeFactors ⊆ P' := by
    rw [hQL_pf]; intro p hp; obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hp; exact hP'_L ij hij
  have hY : ∀ Q ∈ shiftedProgs P L d, IsCanonAP Q ∧ Squarefree Q.2 := fun Q hQ =>
    ⟨(shiftedProgs_spec hP L d hQ).1, (shiftedProgs_spec hP L d hQ).2.1⟩
  let Bne := (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none)
  have hBne_spec : ∀ R ∈ Bne, ∃ Q R₁ : ℕ × ℕ, R = some Q ∧ optAPInter R (litAP P Lset d) = some R₁ ∧
      IsCanonAP Q ∧ Squarefree Q.2 ∧ IsCanonAP R₁ ∧ Squarefree R₁.2 ∧
      (∀ n, apMem R₁ n → apMem Q n) ∧ Q.2.primeFactors \ P' = R₁.2.primeFactors \ P' ∧
      R₁.2.primeFactors.card ≤ 2 * K * J' + J' * L * T_cut ∧
      ∃ I₁ ⊆ shiftedProgs P L d, I₁.card ≤ T_cut ∧
        optAPInter (interAPFinset I₁) (litAP P Lset d) = some R₁ := by
    intro R hR
    obtain ⟨hRbnd, hRne⟩ := Finset.mem_filter.mp hR
    obtain ⟨hRclos, _, P₀, hP₀X, Q', hQ'Y, hReq⟩ := Finset.mem_filter.mp hRbnd
    cases R with
    | none => exfalso; exact hRne (by simp [optAPInter])
    | some Q =>
      obtain ⟨S₀, hS₀Y, hS₀Q⟩ := Finset.mem_image.mp hRclos
      have hQ_spec := interAPFinset_eq_some_spec (fun A hA => (hY A (Finset.mem_powerset.mp hS₀Y hA)).1) hS₀Q
      have hQ_sf := hQ_spec.2.2.1 fun A hA => (hY A (Finset.mem_powerset.mp hS₀Y hA)).2
      obtain ⟨R₁, hR₁⟩ := Option.ne_none_iff_exists'.mp hRne
      have hR₁_ap : apInter Q Q_L = some R₁ := by rw [hQL] at hR₁; exact hR₁
      obtain ⟨hR₁_can, hR₁_mod, hR₁_mem⟩ := apInter_eq_some_spec hQ_spec.1 hQL_can hR₁_ap
      have hR₁_sf := apInter_squarefree hQ_spec.1 hQL_can hQ_sf hQL_sf hR₁_ap
      have hpf_eq : Q.2.primeFactors \ P' = R₁.2.primeFactors \ P' := by
        ext p; simp only [Finset.mem_sdiff, Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨hp_pr, hp_dvd, _⟩, hp_not⟩
          exact ⟨⟨hp_pr, dvd_trans hp_dvd (hR₁_mod ▸ Nat.dvd_lcm_left _ _), hR₁_sf.ne_zero⟩, hp_not⟩
        · rintro ⟨⟨hp_pr, hp_dvd, _⟩, hp_not⟩
          rw [hR₁_mod] at hp_dvd
          rcases (natPrime_dvd_lcm_iff hp_pr).mp hp_dvd with h1 | h2
          · exact ⟨⟨hp_pr, h1, hQ_sf.ne_zero⟩, hp_not⟩
          · exact False.elim (hp_not (hQL_sub_P' (Nat.mem_primeFactors.mpr ⟨hp_pr, h2, hQL_sf.ne_zero⟩)))
      obtain ⟨hP₀_clos, hP₀_lt⟩ := (mem_Xd_iff P L Lset d T_cut P₀).mp hP₀X
      obtain ⟨T₀, hT₀⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hP₀_lt)
      have hT₀_lt : T₀ < T_cut := WithTop.coe_lt_coe.mp (hT₀.symm ▸ hP₀_lt)
      obtain ⟨I₀, hI₀Y, hI₀card, hI₀eq, _⟩ := pilatte_lemma_13_4 hP hd hP₀_clos hT₀.symm
      let I₁ := insert Q' I₀
      have hI₁Y : I₁ ⊆ shiftedProgs P L d := Finset.insert_subset hQ'Y hI₀Y
      have hI₁card : I₁.card ≤ T_cut := le_trans (Finset.card_insert_le _ _) (by omega)
      have hI₁eq : optAPInter (interAPFinset I₁) (litAP P Lset d) = some R₁ := by
        have hQL_opt : ∀ A, litAP P Lset d = some A → IsCanonAP A := fun A h => by
          rw [hQL] at h; injection h with h'; exact h' ▸ hQL_can
        have hI₁_can : ∀ A ∈ I₁, IsCanonAP A := fun A hA => (hY A (hI₁Y hA)).1
        have hI₀_can : ∀ A ∈ I₀, IsCanonAP A := fun A hA => (hY A (hI₀Y hA)).1
        have hP₀_can : ∀ A, P₀ = some A → IsCanonAP A := fun A h => by
          obtain ⟨S', hS', hIQ⟩ := Finset.mem_image.mp hP₀_clos
          exact (interAPFinset_eq_some_spec (fun B hB => (hY B (Finset.mem_powerset.mp hS' hB)).1) (hIQ.trans h)).1
        have hQ'_can : ∀ A, some Q' = some A → IsCanonAP A := fun A h => by
          injection h with h'; exact h' ▸ (hY Q' hQ'Y).1
        have hmem_iff : ∀ n : ℤ, optAPMem (optAPInter (interAPFinset I₁) (litAP P Lset d)) n ↔ apMem R₁ n := by
          intro n
          rw [optAPInter_mem_iff (fun A h => (interAPFinset_eq_some_spec hI₁_can h).1) hQL_opt,
            optAPMem_interAPFinset_iff hI₁_can, hR₁_mem n]
          have hQ_iff : apMem Q n ↔ optAPMem P₀ n ∧ apMem Q' n := by
            have h1 := iff_of_eq (congrArg (fun X => optAPMem X n) hReq)
            rw [optAPInter_mem_iff hP₀_can hQ'_can] at h1
            exact h1
          have hI₀m : (∀ A ∈ I₀, apMem A n) ∧ optAPMem (litAP P Lset d) n ↔
              optAPMem P₀ n ∧ optAPMem (litAP P Lset d) n := by
            have h1 := iff_of_eq (congrArg (fun X => optAPMem X n) hI₀eq)
            rw [optAPInter_mem_iff (fun A h => (interAPFinset_eq_some_spec hI₀_can h).1) hQL_opt,
              optAPInter_mem_iff hP₀_can hQL_opt, optAPMem_interAPFinset_iff hI₀_can] at h1
            exact h1
          have hQL_m : optAPMem (litAP P Lset d) n ↔ apMem Q_L n := by rw [hQL]; rfl
          simp only [I₁, Finset.mem_insert, forall_eq_or_imp]
          rw [hQ_iff, ← hQL_m]
          constructor
          · rintro ⟨⟨hQ', hI₀⟩, hL⟩
            have hP₀ := (hI₀m.mp ⟨hI₀, hL⟩).1
            exact ⟨⟨hP₀, hQ'⟩, hL⟩
          · rintro ⟨⟨hP₀, hQ'⟩, hL⟩
            have hI₀ := (hI₀m.mpr ⟨hP₀, hL⟩).1
            exact ⟨⟨hQ', hI₀⟩, hL⟩
        cases hres : optAPInter (interAPFinset I₁) (litAP P Lset d) with
        | none =>
          exfalso; have := (hmem_iff R₁.1).mpr (apMem_self hR₁_can); rw [hres] at this; exact this
        | some R₁' =>
          have hR₁'_can : IsCanonAP R₁' := by
            cases hA : interAPFinset I₁ with
            | none => rw [hA] at hres; simp [optAPInter] at hres
            | some A =>
              rw [hA, hQL] at hres
              exact (apInter_eq_some_spec (interAPFinset_eq_some_spec hI₁_can hA).1 hQL_can hres).1
          congr 1; apply ap_ext hR₁'_can hR₁_can; intro n
          have := hmem_iff n; rw [hres] at this; exact this
      have hR₁_pf_card : R₁.2.primeFactors.card ≤ 2 * K * J' + J' * L * T_cut := by
        obtain ⟨A₁, hA₁⟩ : ∃ A₁, interAPFinset I₁ = some A₁ := by
          cases h : interAPFinset I₁ with
          | none => rw [h] at hI₁eq; simp [optAPInter] at hI₁eq
          | some A₁ => exact ⟨A₁, rfl⟩
        have hA₁_spec := interAPFinset_eq_some_spec (fun A hA => (hY A (hI₁Y hA)).1) hA₁
        have hA₁_ap : apInter A₁ Q_L = some R₁ := by rw [hA₁, hQL] at hI₁eq; exact hI₁eq
        have hR₁_mod2 := (apInter_eq_some_spec hA₁_spec.1 hQL_can hA₁_ap).2.1
        have hsub : R₁.2.primeFactors ⊆ Q_L.2.primeFactors ∪ I₁.biUnion (fun B => B.2.primeFactors) := by
          intro p hp
          have ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
          rw [hR₁_mod2] at hp_dvd
          rcases (natPrime_dvd_lcm_iff hp_pr).mp hp_dvd with hpA₁ | hpQL
          · rw [Finset.mem_union]; right
            rw [hA₁_spec.2.1] at hpA₁
            obtain ⟨B, hBI₁, hpB⟩ := natPrime_dvd_finset_lcm hp_pr hpA₁
            exact Finset.mem_biUnion.mpr ⟨B, hBI₁, Nat.mem_primeFactors.mpr
              ⟨hp_pr, hpB, (hY B (hI₁Y hBI₁)).2.ne_zero⟩⟩
          · rw [Finset.mem_union]; left
            exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpQL, hQL_sf.ne_zero⟩
        have hQL_c : Q_L.2.primeFactors.card ≤ 2 * K * J' := by
          rw [hQL_pf]; exact le_trans Finset.card_image_le (le_trans (Finset.card_le_univ _) (by simp))
        have hI₁_c : (I₁.biUnion (fun B => B.2.primeFactors)).card ≤ J' * L * T_cut :=
          calc (I₁.biUnion (fun B => B.2.primeFactors)).card
              ≤ ∑ B ∈ I₁, B.2.primeFactors.card := Finset.card_biUnion_le
            _ ≤ ∑ _B ∈ I₁, (J' * L) := Finset.sum_le_sum fun B hB => (shiftedProgs_spec hP L d (hI₁Y hB)).2.2
            _ = I₁.card * (J' * L) := by simp
            _ ≤ T_cut * (J' * L) := Nat.mul_le_mul_right _ hI₁card
            _ = J' * L * T_cut := Nat.mul_comm _ _
        calc R₁.2.primeFactors.card
            ≤ (Q_L.2.primeFactors ∪ I₁.biUnion (fun B => B.2.primeFactors)).card := Finset.card_le_card hsub
          _ ≤ Q_L.2.primeFactors.card + (I₁.biUnion (fun B => B.2.primeFactors)).card := Finset.card_union_le _ _
          _ ≤ 2 * K * J' + J' * L * T_cut := Nat.add_le_add hQL_c hI₁_c
      exact ⟨Q, R₁, rfl, hR₁, hQ_spec.1, hQ_sf, hR₁_can, hR₁_sf,
        fun n hn => ((hR₁_mem n).mp hn).1, hpf_eq, hR₁_pf_card, I₁, hI₁Y, hI₁card, hI₁eq⟩
  -- Step 1: Group `Bne` by `optAPInter R (litAP)`
  let X₁ := Bne.image (fun R => optAPInter R (litAP P Lset d))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun R => optAPInter R (litAP P Lset d)) (t := X₁)
    (fun R hR => Finset.mem_image_of_mem _ hR)]
  have hstep1 : ∑ R₁o ∈ X₁, ∑ R ∈ Bne.filter (fun R => optAPInter R (litAP P Lset d) = R₁o),
      (match R with | none => (0 : ℝ) | some Q => ∏ p ∈ Q.2.primeFactors \ P', (1 / (p : ℝ))) ≤
      (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
      ∑ R₁o ∈ X₁, match R₁o with | none => (0 : ℝ) | some R₁ => ∏ p ∈ R₁.2.primeFactors \ P', (1 / (p : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro R₁o hR₁o
    obtain ⟨Rw, hRw_Bne, hRw_eq⟩ := Finset.mem_image.mp hR₁o
    obtain ⟨_, R₁, _, hRw_R₁, _, _, hR₁_can, hR₁_sf, _, _, hR₁_card, _, _, _, _⟩ := hBne_spec Rw hRw_Bne
    have hR₁o_eq : R₁o = some R₁ := hRw_eq.symm.trans hRw_R₁
    subst hR₁o_eq; dsimp only
    let F := Bne.filter (fun R => optAPInter R (litAP P Lset d) = some R₁)
    have hterm : ∀ R ∈ F,
        (match R with | none => (0 : ℝ) | some Q => ∏ p ∈ Q.2.primeFactors \ P', (1 / (p : ℝ))) =
          ∏ p ∈ R₁.2.primeFactors \ P', (1 / (p : ℝ)) := by
      intro R hR
      obtain ⟨Q, R₁', rfl, hRR₁', _, _, _, _, _, hpf, _, _, _, _, _⟩ := hBne_spec R (Finset.mem_filter.mp hR).1
      have heq : R₁' = R₁ := Option.some.inj (hRR₁'.symm.trans (Finset.mem_filter.mp hR).2)
      subst heq; dsimp only; rw [hpf]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hF_card : (F.card : ℝ) ≤ (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) := by
      let ψ : Option (ℕ × ℕ) → Finset ℕ := fun R => match R with | none => ∅ | some Q => Q.2.primeFactors
      have hψ_inj : Set.InjOn ψ (F : Set (Option (ℕ × ℕ))) := by
        intro Ra hRa Rb hRb heq
        obtain ⟨Qa, R₁a, rfl, hRa1, hQa_can, hQa_sf, _, _, hQa_sub, _, _, _, _, _, _⟩ :=
          hBne_spec Ra (Finset.mem_filter.mp hRa).1
        obtain ⟨Qb, R₁b, rfl, hRb1, hQb_can, hQb_sf, _, _, hQb_sub, _, _, _, _, _, _⟩ :=
          hBne_spec Rb (Finset.mem_filter.mp hRb).1
        have ha : R₁a = R₁ := Option.some.inj (hRa1.symm.trans (Finset.mem_filter.mp hRa).2)
        have hb : R₁b = R₁ := Option.some.inj (hRb1.symm.trans (Finset.mem_filter.mp hRb).2)
        subst ha; subst hb; dsimp only [ψ] at heq
        have hmod : Qa.2 = Qb.2 := by
          rw [← Nat.prod_primeFactors_of_squarefree hQa_sf, ← Nat.prod_primeFactors_of_squarefree hQb_sf, heq]
        congr 1; exact ap_eq_of_superset_mod_eq hR₁_can hQa_can hQb_can hQa_sub hQb_sub hmod
      have hψ_sub : F.image ψ ⊆ R₁.2.primeFactors.powerset := by
        intro A hA; obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨Q, R₁', rfl, hRR₁', hQ_can, _, _, _, hQ_sub, _, _, _, _, _, _⟩ :=
          hBne_spec R (Finset.mem_filter.mp hR).1
        have heq : R₁' = R₁ := Option.some.inj (hRR₁'.symm.trans (Finset.mem_filter.mp hR).2)
        subst heq; rw [Finset.mem_powerset]; intro p hp
        have hdvd := ((ap_subset_iff hR₁_can hQ_can).mp hQ_sub).1
        rw [Nat.mem_primeFactors] at hp ⊢
        exact ⟨hp.1, dvd_trans hp.2.1 hdvd, hR₁_sf.ne_zero⟩
      have hnat : F.card ≤ 2 ^ (2 * K * J' + J' * L * T_cut) := by
        calc F.card = (F.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
          _ ≤ R₁.2.primeFactors.powerset.card := Finset.card_le_card hψ_sub
          _ = 2 ^ R₁.2.primeFactors.card := Finset.card_powerset _
          _ ≤ 2 ^ (2 * K * J' + J' * L * T_cut) := Nat.pow_le_pow_right (by decide) hR₁_card
      exact_mod_cast hnat
    exact mul_le_mul_of_nonneg_right hF_card (Finset.prod_nonneg fun _ _ => by positivity)
  refine le_trans hstep1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- Step 2: Bound `∑ R₁o ∈ X₁, ∏_{p ∈ R₁.2.primeFactors \ P'} 1/p` via flattened templates `(k, ℓ)`
  let KL := (Fin T_cut → Fin (2 * K + 1)) × (Fin T_cut → Fin (L + 1))
  have hrep : ∀ R₁o ∈ X₁, ∃ kl : KL, ∃ u : Fin (∑ t : Fin T_cut, (kl.2 t).1) → ℤ,
      (∀ i, u i ∈ signedPrimeProducts P) ∧
      R₁o = optAPInter (interAPFinset (Finset.univ.image fun t : Fin T_cut =>
        if (kl.2 t).1 = 0 then apUniv
        else apShift (prohibitedAP P (flatSlice u (lenOffset (fun s => (kl.2 s).1) t) (kl.2 t).1
          (lenOffset_add_le (fun s => (kl.2 s).1) t))) (partialSum d (kl.1 t)))) (litAP P Lset d) ∧
      (∀ R₁, R₁o = some R₁ → R₁.2.primeFactors \ P' = dStarSet P u \ P') := by
    intro R₁o hR₁o
    obtain ⟨Rw, hRw_Bne, hRw_eq⟩ := Finset.mem_image.mp hR₁o
    obtain ⟨_, R₁, _, hRw_R₁, _, _, _, hR₁_sf, _, _, _, I₁, hI₁Y, hI₁card, hI₁eq⟩ := hBne_spec Rw hRw_Bne
    have hR₁o_eq : R₁o = some R₁ := hRw_eq.symm.trans hRw_R₁
    let eI : Fin I₁.card ≃ {Q // Q ∈ I₁} := (Fintype.equivFinOfCardEq (Fintype.card_coe I₁)).symm
    let Slot := Fin (2 * K + 1) × Σ ℓ : Fin (L + 1), Fin ℓ.1 → ℤ
    have hQ_wit : ∀ Q ∈ I₁, ∃ s : Slot,
        0 < s.2.1.1 ∧ (∀ i, s.2.2 i ∈ signedPrimeProducts P) ∧ IsConsecutiveSeq s.2.2 ∧
        apShift (prohibitedAP P s.2.2) (partialSum d s.1) = Q := by
      intro Q hQ
      obtain ⟨k, _, hQk⟩ := Finset.mem_biUnion.mp (hI₁Y hQ)
      obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hQk
      obtain ⟨ℓ, hℓ, d', hd', rfl⟩ := (mem_prohibitedProgs_iff P L Q₀).mp hQ₀
      have hℓ1 : 2 < ℓ := (Finset.mem_Ioc.mp hℓ).1
      have hℓ2 : ℓ ≤ L := (Finset.mem_Ioc.mp hℓ).2
      have hd'_m := (mem_primProhibitedOfLen_iff P L ℓ d').mp hd'
      exact ⟨(k, ⟨⟨ℓ, by omega⟩, d'⟩), by dsimp; omega, hd'_m.1, hd'_m.2.1.2.2.2.2.1, rfl⟩
    let slotOf : Fin T_cut → Slot := fun t =>
      if h : t.1 < I₁.card then Classical.choose (hQ_wit (eI ⟨t.1, h⟩).1 (eI ⟨t.1, h⟩).2)
      else (0, ⟨0, Fin.elim0⟩)
    let kFn : Fin T_cut → Fin (2 * K + 1) := fun t => (slotOf t).1
    let ℓFn : Fin T_cut → Fin (L + 1) := fun t => (slotOf t).2.1
    let dseq : ∀ t : Fin T_cut, Fin (ℓFn t).1 → ℤ := fun t => (slotOf t).2.2
    let u := concatFinSeqs (fun t => (ℓFn t).1) dseq
    have hdseq_mem : ∀ t j, dseq t j ∈ signedPrimeProducts P := by
      intro t j
      have haux : ∀ (s : Slot) (hs : slotOf t = s) (hsp : ∀ k, s.2.2 k ∈ signedPrimeProducts P),
          dseq t j ∈ signedPrimeProducts P := by
        intro s hs hsp
        dsimp only [dseq, ℓFn] at j ⊢
        cases hs; exact hsp j
      by_cases h : t.1 < I₁.card
      · exact haux _ (dite_eq_left h) (Classical.choose_spec (hQ_wit (eI ⟨t.1, h⟩).1 (eI ⟨t.1, h⟩).2)).2.1
      · exact haux _ (dite_eq_right h) (fun k => Fin.elim0 k)
    refine ⟨(kFn, ℓFn), u, concatFinSeqs_mem _ _ hdseq_mem, ?_, ?_⟩
    · let S_im := Finset.univ.image fun t : Fin T_cut =>
        if (ℓFn t).1 = 0 then apUniv
        else apShift (prohibitedAP P (flatSlice u (lenOffset (fun s => (ℓFn s).1) t) (ℓFn t).1
          (lenOffset_add_le (fun s => (ℓFn s).1) t))) (partialSum d (kFn t))
      have hSim_eq : ∀ t : Fin T_cut,
          (if (ℓFn t).1 = 0 then apUniv
           else apShift (prohibitedAP P (flatSlice u (lenOffset (fun s => (ℓFn s).1) t) (ℓFn t).1
             (lenOffset_add_le (fun s => (ℓFn s).1) t))) (partialSum d (kFn t))) =
          if h : t.1 < I₁.card then (eI ⟨t.1, h⟩).1 else apUniv := by
        intro t
        rw [flatSlice_concatFinSeqs]
        by_cases h : t.1 < I₁.card
        · have hspec := Classical.choose_spec (hQ_wit (eI ⟨t.1, h⟩).1 (eI ⟨t.1, h⟩).2)
          have hslot : slotOf t = Classical.choose (hQ_wit (eI ⟨t.1, h⟩).1 (eI ⟨t.1, h⟩).2) := dite_eq_left h
          have hℓ_pos : (ℓFn t).1 ≠ 0 := by
            have := hspec.1; dsimp only [ℓFn]; rw [hslot]; omega
          rw [ite_eq_right hℓ_pos, dite_eq_left h]
          dsimp only [dseq, kFn, ℓFn]
          generalize_proofs; rw [hslot]; exact hspec.2.2.2
        · have hslot : slotOf t = (0, ⟨0, Fin.elim0⟩) := dite_eq_right h
          have hℓ0 : (ℓFn t).1 = 0 := by dsimp only [ℓFn]; rw [hslot]; rfl
          rw [ite_eq_left hℓ0, dite_eq_right h]
      have hSim_can : ∀ A ∈ S_im, IsCanonAP A := by
        intro A hA; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hA
        rw [hSim_eq t]; split_ifs with h
        · exact (hY _ (hI₁Y (eI ⟨t.1, h⟩).2)).1
        · exact isCanonAP_apUniv
      have hI₁_can : ∀ A ∈ I₁, IsCanonAP A := fun A hA => (hY A (hI₁Y hA)).1
      have hinter_eq : interAPFinset S_im = interAPFinset I₁ := by
        have hiff : ∀ n : ℤ, (∀ A ∈ S_im, apMem A n) ↔ (∀ A ∈ I₁, apMem A n) := by
          intro n; constructor
          · intro hall Q hQ
            let idx := eI.symm ⟨Q, hQ⟩
            have hlt : idx.1 < T_cut := lt_of_lt_of_le idx.2 hI₁card
            have hm := hall _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨idx.1, hlt⟩ : Fin T_cut)))
            rw [hSim_eq ⟨idx.1, hlt⟩, dite_eq_left idx.2] at hm
            simpa [idx] using hm
          · intro hall A hA
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hA
            rw [hSim_eq t]; split_ifs with h
            · exact hall _ (eI ⟨t.1, h⟩).2
            · exact apMem_apUniv n
        cases h1 : interAPFinset S_im with
        | none =>
          symm; rw [interAPFinset_eq_none_iff hI₁_can]; intro n hn
          exact (interAPFinset_eq_none_iff hSim_can).mp h1 n ((hiff n).mpr hn)
        | some A₁ =>
          obtain ⟨hA₁, _, _, hm1⟩ := interAPFinset_eq_some_spec hSim_can h1
          cases h2 : interAPFinset I₁ with
          | none =>
            exfalso; exact (interAPFinset_eq_none_iff hI₁_can).mp h2 A₁.1 ((hiff _).mp ((hm1 _).mp (apMem_self hA₁)))
          | some A₂ =>
            obtain ⟨hA₂, _, _, hm2⟩ := interAPFinset_eq_some_spec hI₁_can h2
            congr 1; exact ap_ext hA₁ hA₂ fun n => (hm1 n).trans ((hiff n).trans (hm2 n).symm)
      rw [hR₁o_eq, ← hI₁eq]; exact congrArg (fun X => optAPInter X (litAP P Lset d)) hinter_eq.symm
    · intro R₁' hR₁'
      have heq : R₁' = R₁ := Option.some.inj (hR₁'.symm.trans hR₁o_eq)
      subst heq
      obtain ⟨A₁, hA₁⟩ : ∃ A₁, interAPFinset I₁ = some A₁ := by
        cases h : interAPFinset I₁ with
        | none => rw [h] at hI₁eq; simp [optAPInter] at hI₁eq
        | some A₁ => exact ⟨A₁, rfl⟩
      have hA₁_spec := interAPFinset_eq_some_spec (fun A hA => (hY A (hI₁Y hA)).1) hA₁
      have hA₁_ap : apInter A₁ Q_L = some R₁' := by rw [hA₁, hQL] at hI₁eq; exact hI₁eq
      have hR₁_mod := (apInter_eq_some_spec hA₁_spec.1 hQL_can hA₁_ap).2.1
      rw [dStarSet_concatFinSeqs]
      ext p; simp only [Finset.mem_sdiff, Nat.mem_primeFactors, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hp_pr, hp_dvd, _⟩, hp_notP'⟩
        refine ⟨?_, hp_notP'⟩
        rw [hR₁_mod] at hp_dvd
        rcases (natPrime_dvd_lcm_iff hp_pr).mp hp_dvd with hpA₁ | hpQL
        · rw [hA₁_spec.2.1] at hpA₁
          obtain ⟨B, hBI₁, hpB⟩ := natPrime_dvd_finset_lcm hp_pr hpA₁
          let idx := eI.symm ⟨B, hBI₁⟩
          have hlt : idx.1 < T_cut := lt_of_lt_of_le idx.2 hI₁card
          refine ⟨⟨idx.1, hlt⟩, ?_⟩
          have hspec := Classical.choose_spec (hQ_wit (eI ⟨idx.1, idx.2⟩).1 (eI ⟨idx.1, idx.2⟩).2)
          have hslot : slotOf ⟨idx.1, hlt⟩ = Classical.choose (hQ_wit (eI ⟨idx.1, idx.2⟩).1 (eI ⟨idx.1, idx.2⟩).2) :=
            dite_eq_left idx.2
          have hBeq : (eI ⟨idx.1, idx.2⟩).1 = B := by simp [idx]
          have hBmod : B.2 = ∏ q ∈ dStarSet P (dseq ⟨idx.1, hlt⟩), q := by
            rw [← hBeq, ← hspec.2.2.2]
            have h1 := prohibitedAP_spec hP hspec.2.1 hspec.2.2.1
            dsimp only [dseq, ℓFn]; rw [hslot]; exact h1.2.1
          rw [hBmod] at hpB
          obtain ⟨q, hq, hpq⟩ := natPrime_dvd_finset_prod hp_pr hpB
          have hq_pr : Nat.Prime q := by
            obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hq
            exact dPrime_prime hP (hdseq_mem _ ij.1) ij.2
          rwa [(Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hpq]
        · exact False.elim (hp_notP' (hQL_sub_P' (Nat.mem_primeFactors.mpr ⟨hp_pr, hpQL, hQL_sf.ne_zero⟩)))
      · rintro ⟨⟨t, hpt⟩, hp_notP'⟩
        by_cases h : t.1 < I₁.card
        · have hspec := Classical.choose_spec (hQ_wit (eI ⟨t.1, h⟩).1 (eI ⟨t.1, h⟩).2)
          have hslot : slotOf t = Classical.choose (hQ_wit (eI ⟨t.1, h⟩).1 (eI ⟨t.1, h⟩).2) := dite_eq_left h
          have hp_pr : Nat.Prime p := by
            obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hpt
            exact dPrime_prime hP (hdseq_mem t ij.1) ij.2
          have hBmod : (eI ⟨t.1, h⟩).1.2 = ∏ q ∈ dStarSet P (dseq t), q := by
            rw [← hspec.2.2.2]
            have h1 := prohibitedAP_spec hP hspec.2.1 hspec.2.2.1
            dsimp only [dseq, ℓFn]; rw [hslot]; exact h1.2.1
          have hpB : p ∣ (eI ⟨t.1, h⟩).1.2 := hBmod ▸ Finset.dvd_prod_of_mem _ hpt
          exact ⟨⟨hp_pr, dvd_trans hpB (dvd_trans (hA₁_spec.2.1 ▸ Finset.dvd_lcm (eI ⟨t.1, h⟩).2)
            (hR₁_mod ▸ Nat.dvd_lcm_left _ _)), hR₁_sf.ne_zero⟩, hp_notP'⟩
        · exfalso; obtain ⟨⟨a, _⟩, _, _⟩ := Finset.mem_image.mp hpt
          have hslot : slotOf t = (0, ⟨0, Fin.elim0⟩) := dite_eq_right h
          dsimp only [ℓFn] at a; rw [hslot] at a; exact Fin.elim0 a
  -- Group `X₁` by `kl : KL`
  let klOf : Option (ℕ × ℕ) → KL := fun R₁o =>
    if h : R₁o ∈ X₁ then Classical.choose (hrep R₁o h) else (fun _ => 0, fun _ => 0)
  rw [← Finset.sum_fiberwise_of_maps_to (g := klOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hkl_fib : ∀ kl : KL,
      ∑ R₁o ∈ X₁.filter (fun R₁o => klOf R₁o = kl),
        (match R₁o with | none => (0 : ℝ) | some R₁ => ∏ p ∈ R₁.2.primeFactors \ P', (1 / (p : ℝ))) ≤
      (2 : ℝ) ^ (T_cut * L) * ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
        (2 : ℝ) ^ (T_cut * L * J') * ((P'.card + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
        (max 1 V) ^ (T_cut * L * J') := by
    intro kl
    let F := X₁.filter (fun R₁o => klOf R₁o = kl)
    let M := ∑ t : Fin T_cut, (kl.2 t).1
    have hM_le : M ≤ T_cut * L := by
      calc M = ∑ t : Fin T_cut, (kl.2 t).1 := rfl
        _ ≤ ∑ _t : Fin T_cut, L := Finset.sum_le_sum fun t _ => Nat.le_of_lt_succ (kl.2 t).2
        _ = T_cut * L := by simp
    have hu_ex : ∀ R₁o ∈ F, ∃ u : Fin M → ℤ,
        (∀ i, u i ∈ signedPrimeProducts P) ∧
        R₁o = optAPInter (interAPFinset (Finset.univ.image fun t : Fin T_cut =>
          if (kl.2 t).1 = 0 then apUniv
          else apShift (prohibitedAP P (flatSlice u (lenOffset (fun s => (kl.2 s).1) t) (kl.2 t).1
            (lenOffset_add_le (fun s => (kl.2 s).1) t))) (partialSum d (kl.1 t)))) (litAP P Lset d) ∧
        (∀ R₁, R₁o = some R₁ → R₁.2.primeFactors \ P' = dStarSet P u \ P') := by
      intro R₁o hR₁o
      have hX := (Finset.mem_filter.mp hR₁o).1
      have hkl_eq : Classical.choose (hrep R₁o hX) = kl := by
        have h := (Finset.mem_filter.mp hR₁o).2; dsimp only [klOf] at h; rwa [dite_eq_left hX] at h
      have hspec := Classical.choose_spec (hrep R₁o hX)
      rw [hkl_eq] at hspec; exact hspec
    let uOf : Option (ℕ × ℕ) → (Fin M → ℤ) := fun R₁o =>
      if h : R₁o ∈ F then Classical.choose (hu_ex R₁o h) else fun _ => 0
    have hu_inj : Set.InjOn uOf (F : Set (Option (ℕ × ℕ))) := by
      intro Ra hRa Rb hRb heq
      have hRa' : Ra ∈ F := Finset.mem_coe.mp hRa
      have hRb' : Rb ∈ F := Finset.mem_coe.mp hRb
      have h1 := Classical.choose_spec (hu_ex Ra hRa')
      have h2 := Classical.choose_spec (hu_ex Rb hRb')
      have heq' : Classical.choose (hu_ex Ra hRa') = Classical.choose (hu_ex Rb hRb') := by
        dsimp only [uOf] at heq; rwa [dite_eq_left hRa', dite_eq_left hRb'] at heq
      rw [h1.2.1, h2.2.1, heq']
    have hsum_u : ∑ R₁o ∈ F, (match R₁o with | none => (0 : ℝ) | some R₁ => ∏ p ∈ R₁.2.primeFactors \ P', (1 / (p : ℝ))) =
        ∑ u ∈ F.image uOf, ∏ p ∈ dStarSet P u \ P', (1 / (p : ℝ)) := by
      rw [Finset.sum_image (f := fun u => ∏ p ∈ dStarSet P u \ P', (1 / (p : ℝ))) hu_inj]
      apply Finset.sum_congr rfl; intro R₁o hR₁o
      have hspec := Classical.choose_spec (hu_ex R₁o hR₁o)
      have hu_eq : uOf R₁o = Classical.choose (hu_ex R₁o hR₁o) := dite_eq_left hR₁o
      rw [hu_eq]
      obtain ⟨Rw, hRw_Bne, hRw_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR₁o).1
      obtain ⟨_, R₁, _, hRw_R₁, _, _, _, _, _, _, _, _, _, _, _⟩ := hBne_spec Rw hRw_Bne
      have hR₁o_some : R₁o = some R₁ := hRw_eq.symm.trans hRw_R₁
      have hpf := hspec.2.2 R₁ hR₁o_some
      rw [← hpf]
      conv_lhs => rw [hR₁o_some]
    rw [hsum_u]
    have hbd := sum_prod_inv_sdiff_le hP P' (F.image uOf) (by
      intro u hu; obtain ⟨R₁o, hR₁o, rfl⟩ := Finset.mem_image.mp hu
      rw [show uOf R₁o = Classical.choose (hu_ex R₁o hR₁o) from dite_eq_left hR₁o]
      exact (Classical.choose_spec (hu_ex R₁o hR₁o)).1)
    have hMJ_le : M * J' ≤ T_cut * L * J' := Nat.mul_le_mul_right J' hM_le
    have h1 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (T_cut * L) := pow_le_pow_right₀ (by norm_num) hM_le
    have h2 : ((M * J' + 1 : ℕ) : ℝ) ^ (M * J') ≤ ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (T_cut * L * J') :=
      calc ((M * J' + 1 : ℕ) : ℝ) ^ (M * J')
          ≤ ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (M * J') := by
              apply pow_le_pow_left₀ (by positivity); exact_mod_cast Nat.add_le_add_right hMJ_le 1
        _ ≤ ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (T_cut * L * J') :=
              pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) hMJ_le
    have h3 : (2 : ℝ) ^ (M * J') ≤ (2 : ℝ) ^ (T_cut * L * J') := pow_le_pow_right₀ (by norm_num) hMJ_le
    have h4 : ((P'.card + 1 : ℕ) : ℝ) ^ (M * J') ≤ ((P'.card + 1 : ℕ) : ℝ) ^ (T_cut * L * J') :=
      pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) hMJ_le
    have h5 : (max 1 V) ^ (M * J') ≤ (max 1 V) ^ (T_cut * L * J') :=
      pow_le_pow_right₀ (le_max_left 1 V) hMJ_le
    have hmax0 : 0 ≤ max 1 V := le_trans zero_le_one (le_max_left 1 V)
    exact le_trans hbd (by gcongr)
  calc ∑ kl : KL, ∑ R₁o ∈ X₁.filter (fun R₁o => klOf R₁o = kl),
          (match R₁o with | none => (0 : ℝ) | some R₁ => ∏ p ∈ R₁.2.primeFactors \ P', (1 / (p : ℝ)))
      ≤ ∑ _kl : KL, ((2 : ℝ) ^ (T_cut * L) * ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
          (2 : ℝ) ^ (T_cut * L * J') * ((P'.card + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
          (max 1 V) ^ (T_cut * L * J')) := Finset.sum_le_sum fun kl _ => hkl_fib kl
    _ = ((Fintype.card KL : ℕ) : ℝ) * ((2 : ℝ) ^ (T_cut * L) * ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
          (2 : ℝ) ^ (T_cut * L * J') * ((P'.card + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
          (max 1 V) ^ (T_cut * L * J')) := by simp
    _ = (((2 * K + 1 : ℕ) : ℝ) ^ T_cut * ((L + 1 : ℕ) : ℝ) ^ T_cut *
          (2 : ℝ) ^ (T_cut * L) * ((T_cut * L * J' + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
          (2 : ℝ) ^ (T_cut * L * J') * ((P'.card + 1 : ℕ) : ℝ) ^ (T_cut * L * J') *
          (max 1 V) ^ (T_cut * L * J')) := by
          have hcardKL : Fintype.card KL = (2 * K + 1) ^ T_cut * (L + 1) ^ T_cut := by
            simp [KL, Fintype.card_prod, Fintype.card_pi]
          rw [hcardKL]; push_cast; ring

/-- Concrete non-vacuity witness for `pilatte_lemma_13_5`:
for `K = 1, J' = 1, P = {3}, L = 2, T_cut = 1, P' = {3}`, `d = (3, -3) ∈ D_{∅, univ, 1}` satisfies
the exact Lemma 13.5 bound. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3}
    let d : Fin (2 * 1) → ℤ := ![3, -3]
    ∑ R ∈ (boundaryXd P 2 Finset.univ d 1).filter (fun R => optAPInter R (litAP P Finset.univ d) ≠ none),
      (match R with | none => (0 : ℝ) | some Q => ∏ p ∈ Q.2.primeFactors \ ({3} : Finset ℕ), (1 / (p : ℝ))) ≤
      (2 : ℝ) ^ (2 * 1 * 1 + 1 * 2 * 1) *
      (((2 * 1 + 1 : ℕ) : ℝ) ^ 1 * ((2 + 1 : ℕ) : ℝ) ^ 1 *
        (2 : ℝ) ^ (1 * 2) * ((1 * 2 * 1 + 1 : ℕ) : ℝ) ^ (1 * 2 * 1) *
        (2 : ℝ) ^ (1 * 2 * 1) * ((({3} : Finset ℕ).card + 1 : ℕ) : ℝ) ^ (1 * 2 * 1) *
        (max 1 (1 : ℝ)) ^ (1 * 2 * 1)) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3} : Finset ℕ)) 2 5 1 := by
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
  exact pilatte_lemma_13_5 hP hd le_rfl {3} (by
    intro ⟨i, j⟩ _; fin_cases i <;> fin_cases j <;> simp [h3_0, h3_1])

end

end BallotBessel.PilatteWalks
