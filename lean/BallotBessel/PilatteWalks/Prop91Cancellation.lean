/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.PilatteWalks.SinglePrimeCancellation

/-!
# Pilatte §9.2: Cancellation over `Y_L` (Proposition 9.1)

This module proves **Pilatte Proposition 9.1** (`arXiv:2310.19357`, §9):
combining the combinatorial sieve (`pilatte_lemma_9_4_1_2`, `pilatte_lemma_9_4_3`), the sieve
remainder bound (`pilatte_lemma_9_4_4`), and single-prime cancellation over arithmetic progressions
(`pilatte_lemma_9_2`), whenever `S ⊔ Lset ⊔ U = Fin (2 * K) × Fin J'`, `1 ≤ T_cut`,
`10 * U.card ≤ T_cut`, `J' * L * T_cut < S.card`, `L < H₀`, and the interval length `N` satisfies
`H ^ (4 * K * J' + J' * L * (T_cut + 1)) ≤ N`, the sum `E_{S,L,U,r}` over `Y_L` is bounded by the
`N`-independent main-term error `prop91MainBound` plus the boundary sieve remainder `F₂`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

noncomputable section

/-- Explicit main-term bound (`F₁`) for **Pilatte Proposition 9.1**. -/
def prop91MainBound (J' K L T_cut : ℕ) (H : ℝ) : ℝ :=
  (2 * H ^ J') ^ (2 * K) *
    ((2 * H ^ (2 * K * J' + J' * L * T_cut)) ^ 2 + 1) *
    (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
    H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut)

private lemma prop91_per_walk_split {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ}
    {S Lset U : Finset (Fin (2 * K) × Fin J')} {r T_cut : ℕ}
    (hT : 1 ≤ T_cut) (a b : ℤ)
    {d : Fin (2 * K) → ℤ} (hd : InDSLr P L K S Lset r d) :
    |innerSumSLU P L a b Lset U d| ≤
      (∑ R ∈ Xd P L Lset d T_cut,
        match R with
        | none => 0
        | some Q =>
          |sieveCoeff (shiftedProgs P L d) Q| *
          |∑ n ∈ (Finset.Icc a b).filter (fun n =>
              apMem Q n ∧
              (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
              (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))),
            ∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)|) +
      (∑ R ∈ (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none),
        match R with
        | none => 0
        | some Q =>
          (3 : ℝ) ^ Q.2.primeFactors.card *
          ∑ n ∈ (Finset.Icc a b).filter (fun n =>
              apMem Q n ∧
              (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
              (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))),
            |∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)|) := by
  classical
  let I_LU := (Finset.Icc a b).filter fun n =>
    (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
    (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))
  let f : ℤ → ℝ := fun n =>
    ∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)
  let gY : ℤ → ℝ := fun n => if ∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L then 1 else 0
  let gX : ℤ → ℝ := fun n =>
    ∑ R ∈ Xd P L Lset d T_cut, match R with
      | none => 0
      | some Q => sieveCoeff (shiftedProgs P L d) Q * (if apMem Q n then 1 else 0)
  have hinner_eq : innerSumSLU P L a b Lset U d = ∑ n ∈ I_LU, gY n * f n := by
    unfold innerSumSLU
    have hfilt : (I_LU.filter fun n => ∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L) =
        (Finset.Icc a b).filter (fun n =>
          (∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L) ∧
          (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
          (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))) := by
      ext n; simp only [I_LU, Finset.mem_filter]; tauto
    rw [← hfilt, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n _
    dsimp only [gY, f]; split_ifs <;> ring
  rw [hinner_eq]
  have hdecomp : ∑ n ∈ I_LU, gY n * f n =
      (∑ n ∈ I_LU, gX n * f n) + ∑ n ∈ I_LU, (gY n - gX n) * f n := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n _; ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hswap : ∑ n ∈ I_LU, gX n * f n =
        ∑ R ∈ Xd P L Lset d T_cut,
          match R with
          | none => 0
          | some Q =>
            sieveCoeff (shiftedProgs P L d) Q *
            ∑ n ∈ (Finset.Icc a b).filter (fun n =>
              apMem Q n ∧
              (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
              (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))), f n := by
      dsimp only [gX]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro R _
      cases R with
      | none => simp
      | some Q =>
        dsimp only
        have hfiltQ : I_LU.filter (fun n => apMem Q n) =
            (Finset.Icc a b).filter (fun n =>
              apMem Q n ∧
              (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
              (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))) := by
          ext n; simp only [I_LU, Finset.mem_filter]; tauto
        rw [← hfiltQ, Finset.mul_sum, Finset.sum_filter (s := I_LU)]
        apply Finset.sum_congr rfl; intro n _
        split_ifs <;> ring
    rw [hswap]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun R _ => ?_)
    cases R with
    | none => simp
    | some Q => dsimp only; rw [abs_mul]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ n ∈ I_LU, |(gY n - gX n) * f n| ≤
        (∑ R ∈ (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none),
          match R with
          | none => 0
          | some Q => (3 : ℝ) ^ Q.2.primeFactors.card * (if apMem Q n then 1 else 0)) * |f n| := by
      intro n hn
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (pilatte_lemma_9_4_3 hP hd hT n (Finset.mem_filter.mp hn).2.1) (abs_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro R _
    cases R with
    | none => simp
    | some Q =>
      dsimp only
      have hfiltQ : I_LU.filter (fun n => apMem Q n) =
          (Finset.Icc a b).filter (fun n =>
            apMem Q n ∧
            (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
            (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))) := by
        ext n; simp only [I_LU, Finset.mem_filter]; tauto
      rw [← hfiltQ, Finset.mul_sum, Finset.sum_filter (s := I_LU)]
      apply Finset.sum_le_sum; intro n _
      split_ifs <;> simp [f]

/-- **Pilatte Proposition 9.1 (`arXiv:2310.19357`, §9):**
When `S ⊔ Lset ⊔ U = Fin (2 * K) × Fin J'`, `1 ≤ T_cut`, `10 * U.card ≤ T_cut`,
`J' * L * T_cut < S.card`, `L < H₀`, and the interval length `N = (Finset.Icc a b).card` satisfies
`H ^ (4 * K * J' + J' * L * (T_cut + 1)) ≤ N`, the sum `E_{S,L,U,r}` over `Y_L` satisfies:
`E_SLUr P L a b S Lset U r ≤ prop91MainBound J' K L T_cut H + (3 ^ (2*K*J' + J'*L*(T_cut+1)) * 2^(S.card + 1) * N) * sieveRemainderBound J' K L T_cut H₀ H V`. -/
theorem pilatte_prop_9_1 {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H)
    {L : ℕ} (hLH₀ : (L : ℝ) < H₀)
    {S Lset U : Finset (Fin (2 * K) × Fin J')} (hpart : IsPartition3 S Lset U) {r : ℕ}
    {T_cut : ℕ} (hT : 1 ≤ T_cut) (hUT : 10 * U.card ≤ T_cut)
    (hS_large : J' * L * T_cut < S.card)
    (a b : ℤ)
    (hN_ge : H ^ (4 * K * J' + J' * L * (T_cut + 1)) ≤ ((Finset.Icc a b).card : ℝ)) :
    E_SLUr P L a b S Lset U r ≤
      prop91MainBound J' K L T_cut H +
      (3 : ℝ) ^ (2 * K * J' + J' * L * (T_cut + 1)) * (2 : ℝ) ^ (S.card + 1) *
        ((Finset.Icc a b).card : ℝ) * sieveRemainderBound J' K L T_cut H₀ H V := by
  classical
  let N := (Finset.Icc a b).card
  let main_d : (Fin (2 * K) → ℤ) → ℝ := fun d =>
    ∑ R ∈ Xd P L Lset d T_cut,
      match R with
      | none => 0
      | some Q =>
        |sieveCoeff (shiftedProgs P L d) Q| *
        |∑ n ∈ (Finset.Icc a b).filter (fun n =>
            apMem Q n ∧
            (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
            (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))),
          ∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)|
  let rem_d : (Fin (2 * K) → ℤ) → ℝ := fun d =>
    ∑ R ∈ (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none),
      match R with
      | none => 0
      | some Q =>
        (3 : ℝ) ^ Q.2.primeFactors.card *
        ∑ n ∈ (Finset.Icc a b).filter (fun n =>
            apMem Q n ∧
            (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
            (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))),
          |∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)|
  unfold E_SLUr
  refine (Finset.sum_le_sum fun d hd =>
    prop91_per_walk_split hP hT a b ((mem_D_SLr_iff P L K S Lset r d).mp hd)).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · -- Part A: Bound `∑ d ∈ D_SLr, main_d d ≤ prop91MainBound J' K L T_cut H`
    have hmain_d : ∀ d ∈ D_SLr P L K S Lset r,
        main_d d ≤
          ((2 * H ^ (2 * K * J' + J' * L * T_cut)) ^ 2 + 1) *
          (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
          H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut) := by
      intro d hd_mem
      have hd := (mem_D_SLr_iff P L K S Lset r d).mp hd_mem
      have hterm : ∀ R ∈ Xd P L Lset d T_cut,
          (match R with
           | none => (0 : ℝ)
           | some Q =>
             |sieveCoeff (shiftedProgs P L d) Q| *
             |∑ n ∈ (Finset.Icc a b).filter (fun n =>
                 apMem Q n ∧
                 (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
                 (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))),
               ∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)|) ≤
          (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
          H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut) := by
        intro R hR
        cases R with
        | none => positivity
        | some Q =>
          dsimp only
          obtain ⟨hRic, hlt⟩ := (mem_Xd_iff P L Lset d T_cut (some Q)).mp hR
          obtain ⟨A, hA_sub, hA_eq⟩ := Finset.mem_image.mp hRic
          have hA_can : ∀ P' ∈ A, IsCanonAP P' := fun P' hP' =>
            (shiftedProgs_spec hP L d (Finset.mem_powerset.mp hA_sub hP')).1
          have hA_sf : ∀ P' ∈ A, Squarefree P'.2 := fun P' hP' =>
            (shiftedProgs_spec hP L d (Finset.mem_powerset.mp hA_sub hP')).2.1
          have hQ_spec := interAPFinset_eq_some_spec hA_can hA_eq
          have hQ_sf : Squarefree Q.2 := hQ_spec.2.2.1 hA_sf
          obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, rankD P L Lset d (some Q) = (t : WithTop ℕ) := by
            cases hr : rankD P L Lset d (some Q) with
            | top => rw [hr] at hlt; exact False.elim (not_top_lt hlt)
            | coe t => exact ⟨t, rfl⟩
          have ht_lt : t < T_cut := by rw [ht_eq] at hlt; exact WithTop.coe_lt_coe.mp hlt
          obtain ⟨hS_pf, hQ_pf⟩ := pilatte_lemma_9_4_1_2 hP hpart.1 hd hRic ht_eq
          have hex_ij : ∃ ij ∈ S, ¬ (dPrime P (d ij.1) ij.2 ∣ Q.2) := by
            by_contra hall; push Not at hall
            have hinj_S : Set.InjOn (fun ij : Fin (2 * K) × Fin J' => dPrime P (d ij.1) ij.2) ↑S := by
              intro ij₁ h1 ij₂ h2 heq
              have hsing : ij₁ ∈ singleIndices P d := hd.2.1.symm ▸ h1
              exact ((Finset.mem_filter.mp hsing).2 ij₂ heq.symm).symm
            have hsub_pf : S.image (fun ij => dPrime P (d ij.1) ij.2) ⊆
                Q.2.primeFactors.filter (fun p => p ∈ S.image (fun ij => dPrime P (d ij.1) ij.2)) := by
              intro p hp
              obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hp
              refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨?_, hall ij hij, hQ_spec.1.1.ne'⟩, hp⟩
              exact (hP.1 ij.2 _ (prime_dvd_natAbs_unique hP (hd.1 ij.1) ij.2).1).1
            have hcard_S : S.card ≤ J' * L * t := by
              calc S.card
                  = (S.image fun ij => dPrime P (d ij.1) ij.2).card := (Finset.card_image_of_injOn hinj_S).symm
                _ ≤ (Q.2.primeFactors.filter (fun p => p ∈ S.image (fun ij => dPrime P (d ij.1) ij.2))).card :=
                    Finset.card_le_card hsub_pf
                _ ≤ J' * L * t := hS_pf
            have hmul : J' * L * t ≤ J' * L * T_cut := Nat.mul_le_mul_left _ ht_lt.le
            omega
          obtain ⟨⟨i₀, j₀⟩, h0_S, hndvd⟩ := hex_ij
          have h92 := pilatte_lemma_9_2 hP hpart hd hQ_spec.1 hQ_sf h0_S hndvd a b
          have hcoeff : |sieveCoeff (shiftedProgs P L d) Q| ≤ (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) := by
            have hY : ∀ P' ∈ shiftedProgs P L d, IsCanonAP P' ∧ Squarefree P'.2 := fun P' hP' =>
              ⟨(shiftedProgs_spec hP L d hP').1, (shiftedProgs_spec hP L d hP').2.1⟩
            refine (abs_sieveCoeff_le hY Q).trans ?_
            exact pow_le_pow_right₀ (by norm_num)
              (le_trans hQ_pf (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht_lt.le) _))
          have hdStar_le : ((∏ p ∈ dStarSet P d, p : ℕ) : ℝ) ≤ H ^ (2 * K * J') := by
            refine (prod_primes_le_pow hP fun p hp => ?_).trans (pow_le_pow_right₀ hH ?_)
            · obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hp
              exact ⟨ij.2, (prime_dvd_natAbs_unique hP (hd.1 ij.1) ij.2).1⟩
            · unfold dStarSet
              exact le_trans Finset.card_image_le (by simp [Fintype.card_prod])
          have hQ2_le : (Q.2 : ℝ) ≤ H ^ (2 * K * J' + J' * L * T_cut) := by
            rw [← Nat.prod_primeFactors_of_squarefree hQ_sf]
            exact (prod_primes_le_pow hP (fun p hp => interClosure_prime_mem hP L d hRic hp)).trans
              (pow_le_pow_right₀ hH (le_trans hQ_pf (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht_lt.le) _)))
          calc |sieveCoeff (shiftedProgs P L d) Q| *
                |∑ n ∈ (Finset.Icc a b).filter _, _|
              ≤ (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
                (((∏ p ∈ dStarSet P d, p : ℕ) : ℝ) * (Q.2 : ℝ)) :=
                  mul_le_mul hcoeff h92 (abs_nonneg _) (by positivity)
            _ ≤ (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
                (H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut)) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul hdStar_le hQ2_le (Nat.cast_nonneg _) (by positivity))
                    (by positivity)
            _ = (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
                H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut) := by ring
      calc main_d d
          ≤ ∑ _R ∈ Xd P L Lset d T_cut,
              (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
              H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut) := Finset.sum_le_sum hterm
        _ = ((Xd P L Lset d T_cut).card : ℝ) *
              ((2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
               H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut)) := by simp
        _ ≤ ((2 * H ^ (2 * K * J' + J' * L * T_cut)) ^ 2 + 1) *
              ((2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
               H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut)) :=
              mul_le_mul_of_nonneg_right (card_Xd_le hP hH hpart.1 hd T_cut) (by positivity)
        _ = ((2 * H ^ (2 * K * J' + J' * L * T_cut)) ^ 2 + 1) *
              (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
              H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut) := by ring
    calc ∑ d ∈ D_SLr P L K S Lset r, main_d d
        ≤ ∑ _d ∈ D_SLr P L K S Lset r,
            ((2 * H ^ (2 * K * J' + J' * L * T_cut)) ^ 2 + 1) *
            (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
            H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut) := Finset.sum_le_sum hmain_d
      _ = ((D_SLr P L K S Lset r).card : ℝ) *
            (((2 * H ^ (2 * K * J' + J' * L * T_cut)) ^ 2 + 1) *
             (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
             H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut)) := by simp
      _ ≤ (2 * H ^ J') ^ (2 * K) *
            (((2 * H ^ (2 * K * J' + J' * L * T_cut)) ^ 2 + 1) *
             (2 : ℝ) ^ (2 * K * J' + J' * L * T_cut) *
             H ^ (2 * K * J') * H ^ (2 * K * J' + J' * L * T_cut)) :=
            mul_le_mul_of_nonneg_right (card_D_SLr_le hP hH L S Lset r) (by positivity)
      _ = prop91MainBound J' K L T_cut H := by unfold prop91MainBound; ring
  · -- Part B: Bound `∑ d ∈ D_SLr, rem_d d` via `pilatte_lemma_9_4_4`
    have hrem_d : ∀ d ∈ D_SLr P L K S Lset r,
        rem_d d ≤
          ((3 : ℝ) ^ (2 * K * J' + J' * L * (T_cut + 1)) * (2 : ℝ) ^ (S.card + 1) * (N : ℝ)) *
          ∑ R ∈ (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none),
            match R with
            | none => (0 : ℝ)
            | some Q => ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ)) := by
      intro d hd_mem
      have hd := (mem_D_SLr_iff P L K S Lset r d).mp hd_mem
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro R hR
      obtain ⟨hR_bd, _⟩ := Finset.mem_filter.mp hR
      cases R with
      | none => simp
      | some Q =>
        dsimp only
        obtain ⟨hRic, _, R', hR'_X, P_sh, hP_sh, hQ_inter⟩ := Finset.mem_filter.mp hR_bd
        obtain ⟨hR'_ic, hR'_lt⟩ := (mem_Xd_iff P L Lset d T_cut R').mp hR'_X
        have hQ_pf_le : Q.2.primeFactors.card ≤ 2 * K * J' + J' * L * (T_cut + 1) := by
          cases R' with
          | none => simp [optAPInter] at hQ_inter
          | some Q' =>
            obtain ⟨A', hA'_sub, hA'_eq⟩ := Finset.mem_image.mp hR'_ic
            have hQ'_can : IsCanonAP Q' :=
              (interAPFinset_eq_some_spec (fun X hX => (shiftedProgs_spec hP L d (Finset.mem_powerset.mp hA'_sub hX)).1) hA'_eq).1
            have hP_spec := shiftedProgs_spec hP L d hP_sh
            have hmod := (apInter_eq_some_spec hQ'_can hP_spec.1 (by simpa [optAPInter] using hQ_inter.symm)).2.1
            obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, rankD P L Lset d (some Q') = (t : WithTop ℕ) := by
              cases hr : rankD P L Lset d (some Q') with
              | top => rw [hr] at hR'_lt; exact False.elim (not_top_lt hR'_lt)
              | coe t => exact ⟨t, rfl⟩
            have ht_lt : t < T_cut := by rw [ht_eq] at hR'_lt; exact WithTop.coe_lt_coe.mp hR'_lt
            have hQ'_pf := (pilatte_lemma_9_4_1_2 hP hpart.1 hd hR'_ic ht_eq).2
            have hsub : Q.2.primeFactors ⊆ Q'.2.primeFactors ∪ P_sh.2.primeFactors := by
              intro p hp
              have hp_pr := Nat.prime_of_mem_primeFactors hp
              have hdvd : p ∣ Nat.lcm Q'.2 P_sh.2 := hmod ▸ Nat.dvd_of_mem_primeFactors hp
              rcases (natPrime_dvd_lcm_iff hp_pr).mp hdvd with h1 | h2
              · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp_pr, h1, hQ'_can.1.ne'⟩)
              · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_pr, h2, hP_spec.1.1.ne'⟩)
            calc Q.2.primeFactors.card
                ≤ Q'.2.primeFactors.card + P_sh.2.primeFactors.card :=
                    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
              _ ≤ (2 * K * J' + J' * L * t) + J' * L := Nat.add_le_add hQ'_pf hP_spec.2.2
              _ ≤ 2 * K * J' + J' * L * (T_cut + 1) := by
                    have : J' * L * t ≤ J' * L * T_cut := Nat.mul_le_mul_left _ ht_lt.le
                    have : J' * L * (T_cut + 1) = J' * L * T_cut + J' * L := by ring
                    omega
        have hinner_le :
            ∑ n ∈ (Finset.Icc a b).filter (fun n =>
              apMem Q n ∧
              (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
              (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))),
              |∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)| ≤
            (2 : ℝ) ^ (S.card + 1) * (N : ℝ) * ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ)) := by
          have hpt : ∀ n ∈ (Finset.Icc a b).filter (fun n =>
              apMem Q n ∧
              (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
              (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))),
              |∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)| ≤
              ∑ S₁ ∈ S.powerset,
                (if ∀ ij ∈ S₁, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) *
                ∏ ij ∈ U ∪ (S \ S₁), (1 / (dPrime P (d ij.1) ij.2 : ℝ)) := fun n hn =>
            abs_prod_centeredFactor_le_sieve_expand hP hpart hd.1 n (Finset.mem_filter.mp hn).2.2.2
          refine (Finset.sum_le_sum hpt).trans ?_
          rw [Finset.sum_comm]
          have hS₁_le : ∀ S₁ ∈ S.powerset,
              ∑ n ∈ (Finset.Icc a b).filter (fun n =>
                apMem Q n ∧
                (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
                (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))),
                (if ∀ ij ∈ S₁, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) *
                ∏ ij ∈ U ∪ (S \ S₁), (1 / (dPrime P (d ij.1) ij.2 : ℝ)) ≤
              2 * (N : ℝ) * ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ)) := by
            intro S₁ _
            rw [← Finset.sum_mul]
            let A := Q.2.primeFactors ∪ (Lset ∪ S₁).image (fun ij => dPrime P (d ij.1) ij.2)
            let M := ∏ p ∈ A, p
            have hA_sub : A ⊆ Q.2.primeFactors ∪ dStarSet P d :=
              Finset.union_subset_union_right fun p hp => by
                obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hp; exact dPrime_mem_dStarSet P d ij.1 ij.2
            have hA_pr : ∀ p ∈ A, Nat.Prime p ∧ ∃ j : Fin J', p ∈ P j := by
              intro p hp
              rcases Finset.mem_union.mp hp with hpQ | hpD
              · exact ⟨Nat.prime_of_mem_primeFactors hpQ, interClosure_prime_mem hP L d hRic hpQ⟩
              · obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hpD
                have hmem := (prime_dvd_natAbs_unique hP (hd.1 ij.1) ij.2).1
                exact ⟨(hP.1 ij.2 _ hmem).1, ij.2, hmem⟩
            have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hA_pr p hp).1.pos
            have hA_card : A.card ≤ 4 * K * J' + J' * L * (T_cut + 1) := by
              calc A.card
                  ≤ (Q.2.primeFactors ∪ dStarSet P d).card := Finset.card_le_card hA_sub
                _ ≤ Q.2.primeFactors.card + (dStarSet P d).card := Finset.card_union_le _ _
                _ ≤ (2 * K * J' + J' * L * (T_cut + 1)) + 2 * K * J' := by
                      refine Nat.add_le_add hQ_pf_le ?_
                      unfold dStarSet; exact le_trans Finset.card_image_le (by simp [Fintype.card_prod])
                _ = 4 * K * J' + J' * L * (T_cut + 1) := by ring
            have hM_le_N : (M : ℝ) ≤ (N : ℝ) :=
              (prod_primes_le_pow hP fun p hp => (hA_pr p hp).2).trans
                ((pow_le_pow_right₀ hH hA_card).trans hN_ge)
            let Hits := (Finset.Icc a b).filter (fun n =>
              apMem Q n ∧
              (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
              (∀ ij ∈ S₁, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))
            have hcnt_le :
                (∑ n ∈ (Finset.Icc a b).filter (fun n =>
                  apMem Q n ∧
                  (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
                  (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))),
                  (if ∀ ij ∈ S₁, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0)) ≤
                2 * (N : ℝ) / (M : ℝ) := by
              rw [Finset.sum_boole]
              have hsub_hits : ((Finset.Icc a b).filter (fun n =>
                  apMem Q n ∧
                  (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
                  (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ)))).filter
                  (fun n => ∀ ij ∈ S₁, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ⊆ Hits := by
                intro n hn; simp only [Hits, Finset.mem_filter] at hn ⊢; tauto
              refine (Nat.cast_le.mpr (Finset.card_le_card hsub_hits)).trans ?_
              by_cases hne : Hits.Nonempty
              · obtain ⟨n₀, hn₀⟩ := hne
                obtain ⟨_, hQ0, hL0, hS0⟩ := Finset.mem_filter.mp hn₀
                have hQ_can : IsCanonAP Q := by
                  obtain ⟨A₀, hA₀_sub, hA₀_eq⟩ := Finset.mem_image.mp hRic
                  exact (interAPFinset_eq_some_spec (fun X hX =>
                    (shiftedProgs_spec hP L d (Finset.mem_powerset.mp hA₀_sub hX)).1) hA₀_eq).1
                let P_M : ℕ × ℕ := ((n₀ % (M : ℤ)).toNat, M)
                have hPM_can : IsCanonAP P_M := by
                  refine ⟨hM_pos, ?_⟩
                  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
                  have hlt := Int.emod_lt_of_pos n₀ hMZ
                  have hnn := Int.emod_nonneg n₀ hMZ.ne'
                  dsimp only [P_M]; omega
                have hHits_sub : Hits ⊆ (Finset.Icc a b).filter (fun n => apMem P_M n) := by
                  intro n hn
                  obtain ⟨hIcc, hQn, hLn, hSn⟩ := Finset.mem_filter.mp hn
                  refine Finset.mem_filter.mpr ⟨hIcc, ?_⟩
                  rw [apMem_iff_dvd hPM_can]
                  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
                  have hcast_r : (((n₀ % (M : ℤ)).toNat : ℕ) : ℤ) = n₀ % (M : ℤ) :=
                    Int.toNat_of_nonneg (Int.emod_nonneg n₀ hMZ.ne')
                  dsimp only [P_M]; rw [hcast_r]
                  have hdvd_diff : (M : ℤ) ∣ n - n₀ :=
                    prod_primes_dvd_int_of_dvd fun p hp => by
                      refine ⟨(hA_pr p hp).1, ?_⟩
                      rcases Finset.mem_union.mp hp with hpQ | hpD
                      · have hdQ : (Q.2 : ℤ) ∣ n - n₀ := by
                          have h1 := (apMem_iff_dvd hQ_can n).mp hQn
                          have h2 := (apMem_iff_dvd hQ_can n₀).mp hQ0
                          have := dvd_sub h1 h2; convert this using 1; ring
                        exact dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors hpQ)) hdQ
                      · obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hpD
                        have h1 : ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ :=
                          (Finset.mem_union.mp hij).elim (hLn ij) (hSn ij)
                        have h2 : ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n₀ + partialSum d ij.1.succ :=
                          (Finset.mem_union.mp hij).elim (hL0 ij) (hS0 ij)
                        have := dvd_sub h1 h2; convert this using 1; ring
                  have hmod0 : (M : ℤ) ∣ n₀ - n₀ % (M : ℤ) :=
                    ⟨n₀ / (M : ℤ), by have := Int.mul_ediv_add_emod n₀ (M : ℤ); linarith⟩
                  have := dvd_add hdvd_diff hmod0; convert this using 1; ring
                calc (Hits.card : ℝ)
                    ≤ (((Finset.Icc a b).filter (fun n => apMem P_M n)).card : ℝ) :=
                        Nat.cast_le.mpr (Finset.card_le_card hHits_sub)
                  _ ≤ (N : ℝ) / (M : ℝ) + 1 := ap_card_Icc_le_real hPM_can a b
                  _ ≤ (N : ℝ) / (M : ℝ) + (N : ℝ) / (M : ℝ) := by
                        have h1le : (1 : ℝ) ≤ (N : ℝ) / (M : ℝ) :=
                          (one_le_div (by exact_mod_cast hM_pos)).mpr hM_le_N
                        linarith
                  _ = 2 * (N : ℝ) / (M : ℝ) := by ring
              · rw [Finset.not_nonempty_iff_eq_empty] at hne
                rw [hne, Finset.card_empty, Nat.cast_zero]; positivity
            let B := (Q.2.primeFactors ∪ dStarSet P d) \ A
            have hB_in : ∀ p ∈ B, ∃ ij ∈ U ∪ (S \ S₁), dPrime P (d ij.1) ij.2 = p := by
              intro p hp
              obtain ⟨hun, hnotA⟩ := Finset.mem_sdiff.mp hp
              have hpD : p ∈ dStarSet P d :=
                (Finset.mem_union.mp hun).elim (fun h => False.elim (hnotA (Finset.mem_union_left _ h))) id
              obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hpD
              have hmem_all : ij ∈ S ∪ Lset ∪ U := hpart.2.2.2.symm ▸ Finset.mem_univ ij
              have hnotLS : ij ∉ Lset ∪ S₁ := fun h =>
                hnotA (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ij, h, rfl⟩))
              refine ⟨ij, ?_, rfl⟩
              rcases Finset.mem_union.mp hmem_all with hSL | hU
              · rcases Finset.mem_union.mp hSL with hS | hL
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hS, fun h => hnotLS (Finset.mem_union_right _ h)⟩)
                · exact False.elim (hnotLS (Finset.mem_union_left _ hL))
              · exact Finset.mem_union_left _ hU
            have hprod_B : ∏ ij ∈ U ∪ (S \ S₁), (1 / (dPrime P (d ij.1) ij.2 : ℝ)) ≤
                ∏ p ∈ B, (1 / (p : ℝ)) := by
              by_cases hBne : B.Nonempty
              · obtain ⟨p_def, hp_def⟩ := hBne
                let pick' : ℕ → Fin (2 * K) × Fin J' := fun p =>
                  if h : p ∈ B then Classical.choose (hB_in p h) else Classical.choose (hB_in p_def hp_def)
                have hpick_mem : ∀ p ∈ B, pick' p ∈ U ∪ (S \ S₁) := fun p hp => by
                  dsimp only [pick']; rw [dite_eq_left hp]; exact (Classical.choose_spec (hB_in p hp)).1
                have hpick_eq : ∀ p ∈ B, dPrime P (d (pick' p).1) (pick' p).2 = p := fun p hp => by
                  dsimp only [pick']; rw [dite_eq_left hp]; exact (Classical.choose_spec (hB_in p hp)).2
                have hpick_inj : Set.InjOn pick' ↑B := fun p₁ hp₁ p₂ hp₂ heq => by
                  rw [← hpick_eq p₁ hp₁, ← hpick_eq p₂ hp₂, heq]
                have hsub_img : B.image pick' ⊆ U ∪ (S \ S₁) := fun ij hij => by
                  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hij; exact hpick_mem p hp
                calc ∏ ij ∈ U ∪ (S \ S₁), (1 / (dPrime P (d ij.1) ij.2 : ℝ))
                    ≤ ∏ ij ∈ B.image pick', (1 / (dPrime P (d ij.1) ij.2 : ℝ)) := by
                        rw [← Finset.union_sdiff_of_subset hsub_img, Finset.prod_union Finset.disjoint_sdiff]
                        exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => by positivity)
                          (real_prod_le_one (fun _ _ => by positivity) (fun ij _ => by
                            have hp1 : 1 ≤ dPrime P (d ij.1) ij.2 :=
                              (hP.1 ij.2 _ (prime_dvd_natAbs_unique hP (hd.1 ij.1) ij.2).1).1.one_le
                            rw [div_le_one (by positivity)]; exact_mod_cast hp1))
                  _ = ∏ p ∈ B, (1 / (dPrime P (d (pick' p).1) (pick' p).2 : ℝ)) :=
                        Finset.prod_image hpick_inj
                  _ = ∏ p ∈ B, (1 / (p : ℝ)) := Finset.prod_congr rfl fun p hp => by rw [hpick_eq p hp]
              · rw [Finset.not_nonempty_iff_eq_empty] at hBne; rw [hBne, Finset.prod_empty]
                exact real_prod_le_one (fun _ _ => by positivity) (fun ij _ => by
                  have hp1 : 1 ≤ dPrime P (d ij.1) ij.2 :=
                    (hP.1 ij.2 _ (prime_dvd_natAbs_unique hP (hd.1 ij.1) ij.2).1).1.one_le
                  rw [div_le_one (by positivity)]; exact_mod_cast hp1)
            have hM_inv : 1 / (M : ℝ) = ∏ p ∈ A, (1 / (p : ℝ)) := by
              dsimp only [M]; rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
              apply Finset.prod_congr rfl; intro p _; rw [one_div]
            calc (∑ n ∈ (Finset.Icc a b).filter _, _) *
                  ∏ ij ∈ U ∪ (S \ S₁), (1 / (dPrime P (d ij.1) ij.2 : ℝ))
                ≤ (2 * (N : ℝ) / (M : ℝ)) * ∏ p ∈ B, (1 / (p : ℝ)) :=
                    mul_le_mul hcnt_le hprod_B (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
              _ = 2 * (N : ℝ) * ((∏ p ∈ A, (1 / (p : ℝ))) * (∏ p ∈ B, (1 / (p : ℝ)))) := by
                    rw [← hM_inv]; ring
              _ = 2 * (N : ℝ) * ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ)) := by
                    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
          calc ∑ S₁ ∈ S.powerset, _
              ≤ ∑ _S₁ ∈ S.powerset,
                  (2 * (N : ℝ) * ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ))) :=
                  Finset.sum_le_sum hS₁_le
            _ = (2 : ℝ) ^ S.card * (2 * (N : ℝ) * ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ))) := by
                  simp [Finset.card_powerset]
            _ = (2 : ℝ) ^ (S.card + 1) * (N : ℝ) * ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ)) := by
                  rw [pow_succ]; ring
        have h3_le : (3 : ℝ) ^ Q.2.primeFactors.card ≤ (3 : ℝ) ^ (2 * K * J' + J' * L * (T_cut + 1)) :=
          pow_le_pow_right₀ (by norm_num) hQ_pf_le
        calc (3 : ℝ) ^ Q.2.primeFactors.card * (∑ n ∈ (Finset.Icc a b).filter _, _)
            ≤ (3 : ℝ) ^ (2 * K * J' + J' * L * (T_cut + 1)) *
              ((2 : ℝ) ^ (S.card + 1) * (N : ℝ) * ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ))) :=
                mul_le_mul h3_le hinner_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
          _ = ((3 : ℝ) ^ (2 * K * J' + J' * L * (T_cut + 1)) * (2 : ℝ) ^ (S.card + 1) * (N : ℝ)) *
              ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ)) := by ring
    calc ∑ d ∈ D_SLr P L K S Lset r, rem_d d
        ≤ ∑ d ∈ D_SLr P L K S Lset r,
            ((3 : ℝ) ^ (2 * K * J' + J' * L * (T_cut + 1)) * (2 : ℝ) ^ (S.card + 1) * (N : ℝ)) *
            ∑ R ∈ (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none),
              match R with
              | none => (0 : ℝ)
              | some Q => ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ)) := Finset.sum_le_sum hrem_d
      _ = ((3 : ℝ) ^ (2 * K * J' + J' * L * (T_cut + 1)) * (2 : ℝ) ^ (S.card + 1) * (N : ℝ)) *
            ∑ d ∈ D_SLr P L K S Lset r,
              ∑ R ∈ (boundaryXd P L Lset d T_cut).filter (fun R => optAPInter R (litAP P Lset d) ≠ none),
                match R with
                | none => (0 : ℝ)
                | some Q => ∏ p ∈ Q.2.primeFactors ∪ dStarSet P d, (1 / (p : ℝ)) := by
            rw [← Finset.mul_sum]
      _ ≤ ((3 : ℝ) ^ (2 * K * J' + J' * L * (T_cut + 1)) * (2 : ℝ) ^ (S.card + 1) * (N : ℝ)) *
            sieveRemainderBound J' K L T_cut H₀ H V :=
            mul_le_mul_of_nonneg_left (pilatte_lemma_9_4_4 hP hH₀ hH hLH₀ hpart (r := r) hT hUT) (by positivity)

/-- Concrete non-vacuity witness for `pilatte_prop_9_1`:
for `J' = 1, K = 2, r = 1, P = {3, 5, 7}, L = 0, T_cut = 20, S = {(0,0), (3,0)}, Lset = ∅,
U = {(1,0), (2,0)}`, `D_SLr` is genuinely nonempty (containing `![3, 5, -5, 7]`),
`8 ^ 8 = 16777216 ≤ (Finset.Icc 1 17000000).card`, and `E_SLUr` satisfies the Prop. 9.1 bound. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3, 5, 7}
    let S : Finset (Fin 4 × Fin 1) := {(0, 0), (3, 0)}
    let U : Finset (Fin 4 × Fin 1) := {(1, 0), (2, 0)}
    (![(3 : ℤ), 5, -5, 7] ∈ D_SLr P 0 2 S ∅ 1) ∧
    E_SLUr (K := 2) P 0 1 17000000 S ∅ U 1 ≤
      prop91MainBound 1 2 0 20 8 +
      (3 : ℝ) ^ (2 * 2 * 1 + 1 * 0 * (20 + 1)) * (2 : ℝ) ^ (S.card + 1) *
        ((Finset.Icc (1 : ℤ) 17000000).card : ℝ) * sieveRemainderBound 1 2 0 20 2 8 1 := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3, 5, 7} : Finset ℕ)) 2 8 1 := by
    refine ⟨fun _ p hp => ?_, fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
      fun _ => by simp; norm_num⟩
    simp at hp; rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, by norm_num, by norm_num⟩
  let d : Fin 4 → ℤ := ![3, 5, -5, 7]
  let S : Finset (Fin 4 × Fin 1) := {(0, 0), (3, 0)}
  let U : Finset (Fin 4 × Fin 1) := {(1, 0), (2, 0)}
  have hmem : ∀ i : Fin 4, d i ∈ signedPrimeProducts (J' := 1) (fun _ => {3, 5, 7}) := by
    intro i; fin_cases i
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 3, fun _ => by simp, by simp [d]⟩
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 5, fun _ => by simp, by simp [d]⟩
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 5, fun _ => by simp, by simp [d]⟩
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 7, fun _ => by simp, by simp [d]⟩
  have h3 : dPrime (J' := 1) (fun _ => {3, 5, 7}) 3 0 = 3 :=
    ((prime_dvd_natAbs_unique hP (hmem 0) 0).2.2 3 (by simp) (by decide)).symm
  have h5 : dPrime (J' := 1) (fun _ => {3, 5, 7}) 5 0 = 5 :=
    ((prime_dvd_natAbs_unique hP (hmem 1) 0).2.2 5 (by simp) (by decide)).symm
  have hm5 : dPrime (J' := 1) (fun _ => {3, 5, 7}) (-5) 0 = 5 :=
    ((prime_dvd_natAbs_unique hP (hmem 2) 0).2.2 5 (by simp) (by decide)).symm
  have h7 : dPrime (J' := 1) (fun _ => {3, 5, 7}) 7 0 = 7 :=
    ((prime_dvd_natAbs_unique hP (hmem 3) 0).2.2 7 (by simp) (by decide)).symm
  have hd : InDSLr (J' := 1) (fun _ => {3, 5, 7}) 0 2 S ∅ 1 d := by
    have hnoP : ∀ {m : ℕ} (L' : Finset (Fin m × Fin 1)) (u : Fin m → ℤ),
        IsLAdmissible (J' := 1) (fun _ => {3, 5, 7}) 0 L' u := fun _ _ _ _ _ _ =>
      ⟨fun h => by have := h.2.2.1; have := h.2.2.2.1; omega,
       fun h => by have := h.2.2.1; have := h.2.2.2.1; omega⟩
    refine ⟨hmem, ?_, fun _ _ _ h => False.elim (Finset.notMem_empty _ h),
      ⟨by decide, by decide, fun m => by fin_cases m; decide⟩,
      ⟨fun i hi => by fin_cases i <;> decide +revert, hnoP _ _⟩,
      ⟨fun i hi => by fin_cases i <;> decide +revert, hnoP _ _⟩,
      fun _ => ⟨fun i hi => by fin_cases i <;> decide +revert, hnoP _ _⟩⟩
    ext ⟨i, j⟩; simp only [singleIndices, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> fin_cases j
    · exact ⟨fun _ => Or.inl rfl, fun _ ⟨i', j'⟩ heq => by fin_cases i' <;> fin_cases j' <;> simp [d, h3, h5, hm5, h7] at heq ⊢⟩
    · exact ⟨fun h => False.elim (by have := h (2, 0) (by simp [d, h5, hm5]); revert this; decide),
        fun h => False.elim (by revert h; decide)⟩
    · exact ⟨fun h => False.elim (by have := h (1, 0) (by simp [d, h5, hm5]); revert this; decide),
        fun h => False.elim (by revert h; decide)⟩
    · exact ⟨fun _ => Or.inr rfl, fun _ ⟨i', j'⟩ heq => by fin_cases i' <;> fin_cases j' <;> simp [d, h3, h5, hm5, h7] at heq ⊢⟩
  have hpart : IsPartition3 S ∅ U :=
    ⟨Finset.disjoint_empty_right _, by decide, Finset.disjoint_empty_left _, by decide⟩
  have hN : (8 : ℝ) ^ (4 * 2 * 1 + 1 * 0 * (20 + 1)) ≤ ((Finset.Icc (1 : ℤ) 17000000).card : ℝ) := by
    rw [Int.card_Icc]; norm_num
  exact ⟨(mem_D_SLr_iff _ 0 2 S ∅ 1 d).mpr hd,
    pilatte_prop_9_1 hP (by norm_num) (by norm_num) (by norm_num) hpart (r := 1)
      (T_cut := 20) (by decide) (by decide) (by decide) 1 17000000 hN⟩

end

end BallotBessel.PilatteWalks
