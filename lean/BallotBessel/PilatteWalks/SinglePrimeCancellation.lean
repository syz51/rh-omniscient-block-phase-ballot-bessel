/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.PilatteWalks.SieveRemainder

/-!
# Pilatte §9.1: Single-Prime Cancellation over Arithmetic Progressions (Lemma 9.2)

This module proves **Pilatte Lemma 9.2** (`arXiv:2310.19357`, §9.1) and the cardinality/prime
helper lemmas used by **Pilatte Proposition 9.1** (`Prop91Cancellation.lean`):
1. `abs_sum_centeredFactor_ap_le_one`: exact 1D cancellation along any coprime residue class
   `n ≡ r₀ (mod Q)`, `|∑ (1_{p₀ ∣ n + s} - 1/p₀)| ≤ 1`.
2. `pilatte_lemma_9_2`: when a canonical squarefree AP `R` avoids at least one single prime
   `p₀ = dPrime P (d i₀) j₀` (`(i₀, j₀) ∈ S`), the centered divisibility sum over
   `n ∈ [a, b] ∩ R` (restricted to `Lset`-lit and `U`-unlit vertices) has absolute value at most
   `(∏ p ∈ dStarSet P d, p) * R.2` (independent of the interval length `N`).
3. Supporting bounds (`prod_primes_le_pow`, `shiftedProgs_prime_mem`, `interClosure_prime_mem`,
   `card_D_SLr_le`, `card_Xd_le`, `abs_prod_centeredFactor_le_sieve_expand`) for `Prop91Cancellation`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

noncomputable section

/-! ### 1. Exact 1D Cancellation of `centeredFactor` along a Coprime Arithmetic Progression -/

lemma real_prod_le_prod {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

lemma real_prod_le_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using real_prod_le_prod hf h1

lemma int_dvd_sub_of_emod_eq {a b m : ℤ} (h : a % m = b % m) : m ∣ a - b :=
  ⟨a / m - b / m, by
    have h1 := Int.mul_ediv_add_emod a m
    have h2 := Int.mul_ediv_add_emod b m
    linarith⟩

lemma nat_coprime_prod_of_primes {p₀ : ℕ} (hp₀ : Nat.Prime p₀) {A : Finset ℕ}
    (hA : ∀ p ∈ A, Nat.Prime p ∧ p ≠ p₀) :
    Nat.Coprime p₀ (∏ p ∈ A, p) := by
  rw [hp₀.coprime_iff_not_dvd]
  intro hdvd
  obtain ⟨p, hpA, hp_dvd⟩ := natPrime_dvd_finset_prod hp₀ hdvd
  exact (hA p hpA).2 ((Nat.prime_dvd_prime_iff_eq hp₀ (hA p hpA).1).mp hp_dvd).symm

lemma prod_primes_dvd_of_dvd {A : Finset ℕ} {M : ℕ}
    (hA : ∀ p ∈ A, Nat.Prime p ∧ p ∣ M) :
    (∏ p ∈ A, p) ∣ M := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hA a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hA b (Finset.mem_insert_of_mem hb)
    have hcop : Nat.Coprime a (∏ b ∈ s, b) :=
      nat_coprime_prod_of_primes h1.1 fun b hb =>
        ⟨(hA b (Finset.mem_insert_of_mem hb)).1, fun heq => ha (heq ▸ hb)⟩
    exact hcop.mul_dvd_of_dvd_of_dvd h1.2 h2

lemma prod_primes_dvd_int_of_dvd {A : Finset ℕ} {z : ℤ}
    (hA : ∀ p ∈ A, Nat.Prime p ∧ ((p : ℕ) : ℤ) ∣ z) :
    ((∏ p ∈ A, p : ℕ) : ℤ) ∣ z := by
  have hd : (∏ p ∈ A, p) ∣ z.natAbs :=
    prod_primes_dvd_of_dvd fun p hp => ⟨(hA p hp).1, Int.ofNat_dvd_left.mp (hA p hp).2⟩
  exact Int.ofNat_dvd_left.mpr hd

private lemma sum_centeredFactor_full_block {p₀ Q : ℕ} (hp₀ : Nat.Prime p₀)
    (hcop : Nat.Coprime p₀ Q) (c : ℤ) :
    ∑ j ∈ Finset.range p₀, centeredFactor p₀ (c + (j : ℤ) * (Q : ℤ)) = 0 := by
  classical
  have hp₀_pos : 0 < p₀ := hp₀.pos
  have hmod_inj : ∀ j₁ ∈ Finset.range p₀, ∀ j₂ ∈ Finset.range p₀,
      (c + (j₁ : ℤ) * (Q : ℤ)) % (p₀ : ℤ) = (c + (j₂ : ℤ) * (Q : ℤ)) % (p₀ : ℤ) → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hlt1 : j₁ < p₀ := Finset.mem_range.mp hj₁
    have hlt2 : j₂ < p₀ := Finset.mem_range.mp hj₂
    have hdvd : (p₀ : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * (Q : ℤ) := by
      have hsub := int_dvd_sub_of_emod_eq heq
      convert hsub using 1; ring
    have hdvd_j : (p₀ : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := by
      have hcopZ : IsCoprime (p₀ : ℤ) (Q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      exact hcopZ.dvd_of_dvd_mul_right hdvd
    have habs : p₀ ∣ ((j₁ : ℤ) - (j₂ : ℤ)).natAbs := Int.ofNat_dvd_left.mp hdvd_j
    have hlt_abs : ((j₁ : ℤ) - (j₂ : ℤ)).natAbs < p₀ := by omega
    have hzero : ((j₁ : ℤ) - (j₂ : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt habs hlt_abs
    omega
  let f : ℕ → ℕ := fun j => ((c + (j : ℤ) * (Q : ℤ)) % (p₀ : ℤ)).toNat
  have hf_maps : ∀ j ∈ Finset.range p₀, f j ∈ Finset.range p₀ := by
    intro j _
    refine Finset.mem_range.mpr ?_
    have hpZ : (0 : ℤ) < (p₀ : ℤ) := by exact_mod_cast hp₀_pos
    have hlt := Int.emod_lt_of_pos (c + (j : ℤ) * (Q : ℤ)) hpZ
    have hnn := Int.emod_nonneg (c + (j : ℤ) * (Q : ℤ)) hpZ.ne'
    dsimp only [f]; omega
  have hf_inj : Set.InjOn f ↑(Finset.range p₀) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hpZ : (0 : ℤ) < (p₀ : ℤ) := by exact_mod_cast hp₀_pos
    have h1 := Int.emod_nonneg (c + (j₁ : ℤ) * (Q : ℤ)) hpZ.ne'
    have h2 := Int.emod_nonneg (c + (j₂ : ℤ) * (Q : ℤ)) hpZ.ne'
    have heqZ : (c + (j₁ : ℤ) * (Q : ℤ)) % (p₀ : ℤ) = (c + (j₂ : ℤ) * (Q : ℤ)) % (p₀ : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) heq
      dsimp only [f] at this
      rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    exact hmod_inj j₁ hj₁ j₂ hj₂ heqZ
  have hf_img : (Finset.range p₀).image f = Finset.range p₀ :=
    Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy; exact hf_maps j hj)
      (by rw [Finset.card_image_of_injOn hf_inj])
  have h0_mem : 0 ∈ (Finset.range p₀).image f := by
    rw [hf_img]; exact Finset.mem_range.mpr hp₀_pos
  obtain ⟨j₀, hj₀_rng, hj₀_eq⟩ := Finset.mem_image.mp h0_mem
  have hdvd_iff : ∀ j ∈ Finset.range p₀, ((p₀ : ℤ) ∣ c + (j : ℤ) * (Q : ℤ)) ↔ j = j₀ := by
    intro j hj
    constructor
    · intro hd
      have hfz : f j = 0 := by
        dsimp only [f]; rw [Int.emod_eq_zero_of_dvd hd]; rfl
      exact hf_inj hj hj₀_rng (hfz.trans hj₀_eq.symm)
    · intro heq; subst heq
      have hpZ : (0 : ℤ) < (p₀ : ℤ) := by exact_mod_cast hp₀_pos
      have hnn := Int.emod_nonneg (c + (j : ℤ) * (Q : ℤ)) hpZ.ne'
      have hmod0 : (c + (j : ℤ) * (Q : ℤ)) % (p₀ : ℤ) = 0 := by
        have := congrArg (Nat.cast (R := ℤ)) hj₀_eq
        dsimp only [f] at this
        rwa [Int.toNat_of_nonneg hnn] at this
      exact Int.dvd_of_emod_eq_zero hmod0
  unfold centeredFactor
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_ind : ∑ j ∈ Finset.range p₀,
      (if (p₀ : ℤ) ∣ c + (j : ℤ) * (Q : ℤ) then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_congr rfl fun j hj => by rw [if_congr (hdvd_iff j hj) rfl rfl]]
    simp [hj₀_rng]
  rw [hsum_ind]
  have hpR : (p₀ : ℝ) ≠ 0 := by exact_mod_cast hp₀_pos.ne'
  field_simp [hpR]; ring

private lemma abs_sum_centeredFactor_range_le_one {p₀ Q : ℕ} (hp₀ : Nat.Prime p₀)
    (hcop : Nat.Coprime p₀ Q) (c : ℤ) (M : ℕ) :
    |∑ t ∈ Finset.range M, centeredFactor p₀ (c + (t : ℤ) * (Q : ℤ))| ≤ 1 := by
  classical
  have hp₀_pos : 0 < p₀ := hp₀.pos
  let q := M / p₀
  let rem := M % p₀
  have hM : M = q * p₀ + rem := (Nat.div_add_mod M p₀).symm.trans (by ring)
  have hrem_lt : rem < p₀ := Nat.mod_lt M hp₀_pos
  have hstrip : ∀ k : ℕ,
      ∑ t ∈ Finset.range (k * p₀ + rem), centeredFactor p₀ (c + (t : ℤ) * (Q : ℤ)) =
      ∑ j ∈ Finset.range rem, centeredFactor p₀ (c + ((k * p₀ : ℕ) : ℤ) * (Q : ℤ) + (j : ℤ) * (Q : ℤ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : (k + 1) * p₀ + rem = (k * p₀ + rem) + p₀ := by ring
      have h1 : ∑ t ∈ Finset.range ((k + 1) * p₀ + rem), centeredFactor p₀ (c + (t : ℤ) * (Q : ℤ)) =
          ∑ t ∈ Finset.range (k * p₀ + rem), centeredFactor p₀ (c + (t : ℤ) * (Q : ℤ)) +
          ∑ j ∈ Finset.range p₀, centeredFactor p₀ (c + (((k * p₀ + rem : ℕ) : ℤ) + (j : ℤ)) * (Q : ℤ)) := by
        rw [hsplit, Finset.sum_range_add]
        simp only [Nat.cast_add]
      rw [h1, ih]
      have hblk0 : ∑ j ∈ Finset.range p₀,
          centeredFactor p₀ (c + (((k * p₀ + rem : ℕ) : ℤ) + (j : ℤ)) * (Q : ℤ)) = 0 := by
        rw [← sum_centeredFactor_full_block hp₀ hcop (c + ((k * p₀ + rem : ℕ) : ℤ) * (Q : ℤ))]
        apply Finset.sum_congr rfl; intro j _; congr 1; ring
      rw [hblk0, add_zero]
      apply Finset.sum_congr rfl; intro j _
      apply centeredFactor_eq_of_dvd_sub
      refine ⟨-(Q : ℤ), ?_⟩
      push_cast; ring
  rw [hM, hstrip q]
  set c' := c + ((q * p₀ : ℕ) : ℤ) * (Q : ℤ)
  let hit := (Finset.range rem).filter fun j : ℕ => (p₀ : ℤ) ∣ c' + (j : ℤ) * (Q : ℤ)
  have hhit_le : hit.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
    obtain ⟨hj₁_r, hd₁⟩ := Finset.mem_filter.mp hj₁
    obtain ⟨hj₂_r, hd₂⟩ := Finset.mem_filter.mp hj₂
    have hlt1 : j₁ < p₀ := lt_trans (Finset.mem_range.mp hj₁_r) hrem_lt
    have hlt2 : j₂ < p₀ := lt_trans (Finset.mem_range.mp hj₂_r) hrem_lt
    have hdvd : (p₀ : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * (Q : ℤ) := by
      have := dvd_sub hd₁ hd₂; convert this using 1; ring
    have hdvd_j : (p₀ : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right hdvd
    have habs : p₀ ∣ ((j₁ : ℤ) - (j₂ : ℤ)).natAbs := Int.ofNat_dvd_left.mp hdvd_j
    have hlt_abs : ((j₁ : ℤ) - (j₂ : ℤ)).natAbs < p₀ := by omega
    have hzero : ((j₁ : ℤ) - (j₂ : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt habs hlt_abs
    omega
  unfold centeredFactor
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_hit : ∑ j ∈ Finset.range rem,
      (if (p₀ : ℤ) ∣ c' + (j : ℤ) * (Q : ℤ) then (1 : ℝ) else 0) = (hit.card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsum_hit]
  have hhit_nn : (0 : ℝ) ≤ (hit.card : ℝ) := Nat.cast_nonneg _
  have hhit_le1 : (hit.card : ℝ) ≤ 1 := by exact_mod_cast hhit_le
  have hrem_nn : (0 : ℝ) ≤ (rem : ℝ) * (1 / (p₀ : ℝ)) := by positivity
  have hrem_le1 : (rem : ℝ) * (1 / (p₀ : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by exact_mod_cast hp₀_pos)]
    exact_mod_cast hrem_lt.le
  rw [abs_le]; constructor <;> linarith

private lemma abs_sum_centeredFactor_ap_le_one {p₀ Q : ℕ} (hp₀ : Nat.Prime p₀) (hQ : 0 < Q)
    (hcop : Nat.Coprime p₀ Q) (r₀ : ℕ) (s a b : ℤ) :
    |∑ n ∈ (Finset.Icc a b).filter (fun n => n % (Q : ℤ) = (r₀ : ℤ)),
      centeredFactor p₀ (n + s)| ≤ 1 := by
  classical
  set F := (Finset.Icc a b).filter (fun n => n % (Q : ℤ) = (r₀ : ℤ))
  by_cases hne : F.Nonempty
  · let n_min := F.min' hne
    have hn_min_mem : n_min ∈ F := Finset.min'_mem F hne
    have hn_min_mod : n_min % (Q : ℤ) = (r₀ : ℤ) := (Finset.mem_filter.mp hn_min_mem).2
    have hn_min_Icc : a ≤ n_min ∧ n_min ≤ b := Finset.mem_Icc.mp (Finset.mem_filter.mp hn_min_mem).1
    have hQ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
    let n_max := F.max' hne
    have hn_max_mem : n_max ∈ F := Finset.max'_mem F hne
    have hn_max_mod : n_max % (Q : ℤ) = (r₀ : ℤ) := (Finset.mem_filter.mp hn_max_mem).2
    have hn_max_Icc : a ≤ n_max ∧ n_max ≤ b := Finset.mem_Icc.mp (Finset.mem_filter.mp hn_max_mem).1
    have hle_mm : n_min ≤ n_max := Finset.min'_le F n_max hn_max_mem
    have hdvd_mm : (Q : ℤ) ∣ n_max - n_min := int_dvd_sub_of_emod_eq (hn_max_mod.trans hn_min_mod.symm)
    obtain ⟨kZ, hkZ⟩ := hdvd_mm
    have hk_nn : 0 ≤ kZ := by nlinarith
    let M := kZ.toNat + 1
    have hF_eq : F = (Finset.range M).image (fun t : ℕ => n_min + (t : ℤ) * (Q : ℤ)) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · intro hn
        have h1 : n_min ≤ n := Finset.min'_le F n hn
        have h2 : n ≤ n_max := Finset.le_max' F n hn
        have hmod : n % (Q : ℤ) = (r₀ : ℤ) := (Finset.mem_filter.mp hn).2
        obtain ⟨tZ, htZ⟩ := int_dvd_sub_of_emod_eq (hmod.trans hn_min_mod.symm)
        have ht_nn : 0 ≤ tZ := by nlinarith
        refine ⟨tZ.toNat, ?_, ?_⟩
        · have ht_le : tZ ≤ kZ := by nlinarith
          dsimp only [M]; omega
        · have : ((tZ.toNat : ℕ) : ℤ) = tZ := Int.toNat_of_nonneg ht_nn
          rw [this]; linarith
      · rintro ⟨t, ht, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · have : (0 : ℤ) ≤ (t : ℤ) * (Q : ℤ) := by positivity
          linarith
        · have ht_le : (t : ℤ) ≤ kZ := by
            have : (t : ℤ) ≤ (kZ.toNat : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp ht
            rwa [Int.toNat_of_nonneg hk_nn] at this
          nlinarith
        · rw [Int.add_mul_emod_self_right, hn_min_mod]
    rw [hF_eq, Finset.sum_image]
    · have hsum_eq : ∑ t ∈ Finset.range M, centeredFactor p₀ (n_min + (t : ℤ) * (Q : ℤ) + s) =
          ∑ t ∈ Finset.range M, centeredFactor p₀ ((n_min + s) + (t : ℤ) * (Q : ℤ)) := by
        apply Finset.sum_congr rfl; intro t _; ring_nf
      rw [hsum_eq]
      exact abs_sum_centeredFactor_range_le_one hp₀ hcop (n_min + s) M
    · intro t₁ _ t₂ _ heq
      have hmul : ((t₁ : ℤ) - (t₂ : ℤ)) * (Q : ℤ) = 0 := by linarith
      have hsub : (t₁ : ℤ) - (t₂ : ℤ) = 0 := (mul_eq_zero.mp hmul).resolve_right hQ_pos.ne'
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty, abs_zero]; exact zero_le_one

/-! ### 2. Pilatte Lemma 9.2: Single-Prime Cancellation over a Squarefree AP `R` -/

/-- **Pilatte Lemma 9.2 (`arXiv:2310.19357`, §9.1):**
For any canonical squarefree AP `R` avoiding at least one single prime `p₀ = dPrime P (d i₀) j₀`
with `(i₀, j₀) ∈ S`, the sum of centered divisibility products over `[a, b] ∩ R` (restricted to
`Lset`-lit and `U`-unlit vertices) has absolute value at most `(∏ p ∈ dStarSet P d, p) * R.2`. -/
theorem pilatte_lemma_9_2 {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ}
    {S Lset U : Finset (Fin (2 * K) × Fin J')} (hpart : IsPartition3 S Lset U) {r : ℕ}
    {d : Fin (2 * K) → ℤ} (hd : InDSLr P L K S Lset r d)
    {R : ℕ × ℕ} (hR_can : IsCanonAP R) (hR_sf : Squarefree R.2)
    {i₀ : Fin (2 * K)} {j₀ : Fin J'} (h0_S : (i₀, j₀) ∈ S)
    (hndvd : ¬ (dPrime P (d i₀) j₀ ∣ R.2)) (a b : ℤ) :
    |∑ n ∈ (Finset.Icc a b).filter (fun n =>
        apMem R n ∧
        (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
        (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))),
      ∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)| ≤
      ((∏ p ∈ dStarSet P d, p : ℕ) : ℝ) * (R.2 : ℝ) := by
  classical
  let p₀ := dPrime P (d i₀) j₀
  have hp₀_pr : Nat.Prime p₀ :=
    (hP.1 j₀ p₀ (prime_dvd_natAbs_unique hP (hd.1 i₀) j₀).1).1
  have hsingle_uniq : ∀ ij : Fin (2 * K) × Fin J', ij ≠ (i₀, j₀) → dPrime P (d ij.1) ij.2 ≠ p₀ := by
    intro ij hne heq
    have hsing : (i₀, j₀) ∈ singleIndices P d := hd.2.1.symm ▸ h0_S
    exact hne ((Finset.mem_filter.mp hsing).2 ij heq)
  let Qset := (dStarSet P d ∪ R.2.primeFactors).erase p₀
  let Q := ∏ p ∈ Qset, p
  have hQset_pr : ∀ p ∈ Qset, Nat.Prime p ∧ p ≠ p₀ := by
    intro p hp
    obtain ⟨hne, hun⟩ := Finset.mem_erase.mp hp
    rcases Finset.mem_union.mp hun with hd_p | hR_p
    · exact ⟨((mem_dStarSet_iff_dvd hP hd.1 p).mp hd_p).1, hne⟩
    · exact ⟨Nat.prime_of_mem_primeFactors hR_p, hne⟩
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hQset_pr p hp).1.pos
  have hcop : Nat.Coprime p₀ Q := nat_coprime_prod_of_primes hp₀_pr hQset_pr
  have hR_dvd_Q : R.2 ∣ Q := by
    rw [← Nat.prod_primeFactors_of_squarefree hR_sf]
    refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => Finset.mem_erase.mpr ⟨?_, Finset.mem_union_right _ hp⟩
    intro heq; subst heq; exact hndvd (Nat.dvd_of_mem_primeFactors hp)
  have hdPrime_dvd_Q : ∀ ij : Fin (2 * K) × Fin J', ij ≠ (i₀, j₀) → dPrime P (d ij.1) ij.2 ∣ Q := by
    intro ij hne
    exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hsingle_uniq ij hne,
      Finset.mem_union_left _ (dPrime_mem_dStarSet P d ij.1 ij.2)⟩)
  have hQ_le : Q ≤ (∏ p ∈ dStarSet P d, p) * R.2 := by
    have hdvd : Q ∣ (∏ p ∈ dStarSet P d, p) * R.2 :=
      prod_primes_dvd_of_dvd fun p hp => by
        refine ⟨(hQset_pr p hp).1, ?_⟩
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hp).2 with hd_p | hR_p
        · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hd_p) _
        · exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hR_p) _
    have hpos : 0 < (∏ p ∈ dStarSet P d, p) * R.2 :=
      mul_pos (Finset.prod_pos fun p hp => ((mem_dStarSet_iff_dvd hP hd.1 p).mp hp).1.pos) hR_can.1
    exact Nat.le_of_dvd hpos hdvd
  let Cond : ℤ → Prop := fun n =>
    apMem R n ∧
    (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
    (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))
  let F := (Finset.Icc a b).filter Cond
  let resOf : ℤ → ℕ := fun n => (n % (Q : ℤ)).toNat
  have hres_maps : ∀ n ∈ F, resOf n ∈ Finset.range Q := by
    intro n _; refine Finset.mem_range.mpr ?_
    have hQZ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
    have hlt := Int.emod_lt_of_pos n hQZ
    have hnn := Int.emod_nonneg n hQZ.ne'
    dsimp only [resOf]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hres_maps]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hfib_le : ∀ r₀ ∈ Finset.range Q,
      |∑ n ∈ F.filter (fun n => resOf n = r₀),
        ∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)| ≤ 1 := by
    intro r₀ hr₀
    set Fr := F.filter (fun n => resOf n = r₀)
    by_cases hne : Fr.Nonempty
    · obtain ⟨n₀, hn₀⟩ := hne
      have hn₀_F := (Finset.mem_filter.mp hn₀).1
      have hn₀_res : resOf n₀ = r₀ := (Finset.mem_filter.mp hn₀).2
      have hQZ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
      have hn₀_mod : n₀ % (Q : ℤ) = (r₀ : ℤ) := by
        have hnn := Int.emod_nonneg n₀ hQZ.ne'
        have := congrArg (Nat.cast (R := ℤ)) hn₀_res
        dsimp only [resOf] at this
        rwa [Int.toNat_of_nonneg hnn] at this
      have hCond_eq : ∀ n : ℤ, n % (Q : ℤ) = (r₀ : ℤ) → Cond n := by
        intro n hn_mod
        have hdvdQ : (Q : ℤ) ∣ n - n₀ := int_dvd_sub_of_emod_eq (hn_mod.trans hn₀_mod.symm)
        obtain ⟨hR0, hL0, hU0⟩ := (Finset.mem_filter.mp hn₀_F).2
        refine ⟨?_, ?_, ?_⟩
        · rw [apMem_iff_dvd hR_can] at hR0 ⊢
          have hdR : (R.2 : ℤ) ∣ n - n₀ := dvd_trans (Int.ofNat_dvd.mpr hR_dvd_Q) hdvdQ
          have := dvd_add hdR hR0; convert this using 1; ring
        · intro ij hij
          have hne0 : ij ≠ (i₀, j₀) := fun h =>
            Finset.disjoint_left.mp hpart.1 h0_S (h ▸ hij)
          have hdp : ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n - n₀ :=
            dvd_trans (Int.ofNat_dvd.mpr (hdPrime_dvd_Q ij hne0)) hdvdQ
          have := dvd_add hdp (hL0 ij hij); convert this using 1; ring
        · intro ij hij hdvd_n
          have hne0 : ij ≠ (i₀, j₀) := fun h =>
            Finset.disjoint_left.mp hpart.2.1 h0_S (h ▸ hij)
          have hdp : ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n - n₀ :=
            dvd_trans (Int.ofNat_dvd.mpr (hdPrime_dvd_Q ij hne0)) hdvdQ
          have := dvd_sub hdvd_n hdp
          exact hU0 ij hij (by convert this using 1; ring)
      have hFr_eq : Fr = (Finset.Icc a b).filter (fun n => n % (Q : ℤ) = (r₀ : ℤ)) := by
        ext n
        simp only [Fr, F, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hIcc, _⟩, hres⟩
          have hnn := Int.emod_nonneg n hQZ.ne'
          have := congrArg (Nat.cast (R := ℤ)) hres
          dsimp only [resOf] at this
          rw [Int.toNat_of_nonneg hnn] at this
          exact ⟨hIcc, this⟩
        · rintro ⟨hIcc, hmod⟩
          refine ⟨⟨hIcc, hCond_eq n hmod⟩, ?_⟩
          dsimp only [resOf]; rw [hmod]; exact Int.toNat_natCast r₀
      let c₀ : ℝ := ∏ ij ∈ (Finset.univ : Finset (Fin (2 * K) × Fin J')).erase (i₀, j₀),
        centeredFactor (dPrime P (d ij.1) ij.2) (n₀ + partialSum d ij.1.succ)
      have hc₀_le : |c₀| ≤ 1 := by
        dsimp only [c₀]
        rw [Finset.abs_prod]
        refine real_prod_le_one (fun _ _ => abs_nonneg _) (fun ij _ => ?_)
        exact abs_centeredFactor_le_one
          (hP.1 ij.2 _ (prime_dvd_natAbs_unique hP (hd.1 ij.1) ij.2).1).1.one_le _
      have hprod_eq : ∀ n ∈ Fr,
          (∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)) =
          c₀ * centeredFactor p₀ (n + partialSum d i₀.succ) := by
        intro n hn
        have hn' : n ∈ (Finset.Icc a b).filter (fun n => n % (Q : ℤ) = (r₀ : ℤ)) := hFr_eq ▸ hn
        have hn_mod : n % (Q : ℤ) = (r₀ : ℤ) := (Finset.mem_filter.mp hn').2
        have hdvdQ : (Q : ℤ) ∣ n - n₀ := int_dvd_sub_of_emod_eq (hn_mod.trans hn₀_mod.symm)
        rw [← Fintype.prod_prod_type',
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i₀, j₀)), mul_comm]
        congr 1
        apply Finset.prod_congr rfl; intro ij hij
        have hne0 : ij ≠ (i₀, j₀) := (Finset.mem_erase.mp hij).1
        apply centeredFactor_eq_of_dvd_sub
        have hdp := dvd_trans (Int.ofNat_dvd.mpr (hdPrime_dvd_Q ij hne0)) hdvdQ
        convert hdp using 1; ring
      rw [Finset.sum_congr rfl hprod_eq, ← Finset.mul_sum, abs_mul, hFr_eq]
      calc |c₀| * |∑ n ∈ (Finset.Icc a b).filter (fun n => n % (Q : ℤ) = (r₀ : ℤ)),
              centeredFactor p₀ (n + partialSum d i₀.succ)|
          ≤ 1 * 1 := mul_le_mul hc₀_le (abs_sum_centeredFactor_ap_le_one hp₀_pr hQ_pos hcop r₀ _ a b)
              (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty, abs_zero]; exact zero_le_one
  calc ∑ r₀ ∈ Finset.range Q,
        |∑ n ∈ F.filter (fun n => resOf n = r₀),
          ∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)|
      ≤ ∑ _r₀ ∈ Finset.range Q, (1 : ℝ) := Finset.sum_le_sum hfib_le
    _ = (Q : ℝ) := by simp
    _ ≤ ((∏ p ∈ dStarSet P d, p : ℕ) : ℝ) * (R.2 : ℝ) := by exact_mod_cast hQ_le

/-! ### 3. Shared Helpers for Pilatte Proposition 9.1 -/

lemma prod_primes_le_pow {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {A : Finset ℕ}
    (hA : ∀ p ∈ A, ∃ j : Fin J', p ∈ P j) :
    ((∏ p ∈ A, p : ℕ) : ℝ) ≤ H ^ A.card := by
  rw [Nat.cast_prod]
  calc ∏ p ∈ A, (p : ℝ)
      ≤ ∏ _p ∈ A, H := real_prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun p hp => by
          obtain ⟨j, hj⟩ := hA p hp; exact (hP.1 j p hj).2.2.le)
    _ = H ^ A.card := by simp

lemma shiftedProgs_prime_mem {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (L : ℕ) (d : Fin (2 * K) → ℤ)
    {Q : ℕ × ℕ} (hQ : Q ∈ shiftedProgs P L d) {p : ℕ} (hp : p ∈ Q.2.primeFactors) :
    ∃ j : Fin J', p ∈ P j := by
  unfold shiftedProgs at hQ
  obtain ⟨i, _, hQi⟩ := Finset.mem_biUnion.mp hQ
  obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hQi
  obtain ⟨ℓ, _, d', hd', rfl⟩ := (mem_prohibitedProgs_iff P L Q₀).mp hQ₀
  have hd'_mem := (mem_primProhibitedOfLen_iff P L ℓ d').mp hd'
  have hspec := prohibitedAP_spec hP hd'_mem.1 hd'_mem.2.1.2.2.2.2.1
  have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ ∏ q ∈ dStarSet P d', q := by
    have := Nat.dvd_of_mem_primeFactors hp; rwa [show (apShift (prohibitedAP P d') (partialSum d i)).2 =
      ∏ q ∈ dStarSet P d', q from hspec.2.1] at this
  obtain ⟨q, hq, hpq⟩ := natPrime_dvd_finset_prod hp_pr hp_dvd
  have hq_pr := ((mem_dStarSet_iff_dvd hP hd'_mem.1 q).mp hq).1
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hpq
  subst heq
  obtain ⟨⟨idx, j⟩, _, hdp⟩ := Finset.mem_image.mp hq
  exact ⟨j, hdp ▸ (prime_dvd_natAbs_unique hP (hd'_mem.1 idx) j).1⟩

lemma interClosure_prime_mem {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (L : ℕ) (d : Fin (2 * K) → ℤ)
    {Q : ℕ × ℕ} (hQ : some Q ∈ interClosure P L d) {p : ℕ} (hp : p ∈ Q.2.primeFactors) :
    ∃ j : Fin J', p ∈ P j := by
  obtain ⟨A, hA_sub, hA_eq⟩ := Finset.mem_image.mp hQ
  have hA_can : ∀ P' ∈ A, IsCanonAP P' := fun P' hP' =>
    (shiftedProgs_spec hP L d (Finset.mem_powerset.mp hA_sub hP')).1
  have hspec := interAPFinset_eq_some_spec hA_can hA_eq
  have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ A.lcm Prod.snd := hspec.2.1 ▸ Nat.dvd_of_mem_primeFactors hp
  obtain ⟨P', hP'A, hp_P'⟩ := natPrime_dvd_finset_lcm hp_pr hp_dvd
  have hP'_can := hA_can P' hP'A
  exact shiftedProgs_prime_mem hP L d (Finset.mem_powerset.mp hA_sub hP'A)
    (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_P', hP'_can.1.ne'⟩)

lemma card_D_SLr_le {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH : 1 ≤ H) (L : ℕ)
    (S Lset : Finset (Fin (2 * K) × Fin J')) (r : ℕ) :
    ((D_SLr P L K S Lset r).card : ℝ) ≤ (2 * H ^ J') ^ (2 * K) := by
  classical
  have hP_card : ∀ j : Fin J', ((P j).card : ℝ) ≤ H := by
    intro j
    have hsub : P j ⊆ Finset.Icc 1 (Nat.floor H) := fun p hp =>
      Finset.mem_Icc.mpr ⟨(hP.1 j p hp).1.one_le, Nat.le_floor (hP.1 j p hp).2.2.le⟩
    calc ((P j).card : ℝ)
        ≤ ((Finset.Icc 1 (Nat.floor H)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (Nat.floor H : ℝ) := by simp
      _ ≤ H := Nat.floor_le (by linarith)
  have hpp_card : ((primeProducts P).card : ℝ) ≤ H ^ J' := by
    unfold primeProducts
    calc (((Fintype.piFinset P).image (fun f => ∏ j, f j)).card : ℝ)
        ≤ ((Fintype.piFinset P).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = ∏ j : Fin J', ((P j).card : ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
      _ ≤ ∏ _j : Fin J', H := real_prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hP_card j)
      _ = H ^ J' := by simp
  have hspp_card : ((signedPrimeProducts P).card : ℝ) ≤ 2 * H ^ J' := by
    unfold signedPrimeProducts
    have hle : ((primeProducts P).image (fun d : ℕ => (d : ℤ)) ∪
        (primeProducts P).image (fun d : ℕ => -(d : ℤ))).card ≤
        (primeProducts P).card + (primeProducts P).card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    calc ((signedPrimeProducts P).card : ℝ)
        ≤ ((primeProducts P).card : ℝ) + ((primeProducts P).card : ℝ) := by exact_mod_cast hle
      _ ≤ H ^ J' + H ^ J' := add_le_add hpp_card hpp_card
      _ = 2 * H ^ J' := by ring
  unfold D_SLr
  calc (((Fintype.piFinset fun _ : Fin (2 * K) => signedPrimeProducts P).filter _).card : ℝ)
      ≤ ((Fintype.piFinset fun _ : Fin (2 * K) => signedPrimeProducts P).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
    _ = ((signedPrimeProducts P).card : ℝ) ^ (2 * K) := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    _ ≤ (2 * H ^ J') ^ (2 * K) := pow_le_pow_left₀ (Nat.cast_nonneg _) hspp_card _

lemma card_Xd_le {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH : 1 ≤ H) {L : ℕ}
    {S Lset : Finset (Fin (2 * K) × Fin J')} {r : ℕ}
    (hSL_disj : Disjoint S Lset)
    {d : Fin (2 * K) → ℤ} (hd : InDSLr P L K S Lset r d) (T_cut : ℕ) :
    ((Xd P L Lset d T_cut).card : ℝ) ≤ (2 * H ^ (2 * K * J' + J' * L * T_cut)) ^ 2 + 1 := by
  classical
  let M : ℕ := Nat.floor (H ^ (2 * K * J' + J' * L * T_cut))
  let Box : Finset (Option (ℕ × ℕ)) :=
    insert none ((Finset.Icc 0 M ×ˢ Finset.Icc 0 M).image some)
  have hQ_bound : ∀ Q : ℕ × ℕ, some Q ∈ Xd P L Lset d T_cut → Q.1 ≤ M ∧ Q.2 ≤ M := by
    intro Q hR
    obtain ⟨hRic, hlt⟩ := (mem_Xd_iff P L Lset d T_cut (some Q)).mp hR
    obtain ⟨A, hA_sub, hA_eq⟩ := Finset.mem_image.mp hRic
    have hA_can : ∀ P' ∈ A, IsCanonAP P' := fun P' hP' =>
      (shiftedProgs_spec hP L d (Finset.mem_powerset.mp hA_sub hP')).1
    have hA_sf : ∀ P' ∈ A, Squarefree P'.2 := fun P' hP' =>
      (shiftedProgs_spec hP L d (Finset.mem_powerset.mp hA_sub hP')).2.1
    have hQ_spec := interAPFinset_eq_some_spec hA_can hA_eq
    obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, rankD P L Lset d (some Q) = (t : WithTop ℕ) := by
      cases hr : rankD P L Lset d (some Q) with
      | top => rw [hr] at hlt; exact False.elim (not_top_lt hlt)
      | coe t => exact ⟨t, rfl⟩
    have ht_lt : t < T_cut := by rw [ht_eq] at hlt; exact WithTop.coe_lt_coe.mp hlt
    have hpf_le := (pilatte_lemma_9_4_1_2 hP hSL_disj hd hRic ht_eq).2
    have hQ2_le : (Q.2 : ℝ) ≤ H ^ (2 * K * J' + J' * L * T_cut) := by
      rw [← Nat.prod_primeFactors_of_squarefree (hQ_spec.2.2.1 hA_sf)]
      exact (prod_primes_le_pow hP (fun p hp => interClosure_prime_mem hP L d hRic hp)).trans
        (pow_le_pow_right₀ hH (le_trans hpf_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht_lt.le) _)))
    have hQ2M : Q.2 ≤ M := Nat.le_floor hQ2_le
    exact ⟨le_trans hQ_spec.1.2.le hQ2M, hQ2M⟩
  have hsub : Xd P L Lset d T_cut ⊆ Box := by
    intro R hR
    cases R with
    | none => exact Finset.mem_insert_self none _
    | some Q =>
      have ⟨h1, h2⟩ := hQ_bound Q hR
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨Q, Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, h1⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, h2⟩⟩, rfl⟩)
  have hBox_card : Box.card ≤ (M + 1) ^ 2 + 1 := by
    calc Box.card
        ≤ ((Finset.Icc 0 M ×ˢ Finset.Icc 0 M).image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.Icc 0 M ×ˢ Finset.Icc 0 M).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = (M + 1) ^ 2 + 1 := by simp [Finset.card_product, sq]
  have hM_le : (M : ℝ) + 1 ≤ 2 * H ^ (2 * K * J' + J' * L * T_cut) := by
    have h1 : (M : ℝ) ≤ H ^ (2 * K * J' + J' * L * T_cut) := Nat.floor_le (pow_nonneg (by linarith) _)
    have h2 : (1 : ℝ) ≤ H ^ (2 * K * J' + J' * L * T_cut) := one_le_pow₀ hH
    linarith
  calc ((Xd P L Lset d T_cut).card : ℝ)
      ≤ (Box.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((M : ℝ) + 1) ^ 2 + 1 := by exact_mod_cast hBox_card
    _ ≤ (2 * H ^ (2 * K * J' + J' * L * T_cut)) ^ 2 + 1 := by gcongr

lemma abs_prod_centeredFactor_le_sieve_expand {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {S Lset U : Finset (Fin (2 * K) × Fin J')}
    (hpart : IsPartition3 S Lset U) {d : Fin (2 * K) → ℤ} (hd : ∀ i, d i ∈ signedPrimeProducts P)
    (n : ℤ)
    (hnU : ∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ)) :
    |∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)| ≤
      ∑ S₁ ∈ S.powerset,
        (if ∀ ij ∈ S₁, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) *
        ∏ ij ∈ U ∪ (S \ S₁), (1 / (dPrime P (d ij.1) ij.2 : ℝ)) := by
  classical
  rw [← Fintype.prod_prod_type', Finset.abs_prod, ← hpart.2.2.2]
  have hSL_U : Disjoint (S ∪ Lset) U := Finset.disjoint_union_left.mpr ⟨hpart.2.1, hpart.2.2.1⟩
  rw [Finset.prod_union hSL_U, Finset.prod_union hpart.1]
  have hL_le : ∏ ij ∈ Lset, |centeredFactor (dPrime P (d ij.1) ij.2) (n + partialSum d ij.1.succ)| ≤ 1 :=
    real_prod_le_one (fun _ _ => abs_nonneg _) (fun ij _ =>
      abs_centeredFactor_le_one (hP.1 ij.2 _ (prime_dvd_natAbs_unique hP (hd ij.1) ij.2).1).1.one_le _)
  have hU_eq : ∏ ij ∈ U, |centeredFactor (dPrime P (d ij.1) ij.2) (n + partialSum d ij.1.succ)| =
      ∏ ij ∈ U, (1 / (dPrime P (d ij.1) ij.2 : ℝ)) := by
    apply Finset.prod_congr rfl; intro ij hij
    unfold centeredFactor; rw [ite_eq_right (hnU ij hij), zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  have hS_le : ∏ ij ∈ S, |centeredFactor (dPrime P (d ij.1) ij.2) (n + partialSum d ij.1.succ)| ≤
      ∏ ij ∈ S, ((if ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) +
        1 / (dPrime P (d ij.1) ij.2 : ℝ)) := by
    refine real_prod_le_prod (fun _ _ => abs_nonneg _) (fun ij _ => ?_)
    unfold centeredFactor
    have hinv_nn : (0 : ℝ) ≤ 1 / (dPrime P (d ij.1) ij.2 : ℝ) := by positivity
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hS_exp : ∏ ij ∈ S, ((if ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) +
        1 / (dPrime P (d ij.1) ij.2 : ℝ)) =
      ∑ S₁ ∈ S.powerset,
        (if ∀ ij ∈ S₁, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) *
        ∏ ij ∈ S \ S₁, (1 / (dPrime P (d ij.1) ij.2 : ℝ)) := by
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl; intro S₁ _
    congr 1
    by_cases hall : ∀ ij ∈ S₁, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ
    · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun ij hij => ite_eq_left (hall ij hij)
    · rw [ite_eq_right hall]; push Not at hall; obtain ⟨ij, hij, hnd⟩ := hall
      exact Finset.prod_eq_zero hij (ite_eq_right hnd)
  have hprod_nn : 0 ≤ ∏ ij ∈ U, (1 / (dPrime P (d ij.1) ij.2 : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
  calc (∏ ij ∈ S, |centeredFactor (dPrime P (d ij.1) ij.2) (n + partialSum d ij.1.succ)|) *
        (∏ ij ∈ Lset, |centeredFactor (dPrime P (d ij.1) ij.2) (n + partialSum d ij.1.succ)|) *
        (∏ ij ∈ U, |centeredFactor (dPrime P (d ij.1) ij.2) (n + partialSum d ij.1.succ)|)
      ≤ (∏ ij ∈ S, |centeredFactor (dPrime P (d ij.1) ij.2) (n + partialSum d ij.1.succ)|) * 1 *
        (∏ ij ∈ U, (1 / (dPrime P (d ij.1) ij.2 : ℝ))) := by
          rw [hU_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)) hprod_nn
    _ ≤ (∑ S₁ ∈ S.powerset,
          (if ∀ ij ∈ S₁, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) *
          ∏ ij ∈ S \ S₁, (1 / (dPrime P (d ij.1) ij.2 : ℝ))) *
        (∏ ij ∈ U, (1 / (dPrime P (d ij.1) ij.2 : ℝ))) := by
          rw [mul_one, ← hS_exp]
          exact mul_le_mul_of_nonneg_right hS_le hprod_nn
    _ = ∑ S₁ ∈ S.powerset,
          (if ∀ ij ∈ S₁, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then (1 : ℝ) else 0) *
          ∏ ij ∈ U ∪ (S \ S₁), (1 / (dPrime P (d ij.1) ij.2 : ℝ)) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro S₁ _
          have hdisj : Disjoint U (S \ S₁) :=
            Finset.disjoint_of_subset_right Finset.sdiff_subset hpart.2.1.symm
          rw [Finset.prod_union hdisj]; ring

/-- Concrete non-vacuity witness for `pilatte_lemma_9_2`:
for `J' = 1, K = 2, r = 1, P = {3, 5, 7}, d = ![3, 5, -5, 7]`, single index `(0, 0)` (prime `3`)
not dividing `R = apUniv = (0, 1)`, the centered divisibility sum over `Finset.Icc 1 30` cancels
to `≤ (∏ p ∈ dStarSet P d, p) * 1`. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3, 5, 7}
    let d : Fin 4 → ℤ := ![3, 5, -5, 7]
    let U : Finset (Fin 4 × Fin 1) := {(1, 0), (2, 0)}
    |∑ n ∈ (Finset.Icc (1 : ℤ) 30).filter (fun n =>
        apMem apUniv n ∧
        (∀ ij ∈ (∅ : Finset (Fin 4 × Fin 1)), ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣
          n + partialSum d ij.1.succ) ∧
        (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣
          n + partialSum d ij.1.succ))),
      ∏ i : Fin 4, ∏ j : Fin 1,
        centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)| ≤
      ((∏ p ∈ dStarSet P d, p : ℕ) : ℝ) * (apUniv.2 : ℝ) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3, 5, 7} : Finset ℕ)) 2 10 1 := by
    refine ⟨fun _ p hp => ?_, fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
      fun _ => by simp; norm_num⟩
    simp at hp; rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, by norm_num, by norm_num⟩
  let d : Fin 4 → ℤ := ![3, 5, -5, 7]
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
  let S : Finset (Fin 4 × Fin 1) := {(0, 0), (3, 0)}
  let U : Finset (Fin 4 × Fin 1) := {(1, 0), (2, 0)}
  have hd : InDSLr (J' := 1) (fun _ => {3, 5, 7}) 2 2 S ∅ 1 d := by
    have hnoP : ∀ {m : ℕ} (L' : Finset (Fin m × Fin 1)) (u : Fin m → ℤ),
        IsLAdmissible (J' := 1) (fun _ => {3, 5, 7}) 2 L' u := fun _ _ _ _ _ _ =>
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
  have hpart : IsPartition3 S ∅ U := by
    refine ⟨Finset.disjoint_empty_right _, by decide, Finset.disjoint_empty_left _, by decide⟩
  exact pilatte_lemma_9_2 hP hpart hd isCanonAP_apUniv (by simp [apUniv])
    (i₀ := 0) (j₀ := 0) (by decide) (by simp [apUniv, d, h3]) 1 30

end

end BallotBessel.PilatteWalks
