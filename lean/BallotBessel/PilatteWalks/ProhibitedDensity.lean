/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.ProhibitedSeq
import BallotBessel.PilatteWalks.TriangularSystems
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §13.1: Primitive Prohibited Constraints (Lemma 13.1) and Typical-Set Density (Lemma 13.2)

This file formalizes:
1. **Pilatte Lemma 13.1** (`pilatte_lemma_13_1`): for any primitive prohibited sequence `d` and any
   prime `p ∈ dStarSet P d`, either `p` is involved in a zero-shift single-interval constraint on `d`,
   or some prime `q` involved in a zero-shift single-interval constraint divides `d_k` with
   `q ∤ ∑_{i < k, p ∣ d_i} d_i`.
2. `primitive_prohibited_satisfies_tri_1`: every primitive prohibited sequence satisfies a `T = 1`,
   `κ = 0` triangular system.
3. **Pilatte Lemma 13.2** (`pilatte_lemma_13_2` and `pilatte_lemma_13_2_H0_third`): exact and
   `H₀^{-1/3} N` density bounds for `|(Icc a b) \ Y_L|` on any discrete interval `Icc a b`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-! ### 1. Pilatte Lemma 13.1 -/

private lemma eq_of_natAbs_eq_of_reduced {ℓ : ℕ} {d : Fin ℓ → ℤ} (hred : IsReducedSeq d)
    {i : Fin ℓ} (hi : i.1 + 1 < ℓ) (habs : (d ⟨i.1 + 1, hi⟩).natAbs = (d i).natAbs) :
    d ⟨i.1 + 1, hi⟩ = d i := by
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h
  · exact False.elim (hred i hi h)

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    exact le_trans hun (add_le_add_right ih _)

/-- **Pilatte Lemma 13.1:** Let `d : Fin ℓ → ℤ` be a primitive prohibited sequence with `(L : ℝ) < H₀`.
For every prime `p ∈ dStarSet P d`, either:
1. `p` is involved in a zero-shift single-interval constraint on `d`, OR
2. there is another prime `q` involved in a zero-shift single-interval constraint on `d` and an index
   `k : Fin ℓ` with `q ∣ |d_k|` such that `¬ ((q : ℤ) ∣ ∑_{i < k, p ∣ |d_i|} d_i)`. -/
theorem pilatte_lemma_13_1 {J' ℓ : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} (hLH₀ : (L : ℝ) < H₀)
    {d : Fin ℓ → ℤ} (hprim : IsPrimitiveProhibited P L d)
    {p : ℕ} (hp_star : p ∈ dStarSet P d) :
    (∃ (I : Finset (Fin ℓ)) (i₀ : Fin ℓ) (j₀ : Fin J'),
        IsUnionOfIntervals 1 I ∧ ConstraintHolds P d I i₀ j₀ 0 ∧ PrimeInvolved P d I i₀ j₀ p) ∨
    (∃ (q : ℕ) (I : Finset (Fin ℓ)) (i₀ : Fin ℓ) (j₀ : Fin J') (k : Fin ℓ),
        Nat.Prime q ∧ IsUnionOfIntervals 1 I ∧ ConstraintHolds P d I i₀ j₀ 0 ∧
        PrimeInvolved P d I i₀ j₀ q ∧ q ∣ (d k).natAbs ∧
        ¬ ((q : ℤ) ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.1 < k.1 ∧ p ∣ (d i).natAbs), d i)) := by
  classical
  obtain ⟨⟨hd_mem, hred, hℓ2, hℓL, hcons, p₀, hp₀_prime, ℓ₀, hℓ₀_pos, hℓ₀_lt,
    hp₀_d0, hp₀_nlast, hp₀_sum⟩, hno_sub⟩ := hprim
  have hℓ_pos : 0 < ℓ := by omega
  have hlast_lt : ℓ - 1 < ℓ := by omega
  have hp_prime : Nat.Prime p := ((mem_dStarSet_iff_dvd hP hd_mem p).mp hp_star).1
  obtain ⟨j₀, hj₀⟩ := (prime_dvd_signed_iff hP (hd_mem ⟨0, hℓ_pos⟩) hp₀_prime).mp
    (Int.ofNat_dvd_left.mpr (hp₀_d0 hℓ_pos))
  set I₁ : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ => ℓ₀ ≤ i.1
  have hI₁_int : IsUnionOfIntervals 1 I₁ := by
    have heq : I₁ = Finset.univ.filter (fun i : Fin ℓ => ℓ₀ ≤ i.1 ∧ i.1 < ℓ) := by
      ext i; simp [I₁]
    rw [heq]; exact isUnionOfIntervals_one_interval ℓ₀ ℓ le_rfl
  have hC₁ : ConstraintHolds P d I₁ ⟨0, hℓ_pos⟩ j₀ 0 := by
    unfold ConstraintHolds; rw [hj₀, add_zero]; exact hp₀_sum
  let tailSet : Finset (Fin ℓ) :=
    Finset.univ.filter fun h : Fin ℓ => ∀ k : Fin ℓ, h ≤ k → (d k).natAbs = (d ⟨ℓ - 1, hlast_lt⟩).natAbs
  have htail_ne : tailSet.Nonempty := ⟨⟨ℓ - 1, hlast_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun k hk => by
      have hk1 : ℓ - 1 ≤ k.1 := hk
      have hk2 : k.1 < ℓ := k.2
      have : k = ⟨ℓ - 1, hlast_lt⟩ := Fin.ext (by dsimp; omega)
      rw [this]⟩⟩
  set h : Fin ℓ := tailSet.min' htail_ne
  have hh_spec : ∀ k : Fin ℓ, h ≤ k → (d k).natAbs = (d ⟨ℓ - 1, hlast_lt⟩).natAbs :=
    (Finset.mem_filter.mp (Finset.min'_mem tailSet htail_ne)).2
  have hh_eq : ∀ k : Fin ℓ, h ≤ k → d k = d ⟨ℓ - 1, hlast_lt⟩ := by
    intro ⟨m, hm⟩ hle
    have hle' : h.1 ≤ m := hle
    have hstep : ∀ t (ht : h.1 + t < ℓ), d ⟨h.1 + t, ht⟩ = d h := by
      intro t; induction t with
      | zero => intro ht; congr 1
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have habs : (d ⟨h.1 + t + 1, ht⟩).natAbs = (d ⟨h.1 + t, by omega⟩).natAbs := by
          rw [hh_spec ⟨h.1 + t + 1, ht⟩ (show h.1 ≤ h.1 + t + 1 by omega),
              hh_spec ⟨h.1 + t, by omega⟩ (show h.1 ≤ h.1 + t by omega)]
        exact (eq_of_natAbs_eq_of_reduced hred (i := ⟨h.1 + t, by omega⟩) ht habs).trans hprev
    have h1 := hstep (m - h.1) (by omega)
    have h2 := hstep (ℓ - 1 - h.1) (by have := h.2; omega)
    have hm_eq : (⟨h.1 + (m - h.1), by omega⟩ : Fin ℓ) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
    have hl_eq : (⟨h.1 + (ℓ - 1 - h.1), by have := h.2; omega⟩ : Fin ℓ) = ⟨ℓ - 1, hlast_lt⟩ :=
      Fin.ext (by dsimp; have := h.2; omega)
    rw [hm_eq] at h1; rw [hl_eq] at h2
    exact h1.trans h2.symm
  have hh_pos : 0 < h.1 := by
    by_contra h0; push Not at h0
    have h0eq : h = ⟨0, hℓ_pos⟩ := Fin.ext (by dsimp; omega)
    have habs := hh_spec ⟨0, hℓ_pos⟩ (by rw [h0eq])
    exact hp₀_nlast hlast_lt (habs ▸ hp₀_d0 hℓ_pos)
  have hinv_tail : ∀ q : ℕ, Nat.Prime q → q ∣ (d h).natAbs → ¬ (q ∣ (d ⟨h.1 - 1, by omega⟩).natAbs) →
      PrimeInvolved P d I₁ ⟨0, hℓ_pos⟩ j₀ q := by
    intro q hq hqh hqprev
    have hfilt : I₁.filter (fun i => q ∣ (d i).natAbs) =
        Finset.univ.filter fun i : Fin ℓ => max ℓ₀ h.1 ≤ i.1 := by
      ext i; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, max_le_iff]
      constructor
      · rintro ⟨h1, hqi⟩; refine ⟨h1, ?_⟩
        by_contra hlt; push Not at hlt
        exact hqprev (hcons q hq i ⟨h.1 - 1, by omega⟩ h
          (show i.1 ≤ h.1 - 1 by omega) (show h.1 - 1 ≤ h.1 by omega) hqi hqh)
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [hh_eq i h2, ← hh_eq h le_rfl]; exact hqh
    unfold PrimeInvolved
    rw [hj₀, hfilt]
    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => max ℓ₀ h.1 ≤ i.1), d i =
        ((Finset.univ.filter (fun i : Fin ℓ => max ℓ₀ h.1 ≤ i.1)).card : ℤ) *
          d ⟨ℓ - 1, hlast_lt⟩ := by
      rw [Finset.sum_congr rfl fun i hi =>
        hh_eq i (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, max_le_iff] at hi; exact hi.2)]
      simp
    rw [hsum_eq]
    intro hdvd
    have hp₀_iprime : Prime (p₀ : ℤ) := Nat.prime_iff_prime_int.mp hp₀_prime
    rcases hp₀_iprime.dvd_or_dvd hdvd with hc | hdlast
    · have hcard_pos : 0 < (Finset.univ.filter (fun i : Fin ℓ => max ℓ₀ h.1 ≤ i.1)).card :=
        Finset.card_pos.mpr ⟨⟨ℓ - 1, hlast_lt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := h.2; omega⟩⟩
      have hcard_le : (Finset.univ.filter (fun i : Fin ℓ => max ℓ₀ h.1 ≤ i.1)).card ≤ ℓ := by
        calc _ ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_filter_le _ _
          _ = ℓ := by simp
      have hp₀_gt : H₀ < (p₀ : ℝ) := by
        rw [← hj₀]; exact (hP.1 j₀ _ (prime_dvd_natAbs_unique hP (hd_mem _) j₀).1).2.1
      have hcard_lt : (Finset.univ.filter (fun i : Fin ℓ => max ℓ₀ h.1 ≤ i.1)).card < p₀ := by
        have h1 : ((Finset.univ.filter (fun i : Fin ℓ => max ℓ₀ h.1 ≤ i.1)).card : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast le_trans hcard_le hℓL
        exact_mod_cast lt_trans (lt_of_le_of_lt h1 hLH₀) hp₀_gt
      exact Nat.not_dvd_of_pos_of_lt hcard_pos hcard_lt (Int.ofNat_dvd.mp hc)
    · exact hp₀_nlast hlast_lt (Int.ofNat_dvd_left.mp hdlast)
  have hex_p1 : ∃ j₁ : Fin J', ¬ (dPrime P (d h) j₁ ∣ (d ⟨h.1 - 1, by omega⟩).natAbs) := by
    by_contra hall; push Not at hall
    have habs_prev : (d ⟨h.1 - 1, by omega⟩).natAbs = (d ⟨ℓ - 1, hlast_lt⟩).natAbs := by
      rw [← hh_spec h le_rfl, ← prod_dPrime_eq_natAbs hP (hd_mem ⟨h.1 - 1, by omega⟩),
          ← prod_dPrime_eq_natAbs hP (hd_mem h)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hmem1 := (prime_dvd_natAbs_unique hP (hd_mem h) j).1
      exact ((prime_dvd_natAbs_unique hP (hd_mem ⟨h.1 - 1, by omega⟩) j).2.2 _ hmem1 (hall j)).symm
    have hprev_tail : ⟨h.1 - 1, by omega⟩ ∈ tailSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩
      by_cases hkh : h ≤ k
      · exact hh_spec k hkh
      · have hk1 : h.1 - 1 ≤ k.1 := hk
        have hk2 : ¬ (h.1 ≤ k.1) := hkh
        have hkeq : k = ⟨h.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hkeq]; exact habs_prev
    have hle : h.1 ≤ h.1 - 1 := Finset.min'_le tailSet ⟨h.1 - 1, by omega⟩ hprev_tail
    omega
  obtain ⟨j₁, hj₁_ndvd⟩ := hex_p1
  set p₁ := dPrime P (d h) j₁
  have hp₁_prime : Nat.Prime p₁ := dPrime_prime hP (hd_mem h) j₁
  have hp₁_dvd_h : p₁ ∣ (d h).natAbs := (prime_dvd_natAbs_unique hP (hd_mem h) j₁).2.1
  have hp₁_inv_C₁ : PrimeInvolved P d I₁ ⟨0, hℓ_pos⟩ j₀ p₁ := hinv_tail p₁ hp₁_prime hp₁_dvd_h hj₁_ndvd
  have hp₁_ndvd_lt : ∀ i : Fin ℓ, i.1 < h.1 → ¬ (p₁ ∣ (d i).natAbs) := fun i hi hdvd =>
    hj₁_ndvd (hcons p₁ hp₁_prime i ⟨h.1 - 1, by omega⟩ h
      (show i.1 ≤ h.1 - 1 by omega) (show h.1 - 1 ≤ h.1 by omega) hdvd hp₁_dvd_h)
  set Jset : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ => i.1 < h.1 ∧ p ∣ (d i).natAbs
  by_cases hJne : Jset.Nonempty
  · by_cases hsum_ndvd : ¬ ((p₁ : ℤ) ∣ ∑ i ∈ Jset, d i)
    · right
      exact ⟨p₁, I₁, ⟨0, hℓ_pos⟩, j₀, h, hp₁_prime, hI₁_int, hC₁, hp₁_inv_C₁, hp₁_dvd_h, hsum_ndvd⟩
    · push Not at hsum_ndvd
      set a₁ : Fin ℓ := Jset.min' hJne
      set a₂ : Fin ℓ := Jset.max' hJne
      have ha₁_mem := Finset.mem_filter.mp (Finset.min'_mem Jset hJne)
      have ha₂_mem := Finset.mem_filter.mp (Finset.max'_mem Jset hJne)
      have ha₁_le_a₂ : a₁.1 ≤ a₂.1 := Finset.min'_le Jset a₂ (Finset.max'_mem Jset hJne)
      have hJeq : Jset = Finset.univ.filter fun i : Fin ℓ => a₁.1 ≤ i.1 ∧ i.1 ≤ a₂.1 := by
        ext i; simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi; exact ⟨Finset.min'_le Jset i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
            Finset.le_max' Jset i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨lt_of_le_of_lt h2 ha₂_mem.2.1,
            hcons p hp_prime a₁ i a₂ h1 h2 ha₁_mem.2.2 ha₂_mem.2.2⟩
      have ha₁_lt_a₂ : a₁.1 < a₂.1 := by
        by_contra hle; push Not at hle
        have hsing : Jset = {a₁} := by
          ext i; rw [hJeq, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, h1, h2⟩ => Fin.ext (by omega),
            fun hi => by subst hi; exact ⟨Finset.mem_univ _, le_rfl, by omega⟩⟩
        rw [hsing, Finset.sum_singleton] at hsum_ndvd
        exact hp₁_ndvd_lt a₁ ha₁_mem.2.1 (Int.ofNat_dvd_left.mp hsum_ndvd)
      have hrev_proh : IsProhibited P L (revSlice d a₁.1 (h.1 - a₁.1 + 1) (by have := h.2; omega)) := by
        refine ⟨fun i => hd_mem _, isReducedSeq_revSlice hred _ _ _, by omega, by have := h.2; omega,
          isConsecutiveSeq_revSlice hcons _ _ _, p₁, hp₁_prime, h.1 - a₂.1, by omega, by omega,
          fun _ => by
            dsimp [revSlice]
            convert hp₁_dvd_h using 3; exact Fin.ext (by dsimp; omega),
          fun _ => by
            dsimp [revSlice]
            intro hdvd; apply hp₁_ndvd_lt a₁ ha₁_mem.2.1
            convert hdvd using 3; exact Fin.ext (by dsimp; omega), ?_⟩
        have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (h.1 - a₁.1 + 1) => h.1 - a₂.1 ≤ i.1),
              revSlice d a₁.1 (h.1 - a₁.1 + 1) (by have := h.2; omega) i = ∑ i ∈ Jset, d i := by
          rw [hJeq]
          refine Finset.sum_nbij (fun i => ⟨a₁.1 + (h.1 - a₁.1 + 1) - 1 - i.1, by have := h.2; omega⟩) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; have := i.2; omega
          · intro i₁ _ i₂ _ heq
            have hv := congrArg Fin.val heq; dsimp at hv; have := i₁.2; have := i₂.2; exact Fin.ext (by omega)
          · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨h.1 - j.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩),
              Fin.ext (by dsimp; omega)⟩
          · intro i _; rfl
        rw [hbij]; exact hsum_ndvd
      have ha1_eq_0 : a₁.1 = 0 ∧ h.1 = ℓ - 1 := by
        by_contra hne
        have hlt : h.1 - a₁.1 + 1 < ℓ := by have := h.2; omega
        exact (hno_sub a₁.1 (h.1 - a₁.1 + 1) hlt (by have := h.2; omega)).2 hrev_proh
      have h1_lt : 1 < ℓ := by omega
      set p₂ := dPrime P (d ⟨1, h1_lt⟩) j₀
      have hp₂_prime : Nat.Prime p₂ := dPrime_prime hP (hd_mem ⟨1, h1_lt⟩) j₀
      have hp₂_dvd_1 : p₂ ∣ (d ⟨1, h1_lt⟩).natAbs :=
        (prime_dvd_natAbs_unique hP (hd_mem ⟨1, h1_lt⟩) j₀).2.1
      have hp₂_ndvd_0 : ¬ (p₂ ∣ (d ⟨0, hℓ_pos⟩).natAbs) := by
        intro hdvd0
        have hp₂_eq_p₀ : p₂ = p₀ := by
          rw [← hj₀]
          exact (prime_dvd_natAbs_unique hP (hd_mem ⟨0, hℓ_pos⟩) j₀).2.2 p₂
            (prime_dvd_natAbs_unique hP (hd_mem ⟨1, h1_lt⟩) j₀).1 hdvd0
        rw [hp₂_eq_p₀] at hp₂_dvd_1
        by_cases hℓ₀1 : ℓ₀ = 1
        · have hsum2 : (p₀ : ℤ) ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 2 ≤ i.1), d i := by
            have hsplit : (Finset.univ.filter fun i : Fin ℓ => 1 ≤ i.1) =
                insert ⟨1, h1_lt⟩ (Finset.univ.filter fun i : Fin ℓ => 2 ≤ i.1) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            dsimp only [I₁] at hp₀_sum
            rw [hℓ₀1, hsplit, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)] at hp₀_sum
            have hd1 : (p₀ : ℤ) ∣ d ⟨1, h1_lt⟩ := Int.ofNat_dvd_left.mpr hp₂_dvd_1
            have := dvd_sub hp₀_sum hd1
            convert this using 1; ring
          by_cases hℓ3 : ℓ = 3
          · have hsing2 : (Finset.univ.filter fun i : Fin ℓ => 2 ≤ i.1) = {⟨ℓ - 1, hlast_lt⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff]; have := i.2; omega
            rw [hsing2, Finset.sum_singleton] at hsum2
            exact hp₀_nlast hlast_lt (Int.ofNat_dvd_left.mp hsum2)
          · have hfwd_proh : IsProhibited P L (fwdSlice d 1 (ℓ - 1) (by omega)) := by
              refine ⟨fun i => hd_mem _, isReducedSeq_fwdSlice hred _ _ _, by omega, by omega,
                isConsecutiveSeq_fwdSlice hcons _ _ _, p₀, hp₀_prime, 1, by omega, by omega,
                fun _ => by dsimp [fwdSlice]; exact hp₂_dvd_1,
                fun _ => by
                  dsimp [fwdSlice]
                  have : (⟨1 + (ℓ - 1 - 1), by omega⟩ : Fin ℓ) = ⟨ℓ - 1, hlast_lt⟩ := Fin.ext (by dsimp; omega)
                  rw [this]; exact hp₀_nlast hlast_lt, ?_⟩
              have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (ℓ - 1) => 1 ≤ i.1),
                    fwdSlice d 1 (ℓ - 1) (by omega) i =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 2 ≤ i.1), d i := by
                refine Finset.sum_nbij (fun i => ⟨1 + i.1, by omega⟩) ?_ ?_ ?_ ?_
                · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
                · intro i₁ _ i₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
                · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact ⟨⟨j.1 - 1, by have := j.2; omega⟩,
                    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩),
                    Fin.ext (by dsimp; omega)⟩
                · intro i _; rfl
              rw [hbij]; exact hsum2
            exact (hno_sub 1 (ℓ - 1) (by omega) (by omega)).1 hfwd_proh
        · have hfwd_proh : IsProhibited P L (fwdSlice d 1 (ℓ - 1) (by omega)) := by
            refine ⟨fun i => hd_mem _, isReducedSeq_fwdSlice hred _ _ _, by omega, by omega,
              isConsecutiveSeq_fwdSlice hcons _ _ _, p₀, hp₀_prime, ℓ₀ - 1, by omega, by omega,
              fun _ => by dsimp [fwdSlice]; exact hp₂_dvd_1,
              fun _ => by
                dsimp [fwdSlice]
                have : (⟨1 + (ℓ - 1 - 1), by omega⟩ : Fin ℓ) = ⟨ℓ - 1, hlast_lt⟩ := Fin.ext (by dsimp; omega)
                rw [this]; exact hp₀_nlast hlast_lt, ?_⟩
            have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (ℓ - 1) => ℓ₀ - 1 ≤ i.1),
                  fwdSlice d 1 (ℓ - 1) (by omega) i =
                ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => ℓ₀ ≤ i.1), d i := by
              refine Finset.sum_nbij (fun i => ⟨1 + i.1, by omega⟩) ?_ ?_ ?_ ?_
              · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
              · intro i₁ _ i₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
              · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact ⟨⟨j.1 - 1, by have := j.2; omega⟩,
                  Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩),
                  Fin.ext (by dsimp; omega)⟩
              · intro i _; rfl
            rw [hbij]; exact hp₀_sum
          exact (hno_sub 1 (ℓ - 1) (by omega) (by omega)).1 hfwd_proh
      have hJ_int : IsUnionOfIntervals 1 Jset := by
        have heq : Jset = Finset.univ.filter (fun i : Fin ℓ => a₁.1 ≤ i.1 ∧ i.1 < a₂.1 + 1) := by
          rw [hJeq]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [heq]; exact isUnionOfIntervals_one_interval a₁.1 (a₂.1 + 1) (by have := a₂.2; omega)
      have hC₂ : ConstraintHolds P d Jset h j₁ 0 := by
        unfold ConstraintHolds; rw [add_zero]; exact hsum_ndvd
      have hp₂_inv_C₂ : PrimeInvolved P d Jset h j₁ p₂ := by
        unfold PrimeInvolved; intro hnot
        set S₂ := Jset.filter fun i => p₂ ∣ (d i).natAbs
        have h1_in_S₂ : ⟨1, h1_lt⟩ ∈ S₂ := Finset.mem_filter.mpr
          ⟨by rw [hJeq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, hp₂_dvd_1⟩
        have hS₂_ne : S₂.Nonempty := ⟨⟨1, h1_lt⟩, h1_in_S₂⟩
        set b₂ : Fin ℓ := S₂.max' hS₂_ne
        have hb₂_mem := Finset.mem_filter.mp (Finset.max'_mem S₂ hS₂_ne)
        have hb₂_lt_h : b₂.1 < h.1 := (Finset.mem_filter.mp hb₂_mem.1).2.1
        have h1_le_b₂ : 1 ≤ b₂.1 := Finset.le_max' S₂ ⟨1, h1_lt⟩ h1_in_S₂
        have hb₂_le_a₂ : b₂.1 ≤ a₂.1 := by
          have hb₂J := hb₂_mem.1; rw [hJeq, Finset.mem_filter] at hb₂J; exact hb₂J.2.2
        have hS₂_eq : S₂ = Finset.univ.filter fun i : Fin ℓ => 1 ≤ i.1 ∧ i.1 ≤ b₂.1 := by
          ext i; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hiJ, hip2⟩
            have hi1 : 1 ≤ i.1 := by
              by_contra h0; push Not at h0
              have : i = ⟨0, hℓ_pos⟩ := Fin.ext (by dsimp; omega)
              rw [this] at hip2; exact hp₂_ndvd_0 hip2
            exact ⟨hi1, Finset.le_max' S₂ i (Finset.mem_filter.mpr ⟨hiJ, hip2⟩)⟩
          · rintro ⟨h1i, hib2⟩
            refine ⟨?_, hcons p₂ hp₂_prime ⟨1, h1_lt⟩ i b₂ h1i hib2 hp₂_dvd_1 hb₂_mem.2⟩
            rw [hJeq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega, by omega⟩
        have h1_lt_b₂ : 1 < b₂.1 := by
          by_contra hle; push Not at hle
          have hsing : S₂ = {⟨1, h1_lt⟩} := by
            ext i; rw [hS₂_eq, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
            exact ⟨fun ⟨_, h1, h2⟩ => by dsimp; omega,
              fun hi => by dsimp at hi; exact ⟨Finset.mem_univ _, by omega, by omega⟩⟩
          rw [hsing, Finset.sum_singleton] at hnot
          exact hp₁_ndvd_lt ⟨1, h1_lt⟩ (by dsimp; omega) (Int.ofNat_dvd_left.mp hnot)
        have hrev2_proh : IsProhibited P L (revSlice d 1 (ℓ - 1) (by omega)) := by
          refine ⟨fun i => hd_mem _, isReducedSeq_revSlice hred _ _ _, by omega, by omega,
            isConsecutiveSeq_revSlice hcons _ _ _, p₁, hp₁_prime, h.1 - b₂.1, by omega, by omega,
            fun _ => by
              dsimp [revSlice]
              convert hp₁_dvd_h using 3; exact Fin.ext (by dsimp; omega),
            fun _ => by
              dsimp [revSlice]
              intro hdvd; apply hp₁_ndvd_lt ⟨1, h1_lt⟩ (by dsimp; omega)
              convert hdvd using 3; exact Fin.ext (by dsimp; omega), ?_⟩
          have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (ℓ - 1) => h.1 - b₂.1 ≤ i.1),
                revSlice d 1 (ℓ - 1) (by omega) i = ∑ i ∈ S₂, d i := by
            rw [hS₂_eq]
            refine Finset.sum_nbij (fun i => ⟨1 + (ℓ - 1) - 1 - i.1, by omega⟩) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; have := i.2; omega
            · intro i₁ _ i₂ _ heq
              have := congrArg Fin.val heq; dsimp at this; have := i₁.2; have := i₂.2; exact Fin.ext (by omega)
            · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨⟨h.1 - j.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩),
                Fin.ext (by dsimp; omega)⟩
            · intro i _; rfl
          rw [hbij]; exact hnot
        exact (hno_sub 1 (ℓ - 1) (by omega) (by omega)).2 hrev2_proh
      right
      refine ⟨p₂, Jset, h, j₁, ⟨1, h1_lt⟩, hp₂_prime, hJ_int, hC₂, hp₂_inv_C₂, hp₂_dvd_1, ?_⟩
      have hsing0 : (Finset.univ.filter fun i : Fin ℓ => i.1 < 1 ∧ p ∣ (d i).natAbs) = {⟨0, hℓ_pos⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨h1, _⟩; omega
        · intro hi0; refine ⟨by omega, ?_⟩
          have heq : i = a₁ := Fin.ext (by omega)
          rw [heq]; exact ha₁_mem.2.2
      rw [hsing0, Finset.sum_singleton]
      exact fun hdvd => hp₂_ndvd_0 (Int.ofNat_dvd_left.mp hdvd)
  · left
    have hJemp : ∀ i : Fin ℓ, i.1 < h.1 → ¬ (p ∣ (d i).natAbs) := fun i hi hdvd =>
      hJne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hdvd⟩⟩
    obtain ⟨_, i_p, hi_p⟩ := (mem_dStarSet_iff_dvd hP hd_mem p).mp hp_star
    have hi_ge_h : h ≤ i_p := by
      by_contra hlt; push Not at hlt
      exact hJemp i_p hlt hi_p
    have hp_dvd_h : p ∣ (d h).natAbs := by
      have heq : d i_p = d h := (hh_eq i_p hi_ge_h).trans (hh_eq h le_rfl).symm
      rwa [← heq]
    exact ⟨I₁, ⟨0, hℓ_pos⟩, j₀, hI₁_int, hC₁,
      hinv_tail p hp_prime hp_dvd_h (hJemp ⟨h.1 - 1, by omega⟩ (by dsimp; omega))⟩

/-- Immediate corollary of `pilatte_lemma_13_1`: every primitive prohibited sequence `d : Fin ℓ → ℤ`
(when `1 ≤ J'` and `(L : ℝ) < H₀`) satisfies a triangular system with `T = 1` and shift `κ = 0`. -/
theorem primitive_prohibited_satisfies_tri_1 {J' ℓ : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hJ' : 1 ≤ J') {L : ℕ} (hLH₀ : (L : ℝ) < H₀)
    {d : Fin ℓ → ℤ} (hprim : IsPrimitiveProhibited P L d) :
    SatisfiesTriangularSystem P d 1 0 := by
  have hℓ0 : 0 < ℓ := by have := hprim.1.2.2.1; omega
  set p := dPrime P (d ⟨0, hℓ0⟩) ⟨0, hJ'⟩
  have hp_star : p ∈ dStarSet P d := dPrime_mem_dStarSet P d ⟨0, hℓ0⟩ ⟨0, hJ'⟩
  have hp_prime : Nat.Prime p := dPrime_prime hP (hprim.1.1 ⟨0, hℓ0⟩) ⟨0, hJ'⟩
  rcases pilatte_lemma_13_1 hP hLH₀ hprim hp_star with
    ⟨I, i₀, j₀, hI, hC, hinv⟩ | ⟨q, I, i₀, j₀, _, hq, hI, hC, hinv, _, _⟩
  · exact ⟨0, fun _ => I, fun _ => i₀, fun _ => j₀, fun _ => p, by norm_num, by norm_num,
      fun _ => isUnionOfIntervals_mono (by decide : 1 ≤ 10) hI,
      fun _ => hC, fun _ => hp_prime, fun _ => hinv,
      fun s t hst => by fin_cases s; fin_cases t; exact False.elim (lt_irrefl _ hst)⟩
  · exact ⟨0, fun _ => I, fun _ => i₀, fun _ => j₀, fun _ => q, by norm_num, by norm_num,
      fun _ => isUnionOfIntervals_mono (by decide : 1 ≤ 10) hI,
      fun _ => hC, fun _ => hq, fun _ => hinv,
      fun s t hst => by fin_cases s; fin_cases t; exact False.elim (lt_irrefl _ hst)⟩

/-! ### 2. Pilatte Lemma 13.2: Density bound `|(Icc a b) \ Y_L| ≪ H₀^{-1/3} N` -/

/-- Sum of reciprocal moduli of all prohibited progressions `Q ∈ 𝒴` via Lemma 13.1 + Lemma 11.6. -/
theorem sum_inv_prohibitedProgs_le {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hJ' : 1 ≤ J') (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H)
    {L : ℕ} (hLH₀ : (L : ℝ) < H₀) :
    ∑ Q ∈ prohibitedProgs P L, (1 / (Q.2 : ℝ)) ≤
      ∑ ℓ ∈ Finset.Ioc 2 L,
        (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
          (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) *
          (max 1 V) ^ (ℓ * J') * ((2 + Real.log H) / H₀) := by
  classical
  calc ∑ Q ∈ prohibitedProgs P L, (1 / (Q.2 : ℝ))
      ≤ ∑ ℓ ∈ Finset.Ioc 2 L,
          ∑ Q ∈ (primProhibitedOfLen P L ℓ).image (prohibitedAP P), (1 / (Q.2 : ℝ)) :=
        sum_biUnion_le_of_nonneg (fun _ => by positivity)
    _ ≤ ∑ ℓ ∈ Finset.Ioc 2 L,
          ∑ d ∈ primProhibitedOfLen P L ℓ, (1 / ((prohibitedAP P d).2 : ℝ)) := by
        refine Finset.sum_le_sum fun ℓ _ => Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    _ = ∑ ℓ ∈ Finset.Ioc 2 L,
          ∑ d ∈ primProhibitedOfLen P L ℓ, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) := by
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun d hd => ?_
        have hprim := ((mem_primProhibitedOfLen_iff P L ℓ d).mp hd).2
        have hspec := prohibitedAP_spec hP hprim.1.1 hprim.1.2.2.2.2.1
        rw [hspec.2.1, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun p _ => (one_div (p : ℝ)).symm
    _ ≤ ∑ ℓ ∈ Finset.Ioc 2 L,
          (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
            (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) *
            (max 1 V) ^ (ℓ * J') * ((2 + Real.log H) / H₀) := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        have hb := pilatte_lemma_11_6 (T := 1) (B := 0) hP hH₀ hH (primProhibitedOfLen P L ℓ)
          (fun d hd => ((mem_primProhibitedOfLen_iff P L ℓ d).mp hd).1)
          (fun d hd => primitive_prohibited_satisfies_tri_1 hP hJ' hLH₀
            ((mem_primProhibitedOfLen_iff P L ℓ d).mp hd).2)
        simpa only [pow_one, mul_zero, zero_add, Nat.cast_one, mul_one] using hb

/-- **Pilatte Lemma 13.2 (explicit finite form on any discrete interval `Icc a b`):**
Whenever every prohibited progression `Q ∈ 𝒴` has modulus `Q.2 ≤ (Icc a b).card`,
`|(Icc a b) \ Y_L| ≤ 2 * |(Icc a b)| * ∑_{ℓ ∈ Ioc 2 L} 2^ℓ * (ℓ*J')^(ℓ*J') * ((ℓ+1)^20 * (ℓ*J')^2) * (max 1 V)^(ℓ*J') * ((2 + log H) / H₀)`. -/
theorem pilatte_lemma_13_2 {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hJ' : 1 ≤ J') (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H)
    {L : ℕ} (hLH₀ : (L : ℝ) < H₀) (a b : ℤ)
    (hmod_le : ∀ Q ∈ prohibitedProgs P L, Q.2 ≤ (Finset.Icc a b).card) :
    (((Finset.Icc a b).filter (fun n => n ∉ typicalSetYL P L)).card : ℝ) ≤
      2 * ((Finset.Icc a b).card : ℝ) *
        ∑ ℓ ∈ Finset.Ioc 2 L,
          (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
            (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) *
            (max 1 V) ^ (ℓ * J') * ((2 + Real.log H) / H₀) := by
  classical
  set I := Finset.Icc a b
  have hsub : I.filter (fun n => n ∉ typicalSetYL P L) ⊆
      (prohibitedProgs P L).biUnion (fun Q => I.filter (fun n => apMem Q n)) := by
    intro n hn
    obtain ⟨hnI, hnot⟩ := Finset.mem_filter.mp hn
    simp only [typicalSetYL, Set.mem_ofPred_eq, not_forall, not_not] at hnot
    obtain ⟨Q, hQ, hQn⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨Q, hQ, Finset.mem_filter.mpr ⟨hnI, hQn⟩⟩
  have hcard_union : ((I.filter (fun n => n ∉ typicalSetYL P L)).card : ℝ) ≤
      ∑ Q ∈ prohibitedProgs P L, ((I.filter (fun n => apMem Q n)).card : ℝ) := by
    have hnat : (I.filter (fun n => n ∉ typicalSetYL P L)).card ≤
        ∑ Q ∈ prohibitedProgs P L, (I.filter (fun n => apMem Q n)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    exact_mod_cast hnat
  have hterm : ∀ Q ∈ prohibitedProgs P L,
      ((I.filter (fun n => apMem Q n)).card : ℝ) ≤ 2 * (I.card : ℝ) * (1 / (Q.2 : ℝ)) := by
    intro Q hQ
    obtain ⟨ℓ, _, d, hd, rfl⟩ := (mem_prohibitedProgs_iff P L Q).mp hQ
    have hprim := ((mem_primProhibitedOfLen_iff P L ℓ d).mp hd).2
    have hspec := prohibitedAP_spec hP hprim.1.1 hprim.1.2.2.2.2.1
    have hcnt := ap_card_Icc_le_real hspec.1 a b
    have hq_pos : (0 : ℝ) < ((prohibitedAP P d).2 : ℝ) := by exact_mod_cast hspec.1.1
    have hq_le : ((prohibitedAP P d).2 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hmod_le _ hQ
    have h1_le : (1 : ℝ) ≤ (I.card : ℝ) / ((prohibitedAP P d).2 : ℝ) := (one_le_div hq_pos).mpr hq_le
    have hdiv_eq : (I.card : ℝ) / ((prohibitedAP P d).2 : ℝ) =
        (I.card : ℝ) * (1 / ((prohibitedAP P d).2 : ℝ)) := by ring
    linarith
  calc ((I.filter (fun n => n ∉ typicalSetYL P L)).card : ℝ)
      ≤ ∑ Q ∈ prohibitedProgs P L, ((I.filter (fun n => apMem Q n)).card : ℝ) := hcard_union
    _ ≤ ∑ Q ∈ prohibitedProgs P L, 2 * (I.card : ℝ) * (1 / (Q.2 : ℝ)) := Finset.sum_le_sum hterm
    _ = 2 * (I.card : ℝ) * ∑ Q ∈ prohibitedProgs P L, (1 / (Q.2 : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 2 * (I.card : ℝ) * ∑ ℓ ∈ Finset.Ioc 2 L,
          (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
            (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) *
            (max 1 V) ^ (ℓ * J') * ((2 + Real.log H) / H₀) :=
        mul_le_mul_of_nonneg_left (sum_inv_prohibitedProgs_le hP hJ' hH₀ hH hLH₀) (by positivity)

/-- **Pilatte Lemma 13.2 (`H₀^{-1/3} N` form):** When the combinatorial prefactor times `(2 + log H)`
is bounded by `H₀^{2/3}`, `|(Icc a b) \ Y_L| ≤ H₀^{-1/3} * |(Icc a b)|`. -/
theorem pilatte_lemma_13_2_H0_third {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hJ' : 1 ≤ J') (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H)
    {L : ℕ} (hLH₀ : (L : ℝ) < H₀) (a b : ℤ)
    (hmod_le : ∀ Q ∈ prohibitedProgs P L, Q.2 ≤ (Finset.Icc a b).card)
    (hdom : 2 * (∑ ℓ ∈ Finset.Ioc 2 L,
        (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
          (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) *
          (max 1 V) ^ (ℓ * J')) * (2 + Real.log H) ≤ H₀ ^ (2 / 3 : ℝ)) :
    (((Finset.Icc a b).filter (fun n => n ∉ typicalSetYL P L)).card : ℝ) ≤
      H₀ ^ (-(1 / 3 : ℝ)) * ((Finset.Icc a b).card : ℝ) := by
  have hH₀_pos : 0 < H₀ := by linarith
  have hbase := pilatte_lemma_13_2 hP hJ' hH₀ hH hLH₀ a b hmod_le
  have hfact : ∑ ℓ ∈ Finset.Ioc 2 L,
        (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
          (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) *
          (max 1 V) ^ (ℓ * J') * ((2 + Real.log H) / H₀) =
      (∑ ℓ ∈ Finset.Ioc 2 L,
        (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
          (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) *
          (max 1 V) ^ (ℓ * J')) * ((2 + Real.log H) / H₀) := by rw [← Finset.sum_mul]
  rw [hfact] at hbase
  have hdiv : 2 * (∑ ℓ ∈ Finset.Ioc 2 L,
        (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
          (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) *
          (max 1 V) ^ (ℓ * J')) * ((2 + Real.log H) / H₀) ≤ H₀ ^ (-(1 / 3 : ℝ)) := by
    have hrpow : H₀ ^ (2 / 3 : ℝ) / H₀ = H₀ ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_sub_one hH₀_pos.ne']; norm_num
    rw [← hrpow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hdom hH₀_pos.le
  calc (((Finset.Icc a b).filter (fun n => n ∉ typicalSetYL P L)).card : ℝ)
      ≤ ((Finset.Icc a b).card : ℝ) *
          (2 * (∑ ℓ ∈ Finset.Ioc 2 L,
            (2 : ℝ) ^ ℓ * ((ℓ * J' : ℕ) : ℝ) ^ (ℓ * J') *
              (((ℓ + 1 : ℕ) : ℝ) ^ 20 * ((ℓ * J' : ℕ) : ℝ) ^ 2) *
              (max 1 V) ^ (ℓ * J')) * ((2 + Real.log H) / H₀)) := by linarith
    _ ≤ ((Finset.Icc a b).card : ℝ) * H₀ ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    _ = H₀ ^ (-(1 / 3 : ℝ)) * ((Finset.Icc a b).card : ℝ) := mul_comm _ _

/-- Concrete non-vacuity witness for `pilatte_lemma_13_2_H0_third`:
at `J' = 1, P = {5, 7}, H₀ = 4, H = 8, L = 2`, on any discrete interval `Icc a b`. -/
example (a b : ℤ) :
    let P : Fin 1 → Finset ℕ := fun _ => {5, 7}
    (((Finset.Icc a b).filter (fun n => n ∉ typicalSetYL P 2)).card : ℝ) ≤
      (4 : ℝ) ^ (-(1 / 3 : ℝ)) * ((Finset.Icc a b).card : ℝ) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({5, 7} : Finset ℕ)) 4 8 1 := by
    refine ⟨fun _ p hp => ?_, fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
      fun _ => by simp; norm_num⟩
    simp at hp; rcases hp with rfl | rfl
    · exact ⟨by decide, by norm_num, by norm_num⟩
    · exact ⟨by decide, by norm_num, by norm_num⟩
  exact pilatte_lemma_13_2_H0_third (L := 2) hP le_rfl (by norm_num) (by norm_num) (by norm_num)
    a b (fun Q hQ => by simp [prohibitedProgs] at hQ)
    (by simp; exact Real.rpow_nonneg (by norm_num) _)

end

end BallotBessel.PilatteWalks
