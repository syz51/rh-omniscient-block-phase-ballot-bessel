/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.CanonAP
import BallotBessel.PilatteWalks.PrimeColoringAndBound
import BallotBessel.PilatteWalks.WalkTraceExpansion
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pilatte §7: Prohibited Sequences, Associated Progressions `𝒴`, and Typical Set `Y_L`

This file formalizes Pilatte Definitions 7.2–7.4:
- `IsReducedSeq` (Def 7.2), `IsConsecutiveSeq` (Def 7.3(1)),
- `IsProhibited`, `fwdSlice`, `revSlice`, `IsPrimitiveProhibited` (Def 7.3),
- `exists_prohibitedAP` & `prohibitedAP` (Def 7.4: nonempty squarefree progression of modulus
  `∏_{p ∈ dStarSet P d} p`),
- `primProhibitedOfLen`, `prohibitedProgs` (`𝒴`), and `typicalSetYL` (`Y_L = ℤ \ ⋃ 𝒴`).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-! ### 1. Pilatte Definitions 7.2–7.3 -/

/-- **Pilatte Definition 7.2:** `d : Fin ℓ → ℤ` is reduced if `d_{i+1} ≠ -d_i` for `i + 1 < ℓ`. -/
def IsReducedSeq {ℓ : ℕ} (d : Fin ℓ → ℤ) : Prop :=
  ∀ (i : Fin ℓ) (hi : i.1 + 1 < ℓ), d ⟨i.1 + 1, hi⟩ ≠ -d i

/-- **Pilatte Definition 7.3(1):** For every prime `q`, `{i : Fin ℓ | q ∣ |d_i|}` is a discrete
interval (order-convex). -/
def IsConsecutiveSeq {ℓ : ℕ} (d : Fin ℓ → ℤ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → ∀ a b c : Fin ℓ, a ≤ b → b ≤ c →
    q ∣ (d a).natAbs → q ∣ (d c).natAbs → q ∣ (d b).natAbs

/-- **Pilatte Definition 7.3 (Prohibited sequence):** A reduced consecutive sequence `d ∈ (±D)^ℓ`
with `2 < ℓ ≤ L` admitting a prime `p` and `0 < ℓ₀ < ℓ - 1` such that `p ∣ d_0`, `p ∤ d_{ℓ-1}`,
and `p ∣ ∑_{i ≥ ℓ₀} d_i`. -/
def IsProhibited {J' ℓ : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ) (d : Fin ℓ → ℤ) : Prop :=
  (∀ i, d i ∈ signedPrimeProducts P) ∧
  IsReducedSeq d ∧
  2 < ℓ ∧ ℓ ≤ L ∧
  IsConsecutiveSeq d ∧
  ∃ (p : ℕ), Nat.Prime p ∧ ∃ (ℓ₀ : ℕ), 0 < ℓ₀ ∧ ℓ₀ + 1 < ℓ ∧
    (∀ h0 : 0 < ℓ, p ∣ (d ⟨0, h0⟩).natAbs) ∧
    (∀ hlast : ℓ - 1 < ℓ, ¬ (p ∣ (d ⟨ℓ - 1, hlast⟩).natAbs)) ∧
    ((p : ℤ) ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => ℓ₀ ≤ i.1), d i)

/-- Forward contiguous subslice `(d_{k₁}, ..., d_{k₁ + len - 1})`. -/
def fwdSlice {ℓ : ℕ} (d : Fin ℓ → ℤ) (k₁ len : ℕ) (hb : k₁ + len ≤ ℓ) : Fin len → ℤ :=
  fun i => d ⟨k₁ + i.1, by omega⟩

/-- Reversed contiguous subslice `(d_{k₁ + len - 1}, ..., d_{k₁})`. -/
def revSlice {ℓ : ℕ} (d : Fin ℓ → ℤ) (k₁ len : ℕ) (hb : k₁ + len ≤ ℓ) : Fin len → ℤ :=
  fun i => d ⟨k₁ + len - 1 - i.1, by omega⟩

/-- **Pilatte Definition 7.3 (Primitive prohibited sequence):** Prohibited, and no proper
contiguous forward or reversed subslice of length `< ℓ` is prohibited. -/
def IsPrimitiveProhibited {J' ℓ : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ) (d : Fin ℓ → ℤ) : Prop :=
  IsProhibited P L d ∧
  ∀ (k₁ len : ℕ), len < ℓ → ∀ (hb : k₁ + len ≤ ℓ),
    ¬ IsProhibited P L (fwdSlice d k₁ len hb) ∧ ¬ IsProhibited P L (revSlice d k₁ len hb)

lemma isReducedSeq_fwdSlice {ℓ : ℕ} {d : Fin ℓ → ℤ} (h : IsReducedSeq d)
    (k₁ len : ℕ) (hb : k₁ + len ≤ ℓ) : IsReducedSeq (fwdSlice d k₁ len hb) := by
  intro i hi
  have h1 := h ⟨k₁ + i.1, by omega⟩ (by dsimp; omega)
  have heq : (⟨k₁ + i.1 + 1, by omega⟩ : Fin ℓ) = ⟨k₁ + (i.1 + 1), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq] at h1; exact h1

lemma isReducedSeq_revSlice {ℓ : ℕ} {d : Fin ℓ → ℤ} (h : IsReducedSeq d)
    (k₁ len : ℕ) (hb : k₁ + len ≤ ℓ) : IsReducedSeq (revSlice d k₁ len hb) := by
  intro i hi heq
  have hi2 : i.1 < len := i.2
  have hred := h ⟨k₁ + len - 1 - (i.1 + 1), by omega⟩ (by dsimp; omega)
  apply hred
  have h1 : (⟨k₁ + len - 1 - (i.1 + 1) + 1, by omega⟩ : Fin ℓ) = ⟨k₁ + len - 1 - i.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1]; dsimp [revSlice] at heq; linarith

lemma isConsecutiveSeq_fwdSlice {ℓ : ℕ} {d : Fin ℓ → ℤ} (h : IsConsecutiveSeq d)
    (k₁ len : ℕ) (hb : k₁ + len ≤ ℓ) : IsConsecutiveSeq (fwdSlice d k₁ len hb) := by
  intro q hq a b c hab hbc ha hc
  have hab' : a.1 ≤ b.1 := hab
  have hbc' : b.1 ≤ c.1 := hbc
  exact h q hq ⟨k₁ + a.1, by omega⟩ ⟨k₁ + b.1, by omega⟩ ⟨k₁ + c.1, by omega⟩
    (by exact Nat.add_le_add_left hab' k₁) (by exact Nat.add_le_add_left hbc' k₁) ha hc

lemma isConsecutiveSeq_revSlice {ℓ : ℕ} {d : Fin ℓ → ℤ} (h : IsConsecutiveSeq d)
    (k₁ len : ℕ) (hb : k₁ + len ≤ ℓ) : IsConsecutiveSeq (revSlice d k₁ len hb) := by
  intro q hq a b c hab hbc ha hc
  have hab' : a.1 ≤ b.1 := hab
  have hbc' : b.1 ≤ c.1 := hbc
  have hc2 : c.1 < len := c.2
  exact h q hq ⟨k₁ + len - 1 - c.1, by omega⟩ ⟨k₁ + len - 1 - b.1, by omega⟩
    ⟨k₁ + len - 1 - a.1, by omega⟩
    (show k₁ + len - 1 - c.1 ≤ k₁ + len - 1 - b.1 by omega)
    (show k₁ + len - 1 - b.1 ≤ k₁ + len - 1 - a.1 by omega) hc ha

/-- Partial-sum difference `partialSum d j - partialSum d i = ∑_{i ≤ k < j} d k` for `i ≤ j`. -/
lemma partialSum_sub_eq_sum {ℓ : ℕ} (d : Fin ℓ → ℤ) {a b : Fin (ℓ + 1)} (hab : a ≤ b) :
    partialSum d b - partialSum d a =
      ∑ k ∈ Finset.univ.filter (fun k : Fin ℓ => a.1 ≤ k.1 ∧ k.1 < b.1), d k := by
  unfold partialSum
  have hsub : (Finset.univ.filter fun k : Fin ℓ => k.1 < a.1) ⊆
      (Finset.univ.filter fun k : Fin ℓ => k.1 < b.1) := by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact lt_of_lt_of_le hk hab
  have hsdiff : (Finset.univ.filter fun k : Fin ℓ => k.1 < b.1) \
      (Finset.univ.filter fun k : Fin ℓ => k.1 < a.1) =
      Finset.univ.filter (fun k : Fin ℓ => a.1 ≤ k.1 ∧ k.1 < b.1) := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff]

/-! ### 2. Pilatte Definition 7.4: Associated progression `prohibitedAP`, `𝒴`, and `Y_L` -/

/-- **Pilatte Definition 7.4 (Associated progression):** For any consecutive sequence `d ∈ (±D)^ℓ`,
the set `{n : ℤ | ∀ i : Fin ℓ, |d_i| ∣ n + partialSum d i.castSucc}` is a nonempty canonical
squarefree arithmetic progression of modulus `∏_{p ∈ dStarSet P d} p`. -/
theorem exists_prohibitedAP {J' ℓ : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : Fin ℓ → ℤ}
    (hd : ∀ i, d i ∈ signedPrimeProducts P) (hcons : IsConsecutiveSeq d) :
    ∃ Q : ℕ × ℕ, IsCanonAP Q ∧ Q.2 = ∏ p ∈ dStarSet P d, p ∧ Squarefree Q.2 ∧
      ∀ n : ℤ, apMem Q n ↔ ∀ i : Fin ℓ, ((d i).natAbs : ℤ) ∣ (n + partialSum d i.castSucc) := by
  classical
  have hS_prime : ∀ p ∈ dStarSet P d, Nat.Prime p := fun p hp =>
    ((mem_dStarSet_iff_dvd hP hd p).mp hp).1
  let res : ℕ → ℤ := fun p =>
    if h : ∃ i : Fin ℓ, p ∣ (d i).natAbs then -partialSum d (Classical.choose h).castSucc else 0
  obtain ⟨Q, hQcan, hQmod, hQsf, hQiff⟩ := exists_ap_of_prime_congruences (dStarSet P d) hS_prime res
  refine ⟨Q, hQcan, hQmod, hQsf, fun n => ?_⟩
  rw [hQiff]
  constructor
  · intro hall i
    rw [← prod_dPrime_eq_natAbs hP (hd i)]
    have hcop_prod : ∀ (s : Finset (Fin J')),
        (∀ j ∈ s, ((dPrime P (d i) j : ℕ) : ℤ) ∣ (n + partialSum d i.castSucc)) →
        ((∏ j ∈ s, dPrime P (d i) j : ℕ) : ℤ) ∣ (n + partialSum d i.castSucc) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj]
        have h1 : dPrime P (d i) j ∣ (n + partialSum d i.castSucc).natAbs :=
          Int.ofNat_dvd_left.mp (hs j (Finset.mem_insert_self j s))
        have h2 : (∏ k ∈ s, dPrime P (d i) k) ∣ (n + partialSum d i.castSucc).natAbs :=
          Int.ofNat_dvd_left.mp (ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)))
        have hcop : Nat.Coprime (dPrime P (d i) j) (∏ k ∈ s, dPrime P (d i) k) := by
          have hp1 := dPrime_prime hP (hd i) j
          rw [hp1.coprime_iff_not_dvd]
          intro hdvd
          obtain ⟨k, hks, hjk⟩ := natPrime_dvd_finset_prod hp1 hdvd
          have hp2 := dPrime_prime hP (hd i) k
          have heq := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp hjk
          exact hj (dPrime_inj_j hP (hd i) heq ▸ hks)
        exact Int.ofNat_dvd_left.mpr (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
    apply hcop_prod
    intro j _
    set p := dPrime P (d i) j
    have hp_star : p ∈ dStarSet P d := dPrime_mem_dStarSet P d i j
    have hp_prime : Nat.Prime p := dPrime_prime hP (hd i) j
    have hex : ∃ k : Fin ℓ, p ∣ (d k).natAbs := ⟨i, (prime_dvd_natAbs_unique hP (hd i) j).2.1⟩
    have hdiv_res := hall p hp_star
    simp only [res, dite_eq_left hex] at hdiv_res
    set i₀ := Classical.choose hex
    have hi₀ : p ∣ (d i₀).natAbs := Classical.choose_spec hex
    have hdiff : (p : ℤ) ∣ (partialSum d i.castSucc - partialSum d i₀.castSucc) := by
      rcases le_total i₀ i with hle | hle
      · rw [partialSum_sub_eq_sum d (show i₀.castSucc ≤ i.castSucc from hle)]
        refine Finset.dvd_sum fun k hk => ?_
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
        have hpk : p ∣ (d k).natAbs := hcons p hp_prime i₀ k i h1 (le_of_lt h2) hi₀
          (prime_dvd_natAbs_unique hP (hd i) j).2.1
        exact Int.ofNat_dvd_left.mpr hpk
      · rw [← dvd_neg, neg_sub, partialSum_sub_eq_sum d (show i.castSucc ≤ i₀.castSucc from hle)]
        refine Finset.dvd_sum fun k hk => ?_
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
        have hpk : p ∣ (d k).natAbs := hcons p hp_prime i k i₀ h1 (le_of_lt h2)
          (prime_dvd_natAbs_unique hP (hd i) j).2.1 hi₀
        exact Int.ofNat_dvd_left.mpr hpk
    have hadd := dvd_add hdiv_res hdiff
    convert hadd using 1; ring
  · intro hall p hp
    have ⟨_, i, hi⟩ := (mem_dStarSet_iff_dvd hP hd p).mp hp
    have hex : ∃ k : Fin ℓ, p ∣ (d k).natAbs := ⟨i, hi⟩
    simp only [res, dite_eq_left hex]
    set i₀ := Classical.choose hex
    have hi₀ : p ∣ (d i₀).natAbs := Classical.choose_spec hex
    have hdiv := dvd_trans (Int.ofNat_dvd.mpr hi₀) (hall i₀)
    convert hdiv using 1; ring

/-- Canonical progression associated to a sequence `d : Fin ℓ → ℤ`. -/
def prohibitedAP {J' ℓ : ℕ} (P : Fin J' → Finset ℕ) (d : Fin ℓ → ℤ) : ℕ × ℕ :=
  letI := Classical.propDecidable
  if h : ∃ Q : ℕ × ℕ, IsCanonAP Q ∧ Q.2 = ∏ p ∈ dStarSet P d, p ∧ Squarefree Q.2 ∧
      ∀ n : ℤ, apMem Q n ↔ ∀ i : Fin ℓ, ((d i).natAbs : ℤ) ∣ (n + partialSum d i.castSucc)
  then Classical.choose h else apUniv

lemma prohibitedAP_spec {J' ℓ : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : Fin ℓ → ℤ}
    (hd : ∀ i, d i ∈ signedPrimeProducts P) (hcons : IsConsecutiveSeq d) :
    IsCanonAP (prohibitedAP P d) ∧
    (prohibitedAP P d).2 = ∏ p ∈ dStarSet P d, p ∧
    Squarefree (prohibitedAP P d).2 ∧
    ∀ n : ℤ, apMem (prohibitedAP P d) n ↔
      ∀ i : Fin ℓ, ((d i).natAbs : ℤ) ∣ (n + partialSum d i.castSucc) := by
  have hex := exists_prohibitedAP hP hd hcons
  unfold prohibitedAP
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Finite set of all primitive prohibited sequences of length `ℓ` over `P` with parameter `L`. -/
def primProhibitedOfLen {J' : ℕ} (P : Fin J' → Finset ℕ) (L ℓ : ℕ) : Finset (Fin ℓ → ℤ) :=
  letI := Classical.decPred (IsPrimitiveProhibited P L (ℓ := ℓ))
  (Fintype.piFinset (fun _ : Fin ℓ => signedPrimeProducts P)).filter (IsPrimitiveProhibited P L)

lemma mem_primProhibitedOfLen_iff {J' : ℕ} (P : Fin J' → Finset ℕ) (L ℓ : ℕ) (d : Fin ℓ → ℤ) :
    d ∈ primProhibitedOfLen P L ℓ ↔
      (∀ i, d i ∈ signedPrimeProducts P) ∧ IsPrimitiveProhibited P L d := by
  unfold primProhibitedOfLen
  simp only [Finset.mem_filter, Fintype.mem_piFinset]

/-- **Pilatte Definition 7.4 (`𝒴`):** Finite set of all prohibited progressions associated with
primitive prohibited sequences of length `2 < ℓ ≤ L`. -/
def prohibitedProgs {J' : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 2 L).biUnion fun ℓ => (primProhibitedOfLen P L ℓ).image (prohibitedAP P)

/-- **Pilatte Definition 7.4 (`Y_L`):** `Y_L = ℤ \ ⋃_{Q ∈ 𝒴} Q`. -/
def typicalSetYL {J' : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ) : Set ℤ :=
  {n : ℤ | ∀ Q ∈ prohibitedProgs P L, ¬ apMem Q n}

instance decidableMemTypicalSetYL {J' : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ) :
    DecidablePred (· ∈ typicalSetYL P L) := fun n =>
  inferInstanceAs (Decidable (∀ Q ∈ prohibitedProgs P L, ¬ apMem Q n))

lemma mem_prohibitedProgs_iff {J' : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ) (Q : ℕ × ℕ) :
    Q ∈ prohibitedProgs P L ↔
      ∃ ℓ ∈ Finset.Ioc 2 L, ∃ d ∈ primProhibitedOfLen P L ℓ, prohibitedAP P d = Q := by
  simp [prohibitedProgs]

/-- Concrete non-vacuity witness for `IsProhibited` and `prohibitedAP`:
over `P = {3, 5, 7}`, `d = (5, 7, 3)` is a prohibited sequence (`5 ∣ 7 + 3`, `5 ∤ 3`) whose
associated progression `prohibitedAP P d` has squarefree modulus `105 = 3 * 5 * 7`. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3, 5, 7}
    let d : Fin 3 → ℤ := ![5, 7, 3]
    IsProhibited P 3 d ∧ (prohibitedAP P d).2 = 105 := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3, 5, 7} : Finset ℕ)) 2 8 1 := by
    refine ⟨fun _ p hp => ?_, fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
      fun _ => by simp; norm_num⟩
    simp at hp; rcases hp with rfl | rfl | rfl
    · exact ⟨by decide, by norm_num, by norm_num⟩
    · exact ⟨by decide, by norm_num, by norm_num⟩
    · exact ⟨by decide, by norm_num, by norm_num⟩
  have hmem : ∀ i : Fin 3, (![(5 : ℤ), 7, 3] i) ∈ signedPrimeProducts (J' := 1) (fun _ => {3, 5, 7}) := by
    intro i; fin_cases i
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 5, fun _ => by simp, by simp⟩
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 7, fun _ => by simp, by simp⟩
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 3, fun _ => by simp, by simp⟩
  have hcons : IsConsecutiveSeq (![(5 : ℤ), 7, 3]) := by
    intro q hq a b c hab hbc ha hc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp ha
      have h2 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp hc
      omega
  have hproh : IsProhibited (J' := 1) (fun _ => {3, 5, 7}) 3 ![5, 7, 3] := by
    refine ⟨hmem, fun i hi => by fin_cases i <;> simp at hi ⊢, by decide, le_rfl, hcons,
      5, by decide, 1, by decide, by decide, fun _ => dvd_refl 5, fun _ => by norm_num, ?_⟩
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => 1 ≤ i.1), (![(5 : ℤ), 7, 3] i) = 10 := by decide
    rw [hsum]; decide
  refine ⟨hproh, ?_⟩
  rw [(prohibitedAP_spec hP hmem hcons).2.1]
  have hstar : dStarSet (J' := 1) (fun _ => {3, 5, 7}) ![5, 7, 3] = {5, 7, 3} := by
    ext p; rw [mem_dStarSet_iff_dvd hP hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, i, hi⟩; fin_cases i <;> dsimp at hi
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hi)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hi))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hi))
    · rintro (rfl | rfl | rfl)
      · exact ⟨by decide, 0, by decide⟩
      · exact ⟨by decide, 1, by decide⟩
      · exact ⟨by decide, 2, by decide⟩
  rw [hstar]; decide

end

end BallotBessel.PilatteWalks
