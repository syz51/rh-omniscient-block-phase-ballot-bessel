/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Arithmetic Progressions (`CanonAP`)

Canonical representation of nonempty arithmetic progressions in `ℤ` as pairs `(r, q) : ℕ × ℕ`
with `0 < q ∧ r < q`, representing `{n : ℤ | n % q = r}`.

Provides:
- `IsCanonAP`, `apMem`, `apMod`, `apUniv`, `apShift` (`P - b`),
- `apInter` (exact CRT intersection returning `Option (ℕ × ℕ)`),
- `apInter_spec`, `apInter_squarefree`, `ap_ext`, `ap_subset_iff`,
- `ap_card_Icc_le` (exact interval counting `|(Icc a b) ∩ P| ≤ |Icc a b| / q + 1`),
- `ap_of_prime_congruences` (CRT construction of a canonical squarefree AP from a residue choice
  modulo each prime in a `Finset ℕ` of primes).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

/-! ### 1. Basic definitions and extensionality -/

/-- A pair `(r, q) : ℕ × ℕ` is a canonical arithmetic progression when `0 < q` and `r < q`. -/
def IsCanonAP (P : ℕ × ℕ) : Prop := 0 < P.2 ∧ P.1 < P.2

/-- Membership predicate `n ∈ P` for `P = (r, q)`: `n % q = r` (Euclidean remainder). -/
def apMem (P : ℕ × ℕ) (n : ℤ) : Prop := n % (P.2 : ℤ) = (P.1 : ℤ)

instance (P : ℕ × ℕ) (n : ℤ) : Decidable (apMem P n) :=
  inferInstanceAs (Decidable (n % (P.2 : ℤ) = (P.1 : ℤ)))

/-- Modulus `q` of a canonical arithmetic progression `P = (r, q)`. -/
def apMod (P : ℕ × ℕ) : ℕ := P.2

/-- The trivial progression `ℤ = (0, 1)`. -/
def apUniv : ℕ × ℕ := (0, 1)

lemma isCanonAP_apUniv : IsCanonAP apUniv := ⟨by decide, by decide⟩

lemma apMem_apUniv (n : ℤ) : apMem apUniv n := by
  simp [apMem, apUniv]

lemma apMem_iff_dvd {P : ℕ × ℕ} (hP : IsCanonAP P) (n : ℤ) :
    apMem P n ↔ ((P.2 : ℕ) : ℤ) ∣ (n - (P.1 : ℤ)) := by
  unfold apMem
  have hq : (0 : ℤ) < (P.2 : ℤ) := by exact_mod_cast hP.1
  have hr_nn : (0 : ℤ) ≤ (P.1 : ℤ) := Nat.cast_nonneg _
  have hr_lt : (P.1 : ℤ) < (P.2 : ℤ) := by exact_mod_cast hP.2
  constructor
  · intro h
    refine ⟨n / (P.2 : ℤ), ?_⟩
    have hdiv := Int.mul_ediv_add_emod n (P.2 : ℤ)
    linarith
  · rintro ⟨k, hk⟩
    have hn : n = (P.1 : ℤ) + (P.2 : ℤ) * k := by linarith
    rw [hn, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr_nn hr_lt]

lemma apMem_self {P : ℕ × ℕ} (hP : IsCanonAP P) : apMem P (P.1 : ℤ) := by
  rw [apMem_iff_dvd hP]; simp

/-- Shift a progression by `-b`: `apMem (apShift P b) n ↔ apMem P (n + b)`. -/
def apShift (P : ℕ × ℕ) (b : ℤ) : ℕ × ℕ :=
  ((((P.1 : ℤ) - b) % (P.2 : ℤ)).toNat, P.2)

lemma isCanonAP_apShift {P : ℕ × ℕ} (hP : IsCanonAP P) (b : ℤ) : IsCanonAP (apShift P b) := by
  refine ⟨hP.1, ?_⟩
  have hq : (0 : ℤ) < (P.2 : ℤ) := by exact_mod_cast hP.1
  have hnn : 0 ≤ ((P.1 : ℤ) - b) % (P.2 : ℤ) := Int.emod_nonneg _ hq.ne'
  have hlt : ((P.1 : ℤ) - b) % (P.2 : ℤ) < (P.2 : ℤ) := Int.emod_lt_of_pos _ hq
  dsimp only [apShift]
  omega

lemma apMem_apShift_iff {P : ℕ × ℕ} (hP : IsCanonAP P) (b n : ℤ) :
    apMem (apShift P b) n ↔ apMem P (n + b) := by
  have hS := isCanonAP_apShift hP b
  rw [apMem_iff_dvd hS, apMem_iff_dvd hP]
  have hq : (0 : ℤ) < (P.2 : ℤ) := by exact_mod_cast hP.1
  have hnn : 0 ≤ ((P.1 : ℤ) - b) % (P.2 : ℤ) := Int.emod_nonneg _ hq.ne'
  have hcast : (((((P.1 : ℤ) - b) % (P.2 : ℤ)).toNat : ℕ) : ℤ) = ((P.1 : ℤ) - b) % (P.2 : ℤ) :=
    Int.toNat_of_nonneg hnn
  dsimp only [apShift]
  rw [hcast]
  have hmod : (P.2 : ℤ) ∣ (((P.1 : ℤ) - b) - ((P.1 : ℤ) - b) % (P.2 : ℤ)) :=
    ⟨((P.1 : ℤ) - b) / (P.2 : ℤ), by have := Int.mul_ediv_add_emod ((P.1 : ℤ) - b) (P.2 : ℤ); linarith⟩
  constructor
  · intro h
    have hsub := dvd_sub h hmod
    convert hsub using 1; ring
  · intro h
    have hadd := dvd_add h hmod
    convert hadd using 1; ring

/-- Containment criterion for canonical progressions: `P₁ ⊆ P₂ ↔ q₂ ∣ q₁ ∧ r₁ % q₂ = r₂`. -/
lemma ap_subset_iff {P₁ P₂ : ℕ × ℕ} (h1 : IsCanonAP P₁) (h2 : IsCanonAP P₂) :
    (∀ n : ℤ, apMem P₁ n → apMem P₂ n) ↔ P₂.2 ∣ P₁.2 ∧ P₁.1 % P₂.2 = P₂.1 := by
  constructor
  · intro hsub
    have hr1 : apMem P₂ (P₁.1 : ℤ) := hsub (P₁.1 : ℤ) (apMem_self h1)
    have hr1q : apMem P₂ ((P₁.1 : ℤ) + (P₁.2 : ℤ)) := hsub _ (by
      rw [apMem_iff_dvd h1]; simp)
    rw [apMem_iff_dvd h2] at hr1 hr1q
    have hq_dvdZ : (P₂.2 : ℤ) ∣ (P₁.2 : ℤ) := by
      have := dvd_sub hr1q hr1; convert this using 1; ring
    refine ⟨Int.ofNat_dvd.mp hq_dvdZ, ?_⟩
    have hm : ((P₁.1 % P₂.2 : ℕ) : ℤ) = (P₂.1 : ℤ) := by
      have h := hsub (P₁.1 : ℤ) (apMem_self h1)
      unfold apMem at h; exact_mod_cast h
    exact Nat.cast_injective hm
  · rintro ⟨hq, hr⟩ n hn
    rw [apMem_iff_dvd h1] at hn
    rw [apMem_iff_dvd h2]
    have hqZ : (P₂.2 : ℤ) ∣ (P₁.2 : ℤ) := Int.ofNat_dvd.mpr hq
    have h1n : (P₂.2 : ℤ) ∣ (n - (P₁.1 : ℤ)) := dvd_trans hqZ hn
    have hrem : (P₂.2 : ℤ) ∣ ((P₁.1 : ℤ) - (P₂.1 : ℤ)) := by
      refine ⟨(P₁.1 / P₂.2 : ℕ), ?_⟩
      have hdiv := Nat.div_add_mod P₁.1 P₂.2
      rw [hr] at hdiv
      have : ((P₂.2 * (P₁.1 / P₂.2) + P₂.1 : ℕ) : ℤ) = (P₁.1 : ℤ) := by exact_mod_cast hdiv
      rw [Nat.cast_add, Nat.cast_mul] at this; linarith
    have := dvd_add h1n hrem
    convert this using 1; ring

/-- Extensionality: two canonical arithmetic progressions with the same members are equal. -/
lemma ap_ext {P₁ P₂ : ℕ × ℕ} (h1 : IsCanonAP P₁) (h2 : IsCanonAP P₂)
    (heq : ∀ n : ℤ, apMem P₁ n ↔ apMem P₂ n) : P₁ = P₂ := by
  obtain ⟨h21, hr12⟩ := (ap_subset_iff h1 h2).mp fun n hn => (heq n).mp hn
  obtain ⟨h12, _⟩ := (ap_subset_iff h2 h1).mp fun n hn => (heq n).mpr hn
  have hq : P₁.2 = P₂.2 := Nat.dvd_antisymm h12 h21
  have hr : P₁.1 = P₂.1 := by
    rw [← hq] at hr12
    rwa [Nat.mod_eq_of_lt h1.2] at hr12
  exact Prod.ext hr hq

/-! ### 2. Exact CRT intersection `apInter` and squarefree preservation -/

/-- Exact CRT intersection of two canonical arithmetic progressions `P₁, P₂`.
Returns `none` if disjoint, or `some Q` with `IsCanonAP Q` and `Q.2 = Nat.lcm P₁.2 P₂.2`. -/
def apInter (P₁ P₂ : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let g : ℕ := Nat.gcd P₁.2 P₂.2
  if (g : ℤ) ∣ ((P₁.1 : ℤ) - (P₂.1 : ℤ)) then
    let q : ℕ := Nat.lcm P₁.2 P₂.2
    let k : ℤ := ((P₁.1 : ℤ) - (P₂.1 : ℤ)) / (g : ℤ)
    let n : ℤ := (P₁.1 : ℤ) - k * (P₁.2 : ℤ) * Nat.gcdA P₁.2 P₂.2
    some ((n % (q : ℤ)).toNat, q)
  else none

lemma apInter_eq_none_iff {P₁ P₂ : ℕ × ℕ} (h1 : IsCanonAP P₁) (h2 : IsCanonAP P₂) :
    apInter P₁ P₂ = none ↔ ∀ n : ℤ, ¬ (apMem P₁ n ∧ apMem P₂ n) := by
  unfold apInter
  dsimp only
  split_ifs with hdiv
  · simp only [false_iff, not_forall, not_not]
    set g := Nat.gcd P₁.2 P₂.2
    set k := ((P₁.1 : ℤ) - (P₂.1 : ℤ)) / (g : ℤ)
    have hg_bez : (g : ℤ) = (P₁.2 : ℤ) * Nat.gcdA P₁.2 P₂.2 + (P₂.2 : ℤ) * Nat.gcdB P₁.2 P₂.2 :=
      Nat.gcd_eq_gcd_ab P₁.2 P₂.2
    have hkg : k * (g : ℤ) = (P₁.1 : ℤ) - (P₂.1 : ℤ) := Int.ediv_mul_cancel hdiv
    refine ⟨(P₁.1 : ℤ) - k * (P₁.2 : ℤ) * Nat.gcdA P₁.2 P₂.2, ?_, ?_⟩
    · rw [apMem_iff_dvd h1]
      exact ⟨-(k * Nat.gcdA P₁.2 P₂.2), by ring⟩
    · rw [apMem_iff_dvd h2]
      refine ⟨k * Nat.gcdB P₁.2 P₂.2, ?_⟩
      have hsub : (P₁.1 : ℤ) - k * (P₁.2 : ℤ) * Nat.gcdA P₁.2 P₂.2 - (P₂.1 : ℤ) =
          ((P₁.1 : ℤ) - (P₂.1 : ℤ)) - k * ((P₁.2 : ℤ) * Nat.gcdA P₁.2 P₂.2) := by ring
      rw [hsub, ← hkg, hg_bez]; ring
  · simp only [true_iff]
    intro n ⟨hn1, hn2⟩
    rw [apMem_iff_dvd h1] at hn1
    rw [apMem_iff_dvd h2] at hn2
    apply hdiv
    have hg1 : ((Nat.gcd P₁.2 P₂.2 : ℕ) : ℤ) ∣ (P₁.2 : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hg2 : ((Nat.gcd P₁.2 P₂.2 : ℕ) : ℤ) ∣ (P₂.2 : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hd1 := dvd_trans hg1 hn1
    have hd2 := dvd_trans hg2 hn2
    have hsub := dvd_sub hd2 hd1
    convert hsub using 1; ring

lemma apInter_eq_some_spec {P₁ P₂ Q : ℕ × ℕ} (h1 : IsCanonAP P₁) (h2 : IsCanonAP P₂)
    (hQ : apInter P₁ P₂ = some Q) :
    IsCanonAP Q ∧ Q.2 = Nat.lcm P₁.2 P₂.2 ∧ ∀ n : ℤ, apMem Q n ↔ apMem P₁ n ∧ apMem P₂ n := by
  unfold apInter at hQ
  dsimp only at hQ
  split_ifs at hQ with hdiv
  · injection hQ with hQ_eq
    subst hQ_eq
    set g := Nat.gcd P₁.2 P₂.2
    set q := Nat.lcm P₁.2 P₂.2
    set k := ((P₁.1 : ℤ) - (P₂.1 : ℤ)) / (g : ℤ)
    set n₀ := (P₁.1 : ℤ) - k * (P₁.2 : ℤ) * Nat.gcdA P₁.2 P₂.2
    have hq_pos : 0 < q := Nat.lcm_pos h1.1 h2.1
    have hq_posZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
    have hnn : 0 ≤ n₀ % (q : ℤ) := Int.emod_nonneg _ hq_posZ.ne'
    have hlt : n₀ % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hq_posZ
    have hcan : IsCanonAP ((n₀ % (q : ℤ)).toNat, q) := ⟨hq_pos, by omega⟩
    have hcast : (((n₀ % (q : ℤ)).toNat : ℕ) : ℤ) = n₀ % (q : ℤ) := Int.toNat_of_nonneg hnn
    have hn0_1 : apMem P₁ n₀ := by
      rw [apMem_iff_dvd h1]; exact ⟨-(k * Nat.gcdA P₁.2 P₂.2), by simp [n₀]; ring⟩
    have hn0_2 : apMem P₂ n₀ := by
      rw [apMem_iff_dvd h2]
      have hg_bez : (g : ℤ) = (P₁.2 : ℤ) * Nat.gcdA P₁.2 P₂.2 + (P₂.2 : ℤ) * Nat.gcdB P₁.2 P₂.2 :=
        Nat.gcd_eq_gcd_ab P₁.2 P₂.2
      have hkg : k * (g : ℤ) = (P₁.1 : ℤ) - (P₂.1 : ℤ) := Int.ediv_mul_cancel hdiv
      refine ⟨k * Nat.gcdB P₁.2 P₂.2, ?_⟩
      have hsub : n₀ - (P₂.1 : ℤ) =
          ((P₁.1 : ℤ) - (P₂.1 : ℤ)) - k * ((P₁.2 : ℤ) * Nat.gcdA P₁.2 P₂.2) := by
        simp [n₀]; ring
      rw [hsub, ← hkg, hg_bez]; ring
    have hmod_n0 : (q : ℤ) ∣ (n₀ - n₀ % (q : ℤ)) :=
      ⟨n₀ / (q : ℤ), by have := Int.mul_ediv_add_emod n₀ (q : ℤ); linarith⟩
    refine ⟨hcan, rfl, fun n => ?_⟩
    rw [apMem_iff_dvd hcan, apMem_iff_dvd h1, apMem_iff_dvd h2]
    dsimp only; rw [hcast]
    have hiff_n0 : (q : ℤ) ∣ (n - n₀ % (q : ℤ)) ↔ (q : ℤ) ∣ (n - n₀) := by
      constructor
      · intro h; convert dvd_sub h hmod_n0 using 1; ring
      · intro h; convert dvd_add h hmod_n0 using 1; ring
    rw [hiff_n0]
    rw [apMem_iff_dvd h1] at hn0_1
    rw [apMem_iff_dvd h2] at hn0_2
    have hlcm_iff : (q : ℤ) ∣ (n - n₀) ↔ (P₁.2 : ℤ) ∣ (n - n₀) ∧ (P₂.2 : ℤ) ∣ (n - n₀) := by
      constructor
      · intro h
        exact ⟨dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left _ _)) h,
               dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right _ _)) h⟩
      · rintro ⟨hd1, hd2⟩
        have hnat1 : P₁.2 ∣ (n - n₀).natAbs := Int.ofNat_dvd_left.mp hd1
        have hnat2 : P₂.2 ∣ (n - n₀).natAbs := Int.ofNat_dvd_left.mp hd2
        exact Int.ofNat_dvd_left.mpr (Nat.lcm_dvd hnat1 hnat2)
    rw [hlcm_iff]
    constructor
    · rintro ⟨hd1, hd2⟩
      exact ⟨by convert dvd_add hd1 hn0_1 using 1; ring,
             by convert dvd_add hd2 hn0_2 using 1; ring⟩
    · rintro ⟨hd1, hd2⟩
      exact ⟨by convert dvd_sub hd1 hn0_1 using 1; ring,
             by convert dvd_sub hd2 hn0_2 using 1; ring⟩

lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree] at ha hb ⊢
  intro p hp hpp
  have h1 : p * p ∣ a * b := dvd_trans hpp (by
    have hmul := Nat.gcd_mul_lcm a b
    exact ⟨Nat.gcd a b, by linarith⟩)
  -- Since `p` is prime, if `p^2 ∣ lcm a b` then `p^2 ∣ a` or `p^2 ∣ b`
  have hfa : ¬ (p * p ∣ a) := ha p hp
  have hfb : ¬ (p * p ∣ b) := hb p hp
  -- Actually `lcm` divides `a * b / gcd a b`; use factorization `v_p(lcm a b) = max (v_p a) (v_p b)`
  have ha0 : a ≠ 0 := fun h => ha p hp (h ▸ dvd_zero _)
  have hb0 : b ≠ 0 := fun h => hb p hp (h ▸ dvd_zero _)
  have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  have hge2 : 2 ≤ (Nat.lcm a b).factorization p := by
    have : p ^ 2 ∣ Nat.lcm a b := by simpa [sq] using hpp
    exact (hp.pow_dvd_iff_le_factorization hlcm0).mp this
  rw [Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply] at hge2
  rcases le_max_iff.mp hge2 with hpa | hpb
  · exact hfa (by simpa [sq] using (hp.pow_dvd_iff_le_factorization ha0).mpr hpa)
  · exact hfb (by simpa [sq] using (hp.pow_dvd_iff_le_factorization hb0).mpr hpb)

lemma apInter_squarefree {P₁ P₂ Q : ℕ × ℕ} (h1 : IsCanonAP P₁) (h2 : IsCanonAP P₂)
    (hs1 : Squarefree P₁.2) (hs2 : Squarefree P₂.2) (hQ : apInter P₁ P₂ = some Q) :
    Squarefree Q.2 := by
  rw [(apInter_eq_some_spec h1 h2 hQ).2.1]
  exact squarefree_lcm hs1 hs2

/-! ### 3. Counting progression elements in an arbitrary discrete interval `Icc a b` -/

/-- Exact interval counting: for any canonical progression `P = (r, q)` and any `a b : ℤ`,
`|{n ∈ Icc a b : n ∈ P}| ≤ |Icc a b| / q + 1`. -/
theorem ap_card_Icc_le {P : ℕ × ℕ} (hP : IsCanonAP P) (a b : ℤ) :
    ((Finset.Icc a b).filter (fun n => apMem P n)).card ≤ (Finset.Icc a b).card / P.2 + 1 := by
  set S := (Finset.Icc a b).filter (fun n => apMem P n)
  by_cases hne : S.Nonempty
  · set m₀ := S.min' hne
    have hm₀ : m₀ ∈ S := Finset.min'_mem S hne
    have hm₀_I : m₀ ∈ Finset.Icc a b := (Finset.mem_filter.mp hm₀).1
    have hm₀_ap : apMem P m₀ := (Finset.mem_filter.mp hm₀).2
    let f : ℤ → ℕ := fun n => ((n - m₀).toNat) / P.2
    have hf_eq : ∀ n ∈ S, n = m₀ + (f n : ℤ) * (P.2 : ℤ) := by
      intro n hn
      have hge : m₀ ≤ n := Finset.min'_le S n hn
      have h1 := (apMem_iff_dvd hP m₀).mp hm₀_ap
      have h2 := (apMem_iff_dvd hP n).mp (Finset.mem_filter.mp hn).2
      have hsub : (P.2 : ℤ) ∣ (n - m₀) := by convert dvd_sub h2 h1 using 1; ring
      have hnat : P.2 ∣ (n - m₀).toNat := by
        have hcast : (((n - m₀).toNat : ℕ) : ℤ) = n - m₀ := Int.toNat_of_nonneg (by omega)
        rw [← hcast] at hsub; exact Int.ofNat_dvd.mp hsub
      have hmul : f n * P.2 = (n - m₀).toNat := Nat.div_mul_cancel hnat
      have hcast : ((f n * P.2 : ℕ) : ℤ) = n - m₀ := by
        rw [hmul]; exact Int.toNat_of_nonneg (by omega)
      push_cast at hcast; linarith
    have hf_inj : Set.InjOn f S := fun n₁ hn₁ n₂ hn₂ heq => by
      rw [hf_eq n₁ hn₁, hf_eq n₂ hn₂, heq]
    have hf_range : S.image f ⊆ Finset.range ((Finset.Icc a b).card / P.2 + 1) := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.div_le_div_right
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hmI := Finset.mem_Icc.mp hm₀_I
      rw [Int.card_Icc]
      omega
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.range ((Finset.Icc a b).card / P.2 + 1)).card := Finset.card_le_card hf_range
      _ = (Finset.Icc a b).card / P.2 + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Real-valued interval counting bound: `|(Icc a b) ∩ P| ≤ |Icc a b| / q + 1`. -/
lemma ap_card_Icc_le_real {P : ℕ × ℕ} (hP : IsCanonAP P) (a b : ℤ) :
    (((Finset.Icc a b).filter (fun n => apMem P n)).card : ℝ) ≤
      ((Finset.Icc a b).card : ℝ) / (P.2 : ℝ) + 1 := by
  have hnat := ap_card_Icc_le hP a b
  have hcast : (((Finset.Icc a b).filter (fun n => apMem P n)).card : ℝ) ≤
      (((Finset.Icc a b).card / P.2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
  have hdiv : (((Finset.Icc a b).card / P.2 : ℕ) : ℝ) ≤ ((Finset.Icc a b).card : ℝ) / (P.2 : ℝ) :=
    Nat.cast_div_le
  linarith

/-! ### 4. CRT construction of a squarefree AP from prime congruences -/

/-- Given a finite set `S` of primes and a residue `res : ℕ → ℤ` for each `p ∈ S`, there exists
a unique canonical arithmetic progression `Q` with `Q.2 = ∏ p ∈ S, p` and
`apMem Q n ↔ ∀ p ∈ S, (p : ℤ) ∣ (n - res p)`. -/
theorem exists_ap_of_prime_congruences (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (res : ℕ → ℤ) :
    ∃ Q : ℕ × ℕ, IsCanonAP Q ∧ Q.2 = ∏ p ∈ S, p ∧ Squarefree Q.2 ∧
      ∀ n : ℤ, apMem Q n ↔ ∀ p ∈ S, (p : ℤ) ∣ (n - res p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨apUniv, isCanonAP_apUniv, by simp [apUniv], by simp [apUniv],
      fun n => by simp [apMem_apUniv]⟩
  | insert p S hp_not ih =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS_prime : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨Q₀, hQ₀, hQ₀_mod, hQ₀_sf, hQ₀_iff⟩ := ih hS_prime
    let P_p : ℕ × ℕ := ((res p % (p : ℤ)).toNat, p)
    have hPp : IsCanonAP P_p := by
      refine ⟨hp_prime.pos, ?_⟩
      have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_prime.pos
      have hnn := Int.emod_nonneg (res p) hpZ.ne'
      have hlt := Int.emod_lt_of_pos (res p) hpZ
      dsimp only [P_p]; omega
    have hPp_iff : ∀ n : ℤ, apMem P_p n ↔ (p : ℤ) ∣ (n - res p) := by
      intro n
      rw [apMem_iff_dvd hPp]
      have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_prime.pos
      have hnn := Int.emod_nonneg (res p) hpZ.ne'
      have hcast : (((res p % (p : ℤ)).toNat : ℕ) : ℤ) = res p % (p : ℤ) := Int.toNat_of_nonneg hnn
      dsimp only [P_p]; rw [hcast]
      have hrem : (p : ℤ) ∣ (res p - res p % (p : ℤ)) :=
        ⟨res p / (p : ℤ), by have := Int.mul_ediv_add_emod (res p) (p : ℤ); linarith⟩
      constructor
      · intro h; convert dvd_sub h hrem using 1; ring
      · intro h; convert dvd_add h hrem using 1; ring
    have hcop : Nat.Coprime p Q₀.2 := by
      rw [hp_prime.coprime_iff_not_dvd, hQ₀_mod]
      intro hdvd
      have hmem : ∃ q ∈ S, p ∣ q := by
        clear hp_not hS hS_prime hQ₀ hQ₀_mod hQ₀_sf hQ₀_iff ih hPp hPp_iff
        induction S using Finset.induction_on with
        | empty => simp at hdvd; exact False.elim (hp_prime.ne_one hdvd)
        | insert a t ha iht =>
          rw [Finset.prod_insert ha] at hdvd
          rcases hp_prime.dvd_mul.mp hdvd with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a t, h1⟩
          · obtain ⟨q, hqt, hqp⟩ := iht h2
            exact ⟨q, Finset.mem_insert_of_mem hqt, hqp⟩
      obtain ⟨q, hqS, hpq⟩ := hmem
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime (hS_prime q hqS)).mp hpq
      exact hp_not (hpeq ▸ hqS)
    -- Since `gcd p Q₀.2 = 1`, `apInter P_p Q₀` is `some Q`
    have hne_none : apInter P_p Q₀ ≠ none := by
      unfold apInter
      have hg : Nat.gcd P_p.2 Q₀.2 = 1 := hcop
      simp [hg]
    obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp hne_none
    obtain ⟨hQ_can, hQ_lcm, hQ_mem⟩ := apInter_eq_some_spec hPp hQ₀ hQ
    refine ⟨Q, hQ_can, ?_, ?_, fun n => ?_⟩
    · rw [hQ_lcm, Finset.prod_insert hp_not, ← hQ₀_mod]
      exact hcop.lcm_eq_mul
    · exact apInter_squarefree hPp hQ₀ hp_prime.squarefree hQ₀_sf hQ
    · rw [hQ_mem, hPp_iff, hQ₀_iff]
      simp [Finset.mem_insert]

/-- Concrete non-vacuity witness for `apInter` and `ap_card_Icc_le`:
intersection of `n ≡ 1 (mod 3)` and `n ≡ 2 (mod 5)` is `n ≡ 7 (mod 15)`, with count bound on `[1, 30]`. -/
example :
    apInter (1, 3) (2, 5) = some (7, 15) ∧
    ((Finset.Icc (1 : ℤ) 30).filter (fun n => apMem (7, 15) n)).card ≤
      (Finset.Icc (1 : ℤ) 30).card / 15 + 1 := by
  refine ⟨?_, ap_card_Icc_le ⟨by decide, by decide⟩ 1 30⟩
  have h1 : IsCanonAP (1, 3) := ⟨by decide, by decide⟩
  have h2 : IsCanonAP (2, 5) := ⟨by decide, by decide⟩
  have hne : apInter (1, 3) (2, 5) ≠ none := by
    rw [ne_eq, apInter_eq_none_iff h1 h2]
    push Not; exact ⟨7, by decide, by decide⟩
  obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hQcan, _, hQmem⟩ := apInter_eq_some_spec h1 h2 hQ
  have hQeq : Q = (7, 15) := by
    apply ap_ext hQcan ⟨by decide, by decide⟩
    intro n; rw [hQmem, apMem_iff_dvd h1, apMem_iff_dvd h2, apMem_iff_dvd ⟨by decide, by decide⟩]
    dsimp only; omega
  rw [hQ, hQeq]

end BallotBessel.PilatteWalks
