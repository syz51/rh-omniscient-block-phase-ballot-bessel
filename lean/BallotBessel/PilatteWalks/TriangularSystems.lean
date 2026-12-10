/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.PrimeColoringAndBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §11: Triangular Systems of Divisibility Constraints (Definitions 11.2–11.5, Lemma 11.6)

This file formalizes Pilatte's framework for triangular systems of polynomial divisibility
constraints on tuples `d ∈ (±D)^R`:
- `intervalUnion`, `IsUnionOfIntervals` (union of at most `m` discrete intervals in `Fin R`),
- `ConstraintHolds` (Pilatte Definition 11.2),
- `PrimeAbsent` (Pilatte Definition 11.3),
- `PrimeInvolved` (Pilatte Definition 11.4),
- `SatisfiesTriangularSystem` (Pilatte Definition 11.5),
- `pilatte_lemma_11_6` & `pilatte_lemma_11_6_sqrt` (**Pilatte Lemma 11.6**).
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-! ### 1. Pilatte §11 Definitions 11.2–11.5 -/

/-- Subset `I ⊆ Fin R` given by a list of `m` half-open discrete intervals `[a_k, b_k)`. -/
def intervalUnion {R m : ℕ} (ab : Fin m → Fin (R + 1) × Fin (R + 1)) : Finset (Fin R) :=
  Finset.univ.filter fun i : Fin R => ∃ k : Fin m, (ab k).1.1 ≤ i.1 ∧ i.1 < (ab k).2.1

/-- `IsUnionOfIntervals m I`: `I ⊆ Fin R` is a union of at most `m` discrete intervals
(`m = 10` in Pilatte Definition 11.2). -/
def IsUnionOfIntervals {R : ℕ} (m : ℕ) (I : Finset (Fin R)) : Prop :=
  ∃ ab : Fin m → Fin (R + 1) × Fin (R + 1), I = intervalUnion ab

lemma isUnionOfIntervals_mono {R m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {I : Finset (Fin R)}
    (h : IsUnionOfIntervals m₁ I) : IsUnionOfIntervals m₂ I := by
  obtain ⟨ab, rfl⟩ := h
  refine ⟨fun k : Fin m₂ => if hk : k.1 < m₁ then ab ⟨k.1, hk⟩ else (0, 0), ?_⟩
  ext i; simp only [intervalUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨⟨k.1, lt_of_lt_of_le k.2 hle⟩, ?_⟩
    rw [dite_eq_left k.2]; exact ⟨h1, h2⟩
  · rintro ⟨k, h1, h2⟩
    by_cases hk : k.1 < m₁
    · rw [dite_eq_left hk] at h1 h2; exact ⟨⟨k.1, hk⟩, h1, h2⟩
    · rw [dite_eq_right hk] at h2; simp at h2

lemma isUnionOfIntervals_one_interval {R : ℕ} (a b : ℕ) (hb : b ≤ R) :
    IsUnionOfIntervals 1 (Finset.univ.filter fun i : Fin R => a ≤ i.1 ∧ i.1 < b) := by
  refine ⟨fun _ => (⟨min a R, by omega⟩, ⟨b, by omega⟩), ?_⟩
  ext i; simp only [intervalUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨0, by omega, by omega⟩
  · rintro ⟨_, h1, h2⟩; omega

/-- **Pilatte Definition 11.2 (Constraint):** `d_{i₀, j₀} ∣ (∑_{i ∈ I} d_i) + κ`. -/
def ConstraintHolds {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ)
    (I : Finset (Fin R)) (i₀ : Fin R) (j₀ : Fin J') (κ : ℤ) : Prop :=
  ((dPrime P (d i₀) j₀ : ℕ) : ℤ) ∣ ((∑ i ∈ I, d i) + κ)

/-- **Pilatte Definition 11.3 (Absent prime):** `p ≠ d_{i₀, j₀}` and `∀ i ∈ I, ¬ (p ∣ |d_i|)`. -/
def PrimeAbsent {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ)
    (I : Finset (Fin R)) (i₀ : Fin R) (j₀ : Fin J') (p : ℕ) : Prop :=
  p ≠ dPrime P (d i₀) j₀ ∧ ∀ i ∈ I, ¬ (p ∣ (d i).natAbs)

/-- **Pilatte Definition 11.4 (Involved prime):** `¬ (d_{i₀, j₀} ∣ ∑_{i ∈ I, p ∣ |d_i|} d_i)`. -/
def PrimeInvolved {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ)
    (I : Finset (Fin R)) (i₀ : Fin R) (j₀ : Fin J') (p : ℕ) : Prop :=
  ¬ (((dPrime P (d i₀) j₀ : ℕ) : ℤ) ∣ ∑ i ∈ I.filter (fun i => p ∣ (d i).natAbs), d i)

lemma not_absent_of_involved {J' R : ℕ} {P : Fin J' → Finset ℕ} {d : Fin R → ℤ}
    {I : Finset (Fin R)} {i₀ : Fin R} {j₀ : Fin J'} {p : ℕ}
    (hinv : PrimeInvolved P d I i₀ j₀ p) : ¬ PrimeAbsent P d I i₀ j₀ p := by
  intro habs
  apply hinv
  have hemp : I.filter (fun i => p ∣ (d i).natAbs) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i hi => habs.2 i hi
  rw [hemp, Finset.sum_empty]; exact dvd_zero _

lemma ne_mod_of_involved {J' R : ℕ} {P : Fin J' → Finset ℕ} {d : Fin R → ℤ}
    {I : Finset (Fin R)} {i₀ : Fin R} {j₀ : Fin J'} {p : ℕ}
    (hinv : PrimeInvolved P d I i₀ j₀ p) : p ≠ dPrime P (d i₀) j₀ := by
  intro heq
  apply hinv
  rw [← heq]
  exact Finset.dvd_sum fun i hi => Int.ofNat_dvd_left.mpr (Finset.mem_filter.mp hi).2

lemma mem_dStarSet_of_involved {J' R : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : Fin R → ℤ} (hd : ∀ i, d i ∈ signedPrimeProducts P)
    {I : Finset (Fin R)} {i₀ : Fin R} {j₀ : Fin J'} {p : ℕ} (hp : Nat.Prime p)
    (hinv : PrimeInvolved P d I i₀ j₀ p) : p ∈ dStarSet P d := by
  by_contra hnot
  apply hinv
  have hemp : I.filter (fun i => p ∣ (d i).natAbs) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ hdvd =>
      hnot ((mem_dStarSet_iff_dvd hP hd p).mpr ⟨hp, i, hdvd⟩)
  rw [hemp, Finset.sum_empty]; exact dvd_zero _

/-- **Pilatte Definition 11.5 (Triangular system):** `d` satisfies a triangular system of `T`
constraints with shift `κ ∈ [-B, B]` (each `I_t` a union of at most 10 discrete intervals). -/
def SatisfiesTriangularSystem {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ)
    (T B : ℕ) : Prop :=
  ∃ (κ : ℤ) (I : Fin T → Finset (Fin R)) (i₀ : Fin T → Fin R) (j₀ : Fin T → Fin J')
    (pt : Fin T → ℕ),
    -(B : ℤ) ≤ κ ∧ κ ≤ (B : ℤ) ∧
    (∀ t : Fin T, IsUnionOfIntervals 10 (I t)) ∧
    (∀ t : Fin T, ConstraintHolds P d (I t) (i₀ t) (j₀ t) κ) ∧
    (∀ t : Fin T, Nat.Prime (pt t)) ∧
    (∀ t : Fin T, PrimeInvolved P d (I t) (i₀ t) (j₀ t) (pt t)) ∧
    (∀ s t : Fin T, s < t → PrimeAbsent P d (I s) (i₀ s) (j₀ s) (pt t))

/-! ### 2. Pilatte Lemma 11.6 (Fiber bound & full theorem) -/

/-- Helper for step `k + 1` of the triangular fiber induction: two tuples `d₁, d₂ ∈ TC` agreeing on
`S k` must have congruent primes at color `f t` modulo `q = dPrime P (dw (modIdx t).1) (modIdx t).2`. -/
private lemma triangular_step_cong {J' R : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V)
    (σ : Fin R → Bool) (col : Fin R × Fin J' → Fin (R * J'))
    (It : Finset (Fin R)) (modIdx : Fin R × Fin J') (κ : ℤ) (ft : Fin (R * J'))
    (Sk : Finset (Fin (R * J'))) (g₀ : Fin (R * J') → ℕ)
    (hft_mem : ft ∈ Finset.univ.image col)
    (hmod_in_Sk : col modIdx ∈ Sk)
    (hcol_in_Sk : ∀ i ∈ It, ∀ j : Fin J', col (i, j) ≠ ft → col (i, j) ∈ Sk)
    {d₁ d₂ : Fin R → ℤ}
    (hd1_mem : ∀ i, d₁ i ∈ signedPrimeProducts P) (hd2_mem : ∀ i, d₂ i ∈ signedPrimeProducts P)
    (hd1_sign : (fun i => decide (0 ≤ d₁ i)) = σ) (hd2_sign : (fun i => decide (0 ≤ d₂ i)) = σ)
    (hd1_col : primeColoring P d₁ = col) (hd2_col : primeColoring P d₂ = col)
    (hrest1 : restrictColorMap Sk (colorPrime P col d₁) = g₀)
    (hrest2 : restrictColorMap Sk (colorPrime P col d₂) = g₀)
    (hc1 : ConstraintHolds P d₁ It modIdx.1 modIdx.2 κ)
    (hc2 : ConstraintHolds P d₂ It modIdx.1 modIdx.2 κ)
    (hinv1 : PrimeInvolved P d₁ It modIdx.1 modIdx.2 (colorPrime P col d₁ ft)) :
    ((dPrime P (d₁ modIdx.1) modIdx.2 : ℕ) : ℤ) ∣
      (((colorPrime P col d₁ ft : ℕ) : ℤ) - ((colorPrime P col d₂ ft : ℕ) : ℤ)) := by
  classical
  set q := dPrime P (d₁ modIdx.1) modIdx.2
  have hq_prime : Nat.Prime q := dPrime_prime hP (hd1_mem modIdx.1) modIdx.2
  have hd_on_Sk : ∀ (d : Fin R → ℤ), primeColoring P d = col →
      restrictColorMap Sk (colorPrime P col d) = g₀ →
      ∀ ij, col ij ∈ Sk → dPrime P (d ij.1) ij.2 = g₀ (col ij) := by
    intro d hcol hrg ij hij
    have := congrFun hrg (col ij)
    rw [restrictColorMap_eq_of_mem hij, colorPrime_eq_dPrime P hcol ij] at this
    exact this
  have hq_eq2 : dPrime P (d₂ modIdx.1) modIdx.2 = q := by
    rw [hd_on_Sk d₂ hd2_col hrest2 modIdx hmod_in_Sk,
        ← hd_on_Sk d₁ hd1_col hrest1 modIdx hmod_in_Sk]
  set I_has := It.filter fun i => ∃ j : Fin J', col (i, j) = ft
  set I_no := It.filter fun i => ¬ ∃ j : Fin J', col (i, j) = ft
  have hdvd_iff1 : ∀ i : Fin R,
      colorPrime P col d₁ ft ∣ (d₁ i).natAbs ↔ ∃ j : Fin J', col (i, j) = ft := by
    intro i
    have hp_prime : Nat.Prime (colorPrime P col d₁ ft) := by
      unfold colorPrime; rw [dite_eq_left hft_mem]
      exact dPrime_prime hP (hd1_mem _) _
    constructor
    · intro hdvd
      obtain ⟨j, hj⟩ := (prime_dvd_signed_iff hP (hd1_mem i) hp_prime).mp
        (Int.ofNat_dvd_left.mpr hdvd)
      refine ⟨j, ?_⟩
      have heq_p : dPrime P (d₁ i) j =
          dPrime P (d₁ (colorRep col ft hft_mem).1) (colorRep col ft hft_mem).2 := by
        rw [hj]; unfold colorPrime; rw [dite_eq_left hft_mem]
      have hc := (primeColoring_eq_iff P d₁ (i, j) (colorRep col ft hft_mem)).mpr heq_p
      rw [hd1_col, colorRep_spec col hft_mem] at hc
      exact hc
    · rintro ⟨j, hj⟩
      rw [← hj, colorPrime_eq_dPrime P hd1_col (i, j)]
      exact (prime_dvd_natAbs_unique hP (hd1_mem i) j).2.1
  let sgn : Fin R → ℤ := fun i => if σ i then 1 else -1
  have hd_eq_prod : ∀ (d : Fin R → ℤ), (∀ i, d i ∈ signedPrimeProducts P) →
      (fun i => decide (0 ≤ d i)) = σ → ∀ i : Fin R,
      d i = sgn i * ((∏ j : Fin J', dPrime P (d i) j : ℕ) : ℤ) := by
    intro d hmem hsg i
    have hpos_iff : 0 ≤ d i ↔ σ i = true := by
      rw [← congrFun hsg i, decide_eq_true_eq]
    rw [prod_dPrime_eq_natAbs hP (hmem i)]
    simp only [sgn]
    by_cases h0 : 0 ≤ d i
    · rw [ite_eq_left (hpos_iff.mp h0), one_mul, Int.natCast_natAbs, abs_of_nonneg h0]
    · rw [ite_eq_right (fun h => h0 (hpos_iff.mpr h)), neg_one_mul, Int.natCast_natAbs,
        abs_of_neg (lt_of_not_ge h0), neg_neg]
  have hIno_eq : ∀ i ∈ I_no, d₁ i = d₂ i := by
    intro i hi
    have hiIt := (Finset.mem_filter.mp hi).1
    have hno := (Finset.mem_filter.mp hi).2
    rw [hd_eq_prod d₁ hd1_mem hd1_sign i, hd_eq_prod d₂ hd2_mem hd2_sign i]
    congr 2; refine Finset.prod_congr rfl fun j _ => ?_
    have hne_ft : col (i, j) ≠ ft := fun h => hno ⟨j, h⟩
    rw [hd_on_Sk d₁ hd1_col hrest1 _ (hcol_in_Sk i hiIt j hne_ft),
        hd_on_Sk d₂ hd2_col hrest2 _ (hcol_in_Sk i hiIt j hne_ft)]
  let cof : Fin R → ℤ := fun i =>
    sgn i * ((∏ j ∈ Finset.univ.filter (fun j : Fin J' => col (i, j) ≠ ft), g₀ (col (i, j)) : ℕ) : ℤ)
  have hIhas_eq : ∀ (d : Fin R → ℤ), (∀ i, d i ∈ signedPrimeProducts P) →
      (fun i => decide (0 ≤ d i)) = σ → primeColoring P d = col →
      restrictColorMap Sk (colorPrime P col d) = g₀ →
      ∀ i ∈ I_has, d i = cof i * ((colorPrime P col d ft : ℕ) : ℤ) := by
    intro d hmem hsg hcol hrg i hi
    have hiIt := (Finset.mem_filter.mp hi).1
    obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hi).2
    have hj_uniq : ∀ j : Fin J', col (i, j) = ft → j = j₀ := fun j hj => by
      have heq_p : dPrime P (d i) j = dPrime P (d i) j₀ := by
        rw [← colorPrime_eq_dPrime P hcol (i, j), ← colorPrime_eq_dPrime P hcol (i, j₀), hj, hj₀]
      exact dPrime_inj_j hP (hmem i) heq_p
    rw [hd_eq_prod d hmem hsg i]
    have hsplit : ∏ j : Fin J', dPrime P (d i) j =
        (∏ j ∈ Finset.univ.filter (fun j : Fin J' => col (i, j) ≠ ft), g₀ (col (i, j))) *
          colorPrime P col d ft := by
      have hfilt : Finset.univ.filter (fun j : Fin J' => col (i, j) ≠ ft) =
          Finset.univ.erase j₀ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun hne h => hne (h ▸ hj₀), fun hne h => hne (hj_uniq j h)⟩
      rw [hfilt, ← Finset.mul_prod_erase Finset.univ (fun j => dPrime P (d i) j)
        (Finset.mem_univ j₀), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne_ft : col (i, j) ≠ ft := by rw [← hfilt] at hj; exact (Finset.mem_filter.mp hj).2
        exact hd_on_Sk d hcol hrg (i, j) (hcol_in_Sk i hiIt j hne_ft)
      · rw [← hj₀, colorPrime_eq_dPrime P hcol (i, j₀)]
    rw [hsplit]; dsimp only [cof]; push_cast; ring
  set A : ℤ := ∑ i ∈ I_has, cof i
  have hq_ndvd_A : ¬ ((q : ℤ) ∣ A) := by
    intro hqA; apply hinv1
    have hfeq : It.filter (fun i => colorPrime P col d₁ ft ∣ (d₁ i).natAbs) = I_has := by
      ext i; simp only [I_has, Finset.mem_filter]; exact and_congr_right fun _ => hdvd_iff1 i
    rw [hfeq, Finset.sum_congr rfl (fun i hi => hIhas_eq d₁ hd1_mem hd1_sign hd1_col hrest1 i hi),
        ← Finset.sum_mul]
    exact dvd_mul_of_dvd_left hqA _
  have hsum_split : ∀ (d : Fin R → ℤ), (∀ i, d i ∈ signedPrimeProducts P) →
      (fun i => decide (0 ≤ d i)) = σ → primeColoring P d = col →
      restrictColorMap Sk (colorPrime P col d) = g₀ →
      ∑ i ∈ It, d i = A * ((colorPrime P col d ft : ℕ) : ℤ) + ∑ i ∈ I_no, d i := by
    intro d hmem hsg hcol hrg
    rw [← Finset.sum_filter_add_sum_filter_not It (fun i => ∃ j : Fin J', col (i, j) = ft)]
    congr 1
    rw [Finset.sum_congr rfl (fun i hi => hIhas_eq d hmem hsg hcol hrg i hi), ← Finset.sum_mul]
  have hdvd1 : (q : ℤ) ∣ (A * ((colorPrime P col d₁ ft : ℕ) : ℤ) + ∑ i ∈ I_no, d₁ i + κ) := by
    unfold ConstraintHolds at hc1; rw [hsum_split d₁ hd1_mem hd1_sign hd1_col hrest1] at hc1; exact hc1
  have hdvd2 : (q : ℤ) ∣ (A * ((colorPrime P col d₂ ft : ℕ) : ℤ) + ∑ i ∈ I_no, d₂ i + κ) := by
    unfold ConstraintHolds at hc2
    rw [hq_eq2, hsum_split d₂ hd2_mem hd2_sign hd2_col hrest2] at hc2; exact hc2
  have hdiff : (q : ℤ) ∣ A * (((colorPrime P col d₁ ft : ℕ) : ℤ) -
      ((colorPrime P col d₂ ft : ℕ) : ℤ)) := by
    have hsub := dvd_sub hdvd1 hdvd2
    rw [Finset.sum_congr rfl hIno_eq] at hsub
    convert hsub using 1; ring
  exact ((Nat.prime_iff_prime_int.mp hq_prime).dvd_or_dvd hdiff).resolve_left hq_ndvd_A

/-- Fiber bound (Pilatte Eq. (56)): for a fixed configuration `C = (σ, col, ab, modIdx, κ, f)`,
`∑_{d ∈ TC} ∏_{p | d_1 ··· d_R} 1/p ≤ (max 1 V)^(R * J') * ((2 + log H) / H₀)^T`. -/
private lemma triangular_fiber_bound {J' R T : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H)
    (σ : Fin R → Bool) (col : Fin R × Fin J' → Fin (R * J'))
    (ab : Fin T → Fin 10 → Fin (R + 1) × Fin (R + 1))
    (modIdx : Fin T → Fin R × Fin J') (κ : ℤ) (f : Fin T → Fin (R * J'))
    (TC : Finset (Fin R → ℤ))
    (hTC_mem : ∀ d ∈ TC, ∀ i, d i ∈ signedPrimeProducts P)
    (hTC_sign : ∀ d ∈ TC, (fun i => decide (0 ≤ d i)) = σ)
    (hTC_col : ∀ d ∈ TC, primeColoring P d = col)
    (hTC_fmem : ∀ t : Fin T, f t ∈ Finset.univ.image col)
    (hTC_holds : ∀ d ∈ TC, ∀ t : Fin T,
      ConstraintHolds P d (intervalUnion (ab t)) (modIdx t).1 (modIdx t).2 κ)
    (hTC_inv : ∀ d ∈ TC, ∀ t : Fin T,
      PrimeInvolved P d (intervalUnion (ab t)) (modIdx t).1 (modIdx t).2 (colorPrime P col d (f t)))
    (hTC_abs : ∀ d ∈ TC, ∀ s t : Fin T, s < t →
      PrimeAbsent P d (intervalUnion (ab s)) (modIdx s).1 (modIdx s).2 (colorPrime P col d (f t))) :
    ∑ d ∈ TC, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
      (max 1 V) ^ (R * J') * ((2 + Real.log H) / H₀) ^ T := by
  classical
  by_cases hne : TC.Nonempty
  · obtain ⟨d₀, hd₀⟩ := hne
    set cls := Finset.univ.image col
    have hf_inj : Function.Injective f := by
      intro s t hst
      by_contra hne_st
      rcases lt_or_gt_of_ne hne_st with hlt | hgt
      · have habs := hTC_abs d₀ hd₀ s t hlt; rw [← hst] at habs
        exact not_absent_of_involved (hTC_inv d₀ hd₀ s) habs
      · have habs := hTC_abs d₀ hd₀ t s hgt; rw [hst] at habs
        exact not_absent_of_involved (hTC_inv d₀ hd₀ t) habs
    let S : ℕ → Finset (Fin (R * J')) := fun k =>
      cls \ (Finset.univ.filter fun t : Fin T => k ≤ t.1).image f
    have hST : S T = cls := by
      simp only [S]
      have hemp : (Finset.univ.filter fun t : Fin T => T ≤ t.1) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun t _ => not_le.mpr t.2
      rw [hemp, Finset.image_empty, Finset.sdiff_empty]
    have hS_step : ∀ k (hk : k < T),
        S (k + 1) = insert (f ⟨k, hk⟩) (S k) ∧ f ⟨k, hk⟩ ∉ S k := by
      intro k hk
      constructor
      · ext α; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hα, hnot⟩
          by_cases heq : α = f ⟨k, hk⟩
          · exact Or.inl heq
          · right; refine ⟨hα, fun ⟨t, hkt, ht⟩ => ?_⟩
            have hne_tk : t.1 ≠ k := fun h => heq (ht.symm.trans (congrArg f (Fin.ext h)))
            exact hnot ⟨t, by omega, ht⟩
        · rintro (rfl | ⟨hα, hnot⟩)
          · refine ⟨hTC_fmem ⟨k, hk⟩, fun ⟨t, hkt, heq⟩ => ?_⟩
            have : t.1 = k := congrArg Fin.val (hf_inj heq); omega
          · exact ⟨hα, fun ⟨t, hkt, heq⟩ => hnot ⟨t, by omega, heq⟩⟩
      · simp only [S, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, not_and, not_not]
        intro _; exact ⟨⟨k, hk⟩, le_rfl, rfl⟩
    have hinj_T : Set.InjOn (fun d => restrictColorMap (S T) (colorPrime P col d)) TC := by
      intro d₁ hd₁ d₂ hd₂ heq
      funext i
      apply signed_eq_of_dSign_and_dPrime hP (hTC_mem d₁ hd₁ i) (hTC_mem d₂ hd₂ i)
      · have hiff : 0 ≤ d₁ i ↔ 0 ≤ d₂ i :=
          decide_eq_decide.mp ((congrFun (hTC_sign d₁ hd₁) i).trans (congrFun (hTC_sign d₂ hd₂) i).symm)
        simp only [dSign]; by_cases hpos : 0 ≤ d₁ i
        · rw [ite_eq_left hpos, ite_eq_left (hiff.mp hpos)]
        · rw [ite_eq_right hpos, ite_eq_right (fun h => hpos (hiff.mpr h))]
      · intro j
        have hmem : col (i, j) ∈ S T := by rw [hST]; exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
        have h1 := congrFun heq (col (i, j))
        dsimp only at h1
        rw [restrictColorMap_eq_of_mem hmem, restrictColorMap_eq_of_mem hmem,
          colorPrime_eq_dPrime P (hTC_col d₁ hd₁) (i, j),
          colorPrime_eq_dPrime P (hTC_col d₂ hd₂) (i, j)] at h1
        exact h1
    let G : ℕ → Finset (Fin (R * J') → ℕ) := fun k =>
      TC.image (fun d => restrictColorMap (S k) (colorPrime P col d))
    have hLHS : ∑ d ∈ TC, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) =
        ∑ g ∈ G T, ∏ α ∈ S T, (1 / (g α : ℝ)) := by
      dsimp only [G]
      rw [Finset.sum_image (fun a ha b hb h => hinj_T ha hb h)]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [prod_dStarSet_eq_prod_colors P (hTC_col d hd), hST]
      exact Finset.prod_congr rfl fun α hα => by rw [restrictColorMap_eq_of_mem (hST ▸ hα)]
    rw [hLHS]
    have hind : ∀ k ≤ T,
        ∑ g ∈ G k, ∏ α ∈ S k, (1 / (g α : ℝ)) ≤
          (max 1 V) ^ (R * J') * ((2 + Real.log H) / H₀) ^ k := by
      intro k hk
      induction k with
      | zero =>
        rw [pow_zero, mul_one]
        have hS0_sub : S 0 ⊆ cls := Finset.sdiff_subset
        have hS0_card : (S 0).card ≤ R * J' := by
          calc (S 0).card ≤ (Finset.univ : Finset (Fin (R * J'))).card := Finset.card_le_univ _
            _ = R * J' := by simp
        have hb := sum_prod_inv_colorMaps_le hP (S 0)
          (fun α hα => colorBlock col α (hS0_sub hα)) (G 0)
          (fun g hg α hα => by
            obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hg; exact ite_eq_right hα)
          (fun g hg α hα => by
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hg
            rw [restrictColorMap_eq_of_mem hα]
            unfold colorPrime; rw [dite_eq_left (hS0_sub hα)]
            exact (prime_dvd_natAbs_unique hP (hTC_mem d hd _) _).1)
        exact le_trans hb (pow_le_pow_right₀ (le_max_left 1 V) hS0_card)
      | succ k ih =>
        have hkT : k < T := hk
        set t : Fin T := ⟨k, hkT⟩
        obtain ⟨hSk1, hft_not⟩ := hS_step k hkT
        have hmaps : ∀ g ∈ G (k + 1), restrictColorMap (S k) g ∈ G k := by
          intro g hg; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hg
          refine Finset.mem_image.mpr ⟨d, hd, ?_⟩
          funext α
          by_cases hα : α ∈ S k
          · have hα1 : α ∈ S (k + 1) := by rw [hSk1]; exact Finset.mem_insert_of_mem hα
            simp only [restrictColorMap, hα, hα1, ↓reduceIte]
          · simp only [restrictColorMap, hα, ↓reduceIte]
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hfib : ∀ g₀ ∈ G k,
            ∑ g ∈ (G (k + 1)).filter (fun g => restrictColorMap (S k) g = g₀),
              ∏ α ∈ S (k + 1), (1 / (g α : ℝ)) ≤
            (∏ α ∈ S k, (1 / (g₀ α : ℝ))) * ((2 + Real.log H) / H₀) := by
          intro g₀ hg₀
          set Fib := (G (k + 1)).filter (fun g => restrictColorMap (S k) g = g₀)
          have hprod_split : ∀ g ∈ Fib,
              ∏ α ∈ S (k + 1), (1 / (g α : ℝ)) =
                (∏ α ∈ S k, (1 / (g₀ α : ℝ))) * (1 / (g (f t) : ℝ)) := by
            intro g hg
            have hrest : restrictColorMap (S k) g = g₀ := (Finset.mem_filter.mp hg).2
            rw [hSk1, Finset.prod_insert hft_not, mul_comm]
            congr 1; refine Finset.prod_congr rfl fun α hα => ?_
            have := congrFun hrest α; rw [restrictColorMap_eq_of_mem hα] at this; rw [this]
          rw [Finset.sum_congr rfl hprod_split, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun α _ => by positivity)
          have heval_inj : Set.InjOn (fun g : Fin (R * J') → ℕ => g (f t)) Fib := by
            intro g₁ hg₁ g₂ hg₂ hval
            obtain ⟨d₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hg₁).1
            obtain ⟨d₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hg₂).1
            have hr1 := (Finset.mem_filter.mp hg₁).2
            have hr2 := (Finset.mem_filter.mp hg₂).2
            funext α
            by_cases hα : α ∈ S (k + 1)
            · rw [hSk1, Finset.mem_insert] at hα
              rcases hα with rfl | hαk
              · exact hval
              · have h1 := congrFun (hr1.trans hr2.symm) α
                have hα1 : α ∈ S (k + 1) := by rw [hSk1]; exact Finset.mem_insert_of_mem hαk
                simp only [restrictColorMap, hαk, hα1, ↓reduceIte] at h1 ⊢
                exact h1
            · simp only [restrictColorMap, ite_eq_right hα]
          have hsum_img : ∑ g ∈ Fib, (1 / ((g (f t) : ℕ) : ℝ)) =
              ∑ p ∈ Fib.image (fun g : Fin (R * J') → ℕ => g (f t)), (1 / (p : ℝ)) := by
            symm; exact Finset.sum_image (f := fun p : ℕ => (1 / (p : ℝ)))
              (fun a ha b hb h => heval_inj ha hb h)
          rw [hsum_img]
          obtain ⟨dw, hdw, hdw_g0⟩ := Finset.mem_image.mp hg₀
          set q := dPrime P (dw (modIdx t).1) (modIdx t).2
          have hq_gt : H₀ < (q : ℝ) :=
            (hP.1 _ _ (prime_dvd_natAbs_unique hP (hTC_mem dw hdw _) _).1).2.1
          have hmod_in_Sk : col (modIdx t) ∈ S k := by
            simp only [S, cls, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            refine ⟨⟨modIdx t, rfl⟩, ?_⟩
            rintro ⟨s, hks, hfs⟩
            by_cases hst : s = t
            · subst hst
              have hne_mod := ne_mod_of_involved (hTC_inv dw hdw t)
              have : colorPrime P col dw (f t) = dPrime P (dw (modIdx t).1) (modIdx t).2 := by
                rw [hfs]; exact colorPrime_eq_dPrime P (hTC_col dw hdw) (modIdx t)
              exact hne_mod this
            · have hlt : t < s := Fin.lt_def.mpr (by
                have : s.1 ≠ t.1 := fun h => hst (Fin.ext h); dsimp [t] at *; omega)
              have : colorPrime P col dw (f s) = dPrime P (dw (modIdx t).1) (modIdx t).2 := by
                rw [hfs]; exact colorPrime_eq_dPrime P (hTC_col dw hdw) (modIdx t)
              exact (hTC_abs dw hdw t s hlt).1 this
          have hcol_in_Sk : ∀ i ∈ intervalUnion (ab t), ∀ j : Fin J',
              col (i, j) ≠ f t → col (i, j) ∈ S k := by
            intro i hi j hne_ft
            simp only [S, cls, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            refine ⟨⟨(i, j), rfl⟩, ?_⟩
            rintro ⟨s, hks, hfs⟩
            have hne_st : s ≠ t := fun h => hne_ft (h ▸ hfs.symm)
            have hlt : t < s := Fin.lt_def.mpr (by
              have : s.1 ≠ t.1 := fun h => hne_st (Fin.ext h); dsimp [t] at *; omega)
            have hdvd : colorPrime P col dw (f s) ∣ (dw i).natAbs := by
              rw [hfs, colorPrime_eq_dPrime P (hTC_col dw hdw) (i, j)]
              exact (prime_dvd_natAbs_unique hP (hTC_mem dw hdw i) j).2.1
            exact (hTC_abs dw hdw t s hlt).2 i hi hdvd
          apply sum_inv_cong_le hH₀ hH hq_gt
          · intro p hp
            obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hg).1
            rw [restrictColorMap_eq_of_mem (hSk1 ▸ Finset.mem_insert_self _ _)]
            unfold colorPrime; rw [dite_eq_left (hTC_fmem t)]
            exact (hP.1 _ _ (prime_dvd_natAbs_unique hP (hTC_mem d hd _) _).1).2
          · intro p₁ hp₁ p₂ hp₂
            obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hp₁
            obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp hp₂
            obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hg₁).1
            obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hg₂).1
            have hrest_of : ∀ d, restrictColorMap (S k) (restrictColorMap (S (k + 1)) (colorPrime P col d)) = g₀ →
                restrictColorMap (S k) (colorPrime P col d) = g₀ := fun d h => by
              funext α; have hα := congrFun h α; simp only [restrictColorMap] at hα ⊢
              by_cases hm : α ∈ S k
              · rw [ite_eq_left hm, ite_eq_left (hSk1 ▸ Finset.mem_insert_of_mem hm)] at hα
                rw [ite_eq_left hm]; exact hα
              · rw [ite_eq_right hm] at hα ⊢; exact hα
            have hr1 := hrest_of d₁ (Finset.mem_filter.mp hg₁).2
            have hr2 := hrest_of d₂ (Finset.mem_filter.mp hg₂).2
            rw [restrictColorMap_eq_of_mem (hSk1 ▸ Finset.mem_insert_self _ _),
                restrictColorMap_eq_of_mem (hSk1 ▸ Finset.mem_insert_self _ _)]
            have hq_eq1 : dPrime P (d₁ (modIdx t).1) (modIdx t).2 = q := by
              have h1 := congrFun hr1 (col (modIdx t))
              have h2 := congrFun hdw_g0 (col (modIdx t))
              rw [restrictColorMap_eq_of_mem hmod_in_Sk,
                  colorPrime_eq_dPrime P (hTC_col d₁ hd₁) (modIdx t)] at h1
              rw [restrictColorMap_eq_of_mem hmod_in_Sk,
                  colorPrime_eq_dPrime P (hTC_col dw hdw) (modIdx t)] at h2
              exact h1.trans h2.symm
            rw [← hq_eq1]
            exact triangular_step_cong hP σ col (intervalUnion (ab t)) (modIdx t) κ (f t)
              (S k) g₀ (hTC_fmem t) hmod_in_Sk hcol_in_Sk
              (hTC_mem d₁ hd₁) (hTC_mem d₂ hd₂) (hTC_sign d₁ hd₁) (hTC_sign d₂ hd₂)
              (hTC_col d₁ hd₁) (hTC_col d₂ hd₂) hr1 hr2
              (hTC_holds d₁ hd₁ t) (hTC_holds d₂ hd₂ t) (hTC_inv d₁ hd₁ t)
        calc ∑ g₀ ∈ G k, ∑ g ∈ (G (k + 1)).filter (fun g => restrictColorMap (S k) g = g₀),
                ∏ α ∈ S (k + 1), (1 / (g α : ℝ))
            ≤ ∑ g₀ ∈ G k, (∏ α ∈ S k, (1 / (g₀ α : ℝ))) * ((2 + Real.log H) / H₀) :=
              Finset.sum_le_sum hfib
          _ = (∑ g₀ ∈ G k, ∏ α ∈ S k, (1 / (g₀ α : ℝ))) * ((2 + Real.log H) / H₀) := by
              rw [← Finset.sum_mul]
          _ ≤ ((max 1 V) ^ (R * J') * ((2 + Real.log H) / H₀) ^ k) * ((2 + Real.log H) / H₀) := by
              have hfac_nn : 0 ≤ (2 + Real.log H) / H₀ := by have := Real.log_nonneg hH; positivity
              exact mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) hfac_nn
          _ = (max 1 V) ^ (R * J') * ((2 + Real.log H) / H₀) ^ (k + 1) := by rw [pow_succ]; ring
    exact hind T le_rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hlog0 : 0 ≤ Real.log H := Real.log_nonneg hH
    have hmax0 : 0 ≤ max 1 V := le_trans zero_le_one (le_max_left 1 V)
    positivity

private abbrev TriCfg (J' R T B : ℕ) : Type :=
  (Fin R → Bool) × (Fin R × Fin J' → Fin (R * J')) ×
    (Fin T → Fin 10 → Fin (R + 1) × Fin (R + 1)) ×
    (Fin T → Fin R × Fin J') × Fin (2 * B + 1) × (Fin T → Fin (R * J'))

private lemma card_triCfg (J' R T B : ℕ) :
    Fintype.card (TriCfg J' R T B) =
      2 ^ R * (R * J') ^ (R * J') * (((R + 1) ^ 20 * (R * J') ^ 2) ^ T) * (2 * B + 1) := by
  simp only [TriCfg, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  have h1 : (((R + 1) * (R + 1)) ^ 10) ^ T = ((R + 1) ^ 20) ^ T := by
    have ha : ((R + 1) * (R + 1)) ^ 10 = (R + 1) ^ 20 := by
      rw [← pow_two (R + 1), ← pow_mul]
    rw [ha]
  have h2 : (R * J') ^ T * (R * J') ^ T = ((R * J') ^ 2) ^ T := by
    rw [← mul_pow, ← pow_two]
  rw [h1, mul_pow ((R + 1) ^ 20) ((R * J') ^ 2) T, ← h2]
  generalize ((R + 1) ^ 20) ^ T = c
  generalize (R * J') ^ T = d
  ring

/-- **Pilatte Lemma 11.6 (explicit non-asymptotic form):**
Let `𝒯 ⊆ (±D)^R` be any finite set of tuples such that every `d ∈ 𝒯` satisfies a triangular system
of `T` constraints with shift `κ ∈ [-B, B]`. Then:
`∑_{d ∈ 𝒯} ∏_{p | d_1 ··· d_R} 1/p ≤ 2^R * (R*J')^(R*J') * ((R+1)^20 * (R*J')^2)^T * (2*B + 1) * (max 1 V)^(R*J') * ((2 + log H) / H₀)^T`. -/
theorem pilatte_lemma_11_6 {J' R T B : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H)
    (𝒯 : Finset (Fin R → ℤ))
    (h𝒯_mem : ∀ d ∈ 𝒯, ∀ i, d i ∈ signedPrimeProducts P)
    (h𝒯_tri : ∀ d ∈ 𝒯, SatisfiesTriangularSystem P d T B) :
    ∑ d ∈ 𝒯, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ R * ((R * J' : ℕ) : ℝ) ^ (R * J') *
        ((((R + 1 : ℕ) : ℝ) ^ 20 * ((R * J' : ℕ) : ℝ) ^ 2) ^ T) *
        ((2 * B + 1 : ℕ) : ℝ) * (max 1 V) ^ (R * J') * ((2 + Real.log H) / H₀) ^ T := by
  classical
  by_cases h𝒯ne : 𝒯.Nonempty
  · obtain ⟨d_def, hd_def⟩ := h𝒯ne
    let κOf : Fin (2 * B + 1) → ℤ := fun c => (c.1 : ℤ) - (B : ℤ)
    have hcfg : ∀ d : 𝒯, ∃ c : TriCfg J' R T B,
        (fun i => decide (0 ≤ d.1 i)) = c.1 ∧
        primeColoring P d.1 = c.2.1 ∧
        (∀ t : Fin T, c.2.2.2.2.2 t ∈ Finset.univ.image c.2.1) ∧
        (∀ t : Fin T, ConstraintHolds P d.1 (intervalUnion (c.2.2.1 t))
          (c.2.2.2.1 t).1 (c.2.2.2.1 t).2 (κOf c.2.2.2.2.1)) ∧
        (∀ t : Fin T, PrimeInvolved P d.1 (intervalUnion (c.2.2.1 t))
          (c.2.2.2.1 t).1 (c.2.2.2.1 t).2 (colorPrime P c.2.1 d.1 (c.2.2.2.2.2 t))) ∧
        (∀ s t : Fin T, s < t → PrimeAbsent P d.1 (intervalUnion (c.2.2.1 s))
          (c.2.2.2.1 s).1 (c.2.2.2.1 s).2 (colorPrime P c.2.1 d.1 (c.2.2.2.2.2 t))) := by
      intro ⟨d, hd⟩
      obtain ⟨κ, I, i₀, j₀, pt, hκlo, hκhi, hIint, hholds, hpt_prime, hinv, habs⟩ := h𝒯_tri d hd
      choose ab hab using hIint
      have hκ_idx : (κ + (B : ℤ)).toNat < 2 * B + 1 := by omega
      let κc : Fin (2 * B + 1) := ⟨(κ + (B : ℤ)).toNat, hκ_idx⟩
      have hκc_eq : κOf κc = κ := by simp only [κOf, κc]; omega
      have hpt_star : ∀ t : Fin T, ∃ ij : Fin R × Fin J', dPrime P (d ij.1) ij.2 = pt t := by
        intro t
        have hm := mem_dStarSet_of_involved hP (h𝒯_mem d hd) (hpt_prime t) (hinv t)
        exact (Finset.mem_image.mp hm).imp fun ij h => h.2
      choose ij_pt hij_pt using hpt_star
      let f : Fin T → Fin (R * J') := fun t => primeColoring P d (ij_pt t)
      have hf_prime : ∀ t : Fin T, colorPrime P (primeColoring P d) d (f t) = pt t := fun t => by
        dsimp only [f]; rw [colorPrime_eq_dPrime P rfl (ij_pt t)]; exact hij_pt t
      refine ⟨(fun i => decide (0 ≤ d i), primeColoring P d, ab, fun t => (i₀ t, j₀ t), κc, f),
        rfl, rfl, fun t => Finset.mem_image.mpr ⟨ij_pt t, Finset.mem_univ _, rfl⟩,
        fun t => by rw [hκc_eq, ← hab t]; exact hholds t,
        fun t => by rw [hf_prime t, ← hab t]; exact hinv t,
        fun s t hst => by rw [hf_prime t, ← hab s]; exact habs s t hst⟩
    choose cfgOf hcfgOf using hcfg
    let key : (Fin R → ℤ) → TriCfg J' R T B := fun d =>
      if hd : d ∈ 𝒯 then cfgOf ⟨d, hd⟩ else cfgOf ⟨d_def, hd_def⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := 𝒯.image key) (g := key)
      (fun d hd => Finset.mem_image_of_mem key hd)]
    have hfib : ∀ c ∈ 𝒯.image key,
        ∑ d ∈ 𝒯.filter (fun d => key d = c), ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
          (max 1 V) ^ (R * J') * ((2 + Real.log H) / H₀) ^ T := by
      intro c hc
      obtain ⟨dw, hdw_mem, hdw_key⟩ := Finset.mem_image.mp hc
      set TC := 𝒯.filter (fun d => key d = c)
      have hdw : dw ∈ TC := Finset.mem_filter.mpr ⟨hdw_mem, hdw_key⟩
      have hspec : ∀ d (hd : d ∈ TC), cfgOf ⟨d, (Finset.mem_filter.mp hd).1⟩ = c := fun d hd => by
        have hm := (Finset.mem_filter.mp hd).1
        have h : key d = c := (Finset.mem_filter.mp hd).2
        dsimp only [key] at h; rwa [dite_eq_left hm] at h
      apply triangular_fiber_bound hP hH₀ hH c.1 c.2.1 c.2.2.1 c.2.2.2.1 (κOf c.2.2.2.2.1)
        c.2.2.2.2.2 TC
      · exact fun d hd => h𝒯_mem d (Finset.mem_filter.mp hd).1
      · exact fun d hd => by have h := hcfgOf ⟨d, (Finset.mem_filter.mp hd).1⟩; rw [hspec d hd] at h; exact h.1
      · exact fun d hd => by have h := hcfgOf ⟨d, (Finset.mem_filter.mp hd).1⟩; rw [hspec d hd] at h; exact h.2.1
      · have h := hcfgOf ⟨dw, hdw_mem⟩; rw [hspec dw hdw] at h; exact h.2.2.1
      · exact fun d hd => by have h := hcfgOf ⟨d, (Finset.mem_filter.mp hd).1⟩; rw [hspec d hd] at h; exact h.2.2.2.1
      · exact fun d hd => by have h := hcfgOf ⟨d, (Finset.mem_filter.mp hd).1⟩; rw [hspec d hd] at h; exact h.2.2.2.2.1
      · exact fun d hd => by have h := hcfgOf ⟨d, (Finset.mem_filter.mp hd).1⟩; rw [hspec d hd] at h; exact h.2.2.2.2.2
    have hcard_le : ((𝒯.image key).card : ℝ) ≤ (Fintype.card (TriCfg J' R T B) : ℝ) := by
      exact_mod_cast Finset.card_le_univ (𝒯.image key)
    have hRHS_nn : 0 ≤ (max 1 V) ^ (R * J') * ((2 + Real.log H) / H₀) ^ T := by
      have hlog0 : 0 ≤ Real.log H := Real.log_nonneg hH
      have hmax0 : 0 ≤ max 1 V := le_trans zero_le_one (le_max_left 1 V)
      positivity
    calc ∑ c ∈ 𝒯.image key, ∑ d ∈ 𝒯.filter (fun d => key d = c), ∏ p ∈ dStarSet P d, (1 / (p : ℝ))
        ≤ ∑ _c ∈ 𝒯.image key, (max 1 V) ^ (R * J') * ((2 + Real.log H) / H₀) ^ T :=
          Finset.sum_le_sum hfib
      _ = ((𝒯.image key).card : ℝ) * ((max 1 V) ^ (R * J') * ((2 + Real.log H) / H₀) ^ T) := by
          simp
      _ ≤ (Fintype.card (TriCfg J' R T B) : ℝ) * ((max 1 V) ^ (R * J') * ((2 + Real.log H) / H₀) ^ T) :=
          mul_le_mul_of_nonneg_right hcard_le hRHS_nn
      _ = (2 : ℝ) ^ R * ((R * J' : ℕ) : ℝ) ^ (R * J') *
            ((((R + 1 : ℕ) : ℝ) ^ 20 * ((R * J' : ℕ) : ℝ) ^ 2) ^ T) *
            ((2 * B + 1 : ℕ) : ℝ) * (max 1 V) ^ (R * J') * ((2 + Real.log H) / H₀) ^ T := by
          rw [card_triCfg]; simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h𝒯ne, Finset.sum_empty]
    have hlog0 : 0 ≤ Real.log H := Real.log_nonneg hH
    have hmax0 : 0 ≤ max 1 V := le_trans zero_le_one (le_max_left 1 V)
    positivity

/-- **Pilatte Lemma 11.6 (`H₀^{-T/2}` saving form):** When `2 + Real.log H ≤ Real.sqrt H₀`,
the triangular saving factor `((2 + Real.log H) / H₀)^T` is at most `H₀ ^ (-(T : ℝ) / 2)`. -/
theorem pilatte_lemma_11_6_sqrt {J' R T B : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H)
    (hlog : 2 + Real.log H ≤ Real.sqrt H₀)
    (𝒯 : Finset (Fin R → ℤ))
    (h𝒯_mem : ∀ d ∈ 𝒯, ∀ i, d i ∈ signedPrimeProducts P)
    (h𝒯_tri : ∀ d ∈ 𝒯, SatisfiesTriangularSystem P d T B) :
    ∑ d ∈ 𝒯, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ R * ((R * J' : ℕ) : ℝ) ^ (R * J') *
        ((((R + 1 : ℕ) : ℝ) ^ 20 * ((R * J' : ℕ) : ℝ) ^ 2) ^ T) *
        ((2 * B + 1 : ℕ) : ℝ) * (max 1 V) ^ (R * J') * H₀ ^ (-(T : ℝ) / 2) := by
  have hH₀_pos : 0 < H₀ := by linarith
  have hbase := pilatte_lemma_11_6 hP hH₀ hH 𝒯 h𝒯_mem h𝒯_tri
  have hfrac : (2 + Real.log H) / H₀ ≤ H₀ ^ (-(1 / 2 : ℝ)) := by
    have hsqrt_eq : Real.sqrt H₀ / H₀ = H₀ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hH₀_pos.ne']
      norm_num
    rw [← hsqrt_eq]
    exact div_le_div_of_nonneg_right hlog hH₀_pos.le
  have hpow : ((2 + Real.log H) / H₀) ^ T ≤ H₀ ^ (-(T : ℝ) / 2) := by
    have hnn : 0 ≤ (2 + Real.log H) / H₀ := by have := Real.log_nonneg hH; positivity
    calc ((2 + Real.log H) / H₀) ^ T
        ≤ (H₀ ^ (-(1 / 2 : ℝ))) ^ T := pow_le_pow_left₀ hnn hfrac T
      _ = H₀ ^ (-(1 / 2 : ℝ) * (T : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH₀_pos.le]
      _ = H₀ ^ (-(T : ℝ) / 2) := by congr 1; ring
  have hpref_nn : 0 ≤ (2 : ℝ) ^ R * ((R * J' : ℕ) : ℝ) ^ (R * J') *
      ((((R + 1 : ℕ) : ℝ) ^ 20 * ((R * J' : ℕ) : ℝ) ^ 2) ^ T) *
      ((2 * B + 1 : ℕ) : ℝ) * (max 1 V) ^ (R * J') := by
    have : 0 ≤ max 1 V := le_trans zero_le_one (le_max_left 1 V)
    positivity
  exact le_trans hbase (mul_le_mul_of_nonneg_left hpow hpref_nn)

/-- Concrete non-vacuity witness for `pilatte_lemma_11_6` with a genuine `T = 1` triangular
constraint (`3 ∣ 5 + 1` on `d = (3, 5)` over `P = {3, 5}`, `κ = 1`, `B = 1`). -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3, 5}
    let d : Fin 2 → ℤ := ![3, 5]
    ∑ x ∈ ({d} : Finset (Fin 2 → ℤ)), ∏ p ∈ dStarSet P x, (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ 2 * ((2 * 1 : ℕ) : ℝ) ^ (2 * 1) *
        ((((2 + 1 : ℕ) : ℝ) ^ 20 * ((2 * 1 : ℕ) : ℝ) ^ 2) ^ 1) *
        ((2 * 1 + 1 : ℕ) : ℝ) * (max 1 (1 : ℝ)) ^ (2 * 1) * ((2 + Real.log 7) / 2) ^ 1 := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3, 5} : Finset ℕ)) 2 7 1 := by
    refine ⟨fun _ p hp => ?_, fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
      fun _ => by simp; norm_num⟩
    simp at hp; rcases hp with rfl | rfl
    · exact ⟨by decide, by norm_num, by norm_num⟩
    · exact ⟨by decide, by norm_num, by norm_num⟩
  have hmem : ∀ i : Fin 2, (![(3 : ℤ), 5] i) ∈ signedPrimeProducts (J' := 1) (fun _ => {3, 5}) := by
    intro i; fin_cases i
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]
      exact ⟨fun _ => 3, fun _ => by simp, by simp⟩
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]
      exact ⟨fun _ => 5, fun _ => by simp, by simp⟩
  have h3 : dPrime (J' := 1) (fun _ => {3, 5}) 3 0 = 3 :=
    ((prime_dvd_natAbs_unique hP (hmem 0) 0).2.2 3 (by simp) (by decide)).symm
  have h5 : dPrime (J' := 1) (fun _ => {3, 5}) 5 0 = 5 :=
    ((prime_dvd_natAbs_unique hP (hmem 1) 0).2.2 5 (by simp) (by decide)).symm
  have htri : SatisfiesTriangularSystem (J' := 1) (fun _ => {3, 5}) ![3, 5] 1 1 := by
    refine ⟨1, fun _ => {1}, fun _ => 0, fun _ => 0, fun _ => 5, by norm_num, by norm_num,
      fun _ => isUnionOfIntervals_mono (by decide : 1 ≤ 10)
        (by
          have h1 := isUnionOfIntervals_one_interval (R := 2) 1 2 le_rfl
          have heq : ({1} : Finset (Fin 2)) = Finset.univ.filter (fun i : Fin 2 => 1 ≤ i.1 ∧ i.1 < 2) := by
            ext i; fin_cases i <;> decide
          rwa [heq]),
      fun _ => by simp [ConstraintHolds, h3],
      fun _ => by dsimp; decide,
      fun _ => by simp [PrimeInvolved, h3]; decide,
      fun s t hst => by fin_cases s; fin_cases t; exact False.elim (lt_irrefl _ hst)⟩
  exact pilatte_lemma_11_6 (T := 1) (B := 1) hP (by norm_num) (by norm_num) {![3, 5]}
    (fun x hx => by simp at hx; subst hx; exact hmem)
    (fun x hx => by simp at hx; subst hx; exact htri)

end

end BallotBessel.PilatteWalks
