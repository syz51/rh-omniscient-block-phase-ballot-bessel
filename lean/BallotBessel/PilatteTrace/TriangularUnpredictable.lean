/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteTrace.TriangularLift
import BallotBessel.PilatteWalks.ProhibitedSeq
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pilatte §12.2 (Part 1): Reduced Tuples, Minimal Divisibility Triples & Lemma 12.15

This module formalizes Pilatte (`arXiv:2310.19357`) §12.2 Definitions 12.12–12.13 and Lemmas
12.14–12.15:
- `InRedRSL` (Definition 12.12), `IsDivTriple` (Definition 12.13), `IsMinDivTriple`;
- `pilatte_lemma_12_14`: every minimal divisibility triple `(x, y, p)` admits a prime `q ∣ d_{y-1}`
  involved in the constraint `p ∣ ∑_{x < k < y} d_k`;
- `pilatte_lemma_12_15`: `m` separated divisibility triples avoiding unlit indices with
  `4 * R ≤ m * L` produce a `1`-interval triangular system of `m / 4` constraints with shift `0`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteTrace

open scoped BigOperators
open Finset BallotBessel.PilatteWalks

noncomputable section

/-! ### 1. Reduced Tuples (`Red_{R,S,L}`), Divisibility Triples & Lemma 12.14 -/

/-- **Pilatte Definition 12.12 (`Red_{R,S,L}`):** `L`-admissible reduced tuple `d ∈ (±D)^R` with
single primes on `S` and lit divisibilities on `Lset`. -/
def InRedRSL {J' R : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ)
    (S Lset : Finset (Fin R × Fin J')) (d : Fin R → ℤ) : Prop :=
  (∀ i, d i ∈ signedPrimeProducts P) ∧
  IsReducedSeq d ∧
  IsLAdmissible P L Lset d ∧
  Disjoint S Lset ∧
  (∀ ij ∈ S, ∀ ij' : Fin R × Fin J',
    dPrime P (d ij'.1) ij'.2 = dPrime P (d ij.1) ij.2 → ij' = ij) ∧
  (∀ (i i' : Fin R) (j : Fin J'), (i, j) ∈ Lset → (i', j) ∈ Lset → i < i' →
    dPrime P (d i) j = dPrime P (d i') j →
    ((dPrime P (d i) j : ℕ) : ℤ) ∣
      ∑ k ∈ Finset.univ.filter (fun k : Fin R => i.1 < k.1 ∧ k.1 < i'.1), d k)

/-- **Pilatte Definition 12.13 (Divisibility triple):** `x < y`, `p` prime, `p ∣ |d_x|`, `p ∣ |d_y|`,
and `∃ k ∈ (x, y)` with `p ∤ |d_k|`. -/
def IsDivTriple {J' R : ℕ} (_P : Fin J' → Finset ℕ) (d : Fin R → ℤ)
    (x y : Fin R) (p : ℕ) : Prop :=
  x < y ∧ Nat.Prime p ∧ p ∣ (d x).natAbs ∧ p ∣ (d y).natAbs ∧
  ∃ k : Fin R, x < k ∧ k < y ∧ ¬ (p ∣ (d k).natAbs)

/-- Minimal divisibility triple inside `[x, y]`. -/
def IsMinDivTriple {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ)
    (x y : Fin R) (p : ℕ) : Prop :=
  IsDivTriple P d x y p ∧
  ∀ (x' y' : Fin R) (p' : ℕ), x ≤ x' → y' ≤ y → IsDivTriple P d x' y' p' → y.1 - x.1 ≤ y'.1 - x'.1

lemma exists_minDivTriple {J' R : ℕ} {P : Fin J' → Finset ℕ} {d : Fin R → ℤ}
    {x y : Fin R} {p : ℕ} (h : IsDivTriple P d x y p) :
    ∃ (x' y' : Fin R) (p' : ℕ), x ≤ x' ∧ y' ≤ y ∧ IsMinDivTriple P d x' y' p' := by
  classical
  let spans := (Finset.univ : Finset (Fin R × Fin R)).filter fun ab =>
    x ≤ ab.1 ∧ ab.2 ≤ y ∧ ∃ q : ℕ, IsDivTriple P d ab.1 ab.2 q
  have hne : spans.Nonempty := ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, le_rfl, p, h⟩⟩
  obtain ⟨⟨x', y'⟩, hmem, hmin⟩ := Finset.exists_min_image spans (fun ab => ab.2.1 - ab.1.1) hne
  obtain ⟨_, hx', hy', p', hdt⟩ := Finset.mem_filter.mp hmem
  refine ⟨x', y', p', hx', hy', hdt, fun a b q ha hb hq => ?_⟩
  exact hmin (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hx' ha, le_trans hb hy', q, hq⟩)

private lemma eq_of_natAbs_eq_reduced {R : ℕ} {d : Fin R → ℤ} (hred : IsReducedSeq d)
    {i : Fin R} (hi : i.1 + 1 < R) (habs : (d ⟨i.1 + 1, hi⟩).natAbs = (d i).natAbs) :
    d ⟨i.1 + 1, hi⟩ = d i := by
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h
  · exact False.elim (hred i hi h)

/-- **Pilatte Lemma 12.14:** For `d ∈ Red_{R,S,L}` with `R < H₀` and any minimal divisibility
triple `(x, y, p)`, we have `p ∤ |d_{y-1}|` and there exists a prime `q ∣ |d_{y-1}|` such that
`¬ ((p : ℤ) ∣ ∑_{x < k < y, q ∣ |d_k|} d_k)`. -/
theorem pilatte_lemma_12_14 {J' R : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hRH₀ : (R : ℝ) < H₀)
    {L : ℕ} {S Lset : Finset (Fin R × Fin J')} {d : Fin R → ℤ}
    (hd : InRedRSL P L S Lset d) {x y : Fin R} {p : ℕ}
    (hmin : IsMinDivTriple P d x y p) :
    ∃ (hy1 : y.1 - 1 < R) (q : ℕ),
      x.1 < y.1 - 1 ∧ Nat.Prime q ∧ ¬ (p ∣ (d ⟨y.1 - 1, hy1⟩).natAbs) ∧
      q ∣ (d ⟨y.1 - 1, hy1⟩).natAbs ∧
      ¬ ((p : ℤ) ∣ ∑ k ∈ Finset.univ.filter (fun k : Fin R =>
        x.1 < k.1 ∧ k.1 < y.1 ∧ q ∣ (d k).natAbs), d k) := by
  classical
  obtain ⟨⟨hxy, hp_pr, hpx, hpy, k_mid, hxkm, hkmy, hp_nkm⟩, hminimal⟩ := hmin
  have hxy' : x.1 < y.1 := hxy
  have hxkm' : x.1 < k_mid.1 := hxkm
  have hkmy' : k_mid.1 < y.1 := hkmy
  have hy1_lt : y.1 - 1 < R := by have := y.2; omega
  let y1 : Fin R := ⟨y.1 - 1, hy1_lt⟩
  have hxy1 : x < y1 := by show x.1 < y.1 - 1; omega
  have hp_ny1 : ¬ (p ∣ (d y1).natAbs) := by
    intro hpy1
    have hkm_lt : k_mid < y1 := by
      refine lt_of_le_of_ne (show k_mid.1 ≤ y.1 - 1 by omega) (fun heq => hp_nkm (heq ▸ hpy1))
    have hdt : IsDivTriple P d x y1 p := ⟨hxy1, hp_pr, hpx, hpy1, k_mid, hxkm, hkm_lt, hp_nkm⟩
    have hle := hminimal x y1 p le_rfl (show y1.1 ≤ y.1 by dsimp [y1]; omega) hdt
    dsimp [y1] at hle; omega
  obtain ⟨jp, hjp⟩ := (prime_dvd_signed_iff hP (hd.1 x) hp_pr).mp (Int.ofNat_dvd_left.mpr hpx)
  have hp_gt_H0 : H₀ < (p : ℝ) := by
    rw [← hjp]; exact (hP.1 jp _ (prime_dvd_natAbs_unique hP (hd.1 x) jp).1).2.1
  have hp_gt_R : R < p := by exact_mod_cast lt_trans hRH₀ hp_gt_H0
  let tail : Finset (Fin R) := Finset.univ.filter fun k : Fin R =>
    x < k ∧ k ≤ y1 ∧ ∀ u : Fin R, k ≤ u → u ≤ y1 → (d u).natAbs = (d y1).natAbs
  have htail_ne : tail.Nonempty := ⟨y1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy1, le_rfl,
    fun u hu1 hu2 => by rw [le_antisymm hu2 hu1]⟩⟩
  set k₀ := tail.min' htail_ne
  have hk0_spec := (Finset.mem_filter.mp (Finset.min'_mem tail htail_ne)).2
  have hk0_eq : ∀ u : Fin R, k₀ ≤ u → u ≤ y1 → d u = d y1 := by
    intro ⟨m, hm⟩ h1 h2
    have hstep : ∀ t (ht : k₀.1 + t ≤ y1.1), d ⟨k₀.1 + t, lt_of_le_of_lt ht y1.2⟩ = d k₀ := by
      intro t; induction t with
      | zero => intro _; congr 1
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have habs : (d ⟨k₀.1 + t + 1, lt_of_le_of_lt ht y1.2⟩).natAbs =
            (d ⟨k₀.1 + t, by have := y1.2; omega⟩).natAbs := by
          rw [hk0_spec.2.2 ⟨k₀.1 + t + 1, _⟩ (by show k₀.1 ≤ k₀.1 + t + 1; omega) ht,
              hk0_spec.2.2 ⟨k₀.1 + t, _⟩ (by show k₀.1 ≤ k₀.1 + t; omega) (by show k₀.1 + t ≤ y1.1; omega)]
        exact (eq_of_natAbs_eq_reduced hd.2.1 (i := ⟨k₀.1 + t, by have := y1.2; omega⟩)
          (lt_of_le_of_lt ht y1.2) habs).trans hprev
    have h1' : k₀.1 ≤ m := h1; have h2' : m ≤ y1.1 := h2
    have ha := hstep (m - k₀.1) (by omega)
    have hb := hstep (y1.1 - k₀.1) (by have : k₀.1 ≤ y1.1 := hk0_spec.2.1; omega)
    have hmeq : (⟨k₀.1 + (m - k₀.1), lt_of_le_of_lt (by omega : k₀.1 + (m - k₀.1) ≤ y1.1) y1.2⟩ : Fin R) =
        ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
    have hy1eq : (⟨k₀.1 + (y1.1 - k₀.1), lt_of_le_of_lt (by have : k₀.1 ≤ y1.1 := hk0_spec.2.1; omega) y1.2⟩ : Fin R) =
        y1 := Fin.ext (by dsimp; have : k₀.1 ≤ y1.1 := hk0_spec.2.1; omega)
    rw [hmeq] at ha; rw [hy1eq] at hb; exact ha.trans hb.symm
  have hfinish : ∀ q : ℕ, Nat.Prime q → q ∣ (d y1).natAbs →
      (∀ u : Fin R, x < u → u < k₀ → ¬ (q ∣ (d u).natAbs)) →
      ¬ ((p : ℤ) ∣ ∑ k ∈ Finset.univ.filter (fun k : Fin R =>
        x.1 < k.1 ∧ k.1 < y.1 ∧ q ∣ (d k).natAbs), d k) := by
    intro q hq hqy1 hq_no
    have hfilt : (Finset.univ.filter fun k : Fin R => x.1 < k.1 ∧ k.1 < y.1 ∧ q ∣ (d k).natAbs) =
        Finset.univ.filter fun k : Fin R => k₀.1 ≤ k.1 ∧ k.1 ≤ y1.1 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hx0 : x.1 < k₀.1 := hk0_spec.1
      constructor
      · rintro ⟨hkx, hky, hqk⟩
        refine ⟨?_, by dsimp [y1]; omega⟩
        by_contra hlt; push Not at hlt
        exact hq_no k hkx hlt hqk
      · rintro ⟨hk1, hk2⟩
        refine ⟨lt_of_lt_of_le hx0 hk1, by dsimp [y1] at hk2; omega, ?_⟩
        rw [hk0_eq k hk1 hk2]; exact hqy1
    rw [hfilt, Finset.sum_congr rfl fun k hk => hk0_eq k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2]
    simp only [Finset.sum_const, nsmul_eq_mul]
    intro hdvd
    rcases (Nat.prime_iff_prime_int.mp hp_pr).dvd_or_dvd hdvd with hc | hdy1
    · have hpos : 0 < (Finset.univ.filter fun k : Fin R => k₀.1 ≤ k.1 ∧ k.1 ≤ y1.1).card :=
        Finset.card_pos.mpr ⟨y1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0_spec.2.1, le_rfl⟩⟩
      have hle : (Finset.univ.filter fun k : Fin R => k₀.1 ≤ k.1 ∧ k.1 ≤ y1.1).card ≤ R :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      exact Nat.not_dvd_of_pos_of_lt hpos (lt_of_le_of_lt hle hp_gt_R) (Int.ofNat_dvd.mp hc)
    · exact hp_ny1 (Int.ofNat_dvd_left.mp hdy1)
  by_cases hk0_eq1 : k₀.1 = x.1 + 1
  · set q := dPrime P (d y1) jp
    exact ⟨hy1_lt, q, hxy1, dPrime_prime hP (hd.1 y1) jp, hp_ny1,
      (prime_dvd_natAbs_unique hP (hd.1 y1) jp).2.1,
      hfinish q (dPrime_prime hP (hd.1 y1) jp) (prime_dvd_natAbs_unique hP (hd.1 y1) jp).2.1
        (fun u h1 h2 => by have : x.1 < u.1 := h1; have : u.1 < k₀.1 := h2; omega)⟩
  · have hk0_gt : x.1 + 1 < k₀.1 := by have : x.1 < k₀.1 := hk0_spec.1; omega
    let k₁ : Fin R := ⟨k₀.1 - 1, by have := k₀.2; omega⟩
    have hex_j : ∃ j : Fin J', ¬ (dPrime P (d k₀) j ∣ (d k₁).natAbs) := by
      by_contra hall; push Not at hall
      have habs : (d k₁).natAbs = (d y1).natAbs := by
        rw [← hk0_spec.2.2 k₀ le_rfl hk0_spec.2.1, ← prod_dPrime_eq_natAbs hP (hd.1 k₁),
            ← prod_dPrime_eq_natAbs hP (hd.1 k₀)]
        refine Finset.prod_congr rfl fun j _ => ?_
        exact ((prime_dvd_natAbs_unique hP (hd.1 k₁) j).2.2 _
          (prime_dvd_natAbs_unique hP (hd.1 k₀) j).1 (hall j)).symm
      have hk1_tail : k₁ ∈ tail := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show x.1 < k₀.1 - 1; omega,
          by show k₀.1 - 1 ≤ y1.1; have : k₀.1 ≤ y1.1 := hk0_spec.2.1; omega, fun u hu1 hu2 => ?_⟩
        by_cases huk : k₀ ≤ u
        · exact hk0_spec.2.2 u huk hu2
        · have heq : u = k₁ := Fin.ext (by have : k₀.1 - 1 ≤ u.1 := hu1; have : ¬ k₀.1 ≤ u.1 := huk; dsimp [k₁]; omega)
          rw [heq]; exact habs
      have hle := Finset.min'_le tail k₁ hk1_tail
      have : k₀.1 ≤ k₀.1 - 1 := hle; omega
    obtain ⟨jq, hjq⟩ := hex_j
    set q := dPrime P (d k₀) jq
    have hq_pr : Nat.Prime q := dPrime_prime hP (hd.1 k₀) jq
    have hq_k0 : q ∣ (d k₀).natAbs := (prime_dvd_natAbs_unique hP (hd.1 k₀) jq).2.1
    have hq_y1 : q ∣ (d y1).natAbs := by rw [← hk0_eq k₀ le_rfl hk0_spec.2.1]; exact hq_k0
    refine ⟨hy1_lt, q, hxy1, hq_pr, hp_ny1, hq_y1, hfinish q hq_pr hq_y1 ?_⟩
    intro u hxu huk0 hqu
    by_cases huk1 : u = k₁
    · exact hjq (huk1 ▸ hqu)
    · have hu_lt_k1 : u < k₁ := lt_of_le_of_ne (show u.1 ≤ k₀.1 - 1 by have : u.1 < k₀.1 := huk0; omega) huk1
      have hdt : IsDivTriple P d u k₀ q := ⟨huk0, hq_pr, hqu, hq_k0, k₁, hu_lt_k1,
        by show k₀.1 - 1 < k₀.1; omega, hjq⟩
      have hle := hminimal u k₀ q hxu.le (le_trans hk0_spec.2.1 (by show y1.1 ≤ y.1; dsimp [y1]; omega)) hdt
      have : x.1 < u.1 := hxu; have : k₀.1 ≤ y1.1 := hk0_spec.2.1; dsimp [y1] at this; omega

/-! ### 2. Pilatte Lemma 12.15 (Separated Divisibility Triples → Triangular System) -/

/-- **Pilatte Lemma 12.15:** Given `d ∈ Red_{R,S,L}` with `R < H₀`, `m` separated divisibility
triples `(x_i, y_i, p_i)` with `4 * R ≤ m * L` whose span `[x_0, y_{m-1}] × Fin J'` lies in
`S ∪ Lset`, `d` satisfies a `1`-interval triangular system of `m / 4` constraints with shift `0`. -/
theorem pilatte_lemma_12_15 {J' R m : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hRH₀ : (R : ℝ) < H₀)
    {L : ℕ} {S Lset : Finset (Fin R × Fin J')} {d : Fin R → ℤ}
    (hd : InRedRSL P L S Lset d) (hmL : 4 * R ≤ m * L)
    (x y : Fin m → Fin R) (p : Fin m → ℕ)
    (hdt : ∀ i, IsDivTriple P d (x i) (y i) (p i))
    (hsep : ∀ (i : Fin m) (hi : i.1 + 1 < m), y i < x ⟨i.1 + 1, hi⟩)
    (hSL : ∀ (k : Fin R) (j : Fin J') (i0 : Fin m), x i0 ≤ k → k ≤ y ⟨m - 1, by have := i0.2; omega⟩ →
      (k, j) ∈ S ∨ (k, j) ∈ Lset) :
    SatisfiesTriangularSystemWith P d 1 (m / 4) 0 := by
  classical
  by_cases hm4 : m / 4 = 0
  · rw [hm4]; exact satisfiesTriangularSystemWith_zero P d
  have hm_pos : 0 < m := by omega
  have hm_ge4 : 4 ≤ m := by omega
  have hmin_ex : ∀ i : Fin m, ∃ (x' y' : Fin R) (p' : ℕ), x i ≤ x' ∧ y' ≤ y i ∧ IsMinDivTriple P d x' y' p' :=
    fun i => exists_minDivTriple (hdt i)
  let xm : Fin m → Fin R := fun i => Classical.choose (hmin_ex i)
  let ym : Fin m → Fin R := fun i => Classical.choose (Classical.choose_spec (hmin_ex i))
  let pm : Fin m → ℕ := fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hmin_ex i)))
  have hxm_spec : ∀ i : Fin m, x i ≤ xm i ∧ ym i ≤ y i ∧ IsMinDivTriple P d (xm i) (ym i) (pm i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hmin_ex i)))
  have hsep_m : ∀ i j : Fin m, i < j → ym i < xm j := by
    have hstep : ∀ (i : Fin m) (hi : i.1 + 1 < m), ym i < xm ⟨i.1 + 1, hi⟩ := fun i hi =>
      lt_of_le_of_lt (hxm_spec i).2.1 (lt_of_lt_of_le (hsep i hi) (hxm_spec ⟨i.1 + 1, hi⟩).1)
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : a < b := hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b
      · subst heq; exact hstep ⟨a, ha⟩ hb
      · exact lt_trans (lt_trans (ih (by omega) (by show a < b; omega) (by omega))
          (hxm_spec ⟨b, by omega⟩).2.2.1.1) (hstep ⟨b, by omega⟩ hb)
  have hin_span : ∀ (i : Fin m) (k : Fin R) (j : Fin J'), xm i ≤ k → k ≤ ym i → (k, j) ∈ S ∨ (k, j) ∈ Lset := by
    intro i k j h1 h2
    have h0le : x ⟨0, hm_pos⟩ ≤ k := by
      rcases eq_or_lt_of_le (Nat.zero_le i.1) with h0 | h0
      · have : i = ⟨0, hm_pos⟩ := Fin.ext h0.symm; rw [← this]; exact le_trans (hxm_spec i).1 h1
      · exact le_trans (hxm_spec ⟨0, hm_pos⟩).1 (le_trans (hxm_spec ⟨0, hm_pos⟩).2.2.1.1.le
          (le_trans (hsep_m ⟨0, hm_pos⟩ i h0).le h1))
    have hle_last : k ≤ y ⟨m - 1, by omega⟩ := by
      rcases eq_or_lt_of_le (show i.1 ≤ m - 1 by omega) with hlast | hlast
      · have : i = ⟨m - 1, by omega⟩ := Fin.ext hlast; rw [← this]; exact le_trans h2 (hxm_spec i).2.1
      · exact le_trans h2 (le_trans (hsep_m i ⟨m - 1, by omega⟩ hlast).le
          (le_trans (hxm_spec ⟨m - 1, by omega⟩).2.2.1.1.le (hxm_spec ⟨m - 1, by omega⟩).2.1))
    exact hSL k j ⟨0, hm_pos⟩ h0le hle_last
  have hjm_ex : ∀ i : Fin m, ∃ j : Fin J', dPrime P (d (xm i)) j = pm i ∧ dPrime P (d (ym i)) j = pm i := by
    intro i
    obtain ⟨j, hj⟩ := (prime_dvd_signed_iff hP (hd.1 (xm i)) (hxm_spec i).2.2.1.2.1).mp
      (Int.ofNat_dvd_left.mpr (hxm_spec i).2.2.1.2.2.1)
    have hjy : dPrime P (d (ym i)) j = pm i := by
      have hmemP : pm i ∈ P j := hj ▸ (prime_dvd_natAbs_unique hP (hd.1 (xm i)) j).1
      exact ((prime_dvd_natAbs_unique hP (hd.1 (ym i)) j).2.2 _ hmemP (hxm_spec i).2.2.1.2.2.2.1).symm
    exact ⟨j, hj, hjy⟩
  let jm : Fin m → Fin J' := fun i => Classical.choose (hjm_ex i)
  have hjm_spec : ∀ i : Fin m, dPrime P (d (xm i)) (jm i) = pm i ∧ dPrime P (d (ym i)) (jm i) = pm i :=
    fun i => Classical.choose_spec (hjm_ex i)
  let I_C : Fin m → Finset (Fin R) := fun i =>
    Finset.univ.filter fun k : Fin R => (xm i).1 < k.1 ∧ k.1 < (ym i).1
  have hIC_int : ∀ i : Fin m, IsUnionOfIntervals 1 (I_C i) := fun i => by
    have heq : I_C i = Finset.univ.filter fun k : Fin R => (xm i).1 + 1 ≤ k.1 ∧ k.1 < (ym i).1 := by
      ext k; simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq]; exact isUnionOfIntervals_one_interval _ _ (ym i).2.le
  have hCi_holds : ∀ i : Fin m, ConstraintHolds P d (I_C i) (xm i) (jm i) 0 := by
    intro i; unfold ConstraintHolds; rw [add_zero]
    have hnotS_x : (xm i, jm i) ∉ S := fun hS => by
      have heq := hd.2.2.2.2.1 (xm i, jm i) hS (ym i, jm i) ((hjm_spec i).2.trans (hjm_spec i).1.symm)
      exact (hxm_spec i).2.2.1.1.ne (congrArg Prod.fst heq).symm
    have hnotS_y : (ym i, jm i) ∉ S := fun hS => by
      have heq := hd.2.2.2.2.1 (ym i, jm i) hS (xm i, jm i) ((hjm_spec i).1.trans (hjm_spec i).2.symm)
      exact (hxm_spec i).2.2.1.1.ne (congrArg Prod.fst heq)
    have hxL : (xm i, jm i) ∈ Lset := (hin_span i (xm i) (jm i) le_rfl (hxm_spec i).2.2.1.1.le).resolve_left hnotS_x
    have hyL : (ym i, jm i) ∈ Lset := (hin_span i (ym i) (jm i) (hxm_spec i).2.2.1.1.le le_rfl).resolve_left hnotS_y
    exact hd.2.2.2.2.2 (xm i) (ym i) (jm i) hxL hyL (hxm_spec i).2.2.1.1 ((hjm_spec i).1.trans (hjm_spec i).2.symm)
  have h1214 : ∀ i : Fin m, ∃ (hy1 : (ym i).1 - 1 < R) (q : ℕ),
      (xm i).1 < (ym i).1 - 1 ∧ Nat.Prime q ∧ ¬ (pm i ∣ (d ⟨(ym i).1 - 1, hy1⟩).natAbs) ∧
      q ∣ (d ⟨(ym i).1 - 1, hy1⟩).natAbs ∧ PrimeInvolved P d (I_C i) (xm i) (jm i) q := by
    intro i
    obtain ⟨hy1, q, h1, h2, h3, h4, h5⟩ := pilatte_lemma_12_14 hP hRH₀ hd (hxm_spec i).2.2
    refine ⟨hy1, q, h1, h2, h3, h4, ?_⟩
    unfold PrimeInvolved; rw [(hjm_spec i).1]
    have hfeq : (I_C i).filter (fun k => q ∣ (d k).natAbs) =
        Finset.univ.filter fun k : Fin R => (xm i).1 < k.1 ∧ k.1 < (ym i).1 ∧ q ∣ (d k).natAbs := by
      ext k; simp [I_C, and_assoc]
    rwa [hfeq]
  let qm : Fin m → ℕ := fun i => Classical.choose (Classical.choose_spec (h1214 i))
  have hqm_spec : ∀ i : Fin m,
      ∃ hy1 : (ym i).1 - 1 < R, (xm i).1 < (ym i).1 - 1 ∧ Nat.Prime (qm i) ∧
        ¬ (pm i ∣ (d ⟨(ym i).1 - 1, hy1⟩).natAbs) ∧
        qm i ∣ (d ⟨(ym i).1 - 1, hy1⟩).natAbs ∧ PrimeInvolved P d (I_C i) (xm i) (jm i) (qm i) :=
    fun i => ⟨Classical.choose (h1214 i), Classical.choose_spec (Classical.choose_spec (h1214 i))⟩
  let I0 := Finset.univ.filter fun i : Fin m => ∀ i' : Fin m, i' < i → ∀ k : Fin R, xm i' ≤ k → k ≤ ym i' → ¬ (qm i ∣ (d k).natAbs)
  let I1 := Finset.univ.filter fun i : Fin m => ∃ (s : Fin R) (t : Fin J'), xm i < s ∧ s < ym i ∧ (s, t) ∈ S
  let I2 := Finset.univ.filter fun i : Fin m => ∃ t : Fin J', (xm i, t) ∈ S
  by_cases hI0 : m / 4 ≤ I0.card
  · let emb := I0.orderEmbOfFin rfl
    let idx : Fin (m / 4) → Fin m := fun t => emb ⟨t.1, lt_of_lt_of_le t.2 hI0⟩
    refine ⟨0, fun t => I_C (idx t), fun t => xm (idx t), fun t => jm (idx t), fun t => qm (idx t),
      le_rfl, le_rfl, fun t => hIC_int (idx t), fun t => hCi_holds (idx t),
      fun t => (hqm_spec (idx t)).choose_spec.2.1, fun t => (hqm_spec (idx t)).choose_spec.2.2.2.2,
      fun s t hst => ?_⟩
    have hidx_lt : idx s < idx t := emb.strictMono (by exact hst)
    have ht0 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I0 rfl ⟨t.1, lt_of_lt_of_le t.2 hI0⟩)).2
    refine ⟨fun heq => ?_, fun k hk => ?_⟩
    · dsimp only at heq
      exact ht0 (idx s) hidx_lt (xm (idx s)) le_rfl (hxm_spec (idx s)).2.2.1.1.le
        (heq ▸ (prime_dvd_natAbs_unique hP (hd.1 (xm (idx s))) (jm (idx s))).2.1)
    · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hk
      exact ht0 (idx s) hidx_lt k (le_of_lt h1) (le_of_lt h2)
  · by_cases hI1 : m / 4 ≤ I1.card
    · let emb := I1.orderEmbOfFin rfl
      let idx : Fin (m / 4) → Fin m := fun t => emb ⟨t.1, lt_of_lt_of_le t.2 hI1⟩
      have hst_ex : ∀ t : Fin (m / 4), ∃ (s : Fin R) (u : Fin J'),
          xm (idx t) < s ∧ s < ym (idx t) ∧ (s, u) ∈ S :=
        fun t => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I1 rfl ⟨t.1, lt_of_lt_of_le t.2 hI1⟩)).2
      choose sm um hsm using hst_ex
      refine ⟨0, fun t => I_C (idx t), fun t => xm (idx t), fun t => jm (idx t),
        fun t => dPrime P (d (sm t)) (um t), le_rfl, le_rfl, fun t => hIC_int (idx t),
        fun t => hCi_holds (idx t), fun t => dPrime_prime hP (hd.1 (sm t)) (um t), ?_, ?_⟩
      · intro t; unfold PrimeInvolved; rw [(hjm_spec (idx t)).1]
        have hsing : (I_C (idx t)).filter (fun k => dPrime P (d (sm t)) (um t) ∣ (d k).natAbs) = {sm t} := by
          ext k; simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, _⟩, hdvd⟩
            obtain ⟨j', hj'⟩ := (prime_dvd_signed_iff hP (hd.1 k) (dPrime_prime hP (hd.1 (sm t)) (um t))).mp
              (Int.ofNat_dvd_left.mpr hdvd)
            exact congrArg Prod.fst (hd.2.2.2.2.1 (sm t, um t) (hsm t).2.2 (k, j') hj')
          · rintro rfl; exact ⟨⟨(hsm t).1, (hsm t).2.1⟩, (prime_dvd_natAbs_unique hP (hd.1 (sm t)) (um t)).2.1⟩
        rw [hsing, Finset.sum_singleton]
        intro hdvd
        have hpdvd : pm (idx t) ∣ (d (sm t)).natAbs := Int.ofNat_dvd_left.mp hdvd
        obtain ⟨k_mid, hxkm, hkmy, hp_nkm⟩ := (hxm_spec (idx t)).2.2.1.2.2.2.2
        have hne : k_mid ≠ sm t := fun h => hp_nkm (h ▸ hpdvd)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdt' : IsDivTriple P d (xm (idx t)) (sm t) (pm (idx t)) :=
            ⟨(hsm t).1, (hxm_spec (idx t)).2.2.1.2.1, (hxm_spec (idx t)).2.2.1.2.2.1, hpdvd, k_mid, hxkm, hlt, hp_nkm⟩
          have hle := (hxm_spec (idx t)).2.2.2 (xm (idx t)) (sm t) (pm (idx t)) le_rfl (hsm t).2.1.le hdt'
          have : (sm t).1 < (ym (idx t)).1 := (hsm t).2.1; have : (xm (idx t)).1 < (sm t).1 := (hsm t).1; omega
        · have hdt' : IsDivTriple P d (sm t) (ym (idx t)) (pm (idx t)) :=
            ⟨(hsm t).2.1, (hxm_spec (idx t)).2.2.1.2.1, hpdvd, (hxm_spec (idx t)).2.2.1.2.2.2.1, k_mid, hgt, hkmy, hp_nkm⟩
          have hle := (hxm_spec (idx t)).2.2.2 (sm t) (ym (idx t)) (pm (idx t)) (hsm t).1.le le_rfl hdt'
          have : (xm (idx t)).1 < (sm t).1 := (hsm t).1; have : (sm t).1 < (ym (idx t)).1 := (hsm t).2.1; omega
      · intro s t hst
        have hidx_lt : idx s < idx t := emb.strictMono (by exact hst)
        have hlt_xy : ym (idx s) < xm (idx t) := hsep_m (idx s) (idx t) hidx_lt
        refine ⟨fun heq => ?_, fun k hk hdvd => ?_⟩
        · have := congrArg Prod.fst (hd.2.2.2.2.1 (sm t, um t) (hsm t).2.2 (xm (idx s), jm (idx s)) heq.symm)
          have h1 : (xm (idx s)).1 < (ym (idx s)).1 := (hxm_spec (idx s)).2.2.1.1
          have h2 : (ym (idx s)).1 < (xm (idx t)).1 := hlt_xy
          have h3 : (xm (idx t)).1 < (sm t).1 := (hsm t).1
          dsimp at this; omega
        · obtain ⟨_, _, hky⟩ := Finset.mem_filter.mp hk
          obtain ⟨j', hj'⟩ := (prime_dvd_signed_iff hP (hd.1 k) (dPrime_prime hP (hd.1 (sm t)) (um t))).mp
            (Int.ofNat_dvd_left.mpr hdvd)
          have := congrArg Prod.fst (hd.2.2.2.2.1 (sm t, um t) (hsm t).2.2 (k, j') hj')
          have h2 : (ym (idx s)).1 < (xm (idx t)).1 := hlt_xy
          have h3 : (xm (idx t)).1 < (sm t).1 := (hsm t).1
          dsimp at this; omega
    · by_cases hI2 : m / 4 ≤ (I2 \ I0).card
      · let emb := (I2 \ I0).orderEmbOfFin rfl
        let idx : Fin (m / 4) → Fin m := fun t => emb ⟨t.1, lt_of_lt_of_le t.2 hI2⟩
        have hpair : ∀ t : Fin (m / 4),
            ∃ (u : Fin R) (v : Fin R) (jq : Fin J') (ts : Fin J'),
              u < xm (idx t) ∧ xm (idx t) < v ∧ v < ym (idx t) ∧
              dPrime P (d u) jq = qm (idx t) ∧ dPrime P (d v) jq = qm (idx t) ∧
              (u, jq) ∈ Lset ∧ (v, jq) ∈ Lset ∧ (xm (idx t), ts) ∈ S ∧
              ¬ (qm (idx t) ∣ (d (xm (idx t))).natAbs) := by
          intro t
          have hmem := Finset.orderEmbOfFin_mem (I2 \ I0) rfl ⟨t.1, lt_of_lt_of_le t.2 hI2⟩
          obtain ⟨h2, hnot0⟩ := Finset.mem_sdiff.mp hmem
          obtain ⟨ts, hts⟩ := (Finset.mem_filter.mp h2).2
          simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot0
          obtain ⟨i', hi'lt, u, hux, huy, hqu⟩ := hnot0
          obtain ⟨hy1, hxy1, hq_pr, _, hqy1, hq_inv⟩ := hqm_spec (idx t)
          let v : Fin R := ⟨(ym (idx t)).1 - 1, hy1⟩
          obtain ⟨jq, hjqv⟩ := (prime_dvd_signed_iff hP (hd.1 v) hq_pr).mp (Int.ofNat_dvd_left.mpr hqy1)
          have hjqu : dPrime P (d u) jq = qm (idx t) := by
            have hmP : qm (idx t) ∈ P jq := hjqv ▸ (prime_dvd_natAbs_unique hP (hd.1 v) jq).1
            exact ((prime_dvd_natAbs_unique hP (hd.1 u) jq).2.2 _ hmP hqu).symm
          have hu_lt_x : u < xm (idx t) := lt_of_le_of_lt huy (hsep_m i' (idx t) hi'lt)
          have hu_lt_v : u < v := lt_trans hu_lt_x hxy1
          have huL : (u, jq) ∈ Lset := (hin_span i' u jq hux huy).resolve_left fun hS =>
            hu_lt_v.ne (congrArg Prod.fst (hd.2.2.2.2.1 (u, jq) hS (v, jq) (hjqv.trans hjqu.symm))).symm
          have hvL : (v, jq) ∈ Lset :=
            (hin_span (idx t) v jq (le_of_lt hxy1) (show v.1 ≤ (ym (idx t)).1 by dsimp [v]; omega)).resolve_left
              fun hS => hu_lt_v.ne (congrArg Prod.fst (hd.2.2.2.2.1 (v, jq) hS (u, jq) (hjqu.trans hjqv.symm)))
          have hq_nx : ¬ (qm (idx t) ∣ (d (xm (idx t))).natAbs) := by
            intro hqx
            have hall_q : ∀ k : Fin R, xm (idx t) < k → k < ym (idx t) → qm (idx t) ∣ (d k).natAbs := by
              intro k hk1 hk2
              by_contra hnq
              have hk_lt_v : k < v := lt_of_le_of_ne (show k.1 ≤ (ym (idx t)).1 - 1 by have : k.1 < (ym (idx t)).1 := hk2; omega)
                (fun heq => hnq (heq ▸ hqy1))
              have hdt' : IsDivTriple P d (xm (idx t)) v (qm (idx t)) :=
                ⟨hxy1, hq_pr, hqx, hqy1, k, hk1, hk_lt_v, hnq⟩
              have hle := (hxm_spec (idx t)).2.2.2 (xm (idx t)) v (qm (idx t)) le_rfl (by show v.1 ≤ (ym (idx t)).1; dsimp [v]; omega) hdt'
              dsimp [v] at hle; have : (xm (idx t)).1 < (ym (idx t)).1 := (hxm_spec (idx t)).2.2.1.1; omega
            apply hq_inv
            have hfeq : (I_C (idx t)).filter (fun k => qm (idx t) ∣ (d k).natAbs) = I_C (idx t) := by
              ext k; simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
              exact fun ⟨h1, h2⟩ => hall_q k h1 h2
            rw [hfeq]; simpa [ConstraintHolds] using hCi_holds (idx t)
          exact ⟨u, v, jq, ts, hu_lt_x, hxy1, by show (ym (idx t)).1 - 1 < (ym (idx t)).1; have : (xm (idx t)).1 < (ym (idx t)).1 := (hxm_spec (idx t)).2.2.1.1; omega,
            hjqu, hjqv, huL, hvL, hts, hq_nx⟩
        choose u v jq ts hp using hpair
        refine ⟨0, fun t => Finset.univ.filter (fun k : Fin R => (u t).1 < k.1 ∧ k.1 < (v t).1),
          u, jq, fun t => dPrime P (d (xm (idx t))) (ts t), le_rfl, le_rfl, ?_, ?_,
          fun t => dPrime_prime hP (hd.1 (xm (idx t))) (ts t), ?_, ?_⟩
        · intro t; dsimp only
          have heq : (Finset.univ.filter fun k : Fin R => (u t).1 < k.1 ∧ k.1 < (v t).1) =
              Finset.univ.filter fun k : Fin R => (u t).1 + 1 ≤ k.1 ∧ k.1 < (v t).1 := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [heq]; exact isUnionOfIntervals_one_interval _ _ (v t).2.le
        · intro t; unfold ConstraintHolds; rw [add_zero]
          exact hd.2.2.2.2.2 (u t) (v t) (jq t) (hp t).2.2.2.2.2.1 (hp t).2.2.2.2.2.2.1
            (lt_trans (hp t).1 (hp t).2.1) ((hp t).2.2.2.1.trans (hp t).2.2.2.2.1.symm)
        · intro t; unfold PrimeInvolved; rw [(hp t).2.2.2.1]
          have hsing : ((Finset.univ.filter fun k : Fin R => (u t).1 < k.1 ∧ k.1 < (v t).1).filter
              fun k => dPrime P (d (xm (idx t))) (ts t) ∣ (d k).natAbs) = {xm (idx t)} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hdvd⟩
              obtain ⟨j', hj'⟩ := (prime_dvd_signed_iff hP (hd.1 k)
                (dPrime_prime hP (hd.1 (xm (idx t))) (ts t))).mp (Int.ofNat_dvd_left.mpr hdvd)
              exact congrArg Prod.fst (hd.2.2.2.2.1 (xm (idx t), ts t) (hp t).2.2.2.2.2.2.2.1 (k, j') hj')
            · rintro rfl; exact ⟨⟨(hp t).1, (hp t).2.1⟩, (prime_dvd_natAbs_unique hP (hd.1 (xm (idx t))) (ts t)).2.1⟩
          rw [hsing, Finset.sum_singleton]
          exact fun hdvd => (hp t).2.2.2.2.2.2.2.2 (Int.ofNat_dvd_left.mp hdvd)
        · intro s t hst
          have hidx_lt : idx s < idx t := emb.strictMono (by exact hst)
          have hvs_lt_xt : v s < xm (idx t) := lt_trans (hp s).2.2.1 (hsep_m (idx s) (idx t) hidx_lt)
          refine ⟨fun heq => ?_, fun k hk hdvd => ?_⟩
          · have := congrArg Prod.fst (hd.2.2.2.2.1 (xm (idx t), ts t) (hp t).2.2.2.2.2.2.2.1 (u s, jq s) heq.symm)
            have h1 : (u s).1 < (v s).1 := lt_trans (hp s).1 (hp s).2.1
            have h2 : (v s).1 < (xm (idx t)).1 := hvs_lt_xt
            dsimp at this; omega
          · obtain ⟨_, _, hkv⟩ := Finset.mem_filter.mp hk
            obtain ⟨j', hj'⟩ := (prime_dvd_signed_iff hP (hd.1 k)
              (dPrime_prime hP (hd.1 (xm (idx t))) (ts t))).mp (Int.ofNat_dvd_left.mpr hdvd)
            have := congrArg Prod.fst (hd.2.2.2.2.1 (xm (idx t), ts t) (hp t).2.2.2.2.2.2.2.1 (k, j') hj')
            have h2 : (v s).1 < (xm (idx t)).1 := hvs_lt_xt
            dsimp at this; omega
      · exfalso
        let I3 := Finset.univ \ (I1 ∪ I2)
        have hI2_lt : I2.card < 2 * (m / 4) := by
          have hsd : I2.card - I0.card ≤ (I2 \ I0).card := Finset.le_card_sdiff I0 I2
          omega
        have hex_short : ∃ i ∈ I3, (ym i).1 - (xm i).1 ≤ L := by
          by_contra hall; push Not at hall
          have hsum_le : ∑ i ∈ I3, ((ym i).1 - (xm i).1) ≤ R := by
            have hdisj_I : ∀ a ∈ I3, ∀ b ∈ I3, a ≠ b →
                Disjoint (Finset.Ico (xm a).1 (ym a).1) (Finset.Ico (xm b).1 (ym b).1) := by
              intro a _ b _ hne
              rw [Finset.disjoint_left]; intro k hk1 hk2
              obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.mp hk1
              obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hk2
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : (ym a).1 < (xm b).1 := hsep_m a b hlt; omega
              · have : (ym b).1 < (xm a).1 := hsep_m b a hgt; omega
            have hsub : I3.biUnion (fun i => Finset.Ico (xm i).1 (ym i).1) ⊆ Finset.range R := by
              intro k hk; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hk
              exact Finset.mem_range.mpr (lt_trans (Finset.mem_Ico.mp hi).2 (ym i).2)
            calc ∑ i ∈ I3, ((ym i).1 - (xm i).1)
                = ∑ i ∈ I3, (Finset.Ico (xm i).1 (ym i).1).card := by simp [Nat.card_Ico]
              _ = (I3.biUnion fun i => Finset.Ico (xm i).1 (ym i).1).card := (Finset.card_biUnion hdisj_I).symm
              _ ≤ (Finset.range R).card := Finset.card_le_card hsub
              _ = R := Finset.card_range R
          have hsum_gt : I3.card * (L + 1) ≤ ∑ i ∈ I3, ((ym i).1 - (xm i).1) := by
            calc I3.card * (L + 1) = ∑ _i ∈ I3, (L + 1) := by simp
              _ ≤ ∑ i ∈ I3, ((ym i).1 - (xm i).1) := Finset.sum_le_sum fun i hi => hall i hi
          have hI3_ge2 : m - 3 * (m / 4) + 2 ≤ I3.card := by
            have h1' : (I1 ∪ I2).card ≤ I1.card + I2.card := Finset.card_union_le _ _
            have h2' : I3.card = m - (I1 ∪ I2).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          have h4I3 : m ≤ 4 * I3.card := by omega
          have hI3_pos : 0 < I3.card := by omega
          nlinarith
        obtain ⟨i, hi3, hshort⟩ := hex_short
        have hi_not1 : i ∉ I1 := fun h => (Finset.mem_sdiff.mp hi3).2 (Finset.mem_union_left _ h)
        have hi_not2 : i ∉ I2 := fun h => (Finset.mem_sdiff.mp hi3).2 (Finset.mem_union_right _ h)
        set len := (ym i).1 - (xm i).1
        have hlen_bd : (xm i).1 + len ≤ R := by have := (ym i).2; have : (xm i).1 < (ym i).1 := (hxm_spec i).2.2.1.1; omega
        have hlen_gt2 : 2 < len := by
          obtain ⟨hy1, hxy1, _, _, _, _⟩ := hqm_spec i
          by_contra hle2; push Not at hle2
          have hlen2 : len = 2 := by omega
          have hsing : I_C i = {⟨(xm i).1 + 1, by have := (ym i).2; omega⟩} := by
            ext k; simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            omega
          have hC := hCi_holds i
          unfold ConstraintHolds at hC
          rw [add_zero, (hjm_spec i).1, hsing, Finset.sum_singleton] at hC
          have hp_n1 : ¬ (pm i ∣ (d ⟨(xm i).1 + 1, by have := (ym i).2; omega⟩).natAbs) := by
            have h1 : (⟨(xm i).1 + 1, by have := (ym i).2; omega⟩ : Fin R) = ⟨(ym i).1 - 1, hy1⟩ := Fin.ext (by dsimp; omega)
            rw [h1]; exact (hqm_spec i).choose_spec.2.2.1
          exact hp_n1 (Int.ofNat_dvd_left.mp hC)
        have hL_all : ∀ (t : Fin len) (j : Fin J'), (⟨(xm i).1 + t.1, by omega⟩, j) ∈ Lset := by
          intro t j
          have hlt_y : (⟨(xm i).1 + t.1, by omega⟩ : Fin R) < ym i := by show (xm i).1 + t.1 < (ym i).1; have := t.2; omega
          refine (hin_span i ⟨(xm i).1 + t.1, by omega⟩ j (by show (xm i).1 ≤ (xm i).1 + t.1; omega) hlt_y.le).resolve_left fun hS => ?_
          by_cases ht0 : t.1 = 0
          · apply hi_not2; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, ?_⟩
            convert hS using 2; exact Fin.ext (by dsimp; omega)
          · apply hi_not1; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(xm i).1 + t.1, by omega⟩, j,
              by show (xm i).1 < (xm i).1 + t.1; omega, hlt_y, hS⟩
        have hproh : IsProhibited P L (fwdSlice d (xm i).1 len hlen_bd) := by
          refine ⟨fun t => hd.1 _, isReducedSeq_fwdSlice hd.2.1 _ _ _, hlen_gt2, hshort, ?_,
            pm i, (hxm_spec i).2.2.1.2.1, 1, by decide, by omega,
            fun _ => by simpa [fwdSlice] using (hxm_spec i).2.2.1.2.2.1,
            fun _ => by
              obtain ⟨hy1, _, _, hpny1, _, _⟩ := hqm_spec i
              dsimp only [fwdSlice]
              have hidx : (⟨(xm i).1 + (len - 1), by omega⟩ : Fin R) = ⟨(ym i).1 - 1, hy1⟩ :=
                Fin.ext (by dsimp [len]; omega)
              rwa [hidx], ?_⟩
          · intro q hq a b c hab hbc ha hc
            by_contra hnb
            have hab' : a.1 < b.1 := lt_of_le_of_ne hab (fun h => hnb (by rw [← Fin.ext h]; exact ha))
            have hbc' : b.1 < c.1 := lt_of_le_of_ne hbc (fun h => hnb (by rw [Fin.ext h]; exact hc))
            have hdt' : IsDivTriple P d ⟨(xm i).1 + a.1, by omega⟩ ⟨(xm i).1 + c.1, by omega⟩ q :=
              ⟨by show (xm i).1 + a.1 < (xm i).1 + c.1; omega,
               hq, ha, hc, ⟨(xm i).1 + b.1, by omega⟩,
               by show (xm i).1 + a.1 < (xm i).1 + b.1; omega,
               by show (xm i).1 + b.1 < (xm i).1 + c.1; omega, hnb⟩
            have hle := (hxm_spec i).2.2.2 ⟨(xm i).1 + a.1, by omega⟩ ⟨(xm i).1 + c.1, by omega⟩ q
              (by show (xm i).1 ≤ (xm i).1 + a.1; omega)
              (by show (xm i).1 + c.1 ≤ (ym i).1; have := c.2; omega) hdt'
            dsimp only at hle; have := c.2; omega
          · have hbij : ∑ t ∈ Finset.univ.filter (fun t : Fin len => 1 ≤ t.1),
                fwdSlice d (xm i).1 len hlen_bd t = ∑ k ∈ I_C i, d k := by
              refine Finset.sum_nbij (fun t => ⟨(xm i).1 + t.1, by omega⟩) ?_ ?_ ?_ ?_
              · intro t ht; simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                have := t.2; omega
              · intro t₁ _ t₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
              · intro k hk; simp only [I_C, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                exact ⟨⟨k.1 - (xm i).1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩),
                  Fin.ext (by dsimp; omega)⟩
              · intro _ _; rfl
            rw [hbij]; have hC := hCi_holds i; unfold ConstraintHolds at hC; rwa [add_zero, (hjm_spec i).1] at hC
        exact (hd.2.2.1 (xm i).1 len hlen_bd hL_all).1 hproh

/-- Concrete non-vacuity witness for `pilatte_lemma_12_14`:
for `P = {5, 7}`, `d = ![5, 7, 5]` has minimal divisibility triple `(0, 2, 5)` and `q = 7 ∣ d 1`
satisfies `5 ∤ ∑_{0 < k < 2, 7 ∣ d k} d k = 7`. -/
example :
    let d : Fin 3 → ℤ := ![5, 7, 5]
    ∃ (hy1 : (2 : Fin 3).1 - 1 < 3) (q : ℕ),
      (0 : Fin 3).1 < (2 : Fin 3).1 - 1 ∧ Nat.Prime q ∧ ¬ (5 ∣ (d ⟨(2 : Fin 3).1 - 1, hy1⟩).natAbs) ∧
      q ∣ (d ⟨(2 : Fin 3).1 - 1, hy1⟩).natAbs ∧
      ¬ ((5 : ℤ) ∣ ∑ k ∈ Finset.univ.filter (fun k : Fin 3 =>
        (0 : Fin 3).1 < k.1 ∧ k.1 < (2 : Fin 3).1 ∧ q ∣ (d k).natAbs), d k) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({5, 7} : Finset ℕ)) 4 8 1 := by
    refine ⟨fun _ p hp => ?_, fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
      fun _ => by simp; norm_num⟩
    simp at hp; rcases hp with rfl | rfl <;> exact ⟨by decide, by norm_num, by norm_num⟩
  have hmem : ∀ i : Fin 3, (![(5 : ℤ), 7, 5] i) ∈ signedPrimeProducts (J' := 1) (fun _ => {5, 7}) := by
    intro i; fin_cases i
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 5, fun _ => by simp, by simp⟩
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 7, fun _ => by simp, by simp⟩
    · rw [mem_signedPrimeProducts_iff, mem_primeProducts_iff]; exact ⟨fun _ => 5, fun _ => by simp, by simp⟩
  have hd : InRedRSL (J' := 1) (fun _ => {5, 7}) 0 ∅ ∅ ![5, 7, 5] :=
    ⟨hmem, fun i hi => by fin_cases i <;> decide +revert,
     fun _ _ _ _ => ⟨fun h => by have := h.2.2.1; have := h.2.2.2.1; omega,
       fun h => by have := h.2.2.1; have := h.2.2.2.1; omega⟩,
     Finset.disjoint_empty_left _, fun _ h => False.elim (Finset.notMem_empty _ h),
     fun _ _ _ h => False.elim (Finset.notMem_empty _ h)⟩
  have hmin : IsMinDivTriple (J' := 1) (fun _ => {5, 7}) ![5, 7, 5] 0 2 5 :=
    ⟨⟨by decide, by decide, by decide, by decide, 1, by decide, by decide, by decide⟩,
     fun a b q _ _ hq => by
       obtain ⟨_, _, _, _, k, hak, hkb, _⟩ := hq
       have : a.1 < k.1 := hak; have : k.1 < b.1 := hkb; omega⟩
  exact pilatte_lemma_12_14 hP (by norm_num) hd hmin

end

end BallotBessel.PilatteTrace
