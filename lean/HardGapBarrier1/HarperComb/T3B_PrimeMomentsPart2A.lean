/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart1B

/-!
# Track 3B — Prime-Block Multinomial Identity & Multiplicative Algebra (`T3B_PrimeMomentsPart2A`)

Pure-Mathlib multiplicative algebra for Harper's holomorphic Dirichlet-polynomial blocks (`BFM` eq. (2.6)):
1. `isSmoothOn`, `multNu`, `multPow`, and prime-power recursions (`multNu_prime_mul`,
   `multNu_prime_pow_mul_le`, `multPow_prime_pow_mul`, coprime multiplicativity).
2. `prime_sum_pow_eq_factorial_mul_sum` (`(∑_{p ∈ P} f p)^d = d! ∑_{P-smooth, Ω(n)=d} multPow f n * multNu n`)
   and its real specialization `prime_sum_pow_eq_factorial_mul_sum_real`.
3. `multPow_mul_cpow` (`multPow (fun p => c p * p^{-s}) n = multPow c n * n^{-s}`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset

namespace HardGapBarrier1.HarperComb

noncomputable section

/-- `n ≥ 1` has all its prime factors in `P`. -/
def isSmoothOn (P : Finset ℕ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ∈ P

/-- Multiplicative factorial weight `ν(n) = ∏_{p | n} 1 / (v_p(n)!)`. -/
def multNu (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 : ℝ) / (Nat.factorial (n.factorization p) : ℝ)

/-- Completely multiplicative extension `∏_{p | n} c(p)^{v_p(n)}`. -/
def multPow (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ p ∈ n.primeFactors, c p ^ (n.factorization p)

lemma isSmoothOn_one (P : Finset ℕ) : isSmoothOn P 1 :=
  ⟨le_rfl, by simp⟩

lemma isSmoothOn_prime_mul {P : Finset ℕ} {p n : ℕ} (hp : Nat.Prime p) (hpP : p ∈ P)
    (hn : isSmoothOn P n) : isSmoothOn P (p * n) := by
  have hn1 : 1 ≤ n := hn.1
  refine ⟨by nlinarith [hp.pos, hn1], fun q hq => ?_⟩
  rw [Nat.primeFactors_mul hp.ne_zero (by omega : n ≠ 0), Finset.mem_union, hp.primeFactors,
    Finset.mem_singleton] at hq
  rcases hq with rfl | hqn
  · exact hpP
  · exact hn.2 q hqn

lemma isSmoothOn_mul {P₁ P₂ : Finset ℕ} {m n : ℕ} (hm : isSmoothOn P₁ m) (hn : isSmoothOn P₂ n) :
    isSmoothOn (P₁ ∪ P₂) (m * n) := by
  have hm1 : 1 ≤ m := hm.1
  have hn1 : 1 ≤ n := hn.1
  refine ⟨by nlinarith, fun q hq => ?_⟩
  rw [Nat.primeFactors_mul (by omega : m ≠ 0) (by omega : n ≠ 0), Finset.mem_union] at hq
  rw [Finset.mem_union]
  rcases hq with h1 | h2
  · exact Or.inl (hm.2 q h1)
  · exact Or.inr (hn.2 q h2)

lemma multNu_one : multNu 1 = 1 := by simp [multNu]
lemma multPow_one (c : ℕ → ℂ) : multPow c 1 = 1 := by simp [multPow]

lemma multNu_pos (n : ℕ) : 0 < multNu n :=
  Finset.prod_pos fun p _ => div_pos one_pos (by exact_mod_cast Nat.factorial_pos _)

lemma multNu_le_one (n : ℕ) : multNu n ≤ 1 := by
  unfold multNu
  induction n.primeFactors using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have h1 : (1 : ℝ) / (Nat.factorial (n.factorization p) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos (n.factorization p)) (by positivity)
    have hnn : 0 ≤ ∏ q ∈ s, (1 : ℝ) / (Nat.factorial (n.factorization q) : ℝ) :=
      Finset.prod_nonneg fun _ _ => by positivity
    nlinarith

lemma primeFactorsList_length_eq_sum_factorization {n : ℕ} :
    n.primeFactorsList.length = ∑ p ∈ n.primeFactors, n.factorization p := by
  have hgen : ∀ l : List ℕ, l.length = ∑ p ∈ l.toFinset, l.count p := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases ha : a ∈ l
      · have hto : (a :: l).toFinset = l.toFinset := by
          ext x; simp only [List.mem_toFinset, List.mem_cons]; exact ⟨fun h => h.elim (fun h => h ▸ ha) id, Or.inr⟩
        rw [List.length_cons, ih, hto]
        have hmem : a ∈ l.toFinset := List.mem_toFinset.mpr ha
        rw [← Finset.add_sum_erase _ (fun p => (a :: l).count p) hmem,
          ← Finset.add_sum_erase _ (fun p => l.count p) hmem]
        have hrest : ∑ x ∈ l.toFinset.erase a, (a :: l).count x = ∑ x ∈ l.toFinset.erase a, l.count x :=
          Finset.sum_congr rfl fun x hx => List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hx))
        rw [hrest, List.count_cons_self]; omega
      · have hnot : a ∉ l.toFinset := by simpa [List.mem_toFinset] using ha
        rw [List.length_cons, ih, List.toFinset_cons, Finset.sum_insert hnot, List.count_cons_self,
          List.count_eq_zero.mpr ha]
        have hrest : ∑ x ∈ l.toFinset, (a :: l).count x = ∑ x ∈ l.toFinset, l.count x :=
          Finset.sum_congr rfl fun x hx =>
            List.count_cons_of_ne (fun (h : a = x) => hnot (h ▸ hx))
        rw [hrest]; omega
  rw [hgen n.primeFactorsList]
  have hpf : n.primeFactors = n.primeFactorsList.toFinset := rfl
  rw [hpf]
  refine Finset.sum_congr rfl fun p _ => Nat.primeFactorsList_count_eq (n := n) (p := p)

/-- Key factorial step: `multNu n = ((p * n).factorization p) * multNu (p * n)` for prime `p` and `n ≥ 1`. -/
lemma multNu_prime_mul {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    multNu n = ((p * n).factorization p : ℝ) * multNu (p * n) := by
  have hn0 : n ≠ 0 := by omega
  have hpf : (p * n).primeFactors = insert p n.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hn0, hp.primeFactors, Finset.singleton_union]
  have hfac_p : (p * n).factorization p = n.factorization p + 1 := by
    rw [Nat.factorization_mul hp.ne_zero hn0, Finsupp.add_apply, hp.factorization_self]; omega
  have hfac_ne : ∀ q, q ≠ p → (p * n).factorization q = n.factorization q := fun q hqp => by
    rw [Nat.factorization_mul hp.ne_zero hn0, Finsupp.add_apply, hp.factorization,
      Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h.symm hqp), zero_add]
  unfold multNu; rw [hpf]
  by_cases hp_in : p ∈ n.primeFactors
  · rw [Finset.insert_eq_of_mem hp_in, ← Finset.mul_prod_erase _ _ hp_in,
      ← Finset.mul_prod_erase n.primeFactors _ hp_in]
    have hrest : ∏ q ∈ n.primeFactors.erase p, (1 : ℝ) / (Nat.factorial ((p * n).factorization q) : ℝ) =
        ∏ q ∈ n.primeFactors.erase p, (1 : ℝ) / (Nat.factorial (n.factorization q) : ℝ) :=
      Finset.prod_congr rfl fun q hq => by rw [hfac_ne q (Finset.ne_of_mem_erase hq)]
    rw [hrest, hfac_p, Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((n.factorization p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h1]
  · rw [Finset.prod_insert hp_in]
    have hfac0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hdvd; exact hp_in (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩))
    have hrest : ∏ q ∈ n.primeFactors, (1 : ℝ) / (Nat.factorial ((p * n).factorization q) : ℝ) =
        ∏ q ∈ n.primeFactors, (1 : ℝ) / (Nat.factorial (n.factorization q) : ℝ) :=
      Finset.prod_congr rfl fun q hq => by rw [hfac_ne q (fun h => hp_in (h ▸ hq))]
    rw [hrest, hfac_p, hfac0]; simp

/-- Complete multiplicativity of `multPow c` at a prime `p`: `multPow c (p * n) = c p * multPow c n`. -/
lemma multPow_prime_mul (c : ℕ → ℂ) {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    multPow c (p * n) = c p * multPow c n := by
  have hn0 : n ≠ 0 := by omega
  have hpf : (p * n).primeFactors = insert p n.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hn0, hp.primeFactors, Finset.singleton_union]
  have hfac_p : (p * n).factorization p = n.factorization p + 1 := by
    rw [Nat.factorization_mul hp.ne_zero hn0, Finsupp.add_apply, hp.factorization_self]; omega
  have hfac_ne : ∀ q, q ≠ p → (p * n).factorization q = n.factorization q := fun q hqp => by
    rw [Nat.factorization_mul hp.ne_zero hn0, Finsupp.add_apply, hp.factorization,
      Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h.symm hqp), zero_add]
  unfold multPow; rw [hpf]
  by_cases hp_in : p ∈ n.primeFactors
  · rw [Finset.insert_eq_of_mem hp_in, ← Finset.mul_prod_erase _ _ hp_in,
      ← Finset.mul_prod_erase n.primeFactors _ hp_in]
    have hrest : ∏ q ∈ n.primeFactors.erase p, c q ^ ((p * n).factorization q) =
        ∏ q ∈ n.primeFactors.erase p, c q ^ (n.factorization q) :=
      Finset.prod_congr rfl fun q hq => by rw [hfac_ne q (Finset.ne_of_mem_erase hq)]
    rw [hrest, hfac_p, pow_succ']; ring
  · rw [Finset.prod_insert hp_in]
    have hfac0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hdvd; exact hp_in (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩))
    have hrest : ∏ q ∈ n.primeFactors, c q ^ ((p * n).factorization q) =
        ∏ q ∈ n.primeFactors, c q ^ (n.factorization q) :=
      Finset.prod_congr rfl fun q hq => by rw [hfac_ne q (fun h => hp_in (h ▸ hq))]
    rw [hrest, hfac_p, hfac0, zero_add, pow_one]

/-- Prime-power recursion for `multPow`: `multPow c (p^r * n) = c p ^ r * multPow c n`. -/
lemma multPow_prime_pow_mul (c : ℕ → ℂ) {p r n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    multPow c (p ^ r * n) = c p ^ r * multPow c n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, multPow_prime_mul c hp (by nlinarith [pow_pos hp.pos r, hn]), ih, pow_succ']
    ring

/-- Prime-power recursion for `multNu`: `multNu (p^r * n) ≤ (1 / r!) * multNu n`. -/
lemma multNu_prime_pow_mul_le {p r n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    multNu (p ^ r * n) ≤ (1 / (Nat.factorial r : ℝ)) * multNu n := by
  have hn0 : n ≠ 0 := by omega
  have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hpf : (p ^ r * n).primeFactors = insert p n.primeFactors := by
    rw [Nat.primeFactors_mul hpr0 hn0, Nat.primeFactors_pow p hr0, hp.primeFactors, Finset.singleton_union]
  have hfac_p : (p ^ r * n).factorization p = n.factorization p + r := by
    rw [Nat.factorization_mul hpr0 hn0, Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same]; omega
  have hfac_ne : ∀ q, q ≠ p → (p ^ r * n).factorization q = n.factorization q := fun q hqp => by
    rw [Nat.factorization_mul hpr0 hn0, Finsupp.add_apply, hp.factorization_pow,
      Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h.symm hqp), zero_add]
  unfold multNu; rw [hpf]
  by_cases hp_in : p ∈ n.primeFactors
  · rw [Finset.insert_eq_of_mem hp_in, ← Finset.mul_prod_erase _ _ hp_in,
      ← Finset.mul_prod_erase n.primeFactors _ hp_in]
    have hrest : ∏ q ∈ n.primeFactors.erase p, (1 : ℝ) / (Nat.factorial ((p ^ r * n).factorization q) : ℝ) =
        ∏ q ∈ n.primeFactors.erase p, (1 : ℝ) / (Nat.factorial (n.factorization q) : ℝ) :=
      Finset.prod_congr rfl fun q hq => by rw [hfac_ne q (Finset.ne_of_mem_erase hq)]
    rw [hrest, hfac_p, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
    have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add (n.factorization p) r
    have hle : (Nat.factorial (n.factorization p) : ℝ) * (Nat.factorial r : ℝ) ≤
        (Nat.factorial (n.factorization p + r) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hdvd
    rw [one_div_mul_one_div, mul_comm (Nat.factorial r : ℝ)]
    exact one_div_le_one_div_of_le (by positivity) hle
  · rw [Finset.prod_insert hp_in]
    have hfac0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hdvd; exact hp_in (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩))
    have hrest : ∏ q ∈ n.primeFactors, (1 : ℝ) / (Nat.factorial ((p ^ r * n).factorization q) : ℝ) =
        ∏ q ∈ n.primeFactors, (1 : ℝ) / (Nat.factorial (n.factorization q) : ℝ) :=
      Finset.prod_congr rfl fun q hq => by rw [hfac_ne q (fun h => hp_in (h ▸ hq))]
    rw [hrest, hfac_p, hfac0, zero_add]

lemma multNu_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    multNu (m * n) = multNu m * multNu n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hdisj : Disjoint m.primeFactors n.primeFactors := Nat.Coprime.disjoint_primeFactors hcop
  unfold multNu
  rw [Nat.primeFactors_mul hm0 hn0, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ n.primeFactors := Finset.disjoint_left.mp hdisj hp
    have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn0⟩))
    rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, h0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp hdisj hp
    have h0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm0⟩))
    rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, h0, zero_add]

lemma multPow_mul_of_coprime (c : ℕ → ℂ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    multPow c (m * n) = multPow c m * multPow c n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hdisj : Disjoint m.primeFactors n.primeFactors := Nat.Coprime.disjoint_primeFactors hcop
  unfold multPow
  rw [Nat.primeFactors_mul hm0 hn0, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ n.primeFactors := Finset.disjoint_left.mp hdisj hp
    have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn0⟩))
    rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, h0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp hdisj hp
    have h0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm0⟩))
    rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, h0, zero_add]

/-- **Prime Multinomial Identity (`BFM` Eq. (2.6)):**
For any finite set of primes `P`, `f : ℕ → ℂ`, `d : ℕ`, and `X` bounding all `P`-smooth `n` of
degree `Ω(n) ≤ d`:
`(∑_{p ∈ P} f p) ^ d = d! * ∑_{n ≤ X, P-smooth, Ω(n) = d} multPow f n * multNu n`. -/
theorem prime_sum_pow_eq_factorial_mul_sum {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (f : ℕ → ℂ) : ∀ (d X : ℕ),
    (∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ d → n ≤ X) →
    (∑ p ∈ P, f p) ^ d =
      (Nat.factorial d : ℂ) *
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = d),
          multPow f n * (multNu n : ℂ) := by
  intro d
  induction d with
  | zero =>
    intro X hX
    have h1X : 1 ≤ X := hX 1 (isSmoothOn_one P) (by simp)
    have hfilt : (Finset.Icc 1 X).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = 0) = {1} := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hn1, _⟩, _, hlen⟩
        have he := List.eq_nil_of_length_eq_zero hlen
        have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
        rw [he, List.prod_nil] at hprod; exact hprod.symm
      · rintro rfl; exact ⟨⟨le_rfl, h1X⟩, isSmoothOn_one P, by simp⟩
    rw [hfilt]; simp [multPow_one, multNu_one]
  | succ d ih =>
    intro X hX
    have ih' := ih X (fun n hn hlen => hX n hn (by omega))
    set Sd := (Finset.Icc 1 X).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = d)
    set Sd1 := (Finset.Icc 1 X).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = d + 1)
    rw [pow_succ', ih']
    have hmul : (∑ p ∈ P, f p) * ((Nat.factorial d : ℂ) * ∑ n ∈ Sd, multPow f n * (multNu n : ℂ)) =
        (Nat.factorial d : ℂ) * ∑ x ∈ P ×ˢ Sd, f x.1 * (multPow f x.2 * (multNu x.2 : ℂ)) := by
      rw [mul_left_comm, Finset.sum_mul, Finset.sum_product]
      congr 1; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    rw [hmul, Nat.factorial_succ, Nat.cast_mul, mul_comm ((d + 1 : ℕ) : ℂ), mul_assoc]
    congr 1
    have hmaps : ∀ x ∈ P ×ˢ Sd, x.1 * x.2 ∈ Sd1 := fun x hx => by
      obtain ⟨hpP, hnSd⟩ := Finset.mem_product.mp hx
      obtain ⟨_, hn_sm, hn_len⟩ := Finset.mem_filter.mp hnSd
      have hp := hP x.1 hpP
      have hx2_1 : 1 ≤ x.2 := hn_sm.1
      have hsm : isSmoothOn P (x.1 * x.2) := isSmoothOn_prime_mul hp hpP hn_sm
      have hlen : (x.1 * x.2).primeFactorsList.length = d + 1 := by
        have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero (by omega : x.2 ≠ 0)
        have hlen_p : x.1.primeFactorsList.length = 1 := by rw [Nat.primeFactorsList_prime hp]; rfl
        simpa [List.length_append, hlen_p, hn_len, add_comm] using hperm.length_eq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsm.1, hX _ hsm hlen.le⟩, hsm, hlen⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hmIcc, hm_sm, hm_len⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := hm_sm.1
    have hm0 : m ≠ 0 := by omega
    have hfib : ∑ x ∈ (P ×ˢ Sd).filter (fun x => x.1 * x.2 = m),
        f x.1 * (multPow f x.2 * (multNu x.2 : ℂ)) =
        ∑ p ∈ m.primeFactors, (m.factorization p : ℂ) * (multPow f m * (multNu m : ℂ)) := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxPS, heq⟩ := Finset.mem_filter.mp hx
        have hp := hP x.1 (Finset.mem_product.mp hxPS).1
        exact Nat.mem_primeFactors.mpr ⟨hp, ⟨x.2, heq.symm⟩, hm0⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        obtain ⟨hx₁PS, heq₁⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨hx₂PS, heq₂⟩ := Finset.mem_filter.mp hx₂
        have hp1 := hP x₁.1 (Finset.mem_product.mp hx₁PS).1
        have h2 : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hp1.pos (by rw [heq₁, ← heq₂, heq])
        exact Prod.ext heq h2
      · intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        have hpP : p ∈ P := hm_sm.2 p hp
        set n := m / p
        have hpn : p * n = m := Nat.mul_div_cancel' hdvd
        have hn1 : 1 ≤ n := by
          by_contra hlt
          have hn0' : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (not_le.mp hlt))
          rw [hn0', mul_zero] at hpn; exact hm0 hpn.symm
        have hn0' : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
        have hn_sm : isSmoothOn P n := ⟨hn1, fun q hq => hm_sm.2 q (by
          rw [← hpn, Nat.primeFactors_mul hpr.ne_zero hn0']; exact Finset.mem_union_right _ hq)⟩
        have hn_len : n.primeFactorsList.length = d := by
          have hperm := Nat.perm_primeFactorsList_mul hpr.ne_zero hn0'
          have hlen_p : p.primeFactorsList.length = 1 := by rw [Nat.primeFactorsList_prime hpr]; rfl
          have hmul_len : m.primeFactorsList.length = 1 + n.primeFactorsList.length := by
            rw [← hpn]; simpa [List.length_append, hlen_p] using hperm.length_eq
          omega
        have hnSd : n ∈ Sd := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hX n hn_sm (by omega)⟩, hn_sm, hn_len⟩
        exact ⟨(p, n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpP, hnSd⟩, hpn⟩, rfl⟩
      · intro x hx
        obtain ⟨hxPS, heq⟩ := Finset.mem_filter.mp hx
        obtain ⟨hpP, hnSd⟩ := Finset.mem_product.mp hxPS
        have hp := hP x.1 hpP
        have hn1 : 1 ≤ x.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnSd).1).1
        have hmp := multPow_prime_mul f hp hn1
        have hmn := multNu_prime_mul hp hn1
        rw [heq] at hmp hmn
        have hmn_c : (multNu x.2 : ℂ) = ((m.factorization x.1 : ℕ) : ℂ) * (multNu m : ℂ) := by
          exact_mod_cast hmn
        rw [hmn_c]
        calc f x.1 * (multPow f x.2 * (((m.factorization x.1 : ℕ) : ℂ) * (multNu m : ℂ)))
            = ((m.factorization x.1 : ℕ) : ℂ) * ((f x.1 * multPow f x.2) * (multNu m : ℂ)) := by ring
          _ = ((m.factorization x.1 : ℕ) : ℂ) * (multPow f m * (multNu m : ℂ)) := by rw [hmp]
    rw [hfib, ← Finset.sum_mul]
    congr 1
    have hsum_nat := primeFactorsList_length_eq_sum_factorization (n := m)
    rw [hm_len] at hsum_nat
    exact_mod_cast hsum_nat.symm

/-- Real-valued corollary of `prime_sum_pow_eq_factorial_mul_sum` for `g : ℕ → ℝ`. -/
lemma prime_sum_pow_eq_factorial_mul_sum_real {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (g : ℕ → ℝ) (d X : ℕ)
    (hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ d → n ≤ X) :
    (∑ p ∈ P, g p) ^ d =
      (Nat.factorial d : ℝ) *
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = d),
          (∏ p ∈ n.primeFactors, g p ^ (n.factorization p)) * multNu n := by
  have hc := prime_sum_pow_eq_factorial_mul_sum hP (fun p => (g p : ℂ)) d X hX
  have hre := congrArg Complex.re hc
  have hlhs : ((∑ p ∈ P, (g p : ℂ)) ^ d).re = (∑ p ∈ P, g p) ^ d := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hmp : ∀ n : ℕ, multPow (fun p => (g p : ℂ)) n =
      ((∏ p ∈ n.primeFactors, g p ^ (n.factorization p) : ℝ) : ℂ) := fun n => by
    unfold multPow; push_cast; rfl
  simp_rw [hmp, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

/-- Multiplicativity of `n^{-s}` for positive integers: `((a * b : ℕ) : ℂ) ^ (-s) = a^{-s} * b^{-s}`. -/
lemma natCast_mul_cpow {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℂ) :
    ((a * b : ℕ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    Complex.mul_cpow_ofReal_nonneg ha_pos.le hb_pos.le]

/-- `n^{-s}` is completely multiplicative in `n ≥ 1`:
`multPow (fun p => c p * p^{-s}) n = multPow c n * n^{-s}`. -/
lemma multPow_mul_cpow (c : ℕ → ℂ) (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    multPow (fun p => c p * (p : ℂ) ^ (-s)) n = multPow c n * (n : ℂ) ^ (-s) := by
  have hn0 : n ≠ 0 := by omega
  unfold multPow
  simp only [mul_pow, Finset.prod_mul_distrib]
  congr 1
  have hpow_nat : ∀ a e : ℕ, 1 ≤ a → ((a : ℂ) ^ (-s)) ^ e = ((a ^ e : ℕ) : ℂ) ^ (-s) := fun a e ha => by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, ih, pow_succ, natCast_mul_cpow (one_le_pow₀ ha) ha (-s)]
  have hprod_cpow : ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, 1 ≤ p) →
      ∏ p ∈ S, ((p : ℂ) ^ (-s)) ^ (e p) = ((∏ p ∈ S, p ^ (e p) : ℕ) : ℂ) ^ (-s) := by
    intro S e hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hpS ih =>
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
        ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)),
        hpow_nat p (e p) (hS p (Finset.mem_insert_self p S))]
      have h1 : 1 ≤ p ^ (e p) := one_le_pow₀ (hS p (Finset.mem_insert_self p S))
      have h2 : 1 ≤ ∏ q ∈ S, q ^ (e q) :=
        Finset.one_le_prod fun q hq => one_le_pow₀ (hS q (Finset.mem_insert_of_mem hq))
      rw [← natCast_mul_cpow h1 h2 (-s)]
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    simpa [Finsupp.prod, Nat.support_factorization] using h
  rw [hprod_cpow n.primeFactors (fun p => n.factorization p)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos), hprod_eq]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `prime_sum_pow_eq_factorial_mul_sum` on `P = {2, 3}`, `d = 2`, `X = 9`. -/
example :
    (∑ _p ∈ ({2, 3} : Finset ℕ), (1 : ℂ)) ^ 2 =
      (Nat.factorial 2 : ℂ) *
        ∑ n ∈ (Finset.Icc 1 9).filter (fun n => isSmoothOn {2, 3} n ∧ n.primeFactorsList.length = 2),
          multPow (fun _ => 1) n * (multNu n : ℂ) := by
  refine prime_sum_pow_eq_factorial_mul_sum ?_ (fun _ => 1) 2 9 ?_
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  · intro n hn hlen
    have hn1 : 1 ≤ n := hn.1
    have hn0 : n ≠ 0 := by omega
    have hprod := Nat.prod_primeFactorsList hn0
    have hlist : ∀ l : List ℕ, (∀ p ∈ l, p ≤ 3) → l.prod ≤ 3 ^ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.prod_cons, List.length_cons, pow_succ']
        exact Nat.mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (by simp [hp]))
    have hmem : ∀ p ∈ n.primeFactorsList, p ≤ 3 := fun p hp => by
      have hp' : p ∈ ({2, 3} : Finset ℕ) := hn.2 p (List.mem_toFinset.mpr hp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp'; omega
    have hle := hlist n.primeFactorsList hmem
    rw [hprod] at hle
    exact hle.trans (Nat.pow_le_pow_right (by norm_num) hlen)

end HardGapBarrier1.HarperComb
