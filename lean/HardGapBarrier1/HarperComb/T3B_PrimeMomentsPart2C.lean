/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart2B

/-!
# Track 3B — Prime-Power Recursions & Coprime Dirichlet Convolution (`T3B_PrimeMomentsPart2C`)

Pure-Mathlib prime-power shift recursions and coprime Dirichlet convolution for Harper's
block polynomials:
1. `blockExpCoeff_prime_pow_rec`, `blockHomCoeff_prime_pow_zero`, `sqHomCoeff_homogeneous`,
   `sqHomCoeff_prime_pow_zero`.
2. `dirichletConv`, `dirichletConv_mul_of_disjoint`, `dirichletPolyAt_dirichletConv`,
   `dirichletPolyDiag_dirichletConv`, and `dirichletConv_prime_pow_rec`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1.LandauGonek

namespace HardGapBarrier1.HarperComb

noncomputable section

/-- `blockExpCoeff P k R c` satisfies the Harper prime-power recursion for `k ≥ 0` and `‖c p‖ ≤ 1`. -/
theorem blockExpCoeff_prime_pow_rec {P : Finset ℕ} {k : ℝ} (hk : 0 ≤ k) (R : ℕ) {c : ℕ → ℂ}
    (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) :
    ∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → blockExpCoeff P k R c n ≠ 0 →
      ‖blockExpCoeff P k R c (p ^ r * n)‖ ≤ k ^ r / (Nat.factorial r : ℝ) * ‖blockExpCoeff P k R c n‖ := by
  intro p r n hp hr hn han
  by_cases hcond : isSmoothOn P (p ^ r * n) ∧ (p ^ r * n).primeFactorsList.length ≤ R
  · have hcond_n : isSmoothOn P n ∧ n.primeFactorsList.length ≤ R := by
      by_contra hnot; apply han; unfold blockExpCoeff; simp [hnot]
    have hpP : p ∈ P := hcond.1.2 p (Nat.mem_primeFactors.mpr
      ⟨hp, dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) n, by nlinarith [pow_pos hp.pos r, hn]⟩)
    have hlen_mul : (p ^ r * n).primeFactorsList.length = r + n.primeFactorsList.length := by
      have hperm := Nat.perm_primeFactorsList_mul (pow_ne_zero r hp.ne_zero) (by omega : n ≠ 0)
      have hpr_len : (p ^ r).primeFactorsList.length = r := by
        rw [primeFactorsList_length_eq_sum_factorization,
          Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.sum_singleton, hp.factorization_pow]
        simp
      simpa [List.length_append, hpr_len] using hperm.length_eq
    unfold blockExpCoeff
    simp only [hcond, hcond_n, and_self, ↓reduceIte]
    rw [hlen_mul, pow_add, multPow_prime_pow_mul c hp hn]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk,
      Real.norm_of_nonneg (multNu_pos _).le]
    have hcp : ‖c p‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg _) (hc p hpP)
    have hnu := multNu_prime_pow_mul_le (r := r) hp hn
    calc k ^ r * k ^ n.primeFactorsList.length * (‖c p‖ ^ r * ‖multPow c n‖) * multNu (p ^ r * n)
        ≤ k ^ r * k ^ n.primeFactorsList.length * (1 * ‖multPow c n‖) * ((1 / (Nat.factorial r : ℝ)) * multNu n) := by
          apply mul_le_mul
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hcp (norm_nonneg _)
          · exact hnu
          · exact (multNu_pos _).le
          · positivity
      _ = k ^ r / (Nat.factorial r : ℝ) * (k ^ n.primeFactorsList.length * ‖multPow c n‖ * multNu n) := by ring
  · unfold blockExpCoeff; simp only [hcond, ↓reduceIte, norm_zero]; positivity

/-- `blockHomCoeff P m c` vanishes at `p^r * n` (`r ≥ 1`) whenever `blockHomCoeff P m c n ≠ 0`. -/
lemma blockHomCoeff_prime_pow_zero {P : Finset ℕ} {m : ℕ} {c : ℕ → ℂ} :
    ∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → blockHomCoeff P m c n ≠ 0 →
      blockHomCoeff P m c (p ^ r * n) = 0 := by
  intro p r n hp hr hn han
  have hcond_n : isSmoothOn P n ∧ n.primeFactorsList.length = m := by
    by_contra hnot; apply han; unfold blockHomCoeff; simp [hnot]
  have hlen : (p ^ r * n).primeFactorsList.length = r + m := by
    have hperm := Nat.perm_primeFactorsList_mul (pow_ne_zero r hp.ne_zero) (by omega : n ≠ 0)
    have hpr_len : (p ^ r).primeFactorsList.length = r := by
      rw [primeFactorsList_length_eq_sum_factorization,
        Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.sum_singleton, hp.factorization_pow]
      simp
    simpa [List.length_append, hpr_len, hcond_n.2] using hperm.length_eq
  unfold blockHomCoeff
  have hne : ¬(isSmoothOn P (p ^ r * n) ∧ (p ^ r * n).primeFactorsList.length = m) := fun h => by omega
  simp [hne]

/-- `sqHomCoeff P m c` is homogeneous of degree `2 * m` (`Ω(n) = 2 * m`). -/
lemma sqHomCoeff_homogeneous {P : Finset ℕ} {m : ℕ} {c : ℕ → ℂ} :
    ∀ n : ℕ, n.primeFactorsList.length ≠ 2 * m → sqHomCoeff P m c n = 0 := by
  intro n hne
  unfold sqHomCoeff
  have hnot : ¬∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = m := by
    rintro ⟨q, rfl, hsm, hlen⟩
    have hq1 : 1 ≤ q := hsm.1
    have hq0 : q ≠ 0 := by omega
    have hperm := Nat.perm_primeFactorsList_mul hq0 hq0
    have hsq : (q ^ 2).primeFactorsList.length = 2 * m := by
      rw [sq]; simpa [List.length_append, hlen, two_mul] using hperm.length_eq
    exact hne hsq
  simp [hnot]

/-- `sqHomCoeff P m c` vanishes at `p^r * n` (`r ≥ 1`) whenever `sqHomCoeff P m c n ≠ 0`. -/
lemma sqHomCoeff_prime_pow_zero {P : Finset ℕ} {m : ℕ} {c : ℕ → ℂ} :
    ∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → sqHomCoeff P m c n ≠ 0 →
      sqHomCoeff P m c (p ^ r * n) = 0 := by
  intro p r n hp hr hn han
  have hlen_n : n.primeFactorsList.length = 2 * m := by
    by_contra hne; exact han (sqHomCoeff_homogeneous n hne)
  have hlen_mul : (p ^ r * n).primeFactorsList.length = r + 2 * m := by
    have hperm := Nat.perm_primeFactorsList_mul (pow_ne_zero r hp.ne_zero) (by omega : n ≠ 0)
    have hpr_len : (p ^ r).primeFactorsList.length = r := by
      rw [primeFactorsList_length_eq_sum_factorization,
        Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.sum_singleton, hp.factorization_pow]
      simp
    simpa [List.length_append, hpr_len, hlen_n] using hperm.length_eq
  exact sqHomCoeff_homogeneous (p ^ r * n) (by omega)

/-- Dirichlet convolution `(a * b)(n) = ∑_{d | n} a(d) * b(n / d)`. -/
def dirichletConv (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, a d * b (n / d)

/-- Unique coprime factorization for disjoint prime sets: `dirichletConv a b (n₁ * n₂) = a n₁ * b n₂`. -/
lemma dirichletConv_mul_of_disjoint {P₁ P₂ : Finset ℕ} (hdisj : Disjoint P₁ P₂)
    {a b : ℕ → ℂ} (ha : ∀ n, ¬isSmoothOn P₁ n → a n = 0) (hb : ∀ n, ¬isSmoothOn P₂ n → b n = 0)
    {n₁ n₂ : ℕ} (hn₁ : isSmoothOn P₁ n₁) (hn₂ : isSmoothOn P₂ n₂) :
    dirichletConv a b (n₁ * n₂) = a n₁ * b n₂ := by
  have hn₁1 : 1 ≤ n₁ := hn₁.1
  have hn₂1 : 1 ≤ n₂ := hn₂.1
  unfold dirichletConv
  have hn1_mem : n₁ ∈ (n₁ * n₂).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right n₁ n₂, by nlinarith⟩
  rw [Finset.sum_eq_single n₁]
  · rw [Nat.mul_div_cancel_left n₂ (by omega : 0 < n₁)]
  · intro d hd hdne
    by_cases hd1 : isSmoothOn P₁ d
    · by_cases hd2 : isSmoothOn P₂ (n₁ * n₂ / d)
      · exfalso
        have hd1_1 : 1 ≤ d := hd1.1
        have hd2_1 : 1 ≤ n₁ * n₂ / d := hd2.1
        have hd_dvd : d ∣ n₁ * n₂ := (Nat.mem_divisors.mp hd).1
        have hcop_d_n2 : Nat.Coprime d n₂ := by
          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          exact Finset.disjoint_left.mp hdisj
            (hd1.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), by omega⟩))
            (hn₂.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), by omega⟩))
        have hddvd1 : d ∣ n₁ := hcop_d_n2.dvd_of_dvd_mul_right hd_dvd
        have hcop_q_n1 : Nat.Coprime (n₁ * n₂ / d) n₁ := by
          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          exact Finset.disjoint_left.mp hdisj
            (hn₁.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), by omega⟩))
            (hd2.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), by omega⟩))
        have hmul_eq : d * (n₁ * n₂ / d) = n₁ * n₂ := Nat.mul_div_cancel' hd_dvd
        have h1dvd : n₁ ∣ d := hcop_q_n1.symm.dvd_of_dvd_mul_right ⟨n₂, hmul_eq⟩
        exact hdne (Nat.dvd_antisymm hddvd1 h1dvd)
      · rw [hb _ hd2, mul_zero]
    · rw [ha _ hd1, zero_mul]
  · intro hnot; exact absurd hn1_mem hnot

/-- Product of `dirichletPolyAt` equals `dirichletPolyAt` of `dirichletConv`. -/
theorem dirichletPolyAt_dirichletConv {X₁ X₂ X : ℕ} (hX : X₁ * X₂ ≤ X)
    {a b : ℕ → ℂ} (ha : ∀ n, X₁ < n → a n = 0) (hb : ∀ n, X₂ < n → b n = 0) (s : ℂ) :
    dirichletPolyAt X (dirichletConv a b) s = dirichletPolyAt X₁ a s * dirichletPolyAt X₂ b s := by
  unfold dirichletPolyAt dirichletConv
  rw [Finset.sum_mul]
  have hexp : ∑ n₁ ∈ Finset.Icc 1 X₁, a n₁ * (n₁ : ℂ) ^ (-s) * ∑ n₂ ∈ Finset.Icc 1 X₂, b n₂ * (n₂ : ℂ) ^ (-s) =
      ∑ x ∈ Finset.Icc 1 X₁ ×ˢ Finset.Icc 1 X₂, (a x.1 * b x.2) * ((x.1 * x.2 : ℕ) : ℂ) ^ (-s) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
    rw [natCast_mul_cpow (Finset.mem_Icc.mp hn₁).1 (Finset.mem_Icc.mp hn₂).1 (-s)]; ring
  rw [hexp]
  have hmaps : ∀ x ∈ Finset.Icc 1 X₁ ×ˢ Finset.Icc 1 X₂, x.1 * x.2 ∈ Finset.Icc 1 X := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    rw [Finset.mem_Icc] at h1 h2 ⊢
    exact ⟨by nlinarith, (Nat.mul_le_mul h1.2 h2.2).trans hX⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [Finset.sum_mul]
  symm
  have hdrop : ∑ d ∈ n.divisors, a d * b (n / d) * (n : ℂ) ^ (-s) =
      ∑ d ∈ n.divisors.filter (fun d => d ≤ X₁ ∧ n / d ≤ X₂), a d * b (n / d) * (n : ℂ) ^ (-s) := by
    rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ X₁ ∧ n / d ≤ X₂)]
    have h0 : ∑ d ∈ n.divisors.filter (fun d => ¬(d ≤ X₁ ∧ n / d ≤ X₂)), a d * b (n / d) * (n : ℂ) ^ (-s) = 0 :=
      Finset.sum_eq_zero fun d hd => by
        have hnot := (Finset.mem_filter.mp hd).2
        rw [not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [ha d h1, zero_mul, zero_mul]
        · rw [hb (n / d) h2, mul_zero, zero_mul]
    rw [h0, add_zero]
  rw [hdrop]
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxP, heq⟩ := Finset.mem_filter.mp hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hxP
    rw [Finset.mem_Icc] at h1 h2
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨x.2, heq.symm⟩, by omega⟩, h1.2, ?_⟩
    rw [← heq, Nat.mul_div_cancel_left x.2 (by omega)]; exact h2.2
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨hx₁P, heq₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂P, heq₂⟩ := Finset.mem_filter.mp hx₂
    have hpos : 0 < x₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hx₁P).1).1
    exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hpos (by rw [heq₁, ← heq₂, heq]))
  · intro d hd
    obtain ⟨hd_div, hdX₁, hqX₂⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd_div
    have hdmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hq1 : 1 ≤ n / d := by
      by_contra hlt
      have hq0 : n / d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (not_le.mp hlt))
      rw [hq0, mul_zero] at hdmul; omega
    exact ⟨(d, n / d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd1, hdX₁⟩, Finset.mem_Icc.mpr ⟨hq1, hqX₂⟩⟩, hdmul⟩, rfl⟩
  · intro x hx
    obtain ⟨hxP, heq⟩ := Finset.mem_filter.mp hx
    have hpos : 0 < x.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hxP).1).1
    rw [heq, ← heq, Nat.mul_div_cancel_left x.2 hpos]

/-- Diagonal norm of coprime `dirichletConv` factors as `diag(a) * diag(b)`. -/
theorem dirichletPolyDiag_dirichletConv {P₁ P₂ : Finset ℕ} (hdisj : Disjoint P₁ P₂)
    {X₁ X₂ X : ℕ} (hX : X₁ * X₂ ≤ X) {a b : ℕ → ℂ}
    (ha_sm : ∀ n, ¬isSmoothOn P₁ n → a n = 0) (hb_sm : ∀ n, ¬isSmoothOn P₂ n → b n = 0)
    (ha_X : ∀ n, X₁ < n → a n = 0) (hb_X : ∀ n, X₂ < n → b n = 0) :
    dirichletPolyDiag X (dirichletConv a b) = dirichletPolyDiag X₁ a * dirichletPolyDiag X₂ b := by
  unfold dirichletPolyDiag
  rw [Finset.sum_mul]
  have hrhs : ∑ n₁ ∈ Finset.Icc 1 X₁, ‖a n₁‖ ^ 2 / (n₁ : ℝ) * ∑ n₂ ∈ Finset.Icc 1 X₂, ‖b n₂‖ ^ 2 / (n₂ : ℝ) =
      ∑ x ∈ (Finset.Icc 1 X₁).filter (isSmoothOn P₁) ×ˢ (Finset.Icc 1 X₂).filter (isSmoothOn P₂),
        ‖a x.1 * b x.2‖ ^ 2 / ((x.1 * x.2 : ℕ) : ℝ) := by
    have hf1 : ∑ n₁ ∈ Finset.Icc 1 X₁, ‖a n₁‖ ^ 2 / (n₁ : ℝ) * ∑ n₂ ∈ Finset.Icc 1 X₂, ‖b n₂‖ ^ 2 / (n₂ : ℝ) =
        ∑ n₁ ∈ (Finset.Icc 1 X₁).filter (isSmoothOn P₁), ‖a n₁‖ ^ 2 / (n₁ : ℝ) *
          ∑ n₂ ∈ (Finset.Icc 1 X₂).filter (isSmoothOn P₂), ‖b n₂‖ ^ 2 / (n₂ : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X₁) (isSmoothOn P₁)]
      have h0 : ∑ n₁ ∈ (Finset.Icc 1 X₁).filter (fun n => ¬isSmoothOn P₁ n),
          ‖a n₁‖ ^ 2 / (n₁ : ℝ) * ∑ n₂ ∈ Finset.Icc 1 X₂, ‖b n₂‖ ^ 2 / (n₂ : ℝ) = 0 :=
        Finset.sum_eq_zero fun n₁ hn₁ => by rw [ha_sm n₁ (Finset.mem_filter.mp hn₁).2]; simp
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X₂) (isSmoothOn P₂)]
      have h0' : ∑ n₂ ∈ (Finset.Icc 1 X₂).filter (fun n => ¬isSmoothOn P₂ n), ‖b n₂‖ ^ 2 / (n₂ : ℝ) = 0 :=
        Finset.sum_eq_zero fun n₂ hn₂ => by rw [hb_sm n₂ (Finset.mem_filter.mp hn₂).2]; simp
      rw [h0', add_zero]
    rw [hf1, Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [norm_mul, mul_pow, Nat.cast_mul]; ring
  rw [hrhs]
  set S₁ := (Finset.Icc 1 X₁).filter (isSmoothOn P₁)
  set S₂ := (Finset.Icc 1 X₂).filter (isSmoothOn P₂)
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((S₁ ×ˢ S₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx1' := Finset.mem_product.mp (Finset.mem_coe.mp hx₁)
    have hx2' := Finset.mem_product.mp (Finset.mem_coe.mp hx₂)
    have hsm11 := (Finset.mem_filter.mp hx1'.1).2
    have hsm12 := (Finset.mem_filter.mp hx1'.2).2
    have hsm21 := (Finset.mem_filter.mp hx2'.1).2
    have hsm22 := (Finset.mem_filter.mp hx2'.2).2
    have h11 : 1 ≤ x₁.1 := hsm11.1; have h12 : 1 ≤ x₁.2 := hsm12.1
    have h21 : 1 ≤ x₂.1 := hsm21.1; have h22 : 1 ≤ x₂.2 := hsm22.1
    have hcop12 : Nat.Coprime x₁.1 x₂.2 := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.disjoint_left.mp hdisj
        (hsm11.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), by omega⟩))
        (hsm22.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), by omega⟩))
    have hcop21 : Nat.Coprime x₂.1 x₁.2 := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.disjoint_left.mp hdisj
        (hsm21.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), by omega⟩))
        (hsm12.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), by omega⟩))
    have hd1 : x₁.1 ∣ x₂.1 := hcop12.dvd_of_dvd_mul_right ⟨x₁.2, heq.symm⟩
    have hd2 : x₂.1 ∣ x₁.1 := hcop21.dvd_of_dvd_mul_right ⟨x₂.2, heq⟩
    have heq1 : x₁.1 = x₂.1 := Nat.dvd_antisymm hd1 hd2
    have heq2 : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < x₁.1) (by dsimp only at heq; rw [← heq1] at heq; exact heq)
    exact Prod.ext heq1 heq2
  have himg_sub : (S₁ ×ˢ S₂).image (fun x : ℕ × ℕ => x.1 * x.2) ⊆ Finset.Icc 1 X := by
    intro n hn; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    have h1' := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
    have h2' := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1
    exact Finset.mem_Icc.mpr ⟨by nlinarith, (Nat.mul_le_mul h1'.2 h2'.2).trans hX⟩
  have hvan : ∀ n ∈ Finset.Icc 1 X, n ∉ (S₁ ×ˢ S₂).image (fun x : ℕ × ℕ => x.1 * x.2) →
      ‖dirichletConv a b n‖ ^ 2 / (n : ℝ) = 0 := fun n _ hnot => by
    have hzero : dirichletConv a b n = 0 := by
      unfold dirichletConv
      refine Finset.sum_eq_zero fun d hd => ?_
      by_cases hd_sm : isSmoothOn P₁ d
      · by_cases hq_sm : isSmoothOn P₂ (n / d)
        · by_cases hd_X : d ≤ X₁
          · by_cases hq_X : n / d ≤ X₂
            · exfalso; apply hnot
              refine Finset.mem_image.mpr ⟨(d, n / d), Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_sm.1, hd_X⟩, hd_sm⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_sm.1, hq_X⟩, hq_sm⟩⟩,
                Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1⟩
            · rw [hb_X (n / d) (not_le.mp hq_X), mul_zero]
          · rw [ha_X d (not_le.mp hd_X), zero_mul]
        · rw [hb_sm (n / d) hq_sm, mul_zero]
      · rw [ha_sm d hd_sm, zero_mul]
    rw [hzero]; simp
  set Fdiag : ℕ → ℝ := fun n => ‖dirichletConv a b n‖ ^ 2 / (n : ℝ)
  change ∑ n ∈ Finset.Icc 1 X, Fdiag n = _
  rw [← Finset.sum_subset himg_sub hvan, Finset.sum_image (f := Fdiag) hinj]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
  dsimp only [Fdiag]
  rw [dirichletConv_mul_of_disjoint hdisj ha_sm hb_sm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2]

/-- Coprime `dirichletConv` preserves smooth support `isSmoothOn (P₁ ∪ P₂)` and truncation `X₁ * X₂`. -/
lemma dirichletConv_smooth {P₁ P₂ : Finset ℕ} {a b : ℕ → ℂ}
    (ha_sm : ∀ n, ¬isSmoothOn P₁ n → a n = 0) (hb_sm : ∀ n, ¬isSmoothOn P₂ n → b n = 0) :
    ∀ n : ℕ, ¬isSmoothOn (P₁ ∪ P₂) n → dirichletConv a b n = 0 := by
  intro n hnot; unfold dirichletConv
  refine Finset.sum_eq_zero fun d hd => ?_
  by_cases h1 : isSmoothOn P₁ d
  · by_cases h2 : isSmoothOn P₂ (n / d)
    · exfalso; exact hnot (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1 ▸ isSmoothOn_mul h1 h2)
    · rw [hb_sm _ h2, mul_zero]
  · rw [ha_sm _ h1, zero_mul]

lemma dirichletConv_trunc {X₁ X₂ : ℕ} {a b : ℕ → ℂ}
    (ha_X : ∀ n, X₁ < n → a n = 0) (hb_X : ∀ n, X₂ < n → b n = 0) :
    ∀ n : ℕ, X₁ * X₂ < n → dirichletConv a b n = 0 := by
  intro n hgt; unfold dirichletConv
  refine Finset.sum_eq_zero fun d hd => ?_
  by_cases h1 : d ≤ X₁
  · by_cases h2 : n / d ≤ X₂
    · exfalso
      have hmul := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      have hle : d * (n / d) ≤ X₁ * X₂ := Nat.mul_le_mul h1 h2
      omega
    · rw [hb_X _ (not_le.mp h2), mul_zero]
  · rw [ha_X _ (not_le.mp h1), zero_mul]

/-- Coprime `dirichletConv` preserves the Harper prime-power recursion `‖a(p^r n)‖ ≤ (k^r/r!) ‖a n‖`. -/
theorem dirichletConv_prime_pow_rec {P₁ P₂ : Finset ℕ} (hdisj : Disjoint P₁ P₂)
    {k : ℝ} (hk : 0 ≤ k) {a b : ℕ → ℂ}
    (ha_sm : ∀ n, ¬isSmoothOn P₁ n → a n = 0) (hb_sm : ∀ n, ¬isSmoothOn P₂ n → b n = 0)
    (ha_rec : ∀ p r n, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 → ‖a (p ^ r * n)‖ ≤ k ^ r / (Nat.factorial r : ℝ) * ‖a n‖)
    (hb_rec : ∀ p r n, Nat.Prime p → 1 ≤ r → 1 ≤ n → b n ≠ 0 → ‖b (p ^ r * n)‖ ≤ k ^ r / (Nat.factorial r : ℝ) * ‖b n‖) :
    ∀ p r n, Nat.Prime p → 1 ≤ r → 1 ≤ n → dirichletConv a b n ≠ 0 →
      ‖dirichletConv a b (p ^ r * n)‖ ≤ k ^ r / (Nat.factorial r : ℝ) * ‖dirichletConv a b n‖ := by
  intro p r n hp hr _ hne
  have hex : ∃ n₁ n₂ : ℕ, n = n₁ * n₂ ∧ isSmoothOn P₁ n₁ ∧ isSmoothOn P₂ n₂ ∧ a n₁ ≠ 0 ∧ b n₂ ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hne; unfold dirichletConv
    refine Finset.sum_eq_zero fun d hd => ?_
    by_cases h1 : isSmoothOn P₁ d
    · by_cases h2 : isSmoothOn P₂ (n / d)
      · by_cases ha0 : a d = 0
        · rw [ha0, zero_mul]
        · rw [hnone d (n / d) (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm h1 h2 ha0, mul_zero]
      · rw [hb_sm _ h2, mul_zero]
    · rw [ha_sm _ h1, zero_mul]
  obtain ⟨n₁, n₂, rfl, hsm1, hsm2, ha1, hb2⟩ := hex
  have h11 : 1 ≤ n₁ := hsm1.1; have h22 : 1 ≤ n₂ := hsm2.1
  rw [dirichletConv_mul_of_disjoint hdisj ha_sm hb_sm hsm1 hsm2]
  by_cases hp1 : p ∈ P₁
  · have hpr1 : isSmoothOn P₁ (p ^ r * n₁) := ⟨by nlinarith [pow_pos hp.pos r], fun q hq => by
      rw [Nat.primeFactors_mul (pow_ne_zero r hp.ne_zero) (by omega), Nat.primeFactors_pow p (by omega),
        hp.primeFactors, Finset.singleton_union, Finset.mem_insert] at hq
      rcases hq with rfl | hq'; exacts [hp1, hsm1.2 q hq']⟩
    rw [← mul_assoc, dirichletConv_mul_of_disjoint hdisj ha_sm hb_sm hpr1 hsm2, norm_mul, norm_mul]
    calc ‖a (p ^ r * n₁)‖ * ‖b n₂‖
        ≤ (k ^ r / (Nat.factorial r : ℝ) * ‖a n₁‖) * ‖b n₂‖ :=
          mul_le_mul_of_nonneg_right (ha_rec p r n₁ hp hr h11 ha1) (norm_nonneg _)
      _ = k ^ r / (Nat.factorial r : ℝ) * (‖a n₁‖ * ‖b n₂‖) := by ring
  · by_cases hp2 : p ∈ P₂
    · have hpr2 : isSmoothOn P₂ (p ^ r * n₂) := ⟨by nlinarith [pow_pos hp.pos r], fun q hq => by
        rw [Nat.primeFactors_mul (pow_ne_zero r hp.ne_zero) (by omega), Nat.primeFactors_pow p (by omega),
          hp.primeFactors, Finset.singleton_union, Finset.mem_insert] at hq
        rcases hq with rfl | hq'; exacts [hp2, hsm2.2 q hq']⟩
      rw [show p ^ r * (n₁ * n₂) = n₁ * (p ^ r * n₂) by ring,
        dirichletConv_mul_of_disjoint hdisj ha_sm hb_sm hsm1 hpr2, norm_mul, norm_mul]
      calc ‖a n₁‖ * ‖b (p ^ r * n₂)‖
          ≤ ‖a n₁‖ * (k ^ r / (Nat.factorial r : ℝ) * ‖b n₂‖) :=
            mul_le_mul_of_nonneg_left (hb_rec p r n₂ hp hr h22 hb2) (norm_nonneg _)
        _ = k ^ r / (Nat.factorial r : ℝ) * (‖a n₁‖ * ‖b n₂‖) := by ring
    · have h0 : dirichletConv a b (p ^ r * (n₁ * n₂)) = 0 := by
        unfold dirichletConv
        refine Finset.sum_eq_zero fun d hd => ?_
        have hdvd := (Nat.mem_divisors.mp hd).1
        have hmul_eq : d * (p ^ r * (n₁ * n₂) / d) = p ^ r * (n₁ * n₂) := Nat.mul_div_cancel' hdvd
        have hpos_tot : 0 < p ^ r * (n₁ * n₂) := by nlinarith [pow_pos hp.pos r]
        have hd0 : d ≠ 0 := by intro h; rw [h, zero_mul] at hmul_eq; omega
        have hq0 : p ^ r * (n₁ * n₂) / d ≠ 0 := by intro h; rw [h, mul_zero] at hmul_eq; omega
        have hp_dvd : p ∣ d * (p ^ r * (n₁ * n₂) / d) :=
          hmul_eq.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
        rcases hp.dvd_mul.mp hp_dvd with hpd | hpq
        · rw [ha_sm d (fun h => hp1 (h.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩))), zero_mul]
        · rw [hb_sm _ (fun h => hp2 (h.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq0⟩))), mul_zero]
      rw [h0, norm_zero]; positivity

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sqHomCoeff_homogeneous` for `P = {2}`, `m = 1`, `n = 6` (`Ω(6) = 2`,
while `n = 8` has `Ω(8) = 3 ≠ 2`). -/
example : sqHomCoeff {2} 1 (fun _ => 1) 8 = 0 := by
  refine sqHomCoeff_homogeneous 8 ?_
  have h8 : (8 : ℕ).primeFactorsList.length = 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, primeFactorsList_length_eq_sum_factorization,
      Nat.primeFactors_pow 2 (by norm_num), Nat.prime_two.primeFactors, Finset.sum_singleton,
      Nat.prime_two.factorization_pow]
    simp
  omega

end HardGapBarrier1.HarperComb
