/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import OpenAI.PrimeGaps.AdditiveSieve
import Foundations.LibANTGL1.ShiftedLargeSieve
import Mathlib

set_option autoImplicit false

/-!
# Track 3D — Two-Class Additive Large Sieve (`T3D_LargeSieve2Class`)

Pure-Mathlib additive large sieve over squarefree moduli `d ≤ Q` via
`OpenAI.PrimeGaps.rational_additive_large_sieve`:
1. `sum_bvExp_mod_prime_step`: one-prime Cauchy–Schwarz reduction for sets avoiding `bad_p` mod `p`.
2. `sum_bvExp_coprime_squarefree_ge`: multiplicative induction over squarefree moduli `d`.
3. `large_sieve_squarefree_avoid`: `|A| ≤ (N + Q²) / L(Q)` for any `A ⊆ Ioc M (M + N)` avoiding
   `bad p` modulo each prime `p ≤ Q`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real
open OpenAI.PrimeGaps

/-- Periodicity of `bvExp`: `bvExp (x + k) = bvExp x` for any integer `k : ℤ`. -/
lemma bvExp_add_int (x : ℝ) (k : ℤ) : bvExp (x + (k : ℝ)) = bvExp x := by
  rw [bvExp_add]
  have h1 : bvExp (k : ℝ) = 1 := by
    unfold bvExp
    rw [show Complex.I * (2 * Real.pi * (k : ℝ) : ℝ) = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

/-- Periodicity of `bvExp` for natural shifts: `bvExp (x + k) = bvExp x` for `k : ℕ`. -/
lemma bvExp_add_nat (x : ℝ) (k : ℕ) : bvExp (x + (k : ℝ)) = bvExp x := by
  simpa using bvExp_add_int x (k : ℤ)

/-- Orthogonality of `bvExp` over `Finset.range p`: `∑ c < p, bvExp (m * c / p) = if p ∣ m then p else 0`. -/
lemma sum_bvExp_range_eq {p : ℕ} (hp : 0 < p) (m : ℤ) :
    ∑ c ∈ Finset.range p, bvExp ((m : ℝ) * ((c : ℝ) / (p : ℝ))) =
      if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  let z : ℂ := bvExp ((m : ℝ) / (p : ℝ))
  have hpow : ∀ c : ℕ, bvExp ((m : ℝ) * ((c : ℝ) / (p : ℝ))) = z ^ c := fun c => by
    induction c with
    | zero => simp [bvExp_zero]
    | succ k ih =>
      rw [pow_succ, ← ih]
      have harg : (m : ℝ) * (((k + 1 : ℕ) : ℝ) / (p : ℝ)) =
          (m : ℝ) * ((k : ℝ) / (p : ℝ)) + (m : ℝ) / (p : ℝ) := by push_cast; ring
      rw [harg, bvExp_add]
  rw [Finset.sum_congr rfl fun c _ => hpow c]
  by_cases hdvd : (p : ℤ) ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    have hz1 : z = 1 := by
      dsimp only [z]
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have harg : ((p : ℤ) * k : ℤ) / (p : ℝ) = (k : ℝ) := by push_cast; field_simp [hp_ne]
      rw [show (((p : ℤ) * k : ℤ) : ℝ) / (p : ℝ) = (0 : ℝ) + (k : ℝ) by rw [zero_add]; exact_mod_cast harg,
        bvExp_add_int, bvExp_zero]
    simp only [dvd_mul_right, ↓reduceIte, hz1, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      dsimp only [z, bvExp] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨k, hk⟩ := hz1
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hq : ((m : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I) * ((m : ℝ) / (p : ℝ) : ℂ) =
            (2 * Real.pi * Complex.I) * (k : ℂ) := by
          push_cast at hk ⊢; linear_combination hk
        exact mul_left_cancel₀ (mul_ne_zero h2pi hI) hmul
      have hqr : (m : ℝ) / (p : ℝ) = (k : ℝ) := by exact_mod_cast hq
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hmr : (m : ℝ) = (p : ℝ) * (k : ℝ) := by field_simp [hp_ne] at hqr; linarith
      have hmz : m = (p : ℤ) * k := by exact_mod_cast hmr
      exact hdvd ⟨k, hmz⟩
    have hzp : z ^ p = 1 := by
      rw [← hpow p]
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [div_self hp_ne, mul_one, ← zero_add (m : ℝ), bvExp_add_int, bvExp_zero]
    have hgeom := geom_sum_mul z p
    rw [hzp, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne1)

/-- One-prime weighted Cauchy–Schwarz step: if `A` avoids `bad_p ⊆ range p` modulo prime `p`
with `bad_p.card < p`, then for any weights `w : ℕ → ℂ`:
`(|bad_p| / (p - |bad_p|)) * ‖∑ n ∈ A, w n‖² ≤ ∑ c ∈ Ico 1 p, ‖∑ n ∈ A, w n * bvExp(n * c / p)‖²`. -/
lemma sum_bvExp_mod_prime_step (A : Finset ℕ) (w : ℕ → ℂ) {p : ℕ} (hp : p.Prime)
    (bad_p : Finset ℕ) (hbad_sub : bad_p ⊆ Finset.range p) (hbad_lt : bad_p.card < p)
    (havoid : ∀ n ∈ A, n % p ∉ bad_p) :
    ((bad_p.card : ℝ) / ((p - bad_p.card : ℕ) : ℝ)) * ‖∑ n ∈ A, w n‖ ^ 2 ≤
      ∑ c ∈ Finset.Ico 1 p, ‖∑ n ∈ A, w n * bvExp (((n : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))‖ ^ 2 := by
  have hp_pos : 0 < p := hp.pos
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hrem_pos : (0 : ℝ) < ((p - bad_p.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Discrete Parseval on `Finset.range p`
  have hparseval : ∑ c ∈ Finset.range p, ‖∑ n ∈ A, w n * bvExp (((n : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))‖ ^ 2 =
      (p : ℝ) * ∑ r ∈ Finset.range p, ‖∑ n ∈ A.filter (fun n => n % p = r), w n‖ ^ 2 := by
    have hcomplex : ((∑ c ∈ Finset.range p, ‖∑ n ∈ A, w n * bvExp (((n : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
        (((p : ℝ) * ∑ r ∈ Finset.range p, ‖∑ n ∈ A.filter (fun n => n % p = r), w n‖ ^ 2 : ℝ) : ℂ) := by
      have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum]
      simp_rw [hsq]
      have hlhs : ∑ c ∈ Finset.range p,
            (∑ n ∈ A, w n * bvExp (((n : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))) *
              starRingEnd ℂ (∑ m ∈ A, w m * bvExp (((m : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))) =
          ∑ n ∈ A, ∑ m ∈ A, w n * starRingEnd ℂ (w m) *
            ∑ c ∈ Finset.range p, bvExp ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (p : ℝ))) := by
        have hinner : ∀ c ∈ Finset.range p,
            (∑ n ∈ A, w n * bvExp (((n : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))) *
              starRingEnd ℂ (∑ m ∈ A, w m * bvExp (((m : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))) =
            ∑ n ∈ A, ∑ m ∈ A, w n * starRingEnd ℂ (w m) *
              bvExp ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (p : ℝ))) := fun c _ => by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_mul]
          have hconj : starRingEnd ℂ (bvExp (((m : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))) =
              bvExp (-(((m : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))) := by
            unfold bvExp
            rw [← Complex.exp_conj]
            congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
          rw [hconj, show w n * bvExp (((n : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ))) *
                (starRingEnd ℂ (w m) * bvExp (-(((m : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ))))) =
              w n * starRingEnd ℂ (w m) *
                (bvExp (((n : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ))) *
                  bvExp (-(((m : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ))))) by ring, ← bvExp_add]
          congr 2; push_cast; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      rw [hlhs]
      have hsum_orth : ∀ n ∈ A, ∀ m ∈ A,
          ∑ c ∈ Finset.range p, bvExp ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (p : ℝ))) =
            if n % p = m % p then (p : ℂ) else 0 := fun n _ m _ => by
        rw [sum_bvExp_range_eq hp_pos ((n : ℤ) - (m : ℤ))]
        have hiff : (p : ℤ) ∣ ((n : ℤ) - (m : ℤ)) ↔ n % p = m % p := by
          rw [← Int.modEq_iff_dvd, Int.ModEq]
          have h1 : (n : ℤ) % (p : ℤ) = ((n % p : ℕ) : ℤ) := by omega
          have h2 : (m : ℤ) % (p : ℤ) = ((m % p : ℕ) : ℤ) := by omega
          rw [h1, h2, eq_comm]; exact Int.ofNat_inj
        by_cases h : n % p = m % p <;> simp [hiff, h]
      have hlhs2 : ∑ n ∈ A, ∑ m ∈ A, w n * starRingEnd ℂ (w m) *
            ∑ c ∈ Finset.range p, bvExp ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (p : ℝ))) =
          (p : ℂ) * ∑ n ∈ A, ∑ m ∈ A, if n % p = m % p then w n * starRingEnd ℂ (w m) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hsum_orth n hn m hm]
        split_ifs <;> ring
      rw [hlhs2, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
      congr 1
      simp_rw [hsq]
      have hrhs : ∑ r ∈ Finset.range p, (∑ n ∈ A.filter (fun n => n % p = r), w n) *
            starRingEnd ℂ (∑ m ∈ A.filter (fun m => m % p = r), w m) =
          ∑ n ∈ A, ∑ m ∈ A, if n % p = m % p then w n * starRingEnd ℂ (w m) else 0 := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.range p) (g := fun n => n % p)
          (f := fun n => ∑ m ∈ A, if n % p = m % p then w n * starRingEnd ℂ (w m) else 0)
          (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hp_pos))
        rw [← hfib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnr : n % p = r := (Finset.mem_filter.mp hn).2
        rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not A (fun m => m % p = r)]
        have hzero : ∑ m ∈ A.filter (fun m => ¬ m % p = r),
            (if n % p = m % p then w n * starRingEnd ℂ (w m) else 0) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            have hne : m % p ≠ r := (Finset.mem_filter.mp hm).2
            rw [hnr]; simp only [Ne.symm hne, ↓reduceIte]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun m hm => by
          rw [hnr, (Finset.mem_filter.mp hm).2]; simp only [↓reduceIte]
      exact hrhs.symm
    exact_mod_cast hcomplex
  -- Split `c = 0` from `c ∈ Ico 1 p`
  have hsplit : ∑ c ∈ Finset.range p, ‖∑ n ∈ A, w n * bvExp (((n : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))‖ ^ 2 =
      ‖∑ n ∈ A, w n‖ ^ 2 +
        ∑ c ∈ Finset.Ico 1 p, ‖∑ n ∈ A, w n * bvExp (((n : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))‖ ^ 2 := by
    have h0mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp_pos
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0 : ‖∑ n ∈ A, w n * bvExp (((n : ℕ) : ℝ) * (((0 : ℕ) : ℝ) / (p : ℝ)))‖ ^ 2 = ‖∑ n ∈ A, w n‖ ^ 2 := by
      simp [bvExp_zero]
    have herase : (Finset.range p).erase 0 = Finset.Ico 1 p := by
      ext c; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [h0, herase]
  -- Cauchy–Schwarz on allowed residue classes `Finset.range p \ bad_p`
  have hcs : ‖∑ n ∈ A, w n‖ ^ 2 ≤
      ((p - bad_p.card : ℕ) : ℝ) * ∑ r ∈ Finset.range p, ‖∑ n ∈ A.filter (fun n => n % p = r), w n‖ ^ 2 := by
    have hsum_w : ∑ n ∈ A, w n =
        ∑ r ∈ Finset.range p \ bad_p, ∑ n ∈ A.filter (fun n => n % p = r), w n := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % p) (t := Finset.range p)
        (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hp_pos)),
        ← Finset.sum_sdiff hbad_sub]
      have hbad0 : ∑ r ∈ bad_p, ∑ n ∈ A.filter (fun n => n % p = r), w n = 0 :=
        Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun n hn => by
          exfalso; exact havoid n (Finset.mem_filter.mp hn).1 ((Finset.mem_filter.mp hn).2 ▸ hr)
      rw [hbad0, add_zero]
    have htri : ‖∑ n ∈ A, w n‖ ≤
        ∑ r ∈ Finset.range p \ bad_p, ‖∑ n ∈ A.filter (fun n => n % p = r), w n‖ := by
      rw [hsum_w]; exact norm_sum_le _ _
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range p \ bad_p)
      (f := fun r => ‖∑ n ∈ A.filter (fun n => n % p = r), w n‖)
    have hcard : (Finset.range p \ bad_p).card = p - bad_p.card := by
      rw [Finset.card_sdiff_of_subset hbad_sub, Finset.card_range]
    rw [hcard] at hsq
    calc ‖∑ n ∈ A, w n‖ ^ 2
        ≤ (∑ r ∈ Finset.range p \ bad_p, ‖∑ n ∈ A.filter (fun n => n % p = r), w n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ ((p - bad_p.card : ℕ) : ℝ) *
            ∑ r ∈ Finset.range p \ bad_p, ‖∑ n ∈ A.filter (fun n => n % p = r), w n‖ ^ 2 := hsq
      _ ≤ ((p - bad_p.card : ℕ) : ℝ) *
            ∑ r ∈ Finset.range p, ‖∑ n ∈ A.filter (fun n => n % p = r), w n‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _)
            hrem_pos.le
  have hcomb : (p : ℝ) / ((p - bad_p.card : ℕ) : ℝ) * ‖∑ n ∈ A, w n‖ ^ 2 ≤
      ‖∑ n ∈ A, w n‖ ^ 2 +
        ∑ c ∈ Finset.Ico 1 p, ‖∑ n ∈ A, w n * bvExp (((n : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)))‖ ^ 2 := by
    rw [← hsplit, hparseval, div_mul_eq_mul_div, div_le_iff₀ hrem_pos]
    nlinarith [mul_le_mul_of_nonneg_left hcs hp_real.le]
  have halg : ((bad_p.card : ℝ) / ((p - bad_p.card : ℕ) : ℝ)) =
      (p : ℝ) / ((p - bad_p.card : ℕ) : ℝ) - 1 := by
    have hsub : ((p - bad_p.card : ℕ) : ℝ) = (p : ℝ) - (bad_p.card : ℝ) :=
      Nat.cast_sub hbad_lt.le
    rw [hsub]; field_simp [show (p : ℝ) - (bad_p.card : ℝ) ≠ 0 by linarith [hsub]]; ring
  rw [halg]; linarith

/-- Reduced numerators `{a ∈ range d : Nat.Coprime a d}`. -/
def coprimeNum (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun a => Nat.Coprime a d)

/-- Multiplicative induction over squarefree moduli `d = ∏ p ∈ P_d, p`:
`∑ a ∈ coprimeNum d, ‖∑ n ∈ A, bvExp(n * a / d)‖² ≥ (∏ p ∈ P_d, |bad p| / (p - |bad p|)) * |A|²`. -/
lemma sum_bvExp_coprime_squarefree_ge (A : Finset ℕ) (P_d : Finset ℕ)
    (bad : ℕ → Finset ℕ)
    (hP_pr : ∀ p ∈ P_d, p.Prime)
    (hbad_sub : ∀ p ∈ P_d, bad p ⊆ Finset.range p)
    (hbad_lt : ∀ p ∈ P_d, (bad p).card < p)
    (havoid : ∀ p ∈ P_d, ∀ n ∈ A, n % p ∉ bad p) :
    let d := ∏ p ∈ P_d, p
    (∏ p ∈ P_d, ((bad p).card : ℝ) / ((p - (bad p).card : ℕ) : ℝ)) * (A.card : ℝ) ^ 2 ≤
      ∑ a ∈ coprimeNum d, ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((a : ℝ) / (d : ℝ)))‖ ^ 2 := by
  induction P_d using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, one_mul]
      have hcop1 : coprimeNum 1 = {0} := by
        ext a; simp only [coprimeNum, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro h; omega
        · rintro rfl; exact ⟨one_pos, Nat.coprime_one_right 0⟩
      rw [hcop1, Finset.sum_singleton]
      simp [bvExp_zero]
  | @insert q P' hq ih =>
      intro d
      have hq_pr : q.Prime := hP_pr q (Finset.mem_insert_self q P')
      have hP'_pr : ∀ p ∈ P', p.Prime := fun p hp => hP_pr p (Finset.mem_insert_of_mem hp)
      set d' : ℕ := ∏ p ∈ P', p
      have hd'_pos : 0 < d' := Finset.prod_pos fun p hp => (hP'_pr p hp).pos
      have hd_eq : d = q * d' := Finset.prod_insert hq
      have hcop_qd' : Nat.Coprime q d' :=
        Nat.Coprime.prod_right fun p hp =>
          hq_pr.coprime_iff_not_dvd.mpr fun hdvd =>
            hq (((Nat.prime_dvd_prime_iff_eq hq_pr (hP'_pr p hp)).mp hdvd) ▸ hp)
      have hih := ih hP'_pr (fun p hp => hbad_sub p (Finset.mem_insert_of_mem hp))
        (fun p hp => hbad_lt p (Finset.mem_insert_of_mem hp))
        (fun p hp => havoid p (Finset.mem_insert_of_mem hp))
      -- Bijection `(coprimeNum d') ×ˢ (Ico 1 q) ≃ coprimeNum (q * d')` via `(b * q + c * d') % (q * d')`
      let φ : ℕ × ℕ → ℕ := fun bc => (bc.1 * q + bc.2 * d') % (q * d')
      have hφ_maps : ∀ bc ∈ coprimeNum d' ×ˢ Finset.Ico 1 q, φ bc ∈ coprimeNum (q * d') := by
        intro ⟨b, c⟩ hbc
        rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
        have hb_cop : Nat.Coprime b d' := (Finset.mem_filter.mp hb).2
        have hc_Ico := Finset.mem_Ico.mp hc
        have hc_cop : Nat.Coprime c q :=
          (hq_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc_Ico.1 hc_Ico.2)).symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hq_pr.pos hd'_pos)), ?_⟩
        rw [Nat.coprime_mul_iff_right]
        have hmod_q : φ (b, c) % q = (c * d') % q := by
          dsimp only [φ]
          rw [Nat.mod_mul_right_mod, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
        have hmod_d' : φ (b, c) % d' = (b * q) % d' := by
          dsimp only [φ]
          rw [Nat.mod_mul_left_mod, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod]
        constructor
        · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hmod_q, ← Nat.gcd_rec,
            ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]
          exact hc_cop.mul_left hcop_qd'.symm
        · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hmod_d', ← Nat.gcd_rec,
            ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]
          exact hb_cop.mul_left hcop_qd'
      have hφ_inj : Set.InjOn φ ((coprimeNum d' ×ˢ Finset.Ico 1 q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨b₁, c₁⟩ h1 ⟨b₂, c₂⟩ h2 heq
        rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hb1, hc1⟩
        rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hb2, hc2⟩
        have hb1_lt : b₁ < d' := Finset.mem_range.mp (Finset.mem_filter.mp hb1).1
        have hb2_lt : b₂ < d' := Finset.mem_range.mp (Finset.mem_filter.mp hb2).1
        have hc1_lt : c₁ < q := (Finset.mem_Ico.mp hc1).2
        have hc2_lt : c₂ < q := (Finset.mem_Ico.mp hc2).2
        have hmod_d' : (b₁ * q) % d' = (b₂ * q) % d' := by
          have h := congrArg (· % d') heq
          dsimp only [φ] at h
          simp only [Nat.mod_mul_left_mod, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod] at h
          exact h
        have hmod_q : (c₁ * d') % q = (c₂ * d') % q := by
          have h := congrArg (· % q) heq
          dsimp only [φ] at h
          simp only [Nat.mod_mul_right_mod, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod] at h
          exact h
        have hb_eq : b₁ = b₂ := by
          have hm : b₁ * q ≡ b₂ * q [MOD d'] := hmod_d'
          have hm' : b₁ ≡ b₂ [MOD d'] := Nat.ModEq.cancel_right_of_coprime hcop_qd'.symm hm
          rw [Nat.ModEq, Nat.mod_eq_of_lt hb1_lt, Nat.mod_eq_of_lt hb2_lt] at hm'; exact hm'
        have hc_eq : c₁ = c₂ := by
          have hm : c₁ * d' ≡ c₂ * d' [MOD q] := hmod_q
          have hm' : c₁ ≡ c₂ [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop_qd' hm
          rw [Nat.ModEq, Nat.mod_eq_of_lt hc1_lt, Nat.mod_eq_of_lt hc2_lt] at hm'; exact hm'
        exact Prod.ext hb_eq hc_eq
      have hterm_eq : ∀ bc ∈ coprimeNum d' ×ˢ Finset.Ico 1 q,
          ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (((φ bc : ℕ) : ℝ) / ((q * d' : ℕ) : ℝ)))‖ ^ 2 =
            ‖∑ n ∈ A, (bvExp (((n : ℕ) : ℝ) * ((bc.1 : ℝ) / (d' : ℝ)))) *
              bvExp (((n : ℕ) : ℝ) * ((bc.2 : ℝ) / (q : ℝ)))‖ ^ 2 := by
        rintro ⟨b, c⟩ _
        congr 2; refine Finset.sum_congr rfl fun n _ => ?_
        rw [← bvExp_add]
        have hdiv_mod := Nat.div_add_mod (b * q + c * d') (q * d')
        set k : ℕ := (b * q + c * d') / (q * d')
        have hreal_eq : ((b : ℝ) / (d' : ℝ) + (c : ℝ) / (q : ℝ)) =
            (((φ (b, c) : ℕ) : ℝ) / ((q * d' : ℕ) : ℝ)) + (k : ℝ) := by
          have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pr.ne_zero
          have hd'_ne : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd'_pos.ne'
          have hcast : ((q * d' : ℕ) : ℝ) * (k : ℝ) + ((φ (b, c) : ℕ) : ℝ) =
              (b : ℝ) * (q : ℝ) + (c : ℝ) * (d' : ℝ) := by exact_mod_cast hdiv_mod
          rw [Nat.cast_mul] at hcast ⊢
          field_simp [hq_ne, hd'_ne]; linarith
        have harg : ((n : ℕ) : ℝ) * ((b : ℝ) / (d' : ℝ)) + ((n : ℕ) : ℝ) * ((c : ℝ) / (q : ℝ)) =
            ((n : ℕ) : ℝ) * (((φ (b, c) : ℕ) : ℝ) / ((q * d' : ℕ) : ℝ)) + ((n * k : ℕ) : ℝ) := by
          rw [← mul_add, hreal_eq, mul_add, Nat.cast_mul, Nat.cast_mul]
        rw [harg, bvExp_add_nat]
      have hsub_img : (coprimeNum d' ×ˢ Finset.Ico 1 q).image φ ⊆ coprimeNum (q * d') := fun a ha => by
        obtain ⟨bc, hbc, rfl⟩ := Finset.mem_image.mp ha; exact hφ_maps bc hbc
      have hstep_sum : ∑ b ∈ coprimeNum d',
            (((bad q).card : ℝ) / ((q - (bad q).card : ℕ) : ℝ)) *
              ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((b : ℝ) / (d' : ℝ)))‖ ^ 2 ≤
          ∑ a ∈ coprimeNum (q * d'), ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((a : ℝ) / ((q * d' : ℕ) : ℝ)))‖ ^ 2 := by
        calc _ ≤ ∑ b ∈ coprimeNum d', ∑ c ∈ Finset.Ico 1 q,
              ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((b : ℝ) / (d' : ℝ))) *
                bvExp (((n : ℕ) : ℝ) * ((c : ℝ) / (q : ℝ)))‖ ^ 2 :=
              Finset.sum_le_sum fun b _ => sum_bvExp_mod_prime_step A
                (fun n => bvExp (((n : ℕ) : ℝ) * ((b : ℝ) / (d' : ℝ)))) hq_pr (bad q)
                (hbad_sub q (Finset.mem_insert_self q P')) (hbad_lt q (Finset.mem_insert_self q P'))
                (havoid q (Finset.mem_insert_self q P'))
          _ = ∑ bc ∈ coprimeNum d' ×ˢ Finset.Ico 1 q,
                ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (((φ bc : ℕ) : ℝ) / ((q * d' : ℕ) : ℝ)))‖ ^ 2 := by
              rw [Finset.sum_product]
              exact Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc =>
                (hterm_eq (b, c) (Finset.mem_product.mpr ⟨hb, hc⟩)).symm
          _ = ∑ a ∈ (coprimeNum d' ×ˢ Finset.Ico 1 q).image φ,
                ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((a : ℝ) / ((q * d' : ℕ) : ℝ)))‖ ^ 2 :=
              (Finset.sum_image (f := fun a : ℕ => ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((a : ℝ) / ((q * d' : ℕ) : ℝ)))‖ ^ 2) hφ_inj).symm
          _ ≤ ∑ a ∈ coprimeNum (q * d'),
                ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((a : ℝ) / ((q * d' : ℕ) : ℝ)))‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => sq_nonneg _
      rw [hd_eq, Finset.prod_insert hq, mul_assoc]
      calc (((bad q).card : ℝ) / ((q - (bad q).card : ℕ) : ℝ)) *
              ((∏ p ∈ P', ((bad p).card : ℝ) / ((p - (bad p).card : ℕ) : ℝ)) * (A.card : ℝ) ^ 2)
          ≤ (((bad q).card : ℝ) / ((q - (bad q).card : ℕ) : ℝ)) *
              ∑ b ∈ coprimeNum d', ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((b : ℝ) / (d' : ℝ)))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = ∑ b ∈ coprimeNum d',
              (((bad q).card : ℝ) / ((q - (bad q).card : ℕ) : ℝ)) *
                ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((b : ℝ) / (d' : ℝ)))‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ _ := hstep_sum

/-- **General Squarefree Additive Large Sieve (`large_sieve_squarefree_avoid`):**
For any `A ⊆ Ioc M (M + N)` and `Q ≥ 1`, if `A` avoids `bad p ⊆ range p` (`(bad p).card < p`)
modulo every prime `p ≤ Q`, then
`(∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ d.primeFactors, |bad p| / (p - |bad p|)) * |A| ≤ N + Q²`. -/
theorem large_sieve_squarefree_avoid (M N Q : ℕ) (hQ : 1 ≤ Q)
    (A : Finset ℕ) (hA : A ⊆ Finset.Ioc M (M + N))
    (bad : ℕ → Finset ℕ)
    (hbad_sub : ∀ p, p.Prime → p ≤ Q → bad p ⊆ Finset.range p)
    (hbad_lt : ∀ p, p.Prime → p ≤ Q → (bad p).card < p)
    (havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ A, n % p ∉ bad p) :
    (∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ d.primeFactors, ((bad p).card : ℝ) / ((p - (bad p).card : ℕ) : ℝ)) * (A.card : ℝ) ≤
      (N : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) := by
  by_cases hA0 : A.card = 0
  · simp only [hA0, Nat.cast_zero, mul_zero]
    have hhar_nn : (0 : ℝ) ≤ (harmonic (Q ^ 2) : ℝ) := by
      exact_mod_cast (show (0 : ℚ) ≤ harmonic (Q ^ 2) by unfold harmonic; positivity)
    positivity
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
  let a : Fin N → ℂ := fun j => if M + 1 + j.val ∈ A then 1 else 0
  have ha_sq : ∑ j : Fin N, ‖a j‖ ^ 2 = (A.card : ℝ) := by
    have h1 : ∀ j : Fin N, ‖a j‖ ^ 2 = if M + 1 + j.val ∈ A then (1 : ℝ) else 0 := fun j => by
      dsimp only [a]; split_ifs <;> simp
    simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun (j : Fin N) _ => M + 1 + j.val) ?_ ?_ ?_
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
    · intro n hn
      have hmem := Finset.mem_Ioc.mp (hA hn)
      refine ⟨⟨n - (M + 1), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, show M + 1 + (n - (M + 1)) = n by omega⟩
      have heq : M + 1 + (n - (M + 1)) = n := by omega
      rwa [heq]
  have hshift : ∀ r : ℚ,
      ‖∑ j : Fin N, a j * bvExp (((j : ℕ) : ℝ) * (r : ℝ))‖ =
        ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (r : ℝ))‖ := fun r => by
    have heq : ∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (r : ℝ)) =
        bvExp (((M + 1 : ℕ) : ℝ) * (r : ℝ)) * ∑ j : Fin N, a j * bvExp (((j : ℕ) : ℝ) * (r : ℝ)) := by
      rw [Finset.mul_sum]
      have h2 : ∑ j : Fin N, bvExp (((M + 1 : ℕ) : ℝ) * (r : ℝ)) * (a j * bvExp (((j : ℕ) : ℝ) * (r : ℝ))) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => M + 1 + j.val ∈ A),
            bvExp (((M + 1 + j.val : ℕ) : ℝ) * (r : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => M + 1 + j.val ∈ A)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ M + 1 + j.val ∈ A),
            bvExp (((M + 1 : ℕ) : ℝ) * (r : ℝ)) * (a j * bvExp (((j : ℕ) : ℝ) * (r : ℝ))) = 0 :=
          Finset.sum_eq_zero fun j hj => by have h := (Finset.mem_filter.mp hj).2; simp [a, h]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have h := (Finset.mem_filter.mp hj).2
        simp only [a, h, ↓reduceIte, one_mul, ← bvExp_add]; congr 1; push_cast; ring
      rw [h2]; symm
      refine Finset.sum_nbij (fun (j : Fin N) => M + 1 + j.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; dsimp only at h; exact Fin.ext (by omega)
      · intro n hn
        have hmem := Finset.mem_Ioc.mp (hA hn)
        refine ⟨⟨n - (M + 1), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, show M + 1 + (n - (M + 1)) = n by omega⟩
        have heq : M + 1 + (n - (M + 1)) = n := by omega
        rwa [heq]
    rw [heq, norm_mul, norm_bvExp, one_mul]
  let Dset : Finset ℕ := (Finset.Icc 1 Q).filter Squarefree
  let fracSet : ℕ → Finset ℚ := fun d => (coprimeNum d).image (fun k : ℕ => (k : ℚ) / (d : ℚ))
  let s : Finset ℚ := Dset.biUnion fracSet
  have hden_eq : ∀ d ∈ Dset, ∀ k ∈ coprimeNum d, ((k : ℚ) / (d : ℚ)).den = d := fun d hd k hk => by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hcop : Nat.Coprime k d := (Finset.mem_filter.mp hk).2
    set r : ℚ := (k : ℚ) / (d : ℚ)
    have hdiv : r = Rat.divInt k d := by dsimp only [r]; rw [Rat.divInt_eq_div]; push_cast; rfl
    have h1 : r.den ∣ d := by rw [hdiv]; exact_mod_cast Rat.den_dvd (k : ℤ) (d : ℤ)
    have h2 : d ∣ r.den := by
      have hrat : (r.num : ℚ) / (r.den : ℚ) = (k : ℚ) / (d : ℚ) := Rat.num_div_den r
      have hmul_q : (r.num : ℚ) * (d : ℚ) = (k : ℚ) * (r.den : ℚ) := by
        have h1' : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
        have h2' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [h1', h2'] at hrat; linarith
      have hmul_z : r.num * (d : ℤ) = (k : ℤ) * (r.den : ℤ) := by exact_mod_cast hmul_q
      have hdvd_z : (d : ℤ) ∣ (k : ℤ) * (r.den : ℤ) := ⟨r.num, by linarith⟩
      have hcop_z : IsCoprime (d : ℤ) (k : ℤ) := (Nat.coprime_comm.mp hcop).isCoprime
      exact Int.natCast_dvd_natCast.mp (hcop_z.dvd_of_dvd_mul_left hdvd_z)
    exact Nat.dvd_antisymm h1 h2
  have hs_props : ∀ r ∈ s, 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q := by
    intro r hr
    obtain ⟨d, hd, hrf⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hrf
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hk_lt : k < d := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
    exact ⟨div_nonneg (Nat.cast_nonneg k) hd_pos.le,
      (div_lt_one hd_pos).mpr (Nat.cast_lt.mpr hk_lt),
      (hden_eq d hd k hk).le.trans hdI.2⟩
  have hls := rational_additive_large_sieve s hQ hs_props N a
  rw [ha_sq] at hls
  simp_rw [hshift] at hls
  have hdisj : (Dset : Set ℕ).PairwiseDisjoint fracSet := by
    intro d₁ hd₁ d₂ hd₂ hne
    refine Finset.disjoint_left.mpr fun r hr₁ hr₂ => ?_
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨k₂, hk₂, hEq⟩ := Finset.mem_image.mp hr₂
    have := hden_eq d₁ hd₁ k₁ hk₁
    rw [← hEq, hden_eq d₂ hd₂ k₂ hk₂] at this
    exact hne this.symm
  have hsum_s : ∑ r ∈ s, ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (r : ℝ))‖ ^ 2 =
      ∑ d ∈ Dset, ∑ k ∈ coprimeNum d, ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((k : ℝ) / (d : ℝ)))‖ ^ 2 := by
    dsimp only [s]; rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hinj : Set.InjOn (fun k : ℕ => (k : ℚ) / (d : ℚ)) (coprimeNum d) := by
      intro k₁ _ k₂ _ heq
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : (k₁ : ℚ) = (k₂ : ℚ) := (div_left_inj₀ hd_ne).mp heq
      exact_mod_cast this
    dsimp only [fracSet]; rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrat : (((k : ℚ) / (d : ℚ) : ℚ) : ℝ) = (k : ℝ) / (d : ℝ) := by push_cast; rfl
    rw [hrat]
  have hlower : (∑ d ∈ Dset, ∏ p ∈ d.primeFactors,
        ((bad p).card : ℝ) / ((p - (bad p).card : ℕ) : ℝ)) * (A.card : ℝ) ^ 2 ≤
      ∑ r ∈ s, ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (r : ℝ))‖ ^ 2 := by
    rw [hsum_s, Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hsqf : Squarefree d := (Finset.mem_filter.mp hd).2
    have hprod_pf : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsqf
    have hbd := sum_bvExp_coprime_squarefree_ge A d.primeFactors bad
      (fun p hp => (Nat.mem_primeFactors.mp hp).1)
      (fun p hp => hbad_sub p (Nat.mem_primeFactors.mp hp).1
        ((Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1).trans hdI.2))
      (fun p hp => hbad_lt p (Nat.mem_primeFactors.mp hp).1
        ((Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1).trans hdI.2))
      (fun p hp => havoid p (Nat.mem_primeFactors.mp hp).1
        ((Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1).trans hdI.2))
    simpa only [hprod_pf] using hbd
  have hcomb : (∑ d ∈ Dset, ∏ p ∈ d.primeFactors,
        ((bad p).card : ℝ) / ((p - (bad p).card : ℕ) : ℝ)) * (A.card : ℝ) * (A.card : ℝ) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)) * (A.card : ℝ) := by
    have := hlower.trans hls
    nlinarith [sq (A.card : ℝ)]
  exact le_of_mul_le_mul_right hcomb hA_pos

/-- Non-vacuity witness for `T3D_LargeSieve2Class`. -/
example : coprimeNum 1 = {0} := by
  ext a; simp only [coprimeNum, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · intro h; omega
  · rintro rfl; exact ⟨one_pos, Nat.coprime_one_right 0⟩

end HardGapBarrier1.ShellLowerBound
