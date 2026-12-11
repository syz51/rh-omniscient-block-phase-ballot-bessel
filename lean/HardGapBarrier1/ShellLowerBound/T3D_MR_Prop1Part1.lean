/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.ShellLowerBound.T3D_MR_LargeValuesPart1
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentious
import Foundations.LibANTGL1.ShiftedLargeSieve
import OpenAI.PrimeGaps.AdditiveSieve

set_option autoImplicit false

/-!
# Track 3D — Matomäki–Radziwiłł Proposition 1 (Part 1: Large-Sieve Smooth & Multiplicity Tails)

Proves the two elementary combinatorial tail bounds needed for MR16 Proposition 1 (zero Selberg
sieve!):
1. `large_sieve_avoid_zero_mod_primes`: 1-line prime additive large sieve via
   `OpenAI.PrimeGaps.rational_additive_large_sieve` bounding any subset `A ⊆ Ioc M (M + N)`
   avoiding `0 (mod p)` for all `p ∈ P_set`.
2. `card_no_prime_in_Icc_le`: smooth-tail density bound
   `#{n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊ : no prime factor in [P, Q]} ≤ 4 * X / (log(log Q / log P) - 25)`.
3. `card_many_primes_in_Icc_le`: factorial Markov bound
   `#{n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊ : omegaIcc P Q n > D} * D! ≤ 2 * X * (∑_{p ∈ [P, Q]} 1/p)^D`.
-/

namespace HardGapBarrier1.ShellLowerBound

open scoped BigOperators Classical
open Complex Real
open OpenAI.PrimeGaps

/-- Number of distinct prime factors of `n` in `Finset.Icc P Q`. -/
def omegaIcc (P Q n : ℕ) : ℕ :=
  ((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ∣ n)).card

/-- Dyadic Möbius–character Dirichlet polynomial on `(X, 2X]` at `1 + it`:
`muChiPoly χ X t = ∑_{n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊} (μ(n) χ(n) / n) * n^{-it}`. -/
noncomputable def muChiPoly {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
    ((ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)

/-- Helper: character orthogonality on `ZMod p` for `bvExp (k * (a / p))`. -/
private lemma sum_bvExp_div_prime_sq {p : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (hno : ∀ n ∈ A, ¬ p ∣ n) :
    (A.card : ℝ) ^ 2 / ((p : ℝ) - 1) ≤
      ∑ a ∈ Finset.Ico 1 p, ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (((a : ℚ) / (p : ℚ) : ℚ) : ℝ))‖ ^ 2 := by
  have hp_pos : 0 < p := hp.pos
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hp_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
    linarith
  -- Compute `∑_{a=0}^{p-1} ‖∑_{n ∈ A} e(n a / p)‖^2 = p * ∑_{r=0}^{p-1} |A_r|^2`
  have hparseval : ∑ a ∈ Finset.range p,
        ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((a : ℝ) / (p : ℝ)))‖ ^ 2 =
      (p : ℝ) * ∑ r ∈ Finset.range p, (((A.filter (fun n => n % p = r)).card : ℝ) ^ 2) := by
    have hcomplex : ((∑ a ∈ Finset.range p,
          ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((a : ℝ) / (p : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
        ((p : ℝ) : ℂ) * ∑ r ∈ Finset.range p, (((A.filter (fun n => n % p = r)).card : ℝ) : ℂ) ^ 2 := by
      have hterm : ∀ a ∈ Finset.range p,
          ((‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((a : ℝ) / (p : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
          ∑ n ∈ A, ∑ m ∈ A, bvExp ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((a : ℝ) / (p : ℝ))) := fun a _ => by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [conj_bvExp, ← bvExp_add]
        congr 1; push_cast; ring
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm]
      rw [Finset.sum_comm]
      have hswap : ∑ n ∈ A, ∑ a ∈ Finset.range p, ∑ m ∈ A,
            bvExp ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((a : ℝ) / (p : ℝ))) =
          ∑ n ∈ A, ∑ m ∈ A, ∑ a ∈ Finset.range p,
            bvExp ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((a : ℝ) / (p : ℝ))) :=
        Finset.sum_congr rfl fun n _ => Finset.sum_comm
      rw [hswap]
      have hortho : ∀ n ∈ A, ∀ m ∈ A,
          ∑ a ∈ Finset.range p, bvExp ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((a : ℝ) / (p : ℝ))) =
            if n % p = m % p then (p : ℂ) else 0 := fun n _ m _ => by
        set ζ : ℂ := bvExp ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (p : ℝ))
        have hpow : ∀ a : ℕ, bvExp ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((a : ℝ) / (p : ℝ))) = ζ ^ a := fun a => by
          dsimp only [ζ]
          rw [← bvExp_nat_mul]
          congr 1; ring
        simp_rw [hpow]
        by_cases hmod : n % p = m % p
        · simp only [hmod, ↓reduceIte]
          have hdiv : (p : ℤ) ∣ ((n : ℤ) - (m : ℤ)) := by
            have h1 : (n : ℤ) % (p : ℤ) = (m : ℤ) % (p : ℤ) := by exact_mod_cast hmod
            exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
          obtain ⟨k, hk⟩ := hdiv
          have hζ1 : ζ = 1 := by
            dsimp only [ζ]
            rw [hk, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hp_real.ne']
            have h0 := bvExp_sub_int (k : ℝ) k
            rw [sub_self, bvExp_zero] at h0
            exact h0.symm
          simp [hζ1]
        · simp only [hmod, ↓reduceIte]
          have hζ_ne1 : ζ ≠ 1 := by
            intro h1
            dsimp only [ζ, bvExp] at h1
            have hexp := Complex.exp_eq_one_iff.mp h1
            obtain ⟨k, hk⟩ := hexp
            have him := congrArg Complex.im hk
            have hre : 2 * Real.pi * ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (p : ℝ)) = 2 * Real.pi * (k : ℝ) := by
              simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, one_mul, zero_mul, add_zero, zero_add,
                intCast_re, intCast_im, re_ofNat, im_ofNat, mul_re] at him
              linarith
            have hrat : ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (p : ℝ)) = (k : ℝ) := by
              have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
              exact mul_left_cancel₀ h2pi hre
            have hmul_r : (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) = (k : ℝ) * (p : ℝ) :=
              (div_eq_iff hp_real.ne').mp hrat
            have hmul_z : (n : ℤ) - (m : ℤ) = k * (p : ℤ) := by exact_mod_cast hmul_r
            have hmod_z : (n : ℤ) % (p : ℤ) = (m : ℤ) % (p : ℤ) :=
              Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [hmul_z, Int.mul_emod_left])
            exact hmod (by exact_mod_cast hmod_z)
          have hζp : ζ ^ p = 1 := by
            dsimp only [ζ]
            rw [← bvExp_nat_mul, mul_div_cancel₀ _ hp_real.ne']
            have h0 := bvExp_sub_int (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) ((n : ℤ) - (m : ℤ))
            rw [sub_self, bvExp_zero] at h0
            exact h0.symm
          have hgeom := mul_geom_sum ζ p
          rw [hζp, sub_self] at hgeom
          exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)
      have hsum_eq : ∑ n ∈ A, ∑ m ∈ A, ∑ a ∈ Finset.range p,
            bvExp ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * ((a : ℝ) / (p : ℝ))) =
          ∑ n ∈ A, ∑ m ∈ A, (if n % p = m % p then (p : ℂ) else 0) :=
        Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => hortho n hn m hm
      rw [hsum_eq]
      have hr_count : ∑ n ∈ A, ∑ m ∈ A, (if n % p = m % p then (p : ℂ) else 0) =
          (p : ℂ) * ∑ r ∈ Finset.range p, (((A.filter (fun n => n % p = r)).card : ℝ) : ℂ) ^ 2 := by
        have hpart : ∀ n ∈ A,
            ∑ m ∈ A, (if n % p = m % p then (p : ℂ) else 0) =
              (p : ℂ) * ((A.filter (fun m => m % p = n % p)).card : ℂ) := fun n _ => by
          have hfilt : A.filter (fun m => n % p = m % p) = A.filter (fun m => m % p = n % p) := by
            ext m; simp [eq_comm]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm, hfilt]
        rw [Finset.sum_congr rfl hpart, ← Finset.mul_sum]
        congr 1
        have hfiber : ∑ n ∈ A, ((A.filter (fun m => m % p = n % p)).card : ℂ) =
            ∑ r ∈ Finset.range p, ∑ n ∈ A.filter (fun n => n % p = r),
              ((A.filter (fun m => m % p = n % p)).card : ℂ) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hp_pos)) _
        rw [hfiber]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hinner : ∑ n ∈ A.filter (fun n => n % p = r), ((A.filter (fun m => m % p = n % p)).card : ℂ) =
            ∑ _n ∈ A.filter (fun n => n % p = r), ((A.filter (fun m => m % p = r)).card : ℂ) :=
          Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
        rw [hinner, Finset.sum_const, nsmul_eq_mul, sq]; push_cast; rfl
      exact hr_count
    exact_mod_cast hcomplex
  -- Split `a = 0` from `a ∈ Ico 1 p`
  have hsplit_a : ∑ a ∈ Finset.range p,
        ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((a : ℝ) / (p : ℝ)))‖ ^ 2 =
      (A.card : ℝ) ^ 2 +
        ∑ a ∈ Finset.Ico 1 p, ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (((a : ℚ) / (p : ℚ) : ℚ) : ℝ))‖ ^ 2 := by
    have h0mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp_pos
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0term : ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (((0 : ℕ) : ℝ) / (p : ℝ)))‖ ^ 2 = (A.card : ℝ) ^ 2 := by
      simp [bvExp_zero]
    have herase : (Finset.range p).erase 0 = Finset.Ico 1 p := by
      ext a; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [h0term, herase]
    have hsum_eq : ∑ a ∈ Finset.Ico 1 p, ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((a : ℝ) / (p : ℝ)))‖ ^ 2 =
        ∑ a ∈ Finset.Ico 1 p, ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (((a : ℚ) / (p : ℚ) : ℚ) : ℝ))‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => by
        have hrat : (((a : ℚ) / (p : ℚ) : ℚ) : ℝ) = (a : ℝ) / (p : ℝ) := by push_cast; rfl
        rw [hrat]
    rw [hsum_eq]
  -- Cauchy–Schwarz on `r ∈ Ico 1 p` (since `r = 0` has `card = 0` by `hno`)
  have hcs_r : (A.card : ℝ) ^ 2 ≤
      ((p : ℝ) - 1) * ∑ r ∈ Finset.range p, (((A.filter (fun n => n % p = r)).card : ℝ) ^ 2) := by
    have h0empty : A.filter (fun n => n % p = 0) = ∅ := by
      ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hn hmod
      exact hno n hn (Nat.dvd_of_mod_eq_zero hmod)
    have hsum_card : (A.card : ℝ) = ∑ r ∈ Finset.Ico 1 p, ((A.filter (fun n => n % p = r)).card : ℝ) := by
      have h1 : A.card = ∑ r ∈ Finset.range p, (A.filter (fun n => n % p = r)).card :=
        Finset.card_eq_sum_card_fiberwise (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hp_pos))
      have h0mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp_pos
      have herase : (Finset.range p).erase 0 = Finset.Ico 1 p := by
        ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      rw [h1, ← Finset.add_sum_erase _ _ h0mem, h0empty, Finset.card_empty, zero_add, herase]
      push_cast; rfl
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.Ico 1 p)
      (f := fun r => ((A.filter (fun n => n % p = r)).card : ℝ))
    rw [← hsum_card, Nat.card_Ico, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hsq
    have hsub : Finset.Ico 1 p ⊆ Finset.range p := fun r hr =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
    refine hsq.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) hpm1_pos.le)
  have hcomb : (A.card : ℝ) ^ 2 * (p : ℝ) / ((p : ℝ) - 1) ≤
      (A.card : ℝ) ^ 2 +
        ∑ a ∈ Finset.Ico 1 p, ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (((a : ℚ) / (p : ℚ) : ℚ) : ℝ))‖ ^ 2 := by
    rw [← hsplit_a, hparseval, div_le_iff₀ hpm1_pos]
    linarith [mul_le_mul_of_nonneg_left hcs_r hp_real.le]
  have halg : (A.card : ℝ) ^ 2 / ((p : ℝ) - 1) =
      (A.card : ℝ) ^ 2 * (p : ℝ) / ((p : ℝ) - 1) - (A.card : ℝ) ^ 2 := by
    field_simp [hpm1_pos.ne']; ring
  linarith

/-- **Prime Additive Large Sieve (`large_sieve_avoid_zero_mod_primes`):**
If `A ⊆ Finset.Ioc M (M + N)` avoids `0 (mod p)` for every prime `p ∈ P_set ⊆ [2, Q]`, then
`|A| * (1 + ∑_{p ∈ P_set} 1 / (p - 1)) ≤ N + Q^2 * harmonic (Q^2)`. -/
theorem large_sieve_avoid_zero_mod_primes {M N Q : ℕ} (hQ : 0 < Q)
    (A : Finset ℕ) (hA : A ⊆ Finset.Ioc M (M + N))
    (P_set : Finset ℕ) (hP_pr : ∀ p ∈ P_set, p.Prime) (hP_le : ∀ p ∈ P_set, p ≤ Q)
    (hno : ∀ n ∈ A, ∀ p ∈ P_set, ¬ p ∣ n) :
    (A.card : ℝ) * (1 + ∑ p ∈ P_set, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      (N : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) := by
  by_cases hA_empty : A.card = 0
  · rw [hA_empty, Nat.cast_zero, zero_mul]
    have hharm : (0 : ℝ) ≤ (harmonic (Q ^ 2) : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      exact Finset.sum_nonneg fun k _ => by positivity
    positivity
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA_empty)
  -- Shifted indicator vector `a : Fin N → ℂ` for `n = M + 1 + j`
  let a : Fin N → ℂ := fun j => if M + 1 + j.val ∈ A then 1 else 0
  have ha_sum_sq : ∑ j : Fin N, ‖a j‖ ^ 2 = (A.card : ℝ) := by
    have h1 : ∀ j : Fin N, ‖a j‖ ^ 2 = if M + 1 + j.val ∈ A then (1 : ℝ) else 0 := fun j => by
      dsimp only [a]; split_ifs <;> simp
    simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun (j : Fin N) _ => M + 1 + j.val) ?_ ?_ ?_
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ heq; exact Fin.ext (by omega)
    · intro n hn
      have hmem := Finset.mem_Ioc.mp (hA hn)
      have hm1 : M < n := hmem.1
      have hm2 : n ≤ M + N := hmem.2
      refine ⟨⟨n - (M + 1), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, show M + 1 + (n - (M + 1)) = n by omega⟩
      have heq : M + 1 + (n - (M + 1)) = n := by omega
      rwa [heq]
  have hnorm_shift : ∀ r : ℚ,
      ‖∑ j : Fin N, a j * bvExp (((j : ℕ) : ℝ) * (r : ℝ))‖ =
      ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (r : ℝ))‖ := fun r => by
    have heq : ∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (r : ℝ)) =
        bvExp ((((M + 1 : ℕ) : ℝ)) * (r : ℝ)) * ∑ j : Fin N, a j * bvExp (((j : ℕ) : ℝ) * (r : ℝ)) := by
      rw [Finset.mul_sum]
      have h2 : ∑ j : Fin N, bvExp ((((M + 1 : ℕ) : ℝ)) * (r : ℝ)) * (a j * bvExp (((j : ℕ) : ℝ) * (r : ℝ))) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => M + 1 + j.val ∈ A),
            bvExp ((((M + 1 + j.val : ℕ) : ℝ)) * (r : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => M + 1 + j.val ∈ A)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ M + 1 + j.val ∈ A),
            bvExp ((((M + 1 : ℕ) : ℝ)) * (r : ℝ)) * (a j * bvExp (((j : ℕ) : ℝ) * (r : ℝ))) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hnot : ¬ M + 1 + j.val ∈ A := (Finset.mem_filter.mp hj).2
            simp [a, hnot]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hin : M + 1 + j.val ∈ A := (Finset.mem_filter.mp hj).2
        simp only [a, hin, ↓reduceIte, one_mul, ← bvExp_add]
        congr 1; push_cast; ring
      rw [h2]
      symm
      refine Finset.sum_nbij (fun (j : Fin N) => M + 1 + j.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; dsimp only at h; exact Fin.ext (by omega)
      · intro n hn
        have hmem := Finset.mem_Ioc.mp (hA hn)
        have hm1 : M < n := hmem.1
        have hm2 : n ≤ M + N := hmem.2
        refine ⟨⟨n - (M + 1), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, show M + 1 + (n - (M + 1)) = n by omega⟩
        have heq : M + 1 + (n - (M + 1)) = n := by omega
        rwa [heq]
    rw [heq, norm_mul, norm_bvExp, one_mul]
  -- Build the set `s : Finset ℚ` of rational frequencies `{0} ∪ {a / p : p ∈ P_set, 1 ≤ a < p}`
  let fracSet : ℕ → Finset ℚ := fun p => (Finset.Ico 1 p).image (fun k : ℕ => (k : ℚ) / (p : ℚ))
  let s : Finset ℚ := insert 0 (P_set.biUnion fracSet)
  have hs_props : ∀ r ∈ s, 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hbu
    · exact ⟨le_rfl, zero_lt_one, by simp; omega⟩
    · obtain ⟨p, hp, hrf⟩ := Finset.mem_biUnion.mp hbu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hrf
      have hpr := hP_pr p hp
      have hkp := Finset.mem_Ico.mp hk
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpr.pos
      refine ⟨div_nonneg (Nat.cast_nonneg k) hp_pos.le,
        (div_lt_one hp_pos).mpr (by exact_mod_cast hkp.2), ?_⟩
      have hden : ((k : ℚ) / (p : ℚ)).den ∣ p := by
        have hdiv : (k : ℚ) / (p : ℚ) = Rat.divInt k p := by
          rw [Rat.divInt_eq_div]; push_cast; rfl
        rw [hdiv]
        exact_mod_cast Rat.den_dvd (k : ℤ) (p : ℤ)
      exact (Nat.le_of_dvd hpr.pos hden).trans (hP_le p hp)
  have hls := rational_additive_large_sieve s hQ hs_props N a
  rw [ha_sum_sq] at hls
  simp_rw [hnorm_shift] at hls
  -- Disjointness of `{0}` and `fracSet p` for distinct primes `p ∈ P_set`
  have hden_eq : ∀ p ∈ P_set, ∀ k ∈ Finset.Ico 1 p, ((k : ℚ) / (p : ℚ)).den = p := fun p hp k hk => by
    have hpr := hP_pr p hp
    have hkp := Finset.mem_Ico.mp hk
    have hcop : Nat.Coprime k p := (hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hkp.1 hkp.2)).symm
    set r : ℚ := (k : ℚ) / (p : ℚ)
    have hden_dvd : r.den ∣ p := by
      have hdiv : r = Rat.divInt k p := by dsimp only [r]; rw [Rat.divInt_eq_div]; push_cast; rfl
      rw [hdiv]; exact_mod_cast Rat.den_dvd (k : ℤ) (p : ℤ)
    have hp_dvd : p ∣ r.den := by
      have hrat : (r.num : ℚ) / (r.den : ℚ) = (k : ℚ) / (p : ℚ) := Rat.num_div_den r
      have hmul_q : (r.num : ℚ) * (p : ℚ) = (k : ℚ) * (r.den : ℚ) := by
        have h1 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
        have h2 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
        field_simp [h1, h2] at hrat; linarith
      have hmul_z : r.num * (p : ℤ) = (k : ℤ) * (r.den : ℤ) := by exact_mod_cast hmul_q
      have hdiv_z : (p : ℤ) ∣ (k : ℤ) * (r.den : ℤ) := ⟨r.num, by linarith⟩
      have hdiv_nat : p ∣ k * r.den := by exact_mod_cast hdiv_z
      exact hcop.symm.dvd_of_dvd_mul_left hdiv_nat
    exact Nat.dvd_antisymm hden_dvd hp_dvd
  have h0_not_in : (0 : ℚ) ∉ P_set.biUnion fracSet := by
    intro hmem
    obtain ⟨p, hp, hrf⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨k, hk, h0⟩ := Finset.mem_image.mp hrf
    have hpr := hP_pr p hp
    have h1 := hden_eq p hp k hk
    rw [h0] at h1
    have : p = 1 := h1.symm
    exact hpr.ne_one this
  have hpw_disj : (P_set : Set ℕ).PairwiseDisjoint fracSet := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.mpr fun r hr₁ hr₂ => ?_
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hr₂
    have h1 := hden_eq p₁ hp₁ k₁ hk₁
    have h2 := hden_eq p₂ hp₂ k₂ hk₂
    rw [heq] at h2
    exact hne (h1.symm.trans h2)
  have hs_sum : ∑ r ∈ s, ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (r : ℝ))‖ ^ 2 =
      (A.card : ℝ) ^ 2 +
        ∑ p ∈ P_set, ∑ k ∈ Finset.Ico 1 p,
          ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (((k : ℚ) / (p : ℚ) : ℚ) : ℝ))‖ ^ 2 := by
    rw [Finset.sum_insert h0_not_in, Finset.sum_biUnion hpw_disj]
    have h0term : ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * ((0 : ℚ) : ℝ))‖ ^ 2 = (A.card : ℝ) ^ 2 := by
      simp [bvExp]
    rw [h0term]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_image fun k₁ _ k₂ _ heq => ?_
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hP_pr p hp).ne_zero
    have h1 : (k₁ : ℚ) = (k₂ : ℚ) := (div_left_inj₀ hp_ne).mp heq
    exact_mod_cast h1
  have hlower : (A.card : ℝ) ^ 2 * (1 + ∑ p ∈ P_set, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      ∑ r ∈ s, ‖∑ n ∈ A, bvExp (((n : ℕ) : ℝ) * (r : ℝ))‖ ^ 2 := by
    rw [hs_sum, mul_add, mul_one, Finset.mul_sum]
    gcongr with p hp
    rw [mul_one_div]
    exact sum_bvExp_div_prime_sq (hP_pr p hp) A (fun n hn => hno n hn p hp)
  have hcomb := hlower.trans hls
  nlinarith [hA_pos]

/-- **Smooth-Tail Density Bound (`card_no_prime_in_Icc_le`):**
For `4 ≤ P ≤ Q`, `Q^3 ≤ X`, `X ≥ 16`, and `log(log Q / log P) ≥ 60`:
`# {n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊ : no prime factor in [P, Q]} ≤ 4 * X / (log(log Q / log P) - 45)`. -/
theorem card_no_prime_in_Icc_le {P Q : ℕ} {X : ℝ} (hP : 4 ≤ P) (hPQ : P ≤ Q)
    (hX : 16 ≤ X) (hQ3 : (Q : ℝ) ^ 3 ≤ X)
    (hlog_ge : 60 ≤ Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ))) :
    (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => omegaIcc P Q n = 0)).card : ℝ) ≤
      4 * X / (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45) := by
  have hQ_pos : 0 < Q := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hQ_real : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 4 ≤ Q)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  set A := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => omegaIcc P Q n = 0)
  set P_set := (Finset.Icc P Q).filter Nat.Prime
  set N := ⌊2 * X⌋₊ - ⌊X⌋₊
  have hfl_le : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
  have hA_sub : A ⊆ Finset.Ioc ⌊X⌋₊ (⌊X⌋₊ + N) := fun n hn => by
    have hm := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ioc.mpr ⟨hm.1, by omega⟩
  have hno : ∀ n ∈ A, ∀ p ∈ P_set, ¬ p ∣ n := fun n hn p hp hdvd => by
    have h0 : omegaIcc P Q n = 0 := (Finset.mem_filter.mp hn).2
    have hmem : p ∈ (Finset.Icc P Q).filter (fun q => q.Prime ∧ q ∣ n) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hdvd⟩
    have hpos : 0 < omegaIcc P Q n := Finset.card_pos.mpr ⟨p, hmem⟩
    omega
  have hls := large_sieve_avoid_zero_mod_primes hQ_pos A hA_sub P_set
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) hno
  -- Upper bound `N + Q^2 * harmonic(Q^2) ≤ 4 * X`
  have hN_le : (N : ℝ) ≤ X + 1 := by
    dsimp only [N]
    rw [Nat.cast_sub hfl_le]
    have h1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
    have h2 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
    linarith
  have hQ2_harm : (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) ≤ 2 * X := by
    have hharm_le : (harmonic (Q ^ 2) : ℝ) ≤ 2 * (Q : ℝ) := by
      have hQ2_ge1 : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q hQ_pos
      have h1 : (harmonic (Q ^ 2) : ℝ) ≤ 1 + Real.log ((Q ^ 2 : ℕ) : ℝ) :=
        Foundations.LibANTGL1.harmonic_le_one_add_log hQ2_ge1
      have h2 : Real.log ((Q ^ 2 : ℕ) : ℝ) = 2 * Real.log (Q : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]; ring
      have h3 : Real.log (Q : ℝ) ≤ (Q : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    calc (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ) ≤ (Q : ℝ) ^ 2 * (2 * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm_le (sq_nonneg _)
      _ = 2 * (Q : ℝ) ^ 3 := by ring
      _ ≤ 2 * X := by linarith
  -- Lower bound `1 + ∑_{p ∈ P_set} 1/(p - 1) ≥ log(log Q / log P) - 45` via `mertens_second_approx`
  have hsum_ge : Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45 ≤
      1 + ∑ p ∈ P_set, (1 : ℝ) / ((p : ℝ) - 1) := by
    have hP_ge4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have hmQ := (abs_le.mp (mertens_second_approx hQ_real)).1
    have hmP := (abs_le.mp (mertens_second_approx hP_ge4)).2
    rw [Nat.floor_natCast] at hmQ hmP
    have hsplit : ∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) := by
      have hsub : (Finset.Icc 1 Q).filter Nat.Prime ⊆ (Finset.Icc 1 P).filter Nat.Prime ∪ P_set := fun p hp => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hp
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
        by_cases hle : p ≤ P
        · left; exact ⟨⟨hp.1.1, hle⟩, hp.2⟩
        · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
      have hu := Finset.sum_union_inter (s₁ := (Finset.Icc 1 P).filter Nat.Prime) (s₂ := P_set)
        (f := fun p => (1 : ℝ) / (p : ℝ))
      have hinter_nn : 0 ≤ ∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime ∩ P_set, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (by linarith)
    have hge_p : ∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ P_set, (1 : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [Real.log_div hlogQ_pos.ne' hlogP_pos.ne']
    linarith
  have hden_pos : 0 < Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45 := by linarith
  rw [le_div_iff₀ hden_pos]
  have h1 : (A.card : ℝ) * (Real.log (Real.log (Q : ℝ) / Real.log (P : ℝ)) - 45) ≤
      (A.card : ℝ) * (1 + ∑ p ∈ P_set, (1 : ℝ) / ((p : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg _)
  linarith

/-- **High-Multiplicity Tail Bound (`card_many_primes_in_Icc_le`):**
For any `2 ≤ P ≤ Q`, `X ≥ 1`, and `D ≥ 1`:
`# {n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊ : D < omegaIcc P Q n} * D! ≤ 2 * X * (∑_{p ∈ [P, Q]} 1 / p) ^ D`. -/
theorem card_many_primes_in_Icc_le {P Q D : ℕ} {X : ℝ} (_hP : 2 ≤ P) (hX : 1 ≤ X) (_hD : 1 ≤ D) :
    (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => D < omegaIcc P Q n)).card : ℝ) * (D.factorial : ℝ) ≤
      2 * X * (∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ D := by
  set P_set := (Finset.Icc P Q).filter Nat.Prime
  set A := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => D < omegaIcc P Q n)
  set U := Fintype.piFinset (fun _ : Fin D => P_set)
  -- For each `n ∈ A`, count injective tuples `u : Fin D → P_set` whose entries all divide `n`
  let goodTuples : ℕ → Finset (Fin D → ℕ) := fun n =>
    U.filter (fun u => Function.Injective u ∧ ∀ i : Fin D, u i ∣ n)
  have hcard_ge : ∀ n ∈ A, (D.factorial : ℝ) ≤ (goodTuples n).card := fun n hn => by
    have hgt : D < omegaIcc P Q n := (Finset.mem_filter.mp hn).2
    set S_n := (Finset.Icc P Q).filter (fun p => p.Prime ∧ p ∣ n)
    have hSn_card : D ≤ S_n.card := Nat.le_of_lt hgt
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hSn_card
    have hle_nat : D.factorial ≤ (goodTuples n).card := by
      have hcard_fintype : Fintype.card (Fin D ↪ T) = D.factorial := by
        rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hT_card, Nat.descFactorial_self]
      rw [← hcard_fintype]
      let f : (Fin D ↪ T) → (Fin D → ℕ) := fun e i => (e i).val
      have hf_inj : Function.Injective f := fun e₁ e₂ h => by
        ext i; exact congrArg (fun g => g i) h
      have hf_mem : ∀ e : Fin D ↪ T, f e ∈ goodTuples n := fun e => by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_, fun i => ?_⟩
        · have hm := Finset.mem_filter.mp (hT_sub (e i).property)
          exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
        · intro i j hij
          exact e.injective (Subtype.ext hij)
        · exact (Finset.mem_filter.mp (hT_sub (e i).property)).2.2
      calc Fintype.card (Fin D ↪ T) = (Finset.univ.image f).card :=
            (Finset.card_image_of_injective Finset.univ hf_inj).symm
        _ ≤ (goodTuples n).card := Finset.card_le_card fun u hu => by
            obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hu; exact hf_mem e
    exact_mod_cast hle_nat
  -- Double count pairs `(n, u)` with `n ∈ A` and `u ∈ goodTuples n`
  have hdouble : ∑ n ∈ A, ((goodTuples n).card : ℝ) ≤
      ∑ u ∈ U, 2 * X / (∏ i : Fin D, (u i : ℝ)) := by
    have hswap : ∑ n ∈ A, ((goodTuples n).card : ℝ) =
        ∑ u ∈ U, (((A.filter (fun n => Function.Injective u ∧ ∀ i : Fin D, u i ∣ n)).card : ℝ)) := by
      simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      have h1 : ∀ n ∈ A, ∑ _u ∈ goodTuples n, (1 : ℝ) =
          ∑ u ∈ U, if Function.Injective u ∧ ∀ i : Fin D, u i ∣ n then (1 : ℝ) else 0 := fun n _ => by
        rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by
        exact (Finset.sum_filter (s := A) (p := fun n => Function.Injective u ∧ ∀ i : Fin D, u i ∣ n)
          (f := fun _ => (1 : ℝ))).symm
    rw [hswap]
    refine Finset.sum_le_sum fun u hu => ?_
    by_cases hinj : Function.Injective u
    · have hprod_dvd : ∀ n ∈ A.filter (fun n => Function.Injective u ∧ ∀ i : Fin D, u i ∣ n),
          (∏ i : Fin D, u i) ∣ n := fun n hn => by
        have hdvd := (Finset.mem_filter.mp hn).2.2
        have hcop : Pairwise (fun i j : Fin D => Nat.Coprime (u i) (u j)) := fun i j hij => by
          have hpi : (u i).Prime := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu i)).2
          have hpj : (u j).Prime := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu j)).2
          exact (Nat.coprime_primes hpi hpj).mpr (fun h => hij (hinj h))
        have haux : ∀ s : Finset (Fin D), (∏ i ∈ s, u i) ∣ n := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have hc : Nat.Coprime (u a) (∏ i ∈ s, u i) :=
              Nat.Coprime.prod_right fun i hi => hcop (fun h => ha (h ▸ hi))
            exact hc.mul_dvd_of_dvd_of_dvd (hdvd a) ih
        exact haux Finset.univ
      set m := ∏ i : Fin D, u i
      have hm_pos : 0 < m := Finset.prod_pos fun i _ =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu i)).2.pos
      have hcard_le : (A.filter (fun n => Function.Injective u ∧ ∀ i : Fin D, u i ∣ n)).card ≤ ⌊2 * X⌋₊ / m := by
        let g : ℕ → ℕ := fun n => n / m
        have hg_inj : Set.InjOn g (A.filter (fun n => Function.Injective u ∧ ∀ i : Fin D, u i ∣ n)) := by
          intro n₁ hn₁ n₂ hn₂ hdiv
          have h1 := Nat.div_mul_cancel (hprod_dvd n₁ hn₁)
          have h2 := Nat.div_mul_cancel (hprod_dvd n₂ hn₂)
          dsimp only [g] at hdiv; rw [← h1, ← h2, hdiv]
        have hg_sub : (A.filter (fun n => Function.Injective u ∧ ∀ i : Fin D, u i ∣ n)).image g ⊆
            Finset.Icc 1 (⌊2 * X⌋₊ / m) := fun k hk => by
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
          have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
          have hdvd := hprod_dvd n hn
          have hn_pos : 0 < n := by omega
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hm_pos,
            Nat.div_le_div_right hIoc.2⟩
        calc _ = ((A.filter (fun n => Function.Injective u ∧ ∀ i : Fin D, u i ∣ n)).image g).card :=
              (Finset.card_image_of_injOn hg_inj).symm
          _ ≤ (Finset.Icc 1 (⌊2 * X⌋₊ / m)).card := Finset.card_le_card hg_sub
          _ = ⌊2 * X⌋₊ / m := by simp
      have hreal_le : ((⌊2 * X⌋₊ / m : ℕ) : ℝ) ≤ 2 * X / (m : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hm_pos)]
        have h1 : (⌊2 * X⌋₊ / m) * m ≤ ⌊2 * X⌋₊ := Nat.div_mul_le_self _ _
        have h2 : ((⌊2 * X⌋₊ / m : ℕ) : ℝ) * (m : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) := by exact_mod_cast h1
        exact h2.trans (Nat.floor_le (by linarith))
      calc ((A.filter (fun n => Function.Injective u ∧ ∀ i : Fin D, u i ∣ n)).card : ℝ)
          ≤ ((⌊2 * X⌋₊ / m : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ ≤ 2 * X / (m : ℝ) := hreal_le
        _ = 2 * X / (∏ i : Fin D, (u i : ℝ)) := by simp [m]
    · have hempty : A.filter (fun n => Function.Injective u ∧ ∀ i : Fin D, u i ∣ n) = ∅ := by
        ext n; simp [hinj]
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg (by linarith) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hsum_U : ∑ u ∈ U, 2 * X / (∏ i : Fin D, (u i : ℝ)) =
      2 * X * (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ)) ^ D := by
    have hrew : ∀ u ∈ U, 2 * X / (∏ i : Fin D, (u i : ℝ)) =
        2 * X * ∏ i : Fin D, ((1 : ℝ) / (u i : ℝ)) := fun u _ => by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    congr 1
    have hpow : (∏ _i : Fin D, ∑ p ∈ P_set, (1 : ℝ) / (p : ℝ)) =
        (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ)) ^ D := by
      simp [Finset.prod_const]
    rw [← hpow, Finset.prod_univ_sum]
  calc (A.card : ℝ) * (D.factorial : ℝ)
      = ∑ _n ∈ A, (D.factorial : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ A, ((goodTuples n).card : ℝ) := Finset.sum_le_sum hcard_ge
    _ ≤ ∑ u ∈ U, 2 * X / (∏ i : Fin D, (u i : ℝ)) := hdouble
    _ = 2 * X * (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ)) ^ D := hsum_U

/-- Non-vacuity witness for `T3D_MR_Prop1Part1`. -/
example : (((Finset.Ioc ⌊(10 : ℝ)⌋₊ ⌊2 * (10 : ℝ)⌋₊).filter (fun n => 1 < omegaIcc 2 5 n)).card : ℝ) *
      ((1 : ℕ).factorial : ℝ) ≤
    2 * (10 : ℝ) * (∑ p ∈ (Finset.Icc 2 5).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ 1 :=
  card_many_primes_in_Icc_le (by omega) (by norm_num) (by omega)

end HardGapBarrier1.ShellLowerBound
