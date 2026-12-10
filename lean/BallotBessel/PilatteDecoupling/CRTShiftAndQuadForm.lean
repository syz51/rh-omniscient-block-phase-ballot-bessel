/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.WeightedGraphAndNB
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CRT Residue Shift & Quadratic Form Approximation (`Pilatte` §3.2 Eq. (16))

Pure-Mathlib (`Bucket B = 0`) algebraic reduction steps for the Pilatte decoupling inequality
(`DecouplingThm33.lean`):
1. `centeredShiftFactor`: residue-shifted centered indicator `1_{n ≡ b_p (mod p)} - 1 / p`.
2. `exists_crt_residue_shift`: Chinese Remainder Theorem residue shift eliminating arbitrary
   congruences `n ≡ b_p (mod p)` in favor of `p ∣ n`.
3. `decoupling_sum_approx_quad_form`: Expresses the signed decoupling sum (`σ ∈ {-1, +1}`,
   `b_res = 0`) as `(1 / 2) * (g_I ⬝ᵥ (A_ℤ *ᵥ g_I))` up to boundary error `≤ H_nat²`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical Matrix
open Finset Matrix Real BallotBessel.PilatteWalks

noncomputable section

/-! ## Part 1: Residue-Shifted Centered Factors & CRT Shift -/

/-- Centered congruence indicator `1_{n ≡ b_p (mod p)} - 1 / p`. -/
def centeredShiftFactor (p : ℕ) (b_p n : ℤ) : ℝ :=
  (if (p : ℤ) ∣ n - b_p then (1 : ℝ) else 0) - 1 / (p : ℝ)

lemma centeredShiftFactor_zero (p : ℕ) (n : ℤ) :
    centeredShiftFactor p 0 n = centeredFactor p n := by
  simp [centeredShiftFactor, centeredFactor]

/-- Chinese Remainder Theorem shift: for any finite set of primes `Q` and residue map
`b_res : ℕ → ℤ`, there exists `B : ℤ` such that `p ∣ B - b_res p` for all `p ∈ Q`. -/
theorem exists_crt_residue_shift {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (b_res : ℕ → ℤ) :
    ∃ B : ℤ, ∀ p ∈ Q, (p : ℤ) ∣ B - b_res p := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | insert p s hp ih =>
    have hp_prime : p.Prime := hQ p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    obtain ⟨B₀, hB₀⟩ := ih hs_prime
    set M : ℕ := ∏ q ∈ s, q
    have hcop : Nat.Coprime p M :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr (fun heq => hp (heq ▸ hq))
    have hbez : ((Nat.gcd p M : ℕ) : ℤ) = (p : ℤ) * Nat.gcdA p M + (M : ℤ) * Nat.gcdB p M :=
      Nat.gcd_eq_gcd_ab p M
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    -- `B := B₀ + (b_res p - B₀) * (M * gcdB p M)` satisfies `B ≡ B₀ (mod M)` and `B ≡ b_res p (mod p)`
    let B : ℤ := B₀ + (b_res p - B₀) * ((M : ℤ) * Nat.gcdB p M)
    refine ⟨B, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · have hrew : B - b_res q = -((b_res q - B₀) * Nat.gcdA q M) * (q : ℤ) := by
        dsimp only [B]
        have hM : (M : ℤ) * Nat.gcdB q M = 1 - (q : ℤ) * Nat.gcdA q M := by linarith
        rw [hM]; ring
      rw [hrew]; exact dvd_mul_left _ _
    · have hqM : (q : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hqs)
      have hrew : B - b_res q = (B₀ - b_res q) + (b_res p - B₀) * Nat.gcdB p M * (M : ℤ) := by
        dsimp only [B]; ring
      rw [hrew]
      exact dvd_add (hB₀ q hqs) (dvd_mul_of_dvd_right hqM _)

/-! ## Part 2: Quadratic Form Approximation (`Pilatte` §3.2 Eq. (16)) -/

/-- Exact comparison between the signed decoupling sum (`σ ∈ {-1, +1}`, `b_res = 0`) and
`(1 / 2) * (g_I ⬝ᵥ (A_ℤ *ᵥ g_I))`, up to boundary error `≤ H_nat²`. -/
theorem decoupling_sum_approx_quad_form {J' H_nat : ℕ}
    {P : Fin J' → Finset ℕ} {H₀ H V : ℝ} (hP : PrimeFamily P H₀ H V)
    (hHmax : ∀ d ∈ primeProducts P, d ≤ H_nat)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1)
    {g : ℤ → ℝ} (hg : ∀ n, |g n| ≤ 1)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a b : ℤ) :
    let I := Finset.Icc a b
    let gI : {x // x ∈ I} → ℝ := fun x => g x.1
    let AZ := adjMatrix I (centeredWeight c P Set.univ I)
    |(∑ d ∈ primeProducts P, c d *
        ∑ n ∈ I, g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n) -
      (1 / 2 : ℝ) * (gI ⬝ᵥ (AZ *ᵥ gI))| ≤ (H_nat : ℝ) ^ 2 := by
  intro I gI AZ
  -- First express `(1 / 2) * (gI ⬝ᵥ (AZ *ᵥ gI))` as the interior sum `n ∈ I ∧ n + σ * d ∈ I`
  have hquad_eq : (1 / 2 : ℝ) * (gI ⬝ᵥ (AZ *ᵥ gI)) =
      ∑ d ∈ primeProducts P, c d *
        ∑ n ∈ I.filter (fun n => n + σ * (d : ℤ) ∈ I),
          g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n := by
    have hdiag0 : ∀ m : ℤ, centeredWeight c P Set.univ I m m = 0 :=
      centeredWeight_self hP Set.univ I
    -- Split `gI ⬝ᵥ (AZ *ᵥ gI) = ∑ m ∈ I, ∑ n ∈ I, g m * g n * w m n` into `m < n` and `n < m`
    have hdouble : gI ⬝ᵥ (AZ *ᵥ gI) =
        ∑ p ∈ I ×ˢ I, g p.1 * g p.2 * centeredWeight c P Set.univ I p.1 p.2 := by
      simp only [dotProduct, Matrix.mulVec, gI, AZ, adjMatrix, Finset.mul_sum]
      rw [Finset.sum_product]
      rw [Finset.sum_coe_sort I (fun m => ∑ i : ↥I, g m * (centeredWeight c P Set.univ I m ↑i * g ↑i))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_coe_sort I (fun n => g m * (centeredWeight c P Set.univ I m n * g n))]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hlt_eq_gt :
        ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 < p.2),
          g p.1 * g p.2 * centeredWeight c P Set.univ I p.1 p.2 =
        ∑ p ∈ (I ×ˢ I).filter (fun p => p.2 < p.1),
          g p.1 * g p.2 * centeredWeight c P Set.univ I p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
      · intro p _; rw [centeredWeight_symm]; ring
    have hhalf : (1 / 2 : ℝ) * (gI ⬝ᵥ (AZ *ᵥ gI)) =
        ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 < p.2),
          g p.1 * g p.2 * centeredWeight c P Set.univ I p.1 p.2 := by
      rw [hdouble]
      have hpart : (I ×ˢ I) =
          ((I ×ˢ I).filter fun p => p.1 < p.2) ∪
          (((I ×ˢ I).filter fun p => p.2 < p.1) ∪ ((I ×ˢ I).filter fun p => p.1 = p.2)) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp; rcases lt_trichotomy p.1 p.2 with h | h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr (Or.inr ⟨hp, h⟩)
          · exact Or.inr (Or.inl ⟨hp, h⟩)
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      conv_lhs => rw [hpart]
      rw [Finset.sum_union, Finset.sum_union]
      · have hzero : ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 = p.2),
            g p.1 * g p.2 * centeredWeight c P Set.univ I p.1 p.2 = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, hdiag0, mul_zero]
        rw [hzero, add_zero, ← hlt_eq_gt]; ring
      · exact Finset.disjoint_left.mpr fun p h1 h2 => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      · exact Finset.disjoint_left.mpr fun p h1 h2 => by
          have hlt := (Finset.mem_filter.mp h1).2
          rcases Finset.mem_union.mp h2 with h | h <;>
            [have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp h).2] <;> omega
    -- Match `p = (m, n)` with `m < n` against `(d, n)` via `n' = n + σ * d`
    rw [hhalf]
    have hinner_eq : ∀ d ∈ primeProducts P,
        c d * ∑ n ∈ I.filter (fun n => n + σ * (d : ℤ) ∈ I),
          g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n =
        ∑ n ∈ I.filter (fun n => n + σ * (d : ℤ) ∈ I),
          c d * (g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n) :=
      fun d _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hinner_eq]
    rw [Finset.sum_sigma' (primeProducts P) (fun d => I.filter (fun n => n + σ * (d : ℤ) ∈ I))
      (fun d n => c d * (g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n))]
    -- Filter `p ∈ I ×ˢ I` with `p.1 < p.2` to those with `(p.2 - p.1).natAbs ∈ primeProducts P`
    have hfilt_eq :
        ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 < p.2),
          g p.1 * g p.2 * centeredWeight c P Set.univ I p.1 p.2 =
        ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 < p.2 ∧ (p.1 - p.2).natAbs ∈ primeProducts P),
          g p.1 * g p.2 * centeredWeight c P Set.univ I p.1 p.2 := by
      have hsub : (I ×ˢ I).filter (fun p => p.1 < p.2 ∧ (p.1 - p.2).natAbs ∈ primeProducts P) ⊆
          (I ×ˢ I).filter (fun p => p.1 < p.2) := fun p hp =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
      rw [← Finset.sum_subset hsub]
      intro p hp hnot
      have h1 := (Finset.mem_filter.mp hp).1; have hlt := (Finset.mem_filter.mp hp).2
      have hnotD : (p.1 - p.2).natAbs ∉ primeProducts P := fun hD =>
        hnot (Finset.mem_filter.mpr ⟨h1, hlt, hD⟩)
      simp [centeredWeight, hnotD]
    rw [hfilt_eq]
    rcases hσ with rfl | rfl
    · -- `σ = 1`: bijection `p = (n, n + d) ↔ ⟨d, n⟩`
      refine (Finset.sum_bij (fun (dn : Σ _ : ℕ, ℤ) _ => (dn.2, dn.2 + (dn.1 : ℤ))) ?_ ?_ ?_ ?_).symm
      · intro dn hdn
        obtain ⟨hd, hn⟩ := Finset.mem_sigma.mp hdn
        obtain ⟨hnI, hndI⟩ := Finset.mem_filter.mp hn
        have hd_pos : 0 < dn.1 := pos_of_mem_primeProducts hP hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hnI, by simpa using hndI⟩, by omega, ?_⟩
        have habs : (dn.2 - (dn.2 + (dn.1 : ℤ))).natAbs = dn.1 := by
          rw [show dn.2 - (dn.2 + (dn.1 : ℤ)) = -(dn.1 : ℤ) by ring, Int.natAbs_neg, Int.natAbs_natCast]
        rwa [habs]
      · intro a _ b _ h
        have h1 : a.2 = b.2 := congrArg Prod.fst h
        have h2 : a.2 + (a.1 : ℤ) = b.2 + (b.1 : ℤ) := congrArg Prod.snd h
        have hd : a.1 = b.1 := by omega
        rcases a with ⟨d1, n1⟩; rcases b with ⟨d2, n2⟩; dsimp only at hd h1; subst hd; subst h1; rfl
      · intro p hp
        obtain ⟨hprod, hlt, hD⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
        let d : ℕ := (p.1 - p.2).natAbs
        have hadd : p.1 + (d : ℤ) = p.2 := by
          have : p.2 - p.1 = (d : ℤ) := by
            dsimp only [d]; rw [show p.1 - p.2 = -(p.2 - p.1) by ring, Int.natAbs_neg]
            exact (Int.natAbs_of_nonneg (by omega)).symm
          linarith
        refine ⟨⟨d, p.1⟩, Finset.mem_sigma.mpr ⟨hD, Finset.mem_filter.mpr ⟨h1, by simpa [hadd] using h2⟩⟩,
          Prod.ext rfl hadd⟩
      · intro dn hdn
        obtain ⟨hd, hn⟩ := Finset.mem_sigma.mp hdn
        obtain ⟨hnI, hndI⟩ := Finset.mem_filter.mp hn
        have hd_pos : 0 < dn.1 := pos_of_mem_primeProducts hP hd
        have habs : (dn.2 - (dn.2 + (dn.1 : ℤ))).natAbs = dn.1 := by
          rw [show dn.2 - (dn.2 + (dn.1 : ℤ)) = -(dn.1 : ℤ) by ring, Int.natAbs_neg, Int.natAbs_natCast]
        have hmin : min dn.2 (dn.2 + (dn.1 : ℤ)) = dn.2 := min_eq_left (by omega)
        have hdiff : dn.2 + (dn.1 : ℤ) - dn.2 = (dn.1 : ℤ) := by ring
        have hcond : dn.2 ∈ I ∧ dn.2 + (dn.1 : ℤ) ∈ I ∧ dn.2 ∈ Set.univ ∧
            dn.2 + (dn.1 : ℤ) ∈ Set.univ ∧ (dn.2 - (dn.2 + (dn.1 : ℤ))).natAbs ∈ primeProducts P :=
          ⟨hnI, by simpa using hndI, trivial, trivial, habs.symm ▸ hd⟩
        unfold centeredWeight
        rw [ite_eq_left hcond, habs, hmin, hdiff]; simp only [one_mul]; ring
    · -- `σ = -1`: bijection `p = (n - d, n) ↔ ⟨d, n⟩`
      refine (Finset.sum_bij (fun (dn : Σ _ : ℕ, ℤ) _ => (dn.2 - (dn.1 : ℤ), dn.2)) ?_ ?_ ?_ ?_).symm
      · intro dn hdn
        obtain ⟨hd, hn⟩ := Finset.mem_sigma.mp hdn
        obtain ⟨hnI, hndI⟩ := Finset.mem_filter.mp hn
        have hd_pos : 0 < dn.1 := pos_of_mem_primeProducts hP hd
        have hmem1 : dn.2 - (dn.1 : ℤ) ∈ I := by simpa [sub_eq_add_neg] using hndI
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem1, hnI⟩, by omega, ?_⟩
        have habs : (dn.2 - (dn.1 : ℤ) - dn.2).natAbs = dn.1 := by
          rw [show dn.2 - (dn.1 : ℤ) - dn.2 = -(dn.1 : ℤ) by ring, Int.natAbs_neg, Int.natAbs_natCast]
        rwa [habs]
      · intro a _ b _ h
        have h2 : a.2 = b.2 := congrArg Prod.snd h
        have h1 : a.2 - (a.1 : ℤ) = b.2 - (b.1 : ℤ) := congrArg Prod.fst h
        have hd : a.1 = b.1 := by omega
        rcases a with ⟨d1, n1⟩; rcases b with ⟨d2, n2⟩; dsimp only at hd h2; subst hd; subst h2; rfl
      · intro p hp
        obtain ⟨hprod, hlt, hD⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
        let d : ℕ := (p.1 - p.2).natAbs
        have hsub : p.2 - (d : ℤ) = p.1 := by
          have : p.2 - p.1 = (d : ℤ) := by
            dsimp only [d]; rw [show p.1 - p.2 = -(p.2 - p.1) by ring, Int.natAbs_neg]
            exact (Int.natAbs_of_nonneg (by omega)).symm
          linarith
        refine ⟨⟨d, p.2⟩, Finset.mem_sigma.mpr ⟨hD, Finset.mem_filter.mpr ⟨h2, by
          rw [show p.2 + -1 * (d : ℤ) = p.1 by linarith]; exact h1⟩⟩, Prod.ext hsub rfl⟩
      · intro dn hdn
        obtain ⟨hd, hn⟩ := Finset.mem_sigma.mp hdn
        obtain ⟨hnI, hndI⟩ := Finset.mem_filter.mp hn
        have hd_pos : 0 < dn.1 := pos_of_mem_primeProducts hP hd
        have hmem1 : dn.2 - (dn.1 : ℤ) ∈ I := by simpa [sub_eq_add_neg] using hndI
        have hd_s : (dn.1 : ℤ) ∈ signedPrimeProducts P := by
          rwa [mem_signedPrimeProducts_iff, Int.natAbs_natCast]
        have hdiff : dn.2 - (dn.2 - (dn.1 : ℤ)) = (dn.1 : ℤ) := by ring
        rw [centeredWeight_eq_right hP Set.univ I hmem1 hnI trivial trivial (hdiff.symm ▸ hd_s),
          hdiff, Int.natAbs_natCast]
        have hrew : dn.2 + -1 * (dn.1 : ℤ) = dn.2 - (dn.1 : ℤ) := by ring
        rw [hrew]; ring
  -- Now bound the boundary difference `∑_{d ∈ D} c d * ∑_{n ∈ I, n + σ d ∉ I} ...` by `|D| * H_nat ≤ H_nat²`
  rw [hquad_eq, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ d ∈ primeProducts P,
      |c d * (∑ n ∈ I, g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n) -
       c d * (∑ n ∈ I.filter (fun n => n + σ * (d : ℤ) ∈ I),
        g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n)| ≤
      (H_nat : ℝ) := by
    intro d hd
    rw [← mul_sub, abs_mul]
    have hdiff_sum :
        (∑ n ∈ I, g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n) -
        (∑ n ∈ I.filter (fun n => n + σ * (d : ℤ) ∈ I),
          g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n) =
        ∑ n ∈ I.filter (fun n => n + σ * (d : ℤ) ∉ I),
          g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n := by
      have hsplit := Finset.sum_filter_add_sum_filter_not I (fun n => n + σ * (d : ℤ) ∈ I)
        (fun n => g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n)
      linarith
    rw [hdiff_sum]
    have hd_s : (d : ℤ) ∈ signedPrimeProducts P := by rwa [mem_signedPrimeProducts_iff, Int.natAbs_natCast]
    have hsum_le : |∑ n ∈ I.filter (fun n => n + σ * (d : ℤ) ∉ I),
        g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n| ≤
        ((I.filter (fun n => n + σ * (d : ℤ) ∉ I)).card : ℝ) := by
      calc _ ≤ ∑ n ∈ I.filter (fun n => n + σ * (d : ℤ) ∉ I),
              |g n * g (n + σ * (d : ℤ)) * ∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ I.filter (fun n => n + σ * (d : ℤ) ∉ I), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul, abs_mul]
            have h1 := hg n; have h2 := hg (n + σ * (d : ℤ))
            have h3 := abs_prod_centeredFactor_le_one hP hd_s n
            have h12 : |g n| * |g (n + σ * (d : ℤ))| ≤ 1 := by
              nlinarith [abs_nonneg (g n), abs_nonneg (g (n + σ * (d : ℤ)))]
            nlinarith [abs_nonneg (∏ k : Fin J', centeredFactor (dPrime P (d : ℤ) k) n)]
        _ = _ := by simp
    have hcard_le_d : (I.filter (fun n => n + σ * (d : ℤ) ∉ I)).card ≤ d := by
      rcases hσ with rfl | rfl
      · have hsub : I.filter (fun n => n + 1 * (d : ℤ) ∉ I) ⊆ Finset.Icc (b + 1 - (d : ℤ)) b := by
          intro n hn
          obtain ⟨hnI, hnot⟩ := Finset.mem_filter.mp hn
          obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hnI
          simp only [I, Finset.mem_Icc, not_and_or, not_le] at hnot
          refine Finset.mem_Icc.mpr ⟨?_, hb⟩
          rcases hnot with h1 | h2 <;> omega
        exact (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
      · have hsub : I.filter (fun n => n + -1 * (d : ℤ) ∉ I) ⊆ Finset.Icc a (a + (d : ℤ) - 1) := by
          intro n hn
          obtain ⟨hnI, hnot⟩ := Finset.mem_filter.mp hn
          obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hnI
          simp only [I, Finset.mem_Icc, not_and_or, not_le] at hnot
          refine Finset.mem_Icc.mpr ⟨ha, ?_⟩
          rcases hnot with h1 | h2 <;> omega
        exact (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
    have hle_H : ((I.filter (fun n => n + σ * (d : ℤ) ∉ I)).card : ℝ) ≤ (H_nat : ℝ) := by
      exact_mod_cast hcard_le_d.trans (hHmax d hd)
    calc |c d| * |∑ n ∈ I.filter (fun n => n + σ * (d : ℤ) ∉ I), _|
        ≤ 1 * (H_nat : ℝ) := mul_le_mul (hc d) (hsum_le.trans hle_H) (abs_nonneg _) zero_le_one
      _ = (H_nat : ℝ) := one_mul _
  have hD_card : ((primeProducts P).card : ℝ) ≤ (H_nat : ℝ) := by
    have hsub : primeProducts P ⊆ Finset.Icc 1 H_nat := fun d hd =>
      Finset.mem_Icc.mpr ⟨pos_of_mem_primeProducts hP hd, hHmax d hd⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  calc |∑ d ∈ primeProducts P, _|
      ≤ ∑ d ∈ primeProducts P, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ primeProducts P, (H_nat : ℝ) := Finset.sum_le_sum hterm_le
    _ = ((primeProducts P).card : ℝ) * (H_nat : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H_nat : ℝ) * (H_nat : ℝ) := mul_le_mul_of_nonneg_right hD_card (Nat.cast_nonneg _)
    _ = (H_nat : ℝ) ^ 2 := by ring

/-- Concrete non-vacuity witness for `exists_crt_residue_shift` on `Q = {3, 5}` with residues
`b(3) = 1, b(5) = 2`. -/
example : ∃ B : ℤ, (3 : ℤ) ∣ B - 1 ∧ (5 : ℤ) ∣ B - 2 := by
  obtain ⟨B, hB⟩ := exists_crt_residue_shift (Q := {3, 5})
    (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> decide)
    (fun p => if p = 3 then 1 else 2)
  exact ⟨B, by simpa using hB 3 (by simp), by simpa using hB 5 (by simp)⟩

end

end BallotBessel.PilatteDecoupling
