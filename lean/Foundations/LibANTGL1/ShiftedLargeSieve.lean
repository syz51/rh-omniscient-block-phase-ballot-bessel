/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-ANT-GL1` (`standalone-formalization`):
Shifted-Interval Additive & Multiplicative Large Sieves (`ShiftedLargeSieve`).

Extends `OpenAI.PrimeGaps.{AdditiveSieve,MultiplicativeSieve}` from `[0, N)` to
arbitrary shifted intervals `Finset.Ico M (M + L)` and `Finset.Icc a b` with sharp length
factor `L + Q² · harmonic(Q²)` (independent of the left endpoint `M`), plus shifted bilinear
multiplicative large sieves and the elementary harmonic-to-logarithm upper bound
`(harmonic n : ℝ) ≤ 1 + Real.log n`.
-/
import OpenAI.PrimeGaps.MultiplicativeSieve
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

noncomputable section

open Complex Real Finset
open OpenAI.PrimeGaps
open scoped BigOperators Classical ComplexConjugate

namespace Foundations.LibANTGL1

/-! ## Section 1: Shifted Exponential & Character Sums -/

/-- Character sum over an arbitrary finite set of natural numbers `S`. -/
def finsetCharacterSum {q : ℕ} (S : Finset ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ S, a n * χ ((n : ℕ) : ZMod q)

/-- Modular additive Fourier sum over an arbitrary finite set `S`. -/
def finsetModularFourierSum {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) (u : ZMod q) : ℂ :=
  ∑ n ∈ S, a n * ZMod.stdAddChar (((n : ℕ) : ZMod q) * u)

/-- Reindexing `Finset.Ico M (M + L)` onto `Fin L` via `k ↦ M + k.val`. -/
lemma sum_Ico_eq_sum_fin {β : Type*} [AddCommMonoid β] (M L : ℕ) (f : ℕ → β) :
    ∑ n ∈ Finset.Ico M (M + L), f n = ∑ k : Fin L, f (M + k.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (M + k))]
  symm
  refine Finset.sum_bij (fun k _ => M + k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico]
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro n hn
    rw [Finset.mem_Ico] at hn
    refine ⟨n - M, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

/-- Shifting an exponential sum on `[M, M + L)` pulls out a unit-modulus phase `bvExp (M * r)`. -/
lemma sum_Ico_bvExp_eq_phase_mul (M L : ℕ) (a : ℕ → ℂ) (r : ℝ) :
    ∑ n ∈ Finset.Ico M (M + L), a n * bvExp ((n : ℝ) * r) =
      bvExp ((M : ℝ) * r) * ∑ k : Fin L, a (M + k.val) * bvExp ((k.val : ℝ) * r) := by
  rw [sum_Ico_eq_sum_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have harg : ((M + k.val : ℕ) : ℝ) * r = (M : ℝ) * r + (k.val : ℝ) * r := by
    push_cast; ring
  rw [harg, bvExp_add]
  ring

/-- Shifted rational additive large sieve on `Finset.Ico M (M + L)` with sharp length `L`. -/
theorem rational_additive_large_sieve_Ico (s : Finset ℚ) {Q : ℕ} (hQ : 0 < Q)
    (hs : ∀ r ∈ s, 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q) (M L : ℕ) (a : ℕ → ℂ) :
    (∑ r ∈ s, ‖∑ n ∈ Finset.Ico M (M + L), a n * bvExp ((n : ℝ) * (r : ℝ))‖ ^ 2) ≤
      ((L : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)) *
        (∑ n ∈ Finset.Ico M (M + L), ‖a n‖ ^ 2) := by
  have h1 : (∑ r ∈ s, ‖∑ n ∈ Finset.Ico M (M + L), a n * bvExp ((n : ℝ) * (r : ℝ))‖ ^ 2) =
      ∑ r ∈ s, ‖∑ k : Fin L, a (M + k.val) * bvExp ((k.val : ℝ) * (r : ℝ))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_Ico_bvExp_eq_phase_mul, norm_mul, norm_bvExp, one_mul]
  rw [h1, sum_Ico_eq_sum_fin M L (fun n => ‖a n‖ ^ 2)]
  exact rational_additive_large_sieve s hQ hs L (fun k : Fin L => a (M + k.val))

/-! ## Section 2: Shifted Multiplicative & Bilinear Large Sieves -/

/-- Gauss-sum expansion of `finsetCharacterSum S a χ` for any primitive character `χ`. -/
theorem primitive_character_gauss_expansion_finset {q : ℕ} [NeZero q]
    (S : Finset ℕ) (a : ℕ → ℂ) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    gaussSum χ⁻¹ ZMod.stdAddChar * finsetCharacterSum S a χ =
      ∑ u : (ZMod q)ˣ, finsetModularFourierSum (q := q) S a (u : ZMod q) * (χ⁻¹) u := by
  have hg (n : ℕ) := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
    (primitive_inverse hχ) ((n : ℕ) : ZMod q)
  simp only [inv_inv] at hg
  unfold finsetCharacterSum
  rw [Finset.mul_sum]
  calc
    _ = ∑ n ∈ S, a n * gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift ((n : ℕ) : ZMod q)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hg]; ring
    _ = ∑ x : ZMod q, (χ⁻¹) x * finsetModularFourierSum S a x := by
      simp only [gaussSum, AddChar.mulShift_apply, Finset.mul_sum, finsetModularFourierSum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun n _ => by ring
    _ = ∑ u : (ZMod q)ˣ, (χ⁻¹) u * finsetModularFourierSum (q := q) S a (u : ZMod q) :=
      multiply_sum_units _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun u _ => by ring

/-- Per-modulus primitive character energy bound for arbitrary finite support `S`. -/
theorem primitive_character_energy_le_finset {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) :
    (q : ℝ) / (q.totient : ℝ) *
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ‖finsetCharacterSum S a χ‖ ^ 2) ≤
      ∑ u : (ZMod q)ˣ, ‖finsetModularFourierSum (q := q) S a (u : ZMod q)‖ ^ 2 := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hs : (q : ℝ) *
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ‖finsetCharacterSum S a χ‖ ^ 2) ≤
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖finsetModularFourierSum (q := q) S a (u : ZMod q)‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
            ‖∑ u : (ZMod q)ˣ, finsetModularFourierSum (q := q) S a (u : ZMod q) * (χ⁻¹) u‖ ^ 2 := by
        refine Finset.sum_congr rfl fun χ hχ => ?_
        have hp := (Finset.mem_filter.mp hχ).2
        have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) (primitive_character_gauss_expansion_finset S a hp)
        rwa [norm_mul, mul_pow, primitive_gauss_norm_sq (primitive_inverse hp)] at h
      _ ≤ ∑ χ : DirichletCharacter ℂ q,
            ‖∑ u : (ZMod q)ˣ, finsetModularFourierSum (q := q) S a (u : ZMod q) * (χ⁻¹) u‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ χ : DirichletCharacter ℂ q,
            ‖∑ u : (ZMod q)ˣ, finsetModularFourierSum (q := q) S a (u : ZMod q) * χ u‖ ^ 2 :=
        Fintype.sum_bijective (fun χ : DirichletCharacter ℂ q => χ⁻¹)
          inv_involutive.bijective _ _ (fun _ => rfl)
      _ ≤ _ := character_transform_bound _
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)

/-- Rewrite `finsetModularFourierSum` in terms of `bvExp` at `unitFrequency u`. -/
lemma finsetModularFourierSum_eq_bvExp {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ)
    (u : (ZMod q)ˣ) :
    finsetModularFourierSum (q := q) S a (u : ZMod q) =
      ∑ n ∈ S, a n * bvExp ((n : ℝ) * (unitFrequency u : ℝ)) := by
  unfold finsetModularFourierSum
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have he : ((n * u.val.val : ℕ) : ZMod q) = ((n : ℕ) : ZMod q) * (u : ZMod q) := by simp
  rw [← he]
  have hh := ZMod.stdAddChar_coe (N := q) ((n * u.val.val : ℕ) : ℤ)
  simp only [Int.cast_natCast] at hh
  rw [hh]
  unfold bvExp unitFrequency
  push_cast
  congr 1
  ring

/-- **Shifted Multiplicative Large Sieve on `Finset.Ico M (M + L)`:**
Unconditional sharp bound with length factor `L + Q² · harmonic(Q²)` independent of `M`. -/
theorem multiplicative_large_sieve_Ico (Q M L : ℕ) (a : ℕ → ℂ) :
    primitiveCharacterMean Q (fun _ χ => ‖finsetCharacterSum (Finset.Ico M (M + L)) a χ‖ ^ 2) ≤
      ((L : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)) *
        (∑ n ∈ Finset.Ico M (M + L), ‖a n‖ ^ 2) := by
  unfold primitiveCharacterMean
  by_cases hQ : Q = 0
  · subst Q
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul, add_zero]
    positivity
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ
  let s : Finset ℚ := Finset.univ.image (fareyFrequency (Q := Q))
  have hs : ∀ r ∈ s, 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q := by
    intro r hr
    obtain ⟨⟨q, u⟩, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(unitFrequency_bounds u).1, (unitFrequency_bounds u).2, by
      rw [fareyFrequency, unitFrequency_den]; omega⟩
  calc
    _ ≤ ∑ q : Fin Q, ∑ u : (ZMod (q.val + 1))ˣ,
          ‖finsetModularFourierSum (q := q.val + 1) (Finset.Ico M (M + L)) a (u : ZMod (q.val + 1))‖ ^ 2 :=
      Finset.sum_le_sum fun _ _ => primitive_character_energy_le_finset _ a
    _ = ∑ r ∈ s, ‖∑ n ∈ Finset.Ico M (M + L), a n * bvExp ((n : ℝ) * (r : ℝ))‖ ^ 2 := by
      dsimp only [s]
      rw [Finset.sum_image (fareyFrequency_injective Q).injOn, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ => ?_
      rw [finsetModularFourierSum_eq_bvExp]
      rfl
    _ ≤ _ := rational_additive_large_sieve_Ico s hQpos hs M L a

/-- **Shifted Multiplicative Large Sieve on Closed Intervals `Finset.Icc a b`:**
Sharp length factor `(b + 1 - a) + Q² · harmonic(Q²)`. -/
theorem multiplicative_large_sieve_Icc (Q a b : ℕ) (f : ℕ → ℂ) :
    primitiveCharacterMean Q (fun _ χ => ‖finsetCharacterSum (Finset.Icc a b) f χ‖ ^ 2) ≤
      (((b + 1 - a : ℕ) : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)) *
        (∑ n ∈ Finset.Icc a b, ‖f n‖ ^ 2) := by
  by_cases hab : a ≤ b
  · have hIcc : Finset.Icc a b = Finset.Ico a (a + (b + 1 - a)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    exact multiplicative_large_sieve_Ico Q a (b + 1 - a) f
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp]
    have hzero : primitiveCharacterMean Q (fun _ χ => ‖finsetCharacterSum ∅ f χ‖ ^ 2) = 0 := by
      unfold primitiveCharacterMean finsetCharacterSum
      simp
    rw [hzero, Finset.sum_empty, mul_zero]

/-- **Shifted Bilinear Multiplicative Large Sieve on `Ico M₁ (M₁ + L₁)` × `Ico M₂ (M₂ + L₂)`:**
Combines `primitiveCharacterMean_cauchy` with `multiplicative_large_sieve_Ico`. -/
theorem bilinear_multiplicative_large_sieve_Ico (Q M₁ L₁ M₂ L₂ : ℕ) (a b : ℕ → ℂ) :
    (primitiveCharacterMean Q (fun _ χ =>
      ‖finsetCharacterSum (Finset.Ico M₁ (M₁ + L₁)) a χ *
        finsetCharacterSum (Finset.Ico M₂ (M₂ + L₂)) b χ‖)) ^ 2 ≤
      (((L₁ : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)) *
        (∑ m ∈ Finset.Ico M₁ (M₁ + L₁), ‖a m‖ ^ 2)) *
      (((L₂ : ℝ) + (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)) *
        (∑ n ∈ Finset.Ico M₂ (M₂ + L₂), ‖b n‖ ^ 2)) := by
  have h := primitiveCharacterMean_cauchy (Q := Q)
    (fun _ χ => ‖finsetCharacterSum (Finset.Ico M₁ (M₁ + L₁)) a χ‖)
    (fun _ χ => ‖finsetCharacterSum (Finset.Ico M₂ (M₂ + L₂)) b χ‖)
  simp only [norm_mul]
  exact h.trans (mul_le_mul
    (multiplicative_large_sieve_Ico Q M₁ L₁ a)
    (multiplicative_large_sieve_Ico Q M₂ L₂ b)
    (primitiveCharacterMean_nonneg _ (fun _ _ => sq_nonneg _))
    ((primitiveCharacterMean_nonneg _ (fun _ _ => sq_nonneg _)).trans
      (multiplicative_large_sieve_Ico Q M₁ L₁ a)))

/-! ## Section 3: Elementary Harmonic-to-Logarithm Bound -/

/-- Elementary harmonic bound: for all `n ≥ 1`, `(harmonic n : ℝ) ≤ 1 + Real.log n`. -/
theorem harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [harmonic]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hstep : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have hdiv : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']; ring
      have hexp : (k : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-(1 / ((k : ℝ) + 1))) := by
        rw [hdiv]
        have := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
        linarith
      have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
      rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp] at hlog
      linarith
    have hharm : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
      rw [harmonic_succ]
      push_cast
      ring
    rw [hharm]
    push_cast
    linarith

/-- Logarithmic form of the shifted multiplicative large sieve for `Q ≥ 1`:
`(harmonic (Q^2) : ℝ) ≤ 1 + 2 * Real.log Q`. -/
theorem multiplicative_large_sieve_Ico_log {Q : ℕ} (hQ : 1 ≤ Q) (M L : ℕ) (a : ℕ → ℂ) :
    primitiveCharacterMean Q (fun _ χ => ‖finsetCharacterSum (Finset.Ico M (M + L)) a χ‖ ^ 2) ≤
      ((L : ℝ) + (Q : ℝ) ^ 2 * (1 + 2 * Real.log (Q : ℝ))) *
        (∑ n ∈ Finset.Ico M (M + L), ‖a n‖ ^ 2) := by
  have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
  have hlog : (harmonic (Q ^ 2) : ℝ) ≤ 1 + 2 * Real.log (Q : ℝ) := by
    have h := harmonic_le_one_add_log hQ2
    have hcast : ((Q ^ 2 : ℕ) : ℝ) = (Q : ℝ) ^ (2 : ℕ) := by push_cast; rfl
    rw [hcast, Real.log_pow] at h
    simpa [Nat.cast_ofNat] using h
  refine (multiplicative_large_sieve_Ico Q M L a).trans ?_
  gcongr

/-! ## Section 4: Concrete Non-Vacuity Witnesses -/

/-- Witness 1: Shifted multiplicative large sieve on `[10, 14)` (`M = 10, L = 4, Q = 3`)
with sharp length `4` (independent of `M = 10`), plus logarithmic form. -/
example :
    primitiveCharacterMean 3
      (fun _ χ => ‖finsetCharacterSum (Finset.Ico (10 : ℕ) 14) (fun n => (n : ℂ)) χ‖ ^ 2) ≤
      ((4 : ℝ) + (3 : ℝ) ^ 2 * (1 + 2 * Real.log (3 : ℝ))) *
        (∑ n ∈ Finset.Ico (10 : ℕ) 14, ‖(n : ℂ)‖ ^ 2) := by
  simpa using multiplicative_large_sieve_Ico_log (Q := 3) (by omega) 10 4 (fun n => (n : ℂ))

/-- Witness 2: Shifted closed-interval multiplicative large sieve on `[5, 8]` (`Q = 2`). -/
example :
    primitiveCharacterMean 2
      (fun _ χ => ‖finsetCharacterSum (Finset.Icc (5 : ℕ) 8) (fun _ => (1 : ℂ)) χ‖ ^ 2) ≤
      (((8 + 1 - 5 : ℕ) : ℝ) + (2 : ℝ) ^ 2 * (harmonic (2 ^ 2) : ℝ)) *
        (∑ _n ∈ Finset.Icc (5 : ℕ) 8, ‖(1 : ℂ)‖ ^ 2) :=
  multiplicative_large_sieve_Icc 2 5 8 (fun _ => (1 : ℂ))

end Foundations.LibANTGL1
