/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.LinearSievePairs
import BallotBessel.PilatteWalks.ParamsAndPrimeFamily
import BallotBessel.PilatteWalks.PrimeFamily
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circle-Method Parseval & Subblock Prime-Product Helpers (`CircleMethodParseval`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) foundations for Pilatte Appendix C:
1. `intervalIntegral_finset_sum_normed`: finite-sum linearity of `intervalIntegral` for any normed
   space (used for both `ℝ` and `ℂ`).
2. `integral_bvExp_int` & `integral_comp_mul_nat_periodic`: orthogonality and dilation invariance
   of `[0, 1]` integrals for `1`-periodic functions.
3. `parseval_fourth_moment_le`: signed Parseval fourth-moment inequality for `Q(α)`.
4. `subblockProducts`, `sum_inv_subblockProducts_le`, `div_totient_subblock_le_two`,
   `pilatte_H0_large`, `pilatteVMax_ge_one`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open OpenAI.PrimeGaps
open HardGapBarrier1.ShellLowerBound
open BallotBessel.PilatteWalks

noncomputable section

/-! ## Part 1: Finite-Sum Linearity, Orthogonality & Parseval Fourth Moment -/

/-- Finite-sum integrability for `IntervalIntegrable` in any normed space `E`. -/
lemma intervalIntegrable_finset_sum_normed {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have heq : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      funext t; exact Finset.sum_insert his
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Finite-sum linearity of `intervalIntegral` in any Banach space `E`. -/
lemma intervalIntegral_finset_sum_normed {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    have hi := hf i (Finset.mem_insert_self i s)
    have hs := intervalIntegrable_finset_sum_normed fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add hi hs, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Exact orthogonality of `bvExp` on `[0, 1]`: `∫_0^1 e(k α) dα = 1_{k = 0}` for `k : ℤ`. -/
lemma integral_bvExp_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, bvExp ((k : ℝ) * α) = if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [bvExp_zero]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    have hrew : (fun α : ℝ => bvExp ((k : ℝ) * α)) = fun α : ℝ => Complex.exp (c * (α : ℂ)) := by
      ext α; unfold bvExp; dsimp only [c]; push_cast; congr 1; ring
    rw [hrew, integral_exp_mul_complex hc]
    have h1 : Complex.exp c = 1 := by
      have harg : c = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by dsimp only [c]; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]

/-- Dilation invariance of `[0, 1]` integrals for `1`-periodic real functions and `h ≥ 1`. -/
lemma integral_comp_mul_nat_periodic {f : ℝ → ℝ} (hf_per : ∀ x, f (x + 1) = f x)
    (hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b) {h : ℕ} (hh : 1 ≤ h) :
    ∫ α in (0 : ℝ)..1, f ((h : ℝ) * α) = ∫ α in (0 : ℝ)..1, f α := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hcomp := intervalIntegral.integral_comp_mul_left (f := f) (a := (0 : ℝ)) (b := 1)
    (c := (h : ℝ)) hh_pos.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hper_k : ∀ m : ℕ, ∀ x : ℝ, f (x + (m : ℝ)) = f x := by
    intro m; induction m with
    | zero => intro x; simp
    | succ j ihj => intro x; push_cast; rw [← add_assoc, hf_per, ihj]
  have hsum : ∀ n : ℕ, ∫ u in (0 : ℝ)..(n : ℝ), f u = (n : ℝ) * ∫ u in (0 : ℝ)..1, f u := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf_int 0 (k : ℝ)) (hf_int (k : ℝ) ((k + 1 : ℕ) : ℝ))
      have hshift : ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), f u = ∫ u in (0 : ℝ)..1, f u := by
        have hsub := intervalIntegral.integral_comp_add_right (f := f) (a := (0 : ℝ)) (b := 1) (k : ℝ)
        simp only [zero_add, show (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring] at hsub
        rw [← hsub]
        exact intervalIntegral.integral_congr fun x _ => hper_k k x
      rw [← hadd, ih, hshift]; push_cast; ring
  rw [hcomp, hsum h]; field_simp [hh_pos.ne']

/-- Parseval fourth-moment bound for `Q(α) = ∑_{d ∈ D} (c d / d) e(d α)` with `|c d| ≤ 1`. -/
lemma parseval_fourth_moment_le {M : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ M)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1) :
    let Q : ℝ → ℂ := fun α => ∑ d ∈ D, ((c d / (d : ℝ) : ℝ) : ℂ) * bvExp ((d : ℝ) * α)
    ∫ α in (0 : ℝ)..1, ‖Q α‖ ^ 4 ≤
      (∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2) ^ 2 +
      2 * ∑ m ∈ Finset.Icc 1 M,
        (∑ d₁ ∈ D, ∑ d₂ ∈ D, if d₁ = d₂ + m then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0) ^ 2 := by
  intro Q
  let A : ℤ → ℝ := fun m =>
    ∑ d₁ ∈ D, ∑ d₂ ∈ D,
      if (d₁ : ℤ) - (d₂ : ℤ) = m then (c d₁ * c d₂) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0
  let S : ℝ → ℂ := fun α => ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (A m : ℂ) * bvExp ((m : ℝ) * α)
  have hQsq : ∀ α : ℝ, (‖Q α‖ ^ 2 : ℂ) = S α := fun α => by
    have hmul : (‖Q α‖ ^ 2 : ℂ) = Q α * starRingEnd ℂ (Q α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hmul]; dsimp only [Q, S]
    rw [map_sum, Finset.sum_mul]
    have hprod : ∑ d₁ ∈ D, ((c d₁ / (d₁ : ℝ) : ℝ) : ℂ) * bvExp ((d₁ : ℝ) * α) *
          ∑ d₂ ∈ D, starRingEnd ℂ (((c d₂ / (d₂ : ℝ) : ℝ) : ℂ) * bvExp ((d₂ : ℝ) * α)) =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, (((c d₁ * c d₂) / ((d₁ : ℝ) * (d₂ : ℝ)) : ℝ) : ℂ) *
          bvExp ((((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : ℝ) * α) := by
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      have hconj : starRingEnd ℂ (bvExp ((d₂ : ℝ) * α)) = bvExp (-((d₂ : ℝ) * α)) := by
        unfold bvExp; rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
      rw [hconj]
      have hre : (((c d₁ / (d₁ : ℝ) : ℝ) : ℂ) * ((c d₂ / (d₂ : ℝ) : ℝ) : ℂ)) =
          (((c d₁ * c d₂) / ((d₁ : ℝ) * (d₂ : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      have hexp : bvExp ((d₁ : ℝ) * α) * bvExp (-((d₂ : ℝ) * α)) =
          bvExp ((((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : ℝ) * α) := by
        rw [← bvExp_add]; congr 1; push_cast; ring
      calc _ = (((c d₁ / (d₁ : ℝ) : ℝ) : ℂ) * ((c d₂ / (d₂ : ℝ) : ℝ) : ℂ)) *
              (bvExp ((d₁ : ℝ) * α) * bvExp (-((d₂ : ℝ) * α))) := by ring
        _ = _ := by rw [hre, hexp]
    rw [hprod]
    have hfib : ∀ d₁ ∈ D, ∀ d₂ ∈ D, (d₁ : ℤ) - (d₂ : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := fun d₁ h1 d₂ h2 => by
      have ha := hD d₁ h1; have hb := hD d₂ h2; rw [Finset.mem_Icc]; constructor <;> omega
    have hrhs : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (A m : ℂ) * bvExp ((m : ℝ) * α) =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if (d₁ : ℤ) - (d₂ : ℤ) = m then
            (((c d₁ * c d₂) / ((d₁ : ℝ) * (d₂ : ℝ)) : ℝ) : ℂ) * bvExp ((m : ℝ) * α)
          else 0 := by
      have h1 : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (A m : ℂ) * bvExp ((m : ℝ) * α) =
            ∑ d₁ ∈ D, ∑ d₂ ∈ D,
              if (d₁ : ℤ) - (d₂ : ℤ) = m then
                (((c d₁ * c d₂) / ((d₁ : ℝ) * (d₂ : ℝ)) : ℝ) : ℂ) * bvExp ((m : ℝ) * α)
              else 0 := fun m _ => by
        dsimp only [A]; push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₂ _ => by split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun d₁ h1 => Finset.sum_congr rfl fun d₂ h2 => ?_
    rw [Finset.sum_ite_eq (Finset.Icc (-(M : ℤ)) (M : ℤ)) ((d₁ : ℤ) - (d₂ : ℤ))]
    simp [hfib d₁ h1 d₂ h2]
  have hpars : ∫ α in (0 : ℝ)..1, ‖Q α‖ ^ 4 =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (A m) ^ 2 := by
    have hc_eq : ((∫ α in (0 : ℝ)..1, ‖Q α‖ ^ 4 : ℝ) : ℂ) =
        ((∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (A m) ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      have hpt : ∀ α : ℝ, ((‖Q α‖ ^ 4 : ℝ) : ℂ) = S α * starRingEnd ℂ (S α) := fun α => by
        have hSreal : starRingEnd ℂ (S α) = S α := by
          have h := hQsq α
          have h2 : ((‖Q α‖ ^ 2 : ℝ) : ℂ) = S α := by simpa [Complex.ofReal_pow] using h
          rw [← h2, Complex.conj_ofReal]
        have h2 : ((‖Q α‖ ^ 2 : ℝ) : ℂ) = S α := by simpa [Complex.ofReal_pow] using hQsq α
        calc ((‖Q α‖ ^ 4 : ℝ) : ℂ) = (((‖Q α‖ ^ 2 : ℝ) ^ 2 : ℝ) : ℂ) := by congr 1; ring
          _ = ((‖Q α‖ ^ 2 : ℝ) : ℂ) ^ 2 := Complex.ofReal_pow _ 2
          _ = S α * S α := by rw [h2, sq]
          _ = S α * starRingEnd ℂ (S α) := by rw [hSreal]
      simp_rw [hpt]
      have hexp_prod : ∀ α : ℝ, S α * starRingEnd ℂ (S α) =
          ∑ m₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ m₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ((A m₁ * A m₂ : ℝ) : ℂ) * bvExp (((m₁ - m₂ : ℤ) : ℝ) * α) := fun α => by
        dsimp only [S]; rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        have hconj : starRingEnd ℂ (bvExp ((m₂ : ℝ) * α)) = bvExp (-((m₂ : ℝ) * α)) := by
          unfold bvExp; rw [← Complex.exp_conj]; congr 1
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
        rw [hconj]
        have hexp : bvExp ((m₁ : ℝ) * α) * bvExp (-((m₂ : ℝ) * α)) = bvExp (((m₁ - m₂ : ℤ) : ℝ) * α) := by
          rw [← bvExp_add]; congr 1; push_cast; ring
        calc _ = ((A m₁ : ℂ) * (A m₂ : ℂ)) * (bvExp ((m₁ : ℝ) * α) * bvExp (-((m₂ : ℝ) * α))) := by ring
          _ = _ := by rw [hexp]; push_cast; rfl
      simp_rw [hexp_prod]
      have hint_b : ∀ k : ℤ, IntervalIntegrable (fun α : ℝ => bvExp ((k : ℝ) * α)) volume 0 1 := fun k => by
        unfold bvExp; exact (Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 1
      rw [intervalIntegral_finset_sum_normed fun m₁ _ =>
            intervalIntegrable_finset_sum_normed fun m₂ _ => (hint_b (m₁ - m₂)).const_mul _]
      have hinner : ∀ m₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∫ α in (0 : ℝ)..1, ∑ m₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              ((A m₁ * A m₂ : ℝ) : ℂ) * bvExp (((m₁ - m₂ : ℤ) : ℝ) * α) =
            ((A m₁ ^ 2 : ℝ) : ℂ) := fun m₁ hm₁ => by
        rw [intervalIntegral_finset_sum_normed fun m₂ _ => (hint_b (m₁ - m₂)).const_mul _]
        simp_rw [intervalIntegral.integral_const_mul, integral_bvExp_int]
        have heq_ite : ∀ m₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ((A m₁ * A m₂ : ℝ) : ℂ) * (if m₁ - m₂ = 0 then (1 : ℂ) else 0) =
              if m₂ = m₁ then ((A m₁ ^ 2 : ℝ) : ℂ) else 0 := fun m₂ _ => by
          by_cases h : m₂ = m₁
          · subst h; simp [sq]
          · have hsub : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            simp [h, hsub]
        rw [Finset.sum_congr rfl heq_ite, Finset.sum_ite_eq' _ m₁]
        simp [hm₁]
      rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
    exact_mod_cast hc_eq
  rw [hpars]
  have hsymm : ∀ m : ℤ, A (-m) = A m := fun m => by
    dsimp only [A]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    have hiff : (d₂ : ℤ) - (d₁ : ℤ) = -m ↔ (d₁ : ℤ) - (d₂ : ℤ) = m := by omega
    by_cases h : (d₁ : ℤ) - (d₂ : ℤ) = m
    · have h' : (d₂ : ℤ) - (d₁ : ℤ) = -m := hiff.mpr h
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬ (d₂ : ℤ) - (d₁ : ℤ) = -m := fun hx => h (hiff.mp hx)
      simp only [h, h', ↓reduceIte]
  have hsplit_set : Finset.Icc (-(M : ℤ)) (M : ℤ) =
      insert (0 : ℤ) ((Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ))) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨hlo, hhi⟩
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · right; right; refine ⟨(-m).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; refine ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hnot0 : (0 : ℤ) ∉ (Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ)) ∪
      (Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; omega
  have hdisj_pn : Disjoint ((Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ))) :=
    Finset.disjoint_left.mpr fun m h1 h2 => by
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.mp h2
      have := (Finset.mem_Icc.mp hk1).1; have := (Finset.mem_Icc.mp hk2).1; omega
  rw [hsplit_set, Finset.sum_insert hnot0, Finset.sum_union hdisj_pn,
    Finset.sum_image (fun _ _ _ _ h => by exact_mod_cast h),
    Finset.sum_image (fun _ _ _ _ h => by omega)]
  simp_rw [hsymm]
  have hA0 : (A 0) ^ 2 ≤ (∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2) ^ 2 := by
    rw [← sq_abs (A 0)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    dsimp only [A]
    calc |∑ d₁ ∈ D, ∑ d₂ ∈ D, if (d₁ : ℤ) - (d₂ : ℤ) = 0 then (c d₁ * c d₂) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0|
        ≤ ∑ d₁ ∈ D, |∑ d₂ ∈ D, if (d₁ : ℤ) - (d₂ : ℤ) = 0 then (c d₁ * c d₂) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ D, (1 : ℝ) / (d₁ : ℝ) ^ 2 := Finset.sum_le_sum fun d₁ hd₁ => by
          have hite : ∀ d₂ ∈ D, (if (d₁ : ℤ) - (d₂ : ℤ) = 0 then (c d₁ * c d₂) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0) =
              if d₂ = d₁ then (c d₁ * c d₁) / ((d₁ : ℝ) ^ 2) else 0 := fun d₂ _ => by
            by_cases h : d₂ = d₁
            · subst h; simp [sq]
            · have : (d₁ : ℤ) - (d₂ : ℤ) ≠ 0 := by omega
              simp [h, this]
          rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' D d₁]
          simp only [hd₁, ↓reduceIte, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (d₁ : ℝ))]
          have hc1 : |c d₁| * |c d₁| ≤ 1 := by nlinarith [hc d₁, abs_nonneg (c d₁)]
          exact div_le_div_of_nonneg_right hc1 (sq_nonneg _)
  have hAm : ∀ m ∈ Finset.Icc 1 M,
      (A (m : ℤ)) ^ 2 ≤
        (∑ d₁ ∈ D, ∑ d₂ ∈ D, if d₁ = d₂ + m then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0) ^ 2 := fun m _ => by
    rw [← sq_abs (A (m : ℤ))]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    dsimp only [A]
    calc |∑ d₁ ∈ D, ∑ d₂ ∈ D, if (d₁ : ℤ) - (d₂ : ℤ) = (m : ℤ) then (c d₁ * c d₂) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0|
        ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            |if (d₁ : ℤ) - (d₂ : ℤ) = (m : ℤ) then (c d₁ * c d₂) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, if d₁ = d₂ + m then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0 :=
          Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => by
            have hiff : (d₁ : ℤ) - (d₂ : ℤ) = (m : ℤ) ↔ d₁ = d₂ + m := by omega
            simp only [hiff]
            by_cases h : d₁ = d₂ + m
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
                abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) by positivity)]
              have hc12 : |c d₁| * |c d₂| ≤ 1 := by
                nlinarith [hc d₁, hc d₂, abs_nonneg (c d₁), abs_nonneg (c d₂)]
              exact div_le_div_of_nonneg_right hc12 (by positivity)
            · simp [h]
  have hsum_pos := Finset.sum_le_sum hAm
  linarith

/-! ## Part 2: Subblock Prime Products & Pilatte Parameter Helpers -/

/-- Prime products `D_I = {∏_{j ∈ I} p_j : p_j ∈ P j}` for any subset `I : Finset (Fin J)`. -/
def subblockProducts {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J)) : Finset ℕ :=
  (Fintype.piFinset (fun j : I => P j.1)).image fun f => ∏ j : I, f j

lemma mem_subblockProducts_iff {J : ℕ} {P : Fin J → Finset ℕ} {I : Finset (Fin J)} {d : ℕ} :
    d ∈ subblockProducts P I ↔ ∃ f : I → ℕ, (∀ j : I, f j ∈ P j.1) ∧ ∏ j : I, f j = d := by
  simp [subblockProducts, Fintype.mem_piFinset]

/-- Sum of reciprocals over `subblockProducts P I` is bounded by `V ^ I.card`. -/
lemma sum_inv_subblockProducts_le {J : ℕ} {P : Fin J → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (I : Finset (Fin J)) :
    ∑ d ∈ subblockProducts P I, (1 : ℝ) / (d : ℝ) ≤ V ^ I.card := by
  unfold subblockProducts
  have himg : ∑ d ∈ (Fintype.piFinset (fun j : I => P j.1)).image (fun f => (∏ j : I, f j : ℕ)),
        (1 : ℝ) / (d : ℝ) ≤
      ∑ f ∈ Fintype.piFinset (fun j : I => P j.1), (1 : ℝ) / ((∏ j : I, f j : ℕ) : ℝ) :=
    Finset.sum_image_le_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) fun _ _ => by positivity
  have hcast : ∑ f ∈ Fintype.piFinset (fun j : I => P j.1), (1 : ℝ) / ((∏ j : I, f j : ℕ) : ℝ) =
      ∑ f ∈ Fintype.piFinset (fun j : I => P j.1), ∏ j : I, (1 : ℝ) / (f j : ℝ) :=
    Finset.sum_congr rfl fun f _ => by
      simp only [Nat.cast_prod, one_div, Finset.prod_inv_distrib]
  have hprod_eq : ∏ j : I, ∑ p ∈ P j.1, (1 : ℝ) / (p : ℝ) =
      ∑ f ∈ Fintype.piFinset (fun j : I => P j.1), ∏ j : I, (1 : ℝ) / (f j : ℝ) :=
    Finset.prod_univ_sum (fun j : I => P j.1) (fun (_ : I) (p : ℕ) => (1 : ℝ) / (p : ℝ))
  calc ∑ d ∈ (Fintype.piFinset (fun j : I => P j.1)).image (fun f => (∏ j : I, f j : ℕ)), (1 : ℝ) / (d : ℝ)
      ≤ ∏ j : I, ∑ p ∈ P j.1, (1 : ℝ) / (p : ℝ) := by linarith [himg, hcast, hprod_eq]
    _ ≤ ∏ _j : I, V := Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => by positivity)
          fun j _ => hP.2.2 j.1
    _ = V ^ I.card := by simp

/-- For `d ∈ subblockProducts P S` with `H₀ ≥ 4 * J + 2`, the totient ratio satisfies `d / φ(d) ≤ 2`. -/
lemma div_totient_subblock_le_two {J : ℕ} {P : Fin J → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (hH₀ : 4 * (J : ℝ) + 2 ≤ H₀)
    {S : Finset (Fin J)} {d : ℕ} (hd : d ∈ subblockProducts P S) :
    (d : ℝ) / (d.totient : ℝ) ≤ 2 := by
  obtain ⟨f, hf, rfl⟩ := mem_subblockProducts_iff.mp hd
  have hd_pos : 0 < ∏ j : S, f j := Finset.prod_pos fun j _ => (hP.1 j.1 (f j) (hf j)).1.pos
  rw [PaperLib.SmoothNumbers.Nat.div_totient_eq_prod_primeFactors hd_pos.ne']
  have hsub : (∏ j : S, f j).primeFactors ⊆ Finset.univ.image f := fun p hp => by
    obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨j, _, hjp⟩ := natPrime_dvd_finset_prod hpr hdvd
    have hfj_pr := (hP.1 j.1 (f j) (hf j)).1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ((Nat.prime_dvd_prime_iff_eq hpr hfj_pr).mp hjp).symm⟩
  have hcard : (∏ j : S, f j).primeFactors.card ≤ J := by
    calc _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset S).card := Finset.card_image_le
      _ = S.card := by simp
      _ ≤ J := by simpa using Finset.card_le_univ S
  have hH0_gt1 : 1 < H₀ := by linarith [Nat.cast_nonneg (α := ℝ) J]
  have hterm : ∀ p ∈ (∏ j : S, f j).primeFactors,
      (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (1 / (H₀ - 1)) := fun p hp => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hsub hp)
    have hlo : H₀ < (f j : ℝ) := (hP.1 j.1 (f j) (hf j)).2.1
    have h1 : (f j : ℝ) / ((f j : ℝ) - 1) = 1 + 1 / ((f j : ℝ) - 1) := by
      field_simp [(by linarith : (f j : ℝ) - 1 ≠ 0)]; ring
    rw [h1]
    have hinv : 1 / ((f j : ℝ) - 1) ≤ 1 / (H₀ - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith [Real.add_one_le_exp (1 / (H₀ - 1))]
  calc ∏ p ∈ (∏ j : S, f j).primeFactors, (p : ℝ) / ((p : ℝ) - 1)
      ≤ ∏ _p ∈ (∏ j : S, f j).primeFactors, Real.exp (1 / (H₀ - 1)) :=
        Finset.prod_le_prod₀ (fun (p : ℕ) hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (by linarith) (by linarith)) hterm
    _ = Real.exp (((∏ j : S, f j).primeFactors.card : ℝ) / (H₀ - 1)) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have : ((∏ j : S, f j).primeFactors.card : ℝ) ≤ (J : ℝ) := by exact_mod_cast hcard
        linarith)
    _ ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Parameter inequalities for Pilatte's `H₀ = exp((log H)^{1 - ε₁})` under `H ≥ exp(exp(1000 / ε₁²))`. -/
lemma pilatte_H0_large {ε₁ : ℝ} {H J : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) :
    Real.exp 1000 ≤ pilatteH0 ε₁ H ∧
    4 * (J : ℝ) + 2 ≤ pilatteH0 ε₁ H ∧
    1000 ≤ Real.log (pilatteH0 ε₁ H) := by
  have hlogH_ge : Real.exp (1000 / ε₁ ^ 2) ≤ Real.log (H : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hH; rwa [Real.log_exp] at this
  have h1000_eps : (4 * 10 ^ 9 : ℝ) ≤ 1000 / ε₁ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlogH_e : Real.exp (4 * 10 ^ 9) ≤ Real.log (H : ℝ) :=
    (Real.exp_le_exp.mpr h1000_eps).trans hlogH_ge
  have hlogH0_ge : (1000 : ℝ) ≤ Real.log (pilatteH0 ε₁ H) := by
    rw [pilatteH0, Real.log_exp]
    have h1 : (Real.exp (4 * 10 ^ 9)) ^ (1 - ε₁) ≤ (Real.log (H : ℝ)) ^ (1 - ε₁) :=
      Real.rpow_le_rpow (Real.exp_pos _).le hlogH_e (by linarith)
    rw [← Real.exp_mul] at h1
    have h2 : (1000 : ℝ) ≤ Real.exp ((4 * 10 ^ 9 : ℝ) * (1 - ε₁)) := by
      linarith [Real.add_one_le_exp ((4 * 10 ^ 9 : ℝ) * (1 - ε₁))]
    exact h2.trans h1
  have hH0_e : Real.exp 1000 ≤ pilatteH0 ε₁ H :=
    calc Real.exp 1000 ≤ Real.exp (Real.log (pilatteH0 ε₁ H)) := Real.exp_le_exp.mpr hlogH0_ge
      _ = pilatteH0 ε₁ H := Real.exp_log (Real.exp_pos _)
  have hJ_le : 4 * (J : ℝ) + 2 ≤ pilatteH0 ε₁ H := by
    have hlogH_pos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogH_e
    have hll_le : Real.log (Real.log (H : ℝ)) ≤ (Real.log (H : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogH_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hlogH_pos] at h1
      have hge4 : (4 : ℝ) ≤ (Real.log (H : ℝ)) ^ (1 / 4 : ℝ) := by
        have := Real.rpow_le_rpow (Real.exp_pos _).le hlogH_e (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.exp_mul] at this
        linarith [Real.add_one_le_exp ((4 * 10 ^ 9 : ℝ) * (1 / 4 : ℝ))]
      have hsq : ((Real.log (H : ℝ)) ^ (1 / 4 : ℝ)) * ((Real.log (H : ℝ)) ^ (1 / 4 : ℝ)) =
          (Real.log (H : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hlogH_pos]; norm_num
      nlinarith
    have hhalf_le : (Real.log (H : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.log (pilatteH0 ε₁ H) := by
      rw [pilatteH0, Real.log_exp]
      exact Real.rpow_le_rpow_of_exponent_le (le_trans (Real.one_le_exp (by norm_num)) hlogH_e) (by linarith)
    have h4J : 4 * (J : ℝ) + 2 ≤ 4 * Real.log (pilatteH0 ε₁ H) + 2 := by
      have hε2 : ε₁ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hexp_ge : 4 * Real.log (pilatteH0 ε₁ H) + 2 ≤ pilatteH0 ε₁ H := by
      have h2 := Real.pow_div_factorial_le_exp (Real.log (pilatteH0 ε₁ H)) (by linarith) 2
      have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
      have hH0_eq : Real.exp (Real.log (pilatteH0 ε₁ H)) = pilatteH0 ε₁ H := Real.exp_log (Real.exp_pos _)
      rw [hfac, hH0_eq] at h2
      nlinarith
    exact h4J.trans hexp_ge
  exact ⟨hH0_e, hJ_le, hlogH0_ge⟩

/-- Lower bound `1 ≤ pilatteVMax ε₁ H J` and nonemptiness of every block `pilattePrimeSet`. -/
lemma pilatte_VMax_ge_one_and_nonempty {ε₁ : ℝ} {H J : ℕ}
    (hε : 0 < ε₁) (hε_le : ε₁ ≤ 1 / 2000)
    (hH : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ))) :
    1 ≤ pilatteVMax ε₁ H J ∧ ∀ j : Fin J, (pilattePrimeSet ε₁ H J j.1).Nonempty := by
  have hH200 : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε₁)))).trans hH
  obtain ⟨_, _, hlogH0_1000⟩ := pilatte_H0_large hε hε_le hH hJ
  have hmu : 10 ≤ ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ)) := by
    have h1 : 1 / (2 * ε₁) ≤ ε₁ * Real.log (Real.log (H : ℝ)) / (2 * (J : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : (10 : ℝ) ≤ 1 / (2 * ε₁) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have h32 : 32 / Real.log (pilatteH0 ε₁ H) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hVj_ge9 : ∀ j : Fin J, 9 ≤ pilatteVj ε₁ H J j.1 := fun j => by
    have hc := (abs_le.mp (pilatte_lemma_2_3_c hε (by linarith) hH200 hJ0 hJ j.2)).1
    linarith
  have hV_ge1 : 1 ≤ pilatteVMax ε₁ H J := by
    have hP := pilatte_subselection_primeFamily hε (by linarith) hH200 hJ0 hJ id strictMono_id
    have h0 := hP.2.2 ⟨0, by omega⟩
    have h9 := hVj_ge9 ⟨0, by omega⟩
    unfold pilatteVj at h9; dsimp only [id_eq] at h0; linarith
  refine ⟨hV_ge1, fun j => ?_⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h9 := hVj_ge9 j
  unfold pilatteVj at h9; rw [hemp, Finset.sum_empty] at h9; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `integral_bvExp_int 0 = 1` and `integral_bvExp_int 1 = 0`. -/
example :
    (∫ α in (0 : ℝ)..1, bvExp ((0 : ℤ) * α)) = 1 ∧
    (∫ α in (0 : ℝ)..1, bvExp ((1 : ℤ) * α)) = 0 :=
  ⟨by simp [bvExp_zero], by simpa using integral_bvExp_int 1⟩

end BallotBessel.ChowlaShell
