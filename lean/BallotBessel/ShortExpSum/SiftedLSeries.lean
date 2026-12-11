/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HardGapBarrier1.ShellLowerBound.T3D_MR_HalaszMuChiPart1a
import HardGapBarrier1.ShellLowerBound.T3D_MR_HalaszMuChiPart2a

/-!
# Sifted Arithmetic Functions and Exact L-Series Factorizations (`SiftedLSeries`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) exact algebraic identities for
`E`-sifted Möbius and von Mangoldt functions:
1. `siftedMoebius`, `siftedChi`, `siftedVonMangoldt` for an arbitrary finite set of primes `E`.
2. `siftedMoebius_mul_siftedVonMangoldt_conv` (exact Dirichlet convolution identity).
3. `LSeries_siftedChi_mul_euler`: `LSeries (siftedChi E χ) s * ∏ p ∈ E, (1 - χ p * p^{-s}) = (L(s, χ))⁻¹`.
4. `LSeries_siftedChi_log_eq`: exact L-series factorization for `siftedChi E χ · log · n^{-iu}`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

/-- `E`-sifted Möbius function: `μ(n)` if no prime `p ∈ E` divides `n`, else `0`. -/
noncomputable def siftedMoebius (E : Finset ℕ) (n : ℕ) : ℂ :=
  if ∀ p ∈ E, ¬ p ∣ n then (ArithmeticFunction.moebius n : ℂ) else 0

/-- `E`-sifted twisted Möbius function `siftedMoebius E n * χ n`. -/
noncomputable def siftedChi (E : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  siftedMoebius E n * χ n

/-- `E`-sifted von Mangoldt function: `Λ(n)` if no prime `p ∈ E` divides `n`, else `0`. -/
noncomputable def siftedVonMangoldt (E : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ p ∈ E, ¬ p ∣ n then ArithmeticFunction.vonMangoldt n else 0

lemma norm_siftedMoebius_le_one (E : Finset ℕ) (n : ℕ) : ‖siftedMoebius E n‖ ≤ 1 := by
  unfold siftedMoebius
  split_ifs
  · by_cases hsf : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
  · simp

lemma norm_siftedChi_le_one (E : Finset ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖siftedChi E χ n‖ ≤ 1 := by
  unfold siftedChi; rw [norm_mul]
  exact (mul_le_mul (norm_siftedMoebius_le_one E n) (norm_dirichletChar_le_one χ n)
    (norm_nonneg _) zero_le_one).trans (by norm_num)

lemma siftedVonMangoldt_nonneg (E : Finset ℕ) (n : ℕ) : 0 ≤ siftedVonMangoldt E n := by
  unfold siftedVonMangoldt; split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl

lemma siftedVonMangoldt_le (E : Finset ℕ) (n : ℕ) : siftedVonMangoldt E n ≤ ArithmeticFunction.vonMangoldt n := by
  unfold siftedVonMangoldt; split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg

/-- Exact Dirichlet convolution identity for `E`-sifted `μ` and `Λ`. -/
lemma siftedMoebius_mul_siftedVonMangoldt_conv {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ x ∈ n.divisorsAntidiagonal, siftedMoebius E x.1 * (siftedVonMangoldt E x.2 : ℂ) =
      -siftedMoebius E n * (Real.log (n : ℝ) : ℂ) := by
  by_cases hrough : ∀ p ∈ E, ¬ p ∣ n
  · have hterm : ∀ x ∈ n.divisorsAntidiagonal,
        siftedMoebius E x.1 * (siftedVonMangoldt E x.2 : ℂ) =
        (((ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 : ℝ) : ℂ) := by
      intro x hx
      obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have h1 : ∀ p ∈ E, ¬ p ∣ x.1 := fun p hp hpx => hrough p hp (hmul ▸ dvd_mul_of_dvd_left hpx x.2)
      have h2 : ∀ p ∈ E, ¬ p ∣ x.2 := fun p hp hpx => hrough p hp (hmul ▸ dvd_mul_of_dvd_right hpx x.1)
      dsimp only [siftedMoebius, siftedVonMangoldt]
      split_ifs
      push_cast; rfl
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, moebius_mul_vonMangoldt_conv n hn]
    dsimp only [siftedMoebius]
    split_ifs
    push_cast; ring
  · simp only [siftedMoebius, hrough, ↓reduceIte, neg_zero, zero_mul]
    push Not at hrough
    obtain ⟨p, hpE, hpn⟩ := hrough
    have hpr : p.Prime := hE p hpE
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    rcases hpr.dvd_mul.mp (hmul.symm ▸ hpn) with hp1 | hp2
    · have hnot : ¬ ∀ q ∈ E, ¬ q ∣ x.1 := fun h => h p hpE hp1
      simp [hnot]
    · have hnot : ¬ ∀ q ∈ E, ¬ q ∣ x.2 := fun h => h p hpE hp2
      simp [siftedVonMangoldt, hnot]

/-- Exact Euler-factor removal for `LSeries (siftedChi E χ) s` on `1 < s.re`. -/
lemma LSeries_siftedChi_mul_euler {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (siftedChi E χ) s ∧
      LSeries (siftedChi E χ) s * (∏ p ∈ E, (1 - χ p * (p : ℂ) ^ (-s))) =
        (DirichletCharacter.LFunction χ s)⁻¹ := by
  have hsum_any : ∀ F : Finset ℕ, LSeriesSummable (siftedChi F χ) s := fun F =>
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_siftedChi_le_one F χ n) hs
  refine ⟨hsum_any E, ?_⟩
  induction E using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    have hEq : siftedChi ∅ χ = fun n => (ArithmeticFunction.moebius n : ℂ) * χ n := by
      funext n; simp [siftedChi, siftedMoebius]
    rw [hEq]
    have hinv := invLFunction_eq_LSeries_moebius χ hs
    have hinv_eq : invLFunction χ s = (DirichletCharacter.LFunction χ s)⁻¹ := by
      unfold invLFunction; split_ifs with hχ
      · subst hχ
        have hne1 : s ≠ 1 := fun h => by subst h; simp at hs
        simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne1]
        field_simp [sub_ne_zero.mpr hne1]
      · rfl
    rw [← hinv_eq, ← hinv]
  | @insert p E hpE ih =>
    have hpr : p.Prime := hE p (Finset.mem_insert_self p E)
    have hE' : ∀ r ∈ E, r.Prime := fun r hr => hE r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hpE, ← mul_assoc]
    let f : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else siftedChi (insert p E) χ n, by simp⟩
    let u : ArithmeticFunction ℂ := ⟨fun n => if n = 1 then 1 else if n = p then -χ p else 0, by simp [hpr.ne_zero.symm]⟩
    have hf_sum : LSeriesSummable (⇑f) s :=
      (hsum_any (insert p E)).congr fun n => by by_cases hn : n = 0 <;> simp [LSeries.term, f, hn]
    have hu_sum : LSeriesSummable (⇑u) s := by
      refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
      simp only [u, ArithmeticFunction.coe_mk]
      split_ifs <;> simp [norm_dirichletChar_le_one χ p]
    have hu_val : LSeries (⇑u) s = 1 - χ p * (p : ℂ) ^ (-s) := by
      unfold LSeries
      have hsupp : ∀ n : ℕ, n ∉ ({1, p} : Finset ℕ) → LSeries.term (⇑u) s n = 0 := fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp [LSeries.term_of_ne_zero hn0, u, hn.1, hn.2]
      rw [tsum_eq_sum hsupp, Finset.sum_pair hpr.ne_one.symm]
      simp only [LSeries.term_of_ne_zero one_ne_zero, LSeries.term_of_ne_zero hpr.ne_zero, u,
        ArithmeticFunction.coe_mk, ↓reduceIte, hpr.ne_one, Nat.cast_one, Complex.one_cpow, div_one]
      rw [Complex.cpow_neg, div_eq_mul_inv]; ring
    have hconv : ∀ n : ℕ, 1 ≤ n → ((f * u : ArithmeticFunction ℂ) n) = siftedChi E χ n := by
      intro n hn
      rw [ArithmeticFunction.mul_apply]
      by_cases hpn : p ∣ n
      · rcases hpn with ⟨m, rfl⟩
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hn; omega
        have hpair : ({(p * m, 1), (m, p)} : Finset (ℕ × ℕ)) ⊆ (p * m).divisorsAntidiagonal := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, by positivity⟩
          · exact Nat.mem_divisorsAntidiagonal.mpr ⟨mul_comm _ _, by positivity⟩
        rw [← Finset.sum_subset hpair]
        · have hne : ((p * m, 1) : ℕ × ℕ) ≠ (m, p) := fun h => hpr.ne_one (congrArg Prod.snd h).symm
          rw [Finset.sum_pair hne]
          have hf1 : f (p * m) = 0 := by
            have hpm0 : p * m ≠ 0 := mul_ne_zero hpr.ne_zero hm_pos.ne'
            simp only [f, ArithmeticFunction.coe_mk, hpm0, ↓reduceIte, siftedChi, siftedMoebius]
            simp
          have hup : u p = -χ p := by simp [u, hpr.ne_one]
          rw [hf1, zero_mul, zero_add, hup]
          simp only [f, ArithmeticFunction.coe_mk, hm_pos.ne', ↓reduceIte]
          by_cases hpm : p ∣ m
          · have hnot1 : ¬ ∀ r ∈ insert p E, ¬ r ∣ m := fun h => h p (Finset.mem_insert_self p E) hpm
            have hnsq : ¬ Squarefree (p * m) := fun hsq => by
              rcases hpm with ⟨k, rfl⟩
              exact hpr.ne_one (Nat.isUnit_iff.mp (hsq p ⟨k, by ring⟩))
            simp only [siftedChi, siftedMoebius, hnot1, ↓reduceIte, zero_mul,
              ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, ite_self]
          · have hcop : Nat.Coprime p m := hpr.coprime_iff_not_dvd.mpr hpm
            have hiff : (∀ r ∈ insert p E, ¬ r ∣ m) ↔ (∀ r ∈ E, ¬ r ∣ p * m) := by
              constructor
              · intro h r hr hrpm
                rcases (hE' r hr).dvd_mul.mp hrpm with hrp | hrm
                · have hrEq := (Nat.prime_dvd_prime_iff_eq (hE' r hr) hpr).mp hrp
                  exact hpE (hrEq ▸ hr)
                · exact h r (Finset.mem_insert_of_mem hr) hrm
              · intro h r hr hrm
                rcases Finset.mem_insert.mp hr with rfl | hrE
                · exact hpm hrm
                · exact h r hrE (dvd_mul_of_dvd_right hrm p)
            simp only [siftedChi, siftedMoebius, hiff]
            split_ifs
            · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
                ArithmeticFunction.moebius_apply_prime hpr, Nat.cast_mul, map_mul]
              push_cast; ring
            · ring
        · intro x hx hnot
          have hne1 : x.2 ≠ 1 := fun h1 => hnot (Finset.mem_insert.mpr (Or.inl (by
            obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
            exact Prod.ext (by dsimp only; rw [h1, mul_one] at hmul; exact hmul) h1)))
          have hnep : x.2 ≠ p := fun hp2 => hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by
            obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
            exact Prod.ext (by dsimp only; rw [hp2, mul_comm] at hmul; exact Nat.eq_of_mul_eq_mul_left hpr.pos hmul) hp2))))
          simp [u, hne1, hnep]
      · have hmem : (n, 1) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, by omega⟩
        rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hmem), Finset.sum_singleton]
        · have hn0 : n ≠ 0 := by omega
          simp only [u, f, ArithmeticFunction.coe_mk, ↓reduceIte, hn0, mul_one]
          have hiff : (∀ r ∈ insert p E, ¬ r ∣ n) ↔ (∀ r ∈ E, ¬ r ∣ n) := by
            constructor
            · intro h r hr; exact h r (Finset.mem_insert_of_mem hr)
            · intro h r hr; rcases Finset.mem_insert.mp hr with rfl | hrE; exact hpn; exact h r hrE
          simp only [siftedChi, siftedMoebius, hiff]
        · intro x hx hnot
          have hne1 : x.2 ≠ 1 := fun h1 => hnot (Finset.mem_singleton.mpr (by
            obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
            exact Prod.ext (by dsimp only; rw [h1, mul_one] at hmul; exact hmul) h1))
          have hnep : x.2 ≠ p := fun hp2 => by
            obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
            exact hpn ⟨x.1, by rw [← hmul, hp2, mul_comm]⟩
          simp [u, hne1, hnep]
    have hLmul : LSeries (siftedChi (insert p E) χ) s * (1 - χ p * (p : ℂ) ^ (-s)) = LSeries (siftedChi E χ) s := by
      have hfL : LSeries (⇑f) s = LSeries (siftedChi (insert p E) χ) s := by
        unfold LSeries; refine tsum_congr fun n => by by_cases hn : n = 0 <;> simp [LSeries.term, f, hn]
      have hfuL : LSeries (⇑(f * u : ArithmeticFunction ℂ)) s = LSeries (siftedChi E χ) s := by
        unfold LSeries; refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · simp [LSeries.term, hn]
        · simp only [LSeries.term_of_ne_zero hn, hconv n (Nat.pos_of_ne_zero hn)]
      rw [← hfL, ← hu_val, ← ArithmeticFunction.LSeries_mul' hf_sum hu_sum, hfuL]
    rw [hLmul]
    exact ih hE'

/-- Exact `LSeries` factorization for `siftedChi E χ · log · n^{-iu}` on `1 < s.re`. -/
lemma LSeries_siftedChi_log_eq {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) {s : ℂ} (hs : 1 < s.re) :
    let b : ℕ → ℂ := fun n => siftedChi E χ n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(u : ℂ) * I)
    LSeriesSummable b s ∧
      LSeries b s =
        -(LSeries (siftedChi E χ) (s + (u : ℂ) * I)) *
          LSeries (fun n => (siftedVonMangoldt E n : ℂ) * χ n) (s + (u : ℂ) * I) := by
  intro b
  let f : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else siftedChi E χ n * (n : ℂ) ^ (-(u : ℂ) * I), by simp⟩
  let g : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else (siftedVonMangoldt E n : ℂ) * χ n * (n : ℂ) ^ (-(u : ℂ) * I), by simp⟩
  have hf_sum : LSeriesSummable (⇑f) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    simp only [f, ArithmeticFunction.coe_mk, hn, ↓reduceIte, norm_mul,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hre : (-(u : ℂ) * I).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]; exact norm_siftedChi_le_one E χ n
  have hg_sum : LSeriesSummable (⇑g) s := by
    have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) hs
    refine hΛ.norm.of_norm_bounded fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, g, ArithmeticFunction.coe_mk, hn, ↓reduceIte,
        norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (siftedVonMangoldt_nonneg E n),
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hre : (-(u : ℂ) * I).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
      have h1 : siftedVonMangoldt E n * ‖χ n‖ ≤ ArithmeticFunction.vonMangoldt n :=
        (mul_le_of_le_one_right (siftedVonMangoldt_nonneg E n) (norm_dirichletChar_le_one χ n)).trans (siftedVonMangoldt_le E n)
      exact div_le_div_of_nonneg_right h1 (by positivity)
  have hconv_eq : ∀ n : ℕ, ((f * g : ArithmeticFunction ℂ) n) = -b n := fun n => by
    by_cases hn : n = 0
    · simp [b, hn]
    · rw [ArithmeticFunction.mul_apply]
      have hterm : ∀ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 =
          χ n * (n : ℂ) ^ (-(u : ℂ) * I) * (siftedMoebius E x.1 * (siftedVonMangoldt E x.2 : ℂ)) := fun x hx => by
        obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hx1 : x.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact hn hmul.symm
        have hx2 : x.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact hn hmul.symm
        simp only [f, g, ArithmeticFunction.coe_mk, hx1, hx2, ↓reduceIte, siftedChi]
        have hχmul : χ x.1 * χ x.2 = χ n := by rw [← map_mul, ← Nat.cast_mul, hmul]
        have hpow : (x.1 : ℂ) ^ (-(u : ℂ) * I) * (x.2 : ℂ) ^ (-(u : ℂ) * I) = (n : ℂ) ^ (-(u : ℂ) * I) := by
          have h1 : (0 : ℝ) < (x.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx1)
          have h2 : (0 : ℝ) < (x.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx2)
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h2.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
            ← Complex.ofReal_log h1.le, ← Complex.ofReal_log h2.le,
            ← Complex.ofReal_log (Nat.cast_nonneg n), ← Complex.exp_add, ← add_mul,
            ← Complex.ofReal_add, ← Real.log_mul h1.ne' h2.ne', ← Nat.cast_mul, hmul]
        calc siftedMoebius E x.1 * χ x.1 * (x.1 : ℂ) ^ (-(u : ℂ) * I) *
              ((siftedVonMangoldt E x.2 : ℂ) * χ x.2 * (x.2 : ℂ) ^ (-(u : ℂ) * I))
            = (χ x.1 * χ x.2) * ((x.1 : ℂ) ^ (-(u : ℂ) * I) * (x.2 : ℂ) ^ (-(u : ℂ) * I)) *
                (siftedMoebius E x.1 * (siftedVonMangoldt E x.2 : ℂ)) := by ring
          _ = χ n * (n : ℂ) ^ (-(u : ℂ) * I) * (siftedMoebius E x.1 * (siftedVonMangoldt E x.2 : ℂ)) := by
              rw [hχmul, hpow]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        siftedMoebius_mul_siftedVonMangoldt_conv hE (Nat.pos_of_ne_zero hn)]
      dsimp only [b, siftedChi]; ring
  have hmul_sum : LSeriesSummable (⇑(f * g : ArithmeticFunction ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_mul hf_sum hg_sum
  have h1 : -((f * g : ArithmeticFunction ℂ) : ℕ → ℂ) = b :=
    funext fun n => by simp only [Pi.neg_apply, hconv_eq n, neg_neg]
  have hf_eq : LSeries (⇑f) s = LSeries (siftedChi E χ) (s + (u : ℂ) * I) := by
    unfold LSeries; refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, f, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
        show -(u : ℂ) * I = -((u : ℂ) * I) by ring, Complex.cpow_neg]; ring
  have hg_eq : LSeries (⇑g) s = LSeries (fun n => (siftedVonMangoldt E n : ℂ) * χ n) (s + (u : ℂ) * I) := by
    unfold LSeries; refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, g, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
        show -(u : ℂ) * I = -((u : ℂ) * I) by ring, Complex.cpow_neg]; ring
  refine ⟨h1 ▸ hmul_sum.neg, ?_⟩
  rw [← h1, LSeries_neg, ArithmeticFunction.LSeries_mul' hf_sum hg_sum, hf_eq, hg_eq, neg_mul]

/-- Concrete non-vacuity witness for `SiftedLSeries`. -/
example :
    LSeries (siftedChi {2} (1 : DirichletCharacter ℂ 1)) (2 : ℂ) * (1 - (1 : DirichletCharacter ℂ 1) 2 * (2 : ℂ) ^ (-(2 : ℂ))) =
      (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (2 : ℂ))⁻¹ := by
  have h := (LSeries_siftedChi_mul_euler (E := {2}) (fun p hp => by simp at hp; subst hp; norm_num)
    (1 : DirichletCharacter ℂ 1) (s := (2 : ℂ)) (by simp)).2
  simpa using h

end BallotBessel.ShortExpSum
