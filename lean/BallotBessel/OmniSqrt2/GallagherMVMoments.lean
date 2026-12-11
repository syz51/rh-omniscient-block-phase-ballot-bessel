/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import MicroWindow.SeamC.BFHVarianceAndMoments
import MultiscaleBulk.Bulk.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Gallagher / MV Diagonal Matching (`LP17` Degree `100 L₂²`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s)
formalization of Montgomery–Vaughan diagonal matching and Gallagher Sobolev coherence:
1. **`mv_poly_moment_match_steinhaus`:** Exact Montgomery–Vaughan diagonal matching between the
   continuous `[T, 2T]` moment of any real prime polynomial `∑_{p ∈ P} (a_p / √p) cos(t log p)`
   and its Steinhaus random-model moment, with off-diagonal error `≤ (2 B^M / T) (∑ |a_p|/√p)^M`.
2. **`mv_degree_100_L2_sq_zero_loss`:** Zero-`L₂`-loss matching up to degree `M ≤ 100 L₂² ≪ L₂¹⁰`
   (`LP17` slack `10 - 2 = 8`) for primes `p ≤ T^{L₂^{-10}}`, giving error `≤ 2 T^{-1/2} A^M`.
3. **`gallagher_short_interval_sobolev_bound`:** 1D Gallagher/Sobolev coherence inequality on
   intervals of width `δ_k = e^{-k}` with `O(1)` prime-derivative variance.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open MicroWindow.SeamC
  (steinhausPhaseMeasure steinhausMeasure E_rand E_rand_prod_exp_int
   sum_log_div_prime_le primeSet primeSet_prime)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Prime-Shell Polynomials & Steinhaus Counterpart -/

/-- Real prime-shell Dirichlet polynomial `∑_{p ∈ P} (a p / √p) cos (t log p)`. -/
def primeShellPoly (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ P, (a p / Real.sqrt (p : ℝ)) * Real.cos (t * Real.log (p : ℝ))

/-- Independent Steinhaus counterpart `∑_{p : P} (a p / √p) cos (θ p)`. -/
def steinhausShellPoly (P : Finset ℕ) (a : ℕ → ℝ) (θ : P → ℝ) : ℝ :=
  ∑ p : P, (a p.1 / Real.sqrt (p.1 : ℝ)) * Real.cos (θ p)

/-- Variance `v = (1/2) ∑_{p ∈ P} (a p)² / p` of `primeShellPoly P a`. -/
def shellVar (P : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ P, (a p) ^ 2 / (p : ℝ)

/-! ## 2. Private Harmonic & Off-Diagonal Separation Helpers -/

private lemma norm_integral_exp_I_mul_le {ω T : ℝ} (hω : ω ≠ 0) (hT : 0 < T) :
    ‖(1 / T : ℂ) * ∫ t in T..(2 * T), Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)‖ ≤
      2 / (T * |ω|) := by
  have hωc : ((ω : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun x : ℝ => Complex.exp (((ω * x : ℝ) : ℂ) * Complex.I) / ((ω : ℂ) * Complex.I))
        (Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) t := fun t _ => by
    have hlin : HasDerivAt (fun x : ℝ => ((ω * x : ℝ) : ℂ) * Complex.I) ((ω : ℂ) * Complex.I) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      convert (h1.const_mul ((ω : ℂ) * Complex.I)) using 1
      · ext x; push_cast; ring
      · ring
    have hexp := hlin.cexp
    simpa [mul_div_cancel_right₀ _ hωc] using hexp.div_const ((ω : ℂ) * Complex.I)
  have hcont : Continuous (fun x : ℝ => Complex.exp (((ω * x : ℝ) : ℂ) * Complex.I)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  rw [norm_mul, ← sub_div, norm_div]
  have hnum : ‖Complex.exp (((ω * (2 * T) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
    calc ‖Complex.exp (((ω * (2 * T) : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I)‖
        ≤ ‖Complex.exp (((ω * (2 * T) : ℝ) : ℂ) * Complex.I)‖ +
            ‖Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      _ = 2 := by norm_num
  have hden : ‖(ω : ℂ) * Complex.I‖ = |ω| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hT.le, hden]
  calc (1 / T) * (‖_ - _‖ / |ω|) ≤ (1 / T) * (2 / |ω|) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (abs_nonneg _)) (by positivity)
    _ = 2 / (T * |ω|) := by ring

private lemma abs_log_div_ge_inv_max {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hne : u ≠ v) :
    1 / (max u v : ℝ) ≤ |Real.log (u : ℝ) - Real.log (v : ℝ)| := by
  have hstep : ∀ {a b : ℕ}, 1 ≤ a → a < b → 1 / (b : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
    intro a b ha hab
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_trans ha hab)
    have hba : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
      linarith
    have h1 : 1 / (b : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / (b : ℝ) :=
      div_le_div_of_nonneg_right hba hbpos.le
    have h2 : ((b : ℝ) - (a : ℝ)) / (b : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
      have hdiv : (a : ℝ) / (b : ℝ) = 1 - ((b : ℝ) - (a : ℝ)) / (b : ℝ) := by
        field_simp [hbpos.ne']; ring
      have hexp : (a : ℝ) / (b : ℝ) ≤ Real.exp (-(((b : ℝ) - (a : ℝ)) / (b : ℝ))) := by
        rw [hdiv]; linarith [Real.add_one_le_exp (-(((b : ℝ) - (a : ℝ)) / (b : ℝ)))]
      have hlog := Real.log_le_log (div_pos hapos hbpos) hexp
      rw [Real.log_div hapos.ne' hbpos.ne', Real.log_exp] at hlog
      linarith
    exact h1.trans h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast hlt.le
    rw [max_eq_right hle, abs_sub_comm]
    have h := hstep hu hlt
    rwa [abs_of_nonneg (le_trans (by positivity) h)]
  · have hle : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hgt.le
    rw [max_eq_left hle]
    have h := hstep hv hgt
    rwa [abs_of_nonneg (le_trans (by positivity) h)]

private lemma integral_finset_sum_interval {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hsum_int : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b := by
      have hsub : ∀ t ⊆ s, IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | insert j t hjt iht =>
          simp_rw [Finset.sum_insert hjt]
          exact (hf j (Finset.mem_insert_of_mem (ht (Finset.mem_insert_self j t)))).add
            (iht fun k hk => ht (Finset.mem_insert_of_mem hk))
      exact hsub s Finset.Subset.rfl
    simp_rw [Finset.sum_insert his]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_finset_sum_measure {ι X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hsum_int : Integrable (fun x => ∑ j ∈ s, f j x) μ :=
      MeasureTheory.integrable_finsetSum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert his]
    rw [MeasureTheory.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-! ## 3. Exact Montgomery–Vaughan Diagonal Matching (`mv_poly_moment_match_steinhaus`) -/

/-- **Exact Multivariate Montgomery–Vaughan Diagonal Matching vs. Steinhaus Model:**
For ANY finite prime set `P` with `∀ p ∈ P, p ≤ B` (`1 ≤ B`), ANY real weights `a : ℕ → ℝ`,
ANY degree `M : ℕ`, and `T > 0`:
`|(1 / T) ∫_T^{2T} (primeShellPoly P a t)^M dt - E_rand P (fun θ => (steinhausShellPoly P a θ)^M)| ≤ (2 * B^M / T) * (∑_{p ∈ P} |a p| / √p)^M`. -/
theorem mv_poly_moment_match_steinhaus {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {B : ℕ} (hB : 1 ≤ B) (hPB : ∀ p ∈ P, p ≤ B) (a : ℕ → ℝ) (M : ℕ) {T : ℝ} (hT : 0 < T) :
    |((1 / T) * ∫ t in T..(2 * T), (primeShellPoly P a t) ^ M) -
      E_rand P (fun θ => (steinhausShellPoly P a θ) ^ M)| ≤
      (2 * ((B ^ M : ℕ) : ℝ) / T) * (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)) ^ M := by
  let S : Finset (P × Bool) := Finset.univ
  let coeff : P × Bool → ℝ := fun u => a u.1.1 / (2 * Real.sqrt (u.1.1 : ℝ))
  let sgn : Bool → ℤ := fun b => if b then -1 else 1
  have hpoly_c : ∀ t : ℝ, ((primeShellPoly P a t : ℝ) : ℂ) =
      ∑ u ∈ S, ((coeff u : ℝ) : ℂ) *
        Complex.exp ((((sgn u.2 : ℝ) * Real.log (u.1.1 : ℝ) * t : ℝ) : ℂ) * Complex.I) := fun t => by
    unfold primeShellPoly
    rw [Complex.ofReal_sum, ← Finset.sum_attach P]
    have hS_eq : S = (Finset.univ : Finset P) ×ˢ (Finset.univ : Finset Bool) := rfl
    rw [hS_eq, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fintype.sum_bool, coeff, sgn, ↓reduceIte, Bool.false_eq_true, Int.cast_neg, Int.cast_one,
      neg_one_mul, one_mul]
    rw [Complex.exp_mul_I, Complex.exp_mul_I,
      show ((-Real.log (p.1 : ℝ) * t : ℝ) : ℂ) = -((Real.log (p.1 : ℝ) * t : ℝ) : ℂ) by push_cast; ring,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      show Real.log (p.1 : ℝ) * t = t * Real.log (p.1 : ℝ) by ring]
    push_cast; ring
  have hstein_c : ∀ θ : P → ℝ, ((steinhausShellPoly P a θ : ℝ) : ℂ) =
      ∑ u ∈ S, ((coeff u : ℝ) : ℂ) *
        Complex.exp ((((sgn u.2 : ℝ) * θ u.1 : ℝ) : ℂ) * Complex.I) := fun θ => by
    unfold steinhausShellPoly
    rw [Complex.ofReal_sum]
    have hS_eq : S = (Finset.univ : Finset P) ×ˢ (Finset.univ : Finset Bool) := rfl
    rw [hS_eq, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fintype.sum_bool, coeff, sgn, ↓reduceIte, Bool.false_eq_true, Int.cast_neg, Int.cast_one,
      neg_one_mul, one_mul]
    rw [Complex.exp_mul_I, Complex.exp_mul_I,
      show ((-θ p : ℝ) : ℂ) = -((θ p : ℝ) : ℂ) by push_cast; ring,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    push_cast; ring
  let G : Finset (Fin M → P × Bool) := Finset.univ
  let cG : (Fin M → P × Bool) → ℝ := fun g => ∏ i : Fin M, coeff (g i)
  let uProd : (Fin M → P × Bool) → ℕ := fun g =>
    ∏ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = false), (g i).1.1
  let vProd : (Fin M → P × Bool) → ℕ := fun g =>
    ∏ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = true), (g i).1.1
  let expVec : (Fin M → P × Bool) → P → ℤ := fun g p =>
    ∑ i : Fin M, if (g i).1 = p then sgn (g i).2 else 0
  have hu_pos : ∀ g : Fin M → P × Bool, 1 ≤ uProd g := fun g =>
    Finset.one_le_prod fun i _ => (hP _ (g i).1.2).one_le
  have hv_pos : ∀ g : Fin M → P × Bool, 1 ≤ vProd g := fun g =>
    Finset.one_le_prod fun i _ => (hP _ (g i).1.2).one_le
  have hnat_prod_le : ∀ (s : Finset (Fin M)) (f : Fin M → ℕ), (∀ i ∈ s, f i ≤ B) →
      ∏ i ∈ s, f i ≤ B ^ s.card := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.prod_insert his, Finset.card_insert_of_notMem his, pow_succ']
      exact Nat.mul_le_mul (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hu_le : ∀ g : Fin M → P × Bool, uProd g ≤ B ^ M := fun g =>
    (hnat_prod_le _ _ fun i _ => hPB _ (g i).1.2).trans
      (Nat.pow_le_pow_right hB (le_trans (Finset.card_filter_le _ _) (by simp)))
  have hv_le : ∀ g : Fin M → P × Bool, vProd g ≤ B ^ M := fun g =>
    (hnat_prod_le _ _ fun i _ => hPB _ (g i).1.2).trans
      (Nat.pow_le_pow_right hB (le_trans (Finset.card_filter_le _ _) (by simp)))
  have hfreq : ∀ g : Fin M → P × Bool,
      ∑ i : Fin M, (sgn (g i).2 : ℝ) * Real.log ((g i).1.1 : ℝ) =
        Real.log (uProd g : ℝ) - Real.log (vProd g : ℝ) := fun g => by
    have hlog_prod : ∀ s : Finset (Fin M),
        Real.log ((∏ i ∈ s, (g i).1.1 : ℕ) : ℝ) = ∑ i ∈ s, Real.log ((g i).1.1 : ℝ) := fun s => by
      rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.mpr (hP _ (g i).1.2).ne_zero]
    rw [hlog_prod, hlog_prod]
    have hpart : (Finset.univ : Finset (Fin M)) =
        Finset.univ.filter (fun i : Fin M => (g i).2 = false) ∪
        Finset.univ.filter (fun i : Fin M => (g i).2 = true) := by
      ext i; simp
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin M => (g i).2 = false))
        (Finset.univ.filter (fun i : Fin M => (g i).2 = true)) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; cases h2
    conv_lhs => rw [hpart, Finset.sum_union hdisj]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = false),
        (sgn (g i).2 : ℝ) * Real.log ((g i).1.1 : ℝ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = false), Real.log ((g i).1.1 : ℝ) :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; simp [sgn]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = true),
        (sgn (g i).2 : ℝ) * Real.log ((g i).1.1 : ℝ) =
        -∑ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = true), Real.log ((g i).1.1 : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]; simp [sgn]
    rw [h1, h2]; ring
  have hupf : ∀ g : Fin M → P × Bool, uProd g = vProd g ↔ ∀ p : P, expVec g p = 0 := fun g => by
    have hfac : ∀ (s : Finset (Fin M)) (q : ℕ),
        (∏ i ∈ s, (g i).1.1).factorization q = (s.filter (fun i => (g i).1.1 = q)).card := by
      intro s q
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        have hi0 : (g i).1.1 ≠ 0 := (hP _ (g i).1.2).ne_zero
        have hs0 : ∏ j ∈ s, (g j).1.1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (hP _ (g j).1.2).ne_zero
        rw [Finset.prod_insert his, Nat.factorization_mul hi0 hs0, Finsupp.add_apply,
          (hP _ (g i).1.2).factorization, Finsupp.single_apply, ih, Finset.filter_insert]
        by_cases heq : (g i).1.1 = q
        · simp only [heq, ↓reduceIte, Finset.card_insert_of_notMem (fun h => his (Finset.mem_filter.mp h).1)]
          omega
        · simp only [heq, ↓reduceIte, zero_add]
    have hexp_eq : ∀ p : P, expVec g p =
        ((uProd g).factorization p.1 : ℤ) - ((vProd g).factorization p.1 : ℤ) := fun p => by
      dsimp only [expVec, uProd, vProd]
      rw [hfac, hfac, Finset.filter_filter, Finset.filter_filter]
      have hpart : (Finset.univ : Finset (Fin M)) =
          Finset.univ.filter (fun i : Fin M => (g i).2 = false) ∪
          Finset.univ.filter (fun i : Fin M => (g i).2 = true) := by
        ext i; simp
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin M => (g i).2 = false))
          (Finset.univ.filter (fun i : Fin M => (g i).2 = true)) :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; cases h2
      conv_lhs => rw [hpart, Finset.sum_union hdisj]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = false),
          (if (g i).1 = p then sgn (g i).2 else 0) =
          ((Finset.univ.filter (fun i : Fin M => (g i).2 = false ∧ (g i).1.1 = p.1)).card : ℤ) := by
        have hrew : ∑ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = false),
            (if (g i).1 = p then sgn (g i).2 else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = false),
              (if (g i).1.1 = p.1 then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]; dsimp only [sgn]
            by_cases h : (g i).1 = p
            · simp [h]
            · have hv : (g i).1.1 ≠ p.1 := fun he => h (Subtype.ext he)
              simp [h, hv]
        rw [hrew, Finset.sum_boole, Finset.filter_filter]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = true),
          (if (g i).1 = p then sgn (g i).2 else 0) =
          -((Finset.univ.filter (fun i : Fin M => (g i).2 = true ∧ (g i).1.1 = p.1)).card : ℤ) := by
        have hrew : ∑ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = true),
            (if (g i).1 = p then sgn (g i).2 else 0) =
            -∑ i ∈ Finset.univ.filter (fun i : Fin M => (g i).2 = true),
              (if (g i).1.1 = p.1 then (1 : ℤ) else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]; dsimp only [sgn]
          by_cases h : (g i).1 = p
          · simp [h]
          · have hv : (g i).1.1 ≠ p.1 := fun he => h (Subtype.ext he)
            simp [h, hv]
        rw [hrew, Finset.sum_boole, Finset.filter_filter]
      rw [h1, h2]; ring
    constructor
    · intro huv p; rw [hexp_eq p, huv, sub_self]
    · intro hall
      have hfac_all : (uProd g).factorization = (vProd g).factorization := by
        ext q
        by_cases hqP : q ∈ P
        · have h0 := hall ⟨q, hqP⟩; rw [hexp_eq ⟨q, hqP⟩] at h0
          have h0' : ((uProd g).factorization q : ℤ) = ((vProd g).factorization q : ℤ) := sub_eq_zero.mp h0
          exact_mod_cast h0'
        · rw [hfac, hfac]
          have h1 : (Finset.univ.filter (fun i : Fin M => (g i).2 = false)).filter (fun i => (g i).1.1 = q) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun i _ heq => hqP (heq ▸ (g i).1.2)
          have h2 : (Finset.univ.filter (fun i : Fin M => (g i).2 = true)).filter (fun i => (g i).1.1 = q) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun i _ heq => hqP (heq ▸ (g i).1.2)
          rw [h1, h2]
      have hu0 : uProd g ≠ 0 := by have := hu_pos g; omega
      have hv0 : vProd g ≠ 0 := by have := hv_pos g; omega
      rw [← Nat.prod_factorization_pow_eq_self hu0, ← Nat.prod_factorization_pow_eq_self hv0, hfac_all]
  have hpow_t : ∀ t : ℝ, (((primeShellPoly P a t) ^ M : ℝ) : ℂ) =
      ∑ g ∈ G, ((cG g : ℝ) : ℂ) *
        Complex.exp ((((Real.log (uProd g : ℝ) - Real.log (vProd g : ℝ)) * t : ℝ) : ℂ) * Complex.I) := fun t => by
    rw [Complex.ofReal_pow, hpoly_c t, Finset.sum_pow']
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum]
    congr 1; congr 1
    rw [← hfreq g, Finset.sum_mul]
    push_cast; rw [Finset.sum_mul]
  have hpow_θ : ∀ θ : P → ℝ, (((steinhausShellPoly P a θ) ^ M : ℝ) : ℂ) =
      ∑ g ∈ G, ((cG g : ℝ) : ℂ) *
        ∏ p : P, Complex.exp ((((expVec g p : ℝ) * θ p : ℝ) : ℂ) * Complex.I) := fun θ => by
    rw [Complex.ofReal_pow, hstein_c θ, Finset.sum_pow']
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum, ← Complex.exp_sum]
    congr 1; congr 1
    dsimp only [expVec]
    have hswap : ∑ p : P, ((((∑ i : Fin M, if (g i).1 = p then sgn (g i).2 else 0 : ℤ) : ℝ) * θ p : ℝ) : ℂ) * Complex.I =
        ∑ i : Fin M, ∑ p : P, (if (g i).1 = p then (((sgn (g i).2 : ℝ) * θ p : ℝ) : ℂ) * Complex.I else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Int.cast_sum, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (g i).1]; simp
  have ht_eval : (((1 / T) * ∫ t in T..(2 * T), (primeShellPoly P a t) ^ M : ℝ) : ℂ) =
      ∑ g ∈ G, ((cG g : ℝ) : ℂ) *
        ((1 / T : ℂ) * ∫ t in T..(2 * T),
          Complex.exp ((((Real.log (uProd g : ℝ) - Real.log (vProd g : ℝ)) * t : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    simp_rw [hpow_t]
    rw [integral_finset_sum_interval G _ (fun g _ => (by fun_prop : Continuous _).intervalIntegrable _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [intervalIntegral.integral_const_mul]; push_cast; ring
  have hθ_eval : ((E_rand P (fun θ => (steinhausShellPoly P a θ) ^ M) : ℝ) : ℂ) =
      ∑ g ∈ G, ((cG g : ℝ) : ℂ) * (if uProd g = vProd g then (1 : ℂ) else 0) := by
    unfold E_rand
    have hint_poly : Integrable (fun θ : P → ℝ => (steinhausShellPoly P a θ) ^ M) (steinhausMeasure P) := by
      have hcont : Continuous (fun θ : P → ℝ => (steinhausShellPoly P a θ) ^ M) := by
        unfold steinhausShellPoly; fun_prop
      refine (integrable_const ((∑ p : P, |a p.1| / Real.sqrt (p.1 : ℝ)) ^ M)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ M
      unfold steinhausShellPoly
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [Real.abs_cos_le_one (θ p), show 0 ≤ |a p.1| / Real.sqrt (p.1 : ℝ) by positivity]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_poly
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [← hcomm]
    simp_rw [hpow_θ]
    have hint_g : ∀ g ∈ G, Integrable (fun θ : P → ℝ => ((cG g : ℝ) : ℂ) *
        ∏ p : P, Complex.exp ((((expVec g p : ℝ) * θ p : ℝ) : ℂ) * Complex.I)) (steinhausMeasure P) := fun g _ => by
      have hcont : Continuous (fun θ : P → ℝ => ((cG g : ℝ) : ℂ) *
          ∏ p : P, Complex.exp ((((expVec g p : ℝ) * θ p : ℝ) : ℂ) * Complex.I)) := by fun_prop
      refine (integrable_const |cG g|).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod,
        Finset.prod_eq_one (fun p _ => Complex.norm_exp_ofReal_mul_I _), mul_one]
    rw [integral_finset_sum_measure G _ hint_g]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MeasureTheory.integral_const_mul]
    have hE := E_rand_prod_exp_int P (expVec g)
    unfold E_rand at hE
    rw [hE]
    exact congrArg (fun z : ℂ => ((cG g : ℝ) : ℂ) * z) (if_congr (hupf g).symm rfl rfl)
  have hdiff_norm : ‖((((1 / T) * ∫ t in T..(2 * T), (primeShellPoly P a t) ^ M) -
        E_rand P (fun θ => (steinhausShellPoly P a θ) ^ M) : ℝ) : ℂ)‖ ≤
      (2 * ((B ^ M : ℕ) : ℝ) / T) * ∑ g ∈ G, |cG g| := by
    rw [Complex.ofReal_sub, ht_eval, hθ_eval, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases huv : uProd g = vProd g
    · simp only [huv, sub_self, zero_mul, ↓reduceIte]
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
        Complex.real_smul, mul_one]
      have h1 : (1 / (T : ℂ)) * ((2 * T - T : ℝ) : ℂ) = 1 := by
        rw [show 2 * T - T = T by ring]; field_simp [Complex.ofReal_ne_zero.mpr hT.ne']
      rw [h1, sub_self, norm_zero, mul_zero]; positivity
    · simp only [huv, ↓reduceIte, sub_zero]
      have hω_ne : Real.log (uProd g : ℝ) - Real.log (vProd g : ℝ) ≠ 0 := by
        intro h0
        have hu_r : (0 : ℝ) < (uProd g : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hu_pos g))
        have hv_r : (0 : ℝ) < (vProd g : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hv_pos g))
        have heq := Real.log_injOn_pos hu_r hv_r (sub_eq_zero.mp h0)
        exact huv (by exact_mod_cast heq)
      have hbd1 := norm_integral_exp_I_mul_le hω_ne hT
      have hgap := abs_log_div_ge_inv_max (hu_pos g) (hv_pos g) huv
      have hmax_le : (max (uProd g) (vProd g) : ℝ) ≤ ((B ^ M : ℕ) : ℝ) := by
        exact_mod_cast max_le (hu_le g) (hv_le g)
      have hbm_pos : (0 : ℝ) < ((B ^ M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
      have hinv : 1 / ((B ^ M : ℕ) : ℝ) ≤ |Real.log (uProd g : ℝ) - Real.log (vProd g : ℝ)| :=
        (one_div_le_one_div hbm_pos (by exact_mod_cast lt_of_lt_of_le (by omega : 0 < 1) (le_max_of_le_left (hu_pos g)))).mpr
          hmax_le |>.trans hgap
      have hbd2 : 2 / (T * |Real.log (uProd g : ℝ) - Real.log (vProd g : ℝ)|) ≤ 2 * ((B ^ M : ℕ) : ℝ) / T := by
        rw [div_le_div_iff₀ (mul_pos hT (abs_pos.mpr hω_ne)) hT]
        have h1 : 1 ≤ ((B ^ M : ℕ) : ℝ) * |Real.log (uProd g : ℝ) - Real.log (vProd g : ℝ)| := by
          have := mul_le_mul_of_nonneg_left hinv hbm_pos.le
          rwa [mul_one_div_cancel hbm_pos.ne'] at this
        nlinarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd1.trans hbd2) (abs_nonneg _)
  have hsum_cG : ∑ g ∈ G, |cG g| = (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)) ^ M := by
    have h1 : ∑ g ∈ G, |cG g| = (∑ u ∈ S, |coeff u|) ^ M := by
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [cG]; rw [Finset.abs_prod]
    rw [h1]; congr 1
    have hS_eq : S = (Finset.univ : Finset P) ×ˢ (Finset.univ : Finset Bool) := rfl
    rw [hS_eq, Finset.sum_product, ← Finset.sum_attach P]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fintype.sum_bool, coeff, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  rw [Complex.norm_real, Real.norm_eq_abs, hsum_cG] at hdiff_norm
  exact hdiff_norm

/-- **Zero-`L₂`-Loss MV Matching up to Degree `100 L₂² ≪ L₂¹⁰` (`LP17` slack `10 - 2 = 8`):**
There exists `T_mv ≥ exp(exp(exp 3))` such that for all `T ≥ T_mv`, any prime set `P` with
`∀ p ∈ P, p ≤ T^{L₂^{-10}}`, any `M ≤ 100 (L_2 T)²`, and `∀ p ∈ P, |a p| ≤ A` (`0 ≤ A`):
the MV off-diagonal error is bounded by `(2 / √T) * A ^ M`. -/
theorem mv_degree_100_L2_sq_zero_loss :
    (10 : ℝ) - 2 = 8 ∧
    ∃ T_mv : ℝ, Real.exp (Real.exp (Real.exp 3)) ≤ T_mv ∧
      ∀ {T A : ℝ} {P : Finset ℕ} {a : ℕ → ℝ} {M : ℕ}, T_mv ≤ T → 0 ≤ A →
        (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, (p : ℝ) ≤ T ^ ((L_2 T) ^ (-(10 : ℝ)))) →
        (∀ p ∈ P, |a p| ≤ A) → (M : ℝ) ≤ 100 * (L_2 T) ^ 2 →
        |((1 / T) * ∫ t in T..(2 * T), (primeShellPoly P a t) ^ M) -
          E_rand P (fun θ => (steinhausShellPoly P a θ) ^ M)| ≤
          (2 / Real.sqrt T) * A ^ M := by
  refine ⟨by norm_num, ?_⟩
  have hT_big : ∀ᶠ T : ℝ in atTop, 400 * (L_2 T) ^ (-(8 : ℝ)) ≤ 1 := by
    have ht : Tendsto (fun T : ℝ => 400 * (L_2 T) ^ (-(8 : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℝ => (L_2 T) ^ (-(8 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 8)).comp
          (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
      simpa only [mul_zero] using h0.const_mul 400
    filter_upwards [(tendsto_order.mp ht).2 1 zero_lt_one] with T hT; exact hT.le
  obtain ⟨T_mv, hT_mv⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (Real.exp (Real.exp (Real.exp 3)))).and hT_big)
  refine ⟨T_mv, (hT_mv T_mv le_rfl).1, fun {T A P a M} hT hA hP hPB ha hM => ?_⟩
  obtain ⟨hTe3, h400⟩ := hT_mv T hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe3
  have hT_gt1 : 1 < T := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (Real.exp (Real.exp 3)), Real.exp_pos (Real.exp 3)]) hTe3
  have hL2_pos : 0 < L_2 T := by
    unfold L_2
    have h1 : Real.exp 3 ≤ Real.log (Real.log T) := by
      rw [← Real.log_exp (Real.exp 3)]; apply Real.log_le_log (Real.exp_pos _)
      rw [← Real.log_exp (Real.exp (Real.exp 3))]; exact Real.log_le_log (Real.exp_pos _) hTe3
    exact lt_of_lt_of_le (Real.exp_pos 3) h1
  set B : ℕ := max 1 ⌊T ^ ((L_2 T) ^ (-(10 : ℝ)))⌋₊
  have hB1 : 1 ≤ B := le_max_left _ _
  have hPB_nat : ∀ p ∈ P, p ≤ B := fun p hp =>
    le_trans (Nat.le_floor (hPB p hp)) (le_max_right _ _)
  have hB_le : (B : ℝ) ≤ T ^ ((L_2 T) ^ (-(10 : ℝ))) := by
    have h1 : (1 : ℝ) ≤ T ^ ((L_2 T) ^ (-(10 : ℝ))) :=
      Real.one_le_rpow hT_gt1.le (Real.rpow_nonneg hL2_pos.le _)
    have hfl : (⌊T ^ ((L_2 T) ^ (-(10 : ℝ)))⌋₊ : ℝ) ≤ T ^ ((L_2 T) ^ (-(10 : ℝ))) :=
      Nat.floor_le (by positivity)
    rw [show (B : ℝ) = max (1 : ℝ) (⌊T ^ ((L_2 T) ^ (-(10 : ℝ)))⌋₊ : ℝ) by dsimp only [B]; push_cast; rfl]
    exact max_le h1 hfl
  have hmv := mv_poly_moment_match_steinhaus hP hB1 hPB_nat a M hT_pos
  have hsum_le : ∑ p ∈ P, |a p| / Real.sqrt (p : ℝ) ≤ A * (B : ℝ) := by
    have hcard : (P.card : ℝ) ≤ (B : ℝ) := by
      have hsub : P ⊆ Finset.Icc 1 B := fun p hp =>
        Finset.mem_Icc.mpr ⟨(hP p hp).one_le, hPB_nat p hp⟩
      calc (P.card : ℝ) ≤ ((Finset.Icc 1 B).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (B : ℝ) := by simp
    calc ∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)
        ≤ ∑ _p ∈ P, A := Finset.sum_le_sum fun p hp => by
          have h1 : 1 ≤ Real.sqrt (p : ℝ) := by
            rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; exact_mod_cast (hP p hp).one_le
          exact (div_le_self (abs_nonneg _) h1).trans (ha p hp)
      _ = (P.card : ℝ) * A := by simp
      _ ≤ (B : ℝ) * A := mul_le_mul_of_nonneg_right hcard hA
      _ = A * (B : ℝ) := mul_comm _ _
  have hBM_le : ((B ^ M : ℕ) : ℝ) * ((B : ℝ) ^ M) ≤ Real.sqrt T := by
    rw [Nat.cast_pow, ← mul_pow, ← sq]
    calc ((B : ℝ) ^ 2) ^ M ≤ ((T ^ ((L_2 T) ^ (-(10 : ℝ)))) ^ 2) ^ M :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 2) M
      _ = T ^ (2 * (M : ℝ) * (L_2 T) ^ (-(10 : ℝ))) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le,
            ← Real.rpow_natCast _ M, ← Real.rpow_mul hT_pos.le]; congr 1; push_cast; ring
      _ ≤ T ^ (1 / 2 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hT_gt1.le ?_
          have h1 : 2 * (M : ℝ) * (L_2 T) ^ (-(10 : ℝ)) ≤
              2 * (100 * (L_2 T) ^ 2) * (L_2 T) ^ (-(10 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num))
              (Real.rpow_nonneg hL2_pos.le _)
          have h2 : (L_2 T) ^ 2 * (L_2 T) ^ (-(10 : ℝ)) = (L_2 T) ^ (-(8 : ℝ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hL2_pos]; norm_num
          linarith [show 2 * (100 * (L_2 T) ^ 2) * (L_2 T) ^ (-(10 : ℝ)) =
            200 * (L_2 T) ^ (-(8 : ℝ)) by rw [← h2]; ring]
      _ = Real.sqrt T := (Real.sqrt_eq_rpow T).symm
  refine hmv.trans ?_
  calc (2 * ((B ^ M : ℕ) : ℝ) / T) * (∑ p ∈ P, |a p| / Real.sqrt (p : ℝ)) ^ M
      ≤ (2 * ((B ^ M : ℕ) : ℝ) / T) * (A * (B : ℝ)) ^ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_le M)
          (by positivity)
    _ = (2 * (((B ^ M : ℕ) : ℝ) * (B : ℝ) ^ M) / T) * A ^ M := by rw [mul_pow]; ring
    _ ≤ (2 * Real.sqrt T / T) * A ^ M :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBM_le (by norm_num)) hT_pos.le) (by positivity)
    _ = (2 / Real.sqrt T) * A ^ M := by
        congr 1; field_simp [hT_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne']
        exact Real.sq_sqrt hT_pos.le

/-! ## 4. 1D Gallagher / Sobolev Coherence Bound at Scale `δ_k = e^{-k}` -/

/-- **1D Gallagher / Sobolev Short-Interval Coherence & Derivative-Variance Bound:**
1. For any `C¹` function `f : ℝ → ℝ` on `[u, u + δ]` (`δ > 0`) and any `t ∈ [u, u + δ]`:
   `f t ^ 2 ≤ (1 / δ) * ∫ x in u..(u + δ), f x ^ 2 + 2 * ∫ x in u..(u + δ), |f x * deriv f x|`;
2. At Gallagher scale `δ_k = e^{-k}` (`k : ℕ`, `1 ≤ k`), the normalized prime-derivative variance
   `e^{-2 k} ∑_{p ≤ exp(e^k)} (log p)² / p` is uniformly bounded by `7`. -/
theorem gallagher_short_interval_sobolev_bound :
    (∀ {f : ℝ → ℝ} {u δ t : ℝ}, 0 < δ → u ≤ t → t ≤ u + δ →
      (∀ x ∈ Set.Icc u (u + δ), DifferentiableAt ℝ f x) →
      ContinuousOn (deriv f) (Set.Icc u (u + δ)) →
      f t ^ 2 ≤ ((1 / δ) * ∫ x in u..(u + δ), f x ^ 2) +
        2 * ∫ x in u..(u + δ), |f x * deriv f x|) ∧
    (∀ k : ℕ, 1 ≤ k →
      Real.exp (-2 * (k : ℝ)) *
        ∑ p ∈ primeSet (Real.exp (Real.exp (k : ℝ))), (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 7) := by
  constructor
  · intro f u δ t hδ hut htu hdiff hcd
    have hf_cont : ContinuousOn f (Set.Icc u (u + δ)) :=
      fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    have hftc : ∀ x ∈ Set.Icc u (u + δ),
        f t ^ 2 - f x ^ 2 ≤ 2 * ∫ y in u..(u + δ), |f y * deriv f y| := by
      intro x hx
      have hderiv_sq : ∀ y ∈ Set.uIcc x t,
          HasDerivAt (fun z : ℝ => f z ^ 2) (2 * (f y * deriv f y)) y := fun y hy => by
        have hy_in : y ∈ Set.Icc u (u + δ) := by
          rcases le_total x t with hxt | htx
          · rw [Set.uIcc_of_le hxt] at hy; exact ⟨le_trans hx.1 hy.1, le_trans hy.2 htu⟩
          · rw [Set.uIcc_of_ge htx] at hy; exact ⟨le_trans hut hy.1, le_trans hy.2 hx.2⟩
        convert (hdiff y hy_in).hasDerivAt.pow 2 using 1; ring
      have hcont_prod : ContinuousOn (fun y : ℝ => 2 * (f y * deriv f y)) (Set.Icc u (u + δ)) :=
        continuousOn_const.mul (hf_cont.mul hcd)
      have hint_xt : IntervalIntegrable (fun y : ℝ => 2 * (f y * deriv f y)) volume x t := by
        rcases le_total x t with hxt | htx
        · exact (hcont_prod.mono (Set.Icc_subset_Icc hx.1 htu)).intervalIntegrable_of_Icc hxt
        · exact ((hcont_prod.mono (Set.Icc_subset_Icc hut hx.2)).intervalIntegrable_of_Icc htx).symm
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq hint_xt
      have habs_int : |∫ y in x..t, 2 * (f y * deriv f y)| ≤
          2 * ∫ y in u..(u + δ), |f y * deriv f y| := by
        have hcont_abs : ContinuousOn (fun y : ℝ => |f y * deriv f y|) (Set.Icc u (u + δ)) :=
          (hf_cont.mul hcd).abs
        rcases le_total x t with hxt | htx
        · calc |∫ y in x..t, 2 * (f y * deriv f y)|
              ≤ ∫ y in x..t, |2 * (f y * deriv f y)| := intervalIntegral.abs_integral_le_integral_abs hxt
            _ = 2 * ∫ y in x..t, |f y * deriv f y| := by
                simp_rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact intervalIntegral.integral_const_mul _ _
            _ ≤ 2 * ∫ y in u..(u + δ), |f y * deriv f y| := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                rw [intervalIntegral.integral_of_le hxt, intervalIntegral.integral_of_le (by linarith)]
                exact setIntegral_mono_set (hcont_abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
                  (ae_of_all _ fun _ => abs_nonneg _)
                  (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc hx.1 htu))
        · rw [intervalIntegral.integral_symm t x, abs_neg]
          calc |∫ y in t..x, 2 * (f y * deriv f y)|
              ≤ ∫ y in t..x, |2 * (f y * deriv f y)| := intervalIntegral.abs_integral_le_integral_abs htx
            _ = 2 * ∫ y in t..x, |f y * deriv f y| := by
                simp_rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact intervalIntegral.integral_const_mul _ _
            _ ≤ 2 * ∫ y in u..(u + δ), |f y * deriv f y| := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                rw [intervalIntegral.integral_of_le htx, intervalIntegral.integral_of_le (by linarith)]
                exact setIntegral_mono_set (hcont_abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
                  (ae_of_all _ fun _ => abs_nonneg _)
                  (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc hut hx.2))
      linarith [(abs_le.mp (heq ▸ habs_int)).2]
    have hsq_int : IntervalIntegrable (fun x : ℝ => f x ^ 2) volume u (u + δ) :=
      (hf_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have havg : ∫ _x in u..(u + δ), f t ^ 2 ≤
        ∫ x in u..(u + δ), (f x ^ 2 + 2 * ∫ y in u..(u + δ), |f y * deriv f y|) := by
      refine intervalIntegral.integral_mono_on (by linarith : u ≤ u + δ)
        intervalIntegrable_const (hsq_int.add intervalIntegrable_const) (fun x hx => ?_)
      have h := hftc x hx; linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, show u + δ - u = δ by ring,
      intervalIntegral.integral_add hsq_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, show u + δ - u = δ by ring] at havg
    have hdiv := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ 1 / δ)
    have h1 : (1 / δ) * (δ * f t ^ 2) = f t ^ 2 := by field_simp [hδ.ne']
    have h2 : (1 / δ) * ((∫ x in u..(u + δ), f x ^ 2) + δ * (2 * ∫ y in u..(u + δ), |f y * deriv f y|)) =
        (1 / δ) * (∫ x in u..(u + δ), f x ^ 2) + 2 * ∫ y in u..(u + δ), |f y * deriv f y| := by
      field_simp [hδ.ne']
    rwa [h1, h2] at hdiv
  · intro k hk
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hexpk_ge2 : 2 ≤ Real.exp (k : ℝ) := by
      calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr hk_ge1
    have hx_ge2 : 2 ≤ Real.exp (Real.exp (k : ℝ)) := by
      calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        _ ≤ Real.exp (Real.exp (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hterm : ∀ p ∈ primeSet (Real.exp (Real.exp (k : ℝ))),
        (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ Real.exp (k : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
      intro p hp
      have hpr := primeSet_prime _ p hp
      have hp_le : (p : ℝ) ≤ Real.exp (Real.exp (k : ℝ)) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le (Real.exp_pos _).le)
      have hlogp_le : Real.log (p : ℝ) ≤ Real.exp (k : ℝ) := by
        rw [← Real.log_exp (Real.exp (k : ℝ))]
        exact Real.log_le_log (by exact_mod_cast hpr.pos) hp_le
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      rw [sq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hlogp_le (by positivity)
    have hsum1 : ∑ p ∈ primeSet (Real.exp (Real.exp (k : ℝ))), (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤
        Real.exp (k : ℝ) * (Real.exp (k : ℝ) + 6) := by
      calc ∑ p ∈ primeSet (Real.exp (Real.exp (k : ℝ))), (Real.log (p : ℝ)) ^ 2 / (p : ℝ)
          ≤ ∑ p ∈ primeSet (Real.exp (Real.exp (k : ℝ))), Real.exp (k : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = Real.exp (k : ℝ) * ∑ p ∈ primeSet (Real.exp (Real.exp (k : ℝ))), Real.log (p : ℝ) / (p : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (k : ℝ) * (Real.exp (k : ℝ) + 6) := by
            have hm := sum_log_div_prime_le hx_ge2
            rw [Real.log_exp] at hm
            exact mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    have hprod : Real.exp (-2 * (k : ℝ)) * (Real.exp (k : ℝ) * (Real.exp (k : ℝ) + 6)) =
        1 + 6 * Real.exp (-(k : ℝ)) := by
      have h1 : Real.exp (-2 * (k : ℝ)) * Real.exp (k : ℝ) = Real.exp (-(k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(k : ℝ)) * Real.exp (k : ℝ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-2 * (k : ℝ)) * (Real.exp (k : ℝ) * (Real.exp (k : ℝ) + 6))
          = (Real.exp (-2 * (k : ℝ)) * Real.exp (k : ℝ)) * Real.exp (k : ℝ) +
            6 * (Real.exp (-2 * (k : ℝ)) * Real.exp (k : ℝ)) := by ring
        _ = 1 + 6 * Real.exp (-(k : ℝ)) := by rw [h1, h2]
    have hexp_le1 : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-2 * (k : ℝ)) *
          ∑ p ∈ primeSet (Real.exp (Real.exp (k : ℝ))), (Real.log (p : ℝ)) ^ 2 / (p : ℝ)
        ≤ Real.exp (-2 * (k : ℝ)) * (Real.exp (k : ℝ) * (Real.exp (k : ℝ) + 6)) :=
          mul_le_mul_of_nonneg_left hsum1 (Real.exp_pos _).le
      _ = 1 + 6 * Real.exp (-(k : ℝ)) := hprod
      _ ≤ 7 := by linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `GallagherMVMoments`: exercises `mv_poly_moment_match_steinhaus`
on `P = {2, 3}`, `M = 2` and `gallagher_short_interval_sobolev_bound` at `k = 1`. -/
example :
    |((1 / (10 : ℝ)) * ∫ t in (10 : ℝ)..(2 * 10), (primeShellPoly {2, 3} (fun _ => 1) t) ^ 2) -
      E_rand ({2, 3} : Finset ℕ) (fun θ => (steinhausShellPoly {2, 3} (fun _ => 1) θ) ^ 2)| ≤
      (2 * ((3 ^ 2 : ℕ) : ℝ) / 10) * (∑ p ∈ ({2, 3} : Finset ℕ), |(1 : ℝ)| / Real.sqrt (p : ℝ)) ^ 2 ∧
    Real.exp (-2 * ((1 : ℕ) : ℝ)) *
      ∑ p ∈ primeSet (Real.exp (Real.exp ((1 : ℕ) : ℝ))), (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 7 := by
  refine ⟨mv_poly_moment_match_steinhaus (P := {2, 3}) (B := 3) ?_ (by norm_num) ?_ (fun _ => 1) 2 (by norm_num),
    gallagher_short_interval_sobolev_bound.2 1 le_rfl⟩
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> decide
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> decide

end BallotBessel.OmniSqrt2
