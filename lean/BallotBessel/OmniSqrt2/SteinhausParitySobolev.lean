/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import BallotBessel.OmniSqrt2.GallagherMVMoments
import BallotBessel.OmniSqrt2.SteinhausEvenMoments
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart1B
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2 Unified (`785-2B2`) — Real Truncated Exponential, `cos`/`sin` Steinhaus Parity & Mixed MV Transfer

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero analytic-bridge `structure`s):
1. **`realTruncExp`, `hasDerivAt_realTruncExp`, `exp_two_le_four_realTruncExp_sq`:**
   Real Taylor truncation of `exp x` with exact derivative `realTruncExp R` and domination
   `exp (2 x) ≤ 4 * (realTruncExp R x)²` on `|x| ≤ R / 10`.
2. **`steinhaus_realTruncExp_sq_le`:**
   `E_rand P (fun θ => (realTruncExp R (steinhausShellPoly P a θ))²) ≤ exp (2 * shellVar P a)`
   via `SteinhausEvenMoments.steinhaus_even_moment_le_gaussian` and odd-moment cancellation.
3. **`steinhaus_cos_fn_mul_sin_poly_sq_le` (`cos`/`sin` Parity Lemma):**
   For ANY nonnegative continuous `F(θ)` invariant under single-coordinate reflection `θ_p ↦ 2π - θ_p`
   (e.g. any function of `(cos (θ p))_{p ∈ P}`):
   `E_rand P (fun θ => F θ * (∑ p : P, b p.1 * sin (θ p))²) ≤ (∑ p ∈ P, (b p)²) * E_rand P F`.
4. **`mv_trig_prod_match_steinhaus`:**
   Unified Montgomery–Vaughan diagonal match for ANY finite product of real/complex prime
   trigonometric polynomials `∑_{p ∈ P} (α_j p * e^{i t log p} + β_j p * e^{-i t log p})`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1.HarperComb (truncExp exp_two_re_le_truncExp_sq)
open MicroWindow.SeamC
  (steinhausPhaseMeasure steinhausMeasure E_rand E_rand_prod_exp_int)

namespace BallotBessel.OmniSqrt2

noncomputable section

/-! ## 1. Real Truncated Exponential & Sine Prime-Shell Polynomials -/

/-- Real truncated exponential `∑_{n=0}^R x^n / n!`. -/
def realTruncExp (R : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (R + 1), x ^ n / (Nat.factorial n : ℝ)

/-- Real prime-shell sine polynomial `∑_{p ∈ P} (b p / √p) sin (t log p)`. -/
def primeShellSinPoly (P : Finset ℕ) (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ P, (b p / Real.sqrt (p : ℝ)) * Real.sin (t * Real.log (p : ℝ))

/-- Steinhaus sine counterpart `∑_{p : P} (b p / √p) sin (θ p)`. -/
def steinhausSinPoly (P : Finset ℕ) (b : ℕ → ℝ) (θ : P → ℝ) : ℝ :=
  ∑ p : P, (b p.1 / Real.sqrt (p.1 : ℝ)) * Real.sin (θ p)

/-- Exact derivative of `primeShellPoly P a` is `-primeShellSinPoly P (fun p => a p * log p)`. -/
theorem hasDerivAt_primeShellPoly (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (primeShellPoly P a) (-primeShellSinPoly P (fun p => a p * Real.log (p : ℝ)) t) t := by
  unfold primeShellPoly primeShellSinPoly
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun p _ => ?_
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log (p : ℝ)) (Real.log (p : ℝ)) t := by
    simpa using (hasDerivAt_id t).mul_const (Real.log (p : ℝ))
  have h2 := (h1.cos).const_mul (a p / Real.sqrt (p : ℝ))
  exact h2.congr_deriv (by ring)

/-- Exact derivative `d/dx (realTruncExp (R + 1) x) = realTruncExp R x`. -/
theorem hasDerivAt_realTruncExp (R : ℕ) (x : ℝ) :
    HasDerivAt (realTruncExp (R + 1)) (realTruncExp R x) x := by
  unfold realTruncExp
  have hsplit : (fun u : ℝ => ∑ n ∈ Finset.range (R + 2), u ^ n / (Nat.factorial n : ℝ)) =
      fun u => (1 : ℝ) + ∑ n ∈ Finset.range (R + 1), u ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
    ext u; rw [Finset.sum_range_succ', add_comm]; simp
  rw [hsplit]
  have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x (1 : ℝ)
  have hsum : HasDerivAt (fun u : ℝ => ∑ n ∈ Finset.range (R + 1), u ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
      (∑ n ∈ Finset.range (R + 1), x ^ n / (Nat.factorial n : ℝ)) x := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    have hp := (hasDerivAt_pow (n + 1) x).div_const (Nat.factorial (n + 1) : ℝ)
    convert hp using 1
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hfac, hn1]
  exact (h0.add hsum).congr_deriv (by simp)

/-- Real truncated-exponential domination `exp (2 x) ≤ 4 * (realTruncExp R x)²` on `|x| ≤ R / 10`. -/
theorem exp_two_le_four_realTruncExp_sq {R : ℕ} (hR : 2 ≤ R) {x : ℝ} (hx : |x| ≤ (R : ℝ) / 10) :
    Real.exp (2 * x) ≤ 4 * (realTruncExp R x) ^ 2 := by
  have h := exp_two_re_le_truncExp_sq hR (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx)
  have hcast : truncExp R (x : ℂ) = ((realTruncExp R x : ℝ) : ℂ) := by
    unfold truncExp realTruncExp; push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re] at h
  have hR_real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hexp_le : Real.exp (2 * Real.exp (-(R : ℝ) / 2)) ≤ 4 := by
    have h1 : Real.exp (-(R : ℝ) / 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp (2 * Real.exp (-(R : ℝ) / 2)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_lt_d9]
  exact h.trans (mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _))

/-! ## 2. Measure-Preserving Reflections & Shifts on `steinhausMeasure` -/

private lemma measurePreserving_pi_comp {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} (hf : ∀ i : ι, MeasurePreserving (f i) steinhausPhaseMeasure steinhausPhaseMeasure) :
    MeasurePreserving (fun θ : ι → ℝ => fun i => f i (θ i))
      (Measure.pi fun _ : ι => steinhausPhaseMeasure)
      (Measure.pi fun _ : ι => steinhausPhaseMeasure) := by
  have hmeas : Measurable (fun θ : ι → ℝ => fun i => f i (θ i)) :=
    measurable_pi_iff.mpr fun i => (hf i).measurable.comp (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun θ : ι → ℝ => fun i => f i (θ i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => f i ⁻¹' s i) := by
    ext θ; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => (hf i).measure_preimage (hs i).nullMeasurableSet

private lemma steinhausPhaseMeasure_reflect :
    MeasurePreserving (fun x : ℝ => 2 * Real.pi - x) steinhausPhaseMeasure steinhausPhaseMeasure := by
  unfold steinhausPhaseMeasure
  have hmp_vol : MeasurePreserving (fun x : ℝ => 2 * Real.pi - x) (volume : Measure ℝ) volume := by
    have hcomp := (measurePreserving_add_left (volume : Measure ℝ) (2 * Real.pi)).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    have heq : ((fun x : ℝ => 2 * Real.pi + x) ∘ Neg.neg) = fun x : ℝ => 2 * Real.pi - x := by
      ext x; simp [sub_eq_add_neg]
    rwa [heq] at hcomp
  have hm : Measurable (fun x : ℝ => 2 * Real.pi - x) := measurable_const.sub measurable_id
  refine ⟨hm, ?_⟩
  have hpre : (fun x : ℝ => 2 * Real.pi - x) ⁻¹' Set.Icc (0 : ℝ) (2 * Real.pi) = Set.Icc (0 : ℝ) (2 * Real.pi) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h1 := hmp_vol.restrict_preimage (s := Set.Icc (0 : ℝ) (2 * Real.pi)) measurableSet_Icc
  rw [hpre] at h1
  ext s hs
  rw [Measure.map_apply hm hs, smul_apply, smul_apply, ← Measure.map_apply hm hs, h1.map_eq]

private lemma steinhausMeasure_update_reflect {P : Finset ℕ} (p : P) :
    MeasurePreserving (fun θ : P → ℝ => Function.update θ p (2 * Real.pi - θ p))
      (steinhausMeasure P) (steinhausMeasure P) := by
  unfold steinhausMeasure
  have hmp : ∀ q : P, MeasurePreserving (fun x : ℝ => if q = p then 2 * Real.pi - x else x)
      steinhausPhaseMeasure steinhausPhaseMeasure := fun q => by
    by_cases hq : q = p
    · subst hq; simpa using steinhausPhaseMeasure_reflect
    · simp only [hq, ↓reduceIte]; exact MeasurePreserving.id _
  have hpi := measurePreserving_pi_comp hmp
  rwa [show (fun θ : P → ℝ => fun q : P => if q = p then 2 * Real.pi - θ q else θ q) =
      fun θ => Function.update θ p (2 * Real.pi - θ p) by
    ext θ q; by_cases hq : q = p
    · subst hq; simp
    · simp [hq]] at hpi

private lemma steinhausPhaseMeasure_shift_pi :
    MeasurePreserving (fun x : ℝ => if x < Real.pi then x + Real.pi else x - Real.pi)
      steinhausPhaseMeasure steinhausPhaseMeasure := by
  unfold steinhausPhaseMeasure
  set f : ℝ → ℝ := fun x => if x < Real.pi then x + Real.pi else x - Real.pi
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Iio (measurable_id.add_const _) (measurable_id.sub_const _)
  refine ⟨hf_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hf_meas hs, smul_apply, smul_apply,
    Measure.restrict_apply (hf_meas hs), Measure.restrict_apply hs]; congr 1
  -- Drop the null endpoints `{0, π, 2π}` using `Ioo` decomposition
  have hl : volume (f ⁻¹' s ∩ Set.Icc 0 (2 * Real.pi)) =
      volume ((fun x => x + Real.pi) ⁻¹' (s ∩ Set.Ioo Real.pi (2 * Real.pi))) +
      volume ((fun x => x - Real.pi) ⁻¹' (s ∩ Set.Ioo 0 Real.pi)) := by
    set L1 : Set ℝ := (fun x => x + Real.pi) ⁻¹' (s ∩ Set.Ioo Real.pi (2 * Real.pi))
    set L2 : Set ℝ := (fun x => x - Real.pi) ⁻¹' (s ∩ Set.Ioo 0 Real.pi)
    have hsub1 : L1 ∪ L2 ⊆ f ⁻¹' s ∩ Set.Icc 0 (2 * Real.pi) := by
      rintro x (⟨hsx, h1, h2⟩ | ⟨hsx, h1, h2⟩)
      · have hlt : x < Real.pi := by linarith
        exact ⟨by simpa [f, hlt] using hsx, by linarith, by linarith⟩
      · have hge : ¬(x < Real.pi) := by linarith
        exact ⟨by simpa [f, hge] using hsx, by linarith, by linarith⟩
    have hdiff_null : volume ((f ⁻¹' s ∩ Set.Icc 0 (2 * Real.pi)) \ (L1 ∪ L2)) = 0 := by
      refine measure_mono_null (t := ({0, Real.pi, 2 * Real.pi} : Set ℝ)) (fun x hx => ?_)
        (by simp [Set.Finite.measure_zero])
      obtain ⟨⟨hsx, h0, h2p⟩, hnot⟩ := hx
      simp only [Set.mem_union, L1, L2, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, not_or] at hnot
      by_cases hlt : x < Real.pi
      · simp only [Set.mem_preimage, f, hlt, ↓reduceIte] at hsx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · have hxpos : 0 < x := lt_of_le_of_ne h0 (Ne.symm hx0)
          exact absurd ⟨hsx, by linarith, by linarith⟩ hnot.1
      · simp only [Set.mem_preimage, f, hlt, ↓reduceIte] at hsx
        by_cases hxp : x = Real.pi
        · exact Or.inr (Or.inl hxp)
        · by_cases hx2p : x = 2 * Real.pi
          · exact Or.inr (Or.inr hx2p)
          · have hgt : Real.pi < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxp)
            have hlt2 : x < 2 * Real.pi := lt_of_le_of_ne h2p hx2p
            exact absurd ⟨hsx, by linarith, by linarith⟩ hnot.2
    have hdisj : Disjoint L1 L2 := Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [L1, L2, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo] at h1 h2; linarith
    have hmeas2 : MeasurableSet L2 := (hs.inter measurableSet_Ioo).preimage (measurable_id.sub_const _)
    have hmeas12 : MeasurableSet (L1 ∪ L2) :=
      ((hs.inter measurableSet_Ioo).preimage (measurable_id.add_const _)).union hmeas2
    have heq_vol : volume (f ⁻¹' s ∩ Set.Icc 0 (2 * Real.pi)) = volume (L1 ∪ L2) := by
      have h1 := measure_inter_add_sdiff (μ := volume) (f ⁻¹' s ∩ Set.Icc 0 (2 * Real.pi)) hmeas12
      rw [hdiff_null, add_zero, Set.inter_eq_right.mpr hsub1] at h1; exact h1.symm
    rw [heq_vol, measure_union hdisj hmeas2]
  have hr : volume (s ∩ Set.Icc 0 (2 * Real.pi)) =
      volume (s ∩ Set.Ioo Real.pi (2 * Real.pi)) + volume (s ∩ Set.Ioo 0 Real.pi) := by
    set R1 : Set ℝ := s ∩ Set.Ioo Real.pi (2 * Real.pi)
    set R2 : Set ℝ := s ∩ Set.Ioo 0 Real.pi
    have hsub : R1 ∪ R2 ⊆ s ∩ Set.Icc 0 (2 * Real.pi) := by
      rintro x (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hx, by linarith [Real.pi_pos], h2.le⟩
      · exact ⟨hx, h1.le, by linarith [Real.pi_pos]⟩
    have hdiff_null : volume ((s ∩ Set.Icc 0 (2 * Real.pi)) \ (R1 ∪ R2)) = 0 := by
      refine measure_mono_null (t := ({0, Real.pi, 2 * Real.pi} : Set ℝ)) (fun x hx => ?_)
        (by simp [Set.Finite.measure_zero])
      obtain ⟨⟨hsx, h0, h2p⟩, hnot⟩ := hx
      simp only [Set.mem_union, R1, R2, Set.mem_inter_iff, Set.mem_Ioo, not_or] at hnot
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · by_cases hxp : x = Real.pi
        · exact Or.inr (Or.inl hxp)
        · by_cases hx2p : x = 2 * Real.pi
          · exact Or.inr (Or.inr hx2p)
          · have hxpos : 0 < x := lt_of_le_of_ne h0 (Ne.symm hx0)
            have hlt2 : x < 2 * Real.pi := lt_of_le_of_ne h2p hx2p
            rcases lt_or_gt_of_ne hxp with hlt | hgt
            · exact absurd ⟨hsx, hxpos, hlt⟩ hnot.2
            · exact absurd ⟨hsx, hgt, hlt2⟩ hnot.1
    have hdisj : Disjoint R1 R2 := Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [R1, R2, Set.mem_inter_iff, Set.mem_Ioo] at h1 h2; linarith
    have hmeas12 : MeasurableSet (R1 ∪ R2) := (hs.inter measurableSet_Ioo).union (hs.inter measurableSet_Ioo)
    have heq_vol : volume (s ∩ Set.Icc 0 (2 * Real.pi)) = volume (R1 ∪ R2) := by
      have h1 := measure_inter_add_sdiff (μ := volume) (s ∩ Set.Icc 0 (2 * Real.pi)) hmeas12
      rw [hdiff_null, add_zero, Set.inter_eq_right.mpr hsub] at h1; exact h1.symm
    rw [heq_vol, measure_union hdisj (hs.inter measurableSet_Ioo)]
  rw [hl, hr,
    (measurePreserving_add_right (volume : Measure ℝ) Real.pi).measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet,
    (measurePreserving_sub_right (volume : Measure ℝ) Real.pi).measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet]

/-! ## 3. Steinhaus `realTruncExp` Bound & `cos`/`sin` Parity Lemma -/

private lemma steinhaus_odd_moment_zero (P : Finset ℕ) (a : ℕ → ℝ) (m : ℕ) :
    E_rand P (fun θ => (steinhausShellPoly P a θ) ^ (2 * m + 1)) = 0 := by
  set φ : (P → ℝ) → (P → ℝ) := fun θ p => if θ p < Real.pi then θ p + Real.pi else θ p - Real.pi
  have hmp : MeasurePreserving φ (steinhausMeasure P) (steinhausMeasure P) :=
    measurePreserving_pi_comp (fun _ => steinhausPhaseMeasure_shift_pi)
  have hneg : ∀ θ : P → ℝ, steinhausShellPoly P a (φ θ) = -steinhausShellPoly P a θ := fun θ => by
    unfold steinhausShellPoly φ; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [Real.cos_add_pi]; ring
    · rw [Real.cos_sub_pi]; ring
  have hpow : ∀ θ : P → ℝ, (steinhausShellPoly P a (φ θ)) ^ (2 * m + 1) =
      -((steinhausShellPoly P a θ) ^ (2 * m + 1)) := fun θ => by
    rw [hneg θ, neg_pow, show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]; ring
  unfold E_rand
  have h1 : ∫ θ, (steinhausShellPoly P a (φ θ)) ^ (2 * m + 1) ∂(steinhausMeasure P) =
      ∫ θ, (steinhausShellPoly P a θ) ^ (2 * m + 1) ∂(steinhausMeasure P) := by
    have hcont : Continuous (fun θ : P → ℝ => (steinhausShellPoly P a θ) ^ (2 * m + 1)) := by
      unfold steinhausShellPoly; fun_prop
    have hm := integral_map (μ := steinhausMeasure P) hmp.measurable.aemeasurable hcont.aestronglyMeasurable
    rw [hmp.map_eq] at hm; exact hm.symm
  simp_rw [hpow] at h1; rw [integral_neg] at h1; linarith

private lemma integrable_finsetSum_loc {ι X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]; exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Steinhaus `realTruncExp` Second-Moment Bound (`steinhaus_realTruncExp_sq_le`):**
For ANY prime set `P`, weights `a : ℕ → ℝ`, and truncation degree `R : ℕ`:
`E_rand P (fun θ => (realTruncExp R (steinhausShellPoly P a θ))²) ≤ exp (2 * shellVar P a)`. -/
theorem steinhaus_realTruncExp_sq_le (P : Finset ℕ) (a : ℕ → ℝ) (R : ℕ) :
    E_rand P (fun θ => (realTruncExp R (steinhausShellPoly P a θ)) ^ 2) ≤
      Real.exp (2 * shellVar P a) := by
  have hcont_X : Continuous (steinhausShellPoly P a) := by
    unfold steinhausShellPoly; fun_prop
  have hint_pow : ∀ d : ℕ, Integrable (fun θ => (steinhausShellPoly P a θ) ^ d) (steinhausMeasure P) := fun d => by
    have hbd : ∀ θ : P → ℝ, |(steinhausShellPoly P a θ) ^ d| ≤ (∑ p : P, |a p.1 / Real.sqrt (p.1 : ℝ)|) ^ d := fun θ => by
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ d
      unfold steinhausShellPoly
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    exact Integrable.of_bound (hcont_X.pow d).aestronglyMeasurable _ (Filter.Eventually.of_forall fun θ => by
      simpa [Real.norm_eq_abs] using hbd θ)
  have hexpand : ∀ θ : P → ℝ, (realTruncExp R (steinhausShellPoly P a θ)) ^ 2 =
      ∑ i ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R + 1),
        (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) * (steinhausShellPoly P a θ) ^ (i + j) := fun θ => by
    unfold realTruncExp; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_add]; ring
  unfold E_rand; simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum_loc _ _ fun j _ => (hint_pow (i + j)).const_mul _]
  have hswap : ∑ i ∈ Finset.range (R + 1), ∫ θ, ∑ j ∈ Finset.range (R + 1),
        (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) * (steinhausShellPoly P a θ) ^ (i + j) ∂(steinhausMeasure P) =
      ∑ i ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R + 1),
        (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
          E_rand P (fun θ => (steinhausShellPoly P a θ) ^ (i + j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (hint_pow (i + j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; rfl
  rw [hswap]
  -- Group `(i, j)` by `d = i + j ∈ range (2 * R + 1)`; odd `d` vanish, even `d = 2m` bound by `(2 v)^m / m!`
  have hgroup : ∑ i ∈ Finset.range (R + 1), ∑ j ∈ Finset.range (R + 1),
        (1 / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))) *
          E_rand P (fun θ => (steinhausShellPoly P a θ) ^ (i + j)) =
      ∑ d ∈ Finset.range (2 * R + 1),
        (∑ p ∈ (Finset.range (R + 1) ×ˢ Finset.range (R + 1)).filter (fun ij => ij.1 + ij.2 = d),
          (1 / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ)))) *
          E_rand P (fun θ => (steinhausShellPoly P a θ) ^ d) := by
    rw [← Finset.sum_product']
    have hmap : ∀ ij ∈ Finset.range (R + 1) ×ˢ Finset.range (R + 1), ij.1 + ij.2 ∈ Finset.range (2 * R + 1) := by
      intro ij hij; simp only [Finset.mem_product, Finset.mem_range] at hij ⊢; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ij hij => by rw [(Finset.mem_filter.mp hij).2]
  rw [hgroup]
  have hterm_le : ∀ d ∈ Finset.range (2 * R + 1),
      (∑ p ∈ (Finset.range (R + 1) ×ˢ Finset.range (R + 1)).filter (fun ij => ij.1 + ij.2 = d),
          (1 / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ)))) *
        E_rand P (fun θ => (steinhausShellPoly P a θ) ^ d) ≤
      if Even d then (2 * shellVar P a) ^ (d / 2) / (Nat.factorial (d / 2) : ℝ) else 0 := fun d _ => by
    rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by ring
      rw [h2m, ite_eq_left_iff.mpr (fun h => absurd ⟨m, by ring⟩ h), Nat.mul_div_right m two_pos]
      have hcoeff_le : ∑ p ∈ (Finset.range (R + 1) ×ˢ Finset.range (R + 1)).filter (fun ij => ij.1 + ij.2 = 2 * m),
          (1 / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))) ≤ (2 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
        have hsub : (Finset.range (R + 1) ×ˢ Finset.range (R + 1)).filter (fun ij => ij.1 + ij.2 = 2 * m) ⊆
            (Finset.range (2 * m + 1)).image (fun i => (i, 2 * m - i)) := fun ij hij => by
          have heq := (Finset.mem_filter.mp hij).2
          exact Finset.mem_image.mpr ⟨ij.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
        have hsum_bin : ∑ i ∈ Finset.range (2 * m + 1),
            (1 / ((Nat.factorial i : ℝ) * (Nat.factorial (2 * m - i) : ℝ))) = (2 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
          have hchoose : ∀ i ∈ Finset.range (2 * m + 1),
              (1 / ((Nat.factorial i : ℝ) * (Nat.factorial (2 * m - i) : ℝ))) =
                ((Nat.choose (2 * m) i : ℝ)) / (Nat.factorial (2 * m) : ℝ) := fun i hi => by
            have hle : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hch := Nat.choose_mul_factorial_mul_factorial hle
            have hchR : (Nat.choose (2 * m) i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (2 * m - i) : ℝ) =
                (Nat.factorial (2 * m) : ℝ) := by exact_mod_cast hch
            have h1 : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
            have h2 : (Nat.factorial (2 * m - i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have h3 : (Nat.factorial (2 * m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [h1, h2, h3]; linarith
          rw [Finset.sum_congr rfl hchoose, ← Finset.sum_div]
          congr 1; exact_mod_cast Nat.sum_range_choose (2 * m)
        calc ∑ p ∈ (Finset.range (R + 1) ×ˢ Finset.range (R + 1)).filter (fun ij => ij.1 + ij.2 = 2 * m),
              (1 / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ)))
            ≤ ∑ p ∈ (Finset.range (2 * m + 1)).image (fun i => (i, 2 * m - i)),
              (1 / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = ∑ i ∈ Finset.range (2 * m + 1), (1 / ((Nat.factorial i : ℝ) * (Nat.factorial (2 * m - i) : ℝ))) :=
              Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).1
          _ = (2 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := hsum_bin
      have hmom : E_rand P (fun θ => (steinhausShellPoly P a θ) ^ (2 * m)) ≤
          ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))) * (shellVar P a) ^ m := by
        have h := steinhaus_even_moment_le_gaussian P (fun p => a p / Real.sqrt (p : ℝ)) m
        have hvar_eq : (1 / 2 : ℝ) * ∑ p ∈ P, (a p / Real.sqrt (p : ℝ)) ^ 2 = shellVar P a := by
          unfold shellVar; congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
        rwa [hvar_eq] at h
      have hmom_nn : 0 ≤ E_rand P (fun θ => (steinhausShellPoly P a θ) ^ (2 * m)) :=
        integral_nonneg fun θ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
      have hfac2m : (Nat.factorial (2 * m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfacm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2m_eq : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← pow_add]; congr 1; omega
      calc _ ≤ ((2 : ℝ) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
              (((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))) * (shellVar P a) ^ m) :=
            mul_le_mul hcoeff_le hmom hmom_nn (by positivity)
        _ = (2 * shellVar P a) ^ m / (Nat.factorial m : ℝ) := by
            rw [mul_pow, h2m_eq]; field_simp [hfac2m, hfacm]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)),
        steinhaus_odd_moment_zero P a m, mul_zero]
  refine (Finset.sum_le_sum hterm_le).trans ?_
  have hsum_even : ∑ d ∈ Finset.range (2 * R + 1),
        (if Even d then (2 * shellVar P a) ^ (d / 2) / (Nat.factorial (d / 2) : ℝ) else 0) =
      ∑ m ∈ Finset.range (R + 1), (2 * shellVar P a) ^ m / (Nat.factorial m : ℝ) := by
    rw [← Finset.sum_filter]
    have hbij : (Finset.range (2 * R + 1)).filter Even = (Finset.range (R + 1)).image (fun m => 2 * m) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hd, ⟨m, rfl⟩⟩; exact ⟨m, by omega, by ring⟩
      · rintro ⟨m, hm, rfl⟩; exact ⟨by omega, ⟨m, by ring⟩⟩
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => by omega)]
    exact Finset.sum_congr rfl fun m _ => by rw [Nat.mul_div_right m two_pos]
  rw [hsum_even]
  exact Real.sum_le_exp_of_nonneg (mul_nonneg zero_le_two (by unfold shellVar; positivity)) (R + 1)

/-- **5-Line `cos`/`sin` Steinhaus Parity Lemma (`steinhaus_cos_fn_mul_sin_poly_sq_le`):**
For ANY nonnegative continuous `F : (P → ℝ) → ℝ` invariant under single-coordinate reflection
`θ ↦ Function.update θ p (2π - θ p)` (e.g. any function of `(cos (θ p))_{p ∈ P}`):
`E_rand P (fun θ => F θ * (∑ p : P, b p.1 * sin (θ p))²) ≤ (∑ p ∈ P, (b p)²) * E_rand P F`. -/
theorem steinhaus_cos_fn_mul_sin_poly_sq_le (P : Finset ℕ) (b : ℕ → ℝ)
    {F : (P → ℝ) → ℝ} (hF_int : Integrable F (steinhausMeasure P))
    (hF_nn : ∀ θ, 0 ≤ F θ)
    (hF_even : ∀ (θ : P → ℝ) (p : P), F (Function.update θ p (2 * Real.pi - θ p)) = F θ) :
    E_rand P (fun θ => F θ * (∑ p : P, b p.1 * Real.sin (θ p)) ^ 2) ≤
      (∑ p ∈ P, (b p) ^ 2) * E_rand P F := by
  have hint_pair : ∀ p q : P, Integrable (fun θ : P → ℝ => F θ * (b p.1 * Real.sin (θ p) * (b q.1 * Real.sin (θ q))))
      (steinhausMeasure P) := fun p q => by
    refine Integrable.mono' (hF_int.const_mul (|b p.1| * |b q.1|)) ?_ (Filter.Eventually.of_forall fun θ => ?_)
    · exact hF_int.aestronglyMeasurable.mul
        ((aestronglyMeasurable_const.mul (Real.continuous_sin.comp (continuous_apply p)).aestronglyMeasurable).mul
          (aestronglyMeasurable_const.mul (Real.continuous_sin.comp (continuous_apply q)).aestronglyMeasurable))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn θ), abs_mul, abs_mul, abs_mul]
      have h1 : |b p.1| * |Real.sin (θ p)| ≤ |b p.1| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have h2 : |b q.1| * |Real.sin (θ q)| ≤ |b q.1| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have h3 := mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left h3 (hF_nn θ); linarith
  have hexp : ∀ θ : P → ℝ, F θ * (∑ p : P, b p.1 * Real.sin (θ p)) ^ 2 =
      ∑ p : P, ∑ q : P, F θ * (b p.1 * Real.sin (θ p) * (b q.1 * Real.sin (θ q))) := fun θ => by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
  unfold E_rand; simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum _ fun p _ => integrable_finsetSum_loc _ _ fun q _ => hint_pair p q]
  have hoff : ∀ p q : P, p ≠ q →
      ∫ θ, F θ * (b p.1 * Real.sin (θ p) * (b q.1 * Real.sin (θ q))) ∂(steinhausMeasure P) = 0 := fun p q hpq => by
    set φ : (P → ℝ) → (P → ℝ) := fun θ => Function.update θ p (2 * Real.pi - θ p)
    have hmp := steinhausMeasure_update_reflect p
    have hflip : ∀ θ : P → ℝ,
        F (φ θ) * (b p.1 * Real.sin (φ θ p) * (b q.1 * Real.sin (φ θ q))) =
          -(F θ * (b p.1 * Real.sin (θ p) * (b q.1 * Real.sin (θ q)))) := fun θ => by
      dsimp only [φ]
      rw [hF_even θ p, Function.update_self, Function.update_of_ne hpq.symm, Real.sin_two_pi_sub]; ring
    have h1 : ∫ θ, F (φ θ) * (b p.1 * Real.sin (φ θ p) * (b q.1 * Real.sin (φ θ q))) ∂(steinhausMeasure P) =
        ∫ θ, F θ * (b p.1 * Real.sin (θ p) * (b q.1 * Real.sin (θ q))) ∂(steinhausMeasure P) := by
      have hm := integral_map (μ := steinhausMeasure P) hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ (hint_pair p q).aestronglyMeasurable)
      rw [hmp.map_eq] at hm; exact hm.symm
    simp_rw [hflip] at h1; rw [integral_neg] at h1; linarith
  have hdiag : ∀ p : P,
      ∫ θ, F θ * (b p.1 * Real.sin (θ p) * (b p.1 * Real.sin (θ p))) ∂(steinhausMeasure P) ≤
        (b p.1) ^ 2 * ∫ θ, F θ ∂(steinhausMeasure P) := fun p => by
    rw [← integral_const_mul]
    refine integral_mono (hint_pair p p) (hF_int.const_mul _) fun θ => ?_
    have hsin : (Real.sin (θ p)) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (θ p), sq_nonneg (Real.cos (θ p))]
    have hrew : F θ * (b p.1 * Real.sin (θ p) * (b p.1 * Real.sin (θ p))) =
        ((b p.1) ^ 2 * F θ) * (Real.sin (θ p)) ^ 2 := by ring
    rw [hrew]; exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hF_nn θ)) hsin
  calc ∑ p : P, ∫ θ, ∑ q : P, F θ * (b p.1 * Real.sin (θ p) * (b q.1 * Real.sin (θ q))) ∂(steinhausMeasure P)
      = ∑ p : P, ∑ q : P, ∫ θ, F θ * (b p.1 * Real.sin (θ p) * (b q.1 * Real.sin (θ q))) ∂(steinhausMeasure P) :=
        Finset.sum_congr rfl fun p _ => MeasureTheory.integral_finsetSum _ fun q _ => hint_pair p q
    _ = ∑ p : P, ∫ θ, F θ * (b p.1 * Real.sin (θ p) * (b p.1 * Real.sin (θ p))) ∂(steinhausMeasure P) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_eq_single p (fun q _ hqp => hoff p q hqp.symm) (by simp)
    _ ≤ ∑ p : P, (b p.1) ^ 2 * ∫ θ, F θ ∂(steinhausMeasure P) := Finset.sum_le_sum fun p _ => hdiag p
    _ = (∑ p : P, (b p.1) ^ 2) * ∫ θ, F θ ∂(steinhausMeasure P) := (Finset.sum_mul _ _ _).symm
    _ = (∑ p ∈ P, (b p) ^ 2) * ∫ θ, F θ ∂(steinhausMeasure P) := by rw [Finset.sum_coe_sort P (fun p => (b p) ^ 2)]

/-! ## 4. Unified Mixed-Phase Montgomery–Vaughan Diagonal Matching -/

private lemma norm_integral_exp_I_le {ω T : ℝ} (hω : ω ≠ 0) (hT : 0 < T) :
    ‖(1 / T : ℂ) * ∫ t in T..(2 * T), Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / (T * |ω|) := by
  have hωc : ((ω : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun x : ℝ => Complex.exp (((ω * x : ℝ) : ℂ) * Complex.I) / ((ω : ℂ) * Complex.I))
        (Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) t := fun t _ => by
    have hlin : HasDerivAt (fun x : ℝ => ((ω * x : ℝ) : ℂ) * Complex.I) ((ω : ℂ) * Complex.I) t := by
      convert (Complex.ofRealCLM.hasDerivAt.const_mul ((ω : ℂ) * Complex.I)) using 1
      · ext x; simp [Complex.ofRealCLM_apply]; ring
      · simp
    simpa [mul_div_cancel_right₀ _ hωc] using hlin.cexp.div_const ((ω : ℂ) * Complex.I)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun x : ℝ =>
    Complex.exp (((ω * x : ℝ) : ℂ) * Complex.I)).intervalIntegrable _ _)]
  rw [norm_mul, ← sub_div, norm_div, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hT.le,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hnum : ‖Complex.exp (((ω * (2 * T) : ℝ) : ℂ) * Complex.I) - Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num)
  calc (1 / T) * (‖_‖ / |ω|) ≤ (1 / T) * (2 / |ω|) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (abs_nonneg _)) (by positivity)
    _ = 2 / (T * |ω|) := by ring

set_option maxHeartbeats 400000 in
/-- **Unified Mixed-Phase MV Diagonal Matching (`mv_trig_prod_match_steinhaus`):**
For ANY prime set `P` (`∀ p ∈ P, Nat.Prime p ∧ p ≤ B`), ANY `M : ℕ`, and ANY `M` complex
trigonometric forms `L_j(t) = ∑_{p ∈ P} (α j p * e^{i t log p} + β j p * e^{-i t log p})`:
`‖(1/T) ∫_T^{2T} (∏_j L_j(t)) dt - E_rand P (∏_j L_j^{rand})‖ ≤ (2 B^M / T) ∏_j ∑_{p ∈ P} (‖α j p‖ + ‖β j p‖)`. -/
theorem mv_trig_prod_match_steinhaus {P : Finset ℕ} {B M : ℕ} {T : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hB : 1 ≤ B) (hPB : ∀ p ∈ P, p ≤ B) (hT : 0 < T)
    (α β : Fin M → ℕ → ℂ) :
    ‖(1 / (T : ℂ)) * (∫ t in T..(2 * T),
        (∏ j : Fin M, ∑ p ∈ P, (α j p * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) +
          β j p * Complex.exp (((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I)))) -
      ∫ θ : P → ℝ,
        (∏ j : Fin M, ∑ p : P, (α j p.1 * Complex.exp ((θ p : ℂ) * Complex.I) +
          β j p.1 * Complex.exp (((-θ p : ℝ) : ℂ) * Complex.I))) ∂(steinhausMeasure P)‖ ≤
      (2 * (B : ℝ) ^ M / T) * ∏ j : Fin M, ∑ p ∈ P, (‖α j p‖ + ‖β j p‖) := by
  -- Expand each factor over `P × Bool` (`true` = `+1`, `false` = `-1`)
  let c : Fin M → (P × Bool) → ℂ := fun j s => if s.2 then α j s.1.1 else β j s.1.1
  let sgn : Bool → ℤ := fun b => if b then 1 else -1
  have hfac_t : ∀ (j : Fin M) (t : ℝ),
      ∑ p ∈ P, (α j p * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) +
        β j p * Complex.exp (((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I)) =
      ∑ s : P × Bool, c j s * Complex.exp ((((sgn s.2 : ℝ) * t * Real.log (s.1.1 : ℝ) : ℝ) : ℂ) * Complex.I) := fun j t => by
    rw [Fintype.sum_prod_type, ← Finset.sum_attach P (fun p =>
      α j p * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) +
      β j p * Complex.exp (((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I))]
    refine Finset.sum_congr rfl fun p _ => by simp [c, sgn]
  have hfac_θ : ∀ (j : Fin M) (θ : P → ℝ),
      ∑ p : P, (α j p.1 * Complex.exp ((θ p : ℂ) * Complex.I) +
        β j p.1 * Complex.exp (((-θ p : ℝ) : ℂ) * Complex.I)) =
      ∑ s : P × Bool, c j s * Complex.exp ((((sgn s.2 : ℝ) * θ s.1 : ℝ) : ℂ) * Complex.I) := fun j θ => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => by simp [c, sgn]
  simp_rw [hfac_t, hfac_θ, Fintype.prod_sum]
  let w : (Fin M → P × Bool) → ℂ := fun f => ∏ j : Fin M, c j (f j)
  let mult : (Fin M → P × Bool) → P → ℤ := fun f p => ∑ j : Fin M, if (f j).1 = p then sgn (f j).2 else 0
  have hprod_t : ∀ (f : Fin M → P × Bool) (t : ℝ),
      ∏ j : Fin M, c j (f j) * Complex.exp ((((sgn (f j).2 : ℝ) * t * Real.log ((f j).1.1 : ℝ) : ℝ) : ℂ) * Complex.I) =
      w f * Complex.exp ((((∑ p : P, (mult f p : ℝ) * Real.log (p.1 : ℝ)) * t : ℝ) : ℂ) * Complex.I) := fun f t => by
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]; congr 1
    have hsum : ∑ j : Fin M, (((sgn (f j).2 : ℝ) * t * Real.log ((f j).1.1 : ℝ) : ℝ) : ℂ) * Complex.I =
        (((∑ p : P, (mult f p : ℝ) * Real.log (p.1 : ℝ)) * t : ℝ) : ℂ) * Complex.I := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum]; congr 2
      have h1 : ∑ j : Fin M, (sgn (f j).2 : ℝ) * t * Real.log ((f j).1.1 : ℝ) =
          ∑ j : Fin M, ∑ p : P, if (f j).1 = p then (sgn (f j).2 : ℝ) * Real.log (p.1 : ℝ) * t else 0 :=
        Finset.sum_congr rfl fun j _ => by rw [Finset.sum_ite_eq]; simp; ring
      rw [h1, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [mult]; push_cast; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsum]
  have hprod_θ : ∀ (f : Fin M → P × Bool) (θ : P → ℝ),
      ∏ j : Fin M, c j (f j) * Complex.exp ((((sgn (f j).2 : ℝ) * θ (f j).1 : ℝ) : ℂ) * Complex.I) =
      w f * ∏ p : P, Complex.exp (Complex.I * ((mult f p : ℂ) * (θ p : ℂ))) := fun f θ => by
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]; congr 2
    have h1 : ∑ j : Fin M, (((sgn (f j).2 : ℝ) * θ (f j).1 : ℝ) : ℂ) * Complex.I =
        ∑ j : Fin M, ∑ p : P, if (f j).1 = p then Complex.I * ((sgn (f j).2 : ℂ) * (θ p : ℂ)) else 0 :=
      Finset.sum_congr rfl fun j _ => by rw [Finset.sum_ite_eq]; simp; ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [mult]; push_cast; rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  simp_rw [hprod_t, hprod_θ]
  have hint_t : ∀ f : Fin M → P × Bool, IntervalIntegrable (fun t : ℝ =>
      w f * Complex.exp ((((∑ p : P, (mult f p : ℝ) * Real.log (p.1 : ℝ)) * t : ℝ) : ℂ) * Complex.I)) volume T (2 * T) :=
    fun f => (by fun_prop : Continuous fun t : ℝ => _).intervalIntegrable _ _
  have hint_θ : ∀ f : Fin M → P × Bool, Integrable (fun θ : P → ℝ =>
      w f * ∏ p : P, Complex.exp (Complex.I * ((mult f p : ℂ) * (θ p : ℂ)))) (steinhausMeasure P) := fun f => by
    refine Integrable.of_bound (by fun_prop : Continuous fun θ : P → ℝ => _).aestronglyMeasurable ‖w f‖
      (Filter.Eventually.of_forall fun θ => ?_)
    rw [norm_mul, Complex.norm_prod]
    have h1 : ∀ p : P, ‖Complex.exp (Complex.I * ((mult f p : ℂ) * (θ p : ℂ)))‖ = 1 := fun p => by
      rw [show Complex.I * ((mult f p : ℂ) * (θ p : ℂ)) = (((mult f p : ℝ) * θ p : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [h1]
  rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T),
    MeasureTheory.integral_finsetSum _ fun f _ =>
      (by fun_prop : Continuous fun t : ℝ => _).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self]
  simp_rw [← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
  rw [Finset.mul_sum, MeasureTheory.integral_finsetSum _ fun f _ => hint_θ f, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm_bd : ∀ f : Fin M → P × Bool,
      ‖(1 / (T : ℂ)) * (∫ t in T..(2 * T),
          w f * Complex.exp ((((∑ p : P, (mult f p : ℝ) * Real.log (p.1 : ℝ)) * t : ℝ) : ℂ) * Complex.I)) -
        ∫ θ : P → ℝ, w f * ∏ p : P, Complex.exp (Complex.I * ((mult f p : ℂ) * (θ p : ℂ))) ∂(steinhausMeasure P)‖ ≤
      (2 * (B : ℝ) ^ M / T) * ‖w f‖ := fun f => by
    rw [intervalIntegral.integral_const_mul, integral_const_mul,
      show (1 / (T : ℂ)) * (w f * ∫ t in T..(2 * T), _) - w f * ∫ θ, _ ∂(steinhausMeasure P) =
        w f * ((1 / (T : ℂ)) * (∫ t in T..(2 * T), _) - ∫ θ, _ ∂(steinhausMeasure P)) by ring,
      norm_mul, mul_comm ‖w f‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hrand_eq : ∫ θ : P → ℝ, ∏ p : P, Complex.exp (Complex.I * ((mult f p : ℂ) * (θ p : ℂ))) ∂(steinhausMeasure P) =
        if ∀ p : P, mult f p = 0 then 1 else 0 := by
      have h := E_rand_prod_exp_int P (mult f); unfold E_rand at h
      refine (integral_congr_ae (Filter.Eventually.of_forall fun θ => Finset.prod_congr rfl fun p _ => ?_)).trans h
      congr 1; push_cast; ring
    by_cases hall : ∀ p : P, mult f p = 0
    · have hfreq0 : ∑ p : P, (mult f p : ℝ) * Real.log (p.1 : ℝ) = 0 :=
        Finset.sum_eq_zero fun p _ => by simp [hall p]
      have hrand1 : ∫ θ : P → ℝ, ∏ p : P, Complex.exp (Complex.I * ((mult f p : ℂ) * (θ p : ℂ))) ∂(steinhausMeasure P) = 1 := by
        rw [hrand_eq]; exact ite_eq_left_iff.mpr fun h => absurd hall h
      have hT1 : (1 / (T : ℂ)) * ∫ t in T..(2 * T), Complex.exp ((((0 : ℝ) * t : ℝ) : ℂ) * Complex.I) = 1 := by
        simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one]
        have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
        rw [show (2 * T - T : ℝ) = T by ring]; field_simp [hTc]
      rw [hfreq0, hT1, hrand1, sub_self, norm_zero]; positivity
    · have hrand0 : ∫ θ : P → ℝ, ∏ p : P, Complex.exp (Complex.I * ((mult f p : ℂ) * (θ p : ℂ))) ∂(steinhausMeasure P) = 0 := by
        rw [hrand_eq]; exact ite_eq_right_iff.mpr fun h => absurd h hall
      rw [hrand0, sub_zero]
      -- Prime-factorization separation: `|∑ mult f p * log p| ≥ 1 / B^M`
      set u_nat : ℕ := ∏ p : P, p.1 ^ (mult f p).toNat
      set v_nat : ℕ := ∏ p : P, p.1 ^ (-mult f p).toNat
      have hu1 : 1 ≤ u_nat := Finset.one_le_prod fun p _ => Nat.one_le_pow _ _ (hP p.1 p.2).pos
      have hv1 : 1 ≤ v_nat := Finset.one_le_prod fun p _ => Nat.one_le_pow _ _ (hP p.1 p.2).pos
      have hne_uv : u_nat ≠ v_nat := by
        intro heq; push Not at hall; obtain ⟨p₀, hp₀⟩ := hall
        have hfac : ∀ (e : P → ℕ) (q : P), (∏ p : P, p.1 ^ e p).factorization q.1 = e q := fun e q => by
          rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ (hP p.1 p.2).ne_zero)]
          have hsum_ev : ∀ (s : Finset P), (∑ p ∈ s, (p.1 ^ e p).factorization) q.1 = ∑ p ∈ s, (p.1 ^ e p).factorization q.1 := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
          rw [hsum_ev, Finset.sum_eq_single q]
          · rw [Nat.Prime.factorization_pow (hP q.1 q.2), Finsupp.single_eq_same]
          · intro p _ hpq; rw [Nat.Prime.factorization_pow (hP p.1 p.2), Finsupp.single_eq_of_ne (fun h => hpq (Subtype.ext h.symm))]
          · simp
        have h1 := congrArg (fun n => n.factorization p₀.1) heq
        rw [hfac _ p₀, hfac _ p₀] at h1; omega
      have hlog_eq : ∑ p : P, (mult f p : ℝ) * Real.log (p.1 : ℝ) = Real.log (u_nat : ℝ) - Real.log (v_nat : ℝ) := by
        have hlogp : ∀ e : P → ℕ, Real.log ((∏ p : P, p.1 ^ e p : ℕ) : ℝ) = ∑ p : P, (e p : ℝ) * Real.log (p.1 : ℝ) := fun e => by
          rw [Nat.cast_prod, Real.log_prod (fun p _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ (hP p.1 p.2).ne_zero))]
          exact Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
        rw [hlogp, hlogp, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hsub : ((mult f p).toNat : ℝ) - ((-mult f p).toNat : ℝ) = (mult f p : ℝ) := by
          have : ((mult f p).toNat : ℤ) - ((-mult f p).toNat : ℤ) = mult f p := by omega
          exact_mod_cast this
        rw [← sub_mul, hsub]
      have hmax_le : (max u_nat v_nat : ℝ) ≤ (B : ℝ) ^ M := by
        have hsum_le : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∑ p : P, (σ * mult f p).toNat ≤ M := fun σ hσ => by
          have h1 : ∀ p : P, (σ * mult f p).toNat ≤ (Finset.univ.filter (fun j : Fin M => (f j).1 = p)).card := fun p => by
            dsimp only [mult]; rw [Finset.mul_sum]
            have hle : (∑ j : Fin M, σ * if (f j).1 = p then sgn (f j).2 else 0) ≤
                ((Finset.univ.filter (fun j : Fin M => (f j).1 = p)).card : ℤ) := by
              calc ∑ j : Fin M, σ * (if (f j).1 = p then sgn (f j).2 else 0)
                  ≤ ∑ j : Fin M, (if (f j).1 = p then (1 : ℤ) else 0) :=
                    Finset.sum_le_sum fun j _ => by rcases hσ with rfl | rfl <;> split_ifs <;> simp [sgn] <;> split_ifs <;> omega
                _ = ((Finset.univ.filter (fun j : Fin M => (f j).1 = p)).card : ℤ) := by simp [Finset.sum_boole]
            omega
          calc ∑ p : P, (σ * mult f p).toNat
              ≤ ∑ p : P, (Finset.univ.filter (fun j : Fin M => (f j).1 = p)).card := Finset.sum_le_sum fun p _ => h1 p
            _ = (Finset.univ : Finset (Fin M)).card := by
                rw [Finset.card_eq_sum_card_fiberwise (f := fun j : Fin M => (f j).1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            _ = M := by simp
        have hprod_le : ∀ e : P → ℕ, ∑ p : P, e p ≤ M → ∏ p : P, p.1 ^ e p ≤ B ^ M := fun e he =>
          (Finset.prod_le_prod fun p _ => Nat.pow_le_pow_left (hPB p.1 p.2) _).trans
            (by rw [Finset.prod_pow_eq_pow_sum]; exact Nat.pow_le_pow_right hB he)
        have hu_le : u_nat ≤ B ^ M := hprod_le _ (by simpa using hsum_le 1 (Or.inl rfl))
        have hv_le : v_nat ≤ B ^ M := hprod_le _ (by simpa using hsum_le (-1) (Or.inr rfl))
        exact_mod_cast max_le hu_le hv_le
      have hω_lb : 1 / ((B : ℝ) ^ M) ≤ |∑ p : P, (mult f p : ℝ) * Real.log (p.1 : ℝ)| := by
        rw [hlog_eq]
        have hstep : ∀ {a b : ℕ}, 1 ≤ a → a < b → 1 / (b : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := fun {a b} ha hab => by
          have hap : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
          have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_trans ha hab)
          have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
          have hdiv : (a : ℝ) / (b : ℝ) = 1 - ((b : ℝ) - (a : ℝ)) / (b : ℝ) := by field_simp [hbp.ne']; ring
          have hexp : (a : ℝ) / (b : ℝ) ≤ Real.exp (-(((b : ℝ) - (a : ℝ)) / (b : ℝ))) := by
            rw [hdiv]; linarith [Real.add_one_le_exp (-(((b : ℝ) - (a : ℝ)) / (b : ℝ)))]
          have hlog := Real.log_le_log (div_pos hap hbp) hexp
          rw [Real.log_div hap.ne' hbp.ne', Real.log_exp] at hlog
          have h2 : 1 / (b : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / (b : ℝ) := div_le_div_of_nonneg_right (by linarith) hbp.le
          linarith
        have hsep : 1 / (max u_nat v_nat : ℝ) ≤ |Real.log (u_nat : ℝ) - Real.log (v_nat : ℝ)| := by
          rcases lt_or_gt_of_ne hne_uv with hlt | hgt
          · rw [max_eq_right (Nat.cast_le.mpr hlt.le), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hu1) (by exact_mod_cast hlt.le)))]
            exact hstep hu1 hlt
          · rw [max_eq_left (Nat.cast_le.mpr hgt.le), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hv1) (by exact_mod_cast hgt.le)))]
            exact hstep hv1 hgt
        exact (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < max (u_nat : ℝ) (v_nat : ℝ)) (by exact_mod_cast hmax_le)).trans hsep
      have hω_ne : (∑ p : P, (mult f p : ℝ) * Real.log (p.1 : ℝ)) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hω_lb; linarith [show (0 : ℝ) < 1 / ((B : ℝ) ^ M) by positivity]
      refine (norm_integral_exp_I_le hω_ne hT).trans ?_
      rw [div_le_div_iff₀ (mul_pos hT (abs_pos.mpr hω_ne)) hT]
      have h1 : 1 ≤ |∑ p : P, (mult f p : ℝ) * Real.log (p.1 : ℝ)| * (B : ℝ) ^ M :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ M)).mp hω_lb
      nlinarith
  calc ∑ f : Fin M → P × Bool, _
      ≤ ∑ f : Fin M → P × Bool, (2 * (B : ℝ) ^ M / T) * ‖w f‖ := Finset.sum_le_sum fun f _ => hterm_bd f
    _ = (2 * (B : ℝ) ^ M / T) * ∑ f : Fin M → P × Bool, ∏ j : Fin M, ‖c j (f j)‖ := by
        rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun f _ => by dsimp only [w]; rw [Complex.norm_prod]
    _ = (2 * (B : ℝ) ^ M / T) * ∏ j : Fin M, ∑ s : P × Bool, ‖c j s‖ := by rw [Fintype.prod_sum]
    _ = (2 * (B : ℝ) ^ M / T) * ∏ j : Fin M, ∑ p ∈ P, (‖α j p‖ + ‖β j p‖) := by
        congr 1; refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, ← Finset.sum_attach (f := fun p => ‖α j p‖ + ‖β j p‖)]
        exact Finset.sum_congr rfl fun p _ => by simp [c]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `SteinhausParitySobolev`: exercises `exp_two_le_four_realTruncExp_sq`
at `R = 2, x = 0`, `steinhaus_realTruncExp_sq_le` on `{2}`, and `steinhaus_cos_fn_mul_sin_poly_sq_le` on `F = 1`. -/
example :
    Real.exp (2 * (0 : ℝ)) ≤ 4 * (realTruncExp 2 0) ^ 2 ∧
    E_rand ({2} : Finset ℕ) (fun θ => (realTruncExp 2 (steinhausShellPoly {2} (fun _ => 1) θ)) ^ 2) ≤
      Real.exp (2 * shellVar {2} (fun _ => 1)) ∧
    E_rand ({2} : Finset ℕ) (fun θ => (1 : ℝ) * (∑ p : ({2} : Finset ℕ), (1 : ℝ) * Real.sin (θ p)) ^ 2) ≤
      (∑ _p ∈ ({2} : Finset ℕ), (1 : ℝ) ^ 2) * E_rand ({2} : Finset ℕ) (fun _ => (1 : ℝ)) :=
  ⟨exp_two_le_four_realTruncExp_sq le_rfl (by norm_num),
   steinhaus_realTruncExp_sq_le {2} (fun _ => 1) 2,
   steinhaus_cos_fn_mul_sin_poly_sq_le {2} (fun _ => 1) (integrable_const 1) (fun _ => zero_le_one) (fun _ _ => rfl)⟩

end BallotBessel.OmniSqrt2
