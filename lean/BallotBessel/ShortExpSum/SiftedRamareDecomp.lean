/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import HardGapBarrier1.ShellLowerBound.T3D_MR_Prop1Part6a

/-!
# Sifted Ramaré Decomposition (`SiftedRamareDecomp`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `RiemannHypothesis`) sifted Ramaré splitting
mean-square error `sifted_ramare_decomp_l2_bound` for `siftedMuChiPoly` and `siftedCofactorPoly`
with zero `D`-truncation.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real
open HardGapBarrier1.ShellLowerBound

namespace BallotBessel.ShortExpSum

/-- Sifted Dirichlet polynomial `∑_{X < n ≤ 2X, G n} μ(n) χ(n) / n^{1 + it}`. -/
noncomputable def siftedMuChiPoly {q : ℕ} (χ : DirichletCharacter ℂ q)
    (G : ℕ → Prop) (X t : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => G n),
    ((ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)

/-- Continuity of `t ↦ siftedMuChiPoly χ G X t`. -/
lemma continuous_siftedMuChiPoly {q : ℕ} (χ : DirichletCharacter ℂ q) (G : ℕ → Prop) (X : ℝ) :
    Continuous (fun t : ℝ => siftedMuChiPoly χ G X t) := by
  unfold siftedMuChiPoly
  have hterm : ∀ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => G n),
      Continuous (fun t : ℝ => ((ArithmeticFunction.moebius n : ℂ) * χ n / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)) := fun n hn => by
    have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
    exact continuous_const.mul
      (((Complex.continuous_ofReal.neg).mul continuous_const).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr hn_pos.ne')))
  generalize (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => G n) = S at hterm ⊢
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hterm a (Finset.mem_insert_self a s)).add (ih fun n hn => hterm n (Finset.mem_insert_of_mem hn))

/-- Sifted Ramaré cofactor polynomial (zero `D`-truncation!) for bucket `r` on `[P, Q]`:
`∑_{X/L_r < m ≤ 2X/L_r, G m} (μ(m) χ(m) / (1 + ω_{[P,Q]}(m))) / m^{1 + it}`. -/
noncomputable def siftedCofactorPoly {q : ℕ} (χ : DirichletCharacter ℂ q)
    (G : ℕ → Prop) (P Q : ℕ) (X : ℝ) (Δ r : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter (fun m => G m),
    ((ArithmeticFunction.moebius m : ℂ) * χ m /
      (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ)) * (m : ℂ) ^ (-(t : ℂ) * I)

private lemma norm_moebius_le_one_sr (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

/-- Coefficient of `n^{-it}` in `∑_{r < R} P_r(t) * Q_{G, r}(t)`. -/
private noncomputable def siftedRamareProdCoeff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (G : ℕ → Prop) (P Q Δ : ℕ) (X : ℝ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (bucketCount P Q Δ),
    ∑ p ∈ primeBucket P Q Δ r,
      if p ∣ n ∧ n / p ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter (fun m => G m) then
        ((ArithmeticFunction.moebius p : ℂ) * χ p) *
          ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
            (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))
      else 0

/-- Error coefficient of `n^{-it}` in `siftedMuChiPoly χ (G ∧ 1 ≤ ω) X t - ∑_r P_r Q_{G, r}`. -/
private noncomputable def siftedRamareErrCoeff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (G : ℕ → Prop) (P Q Δ : ℕ) (X : ℝ) (n : ℕ) : ℂ :=
  ((if n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun k => G k ∧ 1 ≤ omegaIcc P Q k) then
      (ArithmeticFunction.moebius n : ℂ) * χ n else 0) -
    siftedRamareProdCoeff χ G P Q Δ X n) / (n : ℂ)

private lemma sifted_ramare_diff_eq {q : ℕ} (χ : DirichletCharacter ℂ q)
    (G : ℕ → Prop) {P Q Δ : ℕ} {X : ℝ} (hP : 2 ≤ P) (hΔ : 1 ≤ Δ) (hX : 16 ≤ X) (t : ℝ) :
    siftedMuChiPoly χ (fun k => G k ∧ 1 ≤ omegaIcc P Q k) X t -
        ∑ r ∈ Finset.range (bucketCount P Q Δ),
          primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t =
      ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊6 * X⌋₊,
        siftedRamareErrCoeff χ G P Q Δ X n * (n : ℂ) ^ (-(t : ℂ) * I) := by
  have hX_pos : 0 < X := by linarith
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  set N₁ : ℕ := ⌊X⌋₊ + 1
  set N₂ : ℕ := ⌊6 * X⌋₊
  have hIoc_sub : (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun k => G k ∧ 1 ≤ omegaIcc P Q k) ⊆ Finset.Icc N₁ N₂ := by
    intro n hn
    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨by omega, hI.2.trans (Nat.floor_mono (by linarith))⟩
  have hLHS1 : siftedMuChiPoly χ (fun k => G k ∧ 1 ≤ omegaIcc P Q k) X t =
      ∑ n ∈ Finset.Icc N₁ N₂,
        ((if n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun k => G k ∧ 1 ≤ omegaIcc P Q k) then
          (ArithmeticFunction.moebius n : ℂ) * χ n else 0) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) := by
    unfold siftedMuChiPoly
    rw [← Finset.sum_subset hIoc_sub]
    · exact Finset.sum_congr (by ext n; simp) fun n hn => by simp [hn]
    · intro n _ hnot; simp [hnot]
  have hLHS2 : ∑ r ∈ Finset.range (bucketCount P Q Δ),
        primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t =
      ∑ n ∈ Finset.Icc N₁ N₂,
        (siftedRamareProdCoeff χ G P Q Δ X n / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) := by
    have hper_r : ∀ r ∈ Finset.range (bucketCount P Q Δ),
        primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t =
        ∑ n ∈ Finset.Icc N₁ N₂,
          ((∑ p ∈ primeBucket P Q Δ r,
            if p ∣ n ∧ n / p ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter (fun m => G m) then
              ((ArithmeticFunction.moebius p : ℂ) * χ p) *
                ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
                  (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))
            else 0) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) := fun r _ => by
      set L := bucketLeft P Δ r
      have hL_pos : 0 < L := by unfold L bucketLeft; positivity
      set Mset := (Finset.Ioc ⌊X / L⌋₊ ⌊2 * X / L⌋₊).filter (fun m => G m)
      have hpm_mem : ∀ p ∈ primeBucket P Q Δ r, ∀ m ∈ Mset, p * m ∈ Finset.Icc N₁ N₂ := fun p hp m hm => by
        have hpI := (Finset.mem_filter.mp hp).2.2
        have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
        have hm_gt : X / L < (m : ℝ) := by
          have : (⌊X / L⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmI.1
          linarith [Nat.lt_floor_add_one (X / L)]
        have hm_le : (m : ℝ) ≤ 2 * X / L :=
          (Nat.cast_le.mpr hmI.2).trans (Nat.floor_le (by positivity))
        have hstep : bucketLeft P Δ (r + 1) = Real.exp (1 / (Δ : ℝ)) * L := by
          unfold L bucketLeft; push_cast; rw [add_div, Real.exp_add]; ring
        have hp_lt : (p : ℝ) < Real.exp 1 * L := by
          have he : Real.exp (1 / (Δ : ℝ)) ≤ Real.exp 1 :=
            Real.exp_le_exp.mpr (div_le_one_of_le₀ (by exact_mod_cast hΔ) hΔ_pos.le)
          rw [hstep] at hpI
          exact lt_of_lt_of_le hpI.2 (mul_le_mul_of_nonneg_right he hL_pos.le)
        have hgt : X < ((p * m : ℕ) : ℝ) := by
          rw [Nat.cast_mul]
          calc X = L * (X / L) := by field_simp [hL_pos.ne']
            _ < (p : ℝ) * (m : ℝ) := mul_lt_mul' hpI.1 hm_gt (by positivity) (lt_of_lt_of_le hL_pos hpI.1)
        have hle : ((p * m : ℕ) : ℝ) ≤ 6 * X := by
          rw [Nat.cast_mul]
          calc (p : ℝ) * (m : ℝ) ≤ (Real.exp 1 * L) * (2 * X / L) :=
                mul_le_mul hp_lt.le hm_le (Nat.cast_nonneg m) (by positivity)
            _ = 2 * Real.exp 1 * X := by field_simp [hL_pos.ne']
            _ ≤ 6 * X := by nlinarith [Real.exp_one_lt_d9]
        refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor hle⟩
        have : ⌊X⌋₊ < p * m := (Nat.floor_lt hX_pos.le).mpr hgt
        dsimp only [N₁]; omega
      unfold primeBucketPoly siftedCofactorPoly
      rw [Finset.sum_mul]
      calc ∑ p ∈ primeBucket P Q Δ r,
            (((ArithmeticFunction.moebius p : ℂ) * χ p / (p : ℂ)) * (p : ℂ) ^ (-(t : ℂ) * I)) *
              ∑ m ∈ Mset, ((ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ) / (m : ℂ)) *
                (m : ℂ) ^ (-(t : ℂ) * I)
          = ∑ p ∈ primeBucket P Q Δ r, ∑ m ∈ Mset,
              ((((ArithmeticFunction.moebius p : ℂ) * χ p) *
                ((ArithmeticFunction.moebius m : ℂ) * χ m / (((1 + omegaIcc P Q m : ℕ) : ℝ) : ℂ))) /
                  ((p * m : ℕ) : ℂ)) * ((p * m : ℕ) : ℂ) ^ (-(t : ℂ) * I) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.1.ne_zero
            have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega)
            have hcpow : ((p * m : ℕ) : ℂ) ^ (-(t : ℂ) * I) = (p : ℂ) ^ (-(t : ℂ) * I) * (m : ℂ) ^ (-(t : ℂ) * I) := by
              rw [Nat.cast_mul, ← Complex.ofReal_natCast p, ← Complex.ofReal_natCast m,
                Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg m),
                Complex.ofReal_natCast, Complex.ofReal_natCast]
            rw [hcpow, Nat.cast_mul]; field_simp [hp0, hm0]
        _ = ∑ p ∈ primeBucket P Q Δ r, ∑ n ∈ Finset.Icc N₁ N₂,
              (if p ∣ n ∧ n / p ∈ Mset then
                ((((ArithmeticFunction.moebius p : ℂ) * χ p) *
                  ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) / (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))) /
                    (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)
               else 0) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
            rw [← Finset.sum_filter]
            refine Finset.sum_nbij (fun m => p * m) ?_ ?_ ?_ ?_
            · intro m hm
              exact Finset.mem_filter.mpr ⟨hpm_mem p hp m hm, dvd_mul_right p m, by rwa [Nat.mul_div_right m hp_pos]⟩
            · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hp_pos h
            · intro n hn
              obtain ⟨_, hdvd, hdiv⟩ := Finset.mem_filter.mp hn
              exact ⟨n / p, hdiv, Nat.mul_div_cancel' hdvd⟩
            · intro m _; simp [Nat.mul_div_right m hp_pos]
        _ = ∑ n ∈ Finset.Icc N₁ N₂,
              ((∑ p ∈ primeBucket P Q Δ r,
                if p ∣ n ∧ n / p ∈ Mset then
                  ((ArithmeticFunction.moebius p : ℂ) * χ p) *
                    ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) / (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))
                else 0) / (n : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl hper_r, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold siftedRamareProdCoeff
    rw [Finset.sum_div, Finset.sum_mul]
  rw [hLHS1, hLHS2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold siftedRamareErrCoeff; ring

private lemma sifted_ramare_err_pointwise {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (G : ℕ → Prop) {P Q Δ : ℕ} {X : ℝ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hΔ : 1 ≤ Δ) (hX : 16 ≤ X)
    (hG_inv : ∀ p m : ℕ, p.Prime → P ≤ p → p ≤ Q → (G (p * m) ↔ G m))
    {n : ℕ} (hn : n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊6 * X⌋₊) :
    ‖siftedRamareErrCoeff χ G P Q Δ X n‖ ≤
      ((if n ∈ ramareBdry Δ X then (2 : ℝ) else 0) +
        2 * (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ)) / (n : ℝ) := by
  have hX_pos : 0 < X := by linarith
  have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set R := bucketCount P Q Δ
  set S := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun k => G k ∧ 1 ≤ omegaIcc P Q k)
  have hpart := primeBucket_partition hP hPQ hΔ
  unfold siftedRamareErrCoeff
  rw [norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ hn_real.le
  let actPred : ℕ → Prop := fun p =>
    p ∣ n ∧ ∃ r ∈ Finset.range R, p ∈ primeBucket P Q Δ r ∧
      n / p ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter (fun m => G m)
  let termP : ℕ → ℂ := fun p =>
    if actPred p then ((ArithmeticFunction.moebius p : ℂ) * χ p) *
      ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) /
        (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ))
    else 0
  have hcoeff_single : siftedRamareProdCoeff χ G P Q Δ X n =
      ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, termP p := by
    unfold siftedRamareProdCoeff
    rw [← hpart.1, Finset.sum_biUnion hpart.2]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun p hp => ?_
    have huniq : ∀ r' ∈ Finset.range R, p ∈ primeBucket P Q Δ r' → r' = r := fun r' hr' hp' => by
      by_contra hne; exact Finset.disjoint_left.mp (hpart.2 hr' hr hne) hp' hp
    have hiff : (p ∣ n ∧ n / p ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter (fun m => G m)) ↔ actPred p :=
      ⟨fun h => ⟨h.1, r, hr, hp, h.2⟩, fun ⟨hd, r', hr', hp', hm⟩ => by rw [huniq r' hr' hp'] at hm; exact ⟨hd, hm⟩⟩
    dsimp only [termP]
    by_cases hcond : p ∣ n ∧ n / p ∈ (Finset.Ioc ⌊X / bucketLeft P Δ r⌋₊ ⌊2 * X / bucketLeft P Δ r⌋₊).filter (fun m => G m)
    · have hact : actPred p := hiff.mp hcond; simp only [hcond, and_self, hact, ↓reduceIte]
    · have hnact : ¬ actPred p := mt hiff.mpr hcond; simp only [hcond, hnact, ↓reduceIte]
  let goodP : Finset ℕ := ((Finset.Icc P Q).filter Nat.Prime).filter (fun p => p ∣ n ∧ ¬ p ^ 2 ∣ n)
  let sqP : Finset ℕ := (Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)
  have hsplit_P : ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, termP p =
      (∑ p ∈ goodP, termP p) + ∑ p ∈ sqP, termP p := by
    have hdisj : Disjoint goodP sqP := Finset.disjoint_left.mpr fun p h1 h2 =>
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hsub : goodP ∪ sqP ⊆ (Finset.Icc P Q).filter Nat.Prime := by
      intro p hp; rcases Finset.mem_union.mp hp with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset hsub fun p hp hnot => ?_
    have hndvd : ¬ p ∣ n := fun hdvd => by
      by_cases hsq : p ^ 2 ∣ n
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hsq⟩))
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hdvd, hsq⟩))
    simp only [termP, actPred, hndvd, false_and, ↓reduceIte]
  have hsq_norm : ‖∑ p ∈ sqP, termP p‖ ≤ (sqP.card : ℝ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]))
    dsimp only [termP]; split_ifs
    · rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖(ArithmeticFunction.moebius p : ℂ)‖ * ‖χ p‖ ≤ 1 :=
        (mul_le_mul (norm_moebius_le_one_sr p) (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans (by norm_num)
      have h2 : ‖(ArithmeticFunction.moebius (n / p) : ℂ)‖ * ‖χ (n / p)‖ / ((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (((mul_le_mul (norm_moebius_le_one_sr (n / p)) (norm_dirichletChar_le_one χ (n / p))
          (norm_nonneg _) zero_le_one).trans (by norm_num : (1 : ℝ) * 1 ≤ 1)).trans (by exact_mod_cast (by omega : 1 ≤ 1 + omegaIcc P Q (n / p))))
      exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans (by norm_num)
    · simp
  have hω_card : goodP.card + sqP.card = omegaIcc P Q n := by
    have hdisj : Disjoint goodP sqP := Finset.disjoint_left.mpr fun p h1 h2 =>
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    unfold omegaIcc; congr 1; ext p
    simp only [goodP, sqP, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨⟨hI, hpr⟩, hd, _⟩ | ⟨hI, hpr, hsq⟩)
      · exact ⟨hI, hpr, hd⟩
      · exact ⟨hI, hpr, dvd_trans (dvd_pow_self p (by norm_num)) hsq⟩
    · rintro ⟨hI, hpr, hd⟩
      by_cases hsq : p ^ 2 ∣ n
      · exact Or.inr ⟨hI, hpr, hsq⟩
      · exact Or.inl ⟨⟨hI, hpr⟩, hd, hsq⟩
  have hgood_val : ∀ p ∈ goodP,
      ((ArithmeticFunction.moebius p : ℂ) * χ p) *
        ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) / (((1 + omegaIcc P Q (n / p) : ℕ) : ℝ) : ℂ)) =
      (ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ) := fun p hp => by
    have hm := Finset.mem_filter.mp hp
    have hpr : p.Prime := (Finset.mem_filter.mp hm.1).2
    have hpIcc : p ∈ Finset.Icc P Q := (Finset.mem_filter.mp hm.1).1
    have hcop : Nat.Coprime p (n / p) := hpr.coprime_iff_not_dvd.mpr fun hd =>
      hm.2.2 (by rw [sq, ← Nat.mul_div_cancel' hm.2.1]; exact mul_dvd_mul_left p hd)
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hm.2.1
    have hμ : (ArithmeticFunction.moebius p : ℂ) * (ArithmeticFunction.moebius (n / p) : ℂ) = (ArithmeticFunction.moebius n : ℂ) := by
      have := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      rw [hmul] at this; exact_mod_cast this.symm
    have hχ : χ p * χ (n / p) = χ n := by rw [← map_mul, ← Nat.cast_mul, hmul]
    have hω_step : 1 + omegaIcc P Q (n / p) = omegaIcc P Q n := by
      unfold omegaIcc
      have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hm.2.1) hpr.pos
      have hEq : (Finset.Icc P Q).filter (fun r => r.Prime ∧ r ∣ n) =
          insert p ((Finset.Icc P Q).filter (fun r => r.Prime ∧ r ∣ n / p)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hI, hr, hrd⟩
          rw [← hmul] at hrd
          rcases hr.dvd_mul.mp hrd with hrp | hrnp
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hpr).mp hrp)
          · exact Or.inr ⟨hI, hr, hrnp⟩
        · rintro (rfl | ⟨hI, hr, hrnp⟩)
          · exact ⟨hpIcc, hpr, hm.2.1⟩
          · exact ⟨hI, hr, by rw [← hmul]; exact dvd_mul_of_dvd_right hrnp p⟩
      have hnot : p ∉ (Finset.Icc P Q).filter (fun r => r.Prime ∧ r ∣ n / p) := fun h =>
        (hpr.coprime_iff_not_dvd.mp hcop) (Finset.mem_filter.mp h).2.2
      rw [hEq, Finset.card_insert_of_notMem hnot]; omega
    rw [hω_step]
    calc ((ArithmeticFunction.moebius p : ℂ) * χ p) *
          ((ArithmeticFunction.moebius (n / p) : ℂ) * χ (n / p) / ((omegaIcc P Q n : ℝ) : ℂ))
        = ((ArithmeticFunction.moebius p : ℂ) * (ArithmeticFunction.moebius (n / p) : ℂ)) *
            (χ p * χ (n / p)) / ((omegaIcc P Q n : ℝ) : ℂ) := by ring
      _ = (ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ) := by rw [hμ, hχ]
  have hgood_sum : ∑ p ∈ goodP, termP p =
      (((goodP.filter actPred).card : ℝ) : ℂ) * ((ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ)) := by
    dsimp only [termP]
    rw [← Finset.sum_filter,
      Finset.sum_congr rfl fun p hp => hgood_val p (Finset.mem_filter.mp hp).1,
      Finset.sum_const, nsmul_eq_mul]; push_cast; rfl
  have hμχ_le1 : ‖(ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_mul (norm_moebius_le_one_sr n) (norm_dirichletChar_le_one χ n) (norm_nonneg _) zero_le_one).trans (by norm_num)
  rw [hcoeff_single, hsplit_P, hgood_sum]
  have hrearr : (if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) -
      ((((goodP.filter actPred).card : ℝ) : ℂ) * ((ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ)) +
        ∑ p ∈ sqP, termP p) =
      ((if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) -
        (((goodP.filter actPred).card : ℝ) : ℂ) * ((ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ))) -
      ∑ p ∈ sqP, termP p := by ring
  rw [hrearr]
  refine (norm_sub_le _ _).trans ?_
  by_cases hbdry : n ∈ ramareBdry Δ X
  · simp only [hbdry, ↓reduceIte]
    have hmain_le2 : ‖(if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) -
        (((goodP.filter actPred).card : ℝ) : ℂ) * ((ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0‖ ≤ 1 := by
        split_ifs
        · exact hμχ_le1
        · simp
      have h2 : ‖(((goodP.filter actPred).card : ℝ) : ℂ) * ((ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ))‖ ≤ 1 := by
        by_cases hω0 : omegaIcc P Q n = 0
        · simp [hω0]
        · rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
          have hc_le : ((goodP.filter actPred).card : ℝ) ≤ (omegaIcc P Q n : ℝ) := by
            have : (goodP.filter actPred).card ≤ goodP.card := Finset.card_filter_le _ _
            exact_mod_cast (by omega : (goodP.filter actPred).card ≤ omegaIcc P Q n)
          have hω_pos : (0 : ℝ) < (omegaIcc P Q n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hω0)
          calc ((goodP.filter actPred).card : ℝ) * (‖(ArithmeticFunction.moebius n : ℂ) * χ n‖ / (omegaIcc P Q n : ℝ))
              ≤ (omegaIcc P Q n : ℝ) * (1 / (omegaIcc P Q n : ℝ)) :=
                mul_le_mul hc_le (div_le_div_of_nonneg_right hμχ_le1 hω_pos.le) (by positivity) hω_pos.le
            _ = 1 := by field_simp [hω_pos.ne']
      linarith
    linarith [hsq_norm, Nat.cast_nonneg (α := ℝ) sqP.card]
  · simp only [hbdry, ↓reduceIte, zero_add]
    have hnot_b1 : ¬ (⌊X⌋₊ < n ∧ n ≤ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊) := fun h =>
      hbdry (Finset.mem_union_left _ (Finset.mem_Ioc.mpr h))
    have hnot_b2 : ¬ (⌊2 * X⌋₊ < n ∧ n ≤ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊) := fun h =>
      hbdry (Finset.mem_union_right _ (Finset.mem_Ioc.mpr h))
    have hn_gt_X : ⌊X⌋₊ < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hmain_le_sq : ‖(if n ∈ S then (ArithmeticFunction.moebius n : ℂ) * χ n else 0) -
        (((goodP.filter actPred).card : ℝ) : ℂ) * ((ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ))‖ ≤
        (sqP.card : ℝ) := by
      by_cases hnS : n ∈ S
      · simp only [hnS, ↓reduceIte]
        have hnI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hnS).1
        have hGn : G n := (Finset.mem_filter.mp hnS).2.1
        have hω_ge1 : 1 ≤ omegaIcc P Q n := (Finset.mem_filter.mp hnS).2.2
        have hall_act : goodP.filter actPred = goodP := by
          refine Finset.filter_true_of_mem fun p hp => ?_
          have hm := Finset.mem_filter.mp hp
          have hpP := (Finset.mem_filter.mp hm.1).1
          have hpr := (Finset.mem_filter.mp hm.1).2
          have hp_mem : p ∈ (Finset.Icc P Q).filter Nat.Prime := hm.1
          rw [← hpart.1] at hp_mem
          obtain ⟨r, hr, hpr_b⟩ := Finset.mem_biUnion.mp hp_mem
          refine ⟨hm.2.1, r, hr, hpr_b, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩⟩
          · -- `⌊X / L_r⌋₊ < n / p` since `n ∉ b1` gives `exp(1/Δ) * X < n`
            have hL_pos : 0 < bucketLeft P Δ r := by unfold bucketLeft; positivity
            have hstep : bucketLeft P Δ (r + 1) = Real.exp (1 / (Δ : ℝ)) * bucketLeft P Δ r := by
              unfold bucketLeft; push_cast; rw [add_div, Real.exp_add]; ring
            have hp_lt : (p : ℝ) < Real.exp (1 / (Δ : ℝ)) * bucketLeft P Δ r := hstep ▸ (Finset.mem_filter.mp hpr_b).2.2.2
            have hn_gt_eX : Real.exp (1 / (Δ : ℝ)) * X < (n : ℝ) := by
              have hle : ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊ < n := by omega
              have h1 : (⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hle
              linarith [Nat.lt_floor_add_one (Real.exp (1 / (Δ : ℝ)) * X)]
            have hdiv_gt : X / bucketLeft P Δ r < ((n / p : ℕ) : ℝ) := by
              have hmul : ((p : ℝ) * ((n / p : ℕ) : ℝ)) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hm.2.1
              have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
              rw [div_lt_iff₀ hL_pos]
              have h1 : X * (p : ℝ) < (n : ℝ) * bucketLeft P Δ r := by
                have h2 : X * (p : ℝ) < X * (Real.exp (1 / (Δ : ℝ)) * bucketLeft P Δ r) :=
                  mul_lt_mul_of_pos_left hp_lt hX_pos
                have h3 : Real.exp (1 / (Δ : ℝ)) * X * bucketLeft P Δ r < (n : ℝ) * bucketLeft P Δ r :=
                  mul_lt_mul_of_pos_right hn_gt_eX hL_pos
                linarith
              nlinarith
            exact (Nat.floor_lt (by positivity)).mpr hdiv_gt
          · -- `n / p ≤ ⌊2 * X / L_r⌋₊` since `n ≤ 2 * X` and `L_r ≤ p`
            have hL_pos : 0 < bucketLeft P Δ r := by unfold bucketLeft; positivity
            have hp_ge : bucketLeft P Δ r ≤ (p : ℝ) := (Finset.mem_filter.mp hpr_b).2.2.1
            have hn_le : (n : ℝ) ≤ 2 * X := (Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (by positivity))
            have hdiv_le : ((n / p : ℕ) : ℝ) ≤ 2 * X / bucketLeft P Δ r := by
              have hmul : ((p : ℝ) * ((n / p : ℕ) : ℝ)) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hm.2.1
              rw [le_div_iff₀ hL_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) (n / p)]
            exact Nat.le_floor hdiv_le
          · have hpI := Finset.mem_Icc.mp hpP
            exact (hG_inv p (n / p) hpr hpI.1 hpI.2).mp (by rwa [Nat.mul_div_cancel' hm.2.1])
        rw [hall_act]
        have hω_pos : (0 : ℝ) < (omegaIcc P Q n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiff : (ArithmeticFunction.moebius n : ℂ) * χ n -
            ((goodP.card : ℝ) : ℂ) * ((ArithmeticFunction.moebius n : ℂ) * χ n / ((omegaIcc P Q n : ℝ) : ℂ)) =
            (((sqP.card : ℝ) / (omegaIcc P Q n : ℝ) : ℝ) : ℂ) * ((ArithmeticFunction.moebius n : ℂ) * χ n) := by
          have hsum_c : (goodP.card : ℂ) + (sqP.card : ℂ) = (omegaIcc P Q n : ℂ) := by exact_mod_cast hω_card
          have hω_ne : (omegaIcc P Q n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hω_ne]; linear_combination -hsum_c * ((ArithmeticFunction.moebius n : ℂ) * χ n)
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hω1 : (1 : ℝ) ≤ (omegaIcc P Q n : ℝ) := by exact_mod_cast hω_ge1
        calc (sqP.card : ℝ) / (omegaIcc P Q n : ℝ) * ‖(ArithmeticFunction.moebius n : ℂ) * χ n‖
            ≤ (sqP.card : ℝ) / 1 * 1 :=
              mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hω1) hμχ_le1 (norm_nonneg _) (by positivity)
          _ = (sqP.card : ℝ) := by ring
      · simp only [hnS, ↓reduceIte, zero_sub, norm_neg]
        have hnone_act : goodP.filter actPred = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp hact
          have hm := Finset.mem_filter.mp hp
          have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm.1).1
          have hpr := (Finset.mem_filter.mp hm.1).2
          obtain ⟨hdvd, r, _, hpr_b, hdiv_mem⟩ := hact
          have hGnp : G (n / p) := (Finset.mem_filter.mp hdiv_mem).2
          have hGn : G n := by
            rw [← Nat.mul_div_cancel' hdvd]; exact (hG_inv p (n / p) hpr hpI.1 hpI.2).mpr hGnp
          have hω_ge1 : 1 ≤ omegaIcc P Q n := Finset.card_pos.mpr
            ⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm.1).1, hpr, hdvd⟩⟩
          have hn_le2X : n ≤ ⌊2 * X⌋₊ := by
            by_contra hgt
            push Not at hgt
            have hgt2 : ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊ < n := by omega
            have hn_gt_2eX : 2 * Real.exp (1 / (Δ : ℝ)) * X < (n : ℝ) := by
              have : (⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt2
              linarith [Nat.lt_floor_add_one (2 * Real.exp (1 / (Δ : ℝ)) * X)]
            have hL_pos : 0 < bucketLeft P Δ r := by unfold bucketLeft; positivity
            have hstep : bucketLeft P Δ (r + 1) = Real.exp (1 / (Δ : ℝ)) * bucketLeft P Δ r := by
              unfold bucketLeft; push_cast; rw [add_div, Real.exp_add]; ring
            have hp_lt : (p : ℝ) < Real.exp (1 / (Δ : ℝ)) * bucketLeft P Δ r := hstep ▸ (Finset.mem_filter.mp hpr_b).2.2.2
            have hm_le : ((n / p : ℕ) : ℝ) ≤ 2 * X / bucketLeft P Δ r :=
              (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hdiv_mem).1).2).trans (Nat.floor_le (by positivity))
            have hmul : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
            have hcontra : (n : ℝ) ≤ 2 * Real.exp (1 / (Δ : ℝ)) * X := by
              calc (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := hmul.symm
                _ ≤ (Real.exp (1 / (Δ : ℝ)) * bucketLeft P Δ r) * (2 * X / bucketLeft P Δ r) :=
                      mul_le_mul hp_lt.le hm_le (Nat.cast_nonneg _) (by positivity)
                _ = 2 * Real.exp (1 / (Δ : ℝ)) * X := by field_simp [hL_pos.ne']
            linarith
          exact hnS (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn_gt_X, hn_le2X⟩, hGn, hω_ge1⟩)
        rw [hnone_act]; simp
    linarith [hsq_norm]

/-- **Sifted Ramaré Decomposition `L²` Error (`sifted_ramare_decomp_l2_bound`):**
Zero `D`-truncation! For any `G : ℕ → Prop` invariant under primes `p ∈ [P, Q]`,
`∑_{t ∈ 𝒯} ‖siftedMuChiPoly χ (G ∧ 1 ≤ ω) X t - ∑_{r < R} P_r(t) Q_{G, r}(t)‖²`
`≤ C_ram * ((T + 1) / X + 6) * (1 / Δ + 1 / P)`. -/
theorem sifted_ramare_decomp_l2_bound :
    ∃ C_ram : ℝ, 0 < C_ram ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (G : ℕ → Prop)
        {P Q Δ : ℕ} {X T : ℝ},
        2 ≤ P → P ≤ Q → 1 ≤ Δ → 16 ≤ X → (Q : ℝ) ≤ X / 4 → 0 ≤ T →
        (∀ p m : ℕ, p.Prime → P ≤ p → p ≤ Q → (G (p * m) ↔ G m)) →
        ∀ (𝒯 : Finset ℝ), (∀ t ∈ 𝒯, |t| ≤ T) →
          (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
          ∑ t ∈ 𝒯, ‖siftedMuChiPoly χ (fun k => G k ∧ 1 ≤ omegaIcc P Q k) X t -
              ∑ r ∈ Finset.range (bucketCount P Q Δ),
                primeBucketPoly χ P Q Δ r t * siftedCofactorPoly χ G P Q X Δ r t‖ ^ 2 ≤
            C_ram * ((T + 1) / X + 6) * (1 / (Δ : ℝ) + 1 / (P : ℝ)) := by
  obtain ⟨C_MV, hC_MV, hmv7⟩ := well_spaced_dirichlet_mean_value
  refine ⟨10000 * C_MV, by positivity, fun {q} _ χ G {P Q Δ} {X T} hP hPQ hΔ hX hQX hT hG_inv 𝒯 h𝒯_bd h𝒯_sep => ?_⟩
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_pos : 0 < X := by linarith
  set N₁ : ℕ := ⌊X⌋₊ + 1
  set N₂ : ℕ := ⌊6 * X⌋₊
  have hN1_ge1 : 1 ≤ N₁ := by omega
  have hN1_le_N2 : N₁ ≤ N₂ := by
    have h1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_pos.le
    have h2 : 6 * X < (⌊6 * X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (6 * X)
    have : (N₁ : ℝ) ≤ (N₂ : ℝ) := by dsimp only [N₁, N₂]; push_cast; linarith
    exact_mod_cast this
  simp_rw [sifted_ramare_diff_eq χ G hP hΔ hX]
  have hmv := hmv7 N₁ N₂ hN1_ge1 hN1_le_N2 (siftedRamareErrCoeff χ G P Q Δ X) T hT 𝒯 h𝒯_bd h𝒯_sep
  -- `ℓ²` bound on `siftedRamareErrCoeff`: same as `T3D_MR_Prop1Part2c` with factor 4 on `sqP`
  have hl2 : ∑ n ∈ Finset.Icc N₁ N₂, ‖siftedRamareErrCoeff χ G P Q Δ X n‖ ^ 2 ≤
      (400 / (Δ : ℝ) + 400 / (P : ℝ)) / X := by
    have hexp_sub : Real.exp (1 / (Δ : ℝ)) - 1 ≤ 3 / (Δ : ℝ) := by
      have h1 : (1 : ℝ) / (Δ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hΔ) hΔ_pos.le
      have h2 := Real.exp_bound (x := 1 / (Δ : ℝ)) (n := 1) (by rw [abs_of_pos (by positivity)]; exact h1) (by norm_num)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h2
      have habs := (abs_le.mp h2).2
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (Δ : ℝ))] at habs
      have hrem : (1 / (Δ : ℝ)) * (((1 : ℕ).succ : ℝ) / (1 * 1)) = 2 / (Δ : ℝ) := by norm_num; ring
      have h23 : 2 / (Δ : ℝ) ≤ 3 / (Δ : ℝ) := div_le_div_of_nonneg_right (by norm_num) hΔ_pos.le
      linarith [habs, hrem, h23]
    have hpt2 : ∀ n ∈ Finset.Icc N₁ N₂,
        ‖siftedRamareErrCoeff χ G P Q Δ X n‖ ^ 2 ≤
          (8 / X ^ 2) * (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) +
            (8 / X ^ 2) * (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2 := fun n hn => by
      have hn_gt : X < (n : ℝ) := by
        have : (⌊X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        linarith [Nat.lt_floor_add_one X]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (sifted_ramare_err_pointwise χ G hP hPQ hΔ hX hG_inv hn) 2
      rw [div_pow] at h1
      set c_n : ℝ := (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ)
      have hnum : ((if n ∈ ramareBdry Δ X then (2 : ℝ) else 0) + 2 * c_n) ^ 2 ≤
          8 * (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) + 8 * c_n ^ 2 := by
        split_ifs
        · nlinarith [sq_nonneg (c_n - 1)]
        · nlinarith [sq_nonneg c_n]
      have h2 := div_le_div₀ (by positivity) hnum (sq_pos_of_pos hX_pos) (pow_le_pow_left₀ hX_pos.le hn_gt.le 2)
      linarith [h1.trans h2, show (8 * (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) + 8 * c_n ^ 2) / X ^ 2 =
        (8 / X ^ 2) * (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) + (8 / X ^ 2) * c_n ^ 2 by ring]
    have hsum1 : ∑ n ∈ Finset.Icc N₁ N₂, (if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) ≤ 10 * X / (Δ : ℝ) + 2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_le : ((Finset.Icc N₁ N₂).filter (fun n => n ∈ ramareBdry Δ X)).card ≤ (ramareBdry Δ X).card :=
        Finset.card_le_card fun n hn => (Finset.mem_filter.mp hn).2
      have hbdry_card : ((ramareBdry Δ X).card : ℝ) ≤ 10 * X / (Δ : ℝ) + 2 := by
        unfold ramareBdry
        have hu := Finset.card_union_le (Finset.Ioc ⌊X⌋₊ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊)
          (Finset.Ioc ⌊2 * X⌋₊ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊)
        have hle1 : ⌊X⌋₊ ≤ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊ :=
          Nat.floor_mono (le_mul_of_one_le_left hX_pos.le (Real.one_le_exp (by positivity)))
        have hle2 : ⌊2 * X⌋₊ ≤ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊ :=
          Nat.floor_mono (by nlinarith [Real.one_le_exp (show 0 ≤ 1 / (Δ : ℝ) by positivity)])
        have hc1 : ((Finset.Ioc ⌊X⌋₊ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊).card : ℝ) ≤ 3 * X / (Δ : ℝ) + 1 := by
          rw [Nat.card_Ioc, Nat.cast_sub hle1]
          have ha := Nat.floor_le (show 0 ≤ Real.exp (1 / (Δ : ℝ)) * X by positivity)
          have hb := Nat.lt_floor_add_one X
          have hc : (Real.exp (1 / (Δ : ℝ)) - 1) * X ≤ (3 / (Δ : ℝ)) * X := mul_le_mul_of_nonneg_right hexp_sub hX_pos.le
          linarith [show (3 / (Δ : ℝ)) * X = 3 * X / (Δ : ℝ) by ring]
        have hc2 : ((Finset.Ioc ⌊2 * X⌋₊ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊).card : ℝ) ≤ 6 * X / (Δ : ℝ) + 1 := by
          rw [Nat.card_Ioc, Nat.cast_sub hle2]
          have ha := Nat.floor_le (show 0 ≤ 2 * Real.exp (1 / (Δ : ℝ)) * X by positivity)
          have hb := Nat.lt_floor_add_one (2 * X)
          have hc : 2 * (Real.exp (1 / (Δ : ℝ)) - 1) * X ≤ 2 * (3 / (Δ : ℝ)) * X := by nlinarith [hexp_sub, hX_pos]
          linarith [show 2 * (3 / (Δ : ℝ)) * X = 6 * X / (Δ : ℝ) by ring]
        have hu_r : ((Finset.Ioc ⌊X⌋₊ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊ ∪
              Finset.Ioc ⌊2 * X⌋₊ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊).card : ℝ) ≤
            ((Finset.Ioc ⌊X⌋₊ ⌊Real.exp (1 / (Δ : ℝ)) * X⌋₊).card : ℝ) +
              ((Finset.Ioc ⌊2 * X⌋₊ ⌊2 * Real.exp (1 / (Δ : ℝ)) * X⌋₊).card : ℝ) := by exact_mod_cast hu
        have hnn : 0 ≤ X / (Δ : ℝ) := by positivity
        linarith [show 3 * X / (Δ : ℝ) + 6 * X / (Δ : ℝ) = 9 * (X / (Δ : ℝ)) by ring,
          show 10 * X / (Δ : ℝ) = 10 * (X / (Δ : ℝ)) by ring]
      exact (Nat.cast_le.mpr hcard_le).trans hbdry_card
    have hsum2 : ∑ n ∈ Finset.Icc N₁ N₂,
          (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2 ≤ 40 * X / (P : ℝ) := by
      set P_set := (Finset.Icc P Q).filter Nat.Prime
      have hsq_exp : ∀ n ∈ Finset.Icc N₁ N₂,
          (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2 =
            ∑ p₁ ∈ P_set, ∑ p₂ ∈ P_set, if Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n then (1 : ℝ) else 0 := fun n _ => by
        have h1 : (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) =
            ∑ p ∈ P_set, if p ^ 2 ∣ n then (1 : ℝ) else 0 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext p; simp only [P_set, Finset.mem_filter]; tauto
        rw [h1, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => ?_
        by_cases h1d : p₁ ^ 2 ∣ n <;> by_cases h2d : p₂ ^ 2 ∣ n
        · simp [h1d, h2d, Nat.lcm_dvd h1d h2d]
        · have : ¬ Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n := fun h => h2d (dvd_trans (Nat.dvd_lcm_right _ _) h); simp [h1d, h2d, this]
        · have : ¬ Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n := fun h => h1d (dvd_trans (Nat.dvd_lcm_left _ _) h); simp [h1d, h2d, this]
        · have : ¬ Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n := fun h => h1d (dvd_trans (Nat.dvd_lcm_left _ _) h); simp [h1d, h2d, this]
      rw [Finset.sum_congr rfl hsq_exp, Finset.sum_comm,
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
      have hcount : ∀ p₁ ∈ P_set, ∀ p₂ ∈ P_set,
          ∑ n ∈ Finset.Icc N₁ N₂, (if Nat.lcm (p₁ ^ 2) (p₂ ^ 2) ∣ n then (1 : ℝ) else 0) ≤
            6 * X / ((Nat.lcm (p₁ ^ 2) (p₂ ^ 2) : ℕ) : ℝ) := fun p₁ hp₁ p₂ hp₂ => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        set L := Nat.lcm (p₁ ^ 2) (p₂ ^ 2)
        have hL_pos : 0 < L := Nat.lcm_pos (pow_pos (Finset.mem_filter.mp hp₁).2.pos 2)
          (pow_pos (Finset.mem_filter.mp hp₂).2.pos 2)
        have hcard : ((Finset.Icc N₁ N₂).filter (fun n => L ∣ n)).card ≤ N₂ / L := by
          have hinj : Set.InjOn (fun n : ℕ => n / L) ((Finset.Icc N₁ N₂).filter (fun n => L ∣ n)) := fun n₁ h1 n₂ h2 heq => by
            dsimp only at heq
            rw [← Nat.div_mul_cancel (Finset.mem_filter.mp h1).2, ← Nat.div_mul_cancel (Finset.mem_filter.mp h2).2, heq]
          have hsub : ((Finset.Icc N₁ N₂).filter (fun n => L ∣ n)).image (fun n : ℕ => n / L) ⊆ Finset.Icc 1 (N₂ / L) := fun k hk => by
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
            have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Finset.mem_filter.mp hn).2) hL_pos, Nat.div_le_div_right hI.2⟩
          calc _ = (((Finset.Icc N₁ N₂).filter (fun n => L ∣ n)).image (fun n : ℕ => n / L)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 (N₂ / L)).card := Finset.card_le_card hsub
            _ = N₂ / L := by simp
        have hle_r : ((N₂ / L : ℕ) : ℝ) ≤ 6 * X / (L : ℝ) := (le_div_iff₀ (by exact_mod_cast hL_pos)).mpr
          ((by exact_mod_cast Nat.div_mul_le_self N₂ L : ((N₂ / L : ℕ) : ℝ) * (L : ℝ) ≤ (N₂ : ℝ)).trans (Nat.floor_le (by linarith)))
        exact (Nat.cast_le.mpr hcard).trans hle_r
      have hsum_lcm : ∑ p₁ ∈ P_set, ∑ p₂ ∈ P_set, 6 * X / ((Nat.lcm (p₁ ^ 2) (p₂ ^ 2) : ℕ) : ℝ) ≤
          6 * X * (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2) + 6 * X * (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 := by
        have hpt : ∀ p₁ ∈ P_set, ∀ p₂ ∈ P_set,
            6 * X / ((Nat.lcm (p₁ ^ 2) (p₂ ^ 2) : ℕ) : ℝ) ≤
              (if p₁ = p₂ then 6 * X * (1 / (p₁ : ℝ) ^ 2) else 0) + 6 * X * ((1 / (p₁ : ℝ) ^ 2) * (1 / (p₂ : ℝ) ^ 2)) :=
          fun p₁ hp₁ p₂ hp₂ => by
            by_cases heq : p₁ = p₂
            · subst heq; simp only [Nat.lcm_self, Nat.cast_pow, ↓reduceIte]
              have : 6 * X / (p₁ : ℝ) ^ 2 = 6 * X * (1 / (p₁ : ℝ) ^ 2) := by ring
              linarith [show (0 : ℝ) ≤ 6 * X * ((1 / (p₁ : ℝ) ^ 2) * (1 / (p₁ : ℝ) ^ 2)) by positivity]
            · simp only [heq, ↓reduceIte, zero_add]
              have hcop : Nat.Coprime (p₁ ^ 2) (p₂ ^ 2) :=
                ((Nat.coprime_primes (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2).mpr heq).pow 2 2
              rw [hcop.lcm_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; linarith [show 6 * X / ((p₁ : ℝ) ^ 2 * (p₂ : ℝ) ^ 2) = 6 * X * ((1 / (p₁ : ℝ) ^ 2) * (1 / (p₂ : ℝ) ^ 2)) by ring]
        refine (Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => hpt p₁ hp₁ p₂ hp₂).trans ?_
        simp_rw [Finset.sum_add_distrib]
        have hdiag : ∑ p₁ ∈ P_set, ∑ p₂ ∈ P_set, (if p₁ = p₂ then 6 * X * (1 / (p₁ : ℝ) ^ 2) else 0) =
            6 * X * ∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ hp₁ => by simp [hp₁]
        have hoff : ∑ p₁ ∈ P_set, ∑ p₂ ∈ P_set, 6 * X * ((1 / (p₁ : ℝ) ^ 2) * (1 / (p₂ : ℝ) ^ 2)) =
            6 * X * (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ => by rw [Finset.mul_sum, Finset.mul_sum]
        rw [hdiag, hoff]
      have hinv := sum_primes_inv_sq_tail_le (Q := Q) hP
      have hinv_nn : 0 ≤ ∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      have hinv_sq : (∑ p ∈ P_set, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 ≤ 4 / (P : ℝ) := by
        have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
        have h2 : 4 / (P : ℝ) ^ 2 ≤ 4 / (P : ℝ) := div_le_div_of_nonneg_left (by norm_num) hP_pos (by nlinarith)
        calc _ ≤ (2 / (P : ℝ)) ^ 2 := pow_le_pow_left₀ hinv_nn hinv 2
          _ = 4 / (P : ℝ) ^ 2 := by ring
          _ ≤ 4 / (P : ℝ) := h2
      calc _ ≤ ∑ p₁ ∈ P_set, ∑ p₂ ∈ P_set, 6 * X / ((Nat.lcm (p₁ ^ 2) (p₂ ^ 2) : ℕ) : ℝ) :=
            Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => hcount p₁ hp₁ p₂ hp₂
        _ ≤ 6 * X * (2 / (P : ℝ)) + 6 * X * (4 / (P : ℝ)) :=
            hsum_lcm.trans (add_le_add (mul_le_mul_of_nonneg_left hinv (by positivity)) (mul_le_mul_of_nonneg_left hinv_sq (by positivity)))
        _ ≤ 40 * X / (P : ℝ) := by
            have : 0 ≤ X / (P : ℝ) := by positivity
            linarith [show 6 * X * (2 / (P : ℝ)) + 6 * X * (4 / (P : ℝ)) = 36 * (X / (P : ℝ)) by ring,
              show 40 * X / (P : ℝ) = 40 * (X / (P : ℝ)) by ring]
    have h2_le : 2 ≤ 2 * X / (P : ℝ) := by
      rw [le_div_iff₀ hP_pos]; have hPQ_r : (P : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hPQ
      linarith
    calc ∑ n ∈ Finset.Icc N₁ N₂, ‖siftedRamareErrCoeff χ G P Q Δ X n‖ ^ 2
        ≤ (8 / X ^ 2) * (∑ n ∈ Finset.Icc N₁ N₂, if n ∈ ramareBdry Δ X then (1 : ℝ) else 0) +
          (8 / X ^ 2) * (∑ n ∈ Finset.Icc N₁ N₂, (((Finset.Icc P Q).filter (fun p => p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ^ 2) := by
          refine (Finset.sum_le_sum hpt2).trans_eq ?_; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (8 / X ^ 2) * (10 * X / (Δ : ℝ) + 2) + (8 / X ^ 2) * (40 * X / (P : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum1 (by positivity)) (mul_le_mul_of_nonneg_left hsum2 (by positivity))
      _ ≤ (8 / X ^ 2) * (10 * X / (Δ : ℝ) + 2 * X / (P : ℝ)) + (8 / X ^ 2) * (40 * X / (P : ℝ)) := by gcongr
      _ = (80 / (Δ : ℝ) + 336 / (P : ℝ)) / X := by field_simp [hX_pos.ne', hΔ_pos.ne', hP_pos.ne']; ring
      _ ≤ (400 / (Δ : ℝ) + 400 / (P : ℝ)) / X := by gcongr <;> norm_num
  have hN1_gt : X < (N₁ : ℝ) := by dsimp only [N₁]; push_cast; linarith [Nat.lt_floor_add_one X]
  have hN2_le : (N₂ : ℝ) ≤ 6 * X := Nat.floor_le (by positivity)
  have hlog_bd : 2 + (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2 ≤ 10 := by
    have hge1 : (1 : ℝ) ≤ (N₂ : ℝ) / (N₁ : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hN1_le_N2)
    have hle6 : (N₂ : ℝ) / (N₁ : ℝ) ≤ 6 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hln : 0 ≤ Real.log ((N₂ : ℝ) / (N₁ : ℝ)) ∧ Real.log ((N₂ : ℝ) / (N₁ : ℝ)) ≤ 2 := by
      refine ⟨Real.log_nonneg hge1, (Real.log_le_log (by positivity) hle6).trans ?_⟩
      have h6 : (6 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h6
    nlinarith
  have hfac : (T + 1 + (N₂ : ℝ)) * ((400 / (Δ : ℝ) + 400 / (P : ℝ)) / X) ≤
      400 * ((T + 1) / X + 6) * (1 / (Δ : ℝ) + 1 / (P : ℝ)) := by
    have h1 : (T + 1 + (N₂ : ℝ)) / X ≤ (T + 1) / X + 6 := by
      have : (N₂ : ℝ) / X ≤ 6 := (div_le_iff₀ hX_pos).mpr hN2_le
      rw [add_div]; linarith
    have hrew : (T + 1 + (N₂ : ℝ)) * ((400 / (Δ : ℝ) + 400 / (P : ℝ)) / X) =
        400 * ((T + 1 + (N₂ : ℝ)) / X) * (1 / (Δ : ℝ) + 1 / (P : ℝ)) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
  calc ∑ t ∈ 𝒯, ‖∑ n ∈ Finset.Icc N₁ N₂, siftedRamareErrCoeff χ G P Q Δ X n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
      ≤ C_MV * (T + 1 + (N₂ : ℝ)) * (2 + (Real.log ((N₂ : ℝ) / (N₁ : ℝ))) ^ 2) *
          ∑ n ∈ Finset.Icc N₁ N₂, ‖siftedRamareErrCoeff χ G P Q Δ X n‖ ^ 2 := hmv
    _ ≤ C_MV * (T + 1 + (N₂ : ℝ)) * 10 * ((400 / (Δ : ℝ) + 400 / (P : ℝ)) / X) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog_bd (by positivity)) hl2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 10 * C_MV * ((T + 1 + (N₂ : ℝ)) * ((400 / (Δ : ℝ) + 400 / (P : ℝ)) / X)) := by ring
    _ ≤ 10 * C_MV * (400 * ((T + 1) / X + 6) * (1 / (Δ : ℝ) + 1 / (P : ℝ))) := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ ≤ 10000 * C_MV * ((T + 1) / X + 6) * (1 / (Δ : ℝ) + 1 / (P : ℝ)) := by
        have : 0 ≤ C_MV * ((T + 1) / X + 6) * (1 / (Δ : ℝ) + 1 / (P : ℝ)) := by positivity
        nlinarith


/-- Concrete non-vacuity witness for `SiftedRamareDecomp`. -/
example :
    Continuous (fun t : ℝ => siftedMuChiPoly (1 : DirichletCharacter ℂ 1) (fun _ => True) 16 t) :=
  continuous_siftedMuChiPoly 1 (fun _ => True) 16

end BallotBessel.ShortExpSum
