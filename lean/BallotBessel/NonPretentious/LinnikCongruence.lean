/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.VMVTDefs
import BallotBessel.NonPretentious.NewtonModP

set_option autoImplicit false

/-!
# Linnik's Elementary $p$-adic Congruence Lemma (`LinnikCongruence`)

Pure-Mathlib Hensel-lifting proof of Linnik's congruence bound (`linnik_congruence_card_le`):
1. `weighted_vandermonde_det_ne_zero`: for prime `p > k` and pairwise distinct `a : Fin k → ZMod p`,
   the Jacobian matrix `((j+1) * (a i)^j)` is invertible over `ZMod p`.
2. `hensel_lift_step_card_le`: each solution mod `p^m` lifts to at most `p^m` solutions
   mod `p^(m+1)` of the system `∑ i, (x i)^(j+1) ≡ v j [ZMOD p^(m+1)]` (`m ≤ j < k`).
3. `linnik_congruence_card_le`: for prime `p > k` and any `A : Finset ℤ` injecting into
   `ZMod (p^k)`, at most `k! * p^(k*(k-1)/2)` tuples `x ∈ A^k` pairwise distinct mod `p`
   satisfy `∑ i, (x i)^(j+1) ≡ v j [ZMOD p^(j+1)]` for all `j : Fin k`.
-/

namespace BallotBessel.NonPretentious

open Finset

/-- Finset sum preserves `Int.ModEq`. -/
lemma int_modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {n : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Weighted Vandermonde matrix `M_{j, i} = (j + 1) * (a i)^j` over `ZMod p`. -/
def weightedVandermonde {p k : ℕ} (a : Fin k → ZMod p) : Matrix (Fin k) (Fin k) (ZMod p) :=
  Matrix.of fun j i => ((j : ℕ) + 1 : ZMod p) * (a i) ^ (j : ℕ)

/-- For prime `p > k` and pairwise distinct `a : Fin k → ZMod p`, `det (weightedVandermonde a) ≠ 0`. -/
lemma weighted_vandermonde_det_ne_zero {p k : ℕ} [Fact (Nat.Prime p)] (hpk : k < p)
    {a : Fin k → ZMod p} (ha : Function.Injective a) :
    (weightedVandermonde a).det ≠ 0 := by
  have hfac : weightedVandermonde a =
      Matrix.diagonal (fun j : Fin k => ((j : ℕ) + 1 : ZMod p)) * (Matrix.vandermonde a).transpose := by
    ext j i
    simp [weightedVandermonde, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  refine mul_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    intro h0
    have hdvd : p ∣ ((j : ℕ) + 1) := (ZMod.natCast_eq_zero_iff ((j : ℕ) + 1) p).mp (by exact_mod_cast h0)
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    omega
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr ha

/-- Counting solutions of a suffix linear system `∀ j ≥ m, (M *ᵥ u) j = b j` when `det M ≠ 0`:
at most `p^m` vectors `u : Fin k → ZMod p` solve it. -/
lemma linear_suffix_solutions_card_le {p k m : ℕ} [Fact (Nat.Prime p)]
    (M : Matrix (Fin k) (Fin k) (ZMod p)) (hdet : M.det ≠ 0) (b : Fin k → ZMod p) (hmk : m ≤ k) :
    (Finset.univ.filter (fun u : Fin k → ZMod p =>
      ∀ j : Fin k, m ≤ (j : ℕ) → (M.mulVec u) j = b j)).card ≤ p ^ m := by
  set S := Finset.univ.filter (fun u : Fin k → ZMod p =>
    ∀ j : Fin k, m ≤ (j : ℕ) → (M.mulVec u) j = b j)
  have hinj : Function.Injective (fun u : Fin k → ZMod p => M.mulVec u) := by
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    intro u₁ u₂ h
    have h1 := congrArg (Matrix.mulVec M⁻¹) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using h1
  set proj : (Fin k → ZMod p) → (Fin m → ZMod p) :=
    fun u r => (M.mulVec u) ⟨r.1, lt_of_lt_of_le r.2 hmk⟩
  have hproj_inj : Set.InjOn proj S := by
    intro u₁ hu₁ u₂ hu₂ hpeq
    apply hinj
    funext j
    by_cases hjm : (j : ℕ) < m
    · exact congrFun hpeq ⟨j.1, hjm⟩
    · push Not at hjm
      exact ((Finset.mem_filter.mp hu₁).2 j hjm).trans ((Finset.mem_filter.mp hu₂).2 j hjm).symm
  calc S.card = (S.image proj).card := (Finset.card_image_of_injOn hproj_inj).symm
    _ ≤ (Finset.univ : Finset (Fin m → ZMod p)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = p ^ m := by simp [ZMod.card]

/-- Binomial congruence mod `p^(m+1)` for `m ≥ 1`:
`(a + p^m * u)^d ≡ a^d + d * a^(d-1) * p^m * u [ZMOD p^(m+1)]`. -/
lemma add_mul_pow_modEq_succ {p m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (a u : ℤ) :
    (a + (p : ℤ) ^ m * u) ^ d ≡
      a ^ d + (d : ℤ) * a ^ (d - 1) * ((p : ℤ) ^ m * u) [ZMOD (p : ℤ) ^ (m + 1)] := by
  rw [add_comm a ((p : ℤ) ^ m * u), add_pow]
  have hsplit : Finset.range (d + 1) = {0, 1} ∪ (Finset.range (d + 1)).filter (fun r => 2 ≤ r) := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter]; omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (d + 1)).filter (fun r => 2 ≤ r)) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hr1 hr2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h01 : ∑ r ∈ ({0, 1} : Finset ℕ), ((p : ℤ) ^ m * u) ^ r * a ^ (d - r) * (d.choose r : ℤ) =
      a ^ d + (d : ℤ) * a ^ (d - 1) * ((p : ℤ) ^ m * u) := by
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    ring
  rw [h01, Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, add_sub_cancel_left]
  rw [← Int.dvd_iff_emod_eq_zero]
  refine Finset.dvd_sum fun r hr => ?_
  have hr2 : 2 ≤ r := (Finset.mem_filter.mp hr).2
  have hpow_dvd : (p : ℤ) ^ (m + 1) ∣ ((p : ℤ) ^ m) ^ r := by
    rw [← pow_mul]
    exact pow_dvd_pow (p : ℤ) (by nlinarith)
  rw [mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow_dvd _) _) _

/-- **Hensel lift step (`m → m+1`):** for prime `p > k`, `1 ≤ m < k`, a fixed base tuple
`a : Fin k → ZMod (p^m)` with pairwise distinct projections mod `p`, at most `p^m` lifts
`x : Fin k → ZMod (p^(m+1))` solve `∑ i, (x i.val)^(j+1) ≡ v j [ZMOD p^(m+1)]` for `j ≥ m`. -/
lemma hensel_lift_step_card_le {p k m : ℕ} [Fact (Nat.Prime p)] (hpk : k < p)
    (hm1 : 1 ≤ m) (hmk : m < k) (a : Fin k → ZMod (p ^ m))
    (hdist : Function.Injective (fun i : Fin k => ((a i).val : ZMod p)))
    (v : Fin k → ℤ) :
    (Finset.univ.filter (fun x : Fin k → ZMod (p ^ (m + 1)) =>
      (∀ i : Fin k, ((x i).val : ZMod (p ^ m)) = a i) ∧
      (∀ j : Fin k, m ≤ (j : ℕ) →
        (∑ i : Fin k, ((x i).val : ℤ) ^ ((j : ℕ) + 1)) ≡ v j [ZMOD (p : ℤ) ^ (m + 1)]))).card ≤
      p ^ m := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have : NeZero (p ^ m) := ⟨(pow_pos hp_pos m).ne'⟩
  have : NeZero (p ^ (m + 1)) := ⟨(pow_pos hp_pos (m + 1)).ne'⟩
  set S := Finset.univ.filter (fun x : Fin k → ZMod (p ^ (m + 1)) =>
    (∀ i : Fin k, ((x i).val : ZMod (p ^ m)) = a i) ∧
    (∀ j : Fin k, m ≤ (j : ℕ) →
      (∑ i : Fin k, ((x i).val : ℤ) ^ ((j : ℕ) + 1)) ≡ v j [ZMOD (p : ℤ) ^ (m + 1)]))
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hx₀_mem := (Finset.mem_filter.mp hx₀).2
    set toU : (Fin k → ZMod (p ^ (m + 1))) → (Fin k → ZMod p) :=
      fun x i => ((((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m) : ℤ)
    have hdecomp : ∀ x ∈ S, ∀ i : Fin k,
        (((x i).val : ℤ) = ((a i).val : ℤ) + (p : ℤ) ^ m * ((((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m))) ∧
        0 ≤ (((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m) ∧
        (((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m) < (p : ℤ) := by
      intro x hx i
      have hred : ((x i).val : ZMod (p ^ m)) = a i := (Finset.mem_filter.mp hx).2.1 i
      have hcast0 : ((((x i).val : ℤ) - ((a i).val : ℤ) : ℤ) : ZMod (p ^ m)) = 0 := by
        push_cast; rw [hred, ZMod.natCast_zmod_val, sub_self]
      have hdvd : ((p ^ m : ℕ) : ℤ) ∣ (((x i).val : ℤ) - ((a i).val : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mp hcast0
      push_cast at hdvd
      have hmul := Int.mul_ediv_cancel' hdvd
      have hpm_pos : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp_pos) m
      have hax : ((a i).val : ℤ) < (p : ℤ) ^ m := by exact_mod_cast ZMod.val_lt (a i)
      have hxx : ((x i).val : ℤ) < (p : ℤ) ^ (m + 1) := by
        simpa [Nat.cast_pow] using (show ((x i).val : ℤ) < ((p ^ (m + 1) : ℕ) : ℤ) from
          by exact_mod_cast ZMod.val_lt (x i))
      have hdiv_ge : 0 ≤ (((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m) := by
        have h1 : -((p : ℤ) ^ m) < ((x i).val : ℤ) - ((a i).val : ℤ) := by
          linarith [Int.natCast_nonneg (x i).val]
        nlinarith
      have hdiv_lt : (((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m) < (p : ℤ) := by
        have hpow : (p : ℤ) ^ (m + 1) = (p : ℤ) ^ m * (p : ℤ) := pow_succ (p : ℤ) m
        nlinarith [Int.natCast_nonneg (a i).val]
      exact ⟨by linarith, hdiv_ge, hdiv_lt⟩
    have htoU_inj : Set.InjOn toU S := by
      intro x₁ hx₁ x₂ hx₂ heq
      funext i
      have h1 := hdecomp x₁ hx₁ i
      have h2 := hdecomp x₂ hx₂ i
      set q₁ : ℤ := (((x₁ i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m)
      set q₂ : ℤ := (((x₂ i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m)
      have hq_zmod : (q₁ : ZMod p) = (q₂ : ZMod p) := congrFun heq i
      have hq_sub0 : ((q₁ - q₂ : ℤ) : ZMod p) = 0 := by push_cast; rw [hq_zmod, sub_self]
      have hdvd : (p : ℤ) ∣ (q₁ - q₂) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hq_sub0
      have hq_eq : q₁ = q₂ := by
        rcases hdvd with ⟨c, hc⟩
        have hc0 : c = 0 := by
          by_contra hcne
          have h1c : (1 : ℤ) ≤ |c| := Int.one_le_abs hcne
          have hmul : (p : ℤ) ≤ |(p : ℤ) * c| := by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]; nlinarith
          rw [← hc] at hmul
          have habs : |q₁ - q₂| < (p : ℤ) := abs_lt.mpr ⟨by linarith, by linarith⟩
          linarith
        rw [hc0, mul_zero] at hc
        linarith
      have hval_eq : ((x₁ i).val : ℤ) = ((x₂ i).val : ℤ) := by
        rw [h1.1, h2.1, hq_eq]
      have hnat_eq : (x₁ i).val = (x₂ i).val := by exact_mod_cast hval_eq
      exact (ZMod.val_injective (p ^ (m + 1))) hnat_eq
    set a_modp : Fin k → ZMod p := fun i => ((a i).val : ZMod p)
    set M := weightedVandermonde a_modp
    have hdet : M.det ≠ 0 := weighted_vandermonde_det_ne_zero hpk hdist
    have hlin : ∀ x ∈ S, ∀ j : Fin k, m ≤ (j : ℕ) →
        (M.mulVec (fun i => toU x i - toU x₀ i)) j = 0 := by
      intro x hx j hjm
      set Lx : ℤ := ∑ i : Fin k, (((a i).val : ℤ) ^ ((j : ℕ) + 1) +
        (((j : ℕ) + 1 : ℕ) : ℤ) * ((a i).val : ℤ) ^ (j : ℕ) *
          ((p : ℤ) ^ m * ((((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m))))
      set L0 : ℤ := ∑ i : Fin k, (((a i).val : ℤ) ^ ((j : ℕ) + 1) +
        (((j : ℕ) + 1 : ℕ) : ℤ) * ((a i).val : ℤ) ^ (j : ℕ) *
          ((p : ℤ) ^ m * ((((x₀ i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m))))
      have hmod1 : (∑ i : Fin k, ((x i).val : ℤ) ^ ((j : ℕ) + 1)) ≡ Lx [ZMOD (p : ℤ) ^ (m + 1)] := by
        refine int_modEq_sum fun i _ => ?_
        have hxi := (hdecomp x hx i).1
        have hstep := add_mul_pow_modEq_succ (p := p) hm1 (Nat.succ_pos j.1)
          ((a i).val : ℤ) ((((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m))
        rw [← hxi] at hstep
        simpa [Nat.succ_eq_add_one] using hstep
      have hmod0 : (∑ i : Fin k, ((x₀ i).val : ℤ) ^ ((j : ℕ) + 1)) ≡ L0 [ZMOD (p : ℤ) ^ (m + 1)] := by
        refine int_modEq_sum fun i _ => ?_
        have hxi := (hdecomp x₀ hx₀ i).1
        have hstep := add_mul_pow_modEq_succ (p := p) hm1 (Nat.succ_pos j.1)
          ((a i).val : ℤ) ((((x₀ i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m))
        rw [← hxi] at hstep
        simpa [Nat.succ_eq_add_one] using hstep
      have hsame : (∑ i : Fin k, ((x i).val : ℤ) ^ ((j : ℕ) + 1)) ≡
          ∑ i : Fin k, ((x₀ i).val : ℤ) ^ ((j : ℕ) + 1) [ZMOD (p : ℤ) ^ (m + 1)] :=
        ((Finset.mem_filter.mp hx).2.2 j hjm).trans (hx₀_mem.2 j hjm).symm
      have h12 : Lx ≡ L0 [ZMOD (p : ℤ) ^ (m + 1)] := (hmod1.symm.trans hsame).trans hmod0
      have hdiff_mod : Lx - L0 ≡ 0 [ZMOD (p : ℤ) ^ (m + 1)] := by
        simpa [sub_self] using h12.sub_right L0
      have hdvd_pm1 : (p : ℤ) ^ (m + 1) ∣
          (p : ℤ) ^ m * ∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) * ((a i).val : ℤ) ^ (j : ℕ) *
            (((((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m)) -
              ((((x₀ i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m))) := by
        have hrew : Lx - L0 =
            (p : ℤ) ^ m * ∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) * ((a i).val : ℤ) ^ (j : ℕ) *
              (((((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m)) -
                ((((x₀ i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m))) := by
          dsimp only [Lx, L0]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [← hrew]
        exact Int.dvd_of_emod_eq_zero (by simpa [Int.ModEq] using hdiff_mod)
      have hdvd_p : (p : ℤ) ∣ ∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) * ((a i).val : ℤ) ^ (j : ℕ) *
          (((((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m)) -
            ((((x₀ i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m))) := by
        rw [pow_succ] at hdvd_pm1
        exact (mul_dvd_mul_iff_left (pow_ne_zero m (by exact_mod_cast hp_pos.ne'))).mp hdvd_pm1
      have hcast0 : ((∑ i : Fin k, (((j : ℕ) + 1 : ℕ) : ℤ) * ((a i).val : ℤ) ^ (j : ℕ) *
          (((((x i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m)) -
            ((((x₀ i).val : ℤ) - ((a i).val : ℤ)) / ((p : ℤ) ^ m))) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_p
      simpa [M, weightedVandermonde, a_modp, toU, Matrix.mulVec, dotProduct] using hcast0
    set shift : (Fin k → ZMod (p ^ (m + 1))) → (Fin k → ZMod p) :=
      fun x i => toU x i - toU x₀ i
    have hshift_inj : Set.InjOn shift S := by
      intro x₁ hx₁ x₂ hx₂ h
      apply htoU_inj hx₁ hx₂
      funext i
      exact sub_left_inj.mp (congrFun h i)
    have hsub : S.image shift ⊆ Finset.univ.filter (fun u : Fin k → ZMod p =>
        ∀ j : Fin k, m ≤ (j : ℕ) → (M.mulVec u) j = 0) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin x hx⟩
    calc S.card = (S.image shift).card := (Finset.card_image_of_injOn hshift_inj).symm
      _ ≤ (Finset.univ.filter (fun u : Fin k → ZMod p =>
          ∀ j : Fin k, m ≤ (j : ℕ) → (M.mulVec u) j = 0)).card := Finset.card_le_card hsub
      _ ≤ p ^ m := linear_suffix_solutions_card_le M hdet 0 hmk.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Inductive solution count modulo `p^m` for `1 ≤ m ≤ k`. -/
lemma linnik_mod_pow_card_le {p k : ℕ} [Fact (Nat.Prime p)] (hpk : k < p) (v : Fin k → ℤ) :
    ∀ m : ℕ, 1 ≤ m → m ≤ k →
      (Finset.univ.filter (fun x : Fin k → ZMod (p ^ m) =>
        Function.Injective (fun i : Fin k => ((x i).val : ZMod p)) ∧
        (∀ j : Fin k, (∑ i : Fin k, ((x i).val : ℤ) ^ ((j : ℕ) + 1)) ≡
          v j [ZMOD (p : ℤ) ^ (min m ((j : ℕ) + 1))]))).card ≤
        k.factorial * p ^ (m * (m - 1) / 2) := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  intro m hm1 hmk
  induction m, hm1 using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, mul_one]
    have hpow1 : p ^ 1 = p := pow_one p
    set S₁ := Finset.univ.filter (fun x : Fin k → ZMod (p ^ 1) =>
      Function.Injective (fun i : Fin k => ((x i).val : ZMod p)) ∧
      (∀ j : Fin k, (∑ i : Fin k, ((x i).val : ℤ) ^ ((j : ℕ) + 1)) ≡
        v j [ZMOD (p : ℤ) ^ (min 1 ((j : ℕ) + 1))]))
    set cast1 : (Fin k → ZMod (p ^ 1)) → (Fin k → ZMod p) := fun x i => ((x i).val : ZMod p)
    have hinj1 : Set.InjOn cast1 S₁ := by
      intro x₁ _ x₂ _ heq
      funext i
      have h1 : ((x₁ i).val : ZMod p) = ((x₂ i).val : ZMod p) := congrFun heq i
      have hlt1 : (x₁ i).val < p := by simpa [pow_one] using ZMod.val_lt (x₁ i)
      have hlt2 : (x₂ i).val < p := by simpa [pow_one] using ZMod.val_lt (x₂ i)
      have hval : (x₁ i).val = (x₂ i).val := by
        have := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at this
      exact (ZMod.val_injective (p ^ 1)) hval
    have hsub : S₁.image cast1 ⊆ Finset.univ.filter (fun x : Fin k → ZMod p =>
        ∀ j : Fin k, ∑ i : Fin k, (x i) ^ ((j : ℕ) + 1) = (v j : ZMod p)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      have hmod := (Finset.mem_filter.mp hx).2.2 j
      have hmin : min 1 ((j : ℕ) + 1) = 1 := Nat.min_eq_left (Nat.succ_pos _)
      rw [hmin, pow_one] at hmod
      have hcast : ((∑ i : Fin k, ((x i).val : ℤ) ^ ((j : ℕ) + 1) : ℤ) : ZMod p) = (v j : ZMod p) :=
        (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
      simpa [cast1] using hcast
    calc S₁.card = (S₁.image cast1).card := (Finset.card_image_of_injOn hinj1).symm
      _ ≤ (Finset.univ.filter (fun x : Fin k → ZMod p =>
          ∀ j : Fin k, ∑ i : Fin k, (x i) ^ ((j : ℕ) + 1) = (v j : ZMod p))).card :=
          Finset.card_le_card hsub
      _ ≤ k.factorial := newton_power_sum_card_le_factorial hpk (fun j => (v j : ZMod p))
  | succ m hm1 ih =>
    have : NeZero (p ^ m) := ⟨(pow_pos hp_pos m).ne'⟩
    have : NeZero (p ^ (m + 1)) := ⟨(pow_pos hp_pos (m + 1)).ne'⟩
    have hmlt : m < k := by omega
    set S_next := Finset.univ.filter (fun x : Fin k → ZMod (p ^ (m + 1)) =>
      Function.Injective (fun i : Fin k => ((x i).val : ZMod p)) ∧
      (∀ j : Fin k, (∑ i : Fin k, ((x i).val : ℤ) ^ ((j : ℕ) + 1)) ≡
        v j [ZMOD (p : ℤ) ^ (min (m + 1) ((j : ℕ) + 1))]))
    set S_prev := Finset.univ.filter (fun a : Fin k → ZMod (p ^ m) =>
      Function.Injective (fun i : Fin k => ((a i).val : ZMod p)) ∧
      (∀ j : Fin k, (∑ i : Fin k, ((a i).val : ℤ) ^ ((j : ℕ) + 1)) ≡
        v j [ZMOD (p : ℤ) ^ (min m ((j : ℕ) + 1))]))
    set red : (Fin k → ZMod (p ^ (m + 1))) → (Fin k → ZMod (p ^ m)) :=
      fun x i => ((x i).val : ZMod (p ^ m))
    have hmaps : ∀ x ∈ S_next, red x ∈ S_prev := by
      intro x hx
      have hx_mem := (Finset.mem_filter.mp hx).2
      have hmod_i : ∀ i : Fin k, (((red x i).val : ℤ) ≡ ((x i).val : ℤ) [ZMOD (p : ℤ) ^ m]) := by
        intro i
        have h1 : (((red x i).val : ℤ) : ZMod (p ^ m)) = (((x i).val : ℤ) : ZMod (p ^ m)) := by
          simp [red]
        simpa [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff _ _ (p ^ m)).mp h1
      have hmod_p : ∀ i : Fin k, ((red x i).val : ZMod p) = ((x i).val : ZMod p) := by
        intro i
        have hdvd : (p : ℤ) ∣ (((red x i).val : ℤ) - ((x i).val : ℤ)) :=
          dvd_trans (dvd_pow_self (p : ℤ) (by omega : m ≠ 0)) (Int.ModEq.dvd (hmod_i i).symm)
        have h0 : ((((red x i).val : ℤ) - ((x i).val : ℤ) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
        exact sub_eq_zero.mp (by simpa using h0)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun j => ?_⟩
      · intro i₁ i₂ h
        dsimp only at h
        rw [hmod_p i₁, hmod_p i₂] at h
        exact hx_mem.1 h
      · have hmin_le : min m ((j : ℕ) + 1) ≤ m := Nat.min_le_left _ _
        have hmin_le2 : min m ((j : ℕ) + 1) ≤ min (m + 1) ((j : ℕ) + 1) := by omega
        have hsum_red : (∑ i : Fin k, ((red x i).val : ℤ) ^ ((j : ℕ) + 1)) ≡
            ∑ i : Fin k, ((x i).val : ℤ) ^ ((j : ℕ) + 1) [ZMOD (p : ℤ) ^ (min m ((j : ℕ) + 1))] := by
          refine int_modEq_sum fun i _ => ?_
          exact ((hmod_i i).of_dvd (pow_dvd_pow (p : ℤ) hmin_le)).pow _
        exact hsum_red.trans ((hx_mem.2 j).of_dvd (pow_dvd_pow (p : ℤ) hmin_le2))
    have hfiber : ∀ a ∈ S_prev, (S_next.filter (fun x => red x = a)).card ≤ p ^ m := by
      intro a ha
      have ha_dist : Function.Injective (fun i : Fin k => ((a i).val : ZMod p)) :=
        (Finset.mem_filter.mp ha).2.1
      have hsub : S_next.filter (fun x => red x = a) ⊆
          Finset.univ.filter (fun x : Fin k → ZMod (p ^ (m + 1)) =>
            (∀ i : Fin k, ((x i).val : ZMod (p ^ m)) = a i) ∧
            (∀ j : Fin k, m ≤ (j : ℕ) →
              (∑ i : Fin k, ((x i).val : ℤ) ^ ((j : ℕ) + 1)) ≡ v j [ZMOD (p : ℤ) ^ (m + 1)])) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => congrFun hx.2 i, fun j hjm => ?_⟩
        have h := (Finset.mem_filter.mp hx.1).2.2 j
        have hmin : min (m + 1) ((j : ℕ) + 1) = m + 1 := Nat.min_eq_left (by omega)
        rwa [hmin] at h
      exact (Finset.card_le_card hsub).trans (hensel_lift_step_card_le hpk hm1 hmlt a ha_dist v)
    have hcard_le : S_next.card ≤ S_prev.card * p ^ m := by
      rw [Finset.card_eq_sum_card_fiberwise (f := red) (t := S_prev) hmaps]
      calc ∑ a ∈ S_prev, (S_next.filter (fun x => red x = a)).card
          ≤ ∑ _a ∈ S_prev, p ^ m := Finset.sum_le_sum hfiber
        _ = S_prev.card * p ^ m := by simp
    have hih := ih hmlt.le
    have hexp : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
      have heven : 2 ∣ m * (m - 1) := by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨r * (r + r - 1), by ring⟩
        · refine ⟨(2 * r + 1) * r, ?_⟩
          have : 2 * r + 1 - 1 = 2 * r := by omega
          rw [this]; ring
      have heven2 : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(r + r + 1) * r, by ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      have h1 := Nat.div_mul_cancel heven
      have h2 := Nat.div_mul_cancel heven2
      have h3 : m * (m - 1) + 2 * m = (m + 1) * m := by
        cases m with
        | zero => omega
        | succ m' => simp; ring
      omega
    calc S_next.card ≤ S_prev.card * p ^ m := hcard_le
      _ ≤ (k.factorial * p ^ (m * (m - 1) / 2)) * p ^ m := Nat.mul_le_mul_right _ hih
      _ = k.factorial * p ^ (m * (m - 1) / 2 + m) := by rw [mul_assoc, ← pow_add]
      _ = k.factorial * p ^ ((m + 1) * (m + 1 - 1) / 2) := by rw [Nat.add_sub_cancel, hexp]

/-- **Linnik's Congruence Lemma (`linnik_congruence_card_le`):**
For prime `p > k` (`k ≥ 1`), any finite set `A : Finset ℤ` injecting into `ZMod (p^k)`,
and any target `v : Fin k → ℤ`, at most `k! * p^(k*(k-1)/2)` tuples `x ∈ A^k` pairwise
distinct mod `p` satisfy `∑ i, (x i)^(j+1) ≡ v j [ZMOD p^(j+1)]` for all `j : Fin k`. -/
theorem linnik_congruence_card_le {p k : ℕ} [Fact (Nat.Prime p)] (hk : 1 ≤ k) (hpk : k < p)
    (A : Finset ℤ) (hA_inj : Set.InjOn (fun z : ℤ => (z : ZMod (p ^ k))) A)
    (v : Fin k → ℤ) :
    ((Fintype.piFinset (fun _ : Fin k => A)).filter (fun x : Fin k → ℤ =>
      Function.Injective (fun i : Fin k => (x i : ZMod p)) ∧
      (∀ j : Fin k, powerSumVec k x j ≡ v j [ZMOD (p : ℤ) ^ ((j : ℕ) + 1)]))).card ≤
      k.factorial * p ^ (k * (k - 1) / 2) := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  set S := (Fintype.piFinset (fun _ : Fin k => A)).filter (fun x : Fin k → ℤ =>
    Function.Injective (fun i : Fin k => (x i : ZMod p)) ∧
    (∀ j : Fin k, powerSumVec k x j ≡ v j [ZMOD (p : ℤ) ^ ((j : ℕ) + 1)]))
  set toMod : (Fin k → ℤ) → (Fin k → ZMod (p ^ k)) := fun x i => (x i : ZMod (p ^ k))
  have hinj : Set.InjOn toMod S := by
    intro x₁ hx₁ x₂ hx₂ heq
    funext i
    have h1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₁).1 i
    have h2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₂).1 i
    exact hA_inj h1 h2 (congrFun heq i)
  have hsub : S.image toMod ⊆ Finset.univ.filter (fun y : Fin k → ZMod (p ^ k) =>
      Function.Injective (fun i : Fin k => ((y i).val : ZMod p)) ∧
      (∀ j : Fin k, (∑ i : Fin k, ((y i).val : ℤ) ^ ((j : ℕ) + 1)) ≡
        v j [ZMOD (p : ℤ) ^ (min k ((j : ℕ) + 1))])) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx_mem := (Finset.mem_filter.mp hx).2
    have hmod_i : ∀ i : Fin k, (((toMod x i).val : ℤ) ≡ x i [ZMOD (p : ℤ) ^ k]) := by
      intro i
      have h1 : ((((toMod x i).val : ℤ) : ZMod (p ^ k))) = (x i : ZMod (p ^ k)) := by
        simp [toMod]
      simpa [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff _ _ (p ^ k)).mp h1
    have hmod_p : ∀ i : Fin k, ((toMod x i).val : ZMod p) = (x i : ZMod p) := by
      intro i
      have hdvd : (p : ℤ) ∣ (((toMod x i).val : ℤ) - x i) :=
        dvd_trans (dvd_pow_self (p : ℤ) (by omega : k ≠ 0)) (Int.ModEq.dvd (hmod_i i).symm)
      have h0 : ((((toMod x i).val : ℤ) - x i : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      exact sub_eq_zero.mp (by simpa using h0)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun j => ?_⟩
    · intro i₁ i₂ h
      dsimp only at h
      rw [hmod_p i₁, hmod_p i₂] at h
      exact hx_mem.1 h
    · have hmin : min k ((j : ℕ) + 1) = (j : ℕ) + 1 := Nat.min_eq_right (by omega)
      rw [hmin]
      have hsum_mod : (∑ i : Fin k, ((toMod x i).val : ℤ) ^ ((j : ℕ) + 1)) ≡
          powerSumVec k x j [ZMOD (p : ℤ) ^ ((j : ℕ) + 1)] := by
        refine int_modEq_sum fun i _ => ?_
        exact ((hmod_i i).of_dvd (pow_dvd_pow (p : ℤ) (by omega : (j : ℕ) + 1 ≤ k))).pow _
      exact hsum_mod.trans (hx_mem.2 j)
  calc S.card = (S.image toMod).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.filter (fun y : Fin k → ZMod (p ^ k) =>
        Function.Injective (fun i : Fin k => ((y i).val : ZMod p)) ∧
        (∀ j : Fin k, (∑ i : Fin k, ((y i).val : ℤ) ^ ((j : ℕ) + 1)) ≡
          v j [ZMOD (p : ℤ) ^ (min k ((j : ℕ) + 1))]))).card := Finset.card_le_card hsub
    _ ≤ k.factorial * p ^ (k * (k - 1) / 2) := linnik_mod_pow_card_le hpk v k hk le_rfl

/-- Any integer interval `Icc (a : ℤ) (a + L - 1)` with `L ≤ m` injects into `ZMod m`. -/
lemma injOn_zmod_of_Icc {a : ℤ} {L m : ℕ} (hLm : L ≤ m) :
    Set.InjOn (fun z : ℤ => (z : ZMod m)) (Finset.Icc a (a + (L : ℤ) - 1)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
  dsimp only at hxy
  have h0 : ((x - y : ℤ) : ZMod m) = 0 := by push_cast; rw [hxy, sub_self]
  have hdvd : (m : ℤ) ∣ (x - y) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h0
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hqne
    have habs1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
    have hmul : (m : ℤ) ≤ |(m : ℤ) * q| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m)]; nlinarith
    rw [← hq] at hmul
    have hlt : |x - y| < (L : ℤ) := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hmL : (L : ℤ) ≤ (m : ℤ) := by exact_mod_cast hLm
    linarith
  rw [hq0, mul_zero] at hq
  linarith

/-- Non-vacuity witness for `LinnikCongruence`. -/
example :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ((Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (1 : ℤ) 9)).filter (fun x : Fin 2 → ℤ =>
      Function.Injective (fun i : Fin 2 => (x i : ZMod 3)) ∧
      (∀ j : Fin 2, powerSumVec 2 x j ≡ (0 : ℤ) [ZMOD (3 : ℤ) ^ ((j : ℕ) + 1)]))).card ≤
      Nat.factorial 2 * 3 ^ (2 * (2 - 1) / 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact linnik_congruence_card_le (by norm_num : 1 ≤ 2) (by norm_num : 2 < 3) _
    (injOn_zmod_of_Icc (a := 1) (L := 9) (m := 3 ^ 2) (by norm_num)) 0

end BallotBessel.NonPretentious
