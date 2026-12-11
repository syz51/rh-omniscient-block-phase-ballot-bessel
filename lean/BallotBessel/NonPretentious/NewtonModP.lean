/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Newton's Identities & Modulo-`p` Power-Sum Solution Bound (`NewtonModP`)

Pure-Mathlib base step for Linnik's $p$-adic congruence lemma:
1. Reversal identity linking `rootPoly s x = ∏ (X - C (x i))` and
   `revRootPoly s x = ∏ (1 - C (x i) * X)`;
2. Exact polynomial Newton identity `newton_identity_revRootPoly` (proved via geometric
   polynomials, without `PowerSeries` or `MvPolynomial`);
3. `newton_power_sum_card_le_factorial`: for prime `p > k`, at most `k!` ordered tuples
   `x : Fin k → ZMod p` share any prescribed vector of power sums `∑ i, (x i)^j` (`1 ≤ j ≤ k`).
-/

namespace BallotBessel.NonPretentious

open Finset Polynomial

/-- Auxiliary polynomial `Q_x(T) = ∏ i, (1 - x_i T)` over any commutative ring. -/
noncomputable def revRootPoly {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (x : ι → R) :
    Polynomial R :=
  ∏ i ∈ s, (1 - C (x i) * X)

/-- Monic root polynomial `P_x(T) = ∏ i, (T - x_i)` over any commutative ring. -/
noncomputable def rootPoly {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (x : ι → R) :
    Polynomial R :=
  ∏ i ∈ s, (X - C (x i))

lemma coeff_revRootPoly_zero {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (x : ι → R) :
    (revRootPoly s x).coeff 0 = 1 := by
  unfold revRootPoly
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp

lemma natDegree_revRootPoly_le {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (x : ι → R) :
    (revRootPoly s x).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [revRootPoly]
  | insert a s ha ih =>
    unfold revRootPoly at ih ⊢
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hdeg1 : (1 - C (x a) * X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- Derivative of a Finset product of polynomials. -/
lemma derivative_finset_prod {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial R) :
    Polynomial.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.derivative (f i) * ∏ l ∈ s.erase i, f l := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    have herase : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hne.symm
    have hnot : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert hnot]; ring

/-- Reversal identity: `rootPoly s x = ∑ m ∈ range (s.card + 1), C ((revRootPoly s x).coeff m) * X^(s.card - m)`. -/
lemma rootPoly_eq_sum_coeff_revRootPoly {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (x : ι → R) :
    rootPoly s x = ∑ m ∈ Finset.range (s.card + 1), C ((revRootPoly s x).coeff m) * X ^ (s.card - m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootPoly, revRootPoly]
  | insert a s ha ih =>
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    have hroot : rootPoly (insert a s) x = (X - C (x a)) * rootPoly s x := by
      unfold rootPoly; rw [Finset.prod_insert ha]
    have hrev : revRootPoly (insert a s) x = (1 - C (x a) * X) * revRootPoly s x := by
      unfold revRootPoly; rw [Finset.prod_insert ha]
    rw [hroot, ih, hcard]
    set Q := revRootPoly s x
    have hQdeg : ∀ m, s.card < m → Q.coeff m = 0 := fun m hm =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_revRootPoly_le s x) hm)
    have hcoeff : ∀ m, (revRootPoly (insert a s) x).coeff m =
        Q.coeff m - (if m = 0 then 0 else x a * Q.coeff (m - 1)) := by
      intro m
      rw [hrev, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
      cases m with
      | zero => simp
      | succ m' => simp [Polynomial.coeff_X_mul]
    ext n
    have hrhs : ∀ (k N : ℕ) (f : ℕ → R),
        (∑ m ∈ Finset.range (N + 1), C (f m) * X ^ (N - m)).coeff k =
          if k ≤ N then f (N - k) else 0 := by
      intro k N f
      change (Polynomial.lcoeff R k) (∑ m ∈ Finset.range (N + 1), C (f m) * X ^ (N - m)) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k ≤ N
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single (N - k)]
        · have hsub : N - (N - k) = k := Nat.sub_sub_self hk
          simp [hsub]
        · intro m hm hne
          have hmle : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hne' : k ≠ N - m := by omega
          simp [hne']
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmle : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hne' : k ≠ N - m := by omega
        simp [hne']
    rw [hrhs n (s.card + 1) (fun m => (revRootPoly (insert a s) x).coeff m)]
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases n with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, hrhs 0 s.card (fun m => Q.coeff m)]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, zero_sub]
      rw [hcoeff (s.card + 1), hQdeg (s.card + 1) (Nat.lt_succ_self _)]
      simp
    | succ n' =>
      rw [Polynomial.coeff_X_mul, hrhs n' s.card (fun m => Q.coeff m),
        hrhs (n' + 1) s.card (fun m => Q.coeff m)]
      by_cases hle : n' + 1 ≤ s.card + 1
      · simp only [hle, ↓reduceIte]
        rw [hcoeff (s.card + 1 - (n' + 1))]
        have hsub1 : s.card + 1 - (n' + 1) = s.card - n' := by omega
        rw [hsub1]
        by_cases hlt : n' + 1 ≤ s.card
        · have hne0 : s.card - n' ≠ 0 := by omega
          have hsub2 : s.card - n' - 1 = s.card - (n' + 1) := by omega
          have hn'le : n' ≤ s.card := by omega
          simp only [hn'le, hlt, hne0, ↓reduceIte, hsub2]
        · have heq : n' = s.card := by omega
          subst heq
          simp
      · have hn1 : ¬(n' ≤ s.card) := by omega
        have hn2 : ¬(n' + 1 ≤ s.card) := by omega
        simp only [hle, hn1, hn2, ↓reduceIte]; ring

/-- Exact polynomial Newton identity: for any `k ≥ 1`, `x : Fin k → R`, and `1 ≤ m ≤ k`,
`(m : R) * (revRootPoly univ x).coeff m = - ∑ j ∈ range m, (revRootPoly univ x).coeff (m - 1 - j) * (∑ i, x i ^ (j + 1))`. -/
lemma newton_identity_revRootPoly {R : Type*} [CommRing R] {k : ℕ} (x : Fin k → R)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (m : R) * (revRootPoly Finset.univ x).coeff m =
      -∑ j ∈ Finset.range m,
        (revRootPoly Finset.univ x).coeff (m - 1 - j) * (∑ i : Fin k, (x i) ^ (j + 1)) := by
  set Q := revRootPoly Finset.univ x
  set Psum : Polynomial R := ∑ j ∈ Finset.range k, C (∑ i : Fin k, (x i) ^ (j + 1)) * X ^ j
  have hgeom : ∀ i : Fin k,
      (1 - C (x i) * X) * (∑ j ∈ Finset.range k, C ((x i) ^ j) * X ^ j) =
        1 - C ((x i) ^ k) * X ^ k := by
    intro i
    have hmul := geom_sum_mul (C (x i) * X) k
    have hrew : ∑ j ∈ Finset.range k, (C (x i) * X) ^ j =
        ∑ j ∈ Finset.range k, C ((x i) ^ j) * X ^ j := by
      refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, map_pow]
    rw [hrew, mul_pow, ← map_pow] at hmul
    linear_combination -hmul
  have hQfac : ∀ i : Fin k,
      Q = (1 - C (x i) * X) * ∏ l ∈ Finset.univ.erase i, (1 - C (x l) * X) := fun i => by
    unfold Q revRootPoly
    exact (Finset.mul_prod_erase Finset.univ (fun l => 1 - C (x l) * X) (Finset.mem_univ i)).symm
  have hderiv : Polynomial.derivative Q =
      -∑ i : Fin k, C (x i) * ∏ l ∈ Finset.univ.erase i, (1 - C (x l) * X) := by
    unfold Q revRootPoly
    rw [derivative_finset_prod, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Polynomial.derivative_sub]
  have hpoly_eq : Q * Psum =
      -Polynomial.derivative Q -
        X ^ k * ∑ i : Fin k, C ((x i) ^ (k + 1)) * ∏ l ∈ Finset.univ.erase i, (1 - C (x l) * X) := by
    have hPsum : Psum = ∑ i : Fin k, C (x i) * ∑ j ∈ Finset.range k, C ((x i) ^ j) * X ^ j := by
      unfold Psum
      simp_rw [Finset.mul_sum, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', map_mul]; ring
    rw [hPsum, Finset.mul_sum]
    have hterm : ∀ i : Fin k,
        Q * (C (x i) * ∑ j ∈ Finset.range k, C ((x i) ^ j) * X ^ j) =
          C (x i) * (∏ l ∈ Finset.univ.erase i, (1 - C (x l) * X)) -
          X ^ k * (C ((x i) ^ (k + 1)) * ∏ l ∈ Finset.univ.erase i, (1 - C (x l) * X)) := by
      intro i
      set R_i := ∏ l ∈ Finset.univ.erase i, (1 - C (x l) * X)
      have h1 : Q * (C (x i) * ∑ j ∈ Finset.range k, C ((x i) ^ j) * X ^ j) =
          C (x i) * R_i * ((1 - C (x i) * X) * ∑ j ∈ Finset.range k, C ((x i) ^ j) * X ^ j) := by
        rw [hQfac i]; ring
      rw [h1, hgeom i, pow_succ', map_mul]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hderiv, neg_neg]
  have hcoeff := congrArg (fun f : Polynomial R => f.coeff (m - 1)) hpoly_eq
  have hXk0 : (X ^ k * ∑ i : Fin k, C ((x i) ^ (k + 1)) *
      ∏ l ∈ Finset.univ.erase i, (1 - C (x l) * X)).coeff (m - 1) = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    exact ite_eq_right (fun hc => absurd hc (by omega))
  rw [Polynomial.coeff_sub, Polynomial.coeff_neg, hXk0, sub_zero] at hcoeff
  have hder_coeff : (Polynomial.derivative Q).coeff (m - 1) = (m : R) * Q.coeff m := by
    rw [Polynomial.coeff_derivative]
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq, mul_comm, ← Nat.cast_add_one, hm_eq]
  have hmul_coeff : (Q * Psum).coeff (m - 1) =
      ∑ j ∈ Finset.range m, Q.coeff (m - 1 - j) * (∑ i : Fin k, (x i) ^ (j + 1)) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Q.coeff a * Psum.coeff b)]
    have hms : (m - 1).succ = m := by omega
    rw [hms, ← Finset.sum_range_reflect (fun j => Q.coeff (m - 1 - j) * (∑ i : Fin k, (x i) ^ (j + 1))) m]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    have hsub : m - 1 - (m - 1 - j) = j := by omega
    rw [hsub]
    congr 1
    change (Polynomial.lcoeff R (m - 1 - j)) Psum = _
    unfold Psum
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (m - 1 - j)]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hmul_coeff, hder_coeff] at hcoeff
  linear_combination hcoeff

/-- For prime `p > k`, two tuples `x, y : Fin k → ZMod p` with equal power sums `1 ≤ j ≤ k`
have identical `rootPoly`. -/
lemma rootPoly_eq_of_powerSums_eq {p k : ℕ} [Fact (Nat.Prime p)] (hpk : k < p)
    {x y : Fin k → ZMod p}
    (hsum : ∀ j : Fin k, ∑ i : Fin k, (x i) ^ ((j : ℕ) + 1) = ∑ i : Fin k, (y i) ^ ((j : ℕ) + 1)) :
    rootPoly Finset.univ x = rootPoly Finset.univ y := by
  have hcoeff : ∀ m ≤ k, (revRootPoly Finset.univ x).coeff m = (revRootPoly Finset.univ y).coeff m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmk
      cases m with
      | zero => rw [coeff_revRootPoly_zero, coeff_revRootPoly_zero]
      | succ m' =>
        have hm1 : 1 ≤ m' + 1 := Nat.succ_pos m'
        have hx := newton_identity_revRootPoly x hm1 hmk
        have hy := newton_identity_revRootPoly y hm1 hmk
        have hsum_eq : ∑ j ∈ Finset.range (m' + 1),
            (revRootPoly Finset.univ x).coeff (m' + 1 - 1 - j) * (∑ i : Fin k, (x i) ^ (j + 1)) =
            ∑ j ∈ Finset.range (m' + 1),
            (revRootPoly Finset.univ y).coeff (m' + 1 - 1 - j) * (∑ i : Fin k, (y i) ^ (j + 1)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt : j < m' + 1 := Finset.mem_range.mp hj
          rw [ih (m' + 1 - 1 - j) (by omega) (by omega), hsum ⟨j, by omega⟩]
        have hmul : ((m' + 1 : ℕ) : ZMod p) * (revRootPoly Finset.univ x).coeff (m' + 1) =
            ((m' + 1 : ℕ) : ZMod p) * (revRootPoly Finset.univ y).coeff (m' + 1) := by
          rw [hx, hy, hsum_eq]
        have hm_ne : ((m' + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ (m' + 1) := (ZMod.natCast_eq_zero_iff (m' + 1) p).mp h0
          have hle := Nat.le_of_dvd (Nat.succ_pos m') hdvd
          omega
        exact mul_left_cancel₀ hm_ne hmul
  rw [rootPoly_eq_sum_coeff_revRootPoly, rootPoly_eq_sum_coeff_revRootPoly]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := by
    have := Finset.mem_range.mp hm
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [hcoeff m hmk]

/-- Two tuples `x, y : Fin k → α` whose multisets of values coincide differ by a permutation. -/
lemma exists_perm_of_map_val_eq {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} (x y : Fin k → α),
      Finset.univ.val.map x = Finset.univ.val.map y →
      ∃ σ : Equiv.Perm (Fin k), x = y ∘ σ := by
  intro k
  induction k with
  | zero =>
    intro x y _
    exact ⟨Equiv.refl _, funext fun i => i.elim0⟩
  | succ k ih =>
    intro x y hmap
    have hmem : x 0 ∈ Finset.univ.val.map y := by
      rw [← hmap]
      exact Multiset.mem_map_of_mem x (Finset.mem_univ (0 : Fin (k + 1)))
    rcases Multiset.mem_map.mp hmem with ⟨j₀, _, hj₀⟩
    set τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j₀
    set y' : Fin (k + 1) → α := y ∘ τ
    have hy'0 : y' 0 = x 0 := by simp [y', τ, hj₀]
    have hmap' : Finset.univ.val.map y' = Finset.univ.val.map y := by
      have h1 : Finset.univ.val.map (y ∘ τ) = (Finset.univ.val.map τ).map y := by
        rw [Multiset.map_map]
      rw [show y' = y ∘ τ from rfl, h1]
      congr 1
      have hfin : (Finset.univ : Finset (Fin (k + 1))).image τ = Finset.univ := by
        ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨τ.symm i, by simp⟩
      have hnodup : (Finset.univ.val.map τ).Nodup :=
        Finset.univ.nodup.map τ.injective
      have hval : Finset.univ.val.map τ = (Finset.univ.image τ).val := by
        rw [Finset.image_val, Multiset.dedup_eq_self.mpr hnodup]
      rw [hval, hfin]
    have huniv : (Finset.univ : Finset (Fin (k + 1))).val =
        (0 : Fin (k + 1)) ::ₘ (Finset.univ : Finset (Fin k)).val.map Fin.succ := by
      have heq : (Finset.univ : Finset (Fin (k + 1))) =
          insert 0 ((Finset.univ : Finset (Fin k)).image Fin.succ) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      have hnotmem : (0 : Fin (k + 1)) ∉ (Finset.univ : Finset (Fin k)).image Fin.succ := by
        simp
      have hnodup : ((Finset.univ : Finset (Fin k)).val.map Fin.succ).Nodup :=
        Finset.univ.nodup.map (Fin.succ_injective k)
      rw [heq, Finset.insert_val_of_notMem hnotmem, Finset.image_val,
        Multiset.dedup_eq_self.mpr hnodup]
    have htail : Finset.univ.val.map (x ∘ Fin.succ) = Finset.univ.val.map (y' ∘ Fin.succ) := by
      have hfull : Finset.univ.val.map x = Finset.univ.val.map y' := hmap.trans hmap'.symm
      rw [huniv, Multiset.map_cons, Multiset.map_cons, hy'0, Multiset.cons_inj_right] at hfull
      rwa [Multiset.map_map, Multiset.map_map] at hfull
    obtain ⟨σ₀, hσ₀⟩ := ih (x ∘ Fin.succ) (y' ∘ Fin.succ) htail
    set σ₁ : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.cases 0 (fun i => Fin.succ (σ₀ i))
        invFun := Fin.cases 0 (fun i => Fin.succ (σ₀.symm i))
        left_inv := Fin.cases rfl (fun i => by simp)
        right_inv := Fin.cases rfl (fun i => by simp) }
    refine ⟨σ₁.trans τ, funext (Fin.cases ?_ fun i => ?_)⟩
    · simp [σ₁, ← hy'0, y']
    · have hi := congrFun hσ₀ i
      simpa [σ₁, y'] using hi

/-- **Base step mod `p`:** for prime `p > k`, at most `k!` ordered tuples `x : Fin k → ZMod p`
share any prescribed vector `v : Fin k → ZMod p` of power sums `1 ≤ j ≤ k`. -/
theorem newton_power_sum_card_le_factorial {p k : ℕ} [Fact (Nat.Prime p)] (hpk : k < p)
    (v : Fin k → ZMod p) :
    (Finset.univ.filter (fun x : Fin k → ZMod p =>
      ∀ j : Fin k, ∑ i : Fin k, (x i) ^ ((j : ℕ) + 1) = v j)).card ≤ k.factorial := by
  set S := Finset.univ.filter (fun x : Fin k → ZMod p =>
    ∀ j : Fin k, ∑ i : Fin k, (x i) ^ ((j : ℕ) + 1) = v j)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨y, hy⟩
    have hy_sum : ∀ j : Fin k, ∑ i : Fin k, (y i) ^ ((j : ℕ) + 1) = v j :=
      (Finset.mem_filter.mp hy).2
    have hperm : ∀ x ∈ S, ∃ σ : Equiv.Perm (Fin k), x = y ∘ σ := by
      intro x hx
      have hx_sum := (Finset.mem_filter.mp hx).2
      have hpoly := rootPoly_eq_of_powerSums_eq hpk (fun j => (hx_sum j).trans (hy_sum j).symm)
      have hroots : ∀ z : Fin k → ZMod p, (rootPoly Finset.univ z).roots = Finset.univ.val.map z := by
        intro z
        unfold rootPoly
        have hnz : (∏ i : Fin k, (X - C (z i))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (z i)
        rw [Polynomial.roots_prod _ _ hnz]
        simp [Polynomial.roots_X_sub_C]
      have hmap : Finset.univ.val.map x = Finset.univ.val.map y := by
        rw [← hroots x, ← hroots y, hpoly]
      exact exists_perm_of_map_val_eq x y hmap
    have hsub : S ⊆ (Finset.univ : Finset (Equiv.Perm (Fin k))).image (fun σ : Equiv.Perm (Fin k) => y ∘ σ) := by
      intro x hx
      rcases hperm x hx with ⟨σ, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    calc S.card ≤ ((Finset.univ : Finset (Equiv.Perm (Fin k))).image (fun σ : Equiv.Perm (Fin k) => y ∘ σ)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
      _ = k.factorial := by simp [Fintype.card_perm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Non-vacuity witness for `NewtonModP`. -/
example :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (Finset.univ.filter (fun x : Fin 2 → ZMod 3 =>
      ∀ j : Fin 2, ∑ i : Fin 2, (x i) ^ ((j : ℕ) + 1) = 0)).card ≤ Nat.factorial 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact newton_power_sum_card_le_factorial (by norm_num : 2 < 3) 0

end BallotBessel.NonPretentious
