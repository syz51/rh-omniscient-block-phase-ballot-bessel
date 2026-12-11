/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.VMVTDefs
import BallotBessel.NonPretentious.KaratsubaRegular

set_option autoImplicit false

/-!
# Karatsuba's $p$-adic One-Step Recurrence (`KaratsubaStep`)

Pure-Mathlib irregular-tuple bound and full one-step Karatsuba recurrence:
1. `karatsuba_irregular_bound`: tuples in `[1, P]^m` with at most `k - 1` distinct residues
   mod `p` have coincidence count at most `m^2 * k^(2*m) * p^(2*k - 2) * vmvtCount m k (P / p + 1)`.
2. `karatsuba_one_step_recurrence`: combines `karatsuba_regular_bound` and
   `karatsuba_irregular_bound` via `(a + b)^2 ≤ 2 a^2 + 2 b^2`.
-/

namespace BallotBessel.NonPretentious

open Complex Real Finset

/-- Elementary binomial upper bound `n.choose r ≤ n ^ r`. -/
lemma nat_choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  have h1 := Nat.descFactorial_le_pow n r
  have h2 : r.factorial * n.choose r = n.descFactorial r := (Nat.descFactorial_eq_factorial_mul_choose n r).symm
  calc n.choose r ≤ r.factorial * n.choose r := Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
    _ = n.descFactorial r := h2
    _ ≤ n ^ r := h1

/-- Extending a finite subset `A ⊆ B` of cardinality `≤ r ≤ B.card` to a subset of cardinality `r`. -/
lemma exists_superset_card_eq_of_subset {α : Type*} [DecidableEq α] {A B : Finset α} {r : ℕ}
    (hAB : A ⊆ B) (hAr : A.card ≤ r) (hrB : r ≤ B.card) :
    ∃ S : Finset α, A ⊆ S ∧ S ⊆ B ∧ S.card = r := by
  have hdiff : r - A.card ≤ (B \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨A ∪ T, Finset.subset_union_left, Finset.union_subset hAB (hTsub.trans Finset.sdiff_subset), ?_⟩
  have hdisj : Disjoint A T := Finset.disjoint_sdiff.mono_right hTsub
  rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega

/-- **Irregular-tuple bound (`karatsuba_irregular_bound`):**
For `k ≥ 2`, `p ≥ k`, `m ≥ 1`, `P ≥ 1`, tuples in `[1, P]^m` having at most `k - 1`
distinct residues mod `p` have coincidence count at most
`m^2 * k^(2*m) * p^(2*k - 2) * vmvtCount m k (P / p + 1)`. -/
theorem karatsuba_irregular_bound {m k P p : ℕ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hpk : k ≤ p) (hP : 1 ≤ P) :
    let A := Finset.Icc (1 : ℤ) (P : ℤ)
    let T₂ := (Fintype.piFinset (fun _ : Fin m => A)).filter
      (fun x : Fin m → ℤ => (Finset.univ.image (fun i => (x i : ZMod p))).card < k)
    ((T₂ ×ˢ T₂).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card ≤
      m ^ 2 * k ^ (2 * m) * p ^ (2 * k - 2) * vmvtCount m k (P / p + 1) := by
  intro A T₂
  have hp_pos : 0 < p := by omega
  have : NeZero p := ⟨hp_pos.ne'⟩
  set M : ℕ := 2 * m * P ^ k + 1
  have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  have hF2 := finite_fourier_sum_sq (M := M) T₂ (powerSumVec k) (fun x hx y hy j =>
    powerSumVec_diff_lt_mod hP (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 j)
  set Aa : ZMod p → Finset ℤ := fun a => A.filter (fun z : ℤ => (z : ZMod p) = a)
  set Fa : ZMod p → (Fin k → ZMod M) → ℂ := fun a α =>
    ∑ z ∈ Aa a, ∏ j : Fin k, eZMod M (α j * ((z ^ ((j : ℕ) + 1) : ℤ) : ZMod M))
  set IrregA := (Finset.univ : Finset (Fin m → ZMod p)).filter
    (fun r => (Finset.univ.image r).card < k)
  have hsum_T2 : ∀ α : Fin k → ZMod M,
      ∑ x ∈ T₂, ∏ j : Fin k, eZMod M (α j * (powerSumVec k x j : ZMod M)) =
      ∑ r ∈ IrregA, ∏ i : Fin m, Fa (r i) α := by
    intro α
    have hpart : T₂ = IrregA.biUnion (fun r => Fintype.piFinset (fun i : Fin m => Aa (r i))) := by
      ext x
      simp only [T₂, IrregA, Aa, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Fintype.mem_piFinset]
      constructor
      · intro ⟨hxA, hcard⟩
        exact ⟨fun i => (x i : ZMod p), hcard, fun i => ⟨hxA i, rfl⟩⟩
      · rintro ⟨r, hcard, hxr⟩
        refine ⟨fun i => (hxr i).1, ?_⟩
        have hreq : (fun i : Fin m => (x i : ZMod p)) = r := funext fun i => (hxr i).2
        rwa [hreq]
    have hdisj : Set.PairwiseDisjoint (IrregA : Set (Fin m → ZMod p))
        (fun r => Fintype.piFinset (fun i : Fin m => Aa (r i))) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      apply hne; funext i
      have h1 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx1 i)).2
      have h2 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx2 i)).2
      exact h1.symm.trans h2
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfac : ∀ x : Fin m → ℤ,
        ∏ j : Fin k, eZMod M (α j * (powerSumVec k x j : ZMod M)) =
        ∏ i : Fin m, ∏ j : Fin k, eZMod M (α j * (((x i) ^ ((j : ℕ) + 1) : ℤ) : ZMod M)) := by
      intro x
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← eZMod_finset_sum]; congr 1; dsimp only [powerSumVec]; rw [Int.cast_sum, Finset.mul_sum]
    simp_rw [hfac]
    exact piFinset_sum_prod_fin (fun i : Fin m => Aa (r i))
      (fun _ z => ∏ j : Fin k, eZMod M (α j * ((z ^ ((j : ℕ) + 1) : ℤ) : ZMod M)))
  have hcount_b : ∀ b : ZMod p,
      ((IrregA ×ˢ (Finset.univ : Finset (Fin m))).filter (fun ri => ri.1 ri.2 = b)).card ≤
        m * k ^ m * p ^ (k - 2) := by
    intro b
    set Fb := (IrregA ×ˢ (Finset.univ : Finset (Fin m))).filter (fun ri => ri.1 ri.2 = b)
    set SubB := (Finset.powersetCard (k - 1) (Finset.univ : Finset (ZMod p))).filter (fun S => b ∈ S)
    have hSubB_le : SubB.card ≤ p ^ (k - 2) := by
      set toEr : Finset (ZMod p) → Finset (ZMod p) := fun S => S.erase b
      have hinj : Set.InjOn toEr SubB := by
        intro S₁ h1 S₂ h2 heq
        dsimp only [toEr] at heq
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        rw [← Finset.insert_erase hb1, ← Finset.insert_erase hb2, heq]
      have hsub : SubB.image toEr ⊆ Finset.powersetCard (k - 2) (Finset.univ : Finset (ZMod p)) := by
        intro T hT
        rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
        have hSc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        have hbS := (Finset.mem_filter.mp hS).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_erase_of_mem hbS, hSc]; omega
      calc SubB.card = (SubB.image toEr).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.powersetCard (k - 2) (Finset.univ : Finset (ZMod p))).card := Finset.card_le_card hsub
        _ = p.choose (k - 2) := by simp [Finset.card_powersetCard, ZMod.card]
        _ ≤ p ^ (k - 2) := nat_choose_le_pow p (k - 2)
    have hFb_sub : Fb ⊆ SubB.biUnion (fun S =>
        (Fintype.piFinset (fun _ : Fin m => S)) ×ˢ (Finset.univ : Finset (Fin m))) := by
      intro ⟨r, i⟩ hri
      rw [Finset.mem_filter, Finset.mem_product] at hri
      have hrlt : (Finset.univ.image r).card < k := (Finset.mem_filter.mp hri.1.1).2
      have hrcard : (Finset.univ.image r).card ≤ k - 1 := by omega
      have hb_mem : b ∈ Finset.univ.image r := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hri.2⟩
      have hcard_univ : k - 1 ≤ (Finset.univ : Finset (ZMod p)).card := by
        rw [Finset.card_univ, ZMod.card]; omega
      obtain ⟨S, hsub_S, _, hScard⟩ :=
        exists_superset_card_eq_of_subset (Finset.subset_univ (Finset.univ.image r)) hrcard hcard_univ
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, hsub_S hb_mem⟩,
        Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
          hsub_S (Finset.mem_image_of_mem _ (Finset.mem_univ j)), Finset.mem_univ i⟩⟩
    calc Fb.card ≤ ∑ S ∈ SubB, ((Fintype.piFinset (fun _ : Fin m => S)) ×ˢ (Finset.univ : Finset (Fin m))).card :=
          (Finset.card_le_card hFb_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ SubB, (k ^ m * m) := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [Finset.card_product, Fintype.card_piFinset_const, Finset.card_univ, Fintype.card_fin]
          have hSc : S.card = k - 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
          rw [hSc]
          exact Nat.mul_le_mul_right m (Nat.pow_le_pow_left (by omega : k - 1 ≤ k) m)
      _ = SubB.card * (k ^ m * m) := by simp
      _ ≤ p ^ (k - 2) * (k ^ m * m) := Nat.mul_le_mul_right _ hSubB_le
      _ = m * k ^ m * p ^ (k - 2) := by ring
  have hpt_sq : ∀ α : Fin k → ZMod M,
      ‖∑ r ∈ IrregA, ∏ i : Fin m, Fa (r i) α‖ ^ 2 ≤
        ((m : ℝ) ^ 2 * (k : ℝ) ^ (2 * m) * (p : ℝ) ^ (2 * k - 3)) *
          ∑ b : ZMod p, ‖Fa b α‖ ^ (2 * m) := by
    intro α
    have h1 : ‖∑ r ∈ IrregA, ∏ i : Fin m, Fa (r i) α‖ ≤
        ∑ b : ZMod p, ((m * k ^ m * p ^ (k - 2) : ℕ) : ℝ) * ‖Fa b α‖ ^ m := by
      calc ‖∑ r ∈ IrregA, ∏ i : Fin m, Fa (r i) α‖
          ≤ ∑ r ∈ IrregA, ‖∏ i : Fin m, Fa (r i) α‖ := norm_sum_le _ _
        _ = ∑ r ∈ IrregA, ∏ i : Fin m, ‖Fa (r i) α‖ := by
            refine Finset.sum_congr rfl fun r _ => norm_prod _ _
        _ ≤ ∑ r ∈ IrregA, ∑ i : Fin m, ‖Fa (r i) α‖ ^ m :=
            Finset.sum_le_sum fun r _ => prod_le_sum_pow hm (fun i => norm_nonneg _)
        _ = ∑ ri ∈ IrregA ×ˢ (Finset.univ : Finset (Fin m)), ‖Fa (ri.1 ri.2) α‖ ^ m :=
            (Finset.sum_product (s := IrregA) (t := Finset.univ)
              (f := fun ri : (Fin m → ZMod p) × Fin m => ‖Fa (ri.1 ri.2) α‖ ^ m)).symm
        _ = ∑ b : ZMod p, ∑ _ri ∈ (IrregA ×ˢ (Finset.univ : Finset (Fin m))).filter (fun ri => ri.1 ri.2 = b),
              ‖Fa b α‖ ^ m := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun ri : (Fin m → ZMod p) × Fin m => ri.1 ri.2) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ri hri => by
              rw [(Finset.mem_filter.mp hri).2]
        _ = ∑ b : ZMod p, (((IrregA ×ˢ (Finset.univ : Finset (Fin m))).filter (fun ri => ri.1 ri.2 = b)).card : ℝ) *
              ‖Fa b α‖ ^ m := by
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b : ZMod p, ((m * k ^ m * p ^ (k - 2) : ℕ) : ℝ) * ‖Fa b α‖ ^ m :=
            Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcount_b b) (pow_nonneg (norm_nonneg _) m)
    rw [← Finset.mul_sum] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at hsq
    have hcs := real_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (ZMod p))
      (fun b => ‖Fa b α‖ ^ m) (fun _ _ => pow_nonneg (norm_nonneg _) m)
    rw [Finset.card_univ, ZMod.card] at hcs
    have h2 : ((m * k ^ m * p ^ (k - 2) : ℕ) : ℝ) ^ 2 * ((p : ℝ) * ∑ b : ZMod p, (‖Fa b α‖ ^ m) ^ 2) =
        ((m : ℝ) ^ 2 * (k : ℝ) ^ (2 * m) * (p : ℝ) ^ (2 * k - 3)) * ∑ b : ZMod p, ‖Fa b α‖ ^ (2 * m) := by
      have hp_pow : ((p : ℝ) ^ (k - 2)) ^ 2 * (p : ℝ) = (p : ℝ) ^ (2 * k - 3) := by
        rw [← pow_mul, ← pow_succ]; congr 1; omega
      have hk_pow : ((k : ℝ) ^ m) ^ 2 = (k : ℝ) ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
      have hsum_eq : ∑ b : ZMod p, (‖Fa b α‖ ^ m) ^ 2 = ∑ b : ZMod p, ‖Fa b α‖ ^ (2 * m) := by
        refine Finset.sum_congr rfl fun b _ => by rw [← pow_mul, mul_comm m 2]
      push_cast; rw [hsum_eq]
      calc ((m : ℝ) * (k : ℝ) ^ m * (p : ℝ) ^ (k - 2)) ^ 2 * ((p : ℝ) * ∑ b : ZMod p, ‖Fa b α‖ ^ (2 * m))
          = (m : ℝ) ^ 2 * (((k : ℝ) ^ m) ^ 2) * (((p : ℝ) ^ (k - 2)) ^ 2 * (p : ℝ)) *
              ∑ b : ZMod p, ‖Fa b α‖ ^ (2 * m) := by ring
        _ = ((m : ℝ) ^ 2 * (k : ℝ) ^ (2 * m) * (p : ℝ) ^ (2 * k - 3)) *
              ∑ b : ZMod p, ‖Fa b α‖ ^ (2 * m) := by rw [hp_pow, hk_pow]
    exact hsq.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans (le_of_eq h2))
  have hR : (((T₂ ×ˢ T₂).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card : ℝ) ≤
      ((m : ℝ) ^ 2 * (k : ℝ) ^ (2 * m) * (p : ℝ) ^ (2 * k - 3)) *
        ∑ b : ZMod p, (vmvtCountSet m k (Aa b) : ℝ) := by
    rw [hF2]
    simp_rw [hsum_T2]
    have hstep : (1 / (M : ℝ) ^ k) * ∑ α : Fin k → ZMod M, ‖∑ r ∈ IrregA, ∏ i : Fin m, Fa (r i) α‖ ^ 2 ≤
        ((m : ℝ) ^ 2 * (k : ℝ) ^ (2 * m) * (p : ℝ) ^ (2 * k - 3)) *
          ∑ b : ZMod p, (1 / (M : ℝ) ^ k) * ∑ α : Fin k → ZMod M, ‖Fa b α‖ ^ (2 * m) := by
      calc _ ≤ (1 / (M : ℝ) ^ k) * ∑ α : Fin k → ZMod M,
              (((m : ℝ) ^ 2 * (k : ℝ) ^ (2 * m) * (p : ℝ) ^ (2 * k - 3)) *
                ∑ b : ZMod p, ‖Fa b α‖ ^ (2 * m)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hpt_sq α) (by positivity)
        _ = _ := by
            rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum, mul_left_comm]
    refine hstep.trans (le_of_eq ?_)
    congr 1; refine Finset.sum_congr rfl fun b _ => ?_
    have hFb := finite_fourier_sum_sq (M := M) (Fintype.piFinset (fun _ : Fin m => Aa b)) (powerSumVec k)
      (fun x hx y hy j => powerSumVec_diff_lt_mod hP
        (Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1)
        (Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).1) j)
    unfold vmvtCountSet; rw [hFb]
    congr 1; refine Finset.sum_congr rfl fun α _ => ?_
    have hpow_b : ∑ x ∈ Fintype.piFinset (fun _ : Fin m => Aa b),
        ∏ j : Fin k, eZMod M (α j * (powerSumVec k x j : ZMod M)) = (Fa b α) ^ m := by
      have hfac : ∀ x : Fin m → ℤ,
          ∏ j : Fin k, eZMod M (α j * (powerSumVec k x j : ZMod M)) =
          ∏ i : Fin m, ∏ j : Fin k, eZMod M (α j * (((x i) ^ ((j : ℕ) + 1) : ℤ) : ZMod M)) := by
        intro x; rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun j _ => ?_
        rw [← eZMod_finset_sum]; congr 1; dsimp only [powerSumVec]; rw [Int.cast_sum, Finset.mul_sum]
      simp_rw [hfac]
      rw [piFinset_sum_prod_fin (fun _ : Fin m => Aa b)
        (fun _ z => ∏ j : Fin k, eZMod M (α j * ((z ^ ((j : ℕ) + 1) : ℤ) : ZMod M)))]
      simp [Fa]
    rw [hpow_b, norm_pow, ← pow_mul, mul_comm m 2]
  have hN : ((T₂ ×ˢ T₂).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card ≤
      m ^ 2 * k ^ (2 * m) * p ^ (2 * k - 3) * ∑ b : ZMod p, vmvtCountSet m k (Aa b) := by
    exact_mod_cast hR
  calc ((T₂ ×ˢ T₂).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card
      ≤ m ^ 2 * k ^ (2 * m) * p ^ (2 * k - 3) * ∑ _b : ZMod p, vmvtCount m k (P / p + 1) :=
        hN.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ =>
          vmvtCountSet_residue_class_le m k P p hp_pos b))
    _ = m ^ 2 * k ^ (2 * m) * (p ^ (2 * k - 3) * p) * vmvtCount m k (P / p + 1) := by
        simp [ZMod.card]; ring
    _ = m ^ 2 * k ^ (2 * m) * p ^ (2 * k - 2) * vmvtCount m k (P / p + 1) := by
        rw [← pow_succ, show 2 * k - 3 + 1 = 2 * k - 2 by omega]

/-- **Karatsuba's one-step $p$-adic recurrence (`karatsuba_one_step_recurrence`):**
For prime `p > k`, `k ≥ 2`, `s ≥ 1`, and `1 ≤ P ≤ p^k`:
`vmvtCount (s + k) k P ≤ 2 * ((s + k).choose k)^2 * k! * p^(2*s + k*(k-1)/2) * P^k * vmvtCount s k (P / p + 1)
  + 2 * (s + k)^2 * k^(2*(s + k)) * p^(2*k - 2) * vmvtCount (s + k) k (P / p + 1)`. -/
theorem karatsuba_one_step_recurrence {s k P p : ℕ} [Fact (Nat.Prime p)]
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hpk : k < p) (hP : 1 ≤ P) (hPpk : P ≤ p ^ k) :
    vmvtCount (s + k) k P ≤
      2 * (((s + k).choose k) ^ 2 * k.factorial * p ^ (2 * s + k * (k - 1) / 2) *
        P ^ k * vmvtCount s k (P / p + 1)) +
      2 * ((s + k) ^ 2 * k ^ (2 * (s + k)) * p ^ (2 * k - 2) * vmvtCount (s + k) k (P / p + 1)) := by
  set A := Finset.Icc (1 : ℤ) (P : ℤ)
  set All := Fintype.piFinset (fun _ : Fin (s + k) => A)
  set T₁ := All.filter (fun x : Fin (s + k) → ℤ => k ≤ (Finset.univ.image (fun i => (x i : ZMod p))).card)
  set T₂ := All.filter (fun x : Fin (s + k) → ℤ => (Finset.univ.image (fun i => (x i : ZMod p))).card < k)
  set V := All.image (powerSumVec k)
  have hrep : ∀ S : Finset (Fin (s + k) → ℤ), S ⊆ All →
      ((S ×ˢ S).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card =
      ∑ v ∈ V, (S.filter (fun x => powerSumVec k x = v)).card ^ 2 := by
    intro S hS
    have hpart : ((S ×ˢ S).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card =
        ∑ v ∈ V, ((S.filter (fun x => powerSumVec k x = v)) ×ˢ
          (S.filter (fun y => powerSumVec k y = v))).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨hx, hy⟩, hxy⟩
          exact ⟨powerSumVec k x, Finset.mem_image_of_mem _ (hS hx), ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
        · rintro ⟨v, _, ⟨hx, hxv⟩, ⟨hy, hyv⟩⟩; exact ⟨⟨hx, hy⟩, hxv.trans hyv.symm⟩
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2; simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    rw [hpart]; refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_product, sq]
  have hsplit : vmvtCount (s + k) k P ≤
      2 * ((T₁ ×ˢ T₁).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card +
      2 * ((T₂ ×ˢ T₂).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card := by
    unfold vmvtCount vmvtCountSet
    rw [hrep All Subset.rfl, hrep T₁ (Finset.filter_subset _ _), hrep T₂ (Finset.filter_subset _ _),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hpart_v : (All.filter (fun x => powerSumVec k x = v)).card =
        (T₁.filter (fun x => powerSumVec k x = v)).card +
        (T₂.filter (fun x => powerSumVec k x = v)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [T₁, T₂, Finset.mem_filter, Finset.mem_union]
        constructor
        · intro ⟨hx, hv⟩; by_cases h : k ≤ (Finset.univ.image (fun i => (x i : ZMod p))).card
          · exact Or.inl ⟨⟨hx, h⟩, hv⟩
          · exact Or.inr ⟨⟨hx, by omega⟩, hv⟩
        · rintro (⟨⟨hx, _⟩, hv⟩ | ⟨⟨hx, _⟩, hv⟩) <;> exact ⟨hx, hv⟩
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [T₁, T₂, Finset.mem_filter] at h1 h2; omega
    rw [hpart_v]
    have hsq : (0 : ℤ) ≤ (((T₁.filter (fun x => powerSumVec k x = v)).card : ℤ) -
        ((T₂.filter (fun x => powerSumVec k x = v)).card : ℤ)) ^ 2 := sq_nonneg _
    exact_mod_cast (by nlinarith :
      (((T₁.filter (fun x => powerSumVec k x = v)).card : ℤ) +
        ((T₂.filter (fun x => powerSumVec k x = v)).card : ℤ)) ^ 2 ≤
      2 * ((T₁.filter (fun x => powerSumVec k x = v)).card : ℤ) ^ 2 +
      2 * ((T₂.filter (fun x => powerSumVec k x = v)).card : ℤ) ^ 2)
  exact hsplit.trans (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (karatsuba_regular_bound hs (by omega) hpk hP hPpk))
    (Nat.mul_le_mul_left 2 (karatsuba_irregular_bound (by omega) hk hpk.le hP)))

/-- Non-vacuity witness for `KaratsubaStep`. -/
example :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    vmvtCount (1 + 2) 2 4 ≤
      2 * (((1 + 2).choose 2) ^ 2 * Nat.factorial 2 * 3 ^ (2 * 1 + 2 * (2 - 1) / 2) *
        4 ^ 2 * vmvtCount 1 2 (4 / 3 + 1)) +
      2 * ((1 + 2) ^ 2 * 2 ^ (2 * (1 + 2)) * 3 ^ (2 * 2 - 2) * vmvtCount (1 + 2) 2 (4 / 3 + 1)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact karatsuba_one_step_recurrence (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end BallotBessel.NonPretentious
