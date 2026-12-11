/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.VMVTDefs
import BallotBessel.NonPretentious.ExpSumHelpers

set_option autoImplicit false

/-!
# Bilinear Weyl Bound from VMVT & Shift Averaging (`BilinearWeyl`)

Pure-Mathlib algebraic/combinatorial bridge from Karatsuba's VMVT (`VMVTDefs.vmvtCount`) to the
Korobov–Vinogradov exponential-sum bound (`KorobovExpSum`), with zero multi-dimensional integrals:
1. `norm_pow_two_mul_eq_vmvtDiffCount`: exact discrete `2s`-th moment expansion in terms of
   `vmvtDiffCount` on `vmvtDiffBox`.
2. `bilinear_weyl_bound_from_vmvt`: exact `4 s^2`-th moment bound for a bilinear degree-`k`
   exponential sum via two applications of `vmvtDiffCount` and `norm_geom_sum_eReal_Icc_symm`.
3. `bilinear_shift_avg_le`: bilinear shift-averaging inequality `n ↦ n + x * y`.
-/

namespace BallotBessel.NonPretentious

open Complex Real Finset

lemma eReal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eReal (∑ i ∈ s, f i) = ∏ i ∈ s, eReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eReal]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eReal_add, ih]

lemma conj_eReal (x : ℝ) : starRingEnd ℂ (eReal x) = eReal (-x) := by
  unfold eReal
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  congr 1; ring

lemma sum_Icc_nat_eq_sum_Icc_int {α : Type*} [AddCommMonoid α] (X : ℕ) (f : ℤ → α) :
    ∑ y ∈ Finset.Icc 1 X, f (y : ℤ) = ∑ y ∈ Finset.Icc (1 : ℤ) (X : ℤ), f y := by
  refine Finset.sum_bij (fun y _ => (y : ℤ)) ?_ ?_ ?_ ?_
  · intro y hy; rw [Finset.mem_Icc] at hy ⊢; omega
  · intro a _ b _ h; exact_mod_cast h
  · intro z hz; rw [Finset.mem_Icc] at hz
    exact ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  · intro _ _; rfl

lemma finset_prod_le_prod_nonneg {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hfg : ∀ i ∈ S, f i ≤ g i) : ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a S)).trans (hfg a (Finset.mem_insert_self a S)))

/-- Exact discrete `2s`-th moment identity for an exponential sum of degree `k` on `Icc 1 X`:
`((‖∑ y ∈ Icc 1 X, eReal (∑ j, β j * y^(j+1))‖ ^ (2 * s) : ℝ) : ℂ)` equals
`∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℂ) * eReal (∑ j, β j * lam j)`. -/
lemma norm_pow_two_mul_eq_vmvtDiffCount (s k X : ℕ) (β : Fin k → ℝ) :
    ((‖∑ y ∈ Finset.Icc 1 X, eReal (∑ j : Fin k, β j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ lam ∈ vmvtDiffBox s k X,
        (vmvtDiffCount s k X lam : ℂ) * eReal (∑ j : Fin k, β j * (lam j : ℝ)) := by
  set z : ℂ := ∑ y ∈ Finset.Icc 1 X, eReal (∑ j : Fin k, β j * (y : ℝ) ^ ((j : ℕ) + 1))
  have hz_int : z = ∑ y ∈ Finset.Icc (1 : ℤ) (X : ℤ), eReal (∑ j : Fin k, β j * (y : ℝ) ^ ((j : ℕ) + 1)) := by
    simpa only [Int.cast_natCast] using
      sum_Icc_nat_eq_sum_Icc_int X (fun y : ℤ => eReal (∑ j : Fin k, β j * (y : ℝ) ^ ((j : ℕ) + 1)))
  have hnorm : ((‖z‖ ^ (2 * s) : ℝ) : ℂ) = z ^ s * (starRingEnd ℂ z) ^ s := by
    have hmul : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [pow_mul, Complex.ofReal_pow, ← hmul, mul_pow]
  rw [hnorm]
  set boxS := Fintype.piFinset (fun _ : Fin s => Finset.Icc (1 : ℤ) (X : ℤ))
  have hzs : z ^ s = ∑ u ∈ boxS, eReal (∑ j : Fin k, β j * (powerSumVec k u j : ℝ)) := by
    have hpow : z ^ s = ∏ _i : Fin s, ∑ y ∈ Finset.Icc (1 : ℤ) (X : ℤ),
        eReal (∑ j : Fin k, β j * (y : ℝ) ^ ((j : ℕ) + 1)) := by
      rw [hz_int, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, ← piFinset_sum_prod_fin]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← eReal_finset_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; congr 1
    unfold powerSumVec; push_cast; rfl
  have hzcs : (starRingEnd ℂ z) ^ s =
      ∑ v ∈ boxS, eReal (-(∑ j : Fin k, β j * (powerSumVec k v j : ℝ))) := by
    rw [← map_pow, hzs, map_sum]
    refine Finset.sum_congr rfl fun v _ => conj_eReal _
  rw [hzs, hzcs, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ p ∈ boxS ×ˢ boxS,
      (fun j : Fin k => powerSumVec k p.1 j - powerSumVec k p.2 j) ∈ vmvtDiffBox s k X := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
    exact powerSumVec_sub_mem_vmvtDiffBox hu hv
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun lam _ => ?_
  have hcongr : ∀ p ∈ (boxS ×ˢ boxS).filter
      (fun p => (fun j : Fin k => powerSumVec k p.1 j - powerSumVec k p.2 j) = lam),
      eReal (∑ j : Fin k, β j * (powerSumVec k p.1 j : ℝ)) *
        eReal (-(∑ j : Fin k, β j * (powerSumVec k p.2 j : ℝ))) =
      eReal (∑ j : Fin k, β j * (lam j : ℝ)) := by
    intro p hp
    have heq := (Finset.mem_filter.mp hp).2
    rw [← eReal_add]
    congr 1
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := congrFun heq j
    rw [← mul_sub]; congr 1
    have hjR : (powerSumVec k p.1 j : ℝ) - (powerSumVec k p.2 j : ℝ) = (lam j : ℝ) := by
      exact_mod_cast hj
    exact hjR
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- **Bilinear Weyl bound from VMVT (`bilinear_weyl_bound_from_vmvt`):**
For `1 ≤ X`, `1 ≤ s`, and any real coefficients `α : Fin k → ℝ`:
`‖∑ x ∈ Icc 1 X, ∑ y ∈ Icc 1 X, eReal (∑ j, α j * (x * y)^(j+1))‖^(4 * s^2)` is at most
`X^(8 s^2 - 4 s) * J_{s,k}(X)^2 * ∏ j : Fin k, ∑_{|m| ≤ s X^(j+1)} geomBound (s X^(j+1)) (α j * m)`. -/
theorem bilinear_weyl_bound_from_vmvt {s k X : ℕ} (hs : 1 ≤ s) (hX : 1 ≤ X) (α : Fin k → ℝ) :
    ‖∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X,
        eReal (∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ ((j : ℕ) + 1))‖ ^ (4 * s ^ 2) ≤
      (X : ℝ) ^ (8 * s ^ 2 - 4 * s) * (vmvtCount s k X : ℝ) ^ 2 *
        ∏ j : Fin k, ∑ m ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
          geomBound (s * X ^ ((j : ℕ) + 1)) (α j * (m : ℝ)) := by
  set S : ℕ → ℂ := fun x =>
    ∑ y ∈ Finset.Icc 1 X, eReal (∑ j : Fin k, (α j * (x : ℝ) ^ ((j : ℕ) + 1)) * (y : ℝ) ^ ((j : ℕ) + 1))
  set T : (Fin k → ℤ) → ℂ := fun lam =>
    ∑ x ∈ Finset.Icc 1 X, eReal (∑ j : Fin k, (α j * (lam j : ℝ)) * (x : ℝ) ^ ((j : ℕ) + 1))
  have hB_eq : ∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X,
      eReal (∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ ((j : ℕ) + 1)) = ∑ x ∈ Finset.Icc 1 X, S x := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [mul_pow]; ring
  rw [hB_eq]
  have hbox_eq : vmvtDiffBox s k X = Fintype.piFinset (fun j : Fin k =>
      Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) := by
    simp [vmvtDiffBox]
  -- Step 1: Hölder in `x` with exponent `2 * s`.
  have hstep1 : ‖∑ x ∈ Finset.Icc 1 X, S x‖ ^ (2 * s) ≤
      (X : ℝ) ^ (2 * s - 1) * ∑ x ∈ Finset.Icc 1 X, ‖S x‖ ^ (2 * s) := by
    have h := norm_sum_pow_le (Finset.Icc 1 X) S (by omega : 1 ≤ 2 * s)
    rwa [Nat.card_Icc, Nat.add_sub_cancel_right] at h
  -- Step 2: Expand `∑ x, ‖S x‖^(2s)` via `vmvtDiffCount` and swap sums!
  have hstep2 : ∑ x ∈ Finset.Icc 1 X, ‖S x‖ ^ (2 * s) ≤
      ∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℝ) * ‖T lam‖ := by
    have hC : ((∑ x ∈ Finset.Icc 1 X, ‖S x‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℂ) * T lam := by
      rw [Complex.ofReal_sum]
      calc ∑ x ∈ Finset.Icc 1 X, ((‖S x‖ ^ (2 * s) : ℝ) : ℂ)
          = ∑ x ∈ Finset.Icc 1 X, ∑ lam ∈ vmvtDiffBox s k X,
              (vmvtDiffCount s k X lam : ℂ) *
                eReal (∑ j : Fin k, (α j * (x : ℝ) ^ ((j : ℕ) + 1)) * (lam j : ℝ)) := by
            refine Finset.sum_congr rfl fun x _ => norm_pow_two_mul_eq_vmvtDiffCount s k X _
        _ = ∑ lam ∈ vmvtDiffBox s k X, ∑ x ∈ Finset.Icc 1 X,
              (vmvtDiffCount s k X lam : ℂ) *
                eReal (∑ j : Fin k, (α j * (lam j : ℝ)) * (x : ℝ) ^ ((j : ℕ) + 1)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun x _ => ?_
            congr 2; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℂ) * T lam := by
            refine Finset.sum_congr rfl fun lam _ => (Finset.mul_sum _ _ _).symm
    have hnn : 0 ≤ ∑ x ∈ Finset.Icc 1 X, ‖S x‖ ^ (2 * s) :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
    calc ∑ x ∈ Finset.Icc 1 X, ‖S x‖ ^ (2 * s)
        = ‖((∑ x ∈ Finset.Icc 1 X, ‖S x‖ ^ (2 * s) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℂ) * T lam‖ := by rw [hC]
      _ ≤ ∑ lam ∈ vmvtDiffBox s k X, ‖(vmvtDiffCount s k X lam : ℂ) * T lam‖ := norm_sum_le _ _
      _ = ∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℝ) * ‖T lam‖ := by
            refine Finset.sum_congr rfl fun lam _ => by rw [norm_mul, Complex.norm_natCast]
  -- Step 3: Second Hölder (unweighted on `boxS ×ˢ boxS`!) with exponent `2 * s`.
  set boxS := Fintype.piFinset (fun _ : Fin s => Finset.Icc (1 : ℤ) (X : ℤ))
  have hstep3 : (∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℝ) * ‖T lam‖) ^ (2 * s) ≤
      ((X : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (vmvtCount s k X : ℝ) *
        ∑ lam ∈ vmvtDiffBox s k X, ‖T lam‖ ^ (2 * s) := by
    let Φ : (Fin s → ℤ) × (Fin s → ℤ) → (Fin k → ℤ) :=
      fun p j => powerSumVec k p.1 j - powerSumVec k p.2 j
    have hmaps : ∀ p ∈ boxS ×ˢ boxS, Φ p ∈ vmvtDiffBox s k X := fun p hp =>
      powerSumVec_sub_mem_vmvtDiffBox (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
    have hrew1 : ∑ p ∈ boxS ×ˢ boxS, ‖T (Φ p)‖ =
        ∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℝ) * ‖T lam‖ := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun lam _ => ?_
      have hc : ∀ p ∈ (boxS ×ˢ boxS).filter (fun p => Φ p = lam), ‖T (Φ p)‖ = ‖T lam‖ :=
        fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; rfl
    have hrew2 : ∑ p ∈ boxS ×ˢ boxS, ‖T (Φ p)‖ ^ (2 * s) =
        ∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℝ) * ‖T lam‖ ^ (2 * s) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun lam _ => ?_
      have hc : ∀ p ∈ (boxS ×ˢ boxS).filter (fun p => Φ p = lam), ‖T (Φ p)‖ ^ (2 * s) = ‖T lam‖ ^ (2 * s) :=
        fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; rfl
    have hcard : ((boxS ×ˢ boxS).card : ℝ) = (X : ℝ) ^ (2 * s) := by
      rw [Finset.card_product, Fintype.card_piFinset_const]
      have hIcc : (Finset.Icc (1 : ℤ) (X : ℤ)).card = X := by rw [Int.card_Icc]; omega
      rw [hIcc, ← pow_add, two_mul]; push_cast; rfl
    rw [← hrew1]
    have hh := real_pow_sum_le_card_mul_sum_pow (boxS ×ˢ boxS) (fun p => ‖T (Φ p)‖)
      (fun _ _ => norm_nonneg _) (by omega : 1 ≤ 2 * s)
    rw [hcard, hrew2] at hh
    have hJ : ∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℝ) * ‖T lam‖ ^ (2 * s) ≤
        (vmvtCount s k X : ℝ) * ∑ lam ∈ vmvtDiffBox s k X, ‖T lam‖ ^ (2 * s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun lam _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
      exact_mod_cast vmvtDiffCount_le_vmvtCount s k X lam
    calc (∑ p ∈ boxS ×ˢ boxS, ‖T (Φ p)‖) ^ (2 * s)
        ≤ ((X : ℝ) ^ (2 * s)) ^ (2 * s - 1) *
            ∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℝ) * ‖T lam‖ ^ (2 * s) := hh
      _ ≤ ((X : ℝ) ^ (2 * s)) ^ (2 * s - 1) *
            ((vmvtCount s k X : ℝ) * ∑ lam ∈ vmvtDiffBox s k X, ‖T lam‖ ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = ((X : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (vmvtCount s k X : ℝ) *
            ∑ lam ∈ vmvtDiffBox s k X, ‖T lam‖ ^ (2 * s) := by ring
  -- Step 4: Expand `∑ lam, ‖T lam‖^(2s)` via `vmvtDiffCount`, factor the geometric sum over `Fin k`!
  have hstep4 : ∑ lam ∈ vmvtDiffBox s k X, ‖T lam‖ ^ (2 * s) ≤
      (vmvtCount s k X : ℝ) *
        ∏ j : Fin k, ∑ m ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
          geomBound (s * X ^ ((j : ℕ) + 1)) (α j * (m : ℝ)) := by
    have hC : ((∑ lam ∈ vmvtDiffBox s k X, ‖T lam‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ mu ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X mu : ℂ) *
          ∏ j : Fin k, ∑ l ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
            eReal ((α j * (mu j : ℝ)) * (l : ℝ)) := by
      rw [Complex.ofReal_sum]
      calc ∑ lam ∈ vmvtDiffBox s k X, ((‖T lam‖ ^ (2 * s) : ℝ) : ℂ)
          = ∑ lam ∈ vmvtDiffBox s k X, ∑ mu ∈ vmvtDiffBox s k X,
              (vmvtDiffCount s k X mu : ℂ) *
                eReal (∑ j : Fin k, (α j * (lam j : ℝ)) * (mu j : ℝ)) := by
            refine Finset.sum_congr rfl fun lam _ => norm_pow_two_mul_eq_vmvtDiffCount s k X _
        _ = ∑ mu ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X mu : ℂ) *
              ∑ lam ∈ vmvtDiffBox s k X, ∏ j : Fin k, eReal ((α j * (mu j : ℝ)) * (lam j : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun mu _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun lam _ => ?_
            congr 1; rw [← eReal_finset_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun mu _ => ?_
            congr 1; rw [hbox_eq, ← piFinset_sum_prod_fin]
    have hnn : 0 ≤ ∑ lam ∈ vmvtDiffBox s k X, ‖T lam‖ ^ (2 * s) :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
    calc ∑ lam ∈ vmvtDiffBox s k X, ‖T lam‖ ^ (2 * s)
        = ‖((∑ lam ∈ vmvtDiffBox s k X, ‖T lam‖ ^ (2 * s) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖∑ mu ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X mu : ℂ) *
            ∏ j : Fin k, ∑ l ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
              eReal ((α j * (mu j : ℝ)) * (l : ℝ))‖ := by rw [hC]
      _ ≤ ∑ mu ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X mu : ℝ) *
            ∏ j : Fin k, geomBound (s * X ^ ((j : ℕ) + 1)) (α j * (mu j : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun mu _ => ?_)
          rw [norm_mul, Complex.norm_natCast, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact finset_prod_le_prod_nonneg _ _ _ (fun _ _ => norm_nonneg _) fun j _ =>
            norm_geom_sum_eReal_Icc_symm (s * X ^ ((j : ℕ) + 1)) (α j * (mu j : ℝ))
      _ ≤ ∑ mu ∈ vmvtDiffBox s k X, (vmvtCount s k X : ℝ) *
            ∏ j : Fin k, geomBound (s * X ^ ((j : ℕ) + 1)) (α j * (mu j : ℝ)) := by
          refine Finset.sum_le_sum fun mu _ => mul_le_mul_of_nonneg_right ?_
            (Finset.prod_nonneg fun j _ => geomBound_nonneg _ _)
          exact_mod_cast vmvtDiffCount_le_vmvtCount s k X mu
      _ = (vmvtCount s k X : ℝ) *
            ∑ mu ∈ vmvtDiffBox s k X, ∏ j : Fin k, geomBound (s * X ^ ((j : ℕ) + 1)) (α j * (mu j : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (vmvtCount s k X : ℝ) *
            ∏ j : Fin k, ∑ m ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
              geomBound (s * X ^ ((j : ℕ) + 1)) (α j * (m : ℝ)) := by
          congr 1; rw [hbox_eq, ← piFinset_sum_prod_fin]
  -- Combine Steps 1–4!
  have h4s2 : 4 * s ^ 2 = (2 * s) * (2 * s) := by ring
  rw [h4s2, pow_mul]
  have h12 : ‖∑ x ∈ Finset.Icc 1 X, S x‖ ^ (2 * s) ≤
      (X : ℝ) ^ (2 * s - 1) * ∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℝ) * ‖T lam‖ :=
    hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
  have hpowX : ((X : ℝ) ^ (2 * s - 1)) ^ (2 * s) * ((X : ℝ) ^ (2 * s)) ^ (2 * s - 1) =
      (X : ℝ) ^ (8 * s ^ 2 - 4 * s) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have : (2 * s - 1) * (2 * s) + 2 * s * (2 * s - 1) = 4 * s * (2 * s - 1) := by ring
    rw [this, Nat.mul_sub_left_distrib]
    have : 4 * s * (2 * s) = 8 * s ^ 2 := by ring
    omega
  calc (‖∑ x ∈ Finset.Icc 1 X, S x‖ ^ (2 * s)) ^ (2 * s)
      ≤ ((X : ℝ) ^ (2 * s - 1) * ∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℝ) * ‖T lam‖) ^ (2 * s) :=
        pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) h12 (2 * s)
    _ = ((X : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
          (∑ lam ∈ vmvtDiffBox s k X, (vmvtDiffCount s k X lam : ℝ) * ‖T lam‖) ^ (2 * s) := mul_pow _ _ _
    _ ≤ ((X : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
          (((X : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (vmvtCount s k X : ℝ) *
            ∑ lam ∈ vmvtDiffBox s k X, ‖T lam‖ ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)
    _ ≤ ((X : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
          (((X : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (vmvtCount s k X : ℝ) *
            ((vmvtCount s k X : ℝ) *
              ∏ j : Fin k, ∑ m ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
                geomBound (s * X ^ ((j : ℕ) + 1)) (α j * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep4 (by positivity)) (by positivity)
    _ = (((X : ℝ) ^ (2 * s - 1)) ^ (2 * s) * ((X : ℝ) ^ (2 * s)) ^ (2 * s - 1)) *
          (vmvtCount s k X : ℝ) ^ 2 *
          ∏ j : Fin k, ∑ m ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
            geomBound (s * X ^ ((j : ℕ) + 1)) (α j * (m : ℝ)) := by ring
    _ = _ := by rw [hpowX]

/-- Elementary shift-averaging lemma: for any `f : ℕ → ℂ` with `‖f n‖ ≤ 1` and `1 ≤ X`:
`‖∑ n ∈ Ioc M (M + N), f n‖ ≤ (1 / X^2) * ∑ n ∈ Ioc M (M + N), ‖∑ x ∈ Icc 1 X, ∑ y ∈ Icc 1 X, f (n + x * y)‖ + 2 * X^2`. -/
lemma bilinear_shift_avg_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (M N : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    ‖∑ n ∈ Finset.Ioc M (M + N), f n‖ ≤
      (1 / (X : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N),
        ‖∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y)‖ + 2 * (X : ℝ) ^ 2 := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hshift : ∀ h : ℕ, ‖(∑ n ∈ Finset.Ioc M (M + N), f n) - ∑ n ∈ Finset.Ioc M (M + N), f (n + h)‖ ≤ 2 * (h : ℝ) := by
    intro h
    have hmap : ∑ n ∈ Finset.Ioc M (M + N), f (n + h) = ∑ m ∈ Finset.Ioc (M + h) (M + N + h), f m := by
      refine Finset.sum_bij (fun n _ => n + h) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ioc] at hn ⊢; omega
      · intro a _ b _ hab; omega
      · intro m hm; rw [Finset.mem_Ioc] at hm; exact ⟨m - h, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hmap]
    set A := Finset.Ioc M (M + N)
    set B := Finset.Ioc (M + h) (M + N + h)
    have hsub : (∑ n ∈ A, f n) - ∑ m ∈ B, f m = (∑ n ∈ A \ B, f n) - ∑ m ∈ B \ A, f m := by
      have hA : (∑ n ∈ A \ (A ∩ B), f n) + ∑ n ∈ A ∩ B, f n = ∑ n ∈ A, f n :=
        Finset.sum_sdiff Finset.inter_subset_left
      have hB : (∑ m ∈ B \ (A ∩ B), f m) + ∑ m ∈ A ∩ B, f m = ∑ m ∈ B, f m :=
        Finset.sum_sdiff Finset.inter_subset_right
      rw [Finset.sdiff_inter_self_left] at hA
      rw [Finset.sdiff_inter_self_right] at hB
      linear_combination -hA + hB
    rw [hsub]
    have hAB : (A \ B).card ≤ h := by
      have hsub1 : A \ B ⊆ Finset.Ioc M (M + h) := fun n hn => by
        rcases Finset.mem_sdiff.mp hn with ⟨h1, h2⟩
        rw [Finset.mem_Ioc] at h1 h2 ⊢; omega
      exact (Finset.card_le_card hsub1).trans (by rw [Nat.card_Ioc]; omega)
    have hBA : (B \ A).card ≤ h := by
      have hsub2 : B \ A ⊆ Finset.Ioc (M + N) (M + N + h) := fun n hn => by
        rcases Finset.mem_sdiff.mp hn with ⟨h1, h2⟩
        rw [Finset.mem_Ioc] at h1 h2 ⊢; omega
      exact (Finset.card_le_card hsub2).trans (by rw [Nat.card_Ioc]; omega)
    calc ‖(∑ n ∈ A \ B, f n) - ∑ m ∈ B \ A, f m‖
        ≤ ‖∑ n ∈ A \ B, f n‖ + ‖∑ m ∈ B \ A, f m‖ := norm_sub_le _ _
      _ ≤ (∑ n ∈ A \ B, ‖f n‖) + ∑ m ∈ B \ A, ‖f m‖ := add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := by
          refine add_le_add ?_ ?_
          · exact (Finset.sum_le_sum fun n _ => hf n).trans (by simp)
          · exact (Finset.sum_le_sum fun m _ => hf m).trans (by simp)
      _ ≤ (h : ℝ) + (h : ℝ) := add_le_add (by exact_mod_cast hAB) (by exact_mod_cast hBA)
      _ = 2 * (h : ℝ) := by ring
  have hX2_eq : ((X : ℝ) ^ 2 : ℂ) * ∑ n ∈ Finset.Ioc M (M + N), f n =
      (∑ n ∈ Finset.Ioc M (M + N), ∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y)) +
      ∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X,
        ((∑ n ∈ Finset.Ioc M (M + N), f n) - ∑ n ∈ Finset.Ioc M (M + N), f (n + x * y)) := by
    have hswap : ∑ n ∈ Finset.Ioc M (M + N), ∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y) =
        ∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Ioc M (M + N), f (n + x * y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    have hinner : ∀ x ∈ Finset.Icc 1 X,
        (∑ y ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Ioc M (M + N), f (n + x * y)) +
        (∑ y ∈ Finset.Icc 1 X, ((∑ n ∈ Finset.Ioc M (M + N), f n) - ∑ n ∈ Finset.Ioc M (M + N), f (n + x * y))) =
        (X : ℂ) * ∑ n ∈ Finset.Ioc M (M + N), f n := by
      intro x _
      rw [← Finset.sum_add_distrib]
      simp [Nat.card_Icc]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
    push_cast; ring
  have hnorm_eq : (X : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc M (M + N), f n‖ ≤
      (∑ n ∈ Finset.Ioc M (M + N), ‖∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y)‖) +
      2 * (X : ℝ) ^ 4 := by
    have hlhs : ‖((X : ℝ) ^ 2 : ℂ) * ∑ n ∈ Finset.Ioc M (M + N), f n‖ =
        (X : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc M (M + N), f n‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX_pos]
    rw [← hlhs, hX2_eq]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
    calc ‖∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X,
            ((∑ n ∈ Finset.Ioc M (M + N), f n) - ∑ n ∈ Finset.Ioc M (M + N), f (n + x * y))‖
        ≤ ∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X,
            ‖(∑ n ∈ Finset.Ioc M (M + N), f n) - ∑ n ∈ Finset.Ioc M (M + N), f (n + x * y)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, (2 * (X : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => (hshift (x * y)).trans ?_
          have hxy : x * y ≤ X * X := Nat.mul_le_mul (Finset.mem_Icc.mp hx).2 (Finset.mem_Icc.mp hy).2
          have hxyR : ((x * y : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
            have : ((x * y : ℕ) : ℝ) ≤ ((X * X : ℕ) : ℝ) := by exact_mod_cast hxy
            simpa [sq] using this
          linarith
      _ = 2 * (X : ℝ) ^ 4 := by simp [Nat.card_Icc]; ring
  rw [show (1 / (X : ℝ) ^ 2) * _ + 2 * (X : ℝ) ^ 2 =
      ((∑ n ∈ Finset.Ioc M (M + N), ‖∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X, f (n + x * y)‖) +
        2 * (X : ℝ) ^ 4) / (X : ℝ) ^ 2 by field_simp [hX_pos.ne']]
  rw [le_div_iff₀ (pow_pos hX_pos 2), mul_comm]
  exact hnorm_eq

lemma exp_two_ge : (7.3 : ℝ) ≤ Real.exp 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]

lemma exp_three_ge : (19 : ℝ) ≤ Real.exp 3 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]; nlinarith [exp_two_ge, Real.exp_one_gt_d9]

lemma exp_four_ge : (53 : ℝ) ≤ Real.exp 4 := by
  rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [exp_two_ge]

lemma exp_six_ge : (380 : ℝ) ≤ Real.exp 6 := by
  rw [show (6 : ℝ) = 4 + 2 by norm_num, Real.exp_add]; nlinarith [exp_four_ge, exp_two_ge]

lemma exp_eight_ge : (2800 : ℝ) ≤ Real.exp 8 := by
  rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]; nlinarith [exp_four_ge]

lemma exp_ten_ge : (20000 : ℝ) ≤ Real.exp 10 := by
  rw [show (10 : ℝ) = 8 + 2 by norm_num, Real.exp_add]; nlinarith [exp_eight_ge, exp_two_ge]

lemma exp_sixteen_ge : (7840000 : ℝ) ≤ Real.exp 16 := by
  rw [show (16 : ℝ) = 8 + 8 by norm_num, Real.exp_add]; nlinarith [exp_eight_ge]

lemma exp_twenty_ge : (400000000 : ℝ) ≤ Real.exp 20 := by
  rw [show (20 : ℝ) = 16 + 4 by norm_num, Real.exp_add]; nlinarith [exp_sixteen_ge, exp_four_ge]

/-- Good-index geometric-sum saving lemma for `r = j + 1 ∈ [⌈(3/2)α⌉, ⌊(7/2)α⌋]`. -/
lemma good_index_geom_factor_le {M X r k s : ℕ} {t n_θ α : ℝ}
    (hM1 : 1 ≤ M) (hlogM : 2000 ≤ Real.log (M : ℝ)) (hα_def : α = Real.log |t| / Real.log (M : ℝ))
    (hα_ge : 1 / 2 ≤ α) (ht_pos : 0 < |t|)
    (hn_lo : (M : ℝ) ≤ n_θ) (hn_hi : n_θ ≤ 4 * (M : ℝ))
    (hX_lo : (1 / 8 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) ≤ (X : ℝ)) (hX1 : 1 ≤ X)
    (hk_le : (k : ℝ) ≤ 14 * α) (hs_def : s = 9 * k ^ 2)
    (hr_lo : (3 / 2 : ℝ) * α ≤ (r : ℝ)) (hr_hi : (r : ℝ) ≤ (7 / 2 : ℝ) * α) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    let αr : ℝ := (-1 : ℝ) ^ (r - 1) * (-(t / (2 * Real.pi * (r : ℝ) * n_θ ^ r)))
    ∑ m ∈ Finset.Icc (-((s * X ^ r : ℕ) : ℤ)) ((s * X ^ r : ℕ) : ℤ),
      geomBound (s * X ^ r) (αr * (m : ℝ)) ≤
      (M : ℝ) ^ (-α / 4) * (X : ℝ) ^ (2 * r) := by
  intro αr
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hn_pos : 0 < n_θ := by linarith only [hM_pos, hn_lo]
  have hα_pos : 0 < α := by linarith only [hα_ge]
  have ht_eq : |t| = (M : ℝ) ^ α := by
    rw [Real.rpow_def_of_pos hM_pos, hα_def, mul_div_cancel₀ _ (by linarith only [hlogM] : Real.log (M : ℝ) ≠ 0),
      Real.exp_log ht_pos]
  have hden_pos : 0 < 2 * Real.pi * (r : ℝ) * n_θ ^ r := by positivity
  have habs_αr : |αr| = |t| / (2 * Real.pi * (r : ℝ) * n_θ ^ r) := by
    dsimp only [αr]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_neg, abs_div, abs_of_pos hden_pos]
  have hαr_pos : 0 < |αr| := by rw [habs_αr]; exact div_pos ht_pos hden_pos
  have hαr_hi : |αr| ≤ (M : ℝ) ^ (-α / 2) := by
    rw [habs_αr, ht_eq]
    have hden : (M : ℝ) ^ r ≤ 2 * Real.pi * (r : ℝ) * n_θ ^ r := by
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have h1 : (1 : ℝ) ≤ 2 * Real.pi * (r : ℝ) := by nlinarith only [hr1R, Real.pi_gt_three]
      have h2 : (M : ℝ) ^ r ≤ n_θ ^ r := pow_le_pow_left₀ hM_pos.le hn_lo r
      nlinarith only [h1, h2, pow_pos hM_pos r]
    calc (M : ℝ) ^ α / (2 * Real.pi * (r : ℝ) * n_θ ^ r)
        ≤ (M : ℝ) ^ α / (M : ℝ) ^ r := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (M : ℝ) ^ (α - (r : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_sub hM_pos]
      _ ≤ (M : ℝ) ^ (-α / 2) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hr_lo])
  have hαr_half : |αr| ≤ 1 / 2 := by
    refine hαr_hi.trans ?_
    rw [Real.rpow_def_of_pos hM_pos]
    calc Real.exp (Real.log (M : ℝ) * (-α / 2)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith only [hlogM, hα_ge])
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9])
      _ = 1 / 2 := by norm_num
  have hαr_lo : (M : ℝ) ^ (α - (r : ℝ)) / (2 * Real.pi * (r : ℝ) * 4 ^ r) ≤ |αr| := by
    rw [habs_αr, ht_eq]
    have hden : 2 * Real.pi * (r : ℝ) * n_θ ^ r ≤ (2 * Real.pi * (r : ℝ) * 4 ^ r) * (M : ℝ) ^ r := by
      have h1 : n_θ ^ r ≤ (4 * (M : ℝ)) ^ r := pow_le_pow_left₀ hn_pos.le hn_hi r
      rw [mul_pow] at h1
      have h2 : 0 ≤ 2 * Real.pi * (r : ℝ) := by positivity
      nlinarith only [h1, h2]
    calc (M : ℝ) ^ (α - (r : ℝ)) / (2 * Real.pi * (r : ℝ) * 4 ^ r)
        = (M : ℝ) ^ α / ((2 * Real.pi * (r : ℝ) * 4 ^ r) * (M : ℝ) ^ r) := by
          rw [Real.rpow_sub hM_pos, Real.rpow_natCast, div_div, mul_comm ((M : ℝ) ^ r)]
      _ ≤ (M : ℝ) ^ α / (2 * Real.pi * (r : ℝ) * n_θ ^ r) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden
  have hs1 : 1 ≤ s := by
    have hk1 : 1 ≤ k := by omega
    rw [hs_def]; nlinarith only [hk1]
  have hU1 : 1 ≤ s * X ^ r := Nat.mul_pos hs1 (pow_pos (by omega) r)
  have hsum := sum_geomBound_le hU1 hU1 hαr_pos hαr_half
  set L : ℝ := Real.log (2 / |αr|)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hαr_pos]; linarith only [hαr_half])
  have hL_le : L ≤ 10 * α * Real.log (M : ℝ) := by
    have h2α : 2 / |αr| ≤ (4 * Real.pi * (r : ℝ) * 4 ^ r) * (M : ℝ) ^ ((r : ℝ) - α) := by
      have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hαr_lo
      calc 2 / |αr| ≤ 2 / ((M : ℝ) ^ (α - (r : ℝ)) / (2 * Real.pi * (r : ℝ) * 4 ^ r)) := hinv
        _ = (4 * Real.pi * (r : ℝ) * 4 ^ r) * (M : ℝ) ^ ((r : ℝ) - α) := by
            rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le]
            congr 1 <;> [ring; (congr 1; ring)]
    have hlog1 : L ≤ Real.log (4 * Real.pi * (r : ℝ) * 4 ^ r) + ((r : ℝ) - α) * Real.log (M : ℝ) := by
      have h := Real.log_le_log (by positivity) h2α
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow hM_pos] at h
    have hlog2 : Real.log (4 * Real.pi * (r : ℝ) * 4 ^ r) ≤ 4 * (r : ℝ) + 4 := by
      have h1 : 4 * Real.pi ≤ Real.exp 3 := by linarith only [exp_three_ge, Real.pi_lt_d2]
      have h2 : (r : ℝ) ≤ Real.exp (r : ℝ) := by linarith only [Real.add_one_le_exp (r : ℝ)]
      have h3 : (4 : ℝ) ^ r ≤ Real.exp (2 * (r : ℝ)) := by
        calc (4 : ℝ) ^ r ≤ (Real.exp 2) ^ r := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_two_ge]) r
          _ = Real.exp (2 * (r : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h4pi : 4 * Real.pi * (r : ℝ) * 4 ^ r ≤ Real.exp (4 * (r : ℝ) + 4) := by
        calc 4 * Real.pi * (r : ℝ) * 4 ^ r
            ≤ Real.exp 3 * Real.exp (r : ℝ) * Real.exp (2 * (r : ℝ)) :=
              mul_le_mul (mul_le_mul h1 h2 hr_pos.le (by positivity)) h3 (by positivity) (by positivity)
          _ = Real.exp (3 * (r : ℝ) + 3) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (4 * (r : ℝ) + 4) := Real.exp_le_exp.mpr (by linarith only [hr_pos])
      simpa [Real.log_exp] using Real.log_le_log (by positivity) h4pi
    nlinarith only [hlog1, hlog2, hr_hi, hlogM, hα_ge]
  have hprod_eq : (8 * ((s * X ^ r : ℕ) : ℝ) * |αr| + 2) *
      (12 * ((s * X ^ r : ℕ) : ℝ) + 4 / |αr| * L) =
      (96 * (s : ℝ) ^ 2 * |αr| + (32 * L + 24) * (s : ℝ) / (X : ℝ) ^ r +
        8 * L / (|αr| * (X : ℝ) ^ (2 * r))) * (X : ℝ) ^ (2 * r) := by
    push_cast
    rw [show (X : ℝ) ^ (2 * r) = (X : ℝ) ^ r * (X : ℝ) ^ r by rw [two_mul, pow_add]]
    field_simp [hαr_pos.ne', hX_pos.ne']
    ring
  rw [hprod_eq] at hsum
  have hs_le : (s : ℝ) ≤ 1800 * α ^ 2 := by
    have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [hs_def]; push_cast; nlinarith only [hk_le, hk_nn]
  have hX_inv : 1 / (X : ℝ) ^ r ≤ 8 ^ r * (M : ℝ) ^ (-2 * (r : ℝ) / 5) := by
    have hXr : (1 / 8 : ℝ) ^ r * (M : ℝ) ^ (2 * (r : ℝ) / 5) ≤ (X : ℝ) ^ r := by
      calc (1 / 8 : ℝ) ^ r * (M : ℝ) ^ (2 * (r : ℝ) / 5)
          = ((1 / 8 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ)) ^ r := by
            rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le]
            congr 2; ring
        _ ≤ (X : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hX_lo r
    calc 1 / (X : ℝ) ^ r ≤ 1 / ((1 / 8 : ℝ) ^ r * (M : ℝ) ^ (2 * (r : ℝ) / 5)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hXr
      _ = 8 ^ r * (M : ℝ) ^ (-2 * (r : ℝ) / 5) := by
          rw [one_div_pow, one_div_mul_eq_div, one_div_div, div_eq_mul_inv,
            ← Real.rpow_neg hM_pos.le]; congr 2; ring
  have hM_exp : ∀ c : ℝ, c ≤ 60 → Real.exp (c * α) ≤ (M : ℝ) ^ (3 * α / 100) := fun c hc => by
    rw [Real.rpow_def_of_pos hM_pos]; exact Real.exp_le_exp.mpr (by nlinarith only [hlogM, hα_pos, hc])
  have hlogM_le_rpow : Real.log (M : ℝ) ≤ (M : ℝ) ^ (α / 100) := by
    rw [Real.rpow_def_of_pos hM_pos]
    have hsplit : Real.exp (Real.log (M : ℝ) / 200) =
        Real.exp 10 * Real.exp ((Real.log (M : ℝ) - 2000) / 200) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlin := Real.add_one_le_exp ((Real.log (M : ℝ) - 2000) / 200)
    have h2 : Real.log (M : ℝ) ≤ Real.exp (Real.log (M : ℝ) / 200) := by
      rw [hsplit]; nlinarith only [exp_ten_ge, hlin, hlogM]
    exact h2.trans (Real.exp_le_exp.mpr (by nlinarith only [hlogM, hα_ge]))
  have hα_pow4 : ∀ m : ℕ, m ≤ 4 → α ^ m ≤ Real.exp (4 * α) := fun m hm => by
    have h1 : α ≤ Real.exp α := by linarith only [Real.add_one_le_exp α]
    have h2 : α ^ m ≤ Real.exp ((m : ℝ) * α) := by
      calc α ^ m ≤ (Real.exp α) ^ m := pow_le_pow_left₀ hα_pos.le h1 m
        _ = Real.exp ((m : ℝ) * α) := (Real.exp_nat_mul α m).symm
    have hmR : (m : ℝ) ≤ 4 := by exact_mod_cast hm
    exact h2.trans (Real.exp_le_exp.mpr (by nlinarith only [hmR, hα_pos]))
  have hM_small : (M : ℝ) ^ (-α / 100) ≤ 1 / 3 := by
    rw [Real.rpow_def_of_pos hM_pos]
    calc Real.exp (Real.log (M : ℝ) * (-α / 100)) ≤ Real.exp (-2) :=
          Real.exp_le_exp.mpr (by nlinarith only [hlogM, hα_ge])
      _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [exp_two_ge])
      _ = 1 / 3 := by norm_num
  have hT1 : 96 * (s : ℝ) ^ 2 * |αr| ≤ (1 / 3 : ℝ) * (M : ℝ) ^ (-α / 4) := by
    have h1 : 96 * (s : ℝ) ^ 2 ≤ Real.exp (44 * α) := by
      have hs2 : 96 * (s : ℝ) ^ 2 ≤ (96 * 1800 ^ 2) * α ^ 4 := by
        have hsq : (s : ℝ) ^ 2 ≤ (1800 * α ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le 2
        linarith only [hsq, show 96 * (1800 * α ^ 2) ^ 2 = (96 * 1800 ^ 2) * α ^ 4 by ring]
      calc 96 * (s : ℝ) ^ 2 ≤ (96 * 1800 ^ 2) * α ^ 4 := hs2
        _ ≤ Real.exp 20 * Real.exp (4 * α) :=
            mul_le_mul (by linarith only [exp_twenty_ge]) (hα_pow4 4 le_rfl) (by positivity) (by positivity)
        _ = Real.exp (20 + 4 * α) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (44 * α) := Real.exp_le_exp.mpr (by linarith only [hα_ge])
    calc 96 * (s : ℝ) ^ 2 * |αr|
        ≤ Real.exp (44 * α) * (M : ℝ) ^ (-α / 2) := mul_le_mul h1 hαr_hi hαr_pos.le (by positivity)
      _ ≤ (M : ℝ) ^ (3 * α / 100) * (M : ℝ) ^ (-α / 2) :=
          mul_le_mul_of_nonneg_right (hM_exp 44 (by norm_num)) (by positivity)
      _ = (M : ℝ) ^ (3 * α / 100 + -α / 2) := (Real.rpow_add hM_pos _ _).symm
      _ ≤ (M : ℝ) ^ (-α / 100 + -α / 4) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hα_pos])
      _ = (M : ℝ) ^ (-α / 100) * (M : ℝ) ^ (-α / 4) := Real.rpow_add hM_pos _ _
      _ ≤ (1 / 3 : ℝ) * (M : ℝ) ^ (-α / 4) := mul_le_mul_of_nonneg_right hM_small (by positivity)
  have hT2 : (32 * L + 24) * (s : ℝ) / (X : ℝ) ^ r ≤ (1 / 3 : ℝ) * (M : ℝ) ^ (-α / 4) := by
    have hL2 : 32 * L + 24 ≤ 330 * α * Real.log (M : ℝ) := by nlinarith only [hL_le, hlogM, hα_ge]
    have h8r' : (8 : ℝ) ^ r ≤ Real.exp (11 * α) := by
      calc (8 : ℝ) ^ r ≤ (Real.exp 3) ^ r := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_three_ge]) r
        _ = Real.exp (3 * (r : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (11 * α) := Real.exp_le_exp.mpr (by linarith only [hr_hi, hα_pos])
    have hpre : (330 * α) * (1800 * α ^ 2) * (8 : ℝ) ^ r ≤ Real.exp (50 * α) := by
      calc (330 * α) * (1800 * α ^ 2) * (8 : ℝ) ^ r
          = (330 * 1800) * α ^ 3 * (8 : ℝ) ^ r := by ring
        _ ≤ Real.exp 16 * Real.exp (4 * α) * Real.exp (11 * α) :=
            mul_le_mul (mul_le_mul (by linarith only [exp_sixteen_ge]) (hα_pow4 3 (by norm_num)) (by positivity) (by positivity))
              h8r' (by positivity) (by positivity)
        _ = Real.exp (16 + 4 * α + 11 * α) := by rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (50 * α) := Real.exp_le_exp.mpr (by linarith only [hα_ge])
    calc (32 * L + 24) * (s : ℝ) / (X : ℝ) ^ r
        = (32 * L + 24) * (s : ℝ) * (1 / (X : ℝ) ^ r) := by ring
      _ ≤ (330 * α * Real.log (M : ℝ)) * (1800 * α ^ 2) * (8 ^ r * (M : ℝ) ^ (-2 * (r : ℝ) / 5)) :=
          mul_le_mul (mul_le_mul hL2 hs_le (by positivity) (by positivity)) hX_inv (by positivity) (by positivity)
      _ = ((330 * α) * (1800 * α ^ 2) * 8 ^ r) * Real.log (M : ℝ) * (M : ℝ) ^ (-2 * (r : ℝ) / 5) := by ring
      _ ≤ Real.exp (50 * α) * (M : ℝ) ^ (α / 100) * (M : ℝ) ^ (-2 * (r : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hpre hlogM_le_rpow (by linarith only [hlogM]) (by positivity)) (by positivity)
      _ ≤ (M : ℝ) ^ (3 * α / 100) * (M : ℝ) ^ (α / 100) * (M : ℝ) ^ (-3 * α / 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hM_exp 50 (by norm_num)) (by positivity))
            (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hr_lo])) (by positivity) (by positivity)
      _ = (M : ℝ) ^ (3 * α / 100 + α / 100 + -3 * α / 5) := by rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
      _ ≤ (M : ℝ) ^ (-α / 100 + -α / 4) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hα_pos])
      _ = (M : ℝ) ^ (-α / 100) * (M : ℝ) ^ (-α / 4) := Real.rpow_add hM_pos _ _
      _ ≤ (1 / 3 : ℝ) * (M : ℝ) ^ (-α / 4) := mul_le_mul_of_nonneg_right hM_small (by positivity)
  have hT3 : 8 * L / (|αr| * (X : ℝ) ^ (2 * r)) ≤ (1 / 3 : ℝ) * (M : ℝ) ^ (-α / 4) := by
    have hX2_inv : 1 / (X : ℝ) ^ (2 * r) ≤ 64 ^ r * (M : ℝ) ^ (-4 * (r : ℝ) / 5) := by
      have h1 : (1 / (X : ℝ) ^ r) ^ 2 ≤ (8 ^ r * (M : ℝ) ^ (-2 * (r : ℝ) / 5)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hX_inv 2
      have hl : (1 / (X : ℝ) ^ r) ^ 2 = 1 / (X : ℝ) ^ (2 * r) := by
        rw [div_pow, one_pow, ← pow_mul]; congr 2; ring
      have hr : (8 ^ r * (M : ℝ) ^ (-2 * (r : ℝ) / 5)) ^ 2 = 64 ^ r * (M : ℝ) ^ (-4 * (r : ℝ) / 5) := by
        rw [mul_pow, ← pow_mul, show r * 2 = 2 * r by ring, pow_mul, show (8 : ℝ) ^ 2 = 64 by norm_num,
          ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le]
        congr 2; push_cast; ring
      linarith only [h1, hl, hr]
    have hα_inv : 1 / |αr| ≤ (2 * Real.pi * (r : ℝ) * 4 ^ r) * (M : ℝ) ^ ((r : ℝ) - α) := by
      calc 1 / |αr| ≤ 1 / ((M : ℝ) ^ (α - (r : ℝ)) / (2 * Real.pi * (r : ℝ) * 4 ^ r)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hαr_lo
        _ = (2 * Real.pi * (r : ℝ) * 4 ^ r) * (M : ℝ) ^ ((r : ℝ) - α) := by
            rw [one_div_div, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le]; congr 2; ring
    have h256r : (256 : ℝ) ^ r ≤ Real.exp (21 * α) := by
      calc (256 : ℝ) ^ r ≤ (Real.exp 6) ^ r := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_six_ge]) r
        _ = Real.exp (6 * (r : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (21 * α) := Real.exp_le_exp.mpr (by linarith only [hr_hi])
    have hpre : 80 * α * (2 * Real.pi * (r : ℝ)) * (256 : ℝ) ^ r ≤ Real.exp (50 * α) := by
      have hpi : 80 * 2 * Real.pi * (7 / 2 : ℝ) ≤ Real.exp 8 := by linarith only [exp_eight_ge, Real.pi_lt_d2]
      calc 80 * α * (2 * Real.pi * (r : ℝ)) * (256 : ℝ) ^ r
          ≤ 80 * α * (2 * Real.pi * ((7 / 2 : ℝ) * α)) * (256 : ℝ) ^ r := by
            have h12 : 0 ≤ 80 * α * (2 * Real.pi) * (256 : ℝ) ^ r := by positivity
            have hrew1 : 80 * α * (2 * Real.pi * (r : ℝ)) * (256 : ℝ) ^ r =
                (80 * α * (2 * Real.pi) * (256 : ℝ) ^ r) * (r : ℝ) := by ring
            have hrew2 : 80 * α * (2 * Real.pi * ((7 / 2 : ℝ) * α)) * (256 : ℝ) ^ r =
                (80 * α * (2 * Real.pi) * (256 : ℝ) ^ r) * ((7 / 2 : ℝ) * α) := by ring
            rw [hrew1, hrew2]
            exact mul_le_mul_of_nonneg_left hr_hi h12
        _ = (80 * 2 * Real.pi * (7 / 2 : ℝ)) * α ^ 2 * (256 : ℝ) ^ r := by ring
        _ ≤ Real.exp 8 * Real.exp (4 * α) * Real.exp (21 * α) :=
            mul_le_mul (mul_le_mul hpi (hα_pow4 2 (by norm_num)) (by positivity) (by positivity))
              h256r (by positivity) (by positivity)
        _ = Real.exp (8 + 4 * α + 21 * α) := by rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (50 * α) := Real.exp_le_exp.mpr (by linarith only [hα_ge])
    calc 8 * L / (|αr| * (X : ℝ) ^ (2 * r))
        = (8 * L) * (1 / |αr|) * (1 / (X : ℝ) ^ (2 * r)) := by ring
      _ ≤ (8 * (10 * α * Real.log (M : ℝ))) *
            ((2 * Real.pi * (r : ℝ) * 4 ^ r) * (M : ℝ) ^ ((r : ℝ) - α)) *
            (64 ^ r * (M : ℝ) ^ (-4 * (r : ℝ) / 5)) :=
          mul_le_mul (mul_le_mul (by linarith only [hL_le]) hα_inv (by positivity) (by positivity))
            hX2_inv (by positivity) (by positivity)
      _ = (80 * α * (2 * Real.pi * (r : ℝ)) * (256 : ℝ) ^ r) * Real.log (M : ℝ) *
            ((M : ℝ) ^ ((r : ℝ) - α) * (M : ℝ) ^ (-4 * (r : ℝ) / 5)) := by
          rw [show (256 : ℝ) ^ r = 4 ^ r * 64 ^ r by rw [← mul_pow]; norm_num]; ring
      _ ≤ Real.exp (50 * α) * (M : ℝ) ^ (α / 100) * (M : ℝ) ^ ((r : ℝ) / 5 - α) := by
          rw [← Real.rpow_add hM_pos, show (r : ℝ) - α + -4 * (r : ℝ) / 5 = (r : ℝ) / 5 - α by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hpre hlogM_le_rpow (by linarith only [hlogM]) (by positivity)) (by positivity)
      _ ≤ (M : ℝ) ^ (3 * α / 100) * (M : ℝ) ^ (α / 100) * (M : ℝ) ^ (-3 * α / 10) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hM_exp 50 (by norm_num)) (by positivity))
            (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hr_hi])) (by positivity) (by positivity)
      _ = (M : ℝ) ^ (3 * α / 100 + α / 100 + -3 * α / 10) := by rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
      _ ≤ (M : ℝ) ^ (-α / 100 + -α / 4) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hα_pos])
      _ = (M : ℝ) ^ (-α / 100) * (M : ℝ) ^ (-α / 4) := Real.rpow_add hM_pos _ _
      _ ≤ (1 / 3 : ℝ) * (M : ℝ) ^ (-α / 4) := mul_le_mul_of_nonneg_right hM_small (by positivity)
  exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith only [hT1, hT2, hT3]) (by positivity))

/-- Non-vacuity witness for `BilinearWeyl`. -/
example :
    ‖∑ x ∈ Finset.Icc 1 1, ∑ y ∈ Finset.Icc 1 1,
        eReal (∑ j : Fin 2, (0 : ℝ) * ((x * y : ℕ) : ℝ) ^ ((j : ℕ) + 1))‖ ^ (4 * 1 ^ 2) ≤
      (1 : ℝ) ^ (8 * 1 ^ 2 - 4 * 1) * (vmvtCount 1 2 1 : ℝ) ^ 2 *
        ∏ j : Fin 2, ∑ m ∈ Finset.Icc (-((1 * 1 ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((1 * 1 ^ ((j : ℕ) + 1) : ℕ) : ℤ),
          geomBound (1 * 1 ^ ((j : ℕ) + 1)) ((0 : ℝ) * (m : ℝ)) :=
  bilinear_weyl_bound_from_vmvt le_rfl le_rfl (fun _ => 0)

end BallotBessel.NonPretentious
