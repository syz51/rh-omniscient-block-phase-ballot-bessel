/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BallotBessel.NonPretentious.VMVTDefs
import BallotBessel.NonPretentious.LinnikCongruence

set_option autoImplicit false

/-!
# Karatsuba's $p$-adic Step — Regular-Tuple Bound (`KaratsubaRegular`)

Pure-Mathlib combinatorial + finite-Fourier proof of the regular-tuple half of Karatsuba's
$p$-adic recurrence:
1. Elementary modular power-sum difference bound (`powerSumVec_diff_lt_mod`, reusing finite-sum
   helpers `norm_sum_pow_le`, `prod_le_sum_pow`, `piFinset_sum_prod_fin`, `eZMod_finset_sum` from
   `VMVTDefs`).
2. `mixed_residue_class_count_le`: for one residue class `a : ZMod p`, counts `(x, u, y, v)`
   with `x, y ∈ [1, P]^k` pairwise distinct mod `p`, `u, v ≡ a (mod p)`, bounded via
   `linnik_congruence_card_le` + Cauchy–Schwarz.
3. `karatsuba_regular_bound`: tuples in `[1, P]^(s+k)` with at least `k` distinct residues
   mod `p` (`p > k`, `P ≤ p^k`) have coincidence count at most
   `((s + k).choose k)^2 * k! * p^(2*s + k*(k-1)/2) * P^k * vmvtCount s k (P / p + 1)`.
-/

namespace BallotBessel.NonPretentious

open Complex Real Finset

/-! ### Part 1: Modulus Bound Helper -/

/-- Choosing a sufficiently large modulus `M` for `finite_fourier_sum_sq` on `[1, P]^m`. -/
lemma powerSumVec_diff_lt_mod {m k P : ℕ} (hP : 1 ≤ P)
    {x y : Fin m → ℤ}
    (hx : x ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc (1 : ℤ) (P : ℤ)))
    (hy : y ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc (1 : ℤ) (P : ℤ)))
    (j : Fin k) :
    |powerSumVec k x j - powerSumVec k y j| < ((2 * m * P ^ k + 1 : ℕ) : ℤ) := by
  have h1 := powerSumVec_mem_Icc_of_mem_Icc hx j
  have h2 := powerSumVec_mem_Icc_of_mem_Icc hy j
  have hpow : (P : ℤ) ^ ((j : ℕ) + 1) ≤ (P : ℤ) ^ k :=
    pow_le_pow_right₀ (by exact_mod_cast hP) (by omega)
  have hbound : (m : ℤ) * (P : ℤ) ^ ((j : ℕ) + 1) ≤ (m : ℤ) * (P : ℤ) ^ k :=
    mul_le_mul_of_nonneg_left hpow (Int.natCast_nonneg m)
  rw [abs_lt]
  push_cast
  constructor <;> nlinarith

/-! ### Part 2: Mixed Residue-Class Count & Regular-Tuple Bound -/

/-- **Mixed congruence count for one residue class `a : ZMod p`:**
Counts `(x, u, y, v)` with `x, y ∈ [1, P]^k` pairwise distinct mod `p`, `u, v ∈ [1, P]^s`
all congruent to `a (mod p)`, and `powerSumVec k x + powerSumVec k u = powerSumVec k y + powerSumVec k v`. -/
lemma mixed_residue_class_count_le {s k P p : ℕ} [Fact (Nat.Prime p)]
    (hk : 1 ≤ k) (hpk : k < p) (hPpk : P ≤ p ^ k) (a : ZMod p) :
    let A := Finset.Icc (1 : ℤ) (P : ℤ)
    let Udist := (Fintype.piFinset (fun _ : Fin k => A)).filter
      (fun x : Fin k → ℤ => Function.Injective (fun i : Fin k => (x i : ZMod p)))
    let Aa := A.filter (fun z : ℤ => (z : ZMod p) = a)
    let Va := Fintype.piFinset (fun _ : Fin s => Aa)
    let T := Udist ×ˢ Va
    ((T ×ˢ T).filter (fun p12 =>
      (fun j : Fin k => powerSumVec k p12.1.1 j + powerSumVec k p12.1.2 j) =
      (fun j : Fin k => powerSumVec k p12.2.1 j + powerSumVec k p12.2.2 j))).card ≤
      k.factorial * p ^ (k * (k - 1) / 2) * P ^ k * vmvtCount s k (P / p + 1) := by
  intro A Udist Aa Va T
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  set r : ℤ := (a.val : ℤ)
  have hr_ge : 0 ≤ r := Int.natCast_nonneg _
  have hr_lt : r < (p : ℤ) := by dsimp only [r]; exact_mod_cast ZMod.val_lt a
  set Sol := (T ×ˢ T).filter (fun p12 =>
    (fun j : Fin k => powerSumVec k p12.1.1 j + powerSumVec k p12.1.2 j) =
    (fun j : Fin k => powerSumVec k p12.2.1 j + powerSumVec k p12.2.2 j))
  set projXY : ((Fin k → ℤ) × (Fin s → ℤ)) × ((Fin k → ℤ) × (Fin s → ℤ)) →
      (Fin k → ℤ) × (Fin k → ℤ) := fun p12 => (p12.2.1, p12.1.1)
  set GoodXY := (Udist ×ˢ Udist).filter (fun yx =>
    ∀ j : Fin k, powerSumVec k (fun i => yx.2 i - r) j ≡
      powerSumVec k (fun i => yx.1 i - r) j [ZMOD (p : ℤ) ^ ((j : ℕ) + 1)])
  have hAa_shift : ∀ z ∈ Aa, (p : ℤ) ∣ (z - r) ∧
      0 ≤ (z - r) / (p : ℤ) ∧ (z - r) / (p : ℤ) ≤ ((P / p : ℕ) : ℤ) := by
    intro z hz
    simp only [Aa, A, Finset.mem_filter, Finset.mem_Icc] at hz
    have hcast0 : ((z - r : ℤ) : ZMod p) = 0 := by simp [hz.2, r]
    have hdvd : (p : ℤ) ∣ (z - r) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast0
    rcases hdvd with ⟨q, hq⟩
    have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
    have hdiv_eq : (z - r) / (p : ℤ) = q := by rw [hq, Int.mul_ediv_cancel_left q hpz.ne']
    have hq_nn : 0 ≤ q := by nlinarith
    have hq_le : q ≤ ((P / p : ℕ) : ℤ) := by
      have hqp : (p : ℤ) * q ≤ (P : ℤ) := by linarith
      have hdiv : q ≤ (P : ℤ) / (p : ℤ) := (Int.le_ediv_iff_mul_le hpz).mpr (by linarith)
      rwa [← Int.natCast_ediv] at hdiv
    exact ⟨⟨q, hq⟩, by linarith, by linarith⟩
  have hshift_eq : ∀ p12 ∈ Sol, ∀ j : Fin k,
      powerSumVec k (fun i => p12.1.1 i - r) j + powerSumVec k (fun i => p12.1.2 i - r) j =
      powerSumVec k (fun i => p12.2.1 i - r) j + powerSumVec k (fun i => p12.2.2 i - r) j := by
    intro p12 hp12 j
    have heq := (Finset.mem_filter.mp hp12).2
    set f1 : Fin (k + s) → ℤ := Fin.append p12.1.1 p12.1.2
    set f2 : Fin (k + s) → ℤ := Fin.append p12.2.1 p12.2.2
    have hcomb : powerSumVec k f1 = powerSumVec k f2 := by
      funext l
      have hl := congrFun heq l
      simpa [powerSumVec, f1, f2, Fin.sum_univ_add] using hl
    have hshifted := (powerSumVec_add_eq_iff (k := k) (-r)).mpr hcomb
    have hj := congrFun hshifted j
    simpa [powerSumVec, f1, f2, Fin.sum_univ_add, sub_eq_add_neg] using hj
  have hmaps : ∀ p12 ∈ Sol, projXY p12 ∈ GoodXY := by
    intro p12 hp12
    have hmemT := (Finset.mem_filter.mp hp12).1
    rw [Finset.mem_product] at hmemT
    have h1 := Finset.mem_product.mp hmemT.1
    have h2 := Finset.mem_product.mp hmemT.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2.1, h1.1⟩, fun j => ?_⟩
    have hs := hshift_eq p12 hp12 j
    have hdvd_u : (p : ℤ) ^ ((j : ℕ) + 1) ∣ powerSumVec k (fun i => p12.1.2 i - r) j := by
      refine Finset.dvd_sum fun i _ => ?_
      exact pow_dvd_pow_of_dvd (hAa_shift (p12.1.2 i) (Fintype.mem_piFinset.mp h1.2 i)).1 _
    have hdvd_v : (p : ℤ) ^ ((j : ℕ) + 1) ∣ powerSumVec k (fun i => p12.2.2 i - r) j := by
      refine Finset.dvd_sum fun i _ => ?_
      exact pow_dvd_pow_of_dvd (hAa_shift (p12.2.2 i) (Fintype.mem_piFinset.mp h2.2 i)).1 _
    have hsub_eq : powerSumVec k (fun i => p12.1.1 i - r) j - powerSumVec k (fun i => p12.2.1 i - r) j =
        powerSumVec k (fun i => p12.2.2 i - r) j - powerSumVec k (fun i => p12.1.2 i - r) j := by linarith
    exact Int.modEq_iff_dvd.mpr (by
      rw [show powerSumVec k (fun i => p12.2.1 i - r) j - powerSumVec k (fun i => p12.1.1 i - r) j =
          -(powerSumVec k (fun i => p12.1.1 i - r) j - powerSumVec k (fun i => p12.2.1 i - r) j) by ring,
          hsub_eq]
      exact (dvd_sub hdvd_v hdvd_u).neg_right)
  have hfiber : ∀ yx ∈ GoodXY, (Sol.filter (fun p12 => projXY p12 = yx)).card ≤
      vmvtCount s k (P / p + 1) := by
    intro yx _
    set w : Fin k → ℤ := fun j =>
      (powerSumVec k (fun i => yx.1 i - r) j - powerSumVec k (fun i => yx.2 i - r) j) /
        ((p : ℤ) ^ ((j : ℕ) + 1))
    set A₀ := Finset.Icc (0 : ℤ) ((P / p : ℕ) : ℤ)
    set T₀ := Fintype.piFinset (fun _ : Fin s => A₀)
    set toUV : ((Fin k → ℤ) × (Fin s → ℤ)) × ((Fin k → ℤ) × (Fin s → ℤ)) →
        (Fin s → ℤ) × (Fin s → ℤ) :=
      fun p12 => (fun i => (p12.1.2 i - r) / (p : ℤ), fun i => (p12.2.2 i - r) / (p : ℤ))
    have htoUV_inj : Set.InjOn toUV (Sol.filter (fun p12 => projXY p12 = yx)) := by
      intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have h1T := Finset.mem_product.mp (Finset.mem_filter.mp hp1.1).1
      have h2T := Finset.mem_product.mp (Finset.mem_filter.mp hp2.1).1
      have h1a := Finset.mem_product.mp h1T.1
      have h1b := Finset.mem_product.mp h1T.2
      have h2a := Finset.mem_product.mp h2T.1
      have h2b := Finset.mem_product.mp h2T.2
      have hx_eq : p1.1.1 = p2.1.1 := congrArg Prod.snd (hp1.2.trans hp2.2.symm)
      have hy_eq : p1.2.1 = p2.2.1 := by
        have h := congrArg Prod.fst (hp1.2.trans hp2.2.symm)
        exact h
      have hu_eq : p1.1.2 = p2.1.2 := by
        funext i
        have hi1 := (hAa_shift (p1.1.2 i) (Fintype.mem_piFinset.mp h1a.2 i)).1
        have hi2 := (hAa_shift (p2.1.2 i) (Fintype.mem_piFinset.mp h2a.2 i)).1
        have hq : (p1.1.2 i - r) / (p : ℤ) = (p2.1.2 i - r) / (p : ℤ) := congrFun (congrArg Prod.fst heq) i
        have hmul1 := Int.mul_ediv_cancel' hi1
        have hmul2 := Int.mul_ediv_cancel' hi2
        rw [hq] at hmul1; linarith
      have hv_eq : p1.2.2 = p2.2.2 := by
        funext i
        have hi1 := (hAa_shift (p1.2.2 i) (Fintype.mem_piFinset.mp h1b.2 i)).1
        have hi2 := (hAa_shift (p2.2.2 i) (Fintype.mem_piFinset.mp h2b.2 i)).1
        have hq : (p1.2.2 i - r) / (p : ℤ) = (p2.2.2 i - r) / (p : ℤ) := congrFun (congrArg Prod.snd heq) i
        have hmul1 := Int.mul_ediv_cancel' hi1
        have hmul2 := Int.mul_ediv_cancel' hi2
        rw [hq] at hmul1; linarith
      exact Prod.ext (Prod.ext hx_eq hu_eq) (Prod.ext hy_eq hv_eq)
    have htoUV_sub : (Sol.filter (fun p12 => projXY p12 = yx)).image toUV ⊆
        (T₀ ×ˢ T₀).filter (fun uv => (fun j => powerSumVec k uv.1 j - powerSumVec k uv.2 j) = w) := by
      intro uv huv
      rcases Finset.mem_image.mp huv with ⟨p12, hp12, rfl⟩
      rw [Finset.mem_filter] at hp12
      have h1T := Finset.mem_product.mp (Finset.mem_filter.mp hp12.1).1
      have h1a := Finset.mem_product.mp h1T.1
      have h1b := Finset.mem_product.mp h1T.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Fintype.mem_piFinset]; intro i
        have hsh := hAa_shift (p12.1.2 i) (Fintype.mem_piFinset.mp h1a.2 i)
        exact Finset.mem_Icc.mpr ⟨hsh.2.1, hsh.2.2⟩
      · rw [Fintype.mem_piFinset]; intro i
        have hsh := hAa_shift (p12.2.2 i) (Fintype.mem_piFinset.mp h1b.2 i)
        exact Finset.mem_Icc.mpr ⟨hsh.2.1, hsh.2.2⟩
      · funext j
        have hs := hshift_eq p12 hp12.1 j
        have hx_eq : p12.1.1 = yx.2 := congrArg Prod.snd hp12.2
        have hy_eq : p12.2.1 = yx.1 := congrArg Prod.fst hp12.2
        rw [hx_eq, hy_eq] at hs
        have hscale1 : powerSumVec k (fun i => p12.1.2 i - r) j =
            (p : ℤ) ^ ((j : ℕ) + 1) * powerSumVec k (fun i => (p12.1.2 i - r) / (p : ℤ)) j := by
          dsimp only [powerSumVec]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_pow, Int.mul_ediv_cancel' (hAa_shift _ (Fintype.mem_piFinset.mp h1a.2 i)).1]
        have hscale2 : powerSumVec k (fun i => p12.2.2 i - r) j =
            (p : ℤ) ^ ((j : ℕ) + 1) * powerSumVec k (fun i => (p12.2.2 i - r) / (p : ℤ)) j := by
          dsimp only [powerSumVec]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_pow, Int.mul_ediv_cancel' (hAa_shift _ (Fintype.mem_piFinset.mp h1b.2 i)).1]
        have hpj_ne : ((p : ℤ) ^ ((j : ℕ) + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp_pos.ne')
        have hmul : (p : ℤ) ^ ((j : ℕ) + 1) *
            (powerSumVec k (fun i => (p12.1.2 i - r) / (p : ℤ)) j -
              powerSumVec k (fun i => (p12.2.2 i - r) / (p : ℤ)) j) =
            powerSumVec k (fun i => yx.1 i - r) j - powerSumVec k (fun i => yx.2 i - r) j := by
          rw [mul_sub, ← hscale1, ← hscale2]; linarith
        dsimp only [toUV, w]
        rw [← hmul, Int.mul_ediv_cancel_left _ hpj_ne]
    have hdiff_le : ((T₀ ×ˢ T₀).filter (fun uv =>
        (fun j => powerSumVec k uv.1 j - powerSumVec k uv.2 j) = w)).card ≤ vmvtCountSet s k A₀ :=
      vmvtDiffCountSet_le_vmvtCountSet s k A₀ w
    have hA0_eq : vmvtCountSet s k A₀ = vmvtCount s k (P / p + 1) := by
      have himg : A₀.image (· + (1 : ℤ)) = Finset.Icc (1 : ℤ) ((P / p + 1 : ℕ) : ℤ) := by
        ext z; simp only [A₀, Finset.mem_image, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
        constructor
        · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩; constructor <;> linarith
        · rintro ⟨hz1, hz2⟩; refine ⟨z - 1, ⟨by linarith, by linarith⟩, by ring⟩
      rw [← vmvtCountSet_image_add s k A₀ 1, himg]; rfl
    calc (Sol.filter (fun p12 => projXY p12 = yx)).card
        = ((Sol.filter (fun p12 => projXY p12 = yx)).image toUV).card :=
          (Finset.card_image_of_injOn htoUV_inj).symm
      _ ≤ ((T₀ ×ˢ T₀).filter (fun uv =>
          (fun j => powerSumVec k uv.1 j - powerSumVec k uv.2 j) = w)).card :=
          Finset.card_le_card htoUV_sub
      _ ≤ vmvtCountSet s k A₀ := hdiff_le
      _ = vmvtCount s k (P / p + 1) := hA0_eq
  have hGoodXY_le : GoodXY.card ≤ k.factorial * p ^ (k * (k - 1) / 2) * P ^ k := by
    have hmapsY : ∀ yx ∈ GoodXY, yx.1 ∈ Udist := fun yx hyx =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hyx).1).1
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Udist) hmapsY]
    have hfiberY : ∀ y ∈ Udist, (GoodXY.filter (fun yx => yx.1 = y)).card ≤
        k.factorial * p ^ (k * (k - 1) / 2) := by
      intro y _
      set Ash := Finset.Icc (1 - r) ((1 - r) + (P : ℤ) - 1)
      have hAsh_eq : Ash = A.image (· - r) := by
        ext z; simp only [Ash, A, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨z + r, ⟨by linarith, by linarith⟩, by ring⟩
        · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
      set shiftX : (Fin k → ℤ) × (Fin k → ℤ) → (Fin k → ℤ) := fun yx i => yx.2 i - r
      have hsh_inj : Set.InjOn shiftX (GoodXY.filter (fun yx => yx.1 = y)) := by
        intro a ha b hb heq
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        exact Prod.ext (ha.2.trans hb.2.symm) (funext fun i => by have := congrFun heq i; linarith)
      have hsh_sub : (GoodXY.filter (fun yx => yx.1 = y)).image shiftX ⊆
          (Fintype.piFinset (fun _ : Fin k => Ash)).filter (fun x : Fin k → ℤ =>
            Function.Injective (fun i : Fin k => (x i : ZMod p)) ∧
            (∀ j : Fin k, powerSumVec k x j ≡
              powerSumVec k (fun i => y i - r) j [ZMOD (p : ℤ) ^ ((j : ℕ) + 1)])) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨yx, hyx, rfl⟩
        rw [Finset.mem_filter] at hyx
        have hmem := Finset.mem_filter.mp hyx.1
        have hxU := (Finset.mem_product.mp hmem.1).2
        have hxF := Finset.mem_filter.mp hxU
        refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]; intro i
          rw [hAsh_eq]; exact Finset.mem_image.mpr ⟨yx.2 i, Fintype.mem_piFinset.mp hxF.1 i, rfl⟩
        · intro i₁ i₂ h
          dsimp only [shiftX] at h; push_cast at h
          exact hxF.2 (sub_left_inj.mp h)
        · intro j; rw [← hyx.2]; exact hmem.2 j
      calc (GoodXY.filter (fun yx => yx.1 = y)).card
          = ((GoodXY.filter (fun yx => yx.1 = y)).image shiftX).card :=
            (Finset.card_image_of_injOn hsh_inj).symm
        _ ≤ _ := Finset.card_le_card hsh_sub
        _ ≤ k.factorial * p ^ (k * (k - 1) / 2) :=
            linnik_congruence_card_le hk hpk Ash (injOn_zmod_of_Icc hPpk) _
    have hUdist_le : Udist.card ≤ P ^ k := by
      calc Udist.card ≤ (Fintype.piFinset (fun _ : Fin k => A)).card := Finset.card_filter_le _ _
        _ = A.card ^ k := by rw [Fintype.card_piFinset_const]
        _ = P ^ k := by have hAc : A.card = P := by dsimp only [A]; rw [Int.card_Icc]; omega
                        rw [hAc]
    calc ∑ y ∈ Udist, (GoodXY.filter (fun yx => yx.1 = y)).card
        ≤ ∑ _y ∈ Udist, (k.factorial * p ^ (k * (k - 1) / 2)) := Finset.sum_le_sum hfiberY
      _ = Udist.card * (k.factorial * p ^ (k * (k - 1) / 2)) := by simp
      _ ≤ P ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) := Nat.mul_le_mul_right _ hUdist_le
      _ = k.factorial * p ^ (k * (k - 1) / 2) * P ^ k := by ring
  rw [Finset.card_eq_sum_card_fiberwise (f := projXY) (t := GoodXY) hmaps]
  calc ∑ yx ∈ GoodXY, (Sol.filter (fun p12 => projXY p12 = yx)).card
      ≤ ∑ _yx ∈ GoodXY, vmvtCount s k (P / p + 1) := Finset.sum_le_sum hfiber
    _ = GoodXY.card * vmvtCount s k (P / p + 1) := by simp
    _ ≤ (k.factorial * p ^ (k * (k - 1) / 2) * P ^ k) * vmvtCount s k (P / p + 1) :=
        Nat.mul_le_mul_right _ hGoodXY_le

/-- **Regular-tuple bound (`karatsuba_regular_bound`):**
For prime `p > k` (`k ≥ 1`, `s ≥ 1`, `1 ≤ P ≤ p^k`), tuples in `[1, P]^(s+k)` having
at least `k` distinct residues mod `p` have coincidence count at most
`((s + k).choose k)^2 * k! * p^(2*s + k*(k-1)/2) * P^k * vmvtCount s k (P / p + 1)`. -/
theorem karatsuba_regular_bound {s k P p : ℕ} [Fact (Nat.Prime p)]
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hpk : k < p) (hP : 1 ≤ P) (hPpk : P ≤ p ^ k) :
    let A := Finset.Icc (1 : ℤ) (P : ℤ)
    let T₁ := (Fintype.piFinset (fun _ : Fin (s + k) => A)).filter
      (fun x : Fin (s + k) → ℤ => k ≤ (Finset.univ.image (fun i => (x i : ZMod p))).card)
    ((T₁ ×ˢ T₁).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card ≤
      ((s + k).choose k) ^ 2 * k.factorial * p ^ (2 * s + k * (k - 1) / 2) *
        P ^ k * vmvtCount s k (P / p + 1) := by
  intro A T₁
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  set M : ℕ := 2 * (s + k) * P ^ k + 1
  have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  set All := Fintype.piFinset (fun _ : Fin (s + k) => A)
  set Ksets := Finset.powersetCard k (Finset.univ : Finset (Fin (s + k)))
  have hKcard : Ksets.card = (s + k).choose k := by
    simp [Ksets, Finset.card_powersetCard]
  set Tsub : Finset (Fin (s + k)) → Finset (Fin (s + k) → ℤ) :=
    fun I => All.filter (fun x => Set.InjOn (fun i => (x i : ZMod p)) I)
  have hcover : T₁ ⊆ Ksets.biUnion Tsub := by
    intro x hx
    have hxF := Finset.mem_filter.mp hx
    have hcard : k ≤ (Finset.univ.image (fun i : Fin (s + k) => (x i : ZMod p))).card := hxF.2
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hcard
    have hex : ∀ r ∈ R, ∃ i : Fin (s + k), (x i : ZMod p) = r := fun r hr => by
      rcases Finset.mem_image.mp (hRsub hr) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    choose f hf using hex
    set I : Finset (Fin (s + k)) := R.attach.image (fun r => f r.1 r.2)
    have hf_inj : Function.Injective (fun r : {r // r ∈ R} => f r.1 r.2) := by
      intro r₁ r₂ heq
      dsimp only at heq
      have h1 := hf r₁.1 r₁.2
      have h2 := hf r₂.1 r₂.2
      rw [heq] at h1
      exact Subtype.ext (h1.symm.trans h2)
    have hIcard : I.card = k := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach, hRcard]
    have hIinj : Set.InjOn (fun i => (x i : ZMod p)) I := by
      intro i₁ hi₁ i₂ hi₂ h
      rcases Finset.mem_image.mp hi₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hi₂ with ⟨r₂, _, rfl⟩
      have hreq : r₁ = r₂ := Subtype.ext ((hf r₁.1 r₁.2).symm.trans (h.trans (hf r₂.1 r₂.2)))
      rw [hreq]
    exact Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩,
      Finset.mem_filter.mpr ⟨hxF.1, hIinj⟩⟩
  set Udist := (Fintype.piFinset (fun _ : Fin k => A)).filter
    (fun x : Fin k → ℤ => Function.Injective (fun i : Fin k => (x i : ZMod p)))
  set Vfull := Fintype.piFinset (fun _ : Fin s => A)
  set T₀ := Udist ×ˢ Vfull
  have hsymm : ∀ I ∈ Ksets,
      ((Tsub I ×ˢ Tsub I).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card =
      ((T₀ ×ˢ T₀).filter (fun p12 =>
        (fun j : Fin k => powerSumVec k p12.1.1 j + powerSumVec k p12.1.2 j) =
        (fun j : Fin k => powerSumVec k p12.2.1 j + powerSumVec k p12.2.2 j))).card := by
    intro I hI
    have hIc : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have hIcc : (Finset.univ \ I).card = s := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIc]; omega
    obtain ⟨eI⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card I = k by rw [Fintype.card_coe, hIc])
    obtain ⟨eC⟩ := Fintype.truncEquivFinOfCardEq
      (show Fintype.card (Finset.univ \ I : Finset (Fin (s + k))) = s by rw [Fintype.card_coe, hIcc])
    set toPair : (Fin (s + k) → ℤ) → (Fin k → ℤ) × (Fin s → ℤ) :=
      fun x => (fun i => x (eI.symm i).1, fun i => x (eC.symm i).1)
    have hpow_split : ∀ x : Fin (s + k) → ℤ, ∀ j : Fin k,
        powerSumVec k x j = powerSumVec k (toPair x).1 j + powerSumVec k (toPair x).2 j := by
      intro x j
      dsimp only [powerSumVec, toPair]
      rw [← Finset.sum_sdiff (Finset.subset_univ I), add_comm]
      congr 1
      · rw [← Finset.sum_coe_sort I]
        exact (Equiv.sum_comp eI.symm (fun i : I => (x i.1) ^ ((j : ℕ) + 1))).symm
      · rw [← Finset.sum_coe_sort (Finset.univ \ I)]
        exact (Equiv.sum_comp eC.symm
          (fun i : (Finset.univ \ I : Finset (Fin (s + k))) => (x i.1) ^ ((j : ℕ) + 1))).symm
    have hbij : Set.BijOn toPair (Tsub I) T₀ := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have hxF := Finset.mem_filter.mp hx
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Fintype.mem_piFinset]; intro i; exact Fintype.mem_piFinset.mp hxF.1 _
        · intro i₁ i₂ h
          exact eI.symm.injective (Subtype.ext (hxF.2 (eI.symm i₁).2 (eI.symm i₂).2 h))
        · rw [Fintype.mem_piFinset]; intro i; exact Fintype.mem_piFinset.mp hxF.1 _
      · intro x₁ _ x₂ _ heq
        funext i
        by_cases hi : i ∈ I
        · simpa [toPair] using congrFun (congrArg Prod.fst heq) (eI ⟨i, hi⟩)
        · have hic : i ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
          simpa [toPair] using congrFun (congrArg Prod.snd heq) (eC ⟨i, hic⟩)
      · intro uv huv
        rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
        have huF := Finset.mem_filter.mp hu
        set x : Fin (s + k) → ℤ := fun i =>
          if hi : i ∈ I then uv.1 (eI ⟨i, hi⟩)
          else uv.2 (eC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)
        refine ⟨x, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Fintype.mem_piFinset]; intro i
          dsimp only [x]; split_ifs with hi
          · exact Fintype.mem_piFinset.mp huF.1 _
          · exact Fintype.mem_piFinset.mp hv _
        · intro i₁ hi₁ i₂ hi₂ h
          have hi1' : i₁ ∈ I := hi₁
          have hi2' : i₂ ∈ I := hi₂
          dsimp only [x] at h
          simp only [hi1', hi2', ↓reduceDIte] at h
          exact congrArg Subtype.val (eI.injective (huF.2 h))
        · apply Prod.ext <;> funext i
          · dsimp only [toPair, x]; simp only [(eI.symm i).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
          · dsimp only [toPair, x]
            have hnot : (eC.symm i).1 ∉ I := (Finset.mem_sdiff.mp (eC.symm i).2).2
            simp only [hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    refine Finset.card_bij (fun xy _ => (toPair xy.1, toPair xy.2)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      rw [Finset.mem_filter, Finset.mem_product] at hxy ⊢
      refine ⟨⟨hbij.mapsTo hxy.1.1, hbij.mapsTo hxy.1.2⟩, funext fun j => ?_⟩
      rw [← hpow_split x j, ← hpow_split y j]; exact congrFun hxy.2 j
    · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
      rw [Finset.mem_filter, Finset.mem_product] at h1 h2
      exact Prod.ext (hbij.injOn h1.1.1 h2.1.1 (congrArg Prod.fst heq))
        (hbij.injOn h1.1.2 h2.1.2 (congrArg Prod.snd heq))
    · intro ⟨u, v⟩ huv
      rw [Finset.mem_filter, Finset.mem_product] at huv
      rcases hbij.surjOn huv.1.1 with ⟨x, hx, rfl⟩
      rcases hbij.surjOn huv.1.2 with ⟨y, hy, rfl⟩
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, funext fun j => ?_⟩, rfl⟩
      rw [hpow_split x j, hpow_split y j]; exact congrFun huv.2 j
  have hCS_phys : ((T₁ ×ˢ T₁).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card ≤
      ((s + k).choose k) ^ 2 *
      ((T₀ ×ˢ T₀).filter (fun p12 =>
        (fun j : Fin k => powerSumVec k p12.1.1 j + powerSumVec k p12.1.2 j) =
        (fun j : Fin k => powerSumVec k p12.2.1 j + powerSumVec k p12.2.2 j))).card := by
    set V := All.image (powerSumVec k)
    have hrep_eq : ∀ S : Finset (Fin (s + k) → ℤ), S ⊆ All →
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
    rw [hrep_eq T₁ (Finset.filter_subset _ _)]
    have hpt : ∀ v ∈ V, (T₁.filter (fun x => powerSumVec k x = v)).card ^ 2 ≤
        Ksets.card * ∑ I ∈ Ksets, ((Tsub I).filter (fun x => powerSumVec k x = v)).card ^ 2 := by
      intro v _
      have hsub : T₁.filter (fun x => powerSumVec k x = v) ⊆
          Ksets.biUnion (fun I => (Tsub I).filter (fun x => powerSumVec k x = v)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases Finset.mem_biUnion.mp (hcover hx.1) with ⟨I, hI, hxI⟩
        exact Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_filter.mpr ⟨hxI, hx.2⟩⟩
      have hle1 : (T₁.filter (fun x => powerSumVec k x = v)).card ≤
          ∑ I ∈ Ksets, ((Tsub I).filter (fun x => powerSumVec k x = v)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hsq : ((T₁.filter (fun x => powerSumVec k x = v)).card : ℝ) ^ 2 ≤
          (Ksets.card : ℝ) * ∑ I ∈ Ksets, (((Tsub I).filter (fun x => powerSumVec k x = v)).card : ℝ) ^ 2 := by
        have hcs := real_sq_sum_le_card_mul_sum_sq Ksets
          (fun I => (((Tsub I).filter (fun x => powerSumVec k x = v)).card : ℝ))
          (fun _ _ => Nat.cast_nonneg _)
        have hleR : ((T₁.filter (fun x => powerSumVec k x = v)).card : ℝ) ≤
            ∑ I ∈ Ksets, (((Tsub I).filter (fun x => powerSumVec k x = v)).card : ℝ) := by
          exact_mod_cast hle1
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hleR 2).trans hcs
      exact_mod_cast hsq
    calc ∑ v ∈ V, (T₁.filter (fun x => powerSumVec k x = v)).card ^ 2
        ≤ ∑ v ∈ V, Ksets.card * ∑ I ∈ Ksets, ((Tsub I).filter (fun x => powerSumVec k x = v)).card ^ 2 :=
          Finset.sum_le_sum hpt
      _ = Ksets.card * ∑ I ∈ Ksets, ∑ v ∈ V, ((Tsub I).filter (fun x => powerSumVec k x = v)).card ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = Ksets.card * ∑ I ∈ Ksets, ((Tsub I ×ˢ Tsub I).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card := by
          congr 1; refine Finset.sum_congr rfl fun I _ => (hrep_eq (Tsub I) (Finset.filter_subset _ _)).symm
      _ = Ksets.card * ∑ _I ∈ Ksets, ((T₀ ×ˢ T₀).filter (fun p12 =>
            (fun j : Fin k => powerSumVec k p12.1.1 j + powerSumVec k p12.1.2 j) =
            (fun j : Fin k => powerSumVec k p12.2.1 j + powerSumVec k p12.2.2 j))).card := by
          congr 1; exact Finset.sum_congr rfl hsymm
      _ = ((s + k).choose k) ^ 2 * _ := by rw [Finset.sum_const, smul_eq_mul, hKcard]; ring
  have hT0_le : ((T₀ ×ˢ T₀).filter (fun p12 =>
      (fun j : Fin k => powerSumVec k p12.1.1 j + powerSumVec k p12.1.2 j) =
      (fun j : Fin k => powerSumVec k p12.2.1 j + powerSumVec k p12.2.2 j))).card ≤
      k.factorial * p ^ (2 * s + k * (k - 1) / 2) * P ^ k * vmvtCount s k (P / p + 1) := by
    set φ : (Fin k → ℤ) × (Fin s → ℤ) → Fin k → ℤ :=
      fun xu j => powerSumVec k xu.1 j + powerSumVec k xu.2 j
    have hM_bound : ∀ xu₁ ∈ T₀, ∀ xu₂ ∈ T₀, ∀ j : Fin k, |φ xu₁ j - φ xu₂ j| < (M : ℤ) := by
      intro xu₁ h1 xu₂ h2 j
      have hb1x := powerSumVec_mem_Icc_of_mem_Icc (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1 j
      have hb1u := powerSumVec_mem_Icc_of_mem_Icc (Finset.mem_product.mp h1).2 j
      have hb2x := powerSumVec_mem_Icc_of_mem_Icc (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).1 j
      have hb2u := powerSumVec_mem_Icc_of_mem_Icc (Finset.mem_product.mp h2).2 j
      have hpow : (P : ℤ) ^ ((j : ℕ) + 1) ≤ (P : ℤ) ^ k :=
        pow_le_pow_right₀ (by exact_mod_cast hP) (by omega)
      dsimp only [φ, M]; rw [abs_lt]; push_cast
      constructor <;> nlinarith
    have hF0 := finite_fourier_sum_sq (M := M) T₀ φ hM_bound
    set Fdist : (Fin k → ZMod M) → ℂ := fun α =>
      ∑ x ∈ Udist, ∏ j : Fin k, eZMod M (α j * (powerSumVec k x j : ZMod M))
    set F1 : Finset ℤ → (Fin k → ZMod M) → ℂ := fun B α =>
      ∑ z ∈ B, ∏ j : Fin k, eZMod M (α j * ((z ^ ((j : ℕ) + 1) : ℤ) : ZMod M))
    have hprod_split : ∀ (B : Finset ℤ) (α : Fin k → ZMod M),
        ∑ xu ∈ Udist ×ˢ Fintype.piFinset (fun _ : Fin s => B),
          ∏ j : Fin k, eZMod M (α j * (φ xu j : ZMod M)) =
          Fdist α * (F1 B α) ^ s := by
      intro B α
      rw [Finset.sum_product]
      have hinner : ∀ x ∈ Udist,
          ∑ u ∈ Fintype.piFinset (fun _ : Fin s => B),
            ∏ j : Fin k, eZMod M (α j * (φ (x, u) j : ZMod M)) =
            (∏ j : Fin k, eZMod M (α j * (powerSumVec k x j : ZMod M))) * (F1 B α) ^ s := by
        intro x _
        have hfac : ∀ u : Fin s → ℤ,
            ∏ j : Fin k, eZMod M (α j * (φ (x, u) j : ZMod M)) =
            (∏ j : Fin k, eZMod M (α j * (powerSumVec k x j : ZMod M))) *
            ∏ i : Fin s, ∏ j : Fin k, eZMod M (α j * (((u i) ^ ((j : ℕ) + 1) : ℤ) : ZMod M)) := by
          intro u
          rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← eZMod_finset_sum, ← eZMod_add]
          congr 1; dsimp only [φ, powerSumVec]; rw [Int.cast_add, mul_add]
          congr 1; rw [Int.cast_sum, Finset.mul_sum]
        simp_rw [hfac, ← Finset.mul_sum]
        congr 1
        rw [piFinset_sum_prod_fin (fun _ : Fin s => B)
          (fun _ z => ∏ j : Fin k, eZMod M (α j * ((z ^ ((j : ℕ) + 1) : ℤ) : ZMod M)))]
        simp [F1]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    set Aa : ZMod p → Finset ℤ := fun a => A.filter (fun z : ℤ => (z : ZMod p) = a)
    have hF1_split : ∀ α, F1 A α = ∑ a : ZMod p, F1 (Aa a) α := fun α => by
      unfold F1
      rw [← Finset.sum_biUnion]
      · congr 1; ext z; simp only [Aa, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun hz => ⟨(z : ZMod p), hz, rfl⟩, fun ⟨_, hz, _⟩ => hz⟩
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro z h1 h2; simp only [Aa, Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    have hholder : ∀ α, ‖Fdist α * (F1 A α) ^ s‖ ^ 2 ≤
        (p : ℝ) ^ (2 * s - 1) * ∑ a : ZMod p, ‖Fdist α * (F1 (Aa a) α) ^ s‖ ^ 2 := by
      intro α
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm s 2, hF1_split α]
      have hh := norm_sum_pow_le (Finset.univ : Finset (ZMod p)) (fun a => F1 (Aa a) α) (by omega : 1 ≤ 2 * s)
      rw [Finset.card_univ, ZMod.card] at hh
      have hmul := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖Fdist α‖)
      rw [mul_left_comm, Finset.mul_sum] at hmul
      refine hmul.trans (le_of_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm s 2]
    have hR : (((T₀ ×ˢ T₀).filter (fun p12 => φ p12.1 = φ p12.2)).card : ℝ) ≤
        (p : ℝ) ^ (2 * s - 1) * ∑ a : ZMod p,
          ((((Udist ×ˢ Fintype.piFinset (fun _ : Fin s => Aa a)) ×ˢ
            (Udist ×ˢ Fintype.piFinset (fun _ : Fin s => Aa a))).filter
            (fun p12 => φ p12.1 = φ p12.2)).card : ℝ) := by
      rw [hF0]
      have hstep : (1 / (M : ℝ) ^ k) * ∑ α : Fin k → ZMod M,
            ‖∑ xu ∈ T₀, ∏ j : Fin k, eZMod M (α j * (φ xu j : ZMod M))‖ ^ 2 ≤
          (p : ℝ) ^ (2 * s - 1) * ∑ a : ZMod p, (1 / (M : ℝ) ^ k) * ∑ α : Fin k → ZMod M,
            ‖Fdist α * (F1 (Aa a) α) ^ s‖ ^ 2 := by
        dsimp only [T₀, Vfull]
        simp_rw [hprod_split A]
        calc (1 / (M : ℝ) ^ k) * ∑ α : Fin k → ZMod M, ‖Fdist α * (F1 A α) ^ s‖ ^ 2
            ≤ (1 / (M : ℝ) ^ k) * ∑ α : Fin k → ZMod M,
                (p : ℝ) ^ (2 * s - 1) * ∑ a : ZMod p, ‖Fdist α * (F1 (Aa a) α) ^ s‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hholder α) (by positivity)
          _ = (p : ℝ) ^ (2 * s - 1) * ∑ a : ZMod p, (1 / (M : ℝ) ^ k) * ∑ α : Fin k → ZMod M,
                ‖Fdist α * (F1 (Aa a) α) ^ s‖ ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum, mul_left_comm]
      refine hstep.trans (le_of_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      have hFa := finite_fourier_sum_sq (M := M) (Udist ×ˢ Fintype.piFinset (fun _ : Fin s => Aa a)) φ
        (fun xu₁ h1 xu₂ h2 j => hM_bound xu₁
          (Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).1,
            Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp h1).2 i)).1⟩)
          xu₂
          (Finset.mem_product.mpr ⟨(Finset.mem_product.mp h2).1,
            Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp h2).2 i)).1⟩) j)
      rw [hFa]
      congr 1; refine Finset.sum_congr rfl fun α _ => by rw [hprod_split (Aa a) α]
    have hN : ((T₀ ×ˢ T₀).filter (fun p12 => φ p12.1 = φ p12.2)).card ≤
        p ^ (2 * s - 1) * ∑ a : ZMod p,
          (((Udist ×ˢ Fintype.piFinset (fun _ : Fin s => Aa a)) ×ˢ
            (Udist ×ˢ Fintype.piFinset (fun _ : Fin s => Aa a))).filter
            (fun p12 => φ p12.1 = φ p12.2)).card := by exact_mod_cast hR
    calc ((T₀ ×ˢ T₀).filter (fun p12 => φ p12.1 = φ p12.2)).card
        ≤ p ^ (2 * s - 1) * ∑ a : ZMod p,
            (k.factorial * p ^ (k * (k - 1) / 2) * P ^ k * vmvtCount s k (P / p + 1)) :=
          hN.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun a _ =>
            mixed_residue_class_count_le hk hpk hPpk a))
      _ = p ^ (2 * s - 1) * (p * (k.factorial * p ^ (k * (k - 1) / 2) * P ^ k * vmvtCount s k (P / p + 1))) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ZMod.card]
      _ = k.factorial * (p ^ (2 * s - 1) * p * p ^ (k * (k - 1) / 2)) * P ^ k * vmvtCount s k (P / p + 1) := by ring
      _ = k.factorial * p ^ (2 * s + k * (k - 1) / 2) * P ^ k * vmvtCount s k (P / p + 1) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * s), ← pow_add]
  calc ((T₁ ×ˢ T₁).filter (fun xy => powerSumVec k xy.1 = powerSumVec k xy.2)).card
      ≤ ((s + k).choose k) ^ 2 * _ := hCS_phys
    _ ≤ ((s + k).choose k) ^ 2 * (k.factorial * p ^ (2 * s + k * (k - 1) / 2) * P ^ k * vmvtCount s k (P / p + 1)) :=
        Nat.mul_le_mul_left _ hT0_le
    _ = ((s + k).choose k) ^ 2 * k.factorial * p ^ (2 * s + k * (k - 1) / 2) * P ^ k * vmvtCount s k (P / p + 1) := by
        ring

/-- Non-vacuity witness for `KaratsubaRegular`. -/
example :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let A := Finset.Icc (1 : ℤ) (4 : ℤ)
    let T₁ := (Fintype.piFinset (fun _ : Fin (1 + 2) => A)).filter
      (fun x : Fin (1 + 2) → ℤ => 2 ≤ (Finset.univ.image (fun i => (x i : ZMod 3))).card)
    ((T₁ ×ˢ T₁).filter (fun xy => powerSumVec 2 xy.1 = powerSumVec 2 xy.2)).card ≤
      ((1 + 2).choose 2) ^ 2 * Nat.factorial 2 * 3 ^ (2 * 1 + 2 * (2 - 1) / 2) *
        4 ^ 2 * vmvtCount 1 2 (4 / 3 + 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact karatsuba_regular_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end BallotBessel.NonPretentious
