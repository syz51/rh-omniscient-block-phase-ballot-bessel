/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteDecoupling.HermitianInterlacing
import BallotBessel.PilatteDecoupling.IharaBass
import BallotBessel.PilatteDecoupling.PrimeFactorMoments
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AM-GM Prime-Divisor Row-Sum Bounds & Typical-Vertex `D_{Y,u}, O_{Y,u}` (`Pilatte` Lemma 4.11)

Pure-Mathlib (`Bucket B = 0`) formalization of:
1. `typicalPrimeSet`: `I_typ := {n ∈ I : ω_P(n) ≤ 2 J' V}` (`Pilatte` Def. 4.9).
2. `sum_prod_indicator_add_inv_le` & `row_sum_abs_centeredWeight_le`: AM-GM prime-divisor row-sum
   bound `∑_{n ∈ I} |w_Y(m, n)| ≤ 2 * (ω_P(m) / J' + V)^{J'}`.
3. **Pilatte Lemma 4.11 (`pilatte_lemma_4_11`):** Uniform `5 * (3 V)^{J'}` Rayleigh operator-norm
   bound on `(D_{Y,u} - O_{Y,u})|_{I_typ}` for `|u| ≤ 1/2`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteDecoupling

open scoped BigOperators Classical Matrix
open Finset Matrix Real BallotBessel.PilatteWalks

noncomputable section

/-! ## Part 3: AM-GM Row-Sum Bound & `pilatte_lemma_4_11` -/

/-- Typical prime-factor subset `I_typ := {n ∈ I : ω_P(n) ≤ 2 * J' * V}` (`Pilatte` Def. 4.9). -/
def typicalPrimeSet {J' : ℕ} (P : Fin J' → Finset ℕ) (V : ℝ) (I : Finset ℤ) : Finset ℤ :=
  I.filter fun n => (omegaP P n : ℝ) ≤ 2 * (J' : ℝ) * V

/-- **AM-GM Prime-Divisor Row-Sum Inequality (`Pilatte` §§3.2 & 4.3):**
For any `PrimeFamily P H₀ H V` with `1 ≤ J'` and any integer `m`:
`∑_{d ∈ D} ∏_{k} (1_{p_k ∣ m} + 1/p_k) ≤ (ω_P(m) / J' + V)^{J'}`. -/
theorem sum_prod_indicator_add_inv_le {J' : ℕ} (hJ' : 1 ≤ J')
    {P : Fin J' → Finset ℕ} {H₀ H V : ℝ} (hP : PrimeFamily P H₀ H V) (m : ℤ) :
    ∑ d ∈ primeProducts P,
      ∏ k : Fin J', ((if (dPrime P (d : ℤ) k : ℤ) ∣ m then (1 : ℝ) else 0) +
        1 / (dPrime P (d : ℤ) k : ℝ)) ≤
      ((omegaP P m : ℝ) / (J' : ℝ) + V) ^ J' := by
  -- Bijection `f ∈ piFinset P ↔ d = ∏ k, f k ∈ primeProducts P`
  have hbij : ∑ d ∈ primeProducts P,
        ∏ k : Fin J', ((if (dPrime P (d : ℤ) k : ℤ) ∣ m then (1 : ℝ) else 0) +
          1 / (dPrime P (d : ℤ) k : ℝ)) =
      ∑ f ∈ Fintype.piFinset P,
        ∏ k : Fin J', ((if (f k : ℤ) ∣ m then (1 : ℝ) else 0) + 1 / (f k : ℝ)) := by
    refine (Finset.sum_bij (fun f _ => ∏ k : Fin J', f k) ?_ ?_ ?_ ?_).symm
    · intro f hf; exact mem_primeProducts_iff.mpr ⟨f, Fintype.mem_piFinset.mp hf, rfl⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      have hd : ((∏ k : Fin J', f₁ k : ℕ) : ℤ) ∈ signedPrimeProducts P := by
        rw [mem_signedPrimeProducts_iff, Int.natAbs_natCast]
        exact mem_primeProducts_iff.mpr ⟨f₁, Fintype.mem_piFinset.mp hf₁, rfl⟩
      funext k
      have h1 := (prime_dvd_natAbs_unique hP hd k).2.2 (f₁ k) (Fintype.mem_piFinset.mp hf₁ k)
        (by rw [Int.natAbs_natCast]; exact Finset.dvd_prod_of_mem f₁ (Finset.mem_univ k))
      have h2 := (prime_dvd_natAbs_unique hP hd k).2.2 (f₂ k) (Fintype.mem_piFinset.mp hf₂ k)
        (by rw [Int.natAbs_natCast, heq]; exact Finset.dvd_prod_of_mem f₂ (Finset.mem_univ k))
      exact h1.trans h2.symm
    · intro d hd
      obtain ⟨f, hf, rfl⟩ := mem_primeProducts_iff.mp hd
      exact ⟨f, Fintype.mem_piFinset.mpr hf, rfl⟩
    · intro f hf
      have hd : ((∏ k : Fin J', f k : ℕ) : ℤ) ∈ signedPrimeProducts P := by
        rw [mem_signedPrimeProducts_iff, Int.natAbs_natCast]
        exact mem_primeProducts_iff.mpr ⟨f, Fintype.mem_piFinset.mp hf, rfl⟩
      refine Finset.prod_congr rfl fun k _ => ?_
      have hfk : f k = dPrime P ((∏ j : Fin J', f j : ℕ) : ℤ) k :=
        (prime_dvd_natAbs_unique hP hd k).2.2 (f k) (Fintype.mem_piFinset.mp hf k)
          (by rw [Int.natAbs_natCast]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ k))
      rw [hfk]
  rw [hbij, ← Finset.prod_univ_sum P (fun _ p => (if (p : ℤ) ∣ m then (1 : ℝ) else 0) + 1 / (p : ℝ))]
  let a : Fin J' → ℝ := fun k =>
    ∑ p ∈ P k, ((if (p : ℤ) ∣ m then (1 : ℝ) else 0) + 1 / (p : ℝ))
  have ha_nn : ∀ k, 0 ≤ a k := fun k => Finset.sum_nonneg fun p _ => by positivity
  have hsum_a : ∑ k : Fin J', a k ≤ (omegaP P m : ℝ) + (J' : ℝ) * V := by
    have hsplit : ∀ k : Fin J', a k = (omegaSet (P k) m : ℝ) + ∑ p ∈ P k, (1 : ℝ) / (p : ℝ) := fun k => by
      dsimp only [a]; rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hω_eq : (∑ k : Fin J', (omegaSet (P k) m : ℝ)) = (omegaP P m : ℝ) := by
      have hnat : (∑ k : Fin J', omegaSet (P k) m) = omegaP P m := by
        unfold omegaP omegaSet primeUnion
        rw [Finset.filter_biUnion, Finset.card_biUnion]
        intro i _ j _ hne
        exact (hP.2.1 i j hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      exact_mod_cast hnat
    have hV_le : (∑ k : Fin J', ∑ p ∈ P k, (1 : ℝ) / (p : ℝ)) ≤ (J' : ℝ) * V := by
      calc _ ≤ ∑ _k : Fin J', V := Finset.sum_le_sum fun k _ => hP.2.2 k
        _ = (J' : ℝ) * V := by simp
    linarith
  -- AM-GM via `Real.geom_mean_le_arith_mean_weighted` with uniform weights `1 / J'`
  have hJ'_pos : (0 : ℝ) < (J' : ℝ) := by positivity
  have hJ'_ne : (J' : ℝ) ≠ 0 := hJ'_pos.ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin J' => (1 : ℝ) / (J' : ℝ)) a
    (fun _ _ => by positivity)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact mul_one_div_cancel hJ'_ne)
    (fun k _ => ha_nn k)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (ha_nn k) _) hamgm J'
  have hlhs_eq : (∏ k : Fin J', a k ^ ((1 : ℝ) / (J' : ℝ))) ^ J' = ∏ k : Fin J', a k := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha_nn k), one_div_mul_cancel hJ'_ne, Real.rpow_one]
  rw [hlhs_eq] at hpow
  have hrhs_le : (∑ k : Fin J', (1 : ℝ) / (J' : ℝ) * a k) ≤ (omegaP P m : ℝ) / (J' : ℝ) + V := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
    calc (∑ k : Fin J', a k) / (J' : ℝ)
        ≤ ((omegaP P m : ℝ) + (J' : ℝ) * V) / (J' : ℝ) :=
          div_le_div_of_nonneg_right hsum_a hJ'_pos.le
      _ = (omegaP P m : ℝ) / (J' : ℝ) + V := by field_simp [hJ'_ne]
  exact hpow.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (ha_nn k))
    hrhs_le J')

/-- Row `ℓ¹` sum bound for `centeredWeight c P Y I`:
`∑ n ∈ I, |centeredWeight c P Y I m n| ≤ 2 * (ω_P(m) / J' + V)^{J'}`. -/
theorem row_sum_abs_centeredWeight_le {J' : ℕ} (hJ' : 1 ≤ J')
    {P : Fin J' → Finset ℕ} {H₀ H V : ℝ} (hP : PrimeFamily P H₀ H V)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1) (Y : Set ℤ) (I : Finset ℤ) (m : ℤ) :
    ∑ n ∈ I, |centeredWeight c P Y I m n| ≤ 2 * ((omegaP P m : ℝ) / (J' : ℝ) + V) ^ J' := by
  let F : ℕ → ℝ := fun d =>
    ∏ k : Fin J', ((if (dPrime P (d : ℤ) k : ℤ) ∣ m then (1 : ℝ) else 0) +
      1 / (dPrime P (d : ℤ) k : ℝ))
  have hF_nn : ∀ d, 0 ≤ F d := fun d => Finset.prod_nonneg fun k _ => by positivity
  -- Split `n ∈ I` with `(m - n).natAbs ∈ primeProducts P` into `n = m + d` and `n = m - d`
  have hpt : ∀ n ∈ I, |centeredWeight c P Y I m n| ≤
      if (m - n).natAbs ∈ primeProducts P then F (m - n).natAbs else 0 := by
    intro n _
    unfold centeredWeight
    split_ifs with h1 h2
    · rw [abs_mul, Finset.abs_prod]
      have hprod_le : ∏ k : Fin J', |centeredFactor (dPrime P (n - m) k) (min m n)| ≤
          F (m - n).natAbs := by
        dsimp only [F]
        gcongr with k _
        have hd : n - m ∈ signedPrimeProducts P := by
          rw [mem_signedPrimeProducts_iff, show (n - m).natAbs = (m - n).natAbs by
            rw [← Int.natAbs_neg, neg_sub]]
          exact h1.2.2.2.2
        have hp_eq : dPrime P (n - m) k = dPrime P ((m - n).natAbs : ℤ) k := by
          unfold dPrime
          simp only [Int.natAbs_natCast,
            show (n - m).natAbs = (m - n).natAbs by rw [← Int.natAbs_neg, neg_sub]]
        have hdvd : (dPrime P (n - m) k : ℤ) ∣ m - n :=
          Int.natCast_dvd.mpr (by
            rw [show (m - n).natAbs = (n - m).natAbs by rw [← Int.natAbs_neg, neg_sub]]
            exact (prime_dvd_natAbs_unique hP hd k).2.1)
        have hcf_eq : centeredFactor (dPrime P (n - m) k) (min m n) =
            centeredFactor (dPrime P (n - m) k) m := by
          rcases le_total m n with hle | hle
          · rw [min_eq_left hle]
          · rw [min_eq_right hle]; exact (centeredFactor_eq_of_dvd_sub hdvd).symm
        rw [hcf_eq, hp_eq]
        unfold centeredFactor
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (by split_ifs <;> norm_num), abs_of_nonneg (by positivity)])
      calc |c (m - n).natAbs| * ∏ k : Fin J', |centeredFactor (dPrime P (n - m) k) (min m n)|
          ≤ 1 * F (m - n).natAbs :=
            mul_le_mul (hc _) hprod_le (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
        _ = F (m - n).natAbs := one_mul _
    · exfalso; exact h2 h1.2.2.2.2
    · rw [abs_zero]; exact hF_nn _
    · simp
  have hsum_le : ∑ n ∈ I, |centeredWeight c P Y I m n| ≤
      ∑ n ∈ I.filter (fun n => (m - n).natAbs ∈ primeProducts P), F (m - n).natAbs := by
    calc _ ≤ ∑ n ∈ I, (if (m - n).natAbs ∈ primeProducts P then F (m - n).natAbs else 0) :=
          Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfiber : ∑ n ∈ I.filter (fun n => (m - n).natAbs ∈ primeProducts P), F (m - n).natAbs ≤
      2 * ∑ d ∈ primeProducts P, F d := by
    rw [Finset.mul_sum]
    have hmap : ∀ n ∈ I.filter (fun n => (m - n).natAbs ∈ primeProducts P),
        (m - n).natAbs ∈ primeProducts P := fun n hn => (Finset.mem_filter.mp hn).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℤ => (m - n).natAbs) hmap]
    refine Finset.sum_le_sum fun d _ => ?_
    have hsub : ((I.filter (fun n => (m - n).natAbs ∈ primeProducts P)).filter
        (fun n => (m - n).natAbs = d)) ⊆ ({m + (d : ℤ), m - (d : ℤ)} : Finset ℤ) := by
      intro n hn
      have hd_eq : (m - n).natAbs = d := (Finset.mem_filter.mp hn).2
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq (m - n) with hpos | hneg
      · right; rw [← hd_eq]; linarith
      · left; rw [← hd_eq]; linarith
    calc ∑ n ∈ (I.filter (fun n => (m - n).natAbs ∈ primeProducts P)).filter
            (fun n => (m - n).natAbs = d), F (m - n).natAbs
        = ∑ _n ∈ (I.filter (fun n => (m - n).natAbs ∈ primeProducts P)).filter
            (fun n => (m - n).natAbs = d), F d :=
          Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
      _ = (((I.filter (fun n => (m - n).natAbs ∈ primeProducts P)).filter
            (fun n => (m - n).natAbs = d)).card : ℝ) * F d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (({m + (d : ℤ), m - (d : ℤ)} : Finset ℤ).card : ℝ) * F d :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (hF_nn d)
      _ ≤ 2 * F d := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_two) (hF_nn d)
  exact hsum_le.trans (hfiber.trans
    (mul_le_mul_of_nonneg_left (sum_prod_indicator_add_inv_le hJ' hP m) zero_le_two))

/-- **Pilatte Lemma 4.11 (`pilatte_lemma_4_11`):**
For `|u| ≤ 1/2`, the restricted perturbation operator `(D_{Y,u} - O_{Y,u})|_{I_typ}` satisfies
`|v ⬝ᵥ ((D_{Y,u} - O_{Y,u})|_{I_typ} *ᵥ v)| ≤ 5 * (3 * V)^{J'} * (v ⬝ᵥ v)`. -/
theorem pilatte_lemma_4_11 {J' : ℕ} (hJ' : 1 ≤ J')
    {P : Fin J' → Finset ℕ} {H₀ H V : ℝ} (hP : PrimeFamily P H₀ H V)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1) (Y : Set ℤ) (I : Finset ℤ)
    {u : ℝ} (hu : |u| ≤ 1 / 2) :
    let w := centeredWeight c P Y I
    let Ityp := typicalPrimeSet P V I
    let inc : {x // x ∈ Ityp} → {x // x ∈ I} := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
    let M := (iharaD I w u - iharaO I w u).submatrix inc inc
    ∀ v : {x // x ∈ Ityp} → ℝ, |v ⬝ᵥ (M *ᵥ v)| ≤ 5 * (3 * V) ^ J' * (v ⬝ᵥ v) := by
  intro w Ityp inc M v
  have hV_nn : 0 ≤ V := (Finset.sum_nonneg fun p _ => by positivity).trans (hP.2.2 ⟨0, by omega⟩)
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs u, abs_nonneg u]
  have hrow_typ : ∀ x : {x // x ∈ Ityp}, ∑ n ∈ I, |w x.1 n| ≤ 2 * (3 * V) ^ J' := fun x => by
    have h1 := row_sum_abs_centeredWeight_le hJ' hP hc Y I x.1
    have hxω : (omegaP P x.1 : ℝ) ≤ 2 * (J' : ℝ) * V := (Finset.mem_filter.mp x.2).2
    have hJ'_pos : (0 : ℝ) < (J' : ℝ) := by positivity
    have hbase : (omegaP P x.1 : ℝ) / (J' : ℝ) + V ≤ 3 * V := by
      have : (omegaP P x.1 : ℝ) / (J' : ℝ) ≤ 2 * V := by rw [div_le_iff₀ hJ'_pos]; linarith
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbase J') zero_le_two)
  have hden_ge : ∀ x y : ℤ, (3 / 4 : ℝ) ≤ 1 - u ^ 2 * w x y ^ 2 := fun x y => by
    have hw := abs_centeredWeight_le_one hc hP Y I x y
    have hw2 : w x y ^ 2 ≤ 1 := by nlinarith [sq_abs (w x y), abs_nonneg (w x y)]
    nlinarith [sq_nonneg u, sq_nonneg (w x y)]
  have hrow_M : ∀ x : {x // x ∈ Ityp}, ∑ y : {x // x ∈ Ityp}, |M x y| ≤ 5 * (3 * V) ^ J' := by
    intro x
    have hD_le : |iharaD I w u (inc x) (inc x)| ≤ (4 / 3 : ℝ) * ∑ n ∈ I, |w x.1 n| := by
      simp only [iharaD, ↓reduceIte]
      calc |∑ z ∈ I, w x.1 z ^ 2 / (1 - u ^ 2 * w x.1 z ^ 2)|
          ≤ ∑ z ∈ I, |w x.1 z ^ 2 / (1 - u ^ 2 * w x.1 z ^ 2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ I, (4 / 3 : ℝ) * |w x.1 z| := Finset.sum_le_sum fun z _ => by
            have hd := hden_ge x.1 z
            have hw := abs_centeredWeight_le_one hc hP Y I x.1 z
            rw [abs_div, abs_of_pos (by linarith : 0 < 1 - u ^ 2 * w x.1 z ^ 2), div_le_iff₀ (by linarith)]
            rw [abs_pow]; nlinarith [abs_nonneg (w x.1 z)]
        _ = (4 / 3 : ℝ) * ∑ z ∈ I, |w x.1 z| := (Finset.mul_sum _ _ _).symm
    have hO_le : ∑ y : {x // x ∈ Ityp}, |iharaO I w u (inc x) (inc y)| ≤
        (2 / 3 : ℝ) * ∑ n ∈ I, |w x.1 n| := by
      calc ∑ y : {x // x ∈ Ityp}, |iharaO I w u (inc x) (inc y)|
          ≤ ∑ y : {x // x ∈ Ityp}, (2 / 3 : ℝ) * |w x.1 y.1| := Finset.sum_le_sum fun y _ => by
            simp only [iharaO]
            have hd := hden_ge x.1 y.1
            have hw := abs_centeredWeight_le_one hc hP Y I x.1 y.1
            rw [abs_div, abs_of_pos (by linarith : 0 < 1 - u ^ 2 * w x.1 y.1 ^ 2),
              div_le_iff₀ (by linarith), abs_mul, abs_pow]
            have hw3 : |w x.1 y.1| ^ 3 ≤ |w x.1 y.1| := by
              nlinarith [sq_nonneg |w x.1 y.1|, abs_nonneg (w x.1 y.1)]
            have h1 : |u| * |w x.1 y.1| ^ 3 ≤ (1 / 2 : ℝ) * |w x.1 y.1| :=
              mul_le_mul hu hw3 (by positivity) (by norm_num)
            nlinarith [abs_nonneg (w x.1 y.1)]
        _ = (2 / 3 : ℝ) * ∑ y ∈ Ityp, |w x.1 y| := by
            rw [← Finset.mul_sum, Finset.sum_coe_sort Ityp (fun y => |w x.1 y|)]
        _ ≤ (2 / 3 : ℝ) * ∑ n ∈ I, |w x.1 n| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _) (by positivity)
    calc ∑ y : {x // x ∈ Ityp}, |M x y|
        ≤ ∑ y : {x // x ∈ Ityp}, (|iharaD I w u (inc x) (inc y)| + |iharaO I w u (inc x) (inc y)|) :=
          Finset.sum_le_sum fun y _ => by simpa [M, Matrix.submatrix_apply] using abs_sub _ _
      _ = (∑ y : {x // x ∈ Ityp}, |iharaD I w u (inc x) (inc y)|) +
          (∑ y : {x // x ∈ Ityp}, |iharaO I w u (inc x) (inc y)|) := Finset.sum_add_distrib
      _ = |iharaD I w u (inc x) (inc x)| + ∑ y : {x // x ∈ Ityp}, |iharaO I w u (inc x) (inc y)| := by
          congr 1; rw [Finset.sum_eq_single x]
          · intro y _ hyx
            have hne : inc x ≠ inc y := fun h => hyx (Subtype.ext (congrArg (fun z : {z // z ∈ I} => z.1) h).symm)
            simp [iharaD, hne]
          · intro h; exact absurd (Finset.mem_univ x) h
      _ ≤ (4 / 3 : ℝ) * (∑ n ∈ I, |w x.1 n|) + (2 / 3 : ℝ) * (∑ n ∈ I, |w x.1 n|) := add_le_add hD_le hO_le
      _ = 2 * ∑ n ∈ I, |w x.1 n| := by ring
      _ ≤ 2 * (2 * (3 * V) ^ J') := mul_le_mul_of_nonneg_left (hrow_typ x) zero_le_two
      _ ≤ 5 * (3 * V) ^ J' := by nlinarith [pow_nonneg (show 0 ≤ 3 * V by linarith) J']
  have hM_symm : ∀ x y, M x y = M y x := fun x y => by
    simp only [M, Matrix.submatrix_apply, Matrix.sub_apply, iharaD, iharaO, inc]
    by_cases h : x = y
    · subst h; rfl
    · have h1 : (⟨x.1, (Finset.mem_filter.mp x.2).1⟩ : {z // z ∈ I}) ≠ ⟨y.1, (Finset.mem_filter.mp y.2).1⟩ :=
        fun heq => h (Subtype.ext (congrArg (fun z : {z // z ∈ I} => z.1) heq))
      rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]
      have hws : w x.1 y.1 = w y.1 x.1 := centeredWeight_symm c P Y I x.1 y.1
      rw [hws]
  have hcol_M : ∀ y : {x // x ∈ Ityp}, ∑ x : {x // x ∈ Ityp}, |M x y| ≤ 5 * (3 * V) ^ J' := fun y => by
    simpa only [hM_symm] using hrow_M y
  exact l1_linf_rayleigh_bound M (by positivity) hrow_M hcol_M v
/-- Concrete non-vacuity witness for `sum_prod_indicator_add_inv_le` on `P = {3}`, `m = 6`. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3}
    ∑ d ∈ primeProducts P,
      ∏ k : Fin 1, ((if (dPrime P (d : ℤ) k : ℤ) ∣ (6 : ℤ) then (1 : ℝ) else 0) +
        1 / (dPrime P (d : ℤ) k : ℝ)) ≤
      ((omegaP P (6 : ℤ) : ℝ) / (1 : ℝ) + (1 : ℝ)) ^ 1 := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3} : Finset ℕ)) 2 5 1 :=
    ⟨fun _ p hp => by simp at hp; subst hp; exact ⟨by decide, by norm_num, by norm_num⟩,
     fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
     fun _ => by simp; norm_num⟩
  exact sum_prod_indicator_add_inv_le le_rfl hP 6

end

end BallotBessel.PilatteDecoupling
