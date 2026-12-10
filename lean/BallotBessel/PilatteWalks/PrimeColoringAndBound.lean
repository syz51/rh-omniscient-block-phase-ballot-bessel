/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.PrimeFamily
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal AP Bound, Prime-Equality Colorings, and Pilatte Lemma 8.8

This file formalizes:
1. `sum_inv_cong_le` (Pilatte Eq. (58)): reciprocal sum bound `(2 + log H) / H₀` for integers
   in `(H₀, H)` lying in a single residue class modulo `q > H₀`.
2. `dStarSet`, `primeColoring`, `colorPrime`, `restrictColorMap`, and `sum_prod_inv_colorMaps_le`:
   finite coloring infrastructure for prime-equality partitions of `Fin R × Fin J'`.
3. **Pilatte Lemma 8.8** (`pilatte_lemma_8_8`): weighted sum over all tuples `d ∈ (±D)^R`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators
open Finset

noncomputable section

/-! ### 1. Reciprocal sum over a single residue class in `(H₀, H)` (Pilatte Eq. (58)) -/

/-- Harmonic upper bound `∑_{k=0}^{M} 1/(k + 1) ≤ 1 + log (M + 1)`. -/
lemma harmonic_sum_le_one_add_log (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), (1 / ((k + 1 : ℕ) : ℝ)) ≤ 1 + Real.log ((M + 1 : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2 : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((m + 1 + 1 : ℕ) : ℝ) ≤
        Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      have hratio : 0 < ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) := div_pos hm1 hm2
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div hm1.ne' hm2.ne'] at hlog
      have hsub : ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) - 1 =
          -(1 / ((m + 1 + 1 : ℕ) : ℝ)) := by
        field_simp; push_cast; ring
      linarith
    linarith

/-- **Pilatte Eq. (58):** If `S : Finset ℕ` lies in `(H₀, H)` (`1 ≤ H₀`, `1 ≤ H`), `q : ℕ` satisfies
`H₀ < q`, and all elements of `S` are congruent modulo `q`, then
`∑_{p ∈ S} 1 / p ≤ (2 + Real.log H) / H₀`. -/
theorem sum_inv_cong_le {S : Finset ℕ} {H₀ H : ℝ} {q : ℕ}
    (hH₀ : 1 ≤ H₀) (hH : 1 ≤ H) (hq : H₀ < (q : ℝ))
    (hS_range : ∀ p ∈ S, H₀ < (p : ℝ) ∧ (p : ℝ) < H)
    (hS_cong : ∀ p₁ ∈ S, ∀ p₂ ∈ S, (q : ℤ) ∣ ((p₁ : ℤ) - (p₂ : ℤ))) :
    ∑ p ∈ S, (1 / (p : ℝ)) ≤ (2 + Real.log H) / H₀ := by
  have hH₀_pos : 0 < H₀ := by linarith
  by_cases hne : S.Nonempty
  · set m₀ := S.min' hne
    have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hne
    have hm₀_gt : H₀ < (m₀ : ℝ) := (hS_range m₀ hm₀_mem).1
    set M := Nat.floor H
    let idx : ℕ → ℕ := fun p => (p - m₀) / q
    have hidx_eq : ∀ p ∈ S, p = m₀ + idx p * q := by
      intro p hp
      have hle : m₀ ≤ p := Finset.min'_le S p hp
      have hdvdZ : (q : ℤ) ∣ ((p : ℤ) - (m₀ : ℤ)) := hS_cong p hp m₀ hm₀_mem
      have hdvdN : q ∣ (p - m₀) := by
        have hcast : ((p - m₀ : ℕ) : ℤ) = (p : ℤ) - (m₀ : ℤ) := Int.ofNat_sub hle
        rw [← hcast] at hdvdZ; exact Int.ofNat_dvd.mp hdvdZ
      have hmul : idx p * q = p - m₀ := Nat.div_mul_cancel hdvdN
      omega
    have hidx_mem : ∀ p ∈ S, idx p ∈ Finset.range (M + 1) := by
      intro p hp
      rw [Finset.mem_range]
      have hltH : (p : ℝ) < H := (hS_range p hp).2
      have hpeq := hidx_eq p hp
      have hkH : ((idx p : ℕ) : ℝ) < H := by
        have h1 : ((idx p : ℕ) : ℝ) * H₀ ≤ ((idx p : ℕ) : ℝ) * (q : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt hq) (Nat.cast_nonneg _)
        have h2 : ((idx p : ℕ) : ℝ) ≤ ((idx p : ℕ) : ℝ) * H₀ := by nlinarith
        have h3 : ((idx p : ℕ) : ℝ) * (q : ℝ) ≤ (p : ℝ) := by
          have : idx p * q ≤ p := by omega
          exact_mod_cast this
        linarith
      exact Nat.lt_succ_iff.mpr (Nat.le_floor (le_of_lt hkH))
    have hidx_inj : Set.InjOn idx S := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [hidx_eq p₁ hp₁, hidx_eq p₂ hp₂, heq]
    have hterm : ∀ p ∈ S, (1 / (p : ℝ)) ≤ (1 / H₀) * (1 / ((idx p + 1 : ℕ) : ℝ)) := by
      intro p hp
      have hpeq := hidx_eq p hp
      have hlow : H₀ * ((idx p + 1 : ℕ) : ℝ) < (p : ℝ) := by
        have hp_cast : (p : ℝ) = (m₀ : ℝ) + ((idx p : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hpeq
        rw [hp_cast]; push_cast
        have hmul : ((idx p : ℕ) : ℝ) * H₀ ≤ ((idx p : ℕ) : ℝ) * (q : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt hq) (Nat.cast_nonneg _)
        nlinarith
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (le_of_lt hlow)
    have hsum_img : ∑ p ∈ S, (1 / ((idx p + 1 : ℕ) : ℝ)) =
        ∑ k ∈ S.image idx, (1 / ((k + 1 : ℕ) : ℝ)) := by
      symm; exact Finset.sum_image (fun a ha b hb h => hidx_inj ha hb h)
    calc ∑ p ∈ S, (1 / (p : ℝ))
        ≤ ∑ p ∈ S, (1 / H₀) * (1 / ((idx p + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
      _ = (1 / H₀) * ∑ p ∈ S, (1 / ((idx p + 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
      _ = (1 / H₀) * ∑ k ∈ S.image idx, (1 / ((k + 1 : ℕ) : ℝ)) := by rw [hsum_img]
      _ ≤ (1 / H₀) * ∑ k ∈ Finset.range (M + 1), (1 / ((k + 1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk; exact hidx_mem p hp)
            (fun _ _ _ => by positivity)
      _ ≤ (1 / H₀) * (1 + Real.log ((M + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log M) (by positivity)
      _ ≤ (1 / H₀) * (2 + Real.log H) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hMle : (M : ℝ) ≤ H := Nat.floor_le (by linarith)
          have hM1 : ((M + 1 : ℕ) : ℝ) ≤ 2 * H := by push_cast; linarith
          have hlog : Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log (2 * H) :=
            Real.log_le_log (by positivity) hM1
          have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
            linarith
          rw [Real.log_mul (by norm_num) (by linarith)] at hlog
          linarith
      _ = (2 + Real.log H) / H₀ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hlog0 : 0 ≤ Real.log H := Real.log_nonneg hH
    positivity

/-! ### 2. Tuple prime support `dStarSet` and prime-equality colorings -/

/-- Set of all distinct primes `dPrime P (d i) j` dividing at least one coordinate of `d : Fin R → ℤ`. -/
def dStarSet {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ) : Finset ℕ :=
  Finset.univ.image (fun ij : Fin R × Fin J' => dPrime P (d ij.1) ij.2)

lemma dPrime_mem_dStarSet {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ)
    (i : Fin R) (j : Fin J') : dPrime P (d i) j ∈ dStarSet P d :=
  Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

lemma mem_dStarSet_iff_dvd {J' R : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {d : Fin R → ℤ} (hd : ∀ i, d i ∈ signedPrimeProducts P)
    (p : ℕ) :
    p ∈ dStarSet P d ↔ Nat.Prime p ∧ ∃ i : Fin R, p ∣ (d i).natAbs := by
  constructor
  · intro hp
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨dPrime_prime hP (hd i) j, i, (prime_dvd_natAbs_unique hP (hd i) j).2.1⟩
  · rintro ⟨hp, i, hdvd⟩
    obtain ⟨j, hj⟩ := (prime_dvd_signed_iff hP (hd i) hp).mp (Int.ofNat_dvd_left.mpr hdvd)
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, hj⟩

/-- Canonical coloring `Fin R × Fin J' → Fin (R * J')` recording the prime-equality partition of `d`:
each `(i, j)` maps to the least linear index `(i', j')` with `dPrime P (d i') j' = dPrime P (d i) j`. -/
def primeColoring {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ) :
    Fin R × Fin J' → Fin (R * J') := fun ij =>
  let S : Finset (Fin (R * J')) :=
    Finset.univ.filter fun k =>
      let ij' := finProdFinEquiv.symm k
      dPrime P (d ij'.1) ij'.2 = dPrime P (d ij.1) ij.2
  have hne : S.Nonempty := ⟨finProdFinEquiv ij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  S.min' hne

lemma primeColoring_eq_iff {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ)
    (a b : Fin R × Fin J') :
    primeColoring P d a = primeColoring P d b ↔
      dPrime P (d a.1) a.2 = dPrime P (d b.1) b.2 := by
  constructor
  · intro h
    let Sa : Finset (Fin (R * J')) := Finset.univ.filter fun k =>
      let ij' := finProdFinEquiv.symm k; dPrime P (d ij'.1) ij'.2 = dPrime P (d a.1) a.2
    let Sb : Finset (Fin (R * J')) := Finset.univ.filter fun k =>
      let ij' := finProdFinEquiv.symm k; dPrime P (d ij'.1) ij'.2 = dPrime P (d b.1) b.2
    have ha_mem : primeColoring P d a ∈ Sa := Finset.min'_mem Sa _
    have hb_mem : primeColoring P d b ∈ Sb := Finset.min'_mem Sb _
    have h1 := (Finset.mem_filter.mp ha_mem).2
    have h2 := (Finset.mem_filter.mp hb_mem).2
    rw [h] at h1
    exact h1.symm.trans h2
  · intro h
    unfold primeColoring
    have hset :
        (Finset.univ.filter fun k : Fin (R * J') =>
          let ij' := finProdFinEquiv.symm k; dPrime P (d ij'.1) ij'.2 = dPrime P (d a.1) a.2) =
        (Finset.univ.filter fun k : Fin (R * J') =>
          let ij' := finProdFinEquiv.symm k; dPrime P (d ij'.1) ij'.2 = dPrime P (d b.1) b.2) := by
      ext k; simp [h]
    simp only [hset]

/-- Canonical representative `(i, j)` for each active color `α ∈ image col univ`. -/
def colorRep {J' R : ℕ} (col : Fin R × Fin J' → Fin (R * J'))
    (α : Fin (R * J')) (hα : α ∈ Finset.univ.image col) : Fin R × Fin J' :=
  Classical.choose (Finset.mem_image.mp hα)

lemma colorRep_spec {J' R : ℕ} (col : Fin R × Fin J' → Fin (R * J'))
    {α : Fin (R * J')} (hα : α ∈ Finset.univ.image col) :
    col (colorRep col α hα) = α :=
  (Classical.choose_spec (Finset.mem_image.mp hα)).2

/-- Prime assigned to color `α` by a tuple `d` compatible with `col` (`0` for unused colors). -/
def colorPrime {J' R : ℕ} (P : Fin J' → Finset ℕ)
    (col : Fin R × Fin J' → Fin (R * J')) (d : Fin R → ℤ) (α : Fin (R * J')) : ℕ :=
  if hα : α ∈ Finset.univ.image col then
    let rep := colorRep col α hα
    dPrime P (d rep.1) rep.2
  else 0

/-- Block index `j(α) ∈ Fin J'` of an active color `α`. -/
def colorBlock {J' R : ℕ} (col : Fin R × Fin J' → Fin (R * J'))
    (α : Fin (R * J')) (hα : α ∈ Finset.univ.image col) : Fin J' :=
  (colorRep col α hα).2

lemma colorPrime_eq_dPrime {J' R : ℕ} (P : Fin J' → Finset ℕ)
    {col : Fin R × Fin J' → Fin (R * J')} {d : Fin R → ℤ}
    (hcol : primeColoring P d = col) (ij : Fin R × Fin J') :
    colorPrime P col d (col ij) = dPrime P (d ij.1) ij.2 := by
  have hmem : col ij ∈ Finset.univ.image col := Finset.mem_image.mpr ⟨ij, Finset.mem_univ _, rfl⟩
  unfold colorPrime
  rw [dite_eq_left hmem]
  have heq : primeColoring P d (colorRep col (col ij) hmem) = primeColoring P d ij := by
    rw [hcol]; exact colorRep_spec col hmem
  exact (primeColoring_eq_iff P d _ _).mp heq

lemma prod_dStarSet_eq_prod_colors {J' R : ℕ} (P : Fin J' → Finset ℕ)
    {col : Fin R × Fin J' → Fin (R * J')} {d : Fin R → ℤ}
    (hcol : primeColoring P d = col) :
    ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) =
      ∏ α ∈ Finset.univ.image col, (1 / (colorPrime P col d α : ℝ)) := by
  have himg : dStarSet P d = (Finset.univ.image col).image (colorPrime P col d) := by
    ext p; simp only [dStarSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ij, rfl⟩
      exact ⟨col ij, ⟨ij, rfl⟩, colorPrime_eq_dPrime P hcol ij⟩
    · rintro ⟨α, ⟨ij, rfl⟩, rfl⟩
      exact ⟨ij, (colorPrime_eq_dPrime P hcol ij).symm⟩
  rw [himg, Finset.prod_image]
  intro α₁ hα₁ α₂ hα₂ heq
  obtain ⟨ij₁, _, rfl⟩ := Finset.mem_image.mp hα₁
  obtain ⟨ij₂, _, rfl⟩ := Finset.mem_image.mp hα₂
  rw [colorPrime_eq_dPrime P hcol ij₁, colorPrime_eq_dPrime P hcol ij₂] at heq
  rw [← hcol]
  exact (primeColoring_eq_iff P d ij₁ ij₂).mpr heq

/-- Restrict a color-to-prime map to a subset `S` of colors (`0` outside `S`). -/
def restrictColorMap {M : ℕ} (S : Finset (Fin M)) (g : Fin M → ℕ) : Fin M → ℕ :=
  fun α => if α ∈ S then g α else 0

lemma restrictColorMap_eq_of_mem {M : ℕ} {S : Finset (Fin M)} {g : Fin M → ℕ}
    {α : Fin M} (hα : α ∈ S) : restrictColorMap S g α = g α :=
  ite_eq_left hα

/-- Sum of `∏_{α ∈ S} 1/g(α)` over any finite set of maps `G` with `g α ∈ P (block α)` on `S`
is bounded by `(max 1 V) ^ |S|`. -/
lemma sum_prod_inv_colorMaps_le {J' M : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) (S : Finset (Fin M)) (block : ∀ α ∈ S, Fin J')
    (G : Finset (Fin M → ℕ))
    (hG_supp : ∀ g ∈ G, ∀ α, α ∉ S → g α = 0)
    (hG_mem : ∀ g ∈ G, ∀ (α : Fin M) (hα : α ∈ S), g α ∈ P (block α hα)) :
    ∑ g ∈ G, ∏ α ∈ S, (1 / (g α : ℝ)) ≤ (max 1 V) ^ S.card := by
  classical
  let sSet : Fin M → Finset ℕ := fun α => if hα : α ∈ S then P (block α hα) else {0}
  let box : Finset (Fin M → ℕ) := Fintype.piFinset sSet
  have hG_sub : G ⊆ box := by
    intro g hg
    rw [Fintype.mem_piFinset]
    intro α
    simp only [sSet]
    by_cases hα : α ∈ S
    · rw [dite_eq_left hα]; exact hG_mem g hg α hα
    · rw [dite_eq_right hα]; simp [hG_supp g hg α hα]
  have hterm_nn : ∀ g ∈ box, 0 ≤ ∏ α ∈ S, (1 / (g α : ℝ)) := fun g _ =>
    Finset.prod_nonneg fun α _ => by positivity
  have hbox_eq : ∑ g ∈ box, ∏ α ∈ S, (1 / (g α : ℝ)) =
      ∏ α : Fin M, ∑ p ∈ sSet α, (if α ∈ S then 1 / (p : ℝ) else 1) := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext α; simp
  have hfac : ∀ α : Fin M,
      (∑ p ∈ sSet α, (if α ∈ S then 1 / (p : ℝ) else (1 : ℝ))) ≤
        if α ∈ S then max 1 V else 1 := by
    intro α
    by_cases hα : α ∈ S
    · simp only [sSet, dite_eq_left hα, ite_eq_left hα]
      exact le_trans (hP.2.2 (block α hα)) (le_max_right 1 V)
    · simp only [sSet, dite_eq_right hα, ite_eq_right hα, Finset.sum_singleton, le_refl]
  calc ∑ g ∈ G, ∏ α ∈ S, (1 / (g α : ℝ))
      ≤ ∑ g ∈ box, ∏ α ∈ S, (1 / (g α : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hG_sub (fun g hg _ => hterm_nn g hg)
    _ = ∏ α : Fin M, ∑ p ∈ sSet α, (if α ∈ S then 1 / (p : ℝ) else (1 : ℝ)) := hbox_eq
    _ ≤ ∏ α : Fin M, (if α ∈ S then max 1 V else (1 : ℝ)) := by
        gcongr with α _; exact hfac α
    _ = (max 1 V) ^ S.card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1; simp

/-! ### 3. Pilatte Lemma 8.8 -/

/-- **Pilatte Lemma 8.8:** Weighted sum over all tuples `d ∈ (±D)^R`:
`∑_{d ∈ (±D)^R} ∏_{p | d_1 ··· d_R} 1/p ≤ 2^R * (R * J')^(R * J') * (max 1 V)^(R * J')`. -/
theorem pilatte_lemma_8_8 {J' R : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin R => signedPrimeProducts P),
      ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ R * ((R * J' : ℕ) : ℝ) ^ (R * J') * (max 1 V) ^ (R * J') := by
  classical
  set U := Fintype.piFinset (fun _ : Fin R => signedPrimeProducts P)
  let key : (Fin R → ℤ) → (Fin R → Bool) × (Fin R × Fin J' → Fin (R * J')) :=
    fun d => (fun i => decide (0 ≤ d i), primeColoring P d)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := key) (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ k : (Fin R → Bool) × (Fin R × Fin J' → Fin (R * J')),
      ∑ d ∈ U.filter (fun d => key d = k), ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
        (max 1 V) ^ (R * J') := by
    intro ⟨σ, col⟩
    set F := U.filter (fun d => key d = (σ, col))
    set cls := Finset.univ.image col
    have hcls_card : cls.card ≤ R * J' := by
      calc cls.card ≤ (Finset.univ : Finset (Fin (R * J'))).card := Finset.card_le_univ _
        _ = R * J' := by simp
    have hinj : Set.InjOn (colorPrime P col) F := by
      intro d₁ hd₁ d₂ hd₂ heq
      have h1U := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd₁).1
      have h2U := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd₂).1
      have hk1 := (Finset.mem_filter.mp hd₁).2
      have hk2 := (Finset.mem_filter.mp hd₂).2
      have hσ1 : (fun i => decide (0 ≤ d₁ i)) = σ := congrArg Prod.fst hk1
      have hσ2 : (fun i => decide (0 ≤ d₂ i)) = σ := congrArg Prod.fst hk2
      have hcol1 : primeColoring P d₁ = col := congrArg Prod.snd hk1
      have hcol2 : primeColoring P d₂ = col := congrArg Prod.snd hk2
      funext i
      apply signed_eq_of_dSign_and_dPrime hP (h1U i) (h2U i)
      · have hs1 := congrFun hσ1 i
        have hs2 := congrFun hσ2 i
        have hiff : 0 ≤ d₁ i ↔ 0 ≤ d₂ i := decide_eq_decide.mp (hs1.trans hs2.symm)
        simp only [dSign]; by_cases hpos : 0 ≤ d₁ i
        · rw [ite_eq_left hpos, ite_eq_left (hiff.mp hpos)]
        · rw [ite_eq_right hpos, ite_eq_right (fun h => hpos (hiff.mpr h))]
      · intro j
        have := congrFun heq (col (i, j))
        rw [colorPrime_eq_dPrime P hcol1 (i, j), colorPrime_eq_dPrime P hcol2 (i, j)] at this
        exact this
    have hrew : ∑ d ∈ F, ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) =
        ∑ g ∈ F.image (colorPrime P col), ∏ α ∈ cls, (1 / (g α : ℝ)) := by
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      refine Finset.sum_congr rfl fun d hd => ?_
      exact prod_dStarSet_eq_prod_colors P (congrArg Prod.snd (Finset.mem_filter.mp hd).2)
    rw [hrew]
    have hbound := sum_prod_inv_colorMaps_le hP cls (fun α hα => colorBlock col α hα)
      (F.image (colorPrime P col))
      (fun g hg α hα => by
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hg
        unfold colorPrime; exact dite_eq_right hα)
      (fun g hg α hα => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hg
        have hdU := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1
        unfold colorPrime; rw [dite_eq_left hα]
        exact (prime_dvd_natAbs_unique hP (hdU _) _).1)
    exact le_trans hbound (pow_le_pow_right₀ (le_max_left 1 V) hcls_card)
  calc ∑ k : (Fin R → Bool) × (Fin R × Fin J' → Fin (R * J')),
          ∑ d ∈ U.filter (fun d => key d = k), ∏ p ∈ dStarSet P d, (1 / (p : ℝ))
      ≤ ∑ _k : (Fin R → Bool) × (Fin R × Fin J' → Fin (R * J')), (max 1 V) ^ (R * J') :=
        Finset.sum_le_sum fun k _ => hfiber k
    _ = ((Fintype.card ((Fin R → Bool) × (Fin R × Fin J' → Fin (R * J'))) : ℕ) : ℝ) *
          (max 1 V) ^ (R * J') := by simp
    _ = (2 : ℝ) ^ R * ((R * J' : ℕ) : ℝ) ^ (R * J') * (max 1 V) ^ (R * J') := by
        simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- Concrete non-vacuity witness for `pilatte_lemma_8_8` at `J' = 1, P = {3}, R = 2`. -/
example :
    let P : Fin 1 → Finset ℕ := fun _ => {3}
    ∑ d ∈ Fintype.piFinset (fun _ : Fin 2 => signedPrimeProducts P),
      ∏ p ∈ dStarSet P d, (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ 2 * ((2 * 1 : ℕ) : ℝ) ^ (2 * 1) * (max 1 (1 : ℝ)) ^ (2 * 1) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3} : Finset ℕ)) 2 5 1 :=
    ⟨fun _ p hp => by simp at hp; subst hp; exact ⟨by decide, by norm_num, by norm_num⟩,
     fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
     fun _ => by simp; norm_num⟩
  exact pilatte_lemma_8_8 (R := 2) hP

end

end BallotBessel.PilatteWalks
