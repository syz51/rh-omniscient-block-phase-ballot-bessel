/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.PilatteWalks.ProhibitedSeq
import BallotBessel.PilatteWalks.WalkTraceExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pilatte §8.1: Single, Lit, and Unlit Prime Indices (Definitions 8.2–8.5, Lemma 8.6)

This file formalizes Pilatte §8.1:
- `singleIndices` (Def 8.2), `IsLAdmissible` (Def 8.3),
- `subIdx1`, `subIdx2`, `subIdx3`, `pullLset`, `InDSLr`, `D_SLr` (Def 8.4),
- `IsPartition3`, `innerSumSLU`, `E_SLUr` (Def 8.5),
- **Pilatte Lemma 8.6** (`pilatte_lemma_8_6`): high-trace bound via `∑_{S,L,U,r} E_{S,L,U,r}`.
-/

set_option autoImplicit false

namespace BallotBessel.PilatteWalks

open scoped BigOperators Matrix
open Finset

noncomputable section

/-! ### 1. Pilatte Definitions 8.2–8.5 -/

/-- **Pilatte Definition 8.2:** Set of single indices `(i, j) ∈ Fin R × Fin J'` where the prime
`dPrime P (d i) j` appears at no other pair `(i', j')`. -/
def singleIndices {J' R : ℕ} (P : Fin J' → Finset ℕ) (d : Fin R → ℤ) : Finset (Fin R × Fin J') :=
  Finset.univ.filter fun ij =>
    ∀ ij' : Fin R × Fin J', dPrime P (d ij'.1) ij'.2 = dPrime P (d ij.1) ij.2 → ij' = ij

/-- **Pilatte Definition 8.3 (`L`-admissible):** No contiguous forward or reversed subslice
whose coordinates all lie completely inside `Lset` (for all `j : Fin J'`) is prohibited. -/
def IsLAdmissible {J' R : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ)
    (Lset : Finset (Fin R × Fin J')) (d : Fin R → ℤ) : Prop :=
  ∀ (k₁ len : ℕ) (hb : k₁ + len ≤ R),
    (∀ (t : Fin len) (j : Fin J'), (⟨k₁ + t.1, by omega⟩, j) ∈ Lset) →
    ¬ IsProhibited P L (fwdSlice d k₁ len hb) ∧ ¬ IsProhibited P L (revSlice d k₁ len hb)

/-- Order-preserving index map `I^(1) = [0, K) ↪ Fin (2*K)`. -/
def subIdx1 (K : ℕ) : Fin K → Fin (2 * K) := fun i => ⟨i.1, by omega⟩

/-- Order-preserving index map `I^(2) = [K, 2K) ↪ Fin (2*K)`. -/
def subIdx2 (K : ℕ) : Fin K → Fin (2 * K) := fun i => ⟨K + i.1, by omega⟩

/-- Order-preserving index map `I^(3) = [0, K - r) ∪ [K + r, 2K) ↪ Fin (2*K)` for `r ≤ K`. -/
def subIdx3 (K r : ℕ) (hr : r ≤ K) : Fin (2 * (K - r)) → Fin (2 * K) := fun i =>
  if h : i.1 < K - r then ⟨i.1, by omega⟩ else ⟨K + r + (i.1 - (K - r)), by omega⟩

/-- Pullback of a lit-index set `Lset ⊆ Fin R₂ × Fin J'` along an index embedding `f`. -/
def pullLset {J' R₁ R₂ : ℕ} (f : Fin R₁ → Fin R₂) (Lset : Finset (Fin R₂ × Fin J')) :
    Finset (Fin R₁ × Fin J') :=
  Finset.univ.filter fun ij => (f ij.1, ij.2) ∈ Lset

/-- **Pilatte Definition 8.4 (`D_{S,L,r}`):** Membership predicate for `d : Fin (2*K) → ℤ`. -/
def InDSLr {J' : ℕ} (P : Fin J' → Finset ℕ) (L K : ℕ)
    (S Lset : Finset (Fin (2 * K) × Fin J')) (r : ℕ) (d : Fin (2 * K) → ℤ) : Prop :=
  (∀ i, d i ∈ signedPrimeProducts P) ∧
  singleIndices P d = S ∧
  (∀ (i i' : Fin (2 * K)) (j : Fin J'), (i, j) ∈ Lset → (i', j) ∈ Lset → i < i' →
    dPrime P (d i) j = dPrime P (d i') j →
    ((dPrime P (d i) j : ℕ) : ℤ) ∣
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * K) => i.1 < k.1 ∧ k.1 < i'.1), d k) ∧
  (1 ≤ r ∧ ∃ hr : r ≤ K, ∀ m : Fin r,
    d ⟨K + m.1, by have := m.2; omega⟩ = -d ⟨K - 1 - m.1, by have := m.2; omega⟩) ∧
  (IsReducedSeq (d ∘ subIdx1 K) ∧ IsLAdmissible P L (pullLset (subIdx1 K) Lset) (d ∘ subIdx1 K)) ∧
  (IsReducedSeq (d ∘ subIdx2 K) ∧ IsLAdmissible P L (pullLset (subIdx2 K) Lset) (d ∘ subIdx2 K)) ∧
  ∀ hr : r ≤ K,
    IsReducedSeq (d ∘ subIdx3 K r hr) ∧
    IsLAdmissible P L (pullLset (subIdx3 K r hr) Lset) (d ∘ subIdx3 K r hr)

/-- Finite set `D_{S,L,r} ⊆ (±D)^{2K}` (Pilatte Definition 8.4). -/
def D_SLr {J' : ℕ} (P : Fin J' → Finset ℕ) (L K : ℕ)
    (S Lset : Finset (Fin (2 * K) × Fin J')) (r : ℕ) : Finset (Fin (2 * K) → ℤ) :=
  letI := Classical.decPred (InDSLr P L K S Lset r)
  (Fintype.piFinset (fun _ : Fin (2 * K) => signedPrimeProducts P)).filter (InDSLr P L K S Lset r)

lemma mem_D_SLr_iff {J' : ℕ} (P : Fin J' → Finset ℕ) (L K : ℕ)
    (S Lset : Finset (Fin (2 * K) × Fin J')) (r : ℕ) (d : Fin (2 * K) → ℤ) :
    d ∈ D_SLr P L K S Lset r ↔ InDSLr P L K S Lset r d := by
  unfold D_SLr
  simp only [Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Disjoint 3-way partition `S ⊔ Lset ⊔ U = univ` of `Fin (2*K) × Fin J'`. -/
def IsPartition3 {α : Type*} [Fintype α] [DecidableEq α] (S Lset U : Finset α) : Prop :=
  Disjoint S Lset ∧ Disjoint S U ∧ Disjoint Lset U ∧ S ∪ Lset ∪ U = Finset.univ

/-- **Pilatte Definition 8.5 (inner sum `S_{S,L,U}(d)`):** Sum over `n ∈ Icc a b` with
`n + b_i ∈ Y_L`, lit divisibilities on `Lset`, and unlit non-divisibilities on `U`. -/
def innerSumSLU {J' K : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ) (a b : ℤ)
    (Lset U : Finset (Fin (2 * K) × Fin J')) (d : Fin (2 * K) → ℤ) : ℝ :=
  ∑ n ∈ (Finset.Icc a b).filter (fun n =>
      (∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L) ∧
      (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
      (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))),
    ∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)

/-- **Pilatte Definition 8.5 (`E_{S,L,U,r}`):** Sum of `|S_{S,L,U}(d)|` over `d ∈ D_{S,L,r}`. -/
def E_SLUr {J' K : ℕ} (P : Fin J' → Finset ℕ) (L : ℕ) (a b : ℤ)
    (S Lset U : Finset (Fin (2 * K) × Fin J')) (r : ℕ) : ℝ :=
  ∑ d ∈ D_SLr P L K S Lset r, |innerSumSLU P L a b Lset U d|

/-! ### 2. Helpers for Pilatte Lemma 8.6 -/

/-- Negating every element of a sequence preserves `IsProhibited`. -/
lemma isProhibited_neg {J' ℓ : ℕ} {P : Fin J' → Finset ℕ} {L : ℕ} {d : Fin ℓ → ℤ}
    (h : IsProhibited P L d) : IsProhibited P L (fun i => -d i) := by
  obtain ⟨hmem, hred, h2, hL, hcons, p, hp, ℓ₀, hℓ0, hℓ1, hd0, hdl, hsum⟩ := h
  refine ⟨fun i => neg_mem_signedPrimeProducts (hmem i),
    fun i hi heq => hred i hi (by linarith), h2, hL,
    fun q hq a b c hab hbc ha hc => by
      simp only [Int.natAbs_neg] at ha hc ⊢; exact hcons q hq a b c hab hbc ha hc,
    p, hp, ℓ₀, hℓ0, hℓ1,
    fun h0 => by simpa [Int.natAbs_neg] using hd0 h0,
    fun hl => by simpa [Int.natAbs_neg] using hdl hl, ?_⟩
  rw [Finset.sum_neg_distrib]; exact dvd_neg.mpr hsum

/-- Every prohibited sequence contains a primitive prohibited forward or reversed subslice. -/
lemma exists_primitive_subslice {J' ℓ : ℕ} {P : Fin J' → Finset ℕ} {L : ℕ} :
    ∀ (d : Fin ℓ → ℤ), IsProhibited P L d →
      ∃ (k₁ len : ℕ) (hb : k₁ + len ≤ ℓ),
        IsPrimitiveProhibited P L (fwdSlice d k₁ len hb) ∨
        IsPrimitiveProhibited P L (revSlice d k₁ len hb) := by
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro d hd
    by_cases hprim : IsPrimitiveProhibited P L d
    · refine ⟨0, ℓ, by omega, Or.inl ?_⟩
      have heq : fwdSlice d 0 ℓ (by omega) = d := by funext i; simp [fwdSlice]
      rwa [heq]
    · unfold IsPrimitiveProhibited at hprim
      push Not at hprim
      obtain ⟨k₁, len, hlen, hb, hsub⟩ := hprim hd
      rcases Classical.em (IsProhibited P L (fwdSlice d k₁ len hb)) with hf | hnf
      · obtain ⟨k₂, len₂, hb₂, hpr⟩ := ih len hlen (fwdSlice d k₁ len hb) hf
        refine ⟨k₁ + k₂, len₂, by omega, ?_⟩
        rcases hpr with h1 | h2
        · left; convert h1 using 1; funext i; dsimp [fwdSlice]; congr 1; exact Fin.ext (by dsimp; omega)
        · right; convert h2 using 1; funext i; dsimp [revSlice, fwdSlice]; congr 1; exact Fin.ext (by dsimp; omega)
      · have hr : IsProhibited P L (revSlice d k₁ len hb) := by tauto
        obtain ⟨k₂, len₂, hb₂, hpr⟩ := ih len hlen (revSlice d k₁ len hb) hr
        refine ⟨k₁ + len - k₂ - len₂, len₂, by omega, ?_⟩
        rcases hpr with h1 | h2
        · right; convert h1 using 1; funext i; dsimp [fwdSlice, revSlice]; congr 1; exact Fin.ext (by dsimp; omega)
        · left; convert h2 using 1; funext i; dsimp [revSlice, fwdSlice]; congr 1; exact Fin.ext (by dsimp; omega)

/-- Partial-sum cancellation across the symmetric fold `[K - r, K + r)` (Pilatte Eq. (39)). -/
lemma partialSum_fold_eq {K r : ℕ} (hr : r ≤ K) {d : Fin (2 * K) → ℤ}
    (hfold : ∀ m : Fin r, d ⟨K + m.1, by have := m.2; omega⟩ = -d ⟨K - 1 - m.1, by have := m.2; omega⟩) :
    partialSum d ⟨K + r, by omega⟩ = partialSum d ⟨K - r, by omega⟩ := by
  have hsub := partialSum_sub_eq_sum d (a := ⟨K - r, by omega⟩) (b := ⟨K + r, by omega⟩)
    (show K - r ≤ K + r by omega)
  suffices h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * K) => K - r ≤ k.1 ∧ k.1 < K + r), d k = 0 by
    linarith
  have hpart : (Finset.univ.filter fun k : Fin (2 * K) => K - r ≤ k.1 ∧ k.1 < K + r) =
      (Finset.univ.filter fun k : Fin (2 * K) => K - r ≤ k.1 ∧ k.1 < K) ∪
      (Finset.univ.filter fun k : Fin (2 * K) => K ≤ k.1 ∧ k.1 < K + r) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin (2 * K) => K - r ≤ k.1 ∧ k.1 < K)
      (Finset.univ.filter fun k : Fin (2 * K) => K ≤ k.1 ∧ k.1 < K + r) :=
    Finset.disjoint_filter.mpr fun k _ h1 h2 => by omega
  rw [hpart, Finset.sum_union hdisj]
  have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * K) => K ≤ k.1 ∧ k.1 < K + r), d k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * K) => K - r ≤ k.1 ∧ k.1 < K), (-d k) := by
    refine Finset.sum_nbij (fun k => ⟨2 * K - 1 - k.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨2 * K - 1 - j.1, by omega⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩),
        Fin.ext (by dsimp; omega)⟩
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have h1 := hfold ⟨k.1 - K, by omega⟩
      have ha : (⟨K + (k.1 - K), by omega⟩ : Fin (2 * K)) = k := Fin.ext (by dsimp; omega)
      have hb : (⟨K - 1 - (k.1 - K), by omega⟩ : Fin (2 * K)) = ⟨2 * K - 1 - k.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [ha, hb] at h1; exact h1
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- Core helper for Pilatte Lemma 8.6: given a step-compatible index map `f : Fin M → Fin (2*K)`
with `b_{f(t+1)} - b_{f(t)} = d_{f(t+1)}` and a vertex `n` where all `n + b_i ∈ Y_L` and all
`Lset` divisibilities hold, `d ∘ f` is `(pullLset f Lset)`-admissible. -/
private lemma isLAdmissible_of_witness {J' K M : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} {Lset : Finset (Fin (2 * K) × Fin J')}
    {d : Fin (2 * K) → ℤ} (hd : ∀ i, d i ∈ signedPrimeProducts P)
    {f : Fin M → Fin (2 * K)}
    (hstep : ∀ (t : Fin M) (ht : t.1 + 1 < M),
      partialSum d (f ⟨t.1 + 1, ht⟩).succ - partialSum d (f t).succ = d (f ⟨t.1 + 1, ht⟩))
    (hstart : ∀ (t : Fin M), ∃ idx : Fin (2 * K + 1),
      partialSum d (f t).succ - d (f t) = partialSum d idx)
    {n : ℤ}
    (hnYL : ∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L)
    (hnL : ∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) :
    IsLAdmissible P L (pullLset f Lset) (d ∘ f) := by
  have hdvd_full : ∀ (m : Fin M), (∀ j : Fin J', (m, j) ∈ pullLset f Lset) →
      ((d (f m)).natAbs : ℤ) ∣ (n + partialSum d (f m).succ) := by
    intro m hm
    rw [← prod_dPrime_eq_natAbs hP (hd (f m))]
    have hcop_prod : ∀ (s : Finset (Fin J')),
        ((∏ j ∈ s, dPrime P (d (f m)) j : ℕ) : ℤ) ∣ (n + partialSum d (f m).succ) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj]
        have h1 : dPrime P (d (f m)) j ∣ (n + partialSum d (f m).succ).natAbs :=
          Int.ofNat_dvd_left.mp (hnL (f m, j) (Finset.mem_filter.mp (hm j)).2)
        have h2 := Int.ofNat_dvd_left.mp ih
        have hcop : Nat.Coprime (dPrime P (d (f m)) j) (∏ k ∈ s, dPrime P (d (f m)) k) := by
          have hp1 := dPrime_prime hP (hd (f m)) j
          rw [hp1.coprime_iff_not_dvd]; intro hdvd
          obtain ⟨k, hks, hjk⟩ := natPrime_dvd_finset_prod hp1 hdvd
          exact hj (dPrime_inj_j hP (hd (f m)) ((Nat.prime_dvd_prime_iff_eq hp1
            (dPrime_prime hP (hd (f m)) k)).mp hjk) ▸ hks)
        exact Int.ofNat_dvd_left.mpr (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
    exact hcop_prod Finset.univ
  have htele : ∀ (k₁ len : ℕ) (hb : k₁ + len ≤ M) (t : Fin len),
      partialSum d (f ⟨k₁ + t.1, by have := t.2; omega⟩).succ =
        (partialSum d (f ⟨k₁, by have := t.2; omega⟩).succ - d (f ⟨k₁, by have := t.2; omega⟩)) +
          partialSum (fwdSlice (d ∘ f) k₁ len hb) t.castSucc +
          fwdSlice (d ∘ f) k₁ len hb t := by
    intro k₁ len hb ⟨m, hm⟩
    induction m with
    | zero =>
      simp only [Fin.castSucc_mk, Fin.mk_zero, partialSum_zero, add_zero,
        fwdSlice, Function.comp_apply]
      ring
    | succ m ih =>
      have hprev := ih (by omega)
      have hs := hstep ⟨k₁ + m, by omega⟩ (by dsimp; omega)
      have hps : partialSum (fwdSlice (d ∘ f) k₁ len hb) (⟨m + 1, hm⟩ : Fin len).castSucc =
          partialSum (fwdSlice (d ∘ f) k₁ len hb) (⟨m, by omega⟩ : Fin len).castSucc +
          fwdSlice (d ∘ f) k₁ len hb ⟨m, by omega⟩ := by
        have h1 : (⟨m + 1, hm⟩ : Fin len).castSucc = (⟨m, by omega⟩ : Fin len).succ :=
          Fin.ext (by dsimp)
        rw [h1, partialSum_succ]
      rw [hps]
      have hidx : (⟨k₁ + m + 1, by omega⟩ : Fin M) = ⟨k₁ + (m + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hs
      dsimp only [fwdSlice, Function.comp_apply] at hprev ⊢
      linarith
  have htele_rev : ∀ (k₁ len : ℕ) (hb : k₁ + len ≤ M) (t : Fin len),
      partialSum d (f ⟨k₁ + len - 1 - t.1, by have := t.2; omega⟩).succ =
        partialSum d (f ⟨k₁ + len - 1, by have := t.2; omega⟩).succ +
          partialSum (fun u => -revSlice (d ∘ f) k₁ len hb u) t.castSucc := by
    intro k₁ len hb ⟨m, hm⟩
    induction m with
    | zero => simp [partialSum_zero]
    | succ m ih =>
      have hprev := ih (by omega)
      have hps : partialSum (fun u => -revSlice (d ∘ f) k₁ len hb u)
            (⟨m + 1, hm⟩ : Fin len).castSucc =
          partialSum (fun u => -revSlice (d ∘ f) k₁ len hb u) (⟨m, by omega⟩ : Fin len).castSucc -
          revSlice (d ∘ f) k₁ len hb ⟨m, by omega⟩ := by
        have h1 : (⟨m + 1, hm⟩ : Fin len).castSucc = (⟨m, by omega⟩ : Fin len).succ := Fin.ext (by dsimp)
        rw [h1, partialSum_succ]; ring
      rw [hps]
      have hs := hstep ⟨k₁ + len - 1 - (m + 1), by omega⟩ (by dsimp; omega)
      have hidx : (⟨k₁ + len - 1 - (m + 1) + 1, by omega⟩ : Fin M) =
          ⟨k₁ + len - 1 - m, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hs
      dsimp only [revSlice, Function.comp_apply] at hprev ⊢
      linarith
  have hno_fwd_prim : ∀ (k₁ len : ℕ) (hb : k₁ + len ≤ M),
      (∀ (t : Fin len) (j : Fin J'), (⟨k₁ + t.1, by omega⟩, j) ∈ pullLset f Lset) →
      ¬ IsPrimitiveProhibited P L (fwdSlice (d ∘ f) k₁ len hb) := by
    intro k₁ len hb hL hprim
    have hlen_pos : 0 < len := by have := hprim.1.2.2.1; omega
    obtain ⟨idx, hidx⟩ := hstart ⟨k₁, by omega⟩
    have hspec := prohibitedAP_spec hP hprim.1.1 hprim.1.2.2.2.2.1
    have hQmem : prohibitedAP P (fwdSlice (d ∘ f) k₁ len hb) ∈ prohibitedProgs P L :=
      (mem_prohibitedProgs_iff P L _).mpr ⟨len, Finset.mem_Ioc.mpr ⟨hprim.1.2.2.1, hprim.1.2.2.2.1⟩,
        fwdSlice (d ∘ f) k₁ len hb, (mem_primProhibitedOfLen_iff P L len _).mpr ⟨hprim.1.1, hprim⟩, rfl⟩
    have hap : apMem (prohibitedAP P (fwdSlice (d ∘ f) k₁ len hb)) (n + partialSum d idx) := by
      rw [hspec.2.2.2]
      intro t
      have hdvd := hdvd_full ⟨k₁ + t.1, by omega⟩ (fun j => hL t j)
      have htel := htele k₁ len hb t
      rw [hidx] at htel
      have hself : ((fwdSlice (d ∘ f) k₁ len hb t).natAbs : ℤ) ∣ fwdSlice (d ∘ f) k₁ len hb t :=
        Int.ofNat_dvd_left.mpr (dvd_refl _)
      have hsub := dvd_sub (htel ▸ hdvd) hself
      convert hsub using 1; ring
    exact hnYL idx (prohibitedAP P (fwdSlice (d ∘ f) k₁ len hb)) hQmem hap
  have hno_rev_prim : ∀ (k₁ len : ℕ) (hb : k₁ + len ≤ M),
      (∀ (t : Fin len) (j : Fin J'), (⟨k₁ + t.1, by omega⟩, j) ∈ pullLset f Lset) →
      ¬ IsPrimitiveProhibited P L (revSlice (d ∘ f) k₁ len hb) := by
    intro k₁ len hb hL hprim
    have hlen_pos : 0 < len := by have := hprim.1.2.2.1; omega
    let e : Fin len → ℤ := fun t => -revSlice (d ∘ f) k₁ len hb t
    have he_prim : IsPrimitiveProhibited P L e := by
      refine ⟨isProhibited_neg hprim.1, fun a b hlt hba => ⟨?_, ?_⟩⟩
      · intro hp
        have hneg := isProhibited_neg hp
        have heq : (fun i => -fwdSlice e a b hba i) = fwdSlice (revSlice (d ∘ f) k₁ len hb) a b hba := by
          funext i; simp [fwdSlice, e]
        rw [heq] at hneg; exact (hprim.2 a b hlt hba).1 hneg
      · intro hp
        have hneg := isProhibited_neg hp
        have heq : (fun i => -revSlice e a b hba i) = revSlice (revSlice (d ∘ f) k₁ len hb) a b hba := by
          funext i; simp [revSlice, e]
        rw [heq] at hneg; exact (hprim.2 a b hlt hba).2 hneg
    have hspec := prohibitedAP_spec hP he_prim.1.1 he_prim.1.2.2.2.2.1
    have hQmem : prohibitedAP P e ∈ prohibitedProgs P L :=
      (mem_prohibitedProgs_iff P L _).mpr ⟨len, Finset.mem_Ioc.mpr ⟨he_prim.1.2.2.1, he_prim.1.2.2.2.1⟩,
        e, (mem_primProhibitedOfLen_iff P L len _).mpr ⟨he_prim.1.1, he_prim⟩, rfl⟩
    have hap : apMem (prohibitedAP P e) (n + partialSum d (f ⟨k₁ + len - 1, by omega⟩).succ) := by
      rw [hspec.2.2.2]
      intro t
      have hdvd := hdvd_full ⟨k₁ + len - 1 - t.1, by omega⟩ (fun j => by
        have h1 := hL ⟨len - 1 - t.1, by omega⟩ j
        convert h1 using 2; exact Fin.ext (by dsimp; omega))
      have htel := htele_rev k₁ len hb t
      rw [htel] at hdvd
      have habs : (e t).natAbs = (d (f ⟨k₁ + len - 1 - t.1, by omega⟩)).natAbs := by
        simp [e, revSlice]
      rw [habs]; convert hdvd using 1; ring
    exact hnYL (f ⟨k₁ + len - 1, by omega⟩).succ (prohibitedAP P e) hQmem hap
  intro k₁ len hb hL
  constructor
  · intro hproh
    obtain ⟨k₂, len₂, hb₂, hpr⟩ := exists_primitive_subslice _ hproh
    rcases hpr with h1 | h2
    · apply hno_fwd_prim (k₁ + k₂) len₂ (by omega) (fun t j => by
        have := hL ⟨k₂ + t.1, by omega⟩ j; convert this using 2; exact Fin.ext (by dsimp; omega))
      convert h1 using 1; funext i; dsimp [fwdSlice]; congr 2; exact Fin.ext (by dsimp; omega)
    · apply hno_rev_prim (k₁ + k₂) len₂ (by omega) (fun t j => by
        have := hL ⟨k₂ + t.1, by omega⟩ j; convert this using 2; exact Fin.ext (by dsimp; omega))
      convert h2 using 1; funext i; dsimp [revSlice, fwdSlice]; congr 2; exact Fin.ext (by dsimp; omega)
  · intro hproh
    obtain ⟨k₂, len₂, hb₂, hpr⟩ := exists_primitive_subslice _ hproh
    rcases hpr with h1 | h2
    · apply hno_rev_prim (k₁ + len - k₂ - len₂) len₂ (by omega) (fun t j => by
        have := hL ⟨len - k₂ - len₂ + t.1, by omega⟩ j
        convert this using 2; exact Fin.ext (by dsimp; omega))
      convert h1 using 1; funext i; dsimp [fwdSlice, revSlice]; congr 2; exact Fin.ext (by dsimp; omega)
    · apply hno_fwd_prim (k₁ + len - k₂ - len₂) len₂ (by omega) (fun t j => by
        have := hL ⟨len - k₂ - len₂ + t.1, by omega⟩ j
        convert this using 2; exact Fin.ext (by dsimp; omega))
      convert h2 using 1; funext i; dsimp [revSlice, fwdSlice]; congr 2; exact Fin.ext (by dsimp; omega)

/-! ### 3. Pilatte Lemma 8.6 (High-trace bound via `E_{S,L,U,r}`) -/

/-- Helper for Pilatte Lemma 8.6: any trace tuple `d` with maximal fold `r₀`, single set `S`, and
a witnessing vertex `n₀` (all `n₀ + b_i ∈ Y_L`, all `Lset` divisibilities) lies in `D_{S,L,r₀}`. -/
private lemma traceTuple_in_D_SLr {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {L : ℕ} {S Lset : Finset (Fin (2 * K) × Fin J')}
    {d : Fin (2 * K) → ℤ} (hd_mem : ∀ i, d i ∈ signedPrimeProducts P)
    (hd_tr : IsTraceTuple K d) (hS_eq : singleIndices P d = S)
    {r₀ : ℕ} (hr₀_Icc : 1 ≤ r₀ ∧ r₀ ≤ K)
    (hr₀_fold : ∀ m : Fin r₀,
      d ⟨K + m.1, by have := m.2; omega⟩ = -d ⟨K - 1 - m.1, by have := m.2; omega⟩)
    (hr₀_max : ∀ _ : r₀ < K, d ⟨K + r₀, by omega⟩ ≠ -d ⟨K - 1 - r₀, by omega⟩)
    {n₀ : ℤ}
    (hn₀_YL : ∀ i : Fin (2 * K + 1), n₀ + partialSum d i ∈ typicalSetYL P L)
    (hn₀_L : ∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n₀ + partialSum d ij.1.succ) :
    d ∈ D_SLr P L K S Lset r₀ := by
  rw [mem_D_SLr_iff]
  refine ⟨hd_mem, hS_eq, ?_, ⟨hr₀_Icc.1, hr₀_Icc.2, hr₀_fold⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun hr => ⟨?_, ?_⟩⟩
  · intro i i' j hi hi' hlt heq
    have h1 := hn₀_L (i, j) hi
    have h2 := hn₀_L (i', j) hi'
    rw [← heq] at h2
    have hsub : ((dPrime P (d i) j : ℕ) : ℤ) ∣ (partialSum d i'.succ - partialSum d i.succ) := by
      have := dvd_sub h2 h1; convert this using 1; ring
    rw [partialSum_sub_eq_sum d (show i.succ ≤ i'.succ from Nat.succ_le_succ (le_of_lt hlt))] at hsub
    have hsplit : (Finset.univ.filter fun k : Fin (2 * K) => i.succ.1 ≤ k.1 ∧ k.1 < i'.succ.1) =
        insert i' (Finset.univ.filter fun k : Fin (2 * K) => i.1 < k.1 ∧ k.1 < i'.1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.val_succ]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hsub
    have hdi' : ((dPrime P (d i) j : ℕ) : ℤ) ∣ d i' := by
      rw [heq]; exact Int.ofNat_dvd_left.mpr (prime_dvd_natAbs_unique hP (hd_mem i') j).2.1
    have := dvd_sub hsub hdi'; convert this using 1; ring
  · intro i hi heq; dsimp [subIdx1] at heq
    have h1 := (hd_tr ⟨i.1, by omega⟩ (by dsimp; omega)).mp heq
    dsimp at h1; omega
  · exact isLAdmissible_of_witness hP hd_mem
      (fun t ht => by
        rw [partialSum_succ]
        have hcs : (subIdx1 K ⟨t.1 + 1, ht⟩).castSucc = (subIdx1 K t).succ :=
          Fin.ext (by dsimp [subIdx1])
        rw [hcs]; ring)
      (fun t => ⟨(subIdx1 K t).castSucc, by rw [partialSum_succ]; ring⟩)
      hn₀_YL hn₀_L
  · intro i hi heq; dsimp [subIdx2] at heq
    have heq' : d ⟨K + i.1 + 1, by omega⟩ = -d ⟨K + i.1, by omega⟩ := by
      have h1 : (⟨K + (i.1 + 1), by omega⟩ : Fin (2 * K)) = ⟨K + i.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← h1]; exact heq
    have h1 := (hd_tr ⟨K + i.1, by omega⟩ (by dsimp; omega)).mp heq'
    dsimp at h1; omega
  · exact isLAdmissible_of_witness hP hd_mem
      (fun t ht => by
        rw [partialSum_succ]
        have hcs : (subIdx2 K ⟨t.1 + 1, ht⟩).castSucc = (subIdx2 K t).succ :=
          Fin.ext (by dsimp [subIdx2]; omega)
        rw [hcs]; ring)
      (fun t => ⟨(subIdx2 K t).castSucc, by rw [partialSum_succ]; ring⟩)
      hn₀_YL hn₀_L
  · intro i hi heq; dsimp [subIdx3] at heq
    by_cases h1 : i.1 + 1 < K - r₀
    · have h0 : i.1 < K - r₀ := by omega
      rw [dite_eq_left h1, dite_eq_left h0] at heq
      have hK := (hd_tr ⟨i.1, by omega⟩ (by dsimp; omega)).mp heq
      dsimp at hK; omega
    · by_cases h0 : i.1 < K - r₀
      · rw [dite_eq_right h1, dite_eq_left h0] at heq
        have hltK : r₀ < K := by omega
        have h1eq : (⟨K + r₀ + (i.1 + 1 - (K - r₀)), by omega⟩ : Fin (2 * K)) = ⟨K + r₀, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h0eq : (⟨i.1, by omega⟩ : Fin (2 * K)) = ⟨K - 1 - r₀, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1eq, h0eq] at heq; exact hr₀_max hltK heq
      · rw [dite_eq_right h1, dite_eq_right h0] at heq
        have heq' : d ⟨K + r₀ + (i.1 - (K - r₀)) + 1, by omega⟩ =
            -d ⟨K + r₀ + (i.1 - (K - r₀)), by omega⟩ := by
          have h1e : (⟨K + r₀ + (i.1 + 1 - (K - r₀)), by omega⟩ : Fin (2 * K)) =
              ⟨K + r₀ + (i.1 - (K - r₀)) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← h1e]; exact heq
        have hK := (hd_tr ⟨K + r₀ + (i.1 - (K - r₀)), by omega⟩ (by dsimp; omega)).mp heq'
        dsimp at hK; omega
  · refine isLAdmissible_of_witness hP hd_mem (fun t ht => ?_) (fun t => ?_) hn₀_YL hn₀_L
    · dsimp only [subIdx3]
      by_cases h1 : t.1 + 1 < K - r₀
      · have h0 : t.1 < K - r₀ := by omega
        rw [dite_eq_left h1, dite_eq_left h0]
        have hidx : (⟨t.1 + 1, by omega⟩ : Fin (2 * K)).castSucc = (⟨t.1, by omega⟩ : Fin (2 * K)).succ :=
          Fin.ext (by dsimp)
        rw [partialSum_succ, hidx]; ring
      · by_cases h0 : t.1 < K - r₀
        · rw [dite_eq_right h1, dite_eq_left h0]
          have ha : (⟨K + r₀ + (t.1 + 1 - (K - r₀)), by omega⟩ : Fin (2 * K)) = ⟨K + r₀, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hb : (⟨t.1, by omega⟩ : Fin (2 * K)).succ = ⟨K - r₀, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [ha, hb, partialSum_succ]
          have hc : (⟨K + r₀, by omega⟩ : Fin (2 * K)).castSucc = ⟨K + r₀, by omega⟩ :=
            Fin.ext (by dsimp)
          rw [hc, partialSum_fold_eq hr hr₀_fold]; ring
        · rw [dite_eq_right h1, dite_eq_right h0]
          have hidx : (⟨K + r₀ + (t.1 + 1 - (K - r₀)), by omega⟩ : Fin (2 * K)).castSucc =
              (⟨K + r₀ + (t.1 - (K - r₀)), by omega⟩ : Fin (2 * K)).succ := Fin.ext (by dsimp; omega)
          rw [partialSum_succ, hidx]; ring
    · refine ⟨(subIdx3 K r₀ hr t).castSucc, ?_⟩
      rw [partialSum_succ]; ring

/-- **Pilatte Lemma 8.6:** For `M_{Y_L}` with arbitrary signs `|c d| ≤ 1`, arbitrary `I = Icc a b`,
and `1 ≤ K`:
`Tr((M_{Y_L}^K)ᵀ M_{Y_L}^K) ≤ |±D| * (∑_{tag : Fin (2K) × Fin J' → Fin 3} ∑_{r ∈ Icc 1 K} E_{S(tag), L(tag), U(tag), r}) + 4 * (2K + 1) * H_max * |±D|^(2K + 1)`. -/
theorem pilatte_lemma_8_6 {J' K : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {H_max : ℕ} (hHmax : ∀ d ∈ primeProducts P, d ≤ H_max)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1) (L : ℕ) (a b : ℤ) (hK : 1 ≤ K) :
    Matrix.trace ((nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight c P (typicalSetYL P L) (Finset.Icc a b)) ^ K)ᵀ *
      (nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight c P (typicalSetYL P L) (Finset.Icc a b)) ^ K)) ≤
      ((signedPrimeProducts P).card : ℝ) *
        (∑ tag : Fin (2 * K) × Fin J' → Fin 3, ∑ r ∈ Finset.Icc 1 K,
          E_SLUr P L a b
            (Finset.univ.filter fun ij => tag ij = 0)
            (Finset.univ.filter fun ij => tag ij = 1)
            (Finset.univ.filter fun ij => tag ij = 2) r) +
      4 * ((2 * K + 1 : ℕ) : ℝ) * (H_max : ℝ) *
        ((signedPrimeProducts P).card : ℝ) ^ (2 * K + 1) := by
  classical
  have h54 := pilatte_lemma_5_4 hP hHmax hc (typicalSetYL P L) a b hK
  refine le_trans h54 (add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) le_rfl)
  have hd_bound : ∀ d ∈ traceTuples P K,
      |∑ n ∈ (Finset.Icc a b).filter (fun n => ∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L),
          ∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)| ≤
        ∑ tag : Fin (2 * K) × Fin J' → Fin 3, ∑ r ∈ Finset.Icc 1 K,
          if d ∈ D_SLr P L K
              (Finset.univ.filter fun ij => tag ij = 0)
              (Finset.univ.filter fun ij => tag ij = 1) r
          then |innerSumSLU P L a b
              (Finset.univ.filter fun ij => tag ij = 1)
              (Finset.univ.filter fun ij => tag ij = 2) d|
          else 0 := by
    intro d hd
    have hd_mem : ∀ i, d i ∈ signedPrimeProducts P :=
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1
    have hd_tr : IsTraceTuple K d := (Finset.mem_filter.mp hd).2
    let Rset := (Finset.Icc 1 K).filter fun r =>
      ∃ hr : r ≤ K, ∀ m : Fin r, d ⟨K + m.1, by have := m.2; omega⟩ = -d ⟨K - 1 - m.1, by have := m.2; omega⟩
    have h1_in_R : 1 ∈ Rset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hK⟩, hK, fun m => ?_⟩
      have hm0 : m.1 = 0 := by omega
      have htrK := (hd_tr ⟨K - 1, by omega⟩ (by dsimp; omega)).mpr (by dsimp; omega)
      have ha : (⟨K - 1 + 1, by omega⟩ : Fin (2 * K)) = ⟨K + m.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hb : (⟨K - 1, by omega⟩ : Fin (2 * K)) = ⟨K - 1 - m.1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ha, hb] at htrK; exact htrK
    have hRne : Rset.Nonempty := ⟨1, h1_in_R⟩
    set r₀ := Rset.max' hRne
    have hr₀_mem : r₀ ∈ Rset := Finset.max'_mem Rset hRne
    have hr₀_Icc : 1 ≤ r₀ ∧ r₀ ≤ K := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₀_mem).1
    obtain ⟨hr₀_leK, hr₀_fold⟩ := (Finset.mem_filter.mp hr₀_mem).2
    have hr₀_max : ∀ _ : r₀ < K, d ⟨K + r₀, by omega⟩ ≠ -d ⟨K - 1 - r₀, by omega⟩ := by
      intro hlt heq
      have h1in : r₀ + 1 ∈ Rset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, fun m => ?_⟩
        by_cases hm : m.1 < r₀
        · exact hr₀_fold ⟨m.1, hm⟩
        · have hmeq : m.1 = r₀ := by omega
          have h1 : (⟨K + m.1, by have := m.2; omega⟩ : Fin (2 * K)) = ⟨K + r₀, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 : (⟨K - 1 - m.1, by have := m.2; omega⟩ : Fin (2 * K)) = ⟨K - 1 - r₀, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1, h2]; exact heq
      have hle : r₀ + 1 ≤ r₀ := Finset.le_max' Rset (r₀ + 1) h1in
      omega
    set Sn := (Finset.Icc a b).filter fun n => ∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L
    let tagOf : ℤ → Fin (2 * K) × Fin J' → Fin 3 := fun n ij =>
      if ij ∈ singleIndices P d then 0
      else if ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ then 1
      else 2
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := tagOf) (fun _ _ => Finset.mem_univ _)]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun tag _ => ?_)
    set St := Sn.filter fun n => tagOf n = tag
    by_cases hSt_emp : St = ∅
    · rw [hSt_emp, Finset.sum_empty, abs_zero]
      exact Finset.sum_nonneg fun r _ => by split_ifs <;> positivity
    · obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSt_emp
      have hn₀_Sn := (Finset.mem_filter.mp hn₀).1
      have hn₀_tag : tagOf n₀ = tag := (Finset.mem_filter.mp hn₀).2
      have hn₀_YL : ∀ i : Fin (2 * K + 1), n₀ + partialSum d i ∈ typicalSetYL P L :=
        (Finset.mem_filter.mp hn₀_Sn).2
      set S := Finset.univ.filter fun ij : Fin (2 * K) × Fin J' => tag ij = 0
      set Lset := Finset.univ.filter fun ij : Fin (2 * K) × Fin J' => tag ij = 1
      set U := Finset.univ.filter fun ij : Fin (2 * K) × Fin J' => tag ij = 2
      have hS_eq : singleIndices P d = S := by
        ext ij; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hn₀_tag, tagOf]
        split_ifs <;> simp_all
      have hn₀_L : ∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n₀ + partialSum d ij.1.succ := by
        intro ij hij
        have h1 : tagOf n₀ ij = 1 := by rw [hn₀_tag]; exact (Finset.mem_filter.mp hij).2
        simp only [tagOf] at h1; split_ifs at h1 <;> simp_all
      have hSt_eq : St = (Finset.Icc a b).filter (fun n =>
          (∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L) ∧
          (∀ ij ∈ Lset, ((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ) ∧
          (∀ ij ∈ U, ¬ (((dPrime P (d ij.1) ij.2 : ℕ) : ℤ) ∣ n + partialSum d ij.1.succ))) := by
        ext n; simp only [St, Sn, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hnI, hnYL⟩, htag⟩
          refine ⟨hnI, hnYL, fun ij hij => ?_, fun ij hij => ?_⟩
          · have h1 : tagOf n ij = 1 := by rw [htag]; exact (Finset.mem_filter.mp hij).2
            simp only [tagOf] at h1; split_ifs at h1 <;> simp_all
          · have h2 : tagOf n ij = 2 := by rw [htag]; exact (Finset.mem_filter.mp hij).2
            simp only [tagOf] at h2; split_ifs at h2 <;> simp_all
        · rintro ⟨hnI, hnYL, hL, hU⟩
          refine ⟨⟨hnI, hnYL⟩, ?_⟩
          funext ij
          have hcase : tag ij = 0 ∨ tag ij = 1 ∨ tag ij = 2 := by
            rcases tag ij with ⟨v, hv⟩
            have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
            rcases this with rfl | rfl | rfl
            · left; rfl
            · right; left; rfl
            · right; right; rfl
          rcases hcase with h0 | h1 | h2
          · have hijS : ij ∈ singleIndices P d := by rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            simp [tagOf, hijS, h0]
          · have hijNS : ij ∉ singleIndices P d := by
              rw [hS_eq]; intro h; have := (Finset.mem_filter.mp h).2; rw [h1] at this; exact absurd this (by decide)
            have hdvd := hL ij (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            simp [tagOf, hijNS, hdvd, h1]
          · have hijNS : ij ∉ singleIndices P d := by
              rw [hS_eq]; intro h; have := (Finset.mem_filter.mp h).2; rw [h2] at this; exact absurd this (by decide)
            have hndvd := hU ij (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
            simp [tagOf, hijNS, hndvd, h2]
      have hd_in_D : d ∈ D_SLr P L K S Lset r₀ :=
        traceTuple_in_D_SLr hP hd_mem hd_tr hS_eq hr₀_Icc hr₀_fold hr₀_max hn₀_YL hn₀_L
      have hterm_eq : |∑ n ∈ St, ∏ i : Fin (2 * K), ∏ j : Fin J',
            centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)| =
          if d ∈ D_SLr P L K S Lset r₀ then |innerSumSLU P L a b Lset U d| else 0 := by
        rw [ite_eq_left hd_in_D]
        unfold innerSumSLU; congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        rw [hSt_eq]
      rw [hterm_eq]
      exact Finset.single_le_sum
        (f := fun r => if d ∈ D_SLr P L K S Lset r then |innerSumSLU P L a b Lset U d| else 0)
        (fun r _ => by split_ifs <;> positivity) (Finset.mem_Icc.mpr hr₀_Icc)
  have hsum_le1 : ∑ d ∈ traceTuples P K,
          |∑ n ∈ (Finset.Icc a b).filter (fun n => ∀ i : Fin (2 * K + 1), n + partialSum d i ∈ typicalSetYL P L),
            ∏ i : Fin (2 * K), ∏ j : Fin J', centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)| ≤
        ∑ d ∈ traceTuples P K, ∑ tag : Fin (2 * K) × Fin J' → Fin 3, ∑ r ∈ Finset.Icc 1 K,
          if d ∈ D_SLr P L K
              (Finset.univ.filter fun ij => tag ij = 0)
              (Finset.univ.filter fun ij => tag ij = 1) r
          then |innerSumSLU P L a b
              (Finset.univ.filter fun ij => tag ij = 1)
              (Finset.univ.filter fun ij => tag ij = 2) d|
          else 0 := Finset.sum_le_sum hd_bound
  refine le_trans (le_of_eq ?_) (le_trans hsum_le1 ?_)
  · refine Finset.sum_congr rfl fun d _ => ?_
    congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter]
  calc ∑ d ∈ traceTuples P K, ∑ tag : Fin (2 * K) × Fin J' → Fin 3, ∑ r ∈ Finset.Icc 1 K,
          if d ∈ D_SLr P L K
              (Finset.univ.filter fun ij => tag ij = 0)
              (Finset.univ.filter fun ij => tag ij = 1) r
          then |innerSumSLU P L a b
              (Finset.univ.filter fun ij => tag ij = 1)
              (Finset.univ.filter fun ij => tag ij = 2) d|
          else 0
    _ = ∑ tag : Fin (2 * K) × Fin J' → Fin 3, ∑ r ∈ Finset.Icc 1 K,
          ∑ d ∈ traceTuples P K,
            if d ∈ D_SLr P L K
                (Finset.univ.filter fun ij => tag ij = 0)
                (Finset.univ.filter fun ij => tag ij = 1) r
            then |innerSumSLU P L a b
                (Finset.univ.filter fun ij => tag ij = 1)
                (Finset.univ.filter fun ij => tag ij = 2) d|
            else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun tag _ => Finset.sum_comm
    _ ≤ ∑ tag : Fin (2 * K) × Fin J' → Fin 3, ∑ r ∈ Finset.Icc 1 K,
          E_SLUr P L a b
            (Finset.univ.filter fun ij => tag ij = 0)
            (Finset.univ.filter fun ij => tag ij = 1)
            (Finset.univ.filter fun ij => tag ij = 2) r := by
        refine Finset.sum_le_sum fun tag _ => Finset.sum_le_sum fun r _ => ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun d hd => (Finset.mem_filter.mp hd).2) (fun _ _ _ => abs_nonneg _)

/-- Concrete non-vacuity witness for `pilatte_lemma_8_6` at `J' = 1, P = {3}, K = 1, L = 2, c = -1`. -/
example (a b : ℤ) :
    let P : Fin 1 → Finset ℕ := fun _ => {3}
    Matrix.trace ((nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight (fun _ => -1) P (typicalSetYL P 2) (Finset.Icc a b)) ^ 1)ᵀ *
      (nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight (fun _ => -1) P (typicalSetYL P 2) (Finset.Icc a b)) ^ 1)) ≤
      ((signedPrimeProducts P).card : ℝ) *
        (∑ tag : Fin (2 * 1) × Fin 1 → Fin 3, ∑ r ∈ Finset.Icc 1 1,
          E_SLUr P 2 a b
            (Finset.univ.filter fun ij => tag ij = 0)
            (Finset.univ.filter fun ij => tag ij = 1)
            (Finset.univ.filter fun ij => tag ij = 2) r) +
      4 * ((2 * 1 + 1 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) *
        ((signedPrimeProducts P).card : ℝ) ^ (2 * 1 + 1) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3} : Finset ℕ)) 2 5 1 :=
    ⟨fun _ p hp => by simp at hp; subst hp; exact ⟨by decide, by norm_num, by norm_num⟩,
     fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
     fun _ => by simp; norm_num⟩
  have hHmax : ∀ d ∈ primeProducts (J' := 1) (fun _ => ({3} : Finset ℕ)), d ≤ 3 := by
    intro d hd; obtain ⟨f, hf, rfl⟩ := mem_primeProducts_iff.mp hd
    have h0 : f 0 = 3 := by simpa using hf 0
    simp [h0]
  exact pilatte_lemma_8_6 (c := fun _ => -1) (H_max := 3) hP hHmax (fun _ => by norm_num) 2 a b le_rfl

end

end BallotBessel.PilatteWalks
