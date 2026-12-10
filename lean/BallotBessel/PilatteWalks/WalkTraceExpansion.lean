/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import BallotBessel.PilatteWalks.WeightedGraphAndNB

/-!
# Pilatte Lemma 5.4: Closed `2K`-Walk Trace Expansion with Arbitrary Signs `c_d`

Pure-Mathlib (`Bucket B = 0`) formalization of Pilatte (`arXiv:2310.19357`) §5.2 (`Lemma 5.4`),
carrying arbitrary edge signs `c : ℕ → ℝ` (`|c d| ≤ 1`, covering `c_d ∈ {-1, +1}` of Pilatte
Remark 2.6 and `TT25` Eq. (3.7)) on an arbitrary integer interval `I = Finset.Icc a b` and
arbitrary disjoint prime-block family `P : Fin J' → Finset ℕ`.

Main results:
- `partialSum`: partial sums `b_i = ∑_{k < i} d_k` of an increment vector `d : Fin m → ℤ`.
- `IsTraceTuple`, `traceTuples`: non-backtracking increment condition `d_{i+1} = -d_i ↔ i + 1 = K`.
- `pilatte_lemma_5_4`: exact bound on `Tr((M_Y^K)ᵀ M_Y^K)` absorbing signs `c_d` into the outer
  absolute value plus an explicit boundary error `4 * (2K + 1) * H_max * |±D|^{2K + 1}`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix
open Finset

namespace BallotBessel.PilatteWalks

noncomputable section

/-- Partial sums `b_i = ∑_{k < i} d_k` for `d : Fin m → ℤ` and `i : Fin (m + 1)`. -/
def partialSum {m : ℕ} (d : Fin m → ℤ) (i : Fin (m + 1)) : ℤ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < i.1), d k

lemma partialSum_zero {m : ℕ} (d : Fin m → ℤ) : partialSum d 0 = 0 := by
  simp [partialSum]

lemma partialSum_succ {m : ℕ} (d : Fin m → ℤ) (i : Fin m) :
    partialSum d i.succ = partialSum d i.castSucc + d i := by
  unfold partialSum
  have hfilt : Finset.univ.filter (fun k : Fin m => k.1 < i.succ.1) =
      insert i (Finset.univ.filter (fun k : Fin m => k.1 < i.castSucc.1)) := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ, Fin.val_castSucc]
    constructor
    · intro hk
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with heq | hlt
      · left; exact Fin.ext heq
      · right; exact hlt
    · rintro (rfl | hlt) <;> omega
  have hnot : i ∉ Finset.univ.filter (fun k : Fin m => k.1 < i.castSucc.1) := by
    simp [Fin.val_castSucc]
  rw [hfilt, Finset.sum_insert hnot, add_comm]

/-- Non-backtracking increment condition from Pilatte `Lemma 5.4`:
`d_{i+1} = -d_i ↔ i + 1 = K` (in 0-indexed `Fin (2K)`). -/
def IsTraceTuple (K : ℕ) (d : Fin (2 * K) → ℤ) : Prop :=
  ∀ (i : Fin (2 * K)) (h : i.1 + 1 < 2 * K), (d ⟨i.1 + 1, h⟩ = -d i ↔ i.1 + 1 = K)

/-- Finite set of trace-contributing increment tuples `d ∈ (±D)^{2K}` (`IsTraceTuple K d`). -/
def traceTuples {J' : ℕ} (P : Fin J' → Finset ℕ) (K : ℕ) : Finset (Fin (2 * K) → ℤ) :=
  (Fintype.piFinset (fun _ : Fin (2 * K) => signedPrimeProducts P)).filter (IsTraceTuple K)

private lemma abs_partialSum_le {m : ℕ} {d : Fin m → ℤ} {M : ℕ}
    (hd : ∀ k, (d k).natAbs ≤ M) (i : Fin (m + 1)) :
    |partialSum d i| ≤ (m : ℤ) * (M : ℤ) := by
  unfold partialSum
  calc |∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < i.1), d k|
      ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < i.1), |d k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin m => k.1 < i.1), (M : ℤ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Int.natCast_natAbs (d k)]; exact_mod_cast hd k
    _ = ((Finset.univ.filter (fun k : Fin m => k.1 < i.1)).card : ℤ) * (M : ℤ) := by simp
    _ ≤ (m : ℤ) * (M : ℤ) := by
        have hc : (Finset.univ.filter (fun k : Fin m => k.1 < i.1)).card ≤ m := by
          calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
            _ = m := by simp
        gcongr

private lemma card_boundary_Icc_le (a b : ℤ) {B : ℕ} :
    ((Finset.Icc a b).filter fun n : ℤ => n - (B : ℤ) < a ∨ b < n + (B : ℤ)).card ≤ 2 * B := by
  have hsub : (Finset.Icc a b).filter (fun n : ℤ => n - (B : ℤ) < a ∨ b < n + (B : ℤ)) ⊆
      Finset.Ico a (a + (B : ℤ)) ∪ Finset.Ioc (b - (B : ℤ)) b := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_union, mem_Ico, mem_Ioc] at hn ⊢
    rcases hn.2 with h1 | h2
    · left; omega
    · right; omega
  calc ((Finset.Icc a b).filter fun n : ℤ => n - (B : ℤ) < a ∨ b < n + (B : ℤ)).card
      ≤ (Finset.Ico a (a + (B : ℤ)) ∪ Finset.Ioc (b - (B : ℤ)) b).card := Finset.card_le_card hsub
    _ ≤ (Finset.Ico a (a + (B : ℤ))).card + (Finset.Ioc (b - (B : ℤ)) b).card :=
        Finset.card_union_le _ _
    _ = B + B := by
        rw [Int.card_Ico, Int.card_Ioc]
        have h1 : (a + (B : ℤ) - a).toNat = B := by ring_nf; simp
        have h2 : (b - (b - (B : ℤ))).toNat = B := by ring_nf; simp
        rw [h1, h2]
    _ = 2 * B := by omega

/-- **Pilatte Lemma 5.4 (with arbitrary signs `c_d` and arbitrary discrete interval `I`):**
For `M_Y` on the prime-product graph `(I, primeDirEdges P I, centeredWeight c P Y I)` with
arbitrary edge signs `|c d| ≤ 1`, arbitrary `Y : Set ℤ`, arbitrary `I = Finset.Icc a b`, and
`∀ d ∈ D, d ≤ H_max`:
`Tr((M_Y^K)ᵀ M_Y^K) ≤ |±D| * ∑_{d ∈ traceTuples P K} |∑_{n ∈ I, ∀ i, n + b_i ∈ Y} ∏_{i, j} (1_{d_{ij} | n + b_i} - 1/d_{ij})| + 4 * (2K + 1) * H_max * |±D|^{2K + 1}`. -/
theorem pilatte_lemma_5_4 {J' : ℕ} {P : Fin J' → Finset ℕ} {H₀ H V : ℝ}
    (hP : PrimeFamily P H₀ H V) {H_max : ℕ} (hHmax : ∀ d ∈ primeProducts P, d ≤ H_max)
    {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1) (Y : Set ℤ) (a b : ℤ) {K : ℕ} (hK : 1 ≤ K) :
    Matrix.trace ((nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight c P Y (Finset.Icc a b)) ^ K)ᵀ *
      (nbMatrix (primeDirEdges P (Finset.Icc a b))
        (centeredWeight c P Y (Finset.Icc a b)) ^ K)) ≤
      ((signedPrimeProducts P).card : ℝ) *
        (∑ d ∈ traceTuples P K,
          |∑ n ∈ (Finset.Icc a b).filter (fun n => ∀ i : Fin (2 * K + 1), n + partialSum d i ∈ Y),
            ∏ i : Fin (2 * K), ∏ j : Fin J',
              centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)|) +
      4 * ((2 * K + 1 : ℕ) : ℝ) * (H_max : ℝ) *
        ((signedPrimeProducts P).card : ℝ) ^ (2 * K + 1) := by
  set I := Finset.Icc a b
  set E := primeDirEdges P I
  set w := centeredWeight c P Y I
  have hE_sub : ∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I := fun e he => mem_product.mp (mem_filter.mp he).1
  rw [trace_nbMatrix_pow_transpose_mul hE_sub (centeredWeight_symm c P Y I) hK]
  let inc0 : (Fin (2 * K + 2) → ℤ) → ℤ := fun z => z 1 - z 0
  let inc : (Fin (2 * K + 2) → ℤ) → (Fin (2 * K) → ℤ) :=
    fun z i => z ⟨i.1 + 2, by omega⟩ - z ⟨i.1 + 1, by omega⟩
  have hz_pos : ∀ z (i : Fin (2 * K + 1)),
      z ⟨i.1 + 1, by omega⟩ = z 1 + partialSum (inc z) i := by
    intro z ⟨m, hm⟩
    induction m with
    | zero =>
      have h1 : (⟨0 + 1, by omega⟩ : Fin (2 * K + 2)) = 1 := Fin.ext (by simp)
      rw [h1]; simp [partialSum]
    | succ m ih =>
      have hsucc : (⟨m + 1, hm⟩ : Fin (2 * K + 1)) = (⟨m, by omega⟩ : Fin (2 * K)).succ := rfl
      rw [hsucc, partialSum_succ]
      have hprev := ih (by omega)
      have hinc : inc z ⟨m, by omega⟩ = z ⟨m + 1 + 1, by omega⟩ - z ⟨m + 1, by omega⟩ := rfl
      have hcast : (⟨m, by omega⟩ : Fin (2 * K)).castSucc = ⟨m, by omega⟩ := rfl
      rw [hcast, hinc]
      dsimp only [Fin.succ_mk] at hprev ⊢
      linarith
  have hmap_mem : ∀ z ∈ closedNBWalks2K I E K,
      inc0 z ∈ signedPrimeProducts P ∧ inc z ∈ traceTuples P K ∧
      z 1 ∈ I ∧ z 1 - inc0 z ∈ I ∧ (∀ i : Fin (2 * K + 1), z 1 + partialSum (inc z) i ∈ I) ∧
      partialSum (inc z) ⟨2 * K, by omega⟩ = 0 ∧ inc z ⟨2 * K - 1, by omega⟩ ≠ inc0 z := by
    intro z hz
    obtain ⟨hzI_p, hfwd, hbwd, hz1, hzk⟩ := mem_filter.mp hz
    have hzI := Fintype.mem_piFinset.mp hzI_p
    have hstep_edge : ∀ i : Fin (2 * K),
        (z ⟨i.1 + 1, by omega⟩, z ⟨i.1 + 2, by omega⟩) ∈ E := by
      intro i
      by_cases hi : i.1 < K
      · exact hfwd.1 ⟨i.1 + 1, by omega⟩
      · have he := hbwd.1 ⟨2 * K - i.1, by omega⟩
        dsimp only [Fin.castSucc_mk, Fin.succ_mk] at he
        rw [dite_eq_right (by omega), dite_eq_right (by omega)] at he
        have h1 : (⟨2 * K + 2 - (2 * K - i.1), by omega⟩ : Fin (2 * K + 2)) = ⟨i.1 + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨2 * K + 2 - (2 * K - i.1 + 1), by omega⟩ : Fin (2 * K + 2)) = ⟨i.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, h2] at he
        have hmem := mem_filter.mp he
        refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hmem.1).2, (mem_product.mp hmem.1).1⟩, ?_⟩
        rw [show z ⟨i.1 + 2, by omega⟩ - z ⟨i.1 + 1, by omega⟩ =
          -(z ⟨i.1 + 1, by omega⟩ - z ⟨i.1 + 2, by omega⟩) by ring]
        exact neg_mem_signedPrimeProducts hmem.2
    have h0_mem : inc0 z ∈ signedPrimeProducts P := by
      have he0 := hfwd.1 0
      have h0e : (z ⟨(0 : Fin (K + 1)).castSucc.1, by omega⟩,
          z ⟨(0 : Fin (K + 1)).succ.1, by omega⟩) = (z 0, z 1) := by
        refine Prod.ext (congrArg z (Fin.ext (by simp))) (congrArg z (Fin.ext (by simp)))
      rw [h0e] at he0; exact (mem_filter.mp he0).2
    have hsum0 : partialSum (inc z) ⟨2 * K, by omega⟩ = 0 := by
      have := hz_pos z ⟨2 * K, by omega⟩
      linarith
    have hnb_end : inc z ⟨2 * K - 1, by omega⟩ ≠ inc0 z := by
      have hnb0 := hbwd.2 ⟨0, hK⟩
      dsimp only [Fin.castSucc_mk, Fin.succ_mk] at hnb0
      rw [dite_eq_left rfl, dite_eq_right (by omega)] at hnb0
      intro heq
      dsimp only [inc, inc0] at heq
      have hidx1 : (⟨2 * K - 1 + 2, by omega⟩ : Fin (2 * K + 2)) = ⟨2 * K + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨2 * K - 1 + 1, by omega⟩ : Fin (2 * K + 2)) = ⟨2 * K, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx3 : (⟨2 * K + 2 - (0 + 1 + 1), by omega⟩ : Fin (2 * K + 2)) = ⟨2 * K, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2, ← hz1] at heq
      rw [hidx3] at hnb0
      exact hnb0 (by linarith)
    refine ⟨h0_mem, ?_, hzI 1, by simpa [inc0] using hzI 0,
      fun i => by rw [← hz_pos z i]; exact hzI _, hsum0, hnb_end⟩
    rw [traceTuples, mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun i => (mem_filter.mp (hstep_edge i)).2, fun i hi => ?_⟩
    dsimp only [inc]
    have hneg_iff : z ⟨i.1 + 1 + 2, by omega⟩ - z ⟨i.1 + 1 + 1, by omega⟩ =
        -(z ⟨i.1 + 2, by omega⟩ - z ⟨i.1 + 1, by omega⟩) ↔
        z ⟨i.1 + 1 + 2, by omega⟩ = z ⟨i.1 + 1, by omega⟩ := ⟨fun h => by linarith, fun h => by linarith⟩
    rw [hneg_iff]
    constructor
    · intro heq
      by_contra hneK
      rcases lt_or_gt_of_ne hneK with hlt | hgt
      · exact hfwd.2 ⟨i.1 + 1, by omega⟩ heq.symm
      · have hnb := hbwd.2 ⟨2 * K - 1 - i.1, by omega⟩
        dsimp only [Fin.castSucc_mk, Fin.succ_mk] at hnb
        rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hnb
        have ha1 : (⟨2 * K + 2 - (2 * K - 1 - i.1), by omega⟩ : Fin (2 * K + 2)) =
            ⟨i.1 + 1 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have ha2 : (⟨2 * K + 2 - (2 * K - 1 - i.1 + 1 + 1), by omega⟩ : Fin (2 * K + 2)) =
            ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ha1, ha2] at hnb; exact hnb heq
    · intro hKeq
      have ha1 : (⟨i.1 + 1 + 2, by omega⟩ : Fin (2 * K + 2)) = ⟨K + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have ha2 : (⟨i.1 + 1, by omega⟩ : Fin (2 * K + 2)) = ⟨K, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [ha1, ha2]; exact (hzk (by omega)).symm
  -- Fiber over (d₀, d) ∈ T = (±D) × traceTuples P K
  set T := signedPrimeProducts P ×ˢ traceTuples P K
  have hfiber : ∑ z ∈ closedNBWalks2K I E K,
        ∏ i : Fin (2 * K), w (z ⟨i.1 + 1, by omega⟩) (z ⟨i.1 + 2, by omega⟩) =
      ∑ t ∈ T, ∑ z ∈ (closedNBWalks2K I E K).filter (fun z => (inc0 z, inc z) = t),
        ∏ i : Fin (2 * K), w (z ⟨i.1 + 1, by omega⟩) (z ⟨i.1 + 2, by omega⟩) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z => (inc0 z, inc z))]
    intro z hz; exact mem_product.mpr ⟨(hmap_mem z hz).1, (hmap_mem z hz).2.1⟩
  rw [hfiber]
  let badN : (Fin (2 * K) → ℤ) → ℤ → Finset ℤ := fun d d₀ =>
    I.filter fun n => ¬ (n - d₀ ∈ I ∧ ∀ i : Fin (2 * K + 1), n + partialSum d i ∈ I)
  have hbad_card : ∀ t ∈ T, (badN t.2 t.1).card ≤ 2 * ((2 * K + 1) * H_max) := by
    intro t ht
    have ht0 : t.1.natAbs ≤ H_max := hHmax _ (mem_signedPrimeProducts_iff.mp (mem_product.mp ht).1)
    have htd : ∀ k : Fin (2 * K), (t.2 k).natAbs ≤ H_max := fun k =>
      hHmax _ (mem_signedPrimeProducts_iff.mp (Fintype.mem_piFinset.mp
        (mem_filter.mp (mem_product.mp ht).2).1 k))
    calc (badN t.2 t.1).card
        ≤ (I.filter fun n : ℤ => n - (((2 * K + 1) * H_max : ℕ) : ℤ) < a ∨
            b < n + (((2 * K + 1) * H_max : ℕ) : ℤ)).card := by
          refine Finset.card_le_card fun n hn => ?_
          simp only [badN, mem_filter] at hn ⊢
          refine ⟨hn.1, ?_⟩
          by_contra hgood; push Not at hgood
          apply hn.2
          have hB_le : (H_max : ℤ) ≤ (((2 * K + 1) * H_max : ℕ) : ℤ) := by push_cast; nlinarith
          have h2K_le : ((2 * K : ℕ) : ℤ) * (H_max : ℤ) ≤ (((2 * K + 1) * H_max : ℕ) : ℤ) := by
            push_cast; nlinarith
          have ht0' : |t.1| ≤ (H_max : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast ht0
          refine ⟨mem_Icc.mpr ⟨by linarith [(abs_le.mp ht0').2], by linarith [(abs_le.mp ht0').1]⟩,
            fun i => ?_⟩
          have hps := abs_partialSum_le htd i
          exact mem_Icc.mpr ⟨by linarith [(abs_le.mp hps).1], by linarith [(abs_le.mp hps).2]⟩
      _ ≤ 2 * ((2 * K + 1) * H_max) := card_boundary_Icc_le a b
  have hfiber_le : ∀ t ∈ T,
      ∑ z ∈ (closedNBWalks2K I E K).filter (fun z => (inc0 z, inc z) = t),
        ∏ i : Fin (2 * K), w (z ⟨i.1 + 1, by omega⟩) (z ⟨i.1 + 2, by omega⟩) ≤
      |∑ n ∈ I.filter (fun n => ∀ i : Fin (2 * K + 1), n + partialSum t.2 i ∈ Y),
        ∏ i : Fin (2 * K), ∏ j : Fin J',
          centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)| +
      ((badN t.2 t.1).card : ℝ) := by
    intro t ht
    have ht0 : t.1 ∈ signedPrimeProducts P := (mem_product.mp ht).1
    have ht_trace : IsTraceTuple K t.2 := (mem_filter.mp (mem_product.mp ht).2).2
    have htd : ∀ i : Fin (2 * K), t.2 i ∈ signedPrimeProducts P :=
      Fintype.mem_piFinset.mp (mem_filter.mp (mem_product.mp ht).2).1
    set Fz := (closedNBWalks2K I E K).filter (fun z => (inc0 z, inc z) = t)
    by_cases hglob : partialSum t.2 ⟨2 * K, by omega⟩ = 0 ∧
        t.2 ⟨2 * K - 1, by omega⟩ ≠ t.1 ∧ t.2 ⟨0, by omega⟩ ≠ -t.1
    · set Sn := I.filter (fun n => n - t.1 ∈ I ∧ ∀ i : Fin (2 * K + 1), n + partialSum t.2 i ∈ I)
      set SnY := Sn.filter (fun n => ∀ i : Fin (2 * K + 1), n + partialSum t.2 i ∈ Y)
      have hFz_bij : ∑ z ∈ Fz,
            ∏ i : Fin (2 * K), w (z ⟨i.1 + 1, by omega⟩) (z ⟨i.1 + 2, by omega⟩) =
          ∑ n ∈ Sn, ∏ i : Fin (2 * K),
            w (n + partialSum t.2 i.castSucc) (n + partialSum t.2 i.succ) := by
        refine Finset.sum_bij (fun z _ => z 1) ?_ ?_ ?_ ?_
        · intro z hz
          have hm := hmap_mem z (mem_filter.mp hz).1
          have ht1 : inc0 z = t.1 := congrArg Prod.fst (mem_filter.mp hz).2
          have ht2 : inc z = t.2 := congrArg Prod.snd (mem_filter.mp hz).2
          exact mem_filter.mpr ⟨hm.2.2.1, ht1 ▸ hm.2.2.2.1, fun i => ht2 ▸ hm.2.2.2.2.1 i⟩
        · intro z₁ hz₁ z₂ hz₂ h1
          have hinc0 : inc0 z₁ = inc0 z₂ :=
            (congrArg Prod.fst (mem_filter.mp hz₁).2).trans (congrArg Prod.fst (mem_filter.mp hz₂).2).symm
          have hinc : inc z₁ = inc z₂ :=
            (congrArg Prod.snd (mem_filter.mp hz₁).2).trans (congrArg Prod.snd (mem_filter.mp hz₂).2).symm
          funext i
          by_cases hi0 : i.1 = 0
          · have : i = 0 := Fin.ext hi0; rw [this]; dsimp only [inc0] at hinc0; linarith
          · have hidx : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx, hz_pos z₁ ⟨i.1 - 1, by omega⟩, hz_pos z₂ ⟨i.1 - 1, by omega⟩, h1, hinc]
        · intro n hn
          obtain ⟨hnI, hnd0I, hnbI⟩ := mem_filter.mp hn
          let z : Fin (2 * K + 2) → ℤ := fun i =>
            if h0 : i.1 = 0 then n - t.1 else n + partialSum t.2 ⟨i.1 - 1, by omega⟩
          have hz0_eq : z 0 = n - t.1 := by simp [z]
          have hz1_eq : z 1 = n := by
            have h1v : (1 : Fin (2 * K + 2)).1 = 1 := by simp
            dsimp only [z]; rw [dite_eq_right (by rw [h1v]; omega)]
            have h0' : (⟨(1 : Fin (2 * K + 2)).1 - 1, by omega⟩ : Fin (2 * K + 1)) = 0 :=
              Fin.ext (by dsimp only; rw [h1v]; rfl)
            rw [h0', partialSum_zero, add_zero]
          have hz_ne0 : ∀ (m : ℕ) (hm : m < 2 * K + 2) (h0 : m ≠ 0),
              z ⟨m, hm⟩ = n + partialSum t.2 ⟨m - 1, by omega⟩ := fun m hm h0 => by
            dsimp only [z]; exact dite_eq_right h0
          refine ⟨z, ?_, hz1_eq⟩
          have hz_step : ∀ i : Fin (2 * K),
              z ⟨i.1 + 2, by omega⟩ - z ⟨i.1 + 1, by omega⟩ = t.2 i := by
            intro i
            rw [hz_ne0 (i.1 + 2) (by omega) (by omega), hz_ne0 (i.1 + 1) (by omega) (by omega)]
            have h1 : (⟨i.1 + 2 - 1, by omega⟩ : Fin (2 * K + 1)) = i.succ := Fin.ext (by dsimp)
            have h2 : (⟨i.1 + 1 - 1, by omega⟩ : Fin (2 * K + 1)) = i.castSucc := Fin.ext (by dsimp)
            rw [h1, h2, partialSum_succ]; ring
          have hz2K1_eq : z ⟨2 * K + 1, by omega⟩ = n := by
            rw [hz_ne0 (2 * K + 1) (by omega) (by omega)]
            have hidx : (⟨2 * K + 1 - 1, by omega⟩ : Fin (2 * K + 1)) = ⟨2 * K, by omega⟩ :=
              Fin.ext (by dsimp)
            rw [hidx, hglob.1, add_zero]
          have hzk_eq : z ⟨K, by omega⟩ = z ⟨K + 2, by omega⟩ := by
            have h1 := hz_step ⟨K - 1, by omega⟩
            have h2 := hz_step ⟨K, by omega⟩
            have htrK := (ht_trace ⟨K - 1, by omega⟩ (by dsimp; omega)).mpr (by dsimp; omega)
            have ha : (⟨K - 1 + 1, by omega⟩ : Fin (2 * K)) = ⟨K, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [ha] at htrK
            have hb1 : (⟨K - 1 + 2, by omega⟩ : Fin (2 * K + 2)) = ⟨K + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hb2 : (⟨K - 1 + 1, by omega⟩ : Fin (2 * K + 2)) = ⟨K, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hb1, hb2] at h1; linarith
          have hzI_all : ∀ i : Fin (2 * K + 2), z i ∈ I := fun i => by
            dsimp only [z]; split_ifs <;> [exact hnd0I; exact hnbI _]
          rw [mem_filter, closedNBWalks2K, mem_filter]
          refine ⟨⟨Fintype.mem_piFinset.mpr hzI_all,
            ⟨fun i => ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩,
            hz1_eq.trans hz2K1_eq.symm, fun _ => hzk_eq⟩, Prod.ext ?_ ?_⟩
          · dsimp only
            by_cases hi0 : i.1 = 0
            · have hi : i = 0 := Fin.ext hi0; rw [hi]
              have he0 : (z ⟨(0 : Fin (K + 1)).castSucc.1, by omega⟩,
                  z ⟨(0 : Fin (K + 1)).succ.1, by omega⟩) = (n - t.1, n) :=
                Prod.ext
                  ((congrArg z (show (⟨(0 : Fin (K + 1)).castSucc.1, by omega⟩ : Fin (2 * K + 2)) = 0 from
                    Fin.ext (by simp))).trans hz0_eq)
                  ((congrArg z (show (⟨(0 : Fin (K + 1)).succ.1, by omega⟩ : Fin (2 * K + 2)) = 1 from
                    Fin.ext (by simp))).trans hz1_eq)
              rw [he0]
              exact mem_filter.mpr ⟨mem_product.mpr ⟨hnd0I, hnI⟩, by simpa using ht0⟩
            · refine mem_filter.mpr ⟨mem_product.mpr ⟨by dsimp only; exact hzI_all _,
                by dsimp only; exact hzI_all _⟩, ?_⟩
              dsimp only
              have hst := hz_step ⟨i.1 - 1, by omega⟩
              have ha : (⟨i.1 - 1 + 2, by omega⟩ : Fin (2 * K + 2)) = ⟨i.succ.1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hb : (⟨i.1 - 1 + 1, by omega⟩ : Fin (2 * K + 2)) = ⟨i.castSucc.1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [ha, hb] at hst; rw [hst]; exact htd _
          · by_cases hi0 : i.1 = 0
            · intro heq; dsimp only at heq; apply hglob.2.2
              have h1 := hz_step ⟨0, by omega⟩
              have ha : (⟨0 + 2, by omega⟩ : Fin (2 * K + 2)) = ⟨i.succ.succ.1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hb : (⟨0 + 1, by omega⟩ : Fin (2 * K + 2)) = 1 := Fin.ext (by simp)
              have hc' : (⟨i.castSucc.castSucc.1, by omega⟩ : Fin (2 * K + 2)) = 0 :=
                Fin.ext (by dsimp; omega)
              rw [ha, hb, hz1_eq] at h1; rw [hc', hz0_eq] at heq; linarith
            · intro heq
              dsimp only at heq
              have h1 := hz_step ⟨i.1 - 1, by omega⟩
              have h2 := hz_step ⟨i.1, by omega⟩
              have htr := (ht_trace ⟨i.1 - 1, by omega⟩ (by dsimp; omega)).mp
              have ha1 : (⟨i.1 - 1 + 2, by omega⟩ : Fin (2 * K + 2)) = ⟨i.1 + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have ha2 : (⟨i.1 - 1 + 1, by omega⟩ : Fin (2 * K + 2)) = ⟨i.1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hb1 : (⟨i.castSucc.castSucc.1, by omega⟩ : Fin (2 * K + 2)) = ⟨i.1, by omega⟩ :=
                Fin.ext (by dsimp)
              have hb2 : (⟨i.succ.succ.1, by omega⟩ : Fin (2 * K + 2)) = ⟨i.1 + 2, by omega⟩ :=
                Fin.ext (by dsimp)
              rw [ha1, ha2] at h1; rw [hb1, hb2] at heq
              dsimp only at h2
              have hneg : t.2 ⟨i.1 - 1 + 1, by omega⟩ = -t.2 ⟨i.1 - 1, by omega⟩ := by
                have hc' : (⟨i.1 - 1 + 1, by omega⟩ : Fin (2 * K)) = ⟨i.1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hc']; linarith
              have hK := htr hneg
              dsimp only at hK; omega
          · by_cases hi0 : i.1 = 0
            · have hcs0 : i.castSucc.1 = 0 := hi0
              have hsu0 : i.succ.1 ≠ 0 := by dsimp; omega
              dsimp only
              rw [dite_eq_left hcs0, dite_eq_right hsu0]
              have ha : (⟨2 * K + 2 - i.succ.1, by omega⟩ : Fin (2 * K + 2)) = ⟨2 * K + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [ha, hz0_eq, hz2K1_eq]
              exact mem_filter.mpr ⟨mem_product.mpr ⟨hnd0I, hnI⟩, by simpa using ht0⟩
            · have hcs0 : i.castSucc.1 ≠ 0 := hi0
              have hsu0 : i.succ.1 ≠ 0 := by dsimp; omega
              dsimp only
              rw [dite_eq_right hcs0, dite_eq_right hsu0]
              have ha : (⟨2 * K + 2 - i.castSucc.1, by omega⟩ : Fin (2 * K + 2)) =
                  ⟨2 * K - i.1 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb : (⟨2 * K + 2 - i.succ.1, by omega⟩ : Fin (2 * K + 2)) =
                  ⟨2 * K - i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha, hb]
              refine mem_filter.mpr ⟨mem_product.mpr ⟨by dsimp only; exact hzI_all _,
                by dsimp only; exact hzI_all _⟩, ?_⟩
              dsimp only
              have hst := hz_step ⟨2 * K - i.1, by omega⟩
              rw [show z ⟨2 * K - i.1 + 1, by omega⟩ - z ⟨2 * K - i.1 + 2, by omega⟩ =
                -t.2 ⟨2 * K - i.1, by omega⟩ by linarith]
              exact neg_mem_signedPrimeProducts (htd _)
          · by_cases hi0 : i.1 = 0
            · have hcc0 : i.castSucc.castSucc.1 = 0 := hi0
              have hss0 : i.succ.succ.1 ≠ 0 := by dsimp; omega
              dsimp only
              rw [dite_eq_left hcc0, dite_eq_right hss0]
              intro heq; apply hglob.2.1
              have hst := hz_step ⟨2 * K - 1, by omega⟩
              have ha : (⟨2 * K - 1 + 2, by omega⟩ : Fin (2 * K + 2)) = ⟨2 * K + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hb : (⟨2 * K - 1 + 1, by omega⟩ : Fin (2 * K + 2)) = ⟨2 * K, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hc' : (⟨2 * K + 2 - i.succ.succ.1, by omega⟩ : Fin (2 * K + 2)) = ⟨2 * K, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [ha, hb, hz2K1_eq] at hst; rw [hc', hz0_eq] at heq; linarith
            · have hcc0 : i.castSucc.castSucc.1 ≠ 0 := hi0
              have hss0 : i.succ.succ.1 ≠ 0 := by dsimp; omega
              dsimp only
              rw [dite_eq_right hcc0, dite_eq_right hss0]
              intro heq
              have h1 := hz_step ⟨2 * K - i.1 - 1, by omega⟩
              have h2 := hz_step ⟨2 * K - i.1, by omega⟩
              have ha1 : (⟨2 * K - i.1 - 1 + 2, by omega⟩ : Fin (2 * K + 2)) =
                  ⟨2 * K - i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have ha2 : (⟨2 * K - i.1 - 1 + 1, by omega⟩ : Fin (2 * K + 2)) =
                  ⟨2 * K - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb1 : (⟨2 * K + 2 - i.castSucc.castSucc.1, by omega⟩ : Fin (2 * K + 2)) =
                  ⟨2 * K - i.1 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb2 : (⟨2 * K + 2 - i.succ.succ.1, by omega⟩ : Fin (2 * K + 2)) =
                  ⟨2 * K - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha1, ha2] at h1; rw [hb1, hb2] at heq
              have htr := (ht_trace ⟨2 * K - i.1 - 1, by omega⟩ (by dsimp; omega)).mp
              have hneg : t.2 ⟨2 * K - i.1 - 1 + 1, by omega⟩ = -t.2 ⟨2 * K - i.1 - 1, by omega⟩ := by
                have hc' : (⟨2 * K - i.1 - 1 + 1, by omega⟩ : Fin (2 * K)) = ⟨2 * K - i.1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hc']; linarith
              have hK := htr hneg
              dsimp only at hK; omega
          · dsimp only [inc0]; rw [hz1_eq, hz0_eq]; ring
          · funext i; exact hz_step i
        · intro z hz
          have ht2 : inc z = t.2 := congrArg Prod.snd (mem_filter.mp hz).2
          refine Finset.prod_congr rfl fun i _ => ?_
          have h1 : z ⟨i.1 + 1, by omega⟩ = z 1 + partialSum t.2 i.castSucc := by
            rw [← ht2]; exact hz_pos z i.castSucc
          have h2 : z ⟨i.1 + 2, by omega⟩ = z 1 + partialSum t.2 i.succ := by
            rw [← ht2]; exact hz_pos z i.succ
          rw [h1, h2]
      rw [hFz_bij]
      have hSn_to_SnY : ∑ n ∈ Sn, ∏ i : Fin (2 * K),
            w (n + partialSum t.2 i.castSucc) (n + partialSum t.2 i.succ) =
          (∏ i : Fin (2 * K), c (t.2 i).natAbs) *
          ∑ n ∈ SnY, ∏ i : Fin (2 * K), ∏ j : Fin J',
            centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Sn
            (fun n => ∀ i : Fin (2 * K + 1), n + partialSum t.2 i ∈ Y)]
        have hzero : ∑ n ∈ Sn.filter (fun n => ¬ ∀ i : Fin (2 * K + 1), n + partialSum t.2 i ∈ Y),
            ∏ i : Fin (2 * K), w (n + partialSum t.2 i.castSucc) (n + partialSum t.2 i.succ) = 0 := by
          refine sum_eq_zero fun n hn => ?_
          have hnotY := (mem_filter.mp hn).2; push Not at hnotY
          obtain ⟨i₀, hi₀⟩ := hnotY
          by_cases hi : i₀.1 < 2 * K
          · refine Finset.prod_eq_zero (mem_univ ⟨i₀.1, hi⟩) ?_
            have hca : (⟨i₀.1, hi⟩ : Fin (2 * K)).castSucc = i₀ := Fin.ext rfl
            rw [hca]; unfold w centeredWeight; rw [ite_eq_right]; tauto
          · refine Finset.prod_eq_zero (mem_univ ⟨2 * K - 1, by omega⟩) ?_
            have hsu : (⟨2 * K - 1, by omega⟩ : Fin (2 * K)).succ = i₀ := Fin.ext (by dsimp; omega)
            rw [hsu]; unfold w centeredWeight; rw [ite_eq_right]; tauto
        rw [hzero, add_zero, Finset.mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hnSn := (mem_filter.mp hn).1
        have hnY := (mem_filter.mp hn).2
        have hnbI := (mem_filter.mp hnSn).2.2
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hsub : (n + partialSum t.2 i.succ) - (n + partialSum t.2 i.castSucc) = t.2 i := by
          rw [partialSum_succ]; ring
        have hw_eq := centeredWeight_eq_right (c := c) hP Y I (hnbI i.castSucc) (hnbI i.succ)
          (hnY i.castSucc) (hnY i.succ) (hsub.symm ▸ htd i)
        rw [hsub] at hw_eq; exact hw_eq
      rw [hSn_to_SnY]
      set FullY := I.filter (fun n => ∀ i : Fin (2 * K + 1), n + partialSum t.2 i ∈ Y)
      have hSnY_sub : SnY ⊆ FullY := fun n hn => by
        simp only [SnY, Sn, FullY, mem_filter] at hn ⊢; exact ⟨hn.1.1, hn.2⟩
      have hdiff_sub : FullY \ SnY ⊆ badN t.2 t.1 := fun n hn => by
        simp only [mem_sdiff, FullY, SnY, Sn, badN, mem_filter] at hn ⊢
        refine ⟨hn.1.1, fun hgood => hn.2 ⟨⟨hn.1.1, hgood⟩, hn.1.2⟩⟩
      have hprod_c_le : |∏ i : Fin (2 * K), c (t.2 i).natAbs| ≤ 1 := by
        rw [Finset.abs_prod]
        have hgen : ∀ s : Finset (Fin (2 * K)), ∏ i ∈ s, |c (t.2 i).natAbs| ≤ 1 := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have hnn : 0 ≤ ∏ i ∈ s, |c (t.2 i).natAbs| := Finset.prod_nonneg fun _ _ => abs_nonneg _
            nlinarith [hc (t.2 a).natAbs, abs_nonneg (c (t.2 a).natAbs)]
        exact hgen Finset.univ
      have hdiff_le : |∑ n ∈ FullY \ SnY, ∏ i : Fin (2 * K), ∏ j : Fin J',
            centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)| ≤
          ((badN t.2 t.1).card : ℝ) := by
        calc |∑ n ∈ FullY \ SnY, ∏ i : Fin (2 * K), ∏ j : Fin J',
                centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)|
            ≤ ∑ n ∈ FullY \ SnY, |∏ i : Fin (2 * K), ∏ j : Fin J',
                centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ FullY \ SnY, (1 : ℝ) := by
              refine sum_le_sum fun n _ => ?_
              rw [Finset.abs_prod]
              have hgen : ∀ s : Finset (Fin (2 * K)),
                  ∏ i ∈ s, |∏ j : Fin J', centeredFactor (dPrime P (t.2 i) j)
                    (n + partialSum t.2 i.succ)| ≤ 1 := fun s => by
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha]
                  have ha' := abs_prod_centeredFactor_le_one hP (htd a) (n + partialSum t.2 a.succ)
                  have hnn : 0 ≤ ∏ i ∈ s, |∏ j : Fin J', centeredFactor (dPrime P (t.2 i) j)
                      (n + partialSum t.2 i.succ)| := Finset.prod_nonneg fun _ _ => abs_nonneg _
                  nlinarith [abs_nonneg (∏ j : Fin J', centeredFactor (dPrime P (t.2 a) j)
                    (n + partialSum t.2 a.succ))]
              exact hgen Finset.univ
          _ = ((FullY \ SnY).card : ℝ) := by simp
          _ ≤ ((badN t.2 t.1).card : ℝ) := by exact_mod_cast Finset.card_le_card hdiff_sub
      have hsplit_Y : ∑ n ∈ SnY, ∏ i : Fin (2 * K), ∏ j : Fin J',
            centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ) =
          (∑ n ∈ FullY, ∏ i : Fin (2 * K), ∏ j : Fin J',
            centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)) -
          ∑ n ∈ FullY \ SnY, ∏ i : Fin (2 * K), ∏ j : Fin J',
            centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ) := by
        rw [← Finset.sum_sdiff hSnY_sub]; ring
      calc (∏ i : Fin (2 * K), c (t.2 i).natAbs) *
            ∑ n ∈ SnY, ∏ i : Fin (2 * K), ∏ j : Fin J',
              centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)
          ≤ |(∏ i : Fin (2 * K), c (t.2 i).natAbs) *
            ∑ n ∈ SnY, ∏ i : Fin (2 * K), ∏ j : Fin J',
              centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)| := le_abs_self _
        _ = |∏ i : Fin (2 * K), c (t.2 i).natAbs| *
            |∑ n ∈ SnY, ∏ i : Fin (2 * K), ∏ j : Fin J',
              centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)| := abs_mul _ _
        _ ≤ 1 * |∑ n ∈ SnY, ∏ i : Fin (2 * K), ∏ j : Fin J',
              centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)| := by gcongr
        _ = |∑ n ∈ SnY, ∏ i : Fin (2 * K), ∏ j : Fin J',
              centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)| := one_mul _
        _ ≤ |∑ n ∈ FullY, ∏ i : Fin (2 * K), ∏ j : Fin J',
              centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)| +
            |∑ n ∈ FullY \ SnY, ∏ i : Fin (2 * K), ∏ j : Fin J',
              centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)| := by
            rw [hsplit_Y]; exact abs_sub _ _
        _ ≤ |∑ n ∈ FullY, ∏ i : Fin (2 * K), ∏ j : Fin J',
              centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)| +
            ((badN t.2 t.1).card : ℝ) := by linarith
    · have hemp : Fz = ∅ := by
        ext z; simp only [Fz, mem_filter, notMem_empty, iff_false]
        rintro ⟨hzC, hzt⟩
        have hm := hmap_mem z hzC
        have ht1 : inc0 z = t.1 := congrArg Prod.fst hzt
        have ht2 : inc z = t.2 := congrArg Prod.snd hzt
        apply hglob
        refine ⟨ht2 ▸ hm.2.2.2.2.2.1, ht1 ▸ ht2 ▸ hm.2.2.2.2.2.2, ?_⟩
        have hnb0 := (mem_filter.mp hzC).2.1.2 ⟨0, hK⟩
        intro heq; apply hnb0
        have hst : z ⟨2, by omega⟩ - z 1 = t.2 ⟨0, by omega⟩ := by
          have h1 : (⟨0 + 1, by omega⟩ : Fin (2 * K + 2)) = 1 := Fin.ext (by simp)
          rw [← ht2]; dsimp only [inc]; rw [h1]
        have h0 : z 1 - z 0 = t.1 := ht1
        have h0' : (⟨(⟨0, hK⟩ : Fin K).castSucc.castSucc.1, by omega⟩ : Fin (2 * K + 2)) = 0 :=
          Fin.ext (by simp)
        have h2' : (⟨(⟨0, hK⟩ : Fin K).succ.succ.1, by omega⟩ : Fin (2 * K + 2)) = ⟨2, by omega⟩ :=
          Fin.ext (by simp)
        dsimp only at hnb0 ⊢
        rw [h0', h2']; linarith
      rw [hemp, sum_empty]; positivity
  calc ∑ t ∈ T, ∑ z ∈ (closedNBWalks2K I E K).filter (fun z => (inc0 z, inc z) = t),
          ∏ i : Fin (2 * K), w (z ⟨i.1 + 1, by omega⟩) (z ⟨i.1 + 2, by omega⟩)
      ≤ ∑ t ∈ T, (|∑ n ∈ I.filter (fun n => ∀ i : Fin (2 * K + 1), n + partialSum t.2 i ∈ Y),
            ∏ i : Fin (2 * K), ∏ j : Fin J',
              centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)| +
          ((badN t.2 t.1).card : ℝ)) := sum_le_sum hfiber_le
    _ = (∑ t ∈ T, |∑ n ∈ I.filter (fun n => ∀ i : Fin (2 * K + 1), n + partialSum t.2 i ∈ Y),
            ∏ i : Fin (2 * K), ∏ j : Fin J',
              centeredFactor (dPrime P (t.2 i) j) (n + partialSum t.2 i.succ)|) +
        (∑ t ∈ T, ((badN t.2 t.1).card : ℝ)) := Finset.sum_add_distrib
    _ ≤ ((signedPrimeProducts P).card : ℝ) *
          (∑ d ∈ traceTuples P K,
            |∑ n ∈ I.filter (fun n => ∀ i : Fin (2 * K + 1), n + partialSum d i ∈ Y),
              ∏ i : Fin (2 * K), ∏ j : Fin J',
                centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)|) +
        4 * ((2 * K + 1 : ℕ) : ℝ) * (H_max : ℝ) *
          ((signedPrimeProducts P).card : ℝ) ^ (2 * K + 1) := by
        apply add_le_add
        · rw [Finset.sum_product]
          simp only [Finset.sum_const, nsmul_eq_mul, le_refl]
        · calc ∑ t ∈ T, ((badN t.2 t.1).card : ℝ)
              ≤ ∑ _t ∈ T, (2 * (((2 * K + 1) * H_max : ℕ) : ℝ)) :=
                sum_le_sum fun t ht => by exact_mod_cast hbad_card t ht
            _ = (T.card : ℝ) * (2 * (((2 * K + 1) * H_max : ℕ) : ℝ)) := by simp
            _ ≤ ((signedPrimeProducts P).card : ℝ) ^ (2 * K + 1) *
                  (4 * ((2 * K + 1 : ℕ) : ℝ) * (H_max : ℝ)) := by
                have hT_card : T.card ≤ (signedPrimeProducts P).card ^ (2 * K + 1) := by
                  rw [Finset.card_product, pow_succ']
                  refine Nat.mul_le_mul_left _ ?_
                  calc (traceTuples P K).card
                      ≤ (Fintype.piFinset (fun _ : Fin (2 * K) => signedPrimeProducts P)).card :=
                        Finset.card_filter_le _ _
                    _ = (signedPrimeProducts P).card ^ (2 * K) := by
                        rw [Fintype.card_piFinset]; simp
                have hT_R : (T.card : ℝ) ≤ ((signedPrimeProducts P).card : ℝ) ^ (2 * K + 1) := by
                  exact_mod_cast hT_card
                have h24 : 2 * (((2 * K + 1) * H_max : ℕ) : ℝ) ≤
                    4 * ((2 * K + 1 : ℕ) : ℝ) * (H_max : ℝ) := by push_cast; nlinarith
                exact mul_le_mul hT_R h24 (by positivity) (by positivity)
            _ = 4 * ((2 * K + 1 : ℕ) : ℝ) * (H_max : ℝ) *
                  ((signedPrimeProducts P).card : ℝ) ^ (2 * K + 1) := by ring

/-- Concrete non-vacuity witness for `pilatte_lemma_5_4` at `J' = 1, P = {3}, K = 1, c = -1`. -/
example (a b : ℤ) :
    let P : Fin 1 → Finset ℕ := fun _ => {3}
    let I := Finset.Icc a b
    let E := primeDirEdges P I
    let w := centeredWeight (fun _ => -1) P Set.univ I
    Matrix.trace ((nbMatrix E w ^ 1)ᵀ * (nbMatrix E w ^ 1)) ≤
      ((signedPrimeProducts P).card : ℝ) *
        (∑ d ∈ traceTuples P 1,
          |∑ n ∈ I.filter (fun n => ∀ i : Fin (2 * 1 + 1), n + partialSum d i ∈ Set.univ),
            ∏ i : Fin (2 * 1), ∏ j : Fin 1,
              centeredFactor (dPrime P (d i) j) (n + partialSum d i.succ)|) +
      4 * ((2 * 1 + 1 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) * ((signedPrimeProducts P).card : ℝ) ^ (2 * 1 + 1) := by
  have hP : PrimeFamily (J' := 1) (fun _ => ({3} : Finset ℕ)) 2 5 1 :=
    ⟨fun _ p hp => by simp at hp; subst hp; exact ⟨by decide, by norm_num, by norm_num⟩,
     fun j₁ j₂ hne => False.elim (hne (Subsingleton.elim j₁ j₂)),
     fun _ => by simp; norm_num⟩
  have hHmax : ∀ d ∈ primeProducts (J' := 1) (fun _ => ({3} : Finset ℕ)), d ≤ 3 := by
    intro d hd; obtain ⟨f, hf, rfl⟩ := mem_primeProducts_iff.mp hd
    have h0 : f 0 = 3 := by simpa using hf 0
    simp [h0]
  dsimp only
  have h := pilatte_lemma_5_4 (c := fun _ => -1) (H_max := 3) hP hHmax
    (fun _ => by norm_num) Set.univ a b (K := 1) le_rfl
  simpa only [Finset.filter_true_of_mem (fun _ _ => fun _ => Set.mem_univ _)] using h

end

end BallotBessel.PilatteWalks
