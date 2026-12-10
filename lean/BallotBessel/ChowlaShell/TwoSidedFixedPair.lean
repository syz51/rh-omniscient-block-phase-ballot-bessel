/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TwoSidedSingleShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Master Fixed-Pair 2-Sided Plancherel Shell Decomposition (`TwoSidedFixedPair`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) fixed-pair
decomposition `two_sided_fixed_pair_bound`, bounding
`‖(1/T₀) ∫_ℝ W(t/T₀) D_sh(t; ω₁) conj(D_sh(t; ω₂)) dt - (6/π²) shellInnerProd a b V ω₁ ω₂‖`
by the explicit sum of:
1. Diagonal squarefree asymptotic error `O(1 / √T₀)` (`shell_diagonal_asymptotic`),
2. Large-shift tail `|m - n| > R_cut` (`two_sided_large_shift_tail`),
3. Small-shift boundary error `O(R_cut² / T₀)` + Abel error `∑_{h=1}^{R_cut} h * abelErr h c_A c_B T₀`
   (`two_sided_single_shift_bound` applied to both `m = n + h` and `n = m + h` via `pairKernel_conj`).
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
open HardGapBarrier1.ShellLowerBound

noncomputable section

/-- **Master Fixed-Pair 2-Sided Shell Covariance Bound (`two_sided_fixed_pair_bound`):**
For any `0 < a < b`, `M_V`-bounded `L_V`-Lipschitz continuous `V` on `[a, b]`, `0 ≤ ω₁, ω₂`,
`0 < T₀`, `1 ≤ R_cut`, and `8 ≤ a * e^{min ω₁ ω₂} T₀ / (2π)`:
`‖(1/T₀) ∫_ℝ W(t/T₀) D_sh(t; ω₁) conj(D_sh(t; ω₂)) dt - (6/π²) shellInnerProd a b V ω₁ ω₂‖`
is bounded by explicit diagonal + large-shift tail + small-shift `abelErr` terms. -/
theorem two_sided_fixed_pair_bound {a b M_V L_V T₀ ω₁ ω₂ : ℝ} {R_cut : ℕ}
    (ha : 0 < a) (hab : a < b) (hMV : 0 ≤ M_V) (hLV : 0 ≤ L_V) (hT : 0 < T₀)
    (hω1 : 0 ≤ ω₁) (hω2 : 0 ≤ ω₂) (hR : 1 ≤ R_cut)
    (hX_ge : 8 ≤ a * (Real.exp (min ω₁ ω₂) * T₀ / (2 * Real.pi)))
    {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc a b))
    (hV_bd : ∀ x ∈ Set.Icc a b, |V x| ≤ M_V)
    (hV_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |V x - V y| ≤ L_V * |x - y|) :
    let c_A : ℝ := max (a * Real.exp ω₁) (a * Real.exp ω₂) / (2 * Real.pi)
    let c_B : ℝ := min (b * Real.exp ω₁) (b * Real.exp ω₂) / (2 * Real.pi)
    ‖(((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
        (fejerWindowShifted (t / T₀) : ℂ) *
          shellPolyWeight a b V ω₁ T₀ t * starRingEnd ℂ (shellPolyWeight a b V ω₂ T₀ t)) -
      (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁ ω₂ : ℝ) : ℂ)‖ ≤
      24 * (M_V ^ 2 + 2 * M_V * L_V * b * (b / a)) * (b / a) ^ 2 / Real.sqrt (a * T₀ / (2 * Real.pi)) +
      2 * M_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2) * Real.exp (2 * max ω₁ ω₂) / (R_cut : ℝ) +
      (8 * M_V ^ 2 * (2 * Real.pi / a)) * (R_cut : ℝ) ^ 2 / T₀ +
      (if c_A < c_B then
        2 * (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 *
          ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h c_A c_B T₀ else 0) := by
  intro c_A c_B
  have hb_pos : 0 < b := lt_trans ha hab
  rw [two_sided_plancherel_expand hT V]
  set X₁ : ℝ := Real.exp ω₁ * T₀ / (2 * Real.pi)
  set X₂ : ℝ := Real.exp ω₂ * T₀ / (2 * Real.pi)
  set I₁ := Finset.Ioc ⌊a * X₁⌋₊ ⌊b * X₁⌋₊
  set I₂ := Finset.Ioc ⌊a * X₂⌋₊ ⌊b * X₂⌋₊
  set A : ℝ := c_A * T₀
  set B : ℝ := c_B * T₀
  have hX₁_pos : 0 < X₁ := by positivity
  have hX₂_pos : 0 < X₂ := by positivity
  have hA_eq : A = max (a * X₁) (a * X₂) := by
    dsimp only [A, c_A, X₁, X₂]
    rcases le_total (a * Real.exp ω₁) (a * Real.exp ω₂) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ T₀ / (2 * Real.pi) by positivity)
        linarith [show a * Real.exp ω₁ * (T₀ / (2 * Real.pi)) = a * (Real.exp ω₁ * T₀ / (2 * Real.pi)) by ring,
          show a * Real.exp ω₂ * (T₀ / (2 * Real.pi)) = a * (Real.exp ω₂ * T₀ / (2 * Real.pi)) by ring])]; ring
    · rw [max_eq_left h1, max_eq_left (by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ T₀ / (2 * Real.pi) by positivity)
        linarith [show a * Real.exp ω₁ * (T₀ / (2 * Real.pi)) = a * (Real.exp ω₁ * T₀ / (2 * Real.pi)) by ring,
          show a * Real.exp ω₂ * (T₀ / (2 * Real.pi)) = a * (Real.exp ω₂ * T₀ / (2 * Real.pi)) by ring])]; ring
  have hB_eq : B = min (b * X₁) (b * X₂) := by
    dsimp only [B, c_B, X₁, X₂]
    rcases le_total (b * Real.exp ω₁) (b * Real.exp ω₂) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ T₀ / (2 * Real.pi) by positivity)
        linarith [show b * Real.exp ω₁ * (T₀ / (2 * Real.pi)) = b * (Real.exp ω₁ * T₀ / (2 * Real.pi)) by ring,
          show b * Real.exp ω₂ * (T₀ / (2 * Real.pi)) = b * (Real.exp ω₂ * T₀ / (2 * Real.pi)) by ring])]; ring
    · rw [min_eq_right h1, min_eq_right (by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ T₀ / (2 * Real.pi) by positivity)
        linarith [show b * Real.exp ω₁ * (T₀ / (2 * Real.pi)) = b * (Real.exp ω₁ * T₀ / (2 * Real.pi)) by ring,
          show b * Real.exp ω₂ * (T₀ / (2 * Real.pi)) = b * (Real.exp ω₂ * T₀ / (2 * Real.pi)) by ring])]; ring
  have haX_ge8 : 8 ≤ min (a * X₁) (a * X₂) := by
    have heq : min (a * X₁) (a * X₂) = a * (Real.exp (min ω₁ ω₂) * T₀ / (2 * Real.pi)) := by
      dsimp only [X₁, X₂]; rcases le_total ω₁ ω₂ with h1 | h1
      · rw [min_eq_left h1, min_eq_left (by gcongr)]
      · rw [min_eq_right h1, min_eq_right (by gcongr)]
    rw [heq]; exact hX_ge
  have hA_ge8 : 8 ≤ A := haX_ge8.trans ((min_le_left _ _).trans (hA_eq ▸ le_max_left _ _))
  have hA_lo : a * T₀ / (2 * Real.pi) ≤ A := by
    have h1 : a * T₀ / (2 * Real.pi) ≤ a * X₁ := by
      dsimp only [X₁]; have := Real.one_le_exp hω1
      calc a * T₀ / (2 * Real.pi) = a * (1 * T₀ / (2 * Real.pi)) := by ring
        _ ≤ a * (Real.exp ω₁ * T₀ / (2 * Real.pi)) := by gcongr
    exact h1.trans (hA_eq ▸ le_max_left _ _)
  let term : ℕ → ℕ → ℂ := fun n m =>
    (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius m : ℝ) *
      V ((n : ℝ) / X₁) * V ((m : ℝ) / X₂) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) *
      pairKernel T₀ n m
  -- Partition `I₁ ×ˢ I₂` into: diagonal `n = m`, large-shift `R_cut < dist n m`, small up `m = n + h`, small down `n = m + h`
  have hpart_all : ∑ n ∈ I₁, ∑ m ∈ I₂, term n m =
      (∑ n ∈ I₁ ∩ I₂, term n n) +
      (∑ p ∈ (I₁ ×ˢ I₂).filter (fun p => R_cut < Nat.dist p.1 p.2), term p.1 p.2) +
      (∑ h ∈ Finset.Icc 1 R_cut, ∑ n ∈ I₁.filter (fun n => n + h ∈ I₂), term n (n + h)) +
      (∑ h ∈ Finset.Icc 1 R_cut, ∑ m ∈ I₂.filter (fun m => m + h ∈ I₁), term (m + h) m) := by
    rw [← Finset.sum_product']
    set S0 := (I₁ ×ˢ I₂).filter (fun p => p.1 = p.2)
    set Sfar := (I₁ ×ˢ I₂).filter (fun p => R_cut < Nat.dist p.1 p.2)
    set Sup := (I₁ ×ˢ I₂).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ R_cut)
    set Sdn := (I₁ ×ˢ I₂).filter (fun p => p.2 < p.1 ∧ p.1 - p.2 ≤ R_cut)
    have hdisj01 : Disjoint S0 Sfar := Finset.disjoint_filter.mpr fun p _ h1 h2 => by
      rw [h1, Nat.dist_self] at h2; omega
    have hdisj01_up : Disjoint (S0 ∪ Sfar) Sup := Finset.disjoint_left.mpr fun p h1 h2 => by
      have hu := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h0 | hf
      · have := (Finset.mem_filter.mp h0).2; omega
      · have hd := (Finset.mem_filter.mp hf).2
        rw [Nat.dist_comm, Nat.dist_eq_max_sub_min, max_eq_left hu.1.le, min_eq_right hu.1.le] at hd; omega
    have hdisj_dn : Disjoint (S0 ∪ Sfar ∪ Sup) Sdn := Finset.disjoint_left.mpr fun p h1 h2 => by
      have hd_ := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h01 | hu
      · rcases Finset.mem_union.mp h01 with h0 | hf
        · have := (Finset.mem_filter.mp h0).2; omega
        · have hd := (Finset.mem_filter.mp hf).2
          rw [Nat.dist_eq_max_sub_min, max_eq_left hd_.1.le, min_eq_right hd_.1.le] at hd; omega
      · have := (Finset.mem_filter.mp hu).2; omega
    have hunion : I₁ ×ˢ I₂ = S0 ∪ Sfar ∪ Sup ∪ Sdn := by
      ext p; simp only [S0, Sfar, Sup, Sdn, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · have hdeq : Nat.dist p.1 p.2 = p.2 - p.1 := by
            rw [Nat.dist_comm, Nat.dist_eq_max_sub_min, max_eq_left hlt.le, min_eq_right hlt.le]
          by_cases hle : p.2 - p.1 ≤ R_cut
          · exact Or.inl (Or.inr ⟨hp, hlt, hle⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨hp, by omega⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨hp, heq⟩))
        · have hdeq : Nat.dist p.1 p.2 = p.1 - p.2 := by
            rw [Nat.dist_eq_max_sub_min, max_eq_left hgt.le, min_eq_right hgt.le]
          by_cases hle : p.1 - p.2 ≤ R_cut
          · exact Or.inr ⟨hp, hgt, hle⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hp, by omega⟩))
      · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    rw [hunion, Finset.sum_union hdisj_dn, Finset.sum_union hdisj01_up, Finset.sum_union hdisj01]
    have hS0 : ∑ p ∈ S0, term p.1 p.2 = ∑ n ∈ I₁ ∩ I₂, term n n := by
      refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have heq := (Finset.mem_filter.mp hp).2
        exact Finset.mem_inter.mpr ⟨hpm.1, heq ▸ hpm.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        dsimp only at heq
        exact Prod.ext heq (h1.symm.trans (heq.trans h2))
      · intro n hn
        exact ⟨(n, n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_inter.mp hn), rfl⟩, rfl⟩
      · intro p hp; rw [(Finset.mem_filter.mp hp).2]
    have hSup : ∑ p ∈ Sup, term p.1 p.2 =
        ∑ h ∈ Finset.Icc 1 R_cut, ∑ n ∈ I₁.filter (fun n => n + h ∈ I₂), term n (n + h) := by
      trans (∑ q ∈ (Finset.Icc 1 R_cut).sigma (fun h => I₁.filter (fun n => n + h ∈ I₂)), term q.2 (q.2 + q.1))
      · refine Finset.sum_nbij (fun p => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have h2 := (Finset.mem_filter.mp hp).2
          refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, h2.2⟩,
            Finset.mem_filter.mpr ⟨hpm.1, by dsimp only; rw [Nat.add_sub_of_le h2.1.le]; exact hpm.2⟩⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have hfst : p₁.2 - p₁.1 = p₂.2 - p₂.1 := congrArg Sigma.fst heq
          have hsnd : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd heq
          exact Prod.ext hsnd (by omega)
        · intro q hq
          have hq1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hq).1
          have hq2 := Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2
          refine ⟨(q.2, q.2 + q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2.1, hq2.2⟩,
            ⟨by omega, by omega⟩⟩, ?_⟩
          ext <;> simp
        · intro p hp; have h2 := (Finset.mem_filter.mp hp).2; dsimp; rw [Nat.add_sub_of_le h2.1.le]
      · exact (Finset.sum_sigma' (Finset.Icc 1 R_cut) (fun h => I₁.filter (fun n => n + h ∈ I₂))
          (fun h n => term n (n + h))).symm
    have hSdn : ∑ p ∈ Sdn, term p.1 p.2 =
        ∑ h ∈ Finset.Icc 1 R_cut, ∑ m ∈ I₂.filter (fun m => m + h ∈ I₁), term (m + h) m := by
      trans (∑ q ∈ (Finset.Icc 1 R_cut).sigma (fun h => I₂.filter (fun m => m + h ∈ I₁)), term (q.2 + q.1) q.2)
      · refine Finset.sum_nbij (fun p => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have h2 := (Finset.mem_filter.mp hp).2
          refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, h2.2⟩,
            Finset.mem_filter.mpr ⟨hpm.2, by dsimp only; rw [Nat.add_sub_of_le h2.1.le]; exact hpm.1⟩⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have hfst : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Sigma.fst heq
          have hsnd : p₁.2 = p₂.2 := by simpa using congrArg Sigma.snd heq
          exact Prod.ext (by omega) hsnd
        · intro q hq
          have hq1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hq).1
          have hq2 := Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2
          refine ⟨(q.2 + q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2.2, hq2.1⟩,
            ⟨by omega, by omega⟩⟩, ?_⟩
          ext <;> simp
        · intro p hp; have h2 := (Finset.mem_filter.mp hp).2; dsimp; rw [Nat.add_sub_of_le h2.1.le]
      · exact (Finset.sum_sigma' (Finset.Icc 1 R_cut) (fun h => I₂.filter (fun m => m + h ∈ I₁))
          (fun h m => term (m + h) m)).symm
    rw [hS0, hSup, hSdn]
  -- (1) Diagonal bound via `shell_diagonal_asymptotic` + `integral_shell_diag_eq_innerProd`
  have hdiag_bd : ‖(∑ n ∈ I₁ ∩ I₂, term n n) - (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁ ω₂ : ℝ) : ℂ)‖ ≤
      24 * (M_V ^ 2 + 2 * M_V * L_V * b * (b / a)) * (b / a) ^ 2 / Real.sqrt (a * T₀ / (2 * Real.pi)) := by
    have hI_inter : I₁ ∩ I₂ = Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ := by
      have hfl_A : ⌊A⌋₊ = max ⌊a * X₁⌋₊ ⌊a * X₂⌋₊ := by
        rw [hA_eq]; rcases le_total (a * X₁) (a * X₂) with h1 | h1
        · rw [max_eq_right h1, max_eq_right (Nat.floor_mono h1)]
        · rw [max_eq_left h1, max_eq_left (Nat.floor_mono h1)]
      have hfl_B : ⌊B⌋₊ = min ⌊b * X₁⌋₊ ⌊b * X₂⌋₊ := by
        rw [hB_eq]; rcases le_total (b * X₁) (b * X₂) with h1 | h1
        · rw [min_eq_left h1, min_eq_left (Nat.floor_mono h1)]
        · rw [min_eq_right h1, min_eq_right (Nat.floor_mono h1)]
      ext n; simp only [I₁, I₂, Finset.mem_inter, Finset.mem_Ioc, hfl_A, hfl_B, max_lt_iff, le_min_iff]; tauto
    have hdiag_real : ∑ n ∈ I₁ ∩ I₂, term n n =
        ((∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) ^ 2 / (n : ℝ)) * (V ((n : ℝ) / X₁) * V ((n : ℝ) / X₂)) : ℝ) : ℂ) := by
      rw [hI_inter, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      dsimp only [term]
      rw [pairKernel_diag hn1 T₀, mul_one]
      congr 1
      have hrp : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (n : ℝ) :=
        calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
            = (n : ℝ) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
          _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]
      rw [hrp]; ring
    rw [hdiag_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hinner := integral_shell_diag_eq_innerProd ha hab hT hV_cont (ω₁ := ω₁) (ω₂ := ω₂)
    dsimp only at hinner
    rw [← hA_eq, ← hB_eq] at hinner
    rw [← hinner]
    by_cases hAB : A ≤ B
    · simp only [hAB, ↓reduceIte]
      have hA_pos : 0 < A := by linarith
      have hBA_le : B / A ≤ b / a := by
        rw [hA_eq, hB_eq, div_le_div_iff₀ (by linarith [hA_eq ▸ hA_ge8]) ha]
        have h1 : min (b * X₁) (b * X₂) * a ≤ b * X₁ * a := mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le
        have h2 : b * (a * X₁) ≤ b * max (a * X₁) (a * X₂) := mul_le_mul_of_nonneg_left (le_max_left _ _) (lt_trans ha hab).le
        linarith
      have hA_bX1 : A ≤ b * X₁ := hAB.trans (hB_eq ▸ min_le_left _ _)
      have hA_bX2 : A ≤ b * X₂ := hAB.trans (hB_eq ▸ min_le_right _ _)
      have hinv1 : 1 / X₁ ≤ b / A := by rw [div_le_div_iff₀ hX₁_pos hA_pos]; linarith
      have hinv2 : 1 / X₂ ≤ b / A := by rw [div_le_div_iff₀ hX₂_pos hA_pos]; linarith
      have hg_cont : ContinuousOn (fun x => V (x / X₁) * V (x / X₂)) (Set.Icc A B) := by
        refine (hV_cont.comp (continuous_id.div_const X₁).continuousOn fun x hx => ?_).mul
          (hV_cont.comp (continuous_id.div_const X₂).continuousOn fun x hx => ?_)
        · exact ⟨(le_div_iff₀ hX₁_pos).mpr ((hA_eq ▸ le_max_left _ _).trans hx.1),
            (div_le_iff₀ hX₁_pos).mpr (hx.2.trans (hB_eq ▸ min_le_left _ _))⟩
        · exact ⟨(le_div_iff₀ hX₂_pos).mpr ((hA_eq ▸ le_max_right _ _).trans hx.1),
            (div_le_iff₀ hX₂_pos).mpr (hx.2.trans (hB_eq ▸ min_le_right _ _))⟩
      have hg_bd : ∀ x ∈ Set.Icc A B, |V (x / X₁) * V (x / X₂)| ≤ M_V ^ 2 := fun x hx => by
        rw [abs_mul, sq]
        exact mul_le_mul (hV_bd _ ⟨(le_div_iff₀ hX₁_pos).mpr ((hA_eq ▸ le_max_left _ _).trans hx.1),
            (div_le_iff₀ hX₁_pos).mpr (hx.2.trans (hB_eq ▸ min_le_left _ _))⟩)
          (hV_bd _ ⟨(le_div_iff₀ hX₂_pos).mpr ((hA_eq ▸ le_max_right _ _).trans hx.1),
            (div_le_iff₀ hX₂_pos).mpr (hx.2.trans (hB_eq ▸ min_le_right _ _))⟩)
          (abs_nonneg _) hMV
      have hg_lip : ∀ x ∈ Set.Icc A B, ∀ y ∈ Set.Icc A B,
          |V (x / X₁) * V (x / X₂) - V (y / X₁) * V (y / X₂)| ≤ (2 * M_V * L_V * b / A) * |x - y| :=
        fun x hx y hy => by
          have hx1 : x / X₁ ∈ Set.Icc a b := ⟨(le_div_iff₀ hX₁_pos).mpr ((hA_eq ▸ le_max_left _ _).trans hx.1),
            (div_le_iff₀ hX₁_pos).mpr (hx.2.trans (hB_eq ▸ min_le_left _ _))⟩
          have hy1 : y / X₁ ∈ Set.Icc a b := ⟨(le_div_iff₀ hX₁_pos).mpr ((hA_eq ▸ le_max_left _ _).trans hy.1),
            (div_le_iff₀ hX₁_pos).mpr (hy.2.trans (hB_eq ▸ min_le_left _ _))⟩
          have hx2 : x / X₂ ∈ Set.Icc a b := ⟨(le_div_iff₀ hX₂_pos).mpr ((hA_eq ▸ le_max_right _ _).trans hx.1),
            (div_le_iff₀ hX₂_pos).mpr (hx.2.trans (hB_eq ▸ min_le_right _ _))⟩
          have hy2 : y / X₂ ∈ Set.Icc a b := ⟨(le_div_iff₀ hX₂_pos).mpr ((hA_eq ▸ le_max_right _ _).trans hy.1),
            (div_le_iff₀ hX₂_pos).mpr (hy.2.trans (hB_eq ▸ min_le_right _ _))⟩
          rw [show V (x / X₁) * V (x / X₂) - V (y / X₁) * V (y / X₂) =
            (V (x / X₁) - V (y / X₁)) * V (x / X₂) + V (y / X₁) * (V (x / X₂) - V (y / X₂)) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have h1 : |V (x / X₁) - V (y / X₁)| * |V (x / X₂)| ≤ (L_V * (b / A) * |x - y|) * M_V :=
            mul_le_mul ((hV_lip _ hx1 _ hy1).trans (by
              rw [← sub_div, abs_div, abs_of_pos hX₁_pos]
              calc L_V * (|x - y| / X₁) = L_V * (1 / X₁) * |x - y| := by ring
                _ ≤ L_V * (b / A) * |x - y| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv1 hLV) (abs_nonneg _)))
              (hV_bd _ hx2) (abs_nonneg _) (by positivity)
          have h2 : |V (y / X₁)| * |V (x / X₂) - V (y / X₂)| ≤ M_V * (L_V * (b / A) * |x - y|) :=
            mul_le_mul (hV_bd _ hy1) ((hV_lip _ hx2 _ hy2).trans (by
              rw [← sub_div, abs_div, abs_of_pos hX₂_pos]
              calc L_V * (|x - y| / X₂) = L_V * (1 / X₂) * |x - y| := by ring
                _ ≤ L_V * (b / A) * |x - y| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv2 hLV) (abs_nonneg _)))
              (abs_nonneg _) hMV
          have hsum_lip : (L_V * (b / A) * |x - y|) * M_V + M_V * (L_V * (b / A) * |x - y|) =
              2 * M_V * L_V * b / A * |x - y| := by ring
          linarith only [h1, h2, hsum_lip]
      have hsd := shell_diagonal_asymptotic (by linarith) hAB (sq_nonneg M_V) (by positivity) hg_cont hg_bd hg_lip
      have hLB_le : (2 * M_V * L_V * b / A) * B ≤ 2 * M_V * L_V * b * (b / a) := by
        rw [show (2 * M_V * L_V * b / A) * B = (2 * M_V * L_V * b) * (B / A) by ring]
        exact mul_le_mul_of_nonneg_left hBA_le (by positivity)
      exact hsd.trans (div_le_div₀ (by positivity)
        (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hBA_le 2) (by positivity) (by positivity))
        (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hA_lo))
    · simp only [hAB, ↓reduceIte, mul_zero, sub_zero]
      push Not at hAB
      have hemp : Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ = ∅ := by
        ext n; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
        have : ⌊B⌋₊ ≤ ⌊A⌋₊ := Nat.floor_mono hAB.le; omega
      rw [hemp, Finset.sum_empty, abs_zero]; positivity
  -- (2) Large-shift tail
  have htail_bd := two_sided_large_shift_tail ha hab hMV hT hR hX_ge hV_bd
  -- (3) Small-shift up (`m = n + h`) + down (`n = m + h`, via `pairKernel_conj` & symmetry in `ω₁, ω₂`)
  have hup_bd : ‖∑ h ∈ Finset.Icc 1 R_cut, ∑ n ∈ I₁.filter (fun n => n + h ∈ I₂), term n (n + h)‖ ≤
      (4 * M_V ^ 2 * (2 * Real.pi / a)) * (R_cut : ℝ) ^ 2 / T₀ +
      (if c_A < c_B then
        (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 *
          ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h c_A c_B T₀ else 0) := by
    have hsum_h : ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) ≤ (R_cut : ℝ) ^ 2 := by
      calc _ ≤ ∑ _h ∈ Finset.Icc 1 R_cut, (R_cut : ℝ) := Finset.sum_le_sum fun h hh => by
              exact_mod_cast (Finset.mem_Icc.mp hh).2
        _ = ((Finset.Icc 1 R_cut).card : ℝ) * (R_cut : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (R_cut : ℝ) ^ 2 := by rw [Nat.card_Icc]; simp [sq]
    calc ‖∑ h ∈ Finset.Icc 1 R_cut, ∑ n ∈ I₁.filter (fun n => n + h ∈ I₂), term n (n + h)‖
        ≤ ∑ h ∈ Finset.Icc 1 R_cut, ‖∑ n ∈ I₁.filter (fun n => n + h ∈ I₂), term n (n + h)‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ Finset.Icc 1 R_cut, ((4 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ +
            if c_A < c_B then
              (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 *
                (h : ℝ) * abelErr h c_A c_B T₀ else 0) := Finset.sum_le_sum fun h hh => by
          have hs := two_sided_single_shift_bound ha hab hMV hLV hT hω1 hω2 (Finset.mem_Icc.mp hh).1
            hX_ge hV_bd hV_lip
          simpa only [term, Complex.ofReal_mul, mul_assoc] using hs
      _ = (4 * M_V ^ 2 * (2 * Real.pi / a)) * (∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ)) / T₀ +
            (if c_A < c_B then
              (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 *
                ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h c_A c_B T₀ else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum, Finset.sum_div]
          · split_ifs
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
            · simp
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_h (by positivity)) hT.le
  have hdn_bd : ‖∑ h ∈ Finset.Icc 1 R_cut, ∑ m ∈ I₂.filter (fun m => m + h ∈ I₁), term (m + h) m‖ ≤
      (4 * M_V ^ 2 * (2 * Real.pi / a)) * (R_cut : ℝ) ^ 2 / T₀ +
      (if c_A < c_B then
        (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 *
          ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h c_A c_B T₀ else 0) := by
    have hsum_h : ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) ≤ (R_cut : ℝ) ^ 2 := by
      calc _ ≤ ∑ _h ∈ Finset.Icc 1 R_cut, (R_cut : ℝ) := Finset.sum_le_sum fun h hh => by
              exact_mod_cast (Finset.mem_Icc.mp hh).2
        _ = ((Finset.Icc 1 R_cut).card : ℝ) * (R_cut : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (R_cut : ℝ) ^ 2 := by rw [Nat.card_Icc]; simp [sq]
    have hX_ge_swap : 8 ≤ a * (Real.exp (min ω₂ ω₁) * T₀ / (2 * Real.pi)) := by rw [min_comm]; exact hX_ge
    have hcA_swap : max (a * Real.exp ω₂) (a * Real.exp ω₁) / (2 * Real.pi) = c_A := by
      dsimp only [c_A]; rw [max_comm]
    have hcB_swap : min (b * Real.exp ω₂) (b * Real.exp ω₁) / (2 * Real.pi) = c_B := by
      dsimp only [c_B]; rw [min_comm]
    calc ‖∑ h ∈ Finset.Icc 1 R_cut, ∑ m ∈ I₂.filter (fun m => m + h ∈ I₁), term (m + h) m‖
        ≤ ∑ h ∈ Finset.Icc 1 R_cut, ‖∑ m ∈ I₂.filter (fun m => m + h ∈ I₁), term (m + h) m‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ Finset.Icc 1 R_cut, ((4 * M_V ^ 2 * (2 * Real.pi / a)) * (h : ℝ) / T₀ +
            if c_A < c_B then
              (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 *
                (h : ℝ) * abelErr h c_A c_B T₀ else 0) := Finset.sum_le_sum fun h hh => by
          have hs := two_sided_single_shift_bound ha hab hMV hLV hT hω2 hω1 (Finset.mem_Icc.mp hh).1
            hX_ge_swap hV_bd hV_lip
          rw [hcA_swap, hcB_swap] at hs
          have hconj_eq : ∑ m ∈ I₂.filter (fun m => m + h ∈ I₁), term (m + h) m =
              starRingEnd ℂ (∑ m ∈ I₂.filter (fun m => m + h ∈ I₁),
                (((ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + h) : ℝ) : ℝ) : ℂ) *
                (((V ((m : ℝ) / X₂) * V (((m + h : ℕ) : ℝ) / X₁) *
                  ((m : ℝ) ^ (-(1 / 2 : ℝ)) * ((m + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) *
                  pairKernel T₀ m (m + h))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
            dsimp only [term]
            rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← pairKernel_conj hm1 (by omega)]
            push_cast; ring
          rw [hconj_eq, Complex.norm_conj]
          exact hs
      _ = (4 * M_V ^ 2 * (2 * Real.pi / a)) * (∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ)) / T₀ +
            (if c_A < c_B then
              (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 *
                ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h c_A c_B T₀ else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum, Finset.sum_div]
          · split_ifs
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
            · simp
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_h (by positivity)) hT.le
  rw [hpart_all]
  have hrew : ((∑ n ∈ I₁ ∩ I₂, term n n) +
        (∑ p ∈ (I₁ ×ˢ I₂).filter (fun p => R_cut < Nat.dist p.1 p.2), term p.1 p.2) +
        (∑ h ∈ Finset.Icc 1 R_cut, ∑ n ∈ I₁.filter (fun n => n + h ∈ I₂), term n (n + h)) +
        (∑ h ∈ Finset.Icc 1 R_cut, ∑ m ∈ I₂.filter (fun m => m + h ∈ I₁), term (m + h) m)) -
      (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁ ω₂ : ℝ) : ℂ) =
      ((∑ n ∈ I₁ ∩ I₂, term n n) - (((6 / Real.pi ^ 2) * shellInnerProd a b V ω₁ ω₂ : ℝ) : ℂ)) +
      (∑ p ∈ (I₁ ×ˢ I₂).filter (fun p => R_cut < Nat.dist p.1 p.2), term p.1 p.2) +
      (∑ h ∈ Finset.Icc 1 R_cut, ∑ n ∈ I₁.filter (fun n => n + h ∈ I₂), term n (n + h)) +
      (∑ h ∈ Finset.Icc 1 R_cut, ∑ m ∈ I₂.filter (fun m => m + h ∈ I₁), term (m + h) m) := by ring
  rw [hrew]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
  change ‖∑ p ∈ (I₁ ×ˢ I₂).filter (fun p => R_cut < Nat.dist p.1 p.2), term p.1 p.2‖ ≤ _ at htail_bd
  have h48 : (4 * M_V ^ 2 * (2 * Real.pi / a)) * (R_cut : ℝ) ^ 2 / T₀ +
      (4 * M_V ^ 2 * (2 * Real.pi / a)) * (R_cut : ℝ) ^ 2 / T₀ =
      (8 * M_V ^ 2 * (2 * Real.pi / a)) * (R_cut : ℝ) ^ 2 / T₀ := by ring
  split_ifs at hup_bd hdn_bd ⊢
  · have h12 : (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 *
        (∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h c_A c_B T₀) +
        (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 *
        (∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h c_A c_B T₀) =
        2 * (2 * M_V ^ 2 + 2 * M_V * L_V * b + 4 * Real.pi * M_V ^ 2 / a) * (b / a) ^ 2 *
        (∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h c_A c_B T₀) := by ring
    linarith only [hdiag_bd, htail_bd, hup_bd, hdn_bd, h48, h12]
  · linarith only [hdiag_bd, htail_bd, hup_bd, hdn_bd, h48]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `two_sided_fixed_pair_bound` applies at `a = 1, b = 2, V = 1, ω₁ = ω₂ = 2, T₀ = 100, R_cut = 1`. -/
example :
    ∃ B : ℝ,
      ‖(((1 / (100 : ℝ) : ℝ) : ℂ) * ∫ t : ℝ,
          (fejerWindowShifted (t / 100) : ℂ) *
            shellPolyWeight 1 2 (fun _ => 1) 2 100 t *
            starRingEnd ℂ (shellPolyWeight 1 2 (fun _ => 1) 2 100 t)) -
        (((6 / Real.pi ^ 2) * shellInnerProd 1 2 (fun _ => 1) 2 2 : ℝ) : ℂ)‖ ≤ B :=
  ⟨_, two_sided_fixed_pair_bound (a := 1) (b := 2) (M_V := 1) (L_V := 0) (T₀ := 100) (ω₁ := 2) (ω₂ := 2) (R_cut := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by
      rw [min_self, one_mul, le_div_iff₀ (by positivity)]
      have he2 : (7 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      nlinarith [Real.pi_lt_four])
    continuousOn_const (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)⟩

end BallotBessel.ChowlaShell
