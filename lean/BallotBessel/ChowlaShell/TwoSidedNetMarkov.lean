/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TwoSidedFixedPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurability, Haar `L¹` Bound & Markov Exceptional Set for Net `abelErr` (`TwoSidedNetMarkov`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) helper module
for `TwoSidedShellCovariance`:
1. `measurable_abelErr`, `abelErr_le_three`, `pow4_div_exp_le`.
2. `two_sided_net_markov_set`: constructs ONE common measurable exceptional set `E ⊆ [√X, X]`
   via Markov's inequality on `TotalErr T₀ = ∑_{j₁, j₂ < N_net} ∑_{h=1}^{R_cut} h * abelErr h cA cB T₀`,
   establishing both the logarithmic density bound on `E` and the uniform on-net `abelErr` bound
   on `[√X, X] \ E`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
open HardGapBarrier1.ShellLowerBound

noncomputable section

lemma measurable_abelErr (h : ℕ) (c_A c_B : ℝ) :
    Measurable (fun T₀ : ℝ => abelErr h c_A c_B T₀) := by
  let F1 : ℕ × ℕ → ℝ := fun ab =>
    ∑ n ∈ Finset.Ioc ab.1 ab.2,
      (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)
  let G2 : ℕ × ℕ → ℝ := fun ab =>
    ∑ u ∈ Finset.Ico (ab.1 + 1) ab.2,
      |∑ n ∈ Finset.Ioc ab.1 u,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)|
  have hrew : (fun T₀ : ℝ => abelErr h c_A c_B T₀) = fun T₀ =>
      |(1 / (c_B * T₀)) * F1 (⌊c_A * T₀⌋₊, ⌊c_B * T₀⌋₊)| +
      (1 / (c_B * T₀) ^ 2) * G2 (⌊c_A * T₀⌋₊, ⌊c_B * T₀⌋₊) := by
    ext T₀; unfold abelErr moebiusIntervalNorm intervalSum
    congr 2; refine Finset.sum_congr rfl fun u _ => by rw [Nat.floor_natCast]
  rw [hrew]
  have hflA : Measurable (fun T₀ : ℝ => ⌊c_A * T₀⌋₊) :=
    measurable_floor_nat.comp (measurable_const.mul measurable_id)
  have hflB : Measurable (fun T₀ : ℝ => ⌊c_B * T₀⌋₊) :=
    measurable_floor_nat.comp (measurable_const.mul measurable_id)
  exact (((measurable_const.div (measurable_const.mul measurable_id)).mul
      ((measurable_of_countable F1).comp (hflA.prodMk hflB))).abs).add
    ((measurable_const.div ((measurable_const.mul measurable_id).pow_const 2)).mul
      ((measurable_of_countable G2).comp (hflA.prodMk hflB)))

lemma abelErr_le_three {h : ℕ} {c_A c_B T₀ : ℝ}
    (hcA : 0 < c_A) (hcAB : c_A ≤ c_B) (hT : 0 < T₀) (h1 : 1 ≤ c_B * T₀) :
    abelErr h c_A c_B T₀ ≤ 3 := by
  have hcB_pos : 0 < c_B := lt_of_lt_of_le hcA hcAB
  have h1_t : moebiusIntervalNorm h (c_A * T₀) (c_B * T₀) ≤ 2 :=
    moebiusIntervalNorm_le_two h (by positivity) h1
  have h2_t : (1 / (c_B * T₀) ^ 2) * ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
      |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
        (c_A * T₀) (u : ℝ)| ≤ 1 := by
    have hcard : (((Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊).card : ℕ) : ℝ) ≤ c_B * T₀ := by
      rw [Nat.card_Ico]
      exact (by exact_mod_cast Nat.sub_le ⌊c_B * T₀⌋₊ (⌊c_A * T₀⌋₊ + 1) :
        ((⌊c_B * T₀⌋₊ - (⌊c_A * T₀⌋₊ + 1) : ℕ) : ℝ) ≤ (⌊c_B * T₀⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hterm : ∀ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
        |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
          (c_A * T₀) (u : ℝ)| ≤ c_B * T₀ := fun u hu => by
      unfold intervalSum; rw [Nat.floor_natCast]
      have hu_le : (u : ℝ) ≤ c_B * T₀ :=
        (by exact_mod_cast (Finset.mem_Ico.mp hu).2.le : (u : ℝ) ≤ (⌊c_B * T₀⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      calc _ ≤ ∑ n ∈ Finset.Ioc ⌊c_A * T₀⌋₊ u,
            |(ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ioc ⌊c_A * T₀⌋₊ u, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => by
              rw [abs_mul]; nlinarith [abs_moebius_real_le_one n, abs_moebius_real_le_one (n + h),
                abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (ArithmeticFunction.moebius (n + h) : ℝ)]
        _ = (((Finset.Ioc ⌊c_A * T₀⌋₊ u).card : ℕ) : ℝ) := by simp
        _ ≤ (u : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le u ⌊c_A * T₀⌋₊
        _ ≤ c_B * T₀ := hu_le
    have hsum : ∑ u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊,
        |intervalSum (fun n => (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))
          (c_A * T₀) (u : ℝ)| ≤ (c_B * T₀) ^ 2 := by
      calc _ ≤ ∑ _u ∈ Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊, (c_B * T₀) := Finset.sum_le_sum hterm
        _ = (((Finset.Ico (⌊c_A * T₀⌋₊ + 1) ⌊c_B * T₀⌋₊).card : ℕ) : ℝ) * (c_B * T₀) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (c_B * T₀) * (c_B * T₀) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (c_B * T₀) ^ 2 := by ring
    calc (1 / (c_B * T₀) ^ 2) * _ ≤ (1 / (c_B * T₀) ^ 2) * (c_B * T₀) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp [(mul_pos hcB_pos hT).ne']
  unfold abelErr; linarith

lemma pow4_div_exp_le (y : ℝ) (hy : 0 < y) :
    y ^ 4 / 24 ≤ Real.exp y := by
  have h := Real.pow_div_factorial_le_exp y hy.le 4
  have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
  rwa [hfac] at h

private lemma integrableOn_finset_sum_real {ι : Type*} (s : Finset ι) {S : Set ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) S volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_real {ι : Type*} (s : Finset ι) {S : Set ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    ∫ x in S, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in S, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self _ _))
      (integrableOn_finset_sum_real s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Simultaneous Net Markov Exceptional Set (`two_sided_net_markov_set`):**
Given a net of `(cA_p, cB_p)` pairs indexed by `(Finset.range N_net)²` and a uniform Haar `L¹` bound
`B_avg` on each `abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂)` for `1 ≤ h ≤ R_cut`, constructs ONE
measurable exceptional set `E ⊆ Set.Icc (Real.sqrt X) X` such that:
1. `(1 / Real.log X) * ∫ t in E, 1 / t ≤ (N_net² * R_cut² * B_avg) / τ`,
2. For every `T₀ ∈ [√X, X] \ E` and every `(j₁, j₂) ∈ (range N_net)²` with `cA_p j₁ j₂ < cB_p j₁ j₂`,
   `∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ ≤ τ`. -/
theorem two_sided_net_markov_set {X τ B_avg : ℝ} {N_net R_cut : ℕ}
    (hX : 16 ≤ X) (hτ : 0 < τ) (hB : 0 ≤ B_avg)
    (cA_p cB_p : ℕ → ℕ → ℝ)
    (hcA_ge : ∀ j₁ ∈ Finset.range N_net, ∀ j₂ ∈ Finset.range N_net,
      cA_p j₁ j₂ < cB_p j₁ j₂ → 0 < cA_p j₁ j₂ ∧ 1 ≤ cA_p j₁ j₂ * Real.sqrt X)
    (havg : ∀ j₁ ∈ Finset.range N_net, ∀ j₂ ∈ Finset.range N_net,
      cA_p j₁ j₂ < cB_p j₁ j₂ → ∀ h ∈ Finset.Icc 1 R_cut,
        (1 / Real.log X) * ∫ T₀ in Set.Icc (Real.sqrt X) X,
          abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ / T₀ ≤ B_avg) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
      (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤
        ((N_net : ℝ) ^ 2 * (R_cut : ℝ) ^ 2 * B_avg) / τ ∧
      ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
        ∀ j₁ ∈ Finset.range N_net, ∀ j₂ ∈ Finset.range N_net,
          cA_p j₁ j₂ < cB_p j₁ j₂ →
            ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ ≤ τ := by
  have hX_pos : 0 < X := by linarith
  have hL_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  set L : ℝ := Real.log X
  let TotalErr : ℝ → ℝ := fun T₀ =>
    ∑ j₁ ∈ Finset.range N_net, ∑ j₂ ∈ Finset.range N_net,
      if cA_p j₁ j₂ < cB_p j₁ j₂ then
        ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀
      else 0
  have hTot_nn : ∀ T₀ : ℝ, 0 ≤ TotalErr T₀ := fun T₀ =>
    Finset.sum_nonneg fun j₁ _ => Finset.sum_nonneg fun j₂ _ => by
      split_ifs
      · exact Finset.sum_nonneg fun h _ => mul_nonneg (Nat.cast_nonneg _) (abelErr_nonneg _ _ _ _)
      · exact le_rfl
  have hTot_meas : Measurable TotalErr := by
    refine Finset.measurable_sum _ fun j₁ _ => Finset.measurable_sum _ fun j₂ _ => ?_
    by_cases hlt : cA_p j₁ j₂ < cB_p j₁ j₂
    · simp only [hlt, ↓reduceIte]
      exact Finset.measurable_sum _ fun h _ => measurable_const.mul (measurable_abelErr h _ _)
    · simp only [hlt, ↓reduceIte]; exact measurable_const
  have hsum_h : ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) ≤ (R_cut : ℝ) ^ 2 := by
    calc _ ≤ ∑ _h ∈ Finset.Icc 1 R_cut, (R_cut : ℝ) :=
          Finset.sum_le_sum fun h hh => by exact_mod_cast (Finset.mem_Icc.mp hh).2
      _ = (R_cut : ℝ) ^ 2 := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [sq]
  have hhi_abel : ∀ j₁ ∈ Finset.range N_net, ∀ j₂ ∈ Finset.range N_net,
      cA_p j₁ j₂ < cB_p j₁ j₂ → ∀ h : ℕ,
      IntegrableOn (fun T₀ => abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ / T₀)
        (Set.Icc (Real.sqrt X) X) volume := fun j₁ hj1 j₂ hj2 hlt h => by
    refine integrableOn_div_of_bounded (measurable_abelErr h _ _) hsq_pos (M := 3) fun T₀ hT => by
      obtain ⟨hcA_pos, hcA1⟩ := hcA_ge j₁ hj1 j₂ hj2 hlt
      have hT_pos : 0 < T₀ := lt_of_lt_of_le hsq_pos hT.1
      have h1_cBT : 1 ≤ cB_p j₁ j₂ * T₀ := by
        calc (1 : ℝ) ≤ cA_p j₁ j₂ * Real.sqrt X := hcA1
          _ ≤ cA_p j₁ j₂ * T₀ := mul_le_mul_of_nonneg_left hT.1 hcA_pos.le
          _ ≤ cB_p j₁ j₂ * T₀ := mul_le_mul_of_nonneg_right hlt.le hT_pos.le
      rw [abs_of_nonneg (abelErr_nonneg _ _ _ _)]
      exact abelErr_le_three hcA_pos hlt.le hT_pos h1_cBT
  have hhi_term : ∀ j₁ ∈ Finset.range N_net, ∀ j₂ ∈ Finset.range N_net,
      IntegrableOn (fun T₀ => (if cA_p j₁ j₂ < cB_p j₁ j₂ then
        ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ else 0) / T₀)
        (Set.Icc (Real.sqrt X) X) volume := fun j₁ hj1 j₂ hj2 => by
    by_cases hlt : cA_p j₁ j₂ < cB_p j₁ j₂
    · simp only [hlt, ↓reduceIte]
      have hrew : (fun T₀ => (∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀) / T₀) =
          fun T₀ => ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * (abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ / T₀) := by
        ext T₀; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      exact integrableOn_finset_sum_real _ fun h _ => (hhi_abel j₁ hj1 j₂ hj2 hlt h).const_mul _
    · simp only [hlt, ↓reduceIte, zero_div]; exact integrableOn_zero
  have hrew_tot : (fun T₀ => TotalErr T₀ / T₀) = fun T₀ =>
      ∑ j₁ ∈ Finset.range N_net, ∑ j₂ ∈ Finset.range N_net,
        (if cA_p j₁ j₂ < cB_p j₁ j₂ then
          ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ else 0) / T₀ := by
    ext T₀; unfold TotalErr; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
  have hi_tot : IntegrableOn (fun T₀ => TotalErr T₀ / T₀) (Set.Icc (Real.sqrt X) X) volume := by
    rw [hrew_tot]
    exact integrableOn_finset_sum_real _ fun j₁ hj1 =>
      integrableOn_finset_sum_real _ fun j₂ hj2 => hhi_term j₁ hj1 j₂ hj2
  have hTot_avg : (1 / L) * ∫ T₀ in Set.Icc (Real.sqrt X) X, TotalErr T₀ / T₀ ≤
      (N_net : ℝ) ^ 2 * (R_cut : ℝ) ^ 2 * B_avg := by
    rw [hrew_tot, setIntegral_finset_sum_real _ fun j₁ hj1 =>
      integrableOn_finset_sum_real _ fun j₂ hj2 => hhi_term j₁ hj1 j₂ hj2, Finset.mul_sum]
    calc ∑ j₁ ∈ Finset.range N_net, (1 / L) * ∫ T₀ in Set.Icc (Real.sqrt X) X,
            ∑ j₂ ∈ Finset.range N_net,
              (if cA_p j₁ j₂ < cB_p j₁ j₂ then
                ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ else 0) / T₀
        = ∑ j₁ ∈ Finset.range N_net, ∑ j₂ ∈ Finset.range N_net, (1 / L) * ∫ T₀ in Set.Icc (Real.sqrt X) X,
            (if cA_p j₁ j₂ < cB_p j₁ j₂ then
              ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ else 0) / T₀ := by
          refine Finset.sum_congr rfl fun j₁ hj1 => ?_
          rw [setIntegral_finset_sum_real _ fun j₂ hj2 => hhi_term j₁ hj1 j₂ hj2, Finset.mul_sum]
      _ ≤ ∑ _j₁ ∈ Finset.range N_net, ∑ _j₂ ∈ Finset.range N_net, ((R_cut : ℝ) ^ 2 * B_avg) :=
          Finset.sum_le_sum fun j₁ hj1 => Finset.sum_le_sum fun j₂ hj2 => by
            by_cases hlt : cA_p j₁ j₂ < cB_p j₁ j₂
            · simp only [hlt, ↓reduceIte]
              have hrew : (fun T₀ => (∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀) / T₀) =
                  fun T₀ => ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * (abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ / T₀) := by
                ext T₀; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hrew, setIntegral_finset_sum_real _ fun h _ => (hhi_abel j₁ hj1 j₂ hj2 hlt h).const_mul _,
                Finset.mul_sum]
              calc ∑ h ∈ Finset.Icc 1 R_cut, (1 / L) * ∫ T₀ in Set.Icc (Real.sqrt X) X,
                      (h : ℝ) * (abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ / T₀)
                  ≤ ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * B_avg := Finset.sum_le_sum fun h hh => by
                    rw [MeasureTheory.integral_const_mul, mul_left_comm]
                    exact mul_le_mul_of_nonneg_left (havg j₁ hj1 j₂ hj2 hlt h hh) (Nat.cast_nonneg _)
                _ = (∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ)) * B_avg := (Finset.sum_mul _ _ _).symm
                _ ≤ (R_cut : ℝ) ^ 2 * B_avg := mul_le_mul_of_nonneg_right hsum_h hB
            · simp only [hlt, ↓reduceIte, zero_div, MeasureTheory.integral_zero, mul_zero]; positivity
      _ = (N_net : ℝ) ^ 2 * (R_cut : ℝ) ^ 2 * B_avg := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  let E : Set ℝ := Set.Icc (Real.sqrt X) X ∩ {T₀ : ℝ | τ < TotalErr T₀}
  have hE_meas : MeasurableSet E :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const hTot_meas)
  have hE_sub : E ⊆ Set.Icc (Real.sqrt X) X := Set.inter_subset_left
  have hE_dens : (1 / L) * ∫ t in E, (1 : ℝ) / t ≤ ((N_net : ℝ) ^ 2 * (R_cut : ℝ) ^ 2 * B_avg) / τ := by
    have hi_inv : IntegrableOn (fun t => (1 : ℝ) / t) E volume :=
      (integrableOn_div_of_bounded measurable_const hsq_pos (M := 1) (fun _ _ => by norm_num)).mono_set hE_sub
    have hmarkov : τ * ∫ t in E, (1 : ℝ) / t ≤ ∫ t in Set.Icc (Real.sqrt X) X, TotalErr t / t := by
      rw [← MeasureTheory.integral_const_mul]
      calc ∫ t in E, τ * ((1 : ℝ) / t)
          ≤ ∫ t in E, TotalErr t / t :=
            setIntegral_mono_on (hi_inv.const_mul _) (hi_tot.mono_set hE_sub) hE_meas fun t ht => by
              have ht_pos : 0 < t := lt_of_lt_of_le hsq_pos ht.1.1
              rw [mul_one_div]; exact div_le_div_of_nonneg_right ht.2.le ht_pos.le
        _ ≤ ∫ t in Set.Icc (Real.sqrt X) X, TotalErr t / t :=
            setIntegral_mono_set hi_tot
              (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
                  exact div_nonneg (hTot_nn t) (lt_of_lt_of_le hsq_pos ht.1).le)
              (Eventually.of_forall hE_sub)
    have h1 : τ * ((1 / L) * ∫ t in E, (1 : ℝ) / t) ≤ (N_net : ℝ) ^ 2 * (R_cut : ℝ) ^ 2 * B_avg := by
      have hmul := mul_le_mul_of_nonneg_left hmarkov (show 0 ≤ 1 / L by positivity)
      linarith [hTot_avg]
    rw [le_div_iff₀ hτ]; linarith
  refine ⟨E, hE_meas, hE_sub, hE_dens, ?_⟩
  intro T₀ hT₀ j₁ hj1 j₂ hj2 hlt
  have hTot_T : TotalErr T₀ ≤ τ := by
    by_contra hgt; push Not at hgt; exact hT₀.2 ⟨hT₀.1, hgt⟩
  have h1 : (if cA_p j₁ j₂ < cB_p j₁ j₂ then
      ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂) (cB_p j₁ j₂) T₀ else 0) ≤
      ∑ j₂' ∈ Finset.range N_net, if cA_p j₁ j₂' < cB_p j₁ j₂' then
        ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂') (cB_p j₁ j₂') T₀ else 0 :=
    Finset.single_le_sum (f := fun j₂' => if cA_p j₁ j₂' < cB_p j₁ j₂' then
      ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂') (cB_p j₁ j₂') T₀ else 0)
      (fun j₂' _ => by
        split_ifs
        · exact Finset.sum_nonneg fun h _ => mul_nonneg (Nat.cast_nonneg _) (abelErr_nonneg _ _ _ _)
        · exact le_rfl) hj2
  have h2 : (∑ j₂' ∈ Finset.range N_net, if cA_p j₁ j₂' < cB_p j₁ j₂' then
      ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁ j₂') (cB_p j₁ j₂') T₀ else 0) ≤ TotalErr T₀ :=
    Finset.single_le_sum (f := fun j₁' => ∑ j₂' ∈ Finset.range N_net, if cA_p j₁' j₂' < cB_p j₁' j₂' then
      ∑ h ∈ Finset.Icc 1 R_cut, (h : ℝ) * abelErr h (cA_p j₁' j₂') (cB_p j₁' j₂') T₀ else 0)
      (fun j₁' _ => Finset.sum_nonneg fun j₂' _ => by
        split_ifs
        · exact Finset.sum_nonneg fun h _ => mul_nonneg (Nat.cast_nonneg _) (abelErr_nonneg _ _ _ _)
        · exact le_rfl) hj1
  simp only [hlt, ↓reduceIte] at h1
  exact (h1.trans h2).trans hTot_T

/-- Single-pair Haar-averaged Abel error step for a net cell `(cA, cB)`. -/
lemma two_sided_net_abel_avg_step {a b X L c₁ C_ch K_log C_abel_avg Ω_max : ℝ} {h k : ℕ}
    (ha : 0 < a) (hb_pos : 0 < b) (hX16 : 16 ≤ X) (hL_eq : L = Real.log X)
    (hL_ge100 : 100 ≤ L) (h2Ω_le : 2 * Ω_max ≤ Real.sqrt L)
    (hK_eq : K_log = |Real.log (a / (2 * Real.pi))| + |Real.log (b / (2 * Real.pi))| + 6)
    (hC_eq : C_abel_avg = 4 * C_ch + 32 * K_log + 36)
    (hinv_sqL_le : 1 / Real.sqrt L ≤ L ^ (-c₁)) (hinv_L_le : 1 / L ≤ L ^ (-c₁))
    (hsqX_ge : L ^ 4 / 384 ≤ Real.sqrt X) (ha_L : 2 * Real.pi / a ≤ L / 1000)
    (h2k_ge : L ^ 2 ≤ (2 : ℝ) ^ k) (h2k_sqX : (2 : ℝ) ^ k ≤ (a / (2 * Real.pi)) * Real.sqrt X)
    (hcA_inv_sqX : 2 * Real.pi / a ≤ Real.sqrt X)
    (hcB_sqX : (b / (2 * Real.pi)) * Real.exp Ω_max ≤ Real.sqrt X)
    {cA cB : ℝ} (hcA_lo : a / (2 * Real.pi) ≤ cA) (hcA_hi : cA ≤ (a / (2 * Real.pi)) * Real.exp Ω_max)
    (hcB_lo : b / (2 * Real.pi) ≤ cB) (hcB_hi : cB ≤ (b / (2 * Real.pi)) * Real.exp Ω_max)
    (hlt : cA < cB)
    (hAvg_h : (1 / Real.log X) * ∫ u in Set.Icc (Real.sqrt X) X, moebiusCorrNorm h u / u ≤ C_ch * L ^ (-c₁)) :
    (1 / Real.log X) * ∫ T₀ in Set.Icc (Real.sqrt X) X, abelErr h cA cB T₀ / T₀ ≤
      C_abel_avg * L ^ (-c₁) := by
  have hX_pos : 0 < X := by linarith only [hX16]
  have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hL_pos : 0 < L := by linarith only [hL_ge100]
  have hL_ge1 : 1 ≤ L := by linarith only [hL_ge100]
  have hcA_pos : 0 < cA := lt_of_lt_of_le (by positivity) hcA_lo
  have hhab := haar_abelErr_bound (h := h) (k := k) hX16 hcA_pos hlt.le
    (h2k_sqX.trans (mul_le_mul_of_nonneg_right hcA_lo hsq_pos.le))
    (hcB_hi.trans hcB_sqX)
    ((one_div_le_one_div_of_le (by positivity) hcA_lo).trans (by rw [one_div_div]; exact hcA_inv_sqX))
    hAvg_h
  have hlog_cA : |Real.log cA| ≤ |Real.log (a / (2 * Real.pi))| + Ω_max := by
    have h1 := Real.log_le_log (by positivity) hcA_lo
    have h2 := Real.log_le_log hcA_pos hcA_hi
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
    rw [abs_le]; constructor <;> linarith only [h1, h2, neg_abs_le (Real.log (a / (2 * Real.pi))),
      le_abs_self (Real.log (a / (2 * Real.pi)))]
  have hlog_cB : |Real.log cB| ≤ |Real.log (b / (2 * Real.pi))| + Ω_max := by
    have h1 := Real.log_le_log (by positivity) hcB_lo
    have h2 := Real.log_le_log (lt_of_lt_of_le (by positivity) hcB_lo) hcB_hi
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
    rw [abs_le]; constructor <;> linarith only [h1, h2, neg_abs_le (Real.log (b / (2 * Real.pi))),
      le_abs_self (Real.log (b / (2 * Real.pi)))]
  have hKlog_nn : 0 ≤ K_log := by rw [hK_eq]; positivity
  have hlog_term : (8 * (|Real.log cB| + |Real.log cA| + 4)) / L ≤ (8 * K_log + 8) * L ^ (-c₁) := by
    have hnum : |Real.log cB| + |Real.log cA| + 4 ≤ K_log + Real.sqrt L := by
      rw [hK_eq]; linarith only [hlog_cA, hlog_cB, h2Ω_le]
    have hdiv_sq : Real.sqrt L / L = 1 / Real.sqrt L := by
      have hsq := Real.mul_self_sqrt hL_pos.le
      field_simp [hL_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']; linarith only [hsq]
    calc (8 * (|Real.log cB| + |Real.log cA| + 4)) / L
        ≤ (8 * (K_log + Real.sqrt L)) / L := div_le_div_of_nonneg_right (by linarith only [hnum]) hL_pos.le
      _ = 8 * K_log * (1 / L) + 8 * (1 / Real.sqrt L) := by rw [← hdiv_sq]; ring
      _ ≤ 8 * K_log * L ^ (-c₁) + 8 * L ^ (-c₁) :=
          add_le_add (mul_le_mul_of_nonneg_left hinv_L_le (by positivity))
            (mul_le_mul_of_nonneg_left hinv_sqL_le (by norm_num))
      _ = (8 * K_log + 8) * L ^ (-c₁) := by ring
  have hinv_2k : 1 / (2 : ℝ) ^ k ≤ L ^ (-c₁) :=
    (one_div_le_one_div_of_le (by positivity) h2k_ge).trans
      ((one_div_le_one_div_of_le hL_pos (by nlinarith only [hL_ge1])).trans hinv_L_le)
  have hinv_cA : 1 / (cA * Real.sqrt X) ≤ L ^ (-c₁) := by
    have h1 : 1 / (cA * Real.sqrt X) ≤ 4 * Real.pi / (a * Real.sqrt X) := by
      calc 1 / (cA * Real.sqrt X) ≤ 1 / ((a / (2 * Real.pi)) * Real.sqrt X) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hcA_lo hsq_pos.le)
        _ = 2 * Real.pi / (a * Real.sqrt X) := by field_simp [ha.ne', hsq_pos.ne', Real.pi_ne_zero]
        _ ≤ 4 * Real.pi / (a * Real.sqrt X) := div_le_div_of_nonneg_right (by linarith only [Real.pi_pos]) (by positivity)
    have h2 : 4 * Real.pi / (a * Real.sqrt X) ≤ 1 / L := by
      rw [show 4 * Real.pi / (a * Real.sqrt X) = 2 * (2 * Real.pi / a) / Real.sqrt X by ring]
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha_L (by norm_num)) (by positivity) hsqX_ge).trans ?_
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have hsq : 10000 ≤ L ^ 2 := by nlinarith only [hL_ge100]
      have heq1 : 2 * (L / 1000) * L = L ^ 2 / 500 := by ring
      have heq2 : 1 * (L ^ 4 / 384) = (L ^ 2 / 384) * L ^ 2 := by ring
      nlinarith only [hsq, heq1, heq2]
    exact (h1.trans h2).trans hinv_L_le
  have hLmc_nn : 0 ≤ L ^ (-c₁) := by positivity
  have hcomb_eq : 2 * (2 * (C_ch * L ^ (-c₁)) + (8 * K_log + 8) * L ^ (-c₁) + (L ^ (-c₁) + L ^ (-c₁))) =
      (4 * C_ch + 16 * K_log + 20) * L ^ (-c₁) := by ring
  have hcoeff_le : (4 * C_ch + 16 * K_log + 20) * L ^ (-c₁) ≤ C_abel_avg * L ^ (-c₁) := by
    rw [hC_eq]; exact mul_le_mul_of_nonneg_right (by linarith only [hKlog_nn]) hLmc_nn
  rw [← hL_eq] at hhab ⊢
  linarith only [hhab, hlog_term, hinv_2k, hinv_cA, hcomb_eq, hcoeff_le]

/-- Algebraic step bounding the Markov exceptional-set logarithmic density by `C' * L ^ (-c')`. -/
lemma two_sided_dens_step {L c₁ c' C_abel_avg C' : ℝ} {N_net R_cut : ℕ}
    (hL_ge1 : 1 ≤ L) (hc1_pos : 0 < c₁) (hC_abel : 0 ≤ C_abel_avg) (hC'_pos : 0 < C')
    (hc'_eq : c' = c₁ / 40) (hC'_ge : 16 * C_abel_avg ≤ C')
    (hN_net_le : (N_net : ℝ) ≤ 4 * L ^ (c₁ / 9)) (hR_le : (R_cut : ℝ) ≤ L ^ (c₁ / 10)) :
    ((N_net : ℝ) ^ 2 * (R_cut : ℝ) ^ 2 * (C_abel_avg * L ^ (-c₁))) / L ^ (-c₁ / 6) ≤
      C' * L ^ (-c') := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hN2 : (N_net : ℝ) ^ 2 ≤ 16 * L ^ (2 * c₁ / 9) := by
    calc (N_net : ℝ) ^ 2 ≤ (4 * L ^ (c₁ / 9)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN_net_le 2
      _ = 16 * L ^ (2 * c₁ / 9) := by
          rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num,
            ← Real.rpow_natCast (L ^ (c₁ / 9)) 2, ← Real.rpow_mul hL_pos.le]
          congr 2; ring
  have hR2 : (R_cut : ℝ) ^ 2 ≤ L ^ (c₁ / 5) := by
    calc (R_cut : ℝ) ^ 2 ≤ (L ^ (c₁ / 10)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2
      _ = L ^ (c₁ / 5) := by
          rw [← Real.rpow_natCast (L ^ (c₁ / 10)) 2, ← Real.rpow_mul hL_pos.le]
          congr 1; ring
  have hN2R2 : (N_net : ℝ) ^ 2 * (R_cut : ℝ) ^ 2 * L ^ (-c₁) ≤ 16 * L ^ (-c₁ / 2) := by
    calc (N_net : ℝ) ^ 2 * (R_cut : ℝ) ^ 2 * L ^ (-c₁)
        ≤ (16 * L ^ (2 * c₁ / 9)) * L ^ (c₁ / 5) * L ^ (-c₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hN2 hR2 (sq_nonneg _) (by positivity)) (by positivity)
      _ = 16 * L ^ (2 * c₁ / 9 + c₁ / 5 + -c₁) := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; ring_nf
      _ ≤ 16 * L ^ (-c₁ / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith only [hc1_pos])) (by norm_num)
  have hdiv : ((N_net : ℝ) ^ 2 * (R_cut : ℝ) ^ 2 * (C_abel_avg * L ^ (-c₁))) / L ^ (-c₁ / 6) ≤
      (16 * C_abel_avg) * L ^ (-c₁ / 3) := by
    have hnum : (N_net : ℝ) ^ 2 * (R_cut : ℝ) ^ 2 * (C_abel_avg * L ^ (-c₁)) ≤
        (16 * C_abel_avg) * L ^ (-c₁ / 2) := by
      calc _ = C_abel_avg * ((N_net : ℝ) ^ 2 * (R_cut : ℝ) ^ 2 * L ^ (-c₁)) := by ring
        _ ≤ C_abel_avg * (16 * L ^ (-c₁ / 2)) := mul_le_mul_of_nonneg_left hN2R2 hC_abel
        _ = (16 * C_abel_avg) * L ^ (-c₁ / 2) := by ring
    calc _ ≤ ((16 * C_abel_avg) * L ^ (-c₁ / 2)) / L ^ (-c₁ / 6) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (16 * C_abel_avg) * L ^ (-c₁ / 3) := by
          rw [mul_div_assoc, ← Real.rpow_sub hL_pos]; congr 2; ring
  exact hdiv.trans (mul_le_mul hC'_ge
    (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by rw [hc'_eq]; linarith only [hc1_pos]))
    (by positivity) hC'_pos.le)

/-- Pure-real assembly step combining the 6 error terms on `[√X, X] \ E` into `C' * (log T₀)^{-c'}`. -/
lemma two_sided_pointwise_combine
    {a b M_V X L T₀ c₁ β c' δ Ω_max ω_g1 ω_g2 K_diag K_tail K_bnd K_small C_lip C_l2 C'
      err_full err_grid abel_term : ℝ} {R_cut : ℕ}
    (ha : 0 < a) (hab : a < b)
    (hX_pos : 0 < X) (hL_eq : L = Real.log X) (hL_ge100 : 100 ≤ L) (hc1_pos : 0 < c₁)
    (hβ_eq : β = c₁ / 40) (hc'_eq : c' = c₁ / 40) (hδ_eq : δ = L ^ (-c₁ / 10))
    (hT_lo : Real.sqrt X ≤ T₀) (hT_hi : T₀ ≤ X)
    (hω1_hi : ω_g1 ≤ Ω_max) (hω2_hi : ω_g2 ≤ Ω_max) (hexp_Ω : Real.exp Ω_max = L ^ β)
    (hR_ge_half : L ^ (c₁ / 10) / 2 ≤ (R_cut : ℝ))
    (hdiag_sq : 1 / Real.sqrt (a * Real.sqrt X / (2 * Real.pi)) ≤ L ^ (-c'))
    (hbnd_sq : (R_cut : ℝ) ^ 2 / Real.sqrt X ≤ L ^ (-c'))
    (hinv_a_sqX : 4 * Real.pi / (a * Real.sqrt X) ≤ δ)
    (hK_diag_nn : 0 ≤ K_diag)
    (hK_tail_eq : K_tail = 4 * M_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2))
    (hK_bnd_nn : 0 ≤ K_bnd) (hC_lip_nn : 0 ≤ C_lip) (hC_l2_nn : 0 ≤ C_l2)
    (hC'_ge : K_diag + K_tail + K_bnd + K_small + C_lip + 2 * C_l2 * (3 + 30 * b) + 1 ≤ C')
    (hC'_pos : 0 < C')
    (hoff : err_full ≤ err_grid + C_lip * δ +
      C_l2 * (3 + 30 * b * Real.exp Ω_max) * Real.sqrt (δ + 4 * Real.pi / (a * T₀)))
    (hfix : err_grid ≤ K_diag / Real.sqrt (a * T₀ / (2 * Real.pi)) +
      2 * M_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2) * Real.exp (2 * max ω_g1 ω_g2) / (R_cut : ℝ) +
      K_bnd * (R_cut : ℝ) ^ 2 / T₀ + abel_term)
    (habel_term : abel_term ≤ K_small * L ^ (-c')) :
    err_full ≤ C' * (Real.log T₀) ^ (-c') := by
  have hb_pos : 0 < b := lt_trans ha hab
  have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hT_pos : 0 < T₀ := lt_of_lt_of_le hsq_pos hT_lo
  have hL_pos : 0 < L := by linarith only [hL_ge100]
  have hL_ge1 : 1 ≤ L := by linarith only [hL_ge100]
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have hc'_pos : 0 < c' := by rw [hc'_eq]; positivity
  have hlogba_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have ht1 : K_diag / Real.sqrt (a * T₀ / (2 * Real.pi)) ≤ K_diag * L ^ (-c') := by
    have h1 : 1 / Real.sqrt (a * T₀ / (2 * Real.pi)) ≤ 1 / Real.sqrt (a * Real.sqrt X / (2 * Real.pi)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT_lo ha.le) (by positivity)))
    calc K_diag / Real.sqrt (a * T₀ / (2 * Real.pi)) = K_diag * (1 / Real.sqrt (a * T₀ / (2 * Real.pi))) := by ring
      _ ≤ K_diag * L ^ (-c') := mul_le_mul_of_nonneg_left (h1.trans hdiag_sq) hK_diag_nn
  have ht2 : 2 * M_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2) *
        Real.exp (2 * max ω_g1 ω_g2) / (R_cut : ℝ) ≤ K_tail * L ^ (-c') := by
    have hE2 : Real.exp (2 * max ω_g1 ω_g2) ≤ L ^ (2 * β) := by
      calc Real.exp (2 * max ω_g1 ω_g2) ≤ Real.exp (2 * Ω_max) :=
            Real.exp_le_exp.mpr (by linarith only [max_le hω1_hi hω2_hi])
        _ = (L ^ β) ^ 2 := by rw [two_mul, Real.exp_add, sq, hexp_Ω]
        _ = L ^ (2 * β) := by rw [← Real.rpow_natCast (L ^ β) 2, ← Real.rpow_mul hL_pos.le]; congr 1; ring
    have hrat : Real.exp (2 * max ω_g1 ω_g2) / (R_cut : ℝ) ≤ 2 * L ^ (-c') := by
      calc _ ≤ L ^ (2 * β) / (L ^ (c₁ / 10) / 2) := div_le_div₀ (by positivity) hE2 (by positivity) hR_ge_half
        _ = 2 * L ^ (2 * β + -(c₁ / 10)) := by
            rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, mul_right_comm,
              ← Real.rpow_add hL_pos]; ring
        _ ≤ 2 * L ^ (-c') := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by rw [hβ_eq, hc'_eq]; linarith only [hc1_pos])) (by norm_num)
    calc _ = (2 * M_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2)) *
            (Real.exp (2 * max ω_g1 ω_g2) / (R_cut : ℝ)) := by ring
      _ ≤ (2 * M_V ^ 2 * b ^ 2 * (Real.log (b / a) + 2)) * (2 * L ^ (-c')) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = K_tail * L ^ (-c') := by rw [hK_tail_eq]; ring
  have ht3 : K_bnd * (R_cut : ℝ) ^ 2 / T₀ ≤ K_bnd * L ^ (-c') := by
    have h1 : (R_cut : ℝ) ^ 2 / T₀ ≤ (R_cut : ℝ) ^ 2 / Real.sqrt X :=
      div_le_div_of_nonneg_left (sq_nonneg _) hsq_pos hT_lo
    calc K_bnd * (R_cut : ℝ) ^ 2 / T₀ = K_bnd * ((R_cut : ℝ) ^ 2 / T₀) := by ring
      _ ≤ K_bnd * L ^ (-c') := mul_le_mul_of_nonneg_left (h1.trans hbnd_sq) hK_bnd_nn
  have ht5 : C_lip * δ ≤ C_lip * L ^ (-c') := by
    rw [hδ_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by rw [hc'_eq]; linarith only [hc1_pos])) hC_lip_nn
  have ht6 : C_l2 * (3 + 30 * b * Real.exp Ω_max) * Real.sqrt (δ + 4 * Real.pi / (a * T₀)) ≤
      2 * C_l2 * (3 + 30 * b) * L ^ (-c') := by
    have h4pi_T : 4 * Real.pi / (a * T₀) ≤ δ :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hT_lo ha.le)).trans hinv_a_sqX
    have hsq_2δ : Real.sqrt (δ + 4 * Real.pi / (a * T₀)) ≤ 2 * L ^ (-c₁ / 20) := by
      have h1 : Real.sqrt (δ + 4 * Real.pi / (a * T₀)) ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt (by linarith only [h4pi_T])
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsqδ : Real.sqrt δ = L ^ (-c₁ / 20) := by
        rw [hδ_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; congr 1; ring
      rw [Real.sqrt_mul (by norm_num), hsqδ] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hsq2 (by positivity))
    have h3_le : 3 + 30 * b * Real.exp Ω_max ≤ (3 + 30 * b) * L ^ β := by
      rw [hexp_Ω]; nlinarith only [Real.one_le_rpow hL_ge1 hβ_pos.le]
    have hprod : (3 + 30 * b * Real.exp Ω_max) * Real.sqrt (δ + 4 * Real.pi / (a * T₀)) ≤
        2 * (3 + 30 * b) * L ^ (-c') := by
      calc _ ≤ ((3 + 30 * b) * L ^ β) * (2 * L ^ (-c₁ / 20)) :=
            mul_le_mul h3_le hsq_2δ (Real.sqrt_nonneg _) (by positivity)
        _ = 2 * (3 + 30 * b) * (L ^ β * L ^ (-c₁ / 20)) := by ring
        _ = 2 * (3 + 30 * b) * L ^ (-c') := by rw [← Real.rpow_add hL_pos]; congr 2; rw [hβ_eq, hc'_eq]; ring
    calc _ = C_l2 * ((3 + 30 * b * Real.exp Ω_max) * Real.sqrt (δ + 4 * Real.pi / (a * T₀))) := by ring
      _ ≤ C_l2 * (2 * (3 + 30 * b) * L ^ (-c')) := mul_le_mul_of_nonneg_left hprod hC_l2_nn
      _ = 2 * C_l2 * (3 + 30 * b) * L ^ (-c') := by ring
  have hL_to_T₀ : L ^ (-c') ≤ (Real.log T₀) ^ (-c') := by
    have hlogT_pos : 0 < Real.log T₀ := by
      have h1 : Real.exp 1 ≤ Real.sqrt X := by
        have := Real.exp_le_exp.mpr (show (1 : ℝ) ≤ L / 2 by linarith only [hL_ge100])
        rwa [show Real.exp (L / 2) = Real.sqrt X by
          rw [hL_eq, Real.sqrt_eq_rpow, ← Real.exp_log hX_pos, ← Real.exp_mul, Real.log_exp]; congr 1; ring] at this
      have := Real.log_le_log (Real.exp_pos 1) (h1.trans hT_lo)
      rw [Real.log_exp] at this; linarith only [this]
    exact Real.rpow_le_rpow_of_nonpos hlogT_pos (by rw [hL_eq]; exact Real.log_le_log hT_pos hT_hi) (by linarith only [hc'_pos])
  have hsum_C : (K_diag + K_tail + K_bnd + K_small + C_lip + 2 * C_l2 * (3 + 30 * b)) * L ^ (-c') ≤
      C' * (Real.log T₀) ^ (-c') :=
    mul_le_mul (by linarith only [hC'_ge]) hL_to_T₀ (by positivity) hC'_pos.le
  have hdist_sum :
      K_diag * L ^ (-c') + K_tail * L ^ (-c') + K_bnd * L ^ (-c') + K_small * L ^ (-c') +
      C_lip * L ^ (-c') + 2 * C_l2 * (3 + 30 * b) * L ^ (-c') =
      (K_diag + K_tail + K_bnd + K_small + C_lip + 2 * C_l2 * (3 + 30 * b)) * L ^ (-c') := by ring
  linarith only [hoff, hfix, ht1, ht2, ht3, habel_term, ht5, ht6, hsum_C, hdist_sum]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `abelErr_le_three` at `h = 1, c_A = 1, c_B = 2, T₀ = 1`. -/
example : abelErr 1 1 2 1 ≤ 3 :=
  abelErr_le_three zero_lt_one (by norm_num) zero_lt_one (by norm_num)

end BallotBessel.ChowlaShell
