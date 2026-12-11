/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HardGapBarrier1.ShellLowerBound.T3D_MatomakiRadziwillPart1
import BallotBessel.ShortExpSum.MinorArcs
import BallotBessel.ShortExpSum.MajorArcs
import BallotBessel.ShortExpSum.MainHelpers

/-!
# Unconditional Quantitative Short-Interval Exponential Sum Bound for `μ` (`Main`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
assembly of `TT25` Eq. `(3.18)` / `MRT15` Thm. 1.7 for `μ` (`tt25_short_exp_sum_mu`), convenience
variants (`bvExp`, `Icc`, continuous integral), master bundle, and concrete witness for `TT25-D`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Filter MeasureTheory
open BallotBessel.NonPretentious HardGapBarrier1.ShellLowerBound
open OpenAI.PrimeGaps

namespace BallotBessel.ShortExpSum

set_option maxHeartbeats 1200000 in
/-- **Headline Unconditional Quantitative Short-Interval Exponential Sum Bound for `μ` (`tt25_short_exp_sum_mu`):**
Proves `TT25` Eq. `(3.18)` / `MRT15` Thm. 1.7 for `μ` completely unconditionally (`Bucket B = 0`,
zero `RiemannHypothesis`) with explicit exponent `c = 1 / 500000`. -/
theorem tt25_short_exp_sum_mu :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 100 →
        ∀ X : ℝ, X₀ ≤ X →
          ∀ N' : ℝ, X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
            ∀ M : ℕ, Real.exp ((Real.log X) ^ ((1 - ε₁) / 10)) ≤ (M : ℝ) →
              (M : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) →
              ∀ α : ℝ,
                (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                  ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M),
                    (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ ≤
                  C * (Real.log X) ^ (-c) := by
  obtain ⟨X_maj, hX_maj, hMaj⟩ := tt25_major_arc_sifted_mu_quant
  -- Collect all asymptotic `L = Real.log X` thresholds once
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp main_asymptotic_eventually
  refine ⟨1 / 500000, 5000 * Real.exp 25, max (max X_maj (Real.exp (max L₀ 10000))) 100,
    by norm_num, by positivity, by linarith [le_max_right (max X_maj (Real.exp (max L₀ 10000))) (100 : ℝ)], ?_⟩
  intro ε₁ hε₁_pos hε₁_le X hX N' hN'_lo hN'_hi M hM_lo hM_hi α
  set L : ℝ := Real.log X
  have hX_maj_le : X_maj ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hL_ge_max : max L₀ 10000 ≤ L := by
    have h1 : Real.exp (max L₀ 10000) ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hL_ev := hL₀ L ((le_max_left _ _).trans hL_ge_max)
  obtain ⟨hL10k, h21, hst, hQ_le_st, hstQ_exp, hlog4k, hQ0_ge8, hQ0_half, hH_gap, hH_ge16Q,
    hM_exp5, hH_M_L, hM_N_L, hP1_4, hP1_lo, hP2_lo, hLhalf_P1, hP2_H_bd⟩ := hL_ev
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := by linarith [le_max_right (max X_maj (Real.exp (max L₀ 10000))) (100 : ℝ)]
  have hN'_ge_exp : Real.exp ((4 / 10 : ℝ) * L) ≤ N' := by
    rw [Real.rpow_def_of_pos hX_pos] at hN'_lo; simpa [L, mul_comm] using hN'_lo
  have hN'_32 : 32 ≤ N' := by linarith [Real.add_one_le_exp ((4 / 10 : ℝ) * L)]
  set Q₀ : ℕ := ⌊L ^ (1 / 10000 : ℝ)⌋₊
  have hQ₀_pos : 0 < Q₀ := by omega
  have hQ₀_le_L : (Q₀ : ℝ) ≤ L ^ (1 / 10000 : ℝ) := Nat.floor_le (by positivity)
  set H : ℕ := (⌊Real.exp (L ^ (1 / 40000 : ℝ))⌋₊ / Q₀) * Q₀
  have hH_hi : (H : ℝ) ≤ Real.exp (L ^ (1 / 40000 : ℝ)) :=
    (by exact_mod_cast Nat.div_mul_le_self _ Q₀ : (H : ℝ) ≤ (⌊Real.exp (L ^ (1 / 40000 : ℝ))⌋₊ : ℝ)).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have hH_lo : Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ (H : ℝ) := by
    have hmod : ⌊Real.exp (L ^ (1 / 40000 : ℝ))⌋₊ - H < Q₀ := by
      have hdm := Nat.div_add_mod ⌊Real.exp (L ^ (1 / 40000 : ℝ))⌋₊ Q₀
      have hml := Nat.mod_lt ⌊Real.exp (L ^ (1 / 40000 : ℝ))⌋₊ hQ₀_pos
      dsimp only [H]; rw [Nat.mul_comm] at hdm; omega
    have hfl := Nat.lt_floor_add_one (Real.exp (L ^ (1 / 40000 : ℝ)))
    have hsub : (⌊Real.exp (L ^ (1 / 40000 : ℝ))⌋₊ : ℝ) - (H : ℝ) ≤ (Q₀ : ℝ) := by
      have : ⌊Real.exp (L ^ (1 / 40000 : ℝ))⌋₊ ≤ H + Q₀ := by omega
      have hcast : (⌊Real.exp (L ^ (1 / 40000 : ℝ))⌋₊ : ℝ) ≤ (H : ℝ) + (Q₀ : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hH16 : 16 ≤ H := by
    have : (16 : ℝ) ≤ (H : ℝ) := by linarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ L) (by norm_num : (0 : ℝ) ≤ 1 / 10000)]
    exact_mod_cast this
  have hM_ge_exp99 : Real.exp (L ^ (99 / 1000 : ℝ)) ≤ (M : ℝ) :=
    (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))).trans hM_lo
  have hHM : H ≤ M := by
    have : (H : ℝ) ≤ (M : ℝ) := hH_hi.trans ((le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)).trans (hH_M_L.trans hM_ge_exp99))
    exact_mod_cast this
  have hMN' : (M : ℝ) ≤ N' := hM_hi.trans ((le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)).trans (hM_N_L.trans hN'_ge_exp))
  have hHN' : (H : ℝ) ≤ N' := (by exact_mod_cast hHM : (H : ℝ) ≤ (M : ℝ)).trans hMN'
  -- Step 1: Subdivide length `M` into blocks of length `H`
  have hsubdiv := short_exp_sum_block_subdivide (f := fun m => (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ)))
    (fun m => by rw [norm_mul, cexp_eq_bvExp, norm_bvExp, mul_one]; exact norm_moebius_le_one_main m)
    hN'_32 (by omega) hHM hMN'
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hM_ge_exp99
  have hH_div_M : 2 * (H : ℝ) / (M : ℝ) ≤ 2 * L ^ (-(1 / 500000 : ℝ)) := by
    have h1 : (H : ℝ) / (M : ℝ) ≤ L ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_le_iff₀ hM_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hL_pos]
      exact (mul_le_mul_of_nonneg_right hH_hi hL_pos.le).trans (hH_M_L.trans hM_ge_exp99)
    have h2 : L ^ (-(1 : ℝ)) ≤ L ^ (-(1 / 500000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith [show 2 * (H : ℝ) / (M : ℝ) = 2 * ((H : ℝ) / (M : ℝ)) by ring]
  have hM_div_N : (M : ℝ) / N' ≤ L ^ (-(1 / 500000 : ℝ)) := by
    have h1 : (M : ℝ) / N' ≤ L ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_le_iff₀ (by linarith : 0 < N'), mul_comm, ← div_eq_mul_inv, le_div_iff₀ hL_pos]
      exact (mul_le_mul_of_nonneg_right hM_hi hL_pos.le).trans (hM_N_L.trans hN'_ge_exp)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  -- Step 2: Dirichlet approximation with `N_dir = H / Q₀` (`N_dir * Q₀ = H` EXACTLY!)
  set N_dir : ℕ := H / Q₀
  have hNdir_mul : N_dir * Q₀ = H := by dsimp only [N_dir, H]; rw [Nat.mul_div_cancel _ hQ₀_pos]
  have hNdir_ge1 : 1 ≤ N_dir := by
    have hHQ : Q₀ ≤ H := by
      have : (Q₀ : ℝ) ≤ (H : ℝ) := by linarith
      exact_mod_cast this
    exact Nat.div_pos hHQ hQ₀_pos
  obtain ⟨a, q, hq1, hq_le, hcop, happrox⟩ := dirichlet_approx α hNdir_ge1
  have happrox_Q0 : |α - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * (H : ℝ)) := by
    refine happrox.trans_eq ?_
    have hcast : (N_dir : ℝ) * (Q₀ : ℝ) = (H : ℝ) := by exact_mod_cast hNdir_mul
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hN_pos : (0 : ℝ) < (N_dir : ℝ) := Nat.cast_pos.mpr hNdir_ge1
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← hcast]; field_simp [hq_pos.ne', hN_pos.ne', (Nat.cast_pos.mpr hQ₀_pos).ne']
  -- Step 3: Split into Major Arc (`q ≤ Q₀`) vs Minor Arc (`Q₀ < q`)
  have hblock_bd : (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
          (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ ≤
      (4900 * Real.exp 25) * L ^ (-(1 / 500000 : ℝ)) := by
    by_cases hmaj_case : q ≤ Q₀
    · -- Major arc: strip `1 - 1_{goodPred L}` via Selberg rough sieve + call `tt25_major_arc_sifted_mu_quant`
      have heq_bv : ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
              (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ =
          ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
              (ArithmeticFunction.moebius m : ℂ) * bvExp ((m : ℝ) * α)‖ :=
        Finset.sum_congr rfl fun n _ => congrArg norm (congrArg _ (Finset.sum_congr rfl fun m _ => by rw [cexp_eq_bvExp]))
      rw [heq_bv]
      have hstQ_N' : (starQ L : ℝ) ≤ (N' / 2) ^ (1 / 2 : ℝ) := by
        have h1 : Real.exp (L / 50) ≤ N' / 2 := by
          have h2 : 2 * Real.exp (L / 50) ≤ Real.exp ((4 / 10 : ℝ) * L) := by
            have h2e : (2 : ℝ) ≤ Real.exp ((1 / 5 : ℝ) * L) := by linarith [Real.add_one_le_exp ((1 / 5 : ℝ) * L)]
            calc 2 * Real.exp (L / 50) ≤ Real.exp ((1 / 5 : ℝ) * L) * Real.exp (L / 50) := mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
              _ = Real.exp ((11 / 50 : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp ((4 / 10 : ℝ) * L) := Real.exp_le_exp.mpr (by linarith)
          linarith
        have h2 : Real.exp (L / 100) = (Real.exp (L / 50)) ^ (1 / 2 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
        exact hstQ_exp.trans (h2 ▸ Real.rpow_le_rpow (Real.exp_pos _).le h1 (by norm_num))
      have hstrip := sifted_rough_diff_bound hL10k hN'_32 (by omega) hHN' h21 hst hQ_le_st hstQ_N' hlog4k (α := α)
      have hmaj_bd := hMaj X hX_maj_le N' hN'_lo hN'_hi H hH_lo hH_hi a q hq1 hmaj_case α happrox_Q0
      have h1 : L ^ (-(1 / 20000 : ℝ)) ≤ L ^ (-(1 / 500000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : L ^ (-(1 / 320000 : ℝ)) ≤ L ^ (-(1 / 500000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hexp25 : (1 : ℝ) ≤ Real.exp 25 := Real.one_le_exp (by norm_num)
      have hLneg : 0 ≤ L ^ (-(1 / 500000 : ℝ)) := by positivity
      calc _ ≤ 100 * L ^ (-(1 / 20000 : ℝ)) + (4080 * Real.exp 25) * L ^ (-(1 / 320000 : ℝ)) := by linarith
        _ ≤ 100 * L ^ (-(1 / 500000 : ℝ)) + (4080 * Real.exp 25) * L ^ (-(1 / 500000 : ℝ)) := by gcongr
        _ ≤ (4900 * Real.exp 25) * L ^ (-(1 / 500000 : ℝ)) := by nlinarith only [hexp25, hLneg]
    · -- Minor arc: apply `tt25_minor_arc_mu_quant` with `W = Q₀`, `P₁ = ⌊exp(L^{1/100000})⌋₊`, `P₂ = ⌊exp(L^{1/50000})⌋₊`
      have hq_gt : Q₀ < q := Nat.lt_of_not_ge hmaj_case
      have heq_er : ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
              (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ =
          ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
              (ArithmeticFunction.moebius m : ℂ) * eReal (α * (m : ℝ))‖ :=
        Finset.sum_congr rfl fun n _ => congrArg norm (congrArg _ (Finset.sum_congr rfl fun m _ => by rw [cexp_eq_eReal]))
      rw [heq_er]
      set P₁ : ℕ := ⌊Real.exp (L ^ (1 / 100000 : ℝ))⌋₊
      set P₂ : ℕ := ⌊Real.exp (L ^ (1 / 50000 : ℝ))⌋₊
      have hP12 : P₁ ≤ P₂ := Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
      have hP2_hi : (P₂ : ℝ) ≤ Real.exp (L ^ (1 / 50000 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
      have hP1_hi : (P₁ : ℝ) ≤ Real.exp (L ^ (1 / 100000 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
      have hP2_H : P₂ ≤ H := by
        have hmid : Real.exp (L ^ (1 / 50000 : ℝ)) ≤ Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
          have hge1 : (1 : ℝ) ≤ (2 * L ^ (1 / 40000 : ℝ)) * L ^ (1 / 10000 : ℝ) := by
            have h1 := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ L) (by norm_num : (0 : ℝ) ≤ 1 / 40000)
            have h2 := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ L) (by norm_num : (0 : ℝ) ≤ 1 / 10000)
            nlinarith only [h1, h2]
          nlinarith only [Real.exp_pos (L ^ (1 / 50000 : ℝ)), hge1, hP2_H_bd]
        have h1 : (P₂ : ℝ) ≤ (H : ℝ) := (hP2_hi.trans hmid).trans hH_lo
        exact_mod_cast h1
      have hP2_N : (P₂ : ℝ) ≤ (N' / 2) ^ (1 / 2 : ℝ) := by
        have h1 : Real.exp (2 * L ^ (1 / 50000 : ℝ)) ≤ N' / 2 := by
          have h2 : 2 * Real.exp (2 * L ^ (1 / 50000 : ℝ)) ≤ Real.exp ((4 / 10 : ℝ) * L) := by
            have hle : L ^ (1 / 50000 : ℝ) ≤ L ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            have h3 : 2 * Real.exp (2 * L ^ (1 / 50000 : ℝ)) ≤ Real.exp (L / 5) * Real.exp (L / 5) := by
              have h2e : 2 * Real.exp (L ^ (1 / 50000 : ℝ)) ≤ Real.exp (L / 5) := by
                have : 2 * Real.exp (L ^ (1 / 50000 : ℝ)) ≤ Real.exp (L ^ (1 / 10 : ℝ)) * L := by
                  have h4 : Real.exp (L ^ (1 / 50000 : ℝ)) ≤ Real.exp (L ^ (1 / 10 : ℝ)) := Real.exp_le_exp.mpr hle
                  nlinarith [Real.exp_pos (L ^ (1 / 10 : ℝ))]
                -- Actually direct: `2 * L ^ (1/50000) ≤ 2 * L ^ (1/10) ≤ 2 * (L / 5)`!
                have h2le : (2 : ℝ) ≤ Real.exp (L / 10) := by linarith [Real.add_one_le_exp (L / 10)]
                have h10 : L ^ (1 / 50000 : ℝ) ≤ L / 10 := by
                  have h5 : Real.exp (L ^ (1 / 10 : ℝ)) ≤ Real.exp (L / 5) := hM_exp5
                  have : L ^ (1 / 10 : ℝ) ≤ L / 5 := Real.exp_le_exp.mp h5
                  have : L ^ (1 / 50000 : ℝ) ≤ L ^ (1 / 10 : ℝ) / 2 := by
                    have hge2 : (2 : ℝ) ≤ L ^ (1 / 10 - 1 / 50000 : ℝ) := by
                      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 / 10000 : ℝ) ≤ 1 / 10 - 1 / 50000)
                      linarith [hQ0_half, show (8 : ℝ) ≤ (Q₀ : ℝ) by exact_mod_cast hQ0_ge8]
                    have := mul_le_mul_of_nonneg_left hge2 (show 0 ≤ L ^ (1 / 50000 : ℝ) by positivity)
                    rw [← Real.rpow_add hL_pos] at this; norm_num at this; linarith
                  linarith
                calc 2 * Real.exp (L ^ (1 / 50000 : ℝ)) ≤ Real.exp (L / 10) * Real.exp (L / 10) :=
                      mul_le_mul h2le (Real.exp_le_exp.mpr h10) (Real.exp_pos _).le (Real.exp_pos _).le
                  _ = Real.exp (L / 5) := by rw [← Real.exp_add]; congr 1; ring
              have hex : Real.exp (L ^ (1 / 50000 : ℝ)) ≤ Real.exp (L / 5) := (Real.exp_le_exp.mpr hle).trans hM_exp5
              have : 2 * Real.exp (2 * L ^ (1 / 50000 : ℝ)) = (2 * Real.exp (L ^ (1 / 50000 : ℝ))) * Real.exp (L ^ (1 / 50000 : ℝ)) := by
                rw [show 2 * L ^ (1 / 50000 : ℝ) = L ^ (1 / 50000 : ℝ) + L ^ (1 / 50000 : ℝ) by ring, Real.exp_add]; ring
              rw [this]; exact mul_le_mul h2e hex (Real.exp_pos _).le (Real.exp_pos _).le
            exact h3.trans_eq (by rw [← Real.exp_add]; congr 1; ring)
          linarith
        have h2 : Real.exp (L ^ (1 / 50000 : ℝ)) = (Real.exp (2 * L ^ (1 / 50000 : ℝ))) ^ (1 / 2 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
        exact hP2_hi.trans (h2 ▸ Real.rpow_le_rpow (Real.exp_pos _).le h1 (by norm_num))
      have hmin := tt25_minor_arc_mu_quant hN'_32 hH16 hHN' (by omega : 4 ≤ Q₀) hq_gt hq_le hcop happrox_Q0
        (by omega : 2 ≤ P₁) hP12 hP2_H hP2_N
      -- Bound each of the 3 minor-arc terms by `C * L^{-1/500000}`
      have ht1 : Real.log (P₁ : ℝ) / Real.log (P₂ : ℝ) ≤ 2 * L ^ (-(1 / 500000 : ℝ)) := by
        have hlogP1 : Real.log (P₁ : ℝ) ≤ L ^ (1 / 100000 : ℝ) := by
          simpa [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr (by omega)) hP1_hi
        have hlogP2 : (1 / 2 : ℝ) * L ^ (1 / 50000 : ℝ) ≤ Real.log (P₂ : ℝ) := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hP2_lo
        calc _ ≤ L ^ (1 / 100000 : ℝ) / ((1 / 2 : ℝ) * L ^ (1 / 50000 : ℝ)) := div_le_div₀ (by positivity) hlogP1 (by positivity) hlogP2
          _ = 2 * (L ^ (1 / 100000 : ℝ) / L ^ (1 / 50000 : ℝ)) := by ring
          _ = 2 * L ^ (-(1 / 100000 : ℝ)) := by rw [← Real.rpow_sub hL_pos]; norm_num
          _ ≤ 2 * L ^ (-(1 / 500000 : ℝ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
      have hP1_ge_L : L ≤ (P₁ : ℝ) := by
        have h1 : L ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
        have h2 : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 100000 : ℝ)) := by
          calc _ ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 100000 : ℝ)) * Real.exp ((1 / 4 : ℝ) * L ^ (1 / 100000 : ℝ)) :=
                mul_le_mul hLhalf_P1 hLhalf_P1 (by positivity) (Real.exp_pos _).le
            _ = Real.exp ((1 / 2 : ℝ) * L ^ (1 / 100000 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        exact (h1.trans h2).trans hP1_lo
      have ht2 : 4 / ((P₁ : ℝ) - 1) + 2 * (P₂ : ℝ) / N' ≤ 10 * L ^ (-(1 / 500000 : ℝ)) := by
        have ha : 4 / ((P₁ : ℝ) - 1) ≤ 8 * L ^ (-(1 / 500000 : ℝ)) := by
          have h1 : 4 / ((P₁ : ℝ) - 1) ≤ 8 / L := by
            rw [div_le_div_iff₀ (by linarith) hL_pos]; linarith
          have h2 : 8 / L = 8 * L ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
          exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num))
        have hb : 2 * (P₂ : ℝ) / N' ≤ 2 * L ^ (-(1 / 500000 : ℝ)) := by
          have hP2_le_M : (P₂ : ℝ) ≤ (M : ℝ) := (by exact_mod_cast (hP2_H.trans hHM))
          have : 2 * (P₂ : ℝ) / N' ≤ 2 * ((M : ℝ) / N') := by rw [mul_div_assoc]; gcongr
          linarith
        linarith
      have ht3 : 32 * ((Nat.log 2 P₂ + 1 : ℕ) : ℝ) *
          (1 / Real.sqrt (P₁ : ℝ) +
            Real.sqrt (1 / (Q₀ : ℝ) + (P₂ : ℝ) * (1 + Real.log (H : ℝ)) / (H : ℝ) +
              1 / (P₁ : ℝ) + (1 + Real.log (H : ℝ)) / (Q₀ : ℝ))) ≤
          500 * L ^ (-(1 / 500000 : ℝ)) := by
        have hlog2_P2 : ((Nat.log 2 P₂ + 1 : ℕ) : ℝ) ≤ 3 * L ^ (1 / 50000 : ℝ) := by
          have hpow : ((2 : ℝ) ^ (Nat.log 2 P₂)) ≤ (P₂ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have hlg := Real.log_le_log (by positivity) (hpow.trans hP2_hi)
          rw [Real.log_pow, Real.log_exp] at hlg
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
              have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he
          have hk : (Nat.log 2 P₂ : ℝ) ≤ 2 * L ^ (1 / 50000 : ℝ) := by nlinarith
          have hge1 : (1 : ℝ) ≤ L ^ (1 / 50000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          push_cast; linarith
        have hinv_sqrtP1 : 1 / Real.sqrt (P₁ : ℝ) ≤ L ^ (-(3 / 80000 : ℝ)) := by
          have h1 : L ^ (1 / 2 : ℝ) ≤ Real.sqrt (P₁ : ℝ) := by
            rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hL_pos.le hP1_ge_L (by norm_num)
          calc 1 / Real.sqrt (P₁ : ℝ) ≤ 1 / L ^ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by positivity) h1
            _ = L ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_neg hL_pos.le, one_div]
            _ ≤ L ^ (-(3 / 80000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hlogH_le : 1 + Real.log (H : ℝ) ≤ 2 * L ^ (1 / 40000 : ℝ) := by
          have h1 : Real.log (H : ℝ) ≤ L ^ (1 / 40000 : ℝ) := by
            simpa [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr (by omega)) hH_hi
          have hge1 : (1 : ℝ) ≤ L ^ (1 / 40000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          linarith
        have hrad : 1 / (Q₀ : ℝ) + (P₂ : ℝ) * (1 + Real.log (H : ℝ)) / (H : ℝ) +
            1 / (P₁ : ℝ) + (1 + Real.log (H : ℝ)) / (Q₀ : ℝ) ≤ 9 * L ^ (-(3 / 40000 : ℝ)) := by
          have ha : 1 / (Q₀ : ℝ) ≤ 2 * L ^ (-(3 / 40000 : ℝ)) := by
            calc 1 / (Q₀ : ℝ) ≤ 1 / (L ^ (1 / 10000 : ℝ) / 2) := one_div_le_one_div_of_le (by positivity) hQ0_half
              _ = 2 * L ^ (-(1 / 10000 : ℝ)) := by rw [Real.rpow_neg hL_pos.le]; ring
              _ ≤ 2 * L ^ (-(3 / 40000 : ℝ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
          have hb : (P₂ : ℝ) * (1 + Real.log (H : ℝ)) / (H : ℝ) ≤ L ^ (-(3 / 40000 : ℝ)) := by
            have h1 : (P₂ : ℝ) * (1 + Real.log (H : ℝ)) * L ^ (1 / 10000 : ℝ) ≤ (H : ℝ) := by
              calc _ ≤ Real.exp (L ^ (1 / 50000 : ℝ)) * (2 * L ^ (1 / 40000 : ℝ)) * L ^ (1 / 10000 : ℝ) := by gcongr
                _ ≤ Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := hP2_H_bd
                _ ≤ (H : ℝ) := hH_lo
            calc _ ≤ L ^ (-(1 / 10000 : ℝ)) := by
                  rw [Real.rpow_neg hL_pos.le, ← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity), one_mul]; exact h1
              _ ≤ L ^ (-(3 / 40000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have hc : 1 / (P₁ : ℝ) ≤ L ^ (-(3 / 40000 : ℝ)) := by
            calc 1 / (P₁ : ℝ) ≤ 1 / L := one_div_le_one_div_of_le hL_pos hP1_ge_L
              _ = L ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
              _ ≤ L ^ (-(3 / 40000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have hd : (1 + Real.log (H : ℝ)) / (Q₀ : ℝ) ≤ 4 * L ^ (-(3 / 40000 : ℝ)) := by
            calc _ ≤ (2 * L ^ (1 / 40000 : ℝ)) / (L ^ (1 / 10000 : ℝ) / 2) := div_le_div₀ (by positivity) hlogH_le (by positivity) hQ0_half
              _ = 4 * (L ^ (1 / 40000 : ℝ) / L ^ (1 / 10000 : ℝ)) := by ring
              _ = 4 * L ^ (-(3 / 40000 : ℝ)) := by rw [← Real.rpow_sub hL_pos]; norm_num
          linarith [ha, hb, hc, hd, show 0 ≤ L ^ (-(3 / 40000 : ℝ)) by positivity]
        have hsqrt_rad : Real.sqrt (1 / (Q₀ : ℝ) + (P₂ : ℝ) * (1 + Real.log (H : ℝ)) / (H : ℝ) +
            1 / (P₁ : ℝ) + (1 + Real.log (H : ℝ)) / (Q₀ : ℝ)) ≤ 3 * L ^ (-(3 / 80000 : ℝ)) := by
          calc _ ≤ Real.sqrt (9 * L ^ (-(3 / 40000 : ℝ))) := Real.sqrt_le_sqrt hrad
            _ = 3 * L ^ (-(3 / 80000 : ℝ)) := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by norm_num, Real.sqrt_eq_rpow,
                  ← Real.rpow_mul hL_pos.le]; norm_num
        calc _ ≤ 32 * (3 * L ^ (1 / 50000 : ℝ)) * (L ^ (-(3 / 80000 : ℝ)) + 3 * L ^ (-(3 / 80000 : ℝ))) := by gcongr
          _ = 384 * (L ^ (1 / 50000 : ℝ) * L ^ (-(3 / 80000 : ℝ))) := by ring
          _ = 384 * L ^ (-(7 / 400000 : ℝ)) := by rw [← Real.rpow_add hL_pos]; norm_num
          _ ≤ 500 * L ^ (-(1 / 500000 : ℝ)) := by
              have h1 : L ^ (-(7 / 400000 : ℝ)) ≤ L ^ (-(1 / 500000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              have h384 : (384 : ℝ) ≤ 500 := by norm_num
              gcongr
      have hexp25 : (1 : ℝ) ≤ Real.exp 25 := Real.one_le_exp (by norm_num)
      have hLneg : 0 ≤ L ^ (-(1 / 500000 : ℝ)) := by positivity
      calc _ ≤ (48 * Real.exp 25) * (2 * L ^ (-(1 / 500000 : ℝ))) + 10 * L ^ (-(1 / 500000 : ℝ)) + 500 * L ^ (-(1 / 500000 : ℝ)) := by
            have := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 48 * Real.exp 25 by positivity); linarith
        _ ≤ (4900 * Real.exp 25) * L ^ (-(1 / 500000 : ℝ)) := by nlinarith only [hexp25, hLneg]
  have hexp25 : (1 : ℝ) ≤ Real.exp 25 := Real.one_le_exp (by norm_num)
  have hLneg : 0 ≤ L ^ (-(1 / 500000 : ℝ)) := by positivity
  nlinarith only [hsubdiv, hblock_bd, hH_div_M, hM_div_N, hexp25, hLneg]

/-- Convenience variant 1 (`tt25_short_exp_sum_mu_bvExp`): shifted `h ∈ Finset.Icc 1 M` with `bvExp ((h : ℝ) * α)`. -/
theorem tt25_short_exp_sum_mu_bvExp :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 100 →
        ∀ X : ℝ, X₀ ≤ X →
          ∀ N' : ℝ, X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
            ∀ M : ℕ, Real.exp ((Real.log X) ^ ((1 - ε₁) / 10)) ≤ (M : ℝ) →
              (M : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) →
              ∀ α : ℝ,
                (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                  ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 M,
                    (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
                  C * (Real.log X) ^ (-c) := by
  obtain ⟨c, C, X₀, hc, hC, hX₀, hmain⟩ := tt25_short_exp_sum_mu
  refine ⟨c, C, X₀, hc, hC, hX₀, fun ε₁ h1 h2 X hX N' hN1 hN2 M hM1 hM2 α => ?_⟩
  have hrew : ∀ n : ℕ,
      ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ =
      ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M),
        (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ := fun n => by
    have hfac : ∑ m ∈ Finset.Icc (n + 1) (n + M),
          (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ)) =
        bvExp ((n : ℝ) * α) * ∑ h ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - n)
        (fun m hm => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, by have := (Finset.mem_Icc.mp hm).2; omega⟩)
        (fun m₁ h1 m₂ h2 heq => by have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega)
        (fun h hh => ⟨n + h, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩, by omega⟩)
        (fun m hm => by
          have hm1 : n + 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have heq : n + (m - n) = m := by omega
          rw [heq, cexp_eq_bvExp, ← mul_left_comm, ← bvExp_add]
          congr 2; have hm_cast : ((n : ℝ) + ((m - n : ℕ) : ℝ)) = (m : ℝ) := by exact_mod_cast heq
          rw [← hm_cast]; ring)
    rw [hfac, ← mul_assoc, mul_comm (((1 / (M : ℝ) : ℝ) : ℂ)) (bvExp _), mul_assoc,
      norm_mul (bvExp _), norm_bvExp, one_mul]
  simpa only [hrew] using hmain ε₁ h1 h2 X hX N' hN1 hN2 M hM1 hM2 α

/-- Convenience variant 2 (`tt25_short_exp_sum_mu_Icc`): inclusive inner sum `m ∈ Finset.Icc n (n + M)`. -/
theorem tt25_short_exp_sum_mu_Icc :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 100 →
        ∀ X : ℝ, X₀ ≤ X →
          ∀ N' : ℝ, X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
            ∀ M : ℕ, Real.exp ((Real.log X) ^ ((1 - ε₁) / 10)) ≤ (M : ℝ) →
              (M : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) →
              ∀ α : ℝ,
                (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                  ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc n (n + M),
                    (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ ≤
                  C * (Real.log X) ^ (-c) := by
  obtain ⟨c, C, X₀, hc, hC, hX₀, hmain⟩ := tt25_short_exp_sum_mu
  have hev : ∀ᶠ L : ℝ in atTop, 2 * L ^ c ≤ Real.exp (L ^ (99 / 1000 : ℝ)) := by
    have h := eventually_rpow_mul_exp_neg_rpow_le_one (A := c + 1) (a := 99 / 1000) (c := 1) (by norm_num) (by norm_num)
    filter_upwards [h, eventually_ge_atTop (4 : ℝ)] with L hdec hL
    have h1 : 2 * L ^ c ≤ L ^ (c + 1) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : L ^ (c + 1) ≤ Real.exp (L ^ (99 / 1000 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hdec (Real.exp_pos (L ^ (99 / 1000 : ℝ))).le
      rw [mul_assoc, ← Real.exp_add, show -(1 : ℝ) * L ^ (99 / 1000 : ℝ) + L ^ (99 / 1000 : ℝ) = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at hm; exact hm
    exact h1.trans h2
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hev
  refine ⟨c, C + 1, max X₀ (Real.exp (max L₁ 4)), hc, by linarith, hX₀.trans (le_max_left _ _), ?_⟩
  intro ε₁ hε₁ hε₂ X hX N' hN1 hN2 M hM1 hM2 α
  have hX0_le : X₀ ≤ X := (le_max_left _ _).trans hX
  have hL_ge : max L₁ 4 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX)
  have hL_pos : 0 < Real.log X := by linarith [le_max_right L₁ (4 : ℝ)]
  have hN'_pos : 0 < N' := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hN1
  have hM_ge : 2 * (Real.log X) ^ c ≤ (M : ℝ) :=
    (hL₁ (Real.log X) ((le_max_left _ _).trans hL_ge)).trans
      ((Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith [le_max_right L₁ (4 : ℝ)]) (by linarith))).trans hM1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hpt : ∀ n : ℕ,
      ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc n (n + M),
          (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ ≤
        ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M),
          (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ + 1 / (M : ℝ) := fun n => by
    have hins : Finset.Icc n (n + M) = insert n (Finset.Icc (n + 1) (n + M)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), mul_add]
    refine (norm_add_le _ _).trans ?_
    have h0 : ‖((1 / (M : ℝ) : ℝ) : ℂ) * ((ArithmeticFunction.moebius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (n : ℂ)))‖ ≤ 1 / (M : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, cexp_eq_bvExp, norm_bvExp, mul_one]
      exact (mul_le_mul_of_nonneg_left (norm_moebius_le_one_main n) (by positivity)).trans_eq (mul_one _)
    linarith
  have hcard : (((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).card : ℕ) : ℝ) ≤ 2 * N' := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith [Nat.floor_le (show 0 ≤ 2 * N' by linarith), Nat.lt_floor_add_one N']
  have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊) => hpt n
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hbase := hmain ε₁ hε₁ hε₂ X hX0_le N' hN1 hN2 M hM1 hM2 α
  have h2M : (1 / N') * (((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).card : ℝ) * (1 / (M : ℝ))) ≤ (Real.log X) ^ (-c) := by
    calc _ ≤ (1 / N') * ((2 * N') * (1 / (M : ℝ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)
      _ = 2 / (M : ℝ) := by field_simp [hN'_pos.ne']
      _ ≤ 2 / (2 * (Real.log X) ^ c) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hM_ge
      _ = (Real.log X) ^ (-c) := by rw [Real.rpow_neg hL_pos.le]; field_simp [(Real.rpow_pos_of_pos hL_pos c).ne']
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / N' by positivity)
  rw [mul_add] at hmul; linarith

/-- Convenience variant 3 (`tt25_short_exp_sum_mu_integral`): continuous integral `∫ x in Set.Icc N' (2 * N')`. -/
theorem tt25_short_exp_sum_mu_integral :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 100 →
        ∀ X : ℝ, X₀ ≤ X →
          ∀ N' : ℝ, X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
            ∀ M : ℕ, Real.exp ((Real.log X) ^ ((1 - ε₁) / 10)) ≤ (M : ℝ) →
              (M : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) →
              ∀ α : ℝ,
                (1 / N') * ∫ x in Set.Icc N' (2 * N'),
                  ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (M : ℝ)⌋₊,
                    (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ ≤
                  C * (Real.log X) ^ (-c) := by
  obtain ⟨c, C, X₀, hc, hC, hX₀, hmain⟩ := tt25_short_exp_sum_mu
  have hev : ∀ᶠ L : ℝ in atTop, L ^ c ≤ Real.exp ((4 / 10 : ℝ) * L) := by
    have h := eventually_rpow_mul_exp_neg_rpow_le_one (A := c) (a := 1) (c := 4 / 10) (by norm_num) (by norm_num)
    filter_upwards [h, eventually_ge_atTop (4 : ℝ)] with L hdec hL
    have hm := mul_le_mul_of_nonneg_right hdec (Real.exp_pos ((4 / 10 : ℝ) * L)).le
    rw [Real.rpow_one, mul_assoc, ← Real.exp_add, show -(4 / 10 : ℝ) * L + (4 / 10 : ℝ) * L = 0 by ring,
      Real.exp_zero, mul_one, one_mul] at hm; exact hm
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hev
  refine ⟨c, C + 1, max X₀ (Real.exp (max L₁ 4)), hc, by linarith, hX₀.trans (le_max_left _ _), ?_⟩
  intro ε₁ hε₁ hε₂ X hX N' hN1 hN2 M hM1 hM2 α
  have hX0_le : X₀ ≤ X := (le_max_left _ _).trans hX
  have hL_ge : max L₁ 4 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX)
  have hL_pos : 0 < Real.log X := by linarith [le_max_right L₁ (4 : ℝ)]
  have hX_pos : 0 < X := by linarith
  have hN'_ge_exp : Real.exp ((4 / 10 : ℝ) * Real.log X) ≤ N' := by
    rw [Real.rpow_def_of_pos hX_pos] at hN1; simpa [mul_comm] using hN1
  have hN'_ge_L : (Real.log X) ^ c ≤ N' := (hL₁ (Real.log X) ((le_max_left _ _).trans hL_ge)).trans hN'_ge_exp
  have hN'_pos : 0 < N' := lt_of_lt_of_le (by positivity) hN'_ge_L
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hM1
  let F : ℝ → ℝ := fun x =>
    ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (M : ℝ)⌋₊,
      (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖
  let g : ℕ → ℝ := fun n =>
    ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M),
      (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖
  let S_cov : Finset ℕ := Finset.Icc ⌊N'⌋₊ ⌊2 * N'⌋₊
  have hF_eq : ∀ n : ℕ, ∀ x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1), F x = g n := fun n x hx => by
    have hfl1 : ⌊x⌋₊ = n := Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hx.1) |>.mpr hx
    have hfl2 : ⌊x + (M : ℝ)⌋₊ = n + M := by
      rw [Nat.floor_add_natCast (le_trans (Nat.cast_nonneg n) hx.1), hfl1]
    have hI : Finset.Ioc ⌊x⌋₊ ⌊x + (M : ℝ)⌋₊ = Finset.Icc (n + 1) (n + M) := by
      rw [hfl1, hfl2]; ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    dsimp only [F, g]; rw [hI]
  have hcov : Set.Icc N' (2 * N') ⊆ ⋃ n ∈ S_cov, Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    intro x hx
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.floor_mono hx.1, Nat.floor_mono hx.2⟩) ?_
    exact ⟨Nat.floor_le (by linarith [hx.1]), Nat.lt_floor_add_one x⟩
  have hdisj : (S_cov : Set ℕ).PairwiseDisjoint (fun n => Set.Ico (n : ℝ) ((n : ℝ) + 1)) := fun i _ j _ hne =>
    Set.disjoint_left.mpr fun x h1 h2 => by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
        linarith [h1.2, h2.1]
      · have : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
        linarith [h2.2, h1.1]
  have hint_unit : ∀ n ∈ S_cov, IntegrableOn F (Set.Ico (n : ℝ) ((n : ℝ) + 1)) := fun n _ =>
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun (fun x hx => (hF_eq n x hx).symm) measurableSet_Ico
  have hint_U : IntegrableOn F (⋃ n ∈ S_cov, Set.Ico (n : ℝ) ((n : ℝ) + 1)) :=
    (integrableOn_finset_iUnion.mpr hint_unit)
  have hint_le : ∫ x in Set.Icc N' (2 * N'), F x ≤ ∑ n ∈ S_cov, g n := by
    have hmono : ∫ x in Set.Icc N' (2 * N'), F x ≤ ∫ x in (⋃ n ∈ S_cov, Set.Ico (n : ℝ) ((n : ℝ) + 1)), F x :=
      setIntegral_mono_set hint_U (Filter.Eventually.of_forall fun x => norm_nonneg _) (Filter.Eventually.of_forall hcov)
    have hadd : ∫ x in (⋃ n ∈ S_cov, Set.Ico (n : ℝ) ((n : ℝ) + 1)), F x =
        ∑ n ∈ S_cov, ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), F x :=
      integral_biUnion_finset S_cov (fun _ _ => measurableSet_Ico) hdisj hint_unit
    have hval : ∀ n ∈ S_cov, ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), F x = g n := fun n _ => by
      rw [setIntegral_congr_fun measurableSet_Ico (hF_eq n), setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico_of_le (by linarith)]; ring
    rw [hadd, Finset.sum_congr rfl hval] at hmono; exact hmono
  have hScov_eq : S_cov = insert ⌊N'⌋₊ (Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊) := by
    ext n; simp only [S_cov, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    have : ⌊N'⌋₊ ≤ ⌊2 * N'⌋₊ := Nat.floor_mono (by linarith); omega
  have hg0 : g ⌊N'⌋₊ ≤ 1 := by
    dsimp only [g]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∑ m ∈ Finset.Icc (⌊N'⌋₊ + 1) (⌊N'⌋₊ + M),
        (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ ≤ (M : ℝ) := by
      calc ‖∑ m ∈ Finset.Icc (⌊N'⌋₊ + 1) (⌊N'⌋₊ + M),
              (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖
          ≤ ∑ m ∈ Finset.Icc (⌊N'⌋₊ + 1) (⌊N'⌋₊ + M),
              ‖(ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.Icc (⌊N'⌋₊ + 1) (⌊N'⌋₊ + M), (1 : ℝ) := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [norm_mul, cexp_eq_bvExp, norm_bvExp, mul_one]; exact norm_moebius_le_one_main m
        _ = (M : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, show ⌊N'⌋₊ + M + 1 - (⌊N'⌋₊ + 1) = M by omega, nsmul_eq_mul, mul_one]
    calc (1 / (M : ℝ)) * _ ≤ (1 / (M : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := one_div_mul_cancel hM_pos.ne'
  rw [hScov_eq, Finset.sum_insert (by simp)] at hint_le
  have hbase := hmain ε₁ hε₁ hε₂ X hX0_le N' hN1 hN2 M hM1 hM2 α
  have h1N : (1 / N') * 1 ≤ (Real.log X) ^ (-c) := by
    rw [mul_one, Real.rpow_neg hL_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hN'_ge_L
  have hmul := mul_le_mul_of_nonneg_left (hint_le.trans (add_le_add hg0 le_rfl)) (show 0 ≤ 1 / N' by positivity)
  rw [mul_add] at hmul; linarith

/-- Master conjunction bundle for `B22TT25ShortExpSum` (direct import by `TT25-D` `standalone-formalization`). -/
theorem b22_tt25_short_exp_sum_master_bundle :
    (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 100 →
        ∀ X : ℝ, X₀ ≤ X →
          ∀ N' : ℝ, X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
            ∀ M : ℕ, Real.exp ((Real.log X) ^ ((1 - ε₁) / 10)) ≤ (M : ℝ) →
              (M : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) →
              ∀ α : ℝ,
                (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                  ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M),
                    (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ ≤
                  C * (Real.log X) ^ (-c)) ∧
    (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 100 →
        ∀ X : ℝ, X₀ ≤ X →
          ∀ N' : ℝ, X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
            ∀ M : ℕ, Real.exp ((Real.log X) ^ ((1 - ε₁) / 10)) ≤ (M : ℝ) →
              (M : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) →
              ∀ α : ℝ,
                (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                  ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 M,
                    (ArithmeticFunction.moebius (n + h) : ℂ) * bvExp ((h : ℝ) * α)‖ ≤
                  C * (Real.log X) ^ (-c)) ∧
    (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 100 →
        ∀ X : ℝ, X₀ ≤ X →
          ∀ N' : ℝ, X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
            ∀ M : ℕ, Real.exp ((Real.log X) ^ ((1 - ε₁) / 10)) ≤ (M : ℝ) →
              (M : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) →
              ∀ α : ℝ,
                (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                  ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc n (n + M),
                    (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ ≤
                  C * (Real.log X) ^ (-c)) ∧
    (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 100 →
        ∀ X : ℝ, X₀ ≤ X →
          ∀ N' : ℝ, X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
            ∀ M : ℕ, Real.exp ((Real.log X) ^ ((1 - ε₁) / 10)) ≤ (M : ℝ) →
              (M : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) →
              ∀ α : ℝ,
                (1 / N') * ∫ x in Set.Icc N' (2 * N'),
                  ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (M : ℝ)⌋₊,
                    (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ ≤
                  C * (Real.log X) ^ (-c)) :=
  ⟨tt25_short_exp_sum_mu, tt25_short_exp_sum_mu_bvExp,
   tt25_short_exp_sum_mu_Icc, tt25_short_exp_sum_mu_integral⟩

/-- Concrete non-vacuity witness for `Main` (`B22TT25ShortExpSum`). -/
theorem b22_tt25_short_exp_sum_witness :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      let M := ⌊Real.exp ((Real.log X₀) ^ (1 / 10 : ℝ))⌋₊
      (1 / X₀) * ∑ n ∈ Finset.Ioc ⌊X₀⌋₊ ⌊2 * X₀⌋₊,
        ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M),
          (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ) * (m : ℂ))‖ ≤
        C * (Real.log X₀) ^ (-c) := by
  obtain ⟨c, C, X₀, hc, hC, hX₀, hmain⟩ := tt25_short_exp_sum_mu
  set X₁ := max X₀ (Real.exp (Real.exp 10000))
  refine ⟨c, C, X₁, hc, hC, hX₀.trans (le_max_left _ _), ?_⟩
  have hX1_ge : X₀ ≤ X₁ := le_max_left _ _
  have hL_ge : Real.exp 10000 ≤ Real.log X₁ := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_max_right X₀ _)
  have hL1 : 1 ≤ Real.log X₁ := by linarith [Real.add_one_le_exp (10000 : ℝ)]
  have hN1 : X₁ ^ (4 / 10 : ℝ) ≤ X₁ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one X₁).le
  set M := ⌊Real.exp ((Real.log X₁) ^ (1 / 10 : ℝ))⌋₊
  have hM_hi : (M : ℝ) ≤ Real.exp ((Real.log X₁) ^ (1 / 10 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
  have hM_lo : Real.exp ((Real.log X₁) ^ ((1 - (1 / 100 : ℝ)) / 10)) ≤ (M : ℝ) := by
    have hdiff : (1 : ℝ) ≤ (Real.log X₁) ^ (1 / 10 : ℝ) - (Real.log X₁) ^ (99 / 1000 : ℝ) := by
      have hge2 : (2 : ℝ) ≤ (Real.log X₁) ^ (1 / 1000 : ℝ) := by
        have h1 : (2 : ℝ) ^ (1000 : ℕ) ≤ Real.exp 10000 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hp := pow_le_pow_left₀ (by norm_num) h2e 1000
          rw [← Real.exp_nat_mul] at hp; exact hp.trans (Real.exp_le_exp.mpr (by norm_num))
        have h2 := Real.rpow_le_rpow (by positivity) (h1.trans hL_ge) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((1000 : ℕ) : ℝ) * (1 / 1000 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      have hmul := mul_le_mul_of_nonneg_left hge2 (show 0 ≤ (Real.log X₁) ^ (99 / 1000 : ℝ) by positivity)
      rw [← Real.rpow_add (by linarith)] at hmul
      have hge1 : (1 : ℝ) ≤ (Real.log X₁) ^ (99 / 1000 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      norm_num at hmul; linarith
    have h2e : 2 * Real.exp ((Real.log X₁) ^ (99 / 1000 : ℝ)) ≤ Real.exp ((Real.log X₁) ^ (1 / 10 : ℝ)) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc _ ≤ Real.exp 1 * Real.exp ((Real.log X₁) ^ (99 / 1000 : ℝ)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (1 + (Real.log X₁) ^ (99 / 1000 : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((Real.log X₁) ^ (1 / 10 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hfl := Nat.lt_floor_add_one (Real.exp ((Real.log X₁) ^ (1 / 10 : ℝ)))
    have hge1 : 1 ≤ Real.exp ((Real.log X₁) ^ (99 / 1000 : ℝ)) := Real.one_le_exp (by positivity)
    have h99 : (1 - (1 / 100 : ℝ)) / 10 = 99 / 1000 := by norm_num
    rw [h99]; dsimp only [M]; linarith
  exact hmain (1 / 100) (by norm_num) le_rfl X₁ hX1_ge X₁ hN1 le_rfl M hM_lo hM_hi 0

/-- Concrete `example` witness certifying non-vacuity of `b22_tt25_short_exp_sum_master_bundle`. -/
example :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      let M := ⌊Real.exp ((Real.log X₀) ^ (1 / 10 : ℝ))⌋₊
      (1 / X₀) * ∑ n ∈ Finset.Ioc ⌊X₀⌋₊ ⌊2 * X₀⌋₊,
        ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M),
          (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ) * (m : ℂ))‖ ≤
        C * (Real.log X₀) ^ (-c) :=
  b22_tt25_short_exp_sum_witness

end BallotBessel.ShortExpSum
