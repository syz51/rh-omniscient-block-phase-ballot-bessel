/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HardGapBarrier1.ShellLowerBound.T3D_MatomakiRadziwillPart3
import BallotBessel.ShortExpSum.MajorArcsChars
import BallotBessel.ShortExpSum.MajorArcsParseval

/-!
# Unconditional Quantitative Major-Arc Bound (`MajorArcs`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, **zero `RiemannHypothesis`**)
unconditional quantitative major-arc bound `tt25_major_arc_sifted_mu_quant` for the sifted
Möbius exponential sum, combining `MajorArcsChars` and `MajorArcsParseval`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Filter MeasureTheory
open HardGapBarrier1.ShellLowerBound OpenAI.PrimeGaps

namespace BallotBessel.ShortExpSum

private lemma norm_moebius_le_one_ma (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

set_option maxHeartbeats 800000 in
/-- **Headline Unconditional Quantitative Major-Arc Bound (`tt25_major_arc_sifted_mu_quant`):**
Completely unconditional (zero `RiemannHypothesis`!), for `X ≥ X₀`, `N' ∈ [X^{4/10}, X]`,
`H ∈ [exp((3/4) (log X)^{1/40000}), exp((log X)^{1/40000})]`, `1 ≤ q ≤ ⌊(log X)^{1/10000}⌋₊`,
`|α - a / q| ≤ ⌊(log X)^{1/10000}⌋₊ / (q * H)`:
`(1 / N') * ∑ n ∈ Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊, ‖(1 / H) * ∑ m ∈ Icc (n + 1) (n + H), 1_{goodPred (log X)}(m) μ(m) bvExp (m * α)‖ ≤ 100 * (log X)^{-1/20000}`. -/
theorem tt25_major_arc_sifted_mu_quant :
    ∃ X₀ : ℝ, 100 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        let L : ℝ := Real.log X
        let Q₀ : ℕ := ⌊L ^ (1 / 10000 : ℝ)⌋₊
        ∀ N' : ℝ, X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
          ∀ H : ℕ, Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ (H : ℝ) →
            (H : ℝ) ≤ Real.exp (L ^ (1 / 40000 : ℝ)) →
            ∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ Q₀ →
              ∀ α : ℝ, |α - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * (H : ℝ)) →
              (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
                  (if goodPred L m then (ArithmeticFunction.moebius m : ℂ) else 0) * bvExp ((m : ℝ) * α)‖ ≤
                100 * L ^ (-(1 / 20000 : ℝ)) := by
  obtain ⟨X_mr, hX_mr, hMR⟩ := tt25_mr_short_interval_sifted_uncond
  have hev : ∀ᶠ L : ℝ in atTop,
      10000 ≤ L ∧
      ⌊L ^ (1 / 10000 : ℝ)⌋₊ + 1 < chainP L 0 ∧
      (∀ j ∈ Finset.range 21, chainP L 0 ≤ chainP L j) ∧
      chainP L 0 ≤ starP L ∧
      (4 * (⌈L ^ (1 / 5000 : ℝ)⌉₊ : ℝ) * L ^ (1 / 10000 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ))) ∧
      (Real.exp (L ^ (1 / 40000 : ℝ)) ≤ Real.exp (L / 20)) ∧
      (16 * L ^ (1 / 10000 : ℝ) ≤ Real.exp (L / 20)) ∧
      (Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) ≥ 16 * L ^ (1 / 2000 : ℝ)) := by
    filter_upwards [chain_basic_eventually,
      eventually_rpow_mul_exp_neg_rpow_le_one (A := 1) (a := 1 / 40000) (c := 1 / 4) (by norm_num) (by norm_num),
      eventually_rpow_le_mul_rpow (a := 1 / 40000) (b := 1) (c := 1 / 20) (by norm_num) (by norm_num),
      eventually_ge_atTop (10000 : ℝ)] with L hB hdec hL40 hL10k
    obtain ⟨_, hP0_big, h21, h20, hst, _, _, _⟩ := hB
    have hL_pos : 0 < L := by linarith
    have hP_mono : ∀ j ∈ Finset.range 21, chainP L 0 ≤ chainP L j := fun j hj => by
      have hj21 : j < 21 := Finset.mem_range.mp hj
      induction j with
      | zero => exact le_rfl
      | succ k ih =>
        have hk20 : k ∈ Finset.range 20 := Finset.mem_range.mpr (by omega)
        have hstep : chainP L k ≤ chainP L (k + 1) := by have := (h21 k (Finset.mem_range.mpr (by omega))).2.1; have := h20 k hk20; omega
        exact (ih (Finset.mem_range.mpr (by omega)) (by omega)).trans hstep
    have hP_star : chainP L 0 ≤ starP L :=
      (hP_mono 20 (Finset.mem_range.mpr (by omega))).trans ((h21 20 (Finset.mem_range.mpr (by omega))).2.1.trans (by have := hst.2.2.1; omega))
    have hL_exp : L ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hdec (Real.exp_pos ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ))).le
      rw [Real.rpow_one, mul_assoc, ← Real.exp_add, show -(1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ) + (1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ) = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at hmul; exact hmul
    have hK_bd : (⌈L ^ (1 / 5000 : ℝ)⌉₊ : ℝ) ≤ 2 * L ^ (1 / 5000 : ℝ) := by
      have hge1 : 1 ≤ L ^ (1 / 5000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith [(Nat.ceil_lt_add_one (show 0 ≤ L ^ (1 / 5000 : ℝ) by positivity)).le]
    have h4K : 4 * (⌈L ^ (1 / 5000 : ℝ)⌉₊ : ℝ) * L ^ (1 / 10000 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
      have h1 : 8 * L ^ (3 / 10000 : ℝ) ≤ L := by
        have h8 : (8 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
          have := Real.rpow_le_rpow (by norm_num) hL10k (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h100 : (10000 : ℝ) ^ (1 / 2 : ℝ) = 100 := by
            rw [show (10000 : ℝ) = (100 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        have h3 : L ^ (3 / 10000 : ℝ) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        calc 8 * L ^ (3 / 10000 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := mul_le_mul h8 h3 (by positivity) (by positivity)
          _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
      have h2 : 4 * (⌈L ^ (1 / 5000 : ℝ)⌉₊ : ℝ) * L ^ (1 / 10000 : ℝ) ≤ 8 * L ^ (3 / 10000 : ℝ) := by
        calc _ ≤ 4 * (2 * L ^ (1 / 5000 : ℝ)) * L ^ (1 / 10000 : ℝ) := by gcongr
          _ = 8 * (L ^ (1 / 5000 : ℝ) * L ^ (1 / 10000 : ℝ)) := by ring
          _ = 8 * L ^ (3 / 10000 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
      exact (h2.trans h1).trans hL_exp
    have h16L : 16 * L ^ (1 / 10000 : ℝ) ≤ Real.exp (L / 20) := by
      have h1 : 16 * L ^ (1 / 10000 : ℝ) ≤ L / 20 := by
        have h16 : (320 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
          have := Real.rpow_le_rpow (by norm_num) hL10k (by norm_num : (0 : ℝ) ≤ 3 / 4)
          have h1000 : (10000 : ℝ) ^ (3 / 4 : ℝ) = 1000 := by
            rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
          linarith only [this, h1000]
        have h2 : L ^ (1 / 10000 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h3 : 320 * L ^ (1 / 10000 : ℝ) ≤ L := by
          calc 320 * L ^ (1 / 10000 : ℝ) ≤ L ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := mul_le_mul h16 h2 (by positivity) (by positivity)
            _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
        linarith
      linarith [Real.add_one_le_exp (L / 20)]
    have h16H : 16 * L ^ (1 / 2000 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
      have h1 : 16 * L ^ (1 / 2000 : ℝ) ≤ L := by
        have h16 : (16 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
          have := Real.rpow_le_rpow (by norm_num) hL10k (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h100 : (10000 : ℝ) ^ (1 / 2 : ℝ) = 100 := by
            rw [show (10000 : ℝ) = (100 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        have h2 : L ^ (1 / 2000 : ℝ) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        calc 16 * L ^ (1 / 2000 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := mul_le_mul h16 h2 (by positivity) (by positivity)
          _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
      exact (h1.trans hL_exp).trans (Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg hL_pos.le (1 / 40000 : ℝ)]))
    rw [Real.rpow_one] at hL40
    exact ⟨hL10k, hP0_big, hP_mono, hP_star, h4K, Real.exp_le_exp.mpr (by linarith only [hL40]), h16L, h16H⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L₀, hL₀⟩ := hev
  refine ⟨max X_mr (max 100 (Real.exp L₀)), (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro X hX L Q₀ N' hN'_lo hN'_hi H hH_lo hH_hi a q hq1 hq_le α happrox
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) (((le_max_left _ _).trans (le_max_right _ _)).trans hX)
  have hL_ge : L₀ ≤ L := by
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
  obtain ⟨hL10k, hP0_big, hP_mono, hP_star, h4K, hH_exp20, h16L, h16H⟩ := hL₀ L hL_ge
  have hL_pos : 0 < L := by linarith
  have hN'_pos : 0 < N' := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hN'_lo
  have hN'_ge_exp : Real.exp ((4 / 10 : ℝ) * L) ≤ N' := by
    have h1 : X ^ (4 / 10 : ℝ) = Real.exp ((4 / 10 : ℝ) * L) := by rw [Real.rpow_def_of_pos hX_pos]; dsimp only [L]; ring_nf
    linarith
  let : NeZero q := ⟨by omega⟩
  have hQ₀_le : (Q₀ : ℝ) ≤ L ^ (1 / 10000 : ℝ) := Nat.floor_le (by positivity)
  have hq_le_L : (q : ℝ) ≤ L ^ (1 / 10000 : ℝ) := (Nat.cast_le.mpr hq_le).trans hQ₀_le
  set K : ℕ := ⌈L ^ (1 / 5000 : ℝ)⌉₊
  have hK_ge1 : 1 ≤ K := by
    have hge1 : (1 : ℝ) ≤ L ^ (1 / 5000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    exact_mod_cast (hge1.trans (Nat.le_ceil _))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_ge1
  set L_blk : ℕ := H / K
  have hH_ge4K : 4 * (K : ℝ) * L ^ (1 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ (H : ℝ) := by
    have hsp : Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) =
        Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    exact (mul_le_mul_of_nonneg_right h4K (Real.exp_pos _).le).trans (hsp.le.trans hH_lo)
  have hge1_blk : (1 : ℝ) ≤ 2 * L ^ (1 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
    have ha : (1 : ℝ) ≤ L ^ (1 / 10000 : ℝ) := Real.one_le_rpow (by linarith only [hL10k]) (by norm_num)
    have hb : (1 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) := Real.one_le_exp (by positivity)
    nlinarith only [ha, hb]
  have hLblk_ge : 2 * L ^ (1 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ (L_blk : ℝ) := by
    have h1 : 4 * L ^ (1 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ (H : ℝ) / (K : ℝ) :=
      (le_div_iff₀ hK_pos).mpr (by linarith only [hH_ge4K])
    have h2 : (H : ℝ) / (K : ℝ) - 1 ≤ (L_blk : ℝ) := by
      have hdiv := Nat.div_add_mod H K
      have hmod : (H % K : ℕ) < K := Nat.mod_lt H hK_ge1
      have h1' : (H : ℝ) < (K : ℝ) * ((L_blk : ℝ) + 1) := by
        have : H < K * (L_blk + 1) := by dsimp only [L_blk]; nlinarith only [hdiv, hmod]
        exact_mod_cast this
      have h2' : (H : ℝ) / (K : ℝ) < (L_blk : ℝ) + 1 := (div_lt_iff₀' hK_pos).mpr h1'
      linarith only [h2']
    linarith only [h1, h2, hge1_blk]
  have hLblk_ge1 : 1 ≤ L_blk := by exact_mod_cast (hge1_blk.trans hLblk_ge)
  have hH_ge1 : 1 ≤ H := Nat.le_trans hLblk_ge1 (Nat.div_le_self H K)
  -- Step 1: Apply `sifted_major_arc_pointwise_split` to each `n ∈ Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊`
  have hG_d : ∀ d m' : ℕ, 1 ≤ d → d ≤ q → (goodPred L (d * m') ↔ goodPred L m') := fun d m' hd1 hdq =>
    goodPred_mul_of_lt hd1 (by omega) hP_mono hP_star
  have hpt : ∀ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
          (if goodPred L m then (ArithmeticFunction.moebius m : ℂ) else 0) * bvExp ((m : ℝ) * α)‖ ≤
        (2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) + ((K : ℝ) / (H : ℝ)) +
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
          ‖((1 / ((L_blk : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
            ∑ m' ∈ Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                ⌊(((n + k * L_blk : ℕ) : ℝ) + (L_blk : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
              if goodPred L m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ := fun n _ => by
    have hshift : ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
          (if goodPred L m then (ArithmeticFunction.moebius m : ℂ) else 0) * bvExp ((m : ℝ) * α)‖ =
        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
          (if goodPred L (n + h) then (ArithmeticFunction.moebius (n + h) : ℂ) else 0) * bvExp ((h : ℝ) * α)‖ := by
      have heq : ∑ m ∈ Finset.Icc (n + 1) (n + H), (if goodPred L m then (ArithmeticFunction.moebius m : ℂ) else 0) * bvExp ((m : ℝ) * α) =
          bvExp ((n : ℝ) * α) * ∑ h ∈ Finset.Icc 1 H, (if goodPred L (n + h) then (ArithmeticFunction.moebius (n + h) : ℂ) else 0) * bvExp ((h : ℝ) * α) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun m => m - n)
          (fun m hm => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, by have := (Finset.mem_Icc.mp hm).2; omega⟩)
          (fun m₁ h1 m₂ h2 heq => by dsimp only at heq; have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega)
          (fun h hh => ⟨n + h, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩, by dsimp only; omega⟩)
          (fun m hm => by
            have h1 : n + (m - n) = m := by have := (Finset.mem_Icc.mp hm).1; omega
            have h1' : (m : ℝ) = (n : ℝ) + ((m - n : ℕ) : ℝ) := by exact_mod_cast h1.symm
            have h2 : (m : ℝ) * α = (n : ℝ) * α + ((m - n : ℕ) : ℝ) * α := by rw [h1', add_mul]
            rw [h1, h2, bvExp_add]; ring)
      rw [heq, mul_left_comm, norm_mul, norm_bvExp, one_mul]
    rw [hshift]
    exact sifted_major_arc_pointwise_split (goodPred L) hG_d hH_ge1 hK_ge1 hLblk_ge1 happrox
  -- Step 2: Average over `n ∈ Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊`!
  have hIoc_card : (((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).card : ℕ) : ℝ) ≤ 2 * N' := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith [Nat.floor_le (show 0 ≤ 2 * N' by linarith), Nat.lt_floor_add_one N']
  -- For each `(k, r, χ)`, shift `n ↦ n + k * L_blk`, drop `≤ H` boundary terms, apply `discrete_short_avg_le_sqrt_l2` + `tt25_mr_short_interval_sifted_uncond`!
  have hper_krχ : ∀ k ∈ Finset.range K, ∀ r ∈ Finset.range q, ∀ χ : DirichletCharacter ℂ q,
      (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        ‖((1 / ((L_blk : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
          ∑ m' ∈ Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
              ⌊(((n + k * L_blk : ℕ) : ℝ) + (L_blk : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
            if goodPred L m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ ≤
        4 * L ^ (-(1 / 4000 : ℝ)) := fun k hk r _ χ => by
    set d := Nat.gcd r q
    have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_right r (NeZero.pos q)
    have hdq : d ≤ q := Nat.gcd_le_right r (NeZero.pos q)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hd_le_L : (d : ℝ) ≤ L ^ (1 / 10000 : ℝ) := (Nat.cast_le.mpr hdq).trans hq_le_L
    set L' : ℝ := (L_blk : ℝ) / (d : ℝ)
    have hL'_lo : Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ L' := by
      dsimp only [L']; rw [le_div_iff₀ hd_pos]
      have h1 : Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) * (d : ℝ) ≤ 2 * L ^ (1 / 10000 : ℝ) * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
        rw [mul_comm]; nlinarith [Real.exp_pos ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ))]
      exact h1.trans hLblk_ge
    have hL'_hi : L' ≤ Real.exp (L ^ (1 / 40000 : ℝ)) :=
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd1)).trans ((by exact_mod_cast Nat.div_le_self H K : (L_blk : ℝ) ≤ (H : ℝ)).trans hH_hi)
    have hL'_ge1 : 1 ≤ L' := (Real.one_le_exp (by positivity)).trans hL'_lo
    let aχ : ℕ → ℂ := fun m' => if goodPred L m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0
    have haχ_le1 : ∀ m', ‖aχ m'‖ ≤ 1 := fun m' => by
      dsimp only [aχ]; split_ifs
      · rw [norm_mul]; exact (mul_le_mul (norm_moebius_le_one_ma m') (norm_dirichletChar_le_one χ m') (norm_nonneg _) zero_le_one).trans (by norm_num)
      · simp
    -- Split `Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊` into `n + k * L_blk ≤ ⌊2 * N'⌋₊` (injects into `Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊`) and the `≤ H` boundary terms!
    have hshift_sum : ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
          ‖((1 / L' : ℝ) : ℂ) * ∑ m' ∈ Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (d : ℝ)⌋₊ ⌊(((n + k * L_blk : ℕ) : ℝ) + (L_blk : ℝ)) / (d : ℝ)⌋₊, aχ m'‖ ≤
        (∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
          ‖((1 / L' : ℝ) : ℂ) * ∑ m' ∈ Finset.Ioc ⌊(m : ℝ) / (d : ℝ)⌋₊ ⌊(m : ℝ) / (d : ℝ) + L'⌋₊, aχ m'‖) + 2 * (H : ℝ) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊) (fun n => n + k * L_blk ≤ ⌊2 * N'⌋₊)
        (fun n => ‖((1 / L' : ℝ) : ℂ) * ∑ m' ∈ Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (d : ℝ)⌋₊ ⌊(((n + k * L_blk : ℕ) : ℝ) + (L_blk : ℝ)) / (d : ℝ)⌋₊, aχ m'‖)).symm
      rw [hpart]
      refine add_le_add ?_ ?_
      · have hinj : Set.InjOn (fun n => n + k * L_blk) ((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).filter (fun n => n + k * L_blk ≤ ⌊2 * N'⌋₊)) :=
          fun _ _ _ _ h => Nat.add_right_cancel h
        have hsub : ((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).filter (fun n => n + k * L_blk ≤ ⌊2 * N'⌋₊)).image (fun n => n + k * L_blk) ⊆ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊ := fun m hm => by
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega, (Finset.mem_filter.mp hn).2⟩
        calc _ = ∑ m ∈ ((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).filter (fun n => n + k * L_blk ≤ ⌊2 * N'⌋₊)).image (fun n => n + k * L_blk),
                ‖((1 / L' : ℝ) : ℂ) * ∑ m' ∈ Finset.Ioc ⌊(m : ℝ) / (d : ℝ)⌋₊ ⌊(m : ℝ) / (d : ℝ) + L'⌋₊, aχ m'‖ := by
              rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun n _ => by rw [add_div]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
      · have hpt2 : ∀ n ∈ (Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).filter (fun n => ¬ n + k * L_blk ≤ ⌊2 * N'⌋₊),
            ‖((1 / L' : ℝ) : ℂ) * ∑ m' ∈ Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (d : ℝ)⌋₊ ⌊(((n + k * L_blk : ℕ) : ℝ) + (L_blk : ℝ)) / (d : ℝ)⌋₊, aχ m'‖ ≤ 2 := fun n _ => by
          rw [add_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have h1 : ‖∑ m' ∈ Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (d : ℝ)⌋₊ ⌊((n + k * L_blk : ℕ) : ℝ) / (d : ℝ) + L'⌋₊, aχ m'‖ ≤ L' + 1 := by
            have ha : ‖∑ m' ∈ Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (d : ℝ)⌋₊ ⌊((n + k * L_blk : ℕ) : ℝ) / (d : ℝ) + L'⌋₊, aχ m'‖ ≤
                ((Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (d : ℝ)⌋₊ ⌊((n + k * L_blk : ℕ) : ℝ) / (d : ℝ) + L'⌋₊).card : ℝ) :=
              (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m' _ => haχ_le1 m').trans_eq (by simp))
            rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))] at ha
            linarith [Nat.floor_le (show 0 ≤ ((n + k * L_blk : ℕ) : ℝ) / (d : ℝ) + L' by positivity), Nat.lt_floor_add_one (((n + k * L_blk : ℕ) : ℝ) / (d : ℝ))]
          calc (1 / L') * _ ≤ (1 / L') * (L' + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 1 + 1 / L' := by field_simp [(by linarith : L' ≠ 0)]
            _ ≤ 2 := by have : 1 / L' ≤ 1 := div_le_one_of_le₀ hL'_ge1 (by linarith); linarith
        have hcard : (((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).filter (fun n => ¬ n + k * L_blk ≤ ⌊2 * N'⌋₊)).card : ℝ) ≤ (H : ℝ) := by
          have hkL_le : k * L_blk ≤ H := (Nat.mul_le_mul_right L_blk (Finset.mem_range.mp hk).le).trans (Nat.mul_div_le H K)
          have hsub : (Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).filter (fun n => ¬ n + k * L_blk ≤ ⌊2 * N'⌋₊) ⊆ Finset.Ioc (⌊2 * N'⌋₊ - H) ⌊2 * N'⌋₊ := fun n hn => by
            have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
            have h2 := (Finset.mem_filter.mp hn).2
            exact Finset.mem_Ioc.mpr ⟨by omega, h1.2⟩
          have hc : ((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).filter (fun n => ¬ n + k * L_blk ≤ ⌊2 * N'⌋₊)).card ≤ H :=
            (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
          exact_mod_cast hc
        calc _ ≤ (((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).filter (fun n => ¬ n + k * L_blk ≤ ⌊2 * N'⌋₊)).card : ℝ) * 2 :=
              (Finset.sum_le_sum hpt2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ (H : ℝ) * 2 := mul_le_mul_of_nonneg_right hcard (by norm_num)
          _ = 2 * (H : ℝ) := by ring
    -- Apply `discrete_short_avg_le_sqrt_l2` and `tt25_mr_short_interval_sifted_uncond` at `X' = N' / d`!
    have h16d_le : 16 * (d : ℝ) ≤ N' := by
      have h1 : 16 * (d : ℝ) ≤ Real.exp (L / 20) := (mul_le_mul_of_nonneg_left hd_le_L (by norm_num)).trans h16L
      exact h1.trans ((Real.exp_le_exp.mpr (by linarith)).trans hN'_ge_exp)
    have hdisc := discrete_short_avg_le_sqrt_l2 aχ haχ_le1 hd1 h16d_le hL'_ge1
    have hX'_lo : X ^ (3 / 10 : ℝ) ≤ N' / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have hd_exp : (d : ℝ) ≤ X ^ (1 / 10 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        have h1 : (d : ℝ) ≤ Real.exp (L / 20) := by linarith [h16L, mul_le_mul_of_nonneg_left hd_le_L (by norm_num : (0 : ℝ) ≤ 16)]
        exact h1.trans (Real.exp_le_exp.mpr (by dsimp only [L]; linarith))
      calc X ^ (3 / 10 : ℝ) * (d : ℝ) ≤ X ^ (3 / 10 : ℝ) * X ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hd_exp (by positivity)
        _ = X ^ (4 / 10 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ N' := hN'_lo
    have hX'_hi : N' / (d : ℝ) ≤ X := (div_le_self hN'_pos.le (by exact_mod_cast hd1)).trans hN'_hi
    have hmr := hMR X ((le_max_left _ _).trans hX) (N' / (d : ℝ)) hX'_lo hX'_hi L' hL'_lo hL'_hi q hq_le_L χ
    have hsqrt_le : Real.sqrt ((1 / (N' / (d : ℝ))) * ∫ x in Set.Icc (N' / (d : ℝ)) (2 * (N' / (d : ℝ))),
        ‖((1 / L' : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L'⌋₊, aχ k‖ ^ 2) ≤ L ^ (-(1 / 4000 : ℝ)) := by
      calc _ ≤ Real.sqrt (L ^ (-(1 / 2000 : ℝ))) := Real.sqrt_le_sqrt hmr
        _ = L ^ (-(1 / 4000 : ℝ)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
    have h4L' : 4 / L' ≤ L ^ (-(1 / 4000 : ℝ)) := by
      have h1 : 4 * L ^ (1 / 4000 : ℝ) ≤ L' := by
        have h2 : L ^ (1 / 4000 : ℝ) ≤ L ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith [h16H.trans hL'_lo]
      rw [Real.rpow_neg hL_pos.le, ← one_div, div_le_div_iff₀ (by linarith) (by positivity), one_mul]
      linarith
    have h2HN : 2 * (H : ℝ) / N' + 4 / N' ≤ L ^ (-(1 / 4000 : ℝ)) := by
      have hH4 : 2 * (H : ℝ) + 4 ≤ 4 * Real.exp (L / 20) := by
        have hge2 : (2 : ℝ) ≤ Real.exp (L / 20) := by linarith [Real.add_one_le_exp (L / 20)]
        linarith [hH_hi.trans hH_exp20]
      have hN'big : 4 * Real.exp (L / 20) * L ^ (1 / 4000 : ℝ) ≤ N' := by
        have h1 : 4 * L ^ (1 / 4000 : ℝ) ≤ Real.exp (L / 20) := by
          have h2 : L ^ (1 / 4000 : ℝ) ≤ L ^ (1 / 10000 : ℝ) * L ^ (1 / 4000 : ℝ) :=
            le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by linarith) (by norm_num))
          have h3 : L ^ (1 / 4000 : ℝ) ≤ L / 80 := by
            have h4 : (80 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
              have := Real.rpow_le_rpow (by norm_num) hL10k (by norm_num : (0 : ℝ) ≤ 1 / 2)
              have h100 : (10000 : ℝ) ^ (1 / 2 : ℝ) = 100 := by
                rw [show (10000 : ℝ) = (100 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              linarith
            have h5 : L ^ (1 / 4000 : ℝ) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            have h6 : 80 * L ^ (1 / 4000 : ℝ) ≤ L := by
              calc 80 * L ^ (1 / 4000 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := mul_le_mul h4 h5 (by positivity) (by positivity)
                _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
            linarith
          linarith [Real.add_one_le_exp (L / 20)]
        calc 4 * Real.exp (L / 20) * L ^ (1 / 4000 : ℝ) = (4 * L ^ (1 / 4000 : ℝ)) * Real.exp (L / 20) := by ring
          _ ≤ Real.exp (L / 20) * Real.exp (L / 20) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp ((1 / 10 : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ N' := (Real.exp_le_exp.mpr (by linarith)).trans hN'_ge_exp
      rw [← add_div, Real.rpow_neg hL_pos.le, ← one_div, div_le_div_iff₀ hN'_pos (by positivity), one_mul]
      nlinarith [Real.rpow_pos_of_pos hL_pos (1 / 4000 : ℝ)]
    have hmul_sh := mul_le_mul_of_nonneg_left hshift_sum (show 0 ≤ 1 / N' by positivity)
    rw [mul_add] at hmul_sh
    have hrew_2H : (1 / N') * (2 * (H : ℝ)) = 2 * (H : ℝ) / N' := by ring
    have hcomb : (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        ‖((1 / L' : ℝ) : ℂ) * ∑ m' ∈ Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (d : ℝ)⌋₊ ⌊(((n + k * L_blk : ℕ) : ℝ) + (L_blk : ℝ)) / (d : ℝ)⌋₊, aχ m'‖ ≤
        4 * L ^ (-(1 / 4000 : ℝ)) := by
      have hdisc' : (1 / N') * ∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            ‖((1 / L' : ℝ) : ℂ) * ∑ m' ∈ Finset.Ioc ⌊(m : ℝ) / (d : ℝ)⌋₊ ⌊(m : ℝ) / (d : ℝ) + L'⌋₊, aχ m'‖ ≤
          2 * L ^ (-(1 / 4000 : ℝ)) + 4 / N' := by linarith only [hdisc, hsqrt_le, h4L']
      linarith only [hmul_sh, hdisc', h2HN, hrew_2H, Real.rpow_nonneg hL_pos.le (-(1 / 4000 : ℝ))]
    exact hcomb
  -- Step 3: Combine everything!
  have hsum_avg : (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
          (if goodPred L m then (ArithmeticFunction.moebius m : ℂ) else 0) * bvExp ((m : ℝ) * α)‖ ≤
      2 * ((2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) + ((K : ℝ) / (H : ℝ))) +
      (q : ℝ) ^ 2 * (4 * L ^ (-(1 / 4000 : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (show 0 ≤ 1 / N' by positivity)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add] at h1
    have hterm1 : (1 / N') * (((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).card : ℝ) * ((2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) + ((K : ℝ) / (H : ℝ)))) ≤
        2 * ((2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) + ((K : ℝ) / (H : ℝ))) := by
      have h2 : (1 / N') * ((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).card : ℝ) ≤ 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hN'_pos]; linarith
      calc _ = ((1 / N') * ((Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊).card : ℝ)) * ((2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) + ((K : ℝ) / (H : ℝ))) := by ring
        _ ≤ 2 * ((2 * Real.pi * (Q₀ : ℝ) / (K : ℝ)) + ((K : ℝ) / (H : ℝ))) := mul_le_mul_of_nonneg_right h2 (by positivity)
    have hterm2 : (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊, (1 / (K : ℝ)) *
          ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
            ‖((1 / ((L_blk : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
              ∑ m' ∈ Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                  ⌊(((n + k * L_blk : ℕ) : ℝ) + (L_blk : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                if goodPred L m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ ≤
        (q : ℝ) ^ 2 * (4 * L ^ (-(1 / 4000 : ℝ))) := by
      have hswap : (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊, (1 / (K : ℝ)) *
            ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
              ‖((1 / ((L_blk : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
                ∑ m' ∈ Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                    ⌊(((n + k * L_blk : ℕ) : ℝ) + (L_blk : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                  if goodPred L m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ =
          (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, ∑ χ : DirichletCharacter ℂ q,
            (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
              ‖((1 / ((L_blk : ℝ) / (Nat.gcd r q : ℝ)) : ℝ) : ℂ) *
                ∑ m' ∈ Finset.Ioc ⌊((n + k * L_blk : ℕ) : ℝ) / (Nat.gcd r q : ℝ)⌋₊
                    ⌊(((n + k * L_blk : ℕ) : ℝ) + (L_blk : ℝ)) / (Nat.gcd r q : ℝ)⌋₊,
                  if goodPred L m' then (ArithmeticFunction.moebius m' : ℂ) * χ m' else 0‖ := by
        rw [← Finset.mul_sum, mul_left_comm]
        congr 1; rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
      rw [hswap]
      have hcard_χ : ((Fintype.card (DirichletCharacter ℂ q) : ℕ) : ℝ) ≤ (q : ℝ) := by
        have h1 : Fintype.card (DirichletCharacter ℂ q) ≤ q := by
          have heq_c : ((Fintype.card (DirichletCharacter ℂ q) : ℕ) : ℂ) = (q.totient : ℂ) := by
            have hsum := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (a := (1 : ZMod q)) (b := (1 : ZMod q)) isUnit_one
            have h1 : ∀ χ : DirichletCharacter ℂ q, χ (1 : ZMod q)⁻¹ * χ 1 = 1 := fun χ => by
              rw [← map_mul, mul_comm, ZMod.mul_inv_of_unit 1 isUnit_one, map_one]
            simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte] at hsum
            exact hsum
          have heq : Fintype.card (DirichletCharacter ℂ q) = q.totient := Nat.cast_injective heq_c
          exact heq.le.trans (Nat.totient_le q)
        exact_mod_cast h1
      calc _ ≤ (1 / (K : ℝ)) * ∑ _k ∈ Finset.range K, ∑ _r ∈ Finset.range q, ∑ _χ : DirichletCharacter ℂ q, (4 * L ^ (-(1 / 4000 : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun χ _ => hper_krχ k hk r hr χ) (by positivity)
        _ = (q : ℝ) * ((Fintype.card (DirichletCharacter ℂ q) : ℕ) : ℝ) * (4 * L ^ (-(1 / 4000 : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]; field_simp [hK_pos.ne']
        _ ≤ (q : ℝ) * (q : ℝ) * (4 * L ^ (-(1 / 4000 : ℝ))) := by gcongr
        _ = (q : ℝ) ^ 2 * (4 * L ^ (-(1 / 4000 : ℝ))) := by ring
    linarith
  -- Final arithmetic: every term is `≤ C * L^{-1/20000}`!
  have hterm_Q0K : 2 * Real.pi * (Q₀ : ℝ) / (K : ℝ) ≤ 8 * L ^ (-(1 / 20000 : ℝ)) := by
    have hK_ge : L ^ (1 / 5000 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
    calc 2 * Real.pi * (Q₀ : ℝ) / (K : ℝ) ≤ 2 * 4 * L ^ (1 / 10000 : ℝ) / L ^ (1 / 5000 : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul (by linarith [Real.pi_lt_four]) hQ₀_le (Nat.cast_nonneg _) (by norm_num)) (by positivity) hK_ge
      _ = 8 * L ^ (-(1 / 10000 : ℝ)) := by rw [mul_div_assoc, ← Real.rpow_sub hL_pos]; norm_num
      _ ≤ 8 * L ^ (-(1 / 20000 : ℝ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
  have hterm_KH : (K : ℝ) / (H : ℝ) ≤ L ^ (-(1 / 20000 : ℝ)) := by
    have h1 : (K : ℝ) * L ^ (1 / 20000 : ℝ) ≤ (H : ℝ) := by
      have h2 : L ^ (1 / 20000 : ℝ) ≤ L ^ (1 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h3 : (1 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) := Real.one_le_exp (by positivity)
      calc (K : ℝ) * L ^ (1 / 20000 : ℝ)
          ≤ (4 * (K : ℝ) * L ^ (1 / 10000 : ℝ)) * 1 := by
            have h4 : (K : ℝ) * L ^ (1 / 20000 : ℝ) ≤ (K : ℝ) * L ^ (1 / 10000 : ℝ) := mul_le_mul_of_nonneg_left h2 hK_pos.le
            have hnn : 0 ≤ (K : ℝ) * L ^ (1 / 10000 : ℝ) := by positivity
            linarith only [h4, hnn]
        _ ≤ (4 * (K : ℝ) * L ^ (1 / 10000 : ℝ)) * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 40000 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (H : ℝ) := hH_ge4K
    rw [Real.rpow_neg hL_pos.le, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; linarith only [h1]
  have hterm_q2 : (q : ℝ) ^ 2 * (4 * L ^ (-(1 / 4000 : ℝ))) ≤ 4 * L ^ (-(1 / 20000 : ℝ)) := by
    have hq2 : (q : ℝ) ^ 2 ≤ L ^ (2 / 10000 : ℝ) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le_L 2
      rwa [← Real.rpow_natCast (L ^ _) 2, ← Real.rpow_mul hL_pos.le, show (1 / 10000 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 10000 by norm_num] at h
    calc (q : ℝ) ^ 2 * (4 * L ^ (-(1 / 4000 : ℝ))) ≤ L ^ (2 / 10000 : ℝ) * (4 * L ^ (-(1 / 4000 : ℝ))) := mul_le_mul_of_nonneg_right hq2 (by positivity)
      _ = 4 * (L ^ (2 / 10000 : ℝ) * L ^ (-(1 / 4000 : ℝ))) := by ring
      _ = 4 * L ^ (-(1 / 20000 : ℝ)) := by rw [← Real.rpow_add hL_pos]; congr 1; norm_num
  linarith only [hsum_avg, hterm_Q0K, hterm_KH, hterm_q2, Real.rpow_nonneg hL_pos.le (-(1 / 20000 : ℝ))]

/-- Concrete non-vacuity witness for `MajorArcs`. -/
example :
    ∃ X₀ : ℝ, 100 ≤ X₀ ∧
      let L := Real.log X₀
      let H := ⌊Real.exp (L ^ (1 / 40000 : ℝ))⌋₊
      (1 / X₀) * ∑ n ∈ Finset.Ioc ⌊X₀⌋₊ ⌊2 * X₀⌋₊,
        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
          (if goodPred L m then (ArithmeticFunction.moebius m : ℂ) else 0) * bvExp ((m : ℝ) * 0)‖ ≤
        100 * L ^ (-(1 / 20000 : ℝ)) := by
  obtain ⟨X₀, hX₀, hmain⟩ := tt25_major_arc_sifted_mu_quant
  refine ⟨max X₀ (Real.exp (Real.exp 100000)), hX₀.trans (le_max_left _ _), ?_⟩
  set X₁ := max X₀ (Real.exp (Real.exp 100000))
  set L := Real.log X₁
  set H := ⌊Real.exp (L ^ (1 / 40000 : ℝ))⌋₊
  have hX1_ge : X₀ ≤ X₁ := le_max_left _ _
  have hL_ge : Real.exp 100000 ≤ L := by simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_max_right X₀ _)
  have hL1 : 1 ≤ L := by linarith [Real.add_one_le_exp (100000 : ℝ)]
  have hX1_410 : X₁ ^ (4 / 10 : ℝ) ≤ X₁ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one X₁).le
  have hH_hi : (H : ℝ) ≤ Real.exp (L ^ (1 / 40000 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
  have hH_lo : Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ (H : ℝ) := by
    have hge4 : (4 : ℝ) ≤ L ^ (1 / 40000 : ℝ) := by
      have h1 : (4 : ℝ) ^ (40000 : ℕ) ≤ Real.exp 100000 := by
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          linarith [mul_le_mul h2 h2 (by norm_num) (Real.exp_pos 1).le]
        have hp := pow_le_pow_left₀ (by norm_num) h4e 40000
        rw [← Real.exp_nat_mul] at hp
        exact hp.trans (Real.exp_le_exp.mpr (by norm_num))
      have h2 := Real.rpow_le_rpow (by positivity) (h1.trans hL_ge) (by norm_num : (0 : ℝ) ≤ 1 / 40000)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((40000 : ℕ) : ℝ) * (1 / 40000 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have h2e : 2 * Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ Real.exp (L ^ (1 / 40000 : ℝ)) := by
      have h2 : (2 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := by linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ))]
      calc 2 * Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ))
          ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) * Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (L ^ (1 / 40000 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hfl := Nat.lt_floor_add_one (Real.exp (L ^ (1 / 40000 : ℝ)))
    have hge1 : 1 ≤ Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := Real.one_le_exp (by positivity)
    dsimp only [H]; linarith
  have hQ0_ge1 : 1 ≤ ⌊L ^ (1 / 10000 : ℝ)⌋₊ := Nat.le_floor (by simpa using Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 1 / 10000))
  exact hmain X₁ hX1_ge X₁ hX1_410 le_rfl H hH_lo hH_hi 0 1 le_rfl hQ0_ge1 0 (by simp; positivity)

end BallotBessel.ShortExpSum
