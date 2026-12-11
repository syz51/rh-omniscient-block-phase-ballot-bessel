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
import BallotBessel.NonPretentious.ExpSumHelpers
import BallotBessel.ShortExpSum.SelbergRoughSieve
import BallotBessel.ShortExpSum.QuantProp1Chain
import BallotBessel.ShortExpSum.MajorArcsChars

/-!
# Block-Subdivision and Rough-Sieve Stripping Helpers (`MainHelpers`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`) assembly helpers for `Main`:
1. `short_exp_sum_block_subdivide`: subdividing length-`M` sums into `M / H` blocks of length `H`.
2. `sifted_rough_diff_bound`: Selberg rough-sieve stripping of `1 - 1_{goodPred L}` across all 22 intervals.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Filter
open BallotBessel.NonPretentious HardGapBarrier1.ShellLowerBound
open OpenAI.PrimeGaps

namespace BallotBessel.ShortExpSum

lemma norm_moebius_le_one_main (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

lemma cexp_eq_bvExp (α : ℝ) (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ)) = bvExp ((m : ℝ) * α) := by
  unfold bvExp; push_cast; congr 1; ring

lemma cexp_eq_eReal (α : ℝ) (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ)) = eReal (α * (m : ℝ)) := by
  unfold eReal; push_cast; congr 1; ring

/-- Block-subdivision reduction: for any `1`-bounded `f : ℕ → ℂ`, `1 ≤ H ≤ M`, `(M : ℝ) ≤ N'`,
`32 ≤ N'`, subdividing `(n, n + M]` into `K = M / H` sub-blocks of length `H` yields an average
over `n ∈ Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊` controlled by the length-`H` average plus `2 H / M + M / N'`. -/
lemma short_exp_sum_block_subdivide {f : ℕ → ℂ} (hf : ∀ m, ‖f m‖ ≤ 1)
    {N' : ℝ} {H M : ℕ} (hN' : 32 ≤ N') (hH : 1 ≤ H) (hHM : H ≤ M) (_hMN' : (M : ℝ) ≤ N') :
    (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M), f m‖ ≤
      (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H), f m‖ +
      2 * (H : ℝ) / (M : ℝ) + (M : ℝ) / N' := by
  have hN'_pos : 0 < N' := by linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set K : ℕ := M / H
  have hK1 : 1 ≤ K := Nat.div_pos hHM hH
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hKH_le : K * H ≤ M := Nat.div_mul_le_self M H
  have hrem_lt : M - K * H < H := by
    have h1 := Nat.div_add_mod M H; have h2 := Nat.mod_lt M hH; rw [Nat.mul_comm] at h1; dsimp only [K]; omega
  set I_N := Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊
  have hcard_I : (I_N.card : ℝ) ≤ 2 * N' := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith [Nat.floor_le (show 0 ≤ 2 * N' by linarith), Nat.lt_floor_add_one N']
  -- Pointwise block split for each `n`
  have hpt : ∀ n : ℕ,
      ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M), f m‖ ≤
        (H : ℝ) / (M : ℝ) + (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖ := fun n => by
    have hsplit : ∑ m ∈ Finset.Icc (n + 1) (n + M), f m =
        (∑ m ∈ Finset.Icc (n + 1) (n + K * H), f m) + ∑ m ∈ Finset.Ioc (n + K * H) (n + M), f m := by
      have hun : Finset.Icc (n + 1) (n + K * H) ∪ Finset.Ioc (n + K * H) (n + M) = Finset.Icc (n + 1) (n + M) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc (n + 1) (n + K * H)) (Finset.Ioc (n + K * H) (n + M)) :=
        Finset.disjoint_left.mpr fun m h1 h2 => by have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [← hun, Finset.sum_union hdisj]
    have hblk : ∑ m ∈ Finset.Icc (n + 1) (n + K * H), f m =
        ∑ k ∈ Finset.range K, ∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨(m - n - 1) / H, (Nat.div_lt_iff_lt_mul hH).mpr (by omega), ?_, ?_⟩
          · have := Nat.div_mul_le_self (m - n - 1) H; omega
          · have hd := Nat.div_add_mod (m - n - 1) H; have hm := Nat.mod_lt (m - n - 1) hH; rw [Nat.mul_comm] at hd; omega
        · rintro ⟨k, hk, h1, h2⟩
          have hkh : (k + 1) * H ≤ K * H := Nat.mul_le_mul_right H hk
          have hadd : k * H + H = (k + 1) * H := by ring
          omega
      · intro i _ j _ hne; exact Finset.disjoint_left.mpr fun m h1 h2 => by
          have m1 := Finset.mem_Icc.mp h1; have m2 := Finset.mem_Icc.mp h2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (i + 1) * H ≤ j * H := Nat.mul_le_mul_right H hlt; nlinarith
          · have : (j + 1) * H ≤ i * H := Nat.mul_le_mul_right H hgt; nlinarith
    have hrem : (1 / (M : ℝ)) * ‖∑ m ∈ Finset.Ioc (n + K * H) (n + M), f m‖ ≤ (H : ℝ) / (M : ℝ) := by
      have h1 : ‖∑ m ∈ Finset.Ioc (n + K * H) (n + M), f m‖ ≤ (H : ℝ) := by
        calc _ ≤ ∑ m ∈ Finset.Ioc (n + K * H) (n + M), ‖f m‖ := norm_sum_le _ _
          _ ≤ ((Finset.Ioc (n + K * H) (n + M)).card : ℝ) :=
              (Finset.sum_le_sum fun m _ => hf m).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
          _ ≤ (H : ℝ) := by rw [Nat.card_Ioc, show n + M - (n + K * H) = M - K * H by omega]; exact_mod_cast hrem_lt.le
      calc (1 / (M : ℝ)) * _ ≤ (1 / (M : ℝ)) * (H : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (H : ℝ) / (M : ℝ) := by ring
    have hmain : (1 / (M : ℝ)) * ‖∑ m ∈ Finset.Icc (n + 1) (n + K * H), f m‖ ≤
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖ := by
      rw [hblk]
      have h1M : 1 / (M : ℝ) ≤ (1 / (K : ℝ)) * (1 / (H : ℝ)) := by
        calc 1 / (M : ℝ) ≤ 1 / ((K : ℝ) * (H : ℝ)) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hKH_le)
          _ = (1 / (K : ℝ)) * (1 / (H : ℝ)) := by ring
      calc (1 / (M : ℝ)) * ‖∑ k ∈ Finset.range K, ∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖
          ≤ ((1 / (K : ℝ)) * (1 / (H : ℝ))) * ∑ k ∈ Finset.range K, ‖∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖ :=
            mul_le_mul h1M (norm_sum_le _ _) (norm_nonneg _) (by positivity)
        _ = (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (1 / (H : ℝ)) * ‖∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖ := by
            rw [mul_assoc, Finset.mul_sum]
        _ = _ := by
            refine congrArg ((1 / (K : ℝ)) * ·) (Finset.sum_congr rfl fun k _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hsplit, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri := mul_le_mul_of_nonneg_left (norm_add_le (∑ m ∈ Finset.Icc (n + 1) (n + K * H), f m)
      (∑ m ∈ Finset.Ioc (n + K * H) (n + M), f m)) (show 0 ≤ 1 / (M : ℝ) by positivity)
    linarith
  -- Bound each shifted `k`-sum over `n ∈ I_N`
  have hshift_k : ∀ k ∈ Finset.range K,
      ∑ n ∈ I_N, ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖ ≤
        (∑ n' ∈ I_N, ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n' + 1) (n' + H), f m‖) + (M : ℝ) := fun k hk => by
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hkH_le : k * H ≤ M := (Nat.mul_le_mul_right H hk_lt.le).trans hKH_le
    rw [← Finset.sum_filter_add_sum_filter_not I_N (fun n => n + k * H ≤ ⌊2 * N'⌋₊)]
    have h_in : ∑ n ∈ I_N.filter (fun n => n + k * H ≤ ⌊2 * N'⌋₊),
          ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖ ≤
        ∑ n' ∈ I_N, ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n' + 1) (n' + H), f m‖ := by
      have hinj : Set.InjOn (fun n : ℕ => n + k * H) (I_N.filter (fun n => n + k * H ≤ ⌊2 * N'⌋₊)) := fun _ _ _ _ h => Nat.add_right_cancel h
      have hsub : (I_N.filter (fun n => n + k * H ≤ ⌊2 * N'⌋₊)).image (fun n => n + k * H) ⊆ I_N := by
        intro n' hn'; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hn'
        have hnF := Finset.mem_filter.mp hn; have hnI := Finset.mem_Ioc.mp hnF.1
        exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hnI.1 (Nat.le_add_right n (k * H)), hnF.2⟩
      rw [← Finset.sum_image (f := fun n' => ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n' + 1) (n' + H), f m‖) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    have h_out : ∑ n ∈ I_N.filter (fun n => ¬ n + k * H ≤ ⌊2 * N'⌋₊),
          ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖ ≤ (M : ℝ) := by
      have hle1 : ∀ n, ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖ ≤ 1 := fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h1 : ‖∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖ ≤ (H : ℝ) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => hf m).trans_eq
            (by rw [Finset.sum_const, Nat.card_Icc, show n + k * H + H + 1 - (n + k * H + 1) = H by omega, nsmul_eq_mul, mul_one]))
        calc (1 / (H : ℝ)) * _ ≤ (1 / (H : ℝ)) * (H : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 := one_div_mul_cancel hH_pos.ne'
      have hsub : I_N.filter (fun n => ¬ n + k * H ≤ ⌊2 * N'⌋₊) ⊆ Finset.Ioc (⌊2 * N'⌋₊ - M) ⌊2 * N'⌋₊ := fun n hn => by
        have hnF := Finset.mem_filter.mp hn; have hnI := Finset.mem_Ioc.mp hnF.1
        exact Finset.mem_Ioc.mpr ⟨by omega, hnI.2⟩
      calc _ ≤ ((I_N.filter (fun n => ¬ n + k * H ≤ ⌊2 * N'⌋₊)).card : ℝ) :=
            (Finset.sum_le_sum fun n _ => hle1 n).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
        _ ≤ ((Finset.Ioc (⌊2 * N'⌋₊ - M) ⌊2 * N'⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ (M : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (show ⌊2 * N'⌋₊ - (⌊2 * N'⌋₊ - M) ≤ M by omega)
    linarith
  have hsum : ∑ n ∈ I_N, ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M), f m‖ ≤
      (2 * N') * ((H : ℝ) / (M : ℝ)) +
      (∑ n' ∈ I_N, ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n' + 1) (n' + H), f m‖) + (M : ℝ) := by
    calc _ ≤ ∑ n ∈ I_N, ((H : ℝ) / (M : ℝ) + (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
              ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖) :=
          Finset.sum_le_sum fun n _ => hpt n
      _ = (I_N.card : ℝ) * ((H : ℝ) / (M : ℝ)) +
          (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ n ∈ I_N,
            ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + k * H + 1) (n + k * H + H), f m‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 * N') * ((H : ℝ) / (M : ℝ)) +
          (1 / (K : ℝ)) * ∑ _k ∈ Finset.range K,
            ((∑ n' ∈ I_N, ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n' + 1) (n' + H), f m‖) + (M : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right hcard_I (by positivity))
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift_k) (by positivity))
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hK_pos.ne', one_mul]; ring
  calc (1 / N') * ∑ n ∈ I_N, ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M), f m‖
      ≤ (1 / N') * ((2 * N') * ((H : ℝ) / (M : ℝ)) +
          (∑ n' ∈ I_N, ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n' + 1) (n' + H), f m‖) + (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / N') * ∑ n' ∈ I_N, ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n' + 1) (n' + H), f m‖ +
        2 * (H : ℝ) / (M : ℝ) + (M : ℝ) / N' := by field_simp [hN'_pos.ne']; ring

/-- Rough-number sieve stripping of `1 - 1_{goodPred L}` across all 22 intervals `[chainP L j, chainQ L j]`
(`j < 21`) and `[starP L, starQ L]`, via `selberg_rough_count_Ioc`. -/
lemma sifted_rough_diff_bound {L N' α : ℝ} {H : ℕ}
    (hL : 10000 ≤ L) (hN' : 32 ≤ N') (hH : 1 ≤ H) (hHN' : (H : ℝ) ≤ N')
    (h21 : ∀ j ∈ Finset.range 21, 4 ≤ chainP L j ∧ chainP L j ≤ chainQ L j ∧
      L ^ chainExpA j / 2 ≤ Real.log (chainP L j : ℝ) ∧ Real.log (chainP L j : ℝ) ≤ 2 * L ^ chainExpA j ∧
      L ^ chainExpB j / 2 ≤ Real.log (chainQ L j : ℝ) ∧ Real.log (chainQ L j : ℝ) ≤ 2 * L ^ chainExpB j)
    (hst : 4 ≤ starP L ∧ starP L ≤ starQ L ∧
      L ^ (1999 / 2000 : ℝ) / 2 ≤ Real.log (starP L : ℝ) ∧ Real.log (starP L : ℝ) ≤ 2 * L ^ (1999 / 2000 : ℝ) ∧
      L / (1000 * Real.log L) ≤ Real.log (starQ L : ℝ))
    (hQ_le_st : ∀ j ∈ Finset.range 21, chainQ L j ≤ starQ L)
    (hstQ_N' : (starQ L : ℝ) ≤ (N' / 2) ^ (1 / 2 : ℝ))
    (hlogL_small : 4000 * Real.log L ≤ L ^ (1 / 4000 : ℝ)) :
    (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
          (ArithmeticFunction.moebius m : ℂ) * bvExp ((m : ℝ) * α)‖ ≤
      (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
        ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H),
          (if goodPred L m then (ArithmeticFunction.moebius m : ℂ) else 0) * bvExp ((m : ℝ) * α)‖ +
      (4080 * Real.exp 25) * L ^ (-(1 / 320000 : ℝ)) := by
  have hL_pos : 0 < L := by linarith
  have hN'_pos : 0 < N' := by linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  set I_N := Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊
  set A₀ : ℕ := ⌊N'⌋₊
  set B₀ : ℕ := ⌊2 * N'⌋₊ + H
  have hAB : A₀ ≤ B₀ := (Nat.floor_mono (by linarith : N' ≤ 2 * N')).trans (Nat.le_add_right _ _)
  have hBA_lo : N' / 2 ≤ ((B₀ - A₀ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hAB]; dsimp only [A₀, B₀]; push_cast
    linarith [Nat.floor_le hN'_pos.le, Nat.lt_floor_add_one (2 * N')]
  have hBA_hi : ((B₀ - A₀ : ℕ) : ℝ) ≤ 3 * N' := by
    rw [Nat.cast_sub hAB]; dsimp only [A₀, B₀]; push_cast
    linarith [Nat.floor_le (show 0 ≤ 2 * N' by linarith), Nat.lt_floor_add_one N']
  have hBA16 : 16 ≤ B₀ - A₀ := by
    have : (16 : ℝ) ≤ ((B₀ - A₀ : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  -- Pointwise triangle inequality separating `¬ goodPred L m`
  have hpt : ∀ n ∈ I_N,
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H), (ArithmeticFunction.moebius m : ℂ) * bvExp ((m : ℝ) * α)‖ ≤
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H), (if goodPred L m then (ArithmeticFunction.moebius m : ℂ) else 0) * bvExp ((m : ℝ) * α)‖ +
      (1 / (H : ℝ)) * (((Finset.Icc (n + 1) (n + H)).filter (fun m => ¬ goodPred L m)).card : ℝ) := fun n _ => by
    set S_raw := ((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H), (ArithmeticFunction.moebius m : ℂ) * bvExp ((m : ℝ) * α)
    set S_sif := ((1 / (H : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + H), (if goodPred L m then (ArithmeticFunction.moebius m : ℂ) else 0) * bvExp ((m : ℝ) * α)
    have hdiff_eq : S_raw - S_sif = ((1 / (H : ℝ) : ℝ) : ℂ) *
        ∑ m ∈ (Finset.Icc (n + 1) (n + H)).filter (fun m => ¬ goodPred L m), (ArithmeticFunction.moebius m : ℂ) * bvExp ((m : ℝ) * α) := by
      dsimp only [S_raw, S_sif]; rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_filter]
      congr 1; refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    have hdiff_le : ‖S_raw - S_sif‖ ≤ (1 / (H : ℝ)) * (((Finset.Icc (n + 1) (n + H)).filter (fun m => ¬ goodPred L m)).card : ℝ) := by
      rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      exact (Finset.sum_le_sum fun m _ =>
        (by rw [norm_mul, norm_bvExp, mul_one]; exact norm_moebius_le_one_main m :
          ‖(ArithmeticFunction.moebius m : ℂ) * bvExp ((m : ℝ) * α)‖ ≤ 1)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
    have htri : ‖S_raw‖ ≤ ‖S_sif‖ + ‖S_raw - S_sif‖ := by simpa [add_sub_cancel] using norm_add_le S_sif (S_raw - S_sif)
    linarith
  -- Double counting over `m ∈ Ioc A₀ B₀`
  have hdc : ∑ n ∈ I_N, (((Finset.Icc (n + 1) (n + H)).filter (fun m => ¬ goodPred L m)).card : ℝ) ≤
      (H : ℝ) * (((Finset.Ioc A₀ B₀).filter (fun m => ¬ goodPred L m)).card : ℝ) := by
    have hnat : ∑ n ∈ I_N, ((Finset.Icc (n + 1) (n + H)).filter (fun m => ¬ goodPred L m)).card ≤
        H * ((Finset.Ioc A₀ B₀).filter (fun m => ¬ goodPred L m)).card := by
      have h1 : ∑ n ∈ I_N, ((Finset.Icc (n + 1) (n + H)).filter (fun m => ¬ goodPred L m)).card =
          ∑ m ∈ (Finset.Ioc A₀ B₀).filter (fun m => ¬ goodPred L m), (I_N.filter (fun n => n + 1 ≤ m ∧ m ≤ n + H)).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        have hrew : ∀ n ∈ I_N, ∑ m ∈ Finset.Icc (n + 1) (n + H), (if ¬ goodPred L m then 1 else 0) =
            ∑ m ∈ Finset.Ioc A₀ B₀, (if ¬ goodPred L m then (if n + 1 ≤ m ∧ m ≤ n + H then 1 else 0) else 0) := fun n hn => by
          have hnI := Finset.mem_Ioc.mp hn
          have hsub : Finset.Icc (n + 1) (n + H) ⊆ Finset.Ioc A₀ B₀ := fun m hm => by
            have := Finset.mem_Icc.mp hm; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun m hm => by have := Finset.mem_Icc.mp hm; simp [this.1, this.2]
          · intro m _ hnot; rw [Finset.mem_Icc] at hnot
            by_cases hg : ¬ goodPred L m
            · rw [ite_eq_left_iff.mpr fun h => absurd hg h]; exact ite_eq_right_iff.mpr fun h => absurd h hnot
            · exact ite_eq_right_iff.mpr fun h => absurd h hg
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => by by_cases hm : ¬ goodPred L m <;> simp [hm]
      rw [h1]
      calc _ ≤ ∑ m ∈ (Finset.Ioc A₀ B₀).filter (fun m => ¬ goodPred L m), H := Finset.sum_le_sum fun m _ => by
              have hsub : I_N.filter (fun n => n + 1 ≤ m ∧ m ≤ n + H) ⊆ Finset.Icc (m - H) (m - 1) := fun n hn => by
                have := (Finset.mem_filter.mp hn).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
        _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  -- Union bound over the 22 rough-number sets
  have hunion : (((Finset.Ioc A₀ B₀).filter (fun m => ¬ goodPred L m)).card : ℝ) ≤
      (∑ j ∈ Finset.range 21,
        (((Finset.Ioc A₀ B₀).filter (fun m => ∀ p ∈ Finset.Icc (chainP L j) (chainQ L j), p.Prime → ¬ p ∣ m)).card : ℝ)) +
      (((Finset.Ioc A₀ B₀).filter (fun m => ∀ p ∈ Finset.Icc (starP L) (starQ L), p.Prime → ¬ p ∣ m)).card : ℝ) := by
    have hsub : (Finset.Ioc A₀ B₀).filter (fun m => ¬ goodPred L m) ⊆
        ((Finset.range 21).biUnion fun j =>
          (Finset.Ioc A₀ B₀).filter (fun m => ∀ p ∈ Finset.Icc (chainP L j) (chainQ L j), p.Prime → ¬ p ∣ m)) ∪
        ((Finset.Ioc A₀ B₀).filter (fun m => ∀ p ∈ Finset.Icc (starP L) (starQ L), p.Prime → ¬ p ∣ m)) := by
      intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmI, hng⟩
      unfold goodPred omegaIcc at hng
      by_cases hst_m : 1 ≤ ((Finset.Icc (starP L) (starQ L)).filter (fun p => p.Prime ∧ p ∣ m)).card
      · have hnot21 : ¬ ∀ j ∈ Finset.range 21, 1 ≤ ((Finset.Icc (chainP L j) (chainQ L j)).filter (fun p => p.Prime ∧ p ∣ m)).card :=
          fun h => hng ⟨h, hst_m⟩
        push Not at hnot21; obtain ⟨j, hj, hlt⟩ := hnot21
        have hemp : (Finset.Icc (chainP L j) (chainQ L j)).filter (fun p => p.Prime ∧ p ∣ m) = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hmI, fun p hp hpr hpm => by
          have hmem : p ∈ (Finset.Icc (chainP L j) (chainQ L j)).filter (fun p => p.Prime ∧ p ∣ m) :=
            Finset.mem_filter.mpr ⟨hp, hpr, hpm⟩
          rw [hemp] at hmem; exact Finset.notMem_empty p hmem⟩⟩)
      · have hemp : (Finset.Icc (starP L) (starQ L)).filter (fun p => p.Prime ∧ p ∣ m) = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmI, fun p hp hpr hpm => by
          have hmem : p ∈ (Finset.Icc (starP L) (starQ L)).filter (fun p => p.Prime ∧ p ∣ m) :=
            Finset.mem_filter.mpr ⟨hp, hpr, hpm⟩
          rw [hemp] at hmem; exact Finset.notMem_empty p hmem⟩)
    have hnat : ((Finset.Ioc A₀ B₀).filter (fun m => ¬ goodPred L m)).card ≤
        (∑ j ∈ Finset.range 21, ((Finset.Ioc A₀ B₀).filter (fun m => ∀ p ∈ Finset.Icc (chainP L j) (chainQ L j), p.Prime → ¬ p ∣ m)).card) +
        ((Finset.Ioc A₀ B₀).filter (fun m => ∀ p ∈ Finset.Icc (starP L) (starQ L), p.Prime → ¬ p ∣ m)).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _))
    exact_mod_cast hnat
  -- Bound each of the 21 chain intervals + star interval via `selberg_rough_count_Ioc`
  have hterm_j : ∀ j ∈ Finset.range 21,
      (((Finset.Ioc A₀ B₀).filter (fun m => ∀ p ∈ Finset.Icc (chainP L j) (chainQ L j), p.Prime → ¬ p ∣ m)).card : ℝ) ≤
        (16 * Real.exp 25) * (3 * N') * (4 * L ^ (-(1 / 320000 : ℝ))) := fun j hj => by
    have hjB := h21 j hj
    have hQj_le : (chainQ L j : ℝ) ≤ ((B₀ - A₀ : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
      (by exact_mod_cast hQ_le_st j hj : (chainQ L j : ℝ) ≤ (starQ L : ℝ)).trans
        (hstQ_N'.trans (Real.rpow_le_rpow (by positivity) hBA_lo (by norm_num)))
    have hsel := selberg_rough_count_Ioc hAB hBA16 (by omega : 2 ≤ chainP L j) hjB.2.1 hQj_le
    have hrat : Real.log (chainP L j : ℝ) / Real.log (chainQ L j : ℝ) ≤ 4 * L ^ (-(1 / 320000 : ℝ)) := by
      have ha_ge : (1 / 160000 : ℝ) ≤ chainExpA j := by
        unfold chainExpA
        have h1 : (1 : ℝ) ≤ (7 / 4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        linarith
      have hdiff : chainExpA j - chainExpB j ≤ -(1 / 320000 : ℝ) := by unfold chainExpB; linarith
      calc _ ≤ (2 * L ^ chainExpA j) / (L ^ chainExpB j / 2) :=
            div_le_div₀ (by positivity) hjB.2.2.2.1 (by positivity) hjB.2.2.2.2.1
        _ = 4 * (L ^ chainExpA j / L ^ chainExpB j) := by ring
        _ = 4 * L ^ (chainExpA j - chainExpB j) := by rw [← Real.rpow_sub hL_pos]
        _ ≤ 4 * L ^ (-(1 / 320000 : ℝ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hdiff) (by norm_num)
    exact hsel.trans (mul_le_mul (mul_le_mul_of_nonneg_left hBA_hi (by positivity)) hrat
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ chainP L j)))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ chainQ L j)))) (by positivity))
  have hterm_st :
      (((Finset.Ioc A₀ B₀).filter (fun m => ∀ p ∈ Finset.Icc (starP L) (starQ L), p.Prime → ¬ p ∣ m)).card : ℝ) ≤
        (16 * Real.exp 25) * (3 * N') * L ^ (-(1 / 320000 : ℝ)) := by
    have hQst_le : (starQ L : ℝ) ≤ ((B₀ - A₀ : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
      hstQ_N'.trans (Real.rpow_le_rpow (by positivity) hBA_lo (by norm_num))
    have hsel := selberg_rough_count_Ioc hAB hBA16 (by omega : 2 ≤ starP L) hst.2.1 hQst_le
    have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
    have hrat : Real.log (starP L : ℝ) / Real.log (starQ L : ℝ) ≤ L ^ (-(1 / 320000 : ℝ)) := by
      calc _ ≤ (2 * L ^ (1999 / 2000 : ℝ)) / (L / (1000 * Real.log L)) :=
            div_le_div₀ (by positivity) hst.2.2.2.1 (by positivity) hst.2.2.2.2
        _ = (2000 * Real.log L) * (L ^ (1999 / 2000 : ℝ) / L ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; field_simp [hL_pos.ne', hlogL_pos.ne']; ring
        _ = (2000 * Real.log L) * L ^ (-(1 / 2000 : ℝ)) := by rw [← Real.rpow_sub hL_pos]; norm_num
        _ ≤ L ^ (1 / 4000 : ℝ) * L ^ (-(1 / 2000 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = L ^ (-(1 / 4000 : ℝ)) := by rw [← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (-(1 / 320000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact hsel.trans (mul_le_mul (mul_le_mul_of_nonneg_left hBA_hi (by positivity)) hrat
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ starP L)))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ starQ L)))) (by positivity))
  have hrough_tot : (((Finset.Ioc A₀ B₀).filter (fun m => ¬ goodPred L m)).card : ℝ) ≤
      (4080 * Real.exp 25) * N' * L ^ (-(1 / 320000 : ℝ)) := by
    have h21sum : ∑ j ∈ Finset.range 21,
          (((Finset.Ioc A₀ B₀).filter (fun m => ∀ p ∈ Finset.Icc (chainP L j) (chainQ L j), p.Prime → ¬ p ∣ m)).card : ℝ) ≤
        21 * ((16 * Real.exp 25) * (3 * N') * (4 * L ^ (-(1 / 320000 : ℝ)))) :=
      (Finset.sum_le_sum hterm_j).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num)
    linarith [hunion, h21sum, hterm_st]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have herr : (1 / N') * ((1 / (H : ℝ)) * ∑ n ∈ I_N, (((Finset.Icc (n + 1) (n + H)).filter (fun m => ¬ goodPred L m)).card : ℝ)) ≤
      (4080 * Real.exp 25) * L ^ (-(1 / 320000 : ℝ)) := by
    calc _ ≤ (1 / N') * ((1 / (H : ℝ)) * ((H : ℝ) * (((Finset.Ioc A₀ B₀).filter (fun m => ¬ goodPred L m)).card : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdc (by positivity)) (by positivity)
      _ = (1 / N') * (((Finset.Ioc A₀ B₀).filter (fun m => ¬ goodPred L m)).card : ℝ) := by field_simp [hH_pos.ne']
      _ ≤ (1 / N') * ((4080 * Real.exp 25) * N' * L ^ (-(1 / 320000 : ℝ))) := mul_le_mul_of_nonneg_left hrough_tot (by positivity)
      _ = (4080 * Real.exp 25) * L ^ (-(1 / 320000 : ℝ)) := by field_simp [hN'_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / N' by positivity)
  rw [mul_add] at hmul; linarith



/-- Combined asymptotic thresholds in `L = Real.log X` for `tt25_short_exp_sum_mu`. -/
lemma main_asymptotic_eventually : ∀ᶠ L : ℝ in atTop,
    10000 ≤ L ∧
    (∀ j ∈ Finset.range 21, 4 ≤ chainP L j ∧ chainP L j ≤ chainQ L j ∧
      L ^ chainExpA j / 2 ≤ Real.log (chainP L j : ℝ) ∧ Real.log (chainP L j : ℝ) ≤ 2 * L ^ chainExpA j ∧
      L ^ chainExpB j / 2 ≤ Real.log (chainQ L j : ℝ) ∧ Real.log (chainQ L j : ℝ) ≤ 2 * L ^ chainExpB j) ∧
    (4 ≤ starP L ∧ starP L ≤ starQ L ∧
      L ^ (1999 / 2000 : ℝ) / 2 ≤ Real.log (starP L : ℝ) ∧ Real.log (starP L : ℝ) ≤ 2 * L ^ (1999 / 2000 : ℝ) ∧
      L / (1000 * Real.log L) ≤ Real.log (starQ L : ℝ)) ∧
    (∀ j ∈ Finset.range 21, chainQ L j ≤ starQ L) ∧
    ((starQ L : ℝ) ≤ Real.exp (L / 100)) ∧
    (4000 * Real.log L ≤ L ^ (1 / 4000 : ℝ)) ∧
    (8 ≤ ⌊L ^ (1 / 10000 : ℝ)⌋₊) ∧
    (L ^ (1 / 10000 : ℝ) / 2 ≤ (⌊L ^ (1 / 10000 : ℝ)⌋₊ : ℝ)) ∧
    (Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) + L ^ (1 / 10000 : ℝ) + 1 ≤ Real.exp (L ^ (1 / 40000 : ℝ))) ∧
    (Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) ≥ 16 * L ^ (1 / 10000 : ℝ)) ∧
    (Real.exp (L ^ (1 / 10 : ℝ)) ≤ Real.exp (L / 5)) ∧
    (Real.exp (L ^ (1 / 40000 : ℝ)) * L ≤ Real.exp (L ^ (99 / 1000 : ℝ))) ∧
    (Real.exp (L ^ (1 / 10 : ℝ)) * L ≤ Real.exp ((4 / 10 : ℝ) * L)) ∧
    (4 ≤ ⌊Real.exp (L ^ (1 / 100000 : ℝ))⌋₊) ∧
    (Real.exp ((1 / 2 : ℝ) * L ^ (1 / 100000 : ℝ)) ≤ (⌊Real.exp (L ^ (1 / 100000 : ℝ))⌋₊ : ℝ)) ∧
    (Real.exp ((1 / 2 : ℝ) * L ^ (1 / 50000 : ℝ)) ≤ (⌊Real.exp (L ^ (1 / 50000 : ℝ))⌋₊ : ℝ)) ∧
    (L ^ (1 / 2 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 100000 : ℝ))) ∧
    (Real.exp (L ^ (1 / 50000 : ℝ)) * (2 * L ^ (1 / 40000 : ℝ)) * L ^ (1 / 10000 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ))) := by
  have h1 := chain_basic_eventually
  have h2 := eventually_rpow_mul_exp_neg_rpow_le_one (A := 2) (a := 1 / 100000) (c := 1 / 4) (by norm_num) (by norm_num)
  have h3 := eventually_rpow_mul_exp_neg_rpow_le_one (A := 2) (a := 1 / 40000) (c := 1 / 8) (by norm_num) (by norm_num)
  have h4 := eventually_rpow_le_mul_rpow (a := 1 / 50000) (b := 1 / 40000) (c := 1 / 4) (by norm_num) (by norm_num)
  have h5 := eventually_rpow_le_mul_rpow (a := 1 / 40000) (b := 99 / 1000) (c := 1 / 2) (by norm_num) (by norm_num)
  have h6 := eventually_rpow_le_mul_rpow (a := 1 / 10) (b := 1) (c := 1 / 5) (by norm_num) (by norm_num)
  have h7 : ∀ᶠ L : ℝ in atTop, 4000 * Real.log L ≤ L ^ (1 / 4000 : ℝ) := by
    have ht := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4000 by norm_num)
    filter_upwards [ht.bound (show (0 : ℝ) < 1 / 4000 by norm_num), eventually_ge_atTop (1 : ℝ)] with L hL h1
    rw [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (by positivity)] at hL; linarith
  have h8 : ∀ᶠ L : ℝ in atTop, (16 : ℝ) ≤ L ^ (1 / 10000 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).eventually (eventually_ge_atTop 16)
  have h9 : ∀ᶠ L : ℝ in atTop, (8 : ℝ) ≤ L ^ (1 / 100000 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100000)).eventually (eventually_ge_atTop 8)
  have h10 : ∀ᶠ L : ℝ in atTop, Real.log L ≤ (1 / 2 : ℝ) * L ^ (99 / 1000 : ℝ) := by
    have ht := isLittleO_log_rpow_atTop (show (0 : ℝ) < 99 / 1000 by norm_num)
    filter_upwards [ht.bound (show (0 : ℝ) < 1 / 2 by norm_num), eventually_ge_atTop (1 : ℝ)] with L hL h1
    rw [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (by positivity)] at hL; exact hL
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, eventually_ge_atTop (10000 : ℝ)]
    with L hB hdec1 hdec2 hr1 hr2 hr3 hlog4k hL16 hL8 hlog99 hL10k
  obtain ⟨_, _, h21, h20, hst, _, _, _⟩ := hB
  have hL_pos : 0 < L := by linarith
  have hQ_le_st : ∀ j ∈ Finset.range 21, chainQ L j ≤ starQ L := fun j hj => by
    have hj21 : j < 21 := Finset.mem_range.mp hj
    have hQ_mono : ∀ k, k ≤ 20 → chainQ L k ≤ chainQ L 20 := by
      intro k hk
      have hstep : ∀ d, k + d ≤ 20 → chainQ L k ≤ chainQ L (k + d) := by
        intro d; induction d with
        | zero => intro _; exact le_rfl
        | succ m ih =>
          intro hle
          have h1 := ih (by omega)
          have h2 := h20 (k + m) (Finset.mem_range.mpr (by omega))
          have h3 := (h21 (k + m + 1) (Finset.mem_range.mpr (by omega))).2.1
          have heq : k + (m + 1) = k + m + 1 := by omega
          rw [heq]; omega
      simpa [Nat.add_sub_cancel' hk] using hstep (20 - k) (by omega)
    exact (hQ_mono j (by omega)).trans (by have := hst.2.2.1; have := hst.2.1; omega)
  have hstQ_exp : (starQ L : ℝ) ≤ Real.exp (L / 100) := by
    have hlogL1 : 1 ≤ Real.log L := by
      have he : Real.exp 1 ≤ L := by linarith only [Real.exp_one_lt_d9, hL10k]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
    have h1 : Real.log (starQ L : ℝ) ≤ L / 100 := hst.2.2.2.2.2.2.trans (div_le_div_of_nonneg_left hL_pos.le (by norm_num) (by linarith))
    have hst_pos : (0 : ℝ) < (starQ L : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.exp_log hst_pos]; exact Real.exp_le_exp.mpr h1
  have hQ0_ge8 : 8 ≤ ⌊L ^ (1 / 10000 : ℝ)⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hQ0_half : L ^ (1 / 10000 : ℝ) / 2 ≤ (⌊L ^ (1 / 10000 : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (L ^ (1 / 10000 : ℝ))]
  have hL2_exp2 : L ^ (2 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hdec2 (Real.exp_pos ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ))).le
    rw [mul_assoc, ← Real.exp_add, show -(1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ) + (1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ) = 0 by ring,
      Real.exp_zero, mul_one, one_mul] at h; exact h
  have hL2_exp1 : L ^ (2 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 100000 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hdec1 (Real.exp_pos ((1 / 4 : ℝ) * L ^ (1 / 100000 : ℝ))).le
    rw [mul_assoc, ← Real.exp_add, show -(1 / 4 : ℝ) * L ^ (1 / 100000 : ℝ) + (1 / 4 : ℝ) * L ^ (1 / 100000 : ℝ) = 0 by ring,
      Real.exp_zero, mul_one, one_mul] at h; exact h
  have hL_ge_rpow : L ^ (1 / 10000 : ℝ) ≤ L := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Real.rpow_one L).le
  have hL_le_L2 : L ≤ L ^ (2 : ℝ) := (Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hL14 : (16 : ℝ) * L ^ (1 / 10000 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
    have h16L : 16 * L ^ (1 / 10000 : ℝ) ≤ L ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith [hL_ge_rpow]
    exact h16L.trans hL2_exp2
  have he18_le : Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [Real.rpow_nonneg hL_pos.le (1 / 40000 : ℝ)])
  have hH_gap : Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) + L ^ (1 / 10000 : ℝ) + 1 ≤ Real.exp (L ^ (1 / 40000 : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
      have h1 : (2 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) := by linarith only [hL14, hL16]
      exact h1.trans (Real.exp_le_exp.mpr (by linarith only [Real.rpow_nonneg hL_pos.le (1 / 40000 : ℝ)]))
    have hmul : 2 * Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) ≤ Real.exp (L ^ (1 / 40000 : ℝ)) := by
      calc 2 * Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ))
          ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) * Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        _ = Real.exp (L ^ (1 / 40000 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hP1_lo : Real.exp ((1 / 2 : ℝ) * L ^ (1 / 100000 : ℝ)) ≤ (⌊Real.exp (L ^ (1 / 100000 : ℝ))⌋₊ : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 100000 : ℝ)) := by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * L ^ (1 / 100000 : ℝ))]
    have hmul : 2 * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 100000 : ℝ)) ≤ Real.exp (L ^ (1 / 100000 : ℝ)) := by
      calc 2 * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 100000 : ℝ))
          ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 100000 : ℝ)) * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 100000 : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (L ^ (1 / 100000 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    linarith [Nat.lt_floor_add_one (Real.exp (L ^ (1 / 100000 : ℝ)))]
  have hP2_lo : Real.exp ((1 / 2 : ℝ) * L ^ (1 / 50000 : ℝ)) ≤ (⌊Real.exp (L ^ (1 / 50000 : ℝ))⌋₊ : ℝ) := by
    have hge8 : (8 : ℝ) ≤ L ^ (1 / 50000 : ℝ) := hL8.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have h2 : (2 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 50000 : ℝ)) := by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * L ^ (1 / 50000 : ℝ))]
    have hmul : 2 * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 50000 : ℝ)) ≤ Real.exp (L ^ (1 / 50000 : ℝ)) := by
      calc 2 * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 50000 : ℝ))
          ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 50000 : ℝ)) * Real.exp ((1 / 2 : ℝ) * L ^ (1 / 50000 : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (L ^ (1 / 50000 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    linarith [Nat.lt_floor_add_one (Real.exp (L ^ (1 / 50000 : ℝ)))]
  have hP1_4 : 4 ≤ ⌊Real.exp (L ^ (1 / 100000 : ℝ))⌋₊ := by
    have : (4 : ℝ) ≤ (⌊Real.exp (L ^ (1 / 100000 : ℝ))⌋₊ : ℝ) := by
      linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * L ^ (1 / 100000 : ℝ))]
    exact_mod_cast this
  have hr1' : L ^ (1 / 50000 : ℝ) ≤ (1 / 4 : ℝ) * L ^ (1 / 40000 : ℝ) := by simpa only [one_div] using hr1
  have hr2' : L ^ (1 / 40000 : ℝ) ≤ (1 / 2 : ℝ) * L ^ (99 / 1000 : ℝ) := by simpa only [one_div] using hr2
  have hr3' : L ^ (1 / 10 : ℝ) ≤ L / 5 := by
    have h : L ^ (1 / 10 : ℝ) ≤ (1 / 5 : ℝ) * L := by simpa only [one_div, Real.rpow_one] using hr3
    linarith only [h]
  have hH_M : Real.exp (L ^ (1 / 40000 : ℝ)) * L ≤ Real.exp (L ^ (99 / 1000 : ℝ)) := by
    calc Real.exp (L ^ (1 / 40000 : ℝ)) * L
        = Real.exp (L ^ (1 / 40000 : ℝ)) * Real.exp (Real.log L) := by rw [Real.exp_log hL_pos]
      _ = Real.exp (L ^ (1 / 40000 : ℝ) + Real.log L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (L ^ (99 / 1000 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hr2', hlog99])
  have hM_N : Real.exp (L ^ (1 / 10 : ℝ)) * L ≤ Real.exp ((4 / 10 : ℝ) * L) := by
    have hlogL : Real.log L ≤ (1 / 5 : ℝ) * L := by
      have := Real.log_le_sub_one_of_pos (show 0 < L / 10 by linarith only [hL10k])
      have h1 : Real.log L ≤ L / 10 + Real.log 10 := by rw [Real.log_div hL_pos.ne' (by norm_num)] at this; linarith only [this]
      have h10 : Real.log 10 ≤ 10 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith only [h1, h10, hL10k]
    calc Real.exp (L ^ (1 / 10 : ℝ)) * L
        = Real.exp (L ^ (1 / 10 : ℝ)) * Real.exp (Real.log L) := by rw [Real.exp_log hL_pos]
      _ = Real.exp (L ^ (1 / 10 : ℝ) + Real.log L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((4 / 10 : ℝ) * L) := Real.exp_le_exp.mpr (by linarith only [hr3', hlogL])
  have hP2_H : Real.exp (L ^ (1 / 50000 : ℝ)) * (2 * L ^ (1 / 40000 : ℝ)) * L ^ (1 / 10000 : ℝ) ≤
      Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := by
    have hpoly : 2 * L ^ (1 / 40000 : ℝ) * L ^ (1 / 10000 : ℝ) ≤ L ^ (2 : ℝ) := by
      have h1 : L ^ (1 / 40000 : ℝ) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10k]) (by norm_num)
      have h2 : L ^ (1 / 10000 : ℝ) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10k]) (by norm_num)
      have hmul : L ^ (1 / 40000 : ℝ) * L ^ (1 / 10000 : ℝ) ≤ L := by
        calc _ ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
      rw [Real.rpow_two]; nlinarith only [hmul, hL10k]
    calc Real.exp (L ^ (1 / 50000 : ℝ)) * (2 * L ^ (1 / 40000 : ℝ)) * L ^ (1 / 10000 : ℝ)
        = Real.exp (L ^ (1 / 50000 : ℝ)) * (2 * L ^ (1 / 40000 : ℝ) * L ^ (1 / 10000 : ℝ)) := by ring
      _ ≤ Real.exp (L ^ (1 / 50000 : ℝ)) * Real.exp ((1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpoly.trans hL2_exp2) (Real.exp_pos _).le
      _ = Real.exp (L ^ (1 / 50000 : ℝ) + (1 / 8 : ℝ) * L ^ (1 / 40000 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((3 / 4 : ℝ) * L ^ (1 / 40000 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hr1', Real.rpow_nonneg hL_pos.le (1 / 40000 : ℝ)])
  refine ⟨hL10k, fun j hj => ⟨by have := (h21 j hj).1; omega, (h21 j hj).2.1, (h21 j hj).2.2.1,
    by linarith only [(h21 j hj).2.2.2.1, Real.rpow_nonneg hL_pos.le (chainExpA j)],
    (h21 j hj).2.2.2.2.1,
    by linarith only [(h21 j hj).2.2.2.2.2, Real.rpow_nonneg hL_pos.le (chainExpB j)]⟩,
    ⟨by have := hst.1; omega, hst.2.1, hst.2.2.2.1,
      by linarith only [hst.2.2.2.2.1, Real.rpow_nonneg hL_pos.le (1999 / 2000 : ℝ)], hst.2.2.2.2.2.1⟩,
    hQ_le_st, hstQ_exp, hlog4k, hQ0_ge8, hQ0_half, hH_gap, hL14.trans he18_le,
    Real.exp_le_exp.mpr hr3', hH_M, hM_N, hP1_4, hP1_lo, hP2_lo,
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10k]) (by norm_num : (1 / 2 : ℝ) ≤ 2)).trans hL2_exp1, hP2_H⟩

/-- Concrete non-vacuity witness for `MainHelpers`. -/
example :
    (1 / (32 : ℝ)) * ∑ n ∈ Finset.Ioc ⌊(32 : ℝ)⌋₊ ⌊2 * (32 : ℝ)⌋₊,
        ‖((1 / (1 : ℝ) : ℝ) : ℂ) * ∑ _m ∈ Finset.Icc (n + 1) (n + 1), (1 : ℂ)‖ ≤
      (1 / (32 : ℝ)) * ∑ n ∈ Finset.Ioc ⌊(32 : ℝ)⌋₊ ⌊2 * (32 : ℝ)⌋₊,
        ‖((1 / (1 : ℝ) : ℝ) : ℂ) * ∑ _m ∈ Finset.Icc (n + 1) (n + 1), (1 : ℂ)‖ +
      2 * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) / (32 : ℝ) :=
  short_exp_sum_block_subdivide (f := fun _ => (1 : ℂ)) (fun _ => by simp)
    (N' := 32) (H := 1) (M := 1) le_rfl le_rfl le_rfl (by norm_num)

end BallotBessel.ShortExpSum
