/-
Copyright (c) 2026 standalone-formalization Research Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BallotBessel.ChowlaShell.TT25SubsetReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `TT25` §3.3 Pointwise Bound on `S_{N, ∅}` (`TT25PointwiseBound`)

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, 100% unconditional) assembly of the
pointwise upper bound for `S_{N, ∅}` (`TT25` §§3.2–3.3, `W = 1`, `δ_N = 0`):
- `tt25_SN_empty_bound`: fixes `ε₁ := min ε₁_max (√c_C1)`, `H := ⌊exp((1/2) L^{1/10})⌋₊`,
  `J := ⌊(ε₁² / 20) log L⌋₊`, and combines `decoupling_mod_h_bound` + `nonempty_subset_prop_c1_bound`
  over all `2^J - 1` nonempty subsets `I` to prove:
  `(1/N) ∑_{f ∈ piFinset P} |∑_{N < n ≤ 2 N} μ(n) μ(n + h d_f) 1_{d_f ∣ n}| ≤ C₁ * V^J * L^{-c₁}`
  uniformly for `N ∈ [√X, X]` and `1 ≤ h ≤ L^{c₁}`.
-/

set_option autoImplicit false

namespace BallotBessel.ChowlaShell

open scoped BigOperators Classical
open Finset Real
open BallotBessel.PilatteWalks
open BallotBessel.PilatteDecoupling
open BallotBessel.ShortExpSum

noncomputable section

/-! ## Pointwise `S_{N, ∅}` Headline Bound (`tt25_SN_empty_bound`) -/

private lemma tt25_SN_empty_inclusion_exclusion_bound
    {ε₁ c₁ c_C1 C_C1 X N : ℝ} {H J h : ℕ}
    (hε_pos : 0 < ε₁) (hε_small : ε₁ ≤ Real.exp (-1201)) (hε_2000 : ε₁ ≤ 1 / 2000)
    (hc₁_le_half : c₁ ≤ c_C1 / 2) (hc₁_le_14 : c₁ ≤ 14 * ε₁ ^ 2)
    (hCC1_pos : 0 < C_C1) (hL10k : 10000 ≤ Real.log X)
    (hH_lo : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ))
    (hJ0 : 1 ≤ J) (hJ_le : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)))
    (hJ_ge_half : (ε₁ ^ 2 / 40) * Real.log (Real.log X) ≤ (J : ℝ))
    (h2J_le : (2 : ℝ) ^ J ≤ (Real.log X) ^ (c_C1 / 2))
    (hN_pos : 0 < N) (hh : 1 ≤ h) (hh_lt : (h : ℝ) < pilatteH0 ε₁ H)
    (hN_dec : 4 * (h : ℝ) * Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ N)
    (hH0_le_NdivH : pilatteH0 ε₁ H ≤ N / (H : ℝ))
    (hJ_H0 : 16 * (J : ℝ) / pilatteH0 ε₁ H ≤ (Real.log X) ^ (-c_C1))
    (hC1 : ∀ (I : Finset (Fin J)), I.Nonempty →
      ∀ (N' : ℝ), N / (H : ℝ) ≤ N' → N' ≤ N → ∀ (c' : ℕ → ℝ), (∀ d, |c' d| ≤ 1) →
        let P : Fin J → Finset ℕ := fun j => pilattePrimeSet ε₁ H J j.1
        |(1 / N') * ∑ d ∈ subblockProducts P I, (c' d / (d : ℝ)) *
          ∑ m ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
            (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius (m + h * d) : ℝ)| ≤
          C_C1 * (pilatteVMax ε₁ H J) ^ I.card * (Real.log X) ^ (-c_C1)) :
    let P : Fin J → Finset ℕ := fun j => pilattePrimeSet ε₁ H J j.1
    (1 / N) * ∑ f ∈ Fintype.piFinset P,
      |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
          (if (∏ j : Fin J, f j) ∣ n then (1 : ℝ) else 0)| ≤
      (4 + (C_C1 + 1)) * (pilatteVMax ε₁ H J) ^ J * (Real.log X) ^ (-c₁) := by
  intro P
  set L : ℝ := Real.log X
  have hL_pos : 0 < L := by linarith only [hL10k]
  have hH200 : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε₁)))).trans hH_lo
  have hP := pilatte_subselection_primeFamily hε_pos (by linarith only [hε_2000]) hH200 hJ0 hJ_le id strictMono_id
  -- Define optimal signs `c d ∈ {±1}` turning `∑_f |...|` into `∑_f c(d_f) (...)`
  let c : ℕ → ℝ := fun d =>
    if 0 ≤ ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * d) : ℝ) *
        (if d ∣ n then (1 : ℝ) else 0) then 1 else -1
  have hc : ∀ d, |c d| ≤ 1 := fun d => by dsimp only [c]; split_ifs <;> norm_num
  have habs_eq : (1 / N) * ∑ f ∈ Fintype.piFinset P,
        |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
            (if (∏ j : Fin J, f j) ∣ n then (1 : ℝ) else 0)| =
      (1 / N) * ∑ f ∈ Fintype.piFinset P, c (∏ j : Fin J, f j) *
        ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
            ∏ j : Fin J, (if f j ∣ n then (1 : ℝ) else 0) := by
    congr 1; refine Finset.sum_congr rfl fun f hf => ?_
    have hsign : |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
          (if (∏ j : Fin J, f j) ∣ n then (1 : ℝ) else 0)| =
      c (∏ j : Fin J, f j) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
          (if (∏ j : Fin J, f j) ∣ n then (1 : ℝ) else 0) := by
      dsimp only [c]; split_ifs with hnn
      · rw [abs_of_nonneg hnn, one_mul]
      · push Not at hnn; rw [abs_of_neg hnn]; ring
    rw [hsign]; congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have hind := indicator_prod_dvd_eq_prod hP (S := Finset.univ) (f := fun j : (Finset.univ : Finset (Fin J)) => f j.1)
      (fun j => Fintype.mem_piFinset.mp hf j.1) n
    simpa [Finset.prod_attach] using hind
  set NE := (Finset.univ : Finset (Fin J)).powerset.erase ∅
  set T_dec : ℝ := (1 / N) * ∑ f ∈ Fintype.piFinset P, c (∏ j : Fin J, f j) *
      ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
          ∏ j : Fin J, ((if f j ∣ n then (1 : ℝ) else 0) - 1 / (f j : ℝ))
  let T_sub : Finset (Fin J) → ℝ := fun I =>
    (1 / N) * ∑ f ∈ Fintype.piFinset P, c (∏ j : Fin J, f j) *
      ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
        ((∏ j ∈ I, (1 : ℝ) / (f j : ℝ)) * (∏ j ∈ Iᶜ, (if f j ∣ n then (1 : ℝ) else 0)))
  have hie : (1 / N) * ∑ f ∈ Fintype.piFinset P, c (∏ j : Fin J, f j) *
        ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
            ∏ j : Fin J, (if f j ∣ n then (1 : ℝ) else 0) =
      T_dec - ∑ I ∈ NE, ((-1 : ℝ) ^ I.card) * T_sub I := by
    have hpt : ∀ f ∈ Fintype.piFinset P,
        c (∏ j : Fin J, f j) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
              ∏ j : Fin J, (if f j ∣ n then (1 : ℝ) else 0) =
        c (∏ j : Fin J, f j) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
              ∏ j : Fin J, ((if f j ∣ n then (1 : ℝ) else 0) - 1 / (f j : ℝ)) -
        ∑ I ∈ NE, ((-1 : ℝ) ^ I.card) * (c (∏ j : Fin J, f j) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
              ((∏ j ∈ I, (1 : ℝ) / (f j : ℝ)) * (∏ j ∈ Iᶜ, (if f j ∣ n then (1 : ℝ) else 0)))) := fun f _ => by
      have hin : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
              ∏ j : Fin J, (if f j ∣ n then (1 : ℝ) else 0) =
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
              ∏ j : Fin J, ((if f j ∣ n then (1 : ℝ) else 0) - 1 / (f j : ℝ)) -
          ∑ I ∈ NE, ((-1 : ℝ) ^ I.card) * ((ArithmeticFunction.moebius n : ℝ) *
            (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
            ((∏ j ∈ I, (1 : ℝ) / (f j : ℝ)) * (∏ j ∈ Iᶜ, (if f j ∣ n then (1 : ℝ) else 0)))) := fun n _ => by
        rw [prod_eq_prod_sub_sub_sum_nonempty (fun j => if f j ∣ n then (1 : ℝ) else 0) (fun j => 1 / (f j : ℝ)),
          mul_sub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun I _ => by ring
      conv_lhs =>
        rw [Finset.sum_congr rfl hin, Finset.sum_sub_distrib, mul_sub]
        arg 2
        rw [Finset.sum_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun I _ => by rw [← Finset.mul_sum]; ring
    conv_lhs =>
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, mul_sub]
      arg 2
      rw [Finset.sum_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun I _ => by dsimp only [T_sub]; rw [← Finset.mul_sum]; ring
  have hT_dec_bd : |T_dec| ≤ 4 * (pilatteVMax ε₁ H J) ^ J * L ^ (-c₁) := by
    have hdec := decoupling_mod_h_bound hε_pos hε_small hH_lo hJ0 hJ_le hh hh_lt hN_dec hc
    set V := pilatteVMax ε₁ H J
    have hV_big : Real.exp 1200 ≤ V := by
      have hVlo := pilatte_V_ge_inv_eps hε_pos hε_2000 hH_lo hJ0 hJ_le
      have hinv : Real.exp 1201 / 2 ≤ 1 / (2 * ε₁) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have h1' : Real.exp 1201 * ε₁ ≤ 1 := by
          calc Real.exp 1201 * ε₁ ≤ Real.exp 1201 * Real.exp (-1201) := mul_le_mul_of_nonneg_left hε_small (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        linarith only [h1']
      have h1200 : Real.exp 1200 + 1 ≤ Real.exp 1201 / 2 := by
        have hmul : Real.exp 1201 = Real.exp 1 * Real.exp 1200 := by rw [← Real.exp_add]; norm_num
        rw [hmul]; nlinarith only [Real.exp_one_gt_d9, Real.add_one_le_exp (1200 : ℝ)]
      linarith only [hVlo, hinv, h1200]
    have hV_pos : 0 < V := lt_of_lt_of_le (Real.exp_pos _) hV_big
    have hV_neg : V ^ (-(49 / 100 : ℝ) * (J : ℝ)) ≤ L ^ (-c₁) := by
      have h1' : L ^ c₁ ≤ V ^ ((49 / 100 : ℝ) * (J : ℝ)) := by
        calc L ^ c₁ = Real.exp (c₁ * Real.log L) := by rw [Real.rpow_def_of_pos hL_pos, mul_comm]
          _ ≤ Real.exp (1200 * ((49 / 100 : ℝ) * (J : ℝ))) :=
              Real.exp_le_exp.mpr (by nlinarith only [hc₁_le_14, hJ_ge_half, Real.log_pos (by linarith only [hL10k] : (1 : ℝ) < L)])
          _ = (Real.exp 1200) ^ ((49 / 100 : ℝ) * (J : ℝ)) := by rw [← Real.exp_mul]
          _ ≤ V ^ ((49 / 100 : ℝ) * (J : ℝ)) := Real.rpow_le_rpow (Real.exp_pos _).le hV_big (by positivity)
      rw [neg_mul, Real.rpow_neg hV_pos.le, Real.rpow_neg hL_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hL_pos c₁) h1'
    have hpow_split : V ^ ((51 / 100 : ℝ) * (J : ℝ)) = V ^ J * V ^ (-(49 / 100 : ℝ) * (J : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hV_pos]; congr 1; ring
    calc |T_dec| ≤ 4 * V ^ ((51 / 100 : ℝ) * (J : ℝ)) := hdec
      _ = 4 * V ^ J * V ^ (-(49 / 100 : ℝ) * (J : ℝ)) := by rw [hpow_split]; ring
      _ ≤ 4 * V ^ J * L ^ (-c₁) := mul_le_mul_of_nonneg_left hV_neg (by positivity)
  have hT_sub_bd : ∀ I ∈ NE, |T_sub I| ≤ (C_C1 + 1) * (pilatteVMax ε₁ H J) ^ J * L ^ (-c_C1) := fun I hI_mem => by
    have hI_ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hI_mem)
    exact nonempty_subset_prop_c1_bound hε_pos hε_2000 hH_lo hJ0 hJ_le hN_pos hCC1_pos.le
      hH0_le_NdivH hJ_H0 hI_ne hc (hC1 I hI_ne)
  have hNE_card : (NE.card : ℝ) ≤ L ^ (c_C1 / 2) := by
    have hle : NE.card ≤ 2 ^ J := (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp)
    exact (by exact_mod_cast hle : (NE.card : ℝ) ≤ (2 : ℝ) ^ J).trans h2J_le
  have hsum_NE : |∑ I ∈ NE, ((-1 : ℝ) ^ I.card) * T_sub I| ≤
      (C_C1 + 1) * (pilatteVMax ε₁ H J) ^ J * L ^ (-c₁) := by
    have hV_nn : 0 ≤ pilatteVMax ε₁ H J := by
      linarith only [(pilatte_VMax_ge_one_and_nonempty hε_pos hε_2000 hH_lo hJ0 hJ_le).1]
    calc |∑ I ∈ NE, ((-1 : ℝ) ^ I.card) * T_sub I|
        ≤ ∑ I ∈ NE, |((-1 : ℝ) ^ I.card) * T_sub I| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ I ∈ NE, |T_sub I| := Finset.sum_congr rfl fun I _ => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ _I ∈ NE, ((C_C1 + 1) * (pilatteVMax ε₁ H J) ^ J * L ^ (-c_C1)) := Finset.sum_le_sum hT_sub_bd
      _ = (NE.card : ℝ) * ((C_C1 + 1) * (pilatteVMax ε₁ H J) ^ J * L ^ (-c_C1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L ^ (c_C1 / 2) * ((C_C1 + 1) * (pilatteVMax ε₁ H J) ^ J * L ^ (-c_C1)) :=
          mul_le_mul_of_nonneg_right hNE_card (by positivity)
      _ = (C_C1 + 1) * (pilatteVMax ε₁ H J) ^ J * (L ^ (c_C1 / 2) * L ^ (-c_C1)) := by ring
      _ = (C_C1 + 1) * (pilatteVMax ε₁ H J) ^ J * L ^ (-(c_C1 / 2)) := by
          rw [← Real.rpow_add hL_pos]; congr 2; ring
      _ ≤ (C_C1 + 1) * (pilatteVMax ε₁ H J) ^ J * L ^ (-c₁) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10k]) (by linarith only [hc₁_le_half])) (by positivity)
  rw [habs_eq, hie]
  have hle_abs : T_dec - ∑ I ∈ NE, ((-1 : ℝ) ^ I.card) * T_sub I ≤
      |T_dec| + |∑ I ∈ NE, ((-1 : ℝ) ^ I.card) * T_sub I| :=
    (le_abs_self _).trans (abs_sub _ _)
  linarith only [hle_abs, hT_dec_bd, hsum_NE]

set_option maxHeartbeats 600000 in
/-- **Headline Pointwise Bound on `S_{N, ∅}` (`tt25_SN_empty_bound`, `TT25` §3.3):**
Fixes `ε₁ > 0` (`ε₁ ≤ exp(-1201)`), `H(X) = ⌊exp((1/2) L^{1/10})⌋₊`, `J(X) = ⌊(ε₁²/20) log L⌋₊`,
and proves uniformly for all `X ≥ X₀`, `N ∈ [√X, X]`, and `1 ≤ h ≤ L^{c₁}` that:
1. All Pilatte parameters (`H`, `J`, `H₀`, `V`) are valid with `∏_{j < J} pilatteVj ≥ (1/2) V^J`;
2. `(1/N) ∑_{f ∈ piFinset P} |∑_{N < n ≤ 2 N} μ(n) μ(n + h d_f) 1_{d_f ∣ n}| ≤ C₁ * V^J * L^{-c₁}`. -/
theorem tt25_SN_empty_bound :
    ∃ ε₁ c₁ C₁ X₀ : ℝ, 0 < ε₁ ∧ ε₁ ≤ Real.exp (-1201) ∧ 0 < c₁ ∧ 0 < C₁ ∧ 16 ≤ X₀ ∧
      ∀ {X N : ℝ} {h : ℕ}, X₀ ≤ X → Real.sqrt X ≤ N → N ≤ X → 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ c₁ →
        let L : ℝ := Real.log X
        let H : ℕ := ⌊Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ))⌋₊
        let J : ℕ := ⌊(ε₁ ^ 2 / 20) * Real.log L⌋₊
        let P : Fin J → Finset ℕ := fun j => pilattePrimeSet ε₁ H J j.1
        1 ≤ J ∧
        Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) ∧
        (H : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ∧
        Real.exp (L ^ (99 / 1000 : ℝ)) ≤ pilatteH0 ε₁ H ∧
        (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) ∧
        (1 / 2 : ℝ) * (pilatteVMax ε₁ H J) ^ J ≤ ∏ j : Fin J, pilatteVj ε₁ H J j.1 ∧
        (1 / N) * ∑ f ∈ Fintype.piFinset P,
          |∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h * ∏ j : Fin J, f j) : ℝ) *
              (if (∏ j : Fin J, f j) ∣ n then (1 : ℝ) else 0)| ≤
          C₁ * (pilatteVMax ε₁ H J) ^ J * L ^ (-c₁) := by
  obtain ⟨ε₁_max, c_C1, C_C1, X_C1, hεm_pos, hεm_small, hcC1_pos, hCC1_pos, hXC1_16, hPropC1⟩ :=
    pilatte_prop_c1_mu_signed
  set ε₁ : ℝ := min ε₁_max (Real.sqrt c_C1)
  have hε_pos : 0 < ε₁ := lt_min hεm_pos (Real.sqrt_pos.mpr hcC1_pos)
  have hε_le_max : ε₁ ≤ ε₁_max := min_le_left _ _
  have hε_small : ε₁ ≤ Real.exp (-1201) := hε_le_max.trans hεm_small
  have hε_sq_le : ε₁ ^ 2 ≤ c_C1 := by
    calc ε₁ ^ 2 ≤ (Real.sqrt c_C1) ^ 2 := pow_le_pow_left₀ hε_pos.le (min_le_right _ _) 2
      _ = c_C1 := Real.sq_sqrt hcC1_pos.le
  have hε_2000 : ε₁ ≤ 1 / 2000 := by
    have he : (2000 : ℝ) ≤ Real.exp 1201 := by
      have h2 := Real.pow_div_factorial_le_exp (1201 : ℝ) (by norm_num) 2
      have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hfac] at h2; linarith
    exact hε_small.trans (by rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) he)
  set c₁ : ℝ := min (c_C1 / 2) (min (14 * ε₁ ^ 2) (1 / 1000))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hc₁_le_half : c₁ ≤ c_C1 / 2 := min_le_left _ _
  have hc₁_le_14 : c₁ ≤ 14 * ε₁ ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  -- Collect all asymptotic thresholds in `L = Real.log X`
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      10000 ≤ L ∧
      (40 / ε₁ ^ 2 ≤ Real.log L) ∧
      Real.exp (Real.exp (1000 / ε₁ ^ 2)) + 1 ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ∧
      (1 / 4 : ℝ) * L ^ (1 / 10 : ℝ) ≤ (1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) - 1 ∧
      L ^ (99 / 1000 : ℝ) ≤ ((1 / 4 : ℝ) * L ^ (1 / 10 : ℝ)) ^ (1 - ε₁) ∧
      (Real.log L / 20 ≤ Real.log ((1 / 4 : ℝ) * L ^ (1 / 10 : ℝ))) ∧
      Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ≤ Real.exp ((1 / 10 : ℝ) * L) ∧
      4 * L ^ c₁ * Real.exp (((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ^ (201 / 100 : ℝ)) ≤ Real.exp ((1 / 2 : ℝ) * L) ∧
      16 * L ^ (1 / 10 : ℝ) * L ^ c_C1 ≤ Real.exp (L ^ (99 / 1000 : ℝ)) ∧
      L ^ c₁ < Real.exp (L ^ (99 / 1000 : ℝ)) ∧
      Real.exp (L ^ (99 / 1000 : ℝ)) ≤ Real.exp ((4 / 10 : ℝ) * L) ∧
      (2 : ℝ) ^ ((ε₁ ^ 2 / 20) * Real.log L) ≤ L ^ (c_C1 / 2) := by
    have hlog_big := Filter.tendsto_atTop.mp Real.tendsto_log_atTop (max (40 / ε₁ ^ 2) (1000 / ε₁ ^ 2 + 100))
    have hpow_10 := Filter.tendsto_atTop.mp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10))
      (max (4 * Real.exp (1000 / ε₁ ^ 2) + 8) ((4 : ℝ) ^ (2000 : ℝ)))
    have hr_10_1 := eventually_rpow_le_mul_rpow (a := 1 / 10) (b := 1) (c := 1 / 5) (by norm_num) (by norm_num)
    have hr_201_1 := eventually_rpow_le_mul_rpow (a := 201 / 1000) (b := 1) (c := 1 / 4) (by norm_num) (by norm_num)
    have hd_c1 := eventually_rpow_mul_exp_neg_rpow_le_one (A := c₁ + 1) (a := 1) (c := 1 / 4) (by norm_num) (by norm_num)
    have hd_99 := eventually_rpow_mul_exp_neg_rpow_le_one (A := c_C1 + 2) (a := 99 / 1000) (c := 1) (by norm_num) (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ), hlog_big, hpow_10, hr_10_1, hr_201_1, hd_c1, hd_99] with
      L hL10k hlogB hpowB hr10 hr201 hdc1 hd99
    have hL_pos : 0 < L := by linarith
    have hL10_pos : 0 < L ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    have h1 : 40 / ε₁ ^ 2 ≤ Real.log L := (le_max_left _ _).trans hlogB
    have h2 : Real.exp (Real.exp (1000 / ε₁ ^ 2)) + 1 ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) := by
      have ha : 4 * Real.exp (1000 / ε₁ ^ 2) + 8 ≤ L ^ (1 / 10 : ℝ) := (le_max_left _ _).trans hpowB
      have hb : Real.exp (1000 / ε₁ ^ 2) + 2 ≤ (1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) := by linarith
      have hc : Real.exp (Real.exp (1000 / ε₁ ^ 2)) * Real.exp 2 ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hb
      have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have he1 : (1 : ℝ) ≤ Real.exp (Real.exp (1000 / ε₁ ^ 2)) := Real.one_le_exp (Real.exp_pos _).le
      nlinarith
    have h3 : (1 / 4 : ℝ) * L ^ (1 / 10 : ℝ) ≤ (1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) - 1 := by
      have ha : 4 * Real.exp (1000 / ε₁ ^ 2) + 8 ≤ L ^ (1 / 10 : ℝ) := (le_max_left _ _).trans hpowB
      linarith [Real.exp_pos (1000 / ε₁ ^ 2)]
    have h4 : L ^ (99 / 1000 : ℝ) ≤ ((1 / 4 : ℝ) * L ^ (1 / 10 : ℝ)) ^ (1 - ε₁) := by
      have h4_le : (4 : ℝ) ^ (2000 : ℝ) ≤ L ^ (1 / 10 : ℝ) := (le_max_right _ _).trans hpowB
      have h4_rpow : (4 : ℝ) ≤ (L ^ (1 / 10 : ℝ)) ^ (1 / 2000 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) h4_le (by norm_num : (0 : ℝ) ≤ 1 / 2000)
        rw [← Real.rpow_mul (by norm_num)] at this; norm_num at this; exact this
      have hdiv : (L ^ (1 / 10 : ℝ)) ^ (1999 / 2000 : ℝ) ≤ (1 / 4 : ℝ) * L ^ (1 / 10 : ℝ) := by
        have hmul : 4 * (L ^ (1 / 10 : ℝ)) ^ (1999 / 2000 : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
          calc 4 * (L ^ (1 / 10 : ℝ)) ^ (1999 / 2000 : ℝ)
              ≤ (L ^ (1 / 10 : ℝ)) ^ (1 / 2000 : ℝ) * (L ^ (1 / 10 : ℝ)) ^ (1999 / 2000 : ℝ) :=
                mul_le_mul_of_nonneg_right h4_rpow (by positivity)
            _ = (L ^ (1 / 10 : ℝ)) ^ ((1 / 2000 : ℝ) + 1999 / 2000) := (Real.rpow_add hL10_pos _ _).symm
            _ = L ^ (1 / 10 : ℝ) := by norm_num
        linarith
      have hpow_le : ((L ^ (1 / 10 : ℝ)) ^ (1999 / 2000 : ℝ)) ^ (1 - ε₁) ≤
          ((1 / 4 : ℝ) * L ^ (1 / 10 : ℝ)) ^ (1 - ε₁) :=
        Real.rpow_le_rpow (by positivity) hdiv (by linarith)
      rw [← Real.rpow_mul hL10_pos.le, ← Real.rpow_mul hL_pos.le] at hpow_le
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10k]) ?_).trans hpow_le
      linarith only [hε_2000]
    have h5 : Real.log L / 20 ≤ Real.log ((1 / 4 : ℝ) * L ^ (1 / 10 : ℝ)) := by
      have h4_le : (4 : ℝ) ^ (2000 : ℝ) ≤ L ^ (1 / 10 : ℝ) := (le_max_right _ _).trans hpowB
      have hlog4 : (2000 : ℝ) * Real.log 4 ≤ (1 / 10 : ℝ) * Real.log L := by
        have := Real.log_le_log (by positivity) h4_le
        rwa [Real.log_rpow (by norm_num), Real.log_rpow hL_pos] at this
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      rw [Real.log_mul (by norm_num) hL10_pos.ne', Real.log_rpow hL_pos,
        show Real.log (1 / 4 : ℝ) = -Real.log 4 by rw [one_div, Real.log_inv]]
      linarith only [hlog4, hlog4_nn]
    have h6 : Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ≤ Real.exp ((1 / 10 : ℝ) * L) := by
      have hr10' : L ^ (1 / 10 : ℝ) ≤ (1 / 5 : ℝ) * L := by simpa only [Real.rpow_one] using hr10
      exact Real.exp_le_exp.mpr (by linarith only [hr10'])
    have h7 : 4 * L ^ c₁ * Real.exp (((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ^ (201 / 100 : ℝ)) ≤ Real.exp ((1 / 2 : ℝ) * L) := by
      have hbase : ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ^ (201 / 100 : ℝ) ≤ (1 / 4 : ℝ) * L := by
        have h1' : (1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) ≤ L ^ (1 / 10 : ℝ) := by linarith
        have h2' : ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ^ (201 / 100 : ℝ) ≤ (L ^ (1 / 10 : ℝ)) ^ (201 / 100 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1' (by norm_num)
        rw [← Real.rpow_mul hL_pos.le, show (1 / 10 : ℝ) * (201 / 100) = 201 / 1000 by norm_num] at h2'
        have hr201' : L ^ (201 / 1000 : ℝ) ≤ (1 / 4 : ℝ) * L := by simpa only [Real.rpow_one] using hr201
        exact h2'.trans hr201'
      have h4L : 4 * L ^ c₁ ≤ Real.exp ((1 / 4 : ℝ) * L) := by
        have ha := mul_le_mul_of_nonneg_right hdc1 (Real.exp_pos ((1 / 4 : ℝ) * L)).le
        rw [Real.rpow_one, mul_assoc, ← Real.exp_add, show -(1 / 4 : ℝ) * L + (1 / 4 : ℝ) * L = 0 by ring,
          Real.exp_zero, mul_one, one_mul] at ha
        have hb : 4 * L ^ c₁ ≤ L ^ (c₁ + 1) := by
          rw [Real.rpow_add hL_pos, Real.rpow_one]; nlinarith [Real.rpow_pos_of_pos hL_pos c₁]
        exact hb.trans ha
      calc _ ≤ Real.exp ((1 / 4 : ℝ) * L) * Real.exp ((1 / 4 : ℝ) * L) :=
            mul_le_mul h4L (Real.exp_le_exp.mpr hbase) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp ((1 / 2 : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
    have h8 : 16 * L ^ (1 / 10 : ℝ) * L ^ c_C1 ≤ Real.exp (L ^ (99 / 1000 : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_right hd99 (Real.exp_pos (L ^ (99 / 1000 : ℝ))).le
      rw [mul_assoc, ← Real.exp_add, show -(1 : ℝ) * L ^ (99 / 1000 : ℝ) + L ^ (99 / 1000 : ℝ) = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at ha
      have hb : 16 * L ^ (1 / 10 : ℝ) * L ^ c_C1 ≤ L ^ (c_C1 + 2) := by
        have hL10_le : L ^ (1 / 10 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [Real.rpow_one] at hL10_le
        rw [Real.rpow_add hL_pos,
          show L ^ (2 : ℝ) = L * L by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
        have h16 : 16 * L ^ (1 / 10 : ℝ) ≤ L * L := by nlinarith only [hL10_le, hL10k]
        nlinarith only [h16, Real.rpow_pos_of_pos hL_pos c_C1]
      exact hb.trans ha
    have h9 : L ^ c₁ < Real.exp (L ^ (99 / 1000 : ℝ)) := by
      have h1' : L ^ c₁ ≤ L ^ c_C1 := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2' : (1 : ℝ) ≤ L ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith [Real.rpow_pos_of_pos hL_pos c₁]
    have h10 : Real.exp (L ^ (99 / 1000 : ℝ)) ≤ Real.exp ((4 / 10 : ℝ) * L) := by
      have hr10' : L ^ (1 / 10 : ℝ) ≤ (1 / 5 : ℝ) * L := by simpa only [Real.rpow_one] using hr10
      have h99_10 : L ^ (99 / 1000 : ℝ) ≤ L ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact Real.exp_le_exp.mpr (h99_10.trans (hr10'.trans (by linarith)))
    have h11 : (2 : ℝ) ^ ((ε₁ ^ 2 / 20) * Real.log L) ≤ L ^ (c_C1 / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hL_pos]
      refine Real.exp_le_exp.mpr ?_
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hcc : ε₁ ^ 2 / 20 ≤ c_C1 / 2 := by linarith [hε_sq_le]
      have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
      have hmul1 : Real.log 2 * ((ε₁ ^ 2 / 20) * Real.log L) ≤ 1 * ((ε₁ ^ 2 / 20) * Real.log L) :=
        mul_le_mul_of_nonneg_right hl2 (by positivity)
      nlinarith
    exact ⟨hL10k, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨ε₁, c₁, 4 + (C_C1 + 1), max (max X_C1 (Real.exp (max L₀ 10000))) 16,
    hε_pos, hε_small, hc₁_pos, by positivity, le_max_right _ _, ?_⟩
  intro X N h hX hN_lo hN_hi hh hh_le L H J P
  have hXC1_le : X_C1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX_16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hL_ge : max L₀ 10000 ≤ L := by
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) (((le_max_right _ _).trans (le_max_left _ _)).trans hX)
  obtain ⟨hL10k, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hL₀ L ((le_max_left _ _).trans hL_ge)
  have hL_pos : 0 < L := by linarith
  have hN_ge_exp5 : Real.exp ((1 / 2 : ℝ) * L) ≤ N := by
    have hsq : Real.sqrt X = Real.exp ((1 / 2 : ℝ) * L) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]; congr 1; ring
    linarith
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN_ge_exp5
  -- Verify Pilatte parameter bounds for `H`, `J`, `H₀`
  have hH_hi : (H : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
  have hH_lo : Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) := by
    have hfl := Nat.lt_floor_add_one (Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)))
    linarith only [hfl, h2]
  have hlogH_lo : (1 / 4 : ℝ) * L ^ (1 / 10 : ℝ) ≤ Real.log (H : ℝ) := by
    have hfl := Nat.lt_floor_add_one (Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)))
    have hH_ge : Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) - 1) ≤ (H : ℝ) := by
      have hdiv : Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) - 1) =
          Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) / Real.exp 1 := by rw [Real.exp_sub]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hge4 : (4 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) := by
        have h1000 : (1000 : ℝ) ≤ 1000 / ε₁ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hε_pos)]; nlinarith [hε_2000]
        have he1 := Real.add_one_le_exp (1000 / ε₁ ^ 2)
        have he2 := Real.add_one_le_exp (Real.exp (1000 / ε₁ ^ 2))
        linarith
      rw [hdiv]; rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
    have hl := Real.log_le_log (Real.exp_pos _) hH_ge
    rw [Real.log_exp] at hl; linarith
  have hlogH_hi : Real.log (H : ℝ) ≤ (1 / 2 : ℝ) * L ^ (1 / 10 : ℝ) := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH_lo
    simpa [Real.log_exp] using Real.log_le_log hH_pos hH_hi
  have hH0_lo : Real.exp (L ^ (99 / 1000 : ℝ)) ≤ pilatteH0 ε₁ H := by
    unfold pilatteH0
    exact Real.exp_le_exp.mpr (h4.trans (Real.rpow_le_rpow (by positivity) hlogH_lo (by linarith)))
  have hJ_ge2 : (2 : ℝ) ≤ (ε₁ ^ 2 / 20) * Real.log L := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε₁ ^ 2 / 20 by positivity)
    have heq : ε₁ ^ 2 / 20 * (40 / ε₁ ^ 2) = 2 := by field_simp [hε_pos.ne']; ring
    linarith
  have hJ0 : 1 ≤ J := Nat.le_floor (by linarith)
  have hJ_le_raw : (J : ℝ) ≤ (ε₁ ^ 2 / 20) * Real.log L := Nat.floor_le (by positivity)
  have hJ_ge_half : (ε₁ ^ 2 / 40) * Real.log L ≤ (J : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((ε₁ ^ 2 / 20) * Real.log L)
    linarith
  have hJ_le : (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) := by
    have hl := Real.log_le_log (by positivity) hlogH_lo
    nlinarith
  have hH200 : Real.exp (Real.exp (200 / ε₁ ^ 2)) ≤ (H : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε₁)))).trans hH_lo
  have hprod_Vj : (1 / 2 : ℝ) * (pilatteVMax ε₁ H J) ^ J ≤ ∏ j : Fin J, pilatteVj ε₁ H J j.1 := by
    have h23d := pilatte_lemma_2_3_d hε_pos (by linarith only [hε_2000]) hH200 hJ0 hJ_le
    simpa [Finset.prod_range] using h23d.1
  have hh_lt : (h : ℝ) < pilatteH0 ε₁ H := lt_of_le_of_lt hh_le (h9.trans_le hH0_lo)
  have hN_dec : 4 * (h : ℝ) * Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ N := by
    calc 4 * (h : ℝ) * Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ))
        ≤ 4 * L ^ c₁ * Real.exp (((1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) ^ (201 / 100 : ℝ)) := by gcongr
      _ ≤ Real.exp ((1 / 2 : ℝ) * L) := h7
      _ ≤ N := hN_ge_exp5
  have hNdivH_ge : Real.exp ((4 / 10 : ℝ) * L) ≤ N / (H : ℝ) := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hH_lo
    rw [le_div_iff₀ hH_pos]
    calc Real.exp ((4 / 10 : ℝ) * L) * (H : ℝ)
        ≤ Real.exp ((4 / 10 : ℝ) * L) * Real.exp ((1 / 10 : ℝ) * L) :=
          mul_le_mul_of_nonneg_left (hH_hi.trans h6) (Real.exp_pos _).le
      _ = Real.exp ((1 / 2 : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ N := hN_ge_exp5
  have hH0_le_NdivH : pilatteH0 ε₁ H ≤ N / (H : ℝ) := by
    have hH0_hi : pilatteH0 ε₁ H ≤ Real.exp (L ^ (1 / 10 : ℝ)) := by
      unfold pilatteH0; refine Real.exp_le_exp.mpr ?_
      have h1' : Real.log (H : ℝ) ≤ L ^ (1 / 10 : ℝ) :=
        hlogH_hi.trans (by linarith only [Real.rpow_pos_of_pos hL_pos (1 / 10 : ℝ)])
      have hlogH_ge_exp : Real.exp (1000 / ε₁ ^ 2) ≤ Real.log (H : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hH_lo
        rwa [Real.log_exp] at this
      have hlogH_ge1 : (1 : ℝ) ≤ Real.log (H : ℝ) := by
        linarith only [hlogH_ge_exp, Real.add_one_le_exp (1000 / ε₁ ^ 2), show (0 : ℝ) ≤ 1000 / ε₁ ^ 2 by positivity]
      exact (Real.rpow_le_rpow_of_exponent_le (z := 1) hlogH_ge1 (by linarith only [hε_pos])).trans (by rw [Real.rpow_one]; exact h1')
    have h10_40 : Real.exp (L ^ (1 / 10 : ℝ)) ≤ Real.exp ((4 / 10 : ℝ) * L) := by
      have := Real.log_le_log (Real.exp_pos _) h6; rw [Real.log_exp, Real.log_exp] at this
      exact Real.exp_le_exp.mpr (by linarith only [this, hL_pos])
    exact (hH0_hi.trans h10_40).trans hNdivH_ge
  have hJ_H0 : 16 * (J : ℝ) / pilatteH0 ε₁ H ≤ L ^ (-c_C1) := by
    have hH0_pos : 0 < pilatteH0 ε₁ H := Real.exp_pos _
    rw [Real.rpow_neg hL_pos.le, ← one_div, div_le_div_iff₀ hH0_pos (by positivity), one_mul]
    have hJ_le_L10 : (J : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
      have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 10 : ℝ))
      rw [Real.log_rpow hL_pos] at hl
      have hε2 : ε₁ ^ 2 / 20 ≤ 1 / 10 := by nlinarith only [hε_2000, hε_pos]
      nlinarith only [hl, hJ_le_raw, hε2, Real.log_pos (by linarith only [hL10k] : (1 : ℝ) < L)]
    calc 16 * (J : ℝ) * L ^ c_C1 ≤ 16 * L ^ (1 / 10 : ℝ) * L ^ c_C1 := by gcongr
      _ ≤ Real.exp (L ^ (99 / 1000 : ℝ)) := h8
      _ ≤ pilatteH0 ε₁ H := hH0_lo
  have h2J_le : (2 : ℝ) ^ J ≤ L ^ (c_C1 / 2) := by
    calc (2 : ℝ) ^ J = (2 : ℝ) ^ (J : ℝ) := (Real.rpow_natCast 2 J).symm
      _ ≤ (2 : ℝ) ^ ((ε₁ ^ 2 / 20) * Real.log L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ_le_raw
      _ ≤ L ^ (c_C1 / 2) := h11
  refine ⟨hJ0, hH_lo, hH_hi, hH0_lo, hJ_le, hprod_Vj, ?_⟩
  refine tt25_SN_empty_inclusion_exclusion_bound hε_pos hε_small hε_2000 hc₁_le_half hc₁_le_14
    hCC1_pos hL10k hH_lo hJ0 hJ_le hJ_ge_half h2J_le hN_pos hh hh_lt hN_dec hH0_le_NdivH hJ_H0 ?_
  intro I hI_ne N' hN'_lo hN'_hi c' hc'
  have hN'_X4 : X ^ (4 / 10 : ℝ) ≤ N' := by
    rw [Real.rpow_def_of_pos hX_pos]
    have h1' : Real.exp (Real.log X * (4 / 10 : ℝ)) ≤ N / (H : ℝ) := by
      simpa [L, mul_comm] using hNdivH_ge
    exact h1'.trans hN'_lo
  have hh_cC1 : (h : ℝ) ≤ L ^ c_C1 :=
    hh_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10k]) (by linarith only [hc₁_le_half, hcC1_pos]))
  exact hPropC1 hε_pos hε_le_max hXC1_le hH_lo hH_hi hH0_lo hJ0 hJ_le hh hh_cC1 hN'_X4 (hN'_hi.trans hN_hi) hI_ne hc'

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `tt25_SN_empty_bound` supplies positive `ε₁, c₁, C₁` and `X₀ ≥ 16`. -/
example : ∃ ε₁ c₁ C₁ X₀ : ℝ, 0 < ε₁ ∧ ε₁ ≤ Real.exp (-1201) ∧ 0 < c₁ ∧ 0 < C₁ ∧ 16 ≤ X₀ := by
  obtain ⟨ε₁, c₁, C₁, X₀, h1, h2, h3, h4, h5, _⟩ := tt25_SN_empty_bound
  exact ⟨ε₁, c₁, C₁, X₀, h1, h2, h3, h4, h5⟩

end BallotBessel.ChowlaShell
